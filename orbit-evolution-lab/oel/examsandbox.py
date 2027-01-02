"""Fail-closed offline executor for the OEL rule examiner.

The caller owns a fresh private directory and stages only approved Lean
dependencies there. Each process sees a private copy. Never deserialize
submitted .oleans outside this boundary. The proposing pass may return only
text, which must be independently reconstructed and checked by the examiner.

Linux requires bubblewrap, unprivileged user namespaces and libseccomp.
Darwin requires sandbox-exec. If the native policy cannot be applied, no
submitted module may be evaluated by an ordinary Lean process as a fallback.
"""
import ctypes as ct
import errno
import math
import os
from pathlib import Path
import re
import resource
import selectors
import shutil
import signal
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
import threading
import time


_REPO = Path(__file__).resolve().parents[2]
_VERSION = "4.29.0"
_MODULE = r"[A-Za-z][A-Za-z0-9_]*"
_MIB = 1024 * 1024
_MAX_EXPORT = 8 * _MIB
_MAX_FILE = 64 * _MIB


class ExamError(RuntimeError):
    def __init__(self, status, message):
        self.status = status
        super().__init__(message)


def _mac_profile(export):
    # Parameter values are passed via -D, never interpolated into the policy.
    # Only dyld bootstrap support. No broad system or network profile.
    writable = ('(allow file-write-data (literal (param "OUT")))' if export else
                '(allow file-write* (subpath (param "OUT")))')
    return """(version 1)
(deny default (with no-log))
(import "dyld-support.sb")
(allow process-exec (literal (param "EXE")))
(allow file-read* file-map-executable
       (subpath "/usr/lib") (subpath "/System/Library")
       (subpath (param "LEAN")))
(allow file-read-metadata (path-ancestors (param "LEAN"))
       (path-ancestors (param "WORK")))
(allow file-read* (literal "/dev/urandom") (subpath (param "WORK")))
""" + writable


def _linux_filter(fp):
    """Bubblewrap enforces private mounts and namespaces. Block even local
    sockets and child processes, allowing only Lean's own POSIX threads.
    """
    lib = ct.CDLL("libseccomp.so.2")
    lib.seccomp_init.restype = ct.c_void_p
    lib.seccomp_syscall_resolve_name.argtypes = [ct.c_char_p]

    class Compare(ct.Structure):
        _fields_ = [("arg", ct.c_uint), ("op", ct.c_int),
                    ("a", ct.c_uint64), ("b", ct.c_uint64)]

    lib.seccomp_rule_add_array.argtypes = [
        ct.c_void_p, ct.c_uint32, ct.c_int, ct.c_uint, ct.POINTER(Compare)]
    lib.seccomp_export_bpf.argtypes = [ct.c_void_p, ct.c_int]
    lib.seccomp_release.argtypes = [ct.c_void_p]
    ctx = lib.seccomp_init(0x7fff0000)  # SCMP_ACT_ALLOW
    if not ctx:
        raise ExamError("unavailable", "cannot initialize seccomp")
    try:
        for name in ("fork", "vfork", "clone", "clone3", "socket", "socketpair",
                     "ptrace", "unshare", "setns", "io_uring_setup"):
            nr = lib.seccomp_syscall_resolve_name(name.encode())
            if nr == -1:
                raise ExamError("unavailable", f"unknown syscall {name}")
            # Modern glibc falls back to clone on ENOSYS for clone3.
            action = 0x00050000 | (errno.ENOSYS if name == "clone3" else errno.EPERM)
            # SCMP_CMP_MASKED_EQ, CLONE_THREAD must be set.
            condition = Compare(0, 7, 0x10000, 0) if name == "clone" else None
            if lib.seccomp_rule_add_array(ctx, action, nr, int(condition is not None),
                                          ct.byref(condition) if condition else None):
                raise ExamError("unavailable", f"cannot filter {name}")
        if lib.seccomp_export_bpf(ctx, fp.fileno()):
            raise ExamError("unavailable", "cannot export seccomp policy")
        os.lseek(fp.fileno(), 0, os.SEEK_SET)
    finally:
        lib.seccomp_release(ctx)


def _launch(toolchain, work, out, tool, args, fp):
    env = {"LEAN_NUM_THREADS": "1", "LANG": "C.UTF-8", "LEAN_PATH": ".",
           "LEAN_SYSROOT": str(toolchain) if sys.platform == "darwin" else "/lean"}
    if sys.platform == "darwin":
        exe = toolchain / "bin" / tool
        command = ["/usr/bin/sandbox-exec", "-D", f"EXE={exe}", "-D", f"WORK={work}",
                   "-D", f"LEAN={toolchain}", "-D", f"OUT={work / out}",
                   "-p", _mac_profile(out == "export.terms"), str(exe), *args]
        return command, env, ()
    if sys.platform != "linux" or os.uname().machine not in ("x86_64", "aarch64"):
        raise ExamError("unavailable", "no supported sandbox on this platform")
    _linux_filter(fp)
    command = ["/usr/bin/bwrap", "--unshare-user", "--unshare-net", "--unshare-pid",
               "--unshare-ipc", "--unshare-uts", "--disable-userns", "--die-with-parent",
               "--cap-drop", "ALL", "--proc", "/proc", "--dev", "/dev"]
    for lib in ("/lib", "/lib64", "/usr/lib", "/usr/lib64"):
        if Path(lib).exists():
            command.extend(["--ro-bind", lib, lib])
    command.extend(["--ro-bind", str(toolchain), "/lean", "--ro-bind", str(work), "/work",
                    "--bind", str(work / out), f"/work/{out}", "--chdir", "/work",
                    "--seccomp", str(fp.fileno()), "--", f"/lean/bin/{tool}", *args])
    return command, env, (fp.fileno(),)


def _rss(pid):
    # macOS does not enforce RLIMIT_AS like Linux. Charge resident pages
    # alongside Lean's allocator limit. The sandbox forbids child processes.
    info = (ct.c_uint64 * 12)()
    got = ct.CDLL("/usr/lib/libproc.dylib").proc_pidinfo(
        pid, 4, 0, ct.byref(info), ct.sizeof(info))  # PROC_PIDTASKINFO
    return info[1] if got == ct.sizeof(info) else None


def _receive(child, timeout, memory_mb, output_bytes):
    deadline = time.monotonic() + timeout
    unobserved = None
    data = bytearray()
    with selectors.DefaultSelector() as sel:
        sel.register(child.stdout, selectors.EVENT_READ)
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise ExamError("resource", "wall time limit")
            if sys.platform == "darwin" and child.poll() is None:
                rss = _rss(child.pid)
                # proc_pidinfo can briefly see ESRCH during exec or exit.
                if rss is None:
                    unobserved = unobserved or time.monotonic()
                    if time.monotonic() - unobserved > .1:
                        raise ExamError("unavailable", "cannot monitor resident memory")
                else:
                    unobserved = None
                if rss is not None and rss > memory_mb * _MIB:
                    raise ExamError("resource", "resident memory limit")
            if sel.get_map() and sel.select(min(remaining, .025)):
                chunk = os.read(child.stdout.fileno(), 32768)
                if not chunk:
                    sel.unregister(child.stdout)
                data.extend(chunk)
                if len(data) > output_bytes:
                    raise ExamError("resource", "diagnostic output limit")
            if not sel.get_map():
                if child.poll() is not None:
                    return data.decode("utf-8", errors="replace")
                time.sleep(.01)


def _arguments(cmd, export, memory_mb):
    if not cmd or export not in (None, "export.terms"):
        raise ValueError("invalid sandbox invocation")
    tool, *args = cmd
    if tool == "leanchecker":
        if (export or len(args) < 2 or args[0] != "-v" or
                any(not re.fullmatch(_MODULE, m) for m in args[1:])):
            raise ValueError("expected leanchecker -v and module names")
        return tool, args, None, None
    if tool != "lean" or not args:
        raise ValueError("expected Lean")
    flags = ["-j1", f"-M{memory_mb}"]
    if args == ["--short-version"] and not export:
        return tool, args, None, None
    source = args.pop()
    if not re.fullmatch(_MODULE + r"\.lean", source):
        raise ValueError("expected a flat Lean module")
    out = export
    if len(args) >= 2 and args[-2] == "-o":
        if export or args[-1] != source[:-5] + ".olean":
            raise ValueError("unexpected output module")
        out = args[-1]
        flags.extend(["-o", "out/" + out])
        args = args[:-2]
    for flag in args:
        if flag == "-DwarningAsError=true":
            flags.insert(0, flag)
        elif flag not in ("-j1", f"-M{memory_mb}"):
            raise ValueError(f"unsupported sandbox flag {flag}")
    return tool, [*flags, source], source, out


class Runner:
    def __init__(self, cwd, *, timeout=60, memory_mb=4096, output_bytes=262144):
        self.cwd = Path(cwd).resolve(strict=True)
        if (self.cwd.is_relative_to(_REPO) or not self.cwd.is_dir() or
                self.cwd.stat().st_mode & 0o077 or self.cwd.stat().st_uid != os.getuid()):
            raise ValueError("use a private temporary directory outside the repository")
        if not all(type(n) is int and n > 0 for n in (memory_mb, output_bytes)) or not (
                math.isfinite(timeout) and timeout > 0):
            raise ValueError("invalid resource budget")
        self.timeout, self.memory_mb, self.output_bytes = timeout, memory_mb, output_bytes
        # Avoid elan command dispatch and auto-installations entirely.
        home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
        self.toolchain = (home / "toolchains" / ("leanprover--lean4---v" + _VERSION)).resolve()
        if (self.toolchain.is_relative_to(_REPO) or
                not all((self.toolchain / "bin" / name).is_file()
                        for name in ("lean", "leanchecker"))):
            raise ExamError("unavailable", f"install Lean {_VERSION} in elan first")

    def _limits(self, export):
        # Single-threaded host only. On macOS deny process-fork, on Linux
        # seccomp rejects process creation. Set hard limits before exec.
        cpu = math.ceil(self.timeout)
        bytes_per_file = _MAX_EXPORT if export else _MAX_FILE
        for key, n in [(resource.RLIMIT_CORE, 0), (resource.RLIMIT_FSIZE, bytes_per_file),
                       (resource.RLIMIT_CPU, cpu), (resource.RLIMIT_NOFILE, 256)]:
            resource.setrlimit(key, (n, n))
        if sys.platform == "linux":
            resource.setrlimit(resource.RLIMIT_AS, (self.memory_mb * _MIB,) * 2)

    def run(self, cmd, *, export=None):
        if threading.active_count() != 1 or threading.current_thread() is not threading.main_thread():
            raise ExamError("unavailable", "run the examiner in a single-threaded process")
        tool, args, source, out = _arguments(cmd, export, self.memory_mb)
        if out and (self.cwd / out).exists():
            raise ValueError("sandbox output exists already")
        try:
            with TemporaryDirectory(prefix="exam-") as sub, TemporaryFile() as fp:
                work = Path(sub).resolve()
                for path in self.cwd.iterdir():
                    if path.name in (source, "input.terms") or re.fullmatch(_MODULE + r"\.olean", path.name):
                        if path.name == "input.terms" and path.lstat().st_size > _MAX_EXPORT:
                            raise ExamError("resource", "input data too large")
                        if not stat.S_ISREG(path.lstat().st_mode) or path.stat().st_nlink != 1:
                            raise ValueError("expected private regular files")
                        shutil.copyfile(path, work / path.name)
                if export:
                    target = work / export
                    target.touch()
                    writable = export
                else:
                    writable = "out"
                    (work / writable).mkdir()
                    target = work / writable / (out or "unused")
                command, env, fds = _launch(self.toolchain, work, writable, tool, args, fp)
                with subprocess.Popen(
                    command, cwd=work, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, start_new_session=True, pass_fds=fds,
                    preexec_fn=lambda: self._limits(export)
                ) as child:
                    try:
                        output = _receive(child, self.timeout, self.memory_mb, self.output_bytes)
                    finally:
                        if child.poll() is None:
                            try:
                                if sys.platform == "darwin":
                                    child.kill()
                                else:
                                    os.killpg(child.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                self._check(child.returncode, output)
                if out:
                    st = target.lstat()
                    if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1 or not st.st_size:
                        raise ExamError("rejected", "missing or invalid sandbox output")
                    if st.st_size > (_MAX_EXPORT if export else _MAX_FILE):
                        raise ExamError("resource", "file budget exhausted")
                    with (self.cwd / out).open("xb") as dest, target.open("rb") as src:
                        shutil.copyfileobj(src, dest)
                return output
        except (OSError, subprocess.SubprocessError, AttributeError) as exc:
            raise ExamError("unavailable", f"isolated execution failed: {exc}") from exc

    @staticmethod
    def _check(status, output):
        if not status:
            return
        if (output.startswith(("bwrap:", "sandbox-exec:")) or
                "failed to create thread" in output.lower()):
            raise ExamError("unavailable", output[:1000])
        exhausted = ("out of memory", "memory limit", "stack overflow", "heartbeat",
                     "deterministic timeout", "failed to map segment", "cannot allocate memory")
        if (status < 0 or status >= 128 or any(s in output.lower() for s in exhausted)):
            raise ExamError("resource", output[:1000] or "sandbox process terminated")
        raise ExamError("rejected", output[:4000] or "Lean rejected the submission")
