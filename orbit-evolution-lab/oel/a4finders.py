"""Public-only, offline A4 engineering trial. The rule comes byte-for-byte from PR 181."""
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from time import monotonic

from . import a4pack, examfeedback as prior, examiner as gate, examsandbox as box
from .a4trace import HERE, TARGETS, CONTROLS
from .examsandbox import ExamError

RULE = prior.HERE / "A4-rule-3.txt"
PIN = "995fbd3a987831cafe5ebc97c3f0a98123cb74fbbfebd364c3f5c34ac92fe06c"
THEOREM = "1523fb2b32392aff3c83dacba3913c522a8b38d483e621e18bd6d64109ced2b9"
METHODS = ("iris", "cedar", "mica", "predicates")
CODES = TARGETS + CONTROLS
LAB = Path(__file__).resolve().parents[1]
SECONDS, MIB = 30, 2048


def sha(file):
    return sha256(file.read_bytes()).hexdigest()


def pins():
    return {name: sha(HERE / name) for name in
            [*(m+".cpp" for m in METHODS), "brief.md", "protocol.md", "trace.txt", "traces.json"]}


def check():
    if sha(RULE) != PIN or pins() != gate.load(HERE/"sources.json"):
        raise ValueError("A4 or finder sources changed")
    return prior.rule(gate.load(RULE))


@contextmanager
def admitted():
    rule = check()
    with gate.library() as bank, gate.admit(bank, rule) as session:
        if session[1] != THEOREM:
            raise ValueError("different proof")
        yield session


def verify(session, code, data):
    if code not in CODES or session[1] != THEOREM:
        raise ValueError("only the four predeclared A4 instances")
    if code == 37550:
        # The one author example is outside the normal public whitelist.
        prior._instance(session, code, data)
    else:
        prior.prior._bounded(session, dict(code=code, data=data))


def limits():
    for k, n in [(resource.RLIMIT_CORE, 0), (resource.RLIMIT_CPU, SECONDS),
                 (resource.RLIMIT_FSIZE, 2 << 20)]:
        resource.setrlimit(k, (n, n))
    if sys.platform == "linux":
        resource.setrlimit(resource.RLIMIT_AS, (MIB << 20,)*2)


def command(exe, code, fp):
    """Staged native search sees only the integer argument and runtime libraries."""
    if sys.platform == "darwin":
        profile = """(version 1)
(deny default (with no-log))
(import "dyld-support.sb")
(allow process-exec (literal (param "EXE")))
(allow file-read* (literal (param "EXE")) (subpath "/System/Library") (subpath "/usr/lib"))
(allow file-write-data (literal (param "LOG")))
"""
        return ["/usr/bin/sandbox-exec", "-D", f"EXE={exe}", "-D", f"LOG={exe.parent/'log'}",
                "-p", profile, str(exe), str(code)], ()
    if sys.platform != "linux":
        raise ExamError("unavailable", "requires sandbox-exec or bubblewrap")
    box._linux_filter(fp)
    args = ["/usr/bin/bwrap", "--unshare-all", "--die-with-parent", "--disable-userns",
            "--cap-drop", "ALL"]
    for lib in ("/lib", "/lib64", "/usr/lib", "/usr/lib64", "/etc/ld.so.cache"):
        if Path(lib).exists():
            args.extend(("--ro-bind", lib, lib))
    return [*args, "--ro-bind", str(exe), "/finder", "--seccomp", str(fp.fileno()),
            "--", "/finder", str(code)], (fp.fileno(),)


def run_child(exe, code, record, graph=None):
    # Only the trusted evidence converter reads the graph on stdin.
    if code not in CODES:
        raise ValueError("not an experiment table")
    with TemporaryFile() as bpf, TemporaryFile() as inp, (exe.parent/"log").open("w+b") as log:
        if graph is None:
            args, fds = command(exe, code, bpf)
            wd = exe.parent
        else:
            args, fds = [sys.executable, "-B", "-S", "-m", "oel.a4pack", str(code)], ()
            wd = LAB
            inp.write(graph.encode())
            inp.seek(0)
        start = monotonic()
        with subprocess.Popen(args, env={"LANG": "C.UTF-8"}, cwd=wd, pass_fds=fds,
                              stdin=inp, stdout=subprocess.PIPE, stderr=log,
                              preexec_fn=limits, start_new_session=True) as proc:
            try:
                text = box._receive(proc, SECONDS, MIB, 1 << 20)
            finally:
                if proc.poll() is None:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                proc.wait()
                key = "searchSeconds" if graph is None else "conversionSeconds"
                record[key] = round(monotonic()-start, 3)
                log.seek(0)
                stderr = log.read().decode(errors="replace")
                if graph is None:
                    record["log"] = stderr.splitlines()
        if proc.returncode:
            if graph is not None or stderr.startswith(("sandbox-exec:", "bwrap:")):
                raise ExamError("unavailable", stderr[:500] or "converter failed")
            box.Runner._check(proc.returncode, stderr)
        return text


def attempt(session, exe, code):
    item = dict(code=code, stage="search", status="pending")
    try:
        graph = run_child(exe, code, item)
        if graph.strip() in ("", "NONE"):
            item.update(status="miss")
            return item
        item.update(graph=graph, stage="conversion")
        raw = run_child(exe, code, item, graph)
        pack = json.loads(raw)
        if pack["status"] != "candidate":
            item.update(pack)
            return item
        data = gate.validate_data(pack["data"])
        item.update(stage="evidence", data=data)
        prior.retry(lambda: verify(session, code, data), item)
        item.update(status="proved")
    except ExamError as exc:
        if exc.status not in ("miss", "resource", "rejected"):
            raise
        item.update(status=exc.status, diagnostic=str(exc)[:500])
    return item


def execute():
    out = dict(version=1, rule=PIN, theorem=THEOREM, spent=0, credit=False,
               targets=TARGETS, controls=CONTROLS, seconds=SECONDS, mib=MIB,
               sources=sha(HERE/"sources.json"), methods=[])
    with admitted() as session:
        for name in METHODS:
            cases = []
            with TemporaryDirectory(prefix="a4-") as tmp:
                exe = Path(tmp).resolve() / "finder"
                subprocess.run(["c++", "-std=c++17", "-O2", str(HERE/(name+".cpp")),
                                "-o", str(exe)], check=True)
                for code in CODES:
                    case = attempt(session, exe, code)
                    print(name, code, case["stage"], case["status"],
                          case.get("searchSeconds"), file=sys.stderr, flush=True)
                    cases.append(case)
            out["methods"].append(dict(name=name, cases=cases))
    return out


if __name__ == "__main__":
    if sys.argv[1:] != ["--run"]:
        raise SystemExit("use --run for the four frozen public cases")
    print(json.dumps(execute(), ensure_ascii=False, separators=(",", ":")))
