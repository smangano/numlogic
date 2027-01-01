"""One account-local synthetic pilot. No command here creates an approval."""
from hashlib import sha256
import json
import os
from pathlib import Path
import pwd
import secrets
import stat
import sys
from tempfile import TemporaryDirectory

from . import examattempt, examcalibration as cal, examdriver, examiner, examfake
from . import examhttp, exammeter, exampilotreport, examprompts, weighted_kernel

LAB = Path(__file__).resolve().parents[1]
ARCHIVE = LAB / "examples/d2/examiner/pilot.json"
ARCHIVE_SHA256 = "06b60fab22ecd7faaefded3ad57f8dca110383bb720296f9c430d63ab7d1b900"
FREEZE = ARCHIVE.parent / "offline/pilot.json"
LIMIT = 3_584_000
# Fixed inputs, including the launcher and the dependencies of the shared
# examiner. Do not walk the repository, read a split, or hash a private run.
_MODULES = ("__init__", "d222tasks", "d222d", "scanner", "weighted_kernel",
            "examattempt", "examcalibration", "examdriver", "examfake", "examhttp",
            "examiner", "exammeter", "exampilot", "exampilotreport", "examprobe",
            "examprompts", "examsandbox", "examsearch")
_LEAN = ("ExamExport", "ExamReplay", "ExamLP", "ExamGrowing")


class Refused(RuntimeError):
    """Only fixed, non-sensitive launcher messages belong here."""


def _digest(raw):
    return sha256(raw).hexdigest()


def _encode(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()


def _revision():
    """Content revision survives merges that only touch the board or docs."""
    names = ["model_pilot.py", "../lean-toolchain",
             *("oel/"+name+".py" for name in _MODULES),
             *("lean/"+name+".lean" for name in _LEAN)]
    parts = {name: _digest((LAB / name).read_bytes()) for name in names}
    for name in _LEAN:
        if _digest(examiner.helper(name)) != parts["lean/"+name+".lean"]:
            raise Refused("Examiner helpers differ from the working tree.")
    for name in examiner.CORE:
        parts["core/"+name] = _digest(weighted_kernel._core(name))
    return _digest(_encode(parts))


def manifest():
    """A deterministic candidate for independent review. No write side effects."""
    b = cal.BUDGET
    # Check the actual checked-in examples as well as the dynamic renderer,
    # whose implementation and feedback limits are part of the source hash.
    prompts = FREEZE.with_name("prompts.json").read_bytes()
    if json.loads(prompts) != examprompts.examples(warmup=True):
        raise Refused("The prompt examples differ from the renderer.")
    if (b["model"] != examhttp.MODEL or b["pilot"] != 4 or b["arms"] != 2 or
            b["calls"] != b["ruleTurns"] + b["searchTurns"] or
            cal.estimate(4) != LIMIT):
        raise Refused("The pilot contract changed.")

    def stage(prefix):
        return dict(turns=b[prefix+"Turns"], input=b[prefix+"Input"],
                    firstOutput=b[prefix+"FirstOutput"], output=b[prefix+"Output"])

    arms = [dict(pair=p, arm=a) for p, a in examdriver._schedule("pilot")]
    return dict(version=2, stage="offline-warmup", sourceSHA256=_revision(),
                stopAttemptOnIncomplete=True, stopAfterInitialIncomplete=2,
                promptsSHA256=_digest(prompts), model=b["model"], inputRate=b["inputRate"],
                outputRate=b["outputRate"], limitMicros=LIMIT, maxCalls=len(arms)*b["calls"],
                table=0, arms=arms, rule=stage("rule"), finder=stage("search"),
                transport=dict(host=examhttp.HOST, countPath=examhttp.COUNT_PATH,
                               createPath=examhttp.CREATE_PATH, timeoutSeconds=examhttp.TIMEOUT,
                               maxRetries=0, cache="explicit-no-breakpoints",
                               reasoning="medium", tier="default", format="text"),
                toolchain=weighted_kernel._PIN)


def verify():
    frozen = FREEZE.read_bytes()
    if frozen != _encode(manifest()):
        raise Refused("Pilot revision, prompts, schedule or contract differ from the freeze.")
    return frozen


def _home():
    # A different checkout, working directory, HOME or XDG setting must not
    # turn the campaign into another run. There is no path flag for live use.
    return Path(pwd.getpwuid(os.getuid()).pw_dir) / ".numlogic-oel"


def _private(path, mode):
    try:
        entry = path.lstat()
    except FileNotFoundError:
        raise Refused("Required private pilot directory or file is missing.") from None
    if entry.st_uid != os.getuid() or entry.st_mode != mode:
        raise Refused("The private pilot directory or file has unsafe permissions.")


def _live_path():
    root = _home()
    _private(root, stat.S_IFDIR | 0o700)
    return root / "synthetic-pilot-v1.sqlite"


def _execute(path, frozen, client, *, live):
    """Both modes go through the same journal, scheduler, meter and Lean checks."""
    with exammeter.journal(path, "live-pilot" if live else "pilot", LIMIT) as db:
        with db:
            examattempt.init_journal(db)
            db.execute("CREATE TABLE pilot_manifest(digest TEXT, manifest BLOB)")
            db.execute("INSERT INTO pilot_manifest VALUES (?, ?)", (_digest(frozen), frozen))
        # Library construction happens after claiming the only ledger. On
        # interruption the existing ledger, including any open hold, is final.
        with examiner.library() as bank:
            result = examdriver._drive(db, "pilot", bank, client)
    if not live:
        examdriver._check(result, examattempt.history(path))
        examdriver._check_prompts(exammeter.inspect(path)["calls"])
    return exampilotreport.build(path)


def _approved_path(frozen):
    path = _live_path()
    if os.path.lexists(path):
        raise Refused("A live journal already exists. No restart is permitted.")
    approval = path.with_name("approved.json")
    _private(approval, stat.S_IFREG | 0o600)
    if approval.read_bytes() != frozen:
        raise Refused("The approved manifest does not match this revision.")
    return path


def _launch():
    if examhttp._ci():
        raise Refused("The live pilot is disabled in CI.")
    frozen = verify()
    if json.loads(frozen)["stage"] != "synthetic":
        raise Refused("This revision is for offline rehearsals only.")
    path = _approved_path(frozen)
    # This is the only credential lookup. Remove it from the process
    # environment before any sandbox is started. No .env, argv or prompt.
    key = os.environ.pop("OPENAI_API_KEY", None)
    if not key:
        raise Refused("Missing runtime credential.")
    client = examhttp.ResponsesClient(key)
    return _execute(path, frozen, client, live=True)


def _export():
    path = _live_path()
    _private(path, stat.S_IFREG | 0o600)
    report = exampilotreport.build(path)
    # Keep old aggregate reports readable without reauthorizing their launcher.
    digest = report["manifestSHA256"]
    expected = (_digest(ARCHIVE.read_bytes()) if digest == ARCHIVE_SHA256 else _digest(verify()))
    if report["mode"] != "live" or digest != expected:
        raise Refused("The journal does not match this pilot.")
    return report


def rehearse():
    """Exercise the production HTTP serialization with no sockets or credentials."""
    frozen = verify()
    with TemporaryDirectory(prefix="oel-wire-") as tmp:
        path = Path(tmp)/"fake.sqlite"
        wire = examfake.Wire()
        client = examhttp.ResponsesClient(secrets.token_hex(24), connection_factory=wire)
        report = _execute(path, frozen, client, live=False)
        if wire.counts != wire.generations or wire.generations != report["totals"]["calls"]:
            raise Refused("Unexpected rehearsal wire counts.")
        return report


def main(args):
    """Never print raw provider output, local exceptions, headers, paths or requests."""
    try:
        if args in ([], ["--check"]):
            print("Offline validation only. Manifest SHA-256", _digest(verify()))
            return 0
        if args == ["--rehearse"]:
            report = rehearse()
        elif args == ["--report"]:
            report = _export()
        elif args == ["--run"]:
            report = _launch()
        else:
            raise Refused("Select one of --check, --rehearse, --report or --run.")
        print(_encode(report).decode(), end="")
        return 0 if report["status"] == "completed" else 1
    except Refused as err:
        print(str(err), file=sys.stderr)
    except (Exception, KeyboardInterrupt):
        print("Pilot stopped. Check local prerequisites and inspect any journal. Do not restart.",
              file=sys.stderr)
    return 1
