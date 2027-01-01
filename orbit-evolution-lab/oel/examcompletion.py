"""Replay three public feasibility answers, without a client or an attempt journal."""
from hashlib import sha256
import json

from . import examdriver, examiner, examprompts
from .examsandbox import ExamError

HERE = examiner.HERE / "completion"
PROMPT = "0fd6cfebe64be64d9f33b9516de2708367a89b6e4bc5ddfba6c6ab69c0b889fc"
# Chosen by the examiner operator AFTER seeing the answers. These are
# witnesses of non-vacuity only. None was supplied to a proposing agent.
_WITNESSES = {"A": [[]], "B": [[1], [1, 0, 1, 1, 1]], "C": [[1], [0, 1], [], [0]]}


def inputs():
    raw = (examiner.HERE / "prompts.json").read_bytes()
    if sha256(raw).hexdigest() != PROMPT or json.loads(raw) != examprompts.examples():
        raise ValueError("the original rule prompt changed")
    initial = json.loads(raw)["initial"]
    task = initial["instructions"] + "\n\n" + initial["input"]
    rows = []
    for name in _WITNESSES:
        source = (HERE / (name + ".txt")).read_bytes()
        # Exclude the archive's terminal newline from visible response sizes.
        text = source.decode().removesuffix("\n")
        obj, reason = examdriver._parse_rule(text)
        if obj is None:
            raise ValueError(f"{name}: {reason}")
        rows.append((dict(id=name, sha256=sha256(source).hexdigest(),
                          characters=len(text), bytes=len(text.encode()),
                          obligations=len(obj["obligations"])), obj))
    return sha256(task.encode()).hexdigest(), rows


def replay():
    """Use the bare examiner. No repair, examples library, finder or task panel."""
    digest, rows = inputs()
    agents = []
    with examiner.library() as bank:
        for info, obj in rows:
            name = info["id"]
            info.update(witness="untested", data=None, diagnostic="")
            try:
                with examiner.admit(bank, obj) as session:
                    info["rule"] = "accepted"
                    data = _WITNESSES[name]
                    examiner.apply(session, [dict(code=0, data=data)])
                    info.update(witness="verified", data=data)
            except ExamError as err:
                # Never turn missing infrastructure or failed witness replay
                # into a verdict on the generic theorem.
                if "rule" in info or err.status != "rejected":
                    raise
                info.update(rule=err.status, diagnostic=examprompts._diagnostics(str(err)).split("\n")[0])
            agents.append(info)
    return dict(version=1, spent=0, credit=False, promptSHA256=digest,
                promptFileSHA256=PROMPT, model="Codex (inherited GPT-6)",
                settings="Fresh contexts, no tools by instruction, one reply, no effort override",
                witnessCode=0, witnessSource="manual after submission", agents=agents)


if __name__ == "__main__":
    print(json.dumps(replay(), ensure_ascii=False, indent=2))
