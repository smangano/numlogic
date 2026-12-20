"""Render a checked M07 record without running the rules again."""


_SYMBOLS = {"add": "+", "and": "&", "or": "|", "xor": "^", "shl": "<<", "shr": ">>"}


def _expr(node):
    """Keep both operands of every original operation, including identities."""
    if not isinstance(node, list):
        return str(node)
    op, left, right = node
    if op == "parity":
        return f"({_expr(left)} if x & 1 else {_expr(right)})"
    return f"({_expr(left)} {_SYMBOLS[op]} {_expr(right)})"


def _sweep_table(doc):
    parent, child = (doc["pair"][side]["name"] for side in ("parent", "child"))
    yield "## Across all starts"
    yield ""
    yield (f"A rule passes if every start from 2 through {doc['cutoff'] - 1} reaches a value strictly below "
           "its starting value by the deadline. A miss gives the smallest failing seed. These checks use no width cap.")
    yield ""
    yield f"| Deadline | {parent} (parent) | {child} (child) |"
    yield "|---:|---|---|"
    for row in doc["sweeps"]:
        a, b = ("Pass" if seed is None else f"Miss at {seed}" for seed in (row["parent"], row["child"]))
        yield f"| {row['deadline']} | {a} | {b} |"
    # A later deadline may rescue one seed while another still fails.
    for earlier, later in zip(doc["sweeps"], doc["sweeps"][1:]):
        for side in ("parent", "child"):
            first, next_miss = earlier[side], later[side]
            if first is not None and next_miss is not None and first != next_miss:
                yield ""
                yield (f"At tick {later['deadline']}, seed {first} has already descended under "
                       f"{doc['pair'][side]['name']}, but seed {next_miss} still misses the deadline.")


def _event(trace):
    tick, states = trace["ticks"], trace["states"]
    last = states[-1]
    if trace["stop_reason"] == "descent":
        return f"The first descent reaches {last['value']} at tick {tick}."
    if trace["cycle"]:
        cycle = trace["cycle"]
        return (f"The transition `{states[-2]['value']} → {last['value']}` from tick {tick - 1} to tick {tick} "
                f"returns to the state at tick {cycle['entry_tick']}. "
                f"This cycle has period {cycle['period']} and repeats forever without descent.")
    if trace["stop_reason"] == "bit_limit":
        return (f"At tick {tick} the state needs {len(last['binary'])} bits. "
                "Crossing the width limit alone leaves eventual descent unresolved.")
    return f"Observation ended at tick {tick} without a descent or repeat."


def _display(digits, limit):
    return digits if len(digits) <= limit else digits[:12] + "…" + digits[-12:]


def _trace_table(trace, deadlines):
    end = trace["ticks"]
    keep = {0, 1, 2, 3, *deadlines, end - 1, end}
    if trace["cycle"]:
        keep.add(trace["cycle"]["entry_tick"])
    yield "| Tick | Integer | Bits | Binary (most significant bit first) |"
    yield "|---:|---:|---:|---|"
    for row in trace["states"]:
        if end <= 10 or row["tick"] in keep:
            bits = 0 if row["value"] == "0" else len(row["binary"])
            yield (f"| {row['tick']} | {_display(row['value'], 30)} | {bits} "
                   f"| `{_display(row['binary'], 56)}` |")


def markdown(document: dict) -> str:
    """Summarize the exact sweeps, then show observations and any separate argument."""
    pair = document["pair"]
    parent, child, edit = pair["parent"], pair["child"], pair["edit"]
    number = document["number"]
    limits = document["traces"][0]
    deadlines = [row["deadline"] for row in document["sweeps"]]
    lines = [
        f"# Pair {number} · Proposal {document['proposal']}", "",
        f"**{parent['name']} → {child['name']}** · {edit['kind'].replace('_', ' ')} "
        f"`{edit['before']}` → `{edit['after']}` at path `{edit['path']}` in `{parent['format']}`.", "",
        "~~~text", f"Parent   {_expr(parent['expr'])}", f"Child    {_expr(child['expr'])}", "~~~", "",
        "The expressions use Python integer operators. In the path, 0 selects the operator, "
        "1 the left operand and 2 the right operand.", "",
        *_sweep_table(document), "",
        "## Individual starts", "",
        f"Each trace stops at the first descent, repeat, state wider than {limits['max_bits']} bits "
        f"or tick {limits['horizon']}. The tables show selected ticks. "
        "Where an ellipsis appears, the JSON file saved by `--output` retains every digit.",
    ]
    for trace in document["traces"]:
        name = pair[trace["side"]]["name"]
        lines.extend([
            "", f"### {name} · Seed {trace['seed']}", "",
            f"**Descent by tick {trace['deadline']}? {trace['answer'].capitalize()}.** {_event(trace)}", "",
            *_trace_table(trace, deadlines),
        ])
        proof = trace["proof"]
        if proof and proof.get("source"):
            title = {"checked_doubling": "Checked doubling conditions",
                     "checked_blocks": "Checked growing block"}.get(proof["kind"], "Written argument")
            lines.extend(["", f"#### [{title}]({proof['source']})", ""])
            if proof["checker"]:
                lines.extend([f"Python checks the hypotheses with `{proof['checker']}`.", ""])
            lines.extend(f"- {condition}" for condition in proof["hypotheses"])
            lines.append("")
            lines.extend(f"{i}. {step}" for i, step in enumerate(proof["argument"], 1))
    lines.extend([
        "", "## Check the mathematics", "",
        "In the exported directory, use a trusted copy of the included Python checker. "
        "It checks the edit, deadlines, traces and any growth certificate directly from the rules. "
        "It does not authenticate the historical identity or verify the prose.", "",
        "~~~sh", "python3 -I check_witness.py witness.json", "~~~", "",
        "## Replay", "", "For an exact historical comparison, use a fresh directory from `orbit-lab/`.", "",
        "~~~sh", "mkdir -p runs", f"{document['replay']} --output runs/{number}",
        f"python3 -B -m orbitlab explain --verify runs/{number}/witness.json", "~~~", "",
    ])
    return "\n".join(lines)
