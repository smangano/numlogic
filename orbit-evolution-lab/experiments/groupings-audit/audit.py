"""Evaluate frozen readers only. No dependencies on the search or its scoring."""
import csv
import json
import sys
from hashlib import sha256
from pathlib import Path

import crosscheck


def require(ok, message):
    if not ok:
        raise ValueError(message)


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':')).encode()


def start_labels(step, label, minimum):
    """Read at least minimum-1 arbitrary low bits, then any suffix, then 1."""
    frontier = {0}
    for _ in range(minimum - 1):
        frontier = {v for u in frontier for v in step[u]}
    seen, todo = set(frontier), list(frontier)
    while todo:
        u = todo.pop()
        for v in step[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    labels = {label[step[u][1]] for u in seen}
    if minimum == 0:
        labels.add(label[0])
    require(None not in labels, 'invalid canonical label')
    return labels


def forward(moves, edges, word):
    """Propagate all paths, retaining a bit per originating vertex."""
    masks = [1 << i for i in range(len(moves))]
    for letter in word:
        gain = {'G': 1, 'S': -2}[letter]
        after = [0] * len(moves)
        for u, v in edges:
            if moves[u] == gain:
                after[v] |= masks[u]
        masks = after
    live = 0
    for mask in masks:
        live |= mask
    return {i for i in range(len(moves)) if live & (1 << i)}


def check_reader(table, records):
    step, label = table['step'], table['label']
    moves, edges = table['moves'], table['edges']
    starts = {}
    for minimum in {0} | {r['min_width'] for r in records}:
        s = start_labels(step, label, minimum)
        require(s and s == crosscheck.starts(step, label, minimum), 'width checks disagree')
        starts[minimum] = s
    require(starts[0] == set(range(len(moves))), 'unreachable graph label')
    decisions = []
    for r in records:
        live = forward(moves, edges, r['word'])
        require(live == crosscheck.possible(moves, edges, r['word']), 'path checks disagree')
        domain = starts[r['min_width']]
        decisions.append('all' if not live else 'domain' if live.isdisjoint(domain) else 'open')
    return decisions


def fixture(path, expected):
    records = json.loads(path.read_bytes())
    require(len(records) == 91, 'wrong number of records')
    for i, row in enumerate(records, 1):
        require(set(row) == {'id', 'word', 'min_width'} and type(row['id']) is int and
                row['id'] == i and isinstance(row['word'], str) and row['word'] and
                set(row['word']) <= set('GS') and type(row['min_width']) is int and
                row['min_width'] >= 0, 'unsupported record')
    projection = [[r['word'], r['min_width']] for r in records]
    require(sha256(canonical(projection)+b'\n').hexdigest() == expected, 'custody mismatch')
    return records


def evaluate(frozen, source, output):
    obj = json.loads(frozen.read_bytes())
    records = fixture(source, obj['fixture_digest'])
    slots, graphs = obj['slots'], obj['graphs']
    require(len(slots) == 180 and len(graphs) == 28 and
            {s['reader'] for s in slots} == set(graphs), 'roster mismatch')
    decisions = {}
    for uid, g in graphs.items():
        reader = {key: g[key] for key in ('step', 'moves', 'label')}
        require(sha256(canonical(reader)).hexdigest() == uid, 'changed reader')
        decisions[uid] = check_reader(g, records)
    # No output until both independent checks have agreed on every case.
    columns = 'study method seed cap states reader proof id word min_width status'.split()
    with output.open('x', encoding='ascii', newline='') as file:
        csvout = csv.DictWriter(file, fieldnames=columns, lineterminator='\n')
        csvout.writeheader()
        for slot in slots:
            row = {k: slot[k] for k in columns[:7]}
            for record, status in zip(records, decisions[slot['reader']], strict=True):
                csvout.writerow(dict(row, **record, status=status))
    print('Complete table SHA-256:', sha256(output.read_bytes()).hexdigest())


if __name__ == '__main__':
    evaluate(*map(Path, sys.argv[1:]))
