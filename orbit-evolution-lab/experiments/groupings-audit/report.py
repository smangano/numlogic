"""Post-release summaries and small examples. No search, selection or scoring."""
import csv
import json
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path

import crosscheck
from audit import require

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from oel.grouping_product import scanner, tick


def summarize(out):
    by_id, by_method = defaultdict(list), defaultdict(Counter)
    with (HERE / 'results.csv').open() as file:
        for r in csv.DictReader(file):
            by_id[int(r['id'])].append(r)
            key = r['study'], int(r['cap']), r['method']
            by_method[key][int(r['seed'])] += int(r['status'] != 'open')

    words = {i: rows[0]['word'] for i, rows in by_id.items()}
    with (out / 'records.csv').open('x', newline='') as file:
        writer = csv.writer(file, lineterminator='\n')
        writer.writerow(['id', 'word', 'length', 'min_width', 'all_slots', 'domain_slots',
                         'open_slots', 'all_readers', 'domain_readers', 'fits_repeating_SGGG'])
        for i, rows in sorted(by_id.items()):
            word = words[i]
            statuses = Counter(r['status'] for r in rows)
            readers = defaultdict(set)
            for r in rows:
                readers[r['status']].add(r['reader'])
            width = int(rows[0]['min_width'])
            require(len(rows) == 180 and width == len(word) + 9, 'unexpected record')
            periodic = word in 'SGGG' * (len(word) // 4 + 2)
            writer.writerow([i, word, len(word), width, statuses['all'], statuses['domain'],
                             statuses['open'], len(readers['all']), len(readers['domain']),
                             int(periodic)])

    with (out / 'by_method.csv').open('x', newline='') as file:
        writer = csv.writer(file, lineterminator='\n')
        writer.writerow(['study', 'cap', 'method', 'slots', 'any_recovery', 'max_recovered',
                         *['seed_' + str(s) for s in range(8)]])
        for (study, cap, method), counts in by_method.items():
            writer.writerow([study, cap, method, len(counts), sum(v > 0 for v in counts.values()),
                             max(counts.values()), *[counts.get(s, '') for s in range(8)]])
    lengths = list(map(len, words.values()))
    print('Lengths (minimum, median, maximum):', min(lengths), statistics.median(lengths), max(lengths))
    print('Records containing GSSGGG:', sorted(i for i, w in words.items() if 'GSSGGG' in w))
    return by_id


def examples(by_id):
    graphs = json.loads((HERE / 'frozen.json').read_bytes())['graphs']
    require(by_id[1][0]['word'] == 'SGGG' * 10, 'wrong Lean witness word')
    # The preselected 29-state case from the expanded development study.
    slot = next(r for r in by_id[1] if (r['study'], r['method'], r['seed'], r['cap']) ==
                ('expanded', 'structure', '2', '64'))
    g = graphs[slot['reader']]
    for suffix in ['GSGS', 'GSSGGG']:
        covers = sorted(i for i, rows in by_id.items() if rows[0]['word'].endswith(suffix))
        require(not crosscheck.possible(g['moves'], g['edges'], suffix), 'unexpected path')
        print('29-state reader excludes', suffix, 'covering', covers)

    rows = [r for r in by_id[52] if r['status'] == 'domain']
    require(len(rows) == 2, 'unexpected width-only count')
    for r in rows:
        g = graphs[r['reader']]
        viable = crosscheck.possible(g['moves'], g['edges'], r['word'])
        print('Record 52, states:', r['states'], 'viable groups:', sorted(viable))
        for width in (4, 5):
            labels = crosscheck.starts(g['step'], g['label'], width)
            print('  from width', width, 'onward:', sorted(viable & labels))
        starts = []
        for x in range(16):
            q = 0
            for k in range(x.bit_length()):
                q = g['step'][q][(x >> k) & 1]
            if g['label'][q] in viable:
                starts.append(x)
        print('  viable below width 5:', starts)
        for x in starts:
            path = [x]
            for _ in r['word']:
                path.append(tick(scanner(1494), path[-1]))
            moves = ''.join({1: 'G', -2: 'S'}[b.bit_length() - a.bit_length()]
                            for a, b in zip(path, path[1:]))
            require(moves == r['word'], 'starting label survived but trace disagreed')
            print(' ', path, moves)


if __name__ == '__main__':
    examples(summarize(Path(sys.argv[1])))
