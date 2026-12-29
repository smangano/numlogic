"""Generate, kernel-check and replay the 82 outstanding exclusions.

Run under lake env from the repository root, after building CoverTree.
All generated Lean sources and logs are confined to the scratch directory.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

import build

HERE = Path(__file__).resolve().parent
FIELDS = ('record', 'moves', 'width', 'method', 'prefixes', 'largest_layer', 'retained_bits', 'sha256')


def emit(number, directory, full):
    source = directory / f'Long{number}.lean'
    with source.open('w', encoding='utf-8', newline='\n') as out:
        rows = build.generate(number, out, full=full)
    print(json.dumps([number, len(rows), len(rows) + 9, 'reachable' if full else 'compressed',
                      sum(map(len, rows)), max(map(len, rows)),
                      max(p.bit_length() for row in rows for p in row),
                      hashlib.sha256(source.read_bytes()).hexdigest()]))


def check(number, directory, stop, full):
    start = time.monotonic()
    deadline = min(stop, start + 600)
    module = f'Long{number}'
    log = directory / f'{module}.log'

    def run(command, limit=600):
        left = min(limit, deadline - time.monotonic())
        if left <= 0:
            raise TimeoutError('budget exhausted')
        # Each command is a direct child. subprocess.run kills and waits
        # for the timed-out child before a possible fallback is started.
        with log.open('a', encoding='utf-8') as out:
            print('+', *command, file=out, flush=True)
            result = subprocess.run(command, stderr=out, stdout=subprocess.PIPE,
                                    text=True, timeout=left)
            print(result.stdout, file=out)
            result.check_returncode()
            return result.stdout

    generate = [sys.executable, '-B', '-S', str(HERE / 'batch.py'), 'emit',
                str(number), str(directory)]
    if not full:
        try:
            stats = run(generate, limit=90)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
            print(f'Record {number} switching to reachable prefixes ({exc})', flush=True)
            full = True
    if full:
        stats = run(generate + ['--reachable'])
    row = json.loads(stats)
    source = directory / f'{module}.lean'
    obj = directory / f'{module}.olean'
    output = run(['lean', '-j1', '-s65536', '-T10000000', '-DmaxRecDepth=16384',
                  '-DwarningAsError=true', '-R', str(directory), '-o', str(obj), str(source)])
    report = f"'Sixth1494.Covers.exclude{number}' depends on axioms: [propext, Quot.sound]"
    if output.strip() != report:
        raise ValueError(f'Unexpected axiom report in {log}')
    replay = run(['leanchecker', '-v', module])
    if f'replaying {module}' not in replay.splitlines():
        raise ValueError(f'No kernel replay recorded in {log}')
    return row, time.monotonic() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--seconds', type=int, default=7200)
    parser.add_argument('--discover', action='store_true',
                        help='find covers instead of checking the committed manifest')
    args = parser.parse_args()
    if args.jobs < 1 or not 0 < args.seconds <= 7200:
        parser.error('expected positive jobs and a time limit from 1 to 7200 seconds')
    directory = args.directory.resolve()
    if directory == HERE:
        parser.error('use a scratch directory outside the checked-in covers')
    stop = time.monotonic() + args.seconds
    records = json.loads(build.FIXTURE.read_bytes())
    work = [r for r in records if r['id'] not in build.ESTABLISHED]
    if len(work) != 82 or len({r['id'] for r in work}) != 82:
        raise ValueError('Expected 82 records')
    manifest = HERE / 'remaining.csv'
    full = set()
    if not args.discover:
        with manifest.open() as f:
            full = {int(r['record']) for r in csv.DictReader(f) if r['method'] == 'reachable'}
    # Start with long words so a slow case cannot hold up all the others.
    work.sort(key=lambda r: -len(r['word']))
    results = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = {pool.submit(check, r['id'], directory, stop, r['id'] in full): r['id']
                 for r in work}
        for task in as_completed(tasks):
            number = tasks[task]
            try:
                row, seconds = task.result()
            except Exception as exc:
                print(f'FAILED record {number}: {exc}', file=sys.stderr, flush=True)
                diagnostic = directory / f'Long{number}.log'
                if diagnostic.exists():
                    print(diagnostic.read_text(errors='replace')[-2000:], file=sys.stderr)
                continue
            results.append(row)
            print(f'{len(results):2}/82 record {number:2} {row[3]} {row[4]:5} entries '
                  f'{seconds:.2f}s', flush=True)
    out = directory / 'remaining.csv'
    with out.open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(FIELDS)
        writer.writerows(sorted(results))
    if len(results) != len(work):
        raise SystemExit('Incomplete replay')
    if not args.discover and out.read_bytes() != manifest.read_bytes():
        raise SystemExit('Regenerated cover manifest differs from remaining.csv')


if __name__ == '__main__':
    if sys.argv[1:2] == ['emit']:
        emit(int(sys.argv[2]), Path(sys.argv[3]), sys.argv[4:] == ['--reachable'])
    else:
        main()
