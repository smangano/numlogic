"""Recreate the Lean rank and verify the two finite phase-window tests.

From the repository root run python3 -B experiments/SmallMachine13814Windows.py.
No seed cutoff or orbit simulation is needed.
"""
import argparse

from SmallMachine13814Sync import F, LONG, P, Q, ROOT, ROWS, V, W, check_rows


def cut_state(x, width):
    """State reached after reading exactly width wires, including padding."""
    state = 0
    for j in range(width):
        state = ROWS[2 * state + ((x >> j) & 1)][0]
    return state


def first_window():
    """Assign each deleted nine-bit window the round of its deletion."""
    edges = {r: {F(r) % 512, F(r + 512) % 512}
             for r in range(512) if r % 32 not in P}
    live = set(edges)
    rank = [0] * 512
    depth = 0
    while True:
        lost = {r for r in live if not edges[r] & live}
        if not lost:
            break
        depth += 1
        for r in lost:
            rank[r] = depth
        live -= lost

    assert depth == 13 and len(live) == 17
    for r in live:
        rank[r] = 15
        assert cut_state(r, 9) == 2 and F(r) < 256 and F(r) in live
    assert max(rank[F(r) + 256] for r in live) == 8
    literal = "0x" + "".join(f"{v:x}" for v in reversed(rank))
    source = ROOT / "lean" / "SmallMachine13814Window.lean"
    assert literal in source.read_text()
    print("Lean rank matches. Layers:", depth, "survivors:", sorted(live))
    for seed, t in [(2073, 13), (32768, 15)]:
        x = seed
        for _ in range(t):
            assert x % 32 not in P
            x = F(x)
        assert x % 32 in P and t == max(13, seed.bit_length() - 1)
        print(f"{seed} first locks at tick {t}, value {x}.")


def later_windows():
    """Keep paths avoiding both extensions. Do not discard ending residues."""
    edges = {(i, r): {((i+1) % 6, F((r ^ Q[i]) + b) % 4096) for b in (0, 4096)}
             for i in range(6) for r in range(4096) if r % 32 not in (V[i], W[i])}
    live = set(edges)
    counts = [len(live)]
    rank = [[0] * 4096 for _ in range(6)]
    for layer in range(1, 21):
        keep = {v for v in live if edges[v] & live}
        for i, r in live - keep:
            rank[i][r] = layer
        live = keep
        counts.append(len(live))
    assert len(live) == 393
    print("Require a future:", counts)
    counts = [len(live)]
    for layer in range(21, 33):
        keep = {w for v in live for w in edges[v] if w in live}
        for i, r in live - keep:
            rank[i][r] = layer
        live = keep
        counts.append(len(live))
    print("Require a past:", counts)
    assert live == {(i, r) for i in range(6) for r in (0, 1, LONG[i])}
    for i, r in live:
        rank[i][r] = 33
        assert cut_state(r ^ Q[i], 12) == 2
        # Test the exact successor, without reduction modulo 4096.
        assert ((i+1) % 6, F(r ^ Q[i])) in live
    print("All 18 remaining windows end in C and map exactly to endings.")
    return rank


def certificate(rank):
    """Pack 64 six-bit ranks per line, high windows first within each phase."""
    phases = []
    for row in rank:
        chunks = [sum(row[j+k] << (6*k) for k in range(64)) for j in range(0, 4096, 64)]
        phases.append("  [\n" + ",\n".join(f"    0x{v:096x}" for v in reversed(chunks)) +
                      "\n  ] |>.foldl (fun n d => (n <<< 384) + d) 0")
    return """import SmallMachine13814Phase

/-! Six-bit window labels. Regenerate using
`python3 -B experiments/SmallMachine13814Windows.py --write-ranks`.
Each row is indexed from its least significant bits. The labels are
untrusted data. SmallMachine13814Pruning checks every local inequality. -/

namespace SmallMachine13814.Sync

private def packed : List Nat := [
""" + ",\n".join(phases) + """
]

def label (i : Phase) (r : Nat) : Nat :=
  (packed[i.val]'i.isLt >>> (6*r)) % 64

end SmallMachine13814.Sync
"""


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are checked.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-ranks", action="store_true", help="regenerate the Lean label table")
    args = parser.parse_args()
    check_rows()
    first_window()
    source = ROOT / "lean" / "SmallMachine13814Ranks.lean"
    data = certificate(later_windows())
    if args.write_ranks:
        source.write_text(data)
    assert source.read_text() == data
    print("All 24,576 phase labels match the Lean file.")
