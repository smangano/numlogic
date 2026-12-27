"""Optional plot of cuts.csv, using Matplotlib."""

import csv
from collections import defaultdict
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
from matplotlib import pyplot as plt

folder = Path(__file__).resolve().parents[2] / "results" / "rigidity1494" / "coarsened"
rows = defaultdict(list)
with (folder / "cuts.csv").open() as source:
    for row in csv.DictReader(source):
        rows[int(row["n"])].append({k: int(v) for k, v in row.items()})

ink = "#162d48"
slate = "#476078"
series = [
    ("exact", "Exact reachable set", ink, "o", "-"),
    ("subset", "No cut may grow", "#be5a18", "s", "--"),
    ("final", "Best at each width", "#007c71", "D", "-"),
]
mpl.rcParams.update({"font.size": 11, "text.color": ink, "axes.labelcolor": ink})
fig, (left, right) = plt.subplots(
    1, 2, figsize=(12, 5.25), sharey=True, gridspec_kw={"width_ratios": [1, 1.5]}
)
fig.subplots_adjust(left=0.08, bottom=0.14, top=0.72, right=0.98, wspace=0.11)
fig.text(0.055, 0.91, "How much do the proofs for 1494 remember?", size=19, weight="bold")
for ax, title, xlabel in [
    (left, "Peak states at each starting width", "Starting width in bits"),
    (right, "Where the memory goes at width 20", "Bits read from the low end"),
]:
    ax.set_title(title, loc="left", fontweight="bold", fontsize=12, pad=9)
    ax.set_xlabel(xlabel, labelpad=8)
    ax.set_ylim(0, 600)
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#dbe4eb", linewidth=0.9)
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0, pad=5, colors=slate)
left.set_xticks(sorted(rows))
left.set_ylabel("Distinct states", labelpad=8)
right.set_xticks([0, 5, 10, 15, 20, 25, 30, 35, 41])
right.set_xlim(-0.75, 42)
right.axvline(20, ls=":", color=slate)
right.text(20.6, 510, "Starting width", color=slate, size=10)
for field, name, color, marker, ls in series:
    peaks = [max(r[field] for r in rows[n]) for n in sorted(rows)]
    left.plot(sorted(rows), peaks, marker=marker, lw=2, color=color, label=name, ls=ls, ms=5)
    y = [r[field] for r in rows[20]]
    k = y.index(max(y))
    right.plot(range(len(y)), y, color=color, lw=2.2, ls=ls)
    right.plot(k, y[k], marker=marker, ms=6, color=color)
    right.annotate(
        str(y[k]),
        (k, y[k]),
        xytext=(39, 6) if field == "subset" else (0, 10),
        textcoords="offset points",
        ha="center",
        color=color,
        fontweight="bold",
    )
fig.legend(loc="upper left", bbox_to_anchor=(0.045, 0.89), ncol=3, frameon=False, columnspacing=2)
fig.savefig(folder / "memory.png", dpi=160)
