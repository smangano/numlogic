"""Optional visualization of all 2,016 decisions from six-bit-pairs.csv."""

import csv
from collections import Counter
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.patches import Rectangle

folder = Path(__file__).resolve().parents[2] / "results" / "rigidity1494"
with (folder / "six-bit-pairs.csv").open() as f:
    rows = list(csv.DictReader(f))

# Use natural integer order on each axis. The triangles are different tests.
colors = ["#ffffff", "#d2dbe7", "#bce6dc", "#285887", "#e0712e", "#a62c54"]
labels = [
    "",
    "Together in saved proof",
    "May merge individually",
    "Forced in one exchange",
    "Forced after 2–4 exchanges",
]
cells = [[0] * 64 for _ in range(64)]
counts = {19: Counter(), 29: Counter()}
for r in rows:
    a, b = int(r["a"]), int(r["b"])
    for c, x, y in [(19, b, a), (29, a, b)]:
        d = int(r[f"swaps{c}"] or 0)
        kind = 1 if r["group_a"] == r["group_b"] else 2 if d == 0 else 3 if d == 1 else 4
        counts[c][kind] += 1
        cells[y][x] = 5 if c == 29 and d else kind

ink = "#172e46"
fig = plt.figure(figsize=(11.7, 7.55), facecolor="white")
fig.text(
    0.043, 0.93, "Which six-bit prefixes must 1494 distinguish?", size=20, weight="bold", color=ink
)
fig.text(
    0.044,
    0.883,
    "All starts from 0 to 16,383  /  2,016 unordered pairs tested at each ceiling",
    color="#455b73",
    size=12,
)
ax = fig.add_axes([0.04, 0.08, 0.51, 0.735])
ax.imshow(cells, cmap=ListedColormap(colors), vmin=0, vmax=5, interpolation="nearest")
ax.set_xticks([0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 63])
ax.set_yticks([0, 5, 10, 15, 20, 25, 30, 35, 40, 44, 47, 50, 55, 60, 63])
ax.tick_params(labelsize=9, colors=ink, length=0, pad=4, top=True, labeltop=True)
ax.spines[:].set_visible(False)
for y in (44, 47):
    ax.add_patch(Rectangle((4.35, y - 0.65), 1.3, 1.3, fill=False, lw=1.25, edgecolor=colors[5]))
for c, top, title in [
    (19, 0.781, "Above diagonal   /   19 bits"),
    (29, 0.443, "Below diagonal   /   29 bits"),
]:
    fig.text(0.588, top, title, fontsize=14, color=ink, weight="bold")
    for j in range(1, 5):
        y = top - 0.060 * j
        color = colors[5 if c == 29 and j == 4 else j]
        fig.add_artist(
            Rectangle((0.59, y - 0.001), 0.016, 0.025, transform=fig.transFigure, fc=color)
        )
        fig.text(
            0.618,
            y,
            labels[j] if (c, j) != (29, 4) else "Forced in two exchanges",
            size=11,
            color=ink,
        )
        fig.text(0.952, y, f"{counts[c][j]:,}", ha="right", weight="bold", size=12, color=ink)
fig.text(
    0.588,
    0.103,
    "Only 5 with 44 and 5 with 47 are forced at 29 bits.\nIndividually safe merges can conflict.",
    fontsize=11,
    color="#455b73",
    linespacing=1.42,
)
fig.savefig(folder / "six-bit-pairs.png", dpi=160)
