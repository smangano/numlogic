# Iris

I built candidate graphs from the mandatory lag edges and their successive paired scanner images. Vertices are grouped by the bit width of the least bound along zero-y edges, optionally including widths after scanning x from each of its three states. I varied the incoming scanner information retained at a vertex and used width caps of 16, 22 and 32. These caps limit which edges enter the search.

When the full graph failed simulation, I treated it as a pool of optional edges. Starting again with the mandatory edges, I grew a subgraph and its simulation together. Each new edge creates obligations for existing simulation rows and vice versa. Restarts vary which successor to use and penalize rows that previously got stuck. For pools of at most 39 states I also tried adding every edge to a nonzero state compatible with the computed bounds. Before returning a graph I rechecked the full simulation, including two flush symbols, and greedily removed edges or merged states while rechecking.

## Development observations

* Both targets returned `NONE`. The capped graphs typically stabilized, but none passed simulation. Sparse construction repeatedly encountered a required edge with no compatible successor after earlier choices. On 40554 three settings reached 56 rounds and used the last graph as their pool.
* Earlier trials tracking the signed difference in one counts across the lag or splitting states along excessive zero-y paths ran into counter, graph size or local time limits. I left those variants out of the finder.
* The reduced graphs for 321 and 37550 had five states each and respectively 20 and 13 edges. A separate local enumeration confirmed the bounds and simulation conditions on both.

These are development checks. The parent handles conversion, kernel checks and replay. The choices of pools, flush paths and successors are incomplete, so the misses do not exclude a regular relation.
