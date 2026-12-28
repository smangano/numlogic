# Cheapest chain for the weak test, by depth (27 Dec 2026)

`cheapest.cpp` (see its header) finds, among the label words of paths of R from row 0 to their first row >= 2^k, the least clique number of the
word's own cut graph under the depth-k lift filter. Filter tables come from Codex's `symbolic_lifts.image(k)`:

    cd experiments/rigidity1494 && python3 -B -c "from symbolic_lifts import image
    for k in range(2,15):
        t,d=image(k); open('filter_%d.txt'%k,'w').write('%d %d\n'%(len(t),d)+'\n'.join(' '.join(map(str,r)) for r in t)+'\n')"
    g++ -O3 -march=native -o cheapest cheapest.cpp && ./cheapest filter_10.txt 10 10 150 55

`results.txt` holds the runs quoted on the board. In runs with a bound argument, an empty word and "complete words 0" mean no cheaper word exists
within the stated wait and length limits. Limits: words up to 158 labels, waits as stated. Three words were recomputed with a separate Python check.

Later the same day: `cheapest.cpp` now allows words of up to 255 labels; `cheapest_ret.cpp` is the same search with returns to row 0 kept
(Codex's request, 18:28 UTC). Same arguments.

20:30 UTC: `cheapest_all.cpp` (run with ALLW=1 and a bound) prints EVERY complete word whose clique is below the bound, without tightening the
pruning. `chrom_word.py k word...` recomputes a word's cut graph in Python and finds its chromatic number by SAT (colours of a largest clique fixed).
