"""What a linear wait with LOW bits aligned would need (Claude, bad-cop reply 2026-12-16).

Seed x = H*2^V - 1.  For t <= V,  T^t(x) = 3^t*H*2^(V-t) - 1, and the columns above the
end of x hold the leading bits of 3^t*H - 1.  The high-aligned argument transfers only
at ticks t where those columns contain q consecutive ones.  The script counts, for each
q, the ticks t <= 4000 (H = 1) at which they do NOT, and the longest stretch of
consecutive ticks at which they do.     python3 -B claude-review/checks/low_wait_digits.py
"""
for q in (3, 5, 8, 10, 12):
    bad, best, cur, last_bad = 0, 0, 0, 0
    p = 1
    for t in range(1, 4001):
        p *= 3
        above = (p - 1) >> t if p.bit_length() > t else 0      # bits at columns >= width of x
        ok = ('1'*q) in bin(above)[2:]
        if ok:
            cur += 1
            best = max(best, cur)
        else:
            bad, cur, last_bad = bad+1, 0, t
    print(f"q={q:2}: ticks without a run of {q} ones above the seed: {bad:4} of 4000 "
          f"(last at t={last_bad}); longest all-good stretch {best}")
