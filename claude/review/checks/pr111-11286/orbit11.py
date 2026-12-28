from m11286 import scan
x = 11; rows = []
T = 12000
for t in range(T):
    out, D = scan(x); rows.append((x.bit_length(), D)); x = sum(e << k for k, e in enumerate(out[1:]))
for a, b in ((0,1500),(1500,3000),(3000,6000),(6000,9000),(9000,12000)):
    seg = rows[a:b]; n = len(seg)
    print(f"ticks {a}-{b}: width {seg[0][0]} -> {seg[-1][0]}, mean D {sum(d for _,d in seg)/n:.2f}, mean D/width {sum(d/w for w,d in seg)/n:.4f}, share with D > K for K = 0,2,5,10,20,40: " + " ".join(f"{sum(d>K for _,d in seg)/n:.3f}" for K in (0,2,5,10,20,40)))
