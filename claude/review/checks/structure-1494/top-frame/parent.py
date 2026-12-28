"""1494: the parent rule read from the top, checked against the machine.
A row y, read from the top down, is  1^{r1} [0 1^{r2}] [0 1^{r3}] ...  (r1 >= 1, the others >= 0).
Claim: both parents of y (wide rows; the two differ only at the bottom) read from the top down as
    top token:   r1 = 3q -> 1 (001)^(q-1)      [the step into y was G, parent is 1 shorter]
                 r1 = 3q+1 -> 11 (001)^q       [step was S, parent is 2 longer]
                 r1 = 3q+2 -> 101 (001)^q      [step was S]
    other tokens [0 1^r]: r = 3q -> 0 (001)^q ; 3q+1 -> 11 (001)^q ; 3q+2 -> 101 (001)^q
Check: for random x, y = F(x); rebuild the top of x from y by the rule and compare the top 3/4 of x."""
import random
from front import tick
def rule(y_top_down):
    out = []; i = 0; n = len(y_top_down); first = True
    while i < n:
        if not first:
            assert y_top_down[i] == 0; i += 1
        r = 0
        while i < n and y_top_down[i] == 1: r += 1; i += 1
        if i == n and not first and False: pass
        q, m = divmod(r, 3)
        if first:
            head = {0: [1] + [0,0,1]*(q-1), 1: [1,1] + [0,0,1]*q, 2: [1,0,1] + [0,0,1]*q}[m] if r else None
            first = False
        else:
            head = {0: [0], 1: [1,1], 2: [1,0,1]}[m] + [0,0,1]*q
        out += head
    return out
random.seed(5); bad = 0; tot = 0; g = 0
for _ in range(20000):
    n = random.randint(40, 90); x = [random.getrandbits(1) for _ in range(n-1)] + [1]
    y = tick(x); g += len(y) == n + 1
    xt = rule(y[::-1]); k = (3*n)//4; tot += 1
    if xt[:k] != x[::-1][:k]: bad += 1
print("rows", tot, "mismatches in the top three quarters", bad, "| share of G steps", g/tot, "(4/7 = %.4f)" % (4/7))
