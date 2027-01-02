Checks for the review of PR 181. All finite computation, no Lean proof.
- `lock.cpp <code>`: x and x/2 ticked together, largest excess width. This is a necessary condition for rule A4 (x <= B + M*y).
- `wide.cpp <code> 0`: the same when the partner may pause (rule B2), against no partner at all.
- `bi.cpp <code> m c0 p cap limit K G`: looks for a finite relation closed under the joint tick. Found none.
- `A4big.lean`: A4's frozen finder with larger limits, compiled with `lean -c` and `leanc`. Found none.
