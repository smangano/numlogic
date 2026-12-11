import CollatzTiltedDensity

/-!
# Certifying a family with sparse low binary digits

A finite successful prefix at k persists on all parameters congruent
to k modulo 2^(j-2), where j is its length. We first test k=0, then
only the single high bits that can change its result, then only pairs
whose second bit can affect the first bit's result. All larger bits
are irrelevant to the certified prefixes.
-/

namespace CollatzTiltedSparse

open CollatzDescent CollatzRunDescent CollatzTiltedFamily CollatzTiltedDensity

/-- Steps to the first nonpositive score, or budget + 1 on timeout. -/
def first : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n+1, x, d =>
    if x % 2 = 0 then
      if d ≤ 7 then 1 else first n (x/2) (d-7) + 1
    else first n ((3*x+1)/2) (d+6) + 1

def modulus := 8 * 2^2292

def digit : Nat → Nat
  | 0 => 6561
  | i+1 => (digit i)^2 % modulus

def upto (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && upto p n

def one (i : Nat) := first 2292 ((729 * digit i % modulus)/8) 0
def two (i j : Nat) := first 2292 ((729 * digit i * digit j % modulus)/8) 0

def check (i : Nat) : Bool :=
  decide (one i ≤ 572) &&
    upto (fun j => decide (j ≤ i) || decide (two i j ≤ 2292)) (one i - 2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 4096 in
theorem certified : upto check 89 = true := by decide +kernel
end CollatzTiltedSparse
