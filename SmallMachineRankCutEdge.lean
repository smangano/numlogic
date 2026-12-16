import SmallMachineRankCut

/-!
# A six-valued signature for a shortcut Collatz edge

At a cut, write the input and output as X P + u and Y Q + v,
where P and Q are powers of two. Since adjacent widths differ by
at most one, 2 Q = s P with s in {1, 2, 4}. Along a fixed edge,
the branch (a,b) of 2y = a x + b and the scale s are constant.
The discrepancy s Y - a X is in [-3,2], so its six possible values
suffice to tell when deleting a shared block preserves the edge.
-/

namespace SmallMachineRank.Cut
open SmallMachineFiveArithmetic SmallMachineRegular

private def slope (x : Nat) := if x % 2 = 0 then 1 else 3

private theorem equation (x : Nat) : 2 * rule false x = slope x * x + x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [slope,if_pos h,rule,if_pos h]
    omega
  rw [slope,if_neg (by omega),h,show x = 2*(x/2)+1 by omega,shortcut]
  omega

private theorem edge {x u v : Nat} (eq : 2 * v = slope x * u + x % 2) :
    rule false u = v := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [slope,if_pos h,h] at eq
    rw [show u = 2*v by omega,even]
  rw [slope,if_neg (by omega),h] at eq
  rw [show u = 2*(u/2)+1 by omega,shortcut]
  omega

private def scale (high : Bool) (x y : Nat) : Nat :=
  if high then
    if width x < width y then 4 else if width y < width x then 1 else 2
  else 2

private def size (high : Bool) (x k : Nat) := 2^place high x k

private theorem scale_le (high : Bool) (x y : Nat) : scale high x y ≤ 4 := by
  unfold scale
  split
  · split
    · decide
    split <;> decide
  decide

private theorem scaled (high : Bool) {x k : Nat} (hx : k < width x)
    (hy : k < width (rule false x)) :
    2 * size high (rule false x) k =
      scale high x (rule false x) * size high x k := by
  cases high with
  | false => rfl
  | true =>
    have := collatz_unit x
    simp only [size,place,scale,if_true]
    split
    · rw [show width (rule false x)-k = width x-k+1 by omega,Nat.pow_succ]
      omega
    split
    · rw [show width x-k = width (rule false x)-k+1 by omega,Nat.pow_succ]
      omega
    rw [show width x = width (rule false x) by omega]

private theorem split_equation {x P Q s : Nat} (sc : 2*Q = s*P) :
    (s*(rule false x / Q))*P + 2*(rule false x % Q) =
    (slope x*(x / P))*P + (slope x*(x%P) + x%2) := by
  have left := congrArg (fun y => 2 * y) (Nat.div_add_mod (rule false x) Q)
  have right := congrArg (fun z => slope x * z + x%2) (Nat.div_add_mod x P)
  dsimp only at left right
  rw [Nat.mul_add,← Nat.mul_assoc,sc,Nat.mul_right_comm s P] at left
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_right_comm (slope x) P,Nat.add_assoc] at right
  exact left.trans ((equation x).trans right.symm)

private def code (left right : Nat) : Fin 6 :=
  ⟨(left + 3 - right) % 6, Nat.mod_lt _ (by decide)⟩

private theorem code_spec {left right P u v : Nat}
    (eq : left * P + v = right * P + u) (hu : u < 3*P) (hv : v < 4*P) :
    (code left right).val + right = left + 3 := by
  have a : left < right+3 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=P)
    rw [Nat.add_mul]
    omega
  have b : right < left+4 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=P)
    rw [Nat.add_mul]
    omega
  simp only [code,Nat.mod_eq_of_lt (show left+3-right < 6 by omega)]
  omega

/-- Encode the signed discrepancy by adding three. -/
def carry (high : Bool) (x k : Nat) : Fin 6 :=
  let y := rule false x
  code (scale high x y * (y / size high y k)) (slope x * (x / size high x k))

private theorem carry_spec (high : Bool) {x k : Nat} (hx : k < width x)
    (hy : k < width (rule false x)) :
    (carry high x k).val + slope x * (x / size high x k) =
      scale high x (rule false x) * (rule false x / size high (rule false x) k) + 3 := by
  have sc := scaled high hx hy
  apply code_spec (split_equation sc)
  · have := Nat.mod_lt x (show 0 < size high x k from Nat.two_pow_pos _)
    unfold slope
    split <;> omega
  · have := Nat.mod_lt (rule false x)
      (show 0 < size high (rule false x) k from Nat.two_pow_pos _)
    have := Nat.mul_le_mul_right (size high x k) (scale_le high x (rule false x))
    omega

private theorem replace_prefix {x P Q s X Y : Nat}
    (sc : 2 * Q = s * P)
    (same : s * Y + slope x * (x / P) = s * (rule false x / Q) + slope x * X) :
    rule false (X*P + x%P) = Y*Q + rule false x%Q := by
  have short := split_equation (x:=x) sc
  have scaledSame := congrArg (fun n => n * P) same
  dsimp only at scaledSame
  rw [Nat.add_mul,Nat.add_mul] at scaledSame
  apply edge (x:=x)
  rw [Nat.mul_add,Nat.mul_comm Y Q,← Nat.mul_assoc,sc,Nat.mul_right_comm s P,
      Nat.mul_add (slope x),← Nat.mul_assoc]
  omega

/-- If the edge signature agrees at two cut positions, remove the
intervening columns from both words without changing their relation. -/
theorem splice_rule (high : Bool) {x i j : Nat} (_hi : 0 < i) (ij : i < j)
    (hx : j < width x) (hy : j < width (rule false x))
    (same : carry high x i = carry high x j) :
    rule false (splice high x i j) = splice high (rule false x) i j := by
  have ix := Nat.lt_trans ij hx
  have iy := Nat.lt_trans ij hy
  have a := carry_spec high ix iy
  have b := carry_spec high hx hy
  rw [same] at a
  cases high with
  | false =>
    exact replace_prefix (x:=x) (P:=size false x i) (Q:=size false (rule false x) i)
      (scaled false ix iy)
      (X:=x / size false x j) (Y:=rule false x / size false (rule false x) j) (by omega)
  | true =>
    exact replace_prefix (x:=x) (P:=size true x j) (Q:=size true (rule false x) j)
      (scaled true hx hy)
      (X:=x / size true x i) (Y:=rule false x / size true (rule false x) i) (by omega)

end SmallMachineRank.Cut
