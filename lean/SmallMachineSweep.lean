import SmallMachinePump

/-!
# Escape by a counter that resets at twice its previous size

In two ticks (a+1,b) moves to (a,b+1). A further tick at (0,b)
restarts the process at (2b,0). Thus the time between restarts is
unbounded. All bit words below are written in order of reading.
-/

namespace SmallMachineSweep
open SmallMachineSlow SmallMachinePump

theorem double_sweep {c : Nat} (E O : Nat → Nat → Nat)
    (go : ∀ a b, tick c (E (a+1) b) = O a b)
    (back : ∀ a b, tick c (O a b) = E a (b+1))
    (reset : ∀ b, tick c (E 0 b) = E (2*b) 0)
    (large : ∀ a, a < E a 0) : Escapes c (E 1 0) := by
  have sweep (a b : Nat) : run c (E a b) (2*a) = E 0 (a+b) := by
    induction a generalizing b with
    | zero => simp [run]
    | succ a ih =>
      rw [show 2*(a+1) = 2+2*a by omega, run_add]
      change run c (tick c (tick c (E (a+1) b))) (2*a) = _
      rw [go,back,ih,show a+(b+1) = a+1+b by omega]
  apply unbounded_escapes
  intro n
  have restart (k : Nat) : ∃ t a, k < a ∧ run c (E 1 0) t = E a 0 := by
    induction k with
    | zero => exact ⟨0,1,by decide,rfl⟩
    | succ k ih =>
      obtain ⟨t,a,h,eq⟩ := ih
      refine ⟨t+2*a+1,2*a,by omega,?_⟩
      rw [run,run_add,eq,sweep,Nat.add_zero,reset]
  obtain ⟨t,a,h,eq⟩ := restart n
  exact ⟨t,eq.symm ▸ Nat.lt_trans h (large a)⟩

theorem double_block (w : Word) (n : Nat) :
    copies (w ++ w) n 1 = copies w (2*n) 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, put_append, ih, Nat.mul_succ]; rfl

theorem last_one (w v : Word) (h : w ++ [1] = 1 :: v) (n : Nat) :
    copies w n 1 = put [1] (copies v n 0) :=
  rotate h n 0

theorem first_zero (w : Word) (h : w ++ [0] = 0 :: w) (n : Nat) :
    put [0] (copies w n 1) = copies w n (put [0] 1) :=
  (rotate h n 1).symm

theorem copy_step {c : Nat} (hf : Flushes c) {q : State} {w v : Word}
    (hq : finish c q w = q) (ho : emit c q w = v) (a z : Nat) :
    scan c q (copies w a z) = copies v a (scan c q z) := by
  rw [scan_copies hf hq,ho]

theorem start_step {c : Nat} (hf : Flushes c) (b : Bit) (bs : Word) (z : Nat) :
    tick c (put (b :: bs) z) = put (emit c (next c 0 b) bs)
      (scan c (finish c (next c 0 b) bs) z) := by
  rw [tick_step hf, low_put, show put (b :: bs) z / 2 = put bs z by rw [put]; omega,
    scan_put hf]

theorem Elarge (z w pre : Word) (h : z ≠ []) (a : Nat) :
    a < put pre (copies z a (copies w 0 1)) :=
  Nat.lt_of_lt_of_le (copies_grow h (show 0 < 1 by decide) a) (put_ge pre _)

private def even25779 (a b : Nat) : Nat :=
  copies [0,0] a (copies [1,1,1,1] b (1))
private def odd25779 (a b : Nat) : Nat :=
  put [0] (copies [0,0] a (copies [1,1,1,1] b (7)))

theorem escape_25779 : Escapes 25779 4 := by
  have hf : Flushes 25779 := by decide
  apply double_sweep (c := 25779) even25779 odd25779
  · intro a b
    change tick 25779 (put [0,0] (copies [0,0] a (copies [1,1,1,1] b (1)))) = _
    rw [start_step hf]
    change put [0] (scan 25779 1 (copies [0,0] a (copies [1,1,1,1] b (1)))) = _
    rw [copy_step hf (q := 1) (w := [0,0]) (v := [0,0]) rfl rfl]
    rw [copy_step hf (q := 1) (w := [1,1,1,1]) (v := [1,1,1,1]) rfl rfl]
    rw [show scan 25779 1 1 = 7 from by
          rw [show (1 : Nat) = put [1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    rfl
  · intro a b
    change tick 25779 (put [0] (copies [0,0] a (copies [1,1,1,1] b (7)))) = _
    rw [start_step hf]
    change scan 25779 1 (copies [0,0] a (copies [1,1,1,1] b (7))) = _
    rw [copy_step hf (q := 1) (w := [0,0]) (v := [0,0]) rfl rfl]
    rw [copy_step hf (q := 1) (w := [1,1,1,1]) (v := [1,1,1,1]) rfl rfl]
    rw [show scan 25779 1 7 = 31 from by
          rw [show (7 : Nat) = put [1,1,1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    unfold even25779
    rw [← copies_snoc]
    rfl
  · intro b
    change tick 25779 (copies [1,1,1,1] b 1) = _
    rw [last_one [1,1,1,1] [1,1,1,1] rfl]
    rw [start_step hf]
    change scan 25779 0 (copies [1,1,1,1] b (0)) = _
    rw [copy_step hf (q := 0) (w := [1,1,1,1]) (v := [0,0,0,0]) rfl rfl]
    rw [scan_zero]
    unfold even25779
    simp only [copies]; rw [← double_block]
    rfl
  · exact Elarge [0,0] [1,1,1,1] [] (by decide)

private def even13605 (a b : Nat) : Nat :=
  put [0] (copies [0,0] a (copies [1,1,1,1] b (1)))
private def odd13605 (a b : Nat) : Nat :=
  put [1,0] (copies [0,0] a (copies [1,1,1,1] b (7)))

theorem escape_13605 : Escapes 13605 8 := by
  have hf : Flushes 13605 := by decide
  apply double_sweep (c := 13605) even13605 odd13605
  · intro a b
    change tick 13605 (put [0,0,0] (copies [0,0] a (copies [1,1,1,1] b (1)))) = _
    rw [start_step hf]
    change put [1,0] (scan 13605 2 (copies [0,0] a (copies [1,1,1,1] b (1)))) = _
    rw [copy_step hf (q := 2) (w := [0,0]) (v := [0,0]) rfl rfl]
    rw [copy_step hf (q := 2) (w := [1,1,1,1]) (v := [1,1,1,1]) rfl rfl]
    rw [show scan 13605 2 1 = 7 from by
          rw [show (1 : Nat) = put [1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    rfl
  · intro a b
    change tick 13605 (put [1,0] (copies [0,0] a (copies [1,1,1,1] b (7)))) = _
    rw [start_step hf]
    change put [0] (scan 13605 2 (copies [0,0] a (copies [1,1,1,1] b (7)))) = _
    rw [copy_step hf (q := 2) (w := [0,0]) (v := [0,0]) rfl rfl]
    rw [copy_step hf (q := 2) (w := [1,1,1,1]) (v := [1,1,1,1]) rfl rfl]
    rw [show scan 13605 2 7 = 31 from by
          rw [show (7 : Nat) = put [1,1,1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    unfold even13605
    rw [← copies_snoc]
    rfl
  · intro b
    change tick 13605 (put [0] (copies [1,1,1,1] b (1))) = _
    rw [start_step hf]
    change scan 13605 1 (copies [1,1,1,1] b (1)) = _
    rw [copy_step hf (q := 1) (w := [1,1,1,1]) (v := [0,0,0,0]) rfl rfl]
    rw [show scan 13605 1 1 = 2 from by
          rw [show (1 : Nat) = put [1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    unfold even13605
    simp only [copies]; rw [← double_block]
    change copies [0,0,0,0] b (put [0] 1) = _
    rw [← first_zero [0,0,0,0] rfl]
    rfl
  · exact Elarge [0,0] [1,1,1,1] [0] (by decide)

private def even32814 (a b : Nat) : Nat :=
  put [1,0] (copies [0,0] a (copies [1,1,1,1] b (1)))
private def odd32814 (a b : Nat) : Nat :=
  put [1,1,0] (copies [0,0] a (copies [1,1,1,1] b (7)))

theorem escape_32814 : Escapes 32814 17 := by
  have hf : Flushes 32814 := by decide
  apply double_sweep (c := 32814) even32814 odd32814
  · intro a b
    change tick 32814 (put [1,0,0,0] (copies [0,0] a (copies [1,1,1,1] b (1)))) = _
    rw [start_step hf]
    change put [1,1,0] (scan 32814 0 (copies [0,0] a (copies [1,1,1,1] b (1)))) = _
    rw [copy_step hf (q := 0) (w := [0,0]) (v := [0,0]) rfl rfl]
    rw [copy_step hf (q := 0) (w := [1,1,1,1]) (v := [1,1,1,1]) rfl rfl]
    rw [show scan 32814 0 1 = 7 from by
          rw [show (1 : Nat) = put [1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    rfl
  · intro a b
    change tick 32814 (put [1,1,0] (copies [0,0] a (copies [1,1,1,1] b (7)))) = _
    rw [start_step hf]
    change put [1,0] (scan 32814 0 (copies [0,0] a (copies [1,1,1,1] b (7)))) = _
    rw [copy_step hf (q := 0) (w := [0,0]) (v := [0,0]) rfl rfl]
    rw [copy_step hf (q := 0) (w := [1,1,1,1]) (v := [1,1,1,1]) rfl rfl]
    rw [show scan 32814 0 7 = 31 from by
          rw [show (7 : Nat) = put [1,1,1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    unfold even32814
    rw [← copies_snoc]
    rfl
  · intro b
    change tick 32814 (put [1,0] (copies [1,1,1,1] b (1))) = _
    rw [start_step hf]
    change put [1] (scan 32814 2 (copies [1,1,1,1] b (1))) = _
    rw [copy_step hf (q := 2) (w := [1,1,1,1]) (v := [0,0,0,0]) rfl rfl]
    rw [show scan 32814 2 1 = 2 from by
          rw [show (1 : Nat) = put [1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    unfold even32814
    simp only [copies]; rw [← double_block]
    change put [1] (copies [0,0,0,0] b (put [0] 1)) = _
    rw [← first_zero [0,0,0,0] rfl]
    rfl
  · exact Elarge [0,0] [1,1,1,1] [1,0] (by decide)

private def even28134 (a b : Nat) : Nat :=
  copies [0,1] a (copies [1,1,0,1] b (1))
private def odd28134 (a b : Nat) : Nat :=
  put [1] (copies [1,1] a (copies [0,1,1,1] b (6)))

theorem escape_28134 : Escapes 28134 6 := by
  have hf : Flushes 28134 := by decide
  apply double_sweep (c := 28134) even28134 odd28134
  · intro a b
    change tick 28134 (put [0,1] (copies [0,1] a (copies [1,1,0,1] b (1)))) = _
    rw [start_step hf]
    change put [1] (scan 28134 1 (copies [0,1] a (copies [1,1,0,1] b (1)))) = _
    rw [copy_step hf (q := 1) (w := [0,1]) (v := [1,1]) rfl rfl]
    rw [copy_step hf (q := 1) (w := [1,1,0,1]) (v := [0,1,1,1]) rfl rfl]
    rw [show scan 28134 1 1 = 6 from by
          rw [show (1 : Nat) = put [1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    rfl
  · intro a b
    change tick 28134 (put [1] (copies [1,1] a (copies [0,1,1,1] b (6)))) = _
    rw [start_step hf]
    change scan 28134 1 (copies [1,1] a (copies [0,1,1,1] b (6))) = _
    rw [copy_step hf (q := 1) (w := [1,1]) (v := [0,1]) rfl rfl]
    rw [copy_step hf (q := 1) (w := [0,1,1,1]) (v := [1,1,0,1]) rfl rfl]
    rw [show scan 28134 1 6 = 27 from by
          rw [show (6 : Nat) = put [0,1,1] 0 from rfl, scan_put hf, scan_zero]; rfl]
    unfold even28134
    rw [← copies_snoc]
    rfl
  · intro b
    change tick 28134 (copies [1,1,0,1] b 1) = _
    rw [last_one [1,1,0,1] [1,0,1,1] rfl]
    rw [start_step hf]
    change scan 28134 1 (copies [1,0,1,1] b (0)) = _
    rw [copy_step hf (q := 1) (w := [1,0,1,1]) (v := [0,1,0,1]) rfl rfl]
    rw [scan_zero]
    unfold even28134
    simp only [copies]; rw [← double_block]
    rfl
  · exact Elarge [0,1] [1,1,0,1] [] (by decide)

end SmallMachineSweep
