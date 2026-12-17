import LevelTwoEither
import LevelTwoWord

/-!
# Producing a mixed pair with unchanged observations

Keep the input with Q protected high bits unchanged. The other input
agrees with the all-ones word of the same length on the k high bits
and b low bits that the observer reads.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open SmallMachineU (mersenne_width_input)
open SmallMachineU.EnvelopeLower

private lemma framed_bits {n h b x : ℕ} (hh : 0 < h) (frame : Framed n h b x) :
    0 < x ∧ width x = n ∧ Rim b h (bits x) := by
  obtain ⟨room,lo,hi,low⟩ := frame
  obtain ⟨pos,size,bot,top⟩ := edge_bits hh (by omega) (by omega) lo hi low
  refine ⟨pos,size,rim_of_ends ?_ bot ?_⟩
  · rw [bits_length,size]
    omega
  · rwa [bits_length,size]

private lemma framed_plain {n k b x : ℕ} (hk : 0 < k) (frame : Framed n k b x) :
    0 < x ∧ width x = n ∧
      ∃ u : ℕ, 0 < u ∧ width u = n ∧ SameEnds k (fun _ => b) x u ∧ Plain (bits u) := by
  obtain ⟨pos,size,rim⟩ := framed_bits hk frame
  obtain ⟨_,_,word,len,same⟩ := rim_number hk rim
  have hn : 0 < n := by have := frame.1; omega
  refine ⟨pos,size,2^n-1,Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne'),
    mersenne_width_input n,?_,?_⟩
  · unfold SameEnds at same ⊢
    rw [word,len,bits_length,size] at same
    rw [size]
    exact same
  · simp [Plain,unary_bits,run1]

/-- A single replacement suffices, irrespective of the order of
the two frames or the relative sizes of Q and k. -/
theorem mixed_inputs {a e x y Q k b : ℕ} (hq : 0 < Q) (hk : 0 < k)
    (frame : (Framed a Q b x ∧ Framed (a+e) k b y) ∨
             (Framed a k b x ∧ Framed (a+e) Q b y)) :
    0 < x ∧ 0 < y ∧ width x = a ∧ width y = a+e ∧
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ width u = a ∧ width v = a+e ∧
        SameEnds k (fun _ => b) x u ∧ SameEnds k (fun _ => b) y v ∧
        Mixed b Q (bits u) (bits v) := by
  rcases frame with ⟨fx,fy⟩ | ⟨fx,fy⟩
  · obtain ⟨hx,wx,rx⟩ := framed_bits hq fx
    obtain ⟨hy,wy,v,hv,wv,sy,pv⟩ := framed_plain hk fy
    exact ⟨hx,hy,wx,wy,x,v,hx,hv,wx,wv,⟨rfl,rfl,rfl⟩,sy,Or.inl ⟨rx,pv⟩⟩
  · obtain ⟨hx,wx,u,hu,wu,sx,pu⟩ := framed_plain hk fx
    obtain ⟨hy,wy,ry⟩ := framed_bits hq fy
    exact ⟨hx,hy,wx,wy,u,y,hu,hy,wu,wy,sx,⟨rfl,rfl,rfl⟩,Or.inr ⟨pu,ry⟩⟩

end SmallMachineRank.Depth
