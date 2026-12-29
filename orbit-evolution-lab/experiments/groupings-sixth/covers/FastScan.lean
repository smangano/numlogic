import OELGroupingGuardPrefixes

/-!
# Kernel reduction in eight-bit chunks

Read each byte with a checked 768-entry table. Its 10-bit slots store
the 8 output bits and the new state. This accelerates kernel evaluation
without changing the scanner semantics or the prefix certificate.
-/

namespace Sixth1494.Covers
open SmallMachineSlow SmallMachine1494Top Guarded1494

private def block : Nat → State → Nat → Nat × State
  | 0, q, _ => (0, q)
  | n+1, q, x =>
    let r := block n (next 1494 q (low x)) (x / 2)
    (out 1494 q (low x) + 2*r.1, r.2)

-- The elementary division identity used to split a byte.
private theorem split_half (x k : Nat) : x % (2*k) / 2 = (x/2) % k := by
  have whole := Nat.mod_add_div x (2*k)
  have half := Nat.mod_add_div (x/2) k
  rw [Nat.mul_assoc] at whole
  rw [Nat.div_div_eq_div_mul] at half
  omega

private theorem low_block (n : Nat) (q : State) (x : Nat) :
    block n q (x % 2^n) = block n q x := by
  induction n generalizing q x with
  | zero => rfl
  | succ n ih =>
    have low_eq : low (x % 2^(n+1)) = low x := by
      apply Fin.ext
      simp only [low, Nat.pow_succ', Nat.mod_mul_right_mod]
    rw [block, block, low_eq, Nat.pow_succ', split_half, ih]

private theorem scan_block (n : Nat) (q : State) (x : Nat) :
    scan 1494 q x = (block n q x).1 + 2^n * scan 1494 (block n q x).2 (x / 2^n) := by
  induction n generalizing q x with
  | zero => simp [block]
  | succ n ih =>
    rw [scan_step (by decide +kernel), ih _ (x / 2)]
    simp only [block, Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add,
      Nat.mul_assoc, Nat.add_assoc]

-- Regenerate this numeral with python3 -B -S build.py --table.
private def packed : Nat := 0x6a9ab15055158576a1a9148536b1ad1785f140511685b691a5699a716059689a36f1bd6b9af681a11284b6d1b56d9b7120496c9b31304d6f9bf6c1b11e87b11045118471e079108431705d1384f100411a86b65195659971a069649931b06d6799f641916699b190651986766199188631f07d1b86f180616298b7d1f57d9f7621897c9f36318d7f9ff7c1f16e9bb61185619876e1b9609836719d6398f601810a82bb52d5b5ad70a029b4ad30b02db7adfb42d1b6adb0902509827b62d9088230f03d0b82f08021b2acb0d0350d837b22c90c833b32cd0f83f0c031beafbb12c5b1ac7be2f9b0ac3b72ddb3acfb02c13a8eb05015058173a0e9048133b0ed0781f040110681b390e5398e706019388e33f0fd3b8ef380e10280b1d0751d877020091c8730300d1f87f1c0710e83b01005018070e039008030701d0380f000016a85515057159a96a1ab149ad6b1af1785114053169a5691a7698591605b689bd6f1bf6b9a1681a3129b56d1b76d8491204b6c84d1304f6f9b16c1b31e84511047118791e07b1085d1705f13841100431a99565197658691a06b6486d1b06f67991641936686519067199996619b1887d1f07f1b86118063629f57d1f77d9896218b7c98d6318f7f9f17c1f36e98561187619b96e1bb6099d6719f63981601830aad5b52d7b58290a02bb482d0b02fb7ad1b42d3b68250902709ad9b62db0883d0f03f0b82108023b28350d0370dac9b22cb0cacdb32cf0f8310c033beac5b12c7b1af9be2fbb0addb72dfb3ac1b02c33a81505017058e93a0eb048ed3b0ef0781104013068e5390e7398190601b388fd3f0ff3b8e1380e3028751d0771d8090200b1c80d0300f1f8711c0730e80501007018390e03b0081d0701f0380100003155aa6ac546a4566bda86b45214dac1445e15c506945a16da4165a617c586f5a268dbc685ae69da06d44a12db4125b613c48135b26cc4c6c5be6ddb01147a1ec441e4461fc781744210c5c1044e11c406546a1ad941a5961bc681b59264c6c6459e65d901959a66c646646667d981f46218c7c1846e19c607d58a62df4625f663d88635f27cd8c7c5fe7ddf0615ba6ed846e5866fdb86758260d9c6058e61d80b542a0aed40a6d60bc280b6d2b4c2cb46deb5ed0096dab6c24b6426b7ed80f42208c3c0842e09c200d6cab2c34b2436b3ec8b34320cecc0c43e0dc30b16fabeec4be6c6bfef8b76c2b0edcb06ceb1ec0054ea3ac143a4163bce83b41204cec0441e05c103941a06ce4064e607c183f4e238cfc384ee39ce01d40a02c740247603c08034721cc0c1c47e1dc700143a0ec040e4060fc380740200c1c0040e01c00

private def byte (q : State) (x : Nat) : Nat × State :=
  let entry := packed >>> (10 * (256 * q.val + x))
  (entry % 256, ⟨(entry / 256 % 4) % 3, by omega⟩)

private theorem verified : ∀ (q : State) (x : Fin 256), byte q x.val = block 8 q x.val := by
  decide +kernel

private def fast : Nat → State → Nat → Nat
  | 0, q, _ => flush 1494 q
  | n+1, q, x =>
    let a := byte q (x%256)
    a.1 + 256 * fast n a.2 (x/256)

private theorem fast_eq (n : Nat) (q : State) (x : Nat) (h : x < 256^n) :
    fast n q x = scan 1494 q x := by
  induction n generalizing q x with
  | zero =>
    have : x = 0 := by simp at h; omega
    rw [this, fast, scan_zero]
  | succ n ih =>
    have bound : x/256 < 256^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.pow_succ] at h
    have e : byte q (x%256) = block 8 q x :=
      (verified q ⟨x%256,Nat.mod_lt _ (by decide)⟩).trans (low_block 8 q x)
    rw [fast, e, ih _ _ bound]
    exact (scan_block 8 q x).symm

def quick (q : State) (x : Nat) := fast ((width x + 7) / 8) q x

theorem quick_eq (q : State) (x : Nat) : quick q x = scan 1494 q x := by
  apply fast_eq
  rw [show 256 = 2^8 by decide, ← Nat.pow_mul]
  apply width_le_iff.mp
  omega

end Sixth1494.Covers
