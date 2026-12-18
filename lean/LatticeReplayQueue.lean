import LatticeReplay

/-!
# Flat scheduling for a split certificate

Nested waits can create a sleeping thread for every unfinished parent.
Here only the root waits. Each worker recomputes a serial subtree. The
partition is untrusted and this scheduler is proved equivalent to verify.
-/
namespace Lattice2465.Replay

private def worker (c : Config) (fuel : Nat) (plan : Plan) (t b : Nat)
    (rs : List Label) : List (Task Bool) :=
  [Task.spawn fun _ => check c fuel plan t b rs]

private def enqueue (c : Config) : Nat → Plan → Nat → Nat → List Label → List (Task Bool)
  | 0, plan, t, b, rs => worker c 0 plan t b rs
  | fuel+1, plan, t, b, rs =>
    match plan with
    | .split l r =>
      if live c (fuel+1) t b rs then
        if rs.length ≤ 6 then worker c (fuel+1) .seal t b rs
        else
          enqueue c fuel l (t+1) (b+1) (advance c (t+1) (b+1) false rs) ++
          enqueue c fuel r (t+1) b (advance c (t+1) b true rs)
      else []
    | other => worker c (fuel+1) other t b rs

def queued (c : Config) (plan : Plan) : Bool :=
  plan.ready && ValidReps c.p c.reps &&
    (enqueue c c.p plan 0 0 (initial c.bound)).all Task.get

private theorem worker_ok (c : Config) (fuel : Nat) (plan : Plan) (t b : Nat)
    (rs : List Label) :
    (worker c fuel plan t b rs).all Task.get = check c fuel plan t b rs := by
  change (check c fuel plan t b rs && true) = _
  simp

private theorem enqueue_ok (c : Config) (fuel : Nat) (plan : Plan) (t b : Nat)
    (rs : List Label) :
    (enqueue c fuel plan t b rs).all Task.get = check c fuel plan t b rs := by
  induction fuel generalizing plan t b rs with
  | zero => rw [enqueue, worker_ok]
  | succ fuel ih =>
    cases plan with
    | split l r =>
      rw [enqueue, check]
      cases e : live c (fuel+1) t b rs with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_or]
        split
        · next small => rw [worker_ok, check, e]; simp [small]
        · rw [List.all_append, ih, ih]
          rfl
    | _ => rw [enqueue, worker_ok] <;> simp

theorem queued_eq (c : Config) (plan : Plan) : queued c plan = verify c plan := by
  rw [queued, verify, enqueue_ok]

end Lattice2465.Replay
