import D218Correspondence

-- External check only. Neither the candidate generator nor the proof worker
-- imports the reference definitions or any previously proved machine result.
theorem agreement : BlocksAgree := by
  intro x hx
  unfold Proposal.u_V Proposal.u_W D220.insertA D220.insertB
  rcases hx with h|h <;> simp [h] <;> omega

theorem correspondence : Proposal.pending := correspondence_of_blocks agreement
theorem completed40338 : D216.Target := complete_of_blocks agreement
