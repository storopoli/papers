import SelectionBias

/-! `lake env lean Axioms.lean` prints the axioms behind each theorem quoted in the paper.
The expected answer is `propext`, `Classical.choice` and `Quot.sound` every time. -/

open SelectionBias

#print axioms cov_sq_le
#print axioms cov_sq_le_rejected
#print axioms explained_fst_le
#print axioms explained_snd_le
#print axioms cov_orRule
#print axioms cov_sq_eq_iff
#print axioms within_sq_le
#print axioms within_opp
#print axioms within_orRule
#print axioms posAssoc_pi
