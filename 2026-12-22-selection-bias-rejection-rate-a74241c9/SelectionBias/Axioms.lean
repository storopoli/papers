import SelectionBias

/-! `lake env lean Axioms.lean` prints the axioms behind each theorem quoted in the paper.
The expected answer is `propext`, `Classical.choice` and `Quot.sound` every time. -/

#print axioms theorem1
#print axioms Rule.assoc
#print axioms theorem2
#print axioms theorem3
#print axioms theorem3_sharp
#print axioms cov_ge
#print axioms Assoc.prod
#print axioms theorem5
