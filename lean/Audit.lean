import ProofCertificate

/-! Run with `lake env lean Audit.lean` to print the transitive axiom
dependencies of the results used in the paper. -/

#print axioms ProofDistances.exists_constantStep_iff
#print axioms ProofDistances.exists_constantStep_bounded
#print axioms ProofDistances.constantStep_panel_period
#print axioms ProofDistances.calibrated_step_injective
#print axioms ProofDistances.independent_constant_profiles
#print axioms ProofDistances.LoopCertificate.rectangle_detects
#print axioms ProofDistances.LoopCertificate.independent_firstCohomology
#print axioms WitnessSelector.step_spec
#print axioms WitnessSelector.selectorStep_spec
#print axioms WitnessSelector.witness_misses_input
#print axioms ProofQuartet.unique_intersection
#print axioms ProofQuartet.grade_from_rounding
#print axioms ProofQuartet.square_iff_rectangle
#print axioms ProofQuartet.no_weighted_square
#print axioms ProofQuartet.square_with_witness_cutoff
#print axioms WitnessPanel.panel_size
#print axioms WitnessPanel.mismatch_count
#print axioms ProofDistances.example_square
#print axioms ProofDistances.example_calibration
