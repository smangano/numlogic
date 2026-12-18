import LatticeClassification

namespace Lattice2465.Tests

-- The planar baseline and two higher-dimensional examples.
example : Counts 2 8 5 := (signed_counts 2).2.2.1
example : Counts 3 8 26 := (signed_counts 3).2.2.1
example : Counts 5 8 191 := (signed_counts 5).2.2.1
example : Counts 10 46 45 := (signed_counts 10).2.2.2

#check @period_classification
#check @period_gap
#check signed_counts
#print axioms listedNonneg
#print axioms classification_of_sweep
#print axioms formulas_of_sweep
#print axioms classExhaustive
#print axioms period_classification
#print axioms period_gap
#print axioms signed_counts

end Lattice2465.Tests
