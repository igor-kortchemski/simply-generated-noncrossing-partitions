/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.TreeAdmissible

/-! # Sizes for which the laws of trees are defined -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- The limits along `treeAdmissible w` are not vacuous, if `w(0) > 0` and `w(k) > 0` for some
`k ≥ 2`. -/
theorem treeAdmissible_neBot (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) :
    (treeAdmissible w).NeBot := by
  exact TreeAdmissible.treeAdmissible_neBot_proof w h0 h2

end SimplyGeneratedNoncrossingPartitions
