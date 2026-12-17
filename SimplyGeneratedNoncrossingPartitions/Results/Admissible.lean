/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Admissible

/-! # Sizes for which the laws are defined -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- The limits along `admissible w` are not vacuous: if `w(k) > 0` for some `k ≥ 1`, then
`Z^w_n > 0` for infinitely many `n`. -/
theorem admissible_neBot (w : ℕ → ℝ≥0) (h : ∃ k, 1 ≤ k ∧ 0 < w k) : (admissible w).NeBot := by
  exact Admissible.admissible_neBot_proof w h

/-- The limits along `constrainedSizes A` are not vacuous, for a non-empty set `A` of positive
integers. -/
theorem constrainedSizes_neBot (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) :
    (constrainedSizes A).NeBot := by
  exact Admissible.constrainedSizes_neBot_proof A hA hA0

end SimplyGeneratedNoncrossingPartitions
