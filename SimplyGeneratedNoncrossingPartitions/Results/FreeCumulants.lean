/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.FreeCumulants

/-! # Existence and uniqueness of the free cumulants -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- A compactly supported probability measure has free cumulants, and they are unique. -/
theorem existsUnique_isFreeCumulantSequence (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∃ κ : ℕ → ℝ, IsFreeCumulantSequence μ κ ∧
      ∀ κ' : ℕ → ℝ, IsFreeCumulantSequence μ κ' → ∀ n, 1 ≤ n → κ' n = κ n := by
  exact FreeCumulants.existsUnique_isFreeCumulantSequence_proof μ hμ

end SimplyGeneratedNoncrossingPartitions
