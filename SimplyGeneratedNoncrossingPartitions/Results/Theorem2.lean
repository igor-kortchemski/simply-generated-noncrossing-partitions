/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem2

/-! # Theorem 2 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 2.** Let `μ` be a compactly supported probability measure on `ℝ`, not a Dirac mass,
with nonnegative free cumulants, and let `s_μ` be the maximum of its support. The limit `ν` exists.
If `ν ≥ 1`, there is a unique `ξ ∈ (0, ρ]` with `R'(ξ) = 1/ξ²`, and `s_μ = 1/ξ + R(ξ)`. If `ν < 1`,
then `ρ` is finite and positive and `s_μ = 1/ρ + R(ρ)`. -/
theorem theorem2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (s : ℝ) (hs : IsGreatest μ.support s) :
    ∃ ν : EReal, IsCumulantNu κ ν ∧
      (1 ≤ ν → (∃! ξ : ℝ, IsCumulantParameter κ ξ) ∧
        ∀ ξ : ℝ, IsCumulantParameter κ ξ → s = 1 / ξ + rTransform κ ξ) ∧
      (ν < 1 → 0 < cumulantRadius κ ∧ cumulantRadius κ < ∞ ∧
        s = 1 / (cumulantRadius κ).toReal + rTransform κ (cumulantRadius κ).toReal) := by
  exact Theorem2.theorem2_proof μ hμ hdirac κ hκ hpos s hs

end SimplyGeneratedNoncrossingPartitions
