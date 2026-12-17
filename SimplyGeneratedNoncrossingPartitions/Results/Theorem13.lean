/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem13

/-! # Theorem 13 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 13**, with the limit taken along the `n` whose moment is nonzero (a moment may
vanish for infinitely many `n`, as the odd moments of the semicircle law do). Under the assumptions
of Theorem 2, `(1/n) log ∫ tⁿ μ(dt)` tends to `log (1/ξ + R(ξ))` if `ν ≥ 1`, and to
`log (1/ρ + R(ρ))` if `ν < 1`, in which case `ρ` is finite and positive. The statement includes that
infinitely many moments are nonzero, and that `ν`, and `ξ` if `ν ≥ 1`, exist (`ξ` being unique). -/
theorem theorem13 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) :
    (∃ᶠ n : ℕ in atTop, ∫ t, t ^ n ∂μ ≠ 0) ∧ ∃ ν : EReal, IsCumulantNu κ ν ∧
      (1 ≤ ν → (∃! ξ : ℝ, IsCumulantParameter κ ξ) ∧
        ∀ ξ : ℝ, IsCumulantParameter κ ξ →
          Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ t, t ^ n ∂μ))
            (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0})
            (𝓝 (Real.log (1 / ξ + rTransform κ ξ)))) ∧
      (ν < 1 → 0 < cumulantRadius κ ∧ cumulantRadius κ < ∞ ∧
        Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ t, t ^ n ∂μ))
          (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0})
          (𝓝 (Real.log (1 / (cumulantRadius κ).toReal +
            rTransform κ (cumulantRadius κ).toReal)))) := by
  exact Theorem13.theorem13_proof μ hμ hdirac κ hκ hpos

end SimplyGeneratedNoncrossingPartitions
