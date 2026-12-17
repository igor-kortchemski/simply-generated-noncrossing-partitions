/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Corollary18

/-! # Corollary 18 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Corollary 18.** Fix `α ∈ (1, 2]`. There is a random variable `C_α` such that, under the
assumptions of Theorem 17, and with `P_n` of law `ℙ^μ_n` as there (the weights are `μ(k) / μ(0)`),
the length of the longest chord of `P_n` converges in distribution to `C_α`. -/
theorem corollary18 (α : ℝ) (hα : 1 < α ∧ α ≤ 2) :
    ∃ C : Measure ℝ, IsProbabilityMeasure C ∧
      ∀ μ : PMF ℕ, IsCritical μ → μ 0 + μ 1 < 1 → InDomainOfAttraction μ α →
        ConvergesInLaw (offspringWeight μ) longestChord C := by
  exact Corollary18.corollary18_proof α hα

end SimplyGeneratedNoncrossingPartitions
