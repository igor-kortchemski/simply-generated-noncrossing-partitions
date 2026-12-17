/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem17

/-! # Theorem 17 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 17.** Fix `α ∈ (1, 2]`. There is a random compact subset `L_α` of the closed unit
disk such that, for every offspring distribution `μ` of mean `1` with `μ(0) + μ(1) < 1` in the
domain of attraction of a stable law of index `α` (see `InDomainOfAttraction`), if `P_n` has law
`ℙ^μ_n`, the law with weights `μ(k) / μ(0)` (see `offspringWeight`), then `P_n` converges in
distribution to `L_α` for the Hausdorff distance. The law of `L_α` is the same for all `μ`; this
statement does not describe it further. -/
theorem theorem17 (α : ℝ) (hα : 1 < α ∧ α ≤ 2) :
    ∃ L : Measure (NonemptyCompacts ℂ), IsProbabilityMeasure L ∧
      (∀ᵐ K : NonemptyCompacts ℂ ∂L, (K : Set ℂ) ⊆ Metric.closedBall 0 1) ∧
      ∀ μ : PMF ℕ, IsCritical μ → μ 0 + μ 1 < 1 → InDomainOfAttraction μ α →
        ConvergesInLaw (offspringWeight μ) toCompact L := by
  exact Theorem17.theorem17_proof α hα

end SimplyGeneratedNoncrossingPartitions
