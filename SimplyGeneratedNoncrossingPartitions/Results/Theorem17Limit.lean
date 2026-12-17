/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem17Limit

/-! # The limit in Theorem 17 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- The limit in **Theorem 17**, identified: in law, `L_α` is the closure of `𝐋(X^ex_α)`. For `1 < α
< 2` the set `𝐋(X^ex_α)` is almost surely closed. For `α = 2` it is not: `X^ex_2` is `√2` times the
normalized Brownian excursion, the relation `≃` gives only two sides of each triangle of the
Brownian triangulation, and the third one is in the closure. -/
theorem theorem17_limit (α : ℝ) (hα : 1 < α ∧ α ≤ 2) (μ : PMF ℕ) (hc : IsCritical μ)
    (hμ : μ 0 + μ 1 < 1) (hdom : InDomainOfAttraction μ α) :
    ∃ Y : Skorokhod.D 1 ℝ → NonemptyCompacts ℂ,
      AEMeasurable Y (StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)) ∧
      (∀ᵐ Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)),
        (Y Z : Set ℂ) = closure (codedUnion Z)) ∧
      ConvergesInLaw (offspringWeight μ) toCompact
        ((StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)).map Y) := by
  exact Theorem17Limit.theorem17_limit_proof α hα μ hc hμ hdom

end SimplyGeneratedNoncrossingPartitions
