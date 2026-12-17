/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.StableDomainBridge
import SimplyGeneratedNoncrossingPartitions.Proofs.CompactConvergence

/-!
# The limit of Theorem 17 through the excursion

The random partitions converge in distribution to the closure of the union of the chords coded by
the normalized stable excursion. The modules of the proof are not imported publicly: some of them
change the instances that Lean finds on `ℂ`.
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.Theorem17Limit

/-- The limit in Theorem 17, described by the stable excursion. -/
theorem theorem17_limit_proof (α : ℝ) (hα : 1 < α ∧ α ≤ 2) (μ : PMF ℕ) (hc : IsCritical μ)
    (hμ : μ 0 + μ 1 < 1) (hdom : InDomainOfAttraction μ α) :
    ∃ Y : Skorokhod.D 1 ℝ → NonemptyCompacts ℂ,
      AEMeasurable Y (StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)) ∧
      (∀ᵐ Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)),
        (Y Z : Set ℂ) = closure (codedUnion Z)) ∧
      ConvergesInLaw (offspringWeight μ) toCompact
        ((StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)).map Y) :=
  CompactConvergence.theorem17_limit_of_stableDomain α hα μ hc hμ
    (StableDomainBridge.exists_stableDomain hα hc hμ hdom)

end SimplyGeneratedNoncrossingPartitions.Theorem17Limit
