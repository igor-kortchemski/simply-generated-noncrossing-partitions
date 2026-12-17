/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.ExplicitConvergence

/-!
# Convergence to the stable lamination (Theorem 17)

For an offspring law `μ` of mean `1` with `μ(0) + μ(1) < 1`, in the domain of attraction of a stable
law, the random partitions with weights `μ(k) / μ(0)` converge in distribution to a limit which
only depends on the index. The modules of the proof are not imported publicly: some of
them change the instances that Lean finds on `ℂ`.
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.Theorem17

/-- Theorem 17, from the convergence for the stable domain of random-trees-lean. -/
theorem theorem17_proof (α : ℝ) (hα : 1 < α ∧ α ≤ 2) :
    ∃ L : Measure (NonemptyCompacts ℂ), IsProbabilityMeasure L ∧
      (∀ᵐ K : NonemptyCompacts ℂ ∂L, (K : Set ℂ) ⊆ Metric.closedBall 0 1) ∧
      ∀ μ : PMF ℕ, IsCritical μ → μ 0 + μ 1 < 1 → InDomainOfAttraction μ α →
        ConvergesInLaw (offspringWeight μ) toCompact L :=
  ⟨LaminationLawTransport.complexLaminationLaw α, inferInstance,
    LaminationLawTransport.complexLaminationLaw_supported α,
    fun _ hc hμ hdom => ExplicitConvergence.convergesInLaw_complexLaminationLaw hα hc hμ hdom⟩

end SimplyGeneratedNoncrossingPartitions.Theorem17
