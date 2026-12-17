/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.StableDomainBridge
public import SimplyGeneratedNoncrossingPartitions.Proofs.CompactConvergence

/-! # Convergence to the explicit stable lamination law, under the hypotheses of Theorem 17 -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.ExplicitConvergence

/-- Convergence to the explicit law, under the hypotheses of Theorem 17. -/
theorem convergesInLaw_complexLaminationLaw {α : ℝ} (hα : 1 < α ∧ α ≤ 2) {μ : PMF ℕ}
    (hc : IsCritical μ) (hμ : μ 0 + μ 1 < 1) (hdom : InDomainOfAttraction μ α) :
    ConvergesInLaw (offspringWeight μ) toCompact
      (LaminationLawTransport.complexLaminationLaw α : Measure (NonemptyCompacts ℂ)) := by
  obtain ⟨B, hB⟩ := StableDomainBridge.exists_stableDomain hα hc hμ hdom
  exact CompactConvergence.convergesInLaw_toCompact_explicit hα hB

end SimplyGeneratedNoncrossingPartitions.ExplicitConvergence
