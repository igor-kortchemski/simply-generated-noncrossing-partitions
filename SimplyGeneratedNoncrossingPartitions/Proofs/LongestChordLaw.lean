/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.ChordFunctional
public import SimplyGeneratedNoncrossingPartitions.Proofs.ExplicitConvergence

/-! # The limiting law of the longest chord -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.LongestChordLaw

local instance : BorelSpace (NonemptyCompacts ℂ) := ⟨rfl⟩

/-- The law of the longest chord of the limiting lamination of index `α`. -/
noncomputable def longestChordLaw (α : ℝ) : ProbabilityMeasure ℝ :=
  (LaminationLawTransport.complexLaminationLaw α).map chordFunctional

/-- The longest chord converges to the explicit law, under the hypotheses of Theorem 17. -/
theorem convergesInLaw_longestChordLaw {α : ℝ} (hα : 1 < α ∧ α ≤ 2) {μ : PMF ℕ}
    (hc : IsCritical μ) (hμ : μ 0 + μ 1 < 1) (hdom : InDomainOfAttraction μ α) :
    ConvergesInLaw (offspringWeight μ) longestChord (longestChordLaw α : Measure ℝ) := by
  intro F
  have h := ExplicitConvergence.convergesInLaw_complexLaminationLaw hα hc hμ hdom
    (F.compContinuous ⟨chordFunctional, continuous_chordFunctional⟩)
  have hint : ∫ x, F x ∂(longestChordLaw α : Measure ℝ) =
      ∫ K, F (chordFunctional K)
        ∂(LaminationLawTransport.complexLaminationLaw α : Measure (NonemptyCompacts ℂ)) :=
    integral_map continuous_chordFunctional.measurable.aemeasurable
      F.continuous.aestronglyMeasurable
  rw [hint]
  simpa only [longestChord_eq_chordFunctional, BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk] using h

end SimplyGeneratedNoncrossingPartitions.LongestChordLaw
