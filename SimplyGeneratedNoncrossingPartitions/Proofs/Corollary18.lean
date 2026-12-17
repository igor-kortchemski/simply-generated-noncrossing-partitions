/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.LongestChordLaw

/-!
# The longest chord of the stable lamination (Corollary 18)

Under the hypotheses of Theorem 17, the length of the longest chord of the random partition
converges in distribution to the longest chord of the limiting lamination.
-/

public section

open MeasureTheory BGW

namespace SimplyGeneratedNoncrossingPartitions.Corollary18

/-- Corollary 18, with the law of the longest chord of the limiting lamination. -/
theorem corollary18_proof (α : ℝ) (hα : 1 < α ∧ α ≤ 2) :
    ∃ C : Measure ℝ, IsProbabilityMeasure C ∧
      ∀ μ : PMF ℕ, IsCritical μ → μ 0 + μ 1 < 1 → InDomainOfAttraction μ α →
        ConvergesInLaw (offspringWeight μ) longestChord C :=
  ⟨LongestChordLaw.longestChordLaw α, inferInstance,
    fun _ hc hμ hdom => LongestChordLaw.convergesInLaw_longestChordLaw hα hc hμ hdom⟩

end SimplyGeneratedNoncrossingPartitions.Corollary18
