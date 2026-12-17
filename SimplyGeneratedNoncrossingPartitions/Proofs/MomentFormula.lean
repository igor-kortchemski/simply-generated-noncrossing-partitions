/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.MomentFormulaCombinatorics
public import SimplyGeneratedNoncrossingPartitions.Proofs.MomentFormulaAnalysis

/-! # Moments and signed free cumulants -/

public section

open MeasureTheory Set

namespace SimplyGeneratedNoncrossingPartitions.MomentFormula

/-- The moments of a compactly supported probability measure are the non-crossing partition sums
of its free cumulants. -/
theorem moment_eq_sum_freeCumulants_proof (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ) (n : ℕ)
    (_hn : 1 ≤ n) :
    ∫ t, t ^ n ∂μ = ∑ P : NonCrossingPartition n, ∏ B ∈ P.1.parts, κ B.card := by
  let k : ℕ → ℂ := fun j => (κ j : ℂ)
  have he (j : ℕ) : ((∫ t, t ^ j ∂μ : ℝ) : ℂ) = partitionMoment k j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hj := trueMoment_recurrence μ hμ κ hκ j
      dsimp only at hj
      rw [hj, partitionMoment_recurrence k j]
      apply Finset.sum_congr rfl
      intro c _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hb := c.blocksFun_le i
      have hp := c.one_le_blocksFun i
      exact ih _ (by omega)
  apply Complex.ofReal_injective
  change _ = Complex.ofRealHom (partitionMoment κ n)
  rw [he]
  simp only [partitionMoment, map_sum, map_prod]
  rfl

end SimplyGeneratedNoncrossingPartitions.MomentFormula
