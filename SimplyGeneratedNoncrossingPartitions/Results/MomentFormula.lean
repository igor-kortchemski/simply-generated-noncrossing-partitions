/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.MomentFormula

/-! # Moments and free cumulants, equation (1) -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- The relation between moments and free cumulants (the paper's equation (1)): the `n`-th moment
of `μ` is the sum over the non-crossing partitions of `[n]` of the product of the free cumulants
of the block sizes. -/
theorem moment_eq_sum_freeCumulants (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ) (n : ℕ)
    (hn : 1 ≤ n) :
    ∫ t, t ^ n ∂μ = ∑ P : NonCrossingPartition n, ∏ B ∈ P.1.parts, κ B.card := by
  exact MomentFormula.moment_eq_sum_freeCumulants_proof μ hμ κ hκ n hn

end SimplyGeneratedNoncrossingPartitions
