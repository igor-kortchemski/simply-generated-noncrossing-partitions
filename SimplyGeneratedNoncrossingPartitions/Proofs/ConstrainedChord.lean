/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.LongestChordLaw
import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.ConstrainedTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.Example9

/-! # The longest chord of a uniform constrained partition -/

@[expose] public section

open Filter Topology MeasureTheory Set BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.ConstrainedChord

open ConstrainedTransport LongestChordLaw

/-- The longest chord of a uniform constrained partition converges to that of the Brownian
triangulation. -/
theorem tendsto_uniformExpectation_longestChord (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A)
    (hA1 : A ≠ {1}) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => uniformExpectation A n fun P => F (longestChord n P)) (constrainedSizes A)
      (𝓝 (∫ x, F x ∂(longestChordLaw 2 : Measure ℝ))) := by
  obtain ⟨ξ, hξ, -⟩ := Example9.constrainedParameter_existsUnique A hA hA0 hA1
  obtain ⟨μ, hμ, hc, h01, hv, -⟩ := exists_constrainedPMF A hA hA0 hA1 ξ hξ
  have hb : 0 < ξ.toNNReal := Real.toNNReal_pos.2 hξ.1
  have hweight : offspringWeight μ = fun k => ξ.toNNReal ^ k * constrainedWeight A k := by
    funext k
    have hC : 0 ≤ ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k :=
      tsum_nonneg fun k => indicator_nonneg (fun _ _ => pow_nonneg hξ.1.le _) _
    apply NNReal.coe_injective
    have hcast (j : ℕ) : ((μ j).toNNReal : ℝ) = constrainedLaw A ξ j := hμ j
    simp only [offspringWeight, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, hcast,
      constrainedLaw_eq_tilt A hξ, constrainedWeight_zero, Real.coe_toNNReal ξ hξ.1.le]
    have : (1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k) ≠ 0 := by positivity
    field_simp
    simp
  have h := convergesInLaw_longestChordLaw ⟨one_lt_two, le_rfl⟩ hc h01 (Or.inl ⟨rfl, hv⟩) F
  rw [hweight, ConditionedTreeTransport.admissible_blockTilt _ _ hb, admissible_constrained] at h
  simpa only [ConditionedTreeTransport.expectation_blockTilt _ _ hb, expectation_constrained]
    using h

end SimplyGeneratedNoncrossingPartitions.ConstrainedChord
