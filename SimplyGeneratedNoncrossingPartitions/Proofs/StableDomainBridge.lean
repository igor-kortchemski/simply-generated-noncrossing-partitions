/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import BGW.StableTrees.Attraction.StableDomainTail
public import BGW.StableTrees.Scalar.FiniteVariance

/-! # Bridges to the stable-domain interface for offspring laws -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SimplyGeneratedNoncrossingPartitions.StableDomainBridge

/-- `IsCritical` is the criticality of random-trees-lean. -/
theorem critical_bgw {μ : PMF ℕ} (hc : IsCritical μ) :
    BGW.StableTrees.IsCritical μ :=
  hc

/-- If the masses at zero and one do not exhaust the law, the mass at one is not one. -/
theorem offspring_one_ne {μ : PMF ℕ} (hμ : μ 0 + μ 1 < 1) : μ 1 ≠ 1 := by
  intro h
  have hone : 1 ≤ μ 0 + μ 1 := by simp [h]
  exact (not_le_of_gt hμ) hone

/-- A critical law with more than the masses at zero and one has positive mass at zero. -/
theorem offspring_zero_ne {μ : PMF ℕ}
    (hc : IsCritical μ) (hμ : μ 0 + μ 1 < 1) : μ 0 ≠ 0 :=
  (critical_bgw hc).apply_zero_ne_zero (offspring_one_ne hμ)

/-- A finite second-moment sum puts the offspring coordinate in `L²`. -/
theorem memLp_offspring_of_secondMoment {μ : PMF ℕ}
    (h : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable]
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun k : ℕ => sq_nonneg (k : ℝ)), lintegral_countable']
  simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using h

/-- The second moment of the integer step law is the critical offspring variance. -/
theorem step_secondMoment_eq_criticalVariance {μ : PMF ℕ}
    (h : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂BGW.StableTrees.stepLaw μ) = criticalVariance μ := by
  have hmem := memLp_offspring_of_secondMoment h
  rw [BGW.StableTrees.stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hshift : MemLp (fun k : ℕ => (k : ℝ) - 1) 2 μ.toMeasure :=
    hmem.sub (memLp_const (1 : ℝ))
  have hint' : Integrable (fun k : ℕ => ((k : ℝ) - 1) ^ 2) μ.toMeasure :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).1 hshift
  rw [PMF.integral_eq_tsum μ _ hint']
  simp only [criticalVariance, smul_eq_mul]
  congr with k
  ring

/-- Critical nondegenerate offspring laws with finite second moment have Gaussian norming. -/
theorem finiteVariance_stableDomain {μ : PMF ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (h : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) :
    BGW.StableTrees.StableDomain μ 2
      (fun n : ℕ =>
        (Real.sqrt (criticalVariance μ) / Real.sqrt 2) * Real.sqrt n) := by
  simpa only [step_secondMoment_eq_criticalVariance h] using
    BGW.StableTrees.Scalar.stableDomain_of_finiteVariance (critical_bgw hc) hne
      (memLp_offspring_of_secondMoment h)

/-- The finite-variance and regularly varying tail descriptions supply a stable domain in the sense
of random-trees-lean. -/
theorem exists_stableDomain {μ : PMF ℕ} {α : ℝ}
    (hα : 1 < α ∧ α ≤ 2)
    (hc : IsCritical μ) (hμ : μ 0 + μ 1 < 1)
    (hdom : InDomainOfAttraction μ α) :
    ∃ B : ℕ → ℝ, BGW.StableTrees.StableDomain μ α B := by
  rcases hdom with ⟨rfl, hsecond⟩ | ⟨L, hL, htail⟩
  · exact ⟨_, BGW.StableTrees.Scalar.stableDomain_of_finiteVariance
      (critical_bgw hc) (offspring_one_ne hμ) (memLp_offspring_of_secondMoment hsecond)⟩
  · let L₀ : ℝ → ℝ := fun x => max (L x) 0
    have hmeas : Measurable L₀ := hL.1.max measurable_const
    have hnn : ∀ x, 0 < x → 0 ≤ L₀ x := fun _ _ => le_max_right _ _
    have hslow : BGW.Analysis.RegularVariation.SlowlyVarying L₀ := by
      intro c hcpos
      apply (hL.2.2 c hcpos).congr'
      filter_upwards [hL.2.1,
        (tendsto_id.const_mul_atTop hcpos).eventually hL.2.1] with x hx hcx
      change 0 < L (c * x) at hcx
      simp only [L₀, max_eq_left hx.le, max_eq_left hcx.le]
    have htail₀ : ∀ j : ℕ, 1 ≤ j →
        (μ.toMeasure (Set.Ici j)).toReal = (j : ℝ) ^ (-α) * L₀ j := by
      intro j hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (Nat.zero_lt_of_lt hj)
      have hpow : 0 < (j : ℝ) ^ (-α) := Real.rpow_pos_of_pos hjpos _
      have hprod : 0 ≤ (j : ℝ) ^ (-α) * L j := by
        rw [← htail j hj]
        exact ENNReal.toReal_nonneg
      have hLj : 0 ≤ L j := nonneg_of_mul_nonneg_right hprod hpow
      rw [PMF.toMeasure_apply μ measurableSet_Ici, htail j hj]
      simp only [L₀, max_eq_left hLj]
    exact BGW.StableTrees.Attraction.exists_stableDomain_of_tail
      (critical_bgw hc) (offspring_one_ne hμ) hα hmeas hnn hslow htail₀

/-- A stable-domain norming can be shifted to positive indices and still tends to infinity. -/
theorem exists_norming_shifted {μ : PMF ℕ} {α : ℝ}
    (hα : 1 < α ∧ α ≤ 2)
    (hc : IsCritical μ) (hμ : μ 0 + μ 1 < 1)
    (hdom : InDomainOfAttraction μ α) :
    ∃ B : ℕ → ℝ, BGW.StableTrees.StableDomain μ α B ∧
      (∀ n, 0 < B (n + 1)) ∧
      Tendsto (fun n => B (n + 1)) atTop atTop := by
  obtain ⟨B, hB⟩ := exists_stableDomain hα hc hμ hdom
  exact ⟨B, hB, fun n => hB.pos (n + 1) (Nat.succ_pos n),
    (BGW.StableTrees.Scalar.tendsto_atTop hB).comp (tendsto_add_atTop_nat 1)⟩

end SimplyGeneratedNoncrossingPartitions.StableDomainBridge
