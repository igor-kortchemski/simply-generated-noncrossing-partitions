/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.MomentFormulaCombinatorics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic relations between moments and the Cauchy transform

Integration of a geometric series gives the generating function of the moments, the power series
of the inverse of the Cauchy transform, and the recurrence satisfied by the moments.
-/

public section

open Filter MeasureTheory Set Topology

namespace SimplyGeneratedNoncrossingPartitions.MomentFormula

/-- Integration of the geometric series gives the generating function of the moments. -/
theorem moment_hasSum (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ᵐ t ∂μ, ‖t‖ ≤ R) {u : ℂ} (hu : ‖u‖ * R < 1) :
    HasSum (fun n : ℕ => ((∫ t, t ^ n ∂μ : ℝ) : ℂ) * u ^ n)
      (∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂μ) := by
  let F (n : ℕ) (t : ℝ) : ℂ := (u * (t : ℂ)) ^ n
  have hb (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ (‖u‖ * R) ^ n := by
    filter_upwards [hbound] with t ht
    dsimp [F]
    rw [norm_pow, norm_mul, Complex.norm_real]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) _
  have hi (n : ℕ) : Integrable (F n) μ :=
    Integrable.of_bound (by
      have hc : Continuous (F n) := by unfold F; fun_prop
      exact hc.aestronglyMeasurable) _ (hb n)
  have hs : Summable (fun n => ∫ t, ‖F n t‖ ∂μ) := by
    apply ((hasSum_geometric_of_lt_one (mul_nonneg (norm_nonneg u) hR) hu).summable).of_nonneg_of_le
    · exact fun _ => integral_nonneg fun _ => norm_nonneg _
    · intro n
      simpa using integral_mono_ae (hi n).norm (integrable_const _) (hb n)
  have hsum := hasSum_integral_of_summable_integral_norm hi hs
  have htarget : (∫ t, (∑' n, F n t) ∂μ) = ∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hbound] with t ht
    apply (hasSum_geometric_of_norm_lt_one ?_).tsum_eq
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg u)).trans_lt hu
  rw [htarget] at hsum
  have hcoeff (n : ℕ) : (∫ t, F n t ∂μ) =
      ((∫ t, t ^ n ∂μ : ℝ) : ℂ) * u ^ n := by
    simp only [F, mul_pow, integral_const_mul, ← Complex.ofReal_pow]
    have hcast : (∫ t : ℝ, ((t ^ n : ℝ) : ℂ) ∂μ) =
        ((∫ t, t ^ n ∂μ : ℝ) : ℂ) := by
      exact integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun t : ℝ => t ^ n)
    rw [hcast, mul_comm]
  simpa only [hcoeff] using hsum

/-- The Cauchy transform at reciprocal arguments expands in the moments near zero. -/
theorem cauchyTransform_inv_hasSum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      HasSum (fun n : ℕ => ((∫ t, t ^ n ∂μ : ℝ) : ℂ) * u ^ (n + 1))
        (cauchyTransform μ u⁻¹) := by
  obtain ⟨R, hR, hbound⟩ := hμ.isBounded.exists_pos_norm_le
  have hr : ∀ᵐ t ∂μ, ‖t‖ ≤ R := (show ∀ᵐ t ∂μ, t ∈ μ.support from μ.support_mem_ae).mono hbound
  have hu : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ * R < 1 :=
    ((continuous_norm.mul continuous_const).continuousAt.eventually_lt continuousAt_const)
      (by simp)
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hne
  have hne' : u ≠ 0 := hne
  have hs := (moment_hasSum μ hR.le hr hu).mul_right u
  have htarget : (∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂μ) * u =
      cauchyTransform μ u⁻¹ := by
    rw [← integral_mul_const, cauchyTransform]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    have hu' : ‖u * (t : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_lt hu
    have hid : u⁻¹ - (t : ℂ) = u⁻¹ * (1 - u * (t : ℂ)) := by
      field_simp
    rw [hid, mul_inv_rev, inv_inv]
  rw [← htarget]
  simpa only [pow_succ, mul_assoc] using hs

open FormalMultilinearSeries

private def prepend (a : ℂ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => a
  | n + 1 => c n

private theorem hasSum_prepend {c : ℕ → ℂ} {z S : ℂ}
    (h : HasSum (fun n => c n * z ^ n) S) (a : ℂ) :
    HasSum (fun n => prepend a c n * z ^ n) (a + S * z) := by
  apply (hasSum_nat_add_iff' 1).1
  simpa [prepend, pow_succ, mul_assoc, add_comm] using h.mul_right z

private theorem scalarSeries_pos {c : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hc : Summable (fun n => c n * z ^ n)) :
    0 < (ofScalars ℂ c).radius := by
  have hn : 0 < ‖z‖₊ := nnnorm_pos.2 hz
  refine (ENNReal.coe_pos.mpr hn).trans_le ?_
  apply le_radius_of_tendsto (l := 0)
  simpa only [ofScalars_norm, coe_nnnorm, norm_mul, norm_pow, norm_zero] using
    hc.tendsto_atTop_zero.norm

private noncomputable abbrev scalarSum (c : ℕ → ℂ) : ℂ → ℂ := fun z => ∑' n, c n * z ^ n

private theorem scalarSeriesAt {c : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hc : Summable (fun n => c n * z ^ n)) :
    HasFPowerSeriesAt (scalarSum c) (ofScalars ℂ c) 0 := by
  have h := ((ofScalars ℂ c).hasFPowerSeriesOnBall (scalarSeries_pos hz hc)).hasFPowerSeriesAt
  change HasFPowerSeriesAt (ofScalarsSum c) _ _ at h
  simpa only [ofScalarsSum_eq_tsum, smul_eq_mul, scalarSum] using h

private theorem scalarSeries_hasSum {c : ℕ → ℂ}
    (h : HasFPowerSeriesAt (scalarSum c) (ofScalars ℂ c) 0) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => c n * z ^ n) (scalarSum c z) := by
  simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using h.eventually_hasSum

private theorem coeff_scalarComp (a b : ℕ → ℂ) (n : ℕ) :
    ((ofScalars ℂ a).comp (ofScalars ℂ b)).coeff n =
      ∑ c : Composition n, a c.length * ∏ i : Fin c.length, b (c.blocksFun i) := by
  change (∑ c : Composition n, (ofScalars ℂ a).compAlongComposition (ofScalars ℂ b) c)
    (fun _ => 1) = _
  simp only [sum_apply, compAlongComposition_apply,
    apply_eq_prod_smul_coeff, coeff_ofScalars, applyComposition_apply_prod,
    Function.comp_def, Finset.prod_const_one, mul_one, smul_eq_mul, mul_comm]

/-- The Cauchy transform inverse relation gives the moment recurrence by analytic composition. -/
theorem trueMoment_recurrence (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ) :
    let m : ℕ → ℂ := fun n => ((∫ t, t ^ n ∂μ : ℝ) : ℂ)
    let w := unitLeaf (fun n => (κ n : ℂ))
    ∀ n : ℕ, m n = ∑ c : Composition n,
      w c.length * ∏ i : Fin c.length, m (c.blocksFun i - 1) := by
  dsimp only
  let m : ℕ → ℂ := fun n => ((∫ t, t ^ n ∂μ : ℝ) : ℂ)
  let r : ℕ → ℂ := fun n => (κ (n + 1) : ℂ)
  let b := prepend 0 m
  let w := unitLeaf (fun n => (κ n : ℂ))
  have hw : w = prepend 1 r := by
    funext j
    cases j <;> rfl
  let M := scalarSum m
  let F := scalarSum b
  let A := scalarSum w
  change ∀ n : ℕ, m n = ∑ c : Composition n,
    w c.length * ∏ i : Fin c.length, m (c.blocksFun i - 1)
  obtain ⟨R, hR, hbound⟩ := hμ.isBounded.exists_pos_norm_le
  have hr : ∀ᵐ t ∂μ, ‖t‖ ≤ R :=
    (show ∀ᵐ t ∂μ, t ∈ μ.support from μ.support_mem_ae).mono hbound
  let x : ℂ := ((2 * R)⁻¹ : ℝ)
  have hxpos : 0 < (2 * R)⁻¹ := by positivity
  have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hxR : ‖x‖ * R < 1 := by
    change ‖(((2 * R)⁻¹ : ℝ) : ℂ)‖ * R < 1
    rw [Complex.norm_real, Real.norm_of_nonneg hxpos.le]
    have h : (2 * R)⁻¹ * R = 1 / 2 := by field_simp
    linarith
  have hm := moment_hasSum μ hR.le hr hxR
  have hM : HasFPowerSeriesAt M (ofScalars ℂ m) 0 := scalarSeriesAt hx hm.summable
  have hF : HasFPowerSeriesAt F (ofScalars ℂ b) 0 :=
    scalarSeriesAt hx (hasSum_prepend hm 0).summable
  obtain ⟨z, hz, hzr⟩ := (hκ.and
    (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ ({0} : Set ℂ)ᶜ)).exists
  have hA : HasFPowerSeriesAt A (ofScalars ℂ w) 0 := by
    apply scalarSeriesAt (show z ≠ 0 from hzr)
    rw [hw]
    exact (hasSum_prepend hz.1.hasSum 1).summable
  have hf0 : F 0 = 0 := by
    have hh : ofScalarsSum b (0 : ℂ) = b 0 • (1 : ℂ) := ofScalarsSum_zero b
    simpa only [ofScalarsSum_eq_tsum, smul_eq_mul, F, scalarSum, b, prepend, zero_mul] using hh
  have ha0 : A 0 = 1 := by
    have hh : ofScalarsSum w (0 : ℂ) = w 0 • (1 : ℂ) := ofScalarsSum_zero w
    simpa only [ofScalarsSum_eq_tsum, smul_eq_mul, A, scalarSum, w, unitLeaf, one_mul] using hh
  -- Taking the reciprocal of the inverse Cauchy transform gives this change of variable.
  let U (z : ℂ) := z / A z
  have hcU : ContinuousAt U 0 :=
    continuousAt_id.div hA.continuousAt (by simp [ha0])
  have htU : Tendsto U (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [U] using hcU.tendsto.mono_left nhdsWithin_le_nhds
    · have hAn : ∀ᶠ z in 𝓝 0, A z ≠ 0 :=
        hA.continuousAt.eventually_ne (by simp [ha0])
      filter_upwards [hAn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hAz hz
      exact div_ne_zero (show z ≠ 0 from hz) hAz
  have hFM : ∀ᶠ u in 𝓝[≠] (0 : ℂ), F u = M u * u := by
    filter_upwards [(scalarSeries_hasSum hM).filter_mono nhdsWithin_le_nhds] with u hu
    simpa [F, scalarSum, b] using (hasSum_prepend hu 0).tsum_eq
  have hFG : ∀ᶠ u in 𝓝[≠] (0 : ℂ), F u = cauchyTransform μ u⁻¹ := by
    filter_upwards [cauchyTransform_inv_hasSum μ hμ] with u hu
    have ht : HasSum (fun n => b n * u ^ n) (cauchyTransform μ u⁻¹) := by
      apply (hasSum_nat_add_iff' 1).1
      simpa [b, prepend] using hu
    exact ht.tsum_eq
  have hEq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), M (U z) = A (F (U z)) := by
    filter_upwards [hκ, htU.eventually hFM, htU.eventually hFG,
      htU.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with z hz hm' hg' hu hz0
    have hz0' : z ≠ 0 := hz0
    have hu' : U z ≠ 0 := hu
    have haw : A z = 1 + scalarSum r z * z := by
      change scalarSum w z = _
      rw [hw]
      exact (hasSum_prepend hz.1.hasSum 1).tsum_eq
    have hk : (U z)⁻¹ = 1 / z + scalarSum r z := by
      rw [show (U z)⁻¹ = A z / z by simp [U], haw, add_div, mul_div_cancel_right₀ _ hz0']
    have hFUz : F (U z) = z := hg'.trans (hk ▸ hz.2)
    rw [hFUz]
    apply mul_right_cancel₀ hu'
    rw [← hm', hFUz, show A z * U z = z by
      have ha : A z ≠ 0 := by
        intro h
        exact hu' (by simp [U, h])
      dsimp [U]
      field_simp]
  have hAc : HasFPowerSeriesAt (A ∘ F) ((ofScalars ℂ w).comp (ofScalars ℂ b)) 0 :=
    (show HasFPowerSeriesAt A (ofScalars ℂ w) (F 0) by rw [hf0]; exact hA).comp hF
  -- The image of the punctured neighborhood supplies zeros accumulating at the origin.
  have hGerm : M =ᶠ[𝓝 0] A ∘ F := by
    rcases hM.analyticAt.eventually_eq_or_eventually_ne hAc.analyticAt with h | h
    · exact h
    · exact False.elim ((hEq.and (htU.eventually h)).exists.elim fun _ h' => h'.2 h'.1)
  have he := hM.eq_formalMultilinearSeries_of_eventually hAc hGerm
  intro n
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  rw [coeff_ofScalars, coeff_scalarComp] at hcoeff
  convert hcoeff using 1
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hi := c.one_le_blocksFun i
  cases h : c.blocksFun i with
  | zero => omega
  | succ k => simp [b, prepend]

end SimplyGeneratedNoncrossingPartitions.MomentFormula
