/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Existence and uniqueness of free cumulants

A compactly supported probability measure on `ℝ` has a unique sequence of free cumulants. The
proof inverts the Cauchy transform as an analytic function near infinity, and identifies the first
two cumulants with the mean and the variance.
-/

@[expose] public section

open Filter Topology MeasureTheory Set FormalMultilinearSeries
open scoped NNReal ENNReal

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.FreeCumulants

/-- The extension at zero of the Cauchy transform in the reciprocal variable. -/
def reciprocalCauchy (μ : Measure ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 0 else cauchyTransform μ u⁻¹

/-- The integral of the (n)-th power with respect to the given measure. -/
def moment (μ : Measure ℝ) (n : ℕ) : ℝ := ∫ t, t ^ n ∂μ

/-- The complex power series of the free cumulants, indexed from the first cumulant. -/
def complexR (κ : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, (κ (n + 1) : ℂ) * z ^ n

private def scalarSum (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, c n * z ^ n

private theorem scalarSum_zero (c : ℕ → ℂ) : scalarSum c 0 = c 0 := by
  simpa [scalarSum, ofScalars_sum_eq, smul_eq_mul] using ofScalarsSum_zero (E := ℂ) c

private theorem scalarSum_hasSeries {c : ℕ → ℂ} (h : 0 < (ofScalars ℂ c).radius) :
    HasFPowerSeriesAt (scalarSum c) (ofScalars ℂ c) 0 := by
  have heq : (ofScalars ℂ c).sum = scalarSum c := by
    funext z
    exact (ofScalars_sum_eq c z).trans (tsum_congr fun n => smul_eq_mul (c n) (z ^ n))
  exact heq ▸ ((ofScalars ℂ c).hasFPowerSeriesOnBall h).hasFPowerSeriesAt

private theorem eventually_scalar_hasSum {c : ℕ → ℂ} {f : ℂ → ℂ}
    (h : HasFPowerSeriesAt f (ofScalars ℂ c) 0) :
    ∀ᶠ z in 𝓝 0, HasSum (fun n => c n * z ^ n) (f z) := by
  simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using h.eventually_hasSum

private theorem scalar_hasDerivAt {c : ℕ → ℂ} {f : ℂ → ℂ}
    (h : HasFPowerSeriesAt f (ofScalars ℂ c) 0) : HasDerivAt f (c 1) 0 := by
  simpa [ofScalars_apply_eq, smul_eq_mul] using h.hasDerivAt

private theorem radius_pos_of_summable {c : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : Summable (fun n => c n * z ^ n)) : 0 < (ofScalars ℂ c).radius := by
  have hb : (‖z‖₊ : ℝ≥0∞) ≤ (ofScalars ℂ c).radius := by
    apply (ofScalars ℂ c).le_radius_of_tendsto
    simpa [ofScalars_norm, norm_mul, norm_pow] using h.tendsto_atTop_zero.norm
  exact lt_of_lt_of_le (by simpa using hz) hb

private theorem moment_bound (μ : Measure ℝ) (hμ : IsCompact μ.support) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ t ∂μ, ‖t‖ ≤ B := by
  obtain ⟨B, hB⟩ := hμ.isBounded.exists_norm_le
  refine ⟨max B 1, by positivity, ?_⟩
  filter_upwards [μ.support_mem_ae] with t ht
  exact (hB t ht).trans (le_max_left _ _)

private theorem norm_moment_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {B : ℝ}
    (hB : ∀ᵐ t ∂μ, ‖t‖ ≤ B) (n : ℕ) : ‖(moment μ n : ℂ)‖ ≤ B ^ n := by
  rw [Complex.norm_real]
  simpa [moment] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := fun t : ℝ => t ^ n)
      (hB.mono fun t ht => by rw [norm_pow]; gcongr))

private theorem moment_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : moment μ 0 = 1 := by
  simp [moment]

private def momentSum (μ : Measure ℝ) (j : ℕ) : ℂ → ℂ :=
  scalarSum (fun n => (moment μ (n + j) : ℂ))

private theorem momentSum_hasSeries (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (j : ℕ) :
    HasFPowerSeriesAt (momentSum μ j) (ofScalars ℂ fun n => (moment μ (n + j) : ℂ)) 0 := by
  obtain ⟨B, hB, hbound⟩ := moment_bound μ hμ
  have hr₀ : 0 < (2 * B)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) hB)
  let r : ℝ≥0 := ⟨(2 * B)⁻¹, hr₀.le⟩
  let c : ℕ → ℂ := fun n => (moment μ (n + j) : ℂ)
  change HasFPowerSeriesAt (scalarSum c) (ofScalars ℂ c) 0
  apply scalarSum_hasSeries
  have hr : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr hr₀
  refine hr.trans_le ((ofScalars ℂ c).le_radius_of_bound (r := r) (B ^ j) ?_)
  intro n
  rw [ofScalars_norm]
  calc
    ‖c n‖ * (r : ℝ) ^ n ≤ B ^ (n + j) * (r : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (norm_moment_le μ hbound _) (by positivity)
    _ = (B * (r : ℝ)) ^ n * B ^ j := by rw [pow_add, mul_pow]; ring
    _ ≤ B ^ j := by
      have hrB : B * (r : ℝ) = 1 / 2 := by change B * (2 * B)⁻¹ = 1 / 2; field_simp
      rw [hrB]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

/-- The Cauchy transform at reciprocal arguments expands in the moments near zero. -/
theorem reciprocalCauchy_eventually_hasSum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∀ᶠ u in 𝓝 0, HasSum (fun n : ℕ => (moment μ n : ℂ) * u ^ (n + 1))
      (reciprocalCauchy μ u) := by
  obtain ⟨B, hB, hbound⟩ := moment_bound μ hμ
  have hsmall : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ * B < 1 := by
    apply (continuous_norm.continuousAt.mul continuousAt_const).eventually_lt
      (continuousAt_const (y := (1 : ℝ)))
    simp
  filter_upwards [hsmall] with u hu
  by_cases hu0 : u = 0
  · subst u
    simp [reciprocalCauchy]
  let f (n : ℕ) (t : ℝ) : ℂ := u * (u * (t : ℂ)) ^ n
  have hnorm (n : ℕ) : ∀ᵐ t ∂μ, ‖f n t‖ ≤ ‖u‖ * (‖u‖ * B) ^ n :=
    hbound.mono fun t ht => by
      simp only [f, norm_mul, norm_pow, Complex.norm_real]
      gcongr
  have hint (n : ℕ) : Integrable (f n) μ :=
    .of_bound (by fun_prop) _ (hnorm n)
  have hs : Summable (fun n => ∫ t, ‖f n t‖ ∂μ) := by
    refine ((summable_geometric_of_lt_one (by positivity) hu).mul_left ‖u‖).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    intro n
    simpa using integral_mono_ae (hint n).norm (integrable_const _) (hnorm n)
  have hterm (n : ℕ) : (∫ t, f n t ∂μ) = (moment μ n : ℂ) * u ^ (n + 1) := by
    have hfun : f n = fun t : ℝ => u ^ (n + 1) * ((t : ℂ) ^ n) := by
      ext t : 1
      simp only [f, mul_pow, pow_succ]
      ring
    rw [hfun, integral_const_mul, moment, ← integral_complex_ofReal, mul_comm]
    simp
  have hsum : (∫ t, (∑' n, f n t) ∂μ) = reciprocalCauchy μ u := by
    rw [reciprocalCauchy, ite_eq_right hu0, cauchyTransform]
    apply integral_congr_ae
    filter_upwards [hbound] with t ht
    have ht' : ‖u * (t : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_lt hu
    have hs' := (hasSum_geometric_of_norm_lt_one ht').mul_left u
    rw [hs'.tsum_eq]
    change u * (1 - u * (t : ℂ))⁻¹ = (u⁻¹ - (t : ℂ))⁻¹
    have heq : u⁻¹ - (t : ℂ) = (1 - u * (t : ℂ)) * u⁻¹ := by field_simp
    rw [heq, mul_inv_rev, inv_inv]
  simpa only [hterm, hsum] using hasSum_integral_of_summable_integral_norm hint hs

private theorem reciprocalCauchy_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    reciprocalCauchy μ =ᶠ[𝓝 0] fun u => u * momentSum μ 0 u := by
  filter_upwards [reciprocalCauchy_eventually_hasSum μ hμ,
    eventually_scalar_hasSum (momentSum_hasSeries μ hμ 0)] with u hF hM
  apply HasSum.unique hF
  simpa only [Nat.add_zero, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hM.mul_left u

private theorem momentSum_succ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    momentSum μ 0 =ᶠ[𝓝 0] fun u => 1 + u * momentSum μ 1 u := by
  filter_upwards [eventually_scalar_hasSum (momentSum_hasSeries μ hμ 0),
    eventually_scalar_hasSum (momentSum_hasSeries μ hμ 1)] with u h₀ h₁
  rw [← h₀.tsum_eq, h₀.summable.tsum_eq_zero_add, ← (h₁.mul_left u).tsum_eq]
  simp only [Nat.add_zero, pow_zero, moment_zero, Complex.ofReal_one, mul_one]
  rw [add_right_inj]
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

private theorem momentSum_zero (μ : Measure ℝ) (j : ℕ) :
    momentSum μ j 0 = (moment μ j : ℂ) := by
  simp [momentSum, scalarSum_zero]

/-- The reciprocal Cauchy transform is analytic at zero and has derivative one there. -/
theorem reciprocalCauchy_analytic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    AnalyticAt ℂ (reciprocalCauchy μ) 0 ∧ HasDerivAt (reciprocalCauchy μ) 1 0 := by
  have hM := momentSum_hasSeries μ hμ 0
  refine ⟨(analyticAt_id.mul hM.analyticAt).congr (reciprocalCauchy_eq μ hμ).symm, ?_⟩
  have hd : HasDerivAt (fun u => u * momentSum μ 0 u)
      (1 * momentSum μ 0 0 + 0 * (moment μ (1 + 0) : ℂ)) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul (scalar_hasDerivAt hM)
  simpa only [one_mul, zero_mul, add_zero, momentSum_zero, moment_zero, Complex.ofReal_one]
    using hd.congr_of_eventuallyEq (reciprocalCauchy_eq μ hμ)

/-- The complex R-transform has the cumulants as its power series coefficients. -/
theorem complexR_hasSeries {μ : Measure ℝ} {κ : ℕ → ℝ}
    (hκ : IsFreeCumulantSequence μ κ) :
    HasFPowerSeriesAt (complexR κ) (ofScalars ℂ fun n => (κ (n + 1) : ℂ)) 0 := by
  obtain ⟨z, hz, hz0⟩ := (hκ.and self_mem_nhdsWithin).exists
  exact scalarSum_hasSeries (radius_pos_of_summable (by simpa using hz0) hz.1)

private def inverseArgument (R : ℂ → ℂ) (z : ℂ) : ℂ := z / (1 + z * R z)

private theorem inverseArgument_zero (R : ℂ → ℂ) : inverseArgument R 0 = 0 := by
  simp [inverseArgument]

private theorem inverseArgument_hasDerivAt {R : ℂ → ℂ} {a : ℂ}
    (hR : HasDerivAt R a 0) : HasDerivAt (inverseArgument R) 1 0 := by
  have hd : HasDerivAt (fun z => 1 + z * R z) (0 + (1 * R 0 + 0 * a)) 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasDerivAt_id 0).mul hR)
  have he : HasDerivAt (inverseArgument R)
      ((1 * (1 + 0 * R 0) - 0 * (0 + (1 * R 0 + 0 * a))) / (1 + 0 * R 0) ^ 2) 0 :=
    (hasDerivAt_id 0).div hd (by simp)
  simpa only [zero_mul, add_zero, one_mul, sub_zero, one_pow, div_one] using he

private theorem eventually_denominator_ne {R : ℂ → ℂ} (hR : ContinuousAt R 0) :
    ∀ᶠ z : ℂ in 𝓝 0, 1 + z * R z ≠ 0 := by
  have hc : ContinuousAt (fun z : ℂ => 1 + z * R z) 0 :=
    continuousAt_const.add (continuousAt_id.mul hR)
  exact hc.eventually_ne (by simp)

/-- The normalized reciprocal argument of a cumulant sequence inverts the Cauchy germ. -/
theorem reciprocalCauchy_inverse_of_isFreeCumulantSequence {μ : Measure ℝ} {κ : ℕ → ℝ}
    (hκ : IsFreeCumulantSequence μ κ) :
    ∀ᶠ z in 𝓝 0, reciprocalCauchy μ (z / (1 + z * complexR κ z)) = z := by
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
  · filter_upwards [hκ, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_denominator_ne (complexR_hasSeries hκ).continuousAt)] with z hz hz0 hd
    have hz' : z ≠ (0 : ℂ) := by simpa using hz0
    rw [reciprocalCauchy, ite_eq_right (div_ne_zero hz' hd)]
    have heq : (z / (1 + z * complexR κ z))⁻¹ = 1 / z + complexR κ z := by
      rw [inv_div]
      field_simp
    rw [heq]
    exact hz.2
  · simp [reciprocalCauchy]

/-- Every free cumulant sequence has a positive radius `cumulantRadius`. -/
theorem cumulantRadius_pos {μ : Measure ℝ} {κ : ℕ → ℝ}
    (hκ : IsFreeCumulantSequence μ κ) : 0 < cumulantRadius κ := by
  obtain ⟨z, hz, hz0⟩ := (hκ.and self_mem_nhdsWithin).exists
  have hz' : z ≠ (0 : ℂ) := by simpa using hz0
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz'
  have hs : Summable (fun n : ℕ => (κ n : ℂ) * z ^ n) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [pow_succ, mul_assoc] using hz.1.mul_right z
  have he : ∀ᶠ n : ℕ in atTop, ‖(κ n : ℂ) * z ^ n‖ < 1 :=
    hs.tendsto_atTop_zero.norm.eventually_lt tendsto_const_nhds (by norm_num)
  rw [cumulantRadius, ENNReal.inv_pos]
  refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal ‖z‖⁻¹) ?_ ENNReal.ofReal_lt_top)
  refine limsup_le_of_le (hf := ⟨0, fun _ _ => bot_le⟩) ?_
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  rw [one_div, ENNReal.rpow_inv_le_iff (by exact_mod_cast hn0), ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (by positivity)]
  have hn' : |κ n| * ‖z‖ ^ n < 1 := by
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using hn
  apply ENNReal.ofReal_le_ofReal
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hzpos _)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hn'.le

private theorem momentSum_conj (μ : Measure ℝ) (j : ℕ) (u : ℂ) :
    momentSum μ j (star u) = star (momentSum μ j u) := by
  simp [momentSum, scalarSum, RCLike.conj_tsum, map_mul, map_pow]

private theorem reciprocalCauchy_conj (μ : Measure ℝ) (u : ℂ) :
    reciprocalCauchy μ (star u) = star (reciprocalCauchy μ u) := by
  by_cases hu : u = 0
  · simp [hu, reciprocalCauchy]
  rw [reciprocalCauchy, reciprocalCauchy, ite_eq_right hu, ite_eq_right (by simpa using hu),
    cauchyTransform, cauchyTransform]
  change _ = (starRingEnd ℂ) (∫ t, (u⁻¹ - (t : ℂ))⁻¹ ∂μ)
  rw [← integral_conj (𝕜 := ℂ)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change ((starRingEnd ℂ u)⁻¹ - (t : ℂ))⁻¹ = (starRingEnd ℂ) ((u⁻¹ - (t : ℂ))⁻¹)
    simp [map_sub, map_inv₀]

private theorem exists_inverse (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∃ U : ℂ → ℂ, U 0 = 0 ∧ AnalyticAt ℂ U 0 ∧ HasDerivAt U 1 0 ∧
      (∀ᶠ z in 𝓝 0, reciprocalCauchy μ (U z) = z) ∧
      (∀ᶠ u in 𝓝 0, U (reciprocalCauchy μ u) = u) := by
  obtain ⟨ha, hd⟩ := reciprocalCauchy_analytic μ hμ
  have hF0 : reciprocalCauchy μ 0 = 0 := by simp [reciprocalCauchy]
  have hne : deriv (reciprocalCauchy μ) 0 ≠ 0 := by simp [hd.deriv]
  let U := ha.hasStrictDerivAt.localInverse _ _ _ hne
  have hl : ∀ᶠ u in 𝓝 0, U (reciprocalCauchy μ u) = u :=
    ha.hasStrictDerivAt.eventually_left_inverse hne
  have hU0 : U 0 = 0 := by
    have he := Filter.EventuallyEq.eq_of_nhds (f := fun u => U (reciprocalCauchy μ u))
      (g := fun u => u) hl
    rwa [hF0] at he
  refine ⟨U, hU0, ?_, ?_, ?_, hl⟩
  · simpa only [hF0] using ha.analyticAt_localInverse hne
  · simpa only [hF0, hd.deriv, inv_one] using
      (ha.hasStrictDerivAt.to_localInverse hne).hasDerivAt
  · simpa only [hF0] using ha.hasStrictDerivAt.eventually_right_inverse hne

private theorem inverse_eventually_conj {μ : Measure ℝ} {U : ℂ → ℂ}
    (hU0 : U 0 = 0) (hU : ContinuousAt U 0)
    (hr : ∀ᶠ z in 𝓝 0, reciprocalCauchy μ (U z) = z)
    (hl : ∀ᶠ u in 𝓝 0, U (reciprocalCauchy μ u) = u) :
    ∀ᶠ z in 𝓝 0, U (star z) = star (U z) := by
  have ht : Tendsto (fun z => star (U z)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z => star (U z)) 0 := hU.star
    change Tendsto _ _ (𝓝 (star (U 0))) at hc
    rwa [hU0, star_zero] at hc
  filter_upwards [hr, ht.eventually hl] with z hz hleft
  simpa only [reciprocalCauchy_conj, hz] using hleft

private theorem scalar_series_of_analytic {R : ℂ → ℂ} (hR : AnalyticAt ℂ R 0) :
    ∃ c : ℕ → ℂ, HasFPowerSeriesAt R (ofScalars ℂ c) 0 := by
  obtain ⟨p, hp⟩ := hR
  refine ⟨p.coeff, ?_⟩
  have heq : ofScalars ℂ p.coeff = p := by
    funext n
    apply (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin n) ℂ).symm.injective
    exact coeff_ofScalars
  rw [heq]
  exact hp

private theorem real_coefficients {R : ℂ → ℂ} {c : ℕ → ℂ}
    (hR : HasFPowerSeriesAt R (ofScalars ℂ c) 0)
    (hc : ∀ᶠ z in 𝓝 0, R (star z) = star (R z)) :
    ∀ n, ((c n).re : ℂ) = c n := by
  let d : ℕ → ℂ := fun n => star (c n)
  have hrad : (ofScalars ℂ d).radius = (ofScalars ℂ c).radius := by
    apply le_antisymm <;> apply radius_le_of_le <;> simp [d]
  have hd := scalarSum_hasSeries (c := d) (hrad ▸ hR.radius_pos)
  have ht : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 (star 0)) := continuous_star.continuousAt
    rwa [star_zero] at h
  have heq : scalarSum d =ᶠ[𝓝 0] R := by
    filter_upwards [ht.eventually (eventually_scalar_hasSum hR), hc] with z hz hcz
    have hs := (RCLike.hasSum_conj' (𝕜 := ℂ)).mpr hz
    change HasSum (fun n => star (c n * star z ^ n)) (star (R (star z))) at hs
    rw [hcz, star_star] at hs
    simpa [scalarSum, d, map_mul, map_pow] using hs.tsum_eq
  have hdc := (ofScalars_series_injective ℂ ℂ)
    (hd.eq_formalMultilinearSeries_of_eventually hR heq)
  exact fun n => Complex.conj_eq_iff_re.mp (congrFun hdc n)

private def inverseR (μ : Measure ℝ) (U : ℂ → ℂ) (z : ℂ) : ℂ :=
  momentSum μ 1 (U z) / momentSum μ 0 (U z)

private theorem inverseR_hasDerivAt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) {U : ℂ → ℂ} (hu : U 0 = 0) (hd : HasDerivAt U 1 0) :
    HasDerivAt (inverseR μ U) ((moment μ 2 : ℂ) - (moment μ 1 : ℂ) ^ 2) 0 := by
  have hM (j : ℕ) : HasDerivAt (momentSum μ j) (moment μ (1 + j) : ℂ) (U 0) :=
    hu.symm ▸ scalar_hasDerivAt (momentSum_hasSeries μ hμ j)
  have h₀ := (hM 0).comp 0 hd
  have h₁ := (hM 1).comp 0 hd
  have hne : (momentSum μ 0 ∘ U) 0 ≠ 0 := by
    simp [hu, momentSum_zero, moment_zero]
  have hh := h₁.div h₀ hne
  change HasDerivAt (inverseR μ U) _ 0 at hh
  simpa [hu, momentSum_zero, moment_zero, pow_two] using hh

private theorem inverseR_analytic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) {U : ℂ → ℂ} (hu : U 0 = 0) (ha : AnalyticAt ℂ U 0) :
    AnalyticAt ℂ (inverseR μ U) 0 := by
  have hM (j : ℕ) : AnalyticAt ℂ (momentSum μ j) (U 0) :=
    hu.symm ▸ (momentSum_hasSeries μ hμ j).analyticAt
  exact ((hM 1).comp ha).div ((hM 0).comp ha) (by
    simp [hu, momentSum_zero, moment_zero])

private theorem inverseR_formula (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) {U : ℂ → ℂ} (hu : U 0 = 0) (hc : ContinuousAt U 0)
    (hr : ∀ᶠ z in 𝓝 0, reciprocalCauchy μ (U z) = z) :
    ∀ᶠ z in 𝓝[≠] 0, U z ≠ 0 ∧ (U z)⁻¹ = 1 / z + inverseR μ U z := by
  have ht : Tendsto U (𝓝 (0 : ℂ)) (𝓝 0) := by
    change Tendsto U _ (𝓝 (U 0)) at hc
    rwa [hu] at hc
  have he := hr.and ((ht.eventually (reciprocalCauchy_eq μ hμ)).and
    (ht.eventually (momentSum_succ μ hμ)))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he, self_mem_nhdsWithin]
    with z ⟨hz, hm, hs⟩ hz0
  have hz' : z ≠ (0 : ℂ) := by simpa using hz0
  have hu' : U z ≠ 0 := by
    intro h
    exact hz' (by simpa [h, reciprocalCauchy] using hz.symm)
  refine ⟨hu', ?_⟩
  have hmz : U z * momentSum μ 0 (U z) = z := hm.symm.trans hz
  have hm0 : momentSum μ 0 (U z) ≠ 0 := by
    intro h
    exact hz' (by simpa [h] using hmz.symm)
  have heq : (U z)⁻¹ = momentSum μ 0 (U z) / z := by
    apply (eq_div_iff hz').2
    calc
      (U z)⁻¹ * z = (U z)⁻¹ * (U z * momentSum μ 0 (U z)) := congrArg _ hmz.symm
      _ = momentSum μ 0 (U z) := by rw [← mul_assoc, inv_mul_cancel₀ hu', one_mul]
  rw [heq, inverseR]
  field_simp
  linear_combination momentSum μ 0 (U z) * hs + momentSum μ 1 (U z) * hmz

private theorem complexR_eq_inverseR (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) {κ : ℕ → ℝ} (hκ : IsFreeCumulantSequence μ κ)
    {U : ℂ → ℂ} (hu : U 0 = 0) (ha : AnalyticAt ℂ U 0)
    (hr : ∀ᶠ z in 𝓝 0, reciprocalCauchy μ (U z) = z)
    (hl : ∀ᶠ u in 𝓝 0, U (reciprocalCauchy μ u) = u) :
    complexR κ =ᶠ[𝓝 0] inverseR μ U := by
  have hR := complexR_hasSeries hκ
  have ht : Tendsto (inverseArgument (complexR κ)) (𝓝 0) (𝓝 0) := by
    have hc : Tendsto (inverseArgument (complexR κ)) (𝓝 0)
        (𝓝 (inverseArgument (complexR κ) 0)) :=
      (inverseArgument_hasDerivAt (scalar_hasDerivAt hR)).continuousAt
    rwa [inverseArgument_zero] at hc
  have he : ∀ᶠ z in 𝓝 0, U z = inverseArgument (complexR κ) z := by
    filter_upwards [reciprocalCauchy_inverse_of_isFreeCumulantSequence hκ, ht.eventually hl]
      with z h₁ h₂
    exact (congrArg U h₁).symm.trans h₂
  apply (hR.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (inverseR_analytic μ hμ hu ha).continuousAt).1
  filter_upwards [inverseR_formula μ hμ hu ha.continuousAt hr,
    eventually_nhdsWithin_of_eventually_nhds he, self_mem_nhdsWithin] with z h₁ h₂ hz
  have hz' : z ≠ (0 : ℂ) := by simpa using hz
  apply add_left_cancel (a := 1 / z)
  calc
    1 / z + complexR κ z = (inverseArgument (complexR κ) z)⁻¹ := by
      rw [inverseArgument, inv_div]
      field_simp
    _ = 1 / z + inverseR μ U z := by rw [← h₂]; exact h₁.2

/-- The first free cumulant is the mean and the second is the variance. -/
theorem first_two_cumulants (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) {κ : ℕ → ℝ} (hκ : IsFreeCumulantSequence μ κ) :
    κ 1 = ∫ t, t ∂μ ∧ κ 2 = (∫ t, t ^ 2 ∂μ) - (∫ t, t ∂μ) ^ 2 := by
  obtain ⟨U, hU0, ha, hd, hr, hl⟩ := exists_inverse μ hμ
  have he := complexR_eq_inverseR μ hμ hκ hU0 ha hr hl
  have hc : complexR κ 0 = (κ 1 : ℂ) := scalarSum_zero _
  have h₁ : (κ 1 : ℂ) = (moment μ 1 : ℂ) := by
    rw [← hc, he.eq_of_nhds]
    simp [inverseR, hU0, momentSum_zero, moment_zero]
  have h₂ : (κ 2 : ℂ) = (moment μ 2 : ℂ) - (moment μ 1 : ℂ) ^ 2 :=
    (scalar_hasDerivAt (complexR_hasSeries hκ)).unique
      ((inverseR_hasDerivAt μ hμ hU0 hd).congr_of_eventuallyEq he)
  constructor
  · simpa [moment] using congrArg Complex.re h₁
  · have hh : (κ 2 : ℂ) = ((moment μ 2 - moment μ 1 ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact h₂
    have hh' : κ 2 = moment μ 2 - moment μ 1 ^ 2 := Complex.ofReal_injective hh
    simpa only [moment, pow_one] using hh'

/-- A compactly supported probability measure has a unique positive-index cumulant sequence. -/
theorem existsUnique_isFreeCumulantSequence_proof (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∃ κ : ℕ → ℝ, IsFreeCumulantSequence μ κ ∧
      ∀ κ' : ℕ → ℝ, IsFreeCumulantSequence μ κ' → ∀ n, 1 ≤ n → κ' n = κ n := by
  obtain ⟨U, hU0, ha, _, hr, hl⟩ := exists_inverse μ hμ
  obtain ⟨c, hc⟩ := scalar_series_of_analytic (inverseR_analytic μ hμ hU0 ha)
  have hreal := real_coefficients hc (by
    filter_upwards [inverse_eventually_conj hU0 ha.continuousAt hr hl] with z hz
    simp only [inverseR, hz, momentSum_conj, star_div₀])
  let κ : ℕ → ℝ
    | 0 => 0
    | n + 1 => (c n).re
  have hκ (n : ℕ) : (κ (n + 1) : ℂ) = c n := hreal n
  have hs : HasFPowerSeriesAt (inverseR μ U) (ofScalars ℂ fun n => (κ (n + 1) : ℂ)) 0 := by
    simpa only [hκ] using hc
  have hκinv : IsFreeCumulantSequence μ κ := by
    have he := eventually_nhdsWithin_of_eventually_nhds (s := ({0} : Set ℂ)ᶜ)
      ((eventually_scalar_hasSum hs).and hr)
    filter_upwards [he, inverseR_formula μ hμ hU0 ha.continuousAt hr] with z ⟨hz, hF⟩ ⟨hne, hK⟩
    refine ⟨hz.summable, ?_⟩
    rw [hz.tsum_eq, ← hK]
    simpa only [reciprocalCauchy, ite_eq_right hne] using hF
  refine ⟨κ, hκinv, fun κ' hκ' n hn => ?_⟩
  have he := complexR_eq_inverseR μ hμ hκ' hU0 ha hr hl
  have hcoeff := (ofScalars_series_injective ℂ ℂ)
    ((complexR_hasSeries hκ').eq_formalMultilinearSeries_of_eventually hs he)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  exact Complex.ofReal_injective (congrFun hcoeff k)

end SimplyGeneratedNoncrossingPartitions.FreeCumulants
