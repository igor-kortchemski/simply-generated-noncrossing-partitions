/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.ResidualMarks
public import SimplyGeneratedNoncrossingPartitions.Proofs.MarkedFourierBound
public import BGW.LocallyFinite.MarkedConditioning.Joint
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian limit of the degree counts of a conditioned tree

For a critical offspring law `μ` of finite variance with `μ(1) ≠ 1`, the degree counts of a tree
conditioned on its size, centered and scaled, converge to a centered Gaussian vector. The proof
applies Fourier analysis to the bridge law of the offspring sequence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open BGW.StableTrees.Scalar
open SimplyGeneratedNoncrossingPartitions.ResidualMarks
open SimplyGeneratedNoncrossingPartitions.MarkedFourier
open SimplyGeneratedNoncrossingPartitions.MarkedFourierBound
open scoped ENNReal Topology BoundedContinuousFunction InnerProductSpace Matrix

namespace SimplyGeneratedNoncrossingPartitions.ConditionedGaussian

noncomputable section

variable {μ : PMF ℕ}

/-- The size filter on which the bridge of length n + 1 has positive mass. -/
def bridgeSizes (μ : PMF ℕ) : Filter ℕ :=
  atTop ⊓ 𝓟 {n | iidLaw μ (n + 1) (BGW.countBridges (n + 1)) ≠ 0}

/-- The offspring word law conditioned on the bridge event. -/
def bridgeLaw (μ : PMF ℕ) (n : ℕ) : Measure (Fin (n + 1) → ℕ) :=
  (iidLaw μ (n + 1))[|BGW.countBridges (n + 1)]

private theorem tendsto_sqrt_nat : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem phase_pow_clt (W : ℕ → ℝ) (hW : MemLp W 2 μ.toMeasure)
    (hmean : ∫ k, W k ∂μ.toMeasure = 0) :
    Tendsto (fun n : ℕ => (∫ k, phase ((√(n : ℝ))⁻¹ * W k) ∂μ.toMeasure) ^ (n + 1))
      atTop (𝓝 (Complex.exp (-((∫ k, W k ^ 2 ∂μ.toMeasure : ℝ) : ℂ) / 2))) := by
  let v := ∫ k, W k ^ 2 ∂μ.toMeasure
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  rcases hv.eq_or_lt with hzero | hpos
  · have hae : ∀ᵐ k ∂μ.toMeasure, W k ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hW.integrable_sq).mp hzero.symm
    have he (n : ℕ) : (∫ k, phase ((√(n : ℝ))⁻¹ * W k) ∂μ.toMeasure) = 1 := by
      calc
        _ = ∫ k : ℕ, (1 : ℂ) ∂μ.toMeasure := by
          apply integral_congr_ae
          filter_upwards [hae] with k hk
          have hk' : W k = 0 := by nlinarith
          simp [hk']
        _ = 1 := by simp
    change Tendsto _ _ (𝓝 (Complex.exp (-(v : ℂ) / 2)))
    simp only [← hzero, Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero, he, one_pow]
    exact tendsto_const_nhds
  · let s := √v
    have hs : s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hs₂ : s ^ 2 = v := Real.sq_sqrt hv
    let W' := fun k => W k / s
    have hW' : Measurable W' := measurable_of_countable _
    have hm : ∫ k, W' k ∂μ.toMeasure = 0 := by
      simp only [W', integral_div, hmean, zero_div]
    have h2 : ∫ k, W' k ^ 2 ∂μ.toMeasure = 1 := by
      simp only [W', div_pow, integral_div, hs₂]
      exact div_self hpos.ne'
    have h := tendsto_charFun_inv_sqrt_mul_pow (P := μ.toMeasure) hW'.aemeasurable hm h2 s
    have hcf (x : ℝ) : charFun (μ.toMeasure.map W') (x * s) =
        ∫ k, phase (x * W k) ∂μ.toMeasure := by
      rw [charFun_apply_real, integral_map hW'.aemeasurable (by fun_prop)]
      congr 1
      funext k
      have hh : x * s * W' k = x * W k := by dsimp [W']; field_simp
      simp only [phase, ← Complex.ofReal_mul, hh]
    simp_rw [hcf] at h
    have hc : Continuous (fun x : ℝ => ∫ k, phase (x * W k) ∂μ.toMeasure) := by
      have he (x : ℝ) : (∫ k, phase (x * W k) ∂μ.toMeasure) = markedCF μ W 0 x := by
        simp [markedCF]
      simp_rw [he]
      exact (continuous_markedCF μ W).comp (continuous_const.prodMk continuous_id)
    have h1 : Tendsto (fun n : ℕ => ∫ k, phase ((√(n : ℝ))⁻¹ * W k) ∂μ.toMeasure)
        atTop (𝓝 1) := by
      have ht₀ : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_sqrt_nat
      have ht := hc.continuousAt (x := 0).tendsto.comp ht₀
      change Tendsto (fun n : ℕ => ∫ k, phase ((√(n : ℝ))⁻¹ * W k) ∂μ.toMeasure)
        atTop _ at ht
      simpa only [zero_mul, phase_zero, integral_const, probReal_univ, one_smul] using ht
    have hcast : (s : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast hs₂
    change Tendsto _ _ (𝓝 (Complex.exp (-(v : ℂ) / 2)))
    simpa only [pow_succ, mul_one, hcast] using h.mul h1

private theorem integral_combination_sq (h₂ : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure)
    (V : ℕ → ℝ) (hV : MemLp V 2 μ.toMeasure)
    (horth : ∫ k, step k * V k ∂μ.toMeasure = 0) (a : ℝ) :
    ∫ k, (a * step k + V k) ^ 2 ∂μ.toMeasure =
      a ^ 2 * criticalVariance μ + ∫ k, V k ^ 2 ∂μ.toMeasure := by
  have hx := memLp_step h₂
  have hi : Integrable (fun k => step k * V k) μ.toMeasure :=
    memLp_one_iff_integrable.mp (hx.fun_mul hV)
  have he (k : ℕ) : (a * step k + V k) ^ 2 =
      (a ^ 2 * step k ^ 2 + (2 * a) * (step k * V k)) + V k ^ 2 := by ring
  simp_rw [he]
  have hs : Integrable (fun k => step k ^ 2) μ.toMeasure := hx.integrable_sq
  have h₁ : Integrable (fun k => a ^ 2 * step k ^ 2) μ.toMeasure := hs.const_mul _
  have h₂' : Integrable (fun k => 2 * a * (step k * V k)) μ.toMeasure := hi.const_mul _
  have h₃ : Integrable (fun k => a ^ 2 * step k ^ 2 + 2 * a * (step k * V k))
      μ.toMeasure := h₁.add h₂'
  rw [integral_add h₃ hV.integrable_sq, integral_add h₁ h₂', integral_const_mul,
    integral_const_mul, integral_step_sq h₂, horth, mul_zero, add_zero]


private theorem tendsto_fourierIntegral
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (h₂ : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure)
    (V : ℕ → ℝ) (hV : MemLp V 2 μ.toMeasure)
    (hm : ∫ k, V k ∂μ.toMeasure = 0) (ho : ∫ k, step k * V k ∂μ.toMeasure = 0) :
    let d : ℝ := latticeSpan μ
    let a : ℝ := criticalVariance μ / (2 * d ^ 2)
    Tendsto (fun n : ℕ => (√(n : ℝ) : ℂ) *
      ∫ θ in -Real.pi..Real.pi,
        phase (θ / d) * markedCF μ V (θ / d) (√(n : ℝ))⁻¹ ^ (n + 1))
      atTop (𝓝 (Complex.exp (-((∫ k, V k ^ 2 ∂μ.toMeasure : ℝ) : ℂ) / 2) *
        ((∫ v : ℝ, Real.exp (-a * v ^ 2) : ℝ) : ℂ))) := by
  dsimp only
  let d : ℝ := latticeSpan μ
  have hd : 0 < d := by dsimp [d]; exact_mod_cast latticeSpan_pos hc hne
  let a := criticalVariance μ / (2 * d ^ 2)
  have ha : 0 < a := div_pos (criticalVariance_pos h₂ hc hne) (by positivity)
  let s := fun n : ℕ => √(n : ℝ)
  let G := fun n : ℕ => fun θ : ℝ =>
    phase (θ / d) * markedCF μ V (θ / d) (s n)⁻¹ ^ (n + 1)
  let K := fun n : ℕ => Ioc (-(Real.pi * s n)) (Real.pi * s n)
  let F := fun n : ℕ => (K n).indicator (fun v => G n (v / s n))
  let L := fun v : ℝ => Complex.exp (-((∫ k, V k ^ 2 ∂μ.toMeasure : ℝ) : ℂ) / 2) *
    (Real.exp (-a * v ^ 2) : ℂ)
  obtain ⟨c, C, hc₀, hC, hbound⟩ := norm_markedCF_pow_le hc hne V hV
  have hsc (v : ℝ) (n : ℕ) :
      G n (v / s n) = phase (v / s n / d) *
        (∫ k, phase ((s n)⁻¹ * ((v / d) * step k + V k)) ∂μ.toMeasure) ^ (n + 1) := by
    unfold G markedCF
    congr 2
    apply integral_congr_ae
    filter_upwards with k
    congr 1
    unfold step
    simp only [div_eq_mul_inv]
    ring
  have hlim (v : ℝ) : Tendsto (fun n => G n (v / s n)) atTop (𝓝 (L v)) := by
    let W := fun k => (v / d) * step k + V k
    have hX := memLp_step h₂
    have hW : MemLp W 2 μ.toMeasure := (hX.const_mul _).add hV
    have hmW : ∫ k, W k ∂μ.toMeasure = 0 := by
      unfold W
      rw [integral_add ((hX.integrable (by norm_num)).const_mul _) (hV.integrable (by norm_num)),
        integral_const_mul, integral_step h₂ hc, hm, mul_zero, add_zero]
    have h := phase_pow_clt W hW hmW
    have ht₀ : Tendsto (fun n => v / s n / d) atTop (𝓝 0) := by
      simpa only [s, Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul] using
        (((tendsto_inv_atTop_zero.comp tendsto_sqrt_nat).const_mul v).div_const d)
    have ht := continuous_phase.continuousAt (x := 0).tendsto.comp ht₀
    have he : Complex.exp (-((∫ k, W k ^ 2 ∂μ.toMeasure : ℝ) : ℂ) / 2) = L v := by
      unfold W L
      rw [integral_combination_sq h₂ V hV ho, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      unfold a
      push_cast
      ring
    rw [he] at h
    simpa only [hsc, s, Function.comp_apply, phase_zero, one_mul] using ht.mul h
  have hF : Tendsto (fun n => ∫ v, F n v) atTop (𝓝 (∫ v, L v)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun v => C * Real.exp (-(c / d ^ 2) * v ^ 2))
    · exact Eventually.of_forall fun n => (((continuous_phase.comp (by fun_prop :
          Continuous (fun v : ℝ => v / s n / d))).mul
        (((continuous_markedCF μ V).comp (by fun_prop :
          Continuous (fun v : ℝ => (v / s n / d, (s n)⁻¹)))).pow _)).measurable.indicator
          measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards with v
      by_cases hv : v ∈ K n
      · have hs : 0 < s n := Real.sqrt_pos.2 (by exact_mod_cast hn)
        have ht : |v / d / s n| ≤ Real.pi / d := by
          rw [abs_div, abs_of_pos hs, abs_div, abs_of_pos hd, div_div, div_le_div_iff₀
            (mul_pos hd hs) hd, mul_comm d (s n), ← mul_assoc,
            mul_le_mul_iff_left₀ hd]
          exact abs_le.mpr ⟨hv.1.le, hv.2⟩
        have hswap : v / s n / d = v / d / s n := by simp only [div_div, mul_comm]
        rw [show -(c / d ^ 2) * v ^ 2 = -c * (v / d) ^ 2 by
          rw [div_pow]; ring]
        simpa only [F, G, indicator_of_mem hv, norm_mul, norm_pow, norm_phase, one_mul, hswap] using
          hbound n (v / d) hn ht
      · rw [show F n v = 0 from indicator_of_notMem hv _, norm_zero]
        positivity
    · exact ((integrable_exp_neg_mul_sq (div_pos hc₀ (by positivity : 0 < d ^ 2))).const_mul C)
    · filter_upwards with v
      apply (hlim v).congr'
      have hs := (tendsto_sqrt_nat.const_mul_atTop Real.pi_pos).eventually_gt_atTop |v|
      filter_upwards [hs] with n hn
      have hv : v ∈ K n := ⟨by linarith [neg_abs_le v], (le_abs_self v).trans hn.le⟩
      simp [F, hv]
  have hL : (∫ v, L v) = Complex.exp (-((∫ k, V k ^ 2 ∂μ.toMeasure : ℝ) : ℂ) / 2) *
      ((∫ v : ℝ, Real.exp (-a * v ^ 2) : ℝ) : ℂ) := by
    unfold L
    rw [integral_const_mul, integral_complex_ofReal]
  rw [hL] at hF
  apply hF.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < s n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have he := intervalIntegral.smul_integral_comp_mul_left (G n)
    (a := -(Real.pi * s n)) (b := Real.pi * s n) ((s n)⁻¹)
  have h₁ : (s n)⁻¹ * -(Real.pi * s n) = -Real.pi := by field_simp
  have h₂' : (s n)⁻¹ * (Real.pi * s n) = Real.pi := by field_simp
  rw [h₁, h₂'] at he
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioc]
  have hh : (-(Real.pi * s n)) ≤ Real.pi * s n := neg_le_self (by positivity)
  rw [← intervalIntegral.integral_of_le hh]
  have he' := congrArg (fun z : ℂ => s n • z) he
  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at he'
  change (∫ x in -(Real.pi * s n)..Real.pi * s n, G n (x / s n)) =
    (s n : ℂ) * ∫ θ in -Real.pi..Real.pi, G n θ
  simpa only [div_eq_inv_mul, Complex.real_smul] using he'

private theorem eventually_bridge_mass_ne_zero :
    ∀ᶠ n in bridgeSizes μ, iidLaw μ (n + 1) (BGW.countBridges (n + 1)) ≠ 0 :=
  mem_inf_of_right (mem_principal_self _)

private theorem bridgeNumerator_zero (n : ℕ) (h : ℝ) :
    bridgeNumerator μ (fun _ => 0) n h =
      ((iidLaw μ (n + 1) (BGW.countBridges (n + 1))).toReal : ℂ) := by
  simp [bridgeNumerator, measureReal_def, Complex.real_smul]

/-- Positive-mass bridge sizes are cofinal in the natural numbers. -/
theorem bridgeSizes_neBot (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (h₂ : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure) : (bridgeSizes μ).NeBot := by
  let d := latticeSpan μ
  have hd : 0 < d := latticeSpan_pos hc hne
  let a := criticalVariance μ / (2 * (d : ℝ) ^ 2)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 < a := div_pos (criticalVariance_pos h₂ hc hne) (by positivity)
  have hJ : (0 : ℝ) < ∫ v : ℝ, Real.exp (-a * v ^ 2) := by
    rw [integral_gaussian]
    positivity
  let J : ℂ := ((∫ v : ℝ, Real.exp (-a * v ^ 2) : ℝ) : ℂ)
  have hJ' : J ≠ 0 := by
    change ((∫ v : ℝ, Real.exp (-a * v ^ 2) : ℝ) : ℂ) ≠ 0
    exact_mod_cast hJ.ne'
  have h := tendsto_fourierIntegral hc hne h₂ (fun _ => 0) (by simp) (by simp) (by simp)
  change Tendsto _ _
    (𝓝 (Complex.exp (-((∫ _ : ℕ, (0 : ℝ) ^ 2 ∂μ.toMeasure : ℝ) : ℂ) / 2) * J)) at h
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero, Complex.ofReal_zero,
    neg_zero, zero_div, Complex.exp_zero, one_mul] at h
  have hv : Tendsto (fun m : ℕ => d * m) atTop atTop :=
    tendsto_atTop_mono (fun m => le_trans (one_mul m).ge
      (Nat.mul_le_mul_right m (Nat.one_le_of_lt hd))) tendsto_id
  have hn : ∀ᶠ m : ℕ in atTop, iidLaw μ (d * m + 1) (BGW.countBridges (d * m + 1)) ≠ 0 := by
    have h' := (h.comp hv).eventually
      (isOpen_compl_singleton.mem_nhds (show J ∈ ({0} : Set ℂ)ᶜ from hJ'))
    filter_upwards [h'] with m hm
    have hdiv : (latticeSpan μ : ℤ) ∣ ((d * m : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_right d m
    dsimp only [Function.comp_apply] at hm
    rw [← bridgeNumerator_fourier hc hne (fun _ => 0) (d * m) _ hdiv,
      bridgeNumerator_zero] at hm
    intro hz
    simp [hz] at hm
  apply frequently_mem_iff_neBot.mp
  rw [frequently_atTop]
  intro bound
  obtain ⟨m, hm⟩ := ((hv.eventually_ge_atTop bound).and hn).exists
  exact ⟨d * m, hm⟩

private theorem integral_phase_bridgeLaw (n : ℕ) (V : ℕ → ℝ) (h : ℝ) :
    (∫ ω, phase (h * ∑ i, V (ω i)) ∂bridgeLaw μ n) =
      bridgeNumerator μ V n h / bridgeNumerator μ (fun _ => 0) n h := by
  rw [bridgeLaw, ProbabilityTheory.cond, integral_smul_measure, bridgeNumerator_zero]
  simp [bridgeNumerator, div_eq_mul_inv, Complex.real_smul, mul_comm]

/-- The conditioned characteristic functions of a centered residual mark have a Gaussian limit. -/
theorem tendsto_bridge_phase (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (h₂ : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure)
    (V : ℕ → ℝ) (hV : MemLp V 2 μ.toMeasure)
    (hm : ∫ k, V k ∂μ.toMeasure = 0) (ho : ∫ k, step k * V k ∂μ.toMeasure = 0) :
    Tendsto (fun n : ℕ => ∫ ω, phase ((√(n : ℝ))⁻¹ * ∑ i, V (ω i)) ∂bridgeLaw μ n)
      (bridgeSizes μ) (𝓝 (Complex.exp (-((∫ k, V k ^ 2 ∂μ.toMeasure : ℝ) : ℂ) / 2))) := by
  let d : ℝ := latticeSpan μ
  let a := criticalVariance μ / (2 * d ^ 2)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast latticeSpan_pos hc hne
  have ha : 0 < a := div_pos (criticalVariance_pos h₂ hc hne) (by positivity)
  let J : ℂ := ((∫ v : ℝ, Real.exp (-a * v ^ 2) : ℝ) : ℂ)
  have hJ : J ≠ 0 := by
    have hp : 0 < ∫ v : ℝ, Real.exp (-a * v ^ 2) := by
      rw [integral_gaussian]
      positivity
    dsimp [J]
    exact_mod_cast hp.ne'
  let H := fun (W : ℕ → ℝ) (n : ℕ) =>
    (√(n : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * bridgeNumerator μ W n (√(n : ℝ))⁻¹)
  have hlim (W : ℕ → ℝ) (hW : MemLp W 2 μ.toMeasure)
      (hmW : ∫ k, W k ∂μ.toMeasure = 0) (hoW : ∫ k, step k * W k ∂μ.toMeasure = 0) :
      Tendsto (H W) (bridgeSizes μ)
        (𝓝 (Complex.exp (-((∫ k, W k ^ 2 ∂μ.toMeasure : ℝ) : ℂ) / 2) * J)) := by
    apply ((tendsto_fourierIntegral hc hne h₂ W hW hmW hoW).mono_left inf_le_left).congr'
    filter_upwards [eventually_bridge_mass_ne_zero (μ := μ)] with n hn
    dsimp only [H]
    rw [bridgeNumerator_fourier hc hne W n _ (span_dvd_of_bridge hc hne hn)]
  have h0 : Tendsto (H (fun _ => 0)) (bridgeSizes μ) (𝓝 J) := by
    simpa using hlim (fun _ => 0) (by simp) (by simp) (by simp)
  have h := (hlim V hV hm ho).div h0 hJ
  rw [mul_div_cancel_right₀ _ hJ] at h
  apply h.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono
    (inf_le_left : bridgeSizes μ ≤ atTop)] with n hn
  rw [integral_phase_bridgeLaw]
  dsimp [H]
  have hs : (√(n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn : (0 : ℝ) < n)).ne'
  have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hs hp)]

/-- The covariance matrix of the limiting Gaussian. -/
def covarianceMatrix {k : ℕ} (μ : PMF ℕ) (A : Fin k → Set ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => projectedCov μ (A i) (A j)

/-- The centered Gaussian law with the projected covariance. -/
def gaussianLaw {k : ℕ} (μ : PMF ℕ) (A : Fin k → Set ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) :=
  ⟨multivariateGaussian 0 (covarianceMatrix μ A), inferInstance⟩

/-- The marked count vector with the centering and clock used in Theorem 16. -/
def normalizedCounts {k : ℕ} (μ : PMF ℕ) (A : Fin k → Set ℕ) (n : ℕ)
    (ω : Fin (n + 1) → ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ((∑ i, mark (A j) (ω i)) - n * mass μ (A j))

private theorem sum_step_bridge {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : ω ∈ BGW.countBridges (n + 1)) : ∑ i, step (ω i) = -1 := by
  change ∑ i, ω i + 1 = n + 1 at hω
  have hn : ∑ i, ω i = n := by omega
  have hx : ∑ i, (ω i : ℝ) = n := by exact_mod_cast hn
  simp [step, Finset.sum_sub_distrib, hx]

private theorem normalizedCounts_apply_of_bridge {k n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : ω ∈ BGW.countBridges (n + 1)) (A : Fin k → Set ℕ) (j : Fin k) :
    normalizedCounts μ A n ω j = (√(n : ℝ))⁻¹ *
      ((∑ i, residual μ (A j) (ω i)) +
        (mass μ (A j) - centredMoment μ (A j) / criticalVariance μ)) := by
  change (√(n : ℝ))⁻¹ * _ = _
  congr 1
  simp only [ResidualMarks.residual, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_step_bridge hω, Nat.cast_add,
    Nat.cast_one]
  ring

open scoped InnerProductSpace Matrix in
private theorem normalizedCounts_inner {k n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : ω ∈ BGW.countBridges (n + 1)) (A : Fin k → Set ℕ)
    (t : EuclideanSpace ℝ (Fin k)) :
    ⟪normalizedCounts μ A n ω, t⟫_ℝ = (√(n : ℝ))⁻¹ *
      (∑ i, linearMark μ A (WithLp.ofLp t) (ω i)) +
      (√(n : ℝ))⁻¹ *
        ∑ j, t j * (mass μ (A j) - centredMoment μ (A j) / criticalVariance μ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  unfold dotProduct
  let s := (√(n : ℝ))⁻¹
  let R := fun j i => ResidualMarks.residual μ (A j) (ω i)
  let b := fun j => mass μ (A j) - centredMoment μ (A j) / criticalVariance μ
  have he (j : Fin k) : t j * normalizedCounts μ A n ω j =
      s * (∑ i, t j * R j i) + s * (t j * b j) := by
    rw [normalizedCounts_apply_of_bridge hω, ← Finset.mul_sum]
    change t j * (s * ((∑ i, R j i) + b j)) = _
    ring
  change (∑ j, t j * normalizedCounts μ A n ω j) = _
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : (∑ j, ∑ i, t j * R j i) = ∑ i, linearMark μ A t.ofLp (ω i) :=
    Finset.sum_comm
  simp_rw [Finset.mul_sum (a := t.ofLp _) (s := Finset.univ)]
  change s * (∑ j, ∑ i, t j * R j i) + s * (∑ j, t j * b j) = _
  rw [hsum]


/-- The centered and scaled marked counts converge at every characteristic frequency. -/
theorem tendsto_bridgeCounts_charFun (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : ∑' r : ℕ, (r : ℝ≥0∞) ^ 2 * μ r < ∞) {k : ℕ} (A : Fin k → Set ℕ)
    (t : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n => charFun ((bridgeLaw μ n).map (normalizedCounts μ A n)) t)
      (bridgeSizes μ) (𝓝 (charFun (gaussianLaw μ A) t)) := by
  let W := linearMark μ A (WithLp.ofLp t)
  let b := ∑ j, t j * (mass μ (A j) - centredMoment μ (A j) / criticalVariance μ)
  have h₂ := memLp_offspring hvar
  have h := tendsto_bridge_phase hc hne h₂ W (memLp_linearMark h₂ A _)
    (integral_linearMark h₂ A _ hc) (integral_step_linearMark h₂ A _ hc hne)
  have hb : Tendsto (fun n : ℕ => phase ((√(n : ℝ))⁻¹ * b)) (bridgeSizes μ) (𝓝 1) := by
    have hb₀ : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * b) atTop (𝓝 0) := by
      have hh : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_sqrt_nat
      simpa only [zero_mul] using hh.mul_const b
    have hh := continuous_phase.continuousAt (x := 0).tendsto.comp hb₀
    change Tendsto (fun n : ℕ => phase ((√(n : ℝ))⁻¹ * b)) atTop _ at hh
    rw [phase_zero] at hh
    exact hh.mono_left inf_le_left
  have ht := h.mul hb
  rw [mul_one] at ht
  change Tendsto _ _ (𝓝 (charFun (multivariateGaussian 0 (covarianceMatrix μ A)) t))
  have hS : (covarianceMatrix μ A).PosSemidef := projectedCov_posSemidef h₂ A hc hne
  rw [charFun_multivariateGaussian hS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, covarianceMatrix]
  simp only [neg_div] at ht
  dsimp only [W] at ht
  rw [integral_linearMark_sq h₂ A _ hc hne] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [charFun_apply, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_cond_mem (μ := iidLaw μ (n + 1))
    (MeasurableSet.of_discrete : MeasurableSet (BGW.countBridges (n + 1)))] with ω hω
  rw [← phase_add, ← normalizedCounts_inner hω A]
  rfl

/-- The probability law of the normalized bridge counts, extended by the limit at absent sizes. -/
def bridgeCountsLaw {k : ℕ} (μ : PMF ℕ) (A : Fin k → Set ℕ) (n : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) := by
  classical
  exact if hn : iidLaw μ (n + 1) (BGW.countBridges (n + 1)) ≠ 0 then
    ⟨(bridgeLaw μ n).map (normalizedCounts μ A n), by
      have : IsProbabilityMeasure (bridgeLaw μ n) := cond_isProbabilityMeasure hn
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        inferInstance⟩
    else gaussianLaw μ A

/-- At every admissible size, the normalized count law is the bridge pushforward. -/
theorem coe_bridgeCountsLaw {k n : ℕ} (A : Fin k → Set ℕ)
    (hn : iidLaw μ (n + 1) (BGW.countBridges (n + 1)) ≠ 0) :
    (bridgeCountsLaw μ A n : Measure (EuclideanSpace ℝ (Fin k))) =
      (bridgeLaw μ n).map (normalizedCounts μ A n) := by
  have hg : bridgeCountsLaw μ A n = ⟨(bridgeLaw μ n).map (normalizedCounts μ A n), by
      have : IsProbabilityMeasure (bridgeLaw μ n) := cond_isProbabilityMeasure hn
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        inferInstance⟩ := by
    unfold bridgeCountsLaw
    exact dite_eq_left hn
  exact congrArg (fun p : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) =>
    (p : Measure (EuclideanSpace ℝ (Fin k)))) hg

/-- Weak convergence of the marked bridge laws with the clock used in Theorem 16. -/
theorem tendsto_bridgeCountsLaw (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : ∑' r : ℕ, (r : ℝ≥0∞) ^ 2 * μ r < ∞) {k : ℕ} (A : Fin k → Set ℕ) :
    Tendsto (bridgeCountsLaw μ A) atTop (𝓝 (gaussianLaw μ A)) := by
  have hbad (n : ℕ) (hn : ¬ iidLaw μ (n + 1) (BGW.countBridges (n + 1)) ≠ 0) :
      bridgeCountsLaw μ A n = gaussianLaw μ A := by
    unfold bridgeCountsLaw
    exact dite_eq_right hn
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have ht := tendsto_bridgeCounts_charFun hc hne hvar A t
  rw [tendsto_def] at ht ⊢
  intro s hs
  have he := ht s hs
  rw [bridgeSizes, mem_inf_principal] at he
  filter_upwards [he] with n hn
  change charFun (bridgeCountsLaw μ A n : Measure _) t ∈ s
  by_cases h : iidLaw μ (n + 1) (BGW.countBridges (n + 1)) ≠ 0
  · rw [coe_bridgeCountsLaw A h]
    exact hn h
  · rw [hbad n h]
    exact mem_of_mem_nhds hs

/-- Along admissible sizes the bridge count laws converge against all bounded continuous tests. -/
theorem tendsto_bridgeCounts_integral (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : ∑' r : ℕ, (r : ℝ≥0∞) ^ 2 * μ r < ∞) {k : ℕ} (A : Fin k → Set ℕ)
    (f : EuclideanSpace ℝ (Fin k) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, f (normalizedCounts μ A n ω) ∂bridgeLaw μ n) (bridgeSizes μ)
      (𝓝 (∫ x, f x ∂(gaussianLaw μ A : Measure (EuclideanSpace ℝ (Fin k))))) := by
  have hP := tendsto_bridgeCountsLaw hc hne hvar A
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP f).mono_left
    (inf_le_left : bridgeSizes μ ≤ atTop)
  apply hf.congr'
  filter_upwards [eventually_bridge_mass_ne_zero (μ := μ)] with n hn
  change (∫ x, f x ∂(bridgeCountsLaw μ A n : Measure (EuclideanSpace ℝ (Fin k)))) = _
  rw [coe_bridgeCountsLaw A hn]
  exact integral_map (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable

open BGW.LocallyFinite in
/-- The Bienaymé tree law conditioned to have size n + 1. -/
def treeLaw (μ : PMF ℕ) (n : ℕ) : Measure BGW.LocallyFinite.Tree :=
  (bienaymeLaw μ.toMeasure)[|sizeEvent (n + 1)]

open BGW.LocallyFinite in
/-- The vector of marked outdegree counts on a finite tree, extended by zero on other trees. -/
def treeCounts {k : ℕ} (A : Fin k → Set ℕ) (T : BGW.LocallyFinite.Tree) : Fin k → ℕ := by
  classical
  exact if h : ∃ t : BGW.PlaneTree, t.toLocallyFinite = T then
    fun j => BGW.PlaneTree.treeACount (A j) h.choose
  else 0

/-- The marked outdegree counts of a finite plane tree. -/
theorem treeCounts_toLocallyFinite {k : ℕ} (A : Fin k → Set ℕ) (t : BGW.PlaneTree) :
    treeCounts A t.toLocallyFinite = fun j => BGW.PlaneTree.treeACount (A j) t := by
  classical
  have ht : ∃ u : BGW.PlaneTree, u.toLocallyFinite = t.toLocallyFinite := ⟨t, rfl⟩
  unfold treeCounts
  rw [dite_eq_left ht, BGW.PlaneTree.toLocallyFinite_injective ht.choose_spec]

open BGW.StableTrees.LeafConditioning in
/-- The vector of marked outdegree counts is measurable. -/
theorem measurable_treeCounts {k : ℕ} (A : Fin k → Set ℕ) :
    Measurable (treeCounts A) := by
  classical
  apply measurable_to_countable'
  intro m
  have h : treeCounts A ⁻¹' {m} =
      finiteTreeEvent (fun t => ∀ j, BGW.PlaneTree.treeACount (A j) t = m j) ∪
        {T | ¬ ∃ t : BGW.PlaneTree, t.toLocallyFinite = T ∧ True} ∩ {T | (0 : Fin k → ℕ) = m} := by
    ext T
    by_cases hT : ∃ t : BGW.PlaneTree, t.toLocallyFinite = T
    · obtain ⟨t, rfl⟩ := hT
      simp [treeCounts_toLocallyFinite, toLocallyFinite_mem_finiteTreeEvent_iff, funext_iff,
        show (∃ u : BGW.PlaneTree, u.toLocallyFinite = t.toLocallyFinite) from ⟨t, rfl⟩]
    · have hnot (t : BGW.PlaneTree) : t.toLocallyFinite ≠ T := fun ht => hT ⟨t, ht⟩
      simp [treeCounts, finiteTreeEvent, hnot]
  rw [h]
  have hconst : MeasurableSet {T : BGW.LocallyFinite.Tree | (0 : Fin k → ℕ) = m} := by
    by_cases h0 : (0 : Fin k → ℕ) = m <;> simp [h0]
  exact (measurableSet_finiteTreeEvent _).union
    ((measurableSet_finiteTreeEvent fun _ => True).compl.inter hconst)

/-- The unscaled word count vector used in the tree bridge reduction. -/
def wordCounts {k N : ℕ} (A : Fin k → Set ℕ) (ω : Fin N → ℕ) : Fin k → ℕ :=
  fun j => BGW.wordACount (A j) (BGW.stepWord ω)

private theorem wordCounts_cast {k N : ℕ} (A : Fin k → Set ℕ) (ω : Fin N → ℕ) (j : Fin k) :
    (wordCounts A ω j : ℝ) = ∑ i, mark (A j) (ω i) := by
  classical
  rw [wordCounts, BGW.LocallyFinite.wordACount_stepWord_eq_card, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ω i ∈ A j <;> simp [mark, hi]

open BGW.LocallyFinite in
/-- The marked size identities of random-trees-lean give equality of the joint conditional count
laws. -/
theorem map_treeCounts_eq_map_wordCounts {k : ℕ} (A : Fin k → Set ℕ) (n : ℕ) :
    (treeLaw μ n).map (treeCounts A) = (bridgeLaw μ n).map (wordCounts A) := by
  classical
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.map_apply (measurable_treeCounts A) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), treeLaw, bridgeLaw,
    cond_apply (measurableSet_sizeEvent _), cond_apply MeasurableSet.of_discrete]
  have hT : sizeEvent (n + 1) ∩ treeCounts A ⁻¹' {m} = jointMarkedSizeEvent (n + 1) k A m := by
    ext T
    constructor
    · rintro ⟨hT, hm⟩
      rw [sizeEvent_eq_image] at hT
      obtain ⟨t, ht, rfl⟩ := hT
      rw [toLocallyFinite_mem_jointMarkedSizeEvent_iff]
      exact ⟨ht, fun j => by
        simpa [treeCounts_toLocallyFinite] using congrFun (mem_singleton_iff.mp hm) j⟩
    · rintro ⟨t, rfl, ht, hm⟩
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff _ _).mpr ht,
        by simpa [treeCounts_toLocallyFinite, funext_iff] using hm⟩
  have hW : BGW.countBridges (n + 1) ∩ wordCounts A ⁻¹' {m} =
      jointMarkedBridges (n + 1) k A m := by
    ext ω
    simp [jointMarkedBridges, wordCounts, funext_iff]
  rw [hT, hW, iidLaw, ← natCast_mul_bienaymeLaw_jointMarkedSizeEvent,
    ← natCast_mul_bienaymeLaw_sizeEvent_eq_pi]
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl (ENNReal.natCast_ne_top _))]
  have hN : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  let a := (bienaymeLaw μ.toMeasure (sizeEvent (n + 1)))⁻¹
  let b := bienaymeLaw μ.toMeasure (jointMarkedSizeEvent (n + 1) k A m)
  let N : ℝ≥0∞ := (n + 1 : ℕ)
  change a * b = N⁻¹ * a * (N * b)
  rw [show N⁻¹ * a * (N * b) = (N⁻¹ * N) * (a * b) by ac_rfl,
    ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top _), one_mul]

/-- The normalized degree counts of the size-conditioned Bienaymé tree. -/
def normalizedTreeCounts {k : ℕ} (μ : PMF ℕ) (A : Fin k → Set ℕ) (n : ℕ)
    (T : BGW.LocallyFinite.Tree) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ((treeCounts A T j : ℝ) - n * mass μ (A j))

/-- The degree-count CLT for the size-conditioned Bienaymé tree. -/
theorem tendsto_treeCounts_integral (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : ∑' r : ℕ, (r : ℝ≥0∞) ^ 2 * μ r < ∞) {k : ℕ} (A : Fin k → Set ℕ)
    (f : EuclideanSpace ℝ (Fin k) →ᵇ ℝ) :
    Tendsto (fun n => ∫ T, f (normalizedTreeCounts μ A n T) ∂treeLaw μ n)
      (atTop ⊓ 𝓟 {n | BGW.LocallyFinite.bienaymeLaw μ.toMeasure
        (BGW.LocallyFinite.sizeEvent (n + 1)) ≠ 0})
      (𝓝 (∫ x, f x ∂(gaussianLaw μ A : Measure (EuclideanSpace ℝ (Fin k))))) := by
  have hfilter : (atTop ⊓ 𝓟 {n | BGW.LocallyFinite.bienaymeLaw μ.toMeasure
      (BGW.LocallyFinite.sizeEvent (n + 1)) ≠ 0}) = bridgeSizes μ := by
    congr 2
    ext n
    simpa [iidLaw] using (BGW.pi_countBridges_ne_zero_iff μ.toMeasure (n + 1)).symm
  rw [hfilter]
  apply (tendsto_bridgeCounts_integral hc hne hvar A f).congr'
  apply Eventually.of_forall
  intro n
  let scale : (Fin k → ℕ) → EuclideanSpace ℝ (Fin k) := fun m =>
    WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ((m j : ℝ) - n * mass μ (A j))
  have hm : Measurable (fun m => f (scale m)) := measurable_of_countable _
  have hw : (fun ω => normalizedCounts μ A n ω) = scale ∘ wordCounts A := by
    funext ω
    change WithLp.toLp 2 _ = WithLp.toLp 2 _
    congr 1
    funext j
    rw [wordCounts_cast]
  change (∫ ω, f (normalizedCounts μ A n ω) ∂bridgeLaw μ n) =
    ∫ T, f (normalizedTreeCounts μ A n T) ∂treeLaw μ n
  simp_rw [congrFun hw, Function.comp_apply]
  rw [← integral_map (measurable_of_countable (wordCounts A)).aemeasurable
    hm.aestronglyMeasurable, ← map_treeCounts_eq_map_wordCounts A,
    integral_map (measurable_treeCounts A).aemeasurable hm.aestronglyMeasurable]
  rfl

/-- The Euclidean coordinate space as a continuous linear product. -/
def coordEquiv (k : ℕ) : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

/-- The limiting Gaussian as a measure on the ordinary product of real coordinates. -/
def gaussianPi {k : ℕ} (μ : PMF ℕ) (A : Fin k → Set ℕ) : Measure (Fin k → ℝ) :=
  (gaussianLaw μ A : Measure (EuclideanSpace ℝ (Fin k))).map (coordEquiv k)

instance {k : ℕ} (μ : PMF ℕ) (A : Fin k → Set ℕ) : IsGaussian (gaussianPi μ A) := by
  have : IsGaussian (gaussianLaw μ A : Measure (EuclideanSpace ℝ (Fin k))) := by
    change IsGaussian (multivariateGaussian 0 (covarianceMatrix μ A))
    infer_instance
  exact isGaussian_map_equiv (coordEquiv k)

/-- Each coordinate of the limit has mean zero. -/
theorem integral_gaussianPi_eval {k : ℕ} (A : Fin k → Set ℕ) (i : Fin k) :
    ∫ x, x i ∂gaussianPi μ A = 0 := by
  rw [gaussianPi, integral_map (coordEquiv k).continuous.measurable.aemeasurable
    (continuous_apply i).aestronglyMeasurable]
  change (∫ x, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) x
    ∂multivariateGaussian 0 (covarianceMatrix μ A)) = 0
  rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]

/-- Every mixed second moment of the limit is the corrected projection covariance. -/
theorem integral_gaussianPi_eval_mul (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : ∑' r : ℕ, (r : ℝ≥0∞) ^ 2 * μ r < ∞) {k : ℕ} (A : Fin k → Set ℕ)
    (i j : Fin k) :
    ∫ x, x i * x j ∂gaussianPi μ A = projectedCov μ (A i) (A j) := by
  let G : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 (covarianceMatrix μ A)
  have : IsGaussian G := isGaussian_multivariateGaussian
  have hS : (covarianceMatrix μ A).PosSemidef :=
    projectedCov_posSemidef (memLp_offspring hvar) A hc hne
  have h (l : Fin k) : MemLp (fun x : EuclideanSpace ℝ (Fin k) => x l) 2 G := by
    let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj l
    change MemLp (L ∘ id) 2 G
    exact L.comp_memLp' IsGaussian.memLp_two_id
  have hm (l : Fin k) : ∫ x : EuclideanSpace ℝ (Fin k), x l ∂G = 0 := by
    change (∫ x, (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) x ∂G) = 0
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
    simp [G]
  have hcov := covariance_eval_multivariateGaussian (μ := 0) hS i j
  change cov[fun x => x i, fun x => x j; G] = _ at hcov
  rw [covariance_eq_sub (h i) (h j), hm i, hm j, zero_mul, sub_zero] at hcov
  have he : Continuous (fun x : Fin k → ℝ => x i * x j) :=
    (continuous_apply i).mul (continuous_apply j)
  rw [gaussianPi, integral_map (coordEquiv k).continuous.measurable.aemeasurable
    he.aestronglyMeasurable]
  exact hcov

/-- The conditioned tree degree-count limit against tests on the ordinary coordinate space. -/
theorem tendsto_treeCounts_integral_pi (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : ∑' r : ℕ, (r : ℝ≥0∞) ^ 2 * μ r < ∞) {k : ℕ} (A : Fin k → Set ℕ)
    (f : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ T, f ((normalizedTreeCounts μ A n T).ofLp) ∂treeLaw μ n)
      (atTop ⊓ 𝓟 {n | BGW.LocallyFinite.bienaymeLaw μ.toMeasure
        (BGW.LocallyFinite.sizeEvent (n + 1)) ≠ 0})
      (𝓝 (∫ x, f x ∂gaussianPi μ A)) := by
  rw [gaussianPi, integral_map (coordEquiv k).continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  exact tendsto_treeCounts_integral hc hne hvar A
    (f.compContinuous ⟨coordEquiv k, (coordEquiv k).continuous⟩)

end

end SimplyGeneratedNoncrossingPartitions.ConditionedGaussian
