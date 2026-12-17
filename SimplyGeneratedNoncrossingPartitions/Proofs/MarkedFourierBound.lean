/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.MarkedFourier
public import BGW.StableTrees.Scalar.CFBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Estimates on the marked characteristic function

A perturbation estimate, a quadratic gap away from the origin and a power bound for the marked
characteristic function of a critical offspring law.
-/

@[expose] public section

open MeasureTheory Filter Set
open BGW.StableTrees.Scalar
open SimplyGeneratedNoncrossingPartitions.MarkedFourier
open scoped ENNReal

namespace SimplyGeneratedNoncrossingPartitions.MarkedFourierBound

noncomputable section

/-- The complex character is Lipschitz with constant one. -/
theorem norm_phase_sub_le (x y : ℝ) : ‖phase x - phase y‖ ≤ |x - y| := by
  have he : phase x - phase y = (phase (x - y) - 1) * phase y := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  rw [he, norm_mul, norm_phase, mul_one]
  simpa only [phase, mul_comm Complex.I, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

private theorem norm_phase_sub_one_lower {x : ℝ} (hx : |x| ≤ 1) :
    |x| / 2 ≤ ‖phase x - 1‖ := by
  rw [phase, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h := Real.abs_sub_sin_le (x / 2)
  have ht := abs_sub_abs_le_abs_sub (x / 2) (Real.sin (x / 2))
  have hy : |x / 2| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hy₀ : 0 ≤ |x / 2| := abs_nonneg _
  have hy₁ : |x / 2| ^ 3 ≤ |x / 2| := by
    nlinarith [mul_nonneg (sq_nonneg |x / 2|) (sub_nonneg.mpr hy),
      mul_nonneg hy₀ (sub_nonneg.mpr hy)]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h ht hy₁
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg x]

private theorem norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

variable {μ : PMF ℕ}

private theorem integrable_pairSq (f : ℕ → ℝ) :
    Integrable (fun p : ℕ × ℕ => ‖phase (f p.1) - phase (f p.2)‖ ^ 2)
      (μ.toMeasure.prod μ.toMeasure) := by
  refine Integrable.of_bound (C := 4) (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := norm_sub_sq_le (phase (f p.1)) (phase (f p.2))
  norm_num [norm_phase] at h
  exact h

private theorem integral_pairSq (f : ℕ → ℝ) :
    (∫ p : ℕ × ℕ, ‖phase (f p.1) - phase (f p.2)‖ ^ 2 ∂(μ.toMeasure.prod μ.toMeasure)) =
      2 * (1 - ‖∫ k, phase (f k) ∂μ.toMeasure‖ ^ 2) := by
  let W := fun k => phase (f k)
  let g : ℕ × ℕ → ℂ := fun p => W p.1 * (starRingEnd ℂ) (W p.2)
  have hg : Integrable g (μ.toMeasure.prod μ.toMeasure) := by
    apply Integrable.of_bound (C := 1) (measurable_of_countable _).aestronglyMeasurable
    exact Eventually.of_forall fun p => by simp [g, W, norm_phase]
  have he (p : ℕ × ℕ) : ‖W p.1 - W p.2‖ ^ 2 = 2 - 2 * (g p).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq (W p.1),
      Complex.normSq_eq_norm_sq (W p.2)]
    simp [W, g, norm_phase]
    ring
  change (∫ p : ℕ × ℕ, ‖W p.1 - W p.2‖ ^ 2 ∂(μ.toMeasure.prod μ.toMeasure)) = _
  simp_rw [he]
  have hgre : Integrable (fun p => (g p).re) (μ.toMeasure.prod μ.toMeasure) := hg.re
  rw [integral_sub (integrable_const _) (hgre.const_mul _), integral_const_mul,
    show (∫ p, (g p).re ∂(μ.toMeasure.prod μ.toMeasure)) =
      (∫ p, g p ∂(μ.toMeasure.prod μ.toMeasure)).re from integral_re hg,
    integral_const, probReal_univ, one_smul]
  change 2 - 2 * (∫ p, W p.1 * (starRingEnd ℂ) (W p.2) ∂(μ.toMeasure.prod μ.toMeasure)).re = _
  rw [integral_prod_mul W (fun k => (starRingEnd ℂ) (W k)), integral_conj, Complex.mul_conj,
    Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  ring

private theorem phase_pair_perturb (a b x y : ℝ) :
    ‖phase a - phase b‖ ^ 2 ≤
      2 * ‖phase (a + x) - phase (b + y)‖ ^ 2 + 2 * |x - y| ^ 2 := by
  have e₁ : phase a - phase b = (phase (a - b) - 1) * phase b := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  have e₂ : phase (a + x) - phase (b + y) =
      (phase (a - b + (x - y)) - 1) * phase (b + y) := by
    rw [sub_mul, one_mul, ← phase_add]
    congr 2
    ring
  rw [e₁, e₂, norm_mul, norm_phase, mul_one, norm_mul, norm_phase, mul_one]
  have hh : phase (a - b) - 1 =
      (phase (a - b + (x - y)) - 1) - (phase (a - b + (x - y)) - phase (a - b)) := by
    ring
  rw [hh]
  refine (norm_sub_sq_le _ _).trans ?_
  have h := norm_phase_sub_le (a - b + (x - y)) (a - b)
  rw [add_sub_cancel_left] at h
  gcongr

/-- The loss of the quadratic gap under a mark is bounded by the mark's second moment. -/
theorem perturbation (V : ℕ → ℝ) (hV : MemLp V 2 μ.toMeasure) (u h : ℝ) :
    1 - ‖stepCF μ u‖ ^ 2 ≤
      2 * (1 - ‖markedCF μ V u h‖ ^ 2) + 8 * h ^ 2 * ∫ k, V k ^ 2 ∂μ.toMeasure := by
  let f : ℕ → ℝ := fun k => u * ((k : ℝ) - 1)
  let g : ℕ → ℝ := fun k => f k + h * V k
  let P := μ.toMeasure.prod μ.toMeasure
  have hV₂ := hV.integrable_sq
  have hfst : Integrable (fun p : ℕ × ℕ => V p.1 ^ 2) P := hV₂.comp_fst μ.toMeasure
  have hsnd : Integrable (fun p : ℕ × ℕ => V p.2 ^ 2) P := hV₂.comp_snd μ.toMeasure
  have hp (p : ℕ × ℕ) :
      ‖phase (f p.1) - phase (f p.2)‖ ^ 2 ≤
        2 * ‖phase (g p.1) - phase (g p.2)‖ ^ 2 +
          (4 * h ^ 2 * V p.1 ^ 2 + 4 * h ^ 2 * V p.2 ^ 2) := by
    refine (phase_pair_perturb (f p.1) (f p.2) (h * V p.1) (h * V p.2)).trans ?_
    have hs : (h * V p.1 - h * V p.2) ^ 2 ≤
        2 * (h * V p.1) ^ 2 + 2 * (h * V p.2) ^ 2 := by
      nlinarith [sq_nonneg (h * V p.1 + h * V p.2)]
    rw [sq_abs]
    dsimp [g]
    linarith only [hs]
  have hI := integral_mono (integrable_pairSq (μ := μ) f)
    (((integrable_pairSq (μ := μ) g).const_mul 2).add
      ((hfst.const_mul (4 * h ^ 2)).add (hsnd.const_mul (4 * h ^ 2)))) hp
  rw [integral_add' ((integrable_pairSq g).const_mul 2)
      ((hfst.const_mul (4 * h ^ 2)).add (hsnd.const_mul (4 * h ^ 2))),
    integral_add' (hfst.const_mul _) (hsnd.const_mul _)] at hI
  simp only [integral_const_mul, integral_pairSq] at hI
  have hf : (∫ k, phase (f k) ∂μ.toMeasure) = stepCF μ u := by
    rw [← markedCF_zero μ V u, markedCF]
    simp [f]
  have hg : (∫ k, phase (g k) ∂μ.toMeasure) = markedCF μ V u h := rfl
  dsimp [P] at hI
  rw [hf, hg, integral_fun_fst (fun k => V k ^ 2), integral_fun_snd (fun k => V k ^ 2),
    probReal_univ, one_smul] at hI
  have hM : 0 ≤ ∫ k, V k ^ 2 ∂μ.toMeasure := integral_nonneg fun _ => sq_nonneg _
  nlinarith only [hI, mul_nonneg (sq_nonneg h) hM]

private theorem gap_near_zero (hc : BGW.StableTrees.IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ u, |u| ≤ δ → c * u ^ 2 ≤ 1 - ‖stepCF μ u‖ ^ 2 := by
  obtain ⟨j, hj, hjμ⟩ := hc.exists_two_le_ne_zero hne
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  let P := μ.toMeasure.prod μ.toMeasure
  let w := (P {(0, j)}).toReal
  have hw : 0 < w := by
    rw [show w = (μ 0 * μ j).toReal by
      change ((μ.toMeasure.prod μ.toMeasure) {(0, j)}).toReal = _
      rw [← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]]
    exact ENNReal.toReal_pos (mul_ne_zero (hc.apply_zero_ne_zero hne) hjμ)
      (ENNReal.mul_ne_top (μ.apply_ne_top _) (μ.apply_ne_top _))
  refine ⟨w * (j : ℝ) ^ 2 / 8, 1 / j, by positivity, by positivity, fun u hu => ?_⟩
  let f : ℕ → ℝ := fun k => u * ((k : ℝ) - 1)
  let g : ℕ × ℕ → ℝ := fun p => ‖phase (f p.1) - phase (f p.2)‖ ^ 2
  have hI := setIntegral_le_integral (s := ({(0, j)} : Set (ℕ × ℕ)))
    (integrable_pairSq (μ := μ) f) (Eventually.of_forall fun _ => sq_nonneg _)
  rw [integral_singleton, integral_pairSq] at hI
  have he : ‖phase (f 0) - phase (f j)‖ = ‖phase (u * j) - 1‖ := by
    rw [norm_sub_rev]
    have h : phase (f j) - phase (f 0) = (phase (u * j) - 1) * phase (f 0) := by
      rw [sub_mul, one_mul, ← phase_add]
      congr 2
      simp [f]
      ring
    rw [h, norm_mul, norm_phase, mul_one]
  have hl := norm_phase_sub_one_lower (x := u * j) (by
    rw [abs_mul, abs_of_pos hjr]
    exact (le_div_iff₀ hjr).mp hu)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |u * j| / 2) hl 2
  rw [div_pow, sq_abs, mul_pow] at hsq
  have hφ : (∫ k, phase (f k) ∂μ.toMeasure) = stepCF μ u := by
    rw [← markedCF_zero μ (fun _ => 0) u, markedCF]
    simp [f]
  change w * ‖phase (f 0) - phase (f j)‖ ^ 2 ≤ _ at hI
  rw [he, hφ] at hI
  have hb := mul_le_mul_of_nonneg_left hsq hw.le
  nlinarith only [hb, hI]

/-- The unmarked squared modulus has a quadratic gap on a fundamental interval. -/
theorem quadratic_gap (hc : BGW.StableTrees.IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, |u| ≤ Real.pi / latticeSpan μ →
      c * u ^ 2 ≤ 1 - ‖stepCF μ u‖ ^ 2 := by
  obtain ⟨c, δ, hc₀, hδ, hnear⟩ := gap_near_zero hc hne
  obtain ⟨q, hq₀, hq, haway⟩ := exists_norm_stepCF_le_of_le_abs hc hne hδ
  let L : ℝ := Real.pi / latticeSpan μ
  have hd : (0 : ℝ) < latticeSpan μ := by exact_mod_cast latticeSpan_pos hc hne
  have hL : 0 < L := div_pos Real.pi_pos hd
  have hq₂ : 0 < 1 - q ^ 2 := by nlinarith
  let b := (1 - q ^ 2) / L ^ 2
  have hb : 0 < b := div_pos hq₂ (by positivity)
  refine ⟨min c b, lt_min hc₀ hb, fun u hu => ?_⟩
  rcases le_or_gt |u| δ with hn | hf
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hnear u hn)
  · have h₁ := pow_le_pow_left₀ (norm_nonneg _) (haway u hf.le hu) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (show |u| ≤ L from hu) 2
    rw [sq_abs] at h₂
    have h₃ : b * L ^ 2 = 1 - q ^ 2 := by dsimp [b]; field_simp
    calc
      min c b * u ^ 2 ≤ b * u ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ b * L ^ 2 := mul_le_mul_of_nonneg_left h₂ hb.le
      _ ≤ 1 - ‖stepCF μ u‖ ^ 2 := by rw [h₃]; linarith

/-- Gaussian domination of the marked Fourier powers on the rescaled fundamental interval. -/
theorem norm_markedCF_pow_le (hc : BGW.StableTrees.IsCritical μ) (hne : μ 1 ≠ 1)
    (V : ℕ → ℝ) (hV : MemLp V 2 μ.toMeasure) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (v : ℝ), 0 < n →
      |v / √(n : ℝ)| ≤ Real.pi / latticeSpan μ →
      ‖markedCF μ V (v / √(n : ℝ)) (√(n : ℝ))⁻¹‖ ^ (n + 1) ≤
        C * Real.exp (-c * v ^ 2) := by
  obtain ⟨c, hc₀, hgap⟩ := quadratic_gap hc hne
  let M := ∫ k, V k ^ 2 ∂μ.toMeasure
  let C := Real.exp (2 * M)
  refine ⟨c / 4, C, by positivity, Real.exp_pos _, ?_⟩
  intro n v hn hv
  let s := √(n : ℝ)
  let u := v / s
  let z := ‖markedCF μ V u s⁻¹‖
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hs₂ : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hz : z ≤ 1 := norm_markedCF_le μ V _ _
  have hz₀ : 0 ≤ z := norm_nonneg _
  have hbound := (hgap u hv).trans (perturbation V hV u s⁻¹)
  have he : z ≤ Real.exp (-(c / 4) * u ^ 2 + 2 * s⁻¹ ^ 2 * M) := by
    apply le_trans _ (Real.add_one_le_exp _)
    change c * u ^ 2 ≤ 2 * (1 - z ^ 2) + 8 * s⁻¹ ^ 2 * M at hbound
    nlinarith only [hbound, sq_nonneg (z - 1)]
  change z ^ (n + 1) ≤ _
  rw [pow_succ]
  calc
    z ^ n * z ≤ z ^ n := mul_le_of_le_one_right (by positivity) hz
    _ ≤ Real.exp (-(c / 4) * u ^ 2 + 2 * s⁻¹ ^ 2 * M) ^ n :=
      pow_le_pow_left₀ hz₀ he _
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [u]
      rw [div_pow, inv_pow, hs₂]
      have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      ring

end

end SimplyGeneratedNoncrossingPartitions.MarkedFourierBound
