/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Calculus on the density of the longest chord -/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.LongestChordCalculus

/-- The auxiliary function of `u = √(1 - 2x)` that defines the distribution function of the
longest chord. -/
def primitiveAux (u : ℝ) : ℝ :=
  2 * u * (1 - 3 * u ^ 2) / (1 - u ^ 4) + 6 * Real.arctan u

private lemma hasDerivAt_primitiveAux {u : ℝ} (hu : 1 - u ^ 4 ≠ 0) :
    HasDerivAt primitiveAux (8 * (1 - 3 * u ^ 2) / (1 - u ^ 4) ^ 2) u := by
  have h₁ : HasDerivAt (fun u : ℝ => 2 * u * (1 - 3 * u ^ 2))
      (2 * (1 - 3 * u ^ 2) + 2 * u * (-6 * u)) u := by
    convert ((hasDerivAt_const u (2 : ℝ)).mul (hasDerivAt_id u)).mul
      ((hasDerivAt_const u (1 : ℝ)).sub
        (((hasDerivAt_const u (3 : ℝ)).mul ((hasDerivAt_id u).pow 2)))) using 1
    · funext u
      dsimp
    · dsimp
      ring
  have h₂ : HasDerivAt (fun u : ℝ => 1 - u ^ 4) (-4 * u ^ 3) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 4) using 1
    · funext u
      dsimp
    · dsimp
      ring
  unfold primitiveAux
  convert (h₁.div h₂ hu).add ((Real.hasDerivAt_arctan u).const_mul 6) using 1
  field_simp
  ring

/-- The explicit distribution function of the longest-chord density. -/
def longestChordPrimitive (x : ℝ) : ℝ :=
  1 - primitiveAux (√(1 - 2 * x)) / Real.pi

/-- The explicit primitive has the longest-chord density as derivative in the interior. -/
lemma hasDerivAt_longestChordPrimitive {x : ℝ}
    (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2 : ℝ)) :
    HasDerivAt longestChordPrimitive (longestChordDensity x) x := by
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hu : 0 < 1 - 2 * x := by linarith [hx.2]
  have husq : √(1 - 2 * x) ^ 2 = 1 - 2 * x := Real.sq_sqrt hu.le
  have hu0 : √(1 - 2 * x) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hult : √(1 - 2 * x) ^ 2 < 1 := by nlinarith [hx.1]
  have hden : 1 - √(1 - 2 * x) ^ 4 ≠ 0 := by
    nlinarith [sq_nonneg (√(1 - 2 * x) ^ 2), sq_nonneg (1 - √(1 - 2 * x) ^ 2)]
  have hufour : √(1 - 2 * x) ^ 4 = (1 - 2 * x) ^ 2 := by
    calc
      √(1 - 2 * x) ^ 4 = (√(1 - 2 * x) ^ 2) ^ 2 := by ring
      _ = (1 - 2 * x) ^ 2 := by rw [husq]
  have hden' : 1 - (1 - 2 * x) ^ 2 ≠ 0 := by rwa [← hufour]
  have hprod : x ^ 2 * (1 - x) ^ 2 * √(1 - 2 * x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1)) hu0
  have hsq : 1 - x * 2 + x ^ 2 ≠ 0 := by
    rw [show 1 - x * 2 + x ^ 2 = (1 - x) ^ 2 by ring]
    exact pow_ne_zero 2 hx1
  have hsq16 : 16 - x * 32 + x ^ 2 * 16 ≠ 0 := by
    rw [show 16 - x * 32 + x ^ 2 * 16 = 16 * (1 - x) ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx1)
  have hi : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub
      ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)) using 1
    · funext x
      dsimp
    · dsimp
      ring
  have hs : HasDerivAt (fun x : ℝ => √(1 - 2 * x))
      (-2 / (2 * √(1 - 2 * x))) x := hi.sqrt hu.ne'
  unfold longestChordDensity longestChordPrimitive
  convert (((hasDerivAt_primitiveAux hden).comp x hs).div_const Real.pi).const_sub 1 using 1
  · rfl
  · rw [husq, hufour]
    ring_nf at hden' hu0 hprod ⊢
    field_simp [Real.pi_ne_zero, hprod, pow_ne_zero 2 hden', hu0,
      mul_ne_zero hu0 (pow_ne_zero 2 hden'), hsq, hsq16]
    ring

/-- The explicit primitive is continuous on the closed supporting interval. -/
lemma continuousOn_longestChordPrimitive :
    ContinuousOn longestChordPrimitive (Icc (1 / 3 : ℝ) (1 / 2 : ℝ)) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hu : 0 ≤ 1 - 2 * x := by linarith [hx.2]
  have husq : √(1 - 2 * x) ^ 2 = 1 - 2 * x := Real.sq_sqrt hu
  have hult : √(1 - 2 * x) ^ 2 < 1 := by nlinarith [hx.1]
  have hden : 1 - √(1 - 2 * x) ^ 4 ≠ 0 := by
    nlinarith [sq_nonneg (√(1 - 2 * x) ^ 2), sq_nonneg (1 - √(1 - 2 * x) ^ 2)]
  unfold longestChordPrimitive primitiveAux
  fun_prop

/-- The primitive vanishes at the left endpoint. -/
lemma longestChordPrimitive_left : longestChordPrimitive (1 / 3 : ℝ) = 0 := by
  have hsqrt3 : √((3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu2 : ((√(3 : ℝ))⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, hsqrt3]; norm_num
  have hsqrt : √(1 - 2 * (1 / 3 : ℝ)) = (√(3 : ℝ))⁻¹ := by
    rw [show 1 - 2 * (1 / 3 : ℝ) = ((√(3 : ℝ))⁻¹) ^ 2 by rw [hu2]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [longestChordPrimitive, hsqrt, primitiveAux]
  have hz : 1 - 3 * ((√(3 : ℝ))⁻¹) ^ 2 = 0 := by rw [hu2]; norm_num
  rw [hz]
  simp only [mul_zero, zero_div, zero_add, Real.arctan_inv_sqrt_three]
  field_simp [Real.pi_ne_zero]
  ring

/-- The primitive equals one at the right endpoint. -/
lemma longestChordPrimitive_right : longestChordPrimitive (1 / 2 : ℝ) = 1 := by
  norm_num [longestChordPrimitive, primitiveAux]

/-- The longest-chord density is measurable. -/
lemma measurable_longestChordDensity : Measurable longestChordDensity := by
  unfold longestChordDensity
  fun_prop

/-- The longest-chord density is nonnegative on its supporting interval. -/
lemma longestChordDensity_nonneg {x : ℝ} (hx : x ∈ Icc (1 / 3 : ℝ) (1 / 2 : ℝ)) :
    0 ≤ longestChordDensity x := by
  unfold longestChordDensity
  have h₁ : (0 : ℝ) ≤ 3 * x - 1 := by linarith [hx.1]
  have h₂ : (0 : ℝ) ≤ x ^ 2 * (1 - x) ^ 2 * √(1 - 2 * x) := by positivity
  exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (div_nonneg h₁ h₂)

/-- The longest-chord density is interval integrable over its support. -/
lemma intervalIntegrable_longestChordDensity :
    IntervalIntegrable longestChordDensity volume (1 / 3 : ℝ) (1 / 2 : ℝ) := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := longestChordPrimitive)
  · rw [uIcc_of_le (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num)]
    exact continuousOn_longestChordPrimitive
  · intro x hx
    rw [min_eq_left (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num),
      max_eq_right (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num)] at hx
    exact hasDerivAt_longestChordPrimitive hx
  · intro x hx
    rw [min_eq_left (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num),
      max_eq_right (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num)] at hx
    exact longestChordDensity_nonneg (mem_Icc_of_Ioo hx)

/-- The longest-chord density has total mass one. -/
lemma integral_longestChordDensity :
    ∫ x in (1 / 3 : ℝ)..(1 / 2 : ℝ), longestChordDensity x = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num) continuousOn_longestChordPrimitive
    (fun x hx => hasDerivAt_longestChordPrimitive hx)
    intervalIntegrable_longestChordDensity]
  rw [longestChordPrimitive_left, longestChordPrimitive_right]
  norm_num

private def innerPrimitive (s y : ℝ) : ℝ :=
  2 * (2 * y - s) / (s ^ 2 * √(y * (s - y)))

private lemma rpow_neg_three_halves {z : ℝ} (hz : 0 ≤ z) :
    z ^ (-3 / 2 : ℝ) = (√z ^ 3)⁻¹ := by
  rw [show (-3 / 2 : ℝ) = -3 / 2 by norm_num, Real.rpow_div_two_eq_sqrt _ hz]
  rw [Real.rpow_neg_ofNat]
  simp

private lemma hasDerivAt_innerPrimitive {s y : ℝ} (hs : s ≠ 0)
    (hy : 0 < y) (hsy : 0 < s - y) :
    HasDerivAt (innerPrimitive s) ((y * (s - y)) ^ (-3 / 2 : ℝ)) y := by
  have hz : 0 < y * (s - y) := mul_pos hy hsy
  have hsqrt : √(y * (s - y)) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  have hp : HasDerivAt (fun y : ℝ => y * (s - y)) (s - 2 * y) y := by
    convert (hasDerivAt_id y).mul ((hasDerivAt_const y s).sub (hasDerivAt_id y)) using 1
    · funext y
      dsimp
    · dsimp
      ring
  have hnum : HasDerivAt (fun y : ℝ => 2 * (2 * y - s)) 4 y := by
    convert (hasDerivAt_const y (2 : ℝ)).mul
      (((hasDerivAt_const y (2 : ℝ)).mul (hasDerivAt_id y)).sub
        (hasDerivAt_const y s)) using 1
    · funext y
      dsimp
    · dsimp
      ring
  have hden : HasDerivAt (fun y : ℝ => s ^ 2 * √(y * (s - y)))
      (s ^ 2 * ((s - 2 * y) / (2 * √(y * (s - y))))) y :=
    (hp.sqrt hz.ne').const_mul (s ^ 2)
  unfold innerPrimitive
  convert hnum.div hden (mul_ne_zero (pow_ne_zero 2 hs) hsqrt) using 1
  rw [rpow_neg_three_halves hz.le]
  field_simp [hs, hsqrt, pow_ne_zero 2 hs, mul_ne_zero (pow_ne_zero 2 hs) hsqrt,
    pow_ne_zero 3 hsqrt]
  have hsquare : √(y * (s - y)) ^ 2 = y * (s - y) := Real.sq_sqrt hz.le
  ring_nf at hsquare ⊢
  nlinarith [hsquare]

private lemma continuousOn_innerPrimitive {x : ℝ}
    (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2 : ℝ)) :
    ContinuousOn (innerPrimitive (1 - x)) (Icc (1 - 2 * x) x) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  have hypos : 0 < y := by linarith [hy.1, hx.2]
  have hsy : 0 < 1 - x - y :=
    sub_pos.mpr (lt_of_le_of_lt hy.2 (by linarith [hx.2]))
  have hsqrt : √(y * (1 - x - y)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos hypos hsy)).ne'
  have hs : 1 - x ≠ 0 := by linarith [hx.2]
  have hden : (1 - x) ^ 2 * √(y * (1 - x - y)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hs) hsqrt
  unfold innerPrimitive
  fun_prop

private lemma innerPrimitive_right (x : ℝ) :
    innerPrimitive (1 - x) x =
      2 * (3 * x - 1) / ((1 - x) ^ 2 * √(x * (1 - 2 * x))) := by
  unfold innerPrimitive
  rw [show x * (1 - x - x) = x * (1 - 2 * x) by ring]
  ring

private lemma innerPrimitive_left (x : ℝ) :
    innerPrimitive (1 - x) (1 - 2 * x) =
      -2 * (3 * x - 1) / ((1 - x) ^ 2 * √(x * (1 - 2 * x))) := by
  unfold innerPrimitive
  rw [show (1 - 2 * x) * (1 - x - (1 - 2 * x)) = x * (1 - 2 * x) by ring]
  ring

/-- The inner singular kernel is interval integrable for every interior parameter. -/
lemma intervalIntegrable_innerKernel {x : ℝ}
    (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2 : ℝ)) :
    IntervalIntegrable (fun y : ℝ => (y * (1 - x - y)) ^ (-3 / 2 : ℝ))
      volume (1 - 2 * x) x := by
  have hab : 1 - 2 * x ≤ x := by linarith [hx.1]
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := innerPrimitive (1 - x))
  · rw [uIcc_of_le hab]
    exact continuousOn_innerPrimitive hx
  · intro y hy
    rw [min_eq_left hab, max_eq_right hab] at hy
    exact hasDerivAt_innerPrimitive (by linarith [hx.2])
      (by linarith [hy.1, hx.2]) (sub_pos.mpr (hy.2.trans_le (by linarith [hx.2])))
  · intro y hy
    rw [min_eq_left hab, max_eq_right hab] at hy
    have hypos : 0 < y := by linarith [hy.1, hx.2]
    have hsy : 0 < 1 - x - y := sub_pos.mpr (hy.2.trans_le (by linarith [hx.2]))
    exact Real.rpow_nonneg (mul_nonneg hypos.le hsy.le) _

/-- The inner integral is given by the explicit algebraic formula. -/
lemma integral_innerKernel {x : ℝ} (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2 : ℝ)) :
    ∫ y in (1 - 2 * x)..x, (y * (1 - x - y)) ^ (-3 / 2 : ℝ) =
      4 * (3 * x - 1) / ((1 - x) ^ 2 * √(x * (1 - 2 * x))) := by
  have hab : 1 - 2 * x ≤ x := by linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_innerPrimitive hx)
    (fun y hy => hasDerivAt_innerPrimitive (by linarith [hx.2])
      (by linarith [hy.1, hx.2]) (sub_pos.mpr (hy.2.trans_le (by linarith [hx.2]))))
    (intervalIntegrable_innerKernel hx)]
  rw [innerPrimitive_right x, innerPrimitive_left x]
  ring

/-- The density is the stated constant times the inner integral. -/
lemma longestChordDensity_eq_innerIntegral {x : ℝ}
    (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2 : ℝ)) :
    longestChordDensity x = (1 / (4 * Real.pi)) * x ^ (-3 / 2 : ℝ) *
      ∫ y in (1 - 2 * x)..x, (y * (1 - x - y)) ^ (-3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hu : 0 < 1 - 2 * x := by linarith [hx.2]
  have hsqrtx : 0 < √x := Real.sqrt_pos.2 hx0
  have hsquare : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have hcube : √x ^ 3 = x * √x := by
    calc
      √x ^ 3 = √x ^ 2 * √x := by ring
      _ = x * √x := by rw [hsquare]
  rw [integral_innerKernel hx, rpow_neg_three_halves hx0.le,
    Real.sqrt_mul hx0.le, hcube]
  unfold longestChordDensity
  field_simp [Real.pi_ne_zero, hx0.ne', hx1, hsqrtx.ne',
    (Real.sqrt_pos.2 hu).ne']
  rw [hsquare]
  ring

private lemma integral_le_liminf_integral_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {v : α → ℝ} {B : ℝ}
    (hu_meas : ∀ n, Measurable (u n)) (hu_nonneg : ∀ n x, 0 ≤ u n x)
    (hu_int : ∀ n, Integrable (u n) μ) (hv_int : Integrable v μ)
    (hv_nonneg : 0 ≤ᵐ[μ] v)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hu_bdd : ∀ n, ∫ x, u n x ∂μ ≤ B) :
    ∫ x, v x ∂μ ≤ atTop.liminf (fun n => ∫ x, u n x ∂μ) := by
  have hL : ∀ n, (∫⁻ x, ENNReal.ofReal (u n x) ∂μ) ≤ ENNReal.ofReal B := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hu_int n)
      (Eventually.of_forall (hu_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hu_bdd n)
  have hinf_le : atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) ≤
      ENNReal.ofReal B := by
    apply liminf_le_of_le ⟨0, by simp⟩
    intro y hy
    obtain ⟨n, hn, hnB⟩ := (hy.and (Eventually.of_forall hL)).exists
    exact hn.trans hnB
  have htop : atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hinf_le
  have hfatou : (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ≤
      atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) := by
    calc
      (∫⁻ x, ENNReal.ofReal (v x) ∂μ) = ∫⁻ x,
          atTop.liminf (fun n => ENNReal.ofReal (u n x)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with x hx
        exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) :=
        by
          simpa only [Function.comp_apply] using
            (lintegral_liminf_le (μ := μ) (u := atTop)
              (fun n => ENNReal.measurable_ofReal.comp (hu_meas n)))
  have hreal := ENNReal.toReal_mono htop hfatou
  have htoReal : ∀ n, (∫⁻ x, ENNReal.ofReal (u n x) ∂μ).toReal = ∫ x, u n x ∂μ := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hu_int n)
      (Eventually.of_forall (hu_nonneg n))]
    exact ENNReal.toReal_ofReal (integral_nonneg (hu_nonneg n))
  calc
    (∫ x, v x ∂μ) = (∫⁻ x, ENNReal.ofReal (v x) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae hv_nonneg hv_int.1
    _ ≤ (atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ)).toReal := hreal
    _ = atTop.liminf (fun n => (∫⁻ x, ENNReal.ofReal (u n x) ∂μ).toReal) :=
      (ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top (Eventually.of_forall hL)).symm
    _ = atTop.liminf (fun n => ∫ x, u n x ∂μ) :=
      liminf_congr (Eventually.of_forall htoReal)

private lemma liminf_add_of_tendsto {u v : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 c))
    (hu_lower : IsBoundedUnder (· ≥ ·) atTop u)
    (hu_upper : IsBoundedUnder (· ≤ ·) atTop u)
    (hv_lower : IsBoundedUnder (· ≥ ·) atTop v)
    (hv_upper : IsBoundedUnder (· ≤ ·) atTop v) :
    atTop.liminf (fun n => u n + v n) = c + atTop.liminf v := by
  apply le_antisymm
  · calc
      atTop.liminf (fun n => u n + v n) ≤ atTop.limsup u + atTop.liminf v :=
        liminf_add_le hu_lower hu_upper hv_lower hv_upper.isCoboundedUnder_ge
      _ = c + atTop.liminf v := by rw [hu.limsup_eq]
  · calc
      c + atTop.liminf v = atTop.liminf u + atTop.liminf v := by rw [hu.liminf_eq]
      _ ≤ atTop.liminf (fun n => u n + v n) :=
        le_liminf_add hu_lower hu_upper hv_lower hv_upper.isCoboundedUnder_ge

/-- Fatou's lemma upgrades density convergence to convergence against bounded measurable tests. -/
lemma tendsto_integral_mul_of_integral_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {gN : ℕ → α → ℝ} {g : α → ℝ}
    (hgN_nonneg : ∀ n x, 0 ≤ gN n x) (hgN_meas : ∀ n, Measurable (gN n))
    (hgN_int : ∀ n, Integrable (gN n) μ) (hgN_mass : ∀ n, ∫ x, gN n x ∂μ ≤ 1)
    (hgN_lim : ∀ᵐ x ∂μ, Tendsto (fun n => gN n x) atTop (𝓝 (g x)))
    (hg_mass : ∫ x, g x ∂μ = 1)
    {fN : ℕ → α → ℝ} {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfN_meas : ∀ n, Measurable (fN n)) (hfN_bound : ∀ n x, ‖fN n x‖ ≤ M)
    (hfN_lim : ∀ᵐ x ∂μ, Tendsto (fun n => fN n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, fN n x * gN n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  let m : ℕ → ℝ := fun n => ∫ x, gN n x ∂μ
  let A : ℕ → ℝ := fun n => ∫ x, fN n x * gN n x ∂μ
  let B : ℝ := ∫ x, f x * g x ∂μ
  change Tendsto A atTop (𝓝 B)
  have hg_int : Integrable g μ := integrable_of_integral_eq_one hg_mass
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hgN_lim] with x hx
    exact ge_of_tendsto hx (Eventually.of_forall fun n => hgN_nonneg n x)
  have hfM : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
    filter_upwards [hfN_lim] with x hx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun n => hfN_bound n x)
  have hf_meas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hfN_meas n).aestronglyMeasurable) hfN_lim
  have lower_norm (a : ℝ) : -‖a‖ ≤ a := by
    rw [Real.norm_eq_abs]
    exact neg_abs_le a
  have upper_norm (a : ℝ) : a ≤ ‖a‖ := by
    rw [Real.norm_eq_abs]
    exact le_abs_self a
  have hm0 (n : ℕ) : 0 ≤ m n := integral_nonneg (hgN_nonneg n)
  have hm_lower : IsBoundedUnder (· ≥ ·) atTop m :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hm0)
  have hm_upper : IsBoundedUnder (· ≤ ·) atTop m :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hgN_mass)
  have hm_inf : 1 ≤ atTop.liminf m := by
    rw [← hg_mass]
    exact integral_le_liminf_integral_of_nonneg hgN_meas hgN_nonneg hgN_int hg_int hg0
      hgN_lim hgN_mass
  have hm_sup : atTop.limsup m ≤ 1 :=
    limsup_le_of_le hm_lower.isCoboundedUnder_le (Eventually.of_forall hgN_mass)
  have hm : Tendsto m atTop (𝓝 1) :=
    tendsto_of_le_liminf_of_limsup_le hm_inf hm_sup hm_upper hm_lower
  have hA_int (n : ℕ) : Integrable (fun x => fN n x * gN n x) μ :=
    (hgN_int n).bdd_mul (hfN_meas n).aestronglyMeasurable
      (Eventually.of_forall (hfN_bound n))
  have hB_int : Integrable (fun x => f x * g x) μ :=
    hg_int.bdd_mul hf_meas hfM
  have hAupper (n : ℕ) : A n ≤ M := by
    calc
      A n ≤ ∫ x, M * gN n x ∂μ := by
        apply integral_mono (hA_int n) ((hgN_int n).const_mul M)
        intro x
        apply mul_le_mul_of_nonneg_right _ (hgN_nonneg n x)
        have h₁ := upper_norm (fN n x)
        have h₂ := hfN_bound n x
        linarith
      _ = M * m n := integral_const_mul M (gN n)
      _ ≤ M := by nlinarith [hgN_mass n]
  have hAlower (n : ℕ) : -M ≤ A n := by
    calc
      -M ≤ (-M) * m n := by nlinarith [hgN_mass n, hm0 n]
      _ = ∫ x, (-M) * gN n x ∂μ := (integral_const_mul (-M) (gN n)).symm
      _ ≤ A n := by
        apply integral_mono ((hgN_int n).const_mul (-M)) (hA_int n)
        intro x
        apply mul_le_mul_of_nonneg_right _ (hgN_nonneg n x)
        have h₁ := lower_norm (fN n x)
        have h₂ := hfN_bound n x
        linarith
  have hA_lower : IsBoundedUnder (· ≥ ·) atTop A :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hAlower)
  have hA_upper : IsBoundedUnder (· ≤ ·) atTop A :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hAupper)
  have hadd_bound (n : ℕ) (x : α) : ‖M + fN n x‖ ≤ 2 * M := by
    calc
      ‖M + fN n x‖ ≤ ‖M‖ + ‖fN n x‖ := norm_add_le _ _
      _ ≤ 2 * M := by rw [Real.norm_of_nonneg hM]; linarith [hfN_bound n x]
  have hsub_bound (n : ℕ) (x : α) : ‖M - fN n x‖ ≤ 2 * M := by
    calc
      ‖M - fN n x‖ ≤ ‖M‖ + ‖fN n x‖ := norm_sub_le _ _
      _ ≤ 2 * M := by rw [Real.norm_of_nonneg hM]; linarith [hfN_bound n x]
  have hadd_nonneg (n : ℕ) (x : α) : 0 ≤ (M + fN n x) * gN n x := by
    apply mul_nonneg _ (hgN_nonneg n x)
    have h₁ := lower_norm (fN n x)
    have h₂ := hfN_bound n x
    linarith
  have hsub_nonneg (n : ℕ) (x : α) : 0 ≤ (M - fN n x) * gN n x := by
    apply mul_nonneg _ (hgN_nonneg n x)
    have h₁ := upper_norm (fN n x)
    have h₂ := hfN_bound n x
    linarith
  have hP_int (n : ℕ) : Integrable (fun x => (M + fN n x) * gN n x) μ :=
    (hgN_int n).bdd_mul
      (aestronglyMeasurable_const.add (hfN_meas n).aestronglyMeasurable)
      (Eventually.of_forall (hadd_bound n))
  have hQ_int (n : ℕ) : Integrable (fun x => (M - fN n x) * gN n x) μ :=
    (hgN_int n).bdd_mul
      (aestronglyMeasurable_const.sub (hfN_meas n).aestronglyMeasurable)
      (Eventually.of_forall (hsub_bound n))
  have hP_bdd (n : ℕ) : (∫ x, (M + fN n x) * gN n x ∂μ) ≤ 2 * M := by
    calc
      (∫ x, (M + fN n x) * gN n x ∂μ) ≤ ∫ x, (2 * M) * gN n x ∂μ := by
        apply integral_mono (hP_int n) ((hgN_int n).const_mul (2 * M))
        intro x
        apply mul_le_mul_of_nonneg_right _ (hgN_nonneg n x)
        have h₁ := upper_norm (M + fN n x)
        have h₂ := hadd_bound n x
        linarith
      _ = (2 * M) * m n := integral_const_mul (2 * M) (gN n)
      _ ≤ 2 * M := by nlinarith [hgN_mass n]
  have hQ_bdd (n : ℕ) : (∫ x, (M - fN n x) * gN n x ∂μ) ≤ 2 * M := by
    calc
      (∫ x, (M - fN n x) * gN n x ∂μ) ≤ ∫ x, (2 * M) * gN n x ∂μ := by
        apply integral_mono (hQ_int n) ((hgN_int n).const_mul (2 * M))
        intro x
        apply mul_le_mul_of_nonneg_right _ (hgN_nonneg n x)
        have h₁ := upper_norm (M - fN n x)
        have h₂ := hsub_bound n x
        linarith
      _ = (2 * M) * m n := integral_const_mul (2 * M) (gN n)
      _ ≤ 2 * M := by nlinarith [hgN_mass n]
  have hP_lim : ∀ᵐ x ∂μ,
      Tendsto (fun n => (M + fN n x) * gN n x) atTop (𝓝 ((M + f x) * g x)) := by
    filter_upwards [hfN_lim, hgN_lim] with x hx hxg
    exact (tendsto_const_nhds.add hx).mul hxg
  have hQ_lim : ∀ᵐ x ∂μ,
      Tendsto (fun n => (M - fN n x) * gN n x) atTop (𝓝 ((M - f x) * g x)) := by
    filter_upwards [hfN_lim, hgN_lim] with x hx hxg
    exact (tendsto_const_nhds.sub hx).mul hxg
  have hP_target_int : Integrable (fun x => (M + f x) * g x) μ :=
    hg_int.bdd_mul (aestronglyMeasurable_const.add hf_meas) (by
      filter_upwards [hfM] with x hx
      calc
        ‖M + f x‖ ≤ ‖M‖ + ‖f x‖ := norm_add_le _ _
        _ ≤ 2 * M := by rw [Real.norm_of_nonneg hM]; linarith)
  have hQ_target_int : Integrable (fun x => (M - f x) * g x) μ :=
    hg_int.bdd_mul (aestronglyMeasurable_const.sub hf_meas) (by
      filter_upwards [hfM] with x hx
      calc
        ‖M - f x‖ ≤ ‖M‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ 2 * M := by rw [Real.norm_of_nonneg hM]; linarith)
  have hP_target0 : 0 ≤ᵐ[μ] (fun x => (M + f x) * g x) := by
    filter_upwards [hg0, hfM] with x hx hxf
    apply mul_nonneg _ hx
    have h₁ := lower_norm (f x)
    linarith
  have hQ_target0 : 0 ≤ᵐ[μ] (fun x => (M - f x) * g x) := by
    filter_upwards [hg0, hfM] with x hx hxf
    apply mul_nonneg _ hx
    have h₁ := upper_norm (f x)
    linarith
  have hP_fatou := integral_le_liminf_integral_of_nonneg
    (u := fun n x => (M + fN n x) * gN n x) (v := fun x => (M + f x) * g x)
    (B := 2 * M) (fun n => (measurable_const.add (hfN_meas n)).mul (hgN_meas n))
    hadd_nonneg hP_int hP_target_int hP_target0 hP_lim hP_bdd
  have hQ_fatou := integral_le_liminf_integral_of_nonneg
    (u := fun n x => (M - fN n x) * gN n x) (v := fun x => (M - f x) * g x)
    (B := 2 * M) (fun n => (measurable_const.sub (hfN_meas n)).mul (hgN_meas n))
    hsub_nonneg hQ_int hQ_target_int hQ_target0 hQ_lim hQ_bdd
  have hMm : Tendsto (fun n => M * m n) atTop (𝓝 M) := by
    simpa using hm.const_mul M
  have hMm0 (n : ℕ) : 0 ≤ M * m n := mul_nonneg hM (hm0 n)
  have hMm_le (n : ℕ) : M * m n ≤ M := by nlinarith [hgN_mass n]
  have hMm_lower : IsBoundedUnder (· ≥ ·) atTop (fun n => M * m n) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hMm0)
  have hMm_upper : IsBoundedUnder (· ≤ ·) atTop (fun n => M * m n) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hMm_le)
  have hP_integral (n : ℕ) :
      (∫ x, (M + fN n x) * gN n x ∂μ) = M * m n + A n := by
    simp_rw [add_mul]
    rw [integral_add ((hgN_int n).const_mul M) (hA_int n), integral_const_mul]
  have hQ_integral (n : ℕ) :
      (∫ x, (M - fN n x) * gN n x ∂μ) = M * m n + (-A n) := by
    simp_rw [sub_mul]
    rw [integral_sub ((hgN_int n).const_mul M) (hA_int n), integral_const_mul]
    ring
  have hP_liminf :
      atTop.liminf (fun n => ∫ x, (M + fN n x) * gN n x ∂μ) = M + atTop.liminf A :=
    (liminf_congr (Eventually.of_forall hP_integral)).trans
      (liminf_add_of_tendsto hMm hMm_lower hMm_upper hA_lower hA_upper)
  have hnegAlower (n : ℕ) : -M ≤ -A n := neg_le_neg (hAupper n)
  have hnegAupper (n : ℕ) : -A n ≤ M := by simpa using neg_le_neg (hAlower n)
  have hnegA_lower : IsBoundedUnder (· ≥ ·) atTop (fun n => -A n) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hnegAlower)
  have hnegA_upper : IsBoundedUnder (· ≤ ·) atTop (fun n => -A n) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hnegAupper)
  have hnegA_liminf : atTop.liminf (fun n => -A n) = -atTop.limsup A := by
    simpa using liminf_const_sub atTop A 0 hA_upper hA_lower.isCoboundedUnder_le
  have hQ_liminf :
      atTop.liminf (fun n => ∫ x, (M - fN n x) * gN n x ∂μ) = M - atTop.limsup A := by
    rw [(liminf_congr (Eventually.of_forall hQ_integral)).trans
      (liminf_add_of_tendsto hMm hMm_lower hMm_upper hnegA_lower hnegA_upper),
      hnegA_liminf]
    ring
  have hP_target : (∫ x, (M + f x) * g x ∂μ) = M + B := by
    simp_rw [add_mul]
    rw [integral_add (hg_int.const_mul M) hB_int, integral_const_mul, hg_mass]
    ring
  have hQ_target : (∫ x, (M - f x) * g x ∂μ) = M - B := by
    simp_rw [sub_mul]
    rw [integral_sub (hg_int.const_mul M) hB_int, integral_const_mul, hg_mass]
    ring
  rw [hP_target, hP_liminf] at hP_fatou
  rw [hQ_target, hQ_liminf] at hQ_fatou
  apply tendsto_of_le_liminf_of_limsup_le _ _ hA_upper hA_lower
  · linarith
  · linarith

end SimplyGeneratedNoncrossingPartitions.LongestChordCalculus
