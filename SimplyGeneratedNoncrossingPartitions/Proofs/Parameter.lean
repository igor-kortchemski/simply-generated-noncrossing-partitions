/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.RadiusLiminf
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The parameter attached to a weight sequence

For `w(0) > 0` and `w(k) > 0` for some `k ≥ 2`, the equation defining the parameter `ξ` has a unique
solution, `0 < Φ(ξ) < ∞`, and the attached law `π` is a probability law of mean `min(ν, 1)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Parameter

private def formalSeries (w : ℕ → ℝ≥0) :=
  FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ))

private theorem radius_formalSeries (w : ℕ → ℝ≥0) :
    (formalSeries w).radius = radius w := by
  apply inv_injective
  rw [FormalMultilinearSeries.radius_inv_eq_limsup]
  have hc (n : ℕ) : ‖formalSeries w n‖₊ = w n := by
    apply NNReal.eq
    simp [formalSeries]
  simp only [radius, inv_inv, hc]
  congr 1
  funext n
  exact ENNReal.coe_rpow_of_nonneg _ (by positivity)

private theorem summable_weight_of_lt_radius (w : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < radius w) :
    Summable (fun k => (w k : ℝ) * (t : ℝ) ^ k) := by
  have h := (formalSeries w).summable_norm_mul_pow
    (show (t : ℝ≥0∞) < (formalSeries w).radius by rwa [radius_formalSeries])
  simpa [formalSeries, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg] using h

private theorem weightedSum_ne_top_iff (a : ℕ → ℝ≥0) (t : ℝ≥0) :
    (∑' k : ℕ, (a k : ℝ≥0∞) * (t : ℝ≥0∞) ^ k) ≠ ∞ ↔
      Summable (fun k => (a k : ℝ) * (t : ℝ) ^ k) := by
  simp_rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe

/-- `Φ` is finite at every nonnegative point strictly inside its radius of convergence. -/
theorem phi_lt_top_of_lt_radius (w : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < radius w) : phi w t < ∞ := by
  rw [lt_top_iff_ne_top, phi, weightedSum_ne_top_iff]
  exact summable_weight_of_lt_radius w t ht

/-- The unnormalized first moment `∑ k w(k) t^k`. -/
def firstMoment (w : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, (k : ℝ≥0∞) * (w k : ℝ≥0∞) * (t : ℝ≥0∞) ^ k

/-- The remainder series `∑ (k - 1) w(k) t^k`, with natural subtraction. -/
def remainder (w : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, (((k - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (w k : ℝ≥0∞) * (t : ℝ≥0∞) ^ k

/-- The first moment is finite exactly when its series is summable. -/
theorem firstMoment_ne_top_iff (w : ℕ → ℝ≥0) (t : ℝ≥0) :
    firstMoment w t ≠ ∞ ↔ Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (t : ℝ) ^ k) := by
  simpa [firstMoment, mul_assoc] using
    (weightedSum_ne_top_iff (fun k : ℕ => (k : ℝ≥0) * w k) t)

/-- The remainder is finite exactly when its series is summable. -/
theorem remainder_ne_top_iff (w : ℕ → ℝ≥0) (t : ℝ≥0) :
    remainder w t ≠ ∞ ↔
      Summable (fun k : ℕ => (((k - 1 : ℕ) : ℝ≥0) : ℝ) * (w k : ℝ) * (t : ℝ) ^ k) := by
  simpa only [remainder, Nat.cast_mul, ENNReal.coe_mul, NNReal.coe_mul, mul_assoc] using
    (weightedSum_ne_top_iff (fun k : ℕ => (k - 1 : ℕ) * w k) t)

private theorem summable_firstMoment_of_lt_radius (w : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < radius w) :
    Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (t : ℝ) ^ k) := by
  obtain ⟨q, htq, hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htq' : t < q := by exact_mod_cast htq
  have hq0 : 0 < q := lt_of_le_of_lt (by exact bot_le) htq'
  have hq : 0 < (q : ℝ) := by exact_mod_cast hq0
  let r : ℝ := (t : ℝ) / (q : ℝ)
  have hr0 : 0 ≤ r := div_nonneg (NNReal.coe_nonneg _) hq.le
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0, div_lt_one hq]
    exact_mod_cast htq
  let b : ℕ → ℝ := fun k => (k : ℝ) ^ 1 * r ^ k
  have hb : Summable b := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  let C : ℝ := ∑' k, b k
  refine Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => ?_) ((summable_weight_of_lt_radius w q hqr).mul_left C)
  calc
    (k : ℝ) * (w k : ℝ) * (t : ℝ) ^ k = b k * ((w k : ℝ) * (q : ℝ) ^ k) := by
      simp only [b, pow_one, r, div_pow]
      field_simp
    _ ≤ C * ((w k : ℝ) * (q : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right
        (hb.le_tsum k fun j _ => mul_nonneg (by positivity) (pow_nonneg hr0 _))
        (by positivity)

private theorem summable_remainder_of_lt_radius (w : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < radius w) :
    Summable (fun k : ℕ => (((k - 1 : ℕ) : ℝ≥0) : ℝ) * (w k : ℝ) * (t : ℝ) ^ k) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_firstMoment_of_lt_radius w t ht)
  gcongr
  exact_mod_cast Nat.sub_le k 1

/-- The first-moment series is finite strictly inside the radius of convergence. -/
theorem firstMoment_lt_top_of_lt_radius (w : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < radius w) : firstMoment w t < ∞ := by
  rw [lt_top_iff_ne_top, firstMoment_ne_top_iff]
  exact summable_firstMoment_of_lt_radius w t ht

private theorem summable_remainder_of_summable_firstMoment {w : ℕ → ℝ≥0} {t : ℝ≥0}
    (h : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (t : ℝ) ^ k)) :
    Summable (fun k : ℕ => (((k - 1 : ℕ) : ℝ≥0) : ℝ) * (w k : ℝ) * (t : ℝ) ^ k) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  gcongr
  exact_mod_cast Nat.sub_le k 1

private theorem hasSum_toReal_total {f : ℕ → ℝ≥0∞} (hf : ∑' k, f k ≠ ∞) :
    HasSum (fun k => (f k).toReal) (∑' k, f k).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.ne_top_of_tsum_ne_top hf k)]
  exact ENNReal.hasSum_toReal hf

private theorem remainder_toReal (w : ℕ → ℝ≥0) (t : ℝ≥0)
    (hphi : phi w t ≠ ∞) (hmoment : firstMoment w t ≠ ∞) :
    (remainder w t).toReal = (firstMoment w t).toReal - (phi w t).toReal + w 0 := by
  have hrem : remainder w t ≠ ∞ := remainder_ne_top_iff w t |>.2
    (summable_remainder_of_summable_firstMoment (firstMoment_ne_top_iff w t |>.1 hmoment))
  let a : ℕ → ℝ := fun k => (w k : ℝ) * (t : ℝ) ^ k
  let m : ℕ → ℝ := fun k => (k : ℝ) * a k
  let d : ℕ → ℝ := fun k => (((k - 1 : ℕ) : ℝ≥0) : ℝ) * a k
  have ha : HasSum a (phi w t).toReal := by
    simpa only [a, phi, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
      ENNReal.coe_natCast] using hasSum_toReal_total hphi
  have hm : HasSum m (firstMoment w t).toReal := by
    simpa only [m, a, firstMoment, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, ENNReal.toReal_natCast, mul_assoc] using hasSum_toReal_total hmoment
  have hd : HasSum d (remainder w t).toReal := by
    simpa only [d, a, remainder, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, mul_assoc] using hasSum_toReal_total hrem
  have hpoint (k : ℕ) : d k = m k - a k + if k = 0 then (w 0 : ℝ) else 0 := by
    cases k with
    | zero => simp [d, m, a]
    | succ k =>
      simp only [d, m, a, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        Nat.succ_ne_zero, ite_false]
      push_cast
      ring
  have hd' : HasSum d ((firstMoment w t).toReal - (phi w t).toReal + (w 0 : ℝ)) := by
    convert (hm.sub ha).add (hasSum_ite_eq 0 (w 0 : ℝ)) using 1
    · funext k
      exact hpoint k
  exact hd.unique hd'

/-- Where both series are finite, `Ψ(t) = 1` exactly when the remainder equals `w(0)`. -/
theorem psi_eq_one_iff (w : ℕ → ℝ≥0) (t : ℝ≥0) (h0 : 0 < w 0)
    (hphi : phi w t ≠ ∞) (hmoment : firstMoment w t ≠ ∞) :
    psi w t = 1 ↔ remainder w t = (w 0 : ℝ≥0∞) := by
  have hphi0 : phi w t ≠ 0 := by
    rw [phi]
    exact ne_of_gt (lt_of_lt_of_le (by exact_mod_cast h0)
      (show (w 0 : ℝ≥0∞) ≤ phi w t from
        (by simpa [phi] using (ENNReal.le_tsum (f := fun k : ℕ =>
          (w k : ℝ≥0∞) * (t : ℝ≥0∞) ^ k) 0))))
  have hpsi : psi w t = firstMoment w t / phi w t := rfl
  rw [hpsi, ENNReal.div_eq_one_iff hphi0 hphi]
  have hrem : remainder w t ≠ ∞ := remainder_ne_top_iff w t |>.2
    (summable_remainder_of_summable_firstMoment (firstMoment_ne_top_iff w t |>.1 hmoment))
  rw [← ENNReal.toReal_eq_toReal_iff' hrem ENNReal.coe_ne_top,
    remainder_toReal w t hphi hmoment,
    ENNReal.coe_toReal]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    apply (ENNReal.toReal_eq_toReal_iff' hmoment hphi).1
    linarith

private theorem weighted_chebyshev {ι : Type*} (s : Finset ι) (a f g : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hfg : MonovaryOn f g s) :
    (∑ i ∈ s, a i * f i) * (∑ i ∈ s, a i * g i) ≤
      (∑ i ∈ s, a i) * (∑ i ∈ s, a i * f i * g i) := by
  have hnon : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      a i * a j * (f j - f i) * (g j - g i) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    calc
      a i * a j * (f j - f i) * (g j - g i) =
          (a i * a j) * ((f j - f i) * (g j - g i)) := by ring
      _ ≥ 0 := mul_nonneg (mul_nonneg (ha i hi) (ha j hj))
        (hfg.sub_mul_sub_nonneg hi hj)
  have hid : 2 * ((∑ i ∈ s, a i) * (∑ i ∈ s, a i * f i * g i) -
      (∑ i ∈ s, a i * f i) * (∑ i ∈ s, a i * g i)) =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * (f j - f i) * (g j - g i) := by
    have hswap : (∑ i ∈ s, ∑ j ∈ s, a i * a j * f j * g j) =
        ∑ i ∈ s, ∑ j ∈ s, a j * a i * f i * g i := Finset.sum_comm
    have hdiag : (∑ i ∈ s, ∑ j ∈ s, a j * a i * f i * g i) =
        ∑ i ∈ s, ∑ j ∈ s, a i * a j * f i * g i := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ s, a i * a j * f j * g j := hswap.symm
        _ = _ := by
          symm
          calc
            _ = ∑ i ∈ s, ∑ j ∈ s, a j * a i * f j * g j := by
              rw [Finset.sum_comm]
            _ = _ := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              ring
    have hdiag2 : (∑ i ∈ s, ∑ j ∈ s, 2 * (a j * (a i * f i * g i))) =
        2 * (∑ i ∈ s, ∑ j ∈ s, a j * a i * f i * g i) := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ s, 2 * (a j * a i * f i * g i) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by simp only [Finset.mul_sum]
    have hoff2 : (∑ i ∈ s, ∑ j ∈ s, 2 * (a j * f j * (a i * g i))) =
        2 * (∑ i ∈ s, ∑ j ∈ s, a i * a j * f j * g i) := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * a j * f j * g i) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by simp only [Finset.mul_sum]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hswap' : (∑ i ∈ s, ∑ j ∈ s, a i * a j * f i * g j) =
        ∑ i ∈ s, ∑ j ∈ s, a i * a j * f j * g i := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ s, a j * a i * f j * g i := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
    rw [hswap, hswap']
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hdiag2, hoff2, hdiag]
    ring
  nlinarith

private theorem phi_zero (w : ℕ → ℝ≥0) : phi w 0 = (w 0 : ℝ≥0∞) := by
  rw [phi, tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp

/-- The zeroth weight forces `Φ` to be nonzero. -/
theorem phi_ne_zero (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (t : ℝ≥0) : phi w t ≠ 0 := by
  refine ne_of_gt ((show (0 : ℝ≥0∞) < w 0 by exact_mod_cast h0).trans_le ?_)
  simpa [phi] using (ENNReal.le_tsum (f := fun k : ℕ =>
    (w k : ℝ≥0∞) * (t : ℝ≥0∞) ^ k) 0)

private theorem moment_mul_phi_le (w : ℕ → ℝ≥0)
    {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b)
    (hpha : phi w a ≠ ∞) (hma : firstMoment w a ≠ ∞)
    (hphb : phi w b ≠ ∞) (hmb : firstMoment w b ≠ ∞) :
    (firstMoment w a).toReal * (phi w b).toReal ≤
      (phi w a).toReal * (firstMoment w b).toReal := by
  let q : ℝ := (b : ℝ) / (a : ℝ)
  let A : ℕ → ℝ := fun k => (w k : ℝ) * (a : ℝ) ^ k
  let f : ℕ → ℝ := fun k => A k * k
  let g : ℕ → ℝ := fun k => A k * q ^ k
  let h : ℕ → ℝ := fun k => A k * k * q ^ k
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have habr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hq : 1 ≤ q := by
    dsimp only [q]
    rw [le_div_iff₀ har]
    simpa using habr
  have hscaled (k : ℕ) : A k * q ^ k = (w k : ℝ) * (b : ℝ) ^ k := by
    dsimp [A, q]
    rw [div_pow]
    field_simp
  have hf : HasSum f (firstMoment w a).toReal := by
    convert hasSum_toReal_total hma using 1
    · funext k
      simp only [f, A, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.coe_toReal, ENNReal.toReal_natCast]
      ring
    · rfl
  have hg : HasSum g (phi w b).toReal := by
    simpa only [g, hscaled, phi, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal] using hasSum_toReal_total hphb
  have hA : HasSum A (phi w a).toReal := by
    simpa only [A, phi, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal] using hasSum_toReal_total hpha
  have hscaledH (k : ℕ) : h k = (k : ℝ) * (w k : ℝ) * (b : ℝ) ^ k := by
    dsimp only [h]
    calc
      A k * (k : ℝ) * q ^ k = (A k * q ^ k) * (k : ℝ) := by ring
      _ = _ := by rw [hscaled]; ring
  have hh : HasSum h (firstMoment w b).toReal := by
    simpa only [h, hscaledH, firstMoment, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, ENNReal.toReal_natCast, mul_assoc] using hasSum_toReal_total hmb
  apply le_of_tendsto_of_tendsto
    (hf.tendsto_sum_nat.mul hg.tendsto_sum_nat)
    (hA.tendsto_sum_nat.mul hh.tendsto_sum_nat)
  filter_upwards [] with n
  apply weighted_chebyshev (Finset.range n) A (fun k : ℕ => (k : ℝ)) (fun k => q ^ k)
  · intro i hi
    exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg (NNReal.coe_nonneg _) _)
  · intro i hi j hj hij
    by_contra hn
    change ¬ (i : ℝ) ≤ (j : ℝ) at hn
    have hjiR : (j : ℝ) < (i : ℝ) := lt_of_not_ge hn
    have hji : j < i := by exact_mod_cast hjiR
    exact (not_lt_of_ge (pow_le_pow_right₀ hq hji.le)) hij

private theorem psi_mono_of_finite (w : ℕ → ℝ≥0) (h0 : 0 < w 0)
    {a b : ℝ≥0} (hab : a ≤ b)
    (hpha : phi w a ≠ ∞) (hma : firstMoment w a ≠ ∞)
    (hphb : phi w b ≠ ∞) (hmb : firstMoment w b ≠ ∞) : psi w a ≤ psi w b := by
  by_cases ha : a = 0
  · subst a
    have hz : firstMoment w 0 = 0 := by
      rw [firstMoment, ENNReal.tsum_eq_zero]
      intro k
      cases k <;> simp
    have hpzero : psi w 0 = 0 := by
      change firstMoment w 0 / phi w 0 = 0
      rw [hz]
      simp
    rw [hpzero]
    exact bot_le
  have ha : 0 < a := pos_iff_ne_zero.2 ha
  have hpsia : psi w a ≠ ∞ := ENNReal.div_ne_top hma (phi_ne_zero w h0 a)
  have hpsib : psi w b ≠ ∞ := ENNReal.div_ne_top hmb (phi_ne_zero w h0 b)
  rw [← ENNReal.toReal_le_toReal hpsia hpsib]
  change (firstMoment w a / phi w a).toReal ≤ (firstMoment w b / phi w b).toReal
  rw [ENNReal.toReal_div, ENNReal.toReal_div]
  rw [div_le_div_iff₀ (ENNReal.toReal_pos (phi_ne_zero w h0 a) hpha)
    (ENNReal.toReal_pos (phi_ne_zero w h0 b) hphb)]
  convert moment_mul_phi_le w ha hab hpha hma hphb hmb using 1; ring

/-- `Ψ` is nondecreasing at nonnegative points strictly inside the radius of convergence. -/
theorem monotoneOn_psi (w : ℕ → ℝ≥0) (h0 : 0 < w 0) :
    MonotoneOn (psi w) {t : ℝ≥0 | (t : ℝ≥0∞) < radius w} := by
  intro a ha b hb hab
  exact psi_mono_of_finite w h0 hab (phi_lt_top_of_lt_radius w a ha).ne
    (firstMoment_lt_top_of_lt_radius w a ha).ne (phi_lt_top_of_lt_radius w b hb).ne
    (firstMoment_lt_top_of_lt_radius w b hb).ne

private theorem two_mul_phi_sub_le_firstMoment (w : ℕ → ℝ≥0) (t : ℝ≥0)
    (hphi : phi w t ≠ ∞) (hmoment : firstMoment w t ≠ ∞) :
    2 * ((phi w t).toReal - (w 0 : ℝ) - (w 1 : ℝ) * (t : ℝ)) ≤
      (firstMoment w t).toReal := by
  let a : ℕ → ℝ := fun k => (w k : ℝ) * (t : ℝ) ^ k
  let d : ℕ → ℝ := fun k => (((k - 1 : ℕ) : ℝ≥0) : ℝ) * a k
  have ha : Summable a := (weightedSum_ne_top_iff w t).1 hphi
  have hrem : remainder w t ≠ ∞ := remainder_ne_top_iff w t |>.2
    (summable_remainder_of_summable_firstMoment ((firstMoment_ne_top_iff w t).1 hmoment))
  have hd : Summable d := by
    simpa only [d, a, mul_assoc] using (remainder_ne_top_iff w t).1 hrem
  have hdat : Summable (fun k => d (k + 2)) := (summable_nat_add_iff 2).2 hd
  have haat : Summable (fun k => a (k + 2)) := (summable_nat_add_iff 2).2 ha
  have htail : ∑' k, a (k + 2) ≤ ∑' k, d (k + 2) := by
    apply Summable.tsum_le_tsum _ haat hdat
    intro k
    dsimp only [d]
    have hnonneg : 0 ≤ a (k + 2) := by simp only [a]; positivity
    rw [show ((k + 2 - 1 : ℕ) : ℝ≥0) = (k + 1 : ℕ) by congr 1]
    push_cast
    nlinarith
  have hsplitA := ha.sum_add_tsum_nat_add 2
  have hsplitD := hd.sum_add_tsum_nat_add 2
  have hDA : (remainder w t).toReal = (firstMoment w t).toReal -
      (phi w t).toReal + (w 0 : ℝ) := remainder_toReal w t hphi hmoment
  have hDsum : ∑' k, d k = (remainder w t).toReal := by
    convert (hasSum_toReal_total (remainder_ne_top_iff w t |>.2
      (by simpa only [d, a, mul_assoc] using hd))).tsum_eq using 1 <;>
      simp only [d, a, remainder, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.coe_toReal, mul_assoc]
  have hAsum : ∑' k, a k = (phi w t).toReal := by
    convert (hasSum_toReal_total hphi).tsum_eq using 1 <;>
      simp only [a, phi, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplitA hsplitD
  rw [hAsum] at hsplitA
  rw [hDsum, hDA] at hsplitD
  dsimp only [a, d] at hsplitA hsplitD
  norm_num at hsplitA hsplitD
  dsimp only [a, d] at htail
  norm_num at htail
  let A : ℝ := ∑' k : ℕ, (w (k + 2) : ℝ) * (t : ℝ) ^ (k + 2)
  let D : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * ((w (k + 2) : ℝ) * (t : ℝ) ^ (k + 2))
  change A ≤ D at htail
  change (w 0 : ℝ) + (w 1 : ℝ) * (t : ℝ) + A = (phi w t).toReal at hsplitA
  change D = (firstMoment w t).toReal - (phi w t).toReal + (w 0 : ℝ) at hsplitD
  have hbound : 2 * A + (w 1 : ℝ) * (t : ℝ) ≤ (firstMoment w t).toReal := by
    calc
      2 * A + (w 1 : ℝ) * (t : ℝ) = A + ((w 1 : ℝ) * (t : ℝ) + A) := by ring
      _ ≤ D + ((w 1 : ℝ) * (t : ℝ) + A) := by linarith only [htail]
      _ = (firstMoment w t).toReal := by linear_combination hsplitA + hsplitD
      _ ≤ (firstMoment w t).toReal := le_rfl
  calc
    2 * ((phi w t).toReal - (w 0 : ℝ) - (w 1 : ℝ) * (t : ℝ)) =
        2 * A := by rw [← hsplitA]; abel_nf
    _ ≤ 2 * A + (w 1 : ℝ) * (t : ℝ) := by
      have hnonneg : 0 ≤ (w 1 : ℝ) * (t : ℝ) := by positivity
      linarith only [hnonneg]
    _ ≤ (firstMoment w t).toReal := hbound

private theorem strictMonoOn_remainder {w : ℕ → ℝ≥0} (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) :
    StrictMonoOn (remainder w) {t : ℝ≥0 | remainder w t < ∞} := by
  intro a ha b hb hab
  obtain ⟨k, hk2, hwk⟩ := h2
  have hk : 0 < k := by omega
  apply ENNReal.tsum_lt_tsum ha.ne (i := k)
  · intro j
    gcongr
  · have hc : ((((k - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (w k : ℝ≥0∞)) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (Nat.sub_pos_of_lt hk2).ne'
      · exact_mod_cast hwk.ne'
    apply ENNReal.mul_lt_mul_right hc (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
    exact ENNReal.pow_lt_pow_left (Nat.ne_of_gt hk) (by exact_mod_cast hab)

private def toward (r : ℝ≥0) (n : ℕ) : ℝ≥0 := r * ((n : ℝ≥0) / (n + 1 : ℝ≥0))

private theorem toward_mono (r : ℝ≥0) : Monotone (toward r) := by
  apply monotone_nat_of_le_succ
  intro n
  apply NNReal.coe_le_coe.1
  simp only [toward, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem toward_le (r : ℝ≥0) (n : ℕ) : toward r n ≤ r := by
  apply NNReal.coe_le_coe.1
  have hn : (n : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_succ n
  simp only [toward, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one]
  calc
    (r : ℝ) * ((n : ℝ) / (n + 1)) ≤ (r : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hn (NNReal.coe_nonneg _)
    _ = r := mul_one _

private theorem toward_lt (r : ℝ≥0) (hr : 0 < r) (n : ℕ) : toward r n < r := by
  apply NNReal.coe_lt_coe.1
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hn : (n : ℝ) / (n + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_succ_self n
  simp only [toward, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one]
  calc
    (r : ℝ) * ((n : ℝ) / (n + 1)) < (r : ℝ) * 1 := mul_lt_mul_of_pos_left hn hr'
    _ = r := mul_one _

private theorem tendsto_toward (r : ℝ≥0) : Tendsto (toward r) atTop (𝓝 r) := by
  apply NNReal.tendsto_coe.1
  have hz : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := by
    have hid (n : ℕ) : (n : ℝ) / (n + 1) = 1 - (1 : ℝ) / (n + 1) := by field_simp; ring
    simpa only [hid, sub_zero] using tendsto_const_nhds.sub hz
  have hmul : Tendsto (fun n : ℕ => (r : ℝ) * ((n : ℝ) / (n + 1))) atTop
      (𝓝 ((r : ℝ) * 1)) := tendsto_const_nhds.mul hratio
  simpa only [toward, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one, mul_one] using hmul

private theorem tendsto_weighted_toward (c : ℕ → ℝ≥0) (r : ℝ≥0) :
    Tendsto (fun n => ∑' k : ℕ, (c k : ℝ≥0∞) * (toward r n : ℝ≥0∞) ^ k) atTop
      (𝓝 (∑' k : ℕ, (c k : ℝ≥0∞) * (r : ℝ≥0∞) ^ k)) := by
  have ht : Tendsto (fun n => (toward r n : ℝ≥0∞)) atTop (𝓝 (r : ℝ≥0∞)) :=
    ENNReal.tendsto_coe.2 (tendsto_toward r)
  let F : ℕ → ℝ≥0∞ := fun n => ∑' k : ℕ, (c k : ℝ≥0∞) * (toward r n : ℝ≥0∞) ^ k
  have hmono : Monotone F := by
    intro m n hmn
    apply ENNReal.tsum_le_tsum
    intro k
    gcongr
    exact toward_mono r hmn
  have heq : (∑' k : ℕ, (c k : ℝ≥0∞) * (r : ℝ≥0∞) ^ k) = ⨆ n, F n := by
    apply le_antisymm
    · rw [ENNReal.tsum_eq_iSup_nat]
      apply iSup_le
      intro N
      have hpart : Tendsto (fun n => ∑ k ∈ Finset.range N,
          (c k : ℝ≥0∞) * (toward r n : ℝ≥0∞) ^ k) atTop
          (𝓝 (∑ k ∈ Finset.range N, (c k : ℝ≥0∞) * (r : ℝ≥0∞) ^ k)) :=
        tendsto_finsetSum _ fun k _ => ENNReal.Tendsto.const_mul
          ((ENNReal.continuous_pow k).continuousAt.tendsto.comp ht)
          (Or.inr ENNReal.coe_ne_top)
      apply le_of_tendsto hpart
      filter_upwards [] with n
      exact (ENNReal.sum_le_tsum (Finset.range N)).trans (le_iSup F n)
    · apply iSup_le
      intro n
      apply ENNReal.tsum_le_tsum
      intro k
      gcongr
      exact toward_le r n
  change Tendsto F atTop _
  rw [heq]
  exact tendsto_atTop_iSup hmono

private theorem boundary_bounds_of_psi_le (w : ℕ → ℝ≥0) (h0 : 0 < w 0)
    {r : ℝ≥0} (hr : 0 < r) (hradius : (r : ℝ≥0∞) = radius w)
    {c : ℝ≥0∞} (hc : c ≤ 1) (hctop : c ≠ ∞)
    (hbound : ∀ t : ℝ≥0, (t : ℝ≥0∞) < radius w → psi w t ≤ c) :
    phi w r < ∞ ∧ firstMoment w r < ∞ ∧ firstMoment w r ≤ c * phi w r := by
  have hn (n : ℕ) : (toward r n : ℝ≥0∞) < radius w := by
    rw [← hradius]
    exact_mod_cast toward_lt r hr n
  have hphi (n : ℕ) : phi w (toward r n) ≠ ∞ := (phi_lt_top_of_lt_radius w _ (hn n)).ne
  have hmoment (n : ℕ) : firstMoment w (toward r n) ≠ ∞ :=
    (firstMoment_lt_top_of_lt_radius w _ (hn n)).ne
  have hM (n : ℕ) : firstMoment w (toward r n) ≤ c * phi w (toward r n) :=
    (ENNReal.div_le_iff (phi_ne_zero w h0 _) (hphi n)).1 (hbound _ (hn n))
  have hMone (n : ℕ) : (firstMoment w (toward r n)).toReal ≤
      (phi w (toward r n)).toReal := by
    calc
      _ ≤ (c * phi w (toward r n)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hctop (hphi n)) (hM n)
      _ = c.toReal * (phi w (toward r n)).toReal := ENNReal.toReal_mul
      _ ≤ _ := by
        have hc' : c.toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc
        calc
          _ ≤ 1 * (phi w (toward r n)).toReal :=
            mul_le_mul_of_nonneg_right hc' ENNReal.toReal_nonneg
          _ = _ := one_mul _
  have hPhiBound (n : ℕ) : (phi w (toward r n)).toReal ≤
      2 * (w 0 : ℝ) + 2 * (w 1 : ℝ) * (r : ℝ) := by
    have htail := two_mul_phi_sub_le_firstMoment w _ (hphi n) (hmoment n)
    have htr : (toward r n : ℝ) ≤ (r : ℝ) := by exact_mod_cast (toward_lt r hr n).le
    have hw1 : 0 ≤ (w 1 : ℝ) := by positivity
    nlinarith [hMone n]
  have hphilim : Tendsto (fun n => phi w (toward r n)) atTop (𝓝 (phi w r)) := by
    simpa only [phi] using tendsto_weighted_toward w r
  have hmomentlim : Tendsto (fun n => firstMoment w (toward r n)) atTop (𝓝 (firstMoment w r)) := by
    simpa only [firstMoment, Nat.cast_mul, ENNReal.coe_mul, ENNReal.coe_natCast] using
      tendsto_weighted_toward (fun k : ℕ => k * w k) r
  have hP : phi w r ≤ (2 * (w 0 : ℝ≥0∞) + 2 * (w 1 : ℝ≥0∞) * (r : ℝ≥0∞)) := by
    apply le_of_tendsto hphilim
    filter_upwards [] with n
    rw [← ENNReal.toReal_le_toReal (hphi n) (by finiteness)]
    rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul]
    · norm_num
      exact hPhiBound n
    · finiteness
    · finiteness
  have hMF : firstMoment w r ≤ phi w r := by
    apply le_of_tendsto_of_tendsto hmomentlim hphilim
    filter_upwards [] with n
    rw [← ENNReal.toReal_le_toReal (hmoment n) (hphi n)]
    exact hMone n
  refine ⟨lt_of_le_of_lt hP (by finiteness),
    hMF.trans_lt (lt_of_le_of_lt hP (by finiteness)), ?_⟩
  · apply le_of_tendsto_of_tendsto hmomentlim
      (ENNReal.Tendsto.const_mul hphilim (Or.inr hctop))
    filter_upwards [] with n
    exact hM n

private theorem exists_psi_gt_one_of_radius_top (w : ℕ → ℝ≥0) (h0 : 0 < w 0)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (hρ : radius w = ∞) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < radius w ∧ 1 < psi w t := by
  obtain ⟨k, hk, hwk⟩ := h2
  let c : ℝ := (((k - 1 : ℕ) : ℝ≥0) : ℝ) * (w k : ℝ)
  have hc : 0 < c := by
    dsimp only [c]
    apply mul_pos
    · exact_mod_cast Nat.sub_pos_of_lt hk
    · exact_mod_cast hwk
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((w 0 : ℝ) / c) 1)
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn.le
  have hnp : (n : ℝ) ≤ (n : ℝ) ^ k := le_self_pow₀ hn1 (by omega)
  have hlarge : (w 0 : ℝ) < c * (n : ℝ) ^ k := by
    have hA : (w 0 : ℝ) / c < n := (le_max_left _ _).trans_lt hn
    have hnpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
    rw [div_lt_iff₀ hc] at hA
    calc
      (w 0 : ℝ) < n * c := hA
      _ = c * n := mul_comm _ _
      _ ≤ c * n ^ k := mul_le_mul_of_nonneg_left hnp hc.le
  let t : ℝ≥0 := n
  have ht : (t : ℝ≥0∞) < radius w := by simp [hρ]
  have hφ := (phi_lt_top_of_lt_radius w t ht).ne
  have hM := (firstMoment_lt_top_of_lt_radius w t ht).ne
  have hD := (remainder_ne_top_iff w t).2 (summable_remainder_of_summable_firstMoment
    ((firstMoment_ne_top_iff w t).1 hM))
  have hle : (((k - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (w k : ℝ≥0∞) * (t : ℝ≥0∞) ^ k ≤
      remainder w t := by
    simpa only [remainder] using (ENNReal.le_tsum (f := fun j : ℕ =>
      (((j - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (w j : ℝ≥0∞) * (t : ℝ≥0∞) ^ j) k)
  have hDgt : (w 0 : ℝ) < (remainder w t).toReal := by
    calc
      (w 0 : ℝ) < c * (n : ℝ) ^ k := hlarge
      _ = ((((k - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (w k : ℝ≥0∞) *
        (t : ℝ≥0∞) ^ k).toReal := by
          simp only [c, t, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
          norm_cast
      _ ≤ (remainder w t).toReal := ENNReal.toReal_mono hD hle
  have hgt : (phi w t).toReal < (firstMoment w t).toReal := by
    rw [remainder_toReal w t hφ hM] at hDgt
    linarith
  refine ⟨t, ht, ?_⟩
  change 1 < firstMoment w t / phi w t
  rw [← ENNReal.toReal_lt_toReal ENNReal.one_ne_top
    (ENNReal.div_ne_top hM (phi_ne_zero w h0 t)), ENNReal.toReal_div]
  exact (one_lt_div (ENNReal.toReal_pos (phi_ne_zero w h0 t) hφ)).2 hgt


private def remainderSeries (w : ℕ → ℝ≥0) :=
  FormalMultilinearSeries.ofScalars ℝ
    (fun k => (((k - 1 : ℕ) * w k : ℝ≥0) : ℝ))

private def remainderReal (w : ℕ → ℝ≥0) (x : ℝ) : ℝ := (remainderSeries w).sum x

private theorem lt_radius_remainderSeries (w : ℕ → ℝ≥0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < radius w) : (t : ℝ≥0∞) < (remainderSeries w).radius := by
  obtain ⟨s, hts, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  apply hts.trans_le
  apply (remainderSeries w).le_radius_of_summable_norm
  have hsum := summable_remainder_of_lt_radius w s hsr
  have hnorm (k : ℕ) : ‖remainderSeries w k‖ = (((k - 1 : ℕ) * w k : ℝ≥0) : ℝ) := by
    rw [remainderSeries, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg]
    positivity
  simpa only [hnorm, NNReal.coe_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, mul_assoc] using hsum
private theorem remainderReal_eq (w : ℕ → ℝ≥0) (t : ℝ≥0) :
    remainderReal w t = (remainder w t).toReal := by
  simp only [remainderReal, remainderSeries, FormalMultilinearSeries.sum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, remainder]
  rw [ENNReal.tsum_toReal_eq (fun k => by finiteness)]
  apply tsum_congr
  intro k
  simp only [NNReal.coe_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, mul_assoc]

private theorem continuousOn_remainderReal (w : ℕ → ℝ≥0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < radius w) : ContinuousOn (remainderReal w) (Icc 0 (t : ℝ)) := by
  apply (remainderSeries w).continuousOn.mono
  intro x hx
  rw [mem_eball_zero_iff]
  have hxle : ‖x‖₊ ≤ t := by
    apply NNReal.coe_le_coe.1
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have ht' : (t : ℝ≥0∞) < (remainderSeries w).radius :=
    lt_radius_remainderSeries w ht
  exact (ENNReal.coe_le_coe.2 hxle).trans_lt ht'

private theorem remainderReal_zero (w : ℕ → ℝ≥0) : remainderReal w 0 = 0 := by
  simp only [remainderReal, remainderSeries, FormalMultilinearSeries.sum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  refine (tsum_congr (fun k => ?_)).trans tsum_zero
  cases k <;> simp

private theorem exists_interior_parameter (w : ℕ → ℝ≥0) (h0 : 0 < w 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < radius w) (hpsi : 1 ≤ psi w t) :
    ∃ ξ : ℝ≥0, 0 < ξ ∧ (ξ : ℝ≥0∞) ≤ radius w ∧ psi w ξ = 1 ∧
      (ξ : ℝ≥0∞) < radius w := by
  have hphi := (phi_lt_top_of_lt_radius w t ht).ne
  have hmoment := (firstMoment_lt_top_of_lt_radius w t ht).ne
  have hphipos := ENNReal.toReal_pos (phi_ne_zero w h0 t) hphi
  have hpsi' : 1 ≤ (firstMoment w t).toReal / (phi w t).toReal := by
    have h := (ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top hmoment (phi_ne_zero w h0 t))).2 hpsi
    rw [ENNReal.toReal_div] at h
    exact h
  have hRt : (w 0 : ℝ) ≤ remainderReal w t := by
    rw [remainderReal_eq w t, remainder_toReal w t hphi hmoment]
    have hle : (phi w t).toReal ≤ (firstMoment w t).toReal := (one_le_div hphipos).1 hpsi'
    linarith
  have hmem : (w 0 : ℝ) ∈ Icc (remainderReal w 0) (remainderReal w t) := by
    rw [remainderReal_zero]
    exact ⟨h0.le, hRt⟩
  obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc (by positivity)
    (continuousOn_remainderReal w ht) hmem
  let ξ : ℝ≥0 := ⟨x, hx.1⟩
  have hx0 : 0 < x := by
    by_contra h
    have : x = 0 := le_antisymm (le_of_not_gt h) hx.1
    subst x
    rw [remainderReal_zero] at hxw
    have hw : (w 0 : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    exact hw hxw.symm
  have hξradius : (ξ : ℝ≥0∞) ≤ radius w := le_trans (by exact_mod_cast hx.2) ht.le
  have hξlt : (ξ : ℝ≥0∞) < radius w := lt_of_le_of_lt (by exact_mod_cast hx.2) ht
  have hξpos : 0 < ξ := by exact_mod_cast hx0
  refine ⟨ξ, hξpos, hξradius, ?_, hξlt⟩
  apply (psi_eq_one_iff w ξ h0 (phi_lt_top_of_lt_radius w ξ hξlt).ne
    (firstMoment_lt_top_of_lt_radius w ξ hξlt).ne).2
  rw [← ENNReal.toReal_eq_toReal_iff'
    ((remainder_ne_top_iff w ξ).2 (summable_remainder_of_lt_radius w ξ hξlt))
    ENNReal.coe_ne_top,
    ← remainderReal_eq w ξ]
  exact hxw

private theorem psi_le_nu (w : ℕ → ℝ≥0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < radius w) : psi w t ≤ nu w := by
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

private theorem parameter_data (w : ℕ → ℝ≥0) (h0 : 0 < w 0) {ξ : ℝ≥0}
    (hξ : IsParameter w ξ) : phi w ξ ≠ ∞ ∧ firstMoment w ξ ≠ ∞ ∧
      psi w ξ = min (nu w) 1 := by
  have hphi0 := phi_ne_zero w h0 ξ
  rcases hξ with hξ | hξ
  · have hpsi := hξ.2.2.2
    have hphi : phi w ξ ≠ ∞ := by
      intro htop
      have hz : psi w ξ = 0 := by simp [psi, htop]
      rw [hz] at hpsi
      exact zero_ne_one hpsi
    have hM : firstMoment w ξ = phi w ξ := by
      apply (ENNReal.div_eq_one_iff hphi0 hphi).1
      exact hpsi
    refine ⟨hphi, hM ▸ hphi, ?_⟩
    rw [hpsi, min_eq_right hξ.1]
  · have hν := hξ.1
    have hradius : (ξ : ℝ≥0∞) = radius w := hξ.2
    have htop : nu w ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hν le_top)
    have hbound : ∀ t : ℝ≥0, (t : ℝ≥0∞) < radius w → psi w t ≤ nu w :=
      fun _ ht => psi_le_nu w ht
    by_cases hz : ξ = 0
    · subst ξ
      have hν0 : nu w = 0 := by simp [nu, ← hradius]
      have hM0 : firstMoment w 0 = 0 := by
        rw [firstMoment, ENNReal.tsum_eq_zero]
        intro k
        cases k <;> simp
      have hP0 : phi w 0 ≠ ∞ := by rw [phi_zero]; exact ENNReal.coe_ne_top
      have hψ0 : psi w 0 = 0 := by
        change firstMoment w 0 / phi w 0 = 0
        simp [hM0]
      exact ⟨hP0, by simp [hM0], by simp [hν0, hψ0]⟩
    have hrpos : 0 < ξ := pos_iff_ne_zero.2 hz
    obtain ⟨hphi, hM, hle⟩ := boundary_bounds_of_psi_le w h0 hrpos hradius hν.le htop hbound
    have hψle : psi w ξ ≤ nu w := (ENNReal.div_le_iff hphi0 hphi.ne).2 hle
    have hνle : nu w ≤ psi w ξ := by
      apply iSup_le
      intro t
      apply iSup_le
      intro ht
      exact psi_mono_of_finite w h0 (by exact_mod_cast hradius.symm ▸ ht.le)
        (phi_lt_top_of_lt_radius w t ht).ne (firstMoment_lt_top_of_lt_radius w t ht).ne
        hphi.ne hM.ne
    exact ⟨hphi.ne, hM.ne, by rw [min_eq_left hν.le]; exact le_antisymm hψle hνle⟩

private theorem exists_parameter (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) :
    ∃ ξ : ℝ≥0, IsParameter w ξ := by
  by_cases hρ0 : radius w = 0
  · have hν : nu w = 0 := by simp [nu, hρ0]
    exact ⟨0, Or.inr ⟨by simp [hν], by simp [hρ0]⟩⟩
  by_cases hν : nu w < 1
  · have hρtop : radius w ≠ ∞ := by
      intro htop
      obtain ⟨t, ht, hψt⟩ := exists_psi_gt_one_of_radius_top w h0 h2 htop
      exact (not_lt_of_ge (psi_le_nu w ht) (hν.trans hψt)).elim
    let ξ : ℝ≥0 := (radius w).toNNReal
    have hξ : (ξ : ℝ≥0∞) = radius w := ENNReal.coe_toNNReal hρtop
    have hrpos : 0 < ξ := by
      apply pos_iff_ne_zero.2
      intro hz
      apply hρ0
      rw [← hξ, hz]
      rfl
    exact ⟨ξ, Or.inr ⟨hν, hξ⟩⟩
  by_cases hint : ∃ t : ℝ≥0, (t : ℝ≥0∞) < radius w ∧ 1 ≤ psi w t
  · obtain ⟨t, ht, hpsi⟩ := hint
    obtain ⟨ξ, hpos, hle, hpsi, hlt⟩ := exists_interior_parameter w h0 ht hpsi
    exact ⟨ξ, Or.inl ⟨le_of_not_gt hν, hpos, hle, hpsi⟩⟩
  have hsmall (t : ℝ≥0) : (t : ℝ≥0∞) < radius w → psi w t < 1 := by
    push Not at hint
    exact hint t
  have hρtop : radius w ≠ ∞ := by
    intro htop
    obtain ⟨t, ht, hψt⟩ := exists_psi_gt_one_of_radius_top w h0 h2 htop
    exact ((hsmall t ht).asymm hψt).elim
  let ξ : ℝ≥0 := (radius w).toNNReal
  have hξ : (ξ : ℝ≥0∞) = radius w := ENNReal.coe_toNNReal hρtop
  have hrpos : 0 < ξ := by
    apply pos_iff_ne_zero.2
    intro hz
    apply hρ0
    rw [← hξ, hz]
    rfl
  obtain ⟨hphi, hM, hle⟩ := boundary_bounds_of_psi_le w h0 hrpos hξ le_rfl
    ENNReal.one_ne_top (fun t ht => (hsmall t ht).le)
  have hψle : psi w ξ ≤ 1 := (ENNReal.div_le_iff (phi_ne_zero w h0 ξ) hphi.ne).2 hle
  have hνle : nu w ≤ psi w ξ := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    exact psi_mono_of_finite w h0 (by exact_mod_cast hξ.symm ▸ ht.le)
      (phi_lt_top_of_lt_radius w t ht).ne (firstMoment_lt_top_of_lt_radius w t ht).ne
      hphi.ne hM.ne
  refine ⟨ξ, Or.inl ⟨le_of_not_gt hν, hrpos, hξ.le, ?_⟩⟩
  have hone : 1 ≤ nu w := le_of_not_gt hν
  exact le_antisymm hψle (hone.trans hνle)

/-- A parameter at a positive radius is positive. -/
theorem isParameter_pos_of_radius_pos (w : ℕ → ℝ≥0) {ξ : ℝ≥0}
    (hξ : IsParameter w ξ) (hr : 0 < radius w) : 0 < ξ := by
  rcases hξ with hξ | hξ
  · exact hξ.2.1
  · rw [← ENNReal.coe_pos, hξ.2]
    exact hr

/-- Any parameter has positive denominator and the specified first-moment value. -/
theorem phi_firstMoment_isParameter (w : ℕ → ℝ≥0) (h0 : 0 < w 0) {ξ : ℝ≥0}
    (hξ : IsParameter w ξ) : 0 < phi w ξ ∧ phi w ξ < ∞ ∧ firstMoment w ξ < ∞ ∧
      psi w ξ = min (nu w) 1 := by
  obtain ⟨hphi, hM, hψ⟩ := parameter_data w h0 hξ
  exact ⟨pos_iff_ne_zero.2 (phi_ne_zero w h0 ξ), lt_top_iff_ne_top.2 hphi,
    lt_top_iff_ne_top.2 hM, hψ⟩

/-- The attached equivalent law, as a probability mass function on the nonnegative integers. -/
noncomputable def equivalentLawPMF (w : ℕ → ℝ≥0) (ξ : ℝ≥0) (h0 : 0 < w 0)
    (hφ : phi w ξ ≠ ∞) : PMF ℕ := by
  refine ⟨fun k => (w k : ℝ≥0∞) * (ξ : ℝ≥0∞) ^ k / phi w ξ, ?_⟩
  simp_rw [ENNReal.div_eq_inv_mul]
  convert (ENNReal.summable.hasSum : HasSum (fun k : ℕ => (phi w ξ)⁻¹ *
    ((w k : ℝ≥0∞) * (ξ : ℝ≥0∞) ^ k))
    (∑' k : ℕ, (phi w ξ)⁻¹ * ((w k : ℝ≥0∞) * (ξ : ℝ≥0∞) ^ k))) using 1
  rw [ENNReal.tsum_mul_left]
  change 1 = (phi w ξ)⁻¹ * phi w ξ
  exact (ENNReal.inv_mul_cancel (phi_ne_zero w h0 ξ) hφ).symm

/-- Values of `equivalentLawPMF` agree with `equivalentLaw` after taking real values. -/
theorem equivalentLawPMF_toReal (w : ℕ → ℝ≥0) (ξ : ℝ≥0) (h0 : 0 < w 0)
    (hφ : phi w ξ ≠ ∞) (k : ℕ) :
    (equivalentLawPMF w ξ h0 hφ k).toReal = equivalentLaw w ξ k := by
  change (((w k : ℝ≥0∞) * (ξ : ℝ≥0∞) ^ k) / phi w ξ).toReal = _
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow]
  rfl

/-- Existence, uniqueness, positivity, normalization and the mean of the attached law. -/
theorem existsUnique_isParameter_proof (w : ℕ → ℝ≥0) (h0 : 0 < w 0)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) :
    (∃! ξ : ℝ≥0, IsParameter w ξ) ∧
      ∀ ξ : ℝ≥0, IsParameter w ξ → 0 < phi w ξ ∧ phi w ξ < ∞ ∧
        HasSum (equivalentLaw w ξ) 1 ∧
        HasSum (fun k : ℕ => (k : ℝ) * equivalentLaw w ξ k) (min (nu w) 1).toReal := by
  obtain ⟨ξ, hξ⟩ := exists_parameter w h0 h2
  have hfinite {x : ℝ≥0} (hx : IsParameter w x) := parameter_data w h0 hx
  have unique {x y : ℝ≥0} (hx : IsParameter w x) (hy : IsParameter w y) : x = y := by
    by_cases hν : nu w < 1
    · apply ENNReal.coe_injective
      rw [show (x : ℝ≥0∞) = radius w from (hx.resolve_left (fun h => (not_lt_of_ge h.1) hν)).2,
        show (y : ℝ≥0∞) = radius w from (hy.resolve_left (fun h => (not_lt_of_ge h.1) hν)).2]
    · have hdx : remainder w x = (w 0 : ℝ≥0∞) :=
        (psi_eq_one_iff w x h0 (hfinite hx).1 (hfinite hx).2.1).1
          ((hfinite hx).2.2.trans (min_eq_right (le_of_not_gt hν)))
      have hdy : remainder w y = (w 0 : ℝ≥0∞) :=
        (psi_eq_one_iff w y h0 (hfinite hy).1 (hfinite hy).2.1).1
          ((hfinite hy).2.2.trans (min_eq_right (le_of_not_gt hν)))
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · exact (ne_of_lt (strictMonoOn_remainder h2
          (by show remainder w x < ∞; rw [hdx]; finiteness)
          (by show remainder w y < ∞; rw [hdy]; finiteness) hxy)
          (hdx.trans hdy.symm)).elim
      · exact hxy
      · exact (ne_of_gt (strictMonoOn_remainder h2
          (by show remainder w y < ∞; rw [hdy]; finiteness)
          (by show remainder w x < ∞; rw [hdx]; finiteness) hxy)
          (hdx.trans hdy.symm)).elim
  refine ⟨⟨ξ, hξ, fun y hy => unique hy hξ⟩, ?_⟩
  intro x hx
  obtain ⟨hphi, hM, hψ⟩ := hfinite hx
  have hφpos : 0 < phi w x := pos_iff_ne_zero.2 (phi_ne_zero w h0 x)
  have hφrpos : 0 < (phi w x).toReal := ENNReal.toReal_pos (phi_ne_zero w h0 x) hphi
  refine ⟨hφpos, lt_top_iff_ne_top.2 hphi, ?_, ?_⟩
  · convert (hasSum_toReal_total hphi).div_const (phi w x).toReal using 1
    · funext k
      simp only [equivalentLaw, phi, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
    · simpa only [phi] using (div_self hφrpos.ne').symm
  · convert (hasSum_toReal_total hM).div_const (phi w x).toReal using 1
    · funext k
      simp only [equivalentLaw, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.coe_toReal, ENNReal.toReal_natCast]
      ring
    · have hv := congrArg ENNReal.toReal hψ.symm
      change (min (nu w) 1).toReal = (firstMoment w x / phi w x).toReal at hv
      rw [ENNReal.toReal_div] at hv
      simpa only [firstMoment] using hv

end SimplyGeneratedNoncrossingPartitions.Parameter
