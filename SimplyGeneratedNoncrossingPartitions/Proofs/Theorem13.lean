/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Results.MomentFormula
import SimplyGeneratedNoncrossingPartitions.Results.Theorem11
import SimplyGeneratedNoncrossingPartitions.Proofs.Admissible
import SimplyGeneratedNoncrossingPartitions.Proofs.FreeCumulants
import SimplyGeneratedNoncrossingPartitions.Proofs.Parameter
import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition6
import Mathlib.Probability.Moments.Variance

/-!
# Exponential growth of the moments (Theorem 13)

For a compactly supported probability measure, not a Dirac mass, with nonnegative free cumulants,
the moments are the partition function of the cumulant weights, and Theorem 11 gives the growth
rate of the nonzero moments.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Theorem13

/-- The nonnegative tree weights associated with a sequence of nonnegative free cumulants. -/
def cumulantWeight (κ : ℕ → ℝ) (n : ℕ) : ℝ≥0 :=
  if n = 0 then 1 else (κ n).toNNReal

/-- The tree and cumulant radii agree. -/
theorem radius_cumulantWeight (κ : ℕ → ℝ) :
    radius (cumulantWeight κ) = cumulantRadius κ := by
  unfold radius cumulantRadius
  congr 1
  apply limsup_congr
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [cumulantWeight, Nat.ne_of_gt hn, ENNReal.ofReal]

/-- A positive moment is the partition function for the cumulant weights. -/
theorem moment_eq_partitionFunction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (n : ℕ) (hn : 1 ≤ n) :
    ∫ t, t ^ n ∂μ = (partitionFunction (cumulantWeight κ) n : ℝ) := by
  rw [moment_eq_sum_freeCumulants μ hμ κ hκ n hn]
  unfold partitionFunction blockWeight
  push_cast
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.prod_congr rfl
  intro B hB
  have hcard : B.card ≠ 0 := Finset.card_ne_zero.mpr (P.1.nonempty_of_mem_parts hB)
  simp [cumulantWeight, hcard, Real.coe_toNNReal _ (hpos B.card (Nat.one_le_iff_ne_zero.mpr hcard))]

private theorem ae_norm_le_of_compactSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂μ, ‖t‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hμ.isBounded.exists_pos_norm_le
  exact ⟨C, hC.le, (show ∀ᵐ t ∂μ, t ∈ μ.support from μ.support_mem_ae).mono hbound⟩

private theorem memLp_id_of_compactSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (p : ℝ≥0∞) (_hp : p ≠ ∞) : MemLp (fun t : ℝ => t) p μ := by
  obtain ⟨C, _, hC⟩ := ae_norm_le_of_compactSupport μ hμ
  exact MemLp.of_bound continuous_id.aestronglyMeasurable C hC

private theorem eq_dirac_of_ae_eq_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) (h : ∀ᵐ t ∂μ, t = a) : μ = Measure.dirac a := by
  have hmap : μ.map id = μ.map (fun _ => a) := Measure.map_congr h
  simpa using hmap

/-- A non-Dirac law with nonnegative free cumulants has a positive branching weight. -/
theorem cumulantWeight_has_branch (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a)
    (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) : ∃ k, 2 ≤ k ∧ 0 < cumulantWeight κ k := by
  refine ⟨2, le_rfl, ?_⟩
  have hk2 : 0 < κ 2 := by
    apply lt_of_le_of_ne (hpos 2 (by norm_num))
    intro hk2
    obtain ⟨hk1, hkvar⟩ := FreeCumulants.first_two_cumulants μ hμ hκ
    have hmem : MemLp (fun t : ℝ => t) 2 μ := memLp_id_of_compactSupport μ hμ 2 (by norm_num)
    have hvar : ProbabilityTheory.variance (fun t : ℝ => t) μ = 0 := by
      rw [ProbabilityTheory.variance_eq_sub hmem]
      calc
        (∫ t, t ^ 2 ∂μ) - (∫ t, t ∂μ) ^ 2 = κ 2 := hkvar.symm
        _ = 0 := hk2.symm
    have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hmem hvar
    exact hdirac (∫ t, t ∂μ) (eq_dirac_of_ae_eq_const μ _ hae)
  simpa [cumulantWeight, hk2.ne'] using hk2


private theorem hasSum_toReal {f : ℕ → ℝ≥0∞} (hf : ∑' k, f k ≠ ∞) :
    HasSum (fun k => (f k).toReal) (∑' k, f k).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.ne_top_of_tsum_ne_top hf k)]
  exact ENNReal.hasSum_toReal hf

private theorem real_psi_eq_cumulantExpression (κ : ℕ → ℝ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (t : ℝ≥0) (_ht : 0 < t)
    (hphi : phi (cumulantWeight κ) t ≠ ∞) (hM : Parameter.firstMoment (cumulantWeight κ) t ≠ ∞)
 :
    (1 + ((t : ℝ) ^ 2 * rTransformDeriv κ t - 1) / ((t : ℝ) * rTransform κ t + 1) : ℝ) =
      (psi (cumulantWeight κ) t).toReal := by
  let w := cumulantWeight κ
  let a : ℕ → ℝ := fun k => (w k : ℝ) * (t : ℝ) ^ k
  let m : ℕ → ℝ := fun k => (k : ℝ) * a k
  have hw (k : ℕ) (hk : 1 ≤ k) : (w k : ℝ) = κ k := by
    simp [w, cumulantWeight, Nat.ne_of_gt hk, Real.coe_toNNReal _ (hpos k hk)]
  have ha : HasSum a (phi w t).toReal := by
    simpa only [a, phi, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] using
      hasSum_toReal hphi
  have hm : HasSum m (Parameter.firstMoment w t).toReal := by
    simpa only [m, a, Parameter.firstMoment, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, ENNReal.toReal_natCast, mul_assoc] using hasSum_toReal hM
  have hshift : (∑' n : ℕ, a (n + 1)) = (t : ℝ) * rTransform κ t := by
    rw [rTransform, ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [a]
    rw [hw (n + 1) (Nat.le_add_left 1 n)]
    ring
  have hsplitA := ha.summable.sum_add_tsum_nat_add 1
  have hsplitM := hm.summable.sum_add_tsum_nat_add 2
  have hsplitA2 := ha.summable.sum_add_tsum_nat_add 2
  have hphi_eq : (t : ℝ) * rTransform κ t + 1 = (phi w t).toReal := by
    rw [← hshift]
    simpa [a, w, cumulantWeight, add_comm] using hsplitA.trans ha.tsum_eq
  have hDtail : (t : ℝ) ^ 2 * rTransformDeriv κ t =
      (∑' n : ℕ, m (n + 2)) - ∑' n : ℕ, a (n + 2) := by
    rw [← ((summable_nat_add_iff 2).2 hm.summable).tsum_sub
      ((summable_nat_add_iff 2).2 ha.summable)]
    rw [rTransformDeriv, ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [m, a]
    rw [hw (n + 2) (by omega)]
    push_cast
    ring
  have hm0 : m 0 = 0 := by simp [m]
  have hm1 : m 1 = a 1 := by simp [m]
  have ha0 : a 0 = 1 := by simp [a, w, cumulantWeight]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplitA2 hsplitM
  have hD_eq : (t : ℝ) ^ 2 * rTransformDeriv κ t - 1 =
      (Parameter.firstMoment w t).toReal - (phi w t).toReal := by
    rw [hDtail]
    simp only [hm0, hm1, ha0, zero_add] at hsplitM hsplitA2
    rw [← ha.tsum_eq, ← hm.tsum_eq]
    linarith
  have hphipos : 0 < (phi w t).toReal :=
    ENNReal.toReal_pos (Parameter.phi_ne_zero w (by simp [w, cumulantWeight]) t) hphi
  change 1 + ((t : ℝ) ^ 2 * rTransformDeriv κ t - 1) /
    ((t : ℝ) * rTransform κ t + 1) =
      (Parameter.firstMoment w t / phi w t : ℝ≥0∞).toReal
  rw [ENNReal.toReal_div, hphi_eq, hD_eq]
  field_simp [hphipos.ne']
  ring


private def boundaryPsi (w : ℕ → ℝ≥0) (x : ℝ≥0∞) : ℝ≥0∞ := psi w x.toNNReal

private theorem sSup_boundaryPsi (w : ℕ → ℝ≥0) (_h0 : 0 < w 0) :
    sSup (boundaryPsi w '' Iio (radius w)) = nu w := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    unfold nu
    apply le_iSup_of_le x.toNNReal
    apply le_iSup_of_le (show (x.toNNReal : ℝ≥0∞) < radius w by
      rwa [ENNReal.coe_toNNReal (ne_top_of_lt hx)])
    rfl
  · unfold nu
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    apply le_sSup
    exact ⟨(t : ℝ≥0∞), ht, rfl⟩

private theorem tendsto_boundaryPsi (w : ℕ → ℝ≥0) (h0 : 0 < w 0) :
    Tendsto (boundaryPsi w) (𝓝[<] radius w) (𝓝 (nu w)) := by
  have hmono : MonotoneOn (boundaryPsi w) (Iio (radius w)) := by
    intro a ha b hb hab
    apply Parameter.monotoneOn_psi w h0
    · change (a.toNNReal : ℝ≥0∞) < radius w
      rwa [ENNReal.coe_toNNReal (ne_top_of_lt ha)]
    · change (b.toNNReal : ℝ≥0∞) < radius w
      rwa [ENNReal.coe_toNNReal (ne_top_of_lt hb)]
    · exact ENNReal.toNNReal_mono (ne_top_of_lt hb) hab
  rw [← sSup_boundaryPsi w h0]
  exact hmono.tendsto_nhdsLT (OrderTop.bddAbove _)

/-- The extended-real cumulant growth parameter is the tree growth parameter. -/
theorem cumulantNu_of_weight (κ : ℕ → ℝ) (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n)
    (hρ : 0 < cumulantRadius κ) :
    IsCumulantNu κ ((nu (cumulantWeight κ) : ℝ≥0∞) : EReal) := by
  let w := cumulantWeight κ
  have h0 : 0 < w 0 := by simp [w, cumulantWeight]
  have hlim : Tendsto (fun x : ℝ≥0∞ => ((boundaryPsi w x : ℝ≥0∞) : EReal))
      (𝓝[<] radius w) (𝓝 ((nu w : ℝ≥0∞) : EReal)) :=
    EReal.tendsto_coe_ennreal.2 (tendsto_boundaryPsi w h0)
  have hreal := hlim.comp (tendsto_comap :
    Tendsto ENNReal.ofReal (comap ENNReal.ofReal (𝓝[<] radius w)) (𝓝[<] radius w))
  rw [← radius_cumulantWeight] at hρ
  unfold IsCumulantNu
  rw [← radius_cumulantWeight]
  apply hreal.congr'
  have hpos' : Ioi (0 : ℝ≥0∞) ∈ 𝓝[<] radius w :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hρ)
  have hev := (tendsto_comap : Tendsto ENNReal.ofReal
    (comap ENNReal.ofReal (𝓝[<] radius w)) (𝓝[<] radius w))
  filter_upwards [hev.eventually hpos', hev.eventually self_mem_nhdsWithin] with t ht htr
  have ht0 : 0 < t := by simpa using ht
  have htR : (Real.toNNReal t : ℝ≥0∞) < radius w := by simpa [ENNReal.ofReal] using htr
  have hphi := Parameter.phi_lt_top_of_lt_radius w t.toNNReal htR
  have hM := Parameter.firstMoment_lt_top_of_lt_radius w t.toNNReal htR
  have hψ : psi w t.toNNReal ≠ ∞ :=
    ENNReal.div_ne_top hM.ne (Parameter.phi_ne_zero w h0 t.toNNReal)
  symm
  have heq := real_psi_eq_cumulantExpression κ hpos t.toNNReal
    (Real.toNNReal_pos.mpr ht0) hphi.ne hM.ne
  change (((1 + (t ^ 2 * rTransformDeriv κ t - 1) /
    (t * rTransform κ t + 1) : ℝ) : EReal)) = ((boundaryPsi w (ENNReal.ofReal t) : ℝ≥0∞) : EReal)
  simp only [Real.coe_toNNReal _ ht0.le] at heq
  rw [heq]
  simpa [boundaryPsi, ENNReal.ofReal] using EReal.coe_ennreal_toReal hψ


private theorem phi_ne_top_of_summable (w : ℕ → ℝ≥0) (t : ℝ≥0)
    (h : Summable (fun k => (w k : ℝ) * (t : ℝ) ^ k)) : phi w t ≠ ∞ := by
  unfold phi
  simp_rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.2 h

private theorem summable_rTransformDeriv_of_ne_zero (κ : ℕ → ℝ) (t : ℝ)
    (h : rTransformDeriv κ t ≠ 0) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * κ (n + 2) * t ^ n) := by
  by_contra hs
  exact h (tsum_eq_zero_of_not_summable hs)

private theorem summable_series_of_cumulantParameter (κ : ℕ → ℝ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) {ξ : ℝ} (hξ : IsCumulantParameter κ ξ) :
    Summable (fun k : ℕ => (cumulantWeight κ k : ℝ) * ξ ^ k) ∧
      Summable (fun k : ℕ => (k : ℝ) * (cumulantWeight κ k : ℝ) * ξ ^ k) := by
  have ht : 0 < ξ := hξ.1
  have hDne : rTransformDeriv κ ξ ≠ 0 := by
    rw [hξ.2.2]
    positivity
  have hD := summable_rTransformDeriv_of_ne_zero κ ξ hDne
  have hw (k : ℕ) (hk : 1 ≤ k) : (cumulantWeight κ k : ℝ) = κ k := by
    simp [cumulantWeight, Nat.ne_of_gt hk, Real.coe_toNNReal _ (hpos k hk)]
  have hm : Summable (fun k : ℕ => (k : ℝ) * (cumulantWeight κ k : ℝ) * ξ ^ k) := by
    rw [← summable_nat_add_iff 2]
    apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hD.mul_left (2 * ξ ^ 2))
    rw [hw (n + 2) (by omega)]
    have hn : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      ((n + 2 : ℕ) : ℝ) * κ (n + 2) * ξ ^ (n + 2) =
          ((n : ℝ) + 2) * κ (n + 2) * ξ ^ (n + 2) := by push_cast; rfl
      _ ≤ 2 * ξ ^ 2 * (((n : ℝ) + 1) * κ (n + 2) * ξ ^ n) := by
        have hk : 0 ≤ κ (n + 2) := hpos (n + 2) (by omega)
        rw [show ξ ^ (n + 2) = ξ ^ 2 * ξ ^ n by ring]
        have hc : ((n : ℝ) + 2) * κ (n + 2) ≤ 2 * ((n : ℝ) + 1) * κ (n + 2) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hk]
        calc
          ((n : ℝ) + 2) * κ (n + 2) * (ξ ^ 2 * ξ ^ n) =
              (((n : ℝ) + 2) * κ (n + 2) * ξ ^ n) * ξ ^ 2 := by ring
          _ ≤ (2 * ((n : ℝ) + 1) * κ (n + 2) * ξ ^ n) * ξ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc (pow_nonneg ht.le n)) (sq_nonneg ξ)
          _ = 2 * ξ ^ 2 * (((n : ℝ) + 1) * κ (n + 2) * ξ ^ n) := by ring
  have ha : Summable (fun k : ℕ => (cumulantWeight κ k : ℝ) * ξ ^ k) := by
    rw [← summable_nat_add_iff 1]
    apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_nat_add_iff 1).2 hm)
    by_cases hn : n = 0
    · subst n
      simp
    · have hk : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 n
      have hw0 : 0 ≤ (cumulantWeight κ (n + 1) : ℝ) := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (show (cumulantWeight κ (n + 1) : ℝ) ≤ (n + 1 : ℕ) *
          (cumulantWeight κ (n + 1) : ℝ) by nlinarith) (pow_nonneg ht.le (n + 1))
  exact ⟨ha, hm⟩

private theorem phi_toReal_eq_one_add (κ : ℕ → ℝ) (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n)
    (t : ℝ≥0) (hphi : phi (cumulantWeight κ) t ≠ ∞) :
    (phi (cumulantWeight κ) t).toReal = (t : ℝ) * rTransform κ t + 1 := by
  let w := cumulantWeight κ
  let a : ℕ → ℝ := fun k => (w k : ℝ) * (t : ℝ) ^ k
  have ha : HasSum a (phi w t).toReal := by
    simpa only [a, phi, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] using
      hasSum_toReal hphi
  have hshift : (∑' n : ℕ, a (n + 1)) = (t : ℝ) * rTransform κ t := by
    rw [rTransform, ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [a]
    have hw : (w (n + 1) : ℝ) = κ (n + 1) := by
      simp [w, cumulantWeight, Real.coe_toNNReal _ (hpos (n + 1) (by omega))]
    rw [hw]
    ring
  have hsplit := ha.summable.sum_add_tsum_nat_add 1
  rw [← hshift]
  simpa [a, w, cumulantWeight, add_comm] using (hsplit.trans ha.tsum_eq).symm

/-- The tree parameter gives the real cumulant parameter when `ν ≥ 1`. -/
theorem cumulantParameter_of_isParameter (κ : ℕ → ℝ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (hρ : 0 < cumulantRadius κ) (hν : 1 ≤ nu (cumulantWeight κ))
    (ξ : ℝ≥0) (hξ : IsParameter (cumulantWeight κ) ξ) : IsCumulantParameter κ ξ := by
  let w := cumulantWeight κ
  have h0 : 0 < w 0 := by simp [w, cumulantWeight]
  obtain ⟨φpos, φtop, Mtop, hψmin⟩ := Parameter.phi_firstMoment_isParameter w h0 hξ
  have hξpos : 0 < ξ := Parameter.isParameter_pos_of_radius_pos w hξ (radius_cumulantWeight κ ▸ hρ)
  have hcritical : 1 ≤ nu w ∧ 0 < ξ ∧ (ξ : ℝ≥0∞) ≤ radius w ∧ psi w ξ = 1 :=
    hξ.resolve_right (fun h => (not_lt_of_ge hν) h.1)
  have hreal := real_psi_eq_cumulantExpression κ hpos ξ hξpos φtop.ne Mtop.ne
  rw [hcritical.2.2.2] at hreal
  simp only [ENNReal.toReal_one] at hreal
  have hφR : 0 < (phi w ξ).toReal := ENNReal.toReal_pos (Parameter.phi_ne_zero w h0 ξ) φtop.ne
  refine ⟨by exact_mod_cast hξpos, ?_, ?_⟩
  · rw [← radius_cumulantWeight]
    simpa using hcritical.2.2.1
  · have hden : (ξ : ℝ) * rTransform κ ξ + 1 ≠ 0 := by
      rw [← phi_toReal_eq_one_add κ hpos ξ φtop.ne]
      exact hφR.ne'
    field_simp [hden] at hreal
    have ht : (ξ : ℝ) ≠ 0 := by exact_mod_cast hξpos.ne'
    field_simp
    nlinarith

/-- The real cumulant parameter gives the tree parameter when `ν ≥ 1`. -/
theorem isParameter_of_cumulantParameter (κ : ℕ → ℝ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (_hρ : 0 < cumulantRadius κ) (hν : 1 ≤ nu (cumulantWeight κ))
    {ξ : ℝ} (hξ : IsCumulantParameter κ ξ) : IsParameter (cumulantWeight κ) ξ.toNNReal := by
  let w := cumulantWeight κ
  have h0 : 0 < w 0 := by simp [w, cumulantWeight]
  obtain ⟨ha, hm⟩ := summable_series_of_cumulantParameter κ hpos hξ
  have ht : 0 < ξ.toNNReal := Real.toNNReal_pos.mpr hξ.1
  have hφ : phi w ξ.toNNReal ≠ ∞ := by
    apply phi_ne_top_of_summable
    simpa [Real.coe_toNNReal _ hξ.1.le] using ha
  have hM : Parameter.firstMoment w ξ.toNNReal ≠ ∞ := by
    rw [Parameter.firstMoment_ne_top_iff]
    simpa [Real.coe_toNNReal _ hξ.1.le] using hm
  have hreal := real_psi_eq_cumulantExpression κ hpos ξ.toNNReal ht hφ hM
  simp only [Real.coe_toNNReal _ hξ.1.le] at hreal
  have hexpr : (1 + (ξ ^ 2 * rTransformDeriv κ ξ - 1) / (ξ * rTransform κ ξ + 1) : ℝ) = 1 := by
    rw [hξ.2.2]
    have ht2 : ξ ^ 2 * (1 / ξ ^ 2) = 1 := by field_simp [hξ.1.ne']
    rw [ht2]
    simp
  rw [hexpr] at hreal
  have hψ : psi w ξ.toNNReal = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]
    exact hreal.symm
  left
  refine ⟨hν, ht, ?_, hψ⟩
  rw [radius_cumulantWeight]
  simpa [Real.coe_toNNReal _ hξ.1.le, ENNReal.ofReal] using hξ.2.1


private theorem moment_eq_treePartitionFunction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (n : ℕ) (hn : 1 ≤ n) :
    ∫ t, t ^ n ∂μ = (treePartitionFunction (cumulantWeight κ) (n + 1) : ℝ) := by
  rw [moment_eq_partitionFunction μ hμ κ hκ hpos n hn,
    Proposition6.partitionFunction_eq_treePartitionFunction_withUnitLeaf]
  have h0 : cumulantWeight κ 0 = 1 := by simp [cumulantWeight]
  have hwith : BGW.Combinatorics.NonCrossingPartition.withUnitLeaf (cumulantWeight κ) =
      cumulantWeight κ := by
    unfold BGW.Combinatorics.NonCrossingPartition.withUnitLeaf
    rw [← h0, Function.update_eq_self]
  rw [hwith]

private theorem momentFilter_eq_admissible (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) :
    (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0}) = admissible (cumulantWeight κ) := by
  unfold admissible
  apply congrArg (fun s : Set ℕ => atTop ⊓ 𝓟 s)
  ext n
  change (∫ t, t ^ n ∂μ ≠ 0) ↔ 0 < partitionFunction (cumulantWeight κ) n
  cases n with
  | zero =>
      classical
      let P0 : NonCrossingPartition 0 :=
        ⟨Finpartition.empty (Finset (Fin 0)), by simp [IsNonCrossing]⟩
      let _ : Unique (NonCrossingPartition 0) := by
        refine { toInhabited := ⟨P0⟩, uniq := ?_ }
        intro P
        apply Subtype.ext
        apply Finpartition.ext
        rw [(P.1.parts_eq_empty_iff).2 (by ext i; exact Fin.elim0 i)]
        rfl
      have hZ : partitionFunction (cumulantWeight κ) 0 = 1 := by
        unfold partitionFunction
        rw [Fintype.sum_unique]
        change blockWeight (cumulantWeight κ) P0 = 1
        simp [blockWeight, P0]
      simp [hZ]
  | succ n =>
      rw [moment_eq_partitionFunction μ hμ κ hκ hpos (n + 1) (by omega)]
      simp

/-- Theorem 11 transported from trees to the nonzero moments. -/
theorem log_moment_limit_of_isParameter (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (h2 : ∃ k, 2 ≤ k ∧ 0 < cumulantWeight κ k)
    (hρ : 0 < cumulantRadius κ) (ξ : ℝ≥0) (hξ : IsParameter (cumulantWeight κ) ξ) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ t, t ^ n ∂μ))
      (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0})
      (𝓝 (Real.log ((phi (cumulantWeight κ) ξ).toReal / ξ))) := by
  let w := cumulantWeight κ
  have h0 : 0 < w 0 := by simp [w, cumulantWeight]
  have hM := momentFilter_eq_admissible μ hμ κ hκ hpos
  rw [hM]
  have hs : Tendsto (fun n : ℕ => n + 1) (admissible w) (treeAdmissible w) := by
    unfold admissible treeAdmissible
    rw [tendsto_inf]
    constructor
    · exact (tendsto_add_atTop_nat 1).mono_left inf_le_left
    · rw [tendsto_principal]
      apply eventually_inf_principal.2
      filter_upwards [] with n
      intro hn
      have h0eq : w 0 = 1 := by simp [w, cumulantWeight]
      have hwith : BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w = w := by
        unfold BGW.Combinatorics.NonCrossingPartition.withUnitLeaf
        rw [← h0eq, Function.update_eq_self]
      rw [← hwith, ← Proposition6.partitionFunction_eq_treePartitionFunction_withUnitLeaf]
      exact hn
  have hshift := (theorem11 w h0 h2 (radius_cumulantWeight κ ▸ hρ) ξ hξ).comp hs
  have hfactor : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) (admissible w) (𝓝 1) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using hh.mono_left (show admissible w ≤ atTop from inf_le_left)
  have hprod := hfactor.mul hshift
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono inf_le_left] with n hn
  symm
  simp only [Function.comp_apply]
  rw [moment_eq_treePartitionFunction μ hμ κ hκ hpos n hn]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
  ring

private theorem phi_div_eq_cumulantEndpoint (κ : ℕ → ℝ) (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n)
    (ξ : ℝ≥0) (hξ : 0 < ξ) (hphi : phi (cumulantWeight κ) ξ ≠ ∞) :
    (phi (cumulantWeight κ) ξ).toReal / ξ = 1 / (ξ : ℝ) + rTransform κ ξ := by
  rw [phi_toReal_eq_one_add κ hpos ξ hphi]
  have ht : (ξ : ℝ) ≠ 0 := by exact_mod_cast hξ.ne'
  field_simp
  ring


/-- Theorem 13 for compactly supported laws with nonnegative free cumulants. -/
theorem theorem13_proof (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) :
    (∃ᶠ n : ℕ in atTop, ∫ t, t ^ n ∂μ ≠ 0) ∧ ∃ ν : EReal, IsCumulantNu κ ν ∧
      (1 ≤ ν → (∃! ξ : ℝ, IsCumulantParameter κ ξ) ∧
        ∀ ξ : ℝ, IsCumulantParameter κ ξ →
          Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ t, t ^ n ∂μ))
            (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0})
            (𝓝 (Real.log (1 / ξ + rTransform κ ξ)))) ∧
      (ν < 1 → 0 < cumulantRadius κ ∧ cumulantRadius κ < ∞ ∧
        Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ t, t ^ n ∂μ))
          (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0})
          (𝓝 (Real.log (1 / (cumulantRadius κ).toReal +
            rTransform κ (cumulantRadius κ).toReal)))) := by
  let w := cumulantWeight κ
  have h0 : 0 < w 0 := by simp [w, cumulantWeight]
  have h2 : ∃ k, 2 ≤ k ∧ 0 < w k := cumulantWeight_has_branch μ hμ hdirac κ hκ hpos
  have hρ : 0 < cumulantRadius κ := FreeCumulants.cumulantRadius_pos hκ
  have hfreq : ∃ᶠ n : ℕ in atTop, ∫ t, t ^ n ∂μ ≠ 0 := by
    obtain ⟨k, hk, hwk⟩ := h2
    let _ : (admissible w).NeBot :=
      Admissible.admissible_neBot_proof w ⟨k, by omega, hwk⟩
    have ht : ∃ᶠ _ : ℕ in admissible w, True :=
      (frequently_true_iff_neBot (admissible w)).2 inferInstance
    have he : ∀ᶠ n in admissible w, 1 ≤ n ∧ 0 < partitionFunction w n := by
      apply eventually_inf_principal.2
      filter_upwards [eventually_gt_atTop 0] with n hn hZ
      exact ⟨hn, hZ⟩
    have hf := ht.and_eventually he
    exact (hf.mono fun n hn => by
      rw [moment_eq_partitionFunction μ hμ κ hκ hpos n hn.2.1]
      simpa using hn.2.2.ne').filter_mono inf_le_left
  refine ⟨hfreq, ⟨(nu w : ℝ≥0∞), cumulantNu_of_weight κ hpos hρ, ?_, ?_⟩⟩
  · intro hνE
    have hν : 1 ≤ nu w := by exact_mod_cast hνE
    obtain ⟨⟨ξ, hξ, hξu⟩, huniq⟩ := Parameter.existsUnique_isParameter_proof w h0 h2
    have hξreal := cumulantParameter_of_isParameter κ hpos hρ hν ξ hξ
    constructor
    · refine ⟨ξ, hξreal, ?_⟩
      intro y hy
      have hy' := isParameter_of_cumulantParameter κ hpos hρ hν hy
      have heq : y.toNNReal = ξ := hξu y.toNNReal hy'
      simpa [Real.coe_toNNReal _ hy.1.le] using congrArg (fun x : ℝ≥0 => (x : ℝ)) heq
    · intro y hy
      have hy' := isParameter_of_cumulantParameter κ hpos hρ hν hy
      have htpos : 0 < y.toNNReal := Real.toNNReal_pos.mpr hy.1
      have hφ := (Parameter.phi_firstMoment_isParameter w h0 hy').2.1
      have hl := log_moment_limit_of_isParameter μ hμ κ hκ hpos h2 hρ y.toNNReal hy'
      rw [phi_div_eq_cumulantEndpoint κ hpos y.toNNReal htpos hφ.ne] at hl
      simpa [Real.coe_toNNReal _ hy.1.le] using hl
  · intro hνE
    have hν : nu w < 1 := by exact_mod_cast hνE
    obtain ⟨⟨ξ, hξ, _⟩, _⟩ := Parameter.existsUnique_isParameter_proof w h0 h2
    have hξ' : nu w < 1 ∧ (ξ : ℝ≥0∞) = radius w :=
      hξ.resolve_left (fun h => (not_le_of_gt hν) h.1)
    have hρtop : cumulantRadius κ < ∞ := by
      rw [← radius_cumulantWeight, ← hξ'.2]
      exact ENNReal.coe_lt_top
    have hr : (cumulantRadius κ).toReal = (ξ : ℝ) := by
      rw [← radius_cumulantWeight, ← hξ'.2]
      rfl
    refine ⟨hρ, hρtop, ?_⟩
    have hl := log_moment_limit_of_isParameter μ hμ κ hκ hpos h2 hρ ξ hξ
    rw [phi_div_eq_cumulantEndpoint κ hpos ξ
      (Parameter.isParameter_pos_of_radius_pos w hξ (radius_cumulantWeight κ ▸ hρ))
      (Parameter.phi_firstMoment_isParameter w h0 hξ).2.1.ne] at hl
    simpa [hr] using hl

end SimplyGeneratedNoncrossingPartitions.Theorem13
