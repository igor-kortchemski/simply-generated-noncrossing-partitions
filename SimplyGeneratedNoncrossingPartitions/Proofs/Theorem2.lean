/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Results.Theorem13
import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem13
import Mathlib.Probability.Moments.Variance

/-!
# The maximum of the support from the free cumulants (Theorem 2)

For a compactly supported probability measure, not a Dirac mass, with nonnegative free
cumulants, the maximum of its support is expressed through the radius of convergence or the
parameter of the cumulant series. The proof uses the growth of the even moments.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Theorem2

private theorem ae_norm_le_of_compactSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂μ, ‖t‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hμ.isBounded.exists_pos_norm_le
  exact ⟨C, hC.le, (show ∀ᵐ t ∂μ, t ∈ μ.support from μ.support_mem_ae).mono hbound⟩

private theorem integrable_pow_of_compactSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (n : ℕ) : Integrable (fun t : ℝ => t ^ n) μ := by
  obtain ⟨C, hC, hbound⟩ := ae_norm_le_of_compactSupport μ hμ
  apply Integrable.of_bound (by fun_prop) (C ^ n)
  filter_upwards [hbound] with t ht
  simpa only [norm_pow, Real.norm_of_nonneg] using pow_le_pow_left₀ (norm_nonneg t) ht n

private theorem moment_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (n : ℕ) (hn : 1 ≤ n) : 0 ≤ ∫ t, t ^ n ∂μ := by
  rw [Theorem13.moment_eq_partitionFunction μ hμ κ hκ hpos n hn]
  positivity

private theorem eq_dirac_of_ae_eq_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) (h : ∀ᵐ t ∂μ, t = a) : μ = Measure.dirac a := by
  have hmap : μ.map id = μ.map (fun _ => a) := Measure.map_congr h
  simpa using hmap

private theorem greatest_support_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a)
    (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (s : ℝ) (hs : IsGreatest μ.support s) : 0 < s := by
  by_contra hs0
  have hsle : s ≤ 0 := le_of_not_gt hs0
  have hae : ∀ᵐ t ∂μ, t ≤ 0 :=
    (show ∀ᵐ t ∂μ, t ∈ μ.support from μ.support_mem_ae).mono
      fun t ht => (hs.2 ht).trans hsle
  have hm0 : ∫ t, t ∂μ = 0 := le_antisymm (integral_nonpos_of_ae hae)
    (by simpa using moment_nonneg μ hμ κ hκ hpos 1 le_rfl)
  have hnegint : ∫ t, -t ∂μ = 0 := by rw [integral_neg, hm0, neg_zero]
  have hnonneg : 0 ≤ᵐ[μ] fun t : ℝ => -t := hae.mono fun _ ht => neg_nonneg.mpr ht
  have hint : Integrable (fun t : ℝ => -t) μ := by
    obtain ⟨C, _, hC⟩ := ae_norm_le_of_compactSupport μ hμ
    exact Integrable.of_bound (by fun_prop) C (hC.mono fun _ ht => by simpa using ht)
  have hzero : ∀ᵐ t ∂μ, -t = 0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 hnegint
  exact hdirac 0 (eq_dirac_of_ae_eq_const μ 0 (hzero.mono fun _ ht => neg_eq_zero.mp ht))


private theorem odd_moment_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (s : ℝ) (hs : ∀ t ∈ μ.support, t ≤ s) (r : ℝ) (j : ℕ) :
    ∫ t, t ^ (2 * j + 1) ∂μ ≤
      s ^ (2 * j + 1) - (μ (Iic (-r))).toReal * (s ^ (2 * j + 1) + r ^ (2 * j + 1)) := by
  let N := 2 * j + 1
  let q := s ^ N + r ^ N
  let g : ℝ → ℝ := fun t => s ^ N - q * (Iic (-r)).indicator (fun _ => (1 : ℝ)) t
  have hN : Odd N := ⟨j, by omega⟩
  have hi : Integrable ((Iic (-r)).indicator (fun _ : ℝ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Iic
  have hg : Integrable g μ := (integrable_const _).sub (hi.const_mul q)
  have hgi : ∫ t, g t ∂μ = s ^ N - (μ (Iic (-r))).toReal * q := by
    dsimp [g]
    rw [integral_sub (integrable_const _) (hi.const_mul q), integral_const,
      integral_const_mul, integral_indicator_const (1 : ℝ) measurableSet_Iic]
    simp [measureReal_def, mul_comm]
  have hbound : (fun t : ℝ => t ^ N) ≤ᵐ[μ] g := by
    filter_upwards [(show ∀ᵐ t ∂μ, t ∈ μ.support from μ.support_mem_ae)] with t ht
    by_cases htail : t ∈ Iic (-r)
    · have hp : t ^ N ≤ (-r) ^ N := (hN.pow_le_pow).2 htail
      have hneg : (-r) ^ N = -r ^ N := hN.neg_pow r
      simp only [g, indicator_of_mem htail, mul_one]
      change t ^ N ≤ s ^ N - (s ^ N + r ^ N)
      rw [hneg] at hp
      linarith
    · simp only [g, indicator_of_notMem htail, mul_zero, sub_zero]
      exact (hN.pow_le_pow).2 (hs t ht)
  have hm := integral_mono_ae (by simpa [N] using integrable_pow_of_compactSupport μ hμ N)
    hg hbound
  change ∫ t, t ^ (2 * j + 1) ∂μ ≤
    s ^ (2 * j + 1) - (μ (Iic (-r))).toReal * (s ^ (2 * j + 1) + r ^ (2 * j + 1))
  rw [← hgi]
  exact hm

private theorem support_subset_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (s : ℝ) (hs : IsGreatest μ.support s)
    (hspos : 0 < s) : ∀ t ∈ μ.support, -s ≤ t := by
  intro x hx
  by_contra hxs
  let r := (s - x) / 2
  have hr : s < r := by dsimp [r]; linarith
  have hrpos : 0 < r := hspos.trans hr
  have hp : 0 < μ (Iic (-r)) := by
    apply (Measure.mem_support_iff_forall x).1 hx (Iic (-r))
    apply Iic_mem_nhds
    dsimp [r]
    linarith
  have hpR : 0 < (μ (Iic (-r))).toReal :=
    ENNReal.toReal_pos hp.ne' (measure_lt_top _ _).ne
  have hbound (j : ℕ) := odd_moment_bound μ hμ s hs.2 r j
  have hnonneg (j : ℕ) : 0 ≤ ∫ t, t ^ (2 * j + 1) ∂μ :=
    moment_nonneg μ hμ κ hκ hpos (2 * j + 1) (by omega)
  have hpow (j : ℕ) : (μ (Iic (-r))).toReal ≤ (s / r) ^ (2 * j + 1) := by
    have hps : 0 ≤ (μ (Iic (-r))).toReal * s ^ (2 * j + 1) := by positivity
    have hle : (μ (Iic (-r))).toReal * r ^ (2 * j + 1) ≤ s ^ (2 * j + 1) := by
      have hsum := hbound j
      have hm := hnonneg j
      nlinarith
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hrpos _)).2 hle
  have hbase0 : 0 ≤ s / r := div_nonneg hspos.le hrpos.le
  have hbase1 : s / r < 1 := (div_lt_one hrpos).2 hr
  have hexp : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop := by
    apply tendsto_atTop_mono (l := atTop) (f := fun j : ℕ => j)
      (g := fun j : ℕ => 2 * j + 1) (fun j => by omega)
    exact tendsto_id
  have hlim : Tendsto (fun j : ℕ => (s / r) ^ (2 * j + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hbase0 hbase1).comp hexp
  have hev : ∀ᶠ j : ℕ in atTop, (s / r) ^ (2 * j + 1) < (μ (Iic (-r))).toReal :=
    hlim.eventually (gt_mem_nhds hpR)
  obtain ⟨j, hj⟩ := hev.exists
  exact (not_lt_of_ge (hpow j)) hj


private theorem even_moment_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (s : ℝ) (hs : IsGreatest μ.support s)
    (hlower : ∀ t ∈ μ.support, -s ≤ t) (j : ℕ) : ∫ t, t ^ (2 * j) ∂μ ≤ s ^ (2 * j) := by
  have hbound : (fun t : ℝ => t ^ (2 * j)) ≤ᵐ[μ] fun _ => s ^ (2 * j) := by
    filter_upwards [(show ∀ᵐ t ∂μ, t ∈ μ.support from μ.support_mem_ae)] with t ht
    have habs : |t| ≤ s := abs_le.2 ⟨hlower t ht, hs.2 ht⟩
    have hp := pow_le_pow_left₀ (abs_nonneg t) habs (2 * j)
    rwa [← abs_pow, abs_of_nonneg ((even_two_mul j).pow_nonneg t)] at hp
  simpa using integral_mono_ae (integrable_pow_of_compactSupport μ hμ (2 * j))
    (integrable_const _) hbound

private theorem even_moment_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (μ (Ioi a)).toReal * a ^ (2 * j) ≤ ∫ t, t ^ (2 * j) ∂μ := by
  let N := 2 * j
  let g : ℝ → ℝ := fun t => a ^ N * (Ioi a).indicator (fun _ => (1 : ℝ)) t
  have hi : Integrable ((Ioi a).indicator (fun _ : ℝ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Ioi
  have hg : Integrable g μ := hi.const_mul (a ^ N)
  have hgi : ∫ t, g t ∂μ = (μ (Ioi a)).toReal * a ^ N := by
    dsimp [g]
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) measurableSet_Ioi]
    simp [measureReal_def, mul_comm]
  have hbound : g ≤ᵐ[μ] fun t : ℝ => t ^ N := by
    apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ Ioi a
    · simp only [g, indicator_of_mem ht, mul_one]
      exact pow_le_pow_left₀ ha.le ht.le N
    · simp only [g, indicator_of_notMem ht, mul_zero]
      exact (even_two_mul j).pow_nonneg t
  rw [← hgi]
  exact integral_mono_ae hg (by simpa [N] using integrable_pow_of_compactSupport μ hμ N) hbound

private theorem even_moment_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (s : ℝ) (hs : IsGreatest μ.support s)
    {a : ℝ} (ha : 0 < a) (has : a < s) (j : ℕ) : 0 < ∫ t, t ^ (2 * j) ∂μ := by
  have hp : 0 < μ (Ioi a) :=
    (Measure.mem_support_iff_forall s).1 hs.1 (Ioi a) (Ioi_mem_nhds has)
  have hpR : 0 < (μ (Ioi a)).toReal :=
    ENNReal.toReal_pos hp.ne' (measure_lt_top _ _).ne
  exact lt_of_lt_of_le (by positivity) (even_moment_lower μ hμ ha j)


/-- The even moments detect the greatest point of the support of a law with nonnegative
moments and non-Dirac compactly supported free cumulants. -/
theorem evenMoments_log_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a)
    (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (s : ℝ) (hs : IsGreatest μ.support s) :
    Tendsto (fun j : ℕ => 1 / (2 * (j : ℝ)) * Real.log (∫ t, t ^ (2 * j) ∂μ))
      atTop (𝓝 (Real.log s)) := by
  have hspos := greatest_support_pos μ hμ hdirac κ hκ hpos s hs
  have hlower := support_subset_Icc μ hμ κ hκ hpos s hs hspos
  have hupper (j : ℕ) (hj : 0 < j) :
      1 / (2 * (j : ℝ)) * Real.log (∫ t, t ^ (2 * j) ∂μ) ≤ Real.log s := by
    have hm := even_moment_pos μ hμ s hs (show 0 < s / 2 by positivity)
      (show s / 2 < s by linarith) j
    have hlog := Real.log_le_log hm (even_moment_upper μ hμ s hs hlower j)
    rw [Real.log_pow] at hlog
    have hN : 0 < 2 * (j : ℝ) := by positivity
    simp only [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hN).2
    convert hlog using 1
    push_cast
    ring
  have hlog_lower {a : ℝ} (ha : 0 < a) (has : a < s) (j : ℕ) (hj : 0 < j) :
      Real.log a + Real.log (μ (Ioi a)).toReal / (2 * (j : ℝ)) ≤
        1 / (2 * (j : ℝ)) * Real.log (∫ t, t ^ (2 * j) ∂μ) := by
    have hp : 0 < μ (Ioi a) :=
      (Measure.mem_support_iff_forall s).1 hs.1 (Ioi a) (Ioi_mem_nhds has)
    have hpR : 0 < (μ (Ioi a)).toReal :=
      ENNReal.toReal_pos hp.ne' (measure_lt_top _ _).ne
    have hlog := Real.log_le_log (show 0 < (μ (Ioi a)).toReal * a ^ (2 * j) by positivity)
      (even_moment_lower μ hμ ha j)
    rw [Real.log_mul hpR.ne' (pow_ne_zero _ ha.ne'), Real.log_pow] at hlog
    push_cast at hlog
    have hN : 0 < 2 * (j : ℝ) := by positivity
    calc
      Real.log a + Real.log (μ (Ioi a)).toReal / (2 * (j : ℝ)) =
          (Real.log (μ (Ioi a)).toReal + (2 * (j : ℝ)) * Real.log a) /
            (2 * (j : ℝ)) := by field_simp; ring
      _ ≤ Real.log (∫ t, t ^ (2 * j) ∂μ) / (2 * (j : ℝ)) := by
        exact div_le_div_of_nonneg_right hlog hN.le
      _ = 1 / (2 * (j : ℝ)) * Real.log (∫ t, t ^ (2 * j) ∂μ) := by ring
  apply tendsto_order.2
  constructor
  · intro b hb
    have hexp : Real.exp b < s := (Real.lt_log_iff_exp_lt hspos).1 hb
    let a := (Real.exp b + s) / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have has : a < s := by dsimp [a]; linarith
    have hba : b < Real.log a := (Real.lt_log_iff_exp_lt ha).2 (by dsimp [a]; linarith)
    have hl0 : Tendsto (fun j : ℕ => (Real.log (μ (Ioi a)).toReal / 2) / (j : ℝ))
        atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have hl : Tendsto (fun j : ℕ => Real.log a + (Real.log (μ (Ioi a)).toReal / 2) /
        (j : ℝ)) atTop (𝓝 (Real.log a)) := by
      simpa using tendsto_const_nhds.add hl0
    have hl' : Tendsto (fun j : ℕ => Real.log a + Real.log (μ (Ioi a)).toReal /
        (2 * (j : ℝ))) atTop (𝓝 (Real.log a)) := by
      convert hl using 1
      simp [div_div]
    filter_upwards [hl'.eventually (lt_mem_nhds hba), eventually_gt_atTop 0] with j hbj hj
    exact hbj.trans_le (hlog_lower ha has j hj)
  · intro q hq
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact (hupper j hj).trans_lt hq


private theorem log_s_eq_of_log_moment_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a)
    (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (s : ℝ) (hs : IsGreatest μ.support s) (L : ℝ)
    (hlim : Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ t, t ^ n ∂μ))
      (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0}) (𝓝 L)) : Real.log s = L := by
  have hspos := greatest_support_pos μ hμ hdirac κ hκ hpos s hs
  have he : Tendsto (fun j : ℕ => 2 * j) atTop
      (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0}) := by
    rw [tendsto_inf]
    constructor
    · apply tendsto_atTop_mono (l := atTop) (f := fun j : ℕ => j)
        (g := fun j : ℕ => 2 * j) (fun j => by omega)
      exact tendsto_id
    · rw [tendsto_principal]
      apply Filter.Eventually.of_forall
      intro j
      exact (even_moment_pos μ hμ s hs (show 0 < s / 2 by positivity)
        (show s / 2 < s by linarith) j).ne'
  have hc := hlim.comp he
  have hc' : Tendsto (fun j : ℕ => 1 / (2 * (j : ℝ)) * Real.log (∫ t, t ^ (2 * j) ∂μ))
      atTop (𝓝 L) := by
    convert hc using 1
    simp [Function.comp_def]
  exact tendsto_nhds_unique (evenMoments_log_limit μ hμ hdirac κ hκ hpos s hs) hc'

private theorem one_div_add_rTransform_pos (κ : ℕ → ℝ) (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n)
    {ξ : ℝ} (hξ : 0 < ξ) : 0 < 1 / ξ + rTransform κ ξ := by
  apply add_pos_of_pos_of_nonneg (one_div_pos.mpr hξ)
  apply tsum_nonneg
  intro n
  exact mul_nonneg (hpos (n + 1) (by omega)) (pow_nonneg hξ.le n)

/-- Theorem 2 for compactly supported laws with nonnegative free cumulants. -/
theorem theorem2_proof (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (s : ℝ) (hs : IsGreatest μ.support s) :
    ∃ ν : EReal, IsCumulantNu κ ν ∧
      (1 ≤ ν → (∃! ξ : ℝ, IsCumulantParameter κ ξ) ∧
        ∀ ξ : ℝ, IsCumulantParameter κ ξ → s = 1 / ξ + rTransform κ ξ) ∧
      (ν < 1 → 0 < cumulantRadius κ ∧ cumulantRadius κ < ∞ ∧
        s = 1 / (cumulantRadius κ).toReal + rTransform κ (cumulantRadius κ).toReal) := by
  obtain ⟨_, ν, hν, hge, hlt⟩ := theorem13 μ hμ hdirac κ hκ hpos
  have hspos := greatest_support_pos μ hμ hdirac κ hκ hpos s hs
  refine ⟨ν, hν, ?_, ?_⟩
  · intro h1
    have h := hge h1
    refine ⟨h.1, ?_⟩
    intro ξ hξ
    have heq := log_s_eq_of_log_moment_limit μ hμ hdirac κ hκ hpos s hs
      (Real.log (1 / ξ + rTransform κ ξ)) (h.2 ξ hξ)
    exact Real.log_injOn_pos hspos (one_div_add_rTransform_pos κ hpos hξ.1) heq
  · intro h1
    have h := hlt h1
    refine ⟨h.1, h.2.1, ?_⟩
    have heq := log_s_eq_of_log_moment_limit μ hμ hdirac κ hκ hpos s hs
      (Real.log (1 / (cumulantRadius κ).toReal + rTransform κ (cumulantRadius κ).toReal)) h.2.2
    apply Real.log_injOn_pos hspos _ heq
    exact one_div_add_rTransform_pos κ hpos (ENNReal.toReal_pos h.1.ne' h.2.1.ne)

end SimplyGeneratedNoncrossingPartitions.Theorem2
