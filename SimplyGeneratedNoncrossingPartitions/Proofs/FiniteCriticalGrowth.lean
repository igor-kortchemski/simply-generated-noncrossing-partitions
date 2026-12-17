/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport
public import SimplyGeneratedNoncrossingPartitions.Proofs.Parameter
import SimplyGeneratedNoncrossingPartitions.Proofs.StableDomainBridge
import BGW.StableTrees.Attraction.SizeProbability

/-! # Logarithmic growth for finite critical weights -/

@[expose] public section

open Filter MeasureTheory Set BGW
open scoped NNReal ENNReal Topology

namespace SimplyGeneratedNoncrossingPartitions.FiniteCriticalGrowth

open ConditionedTreeTransport Parameter

private theorem finiteSum_ne_top {w : ℕ → ℝ≥0} (hw : (Function.support w).Finite)
    (f : ℕ → ℝ≥0∞) (hf : ∀ k, f k ≠ ∞) (hz : ∀ k, w k = 0 → f k = 0) :
    ∑' k, f k ≠ ∞ := by
  classical
  rw [tsum_eq_sum (s := hw.toFinset)]
  · exact ENNReal.sum_ne_top.2 fun k _ => hf k
  · intro k hk
    exact hz k (by simpa [Function.mem_support] using hk)

/-- The generating series of a finitely supported weight is finite at every finite point. -/
theorem finiteSupport_phi_ne_top (w : ℕ → ℝ≥0) (hw : (Function.support w).Finite)
    (x : ℝ≥0) : phi w x ≠ ∞ :=
  finiteSum_ne_top hw _ (fun k => ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (fun k hk => by simp [hk])

/-- The first moment series of a finitely supported weight is finite at every finite point. -/
theorem finiteSupport_firstMoment_ne_top (w : ℕ → ℝ≥0)
    (hw : (Function.support w).Finite) (x : ℝ≥0) : firstMoment w x ≠ ∞ :=
  finiteSum_ne_top hw _ (fun k => ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (fun k hk => by simp [hk])

/-- The normalized tilt has the same positive degrees when the tilting point is positive. -/
theorem tilt_atom_ne_zero_iff (w : ℕ → ℝ≥0) (x : ℝ≥0) (h0 : 0 < w 0)
    (hx : 0 < x) (hφ : phi w x ≠ ∞) (k : ℕ) :
    equivalentLawPMF w x h0 hφ k ≠ 0 ↔ 0 < w k := by
  change (w k : ℝ≥0∞) * (x : ℝ≥0∞) ^ k / phi w x ≠ 0 ↔ _
  rw [ENNReal.div_eq_inv_mul, mul_ne_zero_iff, mul_ne_zero_iff, ENNReal.inv_ne_zero]
  simp [hφ, hx.ne', pos_iff_ne_zero]

/-- At positive sizes, the normalized tilt gives the exact exponential factor of the weights. -/
theorem partition_eq_tilt (w : ℕ → ℝ≥0) (x : ℝ≥0) (h0 : 0 < w 0)
    (hx : 0 < x) (hφ : phi w x ≠ ∞) {n : ℕ} (hn : 0 < n) :
    (treePartitionFunction w n : ℝ) =
      (x : ℝ) * ((phi w x).toReal / x) ^ n *
        (treePartitionFunction (pmfWeight (equivalentLawPMF w x h0 hφ)) n : ℝ) := by
  have hp : (phi w x).toReal ≠ 0 := (ENNReal.toReal_pos (phi_ne_zero w h0 x) hφ).ne'
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have ht : pmfWeight (equivalentLawPMF w x h0 hφ) =
      fun k => (phi w x).toNNReal⁻¹ * x ^ k * w k := by
    funext k
    apply NNReal.eq
    change (equivalentLawPMF w x h0 hφ k).toReal = _
    rw [equivalentLawPMF_toReal]
    simp only [equivalentLaw, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow,
      ENNReal.coe_toNNReal_eq_toReal]
    ring
  rw [ht, treePartitionFunction_tilt]
  push_cast
  rw [div_pow, inv_pow, show (x : ℝ) ^ n = (x : ℝ) ^ (n - 1) * x by
    nth_rw 1 [← Nat.sub_add_cancel hn]
    rw [pow_succ]]
  field_simp

/-- A tree partition function with offspring probability weights is at most one. -/
theorem pmf_partition_le_one (μ : PMF ℕ) (n : ℕ) :
    (treePartitionFunction (pmfWeight μ) n : ℝ) ≤ 1 := by
  have h := measure_mono (μ := BGW.LocallyFinite.bienaymeLaw μ.toMeasure)
    (Set.subset_univ (BGW.LocallyFinite.sizeEvent n))
  rw [measure_univ, sizeMass_eq_treePartitionFunction] at h
  exact_mod_cast h

private theorem partition_polynomial_lower {μ : PMF ℕ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) (hm : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞)
    (d : ℕ) (hd : ∀ e : ℕ, e ∣ d ↔ ∀ k, μ k ≠ 0 → e ∣ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n | d ∣ n - 1},
        c / ((n : ℝ) * Real.sqrt n) ≤ treePartitionFunction (pmfWeight μ) n := by
  let a := Real.sqrt (criticalVariance μ) / Real.sqrt 2
  have hs : StableTrees.StableDomain μ 2 (fun n => a * Real.sqrt n) :=
    StableDomainBridge.finiteVariance_stableDomain hc hne hm
  have ha : 0 < a := by simpa using hs.pos 1 le_rfl
  let D := StableTrees.Scalar.latticeSpan μ
  have hD : 0 < D := StableTrees.Scalar.latticeSpan_pos hs.critical hne
  have hDd : D ∣ d := (hd D).2 fun k hk =>
    by exact_mod_cast StableTrees.Scalar.latticeSpan_dvd_of_ne_zero hs.critical hne hk
  let b := (D : ℝ) * StableTrees.Scalar.stableDensity 2 0
  have hb : 0 < b := mul_pos (by exact_mod_cast hD)
    (StableTrees.Scalar.stableDensity_zero_pos hs.alpha_mem)
  obtain ⟨N, hN⟩ := StableTrees.Attraction.sizeProb_lattice_asymp hs (show 0 < b / 2 by positivity)
  refine ⟨b / (2 * a), by positivity, ?_⟩
  filter_upwards [eventually_atTop.2 ⟨max N 1, fun _ h => h⟩ |>.filter_mono inf_le_left,
    (show ∀ᶠ n : ℕ in 𝓟 {n | d ∣ n - 1}, d ∣ n - 1 from eventually_mem_principal _).filter_mono
      inf_le_right] with n hn hnd
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hdvd : (D : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hDd.trans hnd
  rw [Int.natCast_sub hn1, Nat.cast_one] at hdvd
  have h := hN n ((le_max_left N 1).trans hn) hdvd
  rw [measureReal_def, sizeMass_eq_treePartitionFunction, ENNReal.coe_toReal] at h
  have hl := (abs_le.mp h).1
  apply (div_le_iff₀ (mul_pos hn' (Real.sqrt_pos.2 hn'))).2
  apply (div_le_iff₀ (show 0 < 2 * a by positivity)).2
  dsimp [b, D] at hl ⊢
  linarith only [hl]

private theorem tilted_log_growth {μ : PMF ℕ} {d : ℕ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n | d ∣ n - 1},
      c / ((n : ℝ) * Real.sqrt n) ≤ treePartitionFunction (pmfWeight μ) n) :
    Tendsto (fun n : ℕ => Real.log (treePartitionFunction (pmfWeight μ) n) / (n : ℝ))
      (atTop ⊓ 𝓟 {n | d ∣ n - 1}) (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := h
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).sub
    (hlog.const_mul (3 / 2 : ℝ))
  have hf : atTop ⊓ 𝓟 {n : ℕ | d ∣ n - 1} ≤ atTop := inf_le_left
  rw [mul_zero, sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.mono_left hf) tendsto_const_nhds
  · filter_upwards [h, (eventually_gt_atTop 0).filter_mono inf_le_left] with n hn hn0
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hs := Real.sqrt_pos.2 hn'
    have hpos : 0 < c / ((n : ℝ) * Real.sqrt n) := by positivity
    have hlogle := Real.log_le_log hpos hn
    rw [Real.log_div hc.ne' (mul_ne_zero hn'.ne' hs.ne'),
      Real.log_mul hn'.ne' hs.ne', Real.log_sqrt hn'.le] at hlogle
    apply (le_div_iff₀ hn').2
    field_simp
    linarith
  · exact Eventually.of_forall fun n => div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (by positivity) (pmf_partition_le_one μ n)) (by positivity)

/-- Finite weights at a critical tilt have the stated exponential growth along their lattice,
and all sufficiently large lattice sizes have positive total weight. -/
theorem finiteSupport_treeGrowth (v : ℕ → ℝ≥0) (hv0 : 0 < v 0)
    (hv2 : ∃ k, 2 ≤ k ∧ 0 < v k) (hfin : (Function.support v).Finite)
    (x : ℝ≥0) (hx : 0 < x) (hcrit : psi v x = 1) (d : ℕ)
    (hd : ∀ e : ℕ, e ∣ d ↔ ∀ k, 0 < v k → e ∣ k) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (treePartitionFunction v n))
      (atTop ⊓ 𝓟 {n | d ∣ n - 1}) (𝓝 (Real.log ((phi v x).toReal / x))) ∧
    ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n | d ∣ n - 1}, 0 < treePartitionFunction v n := by
  let hφ := finiteSupport_phi_ne_top v hfin x
  let μ := equivalentLawPMF v x hv0 hφ
  have hs (k : ℕ) : μ k ≠ 0 ↔ 0 < v k := tilt_atom_ne_zero_iff v x hv0 hx hφ k
  have hc : IsCritical μ := by
    rw [IsCritical]
    change (∑' k : ℕ, (k : ℝ≥0∞) * ((v k : ℝ≥0∞) * (x : ℝ≥0∞) ^ k / phi v x)) = 1
    simp_rw [div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right]
    exact hcrit
  have hne : μ 1 ≠ 1 := by
    intro h
    obtain ⟨k, hk, hvk⟩ := hv2
    have hz : k ∈ μ.support := (hs k).2 hvk
    rw [(μ.apply_eq_one_iff 1).1 h, Set.mem_singleton_iff] at hz
    omega
  have hm : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞ := lt_top_iff_ne_top.2
    (finiteSum_ne_top hfin _ (fun k => ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (μ.apply_ne_top k)) (fun k hk => by
        have hμ : μ k = 0 := not_not.mp (by simp [hs, hk])
        simp [hμ]))
  have h := partition_polynomial_lower hc hne hm d (fun e => by simpa only [hs] using hd e)
  have hlog := tilted_log_growth h
  obtain ⟨c, hc, hlow⟩ := h
  have hpos : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n | d ∣ n - 1},
      0 < (treePartitionFunction (pmfWeight μ) n : ℝ) := by
    filter_upwards [hlow, (eventually_gt_atTop 0).filter_mono inf_le_left] with n hn hn0
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    exact lt_of_lt_of_le (div_pos hc (mul_pos hn' (Real.sqrt_pos.2 hn'))) hn
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hp : 0 < (phi v x).toReal / (x : ℝ) :=
    div_pos (ENNReal.toReal_pos (phi_ne_zero v hv0 x) hφ) hx'
  refine ⟨?_, ?_⟩
  · have ht := ((tendsto_const_div_atTop_nhds_zero_nat (Real.log x)).mono_left
      (show atTop ⊓ 𝓟 {n : ℕ | d ∣ n - 1} ≤ atTop from inf_le_left)).add
        (tendsto_const_nhds (x := Real.log ((phi v x).toReal / x))) |>.add hlog
    simp only [zero_add, add_zero] at ht
    apply ht.congr'
    filter_upwards [hpos, (eventually_gt_atTop 0).filter_mono inf_le_left] with n hn hn0
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [partition_eq_tilt v x hv0 hx hφ hn0, Real.log_mul
      (mul_ne_zero hx'.ne' (pow_ne_zero _ hp.ne')) hn.ne',
      Real.log_mul hx'.ne' (pow_ne_zero _ hp.ne'), Real.log_pow]
    field_simp
  · filter_upwards [hpos, (eventually_gt_atTop 0).filter_mono inf_le_left] with n hn hn0
    have hZ := partition_eq_tilt v x hv0 hx hφ hn0
    have hpos' : 0 < (treePartitionFunction v n : ℝ) := by
      rw [hZ]
      exact mul_pos (mul_pos hx' (pow_pos hp _)) hn
    exact_mod_cast hpos'

end SimplyGeneratedNoncrossingPartitions.FiniteCriticalGrowth
