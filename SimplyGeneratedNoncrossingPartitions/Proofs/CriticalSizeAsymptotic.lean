/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.StableDomainBridge
import BGW.StableTrees.Attraction.SizeProbability
import BGW.StableTrees.BrownianIdentification

/-! # Finite-variance asymptotics of conditioned tree sizes -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.CriticalSizeAsymptotic

open ConditionedTreeTransport StableDomainBridge

private def sizeFilter (d : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {N : ℕ | d ∣ N - 1}

private theorem lattice_dvd_integer {d N : ℕ} (hN : 1 ≤ N) :
    (d : ℤ) ∣ (N : ℤ) - 1 ↔ d ∣ N - 1 := by
  have hsub : (((N - 1 : ℕ) : ℤ)) = (N : ℤ) - 1 := Int.natCast_sub hN
  rw [← hsub]
  exact_mod_cast Iff.rfl

private theorem sizeReal_eq_treePartitionFunction (μ : PMF ℕ) (N : ℕ) :
    (BGW.LocallyFinite.bienaymeLaw μ.toMeasure).real
        (BGW.LocallyFinite.sizeEvent N) =
      (treePartitionFunction (pmfWeight μ) N : ℝ) := by
  rw [Measure.real, sizeMass_eq_treePartitionFunction]
  rfl

private theorem rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem stableDensity_two_zero :
    BGW.StableTrees.Scalar.stableDensity 2 0 = 1 / (2 * Real.sqrt Real.pi) := by
  have hs : Real.sqrt (2 * Real.pi * (2 : ℝ≥0)) = 2 * Real.sqrt Real.pi := by
    norm_num only [NNReal.coe_ofNat]
    rw [show 2 * Real.pi * 2 = 2 ^ 2 * Real.pi by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  rw [BGW.StableTrees.BrownianIdentification.stableDensity_two]
  unfold ProbabilityTheory.gaussianPDFReal
  rw [hs]
  norm_num

private theorem variance_sqrt_pos {μ : PMF ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) : 0 < Real.sqrt (criticalVariance μ) := by
  have hdom := finiteVariance_stableDomain hc hne hv
  have hp := hdom.pos 1 le_rfl
  simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hp
  exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mp hp

private theorem raw_size_tendsto {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (hdom : BGW.StableTrees.StableDomain μ α a) {d : ℕ}
    (hd : BGW.StableTrees.Scalar.latticeSpan μ = d) :
    Tendsto (fun N : ℕ => (N : ℝ) * a N *
      (treePartitionFunction (pmfWeight μ) N : ℝ)) (sizeFilter d)
      (𝓝 (d * BGW.StableTrees.Scalar.stableDensity α 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := BGW.StableTrees.Attraction.sizeProb_lattice_asymp hdom
    (show 0 < ε / 2 by positivity)
  filter_upwards [(eventually_ge_atTop (max N 1)).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self _ : {N : ℕ | d ∣ N - 1} ∈ 𝓟 {N : ℕ | d ∣ N - 1})]
    with n hn hnd
  have hnd' : BGW.StableTrees.Scalar.latticeSpan μ ∣ n - 1 := by rwa [hd]
  have hval := hN n (le_trans (le_max_left N 1) hn)
    ((lattice_dvd_integer (le_trans (le_max_right N 1) hn)).mpr hnd')
  rw [← sizeReal_eq_treePartitionFunction, ← hd, Real.dist_eq]
  exact hval.trans_lt (half_lt_self hε)

/-- The scaled finite-variance tree partition function converges on the admissible lattice. -/
theorem finiteVariance_size_tendsto {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (3 / 2 : ℝ) *
      (treePartitionFunction (fun k => (μ k).toNNReal) N : ℝ))
      (atTop ⊓ 𝓟 {N : ℕ | BGW.StableTrees.Scalar.latticeSpan μ ∣ N - 1})
      (𝓝 (BGW.StableTrees.Scalar.latticeSpan μ /
        Real.sqrt (2 * Real.pi * criticalVariance μ))) := by
  let d := BGW.StableTrees.Scalar.latticeSpan μ
  let v := criticalVariance μ
  let s := Real.sqrt v / Real.sqrt 2
  have hv0 : 0 < Real.sqrt v := variance_sqrt_pos hc hne hv
  have hs : 0 < s := div_pos hv0 (Real.sqrt_pos.2 (by norm_num))
  have hd : 0 < d := BGW.StableTrees.Scalar.latticeSpan_pos (critical_bgw hc) hne
  have hdom := finiteVariance_stableDomain hc hne hv
  have hraw := raw_size_tendsto hdom (d := d) rfl
  have hmul := hraw.const_mul s⁻¹
  have hlim : s⁻¹ * (d * BGW.StableTrees.Scalar.stableDensity 2 0) =
      d / Real.sqrt (2 * Real.pi * v) := by
    rw [stableDensity_two_zero]
    dsimp [s]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hprod : Real.sqrt (2 * Real.pi * v) =
        Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt v := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ))]
    rw [hprod]
    field_simp [hs2, hspi, hv0.ne']
    exact Real.sq_sqrt (by norm_num)
  rw [hlim] at hmul
  apply hmul.congr'
  filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rpow_three_halves hn0]
  change s⁻¹ * ((n : ℝ) * (s * Real.sqrt n) *
    (treePartitionFunction (fun k => (μ k).toNNReal) n : ℝ)) =
      ((n : ℝ) * Real.sqrt n) * (treePartitionFunction (fun k => (μ k).toNNReal) n : ℝ)
  field_simp [hs.ne']

/-- Finite-variance tree partition functions have the Gaussian lattice asymptotic. -/
theorem finiteVariance_size_asymptotic {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) (d : ℕ)
    (hd : BGW.StableTrees.Scalar.latticeSpan μ = d) :
    Asymptotics.IsEquivalent (atTop ⊓ 𝓟 {N : ℕ | d ∣ N - 1})
      (fun N : ℕ => (treePartitionFunction (fun k => (μ k).toNNReal) N : ℝ))
      (fun N : ℕ => d / Real.sqrt (2 * Real.pi * criticalVariance μ) *
        (N : ℝ) ^ (-(3 / 2) : ℝ)) := by
  subst d
  let C : ℝ := BGW.StableTrees.Scalar.latticeSpan μ /
    Real.sqrt (2 * Real.pi * criticalVariance μ)
  have hv0 := variance_sqrt_pos hc hne hv
  have hd := BGW.StableTrees.Scalar.latticeSpan_pos (critical_bgw hc) hne
  have hvpos : 0 < criticalVariance μ := Real.sqrt_pos.mp hv0
  have hden : 0 < Real.sqrt (2 * Real.pi * criticalVariance μ) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) hvpos)
  have hC : 0 < C := div_pos (by exact_mod_cast hd) hden
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hscaled := (finiteVariance_size_tendsto hc hne hv).const_mul C⁻¹
  have hlim : C⁻¹ * C = 1 := inv_mul_cancel₀ hC.ne'
  rw [hlim] at hscaled
  apply hscaled.congr'
  filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp [C] at *
  rw [Real.rpow_neg hn0.le]
  field_simp [hC.ne', (Real.rpow_pos_of_pos hn0 (3 / 2 : ℝ)).ne']

/-- The lattice span is characterized by divisibility of the nonzero support points. -/
theorem latticeSpan_dvd_iff {μ : PMF ℕ} (hμ0 : μ 0 ≠ 0) (e : ℕ) :
    e ∣ BGW.StableTrees.Scalar.latticeSpan μ ↔ ∀ k, μ k ≠ 0 → e ∣ k := by
  constructor
  · intro he k hk
    have hdZ := BGW.StableTrees.Scalar.latticeSpan_dvd μ hk hμ0
    have hdZ' : (BGW.StableTrees.Scalar.latticeSpan μ : ℤ) ∣ (k : ℤ) := by
      simpa using hdZ
    have hd : BGW.StableTrees.Scalar.latticeSpan μ ∣ k := by exact_mod_cast hdZ'
    exact dvd_trans he hd
  · intro he
    have hle : Ideal.span (BGW.StableTrees.Scalar.supportDiffs μ) ≤
        Ideal.span {(e : ℤ)} := by
      rw [Ideal.span_le]
      rintro m ⟨i, j, hi, hj, rfl⟩
      apply Ideal.mem_span_singleton.mpr
      have hi' : (e : ℤ) ∣ (i : ℤ) := by exact_mod_cast he i hi
      have hj' : (e : ℤ) ∣ (j : ℤ) := by exact_mod_cast he j hj
      exact dvd_sub hi' hj'
    have hspanZ : (e : ℤ) ∣ (BGW.StableTrees.Scalar.latticeSpan μ : ℤ) :=
      Ideal.mem_span_singleton.mp (hle (BGW.StableTrees.Scalar.latticeSpan_mem_span μ))
    exact_mod_cast hspanZ

end SimplyGeneratedNoncrossingPartitions.CriticalSizeAsymptotic
