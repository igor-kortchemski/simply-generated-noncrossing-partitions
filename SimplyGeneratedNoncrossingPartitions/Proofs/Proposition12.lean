/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.ConstrainedTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.CriticalSizeAsymptotic
import SimplyGeneratedNoncrossingPartitions.Proofs.StableDomainBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic number of partitions with prescribed block sizes (Proposition 12)

The number of non-crossing partitions of `[n]` with block sizes in `A` is asymptotically
`d (Φ(ξ_A) / (2π Φ''(ξ_A)))^{1/2} (Φ(ξ_A) / ξ_A)^{n+1} n^{-3/2}` along the multiples of
`d = gcd(A)`, as a consequence of the asymptotics for critical lattice sizes.
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Proposition12

open ConditionedTreeTransport ConstrainedTransport PartitionTransport
open BGW.Combinatorics.NonCrossingPartition
open CriticalSizeAsymptotic StableDomainBridge

private def sizeFilter (d : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | d ∣ n}

private theorem tendsto_succ_sizeFilter (d : ℕ) :
    Tendsto (fun n : ℕ => n + 1) (sizeFilter d)
      (atTop ⊓ 𝓟 {N : ℕ | d ∣ N - 1}) := by
  rw [tendsto_inf]
  constructor
  · exact (tendsto_add_atTop_nat 1).mono_left inf_le_left
  · rw [tendsto_principal]
    apply mem_inf_of_right
    convert (mem_principal_self _ : {n : ℕ | d ∣ n} ∈ 𝓟 {n : ℕ | d ∣ n}) using 1
    ext n
    simp

private theorem denominator_pos (A : Set ℕ) {ξ : ℝ} (hξ : IsConstrainedParameter A ξ) :
    0 < 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k := by
  have hsum : 0 ≤ ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k :=
    tsum_nonneg fun k => Set.indicator_nonneg (fun _ _ => pow_nonneg hξ.1.le _) _
  linarith

private theorem variance_sqrt_pos {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) : 0 < Real.sqrt (criticalVariance μ) := by
  have hdom := finiteVariance_stableDomain hc hne hv
  have hp := hdom.pos 1 le_rfl
  simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hp
  exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mp hp

private theorem criticalVariance_constrainedLaw (A : Set ℕ) {ξ Φ Φ₂ : ℝ}
    (_hξ : IsConstrainedParameter A ξ) (μ : PMF ℕ) (hc : IsCritical μ)
    (hv : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞)
    (hμ : ∀ k, (μ k).toReal = constrainedLaw A ξ k)
    (hΦ : Φ = 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k)
    (hΦ₂ : Φ₂ = ∑' k : ℕ, A.indicator (fun k : ℕ =>
      (k : ℝ) * (k - 1) * ξ ^ (k - 2)) k) :
    criticalVariance μ = ξ ^ 2 * Φ₂ / Φ := by
  have hmass_summable : Summable (constrainedLaw A ξ) := by
    have hs := ENNReal.summable_toReal μ.tsum_coe_ne_top
    exact hs.congr (fun k => hμ k)
  have hmass : ∑' k : ℕ, constrainedLaw A ξ k = 1 := by
    have hs := congrArg ENNReal.toReal μ.tsum_coe
    rw [ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top μ k)] at hs
    simpa only [hμ, ENNReal.toReal_one] using hs
  have hfirst_ne : ∑' k : ℕ, (k : ℝ≥0∞) * μ k ≠ ∞ := by rw [hc]; exact ENNReal.one_ne_top
  have hfirst_summable : Summable (fun k : ℕ => (k : ℝ) * constrainedLaw A ξ k) := by
    have hs := ENNReal.summable_toReal hfirst_ne
    exact hs.congr (fun k => by simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, hμ])
  have hfirst : ∑' k : ℕ, (k : ℝ) * constrainedLaw A ξ k = 1 := by
    have hs := congrArg ENNReal.toReal hc
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
      (PMF.apply_ne_top μ k))] at hs
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, hμ, ENNReal.toReal_one] using hs
  have hsecond_summable : Summable (fun k : ℕ => (k : ℝ) ^ 2 * constrainedLaw A ξ k) := by
    have hs := ENNReal.summable_toReal (ne_of_lt hv)
    exact hs.congr (fun k => by simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, hμ])
  have hcenter_summable : Summable (fun k : ℕ =>
      ((k : ℝ) - 1) * constrainedLaw A ξ k) := by
    apply (hfirst_summable.sub hmass_summable).congr
    intro k
    ring
  have hcenter : ∑' k : ℕ, ((k : ℝ) - 1) * constrainedLaw A ξ k = 0 := by
    rw [show (fun k : ℕ => ((k : ℝ) - 1) * constrainedLaw A ξ k) =
      (fun k : ℕ => (k : ℝ) * constrainedLaw A ξ k - constrainedLaw A ξ k) by
        funext k; ring, hfirst_summable.tsum_sub hmass_summable, hfirst, hmass, sub_self]
  have hfactor_summable : Summable (fun k : ℕ =>
      (k : ℝ) * (k - 1) * constrainedLaw A ξ k) := by
    apply (hsecond_summable.sub hfirst_summable).congr
    intro k
    ring
  have hvar : criticalVariance μ =
      ∑' k : ℕ, (k : ℝ) * (k - 1) * constrainedLaw A ξ k := by
    rw [criticalVariance]
    simp_rw [hμ]
    calc
      (∑' k : ℕ, ((k : ℝ) - 1) ^ 2 * constrainedLaw A ξ k) =
          ∑' k : ℕ, ((k : ℝ) * (k - 1) * constrainedLaw A ξ k -
            ((k : ℝ) - 1) * constrainedLaw A ξ k) := by
        apply tsum_congr
        intro k
        ring
      _ = (∑' k : ℕ, (k : ℝ) * (k - 1) * constrainedLaw A ξ k) -
          ∑' k : ℕ, ((k : ℝ) - 1) * constrainedLaw A ξ k :=
        hfactor_summable.tsum_sub hcenter_summable
      _ = ∑' k : ℕ, (k : ℝ) * (k - 1) * constrainedLaw A ξ k := by rw [hcenter, sub_zero]
  rw [hvar, hΦ, hΦ₂]
  have hpoint : ∀ k : ℕ, (k : ℝ) * (k - 1) * constrainedLaw A ξ k =
      (ξ ^ 2 * (A.indicator (fun k : ℕ => (k : ℝ) * (k - 1) * ξ ^ (k - 2)) k)) /
        (1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k) := by
    intro k
    by_cases hk : k ∈ A
    · have hkU : k ∈ ({0} ∪ A : Set ℕ) := Or.inr hk
      rw [constrainedLaw, Set.indicator_of_mem hkU, Set.indicator_of_mem hk]
      by_cases hk2 : 2 ≤ k
      · have hk1 : k - 2 + 2 = k := by omega
        have hpow : ξ ^ k = ξ ^ (k - 2) * ξ ^ 2 := by rw [← pow_add, hk1]
        rw [hpow]
        ring
      · have hk_cases : k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl <;> simp
    · rw [Set.indicator_of_notMem hk]
      by_cases hkU : k ∈ ({0} ∪ A : Set ℕ)
      · rw [constrainedLaw, Set.indicator_of_mem hkU]
        have hk0 : k = 0 := by simpa [hk] using hkU
        subst k
        simp
      · rw [constrainedLaw, Set.indicator_of_notMem hkU]
        simp
  simp_rw [hpoint]
  rw [← tsum_mul_left, tsum_div_const]

private theorem pmf_tilt (A : Set ℕ) {ξ Φ : ℝ} (hξ : IsConstrainedParameter A ξ)
    (hΦ : Φ = 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k) (μ : PMF ℕ)
    (hμ : ∀ k, (μ k).toReal = constrainedLaw A ξ k) :
    let a : ℝ≥0 := Real.toNNReal Φ⁻¹
    let b : ℝ≥0 := Real.toNNReal ξ
    ∀ k, μ k = ((a * b ^ k * constrainedWeight A k : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  have hΦpos : 0 < Φ := by rw [hΦ]; exact denominator_pos A hξ
  intro k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top μ k) ENNReal.coe_ne_top).mp
  rw [hμ]
  simp only [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (inv_nonneg.mpr hΦpos.le), Real.coe_toNNReal _ hξ.1.le]
  unfold constrainedLaw constrainedWeight
  by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    simp only [Pi.one_apply, NNReal.coe_one]
    rw [hΦ, div_eq_mul_inv]
    ring
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
    simp

private theorem treePartitionFunction_constrained (A : Set ℕ) {ξ Φ : ℝ}
    (hξ : IsConstrainedParameter A ξ)
    (hΦ : Φ = 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k) (μ : PMF ℕ)
    (hμ : ∀ k, (μ k).toReal = constrainedLaw A ξ k) (n : ℕ) :
    (treePartitionFunction (fun k => (μ k).toNNReal) (n + 1) : ℝ) =
      Φ⁻¹ ^ (n + 1) * ξ ^ n * ((constrained A n).card : ℝ) := by
  have hΦpos : 0 < Φ := by rw [hΦ]; exact denominator_pos A hξ
  let a : ℝ≥0 := Real.toNNReal Φ⁻¹
  let b : ℝ≥0 := Real.toNNReal ξ
  have hw : (fun k => (μ k).toNNReal) = fun k => a * b ^ k * constrainedWeight A k := by
    funext k
    apply ENNReal.coe_injective
    rw [ENNReal.coe_toNNReal (PMF.apply_ne_top μ k)]
    simpa only [a, b] using pmf_tilt A hξ hΦ μ hμ k
  have hpart : treePartitionFunction (constrainedWeight A) (n + 1) =
      partitionFunction (constrainedWeight A) n := by
    calc
      treePartitionFunction (constrainedWeight A) (n + 1) =
          treePartitionFunction (withUnitLeaf (constrainedWeight A)) (n + 1) := by
        rw [withUnitLeaf_eq_self _ (constrainedWeight_zero A)]
      _ = partitionFunction (constrainedWeight A) n :=
        (partitionFunction_eq_treePartitionFunction (constrainedWeight A) n).symm
  rw [hw, treePartitionFunction_tilt, hpart, partitionFunction_constrained]
  simp [a, b, Real.coe_toNNReal _ (inv_nonneg.mpr hΦpos.le),
    Real.coe_toNNReal _ hξ.1.le, inv_pow, mul_assoc, mul_comm]

private theorem rpow_succ_equivalent :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hbase := tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1
  have hcont := Real.continuousAt_rpow_const (1 : ℝ) (3 / 2 : ℝ) (Or.inl one_ne_zero)
  have hlim := hcont.tendsto.comp hbase
  simp only [Real.one_rpow] at hlim
  convert hlim using 1
  funext n
  simp only [Function.comp_apply, Pi.div_apply, Nat.cast_add, Nat.cast_one]
  rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity :
    0 ≤ (n : ℝ) + 1), Real.rpow_neg (Nat.cast_nonneg n),
    Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1)]
  field_simp

private theorem latticeSpan_eq (A : Set ℕ) (_hA0 : 0 ∉ A) (d : ℕ)
    (hd : ∀ e : ℕ, e ∣ d ↔ ∀ a ∈ A, e ∣ a) (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    (hsupp : ∀ k, μ k ≠ 0 ↔ k = 0 ∨ k ∈ A) :
    BGW.StableTrees.Scalar.latticeSpan μ = d := by
  have hchar : ∀ e : ℕ, e ∣ BGW.StableTrees.Scalar.latticeSpan μ ↔ ∀ a ∈ A, e ∣ a := by
    intro e
    rw [latticeSpan_dvd_iff hμ0]
    constructor
    · intro h a ha
      exact h a ((hsupp a).mpr (Or.inr ha))
    · intro h k hk
      rcases (hsupp k).mp hk with rfl | hkA
      · exact dvd_zero e
      · exact h k hkA
  apply Nat.dvd_antisymm
  · apply (hd _).mpr
    intro a ha
    exact (hchar _).mp dvd_rfl a ha
  · apply (hchar d).mpr
    exact (hd d).mp dvd_rfl

/-- Proposition 12 from the critical lattice size asymptotic. -/
theorem proposition12_proof (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1})
    (d : ℕ) (hd : ∀ e : ℕ, e ∣ d ↔ ∀ a ∈ A, e ∣ a) (ξ Φ Φ₂ : ℝ)
    (hξ : IsConstrainedParameter A ξ)
    (hΦ : Φ = 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k)
    (hΦ₂ : Φ₂ = ∑' k : ℕ, A.indicator (fun k : ℕ =>
      (k : ℝ) * (k - 1) * ξ ^ (k - 2)) k) :
    Asymptotics.IsEquivalent (atTop ⊓ 𝓟 {n : ℕ | d ∣ n})
      (fun n : ℕ => ((constrained A n).card : ℝ))
      (fun n : ℕ => d * Real.sqrt (Φ / (2 * Real.pi * Φ₂)) * (Φ / ξ) ^ (n + 1) *
        (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨μ, hμ, hc, hμ01, hv, hsupp⟩ := exists_constrainedPMF A hA hA0 hA1 ξ hξ
  have hμ0 := offspring_zero_ne hc hμ01
  have hne := offspring_one_ne hμ01
  have hspan := latticeSpan_eq A hA0 d hd μ hμ0 hsupp
  have hvar := criticalVariance_constrainedLaw A hξ μ hc hv hμ hΦ hΦ₂
  have hΦpos : 0 < Φ := by rw [hΦ]; exact denominator_pos A hξ
  have hvpos : 0 < criticalVariance μ := Real.sqrt_pos.mp (variance_sqrt_pos hc hne hv)
  have hΦ₂pos : 0 < Φ₂ := by
    rw [hvar] at hvpos
    have hq := (div_pos_iff_of_pos_right hΦpos).mp hvpos
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hξ.1)).mp hq
  have hdpos : 0 < d := by
    rw [← hspan]
    exact BGW.StableTrees.Scalar.latticeSpan_pos (critical_bgw hc) hne
  have htree := finiteVariance_size_asymptotic hc hne hv d hspan
  have hcomp := htree.comp_tendsto (tendsto_succ_sizeFilter d)
  have hcomp' := hcomp.congr_left (Eventually.of_forall
    (treePartitionFunction_constrained A hξ hΦ μ hμ))
  let E : ℕ → ℝ := fun n => (Φ / ξ) ^ (n + 1)
  have hmul := hcomp'.mul (Asymptotics.IsEquivalent.refl :
    Asymptotics.IsEquivalent (sizeFilter d) E E)
  have hdiv : Asymptotics.IsEquivalent (sizeFilter d)
      (fun n : ℕ => ((constrained A n).card : ℝ) / ξ)
      (fun n : ℕ => (d / Real.sqrt (2 * Real.pi * criticalVariance μ)) *
        ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) * E n) := by
    apply hmul.congr_left
    filter_upwards [] with n
    simp only [Pi.mul_apply, E]
    rw [div_pow, inv_pow, pow_succ]
    field_simp [hΦpos.ne', hξ.1.ne']
    ring
  have hmulξ := hdiv.mul (Asymptotics.IsEquivalent.refl :
    Asymptotics.IsEquivalent (sizeFilter d) (fun _ => ξ) (fun _ => ξ))
  have hcard : Asymptotics.IsEquivalent (sizeFilter d)
      (fun n : ℕ => ((constrained A n).card : ℝ))
      (fun n : ℕ => ξ * ((d / Real.sqrt (2 * Real.pi * criticalVariance μ)) *
        ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) * E n)) := by
    apply (hmulξ.congr_left (Eventually.of_forall fun n => by
      simp only [Pi.mul_apply]
      field_simp [hξ.1.ne'])).congr_right
    filter_upwards [] with n
    simp only [Pi.mul_apply]
    ring
  have hshift : Asymptotics.IsEquivalent (sizeFilter d)
      (fun n : ℕ => ((constrained A n).card : ℝ))
      (fun n : ℕ => d * Real.sqrt (Φ / (2 * Real.pi * Φ₂)) * E n *
        (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
    have hpow := rpow_succ_equivalent.mono (inf_le_left : sizeFilter d ≤ atTop)
    have hconst : ξ * (d / Real.sqrt (2 * Real.pi * criticalVariance μ)) =
        d * Real.sqrt (Φ / (2 * Real.pi * Φ₂)) := by
      let Q : ℝ := 2 * Real.pi * Φ₂ / Φ
      have hQ : 0 < Q := div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hΦ₂pos) hΦpos
      have hden : 2 * Real.pi * criticalVariance μ = ξ ^ 2 * Q := by
        rw [hvar]
        dsimp [Q]
        ring
      rw [hden, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ.1.le]
      have hQinv : Φ / (2 * Real.pi * Φ₂) = Q⁻¹ := by
        dsimp [Q]
        field_simp [hΦpos.ne', hΦ₂pos.ne', Real.pi_ne_zero]
      rw [hQinv, Real.sqrt_inv]
      field_simp [hξ.1.ne', (Real.sqrt_pos.2 hQ).ne', hdpos.ne']
    apply hcard.trans
    apply (Asymptotics.IsEquivalent.refl.mul hpow :
      Asymptotics.IsEquivalent (sizeFilter d)
        (fun n => ((d * Real.sqrt (Φ / (2 * Real.pi * Φ₂))) * E n) *
          ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))
        (fun n => ((d * Real.sqrt (Φ / (2 * Real.pi * Φ₂))) * E n) *
          (n : ℝ) ^ (-(3 / 2) : ℝ))).congr_left
    filter_upwards [] with n
    simp only [Pi.mul_apply]
    dsimp only [E]
    rw [← hconst]
    ring
  simpa only [sizeFilter, E] using hshift

end SimplyGeneratedNoncrossingPartitions.Proposition12
