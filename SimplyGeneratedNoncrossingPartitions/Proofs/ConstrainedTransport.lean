/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.Example9
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Constrained non-crossing partitions and their critical offspring law -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.ConstrainedTransport

open ConditionedTreeTransport

private theorem exists_two_le_mem (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A)
    (hA1 : A ≠ {1}) : ∃ k ∈ A, 2 ≤ k := by
  by_contra h
  push Not at h
  apply hA1
  ext k
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hk
    have hk0 : k ≠ 0 := by rintro rfl; exact hA0 hk
    have := h k hk
    omega
  · rintro rfl
    obtain ⟨k, hk⟩ := hA
    have hk0 : k ≠ 0 := by rintro rfl; exact hA0 hk
    have hk1 : k = 1 := by have := h k hk; omega
    simpa [hk1] using hk

/-- The leaf weight attached to a constrained family is one. -/
theorem constrainedWeight_zero (A : Set ℕ) : constrainedWeight A 0 = 1 := by
  simp [constrainedWeight]

/-- A nondegenerate constrained family has a positive weight of degree at least two. -/
theorem constrainedWeight_has_branch (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A)
    (hA1 : A ≠ {1}) : ∃ k, 2 ≤ k ∧ 0 < constrainedWeight A k := by
  obtain ⟨k, hk, hk2⟩ := exists_two_le_mem A hA hA0 hA1
  exact ⟨k, hk2, by simp [constrainedWeight, hk]⟩

private theorem blockWeight_constrained (A : Set ℕ) {n : ℕ} (P : NonCrossingPartition n) :
    blockWeight (constrainedWeight A) P = if P ∈ constrained A n then 1 else 0 := by
  classical
  split_ifs with hP
  · unfold blockWeight
    apply Finset.prod_eq_one
    intro B hB
    have hP' : ∀ B ∈ P.1.parts, B.card ∈ A := by simpa [constrained] using hP
    have hBA : B.card ∈ A := hP' B hB
    have hB0 : B.card ≠ 0 := Finset.card_ne_zero.mpr (P.1.nonempty_of_mem_parts hB)
    simp [constrainedWeight, hBA, hB0]
  · have hP' : ¬∀ B ∈ P.1.parts, B.card ∈ A := by simpa [constrained] using hP
    push Not at hP'
    obtain ⟨B, hB, hBA⟩ := hP'
    unfold blockWeight
    apply Finset.prod_eq_zero hB
    have hB0 : B.card ≠ 0 := Finset.card_ne_zero.mpr (P.1.nonempty_of_mem_parts hB)
    simp [constrainedWeight, hBA, hB0]

/-- The constrained partition function counts partitions with block sizes in the family. -/
theorem partitionFunction_constrained (A : Set ℕ) (n : ℕ) :
    partitionFunction (constrainedWeight A) n = ((constrained A n).card : ℝ≥0) := by
  classical
  unfold partitionFunction
  simp_rw [blockWeight_constrained]
  simp [constrained]

/-- Simply generated constrained expectations are uniform on the constrained family. -/
theorem expectation_constrained (A : Set ℕ) (n : ℕ) (F : NonCrossingPartition n → ℝ) :
    expectation (constrainedWeight A) n F = uniformExpectation A n F := by
  classical
  unfold expectation uniformExpectation
  rw [partitionFunction_constrained]
  simp_rw [blockWeight_constrained]
  simp [constrained, apply_ite, Finset.sum_filter]

/-- The admissible sizes of constrained weights are the nonempty constrained sizes. -/
theorem admissible_constrained (A : Set ℕ) :
    admissible (constrainedWeight A) = constrainedSizes A := by
  unfold admissible constrainedSizes
  congr 2
  ext n
  change 0 < partitionFunction (constrainedWeight A) n ↔ (constrained A n).Nonempty
  rw [partitionFunction_constrained]
  exact_mod_cast Finset.card_pos

private theorem summable_power (A : Set ℕ) (hA0 : 0 ∉ A) {ξ : ℝ}
    (hξ : IsConstrainedParameter A ξ) :
    Summable (A.indicator fun k : ℕ => ξ ^ k) := by
  apply Summable.of_nonneg_of_le (f := A.indicator fun k : ℕ => (k : ℝ) * ξ ^ k)
    (fun k => Set.indicator_nonneg (fun _ _ => pow_nonneg hξ.1.le _) _) (fun k => ?_) hξ.2.1
  by_cases hk : k ∈ A
  · simp only [Set.indicator_of_mem hk]
    have hk1 : 1 ≤ k := by
      by_contra hk1
      have hk0 : k = 0 := by omega
      subst k
      exact hA0 hk
    exact le_mul_of_one_le_left (pow_nonneg hξ.1.le _) (by exact_mod_cast hk1)
  · simp [Set.indicator_of_notMem hk]

private theorem denominator_pos (A : Set ℕ) {ξ : ℝ} (hξ : IsConstrainedParameter A ξ) :
    0 < 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k := by
  have hn : 0 ≤ ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k :=
    tsum_nonneg fun k => Set.indicator_nonneg (fun _ _ => pow_nonneg hξ.1.le _) _
  linarith

private theorem law_nonneg (A : Set ℕ) {ξ : ℝ} (hξ : IsConstrainedParameter A ξ) (k : ℕ) :
    0 ≤ constrainedLaw A ξ k := by
  unfold constrainedLaw
  exact Set.indicator_nonneg
    (fun _ _ => div_nonneg (pow_nonneg hξ.1.le _) (denominator_pos A hξ).le) _

private theorem summable_law (A : Set ℕ) (hA0 : 0 ∉ A) {ξ : ℝ}
    (hξ : IsConstrainedParameter A ξ) :
    Summable (constrainedLaw A ξ) := by
  have hp := summable_power A hA0 hξ
  have hs0 : Summable (({0} : Set ℕ).indicator fun k : ℕ => ξ ^ k) :=
    summable_subtype_iff_indicator.mp (Set.finite_singleton 0 |>.summable _)
  have hs : Summable (({0} ∪ A : Set ℕ).indicator fun k : ℕ => ξ ^ k) := by
    have heq : (({0} ∪ A : Set ℕ).indicator fun k : ℕ => ξ ^ k) =
        (({0} : Set ℕ).indicator fun k : ℕ => ξ ^ k) +
          A.indicator (fun k : ℕ => ξ ^ k) := by
      funext k
      by_cases hk0 : k = 0
      · subst k
        by_cases hkA : (0 : ℕ) ∈ A <;> simp [hA0]
      · by_cases hkA : k ∈ A <;> simp [hk0, hkA]
    rw [heq]
    exact hs0.add hp
  exact (hs.mul_right (1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k)⁻¹).congr
    (fun k => by
      by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
      · rw [constrainedLaw, Set.indicator_of_mem hk, Set.indicator_of_mem hk]
        simp [div_eq_mul_inv]
      · rw [constrainedLaw, Set.indicator_of_notMem hk, Set.indicator_of_notMem hk,
          zero_mul])

private theorem tsum_law (A : Set ℕ) (hA0 : 0 ∉ A) {ξ : ℝ}
    (hξ : IsConstrainedParameter A ξ) :
    ∑' k : ℕ, constrainedLaw A ξ k = 1 := by
  let C := 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k
  have hC : 0 < C := denominator_pos A hξ
  have hp := summable_power A hA0 hξ
  have hs0 : Summable (({0} : Set ℕ).indicator fun k : ℕ => ξ ^ k) :=
    summable_subtype_iff_indicator.mp (Set.finite_singleton 0 |>.summable _)
  have hsum : ∑' k : ℕ, ({0} ∪ A : Set ℕ).indicator (fun k : ℕ => ξ ^ k) k = C := by
    have heq : (({0} ∪ A : Set ℕ).indicator fun k : ℕ => ξ ^ k) =
        (({0} : Set ℕ).indicator fun k : ℕ => ξ ^ k) +
          A.indicator (fun k : ℕ => ξ ^ k) := by
      funext k
      by_cases hk0 : k = 0
      · subst k
        simp [hA0]
      · by_cases hkA : k ∈ A <;> simp [hk0, hkA]
    rw [heq]
    change (∑' k : ℕ, (({0} : Set ℕ).indicator (fun k : ℕ => ξ ^ k) k +
      A.indicator (fun k : ℕ => ξ ^ k) k)) = C
    rw [hs0.tsum_add hp]
    have hzero : ∑' k : ℕ, ({0} : Set ℕ).indicator (fun k : ℕ => ξ ^ k) k = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        exact Set.indicator_of_notMem (by simpa using hk) _
    rw [hzero]
  change (∑' k : ℕ, ({0} ∪ A : Set ℕ).indicator
    (fun k : ℕ => ξ ^ k / C) k) = 1
  have heq : (fun k : ℕ => ({0} ∪ A : Set ℕ).indicator (fun k : ℕ => ξ ^ k / C) k) =
      fun k => ({0} ∪ A : Set ℕ).indicator (fun k : ℕ => ξ ^ k) k / C := by
    funext k
    by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, zero_div]
  rw [heq, tsum_div_const, hsum, div_self hC.ne']

private theorem summable_secondMoment (A : Set ℕ) (hA0 : 0 ∉ A)
    {ξ : ℝ} (hξ : IsConstrainedParameter A ξ) :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * constrainedLaw A ξ k) := by
  by_cases hfin : A.Finite
  · have hs : Summable (({0} ∪ A : Set ℕ).indicator
        fun k : ℕ => (k : ℝ) ^ 2 * (ξ ^ k /
          (1 + ∑' i : ℕ, A.indicator (fun i : ℕ => ξ ^ i) i))) := by
      apply summable_subtype_iff_indicator.mp
      exact ((Set.finite_singleton 0).union hfin).summable
        (fun k : ℕ => (k : ℝ) ^ 2 * (ξ ^ k /
          (1 + ∑' i : ℕ, A.indicator (fun i : ℕ => ξ ^ i) i)))
    exact hs.congr (fun k => by
      by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
      · rw [constrainedLaw, Set.indicator_of_mem hk, Set.indicator_of_mem hk]
      · rw [constrainedLaw, Set.indicator_of_notMem hk, Set.indicator_of_notMem hk,
          mul_zero])
  · have hξ1 := Example9.isConstrainedParameter_lt_one_of_infinite A hA0 hfin hξ
    have hg : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ξ ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 2
        (show ‖ξ‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hξ.1])
    have hs := (hg.indicator ({0} ∪ A : Set ℕ)).mul_right
      (1 + ∑' i : ℕ, A.indicator (fun i : ℕ => ξ ^ i) i)⁻¹
    exact hs.congr (fun k => by
      by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
      · rw [constrainedLaw, Set.indicator_of_mem hk, Set.indicator_of_mem hk]
        ring
      · rw [constrainedLaw, Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
        simp)

/-- The constrained normalized tilt defines a probability mass function. -/
def constrainedPMF (A : Set ℕ) (ξ : ℝ) (hA0 : 0 ∉ A)
    (hξ : IsConstrainedParameter A ξ) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (constrainedLaw A ξ k),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_one, ← tsum_law A hA0 hξ,
        ENNReal.ofReal_tsum_of_nonneg (law_nonneg A hξ) (summable_law A hA0 hξ)])⟩

@[simp] private theorem constrainedPMF_apply (A : Set ℕ) (hA0 : 0 ∉ A) {ξ : ℝ}
    (hξ : IsConstrainedParameter A ξ) (k : ℕ) :
    constrainedPMF A ξ hA0 hξ k = ENNReal.ofReal (constrainedLaw A ξ k) := rfl

private theorem pmf_weight (A : Set ℕ) (hA0 : 0 ∉ A) {ξ : ℝ}
    (hξ : IsConstrainedParameter A ξ) (k : ℕ) :
    (constrainedPMF A ξ hA0 hξ k).toReal = constrainedLaw A ξ k := by
  rw [constrainedPMF_apply A hA0 hξ k, ENNReal.toReal_ofReal (law_nonneg A hξ k)]

private theorem pmf_ne_zero (A : Set ℕ) (_hA0 : 0 ∉ A) {ξ : ℝ}
    (hξ : IsConstrainedParameter A ξ) (k : ℕ) :
    constrainedPMF A ξ _hA0 hξ k ≠ 0 ↔ k = 0 ∨ k ∈ A := by
  rw [constrainedPMF_apply A _hA0 hξ k, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
  · rw [constrainedLaw, Set.indicator_of_mem hk]
    simp only [Set.mem_union, Set.mem_singleton_iff] at hk
    simp [hk, div_pos (pow_pos hξ.1 _) (denominator_pos A hξ)]
  · rw [constrainedLaw, Set.indicator_of_notMem hk]
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hk
    simp [hk.1, hk.2]


/-- The constrained law is the exponential tilt of the constrained weights. -/
theorem constrainedLaw_eq_tilt (A : Set ℕ) {ξ : ℝ} (_hξ : IsConstrainedParameter A ξ) (k : ℕ) :
    constrainedLaw A ξ k = (1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k)⁻¹ *
      ξ ^ k * (constrainedWeight A k : ℝ) := by
  by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
  · rw [constrainedLaw, constrainedWeight, Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    simp [div_eq_mul_inv, mul_comm]
  · rw [constrainedLaw, constrainedWeight, Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
    simp

/-- The explicit constrained probability mass function is the normalized exponential tilt. -/
theorem constrainedPMF_tilt (A : Set ℕ) (ξ : ℝ) (hA0 : 0 ∉ A)
    (hξ : IsConstrainedParameter A ξ) :
    let a : ℝ≥0 := Real.toNNReal
      (1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k)⁻¹
    let b : ℝ≥0 := Real.toNNReal ξ
    ∀ k, constrainedPMF A ξ hA0 hξ k =
      ((a * b ^ k * constrainedWeight A k : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  intro k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top (constrainedPMF A ξ hA0 hξ) k)
    ENNReal.coe_ne_top).mp
  rw [constrainedPMF_apply A hA0 hξ k, ENNReal.toReal_ofReal (law_nonneg A hξ k)]
  simp only [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (inv_nonneg.mpr (denominator_pos A hξ).le),
    Real.coe_toNNReal _ hξ.1.le, constrainedLaw_eq_tilt A hξ]

/-- The normalized constrained law is critical, nondegenerate, and has finite second moment. -/
theorem exists_constrainedPMF (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1})
    (ξ : ℝ) (hξ : IsConstrainedParameter A ξ) :
    ∃ μ : PMF ℕ,
      (∀ k, (μ k).toReal = constrainedLaw A ξ k) ∧
      IsCritical μ ∧ μ 0 + μ 1 < 1 ∧
      (∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) ∧
      (∀ k, μ k ≠ 0 ↔ k = 0 ∨ k ∈ A) := by
  let μ := constrainedPMF A ξ hA0 hξ
  have hC : 0 < 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k := denominator_pos A hξ
  have hc : IsCritical μ := by
    unfold IsCritical
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
      (PMF.apply_ne_top μ k))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    change (∑' k : ℕ, (k : ℝ) *
      (constrainedPMF A ξ hA0 hξ k).toReal) = 1
    simp_rw [pmf_weight A hA0 hξ]
    have heq : (fun k : ℕ => (k : ℝ) * constrainedLaw A ξ k) = fun k =>
        (A.indicator (fun k : ℕ => (k : ℝ) * ξ ^ k) k) /
          (1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k) := by
      funext k
      by_cases hk : k ∈ A
      · have hkU : k ∈ ({0} ∪ A : Set ℕ) := Or.inr hk
        simp [constrainedLaw, hk, div_eq_mul_inv, mul_assoc]
      · by_cases hk0 : k = 0
        · subst k
          simp [constrainedLaw, hk]
        · simp [constrainedLaw, hk, hk0]
    rw [heq, tsum_div_const, ← hξ.2.2, div_self hC.ne']
  obtain ⟨k, hk2, hkpos⟩ := constrainedWeight_has_branch A hA hA0 hA1
  have hk0 : k ≠ 0 := by omega
  have hkA : k ∈ A := by
    by_contra hkA
    have hz : constrainedWeight A k = 0 := by simp [constrainedWeight, hkA, hk0]
    rw [hz] at hkpos
    exact (lt_irrefl 0 hkpos).elim
  have hk : k = 0 ∨ k ∈ A := Or.inr hkA
  have hkμ : μ k ≠ 0 := (pmf_ne_zero A hA0 hξ k).mpr hk
  have hμ01 : μ 0 + μ 1 < 1 := by
    have hk1 : k ≠ 1 := by omega
    have hsum : μ 0 + μ 1 + μ k ≤ 1 := by
      have hs := (ENNReal.sum_le_tsum (f := fun k => μ k) {0, 1, k})
      rw [μ.tsum_coe] at hs
      simpa [hk0, hk0.symm, hk1, hk1.symm, add_assoc, add_comm, add_left_comm] using hs
    have htop : μ 0 + μ 1 ≠ ∞ := by
      apply ne_top_of_le_ne_top ENNReal.one_ne_top
      exact (self_le_add_right _ _).trans hsum
    exact (ENNReal.lt_add_right htop hkμ).trans_le hsum
  refine ⟨μ, pmf_weight A hA0 hξ, hc, hμ01, ?_, pmf_ne_zero A hA0 hξ⟩
  rw [show (fun k : ℕ => (k : ℝ≥0∞) ^ 2 * μ k) = fun k : ℕ =>
      ENNReal.ofReal ((k : ℝ) ^ 2 * constrainedLaw A ξ k) by
    funext k
    rw [constrainedPMF_apply A hA0 hξ k, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg k), ENNReal.ofReal_mul (sq_nonneg (k : ℝ))]]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (sq_nonneg _) (law_nonneg A hξ k)) (summable_secondMoment A hA0 hξ)]
  exact ENNReal.ofReal_lt_top

end SimplyGeneratedNoncrossingPartitions.ConstrainedTransport
