/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.ConditionedDissection
public import BGW.StableTrees.RealAttractionInteger
public import SimplyGeneratedNoncrossingPartitions.Proofs.DissectionChordTree
public import SimplyGeneratedNoncrossingPartitions.Proofs.StableDomainBridge

/-! # The binary offspring law and conditioning on leaves -/

@[expose] public section

open BGW
open BGW.LocallyFinite hiding leafCountEvent
open BGW.StableTrees.LeafConditioning
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SimplyGeneratedNoncrossingPartitions.DissectionChord

/-- The offspring law giving equal probability to zero and two children. -/
noncomputable def binaryLaw : PMF ℕ :=
  PMF.ofFinset (fun d => if d = 0 ∨ d = 2 then 1 / 2 else 0) {0, 2}
    (by
      norm_num [Finset.sum_insert]
      simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞))
    (by intro d hd; simpa using hd)

/-- The masses of the critical binary offspring law. -/
theorem binaryLaw_apply (d : ℕ) : binaryLaw d = if d = 0 ∨ d = 2 then 1 / 2 else 0 := rfl

/-- The binary law has no unary vertices. -/
@[simp] theorem binaryLaw_one : binaryLaw 1 = 0 := by simp [binaryLaw_apply]

private theorem binaryLaw_tsum (f : ℕ → ℝ≥0∞) :
    (∑' d, f d * binaryLaw d) = f 0 * (1 / 2) + f 2 * (1 / 2) := by
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · simp [binaryLaw_apply, Finset.sum_insert]
  · intro d hd
    have h : ¬(d = 0 ∨ d = 2) := by simpa using hd
    simp [binaryLaw_apply, h]

/-- The binary law has mean one. -/
theorem binaryLaw_critical : SimplyGeneratedNoncrossingPartitions.IsCritical binaryLaw := by
  unfold SimplyGeneratedNoncrossingPartitions.IsCritical
  rw [binaryLaw_tsum]
  norm_num [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The binary law has a finite second moment. -/
theorem binaryLaw_secondMoment : ∑' d : ℕ, (d : ℝ≥0∞) ^ 2 * binaryLaw d < ∞ := by
  rw [binaryLaw_tsum]
  norm_num
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (ENNReal.inv_lt_top.mpr (by norm_num))

/-- Gaussian attraction with the norming given by the finite-variance bridge. -/
theorem binaryLaw_stableDomain :
    BGW.StableTrees.StableDomain binaryLaw 2
      (fun n : ℕ => Real.sqrt (criticalVariance binaryLaw) / Real.sqrt 2 * Real.sqrt n) :=
  StableDomainBridge.finiteVariance_stableDomain binaryLaw_critical
    (by rw [binaryLaw_one]; exact zero_ne_one) binaryLaw_secondMoment

/-- The real increment law satisfies the attraction hypothesis for Brownian dissections. -/
theorem binaryLaw_isRealStableAttracted :
    BGW.StableTrees.IsRealStableAttracted
      (BGW.StableTrees.realOffspringStepLaw binaryLaw) 2
      (fun n : ℕ => Real.sqrt (criticalVariance binaryLaw) / Real.sqrt 2 * Real.sqrt n) :=
  binaryLaw_stableDomain.isRealStableAttracted

private theorem binaryLaw_weight_toPlane (t : BinaryTree Unit) :
    PlaneTree.weight binaryLaw (toPlane t) = (1 / 2 : ℝ≥0∞) ^ (2 * t.numNodes + 1) := by
  induction t with
  | nil => simp [toPlane, BinaryTree.numNodes, binaryLaw_apply]
  | node a l r ihl ihr =>
    simp only [toPlane, PlaneTree.weight_node, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [ihl, ihr, binaryLaw_apply, ite_eq_left (Or.inr rfl), ← pow_add, ← pow_succ']
    congr 1
    simp [BinaryTree.numNodes]
    omega

private theorem binaryLaw_atom (t : PlaneTree) :
    bienaymeLaw binaryLaw.toMeasure {t.toLocallyFinite} = PlaneTree.weight binaryLaw t := by
  rw [bienaymeLaw_toLocallyFinite]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem binaryLaw_weight_ne_zero_iff (t : PlaneTree) :
    PlaneTree.weight binaryLaw t ≠ 0 ↔ t ∈ range toPlane := by
  rw [PlaneTree.weight_ne_zero_iff, mem_range_toPlane_iff]
  simp only [binaryLaw_apply]
  constructor
  · intro h d hd
    by_contra hn
    exact h d hd (ite_eq_right hn)
  · intro h d hd
    rw [ite_eq_left (h d hd)]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩

private def comb : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () .nil (comb n)

private theorem numNodes_comb (n : ℕ) : (comb n).numNodes = n := by
  induction n <;> simp [comb, BinaryTree.numNodes, *]

/-- Every positive leaf count is admissible for the binary law. -/
theorem binaryLaw_leafAdmissible {r : ℕ} (hr : 1 ≤ r) : LeafAdmissible binaryLaw r := by
  let t := comb (r - 1)
  have ht : (toPlane t).degreeCount 0 = r := by
    rw [toPlane_degreeCount_zero, BinaryTree.numLeaves_eq_numNodes_succ, numNodes_comb]
    omega
  have hsub : {(toPlane t).toLocallyFinite} ⊆ leafCountEvent r := by
    rw [singleton_subset_iff]
    exact ⟨toPlane t, rfl, ht⟩
  intro h
  exact ((binaryLaw_weight_ne_zero_iff _).2 ⟨t, rfl⟩)
    ((binaryLaw_atom _).symm.trans (measure_mono_null hsub h))

private theorem binaryLaw_conditioned_atom {r : ℕ} (hr : 1 ≤ r)
    {t : BinaryTree Unit} (ht : t ∈ BinaryTree.treesOfNumNodesEq (r - 1)) :
    (leafTreeLaw binaryLaw r : Measure LocallyFinite.Tree) {(toPlane t).toLocallyFinite} =
      (bienaymeLaw binaryLaw.toMeasure (leafCountEvent r))⁻¹ *
        (1 / 2 : ℝ≥0∞) ^ (2 * (r - 1) + 1) := by
  have hn := BinaryTree.mem_treesOfNumNodesEq.mp ht
  have hmem : (toPlane t).toLocallyFinite ∈ leafCountEvent r := by
    refine ⟨toPlane t, rfl, ?_⟩
    change (toPlane t).degreeCount 0 = r
    rw [toPlane_degreeCount_zero, BinaryTree.numLeaves_eq_numNodes_succ, hn]
    omega
  rw [coe_leafTreeLaw (binaryLaw_leafAdmissible hr),
    cond_apply' (measurableSet_singleton _) _,
    Set.inter_eq_right.mpr (singleton_subset_iff.mpr hmem), binaryLaw_atom,
    binaryLaw_weight_toPlane, hn]

/-- At each positive leaf count the binary Galton–Watson law is uniform over the Catalan family. -/
theorem binaryLaw_leafTreeLaw_eq_sum {r : ℕ} (hr : 1 ≤ r) :
    (leafTreeLaw binaryLaw r : Measure LocallyFinite.Tree) =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq (r - 1),
        (catalan (r - 1) : ℝ≥0∞)⁻¹ • Measure.dirac (toPlane t).toLocallyFinite := by
  classical
  let S := BinaryTree.treesOfNumNodesEq (r - 1)
  let e (t : BinaryTree Unit) := (toPlane t).toLocallyFinite
  have he : Function.Injective e := PlaneTree.toLocallyFinite_injective.comp toPlane_injective
  let P := leafTreeLaw binaryLaw r
  let μ := bienaymeLaw binaryLaw.toMeasure
  let w := (μ (leafCountEvent r))⁻¹ * (1 / 2 : ℝ≥0∞) ^ (2 * (r - 1) + 1)
  have hae : ∀ᵐ a ∂(P : Measure LocallyFinite.Tree), a ∈ S.image e := by
    have hmeas : MeasurableSet (leafCountEvent r) := measurableSet_finiteTreeEvent _
    rw [ae_iff, coe_leafTreeLaw (binaryLaw_leafAdmissible hr), cond_apply hmeas]
    suffices h : μ (leafCountEvent r ∩ {a | a ∉ S.image e}) = 0 by rw [h, mul_zero]
    let B := {t : PlaneTree // t.degreeCount 0 = r ∧ t.toLocallyFinite ∉ S.image e}
    apply measure_mono_null (t := ⋃ t : B, ({t.1.toLocallyFinite} : Set LocallyFinite.Tree))
    · rintro a ⟨⟨t, rfl, ht⟩, ha⟩
      exact mem_iUnion.mpr ⟨⟨t, ht, ha⟩, rfl⟩
    · apply measure_iUnion_null
      intro t
      rw [binaryLaw_atom]
      by_contra hn
      obtain ⟨b, hb⟩ := (binaryLaw_weight_ne_zero_iff t.1).mp hn
      apply t.2.2
      have hl := t.2.1
      rw [← hb, toPlane_degreeCount_zero, BinaryTree.numLeaves_eq_numNodes_succ] at hl
      rw [← hb]
      exact Finset.mem_image.mpr ⟨b, BinaryTree.mem_treesOfNumNodesEq.mpr (by omega), rfl⟩
  have hsum : (P : Measure LocallyFinite.Tree) = ∑ t ∈ S, w • Measure.dirac (e t) := by
    rw [Measure.ae_mem_finset_iff.mp hae, Finset.sum_image (fun _ _ _ _ h => he h)]
    exact Finset.sum_congr rfl fun t ht => by rw [binaryLaw_conditioned_atom hr ht]
  have hnorm := congrArg (fun m : Measure LocallyFinite.Tree => m univ) hsum
  change (P : Measure LocallyFinite.Tree) univ = _ at hnorm
  rw [measure_univ] at hnorm
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one, Finset.sum_const, nsmul_eq_mul,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan, S] at hnorm
  have hw : w = (catalan (r - 1) : ℝ≥0∞)⁻¹ := by
    have hc : (catalan (r - 1) : ℝ≥0∞) ≠ 0 := by
      intro hc
      rw [hc, zero_mul] at hnorm
      exact one_ne_zero hnorm
    have h := congrArg (fun x : ℝ≥0∞ => (catalan (r - 1) : ℝ≥0∞)⁻¹ * x) hnorm
    simpa only [mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _),
      one_mul] using h.symm
  simpa only [hw] using hsum

end SimplyGeneratedNoncrossingPartitions.DissectionChord
