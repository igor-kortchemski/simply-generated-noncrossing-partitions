/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import BGW.Combinatorics.NonCrossing.Law
public import BGW.Combinatorics.NonCrossing.JointMarkedConditioning

/-! # Transport between non-crossing partitions and their plane trees -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.PartitionTransport

open BGW.Combinatorics.NonCrossingPartition

/-- View a non-crossing partition of this project as one of random-trees-lean. -/
abbrev asBGW {n : ℕ} (P : NonCrossingPartition n) :
    BGW.Combinatorics.NonCrossingPartition n := P

/-- The two block-weight definitions agree. -/
theorem blockWeight_eq_bgw (w : ℕ → ℝ≥0) {n : ℕ}
    (P : NonCrossingPartition n) :
    blockWeight w P =
      BGW.Combinatorics.NonCrossingPartition.blockWeight w (asBGW P) := rfl

/-- The two partition-function definitions agree. -/
theorem partitionFunction_eq_bgw (w : ℕ → ℝ≥0) (n : ℕ) :
    partitionFunction w n =
      BGW.Combinatorics.NonCrossingPartition.partitionFunction w n := by
  unfold partitionFunction BGW.Combinatorics.NonCrossingPartition.partitionFunction
  apply Finset.sum_congr
    (congrArg (fun F : Fintype (NonCrossingPartition n) => @Finset.univ _ F)
      (Subsingleton.elim _ _))
  intro P _
  rfl

/-- Coercion of a tree weight to extended nonnegative reals is the weight of random-trees-lean. -/
theorem treeWeight_coe (w : ℕ → ℝ≥0) (t : PlaneTree) :
    (treeWeight w t : ℝ≥0∞) =
      PlaneTree.weight (fun k => (w k : ℝ≥0∞)) t := by
  unfold treeWeight BGW.PlaneTree.weight
  generalize t.degrees = ds
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons, List.prod_cons, ENNReal.coe_mul, ih]

/-- Coercion of a tree partition function is the corresponding sum of library weights. -/
theorem treePartitionFunction_coe (w : ℕ → ℝ≥0) (m : ℕ) :
    (treePartitionFunction w m : ℝ≥0∞) =
      ∑ t : SizedTree m,
        PlaneTree.weight (fun k => (w k : ℝ≥0∞)) t.1 := by
  rw [treePartitionFunction, ENNReal.ofNNReal_finsetSum]
  apply Finset.sum_congr rfl
  intro t _
  exact treeWeight_coe w t.1

/-- Block weight is the associated tree weight after giving leaves unit weight. -/
theorem blockWeight_eq_treeWeight (w : ℕ → ℝ≥0) {n : ℕ}
    (P : NonCrossingPartition n) :
    blockWeight w P =
      treeWeight (withUnitLeaf w) (equivPlaneTree n (asBGW P)).1 := by
  apply ENNReal.coe_inj.mp
  rw [blockWeight_eq_bgw, ← weight_eq_blockWeight w (asBGW P), treeWeight_coe]

/-- The partition function is the tree partition function with unit leaf weight. -/
theorem partitionFunction_eq_treePartitionFunction
    (w : ℕ → ℝ≥0) (n : ℕ) :
    partitionFunction w n =
      treePartitionFunction (withUnitLeaf w) (n + 1) := by
  apply ENNReal.coe_inj.mp
  rw [partitionFunction_eq_bgw, partitionFunction_eq_sum_weight,
    treePartitionFunction_coe]

/-- Replacing the leaf weight by one leaves a sequence with unit leaf weight unchanged. -/
theorem withUnitLeaf_eq_self (w : ℕ → ℝ≥0) (h0 : w 0 = 1) :
    withUnitLeaf w = w := by
  unfold withUnitLeaf
  rw [← h0, Function.update_eq_self]

/-- A positive tree normalizer gives a nonzero sum of extended nonnegative tree weights. -/
theorem treeNormalizer_ne_zero (w : ℕ → ℝ≥0) (m : ℕ)
    (h : 0 < treePartitionFunction w m) :
    ∑ t : SizedTree m,
      PlaneTree.weight (fun k => (w k : ℝ≥0∞)) t.1 ≠ 0 := by
  rw [← treePartitionFunction_coe]
  exact_mod_cast h.ne'

private theorem treePMF_apply_toReal (w : ℕ → ℝ≥0) (m : ℕ)
    (h : 0 < treePartitionFunction w m) (t : SizedTree m) :
    (PlaneTree.simplyGeneratedPMF w m
      (treeNormalizer_ne_zero w m h) t).toReal =
      (treeWeight w t.1 : ℝ) / (treePartitionFunction w m : ℝ) := by
  rw [BGW.PlaneTree.simplyGeneratedPMF]
  rw [BGW.Probability.weightedFinitePMF_apply]
  simp only [← treeWeight_coe, ENNReal.toReal_div, ENNReal.coe_toReal]
  rw [← ENNReal.ofNNReal_finsetSum]
  rfl

/-- At positive normalizer, a tree expectation is a sum over the law of random-trees-lean. -/
theorem treeExpectation_eq_pmf_sum (w : ℕ → ℝ≥0) (m : ℕ)
    (h : 0 < treePartitionFunction w m) (F : PlaneTree → ℝ) :
    treeExpectation w m F =
      ∑ t : SizedTree m,
        (PlaneTree.simplyGeneratedPMF w m
          (treeNormalizer_ne_zero w m h) t).toReal * F t.1 := by
  simp_rw [treePMF_apply_toReal w m h]
  unfold treeExpectation treeLaw
  apply Finset.sum_congr rfl
  intro t _
  rw [treePartitionFunction]
  rfl

private theorem treeExpectation_eq_sum_div (w : ℕ → ℝ≥0) (m : ℕ)
    (F : PlaneTree → ℝ) :
    treeExpectation w m F =
      (∑ t : SizedTree m, (treeWeight w t.1 : ℝ) * F t.1) /
        (treePartitionFunction w m : ℝ) := by
  unfold treeExpectation treeLaw
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  simp only [NNReal.coe_div]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The plane-tree equivalence identifies expectations without any positivity assumption. -/
theorem expectation_equivPlaneTree (w : ℕ → ℝ≥0) (n : ℕ)
    (F : PlaneTree → ℝ) :
    expectation w n
      (fun P => F (equivPlaneTree n (asBGW P)).1) =
    treeExpectation (withUnitLeaf w) (n + 1) F := by
  rw [expectation, treeExpectation_eq_sum_div,
    partitionFunction_eq_treePartitionFunction]
  rw [← Equiv.sum_comp (equivPlaneTree n)
    (fun t : SizedTree (n + 1) =>
      (treeWeight (withUnitLeaf w) t.1 : ℝ) * F t.1)]
  congr 1
  apply Finset.sum_congr
    (congrArg (fun G : Fintype (NonCrossingPartition n) => @Finset.univ _ G)
      (Subsingleton.elim _ _))
  intro P _
  rw [← blockWeight_eq_treeWeight]

/-- The first block size is the root degree of the associated tree. -/
theorem firstBlockSize_eq_rootDegree {n : ℕ} (hn : 1 ≤ n)
    (P : NonCrossingPartition n) :
    firstBlockSize P = (equivPlaneTree n (asBGW P)).1.rootDegree := by
  unfold firstBlockSize
  rw [dite_eq_left (show 0 < n by omega)]
  exact card_part_zero (asBGW P) (by omega)

/-- The count of blocks with sizes in a positive set is the corresponding tree degree count. -/
theorem blockCount_eq_treeACount {n : ℕ}
    (P : NonCrossingPartition n) (A : Set ℕ) (hA : 0 ∉ A) :
    blockCount A P =
      PlaneTree.treeACount A (equivPlaneTree n (asBGW P)).1 := by
  classical
  apply blockCountIn_eq_treeACount (asBGW P) A
  intro k hk
  exact Nat.pos_of_ne_zero (fun hk0 => hA (hk0 ▸ hk))

/-- The number of blocks of a positive size is the corresponding degree count. -/
theorem blockCount_singleton_eq_count {n k : ℕ}
    (P : NonCrossingPartition n) (hk : 1 ≤ k) :
    blockCount {k} P =
      (equivPlaneTree n (asBGW P)).1.degrees.count k := by
  classical
  simpa only [blockCount, BGW.Combinatorics.NonCrossingPartition.sizeCount,
    Set.mem_singleton_iff, BGW.PlaneTree.degreeCount] using
    sizeCount_eq_degreeCount (asBGW P) hk

/-- Blocks and leaves together account for all vertices of the associated tree. -/
theorem parts_card_add_count_zero {n : ℕ}
    (P : NonCrossingPartition n) :
    P.1.parts.card +
      (equivPlaneTree n (asBGW P)).1.degrees.count 0 = n + 1 := by
  have h := blockCount_add_degreeCount_zero (asBGW P)
  rw [BGW.PlaneTree.degreeCount] at h
  exact h

end SimplyGeneratedNoncrossingPartitions.PartitionTransport
