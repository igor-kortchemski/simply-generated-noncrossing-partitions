/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition4
public import BGW.Combinatorics.NonCrossing.Weight

/-!
# The law of a partition as a tree law (Proposition 6)

For `w(0) = 1` and `n ≥ 1`, `ℙ^w_n(P) = ℚ^w_{n+1}(𝒯°(P))` for every non-crossing partition `P` of
`[n]`, and the two normalizations are positive for the same `n`.
-/

@[expose] public section

open BGW
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Proposition6

private theorem coe_treeWeight (w : ℕ → ℝ≥0) (t : PlaneTree) :
    (treeWeight w t : ℝ≥0∞) =
      PlaneTree.weight (fun k => (w k : ℝ≥0∞)) t := by
  unfold treeWeight PlaneTree.weight
  generalize t.degrees = ds
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons, List.prod_cons, ENNReal.coe_mul, ih]

/-- The block weight of a partition is the tree weight of its white tree. -/
public theorem blockWeight_eq_treeWeight_whiteTree (w : ℕ → ℝ≥0) {n : ℕ}
    (P : NonCrossingPartition n) :
    blockWeight w P =
      treeWeight (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) (whiteTree P) := by
  apply ENNReal.coe_inj.mp
  rw [coe_treeWeight, Proposition4.whiteTree_eq_equivPlaneTree]
  exact (BGW.Combinatorics.NonCrossingPartition.weight_eq_blockWeight w
    (Proposition4.nonCrossingPartitionEquiv n P)).symm

/-- The white-tree bijection reindexes finite sums over non-crossing partitions. -/
public theorem sum_comp_whiteTree {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : PlaneTree → α) :
    ∑ P : NonCrossingPartition n, f (whiteTree P) = ∑ t : SizedTree (n + 1), f t.1 := by
  let e := (Proposition4.nonCrossingPartitionEquiv n).trans
    (BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n)
  exact Fintype.sum_equiv e (fun P => f (whiteTree P)) (fun t => f t.1) (fun P => by
    congr 1
    exact Proposition4.whiteTree_eq_equivPlaneTree P)

/-- The partition normalizer is the tree normalizer with unit leaf weight. -/
public theorem partitionFunction_eq_treePartitionFunction_withUnitLeaf (w : ℕ → ℝ≥0) (n : ℕ) :
    partitionFunction w n =
      treePartitionFunction (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) (n + 1) := by
  unfold partitionFunction treePartitionFunction
  rw [← sum_comp_whiteTree (fun t =>
    treeWeight (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) t)]
  apply Finset.sum_congr rfl
  intro P _
  exact blockWeight_eq_treeWeight_whiteTree w P

/-- Proposition 6 for the finite normalizers and the laws on individual partitions. -/
public theorem proposition6_proof (w : ℕ → ℝ≥0) (h0 : w 0 = 1) {n : ℕ} (_hn : 1 ≤ n) :
    (0 < partitionFunction w n ↔ 0 < treePartitionFunction w (n + 1)) ∧
      ∀ P : NonCrossingPartition n, partitionLaw w n P = treeLaw w (n + 1) (whiteTree P) := by
  have hwith : BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w = w := by
    unfold BGW.Combinatorics.NonCrossingPartition.withUnitLeaf
    rw [← h0, Function.update_eq_self]
  have hZ : partitionFunction w n = treePartitionFunction w (n + 1) := by
    rw [partitionFunction_eq_treePartitionFunction_withUnitLeaf, hwith]
  constructor
  · rw [hZ]
  · intro P
    unfold partitionLaw treeLaw
    rw [hZ, blockWeight_eq_treeWeight_whiteTree, hwith]

end SimplyGeneratedNoncrossingPartitions.Proposition6
