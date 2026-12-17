/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import BGW.LocallyFinite.BridgeLaw
public import BGW.Tree.MarkedCount

/-! # Weighted offspring allocations -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions

/-- Offspring vectors of length `N` whose entries sum to `N - 1`. -/
abbrev Allocation (N : ℕ) :=
  {x : Fin N → Fin (N + 1) // ∑ i, (x i).val + 1 = N}

namespace WeightedAllocations

/-- The product weight of an offspring allocation. -/
def allocationWeight (w : ℕ → ℝ≥0) {N : ℕ} (x : Allocation N) : ℝ≥0 :=
  ∏ i, w (x.1 i).val

/-- The entries of an allocation as a list. -/
def allocationList {N : ℕ} (x : Allocation N) : List ℕ :=
  List.ofFn fun i => (x.1 i).val

/-- The number of entries of an allocation equal to `k`. -/
def allocationCount (k : ℕ) {N : ℕ} (x : Allocation N) : ℕ :=
  (allocationList x).count k

/-- The number of entries of an allocation lying in `A`. -/
noncomputable def allocationCountSet (A : Set ℕ) {N : ℕ} (x : Allocation N) : ℕ :=
  by classical exact (allocationList x).countP (fun k => decide (k ∈ A))

/-- Allocations are precisely the bridge count vectors, with bounded entries. -/
noncomputable def allocationEquivCountBridges (N : ℕ) : Allocation N ≃ countBridges N := by
  classical
  let toAlloc : countBridges N → Allocation N := fun y => by
    refine ⟨fun i => ⟨y.1 i, ?_⟩, ?_⟩
    · have hi : y.1 i ≤ ∑ j, y.1 j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hsum := y.2
      change ∑ j, y.1 j + 1 = N at hsum
      omega
    · exact y.2
  exact {
    toFun := fun x => ⟨fun i => (x.1 i).val, x.2⟩
    invFun := toAlloc
    left_inv := fun x => by
      apply Subtype.ext
      funext i
      exact Fin.ext rfl
    right_inv := fun y => by
      apply Subtype.ext
      funext i
      rfl
  }

noncomputable instance allocationFintype (N : ℕ) : Fintype (Allocation N) := by
  classical exact inferInstance

/-- The product weight coerces to the corresponding extended nonnegative real product. -/
@[simp] theorem coe_allocationWeight (w : ℕ → ℝ≥0) {N : ℕ} (x : Allocation N) :
    (allocationWeight w x : ℝ≥0∞) = ∏ i, (w (x.1 i).val : ℝ≥0∞) := by
  simp [allocationWeight]

/-- The weight of a step word associated with an allocation is the allocation weight. -/
theorem wordACount_allocationStepWord (A : Set ℕ) {N : ℕ} (x : Allocation N) :
    wordACount A (stepWord fun i => (x.1 i).val) = allocationCountSet A x := by
  unfold wordACount stepWord allocationCountSet allocationList
  rw [List.ofFn_comp' (fun i : Fin N => (x.1 i).val) (fun n : ℕ => (n : ℤ) - 1),
    List.countP_map]
  congr 1
  funext k
  simp

/-- The marked count for a singleton is the ordinary count. -/
theorem treeACount_singleton (k : ℕ) (t : PlaneTree) :
    PlaneTree.treeACount {k} t = t.degrees.count k := by
  simp only [PlaneTree.treeACount, List.count_eq_countP, Set.mem_singleton_iff]
  congr 1

/-- The marked allocation count for a singleton is the ordinary count. -/
theorem allocationCountSet_singleton (k : ℕ) {N : ℕ} (x : Allocation N) :
    allocationCountSet {k} x = allocationCount k x := by
  simp only [allocationCountSet, allocationCount, List.count_eq_countP,
    Set.mem_singleton_iff]
  congr 1

/-- The tree weight in `ℝ≥0∞` is the product weight of random-trees-lean. -/
theorem coe_treeWeight (w : ℕ → ℝ≥0) (t : PlaneTree) :
    (treeWeight w t : ℝ≥0∞) = PlaneTree.weight (fun k => (w k : ℝ≥0∞)) t := by
  simp only [treeWeight, PlaneTree.weight]
  induction t.degrees with
  | nil => simp
  | cons k ks ih => simp [ih]

/-- A rotation-invariant test function transports the weighted cycle lemma to allocations. -/
theorem allocationWeight_mul_eq (w : ℕ → ℝ≥0) (N : ℕ) (g : List ℤ → ℝ≥0∞)
    (hg : ∀ x i, g (x.rotate i) = g x) :
    (∑ x : Allocation N,
        (allocationWeight w x : ℝ≥0∞) * g (stepWord fun i => (x.1 i).val)) =
      (N : ℝ≥0∞) * ∑ t : SizedTree N, (treeWeight w t.1 : ℝ≥0∞) * g t.1.increments := by
  let p : ℕ → ℝ≥0∞ := fun k => (w k : ℝ≥0∞)
  have hbridge := (tsum_shift_weight_mul p N g).trans
    (tsum_bridgeWords_walkWeight_mul p N g)
  simp_rw [coe_treeWeight]
  calc
    _ = ∑' x : Allocation N,
        (∏ i, p (x.1 i).val) * g (stepWord fun i => (x.1 i).val) := by
      simp only [tsum_fintype, coe_allocationWeight, p]
    _ = ∑' y : countBridges N, (∏ i, p (y.1 i)) * g (stepWord y.1) := by
      rw [← (allocationEquivCountBridges N).tsum_eq]
      apply tsum_congr
      intro x
      rfl
    _ = ∑' ω : Fin N → ℕ, Set.indicator (countBridges N)
        (fun ω => (∏ i, p (ω i)) * g (stepWord ω)) ω :=
      tsum_subtype (countBridges N)
        (fun ω : Fin N → ℕ => (∏ i, p (ω i)) * g (stepWord ω))
    _ = ∑' q : SizedTree N × Fin N,
        PlaneTree.weight p q.1.1 * g (q.1.1.increments.rotate q.2) := hbridge.symm
    _ = (N : ℝ≥0∞) * ∑' t : SizedTree N,
        PlaneTree.weight p t.1 * g t.1.increments := by
      rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      simp_rw [hg]
      simp [tsum_fintype]
    _ = _ := by rw [tsum_fintype]

/-- The total allocation weight is `N` times the tree partition function. -/
theorem allocationWeight_sum_eq (w : ℕ → ℝ≥0) (N : ℕ) :
    (∑ x : Allocation N, allocationWeight w x : ℝ≥0∞) =
      (N : ℝ≥0∞) * (treePartitionFunction w N : ℝ≥0∞) := by
  simpa [treePartitionFunction] using
    allocationWeight_mul_eq w N (fun _ => 1) (fun _ _ => rfl)

/-- The total allocation weight as a nonnegative real identity. -/
theorem allocationWeight_sum (w : ℕ → ℝ≥0) (N : ℕ) :
    (∑ x : Allocation N, allocationWeight w x) =
      (N : ℝ≥0) * treePartitionFunction w N := by
  exact_mod_cast allocationWeight_sum_eq w N


/-- A count predicate transports the weighted cycle lemma to allocations. -/
theorem allocationWeight_countPredicate_eq (w : ℕ → ℝ≥0) (N k : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ x : Allocation N,
        if P (allocationCount k x) then (allocationWeight w x : ℝ≥0∞) else 0) =
      (N : ℝ≥0∞) * ∑ t : SizedTree N,
        if P (t.1.degrees.count k) then (treeWeight w t.1 : ℝ≥0∞) else 0 := by
  let g : List ℤ → ℝ≥0∞ := fun x => if P (wordACount {k} x) then 1 else 0
  have hg : ∀ x i, g (x.rotate i) = g x := by
    intro x i
    simp only [g, wordACount_rotate]
  have h := allocationWeight_mul_eq w N g hg
  simp_rw [g, wordACount_allocationStepWord, PlaneTree.wordACount_increments,
    allocationCountSet_singleton, treeACount_singleton] at h
  simpa only [mul_ite, mul_one, mul_zero] using h

/-- The nonnegative real form of the count-predicate cycle identity. -/
theorem allocationWeight_countPredicate (w : ℕ → ℝ≥0) (N k : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ x : Allocation N, if P (allocationCount k x) then allocationWeight w x else 0) =
      (N : ℝ≥0) * ∑ t : SizedTree N,
        if P (t.1.degrees.count k) then treeWeight w t.1 else 0 := by
  apply ENNReal.coe_injective
  push_cast
  simpa only [apply_ite, ENNReal.coe_zero] using allocationWeight_countPredicate_eq w N k P

end WeightedAllocations

end SimplyGeneratedNoncrossingPartitions
