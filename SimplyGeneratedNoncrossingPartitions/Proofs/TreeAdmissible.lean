/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements

/-!
# Non-vacuity of the admissible tree sizes

If `w(0) > 0` and `w(k) > 0` for some `k ≥ 2`, the total weight of the plane trees with `n`
vertices is positive for infinitely many `n`, so limits along the admissible tree sizes are not
vacuous.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.TreeAdmissible

/-- The weight of a node is its root weight times the weights of its child subtrees. -/
theorem treeWeight_node (w : ℕ → ℝ≥0) (ts : List PlaneTree) :
    treeWeight w (PlaneTree.node ts) = w ts.length * (ts.map (treeWeight w)).prod := by
  rw [treeWeight, PlaneTree.degrees_node, List.map_cons, List.prod_cons,
    List.map_flatten, List.prod_flatten]
  simp only [List.map_map, Function.comp_def]
  rfl

/-- The weight of a one-vertex tree is the weight of a leaf. -/
@[simp] theorem treeWeight_leaf (w : ℕ → ℝ≥0) : treeWeight w PlaneTree.leaf = w 0 := by
  simp [treeWeight, PlaneTree.leaf]

/-- A chain with `k-1` new leaves and one continuation at every internal vertex. -/
def branchingChain (k : ℕ) : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | m + 1 => PlaneTree.node (List.replicate (k - 1) PlaneTree.leaf ++ [branchingChain k m])

/-- The `m`-th branching chain has `1 + k*m` vertices when `k` is positive. -/
@[simp] theorem size_branchingChain {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (branchingChain k m).size = 1 + k * m := by
  have hksub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  induction m with
  | zero => simp [branchingChain]
  | succ m ih =>
    simp only [branchingChain, PlaneTree.size_node, List.map_append, List.map_replicate,
      List.map_cons, List.map_nil, List.sum_append, List.sum_replicate, List.sum_cons,
      List.sum_nil, PlaneTree.size_leaf, ih, nsmul_eq_mul, Nat.add_zero, Nat.mul_succ,
      Nat.mul_zero, Nat.zero_add, Nat.cast_id]
    omega

/-- The branching chain has the weight determined by its leaves and internal vertices. -/
theorem treeWeight_branchingChain (w : ℕ → ℝ≥0) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    treeWeight w (branchingChain k m) = w 0 ^ ((k - 1) * m + 1) * w k ^ m := by
  induction m with
  | zero => simp [branchingChain]
  | succ m ih =>
    rw [branchingChain, treeWeight_node]
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil,
      treeWeight_leaf, ih, mul_one]
    have hlength : k - 1 + 1 + 0 = k := by omega
    rw [hlength]
    have hexponent : (k - 1) * (m + 1) + 1 = (k - 1) + ((k - 1) * m + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [hexponent, pow_add (w 0) (k - 1) ((k - 1) * m + 1), pow_succ (w k) m]
    ac_rfl

/-- The tree partition function is positive at sizes `1 + k*m`. -/
theorem treePartitionFunction_mul_pos (w : ℕ → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (h0 : 0 < w 0) (hwk : 0 < w k) (m : ℕ) :
    0 < treePartitionFunction w (1 + k * m) := by
  classical
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨⟨branchingChain k m, size_branchingChain hk m⟩, Finset.mem_univ _, ?_⟩
  rw [treeWeight_branchingChain w hk m]
  exact mul_pos (pow_pos h0 _) (pow_pos hwk _)

/-- Full non-vacuity statement for the tree-admissible-size filter. -/
theorem treeAdmissible_neBot_proof (w : ℕ → ℝ≥0) (h0 : 0 < w 0)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) : (treeAdmissible w).NeBot := by
  obtain ⟨k, hk, hwk⟩ := h2
  have hk1 : 1 ≤ k := by omega
  rw [SimplyGeneratedNoncrossingPartitions.treeAdmissible, ← frequently_mem_iff_neBot,
    frequently_atTop]
  intro n
  refine ⟨1 + k * n, ?_, treePartitionFunction_mul_pos w hk1 h0 hwk n⟩
  exact (Nat.le_mul_of_pos_left n (by omega)).trans (Nat.le_add_left _ _)

end SimplyGeneratedNoncrossingPartitions.TreeAdmissible
