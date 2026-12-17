/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import BGW.Multitype.TwoType.NoncrossingPartitionCollapse

/-!
# Two-type weights and the Janson–Stefánsson bijection (Corollary 8)

The two-type weights of Proposition 7 give the law `ℚ^w` on plane trees once the trees are
transported by the Janson–Stefánsson bijection.
-/

open scoped NNReal ENNReal BigOperators
open BGW

namespace SimplyGeneratedNoncrossingPartitions
namespace Corollary8

private theorem zipWith_map_cons (we wo : ℕ → ℝ≥0) (i : ℕ) (t : PlaneTree) :
    List.zipWith (fun u k => if Even u.length then we k else wo k)
        (t.vertices.map fun u => i :: u) t.degrees =
      List.zipWith (fun u k => if Even u.length then wo k else we k)
        t.vertices t.degrees := by
  rw [List.zipWith_map_left]
  congr 1
  funext u k
  simp only [List.length_cons, Nat.even_add_one]
  split_ifs <;> simp_all

private theorem prod_zipWith_vertices_degrees (we wo : ℕ → ℝ≥0)
    (ts : List PlaneTree) (f : ℕ → ℕ) :
    (List.zipWith (fun u k => if Even u.length then we k else wo k)
      (ts.mapIdx (fun i t => t.vertices.map fun u => f i :: u)).flatten
      (ts.map PlaneTree.degrees).flatten).prod =
        (ts.map fun t => twoTypeWeight wo we t).prod := by
  induction ts generalizing f with
  | nil => simp
  | cons t ts ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.map_cons]
    rw [List.zipWith_append (by simp), List.prod_append, zipWith_map_cons]
    change twoTypeWeight wo we t * _ = _
    rw [List.prod_cons, ih]

private theorem twoTypeWeight_eq_parityWeights (we wo : ℕ → ℝ≥0) (t : PlaneTree) :
    twoTypeWeight we wo t =
        (BGW.Multitype.TwoType.parityWeights we wo t).1 ∧
      twoTypeWeight wo we t =
        (BGW.Multitype.TwoType.parityWeights we wo t).2 := by
  induction t with
  | node ts ih =>
    constructor
    · rw [twoTypeWeight, PlaneTree.vertices_node, PlaneTree.degrees_node,
        List.zipWith_cons_cons, List.prod_cons, prod_zipWith_vertices_degrees _ _ _
          (fun i : ℕ => i), BGW.Multitype.TwoType.parityWeights_even_node]
      simp only [List.length_nil, (show Even 0 from ⟨0, rfl⟩), ↓reduceIte]
      congr 1
      rw [List.map_congr_left fun s hs => (ih s hs).2]
    · rw [twoTypeWeight, PlaneTree.vertices_node, PlaneTree.degrees_node,
        List.zipWith_cons_cons, List.prod_cons, prod_zipWith_vertices_degrees _ _ _
          (fun i : ℕ => i), BGW.Multitype.TwoType.parityWeights_odd_node]
      simp only [List.length_nil, (show Even 0 from ⟨0, rfl⟩), ↓reduceIte]
      congr 1
      rw [List.map_congr_left fun s hs => (ih s hs).1]

open BGW.Multitype.TwoType

private theorem coe_treeWeight (w : ℕ → ℝ≥0) (t : PlaneTree) :
    (treeWeight w t : ℝ≥0∞) =
      BGW.PlaneTree.weight (fun k => (w k : ℝ≥0∞)) t := by
  unfold treeWeight BGW.PlaneTree.weight
  generalize t.degrees = ds
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons, List.prod_cons, ENNReal.coe_mul, ih]

/-- The collapsed two-type weight, with the leaf weight replaced by one. -/
public theorem twoTypeWeight_jansonStefansson (w : ℕ → ℝ≥0) {c : ℝ≥0}
    (hc : 0 < c) (t : PlaneTree) :
    twoTypeWeight (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) t =
      (c ^ t.size)⁻¹ * treeWeight
        (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) (jansonStefansson t) := by
  apply ENNReal.coe_inj.mp
  rw [ENNReal.coe_mul, coe_treeWeight]
  rw [(twoTypeWeight_eq_parityWeights _ _ t).1]
  have hodd : noncrossingPartitionWeights w c .odd = fun i => w (i + 1) := by
    funext i
    simp [noncrossingPartitionWeights,
      BGW.Combinatorics.NonCrossingPartition.withUnitLeaf]
  rw [← hodd]
  change (BGW.Multitype.TwoType.twoTypeWeight (noncrossingPartitionWeights w c)
    (⟨t, .even⟩ : TwoTypeTree) : ℝ≥0∞) = _
  rw [coe_twoTypeWeight_noncrossingPartition_jsCollapseEven w hc]

/-- With unit leaf weight, the collapsed two-type weight has the one-type weight. -/
public theorem twoTypeWeight_jansonStefansson_of_zero_eq_one (w : ℕ → ℝ≥0)
    (h0 : w 0 = 1) {c : ℝ≥0} (hc : 0 < c) (t : PlaneTree) :
    twoTypeWeight (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) t =
      (c ^ t.size)⁻¹ * treeWeight w (jansonStefansson t) := by
  rw [twoTypeWeight_jansonStefansson w hc]
  congr 2
  unfold BGW.Combinatorics.NonCrossingPartition.withUnitLeaf
  rw [← h0, Function.update_eq_self]

private def jsSizedTreeEquiv (n : ℕ) : SizedTree n ≃ SizedTree n where
  toFun t := ⟨jsCollapseEven t.1, by simpa using t.2⟩
  invFun t := ⟨jsExpandEven t.1, by simpa using t.2⟩
  left_inv t := Subtype.ext (jsExpandEven_jsCollapseEven t.1)
  right_inv t := Subtype.ext (jsCollapseEven_jsExpandEven t.1)

/-- The two-type and collapsed one-type partition functions differ by the size factor. -/
public theorem twoTypePartitionFunction_jansonStefansson (w : ℕ → ℝ≥0) {c : ℝ≥0}
    (hc : 0 < c) (n : ℕ) :
    twoTypePartitionFunction (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) n =
      (c ^ n)⁻¹ * treePartitionFunction
        (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) n := by
  classical
  unfold twoTypePartitionFunction treePartitionFunction
  rw [← Equiv.sum_comp (jsSizedTreeEquiv n)
    (fun t : SizedTree n => treeWeight
      (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) t.1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [twoTypeWeight_jansonStefansson w hc, t.2]
  rfl

/-- Corollary 8 for the two finite normalizations and their tree laws. -/
public theorem corollary8_proof (w : ℕ → ℝ≥0) (h0 : w 0 = 1) (c : ℝ≥0)
    (hc : 0 < c) {n : ℕ} (_hn : 1 ≤ n) :
    (0 < twoTypePartitionFunction (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) n ↔
      0 < treePartitionFunction w n) ∧
    ∀ T : PlaneTree, T.size = n →
      twoTypeLaw (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) n T =
        treeLaw w n (jansonStefansson T) := by
  have hwith : BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w = w := by
    unfold BGW.Combinatorics.NonCrossingPartition.withUnitLeaf
    rw [← h0, Function.update_eq_self]
  constructor
  · rw [twoTypePartitionFunction_jansonStefansson w hc, hwith]
    simp [pow_pos hc]
  · intro T hT
    unfold twoTypeLaw treeLaw
    rw [twoTypeWeight_jansonStefansson_of_zero_eq_one w h0 hc, hT,
      twoTypePartitionFunction_jansonStefansson w hc, hwith]
    exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero n hc.ne'))

end Corollary8
end SimplyGeneratedNoncrossingPartitions
