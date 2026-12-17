/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import BGW.Combinatorics.NonCrossing.TreeEquiv
public import BGW.Tree.Finite
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The sum over non-crossing partitions in a semiring

The partition moment of a sequence of weights `κ` is the sum over non-crossing partitions of the
product of the weights of the block sizes. It satisfies the first-return recurrence.
-/

@[expose] public section

namespace SimplyGeneratedNoncrossingPartitions.MomentFormula

open BGW
open BGW.Combinatorics (blockWord)
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators

noncomputable section

/-- The non-crossing partition sum for weights in a commutative semiring. -/
def partitionMoment {R : Type*} [CommSemiring R] (κ : ℕ → R) (n : ℕ) : R :=
  ∑ P : NonCrossingPartition n, ∏ B ∈ P.1.parts, κ B.card

/-- Give leaves weight one and give positive degrees their prescribed weights. -/
def unitLeaf {R : Type*} [One R] (κ : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => κ (n + 1)

private abbrev NC := BGW.Combinatorics.NonCrossingPartition

private theorem prod_word {R : Type*} [CommSemiring R] (κ : ℕ → R) {n : ℕ} (P : NC n) :
    ((blockWord P.1).map (unitLeaf κ)).prod = ∏ B ∈ P.1.parts, κ B.card := by
  classical
  let isMin (i : Fin n) : Prop := ∀ j ∈ P.1.part i, i ≤ j
  rw [blockWord, List.map_append, List.prod_append]
  simp only [List.map_ofFn, List.prod_ofFn, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, unitLeaf, mul_one, Function.comp_apply]
  change (∏ i : Fin n, unitLeaf κ (if isMin i then (P.1.part i).card else 0)) = _
  calc
    _ = ∏ i ∈ Finset.univ.filter isMin, unitLeaf κ (P.1.part i).card := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : isMin i
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
        rfl
    _ = _ := by
      symm
      refine Finset.prod_bij
        (fun B hB => B.min' (P.1.nonempty_of_mem_parts hB)) ?_ ?_ ?_ ?_
      · intro B hB
        have hp := P.1.part_eq_of_mem hB (B.min'_mem (P.1.nonempty_of_mem_parts hB))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMin, hp]
        exact fun j hj => B.min'_le j hj
      · intro B hB C hC he
        have h := congrArg P.1.part he
        rwa [P.1.part_eq_of_mem hB (B.min'_mem _),
          P.1.part_eq_of_mem hC (C.min'_mem _)] at h
      · intro i hi
        have hm : i ∈ P.1.part i := P.1.mem_part (Finset.mem_univ _)
        refine ⟨P.1.part i, P.1.part_mem.mpr (Finset.mem_univ _), le_antisymm ?_ ?_⟩
        · exact Finset.min'_le _ _ hm
        · exact (Finset.mem_filter.mp hi).2 _ (Finset.min'_mem _ _)
      · intro B hB
        rw [P.1.part_eq_of_mem hB (B.min'_mem _)]
        have hpos := Finset.card_pos.mpr (P.1.nonempty_of_mem_parts hB)
        cases hc : B.card with
        | zero => omega
        | succ k => rfl

private abbrev SizedTree (n : ℕ) := {t : PlaneTree // t.size = n}

private def degreeWeight {R : Type*} [CommMonoid R] (w : ℕ → R) (t : PlaneTree) : R :=
  (t.degrees.map w).prod

private theorem partitionMoment_eq_trees {R : Type*} [CommSemiring R] (κ : ℕ → R) (n : ℕ) :
    partitionMoment κ n = ∑ t : SizedTree (n + 1), degreeWeight (unitLeaf κ) t.1 := by
  let e : NonCrossingPartition n ≃ SizedTree (n + 1) :=
    (Equiv.refl (NC n)).trans (equivPlaneTree n)
  apply Fintype.sum_equiv e
  intro P
  let Q : NC n := ⟨P.1, P.2⟩
  change (∏ B ∈ Q.1.parts, κ B.card) = degreeWeight (unitLeaf κ) (equivPlaneTree n Q).1
  rw [degreeWeight, degrees_equivPlaneTree, prod_word]

private abbrev Children (n : ℕ) :=
  Σ c : Composition n, (i : Fin c.length) → SizedTree (c.blocksFun i)

private def assemble {n : ℕ} (x : Children n) : SizedTree (n + 1) :=
  ⟨PlaneTree.node (List.ofFn fun i => (x.2 i).1), by
    rw [PlaneTree.size_node, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply]
    simp_rw [show ∀ i, (x.2 i).1.size = x.1.blocksFun i from fun i => (x.2 i).2]
    rw [Composition.sum_blocksFun, Nat.add_comm]⟩

private theorem childSizes_assemble {n : ℕ} (x : Children n) :
    ((assemble x).1.children.map PlaneTree.size) = x.1.blocks := by
  simp only [assemble, PlaneTree.children_node, List.map_ofFn]
  exact (congrArg List.ofFn (funext fun i => (x.2 i).2)).trans (x.1.ofFn_blocksFun)

private theorem assemble_bijective (n : ℕ) :
    Function.Bijective (assemble (n := n)) := by
  constructor
  · rintro ⟨c, f⟩ ⟨d, g⟩ h
    have hc : c = d := by
      apply Composition.ext
      simpa only [childSizes_assemble] using
        congrArg (fun t : SizedTree (n + 1) => t.1.children.map PlaneTree.size) h
    subst d
    congr 1
    have hh := congrArg (fun t : SizedTree (n + 1) => t.1.children) h
    simp only [assemble, PlaneTree.children_node] at hh
    have hf := List.ofFn_injective hh
    exact funext fun i => Subtype.ext (congrFun hf i)
  · intro t
    let l := t.1.children
    let c : Composition n :=
      ⟨l.map PlaneTree.size, by
        intro k hk
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hk
        exact PlaneTree.size_pos s, by
        have h := PlaneTree.size_node l
        change (PlaneTree.node t.1.children).size = _ at h
        rw [PlaneTree.node_children, t.2] at h
        omega⟩
    let idx (i : Fin c.length) : Fin l.length := Fin.cast (List.length_map ..) i
    let f (i : Fin c.length) : SizedTree (c.blocksFun i) :=
      ⟨l.get (idx i), by simp [idx, c, Composition.blocksFun]⟩
    refine ⟨⟨c, f⟩, Subtype.ext ?_⟩
    change PlaneTree.node (List.ofFn fun i => l.get (idx i)) = t.1
    rw [show (List.ofFn fun i => l.get (idx i)) = l by
      apply List.ext_get
      · simp [c, Composition.length]
      · intro j hj hj'
        simp [idx]]
    exact PlaneTree.node_children t.1

private theorem weight_assemble {R : Type*} [CommMonoid R] (w : ℕ → R) {n : ℕ}
    (x : Children n) :
    degreeWeight w (assemble x).1 = w x.1.length * ∏ i, degreeWeight w (x.2 i).1 := by
  unfold assemble degreeWeight
  rw [PlaneTree.degrees_node, List.map_cons, List.prod_cons, List.length_ofFn,
    List.map_flatten, List.prod_flatten]
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

/-- The moment functional equation, in coefficient form. Each composition records the positive
sizes of the ordered subtrees at the root, and subtracting one gives the intervening gap sizes. -/
theorem partitionMoment_recurrence {R : Type*} [CommSemiring R] (κ : ℕ → R) (n : ℕ) :
    partitionMoment κ n = ∑ c : Composition n,
      unitLeaf κ c.length * ∏ i : Fin c.length, partitionMoment κ (c.blocksFun i - 1) := by
  classical
  rw [partitionMoment_eq_trees, ← Fintype.sum_equiv (Equiv.ofBijective _ (assemble_bijective n))
    (fun x => degreeWeight (unitLeaf κ) (assemble x).1)
    (fun t => degreeWeight (unitLeaf κ) t.1) (fun _ => rfl), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  simp only [weight_assemble]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun (i : Fin c.length) (t : SizedTree (c.blocksFun i)) => degreeWeight (unitLeaf κ) t.1)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [partitionMoment_eq_trees, Nat.sub_add_cancel (c.one_le_blocksFun i)]

end

end SimplyGeneratedNoncrossingPartitions.MomentFormula
