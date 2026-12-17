/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements

/-!
# The black tree and the white dual tree

The black tree of a partition is expressed from the white dual tree, and has the same number of
vertices.
-/

@[expose] public section

namespace SimplyGeneratedNoncrossingPartitions.Proposition4

open BGW BGW.Multitype.TwoType

private theorem part_eq {n : ℕ} (P : NonCrossingPartition n) {i j : Fin n}
    (h : i ∈ P.1.part j) : P.1.part i = P.1.part j :=
  (P.1.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ j)).mp h

private theorem outerMin_before_last {m : ℕ} (P : NonCrossingPartition (m + 1))
    (z : Fin (m + 1)) (hz : z ∈ P.1.part (Fin.last m))
    (hmin : ∀ x ∈ P.1.part (Fin.last m), z ≤ x) (x : Fin (m + 1)) :
    IsOuterMin P 0 (m + 1) x ↔ IsOuterMin P 0 z.1 x ∨ x = z := by
  have hlast : Fin.last m ∈ P.1.part z := by
    rw [part_eq P hz]
    exact P.1.mem_part (Finset.mem_univ _)
  have hz_not_inside : ∀ j k : Fin (m + 1), k ∈ P.1.part j → ¬ (j < z ∧ z < k) := by
    intro j k hk ⟨hj, hzk⟩
    have hparts : P.1.part j = P.1.part z := by
      by_cases he : k = Fin.last m
      · rw [he] at hk
        exact (part_eq P hk).symm.trans (part_eq P hlast)
      · have hklt : k < Fin.last m := lt_of_le_of_ne (Fin.le_last k) he
        exact P.2 _ (P.1.part_mem.mpr (Finset.mem_univ j))
          _ (P.1.part_mem.mpr (Finset.mem_univ z)) j z k (Fin.last m) hj hzk hklt
          (P.1.mem_part (Finset.mem_univ j)) hk (P.1.mem_part (Finset.mem_univ z)) hlast
    have hjmem : j ∈ P.1.part (Fin.last m) := by
      rw [← part_eq P hz, ← hparts]
      exact P.1.mem_part (Finset.mem_univ _)
    exact (not_le_of_gt hj) (hmin j hjmem)
  constructor
  · intro hx
    rcases lt_trichotomy x z with hxz | rfl | hzx
    · exact Or.inl ⟨hx.1, hxz, hx.2.2.1, fun j k hj hk h => hx.2.2.2 j k hj k.2 h⟩
    · exact Or.inr rfl
    · have hxl : x < Fin.last m := by
        apply lt_of_le_of_ne (Fin.le_last x)
        intro he
        have hmem : z ∈ P.1.part x := he ▸ hz
        exact (not_le_of_gt hzx) (hx.2.2.1 z hmem)
      exact False.elim (hx.2.2.2 z (Fin.last m) (Nat.zero_le _) (Fin.last m).2
        hlast ⟨hzx, hxl⟩)
  · rintro (hx | he)
    · refine ⟨hx.1, x.2, hx.2.2.1, fun j k hj _ hk ⟨hjx, hxk⟩ => ?_⟩
      rcases lt_trichotomy k z with hkz | he | hzk
      · exact hx.2.2.2 j k hj hkz hk ⟨hjx, hxk⟩
      · have hjmem : j ∈ P.1.part (Fin.last m) := by
          rw [← part_eq P hz, ← he, part_eq P hk]
          exact P.1.mem_part (Finset.mem_univ _)
        exact (not_le_of_gt (hjx.trans (show x < z from hx.2.1))) (hmin j hjmem)
      · exact hz_not_inside j k hk ⟨hjx.trans (show x < z from hx.2.1), hzk⟩
    · subst x
      refine ⟨Nat.zero_le _, z.2, ?_, fun j k _ _ hk => hz_not_inside j k hk⟩
      simpa only [part_eq P hz] using hmin

private theorem filter_append_singleton {α : Type*} [LinearOrder α]
    {l : List α} (hl : l.SortedLT) (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (z : α) (hz : z ∈ l) (hp : ∀ x, p x ↔ q x ∨ x = z) (hq : ∀ x, q x → x < z) :
    l.filter p = l.filter q ++ [z] := by
  apply (hl.pairwise.filter _).sortedLT.eq_of_mem_iff
  · apply List.Pairwise.sortedLT
    rw [List.pairwise_append]
    refine ⟨hl.pairwise.filter _, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact hq a (of_decide_eq_true (List.mem_filter.mp ha).2)
  · intro x
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_singleton, hp]
    constructor
    · rintro ⟨hx, hq | rfl⟩
      · exact Or.inl ⟨hx, hq⟩
      · exact Or.inr rfl
    · rintro (⟨hx, hq⟩ | rfl)
      · exact ⟨hx, Or.inl hq⟩
      · exact ⟨hz, Or.inr rfl⟩

private theorem mem_zip_tail {α : Type*} [LinearOrder α]
    {l : List α} (hs : l.SortedLT) {p : α × α} (hp : p ∈ l.zip l.tail) :
    p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 < p.2 ∧ ∀ x ∈ l, ¬ (p.1 < x ∧ x < p.2) := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    cases l with
    | nil => simp at hp
    | cons b bs =>
      obtain ⟨ha, hb⟩ := List.sortedLT_cons.mp hs
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨by simp, by simp, ha b (by simp), ?_⟩
        intro x hx ⟨hax, hxb⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (lt_irrefl _) hax
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (lt_irrefl _) hxb
        · exact (not_lt_of_gt ((List.sortedLT_cons.mp hb).1 x hx)) hxb
      · obtain ⟨h₁, h₂, hlt, hbetween⟩ := ih hb hp
        refine ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂, hlt, ?_⟩
        intro x hx h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (not_lt_of_gt (ha p.1 h₁)) h.1
        · exact hbetween x hx h

private theorem gap_spec {n : ℕ} (P : NonCrossingPartition n) {i : Fin n}
    {p : Fin n × Fin n} (hp : p ∈ blockGaps P i) :
    p.1 ∈ P.1.part i ∧ p.2 ∈ P.1.part i ∧ p.1 < p.2 ∧
      ∀ x ∈ P.1.part i, ¬ (p.1 < x ∧ x < p.2) := by
  simpa only [Finset.mem_sort] using mem_zip_tail (P.1.part i).sortedLT_sort hp

private def ClosedInterval {n : ℕ} (P : NonCrossingPartition n) (a b : ℕ) : Prop :=
  ∀ x y : Fin n, a ≤ x.1 → x.1 < b → x ∈ P.1.part y → a ≤ y.1 ∧ y.1 < b

private theorem gap_closed {n : ℕ} (P : NonCrossingPartition n) {i : Fin n}
    {p : Fin n × Fin n} (hp : p ∈ blockGaps P i) :
    ClosedInterval P (p.1.1 + 1) p.2.1 := by
  obtain ⟨h₁, h₂, _, hbetween⟩ := gap_spec P hp
  intro x y hx₁ hx₂ hxy
  have hxlt : p.1 < x := by omega
  have hxnot := fun h => hbetween x h ⟨hxlt, hx₂⟩
  have hy : y ∈ P.1.part y := P.1.mem_part (Finset.mem_univ _)
  have hPi := P.1.part_mem.mpr (Finset.mem_univ i)
  have hPy := P.1.part_mem.mpr (Finset.mem_univ y)
  constructor
  · rcases lt_trichotomy y p.1 with h | he | h
    · have hparts := P.2 _ hPy _ hPi y p.1 x p.2 h hxlt hx₂ hy hxy h₁ h₂
      exact False.elim (hxnot (hparts ▸ hxy))
    · have hmem : y ∈ P.1.part i := he ▸ h₁
      exact False.elim (hxnot (part_eq P hmem ▸ hxy))
    · omega
  · rcases lt_trichotomy y p.2 with h | he | h
    · exact h
    · have hmem : y ∈ P.1.part i := he ▸ h₂
      exact False.elim (hxnot (part_eq P hmem ▸ hxy))
    · have hparts := P.2 _ hPi _ hPy p.1 x p.2 y hxlt hx₂ h h₁ h₂ hxy hy
      exact False.elim (hxnot (hparts.symm ▸ hxy))

private theorem whiteSubtree_fuel_step {n : ℕ} (P : NonCrossingPartition n)
    (f a b : ℕ) (h : b - a < f) (hc : ClosedInterval P a b) :
    whiteSubtree P (f + 1) a b = whiteSubtree P f a b := by
  classical
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    rw [whiteSubtree, whiteSubtree]
    apply congrArg PlaneTree.node
    apply List.map_congr_left
    intro i hi
    have ho : IsOuterMin P a b i := of_decide_eq_true (List.mem_filter.mp hi).2
    apply congrArg PlaneTree.node
    apply List.map_congr_left
    intro p hp
    obtain ⟨h₁, h₂, hlt, _⟩ := gap_spec P hp
    have ha : a ≤ p.1.1 := ho.1.trans (ho.2.2.1 p.1 h₁)
    have hb : p.2.1 < b := (hc i p.2 ho.1 ho.2.1
      (part_eq P h₂ ▸ P.1.mem_part (Finset.mem_univ i))).2
    exact ih _ _ (by omega) (gap_closed P hp)

/-- The black tree has one root child for each block at the white dual root, in order. -/
theorem blackTree_eq_node_collapse {n : ℕ} (P : NonCrossingPartition n) :
    blackTree P = PlaneTree.node ((whiteDualTree P).children.map jsCollapseEven) := by
  cases n with
  | zero =>
    simp [blackTree, blackDualTree, whiteDualTree, whiteSubtree, PlaneTree.leaf, jsChain]
  | succ m =>
    classical
    let B := P.1.part (Fin.last m)
    have hB := P.1.nonempty_of_mem_parts (P.1.part_mem.2 (Finset.mem_univ (Fin.last m)))
    let z := B.min' hB
    have hz : z ∈ B := Finset.min'_mem _ _
    have hmin : ∀ x ∈ B, z ≤ x := fun x hx => Finset.min'_le B x hx
    have hparts : P.1.part z = B := part_eq P hz
    have houter := filter_append_singleton (List.sortedLT_finRange (m + 1))
      (IsOuterMin P 0 (m + 1)) (IsOuterMin P 0 z.1) z (List.mem_finRange z)
      (outerMin_before_last P z hz hmin) (fun x hx => hx.2.1)
    have hgap : blockGaps P z = blockGaps P (Fin.last m) := by
      simp only [blockGaps, hparts, B]
    change jsCollapseEven (PlaneTree.node (whiteSubtree P (m + 2) 0 z.1 ::
      (blockGaps P (Fin.last m)).map fun p => whiteSubtree P (m + 2) (p.1.1 + 1) p.2.1)) = _
    rw [jsCollapseEven_node, List.map_cons, jsChain, appendLastChild, ← jsCollapseEven_node]
    unfold whiteDualTree
    conv_rhs => rw [whiteSubtree, houter]
    simp only [PlaneTree.children_node, List.map_append, List.map_singleton, hgap]
    congr 2
    · rw [whiteSubtree, jsCollapseOdd_node, PlaneTree.children_node]
    · apply congrArg (fun ts => [jsCollapseEven (PlaneTree.node ts)])
      apply List.map_congr_left
      intro p hp
      exact whiteSubtree_fuel_step P (m + 1) _ _ (by have := p.2.2; omega)
        (gap_closed P hp)

/-- The white dual tree and the black tree count the same number of vertices. -/
theorem size_blackTree_eq_whiteDualTree {n : ℕ} (P : NonCrossingPartition n) :
    (blackTree P).size = (whiteDualTree P).size := by
  rw [blackTree_eq_node_collapse, PlaneTree.size_node, List.map_map]
  conv_rhs => rw [← PlaneTree.node_children (whiteDualTree P), PlaneTree.size_node]
  simp [Function.comp_def]

end SimplyGeneratedNoncrossingPartitions.Proposition4
