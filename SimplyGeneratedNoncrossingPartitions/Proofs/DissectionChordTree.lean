/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.DFS
public import SimplyGeneratedNoncrossingPartitions.Proofs.BinaryTrees

/-! # Full binary trees as plane trees -/

@[expose] public section

open BGW

namespace SimplyGeneratedNoncrossingPartitions.DissectionChord

/-- Regard a binary tree as a plane tree with either zero or two children at each vertex. -/
def toPlane : BinaryTree Unit → PlaneTree
  | .nil => .leaf
  | .node _ l r => .node [toPlane l, toPlane r]

/-- The order and shape of a binary tree are recovered from its plane tree. -/
theorem toPlane_injective : Function.Injective toPlane := by
  intro t
  induction t with
  | nil =>
    intro s h
    cases s with
    | nil => rfl
    | node a l r => simp [toPlane, PlaneTree.leaf] at h
  | node a l r ihl ihr =>
    cases a
    intro s h
    cases s with
    | nil => simp [toPlane, PlaneTree.leaf] at h
    | node a l' r' =>
      cases a
      have hc := congrArg PlaneTree.children h
      have hp : toPlane l = toPlane l' ∧ toPlane r = toPlane r' := by
        simpa [toPlane] using hc
      rw [ihl hp.1, ihr hp.2]

/-- The range of the embedding consists exactly of plane trees with outdegrees zero and two. -/
theorem mem_range_toPlane_iff (t : PlaneTree) :
    t ∈ Set.range toPlane ↔ ∀ d ∈ t.degrees, d = 0 ∨ d = 2 := by
  constructor
  · rintro ⟨s, rfl⟩
    induction s with
    | nil => simp [toPlane, PlaneTree.leaf]
    | node a l r ihl ihr =>
      simp only [toPlane, PlaneTree.degrees_node, List.length_cons, List.length_nil,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      rintro d (rfl | hl | hr)
      · exact Or.inr rfl
      · exact ihl d hl
      · exact ihr d hr
  · induction t with
    | node ts ih =>
      intro h
      have hlen := h ts.length (by simp)
      have hchild (s : PlaneTree) (hs : s ∈ ts) : s ∈ Set.range toPlane :=
        ih s hs fun d hd => h d (by
          simp only [PlaneTree.degrees_node, List.mem_cons, List.mem_flatten, List.mem_map]
          exact Or.inr ⟨s.degrees, ⟨s, hs, rfl⟩, hd⟩)
      rcases hlen with h0 | h2
      · have : ts = [] := List.length_eq_zero_iff.mp h0
        subst ts
        exact ⟨.nil, rfl⟩
      · obtain ⟨l, r, rfl⟩ : ∃ l r, ts = [l, r] := by
          cases ts with
          | nil => simp at h2
          | cons l ts =>
            cases ts with
            | nil => simp at h2
            | cons r ts =>
              have ht : ts = [] := List.length_eq_zero_iff.mp (by simpa using h2)
              exact ⟨l, r, by rw [ht]⟩
        obtain ⟨l', rfl⟩ := hchild l (by simp)
        obtain ⟨r', rfl⟩ := hchild r (by simp)
        exact ⟨.node () l' r', rfl⟩

/-- The embedding preserves the number of leaves. -/
@[simp] theorem toPlane_degreeCount_zero (t : BinaryTree Unit) :
    (toPlane t).degreeCount 0 = t.numLeaves := by
  induction t with
  | nil => simp [toPlane, PlaneTree.leaf, PlaneTree.degreeCount, BinaryTree.numLeaves]
  | node a l r ihl ihr =>
    simp [toPlane, PlaneTree.degreeCount, BinaryTree.numLeaves, List.count_append,
      ← ihl, ← ihr]

end SimplyGeneratedNoncrossingPartitions.DissectionChord
