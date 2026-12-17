/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.TreeDissection
public import BGW.Tree.FringeWalk
public import SimplyGeneratedNoncrossingPartitions.Proofs.DissectionChordTree
public import SimplyGeneratedNoncrossingPartitions.Proofs.ChordFunctional
public import SimplyGeneratedNoncrossingPartitions.Proofs.CompactTransport

/-! # The longest chord of a binary tree dissection -/

@[expose] public section

open BGW BGW.Laminations Set TopologicalSpace

namespace SimplyGeneratedNoncrossingPartitions.DissectionChord

open CompactTransport BinaryTrees

private theorem fringe_prefix {t s : PlaneTree} {i : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) :
    i + s.size ≤ t.size ∧ ∀ k ≤ s.size,
      t.increments.take (i + k) = t.increments.take i ++ s.increments.take k := by
  obtain ⟨rest, hrest⟩ := PlaneTree.increments_fringe_prefix hi hs
  have hit : i < t.size := by
    simpa using (List.getElem?_eq_some_iff.mp hi).1
  have hlen : (t.increments.take i).length = i := by simp [Nat.min_eq_left hit.le]
  have hfull : t.increments.take i ++ (s.increments ++ rest) = t.increments := by
    rw [hrest, List.take_append_drop]
  have hsize := congrArg List.length hfull
  simp only [List.length_append, PlaneTree.length_increments, hlen] at hsize
  refine ⟨by omega, fun k hk => ?_⟩
  conv_lhs => rw [← hfull]
  rw [List.take_append, hlen, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.take_append_of_le_length (by simpa using hk)]

/-- In depth-first order the first descent from a vertex is the end of its fringe traversal. -/
theorem fringe_isLevelSuccessor {t s : PlaneTree} {i : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) :
    IsLevelSuccessor t.increments i (i + s.size) := by
  obtain ⟨_, hp⟩ := fringe_prefix hi hs
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · rw [hp _ le_rfl, ← PlaneTree.length_increments s, List.take_length, List.sum_append,
      PlaneTree.sum_increments]
    ring
  · intro j hij hj
    have hj' : j - i < s.size := by omega
    have hsum := PlaneTree.sum_take_increments_nonneg s (i := j - i) (by simpa using hj')
    have hj'' : i + (j - i) = j := by omega
    have he := hp _ hj'.le
    rw [hj''] at he
    rw [he, List.sum_append]
    omega

private theorem levelSuccessor_unique {x : List ℤ} {i j k : ℕ}
    (hj : IsLevelSuccessor x i j) (hk : IsLevelSuccessor x i k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact (hk.2.2 _ hj.1 h hj.2.1).elim
  · exact h
  · exact (hj.2.2 _ hk.1 h hk.2.1).elim

/-- Each first-descent pair of a tree word spans the fringe subtree at its starting index. -/
theorem fringe_of_isLevelSuccessor {t : PlaneTree} {i j : ℕ}
    (hj : j ≤ t.increments.length) (h : IsLevelSuccessor t.increments i j) :
    ∃ u s, t.vertices[i]? = some u ∧ t.fringe? u = some s ∧ j = i + s.size := by
  have hij : i < j := by
    have hne : i ≠ j := by
      intro he
      have hh := h.2.1
      rw [he] at hh
      omega
    exact h.1.lt_of_ne hne
  have hi : i < t.vertices.length := by simpa using hij.trans_le hj
  let u := t.vertices[i]
  have hu : t.vertices[i]? = some u := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hu)
  exact ⟨u, s, hu, hs, levelSuccessor_unique h (fringe_isLevelSuccessor hu hs)⟩

private theorem count_increments (t : PlaneTree) : t.increments.count (-1) = t.degreeCount 0 := by
  unfold PlaneTree.increments PlaneTree.degreeCount
  have hinj : Function.Injective (fun d : ℕ => (d : ℤ) - 1) := by
    intro a b h
    change (a : ℤ) - 1 = (b : ℤ) - 1 at h
    omega
  simpa using List.count_map_of_injective t.degrees _ hinj 0

/-- A fringe chord cuts off its leaf count in the clock with one extra leaf. -/
theorem angularLength_fringe {t s : PlaneTree} {i N : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s)
    (hN : t.degreeCount 0 + 1 = N) :
    angularLength (excursionLeafTime t.increments i)
      (excursionLeafTime t.increments (i + s.size)) =
      ((min (s.degreeCount 0) (N - s.degreeCount 0) : ℕ) : ℝ) / N := by
  obtain ⟨hsize, hp⟩ := fringe_prefix hi hs
  have hcount : excursionLeafCount t.increments (i + s.size) =
      excursionLeafCount t.increments i + s.degreeCount 0 := by
    unfold excursionLeafCount
    rw [hp _ le_rfl, ← PlaneTree.length_increments s, List.take_length, List.count_append,
      count_increments]
  have hle : s.degreeCount 0 ≤ N := by
    have h := (List.take_sublist (i + s.size) t.increments).count_le (-1)
    change excursionLeafCount t.increments (i + s.size) ≤ _ at h
    rw [hcount, count_increments] at h
    omega
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hden : (t.degreeCount 0 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN
  have hdiff : (excursionLeafTime t.increments (i + s.size) : ℝ) -
      (excursionLeafTime t.increments i : ℝ) = (s.degreeCount 0 : ℝ) / N := by
    rw [coe_excursionLeafTime, coe_excursionLeafTime, count_increments, hden, hcount,
      Nat.cast_add, add_div, add_sub_cancel_left]
  have hcomp : 1 - (s.degreeCount 0 : ℝ) / N = ((N - s.degreeCount 0 : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub hle, sub_div, div_self hpos.ne']
  rw [angularLength, hdiff, abs_of_nonneg (by positivity), hcomp, min_div_div_right hpos.le]
  rw [Nat.cast_min]

private theorem fringe_le_maxSide (N : ℕ) (t : BinaryTree Unit) {u : List ℕ} {s : PlaneTree}
    (hs : (toPlane t).fringe? u = some s) :
    min (s.degreeCount 0) (N - s.degreeCount 0) ≤ maxSide N t := by
  induction t generalizing u with
  | nil =>
    cases u with
    | nil =>
      simp only [PlaneTree.fringe?_nil, Option.some.injEq] at hs
      rw [← hs, toPlane_degreeCount_zero]
      exact le_rfl
    | cons j u => simp [toPlane, PlaneTree.leaf] at hs
  | node a l r ihl ihr =>
    cases u with
    | nil =>
      simp only [PlaneTree.fringe?_nil, Option.some.injEq] at hs
      rw [← hs, toPlane_degreeCount_zero, maxSide]
      exact le_max_left _ _
    | cons j u =>
      cases j with
      | zero =>
        have hl : (toPlane l).fringe? u = some s := by
          simpa [toPlane, PlaneTree.fringe?_node_cons] using hs
        exact (ihl hl).trans ((le_max_left _ _).trans (le_max_right _ _))
      | succ j =>
        cases j with
        | zero =>
          have hr : (toPlane r).fringe? u = some s := by
            simpa [toPlane, PlaneTree.fringe?_node_cons] using hs
          exact (ihr hr).trans ((le_max_right _ _).trans (le_max_right _ _))
        | succ j => simp [toPlane] at hs

private theorem exists_fringe_maxSide (N : ℕ) (t : BinaryTree Unit) :
    ∃ u s, (toPlane t).fringe? u = some s ∧
      min (s.degreeCount 0) (N - s.degreeCount 0) = maxSide N t := by
  induction t with
  | nil => exact ⟨[], _, rfl, by simp [maxSide, BinaryTree.numLeaves]⟩
  | node a l r ihl ihr =>
    rw [maxSide]
    rcases max_choice (min (l.numLeaves + r.numLeaves) (N - (l.numLeaves + r.numLeaves)))
        (max (maxSide N l) (maxSide N r)) with h | h
    · exact ⟨[], _, rfl, by rw [h, toPlane_degreeCount_zero]; rfl⟩
    · rw [h]
      rcases max_choice (maxSide N l) (maxSide N r) with h' | h'
      · obtain ⟨u, s, hs, he⟩ := ihl
        exact ⟨0 :: u, s, by simpa [toPlane] using hs, he.trans h'.symm⟩
      · obtain ⟨u, s, hs, he⟩ := ihr
        exact ⟨1 :: u, s, by simpa [toPlane] using hs, he.trans h'.symm⟩

private def realTimes (p : unitInterval × unitInterval) : ℝ × ℝ := (p.1, p.2)

private noncomputable def walkTimes (x : List ℤ) : Finset (ℝ × ℝ) :=
  (finite_walkChordRelation x).toFinset.image realTimes

private theorem mem_walkTimes {x : List ℤ} {p : ℝ × ℝ} :
    p ∈ walkTimes x ↔ ∃ q ∈ walkChordRelation x, realTimes q = p := by
  simp [walkTimes]

private theorem boundaryPoint_eq_circlePoint (t : unitInterval) :
    (boundaryPoint t : ℂ) = circlePoint t := by
  change Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ)) =
    Complex.exp (-2 * Complex.I * Real.pi * ((t : ℝ) : ℂ))
  exact congrArg Complex.exp (by ring)

private theorem diskToComplex_walkCompacts (x : List ℤ) :
    diskToComplex (walkCompacts x) = finiteChordCompacts (walkTimes x) := by
  apply NonemptyCompacts.ext
  rw [coe_diskToComplex, coe_walkCompacts]
  change Subtype.val '' codedSet (walkChordRelation x) = finiteChordSet (walkTimes x)
  simp only [codedSet, image_union, image_iUnion, image_chord, segment_same, singleton_union,
    boundaryPoint_eq_circlePoint, show circlePoint ((0 : unitInterval) : ℝ) = 1 by
      norm_num [circlePoint], finiteChordSet]
  congr 1
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    exact ⟨realTimes p, mem_walkTimes.mpr ⟨p, hp, rfl⟩, hz⟩
  · rintro ⟨p, hp, hz⟩
    obtain ⟨q, hq, rfl⟩ := mem_walkTimes.mp hp
    exact ⟨q, hq, hz⟩

/-- The longest dissection chord has length equal to the largest smaller-side leaf fraction. -/
theorem chordFunctional_treeDissection_toPlane (N : ℕ) (hN : 2 ≤ N)
    (t : BinaryTree Unit) (ht : t.numLeaves = N - 1) :
    chordFunctional (diskToComplex (treeDissection (toPlane t))) = (maxSide N t : ℝ) / N := by
  let T := toPlane t
  let R := walkTimes T.increments
  have hleaf : T.degreeCount 0 + 1 = N := by
    rw [toPlane_degreeCount_zero, ht]
    omega
  have hR : ∀ p ∈ R, |p.2 - p.1| ≤ 1 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_walkTimes.mp hp
    exact abs_le.mpr ⟨by
      change -(1 : ℝ) ≤ (q.2 : ℝ) - (q.1 : ℝ)
      linarith [q.2.property.1, q.1.property.2], by
      change (q.2 : ℝ) - (q.1 : ℝ) ≤ 1
      linarith [q.2.property.2, q.1.property.1]⟩
  rw [← walkCompacts_eq_treeDissection, diskToComplex_walkCompacts,
    chordFunctional_finiteChordCompacts _ hR]
  let A := insert 0 ((fun p : ℝ × ℝ => angularLength p.1 p.2) '' (R : Set (ℝ × ℝ)))
  change sSup A = _
  have hA : A.Finite := (R.finite_toSet.image _).insert _
  apply le_antisymm
  · apply csSup_le ⟨0, mem_insert _ _⟩
    rintro a (ha | ⟨p, hp, rfl⟩)
    · subst a
      positivity
    obtain ⟨q, ⟨i, j, _, hj, hsucc, hq⟩, rfl⟩ := mem_walkTimes.mp hp
    obtain ⟨u, s, hu, hs, he⟩ := fringe_of_isLevelSuccessor hj hsucc
    subst j
    have hangle := angularLength_fringe hu hs hleaf
    have hbound := fringe_le_maxSide N t hs
    rcases hq with rfl | rfl
    · change angularLength (excursionLeafTime T.increments i)
        (excursionLeafTime T.increments (i + s.size)) ≤ _
      rw [hangle]
      gcongr
    · change angularLength (excursionLeafTime T.increments (i + s.size))
        (excursionLeafTime T.increments i) ≤ _
      rw [angularLength_comm, hangle]
      gcongr
  · obtain ⟨u, s, hs, he⟩ := exists_fringe_maxSide N t
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((PlaneTree.mem_vertices_iff T u).mpr ⟨s, hs⟩)
    have hsucc := fringe_isLevelSuccessor hi hs
    have hbound := (fringe_prefix hi hs).1
    let q := (excursionLeafTime T.increments i, excursionLeafTime T.increments (i + s.size))
    have hq : q ∈ walkChordRelation T.increments :=
      ⟨i, i + s.size, by have := s.size_pos; omega, by simpa using hbound, hsucc, Or.inl rfl⟩
    apply le_csSup hA.bddAbove
    apply mem_insert_of_mem
    exact ⟨realTimes q, mem_walkTimes.mpr ⟨q, hq, rfl⟩,
      (angularLength_fringe hi hs hleaf).trans (by rw [he])⟩

end SimplyGeneratedNoncrossingPartitions.DissectionChord
