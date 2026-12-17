/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition4
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition19

/-!
# Reconstruction of a partition from its Łukasiewicz path (Proposition 20)

The chords built from the Łukasiewicz path of the tree `𝒯°(P)` have the same union as the chords
of `P`.
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.Proposition20

private theorem vertices_getElem (t : PlaneTree) {j : ℕ} (hj : j < t.size) :
    t.vertices[j]? = some (vertex t j) := by
  rw [List.getElem?_eq_some_iff]
  have hj' : j < t.vertices.length := by simpa using hj
  exact ⟨hj', by simp only [vertex, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj', Option.getD_some]⟩

private theorem vertex_isVertex (t : PlaneTree) {j : ℕ} (hj : j < t.size) :
    t.IsVertex (vertex t j) :=
  (PlaneTree.mem_vertices_iff t _).mp (List.mem_of_getElem? (vertices_getElem t hj))

private theorem degree_at_fringe {t s : PlaneTree} {j : ℕ} {u : List ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s) :
    t.degrees.getD j 0 = s.rootDegree := by
  have he := congrArg (fun l : List (Option ℕ) => l[j]?)
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map, hj, Option.map_some, hs] at he
  have hd : t.degrees[j]? = some s.rootDegree := by
    cases hd : t.degrees[j]? <;> simp_all
  rw [List.getD_eq_getElem?_getD, hd]
  rfl

private theorem fringe_at_vertex (t : PlaneTree) {j : ℕ} (hj : j < t.size) :
    ∃ s : PlaneTree, t.fringe? (vertex t j) = some s := by
  exact (PlaneTree.mem_vertices_iff t _).mp
    (List.mem_of_getElem? (vertices_getElem t hj))

private theorem pathDegree_eq_rootDegree {t s : PlaneTree} {j : ℕ}
    (hj : j < t.size) (hs : t.fringe? (vertex t j) = some s) :
    pathDegree (lukasiewicz t) j = s.rootDegree := by
  rw [pathDegree_lukasiewicz t hj]
  exact degree_at_fringe (vertices_getElem t hj) hs

/-- A child index on a tree of size `n + 1` is at most `n`. -/
theorem childIndex_le {t : PlaneTree} {n j l : ℕ} (ht : t.size = n + 1)
    (hj : j + 1 ≤ n) (hl : 1 ≤ l) (hlk : l ≤ pathDegree (lukasiewicz t) j) :
    childIndex (lukasiewicz t) j l ≤ n := by
  have hjt : j < t.size := by omega
  have hlk' : l ≤ t.degrees.getD j 0 := by
    rwa [← pathDegree_lukasiewicz t hjt]
  obtain ⟨s, hs, hsn, -⟩ := proposition19_proof t ht j hj l hl hlk'
  have hne : l ≠ pathDegree (lukasiewicz t) j + 1 := by omega
  rw [childIndex, ite_eq_right hne]
  have hs' : IsLeast {m | j + 1 ≤ m ∧
      lukasiewicz t m = lukasiewicz t (j + 1) - ((l : ℤ) - 1)} s := by
    simpa only [Nat.cast_sub hl, Nat.cast_one] using hs
  rw [hs'.csInf_eq]
  exact hsn

private theorem childIndex_step {t s : PlaneTree} {j l : ℕ}
    (hj : t.vertices[j]? = some (vertex t j))
    (hs : t.fringe? (vertex t j) = some s) (hl : 1 ≤ l)
    (hlk : l + 1 ≤ s.rootDegree) :
    childIndex (lukasiewicz t) j (l + 1) = childIndex (lukasiewicz t) j l +
      (s.children.map PlaneTree.size).getD (l - 1) 0 := by
  rw [childIndex_lukasiewicz hj hs (by omega) hlk,
    childIndex_lukasiewicz hj hs hl (by omega)]
  have hlen : l - 1 < (s.children.map PlaneTree.size).length := by
    simpa only [List.length_map, PlaneTree.rootDegree] using (show l - 1 < s.rootDegree by omega)
  have hsum := List.sum_take_succ (s.children.map PlaneTree.size) (l - 1) hlen
  simp only [← List.map_take] at hsum
  rw [show l + 1 - 1 = (l - 1) + 1 by omega, hsum]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp only [Option.getD_some, List.getElem_map]
  omega

/-- Child indices are strictly increasing in their one-based child number. -/
theorem childIndex_strictMono {t : PlaneTree} {j l m : ℕ} (hj : j < t.size)
    (hl : 1 ≤ l) (hlm : l < m) (hm : m ≤ pathDegree (lukasiewicz t) j) :
    childIndex (lukasiewicz t) j l < childIndex (lukasiewicz t) j m := by
  obtain ⟨s, hs⟩ := fringe_at_vertex t hj
  have hjs := vertices_getElem t hj
  have hmr : m ≤ s.rootDegree := by rwa [← pathDegree_eq_rootDegree hj hs]
  have hmain : ∀ d : ℕ, l + d ≤ s.rootDegree →
      childIndex (lukasiewicz t) j l + d ≤ childIndex (lukasiewicz t) j (l + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have hd' : l + d ≤ s.rootDegree := by omega
      have hstep := childIndex_step hjs hs (show 1 ≤ l + d by omega)
        (show l + d + 1 ≤ s.rootDegree by omega)
      have hidx : l + d - 1 < (s.children.map PlaneTree.size).length := by
        simpa only [List.length_map, PlaneTree.rootDegree] using
          (show l + d - 1 < s.rootDegree by omega)
      have hpos : 0 < (s.children.map PlaneTree.size).getD (l + d - 1) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        simp only [Option.getD_some, List.getElem_map]
        exact PlaneTree.size_pos _
      rw [show l + (d + 1) = (l + d) + 1 by omega, hstep]
      have := ih hd'
      omega
  have h := hmain (m - l) (by omega)
  rw [show l + (m - l) = m by omega] at h
  omega

/-- The first child of vertex `j` has depth-first index `j + 1`. -/
theorem childIndex_one {t : PlaneTree} {j : ℕ} (hj : j < t.size)
    (hk : 1 ≤ pathDegree (lukasiewicz t) j) :
    childIndex (lukasiewicz t) j 1 = j + 1 := by
  obtain ⟨s, hs⟩ := fringe_at_vertex t hj
  have hroot : 1 ≤ s.rootDegree := by rwa [← pathDegree_eq_rootDegree hj hs]
  rw [childIndex_lukasiewicz (vertices_getElem t hj) hs (by omega) hroot]
  simp

/-- The wraparound child index returns to the first child. -/
theorem childIndex_degree_add_one (t : PlaneTree) (j : ℕ) :
    childIndex (lukasiewicz t) j (pathDegree (lukasiewicz t) j + 1) = j + 1 := by
  rw [childIndex, ite_eq_left rfl]

/-- A valid child index is positive. -/
theorem childIndex_pos {t : PlaneTree} {j l : ℕ} (hj : j < t.size)
    (hl : 1 ≤ l) (hlk : l ≤ pathDegree (lukasiewicz t) j) :
    0 < childIndex (lukasiewicz t) j l := by
  obtain ⟨s, hs⟩ := fringe_at_vertex t hj
  have hroot : l ≤ s.rootDegree := by rwa [← pathDegree_eq_rootDegree hj hs]
  rw [childIndex_lukasiewicz (vertices_getElem t hj) hs hl hroot]
  omega

/-- The vertex at a valid child index is the corresponding addressed child. -/
theorem vertex_childIndex {t : PlaneTree} {j l : ℕ} (hj : j < t.size)
    (hl : 1 ≤ l) (hlk : l ≤ pathDegree (lukasiewicz t) j) :
    vertex t (childIndex (lukasiewicz t) j l) = vertex t j ++ [l - 1] := by
  obtain ⟨s, hs⟩ := fringe_at_vertex t hj
  have hroot : l ≤ s.rootDegree := by rwa [← pathDegree_eq_rootDegree hj hs]
  exact vertex_childIndex_lukasiewicz (vertices_getElem t hj) hs hl hroot

/-- Every label is obtained by subtracting one from a valid child index. -/
theorem exists_childIndex {t : PlaneTree} {n : ℕ} (ht : t.size = n + 1) (i : Fin n) :
    ∃ j l : ℕ, j < n ∧ 1 ≤ l ∧ l ≤ pathDegree (lukasiewicz t) j ∧
      (i : ℕ) + 1 = childIndex (lukasiewicz t) j l := by
  have hi : 0 < (i : ℕ) + 1 := by omega
  have hit : (i : ℕ) + 1 < t.size := by
    have := i.isLt
    omega
  obtain ⟨x, hx, -⟩ := existsUnique_parent_child t hi hit
  rcases x with ⟨j, l⟩
  rcases hx with ⟨hjt, hl, hvertex⟩
  dsimp only at hjt hl hvertex
  obtain ⟨s, hs⟩ := fringe_at_vertex t hjt
  have hv : t.IsVertex (vertex t j ++ [l - 1]) := by
    rw [← hvertex]
    exact vertex_isVertex t hit
  have hlroot : l - 1 < s.rootDegree :=
    (PlaneTree.isVertex_append_singleton_iff hs (l - 1)).mp hv
  have hlk : l ≤ pathDegree (lukasiewicz t) j := by
    rw [pathDegree_eq_rootDegree hjt hs]
    omega
  have hvindex : vertex t (childIndex (lukasiewicz t) j l) = vertex t ((i : ℕ) + 1) := by
    rw [vertex_childIndex hjt hl hlk, hvertex]
  have hne : vertex t ((i : ℕ) + 1) ≠ [] := by rw [hvertex]; simp
  have hcit : childIndex (lukasiewicz t) j l < t.size := by
    by_contra h
    have hnone : t.vertices[childIndex (lukasiewicz t) j l]? = none :=
      List.getElem?_eq_none_iff.mpr (by simpa using h)
    have hempty : vertex t (childIndex (lukasiewicz t) j l) = [] := by
      simp [vertex, List.getD_eq_getElem?_getD, hnone]
    rw [hvindex] at hempty
    exact hne hempty
  have hci : (i : ℕ) + 1 = childIndex (lukasiewicz t) j l := by
    apply (PlaneTree.nodup_vertices t).eq_of_getElem?_eq (by simpa using hit)
    rw [vertices_getElem t hit, vertices_getElem t hcit, hvindex]
  have hjn : j < n := by
    have hformula := childIndex_lukasiewicz (vertices_getElem t hjt) hs hl
      (show l ≤ s.rootDegree by omega)
    rw [← hci] at hformula
    have := i.isLt
    omega
  exact ⟨j, l, hjn, hl, hlk, hci⟩

/-- A valid child index is the successor of a label, with the same boundary point. -/
theorem exists_label_childIndex {t : PlaneTree} {n j l : ℕ} (ht : t.size = n + 1)
    (hj : j < n) (hl : 1 ≤ l) (hlk : l ≤ pathDegree (lukasiewicz t) j) :
    ∃ i : Fin n, (i : ℕ) + 1 = childIndex (lukasiewicz t) j l ∧
      vertexPoint n i = Complex.exp (-2 * Complex.I * Real.pi *
        (childIndex (lukasiewicz t) j l : ℂ) / (n : ℂ)) := by
  have hle := childIndex_le ht (show j + 1 ≤ n by omega) hl hlk
  have hpos := childIndex_pos (show j < t.size by omega) hl hlk
  let i : Fin n := ⟨childIndex (lukasiewicz t) j l - 1, by omega⟩
  have hi : (i : ℕ) + 1 = childIndex (lukasiewicz t) j l := by
    dsimp [i]
    omega
  exact ⟨i, hi, by rw [vertexPoint, hi]⟩

private theorem mem_part_iff_parent_eq {n : ℕ} {P : NonCrossingPartition n}
    {a b : Fin n} {j l j' l' : ℕ} (ht : (whiteTree P).size = n + 1)
    (hj : j < n) (hl : 1 ≤ l) (hlk : l ≤ pathDegree (lukasiewicz (whiteTree P)) j)
    (ha : (a : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j l)
    (hj' : j' < n) (hl' : 1 ≤ l')
    (hlk' : l' ≤ pathDegree (lukasiewicz (whiteTree P)) j')
    (hb : (b : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j' l') :
    b ∈ P.1.part a ↔ j' = j := by
  constructor
  · intro hab
    have hp := (Proposition4.mem_part_iff_same_parent_whiteTree P a b).mp hab
    rw [ha, hb, vertex_childIndex (show j < (whiteTree P).size by omega) hl hlk,
      vertex_childIndex (show j' < (whiteTree P).size by omega) hl' hlk'] at hp
    simp only [List.dropLast_concat] at hp
    apply (PlaneTree.nodup_vertices (whiteTree P)).eq_of_getElem?_eq
      (by simpa only [PlaneTree.length_vertices] using
        (show j' < (whiteTree P).size by omega))
    rw [vertices_getElem (whiteTree P) (show j' < (whiteTree P).size by omega),
      vertices_getElem (whiteTree P) (show j < (whiteTree P).size by omega), hp]
  · intro hjj
    subst j'
    apply (Proposition4.mem_part_iff_same_parent_whiteTree P a b).mpr
    rw [ha, hb, vertex_childIndex (show j < (whiteTree P).size by omega) hl hlk,
      vertex_childIndex (show j < (whiteTree P).size by omega) hl' hlk']
    simp

private theorem exists_childIndex_of_mem_part {n : ℕ} {P : NonCrossingPartition n}
    {a c : Fin n} {j l : ℕ} (ht : (whiteTree P).size = n + 1)
    (hj : j < n) (hl : 1 ≤ l) (hlk : l ≤ pathDegree (lukasiewicz (whiteTree P)) j)
    (ha : (a : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j l)
    (hc : c ∈ P.1.part a) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ pathDegree (lukasiewicz (whiteTree P)) j ∧
      (c : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j r := by
  obtain ⟨j', r, hj', hr, hrk, hcr⟩ := exists_childIndex ht c
  have hjj := (mem_part_iff_parent_eq ht hj hl hlk ha hj' hr hrk hcr).mp hc
  subst j'
  exact ⟨r, hr, hrk, hcr⟩

private theorem isConsecutive_refl {n : ℕ} (P : NonCrossingPartition n) (a : Fin n) :
    IsConsecutive P a a := by
  refine ⟨le_rfl, by simp, Or.inl ?_⟩
  intro k hk
  omega

private theorem isConsecutive_childIndices_forward {n : ℕ} {P : NonCrossingPartition n}
    {a b : Fin n} (ht : (whiteTree P).size = n + 1)
    (hab : IsConsecutive P a b) :
    ∃ j l : ℕ, j < n ∧ 1 ≤ l ∧ l ≤ pathDegree (lukasiewicz (whiteTree P)) j ∧
      (a = b ∨
        (l < pathDegree (lukasiewicz (whiteTree P)) j ∧
          (a : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j l ∧
          (b : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j (l + 1)) ∨
        (l = pathDegree (lukasiewicz (whiteTree P)) j ∧
          (a : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j 1 ∧
          (b : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j l)) := by
  by_cases heq : a = b
  · obtain ⟨j, l, hj, hl, hlk, ha⟩ := exists_childIndex ht a
    exact ⟨j, l, hj, hl, hlk, Or.inl heq⟩
  obtain ⟨j, l, hj, hl, hlk, ha⟩ := exists_childIndex ht a
  obtain ⟨j', m, hj', hm, hmk, hb⟩ := exists_childIndex ht b
  have hmem : b ∈ P.1.part a := hab.2.1
  have hparent : j' = j :=
    (mem_part_iff_parent_eq ht hj hl hlk ha hj' hm hmk hb).mp hmem
  subst j'
  have habval : (a : ℕ) < (b : ℕ) := by
    have hle := hab.1
    have hne : (a : ℕ) ≠ (b : ℕ) := fun h => heq (Fin.ext h)
    omega
  have hlm : l < m := by
    by_contra h
    have hml : m < l := by
      by_cases he : m = l
      · subst m
        exact (heq (Fin.ext (by omega))).elim
      omega
    have hlt := childIndex_strictMono (show j < (whiteTree P).size by omega)
      hm hml hlk
    omega
  rcases hab.2.2 with hmid | houter
  · have hnext : m = l + 1 := by
      by_contra hne
      have hlmid : l + 1 < m := by omega
      obtain ⟨c, hc, -⟩ := exists_label_childIndex ht hj (show 1 ≤ l + 1 by omega)
        (show l + 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega)
      have hca : c ∈ P.1.part a :=
        (mem_part_iff_parent_eq ht hj hl hlk ha hj (show 1 ≤ l + 1 by omega)
          (show l + 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega) hc).mpr rfl
      have hac : (a : ℕ) < (c : ℕ) := by
        have := childIndex_strictMono (show j < (whiteTree P).size by omega) hl
          (show l < l + 1 by omega)
          (show l + 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega)
        omega
      have hcb : (c : ℕ) < (b : ℕ) := by
        have := childIndex_strictMono (show j < (whiteTree P).size by omega)
          (show 1 ≤ l + 1 by omega) hlmid hmk
        omega
      exact hmid c hca ⟨hac, hcb⟩
    subst m
    exact ⟨j, l, hj, hl, hlk, Or.inr (Or.inl ⟨by omega, ha, hb⟩)⟩
  · have hlone : l = 1 := by
      by_contra hne
      have hlgt : 1 < l := by omega
      obtain ⟨c, hc, -⟩ := exists_label_childIndex ht hj (by omega)
        (show 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega)
      have hca : c ∈ P.1.part a :=
        (mem_part_iff_parent_eq ht hj hl hlk ha hj (by omega)
          (show 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega) hc).mpr rfl
      have hca_lt : (c : ℕ) < (a : ℕ) := by
        have := childIndex_strictMono (show j < (whiteTree P).size by omega)
          (by omega) hlgt hlk
        omega
      have := houter c hca
      omega
    have hmdegree : m = pathDegree (lukasiewicz (whiteTree P)) j := by
      by_contra hne
      have hmlt : m < pathDegree (lukasiewicz (whiteTree P)) j := by omega
      obtain ⟨c, hc, -⟩ := exists_label_childIndex ht hj
        (show 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega) le_rfl
      have hca : c ∈ P.1.part a :=
        (mem_part_iff_parent_eq ht hj hl hlk ha hj
          (show 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega) le_rfl hc).mpr rfl
      have hbc : (b : ℕ) < (c : ℕ) := by
        have := childIndex_strictMono (show j < (whiteTree P).size by omega)
          hm hmlt le_rfl
        omega
      have := houter c hca
      omega
    subst l
    exact ⟨j, m, hj, hm, hmk, Or.inr (Or.inr ⟨hmdegree, ha, hb⟩)⟩

private theorem childIndex_mono {t : PlaneTree} {j l m : ℕ} (hj : j < t.size)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hm : m ≤ pathDegree (lukasiewicz t) j) :
    childIndex (lukasiewicz t) j l ≤ childIndex (lukasiewicz t) j m := by
  rcases hlm.eq_or_lt with heq | hlt
  · subst m
    exact le_rfl
  · exact (childIndex_strictMono hj hl hlt hm).le

private theorem isConsecutive_childIndices_backward {n : ℕ} {P : NonCrossingPartition n}
    {a b : Fin n} (ht : (whiteTree P).size = n + 1)
    (h : ∃ j l : ℕ, j < n ∧ 1 ≤ l ∧ l ≤ pathDegree (lukasiewicz (whiteTree P)) j ∧
      (a = b ∨
        (l < pathDegree (lukasiewicz (whiteTree P)) j ∧
          (a : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j l ∧
          (b : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j (l + 1)) ∨
        (l = pathDegree (lukasiewicz (whiteTree P)) j ∧
          (a : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j 1 ∧
          (b : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j l))) :
    IsConsecutive P a b := by
  obtain ⟨j, l, hj, hl, hlk, heq | hnext | hwrap⟩ := h
  · subst b
    exact isConsecutive_refl P a
  · obtain ⟨hlt, ha, hb⟩ := hnext
    have hbmem : b ∈ P.1.part a :=
      (mem_part_iff_parent_eq ht hj hl hlk ha hj (show 1 ≤ l + 1 by omega)
        (show l + 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega) hb).mpr rfl
    have haborder : a ≤ b := by
      have := childIndex_strictMono (show j < (whiteTree P).size by omega) hl
        (show l < l + 1 by omega)
        (show l + 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega)
      omega
    refine ⟨haborder, hbmem, Or.inl ?_⟩
    intro c hc hacbc
    obtain ⟨r, hr, hrk, hcr⟩ := exists_childIndex_of_mem_part ht hj hl hlk ha hc
    have hlr : l < r := by
      by_contra hnot
      have hrl : r < l := by
        by_cases heq : r = l
        · subst r
          have : a = c := Fin.ext (by omega)
          omega
        omega
      have := childIndex_strictMono (show j < (whiteTree P).size by omega)
        hr hrl hlk
      omega
    have hrl : r < l + 1 := by
      by_contra hnot
      have hnext : l + 1 < r := by
        by_cases heq : r = l + 1
        · subst r
          have : c = b := Fin.ext (by omega)
          omega
        omega
      have := childIndex_strictMono (show j < (whiteTree P).size by omega)
        (show 1 ≤ l + 1 by omega) hnext hrk
      omega
    omega
  · obtain ⟨hldegree, ha, hb⟩ := hwrap
    subst l
    have hbmem : b ∈ P.1.part a :=
      (mem_part_iff_parent_eq ht hj (by omega)
        (show 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega) ha hj hl hlk hb).mpr rfl
    have haborder : a ≤ b := by
      have := childIndex_mono (show j < (whiteTree P).size by omega) (by omega) hl hlk
      omega
    refine ⟨haborder, hbmem, Or.inr ?_⟩
    intro c hc
    obtain ⟨r, hr, hrk, hcr⟩ := exists_childIndex_of_mem_part ht hj (by omega)
      (show 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega) ha hc
    have hac : a ≤ c := by
      have := childIndex_mono (show j < (whiteTree P).size by omega) (by omega) hr hrk
      omega
    have hcb : c ≤ b := by
      have := childIndex_mono (show j < (whiteTree P).size by omega) hr hrk hlk
      omega
    exact ⟨hac, hcb⟩

/-- Consecutive labels are degenerate pairs, adjacent children, or the first and last child. -/
theorem isConsecutive_iff_childIndices {n : ℕ} {P : NonCrossingPartition n} {a b : Fin n}
    (ht : (whiteTree P).size = n + 1) :
    IsConsecutive P a b ↔
      ∃ j l : ℕ, j < n ∧ 1 ≤ l ∧ l ≤ pathDegree (lukasiewicz (whiteTree P)) j ∧
        (a = b ∨
          (l < pathDegree (lukasiewicz (whiteTree P)) j ∧
            (a : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j l ∧
            (b : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j (l + 1)) ∨
          (l = pathDegree (lukasiewicz (whiteTree P)) j ∧
            (a : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j 1 ∧
            (b : ℕ) + 1 = childIndex (lukasiewicz (whiteTree P)) j l)) :=
  ⟨isConsecutive_childIndices_forward ht, isConsecutive_childIndices_backward ht⟩

/-- Proposition 20: reconstruction from the Łukasiewicz path gives the same chord union. -/
theorem proposition20_proof {n : ℕ} (_hn : 1 ≤ n) (P : NonCrossingPartition n) :
    chordUnion P = pathChordUnion n (lukasiewicz (whiteTree P)) := by
  have ht : (whiteTree P).size = n + 1 := Proposition4.size_whiteTree P
  ext z
  constructor
  · intro hz
    simp only [chordUnion, Set.mem_iUnion] at hz
    obtain ⟨a, b, hab, hz⟩ := hz
    obtain ⟨j, l, hj, hl, hlk, heq | hnext | hwrap⟩ :=
      (isConsecutive_iff_childIndices ht).mp hab
    · subst b
      simp only [segment_same, Set.mem_singleton_iff] at hz
      obtain ⟨j, l, hj, hl, hlk, ha⟩ := exists_childIndex ht a
      have hpa : vertexPoint n a = Complex.exp (-2 * Complex.I * Real.pi *
          (childIndex (lukasiewicz (whiteTree P)) j l : ℂ) / (n : ℂ)) := by
        rw [vertexPoint, ha]
      simp only [pathChordUnion, Set.mem_iUnion]
      refine ⟨j, hj, l, ⟨hl, hlk⟩, ?_⟩
      rw [← hpa, hz]
      exact left_mem_segment ℝ _ _
    · obtain ⟨hlt, ha, hb⟩ := hnext
      have hpa : vertexPoint n a = Complex.exp (-2 * Complex.I * Real.pi *
          (childIndex (lukasiewicz (whiteTree P)) j l : ℂ) / (n : ℂ)) := by
        rw [vertexPoint, ha]
      have hpb : vertexPoint n b = Complex.exp (-2 * Complex.I * Real.pi *
          (childIndex (lukasiewicz (whiteTree P)) j (l + 1) : ℂ) / (n : ℂ)) := by
        rw [vertexPoint, hb]
      simp only [pathChordUnion, Set.mem_iUnion]
      exact ⟨j, hj, l, ⟨hl, hlk⟩, by rwa [← hpa, ← hpb]⟩
    · obtain ⟨hldegree, ha, hb⟩ := hwrap
      have hwrapidx : childIndex (lukasiewicz (whiteTree P)) j (l + 1) =
          childIndex (lukasiewicz (whiteTree P)) j 1 := by
        rw [hldegree, childIndex_degree_add_one,
          childIndex_one (show j < (whiteTree P).size by omega) (by omega)]
      have hpa : vertexPoint n a = Complex.exp (-2 * Complex.I * Real.pi *
          (childIndex (lukasiewicz (whiteTree P)) j (l + 1) : ℂ) / (n : ℂ)) := by
        rw [vertexPoint, ha, hwrapidx]
      have hpb : vertexPoint n b = Complex.exp (-2 * Complex.I * Real.pi *
          (childIndex (lukasiewicz (whiteTree P)) j l : ℂ) / (n : ℂ)) := by
        rw [vertexPoint, hb]
      simp only [pathChordUnion, Set.mem_iUnion]
      refine ⟨j, hj, l, ⟨hl, hlk⟩, ?_⟩
      rw [← hpa, ← hpb, segment_symm]
      exact hz
  · intro hz
    simp only [pathChordUnion, Set.mem_iUnion] at hz
    obtain ⟨j, hj, l, ⟨hl, hlk⟩, hz⟩ := hz
    simp only [chordUnion, Set.mem_iUnion]
    by_cases hlt : l < pathDegree (lukasiewicz (whiteTree P)) j
    · obtain ⟨a, ha, hpa⟩ := exists_label_childIndex ht hj hl hlk
      obtain ⟨b, hb, hpb⟩ := exists_label_childIndex ht hj (show 1 ≤ l + 1 by omega)
        (show l + 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega)
      have hab : IsConsecutive P a b := (isConsecutive_iff_childIndices ht).mpr
        ⟨j, l, hj, hl, hlk, Or.inr (Or.inl ⟨hlt, ha, hb⟩)⟩
      exact ⟨a, b, hab, by rwa [hpa, hpb]⟩
    · have hldegree : l = pathDegree (lukasiewicz (whiteTree P)) j := by omega
      obtain ⟨a, ha, hpa⟩ := exists_label_childIndex ht hj (by omega)
        (show 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j by omega)
      obtain ⟨b, hb, hpb⟩ := exists_label_childIndex ht hj hl hlk
      have hab : IsConsecutive P a b := (isConsecutive_iff_childIndices ht).mpr
        ⟨j, l, hj, hl, hlk, Or.inr (Or.inr ⟨hldegree, ha, hb⟩)⟩
      have hwrapidx : childIndex (lukasiewicz (whiteTree P)) j (l + 1) =
          childIndex (lukasiewicz (whiteTree P)) j 1 := by
        rw [hldegree, childIndex_degree_add_one,
          childIndex_one (show j < (whiteTree P).size by omega) (by omega)]
      refine ⟨a, b, hab, ?_⟩
      rw [hpa, hpb, segment_symm]
      rwa [← hwrapidx]

end SimplyGeneratedNoncrossingPartitions.Proposition20
