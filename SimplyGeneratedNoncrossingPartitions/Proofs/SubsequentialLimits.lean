/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.CompactTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.PathClock
import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition20
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxBrownian
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxStable
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxFinite
import BGW.StableTrees.StableExcursionPathRegularity

/-! # Deterministic convergence along subsequences with a stable excursion limit -/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology BGW BGW.Laminations
open BGW.Laminations.SimplyGeneratedNoncrossingPartition hiding childIndex

namespace SimplyGeneratedNoncrossingPartitions.SubsequentialLimits

open CompactTransport Proposition20

noncomputable section

local notation "treeChild" =>
  BGW.Laminations.SimplyGeneratedNoncrossingPartition.childIndex

private def partitionRelation {n : ℕ} (P : NonCrossingPartition n) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ a b, IsConsecutive P a b ∧
    (p = (labelTime a, labelTime b) ∨ p = (labelTime b, labelTime a))} ∪
    vertexDiagonals (whiteTree P).increments

private theorem partitionRelation_symm {n : ℕ} (P : NonCrossingPartition n)
    (p : unitInterval × unitInterval) (hp : p ∈ partitionRelation P) :
    p.swap ∈ partitionRelation P := by
  rcases hp with ⟨a, b, hab, rfl | rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨a, b, hab, Or.inr rfl⟩
  · exact Or.inl ⟨a, b, hab, Or.inl rfl⟩
  · exact Or.inr ⟨i, rfl⟩

private theorem labelTime_eq_indexTime {n : ℕ} (a : Fin n) :
    labelTime a = indexTime n (a.val + 1) := by
  apply Subtype.ext
  exact (coe_indexTime (Nat.succ_le_of_lt a.isLt)).symm

private theorem wordLength_sub_one {n : ℕ} (P : NonCrossingPartition n) :
    (whiteTree P).increments.length - 1 = n := by
  simp [PlaneTree.length_increments, Proposition4.size_whiteTree]

private theorem boundaryPoint_indexTime_zero (n : ℕ) :
    (boundaryPoint (indexTime n 0) : ℂ) = 1 := by
  have he : indexTime n 0 = 0 := Subtype.ext (by rw [coe_indexTime (Nat.zero_le n)]; simp)
  rw [he]
  norm_num [boundaryPoint]

private theorem point_mem_chordUnion {n : ℕ} (P : NonCrossingPartition n) (a : Fin n) :
    vertexPoint n a ∈ chordUnion P := by
  have haa : IsConsecutive P a a :=
    ⟨le_rfl, P.1.mem_part (Finset.mem_univ a), Or.inl fun k _ h => (h.1.asymm h.2)⟩
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨a, mem_iUnion.mpr
    ⟨haa, left_mem_segment ℝ _ _⟩⟩⟩

private theorem image_partitionRelation {n : ℕ} (P : NonCrossingPartition n) :
    Subtype.val '' codedSet (partitionRelation P) = insert 1 (chordUnion P) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change w ∈ chord 0 0 ∪ ⋃ p ∈ partitionRelation P, chord p.1 p.2 at hw
    rcases hw with hw | hw
    · have hzero : (boundaryPoint (0 : unitInterval) : ℂ) = 1 := by
        norm_num [boundaryPoint]
      exact Or.inl (by simpa only [chord, mem_ofPred_eq, segment_same, mem_singleton_iff,
        hzero] using hw)
    · obtain ⟨p, hp, hw⟩ := mem_iUnion₂.mp hw
      rcases hp with ⟨a, b, hab, rfl | rfl⟩ | ⟨i, rfl⟩
      · refine Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hab, ?_⟩⟩⟩)
        rw [vertexPoint_eq_boundaryPoint, vertexPoint_eq_boundaryPoint]
        exact hw
      · refine Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hab, ?_⟩⟩⟩)
        rw [segment_symm, vertexPoint_eq_boundaryPoint, vertexPoint_eq_boundaryPoint]
        exact hw
      · have hlen : (whiteTree P).increments.length = n + 1 := by
          rw [PlaneTree.length_increments, Proposition4.size_whiteTree]
        have hb : i.val ≤ n := Nat.le_of_lt_succ (i.isLt.trans_le hlen.le)
        have hw' : (w : ℂ) = boundaryPoint (indexTime n i.val) := by
          simpa only [chord, mem_ofPred_eq, segment_same, mem_singleton_iff,
            wordLength_sub_one] using hw
        by_cases hi : i.val = 0
        · exact Or.inl (by rw [hw', hi, boundaryPoint_indexTime_zero])
        · let a : Fin n := ⟨i.val - 1, by omega⟩
          have ha : a.val + 1 = i.val := by dsimp [a]; omega
          rw [hw', ← ha, ← labelTime_eq_indexTime, ← vertexPoint_eq_boundaryPoint]
          exact Or.inr (point_mem_chordUnion P a)
  · rintro (rfl | hz)
    · have hv : (boundaryPoint (0 : unitInterval) : ℂ) = 1 := by
        norm_num [boundaryPoint]
      exact ⟨boundaryPoint 0, Or.inl (left_mem_segment ℝ _ _), hv⟩
    · simp only [chordUnion, mem_iUnion] at hz
      obtain ⟨a, b, hab, hz⟩ := hz
      rw [vertexPoint_eq_boundaryPoint, vertexPoint_eq_boundaryPoint] at hz
      obtain ⟨w, hw, rfl⟩ := (show z ∈ Subtype.val '' chord (labelTime a) (labelTime b) by
        rwa [image_chord])
      exact ⟨w, Or.inr (mem_iUnion₂.mpr
        ⟨(labelTime a, labelTime b), Or.inl ⟨a, b, hab, Or.inl rfl⟩, hw⟩), rfl⟩

private theorem partitionRelation_compacts {n : ℕ} (P : NonCrossingPartition n) :
    diskToComplex (codedCompactsOfRelation (partitionRelation P)) = toCompact n P := by
  apply NonemptyCompacts.ext
  rw [coe_diskToComplex]
  change Subtype.val '' closure (codedSet (partitionRelation P)) = insert 1 (chordUnion P)
  rw [← Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal.closure_image_eq,
    image_partitionRelation, (isCompact_insert_chordUnion P).isClosed.closure_eq]

private theorem vertex_getElem {t : PlaneTree} {j : ℕ} (hj : j < t.size) :
    t.vertices[j]? = some (vertex t j) := by
  have hj' : j < t.vertices.length := by simpa only [PlaneTree.length_vertices] using hj
  simp only [vertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]

private theorem pathDegree_eq_rootDegree {t s : PlaneTree} {j : ℕ} (hj : j < t.size)
    (hv : t.vertices[j]? = some (vertex t j)) (hs : t.fringe? (vertex t j) = some s) :
    pathDegree (lukasiewicz t) j = s.rootDegree := by
  have hd := congrArg (fun l : List (Option ℕ) => l[j]?)
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map, hv, hs, Option.map_some] at hd
  have hjd : j < t.degrees.length := by simpa only [PlaneTree.length_degrees] using hj
  rw [pathDegree_lukasiewicz t hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjd]
  rw [List.getElem?_eq_getElem hjd] at hd
  exact Option.some.inj (Option.some.inj hd.symm)

private theorem closingPair {t s : PlaneTree} {j : ℕ}
    (hv : t.vertices[j]? = some (vertex t j)) (hs : t.fringe? (vertex t j) = some s)
    (hk : 1 ≤ s.rootDegree) :
    IsClosingPair t.increments j (treeChild j s s.rootDegree) := by
  have hj : j < t.increments.length := by
    simpa only [PlaneTree.length_increments, PlaneTree.length_vertices] using
      (List.getElem?_eq_some_iff.mp hv).1
  have hm := (List.getElem?_eq_some_iff.mp (child_lookup hv hs hk le_rfl)).1
  rw [PlaneTree.length_vertices, ← PlaneTree.length_increments] at hm
  have hg := parent_increment hv hs
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hg
  have hstep := List.sum_take_succ t.increments j hj
  rw [hg] at hstep
  obtain ⟨he, hbefore⟩ := child_level hv hs hk le_rfl
  change (t.increments.take (treeChild j s s.rootDegree)).sum =
    (t.increments.take (j + 1)).sum - (s.rootDegree - 1 : ℕ) at he
  have he' : (t.increments.take (treeChild j s s.rootDegree)).sum =
      (t.increments.take j).sum := by
    rw [he, Nat.cast_sub hk, Nat.cast_one, hstep]
    omega
  refine ⟨by simp [BGW.Laminations.SimplyGeneratedNoncrossingPartition.childIndex],
    by omega, he', ?_⟩
  intro i hi him
  rw [he]
  exact hbefore i hi him

private theorem window_of_closingPair {x : List ℤ} {j m : ℕ}
    (h : IsClosingPair x j m) : IsChildInterval x j (j + 1) m := by
  obtain ⟨hjm, hm, he, hbefore⟩ := h
  refine ⟨Nat.le_succ _, hjm, hm, le_rfl, ?_, by omega⟩
  intro i hi him
  rcases hi.eq_or_lt with rfl | hi
  · exact he.le
  rcases him.eq_or_lt with rfl | him
  · exact le_rfl
  · exact (hbefore i hi him).le

private theorem sibling_window {t s : PlaneTree} {j r : ℕ}
    (hv : t.vertices[j]? = some (vertex t j)) (hs : t.fringe? (vertex t j) = some s)
    (hr : 1 ≤ r) (hk : r < s.rootDegree) :
    IsChildInterval t.increments (treeChild j s r) (treeChild j s r) (treeChild j s (r + 1)) := by
  have hk' : r + 1 ≤ s.rootDegree := hk
  have hjr : j + 1 ≤ treeChild j s r := by
    simp [BGW.Laminations.SimplyGeneratedNoncrossingPartition.childIndex]
  have hlm := (childIndex_lt hv hs hr (Nat.lt_succ_self r) hk').le
  have hm := (List.getElem?_eq_some_iff.mp (child_lookup hv hs (by omega) hk')).1
  rw [PlaneTree.length_vertices, ← PlaneTree.length_increments] at hm
  have he := (child_level hv hs hr hk.le).1
  obtain ⟨he', hbefore⟩ := child_level hv hs (by omega : 1 ≤ r + 1) hk'
  rw [Nat.cast_sub hr, Nat.cast_one] at he
  rw [Nat.add_sub_cancel] at he'
  refine ⟨le_rfl, hlm, by omega, Nat.le_succ _, ?_, ?_⟩
  · intro i hi him
    rcases him.eq_or_lt with rfl | him
    · exact le_rfl
    · exact (he' ▸ hbefore i (hjr.trans hi) him).le
  · change t.lukasiewicz (treeChild j s r) ≤ t.lukasiewicz (treeChild j s (r + 1)) + 1
    omega

private theorem labelTime_le {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    labelTime a ≤ labelTime b := by
  change ((a.val + 1 : ℕ) : ℝ) / n ≤ ((b.val + 1 : ℕ) : ℝ) / n
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hab) (Nat.cast_nonneg n)

private theorem consecutive_window {n : ℕ} {P : NonCrossingPartition n} {a b : Fin n}
    (hab : IsConsecutive P a b) :
    ∃ j, IsChildInterval (whiteTree P).increments j (a.val + 1) (b.val + 1) := by
  by_cases he : a = b
  · subst b
    exact ⟨a.val + 1, le_rfl, le_rfl, by rw [wordLength_sub_one]; omega, Nat.le_succ _,
      fun i hi him => by rw [hi.antisymm him], by omega⟩
  have ht := Proposition4.size_whiteTree P
  obtain ⟨j, r, hj, hr, hk, hdiag | hnext | hwrap⟩ :=
    (isConsecutive_iff_childIndices ht).mp hab
  · exact (he hdiag).elim
  · obtain ⟨hlt, ha, hb⟩ := hnext
    have hj' : j < (whiteTree P).size := by omega
    have hv := vertex_getElem hj'
    obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff _ _).mp (List.mem_of_getElem? hv)
    have hd := pathDegree_eq_rootDegree hj' hv hs
    rw [hd] at hlt
    rw [ha, hb, childIndex_lukasiewicz hv hs hr hlt.le,
      childIndex_lukasiewicz hv hs (by omega : 1 ≤ r + 1) hlt]
    exact ⟨_, sibling_window hv hs hr hlt⟩
  · obtain ⟨heq, ha, hb⟩ := hwrap
    have hj' : j < (whiteTree P).size := by omega
    have hv := vertex_getElem hj'
    obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff _ _).mp (List.mem_of_getElem? hv)
    have hd := pathDegree_eq_rootDegree hj' hv hs
    rw [hd] at heq
    have hpos : 1 ≤ s.rootDegree := by omega
    rw [ha, hb, childIndex_one hj' (hr.trans hk), heq,
      childIndex_lukasiewicz hv hs hpos le_rfl]
    exact ⟨j, window_of_closingPair (closingPair hv hs hpos)⟩

private theorem partitionRelation_window {n : ℕ} (P : NonCrossingPartition n)
    (p : unitInterval × unitInterval) (hp : p ∈ partitionRelation P) :
    ∃ j l m, IsChildInterval (whiteTree P).increments j l m ∧
      min p.1 p.2 = indexTime ((whiteTree P).increments.length - 1) l ∧
      max p.1 p.2 = indexTime ((whiteTree P).increments.length - 1) m := by
  rcases hp with ⟨a, b, hab, hp⟩ | ⟨i, rfl⟩
  · obtain ⟨j, hw⟩ := consecutive_window hab
    have hle := labelTime_le hab.1
    refine ⟨j, a.val + 1, b.val + 1, hw, ?_⟩
    rw [wordLength_sub_one]
    rcases hp with rfl | rfl
    · exact ⟨(min_eq_left hle).trans (labelTime_eq_indexTime a),
        (max_eq_right hle).trans (labelTime_eq_indexTime b)⟩
    · exact ⟨(min_eq_right hle).trans (labelTime_eq_indexTime a),
        (max_eq_left hle).trans (labelTime_eq_indexTime b)⟩
  · exact ⟨i.val, i.val, i.val,
      ⟨le_rfl, le_rfl, by have := i.isLt; omega, Nat.le_succ _,
        fun k hk hki => by rw [hk.antisymm hki], by omega⟩, min_self _, max_self _⟩

private theorem partitionRelation_closing {n : ℕ} (P : NonCrossingPartition n) (j : ℕ)
    (hj : j < (whiteTree P).increments.length) (h : (whiteTree P).increments[j] ≠ -1) :
    ∃ m, IsClosingPair (whiteTree P).increments j m ∧
      (indexTime ((whiteTree P).increments.length - 1) (j + 1),
       indexTime ((whiteTree P).increments.length - 1) m) ∈ partitionRelation P := by
  have hj' : j < (whiteTree P).size := by simpa only [PlaneTree.length_increments] using hj
  have hv := vertex_getElem hj'
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff _ _).mp (List.mem_of_getElem? hv)
  have hg := parent_increment hv hs
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hg
  have hk : 1 ≤ s.rootDegree := by omega
  have hc := closingPair hv hs hk
  have hm := hc.2.1
  rw [wordLength_sub_one] at hm
  have hjn : j < n := by have := hc.1; omega
  have hd := pathDegree_eq_rootDegree hj' hv hs
  have hdpos : 1 ≤ pathDegree (lukasiewicz (whiteTree P)) j := hd.symm ▸ hk
  have ht := Proposition4.size_whiteTree P
  obtain ⟨a, ha, -⟩ := exists_label_childIndex ht hjn (by omega : 1 ≤ 1) hdpos
  obtain ⟨b, hb, -⟩ := exists_label_childIndex ht hjn hdpos le_rfl
  have hab := (isConsecutive_iff_childIndices (P := P) (a := a) (b := b) ht).mpr
    ⟨j, _, hjn, hdpos, le_rfl, Or.inr (Or.inr ⟨rfl, ha, hb⟩)⟩
  rw [childIndex_one hj' hdpos] at ha
  rw [hd, childIndex_lukasiewicz hv hs hk le_rfl] at hb
  refine ⟨_, hc, Or.inl ⟨a, b, hab, Or.inl ?_⟩⟩
  rw [wordLength_sub_one, labelTime_eq_indexTime a, labelTime_eq_indexTime b, ha, hb]
  rfl

/-- Every compact subsequential limit of partitions with a regular walk limit is its coded union. -/
theorem eq_codedUnion {Z : Skorokhod.D 1 ℝ}
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : DenseJumpTimes Z) (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z)
    {L : NonemptyCompacts ℂ} {size : ℕ → ℕ}
    {P : ∀ k, NonCrossingPartition (size k)} {b : ℕ → ℝ}
    (h : IsSubsequentialLimit Z L size P b) :
    (L : Set ℂ) = codedUnion Z := by
  let x (k : ℕ) := (whiteTree (P k)).increments
  have ht (k : ℕ) : (whiteTree (P k)).size = size k + 1 := Proposition4.size_whiteTree (P k)
  have hsize : Tendsto (fun k => (x k).length) atTop atTop := by
    simpa only [x, PlaneTree.length_increments, ht, Function.comp_def] using
      (tendsto_add_atTop_nat 1).comp h.size_tendsto
  have hwalk := tendsto_stepPath_of_scaledPath h.size_tendsto ht h.scale_pos h.scale_tendsto
    h.path_tendsto
  have hnorm : Tendsto (fun k => 1 / b k) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h.scale_tendsto |>.congr fun k => (one_div (b k)).symm
  have hconv := tendsto_childRelations_stable Z x b
    (fun k => (whiteTree (P k)).isTreeExcursion_increments) h.scale_pos hwalk hsize hnorm
    hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal
    (R := fun k => partitionRelation (P k))
    (fun s ε hε => (approx_vertexDiagonals hsize s hε).mono
      fun _ ⟨p, hp, hdist⟩ => ⟨p, Or.inr hp, hdist⟩)
    (fun k => partitionRelation_symm (P k))
    (fun k => partitionRelation_closing (P k))
    (fun k => partitionRelation_window (P k))
  have hplane : Tendsto (fun k => toCompact (size k) (P k)) atTop
      (𝓝 (diskToComplex (cadlagCompacts Z))) :=
    (continuous_diskToComplex.continuousAt.tendsto.comp hconv).congr
      (fun k => partitionRelation_compacts (P k))
  rw [tendsto_nhds_unique h.compact_tendsto hplane, coe_diskToComplex,
    coe_cadlagCompacts Z hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal,
    image_cadlagCodedSet]

/-- Almost surely, the coded union identifies every compact subsequential limit simultaneously. -/
theorem ae_subsequentialLimit_eq_codedUnion (α : ℝ) (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)),
      ∀ L size P b, IsSubsequentialLimit Z L size P b → (L : Set ℂ) = codedUnion Z := by
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hα.1, hα.2.le⟩
  filter_upwards [StableTrees.levyExcLaw_endpoints_pos hα',
    ae_leftLim_le_levyExcLaw hα', ae_stableLaminationRegularity_levyExcLaw hα]
    with Z hends hjump hreg
  obtain ⟨hZ0, hZpos, hZ1, _⟩ := hends
  obtain ⟨hdense, hmin, hafter, hbefore, hlocal⟩ := hreg
  intro L size P b h
  exact eq_codedUnion hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal h

end

end SimplyGeneratedNoncrossingPartitions.SubsequentialLimits
