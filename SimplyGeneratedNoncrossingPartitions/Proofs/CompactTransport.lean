/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import BGW.Laminations.Finite

/-! # Transport of compact laminations from the disk to the plane -/

@[expose] public section

open Set Topology TopologicalSpace BGW.Laminations

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.CompactTransport

/-- View a compact subset of the closed unit disk as a compact subset of the plane. -/
def diskToComplex (K : NonemptyCompacts ClosedDisk) : NonemptyCompacts ℂ :=
  K.map Subtype.val continuous_subtype_val

/-- The inclusion of disk compacts in plane compacts is continuous. -/
theorem continuous_diskToComplex : Continuous diskToComplex :=
  continuous_subtype_val.nonemptyCompacts_map

/-- The inclusion of disk compacts in plane compacts is a closed embedding. -/
theorem isClosedEmbedding_diskToComplex : IsClosedEmbedding diskToComplex :=
  Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal.nonemptyCompacts_map

/-- The carrier of the transported compact is the image under the disk inclusion. -/
theorem coe_diskToComplex (K : NonemptyCompacts ClosedDisk) :
    (diskToComplex K : Set ℂ) = Subtype.val '' (K : Set ClosedDisk) := rfl

/-- Every point of a transported compact lies in the closed unit disk. -/
theorem diskToComplex_subset (K : NonemptyCompacts ClosedDisk) :
    (diskToComplex K : Set ℂ) ⊆ Metric.closedBall 0 1 := by
  rintro _ ⟨z, _, rfl⟩
  exact z.property

/-- Regard a partition of this project as a partition of random-trees-lean. -/
abbrev asBGW {n : ℕ} (P : NonCrossingPartition n) :
    BGW.Combinatorics.NonCrossingPartition n := P

/-- The two boundary parametrizations agree at each finite label. -/
theorem vertexPoint_eq_boundaryPoint {n : ℕ} (i : Fin n) :
    vertexPoint n i = (boundaryPoint (labelTime i) : ℂ) := by
  unfold vertexPoint boundaryPoint labelTime
  push_cast
  ring_nf

/-- A disk chord maps onto the whole complex segment between its endpoints. -/
theorem image_chord (s t : unitInterval) :
    Subtype.val '' chord s t = segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hz
  · intro z hz
    have hzDisk := (convex_closedBall (0 : ℂ) 1).segment_subset
      (boundaryPoint s).property (boundaryPoint t).property hz
    exact ⟨⟨z, hzDisk⟩, hz, rfl⟩

private theorem part_eq {n : ℕ} (P : NonCrossingPartition n) {i j : Fin n}
    (hj : j ∈ P.1.part i) : P.1.part j = P.1.part i :=
  (P.1.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).mp hj

private theorem part_self {n : ℕ} (P : NonCrossingPartition n) (i : Fin n) :
    i ∈ P.1.part i :=
  P.1.mem_part (Finset.mem_univ i)

private theorem consecutive_of_successor {n : ℕ} (P : NonCrossingPartition n) (i : Fin n) :
    let j := cyclicSuccessor (P.1.part i) i
    IsConsecutive P i j ∨ IsConsecutive P j i := by
  dsimp only
  let B := P.1.part i
  have hB : B.Nonempty := ⟨i, part_self P i⟩
  by_cases h : (B.filter fun j => i < j).Nonempty
  · change IsConsecutive P i (cyclicSuccessor B i) ∨ IsConsecutive P (cyclicSuccessor B i) i
    rw [cyclicSuccessor_of_exists_gt h]
    have hj := Finset.mem_filter.mp (Finset.min'_mem _ h)
    refine Or.inl ⟨hj.2.le, hj.1, Or.inl ?_⟩
    intro k hk hkbetween
    exact hkbetween.2.not_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hk, hkbetween.1⟩))
  · change IsConsecutive P i (cyclicSuccessor B i) ∨ IsConsecutive P (cyclicSuccessor B i) i
    rw [cyclicSuccessor_of_not_exists_gt hB h]
    have hj := Finset.min'_mem _ hB
    have heq := part_eq P hj
    refine Or.inr ⟨Finset.min'_le _ _ (part_self P i), heq ▸ part_self P i, Or.inr ?_⟩
    rw [heq]
    intro k hk
    refine ⟨Finset.min'_le _ _ hk, le_of_not_gt fun hik => ?_⟩
    exact h ⟨k, Finset.mem_filter.mpr ⟨hk, hik⟩⟩

private theorem successor_of_consecutive {n : ℕ} {P : NonCrossingPartition n} {i j : Fin n}
    (hij : i < j) (h : IsConsecutive P i j) :
    cyclicSuccessor (P.1.part i) i = j ∨ cyclicSuccessor (P.1.part j) j = i := by
  rcases h with ⟨_, hj, hgap | hextreme⟩
  · left
    have hj' : j ∈ (P.1.part i).filter (fun k => i < k) := Finset.mem_filter.mpr ⟨hj, hij⟩
    have hne : ((P.1.part i).filter fun k => i < k).Nonempty := ⟨j, hj'⟩
    rw [cyclicSuccessor_of_exists_gt hne, Finset.min'_eq_iff]
    refine ⟨hj', fun k hk => le_of_not_gt fun hkj => ?_⟩
    exact hgap k (Finset.mem_filter.mp hk).1 ⟨(Finset.mem_filter.mp hk).2, hkj⟩
  · right
    rw [part_eq P hj]
    have hmax : ¬ ((P.1.part i).filter fun k => j < k).Nonempty := by
      rintro ⟨k, hk⟩
      exact (Finset.mem_filter.mp hk).2.not_ge (hextreme k (Finset.mem_filter.mp hk).1).2
    have hne : (P.1.part i).Nonempty := ⟨i, part_self P i⟩
    rw [cyclicSuccessor_of_not_exists_gt hne hmax, Finset.min'_eq_iff]
    exact ⟨part_self P i, fun k hk => (hextreme k hk).1⟩

private theorem chordUnion_eq_iUnion_successor {n : ℕ} (P : NonCrossingPartition n) :
    chordUnion P = ⋃ i : Fin n, segment ℝ (vertexPoint n i)
      (vertexPoint n (cyclicSuccessor (P.1.part i) i)) := by
  ext z
  simp only [chordUnion, mem_iUnion]
  constructor
  · rintro ⟨i, j, h, hz⟩
    rcases h.1.eq_or_lt with rfl | hij
    · refine ⟨i, ?_⟩
      rw [segment_same, mem_singleton_iff] at hz
      exact hz ▸ left_mem_segment ℝ _ _
    · rcases successor_of_consecutive hij h with hs | hs
      · exact ⟨i, hs.symm ▸ hz⟩
      · refine ⟨j, ?_⟩
        rw [hs, segment_symm]
        exact hz
  · rintro ⟨i, hz⟩
    rcases consecutive_of_successor P i with h | h
    · exact ⟨_, _, h, hz⟩
    · exact ⟨_, _, h, (segment_symm ℝ (vertexPoint n i) _).le hz⟩

private theorem image_codedSet (E : Set (unitInterval × unitInterval)) :
    Subtype.val '' codedSet E = insert 1
      (⋃ p ∈ E, segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)) := by
  simp only [codedSet, image_union, image_iUnion, image_chord, segment_same,
    singleton_union]
  have hzero : (boundaryPoint (0 : unitInterval) : ℂ) = 1 := by
    norm_num [boundaryPoint]
  rw [hzero]

/-- The finite chord coding of random-trees-lean gives `chordUnion` with the point `1` added. -/
theorem image_finiteCodedSet {n : ℕ} (P : NonCrossingPartition n) :
    Subtype.val '' codedSet (finiteChordRelation (asBGW P)) = insert 1 (chordUnion P) := by
  rw [image_codedSet, chordUnion_eq_iUnion_successor]
  simp only [finiteChordRelation, biUnion_range, vertexPoint_eq_boundaryPoint]

/-- The finite compact attached to a partition agrees with the transported disk compact. -/
theorem toCompact_eq_diskToComplex {n : ℕ} (P : NonCrossingPartition n) :
    toCompact n P = diskToComplex (finiteCompacts (asBGW P)) := by
  apply NonemptyCompacts.ext
  rw [coe_diskToComplex, coe_finiteCompacts, image_finiteCodedSet]
  rfl

/-- The image of the chords coded by a path in random-trees-lean is `codedUnion`. -/
theorem image_cadlagCodedSet (Z : BGW.Skorokhod.D 1 ℝ) :
    Subtype.val '' codedSet (cadlagChordRelation Z) = codedUnion Z := by
  rw [image_codedSet]
  change insert 1 (codedUnion Z) = codedUnion Z
  apply insert_eq_of_mem
  have hzero : (boundaryPoint (0 : unitInterval) : ℂ) = 1 := by
    norm_num [boundaryPoint]
  rw [← hzero]
  exact mem_iUnion.mpr ⟨(0, 0), mem_iUnion.mpr
    ⟨cadlagChordRelation_refl Z 0, left_mem_segment ℝ _ _⟩⟩

/-- The transported disk compact is the closure of the path's coded chord union. -/
theorem coe_diskToComplex_cadlagCompacts (Z : BGW.Skorokhod.D 1 ℝ) :
    (diskToComplex (cadlagCompacts Z) : Set ℂ) = closure (codedUnion Z) := by
  rw [coe_diskToComplex]
  change Subtype.val '' closure (codedSet (cadlagChordRelation Z)) = _
  rw [← Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal.closure_image_eq,
    image_cadlagCodedSet]

end SimplyGeneratedNoncrossingPartitions.CompactTransport
