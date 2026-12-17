/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # The longest-chord functional -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

noncomputable section

/-- The largest angular length of a chord in a compact subset of the plane. -/
def chordFunctional (K : NonemptyCompacts ℂ) : ℝ :=
  Real.arccos (Metric.infDist 0 (K : Set ℂ)) / Real.pi

/-- The longest-chord functional is continuous for the Hausdorff metric. -/
theorem continuous_chordFunctional : Continuous chordFunctional := by
  exact Real.continuous_arccos.comp
    (TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const 0).continuous |>.div_const _

/-- The longest-chord functional is at most one half. -/
theorem chordFunctional_le_half (K : NonemptyCompacts ℂ) : chordFunctional K ≤ 1 / 2 := by
  rw [chordFunctional, div_le_iff₀ Real.pi_pos]
  calc
    Real.arccos (Metric.infDist 0 (K : Set ℂ)) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr
        (Metric.infDist_nonneg : 0 ≤ Metric.infDist (0 : ℂ) (K : Set ℂ))
    _ = 1 / 2 * Real.pi := by ring

/-- The unit-circle point parametrized by a real time. -/
def circlePoint (s : ℝ) : ℂ := Complex.exp (-2 * Complex.I * Real.pi * s)

/-- A parametrized unit-circle point has norm one. -/
@[simp] theorem norm_circlePoint (s : ℝ) : ‖circlePoint s‖ = 1 := by
  rw [circlePoint, Complex.norm_exp]
  simp

/-- The angular separation of two times, truncated to the shorter arc. -/
def angularLength (s t : ℝ) : ℝ := min |t - s| (1 - |t - s|)

private lemma midpoint_norm_sq_lineMap {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (u : ℝ) :
    ‖AffineMap.lineMap z w u‖ ^ 2 = ‖midpoint ℝ z w‖ ^ 2 +
      (u - 1 / 2) ^ 2 * ‖w - z‖ ^ 2 := by
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hw' : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]
    norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, invOf_eq_inv]
  norm_num
  linear_combination (1 / 2 - u) * hz' + (u - 1 / 2) * hw'

private lemma midpoint_norm_le_lineMap {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (u : ℝ) : ‖midpoint ℝ z w‖ ≤ ‖AffineMap.lineMap z w u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), midpoint_norm_sq_lineMap hz hw]
  have h : 0 ≤ (u - 1 / 2) ^ 2 * ‖w - z‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

private lemma circlePoint_re (s : ℝ) :
    (circlePoint s).re = Real.cos (2 * Real.pi * s) := by
  rw [circlePoint, show -2 * Complex.I * (Real.pi : ℂ) * (s : ℂ) =
    ((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simpa using Complex.exp_ofReal_mul_I_re (-(2 * Real.pi * s))

private lemma circlePoint_im (s : ℝ) :
    (circlePoint s).im = -Real.sin (2 * Real.pi * s) := by
  rw [circlePoint, show -2 * Complex.I * (Real.pi : ℂ) * (s : ℂ) =
    ((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simpa using Complex.exp_ofReal_mul_I_im (-(2 * Real.pi * s))

private lemma normSq_midpoint_circlePoint (s t : ℝ) :
    Complex.normSq (midpoint ℝ (circlePoint s) (circlePoint t)) =
      Real.cos (Real.pi * (t - s)) ^ 2 := by
  have hsub := Real.cos_sub (2 * Real.pi * s) (2 * Real.pi * t)
  rw [show 2 * Real.pi * s - 2 * Real.pi * t =
    -(2 * (Real.pi * (t - s))) by ring, Real.cos_neg] at hsub
  have htwo := Real.cos_two_mul (Real.pi * (t - s))
  rw [midpoint_eq_smul_add]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, circlePoint_re, circlePoint_im, invOf_eq_inv]
  norm_num
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s),
    Real.sin_sq_add_cos_sq (2 * Real.pi * t), hsub, htwo]

private lemma abs_cos_pi_mul_eq_cos_angularLength {s t : ℝ} (hst : |t - s| ≤ 1) :
    |Real.cos (Real.pi * |t - s|)| = Real.cos (Real.pi * angularLength s t) := by
  have hd : 0 ≤ |t - s| := abs_nonneg _
  rcases le_total |t - s| (1 / 2) with h | h
  · rw [angularLength, min_eq_left (by linarith), abs_of_nonneg]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · rw [angularLength, min_eq_right (by linarith), abs_of_nonpos]
    · rw [show Real.pi * (1 - |t - s|) = Real.pi - Real.pi * |t - s| by ring,
        Real.cos_pi_sub]
    · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])

private lemma angularLength_nonneg {s t : ℝ} (hst : |t - s| ≤ 1) :
    0 ≤ angularLength s t := by
  exact le_min (abs_nonneg _) (by linarith)

private lemma angularLength_le_half (s t : ℝ) : angularLength s t ≤ 1 / 2 := by
  rw [angularLength]
  rcases le_total |t - s| (1 - |t - s|) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

private lemma cos_angularLength_nonneg {s t : ℝ} (hst : |t - s| ≤ 1) :
    0 ≤ Real.cos (Real.pi * angularLength s t) := by
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · nlinarith [Real.pi_pos, angularLength_nonneg hst]
  · have h := angularLength_le_half s t
    nlinarith [Real.pi_pos]

/-- The midpoint of a unit-circle chord has the cosine of its angular length as its norm. -/
theorem norm_midpoint_circlePoint {s t : ℝ} (hst : |t - s| ≤ 1) :
    ‖midpoint ℝ (circlePoint s) (circlePoint t)‖ =
      Real.cos (Real.pi * angularLength s t) := by
  have hsq : ‖midpoint ℝ (circlePoint s) (circlePoint t)‖ ^ 2 =
      Real.cos (Real.pi * angularLength s t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_midpoint_circlePoint]
    have habs : Real.cos (Real.pi * (t - s)) = Real.cos (Real.pi * |t - s|) := by
      rcases le_total s t with h | h
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos (by linarith), show t - s = -(s - t) by ring,
          mul_neg, Real.cos_neg]
        congr 2
        ring
    rw [habs, ← abs_cos_pi_mul_eq_cos_angularLength hst, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (cos_angularLength_nonneg hst)).mp hsq

/-- The distance from the origin to a unit-circle chord is attained at its midpoint. -/
theorem infDist_zero_segment_circlePoint {s t : ℝ} (hst : |t - s| ≤ 1) :
    Metric.infDist 0 (segment ℝ (circlePoint s) (circlePoint t)) =
      Real.cos (Real.pi * angularLength s t) := by
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (x := (0 : ℂ))
      (midpoint_mem_segment (𝕜 := ℝ) (circlePoint s) (circlePoint t))
    simpa [dist_eq_norm, norm_midpoint_circlePoint hst] using h
  · rw [Metric.le_infDist ⟨circlePoint s, left_mem_segment ℝ _ _⟩]
    intro y hy
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [show dist 0 (AffineMap.lineMap (circlePoint s) (circlePoint t) u) =
      ‖AffineMap.lineMap (circlePoint s) (circlePoint t) u‖ by simp [dist_eq_norm],
      ← norm_midpoint_circlePoint hst]
    exact midpoint_norm_le_lineMap (norm_circlePoint _) (norm_circlePoint _) u

/-- The unit-circle chords indexed by a finite set of pairs of times, with one inserted. -/
def finiteChordSet (R : Finset (ℝ × ℝ)) : Set ℂ :=
  insert 1 (⋃ p ∈ R, segment ℝ (circlePoint p.1) (circlePoint p.2))

/-- A finite chord set contains the inserted point one. -/
theorem finiteChordSet_nonempty (R : Finset (ℝ × ℝ)) :
    (finiteChordSet R).Nonempty := ⟨1, mem_insert _ _⟩

/-- A finite chord set is compact. -/
theorem isCompact_finiteChordSet (R : Finset (ℝ × ℝ)) :
    IsCompact (finiteChordSet R) := by
  refine IsCompact.insert (R.isCompact_biUnion fun _ _ => ?_) 1
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- A finite union of unit-circle chords as a nonempty compact set. -/
def finiteChordCompacts (R : Finset (ℝ × ℝ)) : NonemptyCompacts ℂ where
  carrier := finiteChordSet R
  isCompact' := isCompact_finiteChordSet R
  nonempty' := finiteChordSet_nonempty R

private def finiteChordAngles (R : Finset (ℝ × ℝ)) : Finset ℝ :=
  insert 0 (R.image fun p => angularLength p.1 p.2)

private lemma finiteChordAngles_nonempty (R : Finset (ℝ × ℝ)) :
    (finiteChordAngles R).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩

private lemma infDist_zero_finiteChordSet (R : Finset (ℝ × ℝ))
    (hR : ∀ p ∈ R, |p.2 - p.1| ≤ 1) :
    Metric.infDist 0 (finiteChordSet R) =
      Real.cos (Real.pi * (finiteChordAngles R).max' (finiteChordAngles_nonempty R)) := by
  let A := finiteChordAngles R
  have hA : A.Nonempty := finiteChordAngles_nonempty R
  let M := A.max' hA
  change Metric.infDist 0 (finiteChordSet R) = Real.cos (Real.pi * M)
  have hMmem : M ∈ A := Finset.max'_mem A hA
  have hM0 : 0 ≤ M := Finset.le_max' A 0 (by simp [A, finiteChordAngles])
  have hMhalf : M ≤ 1 / 2 := by
    apply Finset.max'_le A hA
    intro a ha
    simp only [A, finiteChordAngles, Finset.mem_insert, Finset.mem_image] at ha
    obtain rfl | ⟨p, hp, rfl⟩ := ha
    · norm_num
    · exact angularLength_le_half _ _
  apply le_antisymm
  · simp only [A, finiteChordAngles, Finset.mem_insert, Finset.mem_image] at hMmem
    rcases hMmem with h | ⟨p, hp, h⟩
    · have hle := Metric.infDist_le_dist_of_mem (x := (0 : ℂ))
        (show 1 ∈ finiteChordSet R from mem_insert _ _)
      rw [h]
      simpa [dist_eq_norm] using hle
    · have hm : midpoint ℝ (circlePoint p.1) (circlePoint p.2) ∈ finiteChordSet R := by
        apply mem_insert_of_mem
        exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, midpoint_mem_segment _ _⟩⟩
      have hle := Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hm
      rw [← h]
      simpa [dist_eq_norm, norm_midpoint_circlePoint (hR p hp)] using hle
  · rw [Metric.le_infDist (finiteChordSet_nonempty R)]
    intro y hy
    simp only [finiteChordSet, mem_insert_iff, mem_iUnion] at hy
    rcases hy with rfl | ⟨p, hp, hy⟩
    · simpa [dist_eq_norm] using Real.cos_le_one (Real.pi * M)
    · have hp_le : angularLength p.1 p.2 ≤ M := by
        apply Finset.le_max' A
        simp only [A, finiteChordAngles, Finset.mem_insert, Finset.mem_image]
        exact Or.inr ⟨p, hp, rfl⟩
      have hc : Real.cos (Real.pi * M) ≤
          Real.cos (Real.pi * angularLength p.1 p.2) := by
        apply Real.cos_le_cos_of_nonneg_of_le_pi
        · exact mul_nonneg Real.pi_pos.le (angularLength_nonneg (hR p hp))
        · nlinarith [Real.pi_pos]
        · exact mul_le_mul_of_nonneg_left hp_le Real.pi_pos.le
      have hd := Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hy
      rw [infDist_zero_segment_circlePoint (hR p hp)] at hd
      exact hc.trans hd

/-- The functional of a finite union of chords is the maximum angular length, or zero. -/
theorem chordFunctional_finiteChordCompacts (R : Finset (ℝ × ℝ))
    (hR : ∀ p ∈ R, |p.2 - p.1| ≤ 1) :
    chordFunctional (finiteChordCompacts R) =
      sSup (insert 0 ((fun p => angularLength p.1 p.2) '' (R : Set (ℝ × ℝ)))) := by
  let A := finiteChordAngles R
  have hA : A.Nonempty := finiteChordAngles_nonempty R
  let M := A.max' hA
  have hM0 : 0 ≤ M := Finset.le_max' A 0 (by simp [A, finiteChordAngles])
  have hMhalf : M ≤ 1 / 2 := by
    apply Finset.max'_le A hA
    intro a ha
    simp only [A, finiteChordAngles, Finset.mem_insert, Finset.mem_image] at ha
    obtain rfl | ⟨p, hp, rfl⟩ := ha
    · norm_num
    · exact angularLength_le_half _ _
  have hinf := infDist_zero_finiteChordSet R hR
  change Real.arccos (Metric.infDist 0 (finiteChordSet R)) / Real.pi = _
  rw [hinf]
  change Real.arccos (Real.cos (Real.pi * M)) / Real.pi = _
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hM0) (by nlinarith [Real.pi_pos])]
  have hM : Real.pi * M / Real.pi = M := by field_simp
  rw [hM]
  calc
    M = sSup (A : Set ℝ) := hA.csSup_eq_max'.symm
    _ = sSup (insert 0 ((fun p => angularLength p.1 p.2) '' (R : Set (ℝ × ℝ)))) := by
      congr 1
      ext x
      simp [A, finiteChordAngles]

private def vertexTime {n : ℕ} (i : Fin n) : ℝ := (((i : ℕ) + 1 : ℕ) : ℝ) / n

private def consecutiveTimes {n : ℕ} (P : NonCrossingPartition n) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.univ.filter fun q : Fin n × Fin n => IsConsecutive P q.1 q.2).image
    fun q => (vertexTime q.1, vertexTime q.2)

private lemma mem_consecutiveTimes {n : ℕ} (P : NonCrossingPartition n) {p : ℝ × ℝ} :
    p ∈ consecutiveTimes P ↔
      ∃ i j : Fin n, IsConsecutive P i j ∧ p = (vertexTime i, vertexTime j) := by
  classical
  simp only [consecutiveTimes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, h, rfl⟩
    exact ⟨i, j, h, rfl⟩
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨(i, j), h, rfl⟩

private lemma vertexPoint_eq_circleTime {n : ℕ} (i : Fin n) :
    vertexPoint n i = circlePoint (vertexTime i) := by
  apply congrArg Complex.exp
  simp only [vertexTime]
  push_cast
  ring

private lemma abs_vertexTime_sub {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    |vertexTime j - vertexTime i| = (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) / n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hijR : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
  rw [vertexTime, vertexTime, div_sub_div_same]
  have hnonneg : 0 ≤ ((((j : ℕ) + 1 : ℕ) : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) / n := by
    apply div_nonneg _ hnR.le
    push_cast
    linarith
  rw [abs_of_nonneg hnonneg]
  congr 1
  push_cast
  ring

private lemma angularLength_vertexTime {n : ℕ} {P : NonCrossingPartition n}
    {i j : Fin n} (h : IsConsecutive P i j) :
    angularLength (vertexTime i) (vertexTime j) =
      min (((j : ℕ) - (i : ℕ) : ℝ) / n)
        (1 - (((j : ℕ) - (i : ℕ) : ℝ) / n)) := by
  rw [angularLength, abs_vertexTime_sub h.1]

private lemma consecutiveTimes_spec {n : ℕ} (P : NonCrossingPartition n) :
    ∀ p ∈ consecutiveTimes P, |p.2 - p.1| ≤ 1 := by
  intro p hp
  obtain ⟨i, j, h, rfl⟩ := (mem_consecutiveTimes P).mp hp
  rw [abs_vertexTime_sub h.1]
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_one hnR).mpr
  have hj : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.isLt
  have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
  linarith

private lemma finiteChordSet_consecutiveTimes {n : ℕ} (P : NonCrossingPartition n) :
    finiteChordSet (consecutiveTimes P) = (toCompact n P : Set ℂ) := by
  ext y
  change y ∈ finiteChordSet (consecutiveTimes P) ↔ y ∈ insert 1 (chordUnion P)
  simp only [finiteChordSet, chordUnion, mem_insert_iff, mem_iUnion]
  constructor
  · rintro (h | ⟨p, hp, hy⟩)
    · exact Or.inl h
    · obtain ⟨i, j, hc, rfl⟩ := (mem_consecutiveTimes P).mp hp
      refine Or.inr ⟨i, j, hc, ?_⟩
      simpa only [vertexPoint_eq_circleTime] using hy
  · rintro (h | ⟨i, j, hc, hy⟩)
    · exact Or.inl h
    · refine Or.inr ⟨(vertexTime i, vertexTime j), ?_, ?_⟩
      · exact (mem_consecutiveTimes P).mpr ⟨i, j, hc, rfl⟩
      · simpa only [vertexPoint_eq_circleTime] using hy

private lemma longestChord_set {n : ℕ} (P : NonCrossingPartition n) :
    insert 0 {x : ℝ | ∃ i j : Fin n, IsConsecutive P i j ∧
      x = min (((j : ℕ) - (i : ℕ) : ℝ) / n)
        (1 - (((j : ℕ) - (i : ℕ) : ℝ) / n))} =
      insert 0 ((fun p => angularLength p.1 p.2) ''
        (consecutiveTimes P : Set (ℝ × ℝ))) := by
  ext x
  simp only [mem_insert_iff, mem_ofPred_eq, mem_image, Finset.mem_coe]
  constructor
  · rintro (h | ⟨i, j, hc, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨(vertexTime i, vertexTime j), (mem_consecutiveTimes P).mpr
        ⟨i, j, hc, rfl⟩, ?_⟩
      exact angularLength_vertexTime hc
  · rintro (h | ⟨p, hp, hpx⟩)
    · exact Or.inl h
    · obtain ⟨i, j, hc, rfl⟩ := (mem_consecutiveTimes P).mp hp
      refine Or.inr ⟨i, j, hc, ?_⟩
      rw [← hpx]
      exact angularLength_vertexTime hc

/-- The longest chord of a partition is the chord functional of its compact set of chords. -/
theorem longestChord_eq_chordFunctional (n : ℕ) (P : NonCrossingPartition n) :
    longestChord n P = chordFunctional (toCompact n P) := by
  calc
    longestChord n P = sSup (insert 0 {x : ℝ | ∃ i j : Fin n, IsConsecutive P i j ∧
      x = min (((j : ℕ) - (i : ℕ) : ℝ) / n)
        (1 - (((j : ℕ) - (i : ℕ) : ℝ) / n))}) := rfl
    _ = sSup (insert 0 ((fun p => angularLength p.1 p.2) ''
        (consecutiveTimes P : Set (ℝ × ℝ)))) := congrArg sSup (longestChord_set P)
    _ = chordFunctional (finiteChordCompacts (consecutiveTimes P)) :=
      (chordFunctional_finiteChordCompacts _ (consecutiveTimes_spec P)).symm
    _ = chordFunctional (toCompact n P) := by
      congr 1
      ext y
      exact Set.ext_iff.mp (finiteChordSet_consecutiveTimes P) y

/-- Angular length is symmetric in its arguments. -/
theorem angularLength_comm (s t : ℝ) : angularLength s t = angularLength t s := by
  rw [angularLength, angularLength, abs_sub_comm]

end

end SimplyGeneratedNoncrossingPartitions
