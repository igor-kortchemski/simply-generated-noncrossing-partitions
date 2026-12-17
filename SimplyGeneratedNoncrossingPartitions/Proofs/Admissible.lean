/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements

/-!
# Non-vacuity of the admissible sizes

If `w(k) > 0` for some `k ≥ 1`, the partition function is positive at every multiple of `k`,
through the partition of `[k m]` into `m` consecutive blocks of size `k`. Hence the filters of
admissible sizes, for weights and for sets of block sizes, are nontrivial.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Admissible

/-- The order-preserving equivalence between pairs and consecutive blocks of labels. -/
def consecutiveEquiv (k m : ℕ) : Fin m × Fin k ≃ Fin (k * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m k))

/-- Equality of consecutive-block indices on `Fin (k * m)`. -/
abbrev consecutiveSetoid (k m : ℕ) : Setoid (Fin (k * m)) where
  r a b := ((consecutiveEquiv k m).symm a).1 = ((consecutiveEquiv k m).symm b).1
  iseqv := {
    refl := fun _ => rfl
    symm := Eq.symm
    trans := Eq.trans
  }

/-- The finpartition into `m` consecutive blocks of `k` labels. -/
def consecutiveFinpartition (k m : ℕ) : Finpartition (Finset.univ : Finset (Fin (k * m))) := by
  classical exact Finpartition.ofSetoid (consecutiveSetoid k m)

/-- The consecutive-block finpartition is non-crossing. -/
theorem isNonCrossing_consecutiveFinpartition (k m : ℕ) :
    IsNonCrossing (consecutiveFinpartition k m) := by
  classical
  intro B hB C hC a b c d hab hbc _ haB hcB hbC _
  have hBa : (consecutiveFinpartition k m).part a = B :=
    Finpartition.part_eq_of_mem _ hB haB
  have hac : (consecutiveSetoid k m).r a c := by
    rw [← Finpartition.mem_part_ofSetoid_iff_rel]
    change c ∈ (consecutiveFinpartition k m).part a
    rw [hBa]
    exact hcB
  have hac' := congrArg Fin.val hac
  change (a : ℕ) / k = (c : ℕ) / k at hac'
  have habq : (a : ℕ) / k = (b : ℕ) / k := by
    apply le_antisymm
    · exact Nat.div_le_div_right hab.le
    · exact (Nat.div_le_div_right hbc.le).trans_eq hac'.symm
  have habr : (consecutiveSetoid k m).r a b := by
    apply Fin.ext
    exact habq
  have hbB : b ∈ B := by
    rw [← hBa]
    exact Finpartition.mem_part_ofSetoid_iff_rel.2 habr
  exact Finpartition.eq_of_mem_parts _ hB hC hbB hbC

/-- The non-crossing partition into `m` consecutive blocks of `k` labels. -/
def consecutivePartition (k m : ℕ) : NonCrossingPartition (k * m) :=
  ⟨consecutiveFinpartition k m, isNonCrossing_consecutiveFinpartition k m⟩

/-- Every part of the consecutive-block finpartition has `k` elements. -/
theorem card_consecutiveFinpartition_parts (k m : ℕ)
    (B : Finset (Fin (k * m))) (hB : B ∈ (consecutiveFinpartition k m).parts) : B.card = k := by
  classical
  obtain ⟨a, ha⟩ := (consecutiveFinpartition k m).nonempty_of_mem_parts hB
  let i : Fin m := ((consecutiveEquiv k m).symm a).1
  have hmem (x : Fin (k * m)) :
      x ∈ B ↔ (consecutiveSetoid k m).r a x := by
    rw [← Finpartition.part_eq_of_mem _ hB ha]
    unfold consecutiveFinpartition
    exact Finpartition.mem_part_ofSetoid_iff_rel (s := consecutiveSetoid k m) (a := a) (b := x)
  let e : B ≃ Fin k := {
    toFun := fun x => ((consecutiveEquiv k m).symm x.1).2
    invFun := fun j => ⟨consecutiveEquiv k m (i, j), (hmem _).2 (by apply Fin.ext; simp [i])⟩
    left_inv := by
      intro x
      apply Subtype.ext
      have hx : ((consecutiveEquiv k m).symm x.1).1 = i := by
        apply Fin.ext
        exact (congrArg Fin.val ((hmem x.1).1 x.2)).symm
      change consecutiveEquiv k m (i, ((consecutiveEquiv k m).symm x.1).2) = x.1
      rw [← hx]
      exact (consecutiveEquiv k m).apply_symm_apply x.1
    right_inv := by
      intro j
      simp
  }
  simpa using Fintype.card_congr e

/-- The consecutive-block partition has positive weight when `w(k)` is positive. -/
theorem blockWeight_consecutivePartition_pos (w : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < w k) (m : ℕ) :
    0 < blockWeight w (consecutivePartition k m) := by
  classical
  apply Finset.prod_pos
  intro B hB
  rw [card_consecutiveFinpartition_parts k m B hB]
  exact hk

/-- The partition function is positive at every multiple of a positive block size. -/
theorem partitionFunction_mul_pos (w : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < w k) (m : ℕ) :
    0 < partitionFunction w (k * m) := by
  classical
  apply Finset.sum_pos' (fun _ _ => zero_le)
  exact ⟨consecutivePartition k m, Finset.mem_univ _,
    blockWeight_consecutivePartition_pos w hk m⟩

/-- A constrained partition exists at every multiple of an allowed block size. -/
theorem constrained_mul_nonempty (A : Set ℕ) {k : ℕ} (hkA : k ∈ A) (m : ℕ) :
    (constrained A (k * m)).Nonempty := by
  classical
  refine ⟨consecutivePartition k m, ?_⟩
  simp only [constrained, Finset.mem_filter, Finset.mem_univ, true_and]
  intro B hB
  rw [card_consecutiveFinpartition_parts k m B hB]
  exact hkA

/-- Full non-vacuity statement for the admissible-size filter. -/
theorem admissible_neBot_proof (w : ℕ → ℝ≥0) (h : ∃ k, 1 ≤ k ∧ 0 < w k) :
    (admissible w).NeBot := by
  obtain ⟨k, hk, hwk⟩ := h
  rw [SimplyGeneratedNoncrossingPartitions.admissible, ← frequently_mem_iff_neBot,
    frequently_atTop]
  intro n
  exact ⟨k * n, Nat.le_mul_of_pos_left n hk, partitionFunction_mul_pos w hwk n⟩

/-- Full non-vacuity statement for the constrained-size filter. -/
theorem constrainedSizes_neBot_proof (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) :
    (constrainedSizes A).NeBot := by
  obtain ⟨k, hkA⟩ := hA
  have hk0 : k ≠ 0 := fun hk0 => hA0 (hk0 ▸ hkA)
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  rw [SimplyGeneratedNoncrossingPartitions.constrainedSizes, ← frequently_mem_iff_neBot,
    frequently_atTop]
  intro n
  exact ⟨k * n, Nat.le_mul_of_pos_left n hk, constrained_mul_nonempty A hkA n⟩

end SimplyGeneratedNoncrossingPartitions.Admissible
