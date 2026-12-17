/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition4Black
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition4Word
public import BGW.Combinatorics.NonCrossing.Weight

/-!
# The white and black trees of a partition (Proposition 4)

The dual trees `𝒯°(P)` and `𝒯•(P)` of a non-crossing partition have `n + 1` vertices, and `P` is
recovered from either one: from the siblings of `𝒯°(P)`, or from the twigs of `𝒯•(P)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Proposition4

open BGW.Multitype.TwoType
open BGW.Combinatorics

/-- The identification of the non-crossing partitions of this project with those of
random-trees-lean. -/
def nonCrossingPartitionEquiv (n : ℕ) :
    SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n ≃
      BGW.Combinatorics.NonCrossingPartition n :=
  Equiv.refl _

/-- The block-minimum word entry at a natural-number label, with zero past the last label. -/
def natEntry {n : ℕ} (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n)
    (k : ℕ) : ℕ :=
  if h : k < n then
    let i : Fin n := ⟨k, h⟩
    if ∀ j ∈ P.1.part i, i ≤ j then (P.1.part i).card else 0
  else 0

/-- The block-minimum word entries indexed by the closed integer interval `[a,b]`. -/
def intervalWord {n : ℕ} (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n)
    (a b : ℕ) : List ℕ :=
  (List.range' a (b + 1 - a)).map (natEntry P)

/-- A one-point interval word consists of the entry at its endpoint. -/
@[simp] theorem intervalWord_self {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) (a : ℕ) :
    intervalWord P a a = [natEntry P a] := by
  simp [intervalWord, List.range'_succ]

/-- Splitting an interval word after `c` gives the two consecutive interval words. -/
theorem intervalWord_append {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    intervalWord P a c ++ intervalWord P (c + 1) b = intervalWord P a b := by
  simp only [intervalWord, ← List.map_append]
  congr 1
  have hlen₁ : c + 1 - a + (b + 1 - (c + 1)) = b + 1 - a := by omega
  have hstart : a + 1 * (c + 1 - a) = c + 1 := by omega
  simpa only [hstart, hlen₁] using
    (List.range'_append (s := a) (m := c + 1 - a) (n := b + 1 - (c + 1)) (step := 1))


/-- The block-minimum word is the interval word on all labels, with zero at `n`. -/
theorem blockWord_eq_intervalWord {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) :
    BGW.Combinatorics.blockWord P.1 = intervalWord P 0 n := by
  simp only [intervalWord, Nat.sub_zero, ← List.range_eq_range',
    List.range_succ, List.map_append, List.map_singleton]
  rw [BGW.Combinatorics.blockWord, List.ofFn_eq_pmap]
  have hn : natEntry P n = 0 := by simp [natEntry]
  rw [hn, List.append_cancel_right_eq]
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [List.getElem_pmap, List.getElem_map, List.getElem_range]
    have hk : k < n := by simpa using hk₁
    simp [natEntry, hk]

/-- The final element of a nonempty list with a distinguished first element. -/
def lastLabel {n : ℕ} (a : Fin n) (l : List (Fin n)) : Fin n :=
  (a :: l).getLast (by simp)

private theorem lastLabel_nil {n : ℕ} (a : Fin n) : lastLabel a [] = a := by
  rfl

private theorem lastLabel_cons {n : ℕ} (a v : Fin n) (vs : List (Fin n)) :
    lastLabel a (v :: vs) = lastLabel v vs := by
  rfl

/-- The word up to the end of a sorted block splits after its first element and its gaps. -/
theorem intervalWord_eq_first_add_gaps {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {s : ℕ}
    (a : Fin n) (l : List (Fin n)) (hs : s ≤ a.1) (hsorted : (a :: l).SortedLT) :
    intervalWord P s (lastLabel a l).1 =
      intervalWord P s a.1 ++
        (((a :: l).zip l).map fun p => intervalWord P (p.1.1 + 1) p.2.1).flatten := by
  induction l generalizing s a with
  | nil => simp [lastLabel_nil]
  | cons v vs ih =>
    have hav : a < v := (List.sortedLT_cons.mp hsorted).1 v (by simp)
    have htail : (v :: vs).SortedLT := (List.sortedLT_cons.mp hsorted).2
    rw [lastLabel_cons, ih v (hs.trans hav.le) htail]
    simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
    rw [← List.append_assoc (intervalWord P s a.1)]
    rw [intervalWord_append P (show s ≤ a.1 from hs) (show a.1 ≤ v.1 from hav.le)]

private theorem eq_cons_of_mem_of_le {n : ℕ} {l : List (Fin n)} (hl : l.SortedLT)
    {a : Fin n} (ha : a ∈ l) (hmin : ∀ x ∈ l, a ≤ x) :
    ∃ r, l = a :: r := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
    have hxmem : x ∈ x :: xs := by simp
    have hx : a ≤ x := hmin x hxmem
    have hxa : x ≤ a := by
      rcases List.mem_cons.mp ha with hax | ha'
      · exact hax.ge
      · have hlt : x < a := hl.pairwise.rel_head_tail ha'
        exact False.elim ((not_lt_of_ge hx) hlt)
    have hax : a = x := le_antisymm hx hxa
    exact ⟨xs, by simp [hax]⟩

/-- Consecutive elements of a sorted list have no list element strictly between them. -/
theorem mem_gaps {n : ℕ} {l : List (Fin n)} (hl : l.SortedLT)
    {p : Fin n × Fin n} (hp : p ∈ l.zip l.tail) :
    p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 < p.2 ∧ ∀ x ∈ l, ¬ (p.1 < x ∧ x < p.2) := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    cases l with
    | nil => simp at hp
    | cons b bs =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      have hab : a < b := (List.sortedLT_cons.mp hl).1 b (by simp)
      have htail : (b :: bs).SortedLT := (List.sortedLT_cons.mp hl).2
      rcases hp with hp | hp
      · simp only [hp]
        refine ⟨by simp, by simp, hab, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · have hb' : b ≤ x := by
            rcases List.mem_cons.mp hx with hxb | hx
            · rw [hxb]
            · exact ((List.sortedLT_cons.mp htail).1 x hx).le
          simp only [not_and, not_lt]
          intro _
          exact hb'
      · obtain ⟨hp₁, hp₂, hlt, hbetween⟩ := ih htail hp
        refine ⟨by simp [hp₁], by simp [hp₂], hlt, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with hxa | hx
        · have ha_lt : x < p.1 := by
            rw [hxa]
            exact (List.sortedLT_cons.mp hl).1 p.1 (by simp [hp₁])
          simp only [not_and, not_lt]
          intro h
          exact False.elim ((not_lt_of_ge ha_lt.le) h)
        · exact hbetween x hx

/-- An interval whose interior is a union of blocks and whose endpoint has a zero word entry. -/
structure IsGoodInterval {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) (a b : ℕ) : Prop where
  le : a ≤ b
  bound : b ≤ n
  closed : ∀ i j : Fin n, a ≤ i.1 → i.1 < b → i ∈ P.1.part j → a ≤ j.1 ∧ j.1 < b
  end_zero : natEntry P b = 0


/-- At the left endpoint of a good nonempty interval, the first block is outer. -/
theorem isOuterMin_left {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {a b : ℕ}
    (h : IsGoodInterval P a b) (hab : a < b) :
    IsOuterMin P a b ⟨a, lt_of_lt_of_le hab h.bound⟩ := by
  have hbn : b ≤ n := h.bound
  let i : Fin n := ⟨a, lt_of_lt_of_le hab h.bound⟩
  refine ⟨le_rfl, hab, ?_, ?_⟩
  · intro k hk
    have hi : i ∈ P.1.part k := by
      rw [(P.1.mem_part_iff_part_eq_part (Finset.mem_univ k) (Finset.mem_univ i)).mp hk]
      exact P.1.mem_part (Finset.mem_univ i)
    exact (h.closed i k le_rfl hab hi).1
  · intro j k haj _ _ hji
    exact (not_lt_of_ge haj) hji.1

/-- The first entry of the ordered outer-block list of a good interval is its left endpoint. -/
theorem outer_filter_eq_cons {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {a b : ℕ}
    (h : IsGoodInterval P a b) (hab : a < b) :
    by
      classical
      exact ∃ rest, (List.finRange n).filter (IsOuterMin P a b) =
        ⟨a, lt_of_lt_of_le hab h.bound⟩ :: rest := by
  classical
  have hbn : b ≤ n := h.bound
  let i : Fin n := ⟨a, lt_of_lt_of_le hab h.bound⟩
  let l := (List.finRange n).filter (IsOuterMin P a b)
  have hi : IsOuterMin P a b i := isOuterMin_left P h hab
  have hmem : i ∈ l := by simp [l, hi]
  have hle : ∀ x ∈ l, i ≤ x := by
    intro x hx
    have hxo : IsOuterMin P a b x := of_decide_eq_true (List.mem_filter.mp hx).2
    exact hxo.1
  exact eq_cons_of_mem_of_le
    ((List.sortedLT_finRange n).pairwise.filter _).sortedLT hmem hle

private theorem part_eq_of_cross_right {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {i x y u v : Fin n}
    (hu : u ∈ P.1.part i) (hv : v ∈ P.1.part i) (hx : x ∈ P.1.part y) :
    u < x → x < v → v < y → P.1.part i = P.1.part y := by
  intro hux hxv hvy
  exact P.2 _ (P.1.part_mem.mpr (Finset.mem_univ i))
    _ (P.1.part_mem.mpr (Finset.mem_univ y)) u x v y hux hxv hvy hu hv hx
    (P.1.mem_part (Finset.mem_univ y))

private theorem part_eq_of_cross_left {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {i x y u v : Fin n}
    (hu : u ∈ P.1.part i) (hv : v ∈ P.1.part i)
    (hx : x ∈ P.1.part y) (hy : y ∈ P.1.part y) :
    y < u → u < x → x < v → P.1.part y = P.1.part i := by
  intro hyu hux hxv
  exact P.2 _ (P.1.part_mem.mpr (Finset.mem_univ y))
    _ (P.1.part_mem.mpr (Finset.mem_univ i)) y u x v hyu hux hxv hy hx hu hv

/-- Every gap between successive elements of an outer block is again a good interval. -/
theorem isGoodInterval_gap {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {a b : ℕ}
    (h : IsGoodInterval P a b) {i : Fin n} (hi : IsOuterMin P a b i)
    {rest : List (Fin n)} (hl : (P.1.part i).sort (· ≤ ·) = i :: rest)
    {p : Fin n × Fin n} (hp : p ∈ blockGaps P i) :
    IsGoodInterval P (p.1.1 + 1) p.2.1 := by
  have hgaps : p ∈ ((i :: rest).zip rest) := by
    simpa only [blockGaps, hl, List.tail_cons] using hp
  obtain ⟨hp₁l, hp₂l, hp₁p₂, hbetween⟩ := mem_gaps
    (hl ▸ (P.1.part i).sortedLT_sort) hgaps
  have hp₁ : p.1 ∈ P.1.part i := by
    rw [← Finset.mem_sort (· ≤ ·), hl]
    exact hp₁l
  have hp₂ : p.2 ∈ P.1.part i := by
    rw [← Finset.mem_sort (· ≤ ·), hl]
    exact hp₂l
  have hip₁ : i ∈ P.1.part p.1 :=
    (P.1.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ p.1)).mpr
      ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ p.1) (Finset.mem_univ i)).mp hp₁).symm
  have hip₂ : i ∈ P.1.part p.2 :=
    (P.1.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ p.2)).mpr
      ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ p.2) (Finset.mem_univ i)).mp hp₂).symm
  have hb₁ := h.closed i p.1 hi.1 hi.2.1 hip₁
  have hb₂ := h.closed i p.2 hi.1 hi.2.1 hip₂
  have hp₁partp₂ : p.1 ∈ P.1.part p.2 :=
    (P.1.mem_part_iff_part_eq_part (Finset.mem_univ p.1) (Finset.mem_univ p.2)).mpr
      (((P.1.mem_part_iff_part_eq_part (Finset.mem_univ p.1)
        (Finset.mem_univ i)).mp hp₁).trans
        ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ p.2)
          (Finset.mem_univ i)).mp hp₂).symm)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro x y hx₁ hx₂ hxy
    have hax : a ≤ x.1 := by omega
    have hxb : x.1 < b := by omega
    have hyb := h.closed x y hax hxb hxy
    have hx_not : x ∉ P.1.part i := by
      intro hxi
      exact hbetween x (by rw [← hl]; exact (Finset.mem_sort (· ≤ ·)).mpr hxi) ⟨by omega, hx₂⟩
    have hylt : p.1 < y := by
      rcases lt_trichotomy y p.1 with hy | rfl | hy
      · have hparts := part_eq_of_cross_left P hp₁ hp₂ hxy
          (P.1.mem_part (Finset.mem_univ y)) hy (show p.1 < x by omega) hx₂
        exact False.elim (hx_not (hparts ▸ hxy))
      · exact False.elim (hx_not
          ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ i)).mpr
            (((P.1.mem_part_iff_part_eq_part (Finset.mem_univ x)
              (Finset.mem_univ p.1)).mp hxy).trans
              ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ p.1)
                (Finset.mem_univ i)).mp hp₁))))
      · exact hy
    have hylt₂ : y < p.2 := by
      rcases lt_trichotomy y p.2 with hy | rfl | hy
      · exact hy
      · exact False.elim (hx_not
          ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ i)).mpr
            (((P.1.mem_part_iff_part_eq_part (Finset.mem_univ x)
              (Finset.mem_univ p.2)).mp hxy).trans
              ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ p.2)
                (Finset.mem_univ i)).mp hp₂))))
      · have hparts := part_eq_of_cross_right P hp₁ hp₂ hxy
          (show p.1 < x by omega) hx₂ hy
        exact False.elim (hx_not (hparts.symm ▸ hxy))
    exact ⟨by omega, by omega⟩
  · have hnmin : ¬ ∀ j ∈ P.1.part p.2, p.2 ≤ j := by
      intro hmin
      exact (not_le_of_gt hp₁p₂) (hmin p.1 hp₁partp₂)
    simp [natEntry, hnmin]


private theorem first_part_eq_of_le_last {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {a b : ℕ}
    {i z j k : Fin n} (hi : IsOuterMin P a b i) (hz : z ∈ P.1.part i)
    (haj : a ≤ j.1) (hkb : k.1 < b) (hjz : j ≤ z) (hzk : z < k)
    (hk : k ∈ P.1.part j) :
    P.1.part i = P.1.part j := by
  by_cases hjz' : j = z
  · subst j
    exact ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ z)
      (Finset.mem_univ i)).mp hz).symm
  have hjz'' : j < z := lt_of_le_of_ne hjz hjz'
  by_cases hij : i = j
  · exact congrArg P.1.part hij
  have hij' : i < j := by
    have hai : i ≤ j := by
      by_contra hn
      have hji : j < i := lt_of_not_ge hn
      have hiz : i ≤ z := hi.2.2.1 z hz
      have hik : i < k := hiz.trans_lt hzk
      exact hi.2.2.2 j k haj hkb hk ⟨hji, hik⟩
    exact lt_of_le_of_ne hai hij
  exact P.2 _ (P.1.part_mem.mpr (Finset.mem_univ i))
    _ (P.1.part_mem.mpr (Finset.mem_univ j)) i j z k hij' hjz'' hzk
    (P.1.mem_part (Finset.mem_univ i)) hz (P.1.mem_part (Finset.mem_univ j)) hk

/-- Removing the first outer block leaves a good interval starting just after its last element. -/
theorem isGoodInterval_suffix {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {a b : ℕ}
    (h : IsGoodInterval P a b) {i z : Fin n} (hi : IsOuterMin P a b i)
    (hz : z ∈ P.1.part i) (hmax : ∀ x ∈ P.1.part i, x ≤ z) :
    IsGoodInterval P (z.1 + 1) b := by
  have hiz : i ∈ P.1.part z :=
    (P.1.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ z)).mpr
      ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ i)).mp hz).symm
  have hzb := h.closed i z hi.1 hi.2.1 hiz
  refine ⟨by omega, h.bound, ?_, h.end_zero⟩
  intro x y hx₁ hx₂ hxy
  have hyb := h.closed x y (by omega) (by omega) hxy
  refine ⟨?_, hyb.2⟩
  by_contra hy
  have hyz : y ≤ z := by exact Fin.le_def.mpr (by omega)
  have hparts := first_part_eq_of_le_last P hi hz hyb.1 hx₂ hyz
    (show z < x by omega) hxy
  have hxi : x ∈ P.1.part i := hparts.symm ▸ hxy
  have := hmax x hxi
  omega

/-- The tail after the first outer block is the outer-block list of the remaining suffix. -/
theorem outer_tail_eq_suffix {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) {a b : ℕ}
    (h : IsGoodInterval P a b) {i : Fin n} (hi : IsOuterMin P a b i)
    {blockTail outerTail : List (Fin n)}
    (hl : (P.1.part i).sort (· ≤ ·) = i :: blockTail)
    (ho : (by
      classical
      exact (List.finRange n).filter (IsOuterMin P a b)) = i :: outerTail) :
    by
      classical
      exact outerTail = (List.finRange n).filter
        (IsOuterMin P ((lastLabel i blockTail).1 + 1) b) := by
  classical
  let z := lastLabel i blockTail
  have hsortedBlock : (i :: blockTail).SortedLT := hl ▸ (P.1.part i).sortedLT_sort
  have hzlist : z ∈ i :: blockTail := by
    exact List.getLast_mem (l := i :: blockTail) (by simp)
  have hz : z ∈ P.1.part i := by
    rw [← Finset.mem_sort (· ≤ ·), hl]
    exact hzlist
  have hiz : i ≤ z := hi.2.2.1 z hz
  have hmax : ∀ x ∈ P.1.part i, x ≤ z := by
    intro x hx
    have hxlist : x ∈ i :: blockTail := by
      rw [← hl]
      exact (Finset.mem_sort (· ≤ ·)).mpr hx
    exact hsortedBlock.sortedLE.pairwise.rel_getLast hxlist
  have hsuffix := isGoodInterval_suffix P h hi hz hmax
  have hzb : z.1 < b := by have := hsuffix.le; omega
  have hsortedOuter : (i :: outerTail).SortedLT := by
    rw [← ho]
    exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
  apply (List.sortedLT_cons.mp hsortedOuter).2.eq_of_mem_iff
    ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
  intro x
  constructor
  · intro hx
    have hix : i < x := (List.sortedLT_cons.mp hsortedOuter).1 x hx
    have hxmem : x ∈ (List.finRange n).filter (IsOuterMin P a b) := by
      rw [ho]
      simp [hx]
    have hxo : IsOuterMin P a b x := of_decide_eq_true (List.mem_filter.mp hxmem).2
    have hzx : z < x := by
      by_contra hnot
      have hxz : x ≤ z := by exact Fin.le_def.mpr (by omega)
      by_cases hxz' : x = z
      · have hix' : i ∈ P.1.part x := by
          rw [hxz']
          exact (P.1.mem_part_iff_part_eq_part (Finset.mem_univ i)
            (Finset.mem_univ z)).mpr
            ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ z)
              (Finset.mem_univ i)).mp hz).symm
        have := hxo.2.2.1 i hix'
        exact (not_le_of_gt hix) this
      · have hxz'' : x < z := lt_of_le_of_ne hxz hxz'
        exact hxo.2.2.2 i z hi.1 hzb hz ⟨hix, hxz''⟩
    have hxnew : IsOuterMin P (z.1 + 1) b x := by
      refine ⟨by omega, hxo.2.1, hxo.2.2.1, ?_⟩
      intro j k hzj hkb hk hcross
      exact hxo.2.2.2 j k (by
        have hi' := hi.1
        have hiz' := hiz
        omega) hkb hk hcross
    exact List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hxnew⟩
  · intro hx
    have hxnew : IsOuterMin P (z.1 + 1) b x :=
      of_decide_eq_true (List.mem_filter.mp hx).2
    have hxo : IsOuterMin P a b x := by
      refine ⟨by
        have hi' := hi.1
        have hiz' := hiz
        have hx' := hxnew.1
        omega, hxnew.2.1, hxnew.2.2.1, ?_⟩
      intro j k haj hkb hk hcross
      by_cases hzj : z.1 + 1 ≤ j.1
      · exact hxnew.2.2.2 j k hzj hkb hk hcross
      · have hjz : j ≤ z := by exact Fin.le_def.mpr (by omega)
        have hzx : z < x := by
          have hx' := hxnew.1
          exact Fin.lt_def.mpr (by omega)
        have hzk : z < k := hzx.trans hcross.2
        have hparts := first_part_eq_of_le_last P hi hz haj hkb hjz hzk hk
        have hki : k ∈ P.1.part i := hparts.symm ▸ hk
        have := hmax k hki
        exact (not_le_of_gt hzk) this
    have hxmem : x ∈ (List.finRange n).filter (IsOuterMin P a b) :=
      List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hxo⟩
    rw [ho] at hxmem
    exact (List.mem_cons.mp hxmem).resolve_left (by
      intro hxi
      subst x
      have := hxnew.1
      have := hmax i (P.1.mem_part (Finset.mem_univ i))
      omega)

/-- The full interval of labels is good for the recursive word computation. -/
theorem isGoodInterval_full {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) :
    IsGoodInterval P 0 n where
  le := Nat.zero_le _
  bound := le_rfl
  closed := by intro i j _ _ _; exact ⟨Nat.zero_le _, j.2⟩
  end_zero := by simp [natEntry]


/-- The degree sequence after appending a last root child increments the root degree. -/
theorem degrees_appendLastChild (t c : PlaneTree) :
    (appendLastChild t c).degrees =
      (t.rootDegree + 1) :: (t.children.map PlaneTree.degrees).flatten ++ c.degrees := by
  cases t with
  | node ts =>
    simp [appendLastChild, PlaneTree.degrees_node, List.map_append, List.flatten_append]

/-- The degree sequence of a nonempty JS chain splits at its first tree. -/
theorem degrees_jsChain_cons (t : PlaneTree) (ts : List PlaneTree) :
    (jsChain (t :: ts)).degrees =
      (t.rootDegree + 1) :: (t.children.map PlaneTree.degrees).flatten ++
        (jsChain ts).degrees := by
  rw [jsChain, degrees_appendLastChild]

/-- The empty JS chain is a leaf and has degree sequence `[0]`. -/
@[simp] theorem degrees_jsChain_nil : (jsChain []).degrees = [0] := by
  rfl

/-- On a good interval, the collapsed white subtree has the interval's block-minimum word. -/
theorem degrees_jsCollapseEven_whiteSubtree {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) :
    ∀ c f a b, b - a = c → c < f → IsGoodInterval P a b →
      (jsCollapseEven (whiteSubtree P f a b)).degrees = intervalWord P a b := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro f a b hdist hfuel hgood
    cases f with
    | zero => omega
    | succ f =>
      classical
      by_cases hab : a = b
      · subst b
        have hout : (List.finRange n).filter (IsOuterMin P a a) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          have hx' : IsOuterMin P a a x := of_decide_eq_true (List.mem_filter.mp hx).2
          have hlo := hx'.1
          have hhi := hx'.2.1
          omega
        rw [whiteSubtree, hout, List.map_nil, jsCollapseEven_node, List.map_nil,
          degrees_jsChain_nil, intervalWord_self, hgood.end_zero]
      · have hablt : a < b := lt_of_le_of_ne hgood.le hab
        let i : Fin n := ⟨a, lt_of_lt_of_le hablt hgood.bound⟩
        have hi : IsOuterMin P a b i := isOuterMin_left P hgood hablt
        obtain ⟨outerTail, ho⟩ := outer_filter_eq_cons P hgood hablt
        obtain ⟨blockTail, hl⟩ := eq_cons_of_mem_of_le (P.1.part i).sortedLT_sort
          ((Finset.mem_sort (· ≤ ·)).mpr (P.1.mem_part (Finset.mem_univ i))) (by
            intro x hx
            exact hi.2.2.1 x ((Finset.mem_sort (· ≤ ·)).mp hx))
        let z := lastLabel i blockTail
        have hsortedBlock : (i :: blockTail).SortedLT := hl ▸ (P.1.part i).sortedLT_sort
        have hzlist : z ∈ i :: blockTail := List.getLast_mem (l := i :: blockTail) (by simp)
        have hz : z ∈ P.1.part i := by
          rw [← Finset.mem_sort (· ≤ ·), hl]
          exact hzlist
        have hmax : ∀ x ∈ P.1.part i, x ≤ z := by
          intro x hx
          apply hsortedBlock.sortedLE.pairwise.rel_getLast
          rw [← hl]
          exact (Finset.mem_sort (· ≤ ·)).mpr hx
        have hiz : i ≤ z := hi.2.2.1 z hz
        have hsuffix := isGoodInterval_suffix P hgood hi hz hmax
        have htailList := outer_tail_eq_suffix P hgood hi hl ho
        have htail : jsChain (outerTail.map fun j => jsCollapseOdd
            (PlaneTree.node ((blockGaps P j).map fun p =>
              whiteSubtree P f p.1.1.succ p.2.1))) =
            jsCollapseEven (whiteSubtree P (f + 1) (z.1 + 1) b) := by
          rw [whiteSubtree, ← htailList, jsCollapseEven_node, List.map_map]
          apply congrArg jsChain
          apply List.map_congr_left
          intro j hj
          simp only [Function.comp_def, jsCollapseOdd_node, List.map_map]
        have htailDegrees : (jsChain (outerTail.map fun j => jsCollapseOdd
            (PlaneTree.node ((blockGaps P j).map fun p =>
              whiteSubtree P f p.1.1.succ p.2.1)))).degrees =
            intervalWord P (z.1 + 1) b := by
          rw [htail]
          have haz : a ≤ z.1 := hiz
          have hsmaller : b - (z.1 + 1) < c := by rw [← hdist]; omega
          exact ih (b - (z.1 + 1)) hsmaller (f + 1) (z.1 + 1) b rfl
            (hsmaller.trans hfuel) hsuffix
        have hgap : ∀ p ∈ blockGaps P i,
            (jsCollapseEven (whiteSubtree P f p.1.1.succ p.2.1)).degrees =
              intervalWord P p.1.1.succ p.2.1 := by
          intro p hp
          have hgapgood := isGoodInterval_gap P hgood hi hl hp
          have hp₁p₂ : p.1 < p.2 := (mem_gaps hsortedBlock (by
            simpa only [blockGaps, hl, List.tail_cons] using hp)).2.2.1
          have hp₁mem : p.1 ∈ P.1.part i := by
            rw [← Finset.mem_sort (· ≤ ·), hl]
            exact (mem_gaps hsortedBlock (by
              simpa only [blockGaps, hl, List.tail_cons] using hp)).1
          have hap₁ : a ≤ p.1.1 := hi.2.2.1 p.1 hp₁mem
          have hp₂mem : p.2 ∈ P.1.part i := by
            rw [← Finset.mem_sort (· ≤ ·), hl]
            exact (mem_gaps hsortedBlock (by
              simpa only [blockGaps, hl, List.tail_cons] using hp)).2.1
          have hip₂ : i ∈ P.1.part p.2 :=
            (P.1.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ p.2)).mpr
              ((P.1.mem_part_iff_part_eq_part (Finset.mem_univ p.2)
                (Finset.mem_univ i)).mp hp₂mem).symm
          have hp₂b : p.2.1 < b := (hgood.closed i p.2 hi.1 hi.2.1 hip₂).2
          have hp₁₂ : p.1.1 < p.2.1 := hp₁p₂
          have hsmaller : p.2.1 - (p.1.1 + 1) < c := by rw [← hdist]; omega
          exact ih (p.2.1 - p.1.1.succ) hsmaller f p.1.1.succ p.2.1 rfl
            (hsmaller.trans_le (Nat.le_of_lt_succ hfuel)) hgapgood
        have hgaplen : (blockGaps P i).length = blockTail.length := by
          simp [blockGaps, hl]
        have hcard : (blockGaps P i).length + 1 = (P.1.part i).card := by
          calc
            (blockGaps P i).length + 1 = blockTail.length + 1 := by rw [hgaplen]
            _ = (i :: blockTail).length := by simp
            _ = ((P.1.part i).sort (· ≤ ·)).length := by rw [hl]
            _ = (P.1.part i).card := Finset.length_sort (· ≤ ·)
        have hentry : natEntry P a = (P.1.part i).card := by
          unfold natEntry
          dsimp only
          split_ifs with ha hmin
          · rfl
          · exact False.elim (hmin (by simpa only [i] using hi.2.2.1))
          · exact False.elim (ha i.2)
        rw [whiteSubtree, ho, List.map_cons, jsCollapseEven_node, List.map_cons,
          jsCollapseOdd_node, degrees_jsChain_cons]
        simp only [PlaneTree.rootDegree_node, PlaneTree.children_node, List.length_map,
          List.map_map, Function.comp_def]
        rw [htailDegrees]
        have hmap : (blockGaps P i).map (fun p =>
            (jsCollapseEven (whiteSubtree P f (p.1.1 + 1) p.2.1)).degrees) =
            (blockGaps P i).map (fun p => intervalWord P (p.1.1 + 1) p.2.1) := by
          apply List.map_congr_left
          intro p hp
          simpa only [Nat.succ_eq_add_one] using hgap p hp
        rw [hmap, hcard]
        have hblock := intervalWord_eq_first_add_gaps P (s := a) i blockTail
          (show a ≤ i.1 from le_rfl) hsortedBlock
        have haz : a ≤ z.1 := Fin.le_def.mp hiz
        have hzb : z.1 ≤ b := by have := hsuffix.le; omega
        have hsplit := intervalWord_append P haz hzb
        rw [← hsplit, hblock, intervalWord_self, hentry]
        simp only [blockGaps, hl, List.tail_cons, List.cons_append, List.nil_append]


/--
The direct JS collapse preserves tree size.
-/
theorem size_whiteSubtree {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) (f a b : ℕ)
    (hfuel : b - a < f) (hgood : IsGoodInterval P a b) :
    (whiteSubtree P f a b).size = b + 1 - a := by
  have h := degrees_jsCollapseEven_whiteSubtree P (b - a) f a b rfl hfuel hgood
  have hlen := congrArg List.length h
  rw [PlaneTree.length_degrees, size_jsCollapseEven] at hlen
  simpa [intervalWord] using hlen


/-- The degree sequence of the white tree is the block-minimum word. -/
theorem degrees_whiteTree {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) :
    (whiteTree P).degrees = BGW.Combinatorics.blockWord P.1 := by
  change (jsCollapseEven (whiteSubtree P (n + 1) 0 n)).degrees = _
  rw [degrees_jsCollapseEven_whiteSubtree P n (n + 1) 0 n (by simp) (by omega)
    (isGoodInterval_full P)]
  exact (blockWord_eq_intervalWord P).symm

/-- The white tree is the plane tree associated to the same partition by BGW. -/
theorem whiteTree_eq_equivPlaneTree {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) :
    whiteTree P = (BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
      (nonCrossingPartitionEquiv n P)).1 := by
  apply PlaneTree.degrees_injective
  rw [degrees_whiteTree]
  exact (BGW.Combinatorics.NonCrossingPartition.degrees_equivPlaneTree
    (nonCrossingPartitionEquiv n P)).symm

/-- The white dual tree of a partition of `n` labels has `n + 1` vertices. -/
theorem size_whiteDualTree {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) :
    (whiteDualTree P).size = n + 1 := by
  exact size_whiteSubtree P (n + 1) 0 n (by omega) (isGoodInterval_full P)

/-- The white tree of a partition of `n` labels has `n + 1` vertices. -/
theorem size_whiteTree {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) :
    (whiteTree P).size = n + 1 := by
  rw [whiteTree_eq_equivPlaneTree]
  exact (BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
    (nonCrossingPartitionEquiv n P)).2

/-- Two labels are in one block exactly when their white-tree vertices have the same parent. -/
theorem mem_part_iff_same_parent_whiteTree {n : ℕ}
    (P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n) (i j : Fin n) :
    j ∈ P.1.part i ↔
      (vertex (whiteTree P) (i + 1)).dropLast = (vertex (whiteTree P) (j + 1)).dropLast := by
  have hpart : BGW.Combinatorics.siblingPartition (whiteTree P) n = P.1 := by
    rw [whiteTree_eq_equivPlaneTree]
    exact congrArg Subtype.val
      (BGW.Combinatorics.NonCrossingPartition.ofPlaneTree_equivPlaneTree
        (nonCrossingPartitionEquiv n P))
  rw [← hpart]
  unfold BGW.Combinatorics.siblingPartition
  let : DecidableRel (Setoid.ker fun a : Fin n =>
      ((whiteTree P).vertices[a.1 + 1]?).map List.dropLast).r := fun _ _ =>
    inferInstanceAs (Decidable (_ = _))
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  have hget : ∀ k : Fin n, (whiteTree P).vertices[k.1 + 1]? =
      some (vertex (whiteTree P) (k + 1)) := by
    intro k
    have hk : k.1 + 1 < (whiteTree P).vertices.length := by
      rw [PlaneTree.length_vertices, size_whiteTree]
      omega
    rw [vertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  change ((whiteTree P).vertices[i.1 + 1]?).map List.dropLast =
      ((whiteTree P).vertices[j.1 + 1]?).map List.dropLast ↔ _
  rw [hget i, hget j]
  simp only [Option.map_some]
  constructor
  · exact Option.some.inj
  · exact congrArg some

/-- The white-tree construction is injective on non-crossing partitions. -/
theorem whiteTree_injective (n : ℕ) :
    Function.Injective (fun P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n =>
      whiteTree P) := by
  intro P Q h
  apply (nonCrossingPartitionEquiv n).injective
  apply (BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n).injective
  apply Subtype.ext
  simpa only [whiteTree_eq_equivPlaneTree] using h

/-- Every plane tree with `n + 1` vertices is the white tree of a non-crossing partition. -/
theorem whiteTree_surjective (n : ℕ) (t : PlaneTree) (ht : t.size = n + 1) :
    ∃ P : SimplyGeneratedNoncrossingPartitions.NonCrossingPartition n, whiteTree P = t := by
  obtain ⟨Q, hQ⟩ := (BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n).surjective
    ⟨t, ht⟩
  obtain ⟨P, rfl⟩ := (nonCrossingPartitionEquiv n).surjective Q
  exact ⟨P, by rw [whiteTree_eq_equivPlaneTree, hQ]⟩

end SimplyGeneratedNoncrossingPartitions.Proposition4


namespace SimplyGeneratedNoncrossingPartitions.Proposition4

/-- The non-crossing partition is recovered from either tree, using siblings or twigs. -/
theorem proposition4_proof {n : ℕ} (_hn : 1 ≤ n) (P : NonCrossingPartition n) :
    ((whiteTree P).size = n + 1 ∧ ∀ i j : Fin n, j ∈ P.1.part i ↔
      (vertex (whiteTree P) (i + 1)).dropLast = (vertex (whiteTree P) (j + 1)).dropLast) ∧
    ((blackTree P).size = n + 1 ∧ ∀ i j : Fin n, j ∈ P.1.part i ↔
      InSameTwig (blackTree P) (vertex (blackTree P) (i + 1)) (vertex (blackTree P) (j + 1))) := by
  refine ⟨⟨size_whiteTree P, mem_part_iff_same_parent_whiteTree P⟩,
    ⟨(size_blackTree_eq_whiteDualTree P).trans (size_whiteDualTree P), ?_⟩⟩
  intro i j
  rw [mem_part_iff_same_parent_whiteTree P, blackTree_eq_node_collapse]
  exact same_parent_collapse_iff_same_twig (whiteDualTree P)
    (by rw [size_whiteDualTree]; have := i.2; omega)
    (by rw [size_whiteDualTree]; have := j.2; omega) (by omega) (by omega)

end SimplyGeneratedNoncrossingPartitions.Proposition4
