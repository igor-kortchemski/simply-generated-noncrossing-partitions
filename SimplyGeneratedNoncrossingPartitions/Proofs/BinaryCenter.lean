/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.BinaryTrees
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Binary trees counted by their central vertex

Sums over binary trees organized by the sizes of the three branches at a central vertex: the sum is
invariant under cyclic rotation of the three sizes, and the triples with a unique largest branch
give a lower bound for nonnegative weights.
-/

@[expose] public section

namespace SimplyGeneratedNoncrossingPartitions.BinaryCenter

open scoped BigOperators
open Finset BinaryTrees

local notation "BT" => BinaryTree Unit
local notation "fork" => BinaryTree.node ()

private inductive Context
  | hole
  | left (inner : Context) (right : BT)
  | right (left : BT) (inner : Context)
  deriving DecidableEq

private def Context.plug : Context → BT → BT
  | .hole, t => t
  | .left k r, t => fork (k.plug t) r
  | .right l k, t => fork l (k.plug t)

private def Context.index : Context → ℕ
  | .hole => 0
  | .left k _ => k.index
  | .right l k => l.numLeaves + k.index

private theorem index_lt (k : Context) : k.index < (k.plug .nil).numLeaves := by
  induction k <;> simp only [Context.index, Context.plug, BinaryTree.numLeaves] at * <;> omega

private def locate : BT → ℕ → Context
  | .nil, _ => .hole
  | .node _ l r, i =>
    if i < l.numLeaves then .left (locate l i) r
    else .right l (locate r (i - l.numLeaves))

private theorem locate_spec (t : BT) (i : ℕ) (hi : i < t.numLeaves) :
    (locate t i).plug .nil = t ∧ (locate t i).index = i := by
  induction t generalizing i with
  | nil =>
    simp only [BinaryTree.numLeaves] at hi
    have hi0 : i = 0 := by omega
    exact ⟨rfl, hi0.symm⟩
  | node u l r hl hr =>
    cases u
    simp only [BinaryTree.numLeaves] at hi
    rw [locate]
    split_ifs with h
    · obtain ⟨h₁, h₂⟩ := hl i h
      simp [Context.plug, Context.index, h₁, h₂]
    · obtain ⟨h₁, h₂⟩ := hr (i - l.numLeaves) (by omega)
      simp [Context.plug, Context.index, h₁, h₂, Nat.add_sub_of_le (Nat.le_of_not_gt h)]

private theorem locate_plug (k : Context) : locate (k.plug .nil) k.index = k := by
  induction k with
  | hole => rfl
  | left k r ih => simp [Context.plug, Context.index, locate, index_lt k, ih]
  | right l k ih => simp [Context.plug, Context.index, locate, ih]

private theorem leaves_plug (k : Context) (t : BT) :
    (k.plug t).numLeaves + 1 = (k.plug .nil).numLeaves + t.numLeaves := by
  induction k <;> simp only [Context.plug, BinaryTree.numLeaves] at * <;> omega

private def trees (n : ℕ) : Finset BT := BinaryTree.treesOfNumNodesEq (n - 1)

private theorem mem_trees {n : ℕ} (hn : 0 < n) (t : BT) :
    t ∈ trees n ↔ t.numLeaves = n := by
  simp only [trees, BinaryTree.mem_treesOfNumNodesEq, BinaryTree.numLeaves_eq_numNodes_succ]
  omega

private theorem card_trees (n : ℕ) : (trees n).card = catalan (n - 1) :=
  BinaryTree.treesOfNumNodesEq_card_eq_catalan _

private def contexts (n : ℕ) : Finset Context :=
  ((trees n) ×ˢ range n).image (fun p => locate p.1 p.2)

private theorem mem_contexts {n : ℕ} (hn : 0 < n) (k : Context) :
    k ∈ contexts n ↔ (k.plug .nil).numLeaves = n := by
  constructor
  · intro hk
    obtain ⟨⟨t, i⟩, hp, rfl⟩ := mem_image.mp hk
    obtain ⟨ht, hi⟩ := mem_product.mp hp
    have ht' := (mem_trees hn t).mp ht
    rw [(locate_spec t i (by simpa [ht'] using hi)).1, ht']
  · intro hk
    apply mem_image.mpr
    refine ⟨(k.plug .nil, k.index), mem_product.mpr ⟨?_, ?_⟩, locate_plug k⟩
    · exact (mem_trees hn _).mpr hk
    · exact mem_range.mpr (hk ▸ index_lt k)

private theorem card_contexts {n : ℕ} (hn : 0 < n) :
    (contexts n).card = n * catalan (n - 1) := by
  rw [contexts, card_image_of_injOn, card_product, card_trees, card_range, Nat.mul_comm]
  rintro ⟨t, i⟩ hp ⟨s, j⟩ hq (h : locate t i = locate s j)
  obtain ⟨ht, hi⟩ := mem_product.mp (show (t, i) ∈ trees n ×ˢ range n from hp)
  obtain ⟨hs, hj⟩ := mem_product.mp (show (s, j) ∈ trees n ×ˢ range n from hq)
  have he := locate_spec t i (by simpa [(mem_trees hn t).mp ht] using hi)
  have he' := locate_spec s j (by simpa [(mem_trees hn s).mp hs] using hj)
  rw [h, he'.1, he'.2] at he
  rw [he.1, he.2]

private def center (N : ℕ) : BT → Context × BT × BT
  | .nil => (.hole, .nil, .nil)
  | .node _ l r =>
    if N < 2 * l.numLeaves then
      let (k, u, v) := center N l
      (.left k r, u, v)
    else if N < 2 * r.numLeaves then
      let (k, u, v) := center N r
      (.right l k, u, v)
    else (.hole, l, r)

private theorem center_spec {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N)
    (t : BT) (hle : t.numLeaves < N) (hgt : N < 2 * t.numLeaves) :
    let (k, l, r) := center N t
    k.plug (fork l r) = t ∧ 2 * l.numLeaves < N ∧ 2 * r.numLeaves < N ∧
      N < 2 * (l.numLeaves + r.numLeaves) := by
  obtain ⟨m, hm⟩ := hodd
  induction t with
  | nil => simp only [BinaryTree.numLeaves] at hgt; omega
  | node u l r hl hr =>
    cases u
    have hp := l.numLeaves_pos
    have hq := r.numLeaves_pos
    simp only [BinaryTree.numLeaves] at hle hgt
    rw [center]
    split_ifs with h₁ h₂
    · specialize hl (by omega) h₁
      generalize center N l = z at hl ⊢
      rcases z with ⟨k, a, b⟩
      rcases hl with ⟨e, ha, hb, hab⟩
      exact ⟨by simp [Context.plug, e], ha, hb, hab⟩
    · specialize hr (by omega) h₂
      generalize center N r = z at hr ⊢
      rcases z with ⟨k, a, b⟩
      rcases hr with ⟨e, ha, hb, hab⟩
      exact ⟨by simp [Context.plug, e], ha, hb, hab⟩
    · exact ⟨rfl, by omega, by omega, hgt⟩

private theorem center_plug {N : ℕ} (k : Context) (l r : BT)
    (ha : 2 * l.numLeaves < N) (hb : 2 * r.numLeaves < N)
    (hab : N < 2 * (l.numLeaves + r.numLeaves))
    (hle : (k.plug (fork l r)).numLeaves < N) :
    center N (k.plug (fork l r)) = (k, l, r) := by
  induction k with
  | hole => simp [Context.plug, center, not_lt_of_ge ha.le, not_lt_of_ge hb.le]
  | left k s ih =>
    have h := leaves_plug k (fork l r)
    have hp := (k.plug .nil).numLeaves_pos
    simp only [BinaryTree.numLeaves] at h
    simp only [Context.plug, BinaryTree.numLeaves] at hle
    simp [Context.plug, center, show N < 2 * (k.plug (fork l r)).numLeaves by omega,
      ih (by omega)]
  | right s k ih =>
    have h := leaves_plug k (fork l r)
    have hp := (k.plug .nil).numLeaves_pos
    simp only [BinaryTree.numLeaves] at h
    simp only [Context.plug, BinaryTree.numLeaves] at hle
    simp [Context.plug, center, show ¬ N < 2 * s.numLeaves by omega,
      show N < 2 * (k.plug (fork l r)).numLeaves by omega, ih (by omega)]

private theorem maxSide_le (N : ℕ) (t : BT) : maxSide N t ≤ t.numLeaves := by
  induction t with
  | nil => exact min_le_left _ _
  | node u l r hl hr =>
    simp only [maxSide, BinaryTree.numLeaves, max_le_iff]
    exact ⟨min_le_left _ _, hl.trans (Nat.le_add_right ..), hr.trans (Nat.le_add_left ..)⟩

private theorem maxSide_of_small {N : ℕ} (t : BT) (h : 2 * t.numLeaves ≤ N) :
    maxSide N t = t.numLeaves := by
  apply le_antisymm (maxSide_le N t)
  cases t with
  | nil =>
    simp only [maxSide, BinaryTree.numLeaves] at *
    exact le_min le_rfl (by omega)
  | node u l r =>
    simp only [maxSide, BinaryTree.numLeaves] at *
    exact (le_min le_rfl (by omega)).trans (le_max_left ..)

private theorem maxSide_plug {N : ℕ} (k : Context) (l r : BT)
    (ha : 2 * l.numLeaves < N) (hb : 2 * r.numLeaves < N)
    (hab : N < 2 * (l.numLeaves + r.numLeaves))
    (hle : (k.plug (fork l r)).numLeaves < N) :
    maxSide N (k.plug (fork l r)) =
      max l.numLeaves (max r.numLeaves (N - (l.numLeaves + r.numLeaves))) := by
  induction k with
  | hole =>
    simp only [Context.plug, maxSide, maxSide_of_small l ha.le, maxSide_of_small r hb.le]
    rw [min_eq_right (by omega), max_comm, max_assoc]
  | left k s ih =>
    have h := maxSide_le N s
    simp only [Context.plug, BinaryTree.numLeaves] at hle
    have hp := leaves_plug k (fork l r)
    have hpos := (k.plug .nil).numLeaves_pos
    simp only [BinaryTree.numLeaves] at hp
    have hc : s.numLeaves ≤ N - (l.numLeaves + r.numLeaves) := by omega
    simp only [Context.plug, maxSide, ih (by omega)]
    rw [max_eq_left (h.trans (hc.trans (le_max_right .. |>.trans (le_max_right ..)))),
      max_eq_right]
    exact (min_le_right ..).trans (by
      apply le_max_of_le_right
      apply le_max_of_le_right
      omega)
  | right s k ih =>
    have h := maxSide_le N s
    simp only [Context.plug, BinaryTree.numLeaves] at hle
    have hp := leaves_plug k (fork l r)
    have hpos := (k.plug .nil).numLeaves_pos
    simp only [BinaryTree.numLeaves] at hp
    have hc : s.numLeaves ≤ N - (l.numLeaves + r.numLeaves) := by omega
    simp only [Context.plug, maxSide, ih (by omega)]
    rw [max_eq_right (h.trans (hc.trans (le_max_right .. |>.trans (le_max_right ..)))),
      max_eq_right]
    exact (min_le_right ..).trans (by
      apply le_max_of_le_right
      apply le_max_of_le_right
      omega)

/-- Membership in the set of central pairs is equivalent to the branch size inequalities. -/
theorem mem_centralPairs_iff {N a b : ℕ} :
    (a, b) ∈ centralPairs N ↔
      0 < a ∧ 0 < b ∧ a + b < N ∧ 2 * a < N ∧ 2 * b < N ∧ N < 2 * (a + b) := by
  simp only [centralPairs, mem_filter, mem_product, mem_range]
  omega


private def branches (N : ℕ) (p : ℕ × ℕ) : Finset (Context × BT × BT) :=
  contexts (N - p.1 - p.2) ×ˢ (trees p.1 ×ˢ trees p.2)

private abbrev Decomposition := Σ _ : ℕ × ℕ, Context × BT × BT

private def graft (x : Decomposition) : BT :=
  x.2.1.plug (fork x.2.2.1 x.2.2.2)

private def decompose (N : ℕ) (t : BT) : Decomposition :=
  let (k, l, r) := center N t
  ⟨(l.numLeaves, r.numLeaves), k, l, r⟩

private theorem leaves_of_mem_branches {N a b : ℕ} {k : Context} {l r : BT}
    (hp : (a, b) ∈ centralPairs N) (hx : (k, l, r) ∈ branches N (a, b)) :
    l.numLeaves = a ∧ r.numLeaves = b ∧ (k.plug (fork l r)).numLeaves = N - 1 := by
  obtain ⟨ha, hb, hab, _, _, _⟩ := mem_centralPairs_iff.mp hp
  obtain ⟨hk, hlr⟩ := mem_product.mp hx
  obtain ⟨hl, hr⟩ := mem_product.mp hlr
  have he := (mem_contexts (show 0 < N - a - b by omega) k).mp hk
  have hl' := (mem_trees ha l).mp hl
  have hr' := (mem_trees hb r).mp hr
  have hg := leaves_plug k (fork l r)
  simp only [BinaryTree.numLeaves] at hg
  exact ⟨hl', hr', by omega⟩

private theorem decompose_spec {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (t : BT)
    (ht : t ∈ trees (N - 1)) :
    decompose N t ∈ (centralPairs N).sigma (branches N) ∧ graft (decompose N t) = t := by
  have ht' := (mem_trees (show 0 < N - 1 by omega) t).mp ht
  have hs := center_spec hN hodd t (by omega) (by omega)
  unfold decompose
  generalize center N t = z at hs ⊢
  rcases z with ⟨k, l, r⟩
  rcases hs with ⟨he, ha, hb, hab⟩
  have hg := leaves_plug k (fork l r)
  rw [he, ht', BinaryTree.numLeaves] at hg
  have hp := l.numLeaves_pos
  have hq := r.numLeaves_pos
  have hk := (k.plug .nil).numLeaves_pos
  refine ⟨mem_sigma.mpr ⟨mem_centralPairs_iff.mpr ⟨hp, hq, by omega, ha, hb, hab⟩, ?_⟩, he⟩
  change (k, l, r) ∈ branches N (l.numLeaves, r.numLeaves)
  have hc : (k.plug .nil).numLeaves = N - l.numLeaves - r.numLeaves := by omega
  exact mem_product.mpr ⟨(mem_contexts (by omega) _).mpr hc,
    mem_product.mpr ⟨(mem_trees hp _).mpr rfl, (mem_trees hq _).mpr rfl⟩⟩

private theorem graft_spec {N : ℕ} (hN : 3 ≤ N) (x : Decomposition)
    (hx : x ∈ (centralPairs N).sigma (branches N)) :
    graft x ∈ trees (N - 1) ∧ decompose N (graft x) = x := by
  obtain ⟨⟨a, b⟩, k, l, r⟩ := x
  obtain ⟨hp, hx⟩ := mem_sigma.mp hx
  obtain ⟨hl, hr, hg⟩ := leaves_of_mem_branches hp hx
  obtain ⟨_, _, _, ha, hb, hab⟩ := mem_centralPairs_iff.mp hp
  refine ⟨(mem_trees (by omega) _).mpr hg, ?_⟩
  unfold decompose graft
  rw [center_plug k l r (by rwa [hl]) (by rwa [hr]) (by rwa [hl, hr]) (by omega)]
  simp [hl, hr]

private def outside (N : ℕ) (p : ℕ × ℕ) : ℕ := N - p.1 - p.2

private def weight (N : ℕ) (f : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  (tripleCount p.1 p.2 (outside N p) : ℝ) * f (max p.1 (max p.2 (outside N p)))

/-- The weighted sum over binary trees, counted by the sizes at their central vertex. -/
theorem sum_maxSide_eq (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) (f : ℕ → ℝ) :
    ∑ t ∈ BinaryTree.treesOfNumNodesEq (N - 2), f (maxSide N t) =
      ∑ p ∈ centralPairs N, ((N - p.1 - p.2 : ℕ) : ℝ) *
        tripleCount p.1 p.2 (N - p.1 - p.2) *
        f (max p.1 (max p.2 (N - p.1 - p.2))) := by
  change _ = ∑ p ∈ centralPairs N, (outside N p : ℝ) *
    tripleCount p.1 p.2 (outside N p) * f (max p.1 (max p.2 (outside N p)))
  rw [show N - 2 = N - 1 - 1 by omega]
  change ∑ t ∈ trees (N - 1), f (maxSide N t) = _
  symm
  calc
    _ = ∑ x ∈ (centralPairs N).sigma (branches N),
        f (max x.1.1 (max x.1.2 (outside N x.1))) := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro p hp
      obtain ⟨a, b⟩ := p
      obtain ⟨_, _, hab, _, _, _⟩ := mem_centralPairs_iff.mp hp
      simp only [sum_const, nsmul_eq_mul, branches, card_product, card_trees,
        card_contexts (show 0 < N - a - b by omega), Nat.cast_mul, tripleCount, outside]
      ring
    _ = ∑ t ∈ trees (N - 1), f (maxSide N t) := by
      refine sum_bij' (fun x _ => graft x) (fun t _ => decompose N t)
        (fun x hx => (graft_spec hN x hx).1)
        (fun t ht => (decompose_spec hN hodd t ht).1)
        (fun x hx => (graft_spec hN x hx).2)
        (fun t ht => (decompose_spec hN hodd t ht).2) ?_
      rintro ⟨⟨a, b⟩, k, l, r⟩ hx
      obtain ⟨hp, hx⟩ := mem_sigma.mp hx
      obtain ⟨hl, hr, hg⟩ := leaves_of_mem_branches hp hx
      obtain ⟨_, _, _, ha, hb, hab⟩ := mem_centralPairs_iff.mp hp
      change f (max a (max b (N - a - b))) = f (maxSide N (k.plug (fork l r)))
      rw [maxSide_plug k l r (by rwa [hl]) (by rwa [hr]) (by rwa [hl, hr]) (by omega),
        hl, hr, Nat.sub_sub]


private def rotate (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.2, outside N p)

private theorem outside_rotate {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ centralPairs N) :
    outside N (rotate N p) = p.1 := by
  obtain ⟨a, b⟩ := p
  have h := (mem_centralPairs_iff.mp hp).2.2.1
  change N - b - (N - a - b) = a
  omega

private theorem rotate_mem {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ centralPairs N) :
    rotate N p ∈ centralPairs N := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb, hab, ha', hb', hab'⟩ := mem_centralPairs_iff.mp hp
  exact mem_centralPairs_iff.mpr (show
    0 < b ∧ 0 < N - a - b ∧ b + (N - a - b) < N ∧
      2 * b < N ∧ 2 * (N - a - b) < N ∧ N < 2 * (b + (N - a - b)) by omega)

private theorem rotate_three {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ centralPairs N) :
    rotate N (rotate N (rotate N p)) = p := by
  apply Prod.ext
  · exact outside_rotate hp
  · exact outside_rotate (rotate_mem hp)

/-- The sum over central pairs is invariant under cyclically rotating the three branch sizes. -/
theorem sum_centralPairs_rotate (N : ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ p ∈ centralPairs N, g (p.2, N - p.1 - p.2) = ∑ p ∈ centralPairs N, g p := by
  refine sum_bij' (fun p _ => rotate N p) (fun p _ => rotate N (rotate N p))
    (fun _ hp => rotate_mem hp) (fun _ hp => rotate_mem (rotate_mem hp))
    (fun _ hp => rotate_three hp) (fun _ hp => rotate_three hp) (fun _ _ => rfl)

private theorem weight_rotate {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ centralPairs N) (f : ℕ → ℝ) :
    weight N f (rotate N p) = weight N f p := by
  unfold weight
  rw [outside_rotate hp]
  change ((tripleCount p.2 (outside N p) p.1 : ℕ) : ℝ) *
    f (max p.2 (max (outside N p) p.1)) = _
  rw [show max p.2 (max (outside N p) p.1) = max p.1 (max p.2 (outside N p)) by ac_rfl]
  congr 2
  unfold tripleCount
  ac_rfl

/-- Symmetry replaces the number of choices of mark by one third of the total leaf count. -/
theorem three_mul_sum_maxSide_eq (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) (f : ℕ → ℝ) :
    3 * ∑ t ∈ BinaryTree.treesOfNumNodesEq (N - 2), f (maxSide N t) =
      (N : ℝ) * ∑ p ∈ centralPairs N, (tripleCount p.1 p.2 (N - p.1 - p.2) : ℝ) *
        f (max p.1 (max p.2 (N - p.1 - p.2))) := by
  rw [sum_maxSide_eq N hN hodd f]
  let w := weight N f
  change 3 * (∑ p ∈ centralPairs N, (outside N p : ℝ) *
    tripleCount p.1 p.2 (outside N p) * f (max p.1 (max p.2 (outside N p)))) = _
  simp only [mul_assoc]
  change 3 * (∑ p ∈ centralPairs N, (outside N p : ℝ) * w p) =
    (N : ℝ) * ∑ p ∈ centralPairs N, w p
  have h₁ : ∑ p ∈ centralPairs N, (p.1 : ℝ) * w p =
      ∑ p ∈ centralPairs N, (outside N p : ℝ) * w p := by
    rw [← sum_centralPairs_rotate N (fun p => (outside N p : ℝ) * w p)]
    exact sum_congr rfl fun p hp => by
      change _ = (outside N (rotate N p) : ℝ) * w (rotate N p)
      rw [outside_rotate hp]
      exact congrArg ((p.1 : ℝ) * ·) (weight_rotate hp f).symm
  have h₂ : ∑ p ∈ centralPairs N, (p.2 : ℝ) * w p =
      ∑ p ∈ centralPairs N, (p.1 : ℝ) * w p := by
    rw [← sum_centralPairs_rotate N (fun p => (p.1 : ℝ) * w p)]
    exact sum_congr rfl fun p hp => by
      change _ = (p.2 : ℝ) * w (rotate N p)
      exact congrArg ((p.2 : ℝ) * ·) (weight_rotate hp f).symm
  calc
    _ = (∑ p ∈ centralPairs N, (p.1 : ℝ) * w p) +
        (∑ p ∈ centralPairs N, (p.2 : ℝ) * w p) +
        ∑ p ∈ centralPairs N, (outside N p : ℝ) * w p := by rw [h₂, h₁]; ring
    _ = _ := by
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro p hp
      obtain ⟨a, b⟩ := p
      have hab := (mem_centralPairs_iff.mp hp).2.2.1
      have h : ((a + b + outside N (a, b) : ℕ) : ℝ) = N := by
        exact_mod_cast (show a + b + outside N (a, b) = N by dsimp [outside]; omega)
      push_cast at h
      rw [← add_mul, ← add_mul, h]

private abbrev strictFirst (N : ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 < p.1 ∧ outside N p < p.1

private def strictWeight (N : ℕ) (f : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if strictFirst N p then weight N f p else 0

private theorem three_mul_sum_strictWeight_le (N : ℕ) (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    3 * ∑ p ∈ centralPairs N, strictWeight N f p ≤ ∑ p ∈ centralPairs N, weight N f p := by
  let g := strictWeight N f
  have h₁ : ∑ p ∈ centralPairs N, g (rotate N p) = ∑ p ∈ centralPairs N, g p :=
    sum_centralPairs_rotate N g
  have h₂ : ∑ p ∈ centralPairs N, g (rotate N (rotate N p)) =
      ∑ p ∈ centralPairs N, g (rotate N p) :=
    sum_centralPairs_rotate N (fun p => g (rotate N p))
  change 3 * ∑ p ∈ centralPairs N, g p ≤ _
  calc
    _ = ∑ p ∈ centralPairs N, (g p + g (rotate N p) + g (rotate N (rotate N p))) := by
      rw [sum_add_distrib, sum_add_distrib, h₂, h₁]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have h : 0 ≤ weight N f p := mul_nonneg (Nat.cast_nonneg _) (hf _)
      have h₁' : (rotate N p).1 = p.2 := rfl
      have h₂' : (rotate N p).2 = outside N p := rfl
      have h₁'' : (rotate N (rotate N p)).1 = outside N p := rfl
      have h₂'' : (rotate N (rotate N p)).2 = p.1 := outside_rotate hp
      have h₃' : outside N (rotate N (rotate N p)) = p.2 := outside_rotate (rotate_mem hp)
      simp only [g, strictWeight, strictFirst, weight_rotate (rotate_mem hp) f,
        weight_rotate hp f, h₁', h₂', h₁'', h₂'', h₃', outside_rotate hp]
      split_ifs <;> first | omega | simpa only [add_zero, zero_add] using h | simp

private theorem mem_strictPairs {N a b : ℕ} :
    (a, b) ∈ (centralPairs N).filter (strictFirst N) ↔
      a ∈ (range N).filter (fun a => 2 * a < N) ∧
        b ∈ (range a).filter (fun b => 0 < b ∧ N < 2 * a + b) := by
  simp only [mem_filter, mem_centralPairs_iff, mem_range, strictFirst, outside]
  omega

private theorem sum_strictWeight_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ centralPairs N, strictWeight N f p =
      ∑ a ∈ range N with 2 * a < N, f a *
        ∑ b ∈ range a with 0 < b ∧ N < 2 * a + b, (tripleCount a b (N - a - b) : ℝ) := by
  simp only [strictWeight, ← sum_filter]
  calc
    _ = ∑ p ∈ (centralPairs N).filter (strictFirst N),
        f p.1 * (tripleCount p.1 p.2 (N - p.1 - p.2) : ℝ) := by
      apply sum_congr rfl
      intro p hp
      have hs := (mem_filter.mp hp).2
      unfold strictFirst at hs
      have hm : max p.1 (max p.2 (N - p.1 - p.2)) = p.1 :=
        max_eq_left (max_le hs.1.le hs.2.le)
      rw [weight, outside, hm, mul_comm]
    _ = _ := by
      rw [sum_finset_product' _ ((range N).filter (fun a => 2 * a < N))
        (fun a => (range a).filter (fun b => 0 < b ∧ N < 2 * a + b))
        (fun ⟨_, _⟩ => mem_strictPairs)
        (f := fun a b => f a * (tripleCount a b (N - a - b) : ℝ))]
      simp only [mul_sum]

/-- Triples with a unique largest branch give a lower bound for nonnegative weights. -/
theorem sum_strict_max_le_sum_maxSide (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N)
    (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ range N with 2 * a < N, f a * N *
      ∑ b ∈ range a with 0 < b ∧ N < 2 * a + b, (tripleCount a b (N - a - b) : ℝ)) ≤
      ∑ t ∈ BinaryTree.treesOfNumNodesEq (N - 2), f (maxSide N t) := by
  have h := mul_le_mul_of_nonneg_left (three_mul_sum_strictWeight_le N f hf)
    (Nat.cast_nonneg (α := ℝ) N)
  have he := three_mul_sum_maxSide_eq N hN hodd f
  change _ = (N : ℝ) * ∑ p ∈ centralPairs N, weight N f p at he
  rw [← he, sum_strictWeight_eq, mul_left_comm (N : ℝ) 3] at h
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 3 by norm_num)).mp
  convert h using 2
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  ring

end SimplyGeneratedNoncrossingPartitions.BinaryCenter
