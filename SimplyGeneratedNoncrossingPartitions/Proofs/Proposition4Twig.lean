/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements

/-!
# Twigs of a plane tree

Characterization of the last children, of the twigs and of the vertices lying on a same twig of a
plane tree, through the first vertex of the twig.
-/

@[expose] public section

namespace SimplyGeneratedNoncrossingPartitions.Proposition4

open BGW

private theorem vertex_cons_iff {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length)
    (u : List ℕ) : (PlaneTree.node ts).IsVertex (i :: u) ↔ ts[i].IsVertex u := by
  simp [PlaneTree.IsVertex, hi]

private theorem isLastChild_snoc_iff {t : PlaneTree} {u : List ℕ} {i : ℕ} :
    IsLastChild t (u ++ [i]) ↔ t.IsVertex (u ++ [i]) ∧ ¬ t.IsVertex (u ++ [i + 1]) := by
  constructor
  · rintro ⟨p, j, h, hv, hn⟩
    have hu : u = p := by simpa using congrArg List.dropLast h
    subst p
    have hi : i = j := by simpa using h
    subst j
    exact ⟨hv, hn⟩
  · exact fun ⟨hv, hn⟩ => ⟨u, i, rfl, hv, hn⟩

private theorem lastChild_singleton {ts : List PlaneTree} {i : ℕ} :
    IsLastChild (PlaneTree.node ts) [i] ↔ i + 1 = ts.length := by
  rw [show [i] = [] ++ [i] from rfl, isLastChild_snoc_iff]
  simp only [List.nil_append, PlaneTree.isVertex_singleton_iff, PlaneTree.rootDegree_node]
  omega

private theorem lastChild_cons {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length)
    {u : List ℕ} (hu : u ≠ []) :
    IsLastChild (PlaneTree.node ts) (i :: u) ↔ IsLastChild ts[i] u := by
  obtain ⟨p, j, rfl⟩ : ∃ p j, u = p ++ [j] :=
    ⟨u.dropLast, u.getLast hu, (List.dropLast_concat_getLast hu).symm⟩
  rw [← List.cons_append, isLastChild_snoc_iff, isLastChild_snoc_iff]
  simp only [List.cons_append, vertex_cons_iff hi]

private theorem twig_cons {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length) (u v : List ℕ) :
    IsTwig (PlaneTree.node ts) (i :: u) (i :: v) ↔ IsTwig ts[i] u v := by
  simp only [IsTwig, vertex_cons_iff hi, List.cons_prefix_cons, true_and]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro h x hux hxv hne
    have hx : x ≠ [] := by
      intro he
      subst x
      exact hne (List.eq_nil_of_prefix_nil hux).symm
    exact (lastChild_cons hi hx).mp
      (h (i :: x) (by simpa) (by simpa) (by simpa))
  · intro h x hux hxv hne
    cases x with
    | nil => simp at hux
    | cons j x =>
      obtain ⟨hij, hux'⟩ := List.cons_prefix_cons.mp hux
      subst j
      have hne' : x ≠ u := fun h => hne (congrArg (List.cons i) h)
      have hx : x ≠ [] := by
        intro he
        subst x
        exact hne' (List.eq_nil_of_prefix_nil hux').symm
      exact (lastChild_cons hi hx).mpr (h x hux' (List.cons_prefix_cons.mp hxv).2 hne')

private theorem twig_root_cons {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length) (v : List ℕ) :
    IsTwig (PlaneTree.node ts) [] (i :: v) ↔
      i + 1 = ts.length ∧ IsTwig ts[i] [] v := by
  constructor
  · intro h
    refine ⟨lastChild_singleton.mp (h.2.2 [i] (List.nil_prefix) (by simp) (by simp)), ?_⟩
    apply (twig_cons hi [] v).mp
    exact ⟨h.1, by simp, fun x hpre hx _ => h.2.2 x List.nil_prefix hx (by
      intro he
      simp [he] at hpre)⟩
  · rintro ⟨hl, hv⟩
    have ht := (twig_cons hi [] v).mpr hv
    refine ⟨ht.1, List.nil_prefix, ?_⟩
    intro x _ hx hne
    cases x with
    | nil => contradiction
    | cons j x =>
      obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hx
      cases x with
      | nil => exact lastChild_singleton.mpr hl
      | cons k x => exact ht.2.2 _ (by simp) hx (by simp)

/-- The earliest ancestor connected to a vertex by last-child edges. -/
def twigHead (t : PlaneTree) : List ℕ → List ℕ
  | [] => []
  | i :: u =>
    match t.children[i]? with
    | none => i :: u
    | some s =>
      let p := twigHead s u
      if i + 1 = t.rootDegree ∧ p = [] then [] else i :: p

/-- The head starts a twig and precedes every other possible start. -/
theorem twigHead_spec (t : PlaneTree) (v : List ℕ) (hv : t.IsVertex v) :
    IsTwig t (twigHead t v) v ∧ ∀ u, IsTwig t u v → twigHead t v <+: u := by
  induction v generalizing t with
  | nil => exact ⟨⟨hv, List.nil_prefix, by simp [twigHead]⟩, fun _ _ => List.nil_prefix⟩
  | cons i v ih =>
    rw [← PlaneTree.node_children t] at hv ⊢
    generalize t.children = ts at hv ⊢
    have hvi : (PlaneTree.node ts).IsVertex [i] := hv.prefix (v := v)
    have hi : i < ts.length := by simpa using hvi
    obtain ⟨hp, hmin⟩ := ih ts[i] ((vertex_cons_iff hi v).mp hv)
    simp only [twigHead, PlaneTree.children_node, List.getElem?_eq_getElem hi,
      PlaneTree.rootDegree_node]
    split_ifs with h
    · exact ⟨(twig_root_cons hi v).mpr ⟨h.1, h.2 ▸ hp⟩, fun _ _ => List.nil_prefix⟩
    · refine ⟨(twig_cons hi _ _).mpr hp, ?_⟩
      intro u hu
      cases u with
      | nil =>
        obtain ⟨hl, ht⟩ := (twig_root_cons hi v).mp hu
        exact False.elim (h ⟨hl, List.eq_nil_of_prefix_nil (hmin [] ht)⟩)
      | cons j u =>
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hu.2.1
        exact List.cons_prefix_cons.mpr ⟨rfl, hmin u ((twig_cons hi u v).mp hu)⟩

private theorem prefixes_comparable {x y z : List ℕ} (hx : x <+: z) (hy : y <+: z) :
    x <+: y ∨ y <+: x := by
  induction z generalizing x y with
  | nil => simp_all
  | cons i z ih =>
    cases x with
    | nil => exact Or.inl List.nil_prefix
    | cons j x =>
      cases y with
      | nil => exact Or.inr List.nil_prefix
      | cons k y =>
        have ⟨hji, hx'⟩ := List.cons_prefix_cons.mp hx
        have ⟨hki, hy'⟩ := List.cons_prefix_cons.mp hy
        subst j k
        simpa using ih hx' hy' 

private theorem twig_trans {t : PlaneTree} {u v w : List ℕ}
    (huv : IsTwig t u v) (hvw : IsTwig t v w) : IsTwig t u w := by
  refine ⟨hvw.1, huv.2.1.trans hvw.2.1, fun x hux hxw hne => ?_⟩
  rcases prefixes_comparable hxw hvw.2.1 with hxv | hvx
  · exact huv.2.2 x hux hxv hne
  · by_cases he : x = v
    · exact huv.2.2 x hux (by rw [he]) hne
    · exact hvw.2.2 x hvx hxw he

private theorem twig_restrict {t : PlaneTree} {u v x y : List ℕ}
    (h : IsTwig t u v) (hux : u <+: x) (hxy : x <+: y) (hyv : y <+: v) :
    IsTwig t x y := by
  refine ⟨?_, hxy, fun z hxz hzy hne => ?_⟩
  · obtain ⟨r, hr⟩ := hyv
    exact PlaneTree.IsVertex.prefix (v := r) (hr.symm ▸ h.1)
  · apply h.2.2 z (hux.trans hxz) (hzy.trans hyv)
    intro he
    exact hne ((show z <+: x from he ▸ hux).eq_of_length_le hxz.length_le)

private theorem twigHead_eq_of_twig {t : PlaneTree} {u v : List ℕ}
    (h : IsTwig t u v) : twigHead t u = twigHead t v := by
  have hu := (twig_restrict h (List.prefix_refl u) (List.prefix_refl u) h.2.1).1
  obtain ⟨hhead, hmin⟩ := twigHead_spec t v h.1
  obtain ⟨hhead', hmin'⟩ := twigHead_spec t u hu
  have hp := hmin u h
  exact (hmin' _ (twig_restrict hhead (List.prefix_refl _) hp h.2.1)).eq_of_length_le
    (hmin _ (twig_trans hhead' h)).length_le

/-- The head of a valid vertex's twig is itself a vertex. -/
theorem twigHead_isVertex {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    t.IsVertex (twigHead t v) := by
  obtain ⟨suffix, hsuffix⟩ := (twigHead_spec t v hv).1.2.1
  exact PlaneTree.IsVertex.prefix (v := suffix) (hsuffix.symm ▸ hv)

/-- A twig head is its own head. -/
theorem twigHead_idempotent {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    twigHead t (twigHead t v) = twigHead t v := by
  exact twigHead_eq_of_twig (twigHead_spec t v hv).1

/-- The last child of the root is on the root's twig. -/
theorem twigHead_last_rootChild (ts : List PlaneTree) (c : PlaneTree) :
    twigHead (PlaneTree.node (ts ++ [c])) [ts.length] = [] := by
  simp [twigHead, PlaneTree.rootDegree_node]

private theorem twig_comparable {t : PlaneTree} {u x y : List ℕ}
    (hx : IsTwig t u x) (hy : IsTwig t u y) : x <+: y ∨ y <+: x := by
  induction x generalizing t u y with
  | nil => exact Or.inl List.nil_prefix
  | cons i x ih =>
    cases y with
    | nil => exact Or.inr List.nil_prefix
    | cons j y =>
      rw [← PlaneTree.node_children t] at hx hy
      generalize t.children = ts at hx hy
      have hi : i < ts.length := by simpa using hx.1.prefix (u := [i]) (v := x)
      have hj : j < ts.length := by simpa using hy.1.prefix (u := [j]) (v := y)
      cases u with
      | nil =>
        obtain ⟨hl, hhx⟩ := (twig_root_cons hi x).mp hx
        obtain ⟨hl', hhy⟩ := (twig_root_cons hj y).mp hy
        have he : i = j := by omega
        subst j
        simpa using ih hhx hhy
      | cons k u =>
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hx.2.1
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hy.2.1
        simpa using ih ((twig_cons hi u x).mp hx) ((twig_cons hj u y).mp hy)

/-- Equality of the earliest vertices on last-child paths characterizes membership in a twig. -/
theorem inSameTwig_iff_head {t : PlaneTree} {x y : List ℕ}
    (hx : t.IsVertex x) (hy : t.IsVertex y) :
    InSameTwig t x y ↔ twigHead t x = twigHead t y := by
  constructor
  · rintro ⟨u, v, h, ⟨hux, hxv⟩, ⟨huy, hyv⟩⟩
    rw [← twigHead_eq_of_twig (twig_restrict h (List.prefix_refl _) hux hxv),
      ← twigHead_eq_of_twig (twig_restrict h (List.prefix_refl _) huy hyv)]
  · intro he
    have hxt := (twigHead_spec t x hx).1
    have hyt := (twigHead_spec t y hy).1
    rw [← he] at hyt
    rcases twig_comparable hxt hyt with hxy | hyx
    · exact ⟨_, y, hyt, ⟨hxt.2.1, hxy⟩, ⟨hyt.2.1, List.prefix_refl _⟩⟩
    · exact ⟨_, x, hxt, ⟨hxt.2.1, List.prefix_refl _⟩, ⟨hyt.2.1, hyx⟩⟩

end SimplyGeneratedNoncrossingPartitions.Proposition4
