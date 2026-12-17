/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition4

/-!
# The black tree from the white tree (Proposition 5)

A plane tree is determined by its size and its parent relation on depth-first indices; the
transformation of the white tree `𝒯°(P)` gives the black tree `𝒯•(P)`.
-/

@[expose] public section

namespace SimplyGeneratedNoncrossingPartitions.Proposition5

open BGW BGW.Multitype.TwoType Proposition4

private theorem vertex_getElem? {t : PlaneTree} {i : ℕ} (hi : i < t.size) :
    t.vertices[i]? = some (vertex t i) := by
  have hi' : i < t.vertices.length := by simpa using hi
  simp [vertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

private theorem vertex_rank {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    vertex t (rank t v) = v := by
  rw [vertex, List.getD_eq_getElem?_getD, rank,
    List.getElem?_idxOf ((t.mem_vertices_iff _).mpr hv), Option.getD_some]

private theorem rank_lt {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    rank t v < t.size := by
  simpa only [rank, PlaneTree.length_vertices] using
    List.idxOf_lt_length_of_mem ((t.mem_vertices_iff _).mpr hv)

private theorem rank_vertex {t : PlaneTree} {i : ℕ} (hi : i < t.size) :
    rank t (vertex t i) = i := by
  have hi' : i < t.vertices.length := by simpa using hi
  rw [vertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, rank]
  exact t.nodup_vertices.idxOf_getElem i hi'

private def childrenAt (t : PlaneTree) (i : ℕ) :=
  {j : Fin t.size // ∃ r : ℕ, vertex t j = vertex t i ++ [r]}

private noncomputable def childrenAtEquiv {t s : PlaneTree} {i : ℕ}
    (hs : t.fringe? (vertex t i) = some s) : Fin s.rootDegree ≃ childrenAt t i :=
  Equiv.ofBijective
    (fun r =>
      let v := vertex t i ++ [r.1]
      have hv : t.IsVertex v := (PlaneTree.isVertex_append_singleton_iff hs r).mpr r.2
      ⟨⟨rank t v, rank_lt hv⟩, r, vertex_rank hv⟩)
    (by
      constructor
      · intro r r' he
        have hv : vertex t (rank t (vertex t i ++ [r.1])) =
            vertex t (rank t (vertex t i ++ [r'.1])) :=
          congrArg (fun j : childrenAt t i => vertex t j.1) he
        rw [vertex_rank ((PlaneTree.isVertex_append_singleton_iff hs r).mpr r.2),
          vertex_rank ((PlaneTree.isVertex_append_singleton_iff hs r').mpr r'.2)] at hv
        exact Fin.ext (by simpa using hv)
      · rintro ⟨⟨j, hj⟩, r, he⟩
        have hv := vertex_isVertex_of_lt hj
        have hr := (PlaneTree.isVertex_append_singleton_iff hs r).mp (he ▸ hv)
        refine ⟨⟨r, hr⟩, Subtype.ext (Fin.ext ?_)⟩
        change rank t (vertex t i ++ [r]) = j
        rw [← he, rank_vertex hj])

private theorem degree_at {t s : PlaneTree} {i : ℕ}
    (hi : i < t.size) (hs : t.fringe? (vertex t i) = some s) :
    t.degrees[i]? = some s.rootDegree := by
  have he := congrArg (fun l : List (Option ℕ) => l[i]?)
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map, vertex_getElem? hi, Option.map_some, hs] at he
  cases hd : t.degrees[i]? <;> simp_all

/-- A plane tree is determined by its size and its parent relation on DFS indices. -/
theorem eq_of_parent_rel {t u : PlaneTree} (hs : t.size = u.size)
    (h : ∀ i j : ℕ, i < t.size → j < t.size →
      ((∃ r, vertex t j = vertex t i ++ [r]) ↔ ∃ r, vertex u j = vertex u i ++ [r])) :
    t = u := by
  classical
  apply PlaneTree.degrees_injective
  apply List.ext_getElem?
  intro i
  by_cases hi : i < t.size
  · have hi' : i < u.size := hs ▸ hi
    obtain ⟨st, ht⟩ := vertex_isVertex_of_lt hi
    obtain ⟨su, hu⟩ := vertex_isVertex_of_lt hi'
    rw [degree_at hi ht, degree_at hi' hu]
    have equivChild : childrenAt t i ≃ childrenAt u i :=
      Equiv.subtypeEquiv (finCongr hs) (fun j => h i j hi j.2)
    exact congrArg some (by
      simpa using Fintype.card_congr
        ((childrenAtEquiv ht).trans (equivChild.trans (childrenAtEquiv hu).symm)))
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi),
      List.getElem?_eq_none (by simpa [← hs] using Nat.le_of_not_gt hi)]

private def whiteParent (t : PlaneTree) (a e k : ℕ) (v : List ℕ) : ℕ :=
  match v.getLast? with
  | none => e
  | some (r + 1) => a + rank t (v.dropLast ++ [r])
  | some 0 =>
    let p := twigHead t v.dropLast
    if p = [] then k else a + rank t p

private def blackParent (t : PlaneTree) (a e : ℕ) (v : List ℕ) : ℕ :=
  if v = [] then e else a + rank t v.dropLast

private def whiteParents (t : PlaneTree) (a e k : ℕ) : List ℕ :=
  t.vertices.map (whiteParent t a e k)

private def blackParents (t : PlaneTree) (a e : ℕ) : List ℕ :=
  t.vertices.map (blackParent t a e)

private def blackForest (ts : List PlaneTree) (a e : ℕ) : List ℕ :=
  forestWord (fun t x => blackParents t x e) ts a

private def whiteForest : List PlaneTree → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | t :: ts, a, e => whiteParents t a e a ++ whiteForest ts (a + t.size) a

private def precedingRoot : List PlaneTree → ℕ → ℕ → ℕ
  | [], _, e => e
  | t :: ts, a, _ => precedingRoot ts (a + t.size) a

private theorem preceding_sibling_vertex {t : PlaneTree} {v : List ℕ} {r : ℕ}
    (h : t.IsVertex (v ++ [r + 1])) : t.IsVertex (v ++ [r]) := by
  obtain ⟨s, hs⟩ := h.prefix (u := v) (v := [r + 1])
  have := (PlaneTree.isVertex_append_singleton_iff hs (r + 1)).mp h
  exact (PlaneTree.isVertex_append_singleton_iff hs r).mpr (by omega)

private theorem blackParents_node (ts : List PlaneTree) (a e : ℕ) :
    blackParents (PlaneTree.node ts) a e = e :: blackForest ts (a + 1) a := by
  rw [blackParents, map_vertices_node, blackForest, forestWord_eq_mapIdx]
  simp only [blackParent, ↓reduceIte]
  congr 2
  apply map_children_congr
  intro i hi
  apply List.map_congr_left
  intro v hv
  cases v with
  | nil => simp [blackParent, rank_nil]
  | cons j v =>
    have hv' := (PlaneTree.mem_vertices_iff _ _).mp hv
    have hr := position_cons hi (dropLast_isVertex hv' (by simp))
    change a + rank (PlaneTree.node ts) (i :: (j :: v).dropLast) =
      a + 1 + forestSize (ts.take i) + rank ts[i] (j :: v).dropLast
    rw [hr]
    omega

private def previousAt (ts : List PlaneTree) (a e : ℕ) : ℕ → ℕ
  | 0 => e
  | r + 1 => a + forestSize (ts.take r)

private theorem precedingRoot_eq (ts : List PlaneTree) (a e : ℕ) :
    precedingRoot ts a e = previousAt ts a e ts.length := by
  induction ts generalizing a e with
  | nil => rfl
  | cons t ts ih =>
    rw [precedingRoot, ih]
    cases ts with
    | nil => simp [previousAt, forestSize]
    | cons u us =>
      simp [previousAt, forestSize, Nat.add_assoc]

private theorem whiteForest_eq_mapIdx (ts : List PlaneTree) (a e : ℕ) :
    whiteForest ts a e = (ts.mapIdx fun i t =>
      whiteParents t (a + forestSize (ts.take i)) (previousAt ts a e i)
        (a + forestSize (ts.take i))).flatten := by
  induction ts generalizing a e with
  | nil => rfl
  | cons t ts ih =>
    rw [whiteForest, ih, List.mapIdx_cons, List.flatten_cons]
    have hsize (i : ℕ) : a + t.size + forestSize (ts.take i) =
        a + forestSize ((t :: ts).take (i + 1)) := by
      simp [forestSize, Nat.add_assoc]
    have hprev (i : ℕ) : previousAt ts (a + t.size) a i =
        previousAt (t :: ts) a e (i + 1) := by
      cases i <;> simp [previousAt, forestSize, Nat.add_assoc]
    simp only [show previousAt (t :: ts) a e 0 = e from rfl,
      show forestSize ((t :: ts).take 0) = 0 from rfl, Nat.add_zero]
    congr 2
    apply map_children_congr
    intro i hi
    rw [hsize i, hprev i]

private theorem whiteParent_cons {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length)
    {v : List ℕ} (hv : ts[i].IsVertex v) (a e k : ℕ) :
    whiteParent (PlaneTree.node ts) a e k (i :: v) =
      whiteParent ts[i] (a + 1 + forestSize (ts.take i)) (previousAt ts (a + 1) k i)
        (if i + 1 = ts.length then k else a + 1 + forestSize (ts.take i)) v := by
  cases v with
  | nil =>
    cases i with
    | zero => simp [whiteParent, previousAt, twigHead]
    | succ i =>
      have hi' : i < ts.length := by omega
      have hr := position_cons hi' (v := []) (PlaneTree.isVertex_nil _)
      simp [whiteParent, previousAt, hr, rank_nil, Nat.add_assoc]
  | cons j v =>
    let w := j :: v
    change ts[i].IsVertex w at hv
    obtain ⟨p, r, he⟩ : ∃ p r, w = p ++ [r] :=
      ⟨w.dropLast, w.getLast (by simp [w]), (List.dropLast_concat_getLast (by simp [w])).symm⟩
    change whiteParent (PlaneTree.node ts) a e k (i :: w) =
      whiteParent ts[i] _ _ _ w
    rw [he] at hv ⊢
    change whiteParent (PlaneTree.node ts) a e k ((i :: p) ++ [r]) =
      whiteParent ts[i] _ _ _ (p ++ [r])
    cases r with
    | zero =>
      have hp := hv.prefix (u := p) (v := [0])
      have hh := twigHead_isVertex hp
      have hr := position_cons hi hh
      simp only [whiteParent, List.getLast?_concat, List.dropLast_concat, twigHead,
        PlaneTree.children_node, List.getElem?_eq_getElem hi, PlaneTree.rootDegree_node]
      by_cases hl : i + 1 = ts.length <;> by_cases he' : twigHead ts[i] p = []
      · simp [hl, he']
      · simp [hl, he', hr, Nat.add_assoc]
      · rw [he', rank_nil, Nat.add_zero] at hr
        simp [hl, he', hr, Nat.add_assoc]
      · simp [hl, he', hr, Nat.add_assoc]
    | succ r =>
      have hp := preceding_sibling_vertex hv
      have hr := position_cons hi hp
      simp only [whiteParent, List.getLast?_concat, List.dropLast_concat]
      rw [List.cons_append, hr]
      omega

private theorem whiteParents_appendLastChild (ts : List PlaneTree) (c : PlaneTree) (a e k : ℕ) :
    whiteParents (PlaneTree.node (ts ++ [c])) a e k =
      e :: (whiteForest ts (a + 1) k ++ whiteParents c (a + 1 + forestSize ts)
        (precedingRoot ts (a + 1) k) k) := by
  rw [whiteParents, map_vertices_node, List.mapIdx_concat, List.flatten_append,
    whiteForest_eq_mapIdx, precedingRoot_eq]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
    show whiteParent (PlaneTree.node (ts ++ [c])) a e k [] = e from rfl]
  congr 2
  · apply congrArg List.flatten
    apply map_children_congr
    intro i hi
    have hi' : i < (ts ++ [c]).length := by simp; omega
    have hnot : i + 1 ≠ (ts ++ [c]).length := by simp; omega
    have hget : (ts ++ [c])[i]'hi' = ts[i] := List.getElem_append_left hi
    have htake : (ts ++ [c]).take i = ts.take i := List.take_append_of_le_length hi.le
    have hprev : previousAt (ts ++ [c]) (a + 1) k i = previousAt ts (a + 1) k i := by
      cases i with
      | zero => rfl
      | succ i => rw [previousAt, previousAt, List.take_append_of_le_length (by omega)]
    apply List.map_congr_left
    intro v hv
    have hv' := (PlaneTree.mem_vertices_iff _ _).mp hv
    have hh := whiteParent_cons hi'
      (show (ts ++ [c])[i]'hi' |>.IsVertex v by rw [hget]; exact hv') a e k
    rw [hget, htake, hprev] at hh
    simpa only [hnot, ↓reduceIte] using hh
  · have hi : ts.length < (ts ++ [c]).length := by simp
    have hget : (ts ++ [c])[ts.length]'hi = c := by simp
    have htake : (ts ++ [c]).take ts.length = ts := by simp
    have hprev : previousAt (ts ++ [c]) (a + 1) k ts.length =
        previousAt ts (a + 1) k ts.length := by
      cases he : ts.length with
      | zero => rfl
      | succ i => rw [previousAt, previousAt, List.take_append_of_le_length (by omega)]
    apply List.map_congr_left
    intro v hv
    have hv' := (PlaneTree.mem_vertices_iff _ _).mp hv
    have hh := whiteParent_cons hi
      (show (ts ++ [c])[ts.length]'hi |>.IsVertex v by rw [hget]; exact hv') a e k
    rw [hget, htake, hprev] at hh
    simpa using hh

private theorem blackParents_chain (gs : List PlaneTree)
    (h : ∀ g ∈ gs, ∀ a e k, whiteParents (jsCollapseEven g) a e k =
      e :: blackForest (g.children.map jsCollapseEven) (a + 1) k) (a e : ℕ) :
    blackParents (jsChain (gs.map jsCollapseOdd)) a e =
      whiteForest (gs.map jsCollapseEven) a e ++ [precedingRoot (gs.map jsCollapseEven) a e] := by
  induction gs generalizing a e with
  | nil => simp [jsChain, blackParents, blackParent, whiteForest, precedingRoot]
  | cons g gs ih =>
    have hg := h g List.mem_cons_self a e a
    have hgsize : a + 1 + forestSize g.children = a + g.size := by
      conv_rhs => rw [← PlaneTree.node_children g, PlaneTree.size_node]
      simp only [forestSize, Nat.add_assoc]
    rw [List.map_cons, jsChain, ← PlaneTree.node_children g, jsCollapseOdd_node,
      appendLastChild, PlaneTree.children_node, blackParents_node]
    simp only [blackForest, forestWord_append, forestWord, List.append_nil, List.map_cons,
      whiteForest, precedingRoot, PlaneTree.node_children]
    rw [hg, forestSize_collapse, hgsize, size_jsCollapseEven,
      ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    simp only [blackForest, List.cons_append, List.append_assoc]

private theorem whiteParents_chain (bs : List PlaneTree)
    (h : ∀ b ∈ bs, ∀ g ∈ b.children, ∀ a e k, whiteParents (jsCollapseEven g) a e k =
      e :: blackForest (g.children.map jsCollapseEven) (a + 1) k) (a e k : ℕ) :
    whiteParents (jsChain (bs.map jsCollapseOdd)) a e k =
      e :: blackForest (bs.map jsCollapseEven) (a + 1) k := by
  induction bs generalizing a e k with
  | nil => simp [jsChain, whiteParents, whiteParent, blackForest, forestWord]
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have htail := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    rw [List.map_cons, jsChain, ← PlaneTree.node_children b, jsCollapseOdd_node,
      appendLastChild, PlaneTree.children_node, whiteParents_appendLastChild]
    simp only [List.map_cons, blackForest, forestWord, jsCollapseEven_node]
    rw [blackParents_chain _ hb, forestSize_collapse, htail]
    have hsize : (jsChain (b.children.map jsCollapseOdd)).size =
        1 + forestSize b.children := by
      rw [← jsCollapseEven_node, size_jsCollapseEven, PlaneTree.size_node]
      rfl
    simp only [blackForest, hsize, List.append_assoc, List.singleton_append]
    congr 4
    omega

private theorem whiteParents_collapse (t : PlaneTree) (a e k : ℕ) :
    whiteParents (jsCollapseEven t) a e k =
      e :: blackForest (t.children.map jsCollapseEven) (a + 1) k := by
  suffices ∀ t : PlaneTree, (∀ a e k, whiteParents (jsCollapseEven t) a e k =
      e :: blackForest (t.children.map jsCollapseEven) (a + 1) k) ∧
      (∀ g ∈ t.children, ∀ a e k, whiteParents (jsCollapseEven g) a e k =
        e :: blackForest (g.children.map jsCollapseEven) (a + 1) k) from (this t).1 a e k
  intro t
  induction t with
  | node ts ih =>
    simp only [PlaneTree.children_node]
    constructor
    · intro a e k
      rw [jsCollapseEven_node]
      exact whiteParents_chain ts (fun b hb => (ih b hb).2) a e k
    · intro g hg
      exact (ih g hg).1

private theorem parents_eq (t : PlaneTree) :
    whiteParents (jsCollapseEven t) 0 0 0 =
      blackParents (PlaneTree.node (t.children.map jsCollapseEven)) 0 0 := by
  rw [whiteParents_collapse, blackParents_node]

private theorem vertex_zero (t : PlaneTree) : vertex t 0 = [] := by
  cases t with
  | node ts => simp [vertex, List.getD_eq_getElem?_getD]

private theorem blackParent_spec {t : PlaneTree} {u v : List ℕ}
    (hu : t.IsVertex u) (hv : t.IsVertex v) (hn : v ≠ []) :
    (∃ r, v = u ++ [r]) ↔ blackParent t 0 0 v = rank t u := by
  simp only [blackParent, hn, ↓reduceIte, Nat.zero_add, rank_inj (dropLast_isVertex hv hn) hu]
  constructor
  · rintro ⟨r, rfl⟩
    exact List.dropLast_concat
  · intro h
    exact ⟨v.getLast hn, by rw [← h, List.dropLast_concat_getLast]⟩

private theorem eq_twigHead_iff {t : PlaneTree} {u p : List ℕ} (hp : t.IsVertex p) :
    (IsTwig t u p ∧ ∀ u', IsTwig t u' p → u <+: u') ↔ u = twigHead t p := by
  obtain ⟨ht, hm⟩ := twigHead_spec t p hp
  constructor
  · rintro ⟨hu, hmin⟩
    exact (hmin _ ht).eq_of_length_le (hm _ hu).length_le
  · rintro rfl
    exact ⟨ht, hm⟩

private theorem newEdge_first {t : PlaneTree} {u p : List ℕ} (hv : t.IsVertex (p ++ [0])) :
    NewEdge t u (p ++ [0]) ↔ u = twigHead t p := by
  constructor
  · rintro ⟨_, ⟨q, r, _, he⟩ | ⟨q, he, ht, hm⟩⟩
    · have hlast := congrArg List.getLast? he
      simp only [List.getLast?_concat, Option.some.injEq] at hlast
      omega
    · have heq : p = q := by simpa using congrArg List.dropLast he
      subst q
      exact (eq_twigHead_iff (hv.prefix (u := p) (v := [0]))).mp ⟨ht, hm⟩
  · intro h
    obtain ⟨ht, hm⟩ := (eq_twigHead_iff (hv.prefix (u := p) (v := [0]))).mpr h
    exact ⟨hv, Or.inr ⟨p, rfl, ht, hm⟩⟩

private theorem newEdge_succ {t : PlaneTree} {u p : List ℕ} {r : ℕ}
    (hv : t.IsVertex (p ++ [r + 1])) :
    NewEdge t u (p ++ [r + 1]) ↔ u = p ++ [r] := by
  constructor
  · rintro ⟨_, ⟨q, j, hu, he⟩ | ⟨q, he, _, _⟩⟩
    · have hp : p = q := by simpa using congrArg List.dropLast he
      have hlast := congrArg List.getLast? he
      simp only [List.getLast?_concat, Option.some.injEq, Nat.add_right_cancel_iff] at hlast
      simpa only [hp, hlast] using hu
    · have hlast := congrArg List.getLast? he
      simp only [List.getLast?_concat, Option.some.injEq] at hlast
      omega
  · exact fun h => ⟨hv, Or.inl ⟨p, r, h, rfl⟩⟩

private theorem whiteParent_spec {t : PlaneTree} {u v : List ℕ}
    (hu : t.IsVertex u) (hv : t.IsVertex v) (hn : v ≠ []) :
    NewEdge t u v ↔ whiteParent t 0 0 0 v = rank t u := by
  obtain ⟨p, r, rfl⟩ : ∃ p r, v = p ++ [r] :=
    ⟨v.dropLast, v.getLast hn, (List.dropLast_concat_getLast hn).symm⟩
  cases r with
  | zero =>
    have hh := twigHead_isVertex (hv.prefix (u := p) (v := [0]))
    rw [newEdge_first hv, whiteParent, List.getLast?_concat, List.dropLast_concat]
    change _ ↔ (if twigHead t p = [] then 0 else 0 + rank t (twigHead t p)) = rank t u
    have hiff : u = twigHead t p ↔ rank t (twigHead t p) = rank t u :=
      ⟨fun h => congrArg (rank t) h.symm, fun h => ((rank_inj hh hu).mp h).symm⟩
    by_cases he : twigHead t p = []
    · simpa only [he, ↓reduceIte, rank_nil] using hiff
    · simpa only [he, ↓reduceIte, Nat.zero_add] using hiff
  | succ r =>
    rw [newEdge_succ hv, whiteParent, List.getLast?_concat, List.dropLast_concat]
    change u = p ++ [r] ↔ 0 + rank t (p ++ [r]) = rank t u
    rw [Nat.zero_add]
    exact ⟨fun h => congrArg (rank t) h.symm,
      fun h => ((rank_inj (preceding_sibling_vertex hv) hu).mp h).symm⟩

/-- The white tree's new edges are precisely the black tree's edges at the same DFS indices. -/
theorem isTransform_blackTree {n : ℕ} (P : NonCrossingPartition n) :
    IsTransform (whiteTree P) (blackTree P) := by
  have hs : (blackTree P).size = (whiteTree P).size :=
    (size_blackTree_eq_whiteDualTree P).trans (size_jsCollapseEven (whiteDualTree P)).symm
  refine ⟨hs, ?_⟩
  intro i j hi hj
  cases j with
  | zero =>
    rw [vertex_zero, vertex_zero]
    simp [NewEdge]
  | succ j =>
    have hib : i < (blackTree P).size := hs ▸ hi
    have hjb : j + 1 < (blackTree P).size := hs ▸ hj
    have hw := whiteParent_spec (vertex_isVertex_of_lt hi) (vertex_isVertex_of_lt hj)
      (vertex_ne_nil_of_pos hj (Nat.succ_pos j))
    have hb := blackParent_spec (vertex_isVertex_of_lt hib) (vertex_isVertex_of_lt hjb)
      (vertex_ne_nil_of_pos hjb (Nat.succ_pos j))
    rw [hb, hw, rank_vertex hi, rank_vertex hib]
    have hword : whiteParents (whiteTree P) 0 0 0 = blackParents (blackTree P) 0 0 := by
      rw [blackTree_eq_node_collapse]
      exact parents_eq (whiteDualTree P)
    have hentry := congrArg (fun l : List ℕ => l.getD (j + 1) 0) hword
    rw [whiteParents, blackParents, word_getD _ _ _ hj, word_getD _ _ _ hjb] at hentry
    rw [hentry]

/-- The transformation of the white tree exists and uniquely gives the black tree. -/
theorem proposition5_proof {n : ℕ} (_hn : 1 ≤ n) (P : NonCrossingPartition n)
    (τ' : PlaneTree) : IsTransform (whiteTree P) τ' ↔ τ' = blackTree P := by
  have hb := isTransform_blackTree P
  constructor
  · intro h
    apply eq_of_parent_rel (h.1.trans hb.1.symm)
    intro i j hi hj
    have hi' : i < (whiteTree P).size := h.1 ▸ hi
    have hj' : j < (whiteTree P).size := h.1 ▸ hj
    exact (h.2 i j hi' hj').trans (hb.2 i j hi' hj').symm
  · rintro rfl
    exact hb

end SimplyGeneratedNoncrossingPartitions.Proposition5
