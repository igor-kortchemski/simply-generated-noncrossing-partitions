/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition4Twig

/-!
# Words attached to the vertices of a plane tree

Depth-first ranks of the vertices of a plane tree, and the words of the white and black vertices
that encode the blocks of the partition, with their behavior under adding or collapsing
subtrees.
-/

@[expose] public section

namespace SimplyGeneratedNoncrossingPartitions.Proposition4

open BGW BGW.Multitype.TwoType

/-- The zero-based position of an address in the tree’s DFS enumeration. -/
def rank (t : PlaneTree) (v : List ℕ) : ℕ := t.vertices.idxOf v

/-- DFS positions distinguish valid addresses. -/
theorem rank_inj {t : PlaneTree} {u v : List ℕ} (hu : t.IsVertex u)
    (hv : t.IsVertex v) : rank t u = rank t v ↔ u = v := by
  refine ⟨fun h => ?_, congrArg _⟩
  have h₁ := List.getElem?_idxOf ((t.mem_vertices_iff u).mpr hu)
  have h₂ := List.getElem?_idxOf ((t.mem_vertices_iff v).mpr hv)
  unfold rank at h
  rw [h] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)

/-- The total number of vertices of an ordered list of trees. -/
def forestSize (ts : List PlaneTree) : ℕ := (ts.map PlaneTree.size).sum

/-- A child fringe starts after the root and all earlier child fringes. -/
theorem position_cons {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length)
    {v : List ℕ} (hv : ts[i].IsVertex v) :
    rank (PlaneTree.node ts) (i :: v) =
      1 + forestSize (ts.take i) + rank ts[i] v := by
  let f := fun j (s : PlaneTree) => s.vertices.map (List.cons j)
  let pre := ((ts.take i).mapIdx f).flatten
  have he : ts = ts.take i ++ [ts[i]] ++ ts.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i ts]
    rw [List.drop_eq_getElem_cons hi, List.append_assoc, List.singleton_append]
  have hpre : pre.length = forestSize (ts.take i) := by
    unfold pre forestSize
    rw [List.length_flatten]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk _
    simp [f]
  have hverts : (PlaneTree.node ts).vertices =
      ([] :: pre) ++ f i ts[i] ++
        ((ts.drop (i + 1)).mapIdx (fun j s => f (j + (i + 1)) s)).flatten := by
    rw [PlaneTree.vertices_node]
    change [] :: (ts.mapIdx f).flatten = _
    conv_lhs => rw [he, List.mapIdx_append, List.mapIdx_concat]
    rw [List.flatten_append, List.flatten_append]
    simp [pre, hi.le, Nat.succ_le_of_lt hi, List.append_assoc]
  have hm := (PlaneTree.mem_vertices_iff _ _).mpr hv
  have hj : rank ts[i] v < ts[i].size := by
    simpa only [rank, PlaneTree.length_vertices] using List.idxOf_lt_length_of_mem hm
  let j := 1 + forestSize (ts.take i) + rank ts[i] v
  have hget : (PlaneTree.node ts).vertices[j]? = some (i :: v) := by
    rw [hverts, List.getElem?_append_left (by simp [hpre, j, f]; omega),
      List.getElem?_append_right (by simp [hpre, j]; omega)]
    have heq : j - ([] :: pre).length = rank ts[i] v := by simp [hpre, j]; omega
    rw [heq]
    simp only [f, List.getElem?_map, rank, List.getElem?_idxOf hm, Option.map_some]
  have hlt : j < (PlaneTree.node ts).vertices.length := List.getElem?_eq_some_iff.mp hget |>.1
  have hval : (PlaneTree.node ts).vertices[j] = i :: v :=
    (List.getElem?_eq_some_iff.mp hget).choose_spec
  exact hval ▸ ((PlaneTree.node ts).nodup_vertices.idxOf_getElem j hlt)

/-- Concatenate the words of the trees in a forest at their successive DFS offsets. -/
def forestWord {α : Type} (word : PlaneTree → ℕ → List α) :
    List PlaneTree → ℕ → List α
  | [], _ => []
  | t :: ts, a => word t a ++ forestWord word ts (a + t.size)

/-- Each entry of a forest word starts after all earlier trees. -/
theorem forestWord_eq_mapIdx {α : Type} (word : PlaneTree → ℕ → List α)
    (ts : List PlaneTree) (a : ℕ) :
    forestWord word ts a =
      (ts.mapIdx fun i t => word t (a + forestSize (ts.take i))).flatten := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    simp only [forestWord, List.mapIdx_cons, List.flatten_cons, ih, List.take_zero,
      List.take_succ_cons, forestSize, List.map_nil, List.sum_nil, Nat.add_zero, List.map_cons,
      List.sum_cons, Nat.add_assoc]

/-- Concatenating forests shifts the second forest by the size of the first. -/
theorem forestWord_append {α : Type} (word : PlaneTree → ℕ → List α)
    (ts us : List PlaneTree) (a : ℕ) :
    forestWord word (ts ++ us) a =
      forestWord word ts a ++ forestWord word us (a + forestSize ts) := by
  induction ts generalizing a with
  | nil => simp [forestWord, forestSize]
  | cons t ts ih =>
    simp [forestWord, ih, forestSize, Nat.add_assoc, List.append_assoc]

private def whiteColor (t : PlaneTree) (a k : ℕ) (u : List ℕ) : ℕ :=
  if u = [] then k else a + rank t u.dropLast + 1

private def blackColor (t : PlaneTree) (a k : ℕ) (u : List ℕ) : ℕ :=
  if twigHead t u = [] then k else a + rank t (twigHead t u)

private def whiteWord (t : PlaneTree) (a k : ℕ) : List ℕ :=
  t.vertices.map (whiteColor t a k)

private def blackWord (t : PlaneTree) (a k : ℕ) : List ℕ :=
  t.vertices.map (blackColor t a k)

private def blackForestWord (ts : List PlaneTree) (a : ℕ) : List ℕ :=
  forestWord (fun t x => blackWord t x x) ts a

/-- The root has DFS position zero. -/
theorem rank_nil (t : PlaneTree) : rank t [] = 0 := by
  conv_lhs => rw [← PlaneTree.node_children t]
  simp only [rank, PlaneTree.vertices_node, List.idxOf_cons_self]

/-- Indexed maps on child lists agree when they agree at every index. -/
theorem map_children_congr {α : Type} {ts : List PlaneTree}
    {F G : ℕ → PlaneTree → List α}
    (h : ∀ i (hi : i < ts.length), F i ts[i] = G i ts[i]) :
    ts.mapIdx F = ts.mapIdx G := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simpa only [List.getElem_mapIdx] using h i (by simpa using hi)

/-- A map on DFS addresses splits into the root and the child fringes. -/
theorem map_vertices_node {α : Type} (ts : List PlaneTree) (F : List ℕ → α) :
    (PlaneTree.node ts).vertices.map F =
      F [] :: (ts.mapIdx fun i t => t.vertices.map (fun v => F (i :: v))).flatten := by
  simp only [PlaneTree.vertices_node, List.map_cons, List.map_flatten]
  congr 2
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [Function.comp_def]

private theorem whiteWord_node (ts : List PlaneTree) (a k : ℕ) :
    whiteWord (PlaneTree.node ts) a k =
      k :: forestWord (fun s r => whiteWord s r (a + 1)) ts (a + 1) := by
  rw [whiteWord, map_vertices_node, forestWord_eq_mapIdx]
  simp only [whiteColor, ↓reduceIte]
  congr 2
  apply map_children_congr
  intro i hi
  apply List.map_congr_left
  intro v hv
  cases v with
  | nil => simp [whiteColor, rank_nil]
  | cons j v =>
    have hv' := (PlaneTree.mem_vertices_iff _ _).mp hv
    have hp : ts[i].IsVertex (j :: v).dropLast := by
      have he := List.dropLast_concat_getLast (l := j :: v) (by simp)
      rw [← he] at hv'
      exact hv'.prefix
    have hr := position_cons hi hp
    simp only [List.dropLast_cons_cons, reduceCtorEq, ↓reduceIte] at ⊢
    change a + rank (PlaneTree.node ts) (i :: (j :: v).dropLast) + 1 =
      a + 1 + forestSize (ts.take i) + rank ts[i] (j :: v).dropLast + 1
    rw [hr]
    omega

private theorem blackWord_appendLastChild (ts : List PlaneTree) (c : PlaneTree) (a k : ℕ) :
    blackWord (PlaneTree.node (ts ++ [c])) a k =
      k :: (blackForestWord ts (a + 1) ++ blackWord c (a + 1 + forestSize ts) k) := by
  rw [blackWord, map_vertices_node, List.mapIdx_concat, List.flatten_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, blackColor, twigHead, ↓reduceIte]
  rw [blackForestWord, forestWord_eq_mapIdx]
  congr 2
  · apply congrArg List.flatten
    apply map_children_congr
    intro i hi
    have hi' : i < (ts ++ [c]).length := by simp; omega
    have hnot : i + 1 ≠ (ts ++ [c]).length := by simp; omega
    apply List.map_congr_left
    intro v hv
    have hget : (ts ++ [c])[i]'hi' = ts[i] := List.getElem_append_left hi
    have hg : (ts ++ [c])[i]? = some ts[i] := by
      rw [List.getElem?_eq_getElem hi', hget]
    have htake : (ts ++ [c]).take i = ts.take i := List.take_append_of_le_length hi.le
    have hv' := (PlaneTree.mem_vertices_iff _ _).mp hv
    have hp := (twigHead_spec ts[i] v hv').1.2.1
    obtain ⟨suffix, hsuffix⟩ := hp
    have hh : ts[i].IsVertex (twigHead ts[i] v) :=
      PlaneTree.IsVertex.prefix (v := suffix) (hsuffix.symm ▸ hv')
    have hr := position_cons (v := twigHead ts[i] v) hi'
      (show (ts ++ [c])[i]'hi' |>.IsVertex (twigHead ts[i] v) by rw [hget]; exact hh)
    rw [hget, htake] at hr
    simp only [PlaneTree.children_node, hg, PlaneTree.rootDegree_node, hnot, false_and,
      ↓reduceIte, reduceCtorEq]
    rw [hr]
    by_cases h : twigHead ts[i] v = []
    · simp [blackColor, h, rank_nil, Nat.add_assoc]
    · simp [blackColor, h, Nat.add_assoc]
  · apply List.map_congr_left
    intro v hv
    have hi : ts.length < (ts ++ [c]).length := by simp
    have hget : (ts ++ [c])[ts.length]'hi = c := by simp
    have htake : (ts ++ [c]).take ts.length = ts := by simp
    have hv' := (PlaneTree.mem_vertices_iff _ _).mp hv
    obtain ⟨suffix, hsuffix⟩ := (twigHead_spec c v hv').1.2.1
    have hh : c.IsVertex (twigHead c v) :=
      PlaneTree.IsVertex.prefix (v := suffix) (hsuffix.symm ▸ hv')
    have hr := position_cons (v := twigHead c v) hi
      (show (ts ++ [c])[ts.length]'hi |>.IsVertex (twigHead c v) by rw [hget]; exact hh)
    rw [hget, htake] at hr
    by_cases h : twigHead c v = []
    · simp [blackColor, h]
    · simp [blackColor, h, hr, Nat.add_assoc]

/-- Collapsing every tree of a forest preserves its size. -/
theorem forestSize_collapse (ts : List PlaneTree) :
    forestSize (ts.map jsCollapseEven) = forestSize ts := by
  simp [forestSize, List.map_map, Function.comp_def]

/-- A size-preserving map of trees leaves the forest offsets unchanged. -/
theorem forestWord_map {α : Type} (f : PlaneTree → PlaneTree)
    (h : ∀ t, (f t).size = t.size) (word : PlaneTree → ℕ → List α)
    (ts : List PlaneTree) (a : ℕ) :
    forestWord word (ts.map f) a = forestWord (fun t x => word (f t) x) ts a := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, forestWord, h, ih]

private theorem blackWord_chain_of_whiteWord (gs : List PlaneTree)
    (h : ∀ g ∈ gs, ∀ a k, whiteWord (jsCollapseEven g) a k =
      k :: blackForestWord (g.children.map jsCollapseEven) (a + 1))
    (a k : ℕ) :
    blackWord (jsChain (gs.map jsCollapseOdd)) a k =
      forestWord (fun g x => whiteWord (jsCollapseEven g) x k) gs a ++ [k] := by
  induction gs generalizing a with
  | nil => simp [jsChain, forestWord, blackWord, blackColor, twigHead]
  | cons g gs ih =>
    rw [List.map_cons, jsChain, ← PlaneTree.node_children g, jsCollapseOdd_node,
      appendLastChild, PlaneTree.children_node, blackWord_appendLastChild]
    have hg := h g List.mem_cons_self a k
    rw [forestWord, PlaneTree.node_children, hg,
      ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), forestSize_collapse]
    simp only [List.cons_append, List.append_assoc]
    have hsize : a + 1 + forestSize g.children = a + g.size := by
      conv_rhs => rw [← PlaneTree.node_children g, PlaneTree.size_node]
      simp only [forestSize, Nat.add_assoc]
    rw [hsize]

private theorem whiteWord_chain (bs : List PlaneTree)
    (h : ∀ b ∈ bs, ∀ g ∈ b.children, ∀ a k, whiteWord (jsCollapseEven g) a k =
      k :: blackForestWord (g.children.map jsCollapseEven) (a + 1))
    (a k : ℕ) :
    whiteWord (jsChain (bs.map jsCollapseOdd)) a k =
      k :: blackForestWord (bs.map jsCollapseEven) (a + 1) := by
  induction bs generalizing a k with
  | nil => simp [jsChain, whiteWord, whiteColor, blackForestWord, forestWord]
  | cons b bs ih =>
    have hb : ∀ g ∈ b.children, ∀ a k, whiteWord (jsCollapseEven g) a k =
        k :: blackForestWord (g.children.map jsCollapseEven) (a + 1) := h b List.mem_cons_self
    have htail := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    rw [List.map_cons, jsChain, ← PlaneTree.node_children b, jsCollapseOdd_node,
      appendLastChild, PlaneTree.children_node, whiteWord_node, forestWord_append]
    simp only [List.map_cons, blackForestWord, forestWord, List.append_nil, jsCollapseEven_node]
    rw [blackWord_chain_of_whiteWord _ hb, forestWord_map _ size_jsCollapseEven,
      forestSize_collapse, htail]
    have hsize : (jsChain (b.children.map jsCollapseOdd)).size =
        1 + forestSize b.children := by
      rw [← jsCollapseEven_node, size_jsCollapseEven, PlaneTree.size_node]
      rfl
    simp only [blackForestWord, hsize, List.append_assoc, List.cons_append,
      List.cons.injEq, true_and, List.append_cancel_left_eq]
    congr 1
    omega

private theorem whiteWord_collapse (t : PlaneTree) (a k : ℕ) :
    whiteWord (jsCollapseEven t) a k =
      k :: blackForestWord (t.children.map jsCollapseEven) (a + 1) := by
  suffices ∀ t : PlaneTree, (∀ a k, whiteWord (jsCollapseEven t) a k =
      k :: blackForestWord (t.children.map jsCollapseEven) (a + 1)) ∧
      (∀ g ∈ t.children, ∀ a k, whiteWord (jsCollapseEven g) a k =
        k :: blackForestWord (g.children.map jsCollapseEven) (a + 1)) from (this t).1 a k
  intro t
  induction t with
  | node ts ih =>
    simp only [PlaneTree.children_node]
    constructor
    · intro a k
      rw [jsCollapseEven_node]
      exact whiteWord_chain ts (fun b hb => (ih b hb).2) a k
    · intro g hg
      exact (ih g hg).1

private theorem blackWord_node (ts : List PlaneTree) :
    ∃ k, blackWord (PlaneTree.node ts) 0 k = k :: blackForestWord ts 1 ∧
      ∀ v, (PlaneTree.node ts).IsVertex v → twigHead (PlaneTree.node ts) v ≠ [] →
        rank (PlaneTree.node ts) (twigHead (PlaneTree.node ts) v) ≠ k := by
  by_cases hn : ts = []
  · subst ts
    refine ⟨0, by simp [blackWord, blackColor, twigHead, forestWord, blackForestWord], ?_⟩
    intro v hv h
    have he : v = [] := by simpa using (PlaneTree.mem_vertices_iff PlaneTree.leaf v).mpr hv
    subst v
    exact False.elim (h rfl)
  · let pre := ts.dropLast
    let c := ts.getLast hn
    have ht : pre ++ [c] = ts := List.dropLast_concat_getLast hn
    rw [← ht]
    refine ⟨1 + forestSize pre, ?_, ?_⟩
    · rw [blackWord_appendLastChild]
      simp only [blackForestWord, forestWord_append, forestWord, List.append_nil, Nat.zero_add]
    · intro v hv hne he
      let t := PlaneTree.node (pre ++ [c])
      have hi : pre.length < (pre ++ [c]).length := by simp
      have hh : t.IsVertex [pre.length] := by simp [t]
      have hget : (pre ++ [c])[pre.length]'hi = c := by simp
      have hhr := position_cons hi (v := []) (PlaneTree.isVertex_nil _)
      have hr : rank t [pre.length] = 1 + forestSize pre := by
        simpa [t, rank_nil] using hhr
      have heq := (rank_inj (twigHead_isVertex hv) hh).mp (he.trans hr.symm)
      have hh' : twigHead t (twigHead t v) = twigHead t [pre.length] := congrArg _ heq
      rw [twigHead_idempotent hv, twigHead_last_rootChild] at hh'
      exact hne hh'

/-- Every in-range DFS position gives a valid vertex. -/
theorem vertex_isVertex_of_lt {t : PlaneTree} {j : ℕ} (hj : j < t.size) :
    t.IsVertex (vertex t j) := by
  have hj' : j < t.vertices.length := by simpa using hj
  rw [vertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  exact (t.mem_vertices_iff _).mp (List.getElem_mem hj')

/-- Every positive in-range DFS position gives a nonroot vertex. -/
theorem vertex_ne_nil_of_pos {t : PlaneTree} {j : ℕ} (hj : j < t.size) (hpos : 0 < j) :
    vertex t j ≠ [] := by
  have hj' : j < t.vertices.length := by simpa using hj
  rw [vertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  intro he
  have hr := t.nodup_vertices.idxOf_getElem j hj'
  rw [he, ← rank, rank_nil] at hr
  omega

/-- The parent of a nonroot vertex is a vertex. -/
theorem dropLast_isVertex {t : PlaneTree} {v : List ℕ}
    (hv : t.IsVertex v) (hn : v ≠ []) : t.IsVertex v.dropLast := by
  have he := List.dropLast_concat_getLast hn
  rw [← he] at hv
  exact hv.prefix

/-- A mapped word at a valid index agrees with the map at that vertex. -/
theorem word_getD {α : Type} (t : PlaneTree) (F : List ℕ → α) (d : α) {j : ℕ}
    (hj : j < t.size) : (t.vertices.map F).getD j d = F (vertex t j) := by
  have hj' : j < t.vertices.length := by simpa using hj
  simp [vertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']

/-- Collapsing the children of the dual root exchanges sibling classes and last-child paths
at positive DFS indices. -/
theorem same_parent_collapse_iff_same_twig (t : PlaneTree) {i j : ℕ}
    (hi : i < t.size) (hj : j < t.size) (hi₀ : 0 < i) (hj₀ : 0 < j) :
    let w := jsCollapseEven t
    let b := PlaneTree.node (t.children.map jsCollapseEven)
    (vertex w i).dropLast = (vertex w j).dropLast ↔
      InSameTwig b (vertex b i) (vertex b j) := by
  dsimp only
  let w := jsCollapseEven t
  let b := PlaneTree.node (t.children.map jsCollapseEven)
  change (vertex w i).dropLast = (vertex w j).dropLast ↔ InSameTwig b (vertex b i) (vertex b j)
  have hw : w.size = t.size := size_jsCollapseEven t
  have hb : b.size = t.size := by
    conv_rhs => rw [← PlaneTree.node_children t]
    simp only [b, PlaneTree.size_node]
    change 1 + forestSize (t.children.map jsCollapseEven) = 1 + forestSize t.children
    rw [forestSize_collapse]
  have hiw : i < w.size := hw ▸ hi
  have hjw : j < w.size := hw ▸ hj
  have hib : i < b.size := hb ▸ hi
  have hjb : j < b.size := hb ▸ hj
  obtain ⟨k, hk, hk'⟩ := blackWord_node (t.children.map jsCollapseEven)
  have he : whiteWord w 0 k = blackWord b 0 k := (whiteWord_collapse t 0 k).trans hk.symm
  have get {p : ℕ} (hpw : p < w.size) (hpb : p < b.size) :
      whiteColor w 0 k (vertex w p) = blackColor b 0 k (vertex b p) := by
    have hh := congrArg (fun l : List ℕ => l.getD p 0) he
    simpa only [whiteWord, blackWord, word_getD _ _ _ hpw, word_getD _ _ _ hpb] using hh
  have h₁ := vertex_isVertex_of_lt hiw
  have h₂ := vertex_isVertex_of_lt hjw
  have h₃ := vertex_isVertex_of_lt hib
  have h₄ := vertex_isVertex_of_lt hjb
  have hni := vertex_ne_nil_of_pos hiw hi₀
  have hnj := vertex_ne_nil_of_pos hjw hj₀
  have hwiff : whiteColor w 0 k (vertex w i) = whiteColor w 0 k (vertex w j) ↔
      (vertex w i).dropLast = (vertex w j).dropLast := by
    simpa only [whiteColor, hni, hnj, ↓reduceIte, Nat.zero_add, Nat.add_right_cancel_iff] using
      rank_inj (dropLast_isVertex h₁ hni) (dropLast_isVertex h₂ hnj)
  have hbiff : blackColor b 0 k (vertex b i) = blackColor b 0 k (vertex b j) ↔
      twigHead b (vertex b i) = twigHead b (vertex b j) := by
    change (if twigHead b (vertex b i) = [] then k else _) =
      (if twigHead b (vertex b j) = [] then k else _) ↔ _
    by_cases hxi : twigHead b (vertex b i) = [] <;>
      by_cases hxj : twigHead b (vertex b j) = []
    · simp [hxi, hxj]
    · have hnot : rank b (twigHead b (vertex b j)) ≠ k := hk' _ h₄ hxj
      simp [hxi, hxj, Ne.symm hnot, Ne.symm hxj]
    · have hnot : rank b (twigHead b (vertex b i)) ≠ k := hk' _ h₃ hxi
      simp [hxi, hxj, hnot]
    · simpa only [hxi, hxj, ↓reduceIte, Nat.zero_add] using
        rank_inj (twigHead_isVertex h₃) (twigHead_isVertex h₄)
  rw [← hwiff, get hiw hib, get hjw hjb, hbiff, inSameTwig_iff_head h₃ h₄]

end SimplyGeneratedNoncrossingPartitions.Proposition4
