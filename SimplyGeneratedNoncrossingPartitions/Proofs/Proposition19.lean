/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import BGW.Tree.Forest
public import BGW.Tree.Height

/-!
# Child indices on the Łukasiewicz path (Proposition 19)

The first time after `j + 1` that the Łukasiewicz path reaches the level `W_{j+1} - (l - 1)` is the
depth-first index of the `l`-th child of the `j`-th vertex. This also gives the parent and the child
number of each non-root vertex.
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

private def childOffset (ts : List PlaneTree) (r : ℕ) : ℕ :=
  PlaneForest.size (ts.take r)

private def flattenOffset {α : Type*} (blocks : List (List α)) (i j : ℕ) : ℕ :=
  ((blocks.take i).map List.length).sum + j

private theorem getElem?_flattenOffset {α : Type*} (blocks : List (List α)) (i : ℕ)
    (hi : i < blocks.length) (j : ℕ) (hj : j < blocks[i].length) :
    blocks.flatten[flattenOffset blocks i j]? = some blocks[i][j] := by
  have hsplit : blocks = blocks.take i ++ blocks[i] :: blocks.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hflat : blocks.flatten = (blocks.take i).flatten ++
      (blocks[i] ++ (blocks.drop (i + 1)).flatten) := by
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using
      congrArg List.flatten hsplit
  have hlen : (blocks.take i).flatten.length = ((blocks.take i).map List.length).sum :=
    List.length_flatten
  rw [hflat, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _)]
  have hidx : flattenOffset blocks i j - (blocks.take i).flatten.length = j := by
    rw [hlen]
    exact Nat.add_sub_cancel_left _ _
  rw [hidx, List.getElem?_append_left hj]
  exact List.getElem?_eq_getElem hj

private theorem length_vertex_blocks (ts : List PlaneTree) (f : ℕ → ℕ) :
    ((ts.mapIdx fun k c => c.vertices.map (List.cons (f k))).flatten).length =
      (ts.map PlaneTree.size).sum := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.length_append, List.length_map,
      PlaneTree.length_vertices, List.map_cons, List.sum_cons]
    rw [ih (fun i => f (i + 1))]

private theorem take_mapIdx_vertices (ts : List PlaneTree) (r : ℕ) (f : ℕ → ℕ) :
    (ts.mapIdx fun k c => c.vertices.map (List.cons (f k))).take r =
      (ts.take r).mapIdx fun k c => c.vertices.map (List.cons (f k)) := by
  induction ts generalizing r f with
  | nil => simp
  | cons t ts ih =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [List.mapIdx_cons, List.take_succ_cons]
      rw [ih r (fun i => f (i + 1))]

private theorem vertex_blocks_getElem (ts : List PlaneTree) (r : ℕ) (hr : r < ts.length) :
    ((ts.mapIdx fun k c => c.vertices.map (List.cons k)).flatten)[childOffset ts r]? =
      some [r] := by
  let blocks := ts.mapIdx fun k c => c.vertices.map (List.cons k)
  have hrblocks : r < blocks.length := by simpa [blocks] using hr
  have hzero : 0 < blocks[r].length := by
    simp [blocks, PlaneTree.size_pos]
  have h := getElem?_flattenOffset blocks r hrblocks 0 hzero
  have hoffset : flattenOffset blocks r 0 = childOffset ts r := by
    simp only [flattenOffset, Nat.add_zero, childOffset, PlaneForest.size]
    rw [← List.length_flatten, take_mapIdx_vertices]
    exact length_vertex_blocks (ts.take r) id
  rw [hoffset] at h
  have hrv : 0 < ts[r].vertices.length := by
    simp [PlaneTree.size_pos]
  have hroot : ts[r].vertices[0]'hrv = [] := by
    have hzero : ts[r].vertices[0]? = some [] := by
      rw [← PlaneTree.node_children ts[r], PlaneTree.vertices_node]
      rfl
    exact (List.getElem?_eq_some_iff.mp hzero).2
  simpa [blocks, hroot] using h

private theorem node_vertex_childStart (ts : List PlaneTree) (r : ℕ) (hr : r < ts.length) :
    (PlaneTree.node ts).vertices[1 + childOffset ts r]? = some [r] := by
  rw [PlaneTree.vertices_node, show 1 + childOffset ts r = childOffset ts r + 1 by omega,
    List.getElem?_cons_succ]
  exact vertex_blocks_getElem ts r hr

private theorem bg_lukasiewicz_add (t : PlaneTree) (i k : ℕ) :
    t.lukasiewicz (i + k) = t.lukasiewicz i + ((t.increments.drop i).take k).sum := by
  simp only [PlaneTree.lukasiewicz, List.take_add, List.sum_append]

private theorem take_drop_increments_fringe {t s : PlaneTree} {u : List ℕ} {i k : ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) (hk : k ≤ s.size) :
    (t.increments.drop i).take k = s.increments.take k := by
  obtain ⟨rest, hrest⟩ := PlaneTree.increments_fringe_prefix hi hs
  rw [← hrest, List.take_append_of_le_length (by simpa only [PlaneTree.length_increments]
    using hk)]

private theorem node_lukasiewicz_one (ts : List PlaneTree) :
    (PlaneTree.node ts).lukasiewicz 1 = (ts.length : ℤ) - 1 := by
  simp [PlaneTree.lukasiewicz]

private theorem node_lukasiewicz_childStart (ts : List PlaneTree) (r : ℕ)
    (hr : r ≤ ts.length) :
    (PlaneTree.node ts).lukasiewicz (1 + childOffset ts r) =
      (ts.length : ℤ) - 1 - r := by
  rw [PlaneTree.lukasiewicz, PlaneTree.increments_node,
    show 1 + childOffset ts r = childOffset ts r + 1 by omega, List.take_succ_cons,
    List.sum_cons]
  change (ts.length : ℤ) - 1 + ((PlaneForest.increments ts).take (childOffset ts r)).sum = _
  rw [childOffset, PlaneForest.sum_take_increments_size_take ts hr]
  omega

private theorem node_lukasiewicz_after_childStart (ts : List PlaneTree) (i : ℕ) :
    (PlaneTree.node ts).lukasiewicz (1 + i) = (ts.length : ℤ) - 1 +
      ((PlaneForest.increments ts).take i).sum := by
  rw [bg_lukasiewicz_add, node_lukasiewicz_one, PlaneTree.increments_node,
    List.drop_succ_cons]
  rfl

private theorem childStart_lt_size (ts : List PlaneTree) (r : ℕ) (hr : r < ts.length) :
    1 + childOffset ts r < (PlaneTree.node ts).size := by
  have h := (List.getElem?_eq_some_iff.mp (node_vertex_childStart ts r hr)).1
  simpa only [PlaneTree.length_vertices] using h

private theorem fringe_vertex_childStart {t s : PlaneTree} {u : List ℕ} {j r : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s) (hr : r < s.rootDegree) :
    t.vertices[j + (1 + childOffset s.children r)]? = some (u ++ [r]) := by
  have hr' : r < s.children.length := hr
  have hlocal : (s.vertices.map (fun v => u ++ v))[1 + childOffset s.children r]? =
      some (u ++ [r]) := by
    rw [List.getElem?_map, ← PlaneTree.node_children s, PlaneTree.children_node,
      node_vertex_childStart s.children r hr']
    rfl
  have hp : 1 + childOffset s.children r < s.size := by
    rw [← PlaneTree.node_children s, PlaneTree.children_node]
    exact childStart_lt_size s.children r hr'
  obtain ⟨rest, hrest⟩ := PlaneTree.vertices_fringe_prefix hj hs
  rw [← List.getElem?_drop, ← hrest, List.getElem?_append_left
    (by simpa only [List.length_map, PlaneTree.length_vertices] using hp)]
  exact hlocal

private theorem fringe_lukasiewicz_add {t s : PlaneTree} {u : List ℕ} {j k : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s) (hk : k ≤ s.size) :
    t.lukasiewicz (j + k) = t.lukasiewicz j + s.lukasiewicz k := by
  rw [bg_lukasiewicz_add, take_drop_increments_fringe hj hs hk]
  rfl

private theorem isLeast_childStart {t s : PlaneTree} {u : List ℕ} {j r : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s) (hr : r < s.rootDegree) :
    IsLeast {m | j + 1 ≤ m ∧ t.lukasiewicz m = t.lukasiewicz (j + 1) - r}
      (j + (1 + childOffset s.children r)) := by
  have hr' : r < s.children.length := hr
  have hsize : 1 + childOffset s.children r < s.size := by
    rw [← PlaneTree.node_children s, PlaneTree.children_node]
    exact childStart_lt_size s.children r hr'
  have hnext : t.lukasiewicz (j + 1) = t.lukasiewicz j + ((s.children.length : ℤ) - 1) := by
    rw [fringe_lukasiewicz_add hj hs (by omega : 1 ≤ s.size)]
    rw [← PlaneTree.node_children s, PlaneTree.children_node, node_lukasiewicz_one]
  have hvalue : t.lukasiewicz (j + (1 + childOffset s.children r)) =
      t.lukasiewicz (j + 1) - r := by
    rw [fringe_lukasiewicz_add hj hs hsize.le]
    have hsnode : s.lukasiewicz (1 + childOffset s.children r) =
        (s.children.length : ℤ) - 1 - r := by
      rw [← PlaneTree.node_children s, PlaneTree.children_node]
      exact node_lukasiewicz_childStart s.children r hr'.le
    rw [hsnode, hnext]
    omega
  refine ⟨⟨by omega, hvalue⟩, ?_⟩
  intro m hm
  by_contra hms
  change j + 1 ≤ m ∧ t.lukasiewicz m = t.lukasiewicz (j + 1) - r at hm
  have hi : m - (j + 1) < childOffset s.children r := by omega
  have hisize : 1 + (m - (j + 1)) ≤ s.size := by omega
  have hafter : t.lukasiewicz m = t.lukasiewicz (j + 1) +
      ((PlaneForest.increments s.children).take (m - (j + 1))).sum := by
    have hm' : m = j + (1 + (m - (j + 1))) := by omega
    conv_lhs => rw [hm']
    rw [fringe_lukasiewicz_add hj hs hisize]
    have hsnode : s.lukasiewicz (1 + (m - (j + 1))) =
        (s.children.length : ℤ) - 1 +
          ((PlaneForest.increments s.children).take (m - (j + 1))).sum := by
      rw [← PlaneTree.node_children s, PlaneTree.children_node]
      exact node_lukasiewicz_after_childStart s.children (m - (j + 1))
    rw [hsnode, hnext]
    omega
  have hgt := PlaneForest.sum_take_increments_gt_before_size_take s.children hr'.le hi
  rw [hafter] at hm
  change -(r : ℤ) < ((PlaneForest.increments s.children).take (m - (j + 1))).sum at hgt
  omega

private theorem lukasiewicz_eq (t : PlaneTree) (j : ℕ) :
    SimplyGeneratedNoncrossingPartitions.lukasiewicz t j = t.lukasiewicz j := by
  simp [SimplyGeneratedNoncrossingPartitions.lukasiewicz, PlaneTree.lukasiewicz,
    PlaneTree.increments, ← List.map_take]

private theorem vertices_getElem (t : PlaneTree) {j : ℕ} (hj : j < t.size) :
    t.vertices[j]? = some (vertex t j) := by
  rw [List.getElem?_eq_some_iff]
  have hj' : j < t.vertices.length := by simpa using hj
  exact ⟨hj', by simp only [vertex, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj', Option.getD_some]⟩

/-- At a vertex time, the degree is the next increment of the Łukasiewicz path plus one. -/
theorem pathDegree_lukasiewicz (t : PlaneTree) {j : ℕ} (hj : j < t.size) :
    pathDegree (lukasiewicz t) j = t.degrees.getD j 0 := by
  have hj' : j < t.degrees.length := by simpa using hj
  simp only [pathDegree, lukasiewicz, List.take_add_one, List.getElem?_eq_getElem hj',
    Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero, List.getD_eq_getElem?_getD, Option.getD_some]
  omega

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

/-- The path child index is the DFS start of the corresponding child subtree. -/
theorem childIndex_lukasiewicz {t s : PlaneTree} {u : List ℕ} {j l : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (hl : 1 ≤ l) (hlk : l ≤ s.rootDegree) :
    childIndex (lukasiewicz t) j l =
      j + 1 + ((s.children.take (l - 1)).map PlaneTree.size).sum := by
  have hjt : j < t.size := by
    simpa only [PlaneTree.length_vertices] using (List.getElem?_eq_some_iff.mp hj).1
  have hdegree : t.degrees.getD j 0 = s.rootDegree := degree_at_fringe hj hs
  have hne : l ≠ pathDegree (lukasiewicz t) j + 1 := by
    rw [pathDegree_lukasiewicz t hjt, hdegree]
    omega
  rw [childIndex, ite_eq_right hne]
  have hr : l - 1 < s.rootDegree := by omega
  have hleast := isLeast_childStart hj hs hr
  have hleast' : IsLeast {m | j + 1 ≤ m ∧
      lukasiewicz t m = lukasiewicz t (j + 1) - (l - 1 : ℕ)}
      (j + (1 + childOffset s.children (l - 1))) := by
    simpa only [lukasiewicz_eq] using hleast
  change sInf {m | j + 1 ≤ m ∧
    lukasiewicz t m = lukasiewicz t (j + 1) - ((l : ℤ) - 1)} =
      j + 1 + ((s.children.take (l - 1)).map PlaneTree.size).sum
  have heq := hleast'.csInf_eq
  simpa only [childOffset, PlaneForest.size, Nat.add_assoc, Nat.cast_sub hl,
    Nat.cast_one] using heq

/-- The vertex at a path child index is the addressed child. -/
theorem vertex_childIndex_lukasiewicz {t s : PlaneTree} {u : List ℕ} {j l : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (hl : 1 ≤ l) (hlk : l ≤ s.rootDegree) :
    vertex t (childIndex (lukasiewicz t) j l) = u ++ [l - 1] := by
  rw [childIndex_lukasiewicz hj hs hl hlk]
  have hv : t.vertices[j + 1 +
      ((s.children.take (l - 1)).map PlaneTree.size).sum]? = some (u ++ [l - 1]) := by
    simpa only [childOffset, PlaneForest.size, Nat.add_assoc] using
      fringe_vertex_childStart hj hs (show l - 1 < s.rootDegree by omega)
  rw [vertex, List.getD_eq_getElem?_getD, hv]
  rfl

/-- Proposition 19: the child DFS indices are the first visits to their path levels. -/
theorem proposition19_proof {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n + 1) (j : ℕ)
    (hj : j + 1 ≤ n) (l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ τ.degrees.getD j 0) :
    ∃ s : ℕ, IsLeast {m | j + 1 ≤ m ∧
      lukasiewicz τ m = lukasiewicz τ (j + 1) - (l - 1 : ℕ)} s ∧
      s ≤ n ∧ vertex τ s = vertex τ j ++ [l - 1] := by
  have hjt : j < τ.size := by omega
  have hjv := vertices_getElem τ hjt
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff τ (vertex τ j)).mp
    (List.mem_of_getElem? hjv)
  have hdegree : τ.degrees.getD j 0 = s.rootDegree := degree_at_fringe hjv hs
  have hr : l - 1 < s.rootDegree := by omega
  let c := j + (1 + childOffset s.children (l - 1))
  have hleast : IsLeast {m | j + 1 ≤ m ∧
      lukasiewicz τ m = lukasiewicz τ (j + 1) - (l - 1 : ℕ)} c := by
    simpa only [lukasiewicz_eq, c] using isLeast_childStart hjv hs hr
  have hv : τ.vertices[c]? = some (vertex τ j ++ [l - 1]) := by
    simpa only [c] using fringe_vertex_childStart hjv hs hr
  have hct : c < τ.size := by
    simpa only [PlaneTree.length_vertices] using (List.getElem?_eq_some_iff.mp hv).1
  refine ⟨c, hleast, by omega, ?_⟩
  rw [vertex, List.getD_eq_getElem?_getD, hv]
  rfl

/-- Every nonroot DFS vertex has a unique parent index and one-based child number. -/
theorem existsUnique_parent_child (t : PlaneTree) {i : ℕ} (hi : 0 < i) (hit : i < t.size) :
    ∃! x : ℕ × ℕ, x.1 < t.size ∧ 1 ≤ x.2 ∧
      vertex t i = vertex t x.1 ++ [x.2 - 1] := by
  have hil : i < t.vertices.length := by simpa using hit
  have hi' := vertices_getElem t hit
  have hu : vertex t i ≠ [] := by
    intro hu
    have hroot : t.vertices[0]? = some [] := by
      rw [← PlaneTree.node_children t, PlaneTree.vertices_node]
      rfl
    have hi0 : i = 0 := (PlaneTree.nodup_vertices t).eq_of_getElem?_eq hil (by
      rw [hi', hroot, hu])
    omega
  have hiv : t.IsVertex (vertex t i) :=
    (PlaneTree.mem_vertices_iff t _).mp (List.mem_of_getElem? hi')
  have hdecomp := List.dropLast_append_getLast hu
  have hparent : t.IsVertex (vertex t i).dropLast := by
    apply PlaneTree.IsVertex.prefix (u := (vertex t i).dropLast)
      (v := [(vertex t i).getLast hu])
    rw [hdecomp]
    exact hiv
  obtain ⟨j, hj⟩ := List.getElem?_of_mem
    ((PlaneTree.mem_vertices_iff t _).mpr hparent)
  have hjt : j < t.size := by
    simpa only [PlaneTree.length_vertices] using (List.getElem?_eq_some_iff.mp hj).1
  have hjp : vertex t j = (vertex t i).dropLast := by
    rw [vertex, List.getD_eq_getElem?_getD, hj]
    rfl
  refine ⟨⟨j, (vertex t i).getLast hu + 1⟩, ⟨hjt, by omega, ?_⟩, ?_⟩
  · rw [hjp, Nat.add_sub_cancel]
    exact hdecomp.symm
  · intro y hy
    have hyt : y.1 < t.size := hy.1
    have hyl : 1 ≤ y.2 := hy.2.1
    have hye : vertex t i = vertex t y.1 ++ [y.2 - 1] := hy.2.2
    have hyp : vertex t y.1 = (vertex t i).dropLast := by
      rw [hye]
      simp
    have hyj : y.1 = j := (PlaneTree.nodup_vertices t).eq_of_getElem?_eq
      (by simpa only [PlaneTree.length_vertices] using hyt) (by
        rw [vertices_getElem t hyt, hj, hyp])
    have hlast : y.2 - 1 = (vertex t i).getLast hu := by
      have he : (vertex t i).dropLast ++ [y.2 - 1] =
          (vertex t i).dropLast ++ [(vertex t i).getLast hu] := by
        calc
          (vertex t i).dropLast ++ [y.2 - 1] = vertex t y.1 ++ [y.2 - 1] := by rw [hyp]
          _ = vertex t i := hye.symm
          _ = (vertex t i).dropLast ++ [(vertex t i).getLast hu] := hdecomp.symm
      exact List.cons.inj (List.append_cancel_left he) |>.1
    apply Prod.ext hyj
    dsimp
    omega

end SimplyGeneratedNoncrossingPartitions
