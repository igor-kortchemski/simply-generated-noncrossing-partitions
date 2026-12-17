/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import BGW.Combinatorics.NonCrossing.Sibling
public import BGW.Laminations.Cadlag
public import BGW.Multitype.TwoType.JansonStefansson
public import BGW.Skorokhod.ExitPartition
public import BGW.StableTrees.UnitExcursionLawBasic
public import BGW.Tree.SimplyGenerated

/-!
# Statements on trees and paths

Propositions 4 to 7, Corollary 8, Theorems 10 and 11, Propositions 19 and 20, Theorem 21 and
Lemmas 22 and 23 of *Simply generated non-crossing partitions*.

Plane trees are `BGW.PlaneTree`. A vertex is a list of child indices starting at `0` (the paper
numbers children from `1`), and `t.vertices` lists the vertices `u(0), u(1), …` in lexicographical
order, so that `u(i)` is `vertex t i`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions

/-! ## Dual trees and the two bijections (Section 2.1) -/

/-- `i` is the smallest element of an outer block of the restriction of `P` to the labels `[a, b)`,
a block which no other block of this restriction encloses. (`[a, b)` is a union of blocks.) -/
def IsOuterMin {n : ℕ} (P : NonCrossingPartition n) (a b : ℕ) (i : Fin n) : Prop :=
  a ≤ i ∧ (i : ℕ) < b ∧ (∀ k ∈ P.1.part i, i ≤ k) ∧
    ∀ j k : Fin n, a ≤ j → (k : ℕ) < b → k ∈ P.1.part j → ¬ (j < i ∧ i < k)

/-- The pairs of successive elements of the block of `i`, in increasing order. -/
def blockGaps {n : ℕ} (P : NonCrossingPartition n) (i : Fin n) : List (Fin n × Fin n) :=
  let l := (P.1.part i).sort (· ≤ ·)
  l.zip l.tail

/-- The subtree of the dual tree hanging from the white vertex of the face that touches the circle
just before `a` and just after `b - 1`, for the labels `[a, b)`: the children of this white vertex
are the black vertices of the outer blocks, in increasing order; the children of the black vertex
of a block `b₁ < ⋯ < b_k` are the white vertices of the `k - 1` faces behind the chords
`[b_j, b_{j+1}]`, each treated in the same way with the labels strictly between `b_j` and
`b_{j+1}`. The first argument bounds the depth of the recursion; `n + 1` is enough. -/
def whiteSubtree {n : ℕ} (P : NonCrossingPartition n) : ℕ → ℕ → ℕ → PlaneTree
  | 0, _, _ => PlaneTree.leaf
  | f + 1, a, b => by
    classical exact PlaneTree.node (((List.finRange n).filter (IsOuterMin P a b)).map fun i =>
      PlaneTree.node ((blockGaps P i).map fun p => whiteSubtree P f (p.1 + 1) p.2))

/-- `T°(P)`: the dual tree of `P` rooted at the white vertex of the face containing `1` and `n`, the
black vertex of the block of `1` being its first child. -/
def whiteDualTree {n : ℕ} (P : NonCrossingPartition n) : PlaneTree := whiteSubtree P (n + 1) 0 n

/-- `T•(P)`: the dual tree of `P` rooted at the black vertex of the block of `n`, the white vertex
of the face containing `1` and `n` being its first child. If the block of `n` is
`b₁ < ⋯ < b_k = n`, the other children are the white vertices behind the chords
`[b_j, b_{j+1}]`, and the first one has for children the outer blocks of `[1, b₁)`. -/
def blackDualTree : ∀ {n : ℕ}, NonCrossingPartition n → PlaneTree
  | 0, _ => PlaneTree.leaf
  | m + 1, P =>
    let B := P.1.part (Fin.last m)
    PlaneTree.node (whiteSubtree P (m + 2) 0 (B.min' (P.1.nonempty_of_mem_parts
        (P.1.part_mem.2 (Finset.mem_univ _)))) ::
      (blockGaps P (Fin.last m)).map fun p => whiteSubtree P (m + 2) (p.1 + 1) p.2)

/-- The Janson–Stefánsson bijection `𝒢`. -/
abbrev jansonStefansson : PlaneTree → PlaneTree := BGW.Multitype.TwoType.jsCollapseEven

/-- `𝒯°(P) = 𝒢(T°(P))`. -/
def whiteTree {n : ℕ} (P : NonCrossingPartition n) : PlaneTree := jansonStefansson (whiteDualTree P)

/-- `𝒯•(P) = 𝒢(T•(P))`. -/
def blackTree {n : ℕ} (P : NonCrossingPartition n) : PlaneTree := jansonStefansson (blackDualTree P)

/-- `u(i)`, the `i`-th vertex in lexicographical order, starting from the root `u(0)`. -/
def vertex (t : PlaneTree) (i : ℕ) : List ℕ := t.vertices.getD i []

/-- `v` is the last child of its parent. -/
def IsLastChild (t : PlaneTree) (v : List ℕ) : Prop :=
  ∃ (p : List ℕ) (i : ℕ), v = p ++ [i] ∧ t.IsVertex v ∧ ¬ t.IsVertex (p ++ [i + 1])

/-- The path from `u` to `v` is a twig: `u` is an ancestor of `v` or `v` itself, and every vertex
of this path except `u` is the last child of its parent. -/
def IsTwig (t : PlaneTree) (u v : List ℕ) : Prop :=
  t.IsVertex v ∧ u <+: v ∧ ∀ x, u <+: x → x <+: v → x ≠ u → IsLastChild t x

/-- `x` and `y` belong to a same twig. -/
def InSameTwig (t : PlaneTree) (x y : List ℕ) : Prop :=
  ∃ u v, IsTwig t u v ∧ (u <+: x ∧ x <+: v) ∧ (u <+: y ∧ y <+: v)

/-- `v` is attached to `u` in `𝓑(τ)`: either `u` and `v` are consecutive children in `τ`, or `v` is
the first child of its parent `p` and `u` is the oldest ancestor of `p` (the closest to the root)
such that the path from `u` to `p` is a twig. -/
def NewEdge (τ : PlaneTree) (u v : List ℕ) : Prop :=
  τ.IsVertex v ∧ ((∃ (p : List ℕ) (i : ℕ), u = p ++ [i] ∧ v = p ++ [i + 1]) ∨
    ∃ p : List ℕ, v = p ++ [0] ∧ IsTwig τ u p ∧ ∀ u', IsTwig τ u' p → u <+: u')

/-- `τ' = 𝓑(τ)`: `τ'` has as many vertices as `τ` and, the vertices being identified through the
lexicographical orders, `v` is a child of `u` in `τ'` if and only if it is attached to `u`. -/
def IsTransform (τ τ' : PlaneTree) : Prop :=
  τ'.size = τ.size ∧ ∀ i j : ℕ, i < τ.size → j < τ.size →
    ((∃ r : ℕ, vertex τ' j = vertex τ' i ++ [r]) ↔ NewEdge τ (vertex τ i) (vertex τ j))

/-! ## Simply generated trees (Sections 2.2 and 3.1) -/

/-- The plane trees with `n` vertices. -/
abbrev SizedTree (n : ℕ) : Type := {t : PlaneTree // t.size = n}

/-- `Ω^w(τ)`, the product over the vertices `u` of `τ` of `w(k_u)`. -/
def treeWeight (w : ℕ → ℝ≥0) (τ : PlaneTree) : ℝ≥0 := (τ.degrees.map w).prod

/-- The total weight of the trees with `n` vertices. -/
def treePartitionFunction (w : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 := ∑ t : SizedTree n, treeWeight w t.1

/-- `ℚ^w_n(τ)`, for a tree `τ` with `n` vertices. -/
def treeLaw (w : ℕ → ℝ≥0) (n : ℕ) (τ : PlaneTree) : ℝ≥0 :=
  treeWeight w τ / treePartitionFunction w n

/-- `E[F(T_n)]` for `T_n` of law `ℚ^w_n`. -/
def treeExpectation (w : ℕ → ℝ≥0) (n : ℕ) (F : PlaneTree → ℝ) : ℝ :=
  ∑ t : SizedTree n, (treeLaw w n t.1 : ℝ) * F t.1

/-- `n → ∞` along the sizes for which `ℚ^w_n` is defined. -/
def treeAdmissible (w : ℕ → ℝ≥0) : Filter ℕ := atTop ⊓ 𝓟 {n | 0 < treePartitionFunction w n}

/-- `ℙ^w_n(P)`. -/
def partitionLaw (w : ℕ → ℝ≥0) (n : ℕ) (P : NonCrossingPartition n) : ℝ≥0 :=
  blockWeight w P / partitionFunction w n

/-- `Ω^{(w^e, w^o)}(τ)`: the product of `w^e(k_u)` over the vertices `u` at even generation and of
`w^o(k_u)` over the vertices at odd generation. -/
def twoTypeWeight (we wo : ℕ → ℝ≥0) (τ : PlaneTree) : ℝ≥0 :=
  (List.zipWith (fun u k => if Even u.length then we k else wo k) τ.vertices τ.degrees).prod

/-- The total two-type weight of the trees with `n` vertices. -/
def twoTypePartitionFunction (we wo : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ∑ t : SizedTree n, twoTypeWeight we wo t.1

/-- `ℚ^{(w^e, w^o)}_n(τ)`, for a tree `τ` with `n` vertices. -/
def twoTypeLaw (we wo : ℕ → ℝ≥0) (n : ℕ) (τ : PlaneTree) : ℝ≥0 :=
  twoTypeWeight we wo τ / twoTypePartitionFunction we wo n

/-! ## Łukasiewicz paths (Section 4.1) -/

/-- The Łukasiewicz path: `𝒲_0 = 0` and `𝒲_{j+1} = 𝒲_j + k_{u(j)} - 1`. -/
def lukasiewicz (τ : PlaneTree) (j : ℕ) : ℤ := ((τ.degrees.take j).map fun k : ℕ => (k : ℤ) - 1).sum

/-- `k_j = W_{j+1} - W_j + 1`. -/
def pathDegree (W : ℕ → ℤ) (j : ℕ) : ℕ := (W (j + 1) - W j + 1).toNat

/-- `s^j_l = inf{m ≥ j + 1 : W_m = W_{j+1} - (l - 1)}` for `1 ≤ l ≤ k_j`, and
`s^j_{k_j + 1} = j + 1`. -/
def childIndex (W : ℕ → ℤ) (j l : ℕ) : ℕ :=
  if l = pathDegree W j + 1 then j + 1
  else sInf {m | j + 1 ≤ m ∧ W m = W (j + 1) - ((l : ℤ) - 1)}

/-- `𝐏(W)`, the union over `0 ≤ j ≤ n - 1` with `k_j ≥ 1` and `1 ≤ l ≤ k_j` of the chords
`[exp(-2iπ s^j_l / n), exp(-2iπ s^j_{l+1} / n)]`. -/
def pathChordUnion (n : ℕ) (W : ℕ → ℤ) : Set ℂ :=
  ⋃ (j : ℕ) (_ : j < n) (l : ℕ) (_ : 1 ≤ l ∧ l ≤ pathDegree W j),
    segment ℝ (Complex.exp (-2 * Complex.I * Real.pi * (childIndex W j l : ℂ) / (n : ℂ)))
      (Complex.exp (-2 * Complex.I * Real.pi * (childIndex W j (l + 1) : ℂ) / (n : ℂ)))

/-! ## The stable excursion and the stable lamination (Sections 4.2 to 4.4) -/

/-- The rescaled Łukasiewicz path `(𝒲_{⌊ns⌋}(τ) / b)_{0 ≤ s ≤ 1}`. -/
def scaledPath (n : ℕ) (b : ℝ) (τ : PlaneTree) : Skorokhod.D 1 ℝ :=
  Skorokhod.realStepPath 1 n b fun i => ((τ.degrees.getD i 1 : ℕ) : ℝ) - 1

/-- `𝐋(Z)`, the union of the chords `[exp(-2iπs), exp(-2iπt)]` with `s ≃^Z t`: `s = t`, or `s < t`
and `t = inf{u > s : Z(u) ≤ Z(s-)}`, or the same with `s` and `t` exchanged. -/
def codedUnion (Z : Skorokhod.D 1 ℝ) : Set ℂ :=
  ⋃ p ∈ Laminations.cadlagChordRelation Z,
    segment ℝ (Laminations.boundaryPoint p.1 : ℂ) (Laminations.boundaryPoint p.2 : ℂ)

/-- The setting of Lemmas 22 and 23, for a fixed path `Z` (a realization of `X^ex_α`): along a
subsequence `n_k → ∞`, the partitions `P_k` of `[n_k]` have rescaled Łukasiewicz paths converging
to `Z`, with scales `b_k → ∞`, and converge to `L_∞` for the Hausdorff distance. -/
structure IsSubsequentialLimit (Z : Skorokhod.D 1 ℝ) (L : NonemptyCompacts ℂ) (size : ℕ → ℕ)
    (P : ∀ k, NonCrossingPartition (size k)) (b : ℕ → ℝ) : Prop where
  size_tendsto : Tendsto size atTop atTop
  scale_pos : ∀ k, 0 < b k
  scale_tendsto : Tendsto b atTop atTop
  path_tendsto : Tendsto (fun k => scaledPath (size k) (b k) (whiteTree (P k))) atTop (𝓝 Z)
  compact_tendsto : Tendsto (fun k => toCompact (size k) (P k)) atTop (𝓝 L)

end SimplyGeneratedNoncrossingPartitions
