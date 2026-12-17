/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Binary trees and the sizes of their branches

A binary tree with `N - 1` leaves, and one more leaf attached to its root, has `N` leaves. Each edge
splits them into two groups. The definitions below describe the largest size of the smaller group,
its exact enumeration by the three branches of a central vertex, and the step function which
approximates its density. -/

@[expose] public section

namespace SimplyGeneratedNoncrossingPartitions.BinaryTrees

/-- The maximum, over the subtrees `s` of `t`, of the smaller of `s.numLeaves` and
`N - s.numLeaves`. -/
def maxSide (N : ℕ) : BinaryTree Unit → ℕ
  | .nil => min 1 (N - 1)
  | .node _ l r =>
      max (min (l.numLeaves + r.numLeaves) (N - (l.numLeaves + r.numLeaves)))
        (max (maxSide N l) (maxSide N r))

/-- The pairs `(a, b)` such that `a`, `b` and `N - a - b` are positive and less than `N / 2`. -/
def centralPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ Finset.range N ×ˢ Finset.range N |
    0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < N ∧ 2 * p.1 < N ∧ 2 * p.2 < N ∧ N < 2 * (p.1 + p.2)}

/-- The number of triples of binary trees with `a`, `b` and `c` leaves. -/
def tripleCount (a b c : ℕ) : ℕ := catalan (a - 1) * catalan (b - 1) * catalan (c - 1)

/-- The step function equal, on `[a / N, (a + 1) / N)`, to `N` times the probability that one of the
three branches has size `a` and the two others have sizes less than `a`. -/
noncomputable def stepDensity (N : ℕ) (x : ℝ) : ℝ :=
  if 2 * ⌊(N : ℝ) * x⌋₊ < N then
    (N : ℝ) ^ 2 / catalan (N - 2) *
      ∑ b ∈ Finset.range ⌊(N : ℝ) * x⌋₊ with 0 < b ∧ N < 2 * ⌊(N : ℝ) * x⌋₊ + b,
        (tripleCount ⌊(N : ℝ) * x⌋₊ b (N - ⌊(N : ℝ) * x⌋₊ - b) : ℝ)
  else 0

end SimplyGeneratedNoncrossingPartitions.BinaryTrees
