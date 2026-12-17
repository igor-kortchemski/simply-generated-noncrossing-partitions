/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition19

/-! # Proposition 19 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Proposition 19.** Let `τ` have `n + 1` vertices, let `j ≤ n - 1` be such that `u(j)` has
`k ≥ 1` children, and let `1 ≤ l ≤ k`. Then
`s_l = inf{m ≥ j + 1 : 𝒲_m = 𝒲_{j+1} - (l - 1)}` exists, is at most `n`, and `u(s_l)` is the `l`-th
child of `u(j)`. -/
theorem proposition19 {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n + 1) (j : ℕ) (hj : j + 1 ≤ n)
    (l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ τ.degrees.getD j 0) :
    ∃ s : ℕ, IsLeast {m | j + 1 ≤ m ∧ lukasiewicz τ m = lukasiewicz τ (j + 1) - (l - 1 : ℕ)} s ∧
      s ≤ n ∧ vertex τ s = vertex τ j ++ [l - 1] := by
  exact proposition19_proof τ hτ j hj l hl hlk

end SimplyGeneratedNoncrossingPartitions
