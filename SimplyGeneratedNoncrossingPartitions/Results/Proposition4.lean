/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition4

/-! # Proposition 4 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Proposition 4.** For `n ≥ 1`, `P = P_∘(𝒯°(P)) = P_•(𝒯•(P))`: the trees `𝒯°(P)` and `𝒯•(P)`
have `n + 1` vertices; two labels `i`, `j` of `[n]` are in the same block of `P` if and only if
`u(i)` and `u(j)` have the same parent in `𝒯°(P)`, and if and only if `u(i)` and `u(j)` belong to a
same twig of `𝒯•(P)`. -/
theorem proposition4 {n : ℕ} (hn : 1 ≤ n) (P : NonCrossingPartition n) :
    ((whiteTree P).size = n + 1 ∧ ∀ i j : Fin n, j ∈ P.1.part i ↔
      (vertex (whiteTree P) (i + 1)).dropLast = (vertex (whiteTree P) (j + 1)).dropLast) ∧
    ((blackTree P).size = n + 1 ∧ ∀ i j : Fin n, j ∈ P.1.part i ↔
      InSameTwig (blackTree P) (vertex (blackTree P) (i + 1)) (vertex (blackTree P) (j + 1))) := by
  exact Proposition4.proposition4_proof hn P

end SimplyGeneratedNoncrossingPartitions
