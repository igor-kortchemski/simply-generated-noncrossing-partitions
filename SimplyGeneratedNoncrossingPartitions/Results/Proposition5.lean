/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition5

/-! # Proposition 5 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Proposition 5.** For `n ≥ 1`, `𝓑(𝒯°(P)) = 𝒯•(P)`. In print, `𝓑` uses the "youngest" ancestor;
the oldest one is meant. -/
theorem proposition5 {n : ℕ} (hn : 1 ≤ n) (P : NonCrossingPartition n) (τ' : PlaneTree) :
    IsTransform (whiteTree P) τ' ↔ τ' = blackTree P := by
  exact Proposition5.proposition5_proof hn P τ'

end SimplyGeneratedNoncrossingPartitions
