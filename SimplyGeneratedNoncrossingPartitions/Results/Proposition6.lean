/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition6

/-! # Proposition 6 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Proposition 6.** If `w(0) = 1` and `n ≥ 1`, then `ℙ^w_n(P) = ℚ^w_{n+1}(𝒯°(P))`; both
normalizations are defined for the same `n`. -/
theorem proposition6 (w : ℕ → ℝ≥0) (h0 : w 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    (0 < partitionFunction w n ↔ 0 < treePartitionFunction w (n + 1)) ∧
      ∀ P : NonCrossingPartition n, partitionLaw w n P = treeLaw w (n + 1) (whiteTree P) := by
  exact Proposition6.proposition6_proof w h0 hn

end SimplyGeneratedNoncrossingPartitions
