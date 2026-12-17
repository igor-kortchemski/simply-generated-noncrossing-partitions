/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition7

/-! # Proposition 7 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Proposition 7.** Let `n ≥ 1`, `c > 0`, `w^o(i) = w(i + 1)` and `w^e(i) = c^{-(i+1)}`. Then
`ℙ^w_n(P) = ℚ^{(w^e, w^o)}_{n+1}(T°(P))`; both normalizations are defined for the same `n`. -/
theorem proposition7 (w : ℕ → ℝ≥0) (c : ℝ≥0) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    (0 < partitionFunction w n ↔
      0 < twoTypePartitionFunction (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) (n + 1)) ∧
    ∀ P : NonCrossingPartition n, partitionLaw w n P =
      twoTypeLaw (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) (n + 1) (whiteDualTree P) := by
  exact Proposition7.proposition7_proof w c hc hn

end SimplyGeneratedNoncrossingPartitions
