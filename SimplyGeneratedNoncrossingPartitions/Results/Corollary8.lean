/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Corollary8

/-! # Corollary 8 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Corollary 8.** With `w(0) = 1` and the weights of Proposition 7,
`ℚ^{(w^e, w^o)}_n(T) = ℚ^w_n(𝒢(T))` for every plane tree `T` with `n` vertices; both normalizations
are defined for the same `n`. -/
theorem corollary8 (w : ℕ → ℝ≥0) (h0 : w 0 = 1) (c : ℝ≥0) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    (0 < twoTypePartitionFunction (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) n ↔
      0 < treePartitionFunction w n) ∧
    ∀ T : PlaneTree, T.size = n →
      twoTypeLaw (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) n T =
        treeLaw w n (jansonStefansson T) := by
  exact Corollary8.corollary8_proof w h0 c hc hn

end SimplyGeneratedNoncrossingPartitions
