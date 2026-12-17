/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem11

/-! # Theorem 11 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 11** (Janson). In the setting of Theorem 10, if `ρ > 0`, then
`(1/n) log ∑_{T ∈ 𝕋_n} Ω^w(T) → log (Φ(ξ) / ξ)`. -/
theorem theorem11 (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (hρ : 0 < radius w)
    (ξ : ℝ≥0) (hξ : IsParameter w ξ) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (treePartitionFunction w n)) (treeAdmissible w)
      (𝓝 (Real.log ((phi w ξ).toReal / ξ))) := by
  exact theorem11_proof w h0 h2 hρ ξ hξ

end SimplyGeneratedNoncrossingPartitions
