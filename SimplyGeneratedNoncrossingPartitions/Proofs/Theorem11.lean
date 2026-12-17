/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.Parameter
import SimplyGeneratedNoncrossingPartitions.Proofs.TruncationGrowth

/-!
# Exponential growth of the tree partition function (Theorem 11)

For weights `w` with `w(0) > 0`, `w(k) > 0` for some `k ≥ 2` and a positive radius of convergence,
`(1/n) log` of the total weight of the plane trees with `n` vertices converges to `log (Φ(ξ) / ξ)`
along the admissible sizes.
-/

public section

open Filter Topology
open scoped NNReal ENNReal

namespace SimplyGeneratedNoncrossingPartitions

/-- Critical finite truncations determine the exponential growth along admissible sizes. -/
theorem theorem11_proof (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    (hρ : 0 < radius w) (ξ : ℝ≥0) (hξ : IsParameter w ξ) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (treePartitionFunction w n)) (treeAdmissible w)
      (𝓝 (Real.log ((phi w ξ).toReal / ξ))) := by
  have hξ0 := Parameter.isParameter_pos_of_radius_pos w hξ hρ
  have hφ := (Parameter.phi_firstMoment_isParameter w h0 hξ).2.1.ne
  exact tendsto_order.2
    ⟨fun _ ha => TruncationGrowth.logarithmic_lower w h0 h2 hξ hξ0 ha,
      fun _ hb => TruncationGrowth.logarithmic_upper w h0 hξ0 hφ hb⟩

end SimplyGeneratedNoncrossingPartitions
