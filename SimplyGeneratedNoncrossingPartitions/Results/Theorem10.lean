/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem10

/-! # Theorem 10 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 10** (Janson). Let `w(0) > 0` and `w(k) > 0` for some `k ≥ 2`, let `T_n` have law
`ℚ^w_n`, let `π` be the probability distribution attached to `w` (see `equivalentLaw`), and fix
`k ≥ 0`.
(i) The outdegree of the root of `T_n` is `k` with probability tending to `k π(k)`.
(ii) The proportion of vertices of `T_n` with outdegree `k` tends to `π(k)` in probability. -/
theorem theorem10 (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0)
    (hξ : IsParameter w ξ) (k : ℕ) :
    Tendsto (fun n => treeExpectation w n ({t | t.rootDegree = k}.indicator 1)) (treeAdmissible w)
      (𝓝 (k * equivalentLaw w ξ k)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => treeExpectation w n
        ({t | ε < |(t.degrees.count k : ℝ) / n - equivalentLaw w ξ k|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  exact Theorem10.theorem10_proof w h0 h2 ξ hξ k

end SimplyGeneratedNoncrossingPartitions
