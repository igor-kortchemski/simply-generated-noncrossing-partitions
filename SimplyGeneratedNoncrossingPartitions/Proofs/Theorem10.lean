/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.MarkedGrowth
import SimplyGeneratedNoncrossingPartitions.Proofs.RootBias
import SimplyGeneratedNoncrossingPartitions.Proofs.ZeroRadiusReplacement

/-!
# Root degree and degree proportions of a simply generated tree (Theorem 10)

For weights `w` with `w(0) > 0` and `w(j) > 0` for some `j ≥ 2`, in a tree of law `ℚ^w_n` the root
has degree `k` with probability tending to `k π(k)`, and the proportion of vertices of degree `k`
tends to `π(k)` in probability.
-/

public section

open Filter Topology
open scoped NNReal ENNReal

namespace SimplyGeneratedNoncrossingPartitions.Theorem10

/-- Theorem 10: part (ii) according to the radius of convergence, then part (i) from the relation
between the degree of the root and the degree counts. -/
theorem theorem10_proof (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0)
    (hξ : IsParameter w ξ) (k : ℕ) :
    Tendsto (fun n => treeExpectation w n ({t | t.rootDegree = k}.indicator 1)) (treeAdmissible w)
      (𝓝 (k * equivalentLaw w ξ k)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => treeExpectation w n
        ({t | ε < |(t.degrees.count k : ℝ) / n - equivalentLaw w ξ k|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  have hii : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => treeExpectation w n
        ({t | ε < |(t.degrees.count k : ℝ) / n - equivalentLaw w ξ k|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
    intro ε hε
    rcases eq_or_ne (radius w) 0 with hρ | hρ
    · exact ZeroRadiusReplacement.tendsto_treeExpectation_equivalentLaw w hρ h0 ξ hξ k ε hε
    · exact theorem10_ii_posRadius w h0 h2 (pos_iff_ne_zero.2 hρ) ξ hξ k ε hε
  exact ⟨RootBias.tendsto_rootDegree_probability w k _ hii, hii⟩

end SimplyGeneratedNoncrossingPartitions.Theorem10
