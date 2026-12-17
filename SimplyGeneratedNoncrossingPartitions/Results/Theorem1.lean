/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem1

/-! # Theorem 1 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 1.** Let `A` be a non-empty set of positive integers, `A ≠ {1}`, and let `P^A_n` be
uniform among the non-crossing partitions of `[n]` with block sizes in `A`. The number `ξ_A` exists
and is unique, and, as `n → ∞` along the sizes for which `P^A_n` is defined:
(i) `P(S_1(P^A_n) = k) → k π_A(k)` for `k ≥ 1`;
(ii) a uniform block of `P^A_n` has size `k` with probability tending to `π_A(k) / (1 - π_A(0))`,
for `k ≥ 1`;
(iii) for every set `C` of positive integers, `ζ_C(P^A_n) / n → π_A(C)` in probability and in
mean. -/
theorem theorem1 (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) :
    (∃! ξ : ℝ, IsConstrainedParameter A ξ) ∧
    ∀ ξ : ℝ, IsConstrainedParameter A ξ →
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => uniformProbability A n {P | firstBlockSize P = k})
        (constrainedSizes A) (𝓝 (k * constrainedLaw A ξ k))) ∧
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => uniformExpectation A n (uniformBlockSize k))
        (constrainedSizes A) (𝓝 (constrainedLaw A ξ k / (1 - constrainedLaw A ξ 0)))) ∧
      (∀ C : Set ℕ, 0 ∉ C →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n => uniformProbability A n
            {P | ε < |(blockCount C P : ℝ) / n - ∑' k : ℕ, C.indicator (constrainedLaw A ξ) k|})
          (constrainedSizes A) (𝓝 0)) ∧
        Tendsto (fun n => uniformExpectation A n (fun P => (blockCount C P : ℝ)) / n)
          (constrainedSizes A) (𝓝 (∑' k : ℕ, C.indicator (constrainedLaw A ξ) k))) := by
  exact Theorem1.theorem1_proof A hA hA0 hA1

end SimplyGeneratedNoncrossingPartitions
