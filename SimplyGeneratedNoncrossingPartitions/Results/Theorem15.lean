/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem15

/-! # Theorem 15 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 15.** Let `w(0) = 1` and `w(k) > 0` for some `k ≥ 2`, let `P_n` have law `ℙ^w_n`, and
let `π` be the probability distribution attached to `w` (see `equivalentLaw`).
(i) `P(S_1(P_n) = k) → k π(k)` for `k ≥ 1`.
(ii) If `π(0) < 1`, a uniform block of `P_n` has size `k` with probability tending to
`π(k) / (1 - π(0))`, for `k ≥ 1`.
(iii) For every set `A` of positive integers, `ζ_A(P_n) / n → π(A)` in probability and in mean. -/
theorem theorem15 (w : ℕ → ℝ≥0) (h0 : w 0 = 1) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0)
    (hξ : IsParameter w ξ) :
    (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => probability w n {P | firstBlockSize P = k})
      (admissible w) (𝓝 (k * equivalentLaw w ξ k))) ∧
    (equivalentLaw w ξ 0 < 1 → ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n => expectation w n (uniformBlockSize k))
        (admissible w) (𝓝 (equivalentLaw w ξ k / (1 - equivalentLaw w ξ 0)))) ∧
    (∀ A : Set ℕ, 0 ∉ A →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability w n
          {P | ε < |(blockCount A P : ℝ) / n - ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k|})
        (admissible w) (𝓝 0)) ∧
      Tendsto (fun n => expectation w n (fun P => (blockCount A P : ℝ)) / n)
        (admissible w) (𝓝 (∑' k : ℕ, A.indicator (equivalentLaw w ξ) k))) := by
  exact Theorem15.theorem15_proof w h0 h2 ξ hξ

end SimplyGeneratedNoncrossingPartitions
