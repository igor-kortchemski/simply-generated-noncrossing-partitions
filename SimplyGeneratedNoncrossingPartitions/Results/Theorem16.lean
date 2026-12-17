/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem16

/-! # Theorem 16 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 16**, with corrected covariances. Let `w(0) = 1`, and let `w` be equivalent to a
probability distribution `π` of mean `1` and finite variance `σ²` (positive, since `π(0) > 0`). For
sets `A_1, …, A_k` of positive integers, the vector `((ζ_{A_i}(P_n) - π(A_i) n) / √n)_i` converges
in distribution to a centred Gaussian vector `X` with
`Cov(X_i, X_j) = π(A_i ∩ A_j) - π(A_i) π(A_j) - m(A_i) m(A_j) / σ²`,
`m(A) = ∑_{r ∈ A} (r - 1) π(r)`.
For `i = j` this is `π(A_i) (1 - π(A_i)) - m(A_i)² / σ²`, and for disjoint `A_i`, `A_j` it is
`- π(A_i) π(A_j) - m(A_i) m(A_j) / σ²`; in print, both formulas have
`∑_{r ∈ A} (r - 1)² π(r)` in place of `m(A)`, and the variance has it without the square. -/
theorem theorem16 (w : ℕ → ℝ≥0) (h0 : w 0 = 1) (π : PMF ℕ) (hπ : IsCritical π)
    (hvar : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * π k < ∞)
    (hw : ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ ∀ k : ℕ, π k = (a * b ^ k * w k : ℝ≥0)) (k : ℕ)
    (A : Fin k → Set ℕ) (hA : ∀ i, 0 ∉ A i) :
    ∃ G : Measure (Fin k → ℝ), ProbabilityTheory.IsGaussian G ∧ (∀ i, ∫ x, x i ∂G = 0) ∧
      (∀ i j, ∫ x, x i * x j ∂G = mass π (A i ∩ A j) - mass π (A i) * mass π (A j) -
        centredMoment π (A i) * centredMoment π (A j) / criticalVariance π) ∧
      ConvergesInLaw w
        (fun n P i => ((blockCount (A i) P : ℝ) - mass π (A i) * n) / √(n : ℝ)) G := by
  exact Theorem16.theorem16_proof w h0 π hπ hvar hw k A hA

end SimplyGeneratedNoncrossingPartitions
