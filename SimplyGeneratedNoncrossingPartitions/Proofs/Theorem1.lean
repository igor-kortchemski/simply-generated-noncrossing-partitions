/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.ConstrainedTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.Example9
import SimplyGeneratedNoncrossingPartitions.Results.Theorem15

/-!
# Statistics of partitions with prescribed block sizes (Theorem 1)

For a nonempty set `A` of block sizes, `A ≠ {1}`, the parameter `ξ_A` exists and is unique, and
the block of `1`, the size of a uniform block and the numbers of blocks with sizes in a set
converge as in Theorem 15, deduced from the latter.
-/

public section

open Filter Topology
open scoped NNReal ENNReal

namespace SimplyGeneratedNoncrossingPartitions.Theorem1

open ConstrainedTransport

private theorem constrainedLaw_zero_lt_one (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A)
    (hA1 : A ≠ {1}) {ξ : ℝ} (hξ : IsConstrainedParameter A ξ) : constrainedLaw A ξ 0 < 1 := by
  obtain ⟨μ, hμ, -, h01, -⟩ := exists_constrainedPMF A hA hA0 hA1 ξ hξ
  rw [← hμ 0, ← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal (μ.apply_ne_top 0) ENNReal.one_ne_top).2
    (lt_of_le_of_lt le_self_add h01)

/-- Theorem 1, from Theorem 15 for the weights attached to `A`. -/
theorem theorem1_proof (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) :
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
  refine ⟨Example9.constrainedParameter_existsUnique A hA hA0 hA1, fun ξ hξ => ?_⟩
  lift ξ to ℝ≥0 using hξ.1.le
  obtain ⟨hiff, hlaw⟩ := Example9.example9_proof A hA hA0 hA1 ξ
  have hlaw' : equivalentLaw (constrainedWeight A) ξ = constrainedLaw A ξ := funext (hlaw hξ)
  obtain ⟨h1, h2, h3⟩ := theorem15 (constrainedWeight A) (constrainedWeight_zero A)
    (constrainedWeight_has_branch A hA hA0 hA1) ξ (hiff.2 hξ)
  simp only [probability, expectation_constrained, admissible_constrained, hlaw'] at h1 h2 h3
  exact ⟨h1, h2 (constrainedLaw_zero_lt_one A hA hA0 hA1 hξ), h3⟩

end SimplyGeneratedNoncrossingPartitions.Theorem1
