/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem3

/-! # Theorem 3 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 3.** Let `A` be a non-empty set of positive integers, `A ≠ {1}`. The length of the
longest chord of a uniform non-crossing partition of `[n]` with block sizes in `A` converges in
distribution to the law with density `(1/π) (3x - 1) / (x² (1 - x)² √(1 - 2x))` on `[1/3, 1/2]`. -/
theorem theorem3 (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => uniformExpectation A n fun P => F (longestChord n P)) (constrainedSizes A)
      (𝓝 (∫ x in Icc (1 / 3 : ℝ) (1 / 2), F x * longestChordDensity x)) := by
  exact Theorem3.theorem3_proof A hA hA0 hA1 F

end SimplyGeneratedNoncrossingPartitions
