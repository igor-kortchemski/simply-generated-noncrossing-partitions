/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.BrownianChord
import SimplyGeneratedNoncrossingPartitions.Proofs.ConstrainedChord

/-!
# The longest chord of partitions with prescribed block sizes (Theorem 3)

The length of the longest chord of a uniform partition with block sizes in `A` converges in
distribution to the explicit law of Theorem 3, from the density of the longest chord of the
Brownian triangulation and the convergence for constrained partitions.
-/

public section

open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.Theorem3

/-- Theorem 3, from the convergence to the longest chord of the Brownian triangulation and the
density of its law. -/
theorem theorem3_proof (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1})
    (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => uniformExpectation A n fun P => F (longestChord n P)) (constrainedSizes A)
      (𝓝 (∫ x in Icc (1 / 3 : ℝ) (1 / 2), F x * longestChordDensity x)) := by
  rw [← BrownianChord.integral_longestChordLaw_two F]
  exact ConstrainedChord.tendsto_uniformExpectation_longestChord A hA hA0 hA1 F

end SimplyGeneratedNoncrossingPartitions.Theorem3
