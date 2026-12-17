/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Lemma22

/-! # Lemma 22 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Lemma 22.** Let `1 < α < 2`. Almost surely, `𝐋_α ⊆ L_∞` for every subsequential limit `L_∞`
(see `IsSubsequentialLimit`), where `𝐋_α = 𝐋(X^ex_α)`. -/
theorem lemma22 (α : ℝ) (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)),
      ∀ L size P b, IsSubsequentialLimit Z L size P b → codedUnion Z ⊆ (L : Set ℂ) := by
  exact lemma22_proof α hα

end SimplyGeneratedNoncrossingPartitions
