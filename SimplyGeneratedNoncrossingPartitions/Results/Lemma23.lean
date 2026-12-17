/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Lemma23

/-! # Lemma 23 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Lemma 23.** Let `1 < α < 2`. Almost surely, `L_∞ ⊆ 𝐋_α` for every subsequential limit `L_∞`
(see `IsSubsequentialLimit`). -/
theorem lemma23 (α : ℝ) (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)),
      ∀ L size P b, IsSubsequentialLimit Z L size P b → (L : Set ℂ) ⊆ codedUnion Z := by
  exact lemma23_proof α hα

end SimplyGeneratedNoncrossingPartitions
