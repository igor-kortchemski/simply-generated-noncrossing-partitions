/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements

import SimplyGeneratedNoncrossingPartitions.Proofs.SubsequentialLimits

/-!
# Subsequential limits lie in the coded union (Lemma 23)

For `1 < α < 2`, almost surely, every subsequential limit of the rescaled partitions is contained in
the union of the chords coded by the limiting excursion.
-/

public section

open Filter MeasureTheory TopologicalSpace BGW

namespace SimplyGeneratedNoncrossingPartitions

/-- Every subsequential limit is contained in the coded union almost surely. -/
theorem lemma23_proof (α : ℝ) (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)),
      ∀ L size P b, IsSubsequentialLimit Z L size P b → (L : Set ℂ) ⊆ codedUnion Z := by
  filter_upwards [SubsequentialLimits.ae_subsequentialLimit_eq_codedUnion α hα] with Z hZ
  intro L size P b h
  exact (hZ L size P b h).subset

end SimplyGeneratedNoncrossingPartitions
