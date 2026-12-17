/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements

import SimplyGeneratedNoncrossingPartitions.Proofs.SubsequentialLimits

/-!
# The coded union lies in every subsequential limit (Lemma 22)

For `1 < α < 2`, almost surely, the union of the chords coded by the limiting excursion is
contained in every subsequential limit of the rescaled partitions.
-/

public section

open Filter MeasureTheory TopologicalSpace BGW

namespace SimplyGeneratedNoncrossingPartitions

/-- The coded union is contained in every subsequential limit almost surely. -/
theorem lemma22_proof (α : ℝ) (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)),
      ∀ L size P b, IsSubsequentialLimit Z L size P b → codedUnion Z ⊆ (L : Set ℂ) := by
  filter_upwards [SubsequentialLimits.ae_subsequentialLimit_eq_codedUnion α hα] with Z hZ
  intro L size P b h
  exact (hZ L size P b h).symm.subset

end SimplyGeneratedNoncrossingPartitions
