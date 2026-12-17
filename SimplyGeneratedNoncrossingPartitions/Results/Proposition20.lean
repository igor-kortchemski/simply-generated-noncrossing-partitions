/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition20

/-! # Proposition 20 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Proposition 20.** For `n ≥ 1`, `P = 𝐏(𝒲(𝒯°(P)))`, as subsets of the closed unit disk. -/
theorem proposition20 {n : ℕ} (hn : 1 ≤ n) (P : NonCrossingPartition n) :
    chordUnion P = pathChordUnion n (lukasiewicz (whiteTree P)) := by
  exact Proposition20.proposition20_proof hn P

end SimplyGeneratedNoncrossingPartitions
