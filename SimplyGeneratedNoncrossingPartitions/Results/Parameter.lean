/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Parameter

/-! # The equivalent probability distribution (Section 3.1) -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- Well-posedness of Section 3.1, for `w(0) > 0` and `w(k) > 0` for some `k ≥ 2`: the parameter `ξ`
exists and is unique, `0 < Φ(ξ) < ∞`, and `π` is a probability law with mean `min(ν, 1)`. -/
theorem existsUnique_isParameter (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) :
    (∃! ξ : ℝ≥0, IsParameter w ξ) ∧
      ∀ ξ : ℝ≥0, IsParameter w ξ → 0 < phi w ξ ∧ phi w ξ < ∞ ∧ HasSum (equivalentLaw w ξ) 1 ∧
        HasSum (fun k : ℕ => (k : ℝ) * equivalentLaw w ξ k) (min (nu w) 1).toReal := by
  exact Parameter.existsUnique_isParameter_proof w h0 h2

end SimplyGeneratedNoncrossingPartitions
