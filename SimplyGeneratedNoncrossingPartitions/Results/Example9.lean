/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Example9

/-! # Example 9 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Example 9**, general part: the parameter attached to `w_A` in Section 3.1 is `ξ_A`, and the
equivalent probability distribution is `π_A`. -/
theorem example9 (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) (ξ : ℝ≥0) :
    (IsParameter (constrainedWeight A) ξ ↔ IsConstrainedParameter A ξ) ∧
      (IsConstrainedParameter A ξ →
        ∀ k, equivalentLaw (constrainedWeight A) ξ k = constrainedLaw A ξ k) := by
  exact Example9.example9_proof A hA hA0 hA1 ξ

/-- **Example 9**, multiples of `m ≥ 1`: `π(k) = m / (1 + m)^{1 + k/m}` if `m ∣ k`, and `0`
otherwise. For `m = 1` this is `1 / 2^{k+1}`. -/
theorem example9_multiples (m : ℕ) (hm : 1 ≤ m) (ξ : ℝ)
    (hξ : IsConstrainedParameter {k | 1 ≤ k ∧ m ∣ k} ξ) (k : ℕ) :
    constrainedLaw {k | 1 ≤ k ∧ m ∣ k} ξ k =
      if m ∣ k then (m : ℝ) / (1 + m : ℝ) ^ (1 + (k : ℝ) / m) else 0 := by
  exact Example9.example9_multiples_proof m hm ξ hξ k

/-- **Example 9**, odd integers: `1 - 2z² - 2z³ + z⁴` has a unique root `z` in `[0, 1]`, and
`π(k) = (1 - z²) / (1 + z - z²) · z^k` if `k` is `0` or odd, and `0` otherwise. -/
theorem example9_odd :
    ∃ z : ℝ, (z ∈ Icc (0 : ℝ) 1 ∧ 1 - 2 * z ^ 2 - 2 * z ^ 3 + z ^ 4 = 0) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, 1 - 2 * y ^ 2 - 2 * y ^ 3 + y ^ 4 = 0 → y = z) ∧
      ∀ ξ : ℝ, IsConstrainedParameter {k | Odd k} ξ → ∀ k : ℕ,
        constrainedLaw {k | Odd k} ξ k =
          ({k | k = 0 ∨ Odd k} : Set ℕ).indicator
            (fun k => (1 - z ^ 2) / (1 + z - z ^ 2) * z ^ k) k := by
  exact Example9.example9_odd_proof

end SimplyGeneratedNoncrossingPartitions
