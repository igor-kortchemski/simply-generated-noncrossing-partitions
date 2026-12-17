/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition12

/-! # Proposition 12 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Proposition 12.** With `Φ(z) = 1 + ∑_{k ∈ A} z^k` and `d = gcd(A)`, as `n → ∞` along the
multiples of `d`, the number of non-crossing partitions of `[n]` with block sizes in `A` is
equivalent to `d (Φ(ξ_A) / (2π Φ''(ξ_A)))^{1/2} (Φ(ξ_A) / ξ_A)^{n+1} n^{-3/2}`. -/
theorem proposition12 (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) (d : ℕ)
    (hd : ∀ e : ℕ, e ∣ d ↔ ∀ a ∈ A, e ∣ a) (ξ Φ Φ₂ : ℝ) (hξ : IsConstrainedParameter A ξ)
    (hΦ : Φ = 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k)
    (hΦ₂ : Φ₂ = ∑' k : ℕ, A.indicator (fun k : ℕ => (k : ℝ) * (k - 1) * ξ ^ (k - 2)) k) :
    Asymptotics.IsEquivalent (atTop ⊓ 𝓟 {n : ℕ | d ∣ n})
      (fun n : ℕ => ((constrained A n).card : ℝ))
      (fun n : ℕ => d * √(Φ / (2 * Real.pi * Φ₂)) * (Φ / ξ) ^ (n + 1) *
        (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  exact Proposition12.proposition12_proof A hA hA0 hA1 d hd ξ Φ Φ₂ hξ hΦ hΦ₂

end SimplyGeneratedNoncrossingPartitions
