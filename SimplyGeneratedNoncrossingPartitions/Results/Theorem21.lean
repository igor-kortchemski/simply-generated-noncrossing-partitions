/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.Theorem21

/-! # Theorem 21 -/

public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions

/-- **Theorem 21** (Duquesne). Let `1 < α ≤ 2`, and let `μ` be an offspring distribution of mean `1`
with `μ(0) + μ(1) < 1` in the domain of attraction of a stable law of index `α`. There are positive
`B_n → ∞` such that, for `τ_n` of law `ℚ^μ_{n+1}`, the path `(𝒲_{⌊ns⌋}(τ_n) / B_n)_{0 ≤ s ≤ 1}`
converges in distribution to `X^ex_α`, the normalized excursion of the spectrally positive
`α`-stable Lévy process with Laplace exponent `λ^α`, in the Skorokhod space `𝔻([0, 1], ℝ)`. -/
theorem theorem21 (α : ℝ) (hα : 1 < α ∧ α ≤ 2) (μ : PMF ℕ) (hc : IsCritical μ)
    (hμ : μ 0 + μ 1 < 1) (hdom : InDomainOfAttraction μ α) :
    ∃ B : ℕ → ℝ, (∀ n, 0 < B n) ∧ Tendsto B atTop atTop ∧
      ∀ F : Skorokhod.D 1 ℝ →ᵇ ℝ,
        Tendsto (fun n => treeExpectation (fun k => (μ k).toNNReal) (n + 1)
            fun τ => F (scaledPath n (B n) τ))
          (atTop ⊓ 𝓟 {n | 0 < treePartitionFunction (fun k => (μ k).toNNReal) (n + 1)})
          (𝓝 (∫ Z, F Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)))) := by
  exact Theorem21.theorem21_proof α hα μ hc hμ hdom

end SimplyGeneratedNoncrossingPartitions
