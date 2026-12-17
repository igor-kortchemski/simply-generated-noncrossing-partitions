/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.Proposition6
public import SimplyGeneratedNoncrossingPartitions.Proofs.Corollary8

/-!
# The law of a partition as a two-type tree law (Proposition 7)

For `n ≥ 1` and `c > 0`, `ℙ^w_n(P) = ℚ^{(w^e, w^o)}_{n+1}(T°(P))` for every non-crossing partition
`P` of `[n]`, with the weights `w^o(i) = w(i + 1)` and `w^e(i) = c^{-(i+1)}`.
-/

@[expose] public section

open BGW
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Proposition7

/-- Proposition 7 for the finite normalizers and the laws on individual partitions. -/
public theorem proposition7_proof (w : ℕ → ℝ≥0) (c : ℝ≥0) (hc : 0 < c) {n : ℕ}
    (_hn : 1 ≤ n) :
    (0 < partitionFunction w n ↔
      0 < twoTypePartitionFunction (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) (n + 1)) ∧
    ∀ P : NonCrossingPartition n, partitionLaw w n P =
      twoTypeLaw (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) (n + 1) (whiteDualTree P) := by
  have hZ :
      twoTypePartitionFunction (fun i => (c ^ (i + 1))⁻¹) (fun i => w (i + 1)) (n + 1) =
        (c ^ (n + 1))⁻¹ * partitionFunction w n := by
    rw [Corollary8.twoTypePartitionFunction_jansonStefansson w hc,
      Proposition6.partitionFunction_eq_treePartitionFunction_withUnitLeaf]
  constructor
  · rw [hZ]
    simp [pow_pos hc]
  · intro P
    unfold partitionLaw twoTypeLaw
    rw [hZ, Corollary8.twoTypeWeight_jansonStefansson w hc,
      Proposition4.size_whiteDualTree, Proposition6.blockWeight_eq_treeWeight_whiteTree]
    exact (mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero (n + 1) hc.ne'))).symm

end SimplyGeneratedNoncrossingPartitions.Proposition7
