/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.PartitionTransport
public import BGW.Laminations.SimplyGeneratedNoncrossingPartition
public import BGW.LocallyFinite.SimplyGenerated
public import BGW.StableTrees.ExactPlaneTreeLaw
public import BGW.Tree.Tilting
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Conditioned tree laws, exponential tilts and admissible-size filters -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace ProbabilityTheory BGW
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.ConditionedTreeTransport

open PartitionTransport BGW.Combinatorics.NonCrossingPartition

/-- The finite nonnegative weight corresponding to an atom of an offspring law. -/
def pmfWeight (μ : PMF ℕ) (k : ℕ) : ℝ≥0 := (μ k).toNNReal

/-- The Bienaymé size-event mass is the tree partition function of the offspring weights. -/
theorem sizeMass_eq_treePartitionFunction
    (μ : PMF ℕ) (m : ℕ) :
    BGW.LocallyFinite.bienaymeLaw μ.toMeasure
        (BGW.LocallyFinite.sizeEvent m) =
      (treePartitionFunction (pmfWeight μ) m : ℝ≥0∞) := by
  rw [treePartitionFunction_coe]
  apply BGW.LocallyFinite.bienaymeLaw_sizeEvent_eq_sum_weight_coe
    μ.toMeasure (pmfWeight μ) _ m
  intro k
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (ENNReal.coe_toNNReal (PMF.apply_ne_top μ k)).symm

/-- Exact Bienaymé admissibility is positivity of the finite tree normalizer. -/
theorem treeAdmissible_iff (μ : PMF ℕ) (m : ℕ) :
    0 < treePartitionFunction (pmfWeight μ) m ↔
      BGW.StableTrees.Admissible μ m := by
  rw [BGW.StableTrees.Admissible, sizeMass_eq_treePartitionFunction]
  exact_mod_cast pos_iff_ne_zero

/-- Exponential tilting multiplies a finite tree weight by the displayed size factor. -/
theorem treeWeight_tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0) (t : PlaneTree) :
    treeWeight (fun k => a * b ^ k * w k) t =
      a ^ t.size * b ^ (t.size - 1) * treeWeight w t := by
  apply ENNReal.coe_inj.mp
  simp only [treeWeight_coe, ENNReal.coe_mul, ENNReal.coe_pow]
  exact BGW.PlaneTree.weight_tilt (fun k => (w k : ℝ≥0∞)) a b t

/-- Exponential tilting multiplies a finite tree partition function by its common size factor. -/
theorem treePartitionFunction_tilt
    (w : ℕ → ℝ≥0) (a b : ℝ≥0) (m : ℕ) :
    treePartitionFunction (fun k => a * b ^ k * w k) m =
      a ^ m * b ^ (m - 1) * treePartitionFunction w m := by
  unfold treePartitionFunction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [treeWeight_tilt, t.2]

/-- Nonzero exponential tilt factors do not change a normalized finite tree law. -/
theorem treeLaw_tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0)
    (ha : 0 < a) (hb : 0 < b) (m : ℕ) (t : PlaneTree) (ht : t.size = m) :
    treeLaw (fun k => a * b ^ k * w k) m t = treeLaw w m t := by
  unfold treeLaw
  rw [treeWeight_tilt, ht, treePartitionFunction_tilt]
  apply mul_div_mul_left
  exact mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne')

/-- Nonzero exponential tilt factors do not change finite tree expectations. -/
theorem treeExpectation_tilt
    (w : ℕ → ℝ≥0) (a b : ℝ≥0)
    (ha : 0 < a) (hb : 0 < b) (m : ℕ) (F : PlaneTree → ℝ) :
    treeExpectation (fun k => a * b ^ k * w k) m F =
      treeExpectation w m F := by
  unfold treeExpectation
  apply Finset.sum_congr rfl
  intro t _
  rw [treeLaw_tilt w a b ha hb m t.1 t.2]

local instance : MeasurableSpace PlaneTree := ⊤

/-- At an admissible size, tree expectation is integration against the exact conditioned law. -/
theorem treeExpectation_eq_exactPlaneTreeLaw
    (μ : PMF ℕ) (m : ℕ)
    (hm : BGW.StableTrees.Admissible μ m) (F : PlaneTree → ℝ) :
    treeExpectation (pmfWeight μ) m F =
      ∫ t, F t ∂(BGW.Looptrees.exactPlaneTreeLaw μ m :
        Measure PlaneTree) := by
  let _ : MeasurableSpace (SizedTree m) := ⊤
  have hpos : 0 < treePartitionFunction (pmfWeight μ) m := (treeAdmissible_iff μ m).2 hm
  let p := PlaneTree.simplyGeneratedPMF (pmfWeight μ) m
    (treeNormalizer_ne_zero (pmfWeight μ) m hpos)
  have hlocal : ((p.map fun t : SizedTree m => t.1.toLocallyFinite).toMeasure) =
      (BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|BGW.LocallyFinite.sizeEvent m] := by
    apply BGW.LocallyFinite.map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent
      μ.toMeasure (pmfWeight μ) _ m
    intro k
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact (ENNReal.coe_toNNReal (PMF.apply_ne_top μ k)).symm
  have hmap : ((p.map fun t : SizedTree m => t.1).toMeasure) =
      (BGW.Looptrees.exactPlaneTreeLaw μ m : Measure PlaneTree) := by
    rw [← PMF.toMeasure_map _ _ (measurable_from_top)]
    change _ = Measure.map BGW.Looptrees.finiteTreeOrLeaf
      (BGW.StableTrees.DiscreteForest.exactTreeLaw μ m : Measure LocallyFinite.Tree)
    rw [BGW.StableTrees.DiscreteForest.exactTreeLaw_toMeasure μ m hm, ← hlocal,
      PMF.toMeasure_map _ _ BGW.Looptrees.measurable_finiteTreeOrLeaf, PMF.map_comp,
      ← PMF.toMeasure_map _ _ (measurable_from_top)]
    congr 1
    funext t
    exact (BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite t.1).symm
  rw [← hmap, ← PMF.toMeasure_map _ _ (measurable_from_top),
    MeasureTheory.integral_map (measurable_from_top).aemeasurable
      (measurable_from_top).aestronglyMeasurable, PMF.integral_eq_sum,
    treeExpectation_eq_pmf_sum (pmfWeight μ) m hpos]
  apply Finset.sum_congr rfl
  intro t _
  rfl

/-- The weights `offspringWeight μ` are the block weights of random-trees-lean. -/
theorem offspringWeight_eq_bgw (μ : PMF ℕ) :
    offspringWeight μ = BGW.Laminations.offspringBlockWeights μ := rfl

/-- With unit leaf weight, the successor map sends partition-admissible sizes to tree sizes. -/
theorem tendsto_succ_admissible (w : ℕ → ℝ≥0)
    (h0 : w 0 = 1) :
    Tendsto (fun n : ℕ => n + 1)
      (admissible w) (treeAdmissible w) := by
  unfold admissible treeAdmissible
  rw [tendsto_inf]
  constructor
  · exact (tendsto_add_atTop_nat 1).mono_left inf_le_left
  · rw [tendsto_principal]
    apply mem_of_superset (mem_inf_of_right (mem_principal_self _ :
      {n | 0 < partitionFunction w n} ∈ 𝓟 {n | 0 < partitionFunction w n}))
    intro n hn
    change 0 < treePartitionFunction w (n + 1)
    rw [← withUnitLeaf_eq_self w h0, ← partitionFunction_eq_treePartitionFunction]
    exact hn

private theorem blockWeight_blockTilt (w : ℕ → ℝ≥0) (b : ℝ≥0) {n : ℕ}
    (P : NonCrossingPartition n) :
    blockWeight (fun k => b ^ k * w k) P = b ^ n * blockWeight w P := by
  unfold blockWeight
  rw [Finset.prod_mul_distrib]
  have hp : (∏ B ∈ P.1.parts, b ^ B.card) = b ^ n := by
    rw [Finset.prod_pow_eq_pow_sum, P.1.sum_card_parts]
    simp
  rw [hp]

private theorem partitionFunction_blockTilt (w : ℕ → ℝ≥0) (b : ℝ≥0) (n : ℕ) :
    partitionFunction (fun k => b ^ k * w k) n = b ^ n * partitionFunction w n := by
  unfold partitionFunction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  exact blockWeight_blockTilt w b P

/-- A nonzero block-size tilt does not change simply generated partition expectations. -/
theorem expectation_blockTilt (w : ℕ → ℝ≥0)
    (b : ℝ≥0) (hb : 0 < b) (n : ℕ)
    (F : NonCrossingPartition n → ℝ) :
    expectation (fun k => b ^ k * w k) n F = expectation w n F := by
  unfold expectation
  simp_rw [blockWeight_blockTilt]
  simp_rw [NNReal.coe_mul, NNReal.coe_pow, mul_assoc]
  rw [← Finset.mul_sum, partitionFunction_blockTilt]
  push_cast
  rw [mul_div_mul_left _ _]
  exact pow_ne_zero n (by exact_mod_cast hb.ne')

/-- A nonzero block-size tilt preserves the partition-admissible-size filter. -/
theorem admissible_blockTilt (w : ℕ → ℝ≥0)
    (b : ℝ≥0) (hb : 0 < b) :
    admissible (fun k => b ^ k * w k) = admissible w := by
  unfold admissible
  apply congrArg (fun s : Set ℕ => atTop ⊓ 𝓟 s)
  ext n
  change 0 < partitionFunction (fun k => b ^ k * w k) n ↔ 0 < partitionFunction w n
  rw [partitionFunction_blockTilt]
  exact mul_pos_iff_of_pos_left (pow_pos hb n)

end SimplyGeneratedNoncrossingPartitions.ConditionedTreeTransport
