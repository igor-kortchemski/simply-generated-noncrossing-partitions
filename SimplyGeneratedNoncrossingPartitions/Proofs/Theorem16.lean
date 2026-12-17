/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedGaussian
import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport

/-!
# The block counts of a partition (Theorem 16)

The central limit theorem for the degree counts of a conditioned tree is transferred to the block
counts of a non-crossing partition.
-/

public section

open Filter Topology MeasureTheory Set BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.Theorem16

open ConditionedGaussian PartitionTransport ConditionedTreeTransport

/-- The expectation over the plane trees with `n + 1` vertices is the integral for the Bienaymé
tree conditioned to have `n + 1` vertices. -/
private theorem treeExpectation_eq_integral_treeLaw (π : PMF ℕ) (n : ℕ)
    (hm : 0 < treePartitionFunction (pmfWeight π) (n + 1)) (F : LocallyFinite.Tree → ℝ)
    (hF : Measurable F) :
    treeExpectation (pmfWeight π) (n + 1) (fun t => F t.toLocallyFinite) =
      ∫ T, F T ∂ConditionedGaussian.treeLaw π n := by
  let _ : MeasurableSpace (SizedTree (n + 1)) := ⊤
  let p := PlaneTree.simplyGeneratedPMF (pmfWeight π) (n + 1)
    (treeNormalizer_ne_zero (pmfWeight π) (n + 1) hm)
  have hlocal : ((p.map fun t : SizedTree (n + 1) => t.1.toLocallyFinite).toMeasure) =
      ConditionedGaussian.treeLaw π n := by
    apply LocallyFinite.map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent
      π.toMeasure (pmfWeight π) _ (n + 1)
    intro k
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact (ENNReal.coe_toNNReal (PMF.apply_ne_top π k)).symm
  rw [← hlocal, ← PMF.toMeasure_map _ _ measurable_from_top,
    integral_map measurable_from_top.aemeasurable hF.aestronglyMeasurable, PMF.integral_eq_sum,
    treeExpectation_eq_pmf_sum (pmfWeight π) (n + 1) hm]
  rfl

/-- Theorem 16, from the central limit theorem for conditioned trees. -/
theorem theorem16_proof (w : ℕ → ℝ≥0) (h0 : w 0 = 1) (π : PMF ℕ) (hπ : IsCritical π)
    (hvar : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * π k < ∞)
    (hw : ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ ∀ k : ℕ, π k = (a * b ^ k * w k : ℝ≥0)) (k : ℕ)
    (A : Fin k → Set ℕ) (hA : ∀ i, 0 ∉ A i) :
    ∃ G : Measure (Fin k → ℝ), ProbabilityTheory.IsGaussian G ∧ (∀ i, ∫ x, x i ∂G = 0) ∧
      (∀ i j, ∫ x, x i * x j ∂G = mass π (A i ∩ A j) - mass π (A i) * mass π (A j) -
        centredMoment π (A i) * centredMoment π (A j) / criticalVariance π) ∧
      ConvergesInLaw w
        (fun n P i => ((blockCount (A i) P : ℝ) - mass π (A i) * n) / √(n : ℝ)) G := by
  obtain ⟨a, b, ha, hb, hab⟩ := hw
  have hpmf : pmfWeight π = fun k => a * b ^ k * w k := by
    funext k
    rw [pmfWeight, hab k, ENNReal.toNNReal_coe]
  have hπ0 : π 0 ≠ 0 := by
    rw [hab 0, h0]
    simpa using ha.ne'
  have hne : π 1 ≠ 1 := by
    intro h
    have hs := (PMF.apply_eq_one_iff π 1).mp h
    have h0s : (0 : ℕ) ∈ π.support := (PMF.mem_support_iff π 0).mpr hπ0
    rw [hs] at h0s
    simp at h0s
  have hwith := withUnitLeaf_eq_self w h0
  have hmass (n : ℕ) : LocallyFinite.bienaymeLaw π.toMeasure (LocallyFinite.sizeEvent (n + 1)) ≠ 0 ↔
      0 < treePartitionFunction (pmfWeight π) (n + 1) := by
    rw [sizeMass_eq_treePartitionFunction, ENNReal.coe_ne_zero, pos_iff_ne_zero]
  have hfilter : admissible w = atTop ⊓ 𝓟 {n | LocallyFinite.bienaymeLaw π.toMeasure
      (LocallyFinite.sizeEvent (n + 1)) ≠ 0} := by
    unfold admissible
    congr 2
    ext n
    simp only [mem_ofPred_eq]
    rw [hmass, hpmf, treePartitionFunction_tilt, partitionFunction_eq_treePartitionFunction, hwith]
    simp [pos_iff_ne_zero, ha.ne', hb.ne']
  refine ⟨gaussianPi π A, inferInstance, integral_gaussianPi_eval A,
    fun i j => integral_gaussianPi_eval_mul hπ hne hvar A i j, fun f => ?_⟩
  rw [hfilter]
  refine (tendsto_treeCounts_integral_pi hπ hne hvar A f).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with n hn
  have hmeas : Measurable fun T => f ((normalizedTreeCounts π A n T).ofLp) := by
    apply f.continuous.measurable.comp
    exact measurable_pi_iff.mpr fun j =>
      ((measurable_of_countable (fun m : ℕ => (√(n : ℝ))⁻¹ * ((m : ℝ) - n * mass π (A j)))).comp
        ((measurable_pi_apply j).comp (measurable_treeCounts A)))
  have hpart := expectation_equivPlaneTree w n
    (fun t => f ((normalizedTreeCounts π A n t.toLocallyFinite).ofLp))
  rw [hwith, ← treeExpectation_tilt w a b ha hb, ← hpmf,
    treeExpectation_eq_integral_treeLaw π n ((hmass n).mp hn) _ hmeas] at hpart
  rw [← hpart]
  congr 1
  funext P
  congr 1
  funext i
  change (√(n : ℝ))⁻¹ * ((treeCounts A _ i : ℝ) - n * mass π (A i)) = _
  rw [treeCounts_toLocallyFinite, blockCount_eq_treeACount P (A i) (hA i)]
  ring

end SimplyGeneratedNoncrossingPartitions.Theorem16
