/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.DissectionChordGeometry
public import SimplyGeneratedNoncrossingPartitions.Proofs.DissectionChordLaw
public import SimplyGeneratedNoncrossingPartitions.Proofs.LongestChordLaw

/-! # The Brownian limit of the longest chord in uniform binary dissections -/

@[expose] public section

open BGW BGW.Laminations BGW.StableTrees.LeafConditioning
open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal BoundedContinuousFunction BGW.Laminations Topology

namespace SimplyGeneratedNoncrossingPartitions.DissectionChord

open BinaryTrees CompactTransport LongestChordLaw LaminationLawTransport

local instance : BorelSpace (NonemptyCompacts ℂ) := ⟨rfl⟩

private theorem integral_binaryDissection (F : NonemptyCompacts ClosedDisk →ᵇ ℝ)
    {r : ℕ} (hr : 1 ≤ r) :
    ∫ K, F K ∂(leafConditionedDissectionLaw binaryLaw r :
        Measure (NonemptyCompacts ClosedDisk)) =
      (∑ t ∈ BinaryTree.treesOfNumNodesEq (r - 1), F (treeDissection (toPlane t))) /
        (catalan (r - 1) : ℝ) := by
  rw [leafConditionedDissectionLaw, ProbabilityMeasure.toMeasure_map]
  change (∫ K, F K ∂Measure.map (fun τ : LocallyFinite.Tree =>
    treeDissection (toPlaneTree τ)) (leafTreeLaw binaryLaw r)) = _
  rw [integral_map measurable_treeDissection_comp_toPlaneTree.aemeasurable
      F.continuous.aestronglyMeasurable, binaryLaw_leafTreeLaw_eq_sum hr,
    integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      toPlaneTree_toLocallyFinite, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      ← Finset.mul_sum, div_eq_inv_mul]
  · intro t ht
    have hc : 0 < catalan (r - 1) := by
      rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
      exact Finset.card_pos.mpr ⟨t, ht⟩
    exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast hc.ne'))

/-- The average longest-chord test over binary trees tends to the Brownian chord-law integral. -/
theorem tendsto_binaryDissection_longestChord (F : ℝ →ᵇ ℝ) :
    Tendsto (fun N =>
      (∑ t ∈ BinaryTree.treesOfNumNodesEq (N - 2), F ((maxSide N t : ℝ) / N)) /
        (catalan (N - 2) : ℝ))
      atTop (𝓝 (∫ x, F x ∂(longestChordLaw 2 : Measure ℝ))) := by
  let q (N : ℕ) := max 1 (N - 1)
  have hq : Tendsto q atTop atTop := by
    refine tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b + 1, fun N hN => ?_⟩
    exact (show b ≤ N - 1 by omega).trans (le_max_right _ _)
  let G := F.compContinuous
    ⟨chordFunctional ∘ diskToComplex, continuous_chordFunctional.comp continuous_diskToComplex⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_leafConditionedDissectionLaw_brownian
      (StableDomainBridge.critical_bgw binaryLaw_critical) binaryLaw_one
      binaryLaw_isRealStableAttracted hq (fun N => binaryLaw_leafAdmissible (le_max_left _ _))) G
  have htarget : ∫ x, F x ∂(longestChordLaw 2 : Measure ℝ) =
      ∫ K, G K ∂(brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)) := by
    rw [longestChordLaw, ProbabilityMeasure.toMeasure_map,
      integral_map continuous_chordFunctional.measurable.aemeasurable
        F.continuous.aestronglyMeasurable, complexLaminationLaw_two,
      ProbabilityMeasure.toMeasure_map]
    exact integral_map continuous_diskToComplex.measurable.aemeasurable
      (F.continuous.comp continuous_chordFunctional).aestronglyMeasurable
  rw [htarget]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hqN : q N = N - 1 := max_eq_right (by omega)
  have hsub : q N - 1 = N - 2 := by omega
  rw [integral_binaryDissection G (le_max_left _ _), hsub]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hleaves : t.numLeaves = N - 1 := by
    rw [BinaryTree.numLeaves_eq_numNodes_succ, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    omega
  exact congrArg F (chordFunctional_treeDissection_toPlane N hN t hleaves)

end SimplyGeneratedNoncrossingPartitions.DissectionChord
