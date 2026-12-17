/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.PathClock
import SimplyGeneratedNoncrossingPartitions.Proofs.StableDomainBridge
import SimplyGeneratedNoncrossingPartitions.Proofs.RestrictedFilters
import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Convergence of the Łukasiewicz path (Theorem 21)

For an offspring law in the domain of attraction of a stable law of index `α ∈ (1, 2]`, the
rescaled Łukasiewicz path of a conditioned tree converges to the normalized stable excursion.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Theorem21

open ConditionedTreeTransport RestrictedFilters StableDomainBridge

local instance : MeasurableSpace PlaneTree := ⊤

local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

private lemma ae_exactPlaneTreeLaw_size {μ : PMF ℕ} {n : ℕ}
    (hn : BGW.StableTrees.Admissible μ n) :
    ∀ᵐ τ ∂(BGW.Looptrees.exactPlaneTreeLaw μ n : Measure PlaneTree), τ.size = n := by
  change ∀ᵐ τ ∂Measure.map BGW.Looptrees.finiteTreeOrLeaf
    (BGW.StableTrees.DiscreteForest.exactTreeLaw μ n : Measure LocallyFinite.Tree), τ.size = n
  apply (ae_map_iff BGW.Looptrees.measurable_finiteTreeOrLeaf.aemeasurable
    (MeasurableSet.of_discrete : MeasurableSet {τ : PlaneTree | τ.size = n})).2
  filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size hn] with τ hτ using hτ.2

private lemma tendsto_clock_error {size : ℕ → ℕ} {b : ℕ → ℝ}
    (hs : Tendsto size atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => max (1 / (size k : ℝ)) (1 / b k)) atTop (𝓝 0) := by
  have hsR : Tendsto (fun k => (size k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hinvN : Tendsto (fun k => 1 / (size k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsR
  have hinvb : Tendsto (fun k => 1 / b k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hb
  simpa using hinvN.max hinvb

private lemma dist_integral_comp_le {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure Ω) (X Y : Ω → E) (hX : Measurable X) (hY : Measurable Y)
    (f : E → ℝ) (hfbounded : ∃ C, ∀ x y, dist (f x) (f y) ≤ C)
    {L : ℝ≥0} (hL : LipschitzWith L f) {c : ℝ}
    (hc : ∀ᵐ ω ∂(P : Measure Ω), dist (X ω) (Y ω) ≤ c) :
    dist (∫ ω, f (X ω) ∂(P : Measure Ω)) (∫ ω, f (Y ω) ∂(P : Measure Ω)) ≤
      (L : ℝ) * c := by
  let f' : E →ᵇ ℝ :=
    { toFun := f
      continuous_toFun := hL.continuous
      map_bounded' := hfbounded }
  have hXi : Integrable (fun ω => f (X ω)) (P : Measure Ω) := by
    apply Integrable.of_bound (hL.continuous.measurable.comp hX).aestronglyMeasurable ‖f'‖
    exact Eventually.of_forall fun ω => f'.norm_coe_le_norm (X ω)
  have hYi : Integrable (fun ω => f (Y ω)) (P : Measure Ω) := by
    apply Integrable.of_bound (hL.continuous.measurable.comp hY).aestronglyMeasurable ‖f'‖
    exact Eventually.of_forall fun ω => f'.norm_coe_le_norm (Y ω)
  rw [Real.dist_eq, ← integral_sub hXi hYi]
  calc
    ‖∫ ω, (f (X ω) - f (Y ω)) ∂(P : Measure Ω)‖ ≤
        ((L : ℝ) * c) * (P : Measure Ω).real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hc] with ω hω
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul (X ω) (Y ω)).trans
        (mul_le_mul_of_nonneg_left hω L.coe_nonneg)
    _ = (L : ℝ) * c := by simp

private lemma integral_probabilityMeasure_map {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : ProbabilityMeasure Ω) (g : Ω → E) (hg : Measurable g) (f : E → ℝ)
    (hf : Continuous f) :
    (∫ x, f x ∂(P.map g : ProbabilityMeasure E)) = ∫ ω, f (g ω) ∂(P : Measure Ω) := by
  change (∫ x, f x ∂Measure.map g (P : Measure Ω)) = _
  exact integral_map_of_stronglyMeasurable hg hf.stronglyMeasurable

/-- The rescaled tree paths converge weakly along every admissible sequence tending to infinity. -/
private theorem tendsto_scaledPathLaw_sequences {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (hdom : BGW.StableTrees.StableDomain μ α B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, BGW.StableTrees.Admissible μ (q k + 1))
    (F : Skorokhod.D 1 ℝ →ᵇ ℝ) :
    Tendsto (fun k => ∫ τ, F (scaledPath (q k) (B (q k + 1)) τ)
      ∂(BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1) : Measure PlaneTree)) atTop
      (𝓝 (∫ Z, F Z ∂(BGW.StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)))) := by
  have hstep : Tendsto (fun k => (BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1)).map
      (fun τ => Skorokhod.stepPath τ.increments (B (q k + 1)))) atTop
      (𝓝 (BGW.StableTrees.levyExcLaw α)) := by
    apply BGW.Looptrees.tendsto_exactPlaneTree_stepPath hdom
      ((tendsto_add_atTop_nat 1).comp hqtop)
    exact hq
  have hscaled : Tendsto (fun k =>
      (BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1)).map
        (fun τ => scaledPath (q k) (B (q k + 1)) τ)) atTop
      (𝓝 (BGW.StableTrees.levyExcLaw α)) := by
    apply (tendsto_iff_forall_lipschitz_integral_tendsto).2
    intro f hfbounded hfL
    obtain ⟨L, hL⟩ := hfL
    let f' : Skorokhod.D 1 ℝ →ᵇ ℝ :=
      { toFun := f
        continuous_toFun := hL.continuous
        map_bounded' := hfbounded }
    have hstepf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hstep) f'
    have hmap_step (k : ℕ) :
        (∫ Z, f' Z ∂((BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1)).map
          (fun τ => Skorokhod.stepPath τ.increments (B (q k + 1))))) =
        ∫ τ, f (Skorokhod.stepPath τ.increments (B (q k + 1)))
          ∂(BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1) : Measure PlaneTree) := by
      exact integral_probabilityMeasure_map _ _ (measurable_of_countable _) _ hL.continuous
    simp_rw [hmap_step] at hstepf
    have hclock := (tendsto_clock_error hqtop
      ((BGW.StableTrees.Scalar.tendsto_atTop hdom).comp
        ((tendsto_add_atTop_nat 1).comp hqtop))).const_mul
        (L : ℝ)
    rw [mul_zero] at hclock
    simp only [Function.comp_apply] at hclock
    have hzero : Tendsto (fun k => dist
        (∫ τ, f (scaledPath (q k) (B (q k + 1)) τ)
          ∂(BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1) : Measure PlaneTree))
        (∫ τ, f (Skorokhod.stepPath τ.increments (B (q k + 1)))
          ∂(BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1) : Measure PlaneTree))) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun k => dist_nonneg) ?_ hclock
      filter_upwards [hqtop.eventually (eventually_ge_atTop 1)] with k hk
      apply dist_integral_comp_le _ _ _ (measurable_scaledPath _ _) (measurable_of_countable _)
        _ hfbounded hL
      filter_upwards [ae_exactPlaneTreeLaw_size (hq k)] with τ hτ
      exact dist_scaledPath_stepPath hk hτ (hdom.pos (q k + 1) (by omega))
    have htransfer : Tendsto (fun k => dist
        (∫ τ, f (scaledPath (q k) (B (q k + 1)) τ)
          ∂(BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1) : Measure PlaneTree))
        (∫ Z, f Z ∂(BGW.StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)))) atTop
        (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun k => dist_nonneg)
        (Eventually.of_forall fun k => ?_)
        (by simpa using hzero.add (tendsto_iff_dist_tendsto_zero.mp hstepf))
      exact dist_triangle _ _ _
    have hresult := tendsto_iff_dist_tendsto_zero.mpr (by simpa using htransfer)
    have hmap_scaled (k : ℕ) :
        (∫ Z, f Z ∂((BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1)).map
          (fun τ => scaledPath (q k) (B (q k + 1)) τ))) =
        ∫ τ, f (scaledPath (q k) (B (q k + 1)) τ)
          ∂(BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1) : Measure PlaneTree) := by
      exact integral_probabilityMeasure_map _ _ (measurable_scaledPath _ _) _ hL.continuous
    simp_rw [hmap_scaled]
    exact hresult
  have hlimit := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hscaled) F
  have hmap_scaled (k : ℕ) :
      (∫ Z, F Z ∂((BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1)).map
        (fun τ => scaledPath (q k) (B (q k + 1)) τ))) =
      ∫ τ, F (scaledPath (q k) (B (q k + 1)) τ)
        ∂(BGW.Looptrees.exactPlaneTreeLaw μ (q k + 1) : Measure PlaneTree) := by
    exact integral_probabilityMeasure_map _ _ (measurable_scaledPath _ _) _ F.continuous
  simp_rw [hmap_scaled] at hlimit
  exact hlimit

/-- **Theorem 21**, with the norming shifted to positive natural indices. -/
theorem theorem21_proof (α : ℝ) (hα : 1 < α ∧ α ≤ 2) (μ : PMF ℕ) (hc : IsCritical μ)
    (hμ : μ 0 + μ 1 < 1) (hdom : InDomainOfAttraction μ α) :
    ∃ B : ℕ → ℝ, (∀ n, 0 < B n) ∧ Tendsto B atTop atTop ∧
      ∀ F : Skorokhod.D 1 ℝ →ᵇ ℝ,
        Tendsto (fun n => treeExpectation (fun k => (μ k).toNNReal) (n + 1)
            fun τ => F (scaledPath n (B n) τ))
          (atTop ⊓ 𝓟 {n | 0 < treePartitionFunction (fun k => (μ k).toNNReal) (n + 1)})
          (𝓝 (∫ Z, F Z ∂(StableTrees.levyExcLaw α : Measure (Skorokhod.D 1 ℝ)))) := by
  obtain ⟨B, hB, hBpos, hBtendsto⟩ := exists_norming_shifted hα hc hμ hdom
  refine ⟨fun n => B (n + 1), hBpos, hBtendsto, fun F => ?_⟩
  apply tendsto_restricted_nat_of_sequences
  intro q hqtop hq
  have hq' : ∀ k, BGW.StableTrees.Admissible μ (q k + 1) := fun k =>
    (treeAdmissible_iff μ (q k + 1)).1 (hq k)
  have hlim := tendsto_scaledPathLaw_sequences hB hqtop hq' F
  apply hlim.congr'
  filter_upwards with k
  exact (treeExpectation_eq_exactPlaneTreeLaw μ (q k + 1) (hq' k) _).symm

end SimplyGeneratedNoncrossingPartitions.Theorem21
