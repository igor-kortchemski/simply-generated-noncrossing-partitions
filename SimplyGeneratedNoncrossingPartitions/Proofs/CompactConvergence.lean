/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.LaminationLawTransport

/-! # Convergence of finite partition compacts to the stable lamination law -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW BGW.Laminations BGW.StableTrees
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.CompactConvergence

open CompactTransport LaminationLawTransport

local instance : BorelSpace (NonemptyCompacts ℂ) := ⟨rfl⟩

private theorem tendsto_of_admissible_sequences {E : Type*} {f : ℕ → E} {l : Filter E}
    {s : Set ℕ}
    (h : ∀ q : ℕ → ℕ, Tendsto q atTop atTop → (∀ k, q k ∈ s) →
      Tendsto (f ∘ q) atTop l) :
    Tendsto f (atTop ⊓ 𝓟 s) l := by
  apply Filter.tendsto_of_seq_tendsto
  intro q hq
  rw [tendsto_inf, tendsto_principal] at hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hq.2
  apply (tendsto_add_atTop_iff_nat N).mp
  exact h (fun k => q (k + N)) (hq.1.comp (tendsto_add_atTop_nat N))
    (fun k => hN _ (Nat.le_add_left N k))

/-- The expected bounded continuous tests converge to their integrals against the stable
lamination law along the admissible sizes. -/
theorem tendsto_expectation_toCompact {μ : PMF ℕ} {α : ℝ} (hα : 1 < α ∧ α ≤ 2)
    {B : ℕ → ℝ} (hB : StableDomain μ α B) (F : NonemptyCompacts ℂ →ᵇ ℝ) :
    Tendsto (fun n => expectation (offspringWeight μ) n (fun P => F (toCompact n P)))
      (admissible (offspringWeight μ))
      (𝓝 (∫ K, F K ∂(complexLaminationLaw α : Measure (NonemptyCompacts ℂ)))) := by
  unfold admissible
  apply tendsto_of_admissible_sequences
  intro q hqtop hq
  have hpos (k : ℕ) : 0 < partitionFunction (offspringWeight μ) (q k) := hq k
  have hqBGW (k : ℕ) : Admissible μ (q k + 1) :=
    (partitionFunction_offspringBlockWeights_pos_iff μ (q k)
      (hB.critical.apply_zero_ne_zero hB.nondegenerate)).mp
      (library_partitionFunction_pos μ (q k) (hpos k))
  let ν := fun k => simplyGeneratedNoncrossingPartitionLaw μ (q k)
    (library_partitionFunction_pos μ (q k) (hpos k))
  have hweak : Tendsto ν atTop (𝓝 (stableLaminationLaw α)) := by
    rcases hα.2.lt_or_eq with hlt | rfl
    · exact tendsto_simplyGeneratedNoncrossingPartitionLaw_stable hB hlt hqtop hqBGW
    · rw [stableLaminationLaw_two]
      exact tendsto_simplyGeneratedNoncrossingPartitionLaw_brownian hB hqtop hqBGW
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    ν (stableLaminationLaw α) hweak continuous_diskToComplex
  have htests := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap F
  refine htests.congr fun k => ?_
  rw [Function.comp_apply, expectation_toCompact_eq_integral μ (q k) (hpos k) F]
  change ∫ K, F K ∂((ν k).map diskToComplex : Measure (NonemptyCompacts ℂ)) =
    ∫ K, F (diskToComplex K) ∂(ν k : Measure (NonemptyCompacts ClosedDisk))
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map continuous_diskToComplex.measurable.aemeasurable F.continuous.aestronglyMeasurable]

/-- The compact partition converges in law to the explicit complex lamination law. -/
theorem convergesInLaw_toCompact_explicit {α : ℝ} (hα : 1 < α ∧ α ≤ 2)
    {μ : PMF ℕ} {B : ℕ → ℝ} (hB : StableDomain μ α B) :
    ConvergesInLaw (offspringWeight μ) toCompact
      (complexLaminationLaw α : Measure (NonemptyCompacts ℂ)) :=
  tendsto_expectation_toCompact hα hB

/-- Theorem 17's limit identified by excursion coding, with stable-domain norming.
The stable-domain hypothesis already includes criticality and nondegeneracy. -/
theorem theorem17_limit_of_stableDomain (α : ℝ) (hα : 1 < α ∧ α ≤ 2) (μ : PMF ℕ)
    (_hc : IsCritical μ) (_hμ : μ 0 + μ 1 < 1) (hdom : ∃ B, StableDomain μ α B) :
    ∃ Y : Skorokhod.D 1 ℝ → NonemptyCompacts ℂ,
      AEMeasurable Y (levyExcLaw α : Measure (Skorokhod.D 1 ℝ)) ∧
      (∀ᵐ Z ∂(levyExcLaw α : Measure (Skorokhod.D 1 ℝ)),
        (Y Z : Set ℂ) = closure (codedUnion Z)) ∧
      ConvergesInLaw (offspringWeight μ) toCompact
        ((levyExcLaw α : Measure (Skorokhod.D 1 ℝ)).map Y) := by
  obtain ⟨B, hB⟩ := hdom
  refine ⟨excursionCompact, excursionCompact_aemeasurable hα,
    ae_of_all _ excursionCompact_carrier, ?_⟩
  rw [← complexLaminationLaw_eq_excursion hα]
  exact convergesInLaw_toCompact_explicit hα hB

end SimplyGeneratedNoncrossingPartitions.CompactConvergence
