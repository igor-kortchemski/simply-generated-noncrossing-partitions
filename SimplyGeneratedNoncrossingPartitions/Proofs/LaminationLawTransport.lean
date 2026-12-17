/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.CompactTransport
public import BGW.Laminations.SimplyGeneratedNoncrossingPartition
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Transport of finite partition laws and the limiting lamination law -/

@[expose] public section

open Set TopologicalSpace MeasureTheory BGW.Laminations BGW.StableTrees
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.LaminationLawTransport

open CompactTransport
open BGW

local instance : BorelSpace (NonemptyCompacts ℂ) := ⟨rfl⟩

/-- The complex compact obtained by closing the chords of a càdlàg excursion. -/
def excursionCompact (Z : Skorokhod.D 1 ℝ) : NonemptyCompacts ℂ :=
  diskToComplex (cadlagCompacts Z)

/-- The stable lamination law transported to complex compacts. -/
def complexLaminationLaw (α : ℝ) : ProbabilityMeasure (NonemptyCompacts ℂ) :=
  (stableLaminationLaw α).map diskToComplex

private theorem aemeasurable_cadlag {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    AEMeasurable cadlagCompacts (levyExcLaw α : Measure (Skorokhod.D 1 ℝ)) := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · exact aemeasurable_cadlagCompacts_levyExcLaw ⟨hα.1, hlt⟩
  · exact aemeasurable_cadlagCompacts_levyExcLaw_two

/-- Excursion coding into complex compacts is almost everywhere measurable. -/
theorem excursionCompact_aemeasurable {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    AEMeasurable excursionCompact (levyExcLaw α : Measure (Skorokhod.D 1 ℝ)) :=
  continuous_diskToComplex.measurable.comp_aemeasurable (aemeasurable_cadlag hα)

/-- The excursion compact has carrier equal to the closure of the coded union. -/
theorem excursionCompact_carrier (Z : Skorokhod.D 1 ℝ) :
    (excursionCompact Z : Set ℂ) = closure (codedUnion Z) :=
  coe_diskToComplex_cadlagCompacts Z

/-- The limiting law is the law of the complex compact coded by the stable excursion. -/
theorem complexLaminationLaw_eq_excursion {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    (complexLaminationLaw α : Measure (NonemptyCompacts ℂ)) =
      (levyExcLaw α : Measure (Skorokhod.D 1 ℝ)).map excursionCompact :=
  continuous_diskToComplex.measurable.aemeasurable.map_map_of_aemeasurable
    (aemeasurable_cadlag hα)

/-- The transported Brownian triangulation is the limiting law at index two. -/
theorem complexLaminationLaw_two :
    complexLaminationLaw 2 = brownianTriangulationLaw.map diskToComplex := by
  rw [complexLaminationLaw, stableLaminationLaw_two]

/-- Almost every compact under the limiting law lies in the closed unit disk. -/
theorem complexLaminationLaw_supported (α : ℝ) :
    ∀ᵐ K : NonemptyCompacts ℂ ∂(complexLaminationLaw α : Measure (NonemptyCompacts ℂ)),
      (K : Set ℂ) ⊆ Metric.closedBall 0 1 := by
  have hrange : MeasurableSet (range diskToComplex) :=
    isClosedEmbedding_diskToComplex.isClosed_range.measurableSet
  have hae : ∀ᵐ K ∂(complexLaminationLaw α : Measure (NonemptyCompacts ℂ)),
      K ∈ range diskToComplex :=
    ae_map_mem_range hrange continuous_diskToComplex.measurable.aemeasurable
  filter_upwards [hae] with _ hK
  obtain ⟨K, rfl⟩ := hK
  exact diskToComplex_subset K

open BGW.Combinatorics.NonCrossingPartition in
private def partitionEquiv (n : ℕ) :
    NonCrossingPartition n ≃ BGW.Combinatorics.NonCrossingPartition n where
  toFun := asBGW
  invFun P := ⟨P.1, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Both partition functions sum the same block weights. -/
theorem partitionFunction_eq_bgw (w : ℕ → ℝ≥0) (n : ℕ) :
    partitionFunction w n = BGW.Combinatorics.NonCrossingPartition.partitionFunction w n := by
  unfold partitionFunction BGW.Combinatorics.NonCrossingPartition.partitionFunction
  exact (partitionEquiv n).sum_comp (BGW.Combinatorics.NonCrossingPartition.blockWeight w)

/-- The normalized offspring weights agree with those of random-trees-lean. -/
theorem offspringWeight_eq_bgw (μ : PMF ℕ) : offspringWeight μ = offspringBlockWeights μ := rfl

/-- The finite lamination law of random-trees-lean is defined at each admissible size. -/
theorem library_partitionFunction_pos (μ : PMF ℕ) (n : ℕ)
    (hn : 0 < partitionFunction (offspringWeight μ) n) :
    0 < BGW.Combinatorics.NonCrossingPartition.partitionFunction (offspringBlockWeights μ) n := by
  rwa [← offspringWeight_eq_bgw, ← partitionFunction_eq_bgw]

/-- Expectation of a finite compact test function is integration against the disk law. -/
theorem expectation_toCompact_eq_integral (μ : PMF ℕ) (n : ℕ)
    (hn : 0 < partitionFunction (offspringWeight μ) n) (F : NonemptyCompacts ℂ →ᵇ ℝ) :
    expectation (offspringWeight μ) n (fun P => F (toCompact n P)) =
      ∫ K, F (diskToComplex K)
        ∂(simplyGeneratedNoncrossingPartitionLaw μ n (library_partitionFunction_pos μ n hn) :
          Measure (NonemptyCompacts ClosedDisk)) := by
  let : MeasurableSpace (BGW.Combinatorics.NonCrossingPartition n) := ⊤
  let : MeasurableSingletonClass (BGW.Combinatorics.NonCrossingPartition n) :=
    ⟨fun _ => trivial⟩
  let p := BGW.Combinatorics.NonCrossingPartition.simplyGeneratedPMF
    (offspringBlockWeights μ) n (library_partitionFunction_pos μ n hn)
  have hf : Measurable (finiteCompacts (n := n)) := measurable_of_countable _
  change _ = ∫ K, F (diskToComplex K) ∂(p.map finiteCompacts).toMeasure
  rw [← PMF.toMeasure_map finiteCompacts p hf, integral_map hf.aemeasurable,
    PMF.integral_eq_sum, ← (partitionEquiv n).sum_comp]
  · unfold expectation
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hmass :
        (p (partitionEquiv n P)).toReal =
          (blockWeight (offspringWeight μ) P : ℝ) / (partitionFunction (offspringWeight μ) n : ℝ) :=
      calc
        _ = ((BGW.Combinatorics.NonCrossingPartition.blockWeight (offspringBlockWeights μ)
            (asBGW P) : ℝ≥0∞) /
            (BGW.Combinatorics.NonCrossingPartition.partitionFunction
              (offspringBlockWeights μ) n : ℝ≥0∞)).toReal := by
          unfold p BGW.Combinatorics.NonCrossingPartition.simplyGeneratedPMF
            BGW.Probability.weightedFinitePMFNNReal
          rw [BGW.Probability.weightedFinitePMF_apply, ← ENNReal.ofNNReal_finsetSum]
          rfl
        _ = _ := by
          rw [← offspringWeight_eq_bgw, ← partitionFunction_eq_bgw, ENNReal.toReal_div]
          rfl
    change _ = (p (partitionEquiv n P)).toReal * F (diskToComplex (finiteCompacts (asBGW P)))
    rw [hmass, ← toCompact_eq_diskToComplex, div_mul_eq_mul_div]
  · exact (F.continuous.comp continuous_diskToComplex).aestronglyMeasurable

end SimplyGeneratedNoncrossingPartitions.LaminationLawTransport
