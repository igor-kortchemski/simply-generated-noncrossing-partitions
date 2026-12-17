/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import BGW.StableTrees.Scalar.FiniteVariance
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Residuals of marked offspring counts

For an offspring law, the centered offspring number, the indicator marks of sets of offspring
values, and their residuals after projection on the offspring number, with the covariance of the
projected marks.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace SimplyGeneratedNoncrossingPartitions.ResidualMarks

noncomputable section

/-- The offspring number minus its critical mean. -/
def step (r : ℕ) : ℝ := (r : ℝ) - 1

/-- The indicator mark for an offspring set. -/
def mark (A : Set ℕ) : ℕ → ℝ := A.indicator fun _ => 1

/-- The indicator mark after subtracting its mean and its projection onto the step. -/
def residual (μ : PMF ℕ) (A : Set ℕ) (r : ℕ) : ℝ :=
  mark A r - mass μ A - centredMoment μ A / criticalVariance μ * step r

/-- The covariance of two projected indicator marks. -/
def projectedCov (μ : PMF ℕ) (A B : Set ℕ) : ℝ :=
  mass μ (A ∩ B) - mass μ A * mass μ B -
    centredMoment μ A * centredMoment μ B / criticalVariance μ

variable {μ : PMF ℕ}

/-- The second-moment hypothesis gives square-integrable offspring. -/
theorem memLp_offspring (h : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure := by
  refine (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 ?_
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  convert h using 3 with k
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  congr 1
  simp

variable (h₂ : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure)

include h₂

omit h₂ in
/-- Each indicator mark is square-integrable. -/
theorem memLp_mark (A : Set ℕ) : MemLp (mark A) 2 μ.toMeasure := by
  refine (memLp_const (1 : ℝ)).mono (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards with k
  by_cases hk : k ∈ A <;> simp [mark, hk]

/-- The centered offspring step is square-integrable. -/
theorem memLp_step : MemLp step 2 μ.toMeasure :=
  h₂.sub (memLp_const 1)

/-- The step has mean zero at criticality. -/
theorem integral_step (hc : IsCritical μ) : ∫ r, step r ∂μ.toMeasure = 0 := by
  unfold step
  rw [integral_sub (h₂.integrable (by norm_num)) (integrable_const _),
    BGW.StableTrees.Scalar.offspring_integral_eq_one hc]
  simp

/-- The step second moment is the variance used in Theorem 16. -/
theorem integral_step_sq : ∫ r, step r ^ 2 ∂μ.toMeasure = criticalVariance μ := by
  rw [PMF.integral_eq_tsum _ _ (memLp_step h₂).integrable_sq]
  simp [criticalVariance, step, mul_comm]

/-- The variance is positive for a nondegenerate critical offspring law. -/
theorem criticalVariance_pos (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    0 < criticalVariance μ := by
  rw [← integral_step_sq h₂]
  convert BGW.StableTrees.Scalar.step_secondMoment_pos hc hne h₂ using 1
  rw [BGW.StableTrees.stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp [step]

omit h₂ in
/-- The mean of an indicator is the probability of its set. -/
theorem integral_mark (A : Set ℕ) : ∫ r, mark A r ∂μ.toMeasure = mass μ A := by
  rw [PMF.integral_eq_tsum _ _ ((memLp_mark A).integrable (by norm_num))]
  apply tsum_congr
  intro r
  by_cases hr : r ∈ A <;> simp [mark, hr]

omit h₂ in
private theorem integrable_mul {f g : ℕ → ℝ} (hf : MemLp f 2 μ.toMeasure)
    (hg : MemLp g 2 μ.toMeasure) : Integrable (fun r => f r * g r) μ.toMeasure :=
  memLp_one_iff_integrable.mp (hf.fun_mul hg)

omit h₂ in
/-- The expectation of two multiplied indicators is the mass of their intersection. -/
theorem integral_mark_mul (A B : Set ℕ) :
    ∫ r, mark A r * mark B r ∂μ.toMeasure = mass μ (A ∩ B) := by
  rw [← integral_mark (μ := μ) (A ∩ B)]
  apply integral_congr_ae
  filter_upwards with r
  by_cases ha : r ∈ A <;> by_cases hb : r ∈ B <;> simp [mark, ha, hb]

/-- The mixed moment with the step gives the projection numerator. -/
theorem integral_step_mark (A : Set ℕ) :
    ∫ r, step r * mark A r ∂μ.toMeasure = centredMoment μ A := by
  rw [PMF.integral_eq_tsum _ _ (integrable_mul (memLp_step h₂) (memLp_mark A))]
  apply tsum_congr
  intro r
  by_cases hr : r ∈ A <;> simp [step, mark, hr, mul_comm]

/-- Residual marks are square-integrable even for unbounded offspring. -/
theorem memLp_residual (A : Set ℕ) : MemLp (residual μ A) 2 μ.toMeasure :=
  ((memLp_mark A).sub (memLp_const _)).sub ((memLp_step h₂).const_mul _)

/-- The residual mark has mean zero. -/
theorem integral_residual (hc : IsCritical μ) (A : Set ℕ) :
    ∫ r, residual μ A r ∂μ.toMeasure = 0 := by
  have hs := (memLp_step h₂).integrable (by norm_num)
  have hm := (memLp_mark (μ := μ) A).integrable (by norm_num)
  unfold residual
  rw [integral_sub (f := fun r => mark A r - mass μ A)
      (hm.sub (integrable_const _)) (hs.const_mul _),
    integral_sub hm (integrable_const _), integral_const_mul, integral_step h₂ hc,
    integral_mark]
  simp

/-- The residual mark is orthogonal to the step. -/
theorem integral_step_residual (hc : IsCritical μ) (hne : μ 1 ≠ 1) (A : Set ℕ) :
    ∫ r, step r * residual μ A r ∂μ.toMeasure = 0 := by
  set a := centredMoment μ A / criticalVariance μ
  have hs := (memLp_step h₂).integrable (by norm_num)
  have hm := integrable_mul (memLp_step h₂) (memLp_mark A)
  have hv := (memLp_step h₂).integrable_sq
  simp_rw [residual, ← show a = centredMoment μ A / criticalVariance μ from rfl, mul_sub,
    mul_comm (step _) (mass μ A), mul_left_comm (step _) a, ← sq (step _)]
  rw [integral_sub (f := fun r => step r * mark A r - mass μ A * step r)
      (hm.sub (hs.const_mul _)) (hv.const_mul _),
    integral_sub hm (hs.const_mul _), integral_const_mul, integral_const_mul,
    integral_step_mark h₂, integral_step h₂ hc, integral_step_sq h₂]
  dsimp [a]
  field_simp [(criticalVariance_pos h₂ hc hne).ne']
  ring

/-- The covariance of overlapping residual marks is the projection formula. -/
theorem integral_residual_mul (hc : IsCritical μ) (hne : μ 1 ≠ 1) (A B : Set ℕ) :
    ∫ r, residual μ A r * residual μ B r ∂μ.toMeasure = projectedCov μ A B := by
  have hR := (memLp_residual h₂ B).integrable (by norm_num)
  have hm := integrable_mul (memLp_mark A) (memLp_residual h₂ B)
  have hs := integrable_mul (memLp_step h₂) (memLp_residual h₂ B)
  have hAB := integrable_mul (μ := μ) (memLp_mark A) (memLp_mark B)
  have hA := (memLp_mark (μ := μ) A).integrable (by norm_num)
  have hAs := integrable_mul (memLp_mark A) (memLp_step h₂)
  let a := centredMoment μ A / criticalVariance μ
  change (∫ r, (mark A r - mass μ A - a * step r) * residual μ B r ∂μ.toMeasure) = _
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub (f := fun r => mark A r * residual μ B r - mass μ A * residual μ B r)
      (hm.sub (hR.const_mul _)) (hs.const_mul _),
    integral_sub hm (hR.const_mul _), integral_const_mul,
    integral_const_mul, integral_residual h₂ hc, integral_step_residual h₂ hc hne]
  simp only [mul_zero, sub_zero]
  let b := centredMoment μ B / criticalVariance μ
  change (∫ r, mark A r * (mark B r - mass μ B - b * step r) ∂μ.toMeasure) = _
  simp_rw [mul_sub, mul_comm (mark A _) (mass μ B), mul_left_comm (mark A _) b]
  rw [integral_sub (f := fun r => mark A r * mark B r - mass μ B * mark A r)
      (hAB.sub (hA.const_mul _)) (hAs.const_mul _),
    integral_sub hAB (hA.const_mul _), integral_const_mul, integral_const_mul,
    integral_mark_mul, integral_mark]
  rw [show (∫ r, mark A r * step r ∂μ.toMeasure) = centredMoment μ A by
    simpa only [mul_comm] using integral_step_mark h₂ A]
  unfold projectedCov b
  ring

omit h₂ in
/-- A linear combination of the projected indicator marks. -/
def linearMark {ι : Type*} [Fintype ι] (μ : PMF ℕ) (A : ι → Set ℕ) (t : ι → ℝ)
    (r : ℕ) : ℝ := ∑ i, t i * residual μ (A i) r

variable {ι : Type*} [Fintype ι] (A : ι → Set ℕ) (t : ι → ℝ)

/-- Every scalar projection of the residual vector is square-integrable. -/
theorem memLp_linearMark : MemLp (linearMark μ A t) 2 μ.toMeasure :=
  memLp_finsetSum _ (f := fun i r => t i * residual μ (A i) r) fun i _ =>
    (memLp_residual h₂ (A i)).const_mul (t i)

/-- Every scalar projection of the residual vector is centered. -/
theorem integral_linearMark (hc : IsCritical μ) :
    ∫ r, linearMark μ A t r ∂μ.toMeasure = 0 := by
  unfold linearMark
  rw [integral_finsetSum _ (fun i _ =>
    ((memLp_residual h₂ (A i)).integrable (by norm_num)).const_mul (t i))]
  simp [integral_const_mul, integral_residual h₂ hc]

/-- Every scalar projection of the residual vector is orthogonal to the step. -/
theorem integral_step_linearMark (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ∫ r, step r * linearMark μ A t r ∂μ.toMeasure = 0 := by
  unfold linearMark
  simp_rw [Finset.mul_sum, mul_left_comm (step _) (t _)]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_mul (memLp_step h₂) (memLp_residual h₂ (A i))).const_mul (t i))]
  simp [integral_const_mul, integral_step_residual h₂ hc hne]

/-- The variance of a linear combination is the quadratic form of the projected covariance. -/
theorem integral_linearMark_sq (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ∫ r, linearMark μ A t r ^ 2 ∂μ.toMeasure =
      t ⬝ᵥ (Matrix.of (fun i j => projectedCov μ (A i) (A j)) *ᵥ t) := by
  let f : ι → ℕ → ℝ := fun i r => t i * residual μ (A i) r
  have hf i : MemLp (f i) 2 μ.toMeasure := (memLp_residual h₂ (A i)).const_mul _
  have hI i j := integrable_mul (hf i) (hf j)
  change (∫ r, (∑ i, f i r) ^ 2 ∂μ.toMeasure) = _
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j)]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [f]
  simp_rw [show ∀ r, t i * residual μ (A i) r * (t j * residual μ (A j) r) =
    (t i * t j) * (residual μ (A i) r * residual μ (A j) r) by intro; ring]
  rw [integral_const_mul, integral_residual_mul h₂ hc hne]
  ring

/-- The projected covariance matrix is positive semidefinite, including for repeated sets. -/
theorem projectedCov_posSemidef (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    (Matrix.of (fun i j => projectedCov μ (A i) (A j))).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, projectedCov,
      Set.inter_comm (A j), mul_comm (mass μ (A j)), mul_comm (centredMoment μ (A j))]
  · rw [star_trivial, ← integral_linearMark_sq h₂ A x hc hne]
    exact integral_nonneg fun _ => sq_nonneg _

end

end SimplyGeneratedNoncrossingPartitions.ResidualMarks
