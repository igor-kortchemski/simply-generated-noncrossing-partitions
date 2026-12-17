/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.BridgeLaw
public import BGW.StableTrees.Scalar.Lattice
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Characteristic functions of marked bridges

The characteristic function of an offspring step tilted by a real mark, the law of an i.i.d.
offspring word, and the numerator of the conditioned characteristic function of a bridge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open BGW.StableTrees.Scalar
open scoped ENNReal

namespace SimplyGeneratedNoncrossingPartitions.MarkedFourier

noncomputable section

/-- The complex character of a real phase. -/
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

/-- A real phase has complex modulus one. -/
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- Addition of real phases corresponds to multiplication of characters. -/
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The real character depends continuously on its argument. -/
theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

/-- The real character at zero. -/
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

/-- The characteristic function of the step tilted by a real mark. -/
def markedCF (μ : PMF ℕ) (V : ℕ → ℝ) (u h : ℝ) : ℂ :=
  ∫ k, phase (u * ((k : ℝ) - 1) + h * V k) ∂μ.toMeasure

/-- The bound by one holds for all frequencies and marks. -/
theorem norm_markedCF_le (μ : PMF ℕ) (V : ℕ → ℝ) (u h : ℝ) :
    ‖markedCF μ V u h‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [norm_phase]

/-- The marked characteristic function is continuous in the two frequencies. -/
theorem continuous_markedCF (μ : PMF ℕ) (V : ℕ → ℝ) :
    Continuous (fun p : ℝ × ℝ => markedCF μ V p.1 p.2) := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · exact fun _ => (measurable_of_countable _).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => (norm_phase _).le
  · exact integrable_const 1
  · exact Eventually.of_forall fun _ => continuous_phase.comp (by fun_prop)

/-- Setting the mark frequency to zero gives the ordinary step characteristic function. -/
theorem markedCF_zero (μ : PMF ℕ) (V : ℕ → ℝ) (u : ℝ) :
    markedCF μ V u 0 = stepCF μ u := by
  rw [markedCF, stepCF_eq_integral]
  congr 1
  funext k
  simp only [phase, zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one, Int.cast_sub, Int.cast_natCast, Int.cast_one]

/-- Product offspring law for a word of length N. -/
def iidLaw (μ : PMF ℕ) (N : ℕ) : Measure (Fin N → ℕ) :=
  Measure.pi (fun _ => μ.toMeasure)

instance (μ : PMF ℕ) (N : ℕ) : IsProbabilityMeasure (iidLaw μ N) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => μ.toMeasure)))

/-- The characteristic numerator for a marked bridge, before conditioning. -/
def bridgeNumerator (μ : PMF ℕ) (V : ℕ → ℝ) (n : ℕ) (h : ℝ) : ℂ :=
  ∫ ω in BGW.countBridges (n + 1), phase (h * ∑ i, V (ω i)) ∂iidLaw μ (n + 1)

private theorem ae_support (μ : PMF ℕ) (N : ℕ) :
    ∀ᵐ ω ∂iidLaw μ N, ∀ i, μ (ω i) ≠ 0 := by
  classical
  rw [ae_iff_of_countable]
  intro ω hω i hi
  apply hω
  rw [iidLaw, Measure.pi_singleton, Finset.prod_eq_zero (Finset.mem_univ i)]
  rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem span_dvd_sum {μ : PMF ℕ} (hc : BGW.StableTrees.IsCritical μ) (hne : μ 1 ≠ 1)
    {N : ℕ} {ω : Fin N → ℕ} (hω : ∀ i, μ (ω i) ≠ 0) :
    (latticeSpan μ : ℤ) ∣ ∑ i, (ω i : ℤ) :=
  Finset.dvd_sum fun i _ => latticeSpan_dvd_of_ne_zero hc hne (hω i)

/-- Positive bridge mass forces n to be a multiple of the offspring span. -/
theorem span_dvd_of_bridge {μ : PMF ℕ} (hc : BGW.StableTrees.IsCritical μ) (hne : μ 1 ≠ 1)
    {n : ℕ} (hn : iidLaw μ (n + 1) (BGW.countBridges (n + 1)) ≠ 0) :
    (latticeSpan μ : ℤ) ∣ (n : ℤ) := by
  by_contra h
  apply hn
  apply measure_mono_null (t := {ω | ¬ ∀ i, μ (ω i) ≠ 0}) _ (ae_iff.mp (ae_support μ _))
  intro ω hω hs
  have he : ∑ i, ω i = n := by
    change ∑ i, ω i + 1 = n + 1 at hω
    omega
  apply h
  rw [← he, Nat.cast_sum]
  exact span_dvd_sum hc hne hs

private theorem phase_sum {N : ℕ} (f : Fin N → ℝ) :
    phase (∑ i, f i) = ∏ i, phase (f i) := by
  classical
  induction Finset.univ (α := Fin N) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, phase_add, ih]

/-- Exact Fourier inversion, with the dimensionless frequency integrated on the full circle. -/
theorem bridgeNumerator_fourier {μ : PMF ℕ} (hc : BGW.StableTrees.IsCritical μ) (hne : μ 1 ≠ 1)
    (V : ℕ → ℝ) (n : ℕ) (h : ℝ) (hn : (latticeSpan μ : ℤ) ∣ (n : ℤ)) :
    ((2 * Real.pi : ℝ) : ℂ) * bridgeNumerator μ V n h =
      ∫ θ in -Real.pi..Real.pi,
        phase (θ / latticeSpan μ) * markedCF μ V (θ / latticeSpan μ) h ^ (n + 1) := by
  let d : ℝ := latticeSpan μ
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (latticeSpan_pos hc hne).ne'
  let F : ℝ → (Fin (n + 1) → ℕ) → ℂ := fun θ ω =>
    phase (θ / d * ((∑ i, (ω i : ℝ)) - n)) * phase (h * ∑ i, V (ω i))
  have hF (θ : ℝ) : ∫ ω, F θ ω ∂iidLaw μ (n + 1) =
      phase (θ / d) * markedCF μ V (θ / d) h ^ (n + 1) := by
    have he (ω : Fin (n + 1) → ℕ) :
        F θ ω = phase (θ / d) *
          ∏ i, phase (θ / d * ((ω i : ℝ) - 1) + h * V (ω i)) := by
      rw [← phase_sum, ← phase_add]
      unfold F
      rw [← phase_add]
      congr 1
      simp only [Finset.sum_add_distrib, mul_sub, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, mul_one]
      ring
    simp_rw [he]
    rw [integral_const_mul, iidLaw,
      integral_fintype_prod_eq_pow (fun k : ℕ => phase (θ / d * ((k : ℝ) - 1) + h * V k)),
      Fintype.card_fin]
    rfl
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc (-Real.pi) Real.pi)).prod (iidLaw μ (n + 1))) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (-Real.pi) Real.pi)) := by
      rw [uIoc_of_le (neg_le_self Real.pi_pos.le)]
      infer_instance
    refine Integrable.of_bound (C := 1) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      apply measurable_from_prod_countable_left
      intro ω
      unfold F
      have ht : Continuous (fun θ : ℝ => θ / d * ((∑ i, (ω i : ℝ)) - n)) := by
        fun_prop
      exact ((continuous_phase.comp ht).mul
        (continuous_const (y := phase (h * ∑ i, V (ω i))))).measurable
    · exact Eventually.of_forall fun p => by simp [Function.uncurry, F, norm_phase]
  change _ = ∫ θ in -Real.pi..Real.pi,
    phase (θ / d) * markedCF μ V (θ / d) h ^ (n + 1)
  simp_rw [← hF]
  rw [intervalIntegral_integral_swap hi]
  unfold bridgeNumerator
  have hb : MeasurableSet (BGW.countBridges (n + 1)) := MeasurableSet.of_discrete
  rw [← integral_indicator hb, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_support μ (n + 1)] with ω hω
  obtain ⟨q, hq⟩ := dvd_sub (span_dvd_sum hc hne hω) hn
  have hq' : ((∑ i, (ω i : ℝ)) - n) = d * (q : ℝ) := by
    dsimp [d]
    exact_mod_cast hq
  have hm : ω ∈ BGW.countBridges (n + 1) ↔ q = 0 := by
    have hz : (∑ i, (ω i : ℤ)) - n = 0 ↔ q = 0 := by
      rw [hq, mul_eq_zero]
      simp [(latticeSpan_pos hc hne).ne']
    rw [← hz, sub_eq_zero, ← Nat.cast_sum, Nat.cast_inj]
    change (∑ i, ω i + 1 = n + 1) ↔ _
    omega
  unfold F
  rw [intervalIntegral.integral_mul_const]
  have hphase (θ : ℝ) : phase (θ / d * ((∑ i, (ω i : ℝ)) - n)) =
      Complex.exp (θ * (q : ℂ) * Complex.I) := by
    rw [hq', phase, show θ / d * (d * (q : ℝ)) = θ * q by field_simp]
    push_cast
    rfl
  simp_rw [hphase, intervalIntegral_cexp_int_mul_I]
  by_cases h0 : q = 0
  · simp [h0, hm.mpr h0]
  · simp [h0, mt hm.mp h0]

end

end SimplyGeneratedNoncrossingPartitions.MarkedFourier
