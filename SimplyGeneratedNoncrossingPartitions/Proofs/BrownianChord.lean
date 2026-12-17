/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.LongestChordLaw
public import SimplyGeneratedNoncrossingPartitions.Proofs.BinaryTrees
import SimplyGeneratedNoncrossingPartitions.Proofs.BinaryCenter
import SimplyGeneratedNoncrossingPartitions.Proofs.DissectionChord
import SimplyGeneratedNoncrossingPartitions.Proofs.LongestChordCalculus
import SimplyGeneratedNoncrossingPartitions.Proofs.StepDensity

/-! # The density of the longest chord of the Brownian triangulation -/

@[expose] public section

open Filter Topology MeasureTheory Set BGW
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SimplyGeneratedNoncrossingPartitions.BrownianChord

open BinaryTrees LongestChordLaw

/-- The average over the binary trees with `N - 1` leaves of a function of the largest side. -/
private noncomputable def average (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (∑ t ∈ BinaryTree.treesOfNumNodesEq (N - 2), f ((maxSide N t : ℝ) / N)) / (catalan (N - 2) : ℝ)

private theorem catalan_pos (n : ℕ) : (0 : ℝ) < catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  have h' := Nat.centralBinom_pos n
  exact_mod_cast Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h; omega

private theorem average_one (N : ℕ) : average (fun _ => 1) N = 1 := by
  rw [average, Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_one]
  exact div_self (catalan_pos _).ne'

private theorem integrable_step {N : ℕ} (hN : 3 ≤ N) (f : ℝ → ℝ) :
    Integrable (fun x : ℝ => f ((⌊(N : ℝ) * x⌋₊ : ℝ) / N) * stepDensity N x)
      (volume.restrict (Ioo (1 / 3 : ℝ) (1 / 2))) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (StepDensity.intervalIntegrable_mul_stepDensity hN fun a => f ((a : ℝ) / N))
  exact h.mono_set fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem integral_step_le {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∫ x in Ioo (1 / 3 : ℝ) (1 / 2), f ((⌊(N : ℝ) * x⌋₊ : ℝ) / N) * stepDensity N x ≤
      average f N := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (StepDensity.intervalIntegrable_mul_stepDensity hN fun a => f ((a : ℝ) / N))
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, f ((⌊(N : ℝ) * x⌋₊ : ℝ) / N) * stepDensity N x :=
      setIntegral_mono_set h
        (ae_of_all _ fun x => mul_nonneg (hf _) (StepDensity.stepDensity_nonneg N x))
        (Eventually.of_forall fun x (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2)) =>
          (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x ∈ Ioc (0 : ℝ) 1))
    _ ≤ average f N := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        StepDensity.integral_mul_stepDensity hN fun a => f ((a : ℝ) / N), average]
      refine div_le_div_of_nonneg_right ?_ (catalan_pos _).le
      simpa only [mul_assoc] using
        BinaryCenter.sum_strict_max_le_sum_maxSide N hN hodd (fun a => f ((a : ℝ) / N))
          fun a => hf _

private theorem tendsto_floor_div (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => (⌊(N : ℝ) * x⌋₊ : ℝ) / N) atTop (𝓝 x) := by
  simpa only [mul_comm, Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hx).comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem tendsto_odd : Tendsto (fun m : ℕ => 2 * m + 3) atTop atTop :=
  tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id

private theorem integral_density :
    ∫ x in Ioo (1 / 3 : ℝ) (1 / 2), longestChordDensity x = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  exact LongestChordCalculus.integral_longestChordDensity

private theorem integrable_density :
    Integrable longestChordDensity (volume.restrict (Ioo (1 / 3 : ℝ) (1 / 2))) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
    LongestChordCalculus.intervalIntegrable_longestChordDensity).mono_set Ioo_subset_Ioc_self

private theorem integral_density_le (F : ℝ →ᵇ ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∫ x in Ioo (1 / 3 : ℝ) (1 / 2), F x * longestChordDensity x ≤
      ∫ x, F x ∂(longestChordLaw 2 : Measure ℝ) := by
  have hN (m : ℕ) : 3 ≤ 2 * m + 3 := by omega
  have hodd (m : ℕ) : Odd (2 * m + 3) := ⟨m + 1, by omega⟩
  have h1 := LongestChordCalculus.tendsto_integral_mul_of_integral_le_one
    (μ := volume.restrict (Ioo (1 / 3 : ℝ) (1 / 2)))
    (gN := fun m => stepDensity (2 * m + 3)) (g := longestChordDensity)
    (fN := fun m x => F ((⌊((2 * m + 3 : ℕ) : ℝ) * x⌋₊ : ℝ) / (2 * m + 3 : ℕ))) (f := F)
    (M := ‖F‖) (fun _ => StepDensity.stepDensity_nonneg _)
    (fun _ => StepDensity.measurable_stepDensity _)
    (fun m => by simpa using integrable_step (hN m) fun _ => 1)
    (fun m => by
      simpa [average_one] using
        integral_step_le (hN m) (hodd m) (fun _ => 1) fun _ => zero_le_one)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
      rw [LongestChordCalculus.longestChordDensity_eq_innerIntegral hx]
      exact (StepDensity.tendsto_stepDensity hx.1 hx.2).comp tendsto_odd)
    integral_density (norm_nonneg F)
    (fun m => F.continuous.measurable.comp
      ((measurable_from_top.comp
        (Nat.measurable_floor.comp (measurable_const.mul measurable_id))).div_const _))
    (fun m x => F.norm_coe_le_norm _)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
      (F.continuous.tendsto x).comp
        ((tendsto_floor_div x (by linarith [hx.1])).comp tendsto_odd))
  have h2 : Tendsto (fun m => average F (2 * m + 3)) atTop _ :=
    (DissectionChord.tendsto_binaryDissection_longestChord F).comp tendsto_odd
  exact le_of_tendsto_of_tendsto' h1 h2
    fun m => integral_step_le (hN m) (hodd m) F hF

/-- The longest chord of the Brownian triangulation has density `longestChordDensity` on
`[1/3, 1/2]`. -/
theorem integral_longestChordLaw_two (F : ℝ →ᵇ ℝ) :
    ∫ x, F x ∂(longestChordLaw 2 : Measure ℝ) =
      ∫ x in Icc (1 / 3 : ℝ) (1 / 2), F x * longestChordDensity x := by
  rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  have hFi : Integrable (fun x => F x * longestChordDensity x)
      (volume.restrict (Ioo (1 / 3 : ℝ) (1 / 2))) :=
    integrable_density.bdd_mul F.continuous.aestronglyMeasurable
      (ae_of_all _ F.norm_coe_le_norm)
  have hFl : Integrable F (longestChordLaw 2 : Measure ℝ) := F.integrable _
  let c : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ ‖F‖
  have habs (x : ℝ) := abs_le.1 (F.norm_coe_le_norm x)
  have h1 := integral_density_le (c + F)
    fun x => by simpa [c] using by linarith [(habs x).1]
  have h2 := integral_density_le (c - F)
    fun x => by simpa [c] using (habs x).2
  simp only [c, BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_sub,
    Pi.add_apply, Pi.sub_apply, BoundedContinuousFunction.const_apply, add_mul, sub_mul] at h1 h2
  rw [integral_add (integrable_density.const_mul _) hFi, integral_add (integrable_const _) hFl,
    integral_const_mul, integral_density, integral_const, probReal_univ, one_smul] at h1
  rw [integral_sub (integrable_density.const_mul _) hFi, integral_sub (integrable_const _) hFl,
    integral_const_mul, integral_density, integral_const, probReal_univ, one_smul] at h2
  linarith

end SimplyGeneratedNoncrossingPartitions.BrownianChord
