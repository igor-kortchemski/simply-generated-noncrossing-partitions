/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Proofs.BinaryTrees
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The limit of the step density of the largest branch -/

@[expose] public section

namespace SimplyGeneratedNoncrossingPartitions.StepDensity

open Filter Finset MeasureTheory Real
open SimplyGeneratedNoncrossingPartitions.BinaryTrees
open scoped BigOperators Topology

/-- The step density is nonnegative. -/
lemma stepDensity_nonneg (N : ℕ) (x : ℝ) : 0 ≤ stepDensity N x := by
  unfold stepDensity
  split_ifs
  · positivity
  · exact le_rfl

/-- The step density is a measurable function. -/
lemma measurable_stepDensity (N : ℕ) : Measurable (stepDensity N) := by
  let F : ℕ → ℝ := fun a =>
    if 2 * a < N then
      (N : ℝ) ^ 2 / catalan (N - 2) *
        ∑ b ∈ Finset.range a with 0 < b ∧ N < 2 * a + b,
          (tripleCount a b (N - a - b) : ℝ)
    else 0
  have hF : Measurable F := measurable_of_countable F
  have hfloor : Measurable fun x : ℝ => ⌊(N : ℝ) * x⌋₊ :=
    (measurable_const.mul measurable_id).nat_floor
  exact hF.comp hfloor

private lemma catalan_eq_stirling_ratio {n : ℕ} (hn : n ≠ 0) :
    (catalan n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) / (4 : ℝ) ^ n =
      Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 *
        ((n : ℝ) / (n + 1)) := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcat : (catalan n : ℝ) = (Nat.centralBinom n : ℝ) / (n + 1) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast (by simpa [mul_comm] using succ_mul_catalan_eq_centralBinom n)
  have hcb : (Nat.centralBinom n : ℝ) =
      (Nat.factorial (2 * n) : ℝ) / (Nat.factorial n : ℝ) ^ 2 := by
    apply (eq_div_iff (by positivity)).mpr
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    have h' : Nat.centralBinom n * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using h
    exact_mod_cast (by simpa [pow_two, mul_assoc] using h')
  have hsqrt : √(2 * (2 * (n : ℝ)) : ℝ) = 2 * √n := by
    rw [show 2 * (2 * (n : ℝ)) = (2 : ℝ) ^ 2 * n by ring,
      Real.sqrt_mul (sq_nonneg 2)]
    rw [Real.sqrt_sq (by norm_num)]
  have hexp : (2 * (n : ℝ) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
    rw [show 2 * (n : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring, mul_pow]
    congr 1
    rw [pow_mul]
    norm_num
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) * √n = (n : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnreal]
    norm_num
  rw [hcat, hcb]
  simp only [Stirling.stirlingSeq, Nat.cast_mul, Nat.cast_ofNat]
  rw [hsqrt, hexp]
  field_simp
  ring_nf
  rw [hrpow]
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) * 2)]
  ring

/-- The normalized Catalan numbers converge to the inverse square root of pi. -/
lemma catalan_asymptotic :
    Tendsto (fun n : ℕ =>
      (catalan n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) / (4 : ℝ) ^ n)
      atTop (𝓝 (1 / √π)) := by
  have hS := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hS2 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n)) atTop (𝓝 (√π)) :=
    hS.comp (tendsto_id.const_mul_atTop' two_pos)
  have hlim := (hS2.div (hS.pow 2) (pow_ne_zero 2 (by positivity : √π ≠ 0))).mul
    (tendsto_natCast_div_add_atTop (1 : ℝ))
  have hval : √π / (√π) ^ 2 * 1 = 1 / √π := by
    field_simp
  rw [hval] at hlim
  apply Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (catalan_eq_stirling_ratio hn).symm

/-- The shifted normalized Catalan numbers have the same limit. -/
lemma catalan_pred_asymptotic :
    Tendsto (fun r : ℕ =>
      (catalan (r - 1) : ℝ) * (r : ℝ) ^ (3 / 2 : ℝ) / (4 : ℝ) ^ (r - 1))
      atTop (𝓝 (1 / √π)) := by
  have hfrac : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    have hinv := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
    simp only [inv_one] at hinv
    apply Tendsto.congr' ?_ hinv
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
  have hpow := hfrac.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at hpow
  have hlim := catalan_asymptotic.mul hpow
  simp only [mul_one] at hlim
  rw [← tendsto_add_atTop_iff_nat 1]
  apply Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [Real.div_rpow (by positivity) (by positivity)]
  field_simp

/-- The shifted Catalan numbers have a uniform polynomial-exponential upper bound. -/
lemma exists_catalan_pred_bound :
    ∃ K : ℝ, ∀ r : ℕ, 1 ≤ r →
      (catalan (r - 1) : ℝ) ≤ K * (4 : ℝ) ^ (r - 1) / (r : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨K, hK⟩ := bddAbove_def.mp catalan_pred_asymptotic.bddAbove_range
  refine ⟨K, fun r hr => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrpow : (0 : ℝ) < (r : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hrpos _
  have h4 : (0 : ℝ) < (4 : ℝ) ^ (r - 1) := pow_pos (by norm_num) _
  have hKr := hK _ ⟨r, rfl⟩
  calc
    (catalan (r - 1) : ℝ) =
        ((catalan (r - 1) : ℝ) * (r : ℝ) ^ (3 / 2 : ℝ) / (4 : ℝ) ^ (r - 1)) *
          ((4 : ℝ) ^ (r - 1) / (r : ℝ) ^ (3 / 2 : ℝ)) := by
      field_simp
    _ ≤ K * (4 : ℝ) ^ (r - 1) / (r : ℝ) ^ (3 / 2 : ℝ) := by
      simpa [div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_right hKr (div_nonneg h4.le hrpow.le)

private lemma floor_mul_eq_of_mem_Ioo {N a : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Ioo ((a : ℝ) / N) (((a + 1 : ℕ) : ℝ) / N)) :
    ⌊(N : ℝ) * x⌋₊ = a := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 ≤ x := by
    have hleft : 0 ≤ (a : ℝ) / N := by positivity
    exact hleft.trans hx.1.le
  apply (Nat.floor_eq_iff (mul_nonneg hNreal.le hx0)).mpr
  constructor
  · have h := (div_lt_iff₀ hNreal).mp hx.1
    nlinarith
  · have h := (lt_div_iff₀ hNreal).mp hx.2
    push_cast at h
    nlinarith

private lemma mul_stepDensity_congr_cell {N a : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    Set.EqOn (fun _ : ℝ => f a * stepDensity N ((a : ℝ) / N))
      (fun x => f ⌊(N : ℝ) * x⌋₊ * stepDensity N x)
      (Set.uIoo ((a : ℝ) / N) (((a + 1 : ℕ) : ℝ) / N)) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : (a : ℝ) / N ≤ ((a + 1 : ℕ) : ℝ) / N := by
    gcongr
    exact_mod_cast Nat.le_succ a
  rw [Set.uIoo_of_le hle]
  intro x hx
  have hfloor := floor_mul_eq_of_mem_Ioo hN hx
  have hNa : (N : ℝ) * ((a : ℝ) / N) = a := by field_simp
  have hfloorA : ⌊(N : ℝ) * ((a : ℝ) / N)⌋₊ = a := by simp [hNa]
  simp only [stepDensity, hfloor, hfloorA]

private lemma intervalIntegrable_mul_stepDensity_cell {N a : ℕ} (hN : 0 < N)
    (f : ℕ → ℝ) :
    IntervalIntegrable (fun x : ℝ => f ⌊(N : ℝ) * x⌋₊ * stepDensity N x)
      volume ((a : ℝ) / N) (((a + 1 : ℕ) : ℝ) / N) := by
  exact intervalIntegrable_const.congr_uIoo (mul_stepDensity_congr_cell (a := a) hN f)

/-- Multiplication by a finite-index weight preserves interval integrability of the density. -/
lemma intervalIntegrable_mul_stepDensity {N : ℕ} (hN : 3 ≤ N) (f : ℕ → ℝ) :
    IntervalIntegrable (fun x : ℝ => f ⌊(N : ℝ) * x⌋₊ * stepDensity N x)
      volume 0 1 := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  simpa [hNreal.ne'] using
    (IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ) / N)
      (fun a _ => intervalIntegrable_mul_stepDensity_cell (a := a) hNpos f :
        ∀ a < N, IntervalIntegrable
          (fun x : ℝ => f ⌊(N : ℝ) * x⌋₊ * stepDensity N x)
          volume ((a : ℝ) / N) (((a + 1 : ℕ) : ℝ) / N)))

private lemma integral_mul_stepDensity_cell {N a : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    (∫ x in (a : ℝ) / N..(((a + 1 : ℕ) : ℝ) / N),
        f ⌊(N : ℝ) * x⌋₊ * stepDensity N x) =
      if 2 * a < N then
        f a * ((N : ℝ) *
          (∑ b ∈ Finset.range a with 0 < b ∧ N < 2 * a + b,
            (tripleCount a b (N - a - b) : ℝ)) / catalan (N - 2))
      else 0 := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  rw [intervalIntegral.integral_congr_uIoo (mul_stepDensity_congr_cell (a := a) hN f).symm]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  have hNa : (N : ℝ) * ((a : ℝ) / N) = a := by field_simp
  have hfloorA : ⌊(N : ℝ) * ((a : ℝ) / N)⌋₊ = a := by simp [hNa]
  rw [stepDensity]
  simp only [hfloorA]
  split_ifs with ha
  · have hlen : (((a + 1 : ℕ) : ℝ) / N) - (a : ℝ) / N = 1 / N := by
      push_cast
      ring
    rw [hlen]
    field_simp
  · ring

/-- Integrating the weighted step density gives its finite sum over strict-maximum indices. -/
lemma integral_mul_stepDensity {N : ℕ} (hN : 3 ≤ N) (f : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1, f ⌊(N : ℝ) * x⌋₊ * stepDensity N x) =
      (∑ a ∈ Finset.range N with 2 * a < N, f a * ((N : ℝ) *
        ∑ b ∈ Finset.range a with 0 < b ∧ N < 2 * a + b,
          (tripleCount a b (N - a - b) : ℝ))) / catalan (N - 2) := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hpartition' :
      (∑ a ∈ Finset.range N, ∫ x in (a : ℝ) / N..(((a + 1 : ℕ) : ℝ) / N),
        f ⌊(N : ℝ) * x⌋₊ * stepDensity N x) =
        ∫ x in (0 : ℝ)..1, f ⌊(N : ℝ) * x⌋₊ * stepDensity N x := by
    simpa [hNreal.ne'] using
      (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ => (k : ℝ) / N) (n := N)
        (f := fun x : ℝ => f ⌊(N : ℝ) * x⌋₊ * stepDensity N x) (μ := volume)
        (fun a _ => intervalIntegrable_mul_stepDensity_cell (a := a) hNpos f))
  rw [← hpartition', Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_mul_stepDensity_cell (a := a) hNpos]
  split_ifs <;> ring


private lemma tendsto_floor_mul_div (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => (⌊(N : ℝ) * t⌋₊ : ℝ) / N) atTop (𝓝 t) := by
  have h := (tendsto_nat_floor_mul_div_atTop ht).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun N : ℕ => (⌊t * (N : ℝ)⌋₊ : ℝ) / N) atTop (𝓝 t) at h
  simpa [mul_comm] using h

private noncomputable def scaledCell (N a b : ℕ) : ℝ :=
  if 2 * a < N ∧ 0 < b ∧ b < a ∧ N < 2 * a + b then
    (N : ℝ) ^ 3 / catalan (N - 2) * (tripleCount a b (N - a - b) : ℝ)
  else 0

private lemma scaledCell_congr_cell {N a b : ℕ} (hN : 0 < N) :
    Set.EqOn (fun _ : ℝ => scaledCell N a b) (fun y => scaledCell N a ⌊(N : ℝ) * y⌋₊)
      (Set.uIoo ((b : ℝ) / N) (((b + 1 : ℕ) : ℝ) / N)) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : (b : ℝ) / N ≤ ((b + 1 : ℕ) : ℝ) / N := by
    gcongr
    exact_mod_cast Nat.le_succ b
  rw [Set.uIoo_of_le hle]
  intro y hy
  dsimp only
  rw [floor_mul_eq_of_mem_Ioo hN hy]

private lemma intervalIntegrable_scaledCell_cell {N a b : ℕ} (hN : 0 < N) :
    IntervalIntegrable (fun y => scaledCell N a ⌊(N : ℝ) * y⌋₊)
      volume ((b : ℝ) / N) (((b + 1 : ℕ) : ℝ) / N) := by
  exact intervalIntegrable_const.congr_uIoo (scaledCell_congr_cell hN)

private lemma integral_scaledCell_cell {N a b : ℕ} (hN : 0 < N) :
    (∫ y in (b : ℝ) / N..(((b + 1 : ℕ) : ℝ) / N),
      scaledCell N a ⌊(N : ℝ) * y⌋₊) = (1 / N) * scaledCell N a b := by
  rw [intervalIntegral.integral_congr_uIoo (scaledCell_congr_cell hN).symm]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  congr 1
  push_cast
  ring

private lemma stepDensity_eq_integral_scaledCell {N : ℕ} (hN : 0 < N) (x : ℝ) :
    stepDensity N x =
      ∫ y in (0 : ℝ)..1, scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊ := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  let a := ⌊(N : ℝ) * x⌋₊
  have hpartition :
      (∑ b ∈ Finset.range N, ∫ y in (b : ℝ) / N..(((b + 1 : ℕ) : ℝ) / N),
        scaledCell N a ⌊(N : ℝ) * y⌋₊) =
          ∫ y in (0 : ℝ)..1, scaledCell N a ⌊(N : ℝ) * y⌋₊ := by
    simpa [hNreal.ne'] using
      (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ => (k : ℝ) / N) (n := N)
        (f := fun y => scaledCell N a ⌊(N : ℝ) * y⌋₊) (μ := volume)
        (fun b _ => intervalIntegrable_scaledCell_cell (a := a) (b := b) hN))
  rw [← hpartition]
  simp_rw [integral_scaledCell_cell hN]
  by_cases ha : 2 * a < N
  · have hfilter :
        (Finset.range N).filter (fun b => 0 < b ∧ b < a ∧ N < 2 * a + b) =
          (Finset.range a).filter (fun b => 0 < b ∧ N < 2 * a + b) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [scaledCell, ha, true_and]
    simp only [stepDensity]
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, hfilter]
    rw [Finset.mul_sum]
    field_simp
    simp only [a, ha, ↓reduceIte]
  · simp only [scaledCell, ha, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp only [stepDensity]
    simp only [a, ha, ↓reduceIte]



private noncomputable def catalanRatio (r : ℕ) : ℝ :=
  (catalan (r - 1) : ℝ) * (r : ℝ) ^ (3 / 2 : ℝ) / (4 : ℝ) ^ (r - 1)

private lemma tendsto_catalanRatio :
    Tendsto catalanRatio atTop (𝓝 (1 / √π)) := catalan_pred_asymptotic

private lemma catalanRatio_pos {r : ℕ} (hr : 1 ≤ r) : 0 < catalanRatio r := by
  have hc : 0 < catalan (r - 1) := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have h := succ_mul_catalan_eq_centralBinom (r - 1)
    rw [hzero, mul_zero] at h
    exact Nat.centralBinom_ne_zero (r - 1) h.symm
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [catalanRatio]
  have hc' : (0 : ℝ) < catalan (r - 1) := by exact_mod_cast hc
  positivity

private lemma catalan_eq_ratio {r : ℕ} (hr : 1 ≤ r) :
    (catalan (r - 1) : ℝ) = catalanRatio r * (4 : ℝ) ^ (r - 1) /
      (r : ℝ) ^ (3 / 2 : ℝ) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [catalanRatio]
  field_simp

private lemma scaledCell_eq_ratio {N a b : ℕ}
    (h : 2 * a < N ∧ 0 < b ∧ b < a ∧ N < 2 * a + b) :
    scaledCell N a b =
      (1 / 4) * (catalanRatio a * catalanRatio b * catalanRatio (N - a - b) /
        catalanRatio (N - 1)) *
        ((N : ℝ) ^ 3 * ((N - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) /
          ((a : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) *
            ((N - a - b : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hc : 1 ≤ N - a - b := by omega
  have hN : 3 ≤ N := by omega
  have habc : a + b + (N - a - b) = N := by omega
  have hCa := catalan_eq_ratio ha
  have hCb := catalan_eq_ratio hb
  have hCc := catalan_eq_ratio hc
  have hCN : (catalan (N - 2) : ℝ) = catalanRatio (N - 1) * (4 : ℝ) ^ (N - 2) /
      ((N - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    convert catalan_eq_ratio (show 1 ≤ N - 1 by omega) using 1
  have h4 : (4 : ℝ) ^ (a - 1) * (4 : ℝ) ^ (b - 1) * (4 : ℝ) ^ (N - a - b - 1) =
      (1 / 4) * (4 : ℝ) ^ (N - 2) := by
    calc
      _ = (4 : ℝ) ^ ((a - 1) + (b - 1) + (N - a - b - 1)) := by rw [pow_add, pow_add]
      _ = (4 : ℝ) ^ (N - 3) := by congr 1; omega
      _ = (1 / 4) * (4 : ℝ) ^ (N - 2) := by
        rw [show N - 2 = (N - 3) + 1 by omega, pow_succ]
        ring
  have hRa := catalanRatio_pos ha
  have hRb := catalanRatio_pos hb
  have hRc := catalanRatio_pos hc
  have hRN := catalanRatio_pos (show 1 ≤ N - 1 by omega)
  have hpa : (0 : ℝ) < (a : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < a by omega)) _
  have hpb : (0 : ℝ) < (b : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < b by omega)) _
  have hpc : (0 : ℝ) < ((N - a - b : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N - a - b by omega)) _
  simp only [scaledCell, h, and_true, ite_true]
  rw [tripleCount]
  push_cast
  rw [hCa, hCb, hCc, hCN]
  field_simp [hRa.ne', hRb.ne', hRc.ne', hRN.ne', hpa.ne', hpb.ne', hpc.ne']
  ring_nf at h4 ⊢
  linear_combination (((N - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * 4) * h4



private lemma tendsto_scaledCell {x y : ℝ} (hx : 1 / 3 < x) (hx' : x < 1 / 2)
    (hy : 1 - 2 * x < y) (hy' : y < x) :
    Tendsto (fun N : ℕ => scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊) atTop
      (𝓝 ((1 / (4 * π)) * x ^ (-3 / 2 : ℝ) *
        (y * (1 - x - y)) ^ (-3 / 2 : ℝ))) := by
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hzpos : 0 < 1 - x - y := by linarith
  let a : ℕ → ℕ := fun N => ⌊(N : ℝ) * x⌋₊
  let b : ℕ → ℕ := fun N => ⌊(N : ℝ) * y⌋₊
  let c : ℕ → ℕ := fun N => N - a N - b N
  let ar : ℕ → ℝ := fun N => (a N : ℝ) / N
  let br : ℕ → ℝ := fun N => (b N : ℝ) / N
  let cr : ℕ → ℝ := fun N => (c N : ℝ) / N
  have har : Tendsto ar atTop (𝓝 x) := tendsto_floor_mul_div x hxpos.le
  have hbr : Tendsto br atTop (𝓝 y) := tendsto_floor_mul_div y hypos.le
  have hcr : Tendsto cr atTop (𝓝 (1 - x - y)) := by
    have hev : ∀ᶠ N in atTop, ar N + br N < 1 :=
      (har.add hbr).eventually (Iio_mem_nhds (by linarith : x + y < 1))
    have hdiff := ((tendsto_const_nhds (x := (1 : ℝ))).sub har).sub hbr
    apply Tendsto.congr' ?_ hdiff
    filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hab : a N + b N < N := by
      have hsum : (a N : ℝ) + b N < N := by
        dsimp [ar, br] at hN
        rw [← add_div] at hN
        have h := (div_lt_iff₀ hNpos).mp hN
        nlinarith
      exact_mod_cast hsum
    dsimp [cr, c]
    rw [Nat.sub_sub, Nat.cast_sub (by omega : a N + b N ≤ N)]
    dsimp [ar, br]
    push_cast
    field_simp
    ring
  have hRa : Tendsto (fun N => catalanRatio (a N)) atTop (𝓝 (1 / √π)) := by
    apply tendsto_catalanRatio.comp
    simpa [a, mul_comm] using tendsto_nat_floor_mul_atTop x hxpos
  have hRb : Tendsto (fun N => catalanRatio (b N)) atTop (𝓝 (1 / √π)) := by
    apply tendsto_catalanRatio.comp
    simpa [b, mul_comm] using tendsto_nat_floor_mul_atTop y hypos
  have hcTop : Tendsto c atTop atTop := by
    apply tendsto_atTop.2
    intro m
    have hev : ∀ᶠ N in atTop, (1 - x - y) / 2 < cr N :=
      hcr.eventually (Ioi_mem_nhds (by linarith : (1 - x - y) / 2 < 1 - x - y))
    obtain ⟨M, hM⟩ := exists_nat_ge ((m : ℝ) / ((1 - x - y) / 2))
    filter_upwards [hev, eventually_ge_atTop (max M 1)] with N hN hNm
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNz : (1 - x - y) / 2 * N < (c N : ℝ) := by
      dsimp [cr] at hN
      exact (lt_div_iff₀ hNpos).mp hN
    have hcm : (m : ℝ) ≤ c N := by
      have hz : 0 < (1 - x - y) / 2 := by positivity
      have hMreal : (m : ℝ) ≤ (1 - x - y) / 2 * M := by
        have h := (div_le_iff₀ hz).mp hM
        nlinarith
      have hMN : (M : ℝ) ≤ N := by exact_mod_cast (le_max_left M 1).trans hNm
      exact (hMreal.trans (mul_le_mul_of_nonneg_left hMN hz.le)).trans hNz.le
    exact_mod_cast hcm
  have hRc : Tendsto (fun N => catalanRatio (c N)) atTop (𝓝 (1 / √π)) :=
    tendsto_catalanRatio.comp hcTop
  have hpredTop : Tendsto (fun N : ℕ => N - 1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro m
    exact ⟨m + 1, fun N hN => by omega⟩
  have hRN : Tendsto (fun N => catalanRatio (N - 1)) atTop (𝓝 (1 / √π)) :=
    tendsto_catalanRatio.comp hpredTop
  have hnr : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have hone := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [sub_zero] at hone
    apply Tendsto.congr' ?_ hone
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    field_simp
  have hnrpow := hnr.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)
  have harpow := har.rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hxpos.ne')
  have hbrpow := hbr.rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hypos.ne')
  have hcrpow := hcr.rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hzpos.ne')
  simp only [Real.one_rpow] at hnrpow
  have hdim := ((hnrpow.mul harpow).mul hbrpow).mul hcrpow
  have hratios := ((hRa.mul hRb).mul hRc).div hRN (by positivity)
  have hlim := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hratios).mul hdim
  have hvalue : (1 / 4) * ((1 / √π) * (1 / √π) * (1 / √π) / (1 / √π)) *
      (1 * x ^ (-3 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) *
        (1 - x - y) ^ (-3 / 2 : ℝ)) =
      (1 / (4 * π)) * x ^ (-3 / 2 : ℝ) *
        (y * (1 - x - y)) ^ (-3 / 2 : ℝ) := by
    rw [Real.mul_rpow hypos.le hzpos.le]
    have hpi : √π ≠ 0 := by positivity
    have hsq : (√π) ^ 2 = π := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith
  rw [hvalue] at hlim
  have hq : ∀ᶠ N in atTop,
      2 * a N < N ∧ 0 < b N ∧ b N < a N ∧ N < 2 * a N + b N := by
    have hq2 : ∀ᶠ N in atTop, 2 * a N < N := by
      have he := har.eventually (Iio_mem_nhds (by linarith : x < 1 / 2))
      filter_upwards [he, eventually_ge_atTop 1] with N hN hN1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hreal : 2 * (a N : ℝ) < N := by
        have h := (div_lt_iff₀ hNpos).mp (by simpa [ar] using hN)
        nlinarith
      exact_mod_cast hreal
    have hq0 : ∀ᶠ N in atTop, 0 < b N := by
      have he := hbr.eventually (Ioi_mem_nhds (by linarith : 0 < y))
      filter_upwards [he, eventually_ge_atTop 1] with N hN hN1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hreal : 0 < (b N : ℝ) := by
        have h := mul_pos (show 0 < br N by simpa [br] using hN) hNpos
        dsimp [br] at h
        rwa [div_mul_cancel₀ _ hNpos.ne'] at h
      exact_mod_cast hreal
    have hqb : ∀ᶠ N in atTop, b N < a N := by
      have he := (hbr.sub har).eventually (Iio_mem_nhds (by linarith : y - x < 0))
      filter_upwards [he, eventually_ge_atTop 1] with N hN hN1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hreal : (b N : ℝ) < a N := by
        dsimp [ar, br] at hN
        exact (div_lt_div_iff_of_pos_right hNpos).mp (by nlinarith)
      exact_mod_cast hreal
    have hqlarge : ∀ᶠ N in atTop, N < 2 * a N + b N := by
      have he := ((tendsto_const_nhds.mul har).add hbr).eventually
        (Ioi_mem_nhds (by linarith : 1 < 2 * x + y))
      filter_upwards [he, eventually_ge_atTop 1] with N hN hN1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have heq : 2 * ar N + br N = (2 * (a N : ℝ) + b N) / N := by
        dsimp [ar, br]
        ring
      rw [heq] at hN
      have hreal := (lt_div_iff₀ hNpos).mp hN
      exact_mod_cast (show (N : ℝ) < 2 * (a N : ℝ) + b N by simpa using hreal)
    filter_upwards [hq2, hq0, hqb, hqlarge] with N h2 h0 hba hlarge
    exact ⟨h2, h0, hba, hlarge⟩
  apply Tendsto.congr' ?_ hlim
  filter_upwards [hq, hcTop.eventually_ge_atTop 1, eventually_ge_atTop 3] with N hqN hcN hN3
  have habc : a N + b N + c N = N := by dsimp [c]; omega
  rw [scaledCell_eq_ratio hqN]
  congr 1
  dsimp [ar, br, cr, c]
  rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNp : (0 : ℝ) < N ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hpaN : (0 : ℝ) < (a N : ℝ) ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast (show 0 < a N by omega)
  have hpbN : (0 : ℝ) < (b N : ℝ) ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast (show 0 < b N by omega)
  have hpcN : (0 : ℝ) < (c N : ℝ) ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast (show 0 < c N by omega)
  have hN2 : (N ^ (3 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 3 := by
    calc
      _ = (N : ℝ) ^ ((3 / 2 : ℝ) * 2) :=
        (Real.rpow_mul_natCast hNpos.le (3 / 2 : ℝ) 2).symm
      _ = (N : ℝ) ^ (3 : ℝ) := by norm_num
      _ = (N : ℝ) ^ 3 := Real.rpow_natCast _ _
  have hneg (t : ℝ) (ht : 0 ≤ t) : t ^ (-3 / 2 : ℝ) = (t ^ (3 / 2 : ℝ))⁻¹ := by
    convert Real.rpow_neg ht (3 / 2 : ℝ) using 1
    congr 1
    ring
  rw [hneg _ (Nat.cast_nonneg (a N)), hneg _ (Nat.cast_nonneg (b N)),
    hneg _ (Nat.cast_nonneg (N - a N - b N)), hneg _ hNpos.le]
  field_simp [hNp.ne', hpaN.ne', hpbN.ne', hpcN.ne']
  rw [hN2]



private lemma scaledCell_eventually_bounded {x : ℝ} (hx : 1 / 3 < x) (hx' : x < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ y : ℝ,
      ‖scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊‖ ≤ B := by
  have hxpos : 0 < x := by linarith
  have hlpos : 0 < 1 - 2 * x := by linarith
  obtain ⟨K, hK⟩ := exists_catalan_pred_bound
  have hKR (r : ℕ) (hr : 1 ≤ r) : catalanRatio r ≤ K := by
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hrpow : (0 : ℝ) < (r : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hrpos _
    rw [catalanRatio, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) _)]
    exact (le_div_iff₀ hrpow).mp (hK r hr)
  have hK0 : 0 ≤ K := by
    have h1 := hKR 1 le_rfl
    have hp := catalanRatio_pos (r := 1) le_rfl
    linarith
  let L : ℝ := 1 / √π
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hpredTop : Tendsto (fun N : ℕ => N - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact eventually_ge_atTop (m + 1) |>.mono fun N hN => by omega
  have hRN : Tendsto (fun N => catalanRatio (N - 1)) atTop (𝓝 L) := by
    exact tendsto_catalanRatio.comp hpredTop
  have hRNlow : ∀ᶠ N in atTop, L / 2 ≤ catalanRatio (N - 1) := by
    filter_upwards [hRN.eventually (Ioi_mem_nhds (by linarith : L / 2 < L)),
      eventually_ge_atTop 2] with N hN _
    exact hN.le
  let m : ℝ := min (x / 2) (1 - 2 * x)
  have hmpos : 0 < m := by dsimp [m]; positivity
  let B : ℝ := (1 / 4) * (K * K * K / (L / 2)) * m ^ (-9 / 2 : ℝ)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB0, ?_⟩
  have har : Tendsto (fun N : ℕ => (⌊(N : ℝ) * x⌋₊ : ℝ) / N) atTop (𝓝 x) :=
    tendsto_floor_mul_div x hxpos.le
  filter_upwards [hRNlow, har.eventually (Ioi_mem_nhds (by linarith : x / 2 < x)),
    eventually_ge_atTop 3] with N hRN_N har_N hN3
  intro y
  let a : ℕ := ⌊(N : ℝ) * x⌋₊
  let b : ℕ := ⌊(N : ℝ) * y⌋₊
  let c : ℕ := N - a - b
  let ar : ℝ := (a : ℝ) / N
  let br : ℝ := (b : ℝ) / N
  let cr : ℝ := (c : ℝ) / N
  let nr : ℝ := ((N - 1 : ℕ) : ℝ) / N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change ‖scaledCell N a b‖ ≤ B
  by_cases hq : 2 * a < N ∧ 0 < b ∧ b < a ∧ N < 2 * a + b
  · have ha : 1 ≤ a := by omega
    have hb : 1 ≤ b := by omega
    have hc : 1 ≤ c := by dsimp [c]; omega
    have habc : a + b + c = N := by omega
    have hRNpos : 0 < catalanRatio (N - 1) := catalanRatio_pos (by omega)
    have hratio : catalanRatio a * catalanRatio b * catalanRatio c / catalanRatio (N - 1) ≤
        K * K * K / (L / 2) := by
      calc
        _ ≤ K * K * K / catalanRatio (N - 1) := by
          apply (div_le_div_iff_of_pos_right hRNpos).mpr
          have hab : catalanRatio a * catalanRatio b ≤ K * K := by
            calc
              _ ≤ K * catalanRatio b := mul_le_mul_of_nonneg_right (hKR a ha)
                (catalanRatio_pos hb).le
              _ ≤ K * K := mul_le_mul_of_nonneg_left (hKR b hb) hK0
          calc
            _ ≤ K * K * catalanRatio c := mul_le_mul_of_nonneg_right hab
              (catalanRatio_pos hc).le
            _ ≤ K * K * K := mul_le_mul_of_nonneg_left (hKR c hc) (mul_nonneg hK0 hK0)
        _ ≤ K * K * K / (L / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hRN_N
    have har_m : m ≤ ar := by
      exact (min_le_left _ _).trans har_N.le
    have hbr_m : m ≤ br := by
      have hblow : N - 2 * a < b := by omega
      have hbreal : ((N - 2 * a : ℕ) : ℝ) < b := by exact_mod_cast hblow
      rw [Nat.cast_sub hq.1.le] at hbreal
      push_cast at hbreal
      have hal : (a : ℝ) ≤ (N : ℝ) * x := by
        apply Nat.floor_le
        positivity
      have hbr : 1 - 2 * x < br := by
        dsimp [br]
        apply (lt_div_iff₀ hNpos).mpr
        nlinarith
      exact (min_le_right _ _).trans hbr.le
    have hcr_m : m ≤ cr := by
      have hclow : N - 2 * a < c := by omega
      have hcreal : ((N - 2 * a : ℕ) : ℝ) < c := by exact_mod_cast hclow
      rw [Nat.cast_sub hq.1.le] at hcreal
      push_cast at hcreal
      have hal : (a : ℝ) ≤ (N : ℝ) * x := by
        apply Nat.floor_le
        positivity
      have hcr : 1 - 2 * x < cr := by
        dsimp [cr]
        apply (lt_div_iff₀ hNpos).mpr
        nlinarith
      exact (min_le_right _ _).trans hcr.le
    have harp : ar ^ (-3 / 2 : ℝ) ≤ m ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hmpos har_m (by norm_num)
    have hbrp : br ^ (-3 / 2 : ℝ) ≤ m ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hmpos hbr_m (by norm_num)
    have hcrp : cr ^ (-3 / 2 : ℝ) ≤ m ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hmpos hcr_m (by norm_num)
    have hprod : ar ^ (-3 / 2 : ℝ) * br ^ (-3 / 2 : ℝ) * cr ^ (-3 / 2 : ℝ) ≤
        m ^ (-9 / 2 : ℝ) := by
      calc
        _ ≤ m ^ (-3 / 2 : ℝ) * m ^ (-3 / 2 : ℝ) * m ^ (-3 / 2 : ℝ) := by
          gcongr
        _ = (m ^ (-3 / 2 : ℝ)) ^ 3 := by ring
        _ = m ^ ((-3 / 2 : ℝ) * 3) := (Real.rpow_mul_natCast hmpos.le _ 3).symm
        _ = m ^ (-9 / 2 : ℝ) := by norm_num
    have hnr0 : 0 ≤ nr := by dsimp [nr]; positivity
    have hnr1 : nr ≤ 1 := by
      dsimp [nr]
      rw [div_le_one hNpos]
      exact_mod_cast Nat.sub_le N 1
    have hnrp : nr ^ (3 / 2 : ℝ) ≤ 1 := by
      calc
        _ ≤ (1 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hnr0 hnr1 (by norm_num)
        _ = 1 := Real.one_rpow _
    have hdim : nr ^ (3 / 2 : ℝ) * ar ^ (-3 / 2 : ℝ) * br ^ (-3 / 2 : ℝ) *
        cr ^ (-3 / 2 : ℝ) ≤ m ^ (-9 / 2 : ℝ) := by
      have hprod0 : 0 ≤ ar ^ (-3 / 2 : ℝ) * br ^ (-3 / 2 : ℝ) * cr ^ (-3 / 2 : ℝ) := by
        positivity
      calc
        _ ≤ 1 * (ar ^ (-3 / 2 : ℝ) * br ^ (-3 / 2 : ℝ) * cr ^ (-3 / 2 : ℝ)) := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hnrp hprod0
        _ = ar ^ (-3 / 2 : ℝ) * br ^ (-3 / 2 : ℝ) * cr ^ (-3 / 2 : ℝ) := one_mul _
        _ ≤ m ^ (-9 / 2 : ℝ) := hprod
    have hD :
        (N : ℝ) ^ 3 * ((N - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) /
          ((a : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) * (c : ℝ) ^ (3 / 2 : ℝ)) =
          nr ^ (3 / 2 : ℝ) * ar ^ (-3 / 2 : ℝ) * br ^ (-3 / 2 : ℝ) *
            cr ^ (-3 / 2 : ℝ) := by
      dsimp [nr, ar, br, cr]
      rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity)
        (by positivity), Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity)]
      have hNp : (0 : ℝ) < N ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
      have hpa : (0 : ℝ) < (a : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < a by omega)) _
      have hpb : (0 : ℝ) < (b : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < b by omega)) _
      have hpc : (0 : ℝ) < (c : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < c by omega)) _
      have hN2 : (N ^ (3 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 3 := by
        calc
          _ = (N : ℝ) ^ ((3 / 2 : ℝ) * 2) := (Real.rpow_mul_natCast hNpos.le _ 2).symm
          _ = (N : ℝ) ^ (3 : ℝ) := by norm_num
          _ = (N : ℝ) ^ 3 := Real.rpow_natCast _ _
      have hneg (t : ℝ) (ht : 0 ≤ t) : t ^ (-3 / 2 : ℝ) = (t ^ (3 / 2 : ℝ))⁻¹ := by
        convert Real.rpow_neg ht (3 / 2 : ℝ) using 1
        congr 1
        ring
      rw [hneg _ (Nat.cast_nonneg a), hneg _ (Nat.cast_nonneg b),
        hneg _ (Nat.cast_nonneg c), hneg _ hNpos.le]
      field_simp [hNp.ne', hpa.ne', hpb.ne', hpc.ne']
      rw [hN2]
      ring
    have hnonneg : 0 ≤ scaledCell N a b := by
      simp only [scaledCell]
      split_ifs
      positivity
    rw [Real.norm_of_nonneg hnonneg, scaledCell_eq_ratio hq, hD]
    calc
      _ ≤ (1 / 4) * (K * K * K / (L / 2)) *
          (nr ^ (3 / 2 : ℝ) * ar ^ (-3 / 2 : ℝ) * br ^ (-3 / 2 : ℝ) *
            cr ^ (-3 / 2 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hratio
          (show 0 ≤ (1 / 4) * (nr ^ (3 / 2 : ℝ) * ar ^ (-3 / 2 : ℝ) *
            br ^ (-3 / 2 : ℝ) * cr ^ (-3 / 2 : ℝ)) by positivity)
        convert hmul using 1 <;> ring
      _ ≤ (1 / 4) * (K * K * K / (L / 2)) * m ^ (-9 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hdim (by positivity)
      _ = B := rfl
  · have hzero : scaledCell N a b = 0 := by simp [scaledCell, hq]
    rw [hzero, norm_zero]
    dsimp [B]
    positivity

private lemma measurable_scaledCell (N a : ℕ) :
    Measurable (fun y : ℝ => scaledCell N a ⌊(N : ℝ) * y⌋₊) := by
  let F : ℕ → ℝ := fun b => scaledCell N a b
  have hF : Measurable F := measurable_of_countable F
  exact hF.comp ((measurable_const.mul measurable_id).nat_floor)



private lemma scaledCell_eq_zero_of_not_mem {N : ℕ} {x y : ℝ} (hN : 0 < N)
    (hy : y ≤ 1 - 2 * x ∨ x ≤ y) :
    scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊ = 0 := by
  simp only [scaledCell, ite_eq_right_iff]
  intro hq
  rcases hy with hy | hy
  · have hypos : 0 < y := by
      have hfloor : 1 ≤ (N : ℝ) * y := Nat.floor_pos.mp hq.2.1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      nlinarith
    have hxpos : 0 < x := by
      have hfloor : 1 ≤ (N : ℝ) * x := Nat.floor_pos.mp (by omega)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      nlinarith
    have ha : (⌊(N : ℝ) * x⌋₊ : ℝ) ≤ (N : ℝ) * x := by
      apply Nat.floor_le
      positivity
    have hb : (⌊(N : ℝ) * y⌋₊ : ℝ) ≤ (N : ℝ) * y := by
      apply Nat.floor_le
      positivity
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
    have hlarge : (N : ℝ) < 2 * ⌊(N : ℝ) * x⌋₊ + ⌊(N : ℝ) * y⌋₊ := by
      exact_mod_cast hq.2.2.2
    nlinarith
  · have hfloor : ⌊(N : ℝ) * x⌋₊ ≤ ⌊(N : ℝ) * y⌋₊ := by
      apply Nat.floor_le_floor
      exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg N)
    omega

private noncomputable def limitCell (x y : ℝ) : ℝ :=
  if 1 - 2 * x < y ∧ y < x then
    (1 / (4 * π)) * x ^ (-3 / 2 : ℝ) * (y * (1 - x - y)) ^ (-3 / 2 : ℝ)
  else 0

private lemma tendsto_limit_integral {x : ℝ} (hx : 1 / 3 < x) (hx' : x < 1 / 2) :
    Tendsto (fun N : ℕ => ∫ y : ℝ, scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)
      atTop (𝓝 (∫ y : ℝ, limitCell x y)) := by
  obtain ⟨B, hB0, hbound⟩ := scaledCell_eventually_bounded hx hx'
  let bound : ℝ → ℝ := Set.indicator (Set.Ioc (1 - 2 * x) x) (fun _ => B)
  have hbound_int : Integrable bound := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp)
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact Eventually.of_forall fun N => (measurable_scaledCell N _).aestronglyMeasurable
  · filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
    filter_upwards with y
    by_cases hy : y ∈ Set.Ioc (1 - 2 * x) x
    · simpa [bound, hy] using hN y
    · have hzero : scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊ = 0 := by
        apply scaledCell_eq_zero_of_not_mem (by omega)
        by_cases hl : 1 - 2 * x < y
        · exact Or.inr (le_of_not_gt (fun hyx => hy ⟨hl, hyx.le⟩))
        · exact Or.inl (le_of_not_gt hl)
      simp [bound, hy, hzero]
  · exact hbound_int
  · filter_upwards [volume.ae_ne (1 - 2 * x), volume.ae_ne x] with y hyl hyx
    by_cases hy : 1 - 2 * x < y ∧ y < x
    · simpa [limitCell, hy] using tendsto_scaledCell hx hx' hy.1 hy.2
    · have hzero : ∀ N : ℕ, 0 < N →
          scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊ = 0 := by
        intro N hN
        apply scaledCell_eq_zero_of_not_mem hN
        rw [not_and_or, not_lt, not_lt] at hy
        exact hy
      have hlimzero : limitCell x y = 0 := by simp [limitCell, hy]
      rw [hlimzero]
      apply Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
      filter_upwards with N
      by_cases hN : N = 0
      · subst N
        simp [scaledCell]
      · exact (hzero N (Nat.pos_of_ne_zero hN)).symm

private lemma integral_limitCell {x : ℝ} (hx : 1 / 3 < x) :
    (∫ y : ℝ, limitCell x y) =
      ∫ y in (1 - 2 * x)..x, (1 / (4 * π)) * x ^ (-3 / 2 : ℝ) *
        (y * (1 - x - y)) ^ (-3 / 2 : ℝ) := by
  have hsupp : Function.support (limitCell x) ⊆ Set.Ioc (1 - 2 * x) x := by
    intro y hy
    by_cases h : 1 - 2 * x < y ∧ y < x
    · exact ⟨h.1, h.2.le⟩
    · simp [limitCell, h] at hy
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_le (show 1 - 2 * x ≤ x by linarith)]
  intro y hy
  simp [limitCell, hy.1, hy.2]

private lemma scaledCell_integral_eq_interval {x : ℝ} (hx' : x < 1 / 2)
    {N : ℕ} (hN : 0 < N) :
    (∫ y : ℝ, scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊) =
      ∫ y in (0 : ℝ)..1, scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊ := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  intro y hy
  have hl : 1 - 2 * x < y := by
    by_contra h
    have hz := scaledCell_eq_zero_of_not_mem hN (Or.inl (not_lt.mp h))
    exact hy hz
  have hyx : y < x := by
    by_contra h
    have hz := scaledCell_eq_zero_of_not_mem hN (Or.inr (not_lt.mp h))
    exact hy hz
  constructor <;> linarith

/-- The step density converges to its explicit integral density on the central interval. -/
lemma tendsto_stepDensity {x : ℝ} (hx : 1 / 3 < x) (hx' : x < 1 / 2) :
    Tendsto (fun N : ℕ => stepDensity N x) atTop
      (𝓝 ((1 / (4 * π)) * x ^ (-3 / 2 : ℝ) *
        ∫ y in (1 - 2 * x)..x, (y * (1 - x - y)) ^ (-3 / 2 : ℝ))) := by
  have h := tendsto_limit_integral hx hx'
  rw [integral_limitCell hx] at h
  have hfactor : (1 / (4 * π)) * x ^ (-3 / 2 : ℝ) *
      (∫ y in (1 - 2 * x)..x, (y * (1 - x - y)) ^ (-3 / 2 : ℝ)) =
      ∫ y in (1 - 2 * x)..x, (1 / (4 * π)) * x ^ (-3 / 2 : ℝ) *
        (y * (1 - x - y)) ^ (-3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul]
  rw [hfactor]
  apply Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  calc
    _ = ∫ y in (0 : ℝ)..1, scaledCell N ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊ :=
      scaledCell_integral_eq_interval hx' (by omega)
    _ = stepDensity N x := (stepDensity_eq_integral_scaledCell (by omega) x).symm


end SimplyGeneratedNoncrossingPartitions.StepDensity
