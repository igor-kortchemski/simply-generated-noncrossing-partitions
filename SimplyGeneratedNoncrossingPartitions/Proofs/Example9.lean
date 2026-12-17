/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The parameter and law attached to the weights of a set of block sizes (Example 9)

For a set `A` of block sizes, the parameter attached to the weights `w_A` is the root `ξ_A` of the
defining equation, and the attached probability law is `π_A`. The cases of the positive multiples
of `m` and of the odd integers are treated explicitly.
-/


open Filter Topology Set
open scoped NNReal ENNReal

public section

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions

namespace Example9

private def balance (A : Set ℕ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, A.indicator (fun i : ℕ => ((i : ℝ) - 1) * x ^ i) i

private theorem exists_two_le_mem (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A)
    (hA1 : A ≠ {1}) : ∃ a ∈ A, 2 ≤ a := by
  by_contra h
  push Not at h
  have hi1 : ∀ i ∈ A, i = 1 := by
    intro i hi
    have hi0 : i ≠ 0 := by rintro rfl; exact hA0 hi
    have := h i hi
    omega
  obtain ⟨j, hj⟩ := hA
  apply hA1
  ext i
  simp only [Set.mem_singleton_iff]
  constructor
  · exact hi1 i
  · intro hi
    subst i
    rwa [← hi1 j hj]

private theorem summable_weighted_of_lt_one (A : Set ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : Summable (A.indicator fun i : ℕ => (i : ℝ) * x ^ i) := by
  apply Summable.indicator _ A
  simpa using (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖x‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hx0])).summable

private theorem summable_power_of_lt_one (A : Set ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : Summable (A.indicator fun i : ℕ => x ^ i) :=
  (summable_geometric_of_norm_lt_one
    (show ‖x‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hx0])).indicator A

private theorem summable_power_of_isConstrainedParameter (A : Set ℕ) (hA0 : 0 ∉ A)
    {x : ℝ} (hx : IsConstrainedParameter A x) :
    Summable (A.indicator fun i : ℕ => x ^ i) := by
  apply Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hx.2.1
  · by_cases hi : i ∈ A <;> simp [hi, pow_nonneg hx.1.le]
  · by_cases hi : i ∈ A
    · have hi0 : 1 ≤ i := by
        by_contra h
        have hiz : i = 0 := by omega
        subst i
        exact hA0 hi
      simp only [Set.indicator_of_mem hi]
      simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hi0 : (1 : ℝ) ≤ i)
        (pow_nonneg hx.1.le i)
    · simp [Set.indicator_of_notMem hi]

private theorem finite_of_isConstrainedParameter_of_one_le (A : Set ℕ) (hA0 : 0 ∉ A) {x : ℝ}
    (hx : IsConstrainedParameter A x) (hx1 : 1 ≤ x) : A.Finite := by
  have hs : Summable (fun _ : A => (1 : ℝ)) := by
    apply Summable.of_nonneg_of_le
      (f := fun i : A => (i : ℝ) * x ^ (i : ℕ)) (fun _ => zero_le_one) (fun i => ?_)
    · exact summable_subtype_iff_indicator.mpr hx.2.1
    · have hi : 1 ≤ (i : ℕ) := by
        by_contra h
        have hiz : (i : ℕ) = 0 := by omega
        have hi0 : (0 : ℕ) ∈ A := hiz ▸ i.property
        exact (hA0 hi0).elim
      have hxp : (1 : ℝ) ≤ x ^ (i : ℕ) := one_le_pow₀ hx1
      calc
        (1 : ℝ) ≤ x ^ (i : ℕ) := hxp
        _ ≤ (i : ℝ) * x ^ (i : ℕ) := by
          nth_rewrite 1 [← one_mul (x ^ (i : ℕ))]
          gcongr
          exact_mod_cast hi
  have : Finite A := Finite.of_summable_const zero_lt_one hs
  exact Set.toFinite A

/-- A constrained parameter for an infinite support is smaller than one. -/
theorem isConstrainedParameter_lt_one_of_infinite (A : Set ℕ) (hA0 : 0 ∉ A) {x : ℝ}
    (hA : A.Infinite) (hx : IsConstrainedParameter A x) : x < 1 := by
  by_contra h
  exact hA (finite_of_isConstrainedParameter_of_one_le A hA0 hx (le_of_not_gt h))

private theorem balance_eq (A : Set ℕ) (hA0 : 0 ∉ A) {x : ℝ}
    (hx : IsConstrainedParameter A x) : balance A x = 1 := by
  have h0 := summable_power_of_isConstrainedParameter A hA0 hx
  have hd := hx.2.1.tsum_sub h0
  have heq : balance A x =
      (∑' i : ℕ, A.indicator (fun i : ℕ => (i : ℝ) * x ^ i) i) -
        ∑' i : ℕ, A.indicator (fun i : ℕ => x ^ i) i := by
    rw [← hd]
    apply tsum_congr
    intro i
    by_cases hi : i ∈ A <;> simp [hi, sub_mul]
  rw [heq]
  linarith [hx.2.2]

private theorem isConstrainedParameter_of_balance_eq (A : Set ℕ) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (hb : balance A x = 1) : IsConstrainedParameter A x := by
  have h1 := summable_weighted_of_lt_one A hx0.le hx1
  have h0 := summable_power_of_lt_one A hx0.le hx1
  refine ⟨hx0, h1, ?_⟩
  have hd := h1.tsum_sub h0
  have heq : balance A x =
      (∑' i : ℕ, A.indicator (fun i : ℕ => (i : ℝ) * x ^ i) i) -
        ∑' i : ℕ, A.indicator (fun i : ℕ => x ^ i) i := by
    rw [← hd]
    apply tsum_congr
    intro i
    by_cases hi : i ∈ A <;> simp [hi, sub_mul]
  rw [hb] at heq
  linarith

private theorem balance_nonneg (A : Set ℕ) (hA0 : 0 ∉ A) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ A.indicator (fun i : ℕ => ((i : ℝ) - 1) * x ^ i) i := by
  by_cases hi : i ∈ A
  · have hi1 : 1 ≤ i := by
      by_contra h
      have : i = 0 := by omega
      subst i
      exact hA0 hi
    simp only [Set.indicator_of_mem hi]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hi1)) (pow_nonneg hx _)
  · simp [Set.indicator_of_notMem hi]

private theorem balance_zero (A : Set ℕ) (hA0 : 0 ∉ A) : balance A 0 = 0 := by
  rw [balance]
  calc
    _ = ∑' _ : ℕ, (0 : ℝ) := by
      apply tsum_congr
      intro i
      by_cases hi : i ∈ A
      · have hi0 : i ≠ 0 := by rintro rfl; exact hA0 hi
        simp [Set.indicator_of_mem hi, zero_pow hi0]
      · simp [Set.indicator_of_notMem hi]
    _ = 0 := tsum_zero

private theorem continuousOn_balance (A : Set ℕ) (hA0 : 0 ∉ A) {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable (A.indicator fun i : ℕ => (i : ℝ) * r ^ i)) :
    ContinuousOn (balance A) (Icc 0 r) := by
  refine continuousOn_tsum (u := A.indicator fun i : ℕ => (i : ℝ) * r ^ i) ?_ hs ?_
  · intro i
    by_cases hi : i ∈ A
    · simp only [Set.indicator_of_mem hi]
      fun_prop
    · simp only [Set.indicator_of_notMem hi]
      exact continuousOn_const
  · intro i x hx
    by_cases hi : i ∈ A
    · have hi1 : 1 ≤ i := by
        by_contra h
        have : i = 0 := by omega
        subst i
        exact hA0 hi
      simp only [Set.indicator_of_mem hi, Real.norm_eq_abs, abs_of_nonneg (by
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hi1)) (pow_nonneg hx.1 _) :
          0 ≤ ((i : ℝ) - 1) * x ^ i)]
      have hc : (0 : ℝ) ≤ (i : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hi1)
      calc
        ((i : ℝ) - 1) * x ^ i ≤ ((i : ℝ) - 1) * r ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 i) hc
        _ ≤ (i : ℝ) * r ^ i :=
          mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (pow_nonneg hr i)
    · simp only [Set.indicator_of_notMem hi, norm_zero]
      exact le_rfl

private theorem exists_balance_eq_one_of_finite (A : Set ℕ) (hA : A.Nonempty)
    (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) (hfin : A.Finite) :
    ∃ x ∈ Ioc (0 : ℝ) 1, balance A x = 1 := by
  obtain ⟨a, ha, ha2⟩ := exists_two_le_mem A hA hA0 hA1
  have hs' : Summable (A.indicator fun i : ℕ => (i : ℝ) * (1 : ℝ) ^ i) := by
    apply summable_subtype_iff_indicator.mp
    simpa [Function.comp_def] using hfin.summable (fun i : ℕ => (i : ℝ))
  have hc := continuousOn_balance A hA0 zero_le_one hs'
  have hle : 1 ≤ balance A 1 := by
    rw [balance]
    have hsum : Summable (A.indicator fun i : ℕ => ((i : ℝ) - 1) * (1 : ℝ) ^ i) := by
      apply summable_subtype_iff_indicator.mp
      exact hfin.summable _
    have hterm := hsum.le_tsum a (fun i _ => balance_nonneg A hA0 zero_le_one i)
    simp only [Set.indicator_of_mem ha, one_pow, mul_one] at hterm
    have ha2' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    simp only [one_pow, mul_one]
    exact le_trans (by linarith) hterm
  have hmem : (1 : ℝ) ∈ Icc (balance A 0) (balance A 1) := by
    rw [balance_zero A hA0]
    exact ⟨zero_le_one, hle⟩
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc zero_le_one hc hmem
  refine ⟨x, ⟨?_, hx.2⟩, hxeq⟩
  by_contra hx0
  have : x = 0 := le_antisymm (le_of_not_gt hx0) hx.1
  subst x
  rw [balance_zero A hA0] at hxeq
  norm_num at hxeq

private theorem exists_balance_eq_one_of_infinite (A : Set ℕ) (hA0 : 0 ∉ A)
    (hinf : A.Infinite) : ∃ x ∈ Ioo (0 : ℝ) 1, balance A x = 1 := by
  obtain ⟨a, ha, hanot⟩ := hinf.exists_notMem_finset {0, 1}
  obtain ⟨b, hb, hbnot⟩ := hinf.exists_notMem_finset {0, 1, a}
  have ha1 : 2 ≤ a := by
    by_contra h
    exact hanot (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have hb1 : 2 ≤ b := by
    by_contra h
    exact hbnot (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have hab : a ≠ b := by
    intro h
    exact hbnot (by simp [h])
  let H : ℝ → ℝ := fun x => ((a : ℝ) - 1) * x ^ a + ((b : ℝ) - 1) * x ^ b
  have hHcont : ContinuousAt H 1 := by
    fun_prop
  have hH1 : 1 < H 1 := by
    simp only [H, one_pow, mul_one]
    have ha2' : (2 : ℝ) ≤ a := by exact_mod_cast ha1
    have hb2' : (2 : ℝ) ≤ b := by exact_mod_cast hb1
    have ha' : (1 : ℝ) ≤ (a : ℝ) - 1 := by linarith
    have hb' : (1 : ℝ) ≤ (b : ℝ) - 1 := by linarith
    linarith
  have hcont : ∀ᶠ x in 𝓝[<] (1 : ℝ), 1 < H x :=
    (hHcont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hH1)
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 ∧ 1 < H x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      hcont] with x hx1 hx0 hxH
    exact ⟨hx0, hx1, hxH⟩
  obtain ⟨r, hr0, hr1, hrH⟩ := hev.exists
  have hs := summable_weighted_of_lt_one A hr0.le hr1
  have hg : Summable (A.indicator fun i : ℕ => ((i : ℝ) - 1) * r ^ i) := by
    apply Summable.of_nonneg_of_le (fun i => balance_nonneg A hA0 hr0.le i) _ hs
    intro i
    by_cases hi : i ∈ A
    · simp only [Set.indicator_of_mem hi]
      gcongr
      exact sub_le_self _ (by norm_num)
    · simp [Set.indicator_of_notMem hi]
  have hle : H r ≤ balance A r := by
    rw [balance]
    have hsum := sum_le_hasSum {a, b} (f := A.indicator fun i : ℕ => ((i : ℝ) - 1) * r ^ i)
      (fun i _ => balance_nonneg A hA0 hr0.le i) hg.hasSum
    simpa [H, Set.indicator_of_mem, ha, hb, hab, hab.symm, Finset.sum_pair hab] using hsum
  have hc := continuousOn_balance A hA0 hr0.le hs
  have hmem : (1 : ℝ) ∈ Icc (balance A 0) (balance A r) := by
    rw [balance_zero A hA0]
    exact ⟨zero_le_one, le_trans (le_of_lt hrH) hle⟩
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hr0.le hc hmem
  refine ⟨x, ⟨?_, lt_of_le_of_lt hx.2 hr1⟩, hxeq⟩
  by_contra hx0
  have : x = 0 := le_antisymm (le_of_not_gt hx0) hx.1
  subst x
  rw [balance_zero A hA0] at hxeq
  norm_num at hxeq

private theorem balance_strict_of_lt (A : Set ℕ) (hA0 : 0 ∉ A) (hA1 : A ≠ {1})
    (hA : A.Nonempty) {x y : ℝ} (hx : IsConstrainedParameter A x)
    (hy : IsConstrainedParameter A y) (hxy : x < y) : balance A x < balance A y := by
  obtain ⟨a, ha, ha2⟩ := exists_two_le_mem A hA hA0 hA1
  have hx0 := summable_power_of_isConstrainedParameter A hA0 hx
  have hy0 := summable_power_of_isConstrainedParameter A hA0 hy
  have hxb : Summable (A.indicator fun i : ℕ => ((i : ℝ) - 1) * x ^ i) := by
    have h := hx.2.1.sub hx0
    convert h using 1
    ext i
    by_cases hi : i ∈ A <;> simp [hi, sub_mul]
  have hyb : Summable (A.indicator fun i : ℕ => ((i : ℝ) - 1) * y ^ i) := by
    have h := hy.2.1.sub hy0
    convert h using 1
    ext i
    by_cases hi : i ∈ A <;> simp [hi, sub_mul]
  refine Summable.tsum_lt_tsum (i := a) ?_ ?_ hxb hyb
  · intro i
    by_cases hi : i ∈ A
    · have hi1 : 1 ≤ i := by
        by_contra h
        have : i = 0 := by omega
        subst i
        exact hA0 hi
      simp only [Set.indicator_of_mem hi]
      have hc : (0 : ℝ) ≤ (i : ℝ) - 1 := by
        have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy.le i) hc
    · simp [Set.indicator_of_notMem hi]
  · simp only [Set.indicator_of_mem ha]
    have hp : x ^ a < y ^ a := pow_lt_pow_left₀ hxy hx.1.le (by omega)
    have hc : (0 : ℝ) < (a : ℝ) - 1 := by
      have ha2' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
      linarith
    exact mul_lt_mul_of_pos_left hp hc

/-- The constrained parameter exists and is unique for every admissible support. -/
theorem constrainedParameter_existsUnique (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A)
    (hA1 : A ≠ {1}) : ∃! x : ℝ, IsConstrainedParameter A x := by
  by_cases hfin : A.Finite
  · obtain ⟨x, hxmem, hxbal⟩ := exists_balance_eq_one_of_finite A hA hA0 hA1 hfin
    have hx : IsConstrainedParameter A x := by
      by_cases hx1 : x < 1
      · exact isConstrainedParameter_of_balance_eq A hxmem.1 hx1 hxbal
      · have hxeq : x = 1 := le_antisymm hxmem.2 (le_of_not_gt hx1)
        subst x
        have h1 : Summable (A.indicator fun i : ℕ => (i : ℝ) * (1 : ℝ) ^ i) := by
          apply summable_subtype_iff_indicator.mp
          simpa [Function.comp_def] using hfin.summable (fun i : ℕ => (i : ℝ))
        have h0 : Summable (A.indicator fun i : ℕ => (1 : ℝ) ^ i) := by
          apply summable_subtype_iff_indicator.mp
          simpa [Function.comp_def] using hfin.summable (fun _ : ℕ => (1 : ℝ))
        refine ⟨zero_lt_one, h1, ?_⟩
        have hd := h1.tsum_sub h0
        have heq : balance A 1 =
            (∑' i : ℕ, A.indicator (fun i : ℕ => (i : ℝ) * (1 : ℝ) ^ i) i) -
              ∑' i : ℕ, A.indicator (fun i : ℕ => (1 : ℝ) ^ i) i := by
          rw [← hd]
          apply tsum_congr
          intro i
          by_cases hi : i ∈ A <;> simp [hi]
        rw [hxbal] at heq
        linarith
    refine ⟨x, hx, fun y hy => ?_⟩
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have hlt := balance_strict_of_lt A hA0 hA1 hA hx hy hxy
      rw [balance_eq A hA0 hx, balance_eq A hA0 hy] at hlt
      exact (lt_irrefl 1 hlt).elim
    · exact hxy.symm
    · have hlt := balance_strict_of_lt A hA0 hA1 hA hy hx hxy
      rw [balance_eq A hA0 hy, balance_eq A hA0 hx] at hlt
      exact (lt_irrefl 1 hlt).elim
  · obtain ⟨x, hxmem, hxbal⟩ := exists_balance_eq_one_of_infinite A hA0 hfin
    have hx := isConstrainedParameter_of_balance_eq A hxmem.1 hxmem.2 hxbal
    refine ⟨x, hx, fun y hy => ?_⟩
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have hlt := balance_strict_of_lt A hA0 hA1 hA hx hy hxy
      rw [balance_eq A hA0 hx, balance_eq A hA0 hy] at hlt
      exact (lt_irrefl 1 hlt).elim
    · exact hxy.symm
    · have hlt := balance_strict_of_lt A hA0 hA1 hA hy hx hxy
      rw [balance_eq A hA0 hy, balance_eq A hA0 hx] at hlt
      exact (lt_irrefl 1 hlt).elim


private theorem multiples_infinite (m : ℕ) (hm : 1 ≤ m) :
    {k : ℕ | 1 ≤ k ∧ m ∣ k}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => m * (n + 1))
  · intro a b hab
    have := Nat.mul_left_cancel (by omega : 0 < m) hab
    omega
  · intro n
    exact ⟨by exact Nat.mul_pos (by omega) (by omega), ⟨n + 1, rfl⟩⟩

private theorem multiples_outside (m : ℕ) (_hm : 1 ≤ m) (f : ℕ → ℝ) :
    ∀ k ∉ Set.range (fun n : ℕ => m * (n + 1)),
      {k : ℕ | 1 ≤ k ∧ m ∣ k}.indicator f k = 0 := by
  intro k hk
  by_cases hkm : k ∈ {k : ℕ | 1 ≤ k ∧ m ∣ k}
  · exfalso
    obtain ⟨n, rfl⟩ := hkm.2
    have hn : 1 ≤ n := by
      by_contra h
      have : n = 0 := by omega
      subst n
      simp at hkm
    apply hk
    refine ⟨n - 1, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hn]
  · exact Set.indicator_of_notMem hkm f

private theorem multiples_power_hasSum (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    HasSum ({k : ℕ | 1 ≤ k ∧ m ∣ k}.indicator fun k : ℕ => x ^ k)
      (x ^ m * (1 - x ^ m)⁻¹) := by
  have hxm0 : 0 ≤ x ^ m := (pow_pos hx0 m).le
  have hxm1 : x ^ m < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hnorm : ‖x ^ m‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hxm0]
  have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (x ^ m)
  have hs : HasSum (fun n : ℕ => x ^ (m * (n + 1))) (x ^ m * (1 - x ^ m)⁻¹) := by
    convert hg using 1
    funext n
    calc
      x ^ (m * (n + 1)) = x ^ (m + m * n) := by ring_nf
      _ = x ^ m * (x ^ m) ^ n := by rw [pow_add, pow_mul]
  rw [← Function.Injective.hasSum_iff (f := {k : ℕ | 1 ≤ k ∧ m ∣ k}.indicator
      (fun k : ℕ => x ^ k)) (g := fun n : ℕ => m * (n + 1)) (by
        intro a b hab
        have := Nat.mul_left_cancel (by omega : 0 < m) hab
        omega) (multiples_outside m hm _)]
  convert hs using 1
  ext n
  rw [Function.comp_apply, Set.indicator_of_mem]
  exact ⟨by exact Nat.mul_pos (by omega) (by omega), ⟨n + 1, rfl⟩⟩

private theorem multiples_weighted_hasSum (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    HasSum ({k : ℕ | 1 ≤ k ∧ m ∣ k}.indicator fun k : ℕ => (k : ℝ) * x ^ k)
      ((m : ℝ) * x ^ m / (1 - x ^ m) ^ 2) := by
  have hxm0 : 0 ≤ x ^ m := (pow_pos hx0 m).le
  have hxm1 : x ^ m < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hnorm : ‖x ^ m‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hxm0]
  have hw := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (x ^ m)
  have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (x ^ m)
  have hs : HasSum (fun n : ℕ => (m * (n + 1) : ℕ) * x ^ (m * (n + 1)))
      ((m : ℝ) * x ^ m / (1 - x ^ m) ^ 2) := by
    have hadd := (hw.add hg).mul_left (m : ℝ)
    convert hadd using 1
    · ext n
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [pow_mul]
      ring
    · have hne : 1 - x ^ m ≠ 0 := sub_ne_zero.mpr hxm1.ne'
      field_simp [hne]
      ring
  rw [← Function.Injective.hasSum_iff (f := {k : ℕ | 1 ≤ k ∧ m ∣ k}.indicator
      (fun k : ℕ => (k : ℝ) * x ^ k)) (g := fun n : ℕ => m * (n + 1)) (by
        intro a b hab
        have := Nat.mul_left_cancel (by omega : 0 < m) hab
        omega) (multiples_outside m hm _)]
  convert hs using 1
  ext n
  rw [Function.comp_apply, Set.indicator_of_mem]
  exact ⟨by exact Nat.mul_pos (by omega) (by omega), ⟨n + 1, rfl⟩⟩

private theorem multiples_parameter_value (m : ℕ) (hm : 1 ≤ m) {x : ℝ}
    (hx : IsConstrainedParameter {k : ℕ | 1 ≤ k ∧ m ∣ k} x) :
    x ^ m = 1 / (1 + m : ℝ) := by
  have hxi : x < 1 := isConstrainedParameter_lt_one_of_infinite _
    (by simp) (multiples_infinite m hm) hx
  have hp := (multiples_power_hasSum m hm hx.1 hxi).tsum_eq
  have hw := (multiples_weighted_hasSum m hm hx.1 hxi).tsum_eq
  have heq := hx.2.2
  rw [hp, hw] at heq
  have hxm1 : x ^ m < 1 := pow_lt_one₀ hx.1.le hxi (by omega)
  have hne : 1 - x ^ m ≠ 0 := sub_ne_zero.mpr hxm1.ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp [hne] at heq
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [eq_div_iff (by positivity : (1 + m : ℝ) ≠ 0)]
  nlinarith [heq]

/-- The constrained-law formula for the positive multiples of `m`. -/
theorem example9_multiples_proof (m : ℕ) (hm : 1 ≤ m) (ξ : ℝ)
    (hξ : IsConstrainedParameter {k | 1 ≤ k ∧ m ∣ k} ξ) (k : ℕ) :
    constrainedLaw {k | 1 ≤ k ∧ m ∣ k} ξ k =
      if m ∣ k then (m : ℝ) / (1 + m : ℝ) ^ (1 + (k : ℝ) / m) else 0 := by
  have hξ1 : ξ < 1 := isConstrainedParameter_lt_one_of_infinite _
    (by simp) (multiples_infinite m hm) hξ
  have hpow := (multiples_power_hasSum m hm hξ.1 hξ1).tsum_eq
  have hval := multiples_parameter_value m hm hξ
  have hxm1 : ξ ^ m < 1 := pow_lt_one₀ hξ.1.le hξ1 (by omega)
  have hne : 1 - ξ ^ m ≠ 0 := sub_ne_zero.mpr hxm1.ne'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hden : 1 + ∑' i : ℕ, {k : ℕ | 1 ≤ k ∧ m ∣ k}.indicator
      (fun i : ℕ => ξ ^ i) i = (1 + m : ℝ) / m := by
    rw [hpow, hval]
    field_simp [ne_of_gt hmpos]
    ring
  by_cases hk : m ∣ k
  · have hkm : k ∈ ({0} ∪ {k : ℕ | 1 ≤ k ∧ m ∣ k} : Set ℕ) := by
      by_cases hk0 : k = 0
      · exact Or.inl (by simp [hk0])
      · exact Or.inr ⟨by omega, hk⟩
    rw [constrainedLaw, Set.indicator_of_mem hkm, hden]
    simp only [hk, ↓reduceIte]
    obtain ⟨n, rfl⟩ := hk
    have hmn : ((m * n : ℕ) : ℝ) / m = n := by
      rw [Nat.cast_mul]
      field_simp
    have hexp : (1 : ℝ) + ((m * n : ℕ) : ℝ) / m = 1 + n := by rw [hmn]
    rw [hexp, Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_natCast]
    rw [pow_mul, hval, one_div]
    field_simp [ne_of_gt hmpos, (by positivity : (1 + m : ℝ) ≠ 0),
      pow_ne_zero n (by positivity : (1 + m : ℝ) ≠ 0)]
    rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity : (1 + m : ℝ) ≠ 0), one_pow]
  · have hkm : k ∉ ({0} ∪ {k : ℕ | 1 ≤ k ∧ m ∣ k} : Set ℕ) := by
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or]
      exact ⟨fun hk0 => hk (hk0 ▸ dvd_zero m), fun h => hk h.2⟩
    rw [constrainedLaw, Set.indicator_of_notMem hkm]
    simp only [hk, ↓reduceIte]


private theorem odd_infinite : {k : ℕ | Odd k}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1)
  · intro a b hab
    dsimp only at hab
    omega
  · intro n
    exact odd_iff_exists_bit1.mpr ⟨n, rfl⟩

private theorem odd_outside (f : ℕ → ℝ) :
    ∀ k ∉ Set.range (fun n : ℕ => 2 * n + 1), {k : ℕ | Odd k}.indicator f k = 0 := by
  intro k hk
  by_cases hko : Odd k
  · exfalso
    obtain ⟨n, rfl⟩ := odd_iff_exists_bit1.mp hko
    exact hk ⟨n, rfl⟩
  · exact Set.indicator_of_notMem (s := {k : ℕ | Odd k}) hko f

private theorem odd_power_hasSum {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum ({k : ℕ | Odd k}.indicator fun k : ℕ => x ^ k) (x * (1 - x ^ 2)⁻¹) := by
  have hx20 : 0 ≤ x ^ 2 := (pow_pos hx0 2).le
  have hx21 : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hnorm : ‖x ^ 2‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx20]
  have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left x
  have hs : HasSum (fun n : ℕ => x ^ (2 * n + 1)) (x * (1 - x ^ 2)⁻¹) := by
    convert hg using 1
    funext n
    rw [pow_succ, pow_mul]
    ring
  rw [← Function.Injective.hasSum_iff (f := {k : ℕ | Odd k}.indicator
      (fun k : ℕ => x ^ k)) (g := fun n : ℕ => 2 * n + 1) (by
        intro a b hab
        dsimp only at hab
        omega) (odd_outside _)]
  convert hs using 1
  ext n
  rw [Function.comp_apply, Set.indicator_of_mem]
  exact odd_iff_exists_bit1.mpr ⟨n, rfl⟩

private theorem odd_weighted_hasSum {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum ({k : ℕ | Odd k}.indicator fun k : ℕ => (k : ℝ) * x ^ k)
      (x * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) := by
  have hx20 : 0 ≤ x ^ 2 := (pow_pos hx0 2).le
  have hx21 : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hnorm : ‖x ^ 2‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx20]
  have hw := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (2 * x)
  have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left x
  have hs : HasSum (fun n : ℕ => (2 * n + 1 : ℕ) * x ^ (2 * n + 1))
      (x * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) := by
    have hadd := hw.add hg
    convert hadd using 1
    · funext n
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      rw [pow_succ, pow_mul]
      ring
    · have hne : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hx21.ne'
      field_simp [hne]
      ring
  rw [← Function.Injective.hasSum_iff (f := {k : ℕ | Odd k}.indicator
      (fun k : ℕ => (k : ℝ) * x ^ k)) (g := fun n : ℕ => 2 * n + 1) (by
        intro a b hab
        dsimp only at hab
        omega) (odd_outside _)]
  convert hs using 1
  ext n
  rw [Function.comp_apply, Set.indicator_of_mem]
  exact odd_iff_exists_bit1.mpr ⟨n, rfl⟩

private theorem odd_lt_one {x : ℝ} (hx : IsConstrainedParameter {k : ℕ | Odd k} x) :
    x < 1 :=
  isConstrainedParameter_lt_one_of_infinite _ (by simp) odd_infinite hx

private theorem odd_parameter_polynomial {x : ℝ}
    (hx : IsConstrainedParameter {k : ℕ | Odd k} x) :
    1 - 2 * x ^ 2 - 2 * x ^ 3 + x ^ 4 = 0 := by
  have hxi := odd_lt_one hx
  have hp := (odd_power_hasSum hx.1 hxi).tsum_eq
  have hw := (odd_weighted_hasSum hx.1 hxi).tsum_eq
  have heq := hx.2.2
  rw [hp, hw] at heq
  have hx21 : x ^ 2 < 1 := pow_lt_one₀ hx.1.le hxi (by omega)
  have hne : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hx21.ne'
  field_simp [hne] at heq
  nlinarith [heq]

private theorem odd_isConstrainedParameter_of_polynomial {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hpol : 1 - 2 * x ^ 2 - 2 * x ^ 3 + x ^ 4 = 0) :
    IsConstrainedParameter {k : ℕ | Odd k} x := by
  have hp := odd_power_hasSum hx0 hx1
  have hw := odd_weighted_hasSum hx0 hx1
  refine ⟨hx0, hw.summable, ?_⟩
  rw [hp.tsum_eq, hw.tsum_eq]
  have hx21 : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hne : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hx21.ne'
  field_simp [hne]
  nlinarith [hpol]

private theorem odd_constrainedLaw {x : ℝ} (hx : IsConstrainedParameter {k : ℕ | Odd k} x)
    (k : ℕ) :
    constrainedLaw {k : ℕ | Odd k} x k =
      ({k | k = 0 ∨ Odd k} : Set ℕ).indicator
        (fun k => (1 - x ^ 2) / (1 + x - x ^ 2) * x ^ k) k := by
  have hxi := odd_lt_one hx
  have hp := (odd_power_hasSum hx.1 hxi).tsum_eq
  have hx21 : x ^ 2 < 1 := pow_lt_one₀ hx.1.le hxi (by omega)
  have hne : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hx21.ne'
  by_cases hk : k = 0 ∨ Odd k
  · have hkm : k ∈ ({0} ∪ {k : ℕ | Odd k} : Set ℕ) := by
      rcases hk with rfl | hk
      · exact Or.inl rfl
      · exact Or.inr hk
    rw [constrainedLaw, Set.indicator_of_mem hkm,
      Set.indicator_of_mem (s := ({k | k = 0 ∨ Odd k} : Set ℕ)) hk, hp]
    field_simp [hne]
    ring
  · have hkm : k ∉ ({0} ∪ {k : ℕ | Odd k} : Set ℕ) := by
      simpa only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or] using hk
    rw [constrainedLaw, Set.indicator_of_notMem hkm,
      Set.indicator_of_notMem (s := ({k | k = 0 ∨ Odd k} : Set ℕ)) hk]

/-- The odd-support example, including uniqueness of its parameter as a root in the unit
interval. -/
theorem example9_odd_proof :
    ∃ z : ℝ, (z ∈ Icc (0 : ℝ) 1 ∧ 1 - 2 * z ^ 2 - 2 * z ^ 3 + z ^ 4 = 0) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, 1 - 2 * y ^ 2 - 2 * y ^ 3 + y ^ 4 = 0 → y = z) ∧
      ∀ ξ : ℝ, IsConstrainedParameter {k | Odd k} ξ → ∀ k : ℕ,
        constrainedLaw {k | Odd k} ξ k =
          ({k | k = 0 ∨ Odd k} : Set ℕ).indicator
            (fun k => (1 - z ^ 2) / (1 + z - z ^ 2) * z ^ k) k := by
  obtain ⟨z, hz, huq⟩ := constrainedParameter_existsUnique {k : ℕ | Odd k}
    ⟨1, by decide⟩ (by simp) (by
      intro h
      have h3 : (3 : ℕ) ∈ ({1} : Set ℕ) := by
        rw [← h]
        decide
      simp at h3)
  have hz1 := odd_lt_one hz
  refine ⟨z, ⟨⟨hz.1.le, hz1.le⟩, odd_parameter_polynomial hz⟩,
    ?_, fun x hx => ?_⟩
  · intro y hy hpol
    have hy0 : 0 < y := by
      by_contra h
      have hyz : y = 0 := le_antisymm (le_of_not_gt h) hy.1
      subst y
      norm_num at hpol
    have hy1 : y < 1 := by
      apply lt_of_le_of_ne hy.2
      intro hyone
      subst y
      norm_num at hpol
    exact huq y (odd_isConstrainedParameter_of_polynomial hy0 hy1 hpol)
  · have hxball : x = z := huq x hx
    subst x
    exact odd_constrainedLaw hz


private theorem constrainedWeight_le_one (A : Set ℕ) (k : ℕ) :
    (constrainedWeight A k : ℝ≥0∞) ≤ 1 := by
  by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
  · rw [constrainedWeight, Set.indicator_of_mem hk]
    simp
  · rw [constrainedWeight, Set.indicator_of_notMem hk]
    exact bot_le

private theorem radius_constrained_of_finite (A : Set ℕ) (_hA0 : 0 ∉ A) (hfin : A.Finite) :
    radius (constrainedWeight A) = ∞ := by
  have hev : ∀ᶠ k : ℕ in atTop, (constrainedWeight A k : ℝ≥0∞) = 0 := by
    obtain ⟨N, hN⟩ := hfin.bddAbove
    filter_upwards [eventually_ge_atTop (N + 1)] with k hk
    have hkA : k ∉ A := fun hkA => by have := hN hkA; omega
    have hk0 : k ≠ 0 := by omega
    simp [constrainedWeight, hkA, hk0]
  have hev0 : ∀ᶠ k : ℕ in atTop,
      (constrainedWeight A k : ℝ≥0∞) ^ (1 / (k : ℝ)) = 0 := by
    filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
    rw [hk]
    apply ENNReal.zero_rpow_of_pos
    positivity
  rw [radius]
  have hlim : limsup (fun k : ℕ => (constrainedWeight A k : ℝ≥0∞) ^
      (1 / (k : ℝ))) atTop = 0 := by
    apply le_antisymm _ bot_le
    exact limsup_le_of_le (h := hev0.mono fun _ h => le_of_eq h)
  rw [hlim]
  simp

private theorem radius_constrained_of_infinite (A : Set ℕ) (hA0 : 0 ∉ A)
    (hfin : ¬A.Finite) : radius (constrainedWeight A) = 1 := by
  have hu : ∀ k : ℕ, (constrainedWeight A k : ℝ≥0∞) ^ (1 / (k : ℝ)) ≤ 1 := by
    intro k
    exact ENNReal.rpow_le_one (constrainedWeight_le_one A k) (by positivity)
  have hfreq : ∃ᶠ k : ℕ in atTop,
      (1 : ℝ≥0∞) ≤ (constrainedWeight A k : ℝ≥0∞) ^ (1 / (k : ℝ)) := by
    rw [frequently_atTop]
    intro N
    have hinf : A.Infinite := hfin
    obtain ⟨a, ha, han⟩ := hinf.exists_notMem_finset (Finset.range N)
    have hNa : N ≤ a := by simpa only [Finset.mem_range, not_lt] using han
    refine ⟨a, hNa, ?_⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact hA0 ha
    simp [constrainedWeight, ha, ha0]
  rw [radius]
  have hlim : limsup (fun k : ℕ => (constrainedWeight A k : ℝ≥0∞) ^
      (1 / (k : ℝ))) atTop = 1 := by
    apply le_antisymm
    · exact limsup_le_of_le (h := Eventually.of_forall hu)
    · exact le_limsup_of_frequently_le hfreq
  rw [hlim]
  simp

private theorem singleton_power_summable (x : ℝ≥0) :
    Summable (({0} : Set ℕ).indicator (fun i : ℕ => (x : ℝ) ^ i)) := by
  apply summable_subtype_iff_indicator.mp
  exact (Set.finite_singleton 0).summable _

private theorem singleton_power_tsum (x : ℝ≥0) :
    ∑' i : ℕ, ({0} : Set ℕ).indicator (fun i : ℕ => (x : ℝ) ^ i) i = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro i hi
    exact Set.indicator_of_notMem (by simpa using hi) _

private theorem support_power_eq (A : Set ℕ) (hA0 : 0 ∉ A) (x : ℝ≥0) (i : ℕ) :
    ({0} ∪ A : Set ℕ).indicator (fun i : ℕ => (x : ℝ) ^ i) i =
      ({0} : Set ℕ).indicator (fun i : ℕ => (x : ℝ) ^ i) i +
        A.indicator (fun i : ℕ => (x : ℝ) ^ i) i := by
  by_cases hi0 : i = 0
  · subst i
    simp [hA0]
  · by_cases hiA : i ∈ A <;> simp [hi0, hiA]

private theorem phi_term_toReal (A : Set ℕ) (x : ℝ≥0) (i : ℕ) :
    ((constrainedWeight A i : ℝ≥0∞) * (x : ℝ≥0∞) ^ i).toReal =
      ({0} ∪ A : Set ℕ).indicator (fun i : ℕ => (x : ℝ) ^ i) i := by
  by_cases hi : i ∈ ({0} ∪ A : Set ℕ)
  · rw [constrainedWeight, Set.indicator_of_mem hi, Set.indicator_of_mem hi]
    simp
  · rw [constrainedWeight, Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
    simp

private theorem moment_term_toReal (A : Set ℕ) (x : ℝ≥0) (i : ℕ) :
    ((i : ℝ≥0∞) * (constrainedWeight A i : ℝ≥0∞) * (x : ℝ≥0∞) ^ i).toReal =
      A.indicator (fun i : ℕ => (i : ℝ) * (x : ℝ) ^ i) i := by
  by_cases hi : i ∈ A
  · have hk : i ∈ ({0} ∪ A : Set ℕ) := Or.inr hi
    rw [constrainedWeight, Set.indicator_of_mem hk, Set.indicator_of_mem hi]
    simp
  · by_cases hi0 : i = 0
    · subst i
      have hk : (0 : ℕ) ∈ ({0} ∪ A : Set ℕ) := Or.inl rfl
      rw [constrainedWeight, Set.indicator_of_mem hk, Set.indicator_of_notMem hi]
      simp
    · have hk : i ∉ ({0} ∪ A : Set ℕ) := by simp [hi0, hi]
      rw [constrainedWeight, Set.indicator_of_notMem hk, Set.indicator_of_notMem hi]
      simp

private theorem phi_constrained_toReal (A : Set ℕ) (hA0 : 0 ∉ A) (x : ℝ≥0)
    (hp0 : Summable (A.indicator fun i : ℕ => (x : ℝ) ^ i)) :
    (phi (constrainedWeight A) x).toReal =
      1 + ∑' i : ℕ, A.indicator (fun i : ℕ => (x : ℝ) ^ i) i := by
  rw [phi, ENNReal.tsum_toReal_eq (by
    intro i
    by_cases hi : i ∈ ({0} ∪ A : Set ℕ)
    · rw [constrainedWeight, Set.indicator_of_mem hi]
      simp
    · rw [constrainedWeight, Set.indicator_of_notMem hi]
      simp)]
  calc
    _ = ∑' i : ℕ, ({0} ∪ A : Set ℕ).indicator (fun i : ℕ => (x : ℝ) ^ i) i := by
      apply tsum_congr
      intro i
      exact phi_term_toReal A x i
    _ = ∑' i : ℕ, (({0} : Set ℕ).indicator (fun i : ℕ => (x : ℝ) ^ i) i +
        A.indicator (fun i : ℕ => (x : ℝ) ^ i) i) := by
      apply tsum_congr
      exact support_power_eq A hA0 x
    _ = (∑' i : ℕ, ({0} : Set ℕ).indicator (fun i : ℕ => (x : ℝ) ^ i) i) +
        ∑' i : ℕ, A.indicator (fun i : ℕ => (x : ℝ) ^ i) i :=
      (singleton_power_summable x).tsum_add hp0
    _ = _ := by rw [singleton_power_tsum]

private theorem moment_constrained_toReal (A : Set ℕ) (x : ℝ≥0) :
    (∑' k : ℕ, (k : ℝ≥0∞) * (constrainedWeight A k : ℝ≥0∞) *
      (x : ℝ≥0∞) ^ k).toReal =
      ∑' i : ℕ, A.indicator (fun i : ℕ => (i : ℝ) * (x : ℝ) ^ i) i := by
  rw [ENNReal.tsum_toReal_eq (by
    intro i
    by_cases hi : i ∈ ({0} ∪ A : Set ℕ)
    · rw [constrainedWeight, Set.indicator_of_mem hi]
      simp only [Pi.one_apply, ENNReal.coe_one, mul_one]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top i) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    · rw [constrainedWeight, Set.indicator_of_notMem hi]
      simp)]
  exact tsum_congr (moment_term_toReal A x)

private theorem constrainedParameter_iff_psi (A : Set ℕ) (hA0 : 0 ∉ A) (x : ℝ≥0) :
    IsConstrainedParameter A (x : ℝ) ↔ 0 < x ∧ psi (constrainedWeight A) x = 1 := by
  constructor
  · intro hx
    have hp0 := summable_power_of_isConstrainedParameter A hA0 hx
    have hp := phi_constrained_toReal A hA0 x hp0
    have hm := moment_constrained_toReal A x
    have hsum : 1 + ∑' i : ℕ, A.indicator (fun i : ℕ => (x : ℝ) ^ i) i =
        ∑' i : ℕ, A.indicator (fun i : ℕ => (i : ℝ) * (x : ℝ) ^ i) i := hx.2.2
    have hnonneg : 0 ≤ ∑' i : ℕ, A.indicator (fun i : ℕ => (x : ℝ) ^ i) i :=
      tsum_nonneg fun i => by
        by_cases hi : i ∈ A <;> simp [hi, pow_nonneg x.coe_nonneg]
    have hphi0 : phi (constrainedWeight A) x ≠ 0 := by
      intro h
      rw [h] at hp
      simp only [ENNReal.toReal_zero] at hp
      linarith
    have hphiTop : phi (constrainedWeight A) x ≠ ∞ := by
      intro h
      rw [h] at hp
      simp only [ENNReal.toReal_top] at hp
      linarith
    have hmomTop : (∑' k : ℕ, (k : ℝ≥0∞) * (constrainedWeight A k : ℝ≥0∞) *
        (x : ℝ≥0∞) ^ k) ≠ ∞ := by
      intro h
      rw [h] at hm
      simp only [ENNReal.toReal_top] at hm
      linarith
    refine ⟨hx.1, (ENNReal.div_eq_one_iff hphi0 hphiTop).mpr ?_⟩
    have heq : (∑' k : ℕ, (k : ℝ≥0∞) * (constrainedWeight A k : ℝ≥0∞) *
        (x : ℝ≥0∞) ^ k).toReal = (phi (constrainedWeight A) x).toReal := by
      rw [hm, hp, ← hsum]
    rcases (ENNReal.toReal_eq_toReal_iff _ _).mp heq with heq' | heq'
    · exact heq'
    · simp_all
  · rintro ⟨hx0, hpsi⟩
    rw [psi] at hpsi
    have hle : (1 : ℝ≥0∞) ≤ phi (constrainedWeight A) x := by
      calc
        (1 : ℝ≥0∞) = (constrainedWeight A 0 : ℝ≥0∞) * (x : ℝ≥0∞) ^ 0 := by
          simp [constrainedWeight]
        _ ≤ _ := by
          unfold phi
          exact ENNReal.le_tsum
            (f := fun k : ℕ => (constrainedWeight A k : ℝ≥0∞) * (x : ℝ≥0∞) ^ k) 0
    have hphi0 : phi (constrainedWeight A) x ≠ 0 := ne_of_gt (zero_lt_one.trans_le hle)
    have hphiTop : phi (constrainedWeight A) x ≠ ∞ := by
      intro h
      rw [h, ENNReal.div_top] at hpsi
      exact zero_ne_one hpsi
    have hmomTop : (∑' k : ℕ, (k : ℝ≥0∞) * (constrainedWeight A k : ℝ≥0∞) *
        (x : ℝ≥0∞) ^ k) ≠ ∞ := by
      intro h
      rw [h, ENNReal.top_div] at hpsi
      simp only [hphiTop, ↓reduceIte] at hpsi
      exact ENNReal.top_ne_one hpsi
    have heq := (ENNReal.div_eq_one_iff hphi0 hphiTop).mp hpsi
    have hs1 : Summable (A.indicator fun i : ℕ => (i : ℝ) * (x : ℝ) ^ i) := by
      have hs := ENNReal.summable_toReal hmomTop
      simpa only [moment_term_toReal] using hs
    have hsupport : Summable (({0} ∪ A : Set ℕ).indicator
        fun i : ℕ => (x : ℝ) ^ i) := by
      have hs := ENNReal.summable_toReal hphiTop
      simpa only [phi_term_toReal] using hs
    have hs0 : Summable (A.indicator fun i : ℕ => (x : ℝ) ^ i) := by
      apply Summable.of_nonneg_of_le
        (f := ({0} ∪ A : Set ℕ).indicator fun i : ℕ => (x : ℝ) ^ i)
        (fun i => ?_) (fun i => ?_) hsupport
      · by_cases hi : i ∈ A <;> simp [hi, pow_nonneg x.coe_nonneg]
      · by_cases hi : i ∈ A
        · have his : i ∈ ({0} ∪ A : Set ℕ) := Or.inr hi
          simp [hi]
        · simp only [Set.indicator_of_notMem hi]
          exact Set.indicator_nonneg (fun _ _ => pow_nonneg x.coe_nonneg _) _
    refine ⟨by exact_mod_cast hx0, hs1, ?_⟩
    have hp := phi_constrained_toReal A hA0 x hs0
    have hm := moment_constrained_toReal A x
    have hreal := congrArg ENNReal.toReal heq
    rw [hm, hp] at hreal
    exact hreal.symm

private theorem one_le_nu_constrained_of_infinite (A : Set ℕ) (hA : A.Nonempty)
    (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) (hfin : ¬A.Finite) :
    1 ≤ nu (constrainedWeight A) := by
  obtain ⟨x, hx, _⟩ := constrainedParameter_existsUnique A hA hA0 hA1
  have hx1 : x < 1 := isConstrainedParameter_lt_one_of_infinite A hA0 hfin hx
  have hxnn : x.toNNReal < 1 := Real.toNNReal_lt_one.mpr hx1
  have hxrad : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < radius (constrainedWeight A) := by
    rw [radius_constrained_of_infinite A hA0 hfin]
    exact_mod_cast hxnn
  have hx' : IsConstrainedParameter A (x.toNNReal : ℝ) := by
    rwa [Real.coe_toNNReal x hx.1.le]
  have hxpsi : psi (constrainedWeight A) x.toNNReal = 1 :=
    ((constrainedParameter_iff_psi A hA0 x.toNNReal).mp hx').2
  calc
    (1 : ℝ≥0∞) = psi (constrainedWeight A) x.toNNReal := hxpsi.symm
    _ ≤ ⨆ (t : ℝ≥0) (_ : (t : ℝ≥0∞) < radius (constrainedWeight A)),
        psi (constrainedWeight A) t := by
      exact le_iSup_of_le x.toNNReal (le_iSup_of_le hxrad le_rfl)
    _ = nu (constrainedWeight A) := rfl


/-- The general constrained-support description of the attached parameter and probability law. -/
theorem example9_proof (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1})
    (ξ : ℝ≥0) :
    (IsParameter (constrainedWeight A) ξ ↔ IsConstrainedParameter A ξ) ∧
      (IsConstrainedParameter A ξ →
        ∀ k, equivalentLaw (constrainedWeight A) ξ k = constrainedLaw A ξ k) := by
  have hpsi : IsConstrainedParameter A (ξ : ℝ) ↔ 0 < ξ ∧ psi (constrainedWeight A) ξ = 1 :=
    constrainedParameter_iff_psi A hA0 ξ
  constructor
  · constructor
    · intro hp
      apply hpsi.mpr
      by_cases hfin : A.Finite
      · rcases hp with hp | hp
        · exact ⟨hp.2.1, hp.2.2.2⟩
        · rw [radius_constrained_of_finite A hA0 hfin] at hp
          exact (ENNReal.coe_ne_top hp.2).elim
      · rcases hp with hp | hp
        · exact ⟨hp.2.1, hp.2.2.2⟩
        · have hnu := one_le_nu_constrained_of_infinite A hA hA0 hA1 hfin
          exact (not_lt_of_ge hnu hp.1).elim
    · intro hx
      have hxp := hpsi.mp hx
      left
      refine ⟨?_, hxp.1, ?_, hxp.2⟩
      · by_cases hfin : A.Finite
        · have hlt : (ξ : ℝ≥0∞) < radius (constrainedWeight A) := by
            rw [radius_constrained_of_finite A hA0 hfin]
            exact ENNReal.coe_lt_top
          calc
            (1 : ℝ≥0∞) = psi (constrainedWeight A) ξ := hxp.2.symm
            _ ≤ nu (constrainedWeight A) := by
              exact le_iSup_of_le ξ (le_iSup_of_le hlt le_rfl)
        · exact one_le_nu_constrained_of_infinite A hA hA0 hA1 hfin
      · by_cases hfin : A.Finite
        · rw [radius_constrained_of_finite A hA0 hfin]
          exact le_top
        · rw [radius_constrained_of_infinite A hA0 hfin]
          have hlt : (ξ : ℝ) < 1 := isConstrainedParameter_lt_one_of_infinite A hA0 hfin hx
          exact_mod_cast hlt.le
  · intro hx k
    have hp0 := summable_power_of_isConstrainedParameter A hA0 hx
    rw [equivalentLaw, phi_constrained_toReal A hA0 ξ hp0, constrainedLaw]
    by_cases hk : k ∈ ({0} ∪ A : Set ℕ)
    · rw [constrainedWeight, Set.indicator_of_mem hk, Set.indicator_of_mem hk]
      simp
    · rw [constrainedWeight, Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
      simp

end Example9
end SimplyGeneratedNoncrossingPartitions
