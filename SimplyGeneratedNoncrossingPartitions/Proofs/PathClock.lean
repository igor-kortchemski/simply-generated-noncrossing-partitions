/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import BGW.StableTrees.ExactPrefixBasic
public import Mathlib.Data.List.GetD

/-! # Comparison of the two natural clocks for a tree path -/

@[expose] public section

open Filter Topology Set BGW
open scoped NNReal

namespace SimplyGeneratedNoncrossingPartitions

/-- The Łukasiewicz path is the sequence of prefix sums of the increment word. -/
theorem lukasiewicz_eq_take_sum (t : PlaneTree) (j : ℕ) :
    lukasiewicz t j = (t.increments.take j).sum := by
  simp only [lukasiewicz, PlaneTree.increments, List.map_take]

/-- Pointwise formula for the rescaled Łukasiewicz path. -/
theorem scaledPath_apply {n : ℕ} {t : PlaneTree}
    (_ht : t.size = n + 1) (b : ℝ) (s : unitInterval) :
    scaledPath n b t s =
      (lukasiewicz t ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / b := by
  rw [lukasiewicz_eq_take_sum]
  change BGW.Probability.RealWalk.partialSum
    (fun i => ((t.degrees.getD i 1 : ℕ) : ℝ) - 1) _ / b = _
  rw [BGW.Probability.RealWalk.partialSum]
  rw [← BGW.StableTrees.ExactPrefix.sum_range_getD t.increments]
  congr 2
  funext i
  norm_cast
  rw [PlaneTree.increments]
  exact (List.getD_map t.degrees 1 (fun d : ℕ => (d : ℤ) - 1)).symm

end SimplyGeneratedNoncrossingPartitions

namespace SimplyGeneratedNoncrossingPartitions

private noncomputable def clock (n : ℕ) (s : ℝ) : ℝ :=
  max ((n : ℝ) / (n + 1) * s) (1 - (2 * n / (n + 1)) * (1 - s))

private lemma clock_eq_first {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s ≤ ((n - 1 : ℕ) : ℝ) / n) :
    clock n s = (n : ℝ) / (n + 1) * s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [clock, max_eq_left]
  have heq : (n : ℝ) / (n + 1) * s -
      (1 - (2 * n / (n + 1)) * (1 - s)) =
      (((n - 1 : ℕ) : ℝ) - (n : ℝ) * s) / ((n : ℝ) + 1) := by
    rw [Nat.cast_sub hn]
    field_simp
    ring
  have hnonneg : 0 ≤ (n : ℝ) / (n + 1) * s -
      (1 - (2 * n / (n + 1)) * (1 - s)) := by
    rw [heq]
    apply div_nonneg _ hN.le
    rw [sub_nonneg]
    simpa [mul_comm] using (le_div_iff₀ hn0).mp hs
  linarith

private lemma clock_eq_second {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : ((n - 1 : ℕ) : ℝ) / n ≤ s) :
    clock n s = 1 - (2 * n / (n + 1)) * (1 - s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [clock, max_eq_right]
  have heq : (n : ℝ) / (n + 1) * s -
      (1 - (2 * n / (n + 1)) * (1 - s)) =
      (((n - 1 : ℕ) : ℝ) - (n : ℝ) * s) / ((n : ℝ) + 1) := by
    rw [Nat.cast_sub hn]
    field_simp
    ring
  have hnonpos : (n : ℝ) / (n + 1) * s -
      (1 - (2 * n / (n + 1)) * (1 - s)) ≤ 0 := by
    rw [heq]
    apply div_nonpos_of_nonpos_of_nonneg _ hN.le
    rw [sub_nonpos]
    exact (div_le_iff₀ hn0).mp hs |>.trans_eq (mul_comm _ _)
  linarith

private lemma clock_zero {n : ℕ} (hn : 1 ≤ n) : clock n 0 = 0 := by
  rw [clock_eq_first hn (by positivity : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / n)]
  ring

private lemma clock_one {n : ℕ} (hn : 1 ≤ n) : clock n 1 = 1 := by
  have hb : ((n - 1 : ℕ) : ℝ) / n ≤ (1 : ℝ) := by
    apply (div_le_one₀ (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn))).2
    norm_cast
    omega
  rw [clock_eq_second hn hb]
  ring

private lemma clock_sub_le_first {n : ℕ} (hn : 1 ≤ n) {s : unitInterval} :
    |(n : ℝ) / (n + 1) * s - s| ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heq : (n : ℝ) / (n + 1) * s - s = -(s : ℝ) / (n + 1) := by
    field_simp
    ring
  rw [heq, abs_div, abs_neg, abs_of_nonneg s.2.1, abs_of_pos hN]
  exact (div_le_div_iff₀ hN hn0).2 (by nlinarith [s.2.2, show (1 : ℝ) ≤ n by exact_mod_cast hn])

private lemma clock_sub_le_second {n : ℕ} (hn : 1 ≤ n) {s : unitInterval}
    (hs : ((n - 1 : ℕ) : ℝ) / n ≤ (s : ℝ)) :
    |1 - (2 * (n : ℝ) / ((n : ℝ) + 1)) * (1 - (s : ℝ)) - s| ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heq : 1 - (2 * (n : ℝ) / ((n : ℝ) + 1)) * (1 - (s : ℝ)) - s =
      -((((n - 1 : ℕ) : ℝ) * (1 - s)) / ((n : ℝ) + 1)) := by
    rw [Nat.cast_sub hn]
    field_simp
    ring
  rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ)),
    abs_of_nonneg (sub_nonneg.mpr s.2.2), abs_of_pos hN]
  apply (div_le_div_iff₀ hN hn0).2
  have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by norm_cast; omega
  have h1s : 1 - (s : ℝ) ≤ 1 / n := by
    calc
      1 - (s : ℝ) ≤ 1 - (((n - 1 : ℕ) : ℝ) / n) := by linarith
      _ = 1 / n := by
        rw [Nat.cast_sub hn]
        field_simp
        ring
  have hp := mul_le_mul_of_nonneg_left h1s
    (show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by positivity)
  have hm := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)
  calc
    ((n - 1 : ℕ) : ℝ) * (1 - (s : ℝ)) * (n : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) * n := hm
    _ = ((n - 1 : ℕ) : ℝ) := by field_simp
    _ ≤ 1 * ((n : ℝ) + 1) := by nlinarith

end SimplyGeneratedNoncrossingPartitions

namespace SimplyGeneratedNoncrossingPartitions

private lemma clock_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (clock n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro s t hst
  dsimp [clock]
  have ha : (n : ℝ) / (n + 1) * s < (n : ℝ) / (n + 1) * t := by
    exact mul_lt_mul_of_pos_left hst (div_pos hn0 hN)
  have hb : 1 - (2 * (n : ℝ) / ((n : ℝ) + 1)) * (1 - s) <
      1 - (2 * (n : ℝ) / ((n : ℝ) + 1)) * (1 - t) := by
    have hc : 0 < 2 * (n : ℝ) / ((n : ℝ) + 1) := div_pos (by positivity) hN
    nlinarith [mul_lt_mul_of_pos_left hst hc]
  exact max_lt_max ha hb

private lemma continuous_clock (n : ℕ) : Continuous (clock n) := by
  unfold clock
  fun_prop

private lemma exists_clockChange {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : Skorokhod.TimeChange 1, ∀ s, (σ s : ℝ) = clock n s := by
  have hstrict := clock_strictMono hn
  let f : unitInterval → unitInterval := fun s =>
    ⟨clock n s, by
      constructor
      · rw [← clock_zero hn]
        exact hstrict.monotone s.2.1
      · rw [← clock_one hn]
        exact hstrict.monotone s.2.2⟩
  have hf : StrictMono f := fun s t hst => hstrict hst
  have hsurj : Function.Surjective f := by
    intro u
    have hu : (u : ℝ) ∈ Set.Icc (clock n 0) (clock n 1) := by
      rw [clock_zero hn, clock_one hn]
      exact u.2
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one
      (continuous_clock n).continuousOn hu
    exact ⟨⟨s, hs⟩, Subtype.ext hfs⟩
  let σ : Skorokhod.TimeChange 1 := StrictMono.orderIsoOfSurjective f hf hsurj
  exact ⟨σ, fun s => rfl⟩

end SimplyGeneratedNoncrossingPartitions

namespace SimplyGeneratedNoncrossingPartitions

private lemma terminal_prefix {n : ℕ} (hn : 1 ≤ n) {t : PlaneTree} (ht : t.size = n + 1) :
    (t.increments.take n).sum = 0 ∧ 0 ≤ (t.increments.take (n - 1)).sum ∧
      (t.increments.take (n - 1)).sum ≤ 1 := by
  have hlen : t.increments.length = n + 1 := by rw [PlaneTree.length_increments, ht]
  have hnonneg : 0 ≤ (t.increments.take n).sum :=
    PlaneTree.sum_take_increments_nonneg t (by omega)
  have hfull : (t.increments.take (n + 1)).sum = -1 := by
    rw [List.take_of_length_le (by omega)]
    exact PlaneTree.sum_increments t
  have hlast : (t.increments.take (n + 1)).sum =
      (t.increments.take n).sum + t.increments[n] :=
    List.sum_take_succ _ _ (by omega)
  have hlastge : -1 ≤ t.increments[n] :=
    PlaneTree.neg_one_le_increment t (List.getElem_mem (by omega))
  have hzero : (t.increments.take n).sum = 0 := by omega
  have hprevnonneg : 0 ≤ (t.increments.take (n - 1)).sum :=
    PlaneTree.sum_take_increments_nonneg t (by omega)
  have hprev : (t.increments.take n).sum =
      (t.increments.take (n - 1)).sum + t.increments[n - 1] := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact List.sum_take_succ _ _ (by omega)
  have hprevge : -1 ≤ t.increments[n - 1] :=
    PlaneTree.neg_one_le_increment t (List.getElem_mem (by omega))
  exact ⟨hzero, hprevnonneg, by omega⟩

private lemma floor_scaled_final {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : ((n - 1 : ℕ) : ℝ) / n ≤ s) (hs1 : s < 1) :
    ⌊(n : ℝ) * s⌋₊ = n - 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hs0 : (0 : ℝ) ≤ s :=
    (div_nonneg (Nat.cast_nonneg _) hn0.le).trans hs
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) hs0)).2
  constructor
  · simpa [Nat.cast_sub hn, mul_comm] using (div_le_iff₀ hn0).mp hs
  · simpa [Nat.cast_sub hn] using mul_lt_mul_of_pos_left hs1 hn0

private lemma floor_step_bounds {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : ((n - 1 : ℕ) : ℝ) / n ≤ s) (hs1 : s < 1) :
    n - 1 ≤ ⌊((n : ℝ) + 1) * clock n s⌋₊ ∧
      ⌊((n : ℝ) + 1) * clock n s⌋₊ < n + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [clock_eq_second hn hs]
  have heq : ((n : ℝ) + 1) * (1 - (2 * n / (n + 1)) * (1 - s)) =
      2 * n * s - ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]
    field_simp
    ring
  rw [heq]
  have hmul := (div_le_iff₀ hn0).mp hs
  rw [Nat.cast_sub hn] at hmul
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_sub hn]
    nlinarith
  · apply (Nat.floor_lt' (Nat.succ_ne_zero n)).2
    rw [Nat.cast_sub hn]
    push_cast
    change 2 * (n : ℝ) * s - ((n : ℝ) - 1) < (n : ℝ) + 1
    nlinarith [mul_lt_mul_of_pos_left hs1 hn0]

end SimplyGeneratedNoncrossingPartitions

namespace SimplyGeneratedNoncrossingPartitions

private lemma scaledPath_apply_take {n : ℕ} {t : PlaneTree} (ht : t.size = n + 1)
    (b : ℝ) (s : unitInterval) :
    scaledPath n b t s =
      (((t.increments.take ⌊(n : ℝ) * (s : ℝ)⌋₊).sum : ℤ) : ℝ) / b := by
  rw [scaledPath_apply ht, lukasiewicz_eq_take_sum]

private lemma spatial_bound {n : ℕ} (hn : 1 ≤ n) {t : PlaneTree} (ht : t.size = n + 1)
    {b : ℝ} (hb : 0 < b) (σ : Skorokhod.TimeChange 1)
    (hσ : ∀ s, (σ s : ℝ) = clock n s) (s : unitInterval) :
    dist (scaledPath n b t s) (Skorokhod.stepPath t.increments b (σ s)) ≤ 1 / b := by
  obtain ⟨hzero, hprevnonneg, hprevle⟩ := terminal_prefix hn ht
  have hfull : (t.increments.take (n + 1)).sum = -1 := by
    have hlen : t.increments.length = n + 1 := by rw [PlaneTree.length_increments, ht]
    rw [List.take_of_length_le (by omega)]
    exact PlaneTree.sum_increments t
  rw [scaledPath_apply_take ht]
  change dist ((((t.increments.take ⌊(n : ℝ) * (s : ℝ)⌋₊).sum : ℤ) : ℝ) / b)
    ((((t.increments.take ⌊(t.increments.length : ℝ) * (σ s : ℝ)⌋₊).sum : ℤ) : ℝ) / b)
    ≤ 1 / b
  by_cases hsfirst : (s : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / n
  · rw [PlaneTree.length_increments, ht, hσ, clock_eq_first hn hsfirst]
    have hmul : (((n + 1 : ℕ) : ℝ)) * ((n : ℝ) / (n + 1) * (s : ℝ)) =
        (n : ℝ) * (s : ℝ) := by
      push_cast
      field_simp
    rw [hmul, dist_self]
    exact div_nonneg zero_le_one hb.le
  · have hs : ((n - 1 : ℕ) : ℝ) / n ≤ (s : ℝ) := le_of_not_ge hsfirst
    by_cases hs1 : (s : ℝ) = 1
    · rw [hs1, hσ, PlaneTree.length_increments, ht]
      rw [hs1, clock_one hn]
      norm_num only [mul_one, Nat.floor_natCast]
      rw [hzero, hfull]
      simp [Real.dist_eq, abs_div, abs_of_pos hb]
    · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
      rw [PlaneTree.length_increments, ht, hσ]
      norm_num only [Nat.cast_add, Nat.cast_one]
      rw [floor_scaled_final hn hs hslt]
      obtain ⟨hklo, hkhi⟩ := floor_step_bounds hn hs hslt
      have hk : ⌊((n : ℝ) + 1) * clock n (s : ℝ)⌋₊ = n - 1 ∨
          ⌊((n : ℝ) + 1) * clock n (s : ℝ)⌋₊ = n := by omega
      rcases hk with hk | hk
      · rw [hk, dist_self]
        exact div_nonneg zero_le_one hb.le
      · rw [hk, hzero, Real.dist_eq]
        norm_num only [Int.cast_zero, zero_div, sub_zero, abs_div, abs_of_pos hb]
        apply div_le_div_of_nonneg_right _ hb.le
        rw [abs_le]
        constructor
        · exact_mod_cast (show (-1 : ℤ) ≤ (t.increments.take (n - 1)).sum by omega)
        · exact_mod_cast hprevle

end SimplyGeneratedNoncrossingPartitions

namespace SimplyGeneratedNoncrossingPartitions

/-- Comparing the mesh-`1/n` tree path with the mesh-`1/(n+1)` library path. -/
theorem dist_scaledPath_stepPath {n : ℕ} (hn : 1 ≤ n)
    {t : PlaneTree} (ht : t.size = n + 1) {b : ℝ} (hb : 0 < b) :
    dist (scaledPath n b t) (Skorokhod.stepPath t.increments b) ≤
      max (1 / (n : ℝ)) (1 / b) := by
  obtain ⟨σ, hσ⟩ := exists_clockChange hn
  rw [Skorokhod.dist_eq_j1Dist]
  refine (Skorokhod.j1Dist_le_timeChange_cost zero_le_one _ _ σ).trans (max_le ?_ ?_)
  · apply ciSup_le
    intro s
    rw [hσ]
    by_cases hs : (s : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / n
    · rw [clock_eq_first hn hs]
      exact (clock_sub_le_first hn).trans (le_max_left _ _)
    · rw [clock_eq_second hn (le_of_not_ge hs)]
      exact (clock_sub_le_second hn (le_of_not_ge hs)).trans (le_max_left _ _)
  · apply ciSup_le
    intro s
    exact (spatial_bound hn ht hb σ hσ s).trans (le_max_right _ _)

end SimplyGeneratedNoncrossingPartitions

namespace SimplyGeneratedNoncrossingPartitions

private lemma tendsto_of_dist_tendsto {ι E : Type*} [PseudoMetricSpace E]
    {u v : ι → E} {Z : E} {l : Filter ι}
    (hdist : Tendsto (fun k => dist (u k) (v k)) l (𝓝 0))
    (hu : Tendsto u l (𝓝 Z)) : Tendsto v l (𝓝 Z) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu0 := tendsto_iff_dist_tendsto_zero.mp hu
  refine squeeze_zero' (Eventually.of_forall fun k => dist_nonneg) ?_
    (by simpa using hdist.add hu0)
  exact Eventually.of_forall fun k =>
    calc
      dist (v k) Z ≤ dist (v k) (u k) + dist (u k) Z := dist_triangle _ _ _
      _ = dist (u k) (v k) + dist (u k) Z := by rw [dist_comm (v k) (u k)]

private lemma tendsto_scaled_step_dist
    {size : ℕ → ℕ} {T : ℕ → PlaneTree} {b : ℕ → ℝ}
    (hs : Tendsto size atTop atTop) (ht : ∀ k, (T k).size = size k + 1)
    (hp : ∀ k, 0 < b k) (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => dist (scaledPath (size k) (b k) (T k))
      (Skorokhod.stepPath (T k).increments (b k))) atTop (𝓝 0) := by
  have hsR : Tendsto (fun k => (size k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hinvN : Tendsto (fun k => 1 / (size k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsR
  have hinvb : Tendsto (fun k => 1 / b k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hb
  refine squeeze_zero' (g := fun k => max (1 / (size k : ℝ)) (1 / b k))
    (Eventually.of_forall fun k => dist_nonneg) ?_ (by simpa using hinvN.max hinvb)
  filter_upwards [hs.eventually (eventually_ge_atTop 1)] with k hk
  exact dist_scaledPath_stepPath hk (ht k) (hp k)

/-- Convergence transfers from the rescaled paths `scaledPath` to the paths of random-trees-lean. -/
theorem tendsto_stepPath_of_scaledPath
    {size : ℕ → ℕ} {T : ℕ → PlaneTree} {b : ℕ → ℝ} {Z : Skorokhod.D 1 ℝ}
    (hs : Tendsto size atTop atTop) (ht : ∀ k, (T k).size = size k + 1)
    (hp : ∀ k, 0 < b k) (hb : Tendsto b atTop atTop)
    (h : Tendsto (fun k => scaledPath (size k) (b k) (T k)) atTop (𝓝 Z)) :
    Tendsto (fun k => Skorokhod.stepPath (T k).increments (b k)) atTop (𝓝 Z) := by
  exact tendsto_of_dist_tendsto (tendsto_scaled_step_dist hs ht hp hb) h

/-- The rescaled path is measurable for a countably discrete structure on plane trees. -/
theorem measurable_scaledPath (n : ℕ) (b : ℝ) [MeasurableSpace PlaneTree]
    [MeasurableSingletonClass PlaneTree] : Measurable (scaledPath n b) :=
  measurable_of_countable _

end SimplyGeneratedNoncrossingPartitions
