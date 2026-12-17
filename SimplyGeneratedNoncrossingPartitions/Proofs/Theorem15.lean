/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
import SimplyGeneratedNoncrossingPartitions.Results.Theorem10
import SimplyGeneratedNoncrossingPartitions.Proofs.PartitionTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport
import SimplyGeneratedNoncrossingPartitions.Proofs.Parameter

/-!
# Statistics of partitions with prescribed weights (Theorem 15)

Let `w(0) = 1` and `w(k) > 0` for some `k ≥ 2`. For the law `ℙ^w_n`, the size of the block of `1`,
the size of a uniform block (if `π(0) < 1`) and the proportions of blocks with sizes in a set
converge, with limits given by the law `π` attached to `w`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.Theorem15

open PartitionTransport ConditionedTreeTransport Parameter

private theorem firstBlockSize_convergence (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ) (k : ℕ) :
    Tendsto (fun n => probability w n {P | firstBlockSize P = k})
      (admissible w) (𝓝 (k * equivalentLaw w ξ k)) := by
  have h := (theorem10 w (h0 ▸ zero_lt_one) h2 ξ hξ k).1.comp
    (tendsto_succ_admissible w h0)
  apply h.congr'
  filter_upwards [mem_inf_of_left (eventually_ge_atTop 1)] with n hn
  change treeExpectation w (n + 1) ({t | t.rootDegree = k}.indicator 1) = _
  rw [probability]
  have hfun : ({P | firstBlockSize P = k}.indicator (1 : NonCrossingPartition n → ℝ)) =
    fun P =>
      ({t : PlaneTree | t.rootDegree = k}.indicator (1 : PlaneTree → ℝ))
        (BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n (asBGW P)).1 := by
    funext P
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [firstBlockSize_eq_rootDegree hn]
  rw [hfun, expectation_equivPlaneTree, withUnitLeaf_eq_self w h0]


private theorem expectation_nonneg (w : ℕ → ℝ≥0) (n : ℕ)
    (F : NonCrossingPartition n → ℝ) (hF : ∀ P, 0 ≤ F P) :
    0 ≤ expectation w n F := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun P _ => mul_nonneg (by positivity) (hF P)
  · positivity

private theorem expectation_mono (w : ℕ → ℝ≥0) (n : ℕ)
    (F G : NonCrossingPartition n → ℝ) (hFG : ∀ P, F P ≤ G P) :
    expectation w n F ≤ expectation w n G := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hFG P) (by positivity)


private theorem expectation_add (w : ℕ → ℝ≥0) (n : ℕ)
    (F G : NonCrossingPartition n → ℝ) :
    expectation w n (fun P => F P + G P) = expectation w n F + expectation w n G := by
  unfold expectation
  simp_rw [mul_add, Finset.sum_add_distrib, add_div]

private theorem expectation_sub (w : ℕ → ℝ≥0) (n : ℕ)
    (F G : NonCrossingPartition n → ℝ) :
    expectation w n (fun P => F P - G P) = expectation w n F - expectation w n G := by
  unfold expectation
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem expectation_const (w : ℕ → ℝ≥0) (n : ℕ)
    (hn : 0 < partitionFunction w n) (c : ℝ) :
    expectation w n (fun _ => c) = c := by
  unfold expectation partitionFunction
  simp_rw [← Finset.sum_mul]
  have hn' : (∑ P : NonCrossingPartition n, (blockWeight w P : ℝ)) ≠ 0 := by
    exact_mod_cast hn.ne'
  rw [NNReal.coe_sum, div_eq_iff hn']
  ring

private theorem expectation_const_mul (w : ℕ → ℝ≥0) (n : ℕ) (c : ℝ)
    (F : NonCrossingPartition n → ℝ) :
    expectation w n (fun P => c * F P) = c * expectation w n F := by
  unfold expectation
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  ring

private theorem deviation_le (x L δ b : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hδ : 0 ≤ δ)
    (hb : b = if δ < |x - L| then (2 : ℝ) else 0) :
    x - L ≤ δ + b ∧ L - x ≤ δ + b := by
  subst b
  by_cases h : δ < |x - L|
  · simp only [h, ↓reduceIte]
    have hx := le_abs_self (x - L)
    have hnx := neg_le_abs (x - L)
    constructor <;> linarith
  · simp only [h, ↓reduceIte, add_zero]
    have h' : |x - L| ≤ δ := le_of_not_gt h
    refine ⟨(le_abs_self (x - L)).trans h', ?_⟩
    have habs : L - x ≤ |x - L| := by
      simpa only [neg_sub] using neg_le_abs (x - L)
    exact habs.trans h'

private theorem tendsto_expectation_of_probability (w : ℕ → ℝ≥0) (l : Filter ℕ)
    (F : (n : ℕ) → NonCrossingPartition n → ℝ) (L : ℝ)
    (hZ : ∀ᶠ n in l, 0 < partitionFunction w n)
    (hF : ∀ n P, 0 ≤ F n P ∧ F n P ≤ 1) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (hprob : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => probability w n
      {P | δ < |F n P - L|}) l (𝓝 0)) :
    Tendsto (fun n => expectation w n (F n)) l (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    let δ := (L - a) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hp := (tendsto_order.1 (hprob δ hδ)).2 δ hδ
    filter_upwards [hZ, hp] with n hn hp
    have hpoint : ∀ P, L - F n P ≤ δ +
        2 * {P | δ < |F n P - L|}.indicator (1 : NonCrossingPartition n → ℝ) P := by
      intro P
      simpa [Set.indicator, apply_ite] using
        (deviation_le (F n P) L δ _ (hF n P).1 (hF n P).2 hL0 hL1 hδ.le rfl).2
    have hm := expectation_mono w n (fun P => L - F n P) _ hpoint
    rw [expectation_add, expectation_sub, expectation_const_mul, expectation_const w n hn δ] at hm
    rw [expectation_const w n hn L] at hm
    change expectation w n ({P | δ < |F n P - L|}.indicator
      (1 : NonCrossingPartition n → ℝ)) < δ at hp
    dsimp [δ] at hm hp ⊢
    linarith
  · intro b hb
    let δ := (b - L) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hp := (tendsto_order.1 (hprob δ hδ)).2 δ hδ
    filter_upwards [hZ, hp] with n hn hp
    have hpoint : ∀ P, F n P - L ≤ δ +
        2 * {P | δ < |F n P - L|}.indicator (1 : NonCrossingPartition n → ℝ) P := by
      intro P
      simpa [Set.indicator, apply_ite] using
        (deviation_le (F n P) L δ _ (hF n P).1 (hF n P).2 hL0 hL1 hδ.le rfl).1
    have hm := expectation_mono w n (fun P => F n P - L) _ hpoint
    rw [expectation_add, expectation_sub, expectation_const_mul, expectation_const w n hn δ] at hm
    rw [expectation_const w n hn L] at hm
    change expectation w n ({P | δ < |F n P - L|}.indicator
      (1 : NonCrossingPartition n → ℝ)) < δ at hp
    dsimp [δ] at hm hp ⊢
    linarith


private theorem degreeCount_probability_succ (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => probability w n {P | δ <
      |((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n (asBGW P)).1.degrees.count k : ℝ) /
        (n + 1) - equivalentLaw w ξ k|}) (admissible w) (𝓝 0) := by
  have h := ((theorem10 w (h0 ▸ zero_lt_one) h2 ξ hξ k).2 δ hδ).comp
    (tendsto_succ_admissible w h0)
  apply h.congr'
  filter_upwards [] with n
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  change treeExpectation w (n + 1)
    ({t : PlaneTree | δ < |(t.degrees.count k : ℝ) / (n + 1) -
      equivalentLaw w ξ k|}.indicator 1) = _
  rw [probability]
  have hfun : ({P | δ <
      |((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n (asBGW P)).1.degrees.count k : ℝ) /
        (n + 1) - equivalentLaw w ξ k|}.indicator
      (1 : NonCrossingPartition n → ℝ)) = fun P =>
      ({t : PlaneTree | δ < |(t.degrees.count k : ℝ) / (n + 1) -
        equivalentLaw w ξ k|}.indicator (1 : PlaneTree → ℝ))
        (BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n (asBGW P)).1 := by
    rfl
  rw [hfun, expectation_equivPlaneTree, withUnitLeaf_eq_self w h0]

private theorem probability_nonneg (w : ℕ → ℝ≥0) (n : ℕ)
    (S : Set (NonCrossingPartition n)) : 0 ≤ probability w n S := by
  apply expectation_nonneg
  intro P
  by_cases h : P ∈ S <;> simp [Set.indicator, h]

private theorem probability_union_le (w : ℕ → ℝ≥0) (n : ℕ)
    (S T : Set (NonCrossingPartition n)) :
    probability w n (S ∪ T) ≤ probability w n S + probability w n T := by
  have hpoint : ∀ P, (S ∪ T).indicator (1 : NonCrossingPartition n → ℝ) P ≤
      S.indicator (1 : NonCrossingPartition n → ℝ) P + T.indicator 1 P := by
    intro P
    by_cases hS : P ∈ S <;> by_cases hT : P ∈ T <;>
      simp [Set.indicator, hS, hT]
  have h := expectation_mono w n _ _ hpoint
  rw [expectation_add] at h
  exact h

private theorem equivalentLaw_hasSum (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ) :
    HasSum (equivalentLaw w ξ) 1 := by
  exact (((existsUnique_isParameter_proof w (h0 ▸ zero_lt_one) h2).2 ξ hξ).2.2.1)

private theorem equivalentLaw_nonneg (w : ℕ → ℝ≥0) (ξ : ℝ≥0) (k : ℕ) :
    0 ≤ equivalentLaw w ξ k := by
  unfold equivalentLaw
  positivity

private theorem equivalentLaw_pair_le_one (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    {k : ℕ} (hk : 1 ≤ k) :
    equivalentLaw w ξ k + equivalentLaw w ξ 0 ≤ 1 := by
  have hs := (equivalentLaw_hasSum w h0 h2 ξ hξ).summable
  have h := hs.sum_le_tsum {0, k} (fun i _ => equivalentLaw_nonneg w ξ i)
  rw [(equivalentLaw_hasSum w h0 h2 ξ hξ).tsum_eq] at h
  have hk0 : k ≠ 0 := by omega
  rw [Finset.sum_pair (Ne.symm hk0)] at h
  linarith


private theorem abs_ratio_sub_le (x y p q r : ℝ) (hq : 0 < q) (hr : r = 1 - q)
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hy : y ≤ r + q / 4) :
    |x / (1 - y) - p / q| ≤ (4 / (3 * q)) * (|x - p| + |y - r|) := by
  subst r
  have hD : 0 < 1 - y := by linarith
  have hDlow : 3 * q / 4 ≤ 1 - y := by linarith
  have hpdiv : |p / q| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hp0 hq.le)]
    exact (div_le_one hq).2 hpq
  have hid : x / (1 - y) - p / q =
      (x - p) / (1 - y) + (p / q) * ((y - (1 - q)) / (1 - y)) := by
    field_simp
    ring
  rw [hid]
  calc
    |(x - p) / (1 - y) + (p / q) * ((y - (1 - q)) / (1 - y))| ≤
        |(x - p) / (1 - y)| + |(p / q) * ((y - (1 - q)) / (1 - y))| :=
      abs_add_le _ _
    _ = |x - p| / (1 - y) + |p / q| * (|y - (1 - q)| / (1 - y)) := by
      simp only [abs_div, abs_mul, abs_of_pos hD]
    _ ≤ |x - p| / (1 - y) + |y - (1 - q)| / (1 - y) := by
      apply add_le_add_right
      calc
        |p / q| * (|y - (1 - q)| / (1 - y)) ≤
            1 * (|y - (1 - q)| / (1 - y)) :=
          mul_le_mul_of_nonneg_right hpdiv (by positivity)
        _ = |y - (1 - q)| / (1 - y) := one_mul _
    _ = (|x - p| + |y - (1 - q)|) / (1 - y) := by rw [add_div]
    _ ≤ (|x - p| + |y - (1 - q)|) / (3 * q / 4) := by
      exact div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (by positivity) hDlow
    _ = (4 / (3 * q)) * (|x - p| + |y - (1 - q)|) := by
      field_simp

private theorem blockCount_le_parts {n : ℕ} (A : Set ℕ) (P : NonCrossingPartition n) :
    blockCount A P ≤ P.1.parts.card := by
  classical
  exact Finset.card_filter_le _ _

private theorem uniformBlockSize_bounds {n : ℕ} (k : ℕ) (P : NonCrossingPartition n) :
    0 ≤ uniformBlockSize k P ∧ uniformBlockSize k P ≤ 1 := by
  constructor
  · exact div_nonneg (by positivity) (by positivity)
  · by_cases h : P.1.parts.card = 0
    · simp [uniformBlockSize, h]
    · have hp : 0 < (P.1.parts.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      apply (div_le_one hp).2
      exact_mod_cast blockCount_le_parts {k} P

private theorem uniformBlockSize_eq_ratio {n : ℕ} {k : ℕ} (hk : 1 ≤ k)
    (P : NonCrossingPartition n) :
    uniformBlockSize k P =
      ((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n (asBGW P)).1.degrees.count k : ℝ) /
        (((n + 1 : ℕ) : ℝ) -
        ((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
          (asBGW P)).1.degrees.count 0 : ℝ)) := by
  unfold uniformBlockSize
  rw [blockCount_singleton_eq_count P hk]
  congr 1
  have h := congrArg (fun m : ℕ => (m : ℝ)) (parts_card_add_count_zero P)
  simp only [Nat.cast_add, Nat.cast_one] at h ⊢
  linarith

private theorem div_sub_normalized (a b N : ℝ) (hN : N ≠ 0) :
    a / (N - b) = (a / N) / (1 - b / N) := by
  field_simp

private theorem uniformBlockSize_probability (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (hr : equivalentLaw w ξ 0 < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n => probability w n {P | δ <
      |uniformBlockSize k P - equivalentLaw w ξ k / (1 - equivalentLaw w ξ 0)|})
      (admissible w) (𝓝 0) := by
  intro δ hδ
  let q := 1 - equivalentLaw w ξ 0
  let η := min (δ * q / 4) (q / 4)
  have hq : 0 < q := sub_pos.2 hr
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ : η ≤ δ * q / 4 := min_le_left _ _
  have hηq : η ≤ q / 4 := min_le_right _ _
  let Sk : (n : ℕ) → Set (NonCrossingPartition n) := fun n => {P | η <
    |((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n (asBGW P)).1.degrees.count k : ℝ) /
      (n + 1) - equivalentLaw w ξ k|}
  let S0 : (n : ℕ) → Set (NonCrossingPartition n) := fun n => {P | η <
    |((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n (asBGW P)).1.degrees.count 0 : ℝ) /
      (n + 1) - equivalentLaw w ξ 0|}
  have hklim : Tendsto (fun n => probability w n (Sk n)) (admissible w) (𝓝 0) :=
    degreeCount_probability_succ w h0 h2 ξ hξ k η hη
  have h0lim : Tendsto (fun n => probability w n (S0 n)) (admissible w) (𝓝 0) :=
    degreeCount_probability_succ w h0 h2 ξ hξ 0 η hη
  apply squeeze_zero (fun n => probability_nonneg w n _) ?_
    (by simpa using hklim.add h0lim)
  intro n
  calc
    probability w n {P | δ <
        |uniformBlockSize k P - equivalentLaw w ξ k / (1 - equivalentLaw w ξ 0)|} ≤
        probability w n (Sk n ∪ S0 n) := by
      apply expectation_mono
      intro P
      by_cases h : δ <
          |uniformBlockSize k P - equivalentLaw w ξ k / (1 - equivalentLaw w ξ 0)|
      · have hmem : P ∈ Sk n ∪ S0 n := by
          by_contra hn
          rw [Set.mem_union, not_or] at hn
          have hx : |((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
              (asBGW P)).1.degrees.count k : ℝ) / (n + 1) - equivalentLaw w ξ k| ≤ η :=
            le_of_not_gt hn.1
          have hy : |((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
              (asBGW P)).1.degrees.count 0 : ℝ) / (n + 1) - equivalentLaw w ξ 0| ≤ η :=
            le_of_not_gt hn.2
          have hy' : ((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
              (asBGW P)).1.degrees.count 0 : ℝ) / (n + 1) ≤
              equivalentLaw w ξ 0 + q / 4 := by
            have hle := (le_abs_self (((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
              (asBGW P)).1.degrees.count 0 : ℝ) / (n + 1) - equivalentLaw w ξ 0)).trans hy
            linarith
          have hpq : equivalentLaw w ξ k ≤ q := by
            have hp := equivalentLaw_pair_le_one w h0 h2 ξ hξ hk
            dsimp [q]
            linarith
          have hest := abs_ratio_sub_le
            (((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
              (asBGW P)).1.degrees.count k : ℝ) / (n + 1))
            (((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
              (asBGW P)).1.degrees.count 0 : ℝ) / (n + 1))
            (equivalentLaw w ξ k) q (equivalentLaw w ξ 0) hq (by dsimp [q]; ring)
            (equivalentLaw_nonneg w ξ k) hpq hy'
          have hratio : uniformBlockSize k P =
              (((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
                (asBGW P)).1.degrees.count k : ℝ) / (n + 1)) /
              (1 - ((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
                (asBGW P)).1.degrees.count 0 : ℝ) / (n + 1)) := by
            rw [uniformBlockSize_eq_ratio hk]
            have hN : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by
              exact_mod_cast Nat.succ_ne_zero n
            rw [div_sub_normalized _ _ _ hN]
            simp only [Nat.cast_add, Nat.cast_one]
          rw [hratio] at h
          have habs : |(((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
                (asBGW P)).1.degrees.count k : ℝ) / (n + 1)) /
              (1 - ((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
                (asBGW P)).1.degrees.count 0 : ℝ) / (n + 1)) -
              equivalentLaw w ξ k / q| ≤ δ := by
            calc
              _ ≤ (4 / (3 * q)) * (|((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
                    (asBGW P)).1.degrees.count k : ℝ) / (n + 1) - equivalentLaw w ξ k| +
                  |((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
                    (asBGW P)).1.degrees.count 0 : ℝ) / (n + 1) - equivalentLaw w ξ 0|) := hest
              _ ≤ (4 / (3 * q)) * (η + η) := by gcongr
              _ ≤ δ := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 3 * q)]
                nlinarith
          exact (not_lt_of_ge habs) h
        simp [Set.indicator, h, hmem]
      · by_cases hmem : P ∈ Sk n ∪ S0 n <;> simp [Set.indicator, h, hmem]
    _ ≤ probability w n (Sk n) + probability w n (S0 n) := probability_union_le w n _ _

private theorem uniformBlockSize_convergence (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (hr : equivalentLaw w ξ 0 < 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n => expectation w n (uniformBlockSize k)) (admissible w)
      (𝓝 (equivalentLaw w ξ k / (1 - equivalentLaw w ξ 0))) := by
  have hq : 0 < 1 - equivalentLaw w ξ 0 := sub_pos.2 hr
  apply tendsto_expectation_of_probability w (admissible w)
    (fun n => uniformBlockSize k)
  · exact mem_inf_of_right (mem_principal_self _)
  · exact fun n P => uniformBlockSize_bounds k P
  · exact div_nonneg (equivalentLaw_nonneg w ξ k) hq.le
  · apply (div_le_one hq).2
    have h := equivalentLaw_pair_le_one w h0 h2 ξ hξ hk
    linarith
  · exact uniformBlockSize_probability w h0 h2 ξ hξ hr hk


private theorem blockCount_le_of_pos {n : ℕ} {A : Set ℕ} (hA : ∀ k ∈ A, 1 ≤ k)
    (P : NonCrossingPartition n) : blockCount A P ≤ n := by
  classical
  unfold blockCount
  calc
    (P.1.parts.filter fun B => B.card ∈ A).card =
        ∑ B ∈ P.1.parts.filter (fun B => B.card ∈ A), 1 := by simp
    _ ≤ ∑ B ∈ P.1.parts.filter (fun B => B.card ∈ A), B.card := by
      apply Finset.sum_le_sum
      intro B hB
      exact hA B.card (Finset.mem_filter.1 hB).2
    _ ≤ ∑ B ∈ P.1.parts, B.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = n := by simpa using P.1.sum_card_parts

private theorem blockCount_union_disjoint {n : ℕ} {A B : Set ℕ}
    (hAB : Disjoint A B) (P : NonCrossingPartition n) :
    blockCount (A ∪ B) P = blockCount A P + blockCount B P := by
  classical
  unfold blockCount
  simp only [Set.mem_union, Finset.filter_or]
  rw [Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.2 fun C _ hA hB => Set.disjoint_left.1 hAB hA hB

private theorem blockCount_finset {n : ℕ} (s : Finset ℕ) (P : NonCrossingPartition n) :
    blockCount (↑s : Set ℕ) P = ∑ k ∈ s, blockCount {k} P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockCount]
  | @insert a s ha ih =>
      rw [show (↑(insert a s) : Set ℕ) = {a} ∪ ↑s by ext k; simp,
        blockCount_union_disjoint, ih, Finset.sum_insert ha]
      simp [ha]

private theorem expectation_sum (w : ℕ → ℝ≥0) (n : ℕ) {ι : Type*}
    (s : Finset ι) (F : ι → NonCrossingPartition n → ℝ) :
    expectation w n (fun P => ∑ k ∈ s, F k P) =
      ∑ k ∈ s, expectation w n (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectation]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [expectation_add, ih]

private theorem finiteBlockCount_probability_succ (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => probability w n {P | δ <
      |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) - ∑ k ∈ s, equivalentLaw w ξ k|})
      (admissible w) (𝓝 0) := by
  let η := δ / (s.card + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hlim : Tendsto (fun n => ∑ k ∈ s, probability w n {P | η <
      |(blockCount {k} P : ℝ) / (n + 1) - equivalentLaw w ξ k|})
      (admissible w) (𝓝 0) := by
    have ht : Tendsto (fun n => ∑ k ∈ s, probability w n {P | η <
        |((BGW.Combinatorics.NonCrossingPartition.equivPlaneTree n
          (asBGW P)).1.degrees.count k : ℝ) / (n + 1) - equivalentLaw w ξ k|})
        (admissible w) (𝓝 0) := by
      simpa using (tendsto_finsetSum s fun k hk =>
        degreeCount_probability_succ w h0 h2 ξ hξ k η hη)
    apply ht.congr'
    filter_upwards [] with n
    apply Finset.sum_congr rfl
    intro k hk
    congr 2
    funext P
    rw [blockCount_singleton_eq_count P (hs k hk)]
  apply squeeze_zero (fun n => probability_nonneg w n _) (fun n => ?_)
    (by simpa using hlim)
  calc
    probability w n {P | δ <
        |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) - ∑ k ∈ s, equivalentLaw w ξ k|} ≤
        ∑ k ∈ s, probability w n {P | η <
          |(blockCount {k} P : ℝ) / (n + 1) - equivalentLaw w ξ k|} := by
      unfold probability
      rw [← expectation_sum]
      apply expectation_mono
      intro P
      by_cases hbad : δ <
          |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) - ∑ k ∈ s, equivalentLaw w ξ k|
      · have hsome : ∃ k ∈ s, η <
            |(blockCount {k} P : ℝ) / (n + 1) - equivalentLaw w ξ k| := by
          by_contra hn
          push Not at hn
          have htri : |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) -
              ∑ k ∈ s, equivalentLaw w ξ k| ≤
              ∑ k ∈ s, |(blockCount {k} P : ℝ) / (n + 1) - equivalentLaw w ξ k| := by
            rw [blockCount_finset]
            rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs
              (fun k => (blockCount {k} P : ℝ) / (n + 1) - equivalentLaw w ξ k) s
          have hsum : ∑ k ∈ s, |(blockCount {k} P : ℝ) / (n + 1) -
              equivalentLaw w ξ k| ≤ s.card * η := by
            calc
              _ ≤ ∑ k ∈ s, η := Finset.sum_le_sum fun k hk => hn k hk
              _ = s.card * η := by simp
          have hcard : (s.card : ℝ) < s.card + 1 := by norm_num
          dsimp [η] at hsum
          have hlt : (s.card : ℝ) * (δ / (s.card + 1)) < δ := by
            rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < s.card + 1)]
            nlinarith
          linarith
        obtain ⟨k, hk, hkbad⟩ := hsome
        have hmem : P ∈ ({P | δ < |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) -
          ∑ k ∈ s, equivalentLaw w ξ k|} : Set (NonCrossingPartition n)) := hbad
        rw [Set.indicator_of_mem hmem]
        calc
          (1 : ℝ) = {P | η < |(blockCount {k} P : ℝ) / (n + 1) -
              equivalentLaw w ξ k|}.indicator (1 : NonCrossingPartition n → ℝ) P := by
            simp [Set.indicator, hkbad]
          _ ≤ ∑ j ∈ s, {P | η < |(blockCount {j} P : ℝ) / (n + 1) -
              equivalentLaw w ξ j|}.indicator (1 : NonCrossingPartition n → ℝ) P := by
            apply Finset.single_le_sum (fun j hj => ?_) hk
            by_cases hj : η < |(blockCount {j} P : ℝ) / (n + 1) - equivalentLaw w ξ j| <;>
              simp [Set.indicator, hj]
      · have hmem : P ∉ ({P | δ < |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) -
          ∑ k ∈ s, equivalentLaw w ξ k|} : Set (NonCrossingPartition n)) := hbad
        rw [Set.indicator_of_notMem hmem]
        apply Finset.sum_nonneg
        intro k hk
        by_cases hkbad : η < |(blockCount {k} P : ℝ) / (n + 1) - equivalentLaw w ξ k| <;>
          simp [Set.indicator, hkbad]


private theorem probability_mono_of_subset (w : ℕ → ℝ≥0) (n : ℕ)
    {S T : Set (NonCrossingPartition n)} (hST : S ⊆ T) :
    probability w n S ≤ probability w n T := by
  apply expectation_mono
  intro P
  by_cases hS : P ∈ S
  · have hT := hST hS
    simp [Set.indicator, hS, hT]
  · by_cases hT : P ∈ T <;> simp [Set.indicator, hS, hT]

private theorem div_sub_div_succ_le {C n : ℕ} (hC : C ≤ n) :
    |(C : ℝ) / n - (C : ℝ) / (n + 1)| ≤ 1 / (n + 1) := by
  by_cases hn : n = 0
  · subst n
    have hC0 : C = 0 := Nat.eq_zero_of_le_zero hC
    subst C
    simp
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hid : (C : ℝ) / n - (C : ℝ) / (n + 1) = C / (n * (n + 1)) := by
    field_simp
    ring
  rw [hid, abs_of_nonneg (by positivity)]
  calc
    (C : ℝ) / (n * (n + 1)) ≤ n / (n * (n + 1)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hC
    _ = 1 / (n + 1) := by
      field_simp

private theorem finiteBlockCount_probability (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => probability w n {P | δ <
      |(blockCount (↑s : Set ℕ) P : ℝ) / n - ∑ k ∈ s, equivalentLaw w ξ k|})
      (admissible w) (𝓝 0) := by
  have hlim := finiteBlockCount_probability_succ w h0 h2 ξ hξ s hs (δ / 2) (by positivity)
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => probability_nonneg w n _) ?_ hlim
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  filter_upwards [mem_inf_of_left (eventually_ge_atTop m)] with n hn
  apply probability_mono_of_subset
  intro P hbad
  have hshift := div_sub_div_succ_le (blockCount_le_of_pos (fun k hk => hs k hk) P)
  have hm' : 2 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hm (by
      have hnat : m ≤ n + 1 := hn.trans (Nat.le_succ n)
      exact_mod_cast hnat)
  have hδn : 2 < δ * (n + 1) := by
    have hh := (div_lt_iff₀ hδ).1 hm'
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hh
  have hinv : (1 : ℝ) / (n + 1) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    nlinarith
  by_contra hn'
  have hgood : |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) -
      ∑ k ∈ s, equivalentLaw w ξ k| ≤ δ / 2 := le_of_not_gt hn'
  have htri : |(blockCount (↑s : Set ℕ) P : ℝ) / n - ∑ k ∈ s, equivalentLaw w ξ k| ≤
      |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) - ∑ k ∈ s, equivalentLaw w ξ k| +
        1 / (n + 1) := by
    calc
      _ = |((blockCount (↑s : Set ℕ) P : ℝ) / n -
          (blockCount (↑s : Set ℕ) P : ℝ) / (n + 1)) +
          ((blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) - ∑ k ∈ s, equivalentLaw w ξ k)| := by
        congr 1
        ring
      _ ≤ |(blockCount (↑s : Set ℕ) P : ℝ) / n -
          (blockCount (↑s : Set ℕ) P : ℝ) / (n + 1)| +
          |(blockCount (↑s : Set ℕ) P : ℝ) / (n + 1) - ∑ k ∈ s, equivalentLaw w ξ k| :=
        abs_add_le _ _
      _ ≤ _ := by linarith [hshift]
  change δ < |(blockCount (↑s : Set ℕ) P : ℝ) / n - ∑ k ∈ s, equivalentLaw w ξ k| at hbad
  linarith

private theorem blockCount_le_div_of_lt {n K : ℕ} {A : Set ℕ}
    (hA : ∀ k ∈ A, K < k) (P : NonCrossingPartition n) :
    (blockCount A P : ℝ) ≤ n / (K + 1) := by
  have hmul : (K + 1) * blockCount A P ≤ n := by
    classical
    unfold blockCount
    calc
      (K + 1) * (P.1.parts.filter fun B => B.card ∈ A).card =
          ∑ B ∈ P.1.parts.filter (fun B => B.card ∈ A), (K + 1) := by
        simp [mul_comm]
      _ ≤ ∑ B ∈ P.1.parts.filter (fun B => B.card ∈ A), B.card := by
        apply Finset.sum_le_sum
        intro B hB
        exact hA B.card (Finset.mem_filter.1 hB).2
      _ ≤ ∑ B ∈ P.1.parts, B.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      _ = n := by simpa using P.1.sum_card_parts
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < K + 1)]
  have hmul' := hmul
  exact_mod_cast (by simpa [mul_comm] using hmul')

private theorem blockCount_diff {n : ℕ} {A : Set ℕ} (s : Finset ℕ)
    (hs : (↑s : Set ℕ) ⊆ A) (P : NonCrossingPartition n) :
    blockCount A P = blockCount (↑s : Set ℕ) P + blockCount (A \ ↑s) P := by
  rw [← blockCount_union_disjoint (Set.disjoint_sdiff_right : Disjoint (↑s : Set ℕ) (A \ ↑s))]
  congr 1
  exact Set.union_sdiff_cancel hs |>.symm

private def truncation (A : Set ℕ) (K : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 K).filter fun k => k ∈ A

private theorem truncation_mem {A : Set ℕ} {K k : ℕ} :
    k ∈ truncation A K ↔ 1 ≤ k ∧ k ≤ K ∧ k ∈ A := by
  classical simp [truncation, and_assoc, and_left_comm]

private theorem truncation_sum (w : ℕ → ℝ≥0) (ξ : ℝ≥0) (A : Set ℕ) (hA : 0 ∉ A)
    (K : ℕ) :
    (∑ k ∈ truncation A K, equivalentLaw w ξ k) =
      ∑ k ∈ Finset.range (K + 1), A.indicator (equivalentLaw w ξ) k := by
  classical
  have hs : truncation A K = (Finset.range (K + 1)).filter fun k => k ∈ A := by
    ext k
    simp only [truncation, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    by_cases hk0 : k = 0
    · subst k
      simp [hA]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      constructor
      · rintro ⟨⟨h1, hkK⟩, hkA⟩
        exact ⟨by omega, hkA⟩
      · rintro ⟨hkK, hkA⟩
        exact ⟨⟨hkpos, by omega⟩, hkA⟩
  rw [hs]
  exact Finset.sum_filter _ _
private theorem indicator_hasSum (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ) (A : Set ℕ) :
    HasSum (A.indicator (equivalentLaw w ξ))
      (∑' k : ℕ, A.indicator (equivalentLaw w ξ) k) :=
  (equivalentLaw_hasSum w h0 h2 ξ hξ).summable.indicator A |>.hasSum


private theorem blockCount_probability (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (A : Set ℕ) (hA : 0 ∉ A) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => probability w n {P | δ < |(blockCount A P : ℝ) / n -
      ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k|}) (admissible w) (𝓝 0) := by
  let L := ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k
  have hseries := (indicator_hasSum w h0 h2 ξ hξ A).tendsto_sum_nat
  change Tendsto (fun K => ∑ k ∈ Finset.range K, A.indicator (equivalentLaw w ξ) k)
    atTop (𝓝 L) at hseries
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hseries (δ / 4) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ)
  let J := max K m
  let s := truncation A J
  have hsmall : (1 : ℝ) / (J + 1) < δ / 4 := by
    have hm' : 4 / δ < (J : ℝ) + 1 := by
      apply lt_of_lt_of_le hm
      have hnat : m ≤ J + 1 := (le_max_right K m).trans (Nat.le_succ J)
      exact_mod_cast hnat
    have hh := (div_lt_iff₀ hδ).1 hm'
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < J + 1)]
    nlinarith
  have hrem : |(∑ k ∈ s, equivalentLaw w ξ k) - L| < δ / 4 := by
    rw [truncation_sum w ξ A hA]
    have hJK : K ≤ J + 1 := (le_max_left K m).trans (Nat.le_succ J)
    exact_mod_cast (by simpa only [Real.dist_eq] using hK (J + 1) hJK)
  have hpos : ∀ k ∈ s, 1 ≤ k := by
    intro k hk
    exact (truncation_mem.1 hk).1
  have hsub : (↑s : Set ℕ) ⊆ A := by
    intro k hk
    exact (truncation_mem.1 hk).2.2
  have hlim := finiteBlockCount_probability w h0 h2 ξ hξ s hpos (δ / 2) (by positivity)
  apply squeeze_zero (fun n => probability_nonneg w n _) (fun n => ?_) hlim
  apply probability_mono_of_subset
  intro P hbad
  by_contra hn'
  have hgood : |(blockCount (↑s : Set ℕ) P : ℝ) / n -
      ∑ k ∈ s, equivalentLaw w ξ k| ≤ δ / 2 := le_of_not_gt hn'
  let T := A \ (↑s : Set ℕ)
  have hT : ∀ k ∈ T, J < k := by
    intro k hk
    have hkA : k ∈ A := hk.1
    have hknot : k ∉ s := hk.2
    have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun hk0 => hA (hk0 ▸ hkA)
    by_contra hkJ
    exact hknot (truncation_mem.2 ⟨hkpos, Nat.le_of_not_gt hkJ, hkA⟩)
  have htail := blockCount_le_div_of_lt hT P
  have hdecomp : blockCount A P = blockCount (↑s : Set ℕ) P + blockCount T P :=
    blockCount_diff s hsub P
  have htailn : (blockCount T P : ℝ) / n ≤ 1 / (J + 1) := by
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, div_zero]
      positivity
    · calc
        (blockCount T P : ℝ) / n ≤ (n / (J + 1)) / n :=
          div_le_div_of_nonneg_right htail (by positivity)
        _ = 1 / (J + 1) := by field_simp
  have htail0 : 0 ≤ (blockCount T P : ℝ) / n := by positivity
  have hcast : (blockCount A P : ℝ) =
      (blockCount (↑s : Set ℕ) P : ℝ) + blockCount T P := by exact_mod_cast hdecomp
  change δ < |(blockCount A P : ℝ) / n - L| at hbad
  have htri : |(blockCount A P : ℝ) / n - L| ≤
      |(blockCount T P : ℝ) / n| +
        |(blockCount (↑s : Set ℕ) P : ℝ) / n - ∑ k ∈ s, equivalentLaw w ξ k| +
        |(∑ k ∈ s, equivalentLaw w ξ k) - L| := by
    calc
      _ = |(blockCount T P : ℝ) / n +
          ((blockCount (↑s : Set ℕ) P : ℝ) / n - ∑ k ∈ s, equivalentLaw w ξ k) +
          ((∑ k ∈ s, equivalentLaw w ξ k) - L)| := by
        congr 1
        rw [hcast]
        ring
      _ ≤ |(blockCount T P : ℝ) / n +
          ((blockCount (↑s : Set ℕ) P : ℝ) / n - ∑ k ∈ s, equivalentLaw w ξ k)| +
          |(∑ k ∈ s, equivalentLaw w ξ k) - L| := abs_add_le _ _
      _ ≤ _ := by
        have hh := abs_add_le ((blockCount T P : ℝ) / n)
          ((blockCount (↑s : Set ℕ) P : ℝ) / n - ∑ k ∈ s, equivalentLaw w ξ k)
        linarith
  rw [abs_of_nonneg htail0] at htri
  linarith

private theorem blockCount_mean (w : ℕ → ℝ≥0) (h0 : w 0 = 1)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (A : Set ℕ) (hA : 0 ∉ A) :
    Tendsto (fun n => expectation w n (fun P => (blockCount A P : ℝ)) / n)
      (admissible w) (𝓝 (∑' k : ℕ, A.indicator (equivalentLaw w ξ) k)) := by
  let L := ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k
  have hpos : ∀ k ∈ A, 1 ≤ k := by
    intro k hk
    exact Nat.one_le_iff_ne_zero.2 fun hk0 => hA (hk0 ▸ hk)
  have hs := (equivalentLaw_hasSum w h0 h2 ξ hξ).summable
  have hsA := hs.indicator A
  have hL0 : 0 ≤ L := by
    apply tsum_nonneg
    intro k
    by_cases hk : k ∈ A
    · simpa [Set.indicator, hk] using equivalentLaw_nonneg w ξ k
    · simp [Set.indicator, hk]
  have hL1 : L ≤ 1 := by
    have hle := hsA.tsum_le_tsum (fun k => ?_) hs
    · rw [(equivalentLaw_hasSum w h0 h2 ξ hξ).tsum_eq] at hle
      exact hle
    · by_cases hk : k ∈ A
      · simp [Set.indicator, hk]
      · simpa [Set.indicator, hk] using equivalentLaw_nonneg w ξ k
  have hmean : Tendsto (fun n => expectation w n (fun P => (blockCount A P : ℝ) / n))
      (admissible w) (𝓝 L) := by
    apply tendsto_expectation_of_probability w (admissible w)
    · exact mem_inf_of_right (mem_principal_self _)
    · intro n P
      constructor
      · positivity
      · by_cases hn : n = 0
        · have hz := blockCount_le_of_pos hpos P
          subst n
          simp only [Nat.le_zero] at hz
          simp [hz]
        · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
          exact_mod_cast blockCount_le_of_pos hpos P
    · exact hL0
    · exact hL1
    · intro δ hδ
      exact blockCount_probability w h0 h2 ξ hξ A hA δ hδ
  apply hmean.congr'
  filter_upwards [] with n
  calc
    expectation w n (fun P => (blockCount A P : ℝ) / n) =
        (1 / n) * expectation w n (fun P => (blockCount A P : ℝ)) := by
      rw [← expectation_const_mul]
      congr 1
      funext P
      ring
    _ = expectation w n (fun P => (blockCount A P : ℝ)) / n := by ring

/-- The three assertions of Theorem 15. -/
theorem theorem15_proof (w : ℕ → ℝ≥0) (h0 : w 0 = 1) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    (ξ : ℝ≥0) (hξ : IsParameter w ξ) :
    (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => probability w n {P | firstBlockSize P = k})
      (admissible w) (𝓝 (k * equivalentLaw w ξ k))) ∧
    (equivalentLaw w ξ 0 < 1 → ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n => expectation w n (uniformBlockSize k))
        (admissible w) (𝓝 (equivalentLaw w ξ k / (1 - equivalentLaw w ξ 0)))) ∧
    (∀ A : Set ℕ, 0 ∉ A →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability w n
          {P | ε < |(blockCount A P : ℝ) / n - ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k|})
        (admissible w) (𝓝 0)) ∧
      Tendsto (fun n => expectation w n (fun P => (blockCount A P : ℝ)) / n)
        (admissible w) (𝓝 (∑' k : ℕ, A.indicator (equivalentLaw w ξ) k))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact firstBlockSize_convergence w h0 h2 ξ hξ k
  · intro hr k hk
    exact uniformBlockSize_convergence w h0 h2 ξ hξ hr hk
  · intro A hA
    exact ⟨fun ε hε => blockCount_probability w h0 h2 ξ hξ A hA ε hε,
      blockCount_mean w h0 h2 ξ hξ A hA⟩

end SimplyGeneratedNoncrossingPartitions.Theorem15
