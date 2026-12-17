/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
public import BGW.Tree.DegreeCount

/-! # Exact root-degree bias and its convergence consequence -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.RootBias

private def rootMass (w : ℕ → ℝ≥0) (N k : ℕ) : ℝ≥0∞ :=
  ∑ t : SizedTree N, PlaneTree.weight (fun d => (w d : ℝ≥0∞)) t.1 *
    if t.1.rootDegree = k then 1 else 0

private def countMass (w : ℕ → ℝ≥0) (N k : ℕ) : ℝ≥0∞ :=
  ∑ t : SizedTree N, PlaneTree.weight (fun d => (w d : ℝ≥0∞)) t.1 * t.1.degrees.count k

private theorem weight_coe (w : ℕ → ℝ≥0) (t : PlaneTree) :
    PlaneTree.weight (fun k => (w k : ℝ≥0∞)) t = (treeWeight w t : ℝ≥0∞) := by
  simp only [PlaneTree.weight, treeWeight]
  generalize t.degrees = ds
  induction ds with
  | nil => simp
  | cons d ds ih => simp [ih]

private theorem sum_sized_eq_tsum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (N : ℕ) (f : PlaneTree → α) :
    (∑ t : SizedTree N, f t.1) = ∑' t : PlaneTree, if t.size = N then f t else 0 := by
  rw [show (∑ t : SizedTree N, f t.1) = ∑' t : SizedTree N, f t.1 from
    (tsum_fintype _).symm]
  change (∑' t : {t : PlaneTree // t.size = N}, f t.1) = _
  refine (tsum_subtype {t : PlaneTree | t.size = N} f).trans ?_
  apply tsum_congr
  intro t
  by_cases h : t.size = N <;> simp [Set.indicator, h]

private theorem rootMass_tsum (w : ℕ → ℝ≥0) (N k : ℕ) :
    rootMass w N k = ∑' t : PlaneTree,
      if t.size = N ∧ t.rootDegree = k then
        PlaneTree.weight (fun d => (w d : ℝ≥0∞)) t else 0 := by
  unfold rootMass
  refine (sum_sized_eq_tsum N (fun t =>
    PlaneTree.weight (fun d => (w d : ℝ≥0∞)) t *
      if t.rootDegree = k then 1 else 0)).trans ?_
  apply tsum_congr
  intro t
  by_cases hs : t.size = N
  · by_cases hk : t.rootDegree = k <;> simp [hs, hk]
  · simp [hs]


private theorem rootMass_eq (w : ℕ → ℝ≥0) {N k : ℕ} (hN : 1 ≤ N) :
    rootMass w N k = (w k : ℝ≥0∞) *
      forestWeight (fun d => (w d : ℝ≥0∞)) k (N - 1) := by
  rw [rootMass_tsum]
  calc
    _ = ∑' ts : List PlaneTree,
        if (PlaneTree.node ts).size = N ∧ (PlaneTree.node ts).rootDegree = k then
          PlaneTree.weight (fun d => (w d : ℝ≥0∞)) (PlaneTree.node ts) else 0 :=
      (PlaneTree.equivChildren.symm.tsum_eq _).symm
    _ = _ := by
      unfold forestWeight
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro ts
      by_cases h : ts.length = k ∧ PlaneForest.size ts = N - 1
      · obtain ⟨hlen, hsize⟩ := h
        have hsizeN : (PlaneTree.node ts).size = N := by
          simp only [PlaneTree.size_node]
          change 1 + PlaneForest.size ts = N
          omega
        simp [hlen, hsize, hsizeN, PlaneTree.weight_node]
      · have hcond : ¬((PlaneTree.node ts).size = N ∧
            (PlaneTree.node ts).rootDegree = k) := by
          intro hc
          apply h
          have hlen : ts.length = k := by simpa using hc.2
          refine ⟨hlen, ?_⟩
          have hsizeN := hc.1
          simp only [PlaneTree.size_node] at hsizeN
          change PlaneForest.size ts = N - 1
          change 1 + PlaneForest.size ts = N at hsizeN
          omega
        rw [ite_eq_right hcond, ite_eq_right h, mul_zero]


private def firstStep (k : ℕ) : ℤ := (k : ℤ) - 1

private def headTest (k : ℕ) (x : List ℤ) : ℝ≥0∞ :=
  if x.head? = some (firstStep k) then 1 else 0

private theorem sum_rotate_headTest (l : List ℤ) (k n : ℕ) (hlen : l.length = n) :
    (∑ i : Fin n, headTest k (l.rotate i)) = l.count (firstStep k) := by
  subst n
  simp only [headTest]
  rw [Finset.sum_boole]
  let v : List.Vector ℤ l.length := List.Vector.ofFn (fun i => l[i])
  have hv : v.toList = l := by simp [v]
  have hi (i : Fin l.length) :
      (l.rotate i).head? = some (firstStep k) ↔ v.get i = firstStep k := by
    rw [List.head?_rotate i.isLt]
    simp [v]
  simpa only [Nat.cast_inj, hi, hv] using
    (Fin.card_filter_univ_eq_vector_get_eq_count (firstStep k) v)

private theorem countMass_eq_shift (w : ℕ → ℝ≥0) (N k : ℕ) :
    countMass w N k = ∑' q : SizedTree N × Fin N,
      PlaneTree.weight (fun d => (w d : ℝ≥0∞)) q.1.1 *
        headTest k (q.1.1.increments.rotate q.2) := by
  symm
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  simp only [tsum_fintype]
  unfold countMass
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_rotate_headTest t.1.increments k N]
  · rw [show t.1.increments.count (firstStep k) = t.1.degreeCount k from
      PlaneTree.wordDegreeCount_increments t.1 k]
    rfl
  · rw [PlaneTree.length_increments, t.2]

private theorem countMass_eq_bridgeWords (w : ℕ → ℝ≥0) (N k : ℕ) :
    countMass w N k = ∑' x : List ℤ, Set.indicator (bridgeWords N)
      (fun x => walkWeight (fun d => (w d : ℝ≥0∞)) x * headTest k x) x := by
  rw [countMass_eq_shift, tsum_shift_weight_mul]


private theorem countMass_eq_forestBridges (w : ℕ → ℝ≥0) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    countMass w N k = (w k : ℝ≥0∞) * ∑' x : List ℤ,
      Set.indicator (forestBridgeWords k (N - 1)) (walkWeight fun d => (w d : ℝ≥0∞)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [Nat.succ_sub_one]
  rw [countMass_eq_bridgeWords, tsum_bridgeWords_walkWeight_mul,
    tsum_forestBridgeWords_walkWeight]
  have hhead (a : ℕ) (η : Fin m → ℕ) :
      headTest k (stepWord (Fin.cons a η)) = if a = k then 1 else 0 := by
    by_cases ha : a = k
    · subst a
      simp [headTest, firstStep, stepWord, List.ofFn_succ]
    · have hz : (a : ℤ) - 1 ≠ (k : ℤ) - 1 := by omega
      simp [headTest, firstStep, stepWord, List.ofFn_succ, ha, hz]
  have hbridge (η : Fin m → ℕ) :
      Fin.cons k η ∈ countBridges (m + 1) ↔ η ∈ countForestBridges k m := by
    change (∑ i, Fin.cons k η i) + 1 = m + 1 ↔ (∑ i, η i) + k = m
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
  calc
    _ = ∑' q : ℕ × (Fin m → ℕ),
        Set.indicator (countBridges (m + 1))
          (fun ω => (∏ i, (w (ω i) : ℝ≥0∞)) * headTest k (stepWord ω))
          (Fin.cons q.1 q.2) := (e.tsum_eq _).symm
    _ = _ := by
      rw [ENNReal.tsum_prod']
      rw [tsum_eq_single k]
      · rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro η
        by_cases hb : η ∈ countForestBridges k m
        · rw [Set.indicator_of_mem ((hbridge η).mpr hb), Set.indicator_of_mem hb]
          simp [hhead, Fin.prod_univ_succ]
        · rw [Set.indicator_of_notMem (mt (hbridge η).mp hb), Set.indicator_of_notMem hb,
            mul_zero]
      · intro a ha
        refine ENNReal.tsum_eq_zero.mpr fun η => ?_
        by_cases hb : Fin.cons a η ∈ countBridges (m + 1)
        · rw [Set.indicator_of_mem hb]
          simp [hhead, ha]
        · rw [Set.indicator_of_notMem hb]


private theorem weight_ne_top (w : ℕ → ℝ≥0) (t : PlaneTree) :
    PlaneTree.weight (fun d => (w d : ℝ≥0∞)) t ≠ ∞ := by
  rw [weight_coe]
  exact ENNReal.coe_ne_top

private theorem weighted_root_bias (w : ℕ → ℝ≥0) {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((N - 1 : ℕ) : ℝ≥0∞) * rootMass w N k = (k : ℝ≥0∞) * countMass w N k := by
  rw [rootMass_eq w hN, countMass_eq_forestBridges w hN]
  calc
    _ = (w k : ℝ≥0∞) * (((N - 1 : ℕ) : ℝ≥0∞) *
        forestWeight (fun d => (w d : ℝ≥0∞)) k (N - 1)) := by ac_rfl
    _ = _ := by rw [natCast_mul_forestWeight _ hk]
    _ = _ := by ac_rfl

private theorem rootMass_real (w : ℕ → ℝ≥0) {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((N : ℝ) - 1) * (rootMass w N k).toReal = (k : ℝ) * (countMass w N k).toReal := by
  have h := congrArg ENNReal.toReal (weighted_root_bias w hN hk)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub hN, Nat.cast_one] using h

private theorem treeExpectation_root_eq (w : ℕ → ℝ≥0) (N k : ℕ) :
    treeExpectation w N ({t | t.rootDegree = k}.indicator 1) =
      (rootMass w N k).toReal / (treePartitionFunction w N : ℝ) := by
  unfold treeExpectation rootMass
  rw [ENNReal.toReal_sum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    rw [ENNReal.toReal_mul, weight_coe]
    by_cases h : t.1.rootDegree = k <;>
      simp [treeLaw, h, div_eq_mul_inv, mul_comm]
  · intro t _
    exact ENNReal.mul_ne_top (weight_ne_top w t.1) (by split_ifs <;> simp)

private theorem treeExpectation_count_eq (w : ℕ → ℝ≥0) (N k : ℕ) :
    treeExpectation w N (fun t => (t.degrees.count k : ℝ)) =
      (countMass w N k).toReal / (treePartitionFunction w N : ℝ) := by
  unfold treeExpectation countMass
  rw [ENNReal.toReal_sum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    simp [treeLaw, weight_coe, div_eq_mul_inv, mul_comm, mul_assoc]
  · intro t _
    exact ENNReal.mul_ne_top (weight_ne_top w t.1) (ENNReal.natCast_ne_top _)

private theorem rootDegree_ne_zero {t : PlaneTree} {N : ℕ} (ht : t.size = N) (hN : 2 ≤ N) :
    t.rootDegree ≠ 0 := by
  intro h
  have hc : t.children = [] := by simpa [PlaneTree.rootDegree] using h
  have htleaf : t = PlaneTree.leaf := by
    rw [← PlaneTree.node_children t, hc]
    rfl
  rw [htleaf, PlaneTree.size_leaf] at ht
  omega

/-- The root-degree probability is the size-biased mean degree count, also at zero normalizer. -/
theorem rootDegree_probability_eq_mean_count (w : ℕ → ℝ≥0) (N k : ℕ) (hN : 2 ≤ N) :
    treeExpectation w N ({t | t.rootDegree = k}.indicator 1) =
      (k : ℝ) / ((N : ℝ) - 1) *
        treeExpectation w N (fun t => (t.degrees.count k : ℝ)) := by
  by_cases hk : k = 0
  · subst k
    rw [treeExpectation_root_eq]
    have hm : rootMass w N 0 = 0 := by
      unfold rootMass
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right (rootDegree_ne_zero t.2 hN), mul_zero]
    simp [hm]
  · rw [treeExpectation_root_eq, treeExpectation_count_eq]
    have hr := rootMass_real w (by omega : 1 ≤ N) (by omega : 1 ≤ k)
    have hd : (N : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      linarith
    calc
      _ = (((N : ℝ) - 1) * (rootMass w N k).toReal) /
          (((N : ℝ) - 1) * (treePartitionFunction w N : ℝ)) := (mul_div_mul_left _ _ hd).symm
      _ = ((k : ℝ) * (countMass w N k).toReal) /
          (((N : ℝ) - 1) * (treePartitionFunction w N : ℝ)) := by rw [hr]
      _ = _ := mul_div_mul_comm _ _ _ _


private theorem treeExpectation_mono (w : ℕ → ℝ≥0) (N : ℕ) (F G : PlaneTree → ℝ)
    (h : ∀ t : SizedTree N, F t.1 ≤ G t.1) : treeExpectation w N F ≤ treeExpectation w N G :=
  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (by positivity)

private theorem abs_treeExpectation_le (w : ℕ → ℝ≥0) (N : ℕ) (F : PlaneTree → ℝ) :
    |treeExpectation w N F| ≤ treeExpectation w N (fun t => |F t|) := by
  unfold treeExpectation
  calc
    |∑ t : SizedTree N, (treeLaw w N t.1 : ℝ) * F t.1| ≤
        ∑ t : SizedTree N, |(treeLaw w N t.1 : ℝ) * F t.1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (treeLaw w N t.1 : ℝ))]

private theorem treeExpectation_affine (w : ℕ → ℝ≥0) (N : ℕ) (a M : ℝ)
    (F : PlaneTree → ℝ) :
    treeExpectation w N (fun t => a + M * F t) =
      a * treeExpectation w N (fun _ => 1) + M * treeExpectation w N F := by
  simp only [treeExpectation, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem treeExpectation_one_le_one (w : ℕ → ℝ≥0) (N : ℕ) :
    treeExpectation w N (fun _ => 1) ≤ 1 := by
  by_cases hZ : treePartitionFunction w N = 0
  · simp [treeExpectation, treeLaw, hZ]
  · have hsum : ∑ t : SizedTree N, treeLaw w N t.1 = 1 := by
      unfold treeLaw
      rw [← Finset.sum_div]
      change treePartitionFunction w N / treePartitionFunction w N = 1
      exact div_self hZ
    have hreal : treeExpectation w N (fun _ => 1) = 1 := by
      unfold treeExpectation
      simp only [mul_one]
      exact_mod_cast hsum
    exact hreal.le

private theorem treeExpectation_one_of_ne_zero (w : ℕ → ℝ≥0) (N : ℕ)
    (hZ : treePartitionFunction w N ≠ 0) : treeExpectation w N (fun _ => 1) = 1 := by
  have hsum : ∑ t : SizedTree N, treeLaw w N t.1 = 1 := by
    unfold treeLaw
    rw [← Finset.sum_div]
    change treePartitionFunction w N / treePartitionFunction w N = 1
    exact div_self hZ
  unfold treeExpectation
  simp only [mul_one]
  exact_mod_cast hsum

private theorem degree_proportion_le_one (t : PlaneTree) (k n : ℕ) (ht : t.size = n) :
    (t.degrees.count k : ℝ) ≤ n := by
  have hc : t.degrees.count k ≤ n := by
    change t.degreeCount k ≤ n
    rw [← ht]
    exact PlaneTree.degreeCount_le_size t k
  exact_mod_cast hc

private theorem degree_proportion_abs_le (t : PlaneTree) (k n : ℕ) (ht : t.size = n) :
    |(t.degrees.count k : ℝ) / n| ≤ 1 := by
  have hn : 0 < n := by rw [← ht]; exact PlaneTree.size_pos t
  rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
  exact (div_le_one (by exact_mod_cast hn : 0 < (n : ℝ))).2 (degree_proportion_le_one t k n ht)

private theorem pointwise_abs_sub_bound (t : PlaneTree) (k n : ℕ) (c ε : ℝ)
    (ht : t.size = n) (hε : 0 < ε) :
    |(t.degrees.count k : ℝ) / n - c| ≤ ε + (1 + |c|) *
      (if ε < |(t.degrees.count k : ℝ) / n - c| then 1 else 0) := by
  by_cases h : ε < |(t.degrees.count k : ℝ) / n - c|
  · rw [ite_eq_left h, mul_one]
    calc
      _ ≤ |(t.degrees.count k : ℝ) / n| + |c| := abs_sub _ _
      _ ≤ 1 + |c| := add_le_add (degree_proportion_abs_le t k n ht) (le_refl |c|)
      _ ≤ ε + (1 + |c|) := by linarith
  · rw [ite_eq_right h, mul_zero, add_zero]
    exact le_of_not_gt h

private theorem mean_abs_bound (w : ℕ → ℝ≥0) (k : ℕ) (c ε : ℝ) (hε : 0 < ε)
    {N : ℕ} :
    |treeExpectation w N (fun t => (t.degrees.count k : ℝ) / N - c)| ≤
      ε + (1 + |c|) * treeExpectation w N
        ({t | ε < |(t.degrees.count k : ℝ) / N - c|}.indicator 1) := by
  calc
    _ ≤ treeExpectation w N (fun t => |(t.degrees.count k : ℝ) / N - c|) :=
      abs_treeExpectation_le _ _ _
    _ ≤ treeExpectation w N (fun t => ε + (1 + |c|) *
        ({t | ε < |(t.degrees.count k : ℝ) / N - c|}.indicator 1) t) := by
      apply treeExpectation_mono
      intro t
      simpa only [Set.indicator, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero, Pi.one_apply] using
        pointwise_abs_sub_bound t.1 k N c ε t.2 hε
    _ = ε * treeExpectation w N (fun _ => 1) + (1 + |c|) *
        treeExpectation w N ({t | ε < |(t.degrees.count k : ℝ) / N - c|}.indicator 1) :=
      treeExpectation_affine _ _ _ _ _
    _ ≤ _ := by
      exact add_le_add (mul_le_of_le_one_right hε.le (treeExpectation_one_le_one w N))
        (le_refl _)

private theorem eventually_two_le (w : ℕ → ℝ≥0) : ∀ᶠ N in treeAdmissible w, 2 ≤ N :=
  (eventually_ge_atTop 2).filter_mono inf_le_left

private theorem eventually_partition_ne_zero (w : ℕ → ℝ≥0) :
    ∀ᶠ N in treeAdmissible w, treePartitionFunction w N ≠ 0 := by
  have hz : ∀ᶠ N in treeAdmissible w, 0 < treePartitionFunction w N :=
    (Filter.eventually_mem_principal {N | 0 < treePartitionFunction w N}).filter_mono inf_le_right
  exact hz.mono fun _ h => ne_of_gt h

private theorem tendsto_mean_abs (w : ℕ → ℝ≥0) (k : ℕ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => treeExpectation w n
      ({t | ε < |(t.degrees.count k : ℝ) / n - c|}.indicator 1))
      (treeAdmissible w) (𝓝 0)) :
    Tendsto (fun n => |treeExpectation w n
      (fun t => (t.degrees.count k : ℝ) / n - c)|) (treeAdmissible w) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hscaled : Tendsto (fun n => ε + (1 + |c|) * treeExpectation w n
      ({t | ε < |(t.degrees.count k : ℝ) / n - c|}.indicator 1))
      (treeAdmissible w) (𝓝 ε) := by
    simpa using tendsto_const_nhds.add ((h ε hε).const_mul (1 + |c|))
  filter_upwards [eventually_two_le w,
    hscaled.eventually_lt_const (show ε < δ by dsimp [ε]; linarith)] with n hn hlt
  have hnonneg : 0 ≤ |treeExpectation w n
      (fun t => (t.degrees.count k : ℝ) / n - c)| := abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact (mean_abs_bound w k c ε hε).trans_lt hlt

private theorem tendsto_mean_sub (w : ℕ → ℝ≥0) (k : ℕ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => treeExpectation w n
      ({t | ε < |(t.degrees.count k : ℝ) / n - c|}.indicator 1))
      (treeAdmissible w) (𝓝 0)) :
    Tendsto (fun n => treeExpectation w n
      (fun t => (t.degrees.count k : ℝ) / n - c)) (treeAdmissible w) (𝓝 0) := by
  have ha := Metric.tendsto_nhds.mp (tendsto_mean_abs w k c h)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [ha δ hδ] with n hn
  simpa [Real.dist_eq] using hn

private theorem tendsto_mean_proportion (w : ℕ → ℝ≥0) (k : ℕ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => treeExpectation w n
      ({t | ε < |(t.degrees.count k : ℝ) / n - c|}.indicator 1))
      (treeAdmissible w) (𝓝 0)) :
    Tendsto (fun n => treeExpectation w n
      (fun t => (t.degrees.count k : ℝ) / n)) (treeAdmissible w) (𝓝 c) := by
  have hc := tendsto_mean_sub w k c h
  rw [Metric.tendsto_nhds] at hc ⊢
  intro δ hδ
  filter_upwards [hc δ hδ, eventually_partition_ne_zero w] with n hn hZ
  have heq : treeExpectation w n (fun t => (t.degrees.count k : ℝ) / n - c) =
      treeExpectation w n (fun t => (t.degrees.count k : ℝ) / n) - c := by
    have haff := treeExpectation_affine w n (-c) 1
      (fun t => (t.degrees.count k : ℝ) / n)
    rw [treeExpectation_one_of_ne_zero w n hZ] at haff
    simpa [sub_eq_add_neg, add_comm] using haff
  simpa [Real.dist_eq, heq] using hn

private theorem tendsto_degree_ratio (w : ℕ → ℝ≥0) :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) (treeAdmissible w) (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) (treeAdmissible w) (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.mono_left inf_le_left
  have hden : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / n) (treeAdmissible w) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hdiv : Tendsto (fun n : ℕ => 1 / (1 - (1 : ℝ) / n))
      (treeAdmissible w) (𝓝 1) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) (treeAdmissible w) (𝓝 1) := tendsto_const_nhds
    have hh : Tendsto ((fun _ : ℕ => (1 : ℝ)) / fun n : ℕ => 1 - (1 : ℝ) / n)
        (treeAdmissible w) (𝓝 1) := by
      simpa using hone.div hden (by norm_num : (1 : ℝ) ≠ 0)
    exact hh.congr' (Filter.Eventually.of_forall fun n => rfl)
  apply hdiv.congr'
  filter_upwards [eventually_two_le w] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  field_simp

/-- If the degree proportion converges to `c` in probability, the root-degree probability
converges to `k * c`. -/
theorem tendsto_rootDegree_probability (w : ℕ → ℝ≥0) (k : ℕ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => treeExpectation w n
      ({t | ε < |(t.degrees.count k : ℝ) / n - c|}.indicator 1))
      (treeAdmissible w) (𝓝 0)) :
    Tendsto (fun n => treeExpectation w n ({t | t.rootDegree = k}.indicator 1))
      (treeAdmissible w) (𝓝 (k * c)) := by
  have hm := tendsto_mean_proportion w k c h
  have hf := (tendsto_degree_ratio w).const_mul (k : ℝ)
  have hp : Tendsto (fun n : ℕ => (k : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) *
      treeExpectation w n (fun t => (t.degrees.count k : ℝ) / n))
      (treeAdmissible w) (𝓝 ((k : ℝ) * c)) := by
    simpa [mul_assoc] using hf.mul hm
  apply hp.congr'
  filter_upwards [eventually_two_le w] with n hn
  rw [rootDegree_probability_eq_mean_count w n k hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc : treeExpectation w n (fun t => (t.degrees.count k : ℝ)) =
      n * treeExpectation w n (fun t => (t.degrees.count k : ℝ) / n) := by
    unfold treeExpectation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    field_simp
  rw [hc]
  ring

end SimplyGeneratedNoncrossingPartitions.RootBias
