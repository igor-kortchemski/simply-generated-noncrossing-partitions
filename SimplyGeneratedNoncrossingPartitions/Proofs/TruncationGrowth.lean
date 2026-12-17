/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.TreeStatements
import SimplyGeneratedNoncrossingPartitions.Proofs.FiniteCriticalGrowth
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Finite truncations and logarithmic growth -/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace SimplyGeneratedNoncrossingPartitions.TruncationGrowth

open Parameter FiniteCriticalGrowth ConditionedTreeTransport

/-- Keep the weights at degrees strictly below the cutoff. -/
def truncate (w : ℕ → ℝ≥0) (m k : ℕ) : ℝ≥0 := if k < m then w k else 0

/-- Every truncation has finite support. -/
theorem truncate_support_finite (w : ℕ → ℝ≥0) (m : ℕ) :
    (Function.support (truncate w m)).Finite := by
  refine (Finset.range m).finite_toSet.subset ?_
  intro k hk
  by_contra hn
  exact hk (ite_eq_right (by simpa using hn))

/-- The gcd of the positive degrees below the cutoff. -/
noncomputable def truncationSpan (w : ℕ → ℝ≥0) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter fun k => 0 < w k).gcd id

/-- Divisibility by the truncated gcd tests divisibility on its support. -/
theorem dvd_truncationSpan (w : ℕ → ℝ≥0) (m e : ℕ) :
    e ∣ truncationSpan w m ↔ ∀ k, 0 < truncate w m k → e ∣ k := by
  classical
  rw [truncationSpan, Finset.dvd_gcd_iff]
  simp only [Finset.mem_filter, Finset.mem_range, id_eq]
  constructor
  · intro h k hk
    by_cases hkm : k < m
    · exact h k ⟨hkm, by simpa [truncate, hkm] using hk⟩
    · simp [truncate, hkm] at hk
  · rintro h k ⟨hkm, hk⟩
    exact h k (by simpa [truncate, hkm] using hk)

/-- After a positive branching degree is included, the truncated gcd eventually stabilizes
at a common divisor of the full support. -/
theorem exists_stableSpan (w : ℕ → ℝ≥0) {j : ℕ} (hj : 0 < j) (hwj : 0 < w j) :
    ∃ m₀ : ℕ, j < m₀ ∧ (∀ m ≥ m₀, truncationSpan w m = truncationSpan w m₀) ∧
      ∀ k, 0 < w k → truncationSpan w m₀ ∣ k := by
  classical
  have hex : ∃ d, ∃ m, j < m ∧ truncationSpan w m = d := ⟨_, j + 1, by omega, rfl⟩
  obtain ⟨m₀, hjm, hm₀⟩ := Nat.find_spec hex
  have hstable (m : ℕ) (hm : m₀ ≤ m) : truncationSpan w m = truncationSpan w m₀ := by
    have hmj := hjm.trans_le hm
    have hdpos : 0 < truncationSpan w m₀ := by
      have hdvd := (dvd_truncationSpan w m₀ _).1 dvd_rfl j (by simpa [truncate, hjm] using hwj)
      exact Nat.pos_of_dvd_of_pos hdvd hj
    have hdvd : truncationSpan w m ∣ truncationSpan w m₀ := by
      apply (dvd_truncationSpan w m₀ _).2
      intro k hk
      have hkm : k < m₀ := by by_contra h; simp [truncate, h] at hk
      have hkm' := hkm.trans_le hm
      exact (dvd_truncationSpan w m _).1 dvd_rfl k (by simpa [truncate, hkm, hkm'] using hk)
    exact le_antisymm (Nat.le_of_dvd hdpos hdvd)
      (hm₀ ▸ Nat.find_min' hex ⟨m, hmj, rfl⟩)
  refine ⟨m₀, hjm, hstable, fun k hk => ?_⟩
  let m := max m₀ (k + 1)
  have hkm : k < m := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  rw [← hstable m (le_max_left _ _)]
  exact (dvd_truncationSpan w m _).1 dvd_rfl k (by simpa [truncate, hkm] using hk)

/-- A common divisor of all positive degrees divides the size minus one of every positive tree. -/
theorem tree_lattice_of_pos {w : ℕ → ℝ≥0} {d n : ℕ}
    (hd : ∀ k, 0 < w k → d ∣ k) (hn : 0 < treePartitionFunction w n) :
    d ∣ n - 1 := by
  obtain ⟨t, _, ht⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => bot_le)).1 hn
  have halls : ∀ k ∈ t.val.degrees, d ∣ k := by
    intro k hk
    apply hd
    by_contra hnw
    have hz : w k = 0 := le_antisymm (le_of_not_gt hnw) bot_le
    have hm : 0 ∈ t.val.degrees.map w := List.mem_map.2 ⟨k, hk, hz⟩
    exact ht.ne' (List.prod_eq_zero hm)
  have hsum : ∀ l : List ℕ, (∀ k ∈ l, d ∣ k) → d ∣ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons k ks ih =>
      intro h
      exact dvd_add (h k (by simp)) (ih fun j hj => h j (by simp [hj]))
  have hdegrees := t.val.sum_degrees_add_one
  rw [t.property] at hdegrees
  rw [show n - 1 = t.val.degrees.sum by omega]
  exact hsum _ halls

/-- Pointwise comparison of weights gives comparison of the tree partition functions. -/
theorem treePartitionFunction_mono {v w : ℕ → ℝ≥0} (h : v ≤ w) (n : ℕ) :
    treePartitionFunction v n ≤ treePartitionFunction w n := by
  apply Finset.sum_le_sum
  intro t _
  exact List.prod_map_le_prod_map₀ v w (fun _ _ => bot_le) (fun k _ => h k)

private theorem truncate_le (w : ℕ → ℝ≥0) (m : ℕ) : truncate w m ≤ w := by
  intro k
  by_cases hk : k < m <;> simp [truncate, hk]

private theorem truncate_mono (w : ℕ → ℝ≥0) : Monotone (truncate w) := by
  intro m M h k
  by_cases hk : k < m
  · simp [truncate, hk, hk.trans_le h]
  · simp [truncate, hk]

private theorem radius_truncate (w : ℕ → ℝ≥0) (m : ℕ) : radius (truncate w m) = ∞ := by
  have h : (fun k : ℕ => (truncate w m k : ℝ≥0∞) ^ (1 / (k : ℝ))) =ᶠ[atTop]
      fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop (max 1 m)] with k hk
    have hk0 : 0 < k := (le_max_left 1 m).trans hk
    simp [truncate, not_lt_of_ge ((le_max_right 1 m).trans hk), hk0]
  rw [radius, limsup_congr h, limsup_const, ENNReal.inv_zero]

private theorem remainder_mono_weight {v w : ℕ → ℝ≥0} (h : v ≤ w) (x : ℝ≥0) :
    remainder v x ≤ remainder w x := by
  apply ENNReal.tsum_le_tsum
  intro k
  gcongr
  exact h k

private theorem remainder_mono_point (w : ℕ → ℝ≥0) : Monotone (remainder w) :=
  fun _ _ _ => ENNReal.tsum_le_tsum fun _ => by gcongr

private theorem remainder_strict {w : ℕ → ℝ≥0} (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    {x y : ℝ≥0} (hxy : x < y) (hx : remainder w x ≠ ∞) :
    remainder w x < remainder w y := by
  obtain ⟨k, hk, hwk⟩ := h2
  apply ENNReal.tsum_lt_tsum hx (i := k)
  · intro j
    gcongr
  · apply ENNReal.mul_lt_mul_right
    · exact mul_ne_zero (by exact_mod_cast (Nat.sub_pos_of_lt hk).ne') (by exact_mod_cast hwk.ne')
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
    · exact ENNReal.pow_lt_pow_left (by omega) (by exact_mod_cast hxy)

private theorem remainder_add_phi (w : ℕ → ℝ≥0) (x : ℝ≥0) :
    remainder w x + phi w x = firstMoment w x + w 0 := by
  have hzero : (∑' k : ℕ, if k = 0 then (w 0 : ℝ≥0∞) else 0) = w 0 :=
    tsum_ite_eq 0 _
  rw [remainder, phi, firstMoment, ← hzero, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  congr 1
  funext k
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, ENNReal.coe_natCast, Nat.cast_succ, Nat.succ_ne_zero,
      ite_false, add_zero, add_mul, one_mul]

private theorem remainder_le_at_parameter (w : ℕ → ℝ≥0) (h0 : 0 < w 0) {ξ : ℝ≥0}
    (hξ : IsParameter w ξ) : remainder w ξ ≤ (w 0 : ℝ≥0∞) := by
  obtain ⟨hp0, hp, _, hψ⟩ := phi_firstMoment_isParameter w h0 hξ
  have hψ' : firstMoment w ξ / phi w ξ ≤ 1 := by
    change psi w ξ ≤ 1
    rw [hψ]
    exact min_le_right _ _
  have hm := (ENNReal.div_le_iff hp0.ne' hp.ne).1 hψ'
  have h : remainder w ξ + phi w ξ ≤ (w 0 : ℝ≥0∞) + phi w ξ := by
    rw [remainder_add_phi, add_comm _ (phi w ξ)]
    exact add_le_add_left (by simpa using hm) _
  exact (ENNReal.add_le_add_iff_right hp.ne).1 h

private theorem radius_ge_of_phi_finite (w : ℕ → ℝ≥0) (x : ℝ≥0) (hx : phi w x ≠ ∞) :
    (x : ℝ≥0∞) ≤ radius w := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ))
  have hr : p.radius = radius w := by
    apply inv_injective
    rw [FormalMultilinearSeries.radius_inv_eq_limsup]
    have hc (n : ℕ) : ‖p n‖₊ = w n := by
      apply NNReal.eq
      simp [p]
    simp only [radius, inv_inv, hc]
    congr 1
    funext n
    exact ENNReal.coe_rpow_of_nonneg _ (by positivity)
  rw [← hr]
  apply p.le_radius_of_summable
  simpa [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg,
    ENNReal.toReal_mul, ENNReal.toReal_pow] using (ENNReal.hasSum_toReal hx).summable

private theorem phi_le_remainder_add (w : ℕ → ℝ≥0) (y : ℝ≥0) :
    phi w y ≤ remainder w y + ((w 0 : ℝ≥0∞) + (w 1 : ℝ≥0∞) * y) := by
  let a : ℕ → ℝ≥0∞ := fun k => (w k : ℝ≥0∞) * (y : ℝ≥0∞) ^ k
  have h0 : (∑' k : ℕ, if k = 0 then a 0 else 0) = a 0 := tsum_ite_eq 0 _
  have h1 : (∑' k : ℕ, if k = 1 then a 1 else 0) = a 1 := tsum_ite_eq 1 _
  have he : (w 0 : ℝ≥0∞) + (w 1 : ℝ≥0∞) * y = a 0 + a 1 := by simp [a]
  rw [he]
  change (∑' k, a k) ≤ remainder w y + (a 0 + a 1)
  rw [remainder, ← h0, ← h1, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro k
  rcases k with _ | _ | k
  · simp [a]
  · simp [a]
  · have hk : (1 : ℝ≥0∞) ≤ (((k + 2 - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (show 1 ≤ k + 2 - 1 by omega)
    simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ite_false, add_zero]
    simpa only [a, one_mul] using mul_le_mul' (mul_le_mul' hk (le_refl (w (k + 2) : ℝ≥0∞)))
      (le_refl ((y : ℝ≥0∞) ^ (k + 2)))

private theorem remainder_gt_above_parameter (w : ℕ → ℝ≥0) (h0 : 0 < w 0)
    (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) {ξ y : ℝ≥0} (hξ : IsParameter w ξ) (hy : ξ < y) :
    (w 0 : ℝ≥0∞) < remainder w y := by
  obtain ⟨_, hp, hm, _⟩ := phi_firstMoment_isParameter w h0 hξ
  rcases hξ with hξ | hξ
  · have he := (psi_eq_one_iff w ξ h0 hp.ne hm.ne).1 hξ.2.2.2
    rw [← he]
    exact remainder_strict h2 hy (he ▸ ENNReal.coe_ne_top)
  · by_contra! h
    have hr : radius w < (y : ℝ≥0∞) := hξ.2 ▸ (by exact_mod_cast hy :
      (ξ : ℝ≥0∞) < (y : ℝ≥0∞))
    have hφ : phi w y ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top h,
        ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
          ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩⟩)
      (phi_le_remainder_add w y)
    exact hr.not_ge (radius_ge_of_phi_finite w y hφ)

private theorem tendsto_truncate_sum (w : ℕ → ℝ≥0) (f : ℕ → ℝ≥0 → ℝ≥0∞)
    (hf : ∀ k, f k 0 = 0) :
    Tendsto (fun m => ∑' k, f k (truncate w m k)) atTop (𝓝 (∑' k, f k (w k))) := by
  refine (ENNReal.tendsto_nat_tsum (fun k => f k (w k))).congr fun m => ?_
  rw [tsum_eq_sum (s := Finset.range m)]
  · exact Finset.sum_congr rfl fun k hk => by simp [truncate, Finset.mem_range.1 hk]
  · intro k hk
    simpa [truncate, show ¬ k < m from fun h => hk (Finset.mem_range.2 h)] using hf k

private theorem critical_truncate (w : ℕ → ℝ≥0) (h0 : 0 < w 0)
    {j m : ℕ} (hj : 2 ≤ j) (hwj : 0 < w j) (hm : j < m) :
    ∃ x : ℝ≥0, 0 < x ∧ psi (truncate w m) x = 1 := by
  have h0' : 0 < truncate w m 0 := by simpa [truncate, show 0 < m by omega] using h0
  have h2' : ∃ k, 2 ≤ k ∧ 0 < truncate w m k :=
    ⟨j, hj, by simpa [truncate, hm] using hwj⟩
  obtain ⟨x, hx, _⟩ := (existsUnique_isParameter_proof _ h0' h2').1
  rcases hx with hx | hx
  · exact ⟨x, hx.2.1, hx.2.2.2⟩
  · rw [radius_truncate] at hx
    exact (ENNReal.coe_ne_top hx.2).elim

/-- The critical points of finite truncations decrease to the full parameter on the tail
where a branching degree has already been included. -/
theorem exists_truncationParameters (w : ℕ → ℝ≥0) (h0 : 0 < w 0) {j : ℕ}
    (hj : 2 ≤ j) (hwj : 0 < w j) {ξ : ℝ≥0} (hξ : IsParameter w ξ) :
    ∃ x : ℕ → ℝ≥0, (∀ m, j < m → 0 < x m ∧ psi (truncate w m) (x m) = 1) ∧
      (∀ m, j < m → ξ ≤ x m) ∧ AntitoneOn x {m | j < m} ∧ Tendsto x atTop (𝓝 ξ) := by
  classical
  have hp (m : ℕ) := critical_truncate w h0 hj hwj (m := m)
  let x (m : ℕ) := if h : j < m then (hp m h).choose else ξ
  have hx (m : ℕ) (hm : j < m) : 0 < x m ∧ psi (truncate w m) (x m) = 1 := by
    simpa only [x, dite_eq_left hm] using (hp m hm).choose_spec
  have he (m : ℕ) (hm : j < m) : remainder (truncate w m) (x m) = (w 0 : ℝ≥0∞) := by
    have h0' : truncate w m 0 = w 0 := ite_eq_left (by omega)
    have hfin := truncate_support_finite w m
    exact ((psi_eq_one_iff _ _ (h0'.symm ▸ h0) (finiteSupport_phi_ne_top _ hfin _)
      (finiteSupport_firstMoment_ne_top _ hfin _)).1 (hx m hm).2).trans (congrArg _ h0')
  have hs (m : ℕ) (hm : j < m) : ∃ k, 2 ≤ k ∧ 0 < truncate w m k :=
    ⟨j, hj, by simpa [truncate, hm] using hwj⟩
  have hξx (m : ℕ) (hm : j < m) : ξ ≤ x m := by
    by_contra! h
    have hlt := remainder_strict (hs m hm) h (he m hm ▸ ENNReal.coe_ne_top)
    rw [he m hm] at hlt
    exact hlt.not_ge ((remainder_mono_weight (truncate_le w m) ξ).trans
      (remainder_le_at_parameter w h0 hξ))
  refine ⟨x, hx, hξx, ?_, ?_⟩
  · intro m hm M hM hmM
    by_contra! h
    have hfin : remainder (truncate w M) (x m) ≠ ∞ :=
      ne_top_of_le_ne_top (he M hM ▸ ENNReal.coe_ne_top)
        (remainder_mono_point _ h.le)
    have hlt := remainder_strict (hs M hM) h hfin
    rw [he M hM] at hlt
    exact hlt.not_ge ((he m hm).symm.trans_le (remainder_mono_weight (truncate_mono w hmM) (x m)))
  · apply tendsto_order.2
    constructor
    · intro y hy
      filter_upwards [eventually_gt_atTop j] with m hm using hy.trans_le (hξx m hm)
    · intro y hy
      have hrem : Tendsto (fun m => remainder (truncate w m) y) atTop (𝓝 (remainder w y)) :=
        tendsto_truncate_sum w (fun k v =>
          (((k - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (v : ℝ≥0∞) * (y : ℝ≥0∞) ^ k) (by simp)
      have hlarge := (tendsto_order.1 hrem).1 _ (remainder_gt_above_parameter w h0
        ⟨j, hj, hwj⟩ hξ hy)
      filter_upwards [hlarge, eventually_gt_atTop j] with m hmy hm
      by_contra! h
      have hle := remainder_mono_point (truncate w m) h
      exact hmy.not_ge (hle.trans_eq (he m hm))

private theorem truncate_phi_le (w : ℕ → ℝ≥0) (m : ℕ) {x y : ℝ≥0} (h : x ≤ y) :
    phi (truncate w m) x ≤ phi (truncate w m) y := by
  apply ENNReal.tsum_le_tsum
  intro k
  gcongr

private theorem truncate_phi_tendsto (w : ℕ → ℝ≥0) (x : ℝ≥0) :
    Tendsto (fun m => phi (truncate w m) x) atTop (𝓝 (phi w x)) :=
  tendsto_truncate_sum w (fun k v => (v : ℝ≥0∞) * (x : ℝ≥0∞) ^ k) (by simp)

private theorem eventually_pos_tree (w : ℕ → ℝ≥0) :
    ∀ᶠ n in treeAdmissible w, 0 < treePartitionFunction w n :=
  (eventually_mem_principal _).filter_mono inf_le_right

/-- The probability tilt bounds the logarithmic growth from above at all admissible sizes. -/
theorem logarithmic_upper (w : ℕ → ℝ≥0) (h0 : 0 < w 0) {ξ : ℝ≥0}
    (hξ : 0 < ξ) (hφ : phi w ξ ≠ ∞) {b : ℝ} (hb : Real.log ((phi w ξ).toReal / ξ) < b) :
    ∀ᶠ n : ℕ in treeAdmissible w,
      1 / (n : ℝ) * Real.log (treePartitionFunction w n) < b := by
  let R : ℝ := (phi w ξ).toReal / ξ
  have hR : 0 < R := div_pos (ENNReal.toReal_pos (phi_ne_zero w h0 ξ) hφ) (by exact_mod_cast hξ)
  have hx : 0 < (ξ : ℝ) := by exact_mod_cast hξ
  have ht : Tendsto (fun n : ℕ => Real.log ξ / (n : ℝ) + Real.log R)
      (treeAdmissible w) (𝓝 (Real.log R)) := by
    simpa only [zero_add] using ((tendsto_const_div_atTop_nhds_zero_nat (Real.log ξ)).add
      tendsto_const_nhds).mono_left (show treeAdmissible w ≤ atTop from inf_le_left)
  filter_upwards [(tendsto_order.1 ht).2 b hb, eventually_pos_tree w,
    (eventually_gt_atTop 0).filter_mono (show treeAdmissible w ≤ atTop from inf_le_left)]
    with n hn hZ hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hbound : (treePartitionFunction w n : ℝ) ≤ (ξ : ℝ) * R ^ n := by
    rw [partition_eq_tilt w ξ h0 hξ hφ hn0]
    exact mul_le_of_le_one_right (by positivity) (pmf_partition_le_one _ n)
  have hlog := Real.log_le_log (by exact_mod_cast hZ) hbound
  rw [Real.log_mul hx.ne' (pow_ne_zero _ hR.ne'), Real.log_pow] at hlog
  refine lt_of_le_of_lt ?_ hn
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hn']
  calc
    _ ≤ Real.log ξ + (n : ℝ) * Real.log R := hlog
    _ = _ := by field_simp

/-- The finite critical truncations bound the full logarithmic growth from below
along admissible sizes. -/
theorem logarithmic_lower (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    {ξ : ℝ≥0} (hξ : IsParameter w ξ) (hξ0 : 0 < ξ)
    {a : ℝ} (ha : a < Real.log ((phi w ξ).toReal / ξ)) :
    ∀ᶠ n : ℕ in treeAdmissible w,
      a < 1 / (n : ℝ) * Real.log (treePartitionFunction w n) := by
  obtain ⟨j, hj, hwj⟩ := h2
  obtain ⟨m₀, hjm₀, hstable, hspan⟩ := exists_stableSpan w (show 0 < j by omega) hwj
  obtain ⟨x, hx, hξx, _, hlim⟩ := exists_truncationParameters w h0 hj hwj hξ
  have hφ := (phi_firstMoment_isParameter w h0 hξ).2.1.ne
  have hden : 0 < (ξ : ℝ) := by exact_mod_cast hξ0
  have hratio : Tendsto (fun m => (phi (truncate w m) ξ).toReal / (x m : ℝ))
      atTop (𝓝 ((phi w ξ).toReal / (ξ : ℝ))) :=
    ((ENNReal.tendsto_toReal hφ).comp (truncate_phi_tendsto w ξ)).div
      (continuous_subtype_val.continuousAt.tendsto.comp hlim) hden.ne'
  have hratio0 := div_pos (ENNReal.toReal_pos (phi_ne_zero w h0 ξ) hφ) hden
  have hlarge := (tendsto_order.1 (hratio.log hratio0.ne')).1 a ha
  obtain ⟨m, hm⟩ := (hlarge.and (eventually_ge_atTop m₀)).exists
  have hjm := hjm₀.trans_le hm.2
  have hv0 : 0 < truncate w m 0 := by simpa [truncate, show 0 < m by omega] using h0
  have hv2 : ∃ k, 2 ≤ k ∧ 0 < truncate w m k :=
    ⟨j, hj, by simpa [truncate, hjm] using hwj⟩
  let d := truncationSpan w m
  have hd : treeAdmissible w ≤ atTop ⊓ 𝓟 {n | d ∣ n - 1} := by
    apply le_inf inf_le_left
    apply le_principal_iff.2
    filter_upwards [eventually_pos_tree w] with n hn
    refine tree_lattice_of_pos (d := d) ?_ hn
    simpa [d, hstable m hm.2] using hspan
  have hfin := truncate_support_finite w m
  have hmono : (phi (truncate w m) ξ).toReal ≤ (phi (truncate w m) (x m)).toReal :=
    ENNReal.toReal_mono (finiteSupport_phi_ne_top _ hfin _) (truncate_phi_le w m (hξx m hjm))
  have hx0 : 0 < (x m : ℝ) := by exact_mod_cast (hx m hjm).1
  have hlog : Real.log ((phi (truncate w m) ξ).toReal / (x m : ℝ)) ≤
      Real.log ((phi (truncate w m) (x m)).toReal / (x m : ℝ)) :=
    Real.log_le_log (div_pos (ENNReal.toReal_pos (phi_ne_zero _ hv0 _)
      (finiteSupport_phi_ne_top _ hfin _)) hx0) (div_le_div_of_nonneg_right hmono hx0.le)
  obtain ⟨ht, hp⟩ := finiteSupport_treeGrowth _ hv0 hv2 hfin _ (hx m hjm).1 (hx m hjm).2 d
    (dvd_truncationSpan w m)
  filter_upwards [((tendsto_order.1 ht).1 a (hm.1.trans_le hlog)).filter_mono hd,
    hp.filter_mono hd] with n hn hnpos
  refine hn.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by positivity))
  · exact_mod_cast hnpos
  · exact_mod_cast treePartitionFunction_mono (truncate_le w m) n

end SimplyGeneratedNoncrossingPartitions.TruncationGrowth
