/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.MainStatements
public import SimplyGeneratedNoncrossingPartitions.Proofs.WeightedAllocations

/-! # Replacement estimates for zero radius of convergence -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.ZeroRadiusReplacement

open SimplyGeneratedNoncrossingPartitions.WeightedAllocations

/-- A marked position of an allocation has the prescribed entry. -/
def allocationPositions (k : ℕ) {N : ℕ} (x : Allocation N) : Finset (Fin N) :=
  Finset.univ.filter fun i => (x.1 i).val = k

/-- Membership in the marked positions characterizes the entry. -/
@[simp] theorem mem_allocationPositions (k : ℕ) {N : ℕ} (x : Allocation N) (i : Fin N) :
    i ∈ allocationPositions k x ↔ (x.1 i).val = k := by
  simp [allocationPositions]

private theorem countP_ofFn (N : ℕ) (p : ℕ → Bool) (f : Fin N → ℕ) :
    (List.ofFn f).countP p = ∑ i, if p (f i) then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.sum_univ_succ]
    simp [add_comm]

/-- The cardinality of the marked positions is the corresponding entry count. -/
theorem card_allocationPositions (k : ℕ) {N : ℕ} (x : Allocation N) :
    (allocationPositions k x).card = allocationCount k x := by
  classical
  rw [allocationCount, allocationList, List.count_eq_countP, countP_ofFn,
    allocationPositions, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp

/-- A weighted injection bounds the weight on its domain by the weight on all outputs. -/
theorem weighted_event_le_of_injection {ι κ : Type*} [Fintype ι] [Fintype κ]
    (weight : ι → ℝ≥0) (total : κ → ℝ≥0) (event : Finset ι)
    (output : ι → κ) (multiplier : ℝ≥0) (capacity : ℕ)
    (hweight : ∀ x ∈ event, multiplier * weight x = total (output x))
    (hinj : Set.InjOn output event) (hcapacity : ∑ y : κ, total y = capacity • ∑ x, weight x) :
    multiplier * ∑ x ∈ event, weight x ≤ capacity • ∑ x, weight x := by
  classical
  rw [Finset.mul_sum]
  calc
    ∑ x ∈ event, multiplier * weight x = ∑ y ∈ event.image output, total y := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hweight
    _ ≤ ∑ y : κ, total y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)
    _ = capacity • ∑ x, weight x := hcapacity

/-- Replacement values: entries in `T` become `m`, other entries in `S` become zero. -/
def replacementValues {N : ℕ} (x : Allocation N) (m : ℕ) (hm : m < N + 1)
    (S T : Finset (Fin N)) : Fin N → Fin (N + 1) := by
  classical
  exact fun i => if i ∈ T then ⟨m, hm⟩ else if i ∈ S then 0 else x.1 i

/-- Replacement preserves the sum of the entries when all selected entries initially equal `k`. -/
theorem replacementValues_sum {N : ℕ} (x : Allocation N) (k m q : ℕ) (hm : m < N + 1)
    (S T : Finset (Fin N)) (hTS : T ⊆ S) (hSk : ∀ i ∈ S, (x.1 i).val = k)
    (hcardS : S.card = m * q) (hcardT : T.card = k * q) :
    ∑ i, (replacementValues x m hm S T i).val = ∑ i, (x.1 i).val := by
  classical
  let y := replacementValues x m hm S T
  have hyT : ∑ i ∈ T, (y i).val = T.card * m := by
    calc
      ∑ i ∈ T, (y i).val = ∑ _i ∈ T, m := Finset.sum_congr rfl
        (fun i hi => by simp [y, replacementValues, hi])
      _ = T.card * m := by simp
  have hyS : ∑ i ∈ S, (y i).val = T.card * m := by
    rw [← Finset.sum_sdiff hTS]
    have hzero : ∑ i ∈ S \ T, (y i).val = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_sdiff] at hi
      simp [y, replacementValues, hi.1, hi.2]
    omega
  have hxS : ∑ i ∈ S, (x.1 i).val = S.card * k := by
    calc
      ∑ i ∈ S, (x.1 i).val = ∑ _i ∈ S, k := Finset.sum_congr rfl
        (fun i hi => by simp [hSk i hi])
      _ = S.card * k := by simp
  have hyOutside : ∑ i ∈ Finset.univ \ S, (y i).val =
      ∑ i ∈ Finset.univ \ S, (x.1 i).val := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiS : i ∉ S := by simpa using hi
    have hiT : i ∉ T := fun h => hiS (hTS h)
    simp [y, replacementValues, hiS, hiT]
  have hy := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => (y i).val)
  have hx := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => (x.1 i).val)
  rw [← hy, ← hx, hyS, hxS, hyOutside, hcardS, hcardT]
  ac_rfl

/-- The allocation obtained by replacing entries on two nested selected sets. -/
def replaceAllocation {N : ℕ} (x : Allocation N) (k m q : ℕ) (hm : m < N + 1)
    (S T : Finset (Fin N)) (hTS : T ⊆ S) (hSk : ∀ i ∈ S, (x.1 i).val = k)
    (hcardS : S.card = m * q) (hcardT : T.card = k * q) : Allocation N := by
  classical
  refine ⟨replacementValues x m hm S T, ?_⟩
  have hsum := replacementValues_sum x k m q hm S T hTS hSk hcardS hcardT
  have hx := x.2
  omega

/-- Replacing selected entries multiplies the weight by a prescribed power. -/
theorem replaceAllocation_weight {N : ℕ} (x : Allocation N) (k m q : ℕ) (hm : m < N + 1)
    (S T : Finset (Fin N)) (hTS : T ⊆ S) (hSk : ∀ i ∈ S, (x.1 i).val = k)
    (hcardS : S.card = m * q) (hcardT : T.card = k * q) (w : ℕ → ℝ≥0) (R : ℝ≥0)
    (hR : R ^ q * w k ^ (m * q) = w m ^ (k * q) * w 0 ^ (m * q - k * q)) :
    R ^ q * allocationWeight w x =
      allocationWeight w (replaceAllocation x k m q hm S T hTS hSk hcardS hcardT) := by
  classical
  let y := replaceAllocation x k m q hm S T hTS hSk hcardS hcardT
  have hyT : ∏ i ∈ T, w (y.1 i).val = w m ^ T.card := by
    calc
      ∏ i ∈ T, w (y.1 i).val = ∏ _i ∈ T, w m := Finset.prod_congr rfl
        (fun i hi => by simp [y, replaceAllocation, replacementValues, hi])
      _ = w m ^ T.card := by simp
  have hyS : ∏ i ∈ S, w (y.1 i).val = w m ^ T.card * w 0 ^ (S.card - T.card) := by
    rw [← Finset.prod_sdiff hTS, hyT]
    have hzero : ∏ i ∈ S \ T, w (y.1 i).val = w 0 ^ (S.card - T.card) := by
      calc
        ∏ i ∈ S \ T, w (y.1 i).val = ∏ _i ∈ S \ T, w 0 := Finset.prod_congr rfl
          (fun i hi => by
            simp only [Finset.mem_sdiff] at hi
            simp [y, replaceAllocation, replacementValues, hi.1, hi.2])
        _ = w 0 ^ (S.card - T.card) := by simp [Finset.card_sdiff_of_subset hTS]
    rw [hzero]
    ac_rfl
  have hxS : ∏ i ∈ S, w (x.1 i).val = w k ^ S.card := by
    calc
      ∏ i ∈ S, w (x.1 i).val = ∏ _i ∈ S, w k := Finset.prod_congr rfl
        (fun i hi => by simp [hSk i hi])
      _ = w k ^ S.card := by simp
  have hyOutside : ∏ i ∈ Finset.univ \ S, w (y.1 i).val =
      ∏ i ∈ Finset.univ \ S, w (x.1 i).val := by
    apply Finset.prod_congr rfl
    intro i hi
    have hiS : i ∉ S := by simpa using hi
    have hiT : i ∉ T := fun h => hiS (hTS h)
    simp [y, replaceAllocation, replacementValues, hiS, hiT]
  have hy := Finset.prod_sdiff (Finset.subset_univ S) (f := fun i => w (y.1 i).val)
  have hx := Finset.prod_sdiff (Finset.subset_univ S) (f := fun i => w (x.1 i).val)
  change R ^ q * (∏ i, w (x.1 i).val) = ∏ i, w (y.1 i).val
  rw [← hy, ← hx, hyS, hxS, hyOutside, hcardS, hcardT]
  calc
    R ^ q * ((∏ i ∈ Finset.univ \ S, w (x.1 i).val) * w k ^ (m * q)) =
        (∏ i ∈ Finset.univ \ S, w (x.1 i).val) * (R ^ q * w k ^ (m * q)) := by
      ac_rfl
    _ = (∏ i ∈ Finset.univ \ S, w (x.1 i).val) *
        (w m ^ (k * q) * w 0 ^ (m * q - k * q)) := by rw [hR]

/-- The selected set reconstructs the original allocation after replacement. -/
theorem replaceAllocation_injective {N : ℕ} (k m q : ℕ) (hm : m < N + 1)
    (x y : Allocation N) (Sx Tx Sy Ty : Finset (Fin N))
    (hTSx : Tx ⊆ Sx) (hSkx : ∀ i ∈ Sx, (x.1 i).val = k)
    (hcSx : Sx.card = m * q) (hcTx : Tx.card = k * q)
    (hTSy : Ty ⊆ Sy) (hSky : ∀ i ∈ Sy, (y.1 i).val = k)
    (hcSy : Sy.card = m * q) (hcTy : Ty.card = k * q)
    (h : (replaceAllocation x k m q hm Sx Tx hTSx hSkx hcSx hcTx, Sx) =
      (replaceAllocation y k m q hm Sy Ty hTSy hSky hcSy hcTy, Sy)) : x = y := by
  classical
  have hS : Sx = Sy := congrArg Prod.snd h
  have hxy : (replaceAllocation x k m q hm Sx Tx hTSx hSkx hcSx hcTx).1 =
      (replaceAllocation y k m q hm Sy Ty hTSy hSky hcSy hcTy).1 :=
    congrArg (fun z : Allocation N × Finset (Fin N) => z.1.1) h
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ Sx
  · have hiy : i ∈ Sy := by rwa [← hS]
    exact Fin.ext ((hSkx i hi).trans (hSky i hiy).symm)
  · have hiy : i ∉ Sy := by rwa [← hS]
    have hx : (x.1 i).val = (replaceAllocation x k m q hm Sx Tx hTSx hSkx hcSx hcTx).1 i := by
      have hiT : i ∉ Tx := fun hT => hi (hTSx hT)
      simp [replaceAllocation, replacementValues, hi, hiT]
    have hy : (y.1 i).val = (replaceAllocation y k m q hm Sy Ty hTSy hSky hcSy hcTy).1 i := by
      have hiT : i ∉ Ty := fun hT => hiy (hTSy hT)
      simp [replaceAllocation, replacementValues, hiy, hiT]
    apply Fin.ext
    have hiEq := congrArg Fin.val (congrFun hxy i)
    exact hx.trans (hiEq.trans hy.symm)


private structure ReplacementSelection {N : ℕ} (x : Allocation N) (k m q : ℕ) where
  S : Finset (Fin N)
  T : Finset (Fin N)
  hTS : T ⊆ S
  hSk : ∀ i ∈ S, (x.1 i).val = k
  hcardS : S.card = m * q
  hcardT : T.card = k * q

private theorem replacementSelection_nonempty {N : ℕ} (x : Allocation N) (k m q : ℕ)
    (hk : k ≤ m) (hx : m * q ≤ allocationCount k x) : Nonempty (ReplacementSelection x k m q) := by
  classical
  have hxS : m * q ≤ (allocationPositions k x).card := by
    rwa [card_allocationPositions]
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hxS
  have hTS : k * q ≤ S.card := by
    rw [hScard]
    exact Nat.mul_le_mul_right q hk
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hTS
  exact ⟨{
    S := S
    T := T
    hTS := hTsub
    hSk := fun i hi => (mem_allocationPositions k x i).mp (hSsub hi)
    hcardS := hScard
    hcardT := hTcard
  }⟩

private noncomputable def replacementSelection {N : ℕ} (x : Allocation N) (k m q : ℕ)
    (hk : k ≤ m) (hx : m * q ≤ allocationCount k x) : ReplacementSelection x k m q :=
  Classical.choice (replacementSelection_nonempty x k m q hk hx)

/-- The weighted replacement bound for any sufficiently large count event. -/
theorem replacement_weight_le {N : ℕ} (w : ℕ → ℝ≥0) (k m q : ℕ) (hm : m < N + 1)
    (hk : k ≤ m) (R : ℝ≥0)
    (hR : R ^ q * w k ^ (m * q) = w m ^ (k * q) * w 0 ^ (m * q - k * q))
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ r, P r → m * q ≤ r) :
    R ^ q * (∑ x : Allocation N,
        if P (allocationCount k x) then allocationWeight w x else 0) ≤
      2 ^ N * ∑ x : Allocation N, allocationWeight w x := by
  classical
  let event := Finset.univ.filter fun x : Allocation N => P (allocationCount k x)
  let output : Allocation N → Allocation N × Finset (Fin N) := fun x =>
    if hx : P (allocationCount k x) then
      let d := replacementSelection x k m q hk (hP _ hx)
      (replaceAllocation x k m q hm d.S d.T d.hTS d.hSk d.hcardS d.hcardT, d.S)
    else (x, ∅)
  have hweight : ∀ x ∈ event, R ^ q * allocationWeight w x =
      allocationWeight w (output x).1 := by
    intro x hx
    have hxP : P (allocationCount k x) := (Finset.mem_filter.mp hx).2
    let d := replacementSelection x k m q hk (hP _ hxP)
    simp only [output, dite_eq_left hxP]
    exact replaceAllocation_weight x k m q hm d.S d.T d.hTS d.hSk d.hcardS d.hcardT w R hR
  have hinj : Set.InjOn output event := by
    intro x hx y hy hxy
    have hxP : P (allocationCount k x) := (Finset.mem_filter.mp hx).2
    have hyP : P (allocationCount k y) := (Finset.mem_filter.mp hy).2
    simp only [output, dite_eq_left hxP, dite_eq_left hyP] at hxy
    let dx := replacementSelection x k m q hk (hP _ hxP)
    let dy := replacementSelection y k m q hk (hP _ hyP)
    exact replaceAllocation_injective k m q hm x y dx.S dx.T dy.S dy.T
      dx.hTS dx.hSk dx.hcardS dx.hcardT dy.hTS dy.hSk dy.hcardS dy.hcardT hxy
  have htotal : ∑ y : Allocation N × Finset (Fin N), allocationWeight w y.1 =
      (2 ^ N : ℕ) • ∑ x : Allocation N, allocationWeight w x := by
    simp [Fintype.sum_prod_type, Fintype.card_finset, Finset.mul_sum, nsmul_eq_mul]
  simpa [event, Finset.sum_filter, nsmul_eq_mul] using
    weighted_event_le_of_injection (allocationWeight w)
      (fun y : Allocation N × Finset (Fin N) => allocationWeight w y.1)
      event output (R ^ q) (2 ^ N) hweight hinj htotal

/-- The ratio between output and input replacement weights. -/
def replacementRatio (w : ℕ → ℝ≥0) (k m : ℕ) : ℝ≥0 :=
  (w m ^ k * w 0 ^ (m - k)) / w k ^ m

/-- Powers of the replacement ratio give the exact finite weight multiplier. -/
theorem replacementRatio_pow_mul (w : ℕ → ℝ≥0) (k m q : ℕ) (hwk : 0 < w k) :
    replacementRatio w k m ^ q * w k ^ (m * q) =
      w m ^ (k * q) * w 0 ^ (m * q - k * q) := by
  change (((w m ^ k * w 0 ^ (m - k)) / w k ^ m) ^ q) * w k ^ (m * q) = _
  rw [div_pow]
  field_simp [ne_of_gt hwk]
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← Nat.sub_mul]
  ac_rfl

/-- The exponential estimate with the floor-selected replacement count. -/
theorem tendsto_two_pow_div_floor {R c : ℝ} (hR : 1 < R) (h2 : 2 < R ^ c) :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ N / R ^ ((Nat.floor (c * N) : ℕ) : ℝ)) atTop (𝓝 0) := by
  let b : ℝ := 2 / R ^ c
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hRc0 : 0 < R ^ c := Real.rpow_pos_of_pos hR0 c
  have hb0 : 0 < b := div_pos (by norm_num) hRc0
  have hb1 : b < 1 := (div_lt_one hRc0).mpr h2
  have hpow : Tendsto (fun N : ℕ => R * b ^ N) atTop (𝓝 0) := by
    convert tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1) using 1
    simp
  apply squeeze_zero (fun N => by positivity) (fun N => ?_) hpow
  have hq : c * (N : ℝ) - 1 ≤ (Nat.floor (c * N) : ℝ) := by
    have h := Nat.lt_floor_add_one (c * (N : ℝ))
    linarith
  calc
    (2 : ℝ) ^ N / R ^ ((Nat.floor (c * N) : ℕ) : ℝ) ≤ 2 ^ N / R ^ (c * (N : ℝ) - 1) := by
      gcongr
      exact hR.le
    _ = R * b ^ N := by
      rw [Real.rpow_sub hR0, Real.rpow_one, Real.rpow_mul hR0.le, Real.rpow_natCast]
      simp only [b, div_pow]
      field_simp [ne_of_gt hR0, ne_of_gt hRc0]



private theorem ratio_root (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (k m : ℕ)
    (hkm : k < m) :
    (a ^ k * b ^ (m - k) / d ^ m) ^ (1 / (m : ℝ)) =
      a ^ (k / (m : ℝ)) * b ^ (1 - k / (m : ℝ)) / d := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [Real.div_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  simp only [← Real.rpow_natCast]
  rw [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, ← Real.rpow_mul hd.le]
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm
  have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := by
    rw [Nat.cast_sub hkm.le]
  rw [hmk]
  have hkexp : (k : ℝ) * (1 / (m : ℝ)) = k / (m : ℝ) := by ring
  have hmexp : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
  have hmkexp : ((m : ℝ) - k) * (1 / (m : ℝ)) = 1 - k / (m : ℝ) := by
    field_simp

  rw [hkexp, hmexp, hmkexp, Real.rpow_one]
  all_goals positivity

private theorem weight_root_exists (w : ℕ → ℝ≥0) (hρ : radius w = 0) {B : ℝ} (hB : 0 ≤ B) (M : ℕ) :
    ∃ m, M ≤ m ∧ B < (w m : ℝ) ^ (1 / (m : ℝ)) := by
  let f : ℕ → ℝ≥0∞ := fun k => (w k : ℝ≥0∞) ^ (1 / (k : ℝ))
  have hlim : limsup f atTop = ∞ := by
    apply ENNReal.inv_eq_zero.mp
    simpa only [radius, f] using hρ
  have hf : ∃ᶠ m in atTop, ENNReal.ofReal B < f m := by
    exact frequently_lt_of_lt_limsup (f := atTop) (u := f) (b := ENNReal.ofReal B)
      (by isBoundedDefault) (by rw [hlim]; exact ENNReal.ofReal_lt_top)
  rw [frequently_atTop] at hf
  obtain ⟨m, hm, hBm⟩ := hf M
  refine ⟨m, hm, ?_⟩
  have hr := (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mpr hBm
  simpa only [ENNReal.toReal_ofReal hB, f, ← ENNReal.toReal_rpow,
    ENNReal.coe_toReal] using hr


private theorem exists_good_degree_raw (w : ℕ → ℝ≥0) (hρ : radius w = 0) (h0 : 0 < w 0)
    (k : ℕ) (hk : 1 ≤ k) (hwk : 0 < w k) (ε : ℝ) (hε : 0 < ε) :
    ∃ m, k < m ∧
      (1 : ℝ) < ((w m ^ k * w 0 ^ (m - k) / w k ^ m : ℝ≥0) : ℝ) ∧
      2 < (((w m ^ k * w 0 ^ (m - k) / w k ^ m : ℝ≥0) : ℝ) ^
        (ε / (2 * (m : ℝ)))) := by
  let b : ℝ := (w 0 : ℝ)
  let d : ℝ := (w k : ℝ)
  let T : ℝ := 2 ^ (2 / ε)
  have hb : 0 < b := by exact_mod_cast h0
  have hd : 0 < d := by exact_mod_cast hwk
  have hT : 0 < T := by positivity
  let B : ℝ := 1 + T * d / min 1 b
  have hmin : 0 < min 1 b := lt_min zero_lt_one hb
  have hB0 : 0 < B := by positivity
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have : 0 ≤ T * d / min 1 b := by positivity
    linarith
  obtain ⟨m, hm, hroot⟩ := weight_root_exists w hρ hB0.le (k + 1)
  have hkm : k < m := by omega
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let a : ℝ := (w m : ℝ)
  change B < a ^ (1 / (m : ℝ)) at hroot
  have ha : 0 < a := by
    by_contra h
    have ha0 : a = 0 := le_antisymm (le_of_not_gt h) (by positivity)
    have he : 1 / (m : ℝ) ≠ 0 := by positivity
    rw [ha0, Real.zero_rpow he] at hroot
    linarith
  have he0 : 0 ≤ 1 - k / (m : ℝ) := by
    have hkdiv : k / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm]
      exact_mod_cast hkm.le
    linarith
  have he1 : 1 - k / (m : ℝ) ≤ 1 := by
    have : 0 ≤ k / (m : ℝ) := by positivity
    linarith
  have hbmin : min 1 b ≤ b ^ (1 - k / (m : ℝ)) := by
    by_cases hb1 : b ≤ 1
    · rw [min_eq_right hb1]
      have h := Real.rpow_le_rpow_of_exponent_ge hb hb1 he1
      simpa using h
    · rw [min_eq_left (le_of_not_ge hb1)]
      exact Real.one_le_rpow (le_of_not_ge hb1) he0
  have hBk : B ≤ B ^ k := by
    calc
      B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ k := pow_le_pow_right₀ hB1 hk
  have hTB : T * d < B * min 1 b := by
    have hmul : B * min 1 b = min 1 b + T * d := by
      dsimp [B]
      field_simp
    rw [hmul]
    linarith [hmin]
  have hTB' : T * d < B ^ k * min 1 b := by
    calc
      T * d < B * min 1 b := hTB
      _ ≤ B ^ k * min 1 b := by gcongr
  have hrootpow : B ^ k < (a ^ (1 / (m : ℝ))) ^ k := by
    exact pow_lt_pow_left₀ hroot hB0.le (Nat.ne_of_gt hk)
  have hab : B ^ k * min 1 b < (a ^ (1 / (m : ℝ))) ^ k *
      b ^ (1 - k / (m : ℝ)) := by
    calc
      B ^ k * min 1 b < (a ^ (1 / (m : ℝ))) ^ k * min 1 b := by gcongr
      _ ≤ (a ^ (1 / (m : ℝ))) ^ k * b ^ (1 - k / (m : ℝ)) := by gcongr
  have hTroot : T < a ^ (k / (m : ℝ)) * b ^ (1 - k / (m : ℝ)) / d := by
    rw [lt_div_iff₀ hd]
    calc
      T * d < B ^ k * min 1 b := hTB'
      _ < (a ^ (1 / (m : ℝ))) ^ k * b ^ (1 - k / (m : ℝ)) := hab
      _ = a ^ (k / (m : ℝ)) * b ^ (1 - k / (m : ℝ)) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
        congr 1
        ring
  let R : ℝ := ((w m ^ k * w 0 ^ (m - k) / w k ^ m : ℝ≥0) : ℝ)
  have hRroot : R ^ (1 / (m : ℝ)) =
      a ^ (k / (m : ℝ)) * b ^ (1 - k / (m : ℝ)) / d := by
    dsimp [R, a, b, d]
    exact ratio_root (w m : ℝ) (w 0 : ℝ) (w k : ℝ) (by exact_mod_cast ha)
      hb hd k m hkm
  have hRT : T < R ^ (1 / (m : ℝ)) := by rwa [hRroot]
  have hTpow : T ^ (ε / 2) = 2 := by
    dsimp [T]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one]
  have hc : 0 < ε / (2 * (m : ℝ)) := by positivity
  have h2 : 2 < R ^ (ε / (2 * (m : ℝ))) := by
    calc
      2 = T ^ (ε / 2) := hTpow.symm
      _ < (R ^ (1 / (m : ℝ))) ^ (ε / 2) := by gcongr
      _ = R ^ (ε / (2 * (m : ℝ))) := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ R)]
        congr 1
        field_simp
  refine ⟨m, hkm, ?_, h2⟩
  by_contra hR
  have hRle : R ≤ 1 := le_of_not_gt hR
  have hpowle := Real.rpow_le_one (by positivity : (0 : ℝ) ≤ R) hRle hc.le
  linarith


/-- Zero radius supplies a replacement degree with exponential gain at scale `ε`. -/
theorem exists_replacement_degree (w : ℕ → ℝ≥0) (hρ : radius w = 0) (h0 : 0 < w 0)
    (k : ℕ) (hk : 1 ≤ k) (hwk : 0 < w k) (ε : ℝ) (hε : 0 < ε) :
    ∃ m, k < m ∧ (1 : ℝ) < (replacementRatio w k m : ℝ) ∧
      2 < (replacementRatio w k m : ℝ) ^ (ε / (2 * (m : ℝ))) := by
  simpa only [replacementRatio] using exists_good_degree_raw w hρ h0 k hk hwk ε hε

/-- Weight of trees satisfying a predicate on one degree count. -/
def treeCountEventWeight (w : ℕ → ℝ≥0) (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (N : ℕ) : ℝ≥0 := ∑ t : SizedTree N,
      if P (t.1.degrees.count k) then treeWeight w t.1 else 0

/-- Expectation of a count event as a normalized finite weight. -/
theorem treeExpectation_countPredicate (w : ℕ → ℝ≥0) (k : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (N : ℕ) :
    treeExpectation w N
        ({t | P (t.degrees.count k)}.indicator 1) =
      (treeCountEventWeight w k P N : ℝ) / (treePartitionFunction w N : ℝ) := by
  classical
  unfold treeExpectation treeLaw treeCountEventWeight treePartitionFunction
  push_cast
  simp only [Set.indicator, Set.mem_ofPred_eq, apply_ite, NNReal.coe_zero,
    mul_zero]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : P (t.1.degrees.count k) <;> simp [h]

open SimplyGeneratedNoncrossingPartitions.ZeroRadiusReplacement

/-- The replacement bound on a normalized tree-count event. -/
theorem treeExpectation_count_le (w : ℕ → ℝ≥0) (k m q N : ℕ) (hm : m < N + 1)
    (hk : k ≤ m) (hwk : 0 < w k) (hR : 0 < replacementRatio w k m)
    (hZ : 0 < treePartitionFunction w N) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ r, P r → m * q ≤ r) :
    treeExpectation w N ({t | P (t.degrees.count k)}.indicator 1) ≤
      (2 : ℝ) ^ N / (replacementRatio w k m : ℝ) ^ q := by
  have hrep := replacement_weight_le w k m q hm hk (replacementRatio w k m)
    (replacementRatio_pow_mul w k m q hwk) P hP
  have hcycle := allocationWeight_countPredicate w N k P
  have htotal := allocationWeight_sum w N
  rw [hcycle, htotal] at hrep
  have hrepR : ((replacementRatio w k m : ℝ) ^ q) * ((N : ℝ) * (treeCountEventWeight w k P N : ℝ)) ≤
      (2 : ℝ) ^ N * ((N : ℝ) * (treePartitionFunction w N : ℝ)) := by
    exact_mod_cast hrep
  have hR0 : (0 : ℝ) < (replacementRatio w k m : ℝ) := by exact_mod_cast hR
  have hRq : (0 : ℝ) < (replacementRatio w k m : ℝ) ^ q := pow_pos hR0 q
  have hN : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    subst N
    have hz : treePartitionFunction w 0 = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have := t.1.size_pos
      omega
    rw [hz] at hZ
    exact (lt_irrefl 0 hZ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show treeExpectation w N
      ({t | P (t.degrees.count k)}.indicator 1) =
      (treeCountEventWeight w k P N : ℝ) / (treePartitionFunction w N : ℝ) from by
    classical
    unfold treeExpectation treeLaw treeCountEventWeight treePartitionFunction
    push_cast
    simp only [Set.indicator, Set.mem_ofPred_eq, apply_ite, NNReal.coe_zero, mul_zero]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : P (t.1.degrees.count k) <;> simp [h]]
  rw [div_le_div_iff₀ (by exact_mod_cast hZ) hRq]
  have hcancel : (replacementRatio w k m : ℝ) ^ q * (treeCountEventWeight w k P N : ℝ) ≤
      (2 : ℝ) ^ N * (treePartitionFunction w N : ℝ) := by
    calc
      (replacementRatio w k m : ℝ) ^ q * (treeCountEventWeight w k P N : ℝ) =
          ((replacementRatio w k m : ℝ) ^ q *
            ((N : ℝ) * (treeCountEventWeight w k P N : ℝ))) / N := by
        field_simp
      _ ≤ ((2 : ℝ) ^ N * ((N : ℝ) * (treePartitionFunction w N : ℝ))) / N := by
        gcongr
      _ = (2 : ℝ) ^ N * (treePartitionFunction w N : ℝ) := by
        field_simp
  nlinarith [hcancel]


/-- At zero radius, excessive counts of a fixed positive degree are unlikely. -/
theorem tendsto_treeExpectation_count_exceeds (w : ℕ → ℝ≥0) (hρ : radius w = 0)
    (h0 : 0 < w 0) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => treeExpectation w N
      ({t | ε * (N : ℝ) < t.degrees.count k}.indicator 1)) (treeAdmissible w) (𝓝 0) := by
  classical
  by_cases hwk : 0 < w k
  · obtain ⟨m, hkm, hR1, h2⟩ := exists_replacement_degree w hρ h0 k hk hwk ε hε
    let c : ℝ := ε / (2 * (m : ℝ))
    let q : ℕ → ℕ := fun N => Nat.floor (c * (N : ℝ))
    let R : ℝ≥0 := replacementRatio w k m
    let g : ℕ → ℝ := fun N => (2 : ℝ) ^ N / (R : ℝ) ^ (q N)
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hc : 0 < c := by dsimp [c]; positivity
    have hR : 0 < R := by
      have hR0 : (0 : ℝ) < (replacementRatio w k m : ℝ) := zero_lt_one.trans hR1
      exact_mod_cast hR0
    have hg : Tendsto g atTop (𝓝 0) := by
      simpa only [g, q, R, Real.rpow_natCast] using tendsto_two_pow_div_floor hR1 h2
    have hP : ∀ N r : ℕ, ε * (N : ℝ) < r → m * q N ≤ r := by
      intro N r hr
      have hq : (q N : ℝ) ≤ c * (N : ℝ) :=
        Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg N))
      have hcalc : ((m * q N : ℕ) : ℝ) ≤ ε * (N : ℝ) / 2 := by
        rw [Nat.cast_mul]
        calc
          (m : ℝ) * (q N : ℝ) ≤ (m : ℝ) * (c * (N : ℝ)) := by gcongr
          _ = ε * (N : ℝ) / 2 := by
            dsimp [c]
            field_simp
      have hr' : ε * (N : ℝ) / 2 ≤ (r : ℝ) := by linarith
      exact_mod_cast hcalc.trans hr'
    have hg' : Tendsto g (treeAdmissible w) (𝓝 0) := hg.mono_left inf_le_left
    apply squeeze_zero' (f := fun N : ℕ => treeExpectation w N
      ({t | ε * (N : ℝ) < t.degrees.count k}.indicator 1)) (g := g) ?_ ?_ hg'
    · exact Filter.Eventually.of_forall (fun N => by
        rw [show treeExpectation w N ({t | ε * (N : ℝ) < t.degrees.count k}.indicator 1) =
          (treeCountEventWeight w k (fun r => ε * (N : ℝ) < r) N : ℝ) /
            (treePartitionFunction w N : ℝ) from
          treeExpectation_countPredicate w k (fun r : ℕ => ε * (N : ℝ) < (r : ℝ)) N]
        positivity)
    · have hZ : ∀ᶠ N in treeAdmissible w, 0 < treePartitionFunction w N := by
        change {N | 0 < treePartitionFunction w N} ∈
          atTop ⊓ 𝓟 {N | 0 < treePartitionFunction w N}
        exact mem_inf_of_right (mem_principal_self _)
      have hmN : ∀ᶠ N in treeAdmissible w, m ≤ N :=
        (eventually_ge_atTop m).filter_mono inf_le_left
      filter_upwards [hmN, hZ] with N hNm hZN
      exact treeExpectation_count_le w k m (q N) N (by omega) hkm.le hwk hR hZN
        (fun r => ε * (N : ℝ) < r) (hP N)
  · have hwk0 : w k = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hwk)
    have hevent : ∀ N : ℕ, treeCountEventWeight w k (fun r => ε * (N : ℝ) < r) N = 0 := by
      intro N
      apply Finset.sum_eq_zero
      intro t ht
      by_cases hP : ε * (N : ℝ) < t.1.degrees.count k
      · rw [ite_eq_left hP]
        have hcount : 0 < t.1.degrees.count k := by
          have hn : (0 : ℝ) ≤ ε * (N : ℝ) := by positivity
          exact_mod_cast (show (0 : ℝ) < t.1.degrees.count k by linarith)
        have hmem : w k ∈ t.1.degrees.map w :=
          List.mem_map_of_mem (List.count_pos_iff.mp hcount)
        rw [treeWeight, List.prod_eq_zero_iff]
        simpa [hwk0] using hmem
      · rw [ite_eq_right hP]
    have heq : (fun N : ℕ => treeExpectation w N
        ({t | ε * (N : ℝ) < t.degrees.count k}.indicator 1)) = fun _ => 0 := by
      funext N
      rw [show treeExpectation w N ({t | ε * (N : ℝ) < t.degrees.count k}.indicator 1) =
        (treeCountEventWeight w k (fun r => ε * (N : ℝ) < r) N : ℝ) /
          (treePartitionFunction w N : ℝ) from
          treeExpectation_countPredicate w k (fun r : ℕ => ε * (N : ℝ) < (r : ℝ)) N,
        hevent]
      simp
    rw [heq]
    exact tendsto_const_nhds

private theorem sum_range_count_eq_map {M : Type*} [AddCommMonoid M] (l : List ℕ)
    (f : ℕ → M) :
    (l.map f).sum = ∑ k ∈ Finset.range (l.sum + 1), l.count k • f k := by
  classical
  rw [Finset.sum_list_map_count]
  apply Finset.sum_subset
  · intro k hk
    simp only [List.mem_toFinset] at hk
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk)
  · intro k hk hkD
    have hkl : k ∉ l := by simpa using hkD
    simp [List.count_eq_zero.mpr hkl]

/-- Deterministic truncation bound for the nonleaf count of a degree list. -/
theorem nonleaf_bound (l : List ℕ) (K : ℕ) :
    (l.length : ℝ) - l.count 0 - ∑ k ∈ Finset.Icc 1 K, l.count k ≤
      (l.sum : ℝ) / (K + 1) := by
  classical
  let S := Finset.range (l.sum + 1)
  let L := S.filter (fun k => 1 ≤ k ∧ k ≤ K)
  let H := S.filter (fun k => K < k)
  have hpart : S = {0} ∪ (L ∪ H) := by
    ext k
    simp [S, L, H]
    omega
  have hd0 : Disjoint ({0} : Finset ℕ) (L ∪ H) := by
    rw [Finset.disjoint_left]
    intro k hk0 hk
    simp only [Finset.mem_singleton] at hk0
    subst k
    simp [L, H] at hk
  have hdLH : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro k hkL hkH
    simp [L, H] at hkL hkH
    omega
  have hcount := sum_range_count_eq_map l (fun _ => 1)
  have hweight := sum_range_count_eq_map l id
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at hcount
  simp only [List.map_id, id_eq, nsmul_eq_mul, mul_comm] at hweight
  change l.length = ∑ k ∈ S, l.count k at hcount
  change l.sum = ∑ k ∈ S, k * l.count k at hweight
  rw [hpart, Finset.sum_union hd0, Finset.sum_union hdLH, Finset.sum_singleton] at hcount
  rw [hpart, Finset.sum_union hd0, Finset.sum_union hdLH, Finset.sum_singleton] at hweight
  have hlow : (∑ k ∈ L, l.count k) = ∑ k ∈ Finset.Icc 1 K, l.count k := by
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2
    · intro k hk hkL
      have hkI := Finset.mem_Icc.mp hk
      have hkgt : l.sum < k := by
        by_contra hle
        apply hkL
        apply Finset.mem_filter.mpr
        exact ⟨by simp [S]; omega, hkI⟩
      have hknot : k ∉ l := by
        intro hmem
        have hkbound := List.single_le_sum (fun _ _ => Nat.zero_le _) k hmem
        omega
      simp [List.count_eq_zero.mpr hknot]
  rw [hlow] at hcount
  have hhigh : (K + 1) * ∑ k ∈ H, l.count k ≤ l.sum := by
    calc
      (K + 1) * ∑ k ∈ H, l.count k ≤ ∑ k ∈ H, k * l.count k := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hkK : K < k := (Finset.mem_filter.mp hk).2
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ l.sum := by omega
  have hcountR : (l.length : ℝ) = (l.count 0 : ℝ) +
      (((∑ k ∈ Finset.Icc 1 K, l.count k : ℕ) : ℝ) +
        ((∑ k ∈ H, l.count k : ℕ) : ℝ)) := by
    exact_mod_cast hcount
  have hhighR : ((K + 1 : ℕ) : ℝ) * ((∑ k ∈ H, l.count k : ℕ) : ℝ) ≤
      (l.sum : ℝ) := by
    exact_mod_cast hhigh
  have hreal : ((∑ k ∈ H, l.count k : ℕ) : ℝ) * ((K : ℝ) + 1) ≤ (l.sum : ℝ) := by
    calc
      ((∑ k ∈ H, l.count k : ℕ) : ℝ) * ((K : ℝ) + 1) =
          ((K + 1 : ℕ) : ℝ) * ((∑ k ∈ H, l.count k : ℕ) : ℝ) := by
        push_cast
        ring
      _ ≤ (l.sum : ℝ) := hhighR
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < K + 1), hcountR]
  nlinarith [hreal]


private theorem nonleaf_mem_union {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (N : ℕ) (t : SizedTree N),
      ε * (N : ℝ) < (N : ℝ) - t.1.degrees.count 0 →
      ∃ k ∈ Finset.Icc 1 K, δ * (N : ℝ) < t.1.degrees.count k := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (max (1 / ε) 1)
  have hKr : (1 : ℝ) / ε < K := (le_max_left _ _).trans_lt hK
  have hK1 : 1 ≤ K := by
    have h : (1 : ℝ) < K := (le_max_right _ _).trans_lt hK
    have h' : 1 < K := by exact_mod_cast h
    omega
  have hKe : (1 : ℝ) / (K + 1) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < K + 1)]
    have hKe' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hKr
    nlinarith
  let δ' := ε - 1 / (K + 1)
  let δ := δ' / K
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hδ' : 0 < δ' := by dsimp [δ']; linarith
  have hδ : 0 < δ := by positivity
  refine ⟨K, δ, hδ, ?_⟩
  intro N t hbad
  have hlength := PlaneTree.length_degrees t.1
  have hdegree := PlaneTree.sum_degrees_add_one t.1
  rw [t.2] at hlength hdegree
  have hnb := nonleaf_bound t.1.degrees K
  rw [hlength] at hnb
  have hcast : (t.1.degrees.sum : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hdegree
  have hdegreeR : (t.1.degrees.sum : ℝ) = (N : ℝ) - 1 := by linarith
  rw [hdegreeR] at hnb
  have hrem : (N : ℝ) - t.1.degrees.count 0 -
      (∑ k ∈ Finset.Icc 1 K, t.1.degrees.count k : ℕ) ≤ (N : ℝ) / (K + 1) := by
    have hright : ((N : ℝ) - 1) / (K + 1) ≤ (N : ℝ) / (K + 1) := by
      gcongr
      norm_num
    linarith
  have hgap : δ' * (N : ℝ) <
      ((∑ k ∈ Finset.Icc 1 K, t.1.degrees.count k : ℕ) : ℝ) := by
    calc
      δ' * (N : ℝ) = ε * (N : ℝ) - (N : ℝ) / (K + 1) := by dsimp [δ']; ring
      _ < ((∑ k ∈ Finset.Icc 1 K, t.1.degrees.count k : ℕ) : ℝ) := by linarith
  by_contra hno
  push Not at hno
  have hsum : ((∑ k ∈ Finset.Icc 1 K, t.1.degrees.count k : ℕ) : ℝ) ≤
      δ' * (N : ℝ) := by
    calc
      _ = ∑ k ∈ Finset.Icc 1 K, (t.1.degrees.count k : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _k ∈ Finset.Icc 1 K, δ * (N : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        exact hno k hk
      _ = (K : ℝ) * (δ * (N : ℝ)) := by simp
      _ = δ' * (N : ℝ) := by
        dsimp [δ]
        field_simp
  linarith

private theorem finite_sum_tendsto (w : ℕ → ℝ≥0) (hρ : radius w = 0)
    (h0 : 0 < w 0) (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 K, treeExpectation w N
      ({t | δ * (N : ℝ) < t.degrees.count k}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  have h := tendsto_finsetSum (s := Finset.Icc 1 K) (fun k hk =>
    tendsto_treeExpectation_count_exceeds w hρ h0 k (Finset.mem_Icc.mp hk).1 δ hδ)
  have h' : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 K, treeExpectation w N
      ({t | δ * (N : ℝ) < t.degrees.count k}.indicator 1)) (treeAdmissible w)
      (𝓝 (∑ _k ∈ Finset.Icc 1 K, (0 : ℝ))) := h
  simpa only [Finset.sum_const_zero] using h'
private theorem nonleaf_upper (w : ℕ → ℝ≥0) (K : ℕ) (δ ε : ℝ)
    (hincl : ∀ (N : ℕ) (t : SizedTree N),
      ε * (N : ℝ) < (N : ℝ) - t.1.degrees.count 0 →
      ∃ k ∈ Finset.Icc 1 K, δ * (N : ℝ) < t.1.degrees.count k)
    (N : ℕ) :
    treeExpectation w N ({t | ε * (N : ℝ) < (N : ℝ) - t.degrees.count 0}.indicator 1) ≤
      ∑ k ∈ Finset.Icc 1 K, treeExpectation w N
        ({t | δ * (N : ℝ) < t.degrees.count k}.indicator 1) := by
  unfold treeExpectation
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t ht
  have hnonneg (k : ℕ) : 0 ≤ (treeLaw w N t.1 : ℝ) *
      {t | δ * (N : ℝ) < t.degrees.count k}.indicator 1 t.1 := by
    apply mul_nonneg (by positivity)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hbad : ε * (N : ℝ) < (N : ℝ) - t.1.degrees.count 0
  · obtain ⟨k, hk, hkP⟩ := hincl N t hbad
    have hsingle := Finset.single_le_sum (s := Finset.Icc 1 K)
      (f := fun k => (treeLaw w N t.1 : ℝ) *
        {t | δ * (N : ℝ) < t.degrees.count k}.indicator 1 t.1)
      (fun j hj => hnonneg j) hk
    simpa [Set.indicator, hbad, hkP] using hsingle
  · simp only [Set.indicator, Set.mem_ofPred_eq, hbad, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg (fun k hk => hnonneg k)

/-- At zero radius, a positive proportion of nonleaves is unlikely. -/
theorem tendsto_treeExpectation_nonleaf_exceeds (w : ℕ → ℝ≥0) (hρ : radius w = 0)
    (h0 : 0 < w 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => treeExpectation w N
      ({t | ε * (N : ℝ) < (N : ℝ) - t.degrees.count 0}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  classical
  obtain ⟨K, δ, hδ, hincl⟩ := nonleaf_mem_union hε
  let F : ℕ → ℝ := fun N => treeExpectation w N
    ({t | ε * (N : ℝ) < (N : ℝ) - t.degrees.count 0}.indicator 1)
  let G : ℕ → ℝ := fun N => ∑ k ∈ Finset.Icc 1 K, treeExpectation w N
    ({t | δ * (N : ℝ) < t.degrees.count k}.indicator 1)
  change Tendsto F (treeAdmissible w) (𝓝 0)
  have hlim : Tendsto G (treeAdmissible w) (𝓝 0) := by
    simpa only [G] using finite_sum_tendsto w hρ h0 K δ hδ
  have hnonneg : ∀ N, 0 ≤ F N := by
    intro N
    dsimp only [F]
    unfold treeExpectation
    exact Finset.sum_nonneg (fun t ht => mul_nonneg (by positivity)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  have hupper : ∀ N, F N ≤ G N := fun N => nonleaf_upper w K δ ε hincl N
  exact squeeze_zero hnonneg hupper hlim


/-- The limiting proportion of degrees in a set at zero radius. -/
noncomputable def markedLimit (A : Set ℕ) : ℝ := by
  classical exact if 0 ∈ A then 1 else 0

private theorem countP_mono (p q : ℕ → Bool) (h : ∀ a, p a → q a) (l : List ℕ) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a <;> by_cases hq : q a <;> simp_all
    all_goals omega

/-- At zero radius, the proportion of degrees in any set converges to membership of zero. -/
theorem tendsto_treeExpectation_marked (w : ℕ → ℝ≥0) (hρ : radius w = 0)
    (h0 : 0 < w 0) (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => treeExpectation w N
      ({t | ε < |(PlaneTree.treeACount A t : ℝ) / N - markedLimit A|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  classical
  let F : ℕ → ℝ := fun N => treeExpectation w N
    ({t | ε < |(PlaneTree.treeACount A t : ℝ) / N - markedLimit A|}.indicator 1)
  let G : ℕ → ℝ := fun N => treeExpectation w N
    ({t | ε * (N : ℝ) < (N : ℝ) - t.degrees.count 0}.indicator 1)
  change Tendsto F (treeAdmissible w) (𝓝 0)
  have hlim : Tendsto G (treeAdmissible w) (𝓝 0) := by
    simpa only [G] using tendsto_treeExpectation_nonleaf_exceeds w hρ h0 ε hε
  have hnonneg : ∀ᶠ N in treeAdmissible w, 0 ≤ F N := by
    exact Filter.Eventually.of_forall (fun N => by
      dsimp only [F]
      unfold treeExpectation
      exact Finset.sum_nonneg (fun t ht => mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
  apply squeeze_zero' hnonneg ?_ hlim
  have hmN : ∀ᶠ N in treeAdmissible w, 1 ≤ N :=
    (eventually_ge_atTop 1).filter_mono inf_le_left
  filter_upwards [hmN] with N hN
  dsimp only [F, G]
  unfold treeExpectation
  apply Finset.sum_le_sum
  intro t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlength : t.1.degrees.length = N := by
    rw [PlaneTree.length_degrees, t.2]
  have hzero := List.length_eq_countP_add_countP (l := t.1.degrees) (fun k : ℕ => k == 0)
  have hmarked := List.length_eq_countP_add_countP
    (l := t.1.degrees) (fun k : ℕ => decide (k ∈ A))
  change t.1.degrees.length = t.1.degrees.count 0 +
    t.1.degrees.countP (fun k => !(k == 0)) at hzero
  change t.1.degrees.length = PlaneTree.treeACount A t.1 +
    t.1.degrees.countP (fun k => !decide (k ∈ A)) at hmarked
  rw [hlength] at hzero hmarked
  by_cases hA : 0 ∈ A
  · have hmono := countP_mono (fun k : ℕ => !decide (k ∈ A))
      (fun k : ℕ => decide (k ≠ 0)) (fun k hk => by
        have hk' : k ∉ A := by
          apply decide_eq_false_iff_not.mp
          exact Bool.eq_false_of_not_eq_true' hk
        have hk0' : k ≠ 0 := by
          intro hk0
          subst k
          exact hk' hA
        simpa using hk0') t.1.degrees
    have hmono' : t.1.degrees.countP (fun k => !decide (k ∈ A)) ≤
        t.1.degrees.countP (fun k => decide (k ≠ 0)) := hmono
    have hnonzero : t.1.degrees.countP (fun k => decide (k ≠ 0)) =
        t.1.degrees.countP (fun k => !(k == 0)) := by
      congr 1
    rw [hnonzero] at hmono'
    have hgap : (N : ℝ) - PlaneTree.treeACount A t.1 ≤ (N : ℝ) - t.1.degrees.count 0 := by
      have hmarkedR : (N : ℝ) = (PlaneTree.treeACount A t.1 : ℝ) +
          (t.1.degrees.countP (fun k => !decide (k ∈ A)) : ℝ) := by exact_mod_cast hmarked
      have hzeroR : (N : ℝ) = (t.1.degrees.count 0 : ℝ) +
          (t.1.degrees.countP (fun k => !(k == 0)) : ℝ) := by exact_mod_cast hzero
      have hmonoR : (t.1.degrees.countP (fun k => !decide (k ∈ A)) : ℝ) ≤
          (t.1.degrees.countP (fun k => !(k == 0)) : ℝ) := by exact_mod_cast hmono'
      linarith
    by_cases hbad : ε < |(PlaneTree.treeACount A t.1 : ℝ) / N - markedLimit A|
    · have hle : (PlaneTree.treeACount A t.1 : ℝ) / N - 1 ≤ 0 := by
        have hleN : (PlaneTree.treeACount A t.1 : ℝ) ≤ N := by
          have hnat : PlaneTree.treeACount A t.1 ≤ N := by omega
          exact_mod_cast hnat
        exact sub_nonpos.mpr ((div_le_iff₀ hNpos).mpr (by simpa using hleN))
      have hlim0 : markedLimit A = 1 := by simp [markedLimit, hA]
      have hbad' := hbad
      rw [hlim0, abs_of_nonpos hle] at hbad'
      have hmul := mul_lt_mul_of_pos_right hbad' hNpos
      have hneg : -((PlaneTree.treeACount A t.1 : ℝ) / (N : ℝ) - (1 : ℝ)) =
          1 - (PlaneTree.treeACount A t.1 : ℝ) / (N : ℝ) := by ring
      rw [hneg] at hmul
      have hcast : (1 - (PlaneTree.treeACount A t.1 : ℝ) / N) * N =
          (N : ℝ) - PlaneTree.treeACount A t.1 := by field_simp
      rw [hcast] at hmul
      have hnon : ε * (N : ℝ) < (N : ℝ) - t.1.degrees.count 0 := hmul.trans_le hgap
      simp [Set.indicator, hbad, hnon]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hbad, ↓reduceIte, mul_zero]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · have hmono := countP_mono (fun k : ℕ => decide (k ∈ A))
      (fun k : ℕ => decide (k ≠ 0)) (fun k hk => by
        simp only [decide_eq_true_eq] at hk ⊢
        exact fun hk0 => hA (hk0 ▸ hk)) t.1.degrees
    have hmono' : PlaneTree.treeACount A t.1 ≤
        t.1.degrees.countP (fun k => decide (k ≠ 0)) := hmono
    have hnonzero : t.1.degrees.countP (fun k => decide (k ≠ 0)) =
        t.1.degrees.countP (fun k => !(k == 0)) := by
      congr 1
    rw [hnonzero] at hmono'
    have hgap : (PlaneTree.treeACount A t.1 : ℝ) ≤ (N : ℝ) - t.1.degrees.count 0 := by
      have hzeroR : (N : ℝ) = (t.1.degrees.count 0 : ℝ) +
          (t.1.degrees.countP (fun k => !(k == 0)) : ℝ) := by exact_mod_cast hzero
      have hmonoR : (PlaneTree.treeACount A t.1 : ℝ) ≤
          (t.1.degrees.countP (fun k => !(k == 0)) : ℝ) := by exact_mod_cast hmono'
      linarith
    by_cases hbad : ε < |(PlaneTree.treeACount A t.1 : ℝ) / N - markedLimit A|
    · have hlim0 : markedLimit A = 0 := by simp [markedLimit, hA]
      have hnonnegA : 0 ≤ (PlaneTree.treeACount A t.1 : ℝ) / N := by positivity
      have hbad' := hbad
      rw [hlim0, sub_zero, abs_of_nonneg hnonnegA] at hbad'
      have hmul := mul_lt_mul_of_pos_right hbad' hNpos
      rw [div_mul_cancel₀ _ (ne_of_gt hNpos)] at hmul
      have hnon : ε * (N : ℝ) < (N : ℝ) - t.1.degrees.count 0 := hmul.trans_le hgap
      simp [Set.indicator, hbad, hnon]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hbad, ↓reduceIte, mul_zero]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- The proportion of leaves tends to one in probability at zero radius. -/
theorem tendsto_treeExpectation_leaves (w : ℕ → ℝ≥0) (hρ : radius w = 0)
    (h0 : 0 < w 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => treeExpectation w N
      ({t | ε < |(t.degrees.count 0 : ℝ) / N - 1|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  simpa [markedLimit, WeightedAllocations.treeACount_singleton] using
    tendsto_treeExpectation_marked w hρ h0 {0} ε hε

/-- The proportion of a fixed positive degree tends to zero in probability at zero radius. -/
theorem tendsto_treeExpectation_positive_degree (w : ℕ → ℝ≥0) (hρ : radius w = 0)
    (h0 : 0 < w 0) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => treeExpectation w N
      ({t | ε < |(t.degrees.count k : ℝ) / N|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  have hnot : 0 ∉ ({k} : Set ℕ) := by simp only [Set.mem_singleton_iff]; omega
  simpa [markedLimit, hnot, WeightedAllocations.treeACount_singleton] using
    tendsto_treeExpectation_marked w hρ h0 {k} ε hε

/-- A parameter attached to a zero-radius weight sequence is zero. -/
theorem parameter_eq_zero_of_radius_zero {w : ℕ → ℝ≥0} {ξ : ℝ≥0}
    (hρ : radius w = 0) (hξ : IsParameter w ξ) : ξ = 0 := by
  rcases hξ with h | h
  · have hz := h.2.2.1
    rw [hρ] at hz
    have hzero : (ξ : ℝ≥0∞) = 0 := nonpos_iff_eq_zero.mp hz
    have hzero' : ξ = 0 := by exact_mod_cast hzero
    exact False.elim (h.2.1.ne' hzero')
  · exact_mod_cast h.2.trans hρ

/-- The equivalent law at zero radius is the Dirac mass at zero. -/
theorem equivalentLaw_eq_zero_of_radius_zero {w : ℕ → ℝ≥0} {ξ : ℝ≥0}
    (hρ : radius w = 0) (h0 : 0 < w 0) (hξ : IsParameter w ξ) (k : ℕ) :
    equivalentLaw w ξ k = if k = 0 then 1 else 0 := by
  have hξ0 : ξ = 0 := parameter_eq_zero_of_radius_zero hρ hξ
  by_cases hk : k = 0
  · subst k
    have hphi : phi w 0 = (w 0 : ℝ≥0∞) := by
      rw [phi, tsum_eq_single 0]
      · simp
      · intro k hk
        simp [hk]
    simp [equivalentLaw, hξ0, hphi, ne_of_gt h0]
  · simp [equivalentLaw, hξ0, hk]

/-- Theorem 10(ii), in its equivalent-law normalized form, at zero radius. -/
theorem tendsto_treeExpectation_equivalentLaw (w : ℕ → ℝ≥0) (hρ : radius w = 0)
    (h0 : 0 < w 0) (ξ : ℝ≥0) (hξ : IsParameter w ξ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => treeExpectation w N
      ({t | ε < |(t.degrees.count k : ℝ) / N - equivalentLaw w ξ k|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  rw [equivalentLaw_eq_zero_of_radius_zero hρ h0 hξ k]
  by_cases hk : k = 0
  · subst k
    simpa using tendsto_treeExpectation_leaves w hρ h0 ε hε
  · have hk1 : 1 ≤ k := by omega
    simpa [hk] using tendsto_treeExpectation_positive_degree w hρ h0 k hk1 ε hε

end SimplyGeneratedNoncrossingPartitions.ZeroRadiusReplacement
