/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SimplyGeneratedNoncrossingPartitions.Results.Theorem11
public import SimplyGeneratedNoncrossingPartitions.Proofs.ConditionedTreeTransport
public import SimplyGeneratedNoncrossingPartitions.Proofs.Parameter
public import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Exponential concentration for marked vertex degrees -/

@[expose] public section

open Filter Topology MeasureTheory Set TopologicalSpace BGW
open scoped NNReal ENNReal BoundedContinuousFunction BigOperators

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions.MarkedGrowth

/-- The exponential factor attached to a marked degree. -/
def markFactor (A : Set ℕ) (s : ℝ) (k : ℕ) : ℝ≥0 := by
  classical exact if k ∈ A then ⟨Real.exp s, Real.exp_pos s |>.le⟩ else 1

/-- The weights obtained by exponentially tilting the degrees in `A`. -/
def markedWeight (w : ℕ → ℝ≥0) (A : Set ℕ) (s : ℝ) (k : ℕ) : ℝ≥0 :=
  w k * markFactor A s k

/-- The real value of a marked factor. -/
lemma coe_markFactor (A : Set ℕ) (s : ℝ) (k : ℕ) :
    (markFactor A s k : ℝ) = Real.exp (A.indicator (fun _ => s) k) := by
  classical
  by_cases hk : k ∈ A
  · rw [Set.indicator_of_mem hk]
    simp only [markFactor, hk, ↓reduceIte]
    rfl
  · rw [Set.indicator_of_notMem hk]
    simp only [markFactor, hk, ↓reduceIte, Real.exp_zero]
    rfl

/-- Marking degrees multiplies a tree weight by the exponential of its marked count. -/
lemma treeWeight_marked (w : ℕ → ℝ≥0) (A : Set ℕ) (s : ℝ) (t : PlaneTree) :
    (treeWeight (markedWeight w A s) t : ℝ) =
      (treeWeight w t : ℝ) * Real.exp (s * PlaneTree.treeACount A t) := by
  classical
  unfold treeWeight markedWeight PlaneTree.treeACount
  generalize t.degrees = ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.countP_cons]
      simp only [NNReal.coe_mul, NNReal.coe_mul, ih, coe_markFactor]
      by_cases hd : d ∈ A
      · rw [Set.indicator_of_mem hd]
        simp only [hd, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        calc
          (w d : ℝ) * Real.exp s * ((List.map w ds).prod *
              Real.exp (s * (List.countP (fun k => decide (k ∈ A)) ds : ℕ))) =
            (w d : ℝ) * (List.map w ds).prod * (Real.exp s *
              Real.exp (s * (List.countP (fun k => decide (k ∈ A)) ds : ℕ))) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf
      · rw [Set.indicator_of_notMem hd]
        simp [hd]
        ring


/-- The equivalent offspring PMF as an exponential tilt of the original weights. -/
lemma pmfWeight_equivalentLaw (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (ξ : ℝ≥0)
    (hφ : phi w ξ ≠ ∞) (k : ℕ) :
    ConditionedTreeTransport.pmfWeight (Parameter.equivalentLawPMF w ξ h0 hφ) k =
      ⟨1 / (phi w ξ).toReal, by positivity⟩ * ξ ^ k * w k := by
  apply NNReal.eq
  change (Parameter.equivalentLawPMF w ξ h0 hφ k).toReal =
    (1 / (phi w ξ).toReal) * (ξ : ℝ) ^ k * (w k : ℝ)
  rw [Parameter.equivalentLawPMF_toReal]
  simp only [equivalentLaw]
  have hφpos : 0 < (phi w ξ).toReal :=
    ENNReal.toReal_pos (Parameter.phi_ne_zero w h0 ξ) hφ
  field_simp [ne_of_gt hφpos]

/-- The normalized tree partition function is bounded by its generating-function ratio. -/
lemma treePartitionFunction_le_phi (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (ξ : ℝ≥0)
    (hξ : 0 < ξ) (hφ : phi w ξ ≠ ∞) {n : ℕ} (hn : 0 < n) :
    (treePartitionFunction w n : ℝ) ≤
      ξ * ((phi w ξ).toReal / ξ) ^ n := by
  let μ := Parameter.equivalentLawPMF w ξ h0 hφ
  let a : ℝ≥0 := ⟨1 / (phi w ξ).toReal, by positivity⟩
  have hφpos : 0 < (phi w ξ).toReal :=
    ENNReal.toReal_pos (Parameter.phi_ne_zero w h0 ξ) hφ
  have ha : 0 < a := by
    change 0 < (⟨1 / (phi w ξ).toReal, by positivity⟩ : ℝ≥0)
    exact one_div_pos.2 hφpos
  have htilt (k : ℕ) : ConditionedTreeTransport.pmfWeight μ k = a * ξ ^ k * w k :=
    pmfWeight_equivalentLaw w h0 ξ hφ k
  have hmass : (treePartitionFunction (ConditionedTreeTransport.pmfWeight μ) n : ℝ) ≤ 1 := by
    have hm : (treePartitionFunction (ConditionedTreeTransport.pmfWeight μ) n : ℝ≥0∞) ≤ 1 := by
      rw [← ConditionedTreeTransport.sizeMass_eq_treePartitionFunction]
      calc
        _ ≤ BGW.LocallyFinite.bienaymeLaw μ.toMeasure Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    simpa using ENNReal.toReal_mono (by finiteness) hm
  rw [show treePartitionFunction (ConditionedTreeTransport.pmfWeight μ) n =
      treePartitionFunction (fun k => a * ξ ^ k * w k) n by congr 1; funext k; exact htilt k,
    ConditionedTreeTransport.treePartitionFunction_tilt] at hmass
  simp only [NNReal.coe_mul, NNReal.coe_pow] at hmass
  have hpos : 0 < (a : ℝ) ^ n * (ξ : ℝ) ^ (n - 1) := by positivity
  have hmain : (treePartitionFunction w n : ℝ) ≤
      ((a : ℝ) ^ n * (ξ : ℝ) ^ (n - 1))⁻¹ := by
    calc
      (treePartitionFunction w n : ℝ) =
          ((a : ℝ) ^ n * (ξ : ℝ) ^ (n - 1)) * (treePartitionFunction w n : ℝ) /
            ((a : ℝ) ^ n * (ξ : ℝ) ^ (n - 1)) := by
              rw [eq_div_iff hpos.ne']
              ring
      _ ≤ 1 / ((a : ℝ) ^ n * (ξ : ℝ) ^ (n - 1)) :=
        (div_le_div_iff_of_pos_right hpos).2 hmass
      _ = _ := one_div _
  refine hmain.trans_eq ?_
  rw [mul_inv_rev]
  change ((ξ : ℝ) ^ (n - 1))⁻¹ * (((1 / (phi w ξ).toReal)) ^ n)⁻¹ =
    ξ * ((phi w ξ).toReal / ξ) ^ n
  have hsub : n - 1 + 1 = n := by omega
  rw [one_div, inv_pow, inv_inv, div_pow]
  have hpow : (ξ : ℝ) ^ n = (ξ : ℝ) ^ (n - 1) * ξ := by
    calc
      (ξ : ℝ) ^ n = (ξ : ℝ) ^ (n - 1 + 1) := by rw [hsub]
      _ = _ := pow_succ _ _
  rw [hpow]
  field_simp [ne_of_gt hξ, ne_of_gt hφpos]


/-- The real generating series of the weights at a finite generating-function value. -/
lemma hasSum_weight_mul_parameter_pow (w : ℕ → ℝ≥0) (ξ : ℝ≥0)
    (hφ : phi w ξ ≠ ∞) :
    HasSum (fun k => (w k : ℝ) * (ξ : ℝ) ^ k) (phi w ξ).toReal := by
  have h := ENNReal.hasSum_toReal hφ
  rw [← ENNReal.tsum_toReal_eq (fun k => by finiteness)] at h
  convert h using 1
  · ext k
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  · rfl

/-- The attached equivalent law sums to one whenever the generating function is finite. -/
lemma hasSum_equivalentLaw_of_phi_ne_top (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (ξ : ℝ≥0)
    (hφ : phi w ξ ≠ ∞) : HasSum (equivalentLaw w ξ) 1 := by
  have hφpos : 0 < (phi w ξ).toReal :=
    ENNReal.toReal_pos (Parameter.phi_ne_zero w h0 ξ) hφ
  convert (hasSum_weight_mul_parameter_pow w ξ hφ).div_const (phi w ξ).toReal using 1
  · ext k
    rfl
  · exact (div_self hφpos.ne').symm

/-- The probability of an arbitrary set under the equivalent law lies between zero and one. -/
lemma indicator_tsum_mem_Icc (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (ξ : ℝ≥0)
    (hφ : phi w ξ ≠ ∞) (A : Set ℕ) :
    ∑' k, A.indicator (equivalentLaw w ξ) k ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hπ := hasSum_equivalentLaw_of_phi_ne_top w h0 ξ hφ
  have hnonneg (k : ℕ) : 0 ≤ equivalentLaw w ξ k := by
    unfold equivalentLaw
    positivity
  constructor
  · exact tsum_nonneg fun k => Set.indicator_apply_nonneg (fun _ => hnonneg k)
  · rw [← hπ.tsum_eq]
    exact Summable.tsum_le_tsum
      (fun k => by classical by_cases hk : k ∈ A <;> simp [hk, hnonneg k])
      (hπ.summable.indicator A) hπ.summable

/-- The exponential tilt of the generating series by an arbitrary set of degrees. -/
lemma markedPhi_toReal (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (ξ : ℝ≥0)
    (hφ : phi w ξ ≠ ∞) (A : Set ℕ) (s : ℝ) :
    (phi (markedWeight w A s) ξ).toReal = (phi w ξ).toReal *
      (1 - ∑' k, A.indicator (equivalentLaw w ξ) k +
        (∑' k, A.indicator (equivalentLaw w ξ) k) * Real.exp s) := by
  classical
  let b : ℕ → ℝ := fun k => (w k : ℝ) * (ξ : ℝ) ^ k
  let p : ℝ := ∑' k, A.indicator (equivalentLaw w ξ) k
  have hφpos : 0 < (phi w ξ).toReal :=
    ENNReal.toReal_pos (Parameter.phi_ne_zero w h0 ξ) hφ
  have hb : HasSum b (phi w ξ).toReal := hasSum_weight_mul_parameter_pow w ξ hφ
  have hπ : HasSum (equivalentLaw w ξ) 1 := hasSum_equivalentLaw_of_phi_ne_top w h0 ξ hφ
  have hind : HasSum (A.indicator (equivalentLaw w ξ))
      ((∑' k, A.indicator b k) / (phi w ξ).toReal) := by
    convert (hb.summable.indicator A).hasSum.div_const (phi w ξ).toReal using 1
    ext k
    by_cases hk : k ∈ A <;> simp [equivalentLaw, hk, b]
  have hq : (∑' k, A.indicator b k) = (phi w ξ).toReal * p := by
    have heq := hind.unique (hπ.summable.indicator A).hasSum
    change (∑' k, A.indicator b k) / (phi w ξ).toReal = p at heq
    simpa [mul_comm] using (div_eq_iff hφpos.ne').1 heq
  have hm : HasSum (fun k => b k * Real.exp (A.indicator (fun _ => s) k))
      ((phi w ξ).toReal + (Real.exp s - 1) * (∑' k, A.indicator b k)) := by
    have hsum := hb.add ((hb.summable.indicator A).hasSum.mul_left (Real.exp s - 1))
    convert hsum using 1
    ext k
    by_cases hk : k ∈ A <;> simp [hk]
    ring
  calc
    (phi (markedWeight w A s) ξ).toReal =
        ∑' k, b k * Real.exp (A.indicator (fun _ => s) k) := by
      rw [phi, ENNReal.tsum_toReal_eq (fun k => by finiteness)]
      apply tsum_congr
      intro k
      simp [b, markedWeight, coe_markFactor, ENNReal.toReal_mul, ENNReal.toReal_pow]
      ring
    _ = (phi w ξ).toReal + (Real.exp s - 1) * (∑' k, A.indicator b k) := hm.tsum_eq
    _ = _ := by rw [hq]; dsimp [p]; ring

/-- The marked generating function is finite at the original parameter. -/
lemma markedPhi_ne_top (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (ξ : ℝ≥0)
    (hφ : phi w ξ ≠ ∞) (A : Set ℕ) (s : ℝ) :
    phi (markedWeight w A s) ξ ≠ ∞ := by
  classical
  obtain ⟨hp0, hp1⟩ := indicator_tsum_mem_Icc w h0 ξ hφ A
  let p := ∑' k, A.indicator (equivalentLaw w ξ) k
  have hB : 0 < 1 - p + p * Real.exp s := by
    by_cases hs : 0 ≤ s
    · have he : 1 ≤ Real.exp s := Real.one_le_exp hs
      have hm : 0 ≤ p * (Real.exp s - 1) := mul_nonneg hp0 (by linarith)
      dsimp [p] at hp0 hp1 hm ⊢
      linarith
    · have hs' : s < 0 := lt_of_not_ge hs
      have he0 : 0 < Real.exp s := Real.exp_pos s
      have he1 : Real.exp s ≤ 1 := (Real.exp_le_one_iff).2 hs'.le
      have hm : 0 ≤ (1 - p) * (1 - Real.exp s) := mul_nonneg (by linarith) (by linarith)
      dsimp [p] at hp0 hp1 hm ⊢
      nlinarith
  have hφpos : 0 < (phi w ξ).toReal :=
    ENNReal.toReal_pos (Parameter.phi_ne_zero w h0 ξ) hφ
  intro htop
  have hreal := markedPhi_toReal w h0 ξ hφ A s
  rw [htop, ENNReal.toReal_top] at hreal
  have : 0 < (phi w ξ).toReal *
      (1 - ∑' k, A.indicator (equivalentLaw w ξ) k +
        (∑' k, A.indicator (equivalentLaw w ξ) k) * Real.exp s) :=
    mul_pos hφpos hB
  linarith


/-- Exponential Markov bound for a finite family of equally sized trees. -/
lemma treeExpectation_le_marked_ratio (w : ℕ → ℝ≥0) (A : Set ℕ) {n : ℕ}
    (hZ : 0 < treePartitionFunction w n) (E : Set PlaneTree) (b s : ℝ)
    (hE : ∀ t ∈ E, s * (n * b) ≤ s * PlaneTree.treeACount A t) :
    treeExpectation w n (E.indicator 1) ≤
      (treePartitionFunction (markedWeight w A s) n : ℝ) /
        (treePartitionFunction w n : ℝ) * Real.exp (-s * n * b) := by
  classical
  have hZr : 0 < (treePartitionFunction w n : ℝ) := by exact_mod_cast hZ
  unfold treeExpectation
  calc
    (∑ t : SizedTree n, (treeLaw w n t.1 : ℝ) * E.indicator 1 t.1) ≤
        ∑ t : SizedTree n, (treeWeight (markedWeight w A s) t.1 : ℝ) /
          (treePartitionFunction w n : ℝ) * Real.exp (-s * n * b) := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : t.1 ∈ E
      · rw [Set.indicator_of_mem ht]
        simp only [Pi.one_apply, mul_one, treeLaw, NNReal.coe_div]
        have hid : (treeWeight w t.1 : ℝ) / (treePartitionFunction w n : ℝ) =
            (treeWeight (markedWeight w A s) t.1 : ℝ) /
              (treePartitionFunction w n : ℝ) *
              Real.exp (-s * PlaneTree.treeACount A t.1) := by
          symm
          rw [treeWeight_marked]
          calc
            (treeWeight w t.1 : ℝ) * Real.exp (s * PlaneTree.treeACount A t.1) /
                (treePartitionFunction w n : ℝ) * Real.exp (-s * PlaneTree.treeACount A t.1) =
              (treeWeight w t.1 : ℝ) / (treePartitionFunction w n : ℝ) *
                (Real.exp (s * PlaneTree.treeACount A t.1) *
                  Real.exp (-s * PlaneTree.treeACount A t.1)) := by ring
            _ = _ := by rw [← Real.exp_add]; simp
        rw [hid]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have h := hE t.1 ht
        nlinarith
      · rw [Set.indicator_of_notMem ht]
        simp only [mul_zero]
        positivity
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      simp only [treePartitionFunction, NNReal.coe_sum]

/-- The finite marked-partition bound at the original parameter. -/
lemma treeExpectation_le_marked_growth (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (ξ : ℝ≥0)
    (hξ : 0 < ξ) (hφ : phi w ξ ≠ ∞) (A : Set ℕ) {n : ℕ} (hn : 0 < n)
    (hZ : 0 < treePartitionFunction w n) (E : Set PlaneTree) (b s : ℝ)
    (hE : ∀ t ∈ E, s * (n * b) ≤ s * PlaneTree.treeACount A t) :
    treeExpectation w n (E.indicator 1) ≤
      ξ * (((phi w ξ).toReal / ξ) ^ n *
        (1 - ∑' k, A.indicator (equivalentLaw w ξ) k +
          (∑' k, A.indicator (equivalentLaw w ξ) k) * Real.exp s) ^ n) /
        (treePartitionFunction w n : ℝ) * Real.exp (-s * n * b) := by
  have hmark0 : 0 < markedWeight w A s 0 := by
    rw [markedWeight]
    apply mul_pos h0
    by_cases hA : 0 ∈ A
    · simp only [markFactor, hA, ↓reduceIte]
      exact Real.exp_pos s
    · simp [markFactor, hA]
  have hpart := treePartitionFunction_le_phi (markedWeight w A s) hmark0 ξ hξ
    (markedPhi_ne_top w h0 ξ hφ A s) hn
  rw [markedPhi_toReal w h0 ξ hφ A s] at hpart
  have hpow : (((phi w ξ).toReal *
      (1 - ∑' k, A.indicator (equivalentLaw w ξ) k +
        (∑' k, A.indicator (equivalentLaw w ξ) k) * Real.exp s)) / (ξ : ℝ)) ^ n =
      ((phi w ξ).toReal / ξ) ^ n *
        (1 - ∑' k, A.indicator (equivalentLaw w ξ) k +
          (∑' k, A.indicator (equivalentLaw w ξ) k) * Real.exp s) ^ n := by
    rw [div_pow, div_pow, mul_pow]
    ring
  rw [hpow] at hpart
  refine (treeExpectation_le_marked_ratio w A hZ E b s hE).trans ?_
  have hZr : 0 < (treePartitionFunction w n : ℝ) := by exact_mod_cast hZ
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (div_le_div_iff_of_pos_right hZr).2 hpart


/-- The linearized logarithmic exponent used in the two exponential tail bounds. -/
def pressureRemainder (p b s : ℝ) : ℝ := p * (Real.exp s - 1) - s * b

/-- The derivative of `pressureRemainder` at zero. -/
lemma hasDerivAt_pressureRemainder (p b : ℝ) :
    HasDerivAt (pressureRemainder p b) (p - b) 0 := by
  convert (((Real.hasDerivAt_exp 0).sub_const 1).const_mul p).sub
    ((hasDerivAt_id 0).mul_const b) using 1
  · funext s
    rfl
  · simp

/-- A small positive tilt makes the pressure remainder negative when `p < b`. -/
lemma exists_pos_pressureRemainder_neg {p b : ℝ} (hpb : p < b) :
    ∃ s : ℝ, 0 < s ∧ pressureRemainder p b s < 0 := by
  let f := pressureRemainder p b
  have hd := hasDerivAt_pressureRemainder p b
  have hder : deriv f 0 < 0 := by rw [hd.deriv]; linarith
  have hroot : f 0 = 0 := by simp [f, pressureRemainder]
  have hev := eventually_nhdsWithin_sign_eq_of_deriv_neg hder hroot
  have htail : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < 0 ∧ 0 < s := by
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
    change 0 < s at hs0
    have hz : SignType.sign (0 - s) = -1 := sign_neg (by linarith)
    rw [hz] at hs
    exact ⟨sign_eq_neg_one_iff.mp hs, hs0⟩
  obtain ⟨s, hs, hs0⟩ := htail.exists
  exact ⟨s, hs0, hs⟩

/-- A small negative tilt makes the pressure remainder negative when `b < p`. -/
lemma exists_neg_pressureRemainder_neg {p b : ℝ} (hbp : b < p) :
    ∃ s : ℝ, s < 0 ∧ pressureRemainder p b s < 0 := by
  let f := pressureRemainder p b
  have hd := hasDerivAt_pressureRemainder p b
  have hder : 0 < deriv f 0 := by rw [hd.deriv]; linarith
  have hroot : f 0 = 0 := by simp [f, pressureRemainder]
  have hev := eventually_nhdsWithin_sign_eq_of_deriv_pos hder hroot
  have htail : ∀ᶠ s in 𝓝[<] (0 : ℝ), f s < 0 ∧ s < 0 := by
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
    change s < 0 at hs0
    have hz : SignType.sign (s - 0) = -1 := sign_neg (by linarith)
    rw [hz] at hs
    exact ⟨sign_eq_neg_one_iff.mp hs, hs0⟩
  obtain ⟨s, hs, hs0⟩ := htail.exists
  exact ⟨s, hs0, hs⟩

/-- Theorem 11 turns a marked partition estimate into an eventual exponential bound. -/
lemma eventual_exponential_event_bound
    (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    (hρ : 0 < radius w) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (A : Set ℕ) (b s δ : ℝ) (hδ : 0 < δ)
    (hB : 0 < 1 - ∑' k, A.indicator (equivalentLaw w ξ) k +
      (∑' k, A.indicator (equivalentLaw w ξ) k) * Real.exp s) :
    ∀ᶠ (n : ℕ) in treeAdmissible w, ∀ E : Set PlaneTree,
      (∀ t ∈ E, s * (n * b) ≤ s * PlaneTree.treeACount A t) →
      treeExpectation w n (E.indicator 1) ≤
        ξ * Real.exp (n * (Real.log (1 - ∑' k, A.indicator (equivalentLaw w ξ) k +
          (∑' k, A.indicator (equivalentLaw w ξ) k) * Real.exp s) - s * b + δ)) := by
  let B : ℝ := 1 - ∑' k, A.indicator (equivalentLaw w ξ) k +
    (∑' k, A.indicator (equivalentLaw w ξ) k) * Real.exp s
  let C : ℝ := (phi w ξ).toReal / ξ
  have hξpos : 0 < ξ := Parameter.isParameter_pos_of_radius_pos w hξ hρ
  have hφ : phi w ξ ≠ ∞ := (Parameter.phi_firstMoment_isParameter w h0 hξ).2.1.ne
  have hC : 0 < C := div_pos (ENNReal.toReal_pos (Parameter.phi_ne_zero w h0 ξ) hφ) hξpos
  have hgrowth := theorem11 w h0 h2 hρ ξ hξ
  have hlim : Real.log C - δ < Real.log C := sub_lt_self _ hδ
  have hev := hgrowth.eventually (eventually_gt_nhds hlim)
  have hpos : ∀ᶠ n in treeAdmissible w, 0 < n :=
    (eventually_atTop.2 ⟨1, fun _ hn => hn⟩).filter_mono inf_le_left
  have hadm : ∀ᶠ n in treeAdmissible w, 0 < treePartitionFunction w n :=
    (Filter.eventually_principal.2 fun _ hn => hn).filter_mono inf_le_right
  filter_upwards [hev, hpos, hadm] with n hlog hn hZ
  intro E hE
  have hZr : 0 < (treePartitionFunction w n : ℝ) := by exact_mod_cast hZ
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog' : (n : ℝ) * (Real.log C - δ) < Real.log (treePartitionFunction w n : ℝ) := by
    calc
      (n : ℝ) * (Real.log C - δ) < (n : ℝ) * (1 / n * Real.log (treePartitionFunction w n : ℝ)) :=
        mul_lt_mul_of_pos_left hlog hnr
      _ = _ := by field_simp
  have hden : C ^ n * Real.exp (-δ * n) ≤ (treePartitionFunction w n : ℝ) := by
    have hexp := (Real.exp_lt_exp.mpr hlog').le
    rw [Real.exp_log hZr] at hexp
    refine le_trans (le_of_eq ?_) hexp
    rw [mul_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hC,
      show -δ * (n : ℝ) = -(δ * n) by ring, Real.exp_neg]
    rw [mul_comm (n : ℝ) δ, div_eq_mul_inv]
  have hratio : C ^ n / (treePartitionFunction w n : ℝ) ≤ Real.exp (δ * n) := by
    rw [div_le_iff₀ hZr]
    calc
      C ^ n = (C ^ n * Real.exp (-δ * n)) * Real.exp (δ * n) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      _ ≤ _ := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hden (Real.exp_pos (δ * n)).le
  calc
    treeExpectation w n (E.indicator 1) ≤
        ξ * (C ^ n * B ^ n) / (treePartitionFunction w n : ℝ) * Real.exp (-s * n * b) :=
      treeExpectation_le_marked_growth w h0 ξ hξpos hφ A hn hZ E b s hE
    _ ≤ ξ * Real.exp (δ * n) * B ^ n * Real.exp (-s * n * b) := by
      have hfactor : ξ * (C ^ n * B ^ n) / (treePartitionFunction w n : ℝ) =
          ξ * (C ^ n / (treePartitionFunction w n : ℝ)) * B ^ n := by ring
      rw [hfactor]
      gcongr
    _ = ξ * Real.exp (n * (Real.log B - s * b + δ)) := by
      have hBn : B ^ n = Real.exp (n * Real.log B) := by
        rw [Real.exp_nat_mul, Real.exp_log hB]
      rw [hBn]
      calc
        ξ * Real.exp (δ * n) * Real.exp (n * Real.log B) * Real.exp (-s * n * b) =
            ξ * (Real.exp (n * Real.log B) * Real.exp (-s * n * b) * Real.exp (δ * n)) := by
              ring
        _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring


/-- A tree expectation of a nonnegative indicator is nonnegative. -/
lemma treeExpectation_indicator_nonneg (w : ℕ → ℝ≥0) (n : ℕ) (E : Set PlaneTree) :
    0 ≤ treeExpectation w n (E.indicator 1) := by
  classical
  unfold treeExpectation
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (NNReal.coe_nonneg _) (Set.indicator_apply_nonneg (fun _ => zero_le_one))

/-- The upper marked-degree proportion tail vanishes exponentially along admissible sizes. -/
lemma treeACount_upper_concentration_posRadius
    (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    (hρ : 0 < radius w) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => treeExpectation w n
      ({t | (∑' k : ℕ, A.indicator (equivalentLaw w ξ) k) + ε <
        (PlaneTree.treeACount A t : ℝ) / n}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  let p : ℝ := ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k
  let b : ℝ := p + ε
  have hφ : phi w ξ ≠ ∞ := (Parameter.phi_firstMoment_isParameter w h0 hξ).2.1.ne
  obtain ⟨hp0, hp1⟩ := indicator_tsum_mem_Icc w h0 ξ hφ A
  obtain ⟨s, hs, hr⟩ := exists_pos_pressureRemainder_neg (show p < b by dsimp [b]; linarith)
  let r : ℝ := pressureRemainder p b s
  let δ : ℝ := -r / 2
  have hδ : 0 < δ := by dsimp [δ, r]; linarith
  have hB : 0 < 1 - p + p * Real.exp s := by
    by_cases hs' : 0 ≤ Real.exp s - 1
    · have hm := mul_nonneg hp0 hs'
      linarith
    · have he0 := Real.exp_pos s
      have he1 : Real.exp s ≤ 1 := by linarith
      have hm := mul_nonneg (show 0 ≤ 1 - p by linarith) (show 0 ≤ 1 - Real.exp s by linarith)
      nlinarith
  have heb := eventual_exponential_event_bound w h0 h2 hρ ξ hξ A b s δ hδ hB
  have hpos : ∀ᶠ n in treeAdmissible w, 0 < n :=
    (eventually_atTop.2 ⟨1, fun _ hn => hn⟩).filter_mono inf_le_left
  have hlog : Real.log (1 - p + p * Real.exp s) - s * b + δ ≤ -δ := by
    have hl := Real.log_le_sub_one_of_pos hB
    dsimp [δ, r, pressureRemainder]
    linarith
  have hbound : ∀ᶠ n in treeAdmissible w,
      treeExpectation w n ({t | b < (PlaneTree.treeACount A t : ℝ) / n}.indicator 1) ≤
        ξ * Real.exp (-δ * n) := by
    filter_upwards [heb, hpos] with n hn hnpos
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have htail : ∀ t ∈ {t | b < (PlaneTree.treeACount A t : ℝ) / n},
        s * (n * b) ≤ s * PlaneTree.treeACount A t := by
      intro t ht
      have hfrac : (n : ℝ) * b < PlaneTree.treeACount A t := by
        calc
          (n : ℝ) * b < (n : ℝ) * ((PlaneTree.treeACount A t : ℝ) / n) :=
            mul_lt_mul_of_pos_left ht hnr
          _ = _ := by field_simp
      have := mul_le_mul_of_nonneg_left hfrac.le hs.le
      simpa only [mul_assoc] using this
    calc
      treeExpectation w n ({t | b < (PlaneTree.treeACount A t : ℝ) / n}.indicator 1) ≤
          ξ * Real.exp (n * (Real.log (1 - p + p * Real.exp s) - s * b + δ)) := hn _ htail
      _ ≤ ξ * Real.exp (-δ * n) := by
        apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
        convert this using 1
        ring
  apply squeeze_zero' (Eventually.of_forall fun n => treeExpectation_indicator_nonneg w n _)
  · filter_upwards [hbound] with n hn
    exact hn
  · have hnat : Tendsto (fun n : ℕ => (δ * (n : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hnat
    have hlim : Tendsto (fun n : ℕ => Real.exp (-δ * n)) atTop (𝓝 0) := by
      convert hexp using 1
      ext n
      congr 1
      ring
    have hlim' := (hlim.const_mul (ξ : ℝ)).mono_left
      (show treeAdmissible w ≤ atTop from inf_le_left)
    simpa using hlim'


/-- The lower marked-degree proportion tail vanishes exponentially along admissible sizes. -/
lemma treeACount_lower_concentration_posRadius
    (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    (hρ : 0 < radius w) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => treeExpectation w n
      ({t | (PlaneTree.treeACount A t : ℝ) / n <
        (∑' k : ℕ, A.indicator (equivalentLaw w ξ) k) - ε}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  let p : ℝ := ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k
  let b : ℝ := p - ε
  have hφ : phi w ξ ≠ ∞ := (Parameter.phi_firstMoment_isParameter w h0 hξ).2.1.ne
  obtain ⟨hp0, hp1⟩ := indicator_tsum_mem_Icc w h0 ξ hφ A
  obtain ⟨s, hs, hr⟩ := exists_neg_pressureRemainder_neg (show b < p by dsimp [b]; linarith)
  let r : ℝ := pressureRemainder p b s
  let δ : ℝ := -r / 2
  have hδ : 0 < δ := by dsimp [δ, r]; linarith
  have hB : 0 < 1 - p + p * Real.exp s := by
    by_cases hs' : 0 ≤ Real.exp s - 1
    · have hm := mul_nonneg hp0 hs'
      linarith
    · have he0 := Real.exp_pos s
      have he1 : Real.exp s ≤ 1 := by linarith
      have hm := mul_nonneg (show 0 ≤ 1 - p by linarith) (show 0 ≤ 1 - Real.exp s by linarith)
      nlinarith
  have heb := eventual_exponential_event_bound w h0 h2 hρ ξ hξ A b s δ hδ hB
  have hpos : ∀ᶠ n in treeAdmissible w, 0 < n :=
    (eventually_atTop.2 ⟨1, fun _ hn => hn⟩).filter_mono inf_le_left
  have hlog : Real.log (1 - p + p * Real.exp s) - s * b + δ ≤ -δ := by
    have hl := Real.log_le_sub_one_of_pos hB
    dsimp [δ, r, pressureRemainder]
    linarith
  have hbound : ∀ᶠ n in treeAdmissible w,
      treeExpectation w n ({t | (PlaneTree.treeACount A t : ℝ) / n < b}.indicator 1) ≤
        ξ * Real.exp (-δ * n) := by
    filter_upwards [heb, hpos] with n hn hnpos
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have htail : ∀ t ∈ {t | (PlaneTree.treeACount A t : ℝ) / n < b},
        s * (n * b) ≤ s * PlaneTree.treeACount A t := by
      intro t ht
      have hfrac : (PlaneTree.treeACount A t : ℝ) < (n : ℝ) * b := by
        calc
          (PlaneTree.treeACount A t : ℝ) = (n : ℝ) * ((PlaneTree.treeACount A t : ℝ) / n) := by
            field_simp
          _ < _ := mul_lt_mul_of_pos_left ht hnr
      have := mul_le_mul_of_nonpos_left hfrac.le hs.le
      simpa only [mul_assoc] using this
    calc
      treeExpectation w n ({t | (PlaneTree.treeACount A t : ℝ) / n < b}.indicator 1) ≤
          ξ * Real.exp (n * (Real.log (1 - p + p * Real.exp s) - s * b + δ)) := hn _ htail
      _ ≤ ξ * Real.exp (-δ * n) := by
        apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
        convert this using 1
        ring
  apply squeeze_zero' (Eventually.of_forall fun n => treeExpectation_indicator_nonneg w n _)
  · filter_upwards [hbound] with n hn
    exact hn
  · have hnat : Tendsto (fun n : ℕ => (δ * (n : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hnat
    have hlim : Tendsto (fun n : ℕ => Real.exp (-δ * n)) atTop (𝓝 0) := by
      convert hexp using 1
      ext n
      congr 1
      ring
    have hlim' := (hlim.const_mul (ξ : ℝ)).mono_left
      (show treeAdmissible w ≤ atTop from inf_le_left)
    simpa using hlim'


/-- The marked-degree proportion concentrates around its equivalent-law mass. -/
lemma treeACount_concentration_posRadius
    (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    (hρ : 0 < radius w) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => treeExpectation w n
      ({t | ε < |(PlaneTree.treeACount A t : ℝ) / n -
        ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  let p : ℝ := ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k
  have hu := treeACount_upper_concentration_posRadius w h0 h2 hρ ξ hξ A ε hε
  have hl := treeACount_lower_concentration_posRadius w h0 h2 hρ ξ hξ A ε hε
  have hlim : Tendsto (fun n => treeExpectation w n
      ({t | p + ε < (PlaneTree.treeACount A t : ℝ) / n}.indicator 1) +
      treeExpectation w n ({t | (PlaneTree.treeACount A t : ℝ) / n < p - ε}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
    simpa using hu.add hl
  refine squeeze_zero'
    (Eventually.of_forall fun n => treeExpectation_indicator_nonneg w n _) ?_ hlim
  apply Eventually.of_forall
  intro n
  unfold treeExpectation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  rw [show (∑' k : ℕ, A.indicator (equivalentLaw w ξ) k) = p from rfl]
  by_cases ht : ε < |(PlaneTree.treeACount A t.1 : ℝ) / n - p|
  · have hor : p + ε < (PlaneTree.treeACount A t.1 : ℝ) / n ∨
        (PlaneTree.treeACount A t.1 : ℝ) / n < p - ε := by
      rcases le_total ((PlaneTree.treeACount A t.1 : ℝ) / n - p) 0 with hneg | hpos
      · right
        rw [abs_of_nonpos hneg] at ht
        linarith
      · left
        rw [abs_of_nonneg hpos] at ht
        linarith
    rcases hor with hupper | hlower
    · simp [Set.indicator, ht, hupper]
      positivity
    · simp [Set.indicator, ht, hlower]
      positivity
  · simp [Set.indicator, ht]
    positivity

end SimplyGeneratedNoncrossingPartitions.MarkedGrowth

namespace SimplyGeneratedNoncrossingPartitions

/-- Positive-radius concentration of the proportion of degrees in an arbitrary set. -/
theorem treeACount_concentration_posRadius
    (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    (hρ : 0 < radius w) (ξ : ℝ≥0) (hξ : IsParameter w ξ)
    (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => treeExpectation w n
      ({t | ε < |(PlaneTree.treeACount A t : ℝ) / n -
        ∑' k : ℕ, A.indicator (equivalentLaw w ξ) k|}.indicator 1))
      (treeAdmissible w) (𝓝 0) :=
  MarkedGrowth.treeACount_concentration_posRadius w h0 h2 hρ ξ hξ A ε hε

/-- Positive-radius convergence in probability of a fixed-degree proportion. -/
theorem theorem10_ii_posRadius
    (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k)
    (hρ : 0 < radius w) (ξ : ℝ≥0) (hξ : IsParameter w ξ) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => treeExpectation w n
      ({t | ε < |(t.degrees.count k : ℝ) / n - equivalentLaw w ξ k|}.indicator 1))
      (treeAdmissible w) (𝓝 0) := by
  classical
  have hcount (t : PlaneTree) : PlaneTree.treeACount {k} t = t.degrees.count k := by
    unfold PlaneTree.treeACount
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro j _
    simp
  have hmass : (∑' j : ℕ, ({k} : Set ℕ).indicator (equivalentLaw w ξ) j) =
      equivalentLaw w ξ k := by
    rw [tsum_eq_single k]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  simpa only [hcount, hmass] using
    treeACount_concentration_posRadius w h0 h2 hρ ξ hξ ({k} : Set ℕ) ε hε

end SimplyGeneratedNoncrossingPartitions
