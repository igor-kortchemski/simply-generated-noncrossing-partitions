/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Simply generated non-crossing partitions: the main results

The results of I. Kortchemski and C. Marzouk, *Simply generated non-crossing partitions* (Combin.
Probab. Comput. 26(4), 560–592, 2017; arXiv:1503.09174), on block sizes, enumeration, free
probability and geometric limits, restated with Mathlib only. Theorems 13, 16 and 17 and Corollary
18 are in a corrected or clarified form; their docstrings, and that of `offspringWeight`, say how.
The limit in Theorem 17 is only asserted to exist: its description as the stable lamination, and
the results of the paper on trees and paths, are proved in the accompanying formalization and are
not compared here.

Each `sorry` stands for a proof given in the accompanying formalization; the one in
`isCompact_insert_chordUnion` is a fact used inside the definition `toCompact`. Results are cited by
their numbers in arXiv:1503.09174.

Conventions.
* `NonCrossingPartition n` is the paper's `NC_n`; the element `l` of `[n]` is `l - 1 : Fin n`.
* A weight sequence is `w : ℕ → ℝ≥0`. The weight of a partition only involves `w k` for `k ≥ 1`;
  `w 0` is the weight of a leaf in the associated tree, and the hypothesis `w 0 = 1` is the paper's.
* `expectation w n F` is `E[F(P_n)]` for `P_n` of law `ℙ^w_n`. Limits are taken along the sizes `n`
  for which this law is defined (the filter `admissible w`).
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace SimplyGeneratedNoncrossingPartitions

/-! ## Simply generated non-crossing partitions -/

/-- No two distinct blocks alternate: there are no `a < b < c < d` with `a, c` in one block and
`b, d` in another. For points in convex position, this says that the convex hulls of the blocks
are pairwise disjoint. -/
def IsNonCrossing {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, ∀ a b c d : Fin n,
    a < b → b < c → c < d → a ∈ B → c ∈ B → b ∈ C → d ∈ C → B = C

/-- The non-crossing partitions of `[n]`. -/
abbrev NonCrossingPartition (n : ℕ) : Type :=
  {P : Finpartition (Finset.univ : Finset (Fin n)) // IsNonCrossing P}

instance (n : ℕ) : Fintype (NonCrossingPartition n) := Fintype.ofFinite _

/-- `Ω^w(P)`, the product over the blocks `B` of `P` of `w (size of B)`. -/
def blockWeight (w : ℕ → ℝ≥0) {n : ℕ} (P : NonCrossingPartition n) : ℝ≥0 :=
  ∏ B ∈ P.1.parts, w B.card

/-- The partition function `Z^w_n`, the total weight of the non-crossing partitions of `[n]`. -/
def partitionFunction (w : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ∑ P : NonCrossingPartition n, blockWeight w P

/-- `E[F(P_n)]` for `P_n` of law `ℙ^w_n(P) = Ω^w(P) / Z^w_n`. -/
def expectation (w : ℕ → ℝ≥0) (n : ℕ) (F : NonCrossingPartition n → ℝ) : ℝ :=
  (∑ P : NonCrossingPartition n, (blockWeight w P : ℝ) * F P) / (partitionFunction w n : ℝ)

/-- `ℙ^w_n(S)`. -/
def probability (w : ℕ → ℝ≥0) (n : ℕ) (S : Set (NonCrossingPartition n)) : ℝ :=
  expectation w n (S.indicator 1)

/-- `n → ∞` along the sizes for which `ℙ^w_n` is defined, that is `Z^w_n > 0`. -/
def admissible (w : ℕ → ℝ≥0) : Filter ℕ :=
  atTop ⊓ 𝓟 {n | 0 < partitionFunction w n}

/-- `X(P_n)` converges in distribution to `ν`, for `P_n` of law `ℙ^w_n`. -/
def ConvergesInLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (w : ℕ → ℝ≥0)
    (X : ∀ n : ℕ, NonCrossingPartition n → E) (ν : Measure E) : Prop :=
  ∀ F : E →ᵇ ℝ, Tendsto (fun n => expectation w n fun P => F (X n P)) (admissible w)
    (𝓝 (∫ x, F x ∂ν))

/-- The non-crossing partitions of `[n]` with all block sizes in `A`. -/
def constrained (A : Set ℕ) (n : ℕ) : Finset (NonCrossingPartition n) := by
  classical exact Finset.univ.filter fun P => ∀ B ∈ P.1.parts, B.card ∈ A

/-- `E[F(P^A_n)]` for `P^A_n` uniform among the partitions with all block sizes in `A`. -/
def uniformExpectation (A : Set ℕ) (n : ℕ) (F : NonCrossingPartition n → ℝ) : ℝ :=
  (∑ P ∈ constrained A n, F P) / ((constrained A n).card : ℝ)

/-- The probability of `S` for a uniform partition with all block sizes in `A`. -/
def uniformProbability (A : Set ℕ) (n : ℕ) (S : Set (NonCrossingPartition n)) : ℝ :=
  uniformExpectation A n (S.indicator 1)

/-- `n → ∞` along the sizes for which some partition has all its block sizes in `A`. -/
def constrainedSizes (A : Set ℕ) : Filter ℕ :=
  atTop ⊓ 𝓟 {n | (constrained A n).Nonempty}

/-- The limits along `admissible w` are not vacuous: if `w(k) > 0` for some `k ≥ 1`, then
`Z^w_n > 0` for infinitely many `n`. -/
theorem admissible_neBot (w : ℕ → ℝ≥0) (h : ∃ k, 1 ≤ k ∧ 0 < w k) : (admissible w).NeBot := by
  sorry

/-- The limits along `constrainedSizes A` are not vacuous, for a non-empty set `A` of positive
integers. -/
theorem constrainedSizes_neBot (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) :
    (constrainedSizes A).NeBot := by
  sorry

/-- `S_1(P)`, the size of the block containing `1` (zero if `n = 0`). -/
def firstBlockSize {n : ℕ} (P : NonCrossingPartition n) : ℕ :=
  if h : 0 < n then (P.1.part ⟨0, h⟩).card else 0

/-- `ζ_A(P)`, the number of blocks whose size belongs to `A`. -/
def blockCount {n : ℕ} (A : Set ℕ) (P : NonCrossingPartition n) : ℕ := by
  classical exact (P.1.parts.filter fun B => B.card ∈ A).card

/-- The probability, given `P`, that a uniform block of `P` has size `k`. -/
def uniformBlockSize {n : ℕ} (k : ℕ) (P : NonCrossingPartition n) : ℝ :=
  (blockCount {k} P : ℝ) / (P.1.parts.card : ℝ)

/-! ## The equivalent probability distribution (Section 3.1) -/

/-- `Φ(z) = ∑ w(k) z^k`, in `[0, ∞]`. -/
def phi (w : ℕ → ℝ≥0) (z : ℝ≥0) : ℝ≥0∞ := ∑' k : ℕ, (w k : ℝ≥0∞) * (z : ℝ≥0∞) ^ k

/-- `Ψ(z) = z Φ'(z) / Φ(z)`; only used where `Φ(z)` is finite. -/
def psi (w : ℕ → ℝ≥0) (z : ℝ≥0) : ℝ≥0∞ :=
  (∑' k : ℕ, (k : ℝ≥0∞) * (w k : ℝ≥0∞) * (z : ℝ≥0∞) ^ k) / phi w z

/-- The radius of convergence `ρ = (limsup w(k)^{1/k})⁻¹`, in `[0, ∞]`. -/
def radius (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  (limsup (fun k : ℕ => (w k : ℝ≥0∞) ^ (1 / (k : ℝ))) atTop)⁻¹

/-- `ν = lim_{t ↑ ρ} Ψ(t)`, and `ν = 0` if `ρ = 0`. As `Ψ` is nondecreasing on `[0, ρ)`, the limit
is the supremum. -/
def nu (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : (t : ℝ≥0∞) < radius w), psi w t

/-- `ξ` is the parameter attached to `w`: if `ν ≥ 1`, it is the number in `(0, ρ]` with
`Ψ(ξ) = 1`; if `ν < 1`, it is `ρ`. -/
def IsParameter (w : ℕ → ℝ≥0) (ξ : ℝ≥0) : Prop :=
  (1 ≤ nu w ∧ 0 < ξ ∧ (ξ : ℝ≥0∞) ≤ radius w ∧ psi w ξ = 1) ∨
    (nu w < 1 ∧ (ξ : ℝ≥0∞) = radius w)

/-- `π(k) = w(k) ξ^k / Φ(ξ)`, the probability distribution that the paper attaches to `w`. It is
equivalent to `w` if `ρ > 0`; if `ρ = 0`, then `ξ = 0` and `π` is the Dirac mass at `0`. -/
def equivalentLaw (w : ℕ → ℝ≥0) (ξ : ℝ≥0) (k : ℕ) : ℝ :=
  (w k : ℝ) * (ξ : ℝ) ^ k / (phi w ξ).toReal

/-- Well-posedness of Section 3.1, for `w(0) > 0` and `w(k) > 0` for some `k ≥ 2`: the parameter `ξ`
exists and is unique, `0 < Φ(ξ) < ∞`, and `π` is a probability law with mean `min(ν, 1)`. -/
theorem existsUnique_isParameter (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) :
    (∃! ξ : ℝ≥0, IsParameter w ξ) ∧
      ∀ ξ : ℝ≥0, IsParameter w ξ → 0 < phi w ξ ∧ phi w ξ < ∞ ∧ HasSum (equivalentLaw w ξ) 1 ∧
        HasSum (fun k : ℕ => (k : ℝ) * equivalentLaw w ξ k) (min (nu w) 1).toReal := by
  sorry

/-! ## Constrained partitions: Theorem 1, Example 9 and Proposition 12 -/

/-- `ξ = ξ_A`: `ξ > 0` and `1 + ∑_{i ∈ A} ξ^i = ∑_{i ∈ A} i ξ^i`, the sums being finite. -/
def IsConstrainedParameter (A : Set ℕ) (ξ : ℝ) : Prop :=
  0 < ξ ∧ Summable (A.indicator fun i : ℕ => (i : ℝ) * ξ ^ i) ∧
    1 + ∑' i : ℕ, A.indicator (fun i : ℕ => ξ ^ i) i =
      ∑' i : ℕ, A.indicator (fun i : ℕ => (i : ℝ) * ξ ^ i) i

/-- `π_A(k) = ξ^k / (1 + ∑_{i ∈ A} ξ^i)` for `k ∈ {0} ∪ A`, and `0` otherwise. -/
def constrainedLaw (A : Set ℕ) (ξ : ℝ) (k : ℕ) : ℝ :=
  ({0} ∪ A).indicator
    (fun k : ℕ => ξ ^ k / (1 + ∑' i : ℕ, A.indicator (fun i : ℕ => ξ ^ i) i)) k

/-- **Theorem 1.** Let `A` be a non-empty set of positive integers, `A ≠ {1}`, and let `P^A_n` be
uniform among the non-crossing partitions of `[n]` with block sizes in `A`. The number `ξ_A` exists
and is unique, and, as `n → ∞` along the sizes for which `P^A_n` is defined:
(i) `P(S_1(P^A_n) = k) → k π_A(k)` for `k ≥ 1`;
(ii) a uniform block of `P^A_n` has size `k` with probability tending to `π_A(k) / (1 - π_A(0))`,
for `k ≥ 1`;
(iii) for every set `C` of positive integers, `ζ_C(P^A_n) / n → π_A(C)` in probability and in
mean. -/
theorem theorem1 (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) :
    (∃! ξ : ℝ, IsConstrainedParameter A ξ) ∧
    ∀ ξ : ℝ, IsConstrainedParameter A ξ →
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => uniformProbability A n {P | firstBlockSize P = k})
        (constrainedSizes A) (𝓝 (k * constrainedLaw A ξ k))) ∧
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => uniformExpectation A n (uniformBlockSize k))
        (constrainedSizes A) (𝓝 (constrainedLaw A ξ k / (1 - constrainedLaw A ξ 0)))) ∧
      (∀ C : Set ℕ, 0 ∉ C →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n => uniformProbability A n
            {P | ε < |(blockCount C P : ℝ) / n - ∑' k : ℕ, C.indicator (constrainedLaw A ξ) k|})
          (constrainedSizes A) (𝓝 0)) ∧
        Tendsto (fun n => uniformExpectation A n (fun P => (blockCount C P : ℝ)) / n)
          (constrainedSizes A) (𝓝 (∑' k : ℕ, C.indicator (constrainedLaw A ξ) k))) := by
  sorry

/-- The weights `w_A`: `w_A(0) = 1`, and `w_A(k)` is `1` if `k ∈ A` and `0` otherwise. -/
def constrainedWeight (A : Set ℕ) : ℕ → ℝ≥0 := ({0} ∪ A).indicator 1

/-- **Example 9**, general part: the parameter attached to `w_A` in Section 3.1 is `ξ_A`, and the
equivalent probability distribution is `π_A`. -/
theorem example9 (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) (ξ : ℝ≥0) :
    (IsParameter (constrainedWeight A) ξ ↔ IsConstrainedParameter A ξ) ∧
      (IsConstrainedParameter A ξ →
        ∀ k, equivalentLaw (constrainedWeight A) ξ k = constrainedLaw A ξ k) := by
  sorry

/-- **Example 9**, multiples of `m ≥ 1`: `π(k) = m / (1 + m)^{1 + k/m}` if `m ∣ k`, and `0`
otherwise. For `m = 1` this is `1 / 2^{k+1}`. -/
theorem example9_multiples (m : ℕ) (hm : 1 ≤ m) (ξ : ℝ)
    (hξ : IsConstrainedParameter {k | 1 ≤ k ∧ m ∣ k} ξ) (k : ℕ) :
    constrainedLaw {k | 1 ≤ k ∧ m ∣ k} ξ k =
      if m ∣ k then (m : ℝ) / (1 + m : ℝ) ^ (1 + (k : ℝ) / m) else 0 := by
  sorry

/-- **Example 9**, odd integers: `1 - 2z² - 2z³ + z⁴` has a unique root `z` in `[0, 1]`, and
`π(k) = (1 - z²) / (1 + z - z²) · z^k` if `k` is `0` or odd, and `0` otherwise. -/
theorem example9_odd :
    ∃ z : ℝ, (z ∈ Icc (0 : ℝ) 1 ∧ 1 - 2 * z ^ 2 - 2 * z ^ 3 + z ^ 4 = 0) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, 1 - 2 * y ^ 2 - 2 * y ^ 3 + y ^ 4 = 0 → y = z) ∧
      ∀ ξ : ℝ, IsConstrainedParameter {k | Odd k} ξ → ∀ k : ℕ,
        constrainedLaw {k | Odd k} ξ k =
          ({k | k = 0 ∨ Odd k} : Set ℕ).indicator
            (fun k => (1 - z ^ 2) / (1 + z - z ^ 2) * z ^ k) k := by
  sorry

/-- **Proposition 12.** With `Φ(z) = 1 + ∑_{k ∈ A} z^k` and `d = gcd(A)`, as `n → ∞` along the
multiples of `d`, the number of non-crossing partitions of `[n]` with block sizes in `A` is
equivalent to `d (Φ(ξ_A) / (2π Φ''(ξ_A)))^{1/2} (Φ(ξ_A) / ξ_A)^{n+1} n^{-3/2}`. -/
theorem proposition12 (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) (d : ℕ)
    (hd : ∀ e : ℕ, e ∣ d ↔ ∀ a ∈ A, e ∣ a) (ξ Φ Φ₂ : ℝ) (hξ : IsConstrainedParameter A ξ)
    (hΦ : Φ = 1 + ∑' k : ℕ, A.indicator (fun k : ℕ => ξ ^ k) k)
    (hΦ₂ : Φ₂ = ∑' k : ℕ, A.indicator (fun k : ℕ => (k : ℝ) * (k - 1) * ξ ^ (k - 2)) k) :
    Asymptotics.IsEquivalent (atTop ⊓ 𝓟 {n : ℕ | d ∣ n})
      (fun n : ℕ => ((constrained A n).card : ℝ))
      (fun n : ℕ => d * √(Φ / (2 * Real.pi * Φ₂)) * (Φ / ξ) ^ (n + 1) *
        (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  sorry

/-! ## Free probability: Theorems 2 and 13 -/

/-- The Cauchy transform `G_μ(z) = ∫ μ(dt) / (z - t)`. -/
def cauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ t, (z - (t : ℂ))⁻¹ ∂μ

/-- `κ_n`, `n ≥ 1`, are the free cumulants of `μ`: the series `R(z) = ∑_{n ≥ 0} κ_{n+1} z^n`
converges near `0`, and `K(z) = 1/z + R(z)` is the inverse of `G_μ` there, `G_μ(K(z)) = z`. -/
def IsFreeCumulantSequence (μ : Measure ℝ) (κ : ℕ → ℝ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), Summable (fun n : ℕ => (κ (n + 1) : ℂ) * z ^ n) ∧
    cauchyTransform μ (1 / z + ∑' n : ℕ, (κ (n + 1) : ℂ) * z ^ n) = z

/-- A compactly supported probability measure has free cumulants, and they are unique. -/
theorem existsUnique_isFreeCumulantSequence (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∃ κ : ℕ → ℝ, IsFreeCumulantSequence μ κ ∧
      ∀ κ' : ℕ → ℝ, IsFreeCumulantSequence μ κ' → ∀ n, 1 ≤ n → κ' n = κ n := by
  sorry

/-- The relation between moments and free cumulants (the paper's equation (1)): the `n`-th moment
of `μ` is the sum over the non-crossing partitions of `[n]` of the product of the free cumulants
of the block sizes. -/
theorem moment_eq_sum_freeCumulants (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ) (n : ℕ)
    (hn : 1 ≤ n) :
    ∫ t, t ^ n ∂μ = ∑ P : NonCrossingPartition n, ∏ B ∈ P.1.parts, κ B.card := by
  sorry

/-- `R(t) = ∑_{n ≥ 0} κ_{n+1} t^n` on the real line. -/
def rTransform (κ : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n : ℕ, κ (n + 1) * t ^ n

/-- `R'(t) = ∑_{n ≥ 0} (n + 1) κ_{n+2} t^n`. -/
def rTransformDeriv (κ : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * κ (n + 2) * t ^ n

/-- `ρ = (limsup κ_n^{1/n})⁻¹`, in `[0, ∞]`, for nonnegative `κ`. -/
def cumulantRadius (κ : ℕ → ℝ) : ℝ≥0∞ :=
  (limsup (fun n : ℕ => ENNReal.ofReal (κ n) ^ (1 / (n : ℝ))) atTop)⁻¹

/-- `ν = 1 + lim_{t ↑ ρ} (t² R'(t) - 1) / (t R(t) + 1)`, in `[-∞, ∞]`. -/
def IsCumulantNu (κ : ℕ → ℝ) (ν : EReal) : Prop :=
  Tendsto (fun t : ℝ =>
      ((1 + (t ^ 2 * rTransformDeriv κ t - 1) / (t * rTransform κ t + 1) : ℝ) : EReal))
    (comap ENNReal.ofReal (𝓝[<] cumulantRadius κ)) (𝓝 ν)

/-- `ξ ∈ (0, ρ]` and `R'(ξ) = 1/ξ²`. -/
def IsCumulantParameter (κ : ℕ → ℝ) (ξ : ℝ) : Prop :=
  0 < ξ ∧ ENNReal.ofReal ξ ≤ cumulantRadius κ ∧ rTransformDeriv κ ξ = 1 / ξ ^ 2

/-- **Theorem 2.** Let `μ` be a compactly supported probability measure on `ℝ`, not a Dirac mass,
with nonnegative free cumulants, and let `s_μ` be the maximum of its support. The limit `ν` exists.
If `ν ≥ 1`, there is a unique `ξ ∈ (0, ρ]` with `R'(ξ) = 1/ξ²`, and `s_μ = 1/ξ + R(ξ)`. If `ν < 1`,
then `ρ` is finite and positive and `s_μ = 1/ρ + R(ρ)`. -/
theorem theorem2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) (s : ℝ) (hs : IsGreatest μ.support s) :
    ∃ ν : EReal, IsCumulantNu κ ν ∧
      (1 ≤ ν → (∃! ξ : ℝ, IsCumulantParameter κ ξ) ∧
        ∀ ξ : ℝ, IsCumulantParameter κ ξ → s = 1 / ξ + rTransform κ ξ) ∧
      (ν < 1 → 0 < cumulantRadius κ ∧ cumulantRadius κ < ∞ ∧
        s = 1 / (cumulantRadius κ).toReal + rTransform κ (cumulantRadius κ).toReal) := by
  sorry

/-- **Theorem 13**, with the limit taken along the `n` whose moment is nonzero (a moment may
vanish for infinitely many `n`, as the odd moments of the semicircle law do). Under the assumptions
of Theorem 2, `(1/n) log ∫ tⁿ μ(dt)` tends to `log (1/ξ + R(ξ))` if `ν ≥ 1`, and to
`log (1/ρ + R(ρ))` if `ν < 1`, in which case `ρ` is finite and positive. The statement includes that
infinitely many moments are nonzero, and that `ν`, and `ξ` if `ν ≥ 1`, exist (`ξ` being unique). -/
theorem theorem13 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hdirac : ∀ a : ℝ, μ ≠ Measure.dirac a) (κ : ℕ → ℝ) (hκ : IsFreeCumulantSequence μ κ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ κ n) :
    (∃ᶠ n : ℕ in atTop, ∫ t, t ^ n ∂μ ≠ 0) ∧ ∃ ν : EReal, IsCumulantNu κ ν ∧
      (1 ≤ ν → (∃! ξ : ℝ, IsCumulantParameter κ ξ) ∧
        ∀ ξ : ℝ, IsCumulantParameter κ ξ →
          Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ t, t ^ n ∂μ))
            (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0})
            (𝓝 (Real.log (1 / ξ + rTransform κ ξ)))) ∧
      (ν < 1 → 0 < cumulantRadius κ ∧ cumulantRadius κ < ∞ ∧
        Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ t, t ^ n ∂μ))
          (atTop ⊓ 𝓟 {n : ℕ | ∫ t, t ^ n ∂μ ≠ 0})
          (𝓝 (Real.log (1 / (cumulantRadius κ).toReal +
            rTransform κ (cumulantRadius κ).toReal)))) := by
  sorry

/-! ## Block sizes: Theorems 15 and 16 -/

/-- **Theorem 15.** Let `w(0) = 1` and `w(k) > 0` for some `k ≥ 2`, let `P_n` have law `ℙ^w_n`, and
let `π` be the probability distribution attached to `w` (see `equivalentLaw`).
(i) `P(S_1(P_n) = k) → k π(k)` for `k ≥ 1`.
(ii) If `π(0) < 1`, a uniform block of `P_n` has size `k` with probability tending to
`π(k) / (1 - π(0))`, for `k ≥ 1`.
(iii) For every set `A` of positive integers, `ζ_A(P_n) / n → π(A)` in probability and in mean. -/
theorem theorem15 (w : ℕ → ℝ≥0) (h0 : w 0 = 1) (h2 : ∃ k, 2 ≤ k ∧ 0 < w k) (ξ : ℝ≥0)
    (hξ : IsParameter w ξ) :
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
  sorry

/-- `π(A) = ∑_{r ∈ A} π(r)`. -/
def mass (π : PMF ℕ) (A : Set ℕ) : ℝ := ∑' r : ℕ, A.indicator (fun r => (π r).toReal) r

/-- `∑_{r ∈ A} (r - 1) π(r)`. -/
def centredMoment (π : PMF ℕ) (A : Set ℕ) : ℝ :=
  ∑' r : ℕ, A.indicator (fun r : ℕ => ((r : ℝ) - 1) * (π r).toReal) r

/-- `∑_r (r - 1)² π(r)`, the variance of a distribution `π` of mean `1`. -/
def criticalVariance (π : PMF ℕ) : ℝ := ∑' r : ℕ, ((r : ℝ) - 1) ^ 2 * (π r).toReal

/-- `π` has mean `1`. -/
def IsCritical (π : PMF ℕ) : Prop := ∑' k : ℕ, (k : ℝ≥0∞) * π k = 1

/-- **Theorem 16**, with corrected covariances. Let `w(0) = 1`, and let `w` be equivalent to a
probability distribution `π` of mean `1` and finite variance `σ²` (positive, since `π(0) > 0`). For
sets `A_1, …, A_k` of positive integers, the vector `((ζ_{A_i}(P_n) - π(A_i) n) / √n)_i` converges
in distribution to a centred Gaussian vector `X` with
`Cov(X_i, X_j) = π(A_i ∩ A_j) - π(A_i) π(A_j) - m(A_i) m(A_j) / σ²`,
`m(A) = ∑_{r ∈ A} (r - 1) π(r)`.
For `i = j` this is `π(A_i) (1 - π(A_i)) - m(A_i)² / σ²`, and for disjoint `A_i`, `A_j` it is
`- π(A_i) π(A_j) - m(A_i) m(A_j) / σ²`; in print, both formulas have
`∑_{r ∈ A} (r - 1)² π(r)` in place of `m(A)`, and the variance has it without the square. -/
theorem theorem16 (w : ℕ → ℝ≥0) (h0 : w 0 = 1) (π : PMF ℕ) (hπ : IsCritical π)
    (hvar : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * π k < ∞)
    (hw : ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ ∀ k : ℕ, π k = (a * b ^ k * w k : ℝ≥0)) (k : ℕ)
    (A : Fin k → Set ℕ) (hA : ∀ i, 0 ∉ A i) :
    ∃ G : Measure (Fin k → ℝ), ProbabilityTheory.IsGaussian G ∧ (∀ i, ∫ x, x i ∂G = 0) ∧
      (∀ i j, ∫ x, x i * x j ∂G = mass π (A i ∩ A j) - mass π (A i) * mass π (A j) -
        centredMoment π (A i) * centredMoment π (A j) / criticalVariance π) ∧
      ConvergesInLaw w
        (fun n P i => ((blockCount (A i) P : ℝ) - mass π (A i) * n) / √(n : ℝ)) G := by
  sorry

/-! ## Geometric limits: Theorem 17, Corollary 18 and Theorem 3 -/

/-- The point `exp(-2iπ l/n)` of the unit circle, for the label `l = i + 1` of `[n]`. -/
def vertexPoint (n : ℕ) (i : Fin n) : ℂ :=
  Complex.exp (-2 * Complex.I * Real.pi * (((i : ℕ) + 1 : ℕ) : ℂ) / (n : ℂ))

/-- `i ≤ j`, and either `i = j`, or `i` and `j` are consecutive elements of a block of `P`; the
smallest and the largest element of a block also count as consecutive. -/
def IsConsecutive {n : ℕ} (P : NonCrossingPartition n) (i j : Fin n) : Prop :=
  i ≤ j ∧ j ∈ P.1.part i ∧
    ((∀ k ∈ P.1.part i, ¬ (i < k ∧ k < j)) ∨ ∀ k ∈ P.1.part i, i ≤ k ∧ k ≤ j)

/-- The chords of `P`: the union of the segments joining consecutive elements of a block. -/
def chordUnion {n : ℕ} (P : NonCrossingPartition n) : Set ℂ :=
  ⋃ (i : Fin n) (j : Fin n) (_ : IsConsecutive P i j), segment ℝ (vertexPoint n i) (vertexPoint n j)

/-- The union of the chords of `P`, with the point `1` added, is compact: it is a finite union of
segments and a point. -/
theorem isCompact_insert_chordUnion {n : ℕ} (P : NonCrossingPartition n) :
    IsCompact (insert 1 (chordUnion P)) := by
  sorry

/-- A non-crossing partition as a compact subset of the closed unit disk. The point `1`, which is
the vertex `n`, belongs to the union of the chords as soon as `n ≥ 1`; it is inserted to have a
nonempty set for `n = 0` too. -/
def toCompact (n : ℕ) (P : NonCrossingPartition n) : NonemptyCompacts ℂ where
  carrier := insert 1 (chordUnion P)
  isCompact' := isCompact_insert_chordUnion P
  nonempty' := ⟨1, mem_insert _ _⟩

/-- The Borel σ-algebra of the Hausdorff distance. -/
instance measurableSpaceCompacts : MeasurableSpace (NonemptyCompacts ℂ) := borel _

/-- `C(P)`, the largest angular length `min(t - s, 1 - (t - s))` of a chord
`[exp(-2iπs), exp(-2iπt)]` of `P`. -/
def longestChord (n : ℕ) (P : NonCrossingPartition n) : ℝ :=
  sSup (insert 0 {x : ℝ | ∃ i j : Fin n, IsConsecutive P i j ∧
    x = min (((j : ℕ) - (i : ℕ) : ℝ) / n) (1 - ((j : ℕ) - (i : ℕ) : ℝ) / n)})

/-- A slowly varying function at infinity. -/
def IsSlowlyVarying (L : ℝ → ℝ) : Prop :=
  Measurable L ∧ (∀ᶠ x in atTop, 0 < L x) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun x => L (c * x) / L x) atTop (𝓝 1)

/-- `μ` belongs to the domain of attraction of a stable law of index `α`, in the form given in
Section 4: either `α = 2` and `μ` has finite variance, or `μ([j, ∞)) = j^{-α} L(j)` with `L` slowly
varying. For `1 < α < 2` this is the usual characterization. For `α = 2` it is a sufficient
condition only: the full domain of attraction of the Gaussian law is larger (its laws are those
whose truncated variance is slowly varying). -/
def InDomainOfAttraction (μ : PMF ℕ) (α : ℝ) : Prop :=
  (α = 2 ∧ ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * μ k < ∞) ∨
    ∃ L : ℝ → ℝ, IsSlowlyVarying L ∧ ∀ j : ℕ, 1 ≤ j →
      (∑' k : ℕ, (Ici j).indicator μ k).toReal = (j : ℝ) ^ (-α) * L j

/-- The weights `μ(k) / μ(0)`, equivalent to `μ` and equal to `1` at `0`. The law `ℙ^μ_n` of
Section 4 is the one with these weights: it is the law for which the tree of `P_n` is a
Galton–Watson tree with offspring distribution `μ` conditioned to have `n + 1` vertices. (With the
weights `μ(k)` themselves the law is different, since `ℙ^w_n` ignores `w(0)`: two equivalent weight
sequences give the same law of trees, but not the same law of partitions.) -/
def offspringWeight (μ : PMF ℕ) (k : ℕ) : ℝ≥0 := (μ k).toNNReal / (μ 0).toNNReal

/-- **Theorem 17.** Fix `α ∈ (1, 2]`. There is a random compact subset `L_α` of the closed unit
disk such that, for every offspring distribution `μ` of mean `1` with `μ(0) + μ(1) < 1` in the
domain of attraction of a stable law of index `α` (see `InDomainOfAttraction`), if `P_n` has law
`ℙ^μ_n`, the law with weights `μ(k) / μ(0)` (see `offspringWeight`), then `P_n` converges in
distribution to `L_α` for the Hausdorff distance. The law of `L_α` is the same for all `μ`; this
statement does not describe it further. -/
theorem theorem17 (α : ℝ) (hα : 1 < α ∧ α ≤ 2) :
    ∃ L : Measure (NonemptyCompacts ℂ), IsProbabilityMeasure L ∧
      (∀ᵐ K : NonemptyCompacts ℂ ∂L, (K : Set ℂ) ⊆ Metric.closedBall 0 1) ∧
      ∀ μ : PMF ℕ, IsCritical μ → μ 0 + μ 1 < 1 → InDomainOfAttraction μ α →
        ConvergesInLaw (offspringWeight μ) toCompact L := by
  sorry

/-- **Corollary 18.** Fix `α ∈ (1, 2]`. There is a random variable `C_α` such that, under the
assumptions of Theorem 17, and with `P_n` of law `ℙ^μ_n` as there (the weights are `μ(k) / μ(0)`),
the length of the longest chord of `P_n` converges in distribution to `C_α`. -/
theorem corollary18 (α : ℝ) (hα : 1 < α ∧ α ≤ 2) :
    ∃ C : Measure ℝ, IsProbabilityMeasure C ∧
      ∀ μ : PMF ℕ, IsCritical μ → μ 0 + μ 1 < 1 → InDomainOfAttraction μ α →
        ConvergesInLaw (offspringWeight μ) longestChord C := by
  sorry

/-- The formula `(1/π) (3x - 1) / (x² (1 - x)² √(1 - 2x))` for the density on `[1/3, 1/2]`; it is
only used there. -/
def longestChordDensity (x : ℝ) : ℝ :=
  1 / Real.pi * ((3 * x - 1) / (x ^ 2 * (1 - x) ^ 2 * √(1 - 2 * x)))

/-- **Theorem 3.** Let `A` be a non-empty set of positive integers, `A ≠ {1}`. The length of the
longest chord of a uniform non-crossing partition of `[n]` with block sizes in `A` converges in
distribution to the law with density `(1/π) (3x - 1) / (x² (1 - x)² √(1 - 2x))` on `[1/3, 1/2]`. -/
theorem theorem3 (A : Set ℕ) (hA : A.Nonempty) (hA0 : 0 ∉ A) (hA1 : A ≠ {1}) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => uniformExpectation A n fun P => F (longestChord n P)) (constrainedSizes A)
      (𝓝 (∫ x in Icc (1 / 3 : ℝ) (1 / 2), F x * longestChordDensity x)) := by
  sorry

end SimplyGeneratedNoncrossingPartitions
