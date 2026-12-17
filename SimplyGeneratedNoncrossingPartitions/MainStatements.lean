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
# Main statements

The results of I. Kortchemski and C. Marzouk, *Simply generated non-crossing partitions*, on block
sizes, enumeration, free probability and geometric limits, stated over Mathlib alone. Results are
cited by their numbers in arXiv:1503.09174.

Conventions.
* `NonCrossingPartition n` is the paper's `NC_n`; the element `l` of `[n]` is `l - 1 : Fin n`.
* A weight sequence is `w : ℕ → ℝ≥0`. The weight of a partition only involves `w k` for `k ≥ 1`;
  `w 0` is the weight of a leaf in the associated tree, and the hypothesis `w 0 = 1` is the paper's.
* `expectation w n F` is `E[F(P_n)]` for `P_n` of law `ℙ^w_n`. Limits are taken along the sizes `n`
  for which this law is defined (the filter `admissible w`).
-/

@[expose] public section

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

/-- The weights `w_A`: `w_A(0) = 1`, and `w_A(k)` is `1` if `k ∈ A` and `0` otherwise. -/
def constrainedWeight (A : Set ℕ) : ℕ → ℝ≥0 := ({0} ∪ A).indicator 1

/-! ## Free probability: Theorems 2 and 13 -/

/-- The Cauchy transform `G_μ(z) = ∫ μ(dt) / (z - t)`. -/
def cauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ t, (z - (t : ℂ))⁻¹ ∂μ

/-- `κ_n`, `n ≥ 1`, are the free cumulants of `μ`: the series `R(z) = ∑_{n ≥ 0} κ_{n+1} z^n`
converges near `0`, and `K(z) = 1/z + R(z)` is the inverse of `G_μ` there, `G_μ(K(z)) = z`. -/
def IsFreeCumulantSequence (μ : Measure ℝ) (κ : ℕ → ℝ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), Summable (fun n : ℕ => (κ (n + 1) : ℂ) * z ^ n) ∧
    cauchyTransform μ (1 / z + ∑' n : ℕ, (κ (n + 1) : ℂ) * z ^ n) = z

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

/-! ## Block sizes: Theorems 15 and 16 -/

/-- `π(A) = ∑_{r ∈ A} π(r)`. -/
def mass (π : PMF ℕ) (A : Set ℕ) : ℝ := ∑' r : ℕ, A.indicator (fun r => (π r).toReal) r

/-- `∑_{r ∈ A} (r - 1) π(r)`. -/
def centredMoment (π : PMF ℕ) (A : Set ℕ) : ℝ :=
  ∑' r : ℕ, A.indicator (fun r : ℕ => ((r : ℝ) - 1) * (π r).toReal) r

/-- `∑_r (r - 1)² π(r)`, the variance of a distribution `π` of mean `1`. -/
def criticalVariance (π : PMF ℕ) : ℝ := ∑' r : ℕ, ((r : ℝ) - 1) ^ 2 * (π r).toReal

/-- `π` has mean `1`. -/
def IsCritical (π : PMF ℕ) : Prop := ∑' k : ℕ, (k : ℝ≥0∞) * π k = 1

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
  refine IsCompact.insert (isCompact_iUnion fun i => isCompact_iUnion fun j =>
    isCompact_iUnion fun _ => ?_) 1
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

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

/-- The formula `(1/π) (3x - 1) / (x² (1 - x)² √(1 - 2x))` for the density on `[1/3, 1/2]`; it is
only used there. -/
def longestChordDensity (x : ℝ) : ℝ :=
  1 / Real.pi * ((3 * x - 1) / (x ^ 2 * (1 - x) ^ 2 * √(1 - 2 * x)))

end SimplyGeneratedNoncrossingPartitions
