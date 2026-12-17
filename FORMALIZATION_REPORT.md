# Formalization report

Lean 4 formalization of *Simply generated non-crossing partitions* by Igor Kortchemski and Cyril
Marzouk. Names are in the namespace `SimplyGeneratedNoncrossingPartitions`.

## Scope and versions

- **Paper formalized:** arXiv:1503.09174v1, the only arXiv version on 7 December 2026. SHA-256 of
  the files read: e-print `7190957ec3172b2ba55408aed07f49bec08b0822623ac36efc08bb85fbcbd3b3`, PDF
  `2b1dc3646a65bdce7c1778b4cfcd2645846958af0bdd839363d23decb4cae5a8`.
- **Published version:** Combin. Probab. Comput. 26(4) (2017) 560–592,
  doi:10.1017/S0963548317000050. This report uses the arXiv numbering; the journal's is in the
  table below.
- **In scope:** every theorem, proposition, lemma and corollary, including Theorems 10, 11 and 21,
  which the paper cites from Janson and Duquesne, and Example 9.
- **Not formalized:** Example 14 (see [Corrections](#corrections-to-the-paper)), the unnumbered
  remarks (among them, in Section 3.1, the variance formula $\xi\Psi'(\xi)$ and the uniqueness of
  the equivalent law of mean 1), and Section 5 (Extensions).

## Result correspondence

Each statement is in `Results/`, in the file named after the result (`theorem17_limit` is in
`Theorem17Limit.lean`). "Compared" says whether [Challenge.lean](Challenge.lean) contains it. All
are proved.

| arXiv v1 | Journal | Lean | Compared | Notes |
| --- | --- | --- | --- | --- |
| Theorem 1 | 1.1 | `theorem1` | yes | includes that $\xi_A$ exists and is unique |
| Theorem 2 | 1.2 | `theorem2` | yes | includes that $\nu$ exists, and $\xi$ if $\nu\ge1$ |
| Theorem 3 | 1.3 | `theorem3` | yes | |
| Proposition 4 | 2.1 | `proposition4` | no | |
| Proposition 5 | 2.2 | `proposition5` | no | corrected (C3) |
| Proposition 6 | 2.3 | `proposition6` | no | |
| Proposition 7 | 2.4 | `proposition7` | no | |
| Corollary 8 | 2.5 | `corollary8` | no | |
| Example 9 | Example 1 | `example9`, `example9_multiples`, `example9_odd` | yes | |
| Theorem 10 | 3.1 | `theorem10` | no | cited from Janson, proved here |
| Theorem 11 | 3.2 | `theorem11` | no | cited from Janson, proved here |
| Proposition 12 | 3.3 | `proposition12` | yes | |
| Theorem 13 | 3.4 | `theorem13` | yes | clarified (C4) |
| Theorem 15 | 3.5 | `theorem15` | yes | |
| Theorem 16 | 3.6 | `theorem16` | yes | corrected (C1); any sets $A_i$, disjoint or not |
| Theorem 17 | 4.1 | `theorem17`, `theorem17_limit` | first only | corrected (C2) |
| Corollary 18 | 4.2 | `corollary18` | yes | corrected (C2) |
| Proposition 19 | 4.3 | `proposition19` | no | |
| Proposition 20 | 4.4 | `proposition20` | no | |
| Theorem 21 | 4.5 | `theorem21` | no | cited from Duquesne, proved here |
| Lemmas 22, 23 | 4.6, 4.7 | `lemma22`, `lemma23` | no | pathwise form, see below |

Added statements:

| Lean | Compared | Content |
| --- | --- | --- |
| `existsUnique_isParameter` | yes | Section 3.1: $\xi$ exists and is unique, $0<\Phi(\xi)<\infty$, and $\pi$ is a probability law of mean $\min(\nu,1)$ |
| `existsUnique_isFreeCumulantSequence` | yes | a compactly supported probability measure has free cumulants, and they are unique |
| `moment_eq_sum_freeCumulants` | yes | formula (1) of the paper, between moments and free cumulants |
| `admissible_neBot`, `constrainedSizes_neBot` | yes | the law of the random partition is defined for infinitely many $n$, so the limits are not vacuous |
| `treeAdmissible_neBot` | no | the same for trees |

The comparison also includes `isCompact_insert_chordUnion`, a fact used inside the definition
`toCompact`: 18 declarations in all.

What the comparison checks about Theorem 17 is therefore the existence of a limit law
that depends only on $\alpha$. Its identification with the stable lamination, `theorem17_limit`, is
proved in this repository and checked by the kernel, but is not compared with a statement written
over Mathlib alone.

## Corrections to the paper

Each error below was checked again, independently, against the source. All of them are also in the
journal version, unless stated.

**C1. Theorem 16, covariances.** With $m(A)=\sum_{r\in A}(r-1)\pi(r)$, the variance of $X_A$ is
$\pi(A)(1-\pi(A))-m(A)^2/\sigma^2$, and for disjoint $A$, $B$ the covariance is
$-\pi(A)\pi(B)-m(A)m(B)/\sigma^2$. In print, both have $\sum_{r\in A}(r-1)^2\pi(r)$ in place of
$m(A)$, and the variance has it without the square. For the number of blocks of a uniform
non-crossing partition, the printed variance is $-1/2$; the correct one is $1/8$.

**C2. The law $\mathbb P^\mu_n$ in Theorem 17 and Corollary 18.** Section 3.1 says that equivalent
weights $\widetilde w(i)=ab^iw(i)$ give the same law of partitions. This holds for trees, but for
partitions only if $a=1$, because $\mathbb P^w_n$ does not involve $w(0)$. The law for which the
tree of $P_n$ is a conditioned Galton–Watson tree with offspring law $\mu$, which the proofs use,
has the weights $\mu(k)/\mu(0)$ (`offspringWeight`).

**C3. The transformation $\mathcal B$ in Proposition 5.** In its definition, the "youngest ancestor"
must be the oldest one, the closest to the root. With the youngest, the statement already fails for
$n=2$.

**C4. Theorem 13 (clarification).** The limit is taken along the $n$ whose moment is nonzero: the
odd moments of the semicircle law vanish. The paper implies it, since it only considers the $n$ for
which the total weight of the non-crossing partitions of $[n]$ is positive.

The following errors affect no formal statement:

- Section 3.3: $\log s_\mu=\limsup\frac1n\log\int t^n\mu(dt)$ needs the assumption of Theorem 2 that
  the free cumulants are nonnegative; it fails for a law with support $\{-2,1\}$.
- Proof of Theorem 15 (ii): $n-N_0$ must be $n+1-N_0$.
- Example 14: in (i), the arcsine law has a negative free cumulant, so Theorems 2 and 13 do not
  apply; in (ii), the equation is $\mathrm{csch}(z_*)(1-z_*)=1$; in (iii), correct in arXiv v1, the
  journal prints coth for cot; in (iv), the cumulants are nonnegative only under more assumptions.
- Remark (iii) after Theorem 15: the root must be excluded.
- Section 4: for $\alpha=2$, the condition given for the domain of attraction is sufficient, not
  necessary.
- Misprints: the lexicographical order omits the case of an ancestor; "Theorem 15 (ii)" for (iii)
  before Theorem 16; the range of $\ell$ in the proof of Proposition 20.

## Form of the statements

- **Labels.** The element $l$ of $[n]$ is `l - 1 : Fin n`. A vertex of a plane tree is the list of
  its child indices, numbered from 0.
- **Limits** are taken along the sizes for which the law is defined (`admissible`,
  `constrainedSizes`, `treeAdmissible`), or along the multiples of $\gcd(A)$ in Proposition 12.
- **The distribution $\pi$.** Section 3.1 is stated with $\Phi$, $\Psi$, $\rho$, $\nu$ valued in
  $[0,\infty]$. If $\rho=0$, then $\xi=0$ and $\pi$ is the Dirac mass at 0, as in the paper.
- **Free cumulants** are defined by the $R$-transform: $K(z)=1/z+R(z)$ is the inverse of the Cauchy
  transform near 0. Formula (1) is then a theorem.
- **Domain of attraction.** `InDomainOfAttraction` is the paper's condition: $\alpha=2$ and finite
  variance, or $\mu([j,\infty))=j^{-\alpha}L(j)$ with $L$ slowly varying. For $\alpha=2$ this
  excludes some laws of the Gaussian domain of attraction, so Theorems 17 and 21 and Corollary 18
  are not proved for those.
- **Partitions as compact sets.** `toCompact n P` is the union of the chords joining consecutive
  elements of the blocks; the point 1, the vertex $n$, is added only to have a nonempty set for
  $n=0$.
- **The limit of Theorem 17.** `theorem17_limit` gives it as the closure of the union
  $\mathbf L(X^{\mathrm{ex}}_\alpha)$ of the chords coded by the stable excursion. The closure
  matters only for $\alpha=2$, where the relation used in this encoding gives two sides of each
  triangle of the Brownian triangulation.
- **Lemmas 22 and 23** hold for almost every path of the excursion and for every subsequential limit
  at once (`IsSubsequentialLimit`), without choosing a coupling. No separate Lean statement says
  that such limits exist for almost every path.

## Proofs and their relation to the paper

None of the results that the paper cites is assumed. The proofs use
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) for plane trees and their
bijection with non-crossing partitions, conditioned Galton–Watson trees, local limit theorems,
stable excursions, and stable laminations. That library already contains the convergence of simply
generated non-crossing partitions to stable laminations. For Propositions 6 and 7, Corollary 8,
Theorems 17 and 21 and Lemmas 22 and 23, the work done here is mostly the passage from its results
to the paper's statements.

| Result | Proof here | Paper |
| --- | --- | --- |
| Propositions 4, 5, 19, 20 | combinatorial, on depth-first words, with the library's bijection between partitions and plane trees | same ideas |
| Propositions 6, 7, Corollary 8 | from the library's bijections and weight identities | same ideas |
| Theorem 10 | exponential marking of the degrees and Theorem 11; an exact identity for the root; a separate argument when $\rho=0$ | cited |
| Theorem 11 | truncation of the weights and a local limit theorem | cited |
| Proposition 12 | local limit theorem for critical trees, with the lattice span | singularity analysis |
| Theorem 13 | Theorem 11 applied to the weights $\kappa_i(\mu)$ | same |
| Theorem 2 | Theorem 13 and the growth of the even moments | Theorem 13 |
| Theorems 1, 15 | Theorem 10; Theorem 1 is a special case of Theorem 15 | same |
| Theorem 16 | Fourier analysis of the conditioned degree counts | cited from Janson |
| Theorem 17 | convergence theorems of the library, for $\alpha=2$ and $\alpha<2$ | Lemmas 22, 23 for $\alpha<2$ |
| Corollary 18 | the longest chord as a continuous function of the compact set | same |
| Theorem 3 | convergence as in Corollary 18; the limit density is computed by counting binary trees according to the three branches at a central vertex | density cited from Aldous |
| Theorem 21 | convergence theorem of the library and comparison of the time scales | cited |

A different Lean proof does not check the corresponding argument of the paper.

## Verification

- **Pins:** Lean 4.35.0; Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`;
  random-trees-lean v1.1.0, commit `099711584b85c3fbd80ed0601fe9f370fe074f5f`.
- **Checked revisions.** The local checks below were run on 17 December 2026 in a fresh clone of
  this repository, with random-trees-lean built from source, on its first commit `c493db6` or the
  next one, `c4ce7a5`. The CI and the Palomar preflight ran the same day on `42d94ef`. All commits
  after `c493db6` change documentation only.
- **Build and axioms.** The commands of the README pass, with warnings as errors for the library and
  the Solution. Each of the 31 theorems depends on no axiom other than `propext`,
  `Classical.choice` and `Quot.sound`.
- **Comparison.** Comparator is the program of the Lean toolchain that checks a Solution against a
  Challenge. `lake comparator`, in its sandbox, accepts the Solution: the 18 declarations of
  [comparator.json](comparator.json) have the statements of the Challenge, use only the permitted
  axioms, and are accepted by Lean's kernel. `scripts/local_compare.py` also passes, with a replay of
  the exported Solution by `leanchecker` and by NanoDa, an independent checker. These are local runs.
- **CI.** The [run on `42d94ef`](https://github.com/igor-kortchemski/simply-generated-noncrossing-partitions/actions/runs/50127591258)
  passed: strict build of the library and the Solution, the Challenge, and the axioms of the 31
  theorems.
- **Palomar preflight.** The full mechanical preflight of
  [Palomar](https://github.com/PalomarRegistry), a registry of Lean formalizations,
  [passed on `42d94ef`](https://github.com/igor-kortchemski/simply-generated-noncrossing-partitions/actions/runs/50127825798)
  (pipeline commit `371b10270cd842146ac1d535cfa756092da526ff`). It rebuilt the Solution in a
  sandbox; `lake comparator` accepted the 18 declarations with Lean's kernel, and the independent
  checkers con-ron and NanoDa accepted the exported Solution. The maintainer ran it with Palomar's
  public workflow: it is distinct from Palomar's own verification of a submitted commit.
- **Statements.** Independent agents of two model families audited the statements against the paper;
  the combinatorial ones (Propositions 4 to 7, 19 and 20, Corollary 8) were also tested on all
  non-crossing partitions of $[n]$ for $n\le6$ or $7$. The main ones were read back by agents that
  saw only the Lean text. The author approved all of them, corrections included, before the proofs
  began. A comparison of the declarations after the last proof confirmed that none had changed.
- **Proofs.** Independent agents audited, with no defect found, the proofs of Theorems 1, 2, 3, 10,
  11, 13, 15, 16 and 17 and Lemmas 22 and 23, and, partly by reading statements only, those of
  Propositions 4, 5 and 12, Example 9, Theorem 21, Corollary 18 and three added statements
  (`existsUnique_isParameter`, `existsUnique_isFreeCumulantSequence`,
  `moment_eq_sum_freeCumulants`). The other proofs were checked by the kernel only.

Building and kernel checking show that the Lean statements follow from the listed axioms. They do
not show that the statements say what the paper says, which only reading them can do.
