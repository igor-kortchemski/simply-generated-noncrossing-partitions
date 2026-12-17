# Simply generated non-crossing partitions

[![CI](https://github.com/igor-kortchemski/simply-generated-noncrossing-partitions/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/simply-generated-noncrossing-partitions/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge shows the build of the current `main` (strict build, the Challenge, and the axioms of
the 31 theorems). The local verification is in the [report](FORMALIZATION_REPORT.md#verification).
The full mechanical preflight of [Palomar](https://github.com/PalomarRegistry), a registry of Lean
formalizations, [passed on commit `42d94ef`](https://github.com/igor-kortchemski/simply-generated-noncrossing-partitions/actions/runs/50127825798)
on 17 December 2026; later commits change documentation only. The maintainer ran it with Palomar's
public workflow; it is not a submission, nor Palomar's own verification.

Lean 4 and Mathlib formalization of *Simply generated non-crossing partitions* by Igor Kortchemski
and Cyril Marzouk ([arXiv:1503.09174v1](https://arxiv.org/abs/1503.09174v1)), published in
*Combinatorics, Probability and Computing* 26(4) (2017) 560–592,
[doi:10.1017/S0963548317000050](https://doi.org/10.1017/S0963548317000050). **Every theorem,
proposition, lemma and corollary of the paper, and Example 9, is stated in Lean and proved, four of
them (Proposition 5, Theorems 16 and 17, Corollary 18) in corrected form. The proofs use only the
axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](Challenge.lean) · [correspondence record](FORMALIZATION_REPORT.md) ·
[verification](#verify).

## Main results

Given weights $w=(w(i);i\ge1)$, a non-crossing partition of $[n]$ is drawn with probability
proportional to the product of the weights of its block sizes; with $w=1_{A}$ it is uniform among
those with block sizes in $A$. Through a bijection with plane trees it becomes a simply generated
tree. Names below are in the namespace `SimplyGeneratedNoncrossingPartitions`, in the folder
[Results](SimplyGeneratedNoncrossingPartitions/Results), one file per result.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](SimplyGeneratedNoncrossingPartitions/Results/Theorem1.lean) | uniform partitions with block sizes in $A$: limits of the size of the block of 1, of the size of a uniform block, and of the proportions of blocks |
| Theorem 2 | [`theorem2`](SimplyGeneratedNoncrossingPartitions/Results/Theorem2.lean) | maximum of the support of a compactly supported measure with nonnegative free cumulants, through its $R$-transform |
| Theorem 3 | [`theorem3`](SimplyGeneratedNoncrossingPartitions/Results/Theorem3.lean) | explicit limit density of the length of the longest chord, the same for every $A\ne\{1\}$ |
| Proposition 12 | [`proposition12`](SimplyGeneratedNoncrossingPartitions/Results/Proposition12.lean) | asymptotic number of non-crossing partitions of $[n]$ with block sizes in $A$ |
| Theorem 13 | [`theorem13`](SimplyGeneratedNoncrossingPartitions/Results/Theorem13.lean) | exponential growth rate of the moments, for nonnegative free cumulants |
| Theorem 15 | [`theorem15`](SimplyGeneratedNoncrossingPartitions/Results/Theorem15.lean) | the limits of Theorem 1 for general weights |
| Theorem 16 | [`theorem16`](SimplyGeneratedNoncrossingPartitions/Results/Theorem16.lean) | joint central limit theorem for the numbers of blocks with sizes in given sets, with corrected covariances |
| Theorem 17 | [`theorem17`](SimplyGeneratedNoncrossingPartitions/Results/Theorem17.lean), [`theorem17_limit`](SimplyGeneratedNoncrossingPartitions/Results/Theorem17Limit.lean) | convergence in law, for the Hausdorff distance, to the stable lamination of index $\alpha\in(1,2]$ (the Brownian triangulation if $\alpha=2$) |
| Corollary 18 | [`corollary18`](SimplyGeneratedNoncrossingPartitions/Results/Corollary18.lean) | convergence in law of the length of the longest chord |

The other results are Propositions 4 to 7, Corollary 8, Propositions 19 and 20 (bijections with
plane trees and coding by Łukasiewicz paths), Example 9, Theorems 10 and 11 (Janson) and 21
(Duquesne), which the paper cites and which are proved here, and Lemmas 22 and 23. The
[report](FORMALIZATION_REPORT.md#result-correspondence) lists them all, with six added statements
(for instance, that free cumulants exist and are unique).

**Corrections.** The formalization found errors in the paper. Those that change a formal statement
are the covariances in Theorem 16, the definition of the transformation in Proposition 5, and the
weights $\mu(k)/\mu(0)$ that define the law in Theorem 17 and Corollary 18; Theorem 13 is only
clarified. See [Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper).

**Compared statements.** [Challenge.lean](Challenge.lean) states the results of the table,
Example 9 and five of the added statements with Mathlib alone, so that they can be read without the
rest of the project. A program, Lean's Comparator, checks that the theorems proved here are exactly
these. The Challenge contains `theorem17`, which says that a limit exists and is the
same for every offspring law of index $\alpha$, but not `theorem17_limit`, which identifies it with
the stable lamination: that statement and those on trees and paths use definitions of
random-trees-lean. They are proved here but not compared.

Not formalized: Example 14, which is partly incorrect, the unnumbered remarks (among them, in
Section 3.1, the variance of $\pi$ and the uniqueness of the equivalent law of mean 1), and
Section 5 (Extensions).

## Where to start

- [Challenge.lean](Challenge.lean): the main results with every definition they need, importing only
  Mathlib. Its `sorry`s are deliberate holes, filled by [Solution.lean](Solution.lean).
- [MainStatements.lean](SimplyGeneratedNoncrossingPartitions/MainStatements.lean) and
  [TreeStatements.lean](SimplyGeneratedNoncrossingPartitions/TreeStatements.lean): the definitions
  used in the statements, over Mathlib alone and over random-trees-lean.
- [Results/](SimplyGeneratedNoncrossingPartitions/Results): the statements, one file per result.
- [Proofs/](SimplyGeneratedNoncrossingPartitions/Proofs): the proofs. Each file begins with a short
  description.
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.1.0, the Lake
  dependency `bgw`): plane trees, Galton–Watson laws, stable excursions and laminations. The report
  says [what comes from it](FORMALIZATION_REPORT.md#proofs-and-their-relation-to-the-paper).

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`) and random-trees-lean `v1.1.0` (commit
`099711584b85c3fbd80ed0601fe9f370fe074f5f`), locked in [lake-manifest.json](lake-manifest.json).
Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/simply-generated-noncrossing-partitions.git
cd simply-generated-noncrossing-partitions
lake exe cache get
lake build --wfail SimplyGeneratedNoncrossingPartitions Solution
lake build Challenge
```

Do not run `lake update`. In VS Code, open the cloned folder itself. To compare the Challenge with
the Solution, run `python3 -I scripts/local_compare.py ../compare-out` from the clone; the output
folder must lie outside the clone and be new or empty. The script checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, and replays the Solution
in two kernel checkers shipped with Lean, `leanchecker` and NanoDa. It runs without the sandbox of
`lake comparator` and is not the Palomar preflight. The [CI
workflow](.github/workflows/lean_action_ci.yml) runs the builds above and checks the axioms of the
31 theorems; it does not run the comparison.

## How it was made

The formalization was produced with AI coding agents under the direction of Igor Kortchemski, a
coauthor of the paper. The statements were drafted, audited against the paper by independent agents
of two model families, and approved by him before the proofs began; the main ones were also read
back by agents that had not seen the paper. The statements did not change after that. The kernel
checked every proof, and independent agents audited the main ones. No human line-by-line review of
the proofs is claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not cover
the paper, which is not redistributed here. Author and maintainer of the formalization: Igor
Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through
the [issue
tracker](https://github.com/igor-kortchemski/simply-generated-noncrossing-partitions/issues) or a
pull request, keeping the pinned versions and the statements unchanged.
