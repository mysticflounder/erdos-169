# Erdős problem 169 · whole-block deletion and reciprocal sums

Version 1.1.0, 30 December 2026. [doi:10.5281/zenodo.25776355](https://doi.org/10.5281/zenodo.25776355)

**Partial result.** For each fixed r ≥ 2 we prove

    liminf as k → ∞ of f(k) / log Wᵣ(k) ≥ 1/(r−1).

Here f(k) is the supremum of the reciprocal sums of sets of positive integers containing no k-term arithmetic progression with positive common difference. Wᵣ(k) is the first interval length forcing such a monochromatic progression in every r-colouring. [Erdős problem 169](https://www.erdosproblems.com/169) asks whether the two-colour ratio tends to infinity. That question remains open.

## What the construction preserves

Take k-AP-free sets A ⊆ [0,N) and Z ⊆ ℕ, with N ≥ 1. In the product formed by the blocks zM + A, assume M−N ≥ M/G with integer G ≥ 2. We can remove entire blocks while keeping **the prescribed radix M and every digit of A in each retained block**.

- For the prime-power deletion rule in [Lemma 1](proof.md), [the exact threshold](Erdos169/Threshold.lean) is k > T(G) for k ≥ 3. For G = 3 the last failure is 126 and the first success is 127.
- A [different periodic rule](Erdos169/Quadratic.lean) works for all k ≥ 1024G². A single pattern depending only on G works for every admissible input and every translate. For finite Z we can protect zero and lose at most a 1/(2G) fraction of any nonnegative weight.
- At k = 1024G² and G ≥ 3, [some inputs](Erdos169/Loss.lean) require losing at least a 1/(3072G) fraction of the blocks. This shows the order of loss for whole-block deletion. The example places no such restriction on general product constructions.

## Numerical consequences

For integers G,r ≥ 2 and k ≥ min(4G⁴, 1024G²), the harmonic and product estimates are

    f(k) ≥ (log(Wᵣ(k)−1) − 1) / (r − 1 + 2/G),
    rₖ(Mm) ≥ (1 − 1/(2G)) rₖ(n) rₖ(m),   M = ⌈Gn/(G−1)⌉.

Here n,m ≥ 1 and rₖ(n) is the maximum size of a k-AP-free subset of an interval of length n. At the exact output length nm, put s = ⌊√k⌋. We also obtain

    rₖ(nm) ≥ (1 − 64/s) rₖ(n) rₖ(m)   for k ≥ 1.

This last bound is informative for s > 64. See the [proof guide and theorem map](FORMALIZATION.md) for the derivations.

## Verification

The [original argument](proof.md) gives the bounds with k ≥ 16G⁴. The [PDF](paper/erdos-169.pdf) contains this argument and the [Lean proof guide](FORMALIZATION.md), typeset by `scripts/build-pdf.sh`. The argument was written by an AI agent (Claude Opus 5.6, Anthropic) on 24 December 2026. The [single AI referee report](referee/0169-proof1.json) records the original review. The whole-block deletion results and the Lean development were written by an AI agent (ChatGPT 6.3 Astra Pro, OpenAI) in [pull request #2](https://github.com/mysticflounder/erdos-169/pull/2); the referee report does not cover them. The Lean development uses a shorter stride argument and a finite supremum argument, and proves additional results. The C and Python programs are separate diagnostic checks.

With [Elan](https://github.com/leanprover/elan) installed, run the following in the repository root. The first command fetches the Mathlib cache for the imports used here.

```bash
lake exe cache get $(awk '/^import Mathlib/{print $2}' Erdos169/*.lean | sort -u)
bash scripts/check.sh
```

The toolchain and dependencies are pinned. The check builds the library and inspects the transitive axioms of 21 results. The [CI workflow](.github/workflows/check.yml) runs the same two commands on every push to main. No human peer review is claimed.

## Earlier work

The two-colour estimates have predecessors. The r-colour lower limit also follows from Lemmas 1 and 2 and Section 4 of [Koch's note](https://doi.org/10.5281/zenodo.24697572). Earlier modular sieves also yield the original finite multicolour and numerical product bounds by the deductions in [Earlier work](PRIOR_ART.md). We make no priority claim for those consequences. A second search found no source stating the whole-block deletion results. Some special cases of the later bounds follow from earlier work; [Earlier work](PRIOR_ART.md#the-whole-block-deletion-results) lists them. The [novelty discussion](https://github.com/mysticflounder/erdos-169/issues/1) distinguishes the preservation property from the inequalities and records the limits of the search.

## Licence

[CC BY 4.0 for text and data, MIT for code](LICENSE).
