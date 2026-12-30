# Lean proof guide

Start at [Erdos169.lean](Erdos169.lean). All declarations below live in namespace `Erdos169`. The arguments prove the statements in [proof.md](proof.md) and extend their range. They do not depend on the informal priority comparison, the AI report or the numerical test programs.

This guide and the Lean development were written by an AI agent (ChatGPT 6.3 Astra Pro, OpenAI) in [pull request #2](https://github.com/mysticflounder/erdos-169/pull/2). The section [Statements proved in Lean](#statements-proved-in-lean) and the theorem numbers in the table were written by an AI agent (Claude Opus 5.5, Anthropic) on 30 December 2026, from the Lean statements. No human peer review is claimed.

## Statements proved in Lean

The numbering continues that of [proof.md](proof.md). Each statement below follows from the Lean declarations named after it.

*Notation.* Let k ≥ 1. A set A ⊆ ℕ is *k-AP-free* if it contains no x, x+d, …, x+(k−1)d with d ≥ 1. For M ≥ 1 and A, Z ⊆ ℕ let

    B_M(A, Z) = {x ∈ ℕ : x mod M ∈ A and ⌊x/M⌋ ∈ Z},

the union of the blocks zM + A over z ∈ Z. For an integer G ≥ 2, an *admissible input* (for G and k) is a tuple (M, N, A, Z) of integers 0 < N ≤ M with M ≤ (M−N)G, a k-AP-free A ⊆ [0, N) and a k-AP-free Z ⊆ ℕ. Let rₖ(n) be the largest size of a k-AP-free subset of [0, n); by `rk_one_based` it is also the largest size of a k-AP-free subset of {1, …, n}, as in Theorem 3. Put M_G(n) = ⌈Gn/(G−1)⌉, and let Wᵣ(k) be the least n such that every r-colouring of [0, n) has a monochromatic k-AP (it exists by `isVDW_W`).

**Theorem 4 (exact threshold for the prime-power rule).** Let G ≥ 2 and k ≥ 3. For each prime ℓ ≤ 2G let Pℓ be the least power of ℓ with Pℓ ≥ 4G², and put

    T(G) = max over 2 ≤ q < G of q · (min over primes ℓ dividing q of (Pℓ − 1)),

with T(G) = 0 when G = 2. For residues c = (cℓ) and Z ⊆ ℕ let Z_c = {z ∈ Z : z ≢ cℓ (mod Pℓ) for every prime ℓ ≤ 2G}.

1. If k > T(G), then B_M(A, Z_c) is k-AP-free for every admissible input (M, N, A, Z) and every choice of c.
2. If k ≤ T(G), then B_M(A, Z_c) contains a k-AP for some admissible input (M, N, A, Z) and some choice of c.

Moreover T(3) = 126. (`exact_threshold`, `threshold_three`)

**Theorem 5 (one periodic rule for all k ≥ 1024G²).** Let G ≥ 2. There are an integer R ≥ 1 and a set B ⊆ [0, R) with 3G·|B| ≤ R such that the following holds. For every k ≥ 1024G², every admissible input (M, N, A, Z) and every t ∈ ℕ, the set B_M(A, {z ∈ Z : (z+t) mod R ∉ B}) is k-AP-free. (`quadratic_pattern`)

**Theorem 6 (a translate that keeps weight and the block 0).** Let G ≥ 2 and R ≥ 1, and let B ⊆ ℕ be finite with 3G·|B| ≤ R. For every finite Z ⊆ ℕ and every function w : ℕ → [0, ∞) there is t ∈ [0, R) with t ∉ B and

    Σ over z ∈ Z with (z+t) mod R ∉ B of w(z)  ≥  (1 − 1/(2G)) · Σ over z ∈ Z of w(z).

Since t ∉ B, the block z = 0 is kept. (`weighted_avoid`)

**Theorem 7 (inputs that require deletions).** Let G ≥ 3 and k ≥ G. Put q = G−1, M = qG, N = q(G−1), A = {0, G, 2G, …, (q−1)G} and Z = [0, k−1). Then (M, N, A, Z) is an admissible input, |Z| = k−1, and every finite W ⊆ ℕ for which B_M(A, W) is k-AP-free satisfies

    |Z \ W| ≥ ⌊(k−1)/⌈k/q⌉⌋.

(`whole_block_obstruction`)

**Theorem 8 (order of the loss at k = 1024G²).**

1. Let G ≥ 3 and k = 1024G². There is an admissible input (M, N, A, Z) with Z finite and |Z| = k−1 such that every finite W ⊆ ℕ for which B_M(A, W) is k-AP-free satisfies |Z \ W| ≥ G−2 and |Z| ≤ 3072G·|Z \ W|.
2. Let G ≥ 2 and k ≥ 1024G². For every admissible input (M, N, A, Z) with Z finite there is W ⊆ Z such that B_M(A, W) is k-AP-free and 2G·|Z \ W| ≤ |Z|.

(`whole_block_loss_lower`, `whole_block_loss_upper`)

**Theorem 9 (product bounds).** Let n, m ≥ 0 be integers.

1. If G ≥ 2, n ≥ 1 and k ≥ min(4G⁴, 1024G²), then (2G−1)·rₖ(n)·rₖ(m) ≤ 2G·rₖ(M_G(n)·m). (`product_bound` for k ≥ 4G⁴, `quadratic_product` for k ≥ 1024G²)
2. If G ≥ 5 and k ≥ min(4G⁴, 1024G²), then ((G−3)(2G−1) − 2G)·rₖ(n)·rₖ(m) ≤ (G−3)·2G·rₖ(nm). (`exact_scale_quartic` for k ≥ 4G⁴, `quadratic_exact_scale` for k ≥ 1024G²)
3. For every k ≥ 1, with s = ⌊√k⌋, (s − 64)·rₖ(n)·rₖ(m) ≤ s·rₖ(nm). (`sqrt_product`)

**Theorem 10 (harmonic bound in the larger range).** Let G ≥ 2, r ≥ 2 and k ≥ min(4G⁴, 1024G²). Then

    f(k) ≥ (log(Wᵣ(k) − 1) − 1) / (r − 1 + 2/G).

(`harmonic_bound`)

## Theorems to inspect

The table lists the 21 declarations whose axioms the [audit](Audit.lean) checks.

| Statement | Declaration | Where to look |
| --- | --- | --- |
| Lemma 1 at k ≥ 4G⁴ | `lemma_one` | [Results](Erdos169/Results.lean) |
| Theorem 4: the exact threshold, and T(3) = 126 | `exact_threshold`, `threshold_three` | [Threshold](Erdos169/Threshold.lean) |
| Theorem 1, Theorem 10 (its larger range), and Corollary 2 | `theorem_one`, `harmonic_bound`, `corollary_two` | [Results](Erdos169/Results.lean) |
| Lower limits for r ≥ 2 and r = 2 | `multicolour_liminf`, `two_colour_liminf` | [Results](Erdos169/Results.lean) |
| Theorem 3, Theorem 9 (parts 1 and 2 for k ≥ 4G⁴), and r_k on {1, …, n} | `theorem_three`, `product_bound`, `exact_scale_quartic`, `rk_one_based` | [Product](Erdos169/Product.lean) |
| Existence of Wᵣ(k) | `isVDW_W` | [VDW](Erdos169/VDW.lean) |
| Theorem 5 | `quadratic_pattern` | [Quadratic](Erdos169/Quadratic.lean) |
| Theorem 6 | `weighted_avoid` | [Translate](Erdos169/Translate.lean) |
| Theorem 7 | `whole_block_obstruction` | [Obstruction](Erdos169/Obstruction.lean) |
| Theorem 8 | `whole_block_loss_lower`, `whole_block_loss_upper` | [Loss](Erdos169/Loss.lean) |
| Theorem 9 (parts 1 and 2 for k ≥ 1024G², and part 3) | `quadratic_product`, `quadratic_exact_scale`, `sqrt_product` | [Quadratic](Erdos169/Quadratic.lean) |

## Definitions and conventions

- [Basic](Erdos169/Basic.lean) uses positive common differences and natural-number indices. Membership in a block product tests remainder and quotient. For 0 < N ≤ M the gap is M ≤ (M−N)G. Every signed forbidden residue has a natural representative modulo its positive prime power. `Universal` quantifies over all choices of representatives and all admissible inputs.
- [Product](Erdos169/Product.lean) defines rₖ(n) on [0,n). The theorem `rk_one_based` proves attainment and maximality on [1,n]. The cardinality estimates clear positive denominators and use natural subtraction.
- [VDW](Erdos169/VDW.lean) defines Wᵣ(k) by the least forcing length, using intervals [0,n). Translating the interval by one preserves the common difference and colours. `isVDW_W` obtains existence from Mathlib's finite Hales–Jewett theorem by colouring words according to coordinate sum.
- [Supremum](Erdos169/Supremum.lean) defines f(k) by a supremum over **all** positive k-AP-free sets. Reciprocal sums are infinite sums in the extended nonnegative reals. The finite real sum in [Harmonic](Erdos169/Harmonic.lean) assigns weight zero at zero. The transfer explicitly removes zero first. The proof needs no assumption that f(k) is finite. `ENNReal.ofReal` sends negative lower bounds to zero.

## How the proofs work

### 1. Exact boundary for the original rule

The approximation step in [Basic](Erdos169/Basic.lean) gives a reduced p/q with 1 ≤ q < G and |qd−pM| ≤ M/G. Along an alleged k-AP the difference of two low digits has magnitude below N. Hence the gap forces the high digit to advance by p every q steps. When q = 1 either the low or high digits already contain a forbidden progression.

For each prime ℓ ≤ 2G let Pℓ be its least power ≥ 4G². Define

    T(G) = max over 2 ≤ q < G of q · (min over prime ℓ dividing q of Pℓ − 1).

The empty maximum is zero. For k > T(G), a complete orbit of upper residues modulo a suitable Pℓ fits in the progression. [Upper](Erdos169/Upper.lean) proves the resulting contradiction.

For 3 ≤ k ≤ T(G), [Lower](Erdos169/Lower.lean) constructs a failure. Take a failing q < k, using 2 when k ≤ G. Set M = qG and N = q(G−1). The Chinese remainder theorem gives t with Pℓ dividing t for ℓ dividing q and Pℓ dividing 1+qt for the other tested primes. The low digits G(i mod q) and high digits it+⌊i/q⌋ form k-AP-free alphabets. Their combined terms iG(1+qt) form a k-AP. Each modulus misses some residue, so there is a forbidden vector for which the progression survives. This proves failure of the universal guarantee.

[Threshold](Erdos169/Threshold.lean) checks both sides of these thresholds by kernel reduction.

| G | 2 | 3 | 4 | 5 | 6 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| T(G) | 0 | 126 | 240 | 726 | 3,120 | 16,800 |
| First valid k ≥ 3 | 3 | 127 | 241 | 727 | 3,121 | 16,801 |

### 2. A different rule at quadratic length

Set K = 1024G². [Words](Erdos169/Words.lean) shows that the high digits are of the form z + ⌊(a+ip)/q⌋ with a < q. [Period](Erdos169/Period.lean) chooses a prime 8G < P ≤ 16G and a period K ≤ R ≤ 2^(100G) divisible by P and large powers of every prime up to G.

If P does not divide p, marking multiples of P hits the sequence early. If P divides p, the first K terms are distinct modulo R. A collision would force the difference of two indices to be divisible by a prime power at least K. [Family](Erdos169/Family.lean) reduces the possibilities to at most G³R² sets. [Hitting](Erdos169/Hitting.lean) counts ordered samples with replacement. Some sample of size ⌊R/(5G)⌋ meets every such set. Adding the multiples of P leaves at most R/(3G) marked residues. Translating the pattern changes only the starting offset. The proof gives existence and does not promise an efficient construction.

Averaging over translates that spare zero gives the weight guarantee. In the other direction take q = G−1, A = {0,G,…,(q−1)G}, Z = [0,k−1), M = qG and N = q(G−1). Each run of ⌈k/q⌉ intact blocks would contain a k-AP of step G. Disjoint runs force at least G−2 deletions when k = 1024G². This obstruction allows the thinning to depend on both alphabets.

### 3. Numerical bounds

[Quartic](Erdos169/Quartic.lean) supplies a periodic rule at k ≥ 4G⁴. Either rule retains enough weight for the harmonic argument. Translate a finite free set by its minimum, reserve zero and give each positive block z weight 1/(z+1). Sum the resulting mass inequalities over all r colour classes at N = Wᵣ(k)−1. Taking a supremum over finite sets gives the estimate for every finite real upper bound on their masses. Transfer to f(k), then use [FourthRoot](Erdos169/FourthRoot.lean) for the explicit two-colour bound and [Limit](Erdos169/Limit.lean) for the limiting argument. The final liminf is in the extended nonnegative reals, allowing unbounded ratios.

To obtain the product inequality at length nm, crop ⌈n/G⌉ positions when n ≥ G². A second application of the padded bound fits G−3 copies of a set of the cropped length inside n. The resulting loss is at most 1/(2G)+1/(G−3) for G ≥ 5. Swap the factors when appropriate. If both are small, omit one residue modulo a prime between G² and 2G². [Scale](Erdos169/Scale.lean) combines the two ranges using G = ⌊⌊√k⌋/32⌋ for ⌊√k⌋ ≥ 384 and explicit quartic choices below that cutoff. For ⌊√k⌋ ≤ 64 the lower bound is trivial.

## Reproduction and trust

Lean and Mathlib are pinned to v4.24.0 in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). Follow the [build instructions](README.md#verification). The [check script](scripts/check.sh) runs `lake build` and `lake env lean Audit.lean`. The [audit](Audit.lean) prints transitive axiom dependencies for 21 declarations, those in the table above. The script requires the expected list of `propext`, `Classical.choice` and `Quot.sound` for each. The Lean files use no proof holes, custom axioms or native decision procedures.
