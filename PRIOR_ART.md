# Earlier work and the numerical bounds

These deductions concern the [original numerical bounds](proof.md) for G,r ≥ 2, k ≥ 16G⁴ and positive integer lengths. All logarithms are natural. The search found no earlier source explicitly stating this exact pair of inequalities. Priority remains unsettled. The derivations here are mathematical prose. The [Lean proofs](FORMALIZATION.md) establish the conclusions independently.

Dates below refer to 2026. Write Hₙ for the nth harmonic number. In the multicolour argument assume f(k) finite, since the lower bound holds immediately in the infinite case.

## The finite multicolour theorem from earlier work

[Nistal, aiXiv:2612.05115v1](https://aixiv.online/abs/2612.05115), posted December 15, states his theorem for two colours. His first two lemmas give a direct proof with explicit estimates.

Set N=Wᵣ(k)−1, X=N−1, Q=G and L=⌊k/(8G)⌋≥2G³. Choose the least integer b>(1+1/G)X congruent to 1 modulo G!. A random two-colouring of 2^(8G⁴−1) points has fewer than one expected monochromatic k-AP, since the number of possible endpoint pairs is at most 2^(16G⁴−2) and each progression is monochromatic with probability 2^(1−k). Thus N≥2^(8G⁴−1) and G!/N≤1/(2G), using G!≤G^G.

[Nistal’s Lemma 2](https://aixiv.online/pdf/2612.05115#page=3) retains a set R⊂[0,N) in which every modular k-AP of nonzero step lifts to a signed integer progression. The deleted digits satisfy 4x≥b and are divisible by some uℓ, the greatest ℓ-power ≤L for a prime ℓ≤G. Because only positive multiples count and uℓ>L/ℓ, the number D deleted satisfies

    D ≤ X Σ 1/uℓ ≤ X G(G+1)/(2L) ≤ X(G+1)/(4G²).

Write s=N−D and Hᴿ=Σ_{x∈R} 1/(x+1). Since b≤(1+1/G)X+G! and b≥N,

    1−s/b ≤ 1/G + G!/N + D/N ≤ 2/G.
    Hᴿ ≥ H_N − 4D/b ≥ H_N − 1/G ≥ log N.

For the last step the trapezoid bound for the convex function 1/x gives H_N−log N ≥ (1+1/N)/2.

Intersect an extremal r-colouring with R. Translate each nonempty surviving class down by its minimum, giving an alphabet Sᵢ containing zero. It has no modular k-AP with nonzero step. In the integers with base-b digits in Sᵢ, the lowest nonzero base-b digit of a putative common difference would force a forbidden modular progression. Shift this digit set of integers up by one. Grouping by positive leading digit z and the number j of trailing digits gives at least |Sᵢ|ʲ/((z+1)bʲ) from that group. Summing, or taking finite truncations first, gives

    (1−|Sᵢ|/b)(f−1) ≥ Σ_{x∈Sᵢ} 1/(x+1) − 1.

An empty class also satisfies this inequality with right side −1. Translation increases or preserves reciprocal weights. Summing the r inequalities gives

    (r−s/b) f ≥ Hᴿ−s/b ≥ log N−1.

This is the entire advertised finite range of Theorem 1. The same floor substitution gives Corollary 2. The step from two to r colours does not require a new simultaneous construction.

## The finite product estimate from earlier work

There is an especially short route through [McDonough’s quartic_sieve_transfer](https://github.com/darbybailey/open-math-agents/blob/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds/Erdos169Progress.lean#L1284-L1292) from November 29. Put n=max(N₁,N₂), m=min(N₁,N₂). The allowed output length is at least Gnm/(G−1).

**Large n.** Suppose n≥(2G)^(2G+1). Set Q=2G and take the least b>(1+1/Q)n congruent to 1 modulo Q!. Then

    b ≤ (1+1/Q)n + Q! ≤ (1+2/Q)n ≤ Gn/(G−1).

The second inequality uses n≥Q·(Q!). The gap hypothesis b<(b−n)(Q+1) is exactly what our strict choice gives. Every integer from 2 to Q divides b−1, and k≥16G⁴=Q⁴. The cited theorem applied to an extremal alphabet in [1,n] gives a subset S with at least (1−1/Q)rₖ(n) elements and no nonzero-step modular k-AP. For an extremal Z⊂[0,m), S+bZ lies in [1,bm]. A step nonzero modulo b contradicts the property of S. A step divisible by b gives a k-AP in Z. The elements are distinct.

**Independent route through Nistal.** Alternatively put T=8G², X=n+T, use Q=G and L=⌊k/(8G)⌋≥2G³, and take the least b>(1+1/G)X congruent to 1 modulo G!. The bound b≤Gn/(G−1) still holds since n/[G(G−1)] ≥ 4(2G)^(2G−1) ≥ (1+1/G)T+G!. Translate an extremal A⊂[0,n) by a uniform t in [0,T), then intersect with Nistal’s R. Each digit has deletion probability at most

    Σ_{ℓ≤G prime} (1/uℓ + 1/T) ≤ (G+1)/(4G²)+1/(8G) ≤ 1/(2G).

Some translated surviving alphabet therefore has the desired size. It is modularly k-AP-free by lifting and translation. Multiply by Z at radix b as above.

**Small n.** Otherwise nm<(2G)^(4G+2). By Bertrand’s postulate choose a prime k/2<p≤k. All nm positions fit in 4G+2 base-p digits. Forbid one uniformly random value independently at each digit position, including leading zeros. In a k-AP the lowest position where the step has a nonzero base-p digit takes all p values in the first p terms. Hence every surviving set is k-AP-free. Expected retention is at least 1−(4G+2)/p ≥ 1−1/(2G). Since nm≥rₖ(n)rₖ(m), this suffices.

These two cases prove the numerical claim. They permit swapping factors, shifting the alphabet, deleting low digits and choosing a different radix. The repository’s Lemma 1 imposes stricter requirements.

## Other comparisons

- J. Fox and C. Pohoata, [arXiv:1908.09905v2, p. 5, (2.2)](https://arxiv.org/pdf/1908.09905#page=5). The standard rₖ(2mn)≥rₖ(m)rₖ(n) bound. A direct implementation for one-based sets uses 2n(u−1)+v. Splitting the output interval gives a factor 1/2 at mn.
- A. Walker, [arXiv:2203.06045v2, Prop. 1.1 and Thm. 1.2](https://arxiv.org/pdf/2203.06045#page=3). A radix greater than twice the diameter prevents wrapping. The modular alphabet lifts to a progression-free digit set. This is the classical digit construction cited in the manuscript.
- J. Fox and Z. Hunter, [arXiv:2606.02541v1, Lemmas 2.10 and 4.1](https://arxiv.org/pdf/2606.02541#page=8). The first lemma meets wrapping progressions in prime cyclic groups under a size hypothesis. The second combines group colourings. Their stated conclusions differ from uniform deletion on arbitrary upper indices.
- D. B. McDonough, [Lean packet, Nov 29](https://github.com/darbybailey/open-math-agents/tree/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds). [Line 1254](https://github.com/darbybailey/open-math-agents/blob/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds/Erdos169Progress.lean#L1254) gives the unit lower limit. Lines 1284 and 1961 transfer arbitrary alphabets. [Line 2201](https://github.com/darbybailey/open-math-agents/blob/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds/Erdos169Progress.lean#L2201) gives 1−108/k^(1/3) for k≥1,728,000. This asymptotic error rate is stronger than the fourth-root rate, even though the constant is larger.
- mnn31, [Proof.lean, Dec 2, line 631](https://github.com/mnn31/erdos-169-palomar/blob/e5d3f4df02500e9413aa7b0e7b281cb0a0d8d9e3/Erdos169/Proof.lean#L631). States the strict two-thirds bound for every k≥3.
- Dugongue, [HarmonicProgressions.md, Dec 21](https://github.com/Dugongue/MathProofs/blob/8e1ae9b962a306a97629777ba8a199647e0fd7cf/ErdosDirect/HarmonicProgressions.md). Informal proof with square-root error. Lines 71–83 give a per-class inequality. At N=Wᵣ(k)−1 the size condition still holds since Wᵣ≥W₂. Summing over r classes gives f≥(log Wᵣ−O(1))/(r−1+O(k⁻¹ᐟ²)). This is a deduction from the posted two-colour argument.

## On the order of the exact-length product bound

There is also a route to a relative error of order 1/√k for rₖ(nm) via earlier low-digit sieves. This is an informal deduction, with no claim that the earlier authors stated the bound or the explicit constant 64. Assume n ≥ m by symmetry. Let Q be the largest power of two ≤√k. When n≥(2Q)^(2Q+1), choose b≤n maximal with b≡1 modulo Q! and keep the low interval through the largest X with (1+1/Q)X<b. The crop costs O(1/Q) of the extremizer. In fact any subinterval of length O(n/D) contains at most O(rₖ(n)/D) of its elements for 2≤D≤Q. For large D, pack ⌊n/(2w)⌋ copies of an extremizer of length w=⌈Cn/D⌉ at spacing 2w inside [0,n), where C≥1 is a fixed bound on the interval length in units of n/D, using [Fox–Pohoata (2.2)](https://arxiv.org/pdf/1908.09905#page=5). The number of copies is below k. Bounded D follow trivially.

In [Dugongue’s construction](https://github.com/Dugongue/MathProofs/blob/8e1ae9b962a306a97629777ba8a199647e0fd7cf/ErdosDirect/HarmonicProgressions.md#L25-L63), translate each modular hitting set uniformly within its modulus. Hitting every unit-step progression of the required length is preserved. Each dyadic band D lies in an interval of length O(n/D). Each prime in that band therefore costs O(rₖ(n) log k/k) in expectation, using the pointwise deletion bound O(D log k/k) inside the band. There are O(Q/log Q) pairs of a band and a prime by the elementary prime counting bound. The surviving alphabet is modularly k-AP-free, so multiply by the upper extremizer at radix b≤n. For smaller n, O(Q) base-p digits suffice as in the small-input case above. Thus the feature to evaluate separately is the **universal whole-block guarantee**, including its lower bound.
