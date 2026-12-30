# Earlier work and the numerical bounds

These deductions concern the [original numerical bounds](proof.md) for G,r ≥ 2, k ≥ 16G⁴ and positive integer lengths. All logarithms are natural. The search found no earlier source explicitly stating this exact pair of inequalities. Priority remains unsettled. The derivations here are mathematical prose. The [Lean proofs](FORMALIZATION.md) establish the conclusions independently.

Dates below refer to 2026. Write Hₙ for the nth harmonic number. In the multicolour argument assume f(k) finite, since the lower bound holds immediately in the infinite case.

## The finite multicolour theorem from earlier work

[Nistal, aiXiv:2612.05115v1](https://aixiv.online/abs/2612.05115), posted December 15, states its theorem for two colours. The paper's first two lemmas give a direct proof with explicit estimates.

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
- D. B. McDonough, [Lean packet, Nov 29](https://github.com/darbybailey/open-math-agents/tree/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds). [Line 1254](https://github.com/darbybailey/open-math-agents/blob/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds/Erdos169Progress.lean#L1254) gives the unit lower limit. Lines 1284 and 1961 transfer arbitrary alphabets. [Line 2201](https://github.com/darbybailey/open-math-agents/blob/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds/Erdos169Progress.lean#L2201) gives 1−108/k^(1/3) for k≥1,728,000. This asymptotic error rate is stronger than the fourth-root rate, even though the constant is larger. [Line 1723](https://github.com/darbybailey/open-math-agents/blob/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds/Erdos169Progress.lean#L1723), thin_transfer, needs b ≡ 1 only modulo the primes p ≤ Q. Applied to every colour class, it gives Theorem 1 for every admissible G from k ≥ 833,833 when r = 3, and line 1961 gives it once k is at least about (12.75r)¹². This is a further route to Theorem 1 for large k. CONJECTURED: checked by one AI agent, and conditional on the Lean lemmas.
- mnn31, [Proof.lean, Dec 2, line 631](https://github.com/mnn31/erdos-169-palomar/blob/e5d3f4df02500e9413aa7b0e7b281cb0a0d8d9e3/Erdos169/Proof.lean#L631). States the strict two-thirds bound for every k≥3.
- Dugongue, [HarmonicProgressions.md, Dec 21](https://github.com/Dugongue/MathProofs/blob/8e1ae9b962a306a97629777ba8a199647e0fd7cf/ErdosDirect/HarmonicProgressions.md). Informal proof with square-root error. Lines 71–83 give a per-class inequality. At N=Wᵣ(k)−1 the size condition still holds since Wᵣ≥W₂. Summing over r classes gives f≥(log Wᵣ−O(1))/(r−1+O(k⁻¹ᐟ²)). This is a deduction from the posted two-colour argument.
- A. Henriksson, [Zenodo 10.5281/zenodo.25023020, Dec 9, version 1](https://doi.org/10.5281/zenodo.25023020).
  - Theorem 1: for k ≥ 3, N ≥ 2 and an r-colouring of [1,N] with no monochromatic k-AP, f(k) ≥ (H_N − β)/(r − β(1 − 1/(k−1))) with β = N/(2N−1). Hence liminf f(k)/log Wᵣ(k) ≥ 2/(2r−1).
  - This gives Theorem 1 for G = 2 and 3 at every k ≥ 16G⁴, and is the stronger bound for 256 ≤ k < 4096.
  - PROVEN: checked by two AI agents, the second of which also checked Henriksson's proof.
- B. L. Koch, [Zenodo 10.5281/zenodo.24697572, Nov 30, version 1.0](https://doi.org/10.5281/zenodo.24697572).
  - Theorem 1 is the two-colour unit lower limit. Lemma 2 is a product lemma for a radix p ≡ 1 modulo lcm(1,…,⌈2/η⌉), for k large in terms of η.
  - Applied to a colour class of density at least 1/r, Lemmas 1 and 2 and Section 4 give liminf f(k)/log Wᵣ(k) ≥ 1/(r−1). Koch does not state this.
  - PROVEN: checked by two AI agents.
- B. L. Koch, [Zenodo 10.5281/zenodo.25686831, Dec 27, version 2.0](https://doi.org/10.5281/zenodo.25686831). Later than the original proof. Two colours, f(k) ≥ (1 − O(k^(−1/2))) log W(k). Its Lemma 2 is compared with the whole-block deletion results below.
- A. S. Donahue, [Zenodo 10.5281/zenodo.25241427, Dec 15, version 1.0.1](https://doi.org/10.5281/zenodo.25241427), filed under Erdős #142.
  - Theorem thm:cantorM, writing L for its multiplier: if L ≥ 2, k ≥ L+2, d ≥ 0, 1 ≤ m ≤ 2^d and L·m·(k−1)^d ≤ (k−1−L)(k−2)^d, then (mL+1)·rₖ(N) ≤ (m+1)·rₖ(LN) for every N ≥ 1.
  - Applied at most G times, it gives Theorem 3 whenever ⌈GN₁/(G−1)⌉ ≤ (4G²)^G. Together with quartic_sieve_transfer this is a second route to all of Theorem 3.
  - CONJECTURED: checked by one AI agent.
- J. Pollard (with OpenAI Codex), [Project Diderot, Nov 27](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d). The appendix has the classical radix-2m product. Read by a word search of the text.
- P. Morris, M. Ortega and J. Rué, [arXiv:2607.17746v1, Lemma 5.1](https://arxiv.org/abs/2607.17746).
  - The lemma gives r_A(m)·r_A(n) ≲ r_A(mn), with a constant depending on the configuration A. They describe it as a generalisation of I. Z. Ruzsa, Acta Arith. 65 (1993), Theorem 6.3.
  - It is weaker than Theorem 3.
- lefttosolve2/open-math-agents, [erdos-169.R1.H1.lean at 8ee9c754ba](https://github.com/lefttosolve2/open-math-agents/blob/8ee9c754ba5f8b69b7fc144866f0dac8b1ff25e0/proofs/erdos-169.R1.H1.lean).
  - A Lean proof of f(k) ≥ c·k^(3/2) for large k, with no comparison with log W(k).
  - The file of Dec 12 was replaced on Dec 25 by @marksbuild's proof of the same bound.

## On the order of the exact-length product bound

There is also a route to a relative error of order 1/√k for rₖ(nm) via earlier low-digit sieves. This is an informal deduction, with no claim that the earlier authors stated the bound or the explicit constant 64. Assume n ≥ m by symmetry. Let Q be the largest power of two ≤√k. When n≥(2Q)^(2Q+1), choose b≤n maximal with b≡1 modulo Q! and keep the low interval through the largest X with (1+1/Q)X<b. The crop costs O(1/Q) of the extremizer. In fact any subinterval of length O(n/D) contains at most O(rₖ(n)/D) of its elements for 2≤D≤Q. For large D, pack ⌊n/(2w)⌋ copies of an extremizer of length w=⌈Cn/D⌉ at spacing 2w inside [0,n), where C≥1 is a fixed bound on the interval length in units of n/D, using [Fox–Pohoata (2.2)](https://arxiv.org/pdf/1908.09905#page=5). The number of copies is below k. Bounded D follow trivially.

In [Dugongue’s construction](https://github.com/Dugongue/MathProofs/blob/8e1ae9b962a306a97629777ba8a199647e0fd7cf/ErdosDirect/HarmonicProgressions.md#L25-L63), translate each modular hitting set uniformly within its modulus. Hitting every unit-step progression of the required length is preserved. Each dyadic band D lies in an interval of length O(n/D). Each prime in that band therefore costs O(rₖ(n) log k/k) in expectation, using the pointwise deletion bound O(D log k/k) inside the band. There are O(Q/log Q) pairs of a band and a prime by the elementary prime counting bound. The surviving alphabet is modularly k-AP-free, so multiply by the upper extremizer at radix b≤n. For smaller n, O(Q) base-p digits suffice as in the small-input case above. Thus the feature to evaluate separately is the **universal whole-block guarantee**, including its lower bound.

## The whole-block deletion results

A second search, on 29 December, looked for the results of the [Lean development](FORMALIZATION.md) beyond the original bounds. No source found states any of them. Some special cases follow from earlier work, as noted below. Each comparison and each deduction below is CONJECTURED: it was made by one AI agent and not audited.

- **Exact threshold** ([Threshold](Erdos169/Threshold.lean)). No source states a threshold, or a failure statement, for a block-index deletion rule. The values T(3), …, T(15) are not in OEIS. Exact progression lengths are known for other digit rules, with proofs that count forbidden points on the orbit of a rational step:
  - A. Walker and A. Walker, [arXiv:1809.02430v1, Thm. 1.1](https://arxiv.org/abs/1809.02430): one digit value omitted at every position;
  - A. Ferudun, [Zenodo 10.5281/zenodo.23601470](https://doi.org/10.5281/zenodo.23601470), Thm. 1: digits in an interval, at finite depth;
  - A. S. Donahue, [Zenodo 10.5281/zenodo.25241429](https://doi.org/10.5281/zenodo.25241429), thm:prime: the multiples of k removed from [1, k(k−1)].

  McDonough's [exclude_with_dirichlet](https://github.com/darbybailey/open-math-agents/blob/45fe72e259d501c2e3827b128f33651f6901907f/erdos169-effective-lower-bounds/Erdos169Progress.lean#L343-L358) is a low-digit analogue of the sufficient direction. Its length condition (pʰ−1)q < k has the same form as k > T(G).
- **One periodic rule for k ≥ 1024G²** ([Quadratic](Erdos169/Quadratic.lean)). Not found for block indices.
  - The closest is Lemma 2 of Koch's [version 2](https://doi.org/10.5281/zenodo.25686831), posted on 27 December, after pull request #2 was opened on 26 December. For sufficiently large k it deletes a fraction of order 1/√k of the alphabet digits, partly by a random periodic hitting set, so that every modular k-progression lifts. Its constants are not given, and the deleted digits depend on the alphabet.
  - @marksbuild's [good_digits](https://github.com/lefttosolve2/open-math-agents/blob/8ee9c754ba5f8b69b7fc144866f0dac8b1ff25e0/proofs/erdos-169.R1.H1.lean#L969-L999) (20 December) is a low-digit analogue. It builds one pattern valid for every k ≥ 4ᵗ, with loss at most 505/2ᵗ, at prime radices of at least 8ᵗ. McDonough's thin_transfer is a further low-digit analogue.
  - Fox and Hunter's Lemma 2.10 (see above) gives a cyclic hitting set of density O(ε) for k > 3^(1/ε).
- **Order of the loss** ([Loss](Erdos169/Loss.lean)). Not found. The only lower bound on a product loss found is Donahue's thm:ceiling, in the paper with thm:cantorM. It holds for every construction and is of order 1/k. Loss gives 1/(3072G) = 1/(96√k) at k = 1024G², for whole-block deletion only. The closest work on whole-block deletion is on exact point hitting numbers, in [laurits-rognerud/progression-hitting-sets](https://github.com/laurits-rognerud/progression-hitting-sets/tree/815e579d98a702aa9ed66189a3a3ba96d1e9802c), on boards of length about k².
- **Exact-length product bound** (sqrt_product; s = ⌊√k⌋). The order 1/√k is not new for sufficiently large k. It follows from Lemma 2 of Koch's version 2 by cropping the alphabet and lifting the digits; Koch does not state it. See also the route in the previous section. Partial results:
  - one application of Donahue's thm:cantorM gives rₖ(nm) ≥ (1−64/s) rₖ(n) rₖ(m) when min(n,m) is at most about 32√k to 64√k;
  - Fox and Hunter's Cor. 2.3 gives rₖ(nm) ≥ (1−2t/k) rₖ(n) rₖ(m) when nm ≤ (k/2)ᵗ. With t = ⌊32k/s⌋ this is the bound with constant 64, for every nm ≤ (k/2)^⌊32k/s⌋;
  - V. Taranchuk, [arXiv:1711.04183v2, Cor. 2.1](https://arxiv.org/abs/1711.04183), gives rₖ(nk) ≥ rₖ(k) rₖ(n) for prime k.

  The constant 64 for all n, m and k was not found.
- **The larger range k ≥ min(4G⁴, 1024G²)** of the harmonic and product bounds.
  - For G = 2 the product bound follows with no loss from the classical product at radix 2n−1, for every k ≥ 3.
  - For 6 ≤ G ≤ 46 the product bound on its whole range follows from McDonough's thin_transfer, applied with the larger factor as the alphabet, together with Fox and Hunter's Cor. 2.3 for small factors. This rests on the statement of thin_transfer, which was not rebuilt here. Not covered: k in [324, 607) at G = 3, [1024, 1253) at G = 4, [2500, 3041) at G = 5, and from 1024G² up to between about 19G³ and 27G³ for G ≥ 47 (computed up to G = 50).
  - Henriksson covers G = 2 and 3 for the harmonic bound. McDonough's thin_transfer, applied to each colour class, covers it from about 70G³ for two colours and 230G³ for three. Not covered: for G ≥ 4, the band from min(4G⁴, 1024G²) up to those values; for G = 4 this includes k from 1024 to 4095.
  - Lemma 2 of Koch's version 2 gives the order f(k) ≥ (log Wᵣ(k)−O(1))/(r−1+O(k^(−1/2))) for sufficiently large k, with constants not given. Nistal gives two colours, with error of order k^(−1/4).

## Search coverage

Both searches covered:
- the local library;
- arXiv, Hexagon and Project Diderot;
- GitHub, erdosproblems.com (the problem page, the forum thread and the proof claims) and the Plasma AI wiki;
- zbMATH Open, Zenodo, HAL, aiXiv and OpenAlex;
- OEIS, the Erdős problem trackers, viXra and rxiv;
- the open web, including MathOverflow;
- the theorem-statement search engines TheoremSearch and Matlas.

Papers judged from metadata only:
- Gerver (1977), Rankin (1961), Salem and Spencer (1942) and Ruzsa (1993): the hosts refused the download or asked for payment.
- Riddell (1969): no full-text link.
- Gerver and Ramsey (1979): not retried after the refusal for Gerver.
- Abbott and Liu (1972): not attempted.
- Behrend (1946): the host's bot check; its zbMATH review was read.

Ortega's UPC dissertation was not opened. Elsholtz and Roth, arXiv:2611.40206v1, was judged from its abstract. For Walker and Walker the arXiv version 1 was read, not the refereed version in the American Mathematical Monthly.

Wróblewski (1984) and 14 further papers were judged from their abstracts, which concern other questions: fixed small k, upper bounds for rₖ(N), and lower bounds for Wᵣ(k).
