# Erdős Problem #169: f(k) against r-colour van der Waerden numbers, and a product inequality for sets without k-term arithmetic progressions

For r ≥ 3 colours we give an explicit lower bound for f(k) in terms of the r-colour van der Waerden number W_r(k), and we prove a product inequality for the largest sets without k-term arithmetic progressions. Our two-colour bound was already known.

Problem page: https://www.erdosproblems.com/169

## What was known, and what is new here

For two colours, Darby Bailey McDonough proved liminf f(k)/log W(k) ≥ 1 on 29 November 2026, with a Lean proof and the rate f(k) ≥ (1 − 108/k^(1/3))·log W(k) for k ≥ 1,728,000, and has stronger manuscript estimates in the same repository. Jaime Nistal (December 2026) proves f(k) ≥ (1 − O(k^(−1/4)))·log W(k), and the author Dugongue (21 December 2026) improves the error to O(k^(−1/2)). Our two-colour bound was written on 24 December 2026, uses a similar method, and is not new. All of these statements are for two colours. The limit form of our r-colour bound, with constant 1/(r−1), also follows from Bailey McDonough's published lemmas, although we did not find it stated there.

**New here, as far as we could find:**

- For r ≥ 3, the explicit inequality f(k) ≥ (log(W_r(k) − 1) − 1)/(r − 1 + 2/G) for k ≥ 16G⁴.
- The product inequality r_k(M·N₂) ≥ (1 − 1/(2G))·r_k(N₁)·r_k(N₂) for M = ⌈G·N₁/(G−1)⌉ and k ≥ 16G⁴. A lemma of Bailey McDonough gives it, with the same loss and range of k, for radices M ≡ 1 modulo every q ≤ 2G; what is ours is the removal of this congruence condition.

Not new: everything in the case r = 2, including an error of order k^(−1/4).

**Status of the problem.** Whether f(k)/log W(k) tends to infinity remains open.

## The problem (as stated on the problem page)

Let $k\geq 3$ and $f(k)$ be the supremum of $\sum_{n\in A}\frac{1}{n}$ as $A$ ranges over all sets of positive integers which do not contain a $k$ -term arithmetic progression. Estimate $f(k)$ . Is 

$$ \lim_{k\to \infty}\frac{f(k)}{\log W(k)}=\infty $$

 where $W(k)$ is the van der Waerden number?

## Result

Let W_r(k) be the r-colour van der Waerden number and W(k) = W_2(k). For integers G ≥ 2, k ≥ 16G⁴ and r ≥ 2, f(k) ≥ (log(W_r(k) − 1) − 1)/(r − 1 + 2/G). Hence liminf f(k)/log W_r(k) ≥ 1/(r−1) for each fixed r, and f(k) ≥ (log(W(k) − 1) − 1)/(1 + 6k^(−1/4)) for k ≥ 256. Also, with r_k(N) the largest size of a subset of {1, …, N} without a k-term arithmetic progression, r_k(M·N₂) ≥ (1 − 1/(2G))·r_k(N₁)·r_k(N₂) for M = ⌈G·N₁/(G−1)⌉ and k ≥ 16G⁴.

Label: PROVEN. Here this means that every AI referee confirmed the proof. It is not peer review.

The full proof is in [`proof.md`](proof.md). Supporting programs and certificates, if any, are in this repository.

## How this was produced and checked

- An AI agent (claude-opus-5-6, Anthropic) wrote the proof on 2026-12-24.
- An independent AI referee agent of the same model family checked it line by line. The report is included unedited; its remarks on earlier work are older than the comparison above:
  - [`referee/0169-proof1.json`](referee/0169-proof1.json): verdict **confirmed**
- No human has refereed this proof.
- AI agents searched for earlier work on 2026-12-25 and 2026-12-26. The main search consisted of one web search, the problem page with its comments, and GitHub; no arXiv listing search was made. A later search covered GitHub, arXiv abstracts, the Plasma AI wiki and the proof claims on erdosproblems.com. Neither was exhaustive, and we make no claim of priority. If you know of earlier work, please open an issue.

## Sources

Each entry says how the source relates to the result here.

- D. Bailey McDonough (with AI assistance), Effective Lower Bounds for Erdős Problem 169, with Lean 4 proof Erdos169Progress.lean (2026-11-29). <https://github.com/darbybailey/open-math-agents/tree/main/erdos169-effective-lower-bounds> Same headline result, earlier. Lean theorems: liminf f(k)/log W(k) ≥ 1; f(k)/log W(k) ≥ 1 - 9/q for k ≥ q⁴, q ≥ 10; ≥ 1 - 10/k^(1/4) for k ≥ 10,000; ≥ 1 - 108/k^(1/3) for k ≥ 1,728,000, which has a better rate than our two-colour bound. The method is close to ours: Dirichlet approximation of the step, deletion of residue classes modulo prime powers to exclude wrapped progressions, digit products. The theorems on f are for two colours, but the lemmas are general: quartic_sieve_transfer takes any k-AP-free A in [1,N] with k ≥ Q⁴ and a radix b ≡ 1 modulo every q ≤ Q, and keeps a share 1 - 1/Q of A with no k-AP modulo b; board_cyclic_mass turns any such cyclic set of density ρ into ρ log b - 1 ≤ (1-ρ) f(k). Together they imply our r-colour limit and, with one digit step, our product inequality for those radices. No 'sorry' in the file; not rebuilt here.
- D. Bailey McDonough, A uniform two-thirds bound for the reciprocal progression problem, with Lean proof (2026-11-29). <https://github.com/darbybailey/open-math-agents/tree/main/erdos169-two-thirds> F(k) ≥ (2/3)·(1 + 1/2 + ... + 1/(W(k)-1)) for every k ≥ 3, by summing over both colour classes with radix 2N. This is our Remark 1, and it is stronger than our explicit two-colour bound for 256 ≤ k < 20736.
- D. Bailey McDonough, Erdős 169: Reciprocal Bounds for Progression-Free Sets (manuscripts Golden_bootstrap, Quadratic_unwrapping, Power_198, Guarded) (2026-11-30). <https://github.com/darbybailey/open-math-agents/tree/main/erdos169-reciprocal-bounds> Stronger for two colours, as manuscripts: f(k) ≥ (1 - O(k^(-a))) log W(k) + c k^β with a = (√5-1)/2, β = (1+√5)/2, and larger exponents β in later notes; also f(k) ≥ c k^β. The author describes them as awaiting external review; we did not referee them.
- D. Bailey McDonough, What combining critical color palettes can prove about Erdős 169 (Palette_products.md) (2026-11-30). <https://github.com/darbybailey/open-math-agents/blob/main/erdos169-reciprocal-bounds/bridge/rank/Palette_products.md> Overlaps with the r-colour part. For products of blocks of density 1/r and logarithmic length log(W_r(k)-1) it bounds integrated density profiles; powers of a single block give log(W_r(k)-1)/(r-1), our constant. It does not state the resulting bound for f(k) with r ≥ 3, and says that rectifying the colour classes has to be done separately; it does this for two and three colours in a conditional theorem.
- lefttosolve2/open-math-agents, proofs/erdos-169.R1.H1.lean (2026-12-12). <https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-169.R1.H1.lean> Overlapping subject: a Lean proof of f(k) ≥ c k^(3/2) for large k. No comparison with log W(k).
- J. Fox, Z. Hunter, Three-color van der Waerden numbers grow super-exponentially, arXiv:2606.02541 (2026-06). <https://arxiv.org/abs/2606.02541> Method only: Lemma 2.10 gives a sparse set meeting every wrapping k-AP in Z_N for N prime; Lemma 4.1 is a product colouring. A word search found no mention of reciprocal or harmonic sums.
- A. Walker, Integer sets of large harmonic sum which avoid long arithmetic progressions, arXiv:2203.06045 (2022; v2 2025-09-04). <https://arxiv.org/abs/2203.06045> Method only: the digit construction with radix more than twice the largest digit (Proposition 1.1, Theorem 1.2). It gives no comparison with W(k).
- J. L. Gerver, The sum of the reciprocals of a set of integers with no arithmetic progression of k terms, Proc. Amer. Math. Soc. 62 (1977), 211–214 (1977). <https://www.erdosproblems.com/169> F(k) ≥ (1-o(1)) k log k, as quoted on the problem page and by Walker; the paper itself was not opened.
- J. Nistal, Harmonic sums at the van der Waerden scale, aiXiv 2612.05115 (2026-12). <https://aixiv.online/pdf/2612.05115> Same two-colour rate, by a similar method (deleting high digits): f(k) ≥ (1 − O(k^(−1/4))) log W(k), and f(k) > (12/17) log W(k) for every k ≥ 3. Abstract and introduction read; no statement for r ≥ 3 colours there.
- Dugongue, A square-root error in the van der Waerden lower bound for Erdős problem 169 (MathProofs, ErdosDirect/HarmonicProgressions.md) (2026-12-21). <https://github.com/Dugongue/MathProofs/blob/8e1ae9b96/ErdosDirect/HarmonicProgressions.md> Stronger for two colours: f(k) ≥ (1 − O(k^(−1/2))) log W(k), refining Nistal's method. An informal proof, which we did not referee. Two colours only.
- mnn31, erdos-169-palomar (Lean 4) (2026-12-02). <https://github.com/mnn31/erdos-169-palomar> F(k) > (2/3) log W(k) for every k ≥ 3. Two colours only; not rebuilt here.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
