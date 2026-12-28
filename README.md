# Erdős Problem #169: f(k) against r-colour van der Waerden numbers, and a product inequality for sets without k-term arithmetic progressions

For r ≥ 3 colours we prove an explicit lower bound for f(k) in terms of the r-colour van der Waerden number W_r(k), and a product inequality for the largest sets without k-term arithmetic progressions. Earlier work gives most of both. The two-colour case was already known. Lemmas published before our proof give the limit form of the r-colour bound and the product inequality, although no source states either. What is new, as far as we could find, is the r-colour inequality on a finite set of parameters for each r. The section below says how each comparison was checked.

Problem page: https://www.erdosproblems.com/169

## What was known, and what is new here

Our two results, proved in [`proof.md`](proof.md), are these. For integers r ≥ 2, G ≥ 2 and k ≥ 16G⁴:

- **r-colour bound:** f(k) ≥ (log(W_r(k) − 1) − 1)/(r − 1 + 2/G).
- **Product inequality:** r_k(M·N₂) ≥ (1 − 1/(2G))·r_k(N₁)·r_k(N₂) for all N₁, N₂ ≥ 1. Here M = ⌈G·N₁/(G−1)⌉, and r_k(N) is the largest size of a subset of {1, …, N} without a k-term arithmetic progression.

**Two colours.** Darby Bailey McDonough proved liminf f(k)/log W(k) ≥ 1 on 29 November 2026, with a Lean proof and the rate f(k) ≥ (1 − 108/k^(1/3))·log W(k) for k ≥ 1,728,000, and has stronger manuscript estimates in the same repository. Jaime Nistal (December 2026) proves f(k) ≥ (1 − O(k^(−1/4)))·log W(k), and the author Dugongue (21 December 2026) improves the error to O(k^(−1/2)). Our two-colour bound was written on 24 December 2026, uses a similar method, and is not new.

**More colours.** Adam Henriksson (Zenodo, 9 December 2026) proves that every r-colouring of {1, …, N} without a monochromatic k-term progression gives f(k) ≥ (H_N − β)/(r − β(1 − 1/(k−1))), where H_N = 1 + 1/2 + … + 1/N and β = N/(2N−1). Hence liminf f(k)/log W_r(k) ≥ 2/(2r−1). This gives our inequality for G = 2 and G = 3 at every k ≥ 16G⁴, and for 256 ≤ k < 4096 Henriksson's bound is the stronger one. Bailey McDonough's lemmas, applied to every colour class, give our inequality once k is large:

- cubic_sieve_transfer gives it for every admissible G once k is at least about (12.75r)¹², for every r;
- thin_transfer gives it for every admissible G from k ≥ 833,833 for r = 3, k ≥ 24,831,801 for r = 4 and k ≥ 306,722,049 for r = 5.

The limit form of our bound, liminf f(k)/log W_r(k) ≥ 1/(r−1), follows from Bailey McDonough's lemmas and from Lemmas 1 and 2 of Bennet Luis Koch (Zenodo, 30 November 2026); neither author states it.

**The product inequality.** For G = 2 it is weaker than the classical product r_k(2N₁N₂) ≥ r_k(N₁)·r_k(N₂). For G ≥ 3, Bailey McDonough's quartic_sieve_transfer with Q = 2G, one digit step and the monotonicity of r_k give it for every N₁ ≥ 2G(G−1)·lcm(1, …, 2G)/(G+1). Alexander S. Donahue's Theorem thm:cantorM (Zenodo, 15 December 2026), applied at most G times, gives it whenever M ≤ (4G²)^G, and the two ranges overlap for every G ≥ 3. Neither source states the inequality, and we do not claim it as new.

**New here, as far as we could find:** for r ≥ 3, the explicit inequality f(k) ≥ (log(W_r(k) − 1) − 1)/(r − 1 + 2/G) at the pairs (G, k) with k ≥ 16G⁴ that the sources above do not reach. For each r there are finitely many such pairs. For r = 3 they lie within 4 ≤ G ≤ 15 and 16G⁴ ≤ k < 833,833. This includes G = 4 with 4096 ≤ k < 16,731, where we do not know whether Henriksson's bound or ours is larger: the answer depends on W_3(k), and the known bounds on W_3(k) do not settle it.

Not new: everything for r = 2, the limit forms for every r, and the product inequality.

**How these comparisons were checked.** Literature searches on 28 December 2026 found Henriksson, Koch and Donahue, and a further AI agent then checked each overlap against the exact statements in the sources.
- Checked by two AI agents, and labelled PROVEN:
  - Henriksson's theorem gives our inequality for G = 2 and 3; the second agent also checked Henriksson's proof.
  - quartic_sieve_transfer gives the product inequality for large N₁.
  - Koch's and Bailey McDonough's lemmas give the limit form.
- Checked by one AI agent only, and labelled CONJECTURED:
  - applying Donahue's theorem repeatedly covers the remaining N₁ (checked by hand, and by computation for G = 3 to 20);
  - the thresholds from thin_transfer;
  - the description of the finite set of new pairs. This is an upper estimate, because that agent searched only part of the parameter range of thin_transfer.
- Every statement that uses Bailey McDonough's lemmas is conditional on those Lean proofs, which we did not rebuild.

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
- AI agents searched for earlier work on 2026-12-25 and 2026-12-26, using one web search, the problem page with its comments, GitHub, arXiv abstracts, the Plasma AI wiki and the proof claims on erdosproblems.com.
- On 2026-12-28 they searched these sources again together with:
  - the arXiv API, Hexagon and Project Diderot;
  - zbMATH Open;
  - Zenodo, HAL, aiXiv and OpenAlex;
  - OEIS, the Erdős problem trackers, viXra and rxiv;
  - the open web, including MathOverflow;
  - the theorem-statement search engines TheoremSearch and Matlas.
- We did not read the following papers, and judge them from metadata only: Gerver (1977), Gerver and Ramsey (1979), Rankin (1961), Riddell (1969), Abbott and Liu (1972), Salem and Spencer (1942) and Ruzsa (1993). Gerver, Rankin, Salem and Spencer, and Ruzsa could not be downloaded: the hosts refused the request or asked for payment. Riddell has no full-text link. Gerver and Ramsey was not retried after the refusal for Gerver, and Abbott and Liu was not attempted.
- Wróblewski (1984) and 14 further papers were judged from their abstracts. The abstracts concern other questions: results for fixed small k, upper bounds for r_k(N), and lower bounds for W_r(k).
- We make no claim of priority. If you know of earlier work, please open an issue.

## Sources

Each entry says how the source relates to the result here.

- D. Bailey McDonough (with AI assistance), Effective Lower Bounds for Erdős Problem 169, with Lean 4 proof Erdos169Progress.lean (2026-11-29; commit 40a74e7ca7, 2026-11-30). <https://github.com/darbybailey/open-math-agents/tree/40a74e7ca7/erdos169-effective-lower-bounds> Same headline result, earlier.
  - Lean theorems:
    - liminf f(k)/log W(k) ≥ 1;
    - f(k)/log W(k) ≥ 1 − 9/q for k ≥ q⁴ and q ≥ 10;
    - f(k)/log W(k) ≥ 1 − 10/k^(1/4) for k ≥ 10,000;
    - f(k)/log W(k) ≥ 1 − 108/k^(1/3) for k ≥ 1,728,000, which has a better rate than our two-colour bound.
  - The method is close to ours: Dirichlet approximation of the step, deletion of residue classes modulo prime powers to exclude wrapped progressions, and digit products.
  - The theorems on f are for two colours, but the lemmas are general:
    - quartic_sieve_transfer (line 1284) takes any k-AP-free A in [1,N] with k ≥ Q⁴ and a radix b > N(1 + 1/Q) with b ≡ 1 modulo every q with 1 < q ≤ Q. It keeps a share 1 − 1/Q of A with no k-AP modulo b.
    - thin_transfer (line 1723) needs b ≡ 1 only modulo the primes p ≤ Q. Its loss depends on a second parameter K with (K − 1)Q < k.
    - cubic_sieve_transfer (line 1961) is a third version of the same step.
    - board_cyclic_mass (line 817) turns any such cyclic set of density ρ into ρ log b − 1 ≤ (1 − ρ) f(k).
  - Together they give our r-colour limit, our r-colour inequality for large k (applied to every colour class), and, with the monotonicity of r_k, our product inequality for every N₁ ≥ 2G(G−1)·lcm(1, …, 2G)/(G+1).
  - No 'sorry' in the file; not rebuilt here.
- D. Bailey McDonough, A uniform two-thirds bound for the reciprocal progression problem, with Lean proof (2026-11-29). <https://github.com/darbybailey/open-math-agents/tree/main/erdos169-two-thirds> F(k) ≥ (2/3)·(1 + 1/2 + ... + 1/(W(k)-1)) for every k ≥ 3, by summing over both colour classes with radix 2N. This is our Remark 1, and it is stronger than our explicit two-colour bound for 256 ≤ k < 20736.
- D. Bailey McDonough, Erdős 169: Reciprocal Bounds for Progression-Free Sets (manuscripts Golden_bootstrap, Quadratic_unwrapping, Power_198, Guarded) (2026-11-30). <https://github.com/darbybailey/open-math-agents/tree/main/erdos169-reciprocal-bounds> Stronger for two colours, as manuscripts: f(k) ≥ (1 - O(k^(-a))) log W(k) + c k^β with a = (√5-1)/2, β = (1+√5)/2, and larger exponents β in later notes; also f(k) ≥ c k^β. The author describes them as awaiting external review; we did not referee them.
- D. Bailey McDonough, What combining critical color palettes can prove about Erdős 169 (Palette_products.md) (2026-11-30). <https://github.com/darbybailey/open-math-agents/blob/main/erdos169-reciprocal-bounds/bridge/rank/Palette_products.md> Overlaps with the r-colour part. For products of blocks of density 1/r and logarithmic length log(W_r(k)-1) it bounds integrated density profiles; powers of a single block give log(W_r(k)-1)/(r-1), our constant. It does not state the resulting bound for f(k) with r ≥ 3, and says that rectifying the colour classes has to be done separately; it does this for two and three colours in a conditional theorem.
- A. Henriksson, A two-thirds lower bound for the reciprocal-sum ratio, version 1 (Zenodo record titled '169'), 2026-12-09. <https://doi.org/10.5281/zenodo.25023020> An earlier r-colour bound.
  - Theorem 1: for k ≥ 3, N ≥ 2 and an r-colouring of {1, …, N} with no monochromatic k-AP, f(k) ≥ (H_N − β)/(r − β(1 − 1/(k−1))) with β = N/(2N−1). Hence liminf f(k)/log W_r(k) ≥ 2/(2r−1).
  - It gives our r-colour inequality for G = 2 and 3, and is stronger than it for 256 ≤ k < 4096.
  - Read in full, proof checked.
- B. L. Koch, Harmonic Sums and van der Waerden Numbers in Erdős Problem 169, version 1.0, 2026-11-30. <https://doi.org/10.5281/zenodo.24697572>
  - Two colours: liminf f(k)/log W(k) ≥ 1 (Theorem 1).
  - Lemma 2 is a product lemma for a radix p ≡ 1 modulo lcm(1, …, ⌈2/η⌉), for k large in terms of η, with no explicit threshold.
  - Applied to a colour class of density at least 1/r, Lemmas 1 and 2 and Section 4 give our r-colour limit 1/(r−1). Koch does not state this.
  - Read in full.
- B. L. Koch, Harmonic sums without long progressions, version 2.0, 2026-12-27. <https://doi.org/10.5281/zenodo.25686831>
  - Later than our proof. Two colours: f(k) ≥ (1 − O(k^(−1/2))) log W(k).
  - Its Lemma 2 needs a radix coprime to lcm(1, …, 8Q)⁴, with a loss of O(1/Q).
  - Not checked here.
- A. S. Donahue, Sharp All-k Uniform Interval Doubling and Binary-Tree Cantor Packing for r_k(N), version 1.0.1, 2026-12-15, filed under Erdős #142. <https://doi.org/10.5281/zenodo.25241427> (version DOI; concept DOI 10.5281/zenodo.25241426; TeX at <https://github.com/0thernes/erdos-142-uniform-doubling-k/tree/v1.0.1>)
  - Theorem thm:cantorM, writing L for the theorem's multiplier: if L ≥ 2, k ≥ L + 2, d ≥ 0, 1 ≤ m ≤ 2^d and L·m·(k−1)^d ≤ (k − 1 − L)(k − 2)^d, then (mL + 1)·r_k(N) ≤ (m + 1)·r_k(LN) for every N ≥ 1.
  - Applied at most G times, it gives our product inequality whenever ⌈G·N₁/(G−1)⌉ ≤ (4G²)^G. With Bailey McDonough's lemma this covers every N₁.
  - Theorem and proof read; the Lean package was not rebuilt.
- J. Pollard (with OpenAI Codex), Counting progression-free subsets at almost every logarithmic scale, Project Diderot, 2026-11-27. <https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d>
  - The classical radix-2m product r_k(n) ≥ r_k(m)·r_k(⌊n/(2m)⌋), in its appendix. Weaker than our product inequality for G ≥ 3.
  - Found by a word search of the text.
- P. Morris, M. Ortega, J. Rué, Counting subsets of integers free of arithmetic configurations, arXiv:2607.17746v1 (2026-07-20). <https://arxiv.org/abs/2607.17746>
  - Lemma 5.1: r_A(m)·r_A(n) ≲ r_A(mn), where the implied constant depends on the configuration A. It is proved by a Freiman-type embedding.
  - The paper describes this as a generalisation of Ruzsa (1993), Theorem 6.3.
  - A product inequality with an unspecified constant loss, weaker than ours. Lemma 5.1 and its proof were read.
- I. Z. Ruzsa, Solving a linear equation in a set of integers I, Acta Arith. 65 (1993), 259–282, Theorem 6.3. Known here only from the description by Morris, Ortega and Rué; the paper could not be fetched.
- lefttosolve2/open-math-agents, proofs/erdos-169.R1.H1.lean. <https://github.com/lefttosolve2/open-math-agents/blob/8ee9c754ba5f8b69b7fc144866f0dac8b1ff25e0/proofs/erdos-169.R1.H1.lean>
  - Overlapping subject: a Lean proof of f(k) ≥ c k^(3/2) for large k, with no comparison with log W(k).
  - The file of 2026-12-12 was replaced on 2026-12-25 by @marksbuild's proof of the same bound; the link is to that commit.
- J. Fox, Z. Hunter, Three-color van der Waerden numbers grow super-exponentially, arXiv:2606.02541 (2026-06). <https://arxiv.org/abs/2606.02541> Method only: Lemma 2.10 gives a sparse set meeting every wrapping k-AP in Z_N for N prime; Lemma 4.1 is a product colouring. A word search found no mention of reciprocal or harmonic sums.
- A. Walker, Integer sets of large harmonic sum which avoid long arithmetic progressions, arXiv:2203.06045 (2022; v2 2025-09-04). <https://arxiv.org/abs/2203.06045> Method only: the digit construction with radix more than twice the largest digit (Proposition 1.1, Theorem 1.2). It gives no comparison with W(k).
- J. L. Gerver, The sum of the reciprocals of a set of integers with no arithmetic progression of k terms, Proc. Amer. Math. Soc. 62 (1977), 211–214 (1977). <https://www.erdosproblems.com/169> F(k) ≥ (1-o(1)) k log k, as quoted on the problem page and by Walker; the paper itself was not opened.
- J. Nistal, Harmonic sums at the van der Waerden scale, aiXiv 2612.05115 (2026-12). <https://aixiv.online/pdf/2612.05115> Same two-colour rate, by a similar method (deleting high digits): f(k) ≥ (1 − O(k^(−1/4))) log W(k), and f(k) > (12/17) log W(k) for every k ≥ 3. Abstract and introduction read; no statement for r ≥ 3 colours there.
- Dugongue, A square-root error in the van der Waerden lower bound for Erdős problem 169 (MathProofs, ErdosDirect/HarmonicProgressions.md) (2026-12-21). <https://github.com/Dugongue/MathProofs/blob/8e1ae9b96/ErdosDirect/HarmonicProgressions.md> Stronger for two colours: f(k) ≥ (1 − O(k^(−1/2))) log W(k), refining Nistal's method. An informal proof, which we did not referee. Stated for two colours only.
- mnn31, erdos-169-palomar (Lean 4) (2026-12-02). <https://github.com/mnn31/erdos-169-palomar> F(k) > (2/3) log W(k) for every k ≥ 3. Two colours only; not rebuilt here.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
