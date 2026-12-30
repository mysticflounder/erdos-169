# Problem 169: f(k) ≥ (1 − o(1)) log W(k)

Version 1.1.0, 30 December 2026. [doi:10.5281/zenodo.25776355](https://doi.org/10.5281/zenodo.25776355)

The argument below was written by an AI agent (Claude Opus 5.6, Anthropic) on 24 December 2026. No human peer review is claimed.

The [original AI referee report](referee/0169-proof1.json) covers the numbered statements. See the [Lean proof guide](FORMALIZATION.md) for machine-checked proofs and stronger bounds, and [earlier work](PRIOR_ART.md) for the priority discussion.

## Statement

Notation. log is the natural logarithm. A *k-AP* is a sequence
x, x+d, …, x+(k−1)d of integers with d ≥ 1. A set is *k-AP-free* if it
contains no k-AP. For a set A of nonnegative integers,
H(A) = Σ_{a∈A, a≥1} 1/a. f(k) is the supremum of H(A) over k-AP-free sets A of
positive integers. For r ≥ 2, W_r(k) is the least n such that every
r-colouring of {1,…,n} has a monochromatic k-AP, and W(k) = W_2(k).

**Theorem 1.** Let r ≥ 2, G ≥ 2 and k ≥ 16G⁴ be integers. Then

    f(k) ≥ ( log(W_r(k) − 1) − 1 ) / ( r − 1 + 2/G ).

**Corollary 2.** For k ≥ 256, f(k) ≥ (log(W(k) − 1) − 1)/(1 + 6k^{−1/4}).
Hence liminf_{k→∞} f(k)/log W(k) ≥ 1, and for each fixed r ≥ 2,
liminf_{k→∞} f(k)/log W_r(k) ≥ 1/(r−1).

The trivial constants, from taking the colour class with the largest harmonic
sum, are 1/2 and 1/r.

The two-colour statements are not new: D. Bailey McDonough [3] proved liminf
f(k)/log W(k) ≥ 1 on 29 November 2026, and J. Nistal [4] and the GitHub user
Dugongue [5] have error terms of order k^{−1/4} and k^{−1/2}. Version 2 of
B. L. Koch's preprint [7] also has an error term of order k^{−1/2}. By the
deductions in [earlier work](PRIOR_ART.md), earlier modular sieves also give
Theorem 1 for r ≥ 3 and Theorem 3. In particular the lower limit for r ≥ 2
colours follows from Lemmas 1 and 2 and Section 4 of Koch's first version [6],
and Theorem 1 of A. Henriksson [8] implies Theorem 1 for G = 2 and 3. That file
compares all
sources found, among them A. S. Donahue [9].

**Theorem 3 (product bound).** Let r_k(N) be the largest size of a k-AP-free
subset of {1,…,N}. Let G ≥ 2, k ≥ 16G⁴ and N₁, N₂ ≥ 1 be integers, and set M = ⌈G N₁/(G−1)⌉. Then
r_k(M N₂) ≥ (1 − 1/(2G)) r_k(N₁) r_k(N₂).

## 1. The product lemma

Fix an integer G ≥ 2. For each prime ℓ ≤ 2G let P_ℓ be the smallest power of ℓ with
P_ℓ ≥ 4G². Then P_ℓ < 4G²ℓ ≤ 8G³. Put Q = 32G³, so Q ≥ 4P_ℓ for every ℓ.

**Lemma 1.** Let k ≥ 16G⁴ and N ≥ 1 be integers, and let M be an integer with
M − N ≥ M/G. Let A ⊂ {0,…,N−1} be k-AP-free and let Z be a k-AP-free set of
nonnegative integers. For each prime ℓ ≤ 2G let c_ℓ be an integer, and let Z*
be the set of z ∈ Z with z ≢ c_ℓ (mod P_ℓ) for all primes ℓ ≤ 2G. Then

    S = { zM + a : z ∈ Z*, a ∈ A }

is k-AP-free.

*Proof.* Suppose x_i = x_0 + id (0 ≤ i < k, d ≥ 1) all lie in S. Write
x_i = z_i M + a_i with z_i ∈ Z*, a_i ∈ A. Since 0 ≤ a_i < N ≤ M, a_i is the
residue of x_i modulo M. By Dirichlet's theorem there are coprime integers
p, q with 1 ≤ q ≤ Q and |d/M − p/q| < 1/(qQ).

*Case q = 1.* Here d = pM + s with s an integer and |s| < M/Q ≤ M/G ≤ M − N.
So a_{i+1} ≡ a_i + s (mod M).
- If a_i + s ≥ N, then N ≤ a_i + s ≤ N − 1 + M/Q < M, so a_{i+1} = a_i + s ≥ N,
  a contradiction.
- If a_i + s < 0, then a_{i+1} = M + a_i + s > M − M/Q ≥ N, a contradiction.

So 0 ≤ a_i + s < N, and a_{i+1} = a_i + s for 0 ≤ i ≤ k−2. If s ≠ 0, then
a_0,…,a_{k−1}, in reverse order if s < 0, is a k-AP in A, a contradiction. If
s = 0, then a_i is constant and z_{i+1} = z_i + p. Since d ≥ 1, p ≥ 1, so
(z_i) is a k-AP in Z, a contradiction.

*Case q > 2G.* Let y_i = x_0 + ipM/q for 0 ≤ i < q. As p and q are coprime,
the residues of the real numbers y_i modulo M are equally spaced with spacing
M/q on the circle ℝ/Mℤ. For 0 ≤ i < q,
|x_i − y_i| = iM|d/M − p/q| < M/Q; these i satisfy i < Q ≤ 16G⁴ ≤ k. The arc
[N + M/Q, M − M/Q) has length at least

    M/G − 2M/Q = M/G − M/(16G³) ≥ M/G − M/(2G) = M/(2G) > M/q,

so it contains some y_i modulo M. Then x_i modulo M lies in (N, M), which
contradicts a_i < N.

*Case 2 ≤ q ≤ 2G.* Let ℓ be a prime divisor of q, P = P_ℓ and c = c_ℓ. Let
y_i = x_0 + ipM/q for 0 ≤ i < qP, and consider residues modulo PM. We have
(pM/q)/(PM) = p/(qP), and gcd(p, qP) = 1, because P is a power of ℓ, ℓ
divides q, and gcd(p,q) = 1. So the qP points y_i are equally spaced on
ℝ/PMℤ with spacing M/q ≤ M/2. For 0 ≤ i < qP,

    |x_i − y_i| < qP · M/(qQ) = PM/Q ≤ M/4,

and qP ≤ 2G · 8G³ = 16G⁴ ≤ k, so these x_i are terms of the progression. The
arc [cM + M/4, cM + 3M/4) of ℝ/PMℤ has length M/2 ≥ M/q, so it contains some
y_i. Then x_i modulo PM lies in the arc (cM, (c+1)M), that is,
z_i ≡ c (mod P). This contradicts z_i ∈ Z*. ∎

*Why cells are deleted.* Without the deletion the lemma is false: if d = M/2
and a, a + M/2 ∈ A, the progression alternates between these two residues, and
if Z is an interval of length k−1 it has 2(k−1) terms in S. The usual remedy
is N ≤ M/2 (Walker, Proposition 1.1), which costs a factor 2 in density at
each digit. Here the cost is a factor 1 − O(1/G).

**Count.** The number of primes ℓ ≤ 2G is at most G (the prime 2 and at most
G − 1 odd numbers in [3, 2G−1]).

## 2. Proof of Theorem 1

If f(k) = ∞ there is nothing to prove. Let f(k) < ∞. Put N = W_r(k) − 1 and
fix an r-colouring of {0,…,N−1} without monochromatic k-AP. Let C_1 be the
class of 0, and C_2,…,C_r the others (possibly empty). Put

    δ_i = |C_i|/N,   h_i = H(C_i),   M = ⌈GN/(G−1)⌉,   θ = (1 − 1/(2G)) N/M.

So Σδ_i = 1, Σh_i = Σ_{n=1}^{N−1} 1/n ≥ log N, and M(1 − 1/G) ≥ N, which is
the condition M − N ≥ M/G of Lemma 1.

**Size of θ.** N ≥ k, because [k] has an r-colouring in which both of two
colours occur. As M ≤ GN/(G−1) + 1,
N/M ≥ (1 − 1/G)/(1 + (1 − 1/G)/N) ≥ 1 − 1/G − 1/N ≥ 1 − 1/G − 1/(2G). Hence

    1 − 2/G ≤ θ < 1.                                                     (1)

**One step.** Let E be a finite k-AP-free set of nonnegative integers with
0 ∈ E, and let i ∈ {1,…,r}. Choose c_ℓ independently and uniformly in
{1,…,P_ℓ−1}. The element 0 is never deleted from E. An element z ≥ 1 is deleted
with probability at most Σ_ℓ 1/(P_ℓ − 1) ≤ G/(4G² − 1) ≤ 1/(2G). So for some
choice of the c_ℓ,

    Σ_{z∈E*, z≥1} 1/(z+1) ≥ (1 − 1/(2G)) Σ_{z∈E, z≥1} 1/(z+1)
                          ≥ (1 − 1/(2G)) (H(E) − 1),

where the last step uses Σ_{z≥1} (1/z − 1/(z+1)) = 1. Let
S_i(E) = { zM + a : z ∈ E*, a ∈ C_i }. By Lemma 1 it is k-AP-free. The terms
with z = 0 contribute h_i to H(S_i(E)). For z ≥ 1 and a ∈ C_i,
1/(zM + a) ≥ 1/((z+1)M). Therefore

    H(S_i(E)) ≥ h_i + (|C_i|/M)(1 − 1/(2G))(H(E) − 1)
              = h_i + θδ_i (H(E) − 1).                                   (2)

Also 0 ∈ S_1(E), since 0 ∈ C_1 and 0 ∈ E*, and S_1(E) is finite.

**Iteration.** Let E_0 = C_1 and E_{n+1} = S_1(E_n). By (2), H(E_n) − 1 ≥ u_n,
where u_0 = h_1 − 1 and u_{n+1} = h_1 − 1 + θδ_1 u_n. As 0 ≤ θδ_1 < 1,
u_n → β := (h_1 − 1)/(1 − θδ_1). Applying f(k) ≥ H(E_n) and
f(k) ≥ H(S_i(E_n)) for 2 ≤ i ≤ r and letting n → ∞,

    f(k) ≥ 1 + β,     f(k) ≥ h_i + θδ_i β   (2 ≤ i ≤ r).                 (3)

**Conclusion.** Sum the last r−1 inequalities of (3), and use
h_1 = 1 + β(1 − θδ_1):

    (r−1) f(k) ≥ log N − h_1 + θ(1 − δ_1)β
               = log N − 1 − β(1 − θδ_1) + β(θ − θδ_1)
               = log N − 1 − (1 − θ)β
               ≥ log N − 1 − (1 − θ) f(k),

where the last step uses β ≤ f(k) and θ < 1. So
f(k) ≥ (log N − 1)/(r − θ), when log N ≥ 1, and (1) gives the theorem.
(Here N ≥ k ≥ 256, so log N > 1.) ∎

**Corollary 2.** Let k ≥ 256 and G = ⌊(k/16)^{1/4}⌋ ≥ 2. For real t ≥ 2,
⌊t⌋ ≥ 2t/3, so G ≥ (2/3)(k^{1/4}/2) = k^{1/4}/3 and 2/G ≤ 6k^{−1/4}. Theorem 1
with r = 2 gives the bound. The limits follow since W_r(k) → ∞. ∎

## 3. Proof of Theorem 3

Let A ⊂ {0,…,N₁−1} and Z ⊂ {0,…,N₂−1} be k-AP-free of sizes r_k(N₁) and
r_k(N₂). Choose the c_ℓ independently and uniformly among all residues modulo
P_ℓ. Each z is deleted with probability at most G/(4G²) ≤ 1/(2G), so for some
choice |Z*| ≥ (1 − 1/(2G)) r_k(N₂). The set S of Lemma 1 lies in
{0,…,MN₂−1} and has |A||Z*| elements. ∎

## 4. Remarks

1. The same argument with the classical condition M ≥ 2N and no deletion has
   θ close to 1/2 and gives f(k) ≥ (2/3 − o(1)) log W(k) at once, for every
   k ≥ 3 (with M = 2N, Lemma 1 without deletion is Walker's Proposition 1.1
   and Theorem 1.2).
2. A symmetric heuristic explains the constant 1. If each colour has roughly
   half the digits and half of the total harmonic sum H_{N−1}, the successive
   terms in the model contribute about (1/2 + 1/4 + 1/8 + …) log N = log N.
   This calculation does not rule out an improvement.

## 5. References and machine check

1. A. Walker, *Integer sets of large harmonic sum which avoid long arithmetic
   progressions*, arXiv:2203.06045v2, Proposition 1.1 and Theorem 1.2: the
   classical digit construction. Not used in the proof above.
2. J. Fox and Z. Hunter, *Three-color van der Waerden numbers grow
   super-exponentially*, arXiv:2606.02541v1, Lemmas 2.10 and 4.1: a sparse set
   meeting every wrapping k-AP in a cyclic group of prime order, and product
   colourings. Lemma 1 is close in spirit; the proof above is self-contained.
3. D. B. McDonough, Lean development `erdos169-effective-lower-bounds`, in the
   GitHub repository darbybailey/open-math-agents at commit c237fd9
   (29 November 2026), <https://github.com/darbybailey/open-math-agents/tree/c237fd9c46ff1fa6b27bf0bd0a0fc50fad8217b0/erdos169-effective-lower-bounds>.
4. J. Nistal, *Harmonic sums at the van der Waerden scale*, aiXiv:2612.05115v1
   (15 December 2026), <https://aixiv.online/abs/2612.05115>.
5. Dugongue (GitHub user), `ErdosDirect/HarmonicProgressions.md` in the
   repository Dugongue/MathProofs at commit 8e1ae9b (21 December 2026),
   <https://github.com/Dugongue/MathProofs/blob/8e1ae9b962a306a97629777ba8a199647e0fd7cf/ErdosDirect/HarmonicProgressions.md>.
6. B. L. Koch, *Harmonic Sums and van der Waerden Numbers in Erdős Problem 169*,
   version 1.0 (30 November 2026), doi:10.5281/zenodo.24697572.
7. B. L. Koch, *Harmonic sums without long progressions*, version 2.0
   (27 December 2026), doi:10.5281/zenodo.25686831.
8. A. Henriksson, *169* (a Zenodo record on Erdős problem 169), version 1
   (9 December 2026), doi:10.5281/zenodo.25023020.
9. A. S. Donahue, *Sharp All-k Uniform Interval Doubling and Binary-Tree Cantor
   Packing for r_k(N)*, version 1.0.1 (15 December 2026),
   doi:10.5281/zenodo.25241427.

Machine check:

- `check_product.c` tests Lemma 1 exhaustively on single instances; see the
  file header. It is a sanity check and is not used in the proof.
