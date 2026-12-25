# Erdős Problem #169: a result from the December 2026 sweep

Problem page: https://www.erdosproblems.com/169

## The problem (as stated on the problem page)

Let $k\geq 3$ and $f(k)$ be the supremum of $\sum_{n\in A}\frac{1}{n}$ as $A$ ranges over all sets of positive integers which do not contain a $k$ -term arithmetic progression. Estimate $f(k)$ . Is 

$$ \lim_{k\to \infty}\frac{f(k)}{\log W(k)}=\infty $$

 where $W(k)$ is the van der Waerden number?

## Result

For integers G >= 2, k >= 16G^4 and r >= 2, f(k) >= (log(W_r(k)-1) - 1)/(r - 1 + 2/G), where W_r(k) is the r-colour van der Waerden number. Hence f(k) >= (log(W(k)-1) - 1)/(1 + 6k^{-1/4}) for k >= 256, so liminf f(k)/log W(k) >= 1, and liminf f(k)/log W_r(k) >= 1/(r-1) for each fixed r. Also r_k(M N_2) >= (1 - 1/(2G)) r_k(N_1) r_k(N_2) for M = ceil(G N_1/(G-1)) and k >= 16G^4. PROVEN.

Outcome type: `partial_result`. Problem status after this sweep: `OPEN`.
Tractability grade of what remains: `T4`.

The full proof is in [`proof.md`](proof.md). Supporting programs and certificates, if any, are in this repository.

## How this was produced and checked

- The proof was written by an AI agent (claude-opus-5-6, Anthropic) during an automated sweep of the Erdős problems on 2026-12-24.
- It was then checked line by line by independent AI referee agents (same model family), whose reports are included:
- `referee/0169-proof1.json`: verdict **confirmed**, scope `special_case_or_variant`
- No human has refereed this proof. "PROVEN" above means that every AI referee confirmed it; it is not peer review.
- The referees searched for earlier work (local library, arXiv, the web, the problem page where reachable); their reports name no earlier source for this result. Those searches were not exhaustive. If you know of earlier work, please open an issue.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
