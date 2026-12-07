# Asymptotics of the Minimal Feedback Arc Set in Erdős–Rényi Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of *Asymptotics of the Minimal Feedback Arc Set in Erdős–Rényi Graphs* (`arXiv:2401.04187v1`).

## Source & Attribution

- **Title**: *Asymptotics of the Minimal Feedback Arc Set in Erdős–Rényi Graphs* (`Asymptotics of the Minimal Feedback Arc Set in Erd\H{o}s-R\'{e}nyi Graphs`)
- **Authors / Creators**: Harvey Diamond, Mark Kon, and Louise Raphael
- **Copyright**: Copyright © 2024 Harvey Diamond, Mark Kon, Louise Raphael (retained under the Creative Commons license below; no separate copyright line appears in the preprint `.tex` source)
- **Source Preprint**: [`https://arxiv.org/abs/2401.04187`](https://arxiv.org/abs/2401.04187) (`arXiv:2401.04187v1`, submitted `2024-01-08`; compiled source `feedback_arc_set_arxiv.tex`)
- **Source License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — canonical URL: [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2401.04187/`, the umbrella module [`Papers/arxiv-2401.04187.lean`](Papers/arxiv_2401_04187/), this `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors or arXiv is implied.

## Mathematical Scope

- **Completeness**: Covers all formalizable definitions, equations, lemmas, and theorems in the compiled source `feedback_arc_set_arxiv.tex` (Abstract and Sections 1–5).
- **Formalization Notes**:
  - **Zero-feedback denominator convention**: Following the paper's convention after Equation (1) ("$\frac{X}{Y} \ge r$ is defined to be true if $Y = 0$"), both `Papers.arxiv_2401_04187.rawRatioEvent` and `Papers.arxiv_2401_04187.fasRatioEvent` are expressed unconditionally as `r * Y ≤ X` (which is true when `Y = 0` and equivalent to `r ≤ X / Y` when `Y > 0`).
  - **Analytic Chernoff–Taylor proof (Section 4)**: In the preprint, the bound $F(t_{\min}) \le T_2(t_{\min})$ on $(p, r) \in [0, 1/2] \times [1, \infty)$ is verified via a compactified coordinate plot on a $0.01$ grid. In `Papers.arxiv_2401_04187.chernoffLogMGF_optT_le` (`ConcentrationLemmas.lean`), we supply a complete analytic proof by differentiating $T_2 - F$ twice, proving $(T_2'' - F'')(t) \ge 0$ on $[0, t_{\min}]$ for all $0 \le p \le 1/2$ and $r \ge 1$, and applying monotonicity twice from $t = 0$.
  - **Valid `unitInterval` probabilities in Theorem 4.2**: Since $C \log n / n$ can exceed $1$ for small $n$ when $C$ is large, Theorem 4.2 (`Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold`) is stated for sequences `p : ℕ → unitInterval` eventually equal to `C * Real.log n / n` as `n → ∞`, accompanied by `Papers.arxiv_2401_04187.exists_unitInterval_seq_eq_log_div` establishing existence of such `unitInterval` sequences for every `C ≥ 0` and `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold_ge` handling arbitrary lower bounds `C * Real.log n / n ≤ p n`.

## Module Map & Source Correspondence

| Source location (`arXiv:2401.04187v1`) | Mathematical content | Lean declarations | Module |
|:--- |:--- |:--- |:--- |
| Section 1 (`L69–80`) | Feedback arc sets, Harary's ordering theorem (`X^* + Y^* = \lvert A(D) \rvert`), binomial random digraph `D(n, p)` and independent `Bin(K, p)` triangular counts | `Digraph.IsFeedbackArcSet`, `Digraph.feedbackArcNumber`, `Digraph.maxForwardArcCount`, `Digraph.IsLoopless.exists_perm_forwardArcCount_and_backwardArcCount`, `Digraph.binomialRandomMeasure`, `Digraph.indepFun_forwardArcCount_backwardArcCount`, `Digraph.hasLaw_forwardArcCount_binomial`, `Digraph.hasLaw_backwardArcCount_binomial` | `PaperLib.Combinatorics.Digraph.FeedbackArcSet`, `PaperLib.Probability.Combinatorics.BinomialRandomDigraph` |
| Section 2, Eq. (1)–(2) (`L85–96`) | Fixed-order event `E_r`, extremal event `X^* / Y^* ≥ r`, optimal-order event `E^*_r ⊆ E_r` | `Papers.arxiv_2401_04187.rawRatioEvent`, `Papers.arxiv_2401_04187.fasRatioEvent`, `Papers.arxiv_2401_04187.fasOptimalRatioEvent`, `Papers.arxiv_2401_04187.fasOptimalRatioEvent_subset_rawRatioEvent` | [`FixedProbability.lean`](Papers/arxiv_2401_04187/FixedProbability.lean) |
| Section 2, Lemma 2.1 (`L98–105`) | Permutation union bound `Pr(X^*/Y^* ≥ r) ≤ n! Pr(X/Y ≥ r)` | `Papers.arxiv_2401_04187.measureReal_fasRatioEvent_le_factorial_mul` | [`FixedProbability.lean`](Papers/arxiv_2401_04187/FixedProbability.lean) |
| Section 2, Theorem 2.2 (`L112–115`) | Hoeffding's inequality (1963) for independent bounded sums | `Papers.arxiv_2401_04187.hoeffding_inequality_sum` | [`ConcentrationLemmas.lean`](Papers/arxiv_2401_04187/ConcentrationLemmas.lean) |
| Section 2, Eq. (3) (`L130–132`) | Hoeffding upper bound on `rawRatioEvent n (1 + ε)` | `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_hoeffding` | [`FixedProbability.lean`](Papers/arxiv_2401_04187/FixedProbability.lean) |
| Section 2, Theorem 2.3 (`L117–136`) | Fixed-`p` limit `Pr(X^*/Y^* ≥ 1 + ε) → 0` | `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_fixed` | [`FixedProbability.lean`](Papers/arxiv_2401_04187/FixedProbability.lean) |
| Section 3, Theorem 3.1 (`L145–149`) | Bennett's inequality (1962, `b = 1`) | `Papers.arxiv_2401_04187.bennett_inequality_one` | [`ConcentrationLemmas.lean`](Papers/arxiv_2401_04187/ConcentrationLemmas.lean) |
| Section 3, Theorem 3.2, Eq. (4) (`L152–155`) | Bennett bound on `rawRatioEvent n (1 + ε)` for `p ≤ 1/2`, `(1+ε)p ≤ 1` | `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_bennett` | [`BennettBound.lean`](Papers/arxiv_2401_04187/BennettBound.lean) |
| Section 3, Theorem 3.2, Eq. (5) (`L156–158`) | Explicit `1 - ε / (3 + ε)` and `1 + O(ε)` exponent remainder bounds | `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_bennett_explicit`, `Papers.arxiv_2401_04187.exists_isBigO_measureReal_rawRatioEvent_le_bennett` | [`BennettBound.lean`](Papers/arxiv_2401_04187/BennettBound.lean) |
| Section 4, Proof of Theorem 4.1 (`L195–224`) | Exact MGF of `X - r Y` and analytic `F(t_min) ≤ T_2(t_min)` cumulant inequality | `Papers.arxiv_2401_04187.mgf_forward_sub_mul_backward_eq_exp`, `Papers.arxiv_2401_04187.chernoffLogMGF`, `Papers.arxiv_2401_04187.chernoffQuadApprox`, `Papers.arxiv_2401_04187.chernoffOptT`, `Papers.arxiv_2401_04187.chernoffLogMGF_optT_le` | [`ConcentrationLemmas.lean`](Papers/arxiv_2401_04187/ConcentrationLemmas.lean), [`DirectChernoff.lean`](Papers/arxiv_2401_04187/DirectChernoff.lean) |
| Section 4, Theorem 4.1, Eq. (6) (`L179–185, 225–227`) | Direct Chernoff bound on `rawRatioEvent n (1 + ε)` for `0 < p ≤ 1/2` and `0 ≤ p ≤ 1/2` | `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_directChernoff`, `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_directChernoff_of_nonneg` | [`DirectChernoff.lean`](Papers/arxiv_2401_04187/DirectChernoff.lean) |
| Abstract (`L64`) & Section 4, Theorem 4.2 (`L228–231`) | Logarithmic-threshold limit `Pr(X^*/Y^* ≥ 1 + ε) → 0` for `p = C log n / n` and `p ≥ C log n / n` | `Papers.arxiv_2401_04187.exists_unitInterval_seq_eq_log_div`, `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold`, `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold_ge` | [`DirectChernoff.lean`](Papers/arxiv_2401_04187/DirectChernoff.lean) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2401_04187'
```
