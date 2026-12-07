# Endpoint Estimates of Discrete Fractional Operators on Discrete Weighted Lebesgue Spaces (`arXiv:2412.19402v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** Xiong Hu, Xuebing Hao, Baode Li  
**Source:** `arXiv:2412.19402v1` (`main.tex`)  
**Lean Modules:** `Papers.arxiv_2412_19402.*` ([`Papers/arxiv_2412_19402/`](Papers/arxiv_2412_19402/))

## Overview

This directory formalizes the mathematical definitions, propositions, theorems, corollaries, and remarks of Xiong Hu, Xuebing Hao, and Baode Li, *Endpoint estimates of discrete fractional operators on discrete weighted Lebesgue spaces* (`arXiv:2412.19402v1`), building on canonical `MeasureTheory` carriers in `PaperLib/Analysis/DiscreteHarmonic/` and `PaperLib/Analysis/HarmonicAnalysis/`.

Every compiled item in `main.tex` is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including explicit counterexamples, literal negations, and sharp repairs for three statements in the paper whose literal displays fail in edge cases (`Lemma 3.6`, `Corollary 3.8`, and `Theorem 4.5`).

## Module Map

| Module | Paper Coverage |
| --- | --- |
| [`Preliminaries.lean`](Papers/arxiv_2412_19402/Preliminaries.lean) | Definitions 1.1, 1.2, 2.1, 2.2, 2.4, 3.1; Theorems 1.3, 1.4(i)–(ii); Proposition 2.3(i)–(v) |
| [`EndpointA1q.lean`](Papers/arxiv_2412_19402/EndpointA1q.lean) | Theorems 3.2 & 3.5; Lemmas 3.3 & 3.4; Lemma 3.6 counterexample, literal negation, and sharp endpoint repairs |
| [`EndpointApInftyNecessity.lean`](Papers/arxiv_2412_19402/EndpointApInftyNecessity.lean) | Discrete mean oscillation and Theorem 3.7 necessity ($\omega \in \mathcal{A}(p, \infty)(\mathbb{Z}) \implies$ weighted $\mathrm{BMO}(\mathbb{Z})$ estimate) |
| [`EndpointApInfty.lean`](Papers/arxiv_2412_19402/EndpointApInfty.lean) | Theorem 3.7 characterization; Corollary 3.8 counterexamples, literal negation, and sharp lower-bound repair |
| [`ApplicationsContinuous.lean`](Papers/arxiv_2412_19402/ApplicationsContinuous.lean) | Continuous classes $\mathcal{A}(1, q)(\mathbb{R}^n)$ and $\mathcal{A}(p, q)(\mathbb{R}^n)$; Corollary 4.2 ($\mathcal{M}_\alpha : L^p_{\omega^p} \to L^q_{\omega^q}$) |
| [`Applications.lean`](Papers/arxiv_2412_19402/Applications.lean) | Theorem 4.1; Theorem 4.3; Remark 4.4 |
| [`Normalization.lean`](Papers/arxiv_2412_19402/Normalization.lean) | Theorem 4.5 counterexample, literal negation, and sharp exponential-integrability repair; Remark 4.6 norm normalization; standing-hypothesis non-vacuity witnesses |

## Formalization Notes

### Mathematical Discrepancies and Sharp Repairs

Three statements in `main.tex` (`arXiv:2412.19402v1`) are false as literally written; for each, we formalize an explicit counterexample, the literal negation under all standing and local hypotheses, and a sharp mathematical repair:

1. **Lemma 3.6 (`main.tex:368-370`):**  
   The literal claim asserts that if $|x|$ is monotonic on $\mathrm{supp}\,x$, then $M_\alpha x(k) \le 2 I_\alpha(|x|)(k)$ for all $k \in \mathbb{Z}$. For the singleton sequence $x = \delta_0$, $|x|$ is trivially monotonic on $\mathrm{supp}\,x = \{0\}$, yet $M_\alpha x(0) \ge 1 > 0 = 2 I_\alpha(|x|)(0)$.
   - Counterexample & literal negation: `Papers.arxiv_2412_19402.lemma_3_6_counterexample_singleton`, `Papers.arxiv_2412_19402.lemma_3_6_literal_false`.
   - Sharp repairs: if $x$ is supported in a discrete interval $[a, b]$ with $a < b$ and $|x|$ is nondecreasing on $[a, b]$, then $M_\alpha x(k) \le 2 I_\alpha(|x|)(k)$ holds for every $k \in [a, b - 1]$ (`Papers.arxiv_2412_19402.lemma_3_6_repair_nondecreasing`); dually, if $|x|$ is nonincreasing on $[a, b]$, the inequality holds for every $k \in [a + 1, b]$ (`Papers.arxiv_2412_19402.lemma_3_6_repair_nonincreasing`).

2. **Corollary 3.8 (`main.tex:435-440`):**  
   In Theorem 3.7, the left-hand side carries $\sup_{k \in S_{m,N}} \omega(k)$ as a multiplicative factor. Dividing through to bound $\|I_\alpha x\|_{\mathrm{BMO}(\mathbb{Z})}$ requires a uniform *positive lower bound* on $\sup_{k \in S_{m,N}} \omega(k)$, not $\|\omega\|_{\ell^\infty}^{-1}$ (since $\sup_{k \in S_{m,N}} \omega(k) \le \|\omega\|_{\ell^\infty}$ goes in the opposite direction and $\inf_{\mathbb{Z}} \omega$ can approach $0$ even when $\|\omega\|_{\ell^\infty} = 1$).
   - Counterexamples & literal negation: `Papers.arxiv_2412_19402.corollary_3_8_counterexample_inverted_bound` ($\omega(0) = 1$, $\omega(k) = \max(1, 3 C_\alpha)$ for $k \neq 0$), `Papers.arxiv_2412_19402.corollary_3_8_counterexample_unbounded_inv` ($\|\omega\|_{\ell^\infty} = 1$ with $\omega(0) = \min(1/2, (3 C_\alpha)^{-1})$), and `Papers.arxiv_2412_19402.corollary_3_8_literal_false`.
   - Sharp repair: under $\omega \in \mathcal{A}(p, \infty)(\mathbb{Z})$ and a uniform positive lower bound $0 < c \le \omega(k)$ for all $k \in \mathbb{Z}$, $\|I_\alpha x\|_{\mathrm{BMO}(\mathbb{Z})} \le C c^{-1} \|x\|_{\ell^p_{\omega^p}}$ (`Papers.arxiv_2412_19402.corollary_3_8_repair`).

3. **Theorem 4.5 (`main.tex:770-779`):**  
   The unsubtracted exponential display
   $$\sum_{k \in S_{m,N}} \exp\!\left[\frac{1}{2}\left||I_\alpha x(k)| - \delta\right|^{p'}\right] \omega(k)^q \le C N \|x\|_{\ell^p_{\omega^p}}^q$$
   fails at $x = 0$: the hypothesis $\|x\|_{\ell^p_{\omega^p}} \le \min_{k \in S_{m,N}} \omega(k)$ holds trivially at $x = 0$, where the right-hand side is $0$ whereas the left-hand side equals $\exp(\delta^{p'}/2) \sum_{k \in S_{m,N}} \omega(k)^q > 0$.
   - Counterexample & literal negation: `Papers.arxiv_2412_19402.theorem_4_5_counterexample_zero`, `Papers.arxiv_2412_19402.theorem_4_5_literal_false`.
   - Sharp repair: `Papers.arxiv_2412_19402.theorem_4_5_repair` establishes both the baseline-subtracted bound with $\exp(\dots) - 1$ over $S_{m,N}$ and the unsubtracted superlevel bound over $\{k \in S_{m,N} : \delta < |I_\alpha x(k)|\}$ at the exact threshold $\delta > 0$ (absorbing the discrete harmonic-sum boundary constant $2 \sum_{R < j \le 2N} j^{-1} \le 4 + 2 \log^+(2N/R)$ into $C$ via $e^2$).

### Domain, Quantifier, and Geometric Clarifications

4. **Theorem 3.7 and Corollary 3.8 repair (Riesz-series convergence domain):**  
   At the endpoint $p = 1/\alpha$, the unmodified discrete Riesz potential series $I_\alpha x(k) = \sum_{i \in \mathbb{Z} \setminus \{k\}} x(i) |k - i|^{\alpha - 1}$ is not guaranteed to converge for arbitrary $x \in \ell^p_{\omega^p}(\mathbb{Z})$ without an additional decay or truncation hypothesis. Accordingly, `Papers.arxiv_2412_19402.theorem_3_7_weighted_BMO_of_discreteApInfty`, `Papers.arxiv_2412_19402.theorem_3_7_discreteApInfty_iff_weighted_BMO`, and `Papers.arxiv_2412_19402.corollary_3_8_repair` make explicit the absolute-convergence domain hypothesis on $x$ ensuring that the unmodified discrete Riesz potential series converges absolutely at every $k \in \mathbb{Z}$ (which is implicitly required in the paper's proof). In addition, Theorem 3.7 places the uniform constant `∃ C > 0` outside the quantification over symmetric intervals $S_{m,N}$ and sequences $x$, matching the paper's proof (which applies the estimate across dilated intervals $S$ and $tS$ with a common constant) and standard $\mathrm{BMO}$ formulation.

5. **Theorem 4.1 and Corollary 4.2 (per-$t$ constant dependence and Euclidean balls):**  
   - **Per-$t$ constant dependence:** In `Papers.arxiv_2412_19402.theorem_4_1_discreteFractionalMaximal_interp` and `Papers.arxiv_2412_19402.corollary_4_2_continuous_fractionalMaximal_interp`, the existential constant `∃ C > 0` is placed inside `∀ t ∈ [0, 1)` (so $C$ may depend on $t, p, q$), matching the paper's proof via Theorem 1.3 and its continuous analogue. A literal constant $C$ uniform over $t \in [0, 1)$ does not hold, as the operator norm diverges as $t \to 1^-$ (e.g., for $\omega \equiv 1$ and $x = \delta_0$).
   - **Euclidean balls vs. cubes in Corollary 4.2:** `ApplicationsContinuous.lean` (`Papers.arxiv_2412_19402.corollary_4_2_continuous_A1q_interp` and `Papers.arxiv_2412_19402.corollary_4_2_continuous_fractionalMaximal_interp`) formulates the continuous weight classes $\mathcal{A}(1, q)(\mathbb{R}^n)$ and $\mathcal{A}(p, q)(\mathbb{R}^n)$ and the fractional maximal operator $\mathcal{M}_\alpha$ on `EuclideanSpace ℝ (Fin n)` using Euclidean balls rather than axis-aligned cubes; these are equivalent up to dimensional constants.

6. **Remark 4.4 (general domain without $\ell^1(\mathbb{Z})$ restriction):**  
   `Papers.arxiv_2412_19402.remark_4_4_two_parameter_interp` establishes the two-parameter pointwise domination in $\mathbb{R}_{\ge 0\infty}$ for arbitrary sequences $x : \mathbb{Z} \to \mathbb{R}$ without an $\ell^1(\mathbb{Z})$ restriction, together with automatic absolute convergence of $I_\alpha x(k)$ whenever $M_{\alpha_1} x(k), M_{\alpha_2} x(k) < \infty$ (and `Papers.arxiv_2412_19402.remark_4_4_two_parameter_interp_real` records the real-valued counterpart).

## Source & Attribution

This work is an adapted AI-generated Lean 4 formalization of:

- **Title:** Endpoint estimates of discrete fractional operators on discrete weighted Lebesgue spaces
- **Authors:** Xiong Hu, Xuebing Hao, Baode Li
- **Original Copyright:** Copyright © 2024 Xiong Hu, Xuebing Hao, Baode Li
- **Source Repository Identifier:** `arXiv:2412.19402v1` (<https://arxiv.org/abs/2412.19402>)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal text at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties (CC BY 4.0 §5):** The original material and this Lean 4 adaptation are provided as-is without representations or warranties of any kind, whether express, implied, statutory, or otherwise.
- **Adaptation & Non-Endorsement:** Mathematical definitions, statements, and proofs were translated and formalized in Lean 4. No endorsement of this formalization by the original authors is implied.
