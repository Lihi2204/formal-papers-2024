# Mathematics of Family Planning in Talmud (`arXiv:2408.09387v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simon Blatt, Uta Freiberg, and Vladimir Shikhman, *Mathematics of Family Planning in Talmud* (`arXiv:2408.09387v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor display and notation discrepancies were identified in the compiled LaTeX source `sn-article.tex` (`arXiv:2408.09387v1`) during formalization:

1. **Missing binomial factor $\ell$ in the Section 1 display series for $F_S(p)$ (`sn-article.tex`, lines 216–217)**:
   The display formula writes
   $$F_S(p) = \sum_{\ell=1}^{\infty} (\ell + 1) p^2 (1 - p)^{\ell - 1},$$
   omitting the factor $\binom{\ell}{1} = \ell$ counting the $\ell$ possible birth positions of the first boy among the first $\ell$ children. Under the Beit Shammai $(2, 0, p)$-rule, $\mathbb{P}(T_{2,0} = \ell + 1) = \ell p^2 (1 - p)^{\ell - 1}$, so the true series is
   $$F_S(p) = \sum_{\ell=1}^{\infty} \ell(\ell + 1) p^2 (1 - p)^{\ell - 1} = \frac{2}{p},$$
   which matches the paper's explicit formula $F_S(p) = 2/p$ on line 222. At $p = 1/2$, the displayed unweighted series evaluates to $3/2 \neq 4 = F_S(1/2)$; this counterexample is formalized in `Papers.arxiv_2408_09387.IsBirthProcess.erratum_shammaiFamilySize_unweighted_series_ne` (`Papers/arxiv_2408_09387/BeitHillelShammai.lean`).

2. **Missing binomial factor $\ell$ in the Section 1 display series for $G_S(p)$ (`sn-article.tex`, lines 278–279)**:
   Similarly, the display formula writes
   $$G_S(p) = \sum_{\ell=1}^{\infty} (\ell - 1) p^2 (1 - p)^{\ell - 1},$$
   omitting the same combinatorial factor $\ell$. The corrected series is
   $$G_S(p) = \sum_{\ell=1}^{\infty} \ell(\ell - 1) p^2 (1 - p)^{\ell - 1} = \frac{2(1 - p)}{p},$$
   which matches the explicit formula $G_S(p) = 2(1 - p)/p$ on line 283 and is consistent with the factor $\ell \frac{\ell - 1}{\ell + 1}$ used for $\bar{g}_S(p)$ in Section 3 (line 592). At $p = 1/2$, the displayed unweighted series evaluates to $1/2 \neq 2 = G_S(1/2)$; this counterexample is formalized in `Papers.arxiv_2408_09387.IsBirthProcess.erratum_shammaiGirls_unweighted_series_ne` (`Papers/arxiv_2408_09387/BeitHillelShammai.lean`).

3. **Argument-order typo $G(k, n, p)$ for $\mathbb{E}(G_T) = G(n, k, p)$ in Section 2.2 (`sn-article.tex`, lines 447 and 481)**:
   In the optional-stopping derivation, $\mathbb{E}(G_T)$ is written as $G(k, n, p)$ instead of $G(n, k, p)$ on lines 447 and 481. By definition of the $(n, k, p)$-rule (line 355), $\mathbb{E}(G_T) = G(n, k, p)$, yielding $\frac{B(n,k,p)}{p} - \frac{G(n,k,p)}{1-p} = 0$ and hence $\frac{B(n,k,p)}{G(n,k,p)} = \frac{p}{1-p}$.

## Source & Attribution

- **Title**: *Mathematics of Family Planning in Talmud*
- **Author(s)**: Simon Blatt, Uta Freiberg, Vladimir Shikhman
- **Copyright**: Copyright © 2024 Simon Blatt, Uta Freiberg, Vladimir Shikhman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09387 (`arXiv:2408.09387v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for any i.i.d. `Bernoulli(p)` birth process (`IsBirthProcess p ξ μ` with `0 < p < 1`) and any non-degenerate family planning target `(n, k) ≠ (0, 0)` (where `G(n, k, p) > 0` so the gender ratio `r(n, k, p) = B(n, k, p) / G(n, k, p)` has nonzero denominator):

1. **Beit Hillel and Beit Shammai rules (Section 1)**:
   - Exact series and closed-form expressions for expected family size `F_H(p) = (p^2 - p + 1) / (p - p^2)`, `F_S(p) = 2 / p`, expected girls `G_H(p) = (p^2 - p + 1) / p`, `G_S(p) = 2(1 - p) / p`, and expected boys `B_H(p) = (p^2 - p + 1) / (1 - p)`, `B_S(p) = 2`.
   - Equal-probability (`p = 1/2`) values `F_H(1/2) = 3`, `F_S(1/2) = 4`, `G_H(1/2) = B_H(1/2) = 3/2`, `G_S(1/2) = B_S(1/2) = 2`.
   - Golden ratio equivalence `F_H(p) = F_S(p) ↔ p = (-1 + √5) / 2` for `p ∈ (0, 1)`.
   - Constant gender ratios `r_H(p) = r_S(p) = p / (1 - p)`.
2. **Main theorem — gender ratio invariance (Section 2, Theorem 1)**:
   - **Section 2.1 (`InductionProof.lean`)**: Proof of `r(n, k, p) = p / (1 - p)` by mathematical induction on `(n, k)`, decomposing expectations at `T_{n,k}` into `{G_{T_{n,k}} ≥ k + 1}` and `{G_{T_{n,k}} = k}` with an independent post-`T_{n,k}` geometric waiting time.
   - **Section 2.2 (`MartingaleProof.lean`)**: Proof of `r(n, k, p) = p / (1 - p)` via Doob's optional-stopping theorem (Theorem 2, proved in `PaperLib.Probability.Martingale.OptionalStopping.BoundedIncrements`) applied to the bounded-increment martingale `X_m = B_m / p - G_m / (1 - p)` with `𝔼[T_{n,k}] < ∞`.
   - **Section 2.3 (`BruteForce.lean`)**: Brute-force series proof via the telescoping identity `(1 - p) S_2(n, k, p) = (n + k - 1)⋯n · p^(n - 1) + k S_1(k, n, 1 - p)` and symmetry `(1 - p) B(n, k, p) = p B(k, n, 1 - p)`, together with Remark 1's repeated-derivative rational formulas for `B(n, k, p)` and `G(n, k, p)`.
3. **Aggregate vs. within-family girl share (Section 3, `Discussion.lean`)**:
   - Aggregate girl share `g_S(p) = G_S(p) / F_S(p) = 1 - p` vs. expected within-family girl share `\bar{g}_S(p) = 1 - 2(p / (1 - p))(1 + (p / (1 - p)) ln p)`.
   - Evaluation `\bar{g}_S(1/2) = 2 ln 2 - 1 < 1/2 = g_S(1/2)` and strict inequality `\bar{g}_S(p) < g_S(p)` for all `p ∈ (0, 1)`.

Note: TikZ/PGFPlots curve plots in Figures 1 and 2 (`sn-article.tex`, lines 234–326) illustrate the closed-form functions `F_H, F_S, G_H, G_S` and are not separate mathematical claims.

## Module Map

- `Papers/arxiv_2408_09387.lean`: Root umbrella module importing all paper modules.
- `Papers/arxiv_2408_09387/Defs.lean`: Standing assumptions (`IsBirthProcess`), canonical product measure (`canonicalBirthMeasure`), running boy/girl counts, stopping time `T_{n,k}`, expectations, and Beit Hillel / Beit Shammai definitions.
- `Papers/arxiv_2408_09387/SpecialRules.lean`: Geometric/binomial series summability and exact stopping-time probability mass function `stoppingTimePmf`.
- `Papers/arxiv_2408_09387/Expectations.lean`: Almost-sure finiteness of `T_{n,k}`, Bochner integrability, infinite-series formulas for `F`, `B`, `G`, and gender-swap symmetry.
- `Papers/arxiv_2408_09387/BeitHillelShammai.lean`: Section 1 formulas, Golden ratio equivalence, and Section 1 display-series counterexamples.
- `Papers/arxiv_2408_09387/InductionProof.lean`: Section 2.1 induction proof of Theorem 1.
- `Papers/arxiv_2408_09387/MartingaleProof.lean`: Section 2.2 Doob optional-stopping proof of Theorem 1.
- `Papers/arxiv_2408_09387/BruteForce.lean`: Section 2.3 brute-force series proof of Theorem 1 and Remark 1 repeated-derivative formulas.
- `Papers/arxiv_2408_09387/Discussion.lean`: Section 3 aggregate vs. within-family girl share comparison.
- `PaperLib/Probability/Martingale/OptionalStopping/BoundedIncrements.lean`: Reusable library module proving Doob's optional-stopping theorem under bounded stopping time, bounded martingale, or bounded increments with integrable stopping time (Theorem 2).
