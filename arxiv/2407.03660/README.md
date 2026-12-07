# A Number Field Analogue of Ramanujan's Identity for $\zeta(2m + 1)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Diksha Rani Bansal and Bibekananda Maji, *"A number field analogue of Ramanujan's identity for $\zeta(2m + 1)$"* (`arXiv:2407.03660`, JMAA 2025).

## Formalization Notes

All items below refer strictly to compiled text in `main.tex` (`arXiv:2407.03660`).

### 1. Quadratic Fundamental Discriminant Specialization ($|D_{\mathbb{Q}(\sqrt{\pm m})}| = 4m$ vs. $m$)

- **Source location**: `main.tex` (`arXiv:2407.03660`):
  - Corollary 2.4 (lines 405–420 and proof lines 1120–1135)
  - Corollary 2.7 (lines 500–511)
  - Corollary 2.9 (lines 559–577 and proof lines 1187–1211)
  - Corollary 2.10 (lines 581–595 and proof lines 1213–1233)
  - Remark 4 (lines 608–622)
- **Note**: Each statement sets $D = 4m$ unconditionally for $\mathbb{Q}(\sqrt{m})$ ($m > 1$ squarefree) and $\mathbb{Q}(\sqrt{-m})$ ($m \ge 1$ squarefree). In fact, the absolute fundamental discriminant is $|D_{\mathbb{Q}(\sqrt{m})}| = m$ when $m \equiv 1 \pmod 4$ and $|D_{\mathbb{Q}(\sqrt{-m})}| = m$ when $m \equiv 3 \pmod 4$ (and $4m$ otherwise). Consequently, the factors $2\pi\sqrt{nz/m}$ in the Bessel kernel $K_0$, $m/(\pi^2 z)$ in $\mathfrak{R}_1(z)$, and $\pi^2 i z / m$ in $\mathfrak{R}_{-(2j-1)}(z), \mathfrak{R}_{-2j}(z)$ (as well as $2\pi\sqrt{n/m}$ and $m/(4\pi^2)$ at $z = i$) hold for $D = 4m$ (i.e., $m \not\equiv 1 \pmod 4$ in the real case and $m \not\equiv 3 \pmod 4$ in the imaginary case), whereas when $|D| = m$ they become $4\pi\sqrt{nz/m}$, $m/(4\pi^2 z)$, $4\pi^2 i z / m$, $4\pi\sqrt{n/m}$, and $m/(16\pi^2)$ (equivalently $m/(8\pi^2)$ after multiplying both sides by $2$, as in `cor_2_10_I_quadraticAlgebra_neg_of_mod_four_eq_three`, or rescaling $z \mapsto z/4$ in the upper-half-plane modular relations).
- **Compiling counterexamples** (proved under standard Lean axioms on canonical quadratic fields):
  - `Papers.arxiv_2407_03660.cor_2_4_false_quadraticAlgebra_five` (`TotallyReal.lean`): disproves literal Corollary 2.4 for every $k \ge 1$ on $\mathbb{Q}(\sqrt{5})$ (`QuadraticAlgebra ℚ 5 0`, where $|D| = 5 \ne 20$).
  - `Papers.arxiv_2407_03660.cor_2_7_false_quadraticAlgebra_five` (`TotallyReal.lean`): disproves literal Corollary 2.7 for every $k \ge 1$ on $\mathbb{Q}(\sqrt{5})$.
  - `Papers.arxiv_2407_03660.cor_2_9_false_discr_quadraticAlgebra_neg_three` (`ImaginaryFields.lean`): disproves literal Corollary 2.9 (even with the corrected first-derivative order in $\mathfrak{R}_0$) for every $k \ge 1$ on $\mathbb{Q}(\sqrt{-3})$ (`QuadraticAlgebra ℚ (-3) 0`, where $|D| = 3 \ne 12$).
  - `Papers.arxiv_2407_03660.cor_2_10_false_at_I_quadraticAlgebra_neg_three` and `Papers.arxiv_2407_03660.cor_2_10_false_modular_quadraticAlgebra_neg_three` (`ImaginaryFields.lean`): disprove both the $z = i$ evaluation and the modular relation of literal Corollary 2.10 on $\mathbb{Q}(\sqrt{-3})$.
  - `Papers.arxiv_2407_03660.remark_4_false_quadraticAlgebra_neg_three` (`ImaginaryFields.lean`): disproves literal Remark 4 for every $k \ge 2$ on $\mathbb{Q}(\sqrt{-3})$.
- **Amended statements**:
  - `QuadraticFields.lean`: `natAbs_discr_quadraticAlgebra_natCast`, `natAbs_discr_quadraticAlgebra_neg_natCast`, and their mod-4 congruence specializations.
  - `TotallyReal.lean`: `dedekindSteenSeries_pos_modular_relation_of_isTotallyReal_of_finrank_eq_two`, `cor_2_4_of_mod_four_ne_one`, `cor_2_4_of_mod_four_eq_one`, `cor_2_4_paper_series_eq_transformedSeriesPos_div_four`, `realQuadEisenstein_modular_relation`, `cor_2_7_of_mod_four_ne_one`, `cor_2_7_of_mod_four_eq_one`, and `realQuadEisensteinPaper_eq_realQuadEisenstein_div_four`.
  - `ImaginaryFields.lean`: `dedekindSteenSeries_pos_modular_relation_of_isTotallyComplex_of_finrank_eq_two`, `dedekindSteenSeries_pos_modular_relation_quadraticAlgebra_neg_of_mod_four_ne_three`, `dedekindSteenSeries_pos_modular_relation_quadraticAlgebra_neg_of_mod_four_eq_three`, `dedekindSteenSeries_neg_one_modular_relation_of_isTotallyComplex_of_finrank_eq_two`, `dedekindSteenSeries_neg_one_I_of_isTotallyComplex_of_finrank_eq_two`, `cor_2_10_modular_quadraticAlgebra_neg_of_mod_four_ne_three`, `cor_2_10_I_quadraticAlgebra_neg_of_mod_four_ne_three`, `cor_2_10_modular_quadraticAlgebra_neg_of_mod_four_eq_three`, `cor_2_10_I_quadraticAlgebra_neg_of_mod_four_eq_three`, `remark_4_I_of_isTotallyComplex_of_finrank_eq_two`, `remark_4_I_quadraticAlgebra_neg_of_mod_four_ne_three`, and `remark_4_I_quadraticAlgebra_neg_of_mod_four_eq_three`.

### 2. Derivative Order in $\mathfrak{R}_0(z)$ in Corollary 2.9

- **Source location**: `main.tex` (`arXiv:2407.03660`), Corollary 2.9 (lines 571 and 1199).
- **Note**: For an imaginary quadratic field ($r_2 = 1$), Theorem 2.8 gives
  $$\mathfrak{R}_0(z) = \frac{1}{1!}\lim_{s \to 0}\frac{\mathrm{d}}{\mathrm{d}s}\bigl(s^2 \Lambda_{\mathbb{F}, k}(s)(-i z)^{-s}\bigr),$$
  whereas lines 571 and 1199 write $\lim_{s \to 0}\frac{\mathrm{d}^2}{\mathrm{d}s^2}\bigl(s^2 \Lambda_{\mathbb{F}, k}(s)(-i z)^{-s}\bigr)$. Because $\Lambda_{\mathbb{F}, k}(s)$ has a double pole at $s = 0$, the extra derivative leaves a nonzero $(\log(-i z))^2$ term (even when $|D_F| = 4m$).
- **Compiling counterexample**: `Papers.arxiv_2407_03660.cor_2_9_false_deriv2_quadraticAlgebra_neg_one` (`ImaginaryFields.lean`) provides a counterexample to the literal second-derivative version of Corollary 2.9 on $\mathbb{Q}(i)$ (`QuadraticAlgebra ℚ (-1) 0`, where $|D_{\mathbb{Q}(i)}| = 4 \cdot 1$) for every $k \ge 1$ under standard Lean axioms.
- **Formalized statement**: `resTermZero_of_isTotallyComplex_of_finrank_eq_two` together with `dedekindSteenSeries_pos_modular_relation_of_isTotallyComplex_of_finrank_eq_two` and its congruence-class corollaries in `ImaginaryFields.lean`.

### 3. Standing Domain Clarifications

- In Corollary 2.4 and Corollary 2.7 (`main.tex` lines 406 and 501), $\mathbb{F} = \mathbb{Q}(\sqrt{m})$ is intended to be a *real quadratic field*, so $m > 1$ squarefree is required (excluding $m = 1$, for which $\mathbb{Q}(\sqrt{1}) = \mathbb{Q}$ has degree $1$). Similarly, Corollary 2.7 (`main.tex` line 503) writes $k \in \mathbb{N}$ following the paper's positive-integer convention ($k \ge 1$), matching Theorem 2.5 and Corollary 2.6. The Lean formalization states `[Fact (¬ IsSquare (m : ℚ))]` and `1 ≤ k` explicitly.

### 4. External Klingen–Siegel Axiom for Corollary 2.6 Rationality Companion

- All analytic identities, class-number evaluations (`dedekindSteenSeries_I_of_isTotallyReal_of_odd`, `dedekindSteenSeries_I_classNumber_of_isTotallyReal_of_odd`), and `glaisher_ramanujan_I_rat` (Remark 3) are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The rationality companion `Papers.arxiv_2407_03660.exists_rat_ne_zero_dedekindZetaC_one_sub_two_mul_of_isTotallyReal` (`TotallyReal.lean`) invokes the external Klingen–Siegel theorem axiom `NumberField.exists_rat_pos_dedekindZeta_two_mul` (from `PaperLib.NumberTheory.LFunctions.KlingenSiegel`) to deduce $\zeta_{\mathbb{F}}(1 - 2k) \in \mathbb{Q} \setminus \{0\}$ for totally real number fields.

### 5. Remark 5 Non-Zero Denominator Hypothesis

- In `ZeroCaseEta.lean`, Remark 5 (`main.tex`, Corollary 2.13) is formalized unconditionally in multiplicative form (`zetaZeroLeadCoeff_mul_kronecker_totallyReal`), while the divided form (`zetaZeroLeadCoeff_eq_div_totallyReal`) includes an explicit non-zero denominator hypothesis $r_1 \gamma + \log((2\pi)^{r_1} / D) \neq 0$.

## Source & Attribution

- **Title**: *A number field analogue of Ramanujan's identity for ζ(2m + 1)*
- **Author(s)**: Diksha Rani Bansal, Bibekananda Maji
- **Copyright**: Copyright © 2025 Diksha Rani Bansal, Bibekananda Maji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03660 (`arXiv:2407.03660v1`); DOI: https://doi.org/10.1016/j.jmaa.2025.129538; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered source**: All compiled definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks in `main.tex` (`arXiv:2407.03660`), modeled on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2407_03660`.
- **Discrepancies**: Compiled-source discrepancies in Corollaries 2.4, 2.7, 2.9, 2.10, and Remark 4 are amended in general and by congruence class modulo $4$, with compiling counterexamples documented in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| [`Papers/arxiv_2407_03660.lean`](Papers/arxiv_2407_03660/) | Root umbrella importing all eleven formalization modules |
| [`GeneralizedDivisor.lean`](Papers/arxiv_2407_03660/GeneralizedDivisor.lean) | Gupta–Pandit $\sigma_{K, \ell}(n)$, Dirichlet series, Grosswald series $F_\ell$, Ramanujan polynomial $R_{2k+1}$ |
| [`SteenSectorial.lean`](Papers/arxiv_2407_03660/SteenSectorial.lean) | Voronoï–Steen $V(z \mid a)$ and $V(z \mid \bar{0}_d)$, Stirling strip decay, sectorial holomorphy |
| [`SteenSeries.lean`](Papers/arxiv_2407_03660/SteenSeries.lean) | $V(z \mid 0) = e^{-z}$, Bessel $K_0$ bridge, Dedekind–Steen series $\mathfrak{F}_{K, \ell}(z)$, Mellin–Barnes representation |
| [`ContourShift.lean`](Papers/arxiv_2407_03660/ContourShift.lean) | Rectangular Cauchy residue contour shifts and iterated-derivative residue calculus |
| [`DedekindZetaTools.lean`](Papers/arxiv_2407_03660/DedekindZetaTools.lean) | $H_K$, $\gamma_K$, $C_K$, Lemma 3.1 ($\Omega_K$), zero orders, Lemma 3.2 ($\Lambda_{K, k}$), strip decay |
| [`MainTheorem.lean`](Papers/arxiv_2407_03660/MainTheorem.lean) | Residual terms $\mathfrak{R}_0, \mathfrak{R}_1, \mathfrak{R}_{-(2j-1)}, \mathfrak{R}_{-2j}, \mathfrak{R}$ and Theorem 2.1 (`k > 0` and `k < 0`) |
| [`ZeroCaseEta.lean`](Papers/arxiv_2407_03660/ZeroCaseEta.lean) | `k = 0` transformation (Theorem 2.12), totally real limit (Corollary 2.13, Remark 5), Dedekind $\eta$ (Corollary 2.14) |
| [`QuadraticFields.lean`](Papers/arxiv_2407_03660/QuadraticFields.lean) | Canonical `QuadraticAlgebra` real/imaginary quadratic fields, fundamental discriminants, $K_0$ comparisons |
| [`RationalRamanujan.lean`](Papers/arxiv_2407_03660/RationalRamanujan.lean) | Logarithmic polynomial degrees (Remark 1), Grosswald's identity, and Ramanujan's formula (Corollary 2.2) |
| [`TotallyReal.lean`](Papers/arxiv_2407_03660/TotallyReal.lean) | Theorem 2.3, Corollary 2.4, Theorem 2.5, Remark 2 (`E2`), Corollary 2.6, Remark 3, Corollary 2.7, $\mathbb{Q}(\sqrt{5})$ counterexamples, $\mathbb{Q}(\sqrt{2})$ witness |
| [`ImaginaryFields.lean`](Papers/arxiv_2407_03660/ImaginaryFields.lean) | Theorem 2.8, Corollaries 2.9–2.11, Remark 4, $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-3})$ counterexamples, $\mathbb{Q}(i)$ witness |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2407_03660
```
