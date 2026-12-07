# Continued-Fraction Characterization of $\xi$-Stieltjes Moment Sequences (`arXiv:2404.12131v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alan D. Sokal and James Walrad, *"Continued-fraction characterization of Stieltjes moment sequences with support in $[\xi, \infty)$"* (`arXiv:2404.12131v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatic pillars.

## Source & Attribution

- **Title**: *Continued-fraction characterization of Stieltjes moment sequences with support in $[\xi, \infty)$*
- **Author(s)**: Alan D. Sokal, James Walrad
- **Copyright**: Copyright © 2024 Alan D. Sokal, James Walrad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12131 (`arXiv:2404.12131v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All theorems, definitions, remarks, and examples in `main.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including:

1. **Theorem 1 (Wall 1940)**: three-way equivalence `(a) ↔ (b) ↔ (c)` characterizing Stieltjes moment sequences supported in $[0, \xi]$ ($\xi \ge 0$), uniqueness of the representing measure, and the Footnote 2 dominance proof (`c → a`).
2. **Contraction & $\xi$-Binomial Transform**: even S-to-J contraction, the $\xi$-binomial shift on J-fractions, the inductive bijection $\boldsymbol{\alpha} \leftrightarrow \mathbf{g}$, and the monotone-domination parameter induction.
3. **Theorem 2**: three-way equivalence `(a) ↔ (b) ↔ (c)` characterizing $\xi$-Stieltjes moment sequences ($\xi \ge 0$), plus the post-Theorem 2 necessity $\alpha_{2k-1} \ge \xi$.
4. **Remark 1 (Catalan numbers)**: both the measure-theoretic proof via the semicircle pushforward $(2\pi)^{-1} x^{-1/2}(4-x)^{1/2}\,dx$ on $[0, 4]$ and uniqueness, and the algebraic proof via Theorem 2 showing $g_{2k} \ge k$, demonstrating that $\alpha_i \ge \xi$ for all $i$ is insufficient.
5. **Remark 2 (Admissible set $I(\mathbf{a})$)**: proof that $I(\mathbf{a}) = [0, g_0^{\max}]$ for $\xi > 0$ with $g_0^{\max} \le \alpha_1/\xi - 1$, arbitrary $g_0^{\max} \ge g_0$ realization, and the explicit two-point example $a_n = (1 + 2^n)/2$ (and arbitrary $\xi > 0$ rescalings) with $g_0^{\max} = 0$. Two minor statement discrepancies in Remark 2 are documented, counterexampled, and repaired in [Formalization Notes](#formalization-notes).
6. **Remark 3 (S-indeterminacy and maximal spectral gap)**: proof under standard Lean axioms that any S-indeterminate Stieltjes moment sequence is H-indeterminate and $\xi$-Stieltjes for some $\xi > 0$, attains a finite maximal spectral gap $\xi^* > 0$ with a unique representing measure supported on $[\xi^*, \infty)$ having $\inf \mathrm{supp}\,\mu^* = \xi^*$, and instantiation on Stieltjes's log-normal example $a_n = q^{-n(n-1)/2}$ for every $q \in (0, 1)$ (as well as the base specialization $q = e^{-1}$). (Instead of invoking Berg–Valent's Nevanlinna parametrization externally, the maximal-gap theorem is derived constructively from elementary continued-fraction positivity, Gronwall stability, and Stieltjes determinacy.)

## Module Inventory

### Paper Modules (`Papers.arxiv_2404_12131`)

- [`Papers/arxiv_2404_12131/Defs.lean`](Papers/arxiv_2404_12131/Defs.lean) — `RepresentsXiStieltjesMoment`, `IsXiStieltjesMomentSeq`, translation equivalences under `PowerSeries.xiBinomSeq`, `wallAlphaCoeff`, `sokalWalradAlphaCoeff`, `sokalWalradGSeq`, `admissibleG0Set`, `literalAdmissibleG0Set`, and `mem_admissibleG0Set_iff_prefix_eq`.
- [`Papers/arxiv_2404_12131/Wall.lean`](Papers/arxiv_2404_12131/Wall.lean) — Theorem 1 (`wall_a_iff_b`, `wall_b_iff_c`, `wall_a_iff_c`, `wall_tfae`, `wall_a_iff_b_support`, `wall_tfae_support`, `unique_representing_measure_Icc`, `unique_representing_measure_support_Icc`, dominance `wall_c_implies_a`).
- [`Papers/arxiv_2404_12131/MainTheorem.lean`](Papers/arxiv_2404_12131/MainTheorem.lean) — `sFraction_contraction_jFraction`, `xiBinomTransform_jFraction`, `gToAlpha`, `sokalWalradGSeq_gToAlpha`, `gToAlpha_sokalWalradGSeq`, `xiBinomTransform_sFraction_eq_sokalWalrad`, `exists_sokalWalradG_of_mem_Icc`, and Theorem 2 (`main_theorem_a_iff_b`, `main_theorem_b_iff_c`, `main_theorem_a_iff_c`, `main_theorem_tfae`).
- [`Papers/arxiv_2404_12131/CatalanRemark.lean`](Papers/arxiv_2404_12131/CatalanRemark.lean) — post-Theorem 2 necessity (`sokalWalradAlphaCoeff_even_ge`, `exists_sFraction_even_ge_of_isXiStieltjesMomentSeq`, `standard_sFraction_even_ge_of_ne_zero`, `standard_sFraction_even_ge_of_pos`) and Remark 1 (`catalanSeq`, `mk_catalanSeq_eq_sFraction_one`, `catalanMeasure`, `catalanMeasure_eq_map_semicircle`, `representsStieltjesMoment_catalanMeasure`, `unique_representing_measure_catalan`, `not_isXiStieltjesMomentSeq_catalan`, `catalan_g_even_ge_nat`, `not_isXiStieltjesMomentSeq_catalan_algebraic`, `odd_alpha_ge_not_sufficient`).
- [`Papers/arxiv_2404_12131/AdmissibleAndGap.lean`](Papers/arxiv_2404_12131/AdmissibleAndGap.lean) — Remark 2 (`zero_mem_admissibleG0Set`, `admissibleG0Set_zero_eq_empty`, `admissibleG0Set_le_bound`, `admissibleG0Set_eq_Icc`, `exists_sSup_admissibleG0Set_ge_arbitrary`, `twoPointSeq`, `twoPointScaledSeq`, `admissibleG0Set_twoPointAlpha_eq_singleton_zero`, `admissibleG0Set_twoPointScaledAlpha_eq_singleton_zero`, plus discrepancy witnesses `literalAdmissibleG0Set_twoPointAlpha_eq_empty` and `twoPointSeq_g3_paper_formula_ne`) and Remark 3 (`exists_xiStieltjes_of_sIndeterminate`, `maximal_spectral_gap_of_sIndeterminate`, `stieltjesWigertSeq`, `stieltjesWigertSeq_sIndeterminate`, `exists_maximal_spectral_gap_stieltjesWigert`, `stieltjesWigertBaseSeq`, `stieltjesWigertBaseSeq_sIndeterminate`, `exists_maximal_spectral_gap_stieltjesWigertBase`).

### Supporting Shared `PaperLib` Modules

- [`PaperLib/RingTheory/PowerSeries/BinomialJFraction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/PowerSeries/BinomialJFraction.lean) — even S-to-J contraction, generalized $\xi$-binomial transforms on formal power series and J-fractions, standard S-fraction uniqueness, coefficient monotonicity, and Wall's S-fraction difference identity.
- [`PaperLib/Probability/Moments/StieltjesContinuedFraction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/StieltjesContinuedFraction.lean) — Stieltjes (1894) S-fraction characterization and uniqueness theorem.
- [`PaperLib/Probability/Moments/MarkovStieltjesInequalities.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/MarkovStieltjesInequalities.lean) — Markov–Stieltjes bounds via S-fraction convergents.
- [`PaperLib/Probability/Moments/StieltjesDeterminacyExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/StieltjesDeterminacyExt.lean) — Stieltjes determinacy criterion (`eq_of_representsStieltjesMoment_of_not_summable`) and Rayleigh-quotient summability under indeterminacy.
- [`PaperLib/Probability/Moments/StieltjesSpectralGap.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/StieltjesSpectralGap.lean) — positive spectral gap and maximal-gap existence/uniqueness under S-indeterminacy (`existsUnique_maximal_gap_of_stieltjes_indeterminate`).
- [`PaperLib/Probability/Moments/WallContinuedFraction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/WallContinuedFraction.lean) — Wall's (1940) Hausdorff and $[0, \xi]$ moment characterizations.

## Formalization Notes

Reference source: Alan D. Sokal and James Walrad, *"Continued-fraction characterization of Stieltjes moment sequences with support in $[\xi, \infty)$"*, `arXiv:2404.12131v1` (`main.tex`).

Two minor statement discrepancies in Remark 2 of `main.tex` were identified, counterexampled under standard Lean axioms, and repaired so that all conclusions of the paper hold in full.

---

### 1. Admissible Set $I(\mathbf{a})$ for Terminating Standard S-Fractions (Remark 2, `main.tex:1057-1060`)

- **Compiled statement**: Remark 2 fixes $\xi > 0$, a $\xi$-Stieltjes moment sequence $\mathbf{a}$ with standard nonnegative S-fraction coefficients $\boldsymbol{\alpha} = (\alpha_i)_{i \ge 1}$ (implicitly assuming $a_0 = c \neq 0$ per the standard-S-fraction uniqueness condition in `main.tex:586`), and defines $I(\mathbf{a})$ literally as the set of $g_0 \ge 0$ for which there exist $g_1, g_2, \ldots \ge 0$ *reproducing the given coefficients $\boldsymbol{\alpha}$ via (3a,b)*, asserting $0 \in I(\mathbf{a})$ and $I(\mathbf{a}) = [0, g_0^{\max}]$.
- **Discrepancy**: Whenever the standard S-fraction terminates at an even or odd index (e.g., the paper's own two-point example $a_n = \frac{1}{2}(1 + 2^n)$ at $\xi = 1$ in `main.tex:1076-1088`, where $\alpha_1 = 3/2$, $\alpha_2 = 1/6$, $\alpha_3 = 4/3$, and $\alpha_i = 0$ for $i \ge 4$), any nonnegative sequence $(g_j)_{j \ge 0}$ produces odd-indexed Theorem 2 parameters $\xi(1 + g_{2k-2}) + g_{2k-1} \ge \xi > 0$, which cannot vanish at $i = 5$ (0-based index $4$). Under the literal pointwise definition (`Papers.arxiv_2404_12131.literalAdmissibleG0Set`), $I(\mathbf{a})$ is therefore empty. (Additionally, if $a_0 = 0$ and $\boldsymbol{\alpha} = \mathbf{0}$, `admissibleG0Set ξ 0 = ∅` as witnessed by `admissibleG0Set_zero_eq_empty`, confirming that $a_0 \neq 0$ from `main.tex:586` is required.)
- **Counterexample & non-vacuity (standard Lean axioms)**:
  - Non-vacuity of the Remark 2 hypotheses: `Papers.arxiv_2404_12131.isXiStieltjesMomentSeq_twoPointSeq`, `Papers.arxiv_2404_12131.isStandardSFrac_twoPointAlpha`, `Papers.arxiv_2404_12131.mk_twoPointSeq_eq_sFraction` in `Papers/arxiv_2404_12131/AdmissibleAndGap.lean`.
  - Disproof of literal pointwise membership: `Papers.arxiv_2404_12131.literalAdmissibleG0Set_twoPointAlpha_eq_empty` (`literalAdmissibleG0Set 1 twoPointAlpha = ∅`) and `Papers.arxiv_2404_12131.zero_not_mem_literalAdmissibleG0Set_twoPointAlpha` (`0 ∉ literalAdmissibleG0Set 1 twoPointAlpha`).
- **Repair**: Defining `Papers.arxiv_2404_12131.admissibleG0Set` via equality of S-fractions `PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g) = PowerSeries.sFraction α` (equivalently `PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff ξ g) = α`, proved in `mem_admissibleG0Set_iff_toStandardSFrac`, or pointwise equality on the entire nonzero prefix before the first zero of $\boldsymbol{\alpha}$ together with matching that first zero if $\boldsymbol{\alpha}$ terminates, proved in `mem_admissibleG0Set_iff_prefix_eq`). Both definitions coincide whenever $\alpha_i > 0$ for all $i$ (`literalAdmissibleG0Set_eq_admissibleG0Set_of_pos`), and under the repaired definition `0 ∈ admissibleG0Set ξ α` and `admissibleG0Set ξ α = Set.Icc 0 (sSup (admissibleG0Set ξ α))` hold unconditionally for $a_0 \neq 0$ (`zero_mem_admissibleG0Set`, `admissibleG0Set_eq_Icc`), with `admissibleG0Set 1 twoPointAlpha = {0}` (`admissibleG0Set_twoPointAlpha_eq_singleton_zero`).

---

### 2. Explicit Formula for $g_3$ in the Two-Point Example (Remark 2, `main.tex:1094`)

- **Compiled statement**: For $a_n = \frac{1}{2}(1 + 2^n)$ at $\xi = 1$ ($\alpha_1 = 3/2$, $\alpha_2 = 1/6$, $\alpha_3 = 4/3$), equation `(22c)` (`main.tex:1094`) displays
  $$g_3 \;=\; -\frac{g_0}{3(1 - 2g_0)}.$$
- **Discrepancy**: Substituting $g_2 = \frac{1 + g_0}{3(1 - 2g_0)}$ into $\alpha_3 = 1(1 + g_2) + g_3 = 4/3$ gives
  $$g_3 \;=\; \frac{1}{3} - \frac{1 + g_0}{3(1 - 2g_0)} \;=\; \frac{-3g_0}{3(1 - 2g_0)} \;=\; -\frac{g_0}{1 - 2g_0},$$
  without the factor of $3$ in the denominator.
- **Counterexample & repair (standard Lean axioms)**:
  - Counterexample witness at $g_0 = 1/4$: `Papers.arxiv_2404_12131.twoPointSeq_g3_paper_formula_ne` shows that the source's expression gives $1(1 + g_2) + g_3^{\mathrm{paper}} = 5/3 \neq 4/3$, whereas the sharp formula gives $1(1 + g_2) + g_3^{\mathrm{sharp}} = 4/3$.
  - Repair & preserved conclusion: `Papers.arxiv_2404_12131.twoPointSeq_g_formulas` proves $g_3 = -g_0 / (1 - 2g_0)$ together with the downstream deduction that $g_0, g_1, g_2, g_3 \ge 0$ forces $g_0 = 0$ (`admissibleG0Set_twoPointAlpha_eq_singleton_zero`, `admissibleG0Set_twoPointScaledAlpha_eq_singleton_zero`).
