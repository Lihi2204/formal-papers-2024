# An approach to Borwein integrals from the point of view of residue theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Cao Labora and Gonzalo Cao Labora, *"An approach to Borwein integrals from the point of view of residue theory"* (`arXiv:2407.15856v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Daniel Cao Labora and Gonzalo Cao Labora, *"An approach to Borwein integrals from the point of view of residue theory"* (`arXiv:2407.15856v1`).

### 1. Subsection 2.2: Orientation sign on the lower semicircular contour $\gamma_{\downarrow, R, \varepsilon}$

#### Source location and statement

* **Paper**: *An approach to Borwein integrals from the point of view of residue theory* (`arXiv:2407.15856v1`).
* **Location**: Section 2, Subsection 2.2 (*Calculation of Borwein integrals in terms of residues*, pp. 3–4).
* **Printed statement**: For $a \in \mathbb{R}^+$ and $t \in [0, \pi]$, the paper defines the upper semicircle $\mu_{\uparrow, a}(t) = a e^{it}$ (going from $a$ to $-a$) and the lower semicircle $\mu_{\downarrow, a}(t) = -a e^{it}$ (going from $-a$ to $a$), defines the lower closed contour $\gamma_{\downarrow, R, \varepsilon} := [-R, -\varepsilon] \cup \mu_{\downarrow, \varepsilon} \cup [\varepsilon, R] \cup \mu_{\downarrow, R}$, and writes
  $$\int_{[-R, -\varepsilon]} g_2(z)\,dz + \int_{\mu_{\downarrow, \varepsilon}} g_2(z)\,dz + \int_{[\varepsilon, R]} g_2(z)\,dz + \int_{\mu_{\downarrow, R}} g_2(z)\,dz = 0$$
  (with a further misprint $\mu_{\uparrow, R}$ in place of $\mu_{\downarrow, R}$ in the displayed second equation on p. 3), and then sums the two contour equations to obtain
  $$\int_{[-R, -\varepsilon]} g(z)\,dz + \int_{\mu_{\downarrow, \varepsilon}} g(z)\,dz + \int_{[\varepsilon, R]} g(z)\,dz + \int_{\mu_{\uparrow, R}} g_1(z)\,dz + \int_{\mu_{\downarrow, R}} g_2(z)\,dz = 2\pi i\,\mathrm{Res}(g_1, 0).$$

#### Note

For $t \in [0, \pi]$, $\mu_{\downarrow, a}(t) = -a e^{it}$ begins at $\mu_{\downarrow, a}(0) = -a$ and ends at $\mu_{\downarrow, a}(\pi) = +a$. Thus $\mu_{\downarrow, \varepsilon}$ traverses the lower semicircle from $-\varepsilon$ to $+\varepsilon$ (connecting $[-R, -\varepsilon]$ to $[\varepsilon, R]$), whereas $\mu_{\downarrow, R}$ also traverses from $-R$ to $+R$ rather than closing the path back from $+R$ to $-R$. Consequently, closing $\gamma_{\downarrow, R, \varepsilon}$ requires traversing $\mu_{\downarrow, R}$ with reversed orientation $-\mu_{\downarrow, R}$, which negates $\int_{\mu_{\downarrow, R}} g_2(z)\,dz$. Since $\lim_{R \to \infty} \int_{\mu_{\downarrow, R}} g_2(z)\,dz = 0$, the final limiting identity $\int_{-\infty}^{\infty} g(x)\,dx = 2\pi i\,\mathrm{Res}(g_1, 0)$ is unaffected.

#### Counterexample and amended statement

Take the paper's canonical integrand $g(z) = \mathrm{sinc}(z) = \frac{e^{iz} - e^{-iz}}{2iz}$ with $g_1(z) = \frac{e^{iz}}{2iz}$ and $g_2(z) = -\frac{e^{-iz}}{2iz}$, and radii $R = \frac{1}{4}$, $\varepsilon = \frac{1}{8}$. Then $g$ is entire, $g_1 + g_2 = g$ on $\mathbb{C} \setminus \{0\}$, $g_1$ and $g_2$ are holomorphic on $\mathbb{C} \setminus \{0\}$, and $\lim_{R \to \infty} \int_{\mu_{\downarrow, R}} g_2(z)\,dz = 0$. The closed contour integral vanishes:
$$\int_{[-1/4, -1/8]} g_2(z)\,dz + \int_{\mu_{\downarrow, 1/8}} g_2(z)\,dz + \int_{[1/8, 1/4]} g_2(z)\,dz - \int_{\mu_{\downarrow, 1/4}} g_2(z)\,dz = 0,$$
so adding $+2\int_{\mu_{\downarrow, 1/4}} g_2(z)\,dz$ shows that the unreversed sum in the paper equals $2\int_{\mu_{\downarrow, 1/4}} g_2(z)\,dz$, whose real part satisfies
$$\mathrm{Re}\!\left(\int_{[-1/4, -1/8]} g_2(z)\,dz + \int_{\mu_{\downarrow, 1/8}} g_2(z)\,dz + \int_{[1/8, 1/4]} g_2(z)\,dz + \int_{\mu_{\downarrow, 1/4}} g_2(z)\,dz\right) \le -\frac{\pi}{2} < 0.$$

The sharp corrected identity for any $0 < \varepsilon < R$ is
$$\int_{[-R, -\varepsilon]} g(z)\,dz + \int_{\mu_{\downarrow, \varepsilon}} g(z)\,dz + \int_{[\varepsilon, R]} g(z)\,dz + \int_{\mu_{\uparrow, R}} g_1(z)\,dz - \int_{\mu_{\downarrow, R}} g_2(z)\,dz = 2\pi i\,\mathrm{Res}(g_1, 0).$$

* **Formal counterexample**: `Papers.arxiv_2407_15856.section2_2_lower_contour_sign_counterexample` in [`ContourResidue.lean`](Papers/arxiv_2407_15856/ContourResidue.lean).
* **Formal amended statements**: `Papers.arxiv_2407_15856.indentedLowerContourIntegral_eq_zero`, `Papers.arxiv_2407_15856.indentedContour_split_eq_residue`, and `Papers.arxiv_2407_15856.integral_eq_two_pi_I_mul_residue` in [`ContourResidue.lean`](Papers/arxiv_2407_15856/ContourResidue.lean).

## Source & Attribution

- **Title**: *An approach to Borwein integrals from the point of view of residue theory*
- **Author(s)**: Daniel Cao Labora, Gonzalo Cao Labora
- **Copyright**: Copyright © 2024 Daniel Cao Labora, Gonzalo Cao Labora (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15856 (`arXiv:2407.15856v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, remarks, and examples across Sections 1–3 of `arXiv:2407.15856v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, custom axioms, or external megatheorems. All paper-local definitions and theorems live inside `namespace Papers.arxiv_2407_15856` and build directly on reusable complex/real `sinc` and general Borwein sinc-product infrastructure in [`PaperLib.Analysis.SpecialFunctions.ComplexSinc`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/ComplexSinc.lean), [`PaperLib.Analysis.SpecialFunctions.Sinc`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Sinc.lean), and [`PaperLib.Analysis.SpecialFunctions.BorweinIntegral`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/BorweinIntegral.lean). One orientation sign discrepancy in Subsection 2.2 (which vanishes in the $R \to \infty$ limit) is documented and formalized in `## Formalization Notes`.

## Module Map & Source Correspondence

| Source Section | Mathematical Content | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §1, §§2.1–2.3 | Exponential representation of `Complex.sinc`, indented semicircular contours, contour-residue integral formula, higher-order pole residue (`\eqref{eq:Res}`) | [`ContourResidue.lean`](Papers/arxiv_2407_15856/ContourResidue.lean) | `complexSinc_eq_exp_div`, `indentedUpperContourIntegral_eq_residue`, `indentedLowerContourIntegral_eq_zero`, `integral_eq_two_pi_I_mul_residue`, `doubleFactorial_odd_eq_prod`, `residue_oddDoubleFactorial_exp_mul_zpow_zero`, `section2_2_lower_contour_sign_counterexample` |
| §§2.4–2.5 | Residue & multinomial sums (`\eqref{eq:In1}`, `\eqref{eq:In2}`, `\eqref{eq:S}`, `\eqref{eq:S2}`, `\eqref{eq:symmetrization_equality}`), classical Borwein theorem ($I_n = \pi$ for $1 \le n \le 7$), `\eqref{pi8}`, exact rational formula & breakdown at $n = 8$ | [`ClassicalBorwein.lean`](Papers/arxiv_2407_15856/ClassicalBorwein.lean) | `classicalBorweinIntegrand`, `classicalBorweinIntegral_eq_In1`, `classicalBorweinIntegral_eq_In2`, `mathcalS_eq`, `classicalBorwein_improper_le_seven`, `classicalBorwein_le_seven`, `pi8_identity`, `classicalBorweinIntegral_eight`, `classicalBorweinIntegral_eight_lt_pi` |
| §3.1 | Arbitrary non-increasing frequencies (Theorem 3.1 `\label{th:generic_freq}`): plateau $I_n = \pi / a_0$ for $n \le N$, both exact breakdown expressions and $I_{N+1} \neq \pi / a_0$ | [`GenericFrequencies.lean`](Papers/arxiv_2407_15856/GenericFrequencies.lean) | `tendsto_integral_prod_sinc_of_le`, `integral_prod_sinc_eq_of_le`, `integral_prod_sinc_succ_eq_div`, `integral_prod_sinc_succ_eq`, `integral_prod_sinc_succ_lt`, `integral_prod_sinc_succ_ne`, `generic_frequencies_borwein` |
| §3.2 | Three dominant frequencies (Theorem 3.2 `\label{th:three_dominant}`): sign equivalence `\eqref{eq:signs}`, inclusion-exclusion `\eqref{eq:Sdec}`, Remarks 1–3 ($a_0 = a_1$, $n = 3$, infinite product via Dominated Convergence), Examples 3.6 & 3.7 | [`ThreeDominantFrequencies.lean`](Papers/arxiv_2407_15856/ThreeDominantFrequencies.lean) | `borweinFreq_pos_iff_two_of_three`, `sum_pos_borweinFreq_eq_incl_excl`, `three_dominant_frequencies_borwein`, `three_dominant_remark_eq_fst`, `three_dominant_remark_three`, `integral_tprod_sinc_three_dominant`, `three_dominant_example_unit_head`, `three_dominant_example_inv_factorial` |
