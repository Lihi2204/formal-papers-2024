# Translation-Based Completeness on Compact Intervals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author**: Lukas Liehr
* **Title**: *Translation-based completeness on compact intervals*
* **Source**: `arXiv:2409.17563v1` (submitted 2024-09-26; published in *Journal of Approximation Theory* **305** (2025), 106104, DOI `10.1016/j.jat.2024.106104`)
* **Umbrella module**: `Papers/arxiv_2409_17563.lean` (`Papers.arxiv_2409_17563`)

## Formalization Notes

Source: Lukas Liehr, *Translation-based completeness on compact intervals*, `arXiv:2409.17563v1` (`main.tex`).

### 1. Vacuity at $f = 0$ in Theorem 1.2

* **Source location**: `main.tex`, Section 1, Theorem 1.2 (`\label{thm:2}`, lines 120–127) and Section 3, Proof of Theorem 1.2 (line 376), in `arXiv:2409.17563v1`.
* **Note**: Theorem 1.2 states that for $a, b \in \mathbb{R}$ with $a \neq 0$, a compact interval $I \subseteq \mathbb{R}$, $X \in \{ C(I), L^p(I) \}$ ($p \in [1, \infty)$), and any $f \in C(\mathbb{R})$ with super-exponential decay, the following three statements are equivalent:
  1. $\mathcal{T}(f, a\mathbb{Z} + b)$ is complete in $X$;
  2. there exists $F \in \mathrm{span}(\mathcal{T}(f, a\mathbb{Z} + b))$ such that $\mathcal{T}(F, a\mathbb{Z})$ is complete in $X$;
  3. for every $F \in \mathrm{span}(\mathcal{T}(f, a\mathbb{Z} + b)) \setminus \{0\}$, $\mathcal{T}(F, a\mathbb{Z})$ is complete in $X$.

  Unlike Theorem 1.1 ("nonzero polynomial"), Lemma 2.1 ($\mathcal{O}(\mathbb{D}) \setminus \{0\}$), Lemma 2.3 ($L^1(\mathbb{R}) \setminus \{0\}$), and condition (3) itself, the hypothesis of Theorem 1.2 does not explicitly exclude $f = 0$, while line 376 notes that `(3) ⟹ (2)` is immediate. When $f = 0$, $f$ belongs to $C(\mathbb{R})$ and satisfies $\lim_{|x| \to \infty} f(x) e^{\gamma |x|} = 0$ for every $\gamma \in \mathbb{R}$, and $\mathrm{span}(\mathcal{T}(0, a\mathbb{Z} + b)) = \{0\}$. Consequently, $\mathrm{span}(\mathcal{T}(0, a\mathbb{Z} + b)) \setminus \{0\} = \emptyset$, so condition (3) holds vacuously, whereas on any non-degenerate compact interval $I = [\alpha, \beta]$ ($\alpha < \beta$, e.g. $[0, 1]$ with $a = 1, b = 0$), conditions (1) and (2) fail because the closed span of $\{0\}$ in $X$ is $\{0\} \neq X$.
* **Lean counterexamples**:
  * `TranslateCompleteness.counterexample_zero_arithProg_continuous` (`Papers/arxiv_2409_17563/ArithmeticProgression.lean`): verifies on $I = [0, 1]$, $a = 1 \neq 0$, $b = 0$, and $f = 0$ in $C([0, 1], \mathbb{C})$ that $f$ is continuous with super-exponential decay and satisfies (3), while both (1) and (2) fail.
  * `TranslateCompleteness.counterexample_zero_arithProg_lp` (`Papers/arxiv_2409_17563/ArithmeticProgression.lean`): establishes the same separation in $L^p([0, 1])$ for every $p \ge 1$.
* **Amended statements**:
  * Unconditional forms (valid for all continuous $f$, including $f = 0$): `TranslateCompleteness.isCompleteInContinuous_arithProg_iff_exists_mem_span` and `TranslateCompleteness.isCompleteInLp_arithProg_iff_exists_mem_span` prove `(1) ⟺ (2)`, and `TranslateCompleteness.isCompleteInContinuous_arithProg_of_mem_span_ne_zero` and `TranslateCompleteness.isCompleteInLp_arithProg_of_mem_span_ne_zero` prove `(1) ⟹ (3)`.
  * Full three-way equivalence under $f \neq 0$: `TranslateCompleteness.arithProg_completeness_continuous_tfae` and `TranslateCompleteness.arithProg_completeness_lp_tfae` prove the equivalence of (1), (2), and (3) whenever $f \neq 0$.

## Source & Attribution

- **Title**: *Translation-based completeness on compact intervals*
- **Author(s)**: Lukas Liehr
- **Copyright**: Copyright © 2024 Lukas Liehr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17563 (`arXiv:2409.17563v1`); DOI: https://doi.org/10.1016/j.jat.2024.106104; J. Approx. Theory 305 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of `arXiv:2409.17563v1` under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). No external `megatheorem` axioms or unproven conjecture hypotheses are used:

1. **Müntz–Zalik completeness for polynomial–Gaussian translates**: For any nonzero polynomial $q \in \mathbb{C}[X]$, Gaussian $\varphi(t) = e^{-ct^2}$ ($c > 0$), non-degenerate compact interval $I = [\alpha, \beta] \subseteq \mathbb{R}$ ($\alpha < \beta$), and sequence of distinct real numbers $\Lambda \subseteq \mathbb{R}$ (as well as any arbitrary subset $\Lambda \subseteq \mathbb{R}$), the translate system $\mathcal{T}(q\varphi, \Lambda) = \{ (q\varphi)(\cdot - \lambda) : \lambda \in \Lambda \}$ has dense complex linear span in $C(I, \mathbb{C})$ — and equivalently in $L^p(I)$ for any $p \in [1, \infty)$ — if and only if $\sum_{\lambda \in \Lambda \setminus \{0\}} |\lambda|^{-1} = \infty$.
2. **Completeness of shift combinations along arithmetic progressions**: For $a, b \in \mathbb{R}$ with $a \neq 0$, a compact interval $I = [\alpha, \beta]$, $X \in \{ C(I, \mathbb{C}), L^p(I) \}$ ($p \in [1, \infty)$), and a continuous generator $f : \mathbb{R} \to \mathbb{C}$ with super-exponential decay $\lim_{|x| \to \infty} f(x) e^{\gamma |x|} = 0$ ($\forall \gamma \in \mathbb{R}$), the equivalence `(1) ⟺ (2)` and implication `(1) ⟹ (3)` hold unconditionally, and under $f \neq 0$ all three conditions — completeness of $\mathcal{T}(f, a\mathbb{Z} + b)$ in $X$, completeness of $\mathcal{T}(F, a\mathbb{Z})$ for some $F \in \mathrm{span}(\mathcal{T}(f, a\mathbb{Z} + b))$, and completeness of $\mathcal{T}(F, a\mathbb{Z})$ for every $F \in \mathrm{span}(\mathcal{T}(f, a\mathbb{Z} + b)) \setminus \{0\}$ — are equivalent (see `## Formalization Notes` for the vacuity edge case $f = 0$).
3. **Auxiliary complex-analytic and harmonic-analytic pillars (Section 2)**:
   * **Blaschke zero-summability condition**: Derived from Jensen's formula on concentric subdisks of $\mathbb{D} = \{ z \in \mathbb{C} : |z| < 1 \}$.
   * **Luxemburg–Korevaar theorem**: Constructed via finite box-spline differential convolutions, Schwartz bump regularization, and Fourier inversion on $\mathbb{R}$.
   * **Non-mean-periodicity of continuous integrable functions**: Proved via Fubini's theorem, Fourier uniqueness on $L^1(\mathbb{R}) \cap C(\mathbb{R})$, analytic continuation of compactly supported Fourier–Stieltjes transforms, and Weierstrass polynomial approximation.

## Section-to-Module Mapping

| Paper section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (definitions) & Section 2 `\label{eq:phi}` | `Defs.lean` | `translate`, `translateSet`, `arithProg`, `IsUniformlyDiscrete`, `IsCompleteInContinuous`, `IsCompleteInLp`, `IsCompleteInContinuous.isCompleteInLp`, `HasSuperExpDecay`, `gaussian`, `polyGaussian`, `rightHalfPlane`, `cayleyPhi`, `cayleyPhiInv` |
| Section 2, Lemma 2.1 | `BlaschkeCondition.lean` | `summable_analyticOrderNatAt_mul_one_sub_norm`, `summable_one_sub_norm_of_zero_seq`, `summable_one_sub_norm_of_injective_zeros`, `eqOn_zero_ball_of_not_summable_one_sub_norm` |
| Section 2, Theorem 2.2 | `LuxemburgKorevaar.lean` | `intervalFourierLaplace`, `differentiable_intervalFourierLaplace`, `iteratedDeriv_intervalFourierLaplace`, `exists_contDiff_tsupport_subset_Icc_fourierLaplace_zeros`, `exists_contDiff_tsupport_subset_Icc_iteratedDeriv_eq_zero` |
| Section 1 (mean-periodicity) & Section 2, Lemma 2.3 | `MeasureConvolution.lean` | `complexMeasureConv`, `IsMeanPeriodic`, `eq_zero_of_complexMeasureConv_eq_zero`, `not_isMeanPeriodic_of_integrable`, `topologicalClosure_eq_top_iff_forall_complexMeasure`, `pushforwardIccMeasure` |
| Section 1, Theorem 1.1 & Section 2 proof | `GaussianCompleteness.lean` | `polyGaussian_completeness_continuous_iff`, `polyGaussian_completeness_lp_iff`, `polyGaussian_completeness_continuous_set_iff`, `polyGaussian_completeness_lp_set_iff`, `isCompleteInContinuous_polyGaussian_arithProg`, `isCompleteInLp_polyGaussian_arithProg` |
| Section 3, Lemmas 3.1–3.2 | `ShiftPolynomials.lean` | `shiftPoly`, `exists_shift_mvPolynomials`, `exists_pow_bound_eval_shiftPoly`, `eventually_bddAbove_norm_translate_image`, `hasSuperExpDecay_sSup_norm_translate`, `tendsto_pow_mul_sSup_norm_translate_nat` |
| Section 1, Theorem 1.2 & Section 3 proof | `ArithmeticProgression.lean` | `exists_normalized_generator_span_eq`, `topologicalClosure_span_translateContinuousSet_arithProg_eq`, `topologicalClosure_span_translateLpSet_arithProg_eq`, `isCompleteInContinuous_arithProg_of_mem_span_ne_zero`, `isCompleteInContinuous_arithProg_iff_exists_mem_span`, `arithProg_completeness_continuous_tfae`, `arithProg_completeness_lp_tfae`, `counterexample_zero_arithProg_continuous`, `counterexample_zero_arithProg_lp` |
| Synthesis of Theorems 1.1 & 1.2 | `GaussianShiftSpan.lean` | `isCompleteInContinuous_arithProg_of_mem_span_polyGaussian`, `isCompleteInLp_arithProg_of_mem_span_polyGaussian`, `twoShiftLinearPolyGaussian`, `intendedDomain_twoShiftLinearPolyGaussian_complete` |
