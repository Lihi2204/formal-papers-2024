# Ballistic Limit of the Log-Sobolev Constant Equals the Polyak–Łojasiewicz Constant

Lean 4 formalization of Sinho Chewi and Austin J. Stromme, *The ballistic limit of the log-Sobolev constant equals the Polyak–Łojasiewicz constant* (`arXiv:2411.11415v1`, 2024-11-18). All definitions and main theorems of the paper—including Theorems 1, 2, 11, and 12, Propositions 5–7 and 14, Lemmas 8, 10, and 15, and Remarks 4, 9, and 16—are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The unrestricted cited tightening bound in Lemma 3 does not hold in full generality and is formally disproved under standard Lean axioms in [`ErrataCounterexample.lean`](Papers/arxiv_2411_11415/ErrataCounterexample.lean) (with verified repairs in [`Tightening.lean`](Papers/arxiv_2411_11415/Tightening.lean) and [`TighteningVariance.lean`](Papers/arxiv_2411_11415/TighteningVariance.lean) proving Theorems 1 and 12 in full), while the strictly dependent quantitative estimate Remark 13 is omitted (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *The ballistic limit of the log-Sobolev constant equals the Polyak–Łojasiewicz constant*
- **Author(s)**: Sinho Chewi, Austin J. Stromme
- **Copyright**: Copyright © 2024 Sinho Chewi, Austin J. Stromme (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11415 (`arXiv:2411.11415v1`, 2024-11-18); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0; see [`formalization.yaml`](formalization.yaml))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2411_11415` and are proved with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom or open-conjecture axioms.

* **Formalized results**: All definitions and main theorems of `main.tex`—including Theorem 1, Theorem 2, Remark 4, Propositions 5–7, Lemma 8, Remark 9 (with threshold note in [Formalization Notes](#formalization-notes)), Lemma 10, Theorem 11, Theorem 12, Proposition 14 (`main.tex:1244–1277`), Lemma 15, and Remark 16—are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Measure.tilted`, `Measure.LogSobolevInequality`, `Measure.logSobolevConstant`, `Measure.PoincareInequality`, `Measure.poincareConstant`, `InformationTheory.klDiv`, `Measure.entropy`, `gradient`, `TauCeti.hessianOperator`, Laplacian `Δ`).
* **Refuted cited lemma and downstream note**: The unrestricted tightening bound in Lemma 3 (`main.tex:486–496`, attributed to Wang [2024, Prop. 5]) is disproved under standard Lean axioms in [`ErrataCounterexample.lean`](Papers/arxiv_2411_11415/ErrataCounterexample.lean). Two verified repairs in [`Tightening.lean`](Papers/arxiv_2411_11415/Tightening.lean) and [`TighteningVariance.lean`](Papers/arxiv_2411_11415/TighteningVariance.lean) establish Theorem 12 and Theorem 1 in full, while the quantitative scaling Remark 13 (`main.tex:1225–1238`) depends strictly on the refuted linear-in-$D$ factor of Lemma 3 and is not formalized (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).
* **Open multi-minimizer question (Equation (6))**: Equation (6) (`main.tex:261–263`) is posed in the paper as an open question beyond its proof techniques and is not assumed or asserted.

## Refuted Key Results

* **Disproved cited Lemma 3 (`main.tex:486–496`, arXiv:2411.11415v1)**: Literally asserts $C_{\mathrm{LS}}(\mu) \le C + \frac{D}{2} C_{\mathrm{P}}(\mu)$ for every $\mu \in \mathcal{P}(\mathbb{R}^d)$ with $C_{\mathrm{P}}(\mu) < \infty$ and every $(C, D)$-defective log-Sobolev inequality with $C, D \ge 0$. Formally refuted under all hypotheses strictly under standard Lean axioms by `Papers.arxiv_2411_11415.not_improved_tightening_twoGaussianMixture` and `Papers.arxiv_2411_11415.exists_counterexample_unrestricted_defective_tightening` in [`ErrataCounterexample.lean`](Papers/arxiv_2411_11415/ErrataCounterexample.lean) using the symmetric two-Gaussian mixture $\frac{1}{2}\mathcal{N}(-2,1) + \frac{1}{2}\mathcal{N}(2,1)$ on $\mathbb{R}$ (with $C = 1$, $D = \log 2$, and $C_{\mathrm{P}}(\mu) \ge \mathrm{Var}_\mu(\mathrm{id}) = 1 + 2^2 = 5$). See [Formalization Notes](#formalization-notes) for the proof and for two standard-Lean-axiom repairs: Rothaus tightening (`logSobolevConstant_le_rothaus_of_defectiveLogSobolevInequality`, `Tightening.lean`) and uniform small-defect variance-splitting tightening (`logSobolevConstant_le_of_defectiveLogSobolevInequality_small_defect`, `TighteningVariance.lean`), which suffices to prove Theorem 12 and Theorem 1.
Downstream results not formalized (depend on refuted Lemma 3): Remark 13 (`main.tex:1225–1238`). Its informal $O\bigl((\beta C_{\mathrm{PL}}^{7/3} \gamma^{1/3} d t)^{6/5}\bigr)$ rate requires multiplying the small defect linearly by $C_{\mathrm{P}}(\mu_t)$ via the refuted constant of Lemma 3 (and also applies Remark 9 alongside informal $O(\cdot)$ / $\asymp$ notation), whereas the verified small-defect repair in [`TighteningVariance.lean`](Papers/arxiv_2411_11415/TighteningVariance.lean) provides an implicit threshold $D_0(\varepsilon)$ yielding the sharp asymptotic limit in Theorem 12 rather than a linear-in-$D$ quantitative remainder. Its valid normalizing-constant ingredient Remark 16 holds independently and is formalized in [`Normalizing.lean`](Papers/arxiv_2411_11415/Normalizing.lean).

## Module Map

* [`../arxiv_2411_11415.lean`](Papers/arxiv_2411_11415/) — Root module exporting all components below.
* [`Defs.lean`](Papers/arxiv_2411_11415/Defs.lean) — Gibbs partition/measure (`gibbsPartition`, `gibbsMeasure`), KL/Fisher info, `(C, D)`-defective LSI (`DefectiveLogSobolevInequality`), static/dynamic PL constants (`plConstant`, `dynPlConstant`), ballistic constants (`ballisticLogSobolevConstant`, `ballisticPoincareConstant`), and `lambdaMinHessian`.
* [`PolyakLojasiewicz.lean`](Papers/arxiv_2411_11415/PolyakLojasiewicz.lean) — Dynamic vs. static PL equivalence (Proposition 5), quadratic growth (Proposition 6), unique-minimizer Hessian lower bound $\nabla^2 f(x_\star) \succeq C_{\mathrm{PL}}(f)^{-1} I$ (Proposition 7), and positivity of $\lambda_{\min}(\nabla^2 f(x_\star))$.
* [`Normalizing.lean`](Papers/arxiv_2411_11415/Normalizing.lean) — Integrability of Gibbs weights, Hessian modulus of continuity, Laplace asymptotics (Lemma 15), and quantitative normalizing bound (Remark 16).
* [`Tightening.lean`](Papers/arxiv_2411_11415/Tightening.lean) — Integration by parts identities for Gibbs measures (Remark 4), Rothaus tightening, and linear-in-$D$ tightening for $D \ge 5 e^{-4}$.
* [`ErrataCounterexample.lean`](Papers/arxiv_2411_11415/ErrataCounterexample.lean) — Explicit symmetric two-Gaussian mixture disproving the unrestricted statement of Lemma 3.
* [`TighteningVariance.lean`](Papers/arxiv_2411_11415/TighteningVariance.lean) — Uniform small-defect variance-splitting tightening (`logSobolevConstant_le_of_defectiveLogSobolevInequality_small_defect`).
* [`Poincare.lean`](Papers/arxiv_2411_11415/Poincare.lean) — Strong-convexity ball Poincaré bound and Lyapunov Poincaré criterion (Lemma 10).
* [`BallisticPoincare.lean`](Papers/arxiv_2411_11415/BallisticPoincare.lean) — Non-asymptotic and asymptotic Poincaré upper bounds (Lemma 8; Remark 9) and exact characterization Theorem 2.
* [`LowerBound.lean`](Papers/arxiv_2411_11415/LowerBound.lean) — Local and global PL lower bounds for the ballistic log-Sobolev constant (Theorem 11).
* [`NonAsymptoticLSI.lean`](Papers/arxiv_2411_11415/NonAsymptoticLSI.lean) — Non-asymptotic defective LSI under $\Delta f \le L_0$ (Proposition 14) and anisotropic Gaussian comparison helper.
* [`DefectiveAsymptoticLSI.lean`](Papers/arxiv_2411_11415/DefectiveAsymptoticLSI.lean) — Gaussian comparison at the minimizer (Step 1), smooth radial cutoff construction, small-scale Taylor bound, cutoff integration by parts (Step 3), and Step 4 gradient-squared bound.
* [`UpperBound.lean`](Papers/arxiv_2411_11415/UpperBound.lean) — Asymptotic defective LSI, Theorem 12, Theorem 1, and 2D non-vacuity witness (`nonvacuity_quadratic_fin2`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Equations (1), (3)–(5) (`main.tex:72–188`) | `plConstant`, `ballisticLogSobolevConstant`, `HasBallisticLogSobolevLimit`, `ballisticPoincareConstant`, `HasBallisticPoincareLimit`, `DefectiveLogSobolevInequality` | [`Defs.lean`](Papers/arxiv_2411_11415/Defs.lean) |
| Theorem 1 (`main.tex:134–146`) | `hasBallisticLogSobolevLimit_of_pl`, `hasBallisticLogSobolevLimit_iff_plConstant_lt_top`, `ballisticLogSobolevConstant_eq_plConstant`, `nonvacuity_quadratic_fin2` | [`UpperBound.lean`](Papers/arxiv_2411_11415/UpperBound.lean) |
| Theorem 2 (`main.tex:172–182`, `698–735`) | `inv_lambdaMinHessian_le_ballisticPoincareConstant`, `hasBallisticPoincareLimit_of_pl`, `ballisticPoincareConstant_eq_of_pl`, `nonvacuity_quadratic_fin2` | [`BallisticPoincare.lean`](Papers/arxiv_2411_11415/BallisticPoincare.lean), [`UpperBound.lean`](Papers/arxiv_2411_11415/UpperBound.lean) |
| Lemma 3 (`main.tex:486–496`) | Disproved: `not_improved_tightening_twoGaussianMixture`, `exists_counterexample_unrestricted_defective_tightening`; Repaired: `logSobolevConstant_le_rothaus_of_defectiveLogSobolevInequality`, `logSobolevConstant_le_of_defectiveLogSobolevInequality`, `logSobolevConstant_le_of_defectiveLogSobolevInequality_small_defect` | [`ErrataCounterexample.lean`](Papers/arxiv_2411_11415/ErrataCounterexample.lean), [`Tightening.lean`](Papers/arxiv_2411_11415/Tightening.lean), [`TighteningVariance.lean`](Papers/arxiv_2411_11415/TighteningVariance.lean) |
| Remark 4 (`main.tex:520–532`) | `integral_inner_gradient_gibbsMeasure`, `integral_inner_gradient_mul_sq_gibbsMeasure`, `integral_inner_gradient_mul_gibbsMeasure` | [`Tightening.lean`](Papers/arxiv_2411_11415/Tightening.lean) |
| Proposition 5 (`main.tex:555–583`, Equation (7)) | `IsNegativeGradientCurve`, `dynPlConstant`, `dynPlConstant_eq_plConstant`, `dynPlConstant_lt_top_iff` | [`Defs.lean`](Papers/arxiv_2411_11415/Defs.lean), [`PolyakLojasiewicz.lean`](Papers/arxiv_2411_11415/PolyakLojasiewicz.lean) |
| Proposition 6 (`main.tex:595–606`, Equation (8)) | `quadratic_growth_of_plConstant_lt_top`, `quadratic_growth_unique_minimizer` | [`PolyakLojasiewicz.lean`](Papers/arxiv_2411_11415/PolyakLojasiewicz.lean) |
| Proposition 7 (`main.tex:615–624`, Equation (9)) | `hessian_lower_bound_of_plConstant_lt_top`, `inv_plConstant_le_lambdaMinHessian`, `lambdaMinHessian_pos_of_plConstant_lt_top` | [`PolyakLojasiewicz.lean`](Papers/arxiv_2411_11415/PolyakLojasiewicz.lean) |
| Lemma 8 (`main.tex:655–680`, Equations (10)–(11)) | `poincareConstant_gibbsMeasure_le_of_pl`, `limsup_inv_mul_poincareConstant_le` | [`BallisticPoincare.lean`](Papers/arxiv_2411_11415/BallisticPoincare.lean) |
| Remark 9 (`main.tex:688–692`) | `poincareConstant_gibbsMeasure_le_eight_mul`, `poincareConstant_gibbsMeasure_le_five_mul` | [`BallisticPoincare.lean`](Papers/arxiv_2411_11415/BallisticPoincare.lean) |
| Lemma 10 (`main.tex:756–774`) | `poincare_on_ball_of_strongConvex`, `poincare_on_ball_gibbsMeasure`, `poincareInequality_of_lyapunov` | [`Poincare.lean`](Papers/arxiv_2411_11415/Poincare.lean) |
| Theorem 11 (`main.tex:856–946`) | `sub_le_half_ballisticLogSobolevConstant_mul_norm_gradient_sq`, `plConstant_le_ballisticLogSobolevConstant`, `plConstant_lt_top_of_hasBallisticLogSobolevLimit` | [`LowerBound.lean`](Papers/arxiv_2411_11415/LowerBound.lean) |
| Theorem 12 (`main.tex:956–1223`) | `step1_gaussian_comparison_at_zero`, `small_scale_f_le_inner_H_inv_grad`, `ibp_cutoff_H_inv_gradient`, `ibp_one_sub_cutoff_gradient`, `integral_norm_gradient_sq_mul_sq_le`, `defectiveLogSobolevInequality_gibbsMeasure_asymptotic`, `limsup_inv_mul_logSobolevConstant_le_plConstant` | [`DefectiveAsymptoticLSI.lean`](Papers/arxiv_2411_11415/DefectiveAsymptoticLSI.lean), [`UpperBound.lean`](Papers/arxiv_2411_11415/UpperBound.lean) |
| Remark 13 (`main.tex:1225–1238`) | Not formalized (strictly depends on refuted Lemma 3; see [Refuted Key Results](#refuted-key-results)) | [`ErrataCounterexample.lean`](Papers/arxiv_2411_11415/ErrataCounterexample.lean), [Formalization Notes](#formalization-notes) |
| Proposition 14 (`main.tex:1244–1277`) | `defectiveLogSobolevInequality_gibbsMeasure_one`, `defectiveLogSobolevInequality_gibbsMeasure_of_laplacian_le` | [`NonAsymptoticLSI.lean`](Papers/arxiv_2411_11415/NonAsymptoticLSI.lean) |
| Lemma 15 (`main.tex:1346–1399`) | `tendsto_gibbsPartition_div_gaussianHessianPartition`, `tendsto_log_gibbsPartition_div_gaussianHessianPartition` | [`Normalizing.lean`](Papers/arxiv_2411_11415/Normalizing.lean) |
| Remark 16 (`main.tex:1401–1409`) | `log_gibbsPartition_div_gaussianHessianPartition_le_of_lipschitz` | [`Normalizing.lean`](Papers/arxiv_2411_11415/Normalizing.lean) |

## Formalization Notes

Notes on discrepancies encountered when formalizing Sinho Chewi and Austin J. Stromme, *The ballistic limit of the log-Sobolev constant equals the Polyak–Łojasiewicz constant* (`arXiv:2411.11415v1`, 2024-11-18).

### 1. Unrestricted Tightening Statement in Lemma 3 (`main.tex:486–496`)

Lemma 3 (`main.tex:486–496`, attributed to Wang [2024, Prop. 5]) states that if $\mu \in \mathcal{P}(\mathbb{R}^d)$ satisfies $C_{\mathrm{P}}(\mu) < \infty$ and a $(C, D)$-defective log-Sobolev inequality with $C, D \ge 0$, then
$$C_{\mathrm{LS}}(\mu) \le C + \frac{D}{2}\,C_{\mathrm{P}}(\mu).$$

#### Formal Counterexample

This inequality does not hold in unrestricted generality for arbitrary $C, D \ge 0$ and $C_{\mathrm{P}}(\mu) < \infty$. Consider the symmetric two-Gaussian mixture on $\mathbb{R}$ with $m = 2$,
$$\mu = \frac{1}{2}\,\mathcal{N}(-2, 1) + \frac{1}{2}\,\mathcal{N}(2, 1),$$
formalized as `twoGaussianMixture` in [`ErrataCounterexample.lean`](Papers/arxiv_2411_11415/ErrataCounterexample.lean). By convexity of KL divergence / entropy decomposition for two-point mixtures and Bakry–Émery on the standard Gaussian, $\mu$ satisfies a $(1, \log 2)$-defective log-Sobolev inequality (`defectiveLogSobolevInequality_twoGaussianMixture`), has finite Poincaré constant (`poincareConstant_twoGaussianMixture_ne_top`), and satisfies $C_{\mathrm{P}}(\mu) \ge \mathrm{Var}_\mu(\mathrm{id}) = 1 + 2^2 = 5$ (`five_le_poincareConstant_twoGaussianMixture`). Since $C_{\mathrm{LS}}(\mu) \ge C_{\mathrm{P}}(\mu)$ and $\log 2 < 1$, we have
$$1 + \frac{\log 2}{2}\,C_{\mathrm{P}}(\mu) < 1 + \frac{1}{2}\,C_{\mathrm{P}}(\mu) < C_{\mathrm{P}}(\mu) \le C_{\mathrm{LS}}(\mu)$$
for $C_{\mathrm{P}}(\mu) \ge 5$, contradicting the stated bound. Both `not_improved_tightening_twoGaussianMixture` and `exists_counterexample_unrestricted_defective_tightening` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and verify joint satisfiability of all hypotheses of Lemma 3.

#### Repairs in the Formalization

In the proof of Theorem 12, Lemma 3 is used only in the small-defect regime $D \to 0^+$. We formalize two repaired tightening results under standard Lean axioms:

1. **Classical Rothaus tightening** ([`Tightening.lean`](Papers/arxiv_2411_11415/Tightening.lean)): `logSobolevConstant_le_rothaus_of_defectiveLogSobolevInequality` proves $C_{\mathrm{LS}}(\mu) \le C + \bigl(\frac{D}{2} + \frac{5}{2}\bigr)C_{\mathrm{P}}(\mu)$ for all $C, D \ge 0$, and `logSobolevConstant_le_of_defectiveLogSobolevInequality` proves $C_{\mathrm{LS}}(\mu) \le C + \frac{1 + e^4}{2} D\,C_{\mathrm{P}}(\mu)$ for $D \ge 5 e^{-4}$.
2. **Uniform small-defect variance-splitting tightening** ([`TighteningVariance.lean`](Papers/arxiv_2411_11415/TighteningVariance.lean)): `logSobolevInequality_of_defectiveLogSobolevInequality_small_defect` and `logSobolevConstant_le_of_defectiveLogSobolevInequality_small_defect` prove that for every $\varepsilon > 0$ there exists $D_0 > 0$ (uniform across all probability measures $\mu$ on $E$) such that whenever $0 \le D \le D_0$,
$$C_{\mathrm{LS}}(\mu) \le (1 + \varepsilon)\max\bigl(C, C_{\mathrm{P}}(\mu)\bigr).$$
This uniform small-defect stability recovers the sharp factor $1 + \varepsilon$ as $D \to 0^+$ and completes the proof of Theorem 12 (`limsup_inv_mul_logSobolevConstant_le_plConstant`) and Theorem 1 (`UpperBound.lean`).

### 2. Dependent Quantitative Estimate Remark 13 (`main.tex:1225–1238`)

Remark 13 (`main.tex:1225–1238`) derives an informal $O\bigl((\beta C_{\mathrm{PL}}^{7/3} \gamma^{1/3} d t)^{6/5}\bigr)$ remainder estimate for $C_{\mathrm{LS}}(\mu_t)$ by combining the asymptotic proof of Theorem 12 with Lemma 3 to obtain a term linear in the small defect $D$. Because the unrestricted linear-in-$D$ tightening bound of Lemma 3 does not hold (Section 1 above), and because the small-defect repair in [`TighteningVariance.lean`](Papers/arxiv_2411_11415/TighteningVariance.lean) provides an implicit threshold $D_0(\varepsilon)$ rather than a linear-in-$D$ bound for arbitrary $\mu$ (alongside Remark 9 and informal $O(\cdot)$ / $\asymp$ notation), Remark 13 depends strictly on the refuted lemma and is not formalized (see [Refuted Key Results](#refuted-key-results)). The quantitative normalizing-constant ingredient Remark 16 (`main.tex:1401–1409`) holds independently and is formalized as `log_gibbsPartition_div_gaussianHessianPartition_le_of_lipschitz` in [`Normalizing.lean`](Papers/arxiv_2411_11415/Normalizing.lean).

### 3. Threshold Adjustment in Remark 9 (`main.tex:688–692`)

In Remark 9 (`main.tex:688–692`), setting $k = 1$, $\alpha = 1/(2C_{\mathrm{PL}})$, $L_0 = \beta d$, and $L_1 = 0$ in Equation (10) (`main.tex:669–675`) with $s := C_{\mathrm{PL}} \beta d t / \delta$ yields
$$C_{\mathrm{P}}(\mu_t) \le \left(\frac{1}{1 - s/2} + 2\left(1 + \frac{s}{1 - s/2}\right)\right)C_{\mathrm{PL}} t = \frac{3 + s}{1 - s/2}\,C_{\mathrm{PL}} t.$$
At the stated endpoint $s = 1$ (i.e., $t \le \delta / (C_{\mathrm{PL}} \beta d)$), the prefactor evaluates to $\frac{3 + 1}{1 - 1/2} = 8$ rather than $5$; the constant $5$ holds for $s \le 1/4$ (i.e., $t \le \delta / (4 C_{\mathrm{PL}} \beta d)$, where $\frac{3 + 1/4}{1 - 1/8} = \frac{26}{7} \le 5$). In addition, applying Lemma 8 with $\alpha = 1/(2C_{\mathrm{PL}})$ requires fixing a radius $r_0 > 0$ on which $\nabla^2 f \succeq \frac{1}{2C_{\mathrm{PL}}} I$ (which always exists by $C^2$ regularity and Proposition 7). Both bounds are formalized in [`BallisticPoincare.lean`](Papers/arxiv_2411_11415/BallisticPoincare.lean):
* `poincareConstant_gibbsMeasure_le_eight_mul`: $C_{\mathrm{P}}(\mu_t) \le 8 C_{\mathrm{PL}} t$ for $t \le \delta / (C_{\mathrm{PL}} \beta d)$.
* `poincareConstant_gibbsMeasure_le_five_mul`: $C_{\mathrm{P}}(\mu_t) \le 5 C_{\mathrm{PL}} t$ for $t \le \delta / (4 C_{\mathrm{PL}} \beta d)$.

### 4. Minor Typographical Corrections in `main.tex`

* **`main.tex:1093`**: $\frac{1}{t}\int_B \langle \nabla f, \Sigma_t \nabla f\rangle e^{-g}$ is a typo for $\frac{1}{t}\int_B \langle \nabla f, \Sigma_t \nabla g\rangle e^{-g}$ (matching `main.tex:1083`).
* **`main.tex:1177, 1188, 1203, 1206`**: The factor $1 - 2t/L_1$ is a typo for $1 - 2 L_1 t$, as follows from `main.tex:1173–1174` ($\frac{2}{t}\int \Delta f\,e^{-g} \le \frac{2L_0}{t} + \frac{2L_1}{t}\int \|\nabla f\|^2 e^{-g}$ under $t < \frac{1}{2L_1}$). Formalized using `1 - 2 * L₁ * t` in [`DefectiveAsymptoticLSI.lean`](Papers/arxiv_2411_11415/DefectiveAsymptoticLSI.lean) and [`UpperBound.lean`](Papers/arxiv_2411_11415/UpperBound.lean).
