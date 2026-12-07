# Formalization of `arXiv:2402.10319v1`: Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the $\psi$-Caputo Derivative

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Om Kalthoum Wanassi and Delfim F. M. Torres, *Modeling Blood Alcohol
Concentration Using Fractional Differential Equations Based on the $\psi$-Caputo Derivative*
(`arXiv:2402.10319v1`).

## Source & Attribution

- **Title**: *Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the $\psi$-Caputo Derivative*
- **Author(s)**: Om Kalthoum Wanassi, Delfim F. M. Torres
- **Copyright**: Copyright © 2024 Om Kalthoum Wanassi, Delfim F. M. Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10319 (`arXiv:2402.10319v1`); DOI: https://doi.org/10.1002/mma.10002; Math. Meth. Appl. Sci. 47 (2024), no. 9, 7793--7803
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, preliminaries, theorems, remarks, analytical specializations, and
operator scaling laws in `Wanassi_Torres-accepted.tex`
(`arXiv:2402.10319v1`) are formalized in `namespace Papers.arxiv_2402_10319` on canonical
`Mathlib` and `PaperLib` carriers (`psiRiemannLiouvilleIntegral`, `psiCaputoDeriv`,
`Real.mittagLeffler`, `Real.mittagLefflerOne`, `Real.prabhakarKernel`, `realLaplaceTransform`),
proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Numerical / empirical experiments**: Section 3.2 includes GNU Octave least-squares parameter
  fitting against experimental blood-alcohol-level data (Listing 1, Tables 1–7, Figure 1).
  Those numerical optimization runs and plot are empirical computations rather than mathematical
  theorems; the underlying analytical objects used by them — the total square error
  Eq. (13), efficiency gain Eq. (20), exact closed-form solutions for the
  integer-order, standard Caputo, equal-order, and affine $\psi$-Caputo models, $a_1$-invariance
  (Table 5), affine rescaling reductions, and non-vacuity witnesses on the concrete parameter
  regimes from Tables 5 and 7 — are all formalized.
- **Formalization notes**: Five minor local typos/scope discrepancies in `arXiv:2402.10319v1`
  (paired with formal counterexamples and repaired theorems) and the domain and
  convergence-strip clarifications for Lemmas 7 and 8 are documented in
  [Formalization Notes](#formalization-notes).

## Module Map

All declarations live in `namespace Papers.arxiv_2402_10319` under
[`Papers/arxiv_2402_10319/`](Papers/arxiv_2402_10319/):

- [`PsiAbsCont.lean`](Papers/arxiv_2402_10319/PsiAbsCont.lean): Classical absolutely continuous
  space $AC[a, b]$ (`IsAbsContOn`), bounded variation, a.e. differentiability, Lebesgue's
  Fundamental Theorem of Calculus (`IsAbsContOn.integral_deriv_eq_sub`,
  `isAbsContOn_iff_exists_intervalIntegrable`), and $\psi$-absolutely continuous spaces
  $AC_\psi^n[a, b]$ (`IsPsiAbsContOn`).
- [`PsiLaplace.lean`](Papers/arxiv_2402_10319/PsiLaplace.lean): Section 2 preliminaries — half-line
  $\psi$-scale predicate (`IsPsiScaleOnIci`) with concrete witnesses, $\psi$-Riemann–Liouville
  fractional derivative (Definition 2), generalized $\psi$-Laplace transform (Definition 5),
  $\psi$-exponential order (Definition 6), $\psi$-convolution (`psiConvolution`) and its
  convolution theorem, Lerch uniqueness, Remark 9 conjugation to classical Caputo derivatives,
  real-frequency $\psi$-Laplace transform of $\psi$-Caputo derivatives, and Mittag-Leffler
  $\psi$-Laplace transforms (Lemma 8).
- [`PsiLaplaceComplex.lean`](Papers/arxiv_2402_10319/PsiLaplaceComplex.lean): Full
  complex-frequency ($s \in \mathbb{C}$, $\mathrm{Re}(s) > \max(c, 0)$) and $AC_\psi^n[a, b]$
  ($\forall b > a$) $\psi$-exponential-order formulation of Lemma 7 (`PsiLaplaceIntegrableComplex`,
  `psiLaplaceTransform_psiDeriv_of_isAbsContOn`, `psiLaplaceTransform_psiCaputoDeriv`,
  `psiLaplaceTransform_psiCaputoDeriv_of_integrable`, and
  `realPsiLaplaceTransform_psiCaputoDeriv_of_isPsiAbsContOn`).
- [`MittagLefflerCalculus.lean`](Papers/arxiv_2402_10319/MittagLefflerCalculus.lean): Bivariate
  Mittag-Leffler function $E_{\alpha, \beta, \gamma}$ (Section 3.2.3), absolute summability and
  Fubini summation formulas, exact $\psi$-Caputo differentiation of homogeneous and forced
  Mittag-Leffler series for all $\alpha, \beta > 0$, and exact equivalence between the double
  series of Euler Beta integrals in Eq. (11), the bivariate Mittag-Leffler kernel, and the
  $\psi$-convolution.
- [`BloodAlcoholModel.lean`](Papers/arxiv_2402_10319/BloodAlcoholModel.lean): Section 3.1
  $\psi$-Caputo blood alcohol system Eq. (9) (`IsBloodAlcoholSolution`,
  `IsBloodAlcoholSolutionOn`), closed-form stomach and blood concentrations Eqs. (10)–(11)
  (`stomachAlcohol`, `bloodAlcohol`), Remarks 9, 10, and 12 (including the repaired convolution
  identity for Eq. (12)), and Theorem 11 existence (`theorem_new_existence`,
  `theorem_new_existence_on`), complex Laplace transform
  (`theorem_new_psiLaplaceTransform_of_isPsiAbsContOn`), and Lerch uniqueness under both full
  $AC_\psi^n$ / $\psi$-exponential-order hypotheses (`theorem_new_uniqueness_of_isPsiAbsContOn`,
  `theorem_new_uniqueness_le_one_of_isAbsContOn`) and the weaker-integrability real-$s$
  $C^1$-on-$(0, \infty)$ hypotheses (`theorem_new_uniqueness`, `theorem_new_uniqueness_le_one`).
- [`SolutionRegularity.lean`](Papers/arxiv_2402_10319/SolutionRegularity.lean): Exponential growth
  bounds for Mittag-Leffler and bivariate Mittag-Leffler functions
  (`abs_mittagLeffler_rpow_le_exp`, `abs_bivariateMittagLeffler_rpow_le_exp`), local absolute
  continuity (`isAbsContOn_stomachAlcohol`, `isAbsContOn_bloodAlcohol`), and uniform
  $\psi$-exponential order of all iterated $\psi$-derivatives of the exact solutions
  (`exists_isPsiExpOrder_stomachAlcohol_iteratedPsiDeriv`,
  `exists_isPsiExpOrder_bloodAlcohol_iteratedPsiDeriv`).
- [`Specializations.lean`](Papers/arxiv_2402_10319/Specializations.lean): Section 3.2 analytical
  specializations — total square error Eq. (13) and efficiency gain Eq. (20); Section 3.2.1
  classical integer-order specialization Eqs. (15)–(16), resonant $k_1 = k_2$ case, and repaired
  ODE system Eq. (14); Section 3.2.2 standard Caputo specialization Eq. (21) and repaired double
  series; Section 3.2.3 affine scale $\psi(t) = a_1 + a_2 t$, $a_1$-invariance (Table 5), Eq. (23),
  bivariate Mittag-Leffler formula, exact $a_2^{\pm\alpha}$ integral/derivative scaling laws,
  rescaling reduction to classical Caputo, and equal-order partial-fraction identity
  (`bloodAlcohol_of_eq_order_of_ne`); non-vacuity witnesses for Tables 5 and 7 (including joint
  inhabitation of all hypotheses of `theorem_new_uniqueness_le_one` and
  `theorem_new_uniqueness_le_one_of_isAbsContOn` with complex Lemma 7 on the non-integer
  fractional Table 7 regime); and formal counterexamples for all five discrepancies in
  [Formalization Notes](#formalization-notes).

## Paper-to-Lean Correspondence

| Paper item (`Wanassi_Torres-accepted.tex`) | Lean declaration (`Papers.arxiv_2402_10319.*`) |
| --- | --- |
| Def. 1 (Eq. (1), $\psi$-RL integral) | Upstream `MeasureTheory.psiRiemannLiouvilleIntegral` |
| Def. 2 (Eq. (2), $\psi$-RL derivative) | `psiRiemannLiouvilleDerivOrder`, `psiRiemannLiouvilleDeriv` |
| Def. 3 (Eq. (3), $\psi$-Caputo derivative) | Upstream `MeasureTheory.psiCaputoDeriv` |
| Def. 4 (Eqs. (4)–(5), Mittag-Leffler) | Upstream `Real.mittagLefflerOne`, `Real.mittagLeffler`, `Complex.mittagLeffler` |
| Def. 5 ($\psi$-Laplace transform) | `realPsiLaplaceTransform`, `psiLaplaceTransform`, `PsiLaplaceIntegrable`, `PsiLaplaceIntegrableComplex` |
| Def. 6 ($\psi$-exponential order) | `IsPsiExpOrder` |
| $\psi$-convolution (Sec. 3.1, Eq. (12)) | `psiConvolution`, `realPsiLaplaceTransform_psiConvolution` |
| Lemma 7 (Eq. (6)) | `psiLaplaceTransform_psiCaputoDeriv`, `psiLaplaceTransform_psiCaputoDeriv_of_integrable`, `realPsiLaplaceTransform_psiCaputoDeriv_of_isPsiAbsContOn`, `realPsiLaplaceTransform_psiCaputoDeriv`, `IsAbsContOn`, `IsPsiAbsContOn` |
| Lemma 8 (Eqs. (7)–(8)) | `realPsiLaplaceTransform_mittagLefflerOne`, `realPsiLaplaceTransform_rpow_mul_mittagLeffler`, `psiLaplaceTransform_mittagLefflerOne`, `psiLaplaceTransform_rpow_mul_mittagLeffler` |
| System (9) | `IsBloodAlcoholSolution`, `IsBloodAlcoholSolutionOn` |
| Remark 9 (conjugation) | `psiCaputoDeriv_comp_eq_caputoDeriv`, `isBloodAlcoholSolution_comp_iff` |
| Remark 10 (constants/ICs) | `psiCaputoDeriv_and_psiRiemannLiouvilleDeriv_const` |
| Theorem 11 (Eqs. (10)–(11)) | `stomachAlcohol`, `bloodAlcohol`, `theorem_new_existence`, `theorem_new_existence_on`, `theorem_new_psiLaplaceTransform_of_isPsiAbsContOn`, `theorem_new_uniqueness_of_isPsiAbsContOn`, `theorem_new_uniqueness_le_one_of_isAbsContOn`, `theorem_new_uniqueness`, `theorem_new_uniqueness_le_one`, `isAbsContOn_stomachAlcohol`, `isAbsContOn_bloodAlcohol`, `exists_isPsiExpOrder_stomachAlcohol_iteratedPsiDeriv`, `exists_isPsiExpOrder_bloodAlcohol_iteratedPsiDeriv` |
| Remark 12 (repaired Eq. (12)) | `bloodAlcohol_eq_psiConvolution` |
| Error Eq. (13) & gain Eq. (20) | `totalSquareError`, `efficiencyGain` |
| Sec. 3.2.1 (Eqs. (14)–(16)) | `stomachAlcohol_classical`, `bloodAlcohol_classical_of_ne`, `bloodAlcohol_classical_of_eq`, `classical_ode_solution` |
| Sec. 3.2.2 (Eq. (21), repaired double series) | `stomachAlcohol_caputo`, `bloodAlcohol_caputo`, `caputo_fractional_solution` |
| Sec. 3.2.3 (Eq. (23), bivariate ML, Table 5, Table 7, scaling) | `bivariateMittagLeffler`, `stomachAlcohol_affine_indep`, `bloodAlcohol_affine_indep`, `bloodAlcohol_affine_doubleSeries`, `bloodAlcohol_affine_bivariate`, `psiRiemannLiouvilleIntegral_affine`, `psiCaputoDeriv_affine`, `psiRiemannLiouvilleDeriv_affine`, `isBloodAlcoholSolution_affine_iff`, `bloodAlcohol_affine_eq_caputo_rescaled`, `bloodAlcohol_of_eq_order_of_ne`, `witness_table7_nonlinear_psi`, `witness_table5_higher_order`, `witness_uniqueness_hypotheses`, `witness_uniqueness_ac_hypotheses` |
| Formalization Notes 1–5 counterexamples ([Formalization Notes](#formalization-notes)) | `erratum_eq_B_alternat_counterexample`, `erratum_PL_int_lhs_counterexample`, `erratum_caputo_missing_k1_counterexample`, `erratum_affine_deriv_scaling_counterexample`, `erratum_nonuniqueness_higher_order` |

## Formalization Notes

This section records five minor local typographical and scope discrepancies observed in the
compiled LaTeX source `Wanassi_Torres-accepted.tex` of Om Kalthoum
Wanassi and Delfim F. M. Torres, *Modeling Blood Alcohol Concentration Using Fractional Differential
Equations Based on the $\psi$-Caputo Derivative* (`arXiv:2402.10319v1`, Math. Meth. Appl. Sci. 47
(2024), no. 9, 7793–7803) — each paired with a formal counterexample and a repaired theorem
proved under standard Lean axioms in `Papers/arxiv_2402_10319/` — together with the domain and
convergence-strip clarifications made in formalizing Lemmas 7 and 8.

### 1. Alternate convolution formula Eq. (12) (Proof of Theorem 11 & Remark 12)

- **Source location**: `Wanassi_Torres-accepted.tex:448–451` (and surrounding algebra at lines
  424–445), `arXiv:2402.10319v1`.
- **Discrepancy**: In the second part of the proof of Theorem 11, the Laplace
  transform of the $\beta$-order equation is written with $\alpha$ in place of $\beta$ and the
  leading factor $k_1$ is dropped before the $\psi$-convolution, producing
  $$B(t) = B_0 E_\alpha(-k_2 (\psi(t)-\psi(0))^\alpha)
    + (\psi(t)-\psi(0))^{\alpha-1} E_{\alpha,\alpha}(-k_2 (\psi(t)-\psi(0))^\alpha) *_\psi A(t).$$
- **Formal counterexample**: `Papers.arxiv_2402_10319.erratum_eq_B_alternat_counterexample`
  disproves both discrepancies separately under all standing assumptions ($k_1, k_2 \neq 0$): the
  omitted factor $k_1$ at $(\alpha, \beta, k_1, k_2, A_0, B_0, \psi, t) =
  (1, 1, 2, 1, 1, 0, \mathrm{id}, 1)$ and the wrong order $\alpha$ in place of $\beta$ at
  $(\alpha, \beta, k_1, k_2, A_0, B_0, \psi, t) = (1, 2, 1, 1, 0, 1, \mathrm{id}, 1)$.
- **Repaired statement**: `Papers.arxiv_2402_10319.bloodAlcohol_eq_psiConvolution` proves the
  exact identity for all $\alpha, \beta > 0$ and $t \ge 0$:
  $$B(t) = B_0 E_\beta(-k_2 (\psi(t)-\psi(0))^\beta)
    + k_1 \bigl((\psi(\cdot)-\psi(0))^{\beta-1}
      E_{\beta,\beta}(-k_2 (\psi(\cdot)-\psi(0))^\beta) *_\psi A\bigr)(t).$$

### 2. Extraneous factor $B(t)$ in the classical ODE system Eq. (14) (Section 3.2.1)

- **Source location**: `Wanassi_Torres-accepted.tex:500` (Eq. (14)), `arXiv:2402.10319v1`.
- **Discrepancy**: The second equation of the classical integer-order specialization is printed as
  $$\frac{dB(t)}{dt} B(t) = k_1 A(t) - k_2 B(t), \quad B(0) = 0,$$
  with an extraneous factor $B(t)$ on the left-hand side.
- **Formal counterexample**: `Papers.arxiv_2402_10319.erratum_PL_int_lhs_counterexample` shows
  that under all standing assumptions ($k_1, k_2 \neq 0$), the classical solution
  Eqs. (15)–(16) violates the printed left-hand side at
  $(k_1, k_2, A_0, t) = (1, 2, 1, 1)$.
- **Repaired statement**: `Papers.arxiv_2402_10319.classical_ode_solution` proves that
  Eqs. (15)–(16) (and the resonant limit $k_1 = k_2$ in
  `Papers.arxiv_2402_10319.bloodAlcohol_classical_of_eq`) solve the linear ODE system
  $A'(t) = -k_1 A(t)$, $B'(t) = k_1 A(t) - k_2 B(t)$ with $A(0) = A_0$, $B(0) = 0$.

### 3. Omitted leading factor $k_1$ in the Caputo double series (Section 3.2.2)

- **Source location**: `Wanassi_Torres-accepted.tex:623–627`, `arXiv:2402.10319v1`.
- **Discrepancy**: The unnumbered specialization of Eq. (11) to $\psi(t) = t$ and $B_0 = 0$
  prints
  $$B(t) = A_0 \sum_{n=0}^\infty \sum_{m=0}^\infty
    \frac{(-k_2)^n (-k_1)^m}{\Gamma(n\beta + \beta + m\alpha + 1)} t^{n\beta + \beta + m\alpha},$$
  omitting the leading factor $k_1$ present in Eq. (11) and Eq. (23).
- **Formal counterexample**: `Papers.arxiv_2402_10319.erratum_caputo_missing_k1_counterexample`
  exhibits $t > 0$ at $(\alpha, \beta, k_1, k_2, A_0) = (1/2, 1/2, 2, 1, 1)$ where the printed
  series differs from the true solution `bloodAlcohol`.
- **Repaired statement**: `Papers.arxiv_2402_10319.bloodAlcohol_caputo` establishes the exact
  formula with the leading factor $k_1 A_0$ restored for all $\alpha, \beta > 0$ and $t \ge 0$.

### 4. Sign of the scaling exponent for affine $\psi$-fractional derivatives (Section 3.2.3)

- **Source location**: `Wanassi_Torres-accepted.tex:820–823`, `arXiv:2402.10319v1`.
- **Discrepancy**: For an affine scale $\psi(t) = a_1 + a_2 t$ ($a_2 > 0$), the paper correctly
  notes at lines 816–819 that the $\psi$-Riemann–Liouville fractional integral scales by
  $a_2^\alpha$, and then states at lines 820–823 that the $\psi$-Riemann–Liouville and
  $\psi$-Caputo fractional derivatives of order $\alpha$ also scale by $a_2^\alpha$. Because
  $\delta_\psi = \frac{1}{\psi'(t)} \frac{d}{dt} = a_2^{-1} \frac{d}{dt}$, the $n$-fold
  $\psi$-derivative introduces $a_2^{-n}$ while the $(n-\alpha)$-order integral contributes
  $a_2^{n-\alpha}$, yielding a net factor of $a_2^{-\alpha}$.
- **Formal counterexample**: `Papers.arxiv_2402_10319.erratum_affine_deriv_scaling_counterexample`
  proves that at $a_1 = 0$, $a_2 = 2$, $\alpha = 1/2$, $f(t) = t$, and $t = 1$, neither the
  $\psi$-Caputo derivative nor the $\psi$-Riemann–Liouville derivative equals $2^{1/2}$ times its
  classical counterpart.
- **Repaired statements**: `Papers.arxiv_2402_10319.psiRiemannLiouvilleIntegral_affine` proves
  the $a_2^\alpha$ integral scaling law, `Papers.arxiv_2402_10319.psiCaputoDeriv_affine` and
  `Papers.arxiv_2402_10319.psiRiemannLiouvilleDeriv_affine` prove the exact $a_2^{-\alpha}$
  derivative scaling laws, and `Papers.arxiv_2402_10319.isBloodAlcoholSolution_affine_iff` /
  `Papers.arxiv_2402_10319.bloodAlcohol_affine_eq_caputo_rescaled` confirm the paper's
  qualitative conclusion that affine $\psi$-Caputo systems reduce to rescaled classical Caputo
  systems.

### 5. Uniqueness conditions for higher-order fractional derivatives in Theorem 11 (Section 3.1)

- **Source location**: `Wanassi_Torres-accepted.tex:378–415` (Theorem 11 and
  its proof), `arXiv:2402.10319v1`.
- **Discrepancy**: In the proof of Theorem 11, the generalized Laplace transform formula
  (Lemma 7, Eq. (6)) contains the initial-value sum $\sum_{k=0}^{n-1} s^{-k-1} (f^{[k]})(0)$ with
  $n = \lceil \alpha \rceil$ (and similarly $n_\beta = \lceil \beta \rceil$ for $B$), which
  collapses to the single term $s^{-1} f(0)$ when $0 < \alpha, \beta \le 1$ or when all higher
  initial $\psi$-derivatives $(A^{[k]})(0)$ ($1 \le k < \lceil \alpha \rceil$) and
  $(B^{[k]})(0)$ ($1 \le k < \lceil \beta \rceil$) vanish. For $\alpha > 1$ (e.g., the parameter
  regime of Table 5, where $\alpha \approx 1.012392$ and
  $\beta \approx 1.288845$), the zeroth-order initial conditions $A(0) = A_0$, $B(0) = B_0$ alone
  do not determine a unique solution of Eq. (9), although Eqs. (10)–(11) still
  define a genuine solution for all $\alpha, \beta > 0$.
- **Formal counterexample**: `Papers.arxiv_2402_10319.erratum_nonuniqueness_higher_order` shows
  that for $\alpha = 2$, $\beta = 1$, $k_1 = k_2 = 1$, $A_0 = B_0 = 0$, and $\psi = \mathrm{id}$,
  the pair $A(t) = \sin t$, $B(t) = \frac{1}{2}(\sin t - \cos t + e^{-t})$ satisfies Eq. (9)
  with $A(0) = B(0) = 0$ while $A(\pi/2) = 1 \neq 0 = \text{stomachAlcohol}\,2\,1\,0\,\mathrm{id}\,(\pi/2)$.
- **Repaired statements**: `Papers.arxiv_2402_10319.theorem_new_existence` establishes existence
  of Eqs. (10)–(11) for all $\alpha, \beta > 0$;
  `Papers.arxiv_2402_10319.theorem_new_uniqueness_of_isPsiAbsContOn` (and
  `Papers.arxiv_2402_10319.theorem_new_uniqueness`) proves uniqueness for all $\alpha, \beta > 0$
  assuming $AC_\psi^n$ regularity, $\psi$-exponential order (or $\psi$-Laplace integrability), and
  vanishing higher-order initial $\psi$-derivatives; and
  `Papers.arxiv_2402_10319.theorem_new_uniqueness_le_one_of_isAbsContOn` (together with
  `Papers.arxiv_2402_10319.theorem_new_uniqueness_le_one`) proves uniqueness under only
  $A(0) = A_0$ and $B(0) = B_0$ whenever $0 < \alpha, \beta \le 1$. Furthermore,
  `Papers.arxiv_2402_10319.isAbsContOn_stomachAlcohol`,
  `Papers.arxiv_2402_10319.isAbsContOn_bloodAlcohol`,
  `Papers.arxiv_2402_10319.exists_isPsiExpOrder_stomachAlcohol_iteratedPsiDeriv`, and
  `Papers.arxiv_2402_10319.exists_isPsiExpOrder_bloodAlcohol_iteratedPsiDeriv` verify these
  regularity and exponential-order hypotheses for the analytical solutions themselves.

### 6. Order-ceiling and convergence-half-plane clarifications in Lemma 7 (Section 2, Eq. (6))

- **Source location**: `Wanassi_Torres-accepted.tex` (Definition 3, Eq. (3), and Lemma 7, Eq. (6)),
  `arXiv:2402.10319v1`.
- **Formalization details**: `Papers.arxiv_2402_10319.psiLaplaceTransform_psiCaputoDeriv`
  formalizes the full statement of Lemma 7 (`Wanassi_Torres-accepted.tex:284-293`, Eq. (6)) for
  complex $s \in \mathbb{C}$, $f \in AC_\psi^n[a, b]$ (`IsPsiAbsContOn n ψ f a b`) for all
  $b > a$, and $\psi$-exponential order $c$ on all $f_\psi^{[k]}$ ($0 \le k \le n$), with two
  explicit domain clarifications:
  1. **Order ceiling and $\psi$-scale**: We use $n = \lceil \alpha \rceil$ (matching
     `MeasureTheory.psiCaputoDeriv` and resolving the integer-order convention where Definition 3's
     printed $n = [\alpha] + 1$ would otherwise shift integer $\alpha$ by $1$) and include the
     half-line $\psi$-scale hypothesis `IsPsiScaleOnIci a ψ`.
  2. **Convergence half-plane $\mathrm{Re}(s) > \max(c, 0)$**: In addition to $\mathrm{Re}(s) > c$
     ensuring Bochner integrability of the generalized $\psi$-Laplace transform under
     $\psi$-exponential order $c$, integration by parts and the $\psi$-Riemann–Liouville integral
     Laplace formula require $\mathrm{Re}(s) > 0$.
  For convenience, the package also provides the integrability-only complex version
  (`Papers.arxiv_2402_10319.psiLaplaceTransform_psiCaputoDeriv_of_integrable`), the real
  $AC_\psi^n[a, b]$ specialization
  (`Papers.arxiv_2402_10319.realPsiLaplaceTransform_psiCaputoDeriv_of_isPsiAbsContOn`), and the
  real-$s$ $C^1$-on-$(a, \infty)$ variant
  (`Papers.arxiv_2402_10319.realPsiLaplaceTransform_psiCaputoDeriv`).

### 7. Convergence-strip hypotheses in Lemma 8 (Section 2, Eqs. (7)–(8))

- **Source location**: `Wanassi_Torres-accepted.tex` (Lemma 8, Eqs. (7)–(8)), `arXiv:2402.10319v1`.
- **Formalization adjustment**: The printed statement of Lemma 8 assumes only
  $\operatorname{Re}(\alpha) > 0$ and $|\lambda / s^\alpha| < 1$, omitting $\operatorname{Re}(s) > 0$,
  $\operatorname{Re}(\beta) > 0$, and the $\psi$-scale regularity assumptions. Moreover, for complex
  $s$ and $\alpha$, the inequality $|\lambda / s^\alpha| < 1$ alone does not guarantee convergence
  of the generalized $\psi$-Laplace integral (for example, at $\alpha = 1$, $\lambda = 2$, and
  $s = 1 + 10i$, we have $|\lambda / s| < 1$ while $\operatorname{Re}(s) = 1 < 2 = \lambda$).
  Under `IsPsiScaleOnIci a ψ`, the formalization proves both exact identities of Eqs. (7)–(8)
  in the real and complex settings with explicit convergence-strip hypotheses:
  - **Real case** (`Papers.arxiv_2402_10319.realPsiLaplaceTransform_mittagLefflerOne`,
    `Papers.arxiv_2402_10319.realPsiLaplaceTransform_rpow_mul_mittagLeffler`): $0 < \alpha, \beta, s$
    and $|\lambda| < s^\alpha$.
  - **Complex case** (`Papers.arxiv_2402_10319.psiLaplaceTransform_mittagLefflerOne`,
    `Papers.arxiv_2402_10319.psiLaplaceTransform_rpow_mul_mittagLeffler`):
    $0 < \operatorname{Re}(\alpha), \operatorname{Re}(\beta), \operatorname{Re}(s)$ and
    $\|\lambda\| \exp(\pi |\operatorname{Im}(\alpha)| / 2) < (\operatorname{Re} s)^{\operatorname{Re} \alpha}$.
