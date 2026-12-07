# Algebraic Proof of Modular Form Inequalities for Optimal Sphere Packings

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seewoo Lee, *"Algebraic proof of modular form inequalities for optimal
sphere packings"*, `arXiv:2406.14659v4` (`arXiv math.NT`, 2024).

All mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, remarks,
and appendix identities of the paper are formalized inside `namespace Papers.arxiv_2406_14659`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external megatheorem axioms.

## Formalization Notes

Three minor discrepancies in statements of the compiled LaTeX source of Seewoo Lee, *"Algebraic
proof of modular form inequalities for optimal sphere packings"*, `arXiv:2406.14659v4`
(`main.tex`), were identified during formalization and verified with
machine-checked counterexamples alongside the sharp intended statements. None of these affects the
main proofs in Sections 3, 5, and 6. A fourth note documents the strict-positivity vs. nonnegativity
(`≥ 0`) and improper-integral ($t_0 \to \infty$) variants in Section 3.

### 1. Theorem 1.1, Eq. (4) (`main.tex`, line 100)

- **Source location**: Section 1, Theorem 1.1, Eq. `(4)` (`main.tex`, lines 98–103) vs.
  Section 5, Eq. `(53)` (`main.tex`, lines 676–682).
- **Note**: Theorem 1.1 defines
  $$\phi_0 = 1728 \frac{(E_2 E_4 - E_6)^2}{E_4^3 - E_6^2}, \qquad \psi_S = -128\left(\frac{\Theta_3^4 + \Theta_2^4}{\Theta_4^8} + \frac{\Theta_2^4 - \Theta_4^4}{\Theta_3^8}\right),$$
  and prints Eq. `(4)` with `> 0`:
  $$\phi_0(it) + \frac{36}{\pi^2}\psi_S(it) > 0.$$
  In Section 5 (`main.tex`, lines 676–682), the paper writes $F(z) = \Delta(z)\phi_0(z)$ and
  $G(z) = -2\Delta(z)\psi_S(z)$ (so $\phi_0 = F / \Delta$ and $\psi_S = -G / (2\Delta)$) with
  $\Delta(it) > 0$, and proves in Eq. `(53)` that
  $$F(it) - \frac{18}{\pi^2} G(it) < 0 \qquad (t > 0).$$
  Dividing Eq. `(53)` by $\Delta(it) > 0$ gives
  $$\phi_0(it) + \frac{36}{\pi^2}\psi_S(it) = \frac{F(it) - \frac{18}{\pi^2}G(it)}{\Delta(it)} < 0$$
  for all $t > 0$ (matching Section 2.4, lines 326–328, where $\psi_+ = -\phi_0$ and
  $\psi_- = \frac{36}{\pi^2}\psi_S$ satisfy $\psi_+(it) + \psi_-(it) > 0$). Thus the `> 0` sign in
  Eq. `(4)` is a typographical reversal for `< 0`.
- **Lean counterexample & sharp amended statement** (`Papers/arxiv_2406_14659/Dim8Inequalities.lean`):
  - Counterexample at $t = 1$ (`z = i`): `Papers.arxiv_2406_14659.thm_d8ineq2_literal_false_at_one`
    refutes `0 < (phi0_d8 (imagAxis 1 one_pos)).re + (36 / Real.pi ^ 2) * (psiS_d8 (imagAxis 1 one_pos)).re`.
  - Amended statement for all $t > 0$: `Papers.arxiv_2406_14659.thm_d8ineq` (together with
    `d8ineq1new` and `d8ineq2new`).

### 2. Section 3.1, Theorem 3.3 (`main.tex`, lines 385–399)

- **Source location**: Section 3.1, Theorem 3.3 (`main.tex`, lines 385–399).
- **Note**: Theorem 3.3 states that a smooth function $g : (0, \infty) \to \mathbb{R}$ is
  completely monotone if and only if there exists a unique nonnegative measure $\mu$ **on
  $(0, \infty)$** such that $g(t) = \int_0^\infty e^{-tu}\,\mathrm{d}\mu(u)$ (explicitly
  contrasting this with measures on $[0, \infty)$ on lines 398–399). Without an additional decay
  assumption at $\infty$, the representing measure $\mu$ must be allowed on $[0, \infty)$ (because an
  atom at $0$ contributes the constant term $\mu(\{0\})$): for the constant function $g(t) = 1$,
  which is smooth and completely monotone on $(0, \infty)$, the unique representing measure on
  $[0, \infty)$ is the Dirac mass $\delta_0$ at $0$, so no measure supported on $(0, \infty)$
  represents $g$. When $\lim_{t \to \infty} g(t) = 0$ (which holds for every cusp form in the
  application of Proposition 3.4), one indeed obtains $\mu(\{0\}) = 0$.
- **Lean counterexample & sharp amended statements**
  (`Papers/arxiv_2406_14659/PositiveQuasiModular.lean`):
  - Counterexample at $g(t) \equiv 1$: `Papers.arxiv_2406_14659.thm_bernstein_const_one_atom_at_zero`
    verifies smoothness and complete monotonicity of `fun _ : ℝ ↦ (1 : ℝ)` on `(0, ∞)`, checks
    representation by `Measure.dirac 0`, and refutes `∃ μ : Measure ℝ≥0, μ {0} = 0 ∧ TauCeti.RepresentsLaplaceOnIoi μ (fun _ ↦ 1)`.
  - Repaired general theorem on `[0, ∞)` (`ℝ≥0`): `Papers.arxiv_2406_14659.thm_bernstein`.
  - Repaired `(0, ∞)`-support version under `Tendsto g atTop (𝓝 0)`:
    `Papers.arxiv_2406_14659.measure_singleton_zero_eq_zero_of_tendsto_zero` and
    `Papers.arxiv_2406_14659.thm_bernstein_open_Ioi_of_tendsto_zero`.

### 3. Remark 4.5, Eq. (40) (`main.tex`, line 624)

- **Source location**: Section 4.2, Remark 4.5, Eq. `(40)` (`main.tex`, lines 622–626).
- **Note**: For $6 \mid w$, Remark 4.5 states
  $$X_{w+2}' = \frac{5w}{72} X_6 X_{w-2} + \frac{7w}{12} X_8 X_{w-4}$$
  (with $w \ge 12$ tacitly required so that $w - 2 \ge 10$ and $w - 4 \ge 8$ lie in the domain
  $w \ge 6$ of depth-1 extremal forms). Because $X_{w+2}$, $X_6 X_{w-2}$, and $X_8 X_{w-4}$ are all
  monic of vanishing order $w / 6$ in $q$, the leading $q^{w/6}$-coefficient of $X_{w+2}'$ is
  $w / 6$, whereas the right-hand side as printed has leading coefficient
  $\frac{5w}{72} + \frac{7w}{12} = \frac{47w}{72} \ne \frac{w}{6}$ (for instance, $47 / 6 \ne 2$ at
  $w = 12$). The denominator `12` in the second term is a typographical slip for `72`: replacing
  $\frac{7w}{12}$ by $\frac{7w}{72}$ yields $\frac{5w}{72} + \frac{7w}{72} = \frac{w}{6}$ and holds
  identically for all $w \ge 12$ divisible by $6$.
- **Lean counterexample & sharp amended statement** (`Papers/arxiv_2406_14659/ExtremalDepthOne.lean`):
  - Counterexample at $w = 12$: `Papers.arxiv_2406_14659.rem_kkd1eq2_literal_false_at_twelve`
    proves `D (X_depth1 14) ≠ (5 * 12 / 72) • (X6_1 * X_depth1 10) + (7 * 12 / 12) • (X8_1 * X_depth1 8)`.
  - Amended identity for all $w \ge 12$ with $6 \mid w$:
    `Papers.arxiv_2406_14659.rem_kkd1eq2_corrected` proves
    `D (X_depth1 (w + 2)) = (5 * w / 72) • (X6_1 * X_depth1 (w - 2)) + (7 * w / 72) • (X8_1 * X_depth1 (w - 4))`.

### 4. Section 3 strict positivity vs. nonnegativity (`≥ 0`) and $t_0 \to \infty$ integral (`main.tex`, lines 348–468)

- **Source location**: Section 3 (`main.tex`, line 349), Proposition 3.2, Proposition 3.5, Corollary 3.6, Remark 3.7 (Eq. `(29)`), and Proposition 3.9.
- **Note**: In `arXiv:2406.14659v4` (`main.tex`), $\mathcal{QM}_w^{s,+}$ is literally defined with strict positivity ($F(it) > 0$ for all $t > 0$), and Propositions 3.2, 3.5, Corollary 3.6, and Proposition 3.9 are stated with strict $> 0$ (while Remark 3.7 states Eq. `(29)` on $[t, t_0]$). The primary Lean definitions and theorems (`IsPosQuasiModular`, `prop_dpos`, `prop_serrepos`, `cor_serrepos`, `antiSerre_integral_solution`, `prop_poslevelincrease_pos`) match `arXiv:2406.14659v4` 1:1. To also cover the stronger/generalized nonnegativity (`≥ 0`) formulation (used in later revisions of the paper) and the $t_0 \to \infty$ improper-integral limit when $n_0 > k / 12$, the formalization additionally defines `IsNonnegQuasiModular` and proves `prop_dpos_nonneg`, `prop_dpos_of_nonneg_of_ne_zero`, `antiSerre_nonneg_on_Ioc`, `antiSerre_pos_of_nonneg_on_Ioc`, `prop_serrepos_nonneg`, `prop_serrepos_of_nonneg_pos`, `cor_serrepos_nonneg`, `cor_serrepos_of_nonneg`, `cor_serrepos_of_leading_coeff_pos_of_nonneg`, `antiSerre_integral_solution_Ioi`, and `prop_poslevelincrease_nonneg`.

## Source & Attribution

- **Title**: *Algebraic proof of modular form inequalities for optimal sphere packings*
- **Author(s)**: Seewoo Lee
- **Copyright**: Copyright © 2026 Seewoo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14659v4 (`arXiv:2406.14659v4`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Headline Results

Every mathematical section and appendix of `arXiv:2406.14659v4` (Appendix A is an overview of the
author's companion SageMath scripts) is formalized under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`UpperHalfPlane`, `ModularForm`,
`ModularForm.quasiModularSubmodule`, `EisensteinSeries.E2`, `ModularForm.E₄`, `ModularForm.E₆`,
`ModularForm.discriminant`, `ModularForm.eta`, `PowerSeries`, and `TauCeti.RepresentsLaplaceOnIoi`):

1. **Viazovska's 8-dimensional modular form inequalities (Theorem 1.1, §5, Appendices B.3–B.4)**:
   - `thm_d8ineq` (`Dim8Inequalities.lean`): for all $t > 0$, $\phi_0(it)$ and $\psi_S(it)$ are
     real-valued and satisfy
     $$\phi_0(it) - \frac{36}{\pi^2}\psi_S(it) > 0, \qquad \phi_0(it) + \frac{36}{\pi^2}\psi_S(it) < 0$$
     (corresponding to $F(it) + \frac{18}{\pi^2} G(it) > 0$ and $F(it) - \frac{18}{\pi^2} G(it) < 0$
     in Eq. `(52)`–`(53)`; see `## Formalization Notes` regarding the reversed inequality sign printed in Eq. `(4)`).
   - Both the differential-equation proof via $\partial_{22} \mathcal{L}_{1,0} > 0$ and Corollary
     3.6 (`prop_d8limit`, `d8ssf`, `d8ssg`, `isPosQuasiModular_L10_d8`, `prop_d8decrease`) and the
     second algebraic factorization proof in Appendix B.4 (`lem_d8ineqfactor`, `lem_L_d8_pos`) are
     proved in full.
2. **Cohn–Kumar–Miller–Radchenko–Viazovska 24-dimensional modular form inequalities (Theorem 1.2,
   §6.1–§6.3, Appendix B.5)**:
   - `thm_d24ineq` (`Dim24Harder.lean`): for all $t > 0$, $\varphi(it)$ and $\psi_S(it)$ are
     real-valued and satisfy
     $$\varphi(it) + \frac{432}{\pi^2}\psi_S(it) < 0, \qquad \varphi(it) - \frac{432}{\pi^2}\psi_S(it) > 0,$$
     and for all $t \ge 1$,
     $$t^{10}\left(\varphi\left(\frac{i}{t}\right) - \frac{432}{\pi^2}\psi_S\left(\frac{i}{t}\right)\right) \ge \frac{725760}{\pi} e^{2\pi t}\left(t - \frac{10}{3\pi}\right)$$
     (proved even in strict form `d24ineq3_strict` via `prop_d24harder` and Lemma 6.7
     `discriminant_imagAxis_lt_exp`).
3. **Kaneko–Koike conjecture for depth-1 extremal quasimodular forms & depth-2 exceptional cases
   (§4.1–§4.3, Appendices B.2 & C)**:
   - `cor_kkd1` & `cor_kkd1_normalized` (`ExtremalDepthOne.lean`): for every even $w \ge 6$,
     `X_depth1 w` is the unique normalized extremal quasimodular form of weight $w$ and depth $1$
     and is completely positive (`thm_kkd1`:
     $X_w' = \frac{5w}{72} X_6 X_{w-4} + \frac{7w}{72} X_8 X_{w-6}$ for $6 \mid w$, $w \ge 12$).
   - `X_depth2_isNormalizedExtremal`, `eq_X_depth2_of_isNormalizedExtremal`, and
     `prop_d2extposexceptional` (`ExtremalDepthTwo.lean`): construction, 3rd-order ODE, uniqueness
     for all even $w \ge 4$ ($w \ne 6$), Table 1 polynomials, and complete positivity of $X_{w,2}$
     for $w \le 14$.
4. **General theory of positive and completely positive quasimodular forms (§3)**:
   - Cones `IsPosQuasiModular`, `IsNonnegQuasiModular`, and `IsCompletelyPosQuasiModular`,
     characterization of complete positivity via Bernstein's theorem on $(0, \infty)$ with
     representing measure on $[0, \infty)$ (`thm_bernstein`, plus
     `thm_bernstein_const_one_atom_at_zero` and `thm_bernstein_open_Ioi_of_tendsto_zero` for the
     $(0, \infty)$ support condition under $g(t) \to 0$; see `## Formalization Notes`) and
     iterated `D`-positivity (`prop_composder`, `prop_composder_nonneg`), anti-derivative and
     anti-Serre positivity and nonnegativity criteria (`prop_dpos`, `prop_dpos_nonneg`,
     `prop_serrepos`, `prop_serrepos_nonneg`, `cor_serrepos`, `cor_serrepos_nonneg`,
     `antiSerre_pos_on_Ioc`, `antiSerre_nonneg_on_Ioc`, `antiSerre_integral_solution`,
     `antiSerre_integral_solution_Ioi`), cusp-order Serre preservation (`prop_serredercompos`),
     and $\Gamma_0(N)$ oldforms (`prop_poslevelincrease_pos`, `prop_poslevelincrease_nonneg`,
     `prop_poslevelincrease_completelyPos`).
5. **Cohn–Elkies linear programming bound (§2.4, Theorem 2.1)**:
   - `thm_sphereLP` and `thm_sphereLP_even` (`CohnElkies.lean`), proved for general measurable
     sphere packings in $\mathbb{R}^d$ via reduction to periodic packings and Poisson summation.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Analytic `q`-series infrastructure | `Papers/arxiv_2406_14659/DiskPowerSeries.lean` | `evalPS`, `DiskSummable`, `evalPS_mul`, `diskSummable_and_evalPS_tprod`, `normalizedDerivOfComplex_pnat_tsum` |
| §2.1, §2.3, Lem. 6.7 (Eisenstein, `Δ`, `i`-values, Serre) | `Papers/arxiv_2406_14659/EisensteinImagAxis.lean` | `imagAxis`, `E2_slash_S`, `E2_I_eq`, `E6_I_eq`, `isImagAxisPos_E4`, `isImagAxisPos_discriminant`, `discriminant_imagAxis_lt_exp`, `serreDerivative_discriminant_mul`, `iteratedSerreDerivative` |
| §2.2 (Jacobi thetanull, `η`/Siegel bridges, `H₃ = H₂ + H₄`, `T`/`S` slash) | `Papers/arxiv_2406_14659/JacobiTheta.lean` | `theta2`, `theta3`, `theta4`, `H2`, `H3`, `H4`, `jacobi_theta_fourth_identity`, `discriminant_eq_H2_H3_H4`, `H2_slash_T`, `H2_slash_S` |
| §2.2–§2.3, App. B.1 (`r_4`, `Γ(2)` modularity, `E₄(i)`, theta Serre) | `Papers/arxiv_2406_14659/JacobiThetaIdentities.lean` | `r4`, `H2_qHalf_expansion`, `E4_eq_H2_H4`, `E6_eq_H2_H4`, `E4_I_eq`, `serreDerivative_H2`, `serreDerivative_H4`, `serreDerivative_H2_pow_mul_H4_pow`, `H2_mem_quasiModularSubmodule` |
| §2.4, Thm. 2.1 (Cohn–Elkies LP bound) | `Papers/arxiv_2406_14659/CohnElkies.lean` | `IsCohnElkiesFunction`, `cohnElkies_lattice_packingDensity_le`, `thm_sphereLP`, `thm_sphereLP_even` |
| §3 intro, Props. 3.1 & 3.8 | `Papers/arxiv_2406_14659/QuasiModularPosDefs.lean` | `HasNonnegFourierCoeffs`, `IsPosQuasiModular`, `IsNonnegQuasiModular`, `IsCompletelyPosQuasiModular`, `discriminant_posQuasiModular_not_completelyPos`, `prop_dercompletepos`, `prop_serredercompos` |
| §3 imaginary-axis calculus & `E₂`/`Δ`/`η` restrictions | `Papers/arxiv_2406_14659/ImagAxisCalculus.lean` | `hasDerivAt_comp_imagAxis`, `iteratedDeriv_re_comp_imagAxis`, `e2ImagAxis`, `deltaImagAxis`, `etaImagAxis`, `normalizedDerivOfComplex_discriminant_has_zero_on_imagAxis`, `etaImagAxis_inv_rpow_bound` |
| §3.1–§3.3 (Props. 3.2, 3.4, 3.5, 3.9, Thm. 3.3, Cor. 3.6, Rem. 3.7) | `Papers/arxiv_2406_14659/PositiveQuasiModular.lean` | `prop_dpos`, `prop_dpos_nonneg`, `thm_bernstein`, `thm_bernstein_open_Ioi_of_tendsto_zero`, `prop_composder`, `prop_composder_nonneg`, `prop_serrepos`, `prop_serrepos_nonneg`, `cor_serrepos`, `cor_serrepos_nonneg`, `cor_serrepos_of_leading_coeff_pos`, `antiSerre_pos_on_Ioc`, `antiSerre_nonneg_on_Ioc`, `antiSerre_integral_solution`, `antiSerre_integral_solution_Ioi`, `prop_poslevelincrease_pos`, `prop_poslevelincrease_nonneg`, `prop_poslevelincrease_completelyPos` |
| §4.1–§4.2, App. B.3 (Lem. B.1), App. C depth 1 | `Papers/arxiv_2406_14659/ExtremalDepthOne.lean` | `IsExtremalQuasiModular`, `IsNormalizedExtremalQuasiModular`, `lem_lowpos`, `lem_auxidentity`, `X_depth1`, `oded1serre`, `oded1`, `lem_kkd1`, `thm_kkd1`, `cor_kkd1`, `cor_kkd1_normalized`, `rem_kkd1eq2_corrected`, `rem_kkd1eq3` |
| §4.3, Prop. 4.6, App. B.2, App. C depth 2 | `Papers/arxiv_2406_14659/ExtremalDepthTwo.lean` | `X_depth2`, `X8_2`, `d2eq1`, `d2eq2`, `d2eq3`, `d2ode_serre`, `d2ode2`, `X_depth2_isNormalizedExtremal`, `eq_X_depth2_of_isNormalizedExtremal`, `dx82`, `dx102`, `dx122`, `dx142`, `prop_d2extposexceptional` |
| Thm. 1.1, §5, App. B.3–B.4 (`d = 8` inequalities) | `Papers/arxiv_2406_14659/Dim8Inequalities.lean` | `phi0_d8`, `psiS_d8`, `F_d8`, `G_d8`, `L10_d8`, `prop_d8limit`, `d8ssf`, `d8ssg`, `lem_d8ineqfactor`, `lem_L_d8_pos`, `prop_d8decrease`, `thm_d8ineq` |
| §6.1–§6.2, App. B.5 (`d = 24` easy & hard inequalities) | `Papers/arxiv_2406_14659/Dim24EasyHard.lean` | `varphi_d24`, `psiS_d24`, `F_d24`, `G_d24`, `lem_F16identity`, `lem_serrederF16`, `cor_F16pos`, `d24ineq1`, `prop_d24limit`, `d24ssf`, `d24ssg`, `prop_d24decrease`, `d24ineq2` |
| §6.3, Lem. 6.9, Rem. 6.10 (`J₁`, `J₂`, `J₃`, `h(t)`) | `Papers/arxiv_2406_14659/Dim24AuxInequalities.lean` | `rem_pi_lt_octagon_lt_ten_thirds`, `lem_auxineq_J1`, `lem_auxineq_J2`, `J3_d24_re_pos_of_one_le`, `htinv`, `d24hardernonhomo`, `h_d24_pos_on_Ioc` |
| §6.3, Prop. 6.8, Thm. 1.2 (`d = 24` harder inequality & synthesis) | `Papers/arxiv_2406_14659/Dim24Harder.lean` | `Ltilde10_d24`, `g_d24`, `S18_identity`, `imagAxisSerreDeriv_thirty_Ltilde10_d24`, `prop_d24harder`, `d24ineq3`, `thm_d24ineq` |
