# Lean 4 Formalization of `arXiv:2407.00027v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: A mathematical model for droplet separation by surface tension using contact cantilevers -- applications to *in situ* diagnosis and treatment
- **Author(s)**: Sonia Elizabeth Teodorescu
- **Copyright**: Copyright © 2024 Sonia Elizabeth Teodorescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00027 (`arXiv:2407.00027v1`); arXiv q-bio.TO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical model, exact ODE integrations, hypergeometric
representations, inverse parameter reconstructions, bounds, and near-perfect wetting asymptotics of
`arXiv:2407.00027v1` (`Cantilever_meniscus.tex`, together with
Figure 1 in `Graph.jpeg`).

- All declarations reside strictly in `namespace Papers.arxiv_2407_00027`.
- Every theorem and lemma is proved under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with no custom axioms or `sorry`.
- Seven local statement/constant/factor discrepancies in the source preprint (`Cantilever_meniscus.tex:138`,
  Eq. (3.2), Eq. (3.9), Eq. (3.10), Eq. (3.11), the quadratic `₃F₂` coefficient,
  the Gamma reflection ratio and logarithmic constant `c`, and Eq. (3.17)/Eq. (3.18))
  are formally disproved under standard Lean axioms and repaired with complete proofs; see
  [Formalization Notes](#formalization-notes).
- Cited empirical STP benchmark numbers (`Cantilever_meniscus.tex:451–458`, citing external data
  for water/blood and mercury) and Section 4 biomedical/clinical application prose
  (`Cantilever_meniscus.tex:540–546`) are non-theorem empirical/application discussion and lie
  outside formal mathematical theorem statements.

## Module Structure

| Module | Coverage (`Cantilever_meniscus.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [../arxiv_2407_00027.lean](Papers/arxiv_2407_00027/) | Top-level umbrella export | Public re-export of all five submodules |
| [MeniscusODE.lean](Papers/arxiv_2407_00027/MeniscusODE.lean) | §§3.1–3.2 (lines 130–250): Eq. (3.1), curvature `dφ/dℓ`, Eq. (3.2), Eq. (3.3), Eq. (3.4), Remark 1, Eq. (3.5), Eq. (3.6), Eq. (3.7) | `verticalCurvature`, `parametricVerticalCurvature`, `no_blowup_meniscus_solution`, `first_integral_meniscus`, `meniscusCurve`, `meniscusCurve_solves_ode`, `eq_meniscusCurve_of_ode`, `unique_angle_and_curve_of_height`, `meniscusCurve_nonvacuity_witness` |
| [DropletAreaInverse.lean](Papers/arxiv_2407_00027/DropletAreaInverse.lean) | §§3.3–3.3.1 (lines 365–451): Eq. (3.13), `\mathcal{V} = L \cdot \mathcal{A}`, Eq. (3.14), Eq. (3.15), Eq. (3.16), bounds, `\Theta(\mathcal{H}^2)` | `dropletSectionArea`, `dropletSectionArea_meniscusCurve`, `dropletVolume`, `inverseAngle`, `inverseCapillaryRatio`, `inverse_solution_of_system`, `existsUnique_system_of_area_height`, `antitoneOn_area_height_ratio`, `capillary_ratio_bounds`, `capillary_ratio_isTheta`, `droplet_area_inverse_nonvacuity_witness` |
| [PinchOffHypergeometric.lean](Papers/arxiv_2407_00027/PinchOffHypergeometric.lean) | §3.2.1–§3.3 (lines 258–364): Eq. (3.8), Eq. (3.9), `₃F₂` formula, Eq. (3.10), Remark 2 divergence, Eq. (3.11), Eq. (3.12) | `meniscusIntegral`, `heightWidthFactor`, `pinchoff_integral_repaired`, `meniscusIntegral_eq_generalized_three_two`, `height_eq_heightWidthFactor_mul_width`, `hyper_pinchoff_repaired`, `strictMonoOn_heightWidthFactor`, `tendsto_heightWidthFactor_zero`, `existsUnique_angle_of_height_width_ratio`, `effective_surface_tension_div_density`, `pinchoff_hypergeometric_nonvacuity_witness` |
| [HypergeometricAsymptotics.lean](Papers/arxiv_2407_00027/HypergeometricAsymptotics.lean) | §3.3.2 (lines 462–498): `₃F₂` series, Gamma ratio, near-wetting logarithmic expansion & constant `c` | `generalizedCoeff_threeTwo_two`, `threeTwo_series_expansion_approx`, `gamma_reflection_ratio_eq`, `meniscusIntegralAsympConst`, `trueThreeTwoAsympConst`, `tendsto_meniscusIntegral_add_log`, `tendsto_threeTwo_cos_sq_add_log`, `tendsto_threeTwo_one_sub_sq_add_log`, `paperAsympConst`, `not_tendsto_threeTwo_paper_formula` |
| [NearPerfectWetting.lean](Papers/arxiv_2407_00027/NearPerfectWetting.lean) | Remark 2 & §3.3.2 (lines 330–345, 498–536): `\mathcal{F}^{-1}`, dichotomy, Eq. (3.17), Eq. (3.18), beyond-all-orders accuracy | `truePrefactorA`, `paperPrefactorA`, `tendsto_angle_mul_exp_pinchoff`, `pinchoffAngle`, `tendsto_pinchoffAngle_nhdsGT_zero`, `tendsto_angle_iff_tendsto_height_width_ratio`, `remark2_near_perfect_wetting_dichotomy`, `repaired_algorithm_asymptotic`, `literal_wetting_expansion_false`, `literal_algorithm_false`, `near_perfect_wetting_nonvacuity_witness` |

## Verification

Build and check the complete formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_00027
lake exe axioms --module Papers.arxiv_2407_00027
```

## Formalization Notes

This note records the statement discrepancies identified when formalizing
`Cantilever_meniscus.tex` (`arXiv:2407.00027v1`), together with the
standard-Lean-axioms counterexamples/refutations and sharp mathematical repairs formalized in
`namespace Papers.arxiv_2407_00027`.

1. **Missing square on `\dot{z}` in the parametric curvature denominator (`Cantilever_meniscus.tex:138`, `arXiv:2407.00027v1`)**
   - **Source statement**: The parametric curvature formula writes
     `[(\dot{z}) + (\dot{x})^2]^{3/2}` in the denominator instead of `[(\dot{z})^2 + (\dot{x})^2]^{3/2}`.
   - **Formal refutation & repair**: For the smooth regular curve `x(t) = t^2, z(t) = 2t` at `t = 1`,
     `Papers.arxiv_2407_00027.literalParametricCurvature_counterexample` (`MeniscusODE.lean`) proves
     that the literal denominator evaluates to `4 / 6^{3/2}` rather than the true signed curvature
     `4 / 8^{3/2}`. The repaired definition `Papers.arxiv_2407_00027.parametricVerticalCurvature`
     satisfies both `d\varphi / d\ell` (`parametricVerticalCurvature_eq_dphi_dl`) and reduction to
     `verticalCurvature` on graphs `z(t) = t` (`parametricVerticalCurvature_graph`).

2. **Incompatible boundary blow-up `\lim_{z \to H^-} x(z) = \infty` in Eq. (3.2) (`Cantilever_meniscus.tex:148`, `arXiv:2407.00027v1`)**
   - **Source statement**: Eq. (3.2) specifies `x : [0, H] \to [W_0, \infty)` with
     `\lim_{z \to H^-} x(z) = \infty` alongside the hydrostatic ODE Eq. (3.1) (`\rho g z = \sigma \kappa_v`).
   - **Formal refutation & repair**: `Papers.arxiv_2407_00027.no_blowup_meniscus_solution`
     (`MeniscusODE.lean`) proves that for every `ρ, g, σ, H > 0` and every `C^2` solution `x` of
     Eq. (3.1) on `(0, H)` continuous on `[0, H)`, the integral invariant forces `|\dot{x}(z)|`
     to grow at worst like `(H - z)^{-1/2}`, so `x(z)` converges to a finite limit as `z \to H^-`
     and `¬ Tendsto x (𝓝[<] H) atTop`. Consistent with Section 3.2 (`Cantilever_meniscus.tex:184`),
     the right-endpoint condition is repaired by requiring horizontal-tangent blow-up
     `\lim_{z \to H^-} \dot{x}(z) = \infty`, which uniquely realizes `meniscusCurve`
     (`meniscusCurve_solves_ode`, `total_height_eq`, `eq_meniscusCurve_of_ode`, witnessed jointly in
     `meniscusCurve_nonvacuity_witness`).

3. **Missing factor of `2` in Eq. (3.9), Eq. (3.10), and Eq. (3.11) (`Cantilever_meniscus.tex:303,324,353`, `arXiv:2407.00027v1`)**
   - **Source statement**: Starting from `dx / d\lambda = (\mathcal{D} / 2) \lambda \cos\vartheta / \sqrt{(1+\lambda)(1-\lambda^2\cos^2\vartheta)}` (`Cantilever_meniscus.tex:290`), the factor `1 / 2` is dropped upon integrating `\lambda \in [-1, 0]`, giving `(W / H)\sqrt{(1+\cos\vartheta)/\cos\vartheta} = I(\cos\vartheta)` in Eq. (3.9), `\mathcal{F}(\vartheta)` with prefactor `3 / 4` in Eq. (3.10), and `3W / (4\mathcal{H})` in Eq. (3.11).
   - **Formal refutation & repair**: For every valid pinch-off equilibrium (`0 < ρ, g, σ, W` and
     `0 < \vartheta < \pi/2`), `Papers.arxiv_2407_00027.literal_pinchoff_integral_false`,
     `Papers.arxiv_2407_00027.literal_formula_false`, and
     `Papers.arxiv_2407_00027.literal_hyper_false` (`PinchOffHypergeometric.lean`) refute the
     literal equations. The repaired factor-of-`2` relations (`2W/H`, prefactor `3 / 2` in
     `heightWidthFactor`, and `3W / (2\mathcal{H})`) are proved in `pinchoff_integral_repaired`,
     `height_eq_heightWidthFactor_mul_width`, and `hyper_pinchoff_repaired` (with non-vacuity in
     `pinchoff_hypergeometric_nonvacuity_witness`).

4. **Quadratic coefficient `8 / 77` in the `₃F₂` power series (`Cantilever_meniscus.tex:469`, `arXiv:2407.00027v1`)**
   - **Source statement**: The expansion of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; \cos^2\vartheta)` lists
     `(8 / 77) \cos^4\vartheta` as the degree-`2` term.
   - **Formal refutation & repair**: By direct Pochhammer evaluation, the true degree-`2` term is
     `(16 / 77) x^2` (`Papers.arxiv_2407_00027.generalizedCoeff_threeTwo_two`), and
     `Papers.arxiv_2407_00027.literal_series_coeff_two_false` (`HypergeometricAsymptotics.lean`)
     proves it differs from `(8 / 77) x^2` for every `x ≠ 0`.

5. **Gamma reflection ratio `-3\sqrt{2}` (`Cantilever_meniscus.tex:486`, `arXiv:2407.00027v1`)**
   - **Source statement**: `-4 \Gamma(5/4)\Gamma(7/4)/\Gamma(1/2)^2` is equated to `-3\sqrt{2}`.
   - **Formal refutation & repair**: Using `\Gamma(5/4) = (1/4)\Gamma(1/4)`,
     `\Gamma(7/4) = (3/4)\Gamma(3/4)`, and Euler's reflection identity,
     `Papers.arxiv_2407_00027.gamma_reflection_ratio_eq` (`HypergeometricAsymptotics.lean`) proves
     the exact value is `-3\sqrt{2} / 4`, and `literal_gamma_ratio_false` refutes `-3\sqrt{2}`.

6. **Near-wetting `₃F₂` logarithmic asymptotic and constant `c` (`Cantilever_meniscus.tex:485–495`, `arXiv:2407.00027v1`)**
   - **Source statement**: `₃F₂(1/2, 1, 3/2; 5/4, 7/4; 1 - \vartheta^2)` is stated to behave as
     `-3\sqrt{2}\ln\vartheta + c` as `\vartheta \to 0^+`, where
     `c = -(\sqrt{3}/2)[\psi(1/2) + \psi(1) + 2\gamma + (1/8) ₄F₃(7/8, 9/8, 1, 1; 3/2, 2, 2; 1)]`.
   - **Formal refutation & repair**: `Papers.arxiv_2407_00027.tendsto_threeTwo_one_sub_sq_add_log`
     and `tendsto_threeTwo_cos_sq_add_log` (`HypergeometricAsymptotics.lean`) prove that
     `₃F₂(1/2, 1, 3/2; 5/4, 7/4; 1 - \vartheta^2) + (3\sqrt{2}/4)\ln\vartheta` converges to
     `trueThreeTwoAsympConst = (3/4)(2 - 2\sqrt{2} + \sqrt{2}(3\ln 2 - \ln(1 + \sqrt{2}))) < 0.86`,
     whereas `paperAsympConst` satisfies `1 < paperAsympConst` (`one_lt_paperAsympConst`), hence
     `paperAsympConst_ne_trueThreeTwoAsympConst`. The literal `-3\sqrt{2}\ln\vartheta` limits to
     `paperAsympConst` are refuted at both `1 - \vartheta^2` and `\cos^2\vartheta` in
     `not_tendsto_threeTwo_paper_formula` and `not_tendsto_threeTwo_cos_sq_paper_formula`.

7. **Near-perfect wetting prefactor `A` and exponent in Eq. (3.17) and Eq. (3.18) (`Cantilever_meniscus.tex:501–526`, `arXiv:2407.00027v1`)**
   - **Source statement**: Eq. (3.17) gives `\vartheta \simeq A \exp(-W / (4\mathcal{H}))` with
     `A = \exp(\sqrt{2} c / 2)`, and Eq. (3.18) gives
     `\sigma/\rho \simeq (g\mathcal{H}^2/4)[1 + (A^2/4)\exp(-W / (2\mathcal{H}))]`.
   - **Formal refutation & repair**: Combining item 3 (`2W/\mathcal{H}`) and item 6 yields
     `\vartheta \cdot \exp(2W/\mathcal{H}) \to truePrefactorA := 8 e^{\sqrt{2}-2} / (1 + \sqrt{2})`
     (`tendsto_angle_mul_exp_two_div_heightWidthFactor`, `tendsto_angle_mul_exp_pinchoff`) and
     `[(\sigma/\rho)/(g\mathcal{H}^2/4) - 1] \cdot \exp(4W/\mathcal{H}) \to truePrefactorA^2 / 4`
     (`repaired_algorithm_asymptotic` in `NearPerfectWetting.lean`). Meanwhile,
     `paperPrefactorA_ne_truePrefactorA`, `literal_wetting_expansion_false`,
     `literal_algorithm_false`, and `literal_pinchoff_formulas_false` prove that `paperPrefactorA ≠ truePrefactorA`
     and that the literal ratio expressions in Eq. (3.17) and Eq. (3.18) converge to `0`
     (hence not `1`) as `\vartheta \to 0^+`. The zeroth-order limit `\sigma/\rho \sim g\mathcal{H}^2/4`
     and beyond-all-orders accuracy `o((\mathcal{H}/W)^N)` for every `N` remain valid
     (`repaired_algorithm_asymptotic`, witnessed by `near_perfect_wetting_nonvacuity_witness`).
