# Generalized Distribution Function of Relaxation Times with the Davidson–Cole Model as a Kernel (`arXiv:2401.06490v1`)

Lean 4 formalization of every compiled mathematical definition, construction, identity, and
theorem in Anis Allagui and Ahmed Elwakil, *Generalized Distribution Function of Relaxation Times
with the Davidson-Cole Model as a Kernel*, `arXiv:2401.06490v1`
(`man-v0.tex`).

## Scope

All declarations live in `namespace Papers.arxiv_2401_06490`, are proved without `sorry`, and
depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no new
axioms or `megatheorem`s are introduced, and no open conjectures are assumed.

Two minor typographical discrepancies in the source — Eq. (17) (`eq:ZfHN`, `man-v0.tex:201`,
printing fixed $\tau_\nu$ in place of the integration variable $\tau$) and Eq. (41) (`eq:ILT`,
`man-v0.tex:452`, printing the upper Fox $H$ parameter list in reversed order) — are verified by
counterexample and repaired in full generality; see [Formalization Notes](#formalization-notes).
Additional minor notational conventions and domain/convergence guards — including the Prabhakar
series convergence condition $s > \tau^{-1}$ in `Basic.lean`, the $O(|z|^{-2})$ half-plane
decay sufficiency condition `HasHalfPlaneDecay σ₀ 0` in `IteratedLaplace.lean`, strict
$0 < \kappa < 1$ for $H^{1,0}_{1,1}$ contour convergence in Eq. (53) (`man-v0.tex:559-567`), and
Fig. 5 (`man-v0.tex:576`) printing $\tau_\nu, g_\nu$ for $\tau_\kappa, g_\kappa$ — are
documented below. Figures 1, 2, 4, and 5 plot explicit formulas already formalized directly;
Figure 3 (`\label{fig3}`, `man-v0.tex:351–357`) defines the coupled 1D ladder and bifurcating
binary tree network formalized in `HavriliakNegami.lean`.

## Source & Attribution

- **Title**: *Generalized Distribution Function of Relaxation Times with the Davidson-Cole Model as a Kernel*
- **Author(s)**: Anis Allagui, Ahmed Elwakil
- **Copyright**: Copyright © 2024 Anis Allagui, Ahmed Elwakil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06490 (`arXiv:2401.06490v1`); arXiv physics.chem-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Paper Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [Papers/arxiv_2401_06490.lean](Papers/arxiv_2401_06490/) | Root export umbrella | Publicly re-exports all eight modules of `Papers.arxiv_2401_06490` |
| [Basic.lean](Papers/arxiv_2401_06490/Basic.lean) | Section 1, Eqs. (1)–(17) | Transfer function, Debye impedance & Nyquist semicircle (`debyeImpedanceComplex_nyquist_circle`), Dirac impulse convolution (`lintegral_debyeImpulseMeasure_eq`, `ofReal_debyeVoltageConvWithImpulse_eq_lintegral`, `lintegral_debyeImpulseMeasure_exp_neg`), DFRT integrals (`hnKernelDfrtNormalized`, `eq17_literal_degenerates`, `eq17_constant_tau_nu_counterexample`), CC/DC/HN normalized models, and Prabhakar time-domain Laplace verifications (`realLaplaceTransform_coleColeResponse`, `realLaplaceTransform_davidsonColeResponse`, `realLaplaceTransform_havriliakNegamiResponse`) |
| [IteratedLaplace.lean](Papers/arxiv_2401_06490/IteratedLaplace.lean) | Section 2, Eqs. (18)–(25) | Generalized DFRT (`genDfrtTransform`) and generalized Stieltjes transform (`stieltjesTransformPos`), dual distribution `dualDistribution` & recovery `recoverDfrt`, iterated Laplace factorization (`stieltjesTransformPos_eq_iterated_laplace`), two-stage Bromwich inversion recovery (`iterated_laplace_inversion_recovery`, `iterated_laplace_inversion_recovery_one`), and non-vacuity witnesses (`iterated_laplace_inversion_recovery_witness`, `iterated_laplace_inversion_recovery_one_witness`) |
| [FoxH.lean](Papers/arxiv_2401_06490/FoxH.lean) | Section 3.3, Eqs. (36)–(37) (`eq:H`) | General Mellin–Barnes adapters delegating to `FoxH.foxHKernel`, `FoxH.foxH`, and `Hypergeometric.foxHConvergenceCoeff` (`foxHKernelGeneral`, `foxHComplex`, `foxHReal`, `foxHDeltaStar`), pole-separation validity `FoxHStripValid` (with non-vacuity witnesses `foxHStripValid_one_one_one_one`, `foxHStripValid_one_zero_zero_one`), specialization `foxHReal_one_zero_one_one`, holomorphy, and vertical exponential decay |
| [FoxHTransforms.lean](Papers/arxiv_2401_06490/FoxHTransforms.lean) | Section 3.3, `eq:H` | Vertical integrability, contour-abscissa invariance (`foxHReal_abscissa_eq`), analyticity (`analyticOnNhd_foxHComplex`, `analyticOnNhd_foxHReal`), Mellin inversion & $L^2(\mu_\sigma)$ Plancherel membership (`hasMellin_foxHReal`, `memLp_two_mellinMeasure_foxHReal`), scaling/inversion/power-shift laws (`foxHReal_inv`, `foxHReal_rpow_mul`), and `(1 + a x) ^ (-p)` Mellin transform & $L^2(\mu_\sigma)$ membership |
| [FoxHLaplace.lean](Papers/arxiv_2401_06490/FoxHLaplace.lean) | Section 3.3, Eqs. (40)–(41) | Fox-$H$ forward Laplace rule (`realLaplaceTransform_rpow_mul_foxHReal`, `realLaplaceTransform_rpow_mul_foxHReal_append`), Lerch inverse-Laplace uniqueness (`eqOn_of_realLaplaceTransform_foxHReal_append`), and counterexample `eq41_reversed_counterexample` to the reversed parameter list in Eq. (41) |
| [ElementaryModels.lean](Papers/arxiv_2401_06490/ElementaryModels.lean) | Sections 3.1–3.2, Eqs. (26)–(34) | CPE DFRT (`cpeDfrt`, `cpeDfrt_one`, `genDfrtTransform_cpeDfrt`, `iteratedLaplace_cpeDfrt_eq`, Lerch uniqueness `cpeDfrt_eq_of_iteratedLaplace_eq`), Davidson–Cole DFRT (`dcDfrt`, `dcDfrt_one`, `genDfrtTransform_dcDfrt`, `iteratedLaplace_dcDfrt_eq`), and weak convergence of `dcDfrtProbMeasure` to `Measure.dirac τβ` as $p \to \beta^+$ (`tendsto_dcDfrtProbMeasure_dirac`, `tendsto_integral_dcDfrt_mul`) |
| [HavriliakNegami.lean](Papers/arxiv_2401_06490/HavriliakNegami.lean) | Section 3.3, Eqs. (35), (38)–(39), (42)–(45), Fig. 3 | Fox-$H$ formulas `one_add_rpow_neg_eq_foxHReal`, `one_sub_cpow_neg_eq_foxHComplex`, and `havriliakNegamiNormalizedComplex_eq_foxHComplex`; HN DFRT `hnDfrt` verified via both two-step iterated Laplace (`iteratedLaplace_hnDfrt_eq`) and Mellin–Parseval duality (`genDfrtTransform_hnDfrt`); CC ($\beta = 1$) & DC ($\alpha = 1$) reductions (`genDfrtTransform_hnDfrt_one_right`, `hasMellin_dcDfrt_eq_foxHKernelGeneral`); and the finite-stage + limiting self-similar 1D ladder and binary tree circuit (`tendsto_iterate_binaryTreeStepReal`, `tendsto_iterate_ladderStepReal`, `ladderAdmittanceNormalized_eq_havriliakNegami`) |
| [KohlrauschWilliamsWatts.lean](Papers/arxiv_2401_06490/KohlrauschWilliamsWatts.lean) | Section 3.4, Eqs. (46)–(53) | Stretched-exponential relaxation `kwwRelaxation`, integration-by-parts identity `realLaplaceTransform_kwwRelaxation` & Lerch characterizations, `exp_neg_eq_foxHReal_zero_one`, $H^{1,1}_{1,1}$ identities (`kwwNormalized_eq_one_sub_foxH11`, `kwwNormalized_eq_foxH11`), $H^{1,1}_{2,2} \to H^{1,0}_{1,1}$ reduction `kwwDfrt22_eq_kwwDfrt`, iterated Laplace verification `iteratedLaplace_kwwDfrt_eq`, and Mellin–Parseval DFRT proof `genDfrtTransform_kwwDfrt` |

## Upstream Dependencies

Built on `Mathlib`, `TauCeti`, and `PaperLib` canonical foundations (`Real.prabhakar`,
`Real.foxH1110`, `FoxH.foxHKernel`, `FoxH.foxH`, `Hypergeometric.foxHConvergenceCoeff`,
`MeasureTheory.integral_cpow_mul_eq_mellin_parseval`,
`MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq`, `LaplaceTransform.realLaplaceTransform`,
`HasHalfPlaneDecay`, `bromwichHalfPlaneReal`, `_root_.eq_of_laplace_eq_of_continuousOn`,
`TauCeti.integral_rpow_mul_one_add_rpow`, `TauCeti.integral_rpow_mul_one_sub_rpow`, and
`MeasureTheory.ProbabilityMeasure.tendsto_dirac_of_integral_dist_sq_tendsto_zero`).

## Formalization Notes

1. **Constant $\tau_\nu$ in the Havriliak–Negami kernel DFRT integral, Eq. (17) (`eq:ZfHN`, `man-v0.tex:201`, `arXiv:2401.06490v1`)**:
   - **Printed statement**: Eq. (17) prints the HN-kernel DFRT integral as
     $$Q^*_{\mathrm{HN}}(s) = \int_0^\infty \frac{g(\tau)}{(1 + (s \tau_\nu)^\alpha)^\beta} \, \mathrm{d}\tau \quad (0 < \alpha, \gamma \le 1),$$
     using the fixed constant $\tau_\nu$ in the denominator rather than the integration variable
     $\tau$ (and printing $\gamma$ in place of $\beta$ in the side condition).
   - **Mathematical discrepancy & counterexample**: Because $(1 + (s \tau_\nu)^\alpha)^{-\beta}$
     does not depend on $\tau$, the literal printed kernel factors completely out of the integral
     (`Papers.arxiv_2401_06490.eq17_literal_degenerates`), collapsing the transform to
     $(\int_0^\infty g(\tau)\,\mathrm{d}\tau) / (1 + (s \tau_\nu)^\alpha)^\beta$. As proved in
     `Papers.arxiv_2401_06490.eq17_constant_tau_nu_counterexample`, two distinct smooth
     normalized positive distributions $g_1(\tau) = e^{-\tau}$ and $g_2(\tau) = 100 e^{-100\tau}$
     produce identical values under the literal Eq. (17) integral for all $u > 0$, whereas the
     intended HN-kernel DFRT transform strictly separates them.
   - **Sharp repair**: `Papers.arxiv_2401_06490.hnKernelDfrtNormalized` formalizes the intended
     integral $\int_0^\infty g(\tau) / (1 + (s \tau)^\alpha)^\beta\,\mathrm{d}\tau$ over $\tau$
     (consistent with `man-v0.tex:204` and Florsch, Revil, and Camerlynck 2014), with
     specializations `hnKernelDfrtNormalized_eq_kernelDfrtNormalized` and
     `hnKernelDfrtNormalized_one_one` (reducing to `debyeDfrtNormalized`) in
     `Papers/arxiv_2401_06490/Basic.lean`.

2. **Reversed upper parameter list in Eq. (41) (`eq:ILT`, `man-v0.tex:452`, `arXiv:2401.06490v1`)**:
   - **Printed statement**: Eq. (41) prints the inverse Laplace transform rule as
     $$\mathcal{L}^{-1}\!\left[u^{-\rho} H^{m,n}_{p,q}\!\left[a u^{\sigma} \;\middle|\;
     \begin{array}{c}(a_p, A_p)\\(b_q, B_q)\end{array}\right]; t\right] =
     t^{\rho - 1} H^{m,n}_{p+1,q}\!\left[a t^{-\sigma} \;\middle|\;
     \begin{array}{c}(a_p, A_p), \dots, (a_1, A_1), (\rho, \sigma)\\
     (b_1, B_1), \dots, (b_q, B_q)\end{array}\right],$$
     printing the original upper parameter sequence $(a_1, A_1), \dots, (a_p, A_p)$ in reversed
     order $(a_p, A_p), \dots, (a_1, A_1)$ before $(\rho, \sigma)$.
   - **Mathematical discrepancy & counterexample**: Because the Mellin–Barnes kernel splits the
     upper parameters at index $n$ into numerator factors $\prod_{j=1}^n \Gamma(1 - a_j - A_j s)$
     and denominator factors $\prod_{j=n+1}^p \Gamma(a_j + A_j s)$, reversing `aParams` for
     $0 < n < p$ changes the integrand whenever the two subsets differ. Using the standard forward
     order $(a_1, A_1), \dots, (a_p, A_p), (\rho, \sigma)$ (as in Mathai, Saxena, and Haubold,
     *The H-Function: Theory and Applications*, 2010), the forward Laplace transform of
     $t^{\rho - 1} H^{m,n}_{p+1,q}[a t^{-\sigma}]$ matches Eq. (41) while the reversed list gives a
     strictly different function: `Papers.arxiv_2401_06490.eq41_reversed_counterexample` proves a
     standard-Lean-axioms counterexample for $(m, n, p, q) = (1, 1, 2, 1)$ with
     `aParams = [(1/4, 1/2), (1/2, 1/2)]`, `bParams = [(0, 2)]`, $\rho = \sigma = a = 1$, and
     $c = 1/2$, where the Mellin transforms at $s = 1/2$ differ by a factor of
     $\Gamma(1/4)\Gamma(3/4)/\Gamma(1/2)^2 = \sqrt{2} \neq 1$.
   - **Sharp repair**: With the corrected forward parameter append `aParams ++ [(ρ, σ)]`, both the
     forward Laplace evaluation
     `Papers.arxiv_2401_06490.realLaplaceTransform_rpow_mul_foxHReal_append` and the Lerch
     inverse-Laplace characterization
     `Papers.arxiv_2401_06490.eqOn_of_realLaplaceTransform_foxHReal_append` are proved in full
     generality in `Papers/arxiv_2401_06490/FoxHLaplace.lean` (and applied in
     `HavriliakNegami.lean` and `KohlrauschWilliamsWatts.lean`).

3. **Prabhakar series convergence half-line `s > τ⁻¹` (`Papers/arxiv_2401_06490/Basic.lean:613,659`, `arXiv:2401.06490v1`)**:
   - The time-domain Laplace transform evaluations
     `Papers.arxiv_2401_06490.realLaplaceTransform_havriliakNegamiResponse` (with
     `hs : τν⁻¹ < s`) and `Papers.arxiv_2401_06490.realLaplaceTransform_coleColeResponse` (with
     `hs : τα⁻¹ < s`) generalize $\alpha, \beta > 0$ beyond $(0, 1]$ and evaluate the Laplace
     integral via term-by-term integration of the Prabhakar series `Real.prabhakar` (`Eq. (13)`),
     which holds inside the series convergence disk $|-(s\tau)^{-\alpha}| < 1$, i.e.
     $s > \tau^{-1}$ (matching Prabhakar 1971 and sharp for $\alpha > 2$).

4. **Half-plane $O(|z|^{-2})$ Bromwich decay sufficiency (`Papers/arxiv_2401_06490/IteratedLaplace.lean:310,407`, `arXiv:2401.06490v1`)**:
   - In Section 2 (Eqs. (24)–(25), `man-v0.tex:248–263`), the source states the iterated inverse
     Laplace recovery formally without specifying contour-convergence hypotheses.
     `Papers.arxiv_2401_06490.iterated_laplace_inversion_recovery` and
     `Papers.arxiv_2401_06490.iterated_laplace_inversion_recovery_one` instantiate $\mathcal{L}^{-1}$
     via `bromwichHalfPlaneReal` under `HasHalfPlaneDecay σ₀ 0 Q_c` (complex differentiability on
     $\{\mathrm{Re}(z) > \sigma_0\}$ with uniform decay $\|Q_c(z)\| \le C (1 + \|z\|)^{-2}$ on
     every closed half-plane $\mathrm{Re}(z) \ge \sigma_1 > \sigma_0$) and
     `HasHalfPlaneDecay 0 0 (LaplaceTransform.laplaceTransform D)`, together with `ContinuousOn`
     and exponential-weighted `IntegrableOn` regularity for Lerch Laplace uniqueness. When $p \ge 2$,
     nonnegative densities satisfy these hypotheses (`iterated_laplace_inversion_recovery_witness`);
     when $p = 1$, $O(|z|^{-2})$ decay of $Q(z) = \mathcal{L}[\mathcal{L}[D]](z)$ restricts the
     $p = 1$ theorem to signed densities satisfying $\int_0^\infty D(\lambda)\,\mathrm{d}\lambda = 0$
     (`iterated_laplace_inversion_recovery_one_witness`).

5. **Strict exponent range $0 < \kappa < 1$ and Fig. 5 caption notation (`man-v0.tex:503,559-567,576`, `arXiv:2401.06490v1`)**:
   - Eq. (46) (`man-v0.tex:503`) states $0 < \kappa \le 1$, whereas the $H^{1,0}_{1,1}$ DFRT
     identity Eq. (53) (`man-v0.tex:559-567`) requires $0 < \kappa < 1$ so that $A_1 = \kappa <
     1 = B_1$ in `Real.foxH1110` (at $\kappa = 1$, $\rho_1$ is pure Debye relaxation). In Fig. 5
     (`man-v0.tex:576`), the caption prints $\tau_\nu = 1$ and the panel prints $g_\nu(\tau)$ in
     place of $\tau_\kappa = 1$ and $g_\kappa(\tau)$.
