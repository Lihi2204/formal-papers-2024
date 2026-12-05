# Formalization of `arXiv:2401.10981v1` (*Smoothed asymptotics: from number theory to QFT*)

## Source & Attribution

- **Title**: *Smoothed asymptotics: from number theory to QFT*
- **Author(s)**: Antonio Padilla, Robert G. C. Smith
- **Copyright**: Copyright © 2024 Antonio Padilla, Robert G. C. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10981 (`arXiv:2401.10981v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the compiled mathematical content of `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`) inside `namespace Papers.arxiv_2401_10981` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

All major objects are built on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Half-line Schwartz regulators (`IsHalfLineSchwartz`, `IsRegulator`) are bridged two-way to Mathlib's `SchwartzMap ℝ ℝ` (`isHalfLineSchwartz_of_schwartzMap`, `IsHalfLineSchwartz.exists_schwartzMap`) and `Mathlib.Analysis.MellinTransform` (`hasMellin_ofReal`).
- Number-theoretic series and Euler–Maclaurin summation use Mathlib's `bernoulli'`, `sum_Ico_pow`, `riemannZeta`, and `PaperLib`'s `Asymptotics.sum_Ioc_euler_maclaurin_iteratedDeriv` (`PaperLib.Analysis.Asymptotics.EulerMaclaurin`).
- 4D Euclidean/Minkowski one-fold irreducible loop integrals (ILIs) integrate over `EuclideanSpace ℝ (Fin 4)` via `MeasureTheory.integral_comp_norm` (`PaperLib.Analysis.HarmonicAnalysis.DavidJourne.RadialWavelet`) with the mostly-positive signature `PseudoEuclidean.minkowski13Sign` (`PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace`).
- Digamma evaluations of Schwinger proper-time regulators reuse `TauCeti`'s `Real.digamma` (`TauCeti.Analysis.SpecialFunctions.Gamma.Real`) and `TauCeti.integral_pow_mul_exp_neg_mul_Ioi`.
- Fermion vacuum polarisation Dirac traces use genuine 4×4 complex matrix Clifford representations constructed via `CliffordAlgebra.nonempty_algEquiv_matrix_of_finrank_eq_two_mul` (`TauCeti.RepresentationTheory.Spin.Structure`).

Minor discrepancies identified in the source text are formalized with counterexamples and repaired formulations documented in [Formalization Notes](#formalization-notes). Note also that `vacPolFermionReg` in `VacuumPolarisation.lean` omits the overall $-4 N_f g^2 C_2 \delta^{ab}$ prefactor to match the proportionality normalization of the regularised vacuum-polarisation equation in Appendix A (`QFT1PRDv1revised.tex:602–603`), while `vacPol_prefactor_eq_neg_sixteen` and `not_eq_neg_four_vacPol_prefactor` in `Errata.lean` track the explicit prefactor identity in the fermion vacuum-polarisation equation in Appendix A (`QFT1PRDv1revised.tex:593`).

## Module Map

| Module | Paper Section(s) | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2401_10981` | Root export | Re-exports all 10 submodules |
| `Defs` | §2.2, §3.1.1 (Eq. 56) | `IsHalfLineSchwartz`, `IsRegulator`, `mellinMoment`, `IsEnhancedOrder`, `IsEnhancedRange`, `gammaFinitePart`, `gammaFinitePart_scale`, `mellinMoment_scale`, `exists_schwartzMap` |
| `SeriesAndEulerMaclaurin` | §2, §2.1 | `sum_Icc_one_id`/`sq`/`cube`, `nicomachus_sum_cubes`, `faulhaber_sum_pow`, `tsum_one_div_sq_eq`, `bernoulli'_recursion`, `bernoulli'_tsum_egf`, `bernoulli'_two_mul_isEquivalent`, `not_convergent_euler_maclaurin_inv_add_one`, `periodicBernoulli_eq_bernoulli_aeval`, `bernoulliPoly_tsum_egf`, `sum_Icc_euler_maclaurin`, `ramanujanApprox`, `eulerMaclaurin_ramanujan_finite`, `not_literal_eq_198`, `ramanujanApprox_monomial`, `ramanujanApprox_sub`, `ramanujanApprox_one_convergent` |
| `SmoothedAsymptotics` | §2, §2.2 | `not_summable_pnat_cpow`, `not_tendsto_sum_Icc_cpow`, `riemannZeta_functional_eq`, `bernoulli'_odd_eq_zero`, `stepCutoff`, `grandi_tsum_exp`, `tendsto_grandi_exp`, `tsum_pnat_euler_maclaurin`, `smoothed_monomial_asymptotics`, `smoothed_poly_asymptotics`, `ramanujan_cancellation_tendsto`, `tendsto_smoothed_monomial_of_isEnhancedOrder`, `tendsto_smoothed_poly_of_isEnhancedRange` |
| `EnhancedRegulators` | §2.2 (Eq. 26, Algs. 1–2, Laguerre) | `trigRegulator`, `expCosRegulator`, `mellinMoment_expCosRegulator`, `tendsto_sum_pnat_mul_expCosRegulator`, `alg1Regulator_isEnhancedOrder`, `alg2_single_isEnhancedOrder`, `alg2_range_isEnhancedRange`, `laguerreRegulator_isEnhancedRange` |
| `IrreducibleLoopIntegrals` | §3.1, §3.1.1 | `minkowskiMetricInv`, `symTensor4`, `scalarILI`, `tensorILI2`, `tensorILI4`, `integral_euclid_mul_mul_radial`, `integral_euclid_mul4_radial`, `tensorILI2_eq_scalarILI`, `tensorILI4_eq_scalarILI`, `scalarILI_eq_radial`, `scalarILI_tendsto_of_pos`, `scalarILI_zero_isLittleO`, `scalarILI_neg_one_isLittleO`, `scalarILI_neg_add_two` |
| `GaugeInvariance` | §3.2 | `WuCond1`, `WuCond2`, `tildeTheta`, `tildeKappa`, `wuCond1_iff_scalarILI`, `wuCond2_iff_scalarILI`, `wuCond1_of_one_le`, `wuCond2_of_one_le`, `wuCond1_zero_iff`, `wuCond2_zero_iff`, `wuCond1_neg_one_iff`, `wuCond2_neg_one_iff`, `rescaledRegulator`, `wuCond_rescaledSolution`, `exists_wuCond_solution` |
| `SchwingerRegulators` | §2.2 (Alg. 3) | `lambdaIntegral`, `lambdaRegulator`, `IsSchwingerCutoff`, `isSchwingerCutoff_smoothTransition`, `contDiff_lambdaRegulator`, `isRegulator_lambdaRegulator`, `mellinMoment_lambdaRegulator`, `schwingerCoeff_strictAnti`, `enhLambdaRegulator_isEnhancedOrder`, `exists_neg_of_isEnhancedOrder` |
| `VacuumPolarisation` | Appendix A | `PseudoEuclidean.minkowskiInner`, `IsDiracGamma`, `exists_isDiracGamma`, `gamma5_mul_gamma5`, `trace_diracVacuumNumerator`, `feynmanMassSq`, `feynman_param_inv_mul`, `feynman_denom_shift`, `feynman_numerator_shift`, `integral_euclid_coord_mul_radial`, `vacPolFermionReg`, `vacPolFermionReg_eq_wickShiftLoopIntegral`, `quadILI_uniform_tendsto_of_wuCond1`, `vacPolFermionReg_ward_left`, `vacPolFermionReg_ward_right`, `exists_vacPolFermionReg_ward` |
| `SchwingerProperTime` | §3.2.1 | `sptScalarILI`, `sptDenom`, `sptGenRegulator`, `sptScalarILI_eq_scalarILI_sptEta`, `tendsto_sptDenom_nhds_factorial`, `tendsto_sptGenRegulator_nhds_lambdaRegulator`, `spt_alpha_neg_one_enhanced_order_one`, `HasSchwingerDeriv`, `gammaFinitePart_lambdaRegulator`, `gammaFinitePart_lambdaRegulator_diff_theta`/`kappa`, `spt_wuCond_zero_holds`, `not_spt_wuCond_neg_one` |
| `Errata` | §2 (`line 156`), §2.2 (`lines 284, 304–306`), Appendix A (`lines 593, 597, 598`) | `ramanujanApprox_not_stable`, `not_tendsto_smoothed_monomial_nat_zero_riemannZeta`, `expInvCutoff`, `not_contDiff_two_extension_lambdaIntegral_expInvCutoff`, `not_tendsto_vacPolFermionErratum_atTop`, `vacPol_prefactor_eq_neg_sixteen`, `not_eq_neg_four_vacPol_prefactor`, `not_feynman_denom_shift_minus`, `exists_feynmanMassSq_minus_neg`, `exists_joint_paper_pipeline_witness` |

## Verification

On the frozen commit, the formalization passes:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2401_10981`
- `lake exe axioms --module Papers.arxiv_2401_10981`

## Formalization Notes

All notes below pertain strictly to the compiled source `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`, Antonio Padilla & Robert G. C. Smith, *Smoothed asymptotics: from number theory to QFT*), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each item has been repaired and accompanied by a formal counterexample.

### 1. Finite Euler–Maclaurin / Ramanujan Formula (`QFT1PRDv1revised.tex:198`)

- **Compiled statement**: The Euler–Maclaurin expansion in Section 2.1 (Eq. 12, `QFT1PRDv1revised.tex:198`) writes
  $$\sum_{n=1}^N f(n) = \int_a^N dx\,f(x) + \frac{f(N)}{2} + \sum_{k=2}^m \frac{B_k}{k!} f^{(2k-1)}(N) + (-1)^m \int_N^\infty dx\,\frac{b_m(x)}{(2m)!} f^{(m)}(x) + C_m(f, a),$$
  printing $f^{(2k-1)}(N)$ in the Bernoulli boundary sum and $(2m)!$ in the remainder denominator.
- **Comparison with paper and Lean counterexample**: Compare Eq. (7) (`QFT1PRDv1revised.tex:175`) and the defining formula for $C_m(f, a)$ (Eq. 13, `QFT1PRDv1revised.tex:202`), which use $f^{(k-1)}(N)$ and $m!$. Theorem `Papers.arxiv_2401_10981.not_literal_eq_198` (`SeriesAndEulerMaclaurin.lean`) exhibits the explicit smooth exponentially decaying counterexample $f(x) = e^{-2x}$ with $m = 2$, $N = 1$, $a = 1$ refuting the literal `(2k-1)` / `(2m)!` formula.
- **Formalized repair**: `Papers.arxiv_2401_10981.eulerMaclaurin_ramanujan_finite` (`SeriesAndEulerMaclaurin.lean`) formalizes the corrected identity with $f^{(k-1)}(N)$ and $m!$.

### 2. Summation Index `n = 0` vs. `n = 1` at `z = 0` (`QFT1PRDv1revised.tex:284`)

- **Compiled statement**: Section 2.2 states that using an enhanced regulator of order $z$ on $S(z) = \sum_{n=0}^\infty n^z$ yields convergence to $\zeta(-z)$ as $N \to \infty$ by Eq. (22).
- **Discrepancy and Lean counterexample**: Eq. (22) (`QFT1PRDv1revised.tex:260`) sums over $n \ge 1$. When $z \ge 1$, the $n = 0$ term $0^z = 0$ vanishes so both conventions agree (`Papers.arxiv_2401_10981.tendsto_smoothed_monomial_nat_of_isEnhancedOrder` in `SmoothedAsymptotics.lean`). However, at $z = 0$ (with standard $0^0 = 1$), the $n = 0$ term contributes $\eta(0) = 1$, so the sum from $n = 0$ converges to $1 + \mathrm{Re}\,\zeta(0) = 1/2 \ne -1/2 = \mathrm{Re}\,\zeta(0)$. Theorems `Papers.arxiv_2401_10981.tendsto_smoothed_monomial_nat_zero_of_isEnhancedOrder`, `Papers.arxiv_2401_10981.not_tendsto_smoothed_monomial_nat_zero_riemannZeta`, and `Papers.arxiv_2401_10981.not_tendsto_smoothed_monomial_nat_zero_laguerre` (`Errata.lean`) prove this discrepancy for every `IsEnhancedOrder 0` regulator and explicitly for `laguerreRegulator 0`.
- **Formalized repair**: `Papers.arxiv_2401_10981.tendsto_smoothed_monomial_of_isEnhancedOrder` (`SmoothedAsymptotics.lean`) uses the $n \ge 1$ index matching Eq. (22) for all $z \in \mathbb{N}$ (and `tendsto_smoothed_monomial_nat_of_isEnhancedOrder` proves the $n \ge 0$ version for $z \ge 1$).

### 3. Schwinger Regulator Definition at `x = 0` and Cutoff Decay Hypotheses (`QFT1PRDv1revised.tex:304–306`)

- **Compiled statement**: Eq. (28) defines
  $$\lambda_n(x) = \frac{1}{(n-1)!} \int_0^\infty \frac{du}{u} \rho(u) (ux^2)^n e^{-ux^2}$$
  under the hypotheses that $\rho$ is bounded, $\rho(u) \to 0$ faster than any power as $u \to 0$, and $\rho(u) \to 1$ as $u \to \infty$, stating that these properties guarantee $\lambda_n$ is Schwartz with $\lambda_n(x) \to 1$ as $x \to 0^+$.
- **Discrepancies and Lean counterexamples**:
  1. Literally at $x = 0$, the integrand vanishes identically for all $n \ge 1$, giving `lambdaIntegral n ρ 0 = 0 ≠ 1` (`not_isRegulator_lambdaIntegral` in `Errata.lean`).
  2. The stated decay/boundedness assumptions on $\rho$ alone do not ensure smoothness of $\lambda_1$ at $x = 0$ (even after setting $\lambda_1(0) = 1$). The cutoff `expInvCutoff` ($\rho(u) = e^{-1/u}$ for $u > 0$ and $0$ for $u \le 0$) is continuous on $\mathbb{R}$, smooth on $(0, \infty)$, satisfies $0 \le \rho(u) \le 1$, decays faster than every power $u^k$ as $u \to 0^+$, and converges to $1$ as $u \to \infty$ (`expInvCutoff_bounds`, `contDiffOn_expInvCutoff_Ioi`, `tendsto_expInvCutoff_div_pow_zero`, `continuous_expInvCutoff`, `tendsto_expInvCutoff_atTop` in `Errata.lean`). Yet $(1 - \lambda_1(x))/x^2 \to +\infty$ as $x \to 0^+$ (`tendsto_one_sub_lambdaIntegral_div_sq_expInvCutoff`), so no extension of `lambdaIntegral 1 expInvCutoff` to $\mathbb{R}$ is $C^2$, let alone `IsHalfLineSchwartz` or `IsRegulator` (`not_contDiff_two_extension_lambdaIntegral_expInvCutoff`, `not_isHalfLineSchwartz_extension_lambdaIntegral_expInvCutoff` in `Errata.lean`).
- **Formalized repair**: `lambdaRegulator` (`SchwingerRegulators.lean`) extends `lambdaIntegral` continuously by `1` at $x = 0$, and `IsSchwingerCutoff` requires continuity on $(0, \infty)$, boundedness, rapid decay at $0^+$, and rapid decay of $1 - \rho(u)$ as $u \to \infty$ (yielding `contDiff_lambdaRegulator` and `isRegulator_lambdaRegulator`).

### 4. Appendix A Vacuum Polarisation Index, Prefactor, and Mass-Factor Sign (`QFT1PRDv1revised.tex:593, 597, 598, 603`)

- **Third ILI index in the ILI-decomposed vacuum-polarisation equation (Appendix A, line 597) vs. the regularised vacuum-polarisation equation (Appendix A, line 603)**: The ILI-decomposed equation at line 597 prints $I_2(\mathcal{M})$ ($\alpha = -1$) in the transverse term $+ 2x(1-x)(p^2 g_{\mu\nu} - p_\mu p_\nu) I_2(\mathcal{M})$, which the regularised equation at line 603 corrects to $I_0(\mathcal{M})$ ($\alpha = 0$). Using $I_2$ introduces a spurious $\mathcal{O}(\Lambda^2)$ divergence proportional to $p^2 g_{\mu\nu} - p_\mu p_\nu$, proved by `Papers.arxiv_2401_10981.tendsto_scalarILI_neg_one_sub_zero_atTop` and `Papers.arxiv_2401_10981.not_tendsto_vacPolFermionErratum_atTop` (`Errata.lean`). The formalization of the regularised tensor in `VacuumPolarisation.lean` (`vacPolFermionReg`) follows the corrected regularised equation (line 603) with `scalarILI 0`.
- **Prefactor in the fermion vacuum-polarisation equation (Appendix A, line 593) vs. the ILI-decomposed equation (Appendix A, line 597)**: The fermion vacuum-polarisation equation at line 593 includes an explicit factor $4$ alongside $(ig)^2 \mathrm{Tr}[\gamma_\mu(\slashed{k}+m)\gamma_\nu(\slashed{k}+\slashed{p}+m)]$. Since the 4-dimensional Dirac matrix trace already contributes a factor of $4$ (`trace_diracVacuumNumerator` in `VacuumPolarisation.lean`), literal evaluation gives $-16 N_f C_2 g^2 [\dots]$ (`Papers.arxiv_2401_10981.vacPol_prefactor_eq_neg_sixteen` in `Errata.lean`) rather than $-4 N_f C_2 g^2 [\dots]$ as in the ILI-decomposed equation at line 597 (disproved at unit parameters by `Papers.arxiv_2401_10981.not_eq_neg_four_vacPol_prefactor`).
- **Feynman-shifted mass sign (`line 598`)**: While Section 3.1.1 (`line 406`) specifies mostly-positive Minkowski signature $g_{\mu\nu} = \mathrm{diag}(-1, 1, 1, 1)$ with $k^2 = g_{\mu\nu} k^\mu k^\nu$, line 598 prints $\mathcal{M} = m^2 - x(1-x)p^2$ (using the mostly-negative sign for $p^2$ and omitting the square on $\mathcal{M}^2$). In mostly-positive signature, completing the square in `(1-x)(k^2 + m^2) + x((k+p)^2 + m^2)` gives `feynmanMassSq m p x = m ^ 2 + x * (1 - x) * PseudoEuclidean.minkowskiInner p p` (`feynman_denom_shift` in `VacuumPolarisation.lean`). Theorems `Papers.arxiv_2401_10981.not_feynman_denom_shift_minus` and `Papers.arxiv_2401_10981.exists_feynmanMassSq_minus_neg` (`Errata.lean`) prove that the literal minus sign fails the denominator square-completion identity at spacelike $p = (0, 0, 1, 0)$ and turns negative at $p = (0, 0, 3, 0)$, $m = 1$, $x = 1/2$, while the Ward identity proofs hold for any subthreshold positive mass-squared function on $[0, 1]$.
