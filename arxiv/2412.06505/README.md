# Formalization of `arXiv:2412.06505v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emeric Bouin, Jérôme Coville, and Xi Zhang, *Acceleration or finite speed
propagation in integro-differential equations with logarithmic Allee effect* (`arXiv:2412.06505v1`).

## Scope & Verification

All mathematical assumptions, intermediate lemmas, propositions, and the four main theorems of
Sections 1–4 and Appendices A–B of `main-arxiv.tex` are formalized
and proved in full under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero custom axioms. Section 5 (*A numerical method based on an IMEX scheme*,
lines 2660–2939) presents a finite-difference discretization and numerical simulations without
formal theorem statements and is outside the theorem inventory.

Local repairable discrepancies found in intermediate statements during formalization (each paired
with a formally verified counterexample and sharp repair that preserves all four main theorems) are
documented below under `## Formalization Notes`.

## Source & Attribution

- **Title**: *Acceleration or finite speed propagation in integro-differential equations with
  logarithmic Allee effect*
- **Author(s)**: Emeric Bouin, Jérôme Coville, Xi Zhang
- **Copyright**: Copyright © 2024 Emeric Bouin, Jérôme Coville, Xi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.06505 (`arXiv:2412.06505v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `main-arxiv.tex` (`arXiv:2412.06505v1`),
eight local repairable discrepancies were identified in intermediate formulas and lemmas, and one
implicit kernel nontriviality hypothesis was made explicit. None affects the four main theorems
(Theorems 1.3, 1.4, 1.6, and 1.7), all of which hold as stated and are proved in full under
standard Lean axioms.

1. **Missing outer exponent $1 / \beta$ in Lemma 3.1(i), eq. (3.4)
   (`main-arxiv.tex:741`, `2964`, `arXiv:2412.06505v1`)**:
   - *Compiled text*: Writes $v_0^{-1}(y) \le \ln(C_L / y) + (p/\beta + \gamma) \ln\ln(e^{L^\beta} / y)$
     without the outer power $1/\beta$.
   - *Discrepancy*: Because $v_0^{-1}(v_0(x)) = x$ whereas the unexponentiated right-hand side grows
     like $x^\beta$ with $0 < \beta < 1$, the literal inequality fails as $y \to 0^+$ for every
     $\gamma > 0$.
   - *Formal disproof*: `Papers.arxiv_2412_06505.AlgUpper.exists_v0Inv_gt_unexponentiated` and
     concrete witness `Papers.arxiv_2412_06505.AlgUpper.not_aiv0_unexponentiated`
     ($\beta = 1/2$, $p = 1$, $L = 10$).
   - *Sharp repair*: Raising the right-hand side to $1/\beta$ gives the sharp two-sided estimate
     proved in `Papers.arxiv_2412_06505.AlgUpper.exists_v0Inv_bounds`.

2. **Sign inversion in $\tilde{p}$ in Lemma 3.5
   (`main-arxiv.tex:854` vs. lines `1053` and `1135`, `arXiv:2412.06505v1`)**:
   - *Compiled text*: Line 854 defines $\tilde{p} := \frac{2}{\beta(\alpha + 1) - 1}$, which is
     strictly negative when $0 < \beta < \frac{1}{\alpha + 1}$, making the hypothesis
     $p \ge \tilde{p} + \alpha \beta$ of Proposition 3.6 (line 1098) vacuously satisfied
     for all $p > 0$. Lines 1053 and 1135 instead use the positive value
     $\tilde{p} = \frac{2}{1 - \beta(\alpha + 1)} > 2$.
   - *Formal disproof*: When $0 < p < 1 - \beta$, the super-solution inequality of
     Proposition 3.6 fails for every $\rho \ge r$ and $t \ge t^\star$ on the canonical
     sub-exponential kernel and logarithmic Allee reaction:
     `Papers.arxiv_2412_06505.AlgUpper.exists_superM_supersol_fail_of_p_lt_one_sub_beta` and
     `Papers.arxiv_2412_06505.AlgUpper.not_superM_supersol_of_p_lt_one_sub_beta`.
   - *Sharp repair*: Using $\tilde{p} = \frac{2}{1 - \beta(\alpha + 1)}$ (`AlgUpper.pTilde`),
     Lemma 3.5 (`AlgUpper.exists_nonlocalPVOp_superM_tail_bound`) and
     Proposition 3.6 (`AlgUpper.exists_rhoBar_tBar_superM_supersol`) hold in full.

3. **Cutoff threshold on $L$ for convexity of $-\varphi_0$ in Lemma 3.2
   (`main-arxiv.tex:718`, `3041`, `3055`, `arXiv:2412.06505v1`)**:
   - *Compiled text*: Line 718 imposes $L \ge \max\{(p / \beta)^{1 / \beta}, 1, a\}$, while the
     proof in Appendix A.1 (lines 3041, 3055) uses $-\varphi_0''(x) = \beta(1 - \beta) x^{\beta - 2}
     - p x^{-2} \ge 0$ on $(L, \infty)$ to deduce $\partial_x^2 (\ln w) \ge 0$ and
     $\partial_x^2 w \ge 0$.
   - *Formal disproof*: At any $\alpha \in (0, 1)$, $\beta = 1/2$, $p = 2$, $L = (p/\beta)^{1/\beta} = 16$,
     and $x = 25 > L$, $-\varphi_0''(x) (1 + \varphi_0(x))^\alpha < 0$
     (`Papers.arxiv_2412_06505.AlgUpper.not_neg_phi0_second_deriv_nonneg_at_paper_cutoff`).
   - *Sharp repair*: Imposing the sufficient cutoff $p \le \beta(1 - \beta) L^\beta$ (encoded in
     `AlgUpper.IsAlgUpperAdmissible`) yields $-\varphi_0'' \ge 0$ on $(L, \infty)$ and validates
     Lemma 3.2 (`AlgUpper.w_xx_bounds`, `AlgUpper.convexOn_w`, `AlgUpper.logConvexOn_w`)
     as well as Theorem 1.6.

4. **Sign typo in spatial derivative factor in Section 3.2.1
   (`main-arxiv.tex:1259–1260`, `arXiv:2412.06505v1`)**:
   - *Compiled text*: Prints $(1 - \varphi_0(x))^\alpha \varphi_0'(x)$ with $\varphi_0(x) = x^\beta$,
     which is negative for $x > 1$.
   - *Formal disproof*: Because $x > x_\varepsilon(t) > 1$ implies $1 - x^\beta < 0$ whereas
     $\partial_x v(t, x) < 0$, both the equality and lower bound in the Section 3.2.1 spatial
     derivative formula fail with $(1 - x^\beta)^\alpha$
     (`Papers.arxiv_2412_06505.AlgLower.not_alvx_minus_sign` and concrete
     witness `Papers.arxiv_2412_06505.AlgLower.exists_counterexample_alvx_minus_sign` at
     $\alpha = 1$, $\beta = 1/4$, $\rho = 1$, $\varepsilon = 1/10$, $t = 1$, $x = x_\varepsilon(1) + 1$).
   - *Sharp repair*: Differentiating $1 - \ln v_0(x) = 1 + \varphi_0(x) = 1 + x^\beta$ gives
     $(1 + \varphi_0(x))^\alpha \varphi_0'(x)$, matching Lemma 3.7(iii) (line 1210), Lemma 3.8
     (lines 1276, 1282), and Appendix A.2 (line 3152); formalized in
     `Papers.arxiv_2412_06505.AlgLower.hasDerivAt_subsolV_x_of_le` and `deriv_subsolV_x_ge`.

5. **Endpoint singularity as $y \to 1^-$ in Lemma 4.1 Part I
   (`main-arxiv.tex:1790`, `3203`, `arXiv:2412.06505v1`)**:
   - *Compiled text*: States $(v_0' \circ v_0^{-1})(y) \asymp - y^{1 + 1/(2s)} (\ln y^{-1})^{-q/(2s)}$
     uniformly on $y \in (0, 1)$.
   - *Discrepancy*: As $y \to 1^-$, $(\ln y^{-1})^{-q/(2s)} \to +\infty$, whereas
     $-(v_0' \circ v_0^{-1})(y)$ remains bounded above by $2s / L$.
   - *Formal disproof*: `Papers.arxiv_2412_06505.ExpUpper.not_exists_deriv_v0_comp_v0Inv_asymp_Ioo`.
   - *Sharp repair*: Retaining the uniform denominator $(\ln L - \frac{1}{2s}\ln y)$ yields the
     exact two-sided comparability on $(0, 1)$ (`ExpUpper.deriv_v0_comp_v0Inv_asymp_Ioo`), and the
     printed $(\ln y^{-1})^{-q/(2s)}$ form holds uniformly on $(0, 1/2]$
     (`ExpUpper.deriv_v0_comp_v0Inv_asymp_Ioc_half`).

6. **Strict positivity $p > 0$ required for Lemma 4.2
   (`main-arxiv.tex:1781`, `1811`, `arXiv:2412.06505v1`)**:
   - *Compiled text*: Line 1781 allows $p \ge 0$ before Proposition 4.5 sets
     $p = 1 / (\alpha + 1) > 0$.
   - *Discrepancy*: At $p = 0$, $1 + \kappa t^p = 1 + \kappa$ is constant in $t$, so the positive
     extra term $\gamma_1 t^{-1/(\alpha + 1)}$ vanishes and the inequality fails for
     every $\gamma_1 > 0$.
   - *Formal disproof*: `Papers.arxiv_2412_06505.ExpUpper.not_exists_deriv_psi_t_ge_of_p_eq_zero`.
   - *Sharp repair*: Requiring $p > 0$ (`ExpUpper.IsExpUpperAdmissible`) validates the temporal
     derivative lower bound (`ExpUpper.deriv_psi_t_ge`).

7. **Denominator vs. numerator exponent in Lemma 4.4 Part II
   (`main-arxiv.tex:1869`, `2097` vs. lines `2084` and `2160`, `arXiv:2412.06505v1`)**:
   - *Compiled text*: Lines 1869 and 2097 print $(1 - \ln \psi)^{2\alpha - q + 1}$ in the
     denominator of the $\mathcal{C}_5$ term, reversing the sign when factoring $(1 - \ln \psi)^{-\alpha}$ out
     of $(1 - \ln \psi)^{-(q - \alpha - 1)}$. Lines 2084 and 2160 (in Proposition 4.5)
     use the numerator form $(1 - \ln \psi)^{2\alpha - q + 1} / (1 - \ln \psi)^\alpha$.
   - *Formal disproof*: For $0 < q < \alpha$, the literal denominator bound fails on the canonical
     algebraic kernel (`Papers.arxiv_2412_06505.ExpUpper.not_exists_nonlocalPVOp_psiTrunc_zone2_denom`).
   - *Sharp repair*: Placing $(1 - \ln \psi)^{2\alpha - q + 1}$ in the numerator holds for all
     $q > 0$ (`Papers.arxiv_2412_06505.ExpUpper.exists_nonlocalPVOp_psiTrunc_zone2`) and matches
     Proposition 4.5 (`ExpUpper.exists_tBar_psiTrunc_supersol`).

8. **Monotonicity threshold for Lemma 4.7 / Appendix B.2 on $[t_0, \infty)$
   (`main-arxiv.tex:2224–2227`, `3484`, `arXiv:2412.06505v1`)**:
   - *Compiled text*: Line 3484 applies monotonicity of $u \mapsto u(1 - 2s \ln u)^\alpha$ at
     $u = \varphi^{1/(2s)}$ under $\varphi \le e^{1/(2s) - \alpha}$ on $[t_0, \infty)$, whereas the
     turning point of $u(1 - 2s \ln u)^\alpha$ is $u = e^{1/(2s) - \alpha}$, i.e.,
     $\varphi = u^{2s} = e^{1 - 2s \alpha}$.
   - *Formal disproof*: `Papers.arxiv_2412_06505.ExpLower.exists_counterexample_deriv_phi_x_threshold_t0`
     exhibits parameters where the Appendix B.2 bound fails on $(t_0, \infty)$ (witnessed at
     $t = 5/2 > t_0 = 2$) when $\varphi > e^{1 - 2s\alpha}$.
   - *Sharp repair*: Choosing $\tilde{t} > t_0$ sufficiently large independently of $\Lambda \in (0, 1)$
     establishes the bound on $[\tilde{t}, \infty) \times [x_\Lambda(t), \infty)$
     (`Papers.arxiv_2412_06505.ExpLower.deriv_phi_x_ge`), alongside the direct $[t_0, \infty)$
     bound under $\varphi \le \min(e^{1 - 2s\alpha}, e)$ (`ExpLower.deriv_phi_x_ge_of_phi_le`).

9. **Explicit kernel nontriviality hypothesis in Theorem 1.3 and Lemma 2.2**:
   - *Clarification*: Hypothesis 1.2 (`IsDecayKernelHyp`) only requires upper and outer bounds on
     $J$, which are trivially satisfied by the degenerate zero kernel $J \equiv 0$ (as witnessed by
     `probe_break_zero_kernel_satisfies_decay_hyp`), for which travelling waves can propagate at
     arbitrarily small or zero speed. Both `theorem_travelling_wave_existence` (Theorem 1.3) and
     `exists_pos_lower_bound_travellingWave_speed` / `travellingWave_speed_pos` (Lemma 2.2)
     therefore make explicit the standard implicit kernel nontriviality condition
     $0 < \int_{\mathbb{R}} \min(y^2, 1) J(y)\,dy$.

## Shared Nonlocal PDE Foundations (`PaperLib/Analysis/PDE/NonlocalPropagation/`)

Paper-independent foundations for one-dimensional nonlocal reaction-dispersal equations
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$ with symmetric nonnegative Lévy kernels $J$
(covering both integrable dispersal kernels and singular fractional-Laplacian kernels) and
monostable Lipschitz reactions $f$ on $[0, 1]$:

- `PaperLib/Analysis/PDE/NonlocalPropagation/Kernel.lean`: Symmetric Lévy kernels, inner/outer
  and principal-value operators $\mathcal{D}_J$.
- `PaperLib/Analysis/PDE/NonlocalPropagation/Barrier.lean`: Smooth even coercive subadditive
  Lévy barrier for doubling of variables.
- `PaperLib/Analysis/PDE/NonlocalPropagation/Viscosity.lean`: Barles–Imbert viscosity
  subsolutions, supersolutions, global viscosity solutions, and classical-to-viscosity bridges.
- `PaperLib/Analysis/PDE/NonlocalPropagation/Comparison.lean`: Parabolic comparison principles,
  uniqueness, $[0, 1]$-invariance, spatial translation, time shift, and antitonicity preservation.
- `PaperLib/Analysis/PDE/NonlocalPropagation/Cauchy.lean`: Semicontinuous envelopes,
  half-relaxed limits (`limsupStar`, `liminfStar`), and Perron supremum/infimum stability.
- `PaperLib/Analysis/PDE/NonlocalPropagation/CauchyBarriers.lean`: Smooth pointwise barriers
  and uniform short-time two-sided shift bounds for antitone solutions.
- `PaperLib/Analysis/PDE/NonlocalPropagation/CauchyExistence.lean`: Global Cauchy existence and
  uniqueness (`existsUnique_isGlobalNonlocalViscositySol`), exponential-Lipschitz comparison,
  spatial uniform continuity propagation, and monostable constant-datum growth.
- `PaperLib/Analysis/PDE/NonlocalPropagation/HairTrigger.lean`: Hair-trigger half-line boost,
  uniform positive spreading speed, eventual half-line invasion, and uniform strictly positive
  lower bound on travelling-wave speeds.
- `PaperLib/Analysis/PDE/NonlocalPropagation/TravelingWaveLimit.lean`: One-sided envelopes,
  continuity of positive-speed antitone travelling-wave viscosity subsolutions, Helly selection,
  and half-relaxed travelling-wave limit verification.
- `PaperLib/Analysis/PDE/NonlocalPropagation/TravelingWave.lean`: Monostable travelling-wave
  existence and minimal-speed dichotomy (`exists_monostable_travelingWave_of_supersol`) from a
  supersolution, with Gaussian Fisher–KPP verification (`exists_travelingWave_gaussian_kpp`).

## Paper Modules (`Papers/arxiv-2412.06505/`)

Root export: `Papers/arxiv-2412.06505.lean` (re-exports all 21 modules below in
`namespace Papers.arxiv_2412_06505`):

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Preliminaries.lean` | §1 (Hyp. 1.1, 1.2, 1.5) | `IsLogAlleeReaction`, `IsDecayKernelHyp`, `IsFrontInitialData`, `lowerLevelSet`, `frontPosition`, canonical witnesses |
| `TravellingWaveSupersol.lean` | §2 (Lemma 2.1) | `TravellingWave.twSuperW`, `exists_twSuperW_supersol`, `exists_twSuperW_supersol_of_ge` |
| `TravellingWave.lean` | §1–2 (Thm 1.3, Lemma 2.2) | `theorem_travelling_wave_existence`, `exists_pos_lower_bound_travellingWave_speed`, `travellingWave_speed_pos`, `exists_travelling_wave_witness` |
| `AlgUpperODE.lean` | §3.1.1, App. A.1 (Lemma 3.1) | `AlgUpper.v0`, `v0Inv`, `w`, `superM`, `xLevel`, `exists_v0Inv_bounds`, `xLevel_asymptotic`, `not_aiv0_unexponentiated` |
| `AlgUpperEstimates.lean` | §3.1.1, App. A.1 (Lemmas 3.2, 3.3) | `AlgUpper.w_xx_bounds`, `convexOn_w`, `logConvexOn_w`, `w_shift_ratio_bounds` |
| `AlgUpperDispersal.lean` | §3.1.2 (Lemmas 3.4, 3.5) | `AlgUpper.exists_nonlocalPVOp_superM_le_c1Const`, `pTilde`, tail integral helpers |
| `AlgUpperSupersol.lean` | §3.1.2–3.1.3 (Lemma 3.5, Prop 3.6) | `AlgUpper.exists_nonlocalPVOp_superM_tail_bound`, `exists_rhoBar_tBar_superM_supersol`, `not_superM_supersol_of_p_lt_one_sub_beta` |
| `AlgLowerODE.lean` | §3.2.1, App. A.2 (Lemmas 3.7, 3.8) | `AlgLower.xLevel`, `w`, `subsolV`, `convexOn_v_Ioi` |
| `AlgLowerDispersal.lean` | §3.2.2 (Prop 3.9) | `AlgLower.nonlocalPVOp_subsolV_ge_of_gt_one`, `nonlocalPVOp_subsolV_nonneg_tail` |
| `AlgLowerSubsol.lean` | §3.2.3–3.2.4 (Prop 3.10, flattening barrier) | `AlgLower.subsolV_pde_le_general_kernel_of_le_epsLower`, `flatBarrier`, `flatBarrier_pde_le` |
| `ExpUpperODE.lean` | §4.1.1, App. B.1 (Lemma 4.1) | `ExpUpper.v0`, `v0Inv`, `psi`, `psiTrunc`, `xLevel`, `xLevel_asymp`, `not_exists_deriv_v0_comp_v0Inv_asymp_Ioo` |
| `ExpUpperEstimates.lean` | §4.1.1, App. B.1 (Lemmas 4.2, 4.3) | `ExpUpper.deriv_psi_t_ge`, `deriv_psi_x_bounds`, `deriv2_psi_x_bounds`, `exists_psi_shift_bounds`, `not_exists_deriv_psi_t_ge_of_p_eq_zero` |
| `ExpUpperDispersal.lean` | §4.1.2 (Lemma 4.4 Zone 1 & helpers) | `ExpUpper.exists_nonlocalPVOp_psiTrunc_zone1`, `zone2_II1_le`, `zone2_II4_le` |
| `ExpUpperSupersol.lean` | §4.1.2 (Lemma 4.4 Zone 2) | `ExpUpper.exists_nonlocalPVOp_psiTrunc_zone2`, `not_exists_nonlocalPVOp_psiTrunc_zone2_denom` |
| `ExpUpperProp.lean` | §4.1.3–4.1.4 (Prop 4.5, viscosity bridge) | `ExpUpper.exists_tBar_psiTrunc_supersol_kappaBar`, `isNonlocalViscositySupersolOn_psiTrunc_shift`, `psiTrunc_shift_ge_initial` |
| `ExpLowerODE.lean` | §4.2.1, App. B.2 (Lemmas 4.6, 4.7) | `ExpLower.phi`, `xLevel`, `phi_bounds`, `deriv_phi_t_le`, `deriv_phi_x_ge`, `exists_counterexample_deriv_phi_x_threshold_t0` |
| `ExpLowerSubsol.lean` | §4.2.1, App. B.2 (Lemmas 4.8, 4.9) | `ExpLower.xLevel_bounds_exp`, `gEps`, `subsolPhi`, derivative & convexity estimates |
| `ExpLowerDispersal.lean` | §4.2.2–4.2.4 (Lemma 4.10, Prop 4.11, algebraic flattening barrier) | `ExpLower.exists_epsLower_subsolPhi_pde_le`, `algFlatBarrier`, `algFlatBarrier_pde_le` |
| `Flattening.lean` | §3.2.4 (Prop 3.11), §4.2.4 (Lemma 4.12), viscosity bridges | `subexp_flattening_eventually`, `subexp_flattening_liminf_ereal`, `alg_flattening_eventually`, `isNonlocalViscositySupersolOn_superM_shift`, `isNonlocalViscositySubsol_subsolV_shift`, `isNonlocalViscositySubsol_subsolPhi_shift` |
| `AlgebraicPropagation.lean` | §1, §3.1.3, §3.2.4 (Thms 1.6, 1.4) | `algebraic_propagation_upper`, `algebraic_propagation_lower_of_tail_ge`, `theorem_algebraic_propagation`, `theorem_no_travelling_wave_subexp`, `exists_algebraic_propagation_witness` |
| `ExponentialPropagation.lean` | §1, §4.1.4, §4.2.4 (Thm 1.7, Lemma 4.12) | `alg_flattening_liminf_ereal`, `exponential_propagation_upper`, `exponential_propagation_lower`, `theorem_exponential_propagation`, `exists_exponential_propagation_witness` |
