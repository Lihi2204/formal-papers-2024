# Formalization of `arxiv-2410.16933`

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of:

> Alessandro Fortunati, Massimiliano d'Aquino, and Claudio Serpico,
> *Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
> (`main.tex`).

## Formalization Notes

Formalization of Fortunati–d'Aquino–Serpico, *Analytical solutions for ultra-fast precessional
switching in inertial magnetization dynamics* (`main.tex`).

Every modification below follows the formalization notes: (1) exact source location,
(2) mathematical counterexample, (3) compiling Lean disproof witness, and (4) amended definition
and theorem.

---

### 1. Gyromagnetic sign in iLLG equation
1. **Source location**: `main.tex:294`.
2. **Counterexample**: Line 294 prints $\dot{\mathbf{m}} = +\mathbf{m} \times (\mathbf{h}_{\mathrm{eff}} - \alpha\dot{\mathbf{m}} - \eta\ddot{\mathbf{m}})$, which has the opposite sign to  (line 313) and every downstream rescaling (–). At $\mathbf{m}_0 = \mathbf{e}_0$, $\mathbf{v}_0 = \mathbf{e}_2$, $\mathbf{h}_a = \mathbf{e}_1$, $\mathbf{D} = \mathbf{0}$, $\alpha = 0$, $\eta = 1$, the 6D solution satisfies $\dot{\mathbf{m}}(0) = -\mathbf{m}(0) \times (\cdots) \neq +\mathbf{m}(0) \times (\cdots)$.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_illg_sign_disagreement_witness` in `Papers/arxiv_2410_16933/Model.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.IsILLGSolOn`, `IsILLGSol`, `isILLGSol_iff_isILLGSixDSol` in `Papers/arxiv_2410_16933/Model.lean` (with literal `IsILLGLiteralSolOn` preserved for comparison).

### 2. Spurious $\hat{\alpha}$ factor in rescaled iLLG
1. **Source location**: `main.tex:386`.
2. **Counterexample**: Line 386 prints $\varepsilon^2 [\hat{\eta}\hat{\alpha}\,\mathbf{m} \times \mathbf{D}\mathbf{m} + \hat{\alpha}\,\mathbf{m} \times \mathbf{m}']$ instead of $\varepsilon^2 [\hat{\eta}\,\mathbf{m} \times \mathbf{D}\mathbf{m} + \hat{\alpha}\,\mathbf{m} \times \mathbf{m}']$. At $\hat{\mathbf{h}}_a = (0, 5/3, 0)$, $\mathbf{D} = (0, 25/12, 0)$, $\mathbf{m} = (3/5, 4/5, 0)$, $\mathbf{v} = \mathbf{0}$, $\hat{\alpha} = 2$, $\hat{\eta} = 1$, $\varepsilon = 1$, the physical rescaled equation  holds while printed line 386 fails.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_illg_three_alpha_witness` in `Papers/arxiv_2410_16933/Coordinates.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.IsRescaledILLGPointwise`, `physicalRescaled_iff_rescaledILLG`, `rotC_cross_rescaled_illg_iff` in `Papers/arxiv_2410_16933/Coordinates.lean`.

### 3. Missing square on $\hat{h}_1$ in explicit rotated anisotropy
1. **Source location**: `main.tex:450`.
2. **Counterexample**: The $(1, 1)$ entry numerator prints $\hat{h}_1 (D_2 \hat{h}_2^2 + D_3 \hat{h}_3^2)$ instead of $\hat{h}_1^2 (D_2 \hat{h}_2^2 + D_3 \hat{h}_3^2)$. At $\hat{\mathbf{h}}_a = (2, 1, 0)$ and $\mathbf{D} = (0, 1, 0)$, the true entry `(eMatrix hHat D) 0 0` is `4 / 5`, while the printed formula gives `2 / 5`.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_eexplicit_entry00_witness` in `Papers/arxiv_2410_16933/Coordinates.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.eMatrix_eq_explicit` in `Papers/arxiv_2410_16933/Coordinates.lean`.

### 4. Inverted third-component signs in $\mathbf{x}^+$ and $\mathbf{x}^-$
1. **Source location**: `main.tex:487, 491`.
2. **Counterexample**: Lines 487 and 491 print $\mathbf{x}^\pm = \omega^{-1}(\pm\sigma, 0, \mp\hat{h}_1)$. By row 1 of $\mathbf{C}$ in , $\mathbf{C}^T (\pm \mathbf{e}_1) = \omega^{-1}(\pm\sigma, 0, \pm\hat{h}_1)$. At $\hat{\mathbf{h}}_a = (1, 1, 0)$, the third coordinates are $\pm (\sqrt{2})^{-1}$, opposite to the printed signs.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_ic_illg_final_sign_witness` in `Papers/arxiv_2410_16933/Coordinates.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.xPlusCoord_eq`, `Dynamics.InertialLLG.xMinusCoord_eq` in `Papers/arxiv_2410_16933/Coordinates.lean`.

### 5. Algebraic typos in $(\chi, \xi)$ equations
1. **Source location**: `main.tex:542, 550–556`.
2. **Counterexample**: Line 542 prints $(\hat{\omega} + \chi')^2$ instead of $(\hat{\omega} + \xi')^2$; lines 550–556 print $-\hat{e}_{1,3}\cos(\mu\chi)$ instead of $-\hat{e}_{1,3}\sin(\mu\chi)$, drop $-\mu\hat{\omega}$ in $\tilde{\mathcal{F}}_1$, and insert spurious $\mu$ factors on quadratic $\hat{e}_{i,j}$ terms in $\tilde{\mathcal{F}}_2$. At $\hat{\omega} = 1$, $\mu = 2$, $\tau = 0$, $\chi = \pi/8$, $\chi' = 0$, $\xi = 0$, $\xi' = 1$, $\hat{\mathbf{E}} = \mathrm{diag}(2,0,0) + (\mathbf{e}_1 \otimes \mathbf{e}_3 + \mathbf{e}_3 \otimes \mathbf{e}_1)$, all three printed expressions disagree with exact transformation from .
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_illg_chixi_typo_witness` in `Papers/arxiv_2410_16933/VariationOfConstants.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.chiXiRHS₁`, `chiXiRHS₂`, `IsChiXiILLGPointwise`, `isSphericalILLGPointwise_iff_isChiXiILLGPointwise` in `Papers/arxiv_2410_16933/VariationOfConstants.lean`.

### 6. Extraneous $\mu$ in first-order linear ODE
1. **Source location**: `main.tex:576`.
2. **Counterexample**: Line 576 writes $\mathbf{q}' = \mathbf{A}\mathbf{q} + \mu \mathfrak{f}(\tau)$, conflicting with  and  whenever $\mu \neq 1$ (e.g. constant forcing $f_1 = 1, f_2 = 0$).
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_illg_approx_fo_mu_witness` in `Papers/arxiv_2410_16933/VariationOfConstants.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.IsIntegrableLinearSol`, `isIntegrableLinearSol_iff_secondOrder` in `Papers/arxiv_2410_16933/VariationOfConstants.lean`.

### 7. Reversed Duhamel kernel and zero diagonal entries in $e^{\mathbf{A}\tau}$
1. **Source location**: `main.tex:598–605`.
2. **Counterexample**: Prints kernel $e^{\mathbf{A}(s - \tau)}$ instead of $e^{\mathbf{A}(\tau - s)}$ (negating the integral of $(1,0)^T$ over $[0, \pi/2]$ from $+1$ to $-1$) and prints $0$ instead of $1$ at $(1, 1)$ and $(3, 3)$ of $e^{\mathbf{A}\tau}$ (violating $e^{\mathbf{A}\cdot 0} = \mathbf{I}$).
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_variationconstants_exp_witness` in `Papers/arxiv_2410_16933/VariationOfConstants.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.expIntegrableMatrix`, `expIntegrableMatrix_eq_exp`, `isIntegrableLinearSol_iff_variationOfConstants` in `Papers/arxiv_2410_16933/VariationOfConstants.lean`.

### 8. Multiple-time-scale formulas, threshold $\mu_0$, and global $\varphi$ range
1. **Source location**: `main.tex:620–639`.
2. **Counterexamples**:
   -  (`main.tex:634–636`): omits both the $1/2$ factor for $\tilde{d}/2$ and the $\mu \le 1$ cap. At $\theta_0 = \pi/2, \hat{\omega} = 10, \hat{\mathbf{E}} = \mathbf{0}$, $\mu = \mu_0^{\mathrm{printed}} = \pi/40 \in (0, 1)$ reaches $\theta(\pi) = 0 \notin [\pi/4, 3\pi/4]$; at $\hat{\omega} = 1/100, \hat{e}_{1,3} = 1/10$, $\mu_0^{\mathrm{printed}} > 1$ allows $\mu = 7$ where $\theta^{\mathrm{printed}}(\pi) < 0$.
   -  (`main.tex:623–629`): omits $\sin\theta_0, \cos\theta_0$ factors and secular $O(\mu^2)$ cross terms, failing at $O(\mu^2)$ for $\theta_0 = \pi/6$ and at $O(\mu^3)$ even for equatorial $\theta_0 = \pi/2$ when $\hat{e}_{1,2} = \hat{e}_{1,3} = 1$.
   -  (`main.tex:638`): asserts $(\varphi^{[\le 2]}(\tau), \theta^{[\le 2]}(\tau)) \in \mathbb{S}^2_{\tilde{d}/2} = [0, 2\pi] \times [\tilde{d}/2, \pi - \tilde{d}/2]$ for all $\tau \in \mathbb{R}$, whereas $\varphi(\tau) = \varphi(0) + \mu\hat{\omega}\tau + O(\mu)$ exits $[0, 2\pi]$ for sufficiently large $\tau > 0$.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_lem_approximation_muzero_pole_witness`, `erratum_lem_approximation_thphapp_witness`, `erratum_lem_approximation_phi_unbounded_witness` in `Papers/arxiv_2410_16933/Approximation.lean`.
4. **Amended formalization**: `repairedPhiApprox`, `repairedThetaApprox`, `repairedMuZero`, `approximation_equat_long` (`EquatorialFormulas.lean`, `EquatorialApprox.lean`), `generalPhiApprox`, `generalThetaApprox`, `generalMuZero`, `approximation_general_short`, and `lem_approximation` (`Approximation.lean`), confining $\theta(\tau) \in [\tilde{d}/2, \pi - \tilde{d}/2]$ inside `polesFreeStrip` ($\theta \in (0, \pi)$, $\varphi \in \mathbb{R}$).

### 9. Trivial $D_{j,i}$ typo and ambient basin missing $T\mathbb{S}^2$
1. **Source location**: `main.tex:757, 761`.
2. **Counterexamples**:
   - Line 757 prints $D_{j,i} := D_j - D_j$ (identically $0$, contradicting $D_{j,i} > 0$ on line 759 and $h(\pm \mathbf{e}_j) = D_{j,1}/2$ on line 771).
   - Line 761 defines $\mathcal{S} \subset \mathcal{Z} = \mathbb{R}^3 \times \mathbb{R}^3$ without restricting to $T\mathbb{S}^2$. Inside $\mathbb{R}^3 \times \mathbb{R}^3$, the segment $s \mapsto (s \mathbf{e}_1, \mathbf{0})$ ($s \in [-1, 0]$) connects the unstable equilibrium $(\mathbf{0}, \mathbf{0})$ to $\mathbf{z}^{(1),-}$ within $\{\mathcal{W} \le D_{2,1}/3\}$, so the ambient connected component is not attracted to $\mathbf{z}^{(1),-}$.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_lem_attractivity_off_tangentSphere_witness` in `Papers/arxiv_2410_16933/Attractivity.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.dDiff D j i := D j - D i` (`Model.lean`), `sublevelRegion`, `attractivityRegion`, `attractivityMinus`, `attractivityPlus`, `lem_attractivity` (`Attractivity.lean`).

### 10. Non-transverse fields admitted by `h₁ h₃ = 0`
1. **Source location**: `main.tex:777–783`.
2. **Counterexample**: $h_1 h_3 = 0$ permits $\hat{h}_1 \neq 0$ when $\hat{h}_3 = 0$. At $\mathbf{D} = (0, 10^5, 2 \cdot 10^5)$, $\hat{\mathbf{h}}_a = (100, 1, 0)$, $\hat{\alpha} = \hat{\eta} = 1$, all of `IsEasyAxis`, Hypothesis 3.1, , and $\Xi \ge 1$ hold, yet for EVERY $\varepsilon \in (0, 1]$ and EVERY $t^* \in [0, T_{sw} + \delta_{sw}]$, the trajectory stays in `attractivityPlus` and converges back to $\mathbf{z}^{(1),+}$.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_hyp_third_nonzero_h1_witness` in `Papers/arxiv_2410_16933/SwitchingErrata.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.IsHypTransverse` ($\hat{h}_1 = 0$ and transverse non-degeneracy), `thm_main_switching` in `Papers/arxiv_2410_16933/Switching.lean`.

### 11. Inverted $K_f$ formula
1. **Source location**: `main.tex:817`.
2. **Counterexample**: Line 817 prints $K_f := D_{3,1} / (4 D_{2,1})$ instead of $D_{2,1} / (4 D_{3,1})$. At $\mathbf{D} = (0, 100, 1000)$, $\hat{\mathbf{h}}_a = (0, 1, 0)$, $K_f^{\mathrm{printed}} = 5/2$, making $t^* = T_{sw}/2$ lie in the printed safe switching interval for all small $\mu > 0$, yet $\mathcal{W}_0(\mathbf{z}(t^*)) > D_{2,1}/2$ and $\mathbf{z}(t^*) \notin \mathcal{S}^-$.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_kf_printed_witness` in `Papers/arxiv_2410_16933/SwitchingErrata.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.kfRepaired`, `deltaSwitching`, `thm_main_switching` in `Papers/arxiv_2410_16933/Switching.lean`.

### 12. Over-specific $\mathbf{C}$ and $\mathbf{E}$ reduction (–)
1. **Source location**: `main.tex:836–849`.
2. **Counterexample**: The proof of  claims that Hypotheses 3.1 and 6.1 imply $\hat{e}_{1,2} = \hat{e}_{1,3} = \hat{e}_{2,3} = 0$, , and $\mathbf{E} = \mathrm{diag}(D_1, D_3, D_2)$. In fact, $\hat{\mathbf{h}}_a = (0, 0, 1)$ satisfies both hypotheses (and `IsHypTransverse`) yet violates  and , and $\hat{\mathbf{h}}_a = (0, 1, 1)$ violates $\hat{e}_{2,3} = 0$.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_thm_main_e_printed_witness` in `Papers/arxiv_2410_16933/SwitchingErrata.lean`.
4. **Amended formalization**: `eHatMatrix_zero_one_of_fst_eq_zero`, `eHatMatrix_zero_two_of_fst_eq_zero` for arbitrary `IsHypTransverse`, and `rotC_eq_of_e2`, `eMatrix_eq_diagonal_of_e2`, `eHatMatrix_offDiag_eq_zero_of_e2` specifically for $(0, \hat{h}_2, 0)$ (`Switching.lean`).

### 13. Missing $\hat{\omega}$ in  and kinetic energy factor in 
1. **Source location**: `main.tex:888, 894, 936–938`.
2. **Counterexample / Proof Fix**:
   - Lines 888 and 894 omit $\hat{\omega}$ on $\mu \sin(\mu\hat{\omega}\tau)\sin\tau$ and $\mu \cos(\mu\hat{\omega}\tau)\sin\tau$, incurring an $O(\mu)$ discrepancy against the exact solution whenever $\hat{\omega} \neq 1$ (e.g., $\mathbf{D} = (0, 1, 2), \hat{\mathbf{h}}_a = (0, 2, 0), \hat{\alpha} = \hat{\eta} = 1$).
   - Note also  (lines 936–938) writes $\hat{\alpha}\hat{\omega}^2 \hat{\eta}^{-1} (1 - \cos\tau) \le D_{2,1}/8$ when $\Xi \ge 1$; since $\max_\tau (1 - \cos\tau) = 2$, the kinetic term reaches $D_{2,1}/4$ rather than $D_{2,1}/8$, giving total energy $\le (3/8) D_{2,1} + O(\mu) < (7/16) D_{2,1} < D_{2,1}/2$, which remains strictly inside the extended LaSalle basin `basinMinus D η (7 / 16 * dDiff D 1 0)`.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_apporiginalone_omega_witness` in `Papers/arxiv_2410_16933/SwitchingErrata.lean`.
4. **Amended formalization**: `Dynamics.InertialLLG.mApproxOne`, `repairedSixDApprox_sub_mApproxOne_le`, and `thm_main_switching_case_i` in `Papers/arxiv_2410_16933/Switching.lean`.

### 14. Appendix B Algorithms
1. **Source location**: `main.tex:1144–1145, 1159–1161`.
2. **Counterexample**:
   - Line 1159 prints "satisfying Hyp. 1 and Hyp. 1" (omitting the transverse requirement $\hat{h}_1 = 0$), allowing $\hat{\mathbf{h}}_a = (100, 1, 0)$ which fails to switch; lines 1160–1161 also assert  and  unconditionally, which fail at $(0, 0, 1)$ and $(0, 1, 1)$.
   - Lines 1144–1145 in  evaluate $\mu_0$ prior to determining $\theta(0)$ from $\mathrm{S}^{-1}(\mathbf{C}^{-1}\mathbf{m}(0))$, even though  depends on $\theta(0)$.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_alg_two_hyp_typo` in `Papers/arxiv_2410_16933/Validation.lean`.
4. **Amended formalization**: `algOneAngles`, `IsAlgOneAdmissible`, `algOne_sound`, `IsAlgTwoAccepted`, `algTwoWindow`, `algTwo_sound` in `Papers/arxiv_2410_16933/Validation.lean`.

### 15. Case Study 1 $\tilde{\mu}_0(b)$ denominator exponent typo
1. **Source location**: `main.tex:976`.
2. **Counterexample**: Line 976 prints $\tilde{\mu}_0(b) = 17.4421\, b / (30.8245\, b + 2.0294)$ with linear $b$ instead of $b^2$ from $4\hat{\omega}^2$ in . At $b = 1/10$, the exact formula `tildeMuZero` exceeds the printed linear approximation by more than `1 / 5`.
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_case_study_one_tilde_mu_zero_typo_witness` in `Papers/arxiv_2410_16933/Validation.lean`.
4. **Amended formalization**: `caseStudyOne_params_spec`, `caseStudyOne_case_i_joint_witness`, `caseStudyOne_case_ii_joint_witness` in `Papers/arxiv_2410_16933/Validation.lean`.

### 16. Case Study 2 $n = 1$ vs $n = 5$ and un-hatted $\tilde{\mu}_0$
1. **Source location**: `main.tex:1063`.
2. **Counterexample**: At $\mu = 0.1$ and $\hat{\omega} = 5 / n$, line 1063 sets $n = 1$ claiming $\hat{\omega} = 1$, whereas $n = 1$ gives $1 / (2\mu n) = 5 \neq 1$ (and $\hat{\omega} = 1$ requires $n = 5$). Additionally, line 1063 prints $\tilde{\mu}_0 = 1.2299$, which equals  evaluated with un-hatted $\mathbf{E} = \mathrm{diag}(-0.1087, 1, 0)$ instead of $\hat{\mathbf{E}} = 2\mathbf{E}$ (for which `tildeMuZero = 2π / (4 + 2.2174) < 1.02 < 1.2299`).
3. **Lean 4 counterexample and formalization**: `Dynamics.InertialLLG.erratum_case_study_two_n_and_tilde_mu_zero_witness` in `Papers/arxiv_2410_16933/Validation.lean`.
4. **Amended formalization**: `caseStudyTwo_params_spec`, `caseStudyTwo_case_ii_joint_witness` in `Papers/arxiv_2410_16933/Validation.lean`.

## Source & Attribution

- **Title**: *Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
- **Author(s)**: Alessandro Fortunati, Massimiliano d'Aquino, Claudio Serpico
- **Copyright**: Copyright © 2024 Alessandro Fortunati, Massimiliano d'Aquino, Claudio Serpico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16933 (`arXiv:2410.16933`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Foundations

All local LaSalle attractivity, autonomous ODE flow, maximal-interval existence, $SO(3)$ cross
equivariance, multiple-time-scale Grönwall error estimates, precessional switching, and case-study
validations are formalized under standard Lean axioms using `Mathlib`, `TauCeti`, and reusable
`PaperLib` modules (`Dynamics.AutonomousFlow`, `Dynamics.tendsto_of_local_lasalle`,
`PaperLib.Geometry.Sphere.Triangle`).

## Module Map (`Papers.arxiv_2410_16933`, namespace `Dynamics.InertialLLG`)

| Module | Scope (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Model`](Papers/arxiv_2410_16933/Model.lean) | Sec. 2 (`eq:illg`–`def:switching`, `eq:dji`, `eq:switchoff`) | `IsEasyAxis`, `IsILLGSol`, `IsILLGSixDSol`, `tangentSphere`, `freeEnergy`, `existsUnique_globalForward_illgSixD`, `IsSwitchingProcess`, `switchOffField`, `existsUnique_switchOff_solution`, `erratum_illg_sign_disagreement_witness` |
| [`Coordinates`](Papers/arxiv_2410_16933/Coordinates.lean) | Sec. 3 & App. A (`hyp:one`–`eq:xminus`, `prop:one`, `eq:m`, `eq:u`) | `IsHypOne`, `IsHypTwo`, `rotC`, `rotC_mem_tauCeti_specialOrthogonalGroup`, `so3_cross_equivariant`, `appMMatrix`, `appUMatrix`, `eMatrix_eq_explicit`, `ode_physical_rescaled_rotated_equiv` |
| [`Spherical`](Papers/arxiv_2410_16933/Spherical.lean) | Sec. 4.1–4.2 (`eq:spherical`, `eq:polesless`, `prop:equivalence`) | `sphericalMap`, `polesLessSphere`, `polesFreeStrip`, `sphericalVecField`, `isRotILLGPointwise_spherical_iff`, `sphericalVecField_eqOn_globalForward_illgSixD` |
| [`VariationOfConstants`](Papers/arxiv_2410_16933/VariationOfConstants.lean) | Sec. 4.3–4.4 (`eq:chixi`–`eq:variationconstants`) | `chiXiRHS₁`, `chiXiRHS₂`, `IsChiXiILLGPointwise`, `expIntegrableMatrix`, `isIntegrableLinearSol_iff_variationOfConstants`, `eqOn_variationOfConstants_Icc` |
| [`Attractivity`](Papers/arxiv_2410_16933/Attractivity.lean) | Sec. 6 (`lem:attractivity`, `eq:basin`) | `sublevelRegion`, `basinMinus`, `basinPlus`, `attractivityMinus`, `attractivityPlus`, `lem_attractivity`, `lyapunovStable_eqMinus_in_tangentSphere`, `attractivity_active_witness`, `erratum_lem_attractivity_off_tangentSphere_witness` |
| [`PerturbationLift`](Papers/arxiv_2410_16933/PerturbationLift.lean) | Sec. 5 lift & maximal-interval bootstrap | `stateToChiXi`, `chiXiToState`, `exists_sphericalVecField_gronwall_bound` |
| [`ForcingBounds`](Papers/arxiv_2410_16933/ForcingBounds.lean) | Sec. 5 uniform Lipschitz bounds | `eBound`, `abs_sphericalRHS₁_sub_le`, `abs_sphericalRHS₂_sub_le`, `abs_exactChiXiForcing_sub_le` |
| [`EquatorialFormulas`](Papers/arxiv_2410_16933/EquatorialFormulas.lean) | Sec. 5 equatorial ($\theta_0 = \pi/2$) closed forms | `repairedQApprox`, `repairedPhiApprox`, `repairedThetaApprox`, `repairedMuZero`, `repairedThetaApprox_mem_Icc` |
| [`EquatorialApprox`](Papers/arxiv_2410_16933/EquatorialApprox.lean) | Sec. 5–6 equatorial $O(\mu^2)$/$O(\mu)$ long-time bounds | `approximation_equat_short`, `approximation_equat_long`, `repairedSixDApprox`, `approximation_equat_illgSixD_long` |
| [`Approximation`](Papers/arxiv_2410_16933/Approximation.lean) | Sec. 5 (`lem:approximation`, general $\theta_0 \in (0, \pi)$) | `generalQApprox`, `generalMuZero`, `approximation_general_short`, `approximation_general_illgSixD_short`, `lem_approximation`, Section 5 formalization notes witnesses |
| [`Switching`](Papers/arxiv_2410_16933/Switching.lean) | Sec. 6 (`hyp:third`, `thm:main` Part 2) | `IsHypThird`, `IsHypTransverse`, `tildeMuZero`, `xiParam`, `kfRepaired`, `tSwitching`, `deltaSwitching`, `deltaSwitchingStar`, `mApproxOne`, `thm_main_switching_case_i`, `thm_main_switching_case_ii`, `thm_main_switching` |
| [`SwitchingErrata`](Papers/arxiv_2410_16933/SwitchingErrata.lean) | Sec. 6 formalization notes witnesses | `erratum_hyp_third_nonzero_h1_witness`, `erratum_kf_printed_witness`, `erratum_thm_main_e_printed_witness`, `erratum_apporiginalone_omega_witness` |
| [`Validation`](Papers/arxiv_2410_16933/Validation.lean) | Sec. 6 (`thm:main`), App. B (`alg:one`, `alg:two`), Sec. 7 (`subsec:one`, `subsec:two`) | `thm_main_approx`, `thm_main`, `algOne_sound`, `algTwo_sound`, `caseStudyOne_case_i_joint_witness`, `caseStudyOne_case_ii_joint_witness`, `caseStudyTwo_case_ii_joint_witness`, `erratum_alg_two_hyp_typo`, `erratum_case_study_one_tilde_mu_zero_typo_witness`, `erratum_case_study_two_n_and_tilde_mu_zero_witness` |

See `## Formalization Notes` for the complete 4-point documentation (source line, mathematical
counterexample, compiling Lean disproof, and sharp amended formulation) of all formalization notes.
