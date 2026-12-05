# Formalization of Kwon & Prakash (2024) — `arxiv-2406.02839`

Lean 4 (`v4.36.0`) formalization of:

> Sun-Beom Kwon and Arun Prakash (2024), *Scalar auxiliary variable (SAV) stabilization of
> implicit-explicit (IMEX) time integration schemes for nonlinear structural dynamics*,
> `arXiv:2406.02839` (the source archive).

## Formalization Notes

Kwon and Prakash (2024), *Scalar auxiliary variable (SAV) stabilization of implicit-explicit (IMEX)
time integration schemes for nonlinear structural dynamics* (the source archive).

Each entry below follows the formalization notes: (1) exact `.tex` source
location, (2) mathematical explanation of the error/counterexample, (3) compiling Lean 4 disproof
satisfying all remaining original hypotheses, and (4) sharp amended theorem proved in Lean 4.

---

### Note 1 — Appendix A, Item v) ($k = 5$), Displacement LTE $\tau_u$ Forcing Sign Typo

1. **Exact source location**:
   `ap-4thObjective-Appendix_LTE_forced.tex`, lines 80--98
   (Appendix A, Eq. (A.5), item `v) $k=5$`, specifically the top row of the forcing vector on
   line 93).

2. **Mathematical explanation**:
   For the forced modal SDOF oscillator $\ddot{u}(t) + 2\zeta\omega_0 \dot{u}(t) + \omega_0^2 u(t)
   = p_0 \sin(\omega_f t)$ with $u(0) = u_0$ and $\dot{u}(0) = v_0$, the exact fifth-order
   IMEX-$\mathrm{BDF}5$-SAV displacement local truncation error at $t_0 = 0$ is
   $$\tau_u(\Delta t) = \frac{1}{(5 + 1) H^{(5)}} u^{(6)}(0) \Delta t^6 + O(\Delta t^7)
     = \frac{10}{137} u^{(6)}(0) \Delta t^6 + O(\Delta t^7),$$
   since $H^{(5)} = 1 + \frac{1}{2} + \frac{1}{3} + \frac{1}{4} + \frac{1}{5} = \frac{137}{60}$.
   Differentiating the ODE four times at $t = 0$ shows that the $p_0$-linear part of $u^{(6)}(0)$
   equals $+2 p_0 \omega_f \omega_0 \zeta \bigl(2\omega_0^2(1 - 2\zeta^2) + \omega_f^2\bigr)$ (which
   already appears as $u^{(6)}(0) = \dot{v}^{(5)}(0)$ in the $k = 4$ velocity row on lines 71--75 as
   $-\frac{12 p_0 \omega_f \Delta t^5}{125} \cdot \bigl(-2\omega_0\zeta(2\omega_0^2(1 - 2\zeta^2) +
   \omega_f^2)\bigr)$). When passing from $k = 4$ (outer prefactor $-\frac{12}{125}$ on line 71) to
   $k = 5$ (outer prefactor $+\frac{10}{137}$ on line 91), line 93 retained the inner minus sign and
   wrote
   $$+\frac{10 p_0 \omega_f \Delta t^6}{137}
     \bigl(-2\omega_0 \zeta (2\omega_0^2(1 - 2\zeta^2) + \omega_f^2)\bigr)$$
   instead of $+\frac{10 p_0 \omega_f \Delta t^6}{137} \bigl(+2\omega_0 \zeta (2\omega_0^2(1 -
   2\zeta^2) + \omega_f^2)\bigr)$. Consequently, subtracting the printed $k = 5$ expression leaves a
   non-vanishing $\frac{40}{137} p_0 \omega_f \omega_0 \zeta \bigl(2\omega_0^2(1 - 2\zeta^2) +
   \omega_f^2\bigr) \Delta t^6 \notin O(\Delta t^7)$ discrepancy for every forced strictly damped
   oscillator with $2\omega_0^2(1 - 2\zeta^2) + \omega_f^2 \ne 0$ (for example,
   $(\zeta, \omega_0, p_0, \omega_f, u_0, v_0, \psi) = (\frac{1}{2}, 1, 1, 1, 1, 1, 1)$).
   All nine other entries in Appendix A ($k = 1, 2, 3, 4$ for both $\tau_u$ and $\tau_v$, and
   $k = 5$ for $\tau_v$) are exact.

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2406_02839.not_isBigO_modalForcedDispLTE_five_paper`
     (`Papers/arxiv-2406.02839/ForcedResponseLTE.lean`)
   - `Papers.arxiv_2406_02839.not_isBigO_modalForcedDispLTE_five_paper_velRatio`
     (`Papers/arxiv-2406.02839/ForcedResponseLTE.lean`)
   - `Papers.arxiv_2406_02839.not_isBigO_modalForcedDispLTE_five_paper_example`
     (`Papers/arxiv-2406.02839/ForcedResponseLTE.lean`)
   - `Papers.arxiv_2406_02839.modalDispLeadFivePaper_ne_modalDispLeadFive` and
     `Papers.arxiv_2406_02839.modalDispLeadFivePaper_ne_example`
     (`Papers/arxiv-2406.02839/ModalForced.lean`)

4. **Sharp amended Lean theorems**:
   - `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_five_sub_lead` (division-free form, valid for all
     $u_0, v_0 \in \mathbb{R}$, in `Papers/arxiv-2406.02839/ForcedResponseLTE.lean`)
   - `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_five_velRatio` ($\kappa = v_0 / (\omega_0 u_0)$
     form under $u_0 \ne 0$, in `Papers/arxiv-2406.02839/ForcedResponseLTE.lean`)
   - `Papers.arxiv_2406_02839.modalForcedDispVec_dispLead_five` (`Papers/arxiv-2406.02839/ModalForced.lean`)

---

### Note 2 — Section 2.5, Intermediate SAV Ratio Expansion Sign (Eq. (2.49) & Eq. (2.50))

1. **Exact source location**:
   `ch-4thObjective-2SAV.tex`, lines 408--422
   (Eq. (2.49) on line 411 and Eq. (2.50) on line 419; also echoed in lines 427 and 431).

2. **Mathematical explanation**:
   Along a smooth linear structural dynamics trajectory, Eq. (2.48) (lines 399--405) correctly
   expands
   $$\dot{\boldsymbol{u}}(t_{n+1})^T \boldsymbol{M} \dot{\boldsymbol{u}}(t_{n+1})
     + \boldsymbol{u}(t_{n+1})^T \boldsymbol{K} \boldsymbol{u}(t_{n+1})
     + 2\Delta t\, \dot{\boldsymbol{u}}(t_{n+1})^T
       (\boldsymbol{C}\dot{\boldsymbol{u}}(t_{n+1}) - \boldsymbol{f}^{\mathrm{ext}}(t_{n+1}))
     = 2\Psi(t_n) + C_E \Delta t^2 + O(\Delta t^3)$$
   with $C_E = \left.\frac{d}{dt}\Theta(t)\right|_{t = t_n}$. Substituting into the reciprocal in
   line 410 gives (for $k \ge 2$, where the $\mathrm{BDF}k$ implicit-step error $O(\Delta t^{k+1})$
   in Eq. (2.47) is $O(\Delta t^3)$):
   $$\Xi_{n+1} = \frac{2\Phi_n}{2\Phi_n + C_E \Delta t^2 + O(\Delta t^3)}
     = 1 - \frac{C_E}{2\Phi_n}\Delta t^2 + O(\Delta t^3).$$
   Line 411 (Eq. (2.49)) dropped the minus sign from $(1 + x)^{-1} = 1 - x + O(x^2)$
   and wrote $1 + \frac{C_E}{2\Phi_n}\Delta t^2 + O(\Delta t^3)$ (while line 419, Eq. (2.50),
   subsequently plugged that sign into $1 - (1 - \Xi_{n+1})^{\beta^{(k)}}$ and wrote $\Phi_0$ in
   place of $\Phi_n$). On a smooth damped 1-DOF oscillator ($M = 1, C = 2,
   K = 1, f^{\mathrm{ext}} = 0, u(t) = e^{-t}, \psi = 1, k = 2, t_0 = 0$), we have $\Psi(0) = 1$,
   $\Phi_0 = \Psi(0) + \psi = 2$, and $C_E = -4 \ne 0$, so the $+ \frac{C_E}{2\Phi_0}\Delta t^2$
   formula fails by $2\Delta t^2 \notin O(\Delta t^3)$. Note also that for $k = 1$, the
   $O(\Delta t^{k+1}) = O(\Delta t^2)$ implicit-step term in Eq. (2.47) contributes at
   order $\Delta t^2$, so $1 - \Xi_{n+1} = O(\Delta t^2)$ still holds for all $k \ge 1$. Because
   $2\beta^{(k)} \ge k + 2$ for every $k \ge 1$, the stabilization perturbation
   $(1 - \Upsilon^{(k)}_{n+1})\boldsymbol{u}^{\mathrm{IM}}_{n+1} = O(\Delta t^{2\beta^{(k)}})
   \subseteq O(\Delta t^{k+2})$ remains strictly higher-order, so the main $k$-th order LTE
   preservation conclusions (lines 436--439) hold unchanged for all $k \ge 1$.

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2406_02839.not_forall_isBigO_imexStepSavRatio_paper_sign`
     (`Papers/arxiv-2406.02839/TruncationError.lean`)

4. **Sharp amended Lean theorems**:
   - `Papers.arxiv_2406_02839.isBigO_imexStepSavRatio_sub_quad` (exact $1 - \frac{C_E}{2\Phi_n}\Delta t^2
     + O(\Delta t^3)$ expansion for all $k \ge 2$, in `Papers/arxiv-2406.02839/TruncationError.lean`)
   - `Papers.arxiv_2406_02839.isBigO_one_sub_imexStepSavRatio` and
     `Papers.arxiv_2406_02839.isBigO_one_sub_imexStepSavScale` ($1 - \Xi_{n+1} = O(\Delta t^2)$ and
     $1 - \Upsilon^{(k)}_{n+1} = O(\Delta t^{2\beta^{(k)}})$ for all $k \ge 1$, in
     `Papers/arxiv-2406.02839/TruncationError.lean`)
   - `Papers.arxiv_2406_02839.isBigO_imexBdfSavDispLTE_sub_lead` and
     `Papers.arxiv_2406_02839.isBigO_imexBdfSavVelLTE_sub_lead` (exact $k$-th order LTE preservation for
     all $k \ge 1$, in `Papers/arxiv-2406.02839/TruncationError.lean`)

---

### Note 3 — Section 2.4, Proof of Theorem 2.2 Intermediate Absolute-Value Display (Eq. (2.32) & Eq. (2.34))

1. **Exact source location**:
   `ch-4thObjective-2SAV.tex`, lines 260--289
   (Eq. (2.32) on lines 261--267 and Eq. (2.34) on lines 278--289, inside the proof of
   Theorem 2.2).

2. **Mathematical explanation**:
   Theorem 2.2 is completely true as stated in the paper: under
   $2\Delta t^2 \|\boldsymbol{L}^{-1}\boldsymbol{f}^{\mathrm{NL}}\|^2 \le \psi$ (where
   $\boldsymbol{M} = \boldsymbol{L}\boldsymbol{L}^T$, $\boldsymbol{C}$ and $\boldsymbol{K}$ are
   symmetric positive semi-definite, and $\boldsymbol{f}^{\mathrm{ext}} = \boldsymbol{0}$), one needs
   only the **one-sided lower bound**
   $$\frac{\Theta[\boldsymbol{u}^{\mathrm{IM}}_{n+1}, \boldsymbol{v}^{\mathrm{IM}}_{n+1}]}
     {\Psi[\boldsymbol{u}^{\mathrm{IM}}_{n+1}, \boldsymbol{v}^{\mathrm{IM}}_{n+1}] + \psi}
     \ge -\frac{1}{2\Delta t}$$
   (since $\boldsymbol{v}^T \boldsymbol{C} \boldsymbol{v} \ge 0$ only increases $\Theta =
   \boldsymbol{v}^T \boldsymbol{C} \boldsymbol{v} + \boldsymbol{v}^T \boldsymbol{f}^{\mathrm{NL}}$)
   to obtain $1 + \Delta t \frac{\Theta}{\Psi + \psi} \ge \frac{1}{2} > 0$ and hence
   $0 < \Phi_{n+1} \le 2\Phi_n$. However, in the intermediate displays Eq. (2.32) and Eq. (2.34)
   of the proof of Theorem 2.2, the paper wrote absolute-value bars $|\Theta| \le
   |(\boldsymbol{v}^{\mathrm{IM}})^T \boldsymbol{f}^{\mathrm{NL}}|$ and
   $\left|\frac{\Theta}{\Psi + \psi}\right| \le \frac{1}{2\Delta t}$, which fail in the positive
   direction whenever positive semi-definite damping $\boldsymbol{v}^T \boldsymbol{C} \boldsymbol{v}$
   is large (e.g. $d = 1, M = [1], C = [4], K = [0], f^{\mathrm{NL}} = 0, \psi = 1, \Delta t = 1,
   u = 0, v = 1$, giving $|\Theta / (\Psi + \psi)| = \frac{8}{3} > \frac{1}{2}$).

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2406_02839.not_forall_abs_savTheta_div_savScalar_le_inv_two_dt`
     (`Papers/arxiv-2406.02839/Stability.lean`)

4. **Sharp amended Lean theorems**:
   - `Papers.arxiv_2406_02839.savTheta_div_savScalar_ge_neg_inv_two_dt` (general one-sided lower bound for
     arbitrary positive semi-definite $\boldsymbol{C}$, in `Papers/arxiv-2406.02839/Stability.lean`)
   - `Papers.arxiv_2406_02839.abs_savTheta_div_savScalar_le_inv_two_dt_zero_damping` (two-sided bound when
     $\boldsymbol{C} = \boldsymbol{0}$, in `Papers/arxiv-2406.02839/Stability.lean`)
   - `Papers.arxiv_2406_02839.exists_pseudoEnergy_bound_nonlinear` (Theorem 2.2 proved with zero extra
     hypotheses, in `Papers/arxiv-2406.02839/Stability.lean`)

## Source & Attribution

- **Title**: *Scalar auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes for nonlinear structural dynamics*
- **Author(s)**: Sun-Beom Kwon, Arun Prakash
- **Copyright**: Copyright © 2024 Sun-Beom Kwon, Arun Prakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.02839 (`arXiv:2406.02839`); DOI: https://doi.org/10.1002/nme.7660
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture (`Papers/arxiv-2406.02839.lean`)

All declarations live in the `Papers.arxiv_2406_02839` namespace on canonical Euclidean and matrix
carriers (`EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ`):

1. **`Papers/arxiv-2406.02839/Scheme.lean`** (*Sections 2.1--2.3 & Algorithm 1*):
   - Continuous nonlinear structural dynamics equations
     $\boldsymbol{M}\ddot{\boldsymbol{u}} + \boldsymbol{C}\dot{\boldsymbol{u}} +
     \boldsymbol{K}\boldsymbol{u} + \boldsymbol{f}^{\mathrm{NL}}(\boldsymbol{u}, \dot{\boldsymbol{u}})
     = \boldsymbol{f}^{\mathrm{ext}}(t)$ (`SatisfiesStructuralODEAt`, `IsStructuralSolution`),
     pseudo-energy $\Psi$ (`pseudoEnergy`), SAV $\Phi = \Psi + \psi$ (`savScalar`), dissipation
     functional $\Theta$ (`savTheta`), and exact evolution laws $\dot{\Psi} = -\Theta$ and
     $\dot{\Phi} = -\Theta$ (`hasDerivAt_pseudoEnergy`, `hasDerivAt_savScalar`).
   - Arbitrary-order IMEX-$\mathrm{BDF}k$ discretization (`bdfHistoryWeight`, `bdfExtrapWeight`,
     `bdfHistorySum`, `bdfExtrap`, `bdfDiff`), positive definiteness of the condensed effective
     stiffness matrix (`imexEffectiveMatrix_posDef`), and unique linear solvability at every step
     without nonlinear iteration (`imexImplicit_existsUnique`).
   - Discrete SAV update (`savNext`, `savNext_iff_bdfSav`), SAV ratio $\Xi_{n+1}$ (`savRatio`,
     `savRatio_savNext`), optimal accuracy exponent $\beta^{(k)}$ (`betaParam`,
     `two_mul_betaParam_gt`, `betaParam_minimal`), stabilization factor $\Upsilon^{(k)}$ and
     polynomial factorization (`savScale`, `savScalePoly`, `savScale_eq_mul_eval_savScalePoly`),
     temporal-locking asymptotic limits (`tendsto_norm_vel_div_pseudoEnergy_zero`,
     `tendsto_norm_disp_div_pseudoEnergy_zero`, `savRatio_le_two_mul_div_psi`,
     `savScalar_smul_eq_sq_mul_add_psi`), and multi-step rollouts (`imexBdfSavState`,
     `imexBdfSavAlgState`).

2. **`Papers/arxiv-2406.02839/Stability.lean`** (*Section 2.4 & Intended-Domain Benchmark Witness*):
   - Algebraic and polynomial stabilization bounds (`four_mul_psi_mul_pseudoEnergy_div_sq_le_one`,
     `norm_mul_norm_div_half_sq_add_two_dt_sq_le`, `abs_eval_savScalePoly_le`,
     `pseudoEnergy_savScale_smul_le`).
   - **Theorem 2.1** (`imexBdfSavPhi_succ_le_linear`, `imexBdfSavPhi_antitone_linear`,
     `exists_pseudoEnergy_bound_linear`): monotone SAV decay $\Phi_{n+1} \le \Phi_n$ and uniform
     pseudo-energy stability $\Psi[\boldsymbol{u}_n, \boldsymbol{v}_n] \le (U^{(k)})^2$ for unforced
     linear structural dynamics at arbitrary order $k \ge 1$ and step size $\Delta t > 0$.
   - **Theorem 2.2** (`choleskyFactorOfPosDef`, `savTheta_div_savScalar_ge_neg_inv_two_dt`,
     `imexBdfSavPhi_le_two_pow_mul`, `exists_pseudoEnergy_bound_nonlinear`) & **Algorithm 1
     Recovery Stability** (`exists_pseudoEnergy_bound_alg_nonlinear`): unconditional nonlinear
     energy stability under $2\Delta t^2 \|\boldsymbol{L}^{-1}\boldsymbol{f}^{\mathrm{NL}}\|^2 \le
     \psi$ ($\boldsymbol{M} = \boldsymbol{L}\boldsymbol{L}^T$), plus a non-diagonal coupled 2-DOF
     damped nonlinear oscillator witness (`exists_coupledBenchmark_pseudoEnergy_bound`) verifying
     joint satisfiability of all hypotheses.

3. **`Papers/arxiv-2406.02839/BdfTruncation.lean`** (*Section 2.5, Conventional $\mathrm{BDF}k$ LTE*):
   - Exact polynomial moment identities (`sum_bdfHistoryWeight`,
     `sum_bdfHistoryWeight_mul_neg_lag`, `sum_bdfHistoryWeight_mul_neg_lag_pow_eq_zero`,
     `sum_bdfHistoryWeight_mul_neg_lag_pow_succ`), backward-difference Taylor defect
     (`isBigO_bdfDiff_sub_deriv`), and conventional $\mathrm{BDF}k$ displacement and velocity local
     truncation error asymptotics (`isBigO_bdfDispLTE_sub_lead`, `isBigO_bdfVelLTE_sub_lead`) for
     every $k \ge 1$ and $d \ge 0$.

4. **`Papers/arxiv-2406.02839/TruncationError.lean`** (*Section 2.5, IMEX-$\mathrm{BDF}k$-SAV LTE*):
   - Doubled quadratic-form SAV ratio identity (`imexStepSavRatio_eq_doubled`), exact
     energy-dissipation Taylor cancellation (`isBigO_energy_dissipation_taylor`), second-order
     SAV ratio accuracy $1 - \Xi_{n+1} = O(\Delta t^2)$ (`isBigO_one_sub_imexStepSavRatio`), sharp
     quadratic expansion for $k \ge 2$ (`isBigO_imexStepSavRatio_sub_quad`), stabilization accuracy
     $1 - \Upsilon^{(k)}_{n+1} = O(\Delta t^{2\beta^{(k)}})$ (`isBigO_one_sub_imexStepSavScale`), and
     main $k$-th order LTE preservation theorems (`isBigO_imexBdfSavDispLTE_sub_lead`,
     `isBigO_imexBdfSavVelLTE_sub_lead`, `isBigO_imexBdfSavDispLTE`, `isBigO_imexBdfSavVelLTE`) for
     all $k \ge 1$.

5. **`Papers/arxiv-2406.02839/ModalForced.lean`** (*Section 2.5 Modal Forced SDOF Analytical Theory*):
   - Forced modal equation $\ddot{u} + 2\zeta\omega_0 \dot{u} + \omega_0^2 u = p_0 \sin(\omega_f t)$,
     exact closed-form underdamped solution (`modalForcedDisp`, `isStructuralSolution_modalForced`),
     smooth ODE derivative recurrence (`iteratedDeriv_add_two_of_modal_ode`), and exact initial
     truncation error leading coefficients for $1 \le k \le 5$ in division-free and
     $\kappa = v_0 / (\omega_0 u_0)$ forms.

6. **`Papers/arxiv-2406.02839/ForcedResponseLTE.lean`** (*Appendix A Forced-Response LTEs*):
   - $O(\Delta t^{k+1})$ order bounds for all $k \ge 1$ (`isBigO_modalForcedDispLTE`,
     `isBigO_modalForcedVelLTE`), exact $O(\Delta t^{k+2})$ expansions for $1 \le k \le 5$ in
     division-free and $\kappa = v_0 / (\omega_0 u_0)$ forms (`isBigO_modalForcedDispLTE_one_velRatio`
     through `isBigO_modalForcedVelLTE_five_velRatio`), and compiling disproofs of the $k = 5$
     displacement forcing sign typo (`not_isBigO_modalForcedDispLTE_five_paper`,
     `not_isBigO_modalForcedDispLTE_five_paper_example`).

7. **`Papers/arxiv-2406.02839/Examples.lean`** (*Section 2.6 & Sections 3.1--3.4 Benchmarks*):
   - Discrete relative $L^2$ error norm (`relL2ErrorNorm`) and range-normalized local/maximum error
     measures (`refRangeSpan`, `localInstError`, `maxInstError`, `maxGlobalError`), Van der Pol
     (with Lopez--Mickens limit-cycle velocity profile `vanDerPolLimitCycleVel`) and Duffing SDOF
     models, simple pendulum conservation and exact time-angle integral
     (`simplePendulum_ode_time_eq_integral_pos`, `simplePendulum_ode_time_eq_integral_neg`), 2-DOF
     spring-pendulum and manufactured solution (`isStructuralSolution_springPendulumMan`), $N$-DOF
     and 20-DOF series Duffing chains (`mdofSeriesTridiag_posDef`,
     `duffing20_imexImplicit_existsUnique`), and seismic/extended Bouc--Wen damper equations
     (`seismicGroundForce`, `boucWenRestoringForce`, `boucWenHystereticRate`).
