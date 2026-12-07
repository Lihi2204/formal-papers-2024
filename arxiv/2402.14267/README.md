# Asymmetric Relaxations Through the Lens of Information Geometry (`arXiv:2402.14267v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alessandro Bravetti, Miguel Ángel García Ariza, and Pablo Padilla,
*Asymmetric Relaxations Through the Lens of Information Geometry* (`arXiv:2402.14267v2`),
inside `namespace Papers.arxiv_2402_14267`.

## Source & Attribution

- **Title**: *Asymmetric Relaxations Through the Lens of Information Geometry*
- **Author(s)**: Alessandro Bravetti, Miguel Ángel García Ariza, Pablo Padilla
- **Copyright**: Copyright © 2024 Alessandro Bravetti, Miguel Ángel García Ariza, Pablo Padilla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14267 (`arXiv:2402.14267v2`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable mathematical definitions, lemmas, propositions, theorems, corollaries, and figure-associated mathematical assertions in Sections 2–7 and Appendices A–C of `drafta.tex` (`arXiv:2402.14267v2`) are formalized in full, including explicit non-vacuity checks on genuine examples. Section 8 (`\label{sec:C}`, *Concluding remarks*, `drafta.tex:714–762`) consists purely of interpretive discussion and open future research directions and contains no formal theorems or proofs.
- **Source repairs**: Four verified statement or calculation discrepancies in `drafta.tex` (`arXiv:2402.14267v2`) are proved as standard-Lean-axioms counterexample/disproof theorems and paired with repaired proofs of every downstream claim; see [Formalization Notes](#formalization-notes).
  1. **Theorem 2 (`drafta.tex:508–517`)**: Requires strict inequality $C(\dot\gamma^2)^3 < C(\dot\gamma^1)^3$ at equal-speed times (plus explicit rate positivity $\lambda > 0$, equidistant initial divergence, and $\Delta D^* \to 0$); counterexample in `thm_main_nonstrict_counterexample`.
  2. **Equation `(23)` (`drafta.tex:710`)**: Restores the symmetry factor `3` on the mixed $\mathrm{d}T\,\mathrm{d}P^2$ term; counterexample in `eq_AChIG_missing_factor_three_counterexample`.
  3. **Appendix B (`drafta.tex:868–876`)**: Fixed-$\mu$ high-temperature limit $T \to +\infty$ yields $\xi \to 1$ and $C^{111}_\pm / C^{111}_c \to \mp\mathrm{Li}_{a+2}(\mp 1) \neq 1$ (`quantumGas_classical_fixedMu_ratio_ne_one`), whereas the true classical limit `C^{111}_± / C^{111}_c → 1` holds uniformly as fugacity $\xi \to 0^+$ (`quantumGasC111_div_rigidGasC111_tendsto_one_fugacity`).
  4. **Appendix C (`drafta.tex:943–948, 957`)**: Disproves $\Delta A(t_*) = 21.8106$ (true $\Delta A(t_*) < 16$) and the $D_1 - D_2 > 0$ sign assertion (`app_C_deltaA_21_disproof`), while proving $D_q^*(\gamma^1(t)) < D_q^*(\gamma^2(t))$ for all $t > 0$ via `mpemba_nonisobaric_faster_isobaric`.

## Module Map

| Module | Paper Section(s) | Main Declarations |
| :--- | :--- | :--- |
| [DualGeometry.lean](Papers/arxiv_2402_14267/DualGeometry.lean) | Sec. 2, Sec. 5 `C = -∇*g` | `hessMetric`, `primalConn`, `dualConn`, `dual_connection_compatibility`, `amariChentsov`, `amariChentsov_eq_thirdFDeriv`, `amariChentsovDual`, `legendrePot`, `bregmanDivergence_nonneg`, `bregmanDivergence_eq_zero_iff`, `bregmanDivergence_legendre_dual`, `gibbsNegEntropy`, `hasFDerivAt_gibbsNegEntropy`, `expFamily_legendre_eq_neg_entropy`, `expFamily_legendre_eq_klDiv`, `expFamily_bregmanDivergence_eq_klDiv`, `bregmanDivergence_gibbsNegEntropy_eq_klDiv`, `gaussianLoc_gibbs_witness` |
| [GradientFlow.lean](Papers/arxiv_2402_14267/GradientFlow.lean) | Sec. 3: Thm 1, TUR, Cor 1 | `IsRiemannianGradFlow`, `deriv_along_gradFlow`, `dissipatedAvail_eq_integral`, `tur_availability_bound`, `horse_carrot_dissipation_eq`, `horse_carrot_theorem`, `HasHessianGradFlow`, `coerciveMetric_mgradient_bregman_iff`, `newton_law_of_cooling_of_gradFlow`, `hessGradFlow_pregeodesic`, `thermodynamicAvail`, `toEntropyCoord`, `avail_eq_temp_mul_bregmanDivergence_of_entropyInv`, `gibbs_avail_eq_temp_mul_klDiv`, `gibbs_avail_eq_temp_mul_discreteKLDiv`, `quadPot_gradFlow_witness`, `horse_carrot_timeDep_witness`, `boltzmannExp_gibbs_witness` |
| [GeneralAsymmetry.lean](Papers/arxiv_2402_14267/GeneralAsymmetry.lean) | Sec. 5: Thm 2 + Erratum 1 | `pos_of_zero_tendsto_zero_of_crit_strictMax`, `hasDerivAt_hessSpeedSq_along_gradFlow`, `hasDerivAt_bregmanDivergence_along_gradFlow`, `secondDeriv_bregmanDivergence_along_gradFlow`, `equalSpeed_secondDeriv_diff`, `asymmetric_relaxation_criterion`, `hasDerivAt_bregmanDivergence_dual_along_flow`, `secondDeriv_bregmanDivergence_dual_along_flow`, `tendsto_bregmanDivergence_right_of_tendsto`, `asymmetric_relaxation_dual`, `asymmetric_relaxation_dual_1d`, `thm_main_nonstrict_counterexample`, `asymmetric_relaxation_criterion_nonvacuous` |
| [IdealGasIsobaric.lean](Papers/arxiv_2402_14267/IdealGasIsobaric.lean) | Sec. 4, Sec. 5 Eq. `(19)`, App. A: Prop 1 | `idealGasU`, `idealGasV`, `idealGasS`, `idealGas_firstLaw_T`, `idealGas_firstLaw_P`, `idealGasAvail`, `idealGasEnergySV`, `idealGas_bregman_eq_avail`, `isobaricTemp`, `idealGasDeltaAvail`, `amariChentsovDual_idealGasMassieuT`, `idealGas_warming_faster_than_cooling`, `idealGas_equidistant_exists`, `idealGas_warming_faster_than_cooling_nonvacuous` |
| [IdealGasHessian2D.lean](Papers/arxiv_2402_14267/IdealGasHessian2D.lean) | Sec. 5 Eq. `(19)` & App. C 2D metric | `idealGasPsi`, `idealGasPsiCoord`, `bregmanDivergence_idealGasPsiCoord_eq_avail`, `idealGasMetric`, `idealGasMetric_eq_hessMetric`, `idealGasMetric_pos`, `grad_idealGasAvail_eq`, `idealGasAC`, `idealGasAC_eq_amariChentsovDual`, `idealGas_isobaric_via_general_thm2` |
| [NonIsobaricMpemba.lean](Papers/arxiv_2402_14267/NonIsobaricMpemba.lean) | Sec. 7, App. C, Fig. 3 + Errata 2, 4 | `equidistant_P02_bounds`, `exists_unique_equidistant_P02`, `exists_unique_mpemba_crit_time`, `mpemba_equalSpeed_AC_lt`, `mpemba_nonisobaric_faster_isobaric`, `mpemba_speedDiff_profile`, `mpemba_figure3_profile`, `eq_AChIG_missing_factor_three_counterexample`, `app_C_deltaA_21_disproof`, `app_C_deltaA_21_disproof_paper_approx` |
| [QuantumPolylog.lean](Papers/arxiv_2402_14267/QuantumPolylog.lean) | Sec. 6 / App. B analytic tools | `QuantumStat`, `hasDerivAt_polylog_exp`, `contDiffAt_polylog_exp`, `gamma_mul_polylog_neg_eq_integral`, `polylog_neg_of_neg`, `quarter_le_neg_sign_mul_polylog`, `continuousOn_polylog_Icc_neg_one`, `one_lt_polylog_one`, `neg_polylog_neg_one_mem_Ioo`, `tendsto_polylog_div_self`, `abs_polylog_le_div_one_sub`, `abs_polylog_le_div_one_sub_sq`, `abs_polylog_le_zeta_sum` |
| [QuantumIdealGas.lean](Papers/arxiv_2402_14267/QuantumIdealGas.lean) | Sec. 6, App. B, Fig. 2: Prop 2 | `quantumGasU`, `quantumGasN`, `quantumGasPsi`, `quantumGasC111`, `quantumGas_legendre_identity`, `quantumGasC111_eq_neg_thirdDeriv`, `amariChentsovDual_quantumGasPsi`, `quantumGasC111_eq_neg_deriv_firstLaw`, `secondDeriv_quantumGasPsi_pos`, `quantumGasC111_neg`, `isobaric_cooling_faster_of_thirdDeriv_pos`, `isobaric_equidistant_closer_hot_of_thirdDeriv_pos`, `isobaric_cooling_crit_min_of_thirdDeriv_pos`, `quantumGas_cooling_faster_than_warming`, `quantumGas_equidistant_closer_hot`, `quantumGas_cooling_crit_min`, `quantumGas_equidistant_exists`, `quantumGas_cooling_faster_than_warming_nonvacuous` |
| [ClassicalRigidGas.lean](Papers/arxiv_2402_14267/ClassicalRigidGas.lean) | Sec. 6 Eq. `(22)` & App. B limits + Erratum 3 | `rigidGasU`, `rigidGasN`, `rigidGasPsi`, `rigidGasC111`, `rigidGasC111_eq_neg_thirdDeriv`, `rigidGasC111_neg`, `rigidGas_cooling_faster_than_warming`, `rigidGas_equidistant_closer_hot`, `rigidGas_cooling_crit_min`, `rigidGas_equidistant_exists`, `quantumGasC111_div_rigidGasC111_tendsto_one_fugacity`, `quantumGasC111_div_rigidGasC111_tendsto_one`, `quantumGas_classical_fixedMu_ratio_ne_one`, `quantumGas_classical_fixedMu_box_ne_one` |
| [../arxiv-2402.14267.lean](Papers/arxiv_2402_14267/) | Root aggregator | Re-exports all 9 modules above |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_14267'
lake exe axioms --module 'Papers.arxiv_2402_14267'
```

## Formalization Notes

All references below refer to the compiled source
`drafta.tex` (`arXiv:2402.14267v2`). Each entry records the source
statement discrepancy, a Lean 4 counterexample or disproof proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), and the repaired theorem formalized in
`Papers.arxiv_2402_14267`.

---

### 1. Theorem 2 (`\label{thm:main}`, `drafta.tex:508–517`): non-strict inequality and implicit hypotheses

- **Source statement**: Theorem 2 (`drafta.tex:508–517`) states that for two relaxation processes
  $\gamma^{1,2}$ satisfying Eq. `(8)`, if
  $C(\dot\gamma^1,\dot\gamma^1,\dot\gamma^1) \ge C(\dot\gamma^2,\dot\gamma^2,\dot\gamma^2)$
  whenever $\|\dot\gamma^2\| = \|\dot\gamma^1\|$, then relaxation along $\gamma^1$ occurs faster
  than along $\gamma^2$. Surrounding text (`drafta.tex:481–489`) also leaves $\lambda > 0$,
  equidistant initial conditions $D_q^*(p_0^1) = D_q^*(p_0^2)$, and asymptotic convergence
  $\Delta D^*(t) \to 0$ as background hypotheses.
- **Discrepancy**: With non-strict inequality $\ge$, symmetric trajectories on a quadratic
  potential satisfy $C(\dot\gamma^1)^3 = C(\dot\gamma^2)^3 = 0$ while maintaining identical
  divergences $D_q^*(\gamma^1(t)) = D_q^*(\gamma^2(t))$ for all $t \ge 0$, so strict faster
  relaxation does not follow. Moreover, positivity of $\lambda$, equal initial divergence, and
  asymptotic vanishing $\Delta D^*(t) \to 0$ are required in the critical-point argument.
- **Formalized counterexample**: `Papers.arxiv_2402_14267.thm_main_nonstrict_counterexample`
  (`Papers/arxiv_2402_14267/GeneralAsymmetry.lean`) on the strictly convex potential
  $\varphi(x) = x^2 / 2$, equilibrium $q = 0$, rate $\lambda = 1$, and trajectories
  $\gamma_1(t) = e^{-t}$, $\gamma_2(t) = -e^{-t}$, proving both equal initial divergence,
  $\Delta D^*(t) \to 0$, and $C(\dot\gamma_2)^3 \le C(\dot\gamma_1)^3$ at all times alongside
  $D_\varphi(\gamma_1(t) \parallel 0) = D_\varphi(\gamma_2(t) \parallel 0)$ for all $t \ge 0$.
- **Repaired statements**: `Papers.arxiv_2402_14267.asymmetric_relaxation_criterion` (primal
  coordinates), `Papers.arxiv_2402_14267.asymmetric_relaxation_dual` (dual coordinates), and
  `Papers.arxiv_2402_14267.asymmetric_relaxation_dual_1d` (`GeneralAsymmetry.lean`), requiring
  strict inequality $C(\dot\gamma^2)^3 < C(\dot\gamma^1)^3$ at equal-speed times $t > 0$ together
  with $\lambda > 0$, equidistant initial divergences, and $\Delta D^*(t) \to 0$ (paired with
  non-vacuity check `asymmetric_relaxation_criterion_nonvacuous` on $\varphi(x) = -\log x$).

---

### 2. Equation `(23)` (`\label{eq:AChIG}`, `drafta.tex:710`): missing factor `3` on cross term

- **Source statement**: Eq. `(23)` (`drafta.tex:710`) writes the Amari–Chentsov cubic form of a
  closed ideal gas as
  $$C = \frac{(c+1)k_{\mathrm{B}} N}{T^2}\,\mathrm{d}T^3 - \frac{k_{\mathrm{B}} N}{P^2}\,\mathrm{d}T\,\mathrm{d}P^2 + 2\frac{k_{\mathrm{B}} N T}{P^3}\,\mathrm{d}P^3$$
  (printing $N$ for particle number $N_0$).
- **Discrepancy**: Differentiating the Massieu potential $\psi(T, -P)$ three times gives mixed
  partial derivatives $\partial_T \partial_{-P}^2 \psi = k_{\mathrm{B}} N_0 / P^2$, so the fully
  symmetric cubic tensor $-\mathrm{d}^3\psi$ evaluated on a diagonal tangent vector
  $(u_T, -u_P)$ sums three equal mixed permutations $(T, -P, -P)$, $(-P, T, -P)$, $(-P, -P, T)$
  and requires a coefficient $-3$ on $\mathrm{d}T\,\mathrm{d}P^2$ rather than $-1$.
- **Formalized counterexample**:
  `Papers.arxiv_2402_14267.eq_AChIG_missing_factor_three_counterexample`
  (`Papers/arxiv_2402_14267/NonIsobaricMpemba.lean`) proves that `idealGasACPaperEq23` differs from
  `amariChentsovDual (idealGasPsiCoord ...)` at $c = 3/2, N_0 = 1, k_{\mathrm{B}} = 1, T = 300, P = 100$
  and $(u_T, u_P) = (1, 1)$.
- **Repaired statements**: `Papers.arxiv_2402_14267.idealGasAC` and
  `idealGasAC_eq_amariChentsovDual` (`Papers/arxiv_2402_14267/IdealGasHessian2D.lean`) restore
  the factor `3`, and `mpemba_equalSpeed_AC_lt` / `mpemba_nonisobaric_faster_isobaric`
  (`NonIsobaricMpemba.lean`) establish the Section 7 Mpemba comparison using the exact cubic
  form.

---

### 3. Appendix B (`\label{app:QG}`, `drafta.tex:868–876`): fixed-`μ` high-temperature classical limit

- **Source statement**: Appendix B (`drafta.tex:868–876`) argues that as $T \to \infty$ at fixed
  $\mu < 0$, keeping the leading power of $T$ and approximating $\mathrm{Li}_b(\mp\xi) \approx \mp\xi$
  yields $C^{111}_\pm \propto -T^{a-1}\xi$ and reduces $C^{111}_\pm$ to the classical rigid-gas
  value $C^{111}_c$ when $a = 1/2$ and $c = 3/2$.
- **Discrepancy**: Holding $\mu < 0$ fixed as $T \to +\infty$ drives the fugacity
  $\xi = \exp(\mu/(k_{\mathrm{B}} T)) \to 1$ rather than $0$, so the approximation
  $\mathrm{Li}_{a+2}(\mp\xi) \approx \mp\xi$ is invalid in that limit. Under matched normalization
  $A = \kappa \Gamma(a + 1) k_{\mathrm{B}}^{a+1}$ and $c = a + 1$, the leading scaling
  $C^{111}_\pm / (-T^{a-1}\xi)$ converges (`quantumGasC111_tendsto_asymptotic_fixedMu`), but the
  ratio $C^{111}_\pm / C^{111}_c$ converges as $T \to +\infty$ to
  $\mp\mathrm{Li}_{a+2}(\mp 1) \neq 1$ (strictly inside $(0, 1)$ for Fermi–Dirac and strictly
  greater than $1$ for Bose–Einstein).
- **Formalized disproof**: `Papers.arxiv_2402_14267.quantumGas_classical_fixedMu_ratio_ne_one`
  and the 3D box specialization `quantumGas_classical_fixedMu_box_ne_one`
  (`Papers/arxiv_2402_14267/ClassicalRigidGas.lean`).
- **Repaired statements**: `Papers.arxiv_2402_14267.quantumGasC111_div_rigidGasC111_tendsto_one_fugacity`
  proves the uniform classical limit $C^{111}_\pm / C^{111}_c \to 1$ as the fugacity
  $\xi = \exp(\mu/(k_{\mathrm{B}} T)) \to 0^+$ across all $k_{\mathrm{B}} > 0, T > 0, \mu < 0$, and
  `quantumGasC111_div_rigidGasC111_tendsto_one` specializes this at fixed $(k_{\mathrm{B}}, T)$ as
  $\mu \to -\infty$.

---

### 4. Appendix C (`\label{app:Mpemba}`, `drafta.tex:943–948, 957`): sign of `ΔD*` and numeric value `ΔA(t_*)`

- **Source statement**: Appendix C (`drafta.tex:943–948`) writes an explicit formula matching
  $D_q^*(\gamma^1(t)) - D_q^*(\gamma^2(t))$ while stating $\Delta D_q^* > 0$ at `drafta.tex:948`
  (despite defining $\Delta D^* = D_q^*(\gamma^2) - D_q^*(\gamma^1)$ in `drafta.tex:483` and
  plotting $\Delta D^* < 0$ in Figure 3 at `drafta.tex:691`), and `drafta.tex:957` reports
  $\Delta A(t_*) = 21.8106$ at $t_* = 0.511743$ and $P_0^2 = 189.4875$ using Eq. `(23)`.
- **Discrepancy**: Across $P_0^2 \in (189.487, 189.488)$ and $t_* \in (0.51, 0.52)$, the true
  quantity $\Delta A(t_*) = C^*(\dot\eta^1(t_*))^3 - C^*(\dot\eta^2(t_*))^3 =
  -\lambda^3 \Delta[C(\operatorname{grad} D_q^*)^3]$ is strictly less than $16$ ($\approx 14.5033$ at
  $P_0^2 = 189.4875$, $t_* = 0.511743$). Merely omitting the factor $3$ in Eq. `(23)` (`-1/P²`,
  `idealGasACPaperEq23`) yields $\approx 18.1569$ at $(189.4875, 0.511743)$, whereas the reported
  value $21.8106$ (`drafta.tex:957`) corresponds to additionally reversing the sign of the
  $\mathrm{d}T\,\mathrm{d}P^2$ cross term to $+1/P^2$ ($\approx 21.8106$ at
  $P_0^2 = 189.4875$, $t_* = 0.511743$). Furthermore, at $t = 1$ the difference
  $D_q^*(\gamma^1(1)) - D_q^*(\gamma^2(1))$ printed in `drafta.tex:943–944` is strictly negative,
  while $D_q^*(\gamma^2(t)) - D_q^*(\gamma^1(t)) > 0$ holds for all $t > 0$.
- **Formalized disproof**: `Papers.arxiv_2402_14267.app_C_deltaA_21_disproof` and
  `app_C_deltaA_21_disproof_paper_approx` (`Papers/arxiv_2402_14267/NonIsobaricMpemba.lean`)
  rigorously prove both $\Delta A(t_*) < 16$ and $D_1(1) - D_2(1) < 0$.
- **Repaired downstream proof**: `Papers.arxiv_2402_14267.mpemba_nonisobaric_faster_isobaric`
  (`NonIsobaricMpemba.lean`) certifies $D_q^*(\gamma^1(t)) < D_q^*(\gamma^2(t))$ for all $t > 0$.
