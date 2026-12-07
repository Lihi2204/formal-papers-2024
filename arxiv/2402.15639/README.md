# Formalization of `arXiv:2402.15639v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lahcen El Bourkhissi and Ion Necoara, *Complexity of linearized quadratic
penalty for optimization with nonlinear equality constraints* (`arXiv:2402.15639v2`, Journal of
Global Optimization, 2024).

## Source & Attribution

- **Title**: *Complexity of linearized quadratic penalty for optimization with nonlinear equality constraints*
- **Author(s)**: Lahcen El Bourkhissi, Ion Necoara
- **Copyright**: Copyright © 2024 Lahcen El Bourkhissi, Ion Necoara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15639 (`arXiv:2402.15639v2`); DOI: https://doi.org/10.1007/s10898-024-01456-3; Journal of Global Optimization, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, assumptions, algorithms, lemmas, and theorems in Sections 2–4
and the Appendix of `revision4_corrected.tex` (`arXiv:2402.15639v2`)
are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no external megatheorems. One minor source-statement discrepancy (omitted convexity of the
compact set $\mathcal{S}$ in Assumption 2, which breaks Lemma 2 and Lemma 3 as stated) is formally
disproved by explicit Case-1 counterexamples and sharply repaired; see
[Formalization Notes](#formalization-notes). Section 5 (Numerical results: Python benchmarks on
CUTEst problems comparing LQP, SCP, IPOPT, Inexact Restoration, and Algencan, plus Table 1 and
Figure 1) and Section 6 (Conclusions) contain empirical benchmarks and closing prose without
additional theorems.

Ambient spaces are finite-dimensional real Hilbert spaces `E` and `G` (specializing to
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`), bridged canonically to
`Optimization.NonlinearProgram`, `Optimization.normalCone`, `TauCeti.IsLipschitzGradOn`,
`TauCeti.IsDesingularizingOn`, `VariationalAnalysis.SatisfiesSubdiffKLOn`, and
`Optimization.ConvergesRLinearlyTo`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_15639/Defs.lean` | Quadratic penalty `penaltyFn`/`penaltyGrad`, Assumption 1 (`Assumption1`, `assumption1_of_sublevel_subset_closedBall`), Lemma 1 (`fInf`, `penaltyInf`, `bddBelow_of_assumption1`, `bddBelow_penalty_of_assumption1`, `fInf_le_penaltyInf`), Assumptions 2–3 (`Assumption2Raw`, `Assumption2`, `Assumption3`), Definition 1 (`IsFirstOrderSol`, `IsEpsFirstOrderSol`, `IsScaledEpsFirstOrderSol`), Definition 2 (`SatisfiesSmoothKLOn`, `HasSmoothKLAt`, `satisfiesSmoothKLOn_of_satisfiesSubdiffKLOn`), linearized subproblem (`linObj`, `linCon`, `linearizedPenalty`, `regLinearizedPenalty`), exact step `lqpStep` (`lqpStep_zero_obj`), adaptive bounds (`adaptiveBetaBound`, `gammaBoundV2`, `gammaMax`), and Algorithm 1 (`IsLQPSequence`). |
| `Papers/arxiv_2402_15639/Descent.lean` | Sharp constraint Taylor bound (`norm_taylor_residual_F_le_half`), Lemma 2 (`lqp_descent_of_ge_adaptiveBeta`), Algorithm 2 (`BacktrackAccepts`, `backtrack_terminates`, uniform backtracking bound Eq. (12) `backtrack_seq_le_betaBar`), Lyapunov boundedness (Eq. (9), `lyapunov_bounded`, `rho_half_mul_norm_F_sq_le`), Lemma 3 (`norm_penaltyGrad_succ_le_quad`, `norm_penaltyGrad_succ_le`), uniform LICQ lower bound (`exists_pos_licq_const`, `exists_pos_licq_norm_F_le`) and normal-cone specialization (uniform LICQ/normal-cone bound, `normalCone_univ_eq_singleton_zero`, `infDist_neg_adjoint_normalCone_univ`), `TauCeti.IsLipschitzGradOn` bridge, and Case-1 counterexamples (`assumption2Raw_not_lemma3`, `assumption2Raw_not_bounded_gradient`). |
| `Papers/arxiv_2402_15639/Complexity.lean` | Uniform gradient bound (`norm_penaltyGrad_succ_le_gammaBoundV2`), Eq. (17) and $\lim_{k\to\infty}\|\Delta x_k\| = 0$ (`sum_step_sq_le`, `summable_step_sq`, `tendsto_step_sub_zero`), and Theorem 4.1 (`main_result_limitPoints`, `firstOrder_complexity_stationarity`, `firstOrder_complexity_stationarity_two_half`, `isScaledEpsFirstOrderSol_of_small_grad`, `firstOrder_complexity_kkt` giving $\mathcal{O}(\varepsilon^{-2.5})$ KKT complexity), plus Algorithm 3 (`trial_rho_termination`, `trial_rho_termination_inv_eps`, `trial_rho_isEpsFirstOrderSol`). |
| `Papers/arxiv_2402_15639/KLConvergence.lean` | Critical set `critSet`, cluster set `limitPoints`, Lyapunov limit `lyapunovLimit` and error `lyapunovErr`, Section 4.2 gradient-step and descent inequalities Eqs. (18)–(19) with $\Gamma_{\max} = 2(\bar{\beta} + \rho M_F^2)$ (`norm_penaltyGrad_sq_le`, `penalty_descent_grad_sq`) and sharp energy ratio (`penalty_descent_grad_sq_sharp`), followed by Lemma 4 (`limitPoints_compact_subset_crit`), Lemma 5 (`finite_length_of_kl_on_limitPoints`), and Theorem 4.2 (`whole_seq_convergence_rate`). |
| `Papers/arxiv_2402_15639/KLRates.lean` | Theorem 4.3 covering all three power-KL exponent regimes (`kl_finite_termination`, `kl_linear_convergence`, `kl_convergesRLinearlyTo`, `kl_sublinear_convergence`, `kl_convergence_rates`). |
| `Papers/arxiv_2402_15639/Examples.lean` | Canonical `Optimization.NonlinearProgram` bridge (`constraintVec`, `hasLICQ_iff_injective_adjoint`, `exists_isKKTPoint_iff_isFirstOrderSol`), coercive nonconvex quartic non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`nonvacuity_lqp_nonconvex_fin2`), and unit-coefficient power-KL witness (`nonvacuity_kl_unit_profile_fin2`) jointly inhabiting all standing hypotheses including `Assumption1` and `HasSmoothKLAt`. |
| `Papers/arxiv_2402_15639.lean` | Top-level module re-exporting all six modules above. |

## Formalization Notes

This section records genuine mathematical discrepancies identified in the compiled source
`revision4_corrected.tex` (`arXiv:2402.15639v2`, Lahcen El
Bourkhissi and Ion Necoara, *Complexity of linearized quadratic penalty for optimization with
nonlinear equality constraints*) together with the formal counterexamples proved under standard Lean
axioms and the sharp repair adopted in `Papers/arxiv_2402_15639/`. (The earlier `v1` issues
concerning `v1`'s Lemma 2 and Remark 4 were resolved by the authors in `v2` via deletion of `v1`'s
Lemma 2, removal of Remark 4, and introduction of the explicit backtracking bound Eq. (12) for
$\bar{\beta}$ immediately after Lemma 3; this renumbered `v1`'s Lemma 3 on existence of
$\beta_{k+1}$ to Lemma 2, and the gradient-boundedness lemma to Lemma 3, in `v2`.)

### 1. Missing Convexity Hypothesis on the Compact Set $\mathcal{S}$ (Assumption 2 / Lemma 2 / Lemma 3)

- **Source location**: `revision4_corrected.tex:232-240` (Assumption 2),
  `revision4_corrected.tex:376-380` (Lemma 2),
  `revision4_corrected.tex:457-467` (Lemma 3), and Appendix proofs at
  `revision4_corrected.tex:1602-1618` and `1693-1715`.
- **Discrepancy**: Assumption 2 assumes only that $\mathcal{S} \subseteq \mathbb{R}^n$ is compact
  with Lipschitz $\nabla f$ and $J_F$ on $\mathcal{S}$ (plus $\|J_F(x)\| \le M_F$ and LICQ on
  $\mathcal{S}$), without assuming that $\mathcal{S}$ is convex (or that the bounds hold on a
  convex neighborhood containing $[x_k, x_{k+1}]$). The Appendix proofs of Lemma 2
  (`revision4_corrected.tex:1607, 1617`) and Lemma 3 (`revision4_corrected.tex:1701, 1715`) apply
  the descent lemma, second-order Taylor remainder, and mean-value inequality along the segment
  $[x_k, x_{k+1}]$. Without convexity of $\mathcal{S}$, both Lemma 2 and Lemma 3 are false as
  stated.
- **Formal counterexamples**: `Papers.arxiv_2402_15639.assumption2Raw_not_lemma3` and
  `Papers.arxiv_2402_15639.assumption2Raw_not_bounded_gradient`
  (`Papers/arxiv_2402_15639/Descent.lean`), proved under standard Lean axioms. On the compact
  two-point set $\mathcal{S} = \{0, 1\} \subset \mathbb{R}$ with $f(x) = x^2 (x - 1)^2$,
  $F(x) = 100 x^2 (3 - 2x) + x - 3$, $M_F = 1$, $L_f = 1$, $L_F = 1/100$, $\rho = 1$, and the
  alternating sequence $x_{2m} = 0$, $x_{2m+1} = 1$ with $\beta_{2m+1} = 2$, $\beta_{2m+2} = 97$,
  all of `Assumption1`, `Assumption2Raw`, `Assumption3`, the LQP subproblem equation, and the
  adaptive threshold Eq. (5) hold, yet
  $\mathcal{P}_1(x_1) = 4802 > 3.5 = \mathcal{P}_1(x_0) - \frac{\beta_1}{2}\|x_1 - x_0\|^2$,
  and $\|\nabla \mathcal{P}_1(x_1)\| = 98$ violates both Eq. (10) ($3.035 < 98$)
  and Eq. (11) ($5.03 < 98$) at $k = 0$.
- **Sharp repair**: `Papers.arxiv_2402_15639.Assumption2` (`Defs.lean`) adds `Convex ℝ S` to
  `Assumption2Raw`. Under `Assumption2`, `lqp_descent_of_ge_adaptiveBeta` (Lemma 2),
  `norm_penaltyGrad_succ_le_quad` / `norm_penaltyGrad_succ_le` (Lemma 3),
  and all downstream convergence and complexity theorems hold.

### Proof-Argument Notes (Compiled Statements Verified True)

The following proof-step discrepancies in `revision4_corrected.tex` do not falsify the compiled
theorem statements, which are proved verbatim in our formalization:

- **Theorem 4.1 (`revision4_corrected.tex:574-603`)**:
  In Eq. (14) (`revision4_corrected.tex:577-578`), squaring
  $2(L_f + L_F\sqrt{2\rho}\sqrt{\alpha - \bar{f}} + \beta_{k+1})\|\Delta x_{k+1}\|$ yields
  leading constant $4$ (and hence $8/\beta_{k+1}$) rather than $2$ (and $4/\beta_{k+1}$); in Case 2
  (`revision4_corrected.tex:596`), $\|\nabla\mathcal{P}_\rho(x_{k+1})\|^2$ appears in place of
  $\|\nabla\mathcal{P}_\rho(x_{k+1})\|$; and line `603` omits $\sqrt{\epsilon^{-1}}$ in the second
  order term. Our formalization (`firstOrder_complexity_stationarity` and
  `firstOrder_complexity_stationarity_two_half` in `Complexity.lean`) proves the exact stated upper
  bound $4(B + \bar{\beta})^2 D / (\underline{\beta}\epsilon^2) + 2\rho M_F L_F D /
  (\underline{\beta}\epsilon)$ directly via $1 < u + v \implies 1 < 2 u^2 + 2 v$ and recovers
  the $\mathcal{O}(\epsilon^{-2.5})$ KKT bound (`firstOrder_complexity_kkt`).
- **Theorem 4.3 (`revision4_corrected.tex:784-792` vs. `805-833, 840-901`)**:
  In Part (2), the theorem statement writes
  $\bar{c} = \underline{\beta} / ((1 - \nu)^2 \Gamma_{\max}^2)$ whereas the proof uses
  $\bar{c} = \underline{\beta} / (2 (1 - \nu)^2 \Gamma_{\max}^2)$ from Eq. (19) and obtains
  exponent $k - k_1 - 1$ rather than $k - k_1$. Using `penalty_descent_grad_sq_sharp` (proved for
  `v2`'s $\Gamma_{\max} = 2(\bar{\beta} + \rho M_F^2)$ in `KLConvergence.lean`),
  `kl_linear_convergence` (`KLRates.lean`) proves Part (2) verbatim with the sharper stated
  $\bar{c}$ and exponent $k - k_1$. In Part (3), the proof (`revision4_corrected.tex:840-901`)
  quantifies the case split on $r_0$ globally rather than per iterate and concludes with
  $k - k_1 - 1$ (`revision4_corrected.tex:900`); `kl_sublinear_convergence` (`KLRates.lean`)
  applies the per-step dichotomy with $r_0 = 2$ and recovers the exact stated bound with
  $k - k_1$.
