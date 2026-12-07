# Auto-Conditioned Primal-Dual Hybrid Gradient Method and ADMM (`arXiv:2410.01979v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the four line-search-free auto-conditioned primal-dual splitting
methods (AC-PDHG, AC-ADMM, AC-APDHG, and AC-AADMM) introduced by Guanghui Lan and Tianjiao
Li, formulated on real Hilbert spaces (`InnerProductSpace ℝ E`, `CompleteSpace E`) and
verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom axioms.

## Formalization Notes

All references below are to the compiled LaTeX source `arxiv_version.tex`
of Guanghui Lan and Tianjiao Li, *Auto-conditioned primal-dual hybrid gradient method and
alternating direction method of multipliers* (`arXiv:2410.01979v1`, dated 2024-10-02).

Each entry documents a mathematical discrepancy between a displayed statement and what follows
from the paper's standing assumptions and proofs, paired with a compiling Hilbert-space
counterexample in `Papers/arxiv_2410_01979/Errata.lean` satisfying every standing and local
hypothesis of the paper, together with the amended theorem proved in the corresponding
module.

---

### 1. Missing normalization factor $\mu_d$ in the definition of $\widetilde y_k$

- **Source location**: Definition of $\widetilde y_k$ in Proposition 2.2 (`arxiv_version.tex`,
  line 464), propagated to the Jensen-inequality step in the proof of Proposition 2.2
  (line 553), Proposition 2.2 (Eq. (34), line 454), Theorem 2.3 (Eq. (60), line 569),
  Corollary 2.4 (Eq. (73), line 620), Proposition 2.5 (line 787), Theorem 3.2 (line 1128),
  Proposition 4.1 (Eq. (158), line 1341), Theorem 4.2 (Eq. (190), line 1460), and
  Corollary 4.3 (Eq. (205), line 1512).
- **Note**: The definition of $\widetilde y_k$ in Proposition 2.2 (line 464) displays
  $$\widetilde y_k := \frac{\sum_{t=1}^{k-1}(\eta_{t+1}(\mu_d + \tau_t) - \eta_{t+2}\tau_{t+1}) y_t + \eta_{k+1}(\mu_d + \tau_k) y_k}{\sum_{t=1}^k \eta_{t+1}}.$$
  Because $\tau_1 = 0$, the numerator weights sum to $\mu_d \sum_{t=1}^k \eta_{t+1}$ rather
  than $\sum_{t=1}^k \eta_{t+1}$. Consequently, the displayed expression equals $\mu_d$ times
  the convex combination needed for Jensen's inequality in the proof of Proposition 2.2
  (line 553) and for the residual identities $A \widehat x_k - b = \mu_d \widetilde y_k$ and
  $K \widehat x_k - B \widehat w_k + b = \mu_d \widetilde y_k$. Whenever $\mu_d \neq 1$, the
  literal formula violates the Jensen-inequality step (line 553) and the downstream gap
  inequalities.
- **Counterexample (`Errata.lean`)**: `errata_unnormalized_dualTilde_counterexample` constructs
  a compact saddle-point problem on $X = Y = [-2, 2] \subseteq \mathbb{R}$ with $A = \mathrm{id}$,
  $f(x) = -x$, $g(y) = 0$, unique saddle point $z^* = (0, 1)$, and $\mu_d = 2$. Along the
  constant adaptive trajectory $(x_t, \bar x_t, \widetilde x_t, y_t) = (0, 0, 0, 1)$ satisfying
  the adaptive parameter policies of Corollary 2.4 and Corollary 4.3 (including
  $\widetilde\tau_t = \tau_t / \mu_d$), the unnormalized display yields
  `dualTildeIterateUnnorm 2 η τ y 2 = 2`, strictly violating the Jensen-inequality step in the
  proof of Proposition 2.2 (line 553) as well as Eq. (34) (Proposition 2.2), Eq. (60)
  (Theorem 2.3), Eq. (73) (Corollary 2.4), Eq. (158) (Proposition 4.1), Eq. (190)
  (Theorem 4.2), and Eq. (205) (Corollary 4.3) at $k = 2$ and $z = (0, 1)$.
- **Formalized statement**: Dividing by $\mu_d \sum_{t=1}^k \eta_{t+1}$ (`dualTildeIterate`
  in `AveragingAndStepsize.lean`) makes $\widetilde y_k$ a true convex combination of
  $\{y_t\}_{t=1}^k$ (`dualTildeIterate_eq_centerMass`), validating `shiftedStepSum_mul_dual_reg_le`
  and all downstream theorems across `PDHG.lean`, `PDHGLinearConstrained.lean`, `ADMM.lean`,
  `AcceleratedPDHG.lean`, `AcceleratedPDHGAdaptive.lean`, and `AcceleratedADMM.lean`.

---

### 2. Unshifted cumulative step-weight sum $\sum_{t=1}^k \eta_t$ versus $\sum_{t=1}^k \eta_{t+1}$

- **Source location**: Proposition 2.2 (Eq. (34), line 454), Theorem 2.3 (Eq. (60), line 570),
  Proposition 2.5 (non-adaptive optimality-gap and constraint-violation displays, lines 752
  and 755), Theorem 3.2 (lines 1045–1046), Proposition 4.1 (Eq. (158), line 1341), Theorem 4.2
  (Eq. (190), line 1461), and Theorem 4.5 (lines 1650 and 1653).
- **Note**: The ergodic iterates $\widehat x_k, \widehat y_k, \widehat w_k$ (defined in
  Proposition 2.2, line 463, and Theorem 3.2, line 1053) and the telescoping proofs
  (lines 536–553, 1096, 1428–1444, 1712) weight iterate $t \in \{1, \dots, k\}$ by
  $\eta_{t+1}$, giving the total weight $\sum_{t=1}^k \eta_{t+1}$ (`shiftedStepSum η k`).
  The theorem statements instead print the unshifted sum $\sum_{t=1}^k \eta_t$
  (`unshiftedStepSum η k`). When $\eta_1$ is much larger than $\eta_2, \eta_3, \dots$ (which
  is permitted by $\eta_2 \le (1-\beta)\eta_1$), $\sum_{t=1}^k \eta_t$ greatly exceeds
  $\sum_{t=1}^k \eta_{t+1}$, making the literal statements false.
- **Counterexample (`Errata.lean`)**: `errata_unshifted_step_sum_counterexample` builds a
  full-dimensional compact problem on $E = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`),
  $F = G = \mathbb{R}$, with nonzero coupling $A(u, v) = v$, $B = \mathrm{id}$, $f(u, v) = u$,
  $G(w) = \tfrac{1}{2} w^2$, saddle point $(0, 0)$, $\eta_1 = 1000$, and $\eta_t = 10^{-3}$
  for $t \ge 2$. Every trajectory and step-size condition of Proposition 2.2, Theorem 2.3,
  Proposition 2.5, Theorem 3.2, Proposition 4.1, Theorem 4.2, and Theorem 4.5
  (`IsAcAadmmTraj`) holds, yet at $k = 2$ the literal unshifted-sum bounds are strictly
  violated (`f(x̂₂) - f(x*) = 9999/2000 > 4`, while the literal RHS is `< 1`), including the
  accelerated optimality-gap display.
- **Formalized statement**: Replacing $\sum_{t=1}^k \eta_t$ by `shiftedStepSum η k`
  ($\sum_{t=1}^k \eta_{t+1}$) restores exact consistency with the ergodic weights and proofs
  across all nine results (`acPdhg_ergodic_gap_recurrence`, `acPdhg_main_gap_bound`,
  `acPdhg_linear_constrained_bounds`, `acAdmm_ergodic_gap_bound`, `acAdmm_convergence_bounds`,
  `acApdhg_ergodic_gap_recurrence`, `acApdhg_main_gap_bound`, `acAadmm_ergodic_gap_bound`,
  `acAadmm_convergence_bounds`).

---

### 3. Unguarded negative bracket numerator under step-sum lower-bound inversion and negative constraint-violation radicands

- **Source location**: Corollary 2.4 (Eq. (73), line 622), Proposition 2.5 (adaptive
  optimality-gap and constraint-violation displays, lines 761 and 764; also non-adaptive
  constraint-violation display, line 755), Theorem 3.2 (non-adaptive constraint-violation
  display, line 1046), Corollary 3.3 (adaptive optimality-gap and constraint-violation
  displays, lines 1186 and 1189), Corollary 4.3 (Eq. (205), line 1514), Proposition 4.4
  (adaptive optimality-gap and constraint-violation displays, lines 1552 and 1555), Theorem 4.5
  (non-adaptive constraint-violation display, line 1653), and Corollary 4.6 (adaptive
  optimality-gap and constraint-violation displays, lines 1755 and 1757).
- **Note**: The adaptive corollaries deduce an upper bound on
  $(\sum_{t=1}^k \eta_{t+1})^{-1}$ from the lower bound on $\sum_{t=1}^k \eta_{t+1}$, and then
  multiply this upper bound by the bracketed initial-distance expression
  $$B_k := \frac{\|x_0 - x\|^2 - \|\bar x_{k+1} - x\|^2}{\beta} + \eta_2\left(\frac{5 L_{A,1}^2}{2\mu_d} - \frac{1}{\eta_1}\right)\|x_1 - x_0\|^2$$
  (or its linearly constrained/ADMM/accelerated counterparts without $-\|\bar x_{k+1} - x\|^2$).
  Multiplying an upper bound on $(\sum_{t=1}^k \eta_{t+1})^{-1}$ by $B_k$ preserves the
  inequality only when $B_k \ge 0$; when $B_k < 0$, the inequality reverses, and in both the
  adaptive and non-adaptive constraint-violation displays (lines 755, 764, 1046, 1189, 1555,
  1653, 1757), the quantity inside $\sqrt{\cdot}$ becomes strictly negative.
- **Counterexample (`Errata.lean`)**: `errata_negative_bracket_adaptive_counterexample` takes
  the closed convex halfspace $X = \{(u, v) \in \mathbb{R}^2 : u + v \ge -1/10\}$,
  $A(u, v) = (u, 1000 v)$, $f(u, v) = u$, $b = 0$, $x_0 = x^* = (0, 0)$, $y^* = (-1, 0)$,
  $\mu_d = 1$, $\beta = 1/6$, $\alpha = 1$, and $\eta_1 = 1/10$. On the unique closed-loop
  adaptive trajectory (satisfying all adaptive parameter equations of Corollaries 2.4, 3.3,
  4.3, and 4.6 and Propositions 2.5 and 4.4, including $\widetilde\tau_t = \tau_t / \mu_d$, as
  well as `IsAcAadmmTraj`), steps $t = 1, 2, 3$ remain on the first axis with $L_{A,1} = 1$
  (giving a strictly negative bracket $B_k = -1/480 < 0$ in the paper's $-1/(2\eta_1)$ form and
  $-1/160 < 0$ in the $-1/\eta_1$ form), while step $t = 4$ contacts the halfspace boundary
  and activates the second coordinate so $L_{A,4}^2 \ge 5 \times 10^5$. At $k = 4$, the
  literal unguarded RHS falls below $-400$, whereas the LHS is at least $-1$, strictly
  violating Eq. (73) (Corollary 2.4), Eq. (205) (Corollary 4.3), and the adaptive
  optimality-gap displays of Proposition 2.5, Corollary 3.3, Proposition 4.4, and
  Corollary 4.6, and producing strictly negative radicands in the adaptive
  constraint-violation displays of Proposition 2.5, Corollary 3.3, Proposition 4.4, and
  Corollary 4.6 (as well as in the non-adaptive constraint-violation displays at lines 755,
  1046, and 1653).
- **Formalized statement**: Guarding the bracket with `max B_k 0` in the adaptive corollaries
  and guarding non-adaptive square-root radicands with `max (μ_d * R) 0` renders all
  non-adaptive and adaptive bounds unconditionally valid (`gap_and_violation_of_forall_reg_lagrangian_le`,
  `acPdhg_linear_constrained_bounds`, `acAdmm_convergence_bounds`, `acApdhg_linear_constrained_bounds`,
  `acAadmm_convergence_bounds`, `acPdhg_adaptive_gap_bound`,
  `acPdhg_linear_constrained_adaptive_bounds`, `acAdmm_adaptive_bounds`,
  `acApdhg_adaptive_gap_bound`, `acApdhg_linear_constrained_adaptive_bounds`,
  `acAadmm_adaptive_bounds`). Whenever $B_k \ge 0$, the accompanying `*_of_nonneg` corollaries
  recover the unguarded adaptive formulas verbatim, and the bounded-domain gap guarantees of
  Corollaries 2.4 and 4.3 hold verbatim without modification because the negative
  $-\eta_2/\eta_1$ term is dropped before bounding the step sum.

---

### 4. Unbounded-domain primal perturbation vector $\delta_{x,k}$

- **Source location**: Section 2.1 remark following Corollary 2.4 (unbounded-domain
  perturbed-gap display, lines 706 and 710) and the analogous Section 4.1 remark for AC-APDHG
  (line 1539).
- **Note**: Line 706 asserts that for unbounded $X, Y$ (under
  $\eta_1 \le 2\mu_d / (5 L_{A,1}^2)$),
  $$\max_{z \in Z} \bigl[Q(\widehat z_k, z) + \langle \delta_{x,k}, x \rangle + \langle \delta_{y,k}, y \rangle\bigr] \le \frac{12 \widehat L_{A,k}^2}{\beta \mu_d (6k + \alpha k(k-3))}\|x_0\|^2 + \frac{\mu_d}{2}\|\widetilde y_0\|^2$$
  with line 710 defining
  $$\delta_{x,k} := \frac{24 \widehat L_{A,k}^2}{\mu_d (6k + \alpha k(k-3))}(\bar x_{k+1} - x_0).$$
  This formula differs from the identity $\|x_0 - x\|^2 - \|\bar x_{k+1} - x\|^2 = \|x_0\|^2 - \|\bar x_{k+1}\|^2 - 2\langle x_0 - \bar x_{k+1}, x\rangle$
  divided by $2\beta \sum_{t=1}^k \eta_{t+1}$ in three ways: (i) the sign of
  $x_0 - \bar x_{k+1}$ is reversed, (ii) the factor $1/\beta$ is omitted, and (iii) replacing
  $(\sum_{t=1}^k \eta_{t+1})^{-1}$ by its upper bound inside a signed inner product
  $\langle \cdot, x \rangle$ fails to preserve the inequality as $x$ ranges over an unbounded
  domain $X$.
- **Counterexample (`Errata.lean`)**: `errata_unbounded_perturb_counterexample` exhibits the
  unbounded problem $X = Y = \mathbb{R}$, $A = \mathrm{id}$, $f(x) = x$, $g(y) = 0$, saddle
  point $z^* = (0, -1)$, $x_0 = \widetilde y_0 = 0$, $\mu_d = 1$, $\beta = 1/6$, $\alpha = 1$,
  and $\eta_1 = 1/10$ (satisfying $5 L_{A,1}^2 \eta_1 \le 2\mu_d$). At $k = 2$, both the
  literal $\delta_{x,2}$ of line 710 (explicitly exceeding the RHS $0$ at $z = (-1, 0)$) and
  its sign-and-$1/\beta$ adjusted upper-bound variant produce an LHS that is unbounded above
  over all of $\mathbb{R} \times \mathbb{R}$ (`∀ M : ℝ, ∃ z ∈ X ×ˢ Y, M < ...`).
- **Formalized statement**: Defining
  `acPdhgPerturbX β₀ η x xBar k := (β₀ * shiftedStepSum η k)⁻¹ • (x 0 - xBar (k + 1))`
  (preserving the exact step-sum factor, the $1/\beta$ factor, and the sign $x_0 - \bar x_{k+1}$)
  makes the perturbed gap bound hold uniformly for all $z \in X \times Y$
  (`acPdhg_unbounded_perturbed_gap_bound` in `PDHG.lean`,
  `acApdhg_unbounded_perturbed_gap_bound` in `AcceleratedPDHGAdaptive.lean`) while preserving
  the paper's $\mathcal{O}(1/k^2)$ and $\mathcal{O}(1/k)$ perturbation-norm decay bounds
  (`acPdhg_unbounded_perturbation_norm_bounds`).

---

#### Minor typographical notes (not formalization notes)

- In the adaptive optimality-gap and constraint-violation displays of Proposition 2.5
  (lines 761, 764), Corollary 3.3 (lines 1186, 1189), Proposition 4.4 (lines 1552, 1555), and
  Corollary 4.6 (lines 1755, 1757), multiplying $-\eta_2/(2\eta_1)$ by $2$ yields the sharper
  coefficient $-\eta_2/\eta_1$ (matching Eq. (73) of Corollary 2.4 and Eq. (205) of
  Corollary 4.3); the displayed $-\eta_2/(2\eta_1)$ form is a valid looser upper bound once
  guarded by `max (...) 0`, and both forms are proved in Lean.
- Lines 1332 and 1636 print references to Algorithm 1 and Algorithm 2 in place of Algorithm 3
  and Algorithm 4, respectively; line 1201 prints $L_{A,1}^2$ in place of $L_{K,1}^2$.

## Source & Attribution

- **Title**: *Auto-conditioned primal-dual hybrid gradient method and alternating direction method of multipliers*
- **Author(s)**: Guanghui Lan, Tianjiao Li
- **Copyright**: Copyright © 2024 Guanghui Lan, Tianjiao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01979 (`arXiv:2410.01979v1`, publication date 2024-10-02); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Setting

All theorems, propositions, lemmas, corollaries, adaptive stepsize recurrences, constructive
closed-loop trajectory existence/uniqueness results, explicit iteration-complexity bounds,
unbounded-domain perturbation bounds, and parameter-free guess-and-check termination and
total-complexity guarantees in Sections 2, 3, and 4 of `arxiv_version.tex`
are formalized under standard Lean axioms:

- **Hilbert-space generality**: While the preprint writes $\mathbb{R}^n, \mathbb{R}^m$ with
  matrices $A, K, B$, the formalization works over general real Hilbert spaces `E`, `F`, `G`
  with continuous linear operators `A : E →L[ℝ] F`, `K : E →L[ℝ] F`, `B : G →L[ℝ] F` and
  Hilbert-space adjoints `ContinuousLinearMap.adjoint`, recovering the finite-dimensional
  Euclidean setting immediately as `EuclideanSpace ℝ (Fin d)`.
- **Smooth convexity bridge**: `IsSmoothConvexOn` captures the exact domain-restricted
  two-sided Bregman/co-coercivity smoothness condition of the paper and connects directly to
  `TauCeti.HasLipschitzGrad` via `isSmoothConvexOn_of_hasLipschitzGrad`.
- **Statement discrepancies**: Four mathematical discrepancies in the displayed equations of
  `arXiv:2410.01979v1` were identified during formalization (the missing $\mu_d$ denominator
  in $\widetilde y_k$, the unshifted step-weight sum $\sum_{t=1}^k \eta_t$ vs.
  $\sum_{t=1}^k \eta_{t+1}$, unguarded negative bracket numerators and constraint-violation
  radicands, and the unbounded-domain primal perturbation $\delta_{x,k}$). All four are
  formalized with amended theorems and compiling Hilbert-space counterexamples in
  `Errata.lean` and documented in `## Formalization Notes`.
- **Non-vacuity**: Concrete multi-dimensional intended-domain joint-satisfiability witnesses on
  `EuclideanSpace ℝ (Fin 2)` with anisotropic (`fin2DiagScaleCLM 2`, `fin2DiagScaleCLM (1/2)`,
  `acAadmmDiagCLM`) and rectangular (`fin2Coord1CLM : ℝ² →L[ℝ] ℝ`) coupling operators and
  nonzero multipliers are proved for all four algorithms and both guess-and-check procedures
  (`nonvacuity_acPdhg_bilinear`, `nonvacuity_acPdhg_linearConstrained_and_guess`,
  `nonvacuity_acAdmm_and_guess`, and `nonvacuity_acApdhg_bilinear_and_linearConstrained` in
  `NonVacuity.lean`, and `nonvacuity_acAadmm` in `AcceleratedADMM.lean`).

## Section-to-Module Mapping

All declarations live inside `namespace Papers.arxiv_2410_01979` and are re-exported by
`Papers/arxiv_2410_01979.lean`.

| Paper section / items | Lean module | Main declarations |
|:--- |:--- |:--- |
| §§1–4 shared formulations & local estimators | `Basic.lean` | `primalDualGap`, `IsBilinearSaddlePoint`, `IsLinearConstrainedSaddlePoint`, `admmGap`, `IsAdmmBilinearSaddlePoint`, `localOpNormEst`, `IsSmoothConvexOn`, `localSmoothEst`, `gap_and_violation_of_forall_reg_lagrangian_le` |
| Proximal optimality, existence & prox-center algebra | `Proximal.lean` | `primal_prox_three_point`, `primal_linearized_prox_vi`, `dual_double_prox_three_point`, `quad_dual_prox_three_point_eq`, `admm_w_subproblem_optimality`, `existsUnique_primalProx_isMinOn`, `existsUnique_dualDoubleProx_isMinOn`, `existsUnique_admmWSubproblem_isMinOn_of_coercive`, `primal_prox_center_step_two`, `primal_prox_center_step_ge_three` |
| Ergodic averages & unified adaptive stepsize policy | `AveragingAndStepsize.lean` | `shiftedStepSum`, `unshiftedStepSum`, `ergodicIterate`, `dualTildeIterate`, `dualTildeIterateUnnorm`, `shiftedStepSum_mul_dual_reg_le`, `shiftedStepSum_mul_sub_le_xTilde_sum`, `adaptiveEta`, `adaptiveTau`, `adaptiveTauTilde`, `adaptive_satisfies_step_conditions`, `adaptiveEta_ge`, `div_shiftedStepSum_adaptiveEta_le` |
| §2.1: Alg. 1 (AC-PDHG), Lem. 2.1, Prop. 2.2, Thm. 2.3, Cor. 2.4 & unbounded remarks | `PDHG.lean` | `IsAcPdhgTraj`, `acPdhg_existsUnique_traj`, `acPdhg_existsUnique_adaptive_traj`, `acPdhg_dual_three_point`, `acPdhg_norm_dual_step_one_le`, `IsAcPdhgStepCond`, `acPdhg_ergodic_gap_recurrence`, `acPdhg_main_gap_bound`, `acPdhg_adaptive_eta_lower_bound`, `acPdhg_adaptive_gap_bound`, `acPdhg_bounded_primal_dual_gap`, `acPdhg_bounded_saddle_gap_complexity`, `acPdhg_unbounded_perturbed_gap_bound`, `acPdhg_unbounded_perturbation_norm_bounds` |
| §2.2: Prop. 2.5, linearly constrained complexity & AC-PDHG guess-and-check | `PDHGLinearConstrained.lean` | `acPdhg_linear_constrained_bounds`, `acPdhg_linear_constrained_adaptive_bounds`, `acPdhg_linear_constrained_complexity`, `acPdhg_linear_constrained_complexity_balanced`, `IsAcPdhgGuessInnerStop`, `acPdhg_guess_soundness`, `acPdhg_guess_continue_implies_lt`, `acPdhg_guess_inner_terminates`, `acPdhg_guess_outer_terminates_and_complexity` |
| §3: Alg. 2 (AC-ADMM), dual prox equivalence, Lem. 3.1, Thm. 3.2 | `ADMM.lean` | `IsAcAdmmTraj`, `acAdmm_dual_update_iff_isMinOn`, `acAdmm_existsUnique_traj`, `acAdmm_existsUnique_adaptive_rollout`, `acAdmm_w_optimality`, `acAdmm_dual_three_point_eq`, `acAdmm_norm_dual_step_one_le`, `IsAcAdmmStepCond`, `acAdmm_ergodic_gap_bound`, `acAdmm_convergence_bounds` |
| §3: Cor. 3.3, `K`-only complexity & AC-ADMM guess-and-check | `ADMMAdaptive.lean` | `acAdmmMaxOpEst`, `IsAcAdmmAdaptiveParam`, `acAdmm_adaptive_satisfies_stepCond`, `acAdmm_adaptive_eta_lower_bound`, `acAdmm_adaptive_bounds`, `acAdmm_complexity`, `acAdmm_complexity_balanced`, `IsAcAdmmGuessInnerStop`, `acAdmm_guess_soundness`, `acAdmm_guess_inner_terminates`, `acAdmm_guess_outer_terminates_and_complexity` |
| §4.1: Alg. 3 (AC-APDHG), Prop. 4.1, Thm. 4.2 | `AcceleratedPDHG.lean` | `IsAcApdhgTraj`, `acApdhgCombinedEst`, `acApdhgMaxEst`, `acApdhg_exists_adaptive_traj`, `IsAcApdhgStepCond`, `acApdhg_adaptive_satisfies_stepCond`, `smooth_primal_telescope_bound`, `acApdhg_ergodic_gap_recurrence`, `sum_acApdhgDelta_le`, `acApdhg_main_gap_bound` |
| §§4.1–4.2: Cor. 4.3, bounded/unbounded rates, Prop. 4.4 & smooth linearly constrained complexity | `AcceleratedPDHGAdaptive.lean` | `acApdhg_adaptive_eta_lower_bound`, `acApdhg_adaptive_gap_bound`, `acApdhg_bounded_primal_dual_gap`, `acApdhg_bounded_complexity`, `acApdhg_unbounded_perturbed_gap_bound`, `acApdhg_linear_constrained_bounds`, `acApdhg_linear_constrained_adaptive_bounds`, `acApdhg_linear_constrained_complexity`, `acApdhg_linear_constrained_complexity_balanced` |
| §4.3: Alg. 4 (AC-AADMM), Thm. 4.5, Cor. 4.6, `K`-only accelerated complexity & 2D non-vacuity | `AcceleratedADMM.lean` | `IsAcAadmmTraj`, `acAadmm_existsUnique_adaptive_traj`, `acAadmm_w_optimality`, `acAadmm_dual_three_point_eq`, `acAadmm_norm_dual_step_one_le`, `acAadmm_ergodic_gap_recurrence`, `acAadmm_ergodic_gap_bound`, `acAadmm_convergence_bounds`, `acAadmm_adaptive_eta_lower_bound`, `acAadmm_adaptive_bounds`, `acAadmm_complexity`, `acAadmm_complexity_balanced`, `nonvacuity_acAadmm` |
| Source discrepancy counterexamples | `Errata.lean` | `errata_unnormalized_dualTilde_counterexample`, `errata_unshifted_step_sum_counterexample`, `errata_negative_bracket_adaptive_counterexample`, `errata_unbounded_perturb_counterexample` |
| 2D intended-domain non-vacuity witnesses | `NonVacuity.lean` | `nonvacuity_acPdhg_bilinear`, `nonvacuity_acPdhg_linearConstrained_and_guess`, `nonvacuity_acAdmm_and_guess`, `nonvacuity_acApdhg_bilinear_and_linearConstrained` |
