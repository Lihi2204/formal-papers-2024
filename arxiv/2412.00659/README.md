# Linear Convergence Analysis of Single-Loop Algorithm for Bilevel Optimization via Small-Gain Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of **arXiv:2412.00659v1** (*"Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via Small-gain Theorem"*, by Jianhui Li, Shi Pu, Jianqi Chen, and Junfeng Wu).

## Formalization Notes

The notes below record two statement and derivation discrepancies encountered while formalizing **arXiv:2412.00659v1** (*"Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via Small-gain Theorem"*, by Jianhui Li, Shi Pu, Jianqi Chen, and Junfeng Wu) in Lean 4, together with compiling counterexamples satisfying all standing assumptions of the paper and the corresponding amended statements.

---

### 1. Parenthetical All-Pairs Gradient Inequalities in Assumptions 1.1 and 2.1

- **Compiled source location (`arXiv:2412.00659v1`)**:
  - `main.tex`, Section 2.2, Assumption 1.1 (line 220):
    > *"Function $g(\omega, \cdot)$ is $\mu_g$-strongly convex, i.e., $\langle \nabla_v g(\omega, v), v'-v \rangle \leq -\frac{\mu_g}{2}\Vert v-v' \Vert_2^2$ holds for any $\omega, v, v'$;"*
  - `main.tex`, Section 2.2, Assumption 2.1 (line 233):
    > *"Function $f_*(\cdot)$ is $\mu_f$-strongly convex, i.e., $\langle \nabla_\omega f_*(\omega), \omega'-\omega \rangle \leq -\frac{\mu_f}{2}\Vert \omega - \omega' \Vert_2^2$ holds for all $\omega, \omega'$;"*

- **Explanation**:
  Under standard $\mu$-strong convexity of a differentiable function $h : \mathbb{R}^d \to \mathbb{R}$, the first-order paraboloid lower bound is
  $$h(y) - h(x) \ge \langle \nabla h(x), y - x \rangle + \frac{\mu}{2}\Vert y - x \Vert_2^2 \qquad \forall x, y \in \mathbb{R}^d.$$
  Dropping $h(y) - h(x)$ is valid when $y = x^*$ is the global minimizer of $h$ (since $h(x^*) \le h(x)$, and in fact two-point strong monotonicity gives $\langle \nabla h(x), x^* - x \rangle \le -\mu \Vert x - x^* \Vert_2^2$), which is the specialization used in the proofs of Lemma 4 (line 381, at $\omega' = \omega^*$) and Lemma 5 (line 418, at $v' = v_*(\omega_k)$). Taken literally over all pairs $(x, y)$ on $\mathbb{R}^d$ with $d \ge 1$ and $\mu > 0$, however, the inequality $\langle G(x), y - x \rangle \le -\frac{\mu}{2}\Vert x - y \Vert_2^2$ cannot hold for any map $G : \mathbb{R}^d \to \mathbb{R}^d$: fixing $x = 0$ and a unit vector $e_0$, evaluating at $y = e_0$ and $y = -e_0$ gives $\langle G(0), e_0 \rangle \le -\frac{\mu}{2}$ and $-\langle G(0), e_0 \rangle \le -\frac{\mu}{2}$, whose sum is $0 \le -\mu < 0$.

- **Lean counterexamples on standing-assumption-compliant carriers**:
  - `Papers.arxiv_2412_00659.not_exists_all_pairs_strong_convex_ineq` (`Preliminaries.lean`): proves on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`, `0 < μ`) that no map $G$ satisfies $\forall x\, y,\; \langle G(x), y - x \rangle \le -(\mu / 2)\Vert x - y \Vert^2$.
  - `Papers.arxiv_2412_00659.errata_quadratic_satisfies_assumptions_and_refutes_all_pairs` (`Preliminaries.lean`): exhibits the $C^2$ quadratic bilevel problem $f(\omega, v) = \frac{1}{2}\Vert\omega\Vert^2 + \frac{1}{2}\Vert v\Vert^2$, $g(\omega, v) = \frac{1}{2}\Vert v\Vert^2$ on $\mathbb{R}^1 \times \mathbb{R}^1$ satisfying all standing regularity and Lipschitz conditions while giving a counterexample to both literal all-pairs inequalities.
  - `Papers.arxiv_2412_00659.coupled_bilevel_satisfies_assumptions_and_converges` (`Convergence.lean`): exhibits the coupled $C^2$ quadratic bilevel problem $f(\omega, v) = \frac{1}{2}\Vert\omega\Vert^2 + \frac{1}{2}\Vert v\Vert^2$, $g(\omega, v) = \frac{1}{2}\Vert v\Vert^2 - \langle \omega, v\rangle$ on $\mathbb{R}^1 \times \mathbb{R}^1$ (with non-constant $v_*(\omega) = \omega$ and nonzero cross-Hessian) satisfying every standing assumption and every step-size condition of Theorem 1 while giving a counterexample to both literal all-pairs inequalities.

- **Amended Lean statements**:
  - `Papers.arxiv_2412_00659.AssumptionLowerStrongly`, `Papers.arxiv_2412_00659.AssumptionLower`, and `Papers.arxiv_2412_00659.AssumptionUpper` (`Preliminaries.lean`) formalize $\mu_g$-strong convexity of $g(\omega, \cdot)$ and $\mu_f$-strong convexity of $f_*$ via Mathlib's `StrongConvexOn Set.univ`.
  - `Papers.arxiv_2412_00659.inner_gradV_lowerSol_sub_le` / `inner_gradV_lowerSol_sub_le_neg_mul` and `Papers.arxiv_2412_00659.inner_gradient_upperObj_upperMin_sub_le` / `inner_gradient_upperObj_upperMin_sub_le_neg_mul` (`Preliminaries.lean`) derive both the $-\frac{\mu}{2}$ and $-\mu$ minimizer-anchored inner-product bounds used in Section 3.2.

---

### 2. Lower-Level Factor $\mu_g$ in the Convergence-Rate Expression of Theorem 1

- **Compiled source location (`arXiv:2412.00659v1`)**:
  - `main.tex`, Section 3.3, Theorem 1 (lines 514–524) and its proof (lines 556–572):
    > Theorem 1 states linear convergence with rate $\rho^k$, where
    > $$\rho \leq \max\left\{ \sqrt{ 1-\frac{3\mu_f\alpha}{4}\left(1-\frac{8(H_\omega^2+2\frac{H_v^2H^2}{\mu_g^2})\alpha}{\mu_f}\right)}, \sqrt{1-\frac{\mu_g\beta}{2}(1-4 L_g^2\beta) } \right\}.$$

- **Explanation**:
  In the proof of Theorem 1 (lines 566–572), with the sector weight $b = -\frac{2H_v^2}{\mu_f}\lambda_1 + \frac{3\mu_g}{8}\lambda_2 - 4H_v^2\lambda_3 - 2L_g^2\lambda_4$ from Lemma 6 and the assignments $\alpha = \frac{2\lambda_3}{3\lambda_1}$, $\beta = \frac{2\lambda_4}{\lambda_2}$, and $\frac{\lambda_1}{\lambda_2} = \frac{\mu_g / 8}{2H_v^2/\mu_f + 6H_v^2\alpha}$, line 570 derives
  $$\frac{b}{\lambda_2} = \frac{\mu_g}{4} - L_g^2\beta.$$
  Substituting $\frac{4\lambda_4}{\lambda_2} = 2\beta$ and $\frac{b}{\lambda_2} = \frac{\mu_g}{4} - L_g^2\beta$ into the second diagonal rate radicand $1 - \frac{4\lambda_4 b}{\lambda_2^2}$ (line 558) yields
  $$1 - \frac{4\lambda_4 b}{\lambda_2^2} = 1 - 2\beta\left(\frac{\mu_g}{4} - L_g^2\beta\right) = 1 - \frac{\mu_g\beta}{2}\left(1 - \frac{4L_g^2\beta}{\mu_g}\right),$$
  whereas factoring out $\frac{\mu_g\beta}{2}$ in the displayed Theorem 1 bound omitted division by $\mu_g$ on the $4L_g^2\beta$ term:
  1. When $\mu_g > 1$, the step-size bound $\beta < \min\bigl\{\frac{\mu_g}{8L_g^2}, \frac{1}{4\mu_g}\bigr\}$ permits $4L_g^2\beta > 1$ (since $\beta < \frac{\mu_g}{8L_g^2} \iff 4L_g^2\beta < \frac{\mu_g}{2}$), making the printed second term $\sqrt{1 - \frac{\mu_g\beta}{2}(1 - 4L_g^2\beta)}$ strictly greater than $1$, whereas $\sqrt{1 - \frac{\mu_g\beta}{2}(1 - \frac{4L_g^2\beta}{\mu_g})}$ remains strictly in $(0, 1)$.
  2. Conversely, when $0 < \mu_g < 1$, we have $1 - 4L_g^2\beta > 1 - \frac{4L_g^2\beta}{\mu_g}$, so the proof's half-modulus rate threshold $\max\bigl\{\sqrt{1 - \frac{4\lambda_3 a}{3\lambda_1^2}}, \sqrt{1 - \frac{4\lambda_4 b}{\lambda_2^2}}\bigr\}$ can strictly exceed Theorem 1's printed `max` expression.
  3. Because $\mu_g$-strong convexity (`StrongConvexOn Set.univ μ_g`) and $\mu_f$-strong convexity (`StrongConvexOn Set.univ μ_f`) yield the full two-point strong-monotonicity factor $-\mu$ rather than $-\frac{\mu}{2}$ at the minimizer (`controlPhi1_inner_ge_sharp`, `controlPhi2_inner_ge_sharp`), replacing $(a, b)$ by the valid tighter weights $(a_{\mathrm{sharp}}, b_{\mathrm{sharp}})$ gives
     $$1 - \frac{4\lambda_4 b_{\mathrm{sharp}}}{\lambda_2^2} = 1 - \frac{3\mu_g\beta}{2} + 2L_g^2\beta^2 < 1 - \frac{\mu_g\beta}{2}(1 - 4L_g^2\beta)$$
     for every admissible $(\mu_g, L_g, \beta)$, so a genuine contraction factor $\rho \in (0, 1)$ satisfying Theorem 1's printed `ρ ≤ max{...}` inequality does exist under the stated hypotheses.

- **Lean counterexamples on standing-assumption-compliant carriers**:
  - `Papers.arxiv_2412_00659.errata_coupled_rate_exceeds_one` (`Convergence.lean`): on the coupled $C^2$ quadratic bilevel problem $f(\omega, v) = \frac{1}{2}\Vert\omega\Vert^2 + \frac{1}{2}\Vert v\Vert^2$, $g(\omega, v) = 2\Vert v\Vert^2 - 4\langle\omega, v\rangle$ (`paramBilevelF 1`, `paramBilevelG 4`, with non-constant $v_*(\omega) = \omega$ and nonzero cross-Hessian $\nabla_{\omega v}^2 g \ne 0$) and parameters $\mu_g = L_g = 4$, $H = 5$, $\mu_f = 2$, $H_\omega = H_v = 1$, $\alpha = 10^{-5}$, $\beta = \frac{1}{40}$, proves that all standing assumptions and all three step-size bounds hold while Theorem 1's printed `max` expression strictly exceeds $1$.
  - `Papers.arxiv_2412_00659.errata_coupled_half_modulus_exceeds_printed` (`Convergence.lean`): on the coupled $C^2$ quadratic bilevel problem `paramBilevelF (1 / 10000)`, `paramBilevelG (1 / 2)` (with non-constant $v_*(\omega) = \omega$ and nonzero cross-Hessian $\nabla_{\omega v}^2 g \ne 0$) and parameters $\mu_g = L_g = \frac{1}{2}$, $H = 1$, $\mu_f = 1$, $H_\omega = 1$, $H_v = 10^{-4}$, $\alpha = 10^{-2}$, $\beta = 10^{-3}$, proves that all standing assumptions and all three step-size bounds hold while the proof's half-modulus `max` rate bound strictly exceeds Theorem 1's printed `max` expression.

- **Amended and certified Lean statements**:
  - `Papers.arxiv_2412_00659.final_convergence_derived` (`Convergence.lean`): proves linear convergence at every rate $\rho \in (\rho_0, 1)$ for the exact factor-adjusted threshold
    $$\rho_0 = \max\left\{\sqrt{1 - \frac{3\mu_f\alpha}{4}\left(1 - \frac{8(H_\omega^2 + 2H_v^2 H^2/\mu_g^2)\alpha}{\mu_f}\right)},\; \sqrt{1 - \frac{\mu_g\beta}{2}\left(1 - \frac{4L_g^2\beta}{\mu_g}\right)}\right\} < 1.$$
  - `Papers.arxiv_2412_00659.final_convergence` (`Convergence.lean`): proves via the full-modulus strong-monotonicity sector weights (`iqcCoeffASharp`, `iqcCoeffBSharp`) that under the exact standing assumptions and step-size bounds of Theorem 1, there exists $\rho \in (0, 1)$ satisfying Theorem 1's printed upper bound $\rho \le \max\{\dots\}$ along with constants $c_\omega, c_v > 0$ certifying linear convergence of $(\omega_k, v_k)$ to $(\omega^*, v_*(\omega^*))$.

## Source & Attribution

- **Title**: *Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via Small-gain Theorem*
- **Author(s)**: Jianhui Li, Shi Pu, Jianqi Chen, Junfeng Wu
- **Copyright**: Copyright © 2024 Jianhui Li, Shi Pu, Jianqi Chen, Junfeng Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00659 (`arXiv:2412.00659v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and theorems of `arXiv:2412.00659v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no imported megatheorems, and no conditional open-conjecture hypotheses:

1. **Bilevel Formulation, Implicit Hypergradient, and Solution Lipschitz Continuity** (`Preliminaries.lean`):
   - Models the bilevel problem $\min_{\omega \in \mathbb{R}^m} f(\omega, v_*(\omega))$ where $v_*(\omega) = \arg\min_{v \in \mathbb{R}^n} g(\omega, v)$ on `EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)`.
   - Proves invertibility of the lower-level Hessian $\nabla_{vv}^2 g(\omega, v)$ with inverse operator-norm bound $\Vert [\nabla_{vv}^2 g(\omega, v)]^{-1}\Vert \le 1/\mu_g$, strict differentiability of $v_*(\omega)$ via the Banach-space implicit function theorem (`hasStrictFDerivAt_lowerSol`), the exact hypergradient identity $\nabla f_*(\omega) = \tilde{\nabla} f(\omega, v_*(\omega))$ (`gradient_upperObj_eq_approxGrad`), and $\frac{H}{\mu_g}$-Lipschitz continuity of $v_*$ (`lowerSol_lipschitz`, Lemma 1).
   - Proves Remark 1 (`not_bddAbove_norm_gradient_of_strongConvexOn`), showing that a strongly convex differentiable objective on a nonzero Euclidean space cannot have a uniformly bounded gradient.

2. **Discrete-Time Signal Spaces, LTI Realizations, and Small-Gain Conversion** (`LinearSystems.lean`, `SmallGain.lean`):
   - Defines one-sided $\ell_{2e}$ and $\ell_2$ sequences (bridged to Mathlib's `Memℓp · 2` and `lp`), causal operators, induced $\ell_2$ operator gain $\Vert K\Vert$, discrete-time LTI state-space realizations $(A, B, C, D)$, minimal (controllable and observable) realizations, time-varying exponential multipliers $\rho_\pm$, and frequency-domain transfer matrices $\hat P(z)$ with $\mathcal{H}_\infty$ norm $\sup_{\theta \in [-\pi, \pi]} \Vert \hat P(\mathrm{e}^{\mathrm{i}\theta})\Vert$.
   - Proves $\Vert P\Vert = \Vert \hat P(z)\Vert_\infty$ for first-order one-block and two-block diagonal LTI plants, the discrete-time $\ell_2$ small-gain theorem (`small_gain_bibo`), and the Boczar–Lessard–Recht exponential stability conversion theorem (`exp_stable_of_expModified_bibo`, Lemma 2) via observability Gramian / finite-window state reconstruction and controllability steering.

3. **Shifted Feedback Interconnection, Sector Relocation, and Linear Convergence** (`SystemIQC.lean`, `NonlinearGain.lean`, `Convergence.lean`):
   - Casts the single-loop update $\omega_{k+1} = \omega_k - \alpha \tilde{\nabla} f(\omega_k, v_k)$, $v_{k+1} = v_k - \beta \nabla_v g(\omega_k, v_k)$ into the coordinate-shifted feedback interconnection $[P, K]$ with state $x_k = [\omega_k - \omega^*;\, v_k - v_*(\omega_k)]$ (`closedLoopState_bilevelPlant_eq_stateIter`).
   - Proves the upper- and lower-level quadratic inequalities (`upper_iqc`, Lemma 4; `lower_iqc`, Lemma 5), the $2(m+n) \times 2(m+n)$ congruence identity $M^\top N_0 M = \mathrm{diag}(-I_{m+n}, I_{m+n})$, the nonlinear sector relocation lemma (`nonlinear_gain`, Lemma 6), and unit induced $\ell_2$ gain $\Vert \rho_- \circ K' \circ \rho_+\Vert \le 1$ (`operatorGain_expModified_transformedPhi_le_one`).
   - Proves closed-loop trajectory equivalence with $[P', K']$, the piecewise exact $\mathcal{H}_\infty$ norm formulas for $\hat P'_{\rho,1}(z)$ and $\hat P'_{\rho,2}(z)$, feasibility of $(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$ under the three step-size bounds (`exists_feasible_multipliers`), and linear convergence of $(\omega_k, v_k)$ to $(\omega^*, v_*(\omega^*))$ (`final_convergence` and `final_convergence_derived`, Theorem 1), verified on a concrete coupled quadratic bilevel problem (`coupled_bilevel_satisfies_assumptions_and_converges`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2412.00659v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2412_00659.lean` | Re-exports all six modules under `namespace Papers.arxiv_2412_00659` |
| §1 Introduction (problem `(1)`), §2.1 Single-loop algorithm `(2)`, §2.2 Assumptions 1–3, Remark 1, Lemma 1 | `Papers/arxiv_2412_00659/Preliminaries.lean` | `lowerSol`, `upperObj`, `upperMin`, `approxGrad`, `singleLoopIter`, `omegaIter`, `vIter`, `AssumptionLower`, `AssumptionUpper`, `AssumptionCrossHessianBound`, `hasStrictFDerivAt_lowerSol`, `gradient_upperObj_eq_approxGrad`, `lowerSol_lipschitz`, `not_bddAbove_norm_gradient_of_strongConvexOn` |
| §1 Notation ($\ell_{2e}$, $\ell_2$, $\|K\|$, $\|\hat K(z)\|_\infty$), §3.1 LTI & $\rho_\pm$, §3.3 Diagonal $\mathcal{H}_\infty$ | `Papers/arxiv_2412_00659/LinearSystems.lean` | `truncL2Norm`, `IsL2Seq`, `l2Norm`, `IsCausal`, `IsBoundedCausal`, `operatorGain`, `DiscreteLTI`, `DiscreteLTI.IsMinimal`, `DiscreteLTI.expScale`, `DiscreteLTI.hInftyNorm`, `rhoPlus`, `rhoMinus`, `oneBlockDiagLTI`, `twoBlockDiagLTI`, `operatorGain_ioMap_eq_hInftyNorm_twoBlockDiagLTI` |
| §3.1 Definitions 1–2, Lemma 2, Small-Gain Lemma (Lemma 3) | `Papers/arxiv_2412_00659/SmallGain.lean` | `IsClosedLoopSol`, `closedLoopState`, `closedLoopIOMap`, `IsWellPosed`, `IsInternallyStable`, `IsExpStableWithRate`, `IsBIBOStable`, `small_gain_bibo`, `exp_stable_of_expModified_bibo` |
| §3.1 Shifted dynamics `(3)`–`(6)`, §3.2 Lemmas 4–5 | `Papers/arxiv_2412_00659/SystemIQC.lean` | `statePoint`, `stateIter`, `controlPhi1`, `controlPhi2`, `controlPhi`, `bilevelPlant`, `closedLoopState_bilevelPlant_eq_stateIter`, `upper_iqc`, `lower_iqc` |
| §3.2 Combined IQC `(15)`, transformation `M` `(16)`, Lemma 6, transformed nonlinearity $K'$ | `Papers/arxiv_2412_00659/NonlinearGain.lean` | `iqcCoeffA`, `iqcCoeffB`, `iqcCoeffASharp`, `iqcCoeffBSharp`, `iqcMatrixN0`, `sectorMatrixM`, `sectorMatrixMInv`, `nonlinear_gain`, `transformedPhi`, `operatorGain_expModified_transformedPhi_le_one` |
| §3.3 Transformed plant $P'$, $\mathcal{H}_\infty$ norms, Theorem 1, coupled benchmark & formalization notes witnesses | `Papers/arxiv_2412_00659/Convergence.lean` | `transformedPlant`, `isMinimal_transformedPlant`, `hInftyNorm_expScale_transformedPlant_block1_le_one`, `hInftyNorm_expScale_transformedPlant_of_opt_stepsize`, `exists_feasible_multipliers`, `final_convergence`, `final_convergence_derived`, `coupled_bilevel_satisfies_assumptions_and_converges` |
