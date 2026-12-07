# Local and Global Convergence of Greedy Parabolic Target-Following Methods for Linear Programming (`arXiv:2412.14934v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yurii Nesterov's preprint *"Local and Global Convergence of Greedy Parabolic Target-Following Methods for Linear Programming"* (`arXiv:2412.14934v1`, `math.OC`, December 2024).

## Formalization Notes

The notes below record statement discrepancies identified during formalization of:

> Yurii Nesterov, *"Local and Global Convergence of Greedy Parabolic Target-Following Methods for Linear Programming"*, `arXiv:2412.14934v1` (`main.tex`).

Each entry cites the exact location in `arXiv:2412.14934v1`, provides a Lean 4 counterexample satisfying all standing and local assumptions of the paper, and documents the repaired formalization proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Entrywise vs. Euclidean Operator Norm in Local UTD Bounds (Section 3)

- **Location in `arXiv:2412.14934v1`**: Section 3, Theorem 1 / equation `(3.9)` (`main.tex:478, 563–633`), and downstream local bounds Lemma 2, Lemma 3, `(3.16)`, Theorem 2, Theorem 3, and `(6.5)`.
- **Note**: Just after Assumption 1 (`main.tex:478`), the source defines $\kappa = \|A_B^{-1} A_N\|_\infty = \|A_N^\top A_B^{-\top}\|_\infty$, where earlier (`main.tex:282`) $\|C\|_\infty = \max_{i,j} |C^{(i,j)}|$ is the entrywise max-abs norm (`basisKappaInf`). While Lemma 1 and Corollary 1 hold with this entrywise $\kappa$ (proved in `LocalBounds.lean` as `duality_gap_partition`, `abs_xB_sub_le`, `abs_sN_sub_le`, `weighted_l1_le_gap`, `xB_ge_of_gap`, and `sN_ge_of_gap`), the Euclidean norm bounds `(3.9)` apply the $\ell_2$-induced inequalities $\|(A_B^{-1} A_N) u\| \le \kappa \|u\|$ and $\|(A_N^\top A_B^{-\top}) v\| \le \kappa \|v\|$ (`main.tex:585–632`). For a $k \times p$ matrix $C$, the entrywise norm $\|C\|_\infty$ can be strictly smaller than the Euclidean operator norm $\|C\|_2$, so `(3.9)` does not hold as stated with `basisKappaInf`.
- **Counterexample (`Papers/arxiv_2412_14934/LocalBounds.lean`)**: `theorem1_entrywise_counterexample` constructs an explicit non-degenerate standard-form LP on `Fin 2 ⊕ Fin 2` with $A_B = I_2$ and $A_N = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ (`basisKappaInf A = 1`, `basisKappaOp A ≤ 2`), a strictly feasible primal–dual point $(x, s, y)$ satisfying $\rho_x \rho_s = 10^{-4} < 1 = \kappa_\infty^{-2}$, and an exact UTD solution $(\Delta^x, \Delta^s, \Delta^y)$ violating the basic primal bound:
  $$\|\Delta^x_B\| = \frac{5000}{2501}\sqrt{2} > \frac{1}{1 - 10^{-4}}\sqrt{2} = \frac{\kappa_\infty}{1 - \kappa_\infty^2 \rho_x \rho_s}(\delta_s + \kappa_\infty \rho_s \delta_x).$$
- **Amended Formalization**: Replacing $\kappa$ by the Euclidean operator norm `basisKappaOp A` (`‖(basisRatio A).toEuclideanLin.toContinuousLinearMap‖`, which satisfies `basisKappaInf A ≤ basisKappaOp A` via `basisKappaInf_le_basisKappaOp`) validates `(3.9)` (`utd_local_bounds`, `utd_local_bounds_of_lt_inv_sq`), Lemma 2 (`rhoX_le_of_gap`, `rhoS_le_of_gap`, `deltaX_le_of_gap`, `deltaS_le_of_gap`), Lemma 3 (`utd_prod_bound_B`, `utd_prod_bound_N`, `utd_norm_x_le`, `utd_norm_s_le`), `(3.16)` (`utd_hadamard_sq_le`, `utd_hadamard_le`), and the local convergence theorems in `TPTFM.lean`, `ACPTFM.lean`, `PTFM2.lean`, `PTFM2Global.lean`, and `FiniteTermination.lean`.

---

### 2. Missing $r$ Factor in the Second Local Cubic Bound of `PTFM2` (Equation `(6.5)`)

- **Location in `arXiv:2412.14934v1`**: Section 6, second inequality of `(6.5)` (`main.tex:1312–1318`).
- **Note**: The first inequality of `(6.5)` gives
  $$f_{k+1} \le \frac{5(n+1)(1+\kappa^2)c_3}{\pi_* r (f_0 - f_k)} f_k^3.$$
  Using $\pi_* \ge 4 \kappa f_0$ gives $\frac{1+\kappa^2}{\pi_* r} \le \frac{1/\kappa + \kappa}{4 r f_0}$, which retains $r \in (0, 1)$ in the denominator. The preprint's second inequality in `(6.5)` omits $r$ and writes
  $$f_{k+1} \le (n+1)\left(\frac{1}{\kappa} + \kappa\right) \frac{5 c_3 f_k^3}{4 f_0 (f_0 - f_k)}.$$
- **Counterexample (`Papers/arxiv_2412_14934/PTFM2.lean`)**: `eq_rate3_second_bound_counterexample` constructs an explicit non-degenerate standard-form LP on `Fin 1 ⊕ Fin 1` with $A = (1, 1)$, $b = 1$, $c = (0, 1)$ (`basisKappaInf A = basisKappaOp A = 1`, $\pi_* = 1$), strictly feasible initialization $u_0$ with $4 \kappa f_0 \le \pi_*$, a ray-scaled iterate $(u, w)$ satisfying $\delta(z) = 0 \le \frac{r}{2 + r}$, and a small target proximity $r \in (0, 1)$ reaching $\Psi(\hat z(\alpha)) = \omega_*(r)$ for which
  $$(n+1)\left(\frac{1}{\kappa} + \kappa\right) \frac{5 c_3 f_k^3}{4 f_0 (f_0 - f_k)} < (1 - \alpha) v_0 = f_{k+1}.$$
- **Amended Formalization**: `ptfm2_local_cubic_decay_kappa` in `Papers/arxiv_2412_14934/PTFM2.lean` proves the corrected inequality retaining $r$ in the denominator:
  $$(1 - \alpha) v_0 \le (n+1)\left(\frac{1}{\kappa} + \kappa\right) \frac{5 c_3 v_0^3}{4 r v_{0,0} (v_{0,0} - v_0)}.$$

---

### 3. Missing Positive Tolerance Lower Bound in `TPTFM` Exact Complexity (Method `(2.14)`, Corollary 2)

- **Location in `arXiv:2412.14934v1`**: Section 2 (Method `(2.14)`, Steps a and c, `main.tex:431, 442`) and Section 7 (Corollary 2, `main.tex:1527–1538`).
- **Note**: In `TPTFM` (Method `(2.14)`), Step a) chooses the predictor acceptance threshold $\beta_k \in [0, \beta)$ with $\beta = \frac{r}{2 + r}$, and Step c) performs an approximate minimization of $f_k(\alpha) = F(u_k + \alpha \Delta_k, w_k)$ without requiring an exact damped-Newton step or bounded corrector count per predictor step. Corollary 2 (`main.tex:1527–1538`) claims the $O\!\left(\sqrt{n}\ln\frac{(\langle s_0, x_0\rangle + \sigma_0)^2}{x^*_{\min} s^*_{\min} \sigma_0}\right)$ iteration complexity bound for all three methods `TPTFM`, `ACPTFM`, and `PTFM2`, but its proof only bounds $\gamma$ for `ACPTFM` (via Lemma 6) and `PTFM2` (via the Section 6 global rate bound), without establishing a corrector-step potential decrease when $\beta_k \to 0$. If $\beta_k = 0 \in [0, \beta)$ for all $k$ and each corrector step merely decreases $\Psi(u_k, w_k)$ strictly without reaching $\Psi = 0$, the target $w_k = w_1$ can remain strictly outside the finite-termination zone of Theorem 4 forever while infinitely many valid approximate corrector steps occur.
- **Counterexample (`Papers/arxiv_2412_14934/FiniteTermination.lean`)**: `cor_complex_tptfm_zero_tol_counterexample` constructs an explicit strictly complementary, unique-optimum standard-form LP on `Fin 1 × Fin 2` with $A = (1, 1)$, $b = 1$, $c = (0, 1)$, $x^* = (1, 0)$, $s^* = (0, 1)$, $y^* = 0$ ($\pi_* = 1$), proximity $r = 1/100$, constant tolerance sequence $\beta_k = 0 \in [0, \frac{r}{2+r})$, and strict starting point $x_0 = (1/10, 9/10)$, $s_0 = (1, 2)$, $y_0 = -1$. Predictor step $0$ hits $\Psi(z_1) = \omega_*(r) > 0$ at step length $\alpha_0 \in (0, 1/10)$ with $v_{0,1} > 9/5$, and every subsequent step $k \ge 1$ is a valid strictly decreasing approximate corrector step keeping $0 < \Psi(z_k) \le \omega_*(r)$ and $(v_{0,k}, v_k) = (v_{0,1}, v_1)$, so for every $k \in \mathbb{N}$ neither `IsFinTermZone` (for any $\beta \ge 0$) nor `RecoversOptBasis` holds.
- **Amended Formalization**: `cor_complex_tptfm` in `Papers/arxiv_2412_14934/FiniteTermination.lean` makes explicit the uniform positive lower bound $0 < \beta_{\min} \le \beta_k$ (`hβMin_pos : 0 < βMin`, `hβSeq : ∀ k, βMin ≤ βSeq k`) so corrector steps satisfy a uniform potential decrease $\Delta_\psi = \omega\!\left(\beta_{\min} / \sqrt{1 + c_+(r) / c_-(r)}\right) > 0$ and the exact finite-termination complexity bound holds (matching Corollary 2 in $\sqrt{n} \ln(\dots)$ for fixed $r$ and $\beta_{\min}$). Meanwhile, `cor_complex_acptfm` and `cor_complex_ptfm2` hold with no extra hypothesis because `ACPTFM` and `PTFM2` fix $\beta = \frac{r}{2+r} > 0$.

## Source & Attribution

- **Title**: *Local and Global Convergence of Greedy Parabolic Target-Following Methods for Linear Programming*
- **Author(s)**: Yurii Nesterov
- **Copyright**: Copyright © 2024 Yurii Nesterov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14934 (`arXiv:2412.14934v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Assumptions

- **Axioms**: All definitions, lemmas, theorems, corollaries, and counterexamples in `Papers.arxiv_2412_14934` (`Papers/arxiv_2412_14934.lean` and `Papers/arxiv_2412_14934/*.lean`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external theorem axioms.
- **Canonical Upstream Foundations**: The formalization builds directly on `PaperLib.Optimization.LinearProgramming.StandardForm`, `PaperLib.Optimization.InteriorPoint.StandardFormQP`, and `PaperLib.Optimization.Conic.SelfConcordant`, together with `Mathlib`.
- **Statement Discrepancies (`## Formalization Notes`)**: As detailed in `## Formalization Notes`, three statements in `arXiv:2412.14934v1` admit explicit counterexamples under the standing hypotheses and are formalized in sharp amended form alongside compiling counterexamples:
  1. Section 3: replacing entrywise max-abs norm `basisKappaInf A` by the Euclidean operator norm `basisKappaOp A` in Theorem 1 / `(3.9)` and downstream local bounds (`theorem1_entrywise_counterexample` in `LocalBounds.lean`).
  2. Section 6: retaining the proximity parameter $r \in (0, 1)$ in the denominator of the second inequality of `(6.5)` (`eq_rate3_second_bound_counterexample` and `ptfm2_local_cubic_decay_kappa` in `PTFM2.lean`).
  3. Sections 2 & 7 (Method `(2.14)`, Corollary 2): assuming a uniform positive tolerance lower bound `0 < βMin ≤ βSeq k` for `TPTFM` in `cor_complex_tptfm` (with `Δψ` depending on `βMin`), since `βSeq k = 0 ∈ [0, r / (2 + r))` allows infinitely many approximate corrector steps without finite termination (`cor_complex_tptfm_zero_tol_counterexample` in `FiniteTermination.lean`); `cor_complex_acptfm` and `cor_complex_ptfm2` use constant `β = r / (2 + r) > 0`.
- **Non-Theorem Numerical Section**: Section 8 describes random test-problem generation, experimental summary tables, and an empirical iteration forecast formula; these empirical tables and heuristic fit are outside theorem-proving scope.

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2412_14934` and are re-exported from `Papers/arxiv_2412_14934.lean`.

| Module | Paper Sections / Results | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_14934/ParabolicTarget.lean` | Sections 1–2, 4–5 (`(2.4)`, `(2.7)`, `(2.9)`, `(2.11)`–`(2.12)`, `(5.14)`) | `IsStrictPrimalDualFeasible`, `IsParabolicTarget`, `targetRho`, `targetMuStar`, `funcProxPsi`, `proxDelta`, `IsUTD`, `existsUnique_isUTD`, `targetMuStar_greedy_decay`, `r_le_vecNorm_div_of_neg_sum_log_eq` |
| `Papers/arxiv_2412_14934/LocalBounds.lean` | Section 3 (Assumption 1, Lemma 1, Corollary 1, Theorem 1 / `(3.9)`, Lemma 2, Lemma 3, `(3.16)`) | `IsNonDegenerateOpt`, `basisKappaInf`, `basisKappaOp`, `duality_gap_partition`, `utd_local_bounds`, `utd_norm_x_le`, `utd_norm_s_le`, `utd_hadamard_le`, `theorem1_entrywise_counterexample` |
| `Papers/arxiv_2412_14934/CorrectorStep.lean` | Section 2 & predictor–corrector step existence (Methods `(2.14)`, `(5.1)`, `(6.1)`) | `funcProxPsi_le_nesterovOmegaStar_of_chiZero_lt`, `isSelfConcordant1DOn_barrierF_along_corrector`, `exists_correctorStep`, `exists_predictorStep_on_ray` |
| `Papers/arxiv_2412_14934/BasisIndicators.lean` | Section 7 (optimal basis, candidate recovery, Theorem 4 & Theorem 5 helpers) | `IsUniqueStrictCompOpt`, `optBasis`, `IsTrialBasis`, `basisCandX`, `basisCandY`, `basisCandS`, `basisSigma`, `cholesky_candX_eq`, `cholesky_candY_eq`, `card_sq_le_sum_mul_sum_inv`, `card_cube_le_sum_sq_mul_sum_inv_sq` |
| `Papers/arxiv_2412_14934/TPTFM.lean` | Sections 2, 4 (Method `(2.14)`, Theorem 2 / `(4.12)`, `(5.14)`) | `analyticCenter_xs_eq`, `tptfmPredRhs`, `tptfm_local_quad_decay`, `tptfm_local_quad_decay_central`, `tptfmGamma`, `tptfm_global_decay`, `IsTPTFMStep`, `IsTPTFMSeq`, `exists_tptfmStep` |
| `Papers/arxiv_2412_14934/ACPTFM.lean` | Section 5 (Method `(5.1)`, Lemma 4, Theorem 3, Lemma 5, Lemma 6) | `acptfmPredRhs`, `acptfm_half_r_le`, `acptfm_local_quad_decay`, `acptfm_scaled_energy_le`, `acptfmGamma`, `acptfm_alpha_ge_of_ag`, `acptfm_global_decay`, `IsACPTFMSeq`, `exists_acptfmStep`, `IsACPTFMSeq.local_quad_decay` |
| `Papers/arxiv_2412_14934/PTFM2.lean` | Section 6 local (`(6.2)`–`(6.5)`) | `ptfm2SecondRhs`, `utd2_affine_eq`, `ptfm2_half_r_le`, `ptfm2_one_sub_alpha_le`, `ptfm2_local_cubic_decay`, `ptfm2_local_cubic_decay_kappa`, `eq_rate3_second_bound_counterexample` |
| `Papers/arxiv_2412_14934/PTFM2Global.lean` | Section 6 global (Method `(6.1)`, Lemma 7, `(6.6)`–`(6.7)`, global rate) | `ptfm2_hat_scaled_energy_le`, `ptfm2Gamma`, `ptfm2_global_decay`, `IsPTFM2Step`, `IsPTFM2Seq`, `exists_ptfm2Step`, `IsPTFM2Seq.local_cubic_decay` |
| `Papers/arxiv_2412_14934/FiniteTermination.lean` | Sections 4, 7 (Theorem 2, Theorem 4, Corollary 2, Theorem 5) | `primalIndicator`, `dualIndicator`, `primalDualIndicator`, `finite_termination_of_indicator`, `awake_conditions`, `exists_finite_termination_of_decayPCSeq`, `cor_complex_tptfm`, `cor_complex_acptfm`, `cor_complex_ptfm2`, `exists_finite_termination_witness_fin1_fin2`, `cor_complex_tptfm_zero_tol_counterexample` |
| `Papers/arxiv_2412_14934.lean` | Umbrella export | Publicly re-exports all nine modules above |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2412_14934
lake exe axioms --module Papers.arxiv_2412_14934
```
