# A Comparative Study of Three Mathematical Approaches Applied to the Reversal of AMR

Lean 4 formalization of **Sebastian Builes, Jhoana P Romero-Leiton, and Leon A. Valencia**, *"A comparative study of three mathematical approaches applied to the reversal of AMR"*, `arXiv:2411.05235v1` (https://arxiv.org/abs/2411.05235).

## Formalization Notes

The notes below record mathematical statement and proof-display discrepancies encountered while formalizing **Sebastian Builes, Jhoana P Romero-Leiton, and Leon A. Valencia**, *"A comparative study of three mathematical approaches applied to the reversal of AMR"*, `arXiv:2411.05235v1` (`main.tex`), together with the corresponding compiling counterexamples and proved repairs in `namespace Papers.arxiv_2411_05235`.

---

### 1. Sign Reversal in the Printed Formula for $\xi_s$ (Section 3.3, Theorem 3.8, `main.tex:365-380`)

- **Compiled location**: Section 3.3, Theorem 3.8 (, `main.tex:365-380`, unnumbered display at `main.tex:377`).
- **Statement in `arXiv:2411.05235v1`**: For $\mathcal{K}_0^s > 1$, Theorem 3.8 asserts $\xi_s \in (0, N)$ and prints
  $$\xi_s^{\mathrm{printed}} = \frac{\sigma^2 N - \beta - \sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}}{\sigma^2 + \epsilon\beta + \epsilon\sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}}.$$
- **Note**: In the proof (`main.tex:388-390`), $\xi_s \in (0, N)$ is defined as the unique solution of $\varphi(\xi_s) = \eta$, where $\varphi(R) = \frac{N - R}{1 + \epsilon R}$ and $\eta \in (0, N)$ is the root of $f(u) = \beta u - (\gamma + \mu) - \frac{1}{2}\sigma^2 u^2 = 0$. The root of $f$ in $(0, N)$ is the smaller quadratic root $\eta_- = \frac{\beta - \sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}}{\sigma^2}$. Solving $\frac{N - \xi_s}{1 + \epsilon \xi_s} = \eta_-$ gives $\xi_s = \frac{N - \eta_-}{1 + \epsilon \eta_-}$, which flips the sign in front of $\sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}$ to $+$ in the numerator and $-$ in the denominator:
  $$\xi_s = \frac{\sigma^2 N - \beta + \sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}}{\sigma^2 + \epsilon\beta - \epsilon\sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}}.$$
  In contrast, the printed expression substitutes the larger root $\eta_+ = \frac{\beta + \sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}}{\sigma^2} > N$, which yields $\xi_s^{\mathrm{printed}} < 0 \notin (0, N)$ for *every* positive biological parameter tuple satisfying $\mathcal{K}_0^s > 1$.
- **Compiling counterexample & repair**:
  - `stochPersistenceLevelPrinted_neg` (`Papers/arxiv_2411_05235/Errata.lean`): proves universally that for all $N > 0$, $\mu > 0$, $\gamma \ge 0$, $\epsilon \ge 0$, $\sigma > 0$ with $\mathcal{K}_0^s > 1$, one has `stochPersistenceLevelPrinted N μ γ β ε σ < 0` and `stochPersistenceLevelPrinted N μ γ β ε σ ∉ Ioo 0 N`.
  - `stochPersistenceLevel_erratum_table1` (`Papers/arxiv_2411_05235/Errata.lean`): instantiates this on the paper's Table 1 / Fig. 5 persistence parameters ($N = 10^6$, $\mu = 0.1$, $\gamma = 0$, $\beta = 5 \times 10^{-7}$, $\epsilon = 10^{-6}$, $\sigma = 10^{-7}$), where `stochPersistenceLevelPrinted < 0` while `stochPersistenceLevel ∈ Ioo 0 N`.
  - `stochPersistenceLevel_mem_Ioo` (`Model.lean`), `stochPhi_stochPersistenceLevel`, and `stoch_persistence` (`StochasticPersistence.lean`): prove $\xi_s \in (0, N)$, $L_s(\ln)(\xi_s) = 0$, $\limsup_{t \to \infty} R_t \ge \xi_s$, $\liminf_{t \to \infty} R_t \le \xi_s$, and recurrent exact visits $R_t = \xi_s$ almost surely.

---

### 2. Positive Invariance of $(0, \mathcal{K}_0^f)$ in the Fractional Model (Section 3.4, Theorem 3.10, `main.tex:439-505`)

- **Compiled location**: Section 3.4, Theorem 3.10 (`main.tex:439-505`, specifically the statement at `main.tex:439-441` and upper-bound step at `main.tex:489-490`).
- **Statement in `arXiv:2411.05235v1`**: Theorem 3.10 states without restriction on $\epsilon \ge 0$ that for any $R_0 \in (0, \mathcal{K}_0^f)$, there exists a unique global solution of `\eqref{model-fra}` invariant in $(0, \mathcal{K}_0^f)$. Line 490 bounds $\beta \frac{R(t)}{1 + \epsilon R(t)}(N - R(t)) \le \beta N$ by implicitly using $\frac{R}{1 + \epsilon R} \le 1$.
- **Note**: When $\mathcal{K}_0^f > 1$ and $\epsilon \ge 0$ is small (such as $\epsilon = 1/N = 10^{-6}$ in Table 1, `main.tex:595`), the fractional endemic equilibrium $\xi_f = \frac{\beta N - \gamma - \mu}{\beta + \epsilon(\gamma + \mu)} \in (0, N)$ satisfies $\mathcal{K}_0^f < \xi_f$ (precisely when $\epsilon < \frac{\beta N - \gamma - \mu}{\beta N} - \frac{\beta}{\gamma + \mu}$, the threshold later introduced by the authors in Theorem 3.13 at `main.tex:543`). At $R = \mathcal{K}_0^f < \xi_f$, the drift $b(\mathcal{K}_0^f) > 0$ points strictly out of $(0, \mathcal{K}_0^f)$, and every global Caputo trajectory starting at $R_0 \in (0, \mathcal{K}_0^f)$ converges to $\xi_f > \mathcal{K}_0^f$, exiting $(0, \mathcal{K}_0^f)$ in finite time. (Similarly, the intermediate step at `main.tex:460` bounds $\beta \frac{R - 1}{1 + \epsilon R}(N - R)$ by $\beta(N - R) + \beta$, which holds for $\epsilon \ge 1$.)
- **Compiling counterexample & repair**:
  - `not_frac_invariance_fracThreshold_table1` (`Papers/arxiv_2411_05235/Errata.lean`): on the paper's Table 1 / Fig. 2(c) & Fig. 4(b) persistence parameters ($N = 10^6$, $\mu = 0.1$, $\gamma = 0.2$, $\beta = 5 \times 10^{-7}$, $\epsilon = 10^{-6}$, $\alpha = 0.7$, $R_0 = 1$), proves $\mathcal{K}_0^f = 5/3$, $\xi_f = 250{,}000$, $R_0 \in (0, \mathcal{K}_0^f)$, that no Caputo solution stays in $(0, \mathcal{K}_0^f)$, and that the unique global $(0, N)$ trajectory satisfies $R(t) > \mathcal{K}_0^f$ for some $t \ge 0$ while converging to $\xi_f$.
  - `frac_invariance_Ioo_N` (`Fractional.lean`): proves unconditional global existence, uniqueness, and positive invariance on the biological state space $(0, N)$ for all $\epsilon \ge 0$ (matching the discussion in `main.tex:484, 704`).
  - `frac_invariance_fracThreshold` and `frac_invariance_fracThreshold_iff` (`Fractional.lean`): prove that $(0, \mathcal{K}_0^f)$ is positively invariant if and only if $\xi_f \le \mathcal{K}_0^f$ (equivalently $\frac{\beta N - \gamma - \mu}{\beta N} - \frac{\beta}{\gamma + \mu} \le \epsilon$), and `frac_mittagLeffler_upper_bound` proves the Mittag-Leffler comparison bound of `main.tex:496` whenever $\epsilon \ge 1$ or $N(1 - \epsilon)^2 \le 4$.

---

### 3. Intermediate Algebraic Proof Displays (`main.tex:202`, `main.tex:329-339`, and `main.tex:531-536`)

The following intermediate proof displays contain minor algebraic omissions that do not alter the truth or hypotheses of the enclosing theorem statements (Theorems 3.2, 3.4, 3.7, and 3.12):

1. **Omitted $(N - R)$ denominator in the proof of Theorem 3.2 (`main.tex:202`)**: Factoring $R$ from the first factor of `main.tex:201` into $-\frac{N^2}{R^2}\frac{\xi_d - R}{(N - \xi_d)(N - R)}$ drops the positive denominator factor $(N - R)$. On `(0, N)`, $N - R > 0$, so $L_d V(R) < 0$ for $R \neq \xi_d$ (`main.tex:204`) remains valid. Formalized via the exact identity `detLyapunovOp_detEndemicLyapunov`, the strict negativity lemma `detLyapunovOp_detEndemicLyapunov_neg` (`Deterministic.lean`), and the numerical discrepancy witnesses `detLyapunovOp_detEndemicLyapunov_ne_omitted_factor` (`Deterministic.lean`) and `detLyapunovOp_detEndemicLyapunov_ne_omitted_factor_table1` (`Errata.lean`).
2. **Omitted $\epsilon$ in $\varphi(R)$ in the proof of Theorem 3.7 (`main.tex:329, 338-339`)**: The proof of Theorem 3.7 writes $\varphi(R) := \frac{N - R}{1 + R}$ (missing $\epsilon$ in the denominator), whereas the SDE `\eqref{model-stoc}` and the proof of Theorem 3.8 (`main.tex:384-387`) have $\varphi(R) := \frac{N - R}{1 + \epsilon R}$. Since $0 < \frac{N - R}{1 + \epsilon R} < N$ holds for all $\epsilon \ge 0$ and $R \in (0, N)$, the monotonicity bound $f(\varphi(R)) \le f(N)$ for $\sigma^2 N \le \beta$ and Theorem 3.7 (`stoch_extinction` in `StochasticExtinction.lean`) hold unchanged with `stochPhi N ε R = (N - R) / (1 + ε * R)`.
3. **Missing factor of $R$ in the quadratic Caputo Lyapunov display in Theorem 3.12 (`main.tex:531-536`)**: For $V(R) = R^2 / 2$, $V'(R) = R$, so Vargas-De-León's quadratic Caputo inequality gives $L_f V(R(t)) \le R(t)\,{}^{C}D_{0^+}^\alpha R(t) = -R(t)^2 \frac{\beta + \epsilon(\gamma + \mu)}{1 + \epsilon R(t)}(\lvert \xi_f \rvert + R(t)) \le 0$ rather than $L_f V(R) \le {}^{C}D_{0^+}^\alpha R$. Both the quadratic inequality (`fracLyapunovOp_sq_div_two_le`) and the linear identity (`fracLyapunovOp_linear_eq`), as well as Theorem 3.12 (`frac_extinction`, `frac_extinction_Ioo_N`), are proved in `Fractional.lean`.

## Source & Attribution

- **Title**: *A comparative study of three mathematical approaches applied to the reversal of AMR*
- **Author(s)**: Sebastian Builes, Jhoana P Romero-Leiton, Leon A. Valencia
- **Copyright**: Copyright © 2024 Sebastian Builes, Jhoana P Romero-Leiton, Leon A. Valencia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05235 (`arXiv:2411.05235v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, reproduction thresholds, Lyapunov operators, Appendix A.1 equilibrium and stability definitions, and all thirteen Section 3 theorems (deterministic ODE theorems in Section 3.2, stochastic SDE invariance/stability/extinction/persistence/stationary-distribution theorems in Section 3.3, and Caputo fractional FDE theorems in Section 3.4) in `arXiv:2411.05235v1` are formalized inside `namespace Papers.arxiv_2411_05235` and exported via `Papers/arxiv_2411_05235.lean`:

- **Section 4 (`main.tex:572-697`, Numerical experiments)**: Contains empirical trajectory and histogram plots for *Escherichia coli* exposed to colistin with no additional theorem statements; the concrete Table 1 parameter values (`main.tex:591-598`) are formalized as joint non-vacuity witnesses in `Papers/arxiv_2411_05235/Errata.lean`.
- **Statement & proof-display discrepancies**: Documented with compiling genuine-carrier counterexamples and adjusted formulations in `## Formalization Notes` and `Papers/arxiv_2411_05235/Errata.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_05235/Model.lean` | Coupled `(S, R)` drifts, reduced drift `amrDrift`, volatility `amrVolatility`, thresholds $\mathcal{K}_0^d, \mathcal{K}_0^s, \mathcal{K}_0^f$, Lyapunov operators $L_d, L_s, L_f$, equilibria $\xi_d, \xi_f$, persistence levels `stochPersistenceLevel` / `stochPersistenceLevelPrinted`, and Appendix A.1 ODE/SDE/Caputo equilibrium and stability definitions |
| `Papers/arxiv_2411_05235/Deterministic.lean` | Constant-population reduction (`SolvesCoupledAMR` $\leftrightarrow$ `SolvesODE`), barrier Lyapunov function $V(R) = R^{-1} + (N - R)^{-1}$, `(0, N)` invariance, logarithmic extinction bound, Volterra–logarithmic endemic Lyapunov function, persistence, and equilibrium asymptotic stability |
| `Papers/arxiv_2411_05235/StochasticInvariance.lean` | Closed-form Lamperti diffeomorphism `amrLamperti`, reduced drift `amrReducedDrift`, global `(0, N)` SDE existence, invariance, and pathwise uniqueness (`stoch_invariance`), and asymptotic stability in probability of `R = 0` (`stoch_stable_in_prob`, `stoch_asymptotic_stability`) |
| `Papers/arxiv_2411_05235/StochasticExtinction.lean` | Saturation ratio `stochPhi`, quadratic generator profile `stochLogQuadratic`, pathwise logarithmic Itô decomposition (`stoch_log_ito`), martingale strong-law limit (`stoch_log_ito_martingale_div_tendsto_zero`), and subthreshold almost-sure extinction (`stoch_extinction`) |
| `Papers/arxiv_2411_05235/StochasticPersistence.lean` | Root and monotonicity analysis of $L_s(\ln R)$ (`stochLyapunovOp_log_case_lt`, `stochLyapunovOp_log_case_ge`), oscillation bounds $\limsup R_t \ge \xi_s$ and $\liminf R_t \le \xi_s$, almost-sure recurrent visits $R_t = \xi_s$ (`stoch_persistence`), and total-variation ergodic stationary distribution (`stoch_stationary_distribution`) |
| `Papers/arxiv_2411_05235/Fractional.lean` | Convex Caputo Lyapunov inequalities (`fracPositivityLyapunov`, `fracEndemicLyapunov`), unconditional `(0, N)` invariance (`frac_invariance_Ioo_N`), sharp `(0, K_0^f)` invariance (`frac_invariance_fracThreshold_iff`), Mittag-Leffler upper comparison, Caputo extinction, persistence, and asymptotic stability |
| `Papers/arxiv_2411_05235/Errata.lean` | Universal and Table-1 counterexamples for compiled discrepancies (`stochPersistenceLevelPrinted_neg`, `not_frac_invariance_fracThreshold_table1`, `detLyapunovOp_detEndemicLyapunov_ne_omitted_factor_table1`) and joint Table 1 non-vacuity witnesses (`table1_extinction_joint_witness`, `table1_persistence_joint_witness`, `frac_persistence_fracThreshold_joint_witness`) |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Mathematical Item | Lean Declaration(s) (`Papers.arxiv_2411_05235`) |
|:--- |:--- |:--- |
| §2 `\eqref{model-gen}` (`85-98`) | Coupled `(S, R)` system and $S + R = N$ reduction to `\eqref{model-det}` | `amrSensitiveDrift`, `amrResistantDrift`, `amrDrift`, `SolvesCoupledAMR`, `solvesCoupledAMR_iff_solvesODE` |
| §2 `\eqref{model-stoc}`, `\eqref{model-fra}` (`105-118`) | Stochastic dispersion and Caputo fractional model | `amrVolatility`, `ExistsSDESolutionOn`, `ODE.SolvesCaputoIVP` |
| §3.1 Table 2 (`131-143`) | Thresholds $\mathcal{K}_0^d, \mathcal{K}_0^s, \mathcal{K}_0^f$ and operators $L_d, L_s, L_f$ | `detThreshold`, `stochThreshold`, `fracThreshold`, `detLyapunovOp`, `stochLyapunovOp`, `fracLyapunovOp` |
| §3.2 `\eqref{eq-det}` (`151-153`), Thm. 3.1 (`158-179`) | Deterministic equilibria $0, \xi_d$ and `(0, N)` invariance | `detEndemicEquilibrium`, `isODEEquilibrium_amrDrift_iff`, `detBarrierLyapunov`, `det_invariance` |
| §3.2 Thm. 3.2 (`187-206`) | Deterministic asymptotic stability of `0` ($\mathcal{K}_0^d < 1$) and $\xi_d$ ($\mathcal{K}_0^d > 1$) | `det_asymptotic_stability_zero_Ioo`, `det_asymptotic_stability_zero`, `det_asymptotic_stability_endemic` |
| §3.2 Thm. 3.3 (`211-242`) | Deterministic extinction ($\mathcal{K}_0^d < 1 \Rightarrow \lim_{t\to\infty} R(t) = 0$) | `log_eq_add_integral_detLyapunovOp`, `limsup_log_div_lt_zero`, `det_extinction` |
| §3.2 Thm. 3.4 (`246-264`) | Deterministic persistence ($\mathcal{K}_0^d > 1 \Rightarrow \lim_{t\to\infty} R(t) = \xi_d$) | `detEndemicLyapunov`, `detLyapunovOp_detEndemicLyapunov_neg`, `det_persistence` |
| §3.3 (`277`), Thm. 3.5 (`289-296`) | Unique SDE equilibrium `0` and `(0, N)` global invariance & uniqueness | `isSDEEquilibrium_amrDrift_iff`, `stoch_invariance` |
| §3.3 Thm. 3.6 (`304-311`) | Asymptotic stability in probability of `R = 0` ($\mathcal{K}_0^s < 1$) | `stoch_stable_in_prob`, `stoch_asymptotic_stability` |
| §3.3 Thm. 3.7 (`319-353`) | Stochastic extinction ($\mathcal{K}_0^s < 1$, $\sigma^2 N \le \beta \Rightarrow \mathbb{P}(\lim R_t = 0) = 1$) | `stoch_log_ito`, `stochLogQuadratic_le_at_N`, `stoch_extinction` |
| §3.3 Thm. 3.8 (`365-408`) | Stochastic persistence & recurrent visits to $\xi_s \in (0, N)$ ($\mathcal{K}_0^s > 1$) | `stochPersistenceLevel`, `stoch_persistence_visits_level`, `stoch_persistence` |
| §3.3 Thm. 3.9 (`421-430`) | Unique stationary distribution $\mu_\infty$ on `(0, N)` ($\mathcal{K}_0^s > 1$) | `stoch_stationary_distribution` |
| §3.4 `\eqref{eq-fra}` (`435-437`), Thm. 3.10 (`439-505`) | Fractional equilibria $0, \xi_f$, `(0, N)` invariance, and sharp `(0, \mathcal{K}_0^f)` invariance | `fracEndemicEquilibrium`, `isCaputoEquilibrium_amrDrift_iff`, `frac_invariance_Ioo_N`, `frac_invariance_fracThreshold`, `frac_invariance_fracThreshold_iff` |
| §3.4 Thm. 3.11 (`507-515`) | Caputo asymptotic stability of `0` ($\mathcal{K}_0^f < 1$) and $\xi_f$ ($\mathcal{K}_0^f > 1$) | `frac_asymptotic_stability_zero`, `frac_asymptotic_stability_zero_nhds`, `frac_asymptotic_stability_endemic` |
| §3.4 Thm. 3.12 (`517-541`) | Caputo extinction ($\mathcal{K}_0^f < 1 \Rightarrow \lim_{t\to\infty} R(t) = 0$) | `fracLyapunovOp_sq_div_two_le`, `frac_extinction`, `frac_extinction_Ioo_N` |
| §3.4 Thm. 3.13 (`542-567`) | Caputo persistence ($\mathcal{K}_0^f > 1 \Rightarrow \lim_{t\to\infty} R(t) = \xi_f$) | `fracEndemicLyapunov`, `fracLyapunovOp_fracEndemicLyapunov_le`, `frac_persistence`, `frac_persistence_Ioo_N` |
| Appendix A.1 (`827-891`) | Equilibrium, stability, asymptotic stability, and global asymptotic stability definitions | `IsODEEquilibrium`, `IsODEStable`, `IsODEAsymptoticallyStable`, `IsODEGloballyAsymptoticallyStable`, `IsSDEEquilibrium`, `IsSDEStableInProb`, `IsSDEAsymptoticallyStableInProb`, `IsSDEGloballyAsymptoticallyStableInProb`, `IsCaputoEquilibrium`, `IsCaputoStable`, `IsCaputoAsymptoticallyStable`, `IsCaputoGloballyAsymptoticallyStable` |
