# Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor Tucker Decomposition

Lean 4 formalization of the mathematical definitions, optimization subproblems, proximal alternating minimization algorithms, convergence theorem, and automatically adaptive weight (AAW) extensions in *Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor Tucker Decomposition* (`arXiv:2403.18320`).

## Formalization Notes

The notes below record two mathematical discrepancies in the compiled preprint *Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor Tucker Decomposition* (`arXiv:2403.18320`, `Efficient_Online_Prediction_for_High-Dimensional_Time_Series_via_Joint_Tensor_Tucker_Decomposition.tex`), together with compiling counterexamples and exact amended statements in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Rectangular Stiefel Subproblem Simplification (Section 3.1, eq. (13), lines 306–308)

- **Compiled statement**: In updating the $m$-th factor matrix $U_m \in \mathbb{U}^{I_m \times R_m} = \{U \in \mathbb{C}^{I_m \times R_m} \mid U^H U = I_{R_m}\}$ (with $I_m > R_m$), the preprint equates the proximal subproblem
  $$\arg\min_{U \in \mathbb{U}^{I_m \times R_m}} \varphi \sum_{t=1}^{T_0} \|\mathcal{G}_{t,k}^{(0)} - \mathcal{H}_t \times_m U^H\|_F^2 + \frac{\lambda}{2}\|U - U_{m,k}^{(0)}\|_F^2$$
  with the trace maximization problem
  $$\arg\max_{U \in \mathbb{U}^{I_m \times R_m}} \mathrm{Re}\,\mathrm{tr}\!\left(U^H \left(\sum_{t=1}^{T_0} (\mathcal{H}_t)_{(m)} (\mathcal{G}_{t,k}^{(0)})_{(m)}^H + \frac{\lambda}{2\varphi} U_{m,k}^{(0)}\right)\right).$$
- **Note**: Expanding $\|\mathcal{G}_t - U^H (\mathcal{H}_t)_{(m)}\|_F^2 = \|\mathcal{G}_t\|_F^2 - 2\,\mathrm{Re}\,\mathrm{tr}(U^H (\mathcal{H}_t)_{(m)} \mathcal{G}_t^H) + \|U^H (\mathcal{H}_t)_{(m)}\|_F^2$ leaves the quadratic term $\varphi \sum_{t=1}^{T_0} \|U^H (\mathcal{H}_t)_{(m)}\|_F^2$. When $I_m = R_m$, every $U \in \mathbb{U}^{I_m \times R_m}$ is square unitary ($U U^H = I_{I_m}$), so $\|U^H (\mathcal{H}_t)_{(m)}\|_F^2 = \|(\mathcal{H}_t)_{(m)}\|_F^2$ is constant and the equivalence holds. When $I_m > R_m$, $U U^H$ is an orthogonal projector of rank $R_m < I_m$, so $\|U^H (\mathcal{H}_t)_{(m)}\|_F^2$ depends on $U$ and the thin-SVD trace maximizer need not minimize the proximal subproblem.
- **Formal counterexample and repair**:
  - `Papers.arxiv_2403_18320.erratum_update_u_rectangular_counterexample` (`Subproblems.lean`): constructs $M = 1$, $I_1 = 2 > R_1 = 1$, $T_0 = 1$, $\varphi = 1$, $\lambda = 1/2$, $\mathcal{X}_0 = [0, 1]^T$, $\mathcal{G}_0 = 0$, and $U_k = [0, 1]^T$, showing that the thin-SVD trace maximizer $U_{\mathrm{svd}} = [0, 1]^T$ yields proximal objective $1$, whereas $U_{\mathrm{opt}} = [1, 0]^T \in \mathbb{U}^{2 \times 1}$ yields $1/2 < 1$.
  - `Papers.arxiv_2403_18320.update_u_square_case_optimal` (`Subproblems.lean`): proves exact equivalence and thin-SVD global optimality when $I_m = R_m$.
  - `Papers.arxiv_2403_18320.exists_exact_update_u_minimizer` (`Subproblems.lean`): proves existence of an exact global minimizer on the compact Stiefel set $\mathbb{U}^{I_m \times R_m}$ for all $R_m \le I_m$, which is used in `stageOneStep` (`Algorithms.lean`) to guarantee the sufficient-decrease chain for Theorem 1 (`Convergence.lean`).

### 2. Omitted Future Autoregressive Coupling in the $\mathcal{G}_t$-Subproblem (Section 3.1, eqs. (17)–(19), lines 323–340)

- **Compiled statement**: For the sequential core-tensor update at index $t$, the preprint writes the closed-form solution to eq. (17) as
  $$\mathcal{G}_{t,k+1}^{(0)} = \frac{1}{\varphi + \frac{\lambda}{2}}\left[\varphi \mathcal{X}_t \prod_{m=1}^M \times_m (U_{m,k+1}^{(0)})^H + \frac{\lambda}{2}\mathcal{G}_{t,k}^{(0)}\right] \quad (t \le p)$$
  and
  $$\mathcal{G}_{t,k+1}^{(0)} = \frac{1}{1 + \varphi + \frac{\lambda}{2}}\left[f_{\mathscr{P}_{k+1}^{(0)}}(\mathscr{G}_{[t-1],k+1}^{(0)}) + \varphi \mathcal{X}_t \prod_{m=1}^M \times_m (U_{m,k+1}^{(0)})^H + \frac{\lambda}{2}\mathcal{G}_{t,k}^{(0)}\right] \quad (t > p),$$
  with the analogous expressions in Section 4 (line 632) for TOPA-AAW.
- **Note**: In the objective $F_{T_0}$, the autoregressive sum $\sum_{s=p+1}^{T_0} \|\mathcal{G}_s - \sum_{i=1}^p \alpha_i \mathcal{G}_{s-i}\|_F^2$ depends on $\mathcal{G}_t$ not only through the $s = t$ residual (when $t > p$), but also as a lagged regressor $\mathcal{G}_{s - (s-t)}$ in every future residual $s \in \{\max(p+1, t+1), \dots, \min(T_0, t+p)\}$. Setting the gradient with respect to $\mathcal{G}_t$ to zero therefore adds $\sum_{s} |\alpha_{s-t}|^2$ to the scalar denominator and $\sum_{s} \overline{\alpha_{s-t}}(\mathcal{G}_s - \sum_{j \ne s-t} \alpha_j \mathcal{G}_{s-j})$ to the numerator.
- **Formal counterexample and repair**:
  - `Papers.arxiv_2403_18320.erratum_update_g_future_coupling_counterexample` (`CoreUpdates.lean`): constructs $M = 1$, $I_1 = R_1 = 1$, $T_0 = 2$, $p = 1$, $t = 0$, $\varphi = 1$, $\lambda = 2$, $\alpha_1 = 1$, $\mathcal{X} = (0, 1)$, $\mathcal{G}_{\mathrm{prev}} = (0, 1)$, and $U = I_1$, proving that the printed formula produces $\mathcal{G}_{0,\mathrm{print}} = 0$ with subproblem objective $1$, whereas the exact global minimizer is $\mathcal{G}_{0,\mathrm{exact}} = 1/3$ with subproblem objective $2/3 < 1$.
  - `Papers.arxiv_2403_18320.exactCoreTensorUpdate` and `Papers.arxiv_2403_18320.exactCoreTensorUpdate_isGlobalMin` (`CoreUpdates.lean`): formalize the exact closed-form minimizer including all future autoregressive coupling terms and prove strict global optimality for all $\varphi > 0$ and $\lambda > 0$.
  - `Papers.arxiv_2403_18320.exactCoreTensorUpdate_eq_printed_of_no_future` (`CoreUpdates.lean`): proves that the exact and printed updates coincide whenever no active future autoregressive coupling occurs from step $t$ (in particular at the final step $t = T_0 - 1$ or when the relevant lag coefficients vanish).

### 3. Minor Notational Typographical Notes

In addition to the two subproblem formulas above, the formalization uses the intended indices where the preprint contains typographical subscript/prose slips: $\mathbb{U}^{I_m \times R_m}$ (written $\mathbb{U}^{I_m \times R_M}$ in lines 266, 403, and 586), mode-$m$ unfolding $\mathcal{X}_{(m)}$ (written $\mathcal{X}_{(k)}$ in line 184), and the core-tensor update heading/range for $\mathcal{G}_{t,k+1}^{(0)}$ over $t \in [T_0]$ (written $\bm{U}_m^{(0)}$ and $[T+1]$ in lines 322, 326, and 341).

## Source & Attribution

- **Title**: *Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor Tucker Decomposition*
- **Author(s)**: Zhenting Luan, Defeng Sun, Haoning Wang, Liping Zhang
- **Copyright**: Copyright © 2024 Zhenting Luan, Defeng Sun, Haoning Wang, Liping Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18320 (`arXiv:2403.18320`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes Sections 2–4 and the analytical model properties of Section 5 (tensor operators, Tucker contraction and mode unfolding identities, AR($p$) and inverse-Tucker predictors, Stage I and Stage II objectives $F_{T_0}$ and $F_{T+1}$, closed-form subproblem updates, Algorithms 1 and 2, Table 1 per-iteration complexity counts, Theorem 1 stationarity of accumulation points on the complex Stiefel manifold product, TOPA-AAW adaptive weights and Remark 3 lower bounds, sliding-window objective $F_{T+1}^{(\mathrm{AAW})}$, modified AAW updates, $\tau / T$ complexity scaling, the Section 5.1 synthetic noisy tensor time series signal-norm identity (eq. (38)), and the Section 5.2 $\alpha = 1$ weight collapse).
- **Subproblem discrepancies**: Two closed-form subproblem equations in Section 3.1 (the rectangular trace simplification in the $U_m$-subproblem and the omission of future autoregressive coupling terms in the $\mathcal{G}_t$-subproblem) do not hold in full generality; see `## Formalization Notes` for explicit counterexamples and exact amended formulations.
- **Empirical benchmarks**: The MATLAB numerical simulations on synthetic data, QuaDRiGa wireless channel state information, USHCN climate records, and NASDAQ100 stock series in Section 5 (Tables 2–5 and Figures 2–7) are empirical runtime and NRMSE evaluations outside the formal theorem scope.

## Module Structure

- [`Papers/arxiv_2403_18320.lean`](Papers/arxiv_2403_18320/): Root umbrella module re-exporting all formalization leaves.
- [`Papers/arxiv_2403_18320/Defs.lean`](Papers/arxiv_2403_18320/Defs.lean): Order-$M$ complex tensors, Frobenius inner products and norms, mode products, mode unfoldings, Tucker contractions, Stiefel constraints, AR($p$) and Tucker predictors, Stage I / Stage II objectives, and the synthetic noisy TTS model.
- [`Papers/arxiv_2403_18320/Subproblems.lean`](Papers/arxiv_2403_18320/Subproblems.lean): AR($p$) ridge and Yule–Walker subproblem solvers, leave-one-out Tucker contractions, Procrustes surrogate matrix, square-case thin-SVD equivalence, compact existence of Stiefel minimizers, and the rectangular $U_m$-subproblem counterexample.
- [`Papers/arxiv_2403_18320/CoreUpdates.lean`](Papers/arxiv_2403_18320/CoreUpdates.lean): Exact $\mathcal{G}_t$-subproblem closed-form solution with future autoregressive coupling, strict global optimality, agreement with the printed formula when future coupling vanishes, and the future-coupling counterexample.
- [`Papers/arxiv_2403_18320/Algorithms.lean`](Papers/arxiv_2403_18320/Algorithms.lean): Stage I (`stageOneStep`) and Stage II (`stageTwoStep`) proximal alternating minimization steps, one-sweep sufficient decrease, online core initialization optimality, multilinear Tucker rank, and Table 1 operation count identities.
- [`Papers/arxiv_2403_18320/Gradients.lean`](Papers/arxiv_2403_18320/Gradients.lean): Partial gradients of $F_{T_0}$ with respect to $\bm{\alpha}$, $\mathscr{G}_{[T_0]}$, and $U_m$, Fréchet differentiability, joint gradient continuity, and block proximal subproblem objectives.
- [`Papers/arxiv_2403_18320/Convergence.lean`](Papers/arxiv_2403_18320/Convergence.lean): Complete proof of Theorem 1 (`theorem_1_convergence`) establishing telescoping descent, core tensor norm bounds, square-summability and vanishing of consecutive increments, accumulation point existence, and first-order stationarity (including complex Stiefel normal-cone inclusion), together with an intended-domain joint non-vacuity witness (`theorem_1_convergence_nonvacuity`).
- [`Papers/arxiv_2403_18320/AdaptiveWeights.lean`](Papers/arxiv_2403_18320/AdaptiveWeights.lean): TOPA-AAW relative Tucker residual error, adaptive weights and Remark 3 positive lower bounds, strict temporal monotonicity, historical weight collapse at $\alpha = 1$, sliding-window objective $F_{T+1}^{(\mathrm{AAW})}$, modified AAW update equations, and $\tau / T$ complexity scaling.

### Reusable Library Components

- [`PaperLib/Geometry/Manifold/StiefelTangentNormal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Manifold/StiefelTangentNormal.lean): Complex semi-unitary Stiefel manifold $\mathrm{St}(m, n; \mathbb{C})$, compactness, tangent space, regular normal cone, Hermitian Lagrange-multiplier characterization, smooth exponential-curve first-order optimality, outer semicontinuity, and complex thin-SVD orthogonal Procrustes projection.
- [`PaperLib/Optimization/FirstOrder/BlockProximalAlternating.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/BlockProximalAlternating.lean): Proximal alternating minimization (PAM) sufficient-decrease sequences, square-summability of step norms, shifted subsequence convergence at cluster points, and multi-block telescoping sweep inequalities.
