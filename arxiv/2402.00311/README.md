# A Tuning-Free Primal-Dual Splitting Algorithm for Large-Scale Semidefinite Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yinjun Wang, Haixiang Lan, and Yinyu Ye, *A Tuning-Free Primal-Dual
Splitting Algorithm for Large-Scale Semidefinite Programming* (`arXiv:2402.00311v1`, 2024-01-31).

## Formalization Notes

The notes below record mathematical inaccuracies and conventions clarified from the compiled LaTeX
source of Yinjun Wang, Haixiang Lan, and Yinyu Ye, *A Tuning-Free Primal-Dual Splitting Algorithm
for Large-Scale Semidefinite Programming* (`arXiv:2402.00311v1`, 2024-01-31), together with
verified counterexamples on genuine carriers in `Papers/arxiv_2402_00311/Errata.lean` (for items
1–4) and the amended statements formalized in this repository.

### 1. Missing Hypotheses in Lemma A.1 (`Appendix.tex`, lines 171–199)

- **Compiled statement**: Lemma A.1 states that for any linear mapping
  $\mathcal{A} : \mathbb{S}^{n \times n} \to \mathbb{R}^m$ and scalar $R > 0$, there exists a linear
  mapping $T : \mathbb{R}^{n \times n} \to \mathbb{R}^m$ such that
  $T T^T = R^{-1} I - \mathcal{A}\mathcal{A}^T$.
- **Why not holding as written**:
  1. Without the upper bound $R \le 1 / \lambda_{\max}(\mathcal{A}^T\mathcal{A})$ (equivalently
     $R \lVert \mathcal{A} \rVert_{\mathrm{op}}^2 \le 1$), $R^{-1} I - \mathcal{A}\mathcal{A}^T$ need
     not be positive semidefinite, whereas $T T^T \succeq 0$ for every linear operator $T$. For
     $n = 1, m = 1, A_0 = E_{00}, R = 2$, we have $R^{-1} I - \mathcal{A}\mathcal{A}^T = -\frac{1}{2} I
     \prec 0$.
  2. Even when $0 < R < 1 / \lambda_{\max}(\mathcal{A}^T\mathcal{A})$, the proof in `Appendix.tex`
     embeds an $m \times m$ square root $M \in \mathbb{R}^{m \times m}$ into
     $T \in \mathbb{R}^{m \times n^2}$, which requires $m \le n^2$ (otherwise
     $\operatorname{rank}(R^{-1} I_m - \mathcal{A}\mathcal{A}^T)$ can exceed $n^2$). For $n = 1,
     m = 2, A = (E_{00}, 0), R = 1/2$, we have $0 < R \lVert \mathcal{A} \rVert_{\mathrm{op}}^2 = 1/2 < 1$,
     yet $\operatorname{rank}(2 I_2 - \mathcal{A}\mathcal{A}^T) = 2 > 1 = n^2$.
- **Counterexample and formalization**:
  - Formalized counterexamples: `erratum_lemma1_fails_without_R_bound` and
    `erratum_lemma1_fails_without_m_le_n_sq` in `Papers/arxiv_2402_00311/Errata.lean`.
  - Amended theorems: `lemma1_euclidean` (assuming only $0 < R$ and
    $R \lVert \mathcal{A} \rVert_{\mathrm{op}}^2 \le 1$, with no $m \le n^2$ restriction) and
    `lemma1_matrix` (assuming $0 < R$, $R \lVert \mathcal{A} \rVert_{\mathrm{op}}^2 \le 1$, and
    $m \le n^2$) in `Papers/arxiv_2402_00311/DrsEquivalence.lean`.

### 2. Proximal Objective Sign `- C` and Step-Size Positivity in Algorithms 2 & 3 (`Algm_Conv.tex`, lines 98–101, 122–125, and Theorem 2.2, lines 161–164)

- **Compiled statement**:
  1. Line 100 of Algorithm 2 (B-PDR) and line 124 of Algorithm 3 (A-LV) print the primal update as
     $X^{k+1} = \operatorname{Proj}_{\mathbb{S}_+^n}(X^k - \alpha_k(\mathcal{A}^T(y^k) - C))$ with a
     minus sign before $C$, whereas Algorithm 1 (line 74) and Algorithm 5 (line 175) use $+ C$ to
     minimize $\langle C, X \rangle$ over $\{X \succeq 0 : \mathcal{A}(X) = b\}$.
  2. Lines 98 and 122 state only $\alpha_0 \beta_0 < 1 / \lambda_{\max}(\mathcal{A}^T \mathcal{A})$
     without requiring $\alpha_0 > 0$ and $\beta_0 > 0$.
- **Why not holding as written**:
  1. Using $- C$ solves $\min_{X \succeq 0, \mathcal{A}(X) = b} \langle -C, X \rangle$ rather than
     $\langle C, X \rangle$. On the feasible $2 \times 2$ SDP with $A_0 = E_{00}, b = (1), C = E_{11}$
     (whose unique KKT pair is $(E_{00}, 0)$), the $(1, 1)$ entry satisfies
     $X^k_{11} \ge k \alpha_{\min} \to +\infty$ and never converges to a KKT point.
  2. Omitting $\alpha_0 > 0, \beta_0 > 0$ permits both zero step sizes $\alpha_k = \beta_k = 0$
     (which freeze the PDHG updates at $(0, 0)$, primal infeasible when $b \ne 0$) and
     negative step sizes $\alpha_0 = 1, \beta_0 = -1$ (which satisfy
     $\alpha_0 \beta_0 = -1 < 1 / \lambda_{\max}(\mathcal{A}^T\mathcal{A})$ while keeping
     $\alpha_k > 0$ and $\beta_k < 0$ non-zero at every step and trapping the primal iterates at
     $X^k = 0$).
- **Counterexample and formalization**:
  - Formalized counterexamples: `erratum_alg2_wrong_sign_diverges`,
    `erratum_alg2_zero_stepsize_not_kkt`, and `erratum_alg2_negative_stepsize_not_kkt` in
    `Papers/arxiv_2402_00311/Errata.lean`.
  - Amended definitions and theorems: `bpdrIter`, `alvIter`, `theorem_pdhg4sdp_bpdr`,
    `theorem_pdhg4sdp_alv`, and `theorem_pdhg4sdp_balancing` in
    `Papers/arxiv_2402_00311/AdaptiveVariants.lean` use the $+ C$ primal update and require
    $0 < \alpha_0$ and $0 < \beta_0$.

### 3. Reversed Inequality Direction in Appendix A.2 (`Appendix.tex`, line 226)

- **Compiled statement**: In the proof of Theorem 2.2, line 226 writes
  $1 - \epsilon_0 \eta^k > \frac{1}{2} \iff \log(\frac{1}{2\epsilon_0}) > k \log \eta \iff k^* > k$
  where $k^* = \log(\frac{1}{2\epsilon_0}) / \log \eta$.
- **Why not holding as written**: Since $\eta \in (0, 1)$, we have $\log \eta < 0$, so dividing both sides of
  $\log(\frac{1}{2\epsilon_0}) > k \log \eta$ by $\log \eta$ reverses the inequality to $k > k^*$.
  At $\epsilon_0 = 3/4, \eta = 1/2, k = 1$, $1 - \epsilon_0 \eta^k = 5/8 > 1/2$ holds while
  $k^* = \log(2/3) / \log(1/2) < 1 = k$.
- **Counterexample and formalization**:
  - Formalized counterexample: `erratum_appendix_kstar_inequality_reversed` in
    `Papers/arxiv_2402_00311/Errata.lean`.
  - Repaired proof: `adaptive_damping_stepsize_bounds` in
    `Papers/arxiv_2402_00311/AdaptiveVariants.lean` proves the uniform upper bound
    $\prod_{k=0}^{N-1} (1 - \epsilon_0 \eta^k)^{-1} \le \exp(\sum_{k=0}^\infty \epsilon_0 \eta^k /
    (1 - \epsilon_0))$ directly via $1 - x \ge \exp(-x/(1 - \epsilon_0))$ on $[0, \epsilon_0]$,
    avoiding the reversed threshold inequality.

### 4. Extrapolation Factor and Step-Size Bounds in Algorithm 5 (`Algm_Conv.tex`, line 179, and `Appendix.tex`, lines 273–279)

- **Compiled statement**:
  1. Line 179 of Algorithm 5 prints the dual extrapolation update as
     $y^{k+1} = y^k + \beta_k (\mathcal{A}(X^k + \theta_k (X^k - X^{k-1})) - b)$ using the
     un-damped ratio $\theta_k$ rather than
     $\alpha_k / \alpha_{k-1} = 1 - \omega_k + \omega_k \theta_k$.
  2. Lines 273–279 of `Appendix.tex` claim that $\theta_{\min} \alpha_0 \le \alpha_k \le \theta_{\max}
     \alpha_0$ for all $k \ge 1$ under $\alpha_k = (1 - \omega_k + \omega_k \theta_k)\alpha_{k-1}$
     with $\theta_k \in [\theta_{\min}, \theta_{\max}]$ and $\omega_k = 2^{-k/100}$.
- **Why not holding as written**:
  1. The DRS equivalence in `Appendix.tex` line 154 ($\alpha_k / \alpha_{k-1}$) requires the
     extrapolation weight to equal $\alpha_k / \alpha_{k-1} = 1 - \omega_k + \omega_k \theta_k$; at
     $k = 1$, using $\theta_1$ instead of $1 - \omega_1 + \omega_1 \theta_1$ produces a strictly
     different $y^2$ iterate.
  2. Each step multiplies $\alpha_{k-1}$ by $1 - \omega_k + \omega_k \theta_k \in [\theta_{\min},
     \theta_{\max}]$ rather than setting $\alpha_k = \theta_k \alpha_0$. Over $k \ge 2$ steps, the
     product $\alpha_0 \prod_{i=1}^k (1 - \omega_i + \omega_i \theta_i)$ can exceed
     $\theta_{\max} \alpha_0 = 10^5 \alpha_0$ and can drop below
     $\theta_{\min} \alpha_0 = 10^{-5} \alpha_0$.
- **Counterexample and formalization**:
  - Formalized counterexamples: `erratum_alg5_undamped_theta_mismatch`,
    `erratum_appendix_alpha_upper_bound_fails`, and `erratum_appendix_alpha_lower_bound_fails` in
    `Papers/arxiv_2402_00311/Errata.lean`.
  - Amended definitions and theorems: `tuningFreeIter` in `Papers/arxiv_2402_00311/TuningFree.lean`
    uses the DRS-consistent extrapolation factor $\alpha_k / \alpha_{k-1} = 1 - \omega_k + \omega_k
    \theta_k$, and `tuningFree_stepsize_bounds` proves the true uniform exponential bounds
    $\alpha_0 \exp(-((1 - \theta_{\min})/\theta_{\min}) S_\omega) \le \alpha_k \le
    \alpha_0 \exp((\theta_{\max} - 1) S_\omega)$ with $S_\omega = \sum_{i=1}^\infty \omega_i < \infty$.

### 5. Fixed-Point vs. Shadow-Point Conclusion and Zero-Set Existence in Theorem A.1 (`Appendix.tex`, lines 201–212)

- **Compiled statement**: Theorem A.1 (restating Lorenz and Tran-Dinh 2019, Theorem 3.2) omits the
  existence hypothesis $\operatorname{zer}(A + B) \neq \emptyset$ and states that the non-stationary
  DRS sequence $\{z^k\}$ weakly converges to a point $z^*$ satisfying $0 \in (A + B)(z^*)$.
- **Why not holding as written**: In general, a Douglas–Rachford fixed point $z^*$ does not itself
  satisfy $0 \in (A + B)(z^*)$; rather, as proved in Lorenz and Tran-Dinh (2019), Theorem 3.2 (under
  $\operatorname{zer}(A + B) \neq \emptyset$), $z^k$ converges weakly to a DRS fixed point $z^*$
  whose shadow point $x^* = J_{\alpha^* B}(z^*)$ (where $\alpha^* = \lim_{k \to \infty} \alpha_k$)
  satisfies $0 \in (A + B)(x^*)$, and the shadow iterates $J_{\alpha_{k-1} B}(z^k)$ converge weakly
  to $x^*$. This shadow-point conclusion is also what the proof of Theorem 2.1 in Appendix A.1 uses
  when identifying the primal limit $X^k = J_{\alpha_{k-1} \partial f}(Z^k)$.
- **Formalization**:
  - Amended theorems: `theorem_drs` and `theorem_drs_finDim` in
    `Papers/arxiv_2402_00311/DrsEquivalence.lean` (backed by
    `PaperLib/Optimization/MonotoneOperator/NonstationaryDRS.lean`) explicitly assume
    `zer (A + B)` is nonempty and establish weak (and in finite dimensions, strong) convergence of
    the DRS iterates to a fixed point $z^*$ whose shadow $x^* = J_{\alpha^* B}(z^*)$ satisfies
    $0 \in (A + B)(x^*)$.

## Source & Attribution

- **Title**: *A Tuning-Free Primal-Dual Splitting Algorithm for Large-Scale Semidefinite Programming*
- **Author(s)**: Yinjun Wang, Haixiang Lan, Yinyu Ye
- **Copyright**: Copyright © 2024 Yinjun Wang, Haixiang Lan, Yinyu Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00311 (`arXiv:2402.00311v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

Every mathematical definition, algorithm, lemma, proposition, and theorem in the compiled LaTeX
source of `arXiv:2402.00311v1` (`Main.tex`, `Introduction.tex`, `Algm_Conv.tex`, `Experiments.tex`,
and `Appendix.tex`) is formalized in Lean 4 and proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Reusable non-stationary DRS foundation (`PaperLib`)**:
  `PaperLib/Optimization/MonotoneOperator/NonstationaryDRS.lean` formalizes the general
  non-stationary Douglas–Rachford splitting (DRS) iteration for maximal monotone operators on real
  Hilbert spaces and proves weak and finite-dimensional strong convergence to a zero of $A + B$
  (Lorenz and Tran-Dinh 2019, Theorem 3.2) under standard Lean axioms.
- **Paper formalization (`Papers.arxiv_2402_00311`)**:
  All paper-specific definitions, algorithms, convergence proofs, problem formulations, and
  formalization notes counterexamples live inside `namespace Papers.arxiv_2402_00311` on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.SymmFrobenius`, `ProperCone.psdCone`,
  `EuclideanSpace`, `SimpleGraph.lapMatrix`, and `MonotoneOperator`).
- **Empirical benchmark figures and tables**: Section 3 (`Experiments.tex`) also presents numerical
  benchmark curves and runtime tables (`Fig. 1`, `Table 1`) on synthetic/benchmark test suites; all
  mathematical definitions in Section 3—the Max-Cut SDP relaxation (`MC`), Sensor Network
  Localization (`SNL`), stopping residuals $(p^{k+1}, d^{k+1})$, and rank-$r$ truncated PSD
  projection $\mathcal{A}\text{-Proj}^r$—are formalized and proved, while empirical solver timings
  and plot data are non-theorem experimental observations.

## Module Map

| File | Summary |
| --- | --- |
| `Papers/arxiv_2402_00311/Defs.lean` | Standard-form SDP setup (`sdpForwardOp`, `sdpAdjointOp`, `sdpOpNormSq`), KKT optimality (`IsSdpKktPair`, `IsSdpSubdiffKkt`), Generic Adaptive PDHG (`pdhgStep`, `pdhgSeq`), and stopping residuals (`pdhgPrimalResidual`, `pdhgDualResidual`). |
| `Papers/arxiv_2402_00311/Convergence.lean` | Lyapunov potential `pdhgLyapunov` and asymptotic KKT convergence of Generic Adaptive PDHG (`theorem_pdhg4sdp`, `theorem_pdhg4sdp_weak`, `theorem_pdhg4sdp_constant`). |
| `Papers/arxiv_2402_00311/DrsEquivalence.lean` | Positive-definite operator square-root factorization (`lemma1_euclidean`, `lemma1_matrix`), PDHG–DRS equivalence (`theorem_drs`, `theorem_drs_finDim`), and KKT convergence via non-stationary DRS (`pdhgDrsOrderSeq_tendsto_isSdpKktPair`). |
| `Papers/arxiv_2402_00311/AdaptiveVariants.lean` | Algorithms 2 (B-PDR), 3 (A-LV), and 4 (LS), geometric step-size damping bounds (`adaptive_damping_stepsize_bounds`), linesearch termination (`lsBacktrack_terminates`), and Theorem 2.2 (`theorem_pdhg4sdp_bpdr`, `theorem_pdhg4sdp_alv`, `theorem_pdhg4sdp_balancing`). |
| `Papers/arxiv_2402_00311/TuningFree.lean` | Algorithm 5 (Tuning-Free PDHG for SDP), exponential step-size stability (`tuningFree_stepsize_bounds`), DRS-order coupling (`tuningFreeSeq_eq_pdhgDrsOrderSeq`), and Theorem 2.3 (`theorem_pdhg4sdp_drs`, `theorem_pdhg4sdp_drs_general`). |
| `Papers/arxiv_2402_00311/Experiments.lean` | Max-Cut SDP relaxation (`maxCutLaplacian`, `maxCutPrimalSet`), Sensor Network Localization (`snlPrimalSet`, `snlExactMatrix`), and rank-$r$ truncated PSD projection (`truncPsdProj`). |
| `Papers/arxiv_2402_00311/Errata.lean` | Formal counterexamples on genuine carriers for the formalization notes listed in `## Formalization Notes`. |
| `## Formalization Notes` | Detailed mathematical record of formalization notes and their repairs. |

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2402.00311v1`) | Source Location | Lean 4 Declaration(s) (`Papers.arxiv_2402_00311`) |
| --- | --- | --- |
| Primal SDP & nonsmooth reformulation | `Algm_Conv.tex`, Eq. (1)–(2) | `sdpObj`, `sdpPrimalSet`, `sdpNonsmoothObj`, `IsSdpKktPair`, `IsSdpSubdiffKkt`, `isSdpSubdiffKkt_iff_exists_isSdpKktPair` (`Defs.lean`) |
| Algorithm 1 (Generic Adaptive PDHG for SDP) | `Algm_Conv.tex`, Alg. 1 | `pdhgStep`, `pdhgSeq`, `pdhgStep_eq_self_iff_isSdpKktPair` (`Defs.lean`) |
| Theorem 2.1 (Convergence of Generic Adaptive PDHG) | `Algm_Conv.tex`, Thm. 2.1; `Appendix.tex`, Sec. A.1 | `theorem_pdhg4sdp`, `theorem_pdhg4sdp_weak`, `theorem_pdhg4sdp_constant` (`Convergence.lean`) |
| PDHG–DRS Equivalence (Proof of Theorem 2.1) | `Appendix.tex`, Sec. A.1 | `pdhgDrsOrderSeq_tendsto_isSdpKktPair` (`DrsEquivalence.lean`) |
| Theorem A.1 (Non-stationary DRS convergence) | `Appendix.tex`, Thm. A.1 | `theorem_drs`, `theorem_drs_finDim` (`DrsEquivalence.lean`) |
| Lemma A.1 (Operator square root $T T^T = R^{-1} I - \mathcal{A}\mathcal{A}^T$) | `Appendix.tex`, Lemma A.1 | `lemma1_euclidean`, `lemma1_matrix` (`DrsEquivalence.lean`) |
| Algorithms 2, 3, and 4 (B-PDR, A-LV, LS) | `Algm_Conv.tex`, Algs. 2–4 | `bpdrIter`, `bpdrSeq`, `alvIter`, `alvSeq`, `lsBacktrack_terminates`, `lsStep`, `lsSeq` (`AdaptiveVariants.lean`) |
| Theorem 2.2 (Convergence of B-PDR and A-LV) | `Algm_Conv.tex`, Thm. 2.2; `Appendix.tex`, Sec. A.2 | `adaptive_damping_stepsize_bounds`, `theorem_pdhg4sdp_bpdr`, `theorem_pdhg4sdp_alv`, `theorem_pdhg4sdp_balancing` (`AdaptiveVariants.lean`) |
| Algorithm 5 (Tuning-Free PDHG for SDP) | `Algm_Conv.tex`, Alg. 5 | `omegaSeq`, `tuningFreeIter`, `tuningFreeSeq`, `tuningFreeAlpha`, `tuningFreeBeta` (`TuningFree.lean`) |
| Theorem 2.3 (Convergence of Tuning-Free PDHG) | `Algm_Conv.tex`, Thm. 2.3; `Appendix.tex`, Sec. A.3 | `tuningFree_stepsize_bounds`, `tuningFreeSeq_eq_pdhgDrsOrderSeq`, `theorem_pdhg4sdp_drs`, `theorem_pdhg4sdp_drs_general` (`TuningFree.lean`) |
| Stopping residuals $p^{k+1}, d^{k+1}$ | `Experiments.tex`, Sec. 3.1 | `pdhgPrimalResidual`, `pdhgDualResidual`, `pdhgPrimalResidual_eq_zero_and_pdhgDualResidual_eq_zero_iff` (`Defs.lean`) |
| Max-Cut SDP relaxation (`MC`) | `Experiments.tex`, Sec. 3 | `maxCutLaplacian`, `maxCutLaplacian_eq_lapMatrix`, `maxCutPrimalSet`, `outerSelf_maxCutSignVec_mem_maxCutPrimalSet`, `maxCut_sdpObj_eq_four_mul_cutCard` (`Experiments.lean`) |
| Sensor Network Localization (`SNL`) | `Experiments.tex`, Sec. 3 | `snlPrimalSet`, `snlExactMatrix`, `snlExactMatrix_mem_psdCone`, `snlExactMatrix_mem_snlPrimalSet` (`Experiments.lean`) |
| Rank-$r$ truncated PSD projection ($\mathcal{A}\text{-Proj}^r$) | `Experiments.tex`, Sec. 3.1 | `truncPsdProj`, `truncPsdProj_mem_psdCone`, `truncPsdProj_of_le`, `rank_toMatrix_truncPsdProj_le`, `norm_sub_truncPsdProj_sq` (`Experiments.lean`) |
