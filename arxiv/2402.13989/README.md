# FedADMM-InSa: An Inexact and Self-Adaptive ADMM for Federated Learning (`arXiv:2402.13989v4`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero `sorry`s of Yongcun Song, Ziqi Wang, and Enrique Zuazua, *"FedADMM-InSa: An Inexact and
Self-Adaptive ADMM for Federated Learning"* (`arXiv:2402.13989v4`, *Neural Networks*, vol. 181,
106772, 2025).

## Scope

- **Formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Horizontal federated learning minimization and its consensus splitting equivalence (Section 2.1),
    classical two-block ADMM (Section 2.2), client/global augmented Lagrangians, strong convexity and
    gradient Lipschitz bounds for client subproblems, exact closed-form server aggregation, and
    Vanilla FedADMM (Section 2.3).
  - Server aggregation with memory ($\delta > 0$) and its proximal augmented Lagrangian equivalence
    (Section 3.1), client optimality residuals, adaptive inexactness thresholds, constructive
    finite-step local gradient descent termination, and trajectory existence for `FedADMM-In`
    (Section 3.2), as well as the primal/dual residual balancing rule and constructive trajectory
    existence for `FedADMM-InSa` (Section 3.3).
  - Variational inequality optimality characterization ($F(w^*) = 0$), block-diagonal symmetric
    positive-definite metric operators $H_{\beta_i}$ and $H_1$, Lemma A.1, Lemma A.2, and global
    convergence of `FedADMM-In` (Theorem C.3, `Papers.arxiv_2402_13989.thm_fedadmmIn`) with
    repaired proof steps (Section 3.2 and Appendix A.1).
  - Section 4 Example 1 ($\ell_2$-regularized linear regression), a non-IID 2-client,
    2-dimensional joint satisfiability witness
    (`Papers.arxiv_2402_13989.nonIID_twoClient_joint_witness`), and compiling counterexamples
    with proved repairs for source statement, algorithm, and proof discrepancies.
- **Outside theoretical scope / empirical benchmarks**:
  - Consistent with Section 3.2 (Remark following Theorem C.3 in `ms_NeuNet.tex`), replacing
    $u_i^k$ with $z^k$ on the right-hand side of Eq. (3.7) is a heuristic variant explicitly noted
    by the authors as future work without convergence guarantees; here, `FedADMM-In` and
    `FedADMM-InSa` formalize the convergence-backed criteria in Eqs. (3.7) and (3.17).
  - Consistent with Section 3.3 of `ms_NeuNet.tex`, `FedADMM-InSa` with iteration-varying
    penalties $\beta_i^k$ is formalized via its iterative scheme, penalty-update bounds, and
    constructive trajectory existence without a global convergence theorem (none is claimed in the
    source paper).
  - The empirical neural-network benchmarks on MNIST and CIFAR-10 and numerical simulation
    tables/plots in Section 4 (Examples 2–3, Tables 1–2, and figures) are empirical experiments
    and are not formalized here.

## Formalization Notes

Formalization notes for Yongcun Song, Ziqi Wang, and Enrique Zuazua, *"FedADMM-InSa: An Inexact
and Self-Adaptive ADMM for Federated Learning"* (`arXiv:2402.13989v4`, *Neural Networks*, vol. 181,
106772, 2025, DOI `10.1016/j.neunet.2024.106772`), compiled source `ms_NeuNet.tex`.

---

### 1. Algorithm 2 (Steps 6–10) and Algorithm 3 (Steps 6–10 and Step 21): Cold-Start `while`-Loop Termination, Penalty Subscript, and $\sigma_i^{k+1}$ Update

#### Source Statement

In Algorithm 2 (Steps 6–10) and Algorithm 3 (Steps 6–10) of `ms_NeuNet.tex`, each selected client
$i \in \mathcal{M}^k$ executes:

```latex
Set \hat{u}_i^k := z^k.
while \|e_i^k(\hat{u}_i^k)\| > \sigma_i \|e_i^k(u_i^k)\| do
    Update \hat{u}_i^k := \hat{u}_i^k - \eta_i \nabla_{u_i} L_{\beta_i}(\hat{u}_i^k, \lambda_i^k, z^k).
end while
Set u_i^{k+1} := \hat{u}_i^k.
```

(with $\sigma_i^k$ in place of $\sigma_i$ in Algorithm 3, Step 7), followed in Algorithm 3, Step 21
by:

```latex
Update \sigma_i^{k+1} = \frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^{k+1} / c_i}}.
```

#### Discrepancies under Standing Assumptions

1. **Cold-start non-termination when $e_i^k(u_i^k) = 0 \ne e_i^k(z^k)$**: When the client's previous
   iterate $u_i^k$ already satisfies the first-order optimality condition $e_i^k(u_i^k) = 0$ while
   $z^k \ne u_i^k$ (for instance, at initialization $k = 0$ with $u_i^0 = \arg\min_{u_i}
   L_{\beta_i}(u_i, \lambda_i^0, z^0) \ne z^0$), the stopping threshold vanishes:
   $\sigma_i \|e_i^k(u_i^k)\| = 0$. However, initializing $\hat{u}_i^{k,0} \coloneqq z^k$ starts at
   a strictly positive residual $e_i^k(z^k) \ne 0$. Whenever $0 < \eta_i < \frac{1}{s_i + \beta_i}$,
   $(s_i + \beta_i)$-Lipschitz continuity of $\nabla_{u_i} L_{\beta_i}(\cdot, \lambda_i^k, z^k)$
   gives $\|\hat{u}_i^{k,E+1} - u_i^k\| \ge (1 - \eta_i(s_i + \beta_i)) \|\hat{u}_i^{k,E} - u_i^k\| > 0$
   and $(c_i + \beta_i)$-strong convexity gives
   $\|e_i^k(\hat{u}_i^{k,E})\| \ge (c_i + \beta_i)\|\hat{u}_i^{k,E} - u_i^k\| > 0$ for every
   $E \in \mathbb{N}$ (note that on anisotropic objectives with $c_i < s_i$, a larger step size
   $\eta_i \in [\frac{1}{s_i + \beta_i}, \frac{2}{(c_i + \beta_i) + (s_i + \beta_i)})$ can
   terminate in $E = 1$ step along a high-curvature direction, whereas every
   $0 < \eta_i < \frac{1}{s_i + \beta_i}$ fails to terminate regardless of anisotropy).
   Consequently, for any $0 < \eta_i < \frac{1}{s_i + \beta_i}$ (and on isotropic instances such as
   $f_i(u) = \frac{1}{2}\|u\|^2$ for all $0 < \eta_i < \frac{1}{1 + \beta_i} =
   \frac{2}{(1+\beta_i)+(1+\beta_i)}$), the strict inequality
   $\|e_i^k(\hat{u}_i^{k,E})\| > \sigma_i \|e_i^k(u_i^k)\| = 0$ persists for all $E \in \mathbb{N}$
   and the `while` loop never terminates.
2. **Fixed vs. adaptive penalty subscript in Algorithm 3, Step 8**: In Algorithm 3 (`ms_NeuNet.tex`,
   Step 8), the inner gradient update is written with the fixed subscript $\nabla_{u_i} L_{\beta_i}$
   rather than the round-$k$ adaptive penalty $L_{\beta_i^k}$ of Eq. (3.16a).
3. **Equality vs. strict upper bound for $\sigma_i^{k+1}$ in Algorithm 3, Step 21**: Eq. (3.18)
   requires the strict inequality
   $$0 < \sigma_i^k < \frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^k / c_i}} < 1$$
   (which is essential in the multiplier selection in Appendix A.1 so that
   $\frac{(\sigma_i^k)^2 \beta_i^k}{2 c_i (1 - \sigma_i^k)^2} < 1$ strictly, whereas at equality
   this product equals $1$). However, Algorithm 3 (Step 21) sets
   $\sigma_i^{k+1} = \frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^{k+1} / c_i}}$ at the boundary,
   violating the strict inequality $<$ of Eq. (3.18).

#### Counterexamples on Genuine Strongly Convex Quadratic Carriers

- `Papers.arxiv_2402_13989.alg2_coldStart_while_nontermination` (in
  [`Papers/arxiv_2402_13989/ExperimentsAndErrata.lean`](Papers/arxiv_2402_13989/ExperimentsAndErrata.lean)) instantiates
  $f_i : \mathbb{R}^2 \to \mathbb{R}$ by $f_i(u) = \frac{1}{2}\|u\|^2$ ($1$-strongly convex and
  $1$-Lipschitz smooth), $\beta_i = 1 > 0$, $\sigma_i = \frac{1}{3} \in (0, \frac{\sqrt{2}}{\sqrt{2}+1})$,
  $\eta_i = \frac{1}{4} \le \frac{2}{(1+1)+(1+1)}$, $\lambda_i^k = 0$, $z^k = e_0$, and
  $u_i^k = \frac{1}{2} e_0$, proving:
  - $e_i^k(u_i^k) = 0$, so $\sigma_i \|e_i^k(u_i^k)\| = 0$;
  - for every $E \in \mathbb{N}$,
    `‖localResidual g_i β_i λ_i^k z^k ((localGradStep g_i β_i η_i λ_i^k z^k)^[E] z^k)‖ = (1/2)^E > 0`.
- Setting $\sigma_i^{k+1} = \frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^{k+1}/c_i}}$ (as in Algorithm 3,
  Step 21) directly gives $\frac{(\sigma_i^{k+1})^2 \beta_i^{k+1}}{2 c_i (1 - \sigma_i^{k+1})^2} = 1$,
  violating Eq. (3.18) and the strict multiplier inequality in Appendix A.1
  (`Papers.arxiv_2402_13989.alg3_line417_boundary_violation` in
  [`Papers/arxiv_2402_13989/ExperimentsAndErrata.lean`](Papers/arxiv_2402_13989/ExperimentsAndErrata.lean)).

#### Amended Formulation

- **Warm-start initialization (`Papers.arxiv_2402_13989.exists_warmStart_localGradSteps_le` in
  [`Papers/arxiv_2402_13989/ExperimentsAndErrata.lean`](Papers/arxiv_2402_13989/ExperimentsAndErrata.lean))**: initializing
  $\hat{u}_i^{k,0} \coloneqq u_i^k$ instead of $z^k$ guarantees finite-step termination
  $\|e_i^k(\hat{u}_i^{k,E})\| \le \sigma_i \|e_i^k(u_i^k)\|$ for some $E \in \mathbb{N}$ across
  all states $u_i^k, z^k, \lambda_i^k \in \mathbb{R}^n$ (terminating at $E = 0$ whenever
  $e_i^k(u_i^k) = 0$). Equivalently, cold-starting at $z^k$ with an explicit guard when
  $e_i^k(u_i^k) = 0$ (`Papers.arxiv_2402_13989.inexactClientUpdate` and
  `Papers.arxiv_2402_13989.norm_localResidual_inexactClientUpdate_le` in
  [`Papers/arxiv_2402_13989/Algorithm.lean`](Papers/arxiv_2402_13989/Algorithm.lean)) preserves Eq. (3.7)
  unconditionally.
- **Adaptive round-$k$ penalty and interior inexactness factor
  (`Papers.arxiv_2402_13989.fedADMMInSaAlgoStep` and
  `Papers.arxiv_2402_13989.exists_fedADMMInSaSeq` in
  [`Papers/arxiv_2402_13989/Algorithm.lean`](Papers/arxiv_2402_13989/Algorithm.lean))**: using the round-$k$ adaptive
  penalty $\beta_i^k$ in the inner gradient step and choosing an interior value
  $\sigma_i^{k+1} = \frac{1}{2}\frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^{k+1}/c_i}}$ (or any
  strictly interior fraction $< 1$ of the upper bound) preserves Eq. (3.18) across all rounds.

---

### 2. Theorem C.3 Proof (Appendix A.1): Index Shift in Dual Residual Identity

#### Source Statement

In the proof of Theorem C.3 (Appendix A.1 of `ms_NeuNet.tex`), after showing
$\|z^{k+1} - z^k\| \to 0$ and $\|\lambda_i^{k+1} - \lambda_i^k\| \to 0$, the text states:

> "Since $\|u_i^{k+1} - z^{k+1}\| = \frac{1}{\beta_i} \|\lambda_i^{k+1} - \lambda_i^k\|$, we can
> also have $\|u_i^{k+1} - z^{k+1}\| \stackrel{k \to \infty}{\longrightarrow} 0, \quad \forall i \in [m]$."

#### Discrepancy under Standing Assumptions

By the dual update Eq. (3.10b) (equivalently the dual optimality condition in Appendix A.1),
$$\lambda_i^{k+1} = \lambda_i^k - \beta_i (u_i^{k+1} - z^k),$$
which yields $\|u_i^{k+1} - z^k\| = \frac{1}{\beta_i} \|\lambda_i^{k+1} - \lambda_i^k\|$ (involving
$z^k$, not $z^{k+1}$). Whenever $z^{k+1} \ne z^k$, $\|u_i^{k+1} - z^{k+1}\|$ and
$\frac{1}{\beta_i}\|\lambda_i^{k+1} - \lambda_i^k\|$ need not be equal.

#### Counterexample on a Canonical `FedADMM-In` Trajectory

`Papers.arxiv_2402_13989.thm33_line984_counterexample` (in
[`Papers/arxiv_2402_13989/ExperimentsAndErrata.lean`](Papers/arxiv_2402_13989/ExperimentsAndErrata.lean)) constructs a
1-client `FedADMM-In` trajectory ($m = 1, n = 2$, $f_0(u) = \frac{1}{2}\|u\|^2$, $\alpha_0 = 1$,
$\beta_0 = 1$, $\delta = 1$, $\sigma_0 = \frac{1}{3} < \frac{\sqrt{2}}{\sqrt{2}+1}$, $u^0 = 0$,
$\lambda^0 = 0$, $z^0 = e_0$) satisfying `Papers.arxiv_2402_13989.IsFedADMMInSeq` and every
hypothesis of Theorem C.3, where at $k = 0$ one has $u_0^1 = z^1 = \frac{1}{3} e_0$ and
$\lambda_0^1 = \frac{2}{3} e_0$, giving
$$\|u_0^1 - z^1\| = 0 \;\ne\; \frac{2}{3} = \frac{1}{\beta_0}\|\lambda_0^1 - \lambda_0^0\|.$$

#### Repaired Proof Step

1. **Exact relation (`Papers.arxiv_2402_13989.norm_sub_prev_z_eq_inv_beta_mul_norm_sub_lam`)**:
   $\|u_i^{k+1} - z^k\| = \beta_i^{-1} \|\lambda_i^{k+1} - \lambda_i^k\|$.
2. **Triangle-inequality bound (`Papers.arxiv_2402_13989.tendsto_norm_sub_curr_z_zero` and `Papers.arxiv_2402_13989.thm_fedadmmIn_at`)**:
   $$\|u_i^{k+1} - z^{k+1}\| \le \beta_i^{-1}\|\lambda_i^{k+1} - \lambda_i^k\| + \|z^{k+1} - z^k\|,$$
   which converges to $0$ as $k \to \infty$ since both $\|\lambda_i^{k+1} - \lambda_i^k\| \to 0$
   and $\|z^{k+1} - z^k\| \to 0$.

---

### 3. Theorem C.3 Proof (Appendix A.1): Off-by-$k_0$ Index Shift in Tail Convolution Sum

#### Source Statement

In the proof of Theorem C.3 (Appendix A.1 of `ms_NeuNet.tex`), given $\epsilon > 0$ and $k_0$ such
that $\|v_i^{k+1} - v_i^k\|_{H_{\beta_i}} < \epsilon$ and $\sigma_i^k < \epsilon$ for all
$k \ge k_0$, the derivation estimates for all $k \ge k_0$:
$$\sum_{j=0}^{k_0 - 1} \sigma_i^{k - j} \sqrt{\beta_i} \|v_i^j - v_i^{j+1}\|_{H_{\beta_i}}
\le \left(\sqrt{\beta_i} \max_{0 \le j \le k_0 - 1} \|v_i^j - v_i^{j+1}\|_{H_{\beta_i}}
\sum_{j=0}^{k_0 - 1} \sigma_i^{k - k_0 - j}\right) \sigma_i^{k_0},$$
and treats the parenthesized factor $\sum_{j=0}^{k_0 - 1} \sigma_i^{k - k_0 - j}$ as bounded
independently of $k_0$ and $k$ to conclude $\|e_i^k(u_i^{k+1})\| \to 0$.

#### Discrepancy under Standing Assumptions

For $k_0 \le k < 2 k_0 - 1$ and $j > k - k_0$, the exponent $k - k_0 - j$ is negative. In
particular, at $k = k_0$ (for $k_0 \ge 2$), the $j = 1, \dots, k_0 - 1$ terms carry negative powers
$\sigma_i^{-1}, \dots, \sigma_i^{-(k_0 - 1)}$, so
$$\sum_{j=0}^{k_0 - 1} \sigma_i^{k_0 - k_0 - j} = \sum_{j=0}^{k_0 - 1} \sigma_i^{-j}
= \frac{1 - \sigma_i^{k_0}}{(1 - \sigma_i)\sigma_i^{k_0 - 1}} \;\longrightarrow\; \infty
\quad (k_0 \to \infty),$$
which is neither bounded by $\frac{\sigma_i}{1 - \sigma_i}$ nor uniform in $k_0$ (indeed,
$\sigma_i^{k_0} \sum_{j=0}^{k_0 - 1} \sigma_i^{-j} = \frac{\sigma_i(1 - \sigma_i^{k_0})}{1 - \sigma_i}
\longrightarrow \frac{\sigma_i}{1 - \sigma_i} \ne 0$ as $k_0 \to \infty$).

#### Counterexample on Valid Inexactness Parameters

`Papers.arxiv_2402_13989.thm33_line998_counterexample` (in
[`Papers/arxiv_2402_13989/ExperimentsAndErrata.lean`](Papers/arxiv_2402_13989/ExperimentsAndErrata.lean)) instantiates
$\sigma_i = \frac{1}{2} \in (0, \frac{\sqrt{2}}{\sqrt{2}+1})$ (for $c_i = 1, \beta_i = 1$) and
$k = k_0 = 2$ ($k \ge k_0$), proving $(k : \mathbb{Z}) - k_0 - 1 = -1 < 0$ and
$$\sum_{j=0}^{k_0 - 1} \sigma_i^{k - k_0 - j} = 1 + 2 = 3 > 1 = \frac{\sigma_i}{1 - \sigma_i}.$$

#### Repaired Proof Step

Restricting $k$ to $k \ge 2 k_0$ (instead of $k \ge k_0$) and writing
$\sigma_i^{k - j} = \sigma_i^{k - k_0} \sigma_i^{k_0 - j}$ for $0 \le j \le k_0 - 1$ keeps every
exponent strictly positive: $\sigma_i^{k - k_0} \le \sigma_i^{k_0} < \epsilon$ and
$\sum_{j=0}^{k_0 - 1} \sigma_i^{k_0 - j} \le \frac{\sigma_i}{1 - \sigma_i}$ uniformly in $k_0$ and
$k$ (`Papers.arxiv_2402_13989.convolution_tail_bound_of_ge_two_mul` in
[`Papers/arxiv_2402_13989/ExperimentsAndErrata.lean`](Papers/arxiv_2402_13989/ExperimentsAndErrata.lean), and the
contraction recurrence `tendsto_zero_of_le_mul_add` used in `Papers.arxiv_2402_13989.thm_fedadmmIn_at` in
[`Papers/arxiv_2402_13989/Convergence.lean`](Papers/arxiv_2402_13989/Convergence.lean)).

## Source & Attribution

- **Title**: FedADMM-InSa: An Inexact and Self-Adaptive ADMM for Federated Learning
- **Authors**: Yongcun Song, Ziqi Wang, and Enrique Zuazua
- **Copyright**: Copyright © 2025 Yongcun Song, Ziqi Wang, and Enrique Zuazua (retained under
  the Creative Commons Attribution 4.0 International license).
- **Source**: `arXiv:2402.13989v4` (<https://arxiv.org/abs/2402.13989>), published in
  *Neural Networks*, vol. 181, 106772 (2025), DOI: <https://doi.org/10.1016/j.neunet.2024.106772>;
  staged LaTeX source in `ms_NeuNet.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2402_13989.lean`
  and `Papers/arxiv_2402_13989/*.lean`) and its accompanying documentation (`README.md`,
  `## Formalization Notes`) are an AI-generated formalization adapted from the source article, translating and
  formalizing the mathematical statements and proofs into Lean 4 (with explicit repairs to three
  source algorithm and proof discrepancies documented in `## Formalization Notes`). No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Given $m$ clients with strongly convex and gradient-Lipschitz local objectives
$f_i : \mathbb{R}^n \to \mathbb{R}$ ($c_i$-strongly convex, $s_i$-smooth) and positive server
weights $\alpha_i > 0$ summing to $1$, horizontal federated learning minimizes
$\sum_{i=1}^m \alpha_i f_i(z)$ via consensus splitting $u_i = z$. At communication round $k$,
`FedADMM-In` computes an inexact client iterate $u_i^{k+1}$ whose local augmented-Lagrangian
gradient residual $e_i^k(u_i) = \nabla f_i(u_i) - \lambda_i^k + \beta_i(u_i - z^k)$ satisfies
$$\|e_i^k(u_i^{k+1})\| \le \sigma_i \|e_i^k(u_i^k)\|, \qquad
0 < \sigma_i < \frac{\sqrt{2 c_i}}{\sqrt{2 c_i} + \sqrt{\beta_i}},$$
updates dual variables $\lambda_i^{k+1} = \lambda_i^k - \beta_i(u_i^{k+1} - z^k)$, and performs
server aggregation with memory parameter $\delta > 0$:
$$z^{k+1} = \frac{1}{1 + \delta} \hat{z}^{k+1} + \frac{\delta}{1 + \delta} z^k, \qquad
\hat{z}^{k+1} = \frac{1}{\sum_{i=1}^m \alpha_i \beta_i}
\sum_{i=1}^m \alpha_i (\beta_i u_i^{k+1} - \lambda_i^{k+1}).$$
Under Theorem C.3 (`Papers.arxiv_2402_13989.thm_fedadmmIn`), every generated sequence converges
globally to the unique primal-dual solution $w^* = (u^*, \lambda^*, z^*)$ with
$\|e_i^k(u_i^{k+1})\| \to 0$, $u_i^k \to u_i^*$, $\lambda_i^k \to \lambda_i^*$, and
$z^k \to z^*$. `FedADMM-InSa` further adapts each client's penalty $\beta_i^k$ dynamically by
comparing primal residuals $p_i^k = \|u_i^{k+1} - u_i^k\|$ and dual residuals
$d_i^k = \|u_i^{k+1} - z^k\|$.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2402_13989`.

| Source location (`ms_NeuNet.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Eqs. (2.1)–(2.4)) | `Preliminaries.lean` | `flObj`, `flGrad`, `consensusObj`, `consensusSet`, `isMinOn_flObj_iff_consensus`, `consensus_minimizer_eq_broadcast`, `admmAugLag`, `IsADMMStep` |
| Section 2.3 (Eqs. (2.6)–(2.12), Algorithm 1) | `Preliminaries.lean` | `clientAugLag`, `clientAugLagGrad`, `hasGradientAt_clientAugLag`, `strongConvexOn_clientAugLag`, `hasLipschitzGrad_clientAugLag`, `augLag`, `vanillaServerAgg`, `isMinOn_augLag_z_iff`, `localGradStep`, `IsVanillaFedADMMSeq`, `vanillaFedADMMAlgoStep` |
| Section 3.1 (Eqs. (3.1)–(3.2)) | `Algorithm.lean` | `memoryServerAgg`, `proxAugLagZ`, `proxAugLagZ_quad_identity`, `isMinOn_proxAugLagZ_iff`, `memoryServerAgg_vi_eq_zero`, `memoryServerAgg_vi` |
| Section 3.2 (Eqs. (3.6)–(3.10), Algorithm 2) | `Algorithm.lean` | `localResidual`, `localResidualVec`, `sigmaBound_iff_div`, `IsFedADMMInSeq`, `isFedADMMInSeq_iff_argMin`, `exists_localGradSteps_le`, `inexactClientUpdate`, `fedADMMInAlgoStep`, `exists_fedADMMInSeq` |
| Section 3.3 (Eqs. (3.14)–(3.18), Algorithm 3) | `Algorithm.lean` | `primalResidual`, `dualResidual`, `adaptiveBetaUpdate`, `adaptiveBetaUpdate_pos`, `adaptiveBetaUpdate_bounds`, `IsFedADMMInSaSeq`, `fedADMMInSaAlgoStep`, `exists_fedADMMInSaSeq` |
| Appendix A.1.1 (vector augmented Lagrangian, variational inequality, metric operators $H_{\beta_i}$ and $H_1$) | `Preliminaries.lean`, `MetricOperators.lean` | `augLag_eq_inner`, `viOp`, `inner_sub_viOp_sub`, `viOp_eq_zero_iff`, `existsUnique_viZero`, `clientMetricOp`, `globalMetricOp`, `isMetricOperator_clientMetricOp`, `isMetricOperator_globalMetricOp`, `metricNorm_globalMetricOp_sq` |
| Appendix A.1.2–A.1.3 (Lemma A.1, Lemma A.2, Theorem C.3) | `Convergence.lean` | `exists_mu_pos`, `lemma1_vi_ineq`, `lemma2_cross_term_sum_le`, `thm_fedadmmIn_at`, `thm_fedadmmIn` |
| Section 4 Example 1 & source discrepancy witnesses/repairs | `ExperimentsAndErrata.lean` | `linRegLoss`, `linRegGrad`, `hasGradientAt_linRegLoss`, `strongConvexOn_linRegLoss`, `hasLipschitzGrad_linRegLoss`, `thm_fedadmmIn_linReg`, `nonIID_twoClient_joint_witness`, `alg2_coldStart_while_nontermination`, `exists_warmStart_localGradSteps_le`, `alg3_line417_boundary_violation`, `thm33_line984_counterexample`, `tendsto_norm_sub_curr_z_zero`, `thm33_line998_counterexample`, `convolution_tail_bound_of_ge_two_mul` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2402_13989`
- `lake exe axioms --module Papers.arxiv_2402_13989`
- See `## Formalization Notes` for source statement and proof discrepancies.
