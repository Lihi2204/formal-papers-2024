# Universal Methods for Variational Inequalities: Deterministic and Stochastic Cases

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Anton Klimza, Alexander Gasnikov, Fedor Stonyakin, and Mohammad Alkousa**, *"Universal methods for variational inequalities: deterministic and stochastic cases"* (`arXiv:2407.17519v2`, submitted 2024-07-17; updated 2024-10-03).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing **Anton Klimza, Alexander Gasnikov, Fedor Stonyakin, and Mohammad Alkousa**, *"Universal methods for variational inequalities: deterministic and stochastic cases"*, `arXiv:2407.17519v2` (`cas-sc-template.tex`). Each item cites the exact location in `arXiv:2407.17519v2` using the compiled lemma and equation numbering, explains the mathematical discrepancy under the paper's standing assumptions, points to a compiling Lean counterexample on genuine Euclidean carriers satisfying every standing and local assumption of the paper, and gives the amended theorem proved under standard Lean axioms.

---

### 1. Deterministic Adaptive Step-Size Bound (Section 3.1, Lemma 2)

- **Source location**: `arXiv:2407.17519v2`, `cas-sc-template.tex`, Section 3.1, Lemma 2 (lines 410–415) and proof Equations (31)–(33) (lines 512–531).
- **Source statement**: For a monotone, $(\nu, L_\nu)$-Hölder operator $g$ with $\nu \in (0, 1)$ on a compact convex subset $Q \subseteq \mathbb{R}^n$ of diameter at most $D > 0$, Algorithm 1 (initialized at $z_0 = \arg\min_{u \in Q} d(u)$ and $L_0 = \|g(z_0)\|$) satisfies
  $$L_{k+1} \le \left(\frac{8k}{D^2}\right)^{\frac{1 - \nu}{2}} L_\nu,$$
  derived via $L_{k+1}^{p+1} \le 2 k \alpha$ (assuming $L_0^{p+1} \le k \alpha$ for sufficiently large $k$) and the parallelogram estimate
  $$R := D^2 + \|z_k - z_{k+1}\|^2 - \|z_k - w_k\|^2 - \|z_{k+1} - w_k\|^2 = D^2 + \frac{1}{2}\|z_k - z_{k+1}\|^2 - \frac{1}{2}\|z_k + z_{k+1} - 2 w_k\|^2 \ge \frac{D^2}{2}.$$
- **Note**:
  1. Because $L_{k+1}$ is nondecreasing from $L_0 = \|g(z_0)\|$ and the first iteration runs at $k = 0$, the bound without $+ \|g(z_0)\|$ vanishes at $k = 0$ (and remains smaller than $\|g(z_0)\|$ whenever $\|g(z_0)\|$ exceeds $(8k / D^2)^{(1 - \nu)/2} L_\nu$), while $k + 1$ steps occur across indices $0, \dots, k$.
  2. For $z_k, z_{k+1}, w_k \in Q$ with diameter $D$, $\|z_k + z_{k+1} - 2 w_k\| = \|(z_k - w_k) + (z_{k+1} - w_k)\|$ is bounded by $2 D$ rather than $D$ (for instance when $z_k = z_{k+1} = 0$ and $w_k = 1$ on $Q = [0, 1]$ with $D = 1$), so $R$ can equal $-D^2 < 0$ even on an active step with $L_{k+1} > L_k$, and the unit prefactor on $(8(k + 1)/D^2)^{(1 - \nu)/2} L_\nu + \|g(z_0)\|$ can also be exceeded.
- **Lean counterexamples** (`Papers/arxiv_2407_17519/DeterministicUMP.lean`):
  - `Papers.arxiv_2407_17519.exists_counterexample_paper_lemma2`: on $Q = [0, 1] \subset \mathbb{R}^1$ with $D = 1$, $z_0 = 0$ minimizing $\frac{1}{2}\|u\|^2$ on $Q$, $\nu = 1/2 \in (0, 1)$, $L_\nu = 1$, and $g(x) = 10 + \sqrt{\max(0, x_0)}$, refutes $L_{k+1} \le (8k / D^2)^{(1 - \nu)/2} L_\nu$ at both $k = 0$ and $k = 1$.
  - `Papers.arxiv_2407_17519.exists_R_neg_in_paper_lemma2_proof`: on $Q = [0, 1] \subset \mathbb{R}^1$ with $D = 1$, $z_0 = 0$ minimizing $\frac{1}{2}\|u\|^2$ on $Q$, $\nu = 9/10 \in (0, 1)$, $L_\nu = 100$, and $g(x) = -\frac{1}{10} + 100 \max(0, x_0)^{9/10}$, exhibits $L_0 < L_1$, $R = -1 < 0$, and $L_2 > (8 \cdot 2 / D^2)^{(1 - \nu)/2} L_\nu + \|g(z_0)\|$.
- **Amended statements** (`Papers/arxiv_2407_17519/DeterministicUMP.lean`):
  - `Papers.arxiv_2407_17519.umpLGen_le` and `Papers.arxiv_2407_17519.umpL_le`: bypassing $R$ directly via $D^2(L_{k+1} - L_k)$ (`mul_umpNextL_sub_le_of_isMinOn`), for all $\nu \in [0, 1]$ and all $k \in \mathbb{N}$,
    $$L_{k+1} \le 4\left(\frac{k + 1}{D^2}\right)^{\frac{1 - \nu}{2}} L_\nu + \|g(z_0)\|.$$

---

### 2. Deterministic Ergodic Normalization and Initial-Scale Term (Section 3.1, Theorem 1)

- **Source location**: `arXiv:2407.17519v2`, `cas-sc-template.tex`, Section 3.1, Equations (19)–(22) (lines 379–407) and Theorem 1 (lines 536–546; also summarized in Section 5, lines 824–827).
- **Source statement**: With $\widehat{w} = \frac{1}{k}\sum_{i=0}^k w_i$, Theorem 1 states
  $$\mathrm{Gap}(\widehat{w}) \le \frac{16 L_\nu D^{1 + \nu}}{(8k)^{\frac{1 + \nu}{2}}}.$$
- **Note**:
  1. The sum $\sum_{i=0}^k w_i$ has $k + 1$ terms rather than $k$, so convex membership $\widehat{w}_k \in Q$ (and definedness at $k = 0$) requires $\widehat{w}_k = \frac{1}{k + 1}\sum_{i=0}^k w_i$.
  2. Propagating $L_0 = \|g(z_0)\|$ from Lemma 2 into $\mathrm{Gap}(\widehat{w}_k) \le \frac{2 D^2 L_{k+1}}{k + 1}$ retains the $O((k + 1)^{-1})$ initial-scale term $\frac{2 D^2 \|g(z_0)\|}{k + 1}$: when $L_\nu$ is small relative to $\|g(z_0)\|$, the early steps have step size $1 / L_k \le 1 / \|g(z_0)\|$ and move at most $O(1)$ per iteration regardless of how small $L_\nu$ is.
- **Lean counterexample** (`Papers/arxiv_2407_17519/DeterministicUMP.lean`):
  - `Papers.arxiv_2407_17519.exists_counterexample_paper_theorem1`: on $Q = [-10, 0] \subset \mathbb{R}^1$ with $D = 10$, $z_0 = 0$ minimizing $\frac{1}{2}\|u\|^2$ on $Q$, $\nu = 1/2 \in (0, 1)$, $L_\nu = 1/100$, and $g(x) = 1 + \frac{1}{100}\sqrt{\max(0, x_0 + 10)}$, verifies at $k = 1$ that $\mathrm{Gap}(\widehat{w}) > 16 L_\nu D^{1 + \nu} / (8k)^{(1 + \nu)/2}$ holds both for the unnormalized sum $\frac{1}{1}\sum_{i=0}^1 w_i$ and for the $(k + 1)$-normalized ergodic average `umpAvg Q g D z₀ 1`.
- **Amended statements** (`Papers/arxiv_2407_17519/DeterministicUMP.lean`):
  - `Papers.arxiv_2407_17519.viGap_umpAvg_le_of_isHolderOn`, `Papers.arxiv_2407_17519.ump_viGap_rate`, `Papers.arxiv_2407_17519.ump_isApproxVISolution_of_ge`, and `Papers.arxiv_2407_17519.ump_isApproxVISolution_of_sInf_le`: for $\widehat{w}_k = \frac{1}{k + 1}\sum_{i=0}^k w_i \in Q$, all $\nu \in [0, 1]$, and all $k \in \mathbb{N}$,
    $$\mathrm{Gap}(\widehat{w}_k) \le \frac{8 L_\nu D^{1 + \nu}}{(k + 1)^{\frac{1 + \nu}{2}}} + \frac{2 D^2 \|g(z_0)\|}{k + 1},$$
    together with the corresponding explicit iteration-count bound (including $\frac{4 D^2 \|g(z_0)\|}{\varepsilon}$) for achieving `IsApproxVISolution Q g ε (umpAvg Q g D z₀ k)`.

---

### 3. Stochastic Adaptive Step-Size Bound (Section 3.2, Lemma 4)

- **Source location**: `arXiv:2407.17519v2`, `cas-sc-template.tex`, Section 3.2, Lemma 4 (compiled fourth lemma, lines 669–674) and proof lines 682–691, 765–775. *(Note: in the LaTeX source, the two lemmas in Section 3.2 carry swapped internal label names, so the mixed-power sequence lemma on lines 610–664 compiles as Lemma 3 and the stochastic step-size bound on lines 669–674 compiles as Lemma 4.)*
- **Source statement**: Under Assumption 1, Algorithm 2 (initialized at $z_0 = \arg\min_{u \in Q} d(u)$ and $L_0 = \|g(z_0, \xi_{z_0})\|$) satisfies
  $$\mathbb{E}_\xi[L_{k+1}] \le 2\left(\frac{8k}{D^2}\right)^{\frac{1 - \nu}{2}} L_\nu + \frac{\sqrt{8k}}{D}\sigma + L_0.$$
- **Note**:
  1. Indices $i = 0, \dots, k$ comprise $k + 1$ stochastic updates rather than $k$ (lines 767–772 sum $\sum_{i=1}^k \delta_i^2$, omitting the $i = 0$ noise term): at $k = 0$, the right-hand side reduces to $L_0$, whereas $L_1$ strictly exceeds $L_0$ with positive probability under nonzero oracle noise, so $\mathbb{E}[L_1] > L_0$.
  2. Line 2 of Algorithm 2 computes $w_k$ using the noisy query $g(z_k, \xi_{z_k})$ rather than the exact operator $g(z_k)$, so the one-step numerator estimate involves the combined oracle noise $\|g(w_k, \xi_{w_k}) - g(w_k)\| + \|g(z_k, \xi_{z_k}) - g(z_k)\|$ (second moment bounded by $4 \sigma^2$) in addition to avoiding the parallelogram estimate $R \ge D^2 / 2$; moreover, when $L_0 = \|g(z_0, \xi_0)\|$ is random, taking full expectation replaces $L_0$ by $\mathbb{E}[L_0] \le \|g(z_0)\| + \sigma$.
- **Lean counterexample** (`Papers/arxiv_2407_17519/StochasticUMPConvergence.lean`):
  - `Papers.arxiv_2407_17519.exists_counterexample_paper_lemma3` (named after the source's internal label for compiled Lemma 4): on $Q = [0, 1] \subset \mathbb{R}^1$ with $D = 1$, $z_0 = 0$ minimizing $\frac{1}{2}\|u\|^2$ on $Q$, $\nu = 1/2 \in (0, 1)$, $L_\nu = 1$, $\sigma = 1$, $g = 0$, i.i.d. Rademacher oracle $g_{\mathrm{Stoch}}(x, b) = \pm e_0$ satisfying $L_0 = \|g_{\mathrm{Stoch}}(z_0, \xi_0(\omega))\| = 1$ on every sample path, and $k = 0$, proves $\mathbb{E}[L_1] > 1 = 2(8 \cdot 0 / D^2)^{(1 - \nu)/2} L_\nu + (\sqrt{8 \cdot 0}/D)\sigma + L_0$.
- **Amended statements** (`Papers/arxiv_2407_17519/StochasticUMP.lean`):
  - `Papers.arxiv_2407_17519.integral_stochUMPL_le`, `Papers.arxiv_2407_17519.integral_stochUMPL_init_le`, and `Papers.arxiv_2407_17519.integral_stochUMPL_init_le_norm_add_sigma`: for all $\nu \in [0, 1]$ and all $k \in \mathbb{N}$,
    $$\mathbb{E}[L_{k+1}] \le 8\left(\frac{k + 1}{D^2}\right)^{\frac{1 - \nu}{2}} L_\nu + \frac{16\sqrt{k + 1}}{D}\sigma + \mathbb{E}[L_0],$$
    with $\mathbb{E}[L_0] = L_0$ for deterministic $L_0 \ge 0$ and $\mathbb{E}[L_0] \le \|g(z_0)\| + \sigma$ for sampled $L_0 = \|g(z_0, \xi_0)\|$.

---

### 4. Stochastic Ergodic Normalization and Martingale Gap Term (Section 3.2, Theorem 2)

- **Source location**: `arXiv:2407.17519v2`, `cas-sc-template.tex`, Section 3.2, Equations (35)–(37) (lines 594–605) and Theorem 2 (lines 779–785; also repeated in Section 5, lines 829–832).
- **Source statement**: With $\widehat{w} = \frac{1}{k}\sum_{i=0}^k w_i$, Theorem 2 states
  $$\mathbb{E}_\xi[\mathrm{Gap}(\widehat{w})] \le 32\left(\frac{D^2}{8k}\right)^{\frac{1 + \nu}{2}} L_\nu + \frac{32 D}{\sqrt{8k}}\sigma + \frac{2 D^2 L_0}{k}.$$
- **Note**:
  1. As in Section 3.1, $\sum_{i=0}^k w_i$ sums $k + 1$ iterates in $Q$; dividing by $k$ instead of $k + 1$ leaves $Q$ for $k \ge 1$ when $Q$ is bounded away from the origin and makes $\mathbb{E}[\mathrm{Gap}(\widehat{w})]$ exceed the stated right-hand side.
  2. In passing from the fixed-comparator inequality in Equation (35) (for deterministic $y \in Q$) to the strong expected restricted gap $\mathbb{E}[\max_{y \in Q} \langle g(y), \widehat{w}_k - y \rangle]$ in Equation (37), the maximizer $y^*(\omega) \in Q$ depends on the random trajectory, so $\mathbb{E}[\langle g(w_i, \xi_{w_i}) - g(w_i), w_i - y^*(\omega) \rangle]$ does not vanish; decomposing $w_i - y = (w_i - z_0) - (y - z_0)$ contributes an additional martingale-difference term $\frac{D \sigma}{\sqrt{k + 1}}$ alongside $\frac{2 D^2 \mathbb{E}[L_{k+1}]}{k + 1}$, and combining with the amended Lemma 4 bound yields constants $(16, 33, 2)$ over $k + 1$ (with $\mathbb{E}[L_0] \le \|g(z_0)\| + \sigma$ when $L_0$ is sampled).
- **Lean counterexample** (`Papers/arxiv_2407_17519/StochasticUMPConvergence.lean`):
  - `Papers.arxiv_2407_17519.exists_counterexample_paper_theorem2`: on $Q = [100, 101] \times \{0\} \subset \mathbb{R}^2$ at $k = 1$ with $D = 1$, $z_0 = (100, 0)$ minimizing $\frac{1}{2}\|u\|^2$ on $Q$, $\nu = 1/2 \in (0, 1)$, $L_\nu = 1$, $\sigma = 1$, $g(x) = (1, 0)$, and i.i.d. Rademacher oracle $g_{\mathrm{Stoch}}(x, b) = (1, \pm 1)$ satisfying $L_0 = \|g_{\mathrm{Stoch}}(z_0, \xi_0(\omega))\| = \sqrt{2}$ on every sample path, proves both that $\widehat{w} = \frac{1}{k}\sum_{i=0}^k w_i \notin Q$ for every $\omega$ and that $\mathbb{E}[\mathrm{Gap}(\widehat{w})] \ge 100$ strictly exceeds $32(D^2 / (8k))^{(1 + \nu)/2} L_\nu + \frac{32 D}{\sqrt{8k}}\sigma + \frac{2 D^2 L_0}{k}$.
- **Amended statements** (`Papers/arxiv_2407_17519/StochasticUMPConvergence.lean`):
  - Fixed-comparator and modular bounds: `Papers.arxiv_2407_17519.integral_avg_inner_stochUMPW_le` and `Papers.arxiv_2407_17519.integral_viGap_stochUMPAvg_le_of_expected_L`:
    $$\mathbb{E}[\mathrm{Gap}(\widehat{w}_k)] \le \frac{2 D^2 \mathbb{E}[L_{k+1}]}{k + 1} + \frac{D \sigma}{\sqrt{k + 1}}.$$
  - Explicit convergence rates across all $\nu \in [0, 1]$ and all $k \in \mathbb{N}$: `Papers.arxiv_2407_17519.integral_viGap_stochUMPAvg_le`, `Papers.arxiv_2407_17519.integral_viGap_stochUMPAvg_init_le`, and `Papers.arxiv_2407_17519.integral_viGap_stochUMPAvg_init_le_norm_add_sigma`:
    $$\mathbb{E}[\mathrm{Gap}(\widehat{w}_k)] \le \frac{16 D^{1 + \nu} L_\nu}{(k + 1)^{\frac{1 + \nu}{2}}} + \frac{33 D \sigma}{\sqrt{k + 1}} + \frac{2 D^2 \mathbb{E}[L_0]}{k + 1}.$$

## Source & Attribution

- **Title**: *Universal methods for variational inequalities: deterministic and stochastic cases*
- **Author(s)**: Anton Klimza, Alexander Gasnikov, Fedor Stonyakin, Mohammad Alkousa
- **Copyright**: Copyright © 2024 Anton Klimza, Alexander Gasnikov, Fedor Stonyakin, and Mohammad Alkousa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17519v2 (`arXiv:2407.17519v2`, submitted 2024-07-17, updated 2024-10-03; canonical identifier https://arxiv.org/abs/2407.17519); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (formalization code licensed under Apache-2.0; see `formalization.yaml`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, examples, assumptions, algorithms, lemmas, convergence theorems, and iteration-complexity bounds in Sections 1–3 and Section 5 of `arXiv:2407.17519v2` (`cas-sc-template.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external assumptions.

- **Empirical section outside formal scope**: Section 4 (Numerical experiments, lines 789–820) reports empirical PyTorch ResNet-18 training and validation loss curves on CIFAR-10 and contains no mathematical definitions, lemmas, or theorems.
- **Generality across Hölder exponents $\nu \in [0, 1]$**: While Lemmas 2 and 4 and Theorems 1 and 2 in `arXiv:2407.17519v2` restrict the Hölder exponent to $\nu \in (0, 1)$ (so that the concave maximization proof avoids division by $1 - \nu = 0$ and $\nu = 0$), the formalized step-size and convergence theorems hold uniformly across the full closed interval $\nu \in [0, 1]$, covering bounded-variation ($\nu = 0$), intermediate Hölder ($\nu \in (0, 1)$), and Lipschitz ($\nu = 1$) monotone operators in a single unified statement.
- **Statement adjustments**: Several formulas in Section 3 divide $(k + 1)$-term sums $\sum_{i=0}^k$ by $k$, omit the initial step-size scale $L_0$ in finite-iteration bounds, invoke an invalid parallelogram lower bound $R \ge D^2 / 2$, or omit the first proximal step's oracle noise and random-comparator martingale term in the stochastic case. Each adjustment is documented in `## Formalization Notes` alongside a compiling Euclidean counterexample satisfying all standing assumptions of the paper and the corresponding amended theorem.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2407_17519` across the five modules under `Papers/arxiv_2407_17519/`. All lemma citations below use the compiled lemma numbering of the manuscript (where the mixed-power sequence lemma on lines 610–664 compiles as Lemma 3 and the stochastic step-size bound on lines 669–776 compiles as Lemma 4).

| Source section (`cas-sc-template.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 (Preliminaries and Problem Statement, lines 201–278) | `Papers/arxiv_2407_17519/Preliminaries.lean` | Positive part `posPart`; diameter bound `IsDiameterBounded`; monotone and $(\nu, L_\nu)$-Hölder operators `IsMonotoneOn`, `IsHolderOn`; Minty and Stampacchia variational inequalities `IsMintyVISolution`, `IsStampacchiaVISolution`, Minty equivalence `isMintyVISolution_iff_isStampacchiaVISolution`, and compact-convex existence `exists_isStampacchiaVISolution`, `exists_isMintyVISolution`; Examples 1–3 (`isStampacchiaVISolution_iff_isMinOn`, `IsSaddlePoint`, `saddleOperatorEuclidean`, `isStampacchiaVISolution_saddleOperatorEuclidean_iff`, `fixedPointOp`, `isStampacchiaVISolution_fixedPointOp_of_isFixedPt`, `isStampacchiaVISolution_univ_fixedPointOp_iff`); restricted gap `viGap` and $\varepsilon$-solutions `IsApproxVISolution`; unbiased bounded-variance stochastic oracle `IsStochasticVIOracle`; 2D witness `exists_preliminaries_witness_fin2`. |
| Section 3, Lemma 1 (lines 306–327) & Section 3.2, Lemma 3 (lines 610–664) | `Papers/arxiv_2407_17519/ProximalStep.lean` | Proximal subproblem objective `proxSubproblemObj` and $L_k$-strong convexity `strongConvexOn_proxSubproblemObj`, `strongConvexOn_proxSubproblemObj_operator`; optimality inequality `proxSubproblemObj_ge_add_half_norm_sq_of_isMinOn`; Borel-measurable proximal selector `proxMin`, `isMinOn_proxMin`, `measurable_proxMin`; adaptive step-size update `umpNextL` and one-step Lyapunov bounds `ump_one_step_lyapunov_of_isMinOn`, `mul_umpNextL_sub_le_of_isMinOn`; mixed-power sequence bound `seq_le_rpow_sum_add_rpow_sum_add`, `seq_le_rpow_sum_add_rpow_sum_add_of_pos`; scalar Hölder-quadratic bounds `two_mul_holder_sub_quad_le`, `two_mul_holder_add_noise_sub_quad_le`. |
| Section 3.1, Algorithm 1, Lemma 2, and Theorem 1 (lines 286–546) & Section 5 (lines 824–827) | `Papers/arxiv_2407_17519/DeterministicUMP.lean` | Deterministic UMP recurrence `umpIterGen`, `umpZ`, `umpW`, `umpL` and $(k + 1)$-point ergodic average `umpAvg`; ergodic gap bound `viGap_umpAvg_le_of_isHolderOn`; adaptive step-size bound `umpL_le` across $\nu \in [0, 1]$; universal convergence rate `ump_viGap_rate`, asymptotic convergence `tendsto_viGap_umpAvg_zero`, and $\varepsilon$-complexity bounds `ump_isApproxVISolution_of_ge`, `ump_isApproxVISolution_of_sInf_le`; counterexamples `exists_counterexample_paper_lemma2`, `exists_R_neg_in_paper_lemma2_proof`, `exists_counterexample_paper_theorem1`; 2D witness `exists_deterministicUMP_witness_fin2`. |
| Section 3.2, Algorithm 2 & Lemma 4 (lines 548–776) | `Papers/arxiv_2407_17519/StochasticUMP.lean` | Stochastic UMP recurrence `stochUMPInitL`, `stochUMPIter`, `stochUMPZ`, `stochUMPL`, `stochUMPW` and $(k + 1)$-point ergodic average `stochUMPAvg`; finite-history factorization, joint Borel measurability, and stream independence (`measurable_stochUMPW`, `measurable_viGap_stochUMPAvg`, `indepFun_stochUMPW_noise`); conditioned oracle variance and orthogonality bounds; samplewise and expected adaptive step-size bounds `stochUMPL_le_samplewise`, `integrable_stochUMPL`, `integral_stochUMPL_le`, `integral_stochUMPL_init_le`, `integral_stochUMPL_init_le_norm_add_sigma` across $\nu \in [0, 1]$ with automatic Bochner integrability. |
| Section 3.2, Theorem 2 (lines 567–605, 778–785) & Section 5 (lines 829–832) | `Papers/arxiv_2407_17519/StochasticUMPConvergence.lean` | Samplewise stochastic Lyapunov sum `sum_inner_stochUMPW_sub_le`; expected weak comparator bound `integral_avg_inner_stochUMPW_le` and modular expected restricted-gap bound `integral_viGap_stochUMPAvg_le_of_expected_L`; finite-time expected convergence rates `integral_viGap_stochUMPAvg_le`, `integral_viGap_stochUMPAvg_init_le`, `integral_viGap_stochUMPAvg_init_le_norm_add_sigma` and asymptotic convergence `tendsto_integral_viGap_stochUMPAvg_zero`, `tendsto_integral_viGap_stochUMPAvg_init_zero` across $\nu \in [0, 1]$; counterexamples `exists_counterexample_paper_lemma3`, `exists_counterexample_paper_theorem2`; 2D witness `exists_stochasticUMP_witness_fin2`. |

## Highlights of Main Formalized Results

1. **Deterministic Universal Mirror Proximal convergence (`DeterministicUMP.lean`)**:
   For any nonempty compact convex $Q \subseteq \mathbb{R}^n$ bounded in diameter by $D > 0$, initial point $z_0 \in Q$, and monotone $(\nu, L_\nu)$-Hölder operator $g$ with $\nu \in [0, 1]$, the $(k + 1)$-point ergodic average $\widehat{w}_k = \frac{1}{k + 1}\sum_{i=0}^k w_i \in Q$ (`umpAvg`) satisfies for all $k \in \mathbb{N}$:
   $$L_{k+1} \le 4\left(\frac{k + 1}{D^2}\right)^{\frac{1 - \nu}{2}} L_\nu + \|g(z_0)\| \quad (\text{`umpL\_le`}),$$
   $$\mathrm{Gap}(\widehat{w}_k) \le \frac{8 L_\nu D^{1 + \nu}}{(k + 1)^{\frac{1 + \nu}{2}}} + \frac{2 D^2 \|g(z_0)\|}{k + 1} \quad (\text{`ump\_viGap\_rate`}),$$
   attaining $\mathrm{Gap}(\widehat{w}_k) \le \varepsilon$ unconditionally whenever $k$ meets the infimum complexity bound over all Hölder exponents $\nu \in [0, 1]$ (`ump_isApproxVISolution_of_sInf_le`).

2. **Stochastic Universal Mirror Proximal convergence (`StochasticUMP.lean`, `StochasticUMPConvergence.lean`)**:
   Under an unbiased stochastic oracle $g(\cdot, \xi)$ with variance at most $\sigma^2$ (`IsStochasticVIOracle`) and independent identically distributed oracle draws, Bochner integrability of $L_k$ and $\mathrm{Gap}(\widehat{w}_k)$ is proved automatically without auxiliary integrability assumptions. For every $\nu \in [0, 1]$ and $k \in \mathbb{N}$, the $(k + 1)$-point ergodic average $\widehat{w}_k \in Q$ (`stochUMPAvg`) with sampled initial step size $L_0 = \|g(z_0, \xi_0)\|$ (`stochUMPInitL`) satisfies:
   $$\mathbb{E}[L_{k+1}] \le 8\left(\frac{k + 1}{D^2}\right)^{\frac{1 - \nu}{2}} L_\nu + \frac{16\sqrt{k + 1}}{D}\sigma + \|g(z_0)\| + \sigma \quad (\text{`integral\_stochUMPL\_init\_le\_norm\_add\_sigma`}),$$
   $$\mathbb{E}[\mathrm{Gap}(\widehat{w}_k)] \le \frac{16 D^{1 + \nu} L_\nu}{(k + 1)^{\frac{1 + \nu}{2}}} + \frac{33 D \sigma}{\sqrt{k + 1}} + \frac{2 D^2 (\|g(z_0)\| + \sigma)}{k + 1} \quad (\text{`integral\_viGap\_stochUMPAvg\_init\_le\_norm\_add\_sigma`}),$$
   with $\lim_{k \to \infty} \mathbb{E}[\mathrm{Gap}(\widehat{w}_k)] = 0$ (`tendsto_integral_viGap_stochUMPAvg_init_zero`).

3. **Concrete two-dimensional intended-domain witnesses**:
   `exists_preliminaries_witness_fin2`, `exists_deterministicUMP_witness_fin2`, and `exists_stochasticUMP_witness_fin2` instantiate all hypotheses jointly on the closed unit disk in `EuclideanSpace ℝ (Fin 2)` using the genuinely non-Lipschitz $(1/2, 3)$-Hölder non-symmetric monotone operator $g(x_0, x_1) = (\sqrt{x_0 + 1} - x_1, x_0)$ and an infinite-horizon i.i.d. Rademacher stochastic oracle on `(ℕ → Bool, Measure.infinitePi (fun _ ↦ unifBool))`.
