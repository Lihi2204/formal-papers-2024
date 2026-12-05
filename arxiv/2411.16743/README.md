# Accelerated Bregman Gradient Methods for Relatively Smooth and Relatively Lipschitz Continuous Minimization Problems (`arXiv:2411.16743`)

Formalization in Lean 4 of Sections 2–5 of O. S. Savchuk, M. S. Alkousa, A. S. Shushko, A. A.
Vyguzov, F. S. Stonyakin, D. A. Pasechnyuk, and A. V. Gasnikov, *"Accelerated Bregman gradient
methods for relatively smooth and relatively Lipschitz continuous minimization problems"*,
`arXiv:2411.16743` (`v1`, `main.tex`, submitted 2024-11-23). All
definitions, algorithms, lemmas, propositions, theorems, corollaries, and remarks in Sections 2–5
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All statements below refer to the compiled LaTeX source `main.tex`
of `arXiv:2411.16743` (`v1`, submitted 2024-11-23). Each mathematical discrepancy has been verified
against a compiling counterexample on genuine real carriers in
[`Papers/arxiv_2411_16743/ErrataCounterexamples.lean`](Papers/arxiv_2411_16743/ErrataCounterexamples.lean), and the
sharp amended statements are proved under standard Lean axioms in
[`Papers/arxiv_2411_16743/AccBPGM.lean`](Papers/arxiv_2411_16743/AccBPGM.lean),
[`Papers/arxiv_2411_16743/AIBM.lean`](Papers/arxiv_2411_16743/AIBM.lean), and
[`Papers/arxiv_2411_16743/Defs.lean`](Papers/arxiv_2411_16743/Defs.lean).

### 1. Missing factor of `2` on the inexactness term in Lemma 4.4 (Eq. (42)) and Theorem 4.5 (Eq. (46))

- **Location**: Section 4.2, Lemma 4.4 (Eq. (42), `main.tex:654–698`) and
  Theorem 4.5 (Eq. (46), `main.tex:702–775`).
- **Printed statement**:
  - Eq. (42) states
    $$\frac{1}{\theta_k^\gamma}(f(x_{k+1}) - f(x)) + L_{k+1} V(x, z_{k+1}) \le \frac{1 - \theta_k}{\theta_k^\gamma}(f(x_k) - f(x)) + L_{k+1} V(x, z_k) + \frac{\delta}{\theta_k^\gamma}.$$
  - Eq. (46) states
    $$f(x_N) - f(x_*) \le 2 L \left(\frac{\gamma}{\gamma + N - 1}\right)^\gamma V(x_*, x_0) + \bigl(2(N - 1)L + 1\bigr)\delta.$$
- **Note**: Unlike Algorithm 2 (`AccBPGM-1`), whose analysis applies the $(\delta, L)$-oracle
  upper bound directly to $f(x_{k+1})$, Algorithm 3 (`AccBPGM-2`, line 8, `main.tex:645`)
  verifies the adaptive line-search exit inequality on the inexact oracle value
  $f_\delta(x_{k+1})$:
  $$f_\delta(x_{k+1}) \le f_\delta(y_k) + \langle \nabla f_\delta(y_k), x_{k+1} - y_k \rangle + L_{k+1} V(x_{k+1}, y_k) + \delta.$$
  By Definition 2.5 (Eq. (16)) at $x = y = x_{k+1}$, one has
  $f(x_{k+1}) \le f_\delta(x_{k+1}) + \delta$. Combining the two inequalities produces $2\delta$
  rather than $\delta$ (just as in Lemma 3.4, Eq. (24), `main.tex:336–337`).
- **Counterexample**: [`erratum_accBPGM2_counterexample`](Papers/arxiv_2411_16743/ErrataCounterexamples.lean) constructs
  $Q = \mathbb{R}$, $d(x) = \frac{1}{2}x^2$, $f(x) = \frac{3}{2}x^2$ ($4$-relatively smooth with
  minimizer $x_* = 0$), a $(1, 4)$-inexact oracle $(f_\delta, g_\delta)$ with $\delta = 1$, and a
  valid `AccBPGM-2` trajectory ($\gamma = 2$, $L_1 = \frac{1}{2} < 2L$, $x_0 = 0$, $x_1 = 1$)
  for which printed Eq. (42) at $k = 0$ evaluates to $\frac{7}{4} \le 1$ (false) and
  printed Eq. (46) at $N = 1$ evaluates to $\frac{3}{2} \le 1$ (false).
- **Amended statements**: Proved in [`accBPGM2_one_step`](Papers/arxiv_2411_16743/AccBPGM.lean) (with $2\delta / \theta_k^\gamma$)
  and [`accBPGM2_convergence`](Papers/arxiv_2411_16743/AccBPGM.lean) (with $2(2(N - 1)L + 1)\delta$).

### 2. Missing factor of `2` on the inexactness term in Lemma 5.2, Corollary 5.3, Theorem 5.4, and Remark 3

- **Location**: Section 5, Lemma 5.2 (`main.tex:917–988`), Corollary 5.3 (`main.tex:991–1021`),
  Theorem 5.4 (`main.tex:1025–1083`), and Remark 3 (`main.tex:1085–1090`).
- **Printed statement**:
  - Lemma 5.2 states $A_k f(y_k) - E_k \le \Psi_k^*$ with
    $E_k = \sum_{i=0}^k B_i \delta_i$.
  - Corollary 5.3 states
    $f(y_k) - f(x_*) \le \frac{d(x_*)}{A_k} + \frac{1}{A_k} \sum_{i=0}^k B_i \delta_i$.
  - Theorem 5.4 states
    $$f(y_k) - f(x_*) \le \frac{16 R_0}{(k + 2)^{(p - 1)(\gamma - 1) + 1}} \left(\max_{0 \le i \le k} L_i\right) + (k + 2p)^{p - 1}\left(\max_{0 \le i \le k} \delta_i\right).$$
- **Note**: In Algorithm 4 (lines 3 and 10, `main.tex:895, 902`), the
  line-search exit inequalities bound $f_{\delta_0}(y_0)$ and $f_{\delta_k}(w_k)$ with additive
  tolerance $\delta_0$ and $\delta_k$. Passing from $f_{\delta_0}(y_0)$ to $f(y_0)$ at `main.tex:931`
  and from $f_{\delta_k}(w_k)$ to $f(w_k)$ at `main.tex:980` via $f(u) \le f_{\delta_i}(u) + \delta_i$
  adds a second $B_i \delta_i$ at each step $i$, giving $2 E_k = 2 \sum_{i=0}^k B_i \delta_i$ in
  Lemma 5.2 and Corollary 5.3, and $2(k + 2p)^{p - 1} \max_{0 \le i \le k} \delta_i$ in Theorem 5.4
  and Remark 3.
- **Counterexample**: [`erratum_aibm_counterexample`](Papers/arxiv_2411_16743/ErrataCounterexamples.lean) constructs
  $Q = \mathbb{R}$, $d(x) = \frac{1}{2}x^2$, $f(x) = \frac{3}{2}x^2$ ($4$-relatively smooth with
  minimizer $x_* = 0$), a $(1, 4)$-inexact oracle with $\delta_k = 1$, and a valid `AIBM`
  trajectory ($p = 1$, $\gamma = 2$, $L_k = \frac{1}{2}$, $\alpha_0 = B_0 = A_0 = 2$, $x_0 = 0$,
  $y_0 = z_0 = 1$) for which at $k = 0$ printed Lemma 5.2 evaluates to
  $3 \le -\frac{3}{4}$ (false), printed Corollary 5.3 evaluates to $\frac{3}{2} \le 1$
  (false), and printed Theorem 5.4 with $R_0 = 0$ evaluates to $\frac{3}{2} \le 1$ (false).
- **Amended statements**: Proved in [`aibm_psiStar_lower_bound`](Papers/arxiv_2411_16743/AIBM.lean),
  [`aibm_psiStar_lower_bound_zero`](Papers/arxiv_2411_16743/AIBM.lean), [`aibm_adaptive_estimate`](Papers/arxiv_2411_16743/AIBM.lean),
  [`aibm_convergence`](Papers/arxiv_2411_16743/AIBM.lean), and [`aibm_euclidean_rate`](Papers/arxiv_2411_16743/AIBM.lean).

### 3. Sign typos in the generalized Kullback–Leibler divergence (Eq. (8), `main.tex:155–157`)

- **Location**: Section 2.1, item 2 (Eq. (8), `main.tex:155–158`) and Example 2.8 (`main.tex:247–250`).
- **Printed statement**: $d(x) = -\sum_{i=1}^n x_i \ln(x_i)$ and
  $V_{\mathrm{KL}}(x, y) = \sum_{i=1}^n \bigl(x_i \ln(x_i / y_i) - x_i - y_i\bigr)$.
- **Note**: With the minus signs on $d(x)$ and $y_i$, $d$ is concave rather than $1$-strongly
  convex on the simplex and $V_{\mathrm{KL}}(x, x) = -2\sum_{i=1}^n x_i \ne 0$. With the standard
  convex entropic potential $d(x) = \sum_{i=1}^n x_i \ln(x_i)$, the induced Bregman divergence is
  $V_{\mathrm{KL}}(x, y) = \sum_{i=1}^n \bigl(x_i \ln(x_i / y_i) - x_i + y_i\bigr)$, which
  satisfies $V_{\mathrm{KL}}(x, x) = 0$ and agrees with $\sum_{i=1}^n x_i \ln(x_i / y_i)$ on the
  probability simplex $\Delta_n$.
- **Counterexample and formalization**: [`erratum_printed_kl_counterexample`](Papers/arxiv_2411_16743/ErrataCounterexamples.lean)
  verifies $V_{\mathrm{KL,printed}}((1), (1)) = -2$ and non-convexity of $-x \ln x$ on
  $\mathbb{R}_{++}^1$; [`generalizedKLDiv`](Papers/arxiv_2411_16743/Defs.lean), [`generalizedKLDiv_self`](Papers/arxiv_2411_16743/Defs.lean), and
  [`generalizedKLDiv_eq_relativeEntropyDiv`](Papers/arxiv_2411_16743/Defs.lean) formalize the repaired divergence.

### 4. Algorithm 4 initialization and normalization

- **Initial mirror point $z_0 = y_0$ (`main.tex:894, 897, 941`)**: Line 2 of Algorithm 4 sets
  $z_0 = x_0$ before Line 5 computes $y_0 = \arg\min_{x \in Q} \Psi_0(x)$, whereas the $k = 1$
  induction step of Lemma 5.2 (`main.tex:941`) invokes Lemma 5.1 (Eq. (54)) at
  $z_0$, requiring $z_0 = y_0 = \arg\min_{x \in Q} \Psi_0(x)$ (as in Algorithm 1 of Kamzolov,
  Gasnikov, and Dvurechensky 2021). [`AIBMIterates`](Papers/arxiv_2411_16743/AIBM.lean) records `hz0_eq : z 0 = y 0` so
  $z_k = \arg\min_{x \in Q} \Psi_k(x)$ holds uniformly for all $k \ge 0$.
- **Normalization $d(x_0) = 0$ (`main.tex:930, 1026`)**: At $k = 0$ (`main.tex:930`), the step
  $d(y_0) + \alpha_0 l_{\delta_0}(x_0, y_0) = \alpha_0 (L_0 V(y_0, x_0) + l_{\delta_0}(x_0, y_0))$
  uses $d(x_0) = 0$ together with first-order optimality of $x_0 = \arg\min_{x \in Q} d(x)$
  ($V(y_0, x_0) \le d(y_0) - d(x_0)$). [`aibm_psiStar_lower_bound`](Papers/arxiv_2411_16743/AIBM.lean) proves the bound
  $d(x_0) + A_k f(y_k) - 2 E_k \le \Psi_k^*$ without assuming $d(x_0) = 0$, while
  [`aibm_psiStar_lower_bound_zero`](Papers/arxiv_2411_16743/AIBM.lean), [`aibm_adaptive_estimate`](Papers/arxiv_2411_16743/AIBM.lean), and
  [`aibm_convergence`](Papers/arxiv_2411_16743/AIBM.lean) specialize to $d(x_0) = 0$ as stated in Theorem 5.4
  ($V(x_*, x_0) = d(x_*)$).

### 5. Step-size specialization and adaptive smoothness bound in Theorem 4.1 and Theorem 4.5

- **Canonical step-size sequence `alg.θ = canonicalTheta alg.γ`**: The printed statements of
  Theorem 4.1 (Eq. (34)) and Theorem 4.5 (Eq. (46)) assume $\theta_N \le \frac{\gamma}{N + \gamma}$
  for a sequence $\{\theta_k\}$ satisfying Eq. (33) / Eq. (41), namely
  $(1 - \theta_{k+1}) / \theta_{k+1}^\gamma \le 1 / \theta_k^\gamma$. In the paper's proofs
  (following Eq. (39) in Theorem 4.1 and Eq. (47) in Theorem 4.5), the derivation sets the
  canonical sequence $\theta_k = \frac{\gamma}{k + \gamma}$ from Lemma 4.2 to bound the ratios
  $\theta_{N-1} / \theta_k \le 1$ ($0 \le k \le N - 1$) and $\theta_{N-1} / \theta_{k+1} \le 1$
  ($0 \le k \le N - 2$), as well as $\theta_{N-1}^\gamma = \bigl(\frac{\gamma}{\gamma + N - 1}\bigr)^\gamma$;
  the single-index inequality $\theta_N \le \frac{\gamma}{N + \gamma}$ alone does not imply these
  bounds for $N \ge 2$ without monotonicity or the explicit canonical choice. Accordingly,
  [`accBPGM1_convergence`](Papers/arxiv_2411_16743/AccBPGM.lean) and [`accBPGM2_convergence`](Papers/arxiv_2411_16743/AccBPGM.lean) take
  `hθ : alg.θ = canonicalTheta alg.γ` (which satisfies Eq. (33) / Eq. (41) and antitonicity by
  [`canonicalTheta_spec`](Papers/arxiv_2411_16743/AccBPGM.lean)).
- **Explicit adaptive smoothness bound `alg.LSeq N ≤ 2 * L` in Theorem 4.5**: In the proof of
  Theorem 4.5, the backtracking search in Algorithm 3 together with $L_1 < 2L$ and Eq. (32) yields
  $L_N < 2L$. Because [`AccBPGM2Iterates`](Papers/arxiv_2411_16743/AccBPGM.lean) abstracts the line-search exit condition
  rather than fixing a doubling schedule, [`accBPGM2_convergence`](Papers/arxiv_2411_16743/AccBPGM.lean) takes
  `hLN : alg.LSeq N ≤ 2 * L` explicitly as a hypothesis (analogous to `hL_le` in
  [`adapFGM_convergence`](Papers/arxiv_2411_16743/AdapFGM.lean), Theorem 3.1).

## Source & Attribution

- **Title**: *Accelerated Bregman gradient methods for relatively smooth and relatively Lipschitz continuous minimization problems*
- **Author(s)**: O. S. Savchuk, M. S. Alkousa, A. S. Shushko, A. A. Vyguzov, F. S. Stonyakin, D. A. Pasechnyuk, A. V. Gasnikov
- **Copyright**: Copyright © 2024 O. S. Savchuk, M. S. Alkousa, A. S. Shushko, A. A. Vyguzov, F. S. Stonyakin, D. A. Pasechnyuk, A. V. Gasnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16743 (`arXiv:2411.16743` `v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Foundations (`PaperLib/Optimization/FirstOrder/TriangularScaling.lean`, `Papers/arxiv_2411_16743/Defs.lean`)**:
  Formalizes the constrained convex minimization setup Eq. (1) over a
  closed convex subset `Q` of a real normed vector space `E`, Bregman divergence (Definition 2.1, Eq. (7)),
  relative smoothness (Definition 2.2, Eq. (10)), Euclidean, entropic/Kullback–Leibler
  (Eq. (8)), and log-barrier/Itakura–Saito (Eq. (9)) potentials,
  the Poisson inverse (Example 2.3, Eq. (12)) and D-optimal design (Example 2.4, Eq. (13)) objectives,
  first-order `(δ, L)`-inexact oracles (Definition 2.5, Eq. (16)), the triangular scaling property
  (Definition 2.6, Eq. (17)), and the convex/linear Bregman three-point proximal inequality (Lemma 3.2).
- **Section 3 (`Papers/arxiv_2411_16743/AdapFGM.lean`)**:
  Formalizes the Adaptive Fast Gradient Method with Inexact Oracle (`AdapFGM`, Algorithm 1,
  Eqs. (18)–(22)), quadratic growth of cumulative step-size weights (Lemma 3.3),
  the one-step energy inequality (Lemma 3.4, Eq. (24)), the $O(1 / (N + 1)^2)$ convergence
  rate with accumulated oracle error (Theorem 3.1, Eq. (23)), and universality for
  relatively Lipschitz continuous problems (Remark 1, Eq. (31)).
- **Section 4 (`Papers/arxiv_2411_16743/AccBPGM.lean`)**:
  Formalizes non-adaptive `AccBPGM-1` (Algorithm 2, Eq. (33)) and adaptive `AccBPGM-2`
  (Algorithm 3, Eq. (41)), the canonical step-size sequence
  $\theta_k = \gamma / (k + \gamma)$ (Lemma 4.2), one-step Lyapunov bounds and
  convergence rates (Lemma 4.3 Eq. (35), Theorem 4.1 Eq. (34), amended Lemma 4.4
  Eq. (42), and amended Theorem 4.5 Eq. (46)), and universality for relatively
  Lipschitz continuous problems (Remark 2, Eq. (49)).
- **Section 5 (`Papers/arxiv_2411_16743/AIBM.lean`)**:
  Formalizes the accumulated affine model $\Psi_k$ (Eq. (53)), Lemma 5.1
  (Eq. (54)), the Adaptive Intermediate Bregman Method (`AIBM`, Algorithm 4, Eq. (52)),
  amended Lemma 5.2, amended Corollary 5.3, the power-integral step-size bound, amended Theorem 5.4,
  and Remarks 3–5 (Euclidean specialization, variable-`p` update rule Algorithm 5, and
  exact-oracle specialization).
- **Statement Discrepancies (`## Formalization Notes`, `Papers/arxiv_2411_16743/ErrataCounterexamples.lean`)**:
  Documents and provides compiling counterexamples on $\mathbb{R}$ for the missing factor of $2$
  on the inexactness terms in Lemma 4.4, Theorem 4.5, Lemma 5.2, Corollary 5.3, Theorem 5.4, and
  Remark 3, as well as the sign typos in Eq. (8). Section 6
  presents empirical plots on random Poisson inverse problem
  instances and contains no mathematical theorems.

## Module Map

- [`Papers/arxiv_2411_16743.lean`](Papers/arxiv_2411_16743/) — root export module for `Papers.arxiv_2411_16743`.
- [`Papers/arxiv_2411_16743/Defs.lean`](Papers/arxiv_2411_16743/Defs.lean) — Section 2 definitions/examples and Lemma 3.2.
- [`Papers/arxiv_2411_16743/AdapFGM.lean`](Papers/arxiv_2411_16743/AdapFGM.lean) — Section 3 (`AdapFGM`, Theorem 3.1, Lemmas 3.3–3.4, Remark 1).
- [`Papers/arxiv_2411_16743/AccBPGM.lean`](Papers/arxiv_2411_16743/AccBPGM.lean) — Section 4 (`AccBPGM-1`, `AccBPGM-2`, Theorem 4.1, Lemmas 4.2–4.4, Theorem 4.5, Remark 2).
- [`Papers/arxiv_2411_16743/AIBM.lean`](Papers/arxiv_2411_16743/AIBM.lean) — Section 5 (`AIBM`, Lemmas 5.1–5.2, Corollary 5.3, Theorem 5.4, Remarks 3–5).
- [`Papers/arxiv_2411_16743/ErrataCounterexamples.lean`](Papers/arxiv_2411_16743/ErrataCounterexamples.lean) — compiling counterexamples for `## Formalization Notes`.
- [`PaperLib/Optimization/FirstOrder/TriangularScaling.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/TriangularScaling.lean) — general triangular scaling property, first-order inexact Bregman oracles, and convex Bregman three-point proximal inequality.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Eq. (1) (`main.tex:102`) | `Papers.arxiv_2411_16743.BregmanProblem` |
| Definition 2.1, Eq. (7) (`main.tex:141`) | `Papers.arxiv_2411_16743.bregmanDiv`, `bregmanDiv_ge_half_norm_sq` |
| Bregman examples & Eqs. (8)–(9) (`main.tex:150–163`) | `euclideanProxPotential`, `entropicProxPotential`, `relativeEntropyDiv`, `generalizedKLDiv`, `logBarrierPotential`, `itakuraSaitoDiv` |
| Definition 2.2, Eq. (10) (`main.tex:165`) | `Papers.arxiv_2411_16743.IsPaperRelativelySmoothOn` |
| Example 2.3, Eq. (12) (`main.tex:179`) | `Papers.arxiv_2411_16743.poissonInverseObj` |
| Example 2.4, Eq. (13) (`main.tex:187`) | `Papers.arxiv_2411_16743.dOptimalDesignObj` |
| Definition 2.5, Eq. (16) (`main.tex:216`) | `Optimization.IsInexactBregmanOracleOn`, `Papers.arxiv_2411_16743.IsInexactOracle`, `oracleLin` |
| Definition 2.6, Eq. (17) (`main.tex:225`) | `Optimization.HasTriangularScalingOn`, `Papers.arxiv_2411_16743.HasTriangularScaling`, `hasTriangularScaling_euclidean`, `hasTriangularScaling_jointly_convex` |
| Algorithm 1, Eqs. (18)–(22) (`main.tex:263`) | `Papers.arxiv_2411_16743.AdapFGMIterates` |
| Theorem 3.1, Eq. (23) (`main.tex:293`) | `Papers.arxiv_2411_16743.adapFGM_convergence` |
| Lemma 3.2 (`main.tex:304`) | `Optimization.bregman_three_point_convex_prox_le`, `Papers.arxiv_2411_16743.bregman_three_point_convex_min`, `bregman_three_point_linear_min` |
| Lemma 3.3 (`main.tex:315`) | `Papers.arxiv_2411_16743.adapFGM_A_growth` |
| Lemma 3.4, Eq. (24) (`main.tex:327`) | `Papers.arxiv_2411_16743.adapFGM_one_step` |
| Remark 1, Eq. (31) (`main.tex:440`) | `Papers.arxiv_2411_16743.IsPaperRelativelyLipschitzOn`, `adapFGM_universal_relLipschitz` |
| Linearization sandwich, Eq. (32) (`main.tex:501`) | `Papers.arxiv_2411_16743.oracleLin_sandwich` |
| Algorithm 2, Eq. (33) (`main.tex:509`) | `Papers.arxiv_2411_16743.AccBPGM1Iterates` |
| Theorem 4.1, Eq. (34) (`main.tex:528`) | `Papers.arxiv_2411_16743.accBPGM1_convergence` |
| Lemma 4.2, Eq. (33) (`main.tex:537`) | `Papers.arxiv_2411_16743.canonicalTheta`, `canonicalTheta_spec` |
| Lemma 4.3, Eq. (35) (`main.tex:541`) | `Papers.arxiv_2411_16743.accBPGM1_one_step` |
| Algorithm 3, Eq. (41) (`main.tex:630`) | `Papers.arxiv_2411_16743.AccBPGM2Iterates` |
| Lemma 4.4, Eq. (42) (`main.tex:654`) | `Papers.arxiv_2411_16743.accBPGM2_one_step` (repaired) |
| Theorem 4.5, Eq. (46) (`main.tex:702`) | `Papers.arxiv_2411_16743.accBPGM2_convergence` (repaired) |
| Remark 2, Eq. (49) (`main.tex:779`) | `Papers.arxiv_2411_16743.IsRelativelyLipschitzOn`, `accBPGM2_universal_relLipschitz` |
| Estimate function, Eq. (53) (`main.tex:877`) | `Papers.arxiv_2411_16743.psiEst` |
| Lemma 5.1, Eq. (54) (`main.tex:883`) | `Papers.arxiv_2411_16743.psiEst_lower_bound` |
| Algorithm 4, Eq. (52) (`main.tex:890`) | `Papers.arxiv_2411_16743.AIBMIterates` |
| Lemma 5.2 (`main.tex:917`) | `Papers.arxiv_2411_16743.aibm_psiStar_lower_bound`, `aibm_psiStar_lower_bound_zero` (repaired) |
| Corollary 5.3 (`main.tex:991`) | `Papers.arxiv_2411_16743.aibm_adaptive_estimate` (repaired) |
| Theorem 5.4 (`main.tex:1025`) | `Papers.arxiv_2411_16743.aibm_alpha_sum_integral_bound`, `aibm_convergence` (repaired) |
| Remark 3 (`main.tex:1085`) | `Papers.arxiv_2411_16743.aibm_euclidean_rate` (repaired) |
| Remark 4, Algorithm 5 (`main.tex:1092`) | `Papers.arxiv_2411_16743.varPAIBMEstimate`, `VarPAIBMUpdate`, `varPAIBM_step_spec` |
| Remark 5 (`main.tex:1114`) | `Papers.arxiv_2411_16743.aibm_exact_oracle_rate` |
