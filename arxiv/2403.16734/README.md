# Anderson Acceleration Without Restart (`arXiv:2403.16734v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haishan Ye, Dachao Lin, Xiangyu Chang, and Zhihua Zhang, *"Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super Quadratic Convergence Rate"* (`arXiv:2403.16734v1`). All mathematical definitions, lemmas, propositions, theorems, and corollaries of the paper (Sections 1–4 and Appendix A) are formalized unconditionally inside `namespace Papers.arxiv_2403_16734` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super Quadratic Convergence Rate*
- **Author(s)**: Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang
- **Identifier**: `arXiv:2403.16734v1` (<https://arxiv.org/abs/2403.16734>); arXiv math.OC (2024)
- **Copyright**: Copyright © 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from `main.tex`. Mathematical definitions, theorem statements, and proofs were translated into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**:
  - **Section 2 (`Preliminaries`)**: Spectral and Frobenius matrix norms, PSD eigenvalues, $n$-step super quadratic convergence (`Definition 2.1`), Jacobian Lipschitz continuity (`Assumption 2.2`), root nondegeneracy (`Assumption 2.3`), and Broyden's update (`Definition 2.4`).
  - **Section 3 (`AA-I` for linear systems)**: Quasi-Newton `AA-I` updates, null-space and orthogonal-complement invariants, rank evolution (`Proposition 3.1`, including a counterexample and sharp repair to its rank-decrease equality), Frobenius-norm decay, and exact $n$-step finite termination (`Theorem 3.2`).
  - **Section 4.1 (`AAA` algorithm & Sherman–Morrison inverse)**: Adjusted Anderson Acceleration (`AAA`), `SR1`, greedy/random `AAA` (`Algorithm 1`), and Sherman–Morrison inverse update (including sign repair and counterexample for `main.tex:478`).
  - **Section 4.2 (`AAA` for linear systems)**: Kernel monotonicity (`Proposition 4.2`), one-step Frobenius residual reduction, and deterministic greedy and Gaussian random $n$-step convergence and expected error decay (`Theorem 4.3`).
  - **Section 4.3 (`AAA` for nonlinear equations) & Appendix A**: Nonlinear secant property (`Proposition 4.5`), one-step radius bound (`Lemma 4.7`), radius halving under initialization (`Lemma 4.8`), single-step greedy and random Gaussian conditional expectation bounds (`Lemma 4.9`), greedy and random high-probability radius contraction (`Lemma 4.10`), greedy Jacobian error bounds (`Lemma 4.11` Part 1), random Jacobian error bounds (`Lemma 4.11` Part 2, proved unconditionally and under halving for all $n \ge 1$ with explicit $c_1 = 8$), **Theorem 4.12 Parts 1 & 2**, $n$-step super quadratic convergence (`Remark 4.13`, greedy `IsNStepSuperQuadratic` and random asymptotic/in-probability convergence), refutation and sharp Wishart-based Gaussian repair of `Appendix Lemma A.1`, and non-degenerate $\mathbb{R}^2$ joint satisfiability witnesses for both greedy and random `AAA`.
- **Formalization notes & minor typographical notes**:
  - Four mathematical inaccuracies (in `Proposition 3.1`'s rank-decrease equality, the `main.tex:478` Sherman–Morrison sign, `Appendix Lemma A.1`, and the omitted $\sqrt{n}$ factor / chi-square tail regime at `main.tex:1085`, `1090`) have verified counterexamples and sharp repairs documented in [Formalization Notes](#formalization-notes).
  - **Assumption 2.2 norm convention**: The displayed inequality in `Assumption 2.2` of `main.tex` uses the Frobenius norm (`‖J(x) - J(x*)‖_F ≤ M ‖x - x*‖`), which matches `HasJacobianLipschitzAt` directly, whereas the preceding prose mentions the induced 2-norm.
  - Minor typographical index discrepancies in `main.tex` are harmonized directly in the definitions and proofs: `main.tex:1129` writes $(1 - 1/(4n+1))^k$ in the definition of $\rho'_t$ (corrected to power $t$ in `randomRateFactor`), `main.tex:1085` writes $M r_i$ inside the sum over $t$ ($M r_t$), `main.tex:1065` writes $s_k$ instead of $s_{k+j}$, and `main.tex:1071` sums $i = 0 \dots n$ instead of $0 \dots n-1$.
  - Section 5 presents empirical numerical experiments (regularized logistic regression and elastic net regression plots) and Section 6 is the prose conclusion.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv-2403.16734.lean](Papers/arxiv_2403_16734/) | Top-level public export module |
| [Defs.lean](Papers/arxiv_2403_16734/Defs.lean) | Spectral/Frobenius norms, PSD eigenvalues, `IsNStepSuperQuadratic` (`Definition 2.1`), `HasDifferentiableJacobian`, `HasJacobianLipschitzAt` (`Assumption 2.2`), `IsNondegenerateRoot` (`Assumption 2.3`), `AAIState`, `aaaUpdate`, `greedyDirection`, `greedyAAAIter`, `randomAAAIter`, `gaussSeqMeasure`, `greedyRateFactor`, `randomRateFactor` |
| [AAI.lean](Papers/arxiv_2403_16734/AAI.lean) | Section 3: null-space/orthogonality invariants, `Proposition 3.1` rank evolution & rank-decrease counterexample, Frobenius decay, and `Theorem 3.2` finite termination |
| [LinearAAA.lean](Papers/arxiv_2403_16734/LinearAAA.lean) | Sections 4.1–4.2: Sherman–Morrison inverse repair & counterexample, `Proposition 4.2`, and `Theorem 4.3` greedy & random Gaussian convergence |
| [NonlinearRadius.lean](Papers/arxiv_2403_16734/NonlinearRadius.lean) | Section 4.3: `Proposition 4.5`, `Lemma 4.7`, `Lemma 4.8`, `Lemma 4.9`, and `Lemma 4.10` Part 1 |
| [NonlinearTail.lean](Papers/arxiv_2403_16734/NonlinearTail.lean) | Section 4.3: `Lemma 4.10` Part 2, `Lemma 4.11` Part 1, deterministic matrix-norm bound for `Lemma 4.11` Part 2, and $\chi^2$ Gaussian norm tail bound |
| [GreedyMain.lean](Papers/arxiv_2403_16734/GreedyMain.lean) | Section 4.3: `Theorem 4.12` Part 1, `Remark 4.13` (`IsNStepSuperQuadratic`), and non-degenerate $\mathbb{R}^2$ greedy witness |
| [GaussianSmin.lean](Papers/arxiv_2403_16734/GaussianSmin.lean) | Random Gaussian block matrix law (`gaussBlockMatrix`), Wishart least-singular-value tail repair of `Appendix Lemma A.1`, Gaussian operator-norm upper tail, combined conditioning event, and `gauss_inv_sqrt_n_counterexample` |
| [RandomMain.lean](Papers/arxiv_2403_16734/RandomMain.lean) | Section 4.3: `Lemma 4.11` Part 2, `Theorem 4.12` Part 2, `Remark 4.13` asymptotic & in-probability super quadratic convergence, `lemma48_frobenius_sum_counterexample`, and non-degenerate $\mathbb{R}^2$ random witness |
| [Formalization Notes](#formalization-notes) | Counterexamples and sharp repairs for `Proposition 3.1`, `main.tex:478`, `Appendix Lemma A.1`, and `main.tex:1085` |

## Formalization Notes

Four mathematical inaccuracies were identified in `main.tex` (`arXiv:2403.16734v1`) during formalization. Each has a verified counterexample and sharp repair formalized under standard Lean axioms.

### 1. Strict Rank Decrease Claim in Proposition 3.1

- **Location**: `main.tex`, Section 3, `Proposition 3.1`, second displayed equation (lines 279–286, line 283).
- **Compiled statement**: Assuming $s_0, \dots, s_k$ are linearly independent ($s_i \notin \mathrm{range}(P_i)$), the paper states:
  $$\mathrm{rank}(B_k - J) = \mathrm{rank}(B_0 - J) - k.$$
- **Why it is false**: The `AA-I` update multiplies $B_i - J$ on the right by $I - \frac{s_i u_i^\top}{u_i^\top s_i}$ where $u_i = (I - P_i) s_i \neq 0$ (satisfying $u_i^\top s_i = u_i^\top u_i > 0$). Multiplying a rank-$r$ matrix $B_i - J$ on the right by the rank-$(n-1)$ oblique projection $I - \frac{s_i u_i^\top}{u_i^\top s_i}$ leaves the rank unchanged whenever the projection's image $\ker(u_i^\top)$ has trivial intersection with $\ker(B_i - J)$ — equivalently, whenever $u_i \notin \mathrm{range}((B_i - J)^\top)$ — even though $(B_i - J) s_i \neq 0$ and the subsequent iterates remain linearly independent.
- **Counterexample & sharp repair**:
  - Formalized in [AAI.lean](Papers/arxiv_2403_16734/AAI.lean): `aai_rank_dec_counterexample` constructs an explicit $2 \times 2$ `AAIState` trajectory with $J = I_2$, $b = 0$, $x_0 = (-2, -1)^\top$, and invertible $B_0 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, yielding $x_1 = (-1, 0)^\top$, $s_0 = (1, 1)^\top \notin \mathrm{range}(P_0) = \{0\}$, invertible $B_1 = \begin{pmatrix} 1/2 & 1/2 \\ 0 & 1 \end{pmatrix}$, $x_2 = (1, 0)^\top$, and $s_1 = (2, 0)^\top \notin \mathrm{range}(P_1) = \mathrm{span}\{(1, 1)^\top\}$; hence $s_0, s_1$ satisfy the linear-independence hypothesis of `Proposition 3.1` at $k = 1$ (with $B_m$ invertible for all $m$), yet $\mathrm{rank}(B_0 - J) = 1$ and $\mathrm{rank}(B_1 - J) = 1 \neq 0$.
  - Sharp repair: `aai_rank_le` proves $\mathrm{rank}(B_k - J) \le n - k$ and $\mathrm{rank}(B_k - J) \le \mathrm{rank}(B_0 - J)$, `aai_rank_eq` proves $\mathrm{rank}(B_k - J) = \mathrm{rank}(B_0 - J) - k$ when $(I - P_i) s_i \in \mathrm{range}((B_i - J)^\top)$ for all $i < k$, and `aai_rank_eq_of_isUnit` proves exact unit rank drop per step when $B_0 - J$ is nonsingular.

### 2. Sign Error in the Sherman–Morrison Inverse Formula for `AAA` (`main.tex:478`)

- **Location**: `main.tex`, Section 4.1, lines 476–480 (inverse update $B_{k+1}^{-1}$ for `AAA` at line 478).
- **Compiled statement**: For $B_{k+1} = B_k - \frac{(B_k - J) s_k s_k^\top (B_k - J)^\top (B_k - J)}{s_k^\top (B_k - J)^\top (B_k - J) s_k}$ with $R_k = B_k - J$ and $C_k = B_k^{-1}$, the text states:
  $$C_{k+1} = C_k + \frac{C_k (R_k s_k) \cdot (s_k^\top R_k^\top R_k C_k)}{s_k^\top R_k^\top R_k s_k + (s_k^\top R_k^\top R_k C_k)(R_k s_k)}.$$
- **Why it is false**: Applying the Sherman–Morrison formula $(B_k - u v^\top)^{-1} = C_k + \frac{C_k u v^\top C_k}{1 - v^\top C_k u}$ with $u = \frac{R_k s_k}{s_k^\top R_k^\top R_k s_k}$ and $v^\top = s_k^\top R_k^\top R_k$ yields $1 - v^\top C_k u$ in the denominator, so clearing denominators produces a **minus** sign (`-`) before $(s_k^\top R_k^\top R_k C_k)(R_k s_k)$, not a plus sign (`+`).
- **Counterexample & sharp repair**:
  - Formalized in [LinearAAA.lean](Papers/arxiv_2403_16734/LinearAAA.lean): `aaaInvUpdate_counterexample` exhibits a $1 \times 1$ instance ($J = 1$, $B_0 = 2$, $C_0 = 1/2$, $s = 1$) where $B_1 = 1$, the paper's formula `aaaInvUpdate` gives $2/3$, and $B_1 \cdot \mathrm{aaaInvUpdate}(C_0, R_0, s) = 2/3 \neq 1$ (`aaaUpdate_mul_aaaInvUpdate_discrepancy` establishes the general rank-one discrepancy).
  - Sharp repair: `aaaInvUpdateRepair` replaces the `+` sign in the denominator with `-`, and `aaaUpdate_mul_aaaInvUpdateRepair` / `aaaInvUpdateRepair_mul_aaaUpdate` prove $B_{k+1} B_{k+1}^{-1} = I$ and $B_{k+1}^{-1} B_{k+1} = I$ whenever $B_k C_k = I$ and the repaired denominator is nonzero.

### 3. False Singular Value Scaling $\varepsilon \sqrt{n}$ in Appendix Lemma A.1

- **Location**: `main.tex`, Appendix A, `Lemma A.1` (lines 1300–1307, Eq. at line 1304).
- **Compiled statement**: For an $n \times n$ random matrix $A$ with i.i.d. centered subgaussian rows whose entries have variance at least $1$, and every $\varepsilon > 0$, the displayed inequality writes:
  $$\mathbb{P}(s_n(A) \le \varepsilon \sqrt{n}) \le c_1 \varepsilon + c_2^n$$
  with constants $c_1 > 1$ and $c_2 \in (0, 1)$ depending only on the subgaussian parameter.
- **Why it is false**: In Theorem 1.2 of Rudelson and Vershynin (*Advances in Mathematics* 218(2), 2008, pp. 600–633), the least singular value concentrates on the scale $n^{-1/2}$, so the threshold is $\varepsilon / \sqrt{n}$, not $\varepsilon \sqrt{n}$. Even for a standard Gaussian matrix $A \sim \mathcal{N}(0, 1)^{n \times n}$, projecting the last row onto a unit vector in the kernel of the first $n - 1$ rows yields $\mathbb{P}(s_n(A) > t) \le 1 / t^2$; hence taking $\varepsilon = 1 / (4 c_1)$ and large $n$ so $\varepsilon \sqrt{n} \ge 2$ makes $\mathbb{P}(s_n(A) \le \varepsilon \sqrt{n}) \ge 3/4 > 1/2 > c_1 \varepsilon + c_2^n$.
- **Counterexample & sharp repair**:
  - Formalized in [GaussianSmin.lean](Papers/arxiv_2403_16734/GaussianSmin.lean): `gauss_inv_sqrt_n_counterexample` proves for all $c_1 > 1$ and $c_2 \in (0, 1)$ that there exist $n \ge 1$ and $\varepsilon > 0$ with $c_1 \varepsilon + c_2^n < \mathbb{P}(s_n(A) \le \varepsilon \sqrt{n})$ under `TauCeti.Probability.stdGaussianMatrix n n`.
  - Sharp Gaussian repair: `stdGaussianMatrix_minSingularValue_le_tail` proves $\mathbb{P}(s_n(S) \le \varepsilon / \sqrt{n}) \le e \varepsilon$ for all $n \ge 1$ and $\varepsilon > 0$ using Wishart smallest-eigenvalue bounds, and `stdGaussianMatrix_inv_opNorm_tail` yields $\mathbb{P}(\neg \mathrm{IsUnit}(S) \lor 2 e \sqrt{n} / \delta < \|S^{-1}\|_2) \le \delta / 2$ for all $n \ge 1$ (eliminating the dimension threshold $n \ge n_0$ in `Lemma 4.11` Part 2 and `Theorem 4.12` Part 2).

### 4. Omitted $\sqrt{n}$ Factor and Tail Regime in Proof of Lemma 4.11 Part 2 (`main.tex:1085`, `1090`)

- **Location**: `main.tex`, Section 4.3, proof of `Lemma 4.11` Part 2 (lines 1085 and 1090), affecting the high-probability bound of `Lemma 4.11` Part 2 (line 999) and `Theorem 4.12` Part 2 (line 1125).
- **Compiled statement**: At `main.tex:1085`, the proof states:
  $$\|S_k^{-1}\| \sqrt{\sum_{i=k}^{k+n-1} \left(\sum_{t=i}^{k+n-1} M r_i \|s_i\|\right)^2} \le \|S_k^{-1}\| \sum_{t=k}^{k+n-1} M r_t \cdot \max_{0 \le i \le n-1} \|s_{i+k}\|.$$
  In addition, `main.tex:1090` invokes the sub-exponential chi-square tail $\mathbb{P}(\|s_k\|^2 \ge (t+1)n) \le e^{-nt/8}$ for $t = 8 \log(2n/\delta)/n$ without imposing the linear-tail condition $t \ge 1$ ($n \le 8 \log(2n/\delta)$).
- **Why it is false**: The $\ell_2$-norm of $n$ non-negative terms individually bounded by $(\sum_{t=k}^{k+n-1} M r_t) \max_i \|s_{k+i}\|$ picks up a $\sqrt{n}$ factor, so the literal inequality without $\sqrt{n}$ fails even when $r_t = 2^{-t}$ is geometrically halving and $\|s_{k+i}\| = 1$.
- **Counterexample & sharp repair**:
  - Formalized in [RandomMain.lean](Papers/arxiv_2403_16734/RandomMain.lean): `lemma48_frobenius_sum_counterexample` constructs $n = 2$, $M = 1$, $r_t = 2^{-t}$, and unit basis vectors $s_i = e_i$, where the right-hand side is $3/2$ while the left-hand side is $\sqrt{5/2} > 3/2$.
  - Sharp repairs:
    1. Without initialization assumptions, `random_jacErr_n_step_det_bound` ([NonlinearTail.lean](Papers/arxiv_2403_16734/NonlinearTail.lean)) and `random_jacErr_n_step_high_prob_uncond` ([RandomMain.lean](Papers/arxiv_2403_16734/RandomMain.lean)) retain the $\sqrt{n}$ factor with explicit $c_1 = 4$.
    2. Under the standing initialization condition $c(\sigma_0 + 4 M r_0) \le 1/3$ (assumed in `Theorem 4.12`), iterates halve ($r_{t+1} \le r_t / 2$), so $\sum_{i=0}^{n-1} (\sum_{t=k+i}^{k+n-1} M r_t)^2 \le \frac{16}{3} (M r_k)^2 \le (\frac{5}{2} M r_k)^2$, absorbing $\sqrt{n}$ into a universal constant (`random_jacErr_n_step_det_bound_of_halving`) and recovering the exact bounds of `Lemma 4.11` Part 2 and `Theorem 4.12` Part 2 for all $n \ge 1$ with explicit $c_1 = 8 > 1$ (`random_jacErr_n_step_high_prob`, `random_n_step_super_quadratic`).
    3. Gaussian Lipschitz concentration (`stdGaussianMatrix_opNorm_high_prob_bad` in [GaussianSmin.lean](Papers/arxiv_2403_16734/GaussianSmin.lean)) yields $\|S_k\|_2 \le 2 \sqrt{n} + \sqrt{2 \log(2 / \delta)}$ with probability $\ge 1 - \delta / 2$ for all $n \ge 1$ and $0 < \delta < 1$, bypassing the restricted chi-square regime $n \le 8 \log(2n/\delta)$.
