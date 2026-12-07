# An Enhanced Levenberg--Marquardt Method via Gram Reduction (`arxiv-2412.08561`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Chengchang Liu, Luo Luo, and John C. S. Lui, *An Enhanced Levenberg--Marquardt Method via Gram Reduction* (`arXiv:2412.08561v1`), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

All references below are to the compiled LaTeX source `{main.tex,appendix.tex}` of `arXiv:2412.08561v1` (*An Enhanced Levenberg--Marquardt Method via Gram Reduction*, Chengchang Liu, Luo Luo, John C. S. Lui). Unless stated otherwise, line numbers refer to those compiled source files.

### 1. Index range and exponent in the local positive-sequence lemma

- **Source location (`arXiv:2412.08561v1`)**: `appendix.tex:12-18`, Lemma 18 (citing Doikov, Chayti, and Jaggi 2023, Theorem D.3).
- **Note**: The lemma assumes a positive sequence $\{s_t\}_{t=0}^T$ with $s_0 \le 1/2^4$ and the recurrence
  $$s_{t+1} \le \frac{1}{2}\bigl(s_t^2 + s_t^{1.5}\bigr) + s_{\pi(t)} s_t$$
  for $t \ge 1$ (omitting $t = 0$), and states the conclusion
  $$s_t \le \left(\frac{1}{2}\right)^{2\bigl(1 + (1 + m/2)^{\pi(t)}\bigr)(1 + (t \% m)/2)},$$
  where $\pi(t) = m \lfloor t / m \rfloor$ and $t \% m = t - \pi(t)$.
  1. Requiring the recurrence only for $t \ge 1$ leaves $s_1$ unconstrained by $s_0$ (for example, $s_0 = 1/16$ and $s_1 = 1$ with $s_{t+1} = \frac{1}{2} s_t^2$ for $t \ge 1$ violates the bound at $t = 1$ for every $m \ge 1$).
  2. Even when the recurrence holds for all $t \ge 0$, placing $\pi(t) = m \lfloor t / m \rfloor$ in the exponent instead of the epoch count $\lfloor t / m \rfloor$ is too strong for $m \ge 2$: at $m = 2$, $\pi(2) = 2$ yields $(1/2)^{10} = 1/1024$, whereas the exact recurrence starting from $s_0 = 1/16$ gives $s_1 = 7/512$ and $s_2 > 1/1024$.
- **Lean counterexamples**: `Papers.arxiv_2412_08561.superlinear_seq_counterexample_t_ge_one` (for every $m \ge 1$, at $t = 1$) and `Papers.arxiv_2412_08561.superlinear_seq_counterexample_pi_exp` (strictly positive sequence attaining equality at every $t \ge 0$, violating the bound at $m = 2$, $t = 2$), in `Papers/arxiv_2412_08561/PositiveSequences.lean`.
- **Amended formalization**: `Papers.arxiv_2412_08561.superlinear_seq_bound` (and `superlinear_seq_bound_m_one` for $m = 1$) in `Papers/arxiv_2412_08561/PositiveSequences.lean`, assuming the recurrence for all $t \in \mathbb{N}$ and proving the sharp exponent $2\bigl(1 + (1 + m/2)^{\lfloor t / m \rfloor}\bigr)(1 + (t \% m)/2)$.

### 2. Missing square on $L_1^2$ in the explicit global iteration bound

- **Source location (`arXiv:2412.08561v1`)**: `appendix.tex:175, 185, 191, 196` (proof of Theorem 9).
- **Note**: On $\mathcal{I}_1 = \{i \in \{0, \dots, T-1\} : \lambda_i < L_1^2\}$, one has $(L_1^2 + \lambda_t)^2 < 4 L_1^4$, so
  $$\frac{\lambda_t^5}{6 c^2 (L_1^2 + \lambda_t)^2} \ge \frac{\lambda_t^5}{24 c^2 L_1^4}.$$
  Lines 175, 185, 191, and 196 write $L_1^2$ instead of $L_1^4$ in this denominator and in the corresponding explicit iteration threshold
  $$T = \left\lceil \frac{24 \Delta_0 c^2}{L_1^6} + \frac{24 \Delta_0 L_1^2}{c^{0.5} \epsilon^{2.5}} \right\rceil.$$
  When $L_1 > 1$, the $L_1^2$ numerator is strictly smaller than $L_1^4$, and the resulting $T$ need not contain an $\epsilon$-stationary iterate even when $m = 1$ (so $m \mid T$ holds automatically). Note that the big-$\mathcal{O}$ statement of Theorem 9 (`main.tex:434-444`) remains true with the corrected $L_1^4$ numerator.
- **Lean counterexample**: `Papers.arxiv_2412_08561.appendix_global_bound_L1_sq_counterexample` in `Papers/arxiv_2412_08561/ErrataWitnesses.lean`, using the 2D linear map $F(x_1, x_2) = (1000 x_1, 10 x_2)$ with $L_1 = 1000$, $L_2 = 0$, $M = c = 10^9$, $m = 1$, $\epsilon = 1$, and $x_0 = (0, 1/50)$ (giving $T \le 32$, while $\|\J(x_t)^\top \F(x_t)\| > 1$ for all $0 \le t \le 31$).
- **Amended formalization**: `Papers.arxiv_2412_08561.grlmSeq_explicit_global_complexity` (using the corrected $L_1^4$ numerator) and `Papers.arxiv_2412_08561.grlmSeq_global_convergence` (establishing the $\mathcal{O}(m^2 + m^{-0.5} \epsilon^{-2.5})$ rate for all $L_1, L_2 \ge 0$) in `Papers/arxiv_2412_08561/GlobalConvergence.lean`.

### 3. Exponent typo in the parametric AM--GM lower bound

- **Source location (`arXiv:2412.08561v1`)**: `main.tex:484` (Section 4.1).
- **Note**: Substituting $m = d^\alpha \epsilon^{-\beta}$ into Eq. (15) yields
  $$d^{3+\alpha} \epsilon^{-\beta} + d^{3 - 1.5\alpha} \epsilon^{-2.5 + 1.5\beta} + d^{2 + 2\alpha} \epsilon^{-2\beta} + d^{2 - 0.5\alpha} \epsilon^{-2.5 + 0.5\beta}.$$
  Applying AM--GM to the last two terms gives geometric-mean exponent $\frac{(2 + 2\alpha) + (2 - 0.5\alpha)}{2} = 2 + 0.75\alpha$ on $d$, whereas `main.tex:484` prints $d^{2 + 1.25\alpha}$. This typo does not affect the optimal choice $(\alpha, \beta) = (0, 1)$ or Corollary 11.
- **Lean counterexample**: `Papers.arxiv_2412_08561.main_amgm_exponent_counterexample` in `Papers/arxiv_2412_08561/ErrataWitnesses.lean`, proving that for $\alpha = 4$, $\beta = 0$, $\epsilon = d_0^{-16/5}$, and any constant $C > 0$, the claimed lower bound with $2 + 1.25\alpha$ strictly exceeds the four-term sum as $d_0 \to \infty$.
- **Amended formalization**: `Papers.arxiv_2412_08561.amgm_param_lower_bound` (proving the sharp AM--GM bound with $2 + 0.75\alpha$), `Papers.arxiv_2412_08561.optimal_amgm_lower_bound`, and `Papers.arxiv_2412_08561.grlm_optimal_period_complexity` in `Papers/arxiv_2412_08561/Complexity.lean`.

### 4. Coefficient on the snapshot-error term in local step recursion (Lemma 14)

- **Source location (`arXiv:2412.08561v1`)**: `main.tex:536` (Lemma 14, Eq. (18)) and `appendix.tex:238-240`.
- **Note**: In `appendix.tex:236`, the bound $(2/\mu^2)\bigl(2 L_1 L_2 \|\z_t - \x_t\| \|\x_t - \x^*\|\bigr)$ equals $4\alpha_1 \|\z_t - \x_t\| \|\x_t - \x^*\|$. Lines 238–240 drop a factor of $2$ (writing $2 L_1 L_2 / \mu^2 = 2\alpha_1$ instead of $4\alpha_1$) and replace $\|\z_t - \x_t\|$ directly by $\|\z_t - \x^*\|$ without the triangle-inequality term $\|\x_t - \x^*\|$, stating
  $$\|\x_{t+1} - \x^*\| \le \alpha_1 \|\x_t - \x^*\|^2 + \alpha_2 \|\x_t - \x^*\|^{1.5} + 2\alpha_1 \|\z_t - \x^*\| \|\x_t - \x^*\|.$$
  Notice that local invariance $\x_{t+1} \in \fS$ still holds under the sharp bound
  $$\|\x_{t+1} - \x^*\| \le 5\alpha_1 \|\x_t - \x^*\|^2 + \alpha_2 \|\x_t - \x^*\|^{1.5} + 4\alpha_1 \|\z_t - \x^*\| \|\x_t - \x^*\|$$
  because $5/18 + 1/4 + 4/18 = 3/4 < 1$.
- **Lean counterexample**: `Papers.arxiv_2412_08561.lm_superlm_two_alpha1_counterexample` in `Papers/arxiv_2412_08561/ErrataWitnesses.lean`, constructing a continuously differentiable piecewise-quadratic map on $\mathbb{R}^1$ with $L_1 = 1001/1000$, $L_2 = 1$, $\mu = 1$, $m = 2$, $c = 10^{-16}$, and $x_0 = (1/25)e_0$, where both $x_1$ and $z_1 = x_0$ belong to $\fS$ while the literal $2\alpha_1$ inequality fails at $t = 1$.
- **Amended formalization**: `Papers.arxiv_2412_08561.grlmStep_local_recursion` ($4\alpha_1 \|\z - \x\|$), `Papers.arxiv_2412_08561.grlmStep_local_recursion_split` ($5\alpha_1 \|\x - \x^*\|^2 + \alpha_2 \|\x - \x^*\|^{1.5} + 4\alpha_1 \|\z - \x^*\| \|\x - \x^*\|$), and `Papers.arxiv_2412_08561.grlmStep_mem_localRegion` ($\frac{3}{4}$-contraction and invariance of $\fS$) in `Papers/arxiv_2412_08561/LocalConvergence.lean`.

### 5. Exponent in local superlinear convergence (Theorem 15)

- **Source location (`arXiv:2412.08561v1`)**: `main.tex:549-555` (Theorem 15) and `appendix.tex:261-269`.
- **Note**: Theorem 15 inherits the $\pi(t) = m \lfloor t / m \rfloor$ exponent typo from Lemma 18, stating $(1 + m/2)^{\pi(t)}$ instead of $(1 + m/2)^{\lfloor t / m \rfloor}$. (As a proof-level note, `appendix.tex:261-263` cannot deduce $s_{t+1} \le \frac{1}{2}(s_t^2 + s_t^{1.5}) + s_{\pi(t)} s_t$ directly from Lemma 14 with $\eta = 2(\alpha_1 + \alpha_2^2)$ because $\alpha_2 / \sqrt{\eta} \le 1/\sqrt{2}$ and Lemma 14 carries $5\alpha_1$ and $4\alpha_1$. However, the statement's original initial basin $\|\x_0 - \x^*\| \le \frac{1}{32(\alpha_1 + \alpha_2^2)}$ and prefactor $\frac{1}{2(\alpha_1 + \alpha_2^2)}$ hold verbatim under the amended exponent $(1 + m/2)^{\lfloor t / m \rfloor}$ by using the tighter Gram lower bound $\G(\z_t) \succeq \frac{15}{16}\mu^2 \I$ inside that ball.)
- **Lean counterexample**: `Papers.arxiv_2412_08561.thm_LMlocal_pi_exp_counterexample` in `Papers/arxiv_2412_08561/ErrataWitnesses.lean`, using $F = \mathrm{id}$ on $\mathbb{R}^1$ ($\mu = L_1 = c = 1$, $L_2 = 0$, $m = 2$, $x_0 = (1/128)e_0$, attaining equality in $\|x_0 - x^*\| = 1/(32(\alpha_1 + \alpha_2^2))$) and violating the $\pi(t)$ exponent bound at $t = 4$.
- **Amended formalization**: `Papers.arxiv_2412_08561.grlmSeq_local_superlinear` (on the exact source basin $1/(32(\alpha_1 + \alpha_2^2))$ with exact prefactor $1/(2(\alpha_1 + \alpha_2^2))$ and exponent $(1 + m/2)^{\lfloor t/m \rfloor}$), `Papers.arxiv_2412_08561.standardLmSeq_local_linear_exp` (exact Remark 16), and `Papers.arxiv_2412_08561.standardLmSeq_local_superlinear` (also on the exact source basin) in `Papers/arxiv_2412_08561/LocalConvergence.lean`.

## Source & Attribution

- **Title**: *An Enhanced Levenberg--Marquardt Method via Gram Reduction*
- **Authors**: Chengchang Liu, Luo Luo, John C. S. Lui
- **Copyright**: Copyright © 2024 Chengchang Liu, Luo Luo, and John C. S. Lui, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [https://arxiv.org/abs/2412.08561](https://arxiv.org/abs/2412.08561) (`arXiv:2412.08561v1`, submitted December 11, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper and this adapted work are provided as-is without warranties of any kind; see Section 5 of the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2412.08561.lean`, `Papers/arxiv-2412.08561/*.lean`), and `README.md` are an AI-generated formalization adapted from the `arXiv:2412.08561v1` LaTeX preprint (`{main,math,appendix}.tex`), translating its definitions, assumptions, theorems, and proofs into Lean 4 (with statement refinements documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Fully formalized (under standard Lean axioms)**: Every mathematical definition, assumption, proposition, lemma, theorem, remark, and corollary from Sections 1–4 and Appendices A–I of `arXiv:2412.08561v1`, including the bounded Lipschitz Jacobian and cubic-growth framework, Gram-matrix bounds, orthogonal SVD formulation of the Gram-reduced Levenberg--Marquardt (GRLM) step, positive-sequence lemmas, epoch descent (Lemma 8), global $\mathcal{O}(m^2 + m^{-0.5}\epsilon^{-2.5})$ convergence (Theorem 9 and Remark 10), snapshot-count and flop complexity $\mathcal{O}(d^3\epsilon^{-1} + d^2\epsilon^{-2})$ (Corollary 11), local non-degeneracy (Proposition 13), invariant local contraction (Lemma 14), local superlinear convergence (Theorem 15 and Remark 16), baseline GD/LM iterations (Algorithms 2 and 3), and compiling counterexamples to source discrepancies.
- **Section 5 models and empirical scope**: For Section 5, `Applications.lean` formalizes the mathematical residual map and differentiability on $[0, 1]^N$ for the Chandrasekhar H-equation (Section 5.1), the objective, exact gradient identity $\nabla f = \mathbf{F}$, and bounded Lipschitz Jacobian for non-convex regularized logistic regression (Section 5.2), and a nonlinear joint intended-domain witness (`arctanMap`) satisfying all global, complexity, and local assumptions simultaneously. Experimental Python timings, randomized initial points, and external LIBSVM dataset evaluations (Figures 1–3) are empirical benchmarks rather than formal theorems and are outside the scope of formal proof.
- **Minor notation note**: In `main.tex:357` (Algorithm 1), the regularization term prints $\sqrt{c\|\mathbf{J}(\mathbf{x}_t)^\top \nabla f(\mathbf{x}_t)\|}$, whereas Eq. (5), `main.tex:370`, Appendix Algorithm 3, and all proofs use $\sqrt{c\|\mathbf{J}(\mathbf{x}_t)^\top \mathbf{F}(\mathbf{x}_t)\|}$ (`grlmReg`); `f` is only introduced in Section 5.2. Mathematical statement discrepancies with formal counterexamples are collected in `## Formalization Notes`.

## Module Structure

| Module | Source Coverage (`arXiv:2412.08561v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2412_08561.SpectralBounds` | Section 2, Eq. (7), Proposition 4, SVD (`main.tex:459-469`), Proposition 13 spectral core | `gramMatrix`, `minSingularValue`, `minSingularValue_perturbation`, `exists_orthogonal_svd`, `inv_gramMatrix_add_smul_one_of_svd` |
| `Papers.arxiv_2412_08561.Calculus` | Eq. (2), Definition 1, Assumption 2, Proposition 3 / Eq. (9), Assumption 7 | `jacobian`, `phi`, `gradient_phi`, `IsEpsStationary`, `HasBoundedLipJacobian`, `HasCubicGrowth` |
| `Papers.arxiv_2412_08561.PositiveSequences` | Appendix Lemma 17, Lemma 18, Remark 16 scalar recurrence | `sum_cube_prefix_Ico_le`, `sum_cube_prefix_range_le`, `superlinear_seq_bound_of_weights`, `superlinear_seq_bound`, `superlinear_seq_bound_m_one_linear`, counterexamples |
| `Papers.arxiv_2412_08561.Defs` | Algorithm 1, Proposition 4, Lemma 5, Lemma 6, SVD step, Algorithms 2 and 3 | `snapshotIdx`, `grlmReg`, `grlmStep`, `grlmSeq`, `grlmStep_eq_svd`, `grlmStep_norm_bounds`, `grlmStep_pre_inner`, `standardLmSeq`, `gdSeq` |
| `Papers.arxiv_2412_08561.GlobalConvergence` | Lemma 8, Theorem 9, Remark 10 (Appendices E–F) | `grlmSeq_epoch_descent`, `grlmSeq_explicit_global_complexity`, `grlmSeq_global_convergence_uniform`, `grlmSeq_global_convergence`, `standardLmSeq_global_convergence` |
| `Papers.arxiv_2412_08561.Complexity` | `main.tex:455-494`, Eq. (15), Corollary 11 | `snapshotCount`, `grlmFlops`, `grlmFlops_global_bound`, `optimal_amgm_lower_bound`, `amgm_param_lower_bound`, `grlm_optimal_period_complexity` |
| `Papers.arxiv_2412_08561.LocalConvergence` | Assumption 12, Proposition 13, Lemma 14, Theorem 15, Remark 16 | `IsNonDegenerateSolution`, `local_nondegenerate`, `InLocalRegion`, `grlmStep_local_recursion_split`, `grlmSeq_local_superlinear`, `standardLmSeq_local_linear_exp` |
| `Papers.arxiv_2412_08561.Applications` | Section 5 (Sections 5.1–5.2) and joint nonlinear witness | `chandrasekharH`, `chandrasekharDenom_pos_of_mem_unitCube`, `nonconvexLogitObj`, `nonconvexLogitMap`, `hasBoundedLipJacobian_nonconvexLogitMap`, `arctanMap`, `arctanMap_uniform_optimal_complexity`, `arctanMap2_joint_convergence` |
| `Papers.arxiv_2412_08561.ErrataWitnesses` | Discrepancies in `appendix.tex:175-196`, `main.tex:484,536,553` | `appendix_global_bound_L1_sq_counterexample`, `main_amgm_exponent_counterexample`, `thm_LMlocal_pi_exp_counterexample`, `lm_superlm_two_alpha1_counterexample` |
| `Papers.arxiv_2412_08561` | Paper umbrella module | Re-exports all modules above |
