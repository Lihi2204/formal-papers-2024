# Mechanics of Next Token Prediction with Self-Attention (`arXiv:2403.08081v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, theorems, and proofs in *Mechanics of Next Token Prediction with Self-Attention* (`arXiv:2403.08081v1`), inside `namespace Papers.arxiv_2403_08081` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Yingcong Li, Yixiao Huang, M. Emrullah Ildiz, Ankit Singh Rawat, and Samet Oymak, *Mechanics of Next Token Prediction with Self-Attention*, `arXiv:2403.08081v1` (https://arxiv.org/abs/2403.08081).

All items below concern compiled mathematical statements in `arXiv:2403.08081v1` and are accompanied by machine-checked counterexamples on non-degenerate datasets (`n ≥ 1`, `K ≥ 2`, `d ≥ K`) under standard Lean axioms in `Papers/arxiv_2403_08081/CounterexamplesGD.lean`, `Papers/arxiv_2403_08081/CounterexamplesRP.lean`, and `Papers/arxiv_2403_08081/CounterexamplesCoercive.lean`, together with sharp amended theorems in `CyclicDecomposition.lean`, `GradientDescent.lean`, and `RegularizationPath.lean`.

---

### 1. Strict Risk Inequality and Asymptotic Risk Decomposition in Lemma 7

- **Compiled location**: Appendix A.5 (`supp/support.tex`, lines 261–284, Lemma 7 and its strict-inequality and asymptotic-risk equations).
- **Note**:
  1. The strict-inequality display in Lemma 7 asserts that under Assumptions 1 and 2 and a strictly decreasing loss $\ell : \mathbb{R} \to \mathbb{R}$, whenever $\overline{\mathrm{DSET}} \neq \mathrm{DSET}$, every finite weight matrix $W$ satisfies
     $$\mathcal{L}(W) > \frac{|\bar{\mathcal{I}}|}{n}\ell(1) + \bar{\mathcal{L}}(W).$$
     By the definition of $\mathcal{I}$ in Appendix A (`supp/support.tex`, line 90), $\mathcal{I} = \{i \in [n] \mid \mathcal{R}_i \setminus \mathcal{O}_i \neq \emptyset\}$. If a sample consists solely of copies of its target label token (for example $X_1 = [e_1, e_1]$ with $y_1 = 1$), then $\overline{\mathrm{DSET}} = \emptyset \neq \mathrm{DSET}$, yet $\bar{\mathcal{R}}_1 = \emptyset$ and $\sum_{t \in \mathcal{O}_1} s_{1t} = 1$ for every $W$, yielding equality $\mathcal{L}(W) = \ell(1) = \frac{|\bar{\mathcal{I}}|}{n}\ell(1) + \bar{\mathcal{L}}(W)$.
  2. The subsequent risk-decomposition equations in Lemma 7 write $\min_{W' \in \mathcal{S}_{\mathrm{fin}}^\perp} \mathcal{L}(W' + W) = \tilde{\mathcal{L}}(W) = \frac{|\bar{\mathcal{I}}|}{n}\ell(1) + \bar{\mathcal{L}}(W)$ and $\min_W \mathcal{L}(W) = \min_W \tilde{\mathcal{L}}(W) = \frac{|\bar{\mathcal{I}}|}{n}\ell(1) + \min_W \bar{\mathcal{L}}(W)$ for an arbitrary strictly decreasing $\ell : \mathbb{R} \to \mathbb{R}$. When a strict-priority edge is present, the strict risk inequality precludes attainment at any finite $W'$ (so the infimum $\inf$ rather than an attained minimum applies), and passing $\lim_{R \to \infty}$ inside $\ell$ at score $1$ requires continuity of $\ell$ at $1$: if $\ell$ has a downward jump at $1$ (e.g. $\ell(u) = -u$ for $u < 1$ and $\ell(u) = -u - 1$ for $u \ge 1$), $\tilde{\mathcal{L}}(0)$ and $\inf_{W' \in \mathcal{S}_{\mathrm{fin}}^\perp} \mathcal{L}(W')$ equal $-1$ whereas $\frac{|\bar{\mathcal{I}}|}{n}\ell(1) + \bar{\mathcal{L}}(0) = -2$.
- **Counterexamples**: `Papers.arxiv_2403_08081.counterexample_lemma_loss_eq_strict` and `Papers.arxiv_2403_08081.counterexample_lemma_loss_eq_discontinuous` (`CounterexamplesGD.lean`).
- **Amended statements**: `ermRisk_ge_cyclicErmRisk` proves the non-strict inequality unconditionally; `ermRisk_gt_cyclicErmRisk_of_exists_strictPriority` proves the strict inequality under `∃ k a b, StrictPriority D k a b` (equivalently some sample has nonempty `strictPosSet D i`); and `tendsto_ermRisk_add_smul_graphSVMSol`, `csInf_ermRisk_orthogonal_add`, `csInf_ermRisk_eq`, and `csInf_asympErmRisk_eq` establish the asymptotic and infimal risk-decomposition identities of Lemma 7 via `sInf` under `AntitoneOn ℓ (Set.Ioc 0 1)` and `ContinuousOn ℓ (Set.Ioc 0 1)` (specialized unconditionally to `logLoss` in `csInf_logErmRisk_eq`).

---

### 2. Step-Size Upper Bound and Nonzero SVM Component in Theorem 2 and Theorem 5

- **Compiled location**: Section 3 (`sec/global_gd.tex`, lines 47–64, Theorem 2) and Appendix B.3 (`supp/gd_proof.tex`, lines 436–443, Theorem 5).
- **Note**:
  1. Theorem 2 states iterate convergence $\lim_{\tau \to \infty} \Pi_{\mathcal{S}_{\mathrm{fin}}}(W(\tau)) = W^{\mathrm{fin}}$ for constant-step-size gradient descent without stating the smoothness step-size bound $0 < \eta \le 1 / L$ assumed in Lemma 12 and Theorem 5. For sufficiently large $\eta > 0$ on a dataset with $W^{\mathrm{mm}} \neq 0$, $\Pi_{\mathcal{S}_{\mathrm{fin}}}(W(\tau))$ can oscillate in a period-2 orbit $(-1)^\tau W_0$ ($W_0 \neq 0$) and fail to converge.
  2. Theorem 2 states $\lim_{\tau \to \infty} \|W(\tau)\|_F = \infty$ prior to its $W^{\mathrm{mm}} \neq 0$ vs. $W^{\mathrm{mm}} = 0$ case distinction, and Theorem 5 states critical-point nonexistence ($\nabla \mathcal{L}(W) \neq 0$) and $\|\Pi_{\mathcal{S}_{\mathrm{svm}}}(W(\tau))\|_F \to \infty$ "under the same setting as in Theorem 2" without explicitly carrying over Lemma 13's hypothesis $W^{\mathrm{mm}} \neq 0$. On a genuinely cyclic dataset ($\mathcal{S}_{\mathrm{fin}} \neq \{0\}$) with $W^{\mathrm{mm}} = 0$ and $0 < \eta \le 1/L$, $W = 0$ satisfies $\nabla \mathcal{L}(0) = 0$ and gradient descent initialized at $0$ remains at $0$ for all $\tau$.
- **Counterexamples**: `Papers.arxiv_2403_08081.counterexample_thm_cyclic_gd_large_stepsize` and `Papers.arxiv_2403_08081.counterexample_thm_diverge_zero_wmm` (`CounterexamplesGD.lean`).
- **Amended statements**: `gd_global_convergence` and `tendsto_starProjection_cyclicSubspace_gdIter` assume `0 < n`, `0 < η`, and `η ≤ 1 / lipConst E D`; `gradient_logErmRisk_ne_zero`, `tendsto_norm_starProjection_svmSubspace_gdIter_atTop`, and `tendsto_norm_gdIter_atTop` include `graphSVMSol E D ≠ 0`; and when `graphSVMSol E D = 0`, `starProjection_orthogonal_cyclicSubspace_gdIter_eq_of_graphSVMSol_eq_zero` and `tendsto_gdIter_of_graphSVMSol_eq_zero` establish invariance of $\Pi_{\mathcal{S}_{\mathrm{fin}}^\perp}(W(\tau))$ and convergence of $W(\tau)$ to a finite limit.

---

### 3. Uniform Cyclic-Projection Bound for the Radius $R_\pi$ in Lemma 15

- **Compiled location**: Appendix B.5 (`supp/gd_proof.tex`, lines 525–532, Lemma 15 and its defining expression for $R_\pi$).
- **Note**: Lemma 15 states that for every $\pi > 0$ there exists a single threshold $R_\pi > 0$ such that every matrix $W$ with $\|\Pi_{\mathcal{S}_{\mathrm{fin}}}(W)\|_F < \infty$ and $\|\Pi_{\mathcal{S}_{\mathrm{fin}}^\perp}(W)\|_F > R_\pi$ satisfies
  $$\mathcal{L}(W) \ge \mathcal{L}\!\left((1+\pi)\frac{\|\Pi_{\mathcal{S}_{\mathrm{fin}}^\perp}(W)\|_F}{\|W^{\mathrm{mm}}\|_F} W^{\mathrm{mm}} + \Pi_{\mathcal{S}_{\mathrm{fin}}}(W)\right).$$
  Because every matrix $W \in \mathbb{R}^{d \times d}$ satisfies $\|\Pi_{\mathcal{S}_{\mathrm{fin}}}(W)\|_F < \infty$, whereas the proof's formula for $R_\pi$ depends explicitly on $\bar{b} = \max_{i, t \in \bar{\mathcal{R}}_i} |(X_i W^\parallel \bar{x}_i)_t|$ and $d_i, d_j$, no single $R_\pi$ works uniformly when $\|\Pi_{\mathcal{S}_{\mathrm{fin}}}(W)\|_F$ is allowed to grow arbitrarily large.
- **Counterexample**: `Papers.arxiv_2403_08081.counterexample_lemma_smaller_loss_unbounded_cyclic` (`CounterexamplesGD.lean`).
- **Formalized statement**: `exists_radius_logErmRisk_smul_graphSVMSol_le` (`GradientDescent.lean`) proves that for every $\pi > 0$ and every uniform cyclic-projection bound $B \in \mathbb{R}$, there exists $R_\pi > 0$ valid for all $W$ with `‖(cyclicSubspace E D).starProjection W‖ ≤ B` and `R_π < ‖(cyclicSubspace E D)ᗮ.starProjection W‖` (under `0 < n` and `graphSVMSol E D ≠ 0`), matching how Theorem 2 applies Lemma 15 to gradient descent iterates whose cyclic projections remain bounded.

---

### 4. Strictly Negative Derivative vs. Vanishing Derivative at Optimal Score in Lemma 16, Theorem 3, and Theorem 4

- **Compiled location**: Section 4 (`sec/reg_path.tex`, lines 18–42 and 96–101, Theorem 3 and Theorem 4) and Appendix C.1 (`supp/reg_path_proof.tex`, lines 9–17, Lemma 16; see also lines 162 and 491).
- **Note**: Lemma 16, Theorem 3, and Theorem 4 assume that $\ell : \mathbb{R} \to \mathbb{R}$ is strictly decreasing with $|\ell'|$ bounded, while their proofs (`supp/reg_path_proof.tex`, lines 162 and 491) invoke a strictly positive lower bound $c_{\mathrm{dn}} > 0$ on $-\ell'$ across compact score intervals so that sample loss suboptimality scales linearly with probability mass on lower-priority tokens. For a $C^1$ strictly decreasing bounded-derivative loss whose derivative vanishes at score $1$, such as $\ell(u) = -\arctan(((u - 1)/2)^3)$ ($\ell'(1) = 0$ and $\ell'(u) < 0$ for $u \neq 1$), samples with optimal score $1$ incur cubic $O(e^{-3R\gamma})$ penalty whereas samples with optimal score $\neq 1$ (e.g. $1/2$ in a 2-token SCC under Assumption 1, or $2$ under a relaxed head satisfying Assumption 3) incur linear $\Omega(e^{-R\gamma})$ penalty, causing $\bar{W}_R / R$ (and $\bar{W}_R^\perp / R$) to converge away from $W^{\mathrm{mm}} / \|W^{\mathrm{mm}}\|_F$.
- **Counterexamples**: `Papers.arxiv_2403_08081.counterexample_vanishing_deriv_acyclic_reg_path` (acyclic dataset under Assumption 3) and `Papers.arxiv_2403_08081.counterexample_vanishing_deriv_reg_path` (mixed cyclic/strict-priority dataset under Assumption 1, giving a counterexample to both Lemma 16 at $W^\parallel = 0$ and Theorem 3) in `CounterexamplesRP.lean`.
- **Amended statements**: `tendsto_orthRegPath_div_atTop`, `tendsto_regPath_div_atTop`, and `tendsto_regPath_div_atTop_of_isAcyclicDataset` (`RegularizationPath.lean`) assume `ContDiff ℝ 1 ℓ` and `∀ u, deriv ℓ u < 0`, ensuring compactness-based positive lower and upper bounds on `-deriv ℓ` over the compact range of attention scores.

---

### 5. Asymptotic Coercivity Gap on the Cyclic Subspace in Theorem 3

- **Compiled location**: Section 4 (`sec/reg_path.tex`, lines 18–42, Theorem 3) and Appendix C.1 (`supp/reg_path_proof.tex`, lines 217–250).
- **Note**: Theorem 3 assumes that $\mathcal{W}^{\mathrm{fin}} = \arg\min_{W \in \mathcal{S}_{\mathrm{fin}}} \bar{\mathcal{L}}(W)$ is a bounded set and concludes $\lim_{R \to \infty} \bar{W}_R / R = W^{\mathrm{mm}}/\|W^{\mathrm{mm}}\|_F$ and $\lim_{R \to \infty} \Pi_{\mathcal{S}_{\mathrm{fin}}}(\bar{W}_R) \in \mathcal{W}^{\mathrm{fin}}$. For general non-convex $C^1$ losses with $\ell'(u) < 0$ and bounded $|\ell'|$, $\bar{\mathcal{L}}$ restricted to $\mathcal{S}_{\mathrm{fin}}$ can attain a unique global minimum at $0$ ($\mathcal{W}^{\mathrm{fin}} = \{0\}$, nonempty and bounded) while approaching the same infimum $\inf_{\mathcal{S}_{\mathrm{fin}}} \bar{\mathcal{L}} = 0$ asymptotically as $\|W^\parallel\|_F \to \infty$. When that occurs, shifting norm budget into $\mathcal{S}_{\mathrm{fin}}$ can strictly reduce the finite-$R$ empirical risk, driving $\|\Pi_{\mathcal{S}_{\mathrm{fin}}}(\bar{W}_R)\|_F \to \infty$ and preventing directional convergence of $\bar{W}_R / R$ to $W^{\mathrm{mm}} / \|W^{\mathrm{mm}}\|_F$.
- **Counterexample**: `Papers.arxiv_2403_08081.counterexample_noncoercive_cyclic_reg_path` (`CounterexamplesCoercive.lean`).
- **Amended statements**: `tendsto_regPath_div_atTop` and `tendsto_infDist_starProjection_cyclicSolSet_of_isRegPathSol` (`RegularizationPath.lean`) include the explicit asymptotic coercivity gap condition (`∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ → sInf (cyclicErmRisk E c ℓ D '' cyclicSubspace E D) + δ ≤ cyclicErmRisk E c ℓ D W`), state set convergence via `Metric.infDist ((cyclicSubspace E D).starProjection (W_R R)) (cyclicSolSet E c ℓ D) → 0`, and specialize to pointwise convergence when `cyclicSolSet E c ℓ D = {Wfin}` (`tendsto_starProjection_regPathSol_of_eq_singleton`).

---

### 6. Nonempty TPG Edge Set and Nonzero Acyc-SVM Solution in Lemma 3 and Theorem 4

- **Compiled location**: Section 4.1 (`sec/reg_path.tex`, lines 84–88 and 96–101, Lemma 3 and Theorem 4).
- **Note**: Lemma 3 asserts $\mathcal{L}(W) > \mathcal{L}_\star := \frac{1}{n}\sum_{i=1}^n \ell(c_{y_i}^\top e_{y_i})$ for every finite $W$ on any acyclic realizable dataset satisfying Assumption 3, and Theorem 4 asserts $\lim_{R \to \infty} \bar{W}_R / R = W^{\mathrm{mm}}/\|W^{\mathrm{mm}}\|_F$ whenever `(Acyc-SVM)` is feasible. Unlike Theorem 3 (which explicitly assumes $W^{\mathrm{mm}} \neq 0$), Lemma 3 and Theorem 4 omit the requirement that some TPG contains a directed edge (equivalently $W^{\mathrm{mm}} \neq 0$). When every sample sequence consists exclusively of its label token, all TPGs have empty edge sets, `(Acyc-SVM)` is feasible with $W^{\mathrm{mm}} = 0$, $\mathcal{L}(W) = \mathcal{L}_\star$ for all $W$, and boundary minimizers $\bar{W}_R = R E_{11}$ satisfy $\|\bar{W}_R / R\|_F = 1$ with no preferred SVM direction.
- **Counterexample**: `Papers.arxiv_2403_08081.counterexample_acyclic_zero_svm` (`CounterexamplesRP.lean`).
- **Amended statements**: `acycOptRisk_le_ermRisk` proves $\mathcal{L}_\star \le \mathcal{L}(W)$ unconditionally; `acycOptRisk_lt_ermRisk` proves $\mathcal{L}_\star < \mathcal{L}(W)$ whenever `∃ k i j, (tpg D k).Adj i j`; and `tendsto_regPath_div_atTop_of_isAcyclicDataset` and `tendsto_regPathSol_div_atTop_of_isAcyclicDataset` include `acycSVMSol E D ≠ 0`.

## Source & Attribution

- **Title**: *Mechanics of Next Token Prediction with Self-Attention*
- **Author(s)**: Yingcong Li, Yixiao Huang, M. Emrullah Ildiz, Ankit Singh Rawat, Samet Oymak
- **Copyright**: Copyright © 2024 Yingcong Li, Yixiao Huang, M. Emrullah Ildiz, Ankit Singh Rawat, Samet Oymak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08081 (`arXiv:2403.08081v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers Sections 1–5 and Appendices A–C of `arXiv:2403.08081v1`, including:
  - Single-layer softmax self-attention $f_W(X) = X^\top \mathbb{S}(X W \bar{x})$, empirical risk minimization, constant-step-size gradient descent, and Frobenius-norm-constrained regularization paths (`Setup.lean`).
  - Token-priority graphs $\{\mathcal{G}^{(k)}\}_{k=1}^K$, strongly connected components, active/cyclic/SVM subspaces ($\mathcal{S}_{\mathrm{active}}$, $\mathcal{S}_{\mathrm{fin}}$, $\mathcal{S}_{\mathrm{svm}}$), full-row-rank feasibility of `(Graph-SVM)` (Lemma 1), unique minimum-Frobenius-norm solutions `graphSVMSol` and `acycSVMSol`, subspace containment $W^{\mathrm{mm}} \in \mathcal{S}_{\mathrm{svm}}$ (Lemma 8 (i)), Assumptions 1–3, and Section 5 pseudo-TPG constructions (`Setup.lean`, `Witnesses.lean`).
  - Cyclic subdataset $\overline{\mathrm{DSET}}$, cyclic empirical risk $\bar{\mathcal{L}}(W)$, orthogonality to $W^{\mathrm{mm}}$ (Lemma 4), projection invariance $\bar{\mathcal{L}}(W) = \bar{\mathcal{L}}(\Pi_{\mathcal{S}_{\mathrm{fin}}}(W))$ (Lemma 5), asymptotic risk equivalence $\tilde{\mathcal{L}}(W) = \bar{\mathcal{L}}(W)$ under logarithmic loss (Lemma 6), and general risk decomposition (Lemma 7) (`CyclicDecomposition.lean`).
  - Closed-form logarithmic-loss gradient, active/cyclic subspace gradient containment $\|\Pi_{\mathcal{S}_{\mathrm{active}}^\perp}(\nabla \mathcal{L}(W))\|_F = 0$ (Lemma 8 (ii)), global Lipschitz smoothness $L = 2 M^4 \sqrt{T_{\max}}$ of $\nabla \mathcal{L}$, preservation of convexity and strict convexity under invertible linear maps (Lemma 10), vectorized identity-embedding strict convexity on $\mathcal{S}_{\mathrm{active}}$ (Lemma 11), and global convexity of $\mathcal{L}(W)$ with strict convexity on $\mathcal{S}_{\mathrm{active}}$ and $\mathcal{S}_{\mathrm{fin}}$ (Lemma 9 and Lemma 2) (`ConvexityAndSmoothness.lean`).
  - Coercivity, existence, and uniqueness of the finite cyclic component $W^{\mathrm{fin}} \in \mathcal{S}_{\mathrm{fin}}$ (Lemma 14), smooth descent lemma and square-summable gradients (Lemma 12), strict negative gradient correlation $\langle \nabla \mathcal{L}(W), W^{\mathrm{mm}} \rangle < 0$ (Lemma 13), critical-point nonexistence and SVM-projection divergence (Theorem 5), large-radius margin dominance (Lemma 15), global directional and cyclic-projection convergence of gradient descent (Theorem 2), and the asymptotic hard-retrieval plus soft-composition iterate decomposition $W(\tau) = C(\tau) W^{\mathrm{mm}} + W^{\mathrm{fin}} + o(C(\tau))$ formalizing Theorem 1 (`GradientDescent.lean`).
  - Directional convergence of the orthogonal-subspace regularization path (Lemma 16) and global Frobenius-norm regularization path together with cyclic-component convergence on general datasets (Theorem 3), as well as optimal risk suboptimality/attainment (Lemma 3) and Acyc-SVM directional convergence on acyclic datasets under relaxed strict-argmax heads (Theorem 4) (`RegularizationPath.lean`).
- **Statement refinements & counterexamples**: Several theorems and lemmas in `arXiv:2403.08081v1` require mild additional hypotheses (such as step-size upper bound $0 < \eta \le 1/L$ and $W^{\mathrm{mm}} \neq 0$ for gradient-descent divergence, bounded cyclic projection for uniform $R_\pi$, strictly negative derivative $\ell'(u) < 0$ and asymptotic cyclic-subspace coercivity for non-log regularization paths, and nonempty TPG edges / $W^{\mathrm{mm}} \neq 0$ on acyclic datasets). Each refinement is documented in `## Formalization Notes` alongside a compiling counterexample (`CounterexamplesGD.lean`, `CounterexamplesRP.lean`, `CounterexamplesCoercive.lean`) and intended-domain joint witnesses (`Witnesses.lean`).
- **Empirical / numerical plots**: Empirical synthetic-data simulations and numerical figures in Sections 3–5 and Appendix D (`supp/add_exp.tex`) are experimental illustrations rather than mathematical theorems; the mathematical definitions of Section 5 (`pseudoTPG` and asymptotic ray-selection `asympPseudoTPG`) are formalized and characterized in `Setup.lean` and `Witnesses.lean`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_08081.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2403_08081/Setup.lean` | Datasets, softmax self-attention, ERM, GD, RP, TPGs, SCCs, subspaces, `(Graph-SVM)` & `(Acyc-SVM)` (Lemma 1, Lemma 8 (i)), Assumptions 1–3, `pseudoTPG`. |
| `Papers/arxiv_2403_08081/CyclicDecomposition.lean` | Cyclic subdataset, `cyclicErmRisk`, `cyclicSolSet`, Lemmas 4, 5, 6, and 7, and strict convexity of `cyclicLogErmRisk`. |
| `Papers/arxiv_2403_08081/ConvexityAndSmoothness.lean` | Log-loss gradient, subspace containment (Lemma 8 (ii)), $L$-smoothness (`lipConst`), Lemmas 2, 9, 10, and 11. |
| `Papers/arxiv_2403_08081/GradientDescent.lean` | Lemmas 12, 13, 14, and 15, Theorem 5, Theorem 2 (`gd_global_convergence`), and Theorem 1 (`gdIter_hard_soft_decomposition`). |
| `Papers/arxiv_2403_08081/RegularizationPath.lean` | Lemma 16, Theorem 3, Lemma 3, and Theorem 4. |
| `Papers/arxiv_2403_08081/CounterexamplesGD.lean` | Machine-checked counterexamples for risk-decomposition and gradient-descent statement refinements (Items 1–3 of `## Formalization Notes`). |
| `Papers/arxiv_2403_08081/CounterexamplesRP.lean` | Machine-checked counterexamples for acyclic zero-SVM and vanishing-derivative regularization-path refinements (Items 4 and 6 of `## Formalization Notes`). |
| `Papers/arxiv_2403_08081/CounterexamplesCoercive.lean` | Machine-checked counterexample for the cyclic-subspace coercivity condition in Theorem 3 (Item 5 of `## Formalization Notes`). |
| `Papers/arxiv_2403_08081/Witnesses.lean` | Characterizations of `pseudoTPG` and `asympPseudoTPG` (Section 5) and joint non-vacuity witnesses for Theorems 1–4 and Lemmas 3, 15, and 16. |
