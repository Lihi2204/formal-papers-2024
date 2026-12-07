# Adaptive Finite Element Interpolated Neural Networks (`arXiv:2403.14054v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in:

> Santiago Badia, Wei Li, and Alberto F. Martín, *"Adaptive Finite Element Interpolated Neural Networks"*, `arXiv:2403.14054v2` (`math.NA`, `cs.NA`, 2024), https://arxiv.org/abs/2403.14054.

## Scope

All mathematical definitions, algorithms, propositions, theorems, corollaries, examples, and remarks in Sections 2–4 of `arXiv:2403.14054v2` are formalized inside `namespace Papers.arxiv_2403_14054` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses:

- **Sections 2.1–2.4 (`method.tex`)**: continuous lifted weak PDE formulation, Nečas–Babuška well-posedness, equal-dimension Petrov–Galerkin discretisation, discrete finite element residual $\mathcal{R}_h$ and discrete Riesz projector $r_h = \mathcal{B}_h^{-1}\mathcal{R}_h$, basis coordinate isomorphism, spectrally equivalent Riesz preconditioning, feed-forward `NeuralNetwork.ANN` hidden-layer / last-layer decomposition $\mathcal{N} = \bigcup_{\theta_{hl}} S(\theta_{hl})$, interpolated manifold $\mathcal{N}_h$, closure loss infimum, global minimisers, $\epsilon$-quasiminimisers, and Remark 2.1 loss/iterate convergence.
- **Sections 2.5–2.7 & 4.1 (`method.tex`, `implmt.tex`)**: `h`-adaptive FEINN loop (Algorithm 1, `alg:afeinn`) wired through local error estimation, top/bottom quantile and Dörfler marking, and forest-of-octrees $1 : 2^d$ cell split/collapse cardinality balance, gradient-conforming Poisson `gradient` bilinear form, DOF equality between order-$k_U$ Lagrangian elements and linear elements on the $1 : k_U^d$ uniform subgrid, and local Kelly normal-derivative jump, Euclidean `laplacian` network, and reference real $L^2$ error indicators.
- **Section 3.1 (`analysis.tex`)**: subspace inf–sup inheritance, Theorem 3.1 (well-posedness of discrete residual minimisation, equivalence with the mixed variational system, Babuška–Brezzi stability, and a priori error bounds under exact and Strang-lifted discrete Dirichlet data), Remark 3.2, Proposition 3.3, Proposition 3.4, Proposition 3.5, Remark 3.6, attainment on $\overline{\mathcal{N}_h}$ and $\overline{\mathcal{M}_h}$, Remark 2.1 subsequential iterate convergence, and Theorem 3.7 (`eq:feinn-error`).
- **Sections 3.2–3.3 & 4.2 (`analysis.tex`, `implmt.tex`)**: conforming and hanging-node constrained Lagrangian finite element interpolants, Proposition 3.8 ($(3dN, dN, N)$ ReLU surjectivity) and Remark 3.9, Definition 3.10 ($\delta$-emulators), Example 3.11 ($\tanh$ bump properties, pointwise limit $\mathbf{1}_{[-1/4, 1/4]}$, and 1D $\delta$-emulation), cone-scaling closure density $\overline{\mathcal{N}_h} = U_h$, Corollary 3.12, quotient space $\mathcal{N} / {\sim}$, Proposition 3.13 (generalisation error decomposition in guarded $\mathbb{R}$ and unconditional $[0, \infty]$ forms), and Footnote 1 unboundedness of unregularised ReLU equivalence classes.
- **Section 5 (`numexp.tex`)**: Section 5 reports numerical experiments, BFGS hyperparameter tables, and convergence plots on 2D/3D benchmark geometries; its mathematical $L^2(\Omega)$ and $H^1(\Omega)$ error definitions, elementwise partition identities, and adaptive marking ratios are covered in `AdaptiveIndicators.lean`.
- **Source repairs**: Four mathematical discrepancies in Section 3 ($\beta$ vs. $1/\beta$ in Proposition 3.3, $+\epsilon/\beta$ vs. $+\beta\epsilon$ in Proposition 3.4 / Theorem 3.7 / Corollary 3.12, the pointwise limit of $f_m$ outside $[-1/4, 1/4]$ in Example 3.11, and $+\epsilon/\beta$ vs. $+\epsilon$ in Proposition 3.13) are documented with compiling counterexamples in `## Formalization Notes`. In Section 3.1, the standing exact discrete Dirichlet lifting identity $\bar{\ell}(v_h) = a(u, v_h)$ invoked in the proof of Theorem 3.1 (`analysis.tex:40`) is stated explicitly alongside a general lifted Strang bound (`norm_sub_feMinSol_le_sInf_lifted`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_14054.lean` | Top-level umbrella re-exporting all modules for `arXiv:2403.14054v2`. |
| `Papers/arxiv_2403_14054/Defs.lean` | Sections 2.1–2.2 & Remark 2.3: continuous lifted PDE weak form, Petrov–Galerkin well-posedness, discrete residual `feResidual`, Riesz projection `rieszResidual`, basis equivalence, and Riesz preconditioning bounds. |
| `Papers/arxiv_2403_14054/NeuralSpaces.lean` | Sections 2.3–2.4: `HiddenChain` / `HiddenParams` decomposition of `NeuralNetwork.ANN`, `nnManifold`, `lastLayerSpace`, `interpLastLayerSpace`, `interpManifold`, `feinnLoss`, `feinnInfLoss`, and $\epsilon$-quasiminimisers. |
| `Papers/arxiv_2403_14054/AdaptiveIndicators.lean` | Sections 2.5–2.7, 4.1 & 5: composed `alg:afeinn` loop, top/bottom and Dörfler marking, $1 : 2^d$ octree cardinality balance, Poisson `gradient` form, $1 : k_U^d$ subgrid DOF identity, Kelly / network (`laplacian`) / real error indicators, and global $L^2(\Omega)$ / $H^1(\Omega)$ error partition identities. |
| `Papers/arxiv_2403_14054/ErrorAnalysis.lean` | Section 3.1: Theorem 3.1 (`feMinSol`, mixed variational equivalence, stability, a priori bounds), Remark 3.2, amended Propositions 3.3–3.4, Proposition 3.5 (`lastLayerSolSet`), closure attainment, Remark 2.1 subsequential iterate convergence, Theorem 3.7, and $1/\beta$ counterexample. |
| `Papers/arxiv_2403_14054/QuasiEmulation.lean` | Sections 3.2 & 4.2: unisolvent and hanging-node constrained Lagrangian FE interpolants, Proposition 3.8 (`(3dN, dN, N)` ReLU surjectivity), Definition 3.10 (`IsDeltaEmulator`), Example 3.11 (`tanhBump` analysis and 1D $\delta$-emulation), and cone-scaling closure density. |
| `Papers/arxiv_2403_14054/GeneralisationError.lean` | Sections 3.2–3.3: exact-emulation `feMinSol` minimisers & iterate convergence, amended Corollary 3.12, `interpSetoid` & `NNQuotient`, amended Proposition 3.13, Footnote 1 ReLU spike unboundedness, `## Formalization Notes` counterexamples, and joint indefinite-system witness. |

## Formalization Notes

- **Paper**: Santiago Badia, Wei Li, and Alberto F. Martín, *"Adaptive Finite Element Interpolated Neural Networks"*, `arXiv:2403.14054v2` (submitted 20 March 2024; revised metadata 28 January 2025).

The discrepancies listed below occur in compiled statements of `arXiv:2403.14054v2` under the paper's standing assumptions (note that `\newtheorem{remark}[theorem]{Remark}` in `badia_li_martin_2024.tex` shares the `[theorem]` counter across Remarks 3.2, 3.6, and 3.9). Each item is accompanied by a compiling Lean 4 counterexample to the literal compiled formula on canonical Hilbert, finite element, and neural network carriers, together with the amended theorem proved under standard Lean axioms.

---

### 1. Inverted Inf–Sup Factor `1 / β` vs. `β` in Proposition 3.3 (`eq:restricted`)

- **Compiled location**: Section 3.1, Proposition 3.3 (`\label{prop:aux-r-u-bound}`, equation `(25)` / `\label{eq:restricted}`, `analysis.tex`, lines 52–58).
- **Compiled statement**: For $u_{h,1}, u_{h,2} \in U_h$, equation `(25)` states
  $$\frac{1}{\beta} \|u_{h,1} - u_{h,2}\|_U \leq \|r(u_{h,1}) - r(u_{h,2})\|_U \leq \gamma \|u_{h,1} - u_{h,2}\|_U.$$
- **Note**: Subtracting the discrete Riesz residual identities gives $(r(u_{h,1}) - r(u_{h,2}), v_h)_U = -a(u_{h,1} - u_{h,2}, v_h)$ for all $v_h \in V_h$, so $\|r(u_{h,1}) - r(u_{h,2})\|_U = \|a(u_{h,1} - u_{h,2}, \cdot)|_{V_h}\|_{V_h'}$. Applying the discrete inf–sup inequality $\inf_{w_h \in U_h} \sup_{v_h \in V_h} \frac{a(w_h, v_h)}{\|w_h\|_U \|v_h\|_U} \geq \beta$ yields the lower factor $\beta$, not $1 / \beta$. Whenever $0 < \beta \leq \gamma < 1$ (for instance $U = U_h = V_h = \mathbb{R}$ with $a(u, v) = \frac{1}{2} u v$ and $\beta_0 = \beta = \gamma = \frac{1}{2}$), the left-hand side $2 \|u_{h,1} - u_{h,2}\|_U$ strictly exceeds the right-hand side $\frac{1}{2} \|u_{h,1} - u_{h,2}\|_U$ for all $u_{h,1} \neq u_{h,2}$.
- **Lean counterexample**: `Papers.arxiv_2403_14054.not_forall_inv_beta_le_rieszResidual_sub` (`Papers/arxiv_2403_14054/ErrorAnalysis.lean`).
- **Lean amended theorem**: `Papers.arxiv_2403_14054.rieszResidual_sub_bounds` (`Papers/arxiv_2403_14054/ErrorAnalysis.lean`), proving
  $$\beta \|u_{h,1} - u_{h,2}\|_U \leq \|r_h(u_{h,1}) - r_h(u_{h,2})\|_U \leq \gamma \|u_{h,1} - u_{h,2}\|_U.$$

---

### 2. Tolerance Term `+ β ε` vs. `+ ε / β` in Proposition 3.4, Theorem 3.7, and Corollary 3.12

- **Compiled location**: Section 3.1, Proposition 3.4 (`\label{prop:aux-two-spaces}`, equation `(27)`, `analysis.tex`, lines 72–88) and Theorem 3.7 (`\label{eq:feinn-error}`, equation `(29)`, `analysis.tex`, lines 111–117); Section 3.2, Corollary 3.12 (equation `(30)`, `analysis.tex`, lines 167–173).
- **Compiled statement**: Proposition 3.4 (equation `(27)`), Theorem 3.7 (equation `(29)`), and Corollary 3.12 (equation `(30)`) state an additive quasiminimiser error term $+\beta\epsilon$ (and $+\epsilon$ on `analysis.tex:86`), with approximation factor $\rho \doteq 1 + \frac{4\gamma}{\beta} + 8\gamma\beta$.
- **Note**: Dividing the repaired lower bound $\beta \|y_h - u(W_h)\|_U \leq \|r_h(y_h) - r_h(u(W_h))\|_U \leq 2\|r_h(u(W_h))\|_U + \epsilon$ by $\beta > 0$ produces $+\epsilon / \beta$ rather than $+\beta\epsilon$ (for $a(u, v) = \frac{1}{2} u v$ on $\mathbb{R}$ with $\beta_0 = \beta = \gamma = \frac{1}{2}$, $u = 0$, $\epsilon = 1$, and a 3-hidden-layer ReLU network with $\pi_h(u_{\mathcal{N}}) = 2$, the residual norm is $\|r_h(2)\|_U = 1 \leq \epsilon$, while $\|u - \pi_h(u_{\mathcal{N}})\|_U = 2 > \frac{1}{2} = \beta\epsilon$). Note that by the Hilbert-projection orthogonality on $W_h$, $\|u - y_h\|_U \leq (1 + 3\gamma/\beta) \inf_{w_h \in W_h} \|u - w_h\|_U + \epsilon / \beta$, and since $1 + 3\gamma/\beta \leq 1 + 4\gamma/\beta + 8\gamma\beta = \rho$ for all $\gamma \geq 0$ and $\beta > 0$, the paper's constant $\rho$ on the best-approximation infimum remains valid as stated.
- **Lean counterexamples**: `Papers.arxiv_2403_14054.not_forall_feinn_quasiminimiser_error_mul_beta` and `Papers.arxiv_2403_14054.not_forall_deltaEmulator_quasiminimiser_error_mul_beta` (`Papers/arxiv_2403_14054/GeneralisationError.lean`).
- **Lean amended theorems**: `Papers.arxiv_2403_14054.subspace_quasiminimiser_error` (and `_sharp`), `Papers.arxiv_2403_14054.feinn_quasiminimiser_error` (and `_sharp`) (`Papers/arxiv_2403_14054/ErrorAnalysis.lean`), and `Papers.arxiv_2403_14054.deltaEmulator_quasiminimiser_error` (and `_sharp`) (`Papers/arxiv_2403_14054/GeneralisationError.lean`).

---

### 3. Pointwise Limit vs. Nodal Interpolant Limit in Example 3.11 (`ex:tanh`)

- **Compiled location**: Section 3.2, Example 3.11 (`\label{ex:tanh}`, `analysis.tex`, lines 149–159).
- **Compiled statement**: For $m \in \mathbb{N}$ and $f_m(x) = \tanh\!\big(m(\tanh(mx + m/4) + \tanh(-mx + m/4))\big)$, line 156 writes $\lim_{m \to \infty} f_m(x) = h(x)$, where $h(x)$ is described as the hat function supported in $[-1, 1]$ with value $1$ at $x = 0$.
- **Note**: Because $\tanh(mx + m/4) + \tanh(-mx + m/4) = \tanh(m(x + 1/4)) - \tanh(m(x - 1/4))$ converges exponentially fast to $0$ (at rate $O(e^{-2m(|x| - 1/4)})$) whenever $|x| > 1/4$, the pointwise limit of $f_m(x)$ as $m \to \infty$ (both over $m \in \mathbb{N}$ and $m \in \mathbb{R}$) is the indicator $\mathbf{1}_{[-1/4, 1/4]}(x)$ rather than the piecewise-linear hat function $\max(1 - |x|, 0)$ on $[-1, 1]$. In particular, at $x = 1/2$, $\lim_{m \to \infty} f_m(1/2) = 0 \neq 1/2 = h(1/2)$. Because $f_m(0) \to 1$ and $f_m(k) \to 0$ for every nonzero integer node $k \in \mathbb{Z} \setminus \{0\}$, the piecewise-linear finite element interpolant $\pi_h(f_m)$ on integer nodes converges to the hat basis function $h$, and rescaling/translating $f_m$ yields a $\delta$-emulator of any 1D nodal Lagrangian finite element space for every $\delta > 0$, preserving the conclusion of Example 3.11.
- **Lean counterexamples**: `Papers.arxiv_2403_14054.not_tendsto_tanhBump_nat_half_hat` and `Papers.arxiv_2403_14054.not_tendsto_tanhBump_half_hat` (`Papers/arxiv_2403_14054/GeneralisationError.lean`).
- **Lean amended theorems**: `Papers.arxiv_2403_14054.tendsto_tanhBump_of_abs_le_quarter`, `Papers.arxiv_2403_14054.tendsto_tanhBump_of_quarter_lt_abs`, and `Papers.arxiv_2403_14054.isDeltaEmulator_tanh_1d` (`Papers/arxiv_2403_14054/QuasiEmulation.lean`).

---

### 4. Training Error Term `+ ε` vs. `+ ε / β` in Proposition 3.13 (`prop:accuracy`)

- **Compiled location**: Section 3.3, Proposition 3.13 (`\label{prop:accuracy}`, equation `(31)`, `analysis.tex`, lines 187–197).
- **Compiled statement**: For the Petrov–Galerkin solution $u_h \in U_h$ of equation `(5)` and any neural realisation $u_{\mathcal{N}} \in [u_{h,\epsilon}]$ of an $\epsilon$-quasiminimiser, equation `(31)` states
  $$\|u - u_{\mathcal{N}}\|_U \leq \|u - u_h\|_U + \sup_{v \in [\pi_h(u_{\mathcal{N}})]} \|\pi_h^\perp(v)\|_U + \epsilon.$$
- **Note**: Under exact or $\delta$-quasi-emulation ($u_h \in \overline{\mathcal{N}_h}$, so $\inf_{w_h \in \overline{\mathcal{N}_h}} \|r_h(w_h)\|_U = \|r_h(u_h)\|_U = 0$), an $\epsilon$-quasiminimiser satisfies $\|r_h(\pi_h(u_{\mathcal{N}}))\|_U \leq \epsilon$. Passing from the dual residual norm $\|r_h(\pi_h(u_{\mathcal{N}})) - r_h(u_h)\|_U \leq \epsilon$ to the primal norm $\|u_h - \pi_h(u_{\mathcal{N}})\|_U$ requires dividing by the discrete inf–sup constant $\beta > 0$, yielding $+\epsilon / \beta$ rather than $+\epsilon$ whenever $0 < \beta < 1$. In addition, the real-valued supremum over $[\pi_h(u_{\mathcal{N}})]$ requires boundedness above of $\{\|\pi_h^\perp(v)\|_U : v \in [\pi_h(u_{\mathcal{N}})]\}$ (or valuation in $[0, \infty]$), as noted in the discussion and Footnote 1 (`analysis.tex:199-202`).
- **Lean counterexample**: `Papers.arxiv_2403_14054.not_forall_generalisation_error_add_eps` (`Papers/arxiv_2403_14054/GeneralisationError.lean`).
- **Lean amended theorems**: `Papers.arxiv_2403_14054.generalisation_error_pointwise`, `Papers.arxiv_2403_14054.generalisation_error_sSup`, `Papers.arxiv_2403_14054.generalisation_error_sSup_of_isDeltaEmulator`, and `Papers.arxiv_2403_14054.generalisation_error_iSup_ennreal` (`Papers/arxiv_2403_14054/GeneralisationError.lean`).

## Source & Attribution

- **Title**: *Adaptive Finite Element Interpolated Neural Networks*
- **Author(s)**: Santiago Badia, Wei Li, Alberto F. Martín
- **Copyright**: Copyright © 2024 Santiago Badia, Wei Li, Alberto F. Martín (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14054 (`arXiv:2403.14054v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
