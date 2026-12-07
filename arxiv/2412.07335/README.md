# `arxiv-2412.07335` — Fast Online $\ell_0$ Elastic Net Subspace Clustering via A Novel Dictionary Update Strategy

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and proof discrepancies identified while formalizing Wentao Qu, Lingchen Kong, Linglong Kong, and Bei Jiang, *Fast Online $L_0$ Elastic Net Subspace Clustering via A Novel Dictionary Update Strategy*, Pattern Recognition **173** (2026), 112829 (`arXiv:2412.07335v2`, `OENSC.tex`), together with compiling Lean 4 counterexamples and amended theorems.

---

### Note 1: Dictionary Subspace Alignment in Theorem 2.1

1. **Source location and verbatim quote (`OENSC.tex`, Section 2.1, lines 142–152, and Appendix, lines 790–809)**:
   - Lines 142–152:
     > Assume the dataset $Z =[Z_1, \ldots, Z_c]\in \mathbb{R}^{p\times n}$ drawn from $c$ independent subspaces $\{\mathcal{S}_i\}_{i = 1}^c$, where $Z_i\in\mathbb{R}^{p\times n_i}$ represents data from $\mathcal{S}_i$ with $\sum_{i=1}^c n_i = n$. Let $\Omega$ be a set consisting of square matrices. If $X^*\in \Omega$ is an optimal solution of (1), then $X^*$ satisfies the block diagonal property, that is $X^* = \operatorname{diag}(X_1^*, \ldots, X_c^*)$ with $X_i\in\mathbb{R}^{m_i\times n_i}$ corresponding to $Z_i$.

2. **Mathematical explanation**:
   - In the general dictionary formulation Eq. (1) with arbitrary $D \in \mathbb{R}^{p \times m}$, $X^*$ is $m \times n$ (not necessarily square) and $D$ need not align with the subspaces $\{\mathcal{S}_i\}_{i=1}^c$. The Enforced Block Diagonal theorem of Lu et al. (IEEE TPAMI 2019, Theorem 3) applies when each dictionary block $D_i \in \mathbb{R}^{p \times m_i}$ has columns in $\mathcal{S}_i$ (in particular under self-expressiveness $D = Z$), $\Omega$ is invariant under block-diagonal projection ($X \in \Omega \implies X^B \in \Omega$), $Z = D X^*$, and $\lambda_1 + \lambda_2 > 0$ ($\lambda_1, \lambda_2 \ge 0$). Without subspace alignment of $D$, for orthogonal 1D subspaces $\mathcal{S}_0 = \mathbb{R}e_0, \mathcal{S}_1 = \mathbb{R}e_1 \subset \mathbb{R}^2$, $Z = I_2$, $\Omega = \mathbb{R}^{2 \times 2}$, $\lambda_1 = \lambda_2 = \frac{1}{8}$, and swapped dictionary $D = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, the unique global minimizer is $X^* = \begin{pmatrix} 0 & 8/9 \\ 8/9 & 0 \end{pmatrix}$ with $(X^*)^B = 0 \ne X^*$.

3. **Compiling Lean counterexample and amended theorem (`Papers/arxiv_2412_07335/BlockDiagonal.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum1_non_block_diag_without_self_expressiveness`.
   - Amended theorems: `Papers.arxiv_2412_07335.ebd_general` and `Papers.arxiv_2412_07335.blockDiag_property_of_indepSubspaces`.

---

### Note 2: Quadratic Smoothness Coefficient in Eq. (4) ($\frac{1}{r}$ vs $\frac{r}{2}$)

1. **Source location and verbatim quote (`OENSC.tex`, Section 2.2, lines 168–171)**:
   - Lines 168–171:
     > It is easy to verify that $h$ is strongly convex and $r$-smooth with $r = \lVert D^{\top}D\rVert_2 + \lambda_2$. For a $r$-smooth function $h$, the following inequality holds
     > $$h(X) \leq h(Y) + \left\langle \nabla h(Y), X - Y\right\rangle + \frac{1}{r}\|X - Y\|_F^2 \quad \text{(Eq. (4))}.$$

2. **Mathematical explanation**:
   - The standard descent lemma for an $r$-smooth function has quadratic coefficient $\frac{r}{2}$, not $\frac{1}{r}$. For $1 \times 1$ matrices $D = [2]$, $\lambda_2 = 0$, $Z = [0]$, $r = 4$, $Y = [0]$, and $X = [1]$, one has $h(X) = 2 > \frac{1}{4} = h(Y) + \langle \nabla h(Y), X - Y\rangle_F + \frac{1}{r}\|X - Y\|_F^2$.

3. **Compiling Lean counterexample and amended theorem (`Papers/arxiv_2412_07335/Optimality.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum2_smooth_inv_r_counterexample`.
   - Amended theorem: `Papers.arxiv_2412_07335.hSmooth_descent_le` (and `Papers.arxiv_2412_07335.hSmooth_descent_le_of_bound`).

---

### Note 3: Zero Denominator in the Explicit Formula for $\alpha_1^*$ in Theorem 2.2

1. **Source location and verbatim quote (`OENSC.tex`, Section 2.2, lines 229–232)**:
   - Lines 229–232:
     > Furthermore, there exists an $\epsilon_* > 0$ such that $(Y^*,X^*, U^*)$ is a P-stationary point with $0<\alpha< \alpha_*:=\min \{\alpha_1^*,\alpha_2^*\}$, where
     > $$\alpha_1^* :=\frac{\epsilon_* }{2\lambda _1\lVert Y^* \rVert _0 + 2\sqrt{\lambda _1^2\lVert Y^* \rVert _0^2 +  \epsilon_* \lVert\nabla h(X^*)\rVert _F^2}}, \qquad \alpha_2^* :=\frac{1}{\sqrt{n}\|D^{\top}D  + \lambda_2 I\|_F}.$$

2. **Mathematical explanation**:
   - Whenever $Y^* = X^* = 0$ and $\nabla h(0) = -D^\top Z = 0$ (for example $Z = 0, D = 0, \lambda_1 = \lambda_2 = 1$), both $\|Y^*\|_0 = 0$ and $\|\nabla h(X^*)\|_F = 0$, so the denominator of $\alpha_1^*$ vanishes for every $\epsilon_* > 0$. The existence of a threshold $\alpha_* > 0$ remains valid because at every zero entry $(i, j)$ of $Y^*$ one only needs $\frac{1}{2}\alpha^2 U^*_{ij}{}^2 \le \alpha \lambda_1$, which holds for $0 < \alpha < \frac{2\lambda_1}{\|U^*\|_F^2 + 1}$, while at nonzero entries $(i, j)$ one needs $\alpha < \frac{(Y^*_{ij})^2}{2\lambda_1}$.

3. **Compiling Lean counterexample and amended theorem (`Papers/arxiv_2412_07335/Optimality.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum3_alpha1_zero_denom_counterexample`.
   - Amended theorem: `Papers.arxiv_2412_07335.localMin_isKKT_and_isPStationary`.

---

### Note 4: Local Minimizer Uniqueness When $\lambda_2 = 0$ and $D$ Is Singular in Theorem 2.3

1. **Source location and verbatim quote (`OENSC.tex`, Section 2.2, lines 237–239, and Appendix, lines 848–850)**:
   - Lines 237–239:
     > For a given $\alpha>0$, if $(Y^*,X^*, U^*)$ is a P-stationary point of problem (3). Then it is a KKT point and also a uniquely local minimizer of (3).

2. **Mathematical explanation**:
   - The proof in Appendix line 849 invokes strong convexity of $h(X) = \frac{1}{2}\|Z - DX\|_F^2 + \frac{\lambda_2}{2}\|X\|_F^2$, which requires $D^\top D + \lambda_2 I \succ 0$ (in particular, it holds unconditionally whenever $\lambda_2 > 0$, even if $D = 0$). When $\lambda_2 = 0$ and $D = [0]$, $Z = [0]$, $\lambda_1 = 1$, $\alpha = 1$, the point $Y^* = X^* = [2]$, $U^* = [0]$ is P-stationary with objective value $1$, yet every neighborhood contains $X = [2 + \eta] \ne [2]$ with identical objective value $1$.

3. **Compiling Lean counterexample and amended theorems (`Papers/arxiv_2412_07335/Optimality.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum4_non_unique_local_min_when_lam2_zero`.
   - Amended theorems: `Papers.arxiv_2412_07335.isPStationary_isLocalMin` (for all $\lambda_1, \lambda_2 \ge 0$), `Papers.arxiv_2412_07335.isPStationary_isStrictLocalMin` (when $D^\top D + \lambda_2 I \succ 0$), and `Papers.arxiv_2412_07335.isPStationary_isStrictLocalMin_of_pos_lam2` (for all $\lambda_2 > 0$).

---

### Note 5: Sign of the Multiplier Step and Step-Size Condition in Lemma 3.1

1. **Source location and verbatim quote (`OENSC.tex`, Section 3.1, lines 316–322, and Appendix, lines 856–887)**:
   - Lines 316–322:
     > Let $\{\mathbf{w}_i^k\}$ be the sequence generated by Algorithm 1. Then the generated augmented Lagrangian sequence is nonincreasing, i.e.,
     > $$\mathcal{L}_{\sigma}(\mathbf{w}_i^{k+1}) - \mathcal{L}_{\sigma}(\mathbf{w}_i^{k}) \leq -\kappa\|\mathbf{x}_i^{k+1}-\mathbf{x}_i^k\|_2^2 \quad \text{(Eq. (19))},$$
     > where $\kappa = \frac{(2+\sigma)(\gamma+\lambda_2)+\sigma^2}{2\sigma}$ and $\gamma = \lambda_{\min}(D^{\top}D)$.

2. **Mathematical explanation**:
   - By Eq. (14), $\mathbf{x}_i^{k+1} - \mathbf{y}_i^{k+1} = \frac{1}{\sigma}(\mathbf{u}_i^{k+1} - \mathbf{u}_i^k)$, so the multiplier update increases the augmented Lagrangian by $+\frac{1}{\sigma}\|\mathbf{u}_i^{k+1} - \mathbf{u}_i^k\|_2^2$ (rather than $-\frac{1}{\sigma}\|\mathbf{u}_i^{k+1} - \mathbf{u}_i^k\|_2^2$ in the Appendix proof of Lemma 3.1, line 860). Furthermore, $\mathbf{u}_i^k = -\nabla h(\mathbf{x}_i^k)$ holds for $k \ge 1$ (not $k = 0$), and $\|\mathbf{u}_i^{k+1} - \mathbf{u}_i^k\|_2 \le r \|\mathbf{x}_i^{k+1} - \mathbf{x}_i^k\|_2$ with $r = \|D^\top D\|_2 + \lambda_2$. Combining the $\mathbf{y}$-, $\mathbf{x}$-, and $\mathbf{u}$-updates for $k \ge 1$ yields the true descent inequality
     $$\mathcal{L}_\sigma(\mathbf{w}_i^{k+1}) - \mathcal{L}_\sigma(\mathbf{w}_i^k) \le -\left(\frac{\gamma + \lambda_2 + \sigma}{2} - \frac{r^2}{\sigma}\right)\|\mathbf{x}_i^{k+1} - \mathbf{x}_i^k\|_2^2,$$
     with $\gamma = \lambda_{\min}(D^\top D)$ (`gramMinEig D`), whose coefficient is strictly positive whenever $\sigma(\gamma + \lambda_2 + \sigma) > 2r^2$ (in particular, whenever $\sigma \ge 2r$ and $\lambda_2 + \sigma > 0$). Both at $k = 0$ (with arbitrary $\mathbf{u}^0$) and at $k = 1$ when $\sigma < 2r$ ($\lambda_2 = 0$), $\mathcal{L}_\sigma$ can strictly increase.

3. **Compiling Lean counterexamples and amended theorem (`Papers/arxiv_2412_07335/ADMMDescent.lean`)**:
   - Counterexamples: `Papers.arxiv_2412_07335.erratum5_nonincreasing_fails_at_k0_or_small_sigma`.
   - Amended theorem: `Papers.arxiv_2412_07335.admmIter_augLagrangian_descent`.

---

### Note 6: Proof Step-Size Gap ($\sigma \ge 2r$ vs $\sigma \ge r$) and $\lambda_2 > 0$ in Lemma 3.2

1. **Source location and verbatim quote (`OENSC.tex`, Section 3.1, lines 323–328, and Appendix, lines 908–925)**:
   - Lines 323–328:
     > Let $\{\mathbf{w}_i^k\}$ be the sequence generated by Algorithm 1 and $\sigma \geq r$. Then, $\{\mathbf{w}_i^k\}$ is bounded. Moreover, the following statement holds $\lim_{k\rightarrow \infty} \|\mathbf{w}_i^{k+1}-\mathbf{w}_i^k\|_2=0$ (Eq. (20)).

2. **Mathematical explanation**:
   - In the Appendix proof (line 925), nonnegativity of $\frac{1}{4r} - \frac{1}{2\sigma}$ requires $\sigma \ge 2r$ (failing on $[r, 2r)$), and coercivity of $\frac{1}{4}\|\mathbf{z}_i - D\mathbf{x}_i^{k+1}\|_2^2 + \frac{\lambda_2}{4}\|\mathbf{x}_i^{k+1}\|_2^2$ in $\mathbf{x}_i^{k+1}$ requires $\lambda_2 > 0$ (or full column rank of $D$).
   - When $\lambda_2 > 0$, a refined spectral decomposition of $H = D^\top D + \lambda_2 I$ shows that Lemma 3.2's stated threshold $\sigma \ge r = \|D^\top D\|_2 + \lambda_2$ actually suffices: $\mathcal{L}_\sigma$ is nonincreasing for $k \ge 1$ and coercive along every eigenmode $\mu_j < \sigma$, while boundary modes $\mu_j = \sigma$ cancel in $\mathbf{v}^k = \mathbf{x}^k + \sigma^{-1}\mathbf{u}^k$ and contract via $\mathbf{x}^{k+1} = \frac{1}{2}(\mathbf{x}^k + \mathbf{y}^{k+1} + \mathbf{v}^{k+1} - \mathbf{v}^k)$. Accordingly, `admmIter_bounded_and_step_tendsto_zero`, Theorem 3.1, and Algorithms 3–4 are formalized under the full stated threshold $\sigma \ge r$ ($\lambda_1 \ge 0, \lambda_2 > 0$). By contrast, when $\lambda_2 = 0$, $D = [2]$, $\mathbf{z} = [-1]$, $\lambda_1 = \frac{1}{2}$, $r = 4$, and $\sigma = 1 < r$, the ADMM iterates enter a persistent oscillation where $\|\mathbf{y}^{k+1} - \mathbf{y}^k\|_2^2$ does not converge to $0$.

3. **Compiling Lean counterexample and amended theorem (`Papers/arxiv_2412_07335/OnlineADMM.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum6_step_not_tendsto_zero_when_sigma_lt_2r`.
   - Amended theorem: `Papers.arxiv_2412_07335.admmIter_bounded_and_step_tendsto_zero`.

---

### Note 7: Sample-Complexity Lower Bound $\sum_{i=1}^c (d_i + 1)$ for Linear Subspaces in Proposition 3.1

1. **Source location and verbatim quote (`OENSC.tex`, Section 3.2, lines 355–358)**:
   - Lines 355–358:
     > Based on the geometric fact that a $d$-dimensional space requires at least $d + 1$ points to span it, we derive the following proposition.
     > Assume the dataset $Z\in \mathbb{R}^{p\times n}$ is drawn from $c$ independent subspaces $\{\mathcal{S}_i\}_{i = 1}^c$ with the corresponding dimension $\{ d_i = \operatorname{dim}(\mathcal{S}_i) \}_{i = 1}^c$. Then, it needs at least $\sum_{i=1}^c \left( d_i + 1 \right)$ points to adequately capture the distribution of the entire data.

2. **Mathematical explanation**:
   - A $d$-dimensional *affine* subspace requires $d + 1$ points to span it affinely, whereas a $d$-dimensional *linear* subspace contains the origin $0$ and is linearly spanned by $d$ vectors. Because $c \ge 1$ linear subspaces $\{\mathcal{S}_i\}_{i=1}^c$ all pass through $0$, their union has linear span of dimension $\sum_{i=1}^c d_i$ and affine span of dimension $\sum_{i=1}^c d_i$, requiring $1 + \sum_{i=1}^c d_i$ points (sharing the common origin $0$) rather than $\sum_{i=1}^c (d_i + 1)$. For example, two independent 1D lines in $\mathbb{R}^2$ have union spanned affinely by the 3-point set $\{0, e_0, e_1\}$ ($3 < 4 = (1 + 1) + (1 + 1)$). The bound $\sum_{i=1}^c (d_i + 1)$ holds when $\{\mathcal{A}_i\}_{i=1}^c$ are affinely independent *affine* subspaces.

3. **Compiling Lean counterexample and amended theorems (`Papers/arxiv_2412_07335/SupportPoints.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum7_linear_subspaces_three_points_counterexample`.
   - Amended theorems: `Papers.arxiv_2412_07335.linear_span_indepSubspaces_card_ge`, `Papers.arxiv_2412_07335.affine_span_indepSubspaces_card_ge`, and `Papers.arxiv_2412_07335.affine_span_disjoint_affineSubspaces_card_ge`.

---

### Note 8: Non-Zero Basepoint Hypothesis $\mathbf{d}' \neq 0$ in Lemma 3.3

1. **Source location and verbatim quote (`OENSC.tex`, Section 3.2, lines 370–372)**:
   - Lines 370–372:
     > $Q(\mathbf{d}|\mathbf{d}') = \frac{\|\mathbf{d}\|_2^2}{2\|\mathbf{d}'\|_2}+\frac{\|\mathbf{d}'\|_2}{2}$ majorizes $\|\mathbf{d}\|_2$ at $\mathbf{d}'$ for any $\mathbf{d}'\in\mathbb{R}^{M}$.

2. **Mathematical explanation**:
   - At $\mathbf{d}' = 0$, division by $\|\mathbf{d}'\|_2 = 0$ is undefined (and evaluates to $0$ in Lean), failing to majorize $\|\mathbf{d}\|_2$ whenever $\mathbf{d} \neq 0$. Majorization holds for all $\mathbf{d}' \neq 0$.

3. **Compiling Lean counterexample and amended theorem (`Papers/arxiv_2412_07335/SupportPoints.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum8_majorizerQuad_zero_counterexample`.
   - Amended theorem: `Papers.arxiv_2412_07335.norm_le_majorizerQuad`.

---

### Note 9: Non-Coincidence Guard in the CCP Update Eq. (24) and Algorithm 2

1. **Source location and verbatim quote (`OENSC.tex`, Section 3.2, lines 382–399)**:
   - Lines 382–399:
     > $$\mathbf{d}_i = q^{-1}(\mathbf{d}_i';\{\mathbf{z}_l\}_{l=1}^n) \times \left(\frac{n}{m}\sum_{j=1,j\neq i}^{m}\frac{\mathbf{d}_i'-\mathbf{d}_j'}{\|\mathbf{d}_i'-\mathbf{d}_j'\|_2} + \sum_{l=1}^{n}\frac{\mathbf{z}_l}{\|\mathbf{d}_i'-\mathbf{z}_l\|_2}\right) \quad \text{(Eq. (24))},$$
     > Initialize: Sample $D^{0} =\{\mathbf{d}_t\}_{t=1}^m$ i.i.d. from $Z$...

2. **Mathematical explanation**:
   - Initializing $D^0$ directly from the dataset $Z$ (or with duplicate atoms $\mathbf{d}'_i = \mathbf{d}'_j$) produces $\mathbf{d}'_i = \mathbf{z}_l$ or $\mathbf{d}'_i = \mathbf{d}'_j$, causing zero denominators $\|\mathbf{d}'_i - \mathbf{z}_l\|_2 = 0$ or $\|\mathbf{d}'_i - \mathbf{d}'_j\|_2 = 0$ in Eq. (24) (which collapses the totalized update to $0$ and strictly increases the energy distance). Majorization and monotone descent require non-coincidence ($\mathbf{d}'_i \neq \mathbf{z}_l$ for all $i, l$ and $\mathbf{d}'_i \neq \mathbf{d}'_j$ for all $i \neq j$).

3. **Compiling Lean counterexample and amended theorems (`Papers/arxiv_2412_07335/SupportPoints.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum9_coincidence_zero_div_counterexample`.
   - Amended theorems: `Papers.arxiv_2412_07335.energyDistObj_le_ccpSurrogateQuad` and `Papers.arxiv_2412_07335.energyDistObj_ccpSupportUpdate_le`.

---

### Note 10: Stationary Points vs Local Minimizers in Theorem 3.2

1. **Source location and verbatim quote (`OENSC.tex`, Section 3.2, lines 402–405)**:
   - Lines 402–405:
     > The next theorem shows that if the sequence generated by Algorithm 2 has a limit point, then it must be a stationary point of (21). The following theorem can follow directly from the results of Mak & Joseph (2018, Theorem 7), thus we omit the proof here.
     > Let $\mathcal{D}$ be compact and convex, and $\{D^k\}$ be the sequence generated by Algorithm 2. If $D_0\subseteq \mathcal{D}$, any accumulation point of $\{D^k\}$ is a local minimizer of (21).

2. **Mathematical explanation**:
   - As stated in the sentence immediately preceding Theorem 3.2 (and in Mak & Joseph 2018, Theorem 7), Zangwill's global convergence theorem guarantees that any accumulation point of CCP on a compact invariant non-coincident set is a **stationary (fixed) point** of the CCP update, not necessarily a local minimizer. For $Z = ((-1, 0), (1, 0)) \subset \mathbb{R}^2$, the configuration $D^* = ((0, -1/\sqrt{3}), (0, 1/\sqrt{3}))$ is an exact non-coincident fixed point of Eq. (24) (so its constant sequence accumulates at $D^*$), yet $D^*$ is a saddle point: every small horizontal perturbation $D(\varepsilon) = ((-\varepsilon, -1/\sqrt{3}), (\varepsilon, 1/\sqrt{3}))$ strictly decreases the energy distance.

3. **Compiling Lean counterexample and amended theorem (`Papers/arxiv_2412_07335/SupportPoints.lean`)**:
   - Counterexample: `Papers.arxiv_2412_07335.erratum10_saddle_point_counterexample`.
   - Amended theorem: `Papers.arxiv_2412_07335.ccpSupportIter_clusterPt_fixedPoint`.

## Source & Attribution

- **Title**: *Fast Online $L_0$ Elastic Net Subspace Clustering via A Novel Dictionary Update Strategy*
- **Author(s)**: Wentao Qu, Lingchen Kong, Linglong Kong, Bei Jiang
- **Copyright**: Copyright © 2024 Wentao Qu, Lingchen Kong, Linglong Kong, Bei Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.07335v2 (`arXiv:2412.07335v2`); DOI: https://doi.org/10.1016/j.patcog.2025.112829; Pattern Recognition, 173 (2026) 112829
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 (`v4.36.0`) formalization proves all mathematical definitions, propositions, lemmas, theorems, and algorithm convergence properties in Sections 2–3 and the Appendix of `OENSC.tex` (`arXiv:2412.07335v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations reside inside `namespace Papers.arxiv_2412_07335`. Empirical dataset experiments in Section 4 (`EYaleB`, `AR`, `USPS`, `CIFAR-10`, `Network`, `MNIST`) are numerical benchmarks outside the theoretical scope.

Ten statement and proof discrepancies identified during formalization (such as dictionary subspace alignment in Theorem 2.1, the $\frac{r}{2}$ smoothness constant in Eq. (4), the ADMM sufficient-decrease modulus in Lemma 3.1, the $\sigma \ge 2r$ proof gap vs. spectral convergence for $\sigma \ge r$ ($\lambda_2 > 0$) in Lemma 3.2, and non-coincidence / stationary-point convergence in Theorem 3.2) are documented with explicit counterexamples and proved in amended form; see `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`BlockDiagonal.lean`](Papers/arxiv_2412_07335/BlockDiagonal.lean) | Matrix/vector $\ell_0$ counts (`l0Norm`, `vecL0Norm`), Frobenius inner product/norm (`frobInner`, `frobNormSq`), the $\ell_0$-ENSC objective (`oenscObj`), LSR and $\ell_0$-SSC reductions, global minimizer existence (`exists_globalMin_oenscObj`), block-diagonal projection `blockDiagProj`, Enforced Block Diagonal theorem (`ebd_general`), Theorem 2.1 (`blockDiag_property_of_indepSubspaces`), and Note 1 counterexample. |
| [`Optimality.lean`](Papers/arxiv_2412_07335/Optimality.lean) | Split formulation (`oenscSplitObj`), smooth quadratic term (`hSmooth`, `gradHSmooth`, `smoothConst`, `gramMinEig`), spectral Hessian decomposition (`hessian_spectral_decomp`), quadratic Taylor expansion (`hSmooth_expand`) and repaired $\frac{r}{2}$ descent upper bound (`hSmooth_descent_le`), Lagrangian (`lagrangian`), KKT points (`IsKKTPoint`), entrywise hard thresholding (`hardThresholdMat`, `hardThresholdVec`), P-stationarity (`IsPStationary`), Proposition 2.1 (`isPStationary_entry_bound`), Theorem 2.2 (`localMin_isKKT_and_isPStationary`), Theorem 2.3 (`isPStationary_isKKT`, `isPStationary_isLocalMin`, `isPStationary_isStrictLocalMin`), and Formalization notes 2–4 counterexamples. |
| [`SupportPoints.lean`](Papers/arxiv_2412_07335/SupportPoints.lean) | Energy-distance objective (`energyDistObj`), subspace sample-complexity bounds (`linear_span_indepSubspaces_card_ge`, `affine_span_indepSubspaces_card_ge`, `affine_span_disjoint_affineSubspaces_card_ge`), quadratic norm majorizer (`majorizerQuad`, `norm_le_majorizerQuad`), CCP surrogate and closed-form update (`ccpSurrogateQuad`, `ccpSupportUpdate`, `ccpSupportIter`), Zangwill fixed-point convergence (`ccpSupportIter_clusterPt_fixedPoint` via `Optimization.SimplexMixture.zangwill_clusterPt_of_continuousOn`), and Formalization notes 7–10 counterexamples. |
| [`ADMMDescent.lean`](Papers/arxiv_2412_07335/ADMMDescent.lean) | Single-column matrix/vector bridge (`colMat`, `uncolMat`), separable stream objective (`oenscVecStreamObj`), augmented Lagrangian (`augLagrangianVec`, `augLagrangianStream`), closed-form ADMM updates (`admmYStep`, `admmXStep`, `admmUStep`, `admmIter`), multiplier-gradient identity (`admmIter_u_succ_eq_neg_grad`), Lemma 3.1 (`admmIter_augLagrangian_descent`), and Note 5 counterexample (`erratum5_nonincreasing_fails_at_k0_or_small_sigma`). |
| [`OnlineADMM.lean`](Papers/arxiv_2412_07335/OnlineADMM.lean) | Spectral ADMM iterate boundedness and step convergence (Lemma 3.2, `admmIter_bounded_and_step_tendsto_zero` for $\sigma \ge r, \lambda_2 > 0$), Note 6 counterexample (`erratum6_step_not_tendsto_zero_when_sigma_lt_2r`), Theorem 3.1 (`admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin`), and online algorithms OENSC and OENSC-S (`oenscStaticRun`, `oenscDynamicStep`, `oenscDynamicRun`, `oenscStaticRun_sample_convergence`, `oenscDynamicRun_sample_convergence`). |

## Source Correspondence Table

| Source item (`OENSC.tex`) | Lean declaration(s) (`Papers.arxiv_2412_07335.*`) | Notes |
|:--- |:--- |:--- |
| Section 2.1, Eq. (1) (`lines 132–138`) | `l0Norm`, `frobNormSq`, `elasticNetPenalty`, `oenscObj`, `oenscObj_zero_left`, `oenscObj_zero_right`, `exists_globalMin_oenscObj` | $\ell_0$-ENSC objective, LSR ($\lambda_1 = 0$) & $\ell_0$-SSC ($\lambda_2 = 0$) reductions, and coercivity existence for $\lambda_1 \ge 0, \lambda_2 > 0$. |
| Section 2.1 & Appendix, Theorem 2.1 & Eq. (2) (`lines 142–152, 788–809`) | `blockDiagProj`, `elasticNetPenalty_blockDiagProj_le`, `elasticNetPenalty_blockDiagProj_eq_iff`, `ebd_general`, `blockDiag_property_of_indepSubspaces`, `erratum1_non_block_diag_without_self_expressiveness` | Enforced Block Diagonal theorem and block-diagonal optimality under subspace alignment (Note 1). |
| Section 2.2, Eqs. (3)–(4) (`lines 162–171`) | `hSmooth`, `oenscSplitObj`, `oenscSplitObj_diag_eq`, `gradHSmooth`, `smoothConst`, `hSmooth_expand`, `hSmooth_descent_le`, `erratum2_smooth_inv_r_counterexample` | Split formulation and repaired $\frac{r}{2}$ quadratic smoothness bound (Note 2). |
| Section 2.2, Eqs. (5)–(9) & Definition 2.1 (`lines 173–213`) | `lagrangian`, `InL0Subdiff`, `IsKKTPoint`, `hardThresholdMat`, `hardThresholdVec`, `IsPStationary` | Lagrangian, $\ell_0$ subdifferential, KKT system, entrywise hard thresholding, and P-stationarity. |
| Section 2.2 & Appendix, Proposition 2.1 (`lines 218–224, 811–828`) | `isPStationary_entry_bound` | Lower bound $|Y^*_{ij}| > \sqrt{2\alpha\lambda_1}$ on every nonzero entry of a P-stationary point. |
| Section 2.2 & Appendix, Theorem 2.2 (`lines 227–233, 831–839`) | `localMin_isKKT_and_isPStationary`, `paperAlpha1Star`, `erratum3_alpha1_zero_denom_counterexample` | Necessary KKT and P-stationarity condition with an explicit positive threshold $\alpha_* > 0$ (Note 3). |
| Section 2.2 & Appendix, Theorem 2.3 (`lines 237–239, 842–851`) | `isPStationary_isKKT`, `isPStationary_isLocalMin`, `isPStationary_isStrictLocalMin`, `isPStationary_isStrictLocalMin_of_pos_lam2`, `erratum4_non_unique_local_min_when_lam2_zero` | Every P-stationary point is KKT, locally optimal, and strictly locally optimal when $D^\top D + \lambda_2 I \succ 0$ or $\lambda_2 > 0$ (Note 4). |
| Section 3.1, Eqs. (10)–(18) & Algorithm 1 (`lines 250–311`) | `oenscVecStreamObj`, `augLagrangianVec`, `augLagrangianStream`, `admmYStep`, `admmYStep_isMin`, `admmXStep`, `admmXStep_isMin`, `admmUStep`, `admmIter`, `admmIter_u_succ_eq_neg_grad` | Separable stream problem, augmented Lagrangian, closed-form subproblem minimizers, and $\mathbf{u}^{k+1} = -\nabla h(\mathbf{x}^{k+1})$. |
| Section 3.1 & Appendix, Lemma 3.1 & Eq. (19) (`lines 316–322, 853–888`) | `gramMinEig`, `augLagrangianVec_uStep_sub`, `augLagrangianVec_xStep_sub_le_rayleigh`, `admmIter_augLagrangian_descent`, `erratum5_nonincreasing_fails_at_k0_or_small_sigma` | Repaired sufficient decrease for $k \ge 1$ retaining $\gamma = \lambda_{\min}(D^\top D)$ and $r = \|D^\top D\|_2 + \lambda_2$ (Note 5). |
| Section 3.1 & Appendix, Lemma 3.2 & Eq. (20) (`lines 323–328, 890–943`) | `admmIter_bounded_and_step_tendsto_zero`, `erratum6_step_not_tendsto_zero_when_sigma_lt_2r` | Iterate boundedness and vanishing step differences for $\lambda_2 > 0$ and $\sigma \ge r$ (plus counterexample for $\lambda_2 = 0, \sigma < r$) (Note 6). |
| Section 3.1 & Appendix, Theorem 3.1 (`lines 332–334, 945–956`) | `admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin` | Accumulation points of Algorithm 1 are KKT points, P-stationary points, and strict local minimizers for $\lambda_2 > 0, \sigma \ge r$. |
| Section 3.2, Definition 3.1 / Eq. (21) & Proposition 3.1 (`lines 347–358`) | `energyDistObj`, `linear_span_indepSubspaces_card_ge`, `affine_span_indepSubspaces_card_ge`, `affine_span_disjoint_affineSubspaces_card_ge`, `erratum7_linear_subspaces_three_points_counterexample` | Energy-distance support points and sample-complexity lower bounds for independent subspaces (Note 7). |
| Section 3.2 & Appendix, Lemma 3.3, Eqs. (22)–(24) & Algorithm 2 (`lines 365–399, 958–969`) | `majorizerQuad`, `norm_le_majorizerQuad`, `erratum8_majorizerQuad_zero_counterexample`, `ccpSurrogateQuad`, `ccpSupportUpdate`, `ccpSupportIter`, `energyDistObj_ccpSupportUpdate_le`, `erratum9_coincidence_zero_div_counterexample` | Quadratic norm majorizer, CCP surrogate descent, and closed-form support-point iteration (Formalization notes 8–9). |
| Section 3.2, Theorem 3.2 (`lines 403–405`) | `ccpSupportIter_clusterPt_fixedPoint`, `erratum10_saddle_point_counterexample` | Zangwill accumulation-point convergence to stationary fixed points on compact non-coincident invariant sets (Note 10). |
| Section 3.3, Algorithm 3 (OENSC) & Algorithm 4 (OENSC-S) (`lines 417–466`) | `IsOutlierAtom`, `oenscStaticRun`, `oenscDynamicStep`, `oenscDynamicRun`, `oenscDynamic_invariant`, `oenscStaticRun_sample_convergence`, `oenscDynamicRun_sample_convergence` | Online OENSC and selective outlier-triggered OENSC-S algorithms and per-sample convergence guarantees. |
