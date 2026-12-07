# Gauss-Newton Min-Max Optimization (`arXiv:2404.07172v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Neel Mishra, Bamdev Mishra, Pratik
Jawanpuria, and Pawan Kumar, *"A Gauss-Newton Approach for Min-Max Optimization in Generative
Adversarial Networks"* (`arXiv:2404.07172v1`).

## Formalization Notes

All citations below refer to the compiled source `main.tex` of
Neel Mishra, Bamdev Mishra, Pratik Jawanpuria, and Pawan Kumar, *"A Gauss-Newton Approach for
Min-Max Optimization in Generative Adversarial Networks"*, `arXiv:2404.07172v1`. Each item records a
statement discrepancy where additional hypotheses or sign conventions are required for validity
across all smooth two-player games, together with the compiling Lean counterexample and repaired
theorem in `Papers.arxiv_2404_07172`.

---

### 1. Non-Semisimple Convergence Rate and Ball Forward-Invariance in Proposition 1

- **Source location**: Section 3, Proposition 1 (`main.tex`, lines 329–340, `arXiv:2404.07172v1`).
- **Note**: Proposition 1 states that when $F : \Omega \to \Omega$ is $C^1$ on an open set
  $\Omega \subseteq \mathbb{R}^n$, $F(\bar{p}) = \bar{p}$, and every eigenvalue of $F'(\bar{p})$ has
  modulus strictly less than $1$, the error $\|F^{(k)}(p_0) - \bar{p}\|$ is
  $\mathcal{O}(|\lambda_{\max}|^k)$ as $k \to \infty$, where $\lambda_{\max}$ is the eigenvalue of
  $F'(\bar{p})$ of largest modulus. When $F'(\bar{p})$ is not diagonalizable (possessing a
  non-trivial Jordan block of size $m \ge 2$ at $\lambda_{\max}$ with $0 < |\lambda_{\max}| < 1$),
  the error decays as $\Theta(k^{m-1} |\lambda_{\max}|^k)$ and is not
  $\mathcal{O}(|\lambda_{\max}|^k)$; rather, Ostrowski's theorem gives $R$-linear convergence
  $\|F^{(k)}(p_0) - \bar{p}\| = \mathcal{O}(r^k)$ for every $r \in (\rho(F'(\bar{p})), 1)$.
  Additionally, when $\|F'(\bar{p})\| \ge 1$, Euclidean balls $B(\bar{p}, \delta)$ need not be
  forward-invariant under $F$, although adapted open neighborhoods $U \subseteq \Omega$ are
  forward-invariant.
- **Lean counterexample**: `Papers.arxiv_2404_07172.jordanDefectMap`
  (`Papers/arxiv_2404_07172/FixedPointRate.lean`), defined on $\mathbb{R}^2$ by
  $F(x_0, x_1) = (\tfrac{1}{2} x_0 + x_1, \tfrac{1}{2} x_1)$. It is $C^\infty$
  (`contDiff_jordanDefectMap`), fixes $0$ (`jordanDefectMap_zero`), and has unique complexified
  eigenvalue $\tfrac{1}{2}$ (`complexifiedSpectrum_fderiv_jordanDefectMap_zero`), yet
  `not_isBigO_jordanDefectMap_iterate` proves $\|F^{[k]}(p_0)\| \ne \mathcal{O}((1/2)^k)$ whenever
  $p_{0,1} \ne 0$, and `not_exists_ball_mapsTo_self_jordanDefectMap` proves that no Euclidean ball
  around $0$ satisfies $F(B(0, \delta)) \subseteq B(0, \delta)$.
- **Amended theorems**: `Papers.arxiv_2404_07172.tendsto_iterate_of_isFixedPt_of_eigenvalues_norm_lt_one`,
  `exists_ball_mapsTo_and_norm_iterate_sub_le`, and `exists_open_mapsTo_and_norm_iterate_sub_le`
  (`Papers/arxiv_2404_07172/FixedPointRate.lean`), proving that for every
  $r \in (\rho(F'(\bar{p})), 1)$ there exist an adapted forward-invariant open neighborhood
  $U \subseteq \Omega$ and small balls $B(\bar{p}, \delta)$ whose iterates remain in $\Omega$ and
  satisfy $\|F^{[k]}(p_0) - \bar{p}\| = \mathcal{O}(r^k)$.

---

### 2. One-Sided Block-Hessian Criterion in Lemma 1

- **Source location**: Section 3, Lemma 1 (`main.tex`, lines 312–318, `arXiv:2404.07172v1`).
- **Note**: Lemma 1 asserts an equivalence between spectral negative semidefiniteness of the
  minimax Jacobian $v'(p) = \begin{bmatrix} \nabla_{xx}^2 f & \nabla_{xy}^2 f \\ -\nabla_{yx}^2 f &
  -\nabla_{yy}^2 f \end{bmatrix}$ and the block conditions $\nabla_{xx}^2 f(x, y) \preceq 0$ and
  $\nabla_{yy}^2 f(x, y) \succeq 0$. While the block conditions (under $C^2$ regularity so that
  $\nabla_{yx}^2 f = (\nabla_{xy}^2 f)^T$) imply that $v'(p)$ is spectrally negative semidefinite,
  the converse does not hold: off-diagonal skew-symmetric coupling $\begin{bmatrix} 0 & B \\ -B^T & 0
  \end{bmatrix}$ can place all eigenvalues of $v'(p)$ strictly in the open left half-plane even when
  $\nabla_{xx}^2 f(x, y)$ has strictly positive eigenvalues.
- **Lean counterexample**: `Papers.arxiv_2404_07172.coupledQuadraticGame`
  (`Papers/arxiv_2404_07172/SaddleSpectrum.lean`), given by $f(x_0, y_0) = x_0^2 + 3 x_0 y_0 + 2 y_0^2$
  on $\mathbb{R}^1 \times \mathbb{R}^1$. Its minimax Jacobian $\begin{bmatrix} 2 & 3 \\ -3 & -4
  \end{bmatrix}$ has characteristic polynomial $(X + 1)^2$ and double eigenvalue $-1 < 0$ everywhere
  (`isSpectralNegDef_minimaxJacobianMatrix_coupledQuadraticGame`), yet $-\nabla_{xx}^2 f(p) = [-2]$
  is not positive semidefinite at any point (`not_negSemidef_hessXX_coupledQuadraticGame`).
- **Amended theorems**: `Papers.arxiv_2404_07172.isSpectralNegSemidef_minimaxJacobianMatrix_of_posSemidef`,
  `isSpectralNegDef_minimaxJacobianMatrix_of_posDef`,
  `isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_posSemidef`, and
  `isSpectralNegDef_neg_minimaxJacobianMatrix_of_posDef`
  (`Papers/arxiv_2404_07172/SaddleSpectrum.lean`).

---

### 3. Min-Max vs. Max-Min Sign Convention and Non-Sufficiency in Corollary 1

- **Source location**: Section 3, Corollary 1 (`main.tex`, lines 322–327, `arXiv:2404.07172v1`).
- **Note**: Under the paper's min-max local Nash definition Eq. (2)
  ($f(\bar{x}, y) \le f(\bar{x}, \bar{y}) \le f(x, \bar{y})$) and gradient vector field Eq. (7)
  ($v(x, y) = [\nabla_x f(x, y), -\nabla_y f(x, y)]^T$), second-order necessity at a local Nash
  equilibrium gives $\nabla_{xx}^2 f(\bar{p}) \succeq 0$ and $-\nabla_{yy}^2 f(\bar{p}) \succeq 0$, so
  $-v'(\bar{p})$ (rather than $v'(\bar{p})$) is spectrally negative semidefinite, whereas spectral
  negative (semi)definiteness of $v'(\bar{p})$ corresponds to max-min local Nash equilibria
  ($\max_x \min_y f(x, y)$). Moreover, spectral negative definiteness of $v'(\bar{p})$ (or
  $-v'(\bar{p})$) at a stationary point does not imply that $\bar{p}$ is a local Nash equilibrium under
  either convention.
- **Lean counterexamples** (`Papers/arxiv_2404_07172/SaddleSpectrum.lean`):
  1. `Papers.arxiv_2404_07172.bilinearSaddleGame` ($f(x_0, y_0) = x_0^2 - y_0^2$): $(0, 0)$ is a
     strict min-max local Nash equilibrium (`isStrictLocalNashEq_bilinearSaddleGame_zero`), yet
     $v'(0, 0) = 2 I_2$ has eigenvalue $+2 > 0$
     (`not_isSpectralNegSemidef_minimaxJacobianMatrix_bilinearSaddleGame`).
  2. `Papers.arxiv_2404_07172.coupledQuadraticGame` ($f(x_0, y_0) = x_0^2 + 3 x_0 y_0 + 2 y_0^2$):
     $(0, 0)$ is stationary (`minimaxVec_coupledQuadraticGame_zero`) and $v'(0, 0)$ has double
     eigenvalue $-1 < 0$ (`isSpectralNegDef_minimaxJacobianMatrix_coupledQuadraticGame`), yet $(0, 0)$
     is neither a min-max local Nash equilibrium (`not_isLocalNashEq_coupledQuadraticGame_zero`) nor
     a max-min local Nash equilibrium (`not_isMaxMinLocalNashEq_coupledQuadraticGame_zero`).
- **Amended theorems** (`Papers/arxiv_2404_07172/SaddleSpectrum.lean`):
  - Necessary conditions: `isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_isLocalNashEq` (for
    `IsLocalNashEq`) and `isSpectralNegSemidef_minimaxJacobianMatrix_of_isMaxMinLocalNashEq` (for
    `IsMaxMinLocalNashEq`).
  - Second-order sufficient conditions via block-Hessian definiteness:
    `isStrictLocalNashEq_of_stationary_of_posDef` and `isLocalNashEq_of_stationary_of_posDef` (for
    $\min_x \max_y$ under $\nabla_{xx}^2 f(\bar{p}) \succ 0$ and $-\nabla_{yy}^2 f(\bar{p}) \succ 0$),
    and `isStrictMaxMinLocalNashEq_of_stationary_of_posDef` and
    `isMaxMinLocalNashEq_of_stationary_of_posDef` (for $\max_x \min_y$ under
    $-\nabla_{xx}^2 f(\bar{p}) \succ 0$ and $\nabla_{yy}^2 f(\bar{p}) \succ 0$).

---

### 4. Missing Spectral Hypothesis and Regularization Range in Lemma 2

- **Source location**: Section 3, Lemma 2 (`main.tex`, lines 368–381, `arXiv:2404.07172v1`).
- **Note**: Lemma 2 (lines 368–370) states that if $\bar{p}$ is a stationary
  point of $v$, then $A(\bar{p}) v'(\bar{p})$ is negative definite for some $\lambda < 1$. Because
  $A(\bar{p}) v'(\bar{p}) = (1/\lambda - 1) v'(\bar{p})$ at stationary points (Eq. (9)),
  spectral negative definiteness of $A(\bar{p}) v'(\bar{p})$ requires both that $v'(\bar{p})$ is
  spectrally negative definite (so a pure stationary point or a min-max local Nash equilibrium where
  $-v'(\bar{p})$ rather than $v'(\bar{p})$ is spectrally negative definite does not suffice) and that
  $\lambda \in (0, 1)$ (since $B(\bar{p}) = \lambda I$ is singular at $\lambda = 0$ and
  $1/\lambda - 1 < 0$ for $\lambda < 0$).
- **Lean counterexamples** (`Papers/arxiv_2404_07172/Convergence.lean`):
  1. `Papers.arxiv_2404_07172.skewBilinearGame` ($f(x_0, y_0) = x_0 y_0$): $(0, 0)$ is both a
     stationary point (`minimaxVec_skewBilinearGame_zero`) and a global min-max and max-min Nash
     equilibrium (`isLocalNashEq_skewBilinearGame_zero`, `isMaxMinLocalNashEq_skewBilinearGame_zero`),
     yet for every $\lambda \ne 0$, $A(0, 0) v'(0, 0)$ has purely imaginary eigenvalues
     $\pm i(1/\lambda - 1)$ with real part $0$
     (`not_isSpectralNegDef_precondMatrix_mul_skewBilinearGame`).
  2. `Papers.arxiv_2404_07172.bilinearSaddleGame` ($f(x_0, y_0) = x_0^2 - y_0^2$): $(0, 0)$ is a
     strict min-max local Nash equilibrium, yet for every $\lambda \in (0, 1)$, $A(0, 0) v'(0, 0)$ has
     positive eigenvalue $2(1/\lambda - 1) > 0$
     (`not_isSpectralNegDef_precondMatrix_mul_bilinearSaddleGame`).
- **Amended theorems** (`Papers/arxiv_2404_07172/Convergence.lean`):
  `precondMatrix_mul_minimaxJacobianMatrix_of_stationary`,
  `isSpectralNegDef_precondMatrix_mul_minimaxJacobianMatrix`,
  `exists_lam_lt_one_isSpectralNegDef_precondMatrix_mul`, and the min-max local Nash counterpart
  `isSpectralNegDef_neg_precondMatrix_mul_minimaxJacobianMatrix`.

---

### 5. Step-Size and Regularity Restrictions in Lemma 3 and Corollary 2

- **Source location**: Section 3, Lemma 3 (Eq. (11), Eq. (10), lines 385–394) and Corollary 2
  (lines 396–401) in `main.tex` (`arXiv:2404.07172v1`).
- **Note**: In Lemma 3 and Corollary 2, $\sigma = h(1/\lambda - 1)$ is
  defined via Eq. (10), and Corollary 2 states local convergence for $\sigma$
  defined in Eq. (9) without including in its statement the required parameter restrictions
  $\lambda \in (0, 1)$ and $0 < h(1/\lambda - 1) < \frac{1}{|\mathrm{Re}(\xi)|}
  \frac{2}{1 + (\mathrm{Im}(\xi)/\mathrm{Re}(\xi))^2}$ for every eigenvalue $\xi$ of $v'(\bar{p})$
  (used in its proof at line 400), $C^2$ regularity of $f$ in an open neighborhood of $\bar{p}$ (so
  $F$ is $C^1$), and the descent–ascent sign ($-h$ in the fixed-point update Eq. (3), cf. Remark 1)
  when $\bar{p}$ is a strict min-max local Nash equilibrium of $\min_x \max_y f(x, y)$ rather than a
  max-min saddle point. When $\lambda > 1$ and $h > 0$, $\sigma < 0$ trivially satisfies the upper
  bound Eq. (11) while $I + \sigma U$ has eigenvalues of modulus strictly greater than $1$;
  when $\lambda \in (0, 1)$ and $h > 0$ are chosen so that $\sigma$ exceeds the Hurwitz upper bound,
  Algorithm 1 need not converge to $\bar{p}$ on any neighborhood.
- **Lean counterexamples**:
  1. `Papers.arxiv_2404_07172.not_eigenvalues_one_add_sigma_norm_lt_one_of_one_lt_lam`
     (`Papers/arxiv_2404_07172/SaddleSpectrum.lean`): exhibits an explicit counterexample witness
     ($U = -I_1 \in \mathbb{R}^{1 \times 1}$, $h = 1 > 0$, $\lambda = 2 > 1$) where $U$ is spectrally
     negative definite (unique eigenvalue $\xi = -1$), $\sigma = h(1/\lambda - 1) = -1/2$ satisfies
     Eq. (11) ($-1/2 < \mathrm{hurwitzStepBound}(-1) = 2$), yet $I + \sigma U$ has eigenvalue
     $3/2$ with $\|3/2\| \ge 1$.
  2. `Papers.arxiv_2404_07172.decoupledStableGame` (`Papers/arxiv_2404_07172/Convergence.lean`,
     $f(x_0, y_0) = -x_0^2 + y_0^2$): $(0, 0)$ is stationary (`minimaxVec_decoupledStableGame_zero`)
     and $v'(0, 0) = -2 I_2$ has double eigenvalue $-2 < 0$
     (`isSpectralNegDef_minimaxJacobianMatrix_decoupledStableGame`), yet for $\lambda = 1/2$ and
     $h = 51/49$ ($\sigma = 51/49 > \mathrm{hurwitzStepBound}(-2) = 1$), every open neighborhood $U$
     of $(0, 0)$ contains a point $p_0 \in U$ whose Algorithm 1 iterates remain strictly bounded away
     from $(0, 0)$ (`not_tendsto_algOneIter_large_step`).
- **Amended theorems**: `eigenvalues_one_add_sigma_norm_lt_one_iff` and
  `complexifiedSpectrum_one_add_sigma_norm_lt_one_iff` (`Papers/arxiv_2404_07172/SaddleSpectrum.lean`),
  and `fixedPointMap_locally_convergent`, `algOneIter_locally_convergent`,
  `exists_stepSize_algOneIter_locally_convergent`, `algOneIter_locally_convergent_of_maxMinPosDef`,
  and `algOneIter_descentAscent_locally_convergent_of_minMaxPosDef`
  (`Papers/arxiv_2404_07172/Convergence.lean`).

## Source & Attribution

- **Title**: *A Gauss-Newton Approach for Min-Max Optimization in Generative Adversarial Networks*
- **Author(s)**: Neel Mishra, Bamdev Mishra, Pratik Jawanpuria, Pawan Kumar
- **Copyright**: Copyright © 2024 Neel Mishra, Bamdev Mishra, Pratik Jawanpuria, Pawan Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07172 (`arXiv:2404.07172v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  All mathematical definitions, equations, algorithms, spectral stability criteria, local $R$-linear
  convergence theorems, explicit counterexamples/repairs, and per-step operation complexity bounds in
  Sections 1–3 and Section 4.4 of `main.tex` (`arXiv:2404.07172v1`).
  Every declaration compiles with zero `sorry`s and zero custom axioms (`#print axioms`).
- **Out of formal scope**: Sections 4.1–4.3 (empirical image-generation experiments and wall-clock
  benchmarks on MNIST, FashionMNIST, CIFAR10, FFHQ, and LSUN) and the empirical timing numbers in
  Section 4.4.

## Module Overview

- [FixedPointRate.lean](Papers/arxiv_2404_07172/FixedPointRate.lean): Spectral radius `spectralRadiusCLM` of bounded
  $\mathbb{R}$-linear endomorphisms, Gelfand operator-norm decay
  `exists_opNorm_pow_le_of_spectralRadiusCLM_lt`, Ostrowski local $R$-linear convergence
  `tendsto_iterate_of_isFixedPt_of_eigenvalues_norm_lt_one` (Section 3, Proposition 1), and the
  defective $2 \times 2$ Jordan block counterexample `jordanDefectMap`.
- [Solver.lean](Papers/arxiv_2404_07172/Solver.lean): Isometric product-sum equivalence `prodSumEquiv`, min-max and max-min
  local Nash equilibria (`IsLocalNashEq`, `IsStrictLocalNashEq`, `IsMaxMinLocalNashEq`,
  `IsStrictMaxMinLocalNashEq`), minimax gradient vector field `minimaxVec` / `minimaxField`, block
  Jacobian `minimaxJacobianMatrix` (`hessXX`, `hessXY`, `hessYX`, `hessYY`), Gauss-Newton
  preconditioner `gaussNewtonMatrix` (symmetry, positive definiteness, invertibility), exact
  Sherman-Morrison inverse `shermanMorrisonInv`, preconditioner matrix `precondMatrix`, fixed-point
  map `fixedPointMap`, Algorithm 1 (`algOneStep`, `algOneIter`), adaptive momentum Algorithm 2
  (`AdaptiveState`, `algTwoInit`, `algTwoStep`, `algTwoIter`), and per-step arithmetic operation
  count `algOneFlopCount`.
- [SaddleSpectrum.lean](Papers/arxiv_2404_07172/SaddleSpectrum.lean): Spectral definiteness predicates (`IsSpectralNegDef`,
  `IsSpectralNegSemidef`, `IsSpectralPosDef`, `IsSpectralPosSemidef`), block-Hessian spectral
  criteria (Section 3, Lemma 1), second-order local Nash necessary and sufficient conditions
  (Section 3, Corollary 1), explicit counterexamples `coupledQuadraticGame` and
  `bilinearSaddleGame`, and the Hurwitz step-size bound `hurwitzStepBound` (Section 3, Lemma 3).
- [Convergence.lean](Papers/arxiv_2404_07172/Convergence.lean): $C^1$ regularity `contDiffOn_fixedPointMap` and general
  Fréchet derivative `hasFDerivAt_fixedPointMap` (Eq. (8)), stationary preconditioned Jacobian
  spectral negative definiteness (Section 3, Lemma 2) with counterexamples `skewBilinearGame` and
  `bilinearSaddleGame`, local $R$-linear convergence theorems (`fixedPointMap_locally_convergent`,
  `algOneIter_locally_convergent`, `exists_stepSize_algOneIter_locally_convergent`,
  `algOneIter_locally_convergent_of_maxMinPosDef`,
  `algOneIter_descentAscent_locally_convergent_of_minMaxPosDef`), large-step divergence
  counterexample `decoupledStableGame` (`not_tendsto_algOneIter_large_step`), concrete
  non-degenerate convergence witness `coupledQuadraticGame_algOneIter_convergence_witness`, and
  asymptotic $\mathcal{O}(m + n)$ complexity `algOneFlopCount_isBigO`.
- `## Formalization Notes`: Detailed mathematical analysis, compiling Lean counterexamples, and
  amended statements for five Section 3 statement discrepancies in `arXiv:2404.07172v1`.

## Source Correspondence

| Paper Location (`main.tex`, `arXiv:2404.07172v1`) | Lean Declarations (`Papers.arxiv_2404_07172`) |
|:--- |:--- |
| Sec. 1.1, Eq. (1), Eq. (2) | `IsLocalNashEq`, `IsStrictLocalNashEq`, `IsMaxMinLocalNashEq`, `IsStrictMaxMinLocalNashEq` |
| Sec. 1.2, Table 1 | `tableOnePlayerUpdate_eq`, `tableOnePlayerUpdate_apply` |
| Sec. 2, Eq. (3)–Eq. (6), Remark 1 | `gaussNewtonMatrix`, `posDef_gaussNewtonMatrix`, `shermanMorrisonInv`, `inv_gaussNewtonMatrix_eq_shermanMorrison`, `precondMatrix`, `precondMatrix_mulVec_eq`, `fixedPointMap` |
| Sec. 2, Algorithm 1, Algorithm 2 | `algOneStep`, `algOneIter`, `algOneStep_eq_fixedPointMap`, `AdaptiveState`, `algTwoInit`, `algTwoStep`, `algTwoIter`, `algTwoStep_stationary` |
| Sec. 3, Eq. (7), Jacobian $v'(x, y)$ | `gradX`, `gradY`, `minimaxVec`, `minimaxField`, `hessXX`, `hessXY`, `hessYX`, `hessYY`, `minimaxJacobianMatrix`, `hasFDerivAt_minimaxField` |
| Sec. 3, Remark 2 | `IsSpectralNegDef`, `IsSpectralNegSemidef`, `IsSpectralPosDef`, `IsSpectralPosSemidef` |
| Sec. 3, Lemma 1 | `isSpectralNegSemidef_minimaxJacobianMatrix_of_posSemidef`, `isSpectralNegDef_minimaxJacobianMatrix_of_posDef`, `not_negSemidef_hessXX_coupledQuadraticGame` |
| Sec. 3, Corollary 1 | `isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_isLocalNashEq`, `isSpectralNegSemidef_minimaxJacobianMatrix_of_isMaxMinLocalNashEq`, `isStrictLocalNashEq_of_stationary_of_posDef`, `isStrictMaxMinLocalNashEq_of_stationary_of_posDef`, `not_isSpectralNegSemidef_minimaxJacobianMatrix_bilinearSaddleGame`, `not_isLocalNashEq_coupledQuadraticGame_zero` |
| Sec. 3, Proposition 1 | `tendsto_iterate_of_isFixedPt_of_eigenvalues_norm_lt_one`, `exists_ball_mapsTo_and_norm_iterate_sub_le`, `not_isBigO_jordanDefectMap_iterate` |
| Sec. 3, Eq. (8), Eq. (9) | `contDiffOn_fixedPointMap`, `hasFDerivAt_fixedPointMap`, `precondMatrix_zero`, `hasFDerivAt_fixedPointMap_of_stationary` |
| Sec. 3, Lemma 2 (lines 368–381) | `precondMatrix_mul_minimaxJacobianMatrix_of_stationary`, `isSpectralNegDef_precondMatrix_mul_minimaxJacobianMatrix`, `exists_lam_lt_one_isSpectralNegDef_precondMatrix_mul`, `not_isSpectralNegDef_precondMatrix_mul_skewBilinearGame`, `not_isSpectralNegDef_precondMatrix_mul_bilinearSaddleGame` |
| Sec. 3, Lemma 3, Eq. (11), Eq. (10) | `hurwitzStepBound`, `norm_one_add_smul_lt_one_iff`, `eigenvalues_one_add_sigma_norm_lt_one_iff`, `complexifiedSpectrum_one_add_sigma_norm_lt_one_iff`, `not_eigenvalues_one_add_sigma_norm_lt_one_of_one_lt_lam` |
| Sec. 3, Corollary 2 (lines 396–401) | `eigenvalues_fderiv_fixedPointMap_norm_lt_one_iff`, `fixedPointMap_locally_convergent`, `algOneIter_locally_convergent`, `exists_stepSize_algOneIter_locally_convergent`, `algOneIter_locally_convergent_of_maxMinPosDef`, `algOneIter_descentAscent_locally_convergent_of_minMaxPosDef`, `not_tendsto_algOneIter_large_step`, `coupledQuadraticGame_algOneIter_convergence_witness` |
| Sec. 4.4, complexity analysis | `algOneFlopCount`, `algOneFlopCount_eq`, `algOneFlopCount_isBigO` |
