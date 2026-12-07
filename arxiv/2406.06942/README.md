# Optimal Matrix-Mimetic Tensor Algebras via Variable Projection (`arXiv:2406.06942`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, theorems, corollaries, and analytical examples of **Elizabeth Newman and Katherine Keegan**, *Optimal Matrix-Mimetic Tensor Algebras via Variable Projection* (`arXiv:2406.06942v1`, 2025-07-29; *SIAM Journal on Matrix Analysis and Applications*, DOI: `10.1137/24m1702635`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Elizabeth Newman and Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable Projection*, `arXiv:2406.06942v1` (*SIAM Journal on Matrix Analysis and Applications*, 2025-07-29, DOI: https://doi.org/10.1137/24m1702635).

The notes below record mathematical statement and derivation discrepancies identified in the compiled LaTeX source of `arXiv:2406.06942v1`, together with the corresponding machine-checked counterexamples and amended theorems proved in `Papers.arxiv_2406_06942` under standard Lean axioms.

---

### 1. Frobenius-Norm vs. Transform-Slice Ordering in the `t`-SVDM (Definition 2.10, Theorem 2.1)

- **Source location**: `Newman_OptimalTensorAlgebras_ArXiv.tex`, Section 2.3, Definition 2.10 (lines 282–291) and Theorem 2.1 (lines 314–328).
- **Note**: Definition 2.10 orders the diagonal tubes of $\mathbf{S}$ only by spatial Frobenius norm $\|\mathbf{S}_{1,1,:}\|_F \ge \|\mathbf{S}_{2,2,:}\|_F \ge \cdots \ge \|\mathbf{S}_{r,r,:}\|_F$. Under Frobenius-norm ordering alone, a single slice can concentrate energy in tube $1$ while having zero singular value in another slice, so truncating to the first $k$ tubes need not select the top $k$ singular values in every transform-domain frontal slice $\widehat{\mathbf{A}}_{:,:,i}$ and can fail Eckart–Young optimality.
- **Counterexample**: `Papers.arxiv_2406_06942.exists_weakTSVDM_suboptimal_fin_two` (`Papers/arxiv-2406.06942/VarProPrototypes.lean`) constructs a $2 \times 2 \times 2$ real tensor at $\mathbf{M} = \mathbf{I}_2$ with diagonal tubes $(2, 0)$ and $(1, 1)$ ($\|(2, 0)\|_F = 2 > \sqrt{2} = \|(1, 1)\|_F$) whose rank-$1$ truncation has squared Frobenius error $1$, whereas an explicit $t$-rank-$1$ tensor achieves error $0$.
- **Formalization**: `TubalTensor.TubalArray.TubalFullSVD.IsTSVDM` (`PaperLib/LinearAlgebra/TubalTensor/SVD.lean`) enforces nonincreasing nonnegative singular values $(\widehat{\mathbf{S}})_{1,1,i} \ge \cdots \ge (\widehat{\mathbf{S}})_{r,r,i} \ge 0$ in each transform-domain frontal slice (implying Frobenius-norm ordering on orthogonal/scaled-orthogonal $\mathbf{M}$), under which `Papers.arxiv_2406_06942.starM_eckart_young` proves Theorem 2.1 in full generality.

---

### 2. Omitted Outer Mode-3 Transformation Variation in Truncated `t`-SVDM Gradients (Equations (3.13)–(3.14), Appendix E.1)

- **Source location**: `Newman_OptimalTensorAlgebras_ArXiv.tex`, Section 3.4.2, equations `(3.13)`–`(3.14)` (lines 533–547) and `sections/S_02_02_tsvdm_derivatives.tex`, Appendix E.1 (Step (1), line 18).
- **Note**: Forward evaluation of the rank-$k$ truncated $t$-SVDM ends with $\mathbf{X}_{\mathrm{low}}(\mathbf{M}) = \widehat{\mathbf{A}}_k(\mathbf{M}) \times_3 \mathbf{M}^\top$, which depends on $\mathbf{M}$ both through the transform-domain truncated SVD $\widehat{\mathbf{A}}_k(\mathbf{M})$ and through the outer pullback $\times_3 \mathbf{M}^\top$. Step (1) of Appendix E.1 differentiates $\mathbf{A}_k$ using the tensor-argument adjoint of Lemma D.1 alone and omits the matrix-argument adjoint of Lemma D.1, yielding `(3.14)`. When evaluated at the inner residual $\mathbf{R} = \mathbf{X}_{\mathrm{low}}(\mathbf{M}) - \mathbf{A}$, slicewise Eckart–Young orthogonality ($\widehat{\mathbf{U}}_{:,1:k,i}^\top \widehat{\mathbf{R}}_{:,:,i} = \mathbf{0}$ and $\widehat{\mathbf{R}}_{:,:,i} \widehat{\mathbf{V}}_{:,1:k,i} = \mathbf{0}$) forces all three upstream $\star_{\mathbf{M}}$-product arguments in `(3.14)`—and hence the entire operator `(3.14)`—to vanish identically (`Papers.arxiv_2406_06942.paperTSVDMFactorGradOp_eq_zero_of_isTSVDM`).
- **Counterexample**: `Papers.arxiv_2406_06942.diagSwitchTensor_pi_div_eight_counterexample_and_repair` (`Papers/arxiv-2406.06942/PrototypeDerivatives.lean`) evaluates $\overline{\Phi}_{\mathrm{low}}(\mathbf{M}(\theta)) = 4 \sin^2 \theta$ on the $2 \times 2 \times 2$ tensor with slices $\mathrm{diag}(2, 0)$ and $\mathrm{diag}(0, 2)$ along planar rotations $\mathbf{M}(\theta)$ at $\theta = \pi / 8$ (where both transform slices have strictly positive distinct singular values $2 \cos(\pi / 8) > 2 \sin(\pi / 8) > 0$), showing $\frac{d}{d\theta}\overline{\Phi}_{\mathrm{low}}(\mathbf{M}(\theta))\big|_{\theta=\pi/8} = 2\sqrt{2} \ne 0$ while `(3.14)` evaluates to $\mathbf{0}$.
- **Formalization**: Retaining the outer $\times_3 \mathbf{M}^\top$ derivative yields $\mathbf{M} (\mathbf{X}_{\mathrm{low}}(\mathbf{M}))_{(3)} (\mathbf{R}(\mathbf{M}))_{(3)}^\top$, formalized as `Papers.arxiv_2406_06942.repairedLowRankEuclideanGrad` and `repairedLowRankRiemannianGrad` and proved exact along smooth truncated-SVD branches in `hasGradientAt_repairedLowRank_of_svd_branch`.

---

### 3. Finite-Difference Underlying Matrix Subalgebra Formula (Table 2, Row 4)

- **Source location**: `sections/S_01_underlying_algebra.tex`, Appendix B, Table 2, Row 4 (line 27).
- **Note**: For the finite-difference matrix $\mathbf{D} = \mathrm{bidiag}(1, -1)$, Row 4 displays $R_{\mathbf{D}}[\mathbf{a}] = 2\,\mathrm{triu}(\mathbf{b}\mathbf{1}\mathbf{a}^\top) - \mathrm{diag}(\mathbf{a})$ with $3 \times 3$ illustration $\begin{bsmallmatrix} a_1 & 2a_2 & 2a_3 \\ 0 & a_2 & 2a_3 \\ 0 & 0 & a_3 \end{bsmallmatrix}$. Aside from the stray typographical $\mathbf{b}$, for every $n \ge 2$ over characteristic zero the displayed matrices fail to commute on standard basis tubes $\mathbf{e}_0, \mathbf{e}_1$ ($(A B)_{0,1} = 2 \ne 0 = (B A)_{0,1}$), whereas $\mathbf{M}^{-1}\mathrm{diag}(\mathbf{M}\mathbf{a})\mathbf{M}$ is commutative for every invertible $\mathbf{M}$.
- **Counterexamples**: `Papers.arxiv_2406_06942.not_exists_isUnit_det_forall_tubalAlgMatrix_eq_paperFiniteDiffFormula`, `tubalAlgMatrix_upperBidiagDiff_ne_paperFiniteDiffFormula_fin_three`, and `tubalAlgMatrix_lowerBidiagDiff_ne_paperFiniteDiffFormula_fin_three` (`Papers/arxiv-2406.06942/FiniteDifferenceAlgebra.lean`).
- **Formalization**: Exact closed-form formulas for $\mathbf{D}^{-1}\mathrm{diag}(\mathbf{D}\mathbf{a})\mathbf{D}$ under both upper-bidiagonal and lower-bidiagonal conventions of $\mathrm{bidiag}(1, -1)$ are proved for arbitrary dimension $n$ in `Papers.arxiv_2406_06942.tubalAlgMatrix_upperBidiagDiff` and `tubalAlgMatrix_lowerBidiagDiff` (with $3 \times 3$ specializations `tubalAlgMatrix_upperBidiagDiff_fin_three` and `tubalAlgMatrix_lowerBidiagDiff_fin_three`).

---

### 4. Missing Transpose on $\delta \mathbf{V}$ in Matrix SVD Reverse-Mode Derivative (Equation (E.2c))

- **Source location**: `sections/S_02_tsvdm_derivatives.tex`, Appendix E, equation `(E.2c)` (line 46).
- **Note**: For $\mathbf{A} \in \mathbb{R}^{n_1 \times n_2}$ with $r = \min(n_1, n_2)$ and economic SVD $\mathbf{A} = \mathbf{U}\mathbf{\Sigma}\mathbf{V}^\top$ ($\mathbf{V} \in \mathbb{R}^{n_2 \times r}$), equation `(E.2c)` writes $\nabla_{\mathbf{A}}\mathbf{V}(\delta\mathbf{V}) = \mathbf{U}[\mathbf{\Sigma}(\mathbf{F} \odot (\mathbf{V}^\top \delta\mathbf{V} - \delta\mathbf{V}^\top \mathbf{V}))\mathbf{V}^\top + \mathbf{\Sigma}^{-1}\delta\mathbf{V}(\mathbf{I}_{n_2} - \mathbf{V}\mathbf{V}^\top)]$. When $n_1 < n_2$, $\mathbf{\Sigma}^{-1} \in \mathbb{R}^{r \times r}$ and $\delta\mathbf{V} \in \mathbb{R}^{n_2 \times r}$ have incompatible inner dimensions (while for $r = n_2$, $\mathbf{I}_{n_2} - \mathbf{V}\mathbf{V}^\top = \mathbf{0}$); the normal-complement term requires $\delta\mathbf{V}^\top \in \mathbb{R}^{r \times n_2}$.
- **Counterexample**: `Papers.arxiv_2406_06942.svdFactorGradV_untransposed_padded_counterexample` (`Papers/arxiv-2406.06942/FundamentalDerivatives.lean`) exhibits a smooth $2 \times 2$ rank-$1$ SVD curve on which the untransposed expression evaluates to $0$ while the directional derivative equals $1$.
- **Formalization**: `Papers.arxiv_2406_06942.svdFactorGradV` replaces $\delta\mathbf{V}$ by $\delta\mathbf{V}^\top$ in the orthogonal-complement term, with exact Frobenius adjointness proved in `inner_svdFactorGradV` and verified on a rectangular $1 \times 2$ curve in `svdFactorGradV_curve_fin1_fin2`.

---

### 5. Reversed Dimension Inequality $n_1 \le p$ in `t`-Linear Regression Uniqueness (Theorem F.3)

- **Source location**: `sections/S_03_prototype_invariance.tex`, Appendix F.1, Theorem F.3 (lines 98–101).
- **Note**: For $\mathbf{A} \in \mathbb{R}^{n_1 \times p \times n_3}$, Theorem F.3 states that $\mathbf{X}_{\mathrm{reg}}(\mathbf{M})$ is unique if $n_1 \le p$ and $\mathrm{implicit\text{-}rank}(\mathbf{A}) = n_3 \min(n_1, p)$. When $0 < n_1 < p$ (with $n_2, n_3 > 0$), $\min(n_1, p) = n_1 < p$, so every transform slice $\widehat{\mathbf{A}}_{:,:,i} \in \mathbb{R}^{n_1 \times p}$ has a nontrivial right nullspace and $\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{A} \in \mathbb{R}^{p \times p \times n_3}$ is singular.
- **Counterexamples**: `Papers.arxiv_2406_06942.exists_infinite_tLinReg_minimizers_of_lt` and `exists_distinct_tLinReg_minimizers_fin_one_two` (`Papers/arxiv-2406.06942/VarProPrototypes.lean`) construct full-implicit-rank tensors for every $0 < n_1 < p$ admitting infinitely many distinct inner least-squares minimizers.
- **Formalization**: Under the overdetermined full-column-rank condition $p \le n_1$ and $\mathrm{implicit\text{-}rank}(\mathbf{A}) = n_3 \min(n_1, p) = n_3 p$, `Papers.arxiv_2406_06942.tLinRegSol_unique_of_full_col_implicitRank` proves $\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{A}$ is $\star_{\mathbf{M}}$-invertible and $\mathbf{X}_{\mathrm{reg}}(\mathbf{M}) = (\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{A})^{-1} \star_{\mathbf{M}} (\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{B})$ is the unique least-squares minimizer.

---

### 6. Sign in Transform Frontal Slice of the Unbounded Pseudoinverse Example (Appendix G, Example G.1)

- **Source location**: `sections/S_04_bounded_operator_norm.tex`, Appendix G, Example G.1 (line 21).
- **Note**: For $\mathbf{A}_{:,:,1} = \mathbf{I}_2$, $\mathbf{A}_{:,:,2} = \begin{bsmallmatrix} 1 & 0 \\ 0 & 0 \end{bsmallmatrix}$, and $\mathbf{M}(\theta) = \begin{bsmallmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{bsmallmatrix}$, the second row of $\mathbf{M}(\theta)$ is $[\sin\theta, \cos\theta]$, so the $(1, 1)$ entry of $(\mathbf{A} \times_3 \mathbf{M}(\theta))_{:,:,2}$ is $\sin\theta \cdot 1 + \cos\theta \cdot 1 = \cos\theta + \sin\theta$ rather than $\cos\theta - \sin\theta$.
- **Counterexample and formalization**: `Papers.arxiv_2406_06942.frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D_ne_sub` and `frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D` (`Papers/arxiv-2406.06942/OperatorNormExamples.lean`). On $(0, \arctan(1/2)]$, the smallest positive singular value across both transform slices remains $\sin\theta$, so $\|\mathbf{A}^\dagger\| = (\sin\theta)^{-1} \to +\infty$ as $\theta \to 0^+$ holds unchanged (`unbounded_starMOpNorm_starMPinv_unboundedPinvExampleTensor`).

---

### 7. Omitted Mode-3 and Commutation Permutations in Vectorized Jacobians and Hessians (Lemmas H.4–H.5)

- **Source location**: `sections/S_07_04_technical_details.tex`, Appendix H.4, Lemma H.4 (lines 129–143) and Lemma H.5 (lines 194–203); `sections/S_07_03_bounded_hessian_implication.tex`, Appendix H.3, equation `(H.18b)` (line 28); and `sections/S_07_01_outline.tex`, Appendix H.1, equations `(H.2)`–`(H.3)` (lines 6 & 14).
- **Note**:
  1. In $J_1, J_2, J_4, J_5$ (Lemmas H.4–H.5), $(\mathbf{I}_{n_1 n_2} \otimes \mathbf{M}^\top)$ acts on $\mathrm{vec}(\widehat{\mathbf{C}}_{(3)})$ while the block-diagonal facewise factor outputs $\mathrm{vec}(\widehat{\mathbf{C}}) = \mathbf{P}_{n_1 n_2 n_3}\mathrm{vec}(\widehat{\mathbf{C}}_{(3)})$, omitting $\mathbf{P}_{n_1 n_2 n_3}^\top$ between them (and $J_4, J_5$ write $\mathbf{P}$ in place of $\mathbf{P}^\top$ on the right).
  2. In `S_07_01_outline.tex` lines 6 & 14 (`(H.2)`–`(H.3)`) and line 28 of `S_07_03_bounded_hessian_implication.tex` (`(H.18b)`), vectorizing the transposed-factor terms omits the commutation permutation $\mathbf{Q}$ (`vecTransposePerm`), reversing the sign of the Riemannian curvature correction on skew-symmetric tangent matrices.
- **Counterexamples**: `Papers.arxiv_2406_06942.paperStarMVecJac₁Fin_mulVec_ne`, `paperStarMVecJac₂Fin_mulVec_ne`, `paperStarMVecJac₄Fin_mulVec_ne`, `paperStarMVecJac₅Fin_mulVec_ne` (`Papers/arxiv-2406.06942/VectorizationBounds.lean`), and `outlineHessianKronecker_sign_counterexample` (`Papers/arxiv-2406.06942/HessianConvergence.lean`).
- **Formalization**: Inserting the orthogonal permutation factors yields the exact identities `Papers.arxiv_2406_06942.tensorVec_starM_eq_starMVecJac₁_mulVec`–`tensorVec_starM_eq_starMVecJac₅_mulVec`, `vec_tLinRegGradCore₁_eq_one_kronecker_approx`, and `orthogonalRiemannianHessBilin_eq_tangent_kronecker`, while preserving every Frobenius norm bound identically.

---

### 8. Quadratic $C^2$ Scaling of Normal-Equation Gram Pseudoinverses (Lemma H.1, Equation (H.44))

- **Source location**: `sections/S_07_02_bounded_gradient.tex`, Appendix H.2, proof of Lemma H.1 (equations `(H.13)`–`(H.15)`, lines 60–75), and `sections/S_07_04_technical_details.tex`, Appendix H.4, equation `(H.44)` (line 263).
- **Note**: Under $\|\mathbf{A}^\dagger\| \le C$, equation `(H.13)` (line 61 of `S_07_02_bounded_gradient.tex`) writes $\|(\widehat{\mathbf{A}}_{:,:,i}^\top \widehat{\mathbf{A}}_{:,:,i})^\dagger\|_F = \sqrt{\sum_{j=1}^{\min(n_1,n_2)} \widehat{\sigma}_{j,j,i}^{-2}} \le C\sqrt{\min(n_1,n_2)}$ (linear in $C$), which is propagated into the normal-equation solution bound `(H.14)` (line 66), Euclidean gradient bound `(H.15)` (lines 73–74), and `\|J_5(\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{A}, \mathbf{M})^\dagger\|_F` (`(H.44)`). Because the nonzero singular values of the Gram slice $\widehat{\mathbf{A}}_{:,:,i}^\top \widehat{\mathbf{A}}_{:,:,i}$ are $\widehat{\sigma}_{j,j,i}^2$, its Moore–Penrose pseudoinverse has singular values $\widehat{\sigma}_{j,j,i}^{-2} \le C^2$.
- **Counterexample**: `Papers.arxiv_2406_06942.boundedGradDisplayCounterexample_refutes_linear_C` (`Papers/arxiv-2406.06942/HessianConvergence.lean`) gives an explicit $2 \times 1 \times 2$ system at $\mathbf{M} = \mathbf{I}_2$ with $C = 1000$ that simultaneously violates the linear-$C$ inequalities `(H.13)`–`(H.15)` on $\|(\widehat{\mathbf{A}}_i^\top \widehat{\mathbf{A}}_i)^\dagger\|_F$, $\|\mathbf{X}(\mathbf{M})\|_F$, and $\|\nabla \overline{\Phi}_{\mathrm{reg}}(\mathbf{M})\|_F$.
- **Formalization**: Both the direct scale-invariant bound $\|\nabla \overline{\Phi}_{\mathrm{reg}}(\mathbf{M})\|_F \le 2\|\mathbf{B}\|_F^2 + C\|\mathbf{B}\|_F^2\|\mathbf{A}\|_F$ (`norm_tLinRegEuclideanGrad_le`) and the $C^2$-corrected Gram bound $2\|\mathbf{B}\|_F^2 + C^2\sqrt{n_3\min(n_1,p)}\|\mathbf{B}\|_F^2\|\mathbf{A}\|_F^2$ (`norm_tLinRegEuclideanGrad_le_gram`, `exists_norm_tLinRegEuclideanGrad_le`, and `norm_pinv_starMVecJac₅_transpose_starM_self_le`) hold uniformly across $\mathbf{M} \in \mathcal{O}_{n_3}$, leaving the qualitative statement of Lemma H.1 intact.

---

### 9. Rank-Deficient Nullspace Variation and Chain-Rule Composition in Lemma H.6

- **Source location**: `sections/S_07_04_technical_details.tex`, Appendix H.4, Lemma H.6 (lines 220–259).
- **Note**: Differentiating the normal equations $(\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{A}) \star_{\mathbf{M}} \mathbf{X}(\mathbf{M}) = \mathbf{A}^\top \star_{\mathbf{M}} \mathbf{B}$ requires composing $J_4(\mathbf{X}(\mathbf{M}), \mathbf{M})$ with $\partial_{\mathbf{M}}\mathrm{vec}(\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{A})$ (together with the $J_1, J_2, J_3$ outer $\star_{\mathbf{M}}$ terms), and left-multiplying by $J_5(\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{A}, \mathbf{M})^\dagger$ recovers $\partial_{\mathbf{M}}\mathrm{vec}(\mathbf{X}(\mathbf{M}))$ only when $J_5$ has full column rank ($\mathrm{implicit\text{-}rank}(\mathbf{A}) = n_3 p$). When $\mathbf{A}$ is column-rank-deficient, $J_5^\dagger J_5$ projects onto the row space of $\widehat{\mathbf{A}}_{:,:,i}$ and annihilates the nonzero derivative arising from the $\mathbf{M}$-dependent rotation of that row space.
- **Counterexample**: `Papers.arxiv_2406_06942.pinv_starMVecJac₅_gradXCounterexample_ne_deriv` (`Papers/arxiv-2406.06942/PseudoinverseSmoothness.lean`) constructs a $1 \times 2 \times 2$ tensor with constant $\|\mathbf{A}^\dagger\| = 1$ on $\mathcal{O}_2$ where $(J_5^\dagger \mathbf{R})\mathrm{vec}(\dot{\mathbf{M}}(0)) \ne \partial_\theta \mathrm{vec}(\mathbf{X}(\mathbf{M}(\theta)))\big|_{\theta=0}$ for every matrix $\mathbf{R}$.
- **Formalization**: Under $\star_{\mathbf{M}}$-invertibility of $\mathbf{A}^\top \star_{\mathbf{M}} \mathbf{A}$, `Papers.arxiv_2406_06942.hasDerivAt_tensorVec_tLinRegSol_orthCurve_of_isStarMInvertible` proves the exact normal-equation Jacobian formula and uniform bound `norm_pinv_starMVecJac₅_mul_normalEqResidualJac_le`. Without any rank assumption, `contDiffOn_pinv_frontalSlice_mode3Prod` and `norm_fderiv_pinv_frontalSlice_mode3Prod_le` establish $C^\infty$ smoothness on an open neighborhood of $\mathcal{O}_{n_3}$ and a uniform Golub–Pereyra derivative bound under $\|\mathbf{A}^\dagger\| \le C$ alone, preserving Theorem 3.1 (`exists_lipschitz_tLinRegRiemannianGrad`) and Corollary 3.1 (`exists_fixedStep_convergence_tLinReg`, `exists_armijo_convergence_tLinReg`) in full generality.

## Source & Attribution

- **Title**: *Optimal Matrix-Mimetic Tensor Algebras via Variable Projection*
- **Author(s)**: Elizabeth Newman, Katherine Keegan
- **Copyright**: Copyright © 2025 Elizabeth Newman, Katherine Keegan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06942v1 (`arXiv:2406.06942v1`, 2025-07-29); DOI: https://doi.org/10.1137/24m1702635; *SIAM Journal on Matrix Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Upstream Foundations (`PaperLib`)

Paper-independent carriers and Riemannian optimization prerequisites reside in `PaperLib`:

- `PaperLib/LinearAlgebra/TubalTensor/TubalArray.lean`: third-order tubal array carrier `TubalTensor.TubalArray`, tubes, frontal slices, mode-3 unfolding/folding, mode-3 matrix product, facewise product, and Frobenius inner-product space structure.
- `PaperLib/LinearAlgebra/TubalTensor/Algebra.lean`: $\star_{\mathbf{M}}$-tubal multiplication, underlying commutative matrix subalgebra `tubalAlgMatrix` / `tubalMatrixSubalgebra`, $\star_{\mathbf{M}}$-product (`starM`, `starMOrth`), identity tube/tensor, $\star_{\mathbf{M}}$-orthogonality, $\star_{\mathbf{M}}$-invertibility, and Frobenius submultiplicativity on $\mathcal{O}_{n_3}$.
- `PaperLib/LinearAlgebra/TubalTensor/SVD.lean`: full and truncated $t$-SVDM (`IsWeakTSVDM`, `IsTSVDM`, `canonicalTSVDM`), $t$-rank, slicewise spectral uniqueness, and $\star_{\mathbf{M}}$-Eckart–Young optimality.
- `PaperLib/LinearAlgebra/TubalTensor/Pseudoinverse.lean`: $\star_{\mathbf{M}}$-implicit rank, $\star_{\mathbf{M}}$-Moore–Penrose pseudoinverse (`starMPinv`), least-squares projection, $\star_{\mathbf{M}}$-operator norm (`starMOpNorm`), and singular-value stability bounds.
- `PaperLib/Analysis/Matrix/OrthogonalRiemannian.lean`: Riemannian gradient, matrix-exponential retraction, Riemannian Hessian quadratic form, $C^2$ neighborhood Lipschitz transfer, and global $O(1/\varepsilon^2)$ convergence of fixed-step and Armijo backtracking Riemannian gradient descent on `Matrix.orthogonalGroup n ℝ`.

## Paper Module Map (`namespace Papers.arxiv_2406_06942`)

All paper-specific declarations live inside `namespace Papers.arxiv_2406_06942` and are re-exported by `Papers/arxiv-2406.06942.lean`:

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `UnderlyingAlgebra.lean` | Secs. 2.4–2.5; App. B (Table 2, Rows 1–3) | Vectorized right-action identity; scalar-multiple subalgebra invariance; binary and $q$-factor $\mathbf{M} \mapsto -\mathbf{M}$ sign laws (Lemma 2.1); sharp permutation characterization of $\star_{\mathbf{P}\mathbf{M}} = \star_{\mathbf{M}}$ (Theorem 2.2); closed-form identity, DFT/circulant, and summation algebras. |
| `FiniteDifferenceAlgebra.lean` | App. B (Table 2, Row 4) | Upper- and lower-bidiagonal difference matrices $\mathbf{D} = \mathrm{bidiag}(1, -1)$; universal non-commutativity obstruction and $3 \times 3$ counterexamples to the displayed Row 4 candidate; exact closed-form underlying algebras. |
| `VarProPrototypes.lean` | Sec. 2.3; Secs. 3.1–3.2; Sec. 4.4; App. F | $\star_{\mathbf{M}}$-Eckart–Young theorem (Theorem 2.1) and weak-$t$-SVDM suboptimality witness (Definition 2.10); tensor POD basis projection (Section 4.4); bilevel variable projection reduction; signed-permutation orbit of size $2^{n_3} n_3!$ (Theorem F.1) and negation-permutation orbit of size $2(n_3!)$ (Theorem F.2); uniqueness and $n_1 < p$ counterexample / $p \le n_1$ repair (Theorems F.3–F.4). |
| `SimplexVarPro.lean` | Sec. 4.2; App. J | Unit-simplex LICQ and KKT conditions (Appendix J); inactive (Case 1) vs. active-set subsampled (Case 2) envelope sensitivity; matrix and tensorized financial index tracking (Section 4.2). |
| `FundamentalDerivatives.lean` | Sec. 3.3; App. C; App. D; App. E | Skew-symmetric tangent/normal splitting and exponential retraction on $\mathcal{O}_{n_3}$; mode-3 and $\star_{\mathbf{M}}$-product Fréchet derivatives and Frobenius adjoints (Lemmas D.1–D.2); Townsend matrix SVD perturbation and reverse-mode adjoints (Equations (E.2a)–(E.2c)), with `(E.2c)` transpose counterexample and repair. |
| `OperatorNormExamples.lean` | Sec. 3.6; App. G | Singular-value characterizations of `starMPinv` and `starMOpNorm` (Definitions 3.1–3.2); explicit $2 \times 2 \times 2$ unbounded ($(\sin\theta)^{-1} \to +\infty$, Example G.1) and constant ($(\sqrt{2})^{-1}$, Example G.2) pseudoinverse operator-norm examples on $\mathcal{O}_2$. |
| `VectorizationBounds.lean` | App. H.4 (Definitions H.1–H.2, Lemmas H.2–H.5) | Tensor vectorization isometry; permutation matrices $\mathbf{P}_{m_1 m_2 m_3}$ and $\mathbf{Q}_{m_1 m_2}$ (Definitions H.1–H.2); block-diagonal facewise vectorization (Lemma H.2); missing-$\mathbf{P}^\top$ counterexamples and repaired $\star_{\mathbf{M}}$-product Jacobians `starMVecJac₁`–`starMVecJac₅` with sharp and polynomial Frobenius norm bounds (Table 3, Lemmas H.3–H.5). |
| `ConvergenceExamples.lean` | Sec. 3.6 (Examples 3.3–3.4); App. I | Exact univariate reduced objective $3 - 16 / (7 + \cos(4\theta))$ (Example 3.3, `(3.20)`), global minima/maxima in $[0, 2\pi)$, curvature $64/9$ at $\pi/4$, and $\lvert\overline{\varphi}''(\theta)\rvert \le 10$; synthetic zero-residual optimality (Example 3.4, `(3.21)`–`(3.23)`) and $O(\eta^2)$ noisy spatial perturbation bound (Appendix I). |
| `PrototypeDerivatives.lean` | Sec. 3.4.1; Sec. 3.4.2; App. E.1; App. H.2 | Inner least-squares optimality `(3.12)` and variable-projection envelope gradient `(3.11)` / `(H.6)` for $\overline{\Phi}_{\mathrm{reg}}$; Eckart–Young vanishing of `(3.14)`, $2 \times 2 \times 2$ counterexample at $\theta = \pi/8$, and repaired outer-$\mathbf{M}^\top$ gradient for $\overline{\Phi}_{\mathrm{low}}$. |
| `PseudoinverseSmoothness.lean` | Sec. 3.6; App. H.4 (Lemma H.6) | Householder unit-row orthogonal extension; constant-rank $C^\infty$ smoothness of slice pseudoinverses and $t$-linear regression solutions on an open neighborhood of $\mathcal{O}_{n_3}$; Golub–Pereyra perturbation bound; rank-deficient $1 \times 2 \times 2$ counterexample and full-column-rank formula + uniform bound for Lemma H.6. |
| `HessianConvergence.lean` | Sec. 3.6 (Theorem 3.1, Corollary 3.1); Apps. H.1–H.3 | Uniform Euclidean gradient bounds (Lemma H.1, with $C^2$ Gram counterexample to `(H.13)`–`(H.15)` and scale-invariant repairs); vectorized gradient/Hessian identities and uniform Euclidean/Riemannian Hessian bounds; Lipschitz continuity of $\mathrm{grad}\,\overline{\Phi}_{\mathrm{reg}}$ (Theorem 3.1) and $O(1/\varepsilon^2)$ stationarity bounds for fixed-step and Armijo backtracking RGD (Corollary 3.1), instantiated unconditionally on concrete tensors. |

## Scope & Verification Notes

- **Axioms**: Every declaration in `Papers.arxiv_2406_06942` and its `PaperLib` dependencies compiles with zero `sorry`s and depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or unproved conjecture hypotheses.
- **Empirical / Numerical Scope**: All mathematical formulations in Section 4 and the appendices—specifically matrix and tensorized index tracking (`SimplexVarPro.lean`), tensor POD projection error (`VarProPrototypes.lean`), and noisy synthetic $t$-linear regression (`ConvergenceExamples.lean`)—are formalized. Purely empirical numerical experiments, dataset benchmarks, and finite-element simulation plots (Section 3.5 computational remarks, Appendix A narrative outline, Yahoo! Finance stock backtesting tables in Section 4.2 / Appendix K, MATLAB Digits compression heatmaps in Section 4.3, and 2D wave-equation FEM snapshot plots in Section 4.4 / Appendix L) are non-theorem empirical illustrations outside mathematical theorem scope.
- **Formalization notes**: Statement and derivation discrepancies identified during formalization, together with their machine-checked counterexamples and repairs, are documented in `## Formalization Notes`.
