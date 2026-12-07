# Formalization of arXiv:2402.15846 — *Investigations on a Riemannian manifold with a semi-symmetric non-metric connection and gradient solitons*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Krishnendu De, Uday Chand De, and Aydin Gezer, *Investigations on a Riemannian manifold with a semi-symmetric non-metric connection and gradient solitons* ([arXiv:2402.15846v1](https://arxiv.org/abs/2402.15846v1); *Kragujevac Journal of Mathematics* 49(3) (2025), 387–400)
- **Source**: `main.tex`
- **Reusable Riemannian foundations**:
  - `PaperLib.Geometry.Riemannian.NonMetricConnection` (general-dimension Agashe–Chafle semi-symmetric non-metric connections, Ricci operator `Q`, `(1, 3)` Weyl conformal curvature tensor `C`, curvature/Ricci/scalar/projective relations, parallel-generator specializations, and non-existence of constant `∇̂`-sectional curvature)
- **Axiom & Verification Status**: `0` errors, `0` warnings, `0` `sorry`s, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and derivation discrepancies identified during the formalization of Krishnendu De, Uday Chand De, and Aydin Gezer, *Investigations on a Riemannian manifold with a semi-symmetric non-metric connection and gradient solitons*, `arXiv:2402.15846v1` (`main.tex`), together with compiling Lean counterexamples on genuine three-dimensional Riemannian manifolds satisfying all standing hypotheses of the paper (`Papers/arxiv_2402_15846/Counterexamples.lean`) and sharp amended statements.

### 1. Scalar Curvature and Ricci Operator Formulas (`b10`, line 171; `b17`, line 209)

- **Source statement (`arXiv:2402.15846v1`, Section 2, lines 169–210)**:
  Contracting $\widehat{\mathcal{S}}(U, V) = \mathcal{S}(U, V) + 2\psi(U)\psi(V)$ (`b9`, line 167) with $\psi(\xi) = g(\xi, \xi) = 1$, equation `b10` (line 171) writes $\widehat{r} = r - 2$. Substituting $r = \widehat{r} + 2$ into `b16` (lines 201–206), equation `b17` (line 209) writes
  $$\widehat{Q}U = \left(\frac{\widehat{r}}{2} + 1\right) U - \left(\frac{\widehat{r}}{2} - 1\right) \psi(U) \xi.$$
- **Note**:
  Because $\mathcal{S}(U, V) = \widehat{\mathcal{S}}(U, V) - 2\psi(U)\psi(V)$, taking the metric trace yields $r = \widehat{r} - 2$, i.e., $\widehat{r} = r + 2$ rather than $r - 2$. Substituting $r = \widehat{r} - 2$ into `b16` shifts the coefficients in `b17` by $-2$:
  $$\widehat{Q}U = \left(\frac{\widehat{r}}{2} - 1\right) U - \left(\frac{\widehat{r}}{2} - 3\right) \psi(U) \xi.$$
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2402_15846.counterexample_b10_b17_euclid3` (`Counterexamples.lean`) on Euclidean three-space $\mathbb{R}^3$ with unit parallel $\xi = e_0$ ($r = 0$, $\widehat{r} = 2 \neq -2$, and $\widehat{Q}(e_1) = 0 \neq 2 e_1$). Additionally, `Papers.arxiv_2402_15846.counterexample_b10_example1` checks Section 3's manifold $N^3$ (where $\xi = k_3$ is not Levi-Civita parallel, with $r = -6$ and $\widehat{r} = 0 \neq -8$).
  - Amended statements: `Papers.arxiv_2402_15846.scalarCurvature_ssnmc_dim_three` and `Papers.arxiv_2402_15846.ricciOperator_ssnmc_dim_three` (`Preliminaries.lean`).

### 2. Conformal Curvature Difference Formula (`b22`, lines 245–249)

- **Source statement (`arXiv:2402.15846v1`, Section 2, lines 244–249)**:
  Equation `b22` writes
  $$\widehat{C}(U, V)Y = C(U, V)Y - \widehat{\psi}(V)\widehat{\psi}(Y)U + \widehat{\psi}(U)\widehat{\psi}(Y)V + 2\xi g(V, Y)\widehat{\psi}(U) - 2\xi g(U, Y)\widehat{\psi}(V) + g(V, Y)U - g(U, Y)V.$$
- **Note**:
  In `b21` (lines 239–242), the Ricci operator enters with a minus sign: $-[\dots + g(V, Y)\widehat{Q}U - g(U, Y)\widehat{Q}V]$. Since $\widehat{Q}U = QU + 2\psi(U)\xi$, this contributes $-2\psi(U)g(V, Y)\xi + 2\psi(V)g(U, Y)\xi$ rather than $+2\psi(U)g(V, Y)\xi - 2\psi(V)g(U, Y)\xi$. At $Y = \xi$, both $\pm 2\xi$ terms cancel, so Theorem 2.2 (label `tb2`, equation `b23`) holds unchanged.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2402_15846.counterexample_b22_euclid3` (`Counterexamples.lean`) at $(U, V, Y) = (e_0, e_1, e_1)$ on Euclidean three-space ($\widehat{C}(e_0, e_1)e_1 = -e_0 \neq 3e_0$).
  - Amended statements: `Papers.arxiv_2402_15846.conformalCurvature_ssnmc_dim_three` and `Papers.arxiv_2402_15846.theorem_2_2_conformalCurvature_ssnmc_apply_xi` (`Preliminaries.lean`).

### 3. Non-Metricity Defect Between Tensor and Operator Soliton Equations (`a4`, `a6`, `a7`, `a8` vs. `c1`, `4.1`, `5.1`, `6.2`)

- **Source statements (`arXiv:2402.15846v1`, Sections 1 and 4–7)**:
  - Section 1 introduces the gradient Ricci (`a4`, line 95), Yamabe (`a6`, line 112), Einstein (`a7`, line 118), and $m$-quasi Einstein (`a8`, line 123) soliton equations in terms of the covariant Hessian $(\widehat{\nabla}^2 f)(U, V) = (\widehat{\nabla}_U df)(V)$.
  - Sections 4–7 rewrite those equations in operator form for $\widehat{\nabla}_U Df$ (`c1` at line 407, `4.1` at line 467, `5.1` at line 537, and `6.2` at line 608).
- **Note**:
  Because $\widehat{\nabla}$ is non-metric (`b2`, line 139), $(\widehat{\nabla}^2 f)(U, V) = \mathrm{Hess}(f)(U, V) - \psi(V) df(U)$ whereas $g(\widehat{\nabla}_U Df, V) = \mathrm{Hess}(f)(U, V) + \psi(Df) g(U, V)$. Thus the tensor and operator formulations differ whenever $df \neq 0$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2402_15846.counterexample_gradientRicciSoliton_tensor_euclid3`, `Papers.arxiv_2402_15846.counterexample_gradientYamabeSoliton_op_euclid3`, `Papers.arxiv_2402_15846.counterexample_gradientEinsteinSoliton_tensor_euclid3`, and `Papers.arxiv_2402_15846.counterexample_gradientMQuasiEinsteinSoliton_op_euclid3` (`Counterexamples.lean`), each providing a smooth non-constant linear potential $f$ on Euclidean three-space with unit parallel $\xi = e_0$ satisfying one formulation while failing the other (alongside non-trivial `df ≠ 0` operator- and tensor-form witnesses).
  - Repair: Both the operator-form (`IsGradient*Op`) and tensor-form (`IsGradient*Tensor`) equations are formalized and classified separately across `RicciYamabeSolitons.lean`, `EinsteinSolitons.lean`, and `QuasiEinsteinSolitons.lean`.

### 4. Gradient Ricci Solitons: Curvature Identity (`c3`, line 418), Potential Constancy (`c11`, line 451), and Constant Sectional Curvature (Theorem 4.1, label `tc1`, lines 456–459)

- **Source statement (`arXiv:2402.15846v1`, Section 4, lines 404–459)**:
  From $\widehat{\nabla}_U Df = -\widehat{Q}U - \lambda U$ (`c1`), equation `c3` writes $\widehat{R}(U, V)Df = (\widehat{\nabla}_U \widehat{Q})(V) - (\widehat{\nabla}_V \widehat{Q})(U)$, deduces $Uf = 0$ (`c11`, line 451), and concludes in Theorem 4.1 (label `tc1`, lines 456–459) that $N^3$ has constant sectional curvature with respect to $\widehat{\nabla}$.
- **Note**:
  1. Substituting `c1` into $\widehat{R}(U, V)Df = \widehat{\nabla}_U \widehat{\nabla}_V Df - \widehat{\nabla}_V \widehat{\nabla}_U Df - \widehat{\nabla}_{[U, V]} Df$ leaves the SSNMC torsion contribution $-(\widehat{Q} + \lambda I)(\widehat{T}(U, V))$ (with opposite signs on $\widehat{\nabla}\widehat{Q}$).
  2. For any nonzero parallel vector field $\xi$ in dimension $\ge 2$, $\widehat{R}$ never has constant sectional curvature (`CovariantDerivative.not_constantCurvature_semiSymmetricNonMetricConnection_of_parallel`), because $\widehat{R}(U, V)\xi = \psi(V)U - \psi(U)V$ while $\psi(\widehat{R}(U, V)Y) = 0$.
  3. On a connected three-manifold of constant scalar curvature $r$, `c1` admits both Levi-Civita flat solutions ($R = 0, r = 0$) and $\widehat{\nabla}$-Einstein solutions ($r = 4, \widehat{r} = 6$, $\mathrm{grad}\,f = -(2 + \lambda)\xi$, where $f$ is non-constant whenever $\lambda \neq -2$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2402_15846.counterexample_gradientRicciSoliton_tensor_euclid3` (`Counterexamples.lean`) and `CovariantDerivative.not_constantCurvature_semiSymmetricNonMetricConnection_of_parallel` (`PaperLib/Geometry/Riemannian/NonMetricConnection.lean`).
  - Amended statements: `Papers.arxiv_2402_15846.repaired_theorem_4_1_gradientRicciSolitonOp_of_const_scalarCurvature`, `Papers.arxiv_2402_15846.repaired_theorem_4_1_gradientRicciSolitonOp_of_const_potential`, and `Papers.arxiv_2402_15846.gradientRicciSolitonTensor_scalarCurvature_eq` (`RicciYamabeSolitons.lean`).

### 5. Gradient Yamabe Solitons: Curvature Identity (`4.3`, line 477) and Constant Sectional Curvature Alternative (Corollary 5.1, label `tccc1`, lines 526–529)

- **Source statement (`arXiv:2402.15846v1`, Section 5, lines 464–529)**:
  Equation `4.3` writes $\widehat{R}(U, V)Df = (U\widehat{r})V - (V\widehat{r})U$.
  - From this identity, Theorem 5.1 (label `thm4.1`) deduces that either $N^3$ has constant scalar curvature or the soliton is trivial.
  - Corollary 5.1 (label `tccc1`) further deduces that either $N^3$ has constant sectional curvature or the soliton is trivial.
- **Note**:
  Deriving `4.3` from `4.1` omits the torsion term $+(\widehat{r} - \lambda)\widehat{T}(U, V)$. Directly from `4.1`, $\mathrm{grad}\,f$ is Levi-Civita parallel (hence Killing) and $d\widehat{r} = 0, dr = 0$, so Theorem 5.1 holds. However, in Corollary 5.1 (label `tccc1`), neither $\widehat{R}$ (whenever $\xi \neq 0$) nor $R$ (when $r \neq 0$, i.e., $\widehat{r} \neq 2$, in particular when $r = 4, \widehat{r} = 6$) has constant sectional curvature; replacing constant sectional curvature by Levi-Civita flatness ($R = 0$) yields a valid dichotomy with $\mathrm{grad}\,f$ Killing (`corollary_5_1_gradientYamabeSolitonOp_killing`) or $\mathrm{grad}\,f = (\widehat{r} - \lambda)\xi$ (`corollary_5_1_gradientYamabeSolitonOp_repaired`), reducing to constant $f$ under $\widehat{r} = \lambda$ (`corollary_5_1_gradientYamabeSolitonOp_const_potential`).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2402_15846.counterexample_gradientYamabeSoliton_op_euclid3` (`Counterexamples.lean`: $\mathbb{R}^3$ with $\xi = e_0$, $\lambda = 0$, $f(x) = 2x_0$, where `4.1` holds, $\widehat{r} = 2$, $f$ is non-constant, and $\widehat{R}$ does not have constant sectional curvature).
  - Amended statements: `Papers.arxiv_2402_15846.theorem_5_1_gradientYamabeSolitonOp`, `Papers.arxiv_2402_15846.theorem_5_1_gradientYamabeSolitonTensor`, `Papers.arxiv_2402_15846.corollary_5_1_gradientYamabeSolitonOp_killing`, `Papers.arxiv_2402_15846.corollary_5_1_gradientYamabeSolitonOp_repaired`, and `Papers.arxiv_2402_15846.corollary_5_1_gradientYamabeSolitonOp_const_potential` (`RicciYamabeSolitons.lean`).

### 6. Gradient Einstein Solitons: Curvature Identity (`5.3`, lines 547–548) and Constant Sectional Curvature Conclusion (Theorem 6.1, label `thm5.1`, lines 590–593)

- **Source statement (`arXiv:2402.15846v1`, Section 6, lines 534–593)**:
  Equation `5.3` omits the torsion term in $\widehat{R}(U, V)Df$, and Theorem 6.1 (label `thm5.1`) concludes that $N^3$ has either constant scalar curvature or constant sectional curvature with respect to $\widehat{\nabla}$.
- **Note**:
  As in Sections 4–5, differentiating `5.1` produces the torsion term $-\big(\widehat{Q} - (\frac{\widehat{r}}{2} - \lambda)I\big)\widehat{T}(U, V)$, and $\widehat{R}$ never has constant sectional curvature when $\xi \neq 0$ is parallel. On a connected three-manifold with unit parallel $\xi$, `5.1` implies that $r$ and $\widehat{r} = r + 2$ are constant everywhere (either $r = 0, \widehat{r} = 2$ with $R = 0$, or $r = 4, \widehat{r} = 6$ with $\widehat{\nabla}$ Einstein and $\mathrm{grad}\,f = (1 - \lambda)\xi$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2402_15846.counterexample_gradientEinsteinSoliton_tensor_euclid3` (`Counterexamples.lean`) and `CovariantDerivative.not_constantCurvature_semiSymmetricNonMetricConnection_of_parallel`.
  - Amended statements: `Papers.arxiv_2402_15846.gradientEinsteinSolitonOp_classification`, `Papers.arxiv_2402_15846.theorem_6_1_gradientEinsteinSolitonOp`, and `Papers.arxiv_2402_15846.theorem_6_1_gradientEinsteinSolitonTensor` (`EinsteinSolitons.lean`).

### 7. Gradient $m$-Quasi Einstein Solitons: Lemma 7.1 (label `lem1`, eq. `6.1`, lines 597–604) and Theorem 7.1 (label `thm6.2`, lines 664–667)

- **Source statement (`arXiv:2402.15846v1`, Section 7, lines 597–667)**:
  Lemma 7.1 (label `lem1`, equation `6.1`) omits the torsion term in $\widehat{R}(U, V)Df$, and Theorem 7.1 (label `thm6.2`) states that if $(g, Df, \lambda)$ is a gradient $m$-quasi Einstein soliton on $N^3$ with an SSNMC and $(2m + \widehat{r} - 2\lambda + 2) \neq 0$, then either the soliton is expanding ($\lambda > 0$) or $N^3$ has constant sectional curvature with respect to $\widehat{\nabla}$.
- **Note**:
  1. Expanding $\widehat{\nabla}_U \widehat{\nabla}_V Df - \widehat{\nabla}_V \widehat{\nabla}_U Df - \widehat{\nabla}_{[U, V]} Df$ from `6.2` adds $\lambda \widehat{T}(U, V) - \widehat{Q}(\widehat{T}(U, V))$ to the right-hand side of `6.1`.
  2. On a connected three-manifold with unit parallel $\xi$ and $m \neq 0$, `6.2` holds either when $\lambda = 2 > 0$ (expanding) or when $\mathrm{grad}\,f = c\xi$ for a nonzero constant $c$ satisfying $c = \lambda - 2 + c^2 / m$ and $r = 4 - 2c^2 / m$, which admits shrinking solutions ($\lambda < 0$) with $(2m + \widehat{r} - 2\lambda + 2) \neq 0$ and non-constant $\widehat{\nabla}$-sectional curvature.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2402_15846.counterexample_gradientMQuasiEinsteinSoliton_op_euclid3` (`Counterexamples.lean`) on Euclidean three-space $\mathbb{R}^3$ with unit parallel $\xi = e_0$, integer $m = 2 \neq 0$, $\lambda = -2 < 0$ (shrinking), and $f(x) = -2x_0$, where `6.2` holds everywhere, $2m + \widehat{r} - 2\lambda + 2 = 12 \neq 0$, $\widehat{R}_0(e_0, e_1)(\mathrm{grad}\,f(0)) = 2e_1 \neq 0$ (since $(\widehat{\nabla}_{e_1}\widehat{Q})(e_0) - (\widehat{\nabla}_{e_0}\widehat{Q})(e_1) = 2e_1$ cancels the $-2e_1$ gradient term on the right-hand side of `6.1`, disproving `6.1`), and $\widehat{R}$ has non-constant sectional curvature.
  - Amended statements: `Papers.arxiv_2402_15846.repaired_lemma_7_1_curvature_mgradient`, `Papers.arxiv_2402_15846.repaired_theorem_7_1_gradientMQuasiEinsteinSolitonOp`, and `Papers.arxiv_2402_15846.repaired_theorem_7_1_gradientMQuasiEinsteinSolitonTensor` (`QuasiEinsteinSolitons.lean`).

## Source & Attribution

- **Title**: *Investigations on a Riemannian manifold with a semi-symmetric non-metric connection and gradient solitons*
- **Authors**: Krishnendu De, Uday Chand De, and Aydin Gezer
- **Copyright**: Copyright © 2024 Krishnendu De, Uday Chand De, and Aydin Gezer (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2402.15846v1](https://arxiv.org/abs/2402.15846v1) (`arXiv:2402.15846v1`, published in *Kragujevac Journal of Mathematics* 49(3) (2025), 387–400)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without representations or warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2402_15846/*.lean` and `README.md`, building on `PaperLib.Geometry.Riemannian.NonMetricConnection`) is an AI-generated adaptation translating and formalizing the mathematical definitions, examples, theorems, and repaired classifications of `arXiv:2402.15846v1` in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **General-Dimension Agashe–Chafle SSNMC Foundations (`PaperLib/Geometry/Riemannian/NonMetricConnection.lean`)**:
   - Defines the metric-dual Ricci operator `CovariantDerivative.ricciOperator` (`⟪Q u, v⟫ = Ric(u, v)`), the `(1, 3)` Weyl conformal curvature tensor `CovariantDerivative.conformalCurvature` (proving `C = 0` in dimension `3` for Levi-Civita connections), and the Agashe–Chafle semi-symmetric non-metric connection `∇̂_X Y = ∇_X Y + ⟪Y, P⟫ X` (`CovariantDerivative.semiSymmetricNonMetricConnection`).
   - Proves semi-symmetry (`T̂(u, v) = ⟪v, P⟫ u - ⟪u, P⟫ v`), the metric defect `(∇̂_u g)(v, w) = -⟪v, P⟫ ⟪u, w⟫ - ⟪w, P⟫ ⟪u, v⟫`, general curvature/Ricci/scalar curvature transformation formulas, projective curvature invariance `P̂ = P` in all dimensions `n ≠ 1`, and the obstruction `CovariantDerivative.not_constantCurvature_semiSymmetricNonMetricConnection_of_parallel` showing that `R̂` never has constant sectional curvature when `P ≠ 0` is parallel in dimension `n ≥ 2`.
2. **Dimension-Three SSNMC Geometry (`Preliminaries.lean`)**:
   - Specializes to three-dimensional smooth Riemannian manifolds `(M, g)` carrying a unit parallel vector field `ξ` (`Papers.arxiv_2402_15846.IsUnitParallel`), proving `r̂ = r + 2` (`Papers.arxiv_2402_15846.scalarCurvature_ssnmc_dim_three`), `Q̂ u = (r̂ / 2 - 1) u - (r̂ / 2 - 3) ⟪u, ξ⟫ ξ` (`Papers.arxiv_2402_15846.ricciOperator_ssnmc_dim_three`), `ξ r̂ = 0` (`Papers.arxiv_2402_15846.mvfderiv_scalarCurvature_ssnmc_apply_xi`), projective invariance (`Papers.arxiv_2402_15846.theorem_2_1_projectiveCurvature_ssnmc_eq`), and `Ĉ(u, v) ξ = C(u, v) ξ = 0` (`Papers.arxiv_2402_15846.theorem_2_2_conformalCurvature_ssnmc_apply_xi`).
3. **Explicit Existence Witness on `N³ = {(u, v, w) ∈ ℝ³ | w ≠ 0}` (`Example1.lean`)**:
   - Constructs `Example1Manifold` (`N³`) equipped with the smooth Riemannian metric making `k₁ = e^w ∂/∂u`, `k₂ = e^w ∂/∂v`, `k₃ = ∂/∂w` a global orthonormal frame (`Papers.arxiv_2402_15846.example1FrameBasis`).
   - Verifies all Lie brackets (`[k₁, k₃] = -k₁`, `[k₂, k₃] = -k₂`, `[k₁, k₂] = 0`), all nine Levi-Civita covariant derivatives, all nine Riemann curvature components (`R` of constant sectional curvature `-1`), `Ric(kᵢ, kᵢ) = -2`, `r = -6`, all nine SSNMC covariant derivatives `∇̂_{kᵢ} kⱼ`, `T̂(k₁, k₃) = k₁`, and `(∇̂_{k₁} g)(k₁, k₃) = -1 ≠ 0` (`Papers.arxiv_2402_15846.exists_semiSymmetricNonMetricConnection_example1`).
4. **Gradient Ricci, Yamabe, Einstein, and `m`-Quasi Einstein Solitons (`RicciYamabeSolitons.lean`, `EinsteinSolitons.lean`, `QuasiEinsteinSolitons.lean`, `Counterexamples.lean`)**:
   - Formalizes both the operator-form (`∇̂ · (grad f) = ...`) and tensor-form (`(∇̂² f)(·, ·) + ... = 0`) soliton equations, proves sharp repaired classification theorems across Sections 4–7, and verifies every discrepancy with compiling counterexamples and non-trivial (`df ≠ 0`) witnesses on Euclidean three-space (`Counterexamples.lean`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, SSNMC & metric defect (`a1`–`a2`, lines 72–83) | `NonMetricConnection.lean` | `semiSymmetricNonMetricConnection`, `semiSymmetricNonMetricConnection_isSemiSymmetric`, `derivMetricTensor_semiSymmetricNonMetricConnection` |
| Sec. 1, Gradient soliton equations (`a4`, `a6`, `a7`, `a8`, lines 87–125) | `RicciYamabeSolitons.lean`, `EinsteinSolitons.lean`, `QuasiEinsteinSolitons.lean` | `IsGradientRicciSolitonTensor`, `IsGradientYamabeSolitonTensor`, `IsGradientEinsteinSolitonTensor`, `IsGradientMQuasiEinsteinSolitonTensor` |
| Sec. 2, Curvature & Ricci identities (`b1`–`b17`, lines 132–210) | `Preliminaries.lean` | `curvatureTensor_ssnmc_dim_three`, `ricciTensor_ssnmc_dim_three`, `scalarCurvature_ssnmc_dim_three`, `ricciOperator_ssnmc_dim_three` |
| Sec. 2, Lemma 2.1 (`b14`, lines 187–216) | `Preliminaries.lean` | `mvfderiv_scalarCurvature_leviCivita_apply_xi`, `mvfderiv_scalarCurvature_ssnmc_apply_xi` |
| Sec. 2, Thm. 2.1 (label `tb1`, `b19`–`b20`, lines 218–234) | `Preliminaries.lean` | `theorem_2_1_projectiveCurvature_ssnmc_eq` |
| Sec. 2, Thm. 2.2 (label `tb2`, `b21`–`b23`, lines 237–263) | `Preliminaries.lean` | `conformalCurvature_ssnmc_dim_three`, `theorem_2_2_conformalCurvature_ssnmc_apply_xi`, `conformalCurvature_ssnmc_apply_xi_eq_zero` |
| Sec. 3, Example 1 (`f1`–`f7`, lines 267–397) | `Example1.lean` | `Example1Manifold`, `example1FrameBasis`, `example1_curvatureTensor_eq`, `example1_scalarCurvature`, `exists_semiSymmetricNonMetricConnection_example1` |
| Sec. 4, Gradient Ricci solitons (`c1`–`c11`, Thm. 4.1, label `tc1`, lines 400–459) | `RicciYamabeSolitons.lean`, `Counterexamples.lean` | `IsGradientRicciSolitonOp`, `repaired_theorem_4_1_gradientRicciSolitonOp_of_const_scalarCurvature`, `repaired_theorem_4_1_gradientRicciSolitonOp_of_const_potential`, `gradientRicciSolitonTensor_scalarCurvature_eq`, `counterexample_gradientRicciSoliton_tensor_euclid3` |
| Sec. 5, Gradient Yamabe solitons (`4.1`–`4.11`, Thm. 5.1 label `thm4.1`, Cor. 5.1 label `tccc1`, lines 462–530) | `RicciYamabeSolitons.lean`, `Counterexamples.lean` | `IsGradientYamabeSolitonOp`, `theorem_5_1_gradientYamabeSolitonOp`, `theorem_5_1_gradientYamabeSolitonTensor`, `corollary_5_1_gradientYamabeSolitonOp_killing`, `corollary_5_1_gradientYamabeSolitonOp_repaired`, `counterexample_gradientYamabeSoliton_op_euclid3` |
| Sec. 6, Gradient Einstein solitons (`5.1`–`5.11`, Thm. 6.1, label `thm5.1`, lines 532–594) | `EinsteinSolitons.lean`, `Counterexamples.lean` | `IsGradientEinsteinSolitonOp`, `gradientEinsteinSolitonOp_classification`, `theorem_6_1_gradientEinsteinSolitonOp`, `theorem_6_1_gradientEinsteinSolitonTensor`, `counterexample_gradientEinsteinSoliton_tensor_euclid3` |
| Sec. 7, Gradient $m$-quasi Einstein solitons (`6.1`–`6.12`, Lem. 7.1 label `lem1`, Thm. 7.1 label `thm6.2`, lines 595–667) | `QuasiEinsteinSolitons.lean`, `Counterexamples.lean` | `IsGradientMQuasiEinsteinSolitonOp`, `repaired_lemma_7_1_curvature_mgradient`, `repaired_theorem_7_1_gradientMQuasiEinsteinSolitonOp`, `repaired_theorem_7_1_gradientMQuasiEinsteinSolitonTensor`, `counterexample_gradientMQuasiEinsteinSoliton_op_euclid3` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2402_15846/Preliminaries.lean` | 842 |
| `Papers/arxiv_2402_15846/Example1.lean` | 993 |
| `Papers/arxiv_2402_15846/RicciYamabeSolitons.lean` | 724 |
| `Papers/arxiv_2402_15846/EinsteinSolitons.lean` | 519 |
| `Papers/arxiv_2402_15846/QuasiEinsteinSolitons.lean` | 588 |
| `Papers/arxiv_2402_15846/Counterexamples.lean` | 801 |
| **Total (`Papers/arxiv_2402_15846/*.lean`)** | **4,467** |
