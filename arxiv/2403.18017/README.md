# Nonsingularity of Unsymmetric Kansa Matrices: Random Collocation by MultiQuadrics and Inverse MultiQuadrics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Cavoretto, F. Dell'Accio, A. De Rossi, A. Sommariva, and M. Vianello, *"Nonsingularity of unsymmetric Kansa matrices: random collocation by MultiQuadrics and Inverse MultiQuadrics"*, `arXiv:2403.18017v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two localized formula discrepancies encountered while formalizing R. Cavoretto, F. Dell'Accio, A. De Rossi, A. Sommariva, and M. Vianello, *"Nonsingularity of unsymmetric Kansa matrices: random collocation by MultiQuadrics and Inverse MultiQuadrics"*, `arXiv:2403.18017v1` (submitted 2024-03-26). Neither discrepancy affects the validity of the main result (Theorem 1), which holds in every Euclidean dimension $d \ge 1$.

---

### 1. Planar ($d = 2$) Radial Laplacian Formulas Used in Arbitrary Dimension $d$

- **Source location (`arXiv:2403.18017v1`, `main.tex` lines 90, 116–132, 184, 248, 252, 278–297; Section 2, Eqs. (8)–(11))**:
  Section 2 sets the Dirichlet Poisson problem on a bounded connected open domain $\Omega \subset \mathbb{R}^d$ with $\Delta = \sum_{j=1}^d \partial^2 / \partial x_j^2$ (`main.tex` line 90). In lines 116–132 and line 184, however, the radial Laplacian of $\phi_A(P) = \phi(\|P - A\|_2)$ is written using the two-dimensional polar coordinate operator
  $$\Delta \phi_A = \frac{\partial^2 \phi}{\partial r^2} + \frac{1}{r}\frac{\partial \phi}{\partial r},$$
  yielding $\Delta \phi_A = 4\varepsilon^2 s (1 + (\varepsilon r)^2)^{s-2}(1 + s(\varepsilon r)^2)$ for $\phi(r) = (1 + (\varepsilon r)^2)^s$, numerator $2 + (\varepsilon r)^2$ with diagonal $c = 2\varepsilon^2$ for MultiQuadrics ($s = 1/2$), and numerator $-(2 - (\varepsilon r)^2)$ with diagonal $c = -2\varepsilon^2$ for Inverse MultiQuadrics ($s = -1/2$) (line 116 also writes $\Delta \phi_A(A) = 2\varepsilon^2$ before distinguishing the sign of IMQ at line 184).

- **Mathematical analysis**:
  In $\mathbb{R}^d$, the spherical radial Laplacian of $P \mapsto \phi(\|P - A\|_2)$ at $r = \|P - A\|_2 > 0$ is
  $$\Delta \phi_A(P) = \phi''(r) + \frac{d - 1}{r}\phi'(r),$$
  which evaluates for $\phi(r) = (1 + (\varepsilon r)^2)^s$ everywhere on $\mathbb{R}^d$ to
  $$\Delta \phi_A(P) = 2\varepsilon^2 s\,(1 + (\varepsilon r)^2)^{s-2}\bigl(d + (d + 2s - 2)(\varepsilon r)^2\bigr).$$
  Consequently:
  - For MultiQuadrics ($s = 1/2$), $\Delta \phi_A(P) = \varepsilon^2 \frac{d + (d - 1)(\varepsilon r)^2}{(1 + (\varepsilon r)^2)^{3/2}}$ and $\Delta \phi_A(A) = d\varepsilon^2$.
  - For Inverse MultiQuadrics ($s = -1/2$), $\Delta \phi_A(P) = -\varepsilon^2 \frac{d + (d - 3)(\varepsilon r)^2}{(1 + (\varepsilon r)^2)^{5/2}}$ and $\Delta \phi_A(A) = -d\varepsilon^2$.

  The paper's displayed expressions coincide with the planar case $d = 2$. Crucially, along a complexified unit line $P(z) = A_0 + z v$ (`\|v\|_2 = 1`), evaluating the polynomial factor $d + (d + 2s - 2)(\varepsilon z)^2$ at the branch points $z = \pm i / \varepsilon$ (where $(\varepsilon z)^2 = -1$) gives $d - (d + 2s - 2) = 2(1 - s)$, which is nonzero for both $s = 1/2$ and $s = -1/2$ and completely independent of $d$. Thus the complex branch-point pole-order contradiction and Theorem 1 remain valid for all $d \ge 1$.

- **Formalized counterexamples and general-$d$ statements (`Papers/arxiv_2403_18017/RadialBasisLaplacian.lean`)**:
  - Counterexamples on the open unit ball $\Omega = B(0, 1) \subset \mathbb{R}^3$ with $\varepsilon = 1 > 0$ and $A = 0 \in \Omega$:
    - `Papers.arxiv_2403_18017.errata_laplacian_mqBasis_dim_three`: proves $\Delta \phi_0^{\mathrm{MQ}}(0) = 3 \ne 2 \cdot 1^2$.
    - `Papers.arxiv_2403_18017.errata_laplacian_imqBasis_dim_three`: proves $\Delta \phi_0^{\mathrm{IMQ}}(0) = -3$, differing from both $-2 \cdot 1^2$ and $2 \cdot 1^2$.
  - Repaired general-$d$ theorems and $d = 2$ specializations:
    - `Papers.arxiv_2403_18017.laplacian_radialBasis`, `Papers.arxiv_2403_18017.laplacian_powerQuadricBasis`, `Papers.arxiv_2403_18017.laplacian_mqBasis`, `Papers.arxiv_2403_18017.laplacian_imqBasis`, `Papers.arxiv_2403_18017.laplacian_mqBasis_self`, `Papers.arxiv_2403_18017.laplacian_imqBasis_self`, together with `laplacian_powerQuadricBasis_dim_two`, `laplacian_mqBasis_dim_two`, and `laplacian_imqBasis_dim_two`.
    - General-$d$ cleared-pole identities: `Papers.arxiv_2403_18017.complexKansaClearedPole_mq` and `Papers.arxiv_2403_18017.complexKansaClearedPole_imq` in `Papers/arxiv_2403_18017/ComplexSingularity.lean` (note also that `main.tex` line 291 has a minor typographical omission of the exponent `2` in `(1+(\varepsilon z))^5` between lines 288 and 294).

---

### 2. Omission of Constant Term $1$ in the Spanning Set for $\beta(P)$

- **Source location (`arXiv:2403.18017v1`, `main.tex` lines 234–244; Section 2, Proof of Theorem 1, Eqs. (13)–(14))**:
  In the proof of Theorem 1, expanding $\delta(P) = \det(\tilde{K}(P))$ along row $n + 1$ gives
  $$\delta(P) = -\det(K_{n-1})(\Delta \phi_n(P))^2 + \alpha(P)\Delta \phi_n(P) + \beta(P),$$
  and line 243 states that
  $$\beta \in \mathrm{span}\bigl\{\Delta \phi_i \Delta \phi_j,\; \Delta \phi_i \Delta \psi_h,\; \psi_k \Delta \phi_i,\; \psi_k \Delta \psi_h \;:\; 1 \le i, j \le n - 1,\; 1 \le k, h \le m\bigr\}.$$

- **Mathematical analysis**:
  In the bordered matrix $\tilde{K}(P)$, row $n + 1$ and column $n + 1$ meet at the constant diagonal entry $c = \Delta \phi_0(0) = \pm d\varepsilon^2$, whose cofactor is $\det(K_n)$. By the bordered Cauchy/Laplace cofactor expansion,
  $$\det(\tilde{K}(P)) = c\,\det(K_n) - \sum_{a, b} u_a(P)\,(\mathrm{adj}\,K_n)_{a,b}\,w_b(P),$$
  so isolating the terms independent of $\Delta \phi_n(P)$ leaves the constant contribution $c\,\det(K_n)$ inside $\beta(P)$. For Inverse MultiQuadrics in dimension $d = 2$, every generator in the unaugmented spanning set of line 243 decays to $0$ as $\|P\|_2 \to \infty$ (since $\psi_k(P) = O(\|P\|_2^{-1})$ and $\Delta \phi_A(P) = O(\|P\|_2^{-3})$), so a nonzero constant $c\,\det(K_n)$ does not lie in that span. Adjoining the constant function $1$ to the spanning set makes the membership hold for all $n \ge 1$ and $m \ge 1$, and preserves analyticity of $\beta(P(z))$ at $z = \pm i / \varepsilon$ because constant functions are entire. (Additionally, in the base step from $n = 0$ to $n = 1$ where no prior interior node $P_n$ exists, `main.tex` implicitly folds that step into the induction; `ComplexSingularity.lean` also provides an explicit boundary-pivot complex branch-point proof for $n = 0 \to 1$.)

- **Formalized counterexample and amended statement (`Papers/arxiv_2403_18017/ComplexSingularity.lean`)**:
  - Counterexample on the planar open unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ (where the paper's $d = 2$ Laplacian formulas hold verbatim), with $\varepsilon = 1 > 0$, $n = 1$ ($P_1 = 0 \in \Omega$), and $m = 1$ ($Q_1 = e_1 \in \partial\Omega$):
    - `Papers.arxiv_2403_18017.errata_kansaBeta_not_mem_unaugmented_imq_dim_two`: proves that there do not exist $\alpha$ in `kansaAlphaSubspace` and $\beta$ in `kansaBetaUnaugmentedSubspace` satisfying $\delta(P) = -\det(K_0)(\Delta \phi_1(P))^2 + \alpha(P)\Delta \phi_1(P) + \beta(P)$ for all $P \in \Omega$ (along the ray $t e_1$ as $t \to +\infty$, $\delta(t e_1) \to c \det(K_1) = 15/4$, whereas any expression using `kansaBetaUnaugmentedSubspace` tends to $0$).
  - Repaired span and decomposition:
    - `Papers.arxiv_2403_18017.kansaBetaSubspace`, `Papers.arxiv_2403_18017.det_augmentedKansaMatrix_snoc_eq_quadratic`, `Papers.arxiv_2403_18017.kansaAlpha_mem_kansaAlphaSubspace`, and `Papers.arxiv_2403_18017.kansaBeta_mem_kansaBetaSubspace`.

## Source & Attribution

- **Title**: *Nonsingularity of unsymmetric Kansa matrices: random collocation by MultiQuadrics and Inverse MultiQuadrics*
- **Author(s)**: R. Cavoretto, F. Dell'Accio, A. De Rossi, A. Sommariva, M. Vianello
- **Copyright**: Copyright © 2024 R. Cavoretto, F. Dell'Accio, A. De Rossi, A. Sommariva, M. Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18017 (`arXiv:2403.18017v1`, submitted 2024-03-26); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2403.18017v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers all definitions, algebraic and analytic identities, boundary unisolvence results, complex branch-point arguments, and the main theorem (Theorem 1) of `arXiv:2403.18017v1` under standard Lean axioms, with zero `sorry`s, zero custom axioms or imported megatheorems, and zero conditional conjecture assumptions. Passing prose remarks in Section 1 and Section 2 on historical numerical experiments, continuous elliptic regularity on Lipschitz domains, and acceptance-rejection random variate generation are background context rather than formal statements in the paper; every mathematical equation and theorem in Section 2 is formalized in arbitrary Euclidean dimension $d \ge 1$.

For an open connected domain $\Omega \subseteq \mathbb{R}^d$, shape parameter $\varepsilon > 0$, $m \ge 1$ pairwise distinct boundary collocation points $Q_1, \dots, Q_m \in \partial\Omega$, and an independent and identically distributed (i.i.d.) sequence of interior collocation points $P_1, P_2, \dots \in \Omega$ drawn from any probability density $\sigma \in L^1_+(\Omega)$, the $(n + m) \times (n + m)$ unsymmetric Kansa collocation matrix
$$K_{n,m}(\{P_i\}, \{Q_h\}) = \begin{pmatrix} \Delta\Phi & \Delta\Psi \\ \Phi & \Psi \end{pmatrix}$$
associated with either MultiQuadrics $\phi_\varepsilon(r) = \sqrt{1 + (\varepsilon r)^2}$ or Inverse MultiQuadrics $\phi_\varepsilon(r) = (1 + (\varepsilon r)^2)^{-1/2}$ is proved to be **almost surely nonsingular** for every $n \ge 0$ (`mqKansaMatrix_det_ne_zero_ae`, `imqKansaMatrix_det_ne_zero_ae`, `ae_forall_mqKansaMatrix_isUnit`, `ae_forall_imqKansaMatrix_isUnit`), yielding almost-sure existence and uniqueness of the discrete Dirichlet Poisson collocation ansatz for all right-hand sides $f$ and $g$ (`ae_existsUnique_solvesDiscreteDirichletPoisson_mq`, `ae_existsUnique_solvesDiscreteDirichletPoisson_imq`).

The formal proof establishes each component from first principles on `EuclideanSpace ℝ (Fin d)`:

1. **Exact Euclidean Laplacians and real analyticity**: Fréchet-derivative computation of `InnerProductSpace.laplacian` (`Δ`) on `radialBasis`, `powerQuadricBasis`, `mqBasis`, and `imqBasis` in $\mathbb{R}^d$, real analyticity of the basis functions, their Laplacians, and the augmented Kansa determinant $\delta(P) = \det(\tilde{K}(P))$, and equivalence between the block matrix equation and discrete Dirichlet Poisson collocation.
2. **Boundary unisolvence ($n = 0$)**: Gaussian integral representations $(1 + s^2)^{-1/2} = \pi^{-1/2}\int_0^\infty t^{-1/2} e^{-(1+s^2)t}\,dt$ and $\sqrt{1 + s^2} = 1 + (2\sqrt{\pi})^{-1}\int_0^\infty t^{-3/2}(1 - e^{-s^2 t})e^{-t}\,dt$, Bochner/Bochner–Schoenberg strict positive definiteness for IMQ boundary matrices, and Micchelli's strict conditional positive definiteness of order $1$ together with nodal invertibility for MQ boundary matrices.
3. **Cofactor decomposition and complex branch-point analysis**: bordered adjugate expansion of $\delta(P) = \det(\tilde{K}(P))$, analytic continuation along complexified unit lines $P(z) = A_0 + z v$ across open complex rectangles $\{z \in \mathbb{C} : |\mathrm{Re}\,z| < \eta,\; |\mathrm{Im}\,z| < 1/\varepsilon\}$, cleared-pole limits as $z = i\tau \to i/\varepsilon$ separating the singular principal branch from the analytic terms at distinct prior nodes, and deterministic non-vanishing on nonempty open sets $\Omega \subseteq \mathbb{R}^d$ for both $n = 0 \to 1$ and $n \ge 1$.
4. **Measure-theoretic induction and concrete 3D benchmark**: Mityagin's theorem on Lebesgue-null zero sets of nontrivial real-analytic functions on connected open sets transferred to `densityMeasure Ω σ`, Tonelli/Fubini disintegration along `Fin.snoc` and `Fin.init`, pushforward identification for `ProbabilityTheory.IsIIDSample`, strong induction over $n \in \mathbb{N}$, instantiation on the open unit ball $B(0, 1) \subset \mathbb{R}^3$ with uniform density and antipodal boundary nodes $\pm e_1$, and deterministic existence of an injective unisolvent sequence in $\Omega$.

## Module Structure & Source Correspondence

All paper-specific declarations reside in `namespace Papers.arxiv_2403_18017` and are re-exported by [`Papers/arxiv_2403_18017.lean`](Papers/arxiv_2403_18017/).

| Source (`arXiv:2403.18017v1`) | Module | Principal Lean Declarations |
|:--- |:--- |:--- |
| §2, Eqs. (1)–(12), augmented matrix $\tilde{K}(P)$ | [`RadialBasisLaplacian.lean`](Papers/arxiv_2403_18017/RadialBasisLaplacian.lean) | `mqProfile`, `imqProfile`, `powerQuadricProfile`, `radialBasis`, `mqBasis`, `imqBasis`, `laplacian_radialBasis`, `laplacian_powerQuadricBasis`, `laplacian_mqBasis`, `laplacian_imqBasis`, `SolvesDirichletPoisson`, `kansaAnsatz`, `SolvesDiscreteDirichletPoisson`, `kansaMatrix`, `mqKansaMatrix`, `imqKansaMatrix`, `kansaMatrix_mulVec_eq_iff`, `existsUnique_solvesDiscreteDirichletPoisson_of_isUnit`, `augmentedKansaMatrix`, `kansaMatrix_snoc_eq_augmentedKansaMatrix`, `analyticOnNhd_det_augmentedKansaMatrix_mqProfile`, `analyticOnNhd_det_augmentedKansaMatrix_imqProfile` |
| §2, Proof of Theorem 1, base case $n = 0$ (IMQ positive definiteness & Micchelli's MQ theorem) | [`BoundaryUnisolvence.lean`](Papers/arxiv_2403_18017/BoundaryUnisolvence.lean) | `inv_sqrt_eq_integral_gaussian`, `sqrt_eq_integral_one_sub_gaussian`, `mqBoundaryMatrix`, `imqBoundaryMatrix`, `posDef_imqBoundaryMatrix`, `det_imqBoundaryMatrix_pos`, `isUnit_imqBoundaryMatrix`, `mq_quadraticForm_neg_of_sum_eq_zero`, `isStrictlyCPD_neg_mqKernel`, `isUnit_mqBoundaryMatrix`, `det_mqBoundaryMatrix_ne_zero`, `isUnit_mqBoundaryMatrix_iff`, `isUnit_imqBoundaryMatrix_iff` |
| §2, Proof of Theorem 1, Eqs. (13)–(16), complex branch-point argument | [`ComplexSingularity.lean`](Papers/arxiv_2403_18017/ComplexSingularity.lean) | `det_augmentedKansaMatrix_eq_adjugate_sum`, `kansaAlpha`, `kansaBeta`, `kansaAlphaSubspace`, `kansaBetaSubspace`, `det_augmentedKansaMatrix_snoc_eq_quadratic`, `kansaAlpha_mem_kansaAlphaSubspace`, `kansaBeta_mem_kansaBetaSubspace`, `complexQuadricArg`, `complexKansaClearedPole_mq`, `complexKansaClearedPole_imq`, `eq_zero_on_imag_Ioo_of_analyticOnNhd_complexKansaStripRect`, `exists_mem_det_augmentedKansaMatrix_zero_mq_ne_zero`, `exists_mem_det_augmentedKansaMatrix_zero_imq_ne_zero`, `exists_mem_det_augmentedKansaMatrix_snoc_mq_ne_zero`, `exists_mem_det_augmentedKansaMatrix_snoc_imq_ne_zero` |
| §2, Theorem 1 probability density & Mityagin zero-set steps, 3D uniform ball model | [`CollocationMeasure.lean`](Papers/arxiv_2403_18017/CollocationMeasure.lean) | `IsProbabilityDensityOn`, `densityMeasure`, `isProbabilityMeasure_densityMeasure`, `pos_dim_of_frontier_nodes`, `densityMeasure_setOf_eq_zero_of_analyticOnNhd`, `ae_ne_zero_of_densityMeasure_of_analyticOnNhd`, `ae_pi_fin_succ_of_snoc_pred`, `ae_pi_fin_init`, `ae_pi_last_mem_and_ne_nodes`, `IsIIDSample.map_fin_prefix_eq_pi`, `IsIIDSample.ae_fin_prefix`, `unitBall3D`, `uniformBall3DDensity`, `antipodalBall3DBoundary`, `uniformBall3DSampleMeasure`, `unitBall3D_collocation_model_consistent` |
| §2, Theorem 1 & Proof of Theorem 1 (inductive completion, discrete Poisson solvability, deterministic existence) | [`RandomCollocation.lean`](Papers/arxiv_2403_18017/RandomCollocation.lean) | `ae_pi_det_mqKansaMatrix_ne_zero`, `ae_pi_det_imqKansaMatrix_ne_zero`, `mqKansaMatrix_det_ne_zero_ae`, `mqKansaMatrix_isUnit_ae`, `imqKansaMatrix_det_ne_zero_ae`, `imqKansaMatrix_isUnit_ae`, `ae_forall_mqKansaMatrix_isUnit`, `ae_forall_imqKansaMatrix_isUnit`, `ae_existsUnique_solvesDiscreteDirichletPoisson_mq`, `ae_existsUnique_solvesDiscreteDirichletPoisson_imq`, `ae_forall_unitBall3D_mq_and_imq_isUnit`, `exists_seq_mem_and_forall_mq_imq_isUnit` |

## Verification

Build and check the umbrella module and its axiom footprint with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2403_18017
```

All declarations depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
