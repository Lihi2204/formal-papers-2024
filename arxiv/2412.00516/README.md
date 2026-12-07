# Kantorovich-Rubinstein duality theory for the Hessian

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Karol Bołbotowski and Guy Bouchitté, *Kantorovich-Rubinstein duality
theory for the Hessian* (`arXiv:2412.00516v3`).

## Formalization Notes

All items below concern compiled text in `grillage_arxivV3.tex`
(`arXiv:2412.00516v3`, Karol Bołbotowski and Guy Bouchitté, *Kantorovich-Rubinstein duality
theory for the Hessian*). Each entry records the exact source location, formalizes a counterexample
within the paper's standing assumptions, and states the sharp amended theorem proved in Lean 4.

---

### 1. Unbounded-support non-closedness of $\mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$ (Corollary 1.2(ii) & Theorem 5.1(i))

- **Source location (`arXiv:2412.00516v3`)**: `grillage_arxivV3.tex`, Introduction, Corollary 1.2(ii)
  (Eq. (1.19), lines 523–527) and Section 5, Theorem 5.1(i) (Eq. (5.7), lines 1783–1787).
- **Note**: Corollary 1.2(ii) describes the diameter-ball union
  $\mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu):= \bigcup_{(x,y) \in \mathrm{spt}\,\mu \times
  \mathrm{spt}\,\nu} B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$ as "the closed subset"
  containing $\mathrm{spt}\,\overline{\sigma}$, and Theorem 5.1(i) states
  $\mathrm{spt}\,\sigma_{\overline{\pi}} \subset \mathcal{B}(\mathrm{spt}\,f_+, \mathrm{spt}\,f_-)$.
  When the supports are unbounded in $\mathbb{R}^d$ ($d \ge 2$),
  $\mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$ need not be closed in $\mathbb{R}^d$.
- **Lean counterexample**: `erratum_coro1_2_diameterBallUnion_not_isClosed` in
  `Papers/arxiv_2412_00516/GrillageSupport.lean` constructs centered probability measures
  $\mu = \delta_{(0,0)}$ and $\nu = \sum_{n=0}^{\infty} 2^{-(n+2)} (\delta_{(0, n+1)} +
  \delta_{(0, -(n+1))})$ in $\mathcal{P}_2(\mathbb{R}^2)$ with $[\mu] = [\nu] = 0$, verifies that
  $(1, 2/(k+2)) \in \mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$ for every $k \in \mathbb{N}$
  yet the limit $(1, 0) \notin \mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$, proving
  `¬ IsClosed (diameterBallUnion μ.support ν.support)`.
- **Amended theorems**:
  - Unconditionally, `coro1_intro_part2` (`GrillageSupport.lean`) and `optimal_grillage_part1`
    (`Grillage.lean`) establish zero total-variation mass on the complement
    `(matrixControlMeasure _) (diameterBallUnion ...)ᶜ = 0` and topological support inclusion
    `(matrixControlMeasure _).support ⊆ closure (diameterBallUnion ...)`.
  - Under compact endpoint supports (`IsCompact μ.support`, `IsCompact ν.support`),
    `isCompact_diameterBallUnion` and `isClosed_diameterBallUnion_of_isCompact`
    (`GrillageMeasure.lean`) prove compactness and closedness of `diameterBallUnion`, yielding the
    literal inclusion `(matrixControlMeasure _).support ⊆ diameterBallUnion ...` in
    `coro1_intro_part2`, `optimal_grillage_part1`, and Eq. (5.8) domain confinement
    `confinedBeckmannValue_eq_beckmannValue_of_diameterBallUnion_subset` (`Grillage.lean`).

---

### 2. Norm mismatch between $\mathcal{I}(f)$ and $\mathcal{I}'(f)$ (Proposition 2.1)

- **Source location (`arXiv:2412.00516v3`)**: `grillage_arxivV3.tex`, Subsection 2.1, Eqs. (2.3)–(2.4)
  (lines 751–761) and Proposition 2.1 (Eq. (2.5), lines 763–768).
- **Note**: Eq. (2.3) defines $\mathcal{I}(f)$ with the fixed spectral-norm
  constraint $\mathrm{Lip}(\nabla u) \le 1$, whereas Eq. (2.4) defines $\mathcal{I}'(f)$ using the
  polar $\varrho^0$ of an arbitrary symmetric matrix norm $\varrho$ on $\mathcal{S}^{d \times d}$,
  and Proposition 2.1 asserts $\mathcal{I}(f) = \mathcal{I}'(f)$ for any norm $\varrho$. Without
  matching the Hessian constraint $\varrho(\nabla^2 u) \le 1$ a.e. in $\mathcal{I}(f)$, the two
  values disagree when $\varrho \ne \varrho_{\mathrm{op}}$.
- **Lean counterexample**: `erratum_prop2_1_literal_mismatch` in
  `Papers/arxiv_2412_00516/BeckmannDuality.lean` takes $d = 1$, $\varrho(A) = 2\|A\|_{\mathrm{op}}$
  (satisfying `IsSymmMatrixNorm 1 ϱ`), and the admissible balanced load
  $f = \frac{1}{2}(\delta_{e_0} + \delta_{-e_0}) - \delta_0$, proving `hessianKRValue f = 1 / 2`
  while `beckmannValueNorm ϱ f = 1 / 4`.
- **Amended theorems**:
  - `hessianDualValueNorm_eq_beckmannValueNorm`, `hessianRegValueNorm_eq_beckmannValueNorm`,
    `exists_maximizer_hessianDualValueNorm`, and `exists_minimizer_beckmannValueNorm`
    (`BeckmannWeakDuality.lean`, `BeckmannDuality.lean`) prove exact zero-gap duality and joint
    attainment for arbitrary `IsSymmMatrixNorm d ϱ` under `HasBoundedHessianNorm ϱ u`.
  - `hessianKRValue_eq_beckmannValue`, `exists_maximizer_hessianKRValue`, and
    `exists_minimizer_beckmannValue` (`BeckmannDuality.lean`) specialize this duality to the
    canonical pair $\varrho = \varrho_{\mathrm{op}}$, $\varrho^0 = \|\cdot\|_*$.

---

### 3. Non-PSD matrix meet $M \wedge N$ and block covariance $G$ for non-commuting Gaussians (Subsection 4.2 & Remark 4.3)

- **Source location (`arXiv:2412.00516v3`)**: `grillage_arxivV3.tex`, Subsection 4.2 (lines 1391–1460)
  and Remark 4.3 (lines 1472–1480).
- **Note**: Subsection 4.2 defines $M \wedge N := M - (M - N)_+$ for general
  $M, N \in \mathcal{S}^{d \times d}_+$, labels it positive semidefinite (line 1391), forms the
  $2d \times 2d$ block covariance $G = \begin{bmatrix} M & M \wedge N \\ M \wedge N & N
  \end{bmatrix}$ and joint Gaussian plan $\gamma = \mathcal{N}(0, G)$ (lines 1408–1430), and
  Remark 4.3 (line 1479) states that $M \wedge N$ uniquely solves the reverse trace-maximization
  SDP over $\mathcal{S}^{d \times d}_+$ ($R \preceq M, R \preceq N$). When $M$ and $N$ do not
  commute, $M \wedge N$ need not be positive semidefinite (hence is not PSD-feasible in the
  reverse SDP over $\mathcal{S}^{d \times d}_+$) and $G$ need not be positive semidefinite (hence
  does not define a covariance matrix of any probability measure on $\mathbb{R}^{2d}$).
- **Lean counterexamples**: in `Papers/arxiv_2412_00516/GaussianExamples.lean`, using the strictly
  positive definite $2 \times 2$ matrices `erratum3MatM = [[51/10, 0], [0, 1/10]]` and
  `erratum3MatN = [[51/10, 6], [6, 91/10]]` (`posDef_erratum3MatM`, `posDef_erratum3MatN`):
  - `not_posSemidef_matrixMeet_erratum3` shows `matrixMeet erratum3MatM erratum3MatN` has `(1, 1)`
    entry `-1 / 2 < 0` and is therefore not positive semidefinite.
  - `not_posSemidef_blockCov_erratum3` evaluates the quadratic form of `G = Matrix.fromBlocks M
    (M ∧ N) (M ∧ N) N` at `((0, -5), (1, 0))` to `-22 / 5 < 0`, refuting `G.PosSemidef`.
  - `not_exists_gaussian_blockCov_erratum3` proves that no finite-second-moment probability measure
    on $\mathbb{R}^2 \times \mathbb{R}^2$ has covariance matrix `G`.
- **Amended theorems**:
  - `gaussian_hessianKR_ot3_minVar_optimality` (`GaussianExamples.lean`) proves all main optimality
    claims of Subsection 4.2 for **arbitrary** (possibly non-commuting) $M, N \in
    \mathcal{S}^{d \times d}_+$: `gaussianOptPotential` attains `hessianKRValue = ot3Value =
    (1 / 2) * ‖N - M‖_*`, `multivariateGaussian 0 (M ∨ N)` attains `minVarValue = (M ∨ N).trace`
    with unique covariance matrix `M ∨ N`, optimal three-plans with third marginal
    $\mathcal{N}(0, M \vee N)$ exist, and the explicit Gaussian martingale kernels
    $\mu \otimes \mathcal{N}(\cdot, (N-M)_+)$ and $\nu \otimes \mathcal{N}(\cdot, (M-N)_+)$ give
    valid convex-order couplings.
  - Under the commutativity hypothesis `Commute M N`, `posSemidef_matrixMeet_of_commute`,
    `posSemidef_fromBlocks_matrixMeet_of_commute`, and
    `commuting_gaussian_explicit_threePlan_optimal` (`GaussianExamples.lean`) verify PSDness of
    $M \wedge N$ and $G$ and optimality of the literal Gaussian coupling $\gamma = \mathcal{N}(0, G)$.
  - `trace_matrixJoin_le_and_eq_iff` (over $R \in \mathcal{S}^{d\times d}_+$) and
    `le_trace_matrixMeet_and_eq_iff` (over symmetric $R \in \mathcal{S}^{d\times d}$) in
    `MatrixJoinMeet.lean` give the sharp unconditional SDP characterizations of Remark 4.3.

---

### 4. $C^2$ regularity remark in Lemma 4.5 and Appendix C

- **Source location (`arXiv:2412.00516v3`)**: `grillage_arxivV3.tex`, Subsection 4.3, Lemma 4.5
  (lines 1605–1613) and Appendix C, proof of Lemma 4.5 (line 2050).
- **Note**: Lemma 4.5 asserts that "$u \notin C^2(\mathbb{R}^2)$ unless
  $\langle x_2 - y_2, y_1 - x_1 \rangle = 0$", and Appendix C (line 2050) asserts that "$u$ is not
  of class $C^2$ except for the case $\langle x_2 - y_2, y_1 - x_1 \rangle = 0$, which corresponds
  to the condition $\alpha = \beta$ exactly." In fact, with $\alpha = \pi / (2\theta_0)$ and
  $\beta = \alpha / (4\alpha - 1) = \pi / (2(2\pi - \theta_0))$, one has $\alpha = \beta$ iff
  $\theta_0 = \pi$, whereas $\langle x_2 - y_2, y_1 - x_1 \rangle = 0$ gives $\theta_0 = \pi / 2$,
  where $\alpha = 1 \ne 1/3 = \beta$. Moreover, $u \notin C^2(\mathbb{R}^2)$ for every
  $\theta_0 \in (0, \pi]$ (second radial derivatives along $\theta = 0$ and $\theta = \pi$ differ at
  the origin $z_0$), while $u \in C^2(\mathbb{R}^2 \setminus \{z_0\})$ holds iff $\theta_0 = \pi$.
- **Lean counterexamples**:
  - `erratum_lemma4_5_not_contDiff_two_at_right_angle` (`PolarRegularity.lean`) proves at
    $\theta_0 = \pi / 2$ that $\alpha = 1$, $\beta = 1/3$, $\alpha \ne \beta$, `HasOneLipGrad`,
    `¬ ContDiff ℝ 2 (polarPotential z₀ e₁ (π / 2))`, and
    `¬ ContDiffOn ℝ 2 (polarPotential z₀ e₁ (π / 2)) {z₀}ᶜ`.
  - `erratum_lemma4_5_right_angle_config` (`TwoPointCaseB.lean`) instantiates a concrete
    non-collinear centred `TwoPointConfig` $(x_1, x_2, y_1, y_2) = ((1, 0), (-3, 0), (2, 1),
    (-2, -1))$ satisfying all Case (B) inequalities with $\langle x_2 - y_2, y_1 - x_1 \rangle = 0$
    and $\theta_0 = \pi / 2$, realizing all conclusions on `C.uB` (and `polarPotential`).
- **Amended theorems**:
  - `memW2InftyLoc_polarPotential`, `hasOneLipGrad_polarPotential_iff`,
    `ae_hessianMatrix_mem_Icc_polarPotential_iff`, `not_contDiff_two_polarPotential`, and
    `contDiffOn_two_polarPotential_compl_singleton_iff` (`PolarRegularity.lean`) prove the full
    unconditional characterizations on `polarPotential`.
  - `TwoPointConfig.lemma4_5_uB` (`TwoPointCaseB.lean`) proves the full unconditional Lemma 4.5
    equivalence directly for `C.uB` under the sole assumption `C.θ₀B ≠ 0` (covering both the
    obtuse/right-angle admissibility direction and the acute-angle failure direction, witnessed
    explicitly by `lemma4_5_acute_failure_witness`), establishing $W^{2,\infty}_{\mathrm{loc}}$,
    `HasOneLipGrad ↔ ⟨x₂ - y₂, y₁ - x₁⟩ ≤ 0`, a.e. Hessian `∈ [-I, I] ↔ ⟨x₂ - y₂, y₁ - x₁⟩ ≤ 0`,
    global non-$C^2$, and punctured-plane non-$C^2$.

## Source & Attribution

- **Title**: *Kantorovich-Rubinstein duality theory for the Hessian*
- **Author(s)**: Karol Bołbotowski, Guy Bouchitté
- **Copyright**: Copyright © 2025 Karol Bołbotowski, Guy Bouchitté (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00516 (`arXiv:2412.00516v3`); `arXiv math.OC (2025)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Mathematical Scope

- **Formalized scope (`grillage_arxivV3.tex`, `arXiv:2412.00516v3`)**:
  - **Section 1 & Section 3 (Main duality, minimal variance, and disintegration)**: Theorem 1.1,
    Corollary 1.2, Theorem 1.3, Propositions 3.1 and 3.6, and Lemmas 3.3–3.5.
  - **Section 2 & Appendices A–B (Classical Beckmann framework and convex order)**: Proposition 2.1,
    Proposition A.1, Lemma B.1, Definition 2.2, Theorem 2.3 (Strassen's theorem), and properties
    `(p1)`–`(p2)`.
  - **Section 4 & Appendix C (Exact analytical examples)**: Subsection 4.1 (ordered measures,
    Proposition 4.1, and Remark 4.2 on square-corner non-uniqueness), Subsection 4.2 (centered
    Gaussian measures, Remark 4.3 SDP characterizations, and general non-commuting optimality
    alongside the commuting Gaussian three-plan), Subsection 4.3 and Appendix C (centred two-point
    planar measures in Case (A) via Lemma 4.4 and Case (B) via Lemma 4.5), and Subsection 4.4
    (basic first-order load $f^{x,y,z}$, Proposition 4.6, and Remark 4.7).
  - **Section 5 (Optimal grillage problem and domain confinement)**: Eq. (5.6) relaxation bound,
    global balance necessity, Theorem 5.1 (zero gap, support concentration, and $2 m n$-bar
    discrete graph concentration), and Eq. (5.8) non-binding domain confinement.
- **Out of scope**: Numerical second-order conic / finite-element discretizations in Examples
  5.2–5.3 and the open research questions in Subsection 5.3 (Problems 5.4–5.5).
- **Formalization notes**: Four statement discrepancies in `arXiv:2412.00516v3` (unbounded-support
  non-closedness of $\mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$, fixed spectral-norm vs.
  general-norm mismatch in Proposition 2.1, non-commuting Gaussian $M \wedge N$ / block covariance
  $G$ non-PSDness in Subsection 4.2 and Remark 4.3, and the $C^2$ remark at right angles in Lemma
  4.5 / Appendix C) are documented with compiling Lean counterexamples and sharp amended theorems
  in `## Formalization Notes`.

## Module Map

| Module | Source sections & main declarations |
|:--- |:--- |
| `MatrixNorms.lean` | Eq. (1.6) symmetric matrix norms `IsSymmMatrixNorm`, polar norm `symmPolarNorm`, spectral-nuclear duality, and Appendix A Prop. A.1 (`moreau_fenchel_duality_at_zero`). |
| `GoffmanSerrin.lean` | Symmetric/PSD matrix Radon measures (`IsSymmMatrixMeasure`, `IsPSDMatrixMeasure`), Goffman–Serrin functional `goffmanSerrinIntegral`, `beckmannEnergy`, and trace criterion (`trace_apply_univ_eq_beckmannEnergy_iff_isPSDMatrixMeasure`). |
| `WeightedSpaces.lean` | Weighted spaces `MemXp`, `MemXpZero`, moment measures `MemSignedMeasureP`/`MemVectorMeasureP`, `FirstOrderLoad`, `hessianMatrix`, `HasDiv2`, and Appendix B Lemma B.1 (`integration_by_parts_Rd`). |
| `Defs.lean` | Core variational functionals (`hessianDualValueNorm`, `hessianKRValue`, `beckmannValue`, `ot3Value`, `minVarValue`, `dualTwoConvexValue`), `MemW2InftyLoc`, `twoBarMeasure`, `basicPointLoad`, and `diameterBallUnion`. |
| `BeckmannWeakDuality.lean` | Subsection 2.1 primal attainment (`exists_maximizer_hessianDualValueNorm`) and weak second-order Beckmann duality (`hessianDualValueNorm_le_beckmannValueNorm`). |
| `ConvexOrderPrelim.lean` | Subsection 2.2 convex-order characterizations, Strassen couplings/dilations, and properties `(p1)`–`(p2)` including centered Gaussian Loewner order. |
| `BeckmannDuality.lean` | Subsection 2.1 Prop. 2.1 (`hessianDualValueNorm_eq_beckmannValueNorm`, `hessianKRValue_eq_beckmannValue`), dual attainment, and `erratum_prop2_1_literal_mismatch`. |
| `TwoConvexDuality.lean` | Subsections 3.1–3.3: Prop. 3.1 (`minVarValue_eq_dualTwoConvexValue`), Lemma 3.3 (`isEquilibriumThreePlan_iff_martingale_marginals`), Lemma 3.4 (`hasOneLipGrad_tfae`), Lemma 3.5 (`transformL`), and Prop. 3.6 (`hessianKRValue_add_half_variance_eq_dualTwoConvexValue`). |
| `MainTheorems.lean` | Subsections 3.4–3.5: Theorem 1.3 (`hessianKR_minVar_ot3_duality`), Theorem 1.1 (`hessianKR_ot3_strong_duality`), and planar positive-value witness. |
| `GrillageMeasure.lean` | Diameter-ball compactness/closedness, unit-interval representation of `twoBarMeasure`, superposition measure `grillageMeasure`, and general complement nullity. |
| `GrillageSupport.lean` | Subsection 3.6 Eq. (3.16) and Corollary 1.2 (`coro1_intro_part1`, `coro1_intro_part2`), plus `erratum_coro1_2_diameterBallUnion_not_isClosed`. |
| `Grillage.lean` | Section 5 Eq. (5.6), balance necessity (`isBalanced_of_exists_hasDiv2`), Theorem 5.1 (`optimalGrillageValue_eq_beckmannValue`, `optimal_grillage_part1`, `optimal_grillage_part2`), and Eq. (5.8) (`confinedBeckmannValue_eq_beckmannValue_of_diameterBallUnion_subset`). |
| `Examples.lean` | Subsection 4.1 Prop. 4.1 & Remark 4.2 (ordered measures and square-corner witness) and Subsection 4.4 Prop. 4.6 & Remark 4.7 ($f^{x,y,z}$ solutions). |
| `MatrixJoinMeet.lean` | Spectral positive part `posSemidefPartSymm`, matrix join/meet (`matrixJoin`, `matrixMeet`), spectral projectors/sign matrix, and Remark 4.3 unique SDP characterizations (`trace_matrixJoin_le_and_eq_iff`, `le_trace_matrixMeet_and_eq_iff`). |
| `GaussianExamples.lean` | Subsection 4.2 general centered Gaussian optimality (`gaussian_hessianKR_ot3_minVar_optimality`), commuting Gaussian three-plan (`commuting_gaussian_explicit_threePlan_optimal`), and non-commuting counterexamples (`not_posSemidef_matrixMeet_erratum3`, `not_posSemidef_blockCov_erratum3`, `not_exists_gaussian_blockCov_erratum3`). |
| `TwoPointMeasures.lean` | Subsection 4.3 `TwoPointConfig`, Lemma 4.4 (`caseA_iff_forall_γ_nonneg`), Case (A) optimality (`caseA_primal_dual_optimal`, `caseA_beckmann_optimal`), and `exists_caseA_twoPoint_witness`. |
| `PolarPotential.lean` | Polar piecewise cosine angular profile (`hProfile`, `hProfileDeriv`), planar rotation `rot90`, `polarAngle`, `polarPotential`, and boundary ray evaluations. |
| `PolarRegularity.lean` | Lemma 4.5 & Appendix C exact $C^1$, $W^{2,\infty}_{\mathrm{loc}}$, `HasOneLipGrad`, a.e. Hessian, non-$C^2$, and punctured-$C^2$ characterizations, plus `erratum_lemma4_5_not_contDiff_two_at_right_angle`. |
| `TwoPointCaseB.lean` | Subsection 4.3 Case (B) optimality (`lemma4_5_uB`, `caseB_primal_dual_optimal`, `caseB_beckmann_optimal`), `exists_caseB_twoPoint_witness`, `lemma4_5_acute_failure_witness`, and `erratum_lemma4_5_right_angle_config`. |
