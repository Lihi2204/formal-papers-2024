# Group-Convolutional Extended Dynamic Mode Decomposition (`arXiv:2411.00905v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, lemma, proposition, theorem, and worked
analytical example in Hans Harder, Feliks Nüske, Friedrich M. Philipp, Manuel Schaller, Karl
Worthmann, and Sebastian Peitz, *Group-Convolutional Extended Dynamic Mode Decomposition*
(`arXiv:2411.00905v3`, Physica D, DOI `10.1016/j.physd.2025.134725`).

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled TeX source
`convolutional_edmd.tex` (`arXiv:2411.00905v3`) during formalization,
together with formal counterexamples and corrected theorems in `namespace Papers.arxiv_2411_00905`.

### 1. Inverse-vs-direct right-orbit action in Lemma 1

- **Location**: `convolutional_edmd.tex`, Section 2.2, Lemma 1.
- **Compiled statement**: Given a right action of a finite group $G$ on a finite set $O$ and a
  matrix $K \in \mathbb{C}^{O \times O}$, the paper defines the left group action on vectors
  $y \in \mathbb{C}^O$ by $(g \cdot y)_o := y_{o \cdot g^{-1}}$.
- **Note**: Because $o \mapsto o \cdot g$ is already a *right* action on $O$
  ($(o \cdot g_1) \cdot g_2 = o \cdot (g_1 g_2)$), defining $(g \cdot y)_o := y_{o \cdot g^{-1}}$
  reverses the multiplication order on non-abelian groups:
  $$(g_1 \cdot (g_2 \cdot y))_o = (g_2 \cdot y)_{o \cdot g_1^{-1}} = y_{(o \cdot g_1^{-1}) \cdot g_2^{-1}} = y_{o \cdot (g_2 g_1)^{-1}} = ((g_2 g_1) \cdot y)_o,$$
  which fails the left-action associativity law $(g_1 g_2) \cdot y = g_1 \cdot (g_2 \cdot y)$
  whenever $g_1 g_2 \neq g_2 g_1$.
- **Counterexample and formalization**:
  - Counterexample: `invInducedMap_not_mul_compat_perm_fin3` in
    `Papers/arxiv_2411_00905/OrbitsAndEquivariance.lean` constructs explicit non-commuting
    permutations $g_1, g_2 \in S_3$ (`Equiv.Perm (Fin 3)`) and a vector $y : S_3 \to \mathbb{C}$
    for which `invInducedMap (g_1 * g_2) y ≠ invInducedMap g_1 (invInducedMap g_2 y)`.
  - Repair: Using the direct right-orbit shift $(g \cdot y)_o := y_{o \cdot g}$
    (`leftInducedMulAction` in `Papers/arxiv_2411_00905/OrbitsAndEquivariance.lean`) gives a
    genuine left $G$-action (`(g_1 * g_2) • y = g_1 • (g_2 • y)`), under which Lemma 1
    (`isEquivariantMatrix_iff_isLeftEquivariant_mulVec` and `vecOrbitEquiv_mulVec_eq_convKernelAct`)
    holds verbatim for arbitrary finite groups, including non-abelian groups.

### 2. Sign in the reflection-action PDE example

- **Location**: `convolutional_edmd.tex`, Section 2.1 ("Actions on PDEs").
- **Compiled statement**: For the reflection group $(\{+1, -1\}, \cdot)$ acting on $\mathbb{R}$
  by multiplication, the text defines the induced action on twice-differentiable functions
  $y \in C^2(\mathbb{R})$ by $(g \cdot y)(x) = y(-g \cdot x)$.
- **Note**: Evaluating at the group identity $g = 1$ yields $(1 \cdot y)(x) = y(-x) \neq y(x)$,
  violating the identity axiom $1 \cdot y = y$ of a group action.
- **Counterexample and formalization**:
  - Counterexample: `pdeLiteralReflMap_one_ne_id` in
    `Papers/arxiv_2411_00905/OrbitsAndEquivariance.lean` proves that `pdeLiteralReflMap 1` does
    not fix `id` on `C2Real` ($C^2(\mathbb{R})$).
  - Repair: Since $g^{-1} = g$ for $g \in \{+1, -1\}$, the standard left action $(g \cdot y)(x) =
    y(g^{-1} x) = y(g x)$ (`instMulActionUnitsIntC2Real` in
    `Papers/arxiv_2411_00905/OrbitsAndEquivariance.lean`) satisfies both $1 \cdot y = y$ and
    $(g_1 g_2) \cdot y = g_1 \cdot (g_2 \cdot y)$.

### 3. Unitarity hypothesis in Plancherel's Frobenius-norm identity (Lemma 2)

- **Location**: `convolutional_edmd.tex`, Section 2.3, Lemma 2.
- **Compiled statement**: Given any complete family $\mathcal{F}$ of inequivalent irreducible
  matrix representations of a finite group $G$, Lemma 2 states
  $$\|u\|_F^2 = \frac{1}{|G|} \sum_{\rho \in \mathcal{F}} d_\rho \|\hat{u}(\rho)\|_F^2$$
  without explicitly assuming that the matrix representations $\rho \in \mathcal{F}$ are unitary.
- **Note**: While every finite-group representation is equivalent to a unitary one (Weyl's
  unitarian trick), the Frobenius-norm identity is basis-dependent and fails if a non-unitary
  similarity transform is chosen for one of the irreducible matrix representations in $\mathcal{F}$.
- **Counterexample and formalization**:
  - Counterexample: `plancherel_not_hold_nonunitary_perm_fin3` in
    `Papers/arxiv_2411_00905/GroupFourierTransform.lean` exhibits a complete family of irreducible
    matrix representations of $S_3$ (`Equiv.Perm (Fin 3)`) obtained by conjugating the 2D standard
    representation by an invertible non-unitary matrix $P = \mathrm{diag}(2, 1)$, and proves that
    the Plancherel Frobenius-norm equality fails on the indicator signal $\delta_{(0\,1)}$
    (`Pi.single (Equiv.swap 0 1) 1`).
  - Repair: Adding the unitarity assumption `CompleteIrrepFamily.IsUnitary` ($\rho(g)^* \rho(g) = I$
    for all $\rho \in \mathcal{F}$ and $g \in G$) yields the exact Plancherel identities
    `plancherel_scalar` and `plancherel_vec` in `Papers/arxiv_2411_00905/GroupFourierTransform.lean`,
    and `exists_unitary_completeIrrepFamily` proves that such a unitary complete irreducible
    family exists for every finite group.

*(Note: In Section 2.3, the paper writes the eigenvalues of $\hat{A}(\rho_0)$ and $\hat{A}(\rho_1)$
for the spring system with square roots of negative reals $\sqrt{-3 + \sqrt{5}}$ and
$\sqrt{-5 + \sqrt{5}}$; since $\sqrt{5} < 3 < 5$, these principal square roots are
$i\sqrt{3 - \sqrt{5}}$ and $i\sqrt{5 - \sqrt{5}}$, making all eight eigenvalues purely imaginary,
as formalized in `springFourierKernelZero_eigenvalues_det_eq_zero` and
`springFourierKernelOne_eigenvalues_det_eq_zero` in
`Papers/arxiv_2411_00905/SpectralAndFourierEDMD.lean`.)*

## Source & Attribution

- **Title**: *Group-Convolutional Extended Dynamic Mode Decomposition*
- **Author(s)**: Hans Harder, Feliks Nüske, Friedrich M. Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz
- **Copyright**: Copyright © 2024–2025 Hans Harder, Feliks Nüske, Friedrich M. Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00905 (`arXiv:2411.00905v3`); DOI: https://doi.org/10.1016/j.physd.2025.134725
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2411.00905v3`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All formal declarations reside inside `namespace Papers.arxiv_2411_00905` and are exported by
`Papers/arxiv_2411_00905.lean`:

- **`Papers.arxiv_2411_00905.OrbitsAndEquivariance`**:
  - Left and right group actions, free actions, invariant functions, and equivariant maps
    (Section 2.1).
  - Orbit representative sets (`IsOrbitRepSet`), their existence (`exists_isOrbitRepSet`), and the
    induced coordinate/vector space equivalences `IsOrbitRepSet.orbitCoordEquiv` and
    `IsOrbitRepSet.vecOrbitEquiv`.
  - Characterization of `G`-equivariant matrices via group-convolution kernels
    (`isEquivariantMatrix_iff_isLeftEquivariant_mulVec`, `equivariantMatrixEquivConvKernel`,
    `vecOrbitEquiv_mulVec_eq_convKernelAct`; Lemma 1, Section 2.2).
  - Left/right eigenpair duality (`leftEigenpair_iff_convKernelAct_transposeKernel`).
  - Worked examples from Sections 2.1–2.2: `D_4` on the unit square, `ZMod 2` diagonal orbits on
    `Fin 2 × Fin 2`, reflection actions on `C²(ℝ)`, block-circulant matrices (`N = 1`
    periodic heat operator), and the 4-node symmetric spring chain.
- **`Papers.arxiv_2411_00905.GroupFourierTransform`**:
  - Matrix and linear representations, equivalence (`AreEquivMatrixRep`), unitarity
    (`IsUnitaryMatrixRep`), complete irreducible families (`CompleteIrrepFamily`), and existence
    of unitary complete irreducible families for every finite group via Weyl unitarization
    (`exists_unitary_completeIrrepFamily`).
  - Generalized Fourier transform (`gftScalar`, `gftVec`, `gftKernel`), inversion
    (`igftScalar_gftScalar`), and the convolution theorems (`gftScalar_groupConv`,
    `gftVec_convKernelAct`, `gftKernel_convKernelComp`; Section 2.3).
  - Frobenius-norm Plancherel identity (`plancherel_scalar`, `plancherel_vec`; Lemma 2,
    Section 2.3), a non-unitary counterexample on `S_3`
    (`plancherel_not_hold_nonunitary_perm_fin3`), and multi-dimensional abelian DFT reduction
    (`abelianGridChar`).
- **`Papers.arxiv_2411_00905.EquivariantEDMD`**:
  - Koopman operators (`koopmanScalar`, `koopmanVec`) and equivariance of the Koopman operator on
    an equivariant observable dictionary (`koopmanScalar_obsLeftAct`; Section 2).
  - Finite-dimensional EDMD Galerkin projection (`edmdSpanEndo`), least-squares loss (`edmdLoss`),
    and normal equations (`IsEDMDMatrix`, `exists_isEDMDMatrix`,
    `isEDMDMatrix_unique_of_linearIndependent_toLp`).
  - Existence of an equivariant / group-convolutional EDMD minimizer under a `G`-invariant
    measure (`exists_equivariant_edmdLoss_le`, `exists_equivariant_isEDMDMatrix`,
    `exists_convKernel_isEDMDMatrix`; Theorem 3.1, Section 3), plus uniqueness
    inheritance (`isEquivariantMatrix_of_unique_isEDMDMatrix`).
  - Generating observables (`generatedObservable`, `extractGeneratingObservable`, `cubicGenObs`,
    `cnn1x1GenObs`; Section 3) and a non-abelian `S_3` joint witness
    (`exists_unique_equivariant_isEDMDMatrix_perm_fin3`).
- **`Papers.arxiv_2411_00905.EuclideanPDEs`**:
  - Euclidean group `E(d)` (`AffineIsometryEquiv ℝ (EuclideanSpace ℝ (Fin d))`) action on spatial
    fields (`euclideanFieldAct`, `euclideanFieldMulAction`; Section 2).
  - `E(d)`-equivariance of the gradient (`gradient_euclideanFieldAct`), Laplacian
    (`laplacian_euclideanFieldAct`), biharmonic operator (`biharmonic_euclideanFieldAct`),
    Kuramoto–Sivashinsky operator (`kuramotoSivashinskyOp_euclideanFieldAct`; Section 2),
    and 2D spiral-wave reaction–diffusion operator (`spiralWaveOp_euclideanFieldAct`;
    Section 3.1), together with time-step and limit-cycle equivariance.
  - Relative eigenfunction residual `SRR_eig` (`eigRelResidualSq`, `srrEigPercent`;
    Section 3.1) and its empirical trajectory evaluation
    (`srrEigPercent_empiricalMeasure`).
- **`Papers.arxiv_2411_00905.SpectralAndFourierEDMD`**:
  - Inverse vector and kernel GFT `ℂ`-linear equivalences (`gftVecEquiv`, `gftKernelEquiv`).
  - Eigenspace block-decomposition (`eigenspaceConvEquiv`), exact multiplicity formula
    (`finrank_eigenspace_convKernelAct_eq_sum`), and Proposition 1 (`hasEigenvalue_convKernelAct_iff`,
    `finrank_eigenspace_convKernelAct_ge_deg`; Section 2.3, Åhlander and
    Munthe-Kaas, 2006, Proposition 2), plus explicit Fourier eigenvector lifting
    (`fourierPadVec`, `convKernelAct_fourierPadVec`, `linearIndependent_fourierPadVec`).
  - Fourier-transformed `4 × 4` blocks of the symmetric spring system
    (`gftKernel_springKernelℂ_zero`, `gftKernel_springKernelℂ_one`), their characteristic
    polynomials (`det_sub_springFourierKernelZero_eq`, `det_sub_springFourierKernelOne_eq`), and
    verification of all eight purely imaginary closed-form eigenvalues
    (`springFourierKernelZero_eigenvalues_det_eq_zero`,
    `springFourierKernelOne_eigenvalues_det_eq_zero`).
  - Plancherel decomposition of the convolutional EDMD loss (`convKernelLoss_eq_fourier`) and
    equivalence with independent representation-block minimization
    (`isConvKernelMinimizer_igftKernel`; Section 3, decoupled Fourier optimization).

## Verification & Scope

- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.
- **Scope**: All mathematical definitions, lemmas, propositions, theorems, and closed-form
  examples in `arXiv:2411.00905v3` (`convolutional_edmd.tex`) are
  formalized. Empirical numerical experiments, neural-network training curves, and benchmark plots
  in Section 4 (such as empirical `SRR_eig` runtime curves and sensor-placement plots) are outside
  the scope of formal mathematical proof, while the mathematical definitions and equivariance
  properties of the underlying PDE operators and `SRR_eig` metric are formalized in
  `EuclideanPDEs.lean`.
- **Formalization notes**: Three minor sign/convention/hypothesis discrepancies in `arXiv:2411.00905v3` are
  documented with formal counterexamples and corrected statements in
  `## Formalization Notes`.
