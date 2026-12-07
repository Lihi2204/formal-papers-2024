# Non-Linear Classification of Finite-Dimensional Simple $C^*$-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bojan Kuzma and Sushil Singla, *Non-linear classification of finite-dimensional simple $C^*$-algebras* (`arXiv:2407.21582`).

## Formalization Notes

### Mathematical Boundary Notes on `arXiv:2407.21582`

During the Lean 4 formalization of Bojan Kuzma and Sushil Singla, *Non-linear classification of finite-dimensional simple $C^*$-algebras* (`arXiv:2407.21582`), we noted two minor boundary-condition omissions in auxiliary lemmas of Section 3. Neither affects **Theorem 2.1**, **Example 2.2**, **Corollary 2.3**, or **Concluding Remarks 4(A)–4(C)**, all of which hold unconditionally as stated in the paper.

---

### 1. Lemma 3.7 — Closing Left-Symmetry Sentence at $n = 1$ (`main.tex:357`)

### Statement in the Source Paper

In **Lemma 3.7** (`main.tex`, lines 350–357), for a finite-dimensional simple $C^*$-algebra $\mathfrak{A} = \mathcal{M}_n(\mathbb{F})$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$) over $\mathbb{R}$ or $\mathcal{M}_n(\mathbb{C})$ over $\mathbb{C}$ and $\boldsymbol{\Gamma} \in \{\Gamma_0, \Gamma, \hat{\Gamma}_0\}$, after the four-way characterization of right-symmetric / scalar-unitary vertices, the closing sentence reads:

> *"Furthermore, there are no loopless left-symmetric vertices in $\boldsymbol{\Gamma}(\mathfrak{A})$."* (`main.tex:357`)

### Boundary Analysis ($n = 1$ vs. $n \ge 2$)

- **Failure at $n = 1$ (including $\dim_{\mathbb{R}} \mathfrak{A} > 1$)**: When $n = 1$, every nonzero matrix $A \in \mathcal{M}_1(\mathbb{F})$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$) is a nonzero real (or complex) scalar multiple of a unitary $1 \times 1$ matrix, and Birkhoff–James orthogonality on $\mathcal{M}_1(\mathbb{C})$ over $\mathbb{R}$ (real inner-product space $\mathbb{R}^2$, $\dim_{\mathbb{R}} = 2 > 1$) and on $\mathcal{M}_1(\mathbb{H})$ over $\mathbb{R}$ (Euclidean space $\mathbb{R}^4$, $\dim_{\mathbb{R}} = 4 > 1$, non-abelian) is symmetric. Over $\mathbb{F}$ on $\mathcal{M}_1(\mathbb{F})$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$), $A \perp_{BJ} B$ with $A \ne 0$ implies $B = 0 \perp_{BJ} A$. Consequently, at $n = 1$, **every** loopless vertex in $\Gamma_0(\mathfrak{A})$, $\Gamma(\mathfrak{A})$, and $\hat{\Gamma}_0(\mathfrak{A})$ is left-symmetric.
- **Origin in the paper's proof**: The rank-$2$ matrix $B = w_1 w_1^* - \frac{1}{3} w_2 w_2^*$ constructed at `main.tex:399` uses two orthonormal vectors $w_1, w_2$, which implicitly requires $n \ge 2$.
- **Sharp repaired condition ($n \ge 2$)**: For all $n \ge 2$, there are no loopless left-symmetric vertices in $\Gamma_0(\mathfrak{A})$, $\Gamma(\mathfrak{A})$, or $\hat{\Gamma}_0(\mathfrak{A})$ across all four matrix models. In **Theorem 2.1**, the $n = 1$ real models $\mathcal{M}_1(\mathbb{C})$ ($\dim_{\mathbb{R}} = 2 = 2 \cdot 1^2$) and $\mathcal{M}_1(\mathbb{H})$ ($\dim_{\mathbb{R}} = 4 = 4 \cdot 1^2$) have maximal chain length $n = 1$, so Theorem 2.1 holds unconditionally without needing left-symmetry at $n = 1$.

### Formalized Lean 4 Declarations

- **Counterexamples and non-vacuity witness at $n = 1$** (`Papers/arxiv_2407_21582/LeftSymmetricVertices.lean`):
  - `Papers.arxiv_2407_21582.lemma_3_7_leftSymmetric_counterexample_n_eq_one`
  - `Papers.arxiv_2407_21582.lemma_3_7_leftSymmetric_counterexample_n_eq_one_projective_and_reduced`
  - `Papers.arxiv_2407_21582.lemma_3_7_counterexample_nonvacuous`
- **Sharp repaired theorems for $n \ge 2$** (`Papers/arxiv_2407_21582/LeftSymmetricVertices.lean`):
  - `Papers.arxiv_2407_21582.lemma_3_7_no_loopless_leftSymmetric_rclike`
  - `Papers.arxiv_2407_21582.lemma_3_7_no_loopless_leftSymmetric_complex_real`
  - `Papers.arxiv_2407_21582.lemma_3_7_no_loopless_leftSymmetric_quat`

---

### 2. Lemma 3.8 — Second Sentence When $A_n$ Is Diagonal (`main.tex:406-409`, `428`)

### Statement in the Source Paper

In **Lemma 3.8** (`main.tex`, lines 406–409), for a maximal chain $(A_1, \dots, A_n)$ of loopless vertices in $\boldsymbol{\Gamma}(\mathfrak{A})$, after asserting the existence of orthonormal bases $(u_1, \dots, u_n)$ and $(v_1, \dots, v_n)$ diagonalizing $A_k$ for all $1 \le k \le n - 2$ and $A_n$, the second sentence reads:

> *"Moreover, if $A_n$ is a diagonal matrix, then $A_{n-1}$ is also a diagonal matrix."* (`main.tex:408`)

In the proof at `main.tex:428`, this is justified via:

> *"Moreover, if $A_n$ is diagonal (i.e., $v_i=u_i=e_i$), then by Lemma 3.5, $\dim M_0(A_{n-1})=n-1$ and $A_{n-1}$ has a singular value decomposition $\beta_{n-1}\left(\sum_{j=1}^{n-1} e_j e_j^* + \mu e_n e_n^*\right)$..."* (`main.tex:428`)

### Boundary Analysis

- **Failure in the literal standard basis ($n \ge 2$)**: By **Lemma 3.7**, $A_n$ is always a nonzero scalar multiple of a unitary matrix (for example $A_n = I_n$), so all $n$ singular values of $A_n$ coincide. Consequently, $A_n$ being diagonal in the standard basis $(e_i)$ does not force the flag-adapted orthonormal bases $(u_i), (v_i)$ built from $M_0(A_1) \subset \dots \subset M_0(A_n)$ to equal $(e_i)$. Explicitly, at $n = 2$,
  $$A_1 = \begin{bmatrix} 1/2 & 1/2 \\ 1/2 & 1/2 \end{bmatrix}, \qquad A_2 = \begin{bmatrix} 1 & 0 \\ 0 & 1 \end{bmatrix}$$
  form a maximal ortho-chain in $\Gamma_0(\mathcal{M}_2(\mathbb{F}))$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$) with $A_2$ diagonal and $A_1$ non-diagonal ($M_0(A_1) = \operatorname{span}\{(1, 1)^T\}$).
- **Adapted-frame & standard-frame repairs**:
  1. **Adapted unitary frame (`v_i = u_i = e_i` after conjugating by $U^*, V$)**: In the same unitary bases $U, V$ that diagonalize $A_1, \dots, A_{n-2}$ and $A_n$ (`U^* A_k V = \beta_k \sum_{j \le k} e_j e_j^*` for $k < n - 1$ and `U^* A_n V = \beta_n I_n`), the penultimate matrix $U^* A_{n-1} V = \beta_{n-1}\bigl(\sum_{j=1}^{n-1} e_j e_j^* + \mu e_n e_n^*\bigr)$ (`|\mu| < 1`) is **also simultaneously diagonalized**. This is the exact statement used in the proof of **Theorem 2.1** (`main.tex:440`) after reducing to `U^* X V`.
  2. **Standard-basis alignment**: If $A_n$ is diagonal in the standard basis and $M_0(A_{n-1}) = \operatorname{span}\{e_1, \dots, e_{n-1}\}$ is spanned by the first $n - 1$ standard basis vectors, then $A_{n-1}$ is itself diagonal in the standard basis.

### Formalized Lean 4 Declarations

- **Counterexample and non-vacuity witness at $n = 2$** (`Papers/arxiv_2407_21582/PenultimateExtensions.lean`):
  - `Papers.arxiv_2407_21582.lemma_3_8_diagonal_counterexample_n_eq_two`
  - `Papers.arxiv_2407_21582.lemma_3_8_diagonal_counterexample_nonvacuous`
- **Simultaneous adapted-frame diagonalization including $A_{n-1}$** (`Papers/arxiv_2407_21582/SimultaneousSVD.lean`):
  - `Papers.arxiv_2407_21582.lemma_3_8_rclike`
  - `Papers.arxiv_2407_21582.lemma_3_8_complex_real`
  - `Papers.arxiv_2407_21582.lemma_3_8_projective_and_reduced_rclike`
  - `Papers.arxiv_2407_21582.lemma_3_8_quat`
- **Sharp standard-frame diagonal theorem** (`Papers/arxiv_2407_21582/PenultimateExtensions.lean`):
  - `Papers.arxiv_2407_21582.lemma_3_8_penultimate_isDiag_of_both_isDiag_rclike`

## Source & Attribution

- **Title**: *Non-linear classification of finite-dimensional simple $C^*$-algebras*
- **Author(s)**: Bojan Kuzma, Sushil Singla
- **Copyright**: Copyright © 2024 Bojan Kuzma, Sushil Singla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21582 (`arXiv:2407.21582v1`); arXiv math.OA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

Every theorem, proposition, lemma, corollary, example, and concluding remark in `arXiv:2407.21582` is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry` placeholders, and zero `native_decide` calls.

The paper classifies finite-dimensional simple unital real and complex $C^*$-algebras strictly from the isomorphism type of any of their three Birkhoff–James orthogonality digraphs ($\Gamma_0$, projective $\Gamma$, and twin-reduced $\hat{\Gamma}_0$). Two minor boundary-condition omissions in auxiliary lemmas of Section 3 ($n = 1$ in Lemma 3.7's closing left-symmetry sentence and $A_n = I_n$ in Lemma 3.8's standard-basis diagonal sentence) are documented with both explicit counterexamples and sharp repaired theorems in `README.md` (`## Formalization Notes`).

## Module Architecture

### Reusable Mathematical Foundations (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib/Analysis/CStarAlgebra/Real/Basic.lean` | Unital real $C^*$-algebras (`CStarAlgebra.RealCStarAlgebra`), real spectral positivity, Kaplansky's skew-adjoint invertibility (`1 + x^* x` invertible), and automatic isometry of real and finite-dimensional complex `⋆`-algebra equivalences |
| `PaperLib/Analysis/CStarAlgebra/Real/FiniteDimensional.lean` | Real Frobenius division-algebra classification (`ℝ`, `ℂ`, `ℍ[ℝ]`), corners, minimal star-projections, and the isometric Wedderburn–Artin theorem for simple finite-dimensional real $C^*$-algebras (`exists_isometric_starAlgEquiv_matrix_of_isSimpleRing`) |
| `PaperLib/Analysis/Matrix/QuaternionicNorm.lean` | Quaternionic `ℓ²` operator norm (`Matrix.Norms.QuatL2Operator`), complex `2n × 2n` symplectic embedding (`Matrix.toComplexBlockMatrix`), `CStarRing` & `RealCStarAlgebra` instances on `M_n(ℍ[ℝ])`, and quaternionic singular value decomposition |
| `PaperLib/Analysis/Normed/OrthoDigraph.lean` | Directed graphs (`Digraph`), Birkhoff–James orthogonality (`NormedSpace.IsBirkhoffOrthogonal`), the spatial (`Γ₀`), projective (`Γ`), and twin-reduced (`Γ̂₀`) ortho-digraphs, ortho-chains, symmetric vertices, and graphological orthogonality dimension (`Digraph.orthoDim`) |

### Paper Formalization (`Papers/arxiv_2407_21582/`)

| Module | Paper Coverage |
| :--- | :--- |
| `BhatiaSemrl.lean` | **Lemma 3.1** and **Proposition 3.2**: norm-attaining sets `M_0(A)`, subspace structure when `dim M_0(A) = n - 1` or `n`, and Bhatia–Šemrl characterization of Birkhoff–James orthogonality across `(M_n(ℝ), ℝ)`, `(M_n(ℂ), ℂ)`, `(M_n(ℂ), ℝ)`, and `(M_n(ℍ), ℝ)` |
| `OutNeighbors.lean` | **Lemma 3.3**, **Corollary 3.4**, and **Lemma 3.5**: out-neighborhood inclusion `A^⊥ ⊆ B^⊥`, twin equivalence `A^⊥ = B^⊥`, scalar-unitary characterizations (`M_0(A) = ⊤`), and strict dimension growth `dim M_0(A_i) < dim M_0(A_j)` along ortho-chains (giving upper bound `m ≤ n`) |
| `MaximalChains.lean` | **Corollary 3.6**: gap-filling ortho-chain extension and proof that every maximal ortho-chain in `Γ₀`, `Γ`, or `Γ̂₀` has finite cardinality `n` across all four matrix models |
| `UnitaryVertices.lean` | **Lemma 3.7**: 4-way `List.TFAE` characterizing scalar-unitary vertices as terminal vertices of maximal ortho-chains, out-neighborhood maximal vertices, and right-symmetric vertices across `Γ₀`, `Γ`, and `Γ̂₀` |
| `LeftSymmetricVertices.lean` | **Lemma 3.7** left-symmetry analysis (`main.tex:357`): counterexample at `n = 1` (including `M_1(ℍ)` of real dimension `4 > 1`) and sharp repaired non-existence theorem for `n ≥ 2` across `Γ₀`, `Γ`, and `Γ̂₀` |
| `SimultaneousSVD.lean` | **Lemma 3.8**: orthonormal flag construction and simultaneous unitary diagonalization of `(A_1, …, A_{n-2}, A_n)` together with adapted-frame diagonalization `U^* A_{n-1} V = β_{n-1} diag(1, …, 1, μ)` (`‖μ‖ < 1`) |
| `PenultimateExtensions.lean` | **Lemma 3.8** Part 2 `n = 2` counterexample and standard-frame repair, **Concluding Remark 4(A)** (`4 × 4` maximal chain without simultaneous SVD), penultimate extension cardinality `= 2` for `(M_n(ℝ), ℝ)`, and **Concluding Remark 4(B)** (infinite penultimate extensions for `(M_n(ℂ), ℂ)`) |
| `Classification.lean` | Isometric Wedderburn–Artin for simple finite-dimensional complex $C^*$-algebras, **Theorem 2.1**, **Example 2.2** (`M_1(ℝ)` vs. `M_1(ℂ)`), and **Corollary 2.3** (full `Γ₀`/`Γ`/`Γ̂₀`/isometric `⋆`-isomorphism equivalence and cross-field non-isomorphism) |
| `BlockDiagonalEmbedding.lean` | Isometric Wedderburn–Artin product decomposition `A ≃⋆ₐ[ℂ] ⊕_{j=1}^ℓ M_{n_j}(ℂ)` for arbitrary finite-dimensional complex $C^*$-algebras and isometric block-diagonal embedding into `M_N(ℂ)` (`N = ∑ j, n_j`) preserving strict out-neighborhood inclusions |
| `SemisimpleCharacterization.lean` | Maximal ortho-chain length `N = ∑ j, n_j`, explicit rank-`k` projection chain `P_1, …, P_N`, and **Concluding Remark 4(C)**: `A` is simple iff `orthoDim = (length of maximal chain)²` |

The umbrella file `Papers/arxiv_2407_21582.lean` re-exports all ten modules.

---

## Complete Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean 4 Declarations (`Papers.arxiv_2407_21582` / `PaperLib`) |
| :--- | :--- |
| Section 1: $B\perp_{BJ} A$, $\Gamma_0$, $\Gamma$, $\hat{\Gamma}_0$, $\dim \boldsymbol{\Gamma}$ (`main.tex:60-156`) | `NormedSpace.IsBirkhoffOrthogonal`, `NormedSpace.spatialOrthoDigraph`, `NormedSpace.projectiveOrthoDigraph`, `NormedSpace.reducedOrthoDigraph`, `Digraph.orthoDim`, `NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank`, `NormedSpace.finiteDimensional_orthoDim_projective_eq_finrank`, `NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank` |
| Section 1: Chains, maximal chains, left/right-symmetry (`main.tex:125-135`) | `Digraph.IsOrthoChain`, `Digraph.IsMaximalOrthoChain`, `Digraph.IsLeftSymmetricVertex`, `Digraph.IsRightSymmetricVertex` |
| Section 1: Simple real & complex $C^*$-algebra Wedderburn–Artin (`main.tex:100-112`) | `CStarAlgebra.RealCStarAlgebra.exists_isometric_starAlgEquiv_matrix_of_isSimpleRing`, `exists_isometric_starAlgEquiv_matrix_complex_of_isSimpleRing` |
| **Theorem 2.1** (`main.tex:184-196`) | `theorem_2_1_real`, `theorem_2_1_complex`, `theorem_2_1_four_branches_nonvacuous` |
| **Example 2.2** (`main.tex:199-206`) | `example_2_2_orthogonality_m1`, `example_2_2_spatial`, `example_2_2_projective`, `example_2_2_reduced` |
| **Corollary 2.3** (`main.tex:210-218`) | `corollary_2_3_real`, `corollary_2_3_complex`, `corollary_2_3_not_iso_real_complex` |
| **Lemma 3.1** (`main.tex:246-254`) | `lemma_3_1_rclike`, `lemma_3_1_quat`, `normAttainingSubmodule`, `quatNormAttainingSubmodule`, `quatNormAttainingRightSubmodule` |
| **Proposition 3.2** (`main.tex:262-265`) | `proposition_3_2_real`, `proposition_3_2_complex`, `proposition_3_2_complex_real`, `proposition_3_2_quat` |
| **Lemma 3.3** (`main.tex:284-286`) | `lemma_3_3_rclike_spatial`, `lemma_3_3_rclike_projective`, `lemma_3_3_rclike_reduced`, `lemma_3_3_complex_real_spatial`, `lemma_3_3_complex_real_projective`, `lemma_3_3_complex_real_reduced`, `lemma_3_3_quat_spatial`, `lemma_3_3_quat_projective`, `lemma_3_3_quat_reduced` |
| **Corollary 3.4** (`main.tex:319-321`) | `corollary_3_4_rclike_spatial`, `corollary_3_4_rclike_projective`, `corollary_3_4_rclike_reduced`, `corollary_3_4_complex_real_spatial`, `corollary_3_4_complex_real_projective`, `corollary_3_4_complex_real_reduced`, `corollary_3_4_quat_spatial`, `corollary_3_4_quat_projective`, `corollary_3_4_quat_reduced` |
| **Lemma 3.5** (`main.tex:327-329`) | `lemma_3_5_rclike`, `lemma_3_5_complex_real`, `lemma_3_5_quat` |
| **Corollary 3.6** (`main.tex:343-345`) | `corollary_3_6_rclike`, `corollary_3_6_complex_real`, `corollary_3_6_quat`, `exists_maximalOrthoChain_projective_and_reduced_rclike`, `exists_maximalOrthoChain_projective_and_reduced_complex_real`, `exists_maximalOrthoChain_projective_and_reduced_quat` |
| **Lemma 3.7** (`main.tex:350-357`) | `lemma_3_7_rclike_spatial`, `lemma_3_7_rclike_projective_and_reduced`, `lemma_3_7_complex_real_spatial`, `lemma_3_7_complex_real_projective_and_reduced`, `lemma_3_7_quat_spatial`, `lemma_3_7_quat_projective_and_reduced`; left-symmetry ($n = 1$ disproof & $n \ge 2$ repair): `lemma_3_7_leftSymmetric_counterexample_n_eq_one`, `lemma_3_7_no_loopless_leftSymmetric_rclike`, `lemma_3_7_no_loopless_leftSymmetric_complex_real`, `lemma_3_7_no_loopless_leftSymmetric_quat` |
| **Lemma 3.8** (`main.tex:406-409`) | `lemma_3_8_rclike`, `lemma_3_8_complex_real`, `lemma_3_8_projective_and_reduced_rclike`, `lemma_3_8_quat`; standard-basis diagonal disproof & repair: `lemma_3_8_diagonal_counterexample_n_eq_two`, `lemma_3_8_penultimate_isDiag_of_both_isDiag_rclike` |
| **Concluding Remark 4(A)** (`main.tex:447-449`) | `remark_4A_no_simultaneous_svd` |
| **Concluding Remark 4(B)** & penultimate extension invariant (`main.tex:440-441`, `450`) | `penultimate_extensions_real_ncard_eq_two`, `remark_4B_complex_infinite` |
| **Concluding Remark 4(C)** (`main.tex:458-460`) | `exists_isometric_starAlgEquiv_pi_matrix_complex`, `maximalOrthoChain_length_pi_matrix_complex`, `explicitBlockProjChain_isMaximalOrthoChain`, `remark_4C_simple_tfae`, `remark_4C_nonsimple_witness` |
