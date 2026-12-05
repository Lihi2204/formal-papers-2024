module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "A graph
   product and its Application", arXiv:2410.13388, https://arxiv.org/abs/2410.13388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import PaperLib.Analysis.EquiangularTightFrame.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Preliminaries, Graph Coronals, and the Joseph Graph Product

This module formalizes in Lean with standard axioms the algebraic preliminaries, matrix and graph
coronals, and the Joseph graph product $\mathcal{G}_1 \circledast \mathcal{G}_2$ studied in Bishal
Sonar and Ravi Srivastava, *A graph product and its Application* (`arXiv:2410.13388`).

Specifically, we establish:
1. **Schur-complement block determinants, Kronecker product identities, and the all-ones matrix**:
   two-sided Schur-complement determinant formulas for $2 \times 2$ block matrices (wrapping
   `Matrix.det_fromBlocks₁₁` and `Matrix.det_fromBlocks₂₂` with nonsingular matrix inverses),
   associativity, transpose, mixed-product, nonsingular inverse, and determinant formulas for
   Kronecker products, and algebraic identities for `SimpleGraph.allOnesMatrix` including
   characteristic polynomial and determinant reduction formulas for $M \otimes_k J_n$.
2. **Matrix and graph coronals**: pointwise scalar coronals `matrixCoronalAt`, rational-function
   coronals `matrixCoronal` and shifted coronals `matrixCoronalShift` over `RatFunc K`,
   invertibility of $X I_n - M$ over `RatFunc K` via monicity of the characteristic polynomial,
   the shift ring endomorphism `ratFuncShift`, the adjacency, Laplacian, and signless Laplacian
   graph coronals (`adjCoronal`, `lapCoronal`, `signlessLapCoronal`), rank-one contraction
   $J_n B J_n = (\sum_{i,j} B_{ij}) J_n$, and closed-form coronal formulas for constant-row-sum
   matrices including $\chi_{L_{\mathcal{G}}}(x) = n / x$ and regular graph coronals.
3. **The Joseph graph product `graphProd`**: canonical definition on
   `(V₁ × V₂) ⊕ (V₁ × V₂)`, decidability, isomorphism congruence, vertex count $2 n_1 n_2$,
   vertex degree formulas for general and regular factors, edge count
   $n_2^2 (n_1 + e_1) + n_1 e_2$, connectivity characterization, $2 \times 2$ Kronecker block
   decompositions of the adjacency, degree, Laplacian, and signless Laplacian matrices, the
   $n_2 = 1$ isomorphism to the Frucht--Harary corona `SimpleGraph.corona`, and the concrete
   non-isomorphic pair $K_2 \circledast K_3$ and $K_3 \circledast K_2$.

## Main declarations

- **Block determinants, Kronecker products, and all-ones matrices**:
  `Papers.arxiv_2410_13388.det_fromBlocks_of_isUnit_det₁₁`,
  `Papers.arxiv_2410_13388.det_fromBlocks_of_isUnit_det₂₂`,
  `Papers.arxiv_2410_13388.det_fromBlocks_schur`,
  `Papers.arxiv_2410_13388.kronecker_assoc_reindex`,
  `Papers.arxiv_2410_13388.transpose_kronecker`,
  `Papers.arxiv_2410_13388.kronecker_mul_kronecker`,
  `Papers.arxiv_2410_13388.kronecker_inv`,
  `Papers.arxiv_2410_13388.isUnit_kronecker_and_inv`,
  `Papers.arxiv_2410_13388.kronecker_det`,
  `Papers.arxiv_2410_13388.charpoly_allOnesMatrix`,
  `Papers.arxiv_2410_13388.charpoly_kronecker_allOnesMatrix`,
  `Papers.arxiv_2410_13388.det_smul_one_sub_kronecker_allOnesMatrix`,
  `Papers.arxiv_2410_13388.det_smul_one_add_kronecker_allOnesMatrix`.
- **Matrix and graph coronals**:
  `Papers.arxiv_2410_13388.matrixCoronalAt`, `Papers.arxiv_2410_13388.matrixCoronal`,
  `Papers.arxiv_2410_13388.matrixCoronalShift`, `Papers.arxiv_2410_13388.ratFuncShift`,
  `Papers.arxiv_2410_13388.det_X_smul_sub_map`,
  `Papers.arxiv_2410_13388.isUnit_det_X_smul_sub_map`,
  `Papers.arxiv_2410_13388.det_X_sub_smul_sub_map`,
  `Papers.arxiv_2410_13388.isUnit_det_X_sub_smul_sub_map`,
  `Papers.arxiv_2410_13388.matrixCoronalShift_eq_matrixCoronal_add_smul`,
  `Papers.arxiv_2410_13388.ratFuncShift_matrixCoronal`,
  `Papers.arxiv_2410_13388.matrixCoronalShift_eq_iff`,
  `Papers.arxiv_2410_13388.allOnesMatrix_mul_mul_allOnesMatrix`,
  `Papers.arxiv_2410_13388.kronecker_allOnesMatrix_mul_kronecker_mul`,
  `Papers.arxiv_2410_13388.adjCoronal`, `Papers.arxiv_2410_13388.lapCoronal`,
  `Papers.arxiv_2410_13388.signlessLapCoronal`,
  `Papers.arxiv_2410_13388.matrixCoronalAt_of_mulVec_one`,
  `Papers.arxiv_2410_13388.matrixCoronal_of_mulVec_one`,
  `Papers.arxiv_2410_13388.lapCoronal_eq`, `Papers.arxiv_2410_13388.lapCoronalShift_eq`,
  `Papers.arxiv_2410_13388.adjCoronal_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.signlessLapCoronal_of_isRegularOfDegree`.
- **Joseph graph product `graphProd` and concrete product graphs**:
  `Papers.arxiv_2410_13388.graphProd`, `Papers.arxiv_2410_13388.graphProdCongr`,
  `Papers.arxiv_2410_13388.card_graphProd`,
  `Papers.arxiv_2410_13388.degree_graphProd_inl`,
  `Papers.arxiv_2410_13388.degree_graphProd_inr`,
  `Papers.arxiv_2410_13388.card_edgeFinset_graphProd`,
  `Papers.arxiv_2410_13388.preconnected_graphProd_iff`,
  `Papers.arxiv_2410_13388.connected_graphProd_iff`,
  `Papers.arxiv_2410_13388.adjMatrix_graphProd`,
  `Papers.arxiv_2410_13388.degMatrix_graphProd`,
  `Papers.arxiv_2410_13388.lapMatrix_graphProd`,
  `Papers.arxiv_2410_13388.lapMatrix_graphProd_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.signlessLapMatrix_graphProd`,
  `Papers.arxiv_2410_13388.signlessLapMatrix_graphProd_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.graphProdUniqueIsoCorona`,
  `Papers.arxiv_2410_13388.fig1GraphA`, `Papers.arxiv_2410_13388.fig1GraphB`,
  `Papers.arxiv_2410_13388.fig1_counts_and_noniso`.

## Source correspondence

Corresponds to `main.tex` Sections 1--2 and 3.1:
- `\label{L2}` (Section 2, lines 73--81): `det_fromBlocks_of_isUnit_det₁₁`,
  `det_fromBlocks_of_isUnit_det₂₂`, `det_fromBlocks_schur` (wrapping `Matrix.det_fromBlocks₁₁`
  and `Matrix.det_fromBlocks₂₂`).
- Subsection 2.1 Kronecker product properties (lines 83--91): `kronecker_assoc_reindex`,
  `transpose_kronecker`, `kronecker_mul_kronecker`, `kronecker_inv`,
  `isUnit_kronecker_and_inv`, `kronecker_det`, together with `SimpleGraph.allOnesMatrix` and
  `charpoly_kronecker_allOnesMatrix`.
- `\label{Def2}` (Subsection 2.2, lines 93--99) and Laplacian coronal evaluation (line 238):
  `matrixCoronalAt`, `matrixCoronal`, `matrixCoronalShift`, `adjCoronal`, `lapCoronal`,
  `signlessLapCoronal`, `allOnesMatrix_mul_mul_allOnesMatrix`, `lapCoronal_eq`,
  `lapCoronalShift_eq`, `signlessLapCoronal_of_isRegularOfDegree`.
- `\label{Def1}` (Subsection 3.1, lines 103--124): `graphProd`, `graphProdCongr`,
  `card_graphProd`, `degree_graphProd_inl`, `degree_graphProd_inr`, `card_edgeFinset_graphProd`,
  `preconnected_graphProd_iff`, `connected_graphProd_iff`.
- `\label{F1}` (Subsection 3.1, lines 116--121): `fig1GraphA`, `fig1GraphB`,
  `fig1_counts_and_noniso`.
- Block matrix decompositions in `\label{Th3}` and `\label{Th4}` (lines 133--145, 196--208):
  `adjMatrix_graphProd`, `degMatrix_graphProd`, `degMatrix_graphProd_of_isRegularOfDegree`,
  `lapMatrix_graphProd`, `lapMatrix_graphProd_of_isRegularOfDegree`,
  `signlessLapMatrix_graphProd`, `signlessLapMatrix_graphProd_of_isRegularOfDegree`.
- `\label{C1}` structural isomorphism ($n_2 = 1$, lines 166--178, 211--216):
  `graphProdUniqueIsoCorona`, `charpoly_lapMatrix_graphProd_unique`,
  `charpoly_signlessLapMatrix_graphProd_unique`.

## Formalization Notes

None in Sections 1--2 and 3.1.
-/

public section

open scoped Finset Kronecker Matrix Polynomial

namespace Papers.arxiv_2410_13388

/-! ### 1. Schur-Complement Block Determinants, Kronecker Products, and the All-Ones Matrix -/

section BlockAndKronecker

variable {q₁ q₂ : Type*} [Fintype q₁] [Fintype q₂] [DecidableEq q₁] [DecidableEq q₂]

/-- Determinant of a $2 \times 2$ block matrix expanded around a nonsingular top-left block
$S_1$: $\det \begin{bmatrix} S_1 & S_2 \\ S_3 & S_4 \end{bmatrix} =
\det(S_1) \det(S_4 - S_3 S_1^{-1} S_2)$. -/
theorem det_fromBlocks_of_isUnit_det₁₁ {R : Type*} [CommRing R] (S₁ : Matrix q₁ q₁ R)
    (S₂ : Matrix q₁ q₂ R) (S₃ : Matrix q₂ q₁ R) (S₄ : Matrix q₂ q₂ R) (h₁ : IsUnit S₁.det) :
    (Matrix.fromBlocks S₁ S₂ S₃ S₄).det = S₁.det * (S₄ - S₃ * S₁⁻¹ * S₂).det := by
  let _ : Invertible S₁.det := h₁.invertible
  let _ : Invertible S₁ := S₁.invertibleOfDetInvertible
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Determinant of a $2 \times 2$ block matrix expanded around a nonsingular bottom-right block
$S_4$: $\det \begin{bmatrix} S_1 & S_2 \\ S_3 & S_4 \end{bmatrix} =
\det(S_4) \det(S_1 - S_2 S_4^{-1} S_3)$. -/
theorem det_fromBlocks_of_isUnit_det₂₂ {R : Type*} [CommRing R] (S₁ : Matrix q₁ q₁ R)
    (S₂ : Matrix q₁ q₂ R) (S₃ : Matrix q₂ q₁ R) (S₄ : Matrix q₂ q₂ R) (h₄ : IsUnit S₄.det) :
    (Matrix.fromBlocks S₁ S₂ S₃ S₄).det = S₄.det * (S₁ - S₂ * S₄⁻¹ * S₃).det := by
  let _ : Invertible S₄.det := h₄.invertible
  let _ : Invertible S₄ := S₄.invertibleOfDetInvertible
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- Two-sided Schur-complement block determinant identity when both diagonal blocks $S_1$ and $S_4$
are invertible matrices. -/
theorem det_fromBlocks_schur {R : Type*} [CommRing R] (S₁ : Matrix q₁ q₁ R)
    (S₂ : Matrix q₁ q₂ R) (S₃ : Matrix q₂ q₁ R) (S₄ : Matrix q₂ q₂ R)
    (h₁ : IsUnit S₁) (h₄ : IsUnit S₄) :
    (Matrix.fromBlocks S₁ S₂ S₃ S₄).det = S₁.det * (S₄ - S₃ * S₁⁻¹ * S₂).det ∧
      (Matrix.fromBlocks S₁ S₂ S₃ S₄).det = S₄.det * (S₁ - S₂ * S₄⁻¹ * S₃).det :=
  ⟨det_fromBlocks_of_isUnit_det₁₁ S₁ S₂ S₃ S₄ ((Matrix.isUnit_iff_isUnit_det S₁).mp h₁),
    det_fromBlocks_of_isUnit_det₂₂ S₁ S₂ S₃ S₄ ((Matrix.isUnit_iff_isUnit_det S₄).mp h₄)⟩

/-- Associativity of the Kronecker product up to canonical product reindexing
`Equiv.prodAssoc`. -/
theorem kronecker_assoc_reindex {l m n p q r R : Type*} [Semigroup R] (P : Matrix l m R)
    (Q : Matrix n p R) (S : Matrix q r R) :
    Matrix.reindex (Equiv.prodAssoc l n q) (Equiv.prodAssoc m p r) ((P ⊗ₖ Q) ⊗ₖ S) =
      P ⊗ₖ (Q ⊗ₖ S) :=
  Matrix.kronecker_assoc P Q S

/-- Transpose of a Kronecker product: $(P \otimes_k Q)^T = P^T \otimes_k Q^T$. -/
theorem transpose_kronecker {l m n p R : Type*} [Mul R] (P : Matrix l m R) (Q : Matrix n p R) :
    (P ⊗ₖ Q)ᵀ = Pᵀ ⊗ₖ Qᵀ :=
  (Matrix.kroneckerMap_transpose (· * ·) P Q).symm

/-- Mixed-product property of the Kronecker product:
$(P \otimes_k Q) (S_1 \otimes_k S_2) = (P S_1) \otimes_k (Q S_2)$. -/
theorem kronecker_mul_kronecker {l₁ m₁ n₁ l₂ m₂ n₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [CommSemiring R] (P : Matrix l₁ m₁ R) (Q : Matrix l₂ m₂ R) (S₁ : Matrix m₁ n₁ R)
    (S₂ : Matrix m₂ n₂ R) :
    (P ⊗ₖ Q) * (S₁ ⊗ₖ S₂) = (P * S₁) ⊗ₖ (Q * S₂) :=
  (Matrix.mul_kronecker_mul P S₁ Q S₂).symm

/-- Nonsingular inverse of a Kronecker product: $(P \otimes_k Q)^{-1} = P^{-1} \otimes_k Q^{-1}$. -/
theorem kronecker_inv {R : Type*} [CommRing R] (P : Matrix q₁ q₁ R) (Q : Matrix q₂ q₂ R) :
    (P ⊗ₖ Q)⁻¹ = P⁻¹ ⊗ₖ Q⁻¹ :=
  Matrix.inv_kronecker P Q

/-- Determinant of a Kronecker product of square matrices:
$\det(P \otimes_k Q) = (\det P)^{|q_2|} (\det Q)^{|q_1|}$. -/
theorem kronecker_det {R : Type*} [CommRing R] (P : Matrix q₁ q₁ R) (Q : Matrix q₂ q₂ R) :
    (P ⊗ₖ Q).det = P.det ^ Fintype.card q₂ * Q.det ^ Fintype.card q₁ :=
  Matrix.det_kronecker P Q

/-- When $P$ and $Q$ are nonsingular square matrices, $P \otimes_k Q$ is nonsingular and its
inverse equals $P^{-1} \otimes_k Q^{-1}$. -/
theorem isUnit_kronecker_and_inv {R : Type*} [CommRing R] {P : Matrix q₁ q₁ R}
    {Q : Matrix q₂ q₂ R} (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    IsUnit (P ⊗ₖ Q).det ∧ (P ⊗ₖ Q)⁻¹ = P⁻¹ ⊗ₖ Q⁻¹ := by
  refine ⟨?_, Matrix.inv_kronecker P Q⟩
  rw [Matrix.det_kronecker]
  exact (hP.pow _).mul (hQ.pow _)

end BlockAndKronecker

section AllOnesMatrix

/-- Mapping a `1`-preserving function across `SimpleGraph.allOnesMatrix` gives
`SimpleGraph.allOnesMatrix`. -/
@[simp]
theorem map_allOnesMatrix {n R S : Type*} [One R] [One S] (f : R → S) (hf : f 1 = 1) :
    (SimpleGraph.allOnesMatrix n R).map f = SimpleGraph.allOnesMatrix n S := by
  ext
  simp [hf]

/-- `SimpleGraph.allOnesMatrix n R` equals the rank-one outer product `Matrix.vecMulVec 1 1`. -/
theorem allOnesMatrix_eq_vecMulVec (n R : Type*) [MulOneClass R] :
    SimpleGraph.allOnesMatrix n R = Matrix.vecMulVec (1 : n → R) (1 : n → R) := by
  ext
  simp [Matrix.vecMulVec_apply]

/-- Rank-one contraction identity: for any $n \times n$ matrix $B$,
$J_n B J_n = (\sum_{i, j} B_{i j}) \cdot J_n$. -/
theorem allOnesMatrix_mul_mul_allOnesMatrix {n R : Type*} [Fintype n] [Semiring R]
    (B : Matrix n n R) :
    SimpleGraph.allOnesMatrix n R * B * SimpleGraph.allOnesMatrix n R =
      (∑ i : n, ∑ j : n, B i j) • SimpleGraph.allOnesMatrix n R := by
  ext i j
  simp only [Matrix.mul_apply, SimpleGraph.allOnesMatrix_apply, one_mul, mul_one,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]

/-- Kronecker-lifted rank-one contraction identity:
$(I_m \otimes_k J_n) (I_m \otimes_k B) (I_m \otimes_k J_n) =
I_m \otimes_k \big((\sum_{i, j} B_{i j}) \cdot J_n\big)$. -/
theorem kronecker_allOnesMatrix_mul_kronecker_mul {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [CommSemiring R] (B : Matrix n n R) :
    ((1 : Matrix m m R) ⊗ₖ SimpleGraph.allOnesMatrix n R) * ((1 : Matrix m m R) ⊗ₖ B) *
        ((1 : Matrix m m R) ⊗ₖ SimpleGraph.allOnesMatrix n R) =
      (1 : Matrix m m R) ⊗ₖ ((∑ i : n, ∑ j : n, B i j) • SimpleGraph.allOnesMatrix n R) := by
  rw [kronecker_mul_kronecker, kronecker_mul_kronecker, mul_one, mul_one,
    allOnesMatrix_mul_mul_allOnesMatrix]

/-- Characteristic polynomial of $M \otimes_k J_{n_2}$ over any commutative ring $R$ for nonempty
`n₂`: $\mathrm{charpoly}(M \otimes_k J_{n_2}) = X^{|n_1|(|n_2| - 1)} \cdot
\mathrm{charpoly}(|n_2| \cdot M)$. -/
theorem charpoly_kronecker_allOnesMatrix {n₁ : Type*} (n₂ : Type*) {R : Type*} [CommRing R]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    (M : Matrix n₁ n₁ R) :
    (M ⊗ₖ SimpleGraph.allOnesMatrix n₂ R).charpoly =
      Polynomial.X ^ (Fintype.card n₁ * (Fintype.card n₂ - 1)) *
        ((Fintype.card n₂ : R) • M).charpoly := by
  let colOnes : Matrix n₂ Unit R := Matrix.allOnesMatrix n₂ Unit
  let rowOnes : Matrix Unit n₂ R := Matrix.allOnesMatrix Unit n₂
  have hcol_row : colOnes * rowOnes = SimpleGraph.allOnesMatrix n₂ R := by
    ext i j
    simp [colOnes, rowOnes, Matrix.mul_apply]
  have hrow_col : rowOnes * colOnes = (Fintype.card n₂ : R) • (1 : Matrix Unit Unit R) := by
    ext ⟨⟩ ⟨⟩
    simp [colOnes, rowOnes, Matrix.mul_apply]
  have hfac₁ :
      (M ⊗ₖ colOnes) * ((1 : Matrix n₁ n₁ R) ⊗ₖ rowOnes) =
        M ⊗ₖ SimpleGraph.allOnesMatrix n₂ R := by
    rw [kronecker_mul_kronecker, mul_one, hcol_row]
  have hfac₂ :
      ((1 : Matrix n₁ n₁ R) ⊗ₖ rowOnes) * (M ⊗ₖ colOnes) =
        (Fintype.card n₂ : R) • (M ⊗ₖ (1 : Matrix Unit Unit R)) := by
    rw [kronecker_mul_kronecker, one_mul, hrow_col, Matrix.kronecker_smul]
  have hreind :
      Matrix.reindex (Equiv.prodPUnit n₁) (Equiv.prodPUnit n₁)
          ((Fintype.card n₂ : R) • (M ⊗ₖ (1 : Matrix Unit Unit R))) =
        (Fintype.card n₂ : R) • M := by
    ext i j
    simp
  have hle : Fintype.card (n₁ × Unit) ≤ Fintype.card (n₁ × n₂) := by
    simp only [Fintype.card_prod, Fintype.card_unit, mul_one]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hsub :
      Fintype.card (n₁ × n₂) - Fintype.card (n₁ × Unit) =
        Fintype.card n₁ * (Fintype.card n₂ - 1) := by
    simp only [Fintype.card_prod, Fintype.card_unit, mul_one, Nat.mul_sub_one]
  rw [← hfac₁, Matrix.charpoly_mul_comm_of_le _ _ hle, hsub, hfac₂,
    ← Matrix.charpoly_reindex (Equiv.prodPUnit n₁), hreind]

/-- Characteristic polynomial of `SimpleGraph.allOnesMatrix n R` on a nonempty finite index type
`n`: $\mathrm{charpoly}(J_n) = X^{|n| - 1} (X - |n|)$. -/
theorem charpoly_allOnesMatrix {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Nonempty n] :
    (SimpleGraph.allOnesMatrix n R).charpoly =
      Polynomial.X ^ (Fintype.card n - 1) *
        (Polynomial.X - Polynomial.C (Fintype.card n : R)) := by
  have hreind :
      Matrix.reindex (Equiv.punitProd n) (Equiv.punitProd n)
          ((1 : Matrix Unit Unit R) ⊗ₖ SimpleGraph.allOnesMatrix n R) =
        SimpleGraph.allOnesMatrix n R := by
    ext i j
    simp
  rw [← hreind, Matrix.charpoly_reindex, charpoly_kronecker_allOnesMatrix n]
  simp [Matrix.charpoly]

/-- Determinant reduction for $s I_{n_1 \times n_2} - M \otimes_k J_{n_2}$ over any commutative
ring $R$ when `n₂` is nonempty:
$\det(s I - M \otimes_k J_{n_2}) = s^{|n_1|(|n_2| - 1)} \det(s I - |n_2| \cdot M)$. -/
theorem det_smul_one_sub_kronecker_allOnesMatrix {n₁ : Type*} (n₂ : Type*) {R : Type*}
    [CommRing R] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    (M : Matrix n₁ n₁ R) (s : R) :
    (s • (1 : Matrix (n₁ × n₂) (n₁ × n₂) R) - M ⊗ₖ SimpleGraph.allOnesMatrix n₂ R).det =
      s ^ (Fintype.card n₁ * (Fintype.card n₂ - 1)) *
        (s • (1 : Matrix n₁ n₁ R) - (Fintype.card n₂ : R) • M).det := by
  have hdiag₁ :
      (Matrix.diagonal fun _ : n₁ × n₂ ↦ s) =
        s • (1 : Matrix (n₁ × n₂) (n₁ × n₂) R) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdiag₂ :
      (Matrix.diagonal fun _ : n₁ ↦ s) = s • (1 : Matrix n₁ n₁ R) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h := congrArg (Polynomial.eval s) (charpoly_kronecker_allOnesMatrix n₂ M)
  simpa [Matrix.eval_charpoly, Matrix.scalar_apply, hdiag₁, hdiag₂] using h

/-- Determinant reduction for $s I_{n_1 \times n_2} + M \otimes_k J_{n_2}$ over any commutative
ring $R$ when `n₂` is nonempty:
$\det(s I + M \otimes_k J_{n_2}) = s^{|n_1|(|n_2| - 1)} \det(s I + |n_2| \cdot M)$. -/
theorem det_smul_one_add_kronecker_allOnesMatrix {n₁ : Type*} (n₂ : Type*) {R : Type*}
    [CommRing R] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    (M : Matrix n₁ n₁ R) (s : R) :
    (s • (1 : Matrix (n₁ × n₂) (n₁ × n₂) R) + M ⊗ₖ SimpleGraph.allOnesMatrix n₂ R).det =
      s ^ (Fintype.card n₁ * (Fintype.card n₂ - 1)) *
        (s • (1 : Matrix n₁ n₁ R) + (Fintype.card n₂ : R) • M).det := by
  have hneg : (-M) ⊗ₖ SimpleGraph.allOnesMatrix n₂ R = -(M ⊗ₖ SimpleGraph.allOnesMatrix n₂ R) := by
    ext
    simp
  have h := det_smul_one_sub_kronecker_allOnesMatrix n₂ (-M) s
  simpa [hneg, sub_neg_eq_add] using h

end AllOnesMatrix

/-! ### 2. Matrix and Graph Coronals -/

section Coronals

/-- The scalar matrix coronal $\chi_M(x) = \sum_{i, j} ((x I_n - M)^{-1})_{i j}$ evaluated at a
point $x \in R$. -/
@[expose]
noncomputable def matrixCoronalAt {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (x : R) : R :=
  ∑ i : n, ∑ j : n, (x • (1 : Matrix n n R) - M)⁻¹ i j

/-- Definitional unfolding of `matrixCoronalAt`. -/
theorem matrixCoronalAt_def {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (x : R) :
    matrixCoronalAt M x = ∑ i : n, ∑ j : n, (x • (1 : Matrix n n R) - M)⁻¹ i j :=
  rfl

/-- Quadratic-form representation $\chi_M(x) = \mathbf{1}_n^T (x I_n - M)^{-1} \mathbf{1}_n$. -/
theorem matrixCoronalAt_eq_dotProduct {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (x : R) :
    matrixCoronalAt M x =
      (1 : n → R) ⬝ᵥ ((x • (1 : Matrix n n R) - M)⁻¹ *ᵥ (1 : n → R)) := by
  simp [matrixCoronalAt_def, dotProduct, Matrix.mulVec]

/-- Rank-one resolvent contraction:
$J_n (x I_n - M)^{-1} J_n = \chi_M(x) \cdot J_n$. -/
theorem allOnesMatrix_mul_inv_sub_mul_allOnesMatrix {n R : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (x : R) :
    SimpleGraph.allOnesMatrix n R * (x • (1 : Matrix n n R) - M)⁻¹ *
        SimpleGraph.allOnesMatrix n R =
      matrixCoronalAt M x • SimpleGraph.allOnesMatrix n R :=
  allOnesMatrix_mul_mul_allOnesMatrix _

/-- Over `RatFunc K`, the determinant of $X I_n - M$ equals the image of `M.charpoly` under
`algebraMap K[X] (RatFunc K)`. -/
theorem det_X_smul_sub_map {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix n n (RatFunc K)) -
        M.map (algebraMap K (RatFunc K))).det =
      algebraMap K[X] (RatFunc K) M.charpoly := by
  rw [Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix]
  · simp [Matrix.charmatrix, hij]

/-- Over a field `K`, $X I_n - M$ is always nonsingular in `Matrix n n (RatFunc K)` because
`M.charpoly` is monic and hence nonzero. -/
theorem isUnit_det_X_smul_sub_map {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) :
    IsUnit
      ((RatFunc.X : RatFunc K) • (1 : Matrix n n (RatFunc K)) -
        M.map (algebraMap K (RatFunc K))).det := by
  rw [det_X_smul_sub_map]
  exact IsUnit.mk0 _ (RatFunc.algebraMap_ne_zero M.charpoly_monic.ne_zero)

/-- Characteristic polynomial of a scalar-shifted matrix $M + c I_n$:
$\mathrm{charpoly}(M + c I_n) = (\mathrm{charpoly}\,M)(X - c)$. -/
theorem charpoly_add_smul_one {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (c : R) :
    (M + c • (1 : Matrix n n R)).charpoly =
      M.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  let φ : R[X] →+* R[X] := (Polynomial.aeval (Polynomial.X - Polynomial.C c : R[X])).toRingHom
  rw [Polynomial.comp_eq_aeval]
  change (M + c • (1 : Matrix n n R)).charpoly = φ M.charpoly
  rw [Matrix.charpoly, Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [φ, Matrix.charmatrix]
    ring
  · simp [φ, Matrix.charmatrix, hij]

/-- Over `RatFunc K`, the determinant of $(X - c) I_n - M$ equals the image of
`M.charpoly.comp (X - C c)` under `algebraMap K[X] (RatFunc K)`. -/
theorem det_X_sub_smul_sub_map {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (c : K) :
    (((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c) •
          (1 : Matrix n n (RatFunc K)) -
        M.map (algebraMap K (RatFunc K))).det =
      algebraMap K[X] (RatFunc K) (M.charpoly.comp (Polynomial.X - Polynomial.C c)) := by
  have hmat :
      ((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c) •
          (1 : Matrix n n (RatFunc K)) -
        M.map (algebraMap K (RatFunc K)) =
      (RatFunc.X : RatFunc K) • (1 : Matrix n n (RatFunc K)) -
        (M + c • (1 : Matrix n n K)).map (algebraMap K (RatFunc K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply, Matrix.add_apply, map_add]
      ring
    · simp [hij]
  rw [hmat, det_X_smul_sub_map, charpoly_add_smul_one]

/-- Over a field `K`, $(X - c) I_n - M$ is always nonsingular in `Matrix n n (RatFunc K)`. -/
theorem isUnit_det_X_sub_smul_sub_map {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (c : K) :
    IsUnit
      (((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c) •
            (1 : Matrix n n (RatFunc K)) -
          M.map (algebraMap K (RatFunc K))).det := by
  rw [det_X_sub_smul_sub_map, ← charpoly_add_smul_one]
  exact IsUnit.mk0 _
    (RatFunc.algebraMap_ne_zero (M + c • (1 : Matrix n n K)).charpoly_monic.ne_zero)

/-- For any $c \in K$, the linear factor $X - c$ is nonzero in `RatFunc K`. -/
theorem ratFunc_X_sub_C_ne_zero {K : Type*} [Field K] (c : K) :
    (RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c ≠ 0 := by
  have h :
      (RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c =
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C c) := by
    simp
  rw [h]
  exact RatFunc.algebraMap_ne_zero (Polynomial.monic_X_sub_C c).ne_zero

/-- The rational-function coronal $\chi_M(X) \in \mathrm{RatFunc}\,K$ of a square matrix $M$ over a
field $K$, defined as the sum of all entries of $(X I_n - M)^{-1}$. -/
@[expose]
noncomputable def matrixCoronal {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) : RatFunc K :=
  matrixCoronalAt (M.map (algebraMap K (RatFunc K))) RatFunc.X

/-- Definitional unfolding of `matrixCoronal`. -/
theorem matrixCoronal_def {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) :
    matrixCoronal M = matrixCoronalAt (M.map (algebraMap K (RatFunc K))) RatFunc.X :=
  rfl

/-- The shifted rational-function coronal $\chi_M(X - c) \in \mathrm{RatFunc}\,K$ of $M$. -/
@[expose]
noncomputable def matrixCoronalShift {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (c : K) : RatFunc K :=
  matrixCoronalAt (M.map (algebraMap K (RatFunc K)))
    ((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c)

/-- Definitional unfolding of `matrixCoronalShift`. -/
theorem matrixCoronalShift_def {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (c : K) :
    matrixCoronalShift M c =
      matrixCoronalAt (M.map (algebraMap K (RatFunc K)))
        ((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c) :=
  rfl

/-- Shifting by $0$ recovers `matrixCoronal`. -/
@[simp]
theorem matrixCoronalShift_zero {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) :
    matrixCoronalShift M 0 = matrixCoronal M := by
  simp [matrixCoronalShift_def, matrixCoronal_def]

/-- Matrix-shift identity for the coronal: $\chi_M(X - c) = \chi_{M + c I_n}(X)$. -/
theorem matrixCoronalShift_eq_matrixCoronal_add_smul {n K : Type*} [Field K] [Fintype n]
    [DecidableEq n] (M : Matrix n n K) (c : K) :
    matrixCoronalShift M c = matrixCoronal (M + c • (1 : Matrix n n K)) := by
  rw [matrixCoronalShift_def, matrixCoronal_def, matrixCoronalAt_def, matrixCoronalAt_def]
  have hmat :
      ((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c) •
          (1 : Matrix n n (RatFunc K)) -
        M.map (algebraMap K (RatFunc K)) =
      (RatFunc.X : RatFunc K) • (1 : Matrix n n (RatFunc K)) -
        (M + c • (1 : Matrix n n K)).map (algebraMap K (RatFunc K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply, Matrix.add_apply, map_add]
      ring
    · simp [hij]
  rw [hmat]

private lemma aeval_X_sub_C_ne_zero {K : Type*} [Field K] (c : K) {p : K[X]} (hp : p ≠ 0) :
    Polynomial.aeval (Polynomial.X - Polynomial.C c : K[X]) p ≠ 0 := by
  intro h
  apply hp
  have hcomp :
      (p.comp (Polynomial.X - Polynomial.C c)).comp (Polynomial.X + Polynomial.C c) = p := by
    rw [Polynomial.comp_assoc]
    simp
  have hp0 : p.comp (Polynomial.X - Polynomial.C c) = 0 := by
    rwa [Polynomial.comp_eq_aeval]
  rw [← hcomp, hp0, Polynomial.zero_comp]

/-- The $K$-fixing ring endomorphism of `RatFunc K` substituting $X \mapsto X - c$. -/
noncomputable def ratFuncShift {K : Type*} [Field K] (c : K) : RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom
    ((algebraMap K[X] (RatFunc K)).comp
      (Polynomial.aeval (Polynomial.X - Polynomial.C c : K[X])).toRingHom)
    (by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.coe_comp,
        Function.comp_apply]
      exact RatFunc.algebraMap_ne_zero
        (aeval_X_sub_C_ne_zero c (mem_nonZeroDivisors_iff_ne_zero.mp hp)))

/-- `ratFuncShift c` fixes constants `RatFunc.C a`. -/
@[simp]
theorem ratFuncShift_C {K : Type*} [Field K] (c a : K) :
    ratFuncShift c (RatFunc.C a) = RatFunc.C a := by
  rw [ratFuncShift, RatFunc.liftRingHom_C]
  simp

/-- `ratFuncShift c` fixes `algebraMap K (RatFunc K) a`. -/
theorem ratFuncShift_algebraMap {K : Type*} [Field K] (c a : K) :
    ratFuncShift c (algebraMap K (RatFunc K) a) = algebraMap K (RatFunc K) a :=
  ratFuncShift_C c a

/-- `ratFuncShift c` sends `RatFunc.X` to `RatFunc.X - algebraMap K (RatFunc K) c`. -/
@[simp]
theorem ratFuncShift_X {K : Type*} [Field K] (c : K) :
    ratFuncShift c (RatFunc.X : RatFunc K) =
      (RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c := by
  rw [ratFuncShift, RatFunc.liftRingHom_X]
  simp

/-- `ratFuncShift c` commutes with polynomial composition $p(X) \mapsto p(X - c)$ inside
`RatFunc K`. -/
theorem ratFuncShift_algebraMap_poly {K : Type*} [Field K] (c : K) (p : K[X]) :
    ratFuncShift c (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (Polynomial.X - Polynomial.C c)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.add_comp, hp, hq]
  | monomial k a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

private lemma ringHom_map_nonsing_inv {n F E : Type*} [Field F] [Field E] [Fintype n]
    [DecidableEq n] (φ : F →+* E) (A : Matrix n n F) (hA : IsUnit A.det) :
    (A.map φ)⁻¹ = A⁻¹.map φ := by
  apply Matrix.inv_eq_right_inv
  have hmul : (A * A⁻¹).map φ = (1 : Matrix n n E) := by
    rw [Matrix.mul_nonsing_inv A hA]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simpa [Matrix.map_mul] using hmul

/-- Applying `ratFuncShift c` to `matrixCoronal M` yields `matrixCoronalShift M c`. -/
theorem ratFuncShift_matrixCoronal {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (c : K) :
    ratFuncShift c (matrixCoronal M) = matrixCoronalShift M c := by
  rw [matrixCoronal_def, matrixCoronalShift_def, matrixCoronalAt_def, matrixCoronalAt_def]
  simp only [map_sum]
  have hmap :
      ((RatFunc.X : RatFunc K) • (1 : Matrix n n (RatFunc K)) -
          M.map (algebraMap K (RatFunc K))).map (ratFuncShift c) =
        ((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c) •
            (1 : Matrix n n (RatFunc K)) -
          M.map (algebraMap K (RatFunc K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hinv :=
    ringHom_map_nonsing_inv (ratFuncShift c)
      ((RatFunc.X : RatFunc K) • (1 : Matrix n n (RatFunc K)) -
        M.map (algebraMap K (RatFunc K)))
      (isUnit_det_X_smul_sub_map M)
  rw [hmap] at hinv
  rw [hinv]
  rfl

/-- Two matrices have equal shifted coronals $\chi_{M_1}(X - c) = \chi_{M_2}(X - c)$ if and only if
they have equal coronals $\chi_{M_1}(X) = \chi_{M_2}(X)$. -/
theorem matrixCoronalShift_eq_iff {n₁ n₂ K : Type*} [Field K] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (M₁ : Matrix n₁ n₁ K) (M₂ : Matrix n₂ n₂ K) (c : K) :
    matrixCoronalShift M₁ c = matrixCoronalShift M₂ c ↔
      matrixCoronal M₁ = matrixCoronal M₂ := by
  rw [← ratFuncShift_matrixCoronal M₁ c, ← ratFuncShift_matrixCoronal M₂ c]
  exact (ratFuncShift c).injective.eq_iff

/-- Adjacency coronal $\chi_{\mathcal{G}}(X) \in \mathrm{RatFunc}\,\mathbb{R}$ of a finite simple
graph $\mathcal{G}$. -/
@[expose]
noncomputable def adjCoronal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : RatFunc ℝ :=
  matrixCoronal (G.adjMatrix ℝ)

/-- Definitional unfolding of `adjCoronal`. -/
theorem adjCoronal_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    adjCoronal G = matrixCoronal (G.adjMatrix ℝ) :=
  rfl

/-- Laplacian coronal $\chi_{L_{\mathcal{G}}}(X) \in \mathrm{RatFunc}\,\mathbb{R}$ of a finite
simple graph $\mathcal{G}$. -/
@[expose]
noncomputable def lapCoronal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : RatFunc ℝ :=
  matrixCoronal (G.lapMatrix ℝ)

/-- Definitional unfolding of `lapCoronal`. -/
theorem lapCoronal_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    lapCoronal G = matrixCoronal (G.lapMatrix ℝ) :=
  rfl

/-- Signless Laplacian coronal $\chi_{Q_{\mathcal{G}}}(X) \in \mathrm{RatFunc}\,\mathbb{R}$ of a
finite simple graph $\mathcal{G}$. -/
@[expose]
noncomputable def signlessLapCoronal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : RatFunc ℝ :=
  matrixCoronal (G.signlessLapMatrix ℝ)

/-- Definitional unfolding of `signlessLapCoronal`. -/
theorem signlessLapCoronal_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    signlessLapCoronal G = matrixCoronal (G.signlessLapMatrix ℝ) :=
  rfl

/-- When $n$ is nonempty, $M \mathbf{1}_n = c \mathbf{1}_n$, and $x I_n - M$ is nonsingular over a
field $K$, the scalar $x - c$ is nonzero. -/
theorem sub_ne_zero_of_mulVec_one_of_isUnit_det {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n K} {x c : K} (hrow : M *ᵥ (1 : n → K) = c • (1 : n → K))
    (hdet : IsUnit (x • (1 : Matrix n n K) - M).det) : x - c ≠ 0 := by
  intro hsub
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hmul : (x • (1 : Matrix n n K) - M) *ᵥ (1 : n → K) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hrow, ← sub_smul, hsub,
      zero_smul]
  have hone : (1 : n → K) = 0 := by
    calc
      (1 : n → K) = ((x • (1 : Matrix n n K) - M)⁻¹ * (x • (1 : Matrix n n K) - M)) *ᵥ 1 := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (x • (1 : Matrix n n K) - M)⁻¹ *ᵥ ((x • (1 : Matrix n n K) - M) *ᵥ 1) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact one_ne_zero (congrFun hone i₀)

/-- Pointwise coronal of a constant-row-sum matrix: if $M \mathbf{1}_n = c \mathbf{1}_n$ and
$x I_n - M$ is nonsingular over a field $K$, then $\chi_M(x) = |n| / (x - c)$. -/
theorem matrixCoronalAt_of_mulVec_one {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    {M : Matrix n n K} {x c : K} (hrow : M *ᵥ (1 : n → K) = c • (1 : n → K))
    (hdet : IsUnit (x • (1 : Matrix n n K) - M).det) :
    matrixCoronalAt M x = (Fintype.card n : K) / (x - c) := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · simp [matrixCoronalAt_def]
  · have hxc : x - c ≠ 0 := sub_ne_zero_of_mulVec_one_of_isUnit_det hrow hdet
    have hmul : (x • (1 : Matrix n n K) - M) *ᵥ (1 : n → K) = (x - c) • (1 : n → K) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hrow, ← sub_smul]
    have hinv_vec :
        (x • (1 : Matrix n n K) - M)⁻¹ *ᵥ (1 : n → K) = (x - c)⁻¹ • (1 : n → K) := by
      have h1 : (1 : n → K) = (x - c) • ((x • (1 : Matrix n n K) - M)⁻¹ *ᵥ (1 : n → K)) := by
        calc
          (1 : n → K) =
              ((x • (1 : Matrix n n K) - M)⁻¹ * (x • (1 : Matrix n n K) - M)) *ᵥ 1 := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
          _ = (x • (1 : Matrix n n K) - M)⁻¹ *ᵥ ((x • (1 : Matrix n n K) - M) *ᵥ 1) :=
            (Matrix.mulVec_mulVec _ _ _).symm
          _ = (x - c) • ((x • (1 : Matrix n n K) - M)⁻¹ *ᵥ (1 : n → K)) := by
            rw [hmul, Matrix.mulVec_smul]
      calc
        (x • (1 : Matrix n n K) - M)⁻¹ *ᵥ (1 : n → K) =
            (x - c)⁻¹ • (x - c) • ((x • (1 : Matrix n n K) - M)⁻¹ *ᵥ (1 : n → K)) := by
          rw [inv_smul_smul₀ hxc]
        _ = (x - c)⁻¹ • (1 : n → K) := by rw [← h1]
    rw [matrixCoronalAt_eq_dotProduct, hinv_vec, dotProduct_smul]
    simp [div_eq_mul_inv, mul_comm]

/-- Rational-function coronal of a constant-row-sum matrix: if $M \mathbf{1}_n = c \mathbf{1}_n$,
then $\chi_M(X) = |n| / (X - c)$ in `RatFunc K`. -/
theorem matrixCoronal_of_mulVec_one {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    {M : Matrix n n K} {c : K} (hrow : M *ᵥ (1 : n → K) = c • (1 : n → K)) :
    matrixCoronal M =
      (Fintype.card n : RatFunc K) / ((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) c) := by
  have hrow_map :
      M.map (algebraMap K (RatFunc K)) *ᵥ (1 : n → RatFunc K) =
        algebraMap K (RatFunc K) c • (1 : n → RatFunc K) := by
    ext i
    have hi := congrFun hrow i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    simpa [map_sum] using congrArg (algebraMap K (RatFunc K)) hi
  exact matrixCoronalAt_of_mulVec_one hrow_map (isUnit_det_X_smul_sub_map M)

/-- Shifted rational-function coronal of a constant-row-sum matrix: if
$M \mathbf{1}_n = c \mathbf{1}_n$, then $\chi_M(X - d) = |n| / (X - d - c)$ in `RatFunc K`. -/
theorem matrixCoronalShift_of_mulVec_one {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    {M : Matrix n n K} {c : K} (hrow : M *ᵥ (1 : n → K) = c • (1 : n → K)) (d : K) :
    matrixCoronalShift M d =
      (Fintype.card n : RatFunc K) /
        ((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) d -
          algebraMap K (RatFunc K) c) := by
  rw [← ratFuncShift_matrixCoronal, matrixCoronal_of_mulVec_one hrow, map_div₀, map_natCast,
    map_sub, ratFuncShift_X, ratFuncShift_algebraMap]

/-- For every finite simple graph $\mathcal{G}$, the Laplacian coronal equals
$\chi_{L_{\mathcal{G}}}(X) = |V| / X$ because every row of $L_{\mathcal{G}}$ sums to $0$. -/
theorem lapCoronal_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    lapCoronal G = (Fintype.card V : RatFunc ℝ) / RatFunc.X := by
  have hrow : G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = (0 : ℝ) • (1 : V → ℝ) := by
    simp [G.lapMatrix_mulVec_one_eq_zero ℝ]
  simpa [lapCoronal_def] using matrixCoronal_of_mulVec_one hrow

/-- Shifted Laplacian coronal of any finite simple graph $\mathcal{G}$:
$\chi_{L_{\mathcal{G}}}(X - c) = |V| / (X - c)$. -/
theorem lapCoronalShift_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    matrixCoronalShift (G.lapMatrix ℝ) c =
      (Fintype.card V : RatFunc ℝ) /
        ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) c) := by
  have hrow : G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = (0 : ℝ) • (1 : V → ℝ) := by
    simp [G.lapMatrix_mulVec_one_eq_zero ℝ]
  simpa using matrixCoronalShift_of_mulVec_one hrow c

/-- Pointwise Laplacian coronal of any finite simple graph $\mathcal{G}$ when
$x I - L_{\mathcal{G}}$ is nonsingular: $\chi_{L_{\mathcal{G}}}(x) = |V| / x$. -/
theorem lapCoronalAt_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : ℝ}
    (hdet : IsUnit (x • (1 : Matrix V V ℝ) - G.lapMatrix ℝ).det) :
    matrixCoronalAt (G.lapMatrix ℝ) x = (Fintype.card V : ℝ) / x := by
  have hrow : G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = (0 : ℝ) • (1 : V → ℝ) := by
    simp [G.lapMatrix_mulVec_one_eq_zero ℝ]
  simpa using matrixCoronalAt_of_mulVec_one hrow hdet

/-- Adjacency coronal of an $r$-regular finite simple graph $\mathcal{G}$:
$\chi_{\mathcal{G}}(X) = |V| / (X - r)$. -/
theorem adjCoronal_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    adjCoronal G =
      (Fintype.card V : RatFunc ℝ) / ((RatFunc.X : RatFunc ℝ) - (r : RatFunc ℝ)) := by
  have hrow : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (r : ℝ) • (1 : V → ℝ) := by
    ext v
    simp [hG.degree_eq v]
  simpa [adjCoronal_def] using matrixCoronal_of_mulVec_one hrow

/-- Signless Laplacian coronal of an $r$-regular finite simple graph $\mathcal{G}$:
$\chi_{Q_{\mathcal{G}}}(X) = |V| / (X - 2 r)$. -/
theorem signlessLapCoronal_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    signlessLapCoronal G =
      (Fintype.card V : RatFunc ℝ) / ((RatFunc.X : RatFunc ℝ) - (2 * (r : RatFunc ℝ))) := by
  have hrow : G.signlessLapMatrix ℝ *ᵥ (1 : V → ℝ) = (2 * (r : ℝ)) • (1 : V → ℝ) :=
    hG.signlessLapMatrix_mulVec_one ℝ
  have hcor := matrixCoronal_of_mulVec_one hrow
  simpa [signlessLapCoronal_def, map_ofNat] using hcor

/-- Shifted signless Laplacian coronal of an $r$-regular finite simple graph $\mathcal{G}$:
$\chi_{Q_{\mathcal{G}}}(X - c) = |V| / (X - c - 2 r)$. -/
theorem signlessLapCoronalShift_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (c : ℝ) :
    matrixCoronalShift (G.signlessLapMatrix ℝ) c =
      (Fintype.card V : RatFunc ℝ) /
        ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) c - (2 * (r : RatFunc ℝ))) := by
  have hrow : G.signlessLapMatrix ℝ *ᵥ (1 : V → ℝ) = (2 * (r : ℝ)) • (1 : V → ℝ) :=
    hG.signlessLapMatrix_mulVec_one ℝ
  have hcor := matrixCoronalShift_of_mulVec_one hrow c
  simpa [map_ofNat] using hcor

end Coronals

/-! ### 3. The Joseph Graph Product $\mathcal{G}_1 \circledast \mathcal{G}_2$ -/

section GraphProduct

variable {V₁ V₂ V₁' V₂' : Type*}

/-- The Joseph graph product `graphProd G₁ G₂` ($\mathcal{G}_1 \circledast \mathcal{G}_2$) on
`(V₁ × V₂) ⊕ (V₁ × V₂)`, consisting of two vertex layers `Sum.inl (u, w)` ($a_{i k}$) and
`Sum.inr (u, w)` ($b_{i k}$) with:
- first-layer edges between `Sum.inl (u₁, w₁)` and `Sum.inl (u₂, w₂)` whenever `G₁.Adj u₁ u₂`;
- second-layer fiber edges between `Sum.inr (u₁, w₁)` and `Sum.inr (u₂, w₂)` whenever `u₁ = u₂`
  and `G₂.Adj w₁ w₂`;
- complete bipartite cross-edges between `Sum.inl (u₁, w₁)` and `Sum.inr (u₂, w₂)` whenever
  `u₁ = u₂`. -/
@[expose]
def graphProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph ((V₁ × V₂) ⊕ (V₁ × V₂)) where
  Adj
    | .inl p, .inl q => G₁.Adj p.1 q.1
    | .inl p, .inr q => p.1 = q.1
    | .inr p, .inl q => p.1 = q.1
    | .inr p, .inr q => p.1 = q.1 ∧ G₂.Adj p.2 q.2
  symm.symm
    | .inl _, .inl _ => G₁.adj_symm
    | .inl _, .inr _ => Eq.symm
    | .inr _, .inl _ => Eq.symm
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, G₂.adj_symm h2⟩
  loopless.irrefl
    | .inl p => G₁.loopless.irrefl p.1
    | .inr p => fun ⟨_, h2⟩ ↦ G₂.loopless.irrefl p.2 h2

@[inherit_doc] scoped infixl:70 " ⊛ " => graphProd

/-- Definitional unfolding of adjacency in `graphProd`. -/
theorem graphProd_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (graphProd G₁ G₂).Adj = fun x y ↦ match x, y with
      | .inl p, .inl q => G₁.Adj p.1 q.1
      | .inl p, .inr q => p.1 = q.1
      | .inr p, .inl q => p.1 = q.1
      | .inr p, .inr q => p.1 = q.1 ∧ G₂.Adj p.2 q.2 :=
  rfl

/-- Adjacency between two first-layer vertices `Sum.inl p` and `Sum.inl q` in `graphProd G₁ G₂`. -/
@[simp, grind =]
theorem graphProd_adj_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {p q : V₁ × V₂} :
    (graphProd G₁ G₂).Adj (.inl p) (.inl q) ↔ G₁.Adj p.1 q.1 :=
  Iff.rfl

/-- Adjacency between `Sum.inl p` and `Sum.inr q` in `graphProd G₁ G₂`. -/
@[simp, grind =]
theorem graphProd_adj_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {p q : V₁ × V₂} :
    (graphProd G₁ G₂).Adj (.inl p) (.inr q) ↔ p.1 = q.1 :=
  Iff.rfl

/-- Adjacency between `Sum.inr p` and `Sum.inl q` in `graphProd G₁ G₂`. -/
@[simp, grind =]
theorem graphProd_adj_inr_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {p q : V₁ × V₂} :
    (graphProd G₁ G₂).Adj (.inr p) (.inl q) ↔ p.1 = q.1 :=
  Iff.rfl

/-- Adjacency between two second-layer vertices `Sum.inr p` and `Sum.inr q` in `graphProd G₁ G₂`. -/
@[simp, grind =]
theorem graphProd_adj_inr_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {p q : V₁ × V₂} :
    (graphProd G₁ G₂).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ G₂.Adj p.2 q.2 :=
  Iff.rfl

/-- Decidability of adjacency in `graphProd G₁ G₂`. -/
instance instDecidableRelGraphProdAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (graphProd G₁ G₂).Adj
  | .inl p, .inl q => ‹DecidableRel G₁.Adj› p.1 q.1
  | .inl p, .inr q => ‹DecidableEq V₁› p.1 q.1
  | .inr p, .inl q => ‹DecidableEq V₁› p.1 q.1
  | .inr p, .inr q => inferInstanceAs <| Decidable (p.1 = q.1 ∧ G₂.Adj p.2 q.2)

/-- Graph isomorphism congruence for `graphProd`. -/
@[expose]
def graphProdCongr {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'} {G₂ : SimpleGraph V₂}
    {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    graphProd G₁ G₂ ≃g graphProd G₁' G₂' where
  toEquiv := (e₁.toEquiv.prodCongr e₂.toEquiv).sumCongr (e₁.toEquiv.prodCongr e₂.toEquiv)
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, w₁⟩ | ⟨u₁, w₁⟩ <;> rcases y with ⟨u₂, w₂⟩ | ⟨u₂, w₂⟩ <;>
      simp [e₁.map_adj_iff, e₂.map_adj_iff]

@[simp]
theorem graphProdCongr_apply_inl {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (p : V₁ × V₂) :
    graphProdCongr e₁ e₂ (.inl p) = .inl (e₁ p.1, e₂ p.2) :=
  rfl

@[simp]
theorem graphProdCongr_apply_inr {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (p : V₁ × V₂) :
    graphProdCongr e₁ e₂ (.inr p) = .inr (e₁ p.1, e₂ p.2) :=
  rfl

/-- Vertex count of `graphProd G₁ G₂`:
$|V(\mathcal{G}_1 \circledast \mathcal{G}_2)| = 2 n_1 n_2$. -/
theorem card_graphProd [Fintype V₁] [Fintype V₂] :
    Fintype.card ((V₁ × V₂) ⊕ (V₁ × V₂)) = 2 * Fintype.card V₁ * Fintype.card V₂ := by
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

/-- Open neighborhood finset of a first-layer vertex `Sum.inl p` in `graphProd G₁ G₂`. -/
theorem neighborFinset_graphProd_inl [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p : V₁ × V₂) :
    (graphProd G₁ G₂).neighborFinset (.inl p) =
      (G₁.neighborFinset p.1 ×ˢ (Finset.univ : Finset V₂)).disjSum
        (({p.1} : Finset V₁) ×ˢ (Finset.univ : Finset V₂)) := by
  ext (⟨u, w⟩ | ⟨u, w⟩) <;> simp [SimpleGraph.mem_neighborFinset, eq_comm]

/-- Open neighborhood finset of a second-layer vertex `Sum.inr p` in `graphProd G₁ G₂`. -/
theorem neighborFinset_graphProd_inr [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p : V₁ × V₂) :
    (graphProd G₁ G₂).neighborFinset (.inr p) =
      (({p.1} : Finset V₁) ×ˢ (Finset.univ : Finset V₂)).disjSum
        (({p.1} : Finset V₁) ×ˢ G₂.neighborFinset p.2) := by
  ext (⟨u, w⟩ | ⟨u, w⟩) <;> simp [SimpleGraph.mem_neighborFinset, eq_comm, and_comm]

/-- Degree of a first-layer vertex `Sum.inl p` in `graphProd G₁ G₂`:
$d(a_{i k}) = n_2 (d_{\mathcal{G}_1}(u_i) + 1)$. -/
@[simp]
theorem degree_graphProd_inl [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p : V₁ × V₂) :
    (graphProd G₁ G₂).degree (.inl p) = Fintype.card V₂ * (G₁.degree p.1 + 1) := by
  rw [SimpleGraph.degree, neighborFinset_graphProd_inl, Finset.card_disjSum, Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_univ,
    SimpleGraph.card_neighborFinset_eq_degree]
  ring

/-- Degree of a second-layer vertex `Sum.inr p` in `graphProd G₁ G₂`:
$d(b_{i k}) = d_{\mathcal{G}_2}(v_k) + n_2$. -/
@[simp]
theorem degree_graphProd_inr [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p : V₁ × V₂) :
    (graphProd G₁ G₂).degree (.inr p) = G₂.degree p.2 + Fintype.card V₂ := by
  rw [SimpleGraph.degree, neighborFinset_graphProd_inr, Finset.card_disjSum, Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_univ,
    SimpleGraph.card_neighborFinset_eq_degree]
  ring

/-- Degree of `Sum.inl p` when `G₁` is $r_1$-regular: $d(a_{i k}) = n_2 (r_1 + 1)$. -/
theorem degree_graphProd_inl_of_isRegularOfDegree [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (p : V₁ × V₂) :
    (graphProd G₁ G₂).degree (.inl p) = Fintype.card V₂ * (r₁ + 1) := by
  rw [degree_graphProd_inl, hG₁.degree_eq p.1]

/-- Degree of `Sum.inr p` when `G₂` is $r_2$-regular: $d(b_{i k}) = r_2 + n_2$. -/
theorem degree_graphProd_inr_of_isRegularOfDegree [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₂ : ℕ} (hG₂ : G₂.IsRegularOfDegree r₂) (p : V₁ × V₂) :
    (graphProd G₁ G₂).degree (.inr p) = r₂ + Fintype.card V₂ := by
  rw [degree_graphProd_inr, hG₂.degree_eq p.2]

/-- Exact edge count of `graphProd G₁ G₂`:
$|E(\mathcal{G}_1 \circledast \mathcal{G}_2)| = n_2^2 (n_1 + e_1) + n_1 e_2$. -/
theorem card_edgeFinset_graphProd [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    #(graphProd G₁ G₂).edgeFinset =
      Fintype.card V₂ ^ 2 * (Fintype.card V₁ + #G₁.edgeFinset) +
        Fintype.card V₁ * #G₂.edgeFinset := by
  classical
  apply Nat.mul_left_cancel two_pos
  have h1 : (∑ p : V₁ × V₂, G₁.degree p.1) = Fintype.card V₂ * ∑ u : V₁, G₁.degree u := by
    rw [Fintype.sum_prod_type]
    dsimp only
    have hinner : ∀ u : V₁, (∑ _ : V₂, G₁.degree u) = Fintype.card V₂ * G₁.degree u := fun u ↦ by
      rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_univ]
    simp_rw [hinner, ← Finset.mul_sum]
  have h2 : (∑ p : V₁ × V₂, G₂.degree p.2) = Fintype.card V₁ * ∑ w : V₂, G₂.degree w := by
    rw [Fintype.sum_prod_type_right]
    dsimp only
    have hinner : ∀ w : V₂, (∑ _ : V₁, G₂.degree w) = Fintype.card V₁ * G₂.degree w := fun w ↦ by
      rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_univ]
    simp_rw [hinner, ← Finset.mul_sum]
  have hp₁ :
      (∑ p : V₁ × V₂, Fintype.card V₂ * (G₁.degree p.1 + 1)) =
        Fintype.card V₂ ^ 2 * (∑ u : V₁, G₁.degree u) +
          Fintype.card V₁ * Fintype.card V₂ ^ 2 := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, h1,
      Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_univ, Fintype.card_prod]
    ring
  have hp₂ :
      (∑ p : V₁ × V₂, (G₂.degree p.2 + Fintype.card V₂)) =
        Fintype.card V₁ * (∑ w : V₂, G₂.degree w) +
          Fintype.card V₁ * Fintype.card V₂ ^ 2 := by
    rw [Finset.sum_add_distrib, h2, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_univ,
      Fintype.card_prod]
    ring
  calc
    2 * #(graphProd G₁ G₂).edgeFinset
      = ∑ x : (V₁ × V₂) ⊕ (V₁ × V₂), (graphProd G₁ G₂).degree x :=
        (graphProd G₁ G₂).sum_degrees_eq_twice_card_edges.symm
    _ = (∑ p : V₁ × V₂, Fintype.card V₂ * (G₁.degree p.1 + 1)) +
          ∑ p : V₁ × V₂, (G₂.degree p.2 + Fintype.card V₂) := by
        rw [Fintype.sum_sum_type]
        simp only [degree_graphProd_inl, degree_graphProd_inr]
    _ = 2 * (Fintype.card V₂ ^ 2 * (Fintype.card V₁ + #G₁.edgeFinset) +
          Fintype.card V₁ * #G₂.edgeFinset) := by
        rw [hp₁, hp₂, G₁.sum_degrees_eq_twice_card_edges, G₂.sum_degrees_eq_twice_card_edges]
        ring

private def graphProdProj : (V₁ × V₂) ⊕ (V₁ × V₂) → V₁
  | .inl p => p.1
  | .inr p => p.1

private lemma reachable_proj_of_reachable_graphProd {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : (V₁ × V₂) ⊕ (V₁ × V₂)} (h : (graphProd G₁ G₂).Reachable x y) :
    G₁.Reachable (graphProdProj x) (graphProdProj y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
    have hab : G₁.Reachable (graphProdProj a) (graphProdProj b) := by
      rcases a with p | p <;> rcases b with q | q
      · exact SimpleGraph.Adj.reachable hadj
      · change G₁.Reachable p.1 q.1
        rw [graphProd_adj_inl_inr.mp hadj]
      · change G₁.Reachable p.1 q.1
        rw [graphProd_adj_inr_inl.mp hadj]
      · change G₁.Reachable p.1 q.1
        rw [(graphProd_adj_inr_inr.mp hadj).1]
    exact hab.trans ih

private lemma reachable_inl_of_reachable_left {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    (w₀ : V₂) {u v : V₁} (h : G₁.Reachable u v) :
    (graphProd G₁ G₂).Reachable (.inl (u, w₀)) (.inl (v, w₀)) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih =>
    exact (SimpleGraph.Adj.reachable (graphProd_adj_inl_inl.mpr hadj)).trans ih

/-- When `V₂` is nonempty, `graphProd G₁ G₂` is preconnected if and only if `G₁` is
preconnected. -/
theorem preconnected_graphProd_iff [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    (graphProd G₁ G₂).Preconnected ↔ G₁.Preconnected := by
  obtain ⟨w₀⟩ := ‹Nonempty V₂›
  refine ⟨fun h u v ↦ reachable_proj_of_reachable_graphProd (h (.inl (u, w₀)) (.inl (v, w₀))),
    fun h x y ↦ ?_⟩
  have hto_inl : ∀ z : (V₁ × V₂) ⊕ (V₁ × V₂),
      (graphProd G₁ G₂).Reachable z (.inl (graphProdProj z, w₀)) := by
    rintro (⟨u, w⟩ | ⟨u, w⟩)
    · have h1 : (graphProd G₁ G₂).Adj (.inl (u, w)) (.inr (u, w)) := rfl
      have h2 : (graphProd G₁ G₂).Adj (.inr (u, w)) (.inl (u, w₀)) := rfl
      exact h1.reachable.trans h2.reachable
    · have h1 : (graphProd G₁ G₂).Adj (.inr (u, w)) (.inl (u, w₀)) := rfl
      exact h1.reachable
  exact ((hto_inl x).trans (reachable_inl_of_reachable_left G₂ w₀ (h _ _))).trans (hto_inl y).symm

/-- When `V₂` is nonempty, `graphProd G₁ G₂` is connected if and only if `G₁` is connected. -/
theorem connected_graphProd_iff [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    (graphProd G₁ G₂).Connected ↔ G₁.Connected := by
  obtain ⟨w₀⟩ := ‹Nonempty V₂›
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff, preconnected_graphProd_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨x⟩
    exact ⟨graphProdProj x⟩
  · rintro ⟨u₀⟩
    exact ⟨.inl (u₀, w₀)⟩

end GraphProduct

/-! ### 4. Kronecker Block Decompositions of $A$, $D$, $L$, and $Q$ -/

section BlockDecompositions

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₂] in
/-- $2 \times 2$ Kronecker block decomposition of the adjacency matrix of `graphProd G₁ G₂`:
$$A_{\mathcal{G}_1 \circledast \mathcal{G}_2} =
\begin{bmatrix} A_{\mathcal{G}_1} \otimes_k J_{n_2} & I_{n_1} \otimes_k J_{n_2} \\
I_{n_1} \otimes_k J_{n_2} & I_{n_1} \otimes_k A_{\mathcal{G}_2} \end{bmatrix}.$$ -/
theorem adjMatrix_graphProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (R : Type*) [MulZeroOneClass R] :
    (graphProd G₁ G₂).adjMatrix R =
      Matrix.fromBlocks
        (G₁.adjMatrix R ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ G₂.adjMatrix R) := by
  ext (⟨u₁, w₁⟩ | ⟨u₁, w₁⟩) (⟨u₂, w₂⟩ | ⟨u₂, w₂⟩)
  · simp [SimpleGraph.adjMatrix_apply]
  · by_cases hu : u₁ = u₂ <;> simp [SimpleGraph.adjMatrix_apply, hu]
  · by_cases hu : u₁ = u₂ <;> simp [SimpleGraph.adjMatrix_apply, hu]
  · by_cases hu : u₁ = u₂ <;> simp [SimpleGraph.adjMatrix_apply, hu]

/-- $2 \times 2$ Kronecker block decomposition of the degree matrix of `graphProd G₁ G₂` for
arbitrary finite simple graphs `G₁` and `G₂`. -/
theorem degMatrix_graphProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (R : Type*) [Semiring R] :
    (graphProd G₁ G₂).degMatrix R =
      Matrix.fromBlocks
        ((G₁.degMatrix R + 1) ⊗ₖ ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R)))
        0 0
        ((1 : Matrix V₁ V₁ R) ⊗ₖ
          ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R) + G₂.degMatrix R)) := by
  ext (⟨u₁, w₁⟩ | ⟨u₁, w₁⟩) (⟨u₂, w₂⟩ | ⟨u₂, w₂⟩)
  · by_cases hu : u₁ = u₂
    · subst hu
      by_cases hw : w₁ = w₂
      · subst hw
        simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, degree_graphProd_inl,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, Matrix.fromBlocks_apply₁₁,
          Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          smul_eq_mul, mul_one]
        exact (Nat.cast_commute (Fintype.card V₂) _).eq
      · simp [SimpleGraph.degMatrix, Prod.ext_iff, hw]
    · simp [SimpleGraph.degMatrix, Prod.ext_iff, hu]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases hu : u₁ = u₂
    · subst hu
      by_cases hw : w₁ = w₂
      · subst hw
        simp [SimpleGraph.degMatrix, add_comm]
      · simp [SimpleGraph.degMatrix, Prod.ext_iff, hw]
    · simp [SimpleGraph.degMatrix, Prod.ext_iff, hu]

/-- Degree matrix of `graphProd G₁ G₂` when `G₁` is $r_1$-regular and `G₂` is arbitrary. -/
theorem degMatrix_graphProd_of_isRegularOfDegree_left {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (R : Type*) [Semiring R] {r₁ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) :
    (graphProd G₁ G₂).degMatrix R =
      Matrix.fromBlocks
        (((Fintype.card V₂ : R) * ((r₁ : R) + 1)) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) R))
        0 0
        ((1 : Matrix V₁ V₁ R) ⊗ₖ
          ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R) + G₂.degMatrix R)) := by
  rw [degMatrix_graphProd]
  congr 1
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  by_cases hu : u₁ = u₂
  · subst hu
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, hG₁.degree_eq,
        Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        smul_eq_mul, mul_one]
      exact (Nat.cast_commute (Fintype.card V₂) _).symm
    · simp [SimpleGraph.degMatrix, Prod.ext_iff, hw]
  · simp [SimpleGraph.degMatrix, Prod.ext_iff, hu]

/-- Degree matrix of `graphProd G₁ G₂` when `G₁` is $r_1$-regular and `G₂` is $r_2$-regular. -/
theorem degMatrix_graphProd_of_isRegularOfDegree {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (R : Type*) [Semiring R] {r₁ r₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (graphProd G₁ G₂).degMatrix R =
      Matrix.fromBlocks
        (((Fintype.card V₂ : R) * ((r₁ : R) + 1)) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) R))
        0 0
        (((r₂ : R) + (Fintype.card V₂ : R)) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) R)) := by
  rw [degMatrix_graphProd_of_isRegularOfDegree_left G₂ R hG₁]
  congr 1
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  by_cases hu : u₁ = u₂
  · subst hu
    by_cases hw : w₁ = w₂
    · subst hw
      simp [SimpleGraph.degMatrix, hG₂.degree_eq, add_comm]
    · simp [SimpleGraph.degMatrix, Prod.ext_iff, hw]
  · simp [SimpleGraph.degMatrix, Prod.ext_iff, hu]

/-- $2 \times 2$ Kronecker block decomposition of the Laplacian matrix of `graphProd G₁ G₂` for
arbitrary finite simple graphs `G₁` and `G₂`. -/
theorem lapMatrix_graphProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (R : Type*) [Ring R] :
    (graphProd G₁ G₂).lapMatrix R =
      Matrix.fromBlocks
        ((G₁.degMatrix R + 1) ⊗ₖ ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R)) -
          G₁.adjMatrix R ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        (-((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R))
        (-((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R))
        ((1 : Matrix V₁ V₁ R) ⊗ₖ
          ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R) + G₂.lapMatrix R)) := by
  rw [SimpleGraph.lapMatrix, degMatrix_graphProd, adjMatrix_graphProd]
  ext (⟨u₁, w₁⟩ | ⟨u₁, w₁⟩) (⟨u₂, w₂⟩ | ⟨u₂, w₂⟩)
  · simp
  · simp
  · simp
  · by_cases hu : u₁ = u₂ <;> simp [SimpleGraph.lapMatrix, hu, add_sub_assoc]

/-- $2 \times 2$ Kronecker block decomposition of the Laplacian matrix of `graphProd G₁ G₂` when
`G₁` is $r_1$-regular and `G₂` is arbitrary:
$$L_{\mathcal{G}_1 \circledast \mathcal{G}_2} =
\begin{bmatrix} n_2 (r_1 + 1) I_{n_1 n_2} - A_{\mathcal{G}_1} \otimes_k J_{n_2} &
-I_{n_1} \otimes_k J_{n_2} \\
-I_{n_1} \otimes_k J_{n_2} & I_{n_1} \otimes_k (n_2 I_{n_2} + L_{\mathcal{G}_2})
\end{bmatrix}.$$ -/
theorem lapMatrix_graphProd_of_isRegularOfDegree {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (R : Type*) [Ring R] {r₁ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) :
    (graphProd G₁ G₂).lapMatrix R =
      Matrix.fromBlocks
        (((Fintype.card V₂ : R) * ((r₁ : R) + 1)) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) R) -
          G₁.adjMatrix R ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        (-((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R))
        (-((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R))
        ((1 : Matrix V₁ V₁ R) ⊗ₖ
          ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R) + G₂.lapMatrix R)) := by
  rw [SimpleGraph.lapMatrix, degMatrix_graphProd_of_isRegularOfDegree_left G₂ R hG₁,
    adjMatrix_graphProd]
  ext (⟨u₁, w₁⟩ | ⟨u₁, w₁⟩) (⟨u₂, w₂⟩ | ⟨u₂, w₂⟩)
  · simp
  · simp
  · simp
  · by_cases hu : u₁ = u₂ <;> simp [SimpleGraph.lapMatrix, hu, add_sub_assoc]

/-- $2 \times 2$ Kronecker block decomposition of the signless Laplacian matrix of
`graphProd G₁ G₂` for arbitrary finite simple graphs `G₁` and `G₂`. -/
theorem signlessLapMatrix_graphProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (R : Type*) [Semiring R] :
    (graphProd G₁ G₂).signlessLapMatrix R =
      Matrix.fromBlocks
        ((G₁.degMatrix R + 1) ⊗ₖ ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R)) +
          G₁.adjMatrix R ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ
          ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R) + G₂.signlessLapMatrix R)) := by
  rw [SimpleGraph.signlessLapMatrix_def, degMatrix_graphProd, adjMatrix_graphProd,
    Matrix.fromBlocks_add]
  simp only [zero_add]
  congr 1
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  by_cases hu : u₁ = u₂ <;> simp [SimpleGraph.signlessLapMatrix_def, hu, add_assoc]

/-- $2 \times 2$ Kronecker block decomposition of the signless Laplacian matrix of
`graphProd G₁ G₂` when `G₁` is $r_1$-regular and `G₂` is arbitrary:
$$Q_{\mathcal{G}_1 \circledast \mathcal{G}_2} =
\begin{bmatrix} n_2 (r_1 + 1) I_{n_1 n_2} + A_{\mathcal{G}_1} \otimes_k J_{n_2} &
I_{n_1} \otimes_k J_{n_2} \\
I_{n_1} \otimes_k J_{n_2} & I_{n_1} \otimes_k (n_2 I_{n_2} + Q_{\mathcal{G}_2})
\end{bmatrix}.$$ -/
theorem signlessLapMatrix_graphProd_of_isRegularOfDegree {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (R : Type*) [Semiring R]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    (graphProd G₁ G₂).signlessLapMatrix R =
      Matrix.fromBlocks
        (((Fintype.card V₂ : R) * ((r₁ : R) + 1)) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) R) +
          G₁.adjMatrix R ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ
          ((Fintype.card V₂ : R) • (1 : Matrix V₂ V₂ R) + G₂.signlessLapMatrix R)) := by
  rw [SimpleGraph.signlessLapMatrix_def, degMatrix_graphProd_of_isRegularOfDegree_left G₂ R hG₁,
    adjMatrix_graphProd, Matrix.fromBlocks_add]
  simp only [zero_add]
  congr 1
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  by_cases hu : u₁ = u₂ <;> simp [SimpleGraph.signlessLapMatrix_def, hu, add_assoc]

end BlockDecompositions

/-! ### 5. Singleton Second Factor ($n_2 = 1$) Isomorphism to the Corona Product and Concrete
Examples -/

section CoronaAndExamples

/-- When `V₂` is a singleton type (`Unique V₂`, i.e., $n_2 = 1$), `graphProd G₁ G₂` is canonically
isomorphic to the Frucht--Harary corona `G₁.corona G₂`. -/
@[expose]
def graphProdUniqueIsoCorona {V₁ V₂ : Type*} [Unique V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) :
    graphProd G₁ G₂ ≃g G₁.corona G₂ where
  toEquiv := (Equiv.prodUnique V₁ V₂).sumCongr (Equiv.refl (V₁ × V₂))
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, w₁⟩ | ⟨u₁, w₁⟩ <;> rcases y with ⟨u₂, w₂⟩ | ⟨u₂, w₂⟩ <;> simp

@[simp]
theorem graphProdUniqueIsoCorona_apply_inl {V₁ V₂ : Type*} [Unique V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (p : V₁ × V₂) :
    graphProdUniqueIsoCorona G₁ G₂ (.inl p) = .inl p.1 :=
  rfl

@[simp]
theorem graphProdUniqueIsoCorona_apply_inr {V₁ V₂ : Type*} [Unique V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (p : V₁ × V₂) :
    graphProdUniqueIsoCorona G₁ G₂ (.inr p) = .inr p :=
  rfl

private lemma iso_reindex_lapMatrix {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (R : Type*) [AddGroupWithOne R] :
    (G.lapMatrix R).reindex e e = H.lapMatrix R := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  let u' : V := e.symm u
  let v' : V := e.symm v
  have hu' : e u' = u := e.apply_symm_apply u
  have hv' : e v' = v := e.apply_symm_apply v
  change G.lapMatrix R u' v' = H.lapMatrix R u v
  by_cases huv : u = v
  · subst huv
    have hdeg : H.degree u = G.degree u' := by
      rw [← hu']
      exact e.toEmbedding.degree_eq_of_neighborSet_subset_range fun w _ ↦
        ⟨e.symm w, e.apply_symm_apply w⟩
    have hv'u' : v' = u' := rfl
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hv'u', hdeg]
  · have huv' : u' ≠ v' := fun h ↦ huv (by rw [← hu', ← hv', h])
    have hadj : G.Adj u' v' ↔ H.Adj u v := by
      simpa only [hu', hv'] using (e.map_rel_iff (a := u') (b := v')).symm
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, huv, huv',
      hadj]

/-- When `Unique V₂` ($n_2 = 1$), the Laplacian characteristic polynomial of `graphProd G₁ G₂`
coincides with that of the Frucht--Harary corona `G₁.corona G₂`. -/
theorem charpoly_lapMatrix_graphProd_unique {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Unique V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (R : Type*) [CommRing R] :
    ((graphProd G₁ G₂).lapMatrix R).charpoly = ((G₁.corona G₂).lapMatrix R).charpoly := by
  rw [← iso_reindex_lapMatrix (graphProdUniqueIsoCorona G₁ G₂) R, Matrix.charpoly_reindex]

/-- When `Unique V₂` ($n_2 = 1$), the signless Laplacian characteristic polynomial of
`graphProd G₁ G₂` coincides with that of the Frucht--Harary corona `G₁.corona G₂`. -/
theorem charpoly_signlessLapMatrix_graphProd_unique {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Unique V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (R : Type*) [CommRing R] :
    ((graphProd G₁ G₂).signlessLapMatrix R).charpoly =
      ((G₁.corona G₂).signlessLapMatrix R).charpoly := by
  rw [← (graphProdUniqueIsoCorona G₁ G₂).reindex_signlessLapMatrix R, Matrix.charpoly_reindex]

/-- Concrete product graph $K_2 \circledast K_3$ on `(Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3)`. -/
abbrev fig1GraphA : SimpleGraph ((Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3)) :=
  graphProd (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))

/-- Concrete product graph $K_3 \circledast K_2$ on `(Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2)`. -/
abbrev fig1GraphB : SimpleGraph ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2)) :=
  graphProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))

/-- Vertex counts ($12$ and $12$), edge counts ($33$ and $27$), and non-isomorphism of the
concrete product graphs $K_2 \circledast K_3$ (`fig1GraphA`) and $K_3 \circledast K_2$
(`fig1GraphB`), witnessing non-commutativity of `graphProd`. -/
theorem fig1_counts_and_noniso :
    Fintype.card ((Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3)) = 12 ∧
      Fintype.card ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2)) = 12 ∧
      #fig1GraphA.edgeFinset = 33 ∧
      #fig1GraphB.edgeFinset = 27 ∧
      IsEmpty (fig1GraphA ≃g fig1GraphB) := by
  have heA : #fig1GraphA.edgeFinset = 33 := by
    rw [card_edgeFinset_graphProd, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have heB : #fig1GraphB.edgeFinset = 27 := by
    rw [card_edgeFinset_graphProd, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  refine ⟨by decide, by decide, heA, heB, ⟨fun e ↦ ?_⟩⟩
  have hcard := e.card_edgeFinset_eq
  omega

end CoronaAndExamples

end Papers.arxiv_2410_13388
