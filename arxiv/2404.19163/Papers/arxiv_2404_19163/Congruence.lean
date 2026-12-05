module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adela Habib, Joshua Finkelstein, Anders M.
   N. Niklasson, "Efficient Mixed-Precision Matrix Factorization of the Inverse Overlap Matrix
   in Electronic Structure Calculations with AI-Hardware and GPUs", arXiv:2404.19163 (v1),
   https://arxiv.org/abs/2404.19163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Generalized Eigenvalue Congruence Transformation and Inverse Overlap Factors

This module formalizes Section 2.1 and the canonical Löwdin inverse
square-root factor from Section 2.2 of Adela Habib, Joshua Finkelstein, and Anders M. N.
Niklasson, *"Efficient Mixed-Precision Matrix Factorization of the Inverse Overlap Matrix in
Electronic Structure Calculations with AI-Hardware and GPUs"* (`arXiv:2404.19163v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_19163.IsGenEigenpair`: the generalized matrix eigenvalue equation
  $H C = S C \boldsymbol{\epsilon}$, together with entrywise and column-wise characterizations.
- `Papers.arxiv_2404_19163.IsInvOverlapFactor`: the inverse overlap factorization predicate
  $Z^{\mathsf{T}} S Z = I \wedge Z Z^{\mathsf{T}} = S^{-1}$, and
  `isInvOverlapFactor_iff_transpose_mul_self_eq_one` proving equivalence of the two conditions
  for invertible square matrices $S$ and $Z$.
- `Papers.arxiv_2404_19163.lowdinFactor`: the canonical symmetric positive-definite Löwdin
  factor $Z = S^{-1/2}$ for $S \succ 0$, together with symmetry, positive definiteness,
  invertibility, and `isInvOverlapFactor_lowdinFactor`.
- `Papers.arxiv_2404_19163.orthHamiltonian`, `Papers.arxiv_2404_19163.orthEigenvectors`,
  and `Papers.arxiv_2404_19163.congruence_transform_iff`: the congruence transformation
  $H^{\perp} = Z^{\mathsf{T}} H Z$, $C^{\perp} = Z^{-1} C$, equivalence of the generalized and
  standard eigenvalue problems, and preservation of symmetry and positive definiteness.

## Source correspondence

- Eq. (5): `IsGenEigenpair`, `isGenEigenpair_iff`,
  `isGenEigenpair_iff_entrywise`, `isGenEigenpair_iff_mulVec`.
- Eq. (10): `IsInvOverlapFactor`, `isInvOverlapFactor_iff`,
  `isInvOverlapFactor_iff_transpose_mul_self_eq_one`.
- Eq. (11): `orthHamiltonian`, `orthEigenvectors`,
  `congruence_transform_iff`, `isSymm_orthHamiltonian`, `posDef_orthHamiltonian`.
- Section 2.2 ($Z = S^{-1/2}$): `lowdinFactor`, `isSymm_lowdinFactor`, `posDef_lowdinFactor`,
  `isUnit_lowdinFactor`, `isInvOverlapFactor_lowdinFactor`.
-/

public section

namespace Papers.arxiv_2404_19163

open Matrix

/-! ### 1. Generalized Matrix Eigenvalue Equation -/

section GenEigenpair

/-- Generalized matrix eigenvalue equation $H C = S C \mathrm{diag}(\varepsilon)$,
corresponding to Eq. (5) of `arXiv:2404.19163v1`. -/
def IsGenEigenpair {m n k R : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Mul R] [AddCommMonoid R] [Zero R]
    (H S : Matrix m n R) (C : Matrix n k R) (ε : k → R) : Prop :=
  H * C = S * C * Matrix.diagonal ε

/-- Definitional characterization of `IsGenEigenpair`. -/
theorem isGenEigenpair_def {m n k R : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Mul R] [AddCommMonoid R] [Zero R]
    (H S : Matrix m n R) (C : Matrix n k R) (ε : k → R) :
    IsGenEigenpair H S C ε ↔ H * C = S * C * Matrix.diagonal ε := by
  rfl

/-- Simp characterization of `IsGenEigenpair`. -/
@[simp]
theorem isGenEigenpair_iff {m n k R : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Mul R] [AddCommMonoid R] [Zero R]
    (H S : Matrix m n R) (C : Matrix n k R) (ε : k → R) :
    IsGenEigenpair H S C ε ↔ H * C = S * C * Matrix.diagonal ε := by
  rfl

/-- Entrywise characterization of the generalized matrix eigenvalue equation: for every row index
`i` and eigenpair index `j`, $\sum_l H_{il} C_{lj} = (\sum_l S_{il} C_{lj}) \varepsilon_j$. -/
theorem isGenEigenpair_iff_entrywise {m n k R : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [NonUnitalNonAssocSemiring R]
    {H S : Matrix m n R} {C : Matrix n k R} {ε : k → R} :
    IsGenEigenpair H S C ε ↔
      ∀ (i : m) (j : k), ∑ l : n, H i l * C l j = (∑ l : n, S i l * C l j) * ε j := by
  rw [isGenEigenpair_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.mul_apply]

/-- Column-wise characterization of `IsGenEigenpair` over a commutative semiring: each column
$c^{(j)}$ of $C$ satisfies $H c^{(j)} = \varepsilon_j S c^{(j)}$. -/
theorem isGenEigenpair_iff_mulVec {m n k R : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [CommSemiring R]
    {H S : Matrix m n R} {C : Matrix n k R} {ε : k → R} :
    IsGenEigenpair H S C ε ↔
      ∀ j : k, H *ᵥ (fun i ↦ C i j) = ε j • (S *ᵥ (fun i ↦ C i j)) := by
  rw [isGenEigenpair_iff_entrywise]
  refine ⟨fun h j ↦ funext fun i ↦ ?_, fun h i j ↦ ?_⟩
  · simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (ε j)] using h i j
  · have hij := congr_fun (h j) i
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (ε j)] using hij

/-- When the overlap matrix is the identity, `IsGenEigenpair H 1 C ε` reduces to the standard
matrix eigenvalue equation $H C = C \mathrm{diag}(\varepsilon)$. -/
theorem isGenEigenpair_one_iff {n k R : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] [Semiring R]
    {H : Matrix n n R} {C : Matrix n k R} {ε : k → R} :
    IsGenEigenpair H (1 : Matrix n n R) C ε ↔ H * C = C * Matrix.diagonal ε := by
  rw [isGenEigenpair_iff, Matrix.one_mul]

end GenEigenpair

/-! ### 2. Inverse Overlap Matrix Factors -/

section InvOverlapFactor

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Inverse overlap factor predicate $Z^{\mathsf{T}} S Z = I \wedge Z Z^{\mathsf{T}} = S^{-1}$,
corresponding to Eq. (10) of `arXiv:2404.19163v1`. -/
def IsInvOverlapFactor (S Z : Matrix n n R) : Prop :=
  Zᵀ * S * Z = 1 ∧ Z * Zᵀ = S⁻¹

/-- Definitional characterization of `IsInvOverlapFactor`. -/
theorem isInvOverlapFactor_def (S Z : Matrix n n R) :
    IsInvOverlapFactor S Z ↔ Zᵀ * S * Z = 1 ∧ Z * Zᵀ = S⁻¹ := by
  rfl

/-- Simp characterization of `IsInvOverlapFactor`. -/
@[simp]
theorem isInvOverlapFactor_iff (S Z : Matrix n n R) :
    IsInvOverlapFactor S Z ↔ Zᵀ * S * Z = 1 ∧ Z * Zᵀ = S⁻¹ := by
  rfl

/-- First defining relation $Z^{\mathsf{T}} S Z = I$ of an inverse overlap factor. -/
theorem IsInvOverlapFactor.transpose_mul_self_mul_self {S Z : Matrix n n R}
    (h : IsInvOverlapFactor S Z) : Zᵀ * S * Z = 1 :=
  h.1

/-- Second defining relation $Z Z^{\mathsf{T}} = S^{-1}$ of an inverse overlap factor. -/
theorem IsInvOverlapFactor.mul_transpose_eq_inv {S Z : Matrix n n R}
    (h : IsInvOverlapFactor S Z) : Z * Zᵀ = S⁻¹ :=
  h.2

/-- Any inverse overlap factor $Z$ is invertible (`IsUnit Z`), since $(Z^{\mathsf{T}} S) Z = 1$. -/
theorem IsInvOverlapFactor.isUnit_factor {S Z : Matrix n n R}
    (h : IsInvOverlapFactor S Z) : IsUnit Z := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (Zᵀ * S * Z).det = (1 : Matrix n n R).det := congrArg Matrix.det h.1
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_exists_inv'.mpr ⟨(Zᵀ * S).det, hdet⟩

/-- Any matrix $S$ admitting an inverse overlap factor $Z$ is invertible (`IsUnit S`). -/
theorem IsInvOverlapFactor.isUnit_overlap {S Z : Matrix n n R}
    (h : IsInvOverlapFactor S Z) : IsUnit S := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (Zᵀ * S * Z).det = (1 : Matrix n n R).det := congrArg Matrix.det h.1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hdet
  refine isUnit_iff_exists_inv.mpr ⟨Z.det * Zᵀ.det, ?_⟩
  calc S.det * (Z.det * Zᵀ.det) = Zᵀ.det * S.det * Z.det := by ring
    _ = 1 := hdet

/-- Equivalence of the two conditions in Eq. (10): for invertible square matrices
$S$ and $Z$ over a commutative ring, $Z^{\mathsf{T}} S Z = I \iff Z Z^{\mathsf{T}} = S^{-1}$. -/
theorem isInvOverlapFactor_iff_transpose_mul_self_eq_one {S Z : Matrix n n R}
    (hS : IsUnit S) (_hZ : IsUnit Z) :
    Zᵀ * S * Z = 1 ↔ Z * Zᵀ = S⁻¹ := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  constructor
  · intro h
    have h1 : (Zᵀ * S) * Z = 1 := by simpa only [Matrix.mul_assoc] using h
    have h2 : (Z * Zᵀ) * S = 1 := by
      simpa only [Matrix.mul_assoc] using mul_eq_one_comm.mp h1
    calc Z * Zᵀ
        = (Z * Zᵀ) * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one]
      _ = ((Z * Zᵀ) * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ := by rw [h2, Matrix.one_mul]
  · intro h
    have h2 : Z * (Zᵀ * S) = 1 := by
      calc Z * (Zᵀ * S)
          = (Z * Zᵀ) * S := by simp only [Matrix.mul_assoc]
        _ = S⁻¹ * S := by rw [h]
        _ = 1 := Matrix.nonsing_inv_mul S hSdet
    simpa only [Matrix.mul_assoc] using mul_eq_one_comm.mp h2

/-- For invertible square matrices $S$ and $Z$, `IsInvOverlapFactor S Z` holds if and only if
$Z^{\mathsf{T}} S Z = I$. -/
theorem isInvOverlapFactor_iff_of_isUnit {S Z : Matrix n n R}
    (hS : IsUnit S) (hZ : IsUnit Z) :
    IsInvOverlapFactor S Z ↔ Zᵀ * S * Z = 1 := by
  rw [isInvOverlapFactor_iff, and_iff_left_iff_imp]
  exact (isInvOverlapFactor_iff_transpose_mul_self_eq_one hS hZ).mp

/-- For invertible square matrices $S$ and $Z$, `IsInvOverlapFactor S Z` holds if and only if
$Z Z^{\mathsf{T}} = S^{-1}$. -/
theorem isInvOverlapFactor_iff_mul_transpose_eq_inv {S Z : Matrix n n R}
    (hS : IsUnit S) (hZ : IsUnit Z) :
    IsInvOverlapFactor S Z ↔ Z * Zᵀ = S⁻¹ := by
  rw [isInvOverlapFactor_iff, and_iff_right_iff_imp]
  exact (isInvOverlapFactor_iff_transpose_mul_self_eq_one hS hZ).mpr

end InvOverlapFactor

/-! ### 3. Canonical Löwdin Orthogonalization Factor -/

section LowdinFactor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical Löwdin orthogonalization factor $Z = S^{-1/2}$ of a real symmetric
positive-definite overlap matrix $S \succ 0$ (Section 2.2 of `arXiv:2404.19163v1`). -/
noncomputable def lowdinFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) : Matrix ι ι ℝ :=
  hS.invSqrt

/-- Definitional unfolding of `lowdinFactor` to `Matrix.PosDef.invSqrt`. -/
theorem lowdinFactor_def {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    lowdinFactor hS = hS.invSqrt := by
  rfl

/-- The canonical Löwdin factor $S^{-1/2}$ is symmetric. -/
theorem isSymm_lowdinFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (lowdinFactor hS).IsSymm :=
  hS.isSymm_invSqrt

/-- The canonical Löwdin factor $S^{-1/2}$ is positive definite. -/
theorem posDef_lowdinFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (lowdinFactor hS).PosDef :=
  hS.posDef_invSqrt

/-- The canonical Löwdin factor $S^{-1/2}$ is invertible. -/
theorem isUnit_lowdinFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (lowdinFactor hS) :=
  hS.isUnit_invSqrt

/-- Congruence of $S$ by its Löwdin factor $Z = S^{-1/2}$ satisfies $Z S Z = I$. -/
theorem lowdinFactor_mul_self_mul_lowdinFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    lowdinFactor hS * S * lowdinFactor hS = 1 :=
  hS.invSqrt_mul_self_mul_invSqrt

/-- Squaring the Löwdin factor $Z = S^{-1/2}$ recovers $Z^2 = S^{-1}$. -/
theorem lowdinFactor_mul_lowdinFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    lowdinFactor hS * lowdinFactor hS = S⁻¹ :=
  hS.invSqrt_mul_invSqrt

/-- The canonical Löwdin factor $Z = S^{-1/2}$ satisfies `IsInvOverlapFactor S (lowdinFactor hS)`,
i.e., $Z^{\mathsf{T}} S Z = I$ and $Z Z^{\mathsf{T}} = S^{-1}$. -/
theorem isInvOverlapFactor_lowdinFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsInvOverlapFactor S (lowdinFactor hS) := by
  rw [isInvOverlapFactor_iff, (isSymm_lowdinFactor hS).eq]
  exact ⟨lowdinFactor_mul_self_mul_lowdinFactor hS, lowdinFactor_mul_lowdinFactor hS⟩

end LowdinFactor

/-! ### 4. Congruence Transformation to Standard Eigenvalue Form -/

section CongruenceTransform

/-- Orthogonalized Hamiltonian $H^{\perp} = Z^{\mathsf{T}} H Z$ in Eq. (11)
of `arXiv:2404.19163v1`. -/
def orthHamiltonian {n R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    (Z H : Matrix n n R) : Matrix n n R :=
  Zᵀ * H * Z

/-- Definitional unfolding of `orthHamiltonian`. -/
theorem orthHamiltonian_def {n R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    (Z H : Matrix n n R) :
    orthHamiltonian Z H = Zᵀ * H * Z := by
  rfl

/-- Orthogonalized eigenvector matrix $C^{\perp} = Z^{-1} C$ in Eq. (11)
of `arXiv:2404.19163v1`. -/
noncomputable def orthEigenvectors {n k R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (Z : Matrix n n R) (C : Matrix n k R) : Matrix n k R :=
  Z⁻¹ * C

/-- Definitional unfolding of `orthEigenvectors`. -/
theorem orthEigenvectors_def {n k R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (Z : Matrix n n R) (C : Matrix n k R) :
    orthEigenvectors Z C = Z⁻¹ * C := by
  rfl

/-- Back-transformation $Z C^{\perp} = C$ recovering the non-orthogonal eigenvectors from
$C^{\perp} = Z^{-1} C$ when $Z$ is invertible. -/
theorem mul_orthEigenvectors {n k R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {Z : Matrix n n R} (hZ : IsUnit Z) (C : Matrix n k R) :
    Z * orthEigenvectors Z C = C := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  rw [orthEigenvectors_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Z hZdet, Matrix.one_mul]

/-- Forward transformation $Z^{-1} (Z C^{\perp}) = C^{\perp}$ when $Z$ is invertible. -/
theorem orthEigenvectors_mul {n k R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {Z : Matrix n n R} (hZ : IsUnit Z) (C' : Matrix n k R) :
    orthEigenvectors Z (Z * C') = C' := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  rw [orthEigenvectors_def, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Z hZdet, Matrix.one_mul]

/-- Congruence transformation equivalence (Eq. (11)): when $Z$ is invertible and
$Z^{\mathsf{T}} S Z = I$, the generalized eigenvalue problem $H C = S C \boldsymbol{\epsilon}$ is
equivalent to the standard eigenvalue problem $H^{\perp} C^{\perp} = C^{\perp}
\boldsymbol{\epsilon}$ with $H^{\perp} = Z^{\mathsf{T}} H Z$ and $C^{\perp} = Z^{-1} C$. -/
theorem congruence_transform_iff {n k R : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] [CommRing R]
    {H S Z : Matrix n n R} {C : Matrix n k R} {ε : k → R}
    (hZ : IsUnit Z) (hZS : Zᵀ * S * Z = 1) :
    IsGenEigenpair H S C ε ↔
      IsGenEigenpair (orthHamiltonian Z H) 1 (orthEigenvectors Z C) ε := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hZTdet : IsUnit Zᵀ.det := by rw [Matrix.det_transpose]; exact hZdet
  have hZTS_eq : Zᵀ * S = Z⁻¹ := by
    calc Zᵀ * S
        = (Zᵀ * S) * (Z * Z⁻¹) := by rw [Matrix.mul_nonsing_inv Z hZdet, Matrix.mul_one]
      _ = (Zᵀ * S * Z) * Z⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Z⁻¹ := by rw [hZS, Matrix.one_mul]
  have hlhs : orthHamiltonian Z H * orthEigenvectors Z C = Zᵀ * (H * C) := by
    calc orthHamiltonian Z H * orthEigenvectors Z C
        = (Zᵀ * H * Z) * (Z⁻¹ * C) := by rw [orthHamiltonian_def, orthEigenvectors_def]
      _ = Zᵀ * H * (Z * Z⁻¹) * C := by simp only [Matrix.mul_assoc]
      _ = Zᵀ * (H * C) := by
        rw [Matrix.mul_nonsing_inv Z hZdet, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  have hrhs : (1 : Matrix n n R) * orthEigenvectors Z C * Matrix.diagonal ε =
      Zᵀ * (S * C * Matrix.diagonal ε) := by
    calc (1 : Matrix n n R) * orthEigenvectors Z C * Matrix.diagonal ε
        = Z⁻¹ * C * Matrix.diagonal ε := by rw [Matrix.one_mul, orthEigenvectors_def]
      _ = (Zᵀ * S) * C * Matrix.diagonal ε := by rw [hZTS_eq]
      _ = Zᵀ * (S * C * Matrix.diagonal ε) := by simp only [Matrix.mul_assoc]
  rw [isGenEigenpair_iff, isGenEigenpair_iff, hlhs, hrhs]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  calc H * C
      = (Zᵀ⁻¹ * Zᵀ) * (H * C) := by rw [Matrix.nonsing_inv_mul Zᵀ hZTdet, Matrix.one_mul]
    _ = Zᵀ⁻¹ * (Zᵀ * (H * C)) := by simp only [Matrix.mul_assoc]
    _ = Zᵀ⁻¹ * (Zᵀ * (S * C * Matrix.diagonal ε)) := by rw [h]
    _ = (Zᵀ⁻¹ * Zᵀ) * (S * C * Matrix.diagonal ε) := by simp only [Matrix.mul_assoc]
    _ = S * C * Matrix.diagonal ε := by rw [Matrix.nonsing_inv_mul Zᵀ hZTdet, Matrix.one_mul]

/-- Specialization of `congruence_transform_iff` when `IsInvOverlapFactor S Z` holds. -/
theorem congruence_transform_iff_of_isInvOverlapFactor {n k R : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] [CommRing R]
    {H S Z : Matrix n n R} {C : Matrix n k R} {ε : k → R}
    (hZS : IsInvOverlapFactor S Z) :
    IsGenEigenpair H S C ε ↔
      IsGenEigenpair (orthHamiltonian Z H) 1 (orthEigenvectors Z C) ε :=
  congruence_transform_iff hZS.isUnit_factor hZS.transpose_mul_self_mul_self

/-- Congruence transformation $H^{\perp} = Z^{\mathsf{T}} H Z$ preserves matrix symmetry. -/
theorem isSymm_orthHamiltonian {n R : Type*} [Fintype n] [CommSemiring R]
    {Z H : Matrix n n R} (hH : H.IsSymm) :
    (orthHamiltonian Z H).IsSymm := by
  rw [orthHamiltonian_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

/-- Congruence transformation $H^{\perp} = Z^{\mathsf{T}} H Z$ by an invertible real matrix $Z$
preserves positive definiteness. -/
theorem posDef_orthHamiltonian {n : Type*} [Fintype n] [DecidableEq n]
    {Z H : Matrix n n ℝ} (hH : H.PosDef) (hZ : IsUnit Z) :
    (orthHamiltonian Z H).PosDef := by
  have hZT : IsUnit Zᵀ :=
    (Matrix.isUnit_iff_isUnit_det Zᵀ).mpr (by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det Z).mp hZ)
  have hfull : (1 : Matrix n n ℝ).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    exact ⟨y, Matrix.one_mulVec y⟩
  have hZT_full : Zᵀ.HasFullRowRank := by
    simpa only [Matrix.one_mul] using hfull.mul_right_of_isUnit hZT
  simpa only [orthHamiltonian_def, Matrix.transpose_transpose] using
    hZT_full.posDef_mul_mul_transpose hH

/-- Specializing the congruence transformation equivalence to the canonical Löwdin factor
$Z = S^{-1/2}$ of a symmetric positive-definite overlap matrix $S \succ 0$. -/
theorem lowdin_congruence_transform_iff {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k]
    {H S : Matrix n n ℝ} (hS : S.PosDef) {C : Matrix n k ℝ} {ε : k → ℝ} :
    IsGenEigenpair H S C ε ↔
      IsGenEigenpair (orthHamiltonian (lowdinFactor hS) H) 1
        (orthEigenvectors (lowdinFactor hS) C) ε :=
  congruence_transform_iff_of_isInvOverlapFactor (isInvOverlapFactor_lowdinFactor hS)

/-- Transforming a symmetric Hamiltonian by the canonical Löwdin factor $S^{-1/2}$ yields a
symmetric standard Hamiltonian $H^{\perp}$. -/
theorem isSymm_lowdin_orthHamiltonian {n : Type*} [Fintype n] [DecidableEq n]
    {H S : Matrix n n ℝ} (hS : S.PosDef) (hH : H.IsSymm) :
    (orthHamiltonian (lowdinFactor hS) H).IsSymm :=
  isSymm_orthHamiltonian hH

/-- Transforming a positive-definite Hamiltonian by the canonical Löwdin factor $S^{-1/2}$
yields a positive-definite standard Hamiltonian $H^{\perp}$. -/
theorem posDef_lowdin_orthHamiltonian {n : Type*} [Fintype n] [DecidableEq n]
    {H S : Matrix n n ℝ} (hS : S.PosDef) (hH : H.PosDef) :
    (orthHamiltonian (lowdinFactor hS) H).PosDef :=
  posDef_orthHamiltonian hH (isUnit_lowdinFactor hS)

end CongruenceTransform

end Papers.arxiv_2404_19163
