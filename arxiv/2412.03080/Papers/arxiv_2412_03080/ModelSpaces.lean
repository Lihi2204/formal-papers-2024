module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import PaperLib.Geometry.SpaceForm.ModelMetric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ambient Model Spaces, Signature Matrices, and Intrinsic Geodesic Metrics

Ambient realizations of the $n$-dimensional Euclidean, spherical, and hyperbolic model spaces
$\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n \subseteq \mathbb{R}^{n+1}$ with signature matrix
$J_{n+1} = \mathrm{diag}(1, \dots, 1, \delta_X)$ and symmetric bilinear form
$\langle \mathbf{a}, \mathbf{b} \rangle = \mathbf{b}^T J_{n+1} \mathbf{a}$, $J_{n+1}$-orthonormal
frames, unified trigonometric functions $\sin_X$ and $\cos_X$, and the intrinsic geodesic metric,
properness, and ambient subspace topology equivalence on
`Papers.arxiv_2412_03080.ModelSpace`.

## Main declarations

* `Papers.arxiv_2412_03080.GeometryKind`, `Papers.arxiv_2412_03080.Ambient`,
  `Papers.arxiv_2412_03080.deltaSign`, `Papers.arxiv_2412_03080.gramMatrix`,
  `Papers.arxiv_2412_03080.ambientBilin`, `Papers.arxiv_2412_03080.IsJOrthonormal`,
  `Papers.arxiv_2412_03080.existsUnique_neg_col_of_isJOrthonormal`:
  three-geometry tag, ambient $\mathbb{R}^{n+1}$, signature matrix $J_{n+1}$, bilinear pairing,
  $J_{n+1}$-orthonormal matrices, and Sylvester's unique negative basis vector in $\mathbb{H}^n$.
* `Papers.arxiv_2412_03080.sinX`, `Papers.arxiv_2412_03080.cosX`,
  `Papers.arxiv_2412_03080.lever_law_algebraic_identity`,
  `Papers.arxiv_2412_03080.modelSet`, `Papers.arxiv_2412_03080.ModelSpace`,
  `Papers.arxiv_2412_03080.euclideanCoordEquiv`,
  `Papers.arxiv_2412_03080.sphereSpaceEquiv`,
  `Papers.arxiv_2412_03080.hyperbolicSpaceEquiv`,
  `Papers.arxiv_2412_03080.ModelSpace.isInducing_val`:
  unified $\sin_X, \cos_X$, embedded model spaces $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$,
  intrinsic geodesic `MetricSpace` and `ProperSpace` structures, isometric identifications with
  `EuclideanSpace`, `SpaceForm.SphereSpace`, and `SpaceForm.HyperbolicSpace`, and equivalence of
  intrinsic and ambient subspace topologies.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Section 2
  (`\label{section:models of spaces}`, lines 97–225, including `\label{distance1}`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Ambient Space, Signature Matrix, Bilinear Form, and $J$-Orthonormal Frames -/

/-- Tag selecting one of the three constant-curvature geometries: Euclidean ($\mathbb{E}^n$),
spherical ($\mathbb{S}^n$), or hyperbolic ($\mathbb{H}^n$). -/
inductive GeometryKind where
  /-- Euclidean geometry $\mathbb{E}^n$. -/
  | euclidean
  /-- Spherical geometry $\mathbb{S}^n$. -/
  | spherical
  /-- Hyperbolic geometry $\mathbb{H}^n$. -/
  | hyperbolic
  deriving DecidableEq, Repr

/-- The ambient Euclidean vector space $\mathbb{R}^{n+1}$ hosting $\mathbb{X}^n$. -/
abbrev Ambient (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- The $(n + 1)$-st coordinate signature $\delta_X \in \{1, -1\}$, equal to `1` for Euclidean and
spherical geometries and `-1` for hyperbolic geometry. -/
def deltaSign (G : GeometryKind) : ℝ :=
  match G with
  | .euclidean => 1
  | .spherical => 1
  | .hyperbolic => -1

theorem deltaSign_def (G : GeometryKind) :
    deltaSign G = match G with | .euclidean => 1 | .spherical => 1 | .hyperbolic => -1 := by rfl

@[simp, grind =] theorem deltaSign_euclidean : deltaSign .euclidean = 1 := by rfl
@[simp, grind =] theorem deltaSign_spherical : deltaSign .spherical = 1 := by rfl
@[simp, grind =] theorem deltaSign_hyperbolic : deltaSign .hyperbolic = -1 := by rfl

/-- In every geometry, $\delta_X^2 = 1$. -/
@[simp, grind =] theorem deltaSign_sq (G : GeometryKind) : deltaSign G ^ 2 = 1 := by
  cases G <;> norm_num

/-- Product form $\delta_X \cdot \delta_X = 1$. -/
@[simp, grind =] theorem deltaSign_mul_self (G : GeometryKind) :
    deltaSign G * deltaSign G = 1 := by
  cases G <;> norm_num

/-- In every geometry, $\delta_X \neq 0$. -/
theorem deltaSign_ne_zero (G : GeometryKind) : deltaSign G ≠ 0 := by
  cases G <;> norm_num

/-- Absolute value $|\delta_X| = 1$. -/
@[simp, grind =] theorem abs_deltaSign (G : GeometryKind) : |deltaSign G| = 1 := by
  cases G <;> norm_num

/-- The diagonal signature matrix $J_{n+1} = \mathrm{diag}(1, \dots, 1, \delta_X)$ on
$\mathrm{Fin}\,(n + 1)$. -/
def gramMatrix (G : GeometryKind) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) (deltaSign G))

theorem gramMatrix_def (G : GeometryKind) (n : ℕ) :
    gramMatrix G n = Matrix.diagonal (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) (deltaSign G)) := by rfl

@[simp, grind =] theorem gramMatrix_apply_castSucc_castSucc (G : GeometryKind) {n : ℕ}
    (i : Fin n) : gramMatrix G n i.castSucc i.castSucc = 1 := by
  simp [gramMatrix_def]

@[simp, grind =] theorem gramMatrix_apply_last_last (G : GeometryKind) (n : ℕ) :
    gramMatrix G n (Fin.last n) (Fin.last n) = deltaSign G := by
  simp [gramMatrix_def]

@[simp, grind =] theorem gramMatrix_apply_of_ne (G : GeometryKind) {n : ℕ}
    {i j : Fin (n + 1)} (hij : i ≠ j) : gramMatrix G n i j = 0 := by
  simp [gramMatrix_def, hij]

theorem gramMatrix_apply_same (G : GeometryKind) {n : ℕ} (i : Fin (n + 1)) :
    gramMatrix G n i i = Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ)
      (fun _ : Fin n ↦ (1 : ℝ)) (deltaSign G) i := by
  simp [gramMatrix_def]

/-- The signature matrix $J_{n+1}$ is symmetric. -/
@[simp, grind =] theorem transpose_gramMatrix (G : GeometryKind) (n : ℕ) :
    (gramMatrix G n)ᵀ = gramMatrix G n := by
  simp [gramMatrix_def]

/-- The signature matrix $J_{n+1}$ is an involution: $J_{n+1}^2 = I_{n+1}$. -/
@[simp, grind =] theorem gramMatrix_mul_self (G : GeometryKind) (n : ℕ) :
    gramMatrix G n * gramMatrix G n = 1 := by
  rw [gramMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro k; simp
  · simp [hij]

/-- For Euclidean and spherical geometries, $J_{n+1}$ is the identity matrix. -/
theorem gramMatrix_eq_one_of_ne_hyperbolic {G : GeometryKind} (hG : G ≠ .hyperbolic) (n : ℕ) :
    gramMatrix G n = 1 := by
  have hd : deltaSign G = 1 := by cases G <;> simp_all
  rw [gramMatrix_def, hd]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  · simp [hij]

/-- Determinant of the signature matrix: $\det J_{n+1} = \delta_X$. -/
@[simp, grind =] theorem det_gramMatrix (G : GeometryKind) (n : ℕ) :
    (gramMatrix G n).det = deltaSign G := by
  rw [gramMatrix_def, Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp

/-- The ambient symmetric bilinear form
$\langle \mathbf{a}, \mathbf{b} \rangle = \sum_{i < n} a_i b_i + \delta_X a_{n+1} b_{n+1}$ on
`Ambient n`. -/
def ambientBilin (G : GeometryKind) (n : ℕ) : Ambient n →ₗ[ℝ] Ambient n →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b ↦
        (∑ i : Fin n, a i.castSucc * b i.castSucc) + deltaSign G * (a (Fin.last n) * b (Fin.last n))
      map_add' := fun b₁ b₂ ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r b ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ i : Fin n, a i.castSucc * (r * b i.castSucc) =
            r * ∑ i : Fin n, a i.castSucc * b i.castSucc := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]; ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply]
    ring
  map_smul' r a := LinearMap.ext fun b ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply]
    have hsum : ∑ i : Fin n, (r * a i.castSucc) * b i.castSucc =
        r * ∑ i : Fin n, a i.castSucc * b i.castSucc := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring

theorem ambientBilin_def (G : GeometryKind) {n : ℕ} (a b : Ambient n) :
    ambientBilin G n a b =
      (∑ i : Fin n, a i.castSucc * b i.castSucc) +
        deltaSign G * (a (Fin.last n) * b (Fin.last n)) := by rfl

@[simp, grind =] theorem ambientBilin_apply (G : GeometryKind) {n : ℕ} (a b : Ambient n) :
    ambientBilin G n a b =
      (∑ i : Fin n, a i.castSucc * b i.castSucc) +
        deltaSign G * (a (Fin.last n) * b (Fin.last n)) := by rfl

/-- Matrix-vector representation $\langle \mathbf{a}, \mathbf{b} \rangle = \mathbf{b}^T J_{n+1}
\mathbf{a}$. -/
theorem ambientBilin_eq_dotProduct_mulVec (G : GeometryKind) {n : ℕ} (a b : Ambient n) :
    ambientBilin G n a b =
      dotProduct (WithLp.ofLp b) (gramMatrix G n *ᵥ WithLp.ofLp a) := by
  rw [ambientBilin_apply, dotProduct, Fin.sum_univ_castSucc]
  simp only [gramMatrix_def, Matrix.mulVec_diagonal, Fin.snoc_castSucc, one_mul, Fin.snoc_last]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · ring

/-- Symmetry of the ambient bilinear form: $\langle \mathbf{a}, \mathbf{b} \rangle =
\langle \mathbf{b}, \mathbf{a} \rangle$. -/
theorem ambientBilin_comm (G : GeometryKind) {n : ℕ} (a b : Ambient n) :
    ambientBilin G n a b = ambientBilin G n b a := by
  simp only [ambientBilin_apply, mul_comm]

/-- Nondegeneracy of the ambient bilinear form: $\forall \mathbf{b},\, \langle \mathbf{a},
\mathbf{b} \rangle = 0 \iff \mathbf{a} = 0$. -/
theorem ambientBilin_eq_zero_forall_iff (G : GeometryKind) {n : ℕ} (a : Ambient n) :
    (∀ b : Ambient n, ambientBilin G n a b = 0) ↔ a = 0 := by
  constructor
  · intro h
    ext i
    refine Fin.lastCases ?_ ?_ i
    · have hlast := h (WithLp.toLp 2 (Pi.single (Fin.last n) 1))
      rw [ambientBilin_apply] at hlast
      simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne (Fin.castSucc_ne_last _),
        mul_zero, Finset.sum_const_zero, zero_add, mul_eq_zero] at hlast
      exact hlast.resolve_left (deltaSign_ne_zero G)
    · intro k
      have hk := h (WithLp.toLp 2 (Pi.single k.castSucc 1))
      rw [ambientBilin_apply] at hk
      simp only [Pi.single_eq_of_ne (Fin.castSucc_ne_last k).symm, mul_zero, add_zero] at hk
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by
          have hne : j.castSucc ≠ k.castSucc := fun hc ↦ hjk (Fin.castSucc_inj.mp hc)
          simp [Pi.single_eq_of_ne hne])
        (fun hk' ↦ False.elim (hk' (Finset.mem_univ k)))] at hk
      simpa using hk
  · rintro rfl b
    simp

/-- For Euclidean and spherical geometries, `ambientBilin G n` agrees with the standard Euclidean
inner product on `Ambient n`. -/
theorem ambientBilin_eq_inner_of_ne_hyperbolic {G : GeometryKind} (hG : G ≠ .hyperbolic) {n : ℕ}
    (a b : Ambient n) : ambientBilin G n a b = ⟪a, b⟫ := by
  have hd : deltaSign G = 1 := by cases G <;> simp_all
  rw [ambientBilin_apply, hd, one_mul, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [mul_comm]

/-- In Euclidean geometry, `ambientBilin .euclidean n` equals the standard Euclidean inner
product. -/
@[grind =] theorem ambientBilin_euclidean {n : ℕ} (a b : Ambient n) :
    ambientBilin .euclidean n a b = ⟪a, b⟫ :=
  ambientBilin_eq_inner_of_ne_hyperbolic (by decide) a b

/-- In spherical geometry, `ambientBilin .spherical n` equals the standard Euclidean inner
product. -/
@[grind =] theorem ambientBilin_spherical {n : ℕ} (a b : Ambient n) :
    ambientBilin .spherical n a b = ⟪a, b⟫ :=
  ambientBilin_eq_inner_of_ne_hyperbolic (by decide) a b

/-- Polarization identity for `ambientBilin` on a sum:
$\langle \mathbf{a} + \mathbf{b}, \mathbf{a} + \mathbf{b} \rangle =
\langle \mathbf{a}, \mathbf{a} \rangle + \langle \mathbf{b}, \mathbf{b} \rangle +
2 \langle \mathbf{a}, \mathbf{b} \rangle$. -/
theorem ambientBilin_add_self (G : GeometryKind) {n : ℕ} (a b : Ambient n) :
    ambientBilin G n (a + b) (a + b) =
      ambientBilin G n a a + ambientBilin G n b b + 2 * ambientBilin G n a b := by
  simp only [map_add, LinearMap.add_apply, ambientBilin_comm G b a]
  ring

/-- Column extraction `colVec F j` viewing column `j` of an $(n+1) \times (n+1)$ matrix `F` as a
vector in `Ambient n`. -/
def colVec {n : ℕ} (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) : Ambient n :=
  WithLp.toLp 2 (fun i ↦ F i j)

theorem colVec_def {n : ℕ} (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) :
    colVec F j = WithLp.toLp 2 (fun i ↦ F i j) := by rfl

@[simp, grind =] theorem colVec_apply {n : ℕ} (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j i : Fin (n + 1)) : colVec F j i = F i j := by rfl

/-- A square matrix $F \in M_{n+1}(\mathbb{R})$ is $J_{n+1}$-orthonormal (Eq. (1)) if
$F^T J_{n+1} F = J_{n+1}$. -/
def IsJOrthonormal (G : GeometryKind) {n : ℕ}
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  Fᵀ * gramMatrix G n * F = gramMatrix G n

theorem isJOrthonormal_def (G : GeometryKind) {n : ℕ}
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsJOrthonormal G F ↔ Fᵀ * gramMatrix G n * F = gramMatrix G n := Iff.rfl

/-- Columnwise characterization of $J_{n+1}$-orthonormality: $F^T J_{n+1} F = J_{n+1}$ if and only
if $\langle \mathbf{v}_i, \mathbf{v}_j \rangle = (J_{n+1})_{ij}$ for all $i, j$. -/
theorem isJOrthonormal_iff_cols (G : GeometryKind) {n : ℕ}
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsJOrthonormal G F ↔
      ∀ i j : Fin (n + 1), ambientBilin G n (colVec F i) (colVec F j) = gramMatrix G n i j := by
  rw [isJOrthonormal_def, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [ambientBilin_comm, ambientBilin_eq_dotProduct_mulVec]
  suffices h : (Fᵀ * gramMatrix G n * F) i j =
      dotProduct (WithLp.ofLp (colVec F i)) (gramMatrix G n *ᵥ WithLp.ofLp (colVec F j)) by
    rw [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, colVec_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- If $F$ is $J_{n+1}$-orthonormal, then $(F^T J_{n+1})(F J_{n+1}) = I_{n+1}$. -/
theorem transpose_mul_gramMatrix_mul_mul_gramMatrix {G : GeometryKind} {n : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F) :
    (Fᵀ * gramMatrix G n) * (F * gramMatrix G n) = 1 := by
  rw [isJOrthonormal_def] at hF
  calc (Fᵀ * gramMatrix G n) * (F * gramMatrix G n)
      = (Fᵀ * gramMatrix G n * F) * gramMatrix G n := by simp [Matrix.mul_assoc]
    _ = gramMatrix G n * gramMatrix G n := by rw [hF]
    _ = 1 := gramMatrix_mul_self G n

/-- If $F$ is $J_{n+1}$-orthonormal, then $(F J_{n+1})(F^T J_{n+1}) = I_{n+1}$. -/
theorem mul_gramMatrix_mul_transpose_mul_gramMatrix {G : GeometryKind} {n : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F) :
    (F * gramMatrix G n) * (Fᵀ * gramMatrix G n) = 1 :=
  mul_eq_one_comm.mpr (transpose_mul_gramMatrix_mul_mul_gramMatrix hF)

/-- Dual $J_{n+1}$-orthonormality relation: if $F^T J_{n+1} F = J_{n+1}$, then
$F J_{n+1} F^T = J_{n+1}$. -/
theorem mul_gramMatrix_mul_transpose_of_isJOrthonormal {G : GeometryKind} {n : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F) :
    F * gramMatrix G n * Fᵀ = gramMatrix G n := by
  calc F * gramMatrix G n * Fᵀ
      = ((F * gramMatrix G n) * (Fᵀ * gramMatrix G n)) * gramMatrix G n := by
          simp [Matrix.mul_assoc]
    _ = 1 * gramMatrix G n := by rw [mul_gramMatrix_mul_transpose_mul_gramMatrix hF]
    _ = gramMatrix G n := Matrix.one_mul _

/-- Every $J_{n+1}$-orthonormal matrix preserves `ambientBilin` under `mulVec`. -/
theorem ambientBilin_mulVec_of_isJOrthonormal {G : GeometryKind} {n : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F) (a b : Ambient n) :
    ambientBilin G n (WithLp.toLp 2 (F *ᵥ WithLp.ofLp a))
      (WithLp.toLp 2 (F *ᵥ WithLp.ofLp b)) = ambientBilin G n a b := by
  rw [isJOrthonormal_def] at hF
  rw [ambientBilin_eq_dotProduct_mulVec, ambientBilin_eq_dotProduct_mulVec]
  change dotProduct (F *ᵥ WithLp.ofLp b) (gramMatrix G n *ᵥ (F *ᵥ WithLp.ofLp a)) =
    dotProduct (WithLp.ofLp b) (gramMatrix G n *ᵥ WithLp.ofLp a)
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hF]

/-- Squared determinant of a $J_{n+1}$-orthonormal matrix equals $1$. -/
theorem det_sq_eq_one_of_isJOrthonormal {G : GeometryKind} {n : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F) :
    F.det ^ 2 = 1 := by
  rw [isJOrthonormal_def] at hF
  have hdet := congrArg Matrix.det hF
  simp only [Matrix.det_mul, Matrix.det_transpose, det_gramMatrix] at hdet
  have h1 : F.det * deltaSign G * F.det = deltaSign G * F.det ^ 2 := by ring
  rw [h1] at hdet
  exact mul_left_cancel₀ (deltaSign_ne_zero G) (by linarith)

/-- Columns of any $J_{n+1}$-orthonormal matrix are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_cols_of_isJOrthonormal {G : GeometryKind} {n : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F) :
    LinearIndependent ℝ (colVec F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := congrArg (fun x ↦ ambientBilin G n x (colVec F j)) hc
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply] at hj
  rw [Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [(isJOrthonormal_iff_cols G F).mp hF i j, gramMatrix_apply_of_ne G hij,
      mul_zero])
    (fun hj' ↦ False.elim (hj' (Finset.mem_univ j)))] at hj
  rw [(isJOrthonormal_iff_cols G F).mp hF j j] at hj
  have hne : gramMatrix G n j j ≠ 0 := by
    refine Fin.lastCases ?_ ?_ j
    · simp [deltaSign_ne_zero G]
    · intro k; simp
  exact (mul_eq_zero.mp hj).resolve_right hne

/-- **Sylvester inertia property for $J_{n+1}$-orthonormal bases in $\mathbb{H}^n$**: for any
$F \in M_{n+1}(\mathbb{R})$ satisfying `IsJOrthonormal .hyperbolic F`, there is a unique column
index `k` whose column vector is negative ($\langle \mathbf{v}_k, \mathbf{v}_k \rangle < 0$),
namely `k = Fin.last n`, while all other columns are positive unit vectors. -/
theorem existsUnique_neg_col_of_isJOrthonormal {n : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal .hyperbolic F) :
    ∃! k : Fin (n + 1), ambientBilin .hyperbolic n (colVec F k) (colVec F k) < 0 := by
  have hcols := (isJOrthonormal_iff_cols .hyperbolic F).mp hF
  refine ⟨Fin.last n, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [hcols (Fin.last n) (Fin.last n), gramMatrix_apply_last_last]
    norm_num
  · dsimp only at hk
    revert hk
    refine Fin.lastCases (fun _ ↦ rfl) (fun i hk ↦ ?_) k
    rw [hcols i.castSucc i.castSucc, gramMatrix_apply_castSucc_castSucc] at hk
    linarith

/-! ### 2. Embedded Spaces $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$, $\sin_X$/$\cos_X$, and
Intrinsic Geodesic Metric -/

/-- Unified generalized sine $\sin_X(x)$ equal to $x$, $\sin x$, and $\sinh x$ for Euclidean,
spherical, and hyperbolic geometries respectively. -/
def sinX (G : GeometryKind) (x : ℝ) : ℝ :=
  match G with
  | .euclidean => x
  | .spherical => Real.sin x
  | .hyperbolic => Real.sinh x

theorem sinX_def (G : GeometryKind) (x : ℝ) :
    sinX G x =
      match G with
      | .euclidean => x
      | .spherical => Real.sin x
      | .hyperbolic => Real.sinh x := by rfl

@[simp, grind =] theorem sinX_euclidean (x : ℝ) : sinX .euclidean x = x := by rfl
@[simp, grind =] theorem sinX_spherical (x : ℝ) : sinX .spherical x = Real.sin x := by rfl
@[simp, grind =] theorem sinX_hyperbolic (x : ℝ) : sinX .hyperbolic x = Real.sinh x := by rfl

@[simp, grind =] theorem sinX_zero (G : GeometryKind) : sinX G 0 = 0 := by
  cases G <;> simp

@[simp, grind =] theorem sinX_neg (G : GeometryKind) (x : ℝ) : sinX G (-x) = -sinX G x := by
  cases G <;> simp

/-- Unified generalized cosine $\cos_X(x)$ equal to $1$, $\cos x$, and $\cosh x$ for Euclidean,
spherical, and hyperbolic geometries respectively. -/
def cosX (G : GeometryKind) (x : ℝ) : ℝ :=
  match G with
  | .euclidean => 1
  | .spherical => Real.cos x
  | .hyperbolic => Real.cosh x

theorem cosX_def (G : GeometryKind) (x : ℝ) :
    cosX G x =
      match G with
      | .euclidean => 1
      | .spherical => Real.cos x
      | .hyperbolic => Real.cosh x := by rfl

@[simp, grind =] theorem cosX_euclidean (x : ℝ) : cosX .euclidean x = 1 := by rfl
@[simp, grind =] theorem cosX_spherical (x : ℝ) : cosX .spherical x = Real.cos x := by rfl
@[simp, grind =] theorem cosX_hyperbolic (x : ℝ) : cosX .hyperbolic x = Real.cosh x := by rfl

@[simp, grind =] theorem cosX_zero (G : GeometryKind) : cosX G 0 = 1 := by
  cases G <;> simp

@[simp, grind =] theorem cosX_neg (G : GeometryKind) (x : ℝ) : cosX G (-x) = cosX G x := by
  cases G <;> simp

/-- Derivative of $\sin_X(x)$ is $\cos_X(x)$ in all three geometries. -/
theorem hasDerivAt_sinX (G : GeometryKind) (x : ℝ) : HasDerivAt (sinX G) (cosX G x) x := by
  cases G
  · change HasDerivAt (fun y : ℝ ↦ y) 1 x
    exact hasDerivAt_id x
  · exact Real.hasDerivAt_sin x
  · exact Real.hasDerivAt_sinh x

/-- Derivative of $\cos_X(x)$ is $-\delta_X \sin_X(x)$ when $G \neq \mathrm{.euclidean}$. -/
theorem hasDerivAt_cosX_of_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean) (x : ℝ) :
    HasDerivAt (cosX G) (-deltaSign G * sinX G x) x := by
  cases G
  · exact False.elim (hG rfl)
  · change HasDerivAt Real.cos (-1 * Real.sin x) x
    simpa using Real.hasDerivAt_cos x
  · change HasDerivAt Real.cosh (-(-1) * Real.sinh x) x
    simpa using Real.hasDerivAt_cosh x

/-- Non-Euclidean Pythagorean identity $\cos_X(x)^2 + \delta_X \sin_X(x)^2 = 1$ for
$\mathbb{S}^n$ and $\mathbb{H}^n$. -/
theorem cosX_sq_add_deltaSign_mul_sinX_sq {G : GeometryKind} (hG : G ≠ .euclidean) (x : ℝ) :
    cosX G x ^ 2 + deltaSign G * sinX G x ^ 2 = 1 := by
  cases G
  · exact False.elim (hG rfl)
  · simp [Real.cos_sq_add_sin_sq]
  · have h := Real.cosh_sq_sub_sinh_sq x
    simp only [cosX_hyperbolic, deltaSign_hyperbolic, sinX_hyperbolic]
    linarith

/-- Non-Euclidean addition formula $\cos_X(x + y) = \cos_X x \cos_X y - \delta_X \sin_X x \sin_X y$
for $\mathbb{S}^n$ and $\mathbb{H}^n$. -/
theorem cosX_add_of_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean) (x y : ℝ) :
    cosX G (x + y) = cosX G x * cosX G y - deltaSign G * (sinX G x * sinX G y) := by
  cases G
  · exact False.elim (hG rfl)
  · simp [Real.cos_add]
  · have h := Real.cosh_add x y
    simp only [cosX_hyperbolic, deltaSign_hyperbolic, sinX_hyperbolic]
    linarith

/-- **Non-Euclidean lever-law algebraic identity**: for $G \neq \mathrm{.euclidean}$,
$m_1^2 + m_2^2 + 2 m_1 m_2 \cos_X(d_1 + d_2) - (m_1 \cos_X d_1 + m_2 \cos_X d_2)^2
= \delta_X (m_1 \sin_X d_1 - m_2 \sin_X d_2)^2$. -/
theorem lever_law_algebraic_identity {G : GeometryKind} (hG : G ≠ .euclidean)
    (m1 m2 d1 d2 : ℝ) :
    m1 ^ 2 + m2 ^ 2 + 2 * m1 * m2 * cosX G (d1 + d2) -
        (m1 * cosX G d1 + m2 * cosX G d2) ^ 2 =
      deltaSign G * (m1 * sinX G d1 - m2 * sinX G d2) ^ 2 := by
  have hp1 := cosX_sq_add_deltaSign_mul_sinX_sq hG d1
  have hp2 := cosX_sq_add_deltaSign_mul_sinX_sq hG d2
  rw [cosX_add_of_ne_euclidean hG d1 d2]
  linear_combination (-m1 ^ 2) * hp1 + (-m2 ^ 2) * hp2

/-- Continuity of $\sin_X$. -/
theorem continuous_sinX (G : GeometryKind) : Continuous (sinX G) := by
  cases G
  · exact continuous_id
  · exact Real.continuous_sin
  · exact Real.continuous_sinh

/-- Continuity of $\cos_X$. -/
theorem continuous_cosX (G : GeometryKind) : Continuous (cosX G) := by
  cases G
  · exact continuous_const
  · exact Real.continuous_cos
  · exact Real.continuous_cosh

/-- Subset `modelSet G n ⊆ Ambient n` realizing $\mathbb{E}^n$, $\mathbb{S}^n$, and $\mathbb{H}^n$
inside $\mathbb{R}^{n+1}$. -/
def modelSet (G : GeometryKind) (n : ℕ) : Set (Ambient n) :=
  match G with
  | .euclidean => {r | r (Fin.last n) = 1}
  | .spherical => {r | ambientBilin .spherical n r r = 1}
  | .hyperbolic => {r | ambientBilin .hyperbolic n r r = -1 ∧ 0 < r (Fin.last n)}

theorem modelSet_def (G : GeometryKind) (n : ℕ) :
    modelSet G n =
      match G with
      | .euclidean => {r | r (Fin.last n) = 1}
      | .spherical => {r | ambientBilin .spherical n r r = 1}
      | .hyperbolic => {r | ambientBilin .hyperbolic n r r = -1 ∧ 0 < r (Fin.last n)} := by rfl

@[simp, grind =] theorem mem_modelSet_euclidean {n : ℕ} {r : Ambient n} :
    r ∈ modelSet .euclidean n ↔ r (Fin.last n) = 1 := Iff.rfl

@[simp, grind =] theorem mem_modelSet_spherical {n : ℕ} {r : Ambient n} :
    r ∈ modelSet .spherical n ↔ ambientBilin .spherical n r r = 1 := Iff.rfl

@[simp, grind =] theorem mem_modelSet_hyperbolic {n : ℕ} {r : Ambient n} :
    r ∈ modelSet .hyperbolic n ↔
      ambientBilin .hyperbolic n r r = -1 ∧ 0 < r (Fin.last n) := Iff.rfl

/-- On $\mathbb{S}^n$, membership in `modelSet .spherical n` is equivalent to `‖r‖ = 1`. -/
theorem mem_modelSet_spherical_iff_norm {n : ℕ} {r : Ambient n} :
    r ∈ modelSet .spherical n ↔ ‖r‖ = 1 := by
  rw [mem_modelSet_spherical, ambientBilin_spherical, real_inner_self_eq_norm_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg r], fun h ↦ by rw [h, one_pow]⟩

/-- The embedded model space $\mathbb{X}^n$ ($\mathbb{E}^n$, $\mathbb{S}^n$, or $\mathbb{H}^n$) as
a structure bundling its ambient position vector `val : Ambient n`. -/
@[ext]
structure ModelSpace (G : GeometryKind) (n : ℕ) where
  /-- Ambient position vector in $\mathbb{R}^{n+1}$. -/
  val : Ambient n
  /-- Proof that `val` lies on $\mathbb{X}^n \subseteq \mathbb{R}^{n+1}$. -/
  property : val ∈ modelSet G n

namespace ModelSpace

variable {G : GeometryKind} {n : ℕ}

/-- Canonical basepoint $\mathbf{e}_{n+1} = (0, \dots, 0, 1) \in \mathbb{X}^n$. -/
def basePoint (G : GeometryKind) (n : ℕ) : ModelSpace G n where
  val := EuclideanSpace.single (Fin.last n) 1
  property := by
    cases G
    · simp [modelSet_def]
    · rw [mem_modelSet_spherical_iff_norm]; simp
    · rw [mem_modelSet_hyperbolic, ambientBilin_apply]
      have h0 : ∀ i : Fin n,
          (EuclideanSpace.single (Fin.last n) (1 : ℝ) : Ambient n) i.castSucc = 0 := fun i ↦ by
        simp [Fin.castSucc_ne_last i]
      have h1 : (EuclideanSpace.single (Fin.last n) (1 : ℝ) : Ambient n) (Fin.last n) = 1 := by
        simp
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, zero_mul], h1]
      norm_num

theorem basePoint_def (G : GeometryKind) (n : ℕ) :
    (basePoint G n).val = EuclideanSpace.single (Fin.last n) 1 := by rfl

@[simp, grind =] theorem val_basePoint (G : GeometryKind) (n : ℕ) :
    (basePoint G n).val = EuclideanSpace.single (Fin.last n) 1 := by rfl

/-- Every `ModelSpace G n` is inhabited via `basePoint G n`. -/
instance instInhabited (G : GeometryKind) (n : ℕ) : Inhabited (ModelSpace G n) :=
  ⟨basePoint G n⟩

/-- The ambient vector of every point in `ModelSpace G n` is nonzero. -/
theorem val_ne_zero (p : ModelSpace G n) : p.val ≠ 0 := by
  intro h0
  rcases p with ⟨r, hr⟩
  dsimp only at h0
  subst h0
  cases G
  · simp [modelSet_def] at hr
  · simp [modelSet_def] at hr
  · simp [modelSet_def] at hr

@[simp, grind =] theorem last_val_euclidean (p : ModelSpace .euclidean n) :
    p.val (Fin.last n) = 1 := p.property

/-- Every point of $\mathbb{S}^n$ has unit self-pairing under `ambientBilin`. -/
@[grind =] theorem ambientBilin_val_self_spherical (p : ModelSpace .spherical n) :
    ambientBilin .spherical n p.val p.val = 1 := p.property

@[simp, grind =] theorem norm_val_spherical (p : ModelSpace .spherical n) :
    ‖p.val‖ = 1 := mem_modelSet_spherical_iff_norm.mp p.property

/-- Every point of $\mathbb{H}^n$ has self-pairing `-1` under `ambientBilin`. -/
@[grind =] theorem ambientBilin_val_self_hyperbolic (p : ModelSpace .hyperbolic n) :
    ambientBilin .hyperbolic n p.val p.val = -1 := p.property.1

theorem last_val_pos_hyperbolic (p : ModelSpace .hyperbolic n) :
    0 < p.val (Fin.last n) := p.property.2

/-- Unified non-Euclidean normalization $\langle \mathbf{r}, \mathbf{r} \rangle = \delta_X$ for
$\mathbf{r} \in \mathbb{X}^n$ when $G \neq \mathrm{.euclidean}$. -/
theorem ambientBilin_val_self_of_ne_euclidean (hG : G ≠ .euclidean) (p : ModelSpace G n) :
    ambientBilin G n p.val p.val = deltaSign G := by
  cases G
  · exact False.elim (hG rfl)
  · exact p.ambientBilin_val_self_spherical
  · exact p.ambientBilin_val_self_hyperbolic

end ModelSpace

/-- Spatial coordinate projection `Ambient n → EuclideanSpace ℝ (Fin n)` dropping the last
coordinate. -/
def spatialCoords {n : ℕ} (v : Ambient n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ v i.castSucc)

theorem spatialCoords_def {n : ℕ} (v : Ambient n) :
    spatialCoords v = WithLp.toLp 2 (fun i : Fin n ↦ v i.castSucc) := by rfl

@[simp, grind =] theorem spatialCoords_apply {n : ℕ} (v : Ambient n) (i : Fin n) :
    spatialCoords v i = v i.castSucc := by rfl

/-- Squared norm decomposition on `Ambient n`:
`‖v‖ ^ 2 = ‖spatialCoords v‖ ^ 2 + v (Fin.last n) ^ 2`. -/
theorem norm_sq_ambient_eq {n : ℕ} (v : Ambient n) :
    ‖v‖ ^ 2 = ‖spatialCoords v‖ ^ 2 + v (Fin.last n) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Real.norm_eq_abs, sq_abs]

/-- Ambient `ambientBilin .hyperbolic n` equals `TauCeti.lorentzForm` under
`(last, spatialCoords)`. -/
theorem ambientBilin_hyperbolic_eq_lorentzForm {n : ℕ} (a b : Ambient n) :
    ambientBilin .hyperbolic n a b =
      TauCeti.lorentzForm (a (Fin.last n), spatialCoords a)
        (b (Fin.last n), spatialCoords b) := by
  rw [ambientBilin_apply, TauCeti.lorentzForm_apply, PiLp.inner_apply]
  simp only [deltaSign_hyperbolic, spatialCoords_apply, RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin n, a i.castSucc * b i.castSucc =
      ∑ i : Fin n, b i.castSucc * a i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum]
  ring

/-- Underlying coordinate equivalence `ModelSpace .euclidean n ≃ EuclideanSpace ℝ (Fin n)`. -/
def euclideanRawEquiv (n : ℕ) : ModelSpace .euclidean n ≃ EuclideanSpace ℝ (Fin n) where
  toFun p := spatialCoords p.val
  invFun x :=
    { val := WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ x i) (1 : ℝ))
      property := by simp [modelSet_def] }
  left_inv p := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [p.last_val_euclidean]
    · intro k; simp
  right_inv x := by ext i; simp

/-- Underlying equivalence `ModelSpace .spherical n ≃ SpaceForm.SphereSpace n 1`. -/
def sphereRawEquiv (n : ℕ) : ModelSpace .spherical n ≃ SpaceForm.SphereSpace n 1 where
  toFun p := ⟨⟨p.val, by rw [mem_sphere_zero_iff_norm]; exact p.norm_val_spherical⟩⟩
  invFun q := ⟨q.val.1, mem_modelSet_spherical_iff_norm.mpr q.norm_val⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma mem_hyperboloid_of_modelSpace {n : ℕ} (p : ModelSpace .hyperbolic n) :
    (p.val (Fin.last n), spatialCoords p.val) ∈
      TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) := by
  rw [TauCeti.mem_hyperboloid]
  refine ⟨p.last_val_pos_hyperbolic, ?_⟩
  have h := p.ambientBilin_val_self_hyperbolic
  rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self] at h
  linarith

private lemma mem_modelSet_hyperbolic_of_hyperboloid {n : ℕ}
    (q : SpaceForm.HyperbolicSpace n (-1)) :
    (WithLp.toLp 2 (Fin.snoc
      (fun i : Fin n ↦ (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 i)
      (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1) : Ambient n) ∈
      modelSet .hyperbolic n := by
  set v : Ambient n := WithLp.toLp 2 (Fin.snoc
    (fun i : Fin n ↦ (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 i)
    (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1)
  have hsp : spatialCoords v = (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 := by
    ext i; simp [v]
  have hlast : v (Fin.last n) = (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := by
    simp [v]
  rw [mem_modelSet_hyperbolic, ambientBilin_hyperbolic_eq_lorentzForm, hsp, hlast]
  refine ⟨TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one q.toHyperboloid, ?_⟩
  rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]
  exact q.val.time_pos

/-- Underlying equivalence `ModelSpace .hyperbolic n ≃ SpaceForm.HyperbolicSpace n (-1)`. -/
def hyperbolicRawEquiv (n : ℕ) :
    ModelSpace .hyperbolic n ≃ SpaceForm.HyperbolicSpace n (-1) where
  toFun p :=
    ⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
      ⟨(p.val (Fin.last n), spatialCoords p.val), mem_hyperboloid_of_modelSpace p⟩⟩
  invFun q := ⟨WithLp.toLp 2 (Fin.snoc
    (fun i : Fin n ↦ (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 i)
    (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1),
    mem_modelSet_hyperbolic_of_hyperboloid q⟩
  left_inv p := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [SpaceForm.HyperbolicSpace.toHyperboloid_def]
    · intro k; simp [SpaceForm.HyperbolicSpace.toHyperboloid_def]
  right_inv q :=
    SpaceForm.HyperbolicSpace.ext <| PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
      refine Prod.ext ?_ ?_
      · simp [SpaceForm.HyperbolicSpace.toHyperboloid_def]
      · ext i; simp [SpaceForm.HyperbolicSpace.toHyperboloid_def]

/-- Intrinsic geodesic `MetricSpace` structure on `ModelSpace G n`, induced across the canonical
bijections with `EuclideanSpace ℝ (Fin n)`, `SpaceForm.SphereSpace n 1`, and
`SpaceForm.HyperbolicSpace n (-1)`. -/
instance instMetricSpaceModelSpace (G : GeometryKind) (n : ℕ) :
    MetricSpace (ModelSpace G n) :=
  match G with
  | .euclidean => MetricSpace.induced (euclideanRawEquiv n) (euclideanRawEquiv n).injective
      inferInstance
  | .spherical => MetricSpace.induced (sphereRawEquiv n) (sphereRawEquiv n).injective
      inferInstance
  | .hyperbolic => MetricSpace.induced (hyperbolicRawEquiv n) (hyperbolicRawEquiv n).injective
      inferInstance

/-- Canonical isometric equivalence `ModelSpace .euclidean n ≃ᵢ EuclideanSpace ℝ (Fin n)`. -/
def euclideanCoordEquiv (n : ℕ) : ModelSpace .euclidean n ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toEquiv := euclideanRawEquiv n
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by rfl

@[simp, grind =] theorem euclideanCoordEquiv_apply {n : ℕ} (p : ModelSpace .euclidean n) :
    euclideanCoordEquiv n p = spatialCoords p.val := by rfl

@[simp, grind =] theorem val_euclideanCoordEquiv_symm_castSucc {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((euclideanCoordEquiv n).symm x).val i.castSucc = x i := by
  change (WithLp.toLp 2 (Fin.snoc (fun j : Fin n ↦ x j) (1 : ℝ)) : Ambient n) i.castSucc = x i
  simp

/-- The $(n + 1)$-st ambient coordinate of `(euclideanCoordEquiv n).symm x` is `1`. -/
@[grind =] theorem val_euclideanCoordEquiv_symm_last {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    ((euclideanCoordEquiv n).symm x).val (Fin.last n) = 1 :=
  ModelSpace.last_val_euclidean _

/-- Canonical isometric equivalence `ModelSpace .spherical n ≃ᵢ SpaceForm.SphereSpace n 1`. -/
def sphereSpaceEquiv (n : ℕ) : ModelSpace .spherical n ≃ᵢ SpaceForm.SphereSpace n 1 where
  toEquiv := sphereRawEquiv n
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by rfl

@[simp, grind =] theorem coe_val_sphereSpaceEquiv_apply {n : ℕ} (p : ModelSpace .spherical n) :
    ((sphereSpaceEquiv n p).val : Ambient n) = p.val := by rfl

@[simp, grind =] theorem val_sphereSpaceEquiv_symm_apply {n : ℕ}
    (q : SpaceForm.SphereSpace n 1) :
    ((sphereSpaceEquiv n).symm q).val = (q.val : Ambient n) := by rfl

/-- Canonical isometric equivalence `ModelSpace .hyperbolic n ≃ᵢ SpaceForm.HyperbolicSpace n (-1)`.
-/
def hyperbolicSpaceEquiv (n : ℕ) :
    ModelSpace .hyperbolic n ≃ᵢ SpaceForm.HyperbolicSpace n (-1) where
  toEquiv := hyperbolicRawEquiv n
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by rfl

@[simp, grind =] theorem coe_toHyperboloid_hyperbolicSpaceEquiv_apply {n : ℕ}
    (p : ModelSpace .hyperbolic n) :
    ((hyperbolicSpaceEquiv n p).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      (p.val (Fin.last n), spatialCoords p.val) := by
  simp [hyperbolicSpaceEquiv, hyperbolicRawEquiv, SpaceForm.HyperbolicSpace.toHyperboloid_def]

namespace ModelSpace

variable {n : ℕ}

/-- Euclidean distance formula on `ModelSpace .euclidean n`: `dist p q = ‖p.val - q.val‖`. -/
theorem dist_euclidean_eq (p q : ModelSpace .euclidean n) :
    dist p q = ‖p.val - q.val‖ := by
  rw [← (euclideanCoordEquiv n).dist_eq p q, euclideanCoordEquiv_apply, euclideanCoordEquiv_apply,
    dist_eq_norm]
  have hsq : ‖p.val - q.val‖ ^ 2 = ‖spatialCoords p.val - spatialCoords q.val‖ ^ 2 := by
    rw [norm_sq_ambient_eq (p.val - q.val)]
    have hlast : (p.val - q.val) (Fin.last n) = 0 := by
      simp [p.last_val_euclidean, q.last_val_euclidean]
    have hsp : spatialCoords (p.val - q.val) = spatialCoords p.val - spatialCoords q.val := by
      ext i; simp
    rw [hlast, hsp]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm

/-- Spherical distance formula on `ModelSpace .spherical n`:
`dist p q = Real.arccos (ambientBilin .spherical n p.val q.val)`. -/
theorem dist_spherical_eq (p q : ModelSpace .spherical n) :
    dist p q = Real.arccos (ambientBilin .spherical n p.val q.val) := by
  rw [← (sphereSpaceEquiv n).dist_eq p q, SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one,
    Real.sqrt_one, div_one, coe_val_sphereSpaceEquiv_apply, coe_val_sphereSpaceEquiv_apply,
    ambientBilin_spherical]

/-- Spherical distance equals the unoriented angle `InnerProductGeometry.angle p.val q.val`. -/
theorem dist_spherical_eq_angle (p q : ModelSpace .spherical n) :
    dist p q = InnerProductGeometry.angle p.val q.val := by
  rw [dist_spherical_eq, ambientBilin_spherical, InnerProductGeometry.angle,
    p.norm_val_spherical, q.norm_val_spherical, mul_one, div_one]

/-- Spherical cosine law:
$\cos d(\mathbf{p}, \mathbf{q}) = \langle \mathbf{p}, \mathbf{q} \rangle$. -/
@[simp, grind =] theorem cos_dist_spherical (p q : ModelSpace .spherical n) :
    Real.cos (dist p q) = ambientBilin .spherical n p.val q.val := by
  rw [← (sphereSpaceEquiv n).dist_eq p q]
  have h := SpaceForm.SphereSpace.cos_sqrt_mul_dist zero_lt_one
    (sphereSpaceEquiv n p) (sphereSpaceEquiv n q)
  rwa [Real.sqrt_one, one_mul, coe_val_sphereSpaceEquiv_apply, coe_val_sphereSpaceEquiv_apply,
    ← ambientBilin_spherical] at h

/-- Spherical distance lies in $[0, \pi]$. -/
theorem dist_spherical_mem_Icc (p q : ModelSpace .spherical n) :
    dist p q ∈ Icc 0 Real.pi := by
  refine ⟨dist_nonneg, ?_⟩
  rw [← (sphereSpaceEquiv n).dist_eq p q]
  simpa using SpaceForm.SphereSpace.dist_le_pi_div_sqrt zero_lt_one
    (sphereSpaceEquiv n p) (sphereSpaceEquiv n q)

/-- Hyperbolic cosine law:
$\cosh d(\mathbf{p}, \mathbf{q}) = -\langle \mathbf{p}, \mathbf{q} \rangle$. -/
@[simp, grind =] theorem cosh_dist_hyperbolic (p q : ModelSpace .hyperbolic n) :
    Real.cosh (dist p q) = -ambientBilin .hyperbolic n p.val q.val := by
  rw [← (hyperbolicSpaceEquiv n).dist_eq p q]
  have h := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0)
    (hyperbolicSpaceEquiv n p) (hyperbolicSpaceEquiv n q)
  rw [neg_neg, Real.sqrt_one, one_mul, coe_toHyperboloid_hyperbolicSpaceEquiv_apply,
    coe_toHyperboloid_hyperbolicSpaceEquiv_apply, ← ambientBilin_hyperbolic_eq_lorentzForm] at h
  exact h

/-- Hyperbolic distance formula on `ModelSpace .hyperbolic n`:
`dist p q = Real.arcosh (-ambientBilin .hyperbolic n p.val q.val)`. -/
theorem dist_hyperbolic_eq (p q : ModelSpace .hyperbolic n) :
    dist p q = Real.arcosh (-ambientBilin .hyperbolic n p.val q.val) := by
  rw [← cosh_dist_hyperbolic, Real.arcosh_cosh dist_nonneg]

/-- Unified non-Euclidean cosine distance law: for $G \neq \mathrm{.euclidean}$,
$\cos_X d(\mathbf{p}, \mathbf{q}) = \delta_X \langle \mathbf{p}, \mathbf{q} \rangle$. -/
theorem cosX_dist_of_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    (p q : ModelSpace G n) :
    cosX G (dist p q) = deltaSign G * ambientBilin G n p.val q.val := by
  cases G
  · exact False.elim (hG rfl)
  · simp [cos_dist_spherical]
  · simp [cosh_dist_hyperbolic]

/-- Reversed Cauchy–Schwarz inequality on `ModelSpace .hyperbolic n`:
$\langle \mathbf{p}, \mathbf{q} \rangle \le -1$. -/
theorem ambientBilin_hyperbolic_le_neg_one (p q : ModelSpace .hyperbolic n) :
    ambientBilin .hyperbolic n p.val q.val ≤ -1 := by
  have h := Real.one_le_cosh (dist p q)
  rw [cosh_dist_hyperbolic] at h
  linarith

private lemma properSpace_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y] (e : X ≃ᵢ Y) : ProperSpace X where
  isCompact_closedBall x r := by
    have heq : closedBall x r = e.symm '' closedBall (e x) r := by
      ext z
      simp only [mem_closedBall, mem_image]
      constructor
      · intro hz; exact ⟨e z, by rwa [e.dist_eq], e.symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩; rwa [← e.dist_eq, e.apply_symm_apply]
    rw [heq]
    exact (isCompact_closedBall (e x) r).image e.symm.continuous

/-- `ModelSpace .spherical n` is compact. -/
instance instCompactSpaceSpherical (n : ℕ) : CompactSpace (ModelSpace .spherical n) :=
  (sphereSpaceEquiv n).toHomeomorph.symm.compactSpace

/-- Every `ModelSpace G n` is a `ProperSpace` under its intrinsic geodesic metric. -/
instance instProperSpace (G : GeometryKind) (n : ℕ) : ProperSpace (ModelSpace G n) :=
  match G with
  | .euclidean => properSpace_of_isometryEquiv (euclideanCoordEquiv n)
  | .spherical => inferInstance
  | .hyperbolic => properSpace_of_isometryEquiv (hyperbolicSpaceEquiv n)

/-- Every `ModelSpace G n` has a second-countable topology. -/
instance instSecondCountableTopology (G : GeometryKind) (n : ℕ) :
    SecondCountableTopology (ModelSpace G n) :=
  match G with
  | .euclidean => (euclideanCoordEquiv n).toHomeomorph.isInducing.secondCountableTopology
  | .spherical => (sphereSpaceEquiv n).toHomeomorph.isInducing.secondCountableTopology
  | .hyperbolic => (hyperbolicSpaceEquiv n).toHomeomorph.isInducing.secondCountableTopology

/-- Borel measurable space on `ModelSpace G n`. -/
instance instMeasurableSpace (G : GeometryKind) (n : ℕ) : MeasurableSpace (ModelSpace G n) :=
  borel (ModelSpace G n)

/-- `ModelSpace G n` is a Borel space. -/
instance instBorelSpace (G : GeometryKind) (n : ℕ) : BorelSpace (ModelSpace G n) := ⟨rfl⟩

/-- **Topology equivalence theorem**: the ambient position map
`ModelSpace.val : ModelSpace G n → Ambient n` is topologically inducing (`IsInducing`), so the
intrinsic geodesic metric topology on $\mathbb{X}^n$ coincides with the subspace topology inherited
from $\mathbb{R}^{n+1}$. -/
theorem isInducing_val {G : GeometryKind} {n : ℕ} :
    IsInducing (ModelSpace.val : ModelSpace G n → Ambient n) := by
  cases G
  · have hiso : Isometry (ModelSpace.val : ModelSpace .euclidean n → Ambient n) :=
      Isometry.of_dist_eq fun p q ↦ by rw [dist_eq_norm, dist_euclidean_eq]
    exact hiso.isClosedEmbedding.isInducing
  · have hcomp : (ModelSpace.val : ModelSpace .spherical n → Ambient n) =
        Subtype.val ∘ SpaceForm.SphereSpace.toSphereHomeomorph n 1 ∘ sphereSpaceEquiv n := by
      ext p i; simp
    rw [hcomp]
    exact IsInducing.subtypeVal.comp
      ((SpaceForm.SphereSpace.toSphereHomeomorph n 1).isInducing.comp
        (sphereSpaceEquiv n).isometry.isClosedEmbedding.isInducing)
  · refine isInducing_iff_nhds.mpr fun p ↦ le_antisymm ?_ ?_
    · have hcont_euc : Continuous (fun q : ModelSpace .hyperbolic n ↦ spatialCoords q.val) := by
        have heq : (fun q : ModelSpace .hyperbolic n ↦ spatialCoords q.val) =
            SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1) ∘ hyperbolicSpaceEquiv n := by
          ext q i
          simp [SpaceForm.HyperbolicSpace.homeomorphEuclidean_apply]
        rw [heq]
        exact (SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).continuous.comp
          (hyperbolicSpaceEquiv n).continuous
      have hcont_last : Continuous (fun q : ModelSpace .hyperbolic n ↦ q.val (Fin.last n)) := by
        have heq : (fun q : ModelSpace .hyperbolic n ↦ q.val (Fin.last n)) =
            Prod.fst ∘ (fun x : SpaceForm.HyperbolicSpace n (-1) ↦
              (x.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))) ∘ hyperbolicSpaceEquiv n := by
          ext q
          simp
        rw [heq]
        exact continuous_fst.comp
          ((SpaceForm.HyperbolicSpace.continuous_coe_toHyperboloid n (-1)).comp
            (hyperbolicSpaceEquiv n).continuous)
      have hcont_val : Continuous (ModelSpace.val : ModelSpace .hyperbolic n → Ambient n) := by
        have heq : (ModelSpace.val : ModelSpace .hyperbolic n → Ambient n) =
            WithLp.toLp 2 ∘ fun q i ↦ q.val i := rfl
        rw [heq]
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        refine Fin.lastCases hcont_last (fun k ↦ ?_) i
        exact (PiLp.continuous_apply 2 _ k).comp hcont_euc
      exact tendsto_iff_comap.mp (hcont_val.tendsto p)
    · have hcont_sp : Continuous (spatialCoords : Ambient n → EuclideanSpace ℝ (Fin n)) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun k ↦ PiLp.continuous_apply 2 _ k.castSucc)
      set f : Ambient n → ModelSpace .hyperbolic n :=
        (hyperbolicSpaceEquiv n).symm ∘
          (SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).symm ∘ spatialCoords
      have hcont_f : Continuous f :=
        (hyperbolicSpaceEquiv n).symm.continuous.comp
          ((SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).symm.continuous.comp hcont_sp)
      have hret : ∀ q : ModelSpace .hyperbolic n, f q.val = q := fun q ↦ by
        apply (hyperbolicSpaceEquiv n).injective
        dsimp only [f, Function.comp_apply]
        rw [(hyperbolicSpaceEquiv n).apply_symm_apply]
        apply (SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).injective
        rw [(SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).apply_symm_apply,
          SpaceForm.HyperbolicSpace.homeomorphEuclidean_apply,
          coe_toHyperboloid_hyperbolicSpaceEquiv_apply]
      intro s hs
      have h1 : Tendsto f (𝓝 p.val) (𝓝 p) := by simpa [hret p] using hcont_f.tendsto p.val
      refine Filter.mem_comap.mpr ⟨f ⁻¹' s, h1 hs, fun q hq ↦ ?_⟩
      change f q.val ∈ s at hq
      rwa [hret q] at hq

/-- Continuity of `ModelSpace.val`. -/
theorem continuous_val {G : GeometryKind} {n : ℕ} :
    Continuous (ModelSpace.val : ModelSpace G n → Ambient n) :=
  isInducing_val.continuous

end ModelSpace

end Papers.arxiv_2412_03080
