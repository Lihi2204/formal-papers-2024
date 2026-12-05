module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Hélène Barucq,
   "Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method
   for linear anisotropic elastic equation", arXiv:2403.02862 (v1),
   https://arxiv.org/abs/2403.02862v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.GreenSymbol
public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Voigt Algebra, Symmetric Tensor Basis, and Hooke Constitutive Inversion

Subsections 2.1–2.3 of Ha Pham, Florian Faucher, and Hélène Barucq, *Numerical investigation of
stabilization in the Hybridizable Discontinuous Galerkin method for linear anisotropic elastic
equation* (`arXiv:2403.02862v1`).

Formalizes the three-dimensional symmetric matrix and fourth-order Hooke tensor spaces over
general scalar rings (with direct bridges to `Elasticity.SymmMatrix3`,
`Elasticity.FourthOrderTensor`, `Elasticity.IsHookeTensor`, `Elasticity.voigtIdx`,
`Elasticity.voigtMult`, `Elasticity.voigtVec`, `Elasticity.voigtToMatrix`,
`Elasticity.voigtMatrixOfTensor`, `Elasticity.applyMatrix`, and
`Elasticity.applyMatrixComplex`), first-order spatial differential operators, Voigt scaling
identities with $D^\dagger$, symmetric matrix basis decompositions, and stiffness–compliance
Voigt inversion.

## Main declarations

- `Papers.arxiv_2403_02862.Space3`, `Papers.arxiv_2403_02862.SymMatrix3`,
  `Papers.arxiv_2403_02862.FourthOrderGen`, `Papers.arxiv_2403_02862.IsElasticSymm`,
  `Papers.arxiv_2403_02862.ElasticTensor4`.
- `Papers.arxiv_2403_02862.matContract`, `Papers.arxiv_2403_02862.vecMatVec`,
  `Papers.arxiv_2403_02862.tensorAct`, `Papers.arxiv_2403_02862.symOuterProd`,
  `Papers.arxiv_2403_02862.symOuterProd_eq_zero_iff`,
  `Papers.arxiv_2403_02862.tensorBilin`, `Papers.arxiv_2403_02862.vecGrad`,
  `Papers.arxiv_2403_02862.symGrad`, `Papers.arxiv_2403_02862.matDiv`.
- `Papers.arxiv_2403_02862.ismMap`, `Papers.arxiv_2403_02862.voigtVecGen`,
  `Papers.arxiv_2403_02862.voigtMatGen`, `Papers.arxiv_2403_02862.symMatrix3VoigtEquiv`,
  `Papers.arxiv_2403_02862.voigtTensorMat`, `Papers.arxiv_2403_02862.voigtToTensorGen`,
  `Papers.arxiv_2403_02862.voigtDaggerDiag`, `Papers.arxiv_2403_02862.voigtVecDagger`,
  `Papers.arxiv_2403_02862.voigtRightDagger`, `Papers.arxiv_2403_02862.voigtDoubleDagger`,
  `Papers.arxiv_2403_02862.matContract_eq_voigt`,
  `Papers.arxiv_2403_02862.voigtVecGen_tensorAct`,
  `Papers.arxiv_2403_02862.voigtVecDagger_tensorAct`.
- `Papers.arxiv_2403_02862.symBasisMat`, `Papers.arxiv_2403_02862.eq_sum_symBasisMat`,
  `Papers.arxiv_2403_02862.constitutive_law_voigt_iff`,
  `Papers.arxiv_2403_02862.IsInverseHookePair`,
  `Papers.arxiv_2403_02862.constitutive_law_inverse_iff`,
  `Papers.arxiv_2403_02862.voigtTensorMat_mul_voigtDoubleDagger`,
  `Papers.arxiv_2403_02862.voigtTensorMat_eq_inv_voigtDoubleDagger`,
  `Papers.arxiv_2403_02862.voigtDoubleDagger_eq_inv_voigtTensorMat`.

## Source correspondence

- `sections/02-gennotation.tex`:
  - `\label{Genot::sec}`,
    `\label{eq:symmetric-gradient}`: `SymMatrix3`, `ElasticTensor4`, `matContract`, `vecMatVec`,
    `tensorAct`, `symOuterProd`, `tensorBilin`, `vecGrad`, `symGrad`, `matDiv`.
  - `\label{VI::subsec}`, `\label{4tensormat_K}`: `ismMap`,
    `voigtVecGen`, `voigtTensorMat`, `voigtDaggerDiag`, `matContract_eq_voigt`,
    `voigtVecGen_tensorAct`, `voigtVecDagger_tensorAct`.
  - `\label{constitutivelaw_gen}`, `\label{rel_voigt_inverse}`: `symBasisMat`, `eq_sum_symBasisMat`,
    `constitutive_law_voigt_iff`, `constitutive_law_inverse_iff`,
    `voigtTensorMat_eq_inv_voigtDoubleDagger`, `voigtDoubleDagger_eq_inv_voigtTensorMat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02862

open Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. General Tensor and Differential Notations -/

/-- Three-dimensional Euclidean physical space $\mathbb{R}^3$. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The submodule $\mathcal{S}_2(R)$ of symmetric $3 \times 3$ matrices over $R$. -/
def SymMatrix3 (R : Type*) [Semiring R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {w | w.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' hw₁ hw₂ := hw₁.add hw₂
  smul_mem' c _ hw := hw.smul c

@[simp, grind =]
theorem mem_symMatrix3_iff {R : Type*} [Semiring R] {w : Matrix (Fin 3) (Fin 3) R} :
    w ∈ SymMatrix3 R ↔ w.IsSymm := by rfl

/-- Over $\mathbb{R}$, `SymMatrix3 ℝ` coincides with `Elasticity.SymmMatrix3`. -/
@[simp]
theorem symMatrix3_real_eq : SymMatrix3 ℝ = Elasticity.SymmMatrix3 := by
  ext w
  rw [mem_symMatrix3_iff, Elasticity.mem_symmMatrix3_iff]

/-- Fourth-order $3 \times 3 \times 3 \times 3$ tensor over a scalar type $R$, coinciding
with `Elasticity.FourthOrderTensor (Fin 3)` when $R = \mathbb{R}$. -/
abbrev FourthOrderGen (R : Type*) : Type _ := Fin 3 → Fin 3 → Fin 3 → Fin 3 → R

/-- Full minor and major elastic index symmetry $t_{jikl} = t_{ijlk} = t_{klij} = t_{ijkl}$. -/
def IsElasticSymm {R : Type*} (T : FourthOrderGen R) : Prop :=
  ∀ i j k l : Fin 3, T j i k l = T i j k l ∧ T i j l k = T i j k l ∧ T k l i j = T i j k l

theorem isElasticSymm_def {R : Type*} (T : FourthOrderGen R) :
    IsElasticSymm T = ∀ i j k l : Fin 3,
      T j i k l = T i j k l ∧ T i j l k = T i j k l ∧ T k l i j = T i j k l := by rfl

theorem isElasticSymm_iff {R : Type*} {T : FourthOrderGen R} :
    IsElasticSymm T ↔ ∀ i j k l : Fin 3,
      T j i k l = T i j k l ∧ T i j l k = T i j k l ∧ T k l i j = T i j k l := by rfl

/-- Over $\mathbb{R}$, `IsElasticSymm` is equivalent to `Elasticity.IsHookeTensor`. -/
@[simp]
theorem isElasticSymm_real_iff {T : Elasticity.FourthOrderTensor (Fin 3)} :
    IsElasticSymm T ↔ Elasticity.IsHookeTensor T := by
  rw [isElasticSymm_iff, Elasticity.isHookeTensor_iff, Elasticity.hasMinorSymm_iff,
    Elasticity.hasMajorSymm_iff]
  exact ⟨fun h ↦ ⟨fun i j k l ↦ ⟨(h i j k l).1, (h i j k l).2.1⟩, fun i j k l ↦ (h i j k l).2.2⟩,
    fun ⟨hmin, hmaj⟩ i j k l ↦ ⟨(hmin i j k l).1, (hmin i j k l).2, hmaj i j k l⟩⟩

/-- The submodule $\mathcal{S}_4(R)$ of fourth-order tensors with full Hooke symmetry. -/
def ElasticTensor4 (R : Type*) [Semiring R] : Submodule R (FourthOrderGen R) where
  carrier := {T | IsElasticSymm T}
  zero_mem' _ _ _ _ := ⟨rfl, rfl, rfl⟩
  add_mem' {A B} hA hB i j k l := by
    simp [(hA i j k l).1, (hB i j k l).1, (hA i j k l).2.1, (hB i j k l).2.1,
      (hA i j k l).2.2, (hB i j k l).2.2]
  smul_mem' c {A} hA i j k l := by
    simp [(hA i j k l).1, (hA i j k l).2.1, (hA i j k l).2.2]

@[simp, grind =]
theorem mem_elasticTensor4_iff {R : Type*} [Semiring R] {T : FourthOrderGen R} :
    T ∈ ElasticTensor4 R ↔ IsElasticSymm T := by rfl

/-- Bilinear double contraction $\boldsymbol{\chi} : \tilde{\boldsymbol{\chi}} =
\sum_{i,j=1}^3 \chi_{ij} \tilde{\chi}_{ij}$ of $3 \times 3$ matrices. -/
def matContract {R : Type*} [CommSemiring R] (A B : Matrix (Fin 3) (Fin 3) R) : R :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j
theorem matContract_def {R : Type*} [CommSemiring R] (A B : Matrix (Fin 3) (Fin 3) R) :
    matContract A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := by rfl

/-- Commutativity of bilinear matrix double contraction. -/
theorem matContract_comm {R : Type*} [CommSemiring R] (A B : Matrix (Fin 3) (Fin 3) R) :
    matContract A B = matContract B A := by
  simp only [matContract_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Matrix double contraction equals the trace of $A^t B$. -/
theorem matContract_eq_trace_transpose_mul {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin 3) (Fin 3) R) :
    matContract A B = (Aᵀ * B).trace := by
  simp only [matContract_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

/-- Over $\mathbb{R}$, `matContract` coincides with the Frobenius inner product `⟪A, B⟫_ℝ`. -/
theorem matContract_real_eq_frobenius (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matContract A B = ⟪A, B⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, matContract_def]

/-- Bilinear vector–matrix–vector pairing $\mathbf{v} \cdot \boldsymbol{\chi} \cdot \mathbf{w} =
\sum_{i,j=1}^3 v_i \chi_{ij} w_j$. -/
def vecMatVec {R : Type*} [CommSemiring R] (v : Fin 3 → R) (A : Matrix (Fin 3) (Fin 3) R)
    (w : Fin 3 → R) : R := v ⬝ᵥ (A *ᵥ w)
theorem vecMatVec_def {R : Type*} [CommSemiring R] (v : Fin 3 → R)
    (A : Matrix (Fin 3) (Fin 3) R) (w : Fin 3 → R) :
    vecMatVec v A w = v ⬝ᵥ (A *ᵥ w) := by rfl

/-- Coordinate sum expansion of `vecMatVec`. -/
theorem vecMatVec_eq_sum {R : Type*} [CommSemiring R] (v : Fin 3 → R)
    (A : Matrix (Fin 3) (Fin 3) R) (w : Fin 3 → R) :
    vecMatVec v A w = ∑ i : Fin 3, ∑ j : Fin 3, v i * A i j * w j := by
  simp only [vecMatVec_def, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- Action $(\mathbf{T} \boldsymbol{\chi})_{ij} = \sum_{k,l=1}^3 t_{ijkl} \chi_{kl}$ of a
fourth-order tensor on a $3 \times 3$ matrix. -/
def tensorAct {R : Type*} [CommSemiring R] (T : FourthOrderGen R)
    (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, T i j k l * A k l
theorem tensorAct_def {R : Type*} [CommSemiring R] (T : FourthOrderGen R)
    (A : Matrix (Fin 3) (Fin 3) R) :
    tensorAct T A = Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, T i j k l * A k l := by rfl
@[simp, grind =] theorem tensorAct_apply {R : Type*} [CommSemiring R] (T : FourthOrderGen R)
    (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    tensorAct T A i j = ∑ k : Fin 3, ∑ l : Fin 3, T i j k l * A k l := by rfl

/-- Over $\mathbb{R}$, `tensorAct` coincides with `Elasticity.applyMatrix`. -/
@[simp] theorem tensorAct_real_eq (W : Elasticity.FourthOrderTensor (Fin 3))
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorAct W A = Elasticity.applyMatrix W A := by
  ext i j; rw [tensorAct_apply, Elasticity.applyMatrix_apply]

/-- Scalar-extended complex action coincides with `Elasticity.applyMatrixComplex`. -/
@[simp] theorem tensorAct_complex_eq (W : Elasticity.FourthOrderTensor (Fin 3))
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    tensorAct (fun i j k l ↦ (W i j k l : ℂ)) A = Elasticity.applyMatrixComplex W A := by
  ext i j; rw [tensorAct_apply, Elasticity.applyMatrixComplex_apply]

/-- An elastically symmetric fourth-order tensor maps any matrix to a symmetric matrix. -/
theorem isSymm_tensorAct {R : Type*} [CommSemiring R] {T : FourthOrderGen R}
    (hT : IsElasticSymm T) (A : Matrix (Fin 3) (Fin 3) R) : (tensorAct T A).IsSymm := by
  ext i j; simp only [transpose_apply, tensorAct_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [(hT i j k l).1]

/-- Symmetric tensor product $\mathbf{v} \odot \mathbf{w} =
\frac{1}{2}(\mathbf{v} \otimes \mathbf{w} + \mathbf{w} \otimes \mathbf{v})$. -/
noncomputable def symOuterProd {R : Type*} [CommRing R] [Invertible (2 : R)]
    (v w : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  ⅟(2 : R) • (vecMulVec v w + vecMulVec w v)
theorem symOuterProd_def {R : Type*} [CommRing R] [Invertible (2 : R)]
    (v w : Fin 3 → R) :
    symOuterProd v w = ⅟(2 : R) • (vecMulVec v w + vecMulVec w v) := by rfl
@[simp, grind =] theorem symOuterProd_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (v w : Fin 3 → R) (i j : Fin 3) :
    symOuterProd v w i j = ⅟(2 : R) * (v i * w j + w i * v j) := by
  simp [symOuterProd_def, vecMulVec_apply]

/-- Symmetry of the symmetric outer product $\mathbf{v} \odot \mathbf{w}$. -/
theorem isSymm_symOuterProd {R : Type*} [CommRing R] [Invertible (2 : R)]
    (v w : Fin 3 → R) : (symOuterProd v w).IsSymm := by
  ext i j; simp only [transpose_apply, symOuterProd_apply]; ring

/-- Commutativity $\mathbf{v} \odot \mathbf{w} = \mathbf{w} \odot \mathbf{v}$. -/
theorem symOuterProd_comm {R : Type*} [CommRing R] [Invertible (2 : R)]
    (v w : Fin 3 → R) : symOuterProd v w = symOuterProd w v := by
  ext i j; simp only [symOuterProd_apply]; ring

/-- Over a field with $2 \neq 0$, if $\boldsymbol{\nu} \neq 0$ then
$\boldsymbol{\nu} \odot \mathbf{w} = 0$ holds if and only if $\mathbf{w} = 0$. -/
theorem symOuterProd_eq_zero_iff {K : Type*} [Field K] [Invertible (2 : K)]
    {ν : Fin 3 → K} (hν : ν ≠ 0) (w : Fin 3 → K) :
    symOuterProd ν w = 0 ↔ w = 0 := by
  have h2ne : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
  have hinv2 : (⅟(2 : K) : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← mul_invOf_self (2 : K), h0, mul_zero] : (1 : K) = 0)
  constructor
  · intro h
    have hentry : ∀ i j : Fin 3, ν i * w j + w i * ν j = 0 := fun i j ↦ by
      have hij := congr_fun (congr_fun h i) j
      simp only [symOuterProd_apply, Matrix.zero_apply] at hij
      exact (mul_eq_zero.mp hij).resolve_left hinv2
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hν
    have hdiag : w j₀ = 0 := by
      have hjj := hentry j₀ j₀
      have hmul : (2 : K) * (ν j₀ * w j₀) = 0 := by linear_combination hjj
      have hnw : ν j₀ * w j₀ = 0 := (mul_eq_zero.mp hmul).resolve_left h2ne
      exact (mul_eq_zero.mp hnw).resolve_left hj₀
    funext i
    by_cases hij : i = j₀
    · subst hij; exact hdiag
    · have hij' := hentry j₀ i
      rw [hdiag, zero_mul, add_zero] at hij'
      exact (mul_eq_zero.mp hij').resolve_left hj₀
  · rintro rfl; ext i j; simp

/-- Fourth-order bilinear form $\boldsymbol{\chi} : \mathbf{S} : \tilde{\boldsymbol{\chi}} =
\sum_{i,j,k,l=1}^3 \chi_{ij} S_{ijkl} \tilde{\chi}_{kl}$. -/
def tensorBilin {R : Type*} [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R)
    (S : FourthOrderGen R) (B : Matrix (Fin 3) (Fin 3) R) : R :=
  matContract A (tensorAct S B)
theorem tensorBilin_def {R : Type*} [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R)
    (S : FourthOrderGen R) (B : Matrix (Fin 3) (Fin 3) R) :
    tensorBilin A S B = matContract A (tensorAct S B) := by rfl

/-- Coordinate fourfold sum expansion of `tensorBilin`. -/
theorem tensorBilin_eq_sum {R : Type*} [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R)
    (S : FourthOrderGen R) (B : Matrix (Fin 3) (Fin 3) R) :
    tensorBilin A S B = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      A i j * S i j k l * B k l := by
  simp only [tensorBilin_def, matContract_def, tensorAct_apply, Finset.mul_sum, mul_assoc]

/-- Symmetry of `tensorBilin` in its two matrix arguments under `IsElasticSymm`. -/
theorem tensorBilin_comm {R : Type*} [CommSemiring R] {S : FourthOrderGen R}
    (hS : IsElasticSymm S) (A B : Matrix (Fin 3) (Fin 3) R) :
    tensorBilin A S B = tensorBilin B S A := by
  simp only [tensorBilin_eq_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (hS i j k l).2.2]
  calc A i j * S k l i j * B k l = (S k l i j * A i j) * B k l := by rw [mul_comm (A i j)]
    _ = S k l i j * (B k l * A i j) := by rw [mul_assoc, mul_comm (A i j)]
    _ = B k l * S k l i j * A i j := by rw [← mul_assoc, mul_comm (S k l i j)]

/-- Spatial gradient matrix $(\nabla \mathbf{w})_{ij} = \partial_j w_i$ on $\mathbb{R}^3$. -/
noncomputable def vecGrad {𝕜 : Type*} [RCLike 𝕜] (w : Space3 → (Fin 3 → 𝕜)) (x : Space3) :
    Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1)
theorem vecGrad_def {𝕜 : Type*} [RCLike 𝕜] (w : Space3 → (Fin 3 → 𝕜)) (x : Space3) :
    vecGrad w x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1) := by rfl
@[simp, grind =] theorem vecGrad_apply {𝕜 : Type*} [RCLike 𝕜] (w : Space3 → (Fin 3 → 𝕜))
    (x : Space3) (i j : Fin 3) :
    vecGrad w x i j = fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1) := by rfl

/-- Symmetric spatial gradient $\nabla^{\mathfrak{s}} \mathbf{w} =
\frac{1}{2}(\nabla \mathbf{w} + (\nabla \mathbf{w})^t)$. -/
noncomputable def symGrad {𝕜 : Type*} [RCLike 𝕜] (w : Space3 → (Fin 3 → 𝕜)) (x : Space3) :
    Matrix (Fin 3) (Fin 3) 𝕜 :=
  (2 : 𝕜)⁻¹ • (vecGrad w x + (vecGrad w x)ᵀ)
theorem symGrad_def {𝕜 : Type*} [RCLike 𝕜] (w : Space3 → (Fin 3 → 𝕜)) (x : Space3) :
    symGrad w x = (2 : 𝕜)⁻¹ • (vecGrad w x + (vecGrad w x)ᵀ) := by rfl

/-- Symmetry of the symmetric gradient $\nabla^{\mathfrak{s}} \mathbf{w}$. -/
theorem isSymm_symGrad {𝕜 : Type*} [RCLike 𝕜] (w : Space3 → (Fin 3 → 𝕜)) (x : Space3) :
    (symGrad w x).IsSymm := by
  ext i j
  simp only [transpose_apply, symGrad_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Row-wise matrix divergence $(\nabla \cdot \boldsymbol{\chi})_i =
\sum_{j=1}^3 \partial_j \chi_{ij}$. -/
noncomputable def matDiv {𝕜 : Type*} [RCLike 𝕜]
    (χ : Space3 → Matrix (Fin 3) (Fin 3) 𝕜) (x : Space3) : Fin 3 → 𝕜 :=
  fun i ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ χ y i j) x (EuclideanSpace.single j 1)
theorem matDiv_def {𝕜 : Type*} [RCLike 𝕜] (χ : Space3 → Matrix (Fin 3) (Fin 3) 𝕜)
    (x : Space3) :
    matDiv χ x =
      fun i ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ χ y i j) x (EuclideanSpace.single j 1) := by rfl
@[simp, grind =] theorem matDiv_apply {𝕜 : Type*} [RCLike 𝕜] (χ : Space3 → Matrix (Fin 3) (Fin 3) 𝕜)
    (x : Space3) (i : Fin 3) :
    matDiv χ x i = ∑ j : Fin 3, fderiv ℝ (fun y ↦ χ y i j) x (EuclideanSpace.single j 1) := by rfl

/-! ### 2. Voigt Identification and Scaling Matrix $D^\dagger$ -/

/-- Symmetric Voigt index mapping $i_{\mathrm{sm}} : \{0, 1, 2\}^2 \to \{0, \dots, 5\}$
matching `Elasticity.voigtIdx`. -/
def ismMap : Fin 3 → Fin 3 → Fin 6
  | 0, 0 => 0 | 1, 1 => 1 | 2, 2 => 2
  | 1, 2 => 3 | 2, 1 => 3
  | 0, 2 => 4 | 2, 0 => 4
  | 0, 1 => 5 | 1, 0 => 5

/-- Symmetry of the Voigt index mapping $i_{\mathrm{sm}}(i, j) = i_{\mathrm{sm}}(j, i)$. -/
theorem ismMap_symm (i j : Fin 3) : ismMap i j = ismMap j i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem ismMap_zero_zero : ismMap 0 0 = 0 := by rfl
@[simp, grind =] theorem ismMap_one_one : ismMap 1 1 = 1 := by rfl
@[simp, grind =] theorem ismMap_two_two : ismMap 2 2 = 2 := by rfl
@[simp, grind =] theorem ismMap_one_two : ismMap 1 2 = 3 := by rfl
@[simp, grind =] theorem ismMap_two_one : ismMap 2 1 = 3 := by rfl
@[simp, grind =] theorem ismMap_zero_two : ismMap 0 2 = 4 := by rfl
@[simp, grind =] theorem ismMap_two_zero : ismMap 2 0 = 4 := by rfl
@[simp, grind =] theorem ismMap_zero_one : ismMap 0 1 = 5 := by rfl
@[simp, grind =] theorem ismMap_one_zero : ismMap 1 0 = 5 := by rfl

@[simp, grind =] theorem ismMap_voigtIdx (J : Fin 6) :
    ismMap (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2 = J := by
  fin_cases J <;>
    simp [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one, Elasticity.voigtIdx_two,
      Elasticity.voigtIdx_three, Elasticity.voigtIdx_four, Elasticity.voigtIdx_five]

/-- Voigt vector $\overrightarrow{\boldsymbol{w}} \in R^6$ of a $3 \times 3$ matrix, indexed via
`Elasticity.voigtIdx` (`xx, yy, zz, yz, xz, xy`). -/
def voigtVecGen {R : Type*} (w : Matrix (Fin 3) (Fin 3) R) : Fin 6 → R :=
  fun J ↦ w (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2

theorem voigtVecGen_def {R : Type*} (w : Matrix (Fin 3) (Fin 3) R) :
    voigtVecGen w = fun J ↦ w (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2 := by rfl

@[simp, grind =] theorem voigtVecGen_apply {R : Type*} (w : Matrix (Fin 3) (Fin 3) R) (J : Fin 6) :
    voigtVecGen w J = w (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2 := by rfl

/-- Over $\mathbb{R}$, `voigtVecGen` coincides with `Elasticity.voigtVec`. -/
@[simp] theorem voigtVecGen_real_eq (w : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtVecGen w = Elasticity.voigtVec w := by
  ext J; rw [voigtVecGen_apply, Elasticity.voigtVec_apply]

/-- Reconstructs the symmetric $3 \times 3$ matrix over $R$ from a $6$-component Voigt vector. -/
def voigtMatGen {R : Type*} (v : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ v (ismMap i j)

theorem voigtMatGen_def {R : Type*} (v : Fin 6 → R) :
    voigtMatGen v = Matrix.of fun i j ↦ v (ismMap i j) := by rfl

@[simp, grind =] theorem voigtMatGen_apply {R : Type*} (v : Fin 6 → R) (i j : Fin 3) :
    voigtMatGen v i j = v (ismMap i j) := by rfl

/-- Over $\mathbb{R}$, `voigtMatGen` coincides with `Elasticity.voigtToMatrix`. -/
@[simp] theorem voigtMatGen_real_eq (v : Fin 6 → ℝ) :
    voigtMatGen v = Elasticity.voigtToMatrix v := by
  rw [Elasticity.voigtToMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Every matrix reconstructed via `voigtMatGen` is symmetric. -/
theorem isSymm_voigtMatGen {R : Type*} (v : Fin 6 → R) : (voigtMatGen v).IsSymm := by
  ext i j; simp [ismMap_symm j i]

@[simp, grind =] theorem voigtVecGen_voigtMatGen {R : Type*} (v : Fin 6 → R) :
    voigtVecGen (voigtMatGen v) = v := by ext J; simp

@[simp, grind =] theorem voigtMatGen_voigtVecGen {R : Type*} {w : Matrix (Fin 3) (Fin 3) R}
    (hw : w.IsSymm) : voigtMatGen (voigtVecGen w) = w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, voigtMatGen_apply,
      ismMap, voigtVecGen_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
      Elasticity.voigtIdx_two, Elasticity.voigtIdx_three, Elasticity.voigtIdx_four,
      Elasticity.voigtIdx_five] <;>
    exact (hw.apply _ _).symm

/-- Linear equivalence $\mathcal{S}_2(R) \simeq_R R^6$ given by Voigt identification. -/
def symMatrix3VoigtEquiv (R : Type*) [Semiring R] : SymMatrix3 R ≃ₗ[R] (Fin 6 → R) where
  toFun w := voigtVecGen w.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨voigtMatGen v, isSymm_voigtMatGen v⟩
  left_inv w := Subtype.ext (voigtMatGen_voigtVecGen w.2)
  right_inv v := voigtVecGen_voigtMatGen v

@[simp, grind =] theorem symMatrix3VoigtEquiv_apply {R : Type*} [Semiring R] (w : SymMatrix3 R) :
    symMatrix3VoigtEquiv R w = voigtVecGen w.1 := by rfl

@[simp, grind =] theorem symMatrix3VoigtEquiv_symm_apply {R : Type*} [Semiring R]
    (v : Fin 6 → R) :
    (symMatrix3VoigtEquiv R |>.symm v : Matrix (Fin 3) (Fin 3) R) = voigtMatGen v := by rfl

/-- The $6 \times 6$ Voigt matrix $\overset{=}{\mathbf{T}}$ of a fourth-order tensor. -/
def voigtTensorMat {R : Type*} (T : FourthOrderGen R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun J J' ↦
    T (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2
      (Elasticity.voigtIdx J').1 (Elasticity.voigtIdx J').2

theorem voigtTensorMat_def {R : Type*} (T : FourthOrderGen R) :
    voigtTensorMat T = Matrix.of fun J J' ↦
      T (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2
        (Elasticity.voigtIdx J').1 (Elasticity.voigtIdx J').2 := by rfl

@[simp, grind =] theorem voigtTensorMat_apply {R : Type*} (T : FourthOrderGen R) (J J' : Fin 6) :
    voigtTensorMat T J J' =
      T (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2
        (Elasticity.voigtIdx J').1 (Elasticity.voigtIdx J').2 := by rfl

/-- Over $\mathbb{R}$, `voigtTensorMat` coincides with `Elasticity.voigtMatrixOfTensor`. -/
@[simp] theorem voigtTensorMat_real_eq (W : Elasticity.FourthOrderTensor (Fin 3)) :
    voigtTensorMat W = Elasticity.voigtMatrixOfTensor W := by
  ext J J'; rw [voigtTensorMat_apply, Elasticity.voigtMatrixOfTensor_apply]

/-- Full elastic symmetry of $\mathbf{T}$ implies symmetry of its $6 \times 6$ Voigt matrix. -/
theorem isSymm_voigtTensorMat {R : Type*} {T : FourthOrderGen R} (hT : IsElasticSymm T) :
    (voigtTensorMat T).IsSymm := by
  ext J J'; simp only [transpose_apply, voigtTensorMat_apply]; exact (hT _ _ _ _).2.2

/-- Reconstructs a minor-symmetric fourth-order tensor from a $6 \times 6$ Voigt matrix. -/
def voigtToTensorGen {R : Type*} (M : Matrix (Fin 6) (Fin 6) R) : FourthOrderGen R :=
  fun i j k l ↦ M (ismMap i j) (ismMap k l)

theorem voigtToTensorGen_def {R : Type*} (M : Matrix (Fin 6) (Fin 6) R) :
    voigtToTensorGen M = fun i j k l ↦ M (ismMap i j) (ismMap k l) := by rfl

@[simp, grind =] theorem voigtToTensorGen_apply {R : Type*} (M : Matrix (Fin 6) (Fin 6) R)
    (i j k l : Fin 3) : voigtToTensorGen M i j k l = M (ismMap i j) (ismMap k l) := by rfl

/-- A symmetric $6 \times 6$ matrix lifts via `voigtToTensorGen` to a tensor in $\mathcal{S}_4$. -/
theorem isElasticSymm_voigtToTensorGen {R : Type*} {M : Matrix (Fin 6) (Fin 6) R}
    (hM : M.IsSymm) : IsElasticSymm (voigtToTensorGen M) := fun i j k l ↦
  ⟨by simp [ismMap_symm j i], by simp [ismMap_symm l k], by simp [hM.apply]⟩

@[simp, grind =] theorem voigtTensorMat_voigtToTensorGen {R : Type*}
    (M : Matrix (Fin 6) (Fin 6) R) : voigtTensorMat (voigtToTensorGen M) = M := by ext J J'; simp

@[simp, grind =] theorem voigtToTensorGen_voigtTensorMat {R : Type*} {T : FourthOrderGen R}
    (hT : IsElasticSymm T) : voigtToTensorGen (voigtTensorMat T) = T := by
  funext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [voigtToTensorGen_apply, ismMap, voigtTensorMat_apply,
      Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one, Elasticity.voigtIdx_two,
      Elasticity.voigtIdx_three, Elasticity.voigtIdx_four, Elasticity.voigtIdx_five] <;>
    first
    | rfl
    | exact (hT _ _ _ _).1.symm
    | exact (hT _ _ _ _).2.1.symm
    | exact ((hT _ _ _ _).1.trans (hT _ _ _ _).2.1).symm

/-- Diagonal Voigt multiplicity matrix $D^\dagger = \mathrm{diag}(1, 1, 1, 2, 2, 2)$. -/
def voigtDaggerDiag (R : Type*) [Semiring R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.diagonal ![1, 1, 1, 2, 2, 2]

theorem voigtDaggerDiag_def (R : Type*) [Semiring R] :
    voigtDaggerDiag R = Matrix.diagonal ![1, 1, 1, 2, 2, 2] := by rfl

/-- Over $\mathbb{R}$, `voigtDaggerDiag ℝ` equals `Matrix.diagonal Elasticity.voigtMult`. -/
@[simp] theorem voigtDaggerDiag_real_eq :
    voigtDaggerDiag ℝ = Matrix.diagonal Elasticity.voigtMult := by
  rw [voigtDaggerDiag_def, Elasticity.voigtMult_def]

/-- Symmetry of $D^\dagger$. -/
theorem isSymm_voigtDaggerDiag (R : Type*) [Semiring R] : (voigtDaggerDiag R).IsSymm :=
  isSymm_diagonal _

/-- Weighted Voigt vector $\overrightarrow{\boldsymbol{w}}^\dagger :=
D^\dagger \overrightarrow{\boldsymbol{w}}$. -/
def voigtVecDagger {R : Type*} [Semiring R] (w : Matrix (Fin 3) (Fin 3) R) : Fin 6 → R :=
  voigtDaggerDiag R *ᵥ voigtVecGen w

theorem voigtVecDagger_def {R : Type*} [Semiring R] (w : Matrix (Fin 3) (Fin 3) R) :
    voigtVecDagger w = voigtDaggerDiag R *ᵥ voigtVecGen w := by rfl

/-- Right-scaled Voigt tensor matrix $\overset{=}{\mathbf{T}}{}^\dagger :=
\overset{=}{\mathbf{T}} D^\dagger$. -/
def voigtRightDagger {R : Type*} [Semiring R] (T : FourthOrderGen R) : Matrix (Fin 6) (Fin 6) R :=
  voigtTensorMat T * voigtDaggerDiag R

theorem voigtRightDagger_def {R : Type*} [Semiring R] (T : FourthOrderGen R) :
    voigtRightDagger T = voigtTensorMat T * voigtDaggerDiag R := by rfl

/-- Doubly scaled Voigt tensor matrix ${}^\dagger\overset{=}{\mathbf{T}}{}^\dagger :=
D^\dagger \overset{=}{\mathbf{T}} D^\dagger$. -/
def voigtDoubleDagger {R : Type*} [Semiring R] (T : FourthOrderGen R) : Matrix (Fin 6) (Fin 6) R :=
  voigtDaggerDiag R * voigtTensorMat T * voigtDaggerDiag R

theorem voigtDoubleDagger_def {R : Type*} [Semiring R] (T : FourthOrderGen R) :
    voigtDoubleDagger T = voigtDaggerDiag R * voigtTensorMat T * voigtDaggerDiag R := by rfl

/-- Symmetry of ${}^\dagger\overset{=}{\mathbf{T}}{}^\dagger$ for $\mathbf{T} \in \mathcal{S}_4$. -/
theorem isSymm_voigtDoubleDagger {R : Type*} [CommSemiring R] {T : FourthOrderGen R}
    (hT : IsElasticSymm T) : (voigtDoubleDagger T).IsSymm := by
  rw [IsSymm, voigtDoubleDagger_def, Matrix.mul_assoc, transpose_mul, transpose_mul,
    (isSymm_voigtDaggerDiag R).eq, (isSymm_voigtTensorMat hT).eq, Matrix.mul_assoc]

/-- Voigt contraction identities $\boldsymbol{\tau}_1 : \boldsymbol{\tau}_2 =
\overrightarrow{\boldsymbol{\tau}_1} \cdot \overrightarrow{\boldsymbol{\tau}_2}^\dagger =
\overrightarrow{\boldsymbol{\tau}_1}^\dagger \cdot \overrightarrow{\boldsymbol{\tau}_2} =
\overrightarrow{\boldsymbol{\tau}_1} \cdot D^\dagger \cdot \overrightarrow{\boldsymbol{\tau}_2}$
for symmetric $3 \times 3$ matrices. -/
theorem matContract_eq_voigt {R : Type*} [CommRing R] {τ₁ τ₂ : Matrix (Fin 3) (Fin 3) R}
    (h₁ : τ₁.IsSymm) (h₂ : τ₂.IsSymm) :
    matContract τ₁ τ₂ = voigtVecGen τ₁ ⬝ᵥ voigtVecDagger τ₂ ∧
      voigtVecGen τ₁ ⬝ᵥ voigtVecDagger τ₂ = voigtVecDagger τ₁ ⬝ᵥ voigtVecGen τ₂ ∧
      voigtVecDagger τ₁ ⬝ᵥ voigtVecGen τ₂ =
        voigtVecGen τ₁ ⬝ᵥ (voigtDaggerDiag R *ᵥ voigtVecGen τ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [matContract_def, voigtVecDagger_def, voigtDaggerDiag_def, mulVec_diagonal,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_six, voigtVecGen_apply,
      Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one, Elasticity.voigtIdx_two,
      Elasticity.voigtIdx_three, Elasticity.voigtIdx_four, Elasticity.voigtIdx_five,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_four]
    change (τ₁ 0 0 * τ₂ 0 0 + τ₁ 0 1 * τ₂ 0 1 + τ₁ 0 2 * τ₂ 0 2) +
        (τ₁ 1 0 * τ₂ 1 0 + τ₁ 1 1 * τ₂ 1 1 + τ₁ 1 2 * τ₂ 1 2) +
        (τ₁ 2 0 * τ₂ 2 0 + τ₁ 2 1 * τ₂ 2 1 + τ₁ 2 2 * τ₂ 2 2) =
      τ₁ 0 0 * (1 * τ₂ 0 0) + τ₁ 1 1 * (1 * τ₂ 1 1) + τ₁ 2 2 * (1 * τ₂ 2 2) +
        τ₁ 1 2 * (2 * τ₂ 1 2) + τ₁ 0 2 * (2 * τ₂ 0 2) + τ₁ 0 1 * (2 * τ₂ 0 1)
    rw [h₁.apply 1 0, h₁.apply 2 0, h₁.apply 2 1, h₂.apply 1 0, h₂.apply 2 0, h₂.apply 2 1]
    ring
  · simp only [voigtVecDagger_def, voigtDaggerDiag_def, mulVec_diagonal, dotProduct,
      Fin.sum_univ_six]
    ring
  · simp only [voigtVecDagger_def, voigtDaggerDiag_def, mulVec_diagonal, dotProduct,
      Fin.sum_univ_six]
    ring

/-- Voigt representation of fourth-order tensor–matrix action:
$\overrightarrow{\mathbf{C}\boldsymbol{\chi}} = \overset{=}{\mathbf{C}} D^\dagger
\overrightarrow{\boldsymbol{\chi}} = \overset{=}{\mathbf{C}}{}^\dagger
\overrightarrow{\boldsymbol{\chi}} = \overset{=}{\mathbf{C}}
\overrightarrow{\boldsymbol{\chi}}^\dagger$. -/
theorem voigtVecGen_tensorAct {R : Type*} [CommRing R] {C : FourthOrderGen R}
    (hC : IsElasticSymm C) {χ : Matrix (Fin 3) (Fin 3) R} (hχ : χ.IsSymm) :
    voigtVecGen (tensorAct C χ) = (voigtTensorMat C * voigtDaggerDiag R) *ᵥ voigtVecGen χ ∧
      (voigtTensorMat C * voigtDaggerDiag R) *ᵥ voigtVecGen χ =
        voigtRightDagger C *ᵥ voigtVecGen χ ∧
      voigtRightDagger C *ᵥ voigtVecGen χ = voigtTensorMat C *ᵥ voigtVecDagger χ := by
  have hrw : (voigtTensorMat C * voigtDaggerDiag R) *ᵥ voigtVecGen χ =
      voigtTensorMat C *ᵥ voigtVecDagger χ := by
    rw [← mulVec_mulVec, voigtVecDagger_def]
  refine ⟨?_, rfl, by rw [voigtRightDagger_def, hrw]⟩
  have hd0 : (![1, 1, 1, 2, 2, 2] : Fin 6 → R) 0 = 1 := rfl
  have hd1 : (![1, 1, 1, 2, 2, 2] : Fin 6 → R) 1 = 1 := rfl
  have hd2 : (![1, 1, 1, 2, 2, 2] : Fin 6 → R) 2 = 1 := rfl
  have hd3 : (![1, 1, 1, 2, 2, 2] : Fin 6 → R) 3 = 2 := rfl
  have hd4 : (![1, 1, 1, 2, 2, 2] : Fin 6 → R) 4 = 2 := rfl
  have hd5 : (![1, 1, 1, 2, 2, 2] : Fin 6 → R) 5 = 2 := rfl
  ext J
  simp only [voigtVecGen_apply, tensorAct_apply, mulVec, dotProduct, voigtDaggerDiag_def,
    Matrix.mul_diagonal, voigtTensorMat_apply, Fin.sum_univ_three, Fin.sum_univ_six,
    Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one, Elasticity.voigtIdx_two,
    Elasticity.voigtIdx_three, Elasticity.voigtIdx_four, Elasticity.voigtIdx_five,
    hd0, hd1, hd2, hd3, hd4, hd5]
  rw [(hC _ _ 1 0).2.1, (hC _ _ 2 0).2.1, (hC _ _ 2 1).2.1,
    hχ.apply 1 0, hχ.apply 2 0, hχ.apply 2 1]
  ring

/-- Scaled Voigt representation of fourth-order tensor–matrix action:
$\overrightarrow{\mathbf{C}\boldsymbol{\chi}}^\dagger =
{}^\dagger\overset{=}{\mathbf{C}}{}^\dagger \overrightarrow{\boldsymbol{\chi}} =
D^\dagger (\overset{=}{\mathbf{C}} \overrightarrow{\boldsymbol{\chi}}^\dagger)$. -/
theorem voigtVecDagger_tensorAct {R : Type*} [CommRing R] {C : FourthOrderGen R}
    (hC : IsElasticSymm C) {χ : Matrix (Fin 3) (Fin 3) R} (hχ : χ.IsSymm) :
    voigtVecDagger (tensorAct C χ) = voigtDoubleDagger C *ᵥ voigtVecGen χ ∧
      voigtDoubleDagger C *ᵥ voigtVecGen χ =
        voigtDaggerDiag R *ᵥ (voigtTensorMat C *ᵥ voigtVecDagger χ) := by
  have h1 := (voigtVecGen_tensorAct hC hχ).1
  exact ⟨by rw [voigtVecDagger_def, h1, voigtDoubleDagger_def, Matrix.mul_assoc, mulVec_mulVec],
    by rw [voigtDoubleDagger_def, voigtVecDagger_def, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]⟩

/-! ### 3. Basis of Symmetric Matrices and Constitutive Inversion -/

/-- Canonical symmetric matrix basis element $\overset{=}{\mathbb{e}}_{\mathfrak{J}}$:
$\mathbf{e}_I \odot \mathbf{e}_J$ when $I = J$ and $2 (\mathbf{e}_I \odot \mathbf{e}_J)$ when
$I \neq J$. -/
noncomputable def symBasisMat (R : Type*) [CommRing R] [Invertible (2 : R)] (J : Fin 6) :
    Matrix (Fin 3) (Fin 3) R :=
  let p := Elasticity.voigtIdx J
  if p.1 = p.2 then symOuterProd (Pi.single p.1 1) (Pi.single p.2 1)
  else (2 : R) • symOuterProd (Pi.single p.1 1) (Pi.single p.2 1)

/-- Symmetry of every basis matrix $\overset{=}{\mathbb{e}}_{\mathfrak{J}}$. -/
theorem isSymm_symBasisMat (R : Type*) [CommRing R] [Invertible (2 : R)] (J : Fin 6) :
    (symBasisMat R J).IsSymm := by
  dsimp [symBasisMat]
  split_ifs
  · exact isSymm_symOuterProd _ _
  · exact (isSymm_symOuterProd _ _).smul _

/-- Under Voigt identification, $\overrightarrow{\overset{=}{\mathbb{e}}_{\mathfrak{J}}} =
\hat{\mathbb{e}}_{\mathfrak{J}}$. -/
@[simp]
theorem voigtVecGen_symBasisMat (R : Type*) [CommRing R] [Invertible (2 : R)] (J : Fin 6) :
    voigtVecGen (symBasisMat R J) = Pi.single J 1 := by
  have htwo : ⅟(2 : R) * (1 + 1) = 1 := by
    rw [one_add_one_eq_two]
    exact invOf_mul_self (2 : R)
  ext K
  dsimp only [symBasisMat]
  fin_cases J <;> fin_cases K <;>
    simp [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one, Elasticity.voigtIdx_two,
      Elasticity.voigtIdx_three, Elasticity.voigtIdx_four, Elasticity.voigtIdx_five,
      symOuterProd_apply, htwo]

/-- Decomposition of any symmetric $3 \times 3$ matrix $\boldsymbol{\sigma}$ in the basis
$\{\overset{=}{\mathbb{e}}_{\mathfrak{J}}\}$ and of $\overrightarrow{\boldsymbol{\sigma}}$ in the
standard basis of $R^6$. -/
theorem eq_sum_symBasisMat {R : Type*} [CommRing R] [Invertible (2 : R)]
    {σ : Matrix (Fin 3) (Fin 3) R} (hσ : σ.IsSymm) :
    σ = ∑ J : Fin 6, voigtVecGen σ J • symBasisMat R J ∧
      voigtVecGen σ = ∑ J : Fin 6, voigtVecGen σ J • Pi.single J 1 := by
  have hv : voigtVecGen σ = ∑ J : Fin 6, voigtVecGen σ J • Pi.single J 1 := by
    ext K; simp [Pi.single_apply]
  refine ⟨?_, hv⟩
  have hsym_sum : (∑ J : Fin 6, voigtVecGen σ J • symBasisMat R J).IsSymm :=
    (SymMatrix3 R).sum_mem fun J _ ↦ (SymMatrix3 R).smul_mem _ (isSymm_symBasisMat R J)
  have hvec : voigtVecGen σ = voigtVecGen (∑ J : Fin 6, voigtVecGen σ J • symBasisMat R J) := by
    ext K
    have hmap : voigtVecGen (∑ J : Fin 6, voigtVecGen σ J • symBasisMat R J) K =
        ∑ J : Fin 6, voigtVecGen σ J * voigtVecGen (symBasisMat R J) K := by
      simp only [voigtVecGen_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hmap]
    simp_rw [voigtVecGen_symBasisMat]
    simp [Pi.single_apply]
  have hmat := congrArg voigtMatGen hvec
  rwa [voigtMatGen_voigtVecGen hσ, voigtMatGen_voigtVecGen hsym_sum] at hmat

/-- Constitutive law equivalence in Voigt notation: for symmetric $\boldsymbol{\sigma},
\boldsymbol{\epsilon} \in \mathcal{S}_2(R)$ and $\mathbf{C} \in \mathcal{S}_4(R)$,
$\boldsymbol{\sigma} = \mathbf{C}\boldsymbol{\epsilon} \iff
\overrightarrow{\boldsymbol{\sigma}} = (\overset{=}{\mathbf{C}} D^\dagger)
\overrightarrow{\boldsymbol{\epsilon}}$. -/
theorem constitutive_law_voigt_iff {R : Type*} [CommRing R] {C : FourthOrderGen R}
    (hC : IsElasticSymm C) {σ ε : Matrix (Fin 3) (Fin 3) R} (hσ : σ.IsSymm) (hε : ε.IsSymm) :
    σ = tensorAct C ε ↔
      voigtVecGen σ = (voigtTensorMat C * voigtDaggerDiag R) *ᵥ voigtVecGen ε := by
  rw [← (voigtVecGen_tensorAct hC hε).1]
  exact ⟨fun h ↦ congrArg voigtVecGen h, fun h ↦ by
    have h1 := congrArg voigtMatGen h
    rwa [voigtMatGen_voigtVecGen hσ, voigtMatGen_voigtVecGen (isSymm_tensorAct hC ε)] at h1⟩

/-- Predicate that $\mathbf{C}, \mathbf{S} \in \mathcal{S}_4(R)$ are mutually inverse Hooke
stiffness and compliance tensors on $\mathcal{S}_2(R)$. -/
def IsInverseHookePair {R : Type*} [CommSemiring R] (C S : FourthOrderGen R) : Prop :=
  IsElasticSymm C ∧ IsElasticSymm S ∧
    (∀ χ : Matrix (Fin 3) (Fin 3) R, χ.IsSymm → tensorAct S (tensorAct C χ) = χ) ∧
    (∀ χ : Matrix (Fin 3) (Fin 3) R, χ.IsSymm → tensorAct C (tensorAct S χ) = χ)
theorem isInverseHookePair_def {R : Type*} [CommSemiring R] (C S : FourthOrderGen R) :
    IsInverseHookePair C S = (IsElasticSymm C ∧ IsElasticSymm S ∧
      (∀ χ : Matrix (Fin 3) (Fin 3) R, χ.IsSymm → tensorAct S (tensorAct C χ) = χ) ∧
      (∀ χ : Matrix (Fin 3) (Fin 3) R, χ.IsSymm → tensorAct C (tensorAct S χ) = χ)) := by rfl

/-- Equivalence $\boldsymbol{\sigma} = \mathbf{C}\boldsymbol{\epsilon} \iff
\boldsymbol{\epsilon} = \mathbf{S}\boldsymbol{\sigma}$ for symmetric $\boldsymbol{\sigma},
\boldsymbol{\epsilon} \in \mathcal{S}_2(R)$ when $\mathbf{C} = \mathbf{S}^{-1}$. -/
theorem constitutive_law_inverse_iff {R : Type*} [CommSemiring R] {C S : FourthOrderGen R}
    (hCS : IsInverseHookePair C S) {σ ε : Matrix (Fin 3) (Fin 3) R} (hσ : σ.IsSymm)
    (hε : ε.IsSymm) : σ = tensorAct C ε ↔ ε = tensorAct S σ :=
  ⟨fun h ↦ by rw [h, hCS.2.2.1 ε hε], fun h ↦ by rw [h, hCS.2.2.2 σ hσ]⟩

/-- Exact matrix product relations between $\overset{=}{\mathbf{S}}$,
${}^\dagger\overset{=}{\mathbf{C}}{}^\dagger$, ${}^\dagger\overset{=}{\mathbf{S}}{}^\dagger$, and
$\overset{=}{\mathbf{C}}$ when $\mathbf{S} = \mathbf{C}^{-1}$ on $\mathcal{S}_2(R)$. -/
theorem voigtTensorMat_mul_voigtDoubleDagger {R : Type*} [CommRing R] [Invertible (2 : R)]
    {C S : FourthOrderGen R} (hCS : IsInverseHookePair C S) :
    voigtTensorMat S * voigtDoubleDagger C = 1 ∧
      voigtDoubleDagger C * voigtTensorMat S = 1 ∧
      voigtDoubleDagger S * voigtTensorMat C = 1 ∧
      voigtTensorMat C * voigtDoubleDagger S = 1 := by
  rcases hCS with ⟨hC, hS, hSC, hCS⟩
  let Dinv : Matrix (Fin 6) (Fin 6) R :=
    Matrix.diagonal ![1, 1, 1, ⅟(2 : R), ⅟(2 : R), ⅟(2 : R)]
  have htwo : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  have htwo' : ⅟(2 : R) * 2 = 1 := invOf_mul_self (2 : R)
  have hDDinv : voigtDaggerDiag R * Dinv = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [voigtDaggerDiag_def, Dinv, htwo]
  have hDinvD : Dinv * voigtDaggerDiag R = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [voigtDaggerDiag_def, Dinv, htwo']
  have hprodSC : (voigtTensorMat S * voigtDaggerDiag R) *
      (voigtTensorMat C * voigtDaggerDiag R) = 1 := by
    ext a b
    have hvec := congr_fun (congrArg voigtVecGen
      (hSC (voigtMatGen (Pi.single b 1)) (isSymm_voigtMatGen _))) a
    rw [(voigtVecGen_tensorAct hS (isSymm_tensorAct hC _)).1,
      (voigtVecGen_tensorAct hC (isSymm_voigtMatGen _)).1,
      voigtVecGen_voigtMatGen, mulVec_mulVec] at hvec
    rwa [mulVec_single_one, col_apply, Pi.single_apply, ← Matrix.one_apply] at hvec
  have hprodCS : (voigtTensorMat C * voigtDaggerDiag R) *
      (voigtTensorMat S * voigtDaggerDiag R) = 1 := by
    ext a b
    have hvec := congr_fun (congrArg voigtVecGen
      (hCS (voigtMatGen (Pi.single b 1)) (isSymm_voigtMatGen _))) a
    rw [(voigtVecGen_tensorAct hC (isSymm_tensorAct hS _)).1,
      (voigtVecGen_tensorAct hS (isSymm_voigtMatGen _)).1,
      voigtVecGen_voigtMatGen, mulVec_mulVec] at hvec
    rwa [mulVec_single_one, col_apply, Pi.single_apply, ← Matrix.one_apply] at hvec
  have h1 : voigtTensorMat S * voigtDoubleDagger C = 1 := by
    calc voigtTensorMat S * voigtDoubleDagger C
        = (voigtTensorMat S * voigtDaggerDiag R) *
            (voigtTensorMat C * voigtDaggerDiag R) * Dinv * voigtDaggerDiag R := by
          simp only [voigtDoubleDagger_def, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (voigtDaggerDiag R) Dinv, hDDinv, Matrix.one_mul]
      _ = 1 := by rw [hprodSC, Matrix.one_mul, hDinvD]
  have h4 : voigtTensorMat C * voigtDoubleDagger S = 1 := by
    calc voigtTensorMat C * voigtDoubleDagger S
        = (voigtTensorMat C * voigtDaggerDiag R) *
            (voigtTensorMat S * voigtDaggerDiag R) * Dinv * voigtDaggerDiag R := by
          simp only [voigtDoubleDagger_def, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (voigtDaggerDiag R) Dinv, hDDinv, Matrix.one_mul]
      _ = 1 := by rw [hprodCS, Matrix.one_mul, hDinvD]
  have h2 : voigtDoubleDagger C * voigtTensorMat S = 1 := by
    have ht := congrArg Matrix.transpose h1
    rwa [transpose_mul, (isSymm_voigtDoubleDagger hC).eq, (isSymm_voigtTensorMat hS).eq,
      transpose_one] at ht
  have h3 : voigtDoubleDagger S * voigtTensorMat C = 1 := by
    have ht := congrArg Matrix.transpose h4
    rwa [transpose_mul, (isSymm_voigtDoubleDagger hS).eq, (isSymm_voigtTensorMat hC).eq,
      transpose_one] at ht
  exact ⟨h1, h2, h3, h4⟩

/-- First Voigt inverse identity:
$\overset{=}{\mathbf{S}} = ({}^\dagger\overset{=}{\mathbf{C}}{}^\dagger)^{-1}$. -/
theorem voigtTensorMat_eq_inv_voigtDoubleDagger {R : Type*} [CommRing R] [Invertible (2 : R)]
    {C S : FourthOrderGen R} (hCS : IsInverseHookePair C S) :
    voigtTensorMat S = (voigtDoubleDagger C)⁻¹ := by
  obtain ⟨h1, h2, _, _⟩ := voigtTensorMat_mul_voigtDoubleDagger hCS
  let _ : Invertible (voigtDoubleDagger C) := ⟨voigtTensorMat S, h1, h2⟩
  exact invOf_eq_nonsing_inv (voigtDoubleDagger C)

/-- Second Voigt inverse identity:
${}^\dagger\overset{=}{\mathbf{S}}{}^\dagger = (\overset{=}{\mathbf{C}})^{-1}$. -/
theorem voigtDoubleDagger_eq_inv_voigtTensorMat {R : Type*} [CommRing R] [Invertible (2 : R)]
    {C S : FourthOrderGen R} (hCS : IsInverseHookePair C S) :
    voigtDoubleDagger S = (voigtTensorMat C)⁻¹ := by
  obtain ⟨_, _, h3, h4⟩ := voigtTensorMat_mul_voigtDoubleDagger hCS
  let _ : Invertible (voigtTensorMat C) := ⟨voigtDoubleDagger S, h3, h4⟩
  exact invOf_eq_nonsing_inv (voigtTensorMat C)

end Papers.arxiv_2403_02862
