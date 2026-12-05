module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, "Efficient discretization
   of the Laplacian on complex geometries", arXiv:2404.09050, https://arxiv.org/abs/2404.09050.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.ContinuousSBP.SingleBlock

/-!
# Single-Block Continuous SBP Operators (Section 2)

Formalization of Section 2 of Gustav Eriksson, *Efficient discretization of the Laplacian on
complex geometries* (`arXiv:2404.09050`, 2024):

- 1D endpoint vectors `e_l, e_r`, weighted inner product `(u, v)_H` and norm squared `‖u‖_H²`,
  Definition 1 (`IsPaperFirstDerivSBP`, eq. `5`) and equivalence with `IsFirstDerivSBP`,
  GLL polynomial exactness (`gll_poly_exact`), and 1D variable-coefficient second derivative
  `varCoeffSecondDeriv1D` (eq. `6`).
- 2D Kronecker tensor-product operators (eq. `7`), curvilinear Laplacian in exact paper term order
  (eq. `8`), metrics and physical first derivatives (eqs. `9–11`), matrix-product boundary
  quadratures `H_k = H e_k W_r e_kᵀ` (eqs. `12–13`), explicit outward unit normals
  `(n_k^{(1)}, n_k^{(2)})` satisfying unit length, tangent orthogonality, and eq. `(15)`,
  and the single-block discrete Green's first identity (eq. `14`).

## Main declarations

- `Papers.arxiv_2404_09050`: `sbpInner`, `sbpNormSq`, `IsPaperFirstDerivSBP`,
  `isPaperFirstDerivSBP_iff_isFirstDerivSBP`, `gll_poly_exact`, `varCoeffSecondDeriv1D`,
  `tensor2D_eqs`, `physLaplacian_eq_paper`, `physVolumeNorm_eq_paper`,
  `faceNormWest_eq_matrixProd`, `faceNormEast_eq_matrixProd`, `faceNormSouth_eq_matrixProd`,
  `faceNormNorth_eq_matrixProd`, `unitNormalWestX`, `unitNormalWestY`, `unitNormalEastX`,
  `unitNormalEastY`, `unitNormalSouthX`, `unitNormalSouthY`, `unitNormalNorthX`,
  `unitNormalNorthY`, `normalDerivWest_eq_paper`, `normalDerivEast_eq_paper`,
  `normalDerivSouth_eq_paper`, `normalDerivNorth_eq_paper`, `singleBlock_greensFirstIdentity`.

## Source correspondence

- `report.tex` (Section 2, `arXiv:2404.09050v1`):
  eqs. `(3)–(6)`, Definition `1`, eqs. `(7)–(15)`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2404_09050

open scoped Matrix Kronecker Polynomial
open NumericalAnalysis.SummationByParts
open PaperLib.NumericalAnalysis.SummationByParts

/-! ### 1. One-Dimensional SBP Operators (Section 2.1, eqs. 3–6) -/

/-- Weighted discrete inner product `(u, v)_H = uᵀ H v` (eq. `4`). -/
def sbpInner {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u v : ι → ℝ) : ℝ := u ⬝ᵥ (H *ᵥ v)

theorem sbpInner_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u v : ι → ℝ) :
    sbpInner H u v = u ⬝ᵥ (H *ᵥ v) := rfl

/-- Weighted discrete squared norm `‖u‖_H² = (u, u)_H` (eq. `4`). -/
def sbpNormSq {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := sbpInner H u u

theorem sbpNormSq_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u : ι → ℝ) :
    sbpNormSq H u = sbpInner H u u := rfl

/-- Definition 1 (`\label{def: sbp_D1}`, eq. `5`): `D₁` is a first-derivative SBP operator for
norm `H` iff `H D₁ + D₁ᵀ H = -e_l e_lᵀ + e_r e_rᵀ`. -/
def IsPaperFirstDerivSBP {m : ℕ} (H D₁ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  H * D₁ + D₁ᵀ * H =
    -(Matrix.vecMulVec (leftBoundaryVec m) (leftBoundaryVec m)) +
      Matrix.vecMulVec (rightBoundaryVec m) (rightBoundaryVec m)

theorem isPaperFirstDerivSBP_def {m : ℕ} (H D₁ : Matrix (Fin m) (Fin m) ℝ) :
    IsPaperFirstDerivSBP H D₁ = (H * D₁ + D₁ᵀ * H =
      -(Matrix.vecMulVec (leftBoundaryVec m) (leftBoundaryVec m)) +
        Matrix.vecMulVec (rightBoundaryVec m) (rightBoundaryVec m)) := rfl

/-- For `2 ≤ m`, `IsPaperFirstDerivSBP H D₁` is equivalent to `IsFirstDerivSBP H D₁`. -/
@[simp] theorem isPaperFirstDerivSBP_iff_isFirstDerivSBP {m : ℕ} (hm : 2 ≤ m)
    (H D₁ : Matrix (Fin m) (Fin m) ℝ) :
    IsPaperFirstDerivSBP H D₁ ↔ IsFirstDerivSBP H D₁ := by
  rw [isPaperFirstDerivSBP_def, isFirstDerivSBP_iff, sbpBoundaryOp_eq_outer hm]

/-- Gauss–Lobatto–Legendre SBP operators of order `P ≥ 1` satisfy `IsPaperFirstDerivSBP` and
differentiate all polynomials of degree `≤ P` exactly. -/
theorem gll_poly_exact {P : ℕ} (hP : 1 ≤ P) :
    IsPaperFirstDerivSBP
        (Matrix.diagonal (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P))
        (gllDiffMatrix P) ∧
      ∀ p : ℝ[X], p.natDegree ≤ P →
        gllDiffMatrix P *ᵥ (fun i ↦ p.eval (gllRefNodes P i)) =
          fun i ↦ p.derivative.eval (gllRefNodes P i) :=
  ⟨(isPaperFirstDerivSBP_iff_isFirstDerivSBP (by omega) _ _).mpr (isFirstDerivSBP_gll hP),
    fun _ hp ↦ gllDiffMatrix_mulVec_eval_poly hp⟩

/-- 1D variable-coefficient second-derivative operator `D₂^(b) = D₁ diag(b) D₁` (eq. `6`). -/
def varCoeffSecondDeriv1D {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := D₁ * Matrix.diagonal b * D₁

theorem varCoeffSecondDeriv1D_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    varCoeffSecondDeriv1D D₁ b = D₁ * Matrix.diagonal b * D₁ := rfl

/-- `lineSecondDerivXi` applies `varCoeffSecondDeriv1D` along each `ξ`-line (fixed `η = j`). -/
theorem lineSecondDerivXi_eq_varCoeff {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m × Fin m → ℝ) (i j k l : Fin m) : lineSecondDerivXi D₁ b (i, j) (k, l) =
      if j = l then varCoeffSecondDeriv1D D₁ (fun r ↦ b (r, j)) i k else 0 := by
  rw [lineSecondDerivXi_apply, varCoeffSecondDeriv1D_def]

/-- `lineSecondDerivEta` applies `varCoeffSecondDeriv1D` along each `η`-line (fixed `ξ = i`). -/
theorem lineSecondDerivEta_eq_varCoeff {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m × Fin m → ℝ) (i j k l : Fin m) : lineSecondDerivEta D₁ b (i, j) (k, l) =
      if i = k then varCoeffSecondDeriv1D D₁ (fun s ↦ b (i, s)) j l else 0 := by
  rw [lineSecondDerivEta_apply, varCoeffSecondDeriv1D_def]

/-! ### 2. Two-Dimensional Curvilinear Operators and Boundary Normals (Section 2.2, eqs. 7–15) -/

/-- Exact Kronecker tensor-product form (eq. `7`) of the 2D reference operators and face
restrictions. -/
theorem tensor2D_eqs {m : ℕ} (H D₁ : Matrix (Fin m) (Fin m) ℝ) :
    tensorDξ D₁ = D₁ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      tensorDη D₁ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ D₁ ∧
      tensorHξ H = H ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      tensorHη H = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ H ∧
      faceWest m = Matrix.reindex (finOneProdEquiv m) (Equiv.refl (Fin m × Fin m))
        (Matrix.replicateRow (Fin 1) (leftBoundaryVec m) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
      faceEast m = Matrix.reindex (finOneProdEquiv m) (Equiv.refl (Fin m × Fin m))
        (Matrix.replicateRow (Fin 1) (rightBoundaryVec m) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
      faceSouth m = Matrix.reindex (prodFinOneEquiv m) (Equiv.refl (Fin m × Fin m))
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (leftBoundaryVec m)) ∧
      faceNorth m = Matrix.reindex (prodFinOneEquiv m) (Equiv.refl (Fin m × Fin m))
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (rightBoundaryVec m)) :=
  ⟨tensorDξ_def D₁, tensorDη_def D₁, tensorHξ_def H, tensorHη_def H, faceWest_eq_kronecker m,
    faceEast_eq_kronecker m, faceSouth_eq_kronecker m, faceNorth_eq_kronecker m⟩

/-- Exact eq. `(8)` expression for the physical curvilinear Laplacian:
`D_L = J⁻¹ (D_ξξ^(α₁) + D_η β D_ξ + D_ξ β D_η + D_ηη^(α₂))`. -/
theorem physLaplacian_eq_paper {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    physLaplacian D₁ x y = Matrix.diagonal (fun ij ↦ (metricJacobian D₁ x y ij)⁻¹) *
      (lineSecondDerivXi D₁ (metricAlpha1 D₁ x y) +
        tensorDη D₁ * Matrix.diagonal (metricBeta D₁ x y) * tensorDξ D₁ +
        tensorDξ D₁ * Matrix.diagonal (metricBeta D₁ x y) * tensorDη D₁ +
        lineSecondDerivEta D₁ (metricAlpha2 D₁ x y)) := by
  rw [physLaplacian_def]; congr 1; abel

/-- Physical volume norm identity `H_Ω = H_ξ H_η J` (eq. `12`). -/
theorem physVolumeNorm_eq_paper {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : physVolumeNorm ω (metricJacobian D₁ x y) =
      tensorHξ (Matrix.diagonal ω) * tensorHη (Matrix.diagonal ω) *
        Matrix.diagonal (metricJacobian D₁ x y) :=
  physVolumeNorm_eq_kronecker ω (metricJacobian D₁ x y)

private lemma matrixProd_diag_face {m : ℕ} (ω : Fin m → ℝ)
    (e : Matrix (Fin m) (Fin m × Fin m) ℝ) (W : Fin m × Fin m → ℝ)
    (c : Fin m → Fin m × Fin m) (hc : Function.Injective c)
    (he : ∀ j kl, e j kl = if c j = kl then 1 else 0) :
    Matrix.diagonal ω * (e * Matrix.diagonal W * eᵀ) =
      Matrix.diagonal (fun j ↦ ω j * (e *ᵥ W) j) := by
  have hmid : e * Matrix.diagonal W * eᵀ = Matrix.diagonal (e *ᵥ W) := by
    ext j k; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, he]
    rw [Finset.sum_eq_single (c j)]
    · simp only [↓reduceIte, one_mul]; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (c j)]
      · simp only [he, ↓reduceIte, one_mul]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hck : c k ≠ c j := fun h ↦ hjk (hc h.symm)
          simp [hjk, hck]
      · intro ab _ hab; simp [he, hab.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro ab _ hab; simp [hab.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hmid, Matrix.diagonal_mul_diagonal]

/-- West boundary quadrature matrix-product formula `H_w = H e_w W₂ e_wᵀ` (eq. `12`). -/
theorem faceNormWest_eq_matrixProd {m : ℕ} (hm : 0 < m) (ω : Fin m → ℝ)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    faceNormWest ω D₁ x y =
      Matrix.diagonal ω * (faceWest m * Matrix.diagonal (boundaryScale2 D₁ x y) * (faceWest m)ᵀ) :=
  (matrixProd_diag_face ω (faceWest m) (boundaryScale2 D₁ x y) (fun j ↦ (⟨0, hm⟩, j))
    (fun _ _ h ↦ (Prod.mk.inj h).2) fun j ⟨k, l⟩ ↦ by
      rw [faceWest_apply]; by_cases hjl : j = l <;> by_cases hk : k.1 = 0 <;>
        simp [Fin.ext_iff, hjl, hk, eq_comm]).symm

/-- East boundary quadrature matrix-product formula `H_e = H e_e W₂ e_eᵀ` (eq. `12`). -/
theorem faceNormEast_eq_matrixProd {m : ℕ} (hm : 0 < m) (ω : Fin m → ℝ)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    faceNormEast ω D₁ x y =
      Matrix.diagonal ω * (faceEast m * Matrix.diagonal (boundaryScale2 D₁ x y) * (faceEast m)ᵀ) :=
  (matrixProd_diag_face ω (faceEast m) (boundaryScale2 D₁ x y) (fun j ↦ (⟨m - 1, by omega⟩, j))
    (fun _ _ h ↦ (Prod.mk.inj h).2) fun j ⟨k, l⟩ ↦ by
      rw [faceEast_apply]; by_cases hjl : j = l <;> by_cases hk : k.1 = m - 1 <;>
        simp [Fin.ext_iff, hjl, hk, eq_comm]).symm

/-- South boundary quadrature matrix-product formula `H_s = H e_s W₁ e_sᵀ` (eq. `12`). -/
theorem faceNormSouth_eq_matrixProd {m : ℕ} (hm : 0 < m) (ω : Fin m → ℝ)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    faceNormSouth ω D₁ x y = Matrix.diagonal ω *
      (faceSouth m * Matrix.diagonal (boundaryScale1 D₁ x y) * (faceSouth m)ᵀ) :=
  (matrixProd_diag_face ω (faceSouth m) (boundaryScale1 D₁ x y) (fun i ↦ (i, ⟨0, hm⟩))
    (fun _ _ h ↦ (Prod.mk.inj h).1) fun i ⟨k, l⟩ ↦ by
      rw [faceSouth_apply]; by_cases hik : i = k <;> by_cases hl : l.1 = 0 <;>
        simp [Fin.ext_iff, hik, hl, eq_comm]).symm

/-- North boundary quadrature matrix-product formula `H_n = H e_n W₁ e_nᵀ` (eq. `12`). -/
theorem faceNormNorth_eq_matrixProd {m : ℕ} (hm : 0 < m) (ω : Fin m → ℝ)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    faceNormNorth ω D₁ x y = Matrix.diagonal ω *
      (faceNorth m * Matrix.diagonal (boundaryScale1 D₁ x y) * (faceNorth m)ᵀ) :=
  (matrixProd_diag_face ω (faceNorth m) (boundaryScale1 D₁ x y) (fun i ↦ (i, ⟨m - 1, by omega⟩))
    (fun _ _ h ↦ (Prod.mk.inj h).1) fun i ⟨k, l⟩ ↦ by
      rw [faceNorth_apply]; by_cases hik : i = k <;> by_cases hl : l.1 = m - 1 <;>
        simp [Fin.ext_iff, hik, hl, eq_comm]).symm

private lemma face_mul_diagonal {m : ℕ} (e : Matrix (Fin m) (Fin m × Fin m) ℝ)
    (f : Fin m × Fin m → ℝ) (c : Fin m → Fin m × Fin m)
    (he : ∀ j kl, e j kl = if c j = kl then 1 else 0) :
    e * Matrix.diagonal f = Matrix.diagonal (e *ᵥ f) * e := by
  ext j kl; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, he]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (c j)]
  · simp only [he, ↓reduceIte, one_mul]; split_ifs with h <;> simp [h]
  · intro ab _ hab; simp [he, hab.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- West face outward unit normal `x`-component diagonal matrix `n_w^{(1)}`. -/
noncomputable def unitNormalWestX {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (faceWest m *ᵥ fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * (-metricYη D₁ y ij))

/-- West face outward unit normal `y`-component diagonal matrix `n_w^{(2)}`. -/
noncomputable def unitNormalWestY {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (faceWest m *ᵥ fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * metricXη D₁ x ij)

/-- East face outward unit normal `x`-component diagonal matrix `n_e^{(1)}`. -/
noncomputable def unitNormalEastX {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (faceEast m *ᵥ fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * metricYη D₁ y ij)

/-- East face outward unit normal `y`-component diagonal matrix `n_e^{(2)}`. -/
noncomputable def unitNormalEastY {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (faceEast m *ᵥ fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * (-metricXη D₁ x ij))

/-- South face outward unit normal `x`-component diagonal matrix `n_s^{(1)}`. -/
noncomputable def unitNormalSouthX {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (faceSouth m *ᵥ fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * metricYξ D₁ y ij)

/-- South face outward unit normal `y`-component diagonal matrix `n_s^{(2)}`. -/
noncomputable def unitNormalSouthY {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (faceSouth m *ᵥ fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * (-metricXξ D₁ x ij))

/-- North face outward unit normal `x`-component diagonal matrix `n_n^{(1)}`. -/
noncomputable def unitNormalNorthX {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (faceNorth m *ᵥ fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * (-metricYξ D₁ y ij))

/-- North face outward unit normal `y`-component diagonal matrix `n_n^{(2)}`. -/
noncomputable def unitNormalNorthY {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (faceNorth m *ᵥ fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * metricXξ D₁ x ij)

/-- West normal vector `(n_w^{(1)}, n_w^{(2)})` has unit Euclidean length and is orthogonal to the
tangential metric vector `(X_η, Y_η)` at every west boundary node. -/
theorem unitNormalWest_unit_orthog {m : ℕ} (hm : 0 < m) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    {x y : Fin m × Fin m → ℝ} (hJ : ∀ ij, metricJacobian D₁ x y ij ≠ 0) (j : Fin m) :
    (unitNormalWestX D₁ x y j j) ^ 2 + (unitNormalWestY D₁ x y j j) ^ 2 = 1 ∧
      unitNormalWestX D₁ x y j j * metricXη D₁ x (⟨0, hm⟩, j) +
        unitNormalWestY D₁ x y j j * metricYη D₁ y (⟨0, hm⟩, j) = 0 := by
  have hW : boundaryScale2 D₁ x y (⟨0, hm⟩, j) ≠ 0 :=
    (boundaryScale2_pos_of_jacobian_ne_zero (hJ _)).ne'
  simp only [unitNormalWestX, unitNormalWestY, Matrix.diagonal_apply_eq, faceWest_mulVec hm]
  constructor
  · rw [boundaryScale2_apply] at hW ⊢
    have hnn : 0 ≤ (metricXη D₁ x (⟨0, hm⟩, j)) ^ 2 + (metricYη D₁ y (⟨0, hm⟩, j)) ^ 2 := by
      positivity
    field_simp [hW]; rw [Real.sq_sqrt hnn]; ring
  · ring

/-- East normal vector `(n_e^{(1)}, n_e^{(2)})` has unit Euclidean length and is orthogonal to the
tangential metric vector `(X_η, Y_η)` at every east boundary node. -/
theorem unitNormalEast_unit_orthog {m : ℕ} (hm : 0 < m) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    {x y : Fin m × Fin m → ℝ} (hJ : ∀ ij, metricJacobian D₁ x y ij ≠ 0) (j : Fin m) :
    (unitNormalEastX D₁ x y j j) ^ 2 + (unitNormalEastY D₁ x y j j) ^ 2 = 1 ∧
      unitNormalEastX D₁ x y j j * metricXη D₁ x (⟨m - 1, by omega⟩, j) +
        unitNormalEastY D₁ x y j j * metricYη D₁ y (⟨m - 1, by omega⟩, j) = 0 := by
  have hW : boundaryScale2 D₁ x y (⟨m - 1, by omega⟩, j) ≠ 0 :=
    (boundaryScale2_pos_of_jacobian_ne_zero (hJ _)).ne'
  simp only [unitNormalEastX, unitNormalEastY, Matrix.diagonal_apply_eq, faceEast_mulVec hm]
  constructor
  · rw [boundaryScale2_apply] at hW ⊢
    have hnn : 0 ≤ (metricXη D₁ x (⟨m - 1, by omega⟩, j)) ^ 2 +
        (metricYη D₁ y (⟨m - 1, by omega⟩, j)) ^ 2 := by positivity
    field_simp [hW]; rw [Real.sq_sqrt hnn]; ring
  · ring

/-- South normal vector `(n_s^{(1)}, n_s^{(2)})` has unit Euclidean length and is orthogonal to the
tangential metric vector `(X_ξ, Y_ξ)` at every south boundary node. -/
theorem unitNormalSouth_unit_orthog {m : ℕ} (hm : 0 < m) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    {x y : Fin m × Fin m → ℝ} (hJ : ∀ ij, metricJacobian D₁ x y ij ≠ 0) (i : Fin m) :
    (unitNormalSouthX D₁ x y i i) ^ 2 + (unitNormalSouthY D₁ x y i i) ^ 2 = 1 ∧
      unitNormalSouthX D₁ x y i i * metricXξ D₁ x (i, ⟨0, hm⟩) +
        unitNormalSouthY D₁ x y i i * metricYξ D₁ y (i, ⟨0, hm⟩) = 0 := by
  have hW : boundaryScale1 D₁ x y (i, ⟨0, hm⟩) ≠ 0 :=
    (boundaryScale1_pos_of_jacobian_ne_zero (hJ _)).ne'
  simp only [unitNormalSouthX, unitNormalSouthY, Matrix.diagonal_apply_eq, faceSouth_mulVec hm]
  constructor
  · rw [boundaryScale1_apply] at hW ⊢
    have hnn : 0 ≤ (metricXξ D₁ x (i, ⟨0, hm⟩)) ^ 2 + (metricYξ D₁ y (i, ⟨0, hm⟩)) ^ 2 := by
      positivity
    field_simp [hW]; rw [Real.sq_sqrt hnn]; ring
  · ring

/-- North normal vector `(n_n^{(1)}, n_n^{(2)})` has unit Euclidean length and is orthogonal to the
tangential metric vector `(X_ξ, Y_ξ)` at every north boundary node. -/
theorem unitNormalNorth_unit_orthog {m : ℕ} (hm : 0 < m) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    {x y : Fin m × Fin m → ℝ} (hJ : ∀ ij, metricJacobian D₁ x y ij ≠ 0) (i : Fin m) :
    (unitNormalNorthX D₁ x y i i) ^ 2 + (unitNormalNorthY D₁ x y i i) ^ 2 = 1 ∧
      unitNormalNorthX D₁ x y i i * metricXξ D₁ x (i, ⟨m - 1, by omega⟩) +
        unitNormalNorthY D₁ x y i i * metricYξ D₁ y (i, ⟨m - 1, by omega⟩) = 0 := by
  have hW : boundaryScale1 D₁ x y (i, ⟨m - 1, by omega⟩) ≠ 0 :=
    (boundaryScale1_pos_of_jacobian_ne_zero (hJ _)).ne'
  simp only [unitNormalNorthX, unitNormalNorthY, Matrix.diagonal_apply_eq, faceNorth_mulVec hm]
  constructor
  · rw [boundaryScale1_apply] at hW ⊢
    have hnn : 0 ≤ (metricXξ D₁ x (i, ⟨m - 1, by omega⟩)) ^ 2 +
        (metricYξ D₁ y (i, ⟨m - 1, by omega⟩)) ^ 2 := by positivity
    field_simp [hW]; rw [Real.sq_sqrt hnn]; ring
  · ring

/-- West normal derivative eq. `(15)`: `d_w = n_w^{(1)} e_w D_x + n_w^{(2)} e_w D_y`. -/
theorem normalDerivWest_eq_paper {m : ℕ} (hm : 0 < m) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : normalDerivWest D₁ x y =
      unitNormalWestX D₁ x y * faceWest m * physDx D₁ x y +
        unitNormalWestY D₁ x y * faceWest m * physDy D₁ x y := by
  rw [normalDerivWest_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    face_mul_diagonal (faceWest m) _ (fun j ↦ (⟨0, hm⟩, j)) (fun j ⟨k, l⟩ ↦ by
      rw [faceWest_apply]; by_cases hjl : j = l <;> by_cases hk : k.1 = 0 <;>
        simp [Fin.ext_iff, hjl, hk, eq_comm]),
    face_mul_diagonal (faceWest m) _ (fun j ↦ (⟨0, hm⟩, j)) (fun j ⟨k, l⟩ ↦ by
      rw [faceWest_apply]; by_cases hjl : j = l <;> by_cases hk : k.1 = 0 <;>
        simp [Fin.ext_iff, hjl, hk, eq_comm])]
  rfl

/-- East normal derivative eq. `(15)`: `d_e = n_e^{(1)} e_e D_x + n_e^{(2)} e_e D_y`. -/
theorem normalDerivEast_eq_paper {m : ℕ} (hm : 0 < m) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : normalDerivEast D₁ x y =
      unitNormalEastX D₁ x y * faceEast m * physDx D₁ x y +
        unitNormalEastY D₁ x y * faceEast m * physDy D₁ x y := by
  rw [normalDerivEast_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    face_mul_diagonal (faceEast m) _ (fun j ↦ (⟨m - 1, by omega⟩, j)) (fun j ⟨k, l⟩ ↦ by
      rw [faceEast_apply]; by_cases hjl : j = l <;> by_cases hk : k.1 = m - 1 <;>
        simp [Fin.ext_iff, hjl, hk, eq_comm]),
    face_mul_diagonal (faceEast m) _ (fun j ↦ (⟨m - 1, by omega⟩, j)) (fun j ⟨k, l⟩ ↦ by
      rw [faceEast_apply]; by_cases hjl : j = l <;> by_cases hk : k.1 = m - 1 <;>
        simp [Fin.ext_iff, hjl, hk, eq_comm])]
  rfl

/-- South normal derivative eq. `(15)`: `d_s = n_s^{(1)} e_s D_x + n_s^{(2)} e_s D_y`. -/
theorem normalDerivSouth_eq_paper {m : ℕ} (hm : 0 < m) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : normalDerivSouth D₁ x y =
      unitNormalSouthX D₁ x y * faceSouth m * physDx D₁ x y +
        unitNormalSouthY D₁ x y * faceSouth m * physDy D₁ x y := by
  rw [normalDerivSouth_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    face_mul_diagonal (faceSouth m) _ (fun i ↦ (i, ⟨0, hm⟩)) (fun i ⟨k, l⟩ ↦ by
      rw [faceSouth_apply]; by_cases hik : i = k <;> by_cases hl : l.1 = 0 <;>
        simp [Fin.ext_iff, hik, hl, eq_comm]),
    face_mul_diagonal (faceSouth m) _ (fun i ↦ (i, ⟨0, hm⟩)) (fun i ⟨k, l⟩ ↦ by
      rw [faceSouth_apply]; by_cases hik : i = k <;> by_cases hl : l.1 = 0 <;>
        simp [Fin.ext_iff, hik, hl, eq_comm])]
  rfl

/-- North normal derivative eq. `(15)`: `d_n = n_n^{(1)} e_n D_x + n_n^{(2)} e_n D_y`. -/
theorem normalDerivNorth_eq_paper {m : ℕ} (hm : 0 < m) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : normalDerivNorth D₁ x y =
      unitNormalNorthX D₁ x y * faceNorth m * physDx D₁ x y +
        unitNormalNorthY D₁ x y * faceNorth m * physDy D₁ x y := by
  rw [normalDerivNorth_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    face_mul_diagonal (faceNorth m) _ (fun i ↦ (i, ⟨m - 1, by omega⟩)) (fun i ⟨k, l⟩ ↦ by
      rw [faceNorth_apply]; by_cases hik : i = k <;> by_cases hl : l.1 = m - 1 <;>
        simp [Fin.ext_iff, hik, hl, eq_comm]),
    face_mul_diagonal (faceNorth m) _ (fun i ↦ (i, ⟨m - 1, by omega⟩)) (fun i ⟨k, l⟩ ↦ by
      rw [faceNorth_apply]; by_cases hik : i = k <;> by_cases hl : l.1 = m - 1 <;>
        simp [Fin.ext_iff, hik, hl, eq_comm])]
  rfl

/-- Single-block discrete Green's first identity (`\label{eq: disc_laplace_sbp}`, eq. `14`). -/
theorem singleBlock_greensFirstIdentity {m : ℕ} (B : CurvilinearBlock m) (hm : 2 ≤ m)
    (hsbp : IsPaperFirstDerivSBP (Matrix.diagonal B.ω) B.D₁)
    (hJ : ∀ ij, 0 < B.jacobian ij) (u v : Fin m × Fin m → ℝ) :
    sbpInner B.volumeNorm u (physLaplacian B.D₁ B.x B.y *ᵥ v) =
      -sbpInner B.volumeNorm (physDx B.D₁ B.x B.y *ᵥ u) (physDx B.D₁ B.x B.y *ᵥ v) -
        sbpInner B.volumeNorm (physDy B.D₁ B.x B.y *ᵥ u) (physDy B.D₁ B.x B.y *ᵥ v) +
        (sbpInner (faceNormWest B.ω B.D₁ B.x B.y) (faceWest m *ᵥ u)
            (normalDerivWest B.D₁ B.x B.y *ᵥ v) +
          sbpInner (faceNormEast B.ω B.D₁ B.x B.y) (faceEast m *ᵥ u)
            (normalDerivEast B.D₁ B.x B.y *ᵥ v) +
          sbpInner (faceNormSouth B.ω B.D₁ B.x B.y) (faceSouth m *ᵥ u)
            (normalDerivSouth B.D₁ B.x B.y *ᵥ v) +
          sbpInner (faceNormNorth B.ω B.D₁ B.x B.y) (faceNorth m *ᵥ u)
            (normalDerivNorth B.D₁ B.x B.y *ᵥ v)) :=
  B.discrete_greens_first hm ((isPaperFirstDerivSBP_iff_isFirstDerivSBP hm _ _).mp hsbp) hJ u v

end Papers.arxiv_2404_09050
