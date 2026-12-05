module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tod, "Rod Structures and Patching
   Matrices: a review", arXiv:2411.02096, https://arxiv.org/abs/2411.02096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Rod Structures and Patching Matrices

This module defines the fundamental algebraic and analytic objects of Section 2 and Section 3.4
of Paul Tod, *Rod Structures and Patching Matrices: a review* (`arXiv:2411.02096`):

- Lorentzian and Riemannian Gram (Yang) matrices `J` (equations (6) and (15)) and their
  Ernst potentials `J'` (equations (13) and (17));
- Partial derivatives `∂_r`, `∂_z`, complex Wirtinger derivative `∂_w` (`w = z + i r`),
  the axisymmetric 3D cylindrical Laplacian `Δ` (Section 2.1), and Yang's operator (equation (11));
- The vacuum field equations (7)–(10) and twist potential relation `IsTwistPotential`;
- Patching matrices `P(z) = J'(0, z)` (equation (18)), congruence actions `C * P * Cᵀ`,
  Gibbons–Hawking/Fletcher–Woodhouse change-of-Killing-vector matrices (equation (58)),
  and the node-passing transformations `passNode` and `passNodeInv` (equation (27)).
-/

namespace Papers.arxiv_2411_02096

noncomputable section

public section

open Matrix

/-! ### Gram (Yang) and Ernst Matrices (Section 2.1) -/

/-- The Lorentzian `2 × 2` Gram (Yang) matrix `J` in Weyl–Papapetrou form (equation (6)). -/
def lorentzianGram (f ω r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f, -ω * f; -ω * f, ω ^ 2 * f - r ^ 2 / f]

theorem lorentzianGram_def (f ω r : ℝ) :
    lorentzianGram f ω r = !![f, -ω * f; -ω * f, ω ^ 2 * f - r ^ 2 / f] := by rfl

@[simp]
theorem lorentzianGram_apply_00 (f ω r : ℝ) : lorentzianGram f ω r 0 0 = f := by rfl

@[simp]
theorem lorentzianGram_apply_01 (f ω r : ℝ) : lorentzianGram f ω r 0 1 = -ω * f := by rfl

@[simp]
theorem lorentzianGram_apply_10 (f ω r : ℝ) : lorentzianGram f ω r 1 0 = -ω * f := by rfl

@[simp]
theorem lorentzianGram_apply_11 (f ω r : ℝ) :
    lorentzianGram f ω r 1 1 = ω ^ 2 * f - r ^ 2 / f := by rfl

/-- The Lorentzian Gram matrix is symmetric. -/
theorem lorentzianGram_transpose (f ω r : ℝ) :
    (lorentzianGram f ω r)ᵀ = lorentzianGram f ω r := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the Lorentzian Gram matrix: `det J = -r^2` (equation (2)). -/
theorem det_lorentzianGram {f : ℝ} (hf : f ≠ 0) (ω r : ℝ) :
    (lorentzianGram f ω r).det = -(r ^ 2) := by
  rw [lorentzianGram_def, Matrix.det_fin_two_of]
  field_simp [hf]
  ring

/-- The Riemannian `2 × 2` Gram (Yang) matrix `J` in Weyl–Papapetrou form (equation (15)). -/
def riemannianGram (f ω r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f, -ω * f; -ω * f, ω ^ 2 * f + r ^ 2 / f]

theorem riemannianGram_def (f ω r : ℝ) :
    riemannianGram f ω r = !![f, -ω * f; -ω * f, ω ^ 2 * f + r ^ 2 / f] := by rfl

@[simp]
theorem riemannianGram_apply_00 (f ω r : ℝ) : riemannianGram f ω r 0 0 = f := by rfl

@[simp]
theorem riemannianGram_apply_01 (f ω r : ℝ) : riemannianGram f ω r 0 1 = -ω * f := by rfl

@[simp]
theorem riemannianGram_apply_10 (f ω r : ℝ) : riemannianGram f ω r 1 0 = -ω * f := by rfl

@[simp]
theorem riemannianGram_apply_11 (f ω r : ℝ) :
    riemannianGram f ω r 1 1 = ω ^ 2 * f + r ^ 2 / f := by rfl

/-- The Riemannian Gram matrix is symmetric. -/
theorem riemannianGram_transpose (f ω r : ℝ) :
    (riemannianGram f ω r)ᵀ = riemannianGram f ω r := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the Riemannian Gram matrix: `det J = r^2` (equation (3)). -/
theorem det_riemannianGram {f : ℝ} (hf : f ≠ 0) (ω r : ℝ) :
    (riemannianGram f ω r).det = r ^ 2 := by
  rw [riemannianGram_def, Matrix.det_fin_two_of]
  field_simp [hf]
  ring

/-- The Lorentzian `2 × 2` Ernst potential matrix `J'` (equation (13)). -/
def lorentzianErnst (f ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f⁻¹, -ψ / f; -ψ / f, (ψ ^ 2 + f ^ 2) / f]

theorem lorentzianErnst_def (f ψ : ℝ) :
    lorentzianErnst f ψ = !![f⁻¹, -ψ / f; -ψ / f, (ψ ^ 2 + f ^ 2) / f] := by rfl

@[simp]
theorem lorentzianErnst_apply_00 (f ψ : ℝ) : lorentzianErnst f ψ 0 0 = f⁻¹ := by rfl

@[simp]
theorem lorentzianErnst_apply_01 (f ψ : ℝ) : lorentzianErnst f ψ 0 1 = -ψ / f := by rfl

@[simp]
theorem lorentzianErnst_apply_10 (f ψ : ℝ) : lorentzianErnst f ψ 1 0 = -ψ / f := by rfl

@[simp]
theorem lorentzianErnst_apply_11 (f ψ : ℝ) :
    lorentzianErnst f ψ 1 1 = (ψ ^ 2 + f ^ 2) / f := by rfl

/-- The Lorentzian Ernst matrix is symmetric. -/
theorem lorentzianErnst_transpose (f ψ : ℝ) :
    (lorentzianErnst f ψ)ᵀ = lorentzianErnst f ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the Lorentzian Ernst matrix: `det J' = 1` (equation (13)). -/
theorem det_lorentzianErnst {f : ℝ} (hf : f ≠ 0) (ψ : ℝ) :
    (lorentzianErnst f ψ).det = 1 := by
  rw [lorentzianErnst_def, Matrix.det_fin_two_of]
  field_simp [hf]
  ring

/-- The Riemannian `2 × 2` Ernst potential matrix `J'` (equation (17)). -/
def riemannianErnst (f ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f⁻¹, -ψ / f; -ψ / f, (ψ ^ 2 - f ^ 2) / f]

theorem riemannianErnst_def (f ψ : ℝ) :
    riemannianErnst f ψ = !![f⁻¹, -ψ / f; -ψ / f, (ψ ^ 2 - f ^ 2) / f] := by rfl

@[simp]
theorem riemannianErnst_apply_00 (f ψ : ℝ) : riemannianErnst f ψ 0 0 = f⁻¹ := by rfl

@[simp]
theorem riemannianErnst_apply_01 (f ψ : ℝ) : riemannianErnst f ψ 0 1 = -ψ / f := by rfl

@[simp]
theorem riemannianErnst_apply_10 (f ψ : ℝ) : riemannianErnst f ψ 1 0 = -ψ / f := by rfl

@[simp]
theorem riemannianErnst_apply_11 (f ψ : ℝ) :
    riemannianErnst f ψ 1 1 = (ψ ^ 2 - f ^ 2) / f := by rfl

/-- The Riemannian Ernst matrix is symmetric. -/
theorem riemannianErnst_transpose (f ψ : ℝ) :
    (riemannianErnst f ψ)ᵀ = riemannianErnst f ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the Riemannian Ernst matrix: `det J' = -1` (equation (17)). -/
theorem det_riemannianErnst {f : ℝ} (hf : f ≠ 0) (ψ : ℝ) :
    (riemannianErnst f ψ).det = -1 := by
  rw [riemannianErnst_def, Matrix.det_fin_two_of]
  field_simp [hf]
  ring

/-- Explicit inverse of any `2 × 2` real matrix. -/
theorem inv_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹ = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-! ### Partial Derivatives, Cylindrical Laplacian, and Yang's Operator (Section 2.1) -/

/-- Partial derivative with respect to the first coordinate `r` of `(r, z) ∈ ℝ × ℝ`. -/
def partialR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun r' ↦ F (r', p.2)) p.1

theorem partialR_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialR F p = deriv (fun r' ↦ F (r', p.2)) p.1 := by rfl

/-- Partial derivative with respect to the second coordinate `z` of `(r, z) ∈ ℝ × ℝ`. -/
def partialZ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun z' ↦ F (p.1, z')) p.2

theorem partialZ_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialZ F p = deriv (fun z' ↦ F (p.1, z')) p.2 := by rfl

/-- Complex Wirtinger derivative `∂_w = (1/2)(∂_z - i ∂_r)` for `w = z + i r` (equation (12)). -/
def partialW (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * (partialZ F p - Complex.I * partialR F p)

theorem partialW_def (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialW F p = (1 / 2 : ℂ) * (partialZ F p - Complex.I * partialR F p) := by rfl

/-- Componentwise `r`-partial derivative of a `2 × 2` real matrix field. -/
def partialRMat (J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ partialR (fun q ↦ J q i j) p

@[simp]
theorem partialRMat_apply (J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) (i j : Fin 2) :
    partialRMat J p i j = partialR (fun q ↦ J q i j) p := by rfl

/-- Componentwise `z`-partial derivative of a `2 × 2` real matrix field. -/
def partialZMat (J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ partialZ (fun q ↦ J q i j) p

@[simp]
theorem partialZMat_apply (J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) (i j : Fin 2) :
    partialZMat J p i j = partialZ (fun q ↦ J q i j) p := by rfl

/-- Componentwise Wirtinger `∂_w` derivative of a `2 × 2` real matrix field lifted to `ℂ`. -/
def partialWMat (J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ partialW (fun q ↦ (J q i j : ℂ)) p

@[simp]
theorem partialWMat_apply (J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) (i j : Fin 2) :
    partialWMat J p i j = partialW (fun q ↦ (J q i j : ℂ)) p := by rfl

/-- Axisymmetric 3D flat-space Laplacian in cylindrical coordinates:
`Δ F(r, z) = F_rr + r⁻¹ F_r + F_zz` (Section 2.1). -/
def cylLaplacian (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialR (partialR F) p + p.1⁻¹ * partialR F p + partialZ (partialZ F) p

theorem cylLaplacian_def (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    cylLaplacian F p =
      partialR (partialR F) p + p.1⁻¹ * partialR F p + partialZ (partialZ F) p := by rfl

/-- Complex-valued axisymmetric 3D cylindrical Laplacian `Δ F(r, z) = F_rr + r⁻¹ F_r + F_zz`. -/
def cylLaplacianC (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialR (partialR F) p + (p.1 : ℂ)⁻¹ * partialR F p + partialZ (partialZ F) p

theorem cylLaplacianC_def (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    cylLaplacianC F p =
      partialR (partialR F) p + (p.1 : ℂ)⁻¹ * partialR F p + partialZ (partialZ F) p := by rfl

/-- Yang's differential operator `r⁻¹ ∂_r(r J⁻¹ ∂_r J) + ∂_z(J⁻¹ ∂_z J)` (equation (11)). -/
def yangOp (J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  p.1⁻¹ • partialRMat (fun q ↦ q.1 • ((J q)⁻¹ * partialRMat J q)) p +
    partialZMat (fun q ↦ (J q)⁻¹ * partialZMat J q) p

theorem yangOp_def (J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    yangOp J p =
      p.1⁻¹ • partialRMat (fun q ↦ q.1 • ((J q)⁻¹ * partialRMat J q)) p +
        partialZMat (fun q ↦ (J q)⁻¹ * partialZMat J q) p := by rfl

/-! ### Field Equations and Twist Potentials (Section 2.1) -/

/-- The Lorentzian stationary axisymmetric vacuum equations (7) and (8) at `p = (r, z)`. -/
def LorentzianVacuumEqs (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  cylLaplacian (fun q ↦ Real.log (f q)) p =
      -(f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2) ∧
    partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
      partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p = 0

theorem lorentzianVacuumEqs_iff (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    LorentzianVacuumEqs f ω p ↔
      cylLaplacian (fun q ↦ Real.log (f q)) p =
          -(f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2) ∧
        partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
          partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p = 0 := by rfl

/-- The Riemannian toric Ricci-flat vacuum equations (counterparts of (7) and (8)) at `p`. -/
def RiemannianVacuumEqs (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  cylLaplacian (fun q ↦ Real.log (f q)) p =
      (f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2) ∧
    partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
      partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p = 0

theorem riemannianVacuumEqs_iff (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    RiemannianVacuumEqs f ω p ↔
      cylLaplacian (fun q ↦ Real.log (f q)) p =
          (f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2) ∧
        partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
          partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p = 0 := by rfl

/-- The Lorentzian conformal-factor equations (9) and (10) for `k` at `p = (r, z)`. -/
def LorentzianConformalEqs (f ω k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  partialR k p =
      p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) -
        f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2) ∧
    partialZ k p =
      p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) -
        f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p)

theorem lorentzianConformalEqs_iff (f ω k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    LorentzianConformalEqs f ω k p ↔
      partialR k p =
          p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) -
            f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2) ∧
        partialZ k p =
          p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) -
            f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p) := by rfl

/-- The Riemannian conformal-factor equations (counterparts of (9) and (10)) for `k` at `p`. -/
def RiemannianConformalEqs (f ω k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  partialR k p =
      p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) +
        f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2) ∧
    partialZ k p =
      p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) +
        f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p)

theorem riemannianConformalEqs_iff (f ω k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    RiemannianConformalEqs f ω k p ↔
      partialR k p =
          p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) +
            f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2) ∧
        partialZ k p =
          p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) +
            f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p) := by rfl

/-- Twist potential relation `ψ_r = (f^2 / r) ω_z`, `ψ_z = -(f^2 / r) ω_r` (Section 2.1). -/
def IsTwistPotential (f ω ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  partialR ψ p = (f p ^ 2 / p.1) * partialZ ω p ∧
    partialZ ψ p = -((f p ^ 2 / p.1) * partialR ω p)

theorem isTwistPotential_iff (f ω ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsTwistPotential f ω ψ p ↔
      partialR ψ p = (f p ^ 2 / p.1) * partialZ ω p ∧
        partialZ ψ p = -((f p ^ 2 / p.1) * partialR ω p) := by rfl

/-! ### Patching Matrices, Congruence Actions, and Passing by a Node (Sections 2.2, 3.4, 4.5.2) -/

/-- Patching matrix `P(z) = J'(0, z)` obtained by restricting the Ernst potential to `r = 0`
(equation (18)). -/
def patchingMatrix (J' : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  J' (0, z)

@[simp]
theorem patchingMatrix_apply (J' : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ) :
    patchingMatrix J' z = J' (0, z) := by rfl

/-- Congruence transformation `P ↦ C * P * Cᵀ` of patching matrices (Sections 2.2, 3.4, 4.5.2). -/
def patchConj (C P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  C * P * Cᵀ

theorem patchConj_def (C P : Matrix (Fin 2) (Fin 2) ℝ) :
    patchConj C P = C * P * Cᵀ := by rfl

/-- Congruence `C * P * Cᵀ` preserves symmetry of `P`. -/
theorem patchConj_transpose (C P : Matrix (Fin 2) (Fin 2) ℝ) (hP : Pᵀ = P) :
    (patchConj C P)ᵀ = patchConj C P := by
  simp [patchConj_def, Matrix.transpose_mul, Matrix.mul_assoc, hP]

/-- Congruence `C * P * Cᵀ` multiplies the determinant by `(det C)^2`. -/
theorem det_patchConj (C P : Matrix (Fin 2) (Fin 2) ℝ) :
    (patchConj C P).det = C.det ^ 2 * P.det := by
  rw [patchConj_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Congruence by a unimodular (`det C = ±1`) matrix preserves `det P`. -/
theorem det_patchConj_of_det_sq_eq_one {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : C.det ^ 2 = 1) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    (patchConj C P).det = P.det := by
  rw [det_patchConj, hC, one_mul]

/-- Lower unitriangular `2 × 2` matrix `[[1, 0], [c, 1]]`. -/
def unitLower (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; c, 1]

theorem unitLower_def (c : ℝ) : unitLower c = !![1, 0; c, 1] := by rfl

@[simp]
theorem det_unitLower (c : ℝ) : (unitLower c).det = 1 := by
  rw [unitLower_def, Matrix.det_fin_two_of]
  ring

/-- Upper unitriangular `2 × 2` matrix `[[1, c], [0, 1]]`. -/
def unitUpper (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, c; 0, 1]

theorem unitUpper_def (c : ℝ) : unitUpper c = !![1, c; 0, 1] := by rfl

@[simp]
theorem det_unitUpper (c : ℝ) : (unitUpper c).det = 1 := by
  rw [unitUpper_def, Matrix.det_fin_two_of]
  ring

/-- Swap matrix `[[0, 1], [1, 0]]` (Section 4.1). -/
def swapMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swapMat_def : swapMat = !![0, 1; 1, 0] := by rfl

@[simp]
theorem det_swapMat : swapMat.det = -1 := by
  rw [swapMat_def, Matrix.det_fin_two_of]
  ring

/-- Adding a constant `c` to the twist potential `ψ` in the Lorentzian Ernst matrix `J'`
is equivalent to congruence by `unitLower (-c)` (Section 2.2). -/
theorem lorentzianErnst_add_const (f ψ c : ℝ) :
    lorentzianErnst f (ψ + c) = patchConj (unitLower (-c)) (lorentzianErnst f ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzianErnst_def, patchConj_def, unitLower_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Adding a constant `c` to the twist potential `ψ` in the Riemannian Ernst matrix `J'`
is equivalent to congruence by `unitLower (-c)` (Section 2.2, Section 4.3). -/
theorem riemannianErnst_add_const (f ψ c : ℝ) :
    riemannianErnst f (ψ + c) = patchConj (unitLower (-c)) (riemannianErnst f ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [riemannianErnst_def, patchConj_def, unitLower_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- The Fletcher–Woodhouse / Gibbons–Hawking `z`-dependent unimodular transformation matrix
`C(z) = [[α⁻¹, 0], [β z + γ, α]]` (equation (58), Section 4.5.2). -/
def ghTransformMat (α β γ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α⁻¹, 0; β * z + γ, α]

theorem ghTransformMat_def (α β γ z : ℝ) :
    ghTransformMat α β γ z = !![α⁻¹, 0; β * z + γ, α] := by rfl

/-- Factorization of `ghTransformMat` into three unimodular factors (equation (58)). -/
theorem ghTransformMat_factor {α : ℝ} (hα : α ≠ 0) (β γ z : ℝ) :
    ghTransformMat α β γ z =
      !![α⁻¹, 0; 0, α] * !![1, 0; β * z / α, 1] * !![1, 0; γ / α, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ghTransformMat_def, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [hα]

/-- `ghTransformMat α β γ z` has determinant `1` whenever `α ≠ 0`. -/
theorem det_ghTransformMat {α : ℝ} (hα : α ≠ 0) (β γ z : ℝ) :
    (ghTransformMat α β γ z).det = 1 := by
  rw [ghTransformMat_def, Matrix.det_fin_two_of]
  field_simp [hα]
  ring

/-- Passing by a node at `z = a` (equation (27), Section 3.4): turns a simple pole `(2(z-a))⁻¹`
in entry `(0, 0)` into a simple zero `2(z-a)` and a simple zero `2(z-a)` in entry `(1, 1)`
into a simple pole `(2(z-a))⁻¹`. -/
def passNode (a z : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 * (z - a)) ^ 2 * P 0 0, P 0 1; P 1 0, (2 * (z - a))⁻¹ ^ 2 * P 1 1]

theorem passNode_def (a z : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    passNode a z P =
      !![(2 * (z - a)) ^ 2 * P 0 0, P 0 1; P 1 0, (2 * (z - a))⁻¹ ^ 2 * P 1 1] := by rfl

/-- Inverse node-passing transformation at `z = a` (when entry `(0, 0)` has a simple zero
`2(z-a)` and entry `(1, 1)` has a simple pole `(2(z-a))⁻¹`). -/
def passNodeInv (a z : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 * (z - a))⁻¹ ^ 2 * P 0 0, P 0 1; P 1 0, (2 * (z - a)) ^ 2 * P 1 1]

theorem passNodeInv_def (a z : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    passNodeInv a z P =
      !![(2 * (z - a))⁻¹ ^ 2 * P 0 0, P 0 1; P 1 0, (2 * (z - a)) ^ 2 * P 1 1] := by rfl

/-- `passNode` matches equation (27) explicitly on `P^+ = [[(2(z-a))⁻¹ a, b], [b, 2(z-a) c]]`. -/
theorem passNode_standardForm {a z : ℝ} (hz : z ≠ a) (A B C : ℝ) :
    passNode a z !![(2 * (z - a))⁻¹ * A, B; B, 2 * (z - a) * C] =
      !![2 * (z - a) * A, B; B, (2 * (z - a))⁻¹ * C] := by
  have h2 : 2 * (z - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [passNode_def] <;> field_simp [h2]

/-- `passNode` preserves symmetry. -/
theorem passNode_transpose (a z : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : Pᵀ = P) :
    (passNode a z P)ᵀ = passNode a z P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [passNode_def]
  · simpa [Matrix.transpose_apply] using congr_fun (congr_fun hP 0) 1
  · simpa [Matrix.transpose_apply] using congr_fun (congr_fun hP 1) 0

/-- `passNode` preserves the determinant away from the node `z = a`. -/
theorem det_passNode {a z : ℝ} (hz : z ≠ a) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    (passNode a z P).det = P.det := by
  have h2 : 2 * (z - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz)
  rw [passNode_def, Matrix.det_fin_two_of, Matrix.det_fin_two]
  field_simp [h2]

/-- `passNodeInv` preserves the determinant away from the node `z = a`. -/
theorem det_passNodeInv {a z : ℝ} (hz : z ≠ a) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    (passNodeInv a z P).det = P.det := by
  have h2 : 2 * (z - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz)
  rw [passNodeInv_def, Matrix.det_fin_two_of, Matrix.det_fin_two]
  field_simp [h2]

/-- `passNode` and `passNodeInv` are mutual inverses away from the node `z = a`. -/
theorem passNodeInv_passNode {a z : ℝ} (hz : z ≠ a) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    passNodeInv a z (passNode a z P) = P := by
  have h2 : 2 * (z - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [passNode_def, passNodeInv_def] <;> field_simp [h2]

theorem passNode_passNodeInv {a z : ℝ} (hz : z ≠ a) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    passNode a z (passNodeInv a z P) = P := by
  have h2 : 2 * (z - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [passNode_def, passNodeInv_def] <;> field_simp [h2]

end

end

end Papers.arxiv_2411_02096
