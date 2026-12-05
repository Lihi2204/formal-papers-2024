module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2406_18793.Basic

/-!
# Discrete Space, Stencil Operators, and Crank–Nicolson Step (`arXiv:2406.18793`)

Discrete boundary-constrained vector space `X_M`, unweighted and mesh-weighted discrete `L²` norms
and sesquilinear inner product, zero-extended finite-difference stencil operators (`fdPlus`,
`fdMinus`, `fdCenter`, `fdSecond`, `fdThird`) and Toeplitz matrices (`matD`, `matD2`, `matD3`),
midpoint and cubic nonlinearity vectors, literal matrix step `\label{esq_num}`
(`IsLiteralEsqNumStep`), midpoint Crank–Nicolson scheme (`IsCrankNicolsonStep`), and linear
operator equivalence (`isCrankNicolsonStep_iff_cnLinearOp`), verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open scoped Matrix

section DiscreteSpaceAndMatrices
variable {M : ℕ} {dxStep : ℝ}

/-- Membership in `X_M = {u ∈ ℂ^{M+1} | u_0 = u_{M-1} = u_M = 0}`. -/
def IsInXM (M : ℕ) (u : Fin (M + 1) → ℂ) : Prop :=
  u 0 = 0 ∧ u (Fin.last M) = 0 ∧ ∀ h : 1 ≤ M, u ⟨M - 1, by omega⟩ = 0
theorem isInXM_def (M : ℕ) (u : Fin (M + 1) → ℂ) : IsInXM M u =
    (u 0 = 0 ∧ u (Fin.last M) = 0 ∧ ∀ h : 1 ≤ M, u ⟨M - 1, by omega⟩ = 0) := by rfl
@[simp, grind =] theorem isInXM_iff {u : Fin (M + 1) → ℂ} : IsInXM M u ↔
    u 0 = 0 ∧ u (Fin.last M) = 0 ∧ ∀ h : 1 ≤ M, u ⟨M - 1, by omega⟩ = 0 := by rfl
theorem isInXM_zero (M : ℕ) : IsInXM M 0 := ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Complex linear subspace `X_M ≤ ℂ^{M+1}` vanishing at `0, M - 1, M`. -/
def discreteSpaceXM (M : ℕ) : Submodule ℂ (Fin (M + 1) → ℂ) where
  carrier := {u | IsInXM M u}; zero_mem' := isInXM_zero M
  add_mem' {u v} hu hv :=
    ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], fun h ↦ by simp [hu.2.2 h, hv.2.2 h]⟩
  smul_mem' _ {u} hu := ⟨by simp [hu.1], by simp [hu.2.1], fun h ↦ by simp [hu.2.2 h]⟩
theorem discreteSpaceXM_def (M : ℕ) :
    (discreteSpaceXM M : Set (Fin (M + 1) → ℂ)) = {u | IsInXM M u} := by rfl
@[simp, grind =] theorem mem_discreteSpaceXM_iff {u : Fin (M + 1) → ℂ} :
    u ∈ discreteSpaceXM M ↔ IsInXM M u := by rfl

/-- Unweighted squared discrete `ℓ²` norm `∑ j, ‖u j‖²`. -/
noncomputable def discreteL2Sq (u : Fin (M + 1) → ℂ) : ℝ := ∑ j, ‖u j‖ ^ 2
theorem discreteL2Sq_def (u : Fin (M + 1) → ℂ) : discreteL2Sq u = ∑ j, ‖u j‖ ^ 2 := by rfl
@[simp, grind =] theorem discreteL2Sq_apply (u : Fin (M + 1) → ℂ) :
    discreteL2Sq u = ∑ j, ‖u j‖ ^ 2 := by rfl
theorem discreteL2Sq_nonneg (u : Fin (M + 1) → ℂ) : 0 ≤ discreteL2Sq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem discreteL2Sq_zero (M : ℕ) : discreteL2Sq (0 : Fin (M + 1) → ℂ) = 0 := by simp
theorem discreteL2Sq_eq_zero_iff {u : Fin (M + 1) → ℂ} : discreteL2Sq u = 0 ↔ u = 0 := by
  rw [discreteL2Sq_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun j ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 (h j (Finset.mem_univ j))),
    fun h _ _ ↦ by simp [h]⟩

/-- Squared `EuclideanSpace` norm equals `discreteL2Sq`. -/
theorem norm_sq_euclideanSpace_eq (x : EuclideanSpace ℂ (Fin (M + 1))) :
    ‖x‖ ^ 2 = discreteL2Sq (EuclideanSpace.equiv (Fin (M + 1)) ℂ x) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; rfl

/-- Squared `EuclideanSpace` norm of `(EuclideanSpace.equiv _ ℂ).symm u` equals `discreteL2Sq u`. -/
theorem norm_sq_euclideanSpace_symm_eq (u : Fin (M + 1) → ℂ) :
    ‖(EuclideanSpace.equiv (Fin (M + 1)) ℂ).symm u‖ ^ 2 = discreteL2Sq u := by
  rw [norm_sq_euclideanSpace_eq, ContinuousLinearEquiv.apply_symm_apply]

/-- Mesh-weighted squared discrete `L²` norm `Δx * ∑ j, ‖u j‖²`. -/
noncomputable def meshL2Sq (dxStep : ℝ) (u : Fin (M + 1) → ℂ) : ℝ := dxStep * discreteL2Sq u
theorem meshL2Sq_def (dxStep : ℝ) (u : Fin (M + 1) → ℂ) :
    meshL2Sq dxStep u = dxStep * discreteL2Sq u := by rfl
@[simp, grind =] theorem meshL2Sq_apply (dxStep : ℝ) (u : Fin (M + 1) → ℂ) :
    meshL2Sq dxStep u = dxStep * discreteL2Sq u := by rfl
theorem meshL2Sq_nonneg (hdx : 0 ≤ dxStep) (u : Fin (M + 1) → ℂ) : 0 ≤ meshL2Sq dxStep u :=
  mul_nonneg hdx (discreteL2Sq_nonneg u)

/-- Discrete sesquilinear inner product `∑ j, u j * star (v j)`. -/
def discreteInner (u v : Fin (M + 1) → ℂ) : ℂ := ∑ j, u j * star (v j)
theorem discreteInner_def (u v : Fin (M + 1) → ℂ) :
    discreteInner u v = ∑ j, u j * star (v j) := by rfl
@[simp, grind =] theorem discreteInner_apply (u v : Fin (M + 1) → ℂ) :
    discreteInner u v = ∑ j, u j * star (v j) := by rfl
theorem discreteInner_self (u : Fin (M + 1) → ℂ) : discreteInner u u = (discreteL2Sq u : ℂ) := by
  rw [discreteInner_apply, discreteL2Sq_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem discreteInner_self_re (u : Fin (M + 1) → ℂ) :
    (discreteInner u u).re = discreteL2Sq u := by rw [discreteInner_self, Complex.ofReal_re]
theorem star_discreteInner (u v : Fin (M + 1) → ℂ) :
    star (discreteInner u v) = discreteInner v u := by
  simp only [discreteInner_apply, Complex.star_def, map_sum, map_mul, Complex.conj_conj, mul_comm]
theorem discreteInner_add_left (u₁ u₂ v : Fin (M + 1) → ℂ) :
    discreteInner (u₁ + u₂) v = discreteInner u₁ v + discreteInner u₂ v := by
  simp only [discreteInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem discreteInner_add_right (u v₁ v₂ : Fin (M + 1) → ℂ) :
    discreteInner u (v₁ + v₂) = discreteInner u v₁ + discreteInner u v₂ := by
  simp only [discreteInner_apply, Pi.add_apply, Complex.star_def, map_add, mul_add,
    Finset.sum_add_distrib]

/-- Zero-extension of a finite grid array `Fin (M + 1) → ℂ` to `ℤ → ℂ`. -/
def zeroExtendVec (u : Fin (M + 1) → ℂ) (k : ℤ) : ℂ :=
  if h : 0 ≤ k ∧ k ≤ M then u ⟨k.toNat, by omega⟩ else 0
theorem zeroExtendVec_def (u : Fin (M + 1) → ℂ) (k : ℤ) :
    zeroExtendVec u k = if h : 0 ≤ k ∧ k ≤ M then u ⟨k.toNat, by omega⟩ else 0 := by rfl
@[simp, grind =] theorem zeroExtendVec_apply (u : Fin (M + 1) → ℂ) (k : ℤ) :
    zeroExtendVec u k = if h : 0 ≤ k ∧ k ≤ M then u ⟨k.toNat, by omega⟩ else 0 := by rfl
theorem zeroExtendVec_coe (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    zeroExtendVec u j = u j := by
  rw [zeroExtendVec_apply]; split_ifs with h
  · congr 1
  · exfalso; exact h ⟨Int.natCast_nonneg j, by omega⟩

private noncomputable def seqPlus (dxStep : ℝ) (w : ℤ → ℂ) (k : ℤ) : ℂ :=
  (w (k + 1) - w k) / (dxStep : ℂ)
private noncomputable def seqMinus (dxStep : ℝ) (w : ℤ → ℂ) (k : ℤ) : ℂ :=
  (w k - w (k - 1)) / (dxStep : ℂ)
private noncomputable def seqCenter (dxStep : ℝ) (w : ℤ → ℂ) (k : ℤ) : ℂ :=
  (1 / 2 : ℂ) * (seqPlus dxStep w k + seqMinus dxStep w k)

/-- Forward finite-difference operator `(D⁺ u)_j = (u_{j+1} - u_j) / Δx` via zero extension. -/
noncomputable def fdPlus (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) : ℂ :=
  (zeroExtendVec u ((j : ℤ) + 1) - zeroExtendVec u j) / (dxStep : ℂ)
theorem fdPlus_def (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) : fdPlus dxStep u j =
    (zeroExtendVec u ((j : ℤ) + 1) - zeroExtendVec u j) / (dxStep : ℂ) := by rfl
@[simp, grind =] theorem fdPlus_apply (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    fdPlus dxStep u j = (zeroExtendVec u ((j : ℤ) + 1) - zeroExtendVec u j) / (dxStep : ℂ) :=
  by rfl

/-- Backward finite-difference operator `(D⁻ u)_j = (u_j - u_{j-1}) / Δx` via zero extension. -/
noncomputable def fdMinus (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) : ℂ :=
  (zeroExtendVec u j - zeroExtendVec u ((j : ℤ) - 1)) / (dxStep : ℂ)
theorem fdMinus_def (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) : fdMinus dxStep u j =
    (zeroExtendVec u j - zeroExtendVec u ((j : ℤ) - 1)) / (dxStep : ℂ) := by rfl
@[simp, grind =] theorem fdMinus_apply (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    fdMinus dxStep u j = (zeroExtendVec u j - zeroExtendVec u ((j : ℤ) - 1)) / (dxStep : ℂ) :=
  by rfl

/-- Centered first finite-difference operator `D_x u = (1 / 2) (D⁺ u + D⁻ u)`. -/
noncomputable def fdCenter (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) : ℂ :=
  (1 / 2 : ℂ) * (fdPlus dxStep u j + fdMinus dxStep u j)
theorem fdCenter_def (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    fdCenter dxStep u j = (1 / 2 : ℂ) * (fdPlus dxStep u j + fdMinus dxStep u j) := by rfl
@[simp, grind =] theorem fdCenter_apply (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    fdCenter dxStep u j = (1 / 2 : ℂ) * (fdPlus dxStep u j + fdMinus dxStep u j) := by rfl

/-- Centered second finite-difference operator `D_x² u = D⁺ D⁻ u` via zero-extended stencils. -/
noncomputable def fdSecond (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) : ℂ :=
  seqPlus dxStep (seqMinus dxStep (zeroExtendVec u)) j
theorem fdSecond_def (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    fdSecond dxStep u j = (zeroExtendVec u ((j : ℤ) + 1) - 2 * zeroExtendVec u j +
      zeroExtendVec u ((j : ℤ) - 1)) / (dxStep : ℂ) ^ 2 := by
  simp only [fdSecond, seqPlus, seqMinus]; rw [← sub_div, div_div, ← sq]; ring_nf
@[simp, grind =] theorem fdSecond_apply (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    fdSecond dxStep u j = (zeroExtendVec u ((j : ℤ) + 1) - 2 * zeroExtendVec u j +
      zeroExtendVec u ((j : ℤ) - 1)) / (dxStep : ℂ) ^ 2 := fdSecond_def dxStep u j

/-- Centered five-point third finite-difference operator `D_x³ u = D_x D⁺ D⁻ u`. -/
noncomputable def fdThird (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) : ℂ :=
  seqCenter dxStep (seqPlus dxStep (seqMinus dxStep (zeroExtendVec u))) j
theorem fdThird_def (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    fdThird dxStep u j = ((1 / 2 : ℂ) * zeroExtendVec u ((j : ℤ) + 2) -
      zeroExtendVec u ((j : ℤ) + 1) + zeroExtendVec u ((j : ℤ) - 1) -
      (1 / 2 : ℂ) * zeroExtendVec u ((j : ℤ) - 2)) / (dxStep : ℂ) ^ 3 := by
  simp only [fdThird, seqCenter, seqPlus, seqMinus, ← sub_div, ← add_div, div_div, mul_div_assoc']
  rw [show (dxStep : ℂ) * dxStep * dxStep = (dxStep : ℂ) ^ 3 by ring]; congr 1
  simp only [Int.add_sub_cancel, Int.sub_add_cancel]
  rw [show (j : ℤ) + 1 + 1 = (j : ℤ) + 2 by omega, show (j : ℤ) - 1 - 1 = (j : ℤ) - 2 by omega]
  ring
@[simp, grind =] theorem fdThird_apply (dxStep : ℝ) (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    fdThird dxStep u j = ((1 / 2 : ℂ) * zeroExtendVec u ((j : ℤ) + 2) -
      zeroExtendVec u ((j : ℤ) + 1) + zeroExtendVec u ((j : ℤ) - 1) -
      (1 / 2 : ℂ) * zeroExtendVec u ((j : ℤ) - 2)) / (dxStep : ℂ) ^ 3 := fdThird_def dxStep u j

/-- Real `(M + 1) × (M + 1)` skew-symmetric tridiagonal first-difference matrix `D`. -/
noncomputable def matD (M : ℕ) (dxStep : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j : Fin (M + 1) ↦
    if (j : ℕ) = (i : ℕ) + 1 then 1 / dxStep
    else if (i : ℕ) = (j : ℕ) + 1 then -1 / dxStep else 0
theorem matD_def (M : ℕ) (dxStep : ℝ) : matD M dxStep = Matrix.of fun i j : Fin (M + 1) ↦
    if (j : ℕ) = (i : ℕ) + 1 then 1 / dxStep
    else if (i : ℕ) = (j : ℕ) + 1 then -1 / dxStep else 0 := by rfl
@[simp, grind =] theorem matD_apply (M : ℕ) (dxStep : ℝ) (i j : Fin (M + 1)) :
    matD M dxStep i j = if (j : ℕ) = (i : ℕ) + 1 then 1 / dxStep
      else if (i : ℕ) = (j : ℕ) + 1 then -1 / dxStep else 0 := by rfl

/-- Real `(M + 1) × (M + 1)` symmetric tridiagonal second-difference matrix `D²`. -/
noncomputable def matD2 (M : ℕ) (dxStep : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j : Fin (M + 1) ↦ if (i : ℕ) = (j : ℕ) then -2 / dxStep ^ 2
    else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then 1 / dxStep ^ 2 else 0
theorem matD2_def (M : ℕ) (dxStep : ℝ) : matD2 M dxStep = Matrix.of fun i j : Fin (M + 1) ↦
    if (i : ℕ) = (j : ℕ) then -2 / dxStep ^ 2
    else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then 1 / dxStep ^ 2 else 0 := by rfl
@[simp, grind =] theorem matD2_apply (M : ℕ) (dxStep : ℝ) (i j : Fin (M + 1)) :
    matD2 M dxStep i j = if (i : ℕ) = (j : ℕ) then -2 / dxStep ^ 2
      else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then 1 / dxStep ^ 2 else 0 := by rfl

/-- Real `(M + 1) × (M + 1)` skew-symmetric pentadiagonal third-difference matrix `D³`. -/
noncomputable def matD3 (M : ℕ) (dxStep : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j : Fin (M + 1) ↦ if (j : ℕ) = (i : ℕ) + 1 then -1 / dxStep ^ 3
    else if (i : ℕ) = (j : ℕ) + 1 then 1 / dxStep ^ 3
    else if (j : ℕ) = (i : ℕ) + 2 then (1 / 2) / dxStep ^ 3
    else if (i : ℕ) = (j : ℕ) + 2 then -(1 / 2) / dxStep ^ 3 else 0
theorem matD3_def (M : ℕ) (dxStep : ℝ) : matD3 M dxStep = Matrix.of fun i j : Fin (M + 1) ↦
    if (j : ℕ) = (i : ℕ) + 1 then -1 / dxStep ^ 3
    else if (i : ℕ) = (j : ℕ) + 1 then 1 / dxStep ^ 3
    else if (j : ℕ) = (i : ℕ) + 2 then (1 / 2) / dxStep ^ 3
    else if (i : ℕ) = (j : ℕ) + 2 then -(1 / 2) / dxStep ^ 3 else 0 := by rfl
@[simp, grind =] theorem matD3_apply (M : ℕ) (dxStep : ℝ) (i j : Fin (M + 1)) :
    matD3 M dxStep i j = if (j : ℕ) = (i : ℕ) + 1 then -1 / dxStep ^ 3
      else if (i : ℕ) = (j : ℕ) + 1 then 1 / dxStep ^ 3
      else if (j : ℕ) = (i : ℕ) + 2 then (1 / 2) / dxStep ^ 3
      else if (i : ℕ) = (j : ℕ) + 2 then -(1 / 2) / dxStep ^ 3 else 0 := by rfl

/-- `matD` is skew-symmetric: `Dᵀ = -D`. -/
theorem matD_transpose (M : ℕ) (dxStep : ℝ) : (matD M dxStep)ᵀ = -matD M dxStep := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, matD_apply]
  split_ifs <;> first | omega | ring

/-- `matD2` is symmetric: `(D²)ᵀ = D²`. -/
theorem matD2_transpose (M : ℕ) (dxStep : ℝ) : (matD2 M dxStep)ᵀ = matD2 M dxStep := by
  ext i j; simp only [Matrix.transpose_apply, matD2_apply]; split_ifs <;> first | omega | ring

/-- `matD3` is skew-symmetric: `(D³)ᵀ = -D³`. -/
theorem matD3_transpose (M : ℕ) (dxStep : ℝ) : (matD3 M dxStep)ᵀ = -matD3 M dxStep := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, matD3_apply]
  split_ifs <;> first | omega | ring

/-- Evaluates a shifted Kronecker-delta sum against the zero extension `zeroExtendVec`. -/
theorem sum_ite_int_eq_zeroExtendVec (u : Fin (M + 1) → ℂ) (k : ℤ) (c : ℂ) :
    ∑ j : Fin (M + 1), (if (j : ℤ) = k then c else 0) * u j = c * zeroExtendVec u k := by
  rw [zeroExtendVec_apply]; split_ifs with hk
  · let j₀ : Fin (M + 1) := ⟨k.toNat, by omega⟩
    have hj : ∀ j : Fin (M + 1), ((j : ℤ) = k) ↔ j = j₀ := fun j ↦
      ⟨fun h ↦ Fin.ext (by have hk0 := Int.toNat_of_nonneg hk.1; change (j : ℕ) = k.toNat; omega),
       fun h ↦ by subst h; exact Int.toNat_of_nonneg hk.1⟩
    simp only [hj, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  · rw [mul_zero]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h; · exact (hk ⟨by omega, by omega⟩).elim
    · exact zero_mul _

/-- Matrix-vector action of `matD` equals `2 • fdCenter`. -/
theorem matD_mulVec_eq_two_smul_fdCenter (dxStep : ℝ) (u : Fin (M + 1) → ℂ) :
    (matD M dxStep).map Complex.ofReal *ᵥ u = (2 : ℂ) • fdCenter dxStep u := by
  ext i
  have hentry : ∀ j : Fin (M + 1), ((matD M dxStep i j : ℝ) : ℂ) * u j =
      (if (j : ℤ) = (i : ℤ) + 1 then (1 : ℂ) / dxStep else 0) * u j +
      (if (j : ℤ) = (i : ℤ) - 1 then (-1 : ℂ) / dxStep else 0) * u j := fun j ↦ by
    simp only [matD_apply]; split_ifs <;> push_cast <;> first | omega | ring
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hentry, Finset.sum_add_distrib,
    sum_ite_int_eq_zeroExtendVec, Pi.smul_apply, smul_eq_mul, fdCenter_apply, fdPlus_apply,
    fdMinus_apply, zeroExtendVec_coe, ← add_div]; ring

/-- Matrix-vector action of `matD2` equals `fdSecond`. -/
theorem matD2_mulVec_eq_fdSecond (dxStep : ℝ) (u : Fin (M + 1) → ℂ) :
    (matD2 M dxStep).map Complex.ofReal *ᵥ u = fdSecond dxStep u := by
  ext i
  have hentry : ∀ j : Fin (M + 1), ((matD2 M dxStep i j : ℝ) : ℂ) * u j =
      (if (j : ℤ) = (i : ℤ) then (-2 : ℂ) / (dxStep : ℂ) ^ 2 else 0) * u j +
      (if (j : ℤ) = (i : ℤ) + 1 then (1 : ℂ) / (dxStep : ℂ) ^ 2 else 0) * u j +
      (if (j : ℤ) = (i : ℤ) - 1 then (1 : ℂ) / (dxStep : ℂ) ^ 2 else 0) * u j := fun j ↦ by
    simp only [matD2_apply]; split_ifs <;> push_cast <;> first | omega | ring
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hentry, Finset.sum_add_distrib,
    sum_ite_int_eq_zeroExtendVec, fdSecond_apply]; ring

/-- Matrix-vector action of `matD3` equals `fdThird`. -/
theorem matD3_mulVec_eq_fdThird (dxStep : ℝ) (u : Fin (M + 1) → ℂ) :
    (matD3 M dxStep).map Complex.ofReal *ᵥ u = fdThird dxStep u := by
  ext i
  have hentry : ∀ j : Fin (M + 1), ((matD3 M dxStep i j : ℝ) : ℂ) * u j =
      (if (j : ℤ) = (i : ℤ) + 1 then (-1 : ℂ) / (dxStep : ℂ) ^ 3 else 0) * u j +
      (if (j : ℤ) = (i : ℤ) - 1 then (1 : ℂ) / (dxStep : ℂ) ^ 3 else 0) * u j +
      (if (j : ℤ) = (i : ℤ) + 2 then (1 / 2 : ℂ) / (dxStep : ℂ) ^ 3 else 0) * u j +
      (if (j : ℤ) = (i : ℤ) - 2 then (-(1 / 2 : ℂ)) / (dxStep : ℂ) ^ 3 else 0) * u j :=
    fun j ↦ by simp only [matD3_apply]; split_ifs <;> push_cast <;> first | omega | ring
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hentry, Finset.sum_add_distrib,
    sum_ite_int_eq_zeroExtendVec, fdThird_apply]; ring
end DiscreteSpaceAndMatrices

section CrankNicolsonOperators
variable {α β : ℝ → ℝ} {M : ℕ} {dxStep dtStep χ γ t : ℝ}

/-- Midpoint average `(uNext + uCurr) / 2` of two grid vectors. -/
noncomputable def midpointVec (uNext uCurr : Fin (M + 1) → ℂ) : Fin (M + 1) → ℂ :=
  fun j ↦ (uNext j + uCurr j) / 2
theorem midpointVec_def (uNext uCurr : Fin (M + 1) → ℂ) :
    midpointVec uNext uCurr = fun j ↦ (uNext j + uCurr j) / 2 := by rfl
@[simp, grind =] theorem midpointVec_apply (uNext uCurr : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    midpointVec uNext uCurr j = (uNext j + uCurr j) / 2 := by rfl

/-- Componentwise cubic Kerr nonlinearity `(|w_j|² w_j)_j`. -/
noncomputable def cubicVec (w : Fin (M + 1) → ℂ) : Fin (M + 1) → ℂ :=
  fun j ↦ ((‖w j‖ ^ 2 : ℝ) : ℂ) * w j
theorem cubicVec_def (w : Fin (M + 1) → ℂ) :
    cubicVec w = fun j ↦ ((‖w j‖ ^ 2 : ℝ) : ℂ) * w j := by rfl
@[simp, grind =] theorem cubicVec_apply (w : Fin (M + 1) → ℂ) (j : Fin (M + 1)) :
    cubicVec w j = ((‖w j‖ ^ 2 : ℝ) : ℂ) * w j := by rfl

/-- Real diagonal drift matrix `diag_j(L(j Δx, t))` at grid nodes `x_j = j Δx`. -/
noncomputable def driftDiagMat (α β : ℝ → ℝ) (M : ℕ) (dxStep t : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.diagonal fun j : Fin (M + 1) ↦ coeffL α β ((j : ℕ) * dxStep) t
theorem driftDiagMat_def (α β : ℝ → ℝ) (M : ℕ) (dxStep t : ℝ) : driftDiagMat α β M dxStep t =
    Matrix.diagonal fun j : Fin (M + 1) ↦ coeffL α β ((j : ℕ) * dxStep) t := by rfl
@[simp, grind =] theorem driftDiagMat_apply (α β : ℝ → ℝ) (M : ℕ) (dxStep t : ℝ)
    (i j : Fin (M + 1)) : driftDiagMat α β M dxStep t i j =
      if i = j then coeffL α β ((i : ℕ) * dxStep) t else 0 := by
  rw [driftDiagMat_def, Matrix.diagonal_apply]

/-- Discrete real-drift vector `(L(j Δx, t) * (D_x u)_j)_j`. -/
noncomputable def driftCenteredVec (α β : ℝ → ℝ) (dxStep t : ℝ) (u : Fin (M + 1) → ℂ) :
    Fin (M + 1) → ℂ :=
  fun j : Fin (M + 1) ↦ (coeffL α β ((j : ℕ) * dxStep) t : ℂ) * fdCenter dxStep u j
theorem driftCenteredVec_def (α β : ℝ → ℝ) (dxStep t : ℝ) (u : Fin (M + 1) → ℂ) :
    driftCenteredVec α β dxStep t u =
      fun j : Fin (M + 1) ↦ (coeffL α β ((j : ℕ) * dxStep) t : ℂ) * fdCenter dxStep u j := by rfl
@[simp, grind =] theorem driftCenteredVec_apply (α β : ℝ → ℝ) (dxStep t : ℝ)
    (u : Fin (M + 1) → ℂ) (j : Fin (M + 1)) : driftCenteredVec α β dxStep t u j =
      (coeffL α β ((j : ℕ) * dxStep) t : ℂ) * fdCenter dxStep u j := by rfl

/-- Literal matrix step equation `\eqref{esq_num}` as printed in Section 6.2. -/
def IsLiteralEsqNumStep (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr uNext JMid : Fin (M + 1) → ℂ) : Prop :=
  ((1 - (2 * Complex.I * ((dtStep * χ * (widthInv α β t) ^ 3 : ℝ) : ℂ)) •
      (matD3 M dxStep).map Complex.ofReal -
      (2 * Complex.I * ((dtStep * γ * (widthInv α β t) ^ 2 : ℝ) : ℂ)) •
      (matD2 M dxStep).map Complex.ofReal) *ᵥ uNext) =
    ((1 - (2 * Complex.I * ((dtStep * χ * (widthInv α β t) ^ 3 : ℝ) : ℂ)) •
        (matD3 M dxStep).map Complex.ofReal +
        (2 * Complex.I * ((dtStep * γ * (widthInv α β t) ^ 2 : ℝ) : ℂ)) •
        (matD2 M dxStep).map Complex.ofReal -
        ((2 * dtStep : ℝ) : ℂ) • ((driftDiagMat α β M dxStep t).map Complex.ofReal *
          (matD M dxStep).map Complex.ofReal)) *ᵥ uCurr) -
      (2 * Complex.I * (dtStep : ℂ)) • cubicVec (midpointVec uNext uCurr) +
      ((2 * dtStep : ℝ) : ℂ) • JMid
theorem isLiteralEsqNumStep_def (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr uNext JMid : Fin (M + 1) → ℂ) :
    IsLiteralEsqNumStep α β M dxStep dtStep χ γ t uCurr uNext JMid =
      (((1 - (2 * Complex.I * ((dtStep * χ * (widthInv α β t) ^ 3 : ℝ) : ℂ)) •
          (matD3 M dxStep).map Complex.ofReal -
          (2 * Complex.I * ((dtStep * γ * (widthInv α β t) ^ 2 : ℝ) : ℂ)) •
          (matD2 M dxStep).map Complex.ofReal) *ᵥ uNext) =
        ((1 - (2 * Complex.I * ((dtStep * χ * (widthInv α β t) ^ 3 : ℝ) : ℂ)) •
            (matD3 M dxStep).map Complex.ofReal +
            (2 * Complex.I * ((dtStep * γ * (widthInv α β t) ^ 2 : ℝ) : ℂ)) •
            (matD2 M dxStep).map Complex.ofReal -
            ((2 * dtStep : ℝ) : ℂ) • ((driftDiagMat α β M dxStep t).map Complex.ofReal *
              (matD M dxStep).map Complex.ofReal)) *ᵥ uCurr) -
          (2 * Complex.I * (dtStep : ℂ)) • cubicVec (midpointVec uNext uCurr) +
          ((2 * dtStep : ℝ) : ℂ) • JMid) := by rfl
@[simp, grind =] theorem isLiteralEsqNumStep_iff {uCurr uNext JMid : Fin (M + 1) → ℂ} :
    IsLiteralEsqNumStep α β M dxStep dtStep χ γ t uCurr uNext JMid ↔
      ((1 - (2 * Complex.I * ((dtStep * χ * (widthInv α β t) ^ 3 : ℝ) : ℂ)) •
          (matD3 M dxStep).map Complex.ofReal -
          (2 * Complex.I * ((dtStep * γ * (widthInv α β t) ^ 2 : ℝ) : ℂ)) •
          (matD2 M dxStep).map Complex.ofReal) *ᵥ uNext) =
        ((1 - (2 * Complex.I * ((dtStep * χ * (widthInv α β t) ^ 3 : ℝ) : ℂ)) •
            (matD3 M dxStep).map Complex.ofReal +
            (2 * Complex.I * ((dtStep * γ * (widthInv α β t) ^ 2 : ℝ) : ℂ)) •
            (matD2 M dxStep).map Complex.ofReal -
            ((2 * dtStep : ℝ) : ℂ) • ((driftDiagMat α β M dxStep t).map Complex.ofReal *
              (matD M dxStep).map Complex.ofReal)) *ᵥ uCurr) -
          (2 * Complex.I * (dtStep : ℂ)) • cubicVec (midpointVec uNext uCurr) +
          ((2 * dtStep : ℝ) : ℂ) • JMid := by rfl

/-- Un-rearranged midpoint Crank–Nicolson step
`i (u^{n+1} - u^n) / Δt + i χ p³ D_x³ u^{n+1/2} + γ p² D_x² u^{n+1/2}
 + I^n D_x u^n - |u^{n+1/2}|² u^{n+1/2} = i J^{n+1/2}`. -/
def IsCrankNicolsonStep (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr uNext JMid : Fin (M + 1) → ℂ) : Prop :=
  ∀ j : Fin (M + 1), Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) +
      Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) *
        fdThird dxStep (midpointVec uNext uCurr) j +
      (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) *
        fdSecond dxStep (midpointVec uNext uCurr) j +
      coeffI α β ((j : ℕ) * dxStep) t * fdCenter dxStep uCurr j -
      cubicVec (midpointVec uNext uCurr) j = Complex.I * JMid j
theorem isCrankNicolsonStep_def (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr uNext JMid : Fin (M + 1) → ℂ) :
    IsCrankNicolsonStep α β M dxStep dtStep χ γ t uCurr uNext JMid = ∀ j : Fin (M + 1),
      Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) + Complex.I * (χ : ℂ) *
        (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep (midpointVec uNext uCurr) j +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep (midpointVec uNext uCurr) j +
        coeffI α β ((j : ℕ) * dxStep) t * fdCenter dxStep uCurr j -
        cubicVec (midpointVec uNext uCurr) j = Complex.I * JMid j := by rfl
@[simp, grind =] theorem isCrankNicolsonStep_iff {uCurr uNext JMid : Fin (M + 1) → ℂ} :
    IsCrankNicolsonStep α β M dxStep dtStep χ γ t uCurr uNext JMid ↔ ∀ j : Fin (M + 1),
      Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) + Complex.I * (χ : ℂ) *
        (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep (midpointVec uNext uCurr) j +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep (midpointVec uNext uCurr) j +
        coeffI α β ((j : ℕ) * dxStep) t * fdCenter dxStep uCurr j -
        cubicVec (midpointVec uNext uCurr) j = Complex.I * JMid j := by rfl

/-- Left-hand linear Crank–Nicolson matrix `I + (Δt χ p³ / 2) D³ - i (Δt γ p² / 2) D²`. -/
noncomputable def cnLinearOp (M : ℕ) (dxStep dtStep χ γ pVal : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  1 + ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) • (matD3 M dxStep).map Complex.ofReal -
    (Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ)) • (matD2 M dxStep).map Complex.ofReal
theorem cnLinearOp_def (M : ℕ) (dxStep dtStep χ γ pVal : ℝ) : cnLinearOp M dxStep dtStep χ γ pVal =
    1 + ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) • (matD3 M dxStep).map Complex.ofReal -
      (Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ)) •
        (matD2 M dxStep).map Complex.ofReal := by rfl
@[simp, grind =] theorem cnLinearOp_apply (M : ℕ) (dxStep dtStep χ γ pVal : ℝ)
    (i j : Fin (M + 1)) : cnLinearOp M dxStep dtStep χ γ pVal i j =
      (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) i j +
        ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) * (matD3 M dxStep i j : ℂ) -
        Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ) * (matD2 M dxStep i j : ℂ) := by
  simp [cnLinearOp_def, mul_assoc]

/-- Right-hand linear Crank–Nicolson matrix `I - (Δt χ p³ / 2) D³ + i (Δt γ p² / 2) D²`. -/
noncomputable def cnRhsLinearOp (M : ℕ) (dxStep dtStep χ γ pVal : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  1 - ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) • (matD3 M dxStep).map Complex.ofReal +
    (Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ)) • (matD2 M dxStep).map Complex.ofReal
theorem cnRhsLinearOp_def (M : ℕ) (dxStep dtStep χ γ pVal : ℝ) :
    cnRhsLinearOp M dxStep dtStep χ γ pVal =
      1 - ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) • (matD3 M dxStep).map Complex.ofReal +
        (Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ)) •
          (matD2 M dxStep).map Complex.ofReal := by rfl
@[simp, grind =] theorem cnRhsLinearOp_apply (M : ℕ) (dxStep dtStep χ γ pVal : ℝ)
    (i j : Fin (M + 1)) : cnRhsLinearOp M dxStep dtStep χ γ pVal i j =
      (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) i j -
        ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) * (matD3 M dxStep i j : ℂ) +
        Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ) * (matD2 M dxStep i j : ℂ) := by
  simp [cnRhsLinearOp_def, mul_assoc]

/-- Equivalence between `IsCrankNicolsonStep` and the linear-operator matrix system when
`Δt ≠ 0`. -/
theorem isCrankNicolsonStep_iff_cnLinearOp (hdt : dtStep ≠ 0)
    {uCurr uNext JMid : Fin (M + 1) → ℂ} :
    IsCrankNicolsonStep α β M dxStep dtStep χ γ t uCurr uNext JMid ↔
      cnLinearOp M dxStep dtStep χ γ (widthInv α β t) *ᵥ uNext =
        cnRhsLinearOp M dxStep dtStep χ γ (widthInv α β t) *ᵥ uCurr -
          (dtStep : ℂ) • driftCenteredVec α β dxStep t uCurr -
          (Complex.I * (dtStep : ℂ)) • cubicVec (midpointVec uNext uCurr) +
          (dtStep : ℂ) • JMid := by
  set pVal := widthInv α β t; set uMid := midpointVec uNext uCurr
  have hdtC : (dtStep : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdt
  have hfac : -Complex.I * (dtStep : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hdtC
  have hmid : uMid = (1 / 2 : ℂ) • uNext + (1 / 2 : ℂ) • uCurr := by
    ext j; simp only [uMid, midpointVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hd3 : fdThird dxStep uMid =
      (1 / 2 : ℂ) • ((matD3 M dxStep).map Complex.ofReal *ᵥ uNext) +
      (1 / 2 : ℂ) • ((matD3 M dxStep).map Complex.ofReal *ᵥ uCurr) := by
    rw [← matD3_mulVec_eq_fdThird, hmid, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hd2 : fdSecond dxStep uMid =
      (1 / 2 : ℂ) • ((matD2 M dxStep).map Complex.ofReal *ᵥ uNext) +
      (1 / 2 : ℂ) • ((matD2 M dxStep).map Complex.ofReal *ᵥ uCurr) := by
    rw [← matD2_mulVec_eq_fdSecond, hmid, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [isCrankNicolsonStep_iff, funext_iff]; refine forall_congr' fun j ↦ ?_
  rw [hd3, hd2, coeffI_apply]
  simp only [cnLinearOp_def, cnRhsLinearOp_def, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    driftCenteredVec_apply]
  have hdiff : (-Complex.I * (dtStep : ℂ)) *
      ((Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) + Complex.I * (χ : ℂ) *
        ((pVal ^ 3 : ℝ) : ℂ) * (1 / 2 * ((matD3 M dxStep).map Complex.ofReal *ᵥ uNext) j +
          1 / 2 * ((matD3 M dxStep).map Complex.ofReal *ᵥ uCurr) j) +
        (γ : ℂ) * ((pVal ^ 2 : ℝ) : ℂ) * (1 / 2 * ((matD2 M dxStep).map Complex.ofReal *ᵥ uNext) j +
          1 / 2 * ((matD2 M dxStep).map Complex.ofReal *ᵥ uCurr) j) +
        Complex.I * (coeffL α β ((j : ℕ) * dxStep) t : ℂ) * fdCenter dxStep uCurr j -
        cubicVec uMid j) - Complex.I * JMid j) =
      (uNext j + ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) *
          ((matD3 M dxStep).map Complex.ofReal *ᵥ uNext) j -
        Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ) *
          ((matD2 M dxStep).map Complex.ofReal *ᵥ uNext) j) -
      (uCurr j - ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) *
          ((matD3 M dxStep).map Complex.ofReal *ᵥ uCurr) j +
        Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ) *
          ((matD2 M dxStep).map Complex.ofReal *ᵥ uCurr) j -
        (dtStep : ℂ) * ((coeffL α β ((j : ℕ) * dxStep) t : ℂ) * fdCenter dxStep uCurr j) -
        Complex.I * (dtStep : ℂ) * cubicVec uMid j + (dtStep : ℂ) * JMid j) := by
    push_cast; field_simp [hdtC]; ring_nf; simp only [Complex.I_sq]; ring
  rw [← sub_eq_zero, ← sub_eq_zero (b := _ + (dtStep : ℂ) * JMid j),
    ← hdiff, mul_eq_zero, or_iff_right hfac]
end CrankNicolsonOperators

end Papers.arxiv_2406_18793
