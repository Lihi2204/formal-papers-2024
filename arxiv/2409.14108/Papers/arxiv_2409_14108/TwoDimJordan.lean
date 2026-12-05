module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14108.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# $2 \times 2$ Complex Jordan Normal Form, Fundamental Matrices, and Exponential Expansion

This module formalizes the $2 \times 2$ complex matrix infrastructure and Jordan normal form
reduction used in Section 4 of `arXiv:2409.14108` for two-dimensional autonomous
linear differential systems $x' = A x$ on $[0, \infty)$.

## Main declarations

- `Papers.arxiv_2409_14108.Vec2C`, `Papers.arxiv_2409_14108.Mat2C`: canonical carriers
  $\mathbb{C}^2 = \mathrm{Fin}\,2 \to \mathbb{C}$ (equipped with the $\ell^\infty$ sup norm) and
  $\mathbb{C}^{2 \times 2} = \mathrm{Matrix}\,(\mathrm{Fin}\,2)\,(\mathrm{Fin}\,2)\,\mathbb{C}$.
- `Papers.arxiv_2409_14108.mat2`, `Papers.arxiv_2409_14108.diagMat2`,
  `Papers.arxiv_2409_14108.jordanMat2`: explicit $2 \times 2$ matrix constructors, diagonal
  matrices, and $2 \times 2$ Jordan blocks.
- `Papers.arxiv_2409_14108.toCLM2`, `Papers.arxiv_2409_14108.toRealCLM2`: continuous linear
  operators on $\mathbb{C}^2$ over $\mathbb{C}$ and $\mathbb{R}$ induced by a $2 \times 2$
  complex matrix.
- `Papers.arxiv_2409_14108.matInfNorm`, `Papers.arxiv_2409_14108.opNorm_toRealCLM2_le`,
  `Papers.arxiv_2409_14108.opNorm_toRealCLM2_eq`: maximum row-sum matrix $\infty$-norm
  $\|\Phi\|_\infty = \max\{|\phi_{11}| + |\phi_{12}|, |\phi_{21}| + |\phi_{22}|\}$ and proof that
  it equals the operator norm of `toRealCLM2 Φ`.
- `Papers.arxiv_2409_14108.exists_conj_eq_diag_or_jordan`,
  `Papers.arxiv_2409_14108.exists_conj_eq_diag_or_jordan_of_isUnit`: $2 \times 2$ complex Jordan
  normal form reducing any (and in particular any invertible) matrix
  $A \in \mathbb{C}^{2 \times 2}$ via similarity $M^{-1} A M$ to either
  $\mathrm{diag}(\mu_1, \mu_2)$ or a Jordan block
  $\left(\begin{smallmatrix}\nu & 1 \\ 0 & \nu\end{smallmatrix}\right)$.
- `Papers.arxiv_2409_14108.fundMatDiag`, `Papers.arxiv_2409_14108.fundMatJordan`,
  `Papers.arxiv_2409_14108.evolFamily_diagMat2`,
  `Papers.arxiv_2409_14108.evolFamily_jordanMat2`, `Papers.arxiv_2409_14108.evolFamily_conj`:
  explicit fundamental matrices $\Phi_1(t), \Phi_2(t)$, identification with `evolFamily`, and
  similarity conjugation of autonomous evolution families.
- `Papers.arxiv_2409_14108.one_add_mul_exp_le`,
  `Papers.arxiv_2409_14108.hasExpExpansionWith_of_conj_diagMat2`,
  `Papers.arxiv_2409_14108.hasExpExpansionWith_of_conj_jordanMat2`: the scalar inequality
  $(1 + \tau) e^{-\delta \tau} \le e^{\delta - 1} / \delta$ for $\tau \ge 0$, $0 < \delta < 1$, and
  positivity of the real parts of eigenvalues together with explicit exponential expansion
  constants when $x' = A x$ admits an exponential expansion on $[0, \infty)$.

## Source correspondence

Corresponds to Section 4 (`\label{last}`, equations `\eqref{2Dlde}`–`\eqref{2Dlde2}` and the
fundamental-matrix and exponential-expansion bounds leading into Corollary `\ref{Lpqlinear2}`) of
`arXiv:2409.14108`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_14108

/-! ### 1. $2 \times 2$ complex carriers, algebraic identities, and $\infty$-norms -/

section CarriersAndNorms

/-- Canonical carrier for $\mathbb{C}^2$, equipped with the product $\ell^\infty$ norm. -/
abbrev Vec2C := Fin 2 → ℂ

/-- Canonical carrier for $2 \times 2$ complex matrices $\mathbb{C}^{2 \times 2}$. -/
abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

/-- Construct a $2 \times 2$ complex matrix from its four entries `a, b, c, d`. -/
def mat2 (a b c d : ℂ) : Mat2C :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp]
lemma mat2_zero_zero (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl

@[simp]
lemma mat2_zero_one (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl

@[simp]
lemma mat2_one_zero (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl

@[simp]
lemma mat2_one_one (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

/-- Diagonal $2 \times 2$ complex matrix $\mathrm{diag}(\mu_1, \mu_2)$. -/
def diagMat2 (μ₁ μ₂ : ℂ) : Mat2C := mat2 μ₁ 0 0 μ₂

lemma diagMat2_def (μ₁ μ₂ : ℂ) : diagMat2 μ₁ μ₂ = mat2 μ₁ 0 0 μ₂ := rfl

/-- Upper-triangular $2 \times 2$ complex Jordan block with eigenvalue $\nu$. -/
def jordanMat2 (ν : ℂ) : Mat2C := mat2 ν 1 0 ν

lemma jordanMat2_def (ν : ℂ) : jordanMat2 ν = mat2 ν 1 0 ν := rfl

lemma mat2_eta (A : Mat2C) : mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mat2_one : mat2 1 0 0 1 = (1 : Mat2C) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mat2_zero : mat2 0 0 0 0 = (0 : Mat2C) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mat2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mat2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mat2_smul (z a b c d : ℂ) :
    z • mat2 a b c d = mat2 (z * a) (z * b) (z * c) (z * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma det_mat2 (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

private lemma det_isUnit_of_isUnit {M : Mat2C} (hM : IsUnit M) : IsUnit M.det := by
  rwa [← Matrix.isUnit_iff_isUnit_det]

lemma isUnit_mat2_iff {a b c d : ℂ} : IsUnit (mat2 a b c d) ↔ a * d - b * c ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_mat2, isUnit_iff_ne_zero]

lemma inv_mat2 {a b c d : ℂ} (h : a * d - b * c ≠ 0) :
    (mat2 a b c d)⁻¹ = (a * d - b * c)⁻¹ • mat2 d (-b) (-c) a := by
  have hu : IsUnit (mat2 a b c d) := isUnit_mat2_iff.mpr h
  have hmul : mat2 a b c d * ((a * d - b * c)⁻¹ • mat2 d (-b) (-c) a) = 1 := by
    rw [Matrix.mul_smul, mat2_mul, mat2_smul, ← mat2_one]
    congr 1 <;> · field_simp; ring
  have hinv : mat2 a b c d * (mat2 a b c d)⁻¹ =
      mat2 a b c d * ((a * d - b * c)⁻¹ • mat2 d (-b) (-c) a) :=
    (Matrix.mul_nonsing_inv _ (det_isUnit_of_isUnit hu)).trans hmul.symm
  exact hu.mul_right_inj.mp hinv

/-- Continuous $\mathbb{C}$-linear endomorphism of `Vec2C` induced by `A : Mat2C`. -/
noncomputable def toCLM2 (A : Mat2C) : Vec2C →L[ℂ] Vec2C :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

/-- Continuous $\mathbb{R}$-linear endomorphism of `Vec2C` induced by `A : Mat2C`. -/
noncomputable def toRealCLM2 (A : Mat2C) : Vec2C →L[ℝ] Vec2C :=
  (toCLM2 A).restrictScalars ℝ

@[simp]
lemma toCLM2_apply (A : Mat2C) (v : Vec2C) : toCLM2 A v = A.mulVec v := rfl

@[simp]
lemma toRealCLM2_apply (A : Mat2C) (v : Vec2C) : toRealCLM2 A v = A.mulVec v := rfl

@[simp]
lemma toRealCLM2_one : toRealCLM2 (1 : Mat2C) = ContinuousLinearMap.id ℝ Vec2C := by
  ext v i
  simp [Matrix.one_mulVec]

@[simp]
lemma toRealCLM2_mul (A B : Mat2C) :
    toRealCLM2 (A * B) = (toRealCLM2 A).comp (toRealCLM2 B) := by
  ext v i
  simp [Matrix.mulVec_mulVec]

lemma toRealCLM2_add (A B : Mat2C) :
    toRealCLM2 (A + B) = toRealCLM2 A + toRealCLM2 B := by
  ext v i
  simp [Matrix.add_mulVec]

lemma toRealCLM2_sub (A B : Mat2C) :
    toRealCLM2 (A - B) = toRealCLM2 A - toRealCLM2 B := by
  ext v i
  simp [Matrix.sub_mulVec]

lemma toRealCLM2_smul_real (c : ℝ) (A : Mat2C) :
    toRealCLM2 (c • A) = c • toRealCLM2 A := by
  ext v i
  simp [Matrix.smul_mulVec]

lemma toRealCLM2_inv_comp {M : Mat2C} (hM : IsUnit M) :
    (toRealCLM2 M⁻¹).comp (toRealCLM2 M) = ContinuousLinearMap.id ℝ Vec2C := by
  rw [← toRealCLM2_mul, Matrix.nonsing_inv_mul _ (det_isUnit_of_isUnit hM), toRealCLM2_one]

lemma toRealCLM2_comp_inv {M : Mat2C} (hM : IsUnit M) :
    (toRealCLM2 M).comp (toRealCLM2 M⁻¹) = ContinuousLinearMap.id ℝ Vec2C := by
  rw [← toRealCLM2_mul, Matrix.mul_nonsing_inv _ (det_isUnit_of_isUnit hM), toRealCLM2_one]

/-- The $\ell^\infty$ norm on $\mathbb{C}^2$ equals $\max\{\|v_0\|, \|v_1\|\}$. -/
lemma norm_vec2C_eq (v : Vec2C) : ‖v‖ = max ‖v 0‖ ‖v 1‖ := by
  rw [Pi.norm_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sup_insert, Finset.sup_singleton, NNReal.coe_max]
  rfl

/-- Maximum row-sum $\infty$-norm $\|\Phi\|_\infty = \max\{|\phi_{11}| + |\phi_{12}|,
|\phi_{21}| + |\phi_{22}|\}$ on $\mathbb{C}^{2 \times 2}$. -/
noncomputable def matInfNorm (Φ : Mat2C) : ℝ :=
  max (‖Φ 0 0‖ + ‖Φ 0 1‖) (‖Φ 1 0‖ + ‖Φ 1 1‖)

lemma matInfNorm_def (Φ : Mat2C) :
    matInfNorm Φ = max (‖Φ 0 0‖ + ‖Φ 0 1‖) (‖Φ 1 0‖ + ‖Φ 1 1‖) := rfl

lemma matInfNorm_nonneg (Φ : Mat2C) : 0 ≤ matInfNorm Φ :=
  le_max_of_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

lemma matInfNorm_pos_of_isUnit {M : Mat2C} (hM : IsUnit M) : 0 < matInfNorm M := by
  refine lt_of_le_of_ne (matInfNorm_nonneg M) (fun h0 ↦ ?_)
  have hmax : max (‖M 0 0‖ + ‖M 0 1‖) (‖M 1 0‖ + ‖M 1 1‖) = 0 := h0.symm
  have hr0 : ‖M 0 0‖ + ‖M 0 1‖ = 0 :=
    le_antisymm (hmax ▸ le_max_left _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hr1 : ‖M 1 0‖ + ‖M 1 1‖ = 0 :=
    le_antisymm (hmax ▸ le_max_right _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h00 : M 0 0 = 0 :=
    norm_eq_zero.mp (le_antisymm (hr0 ▸ le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
  have h01 : M 0 1 = 0 :=
    norm_eq_zero.mp (le_antisymm (hr0 ▸ le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  have h10 : M 1 0 = 0 :=
    norm_eq_zero.mp (le_antisymm (hr1 ▸ le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
  have h11 : M 1 1 = 0 :=
    norm_eq_zero.mp (le_antisymm (hr1 ▸ le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  have hM0 : M = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  exact not_isUnit_zero (hM0 ▸ hM)

lemma matInfNorm_diagMat2 (μ₁ μ₂ : ℂ) :
    matInfNorm (diagMat2 μ₁ μ₂) = max ‖μ₁‖ ‖μ₂‖ := by
  simp [matInfNorm_def, diagMat2_def]

lemma matInfNorm_smul (c : ℂ) (Φ : Mat2C) :
    matInfNorm (c • Φ) = ‖c‖ * matInfNorm Φ := by
  simp only [matInfNorm_def, Matrix.smul_apply, smul_eq_mul, norm_mul, ← mul_add,
    mul_max_of_nonneg _ _ (norm_nonneg c)]

lemma matInfNorm_unit_jordan_row (t : ℝ) :
    matInfNorm (mat2 1 (t : ℂ) 0 1) = 1 + |t| := by
  have h1 : (0 : ℝ) ≤ |t| := abs_nonneg t
  simp [matInfNorm_def, Complex.norm_real, h1]

private lemma row_mulVec_norm_le (Φ : Mat2C) (v : Vec2C) (i : Fin 2) :
    ‖(Φ.mulVec v) i‖ ≤ (‖Φ i 0‖ + ‖Φ i 1‖) * ‖v‖ := by
  have hrow : (Φ.mulVec v) i = Φ i 0 * v 0 + Φ i 1 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv0 : ‖v 0‖ ≤ ‖v‖ := by
    rw [norm_vec2C_eq]; exact le_max_left _ _
  have hv1 : ‖v 1‖ ≤ ‖v‖ := by
    rw [norm_vec2C_eq]; exact le_max_right _ _
  rw [hrow]
  calc ‖Φ i 0 * v 0 + Φ i 1 * v 1‖
      ≤ ‖Φ i 0 * v 0‖ + ‖Φ i 1 * v 1‖ := norm_add_le _ _
    _ = ‖Φ i 0‖ * ‖v 0‖ + ‖Φ i 1‖ * ‖v 1‖ := by simp
    _ ≤ ‖Φ i 0‖ * ‖v‖ + ‖Φ i 1‖ * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hv0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hv1 (norm_nonneg _))
    _ = (‖Φ i 0‖ + ‖Φ i 1‖) * ‖v‖ := by ring

/-- The operator norm of `toRealCLM2 Φ` is bounded above by `matInfNorm Φ`. -/
theorem opNorm_toRealCLM2_le (Φ : Mat2C) : ‖toRealCLM2 Φ‖ ≤ matInfNorm Φ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (matInfNorm_nonneg Φ) fun v ↦ ?_
  rw [toRealCLM2_apply, norm_vec2C_eq]
  refine max_le ?_ ?_
  · exact (row_mulVec_norm_le Φ v 0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  · exact (row_mulVec_norm_le Φ v 1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))

private noncomputable def phaseSign (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma norm_phaseSign (z : ℂ) : ‖phaseSign z‖ = 1 := by
  dsimp [phaseSign]
  split_ifs with hz
  · simp
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self hnz]

private lemma mul_phaseSign (z : ℂ) : z * phaseSign z = (‖z‖ : ℂ) := by
  dsimp [phaseSign]
  split_ifs with hz
  · simp [hz]
  · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul : z * star z = ((‖z‖ : ℂ) ^ 2) := by
      simpa [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using Complex.mul_conj z
    calc z * (star z / (‖z‖ : ℂ)) = (z * star z) / (‖z‖ : ℂ) := (mul_div_assoc _ _ _).symm
      _ = ((‖z‖ : ℂ) ^ 2) / (‖z‖ : ℂ) := by rw [hmul]
      _ = (‖z‖ : ℂ) := by field_simp

private lemma row_sum_le_opNorm (Φ : Mat2C) (i : Fin 2) :
    ‖Φ i 0‖ + ‖Φ i 1‖ ≤ ‖toRealCLM2 Φ‖ := by
  let v : Vec2C := ![phaseSign (Φ i 0), phaseSign (Φ i 1)]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_vec2C_eq]
    simp [v, norm_phaseSign]
  have hrow : (toRealCLM2 Φ v) i = ((‖Φ i 0‖ + ‖Φ i 1‖ : ℝ) : ℂ) := by
    simp [toRealCLM2_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, mul_phaseSign]
  have hle : ‖(toRealCLM2 Φ v) i‖ ≤ ‖toRealCLM2 Φ‖ * ‖v‖ := by
    have hcomp : ‖(toRealCLM2 Φ v) i‖ ≤ ‖toRealCLM2 Φ v‖ := by
      rw [norm_vec2C_eq]
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact hcomp.trans ((toRealCLM2 Φ).le_opNorm v)
  rw [hrow, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hv_norm, mul_one] at hle
  exact hle

/-- The operator norm of `toRealCLM2 Φ` equals `matInfNorm Φ`. -/
theorem opNorm_toRealCLM2_eq (Φ : Mat2C) : ‖toRealCLM2 Φ‖ = matInfNorm Φ :=
  le_antisymm (opNorm_toRealCLM2_le Φ)
    (max_le (row_sum_le_opNorm Φ 0) (row_sum_le_opNorm Φ 1))

end CarriersAndNorms

/-! ### 2. $2 \times 2$ complex Jordan normal form -/

section JordanNormalForm

private lemma exists_upper_triangular_conj (A : Mat2C) :
    ∃ P : Mat2C, IsUnit P ∧ (P⁻¹ * A * P) 1 0 = 0 := by
  let f : Module.End ℂ Vec2C := Matrix.toLin' A
  obtain ⟨μ₁, hμ₁⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v₁, hv₁_eig, hv₁_ne⟩ := hμ₁.exists_hasEigenvector
  have hv₁_mul : A.mulVec v₁ = μ₁ • v₁ := Module.End.mem_genEigenspace_one.mp hv₁_eig
  have hv₁0 : A 0 0 * v₁ 0 + A 0 1 * v₁ 1 = μ₁ * v₁ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hv₁_mul 0
  have hv₁1 : A 1 0 * v₁ 0 + A 1 1 * v₁ 1 = μ₁ * v₁ 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hv₁_mul 1
  by_cases h0 : v₁ 0 ≠ 0
  · let P := mat2 (v₁ 0) 0 (v₁ 1) 1
    have hdet : v₁ 0 * 1 - 0 * v₁ 1 ≠ 0 := by simpa using h0
    refine ⟨P, isUnit_mat2_iff.mpr hdet, ?_⟩
    dsimp [P]
    rw [inv_mat2 hdet]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      mat2_zero_zero, mat2_one_zero, mat2_one_one]
    linear_combination (v₁ 0 * 1 - 0 * v₁ 1)⁻¹ * (-v₁ 1 * hv₁0 + v₁ 0 * hv₁1)
  · push Not at h0
    have h1 : v₁ 1 ≠ 0 := by
      intro h1
      apply hv₁_ne
      ext i
      fin_cases i <;> simp [h0, h1]
    let P := mat2 (v₁ 0) 1 (v₁ 1) 0
    have hdet : v₁ 0 * 0 - 1 * v₁ 1 ≠ 0 := by simpa using h1
    refine ⟨P, isUnit_mat2_iff.mpr hdet, ?_⟩
    dsimp [P]
    rw [inv_mat2 hdet]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      mat2_zero_zero, mat2_one_zero, mat2_one_one]
    linear_combination (v₁ 0 * 0 - 1 * v₁ 1)⁻¹ * (-v₁ 1 * hv₁0 + v₁ 0 * hv₁1)

private lemma inv_mul_right_of_isUnit {P U : Mat2C} (hP : IsUnit P) (hU : IsUnit U) :
    (P * U)⁻¹ = U⁻¹ * P⁻¹ := by
  have hPU : IsUnit (P * U) := hP.mul hU
  have hmul : (U⁻¹ * P⁻¹) * (P * U) = 1 := by
    calc (U⁻¹ * P⁻¹) * (P * U) = U⁻¹ * (P⁻¹ * P) * U := by simp only [Matrix.mul_assoc]
      _ = U⁻¹ * 1 * U := by rw [Matrix.nonsing_inv_mul _ (det_isUnit_of_isUnit hP)]
      _ = U⁻¹ * U := by rw [Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ (det_isUnit_of_isUnit hU)
  exact hPU.mul_left_inj.mp
    ((Matrix.nonsing_inv_mul _ (det_isUnit_of_isUnit hPU)).trans hmul.symm)

/-- Every $2 \times 2$ complex matrix `A` is similar over $\mathbb{C}$ to either a diagonal matrix
`diagMat2 μ₁ μ₂` or a Jordan block `jordanMat2 ν`. -/
theorem exists_conj_eq_diag_or_jordan (A : Mat2C) :
    ∃ M : Mat2C, IsUnit M ∧
      ((∃ μ₁ μ₂ : ℂ, M⁻¹ * A * M = diagMat2 μ₁ μ₂) ∨
       (∃ ν : ℂ, M⁻¹ * A * M = jordanMat2 ν)) := by
  obtain ⟨P, hP, hsub⟩ := exists_upper_triangular_conj A
  set T := P⁻¹ * A * P
  set a := T 0 0
  set b := T 0 1
  set d := T 1 1
  have hT : T = mat2 a b 0 d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, d, hsub]
  by_cases had : a = d
  · by_cases hb : b = 0
    · refine ⟨P, hP, Or.inl ⟨a, a, ?_⟩⟩
      change T = diagMat2 a a
      rw [hT, had, hb, diagMat2_def]
    · set U := mat2 1 0 0 b⁻¹
      have hU_det : (1 : ℂ) * b⁻¹ - 0 * 0 ≠ 0 := by simpa using inv_ne_zero hb
      have hU : IsUnit U := isUnit_mat2_iff.mpr hU_det
      refine ⟨P * U, hP.mul hU, Or.inr ⟨a, ?_⟩⟩
      have hconj : (P * U)⁻¹ * A * (P * U) = U⁻¹ * T * U := by
        rw [inv_mul_right_of_isUnit hP hU]
        simp only [T, Matrix.mul_assoc]
      rw [hconj, hT, had, jordanMat2_def]
      dsimp [U]
      rw [inv_mat2 hU_det]
      simp only [mat2_mul, mat2_smul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · set c := b / (d - a)
    set U := mat2 1 c 0 1
    have hU_det : (1 : ℂ) * 1 - c * 0 ≠ 0 := by norm_num
    have hU : IsUnit U := isUnit_mat2_iff.mpr hU_det
    refine ⟨P * U, hP.mul hU, Or.inl ⟨a, d, ?_⟩⟩
    have hconj : (P * U)⁻¹ * A * (P * U) = U⁻¹ * T * U := by
      rw [inv_mul_right_of_isUnit hP hU]
      simp only [T, Matrix.mul_assoc]
    rw [hconj, hT, diagMat2_def]
    dsimp [U]
    rw [inv_mat2 hU_det]
    simp only [mat2_mul, mat2_smul]
    have hda : d - a ≠ 0 := sub_ne_zero.mpr (Ne.symm had)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c]; field_simp; ring

/-- When `A : Mat2C` is invertible, its Jordan normal form has nonzero eigenvalues. -/
theorem exists_conj_eq_diag_or_jordan_of_isUnit {A : Mat2C} (hA : IsUnit A) :
    ∃ M : Mat2C, IsUnit M ∧
      ((∃ μ₁ μ₂ : ℂ, μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧ M⁻¹ * A * M = diagMat2 μ₁ μ₂) ∨
       (∃ ν : ℂ, ν ≠ 0 ∧ M⁻¹ * A * M = jordanMat2 ν)) := by
  obtain ⟨M, hM, hform⟩ := exists_conj_eq_diag_or_jordan A
  have hMinv : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
  have hconj_unit : IsUnit (M⁻¹ * A * M) := (hMinv.mul hA).mul hM
  have hdet_ne : (M⁻¹ * A * M).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (det_isUnit_of_isUnit hconj_unit)
  rcases hform with ⟨μ₁, μ₂, heq⟩ | ⟨ν, heq⟩
  · rw [heq, diagMat2_def, det_mat2] at hdet_ne
    have hmul : μ₁ * μ₂ ≠ 0 := by simpa using hdet_ne
    exact ⟨M, hM, Or.inl ⟨μ₁, μ₂, left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul, heq⟩⟩
  · rw [heq, jordanMat2_def, det_mat2] at hdet_ne
    have hmul : ν * ν ≠ 0 := by simpa using hdet_ne
    exact ⟨M, hM, Or.inr ⟨ν, left_ne_zero_of_mul hmul, heq⟩⟩

end JordanNormalForm

/-! ### 3. Fundamental matrices $\Phi_1(t), \Phi_2(t)$ and evolution family $T_j(t, s)$ -/

section FundamentalMatrices

/-- Fundamental matrix $\Phi_1(t) = \mathrm{diag}(e^{\mu_1 t}, e^{\mu_2 t})$ for the diagonal
system $z' = \mathrm{diag}(\mu_1, \mu_2) z$. -/
noncomputable def fundMatDiag (μ₁ μ₂ : ℂ) (t : ℝ) : Mat2C :=
  mat2 (Complex.exp (μ₁ * t)) 0 0 (Complex.exp (μ₂ * t))

lemma fundMatDiag_def (μ₁ μ₂ : ℂ) (t : ℝ) :
    fundMatDiag μ₁ μ₂ t = mat2 (Complex.exp (μ₁ * t)) 0 0 (Complex.exp (μ₂ * t)) := rfl

lemma fundMatDiag_zero (μ₁ μ₂ : ℂ) : fundMatDiag μ₁ μ₂ 0 = 1 := by
  simp [fundMatDiag_def, mat2_one]

lemma isUnit_fundMatDiag (μ₁ μ₂ : ℂ) (t : ℝ) : IsUnit (fundMatDiag μ₁ μ₂ t) := by
  rw [fundMatDiag_def, isUnit_mat2_iff]
  simp [Complex.exp_ne_zero]

lemma fundMatDiag_mul_inv (μ₁ μ₂ : ℂ) (t s : ℝ) :
    fundMatDiag μ₁ μ₂ t * (fundMatDiag μ₁ μ₂ s)⁻¹ = fundMatDiag μ₁ μ₂ (t - s) := by
  have hdet : Complex.exp (μ₁ * s) * Complex.exp (μ₂ * s) - 0 * 0 ≠ 0 := by
    simp [Complex.exp_ne_zero]
  rw [fundMatDiag_def μ₁ μ₂ t, fundMatDiag_def μ₁ μ₂ s, fundMatDiag_def μ₁ μ₂ (t - s),
    inv_mat2 hdet]
  simp only [mat2_mul, mat2_smul, Complex.ofReal_sub]
  have hne : Complex.exp (μ₂ * s) ≠ 0 := Complex.exp_ne_zero _
  congr 1
  · rw [mul_sub, Complex.exp_sub]; field_simp; ring
  · simp
  · simp
  · rw [mul_sub, Complex.exp_sub]; field_simp; ring

lemma matInfNorm_fundMatDiag (μ₁ μ₂ : ℂ) (t : ℝ) :
    matInfNorm (fundMatDiag μ₁ μ₂ t) = max (Real.exp (μ₁.re * t)) (Real.exp (μ₂.re * t)) := by
  simp [fundMatDiag_def, matInfNorm_def, Complex.norm_exp]

/-- Fundamental matrix $\Phi_2(t) = e^{\nu t}\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix}$ for
the Jordan system $z' = \begin{pmatrix} \nu & 1 \\ 0 & \nu \end{pmatrix} z$. -/
noncomputable def fundMatJordan (ν : ℂ) (t : ℝ) : Mat2C :=
  Complex.exp (ν * t) • mat2 1 (t : ℂ) 0 1

lemma fundMatJordan_def (ν : ℂ) (t : ℝ) :
    fundMatJordan ν t = Complex.exp (ν * t) • mat2 1 (t : ℂ) 0 1 := rfl

lemma fundMatJordan_zero (ν : ℂ) : fundMatJordan ν 0 = 1 := by
  simp [fundMatJordan_def, mat2_one]

lemma isUnit_fundMatJordan (ν : ℂ) (t : ℝ) : IsUnit (fundMatJordan ν t) := by
  rw [fundMatJordan_def, mat2_smul, isUnit_mat2_iff]
  simp [Complex.exp_ne_zero]

lemma fundMatJordan_mul_inv (ν : ℂ) (t s : ℝ) :
    fundMatJordan ν t * (fundMatJordan ν s)⁻¹ = fundMatJordan ν (t - s) := by
  have hdet : (Complex.exp (ν * s) * 1) * (Complex.exp (ν * s) * 1) -
      (Complex.exp (ν * s) * s) * (Complex.exp (ν * s) * 0) ≠ 0 := by
    simp [Complex.exp_ne_zero]
  rw [fundMatJordan_def ν t, fundMatJordan_def ν s, fundMatJordan_def ν (t - s),
    mat2_smul, mat2_smul, mat2_smul, inv_mat2 hdet]
  simp only [mat2_mul, mat2_smul, Complex.ofReal_sub]
  have hne : Complex.exp (ν * s) ≠ 0 := Complex.exp_ne_zero _
  congr 1
  · rw [mul_sub, Complex.exp_sub]; field_simp; ring
  · simp only [mul_sub, Complex.exp_sub]; field_simp; ring
  · simp
  · rw [mul_sub, Complex.exp_sub]; field_simp; ring

lemma matInfNorm_fundMatJordan (ν : ℂ) (t : ℝ) :
    matInfNorm (fundMatJordan ν t) = Real.exp (ν.re * t) * (1 + |t|) := by
  rw [fundMatJordan_def, matInfNorm_smul, matInfNorm_unit_jordan_row, Complex.norm_exp]
  simp

private lemma toRealCLM2_mat2_re_im (a b c d : ℂ) :
    toRealCLM2 (mat2 a b c d) =
      a.re • toRealCLM2 (mat2 1 0 0 0) + a.im • toRealCLM2 (mat2 Complex.I 0 0 0) +
      b.re • toRealCLM2 (mat2 0 1 0 0) + b.im • toRealCLM2 (mat2 0 Complex.I 0 0) +
      c.re • toRealCLM2 (mat2 0 0 1 0) + c.im • toRealCLM2 (mat2 0 0 Complex.I 0) +
      d.re • toRealCLM2 (mat2 0 0 0 1) + d.im • toRealCLM2 (mat2 0 0 0 Complex.I) := by
  ext v i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, toRealCLM2_apply, add_apply, smul_apply,
      Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mat2_zero_zero, mat2_zero_one, Complex.real_smul,
      zero_mul, add_zero, zero_add, one_mul]
    nth_rw 1 [← Complex.re_add_im a, ← Complex.re_add_im b]
    ring
  · simp only [Fin.mk_one, Fin.isValue, toRealCLM2_apply, add_apply, smul_apply,
      Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mat2_one_zero, mat2_one_one, Complex.real_smul,
      zero_mul, add_zero, zero_add, one_mul]
    nth_rw 1 [← Complex.re_add_im c, ← Complex.re_add_im d]
    ring

private lemma hasDerivAt_entry_re_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (E I : Vec2C →L[ℝ] Vec2C) :
    HasDerivAt (fun τ ↦ (f τ).re • E + (f τ).im • I) (f'.re • E + f'.im • I) t := by
  have hre : HasDerivAt (fun τ ↦ (f τ).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun τ ↦ (f τ).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  exact (hre.smul_const E).add (him.smul_const I)

private lemma hasDerivAt_toRealCLM2_mat2 {a b c d a' b' c' d' : ℝ → ℂ} (t : ℝ)
    (ha : HasDerivAt a (a' t) t) (hb : HasDerivAt b (b' t) t)
    (hc : HasDerivAt c (c' t) t) (hd : HasDerivAt d (d' t) t) :
    HasDerivAt (fun τ : ℝ ↦ toRealCLM2 (mat2 (a τ) (b τ) (c τ) (d τ)))
      (toRealCLM2 (mat2 (a' t) (b' t) (c' t) (d' t))) t := by
  have hfn : (fun τ : ℝ ↦ toRealCLM2 (mat2 (a τ) (b τ) (c τ) (d τ))) =
      ((fun τ : ℝ ↦
          (a τ).re • toRealCLM2 (mat2 1 0 0 0) + (a τ).im • toRealCLM2 (mat2 Complex.I 0 0 0)) +
       ((fun τ : ℝ ↦
          (b τ).re • toRealCLM2 (mat2 0 1 0 0) + (b τ).im • toRealCLM2 (mat2 0 Complex.I 0 0)) +
        ((fun τ : ℝ ↦
          (c τ).re • toRealCLM2 (mat2 0 0 1 0) + (c τ).im • toRealCLM2 (mat2 0 0 Complex.I 0)) +
         (fun τ : ℝ ↦
          (d τ).re • toRealCLM2 (mat2 0 0 0 1) +
            (d τ).im • toRealCLM2 (mat2 0 0 0 Complex.I))))) := by
    funext τ
    have h := toRealCLM2_mat2_re_im (a τ) (b τ) (c τ) (d τ)
    simpa only [add_assoc, Pi.add_apply] using h
  have hsum :=
    ((hasDerivAt_entry_re_im ha (toRealCLM2 (mat2 1 0 0 0))
      (toRealCLM2 (mat2 Complex.I 0 0 0))).add
      ((hasDerivAt_entry_re_im hb (toRealCLM2 (mat2 0 1 0 0))
        (toRealCLM2 (mat2 0 Complex.I 0 0))).add
        ((hasDerivAt_entry_re_im hc (toRealCLM2 (mat2 0 0 1 0))
          (toRealCLM2 (mat2 0 0 Complex.I 0))).add
          (hasDerivAt_entry_re_im hd (toRealCLM2 (mat2 0 0 0 1))
            (toRealCLM2 (mat2 0 0 0 Complex.I))))))
  rw [hfn, toRealCLM2_mat2_re_im (a' t) (b' t) (c' t) (d' t)]
  simpa only [add_assoc] using hsum

private lemma hasDerivAt_exp_complex_mul (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (μ * τ)) (μ * Complex.exp (μ * t)) t := by
  have hofReal : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hlin : HasDerivAt (fun τ : ℝ ↦ μ * (τ : ℂ)) μ t := by
    simpa using hofReal.const_mul μ
  have hcomp : HasDerivAt (Complex.exp ∘ fun τ : ℝ ↦ μ * (τ : ℂ))
      (μ • Complex.exp (μ * t)) t :=
    (Complex.hasDerivAt_exp (μ * t)).scomp t hlin
  simpa [Function.comp_def, smul_eq_mul] using hcomp

private lemma hasDerivAt_toRealCLM2_fundMatDiag (μ₁ μ₂ : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ toRealCLM2 (fundMatDiag μ₁ μ₂ τ))
      ((toRealCLM2 (diagMat2 μ₁ μ₂)).comp (toRealCLM2 (fundMatDiag μ₁ μ₂ t))) t := by
  have hmat : diagMat2 μ₁ μ₂ * fundMatDiag μ₁ μ₂ t =
      mat2 (μ₁ * Complex.exp (μ₁ * t)) 0 0 (μ₂ * Complex.exp (μ₂ * t)) := by
    simp [diagMat2_def, fundMatDiag_def, mat2_mul]
  have h := hasDerivAt_toRealCLM2_mat2
    (a' := fun τ : ℝ ↦ μ₁ * Complex.exp (μ₁ * τ))
    (b' := fun _ : ℝ ↦ (0 : ℂ))
    (c' := fun _ : ℝ ↦ (0 : ℂ))
    (d' := fun τ : ℝ ↦ μ₂ * Complex.exp (μ₂ * τ))
    t (hasDerivAt_exp_complex_mul μ₁ t)
    (hasDerivAt_const t (0 : ℂ)) (hasDerivAt_const t (0 : ℂ)) (hasDerivAt_exp_complex_mul μ₂ t)
  convert h using 2
  · rfl
  · rw [← toRealCLM2_mul, hmat]

private lemma hasDerivAt_toRealCLM2_fundMatJordan (ν : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ toRealCLM2 (fundMatJordan ν τ))
      ((toRealCLM2 (jordanMat2 ν)).comp (toRealCLM2 (fundMatJordan ν t))) t := by
  have hmat : jordanMat2 ν * fundMatJordan ν t =
      mat2 (ν * Complex.exp (ν * t))
        (ν * Complex.exp (ν * t) * t + Complex.exp (ν * t)) 0
        (ν * Complex.exp (ν * t)) := by
    simp only [jordanMat2_def, fundMatJordan_def, mat2_smul, mat2_mul]
    congr 1 <;> ring
  have hexp := hasDerivAt_exp_complex_mul ν t
  have hofReal : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hprod : HasDerivAt (fun τ : ℝ ↦ Complex.exp (ν * τ) * (τ : ℂ))
      (ν * Complex.exp (ν * t) * t + Complex.exp (ν * t)) t := by
    change HasDerivAt ((fun τ : ℝ ↦ Complex.exp (ν * τ)) * fun τ : ℝ ↦ (τ : ℂ)) _ t
    simpa using hexp.mul hofReal
  have h := hasDerivAt_toRealCLM2_mat2
    (a' := fun τ : ℝ ↦ ν * Complex.exp (ν * τ))
    (b' := fun τ : ℝ ↦ ν * Complex.exp (ν * τ) * τ + Complex.exp (ν * τ))
    (c' := fun _ : ℝ ↦ (0 : ℂ))
    (d' := fun τ : ℝ ↦ ν * Complex.exp (ν * τ))
    t hexp hprod (hasDerivAt_const t (0 : ℂ)) hexp
  convert h using 2
  · congr 1
    simp only [fundMatJordan_def, mat2_smul]
    congr 1 <;> ring
  · rw [← toRealCLM2_mul, hmat]

private lemma evolFamily_eq_of_fundMat {B : Mat2C} {Φ : ℝ → Mat2C}
    (hΦ0 : Φ 0 = 1)
    (hΦ_deriv : ∀ u : ℝ,
      HasDerivAt (fun τ ↦ toRealCLM2 (Φ τ)) ((toRealCLM2 B).comp (toRealCLM2 (Φ u))) u)
    (t s : ℝ) :
    evolFamily (fun _ ↦ toRealCLM2 B) t s = toRealCLM2 (Φ (t - s)) := by
  let T : ℝ → ℝ → Vec2C →L[ℝ] Vec2C := fun τ σ ↦ toRealCLM2 (Φ (τ - σ))
  have hT_evol : Dynamics.IsLinearODEEvol (fun _ ↦ toRealCLM2 B) T := by
    refine ⟨fun τ ↦ by simp [T, hΦ0], fun τ σ ↦ ?_⟩
    simpa [T, Function.comp_def] using
      (hΦ_deriv (τ - σ)).scomp τ ((hasDerivAt_id τ).sub_const σ)
  exact congrFun₂ (hT_evol.eq_linearODEEvol continuous_const).symm t s

/-- The evolution family of $z' = \mathrm{diag}(\mu_1, \mu_2) z$ is given by
`toRealCLM2 (fundMatDiag μ₁ μ₂ (t - s))`. -/
theorem evolFamily_diagMat2 (μ₁ μ₂ : ℂ) (t s : ℝ) :
    evolFamily (fun _ ↦ toRealCLM2 (diagMat2 μ₁ μ₂)) t s =
      toRealCLM2 (fundMatDiag μ₁ μ₂ (t - s)) :=
  evolFamily_eq_of_fundMat (fundMatDiag_zero μ₁ μ₂) (hasDerivAt_toRealCLM2_fundMatDiag μ₁ μ₂) t s

/-- The evolution family of $z' = \begin{pmatrix} \nu & 1 \\ 0 & \nu \end{pmatrix} z$ is given by
`toRealCLM2 (fundMatJordan ν (t - s))`. -/
theorem evolFamily_jordanMat2 (ν : ℂ) (t s : ℝ) :
    evolFamily (fun _ ↦ toRealCLM2 (jordanMat2 ν)) t s =
      toRealCLM2 (fundMatJordan ν (t - s)) :=
  evolFamily_eq_of_fundMat (fundMatJordan_zero ν) (hasDerivAt_toRealCLM2_fundMatJordan ν) t s

/-- Similarity conjugation of autonomous matrix evolution families: for invertible `M : Mat2C`,
the evolution family of `M⁻¹ * A * M` is `M⁻¹ ∘ T_A(t, s) ∘ M`. -/
theorem evolFamily_conj (A : Mat2C) {M : Mat2C} (hM : IsUnit M) (t s : ℝ) :
    evolFamily (fun _ ↦ toRealCLM2 (M⁻¹ * A * M)) t s =
      (toRealCLM2 M⁻¹).comp ((evolFamily (fun _ ↦ toRealCLM2 A) t s).comp (toRealCLM2 M)) := by
  let T : ℝ → ℝ → Vec2C →L[ℝ] Vec2C := fun τ σ ↦
    (toRealCLM2 M⁻¹).comp ((evolFamily (fun _ ↦ toRealCLM2 A) τ σ).comp (toRealCLM2 M))
  let preM : (Vec2C →L[ℝ] Vec2C) →L[ℝ] (Vec2C →L[ℝ] Vec2C) :=
    ContinuousLinearMap.compL ℝ Vec2C Vec2C Vec2C (toRealCLM2 M⁻¹)
  let postM : (Vec2C →L[ℝ] Vec2C) →L[ℝ] (Vec2C →L[ℝ] Vec2C) :=
    (ContinuousLinearMap.compL ℝ Vec2C Vec2C Vec2C).flip (toRealCLM2 M)
  have hT_evol : Dynamics.IsLinearODEEvol (fun _ ↦ toRealCLM2 (M⁻¹ * A * M)) T := by
    refine ⟨fun τ ↦ ?_, fun τ σ ↦ ?_⟩
    · simp [T, evolFamily_self _ continuousOn_const, toRealCLM2_inv_comp hM]
    · have hbase : HasDerivAt (fun r ↦ evolFamily (fun _ ↦ toRealCLM2 A) r σ)
          ((toRealCLM2 A).comp (evolFamily (fun _ ↦ toRealCLM2 A) τ σ)) τ :=
        (Dynamics.isLinearODEEvol_linearODEEvol continuous_const).hasDerivAt_fst τ σ
      have hcomp := (preM.comp postM).hasFDerivAt.comp_hasDerivAt τ hbase
      refine hcomp.congr_deriv ?_
      simp only [T, preM, postM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply, toRealCLM2_mul, ContinuousLinearMap.comp_assoc]
      have hmid : (toRealCLM2 M).comp ((toRealCLM2 M⁻¹).comp
          ((evolFamily (fun _ ↦ toRealCLM2 A) τ σ).comp (toRealCLM2 M))) =
          (evolFamily (fun _ ↦ toRealCLM2 A) τ σ).comp (toRealCLM2 M) := by
        rw [← ContinuousLinearMap.comp_assoc, toRealCLM2_comp_inv hM, ContinuousLinearMap.id_comp]
      rw [hmid]
  exact congrFun₂ (hT_evol.eq_linearODEEvol continuous_const).symm t s

/-- Inverse similarity conjugation expressing `T_A(t, s)` in terms of `T_{M⁻¹ A M}(t, s)`. -/
theorem evolFamily_eq_conj (A : Mat2C) {M : Mat2C} (hM : IsUnit M) (t s : ℝ) :
    evolFamily (fun _ ↦ toRealCLM2 A) t s =
      (toRealCLM2 M).comp
        ((evolFamily (fun _ ↦ toRealCLM2 (M⁻¹ * A * M)) t s).comp (toRealCLM2 M⁻¹)) := by
  rw [evolFamily_conj A hM t s]
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : toRealCLM2 M (toRealCLM2 M⁻¹ (evolFamily (fun _ ↦ toRealCLM2 A) t s
      (toRealCLM2 M (toRealCLM2 M⁻¹ v)))) =
      ((toRealCLM2 M).comp (toRealCLM2 M⁻¹))
        (evolFamily (fun _ ↦ toRealCLM2 A) t s (((toRealCLM2 M).comp (toRealCLM2 M⁻¹)) v)) := rfl
  rw [h1, toRealCLM2_comp_inv hM, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

end FundamentalMatrices

/-! ### 4. Elementary exponential bound and exponential expansion consequences -/

section ExponentialExpansionBounds

/-- Elementary inequality $(1 + \tau) e^{-\delta \tau} \le \frac{e^{\delta - 1}}{\delta}$ for
$\delta > 0$ and $\tau \in \mathbb{R}$. -/
theorem one_add_mul_exp_le {δ τ : ℝ} (hδ0 : 0 < δ) :
    (1 + τ) * Real.exp (-δ * τ) ≤ Real.exp (δ - 1) / δ := by
  have h1 : δ * τ + δ ≤ Real.exp (δ * τ - (1 - δ)) := by
    have hlin : δ * τ - (1 - δ) + 1 = δ * τ + δ := by ring
    simpa only [hlin] using Real.add_one_le_exp (δ * τ - (1 - δ))
  have h2 : 1 + τ ≤ Real.exp (δ * τ - (1 - δ)) / δ := by
    rw [le_div_iff₀' hδ0]
    calc δ * (1 + τ) = δ * τ + δ := by ring
      _ ≤ Real.exp (δ * τ - (1 - δ)) := h1
  calc (1 + τ) * Real.exp (-δ * τ)
      ≤ (Real.exp (δ * τ - (1 - δ)) / δ) * Real.exp (-δ * τ) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (Real.exp (δ * τ - (1 - δ)) * Real.exp (-δ * τ)) / δ := div_mul_eq_mul_div _ _ _
    _ = Real.exp (δ - 1) / δ := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma re_ge_of_exp_neg_mul_le {α D lam : ℝ} (hD : 0 < D)
    (hbound : ∀ s ≥ 0, Real.exp (-α * s) ≤ D * Real.exp (-lam * s)) :
    lam ≤ α := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < lam - α := sub_pos.mpr hlt
  set s : ℝ := max 0 (Real.log (D + 1) / (lam - α))
  have hs0 : 0 ≤ s := le_max_left _ _
  have hle := hbound s hs0
  have h1 : 1 ≤ D * Real.exp ((α - lam) * s) := by
    calc (1 : ℝ) = Real.exp (-α * s) * Real.exp (α * s) := by
          rw [← Real.exp_add]; simp
      _ ≤ (D * Real.exp (-lam * s)) * Real.exp (α * s) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
      _ = D * Real.exp ((α - lam) * s) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hs_ge : Real.log (D + 1) / (lam - α) ≤ s := le_max_right _ _
  have hlog : Real.log (D + 1) ≤ (lam - α) * s := (div_le_iff₀' hdiff).mp hs_ge
  have hexp_lt : Real.exp ((α - lam) * s) ≤ (D + 1)⁻¹ := by
    have hneg : (α - lam) * s ≤ -Real.log (D + 1) := by linarith
    calc Real.exp ((α - lam) * s) ≤ Real.exp (-Real.log (D + 1)) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log (D + 1)))⁻¹ := Real.exp_neg _
      _ = (D + 1)⁻¹ := by rw [Real.exp_log (by linarith)]
  have hlt1 : D * Real.exp ((α - lam) * s) < 1 := by
    calc D * Real.exp ((α - lam) * s) ≤ D * (D + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_lt hD.le
      _ = D / (D + 1) := div_eq_mul_inv D (D + 1)
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma opNorm_conj_le_of_expExpansion {A : Mat2C} {M : Mat2C} (hM : IsUnit M)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A)) :
    ∃ D' lam' : ℝ, 0 < D' ∧ 0 < lam' ∧ ∀ s ≥ 0,
      ‖evolFamily (fun _ ↦ toRealCLM2 (M⁻¹ * A * M)) 0 s‖ ≤ D' * Real.exp (-lam' * s) := by
  obtain ⟨D, lam, hwith⟩ := hexp
  obtain ⟨hD, hlam, hbwd⟩ := hasExpExpansionWith_iff.mp hwith
  have hMinv : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
  set D' := matInfNorm M⁻¹ * matInfNorm M * D
  have hD' : 0 < D' :=
    mul_pos (mul_pos (matInfNorm_pos_of_isUnit hMinv) (matInfNorm_pos_of_isUnit hM)) hD
  refine ⟨D', lam, hD', hlam, fun s hs ↦ ?_⟩
  rw [evolFamily_conj A hM 0 s]
  calc ‖(toRealCLM2 M⁻¹).comp ((evolFamily (fun _ ↦ toRealCLM2 A) 0 s).comp (toRealCLM2 M))‖
      ≤ ‖toRealCLM2 M⁻¹‖ *
          ‖(evolFamily (fun _ ↦ toRealCLM2 A) 0 s).comp (toRealCLM2 M)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖toRealCLM2 M⁻¹‖ *
          (‖evolFamily (fun _ ↦ toRealCLM2 A) 0 s‖ * ‖toRealCLM2 M‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ matInfNorm M⁻¹ * ((D * Real.exp (-lam * (s - 0))) * matInfNorm M) := by
        refine mul_le_mul (opNorm_toRealCLM2_le M⁻¹)
          (mul_le_mul (hbwd 0 le_rfl s hs hs) (opNorm_toRealCLM2_le M) (norm_nonneg _)
            (mul_nonneg hD.le (Real.exp_nonneg _)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (matInfNorm_nonneg M⁻¹)
    _ = D' * Real.exp (-lam * s) := by
        simp only [D', sub_zero]
        ring

/-- Diagonal case of Section 4 of `arXiv:2409.14108`: if $x' = A x$ admits an exponential
expansion on $[0, \infty)$ and $M^{-1} A M = \mathrm{diag}(\mu_1, \mu_2)$, then
$\Re(\mu_1) > 0$, $\Re(\mu_2) > 0$, and $x' = A x$ admits an exponential expansion with constant
$D = \|M\|_\infty \|M^{-1}\|_\infty$ and exponent $\lambda = \min\{\Re(\mu_1), \Re(\mu_2)\}$. -/
theorem hasExpExpansionWith_of_conj_diagMat2 {A M : Mat2C} (hM : IsUnit M) {μ₁ μ₂ : ℂ}
    (hconj : M⁻¹ * A * M = diagMat2 μ₁ μ₂)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A)) :
    0 < μ₁.re ∧ 0 < μ₂.re ∧
      HasExpExpansionWith (fun _ : ℝ ↦ toRealCLM2 A)
        (matInfNorm M * matInfNorm M⁻¹) (min μ₁.re μ₂.re) := by
  obtain ⟨D', lam', hD', hlam', hbound⟩ := opNorm_conj_le_of_expExpansion hM hexp
  have hnorm_s : ∀ s ≥ 0,
      max (Real.exp (-μ₁.re * s)) (Real.exp (-μ₂.re * s)) ≤ D' * Real.exp (-lam' * s) := by
    intro s hs
    have h := hbound s hs
    rw [hconj, evolFamily_diagMat2, opNorm_toRealCLM2_eq, matInfNorm_fundMatDiag] at h
    simpa [zero_sub, mul_neg, neg_mul] using h
  have hμ₁ : 0 < μ₁.re :=
    lt_of_lt_of_le hlam' (re_ge_of_exp_neg_mul_le hD' fun s hs ↦
      (le_max_left _ _).trans (hnorm_s s hs))
  have hμ₂ : 0 < μ₂.re :=
    lt_of_lt_of_le hlam' (re_ge_of_exp_neg_mul_le hD' fun s hs ↦
      (le_max_right _ _).trans (hnorm_s s hs))
  refine ⟨hμ₁, hμ₂, hasExpExpansionWith_iff.mpr ?_⟩
  have hMinv : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
  refine ⟨mul_pos (matInfNorm_pos_of_isUnit hM) (matInfNorm_pos_of_isUnit hMinv),
    lt_min hμ₁ hμ₂, fun t _ s _ hts ↦ ?_⟩
  rw [evolFamily_eq_conj A hM t s, hconj, evolFamily_diagMat2]
  have hsub : 0 ≤ s - t := sub_nonneg.mpr hts
  have hfund : matInfNorm (fundMatDiag μ₁ μ₂ (t - s)) ≤
      Real.exp (-min μ₁.re μ₂.re * (s - t)) := by
    rw [matInfNorm_fundMatDiag]
    refine max_le ?_ ?_
    · apply Real.exp_le_exp.mpr
      have hmin : min μ₁.re μ₂.re ≤ μ₁.re := min_le_left _ _
      nlinarith
    · apply Real.exp_le_exp.mpr
      have hmin : min μ₁.re μ₂.re ≤ μ₂.re := min_le_right _ _
      nlinarith
  calc ‖(toRealCLM2 M).comp
          ((toRealCLM2 (fundMatDiag μ₁ μ₂ (t - s))).comp (toRealCLM2 M⁻¹))‖
      ≤ ‖toRealCLM2 M‖ *
          ‖(toRealCLM2 (fundMatDiag μ₁ μ₂ (t - s))).comp (toRealCLM2 M⁻¹)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖toRealCLM2 M‖ *
          (‖toRealCLM2 (fundMatDiag μ₁ μ₂ (t - s))‖ * ‖toRealCLM2 M⁻¹‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ matInfNorm M * (matInfNorm (fundMatDiag μ₁ μ₂ (t - s)) * matInfNorm M⁻¹) :=
        mul_le_mul (opNorm_toRealCLM2_le M)
          (mul_le_mul (opNorm_toRealCLM2_le _) (opNorm_toRealCLM2_le M⁻¹) (norm_nonneg _)
            (matInfNorm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (matInfNorm_nonneg M)
    _ = matInfNorm M * matInfNorm M⁻¹ * matInfNorm (fundMatDiag μ₁ μ₂ (t - s)) := by ring
    _ ≤ matInfNorm M * matInfNorm M⁻¹ * Real.exp (-min μ₁.re μ₂.re * (s - t)) :=
        mul_le_mul_of_nonneg_left hfund
          (mul_nonneg (matInfNorm_nonneg M) (matInfNorm_nonneg M⁻¹))

/-- Jordan-block case of Section 4 of `arXiv:2409.14108`: if $x' = A x$ admits an exponential
expansion on $[0, \infty)$ and $M^{-1} A M = \begin{pmatrix} \nu & 1 \\ 0 & \nu \end{pmatrix}$,
then $\Re(\nu) > 0$, and for every $0 < \delta < \min\{1, \Re(\nu)\}$, $x' = A x$ admits an
exponential expansion with constant
$D = \|M\|_\infty \|M^{-1}\|_\infty \frac{e^{\delta - 1}}{\delta}$ and exponent
$\lambda = \Re(\nu) - \delta$. -/
theorem hasExpExpansionWith_of_conj_jordanMat2 {A M : Mat2C} (hM : IsUnit M) {ν : ℂ}
    (hconj : M⁻¹ * A * M = jordanMat2 ν)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A)) :
    0 < ν.re ∧ ∀ δ : ℝ, 0 < δ → δ < min 1 ν.re →
      HasExpExpansionWith (fun _ : ℝ ↦ toRealCLM2 A)
        (matInfNorm M * matInfNorm M⁻¹ * (Real.exp (δ - 1) / δ)) (ν.re - δ) := by
  obtain ⟨D', lam', hD', hlam', hbound⟩ := opNorm_conj_le_of_expExpansion hM hexp
  have hν : 0 < ν.re := by
    refine lt_of_lt_of_le hlam' (re_ge_of_exp_neg_mul_le hD' fun s hs ↦ ?_)
    have h := hbound s hs
    rw [hconj, evolFamily_jordanMat2, opNorm_toRealCLM2_eq, matInfNorm_fundMatJordan,
      zero_sub, abs_neg, abs_of_nonneg hs] at h
    have hexp_le : Real.exp (-ν.re * s) ≤ Real.exp (ν.re * -s) * (1 + s) := by
      have h1 : 1 ≤ 1 + s := le_add_of_nonneg_right hs
      calc Real.exp (-ν.re * s) = Real.exp (ν.re * -s) * 1 := by ring_nf
        _ ≤ Real.exp (ν.re * -s) * (1 + s) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    exact hexp_le.trans h
  refine ⟨hν, fun δ hδ0 hδ_min ↦ hasExpExpansionWith_iff.mpr ?_⟩
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ_min (min_le_left _ _)
  have hδν : δ < ν.re := lt_of_lt_of_le hδ_min (min_le_right _ _)
  have hMinv : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
  have hMM : 0 < matInfNorm M * matInfNorm M⁻¹ :=
    mul_pos (matInfNorm_pos_of_isUnit hM) (matInfNorm_pos_of_isUnit hMinv)
  refine ⟨mul_pos hMM (div_pos (Real.exp_pos _) hδ0), sub_pos.mpr hδν, fun t _ s _ hts ↦ ?_⟩
  rw [evolFamily_eq_conj A hM t s, hconj, evolFamily_jordanMat2]
  have hsub : 0 ≤ s - t := sub_nonneg.mpr hts
  have hfund : matInfNorm (fundMatJordan ν (t - s)) ≤
      (Real.exp (δ - 1) / δ) * Real.exp (-(ν.re - δ) * (s - t)) := by
    rw [matInfNorm_fundMatJordan]
    have habs : |t - s| = s - t := by
      rw [← abs_neg, neg_sub, abs_of_nonneg hsub]
    rw [habs]
    calc Real.exp (ν.re * (t - s)) * (1 + (s - t))
        = ((1 + (s - t)) * Real.exp (-δ * (s - t))) * Real.exp (-(ν.re - δ) * (s - t)) := by
          rw [mul_comm (Real.exp (ν.re * (t - s))), mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ (Real.exp (δ - 1) / δ) * Real.exp (-(ν.re - δ) * (s - t)) :=
          mul_le_mul_of_nonneg_right (one_add_mul_exp_le hδ0) (Real.exp_nonneg _)
  calc ‖(toRealCLM2 M).comp
          ((toRealCLM2 (fundMatJordan ν (t - s))).comp (toRealCLM2 M⁻¹))‖
      ≤ ‖toRealCLM2 M‖ *
          ‖(toRealCLM2 (fundMatJordan ν (t - s))).comp (toRealCLM2 M⁻¹)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖toRealCLM2 M‖ *
          (‖toRealCLM2 (fundMatJordan ν (t - s))‖ * ‖toRealCLM2 M⁻¹‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ matInfNorm M * (matInfNorm (fundMatJordan ν (t - s)) * matInfNorm M⁻¹) :=
        mul_le_mul (opNorm_toRealCLM2_le M)
          (mul_le_mul (opNorm_toRealCLM2_le _) (opNorm_toRealCLM2_le M⁻¹) (norm_nonneg _)
            (matInfNorm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (matInfNorm_nonneg M)
    _ = matInfNorm M * matInfNorm M⁻¹ * matInfNorm (fundMatJordan ν (t - s)) := by ring
    _ ≤ matInfNorm M * matInfNorm M⁻¹ *
          ((Real.exp (δ - 1) / δ) * Real.exp (-(ν.re - δ) * (s - t))) :=
        mul_le_mul_of_nonneg_left hfund hMM.le
    _ = matInfNorm M * matInfNorm M⁻¹ * (Real.exp (δ - 1) / δ) *
          Real.exp (-(ν.re - δ) * (s - t)) := by ring

end ExponentialExpansionBounds

end Papers.arxiv_2409_14108
