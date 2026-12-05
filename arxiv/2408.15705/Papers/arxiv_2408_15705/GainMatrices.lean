module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Admissible Feedback Gains and Boundary Quadratic Forms for the Hirota–Satsuma System

This module develops the algebraic feedback-gain conditions and $2 \times 2$ boundary quadratic form
matrices for the feedback boundary stabilization of the Hirota–Satsuma system with constant
time-delay (`arXiv:2408.15705v1`):

1. **Gain admissibility**: `IsAdmissibleGain α β`, i.e. `0 < 2 * α ^ 2 + (3 / 2) * β < 1 / 2`,
   together with derived bounds `β < 1 / 3`, `|α| < 1 / 2`, and positivity of
   `1 - 2 * α ^ 2 - 3 * β` and `1 - 2 * β - 2 * α ^ 2`.
2. **Primal boundary dissipation matrix**: `boundaryMatrix α β` ($\Phi_{\alpha,\beta}$), its
   determinant, nonpositivity of `quadForm2 (boundaryMatrix α β)`, and the uniform quantitative
   boundary dissipation constant `dissipationConst α β` ($\mathcal{K}(\alpha, \beta) > 0$).
3. **Adjoint boundary dissipation matrix**: `adjointBoundaryMatrix α β`
   ($\tilde{\Phi}_{\alpha,\beta}$, with exact off-diagonal entry $2\alpha\beta$) and its negative
   definiteness under admissibility.
4. **Perturbed Lyapunov boundary matrix**: `lyapunovMatrix L α β μ₁ μ₂` ($\Psi_{\mu_1,\mu_2}$),
   both the division-free and nonzero-$\alpha$ threshold criteria for negative definiteness, and
   unconditional existence `exists_pos_lyapunovParams` of positive weights `μ₁, μ₂ > 0`.

## Main declarations

* `Papers.«arxiv-2408.15705».IsAdmissibleGain`: feedback gain constraint
  `0 < 2 * α ^ 2 + (3 / 2) * β < 1 / 2`.
* `Papers.«arxiv-2408.15705».quadForm2`: binary quadratic form associated with a `2 × 2` real
  matrix.
* `Papers.«arxiv-2408.15705».boundaryMatrix`, `Papers.«arxiv-2408.15705».dissipationConst`,
  `Papers.«arxiv-2408.15705».half_quadForm2_boundaryMatrix_sub_le`: boundary matrix
  $\Phi_{\alpha,\beta}$, sharp constant $\mathcal{K}(\alpha, \beta) > 0$, and quantitative trace
  dissipation bound.
* `Papers.«arxiv-2408.15705».adjointBoundaryMatrix`,
  `Papers.«arxiv-2408.15705».quadForm2_adjointBoundaryMatrix_nonpos`: adjoint boundary matrix
  $\tilde{\Phi}_{\alpha,\beta}$ and its nonpositivity.
* `Papers.«arxiv-2408.15705».lyapunovMatrix`, `Papers.«arxiv-2408.15705».lyapunovMu2Bound`,
  `Papers.«arxiv-2408.15705».exists_mu2_lyapunovMatrix_negDef_of_mul_lt`,
  `Papers.«arxiv-2408.15705».exists_mu2_lyapunovMatrix_negDef_of_ne_zero`,
  `Papers.«arxiv-2408.15705».exists_pos_lyapunovParams`: perturbed Lyapunov matrix
  $\Psi_{\mu_1,\mu_2}$ and negative-definiteness parameter regimes.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v1`):
  * `\label{eq:cond}`: `Papers.«arxiv-2408.15705».IsAdmissibleGain`.
  * `\label{eq:D.En.0}`, `\label{eq:D.En}`, `\label{eq:Phi}`, `\label{eq:Diss}`:
    `Papers.«arxiv-2408.15705».boundaryMatrix`, `Papers.«arxiv-2408.15705».dissipationConst`,
    `Papers.«arxiv-2408.15705».boundary_dissipation_identity`, and
    `Papers.«arxiv-2408.15705».half_quadForm2_boundaryMatrix_sub_le`.
  * Adjoint dissipativity quadratic form in Section 2.1:
    `Papers.«arxiv-2408.15705».adjointBoundaryMatrix`,
    `Papers.«arxiv-2408.15705».adjoint_dissipation_identity`, and
    `Papers.«arxiv-2408.15705».quadForm2_adjointBoundaryMatrix_nonpos`.
  * `\label{eq:Psi}`, `\label{eq:Psi.1}`, `\label{re:mu}`:
    `Papers.«arxiv-2408.15705».lyapunovMatrix`,
    `Papers.«arxiv-2408.15705».lyapunovMu2Bound`,
    `Papers.«arxiv-2408.15705».exists_mu2_lyapunovMatrix_negDef_of_mul_lt`,
    `Papers.«arxiv-2408.15705».exists_mu2_lyapunovMatrix_negDef_of_ne_zero`, and
    `Papers.«arxiv-2408.15705».exists_pos_lyapunovParams`.

## Source notes

* In Section 2.1 of `arXiv:2408.15705v1`, expanding $(\alpha \omega_x(L) + \beta \theta(0))^2$ in
  $2 \langle A^* (\eta, \omega, \theta), (\eta, \omega, \theta) \rangle_H$ yields off-diagonal
  entries $2 \alpha \beta$ rather than $\alpha \beta$.
  `Papers.«arxiv-2408.15705».adjointBoundaryMatrix` uses the exact off-diagonal entry
  $2 \alpha \beta$, whose determinant $\beta (1 - 2 \alpha^2 - 3 \beta + 2 \beta^2)$ matches the
  admissibility condition `(1.2)`.
* In the parameter bound for $\mu_1$ at the end of Section 3.1 (`\label{re:mu}`), dividing by
  $2 L \alpha^2$ requires $\alpha \neq 0$, whereas `(1.2)` also permits $\alpha = 0$ with
  $\beta \in (0, 1 / 3)$. Both the unconditional cleared-denominator form (valid for all
  $\alpha \in \mathbb{R}$) and the $\alpha \neq 0$ quotient form are formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_15705

/-! ### Feedback gain admissibility and binary quadratic forms -/

/-- Admissibility constraint `0 < 2 * α ^ 2 + (3 / 2) * β < 1 / 2` on the boundary feedback gains
`α` and `β` of the Hirota–Satsuma system with time-delay. -/
def IsAdmissibleGain (α β : ℝ) : Prop :=
  0 < 2 * α ^ 2 + (3 / 2) * β ∧ 2 * α ^ 2 + (3 / 2) * β < 1 / 2

/-- Definitional unfolding of `IsAdmissibleGain`. -/
theorem isAdmissibleGain_def (α β : ℝ) :
    IsAdmissibleGain α β = (0 < 2 * α ^ 2 + (3 / 2) * β ∧ 2 * α ^ 2 + (3 / 2) * β < 1 / 2) := by
  rfl

@[simp, grind =] theorem isAdmissibleGain_iff (α β : ℝ) :
    IsAdmissibleGain α β ↔ 0 < 2 * α ^ 2 + (3 / 2) * β ∧ 2 * α ^ 2 + (3 / 2) * β < 1 / 2 := by
  rfl

/-- Lower inequality of `IsAdmissibleGain`. -/
theorem IsAdmissibleGain.pos {α β : ℝ} (hcond : IsAdmissibleGain α β) :
    0 < 2 * α ^ 2 + (3 / 2) * β := hcond.1

/-- Upper inequality of `IsAdmissibleGain`. -/
theorem IsAdmissibleGain.lt_half {α β : ℝ} (hcond : IsAdmissibleGain α β) :
    2 * α ^ 2 + (3 / 2) * β < 1 / 2 := hcond.2

/-- Under `IsAdmissibleGain α β`, the delay gain satisfies `β < 1 / 3`. -/
theorem IsAdmissibleGain.beta_lt_one_third {α β : ℝ} (hcond : IsAdmissibleGain α β) :
    β < 1 / 3 := by linarith [hcond.2, sq_nonneg α]

/-- Under `0 < β` and `IsAdmissibleGain α β`, `α ^ 2 < 1 / 4`. -/
theorem IsAdmissibleGain.alpha_sq_lt_one_fourth {α β : ℝ} (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) : α ^ 2 < 1 / 4 := by linarith [hcond.2, hβ]

/-- Under `0 < β` and `IsAdmissibleGain α β`, `|α| < 1 / 2`. -/
theorem IsAdmissibleGain.abs_alpha_lt_half {α β : ℝ} (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) : |α| < 1 / 2 := by
  have hsq : |α| ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [sq_abs]; linarith [hcond.alpha_sq_lt_one_fourth hβ]
  nlinarith [abs_nonneg α]

/-- Under `IsAdmissibleGain α β`, `0 < 1 - 2 * α ^ 2 - 3 * β`. -/
theorem IsAdmissibleGain.one_sub_two_alpha_sq_sub_three_beta_pos {α β : ℝ}
    (hcond : IsAdmissibleGain α β) : 0 < 1 - 2 * α ^ 2 - 3 * β := by
  linarith [hcond.2, sq_nonneg α]

/-- Under `IsAdmissibleGain α β`, `0 < 1 - 2 * β - 2 * α ^ 2`. -/
theorem IsAdmissibleGain.one_sub_two_beta_sub_two_alpha_sq_pos {α β : ℝ}
    (hcond : IsAdmissibleGain α β) : 0 < 1 - 2 * β - 2 * α ^ 2 := by
  linarith [hcond.2, hcond.beta_lt_one_third]

/-- Concrete admissible feedback gain benchmark `(α, β) = (1 / 8, 1 / 4)`. -/
theorem isAdmissibleGain_one_eighth_one_fourth : IsAdmissibleGain (1 / 8) (1 / 4) := by
  rw [isAdmissibleGain_iff]; norm_num

/-- Any pure-delay gain `β ∈ (0, 1 / 3)` with `α = 0` satisfies `IsAdmissibleGain 0 β`. -/
theorem isAdmissibleGain_zero_left {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 3) :
    IsAdmissibleGain 0 β := by rw [isAdmissibleGain_iff]; constructor <;> linarith

/-- Binary quadratic form `M 0 0 * x ^ 2 + (M 0 1 + M 1 0) * x * y + M 1 1 * y ^ 2` associated
with a `2 × 2` real matrix `M`. -/
def quadForm2 (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  M 0 0 * x ^ 2 + (M 0 1 + M 1 0) * x * y + M 1 1 * y ^ 2

/-- Definitional unfolding of `quadForm2`. -/
theorem quadForm2_def (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quadForm2 M x y = M 0 0 * x ^ 2 + (M 0 1 + M 1 0) * x * y + M 1 1 * y ^ 2 := by rfl

@[simp, grind =] theorem quadForm2_zero_right (M : Matrix (Fin 2) (Fin 2) ℝ) :
    quadForm2 M 0 0 = 0 := by simp [quadForm2]

@[simp, grind =] theorem quadForm2_zero_matrix (x y : ℝ) : quadForm2 0 x y = 0 := by
  simp [quadForm2]

@[simp, grind =] theorem quadForm2_add (M N : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quadForm2 (M + N) x y = quadForm2 M x y + quadForm2 N x y := by
  simp only [quadForm2, Matrix.add_apply]; ring

@[simp, grind =] theorem quadForm2_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quadForm2 (c • M) x y = c * quadForm2 M x y := by
  simp only [quadForm2, Matrix.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem quadForm2_neg_vars (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quadForm2 M (-x) (-y) = quadForm2 M x y := by simp only [quadForm2]; ring

/-- Equivalence between `quadForm2 M x y` and the matrix-vector pairing
`![x, y] ⬝ᵥ (M *ᵥ ![x, y])`. -/
theorem quadForm2_eq_dotProduct_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quadForm2 M x y = dotProduct ![x, y] (M.mulVec ![x, y]) := by
  simp only [quadForm2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma entry_one_one_neg_of_symm_pos_det {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (h00 : M 0 0 < 0) (hdet : 0 < M.det) : M 1 1 < 0 := by
  rw [Matrix.det_fin_two, ← hsym] at hdet; nlinarith [sq_nonneg (M 0 1)]

private lemma quadForm2_nonpos_of_symm_pos_det {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (h00 : M 0 0 < 0) (hdet : 0 < M.det) (x y : ℝ) :
    quadForm2 M x y ≤ 0 := by
  rw [Matrix.det_fin_two, ← hsym] at hdet
  have hident : M 0 0 * quadForm2 M x y =
      (M 0 0 * x + M 0 1 * y) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * y ^ 2 := by
    simp only [quadForm2, ← hsym]; ring
  have hnn : 0 ≤ M 0 0 * quadForm2 M x y := by
    rw [hident]; nlinarith [sq_nonneg (M 0 0 * x + M 0 1 * y), sq_nonneg y]
  nlinarith

/-! ### Boundary dissipation matrix $\Phi_{\alpha,\beta}$ and dissipation constant -/

/-- Boundary dissipation `2 × 2` matrix $\Phi_{\alpha,\beta}$ governing the energy derivative of
the Hirota–Satsuma system with feedback gains `α` and `β`. -/
def boundaryMatrix (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α ^ 2 - 1 / 2 + β, α * β], ![α * β, β ^ 2 - β]]

/-- Definitional unfolding of `boundaryMatrix`. -/
theorem boundaryMatrix_def (α β : ℝ) :
    boundaryMatrix α β = Matrix.of ![![α ^ 2 - 1 / 2 + β, α * β], ![α * β, β ^ 2 - β]] := by rfl

@[simp, grind =] theorem boundaryMatrix_zero_zero (α β : ℝ) :
    boundaryMatrix α β 0 0 = α ^ 2 - 1 / 2 + β := by rfl

@[simp, grind =] theorem boundaryMatrix_zero_one (α β : ℝ) :
    boundaryMatrix α β 0 1 = α * β := by rfl

@[simp, grind =] theorem boundaryMatrix_one_zero (α β : ℝ) :
    boundaryMatrix α β 1 0 = α * β := by rfl

@[simp, grind =] theorem boundaryMatrix_one_one (α β : ℝ) :
    boundaryMatrix α β 1 1 = β ^ 2 - β := by rfl

/-- Symmetry of `boundaryMatrix α β`. -/
theorem isSymm_boundaryMatrix (α β : ℝ) : (boundaryMatrix α β).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit polynomial expansion of `quadForm2 (boundaryMatrix α β) x y`. -/
theorem quadForm2_boundaryMatrix (α β x y : ℝ) :
    quadForm2 (boundaryMatrix α β) x y =
      (α ^ 2 - 1 / 2 + β) * x ^ 2 + 2 * α * β * x * y + (β ^ 2 - β) * y ^ 2 := by
  simp only [quadForm2, boundaryMatrix_zero_zero, boundaryMatrix_zero_one,
    boundaryMatrix_one_zero, boundaryMatrix_one_one]; ring

/-- Algebraic identity rewriting the boundary energy-rate terms into `boundaryMatrix α β`. -/
theorem boundary_dissipation_identity (α β x y w : ℝ) :
    (β / 2 - 1 / 4) * x ^ 2 - (β / 2) * y ^ 2 + (1 / 2) * (α * x + β * y) ^ 2 - (1 / 2) * w ^ 2 =
      (1 / 2) * quadForm2 (boundaryMatrix α β) x y - (1 / 2) * w ^ 2 := by
  rw [quadForm2_boundaryMatrix]; ring

/-- Under `IsAdmissibleGain α β`, the top-left entry of `boundaryMatrix α β` is negative. -/
theorem boundaryMatrix_entry_zero_zero_neg {α β : ℝ} (hcond : IsAdmissibleGain α β) :
    boundaryMatrix α β 0 0 < 0 := by rw [boundaryMatrix_zero_zero]; linarith [hcond.2, sq_nonneg α]

/-- Closed-form determinant of `boundaryMatrix α β`. -/
theorem det_boundaryMatrix (α β : ℝ) :
    (boundaryMatrix α β).det = β * (-α ^ 2 - (3 / 2) * β + β ^ 2 + 1 / 2) := by
  rw [Matrix.det_fin_two]; simp only [boundaryMatrix_zero_zero, boundaryMatrix_zero_one,
    boundaryMatrix_one_zero, boundaryMatrix_one_one]; ring

/-- Under `0 < β` and `IsAdmissibleGain α β`, `0 < (boundaryMatrix α β).det`. -/
theorem det_boundaryMatrix_pos {α β : ℝ} (hβ : 0 < β) (hcond : IsAdmissibleGain α β) :
    0 < (boundaryMatrix α β).det := by
  rw [det_boundaryMatrix]; exact mul_pos hβ (by nlinarith [hcond.2, sq_nonneg α, sq_nonneg β])

/-- Under `0 < β` and `IsAdmissibleGain α β`, `quadForm2 (boundaryMatrix α β) x y ≤ 0`. -/
theorem quadForm2_boundaryMatrix_nonpos {α β : ℝ} (hβ : 0 < β) (hcond : IsAdmissibleGain α β)
    (x y : ℝ) : quadForm2 (boundaryMatrix α β) x y ≤ 0 :=
  quadForm2_nonpos_of_symm_pos_det (by simp) (boundaryMatrix_entry_zero_zero_neg hcond)
    (det_boundaryMatrix_pos hβ hcond) x y

/-- Explicit boundary dissipation constant $\mathcal{K}(\alpha, \beta)$ controlling all three
boundary trace squares in the energy dissipation law. -/
def dissipationConst (α β : ℝ) : ℝ :=
  min (min (-boundaryMatrix α β 0 0 / 4)
    ((boundaryMatrix α β).det / (-2 * (boundaryMatrix α β 0 0 + boundaryMatrix α β 1 1)))) (1 / 2)

/-- Definitional unfolding of `dissipationConst`. -/
theorem dissipationConst_def (α β : ℝ) :
    dissipationConst α β = min (min (-boundaryMatrix α β 0 0 / 4)
      ((boundaryMatrix α β).det / (-2 * (boundaryMatrix α β 0 0 + boundaryMatrix α β 1 1))))
      (1 / 2) := by rfl

/-- Under `0 < β` and `IsAdmissibleGain α β`, `dissipationConst α β` is strictly positive. -/
theorem dissipationConst_pos {α β : ℝ} (hβ : 0 < β) (hcond : IsAdmissibleGain α β) :
    0 < dissipationConst α β := by
  rw [dissipationConst_def]
  have h00 : boundaryMatrix α β 0 0 < 0 := boundaryMatrix_entry_zero_zero_neg hcond
  have hdet : 0 < (boundaryMatrix α β).det := det_boundaryMatrix_pos hβ hcond
  have h11 : boundaryMatrix α β 1 1 < 0 := entry_one_one_neg_of_symm_pos_det (by simp) h00 hdet
  exact lt_min (lt_min (by linarith) (div_pos hdet (by linarith))) (by norm_num)

/-- Uniform negative-definiteness bound for `boundaryMatrix α β` paired against `(x, y)` together
with the left-endpoint trace term `-(1 / 2) * w ^ 2`. -/
theorem half_quadForm2_boundaryMatrix_sub_le {α β : ℝ} (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) (x y w : ℝ) :
    (1 / 2) * quadForm2 (boundaryMatrix α β) x y - (1 / 2) * w ^ 2 ≤
      -dissipationConst α β * (x ^ 2 + y ^ 2 + w ^ 2) := by
  set a := boundaryMatrix α β 0 0
  set b := boundaryMatrix α β 0 1
  set c := boundaryMatrix α β 1 1
  set d := (boundaryMatrix α β).det
  set ε := min (-a / 4) (d / (-2 * (a + c)))
  have ha : a < 0 := boundaryMatrix_entry_zero_zero_neg hcond
  have hd : 0 < d := det_boundaryMatrix_pos hβ hcond
  have hc : c < 0 := entry_one_one_neg_of_symm_pos_det (by simp) ha hd
  have hd_eq : d = a * c - b ^ 2 := by
    simp only [d, a, b, c, Matrix.det_fin_two, boundaryMatrix_zero_one, boundaryMatrix_one_zero]
    ring
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hd (by linarith))
  have ha' : a + 2 * ε < 0 := by linarith [min_le_left (-a / 4) (d / (-2 * (a + c)))]
  have htr_pos : 0 < -2 * (a + c) := by linarith
  have hmul_d : ε * (-2 * (a + c)) ≤ d :=
    (le_div_iff₀ htr_pos).mp (min_le_right (-a / 4) (d / (-2 * (a + c))))
  let M' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a + 2 * ε, b], ![b, c + 2 * ε]]
  have hM'_det : 0 < M'.det := by
    rw [Matrix.det_fin_two]
    simp only [M', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_pos_of_pos hε_pos]
  have hM'_qf : quadForm2 M' x y ≤ 0 :=
    quadForm2_nonpos_of_symm_pos_det rfl ha' hM'_det x y
  have hqf_split : quadForm2 M' x y =
      quadForm2 (boundaryMatrix α β) x y + 2 * ε * (x ^ 2 + y ^ 2) := by
    simp only [quadForm2, M', a, b, c, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      boundaryMatrix_zero_one, boundaryMatrix_one_zero]
    ring
  have hK_ε : dissipationConst α β ≤ ε := min_le_left _ _
  have hK_half : dissipationConst α β ≤ 1 / 2 := min_le_right _ _
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w]

/-! ### Adjoint boundary matrix $\tilde{\Phi}_{\alpha,\beta}$ -/

/-- Symmetric `2 × 2` boundary matrix $\tilde{\Phi}_{\alpha,\beta}$ governing the quadratic form
$2 \langle A^* W, W \rangle_H$ of the adjoint generator. -/
def adjointBoundaryMatrix (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * α ^ 2 + β - 1, 2 * α * β], ![2 * α * β, 2 * β ^ 2 - β]]

/-- Definitional unfolding of `adjointBoundaryMatrix`. -/
theorem adjointBoundaryMatrix_def (α β : ℝ) :
    adjointBoundaryMatrix α β =
      Matrix.of ![![2 * α ^ 2 + β - 1, 2 * α * β], ![2 * α * β, 2 * β ^ 2 - β]] := by rfl

@[simp, grind =] theorem adjointBoundaryMatrix_zero_zero (α β : ℝ) :
    adjointBoundaryMatrix α β 0 0 = 2 * α ^ 2 + β - 1 := by rfl

@[simp, grind =] theorem adjointBoundaryMatrix_zero_one (α β : ℝ) :
    adjointBoundaryMatrix α β 0 1 = 2 * α * β := by rfl

@[simp, grind =] theorem adjointBoundaryMatrix_one_zero (α β : ℝ) :
    adjointBoundaryMatrix α β 1 0 = 2 * α * β := by rfl

@[simp, grind =] theorem adjointBoundaryMatrix_one_one (α β : ℝ) :
    adjointBoundaryMatrix α β 1 1 = 2 * β ^ 2 - β := by rfl

/-- Symmetry of `adjointBoundaryMatrix α β`. -/
theorem isSymm_adjointBoundaryMatrix (α β : ℝ) : (adjointBoundaryMatrix α β).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit polynomial expansion of `quadForm2 (adjointBoundaryMatrix α β) x y`. -/
theorem quadForm2_adjointBoundaryMatrix (α β x y : ℝ) :
    quadForm2 (adjointBoundaryMatrix α β) x y =
      (2 * α ^ 2 + β - 1) * x ^ 2 + 4 * α * β * x * y + (2 * β ^ 2 - β) * y ^ 2 := by
  simp only [quadForm2, adjointBoundaryMatrix_zero_zero, adjointBoundaryMatrix_zero_one,
    adjointBoundaryMatrix_one_zero, adjointBoundaryMatrix_one_one]; ring

/-- Algebraic identity relating the adjoint integration-by-parts boundary terms to
`adjointBoundaryMatrix α β`. -/
theorem adjoint_dissipation_identity (α β x y z : ℝ) :
    (α * x + β * y) ^ 2 - (1 / 4) * z ^ 2 + (β / 2 - 1 / 2) * x ^ 2 - (β / 2) * y ^ 2 =
      (1 / 2) * quadForm2 (adjointBoundaryMatrix α β) x y - (1 / 4) * z ^ 2 := by
  rw [quadForm2_adjointBoundaryMatrix]; ring

/-- Under `0 < β` and `IsAdmissibleGain α β`, `adjointBoundaryMatrix α β 0 0 < 0`. -/
theorem adjointBoundaryMatrix_entry_zero_zero_neg {α β : ℝ} (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) : adjointBoundaryMatrix α β 0 0 < 0 := by
  rw [adjointBoundaryMatrix_zero_zero]; linarith [hcond.2, hβ]

/-- Closed-form determinant of `adjointBoundaryMatrix α β`. -/
theorem det_adjointBoundaryMatrix (α β : ℝ) :
    (adjointBoundaryMatrix α β).det = β * (1 - 2 * α ^ 2 - 3 * β + 2 * β ^ 2) := by
  rw [Matrix.det_fin_two]; simp only [adjointBoundaryMatrix_zero_zero,
    adjointBoundaryMatrix_zero_one, adjointBoundaryMatrix_one_zero,
    adjointBoundaryMatrix_one_one]; ring

/-- Under `0 < β` and `IsAdmissibleGain α β`, `0 < (adjointBoundaryMatrix α β).det`. -/
theorem det_adjointBoundaryMatrix_pos {α β : ℝ} (hβ : 0 < β) (hcond : IsAdmissibleGain α β) :
    0 < (adjointBoundaryMatrix α β).det := by
  rw [det_adjointBoundaryMatrix]
  exact mul_pos hβ (by nlinarith [hcond.one_sub_two_alpha_sq_sub_three_beta_pos, sq_nonneg β])

/-- Under `0 < β` and `IsAdmissibleGain α β`, `quadForm2 (adjointBoundaryMatrix α β) x y ≤ 0`. -/
theorem quadForm2_adjointBoundaryMatrix_nonpos {α β : ℝ} (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) (x y : ℝ) :
    quadForm2 (adjointBoundaryMatrix α β) x y ≤ 0 :=
  quadForm2_nonpos_of_symm_pos_det (by simp) (adjointBoundaryMatrix_entry_zero_zero_neg hβ hcond)
    (det_adjointBoundaryMatrix_pos hβ hcond) x y

/-! ### Perturbed Lyapunov boundary matrix $\Psi_{\mu_1,\mu_2}$ -/

/-- Perturbed `2 × 2` Lyapunov boundary matrix $\Psi_{\mu_1,\mu_2}$ arising in the constructive
exponential stabilization proof on `(0, L)`. -/
def lyapunovMatrix (L α β μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  boundaryMatrix α β + (L * μ₁) • Matrix.of ![![α ^ 2, α * β], ![α * β, β ^ 2]] +
    μ₂ • Matrix.of ![![β, 0], ![0, 0]]

/-- Definitional unfolding of `lyapunovMatrix`. -/
theorem lyapunovMatrix_def (L α β μ₁ μ₂ : ℝ) :
    lyapunovMatrix L α β μ₁ μ₂ =
      boundaryMatrix α β + (L * μ₁) • Matrix.of ![![α ^ 2, α * β], ![α * β, β ^ 2]] +
        μ₂ • Matrix.of ![![β, 0], ![0, 0]] := by rfl

@[simp, grind =] theorem lyapunovMatrix_zero_zero (L α β μ₁ μ₂ : ℝ) :
    lyapunovMatrix L α β μ₁ μ₂ 0 0 = α ^ 2 - 1 / 2 + β + L * μ₁ * α ^ 2 + μ₂ * β := by
  simp [lyapunovMatrix]

@[simp, grind =] theorem lyapunovMatrix_zero_one (L α β μ₁ μ₂ : ℝ) :
    lyapunovMatrix L α β μ₁ μ₂ 0 1 = α * β + L * μ₁ * (α * β) := by simp [lyapunovMatrix]

@[simp, grind =] theorem lyapunovMatrix_one_zero (L α β μ₁ μ₂ : ℝ) :
    lyapunovMatrix L α β μ₁ μ₂ 1 0 = α * β + L * μ₁ * (α * β) := by simp [lyapunovMatrix]

@[simp, grind =] theorem lyapunovMatrix_one_one (L α β μ₁ μ₂ : ℝ) :
    lyapunovMatrix L α β μ₁ μ₂ 1 1 = β ^ 2 - β + L * μ₁ * β ^ 2 := by simp [lyapunovMatrix]

/-- Symmetry of `lyapunovMatrix L α β μ₁ μ₂`. -/
theorem isSymm_lyapunovMatrix (L α β μ₁ μ₂ : ℝ) : (lyapunovMatrix L α β μ₁ μ₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Decomposition of `quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y` into the unperturbed boundary
form and the two Lyapunov perturbation boundary terms. -/
theorem quadForm2_lyapunovMatrix_eq (L α β μ₁ μ₂ x y : ℝ) :
    quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y =
      quadForm2 (boundaryMatrix α β) x y + L * μ₁ * (α * x + β * y) ^ 2 + μ₂ * β * x ^ 2 := by
  rw [lyapunovMatrix_def, quadForm2_add, quadForm2_add, quadForm2_smul, quadForm2_smul]
  simp only [quadForm2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Factored determinant formula for `lyapunovMatrix L α β μ₁ μ₂`. -/
theorem det_lyapunovMatrix (L α β μ₁ μ₂ : ℝ) :
    (lyapunovMatrix L α β μ₁ μ₂).det =
      (β / 2) *
        ((1 - 2 * (1 + L * μ₁) * α ^ 2 - (1 + L * μ₁) * β - 2 * β - 2 * β * μ₂) +
          2 * (1 + L * μ₁) * (1 + μ₂) * β ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [lyapunovMatrix_zero_zero, lyapunovMatrix_zero_one, lyapunovMatrix_one_zero,
    lyapunovMatrix_one_one]
  ring

/-- Explicit upper threshold for the second Lyapunov weight `μ₂` in terms of `(L, α, β, μ₁)`. -/
def lyapunovMu2Bound (L α β μ₁ : ℝ) : ℝ :=
  min ((1 - 2 * β - 2 * (1 + L * μ₁) * α ^ 2) / (2 * β))
    ((1 - 2 * (1 + L * μ₁) * α ^ 2 - (1 + L * μ₁) * β - 2 * β) / (2 * β))

/-- Definitional unfolding of `lyapunovMu2Bound`. -/
theorem lyapunovMu2Bound_def (L α β μ₁ : ℝ) :
    lyapunovMu2Bound L α β μ₁ =
      min ((1 - 2 * β - 2 * (1 + L * μ₁) * α ^ 2) / (2 * β))
        ((1 - 2 * (1 + L * μ₁) * α ^ 2 - (1 + L * μ₁) * β - 2 * β) / (2 * β)) := by rfl

/-- Division-free positivity of `lyapunovMu2Bound L α β μ₁`, valid for all `α : ℝ` including
`α = 0`. -/
theorem lyapunovMu2Bound_pos_of_mul_lt {L α β μ₁ : ℝ} (hβ : 0 < β)
    (hμ₁_a : 2 * L * α ^ 2 * μ₁ < 1 - 2 * β - 2 * α ^ 2)
    (hμ₁_b : L * (2 * α ^ 2 + β) * μ₁ < 1 - 2 * α ^ 2 - 3 * β) :
    0 < lyapunovMu2Bound L α β μ₁ := by
  rw [lyapunovMu2Bound_def]
  have h2β : 0 < 2 * β := by linarith
  refine lt_min (div_pos ?_ h2β) (div_pos ?_ h2β) <;> linarith

/-- When `0 < β` and `μ₂ < lyapunovMu2Bound L α β μ₁`, `lyapunovMatrix L α β μ₁ μ₂ 0 0 < 0`. -/
theorem lyapunovMatrix_entry_zero_zero_neg {L α β μ₁ μ₂ : ℝ} (hβ : 0 < β)
    (hμ₂_lt : μ₂ < lyapunovMu2Bound L α β μ₁) :
    lyapunovMatrix L α β μ₁ μ₂ 0 0 < 0 := by
  have h2β : 0 < 2 * β := by linarith
  have hmul : μ₂ * (2 * β) < 1 - 2 * β - 2 * (1 + L * μ₁) * α ^ 2 :=
    (lt_div_iff₀ h2β).mp (lt_of_lt_of_le hμ₂_lt (min_le_left _ _))
  rw [lyapunovMatrix_zero_zero]; linarith

/-- When `0 < L`, `0 < β`, `0 < μ₁`, `0 < μ₂`, and `μ₂ < lyapunovMu2Bound L α β μ₁`,
`0 < (lyapunovMatrix L α β μ₁ μ₂).det`. -/
theorem det_lyapunovMatrix_pos {L α β μ₁ μ₂ : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₂_lt : μ₂ < lyapunovMu2Bound L α β μ₁) :
    0 < (lyapunovMatrix L α β μ₁ μ₂).det := by
  have h2β : 0 < 2 * β := by linarith
  have hmul : μ₂ * (2 * β) < 1 - 2 * (1 + L * μ₁) * α ^ 2 - (1 + L * μ₁) * β - 2 * β :=
    (lt_div_iff₀ h2β).mp (lt_of_lt_of_le hμ₂_lt (min_le_right _ _))
  have hterm2 : 0 < 2 * (1 + L * μ₁) * (1 + μ₂) * β ^ 2 := by positivity
  rw [det_lyapunovMatrix]; exact mul_pos (by linarith) (by linarith)

/-- When `0 < L`, `0 < β`, `0 < μ₁`, `0 < μ₂`, and `μ₂ < lyapunovMu2Bound L α β μ₁`, the quadratic
form of `lyapunovMatrix L α β μ₁ μ₂` is nonpositive everywhere. -/
theorem quadForm2_lyapunovMatrix_nonpos {L α β μ₁ μ₂ : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₂_lt : μ₂ < lyapunovMu2Bound L α β μ₁) (x y : ℝ) :
    quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y ≤ 0 :=
  quadForm2_nonpos_of_symm_pos_det (by simp) (lyapunovMatrix_entry_zero_zero_neg hβ hμ₂_lt)
    (det_lyapunovMatrix_pos hL hβ hμ₁ hμ₂ hμ₂_lt) x y

/-- Unconditional division-free negative-definiteness criterion for `lyapunovMatrix L α β μ₁ μ₂`,
valid for all `α : ℝ` (including `α = 0`): the upper bound `lyapunovMu2Bound L α β μ₁` is strictly
positive, and every `μ₂ ∈ (0, lyapunovMu2Bound L α β μ₁)` makes `lyapunovMatrix L α β μ₁ μ₂`
negative definite. -/
theorem exists_mu2_lyapunovMatrix_negDef_of_mul_lt {L α β μ₁ : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hμ₁ : 0 < μ₁) (hμ₁_a : 2 * L * α ^ 2 * μ₁ < 1 - 2 * β - 2 * α ^ 2)
    (hμ₁_b : L * (2 * α ^ 2 + β) * μ₁ < 1 - 2 * α ^ 2 - 3 * β) :
    0 < lyapunovMu2Bound L α β μ₁ ∧
      ∀ μ₂ : ℝ, 0 < μ₂ → μ₂ < lyapunovMu2Bound L α β μ₁ →
        lyapunovMatrix L α β μ₁ μ₂ 0 0 < 0 ∧
          0 < (lyapunovMatrix L α β μ₁ μ₂).det ∧
          ∀ x y : ℝ, quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y ≤ 0 :=
  ⟨lyapunovMu2Bound_pos_of_mul_lt hβ hμ₁_a hμ₁_b, fun _ hμ₂ hμ₂_lt ↦
    ⟨lyapunovMatrix_entry_zero_zero_neg hβ hμ₂_lt,
      det_lyapunovMatrix_pos hL hβ hμ₁ hμ₂ hμ₂_lt,
      quadForm2_lyapunovMatrix_nonpos hL hβ hμ₁ hμ₂ hμ₂_lt⟩⟩

/-- Positivity of the quotient upper bound on `μ₁` when `0 < L`, `0 < β`, `IsAdmissibleGain α β`,
and `α ≠ 0`. -/
theorem lyapunovMu1Bound_pos_of_ne_zero {L α β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) (hα : α ≠ 0) :
    0 < min ((1 - 2 * β - 2 * α ^ 2) / (2 * L * α ^ 2))
      ((1 - 2 * α ^ 2 - 3 * β) / (L * (2 * α ^ 2 + β))) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  exact lt_min (div_pos hcond.one_sub_two_beta_sub_two_alpha_sq_pos (by positivity))
    (div_pos hcond.one_sub_two_alpha_sq_sub_three_beta_pos (by positivity))

/-- Quotient-form negative-definiteness criterion for `lyapunovMatrix L α β μ₁ μ₂` under `α ≠ 0`:
if `μ₁` satisfies the two-term minimum upper bound, then `0 < lyapunovMu2Bound L α β μ₁` and every
`μ₂ ∈ (0, lyapunovMu2Bound L α β μ₁)` makes `lyapunovMatrix L α β μ₁ μ₂` negative definite. -/
theorem exists_mu2_lyapunovMatrix_negDef_of_ne_zero {L α β μ₁ : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hα : α ≠ 0) (hμ₁ : 0 < μ₁)
    (hμ₁_lt : μ₁ < min ((1 - 2 * β - 2 * α ^ 2) / (2 * L * α ^ 2))
      ((1 - 2 * α ^ 2 - 3 * β) / (L * (2 * α ^ 2 + β)))) :
    0 < lyapunovMu2Bound L α β μ₁ ∧
      ∀ μ₂ : ℝ, 0 < μ₂ → μ₂ < lyapunovMu2Bound L α β μ₁ →
        lyapunovMatrix L α β μ₁ μ₂ 0 0 < 0 ∧
          0 < (lyapunovMatrix L α β μ₁ μ₂).det ∧
          ∀ x y : ℝ, quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y ≤ 0 := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hd1 : 0 < 2 * L * α ^ 2 := by positivity
  have hd2 : 0 < L * (2 * α ^ 2 + β) := by positivity
  have h1 := (lt_div_iff₀ hd1).mp (lt_of_lt_of_le hμ₁_lt (min_le_left _ _))
  have h2 := (lt_div_iff₀ hd2).mp (lt_of_lt_of_le hμ₁_lt (min_le_right _ _))
  exact exists_mu2_lyapunovMatrix_negDef_of_mul_lt hL hβ hμ₁ (by linarith) (by linarith)

/-- Existence of strictly positive perturbation weights `μ₁, μ₂ > 0` making
`lyapunovMatrix L α β μ₁ μ₂` negative semi-definite for any `0 < L`, `0 < β`, and admissible
gains `(α, β)` (including `α = 0`). -/
theorem exists_pos_lyapunovParams {L α β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) :
    ∃ μ₁ > 0, ∃ μ₂ > 0, ∀ x y : ℝ, quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y ≤ 0 := by
  have hnum : 0 < 1 - 2 * α ^ 2 - 3 * β := hcond.one_sub_two_alpha_sq_sub_three_beta_pos
  have hden : 0 < 2 * L * (2 * α ^ 2 + β + 1) := mul_pos (by linarith) (by nlinarith [sq_nonneg α])
  set μ₁ := (1 - 2 * α ^ 2 - 3 * β) / (2 * L * (2 * α ^ 2 + β + 1))
  have hμ₁_pos : 0 < μ₁ := div_pos hnum hden
  have hμ₁_eq : μ₁ * (2 * L * (2 * α ^ 2 + β + 1)) = 1 - 2 * α ^ 2 - 3 * β :=
    div_mul_cancel₀ _ hden.ne'
  obtain ⟨hB_pos, hneg⟩ := exists_mu2_lyapunovMatrix_negDef_of_mul_lt hL hβ hμ₁_pos
    (by nlinarith [sq_nonneg α]) (by nlinarith [sq_nonneg α])
  exact ⟨μ₁, hμ₁_pos, lyapunovMu2Bound L α β μ₁ / 2, half_pos hB_pos,
    (hneg _ (half_pos hB_pos) (half_lt_self hB_pos)).2.2⟩

end Papers.arxiv_2408_15705

end
