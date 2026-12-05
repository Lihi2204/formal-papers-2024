module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Lampert, Hendrik Ranocha,
   "Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave
   Equations", arXiv:2402.16669, https://arxiv.org/abs/2402.16669, DOI:
   https://doi.org/10.1007/s44207-025-00006-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16669.Models
public import Papers.arxiv_2402_16669.SbpOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structure-Preserving Semidiscretizations of the Svärd-Kalisch Model

Formalization of Subsection 3.3 of Joshua Lampert and Hendrik
Ranocha, *Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave
Equations* (`arXiv:2402.16669v2`, DOI `10.1007/s44207-025-00006-3`), under standard Lean axioms.

## Main declarations

- **Discrete modified entropy**:
  `discreteModifiedEntropyDensity`, `discreteTotalModifiedEntropy`,
  `discreteTotalModifiedEntropy_time_deriv`.
- **Elliptic operator & primitive-variable equivalence**:
  `skEllipticMatrix`, `skEllipticMatrix_mulVec`, `isSpdMatrix_mass_mul_skEllipticMatrix`,
  `isUnit_skEllipticMatrix`, `skPrimitivePeriodicRhsMomentum`, `sk_primitive_equivalence`.
- **Central periodic Svärd-Kalisch semidiscretization**:
  `skAlphaAuxPeriodic`, `skPeriodicRhsH`, `skPeriodicRhsMomentum`,
  `semi_props_svaerd_kalisch_periodic`, `well_balanced_svaerd_kalisch_periodic`.
- **Upwind periodic Svärd-Kalisch semidiscretization**:
  `skAlphaAuxUpwind`, `skUpwindRhsH`, `skUpwindRhsMomentum`,
  `semi_props_svaerd_kalisch_upwind`.
- **Reflecting boundary Svärd-Kalisch semidiscretizations**:
  `skReflectingRhsH`, `skReflectingRhsMomentum`, `skReflectingUpwindRhsMomentum`,
  `semi_props_svaerd_kalisch_reflecting`, `semi_props_svaerd_kalisch_reflecting_upwind`.

## Source correspondence

- `dispersive_SWE.tex`, Subsection 3.3 (`sect:num-svard-kalisch`):
  - Discrete modified entropy `\eqref{eq:discrete-total-mod-entropy}` and its time derivative.
  - Conservative semidiscretization `\eqref{eq:semi-SK1}`--`\eqref{eq:semi-SK2}`, primitive-variable
    rewrite, SPD property of $M((\bm\eta + \bm D) - D_1 \hat{\bm\beta} D_1)$, and Theorem
    `th:semi-props-SK`.
  - Upwind periodic semidiscretization `\eqref{eq:semi-up-SK1}`--`\eqref{eq:semi-up-SK2}` and
    its entropy-stability / conservation / well-balancedness theorem.
  - Reflecting boundary semidiscretization `\eqref{eq:semi-SK1-reflecting}`--%
    `\eqref{eq:semi-SK2-reflecting}`, its conservation / well-balancedness theorem, and its
    entropy-conservative upwind variant.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_16669

open NumericalAnalysis.SummationByParts
open scoped Matrix

noncomputable section

/-! ### Discrete Modified Entropy and Time-Derivative Chain Rule -/

section DiscreteModifiedEntropy

/-- Discrete modified entropy density
$\hat{\mathbf{U}}(\mathbf{h}, \mathbf{P}) = \mathbf{U}(\mathbf{h}, \mathbf{P}) +
\frac{1}{2} \hat{\boldsymbol{\beta}} (D_1 \mathbf{v})^2$. -/
@[expose] def discreteModifiedEntropyDensity {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (1 / 2 : ℝ) * g * (h i) ^ 2 + (1 / 2 : ℝ) * h i * (v i) ^ 2 +
    g * h i * b i + (1 / 2 : ℝ) * βhat i * ((D₁ *ᵥ v) i) ^ 2

theorem discreteModifiedEntropyDensity_def {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v : Fin N → ℝ) :
    discreteModifiedEntropyDensity g D₁ b βhat h v =
      fun i ↦ (1 / 2 : ℝ) * g * (h i) ^ 2 + (1 / 2 : ℝ) * h i * (v i) ^ 2 +
        g * h i * b i + (1 / 2 : ℝ) * βhat i * ((D₁ *ᵥ v) i) ^ 2 := rfl

@[simp, grind =]
theorem discreteModifiedEntropyDensity_apply {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v : Fin N → ℝ) (i : Fin N) :
    discreteModifiedEntropyDensity g D₁ b βhat h v i =
      (1 / 2 : ℝ) * g * (h i) ^ 2 + (1 / 2 : ℝ) * h i * (v i) ^ 2 +
        g * h i * b i + (1 / 2 : ℝ) * βhat i * ((D₁ *ᵥ v) i) ^ 2 := rfl

/-- Discrete total modified entropy $\hat{\mathcal{E}}(t; \mathbf{h}, \mathbf{P}) =
\mathbf{1}^T M \hat{\mathbf{U}}$. -/
@[expose] def discreteTotalModifiedEntropy {N : ℕ} (g : ℝ) (M D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v : Fin N → ℝ) : ℝ :=
  massInner M (onesVec N) (discreteModifiedEntropyDensity g D₁ b βhat h v)

theorem discreteTotalModifiedEntropy_def {N : ℕ} (g : ℝ) (M D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v : Fin N → ℝ) :
    discreteTotalModifiedEntropy g M D₁ b βhat h v =
      massInner M (onesVec N) (discreteModifiedEntropyDensity g D₁ b βhat h v) := rfl

@[simp, grind =]
theorem discreteTotalModifiedEntropy_apply {N : ℕ} (g : ℝ) (M D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v : Fin N → ℝ) :
    discreteTotalModifiedEntropy g M D₁ b βhat h v =
      massInner M (onesVec N) (discreteModifiedEntropyDensity g D₁ b βhat h v) := rfl

private theorem hasDerivAt_mulVec_apply {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    {v : ℝ → Fin N → ℝ} {t : ℝ} (hv : ∀ k, DifferentiableAt ℝ (fun τ ↦ v τ k) t) (j : Fin N) :
    HasDerivAt (fun τ ↦ (D *ᵥ v τ) j) ((D *ᵥ fun k ↦ deriv (fun τ ↦ v τ k) t) j) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hv k).hasDerivAt.const_mul (D j k)

/-- Chain-rule identity for the time derivative of the discrete total modified entropy
$\hat{\mathcal{E}}(t; \mathbf{h}, \mathbf{P})$ with diagonal norm $M = \mathrm{diag}(\mathbf{m})$
along differentiable trajectories `h(t), v(t)` with momentum `P(t) = hadamardMul (h t) (v t)`. -/
theorem discreteTotalModifiedEntropy_time_deriv {N : ℕ} (g : ℝ)
    (m b βhat : Fin N → ℝ) {D₁ : Matrix (Fin N) (Fin N) ℝ}
    {h v : ℝ → Fin N → ℝ} {t : ℝ}
    (hh : ∀ i, DifferentiableAt ℝ (fun τ ↦ h τ i) t)
    (hv : ∀ i, DifferentiableAt ℝ (fun τ ↦ v τ i) t) :
    let ht : Fin N → ℝ := fun i ↦ deriv (fun τ ↦ h τ i) t
    let vt : Fin N → ℝ := fun i ↦ deriv (fun τ ↦ v τ i) t
    let Pt : Fin N → ℝ := fun i ↦ deriv (fun τ ↦ hadamardMul (h τ) (v τ) i) t
    deriv (fun τ ↦
        discreteTotalModifiedEntropy g (Matrix.diagonal m) D₁ b βhat (h τ) (v τ)) t =
      massInner (Matrix.diagonal m) ht
          (fun i ↦ g * (h t i + b i) - (1 / 2 : ℝ) * (v t i) ^ 2) +
        massInner (Matrix.diagonal m) Pt (v t) +
        massInner (Matrix.diagonal m) (hadamardMul βhat (D₁ *ᵥ v t)) (D₁ *ᵥ vt) := by
  intro ht vt Pt
  have hPt : ∀ j, Pt j = ht j * v t j + h t j * vt j := fun j ↦
    ((hh j).hasDerivAt.fun_mul (hv j).hasDerivAt).deriv
  have hd_U : ∀ j : Fin N,
      HasDerivAt (fun τ ↦ discreteModifiedEntropyDensity g D₁ b βhat (h τ) (v τ) j)
        ((1 / 2 : ℝ) * g * (2 * h t j ^ 1 * ht j) +
          ((1 / 2 : ℝ) * ht j * v t j ^ 2 + (1 / 2 : ℝ) * h t j * (2 * v t j ^ 1 * vt j)) +
          g * ht j * b j +
          (1 / 2 : ℝ) * βhat j * (2 * (D₁ *ᵥ v t) j ^ 1 * (D₁ *ᵥ vt) j)) t := fun j ↦
    ((((hh j).hasDerivAt.fun_pow 2).const_mul ((1 / 2 : ℝ) * g)).fun_add
      (((hh j).hasDerivAt.const_mul (1 / 2 : ℝ)).fun_mul ((hv j).hasDerivAt.fun_pow 2))).fun_add
      (((hh j).hasDerivAt.const_mul g).mul_const (b j)) |>.fun_add
      (((hasDerivAt_mulVec_apply D₁ hv j).fun_pow 2).const_mul ((1 / 2 : ℝ) * βhat j))
  have hd_E : HasDerivAt
      (fun τ ↦ discreteTotalModifiedEntropy g (Matrix.diagonal m) D₁ b βhat (h τ) (v τ))
      (∑ j : Fin N, m j *
        ((1 / 2 : ℝ) * g * (2 * h t j ^ 1 * ht j) +
          ((1 / 2 : ℝ) * ht j * v t j ^ 2 + (1 / 2 : ℝ) * h t j * (2 * v t j ^ 1 * vt j)) +
          g * ht j * b j +
          (1 / 2 : ℝ) * βhat j * (2 * (D₁ *ᵥ v t) j ^ 1 * (D₁ *ᵥ vt) j))) t := by
    have hE_eq :
        (fun τ ↦ discreteTotalModifiedEntropy g (Matrix.diagonal m) D₁ b βhat (h τ) (v τ)) =
        fun τ ↦ ∑ j : Fin N,
          m j * discreteModifiedEntropyDensity g D₁ b βhat (h τ) (v τ) j := by
      ext τ
      simp only [discreteTotalModifiedEntropy_apply, massInner_apply, dotProduct,
        Matrix.mulVec_diagonal, onesVec_apply, one_mul]
    rw [hE_eq]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hd_U j).const_mul (m j)
  rw [hd_E.deriv]
  simp only [massInner_apply, dotProduct, Matrix.mulVec_diagonal, hadamardMul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  rw [hPt j]; ring

end DiscreteModifiedEntropy

/-! ### Helper Identities for Diagonal Mass Matrices and Reflecting SBP -/

section Helpers

private theorem hadamardSq_zero {N : ℕ} : hadamardSq (0 : Fin N → ℝ) = 0 := by
  ext i; simp [hadamardSq_apply]

private theorem massInner_diagonal_onesVec_hadamardMul {N : ℕ} (m u w : Fin N → ℝ) :
    massInner (Matrix.diagonal m) (onesVec N) (hadamardMul u w) =
      massInner (Matrix.diagonal m) u w := by
  simp only [massInner_apply, dotProduct, Matrix.mulVec_diagonal, onesVec_apply, hadamardMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private theorem massInner_diagonal_hadamardMul_swap {N : ℕ} (m a b c : Fin N → ℝ) :
    massInner (Matrix.diagonal m) (hadamardMul a b) c =
      massInner (Matrix.diagonal m) (hadamardMul a c) b := by
  rw [massInner_diagonal_hadamardMul, hadamardMul_comm b c, ← massInner_diagonal_hadamardMul]

private theorem interiorProjMat_mulVec_hadamardMul_right {N : ℕ} (h v : Fin N → ℝ)
    (hv : interiorProjMat N *ᵥ v = v) :
    interiorProjMat N *ᵥ hadamardMul h v = hadamardMul h v := by
  ext i
  have hvi : (interiorProjMat N *ᵥ v) i = v i := congrFun hv i
  simp only [interiorProjMat_def, Matrix.mulVec_diagonal, hadamardMul_apply] at hvi ⊢
  split_ifs at hvi ⊢
  · rw [zero_mul] at hvi; simp [← hvi]
  · simp

private theorem sbpBoundaryOp_mulVec_of_interiorProj {N : ℕ} {u : Fin N → ℝ}
    (hu : interiorProjMat N *ᵥ u = u) : sbpBoundaryOp N *ᵥ u = 0 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · ext i; exact Fin.elim0 i
  · rcases eq_or_ne N 1 with rfl | hN1
    · have hu0 : u = 0 := by
        rw [← hu]; ext i; fin_cases i; simp [interiorProjMat_def]
      rw [hu0, Matrix.mulVec_zero]
    · have hN2 : 2 ≤ N := by omega
      rw [← hu, Matrix.mulVec_mulVec, sbpBoundaryOp_mul_interiorProjMat_eq_zero hN2,
        Matrix.zero_mulVec]

private theorem massInner_skew_of_interiorProj {N : ℕ} {D₁ M : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsFirstDerivSBP D₁ M) (w : Fin N → ℝ) {u : Fin N → ℝ}
    (hu : interiorProjMat N *ᵥ u = u) :
    massInner M (D₁ *ᵥ w) u = -massInner M w (D₁ *ᵥ u) := by
  have hDT : D₁ᵀ * M = sbpBoundaryOp N - M * D₁ := eq_sub_of_add_eq' hD₁.2.2
  rw [massInner_mulVec_left, hDT, Matrix.sub_mulVec, dotProduct_sub,
    sbpBoundaryOp_mulVec_of_interiorProj hu, dotProduct_zero, zero_sub,
    ← Matrix.mulVec_mulVec, massInner_def]

private theorem massInner_skew_of_interiorProj_left {N : ℕ} {D₁ M : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsFirstDerivSBP D₁ M) {w : Fin N → ℝ}
    (hw : interiorProjMat N *ᵥ w = w) (u : Fin N → ℝ) :
    massInner M (D₁ *ᵥ w) u = -massInner M w (D₁ *ᵥ u) := by
  linarith [massInner_symm hD₁.2.1.isSymm (D₁ *ᵥ w) u,
    massInner_symm hD₁.2.1.isSymm w (D₁ *ᵥ u),
    massInner_skew_of_interiorProj hD₁ u hw]

private theorem massInner_upwind_adjoint_of_interiorProj {N : ℕ}
    {D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsUpwindFirstDerivSBP D₁p D₁m M) (w : Fin N → ℝ) {v : Fin N → ℝ}
    (hv : interiorProjMat N *ᵥ v = v) :
    massInner M (D₁p *ᵥ w) v = -massInner M w (D₁m *ᵥ v) := by
  have hDpT : D₁pᵀ * M = sbpBoundaryOp N - M * D₁m := by
    have hT := congrArg Matrix.transpose hu.2.2.2.1
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hu.2.2.1.isSymm.eq] at hT
    have hsym : (sbpBoundaryOp N)ᵀ = sbpBoundaryOp N := by
      rw [sbpBoundaryOp_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, boundaryMatrix_def, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    rw [hsym] at hT; exact eq_sub_of_add_eq hT
  rw [massInner_mulVec_left, hDpT, Matrix.sub_mulVec, dotProduct_sub,
    sbpBoundaryOp_mulVec_of_interiorProj hv, dotProduct_zero, zero_sub,
    ← Matrix.mulVec_mulVec, massInner_def]

private theorem massInner_diagonal_interiorProj_left {N : ℕ} (m u v : Fin N → ℝ) :
    massInner (Matrix.diagonal m) (interiorProjMat N *ᵥ u) v =
      massInner (Matrix.diagonal m) u (interiorProjMat N *ᵥ v) := by
  rw [massInner_mulVec_left, (interiorProjMat_isSymm N).eq, interiorProjMat_def,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_mul_diagonal, ← interiorProjMat_def,
    ← Matrix.mulVec_mulVec, massInner_def]
  congr 1; ext i; simp only [interiorProjMat_def, Matrix.mulVec_diagonal]; ring

private theorem beta_entropy_cancel_of_skew {N : ℕ} {m βhat : Fin N → ℝ}
    {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ} {v vt : Fin N → ℝ}
    (hadj : massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul βhat (D₂ *ᵥ vt)) v =
      -massInner (Matrix.diagonal m) (hadamardMul βhat (D₂ *ᵥ vt)) (D₂ *ᵥ v)) :
    massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul βhat (D₂ *ᵥ vt)) v +
      massInner (Matrix.diagonal m) (hadamardMul βhat (D₂ *ᵥ v)) (D₂ *ᵥ vt) = 0 := by
  rw [hadj, massInner_diagonal_hadamardMul_swap]; ring

private theorem periodic_gamma_entropy_cancel {N : ℕ} {m γhat v : Fin N → ℝ}
    {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hD₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m)) :
    massInner (Matrix.diagonal m) (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) v +
      massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) v = 0 := by
  rw [hD₂.massInner_symm (hadamardMul γhat (D₁ *ᵥ v)) v,
    hD₁.massInner_skew (hadamardMul γhat (D₂ *ᵥ v)) v, massInner_diagonal_hadamardMul_swap]
  ring

private theorem periodic_swe_discharge_cancel {N : ℕ} (g : ℝ)
    {m b h v : Fin N → ℝ} {D₁ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m)) (hb : D₁ *ᵥ b = 0) :
    massInner (Matrix.diagonal m) (onesVec N)
      (-((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
          hadamardMul (hadamardMul h v) (D₁ *ᵥ v) +
          hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
        g • hadamardMul h (D₁ *ᵥ (h + b))) = 0 := by
  have hM : (Matrix.diagonal m).IsSymm := Matrix.isSymm_diagonal m
  have hη : D₁ *ᵥ (h + b) = D₁ *ᵥ h := by rw [Matrix.mulVec_add, hb, add_zero]
  have hneg_r : ∀ u w : Fin N → ℝ,
      massInner (Matrix.diagonal m) u (-w) = -massInner (Matrix.diagonal m) u w := fun u w ↦ by
    simp only [massInner_apply, Matrix.mulVec_neg, dotProduct_neg]
  simp only [massInner_sub_right, hneg_r, massInner_smul_right, massInner_add_right]
  have h1 : massInner (Matrix.diagonal m) (onesVec N) (D₁ *ᵥ hadamardMul h (hadamardSq v)) = 0 :=
    hD₁.onesVec_dotProduct_mulVec _
  have h2 : massInner (Matrix.diagonal m) (onesVec N) (hadamardMul (hadamardMul h v) (D₁ *ᵥ v)) +
      massInner (Matrix.diagonal m) (onesVec N) (hadamardMul v (D₁ *ᵥ hadamardMul h v)) = 0 := by
    rw [massInner_diagonal_onesVec_hadamardMul, massInner_diagonal_onesVec_hadamardMul,
      massInner_symm hM v (D₁ *ᵥ hadamardMul h v), hD₁.massInner_skew (hadamardMul h v) v]
    ring
  have h3 : massInner (Matrix.diagonal m) (onesVec N) (hadamardMul h (D₁ *ᵥ (h + b))) = 0 := by
    rw [hη, massInner_diagonal_onesVec_hadamardMul, massInner_symm hM,
      hD₁.massInner_mulVec_self h]
  have h123 :
      massInner (Matrix.diagonal m) (onesVec N) (D₁ *ᵥ hadamardMul h (hadamardSq v)) +
        massInner (Matrix.diagonal m) (onesVec N) (hadamardMul (hadamardMul h v) (D₁ *ᵥ v)) +
        massInner (Matrix.diagonal m) (onesVec N) (hadamardMul v (D₁ *ᵥ hadamardMul h v)) = 0 := by
    linarith
  rw [h123, h3]; ring

private theorem swe_entropy_cancel_of_skew {N : ℕ} (g : ℝ)
    {m b h v : Fin N → ℝ} {D₁ : Matrix (Fin N) (Fin N) ℝ}
    (hskew1 : massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul h (hadamardSq v)) v =
      -massInner (Matrix.diagonal m) (hadamardMul h (hadamardSq v)) (D₁ *ᵥ v))
    (hskew2 : massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul h v) (h + b) =
      -massInner (Matrix.diagonal m) (hadamardMul h v) (D₁ *ᵥ (h + b))) :
    massInner (Matrix.diagonal m) (-(D₁ *ᵥ hadamardMul h v))
        (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner (Matrix.diagonal m)
        (-((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
            hadamardMul (hadamardMul h v) (D₁ *ᵥ v) +
            hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
          g • hadamardMul h (D₁ *ᵥ (h + b))) v = 0 := by
  have hw1 : (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) =
      g • (h + b) - (1 / 2 : ℝ) • hadamardSq v := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hadamardSq_apply]
  have hneg_l : ∀ u w : Fin N → ℝ,
      massInner (Matrix.diagonal m) (-u) w = -massInner (Matrix.diagonal m) u w := fun u w ↦ by
    simp only [massInner_apply, neg_dotProduct]
  rw [hw1]
  simp only [massInner_sub_right, massInner_smul_right,
    massInner_sub_left, hneg_l, massInner_smul_left, massInner_add_left]
  have h_swe1 : massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul h (hadamardSq v)) v +
      massInner (Matrix.diagonal m) (hadamardMul (hadamardMul h v) (D₁ *ᵥ v)) v = 0 := by
    rw [hskew1]
    have hmul : massInner (Matrix.diagonal m) (hadamardMul (hadamardMul h v) (D₁ *ᵥ v)) v =
        massInner (Matrix.diagonal m) (hadamardMul h (hadamardSq v)) (D₁ *ᵥ v) := by
      simp only [massInner_apply, dotProduct, Matrix.mulVec_diagonal, hadamardMul_apply,
        hadamardSq_apply]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      ring
    linarith
  have h_swe2 : massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul h v) (hadamardSq v) =
      massInner (Matrix.diagonal m) (hadamardMul v (D₁ *ᵥ hadamardMul h v)) v := by
    simp only [massInner_apply, dotProduct, Matrix.mulVec_diagonal, hadamardMul_apply,
      hadamardSq_apply]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
    ring
  have h_swe3 : massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul h v) (h + b) +
      massInner (Matrix.diagonal m) (hadamardMul h (D₁ *ᵥ (h + b))) v = 0 := by
    rw [hskew2]
    have hmul : massInner (Matrix.diagonal m) (hadamardMul h (D₁ *ᵥ (h + b))) v =
        massInner (Matrix.diagonal m) (hadamardMul h v) (D₁ *ᵥ (h + b)) := by
      simp only [massInner_apply, dotProduct, Matrix.mulVec_diagonal, hadamardMul_apply]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      ring
    linarith
  have h_all :
      massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul h (hadamardSq v)) v +
        massInner (Matrix.diagonal m) (hadamardMul (hadamardMul h v) (D₁ *ᵥ v)) v +
        massInner (Matrix.diagonal m) (hadamardMul v (D₁ *ᵥ hadamardMul h v)) v =
      massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul h v) (hadamardSq v) := by
    linarith
  have hg :
      g * massInner (Matrix.diagonal m) (D₁ *ᵥ hadamardMul h v) (h + b) +
        g * massInner (Matrix.diagonal m) (hadamardMul h (D₁ *ᵥ (h + b))) v = 0 := by
    rw [← mul_add, h_swe3, mul_zero]
  rw [h_all]; linarith

private theorem add_pair_eq_zero {a b c d : ℝ} (hab : a + b = 0) (hcd : c + d = 0) :
    (a + (b + c)) + d = 0 := by
  linarith

end Helpers

/-! ### Elliptic Operator Invertibility and Primitive-Variable Equivalence -/

section EllipticAndPrimitive

/-- Elliptic operator $E = \mathrm{diag}(\mathbf{h}) - D_1 \mathrm{diag}(\hat{\boldsymbol{\beta}})
D_1$ appearing in the primitive-variable Svärd-Kalisch semidiscretization. -/
@[expose] def skEllipticMatrix {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (h βhat : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal h - D₁ * Matrix.diagonal βhat * D₁

theorem skEllipticMatrix_def {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) (h βhat : Fin N → ℝ) :
    skEllipticMatrix D₁ h βhat = Matrix.diagonal h - D₁ * Matrix.diagonal βhat * D₁ := rfl

@[simp, grind =]
theorem skEllipticMatrix_apply {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) (h βhat : Fin N → ℝ)
    (i j : Fin N) :
    skEllipticMatrix D₁ h βhat i j =
      Matrix.diagonal h i j - (D₁ * Matrix.diagonal βhat * D₁) i j := rfl

theorem skEllipticMatrix_mulVec {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (h βhat u : Fin N → ℝ) :
    skEllipticMatrix D₁ h βhat *ᵥ u =
      hadamardMul h u - D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ u) := by
  rw [skEllipticMatrix_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  · ext i; simp [Matrix.mulVec_diagonal, hadamardMul_apply]
  · congr 1; ext i; simp [Matrix.mulVec_diagonal, hadamardMul_apply]

/-- Symmetry and positive definiteness of $M(\mathrm{diag}(\mathbf{h}) -
D_1 \mathrm{diag}(\hat{\boldsymbol{\beta}}) D_1)$ when $M = \mathrm{diag}(\mathbf{m})$ with
$m_i > 0$, $D_1$ is periodic SBP, $h_i > 0$, and $\hat{\beta}_i \ge 0$. -/
theorem isSpdMatrix_mass_mul_skEllipticMatrix {N : ℕ}
    {m h βhat : Fin N → ℝ} {D₁ : Matrix (Fin N) (Fin N) ℝ}
    (hm : IsDiagPosWeights m)
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hh : ∀ i, 0 < h i) (hβ : ∀ i, 0 ≤ βhat i) :
    IsSpdMatrix (Matrix.diagonal m * skEllipticMatrix D₁ h βhat) := by
  set M := Matrix.diagonal m
  have hM_symm : M.IsSymm := Matrix.isSymm_diagonal m
  have hDT : D₁ᵀ * M = -(M * D₁) := eq_neg_of_add_eq_zero_right hD₁.2.2
  have hsymm : (M * skEllipticMatrix D₁ h βhat).IsSymm := by
    rw [Matrix.IsSymm, skEllipticMatrix_def, Matrix.mul_sub, Matrix.transpose_sub,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
    congr 1
    calc (M * (D₁ * Matrix.diagonal βhat * D₁))ᵀ
        = ((M * D₁) * (Matrix.diagonal βhat * D₁))ᵀ := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal βhat * D₁)ᵀ * (M * D₁)ᵀ := Matrix.transpose_mul _ _
      _ = (D₁ᵀ * Matrix.diagonal βhat) * (D₁ᵀ * M) := by
            rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_mul, hM_symm.eq]
      _ = (D₁ᵀ * Matrix.diagonal βhat) * (-(M * D₁)) := by rw [hDT]
      _ = -(D₁ᵀ * (Matrix.diagonal βhat * M) * D₁) := by
            rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -((D₁ᵀ * M) * Matrix.diagonal βhat * D₁) := by
            have hcomm : Matrix.diagonal βhat * M = M * Matrix.diagonal βhat := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 1; ext i; exact mul_comm _ _
            rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = -((-(M * D₁)) * Matrix.diagonal βhat * D₁) := by rw [hDT]
      _ = M * (D₁ * Matrix.diagonal βhat * D₁) := by
            rw [Matrix.neg_mul, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
  refine ⟨hsymm, fun u hu ↦ ?_⟩
  have hquad : massInner (M * skEllipticMatrix D₁ h βhat) u u =
      (∑ i : Fin N, m i * h i * (u i) ^ 2) +
        ∑ i : Fin N, m i * βhat i * ((D₁ *ᵥ u) i) ^ 2 := by
    rw [massInner_apply, ← Matrix.mulVec_mulVec, skEllipticMatrix_mulVec, Matrix.mulVec_sub,
      dotProduct_sub, ← massInner_def, ← massInner_def,
      massInner_symm hM_symm u (D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ u)),
      hD₁.massInner_skew (hadamardMul βhat (D₁ *ᵥ u)) u, sub_neg_eq_add]
    dsimp only [M]
    simp only [massInner_apply, dotProduct, Matrix.mulVec_diagonal, hadamardMul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, u i₀ ≠ 0 := Function.ne_iff.mp hu
  have h1 : 0 < ∑ i : Fin N, m i * h i * (u i) ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have := hm i; have := hh i; positivity
    · have := hm i₀; have := hh i₀; positivity
  have h2 : 0 ≤ ∑ i : Fin N, m i * βhat i * ((D₁ *ᵥ u) i) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have := hm i; have := hβ i; positivity
  linarith

/-- Invertibility of the elliptic matrix $\mathrm{diag}(\mathbf{h}) -
D_1 \mathrm{diag}(\hat{\boldsymbol{\beta}}) D_1$. -/
theorem isUnit_skEllipticMatrix {N : ℕ}
    {m h βhat : Fin N → ℝ} {D₁ : Matrix (Fin N) (Fin N) ℝ}
    (hm : IsDiagPosWeights m)
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hh : ∀ i, 0 < h i) (hβ : ∀ i, 0 ≤ βhat i) :
    IsUnit (skEllipticMatrix D₁ h βhat) := by
  have hME : IsUnit (Matrix.diagonal m * skEllipticMatrix D₁ h βhat) :=
    (isSpdMatrix_mass_mul_skEllipticMatrix hm hD₁ hh hβ).isUnit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff] at hME
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hME.2)

/-- Auxiliary vector $\mathbf{y} = \hat{\boldsymbol{\alpha}} D_1(\hat{\boldsymbol{\alpha}}
D_1(\mathbf{h} + \mathbf{b}))$ for the central periodic Svärd-Kalisch scheme. -/
@[expose] def skAlphaAuxPeriodic {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h : Fin N → ℝ) : Fin N → ℝ :=
  hadamardMul αhat (D₁ *ᵥ hadamardMul αhat (D₁ *ᵥ (h + b)))

theorem skAlphaAuxPeriodic_def {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h : Fin N → ℝ) :
    skAlphaAuxPeriodic D₁ b αhat h =
      hadamardMul αhat (D₁ *ᵥ hadamardMul αhat (D₁ *ᵥ (h + b))) := rfl

@[simp, grind =]
theorem skAlphaAuxPeriodic_apply {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h : Fin N → ℝ) (i : Fin N) :
    skAlphaAuxPeriodic D₁ b αhat h i =
      αhat i * (D₁ *ᵥ hadamardMul αhat (D₁ *ᵥ (h + b))) i := rfl

/-- Mass right-hand side $-D_1(\mathbf{h}\mathbf{v}) + D_1 \mathbf{y}$ of
`\eqref{eq:semi-SK1}`. -/
@[expose] def skPeriodicRhsH {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h v : Fin N → ℝ) : Fin N → ℝ :=
  -(D₁ *ᵥ hadamardMul h v) + D₁ *ᵥ skAlphaAuxPeriodic D₁ b αhat h

theorem skPeriodicRhsH_def {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h v : Fin N → ℝ) :
    skPeriodicRhsH D₁ b αhat h v =
      -(D₁ *ᵥ hadamardMul h v) + D₁ *ᵥ skAlphaAuxPeriodic D₁ b αhat h := rfl

@[simp, grind =]
theorem skPeriodicRhsH_apply {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h v : Fin N → ℝ) (i : Fin N) :
    skPeriodicRhsH D₁ b αhat h v i =
      -(D₁ *ᵥ hadamardMul h v) i + (D₁ *ᵥ skAlphaAuxPeriodic D₁ b αhat h) i := rfl

/-- Momentum right-hand side of `\eqref{eq:semi-SK2}`. -/
@[expose] def skPeriodicRhsMomentum {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat h v vt : Fin N → ℝ) : Fin N → ℝ :=
  let y := skAlphaAuxPeriodic D₁ b αhat h;
  -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
      hadamardMul (hadamardMul h v) (D₁ *ᵥ v) + hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
    g • hadamardMul h (D₁ *ᵥ (h + b)) +
    (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul v y + hadamardMul v (D₁ *ᵥ y) + hadamardMul y (D₁ *ᵥ v)) +
    D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ vt) +
    (1 / 2 : ℝ) • (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) +
    (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v))

theorem skPeriodicRhsMomentum_def {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat h v vt : Fin N → ℝ) :
    skPeriodicRhsMomentum g D₁ D₂ b αhat βhat γhat h v vt =
      let y := skAlphaAuxPeriodic D₁ b αhat h;
      -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
          hadamardMul (hadamardMul h v) (D₁ *ᵥ v) + hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
        g • hadamardMul h (D₁ *ᵥ (h + b)) +
        (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul v y + hadamardMul v (D₁ *ᵥ y) + hadamardMul y (D₁ *ᵥ v)) +
        D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ vt) +
        (1 / 2 : ℝ) • (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) +
        (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) := rfl

@[simp, grind =]
theorem skPeriodicRhsMomentum_apply {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat h v vt : Fin N → ℝ) (i : Fin N) :
    skPeriodicRhsMomentum g D₁ D₂ b αhat βhat γhat h v vt i =
      -((1 / 2 : ℝ) * ((D₁ *ᵥ hadamardMul h (hadamardSq v)) i +
          h i * v i * (D₁ *ᵥ v) i + v i * (D₁ *ᵥ hadamardMul h v) i)) -
        g * (h i * (D₁ *ᵥ (h + b)) i) +
        (1 / 2 : ℝ) * ((D₁ *ᵥ hadamardMul v (skAlphaAuxPeriodic D₁ b αhat h)) i +
          v i * (D₁ *ᵥ skAlphaAuxPeriodic D₁ b αhat h) i +
          skAlphaAuxPeriodic D₁ b αhat h i * (D₁ *ᵥ v) i) +
        (D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ vt)) i +
        (1 / 2 : ℝ) * (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) i +
        (1 / 2 : ℝ) * (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) i := rfl

/-- Primitive-variable velocity right-hand side prior to applying $E^{-1}$. -/
@[expose] def skPrimitivePeriodicRhsMomentum {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat γhat h v : Fin N → ℝ) : Fin N → ℝ :=
  let y := skAlphaAuxPeriodic D₁ b αhat h;
  -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
      hadamardMul (hadamardMul h v) (D₁ *ᵥ v) - hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
    g • hadamardMul h (D₁ *ᵥ (h + b)) +
    (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul v y - hadamardMul v (D₁ *ᵥ y) + hadamardMul y (D₁ *ᵥ v)) +
    (1 / 2 : ℝ) • (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) +
    (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v))

theorem skPrimitivePeriodicRhsMomentum_def {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat γhat h v : Fin N → ℝ) :
    skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat h v =
      let y := skAlphaAuxPeriodic D₁ b αhat h;
      -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
          hadamardMul (hadamardMul h v) (D₁ *ᵥ v) - hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
        g • hadamardMul h (D₁ *ᵥ (h + b)) +
        (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul v y - hadamardMul v (D₁ *ᵥ y) + hadamardMul y (D₁ *ᵥ v)) +
        (1 / 2 : ℝ) • (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) +
        (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) := rfl

@[simp, grind =]
theorem skPrimitivePeriodicRhsMomentum_apply {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat γhat h v : Fin N → ℝ) (i : Fin N) :
    skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat h v i =
      -((1 / 2 : ℝ) * ((D₁ *ᵥ hadamardMul h (hadamardSq v)) i +
          h i * v i * (D₁ *ᵥ v) i - v i * (D₁ *ᵥ hadamardMul h v) i)) -
        g * (h i * (D₁ *ᵥ (h + b)) i) +
        (1 / 2 : ℝ) * ((D₁ *ᵥ hadamardMul v (skAlphaAuxPeriodic D₁ b αhat h)) i -
          v i * (D₁ *ᵥ skAlphaAuxPeriodic D₁ b αhat h) i +
          skAlphaAuxPeriodic D₁ b αhat h i * (D₁ *ᵥ v) i) +
        (1 / 2 : ℝ) * (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) i +
        (1 / 2 : ℝ) * (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) i := rfl

/-- Equivalence between the conservative Svärd-Kalisch momentum equation `\eqref{eq:semi-SK2}`
(with $(\mathbf{h}\mathbf{v})_t = \mathbf{h}_t \mathbf{v} + \mathbf{h} \mathbf{v}_t$ and
`\eqref{eq:semi-SK1}`) and the explicit primitive-variable ODE for $\mathbf{v}_t$. -/
theorem sk_primitive_equivalence {N : ℕ} {g : ℝ}
    {b αhat βhat γhat h v ht Pt vt : Fin N → ℝ}
    {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (hE : IsUnit (skEllipticMatrix D₁ h βhat))
    (hht : ht = skPeriodicRhsH D₁ b αhat h v)
    (hprod : Pt = hadamardMul ht v + hadamardMul h vt) :
    Pt = skPeriodicRhsMomentum g D₁ D₂ b αhat βhat γhat h v vt ↔
      vt = (skEllipticMatrix D₁ h βhat)⁻¹ *ᵥ
        skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat h v := by
  have hlin : skEllipticMatrix D₁ h βhat *ᵥ vt =
      skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat h v ↔
        Pt = skPeriodicRhsMomentum g D₁ D₂ b αhat βhat γhat h v vt := by
    constructor <;> intro h <;> ext i <;> have hi := congrFun h i
    · simp only [skEllipticMatrix_mulVec, Pi.sub_apply, hadamardMul_apply,
        skPrimitivePeriodicRhsMomentum_apply] at hi
      rw [hprod, hht]; simp only [Pi.add_apply, hadamardMul_apply, skPeriodicRhsH_apply,
        skPeriodicRhsMomentum_apply]; linarith
    · rw [hprod, hht] at hi; simp only [Pi.add_apply, hadamardMul_apply, skPeriodicRhsH_apply,
        skPeriodicRhsMomentum_apply] at hi
      simp only [skEllipticMatrix_mulVec, Pi.sub_apply, hadamardMul_apply,
        skPrimitivePeriodicRhsMomentum_apply]; linarith
  rw [← hlin]
  have hdet : IsUnit (skEllipticMatrix D₁ h βhat).det := (Matrix.isUnit_iff_isUnit_det _).mp hE
  constructor
  · intro h; rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro h; rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end EllipticAndPrimitive

/-! ### Central Periodic Svärd-Kalisch Semidiscretization -/

section PeriodicCentralSK

/-- **Theorem `th:semi-props-SK`**: the central periodic Svärd-Kalisch semidiscretization
`\eqref{eq:semi-SK1}`--`\eqref{eq:semi-SK2}` conserves total mass, conserves total discharge for
constant bathymetry, conserves the discrete total modified entropy
`\eqref{eq:discrete-total-mod-entropy}`, and is well-balanced. -/
theorem semi_props_svaerd_kalisch_periodic {N : ℕ} {g : ℝ}
    {m b αhat βhat γhat h v ht Pt vt : Fin N → ℝ}
    {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hD₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m))
    (hht : ht = skPeriodicRhsH D₁ b αhat h v)
    (hPt : Pt = skPeriodicRhsMomentum g D₁ D₂ b αhat βhat γhat h v vt) :
    massInner (Matrix.diagonal m) (onesVec N) ht = 0 ∧
    (D₁ *ᵥ b = 0 → massInner (Matrix.diagonal m) (onesVec N) Pt = 0) ∧
    (massInner (Matrix.diagonal m) ht
        (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner (Matrix.diagonal m) Pt v +
      massInner (Matrix.diagonal m) (hadamardMul βhat (D₁ *ᵥ v)) (D₁ *ᵥ vt) = 0) ∧
    (v = 0 → D₁ *ᵥ (h + b) = 0 → vt = 0 → ht = 0 ∧ Pt = 0) := by
  set M := Matrix.diagonal m
  have hM : M.IsSymm := Matrix.isSymm_diagonal m
  set y := skAlphaAuxPeriodic D₁ b αhat h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hht, skPeriodicRhsH_def, massInner_add_right, massInner_apply, Matrix.mulVec_neg,
      dotProduct_neg, hD₁.onesVec_dotProduct_mulVec, massInner_apply,
      hD₁.onesVec_dotProduct_mulVec, neg_zero, add_zero]
  · intro hb
    rw [hPt, skPeriodicRhsMomentum_def]; dsimp only
    rw [massInner_add_right, massInner_add_right, massInner_add_right, massInner_add_right,
      massInner_smul_right, massInner_add_right, massInner_add_right,
      massInner_smul_right, massInner_smul_right]
    have hswe := periodic_swe_discharge_cancel g (h := h) (v := v) hD₁ hb
    have h4 : massInner M (onesVec N) (D₁ *ᵥ hadamardMul v y) = 0 :=
      hD₁.onesVec_dotProduct_mulVec _
    have h5 : massInner M (onesVec N) (hadamardMul v (D₁ *ᵥ y)) +
        massInner M (onesVec N) (hadamardMul y (D₁ *ᵥ v)) = 0 := by
      rw [massInner_diagonal_onesVec_hadamardMul, massInner_diagonal_onesVec_hadamardMul,
        massInner_symm hM y (D₁ *ᵥ v), hD₁.massInner_skew v y]; ring
    have h6 := hD₁.onesVec_dotProduct_mulVec (hadamardMul βhat (D₁ *ᵥ vt))
    have h7 := hD₂.onesVec_dotProduct_mulVec (hadamardMul γhat (D₁ *ᵥ v))
    have h8 := hD₁.onesVec_dotProduct_mulVec (hadamardMul γhat (D₂ *ᵥ v))
    dsimp only [M] at *; simp only [massInner_apply] at *; linarith
  · have hswe := swe_entropy_cancel_of_skew g
      (hD₁.massInner_skew (hadamardMul h (hadamardSq v)) v)
      (hD₁.massInner_skew (hadamardMul h v) (h + b))
    have hw1 : (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) =
        g • (h + b) - (1 / 2 : ℝ) • hadamardSq v := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hadamardSq_apply]
    rw [hht, skPeriodicRhsH_def, massInner_add_left, hPt, skPeriodicRhsMomentum_def]
    dsimp only
    rw [massInner_add_left, massInner_add_left, massInner_add_left, massInner_add_left]
    have h_alpha_rate : massInner M (D₁ *ᵥ y)
        (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) =
        g * massInner M (D₁ *ᵥ y) (h + b) -
          (1 / 2 : ℝ) * massInner M (D₁ *ᵥ y) (hadamardSq v) := by
      rw [hw1, massInner_sub_right, massInner_smul_right, massInner_smul_right]
    rw [h_alpha_rate, massInner_smul_left, massInner_add_left, massInner_add_left,
      massInner_smul_left, massInner_smul_left]
    have h_alpha1 : massInner M (D₁ *ᵥ hadamardMul v y) v +
        massInner M (hadamardMul y (D₁ *ᵥ v)) v = 0 := by
      rw [hD₁.massInner_skew (hadamardMul v y) v, hadamardMul_comm v y,
        massInner_diagonal_hadamardMul_swap]; ring
    have h_alpha2 : massInner M (D₁ *ᵥ y) (hadamardSq v) =
        massInner M (hadamardMul v (D₁ *ᵥ y)) v := by
      rw [hadamardSq_eq_hadamardMul, massInner_symm hM (D₁ *ᵥ y) (hadamardMul v v),
        massInner_diagonal_hadamardMul_swap]
    have h_alpha3 : massInner M (D₁ *ᵥ y) (h + b) = 0 := by
      set z := hadamardMul αhat (D₁ *ᵥ (h + b))
      have hy : y = hadamardMul αhat (D₁ *ᵥ z) := rfl
      rw [hy, hD₁.massInner_skew (hadamardMul αhat (D₁ *ᵥ z)) (h + b),
        massInner_diagonal_hadamardMul_swap, massInner_symm hM,
        hD₁.massInner_mulVec_self z, neg_zero]
    have h_beta := beta_entropy_cancel_of_skew
      (hD₁.massInner_skew (hadamardMul βhat (D₁ *ᵥ vt)) v)
    have h_gamma := periodic_gamma_entropy_cancel (γhat := γhat) (v := v) hD₁ hD₂
    dsimp only [M, y] at *; rw [h_alpha3]; linarith
  · rintro rfl hη rfl
    have hy0 : y = 0 := by simp [y, skAlphaAuxPeriodic_def, hη]
    exact ⟨by simp [hht, skPeriodicRhsH_def, y, hy0],
      by simp [hPt, skPeriodicRhsMomentum_def, hη, hadamardSq_zero]⟩

/-- Coupled well-balancedness corollary for the central periodic Svärd-Kalisch system:
for positive depth $h_i > 0$ and $\hat{\beta}_i \ge 0$, any lake-at-rest state
($\mathbf{v} = \mathbf{0}$, $D_1(\mathbf{h} + \mathbf{b}) = \mathbf{0}$) satisfies
$\mathbf{h}_t = \mathbf{v}_t = \mathbf{P}_t = \mathbf{0}$. -/
theorem well_balanced_svaerd_kalisch_periodic {N : ℕ} {g : ℝ}
    {m b αhat βhat γhat h v ht Pt vt : Fin N → ℝ}
    {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hm : IsDiagPosWeights m)
    (hh : ∀ i, 0 < h i) (hβ : ∀ i, 0 ≤ βhat i)
    (hht : ht = skPeriodicRhsH D₁ b αhat h v)
    (hPt : Pt = skPeriodicRhsMomentum g D₁ D₂ b αhat βhat γhat h v vt)
    (hprod : Pt = hadamardMul ht v + hadamardMul h vt)
    (hv : v = 0) (hη : D₁ *ᵥ (h + b) = 0) :
    ht = 0 ∧ vt = 0 ∧ Pt = 0 := by
  subst hv
  have hy0 : skAlphaAuxPeriodic D₁ b αhat h = 0 := by simp [skAlphaAuxPeriodic_def, hη]
  have hht0 : ht = 0 := by simp [hht, skPeriodicRhsH_def, hy0]
  have hPt_eq : Pt = D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ vt) := by
    simp [hPt, skPeriodicRhsMomentum_def, hη, hadamardSq_zero]
  have hE_vt : skEllipticMatrix D₁ h βhat *ᵥ vt = 0 := by
    rw [skEllipticMatrix_mulVec, ← hPt_eq]
    have hprod' : Pt = hadamardMul h vt := by simpa [hht0] using hprod
    rw [hprod', sub_self]
  have hvt0 : vt = 0 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_skEllipticMatrix hm hD₁ hh hβ)
    calc vt = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ vt := (Matrix.one_mulVec vt).symm
      _ = ((skEllipticMatrix D₁ h βhat)⁻¹ * skEllipticMatrix D₁ h βhat) *ᵥ vt := by
            rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (skEllipticMatrix D₁ h βhat)⁻¹ *ᵥ (skEllipticMatrix D₁ h βhat *ᵥ vt) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hE_vt, Matrix.mulVec_zero]
  exact ⟨hht0, hvt0, by simp [hPt_eq, hvt0]⟩

end PeriodicCentralSK

/-! ### Upwind Periodic Svärd-Kalisch Semidiscretization -/

section PeriodicUpwindSK

/-- Auxiliary vector $\mathbf{y} = \hat{\boldsymbol{\alpha}} D_{1,-}(\hat{\boldsymbol{\alpha}}
D_{1,+}(\mathbf{h} + \mathbf{b}))$ for the upwind periodic Svärd-Kalisch scheme. -/
@[expose] def skAlphaAuxUpwind {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h : Fin N → ℝ) : Fin N → ℝ :=
  hadamardMul αhat (D₁m *ᵥ hadamardMul αhat (D₁p *ᵥ (h + b)))

theorem skAlphaAuxUpwind_def {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h : Fin N → ℝ) :
    skAlphaAuxUpwind D₁p D₁m b αhat h =
      hadamardMul αhat (D₁m *ᵥ hadamardMul αhat (D₁p *ᵥ (h + b))) := rfl

@[simp, grind =]
theorem skAlphaAuxUpwind_apply {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h : Fin N → ℝ) (i : Fin N) :
    skAlphaAuxUpwind D₁p D₁m b αhat h i =
      αhat i * (D₁m *ᵥ hadamardMul αhat (D₁p *ᵥ (h + b))) i := rfl

/-- Mass right-hand side $-D_1(\mathbf{h}\mathbf{v}) + D_{1,-}\mathbf{y}$ of
`\eqref{eq:semi-up-SK1}`. -/
@[expose] def skUpwindRhsH {N : ℕ} (D₁ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h v : Fin N → ℝ) : Fin N → ℝ :=
  -(D₁ *ᵥ hadamardMul h v) + D₁m *ᵥ skAlphaAuxUpwind D₁p D₁m b αhat h

theorem skUpwindRhsH_def {N : ℕ} (D₁ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h v : Fin N → ℝ) :
    skUpwindRhsH D₁ D₁p D₁m b αhat h v =
      -(D₁ *ᵥ hadamardMul h v) + D₁m *ᵥ skAlphaAuxUpwind D₁p D₁m b αhat h := rfl

@[simp, grind =]
theorem skUpwindRhsH_apply {N : ℕ} (D₁ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat h v : Fin N → ℝ) (i : Fin N) :
    skUpwindRhsH D₁ D₁p D₁m b αhat h v i =
      -(D₁ *ᵥ hadamardMul h v) i + (D₁m *ᵥ skAlphaAuxUpwind D₁p D₁m b αhat h) i := rfl

/-- Momentum right-hand side of `\eqref{eq:semi-up-SK2}`. -/
@[expose] def skUpwindRhsMomentum {N : ℕ} (g : ℝ) (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat h v vt : Fin N → ℝ) : Fin N → ℝ :=
  let y := skAlphaAuxUpwind D₁p D₁m b αhat h;
  -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
      hadamardMul (hadamardMul h v) (D₁ *ᵥ v) + hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
    g • hadamardMul h (D₁ *ᵥ (h + b)) +
    (1 / 2 : ℝ) • (D₁m *ᵥ hadamardMul v y + hadamardMul v (D₁m *ᵥ y) + hadamardMul y (D₁p *ᵥ v)) +
    D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ vt) +
    (1 / 2 : ℝ) • (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) +
    (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v))

theorem skUpwindRhsMomentum_def {N : ℕ} (g : ℝ) (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat h v vt : Fin N → ℝ) :
    skUpwindRhsMomentum g D₁ D₂ D₁p D₁m b αhat βhat γhat h v vt =
      let y := skAlphaAuxUpwind D₁p D₁m b αhat h;
      -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
          hadamardMul (hadamardMul h v) (D₁ *ᵥ v) + hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
        g • hadamardMul h (D₁ *ᵥ (h + b)) +
        (1 / 2 : ℝ) •
          (D₁m *ᵥ hadamardMul v y + hadamardMul v (D₁m *ᵥ y) + hadamardMul y (D₁p *ᵥ v)) +
        D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ vt) +
        (1 / 2 : ℝ) • (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) +
        (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) := rfl

@[simp, grind =]
theorem skUpwindRhsMomentum_apply {N : ℕ} (g : ℝ) (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat h v vt : Fin N → ℝ) (i : Fin N) :
    skUpwindRhsMomentum g D₁ D₂ D₁p D₁m b αhat βhat γhat h v vt i =
      -((1 / 2 : ℝ) * ((D₁ *ᵥ hadamardMul h (hadamardSq v)) i +
          h i * v i * (D₁ *ᵥ v) i + v i * (D₁ *ᵥ hadamardMul h v) i)) -
        g * (h i * (D₁ *ᵥ (h + b)) i) +
        (1 / 2 : ℝ) * ((D₁m *ᵥ hadamardMul v (skAlphaAuxUpwind D₁p D₁m b αhat h)) i +
          v i * (D₁m *ᵥ skAlphaAuxUpwind D₁p D₁m b αhat h) i +
          skAlphaAuxUpwind D₁p D₁m b αhat h i * (D₁p *ᵥ v) i) +
        (D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ vt)) i +
        (1 / 2 : ℝ) * (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) i +
        (1 / 2 : ℝ) * (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) i := rfl

/-- **Upwind periodic Svärd-Kalisch theorem**: the semidiscretization
`\eqref{eq:semi-up-SK1}`--`\eqref{eq:semi-up-SK2}` conserves total mass, conserves total discharge
for constant bathymetry, dissipates the discrete total modified entropy
$\frac{d}{dt}\hat{\mathcal{E}} = -g \langle D_{1,-} \mathbf{z}, \mathbf{z} \rangle_M \le 0$ for
$g \ge 0$ and $\mathbf{z} = \hat{\boldsymbol{\alpha}} D_{1,+}(\mathbf{h} + \mathbf{b})$, and is
well-balanced. -/
theorem semi_props_svaerd_kalisch_upwind {N : ℕ} {g : ℝ}
    {m b αhat βhat γhat h v ht Pt vt : Fin N → ℝ}
    {D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hD₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m))
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m))
    (hht : ht = skUpwindRhsH D₁ D₁p D₁m b αhat h v)
    (hPt : Pt = skUpwindRhsMomentum g D₁ D₂ D₁p D₁m b αhat βhat γhat h v vt) :
    massInner (Matrix.diagonal m) (onesVec N) ht = 0 ∧
    (D₁ *ᵥ b = 0 → massInner (Matrix.diagonal m) (onesVec N) Pt = 0) ∧
    (let z := hadamardMul αhat (D₁p *ᵥ (h + b))
     massInner (Matrix.diagonal m) ht
         (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) +
       massInner (Matrix.diagonal m) Pt v +
       massInner (Matrix.diagonal m) (hadamardMul βhat (D₁m *ᵥ v)) (D₁m *ᵥ vt) =
         -g * massInner (Matrix.diagonal m) (D₁m *ᵥ z) z ∧
     (0 ≤ g →
       massInner (Matrix.diagonal m) ht
           (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) +
         massInner (Matrix.diagonal m) Pt v +
         massInner (Matrix.diagonal m) (hadamardMul βhat (D₁m *ᵥ v)) (D₁m *ᵥ vt) ≤ 0)) ∧
    (v = 0 → D₁ *ᵥ (h + b) = 0 → D₁p *ᵥ (h + b) = 0 → vt = 0 → ht = 0 ∧ Pt = 0) := by
  set M := Matrix.diagonal m
  have hM : M.IsSymm := Matrix.isSymm_diagonal m
  set y := skAlphaAuxUpwind D₁p D₁m b αhat h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hht, skUpwindRhsH_def, massInner_add_right, massInner_apply, Matrix.mulVec_neg,
      dotProduct_neg, hD₁.onesVec_dotProduct_mulVec, massInner_apply,
      hu.onesVec_dotProduct_mulVec_right, neg_zero, add_zero]
  · intro hb
    rw [hPt, skUpwindRhsMomentum_def]; dsimp only
    rw [massInner_add_right, massInner_add_right, massInner_add_right, massInner_add_right,
      massInner_smul_right, massInner_add_right, massInner_add_right,
      massInner_smul_right, massInner_smul_right]
    have hswe := periodic_swe_discharge_cancel g (h := h) (v := v) hD₁ hb
    have h4 : massInner M (onesVec N) (D₁m *ᵥ hadamardMul v y) = 0 :=
      hu.onesVec_dotProduct_mulVec_right _
    have h5 : massInner M (onesVec N) (hadamardMul v (D₁m *ᵥ y)) +
        massInner M (onesVec N) (hadamardMul y (D₁p *ᵥ v)) = 0 := by
      rw [massInner_diagonal_onesVec_hadamardMul, massInner_diagonal_onesVec_hadamardMul,
        massInner_symm hM y (D₁p *ᵥ v), hu.massInner_adjoint v y]; ring
    have h6 := hu.onesVec_dotProduct_mulVec_left (hadamardMul βhat (D₁m *ᵥ vt))
    have h7 := hD₂.onesVec_dotProduct_mulVec (hadamardMul γhat (D₁ *ᵥ v))
    have h8 := hD₁.onesVec_dotProduct_mulVec (hadamardMul γhat (D₂ *ᵥ v))
    dsimp only [M] at *; simp only [massInner_apply] at *; linarith
  · dsimp only
    set z := hadamardMul αhat (D₁p *ᵥ (h + b))
    have hrate :
        massInner M ht (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) +
          massInner M Pt v +
          massInner M (hadamardMul βhat (D₁m *ᵥ v)) (D₁m *ᵥ vt) =
          -g * massInner M (D₁m *ᵥ z) z := by
      have hswe := swe_entropy_cancel_of_skew g
        (hD₁.massInner_skew (hadamardMul h (hadamardSq v)) v)
        (hD₁.massInner_skew (hadamardMul h v) (h + b))
      have hw1 : (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) =
          g • (h + b) - (1 / 2 : ℝ) • hadamardSq v := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hadamardSq_apply]
      rw [hht, skUpwindRhsH_def, massInner_add_left, hPt, skUpwindRhsMomentum_def]
      dsimp only
      rw [massInner_add_left, massInner_add_left, massInner_add_left, massInner_add_left]
      have h_alpha_rate : massInner M (D₁m *ᵥ y)
          (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) =
          g * massInner M (D₁m *ᵥ y) (h + b) -
            (1 / 2 : ℝ) * massInner M (D₁m *ᵥ y) (hadamardSq v) := by
        rw [hw1, massInner_sub_right, massInner_smul_right, massInner_smul_right]
      rw [h_alpha_rate, massInner_smul_left, massInner_add_left, massInner_add_left,
        massInner_smul_left, massInner_smul_left]
      have h_alpha1 : massInner M (D₁m *ᵥ hadamardMul v y) v +
          massInner M (hadamardMul y (D₁p *ᵥ v)) v = 0 := by
        have hadj : massInner M (D₁m *ᵥ hadamardMul v y) v =
            -massInner M (hadamardMul v y) (D₁p *ᵥ v) := by
          rw [massInner_symm hM (D₁m *ᵥ hadamardMul v y) v,
            massInner_symm hM (hadamardMul v y) (D₁p *ᵥ v)]
          linarith [hu.massInner_adjoint v (hadamardMul v y)]
        rw [hadj, hadamardMul_comm v y, massInner_diagonal_hadamardMul_swap]; ring
      have h_alpha2 : massInner M (D₁m *ᵥ y) (hadamardSq v) =
          massInner M (hadamardMul v (D₁m *ᵥ y)) v := by
        rw [hadamardSq_eq_hadamardMul, massInner_symm hM (D₁m *ᵥ y) (hadamardMul v v),
          massInner_diagonal_hadamardMul_swap]
      have h_alpha3 : massInner M (D₁m *ᵥ y) (h + b) = -massInner M (D₁m *ᵥ z) z := by
        have hy : y = hadamardMul αhat (D₁m *ᵥ z) := rfl
        have hadj : massInner M (D₁m *ᵥ y) (h + b) = -massInner M y (D₁p *ᵥ (h + b)) := by
          rw [massInner_symm hM (D₁m *ᵥ y) (h + b), massInner_symm hM y (D₁p *ᵥ (h + b))]
          linarith [hu.massInner_adjoint (h + b) y]
        rw [hadj, hy, massInner_diagonal_hadamardMul_swap, massInner_symm hM]
      have h_beta := beta_entropy_cancel_of_skew
        (hu.massInner_adjoint (hadamardMul βhat (D₁m *ᵥ vt)) v)
      have h_gamma := periodic_gamma_entropy_cancel (γhat := γhat) (v := v) hD₁ hD₂
      dsimp only [M, y] at *; rw [h_alpha3]; linarith
    refine ⟨hrate, fun hg ↦ ?_⟩
    rw [hrate]; have hnonneg := hu.massInner_mulVec_right_nonneg z; nlinarith
  · rintro rfl hη hηp rfl
    have hy0 : y = 0 := by simp [y, skAlphaAuxUpwind_def, hηp]
    exact ⟨by simp [hht, skUpwindRhsH_def, y, hy0],
      by simp [hPt, skUpwindRhsMomentum_def, hη, hadamardSq_zero]⟩

end PeriodicUpwindSK

/-! ### Reflecting Boundary Svärd-Kalisch Semidiscretizations -/

section ReflectingSK

/-- Mass right-hand side $-D_1(\mathbf{h}\mathbf{v})$ of `\eqref{eq:semi-SK1-reflecting}`
($\tilde{\alpha} = \tilde{\gamma} = 0$). -/
@[expose] def skReflectingRhsH {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (h v : Fin N → ℝ) : Fin N → ℝ :=
  -(D₁ *ᵥ hadamardMul h v)

theorem skReflectingRhsH_def {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) (h v : Fin N → ℝ) :
    skReflectingRhsH D₁ h v = -(D₁ *ᵥ hadamardMul h v) := rfl

@[simp, grind =]
theorem skReflectingRhsH_apply {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) (h v : Fin N → ℝ)
    (i : Fin N) :
    skReflectingRhsH D₁ h v i = -(D₁ *ᵥ hadamardMul h v) i := rfl

/-- Momentum right-hand side of `\eqref{eq:semi-SK2-reflecting}` with reflecting boundary
projection $P_D = \mathrm{diag}(0, 1, \dots, 1, 0)$. -/
@[expose] def skReflectingRhsMomentum {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v vt : Fin N → ℝ) : Fin N → ℝ :=
  -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
      hadamardMul (hadamardMul h v) (D₁ *ᵥ v) + hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
    g • hadamardMul h (D₁ *ᵥ (h + b)) +
    interiorProjMat N *ᵥ (D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ vt))

theorem skReflectingRhsMomentum_def {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v vt : Fin N → ℝ) :
    skReflectingRhsMomentum g D₁ b βhat h v vt =
      -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
          hadamardMul (hadamardMul h v) (D₁ *ᵥ v) + hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
        g • hadamardMul h (D₁ *ᵥ (h + b)) +
        interiorProjMat N *ᵥ (D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ vt)) := rfl

@[simp, grind =]
theorem skReflectingRhsMomentum_apply {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v vt : Fin N → ℝ) (i : Fin N) :
    skReflectingRhsMomentum g D₁ b βhat h v vt i =
      -((1 / 2 : ℝ) * ((D₁ *ᵥ hadamardMul h (hadamardSq v)) i +
          h i * v i * (D₁ *ᵥ v) i + v i * (D₁ *ᵥ hadamardMul h v) i)) -
        g * (h i * (D₁ *ᵥ (h + b)) i) +
        (interiorProjMat N *ᵥ (D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ vt))) i := rfl

/-- Upwind momentum right-hand side for the reflecting boundary Svärd-Kalisch scheme,
replacing $P_D D_1(\hat{\boldsymbol{\beta}} D_1 \mathbf{v}_t)$ by
$P_D D_{1,+}(\hat{\boldsymbol{\beta}} D_{1,-} \mathbf{v}_t)$. -/
@[expose] def skReflectingUpwindRhsMomentum {N : ℕ} (g : ℝ) (D₁ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (b βhat h v vt : Fin N → ℝ) : Fin N → ℝ :=
  -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
      hadamardMul (hadamardMul h v) (D₁ *ᵥ v) + hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
    g • hadamardMul h (D₁ *ᵥ (h + b)) +
    interiorProjMat N *ᵥ (D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ vt))

theorem skReflectingUpwindRhsMomentum_def {N : ℕ} (g : ℝ)
    (D₁ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (b βhat h v vt : Fin N → ℝ) :
    skReflectingUpwindRhsMomentum g D₁ D₁p D₁m b βhat h v vt =
      -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
          hadamardMul (hadamardMul h v) (D₁ *ᵥ v) + hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
        g • hadamardMul h (D₁ *ᵥ (h + b)) +
        interiorProjMat N *ᵥ (D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ vt)) := rfl

@[simp, grind =]
theorem skReflectingUpwindRhsMomentum_apply {N : ℕ} (g : ℝ)
    (D₁ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (b βhat h v vt : Fin N → ℝ) (i : Fin N) :
    skReflectingUpwindRhsMomentum g D₁ D₁p D₁m b βhat h v vt i =
      -((1 / 2 : ℝ) * ((D₁ *ᵥ hadamardMul h (hadamardSq v)) i +
          h i * v i * (D₁ *ᵥ v) i + v i * (D₁ *ᵥ hadamardMul h v) i)) -
        g * (h i * (D₁ *ᵥ (h + b)) i) +
        (interiorProjMat N *ᵥ (D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ vt))) i := rfl

private theorem reflecting_mass_conserved {N : ℕ} {m h v ht : Fin N → ℝ}
    {D₁ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsFirstDerivSBP D₁ (Matrix.diagonal m))
    (hv_bnd : interiorProjMat N *ᵥ v = v)
    (hht : ht = skReflectingRhsH D₁ h v) :
    massInner (Matrix.diagonal m) (onesVec N) ht = 0 := by
  have hhv_bnd := interiorProjMat_mulVec_hadamardMul_right h v hv_bnd
  rw [hht, skReflectingRhsH_def, massInner_apply, Matrix.mulVec_neg, dotProduct_neg,
    ← massInner_def, massInner_symm (Matrix.isSymm_diagonal m) (onesVec N) _,
    massInner_skew_of_interiorProj_left hD₁ hhv_bnd (onesVec N), hD₁.1,
    massInner_zero_right, neg_zero, neg_zero]

/-- **Reflecting boundary Svärd-Kalisch theorem**: with homogeneous Dirichlet boundary condition
$P_D \mathbf{v} = \mathbf{v}$ ($v_1 = v_N = 0$), the semidiscretization
`\eqref{eq:semi-SK1-reflecting}`--`\eqref{eq:semi-SK2-reflecting}` conserves total mass,
conserves total modified entropy, and is well-balanced. -/
theorem semi_props_svaerd_kalisch_reflecting {N : ℕ} {g : ℝ}
    {m b βhat h v ht Pt vt : Fin N → ℝ}
    {D₁ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsFirstDerivSBP D₁ (Matrix.diagonal m))
    (hv_bnd : interiorProjMat N *ᵥ v = v)
    (hht : ht = skReflectingRhsH D₁ h v)
    (hPt : Pt = skReflectingRhsMomentum g D₁ b βhat h v vt) :
    massInner (Matrix.diagonal m) (onesVec N) ht = 0 ∧
    (massInner (Matrix.diagonal m) ht
        (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner (Matrix.diagonal m) Pt v +
      massInner (Matrix.diagonal m) (hadamardMul βhat (D₁ *ᵥ v)) (D₁ *ᵥ vt) = 0) ∧
    (v = 0 → D₁ *ᵥ (h + b) = 0 → vt = 0 → ht = 0 ∧ Pt = 0) := by
  refine ⟨reflecting_mass_conserved hD₁ hv_bnd hht, ?_, ?_⟩
  · have hhv_bnd := interiorProjMat_mulVec_hadamardMul_right h v hv_bnd
    have hswe := swe_entropy_cancel_of_skew g
      (massInner_skew_of_interiorProj hD₁ (hadamardMul h (hadamardSq v)) hv_bnd)
      (massInner_skew_of_interiorProj_left hD₁ hhv_bnd (h + b))
    have h_beta : massInner (Matrix.diagonal m)
        (interiorProjMat N *ᵥ (D₁ *ᵥ hadamardMul βhat (D₁ *ᵥ vt))) v +
        massInner (Matrix.diagonal m) (hadamardMul βhat (D₁ *ᵥ v)) (D₁ *ᵥ vt) = 0 := by
      rw [massInner_diagonal_interiorProj_left, hv_bnd,
        massInner_skew_of_interiorProj hD₁ (hadamardMul βhat (D₁ *ᵥ vt)) hv_bnd,
        massInner_diagonal_hadamardMul_swap]
      ring
    rw [hht, skReflectingRhsH_def, hPt, skReflectingRhsMomentum_def, massInner_add_left]
    exact add_pair_eq_zero hswe h_beta
  · rintro rfl hη rfl
    exact ⟨by simp [hht, skReflectingRhsH_def],
      by simp [hPt, skReflectingRhsMomentum_def, hη, hadamardSq_zero]⟩

/-- **Upwind reflecting boundary Svärd-Kalisch theorem**: replacing
$P_D D_1(\hat{\boldsymbol{\beta}} D_1 \mathbf{v}_t)$ by
$P_D D_{1,+}(\hat{\boldsymbol{\beta}} D_{1,-} \mathbf{v}_t)$ yields an entropy-conservative,
mass-conservative, well-balanced semidiscretization under $P_D \mathbf{v} = \mathbf{v}$. -/
theorem semi_props_svaerd_kalisch_reflecting_upwind {N : ℕ} {g : ℝ}
    {m b βhat h v ht Pt vt : Fin N → ℝ}
    {D₁ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsFirstDerivSBP D₁ (Matrix.diagonal m))
    (hu : IsUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m))
    (hv_bnd : interiorProjMat N *ᵥ v = v)
    (hht : ht = skReflectingRhsH D₁ h v)
    (hPt : Pt = skReflectingUpwindRhsMomentum g D₁ D₁p D₁m b βhat h v vt) :
    massInner (Matrix.diagonal m) (onesVec N) ht = 0 ∧
    (massInner (Matrix.diagonal m) ht
        (fun i ↦ g * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner (Matrix.diagonal m) Pt v +
      massInner (Matrix.diagonal m) (hadamardMul βhat (D₁m *ᵥ v)) (D₁m *ᵥ vt) = 0) ∧
    (v = 0 → D₁ *ᵥ (h + b) = 0 → vt = 0 → ht = 0 ∧ Pt = 0) := by
  refine ⟨reflecting_mass_conserved hD₁ hv_bnd hht, ?_, ?_⟩
  · have hhv_bnd := interiorProjMat_mulVec_hadamardMul_right h v hv_bnd
    have hswe := swe_entropy_cancel_of_skew g
      (massInner_skew_of_interiorProj hD₁ (hadamardMul h (hadamardSq v)) hv_bnd)
      (massInner_skew_of_interiorProj_left hD₁ hhv_bnd (h + b))
    have h_beta : massInner (Matrix.diagonal m)
        (interiorProjMat N *ᵥ (D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ vt))) v +
        massInner (Matrix.diagonal m) (hadamardMul βhat (D₁m *ᵥ v)) (D₁m *ᵥ vt) = 0 := by
      rw [massInner_diagonal_interiorProj_left, hv_bnd,
        massInner_upwind_adjoint_of_interiorProj hu (hadamardMul βhat (D₁m *ᵥ vt)) hv_bnd,
        massInner_diagonal_hadamardMul_swap]
      ring
    rw [hht, skReflectingRhsH_def, hPt, skReflectingUpwindRhsMomentum_def, massInner_add_left]
    exact add_pair_eq_zero hswe h_beta
  · rintro rfl hη rfl
    exact ⟨by simp [hht, skReflectingRhsH_def],
      by simp [hPt, skReflectingUpwindRhsMomentum_def, hη, hadamardSq_zero]⟩

end ReflectingSK

end

end Papers.arxiv_2402_16669
