module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.QuantitativeBifurcation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Quantitative Bifurcation Theorems on Hilbert Scales

This module formalizes under standard Lean axioms the base and finite-regularity quantitative
Lyapunov–Schmidt bifurcation theorems from Section 6.1 (Theorem 6.2, `thm: quant`) of Faver,
Hupkes, and Wright (`arXiv:2412.17733v1`), covering:

* `scaleLevel`, `codLevel`: integer-step regularity levels `((n + 1 : ℕ) : ℝ) * ρ` and
  `(k : ℝ) * ρ` on decreasing Hilbert scales `{X r}`.
* `thm_quant_base`: base-regularity `X ρ → X 0` uniform-in-`ε` existence, uniqueness,
  orthogonality, linear amplitude estimate, and parameter-Lipschitz regularity.
* `thm_quant_per_r`: finite-regularity level-`n` bifurcation theorem with `n`-dependent
  amplitude threshold `a_n > 0` for general operators satisfying `(i)`–`(viii)` up to level `n`
  (consistent with the counterexample in `ErrataQuantitative.thmQuant_no_uniform_amplitude_bound`;
  the repaired uniform-in-`r` semilinear theorem `thm_quant_semilinear` is proved in
  `QuantitativeSemilinear`).

## Main declarations

* `Papers.arxiv_2412_17733.scaleLevel`, `codLevel`
* `Papers.arxiv_2412_17733.thm_quant_base`
* `Papers.arxiv_2412_17733.thm_quant_per_r`

## Source correspondence

* `arXiv:2412.17733v1`, Section 6.1, Theorem 6.2 (`thm: quant`): `thm_quant_base` (base
  `X ρ → X 0` existence and Lipschitz regularity) and `thm_quant_per_r` (finite-regularity
  level-`n` branch with `n`-dependent threshold).
-/

public section

noncomputable section

open Filter FixedPoint MeasureTheory Real Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_17733

/-! ### Regularity scale levels -/

section ScaleLevels

/-- Regularity level `((n + 1 : ℕ) : ℝ) * ρ` for domain spaces `X (scaleLevel n ρ)`,
definitionally equal to `ρ` at `n = 0`. -/
@[expose] def scaleLevel : ℕ → ℝ → ℝ
  | 0, ρ => ρ
  | n + 1, ρ => ((n + 2 : ℕ) : ℝ) * ρ

/-- Explicit product formula unfolding `scaleLevel`. -/
theorem scaleLevel_def (n : ℕ) (ρ : ℝ) : scaleLevel n ρ = ((n + 1 : ℕ) : ℝ) * ρ := by
  cases n with
  | zero => simp [scaleLevel]
  | succ _ => rfl

/-- Base regularity level `scaleLevel 0 ρ = ρ`. -/
@[simp] theorem scaleLevel_zero (ρ : ℝ) : scaleLevel 0 ρ = ρ := rfl

/-- Inductive step `scaleLevel (n + 1) ρ = scaleLevel n ρ + ρ`. -/
@[simp] theorem scaleLevel_succ (n : ℕ) (ρ : ℝ) : scaleLevel (n + 1) ρ = scaleLevel n ρ + ρ := by
  rw [scaleLevel_def, scaleLevel_def]; simp [Nat.cast_add, add_mul]

/-- Nonnegativity of `scaleLevel n ρ` when `0 ≤ ρ`. -/
@[simp] theorem scaleLevel_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ scaleLevel n ρ := by
  rw [scaleLevel_def]; positivity

/-- Monotonicity of `scaleLevel n ρ` in `n` when `0 ≤ ρ`. -/
@[simp] theorem scaleLevel_mono {n m : ℕ} {ρ : ℝ} (hnm : n ≤ m) (hρ : 0 ≤ ρ) :
    scaleLevel n ρ ≤ scaleLevel m ρ := by
  rw [scaleLevel_def, scaleLevel_def]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hnm 1) hρ

/-- One-step monotonicity `scaleLevel n ρ ≤ scaleLevel (n + 1) ρ`. -/
theorem le_scaleLevel_succ (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    scaleLevel n ρ ≤ scaleLevel (n + 1) ρ := scaleLevel_mono (Nat.le_succ n) hρ

/-- Lower bound `ρ ≤ scaleLevel n ρ` for all `n : ℕ` and `0 ≤ ρ`. -/
theorem ρ_le_scaleLevel (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : ρ ≤ scaleLevel n ρ :=
  (scaleLevel_zero ρ).symm.le.trans (scaleLevel_mono (Nat.zero_le n) hρ)

/-- Any real `r` is bounded above by `scaleLevel ⌈r / ρ⌉ ρ` when `0 < ρ`. -/
theorem le_scaleLevel_ceil (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    r ≤ scaleLevel (Nat.ceil (r / ρ)) ρ := by
  have h1 : r / ρ ≤ ((Nat.ceil (r / ρ) + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil (r / ρ)).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (r / ρ)))
  rw [scaleLevel_def]
  exact (div_mul_cancel₀ r hρ.ne').symm.trans_le (mul_le_mul_of_nonneg_right h1 hρ.le)

/-- Codomain regularity level `0` at `k = 0` and `scaleLevel k ρ` at `k + 1`. -/
@[expose] def codLevel : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, ρ => scaleLevel k ρ

/-- Base codomain level `codLevel 0 ρ = 0` (definitionally equal to `0`). -/
@[simp] theorem codLevel_zero (ρ : ℝ) : codLevel 0 ρ = 0 := rfl

/-- Successor codomain level `codLevel (k + 1) ρ = scaleLevel k ρ`. -/
@[simp] theorem codLevel_succ (k : ℕ) (ρ : ℝ) : codLevel (k + 1) ρ = scaleLevel k ρ := rfl

/-- Explicit product formula `codLevel k ρ = (k : ℝ) * ρ`. -/
theorem codLevel_eq (k : ℕ) (ρ : ℝ) : codLevel k ρ = (k : ℝ) * ρ := by
  cases k with
  | zero => simp
  | succ k => rw [codLevel_succ, scaleLevel_def]

/-- Nonnegativity of `codLevel k ρ` when `0 ≤ ρ`. -/
@[simp] theorem codLevel_nonneg {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ codLevel k ρ := by
  rw [codLevel_eq]; positivity

/-- Comparison `codLevel k ρ ≤ scaleLevel k ρ` when `0 ≤ ρ`. -/
theorem codLevel_le_scaleLevel (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    codLevel k ρ ≤ scaleLevel k ρ := by
  rw [codLevel_eq, scaleLevel_def]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hρ

/-- One-step monotonicity `codLevel k ρ ≤ codLevel (k + 1) ρ`. -/
theorem codLevel_le_succ (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : codLevel k ρ ≤ codLevel (k + 1) ρ := by
  rw [codLevel_eq, codLevel_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hρ

/-- Monotonicity of `codLevel k ρ` in `k` when `0 ≤ ρ`. -/
theorem codLevel_mono {k m : ℕ} {ρ : ℝ} (hkm : k ≤ m) (hρ : 0 ≤ ρ) :
    codLevel k ρ ≤ codLevel m ρ := by
  rw [codLevel_eq, codLevel_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hρ

end ScaleLevels

/-! ### Private Hilbert-scale and fixed-point helpers -/

section BaseBifurcation

universe u

private theorem completeSpace_quantXInfty {E F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι : E →L[ℝ] F₀) (v₁ v₂ : F₀) : CompleteSpace (quantXInfty ι v₁ v₂) := by
  have h1 : IsClosed (LinearMap.ker ((InnerProductSpace.toDualMap ℝ F₀ v₁).comp ι).toLinearMap :
      Set E) := isClosed_eq ((InnerProductSpace.toDualMap ℝ F₀ v₁).comp ι).continuous
    continuous_const
  have h2 : IsClosed (LinearMap.ker ((InnerProductSpace.toDualMap ℝ F₀ v₂).comp ι).toLinearMap :
      Set E) := isClosed_eq ((InnerProductSpace.toDualMap ℝ F₀ v₂).comp ι).continuous
    continuous_const
  exact (by rw [quantXInfty_def]; exact h1.inter h2 :
    IsClosed (quantXInfty ι v₁ v₂ : Set E)).completeSpace_coe

private theorem norm_quantProjYCompl_apply_le {F₀ : Type u} [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] {μ₁ μ₂ : F₀} (hμ₁ : ‖μ₁‖ = 1) (hortho : inner ℝ μ₁ μ₂ = 0)
    (hμ₂ : μ₂ = 0 ∨ ‖μ₂‖ = 1) (η : F₀) : ‖quantProjYCompl hμ₁ hortho hμ₂ η‖ ≤ ‖η‖ := by
  change ‖(quantProjYCompl hμ₁ hortho hμ₂ η : F₀)‖ ≤ ‖η‖
  rw [coe_quantProjYCompl_apply]
  have hmem := (mem_quantYInfty μ₁ μ₂ _).1 (sub_quantProjPi_mem_quantYInfty hμ₁ hortho hμ₂ η)
  have hperp : inner ℝ (η - quantProjPi μ₁ μ₂ η) (quantProjPi μ₁ μ₂ η) = 0 := by
    nth_rw 2 [quantProjPi_apply]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hmem.1, hmem.2]; ring
  have hsq : ‖η‖ ^ 2 = ‖η - quantProjPi μ₁ μ₂ η‖ ^ 2 + ‖quantProjPi μ₁ μ₂ η‖ ^ 2 := by
    conv_lhs => rw [show η = (η - quantProjPi μ₁ μ₂ η) + quantProjPi μ₁ μ₂ η from
      (sub_add_cancel _ _).symm]
    rw [norm_add_sq_real, hperp, mul_zero, add_zero]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith [sq_nonneg ‖quantProjPi μ₁ μ₂ η‖]

private theorem quantLinInv_apply_quantLinOp {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (ι : E →L[ℝ] F) (L : E →L[ℝ] F) {ν₁ ν₂ : E} {μ₁ μ₂ : F}
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hν₁ : ‖ι ν₁‖ = 1)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ ({ν₁, ν₂} : Set E))
    (hcoker : LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap =
      Submodule.span ℝ ({μ₁, μ₂} : Set F))
    (hcoerc : ∀ ψ ∈ quantXInfty ι (ι ν₁) (ι ν₂), ‖ψ‖ ≤ C₀ * ‖L ψ‖)
    (ψ : quantXInfty ι (ι ν₁) (ι ν₂)) (η : quantYInfty μ₁ μ₂) (hL : L ψ.1 = η.1) :
    quantLinInv ι L hC₀ hν₁ hker hcoker hcoerc η = ψ := by
  set spec := Classical.choose_spec (exists_quantLinEquiv ι L hC₀ hν₁ hker hcoker hcoerc)
  set e := Classical.choose (exists_quantLinEquiv ι L hC₀ hν₁ hker hcoker hcoerc)
  have he : e ψ = η := Subtype.ext ((spec.1 ψ).trans hL)
  rw [quantLinInv_def]
  exact (congrArg e.symm he.symm).trans (e.symm_apply_apply ψ)

private theorem prod_contraction_solve {X_sub : ℝ → Type u} [∀ ε, NormedAddCommGroup (X_sub ε)]
    (hComp : ∀ ε, CompleteSpace (X_sub ε))
    {ε₀ b₀ M_ν K_Psi C_R C_sub L_R K_Xi K_Xi_sub L_Xi : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hK_Psi : 0 ≤ K_Psi) (hC_R : 0 ≤ C_R)
    (hK_Xi : 0 ≤ K_Xi) (hK_Xi_sub : 0 ≤ K_Xi_sub)
    (Psi : (ε : ℝ) → 0 < ε → ε < ε₀ → X_sub ε → ℝ → ℝ → X_sub ε)
    (Xi : (ε : ℝ) → 0 < ε → ε < ε₀ → X_sub ε → ℝ → ℝ → ℝ)
    (hPsi_le : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀) (ψ : X_sub ε) (ξ a : ℝ),
      ‖ψ‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ε hε0 hε1 ψ ξ a‖ ≤ K_Psi * C_R * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|))
    (hPsi_sub : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀) (ψ ψ' : X_sub ε) (ξ ξ' a : ℝ),
      ‖ψ‖ ≤ b₀ / 4 → ‖ψ'‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |ξ'| ≤ b₀ / 4 →
      |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ε hε0 hε1 ψ ξ a - Psi ε hε0 hε1 ψ' ξ' a‖ ≤
        K_Psi * C_sub * (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|))
    (hPsi_param : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀) (ψ : X_sub ε) (ξ a a' : ℝ),
      ‖ψ‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 →
      |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) → |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ε hε0 hε1 ψ ξ a - Psi ε hε0 hε1 ψ ξ a'‖ ≤ K_Psi * L_R * |a - a'|)
    (hXi_le : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀) (ψ : X_sub ε) (ξ a : ℝ),
      ‖ψ‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ε hε0 hε1 ψ ξ a‖ ≤ b₀ / 4 → |Xi ε hε0 hε1 ψ ξ a| ≤ K_Xi * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|))
    (hXi_sub : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀) (ψ ψ' : X_sub ε) (ξ ξ' a : ℝ),
      ‖ψ‖ ≤ b₀ / 4 → ‖ψ'‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |ξ'| ≤ b₀ / 4 →
      |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ε hε0 hε1 ψ ξ a‖ ≤ b₀ / 4 → ‖Psi ε hε0 hε1 ψ' ξ' a‖ ≤ b₀ / 4 →
      |Xi ε hε0 hε1 ψ ξ a - Xi ε hε0 hε1 ψ' ξ' a| ≤
        K_Xi_sub * (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|))
    (hXi_param : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀) (ψ : X_sub ε) (ξ a a' : ℝ),
      ‖ψ‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 →
      |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) → |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ε hε0 hε1 ψ ξ a‖ ≤ b₀ / 4 → ‖Psi ε hε0 hε1 ψ ξ a'‖ ≤ b₀ / 4 →
      |Xi ε hε0 hε1 ψ ξ a - Xi ε hε0 hε1 ψ ξ a'| ≤ L_Xi * |a - a'|) :
    ∃ a_star > 0, ∃ r₁ > 0, ∃ C₁ > 0, ∃ L₁ > 0,
      ∃ ψ : (ε : ℝ) → ℝ → X_sub ε, ∃ ξ : ℝ → ℝ → ℝ,
        r₁ ≤ b₀ / 4 ∧
        ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < ε₀),
          ψ ε 0 = 0 ∧ ξ ε 0 = 0 ∧
          (∀ a : ℝ, |a| ≤ a_star →
            ψ ε a = Psi ε hε0 hε1 (ψ ε a) (ξ ε a) a ∧
            ξ ε a = Xi ε hε0 hε1 (ψ ε a) (ξ ε a) a ∧
            ‖ψ ε a‖ ≤ r₁ ∧ |ξ ε a| ≤ r₁ ∧ ‖ψ ε a‖ + |ξ ε a| ≤ C₁ * |a|) ∧
          (∀ a a' : ℝ, |a| ≤ a_star → |a'| ≤ a_star →
            ‖ψ ε a - ψ ε a'‖ + |ξ ε a - ξ ε a'| ≤ L₁ * |a - a'|) ∧
          (∀ (a : ℝ) (ψ' : X_sub ε) (ξ' : ℝ), |a| ≤ a_star →
            ‖ψ'‖ ≤ r₁ → |ξ'| ≤ r₁ →
            ψ' = Psi ε hε0 hε1 ψ' ξ' a → ξ' = Xi ε hε0 hε1 ψ' ξ' a →
            ψ' = ψ ε a ∧ ξ' = ξ ε a) := by
  let Z : ℝ → Type u := fun ε ↦ X_sub ε × ℝ
  have (ε : ℝ) : CompleteSpace (Z ε) := by have := hComp ε; exact inferInstance
  let M_Psi : ℝ := max 1 (K_Psi * C_R)
  have hM_Psi : 0 < M_Psi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let b_fp : ℝ := min (b₀ / 4) (Real.sqrt (b₀ / (16 * M_Psi)))
  let a_fp : ℝ := min (b₀ / (4 * (M_ν + b₀ + 1))) (b₀ / (8 * M_Psi))
  have hb_fp_pos : 0 < b_fp := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have ha_fp_pos : 0 < a_fp := lt_min (by positivity) (by positivity)
  have hb_fp_le : b_fp ≤ b₀ / 4 := min_le_left _ _
  have ha_fp_le : a_fp ≤ b₀ / (4 * (M_ν + b₀ + 1)) := min_le_left _ _
  have hPsi_ball_const : K_Psi * C_R * (2 * b_fp ^ 2 + a_fp) ≤ b₀ / 4 := by
    have hsq : b_fp ^ 2 ≤ b₀ / (16 * M_Psi) :=
      (pow_le_pow_left₀ hb_fp_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    have hsum : 2 * b_fp ^ 2 + a_fp ≤ b₀ / (4 * M_Psi) := by
      have ha_le : a_fp ≤ b₀ / (8 * M_Psi) := min_le_right _ _
      calc 2 * b_fp ^ 2 + a_fp ≤ 2 * (b₀ / (16 * M_Psi)) + b₀ / (8 * M_Psi) := by gcongr
        _ = b₀ / (4 * M_Psi) := by field_simp [hM_Psi.ne']; ring
    exact (mul_le_mul (le_max_right 1 (K_Psi * C_R) : K_Psi * C_R ≤ M_Psi) hsum
      (by positivity) hM_Psi.le).trans_eq (by dsimp [M_Psi]; field_simp [hM_Psi.ne'])
  let F : (ε : ℝ) → Z ε → ℝ → Z ε := fun ε p a ↦
    if hε : 0 < ε ∧ ε < ε₀ then (Psi ε hε.1 hε.2 p.1 p.2 a, Xi ε hε.1 hε.2 p.1 p.2 a) else 0
  have hF_def (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < ε₀) (p : Z ε) (a : ℝ) :
      F ε p a = (Psi ε hε0 hε1 p.1 p.2 a, Xi ε hε0 hε1 p.1 p.2 a) := by
    simp only [F, hε0, hε1, and_self, ↓reduceDIte]
  have hPsi_ball (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < ε₀) (p : Z ε) (a : ℝ)
      (hp : ‖p‖ ≤ b_fp) (ha : |a| ≤ a_fp) : ‖Psi ε hε0 hε1 p.1 p.2 a‖ ≤ b₀ / 4 := by
    have hle := hPsi_le ε hε0 hε1 p.1 p.2 a ((le_max_left _ _).trans (hp.trans hb_fp_le))
      ((le_max_right _ _).trans (hp.trans hb_fp_le)) (ha.trans ha_fp_le)
    have h1 := pow_le_pow_left₀ (norm_nonneg p.1) ((le_max_left _ _).trans hp) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg p.2) ((le_max_right _ _).trans hp) 2
    exact hle.trans ((mul_le_mul_of_nonneg_left (by linarith only [h1, h2, ha])
      (mul_nonneg hK_Psi hC_R)).trans hPsi_ball_const)
  let C₀ : ℝ := max 1 (max (2 * max (K_Psi * C_R) K_Xi) (4 * max (K_Psi * C_sub) K_Xi_sub))
  let L₀ : ℝ := max 1 (max (K_Psi * L_R) L_Xi)
  have hMap : ∀ ε, 0 < ε → ε < ε₀ → ∀ (p : Z ε) (a : ℝ),
      ‖p‖ ≤ b_fp → |a| ≤ a_fp → ‖F ε p a‖ ≤ C₀ * (|a| + ‖p‖ ^ 2) := by
    intro ε hε0 hε1 p a hp ha
    have h1 := hPsi_le ε hε0 hε1 p.1 p.2 a ((le_max_left _ _).trans (hp.trans hb_fp_le))
      ((le_max_right _ _).trans (hp.trans hb_fp_le)) (ha.trans ha_fp_le)
    have h2 := hXi_le ε hε0 hε1 p.1 p.2 a ((le_max_left _ _).trans (hp.trans hb_fp_le))
      ((le_max_right _ _).trans (hp.trans hb_fp_le)) (ha.trans ha_fp_le)
      (hPsi_ball ε hε0 hε1 p a hp ha)
    have hsum : ‖p.1‖ ^ 2 + |p.2| ^ 2 + |a| ≤ 2 * (|a| + ‖p‖ ^ 2) := by
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
      linarith only [pow_le_pow_left₀ (norm_nonneg p.1) hp1 2,
        pow_le_pow_left₀ (abs_nonneg p.2) hp2 2, abs_nonneg a]
    have hM_le : 2 * max (K_Psi * C_R) K_Xi ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
    rw [hF_def ε hε0 hε1 p a]
    refine max_le (h1.trans ?_) (h2.trans ?_) <;>
      exact (mul_le_mul (by first | exact le_max_left _ _ | exact le_max_right _ _)
        hsum (by positivity) (le_max_of_le_right hK_Xi)).trans
        (((by intros; ring : ∀ m S : ℝ, m * (2 * S) = 2 * m * S) _ _).le.trans
          (mul_le_mul_of_nonneg_right hM_le (by positivity)))
  have hLip : ∀ ε, 0 < ε → ε < ε₀ → ∀ (p p' : Z ε) (a : ℝ),
      ‖p‖ ≤ b_fp → ‖p'‖ ≤ b_fp → |a| ≤ a_fp →
      ‖F ε p a - F ε p' a‖ ≤ C₀ * (‖p‖ + ‖p'‖ + |a|) * ‖p - p'‖ := by
    intro ε hε0 hε1 p p' a hp hp' ha
    have h1 := hPsi_sub ε hε0 hε1 p.1 p'.1 p.2 p'.2 a
      ((le_max_left _ _).trans (hp.trans hb_fp_le)) ((le_max_left _ _).trans (hp'.trans hb_fp_le))
      ((le_max_right _ _).trans (hp.trans hb_fp_le))
      ((le_max_right _ _).trans (hp'.trans hb_fp_le)) (ha.trans ha_fp_le)
    have h2 := hXi_sub ε hε0 hε1 p.1 p'.1 p.2 p'.2 a
      ((le_max_left _ _).trans (hp.trans hb_fp_le))
      ((le_max_left _ _).trans (hp'.trans hb_fp_le))
      ((le_max_right _ _).trans (hp.trans hb_fp_le))
      ((le_max_right _ _).trans (hp'.trans hb_fp_le)) (ha.trans ha_fp_le)
      (hPsi_ball ε hε0 hε1 p a hp ha) (hPsi_ball ε hε0 hε1 p' a hp' ha)
    have hS : ‖p.1‖ + ‖p'.1‖ + |p.2| + |p'.2| + |a| ≤ 2 * (‖p‖ + ‖p'‖ + |a|) := by
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
      have hp'1 : ‖p'.1‖ ≤ ‖p'‖ := le_max_left _ _
      have hp'2 : |p'.2| ≤ ‖p'‖ := le_max_right _ _
      linarith only [hp1, hp2, hp'1, hp'2, abs_nonneg a]
    have hD : ‖p.1 - p'.1‖ + |p.2 - p'.2| ≤ 2 * ‖p - p'‖ := by
      have hd1 : ‖p.1 - p'.1‖ ≤ ‖p - p'‖ := le_max_left _ _
      have hd2 : |p.2 - p'.2| ≤ ‖p - p'‖ := le_max_right _ _
      linarith only [hd1, hd2]
    have hSD := (mul_le_mul hS hD (by positivity) (by positivity)).trans_eq
      ((by intros; ring : ∀ x y : ℝ, 2 * x * (2 * y) = 4 * (x * y)) _ _)
    have hM_le : 4 * max (K_Psi * C_sub) K_Xi_sub ≤ C₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [hF_def ε hε0 hε1 p a, hF_def ε hε0 hε1 p' a]
    refine max_le (h1.trans ?_) (h2.trans ?_) <;>
      · rw [mul_assoc]
        exact (mul_le_mul (by first | exact le_max_left _ _ | exact le_max_right _ _)
          hSD (by positivity) (le_max_of_le_right hK_Xi_sub)).trans
          (((by intros; ring : ∀ m P : ℝ, m * (4 * P) = 4 * m * P) _ _).le.trans
            ((mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq (mul_assoc _ _ _).symm))
  have hLipA : ∀ ε, 0 < ε → ε < ε₀ → ∀ (p : Z ε) (a a' : ℝ),
      ‖p‖ ≤ b_fp → |a| ≤ a_fp → |a'| ≤ a_fp → ‖F ε p a - F ε p a'‖ ≤ L₀ * |a - a'| := by
    intro ε hε0 hε1 p a a' hp ha ha'
    have h1 := hPsi_param ε hε0 hε1 p.1 p.2 a a' ((le_max_left _ _).trans (hp.trans hb_fp_le))
      ((le_max_right _ _).trans (hp.trans hb_fp_le)) (ha.trans ha_fp_le) (ha'.trans ha_fp_le)
    have h2 := hXi_param ε hε0 hε1 p.1 p.2 a a' ((le_max_left _ _).trans (hp.trans hb_fp_le))
      ((le_max_right _ _).trans (hp.trans hb_fp_le)) (ha.trans ha_fp_le) (ha'.trans ha_fp_le)
      (hPsi_ball ε hε0 hε1 p a hp ha) (hPsi_ball ε hε0 hε1 p a' hp ha')
    rw [hF_def ε hε0 hε1 p a, hF_def ε hε0 hε1 p a']
    exact max_le (h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (abs_nonneg _))) (h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _)))
  obtain ⟨a_star, ha_star, r₁, hr₁, L_fp, hL_fp, _, hr₁_le, hfp, hamp, hfp_lip⟩ :=
    abstract_fixed_point_lip (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      ha_fp_pos hb_fp_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hMap hLip hLipA
  let sol : (ε : ℝ) → ℝ → Z ε := fun ε a ↦ if hε : 0 < ε ∧ ε < ε₀ then
    if ha : |a| ≤ a_star then Classical.choose (hfp ε hε.1 hε.2 a ha) else 0 else 0
  let ψ : (ε : ℝ) → ℝ → X_sub ε := fun ε a ↦ (sol ε a).1
  let ξ : ℝ → ℝ → ℝ := fun ε a ↦ (sol ε a).2
  refine ⟨a_star, ha_star, r₁, hr₁, 8 * C₀, by positivity, 2 * L_fp, by positivity, ψ, ξ,
    hr₁_le.trans hb_fp_le, fun ε hε0 hε1 ↦ ?_⟩
  have hsol_spec (a : ℝ) (ha : |a| ≤ a_star) : sol ε a = F ε (sol ε a) a ∧ ‖sol ε a‖ ≤ r₁ := by
    simpa [sol, hε0, hε1, ha] using (Classical.choose_spec (hfp ε hε0 hε1 a ha)).1
  have h0_bound : ‖ψ ε 0‖ + |ξ ε 0| ≤ 0 := by
    have hs := hsol_spec 0 (by simpa using ha_star.le)
    have hnorm := hamp ε hε0 hε1 0 (sol ε 0) (by simpa using ha_star.le) hs.1 hs.2
    rw [abs_zero, mul_zero] at hnorm
    linarith only [(le_max_left ‖ψ ε 0‖ |ξ ε 0|).trans hnorm,
      (le_max_right ‖ψ ε 0‖ |ξ ε 0|).trans hnorm]
  refine ⟨norm_eq_zero.1 (le_antisymm (by linarith only [h0_bound, abs_nonneg (ξ ε 0)])
      (norm_nonneg _)),
    abs_eq_zero.1 (le_antisymm (by linarith only [h0_bound, norm_nonneg (ψ ε 0)]) (abs_nonneg _)),
    fun a ha ↦ ?_, fun a a' ha ha' ↦ ?_, fun a ψ' ξ' ha hψ' hξ' h1 h2 ↦ ?_⟩
  · obtain ⟨hfix, hnorm⟩ := hsol_spec a ha
    have hfix' := hfix; rw [hF_def ε hε0 hε1 (sol ε a) a] at hfix'
    have hamp' := hamp ε hε0 hε1 a (sol ε a) ha hfix hnorm
    exact ⟨congrArg Prod.fst hfix', congrArg Prod.snd hfix', (le_max_left _ _).trans hnorm,
      (le_max_right _ _).trans hnorm,
      by linarith only [(le_max_left ‖ψ ε a‖ |ξ ε a|).trans hamp',
        (le_max_right ‖ψ ε a‖ |ξ ε a|).trans hamp']⟩
  · obtain ⟨hfix, hnorm⟩ := hsol_spec a ha
    obtain ⟨hfix', hnorm'⟩ := hsol_spec a' ha'
    have hdiff := hfp_lip ε hε0 hε1 a a' (sol ε a) (sol ε a') ha ha' hfix hnorm hfix' hnorm'
    linarith only [(le_max_left ‖ψ ε a - ψ ε a'‖ |ξ ε a - ξ ε a'|).trans hdiff,
      (le_max_right ‖ψ ε a - ψ ε a'‖ |ξ ε a - ξ ε a'|).trans hdiff]
  · have hp'_fix : (ψ', ξ') = F ε (ψ', ξ') a := by
      rw [hF_def ε hε0 hε1 (ψ', ξ') a]; exact Prod.ext h1 h2
    have hpeq : (ψ', ξ') = sol ε a := by
      simpa [sol, hε0, hε1, ha] using
        (Classical.choose_spec (hfp ε hε0 hε1 a ha)).2 (ψ', ξ') ⟨hp'_fix, max_le hψ' hξ'⟩
    exact ⟨congrArg Prod.fst hpeq, congrArg Prod.snd hpeq⟩

/-- Base-level quantitative Lyapunov–Schmidt bifurcation theorem (`X ρ → X 0`) corresponding to
`arXiv:2412.17733v1`, Theorem 6.2 (`thm: quant`). Yields uniform-in-`ε` existence, uniqueness
within radius `r₁ ≤ b₀ / 4`, `X_ε^∞` orthogonality, linear amplitude bounds, and parameter
Lipschitz continuity. -/
theorem thm_quant_base {X : ℝ → Type u} [∀ r, NormedAddCommGroup (X r)]
    [∀ r, InnerProductSpace ℝ (X r)] [∀ r, CompleteSpace (X r)]
    (S : HilbertScale X) {ε₀ ρ : ℝ} (_hε₀ : 0 < ε₀) (hρ : 0 < ρ)
    (Φ : ℝ → X ρ → ℝ → X 0) (ω₀ : ℝ → ℝ) (ν₁ ν₂ μ₁ μ₂ : ℝ → X ρ)
    (h_triv : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω, Φ ε 0 ω = 0)
    (hd1 : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X ρ) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φ ε χ ω) φ)
    (hd2 : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ (φ : X ρ) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ fderiv ℝ (fun ζ ↦ Φ ε ζ ω) χ) φ)
    (hc2 : ∀ ε, 0 < ε → ε < ε₀ → Continuous (fun p : X ρ × ℝ ↦ quantHessian Φ ε p.1 p.2))
    (hdω : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ω : ℝ, DifferentiableAt ℝ (fun ω' ↦ quantLinOp Φ ε ω') ω)
    (hcω : ∀ ε, 0 < ε → ε < ε₀ → Continuous (fun ω : ℝ ↦ quantLinDeriv Φ ε ω))
    (hker : ∀ ε, 0 < ε → ε < ε₀ →
      LinearMap.ker (quantLinOp Φ ε (ω₀ ε)).toLinearMap =
        Submodule.span ℝ ({ν₁ ε, ν₂ ε} : Set (X ρ)))
    (hcoker : ∀ ε, 0 < ε → ε < ε₀ →
      LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp Φ ε (ω₀ ε))).toLinearMap =
        Submodule.span ℝ ({S.incl hρ.le (μ₁ ε), S.incl hρ.le (μ₂ ε)} : Set (X 0)))
    (hν₁_norm : ∀ ε, 0 < ε → ε < ε₀ → ‖S.incl hρ.le (ν₁ ε)‖ = 1)
    (hμ₁_norm : ∀ ε, 0 < ε → ε < ε₀ → ‖S.incl hρ.le (μ₁ ε)‖ = 1)
    (hμ_ortho : ∀ ε, 0 < ε → ε < ε₀ →
      inner ℝ (S.incl hρ.le (μ₁ ε)) (S.incl hρ.le (μ₂ ε)) = 0)
    (hμ₂_norm : ∀ ε, 0 < ε → ε < ε₀ → μ₂ ε = 0 ∨ ‖S.incl hρ.le (μ₂ ε)‖ = 1)
    {b₀ M_ν δ_tr C_coerc K_A K_ALip K_B K_BLip : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hδ_tr : 0 < δ_tr) (hC_coerc : 0 < C_coerc)
    (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B) (hKBLip : 0 ≤ K_BLip)
    (hν₁_bound : ∀ ε, 0 < ε → ε < ε₀ → ‖ν₁ ε‖ ≤ M_ν)
    (h_transv : ∀ ε, 0 < ε → ε < ε₀ →
      δ_tr ≤ |inner ℝ (quantLinDeriv Φ ε (ω₀ ε) (ν₁ ε)) (S.incl hρ.le (μ₁ ε))|)
    (hcoerc : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ψ ∈ quantXInfty (S.incl hρ.le) (S.incl hρ.le (ν₁ ε)) (S.incl hρ.le (ν₂ ε)),
        ‖ψ‖ ≤ C_coerc * ‖quantLinOp Φ ε (ω₀ ε) ψ‖)
    (hA0 : ∀ ε, 0 < ε → ε < ε₀ → ‖quantLinDeriv Φ ε (ω₀ ε)‖ ≤ K_A)
    (hALip : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀ ε| < b₀ → |ω₂ - ω₀ ε| < b₀ →
      ‖quantLinDeriv Φ ε ω₁ - quantLinDeriv Φ ε ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X ρ) (ω : ℝ), ‖φ‖ + |ω - ω₀ ε| < b₀ →
      ‖quantHessian Φ ε φ ω‖ ≤ K_B)
    (hBLip : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ₁ φ₂ : X ρ) (ω₁ ω₂ : ℝ),
      ‖φ₁‖ + |ω₁ - ω₀ ε| < b₀ → ‖φ₂‖ + |ω₂ - ω₀ ε| < b₀ →
      ‖quantHessian Φ ε φ₁ ω₁ - quantHessian Φ ε φ₂ ω₂‖ ≤
        K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (h_sym : ∀ ε, 0 < ε → ε < ε₀ → μ₂ ε ≠ 0 →
      ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
        (iW : X ρ →L[ℝ] W) (jW : W →L[ℝ] X 0) (T : W →ₗ[ℝ] X 0),
        jW.comp iW = S.incl hρ.le ∧ Function.Injective jW ∧
        (∀ (φ : X ρ) (ω : ℝ), inner ℝ (Φ ε φ ω) (T (iW φ)) = 0) ∧
        (∀ φ : X ρ,
          inner ℝ (T (iW φ)) (S.incl hρ.le (μ₁ ε)) =
            -inner ℝ (S.incl hρ.le φ) (T (iW (μ₁ ε))) ∧
          inner ℝ (T (iW φ)) (S.incl hρ.le (μ₂ ε)) =
            -inner ℝ (S.incl hρ.le φ) (T (iW (μ₂ ε)))) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ τ : ℝ, τ ≠ 0 ∧
          T (iW (ν₁ ε)) = (σ * τ) • S.incl hρ.le (μ₂ ε) ∧
          T (iW (μ₁ ε)) = (σ * τ) • S.incl hρ.le (μ₂ ε) ∧
          T (iW (μ₂ ε)) = -(σ * τ) • S.incl hρ.le (μ₁ ε)) :
    ∃ a_star > 0, ∃ r₁ > 0, ∃ C₁ > 0, ∃ L₁ > 0,
      ∃ ψ : ℝ → ℝ → X ρ, ∃ ξ : ℝ → ℝ → ℝ,
        r₁ ≤ b₀ / 4 ∧
        ∀ ε, 0 < ε → ε < ε₀ →
          ψ ε 0 = 0 ∧ ξ ε 0 = 0 ∧
          (∀ a : ℝ, |a| ≤ a_star →
            Φ ε (a • (ν₁ ε + ψ ε a)) (ω₀ ε + ξ ε a) = 0 ∧
            ψ ε a ∈ quantXInfty (S.incl hρ.le) (S.incl hρ.le (ν₁ ε)) (S.incl hρ.le (ν₂ ε)) ∧
            ‖ψ ε a‖ ≤ r₁ ∧ |ξ ε a| ≤ r₁ ∧
            ‖ψ ε a‖ + |ξ ε a| ≤ C₁ * |a|) ∧
          (∀ a a' : ℝ, |a| ≤ a_star → |a'| ≤ a_star →
            ‖ψ ε a - ψ ε a'‖ + |ξ ε a - ξ ε a'| ≤ L₁ * |a - a'|) ∧
          (∀ (a : ℝ) (ψ' : X ρ) (ξ' : ℝ), |a| ≤ a_star → a ≠ 0 →
            ψ' ∈ quantXInfty (S.incl hρ.le) (S.incl hρ.le (ν₁ ε)) (S.incl hρ.le (ν₂ ε)) →
            ‖ψ'‖ ≤ r₁ → |ξ'| ≤ r₁ →
            Φ ε (a • (ν₁ ε + ψ')) (ω₀ ε + ξ') = 0 →
            ψ' = ψ ε a ∧ ξ' = ξ ε a) := by
  classical
  let ι : X ρ →L[ℝ] X 0 := S.incl hρ.le
  let X_sub : ℝ → Type u := fun ε ↦ quantXInfty ι (ι (ν₁ ε)) (ι (ν₂ ε))
  let mkLinv : (ε : ℝ) → 0 < ε → ε < ε₀ →
      quantYInfty (ι (μ₁ ε)) (ι (μ₂ ε)) →L[ℝ] X_sub ε :=
    fun ε hε0 hε1 ↦ quantLinInv ι (quantLinOp Φ ε (ω₀ ε)) hC_coerc (hν₁_norm ε hε0 hε1)
      (hker ε hε0 hε1) (hcoker ε hε0 hε1) (hcoerc ε hε0 hε1)
  let mkProjY : (ε : ℝ) → 0 < ε → ε < ε₀ →
      X 0 →L[ℝ] quantYInfty (ι (μ₁ ε)) (ι (μ₂ ε)) :=
    fun ε hε0 hε1 ↦ quantProjYCompl (hμ₁_norm ε hε0 hε1) (hμ_ortho ε hε0 hε1)
      ((hμ₂_norm ε hε0 hε1).imp (fun h ↦ by simp [h]) id)
  let id0 := ContinuousLinearMap.id ℝ (X 0)
  let Psi : (ε : ℝ) → 0 < ε → ε < ε₀ → X_sub ε → ℝ → ℝ → X_sub ε :=
    fun ε hε0 hε1 ψ ξ a ↦ quantMapPsi ι id0 (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1)
      (quantLinDeriv Φ ε) (quantHessian Φ ε) (ω₀ ε)
      (inner ℝ (quantLinDeriv Φ ε (ω₀ ε) (ν₁ ε)) (ι (μ₁ ε))) (ν₁ ε) ψ ξ a
  let Xi : (ε : ℝ) → 0 < ε → ε < ε₀ → X_sub ε → ℝ → ℝ → ℝ :=
    fun ε hε0 hε1 ψ ξ a ↦ quantMapXi ι id0 (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1)
      (quantLinDeriv Φ ε) (quantHessian Φ ε) (ω₀ ε)
      (inner ℝ (quantLinDeriv Φ ε (ω₀ ε) (ν₁ ε)) (ι (μ₁ ε))) (ν₁ ε) ψ ξ a
  have hLinv_n := fun ε hε0 hε1 ↦ norm_quantLinInv_le ι (quantLinOp Φ ε (ω₀ ε)) hC_coerc
    (hν₁_norm ε hε0 hε1) (hker ε hε0 hε1) (hcoker ε hε0 hε1) (hcoerc ε hε0 hε1)
  have hproj_n : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀) (η : X 0), ‖mkProjY ε hε0 hε1 η‖ ≤ 1 * ‖η‖ :=
    fun _ _ _ η ↦ (norm_quantProjYCompl_apply_le _ _ _ η).trans_eq (one_mul _).symm
  obtain ⟨a_star, ha_star, r₁, hr₁, C₁, hC₁, L₁, hL₁, ψ_sub, ξ, hr₁_le, hbranch⟩ :=
    prod_contraction_solve (fun ε ↦ completeSpace_quantXInfty ι (ι (ν₁ ε)) (ι (ν₂ ε)))
      hb₀ hMν (by positivity) (by positivity) (by positivity) (by positivity) Psi Xi
      (fun ε hε0 hε1 ψ ξ a hψ hξ ha ↦
        norm_quantMapPsi_le ι id0 (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1) (quantLinDeriv Φ ε)
          (quantHessian Φ ε) hb₀ hMν hKA hKALip hKB hC_coerc.le zero_le_one zero_le_one hδ_tr
          (hν₁_bound ε hε0 hε1) (hA0 ε hε0 hε1) (hALip ε hε0 hε1) (hB ε hε0 hε1)
          (hLinv_n ε hε0 hε1) (hproj_n ε hε0 hε1) ContinuousLinearMap.norm_id_le
          (h_transv ε hε0 hε1) (hμ₁_norm ε hε0 hε1).le hψ hξ ha)
      (fun ε hε0 hε1 ψ ψ' ξ ξ' a hψ hψ' hξ hξ' ha ↦
        norm_quantMapPsi_sub_le ι id0 (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1) (quantLinDeriv Φ ε)
          (quantHessian Φ ε) hb₀ hMν hKA hKALip hKB hKBLip hC_coerc.le zero_le_one zero_le_one
          hδ_tr (hν₁_bound ε hε0 hε1) (hA0 ε hε0 hε1) (hALip ε hε0 hε1) (hB ε hε0 hε1)
          (hBLip ε hε0 hε1) (hLinv_n ε hε0 hε1) (hproj_n ε hε0 hε1)
          ContinuousLinearMap.norm_id_le (h_transv ε hε0 hε1) (hμ₁_norm ε hε0 hε1).le
          hψ hψ' hξ hξ' ha)
      (fun ε hε0 hε1 ψ ξ a a' hψ hξ ha ha' ↦
        norm_quantMapPsi_sub_param_le ι id0 (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1)
          (quantLinDeriv Φ ε) (quantHessian Φ ε) hb₀ hMν hKA hKB hKBLip hC_coerc.le zero_le_one
          zero_le_one hδ_tr (hν₁_bound ε hε0 hε1) (hA0 ε hε0 hε1) (hB ε hε0 hε1)
          (hBLip ε hε0 hε1) (hLinv_n ε hε0 hε1) (hproj_n ε hε0 hε1)
          ContinuousLinearMap.norm_id_le (h_transv ε hε0 hε1) (hμ₁_norm ε hε0 hε1).le
          hψ hξ ha ha')
      (fun ε hε0 hε1 ψ ξ a hψ hξ ha hPsi ↦
        abs_quantMapXi_le ι id0 (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1) (quantLinDeriv Φ ε)
          (quantHessian Φ ε) hb₀ hMν hKA hKALip hKB hC_coerc.le zero_le_one zero_le_one hδ_tr
          (hν₁_bound ε hε0 hε1) (hA0 ε hε0 hε1) (hALip ε hε0 hε1) (hB ε hε0 hε1)
          (hLinv_n ε hε0 hε1) (hproj_n ε hε0 hε1) ContinuousLinearMap.norm_id_le
          (h_transv ε hε0 hε1) (hμ₁_norm ε hε0 hε1).le hψ hξ ha hPsi)
      (fun ε hε0 hε1 ψ ψ' ξ ξ' a hψ hψ' hξ hξ' ha hPsi hPsi' ↦
        abs_quantMapXi_sub_le ι id0 (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1) (quantLinDeriv Φ ε)
          (quantHessian Φ ε) hb₀ hMν hKA hKALip hKB hKBLip hC_coerc.le zero_le_one zero_le_one
          hδ_tr (hν₁_bound ε hε0 hε1) (hA0 ε hε0 hε1) (hALip ε hε0 hε1) (hB ε hε0 hε1)
          (hBLip ε hε0 hε1) (hLinv_n ε hε0 hε1) (hproj_n ε hε0 hε1)
          ContinuousLinearMap.norm_id_le (h_transv ε hε0 hε1) (hμ₁_norm ε hε0 hε1).le
          hψ hψ' hξ hξ' ha hPsi hPsi')
      (fun ε hε0 hε1 ψ ξ a a' hψ hξ ha ha' hPsi hPsi' ↦
        abs_quantMapXi_sub_param_le ι id0 (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1)
          (quantLinDeriv Φ ε) (quantHessian Φ ε) hb₀ hMν hKA hKALip hKB hKBLip hC_coerc.le
          zero_le_one zero_le_one hδ_tr (hν₁_bound ε hε0 hε1) (hA0 ε hε0 hε1)
          (hALip ε hε0 hε1) (hB ε hε0 hε1) (hBLip ε hε0 hε1) (hLinv_n ε hε0 hε1)
          (hproj_n ε hε0 hε1) ContinuousLinearMap.norm_id_le (h_transv ε hε0 hε1)
          (hμ₁_norm ε hε0 hε1).le hψ hξ ha ha' hPsi hPsi')
  refine ⟨a_star, ha_star, r₁, hr₁, C₁, hC₁, L₁, hL₁, fun ε a ↦ (ψ_sub ε a).1, ξ, hr₁_le,
    fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨hψ0, hξ0, hsol, hlip, huniq⟩ := hbranch ε hε0 hε1
  have h_denom_ne : inner ℝ (quantLinDeriv Φ ε (ω₀ ε) (ν₁ ε)) (ι (μ₁ ε)) ≠ 0 := fun h0 ↦ by
    have := h_transv ε hε0 hε1; rw [h0, abs_zero] at this; linarith only [hδ_tr, this]
  refine ⟨congrArg Subtype.val hψ0, hξ0, fun a ha ↦ ?_, fun a a' ha ha' ↦ hlip a a' ha ha',
    fun a ψ' ξ' ha ha_ne hψ'_mem hψ' hξ' hΦ' ↦ ?_⟩
  · obtain ⟨hψ_fix, hξ_fix, h1, h2, h3⟩ := hsol a ha
    have hsolve := quant_fixedPoint_solves_Phib ι Φ ε (ω₀ ε) (h_triv ε hε0 hε1)
      (hd1 ε hε0 hε1) (hd2 ε hε0 hε1) (hc2 ε hε0 hε1) (hdω ε hε0 hε1) (hcω ε hε0 hε1)
      (hker ε hε0 hε1) (hcoker ε hε0 hε1) (hν₁_norm ε hε0 hε1) (hμ₁_norm ε hε0 hε1)
      (hμ_ortho ε hε0 hε1) (hμ₂_norm ε hε0 hε1) h_denom_ne
      (apply_quantLinInv ι (quantLinOp Φ ε (ω₀ ε)) hC_coerc (hν₁_norm ε hε0 hε1)
        (hker ε hε0 hε1) (hcoker ε hε0 hε1) (hcoerc ε hε0 hε1))
      (h_sym ε hε0 hε1) hψ_fix hξ_fix
    exact ⟨hsolve, (ψ_sub ε a).2, h1, h2, h3⟩
  · let p' : X_sub ε := ⟨ψ', hψ'_mem⟩
    have hν₁_ker : quantLinOp Φ ε (ω₀ ε) (ν₁ ε) = 0 :=
      show ν₁ ε ∈ LinearMap.ker (quantLinOp Φ ε (ω₀ ε)).toLinearMap from
        (hker ε hε0 hε1).symm ▸ Submodule.subset_span (Set.mem_insert _ _)
    have htaylor := taylor_expansion_Phib Φ ε (ω₀ ε) (ν₁ ε) ψ' ξ' a (h_triv ε hε0 hε1)
      (hd1 ε hε0 hε1) (hd2 ε hε0 hε1) (hc2 ε hε0 hε1) (hdω ε hε0 hε1) (hcω ε hε0 hε1) hν₁_ker
    rw [hΦ'] at htaylor
    set L := quantLinOp Φ ε (ω₀ ε); set A := quantLinDeriv Φ ε
    set denom := inner ℝ (A (ω₀ ε) (ν₁ ε)) (ι (μ₁ ε))
    set r := quantRemainderR A (quantHessian Φ ε) (ω₀ ε) (ν₁ ε) ψ' ξ' a
    have hL_eq : L ψ' = r - ξ' • A (ω₀ ε) (ν₁ ε) := by
      have h0 : a • (L ψ' + ξ' • A (ω₀ ε) (ν₁ ε) - r) = 0 := by
        simpa only [smul_sub, smul_add, smul_smul] using htaylor.symm
      exact eq_sub_iff_add_eq.2 (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left ha_ne))
    have hLψ_μ (μ₀ : X 0) (hμ : μ₀ ∈ LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap) :
        inner ℝ (L ψ') μ₀ = 0 := by
      have hμ' : ContinuousLinearMap.adjoint L μ₀ = 0 := hμ
      rw [← ContinuousLinearMap.adjoint_inner_right, hμ', inner_zero_right]
    have hLψ_μ1 := hLψ_μ (ι (μ₁ ε)) ((hcoker ε hε0 hε1).symm ▸
      Submodule.subset_span (Set.mem_insert _ _))
    have hLψ_μ2 := hLψ_μ (ι (μ₂ ε)) ((hcoker ε hε0 hε1).symm ▸
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hξ'_eq : ξ' = quantLinearProjP id0 denom (ι (μ₁ ε)) r := by
      have h1 : inner ℝ (L ψ') (ι (μ₁ ε)) = inner ℝ r (ι (μ₁ ε)) - ξ' * denom := by
        rw [hL_eq, inner_sub_left, real_inner_smul_left]
      rw [hLψ_μ1] at h1; rw [quantLinearProjP_apply, ContinuousLinearMap.id_apply]
      exact (eq_div_iff h_denom_ne).2 (by linarith only [h1])
    have hL_mem : L ψ' ∈ quantYInfty (ι (μ₁ ε)) (ι (μ₂ ε)) :=
      (mem_quantYInfty _ _ _).2 ⟨hLψ_μ1, hLψ_μ2⟩
    have hproj_eq : mkProjY ε hε0 hε1 (r - quantLinearProjP id0 denom (ι (μ₁ ε)) r •
        A (ω₀ ε) (ν₁ ε)) = ⟨L ψ', hL_mem⟩ := Subtype.ext <| by
      rw [coe_quantProjYCompl_apply, ← hξ'_eq, ← hL_eq]
      change L ψ' - quantProjPi (ι (μ₁ ε)) (ι (μ₂ ε)) (L ψ') = L ψ'
      simp [quantProjPi_apply, hLψ_μ1, hLψ_μ2]
    have hψ'_fix : p' = Psi ε hε0 hε1 p' ξ' a := by
      dsimp only [Psi]; rw [quantMapPsi_def]
      change p' = mkLinv ε hε0 hε1 (mkProjY ε hε0 hε1 (r - quantLinearProjP id0 denom (ι (μ₁ ε))
        r • A (ω₀ ε) (ν₁ ε)))
      rw [hproj_eq]
      exact (quantLinInv_apply_quantLinOp ι L hC_coerc (hν₁_norm ε hε0 hε1)
        (hker ε hε0 hε1) (hcoker ε hε0 hε1) (hcoerc ε hε0 hε1) p' ⟨L ψ', hL_mem⟩ rfl).symm
    have hξ'_fix : ξ' = Xi ε hε0 hε1 p' ξ' a := by
      dsimp only [Xi]; rw [quantMapXi_def]
      change ξ' = quantLinearProjP id0 denom (ι (μ₁ ε))
        (quantRemainderR A (quantHessian Φ ε) (ω₀ ε) (ν₁ ε) (Psi ε hε0 hε1 p' ξ' a).1 ξ' a)
      rw [← hψ'_fix]; exact hξ'_eq
    obtain ⟨hpeq, hxeq⟩ := huniq a p' ξ' ha hψ' hξ' hψ'_fix hξ'_fix
    exact ⟨congrArg Subtype.val hpeq, hxeq⟩

end BaseBifurcation

/-! ### Finite-regularity level-`n` bifurcation theorem -/

section ScaleBifurcation

universe u

private theorem quantLinOp_coh {E₀ E_n F₀ F_n : Type u} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [NormedAddCommGroup E_n] [NormedSpace ℝ E_n] [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] [NormedAddCommGroup F_n] [NormedSpace ℝ F_n]
    (ι_E : E_n →L[ℝ] E₀) (ι_cod : F_n →L[ℝ] F₀) (Φ₀ : ℝ → E₀ → ℝ → F₀)
    (Φn : ℝ → E_n → ℝ → F_n) {ε : ℝ}
    (hcoh : ∀ (φ : E_n) (ω : ℝ), ι_cod (Φn ε φ ω) = Φ₀ ε (ι_E φ) ω)
    (hd1n : ∀ ω : ℝ, DifferentiableAt ℝ (fun χ ↦ Φn ε χ ω) 0)
    (hd10 : ∀ ω : ℝ, DifferentiableAt ℝ (fun χ ↦ Φ₀ ε χ ω) 0) (ω : ℝ) (u : E_n) :
    ι_cod (quantLinOp Φn ε ω u) = quantLinOp Φ₀ ε ω (ι_E u) := by
  have hL : HasFDerivAt (fun φ ↦ ι_cod (Φn ε φ ω)) (ι_cod.comp (quantLinOp Φn ε ω)) 0 := by
    rw [quantLinOp_def]; exact ι_cod.hasFDerivAt.comp 0 (hd1n ω).hasFDerivAt
  have hR : HasFDerivAt (fun φ ↦ Φ₀ ε (ι_E φ) ω) ((quantLinOp Φ₀ ε ω).comp ι_E) 0 := by
    have h0 := (hd10 ω).hasFDerivAt; rw [← quantLinOp_def, ← map_zero ι_E] at h0
    exact h0.comp 0 ι_E.hasFDerivAt
  rw [show (fun φ ↦ ι_cod (Φn ε φ ω)) = fun φ ↦ Φ₀ ε (ι_E φ) ω from funext (hcoh · ω)] at hL
  exact congrArg (fun T : E_n →L[ℝ] F₀ ↦ T u) (hL.unique hR)

private def quantProjPiScale {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀)
    (μ₁₀ μ₂₀ : F₀) (μ₁_cod μ₂_cod : F) : F →L[ℝ] F :=
  ((InnerProductSpace.toDualMap ℝ F₀ μ₁₀).comp ι_cod).smulRight μ₁_cod +
    ((InnerProductSpace.toDualMap ℝ F₀ μ₂₀).comp ι_cod).smulRight μ₂_cod

private lemma quantProjPiScale_apply {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀)
    (μ₁₀ μ₂₀ : F₀) (μ₁_cod μ₂_cod η : F) :
    quantProjPiScale ι_cod μ₁₀ μ₂₀ μ₁_cod μ₂_cod η =
      inner ℝ (ι_cod η) μ₁₀ • μ₁_cod + inner ℝ (ι_cod η) μ₂₀ • μ₂_cod := by
  simp [quantProjPiScale, real_inner_comm]

private lemma ι_cod_quantProjPiScale {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀)
    {μ₁₀ μ₂₀ : F₀} {μ₁_cod μ₂_cod : F} (h₁ : ι_cod μ₁_cod = μ₁₀) (h₂ : ι_cod μ₂_cod = μ₂₀)
    (η : F) :
    ι_cod (quantProjPiScale ι_cod μ₁₀ μ₂₀ μ₁_cod μ₂_cod η) = quantProjPi μ₁₀ μ₂₀ (ι_cod η) := by
  rw [quantProjPiScale_apply, map_add, map_smul, map_smul, h₁, h₂, quantProjPi_apply]

private lemma sub_quantProjPiScale_mem {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀)
    {μ₁₀ μ₂₀ : F₀} {μ₁_cod μ₂_cod : F} (h₁ : ι_cod μ₁_cod = μ₁₀) (h₂ : ι_cod μ₂_cod = μ₂₀)
    (hμ₁ : ‖μ₁₀‖ = 1) (hortho : inner ℝ μ₁₀ μ₂₀ = 0) (hμ₂ : μ₂₀ = 0 ∨ ‖μ₂₀‖ = 1) (η : F) :
    η - quantProjPiScale ι_cod μ₁₀ μ₂₀ μ₁_cod μ₂_cod η ∈ quantXInfty ι_cod μ₁₀ μ₂₀ := by
  rw [mem_quantXInfty]
  have hm := (mem_quantYInfty μ₁₀ μ₂₀ _).1
    (sub_quantProjPi_mem_quantYInfty hμ₁ hortho hμ₂ (ι_cod η))
  rwa [map_sub, ι_cod_quantProjPiScale ι_cod h₁ h₂ η]

private def quantProjYComplScale {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀)
    {μ₁₀ μ₂₀ : F₀} {μ₁_cod μ₂_cod : F} (h₁ : ι_cod μ₁_cod = μ₁₀) (h₂ : ι_cod μ₂_cod = μ₂₀)
    (hμ₁ : ‖μ₁₀‖ = 1) (hortho : inner ℝ μ₁₀ μ₂₀ = 0) (hμ₂ : μ₂₀ = 0 ∨ ‖μ₂₀‖ = 1) :
    F →L[ℝ] quantXInfty ι_cod μ₁₀ μ₂₀ :=
  (ContinuousLinearMap.id ℝ F - quantProjPiScale ι_cod μ₁₀ μ₂₀ μ₁_cod μ₂_cod).codRestrict
    (quantXInfty ι_cod μ₁₀ μ₂₀) (sub_quantProjPiScale_mem ι_cod h₁ h₂ hμ₁ hortho hμ₂)

private lemma coe_quantProjYComplScale_apply {F F₀ : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀)
    {μ₁₀ μ₂₀ : F₀} {μ₁_cod μ₂_cod : F} (h₁ : ι_cod μ₁_cod = μ₁₀) (h₂ : ι_cod μ₂_cod = μ₂₀)
    (hμ₁ : ‖μ₁₀‖ = 1) (hortho : inner ℝ μ₁₀ μ₂₀ = 0) (hμ₂ : μ₂₀ = 0 ∨ ‖μ₂₀‖ = 1) (η : F) :
    (quantProjYComplScale ι_cod h₁ h₂ hμ₁ hortho hμ₂ η : F) =
      η - quantProjPiScale ι_cod μ₁₀ μ₂₀ μ₁_cod μ₂_cod η := rfl

private theorem norm_quantProjYComplScale_le {F F₀ : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀)
    {μ₁₀ μ₂₀ : F₀} {μ₁_cod μ₂_cod : F} (h₁ : ι_cod μ₁_cod = μ₁₀) (h₂ : ι_cod μ₂_cod = μ₂₀)
    (hμ₁ : ‖μ₁₀‖ = 1) (hortho : inner ℝ μ₁₀ μ₂₀ = 0) (hμ₂ : μ₂₀ = 0 ∨ ‖μ₂₀‖ = 1)
    {M_μ : ℝ} (hM₁ : ‖μ₁_cod‖ ≤ M_μ) (hM₂ : ‖μ₂_cod‖ ≤ M_μ) (η : F) :
    ‖quantProjYComplScale ι_cod h₁ h₂ hμ₁ hortho hμ₂ η‖ ≤ (1 + 2 * ‖ι_cod‖ * M_μ) * ‖η‖ := by
  change ‖(quantProjYComplScale ι_cod h₁ h₂ hμ₁ hortho hμ₂ η : F)‖ ≤ _
  rw [coe_quantProjYComplScale_apply, quantProjPiScale_apply]
  have hM_nn : 0 ≤ M_μ := (norm_nonneg μ₁_cod).trans hM₁
  have hμ₂_le : ‖μ₂₀‖ ≤ 1 := hμ₂.elim (fun h ↦ by simp [h]) le_of_eq
  have hb (μ₀ : F₀) (μc : F) (hμ₀ : ‖μ₀‖ ≤ 1) (hMc : ‖μc‖ ≤ M_μ) :
      ‖inner ℝ (ι_cod η) μ₀ • μc‖ ≤ ‖ι_cod‖ * M_μ * ‖η‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |inner ℝ (ι_cod η) μ₀| * ‖μc‖
        ≤ (‖ι_cod η‖ * ‖μ₀‖) * M_μ :=
          mul_le_mul (abs_real_inner_le_norm _ _) hMc (norm_nonneg _) (by positivity)
      _ ≤ (‖ι_cod‖ * ‖η‖ * 1) * M_μ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖ι_cod‖ * M_μ * ‖η‖ := by ring
  calc ‖η - (inner ℝ (ι_cod η) μ₁₀ • μ₁_cod + inner ℝ (ι_cod η) μ₂₀ • μ₂_cod)‖
      ≤ ‖η‖ + (‖inner ℝ (ι_cod η) μ₁₀ • μ₁_cod‖ + ‖inner ℝ (ι_cod η) μ₂₀ • μ₂_cod‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖η‖ + (‖ι_cod‖ * M_μ * ‖η‖ + ‖ι_cod‖ * M_μ * ‖η‖) := by
        linarith only [hb μ₁₀ μ₁_cod hμ₁.le hM₁, hb μ₂₀ μ₂_cod hμ₂_le hM₂]
    _ = (1 + 2 * ‖ι_cod‖ * M_μ) * ‖η‖ := by ring

private theorem exists_quantLinEquiv_scale {E₀ E_n F₀ F_n : Type u} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup E_n] [NormedSpace ℝ E_n]
    [CompleteSpace E_n] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [CompleteSpace F₀]
    [NormedAddCommGroup F_n] [NormedSpace ℝ F_n]
    (ι_E : E_n →L[ℝ] E₀) (ι_F : E₀ →L[ℝ] F₀) (ι_cod : F_n →L[ℝ] F₀) (ι_dom : E_n →L[ℝ] F₀)
    (h_dom : ∀ ψ : E_n, ι_dom ψ = ι_F (ι_E ψ)) (h_cod_inj : Function.Injective ι_cod)
    (L_n : E_n →L[ℝ] F_n) (L_0 : E₀ →L[ℝ] F₀) (hL_coh : ∀ ψ : E_n, ι_cod (L_n ψ) = L_0 (ι_E ψ))
    {ν₁_0 ν₂_0 : E₀} {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀} (hν₁_eq : ι_F ν₁_0 = ν₁₀) (hν₂_eq : ι_F ν₂_0 = ν₂₀)
    {C_0 C_n : ℝ} (hC_0 : 0 < C_0) (_hC_n : 0 < C_n) (hν₁ : ‖ν₁₀‖ = 1)
    (hker_0 : LinearMap.ker L_0.toLinearMap = Submodule.span ℝ ({ν₁_0, ν₂_0} : Set E₀))
    (hcoker_0 : LinearMap.ker (ContinuousLinearMap.adjoint L_0).toLinearMap =
      Submodule.span ℝ ({μ₁₀, μ₂₀} : Set F₀))
    (hcoerc_0 : ∀ ψ ∈ quantXInfty ι_F ν₁₀ ν₂₀, ‖ψ‖ ≤ C_0 * ‖L_0 ψ‖)
    (h_boot : ∀ (φ : E₀) (η : F_n), L_0 φ = ι_cod η → ∃ φ_n : E_n, ι_E φ_n = φ)
    (hcoerc_n : ∀ ψ ∈ quantXInfty ι_dom ν₁₀ ν₂₀, ‖ψ‖ ≤ C_n * ‖L_n ψ‖) :
    ∃ e : quantXInfty ι_dom ν₁₀ ν₂₀ ≃L[ℝ] quantXInfty ι_cod μ₁₀ μ₂₀,
      (∀ ψ : quantXInfty ι_dom ν₁₀ ν₂₀, (e ψ : F_n) = L_n ψ.1) ∧
      (∀ η : quantXInfty ι_cod μ₁₀ μ₂₀, ‖(e.symm η : E_n)‖ ≤ C_n * ‖(η : F_n)‖) := by
  let Xinf := quantXInfty ι_dom ν₁₀ ν₂₀; let Yinf := quantXInfty ι_cod μ₁₀ μ₂₀
  have : CompleteSpace Xinf := completeSpace_quantXInfty ι_dom ν₁₀ ν₂₀
  have hrange : ∀ ψ : Xinf, L_n ψ.1 ∈ Yinf := fun ψ ↦ by
    rw [mem_quantXInfty, hL_coh ψ.1]
    have hker1 : ContinuousLinearMap.adjoint L_0 μ₁₀ = 0 :=
      show μ₁₀ ∈ LinearMap.ker (ContinuousLinearMap.adjoint L_0).toLinearMap from
        hcoker_0.symm ▸ Submodule.subset_span (Set.mem_insert _ _)
    have hker2 : ContinuousLinearMap.adjoint L_0 μ₂₀ = 0 :=
      show μ₂₀ ∈ LinearMap.ker (ContinuousLinearMap.adjoint L_0).toLinearMap from
        hcoker_0.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ⟨by rw [← ContinuousLinearMap.adjoint_inner_right, hker1, inner_zero_right],
      by rw [← ContinuousLinearMap.adjoint_inner_right, hker2, inner_zero_right]⟩
  let Lcod : Xinf →L[ℝ] Yinf := (L_n.comp Xinf.subtypeL).codRestrict Yinf hrange
  have hinj : Function.Injective Lcod := fun ψ₁ ψ₂ h ↦ by
    have hsub : L_n (ψ₁.1 - ψ₂.1) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h)
    have h0 : ‖ψ₁.1 - ψ₂.1‖ ≤ 0 := by simpa [hsub] using hcoerc_n (ψ₁.1 - ψ₂.1) (sub_mem ψ₁.2 ψ₂.2)
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))))
  have hsurj : Function.Surjective Lcod := fun η ↦ by
    obtain ⟨e₀, he₀, _⟩ := exists_quantLinEquiv ι_F L_0 hC_0 (by rwa [hν₁_eq]) hker_0 hcoker_0
      (by simpa [hν₁_eq, hν₂_eq] using hcoerc_0)
    set ψ₀ := e₀.symm ⟨ι_cod η.1, (mem_quantYInfty _ _ _).2 ((mem_quantXInfty _ _ _ _).1 η.2)⟩
    have hL₀ : L_0 ψ₀.1 = ι_cod η.1 := by
      have := he₀ ψ₀; rw [e₀.apply_symm_apply] at this; exact this.symm
    obtain ⟨ψ_n, hψ_n⟩ := h_boot ψ₀.1 η.1 hL₀
    have hψ_n_mem : ψ_n ∈ Xinf := by
      have := (mem_quantXInfty _ _ _ _).1 ψ₀.2
      rwa [mem_quantXInfty, h_dom ψ_n, hψ_n, ← hν₁_eq, ← hν₂_eq]
    exact ⟨⟨ψ_n, hψ_n_mem⟩, Subtype.ext (h_cod_inj
      (by change ι_cod (L_n ψ_n) = ι_cod η.1; rw [hL_coh, hψ_n, hL₀]))⟩
  let linEquiv : Xinf ≃ₗ[ℝ] Yinf := LinearEquiv.ofBijective Lcod.toLinearMap ⟨hinj, hsurj⟩
  have hbound_inv : ∀ η : Yinf, ‖linEquiv.symm η‖ ≤ C_n * ‖η‖ := fun η ↦ by
    set ψ := linEquiv.symm η
    have hLψ : L_n ψ.1 = η.1 := congrArg Subtype.val (linEquiv.apply_symm_apply η)
    simpa [hLψ] using hcoerc_n ψ.1 ψ.2
  exact ⟨{ linEquiv with
    continuous_toFun := Lcod.continuous
    continuous_invFun := (linEquiv.symm.toLinearMap.mkContinuous C_n hbound_inv).continuous },
    fun _ ↦ rfl, hbound_inv⟩

private lemma abs_quantLinearProjP_scale_le {F F₀ : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_cod : F →L[ℝ] F₀) {denom : ℝ} {μ₁₀ : F₀} {N_cod δ_tr : ℝ}
    (hN_cod : ‖ι_cod‖ ≤ N_cod) (hδ_tr : 0 < δ_tr) (hdenom : δ_tr ≤ |denom|)
    (hμ₁ : ‖μ₁₀‖ ≤ 1) (η : F) :
    |quantLinearProjP ι_cod denom μ₁₀ η| ≤ (N_cod / δ_tr) * ‖η‖ := by
  have hι : ‖ι_cod η‖ ≤ N_cod * ‖η‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hN_cod (norm_nonneg _))
  have hN_nn : 0 ≤ N_cod := (norm_nonneg ι_cod).trans hN_cod
  rw [quantLinearProjP_apply, abs_div]
  calc |inner ℝ (ι_cod η) μ₁₀| / |denom|
      ≤ (‖ι_cod η‖ * ‖μ₁₀‖) / δ_tr :=
        div_le_div₀ (by positivity) (abs_real_inner_le_norm _ _) hδ_tr hdenom
    _ ≤ (N_cod * ‖η‖ * 1) / δ_tr := by gcongr
    _ = (N_cod / δ_tr) * ‖η‖ := by ring

private def quantMapPsiScale {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantXInfty ι_cod μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantXInfty ι_cod μ₁₀ μ₂₀)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) :
    quantXInfty ι_dom ν₁₀ ν₂₀ :=
  let r := quantRemainderR A B ω₀ ν ψ.1 ξ a
  Linv (projY (r - quantLinearProjP ι_cod denom μ₁₀ r • A ω₀ ν))

private def quantMapXiScale {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantXInfty ι_cod μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantXInfty ι_cod μ₁₀ μ₂₀)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) : ℝ :=
  quantLinearProjP ι_cod denom μ₁₀
    (quantRemainderR A B ω₀ ν (quantMapPsiScale ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a).1 ξ a)

private theorem quantMapScale_bounds {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantXInfty ι_cod μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantXInfty ι_cod μ₁₀ μ₂₀)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod)
    (hδ_tr : 0 < δ_tr) {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1) :
    let K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
    let C_R := K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2
    let C_sub := K_A + K_ALip * (M_ν + b₀ / 2) +
      K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) + 2 * K_B * (M_ν + b₀ / 4)
    let L_R := K_B * (M_ν + b₀ / 4) ^ 2 +
      (b₀ / (4 * (M_ν + b₀ + 1))) * K_BLip * (M_ν + b₀ / 4) ^ 3
    let K_Xi := (N_cod / δ_tr) * C_R * (1 + (b₀ / 4) * K_Psi * C_R)
    let K_Xi_sub := (N_cod / δ_tr) * C_sub * (1 + K_Psi * C_R * (b₀ / 4 + 2)) *
      (1 + K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))))
    let L_Xi := (N_cod / δ_tr) *
      (C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * (K_Psi * L_R) + L_R)
    let Psi := quantMapPsiScale ι_dom ι_cod Linv projY A B ω₀ denom ν
    let Xi := quantMapXiScale ι_dom ι_cod Linv projY A B ω₀ denom ν
    (∀ ψ ξ a, ‖ψ‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ψ ξ a‖ ≤ K_Psi * C_R * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|)) ∧
    (∀ ψ ψ' ξ ξ' a, ‖ψ‖ ≤ b₀ / 4 → ‖ψ'‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |ξ'| ≤ b₀ / 4 →
      |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ψ ξ a - Psi ψ' ξ' a‖ ≤
        K_Psi * C_sub * (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|)) ∧
    (∀ ψ ξ a a', ‖ψ‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1)) → ‖Psi ψ ξ a - Psi ψ ξ a'‖ ≤ K_Psi * L_R * |a - a'|) ∧
    (∀ ψ ξ a, ‖ψ‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      ‖Psi ψ ξ a‖ ≤ b₀ / 4 → |Xi ψ ξ a| ≤ K_Xi * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|)) ∧
    (∀ ψ ψ' ξ ξ' a, ‖ψ‖ ≤ b₀ / 4 → ‖ψ'‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |ξ'| ≤ b₀ / 4 →
      |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) → ‖Psi ψ ξ a‖ ≤ b₀ / 4 → ‖Psi ψ' ξ' a‖ ≤ b₀ / 4 →
      |Xi ψ ξ a - Xi ψ' ξ' a| ≤
        K_Xi_sub * (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|)) ∧
    (∀ ψ ξ a a', ‖ψ‖ ≤ b₀ / 4 → |ξ| ≤ b₀ / 4 → |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)) →
      |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1)) → ‖Psi ψ ξ a‖ ≤ b₀ / 4 → ‖Psi ψ ξ a'‖ ≤ b₀ / 4 →
      |Xi ψ ξ a - Xi ψ ξ a'| ≤ L_Xi * |a - a'|) := by
  intro K_Psi C_R C_sub L_R K_Xi K_Xi_sub L_Xi Psi Xi
  have hP (r : F) : |quantLinearProjP ι_cod denom μ₁₀ r| ≤ (N_cod / δ_tr) * ‖r‖ :=
    abs_quantLinearProjP_scale_le ι_cod hι_cod hδ_tr hdenom hμ₁ r
  have hAν : ‖A ω₀ ν‖ ≤ K_A * M_ν :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA0 hν (norm_nonneg _) hKA)
  have hLin (r : F) :
      ‖Linv (projY (r - quantLinearProjP ι_cod denom μ₁₀ r • A ω₀ ν))‖ ≤ K_Psi * ‖r‖ := by
    have h1 : ‖r - quantLinearProjP ι_cod denom μ₁₀ r • A ω₀ ν‖ ≤
        (1 + (N_cod / δ_tr) * (K_A * M_ν)) * ‖r‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      linarith only [mul_le_mul (hP r) hAν (norm_nonneg _) (by positivity)]
    exact ((hLinv _).trans (mul_le_mul_of_nonneg_left (hprojY _) hC_coerc)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC_proj) hC_coerc).trans_eq
        (by dsimp [K_Psi]; ring))
  have hdiff (ψ ψ' : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ ξ' a a' : ℝ) :
      Psi ψ ξ a - Psi ψ' ξ' a' =
        Linv (projY ((quantRemainderR A B ω₀ ν ψ.1 ξ a - quantRemainderR A B ω₀ ν ψ'.1 ξ' a') -
          quantLinearProjP ι_cod denom μ₁₀
            (quantRemainderR A B ω₀ ν ψ.1 ξ a - quantRemainderR A B ω₀ ν ψ'.1 ξ' a') •
              A ω₀ ν)) := by
    dsimp [Psi, quantMapPsiScale]
    rw [← map_sub Linv, ← map_sub projY]
    refine congr_arg (fun z ↦ Linv (projY z)) ?_
    simp only [quantLinearProjP_apply, map_sub, inner_sub_left, sub_div, sub_smul]; abel
  have hPsi1 (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
      (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
      ‖Psi ψ ξ a‖ ≤ K_Psi * C_R * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) :=
    (hLin _).trans ((mul_le_mul_of_nonneg_left (norm_quantRemainderR_le A B hb₀ hMν hKA hKALip hKB
      hν hA0 hALip hB (ψ := ψ.1) hψ hξ ha) (by dsimp [K_Psi]; positivity)).trans_eq
      (by simp only [K_Psi, C_R, mul_assoc]; rfl))
  have hPsi2 (ψ ψ' : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ ξ' a : ℝ) (hψ : ‖ψ‖ ≤ b₀ / 4)
      (hψ' : ‖ψ'‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4) (hξ' : |ξ'| ≤ b₀ / 4)
      (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
      ‖Psi ψ ξ a - Psi ψ' ξ' a‖ ≤
        K_Psi * C_sub * (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
    rw [hdiff]
    exact (hLin _).trans ((mul_le_mul_of_nonneg_left (norm_quantRemainderR_sub_le A B hb₀ hMν hKA
      hKALip hKB hKBLip hν hA0 hALip hB hBLip (ψ := ψ.1) (ψ' := ψ'.1) hψ hψ' hξ hξ' ha)
      (by dsimp [K_Psi]; positivity)).trans_eq (by simp only [K_Psi, C_sub, mul_assoc]; rfl))
  have hPsi3 (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a a' : ℝ) (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
      (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) (ha' : |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
      ‖Psi ψ ξ a - Psi ψ ξ a'‖ ≤ K_Psi * L_R * |a - a'| := by
    rw [hdiff]
    exact (hLin _).trans ((mul_le_mul_of_nonneg_left (norm_quantRemainderR_sub_param_le A B hb₀ hMν
      hKB hKBLip hν hB hBLip (ψ := ψ.1) hψ hξ ha ha') (by dsimp [K_Psi]; positivity)).trans_eq
      (by simp only [K_Psi, L_R, mul_assoc]))
  refine ⟨hPsi1, hPsi2, hPsi3, ?_, ?_, ?_⟩
  · intro ψ ξ a hψ hξ ha hPsi_b
    set Ψ := Psi ψ ξ a; set S := ‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|
    have hR := norm_quantRemainderR_le A B hb₀ hMν hKA hKALip hKB hν hA0 hALip hB hPsi_b hξ ha
    have hsq : ‖Ψ.1‖ ^ 2 ≤ (b₀ / 4) * (K_Psi * C_R * S) := by
      rw [sq]; exact mul_le_mul hPsi_b (hPsi1 ψ ξ a hψ hξ ha) (norm_nonneg _) (by positivity)
    have hsum : ‖Ψ.1‖ ^ 2 + |ξ| ^ 2 + |a| ≤ (1 + (b₀ / 4) * K_Psi * C_R) * S := by
      have h1 : |ξ| ^ 2 + |a| ≤ S := by dsimp [S]; linarith only [sq_nonneg ‖ψ.1‖]
      linarith only [hsq, h1, (by intros; ring :
        ∀ b K C s : ℝ, (1 + b * K * C) * s = b * (K * C * s) + s) (b₀ / 4) K_Psi C_R S]
    have hCR_nn : 0 ≤ C_R := by dsimp [C_R]; positivity
    exact (hP _).trans ((mul_le_mul_of_nonneg_left
      (hR.trans (mul_le_mul_of_nonneg_left hsum hCR_nn)) (by positivity)).trans_eq
      ((by intros; ring : ∀ x y z w : ℝ, x * (y * (z * w)) = x * y * z * w) _ _ _ _))
  · intro ψ ψ' ξ ξ' a hψ hψ' hξ hξ' ha hPsi_b hPsi'_b
    dsimp [Xi, quantMapXiScale]
    simp only [quantLinearProjP_apply, ← sub_div, ← inner_sub_left, ← map_sub]
    set Ψ := Psi ψ ξ a; set Ψ' := Psi ψ' ξ' a
    set S := ‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|; set D := ‖ψ - ψ'‖ + |ξ - ξ'|
    set F1 := 1 + K_Psi * C_R * (b₀ / 4 + 2)
    set F2 := 1 + K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1)))
    have hP_sub := hP (quantRemainderR A B ω₀ ν Ψ.1 ξ a - quantRemainderR A B ω₀ ν Ψ'.1 ξ' a)
    rw [quantLinearProjP_apply] at hP_sub
    have hR := norm_quantRemainderR_sub_le A B hb₀ hMν hKA hKALip hKB hKBLip hν hA0 hALip hB hBLip
      (ψ := Ψ.1) (ψ' := Ψ'.1) hPsi_b hPsi'_b hξ hξ' ha
    have hfac1 : ‖Ψ.1‖ + ‖Ψ'.1‖ + |ξ| + |ξ'| + |a| ≤ F1 * S := by
      have hq (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ b₀ / 4) : t ^ 2 ≤ (b₀ / 4 + 2) * t := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (ht.trans (by linarith only)) ht0
      have hsum_quad : (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) + (‖ψ'‖ ^ 2 + |ξ'| ^ 2 + |a|) ≤
          (b₀ / 4 + 2) * S := by
        have ha2 : 2 * |a| ≤ (b₀ / 4 + 2) * |a| :=
          mul_le_mul_of_nonneg_right (by linarith only [hb₀]) (abs_nonneg _)
        linarith only [hq ‖ψ‖ (norm_nonneg _) hψ, hq ‖ψ'‖ (norm_nonneg _) hψ',
          hq |ξ| (abs_nonneg _) hξ, hq |ξ'| (abs_nonneg _) hξ', ha2]
      have hK_nn : 0 ≤ K_Psi * C_R := by dsimp [K_Psi, C_R]; positivity
      have hPsi_sum : ‖Ψ.1‖ + ‖Ψ'.1‖ ≤ K_Psi * C_R * (b₀ / 4 + 2) * S :=
        (add_le_add (hPsi1 ψ ξ a hψ hξ ha) (hPsi1 ψ' ξ' a hψ' hξ' ha)).trans
          (((by intros; ring : ∀ k x y : ℝ, k * x + k * y = k * (x + y)) _ _ _).le.trans
            ((mul_le_mul_of_nonneg_left hsum_quad hK_nn).trans_eq (mul_assoc _ _ _).symm))
      have h3 : |ξ| + |ξ'| + |a| ≤ S := by
        dsimp [S]; linarith only [norm_nonneg ψ.1, norm_nonneg ψ'.1]
      have hF1_eq : F1 * S = K_Psi * C_R * (b₀ / 4 + 2) * S + S := by dsimp [F1]; ring
      linarith only [hPsi_sum, h3, hF1_eq]
    have hfac2 : ‖Ψ.1 - Ψ'.1‖ + |ξ - ξ'| ≤ F2 * D := by
      have hs : S ≤ b₀ + b₀ / (4 * (M_ν + b₀ + 1)) := by
        have h1 : ‖ψ.1‖ ≤ b₀ / 4 := hψ; have h2 : ‖ψ'.1‖ ≤ b₀ / 4 := hψ'
        dsimp [S]; linarith only [h1, h2, hξ, hξ', ha]
      have hK_nn : 0 ≤ K_Psi * C_sub := by dsimp [K_Psi, C_sub]; positivity
      have h1 : ‖Ψ - Ψ'‖ ≤ K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * D :=
        (hPsi2 ψ ψ' ξ ξ' a hψ hψ' hξ hξ' ha).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs hK_nn) (add_nonneg (norm_nonneg _) (abs_nonneg _)))
      have hξ_le : |ξ - ξ'| ≤ D := le_add_of_nonneg_left (norm_nonneg (ψ - ψ'))
      have hF2_eq : F2 * D = K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * D + D := by
        dsimp [F2]; ring
      change ‖Ψ - Ψ'‖ + |ξ - ξ'| ≤ F2 * D
      linarith only [h1, hξ_le, hF2_eq]
    have hC_sub_nn : 0 ≤ C_sub := by dsimp [C_sub]; positivity
    have hR' : ‖quantRemainderR A B ω₀ ν Ψ.1 ξ a - quantRemainderR A B ω₀ ν Ψ'.1 ξ' a‖ ≤
        C_sub * F1 * F2 * S * D :=
      hR.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hC_sub_nn) hfac2
        (add_nonneg (norm_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq
        ((by intros; ring : ∀ x a b y c : ℝ, x * (a * b) * (y * c) = x * a * y * b * c)
          C_sub F1 S F2 D))
    exact hP_sub.trans ((mul_le_mul_of_nonneg_left hR' (by positivity)).trans_eq
      ((by intros; ring : ∀ k c f1 f2 s d : ℝ, k * (c * f1 * f2 * s * d) =
        (k * c * f1 * f2) * s * d) (N_cod / δ_tr) C_sub F1 F2 S D))
  · intro ψ ξ a a' hψ hξ ha ha' hPsi_b hPsi'_b
    dsimp [Xi, quantMapXiScale]
    simp only [quantLinearProjP_apply, ← sub_div, ← inner_sub_left, ← map_sub]
    set Ψ := Psi ψ ξ a; set Ψ' := Psi ψ ξ a'
    set r := quantRemainderR A B ω₀ ν Ψ.1 ξ a; set r' := quantRemainderR A B ω₀ ν Ψ'.1 ξ a'
    have hP_p := hP (r - r'); rw [quantLinearProjP_apply] at hP_p
    have h1 := norm_quantRemainderR_sub_le A B hb₀ hMν hKA hKALip hKB hKBLip hν hA0 hALip hB hBLip
      (ψ := Ψ.1) (ψ' := Ψ'.1) hPsi_b hPsi'_b hξ hξ ha
    have h2 := norm_quantRemainderR_sub_param_le A B hb₀ hMν hKB hKBLip hν hB hBLip
      (ψ := Ψ'.1) hPsi'_b hξ ha ha'
    have hsum_le : ‖Ψ.1‖ + ‖Ψ'.1‖ + |ξ| + |ξ| + |a| ≤ b₀ + b₀ / (4 * (M_ν + b₀ + 1)) := by
      have h1a : ‖Ψ.1‖ ≤ b₀ / 4 := hPsi_b; have h2a : ‖Ψ'.1‖ ≤ b₀ / 4 := hPsi'_b
      linarith only [h1a, h2a, hξ, ha]
    have h1' : ‖r - quantRemainderR A B ω₀ ν Ψ'.1 ξ a‖ ≤
        C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * (K_Psi * L_R) * |a - a'| := by
      rw [sub_self, abs_zero, add_zero] at h1
      have hC_nn : 0 ≤ C_sub := by dsimp [C_sub]; positivity
      exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hC_nn)
        (hPsi3 ψ ξ a a' hψ hξ ha ha') (norm_nonneg _) (by positivity)).trans_eq
        (mul_assoc _ _ _).symm)
    have htot : ‖r - r'‖ ≤ (C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * (K_Psi * L_R) + L_R) *
        |a - a'| := by
      rw [show r - r' = (r - quantRemainderR A B ω₀ ν Ψ'.1 ξ a) +
        (quantRemainderR A B ω₀ ν Ψ'.1 ξ a - r') by abel]
      exact (norm_add_le _ _).trans ((add_le_add h1' h2).trans_eq (add_mul _ _ _).symm)
    exact hP_p.trans ((mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)

private theorem quant_fixedPoint_solves_Phib_scale {E₀ E_n F₀ F_n : Type u}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E_n] [NormedSpace ℝ E_n]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [CompleteSpace F₀]
    [NormedAddCommGroup F_n] [NormedSpace ℝ F_n] [CompleteSpace F_n]
    (ι_E : E_n →L[ℝ] E₀) (ι_F : E₀ →L[ℝ] F₀) (ι_cod : F_n →L[ℝ] F₀) (ι_dom : E_n →L[ℝ] F₀)
    (h_dom : ∀ ψ : E_n, ι_dom ψ = ι_F (ι_E ψ)) (h_cod_inj : Function.Injective ι_cod)
    (Φ₀ : ℝ → E₀ → ℝ → F₀) (Φn : ℝ → E_n → ℝ → F_n) (ε ω₀ : ℝ)
    {ν₁ ν₂ μ₁ μ₂ : E_n} {μ₁_cod μ₂_cod : F_n}
    (h_μ₁_cod : ι_cod μ₁_cod = ι_dom μ₁) (h_μ₂_cod : ι_cod μ₂_cod = ι_dom μ₂)
    (hΦ_coh : ∀ (φ : E_n) (ω : ℝ), ι_cod (Φn ε φ ω) = Φ₀ ε (ι_E φ) ω)
    (hd1_0 : ∀ (φ : E₀) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φ₀ ε χ ω) φ)
    (hker_0 : LinearMap.ker (quantLinOp Φ₀ ε ω₀).toLinearMap =
      Submodule.span ℝ ({ι_E ν₁, ι_E ν₂} : Set E₀))
    (hcoker_0 : LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp Φ₀ ε ω₀)).toLinearMap =
      Submodule.span ℝ ({ι_dom μ₁, ι_dom μ₂} : Set F₀))
    (h_triv_n : ∀ ω : ℝ, Φn ε 0 ω = 0)
    (hd1_n : ∀ (φ : E_n) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φn ε χ ω) φ)
    (hd2_n : ∀ (φ : E_n) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ fderiv ℝ (fun ζ ↦ Φn ε ζ ω) χ) φ)
    (hc2_n : Continuous (fun p : E_n × ℝ ↦ quantHessian Φn ε p.1 p.2))
    (hdω_n : ∀ ω : ℝ, DifferentiableAt ℝ (fun ω' ↦ quantLinOp Φn ε ω') ω)
    (hcω_n : Continuous (fun ω : ℝ ↦ quantLinDeriv Φn ε ω))
    (hν₁_norm : ‖ι_dom ν₁‖ = 1) (hμ₁_norm : ‖ι_dom μ₁‖ = 1)
    (hμ_ortho : inner ℝ (ι_dom μ₁) (ι_dom μ₂) = 0)
    (hμ₂_norm : μ₂ = 0 ∨ ‖ι_dom μ₂‖ = 1)
    (h_transv : inner ℝ (ι_cod (quantLinDeriv Φn ε ω₀ ν₁)) (ι_dom μ₁) ≠ 0)
    {Linv : quantXInfty ι_cod (ι_dom μ₁) (ι_dom μ₂) →L[ℝ]
      quantXInfty ι_dom (ι_dom ν₁) (ι_dom ν₂)}
    (hLinv : ∀ η : quantXInfty ι_cod (ι_dom μ₁) (ι_dom μ₂),
      quantLinOp Φn ε ω₀ (Linv η).1 = η.1)
    (h_sym : μ₂ ≠ 0 →
      ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
        (iW : E₀ →L[ℝ] W) (jW : W →L[ℝ] F₀) (T : W →ₗ[ℝ] F₀),
        jW.comp iW = ι_F ∧ Function.Injective jW ∧
        (∀ (φ : E₀) (ω : ℝ), inner ℝ (Φ₀ ε φ ω) (T (iW φ)) = 0) ∧
        (∀ φ : E₀,
          inner ℝ (T (iW φ)) (ι_dom μ₁) = -inner ℝ (ι_F φ) (T (iW (ι_E μ₁))) ∧
          inner ℝ (T (iW φ)) (ι_dom μ₂) = -inner ℝ (ι_F φ) (T (iW (ι_E μ₂)))) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ τ : ℝ, τ ≠ 0 ∧
          T (iW (ι_E ν₁)) = (σ * τ) • ι_dom μ₂ ∧
          T (iW (ι_E μ₁)) = (σ * τ) • ι_dom μ₂ ∧
          T (iW (ι_E μ₂)) = -(σ * τ) • ι_dom μ₁)
    {ψ : quantXInfty ι_dom (ι_dom ν₁) (ι_dom ν₂)} {ξ a : ℝ}
    (hψ_fix : ψ = quantMapPsiScale ι_dom ι_cod Linv
      (quantProjYComplScale ι_cod h_μ₁_cod h_μ₂_cod hμ₁_norm hμ_ortho
        (hμ₂_norm.imp (fun h ↦ by simp [h]) id))
      (quantLinDeriv Φn ε) (quantHessian Φn ε) ω₀
      (inner ℝ (ι_cod (quantLinDeriv Φn ε ω₀ ν₁)) (ι_dom μ₁)) ν₁ ψ ξ a)
    (hξ_fix : ξ = quantMapXiScale ι_dom ι_cod Linv
      (quantProjYComplScale ι_cod h_μ₁_cod h_μ₂_cod hμ₁_norm hμ_ortho
        (hμ₂_norm.imp (fun h ↦ by simp [h]) id))
      (quantLinDeriv Φn ε) (quantHessian Φn ε) ω₀
      (inner ℝ (ι_cod (quantLinDeriv Φn ε ω₀ ν₁)) (ι_dom μ₁)) ν₁ ψ ξ a) :
    Φn ε (a • (ν₁ + ψ.1)) (ω₀ + ξ) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [h_triv_n]
  let ν₁₀ := ι_dom ν₁
  let ν₂₀ := ι_dom ν₂
  let μ₁₀ := ι_dom μ₁
  let μ₂₀ := ι_dom μ₂
  let denom := inner ℝ (ι_cod (quantLinDeriv Φn ε ω₀ ν₁)) μ₁₀
  let r := quantRemainderR (quantLinDeriv Φn ε) (quantHessian Φn ε) ω₀ ν₁ ψ.1 ξ a
  have hξ_pre : ξ = quantLinearProjP ι_cod denom μ₁₀ r := by
    dsimp only [quantMapXiScale] at hξ_fix
    exact hξ_fix.trans (congrArg (fun p : quantXInfty ι_dom ν₁₀ ν₂₀ ↦
      quantLinearProjP ι_cod denom μ₁₀
        (quantRemainderR (quantLinDeriv Φn ε) (quantHessian Φn ε) ω₀ ν₁ p.1 ξ a)) hψ_fix.symm)
  have hLψ : quantLinOp Φn ε ω₀ ψ.1 =
      (r - ξ • quantLinDeriv Φn ε ω₀ ν₁) -
        quantProjPiScale ι_cod μ₁₀ μ₂₀ μ₁_cod μ₂_cod (r - ξ • quantLinDeriv Φn ε ω₀ ν₁) := by
    have h1 := congrArg (fun z : quantXInfty ι_dom (ι_dom ν₁) (ι_dom ν₂) ↦
      quantLinOp Φn ε ω₀ z.1) hψ_fix
    dsimp [quantMapPsiScale] at h1
    rw [hLinv, coe_quantProjYComplScale_apply] at h1
    change quantLinOp Φn ε ω₀ ψ.1 = (r - quantLinearProjP ι_cod denom μ₁₀ r •
      quantLinDeriv Φn ε ω₀ ν₁) - quantProjPiScale ι_cod μ₁₀ μ₂₀ μ₁_cod μ₂_cod
        (r - quantLinearProjP ι_cod denom μ₁₀ r • quantLinDeriv Φn ε ω₀ ν₁) at h1
    rwa [← hξ_pre] at h1
  have hL_coh : ∀ u : E_n, ι_cod (quantLinOp Φn ε ω₀ u) = quantLinOp Φ₀ ε ω₀ (ι_E u) :=
    quantLinOp_coh ι_E ι_cod Φ₀ Φn hΦ_coh (fun ω ↦ hd1_n 0 ω) (fun ω ↦ hd1_0 0 ω) ω₀
  have hν₁_ker : quantLinOp Φn ε ω₀ ν₁ = 0 := by
    apply h_cod_inj
    rw [map_zero, hL_coh]
    have : ι_E ν₁ ∈ LinearMap.ker (quantLinOp Φ₀ ε ω₀).toLinearMap := by
      rw [hker_0]; exact Submodule.subset_span (Set.mem_insert _ _)
    exact this
  have htaylor := taylor_expansion_Phib Φn ε ω₀ ν₁ ψ.1 ξ a h_triv_n hd1_n hd2_n hc2_n hdω_n hcω_n
    hν₁_ker
  have hLψ_μ (μ₀ : F₀) (hμ : μ₀ ∈ LinearMap.ker
      (ContinuousLinearMap.adjoint (quantLinOp Φ₀ ε (ω₀))).toLinearMap) :
      inner ℝ (ι_cod (quantLinOp Φn ε ω₀ ψ.1)) μ₀ = 0 := by
    have hμ' : ContinuousLinearMap.adjoint (quantLinOp Φ₀ ε ω₀) μ₀ = 0 := hμ
    rw [hL_coh, ← ContinuousLinearMap.adjoint_inner_right, hμ', inner_zero_right]
  have hLψ_μ1 : inner ℝ (ι_cod (quantLinOp Φn ε ω₀ ψ.1)) μ₁₀ = 0 :=
    hLψ_μ μ₁₀ (by rw [hcoker_0]; exact Submodule.subset_span (Set.mem_insert _ _))
  have hLψ_μ2 : inner ℝ (ι_cod (quantLinOp Φn ε ω₀ ψ.1)) μ₂₀ = 0 :=
    hLψ_μ μ₂₀ (by
      rw [hcoker_0]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hPi_Lψ : quantProjPi μ₁₀ μ₂₀ (ι_cod (quantLinOp Φn ε ω₀ ψ.1)) = 0 := by
    simp [quantProjPi_apply, hLψ_μ1, hLψ_μ2]
  let w_n := Φn ε (a • (ν₁ + ψ.1)) (ω₀ + ξ)
  let w := ι_cod w_n
  have hw_eq_Pi : w = quantProjPi μ₁₀ μ₂₀ w := by
    have hsub : w - quantProjPi μ₁₀ μ₂₀ w = 0 := by
      have hιL : ι_cod (quantLinOp Φn ε ω₀ ψ.1) =
          ι_cod (r - ξ • quantLinDeriv Φn ε ω₀ ν₁) -
            quantProjPi μ₁₀ μ₂₀ (ι_cod (r - ξ • quantLinDeriv Φn ε ω₀ ν₁)) := by
        rw [hLψ, map_sub, ι_cod_quantProjPiScale ι_cod h_μ₁_cod h_μ₂_cod]
      have hlin : w - quantProjPi μ₁₀ μ₂₀ w =
          a • (ι_cod (quantLinOp Φn ε ω₀ ψ.1) -
              quantProjPi μ₁₀ μ₂₀ (ι_cod (quantLinOp Φn ε ω₀ ψ.1))) -
            a • (ι_cod (r - ξ • quantLinDeriv Φn ε ω₀ ν₁) -
              quantProjPi μ₁₀ μ₂₀ (ι_cod (r - ξ • quantLinDeriv Φn ε ω₀ ν₁))) := by
        simp only [w, w_n, htaylor, map_sub, map_add, map_smul, smul_sub, smul_smul]
        abel
      rw [hlin, hPi_Lψ, sub_zero, hιL, sub_self]
    exact sub_eq_zero.1 hsub
  have hw_μ1 : inner ℝ w μ₁₀ = 0 := by
    have hr_μ1 : inner ℝ (ι_cod r) μ₁₀ = ξ * denom := by
      rw [hξ_pre, quantLinearProjP_apply, div_mul_cancel₀ _ h_transv]
    simp only [w, w_n, htaylor, map_sub, map_add, map_smul, inner_sub_left, inner_add_left,
      real_inner_smul_left, hLψ_μ1, mul_zero, zero_add]
    change (a * ξ) * denom - a * inner ℝ (ι_cod r) μ₁₀ = 0
    rw [hr_μ1]; ring
  have hw_μ2 : inner ℝ w μ₂₀ = 0 := by
    rcases eq_or_ne μ₂ 0 with rfl | hμ₂_ne
    · simp [μ₂₀]
    · have hμ₂_unit : ‖μ₂₀‖ = 1 := hμ₂_norm.resolve_left hμ₂_ne
      obtain ⟨W, _, _, _, iW, _, T, _, _, h_ortho, h_skew, σ, hσ, τ, hτ, hTν₁, hTμ₁, hTμ₂⟩ :=
        h_sym hμ₂_ne
      let _ : NormedAddCommGroup W := ‹_›
      let _ : NormedSpace ℝ W := ‹_›
      have hστ : σ * τ ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hτ
      have hν₁_μ₁_inner : inner ℝ ν₁₀ μ₁₀ = 1 := by
        have h1 : inner ℝ (T (iW (ι_E ν₁))) μ₂₀ = σ * τ := by
          rw [hTν₁, real_inner_smul_left, real_inner_self_eq_norm_sq, hμ₂_unit, one_pow, mul_one]
        have h2 : inner ℝ (T (iW (ι_E ν₁))) μ₂₀ = (σ * τ) * inner ℝ ν₁₀ μ₁₀ := by
          rw [(h_skew (ι_E ν₁)).2, hTμ₂, neg_smul, inner_neg_right, real_inner_smul_right,
            neg_neg, ← h_dom ν₁]
        exact mul_left_cancel₀ hστ (by rw [mul_one]; exact h2.symm.trans h1)
      have hν₁_eq_μ₁ : ν₁₀ = μ₁₀ := by
        have hsq : ‖ν₁₀ - μ₁₀‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hν₁_norm, hμ₁_norm, hν₁_μ₁_inner]; ring
        exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq))
      have hψ_μ1 : inner ℝ (ι_dom ψ.1) μ₁₀ = 0 := by
        rw [← hν₁_eq_μ₁]
        exact (mem_quantXInfty ι_dom ν₁₀ ν₂₀ ψ.1 |>.1 ψ.2).1
      set φ₀ := a • (ι_E ν₁ + ι_E ψ.1)
      have hφ_μ1 : inner ℝ (ι_F φ₀) μ₁₀ = a := by
        simp only [φ₀, map_smul, map_add, inner_add_left, real_inner_smul_left, ← h_dom]
        rw [hν₁_μ₁_inner, hψ_μ1, add_zero, mul_one]
      have hPi_T : quantProjPi μ₁₀ μ₂₀ (T (iW φ₀)) =
          (a * (σ * τ)) • μ₂₀ - (inner ℝ (ι_F φ₀) μ₂₀ * (σ * τ)) • μ₁₀ := by
        dsimp only [μ₁₀, μ₂₀] at hφ_μ1 ⊢
        rw [quantProjPi_apply, (h_skew φ₀).1, (h_skew φ₀).2, hTμ₁, hTμ₂]
        simp only [neg_smul, inner_neg_right, real_inner_smul_right, neg_neg, hφ_μ1]
        module
      have hw_coh : w = Φ₀ ε φ₀ (ω₀ + ξ) := by
        simp only [w, w_n, hΦ_coh, φ₀, map_smul, map_add]
      have h0 : 0 = inner ℝ (quantProjPi μ₁₀ μ₂₀ w) (T (iW φ₀)) := by
        rw [← hw_eq_Pi, hw_coh]
        exact (h_ortho φ₀ (ω₀ + ξ)).symm
      rw [inner_quantProjPi_left, hPi_T, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, hw_μ1, mul_zero, sub_zero] at h0
      exact (mul_eq_zero.1 h0.symm).resolve_left (mul_ne_zero ha hστ)
  have hw0 : w = 0 := by
    rw [hw_eq_Pi, quantProjPi_apply, hw_μ1, hw_μ2, zero_smul, zero_smul, add_zero]
  exact h_cod_inj (hw0.trans (map_zero ι_cod).symm)

private theorem quant_sol_to_fixedPoint_scale {E₀ E_n F₀ F_n : Type u}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E_n] [NormedSpace ℝ E_n]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [CompleteSpace F₀]
    [NormedAddCommGroup F_n] [NormedSpace ℝ F_n] [CompleteSpace F_n]
    (ι_E : E_n →L[ℝ] E₀) (ι_cod : F_n →L[ℝ] F₀) (ι_dom : E_n →L[ℝ] F₀)
    (h_cod_inj : Function.Injective ι_cod)
    (Φ₀ : ℝ → E₀ → ℝ → F₀) (Φn : ℝ → E_n → ℝ → F_n) (ε ω₀ : ℝ)
    {ν₁ ν₂ : E_n} {μ₁₀ μ₂₀ : F₀}
    (hΦ_coh : ∀ (φ : E_n) (ω : ℝ), ι_cod (Φn ε φ ω) = Φ₀ ε (ι_E φ) ω)
    (hd1_0 : ∀ (φ : E₀) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φ₀ ε χ ω) φ)
    (hker_0 : LinearMap.ker (quantLinOp Φ₀ ε ω₀).toLinearMap =
      Submodule.span ℝ ({ι_E ν₁, ι_E ν₂} : Set E₀))
    (hcoker_0 : LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp Φ₀ ε ω₀)).toLinearMap =
      Submodule.span ℝ ({μ₁₀, μ₂₀} : Set F₀))
    (h_triv_n : ∀ ω : ℝ, Φn ε 0 ω = 0)
    (hd1_n : ∀ (φ : E_n) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φn ε χ ω) φ)
    (hd2_n : ∀ (φ : E_n) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ fderiv ℝ (fun ζ ↦ Φn ε ζ ω) χ) φ)
    (hc2_n : Continuous (fun p : E_n × ℝ ↦ quantHessian Φn ε p.1 p.2))
    (hdω_n : ∀ ω : ℝ, DifferentiableAt ℝ (fun ω' ↦ quantLinOp Φn ε ω') ω)
    (hcω_n : Continuous (fun ω : ℝ ↦ quantLinDeriv Φn ε ω))
    (h_denom_ne : inner ℝ (ι_cod (quantLinDeriv Φn ε ω₀ ν₁)) μ₁₀ ≠ 0)
    (Linv : quantXInfty ι_cod μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom (ι_dom ν₁) (ι_dom ν₂))
    (hLinv_inv : ∀ (ψ : quantXInfty ι_dom (ι_dom ν₁) (ι_dom ν₂))
      (η : quantXInfty ι_cod μ₁₀ μ₂₀), quantLinOp Φn ε ω₀ ψ.1 = η.1 → Linv η = ψ)
    (projY : F_n →L[ℝ] quantXInfty ι_cod μ₁₀ μ₂₀)
    (hprojY_eq : ∀ η : quantXInfty ι_cod μ₁₀ μ₂₀, projY η.1 = η)
    {a : ℝ} {ψ' : E_n} {ξ' : ℝ} (ha_ne : a ≠ 0)
    (hψ'_mem : ψ' ∈ quantXInfty ι_dom (ι_dom ν₁) (ι_dom ν₂))
    (hΦ' : Φn ε (a • (ν₁ + ψ')) (ω₀ + ξ') = 0) :
    let p' : quantXInfty ι_dom (ι_dom ν₁) (ι_dom ν₂) := ⟨ψ', hψ'_mem⟩
    let denom := inner ℝ (ι_cod (quantLinDeriv Φn ε ω₀ ν₁)) μ₁₀
    p' = quantMapPsiScale ι_dom ι_cod Linv projY (quantLinDeriv Φn ε) (quantHessian Φn ε)
      ω₀ denom ν₁ p' ξ' a ∧
    ξ' = quantMapXiScale ι_dom ι_cod Linv projY (quantLinDeriv Φn ε) (quantHessian Φn ε)
      ω₀ denom ν₁ p' ξ' a := by
  intro p' denom
  have hL_coh : ∀ u : E_n, ι_cod (quantLinOp Φn ε ω₀ u) = quantLinOp Φ₀ ε ω₀ (ι_E u) :=
    quantLinOp_coh ι_E ι_cod Φ₀ Φn hΦ_coh (fun ω ↦ hd1_n 0 ω) (fun ω ↦ hd1_0 0 ω) ω₀
  have hν₁_ker : quantLinOp Φn ε ω₀ ν₁ = 0 := h_cod_inj <| by
    rw [map_zero, hL_coh]
    exact show ι_E ν₁ ∈ LinearMap.ker (quantLinOp Φ₀ ε ω₀).toLinearMap from
      hker_0.symm ▸ Submodule.subset_span (Set.mem_insert _ _)
  have htaylor := taylor_expansion_Phib Φn ε ω₀ ν₁ ψ' ξ' a h_triv_n hd1_n hd2_n hc2_n hdω_n hcω_n
    hν₁_ker
  rw [hΦ'] at htaylor
  set L := quantLinOp Φn ε ω₀; set A := quantLinDeriv Φn ε
  set r := quantRemainderR A (quantHessian Φn ε) ω₀ ν₁ ψ' ξ' a
  have hL_eq : L ψ' = r - ξ' • A ω₀ ν₁ := by
    have h0 : a • (L ψ' + ξ' • A ω₀ ν₁ - r) = 0 := by
      simpa only [smul_sub, smul_add, smul_smul] using htaylor.symm
    exact eq_sub_iff_add_eq.2 (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left ha_ne))
  have hLψ_μ (μ₀ : F₀) (hμ : μ₀ ∈ LinearMap.ker
      (ContinuousLinearMap.adjoint (quantLinOp Φ₀ ε ω₀)).toLinearMap) :
      inner ℝ (ι_cod (L ψ')) μ₀ = 0 := by
    have hμ' : ContinuousLinearMap.adjoint (quantLinOp Φ₀ ε ω₀) μ₀ = 0 := hμ
    rw [hL_coh, ← ContinuousLinearMap.adjoint_inner_right, hμ', inner_zero_right]
  have hLψ_μ1 := hLψ_μ μ₁₀ (hcoker_0.symm ▸ Submodule.subset_span (Set.mem_insert _ _))
  have hLψ_μ2 := hLψ_μ μ₂₀ (hcoker_0.symm ▸
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hξ'_eq : ξ' = quantLinearProjP ι_cod denom μ₁₀ r := by
    have h1 : inner ℝ (ι_cod (L ψ')) μ₁₀ = inner ℝ (ι_cod r) μ₁₀ - ξ' * denom := by
      rw [hL_eq, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
    rw [hLψ_μ1] at h1; rw [quantLinearProjP_apply]
    exact (eq_div_iff h_denom_ne).2 (by linarith only [h1])
  have hL_mem : L ψ' ∈ quantXInfty ι_cod μ₁₀ μ₂₀ := (mem_quantXInfty _ _ _ _).2 ⟨hLψ_μ1, hLψ_μ2⟩
  have hψ'_fix : p' = quantMapPsiScale ι_dom ι_cod Linv projY A (quantHessian Φn ε)
      ω₀ denom ν₁ p' ξ' a := by
    dsimp only [quantMapPsiScale]
    rw [← hξ'_eq, ← hL_eq, hprojY_eq ⟨L ψ', hL_mem⟩]
    exact (hLinv_inv p' ⟨L ψ', hL_mem⟩ rfl).symm
  refine ⟨hψ'_fix, ?_⟩
  dsimp only [quantMapXiScale]
  exact hξ'_eq.trans (congrArg (fun p : quantXInfty ι_dom (ι_dom ν₁) (ι_dom ν₂) ↦
    quantLinearProjP ι_cod denom μ₁₀ (quantRemainderR A (quantHessian Φn ε) ω₀ ν₁ p.1 ξ' a))
    hψ'_fix)

/-- Finite-regularity level-`n` quantitative Lyapunov–Schmidt bifurcation theorem for general
coherent operators `Φ k : ℝ → X (scaleLevel k ρ) → ℝ → X (codLevel k ρ)` satisfying `(i)`–`(viii)`
up to level `n`, yielding an `n`-dependent amplitude threshold `a_n > 0` (consistent with
`ErrataQuantitative.thmQuant_no_uniform_amplitude_bound`). -/
theorem thm_quant_per_r {X : ℝ → Type u} [∀ r, NormedAddCommGroup (X r)]
    [∀ r, InnerProductSpace ℝ (X r)] [∀ r, CompleteSpace (X r)]
    (S : HilbertScale X) {ε₀ ρ : ℝ} (_hε₀ : 0 < ε₀) (hρ : 0 < ρ)
    (Φ : (k : ℕ) → ℝ → X (scaleLevel k ρ) → ℝ → X (codLevel k ρ)) (n : ℕ)
    (ω₀ : ℝ → ℝ) (ν₁ ν₂ μ₁ μ₂ : ℝ → X (scaleLevel n ρ))
    (hΦ_coh : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X (scaleLevel n ρ)) (ω : ℝ),
      S.incl (codLevel_nonneg hρ.le) (Φ n ε φ ω) =
        Φ 0 ε (S.incl (ρ_le_scaleLevel n hρ.le) φ) ω)
    (hd1_0 : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X ρ) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φ 0 ε χ ω) φ)
    (hker_0 : ∀ ε, 0 < ε → ε < ε₀ →
      LinearMap.ker (quantLinOp (Φ 0) ε (ω₀ ε)).toLinearMap =
        Submodule.span ℝ ({S.incl (ρ_le_scaleLevel n hρ.le) (ν₁ ε),
          S.incl (ρ_le_scaleLevel n hρ.le) (ν₂ ε)} : Set (X ρ)))
    (hcoker_0 : ∀ ε, 0 < ε → ε < ε₀ →
      LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp (Φ 0) ε (ω₀ ε))).toLinearMap =
        Submodule.span ℝ ({S.incl (scaleLevel_nonneg hρ.le) (μ₁ ε),
          S.incl (scaleLevel_nonneg hρ.le) (μ₂ ε)} : Set (X 0)))
    (hcoerc_0 : ∃ C₀_base > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ψ ∈ quantXInfty (S.incl hρ.le) (S.incl (scaleLevel_nonneg hρ.le) (ν₁ ε))
          (S.incl (scaleLevel_nonneg hρ.le) (ν₂ ε)),
        ‖ψ‖ ≤ C₀_base * ‖quantLinOp (Φ 0) ε (ω₀ ε) ψ‖)
    (h_boot : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X ρ) (η : X (codLevel n ρ)),
      quantLinOp (Φ 0) ε (ω₀ ε) φ = S.incl (codLevel_nonneg hρ.le) η →
      ∃ φ_n : X (scaleLevel n ρ), S.incl (ρ_le_scaleLevel n hρ.le) φ_n = φ)
    (h_triv_n : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω, Φ n ε 0 ω = 0)
    (hd1_n : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ (φ : X (scaleLevel n ρ)) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φ n ε χ ω) φ)
    (hd2_n : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X (scaleLevel n ρ)) (ω : ℝ),
      DifferentiableAt ℝ (fun χ ↦ fderiv ℝ (fun ζ ↦ Φ n ε ζ ω) χ) φ)
    (hc2_n : ∀ ε, 0 < ε → ε < ε₀ →
      Continuous (fun p : X (scaleLevel n ρ) × ℝ ↦ quantHessian (Φ n) ε p.1 p.2))
    (hdω_n : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ω : ℝ, DifferentiableAt ℝ (fun ω' ↦ quantLinOp (Φ n) ε ω') ω)
    (hcω_n : ∀ ε, 0 < ε → ε < ε₀ → Continuous (fun ω : ℝ ↦ quantLinDeriv (Φ n) ε ω))
    (hν₁_norm : ∀ ε, 0 < ε → ε < ε₀ → ‖S.incl (scaleLevel_nonneg hρ.le) (ν₁ ε)‖ = 1)
    (hμ₁_norm : ∀ ε, 0 < ε → ε < ε₀ → ‖S.incl (scaleLevel_nonneg hρ.le) (μ₁ ε)‖ = 1)
    (hμ_ortho : ∀ ε, 0 < ε → ε < ε₀ →
      inner ℝ (S.incl (scaleLevel_nonneg hρ.le) (μ₁ ε))
        (S.incl (scaleLevel_nonneg hρ.le) (μ₂ ε)) = 0)
    (hμ₂_norm : ∀ ε, 0 < ε → ε < ε₀ →
      μ₂ ε = 0 ∨ ‖S.incl (scaleLevel_nonneg hρ.le) (μ₂ ε)‖ = 1)
    {b₀ M_ν M_μ δ_tr C_n K_A K_ALip K_B K_BLip : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hMμ : 0 ≤ M_μ) (hδ_tr : 0 < δ_tr) (hC_n : 0 < C_n)
    (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B) (hKBLip : 0 ≤ K_BLip)
    (hν₁_bound : ∀ ε, 0 < ε → ε < ε₀ → ‖ν₁ ε‖ ≤ M_ν)
    (hμ_bound : ∀ ε, 0 < ε → ε < ε₀ → ‖μ₁ ε‖ ≤ M_μ ∧ ‖μ₂ ε‖ ≤ M_μ)
    (h_transv : ∀ ε, 0 < ε → ε < ε₀ →
      δ_tr ≤ |inner ℝ (S.incl (codLevel_nonneg hρ.le) (quantLinDeriv (Φ n) ε (ω₀ ε) (ν₁ ε)))
        (S.incl (scaleLevel_nonneg hρ.le) (μ₁ ε))|)
    (hcoerc_n : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ψ ∈ quantXInfty (S.incl (scaleLevel_nonneg hρ.le))
          (S.incl (scaleLevel_nonneg hρ.le) (ν₁ ε))
          (S.incl (scaleLevel_nonneg hρ.le) (ν₂ ε)),
        ‖ψ‖ ≤ C_n * ‖quantLinOp (Φ n) ε (ω₀ ε) ψ‖)
    (hA0_n : ∀ ε, 0 < ε → ε < ε₀ → ‖quantLinDeriv (Φ n) ε (ω₀ ε)‖ ≤ K_A)
    (hALip_n : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀ ε| < b₀ → |ω₂ - ω₀ ε| < b₀ →
      ‖quantLinDeriv (Φ n) ε ω₁ - quantLinDeriv (Φ n) ε ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB_n : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X (scaleLevel n ρ)) (ω : ℝ),
      ‖φ‖ + |ω - ω₀ ε| < b₀ → ‖quantHessian (Φ n) ε φ ω‖ ≤ K_B)
    (hBLip_n : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ₁ φ₂ : X (scaleLevel n ρ)) (ω₁ ω₂ : ℝ),
      ‖φ₁‖ + |ω₁ - ω₀ ε| < b₀ → ‖φ₂‖ + |ω₂ - ω₀ ε| < b₀ →
      ‖quantHessian (Φ n) ε φ₁ ω₁ - quantHessian (Φ n) ε φ₂ ω₂‖ ≤
        K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (h_sym : ∀ ε, 0 < ε → ε < ε₀ → μ₂ ε ≠ 0 →
      ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
        (iW : X ρ →L[ℝ] W) (jW : W →L[ℝ] X 0) (T : W →ₗ[ℝ] X 0),
        jW.comp iW = S.incl hρ.le ∧ Function.Injective jW ∧
        (∀ (φ : X ρ) (ω : ℝ), inner ℝ (Φ 0 ε φ ω) (T (iW φ)) = 0) ∧
        (∀ φ : X ρ,
          inner ℝ (T (iW φ)) (S.incl (scaleLevel_nonneg hρ.le) (μ₁ ε)) =
            -inner ℝ (S.incl hρ.le φ) (T (iW (S.incl (ρ_le_scaleLevel n hρ.le) (μ₁ ε)))) ∧
          inner ℝ (T (iW φ)) (S.incl (scaleLevel_nonneg hρ.le) (μ₂ ε)) =
            -inner ℝ (S.incl hρ.le φ) (T (iW (S.incl (ρ_le_scaleLevel n hρ.le) (μ₂ ε))))) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ τ : ℝ, τ ≠ 0 ∧
          T (iW (S.incl (ρ_le_scaleLevel n hρ.le) (ν₁ ε))) =
            (σ * τ) • S.incl (scaleLevel_nonneg hρ.le) (μ₂ ε) ∧
          T (iW (S.incl (ρ_le_scaleLevel n hρ.le) (μ₁ ε))) =
            (σ * τ) • S.incl (scaleLevel_nonneg hρ.le) (μ₂ ε) ∧
          T (iW (S.incl (ρ_le_scaleLevel n hρ.le) (μ₂ ε))) =
            -(σ * τ) • S.incl (scaleLevel_nonneg hρ.le) (μ₁ ε)) :
    ∃ a_n > 0, ∃ r_n > 0, ∃ C_sol > 0, ∃ L_sol > 0,
      ∃ ψ : ℝ → ℝ → X (scaleLevel n ρ), ∃ ξ : ℝ → ℝ → ℝ,
        r_n ≤ b₀ / 4 ∧
        ∀ ε, 0 < ε → ε < ε₀ →
          ψ ε 0 = 0 ∧ ξ ε 0 = 0 ∧
          (∀ a : ℝ, |a| ≤ a_n →
            Φ n ε (a • (ν₁ ε + ψ ε a)) (ω₀ ε + ξ ε a) = 0 ∧
            ψ ε a ∈ quantXInfty (S.incl (scaleLevel_nonneg hρ.le))
              (S.incl (scaleLevel_nonneg hρ.le) (ν₁ ε))
              (S.incl (scaleLevel_nonneg hρ.le) (ν₂ ε)) ∧
            ‖ψ ε a‖ ≤ r_n ∧ |ξ ε a| ≤ r_n ∧
            ‖ψ ε a‖ + |ξ ε a| ≤ C_sol * |a|) ∧
          (∀ a a' : ℝ, |a| ≤ a_n → |a'| ≤ a_n →
            ‖ψ ε a - ψ ε a'‖ + |ξ ε a - ξ ε a'| ≤ L_sol * |a - a'|) ∧
          (∀ (a : ℝ) (ψ' : X (scaleLevel n ρ)) (ξ' : ℝ), |a| ≤ a_n → a ≠ 0 →
            ψ' ∈ quantXInfty (S.incl (scaleLevel_nonneg hρ.le))
              (S.incl (scaleLevel_nonneg hρ.le) (ν₁ ε))
              (S.incl (scaleLevel_nonneg hρ.le) (ν₂ ε)) →
            ‖ψ'‖ ≤ r_n → |ξ'| ≤ r_n →
            Φ n ε (a • (ν₁ ε + ψ')) (ω₀ ε + ξ') = 0 →
            ψ' = ψ ε a ∧ ξ' = ξ ε a) := by
  classical
  obtain ⟨C₀_base, hC₀_base, hcoerc_0'⟩ := hcoerc_0
  let Φ₀ : ℝ → X ρ → ℝ → X 0 := Φ 0
  let ι_dom : X (scaleLevel n ρ) →L[ℝ] X 0 := S.incl (scaleLevel_nonneg hρ.le)
  let ι_cod : X (codLevel n ρ) →L[ℝ] X 0 := S.incl (codLevel_nonneg hρ.le)
  let ι_E : X (scaleLevel n ρ) →L[ℝ] X ρ := S.incl (ρ_le_scaleLevel n hρ.le)
  let ι_F : X ρ →L[ℝ] X 0 := S.incl hρ.le
  let ι_n : X (scaleLevel n ρ) →L[ℝ] X (codLevel n ρ) := S.incl (codLevel_le_scaleLevel n hρ.le)
  let C_proj : ℝ := 1 + 2 * ‖ι_cod‖ * (‖ι_n‖ * M_μ)
  let X_sub : ℝ → Type u := fun ε ↦ quantXInfty ι_dom (ι_dom (ν₁ ε)) (ι_dom (ν₂ ε))
  have h_eqv_at : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀),
      ∃ e : X_sub ε ≃L[ℝ] quantXInfty ι_cod (ι_dom (μ₁ ε)) (ι_dom (μ₂ ε)),
        (∀ ψ : X_sub ε, (e ψ : X (codLevel n ρ)) = quantLinOp (Φ n) ε (ω₀ ε) ψ.1) ∧
        (∀ η : quantXInfty ι_cod (ι_dom (μ₁ ε)) (ι_dom (μ₂ ε)),
          ‖(e.symm η : X (scaleLevel n ρ))‖ ≤ C_n * ‖(η : X (codLevel n ρ))‖) := fun ε hε0 hε1 ↦
    exists_quantLinEquiv_scale ι_E ι_F ι_cod ι_dom
      (fun ψ ↦ (S.incl_comp_apply hρ.le (ρ_le_scaleLevel n hρ.le) ψ).symm)
      (S.incl_injective _) (quantLinOp (Φ n) ε (ω₀ ε)) (quantLinOp Φ₀ ε (ω₀ ε))
      (quantLinOp_coh ι_E ι_cod Φ₀ (Φ n) (hΦ_coh ε hε0 hε1)
        (fun ω ↦ hd1_n ε hε0 hε1 0 ω) (fun ω ↦ hd1_0 ε hε0 hε1 0 ω) (ω₀ ε))
      (S.incl_comp_apply hρ.le (ρ_le_scaleLevel n hρ.le) (ν₁ ε))
      (S.incl_comp_apply hρ.le (ρ_le_scaleLevel n hρ.le) (ν₂ ε))
      hC₀_base hC_n (hν₁_norm ε hε0 hε1) (hker_0 ε hε0 hε1) (hcoker_0 ε hε0 hε1)
      (hcoerc_0' ε hε0 hε1) (h_boot ε hε0 hε1) (hcoerc_n ε hε0 hε1)
  let mkEquiv := fun ε (hε0 : 0 < ε) (hε1 : ε < ε₀) ↦ Classical.choose (h_eqv_at ε hε0 hε1)
  let mkLinv : (ε : ℝ) → 0 < ε → ε < ε₀ →
      quantXInfty ι_cod (ι_dom (μ₁ ε)) (ι_dom (μ₂ ε)) →L[ℝ] X_sub ε :=
    fun ε hε0 hε1 ↦ (mkEquiv ε hε0 hε1).symm.toContinuousLinearMap
  have hmkLinv_apply : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀)
      (η : quantXInfty ι_cod (ι_dom (μ₁ ε)) (ι_dom (μ₂ ε))),
      quantLinOp (Φ n) ε (ω₀ ε) (mkLinv ε hε0 hε1 η).1 = η.1 := fun ε hε0 hε1 η ↦ by
    have h1 := (Classical.choose_spec (h_eqv_at ε hε0 hε1)).1 ((mkEquiv ε hε0 hε1).symm η)
    rw [(mkEquiv ε hε0 hε1).apply_symm_apply] at h1; exact h1.symm
  let mkProjY : (ε : ℝ) → 0 < ε → ε < ε₀ →
      X (codLevel n ρ) →L[ℝ] quantXInfty ι_cod (ι_dom (μ₁ ε)) (ι_dom (μ₂ ε)) :=
    fun ε hε0 hε1 ↦ quantProjYComplScale ι_cod
      (S.incl_comp_apply (codLevel_nonneg hρ.le) (codLevel_le_scaleLevel n hρ.le) (μ₁ ε))
      (S.incl_comp_apply (codLevel_nonneg hρ.le) (codLevel_le_scaleLevel n hρ.le) (μ₂ ε))
      (hμ₁_norm ε hε0 hε1) (hμ_ortho ε hε0 hε1)
      ((hμ₂_norm ε hε0 hε1).imp (fun h ↦ by simp [h]) id)
  have hmkProjY_norm : ∀ ε (hε0 : 0 < ε) (hε1 : ε < ε₀) (η : X (codLevel n ρ)),
      ‖mkProjY ε hε0 hε1 η‖ ≤ C_proj * ‖η‖ := fun ε hε0 hε1 η ↦
    norm_quantProjYComplScale_le ι_cod _ _ _ _ _
      ((ContinuousLinearMap.le_opNorm ι_n (μ₁ ε)).trans
        (mul_le_mul_of_nonneg_left (hμ_bound ε hε0 hε1).1 (norm_nonneg _)))
      ((ContinuousLinearMap.le_opNorm ι_n (μ₂ ε)).trans
        (mul_le_mul_of_nonneg_left (hμ_bound ε hε0 hε1).2 (norm_nonneg _))) η
  let Psi : (ε : ℝ) → 0 < ε → ε < ε₀ → X_sub ε → ℝ → ℝ → X_sub ε :=
    fun ε hε0 hε1 ψ ξ a ↦ quantMapPsiScale ι_dom ι_cod (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1)
      (quantLinDeriv (Φ n) ε) (quantHessian (Φ n) ε) (ω₀ ε)
      (inner ℝ (ι_cod (quantLinDeriv (Φ n) ε (ω₀ ε) (ν₁ ε))) (ι_dom (μ₁ ε))) (ν₁ ε) ψ ξ a
  let Xi : (ε : ℝ) → 0 < ε → ε < ε₀ → X_sub ε → ℝ → ℝ → ℝ :=
    fun ε hε0 hε1 ψ ξ a ↦ quantMapXiScale ι_dom ι_cod (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1)
      (quantLinDeriv (Φ n) ε) (quantHessian (Φ n) ε) (ω₀ ε)
      (inner ℝ (ι_cod (quantLinDeriv (Φ n) ε (ω₀ ε) (ν₁ ε))) (ι_dom (μ₁ ε))) (ν₁ ε) ψ ξ a
  let hbnds := fun ε (hε0 : 0 < ε) (hε1 : ε < ε₀) ↦ quantMapScale_bounds ι_dom ι_cod
    (mkLinv ε hε0 hε1) (mkProjY ε hε0 hε1) (quantLinDeriv (Φ n) ε) (quantHessian (Φ n) ε)
    hb₀ hMν hKA hKALip hKB hKBLip hC_n.le (by dsimp [C_proj]; positivity) (norm_nonneg _) hδ_tr
    (hν₁_bound ε hε0 hε1) (hA0_n ε hε0 hε1) (hALip_n ε hε0 hε1) (hB_n ε hε0 hε1)
    (hBLip_n ε hε0 hε1) (fun η ↦ (Classical.choose_spec (h_eqv_at ε hε0 hε1)).2 η)
    (hmkProjY_norm ε hε0 hε1) le_rfl (h_transv ε hε0 hε1) (hμ₁_norm ε hε0 hε1).le
  obtain ⟨a_n, ha_n, r_n, hr_n, C_sol, hC_sol, L_sol, hL_sol, ψ_sub, ξ, hr_n_le, hbranch⟩ :=
    prod_contraction_solve (fun ε ↦ completeSpace_quantXInfty ι_dom (ι_dom (ν₁ ε)) (ι_dom (ν₂ ε)))
      hb₀ hMν (by positivity) (by positivity) (by positivity) (by positivity) Psi Xi
      (fun ε hε0 hε1 ↦ (hbnds ε hε0 hε1).1) (fun ε hε0 hε1 ↦ (hbnds ε hε0 hε1).2.1)
      (fun ε hε0 hε1 ↦ (hbnds ε hε0 hε1).2.2.1) (fun ε hε0 hε1 ↦ (hbnds ε hε0 hε1).2.2.2.1)
      (fun ε hε0 hε1 ↦ (hbnds ε hε0 hε1).2.2.2.2.1) (fun ε hε0 hε1 ↦ (hbnds ε hε0 hε1).2.2.2.2.2)
  refine ⟨a_n, ha_n, r_n, hr_n, C_sol, hC_sol, L_sol, hL_sol, fun ε a ↦ (ψ_sub ε a).1, ξ, hr_n_le,
    fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨hψ0, hξ0, hsol, hlip, huniq⟩ := hbranch ε hε0 hε1
  have h_denom_ne :
      inner ℝ (ι_cod (quantLinDeriv (Φ n) ε (ω₀ ε) (ν₁ ε))) (ι_dom (μ₁ ε)) ≠ 0 := fun h0 ↦ by
    have := h_transv ε hε0 hε1; rw [h0, abs_zero] at this; linarith only [hδ_tr, this]
  refine ⟨congrArg Subtype.val hψ0, hξ0, fun a ha ↦ ?_, fun a a' ha ha' ↦ hlip a a' ha ha',
    fun a ψ' ξ' ha ha_ne hψ'_mem hψ' hξ' hΦ' ↦ ?_⟩
  · obtain ⟨hψ_fix, hξ_fix, h1, h2, h3⟩ := hsol a ha
    have hsolve := quant_fixedPoint_solves_Phib_scale ι_E ι_F ι_cod ι_dom
      (fun u ↦ (S.incl_comp_apply hρ.le (ρ_le_scaleLevel n hρ.le) u).symm)
      (S.incl_injective _) Φ₀ (Φ n) ε (ω₀ ε)
      (S.incl_comp_apply (codLevel_nonneg hρ.le) (codLevel_le_scaleLevel n hρ.le) (μ₁ ε))
      (S.incl_comp_apply (codLevel_nonneg hρ.le) (codLevel_le_scaleLevel n hρ.le) (μ₂ ε))
      (hΦ_coh ε hε0 hε1) (hd1_0 ε hε0 hε1)
      (hker_0 ε hε0 hε1) (hcoker_0 ε hε0 hε1) (h_triv_n ε hε0 hε1) (hd1_n ε hε0 hε1)
      (hd2_n ε hε0 hε1) (hc2_n ε hε0 hε1) (hdω_n ε hε0 hε1) (hcω_n ε hε0 hε1)
      (hν₁_norm ε hε0 hε1) (hμ₁_norm ε hε0 hε1) (hμ_ortho ε hε0 hε1) (hμ₂_norm ε hε0 hε1)
      h_denom_ne (hmkLinv_apply ε hε0 hε1) (h_sym ε hε0 hε1) hψ_fix hξ_fix
    exact ⟨hsolve, (ψ_sub ε a).2, h1, h2, h3⟩
  · have hLinv_inv : ∀ (ψ : X_sub ε) (η : quantXInfty ι_cod (ι_dom (μ₁ ε)) (ι_dom (μ₂ ε))),
        quantLinOp (Φ n) ε (ω₀ ε) ψ.1 = η.1 → mkLinv ε hε0 hε1 η = ψ := fun ψ η hL ↦ by
      have he : mkEquiv ε hε0 hε1 ψ = η :=
        Subtype.ext (((Classical.choose_spec (h_eqv_at ε hε0 hε1)).1 ψ).trans hL)
      exact (congrArg (mkEquiv ε hε0 hε1).symm he.symm).trans
        ((mkEquiv ε hε0 hε1).symm_apply_apply ψ)
    have hproj_eq : ∀ η : quantXInfty ι_cod (ι_dom (μ₁ ε)) (ι_dom (μ₂ ε)),
        mkProjY ε hε0 hε1 η.1 = η := fun η ↦ Subtype.ext <| by
      have hm := (mem_quantXInfty ι_cod (ι_dom (μ₁ ε)) (ι_dom (μ₂ ε)) η.1).1 η.2
      change (mkProjY ε hε0 hε1 η.1 : X (codLevel n ρ)) = η.1
      dsimp only [mkProjY]
      rw [coe_quantProjYComplScale_apply, quantProjPiScale_apply, hm.1, hm.2, zero_smul, zero_smul,
        add_zero, sub_zero]
    obtain ⟨hψ'_fix, hξ'_fix⟩ := quant_sol_to_fixedPoint_scale ι_E ι_cod ι_dom (S.incl_injective _)
      Φ₀ (Φ n) ε (ω₀ ε) (hΦ_coh ε hε0 hε1) (hd1_0 ε hε0 hε1) (hker_0 ε hε0 hε1)
      (hcoker_0 ε hε0 hε1) (h_triv_n ε hε0 hε1) (hd1_n ε hε0 hε1) (hd2_n ε hε0 hε1)
      (hc2_n ε hε0 hε1) (hdω_n ε hε0 hε1) (hcω_n ε hε0 hε1) h_denom_ne
      (mkLinv ε hε0 hε1) hLinv_inv (mkProjY ε hε0 hε1) hproj_eq ha_ne hψ'_mem hΦ'
    obtain ⟨hpeq, hxeq⟩ := huniq a ⟨ψ', hψ'_mem⟩ ξ' ha hψ' hξ' hψ'_fix hξ'_fix
    exact ⟨congrArg Subtype.val hpeq, hxeq⟩

end ScaleBifurcation

end Papers.arxiv_2412_17733
