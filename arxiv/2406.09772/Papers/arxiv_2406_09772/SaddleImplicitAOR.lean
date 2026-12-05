module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.MonotoneAndSaddleFlow
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Implicit AOR-HB Method for Saddle-Point Problems (`AOR-HB-saddle-I`)

Formalization of `AOR-HB-saddle-I` from Jingrong Wei and Long Chen (`arXiv:2406.09772`, staged
revision `arXiv:2406.09772v2`, Section 3 Remark `eq:implicitN` and Appendix H) on real inner
product and Hilbert spaces under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Implicit coupling step & Schur complements**: `IsAORHBSaddleIStep`,
  `isAORHBSaddleIStep_iff_blockSystem`, `saddleSchurU`, `saddleSchurP`, `saddleSchurUEquiv`,
  `saddleSchurPEquiv`, `isAORHBSaddleIStep_iff_schurSolveU`, `isAORHBSaddleIStep_iff_schurSolve`,
  `aorhbSaddleISeq`, `aorhbSaddleISeq_isStep`, `saddleImplicitBlockMatrix`,
  `posDef_saddleMatrixSchurP`, `posDef_saddleMatrixSchurU`, `isUnit_saddleImplicitBlockMatrix`.
- **Coupling-norm-independent convergence (Theorem H.1)**: `saddleImplicitAlpha`,
  `saddleImplicitBregman`, `saddleImplicitModifiedLyapunov`, `saddleImplicit_correctionIE`,
  `saddleImplicitLyapunov_cross_bounds`, `saddleImplicitModifiedLyapunov_bounds`,
  `saddleImplicitModifiedLyapunov_diff_eq`, `aorhb_saddleI_modified_lyapunov_one_step_decay`,
  `thm_convergence_rate_of_aorhb_saddleI_with_step`, `thm_convergence_rate_of_aorhb_saddleI`,
  `thm_convergence_rate_of_aorhb_saddleI_hilbert`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`):
- Section 3, Remark 3.1 (Eq. (26), lines 633–646):
  `isAORHBSaddleIStep_iff_schurSolve`, `isAORHBSaddleIStep_iff_schurSolveU`,
  `isUnit_saddleImplicitBlockMatrix`.
- Appendix H (Algorithm 4, Theorem H.1, Eqs. (70)–(71), lines 2053–2110):
  `aorhbSaddleISeq`, `saddleImplicitModifiedLyapunov`,
  `thm_convergence_rate_of_aorhb_saddleI`, `thm_convergence_rate_of_aorhb_saddleI_hilbert`.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2406_09772

section Helpers
private lemma abs_mul_inner_sub_grad_le_r {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L α r : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α) (hr0 : 0 < r)
    (hr : r ≤ Real.sqrt (μ / L)) {h : E → ℝ} {gradh : E → E} (hh : StrongConvexOn univ μ h)
    (hsmooth : TauCeti.HasLipschitzGrad L h gradh) (x₀ y₀ x₁ y₁ : E) :
    |α * ⟪y₁ - y₀, gradh x₁ - gradh x₀⟫_ℝ| ≤
      (α / r) * (bregmanDivergence h x₀ x₁ + (μ / 2) * ‖y₀ - y₁‖ ^ 2) := by
  let b := bregmanDivergence h x₀ x₁; let n := ‖y₀ - y₁‖ ^ 2; let s := Real.sqrt (L / μ)
  have hb_nn : 0 ≤ b := (by positivity : 0 ≤ (μ / 2) * ‖x₁ - x₀‖ ^ 2).trans
    (half_mul_norm_sub_sq_le_bregmanDivergence hh (hsmooth.hasFDerivAt x₁) x₀)
  have hgb := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence hL
    (hh.convexOn (fun _ ↦ by positivity)) hsmooth x₁ x₀
  rw [norm_sub_rev (gradh x₁) (gradh x₀)] at hgb
  have hcs0 := abs_real_inner_le_norm (y₁ - y₀) (gradh x₁ - gradh x₀)
  rw [norm_sub_rev y₁ y₀, norm_sub_rev (gradh x₁) (gradh x₀)] at hcs0
  have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hcs0; rw [sq_abs, mul_pow] at h1
  have h2 : ‖gradh x₀ - gradh x₁‖ ^ 2 ≤ L * (2 * b) := by
    have hm := mul_le_mul_of_nonneg_left hgb (by positivity : 0 ≤ 2 * L)
    linarith [show 2 * L * (1 / (2 * L) * ‖gradh x₀ - gradh x₁‖ ^ 2) =
      ‖gradh x₀ - gradh x₁‖ ^ 2 by field_simp]
  have hcs : ⟪y₁ - y₀, gradh x₁ - gradh x₀⟫_ℝ ^ 2 ≤ (2 * b) * (L * n) := by
    nlinarith [sq_nonneg n]
  have hinv : s = 1 / Real.sqrt (μ / L) := by
    dsimp [s]; rw [Real.sqrt_div hL.le, Real.sqrt_div hμ.le, one_div_div]
  have hL_eq : L = s ^ 2 * μ := by rw [Real.sq_sqrt (div_pos hL hμ).le, div_mul_cancel₀ _ hμ.ne']
  have hprod : (2 * |⟪y₁ - y₀, gradh x₁ - gradh x₀⟫_ℝ|) ^ 2 ≤ (s * (2 * b + μ * n)) ^ 2 := by
    rw [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num]
    nlinarith [sq_nonneg (s * (2 * b) - s * (μ * n)), show 4 * (2 * b * (L * n)) =
      4 * ((s * (2 * b)) * (s * (μ * n))) by rw [hL_eq]; ring]
  have habs : 2 * |⟪y₁ - y₀, gradh x₁ - gradh x₀⟫_ℝ| ≤
      (1 / Real.sqrt (μ / L)) * (2 * b + μ * n) := by
    rw [← hinv]; exact (sq_le_sq₀ (by positivity) (by positivity)).mp hprod
  have h2a : 2 * |α * ⟪y₁ - y₀, gradh x₁ - gradh x₀⟫_ℝ| ≤
      (α / Real.sqrt (μ / L)) * (2 * b + μ * n) := by
    have hmul := mul_le_mul_of_nonneg_left habs hα; rw [abs_mul, abs_of_nonneg hα]
    linarith [show α * (1 / Real.sqrt (μ / L) * (2 * b + μ * n)) =
      (α / Real.sqrt (μ / L)) * (2 * b + μ * n) by ring]
  have hle := h2a.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hα hr0 hr)
    (by positivity))
  linarith [show (α / r) * (2 * b + μ * n) = 2 * ((α / r) * (b + (μ / 2) * n)) by ring]

private lemma bregman_diff_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {gradh : E → E} {xs x₀ x₁ : E} (hxs : HasFDerivAt h (innerSL ℝ (gradh xs)) xs)
    (hx₁ : HasFDerivAt h (innerSL ℝ (gradh x₁)) x₁) :
    bregmanDivergence h x₁ xs - bregmanDivergence h x₀ xs =
      ⟪gradh x₁ - gradh xs, x₁ - x₀⟫_ℝ - bregmanDivergence h x₀ x₁ := by
  have h1 : ⟪gradh xs, x₁ - xs⟫_ℝ - ⟪gradh xs, x₀ - xs⟫_ℝ = ⟪gradh xs, x₁ - x₀⟫_ℝ := by
    rw [← inner_sub_right, show (x₁ - xs) - (x₀ - xs) = x₁ - x₀ by abel]
  have h2 : ⟪gradh x₁, x₀ - x₁⟫_ℝ = -⟪gradh x₁, x₁ - x₀⟫_ℝ := by
    rw [show x₀ - x₁ = -(x₁ - x₀) by abel, inner_neg_right]
  rw [bregmanDivergence_eq_sub_inner hxs x₁, bregmanDivergence_eq_sub_inner hxs x₀,
    bregmanDivergence_eq_sub_inner hx₁ x₀, inner_sub_left]; linarith

private lemma half_norm_diff_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (xs y₀ y₁ : E) : (μ / 2) * (‖y₁ - xs‖ ^ 2 - ‖y₀ - xs‖ ^ 2) =
      μ * ⟪y₁ - xs, y₁ - y₀⟫_ℝ - (μ / 2) * ‖y₀ - y₁‖ ^ 2 := by
  rw [show y₀ - xs = (y₁ - xs) - (y₁ - y₀) by abel, norm_sub_sq_real (y₁ - xs) (y₁ - y₀),
    norm_sub_rev y₁ y₀]; ring

private lemma inner_cross_diff_implicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g₁ g₀ v₁ v₀ : E) :
    ⟪g₁, v₁⟫_ℝ - ⟪g₀, v₀⟫_ℝ = ⟪g₁, v₁ - v₀⟫_ℝ + ⟪v₁, g₁ - g₀⟫_ℝ - ⟪v₁ - v₀, g₁ - g₀⟫_ℝ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_comm v₁ g₁, real_inner_comm v₀ g₁,
    real_inner_comm v₀ g₀]; ring

private lemma smul_add_iff_correction {M : Type*} [AddCommGroup M] [Module ℝ M]
    (α : ℝ) (u₁ u₀ v₁ v₀ : M) :
    (1 + α) • u₁ = u₀ + α • v₀ ↔ u₁ - u₀ = α • (v₁ - u₁) - α • (v₁ - v₀) :=
  ⟨fun h ↦ by calc u₁ - u₀ = (1 + α) • u₁ - u₀ - α • u₁ := by module
      _ = α • (v₁ - u₁) - α • (v₁ - v₀) := by rw [h]; module,
   fun h ↦ by calc (1 + α) • u₁ = u₀ + (u₁ - u₀) + α • u₁ := by module
      _ = u₀ + α • v₀ := by rw [h]; module⟩

private lemma smul_vel_iff_correction {M : Type*} [AddCommGroup M] [Module ℝ M]
    (μ α : ℝ) (v₁ v₀ u₁ g₁ g₀ b₁ : M) :
    (1 + α) • v₁ = v₀ + α • u₁ - (α / μ) • ((2 : ℝ) • g₁ - g₀ + b₁) ↔
      v₁ - v₀ = α • (u₁ - v₁ - μ⁻¹ • (g₁ + b₁)) - α • (μ⁻¹ • (g₁ - g₀)) := by
  rw [div_eq_mul_inv]; constructor <;> intro h
  · calc v₁ - v₀ = (1 + α) • v₁ - v₀ - α • v₁ := by module
      _ = _ := by rw [h]; simp only [smul_sub, smul_add, smul_smul]; module
  · calc (1 + α) • v₁ = v₀ + (v₁ - v₀) + α • v₁ := by module
      _ = _ := by rw [h]; simp only [smul_sub, smul_add, smul_smul]; module

private lemma coupled_eq_iff_schur {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s c₁ c₂ d : ℝ} (hs : s ≠ 0) (hc : c₁ * c₂ = d)
    (T₁ : E →L[ℝ] F) (T₂ : F →L[ℝ] E) {e : E ≃L[ℝ] E} (he : ∀ x, e x = s ^ 2 • x + d • T₂ (T₁ x))
    (x r₁ : E) (y r₂ : F) :
    (s • x + c₁ • T₂ y = r₁ ∧ -(c₂ • T₁ x) + s • y = r₂) ↔
      (x = e.symm (s • r₁ - c₁ • T₂ r₂) ∧ y = s⁻¹ • (r₂ + c₂ • T₁ x)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y = s⁻¹ • (r₂ + c₂ • T₁ x) := by rw [eq_inv_smul_iff₀ hs, ← h2]; abel
    have hsc := congrArg (s • ·) h1; have hT := congrArg (fun z ↦ c₁ • T₂ z) h2
    simp only [smul_add, map_add, map_neg, map_smul, smul_neg, smul_smul, hc] at hsc hT
    have hcomb := congrArg₂ (· - ·) hsc hT; rw [← pow_two, mul_comm s c₁] at hcomb
    have hx : e x = s • r₁ - c₁ • T₂ r₂ := by rw [he, ← hcomb]; abel
    exact ⟨by rw [← hx, e.symm_apply_apply], hy⟩
  · rintro ⟨hx, hy⟩
    let xN := e.symm (s • r₁ - c₁ • T₂ r₂); change x = xN at hx
    refine ⟨smul_right_injective E hs ?_, by rw [hy, smul_inv_smul₀ hs]; abel⟩
    dsimp only; rw [hy, hx, smul_add, map_smul, smul_comm c₁ s⁻¹ _, smul_inv_smul₀ hs, map_add,
      map_smul, smul_add, smul_smul, smul_smul, hc, ← pow_two]
    calc s ^ 2 • xN + (c₁ • T₂ r₂ + d • T₂ (T₁ xN)) = e xN + c₁ • T₂ r₂ := by rw [he]; abel
      _ = s • r₁ := by rw [e.apply_symm_apply, sub_add_cancel]

private lemma geom_decay_of_step_implicit {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m : ℕ, u (m + 1) - u m ≤ -c * u (m + 1)) : ∀ k : ℕ, u k ≤ (1 / (1 + c)) ^ k * u 0
  | 0 => by simp
  | m + 1 => by
    have hpos : 0 < 1 + c := by positivity
    have ih := geom_decay_of_step_implicit hc h m
    have hstep : u (m + 1) ≤ (1 / (1 + c)) * u m := by
      calc u (m + 1) = (1 / (1 + c)) * ((1 + c) * u (m + 1)) := by field_simp
        _ ≤ (1 / (1 + c)) * u m := mul_le_mul_of_nonneg_left (by linarith [h m]) (by positivity)
    rw [pow_succ', mul_assoc]; exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))
end Helpers

section StepAndBlockDefs
variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Single step of the implicit-coupling `AOR-HB-saddle-I` method. -/
def IsAORHBSaddleIStep (μf μg α : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) : Prop :=
  u (k + 1) = (1 + α)⁻¹ • (u k + α • v k) ∧ p (k + 1) = (1 + α)⁻¹ • (p k + α • q k) ∧
  v (k + 1) = (1 + α)⁻¹ • (v k + α • u (k + 1) -
    (α / μf) • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k) + Bstar (q (k + 1)))) ∧
  q (k + 1) = (1 + α)⁻¹ • (q k + α • p (k + 1) -
    (α / μg) • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k) - B (v (k + 1))))
/-- Definitional formula for `IsAORHBSaddleIStep`. -/
theorem isAORHBSaddleIStep_def (μf μg α : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) :
    IsAORHBSaddleIStep μf μg α gradf gradg B Bstar u v p q k =
      (u (k + 1) = (1 + α)⁻¹ • (u k + α • v k) ∧ p (k + 1) = (1 + α)⁻¹ • (p k + α • q k) ∧
      v (k + 1) = (1 + α)⁻¹ • (v k + α • u (k + 1) -
        (α / μf) • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k) + Bstar (q (k + 1)))) ∧
      q (k + 1) = (1 + α)⁻¹ • (q k + α • p (k + 1) -
        (α / μg) • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k) - B (v (k + 1))))) := rfl

/-- Equivalence between `IsAORHBSaddleIStep` and the coupled `2 × 2` block velocity system. -/
theorem isAORHBSaddleIStep_iff_blockSystem {μf μg α : ℝ} (h1α : 1 + α ≠ 0) (gradf : U → U)
    (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) :
    IsAORHBSaddleIStep μf μg α gradf gradg B Bstar u v p q k ↔
      u (k + 1) = (1 + α)⁻¹ • (u k + α • v k) ∧ p (k + 1) = (1 + α)⁻¹ • (p k + α • q k) ∧
      (1 + α) • v (k + 1) + (α / μf) • Bstar (q (k + 1)) =
        v k + α • u (k + 1) - (α / μf) • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k)) ∧
      -((α / μg) • B (v (k + 1))) + (1 + α) • q (k + 1) =
        q k + α • p (k + 1) - (α / μg) • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k)) := by
  rw [isAORHBSaddleIStep_def, and_congr_right_iff]; intro _; rw [and_congr_right_iff]; intro _
  rw [eq_inv_smul_iff₀ h1α, eq_inv_smul_iff₀ h1α]
  exact and_congr
    ⟨fun hv ↦ by rw [hv, smul_add]; module, fun hv ↦ by
      calc (1 + α) • v (k + 1) = ((1 + α) • v (k + 1) + (α / μf) • Bstar (q (k + 1))) -
          (α / μf) • Bstar (q (k + 1)) := by module
        _ = _ := by rw [hv, smul_add]; module⟩
    ⟨fun hq ↦ by rw [hq, smul_sub]; module, fun hq ↦ by
      calc (1 + α) • q (k + 1) = (-((α / μg) • B (v (k + 1))) + (1 + α) • q (k + 1)) +
          (α / μg) • B (v (k + 1)) := by module
        _ = _ := by rw [hq, smul_sub]; module⟩

/-- Primal Schur-complement continuous linear operator on `U`. -/
def saddleSchurU (μf μg α : ℝ) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) : U →L[ℝ] U :=
  (1 + α) ^ 2 • ContinuousLinearMap.id ℝ U + (α ^ 2 / (μf * μg)) • (Bstar.comp B)
/-- Pointwise evaluation of `saddleSchurU`. -/
@[simp, grind =] theorem saddleSchurU_apply (μf μg α : ℝ) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u : U) :
    saddleSchurU μf μg α B Bstar u = (1 + α) ^ 2 • u + (α ^ 2 / (μf * μg)) • Bstar (B u) := rfl

/-- Dual Schur-complement continuous linear operator on `P`. -/
def saddleSchurP (μf μg α : ℝ) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) : P →L[ℝ] P :=
  (1 + α) ^ 2 • ContinuousLinearMap.id ℝ P + (α ^ 2 / (μf * μg)) • (B.comp Bstar)
/-- Pointwise evaluation of `saddleSchurP`. -/
@[simp, grind =] theorem saddleSchurP_apply (μf μg α : ℝ) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (p : P) :
    saddleSchurP μf μg α B Bstar p = (1 + α) ^ 2 • p + (α ^ 2 / (μf * μg)) • B (Bstar p) := rfl
end StepAndBlockDefs

section HilbertSchurSolve
variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Continuous bilinear form `fun u₁ u₂ ↦ ⟪saddleSchurU μf μg α B Bstar u₁, u₂⟫_ℝ` on `U`. -/
def saddleSchurUBilin (μf μg α : ℝ) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) : U →L[ℝ] U →L[ℝ] ℝ :=
  (innerSL ℝ (E := U)).comp (saddleSchurU μf μg α B Bstar)
/-- Pointwise evaluation of `saddleSchurUBilin`. -/
@[simp, grind =] theorem saddleSchurUBilin_apply (μf μg α : ℝ) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u₁ u₂ : U) :
    saddleSchurUBilin μf μg α B Bstar u₁ u₂ = ⟪saddleSchurU μf μg α B Bstar u₁, u₂⟫_ℝ := rfl

/-- Continuous bilinear form `fun p₁ p₂ ↦ ⟪saddleSchurP μf μg α B Bstar p₁, p₂⟫_ℝ` on `P`. -/
def saddleSchurPBilin (μf μg α : ℝ) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) : P →L[ℝ] P →L[ℝ] ℝ :=
  (innerSL ℝ (E := P)).comp (saddleSchurP μf μg α B Bstar)
/-- Pointwise evaluation of `saddleSchurPBilin`. -/
@[simp, grind =] theorem saddleSchurPBilin_apply (μf μg α : ℝ) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (p₁ p₂ : P) :
    saddleSchurPBilin μf μg α B Bstar p₁ p₂ = ⟪saddleSchurP μf μg α B Bstar p₁, p₂⟫_ℝ := rfl

/-- Coercivity of `saddleSchurUBilin` with constant `(1 + α) ^ 2 > 0`. -/
theorem isCoercive_saddleSchurUBilin {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (h1α : 1 + α ≠ 0) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) :
    IsCoercive (saddleSchurUBilin μf μg α B Bstar) := by
  refine ⟨(1 + α) ^ 2, sq_pos_of_ne_zero h1α, fun u ↦ ?_⟩
  have hgram : 0 ≤ ⟪Bstar (B u), u⟫_ℝ := by
    rw [real_inner_comm, ← hB u (B u)]; exact real_inner_self_nonneg
  simp only [saddleSchurUBilin_apply, saddleSchurU_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← sq, mul_assoc]
  linarith [mul_nonneg (by positivity : 0 ≤ α ^ 2 / (μf * μg)) hgram]

/-- Coercivity of `saddleSchurPBilin` with constant `(1 + α) ^ 2 > 0`. -/
theorem isCoercive_saddleSchurPBilin {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (h1α : 1 + α ≠ 0) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) :
    IsCoercive (saddleSchurPBilin μf μg α B Bstar) := by
  refine ⟨(1 + α) ^ 2, sq_pos_of_ne_zero h1α, fun p ↦ ?_⟩
  have hgram : 0 ≤ ⟪B (Bstar p), p⟫_ℝ := by rw [hB]; exact real_inner_self_nonneg
  simp only [saddleSchurPBilin_apply, saddleSchurP_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← sq, mul_assoc]
  linarith [mul_nonneg (by positivity : 0 ≤ α ^ 2 / (μf * μg)) hgram]

section CompleteU
variable [CompleteSpace U]

/-- Lax–Milgram continuous linear equivalence for `saddleSchurU` on Hilbert space `U`. -/
def saddleSchurUEquiv {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 1 + α ≠ 0)
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) : U ≃L[ℝ] U :=
  (isCoercive_saddleSchurUBilin hμf hμg h1α hB).continuousLinearEquivOfBilin
/-- Forward application of `saddleSchurUEquiv` equals `saddleSchurU`. -/
@[simp] theorem saddleSchurUEquiv_apply {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (h1α : 1 + α ≠ 0) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (u : U) :
    saddleSchurUEquiv hμf hμg h1α hB u = saddleSchurU μf μg α B Bstar u :=
  ext_inner_right ℝ
    ((isCoercive_saddleSchurUBilin hμf hμg h1α hB).continuousLinearEquivOfBilin_apply u)

/-- Primal Schur-complement solve characterization via `saddleSchurUEquiv`. -/
theorem isAORHBSaddleIStep_iff_schurSolveU {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (h1α : 1 + α ≠ 0) (gradf : U → U) (gradg : P → P) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) :
    IsAORHBSaddleIStep μf μg α gradf gradg B Bstar u v p q k ↔
      let ru := v k + α • u (k + 1) - (α / μf) • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k))
      let rp := q k + α • p (k + 1) - (α / μg) • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k))
      u (k + 1) = (1 + α)⁻¹ • (u k + α • v k) ∧ p (k + 1) = (1 + α)⁻¹ • (p k + α • q k) ∧
      v (k + 1) = (saddleSchurUEquiv hμf hμg h1α hB).symm ((1 + α) • ru - (α / μf) • Bstar rp) ∧
      q (k + 1) = (1 + α)⁻¹ • (rp + (α / μg) • B (v (k + 1))) := by
  rw [isAORHBSaddleIStep_iff_blockSystem h1α, and_congr_right_iff]; intro _
  rw [and_congr_right_iff]; intro _
  exact coupled_eq_iff_schur h1α (by rw [div_mul_div_comm, ← sq]) B Bstar
    (saddleSchurUEquiv_apply hμf hμg h1α hB) (v (k + 1)) _ (q (k + 1)) _
end CompleteU

section CompleteP
variable [CompleteSpace P]

/-- Lax–Milgram continuous linear equivalence for `saddleSchurP` on Hilbert space `P`. -/
def saddleSchurPEquiv {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 1 + α ≠ 0)
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) : P ≃L[ℝ] P :=
  (isCoercive_saddleSchurPBilin hμf hμg h1α hB).continuousLinearEquivOfBilin
/-- Forward application of `saddleSchurPEquiv` equals `saddleSchurP`. -/
@[simp] theorem saddleSchurPEquiv_apply {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (h1α : 1 + α ≠ 0) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (p : P) :
    saddleSchurPEquiv hμf hμg h1α hB p = saddleSchurP μf μg α B Bstar p :=
  ext_inner_right ℝ
    ((isCoercive_saddleSchurPBilin hμf hμg h1α hB).continuousLinearEquivOfBilin_apply p)

/-- Dual Schur-complement solve characterization via `saddleSchurPEquiv`. -/
theorem isAORHBSaddleIStep_iff_schurSolve {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (h1α : 1 + α ≠ 0) (gradf : U → U) (gradg : P → P) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) :
    IsAORHBSaddleIStep μf μg α gradf gradg B Bstar u v p q k ↔
      let ru := v k + α • u (k + 1) - (α / μf) • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k))
      let rp := q k + α • p (k + 1) - (α / μg) • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k))
      u (k + 1) = (1 + α)⁻¹ • (u k + α • v k) ∧ p (k + 1) = (1 + α)⁻¹ • (p k + α • q k) ∧
      q (k + 1) = (saddleSchurPEquiv hμf hμg h1α hB).symm ((1 + α) • rp + (α / μg) • B ru) ∧
      v (k + 1) = (1 + α)⁻¹ • (ru - (α / μf) • Bstar (q (k + 1))) := by
  rw [isAORHBSaddleIStep_iff_blockSystem h1α, and_congr_right_iff]; intro _
  rw [and_congr_right_iff]; intro _
  let ru := v k + α • u (k + 1) - (α / μf) • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k))
  let rp := q k + α • p (k + 1) - (α / μg) • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k))
  have hmul : (-(α / μg)) * (-(α / μf)) = α ^ 2 / (μf * μg) := by
    rw [neg_mul_neg, div_mul_div_comm, ← sq, mul_comm μg μf]
  have h := coupled_eq_iff_schur h1α hmul Bstar B
    (saddleSchurPEquiv_apply hμf hμg h1α hB) (q (k + 1)) rp (v (k + 1)) ru
  simp only [neg_smul, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm ((1 + α) • q (k + 1)),
    add_comm (_ • Bstar _)] at h
  exact and_comm.trans h

/-- Constructive iterate sequence generated by the implicit-coupling `AOR-HB-saddle-I` method. -/
def aorhbSaddleISeq {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 1 + α ≠ 0)
    (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (u₀ v₀ : U) (p₀ q₀ : P) :
    ℕ → (U × U) × (P × P)
  | 0 => ((u₀, v₀), (p₀, q₀))
  | k + 1 =>
    let c := aorhbSaddleISeq hμf hμg h1α gradf gradg B Bstar hB u₀ v₀ p₀ q₀ k
    let uN := (1 + α)⁻¹ • (c.1.1 + α • c.1.2); let pN := (1 + α)⁻¹ • (c.2.1 + α • c.2.2)
    let ru := c.1.2 + α • uN - (α / μf) • ((2 : ℝ) • gradf uN - gradf c.1.1)
    let rp := c.2.2 + α • pN - (α / μg) • ((2 : ℝ) • gradg pN - gradg c.2.1)
    let qN := (saddleSchurPEquiv hμf hμg h1α hB).symm ((1 + α) • rp + (α / μg) • B ru)
    ((uN, (1 + α)⁻¹ • (ru - (α / μf) • Bstar qN)), (pN, qN))
/-- Base value of `aorhbSaddleISeq`. -/
@[simp, grind =] theorem aorhbSaddleISeq_zero {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (h1α : 1 + α ≠ 0) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (u₀ v₀ : U) (p₀ q₀ : P) :
    aorhbSaddleISeq hμf hμg h1α gradf gradg B Bstar hB u₀ v₀ p₀ q₀ 0 = ((u₀, v₀), (p₀, q₀)) := rfl
/-- `aorhbSaddleISeq` satisfies `IsAORHBSaddleIStep` at every step `k : ℕ`. -/
theorem aorhbSaddleISeq_isStep {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 1 + α ≠ 0)
    (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (u₀ v₀ : U) (p₀ q₀ : P) (k : ℕ) :
    IsAORHBSaddleIStep μf μg α gradf gradg B Bstar
      (fun j ↦ (aorhbSaddleISeq hμf hμg h1α gradf gradg B Bstar hB u₀ v₀ p₀ q₀ j).1.1)
      (fun j ↦ (aorhbSaddleISeq hμf hμg h1α gradf gradg B Bstar hB u₀ v₀ p₀ q₀ j).1.2)
      (fun j ↦ (aorhbSaddleISeq hμf hμg h1α gradf gradg B Bstar hB u₀ v₀ p₀ q₀ j).2.1)
      (fun j ↦ (aorhbSaddleISeq hμf hμg h1α gradf gradg B Bstar hB u₀ v₀ p₀ q₀ j).2.2) k :=
  (isAORHBSaddleIStep_iff_schurSolve hμf hμg h1α gradf gradg hB _ _ _ _ k).mpr
    ⟨rfl, rfl, rfl, rfl⟩
end CompleteP
end HilbertSchurSolve

section MatrixSchurComplement
variable {κ ι : Type*}

/-- Implicit velocity `2 × 2` block matrix for finite-dimensional coupling `B`. -/
def saddleImplicitBlockMatrix [DecidableEq κ] [DecidableEq ι] (μf μg α : ℝ)
    (B : Matrix ι κ ℝ) : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
  fromBlocks ((1 + α) • (1 : Matrix κ κ ℝ)) ((α / μf) • Bᵀ) (-(α / μg) • B)
    ((1 + α) • (1 : Matrix ι ι ℝ))
/-- Dual Schur complement `(1 + α) • 1 + (α ^ 2 / ((1 + α) * μf * μg)) • (B * Bᵀ)`. -/
def saddleMatrixSchurP [Fintype κ] [DecidableEq ι] (μf μg α : ℝ) (B : Matrix ι κ ℝ) :
    Matrix ι ι ℝ := (1 + α) • (1 : Matrix ι ι ℝ) + (α ^ 2 / ((1 + α) * μf * μg)) • (B * Bᵀ)
/-- Primal Schur complement `(1 + α) • 1 + (α ^ 2 / ((1 + α) * μf * μg)) • (Bᵀ * B)`. -/
def saddleMatrixSchurU [Fintype ι] [DecidableEq κ] (μf μg α : ℝ) (B : Matrix ι κ ℝ) :
    Matrix κ κ ℝ := (1 + α) • (1 : Matrix κ κ ℝ) + (α ^ 2 / ((1 + α) * μf * μg)) • (Bᵀ * B)

/-- Positive definiteness of `saddleMatrixSchurP`. -/
theorem posDef_saddleMatrixSchurP [Fintype κ] [Finite ι] [DecidableEq ι] {μf μg α : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 0 < 1 + α) (B : Matrix ι κ ℝ) :
    (saddleMatrixSchurP μf μg α B).PosDef := by
  have := Fintype.ofFinite ι
  have hBB : (B * Bᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
  exact (PosDef.one.smul h1α).add_posSemidef (hBB.smul (by positivity))
/-- Positive definiteness of `saddleMatrixSchurU`. -/
theorem posDef_saddleMatrixSchurU [Finite κ] [Fintype ι] [DecidableEq κ] {μf μg α : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 0 < 1 + α) (B : Matrix ι κ ℝ) :
    (saddleMatrixSchurU μf μg α B).PosDef := by
  have := Fintype.ofFinite κ
  have hBB : (Bᵀ * B).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  exact (PosDef.one.smul h1α).add_posSemidef (hBB.smul (by positivity))

/-- Invertibility (`IsUnit`) of `saddleMatrixSchurP`. -/
theorem isUnit_saddleMatrixSchurP [Fintype κ] [Fintype ι] [DecidableEq ι] {μf μg α : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 0 < 1 + α) (B : Matrix ι κ ℝ) :
    IsUnit (saddleMatrixSchurP μf μg α B) := (posDef_saddleMatrixSchurP hμf hμg h1α B).isUnit
/-- Invertibility (`IsUnit`) of `saddleMatrixSchurU`. -/
theorem isUnit_saddleMatrixSchurU [Fintype κ] [Fintype ι] [DecidableEq κ] {μf μg α : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 0 < 1 + α) (B : Matrix ι κ ℝ) :
    IsUnit (saddleMatrixSchurU μf μg α B) := (posDef_saddleMatrixSchurU hμf hμg h1α B).isUnit

/-- Invertibility (`IsUnit`) of `saddleImplicitBlockMatrix μf μg α B`. -/
theorem isUnit_saddleImplicitBlockMatrix [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (h1α : 0 < 1 + α) (B : Matrix ι κ ℝ) :
    IsUnit (saddleImplicitBlockMatrix μf μg α B) := by
  have hmul1 : ((1 + α)⁻¹ • (1 : Matrix κ κ ℝ)) * ((1 + α) • (1 : Matrix κ κ ℝ)) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ h1α.ne', one_smul, Matrix.mul_one]
  let : Invertible ((1 + α) • (1 : Matrix κ κ ℝ)) := invertibleOfLeftInverse _ _ hmul1
  change IsUnit (fromBlocks _ _ _ _); rw [isUnit_fromBlocks_iff_of_invertible₁₁]
  have h1ne : 1 + α ≠ 0 := h1α.ne'
  have hc : -(α / μf * ((1 + α)⁻¹ * -(α / μg))) = α ^ 2 / ((1 + α) * μf * μg) := by field_simp
  rw [invOf_eq_left_inv hmul1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul, hc]; exact isUnit_saddleMatrixSchurP hμf hμg h1α B
end MatrixSchurComplement

section SaddleImplicitConvergence

/-- Implicit-coupling step size `α = min (√(μf / Lf)) (√(μg / Lg))`. -/
def saddleImplicitAlpha (μf Lf μg Lg : ℝ) : ℝ := min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))
/-- Definitional formula for `saddleImplicitAlpha`. -/
theorem saddleImplicitAlpha_def (μf Lf μg Lg : ℝ) :
    saddleImplicitAlpha μf Lf μg Lg = min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) := rfl
/-- Positivity of `saddleImplicitAlpha` when `0 < μf, Lf, μg, Lg`. -/
theorem saddleImplicitAlpha_pos {μf Lf μg Lg : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf) (hμg : 0 < μg)
    (hLg : 0 < Lg) : 0 < saddleImplicitAlpha μf Lf μg Lg :=
  lt_min (Real.sqrt_pos.mpr (div_pos hμf hLf)) (Real.sqrt_pos.mpr (div_pos hμg hLg))

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Bregman Lyapunov divergence `D_ℰ((u₀, v₀, p₀, q₀), (u₁, v₁, p₁, q₁))`. -/
def saddleImplicitBregman (μf μg : ℝ) (f : U → ℝ) (g : P → ℝ) (u₀ v₀ : U) (p₀ q₀ : P)
    (u₁ v₁ : U) (p₁ q₁ : P) : ℝ :=
  bregmanDivergence f u₀ u₁ + bregmanDivergence g p₀ p₁ +
    (μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2
/-- Definitional formula for `saddleImplicitBregman`. -/
theorem saddleImplicitBregman_def (μf μg : ℝ) (f : U → ℝ) (g : P → ℝ) (u₀ v₀ : U) (p₀ q₀ : P)
    (u₁ v₁ : U) (p₁ q₁ : P) : saddleImplicitBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁ =
      bregmanDivergence f u₀ u₁ + bregmanDivergence g p₀ p₁ +
        (μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2 := rfl

/-- Modified Lyapunov functional without coupling cross-term for `AOR-HB-saddle-I`. -/
def saddleImplicitModifiedLyapunov (μf μg α : ℝ) (f : U → ℝ) (g : P → ℝ) (gradf : U → U)
    (gradg : P → P) (uStar : U) (pStar : P) (u v : U) (p q : P) : ℝ :=
  saddleLyapunov μf μg f g uStar pStar u v p q +
    α * (⟪gradf u - gradf uStar, v - uStar⟫_ℝ + ⟪gradg p - gradg pStar, q - pStar⟫_ℝ)
/-- Definitional formula for `saddleImplicitModifiedLyapunov`. -/
theorem saddleImplicitModifiedLyapunov_def (μf μg α : ℝ) (f : U → ℝ) (g : P → ℝ) (gradf : U → U)
    (gradg : P → P) (uStar : U) (pStar : P) (u v : U) (p q : P) :
    saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar u v p q =
      saddleLyapunov μf μg f g uStar pStar u v p q +
        α * (⟪gradf u - gradf uStar, v - uStar⟫_ℝ + ⟪gradg p - gradg pStar, q - pStar⟫_ℝ) := rfl

/-- Implicit-Euler correction identity without coupling error for `AOR-HB-saddle-I`. -/
theorem saddleImplicit_correctionIE {μf μg α : ℝ} (h1α : 1 + α ≠ 0) (gradf : U → U)
    (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) :
    IsAORHBSaddleIStep μf μg α gradf gradg B Bstar u v p q k ↔
      u (k + 1) - u k = α • (v (k + 1) - u (k + 1)) - α • (v (k + 1) - v k) ∧
      p (k + 1) - p k = α • (q (k + 1) - p (k + 1)) - α • (q (k + 1) - q k) ∧
      v (k + 1) - v k =
        α • (u (k + 1) - v (k + 1) - μf⁻¹ • (gradf (u (k + 1)) + Bstar (q (k + 1)))) -
          α • (μf⁻¹ • (gradf (u (k + 1)) - gradf (u k))) ∧
      q (k + 1) - q k =
        α • (p (k + 1) - q (k + 1) - μg⁻¹ • (gradg (p (k + 1)) - B (v (k + 1)))) -
          α • (μg⁻¹ • (gradg (p (k + 1)) - gradg (p k))) := by
  rw [isAORHBSaddleIStep_def, eq_inv_smul_iff₀ h1α, eq_inv_smul_iff₀ h1α,
    eq_inv_smul_iff₀ h1α, eq_inv_smul_iff₀ h1α]
  have h4 := smul_vel_iff_correction μg α (q (k + 1)) (q k) (p (k + 1))
    (gradg (p (k + 1))) (gradg (p k)) (-B (v (k + 1)))
  simp only [← sub_eq_add_neg] at h4
  exact and_congr (smul_add_iff_correction α (u (k + 1)) (u k) (v (k + 1)) (v k))
    (and_congr (smul_add_iff_correction α (p (k + 1)) (p k) (q (k + 1)) (q k))
      (and_congr (smul_vel_iff_correction μf α (v (k + 1)) (v k) (u (k + 1))
        (gradf (u (k + 1))) (gradf (u k)) (Bstar (q (k + 1)))) h4))

/-- Two-sided cross-term Bregman bounds without `B` error term. -/
theorem saddleImplicitLyapunov_cross_bounds {μf Lf μg Lg α : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hα : 0 ≤ α) {f : U → ℝ} {g : P → ℝ} {gradf : U → U}
    {gradg : P → P} (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg)
    (u₀ v₀ u₁ v₁ : U) (p₀ q₀ p₁ q₁ : P) :
    let dE := saddleImplicitBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁
    let c := ⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ + ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ
    let r := saddleImplicitAlpha μf Lf μg Lg
    (1 - α / r) * dE ≤ dE + α * c ∧ dE + α * c ≤ (1 + α / r) * dE ∧
    (1 - α / r) * dE ≤ dE - α * c ∧ dE - α * c ≤ (1 + α / r) * dE := by
  have hρ := saddleImplicitAlpha_pos hμf hLf hμg hLg
  have hlef := abs_mul_inner_sub_grad_le_r hμf hLf hα hρ (min_le_left _ _) hf hf_smooth u₀ v₀
    u₁ v₁
  have hleg := abs_mul_inner_sub_grad_le_r hμg hLg hα hρ (min_le_right _ _) hg hg_smooth p₀ q₀
    p₁ q₁
  have habs : |α * (⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ + ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ)| ≤
      (α / saddleImplicitAlpha μf Lf μg Lg) *
        saddleImplicitBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁ := by
    rw [mul_add, saddleImplicitBregman_def]
    linarith [(abs_add_le _ _).trans (add_le_add hlef hleg)]
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Two-sided Lyapunov equivalence bounds `0 ≤ (1 - α / √ρ) * ℰ ≤ ℰ^α ≤ 2 * ℰ`. -/
theorem saddleImplicitModifiedLyapunov_bounds {μf Lf μg Lg α : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hα0 : 0 ≤ α) (hα : α ≤ saddleImplicitAlpha μf Lf μg Lg)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (uStar : U) (pStar : P) (u v : U)
    (p q : P) :
    0 ≤ (1 - α / saddleImplicitAlpha μf Lf μg Lg) *
        saddleLyapunov μf μg f g uStar pStar u v p q ∧
      (1 - α / saddleImplicitAlpha μf Lf μg Lg) *
        saddleLyapunov μf μg f g uStar pStar u v p q ≤
        saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar u v p q ∧
      saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar u v p q ≤
        2 * saddleLyapunov μf μg f g uStar pStar u v p q := by
  have hcb := saddleImplicitLyapunov_cross_bounds hμf hLf hμg hLg hα0 hf hg hf_smooth hg_smooth
    u v uStar uStar p q pStar pStar
  have hcross : ⟪uStar - v, gradf uStar - gradf u⟫_ℝ + ⟪pStar - q, gradg pStar - gradg p⟫_ℝ =
      ⟪gradf u - gradf uStar, v - uStar⟫_ℝ + ⟪gradg p - gradg pStar, q - pStar⟫_ℝ := by
    rw [← neg_sub v uStar, ← neg_sub (gradf u) (gradf uStar), ← neg_sub q pStar,
      ← neg_sub (gradg p) (gradg pStar), inner_neg_neg, inner_neg_neg,
      real_inner_comm (v - uStar), real_inner_comm (q - pStar)]
  dsimp only at hcb; rw [hcross] at hcb; change _ ∧ _ at hcb
  have hbd_eq : saddleImplicitBregman μf μg f g u v p q uStar uStar pStar pStar =
      saddleLyapunov μf μg f g uStar pStar u v p q := rfl
  rw [hbd_eq] at hcb; have hdiv := (div_le_one (saddleImplicitAlpha_pos hμf hLf hμg hLg)).mpr hα
  have hEnn := saddleLyapunov_nonneg hμf.le hμg.le hf hg
    (hf_smooth.hasFDerivAt uStar).differentiableAt
    (hg_smooth.hasFDerivAt pStar).differentiableAt u v p q
  rw [saddleImplicitModifiedLyapunov_def]
  exact ⟨mul_nonneg (sub_nonneg.mpr hdiv) hEnn, by linarith [hcb.1],
    by nlinarith [hcb.2.1, mul_le_mul_of_nonneg_right (by linarith : 1 +
      α / saddleImplicitAlpha μf Lf μg Lg ≤ 2) hEnn]⟩

/-- Telescoping bridge identity for `saddleImplicitModifiedLyapunov` on `IsAORHBSaddleIStep`. -/
theorem saddleImplicitModifiedLyapunov_diff_eq {μf μg α : ℝ} (hμf : μf ≠ 0) (hμg : μg ≠ 0)
    (h1α : 1 + α ≠ 0) {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} (uStar : U) (pStar : P) {u v : ℕ → U} {p q : ℕ → P}
    {k : ℕ} (huStar : HasFDerivAt f (innerSL ℝ (gradf uStar)) uStar)
    (hpStar : HasFDerivAt g (innerSL ℝ (gradg pStar)) pStar)
    (hu₁ : HasFDerivAt f (innerSL ℝ (gradf (u (k + 1)))) (u (k + 1)))
    (hp₁ : HasFDerivAt g (innerSL ℝ (gradg (p (k + 1)))) (p (k + 1)))
    (hk : IsAORHBSaddleIStep μf μg α gradf gradg B Bstar u v p q k) :
    let w₁ := WithLp.toLp 2 (WithLp.toLp 2 (u (k + 1), p (k + 1)),
      WithLp.toLp 2 (v (k + 1), q (k + 1)))
    saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
      saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar (u k) (v k) (p k) (q k) =
      α * ⟪saddleLyapunovGrad μf μg gradf gradg uStar pStar w₁,
          hbSaddleFlowField μf μg gradf gradg B Bstar w₁⟫_ℝ -
        (saddleImplicitBregman μf μg f g (u k) (v k) (p k) (q k)
            (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) +
          α * (⟪v (k + 1) - v k, gradf (u (k + 1)) - gradf (u k)⟫_ℝ +
            ⟪q (k + 1) - q k, gradg (p (k + 1)) - gradg (p k)⟫_ℝ)) := by
  intro w₁; let u₁ := u (k + 1); let v₁ := v (k + 1); let p₁ := p (k + 1); let q₁ := q (k + 1)
  have hsub : saddleLyapunov μf μg f g uStar pStar u₁ v₁ p₁ q₁ -
      saddleLyapunov μf μg f g uStar pStar (u k) (v k) (p k) (q k) =
      ⟪gradf u₁ - gradf uStar, u₁ - u k⟫_ℝ + ⟪gradg p₁ - gradg pStar, p₁ - p k⟫_ℝ +
        μf * ⟪v₁ - uStar, v₁ - v k⟫_ℝ + μg * ⟪q₁ - pStar, q₁ - q k⟫_ℝ -
        saddleImplicitBregman μf μg f g (u k) (v k) (p k) (q k) u₁ v₁ p₁ q₁ := by
    rw [saddleLyapunov_def, saddleLyapunov_def, saddleImplicitBregman_def]
    linarith [bregman_diff_id (x₀ := u k) huStar hu₁, bregman_diff_id (x₀ := p k) hpStar hp₁,
      half_norm_diff_id μf uStar (v k) v₁, half_norm_diff_id μg pStar (q k) q₁]
  obtain ⟨hu_ie, hp_ie, hv_ie, hq_ie⟩ :=
    (saddleImplicit_correctionIE h1α gradf gradg B Bstar u v p q k).mp hk
  have h1 : ⟪gradf u₁ - gradf uStar, u₁ - u k⟫_ℝ =
      α * ⟪gradf u₁ - gradf uStar, v₁ - u₁⟫_ℝ - α * ⟪gradf u₁ - gradf uStar, v₁ - v k⟫_ℝ := by
    rw [hu_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have h2 : ⟪gradg p₁ - gradg pStar, p₁ - p k⟫_ℝ =
      α * ⟪gradg p₁ - gradg pStar, q₁ - p₁⟫_ℝ - α * ⟪gradg p₁ - gradg pStar, q₁ - q k⟫_ℝ := by
    rw [hp_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have h3 : μf * ⟪v₁ - uStar, v₁ - v k⟫_ℝ =
      α * ⟪μf • (v₁ - uStar), u₁ - v₁ - μf⁻¹ • (gradf u₁ + Bstar q₁)⟫_ℝ -
        α * ⟪v₁ - uStar, gradf u₁ - gradf (u k)⟫_ℝ := by
    rw [hv_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, mul_sub, mul_left_comm μf α,
      mul_left_comm μf α, mul_inv_cancel_left₀ hμf]
  have h4 : μg * ⟪q₁ - pStar, q₁ - q k⟫_ℝ =
      α * ⟪μg • (q₁ - pStar), p₁ - q₁ - μg⁻¹ • (gradg p₁ - B v₁)⟫_ℝ -
        α * ⟪q₁ - pStar, gradg p₁ - gradg (p k)⟫_ℝ := by
    rw [hq_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, mul_sub, mul_left_comm μg α,
      mul_left_comm μg α, mul_inv_cancel_left₀ hμg]
  have hcf := inner_cross_diff_implicit (gradf u₁ - gradf uStar) (gradf (u k) - gradf uStar)
    (v₁ - uStar) (v k - uStar)
  rw [show (v₁ - uStar) - (v k - uStar) = v₁ - v k by abel,
    show (gradf u₁ - gradf uStar) - (gradf (u k) - gradf uStar) = gradf u₁ - gradf (u k) by abel]
    at hcf
  have hcg := inner_cross_diff_implicit (gradg p₁ - gradg pStar) (gradg (p k) - gradg pStar)
    (q₁ - pStar) (q k - pStar)
  rw [show (q₁ - pStar) - (q k - pStar) = q₁ - q k by abel,
    show (gradg p₁ - gradg pStar) - (gradg (p k) - gradg pStar) = gradg p₁ - gradg (p k) by abel]
    at hcg
  have hdot : ⟪saddleLyapunovGrad μf μg gradf gradg uStar pStar w₁,
        hbSaddleFlowField μf μg gradf gradg B Bstar w₁⟫_ℝ =
      ⟪gradf u₁ - gradf uStar, v₁ - u₁⟫_ℝ + ⟪gradg p₁ - gradg pStar, q₁ - p₁⟫_ℝ +
        ⟪μf • (v₁ - uStar), u₁ - v₁ - μf⁻¹ • (gradf u₁ + Bstar q₁)⟫_ℝ +
        ⟪μg • (q₁ - pStar), p₁ - q₁ - μg⁻¹ • (gradg p₁ - B v₁)⟫_ℝ := by
    simp only [w₁, saddleLyapunovGrad_apply, hbSaddleFlowField_apply, WithLp.prod_inner_apply,
      WithLp.toLp_fst, WithLp.toLp_snd]; ring
  rw [saddleImplicitModifiedLyapunov_def, saddleImplicitModifiedLyapunov_def, hdot]
  linear_combination hsub + h1 + h2 + h3 + h4 + congrArg (α * ·) hcf + congrArg (α * ·) hcg

/-- One-step decay for `saddleImplicitModifiedLyapunov` along `IsAORHBSaddleIStep`. -/
theorem aorhb_saddleI_modified_lyapunov_one_step_decay {μf Lf μg Lg α : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hα0 : 0 < α)
    (hα : α ≤ saddleImplicitAlpha μf Lf μg Lg) {f : U → ℝ} {g : P → ℝ} {gradf : U → U}
    {gradg : P → P} (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P}
    {k : ℕ} (hk : IsAORHBSaddleIStep μf μg α gradf gradg B Bstar u v p q k) :
    saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
      saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar (u k) (v k) (p k) (q k) ≤
      -α * saddleLyapunov μf μg f g uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) ∧
    saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
      saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar (u k) (v k) (p k) (q k) ≤
      -(α / 2) * saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) := by
  have h1α : 1 + α ≠ 0 := (add_pos zero_lt_one hα0).ne'
  have hcross := (saddleImplicitLyapunov_cross_bounds hμf hLf hμg hLg hα0.le hf hg hf_smooth
    hg_smooth (u k) (v k) (u (k + 1)) (v (k + 1)) (p k) (q k) (p (k + 1)) (q (k + 1))).1
  have h1 : 0 ≤ 1 - α / saddleImplicitAlpha μf Lf μg Lg :=
    sub_nonneg.mpr ((div_le_one (saddleImplicitAlpha_pos hμf hLf hμg hLg)).mpr hα)
  have hbreg : 0 ≤ saddleImplicitBregman μf μg f g (u k) (v k) (p k) (q k)
      (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) := by
    rw [saddleImplicitBregman_def]
    linarith [half_mul_norm_sub_sq_le_bregmanDivergence hf
        (hf_smooth.hasFDerivAt (u (k + 1))) (u k),
      half_mul_norm_sub_sq_le_bregmanDivergence hg (hg_smooth.hasFDerivAt (p (k + 1))) (p k),
      (by positivity : 0 ≤ (μf / 2) * ‖u (k + 1) - u k‖ ^ 2),
      (by positivity : 0 ≤ (μg / 2) * ‖p (k + 1) - p k‖ ^ 2),
      (by positivity : 0 ≤ (μf / 2) * ‖v k - v (k + 1)‖ ^ 2),
      (by positivity : 0 ≤ (μg / 2) * ‖q k - q (k + 1)‖ ^ 2)]
  have hslya := hbSaddleFlow_strong_lyapunov hμf.ne' hμg.ne' hf hg (hf_smooth.hasFDerivAt uStar)
    (hg_smooth.hasFDerivAt pStar) hB hkkt (hf_smooth.hasFDerivAt (u (k + 1)))
    (hg_smooth.hasFDerivAt (p (k + 1))) (v := v (k + 1)) (q := q (k + 1))
  have hpos := (by positivity : 0 ≤ (μf / 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2 +
    (μg / 2) * ‖q (k + 1) - p (k + 1)‖ ^ 2)
  have hbd := (saddleImplicitModifiedLyapunov_bounds hμf hLf hμg hLg hα0.le hα hf hg hf_smooth
    hg_smooth uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1))).2.2
  have hdiff := saddleImplicitModifiedLyapunov_diff_eq hμf.ne' hμg.ne' h1α uStar pStar
    (hf_smooth.hasFDerivAt uStar) (hg_smooth.hasFDerivAt pStar)
    (hf_smooth.hasFDerivAt (u (k + 1))) (hg_smooth.hasFDerivAt (p (k + 1))) hk
  dsimp only at hdiff; have hr := (mul_nonneg h1 hbreg).trans hcross
  exact ⟨by nlinarith, by nlinarith⟩

/-- Parameterized coupling-norm-independent linear convergence rate of `AOR-HB-saddle-I` for
`0 < α ≤ √ρ`. -/
theorem thm_convergence_rate_of_aorhb_saddleI_with_step {μf Lf μg Lg α : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hα0 : 0 < α)
    (hα : α ≤ saddleImplicitAlpha μf Lf μg Lg) {f : U → ℝ} {g : P → ℝ} {gradf : U → U}
    {gradg : P → P} (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ, IsAORHBSaddleIStep μf μg α gradf gradg B Bstar u v p q j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = α⁻¹ * saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar
        (u 0) (v 0) (p 0) (q 0) ∧
      ∀ k : ℕ, saddleLyapunov μf μg f g uStar pStar
          (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) ≤ C₀ * (1 / (1 + α / 2)) ^ k := by
  have hdec := fun m ↦ aorhb_saddleI_modified_lyapunov_one_step_decay hμf hLf hμg hLg hα0 hα
    hf hg hf_smooth hg_smooth hB hkkt (hsteps m)
  have hrate := geom_decay_of_step_implicit (u := fun m ↦ saddleImplicitModifiedLyapunov μf μg α
    f g gradf gradg uStar pStar (u m) (v m) (p m) (q m)) (by positivity : 0 ≤ α / 2)
    (fun m ↦ (hdec m).2)
  have hbd0 := saddleImplicitModifiedLyapunov_bounds hμf hLf hμg hLg hα0.le hα hf hg hf_smooth
    hg_smooth uStar pStar (u 0) (v 0) (p 0) (q 0)
  refine ⟨_, mul_nonneg (inv_nonneg.mpr hα0.le) (hbd0.1.trans hbd0.2.1), rfl, fun k ↦ ?_⟩
  have hbd := saddleImplicitModifiedLyapunov_bounds hμf hLf hμg hLg hα0.le hα hf hg hf_smooth
    hg_smooth uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1))
  calc saddleLyapunov μf μg f g uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1))
      = α⁻¹ * (α * saddleLyapunov μf μg f g uStar pStar
          (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1))) := by field_simp
    _ ≤ α⁻¹ * saddleImplicitModifiedLyapunov μf μg α f g gradf gradg uStar pStar (u k) (v k)
          (p k) (q k) := mul_le_mul_of_nonneg_left (by linarith [(hdec k).1, hbd.1.trans hbd.2.1])
          (inv_nonneg.mpr hα0.le)
    _ ≤ α⁻¹ * ((1 / (1 + α / 2)) ^ k * saddleImplicitModifiedLyapunov μf μg α f g gradf gradg
          uStar pStar (u 0) (v 0) (p 0) (q 0)) :=
        mul_le_mul_of_nonneg_left (hrate k) (inv_nonneg.mpr hα0.le)
    _ = _ := by ring

/-- Coupling-norm-independent linear convergence rate of `AOR-HB-saddle-I` with `α = √ρ` on real
inner product spaces `U, P`. -/
theorem thm_convergence_rate_of_aorhb_saddleI {μf Lf μg Lg : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ,
      IsAORHBSaddleIStep μf μg (saddleImplicitAlpha μf Lf μg Lg) gradf gradg B Bstar u v p q j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = (saddleImplicitAlpha μf Lf μg Lg)⁻¹ *
        saddleImplicitModifiedLyapunov μf μg (saddleImplicitAlpha μf Lf μg Lg) f g gradf gradg
          uStar pStar (u 0) (v 0) (p 0) (q 0) ∧
      ∀ k : ℕ, saddleLyapunov μf μg f g uStar pStar
          (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) ≤
        C₀ * (1 / (1 + (1 / 2) * saddleImplicitAlpha μf Lf μg Lg)) ^ k := by
  simpa only [show saddleImplicitAlpha μf Lf μg Lg / 2 =
      (1 / 2) * saddleImplicitAlpha μf Lf μg Lg by ring] using
    thm_convergence_rate_of_aorhb_saddleI_with_step hμf hLf hμg hLg
      (saddleImplicitAlpha_pos hμf hLf hμg hLg) le_rfl hf hg hf_smooth hg_smooth hB hkkt hsteps

/-- Global Hilbert-space convergence of `AOR-HB-saddle-I`: unique saddle point, constructive
`aorhbSaddleISeq`, and `‖B‖`-independent linear convergence rate. -/
theorem thm_convergence_rate_of_aorhb_saddleI_hilbert [CompleteSpace U] [CompleteSpace P]
    {μf Lf μg Lg : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (B : U →L[ℝ] P)
    (u₀ v₀ : U) (p₀ q₀ : P) :
    let α := saddleImplicitAlpha μf Lf μg Lg
    let h1α : 1 + α ≠ 0 := (add_pos zero_lt_one (saddleImplicitAlpha_pos hμf hLf hμg hLg)).ne'
    let seq := aorhbSaddleISeq hμf hμg h1α gradf gradg B B.adjoint
      (fun u p ↦ (B.adjoint_inner_right u p).symm) u₀ v₀ p₀ q₀
    ∃! zStar : U × P, IsSaddlePointOn univ univ (saddleLagrangian f g B) zStar.1 zStar.2 ∧
      IsSaddleKKT gradf gradg B B.adjoint zStar.1 zStar.2 ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        C₀ = α⁻¹ * saddleImplicitModifiedLyapunov μf μg α f g gradf gradg
          zStar.1 zStar.2 u₀ v₀ p₀ q₀ ∧
        ∀ k : ℕ, saddleLyapunov μf μg f g zStar.1 zStar.2
            (seq (k + 1)).1.1 (seq (k + 1)).1.2 (seq (k + 1)).2.1 (seq (k + 1)).2.2 ≤
          C₀ * (1 / (1 + (1 / 2) * α)) ^ k := by
  intro α h1α seq
  obtain ⟨zStar, ⟨hsad, hkkt⟩, huniq⟩ := existsUnique_saddlePoint_of_strongConvexOn hμf hμg hf hg
    hf_smooth hg_smooth B
  have hsteps := aorhbSaddleISeq_isStep hμf hμg h1α gradf gradg B B.adjoint
    (fun u p ↦ (B.adjoint_inner_right u p).symm) u₀ v₀ p₀ q₀
  have hconv := thm_convergence_rate_of_aorhb_saddleI hμf hLf hμg hLg hf hg hf_smooth hg_smooth
    (fun u p ↦ (B.adjoint_inner_right u p).symm) hkkt hsteps
  simp only [aorhbSaddleISeq_zero] at hconv
  exact ⟨zStar, ⟨hsad, hkkt, hconv⟩, fun z hz ↦ huniq z ⟨hz.1, hz.2.1⟩⟩
end SaddleImplicitConvergence

section Witness
private lemma scalarQuad_strong_smooth (b : ℝ) :
    StrongConvexOn univ 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 - b * x) ∧
      TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 - b * x)
        (fun x : ℝ ↦ x - b) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 - b * x; let gradf : ℝ → ℝ := fun x ↦ x - b
  have hderiv : ∀ x : ℝ, HasFDerivAt f (innerSL ℝ (gradf x)) x := fun x ↦ by
    have hd : HasDerivAt f (gradf x) x := (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).sub
      ((hasDerivAt_id x).const_mul b)).congr_deriv (by simp [gradf])
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp [innerSL_apply_apply])
  have hsc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_univ_iff_bregmanDivergence_ge hderiv]; intro x y
    rw [bregmanDivergence_eq_sub_inner (hderiv x) y]
    simp only [f, gradf, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x - y)]
  exact ⟨hsc, TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, hderiv, fun x y ↦ by
    dsimp [gradf]; simp only [one_mul, show x - b - (y - b) = x - y by ring, le_refl]⟩⟩

/-- Concrete non-vacuity witness for `AOR-HB-saddle-I` on `ℝ` with `B = 2 • id ≠ 0`. -/
theorem exists_nontrivial_aorhb_saddleI_witness :
    ∃ (B : ℝ →L[ℝ] ℝ) (f g : ℝ → ℝ) (gradf gradg : ℝ → ℝ) (zStar : ℝ × ℝ),
      B ≠ 0 ∧ zStar = (1 / 5, 2 / 5) ∧
      IsSaddlePointOn univ univ (saddleLagrangian f g B) zStar.1 zStar.2 ∧
      IsUnit (saddleImplicitBlockMatrix 1 1 1 (Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℝ)))) ∧
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : ℕ,
        let seq := aorhbSaddleISeq zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) + 1 ≠ 0)
          gradf gradg B B.adjoint (fun u p ↦ (B.adjoint_inner_right u p).symm) 0 0 0 0
        saddleLyapunov 1 1 f g zStar.1 zStar.2
            (seq (k + 1)).1.1 (seq (k + 1)).1.2 (seq (k + 1)).2.1 (seq (k + 1)).2.2 ≤
          C₀ * ((2 / 3 : ℝ)) ^ k := by
  let B : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  obtain ⟨hf_sc, hf_sm⟩ := scalarQuad_strong_smooth 1
  obtain ⟨hg_sc, hg_sm⟩ := scalarQuad_strong_smooth 0
  have hBne : B ≠ 0 := fun h0 ↦ by
    have h1 : B 1 = 0 := by rw [h0]; simp
    simp [B] at h1
  have hBadj : B.adjoint = B := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u p; simp [B, RCLike.inner_apply]; ring
  have hαeq : saddleImplicitAlpha 1 1 1 1 = 1 := by simp [saddleImplicitAlpha_def]
  obtain ⟨zStar, ⟨hsad, hkkt, C₀, _, hC0, hrate⟩, _⟩ :=
    thm_convergence_rate_of_aorhb_saddleI_hilbert zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      hf_sc hg_sc hf_sm hg_sm B 0 0 0 0
  have hz : zStar = (1 / 5, 2 / 5) := by
    obtain ⟨h1, h2⟩ := hkkt; rw [hBadj] at h1
    simp only [B, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  have hC0_pos : 0 < C₀ := by
    rw [hC0, hz, hαeq, saddleImplicitModifiedLyapunov_def, saddleLyapunov_def]; dsimp only
    rw [(hf_sm.hasFDerivAt (1 / 5)).bregmanDivergence_eq 0,
      (hg_sm.hasFDerivAt (2 / 5)).bregmanDivergence_eq 0]
    norm_num [innerSL_apply_apply, RCLike.inner_apply]
  refine ⟨B, _, _, fun x ↦ x - 1, fun x ↦ x - 0, zStar, hBne, hz, hsad,
    isUnit_saddleImplicitBlockMatrix zero_lt_one zero_lt_one (by norm_num)
      (Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℝ))),
    C₀, hC0_pos, fun k ↦ ?_⟩
  have hratek := hrate k; simp only [hαeq, show (1 : ℝ) / (1 + 1 / 2 * 1) = 2 / 3 by norm_num]
    at hratek; convert hratek using 2
end Witness

end Papers.arxiv_2406_09772
