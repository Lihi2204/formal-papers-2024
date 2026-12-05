module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v1),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03682.MetaGradient
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Generalized and Classical Smoothness of Bi-Level MAML Objectives

This module establishes generalized `(L₀, L₁)`-smoothness and classical Lipschitz-gradient
smoothness for the per-task Bi-Level MAML objective `bmamlTaskObj` and the empirical `M`-task
outer objective `bmamlObj` on a complete real Hilbert space `H` under standard Lean axioms:

1. Repaired (`2 * LHat₁ ≤ lam`) and sharp (`μ`-strongly convex) generalized smoothness constants,
   local smoothness moduli, meta-gradient norm bound `metaGradBound`, and classical smoothness
   constants.
2. Fixed-point meta-gradient contraction inequality, inner-solution smoothness bound, per-task
   symmetric-minimum generalized `(L₀, L₁)`-smoothness in the `2 * LHat₁ ≤ lam` regime, and its
   sharp `(lam / μ) ^ 2` generalization via `innerHessian` under `IsInnerStronglyConvex`.
3. Per-task and empirical `M`-task classical Lipschitz-gradient smoothness combining generalized
   smoothness with the uniform meta-gradient bound `metaGradBound`.
4. Empirical `M`-task symmetric-minimum generalized smoothness under `HasTaskSimilarity`,
   incorporating the task-heterogeneity dispersion shift `ζ` via Cauchy–Schwarz.

## Main declarations

* `Papers.arxiv_2409_03682.smoothConstL0`, `Papers.arxiv_2409_03682.smoothConstL1`,
  `Papers.arxiv_2409_03682.taskSmoothModulus`.
* `Papers.arxiv_2409_03682.sharpSmoothConstL0`, `Papers.arxiv_2409_03682.sharpSmoothConstL1`,
  `Papers.arxiv_2409_03682.sharpTaskSmoothModulus`.
* `Papers.arxiv_2409_03682.metaGradBound`, `Papers.arxiv_2409_03682.classicalSmoothConst`,
  `Papers.arxiv_2409_03682.sharpClassicalSmoothConst`.
* `Papers.arxiv_2409_03682.outerSmoothModulus`,
  `Papers.arxiv_2409_03682.sharpOuterSmoothModulus`.
* `Papers.arxiv_2409_03682.norm_gradient_bmamlTaskObj_sub_contraction_le`,
  `Papers.arxiv_2409_03682.norm_gradient_bmamlTaskObj_sub_le_innerSol`,
  `Papers.arxiv_2409_03682.norm_gradient_bmamlTaskObj_sub_le`,
  `Papers.arxiv_2409_03682.norm_gradient_bmamlTaskObj_sub_sharp_le`.
* `Papers.arxiv_2409_03682.norm_gradient_bmamlTaskObj_sub_classical_le`,
  `Papers.arxiv_2409_03682.norm_gradient_bmamlTaskObj_sub_classical_sharp_le`,
  `Papers.arxiv_2409_03682.norm_gradient_bmamlObj_sub_classical_le`,
  `Papers.arxiv_2409_03682.norm_gradient_bmamlObj_sub_classical_sharp_le`.
* `Papers.arxiv_2409_03682.sum_norm_gradient_bmamlTaskObj_le`,
  `Papers.arxiv_2409_03682.norm_gradient_bmamlObj_sub_le`,
  `Papers.arxiv_2409_03682.norm_gradient_bmamlObj_sub_sharp_le`.

## Source correspondence

* `arXiv:2409.03682v1`, Section 5.2 (`prop:smooth`, `main.tex:417-421`) & Appendix C.4
  (`eq:AppSM`, `main.tex:801-842`): `smoothConstL0`, `smoothConstL1`, `taskSmoothModulus`,
  `sharpSmoothConstL0`, `sharpSmoothConstL1`, `sharpTaskSmoothModulus`, `metaGradBound`,
  `classicalSmoothConst`, `sharpClassicalSmoothConst`,
  `norm_gradient_bmamlTaskObj_sub_contraction_le`, `norm_gradient_bmamlTaskObj_sub_le_innerSol`,
  `norm_gradient_bmamlTaskObj_sub_le`, `norm_gradient_bmamlTaskObj_sub_sharp_le`,
  `norm_gradient_bmamlTaskObj_sub_classical_le`, `norm_gradient_bmamlObj_sub_classical_le`.
* `arXiv:2409.03682v1`, Section 5.3 (`Th1`, `Th2`, `main.tex:426-440`): `outerSmoothModulus`,
  `sharpOuterSmoothModulus`, `sum_norm_gradient_bmamlTaskObj_le`,
  `norm_gradient_bmamlObj_sub_le`, `norm_gradient_bmamlObj_sub_sharp_le`.

## Formalization Notes

* In `arXiv:2409.03682v1`, Proposition 3 (`main.tex:420`) and Appendix C.4 (`main.tex:821-825`)
  write `L(θ) = L₁ / 4 + (L̂₂ / (4 λ)) ‖∇F_i(θ)‖`, inverting the factor `2 × 2 = 4` from
  `(1 - L̂₁ / λ)⁻¹ ≤ 2` and `‖φ★_{i,0}(θ) - φ★_{i,0}(θ')‖ ≤ 2 ‖θ - θ'‖`; `smoothConstL0` and
  `smoothConstL1` record the repaired factor `4` alongside the sharp `(lam / μ) ^ 2` constants.
* Passing from per-task generalized smoothness to the empirical `M`-task average `bmamlObj`
  under `HasTaskSimilarity f fHat lam ζ` adds `smoothConstL1 LHat₂ lam * ζ` to the zeroth-order
  constant (`outerSmoothModulus`, reducing to `smoothConstL0 L₁` when `ζ = 0`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_03682

/-! ### Smoothness Constants and Local Smoothness Moduli -/

section SmoothnessConstants

/-- Zeroth-order generalized smoothness constant `4 * L₁` in the `2 * LHat₁ ≤ lam` regime. -/
noncomputable def smoothConstL0 (L₁ : ℝ) : ℝ := 4 * L₁
theorem smoothConstL0_def : smoothConstL0 = fun L₁ ↦ 4 * L₁ := by rfl
@[simp, grind =] theorem smoothConstL0_apply (L₁ : ℝ) : smoothConstL0 L₁ = 4 * L₁ := by rfl

/-- First-order generalized smoothness constant `(4 * LHat₂) / lam` in the `2 * LHat₁ ≤ lam`
regime. -/
noncomputable def smoothConstL1 (LHat₂ lam : ℝ) : ℝ := (4 * LHat₂) / lam
theorem smoothConstL1_def : smoothConstL1 = fun LHat₂ lam ↦ (4 * LHat₂) / lam := by rfl
@[simp, grind =] theorem smoothConstL1_apply (LHat₂ lam : ℝ) :
    smoothConstL1 LHat₂ lam = (4 * LHat₂) / lam := by rfl

/-- Sharp zeroth-order generalized smoothness constant `(lam / μ) ^ 2 * L₁` under `μ`-strong
convexity of the proximal inner objective. -/
noncomputable def sharpSmoothConstL0 (L₁ lam μ : ℝ) : ℝ := (lam / μ) ^ 2 * L₁
theorem sharpSmoothConstL0_def :
    sharpSmoothConstL0 = fun L₁ lam μ ↦ (lam / μ) ^ 2 * L₁ := by rfl
@[simp, grind =] theorem sharpSmoothConstL0_apply (L₁ lam μ : ℝ) :
    sharpSmoothConstL0 L₁ lam μ = (lam / μ) ^ 2 * L₁ := by rfl

/-- Sharp first-order generalized smoothness constant `(lam / μ) ^ 2 * (LHat₂ / lam)` under
`μ`-strong convexity of the proximal inner objective. -/
noncomputable def sharpSmoothConstL1 (LHat₂ lam μ : ℝ) : ℝ := (lam / μ) ^ 2 * (LHat₂ / lam)
theorem sharpSmoothConstL1_def :
    sharpSmoothConstL1 = fun LHat₂ lam μ ↦ (lam / μ) ^ 2 * (LHat₂ / lam) := by rfl
@[simp, grind =] theorem sharpSmoothConstL1_apply (LHat₂ lam μ : ℝ) :
    sharpSmoothConstL1 LHat₂ lam μ = (lam / μ) ^ 2 * (LHat₂ / lam) := by rfl

/-- Uniform meta-gradient norm bound `(lam * L₀) / μ` under `μ`-strong convexity of the proximal
inner objective and `L₀`-Lipschitz test loss. -/
noncomputable def metaGradBound (L₀ lam μ : ℝ) : ℝ := (lam * L₀) / μ
theorem metaGradBound_def : metaGradBound = fun L₀ lam μ ↦ (lam * L₀) / μ := by rfl
@[simp, grind =] theorem metaGradBound_apply (L₀ lam μ : ℝ) :
    metaGradBound L₀ lam μ = (lam * L₀) / μ := by rfl

/-- Classical Lipschitz-gradient smoothness constant
`smoothConstL0 L₁ + metaGradBound L₀ lam μ * smoothConstL1 LHat₂ lam` in the `2 * LHat₁ ≤ lam`
regime. -/
noncomputable def classicalSmoothConst (L₀ L₁ LHat₂ lam μ : ℝ) : ℝ :=
  smoothConstL0 L₁ + metaGradBound L₀ lam μ * smoothConstL1 LHat₂ lam
theorem classicalSmoothConst_def : classicalSmoothConst = fun L₀ L₁ LHat₂ lam μ ↦
    smoothConstL0 L₁ + metaGradBound L₀ lam μ * smoothConstL1 LHat₂ lam := by rfl
@[simp, grind =] theorem classicalSmoothConst_apply (L₀ L₁ LHat₂ lam μ : ℝ) :
    classicalSmoothConst L₀ L₁ LHat₂ lam μ =
      smoothConstL0 L₁ + metaGradBound L₀ lam μ * smoothConstL1 LHat₂ lam := by rfl

/-- Sharp classical Lipschitz-gradient smoothness constant under `μ`-strong convexity of the
proximal inner objective. -/
noncomputable def sharpClassicalSmoothConst (L₀ L₁ LHat₂ lam μ : ℝ) : ℝ :=
  sharpSmoothConstL0 L₁ lam μ + metaGradBound L₀ lam μ * sharpSmoothConstL1 LHat₂ lam μ
theorem sharpClassicalSmoothConst_def : sharpClassicalSmoothConst = fun L₀ L₁ LHat₂ lam μ ↦
    sharpSmoothConstL0 L₁ lam μ +
      metaGradBound L₀ lam μ * sharpSmoothConstL1 LHat₂ lam μ := by rfl
@[simp, grind =] theorem sharpClassicalSmoothConst_apply (L₀ L₁ LHat₂ lam μ : ℝ) :
    sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ =
      sharpSmoothConstL0 L₁ lam μ +
        metaGradBound L₀ lam μ * sharpSmoothConstL1 LHat₂ lam μ := by rfl

/-- Nonnegativity of `smoothConstL0 L₁` for `0 ≤ L₁`. -/
theorem smoothConstL0_nonneg {L₁ : ℝ} (hL₁ : 0 ≤ L₁) : 0 ≤ smoothConstL0 L₁ := by
  rw [smoothConstL0_apply]; positivity

/-- Nonnegativity of `smoothConstL1 LHat₂ lam` for `0 ≤ LHat₂` and `0 ≤ lam`. -/
theorem smoothConstL1_nonneg {LHat₂ lam : ℝ} (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 ≤ lam) :
    0 ≤ smoothConstL1 LHat₂ lam := by
  rw [smoothConstL1_apply]; positivity

/-- Nonnegativity of `sharpSmoothConstL0 L₁ lam μ` for `0 ≤ L₁`. -/
theorem sharpSmoothConstL0_nonneg {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (lam μ : ℝ) :
    0 ≤ sharpSmoothConstL0 L₁ lam μ := by
  rw [sharpSmoothConstL0_apply]; positivity

/-- Nonnegativity of `sharpSmoothConstL1 LHat₂ lam μ` for `0 ≤ LHat₂` and `0 ≤ lam`. -/
theorem sharpSmoothConstL1_nonneg {LHat₂ lam : ℝ} (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 ≤ lam) (μ : ℝ) :
    0 ≤ sharpSmoothConstL1 LHat₂ lam μ := by
  rw [sharpSmoothConstL1_apply]; positivity

/-- Nonnegativity of `metaGradBound L₀ lam μ` for `0 ≤ L₀`, `0 ≤ lam`, and `0 ≤ μ`. -/
theorem metaGradBound_nonneg {L₀ lam μ : ℝ} (hL₀ : 0 ≤ L₀) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    0 ≤ metaGradBound L₀ lam μ := by
  rw [metaGradBound_apply]; positivity

/-- Nonnegativity of `classicalSmoothConst` under nonnegative problem parameters. -/
theorem classicalSmoothConst_nonneg {L₀ L₁ LHat₂ lam μ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    0 ≤ classicalSmoothConst L₀ L₁ LHat₂ lam μ := by
  rw [classicalSmoothConst_apply, smoothConstL0_apply, metaGradBound_apply, smoothConstL1_apply]
  positivity

/-- Nonnegativity of `sharpClassicalSmoothConst` under nonnegative problem parameters. -/
theorem sharpClassicalSmoothConst_nonneg {L₀ L₁ LHat₂ lam μ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    0 ≤ sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ := by
  rw [sharpClassicalSmoothConst_apply, sharpSmoothConstL0_apply, metaGradBound_apply,
    sharpSmoothConstL1_apply]
  positivity

private lemma ratio_lam_sub_sq_le_four {LHat₁ lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) : (lam / (lam - LHat₁)) ^ 2 ≤ 4 := by
  have hμ_pos : 0 < lam - LHat₁ := by linarith
  have hnonneg : 0 ≤ lam / (lam - LHat₁) := div_nonneg hlam_pos.le hμ_pos.le
  have hle : lam / (lam - LHat₁) ≤ 2 := (div_le_iff₀ hμ_pos).mpr (by linarith)
  nlinarith

/-- At `μ = lam - LHat₁` with `0 < lam` and `2 * LHat₁ ≤ lam`, `sharpSmoothConstL0` is at most
`smoothConstL0`. -/
theorem sharpSmoothConstL0_le_smoothConstL0 {L₁ LHat₁ lam : ℝ} (hL₁ : 0 ≤ L₁)
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) :
    sharpSmoothConstL0 L₁ lam (lam - LHat₁) ≤ smoothConstL0 L₁ := by
  rw [sharpSmoothConstL0_apply, smoothConstL0_apply]
  exact mul_le_mul_of_nonneg_right (ratio_lam_sub_sq_le_four hlam_pos hlam) hL₁

/-- At `μ = lam - LHat₁` with `0 < lam` and `2 * LHat₁ ≤ lam`, `sharpSmoothConstL1` is at most
`smoothConstL1`. -/
theorem sharpSmoothConstL1_le_smoothConstL1 {LHat₁ LHat₂ lam : ℝ} (hLHat₂ : 0 ≤ LHat₂)
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) :
    sharpSmoothConstL1 LHat₂ lam (lam - LHat₁) ≤ smoothConstL1 LHat₂ lam := by
  rw [sharpSmoothConstL1_apply, smoothConstL1_apply, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (ratio_lam_sub_sq_le_four hlam_pos hlam)
    (div_nonneg hLHat₂ hlam_pos.le)

/-- At `μ = lam - LHat₁` with `0 < lam` and `2 * LHat₁ ≤ lam`, `sharpClassicalSmoothConst` is at
most `classicalSmoothConst`. -/
theorem sharpClassicalSmoothConst_le_classicalSmoothConst {L₀ L₁ LHat₁ LHat₂ lam : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hLHat₂ : 0 ≤ LHat₂) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) :
    sharpClassicalSmoothConst L₀ L₁ LHat₂ lam (lam - LHat₁) ≤
      classicalSmoothConst L₀ L₁ LHat₂ lam (lam - LHat₁) := by
  have hμ_nonneg : 0 ≤ lam - LHat₁ := by linarith
  rw [sharpClassicalSmoothConst_apply, classicalSmoothConst_apply]
  exact add_le_add (sharpSmoothConstL0_le_smoothConstL0 hL₁ hlam_pos hlam)
    (mul_le_mul_of_nonneg_left (sharpSmoothConstL1_le_smoothConstL1 hLHat₂ hlam_pos hlam)
      (metaGradBound_nonneg hL₀ hlam_pos.le hμ_nonneg))

end SmoothnessConstants

section SmoothnessModuli
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Per-task local generalized smoothness modulus
`smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ‖gradient (bmamlTaskObj f fHat lam) θ‖`. -/
noncomputable def taskSmoothModulus (f fHat : H → ℝ) (L₁ LHat₂ lam : ℝ) (θ : H) : ℝ :=
  smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ‖gradient (bmamlTaskObj f fHat lam) θ‖
theorem taskSmoothModulus_def (f fHat : H → ℝ) (L₁ LHat₂ lam : ℝ) :
    taskSmoothModulus f fHat L₁ LHat₂ lam = fun θ ↦
      smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ‖gradient (bmamlTaskObj f fHat lam) θ‖ := by
  rfl
@[simp, grind =] theorem taskSmoothModulus_apply (f fHat : H → ℝ) (L₁ LHat₂ lam : ℝ) (θ : H) :
    taskSmoothModulus f fHat L₁ LHat₂ lam θ =
      smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ‖gradient (bmamlTaskObj f fHat lam) θ‖ := by
  rfl

/-- Sharp per-task local generalized smoothness modulus under `μ`-strong convexity of the
proximal inner objective. -/
noncomputable def sharpTaskSmoothModulus (f fHat : H → ℝ) (L₁ LHat₂ lam μ : ℝ) (θ : H) : ℝ :=
  sharpSmoothConstL0 L₁ lam μ +
    sharpSmoothConstL1 LHat₂ lam μ * ‖gradient (bmamlTaskObj f fHat lam) θ‖
theorem sharpTaskSmoothModulus_def (f fHat : H → ℝ) (L₁ LHat₂ lam μ : ℝ) :
    sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ = fun θ ↦
      sharpSmoothConstL0 L₁ lam μ +
        sharpSmoothConstL1 LHat₂ lam μ * ‖gradient (bmamlTaskObj f fHat lam) θ‖ := by rfl
@[simp, grind =] theorem sharpTaskSmoothModulus_apply (f fHat : H → ℝ) (L₁ LHat₂ lam μ : ℝ)
    (θ : H) : sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ θ =
      sharpSmoothConstL0 L₁ lam μ +
        sharpSmoothConstL1 LHat₂ lam μ * ‖gradient (bmamlTaskObj f fHat lam) θ‖ := by rfl

/-- Empirical `M`-task outer generalized smoothness modulus incorporating task-similarity
dispersion `ζ` in the `2 * LHat₁ ≤ lam` regime. -/
noncomputable def outerSmoothModulus {M : ℕ} (f fHat : Fin M → H → ℝ) (L₁ LHat₂ lam ζ : ℝ)
    (θ : H) : ℝ :=
  (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) +
    smoothConstL1 LHat₂ lam * ‖gradient (bmamlObj f fHat lam) θ‖
theorem outerSmoothModulus_def {M : ℕ} (f fHat : Fin M → H → ℝ) (L₁ LHat₂ lam ζ : ℝ) :
    outerSmoothModulus f fHat L₁ LHat₂ lam ζ = fun θ ↦
      (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) +
        smoothConstL1 LHat₂ lam * ‖gradient (bmamlObj f fHat lam) θ‖ := by rfl
@[simp, grind =] theorem outerSmoothModulus_apply {M : ℕ} (f fHat : Fin M → H → ℝ)
    (L₁ LHat₂ lam ζ : ℝ) (θ : H) :
    outerSmoothModulus f fHat L₁ LHat₂ lam ζ θ =
      (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) +
        smoothConstL1 LHat₂ lam * ‖gradient (bmamlObj f fHat lam) θ‖ := by rfl

/-- Reduction of `outerSmoothModulus` at zero task dispersion `ζ = 0`. -/
theorem outerSmoothModulus_zero {M : ℕ} (f fHat : Fin M → H → ℝ) (L₁ LHat₂ lam : ℝ) (θ : H) :
    outerSmoothModulus f fHat L₁ LHat₂ lam 0 θ =
      smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ‖gradient (bmamlObj f fHat lam) θ‖ := by
  simp [outerSmoothModulus_apply]

/-- Sharp empirical `M`-task outer generalized smoothness modulus under `μ`-strong convexity of
each task inner objective and task-similarity dispersion `ζ`. -/
noncomputable def sharpOuterSmoothModulus {M : ℕ} (f fHat : Fin M → H → ℝ)
    (L₁ LHat₂ lam μ ζ : ℝ) (θ : H) : ℝ :=
  (sharpSmoothConstL0 L₁ lam μ + sharpSmoothConstL1 LHat₂ lam μ * ζ) +
    sharpSmoothConstL1 LHat₂ lam μ * ‖gradient (bmamlObj f fHat lam) θ‖
theorem sharpOuterSmoothModulus_def {M : ℕ} (f fHat : Fin M → H → ℝ) (L₁ LHat₂ lam μ ζ : ℝ) :
    sharpOuterSmoothModulus f fHat L₁ LHat₂ lam μ ζ = fun θ ↦
      (sharpSmoothConstL0 L₁ lam μ + sharpSmoothConstL1 LHat₂ lam μ * ζ) +
        sharpSmoothConstL1 LHat₂ lam μ * ‖gradient (bmamlObj f fHat lam) θ‖ := by rfl
@[simp, grind =] theorem sharpOuterSmoothModulus_apply {M : ℕ} (f fHat : Fin M → H → ℝ)
    (L₁ LHat₂ lam μ ζ : ℝ) (θ : H) :
    sharpOuterSmoothModulus f fHat L₁ LHat₂ lam μ ζ θ =
      (sharpSmoothConstL0 L₁ lam μ + sharpSmoothConstL1 LHat₂ lam μ * ζ) +
        sharpSmoothConstL1 LHat₂ lam μ * ‖gradient (bmamlObj f fHat lam) θ‖ := by rfl

/-- Reduction of `sharpOuterSmoothModulus` at zero task dispersion `ζ = 0`. -/
theorem sharpOuterSmoothModulus_zero {M : ℕ} (f fHat : Fin M → H → ℝ) (L₁ LHat₂ lam μ : ℝ)
    (θ : H) : sharpOuterSmoothModulus f fHat L₁ LHat₂ lam μ 0 θ =
      sharpSmoothConstL0 L₁ lam μ +
        sharpSmoothConstL1 LHat₂ lam μ * ‖gradient (bmamlObj f fHat lam) θ‖ := by
  simp [sharpOuterSmoothModulus_apply]

/-- Pointwise nonnegativity of `taskSmoothModulus` for `0 ≤ L₁`, `0 ≤ LHat₂`, and `0 ≤ lam`. -/
theorem taskSmoothModulus_nonneg (f fHat : H → ℝ) {L₁ LHat₂ lam : ℝ} (hL₁ : 0 ≤ L₁)
    (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 ≤ lam) (θ : H) :
    0 ≤ taskSmoothModulus f fHat L₁ LHat₂ lam θ := by
  rw [taskSmoothModulus_apply]
  exact add_nonneg (smoothConstL0_nonneg hL₁)
    (mul_nonneg (smoothConstL1_nonneg hLHat₂ hlam) (norm_nonneg _))

/-- Pointwise nonnegativity of `sharpTaskSmoothModulus` for `0 ≤ L₁`, `0 ≤ LHat₂`, `0 ≤ lam`. -/
theorem sharpTaskSmoothModulus_nonneg (f fHat : H → ℝ) {L₁ LHat₂ lam : ℝ} (hL₁ : 0 ≤ L₁)
    (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 ≤ lam) (μ : ℝ) (θ : H) :
    0 ≤ sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ θ := by
  rw [sharpTaskSmoothModulus_apply]
  exact add_nonneg (sharpSmoothConstL0_nonneg hL₁ lam μ)
    (mul_nonneg (sharpSmoothConstL1_nonneg hLHat₂ hlam μ) (norm_nonneg _))

/-- Pointwise nonnegativity of `outerSmoothModulus` under nonnegative parameters. -/
theorem outerSmoothModulus_nonneg {M : ℕ} (f fHat : Fin M → H → ℝ) {L₁ LHat₂ lam ζ : ℝ}
    (hL₁ : 0 ≤ L₁) (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 ≤ lam) (hζ : 0 ≤ ζ) (θ : H) :
    0 ≤ outerSmoothModulus f fHat L₁ LHat₂ lam ζ θ := by
  rw [outerSmoothModulus_apply]
  have hc₁ := smoothConstL1_nonneg hLHat₂ hlam
  exact add_nonneg (add_nonneg (smoothConstL0_nonneg hL₁) (mul_nonneg hc₁ hζ))
    (mul_nonneg hc₁ (norm_nonneg _))

/-- Pointwise nonnegativity of `sharpOuterSmoothModulus` under nonnegative parameters. -/
theorem sharpOuterSmoothModulus_nonneg {M : ℕ} (f fHat : Fin M → H → ℝ) {L₁ LHat₂ lam ζ : ℝ}
    (hL₁ : 0 ≤ L₁) (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 ≤ lam) (μ : ℝ) (hζ : 0 ≤ ζ) (θ : H) :
    0 ≤ sharpOuterSmoothModulus f fHat L₁ LHat₂ lam μ ζ θ := by
  rw [sharpOuterSmoothModulus_apply]
  have hc₁ := sharpSmoothConstL1_nonneg hLHat₂ hlam μ
  exact add_nonneg (add_nonneg (sharpSmoothConstL0_nonneg hL₁ lam μ) (mul_nonneg hc₁ hζ))
    (mul_nonneg hc₁ (norm_nonneg _))

/-- Global differentiability of `bmamlTaskObj f fHat lam` under `IsInnerStronglyConvex`,
`TrainRegularity`, and differentiability of `f`. -/
theorem differentiable_bmamlTaskObj {LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (hf : Differentiable ℝ f) : Differentiable ℝ (bmamlTaskObj f fHat lam) := fun θ ↦
  (hasGradientAt_bmamlTaskObj hinner htrain hf θ).differentiableAt

/-- Global differentiability of `bmamlObj f fHat lam` under per-task `IsInnerStronglyConvex`,
`TrainRegularity`, and differentiability of `f i`. -/
theorem differentiable_bmamlObj {M : ℕ} {LHat₁ LHat₂ μ : Fin M → ℝ} {lam : ℝ}
    {f fHat : Fin M → H → ℝ}
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (μ i) (fHat i))
    (htrain : ∀ i : Fin M, TrainRegularity (LHat₁ i) (LHat₂ i) (fHat i))
    (hf : ∀ i : Fin M, Differentiable ℝ (f i)) :
    Differentiable ℝ (bmamlObj f fHat lam) := fun θ ↦
  (hasGradientAt_bmamlObj hinner htrain hf θ).differentiableAt

end SmoothnessModuli

/-! ### Per-Task Generalized Smoothness -/

section PerTaskSmoothness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fixed-point contraction inequality for the difference of per-task meta-gradients in terms of
the inner-solution displacement `‖innerSol fHat lam θ - innerSol fHat lam θ'‖` when
`LHat₁ < lam`. -/
theorem norm_gradient_bmamlTaskObj_sub_contraction_le {L₀ L₁ LHat₁ LHat₂ lam : ℝ}
    {f fHat : H → ℝ} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hlam_pos : 0 < lam) (hlam : LHat₁ < lam) (θ θ' : H) :
    (1 - LHat₁ / lam) *
        ‖gradient (bmamlTaskObj f fHat lam) θ - gradient (bmamlTaskObj f fHat lam) θ'‖ ≤
      (L₁ + (LHat₂ / lam) * ‖gradient (bmamlTaskObj f fHat lam) θ'‖) *
        ‖innerSol fHat lam θ - innerSol fHat lam θ'‖ := by
  have hinner := htrain.isInnerStronglyConvex_of_lt hlam
  set g := gradient (bmamlTaskObj f fHat lam)
  set φ := innerSol fHat lam θ; set φ' := innerSol fHat lam θ'
  set D := fderiv ℝ (gradient fHat)
  have hgθ := gradient_bmamlTaskObj_fixedPoint hinner htrain htest.differentiable hlam_pos.ne' θ
  have hgθ' := gradient_bmamlTaskObj_fixedPoint hinner htrain htest.differentiable hlam_pos.ne' θ'
  have hdecomp : g θ - g θ' = (gradient f φ - gradient f φ') +
      lam⁻¹ • ((D φ' - D φ) (g θ')) - lam⁻¹ • (D φ (g θ - g θ')) := by
    have hD : D φ' (g θ') - D φ (g θ) = (D φ' - D φ) (g θ') - D φ (g θ - g θ') := by
      simp only [sub_apply, map_sub]; abel
    calc g θ - g θ'
        = (gradient f φ - lam⁻¹ • D φ (g θ)) - (gradient f φ' - lam⁻¹ • D φ' (g θ')) :=
          congrArg₂ (· - ·) hgθ hgθ'
      _ = (gradient f φ - gradient f φ') + lam⁻¹ • (D φ' (g θ') - D φ (g θ)) := by
          rw [smul_sub]; abel
      _ = (gradient f φ - gradient f φ') +
          lam⁻¹ • ((D φ' - D φ) (g θ')) - lam⁻¹ • (D φ (g θ - g θ')) := by
          rw [hD, smul_sub, add_sub_assoc]
  have hinv_nonneg : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  have hterm1 : ‖gradient f φ - gradient f φ'‖ ≤ L₁ * ‖φ - φ'‖ := htest.lipschitz_grad φ φ'
  have hterm2 : ‖lam⁻¹ • ((D φ' - D φ) (g θ'))‖ ≤ (LHat₂ / lam) * ‖g θ'‖ * ‖φ - φ'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv_nonneg]
    have hop := (ContinuousLinearMap.le_opNorm (D φ' - D φ) (g θ')).trans
      (mul_le_mul_of_nonneg_right (htrain.lipschitz_hessian φ' φ) (norm_nonneg _))
    rw [norm_sub_rev φ' φ] at hop
    have hmul := mul_le_mul_of_nonneg_left hop hinv_nonneg
    have hring : lam⁻¹ * (LHat₂ * ‖φ - φ'‖ * ‖g θ'‖) =
        (LHat₂ / lam) * ‖g θ'‖ * ‖φ - φ'‖ := by rw [div_eq_mul_inv]; ring
    linarith
  have hterm3 : ‖lam⁻¹ • (D φ (g θ - g θ'))‖ ≤ (LHat₁ / lam) * ‖g θ - g θ'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv_nonneg]
    have hop := (ContinuousLinearMap.le_opNorm (D φ) (g θ - g θ')).trans
      (mul_le_mul_of_nonneg_right (htrain.norm_hessian_le φ) (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hop hinv_nonneg
    have hring : lam⁻¹ * (LHat₁ * ‖g θ - g θ'‖) = (LHat₁ / lam) * ‖g θ - g θ'‖ := by
      rw [div_eq_mul_inv]; ring
    linarith
  have htri : ‖g θ - g θ'‖ ≤ ‖gradient f φ - gradient f φ'‖ +
      ‖lam⁻¹ • ((D φ' - D φ) (g θ'))‖ + ‖lam⁻¹ • (D φ (g θ - g θ'))‖ := by
    have ha := norm_add_le (gradient f φ - gradient f φ') (lam⁻¹ • ((D φ' - D φ) (g θ')))
    have hs := norm_sub_le (gradient f φ - gradient f φ' + lam⁻¹ • ((D φ' - D φ) (g θ')))
      (lam⁻¹ • (D φ (g θ - g θ')))
    conv_lhs => rw [hdecomp]
    linarith
  have hdist : L₁ * ‖φ - φ'‖ + (LHat₂ / lam) * ‖g θ'‖ * ‖φ - φ'‖ =
      (L₁ + (LHat₂ / lam) * ‖g θ'‖) * ‖φ - φ'‖ := by ring
  have hsub : (1 - LHat₁ / lam) * ‖g θ - g θ'‖ =
      ‖g θ - g θ'‖ - (LHat₁ / lam) * ‖g θ - g θ'‖ := by ring
  linarith

/-- Symmetric inner-solution generalized smoothness bound in the `2 * LHat₁ ≤ lam` regime,
controlling the meta-gradient difference by `min (taskSmoothModulus ...) / 2` times the
inner-solution displacement `‖innerSol fHat lam θ - innerSol fHat lam θ'‖`. -/
theorem norm_gradient_bmamlTaskObj_sub_le_innerSol {L₀ L₁ LHat₁ LHat₂ lam : ℝ}
    {f fHat : H → ℝ} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (θ θ' : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - gradient (bmamlTaskObj f fHat lam) θ'‖ ≤
      (min (taskSmoothModulus f fHat L₁ LHat₂ lam θ)
        (taskSmoothModulus f fHat L₁ LHat₂ lam θ') / 2) *
        ‖innerSol fHat lam θ - innerSol fHat lam θ'‖ := by
  have hlt : LHat₁ < lam := by linarith [htrain.nonneg_LHat₁]
  have hhalf : (1 / 2 : ℝ) ≤ 1 - LHat₁ / lam := by
    have hdiv : LHat₁ / lam ≤ 1 / 2 := (div_le_iff₀ hlam_pos).mpr (by linarith)
    linarith
  have hasym : ∀ u v : H,
      ‖gradient (bmamlTaskObj f fHat lam) u - gradient (bmamlTaskObj f fHat lam) v‖ ≤
        (taskSmoothModulus f fHat L₁ LHat₂ lam v / 2) *
          ‖innerSol fHat lam u - innerSol fHat lam v‖ := fun u v ↦ by
    have hcontr := norm_gradient_bmamlTaskObj_sub_contraction_le htrain htest hlam_pos hlt u v
    have hlow : (1 / 2 : ℝ) *
        ‖gradient (bmamlTaskObj f fHat lam) u - gradient (bmamlTaskObj f fHat lam) v‖ ≤
        (1 - LHat₁ / lam) *
          ‖gradient (bmamlTaskObj f fHat lam) u - gradient (bmamlTaskObj f fHat lam) v‖ :=
      mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
    have hmod : taskSmoothModulus f fHat L₁ LHat₂ lam v / 2 =
        2 * (L₁ + (LHat₂ / lam) * ‖gradient (bmamlTaskObj f fHat lam) v‖) := by
      rw [taskSmoothModulus_apply, smoothConstL0_apply, smoothConstL1_apply]; ring
    rw [hmod]; linarith
  rcases le_total (taskSmoothModulus f fHat L₁ LHat₂ lam θ)
      (taskSmoothModulus f fHat L₁ LHat₂ lam θ') with hle | hle
  · rw [min_eq_left hle, norm_sub_rev (gradient _ θ) _, norm_sub_rev (innerSol _ _ θ) _]
    exact hasym θ' θ
  · rw [min_eq_right hle]
    exact hasym θ θ'

/-- Per-task symmetric-minimum generalized `(L₀, L₁)`-smoothness of `bmamlTaskObj f fHat lam`
in the `2 * LHat₁ ≤ lam` regime. -/
theorem norm_gradient_bmamlTaskObj_sub_le {L₀ L₁ LHat₁ LHat₂ lam : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (θ θ' : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - gradient (bmamlTaskObj f fHat lam) θ'‖ ≤
      min (taskSmoothModulus f fHat L₁ LHat₂ lam θ)
        (taskSmoothModulus f fHat L₁ LHat₂ lam θ') * ‖θ - θ'‖ := by
  have hinner_lip := norm_innerSol_sub_le_two_mul htrain hlam_pos hlam θ θ'
  have hmod_nonneg : 0 ≤ min (taskSmoothModulus f fHat L₁ LHat₂ lam θ)
      (taskSmoothModulus f fHat L₁ LHat₂ lam θ') :=
    le_min (taskSmoothModulus_nonneg f fHat htest.nonneg_L₁ htrain.nonneg_LHat₂ hlam_pos.le θ)
      (taskSmoothModulus_nonneg f fHat htest.nonneg_L₁ htrain.nonneg_LHat₂ hlam_pos.le θ')
  calc ‖gradient (bmamlTaskObj f fHat lam) θ - gradient (bmamlTaskObj f fHat lam) θ'‖
      ≤ (min (taskSmoothModulus f fHat L₁ LHat₂ lam θ)
          (taskSmoothModulus f fHat L₁ LHat₂ lam θ') / 2) *
          ‖innerSol fHat lam θ - innerSol fHat lam θ'‖ :=
        norm_gradient_bmamlTaskObj_sub_le_innerSol htrain htest hlam_pos hlam θ θ'
    _ ≤ (min (taskSmoothModulus f fHat L₁ LHat₂ lam θ)
          (taskSmoothModulus f fHat L₁ LHat₂ lam θ') / 2) * (2 * ‖θ - θ'‖) :=
        mul_le_mul_of_nonneg_left hinner_lip (div_nonneg hmod_nonneg zero_le_two)
    _ = min (taskSmoothModulus f fHat L₁ LHat₂ lam θ)
          (taskSmoothModulus f fHat L₁ LHat₂ lam θ') * ‖θ - θ'‖ := by ring

/-- Sharp per-task symmetric-minimum generalized smoothness of `bmamlTaskObj f fHat lam` under
`IsInnerStronglyConvex lam μ fHat` and `0 < lam`. -/
theorem norm_gradient_bmamlTaskObj_sub_sharp_le {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hinner : IsInnerStronglyConvex lam μ fHat) (hlam_pos : 0 < lam) (θ θ' : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - gradient (bmamlTaskObj f fHat lam) θ'‖ ≤
      min (sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ θ)
        (sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ θ') * ‖θ - θ'‖ := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  set g := gradient (bmamlTaskObj f fHat lam)
  set φ := innerSol fHat lam
  set H₀ := fun z : H ↦ innerHessian fHat lam (φ z)
  have hH₀_eq : ∀ z : H, H₀ z (g z) = lam • gradient f (φ z) := fun z ↦ by
    simp only [H₀, g, φ, gradient_bmamlTaskObj hinner htrain htest.differentiable z, map_smul,
      innerHessian_apply_inverse hinner htrain]
  have hasym : ∀ u v : H,
      ‖g u - g v‖ ≤ sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ v * ‖u - v‖ := fun u v ↦ by
    have hsys : H₀ u (g u - g v) = lam • (gradient f (φ u) - gradient f (φ v)) +
        (fderiv ℝ (gradient fHat) (φ v) - fderiv ℝ (gradient fHat) (φ u)) (g v) := by
      have hdiffH : H₀ v (g v) - H₀ u (g v) =
          (fderiv ℝ (gradient fHat) (φ v) - fderiv ℝ (gradient fHat) (φ u)) (g v) := by
        simp only [H₀, innerHessian_apply, sub_apply]; abel
      rw [map_sub, ← hdiffH, hH₀_eq u, hH₀_eq v, smul_sub]; abel
    have hinv_eq : g u - g v = Ring.inverse (H₀ u)
        (lam • (gradient f (φ u) - gradient f (φ v)) +
          (fderiv ℝ (gradient fHat) (φ v) - fderiv ℝ (gradient fHat) (φ u)) (g v)) := by
      rw [← hsys, inverse_innerHessian_apply hinner htrain]
    set rhs := lam • (gradient f (φ u) - gradient f (φ v)) +
      (fderiv ℝ (gradient fHat) (φ v) - fderiv ℝ (gradient fHat) (φ u)) (g v)
    have hrhs : ‖rhs‖ ≤ (lam * L₁ + LHat₂ * ‖g v‖) * ‖φ u - φ v‖ := by
      have ht1 : ‖lam • (gradient f (φ u) - gradient f (φ v))‖ ≤
          lam * (L₁ * ‖φ u - φ v‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
        exact mul_le_mul_of_nonneg_left (htest.lipschitz_grad (φ u) (φ v)) hlam_pos.le
      have ht2 : ‖(fderiv ℝ (gradient fHat) (φ v) - fderiv ℝ (gradient fHat) (φ u)) (g v)‖ ≤
          LHat₂ * ‖φ u - φ v‖ * ‖g v‖ := by
        have hop := (ContinuousLinearMap.le_opNorm _ (g v)).trans
          (mul_le_mul_of_nonneg_right (htrain.lipschitz_hessian (φ v) (φ u)) (norm_nonneg _))
        rwa [norm_sub_rev (φ v) (φ u)] at hop
      calc ‖rhs‖
          ≤ ‖lam • (gradient f (φ u) - gradient f (φ v))‖ +
              ‖(fderiv ℝ (gradient fHat) (φ v) - fderiv ℝ (gradient fHat) (φ u)) (g v)‖ :=
            norm_add_le _ _
        _ ≤ lam * (L₁ * ‖φ u - φ v‖) + LHat₂ * ‖φ u - φ v‖ * ‖g v‖ := add_le_add ht1 ht2
        _ = (lam * L₁ + LHat₂ * ‖g v‖) * ‖φ u - φ v‖ := by ring
    have hcoef_nonneg : 0 ≤ μ⁻¹ * (lam * L₁ + LHat₂ * ‖g v‖) :=
      mul_nonneg (inv_nonneg.mpr hμ.le)
        (add_nonneg (mul_nonneg hlam_pos.le htest.nonneg_L₁)
          (mul_nonneg htrain.nonneg_LHat₂ (norm_nonneg _)))
    calc ‖g u - g v‖
        = ‖Ring.inverse (H₀ u) rhs‖ := congrArg norm hinv_eq
      _ ≤ ‖Ring.inverse (H₀ u)‖ * ‖rhs‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ μ⁻¹ * ((lam * L₁ + LHat₂ * ‖g v‖) * ‖φ u - φ v‖) :=
          mul_le_mul (norm_inverse_innerHessian_le hinner htrain (φ u)) hrhs
            (norm_nonneg _) (inv_nonneg.mpr hμ.le)
      _ = (μ⁻¹ * (lam * L₁ + LHat₂ * ‖g v‖)) * ‖φ u - φ v‖ := by ring
      _ ≤ (μ⁻¹ * (lam * L₁ + LHat₂ * ‖g v‖)) * ((lam / μ) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left
            (norm_innerSol_sub_le_of_nonneg hinner htrain.differentiable hlam_pos.le u v)
            hcoef_nonneg
      _ = sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ v * ‖u - v‖ := by
          simp only [g, sharpTaskSmoothModulus_apply, sharpSmoothConstL0_apply,
            sharpSmoothConstL1_apply]
          field_simp [hlam_pos.ne', hμ.ne']
  rcases le_total (sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ θ)
      (sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ θ') with hle | hle
  · rw [min_eq_left hle, norm_sub_rev (g θ) _, norm_sub_rev θ θ']
    exact hasym θ' θ
  · rw [min_eq_right hle]
    exact hasym θ θ'

/-- Comparison showing `sharpTaskSmoothModulus` at `μ = lam - LHat₁` refines `taskSmoothModulus`
whenever `0 < lam` and `2 * LHat₁ ≤ lam`. -/
theorem sharpTaskSmoothModulus_le_taskSmoothModulus (f fHat : H → ℝ) {L₁ LHat₁ LHat₂ lam : ℝ}
    (hL₁ : 0 ≤ L₁) (hLHat₂ : 0 ≤ LHat₂) (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (θ : H) :
    sharpTaskSmoothModulus f fHat L₁ LHat₂ lam (lam - LHat₁) θ ≤
      taskSmoothModulus f fHat L₁ LHat₂ lam θ := by
  rw [sharpTaskSmoothModulus_apply, taskSmoothModulus_apply]
  exact add_le_add (sharpSmoothConstL0_le_smoothConstL0 hL₁ hlam_pos hlam)
    (mul_le_mul_of_nonneg_right (sharpSmoothConstL1_le_smoothConstL1 hLHat₂ hlam_pos hlam)
      (norm_nonneg _))

end PerTaskSmoothness

/-! ### Classical Lipschitz-Gradient Smoothness -/

section ClassicalSmoothness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma inv_natCast_mul_sum_const {M : ℕ} (hM : 0 < M) (c : ℝ) :
    (M : ℝ)⁻¹ * ∑ _i : Fin M, c = c := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM_ne]

/-- Uniform per-task meta-gradient bound phrased in terms of `metaGradBound L₀ lam μ`. -/
theorem norm_gradient_bmamlTaskObj_le_metaGradBound {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : H → ℝ} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hlam : 0 ≤ lam) (θ : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ‖ ≤ metaGradBound L₀ lam μ := by
  rw [metaGradBound_apply]
  exact norm_gradient_bmamlTaskObj_le_of_nonneg hinner htrain htest hlam θ

/-- Uniform `M`-task empirical outer meta-gradient bound `metaGradBound L₀ lam μ` (`0 < M`). -/
theorem norm_gradient_bmamlObj_le_metaGradBound {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam : 0 ≤ lam) (θ : H) :
    ‖gradient (bmamlObj f fHat lam) θ‖ ≤ metaGradBound L₀ lam μ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [gradient_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable) θ, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
  calc (M : ℝ)⁻¹ * ‖∑ i : Fin M, gradient (bmamlTaskObj (f i) (fHat i) lam) θ‖
      ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _i : Fin M, metaGradBound L₀ lam μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          norm_gradient_bmamlTaskObj_le_metaGradBound (htrain i) (htest i) (hinner i) hlam θ)
          (inv_nonneg.mpr hM_pos.le)
    _ = metaGradBound L₀ lam μ := inv_natCast_mul_sum_const hM _

/-- Per-task classical Lipschitz-gradient smoothness with constant
`classicalSmoothConst L₀ L₁ LHat₂ lam μ` in the `2 * LHat₁ ≤ lam` regime. -/
theorem norm_gradient_bmamlTaskObj_sub_classical_le {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : H → ℝ} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (θ θ' : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - gradient (bmamlTaskObj f fHat lam) θ'‖ ≤
      classicalSmoothConst L₀ L₁ LHat₂ lam μ * ‖θ - θ'‖ := by
  have hmod_le : min (taskSmoothModulus f fHat L₁ LHat₂ lam θ)
      (taskSmoothModulus f fHat L₁ LHat₂ lam θ') ≤ classicalSmoothConst L₀ L₁ LHat₂ lam μ := by
    refine (min_le_left _ _).trans ?_
    rw [taskSmoothModulus_apply, classicalSmoothConst_apply, mul_comm (metaGradBound _ _ _) _]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left
        (norm_gradient_bmamlTaskObj_le_metaGradBound htrain htest hinner hlam_pos.le θ)
        (smoothConstL1_nonneg htrain.nonneg_LHat₂ hlam_pos.le)) _
  exact (norm_gradient_bmamlTaskObj_sub_le htrain htest hlam_pos hlam θ θ').trans
    (mul_le_mul_of_nonneg_right hmod_le (norm_nonneg _))

/-- Sharp per-task classical Lipschitz-gradient smoothness with constant
`sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ` under `IsInnerStronglyConvex lam μ fHat`. -/
theorem norm_gradient_bmamlTaskObj_sub_classical_sharp_le {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : H → ℝ} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hlam_pos : 0 < lam) (θ θ' : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - gradient (bmamlTaskObj f fHat lam) θ'‖ ≤
      sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ * ‖θ - θ'‖ := by
  have hmod_le : min (sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ θ)
      (sharpTaskSmoothModulus f fHat L₁ LHat₂ lam μ θ') ≤
        sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ := by
    refine (min_le_left _ _).trans ?_
    rw [sharpTaskSmoothModulus_apply, sharpClassicalSmoothConst_apply,
      mul_comm (metaGradBound _ _ _) _]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left
        (norm_gradient_bmamlTaskObj_le_metaGradBound htrain htest hinner hlam_pos.le θ)
        (sharpSmoothConstL1_nonneg htrain.nonneg_LHat₂ hlam_pos.le μ)) _
  exact (norm_gradient_bmamlTaskObj_sub_sharp_le htrain htest hinner hlam_pos θ θ').trans
    (mul_le_mul_of_nonneg_right hmod_le (norm_nonneg _))

private lemma norm_gradient_bmamlObj_sub_le_of_task_lipschitz {M : ℕ}
    {L₀ L₁ LHat₁ LHat₂ lam μ C : ℝ} {f fHat : Fin M → H → ℝ} {θ θ' : H} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (htask : ∀ i : Fin M,
      ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ -
          gradient (bmamlTaskObj (f i) (fHat i) lam) θ'‖ ≤ C * ‖θ - θ'‖) :
    ‖gradient (bmamlObj f fHat lam) θ - gradient (bmamlObj f fHat lam) θ'‖ ≤ C * ‖θ - θ'‖ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [gradient_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable) θ,
    gradient_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable) θ', ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
  calc (M : ℝ)⁻¹ * ‖∑ i : Fin M,
        (gradient (bmamlTaskObj (f i) (fHat i) lam) θ -
          gradient (bmamlTaskObj (f i) (fHat i) lam) θ')‖
      ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ -
            gradient (bmamlTaskObj (f i) (fHat i) lam) θ'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _i : Fin M, C * ‖θ - θ'‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ htask i)
          (inv_nonneg.mpr hM_pos.le)
    _ = C * ‖θ - θ'‖ := inv_natCast_mul_sum_const hM _

/-- Empirical `M`-task outer objective classical Lipschitz-gradient smoothness with constant
`classicalSmoothConst L₀ L₁ LHat₂ lam μ` in the `2 * LHat₁ ≤ lam` regime (`0 < M`). -/
theorem norm_gradient_bmamlObj_sub_classical_le {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (θ θ' : H) :
    ‖gradient (bmamlObj f fHat lam) θ - gradient (bmamlObj f fHat lam) θ'‖ ≤
      classicalSmoothConst L₀ L₁ LHat₂ lam μ * ‖θ - θ'‖ :=
  norm_gradient_bmamlObj_sub_le_of_task_lipschitz hM htrain htest hinner fun i ↦
    norm_gradient_bmamlTaskObj_sub_classical_le (htrain i) (htest i) (hinner i) hlam_pos hlam θ θ'

/-- Sharp empirical `M`-task outer objective classical Lipschitz-gradient smoothness with
constant `sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ` under per-task `IsInnerStronglyConvex`
(`0 < M`). -/
theorem norm_gradient_bmamlObj_sub_classical_sharp_le {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (θ θ' : H) :
    ‖gradient (bmamlObj f fHat lam) θ - gradient (bmamlObj f fHat lam) θ'‖ ≤
      sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ * ‖θ - θ'‖ :=
  norm_gradient_bmamlObj_sub_le_of_task_lipschitz hM htrain htest hinner fun i ↦
    norm_gradient_bmamlTaskObj_sub_classical_sharp_le
      (htrain i) (htest i) (hinner i) hlam_pos θ θ'

end ClassicalSmoothness

/-! ### Multi-Task Outer Objective Generalized Smoothness under Task Similarity -/

section MultiTaskGeneralizedSmoothness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Cauchy–Schwarz bound on the empirical average of per-task meta-gradient norms under
`HasTaskSimilarity f fHat lam ζ` (`0 < M`). -/
theorem sum_norm_gradient_bmamlTaskObj_le {M : ℕ} {f fHat : Fin M → H → ℝ} {lam ζ : ℝ}
    (hM : 0 < M) (hsim : HasTaskSimilarity f fHat lam ζ) (θ : H) :
    (M : ℝ)⁻¹ * ∑ i : Fin M, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ‖ ≤
      ‖gradient (bmamlObj f fHat lam) θ‖ + ζ := by
  obtain ⟨hζ, hvar⟩ := (hasTaskSimilarity_iff f fHat lam ζ).mp hsim
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  set G := gradient (bmamlObj f fHat lam) θ
  set a : Fin M → ℝ := fun i ↦ ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ - G‖
  set S : ℝ := (M : ℝ)⁻¹ * ∑ i : Fin M, a i
  have hS_nonneg : 0 ≤ S :=
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  have hsum_a : ∑ i : Fin M, a i = (M : ℝ) * S := by
    simp only [S, mul_inv_cancel_left₀ hM_ne]
  have hvar_nonneg : 0 ≤ ∑ i : Fin M, (a i - S) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hexpand : ∑ i : Fin M, (a i - S) ^ 2 =
      (∑ i : Fin M, a i ^ 2) - (M : ℝ) * S ^ 2 := by
    have hpt : ∀ i : Fin M, (a i - S) ^ 2 = a i ^ 2 - 2 * S * a i + S ^ 2 := fun i ↦ by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_a]
    ring
  have hS_sq : S ^ 2 ≤ ζ ^ 2 := by
    have hle : (M : ℝ) * S ^ 2 ≤ ∑ i : Fin M, a i ^ 2 := by linarith
    have hdiv : S ^ 2 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, a i ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM_pos.le)
      rwa [inv_mul_cancel_left₀ hM_ne] at hmul
    exact hdiv.trans (hvar θ)
  have hS_le : S ≤ ζ := by nlinarith
  have htri : ∀ i : Fin M,
      ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ‖ ≤ ‖G‖ + a i := fun i ↦ by
    have hsplit : gradient (bmamlTaskObj (f i) (fHat i) lam) θ =
        G + (gradient (bmamlTaskObj (f i) (fHat i) lam) θ - G) := by abel
    simpa [a, ← hsplit] using norm_add_le G (gradient (bmamlTaskObj (f i) (fHat i) lam) θ - G)
  calc (M : ℝ)⁻¹ * ∑ i : Fin M, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ‖
      ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, (‖G‖ + a i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ htri i)
          (inv_nonneg.mpr hM_pos.le)
    _ = ‖G‖ + S := by
        rw [Finset.sum_add_distrib, mul_add, inv_natCast_mul_sum_const hM]
    _ ≤ ‖G‖ + ζ := by linarith

private lemma norm_gradient_bmamlObj_sub_le_of_task_moduli {M : ℕ}
    {L₀ L₁ LHat₁ LHat₂ lam μ ζ c₀ c₁ : ℝ} {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hsim : HasTaskSimilarity f fHat lam ζ) (hc₁ : 0 ≤ c₁)
    (htask : ∀ (i : Fin M) (u v : H),
      ‖gradient (bmamlTaskObj (f i) (fHat i) lam) u -
          gradient (bmamlTaskObj (f i) (fHat i) lam) v‖ ≤
        (c₀ + c₁ * ‖gradient (bmamlTaskObj (f i) (fHat i) lam) v‖) * ‖u - v‖)
    (θ θ' : H) :
    ‖gradient (bmamlObj f fHat lam) θ - gradient (bmamlObj f fHat lam) θ'‖ ≤
      min ((c₀ + c₁ * ζ) + c₁ * ‖gradient (bmamlObj f fHat lam) θ‖)
        ((c₀ + c₁ * ζ) + c₁ * ‖gradient (bmamlObj f fHat lam) θ'‖) * ‖θ - θ'‖ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set G := gradient (bmamlObj f fHat lam)
  have hasym : ∀ u v : H, ‖G u - G v‖ ≤ ((c₀ + c₁ * ζ) + c₁ * ‖G v‖) * ‖u - v‖ := fun u v ↦ by
    have hgrad_u := gradient_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable) u
    have hgrad_v := gradient_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable) v
    have hsum_norm : (M : ℝ)⁻¹ * ∑ i : Fin M,
        (c₀ + c₁ * ‖gradient (bmamlTaskObj (f i) (fHat i) lam) v‖) ≤
        (c₀ + c₁ * ζ) + c₁ * ‖G v‖ := by
      have havg : (M : ℝ)⁻¹ * ∑ i : Fin M,
          (c₀ + c₁ * ‖gradient (bmamlTaskObj (f i) (fHat i) lam) v‖) =
          c₀ + c₁ * ((M : ℝ)⁻¹ * ∑ i : Fin M,
            ‖gradient (bmamlTaskObj (f i) (fHat i) lam) v‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, inv_natCast_mul_sum_const hM]
        ring
      rw [havg]
      have hcs := mul_le_mul_of_nonneg_left (sum_norm_gradient_bmamlTaskObj_le hM hsim v) hc₁
      linarith
    calc ‖G u - G v‖
        = (M : ℝ)⁻¹ * ‖∑ i : Fin M,
            (gradient (bmamlTaskObj (f i) (fHat i) lam) u -
              gradient (bmamlTaskObj (f i) (fHat i) lam) v)‖ := by
          rw [show G u = _ from hgrad_u, show G v = _ from hgrad_v, ← smul_sub,
            ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hM_pos)]
      _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
            ‖gradient (bmamlTaskObj (f i) (fHat i) lam) u -
              gradient (bmamlTaskObj (f i) (fHat i) lam) v‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
            (c₀ + c₁ * ‖gradient (bmamlTaskObj (f i) (fHat i) lam) v‖) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ htask i u v)
            (inv_nonneg.mpr hM_pos.le)
      _ = ((M : ℝ)⁻¹ * ∑ i : Fin M,
            (c₀ + c₁ * ‖gradient (bmamlTaskObj (f i) (fHat i) lam) v‖)) * ‖u - v‖ := by
          rw [← Finset.sum_mul, mul_assoc]
      _ ≤ ((c₀ + c₁ * ζ) + c₁ * ‖G v‖) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right hsum_norm (norm_nonneg _)
  rcases le_total ((c₀ + c₁ * ζ) + c₁ * ‖G θ‖) ((c₀ + c₁ * ζ) + c₁ * ‖G θ'‖) with hle | hle
  · rw [min_eq_left hle, norm_sub_rev (G θ) _, norm_sub_rev θ θ']
    exact hasym θ' θ
  · rw [min_eq_right hle]
    exact hasym θ θ'

/-- Symmetric-minimum generalized smoothness of the empirical `M`-task outer objective
`bmamlObj f fHat lam` under `HasTaskSimilarity f fHat lam ζ` in the `2 * LHat₁ ≤ lam` regime
(`0 < M`). -/
theorem norm_gradient_bmamlObj_sub_le {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam ζ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (θ θ' : H) :
    ‖gradient (bmamlObj f fHat lam) θ - gradient (bmamlObj f fHat lam) θ'‖ ≤
      min (outerSmoothModulus f fHat L₁ LHat₂ lam ζ θ)
        (outerSmoothModulus f fHat L₁ LHat₂ lam ζ θ') * ‖θ - θ'‖ := by
  have i₀ : Fin M := ⟨0, hM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (lam - LHat₁) (fHat i) := fun i ↦
    (htrain i).isInnerStronglyConvex_of_lt hlt
  rw [outerSmoothModulus_apply, outerSmoothModulus_apply]
  exact norm_gradient_bmamlObj_sub_le_of_task_moduli hM htrain htest hinner hsim
    (smoothConstL1_nonneg (htrain i₀).nonneg_LHat₂ hlam_pos.le)
    (fun i u v ↦ (norm_gradient_bmamlTaskObj_sub_le (htrain i) (htest i) hlam_pos hlam u v).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) θ θ'

/-- Sharp symmetric-minimum generalized smoothness of the empirical `M`-task outer objective
`bmamlObj f fHat lam` under per-task `IsInnerStronglyConvex lam μ (fHat i)` and
`HasTaskSimilarity f fHat lam ζ` (`0 < M`). -/
theorem norm_gradient_bmamlObj_sub_sharp_le {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ ζ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (hsim : HasTaskSimilarity f fHat lam ζ) (θ θ' : H) :
    ‖gradient (bmamlObj f fHat lam) θ - gradient (bmamlObj f fHat lam) θ'‖ ≤
      min (sharpOuterSmoothModulus f fHat L₁ LHat₂ lam μ ζ θ)
        (sharpOuterSmoothModulus f fHat L₁ LHat₂ lam μ ζ θ') * ‖θ - θ'‖ := by
  have i₀ : Fin M := ⟨0, hM⟩
  rw [sharpOuterSmoothModulus_apply, sharpOuterSmoothModulus_apply]
  exact norm_gradient_bmamlObj_sub_le_of_task_moduli hM htrain htest hinner hsim
    (sharpSmoothConstL1_nonneg (htrain i₀).nonneg_LHat₂ hlam_pos.le μ)
    (fun i u v ↦
      (norm_gradient_bmamlTaskObj_sub_sharp_le (htrain i) (htest i) (hinner i) hlam_pos u v).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) θ θ'

/-- Comparison showing `sharpOuterSmoothModulus` at `μ = lam - LHat₁` refines
`outerSmoothModulus` whenever `0 < lam`, `2 * LHat₁ ≤ lam`, and `0 ≤ ζ`. -/
theorem sharpOuterSmoothModulus_le_outerSmoothModulus {M : ℕ} (f fHat : Fin M → H → ℝ)
    {L₁ LHat₁ LHat₂ lam ζ : ℝ} (hL₁ : 0 ≤ L₁) (hLHat₂ : 0 ≤ LHat₂) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hζ : 0 ≤ ζ) (θ : H) :
    sharpOuterSmoothModulus f fHat L₁ LHat₂ lam (lam - LHat₁) ζ θ ≤
      outerSmoothModulus f fHat L₁ LHat₂ lam ζ θ := by
  rw [sharpOuterSmoothModulus_apply, outerSmoothModulus_apply]
  have hc₁ := sharpSmoothConstL1_le_smoothConstL1 hLHat₂ hlam_pos hlam
  exact add_le_add (add_le_add (sharpSmoothConstL0_le_smoothConstL0 hL₁ hlam_pos hlam)
      (mul_le_mul_of_nonneg_right hc₁ hζ))
    (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _))

end MultiTaskGeneralizedSmoothness

end Papers.arxiv_2409_03682
