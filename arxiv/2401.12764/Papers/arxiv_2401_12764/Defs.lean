module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh T. Doan, "Fast Nonlinear
   Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity",
   arXiv:2401.12764, https://arxiv.org/abs/2401.12764. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Fast Nonlinear Two-Time-Scale Stochastic Approximation: Core Definitions

This module defines the coupled nonlinear root-finding problem, the Lipschitz and strong
monotonicity assumptions, the Ruppert–Polyak operator-averaging two-time-scale stochastic
approximation recurrence, its residual variables, its candidate Lyapunov function, and the
harmonic step-size schedule for Thinh T. Doan's `arXiv:2401.12764` (2024).

All results are stated on a general real inner product space `E` (specializing to
`EuclideanSpace ℝ (Fin d)`) and proved under standard Lean axioms.

## Main declarations

- `IsCoupledRoot`: root condition `F xStar yStar = 0 ∧ G xStar yStar = 0`.
- `IsCoupledLipschitz`: coupled zero-section `F (H y) y = 0` and global `L`-Lipschitz continuity
  of `H`, `F`, and `G`.
- `IsCoupledStronglyMonotone`: uniform `μF`-strong monotonicity of `F (·, y)` and one-point
  `μG`-strong monotonicity of `y ↦ G (H y) y` at `yStar` with `0 < μG ≤ μF`.
- `Iterate`, `fastTSAStep`, `fastTSAIter`: the four-component iterate `(f_k, g_k, x_k, y_k)` and
  its coupled recurrence.
- `deltaF`, `deltaG`, `xHat`, `yHat`: operator-estimation and iterate residuals.
- `lyapunov`: candidate Lyapunov function `‖Δf‖² + ‖Δg‖² + ‖x̂‖² + ‖ŷ‖²`.
- `harmonicStep`: step-size schedule `k ↦ C / (k + h + 1)`, bridged to
  `ProbabilityTheory.polyStepSize`.

## Source correspondence

- `prob:FG` (`intro.tex:5-11`): `IsCoupledRoot`.
- `alg:x-accelerated`, `alg:y-accelerated` (`AccTSA.tex:4-18`): `Iterate`, `fastTSAStep`,
  `fastTSAIter`.
- `assump:smooth`, `assump:smooth:ineq` (`AccTSA.tex:32-46`): `IsCoupledLipschitz`.
- `assump:sm`, `assump:sm:F:ineq`, `assump:sm:G:ineq` (`AccTSA.tex:48-58`):
  `IsCoupledStronglyMonotone`, `IsCoupledRoot.unique`.
- `alg:xyhat` (`results.tex:5-10`): `deltaF`, `deltaG`, `xHat`, `yHat`.
- `step-sizes` (`results.tex:17-22`): `harmonicStep`, `harmonicStep_eq_polyStepSize`.
- `Lyapunov` (`prelim.tex:261-263`): `lyapunov`.

## Formalization Notes

None in the definitions collected in this module; see `README.md#formalization-notes` for
statement discrepancies in later convergence bounds.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2401_12764

section RootDef

variable {E : Type*} [Zero E]

/-- A pair `(xStar, yStar)` is a coupled root of operators `F, G : E → E → E` if both
`F xStar yStar = 0` and `G xStar yStar = 0`. -/
def IsCoupledRoot (F G : E → E → E) (xStar yStar : E) : Prop :=
  F xStar yStar = 0 ∧ G xStar yStar = 0

@[simp, grind =] theorem isCoupledRoot_iff {F G : E → E → E} {xStar yStar : E} :
    IsCoupledRoot F G xStar yStar ↔ F xStar yStar = 0 ∧ G xStar yStar = 0 := by rfl

end RootDef

section LipschitzAssump

variable {E : Type*} [NormedAddCommGroup E]

/-- Smoothness / global Lipschitz assumption for coupled operators `F`, `G` with zero-section `H`:
`L > 0`, `F (H y) y = 0` for all `y`, `H` is `L`-Lipschitz, and `F`, `G` are jointly `L`-Lipschitz
with respect to the `ℓ¹` sum of component norms. -/
def IsCoupledLipschitz (F G : E → E → E) (H : E → E) (L : ℝ) : Prop :=
  0 < L ∧
    (∀ y, F (H y) y = 0) ∧
    (∀ y₁ y₂, ‖H y₁ - H y₂‖ ≤ L * ‖y₁ - y₂‖) ∧
    (∀ x₁ x₂ y₁ y₂, ‖F x₁ y₁ - F x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
    (∀ x₁ x₂ y₁ y₂, ‖G x₁ y₁ - G x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))

@[simp, grind =] theorem isCoupledLipschitz_iff {F G : E → E → E} {H : E → E} {L : ℝ} :
    IsCoupledLipschitz F G H L ↔
      0 < L ∧
        (∀ y, F (H y) y = 0) ∧
        (∀ y₁ y₂, ‖H y₁ - H y₂‖ ≤ L * ‖y₁ - y₂‖) ∧
        (∀ x₁ x₂ y₁ y₂, ‖F x₁ y₁ - F x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
        (∀ x₁ x₂ y₁ y₂, ‖G x₁ y₁ - G x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := by rfl

/-- Positivity of the Lipschitz constant `L`. -/
theorem IsCoupledLipschitz.L_pos {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) : 0 < L := h.1

/-- Nonnegativity of the Lipschitz constant `L`. -/
theorem IsCoupledLipschitz.L_nonneg {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) : 0 ≤ L := h.1.le

/-- Zero-section identity `F (H y) y = 0`. -/
theorem IsCoupledLipschitz.F_H_eq_zero {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) (y : E) : F (H y) y = 0 := h.2.1 y

/-- Global `L`-Lipschitz inequality for `H`. -/
theorem IsCoupledLipschitz.H_lip {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) (y₁ y₂ : E) : ‖H y₁ - H y₂‖ ≤ L * ‖y₁ - y₂‖ :=
  h.2.2.1 y₁ y₂

/-- Joint global `L`-Lipschitz inequality for `F`. -/
theorem IsCoupledLipschitz.F_lip {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) (x₁ x₂ y₁ y₂ : E) :
    ‖F x₁ y₁ - F x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := h.2.2.2.1 x₁ x₂ y₁ y₂

/-- Joint global `L`-Lipschitz inequality for `G`. -/
theorem IsCoupledLipschitz.G_lip {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) (x₁ x₂ y₁ y₂ : E) :
    ‖G x₁ y₁ - G x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := h.2.2.2.2 x₁ x₂ y₁ y₂

/-- Lipschitz bound on `F` in its first argument with fixed `y`. -/
theorem IsCoupledLipschitz.F_lip_left {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) (x₁ x₂ y : E) :
    ‖F x₁ y - F x₂ y‖ ≤ L * ‖x₁ - x₂‖ := by
  simpa only [sub_self, norm_zero, add_zero] using h.F_lip x₁ x₂ y y

/-- Lipschitz bound on `G` in its first argument with fixed `y`. -/
theorem IsCoupledLipschitz.G_lip_left {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) (x₁ x₂ y : E) :
    ‖G x₁ y - G x₂ y‖ ≤ L * ‖x₁ - x₂‖ := by
  simpa only [sub_self, norm_zero, add_zero] using h.G_lip x₁ x₂ y y

/-- Global Lipschitz bound on the reduced slow operator `y ↦ G (H y) y`. -/
theorem IsCoupledLipschitz.G_H_lip {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) (y₁ y₂ : E) :
    ‖G (H y₁) y₁ - G (H y₂) y₂‖ ≤ L * (1 + L) * ‖y₁ - y₂‖ := by
  have h1 := h.G_lip (H y₁) (H y₂) y₁ y₂
  have h2 := h.H_lip y₁ y₂
  nlinarith [h.L_nonneg, norm_nonneg (y₁ - y₂)]

/-- Continuity of `H` from `IsCoupledLipschitz`. -/
theorem IsCoupledLipschitz.continuous_H {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) : Continuous H :=
  ((lipschitzWith_iff_norm_sub_le (C := ⟨L, h.L_nonneg⟩)).mpr h.H_lip).continuous

/-- Joint continuity of `Function.uncurry F` from `IsCoupledLipschitz`. -/
theorem IsCoupledLipschitz.continuous_F {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) : Continuous (Function.uncurry F) := by
  have h2L : 0 ≤ 2 * L := by linarith [h.L_nonneg]
  refine ((lipschitzWith_iff_norm_sub_le (C := ⟨2 * L, h2L⟩)).mpr ?_).continuous
  intro p₁ p₂
  calc
    ‖Function.uncurry F p₁ - Function.uncurry F p₂‖
        = ‖F p₁.1 p₁.2 - F p₂.1 p₂.2‖ := rfl
    _ ≤ L * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) := h.F_lip p₁.1 p₂.1 p₁.2 p₂.2
    _ ≤ L * (‖p₁ - p₂‖ + ‖p₁ - p₂‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_fst_le (p₁ - p₂)) (norm_snd_le (p₁ - p₂))) h.L_nonneg
    _ = (2 * L) * ‖p₁ - p₂‖ := by ring

/-- Joint continuity of `Function.uncurry G` from `IsCoupledLipschitz`. -/
theorem IsCoupledLipschitz.continuous_G {F G : E → E → E} {H : E → E} {L : ℝ}
    (h : IsCoupledLipschitz F G H L) : Continuous (Function.uncurry G) := by
  have h2L : 0 ≤ 2 * L := by linarith [h.L_nonneg]
  refine ((lipschitzWith_iff_norm_sub_le (C := ⟨2 * L, h2L⟩)).mpr ?_).continuous
  intro p₁ p₂
  calc
    ‖Function.uncurry G p₁ - Function.uncurry G p₂‖
        = ‖G p₁.1 p₁.2 - G p₂.1 p₂.2‖ := rfl
    _ ≤ L * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) := h.G_lip p₁.1 p₂.1 p₁.2 p₂.2
    _ ≤ L * (‖p₁ - p₂‖ + ‖p₁ - p₂‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_fst_le (p₁ - p₂)) (norm_snd_le (p₁ - p₂))) h.L_nonneg
    _ = (2 * L) * ‖p₁ - p₂‖ := by ring

end LipschitzAssump

section StronglyMonotoneAssump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong monotonicity assumption for coupled operators `F`, `G` with zero-section `H` and slow
root `yStar`: `0 < μG ≤ μF`, `F (·, y)` is uniformly `μF`-strongly monotone for every `y`, and
`y ↦ G (H y) y` is one-point `μG`-strongly monotone with respect to `yStar`. -/
def IsCoupledStronglyMonotone (F G : E → E → E) (H : E → E) (yStar : E) (μF μG : ℝ) : Prop :=
  0 < μG ∧ μG ≤ μF ∧
    (∀ x z y, μF * ‖x - z‖ ^ 2 ≤ ⟪x - z, F x y - F z y⟫_ℝ) ∧
    (∀ y, μG * ‖y - yStar‖ ^ 2 ≤ ⟪y - yStar, G (H y) y⟫_ℝ)

@[simp, grind =] theorem isCoupledStronglyMonotone_iff {F G : E → E → E} {H : E → E} {yStar : E}
    {μF μG : ℝ} :
    IsCoupledStronglyMonotone F G H yStar μF μG ↔
      0 < μG ∧ μG ≤ μF ∧
        (∀ x z y, μF * ‖x - z‖ ^ 2 ≤ ⟪x - z, F x y - F z y⟫_ℝ) ∧
        (∀ y, μG * ‖y - yStar‖ ^ 2 ≤ ⟪y - yStar, G (H y) y⟫_ℝ) := by rfl

/-- Positivity of `μG`. -/
theorem IsCoupledStronglyMonotone.muG_pos {F G : E → E → E} {H : E → E} {yStar : E} {μF μG : ℝ}
    (h : IsCoupledStronglyMonotone F G H yStar μF μG) : 0 < μG := h.1

/-- Ordering `μG ≤ μF`. -/
theorem IsCoupledStronglyMonotone.muG_le_muF {F G : E → E → E} {H : E → E} {yStar : E} {μF μG : ℝ}
    (h : IsCoupledStronglyMonotone F G H yStar μF μG) : μG ≤ μF := h.2.1

/-- Positivity of `μF`. -/
theorem IsCoupledStronglyMonotone.muF_pos {F G : E → E → E} {H : E → E} {yStar : E} {μF μG : ℝ}
    (h : IsCoupledStronglyMonotone F G H yStar μF μG) : 0 < μF := lt_of_lt_of_le h.1 h.2.1

/-- Uniform `μF`-strong monotonicity of `F` in its first argument. -/
theorem IsCoupledStronglyMonotone.F_mono {F G : E → E → E} {H : E → E} {yStar : E} {μF μG : ℝ}
    (h : IsCoupledStronglyMonotone F G H yStar μF μG) (x z y : E) :
    μF * ‖x - z‖ ^ 2 ≤ ⟪x - z, F x y - F z y⟫_ℝ := h.2.2.1 x z y

/-- One-point `μG`-strong monotonicity of `y ↦ G (H y) y` at `yStar`. -/
theorem IsCoupledStronglyMonotone.G_mono {F G : E → E → E} {H : E → E} {yStar : E} {μF μG : ℝ}
    (h : IsCoupledStronglyMonotone F G H yStar μF μG) (y : E) :
    μG * ‖y - yStar‖ ^ 2 ≤ ⟪y - yStar, G (H y) y⟫_ℝ := h.2.2.2 y

/-- If `F x y = 0` under `IsCoupledLipschitz` and `IsCoupledStronglyMonotone`, then `x = H y`. -/
theorem eq_H_of_F_eq_zero {F G : E → E → E} {H : E → E} {yStar : E} {L μF μG : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {x y : E} (hx : F x y = 0) : x = H y := by
  have hmono := hsm.F_mono x (H y) y
  rw [hx, hlip.F_H_eq_zero y, sub_self, inner_zero_right] at hmono
  have hsq : ‖x - H y‖ ^ 2 ≤ 0 := by nlinarith [hsm.muF_pos]
  have hzero : ‖x - H y‖ = 0 := by nlinarith [norm_nonneg (x - H y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Any coupled root `(xStar, yStar)` satisfies `xStar = H yStar`. -/
theorem IsCoupledRoot.eq_H {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG) : xStar = H yStar :=
  eq_H_of_F_eq_zero hlip hsm hroot.1

/-- Any coupled root `(xStar, yStar)` satisfies `G (H yStar) yStar = 0`. -/
theorem IsCoupledRoot.G_H_eq_zero {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG) : G (H yStar) yStar = 0 := by
  rw [← hroot.eq_H hlip hsm]
  exact hroot.2

/-- Uniqueness of the coupled root `(xStar, yStar)` under Lipschitz continuity and strong
monotonicity. -/
theorem IsCoupledRoot.unique {F G : E → E → E} {H : E → E} {xStar yStar x y : E} {L μF μG : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    (hxy : IsCoupledRoot F G x y) : x = xStar ∧ y = yStar := by
  have hxH : x = H y := eq_H_of_F_eq_zero hlip hsm hxy.1
  have hGHy : G (H y) y = 0 := by rw [← hxH]; exact hxy.2
  have hmono := hsm.G_mono y
  rw [hGHy, inner_zero_right] at hmono
  have hsq : ‖y - yStar‖ ^ 2 ≤ 0 := by nlinarith [hsm.muG_pos]
  have hy : y = yStar := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - yStar)]))
  refine ⟨?_, hy⟩
  rw [hxH, hy, ← hroot.eq_H hlip hsm]

/-- In a nontrivial real inner product space, `μF ≤ L` follows from uniform `μF`-strong
monotonicity and `L`-Lipschitz continuity of `F`. -/
theorem IsCoupledStronglyMonotone.muF_le_lip [Nontrivial E]
    {F G : E → E → E} {H : E → E} {yStar : E} {L μF μG : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG) : μF ≤ L := by
  obtain ⟨x, z, hxz⟩ := exists_pair_ne E
  have hnorm_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have h1 : μF * ‖x - z‖ ^ 2 ≤ ⟪x - z, F x yStar - F z yStar⟫_ℝ := hsm.F_mono x z yStar
  have h2 : ⟪x - z, F x yStar - F z yStar⟫_ℝ ≤ ‖x - z‖ * ‖F x yStar - F z yStar‖ :=
    real_inner_le_norm _ _
  have h3 : ‖F x yStar - F z yStar‖ ≤ L * ‖x - z‖ := hlip.F_lip_left x z yStar
  have h4 : μF * ‖x - z‖ ^ 2 ≤ L * ‖x - z‖ ^ 2 := by nlinarith [hnorm_pos]
  have hsq_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  nlinarith

/-- In a nontrivial real inner product space, `μG ≤ L` follows from `μG ≤ μF ≤ L`. -/
theorem IsCoupledStronglyMonotone.muG_le_lip [Nontrivial E]
    {F G : E → E → E} {H : E → E} {yStar : E} {L μF μG : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG) : μG ≤ L :=
  le_trans hsm.muG_le_muF (hsm.muF_le_lip hlip)

end StronglyMonotoneAssump

section Algorithm

/-- Four-component iterate `(f, g, x, y)` of the fast two-time-scale stochastic approximation
algorithm with Ruppert–Polyak operator averaging. -/
@[ext]
structure Iterate (E : Type*) where
  /-- Averaged estimate `f_k` of the fast operator `F(x_k, y_k)`. -/
  f : E
  /-- Averaged estimate `g_k` of the slow operator `G(x_k, y_k)`. -/
  g : E
  /-- Fast-time-scale iterate `x_k`. -/
  x : E
  /-- Slow-time-scale iterate `y_k`. -/
  y : E

section Residuals

variable {E : Type*} [AddCommGroup E]

/-- Fast operator estimation residual `Δf = f - F(x, y)`. -/
def deltaF (F : E → E → E) (s : Iterate E) : E := s.f - F s.x s.y

theorem deltaF_def (F : E → E → E) : deltaF F = fun s ↦ s.f - F s.x s.y := by rfl

@[simp, grind =] theorem deltaF_apply (F : E → E → E) (s : Iterate E) :
    deltaF F s = s.f - F s.x s.y := by rfl

/-- Slow operator estimation residual `Δg = g - G(x, y)`. -/
def deltaG (G : E → E → E) (s : Iterate E) : E := s.g - G s.x s.y

theorem deltaG_def (G : E → E → E) : deltaG G = fun s ↦ s.g - G s.x s.y := by rfl

@[simp, grind =] theorem deltaG_apply (G : E → E → E) (s : Iterate E) :
    deltaG G s = s.g - G s.x s.y := by rfl

/-- Fast iterate tracking residual `x̂ = x - H(y)`. -/
def xHat (H : E → E) (s : Iterate E) : E := s.x - H s.y

theorem xHat_def (H : E → E) : xHat H = fun s ↦ s.x - H s.y := by rfl

@[simp, grind =] theorem xHat_apply (H : E → E) (s : Iterate E) :
    xHat H s = s.x - H s.y := by rfl

/-- Slow iterate residual `ŷ = y - yStar`. -/
def yHat (yStar : E) (s : Iterate E) : E := s.y - yStar

theorem yHat_def (yStar : E) : yHat yStar = fun s ↦ s.y - yStar := by rfl

@[simp, grind =] theorem yHat_apply (yStar : E) (s : Iterate E) :
    yHat yStar s = s.y - yStar := by rfl

end Residuals

section StepDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One deterministic/sample-path transition of the fast two-time-scale stochastic approximation
algorithm with step sizes `(lam, gam, alp, bet)` and noise pair `(ξ, ψ)`. -/
def fastTSAStep (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E) (s : Iterate E) : Iterate E :=
  { f := (1 - lam) • s.f + lam • (F s.x s.y + ξ)
    g := (1 - gam) • s.g + gam • (G s.x s.y + ψ)
    x := s.x - alp • s.f
    y := s.y - bet • s.g }

theorem fastTSAStep_def (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E) (s : Iterate E) :
    fastTSAStep F G lam gam alp bet ξ ψ s =
      { f := (1 - lam) • s.f + lam • (F s.x s.y + ξ)
        g := (1 - gam) • s.g + gam • (G s.x s.y + ψ)
        x := s.x - alp • s.f
        y := s.y - bet • s.g } := by rfl

@[simp, grind =] theorem fastTSAStep_f (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E)
    (s : Iterate E) :
    (fastTSAStep F G lam gam alp bet ξ ψ s).f = (1 - lam) • s.f + lam • (F s.x s.y + ξ) := by rfl

@[simp, grind =] theorem fastTSAStep_g (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E)
    (s : Iterate E) :
    (fastTSAStep F G lam gam alp bet ξ ψ s).g = (1 - gam) • s.g + gam • (G s.x s.y + ψ) := by rfl

@[simp, grind =] theorem fastTSAStep_x (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E)
    (s : Iterate E) :
    (fastTSAStep F G lam gam alp bet ξ ψ s).x = s.x - alp • s.f := by rfl

@[simp, grind =] theorem fastTSAStep_y (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E)
    (s : Iterate E) :
    (fastTSAStep F G lam gam alp bet ξ ψ s).y = s.y - bet • s.g := by rfl

/-- Sample-path sequence `{f_k, g_k, x_k, y_k}_{k ≥ 0}` generated by the fast two-time-scale
stochastic approximation updates from initial iterate `s₀`. -/
def fastTSAIter (F G : E → E → E) (lam gam alp bet : ℕ → ℝ) (ξ ψ : ℕ → E) (s₀ : Iterate E) :
    ℕ → Iterate E
  | 0 => s₀
  | k + 1 =>
    fastTSAStep F G (lam k) (gam k) (alp k) (bet k) (ξ k) (ψ k)
      (fastTSAIter F G lam gam alp bet ξ ψ s₀ k)

theorem fastTSAIter_def (F G : E → E → E) (lam gam alp bet : ℕ → ℝ) (ξ ψ : ℕ → E)
    (s₀ : Iterate E) (k : ℕ) :
    fastTSAIter F G lam gam alp bet ξ ψ s₀ k =
      match k with
      | 0 => s₀
      | n + 1 =>
        fastTSAStep F G (lam n) (gam n) (alp n) (bet n) (ξ n) (ψ n)
          (fastTSAIter F G lam gam alp bet ξ ψ s₀ n) := by
  cases k <;> rfl

@[simp, grind =] theorem fastTSAIter_zero (F G : E → E → E) (lam gam alp bet : ℕ → ℝ)
    (ξ ψ : ℕ → E) (s₀ : Iterate E) :
    fastTSAIter F G lam gam alp bet ξ ψ s₀ 0 = s₀ := by rfl

@[simp, grind =] theorem fastTSAIter_succ (F G : E → E → E) (lam gam alp bet : ℕ → ℝ)
    (ξ ψ : ℕ → E) (s₀ : Iterate E) (k : ℕ) :
    fastTSAIter F G lam gam alp bet ξ ψ s₀ (k + 1) =
      fastTSAStep F G (lam k) (gam k) (alp k) (bet k) (ξ k) (ψ k)
        (fastTSAIter F G lam gam alp bet ξ ψ s₀ k) := by rfl

/-- When `lam = 1` and `gam = 1`, the operator averages reset directly to the current noisy
operator samples `F(x, y) + ξ` and `G(x, y) + ψ`. -/
theorem fastTSAStep_one_one (F G : E → E → E) (alp bet : ℝ) (ξ ψ : E) (s : Iterate E) :
    (fastTSAStep F G 1 1 alp bet ξ ψ s).f = F s.x s.y + ξ ∧
      (fastTSAStep F G 1 1 alp bet ξ ψ s).g = G s.x s.y + ψ := by
  simp only [fastTSAStep_f, fastTSAStep_g, sub_self, zero_smul, one_smul, zero_add, and_self]

/-- Residual rewrite of the fast iterate update:
`x_{k+1} = x_k - α_k F(x_k, y_k) - α_k Δf_k`. -/
theorem fastTSAStep_x_eq_sub_deltaF (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E)
    (s : Iterate E) :
    (fastTSAStep F G lam gam alp bet ξ ψ s).x =
      s.x - alp • F s.x s.y - alp • deltaF F s := by
  simp only [fastTSAStep_x, deltaF_apply, smul_sub, sub_sub_sub_cancel_right]

/-- Residual rewrite of the slow iterate update:
`y_{k+1} = y_k - β_k G(x_k, y_k) - β_k Δg_k`. -/
theorem fastTSAStep_y_eq_sub_deltaG (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E)
    (s : Iterate E) :
    (fastTSAStep F G lam gam alp bet ξ ψ s).y =
      s.y - bet • G s.x s.y - bet • deltaG G s := by
  simp only [fastTSAStep_y, deltaG_apply, smul_sub, sub_sub_sub_cancel_right]

/-- Exact one-step recursion for the fast operator residual `Δf`. -/
theorem deltaF_fastTSAStep (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E) (s : Iterate E) :
    deltaF F (fastTSAStep F G lam gam alp bet ξ ψ s) =
      (1 - lam) • deltaF F s +
        (F s.x s.y - F (s.x - alp • s.f) (s.y - bet • s.g)) + lam • ξ := by
  simp only [deltaF_apply, fastTSAStep_f, fastTSAStep_x, fastTSAStep_y, sub_smul, one_smul,
    smul_sub, smul_add]
  abel

/-- Exact one-step recursion for the slow operator residual `Δg`. -/
theorem deltaG_fastTSAStep (F G : E → E → E) (lam gam alp bet : ℝ) (ξ ψ : E) (s : Iterate E) :
    deltaG G (fastTSAStep F G lam gam alp bet ξ ψ s) =
      (1 - gam) • deltaG G s +
        (G s.x s.y - G (s.x - alp • s.f) (s.y - bet • s.g)) + gam • ψ := by
  simp only [deltaG_apply, fastTSAStep_g, fastTSAStep_x, fastTSAStep_y, sub_smul, one_smul,
    smul_sub, smul_add]
  abel

end StepDefs

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E]

/-- Candidate Lyapunov function `V(s) = ‖Δf‖² + ‖Δg‖² + ‖x̂‖² + ‖ŷ‖²`. -/
noncomputable def lyapunov (F G : E → E → E) (H : E → E) (yStar : E) (s : Iterate E) : ℝ :=
  ‖deltaF F s‖ ^ 2 + ‖deltaG G s‖ ^ 2 + ‖xHat H s‖ ^ 2 + ‖yHat yStar s‖ ^ 2

theorem lyapunov_def (F G : E → E → E) (H : E → E) (yStar : E) :
    lyapunov F G H yStar = fun s ↦
      ‖deltaF F s‖ ^ 2 + ‖deltaG G s‖ ^ 2 + ‖xHat H s‖ ^ 2 + ‖yHat yStar s‖ ^ 2 := by rfl

@[simp, grind =] theorem lyapunov_apply (F G : E → E → E) (H : E → E) (yStar : E) (s : Iterate E) :
    lyapunov F G H yStar s =
      ‖deltaF F s‖ ^ 2 + ‖deltaG G s‖ ^ 2 + ‖xHat H s‖ ^ 2 + ‖yHat yStar s‖ ^ 2 := by rfl

/-- The candidate Lyapunov function is always nonnegative. -/
theorem lyapunov_nonneg (F G : E → E → E) (H : E → E) (yStar : E) (s : Iterate E) :
    0 ≤ lyapunov F G H yStar s := by
  rw [lyapunov_apply]
  positivity

/-- The slow iterate squared error `‖y - yStar‖²` is bounded above by the Lyapunov function. -/
theorem norm_y_sub_star_sq_le_lyapunov (F G : E → E → E) (H : E → E) (yStar : E) (s : Iterate E) :
    ‖s.y - yStar‖ ^ 2 ≤ lyapunov F G H yStar s := by
  rw [lyapunov_apply, yHat_apply]
  nlinarith [sq_nonneg ‖deltaF F s‖, sq_nonneg ‖deltaG G s‖, sq_nonneg ‖xHat H s‖]

/-- The fast iterate squared error `‖x - xStar‖²` is bounded by `2 * max 1 (L ^ 2) * V(s)` when
`xStar = H yStar` and `H` is `L`-Lipschitz. -/
theorem norm_x_sub_star_sq_le_lyapunov {F G : E → E → E} {H : E → E} {xStar yStar : E} {L : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hxStar : xStar = H yStar) (s : Iterate E) :
    ‖s.x - xStar‖ ^ 2 ≤ 2 * max 1 (L ^ 2) * lyapunov F G H yStar s := by
  have htri : ‖s.x - xStar‖ ≤ ‖xHat H s‖ + L * ‖yHat yStar s‖ := by
    calc
      ‖s.x - xStar‖ = ‖(s.x - H s.y) + (H s.y - H yStar)‖ := by rw [hxStar, sub_add_sub_cancel]
      _ ≤ ‖s.x - H s.y‖ + ‖H s.y - H yStar‖ := norm_add_le _ _
      _ ≤ ‖xHat H s‖ + L * ‖yHat yStar s‖ := by
          rw [xHat_apply, yHat_apply]
          gcongr
          exact hlip.H_lip s.y yStar
  have hsq : ‖s.x - xStar‖ ^ 2 ≤ 2 * ‖xHat H s‖ ^ 2 + 2 * L ^ 2 * ‖yHat yStar s‖ ^ 2 := by
    have h1 : ‖s.x - xStar‖ ^ 2 ≤ (‖xHat H s‖ + L * ‖yHat yStar s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖xHat H s‖ - L * ‖yHat yStar s‖)]
  have hm1 : (1 : ℝ) ≤ max 1 (L ^ 2) := le_max_left _ _
  have hm2 : L ^ 2 ≤ max 1 (L ^ 2) := le_max_right _ _
  have hm0 : 0 ≤ max 1 (L ^ 2) := le_trans zero_le_one hm1
  rw [lyapunov_apply]
  nlinarith [sq_nonneg ‖deltaF F s‖, sq_nonneg ‖deltaG G s‖, sq_nonneg ‖xHat H s‖,
    sq_nonneg ‖yHat yStar s‖]

end Lyapunov

end Algorithm

section StepSizes

/-- Harmonic step-size schedule `k ↦ C / (k + h + 1)`. -/
noncomputable def harmonicStep (C h : ℝ) (k : ℕ) : ℝ := C / ((k : ℝ) + h + 1)

theorem harmonicStep_def (C h : ℝ) : harmonicStep C h = fun k : ℕ ↦ C / ((k : ℝ) + h + 1) := by
  rfl

@[simp, grind =] theorem harmonicStep_apply (C h : ℝ) (k : ℕ) :
    harmonicStep C h k = C / ((k : ℝ) + h + 1) := by rfl

/-- Identification of `harmonicStep C h` with `ProbabilityTheory.polyStepSize C (h + 1) 1`. -/
theorem harmonicStep_eq_polyStepSize (C h : ℝ) (k : ℕ) :
    harmonicStep C h k = ProbabilityTheory.polyStepSize C (h + 1) 1 k := by
  rw [harmonicStep_apply, ProbabilityTheory.polyStepSize_apply, Real.rpow_one, add_assoc]

/-- Positivity of `harmonicStep C h k` when `C > 0` and `h > -1`. -/
theorem harmonicStep_pos {C h : ℝ} (hC : 0 < C) (hh : -1 < h) (k : ℕ) :
    0 < harmonicStep C h k := by
  rw [harmonicStep_apply]
  apply div_pos hC
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- Nonnegativity of `harmonicStep C h k` when `C ≥ 0` and `h > -1`. -/
theorem harmonicStep_nonneg {C h : ℝ} (hC : 0 ≤ C) (hh : -1 < h) (k : ℕ) :
    0 ≤ harmonicStep C h k := by
  rw [harmonicStep_apply]
  apply div_nonneg hC
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- Ratio of two harmonic step sizes with the same shift `h` is constant `C₁ / C₂`. -/
theorem harmonicStep_div {C₁ C₂ h : ℝ} (hh : -1 < h) (k : ℕ) :
    harmonicStep C₁ h k / harmonicStep C₂ h k = C₁ / C₂ := by
  have hden : (k : ℝ) + h + 1 ≠ 0 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [harmonicStep_apply, harmonicStep_apply, div_div_div_cancel_right₀ hden]

/-- Upper bound `harmonicStep C h k ≤ C / (h + 1)` when `C ≥ 0` and `h > -1`. -/
theorem harmonicStep_le_init {C h : ℝ} (hC : 0 ≤ C) (hh : -1 < h) (k : ℕ) :
    harmonicStep C h k ≤ C / (h + 1) := by
  rw [harmonicStep_apply]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact div_le_div_of_nonneg_left hC (by linarith) (by linarith)

end StepSizes

end Papers.arxiv_2401_12764
