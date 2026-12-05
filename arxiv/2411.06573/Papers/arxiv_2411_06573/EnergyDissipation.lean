module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahao Zhang, Christian Moya, Guang Lin,
   "An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing
   Unconstrained Optimization with VAV method", arXiv:2411.06573 (v1),
   https://arxiv.org/abs/2411.06573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SG-SAV and VAV / ERSAV Dynamics and Unconditional Energy Dissipation

Formalization of the Stochastic Gradient Scalar Auxiliary Variable (SG-SAV) update equations,
the Relaxed SAV (RSAV) analytical quadratic solver, the coordinate-wise Vector Auxiliary Variable
(VAV / ERSAV) scheme, and the unconditional energy dissipation theorems from Zhang, Moya, and
Lin (`arXiv:2411.06573v1`).

## Main declarations

* `Papers.«arxiv-2411.06573».IsSgSavStep`, `Papers.«arxiv-2411.06573».sgSavNextR`,
  `Papers.«arxiv-2411.06573».sgSavNextX`, `Papers.«arxiv-2411.06573».isSgSavStep_iff_eq`:
  coupled implicit SG-SAV step equations and their unique closed-form solution.
* `Papers.«arxiv-2411.06573».sgSav_pathwise_energy_dissipation`,
  `Papers.«arxiv-2411.06573».sgSav_expected_energy_dissipation`:
  pathwise and expected unconditional energy dissipation for SG-SAV.
* `Papers.«arxiv-2411.06573».sgSavTrajX`, `Papers.«arxiv-2411.06573».sgSavTrajR`,
  `Papers.«arxiv-2411.06573».sum_sgSav_energy_drop`:
  multi-step SG-SAV trajectory and telescoping energy dissipation sum.
* `Papers.«arxiv-2411.06573».rsavRelaxCoeff`,
  `Papers.«arxiv-2411.06573».rsavQuad_eval_rsavRelaxCoeff_nonpos`,
  `Papers.«arxiv-2411.06573».rsavRelaxCoeff_le_of_quad_nonpos`:
  analytical quadratic solution for the RSAV convex relaxation weight in `[0, 1]`.
* `Papers.«arxiv-2411.06573».vavStepX`, `Papers.«arxiv-2411.06573».vavStepRTilde`,
  `Papers.«arxiv-2411.06573».vavStepR`, `Papers.«arxiv-2411.06573».vav_energy_dissipation`:
  coordinate-wise VAV / ERSAV step and its unconditional energy dissipation inequality.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2411.06573v1`):

* `\eqref{equation:SAV}`, `\eqref{eq:state}`–`\eqref{eq:aux-var}`: `IsSgSavStep`,
  `sgSavNextR`, `sgSavNextX`, `isSgSavStep_iff_eq`.
* `thm:energy-dissipation-main`, `thm:energy-dissipation`: `sgSav_pathwise_energy_dissipation`,
  `sgSav_expected_energy_dissipation`, `sum_sgSav_energy_drop`.
* `\eqref{equation:RSAV}`, `\eqref{etai0}`, `\eqref{eq:quadratic solution}`, `\eqref{eq:omega}`:
  `rsavQuadA`, `rsavQuadB`, `rsavQuadC`, `rsavRelaxCoeff`,
  `rsavQuad_eval_rsavRelaxCoeff_nonpos`, `rsavRelaxCoeff_le_of_quad_nonpos`.
* `\eqref{equation:ERSAV}`, `alg:example`, Remark A.2: `vavStepRTilde`, `vavStepX`, `vavStepR`,
  `vav_energy_dissipation`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06573

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-! ### SG-SAV single-step equations and closed-form solution -/

section SgSavNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Explicit closed-form update for the SG-SAV scalar auxiliary variable `r'`:
`r' = r / (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c)))`. -/
noncomputable def sgSavNextR (η c r fVal : ℝ) (g : E) : ℝ :=
  r / (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c)))

/-- Definitional unfolding of `sgSavNextR`. -/
theorem sgSavNextR_def (η c r fVal : ℝ) (g : E) :
    sgSavNextR η c r fVal g = r / (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c))) :=
  rfl

/-- Strict positivity of `sgSavNextR` when `0 < η`, `0 < fVal + c`, and `0 < r`. -/
theorem sgSavNextR_pos {η c r fVal : ℝ} (hη : 0 < η) (hf : 0 < fVal + c) (hr : 0 < r)
    (g : E) : 0 < sgSavNextR η c r fVal g := by
  rw [sgSavNextR_def]
  have hden : 0 < 1 + η * ‖g‖ ^ 2 / (2 * (fVal + c)) := by positivity
  exact div_pos hr hden

/-- Nonnegativity of `sgSavNextR` when `0 ≤ η`, `0 ≤ fVal + c`, and `0 ≤ r`. -/
theorem sgSavNextR_nonneg {η c r fVal : ℝ} (hη : 0 ≤ η) (hf : 0 ≤ fVal + c) (hr : 0 ≤ r)
    (g : E) : 0 ≤ sgSavNextR η c r fVal g := by
  rw [sgSavNextR_def]
  have hden : 0 ≤ 1 + η * ‖g‖ ^ 2 / (2 * (fVal + c)) := by positivity
  exact div_nonneg hr hden

/-- Monotone decay `sgSavNextR η c r fVal g ≤ r` when `0 ≤ η`, `0 ≤ fVal + c`, and `0 ≤ r`. -/
theorem sgSavNextR_le {η c r fVal : ℝ} (hη : 0 ≤ η) (hf : 0 ≤ fVal + c) (hr : 0 ≤ r)
    (g : E) : sgSavNextR η c r fVal g ≤ r := by
  rw [sgSavNextR_def]
  have hden : 1 ≤ 1 + η * ‖g‖ ^ 2 / (2 * (fVal + c)) := by
    linarith [show 0 ≤ η * ‖g‖ ^ 2 / (2 * (fVal + c)) by positivity]
  exact div_le_self hr hden

/-- Step difference identity `r - r' = η * (r' / √(fVal + c)) / (2 * √(fVal + c)) * ‖g‖ ^ 2`
matching Equation (25) of `arXiv:2411.06573v1`. -/
theorem sub_sgSavNextR_eq {η c r fVal : ℝ} (hη : 0 ≤ η) (hf : 0 < fVal + c) (g : E) :
    r - sgSavNextR η c r fVal g =
      η * (sgSavNextR η c r fVal g / Real.sqrt (fVal + c)) /
        (2 * Real.sqrt (fVal + c)) * ‖g‖ ^ 2 := by
  have hsqrt_ne : Real.sqrt (fVal + c) ≠ 0 := (Real.sqrt_pos.2 hf).ne'
  have hsqrt_sq : Real.sqrt (fVal + c) ^ 2 = fVal + c := Real.sq_sqrt hf.le
  have hden_pos : 0 < 1 + η * ‖g‖ ^ 2 / (2 * (fVal + c)) := by positivity
  have hmul : sgSavNextR η c r fVal g * (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c))) = r := by
    rw [sgSavNextR_def, div_mul_cancel₀ _ hden_pos.ne']
  have h2 : η * (sgSavNextR η c r fVal g / Real.sqrt (fVal + c)) /
      (2 * Real.sqrt (fVal + c)) * ‖g‖ ^ 2 =
      sgSavNextR η c r fVal g * (η * ‖g‖ ^ 2 / (2 * (fVal + c))) := by
    field_simp [hsqrt_ne, hf.ne']
    rw [hsqrt_sq]
  linarith [show sgSavNextR η c r fVal g * (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c))) =
    sgSavNextR η c r fVal g + sgSavNextR η c r fVal g * (η * ‖g‖ ^ 2 / (2 * (fVal + c))) by ring]

end SgSavNormed

section SgSavStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coupled implicit SG-SAV step relation (`\eqref{eq:state}`–`\eqref{eq:aux-var}`):
`x' = x - (η * r' / √(fVal + c)) • g` and `r' = r + ⟪g, x' - x⟫ / (2 * √(fVal + c))`. -/
def IsSgSavStep (η c : ℝ) (x : E) (r fVal : ℝ) (g : E) (x' : E) (r' : ℝ) : Prop :=
  x' = x - (η * r' / Real.sqrt (fVal + c)) • g ∧
    r' = r + ⟪g, x' - x⟫ / (2 * Real.sqrt (fVal + c))

/-- Definitional unfolding of `IsSgSavStep`. -/
theorem isSgSavStep_def (η c : ℝ) (x : E) (r fVal : ℝ) (g : E) (x' : E) (r' : ℝ) :
    IsSgSavStep η c x r fVal g x' r' =
      (x' = x - (η * r' / Real.sqrt (fVal + c)) • g ∧
        r' = r + ⟪g, x' - x⟫ / (2 * Real.sqrt (fVal + c))) :=
  rfl

/-- Explicit closed-form update for the SG-SAV parameter vector `x'`:
`x' = x - (η * sgSavNextR η c r fVal g / √(fVal + c)) • g`. -/
noncomputable def sgSavNextX (η c : ℝ) (x : E) (r fVal : ℝ) (g : E) : E :=
  x - (η * sgSavNextR η c r fVal g / Real.sqrt (fVal + c)) • g

/-- Definitional unfolding of `sgSavNextX`. -/
theorem sgSavNextX_def (η c : ℝ) (x : E) (r fVal : ℝ) (g : E) :
    sgSavNextX η c x r fVal g =
      x - (η * sgSavNextR η c r fVal g / Real.sqrt (fVal + c)) • g :=
  rfl

/-- For `0 < η` and `0 < fVal + c`, the implicit SG-SAV equations are uniquely solved by
`(sgSavNextX η c x r fVal g, sgSavNextR η c r fVal g)`. -/
theorem isSgSavStep_iff_eq {η c : ℝ} (hη : 0 < η) {x : E} {r fVal : ℝ}
    (hf : 0 < fVal + c) {g : E} {x' : E} {r' : ℝ} :
    IsSgSavStep η c x r fVal g x' r' ↔
      x' = sgSavNextX η c x r fVal g ∧ r' = sgSavNextR η c r fVal g := by
  have hsqrt_pos : 0 < Real.sqrt (fVal + c) := Real.sqrt_pos.2 hf
  have hsqrt_ne : Real.sqrt (fVal + c) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : Real.sqrt (fVal + c) ^ 2 = fVal + c := Real.sq_sqrt hf.le
  have hden_pos : 0 < 1 + η * ‖g‖ ^ 2 / (2 * (fVal + c)) := by positivity
  have hden_ne : 1 + η * ‖g‖ ^ 2 / (2 * (fVal + c)) ≠ 0 := hden_pos.ne'
  constructor
  · rintro ⟨hx', hr'⟩
    have hsub : x' - x = -((η * r' / Real.sqrt (fVal + c)) • g) := by
      rw [hx']; abel
    have hinner : ⟪g, x' - x⟫ = -(η * r' / Real.sqrt (fVal + c)) * ‖g‖ ^ 2 := by
      rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hr_lin : r' * (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c))) = r := by
      have h1 : r' - r = -((η * r' / Real.sqrt (fVal + c)) * ‖g‖ ^ 2 /
          (2 * Real.sqrt (fVal + c))) := by
        rw [hinner, neg_mul, neg_div] at hr'; linarith
      have h2 : (η * r' / Real.sqrt (fVal + c)) * ‖g‖ ^ 2 / (2 * Real.sqrt (fVal + c)) =
          r' * (η * ‖g‖ ^ 2 / (2 * (fVal + c))) := by
        field_simp [hsqrt_ne, hf.ne']
        rw [hsqrt_sq]
      linarith [show r' * (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c))) =
        r' + r' * (η * ‖g‖ ^ 2 / (2 * (fVal + c))) by ring]
    have hr_eq : r' = sgSavNextR η c r fVal g := by
      rw [sgSavNextR_def, eq_div_iff hden_ne]
      exact hr_lin
    refine ⟨?_, hr_eq⟩
    rw [sgSavNextX_def, ← hr_eq, hx']
  · rintro ⟨hx', hr'⟩
    refine ⟨?_, ?_⟩
    · rw [hx', sgSavNextX_def, hr']
    · have hsub : x' - x = -((η * r' / Real.sqrt (fVal + c)) • g) := by
        rw [hx', sgSavNextX_def, hr']; abel
      have hinner : ⟪g, x' - x⟫ = -(η * r' / Real.sqrt (fVal + c)) * ‖g‖ ^ 2 := by
        rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      have hr_mul : r' * (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c))) = r := by
        rw [hr', sgSavNextR_def, div_mul_cancel₀ _ hden_ne]
      have h2 : (η * r' / Real.sqrt (fVal + c)) * ‖g‖ ^ 2 / (2 * Real.sqrt (fVal + c)) =
          r' * (η * ‖g‖ ^ 2 / (2 * (fVal + c))) := by
        field_simp [hsqrt_ne, hf.ne']
        rw [hsqrt_sq]
      rw [hinner, neg_mul, neg_div]
      linarith [show r' * (1 + η * ‖g‖ ^ 2 / (2 * (fVal + c))) =
        r' + r' * (η * ‖g‖ ^ 2 / (2 * (fVal + c))) by ring]

/-! ### Unconditional energy dissipation for SG-SAV (Theorems 4.1 and A.1) -/

/-- **Pathwise unconditional energy dissipation** for any coupled SG-SAV step (`\eqref{eq:state}`–
`\eqref{eq:aux-var}`): `r' ^ 2 - r ^ 2 = -(r' - r) ^ 2 - (1 / η) * ‖x' - x‖ ^ 2 ≤ 0`. -/
theorem sgSav_pathwise_energy_dissipation {η c : ℝ} (hη : 0 < η) {x : E} {r fVal : ℝ}
    (hf : 0 < fVal + c) {g : E} {x' : E} {r' : ℝ}
    (hstep : IsSgSavStep η c x r fVal g x' r') :
    r' ^ 2 - r ^ 2 = -(r' - r) ^ 2 - (1 / η) * ‖x' - x‖ ^ 2 ∧ r' ^ 2 - r ^ 2 ≤ 0 := by
  have hsqrt_ne : Real.sqrt (fVal + c) ≠ 0 := (Real.sqrt_pos.2 hf).ne'
  rcases hstep with ⟨hx', hr'⟩
  have hsub : x' - x = -((η * r' / Real.sqrt (fVal + c)) • g) := by
    rw [hx']; abel
  have hnorm_sq : ‖x' - x‖ ^ 2 = (η * r' / Real.sqrt (fVal + c)) ^ 2 * ‖g‖ ^ 2 := by
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : ⟪g, x' - x⟫ = -(η * r' / Real.sqrt (fVal + c)) * ‖g‖ ^ 2 := by
    rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have h1 : (1 / η) * ‖x' - x‖ ^ 2 + (r' / Real.sqrt (fVal + c)) * ⟪g, x' - x⟫ = 0 := by
    rw [hnorm_sq, hinner]
    field_simp [hη.ne', hsqrt_ne]
    ring
  have h2 : 2 * r' ^ 2 - 2 * r' * r - (r' / Real.sqrt (fVal + c)) * ⟪g, x' - x⟫ = 0 := by
    have hr_diff : r' - r = ⟪g, x' - x⟫ / (2 * Real.sqrt (fVal + c)) := by linarith
    have hmul : 2 * r' * (r' - r) = (r' / Real.sqrt (fVal + c)) * ⟪g, x' - x⟫ := by
      rw [hr_diff]
      field_simp [hsqrt_ne]
    linarith
  have hid : r' ^ 2 - r ^ 2 = -(r' - r) ^ 2 - (1 / η) * ‖x' - x‖ ^ 2 := by linarith
  refine ⟨hid, ?_⟩
  have hnonneg1 : 0 ≤ (r' - r) ^ 2 := sq_nonneg _
  have hnonneg2 : 0 ≤ (1 / η) * ‖x' - x‖ ^ 2 := by positivity
  linarith

/-- **Expected unconditional energy dissipation** (Theorem 4.1 `\label{thm:energy-dissipation-main}`
and Theorem A.1 `\label{thm:energy-dissipation}`):
`𝔼[r₁ ^ 2] - 𝔼[r₀ ^ 2] = -𝔼[(r₁ - r₀) ^ 2] - (1 / η) * 𝔼[‖x₁ - x₀‖ ^ 2] ≤ 0`. -/
theorem sgSav_expected_energy_dissipation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η c : ℝ} (hη : 0 < η) {x₀ x₁ : Ω → E} {r₀ r₁ fVal : Ω → ℝ} {g : Ω → E}
    (hf : ∀ ω, 0 < fVal ω + c)
    (hstep : ∀ ω, IsSgSavStep η c (x₀ ω) (r₀ ω) (fVal ω) (g ω) (x₁ ω) (r₁ ω))
    (hr₀ : Integrable (fun ω ↦ r₀ ω ^ 2) μ)
    (hr₁ : Integrable (fun ω ↦ r₁ ω ^ 2) μ)
    (hdiff : Integrable (fun ω ↦ (r₁ ω - r₀ ω) ^ 2) μ)
    (hx : Integrable (fun ω ↦ ‖x₁ ω - x₀ ω‖ ^ 2) μ) :
    (∫ ω, r₁ ω ^ 2 ∂μ) - (∫ ω, r₀ ω ^ 2 ∂μ) =
      -(∫ ω, (r₁ ω - r₀ ω) ^ 2 ∂μ) - (1 / η) * (∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂μ) ∧
      (∫ ω, r₁ ω ^ 2 ∂μ) - (∫ ω, r₀ ω ^ 2 ∂μ) ≤ 0 := by
  have hpt : (fun ω ↦ r₁ ω ^ 2 - r₀ ω ^ 2) =
      (fun ω ↦ -(r₁ ω - r₀ ω) ^ 2 - (1 / η) * ‖x₁ ω - x₀ ω‖ ^ 2) := by
    ext ω
    exact (sgSav_pathwise_energy_dissipation hη (hf ω) (hstep ω)).1
  have hlhs : (∫ ω, r₁ ω ^ 2 ∂μ) - (∫ ω, r₀ ω ^ 2 ∂μ) =
      ∫ ω, (r₁ ω ^ 2 - r₀ ω ^ 2) ∂μ :=
    (integral_sub hr₁ hr₀).symm
  have hrhs : ∫ ω, (-(r₁ ω - r₀ ω) ^ 2 - (1 / η) * ‖x₁ ω - x₀ ω‖ ^ 2) ∂μ =
      -(∫ ω, (r₁ ω - r₀ ω) ^ 2 ∂μ) - (1 / η) * (∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂μ) := by
    have hsub := integral_sub hdiff.neg (hx.const_mul (1 / η))
    simpa only [Pi.neg_apply, integral_neg, integral_const_mul] using hsub
  have hid : (∫ ω, r₁ ω ^ 2 ∂μ) - (∫ ω, r₀ ω ^ 2 ∂μ) =
      -(∫ ω, (r₁ ω - r₀ ω) ^ 2 ∂μ) - (1 / η) * (∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂μ) := by
    rw [hlhs, hpt, hrhs]
  refine ⟨hid, ?_⟩
  have h1 : 0 ≤ ∫ ω, (r₁ ω - r₀ ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have h3 : 0 ≤ (1 / η) * (∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂μ) := by positivity
  linarith

/-! ### Multi-step SG-SAV trajectory and telescoping energy drop -/

/-- Recursive SG-SAV iterate sequence `(x_t, r_t)` driven by stochastic function evaluations
`fSample : ℕ → E → ℝ` and stochastic gradients `gSample : ℕ → E → E`, starting from
`x₀` and `r₀ = √(fSample 0 x₀ + c)`. -/
noncomputable def sgSavTraj (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) : ℕ → E × ℝ
  | 0 => (x₀, Real.sqrt (fSample 0 x₀ + c))
  | t + 1 =>
      let prev := sgSavTraj η c x₀ fSample gSample t
      let fVal := fSample t prev.1
      let g := gSample t prev.1
      (sgSavNextX η c prev.1 prev.2 fVal g, sgSavNextR η c prev.2 fVal g)

/-- Parameter iterate `x_t` of `sgSavTraj`. -/
noncomputable def sgSavTrajX (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (t : ℕ) : E :=
  (sgSavTraj η c x₀ fSample gSample t).1

/-- Scalar auxiliary variable `r_t` of `sgSavTraj`. -/
noncomputable def sgSavTrajR (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (t : ℕ) : ℝ :=
  (sgSavTraj η c x₀ fSample gSample t).2

@[simp]
theorem sgSavTraj_zero (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E) :
    sgSavTraj η c x₀ fSample gSample 0 = (x₀, Real.sqrt (fSample 0 x₀ + c)) :=
  rfl

@[simp]
theorem sgSavTraj_succ (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (t : ℕ) :
    sgSavTraj η c x₀ fSample gSample (t + 1) =
      let prev := sgSavTraj η c x₀ fSample gSample t
      let fVal := fSample t prev.1
      let g := gSample t prev.1
      (sgSavNextX η c prev.1 prev.2 fVal g, sgSavNextR η c prev.2 fVal g) :=
  rfl

@[simp]
theorem sgSavTrajX_zero (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E) :
    sgSavTrajX η c x₀ fSample gSample 0 = x₀ :=
  rfl

@[simp]
theorem sgSavTrajR_zero (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E) :
    sgSavTrajR η c x₀ fSample gSample 0 = Real.sqrt (fSample 0 x₀ + c) :=
  rfl

@[simp]
theorem sgSavTrajX_succ (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (t : ℕ) :
    sgSavTrajX η c x₀ fSample gSample (t + 1) =
      sgSavNextX η c (sgSavTrajX η c x₀ fSample gSample t)
        (sgSavTrajR η c x₀ fSample gSample t)
        (fSample t (sgSavTrajX η c x₀ fSample gSample t))
        (gSample t (sgSavTrajX η c x₀ fSample gSample t)) :=
  rfl

@[simp]
theorem sgSavTrajR_succ (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (t : ℕ) :
    sgSavTrajR η c x₀ fSample gSample (t + 1) =
      sgSavNextR η c (sgSavTrajR η c x₀ fSample gSample t)
        (fSample t (sgSavTrajX η c x₀ fSample gSample t))
        (gSample t (sgSavTrajX η c x₀ fSample gSample t)) :=
  rfl

/-- Every transition `(x_t, r_t) ↦ (x_{t+1}, r_{t+1})` of `sgSavTraj` satisfies `IsSgSavStep`
whenever `0 < η` and `0 < fSample t x_t + c`. -/
theorem sgSavTraj_isSgSavStep {η c : ℝ} (hη : 0 < η) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (t : ℕ)
    (hf : 0 < fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) :
    IsSgSavStep η c (sgSavTrajX η c x₀ fSample gSample t)
      (sgSavTrajR η c x₀ fSample gSample t)
      (fSample t (sgSavTrajX η c x₀ fSample gSample t))
      (gSample t (sgSavTrajX η c x₀ fSample gSample t))
      (sgSavTrajX η c x₀ fSample gSample (t + 1))
      (sgSavTrajR η c x₀ fSample gSample (t + 1)) :=
  (isSgSavStep_iff_eq hη hf).2 ⟨rfl, rfl⟩

/-- Pathwise nonnegativity `0 ≤ r_t` along `sgSavTraj`. -/
theorem sgSavTrajR_nonneg {η c : ℝ} (hη : 0 ≤ η) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (hf : ∀ t x, 0 ≤ fSample t x + c) (t : ℕ) :
    0 ≤ sgSavTrajR η c x₀ fSample gSample t := by
  induction t with
  | zero => exact Real.sqrt_nonneg _
  | succ t ih => exact sgSavNextR_nonneg hη (hf t _) ih _

/-- Pathwise strict positivity `0 < r_t` along `sgSavTraj` when `0 < η` and
`0 < fSample t x + c`. -/
theorem sgSavTrajR_pos {η c : ℝ} (hη : 0 < η) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (hf : ∀ t x, 0 < fSample t x + c) (t : ℕ) :
    0 < sgSavTrajR η c x₀ fSample gSample t := by
  induction t with
  | zero => exact Real.sqrt_pos.2 (hf 0 x₀)
  | succ t ih => exact sgSavNextR_pos hη (hf t _) ih _

/-- Pathwise monotonicity `r_{t+1} ≤ r_t` along `sgSavTraj`. -/
theorem sgSavTrajR_succ_le {η c : ℝ} (hη : 0 ≤ η) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (hf : ∀ t x, 0 ≤ fSample t x + c) (t : ℕ) :
    sgSavTrajR η c x₀ fSample gSample (t + 1) ≤ sgSavTrajR η c x₀ fSample gSample t :=
  sgSavNextR_le hη (hf t _) (sgSavTrajR_nonneg hη x₀ fSample gSample hf t) _

/-- Pathwise monotonicity `r_t ≤ r_s` for `s ≤ t` along `sgSavTraj`. -/
theorem sgSavTrajR_le_of_le {η c : ℝ} (hη : 0 ≤ η) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (hf : ∀ t x, 0 ≤ fSample t x + c) {s t : ℕ} (hst : s ≤ t) :
    sgSavTrajR η c x₀ fSample gSample t ≤ sgSavTrajR η c x₀ fSample gSample s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => simp
  | succ d ih =>
    exact (sgSavTrajR_succ_le hη x₀ fSample gSample hf (s + d)).trans (ih (Nat.le_add_right s d))

/-- Telescoping energy identity over `T` steps of `sgSavTraj`:
`∑ t ∈ Finset.range T, ((r_{t+1} - r_t) ^ 2 + (1 / η) * ‖x_{t+1} - x_t‖ ^ 2) =`
`r_0 ^ 2 - r_T ^ 2`. -/
theorem sum_sgSav_energy_drop {η c : ℝ} (hη : 0 < η) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (hf : ∀ t x, 0 < fSample t x + c) (T : ℕ) :
    (∑ t ∈ Finset.range T,
        ((sgSavTrajR η c x₀ fSample gSample (t + 1) -
            sgSavTrajR η c x₀ fSample gSample t) ^ 2 +
          (1 / η) *
            ‖sgSavTrajX η c x₀ fSample gSample (t + 1) -
              sgSavTrajX η c x₀ fSample gSample t‖ ^ 2)) =
      sgSavTrajR η c x₀ fSample gSample 0 ^ 2 - sgSavTrajR η c x₀ fSample gSample T ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := (sgSav_pathwise_energy_dissipation hη (hf T _)
      (sgSavTraj_isSgSavStep hη x₀ fSample gSample T (hf T _))).1
    linarith

/-- Step-sum bound `∑ t ∈ Finset.range T, ‖x_{t+1} - x_t‖ ^ 2 ≤ η * (r_0 ^ 2 - r_T ^ 2)`
used in Equation (39) of `arXiv:2411.06573v1`. -/
theorem sum_sgSav_step_norm_sq_le {η c : ℝ} (hη : 0 < η) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (hf : ∀ t x, 0 < fSample t x + c) (T : ℕ) :
    (∑ t ∈ Finset.range T,
        ‖sgSavTrajX η c x₀ fSample gSample (t + 1) -
          sgSavTrajX η c x₀ fSample gSample t‖ ^ 2) ≤
      η * (sgSavTrajR η c x₀ fSample gSample 0 ^ 2 - sgSavTrajR η c x₀ fSample gSample T ^ 2) := by
  have hdrop := sum_sgSav_energy_drop hη x₀ fSample gSample hf T
  have hsum_le : (∑ t ∈ Finset.range T,
        (1 / η) * ‖sgSavTrajX η c x₀ fSample gSample (t + 1) -
          sgSavTrajX η c x₀ fSample gSample t‖ ^ 2) ≤
      ∑ t ∈ Finset.range T,
        ((sgSavTrajR η c x₀ fSample gSample (t + 1) -
            sgSavTrajR η c x₀ fSample gSample t) ^ 2 +
          (1 / η) * ‖sgSavTrajX η c x₀ fSample gSample (t + 1) -
            sgSavTrajX η c x₀ fSample gSample t‖ ^ 2) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hsq : 0 ≤ (sgSavTrajR η c x₀ fSample gSample (t + 1) -
        sgSavTrajR η c x₀ fSample gSample t) ^ 2 := sq_nonneg _
    linarith
  have hle : (1 / η) * (∑ t ∈ Finset.range T,
        ‖sgSavTrajX η c x₀ fSample gSample (t + 1) -
          sgSavTrajX η c x₀ fSample gSample t‖ ^ 2) ≤
      sgSavTrajR η c x₀ fSample gSample 0 ^ 2 - sgSavTrajR η c x₀ fSample gSample T ^ 2 := by
    rw [Finset.mul_sum]
    exact hsum_le.trans hdrop.le
  have hmul := mul_le_mul_of_nonneg_left hle hη.le
  have hcancel : η * ((1 / η) * (∑ t ∈ Finset.range T,
        ‖sgSavTrajX η c x₀ fSample gSample (t + 1) -
          sgSavTrajX η c x₀ fSample gSample t‖ ^ 2)) =
      ∑ t ∈ Finset.range T,
        ‖sgSavTrajX η c x₀ fSample gSample (t + 1) -
          sgSavTrajX η c x₀ fSample gSample t‖ ^ 2 := by
    field_simp [hη.ne']
  linarith

end SgSavStep

/-! ### RSAV analytical quadratic relaxation (`\eqref{equation:RSAV}`–`\eqref{eq:omega}`) -/

section RsavRelaxation

/-- Quadratic leading coefficient `a = (fSqrt - rTilde) ^ 2` in `\eqref{eq:quadratic solution}`. -/
def rsavQuadA (rTilde fSqrt : ℝ) : ℝ :=
  (fSqrt - rTilde) ^ 2

/-- Quadratic linear coefficient `b = 2 * fSqrt * (rTilde - fSqrt)` in
`\eqref{eq:quadratic solution}`. -/
def rsavQuadB (rTilde fSqrt : ℝ) : ℝ :=
  2 * fSqrt * (rTilde - fSqrt)

/-- Quadratic constant coefficient `c = fSqrt ^ 2 - rTilde ^ 2 - (ψ / η) * dx ^ 2` in
`\eqref{eq:quadratic solution}`. -/
noncomputable def rsavQuadC (ψ η rTilde fSqrt dx : ℝ) : ℝ :=
  fSqrt ^ 2 - rTilde ^ 2 - (ψ / η) * dx ^ 2

/-- Quadratic objective `a * ω ^ 2 + b * ω + c` whose nonpositivity characterizes the RSAV
dissipation constraint `(ω * rTilde + (1 - ω) * fSqrt) ^ 2 - rTilde ^ 2 ≤ (ψ / η) * dx ^ 2`. -/
noncomputable def rsavQuadEval (ψ η rTilde fSqrt dx ω : ℝ) : ℝ :=
  rsavQuadA rTilde fSqrt * ω ^ 2 + rsavQuadB rTilde fSqrt * ω + rsavQuadC ψ η rTilde fSqrt dx

/-- Algebraic identity equating `rsavQuadEval` with
`(ω * rTilde + (1 - ω) * fSqrt) ^ 2 - rTilde ^ 2 - (ψ / η) * dx ^ 2`. -/
theorem rsavQuadEval_eq_sub (ψ η rTilde fSqrt dx ω : ℝ) :
    rsavQuadEval ψ η rTilde fSqrt dx ω =
      (ω * rTilde + (1 - ω) * fSqrt) ^ 2 - rTilde ^ 2 - (ψ / η) * dx ^ 2 := by
  simp only [rsavQuadEval, rsavQuadA, rsavQuadB, rsavQuadC]
  ring

/-- Discriminant identity
`b ^ 2 - 4 * a * c = 4 * (fSqrt - rTilde) ^ 2 * (rTilde ^ 2 + (ψ / η) * dx ^ 2) ≥ 0`. -/
theorem rsavQuad_discriminant_eq (ψ η rTilde fSqrt dx : ℝ) :
    rsavQuadB rTilde fSqrt ^ 2 - 4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx =
      4 * (fSqrt - rTilde) ^ 2 * (rTilde ^ 2 + (ψ / η) * dx ^ 2) := by
  simp only [rsavQuadA, rsavQuadB, rsavQuadC]
  ring

/-- Nonnegativity of the quadratic discriminant for `0 ≤ ψ` and `0 ≤ η`. -/
theorem rsavQuad_discriminant_nonneg {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η)
    (rTilde fSqrt dx : ℝ) :
    0 ≤ rsavQuadB rTilde fSqrt ^ 2 -
      4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx := by
  rw [rsavQuad_discriminant_eq]
  positivity

/-- At `ω = 1`, `rsavQuadEval ψ η rTilde fSqrt dx 1 = -(ψ / η) * dx ^ 2 ≤ 0`. -/
theorem rsavQuadEval_one_nonpos {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η)
    (rTilde fSqrt dx : ℝ) :
    rsavQuadEval ψ η rTilde fSqrt dx 1 ≤ 0 := by
  rw [rsavQuadEval_eq_sub]
  have h1 : (1 * rTilde + (1 - 1) * fSqrt) ^ 2 - rTilde ^ 2 - (ψ / η) * dx ^ 2 =
      -(ψ / η) * dx ^ 2 := by ring
  rw [h1]
  have hnonneg : 0 ≤ (ψ / η) * dx ^ 2 := by positivity
  linarith

/-- Analytical RSAV relaxation weight `\eqref{eq:omega}`: `0` when `a = 0`, and
`max ((-b - √(b ^ 2 - 4 * a * c)) / (2 * a)) 0` otherwise. -/
noncomputable def rsavRelaxCoeff (ψ η rTilde fSqrt dx : ℝ) : ℝ :=
  let a := rsavQuadA rTilde fSqrt
  let b := rsavQuadB rTilde fSqrt
  let c := rsavQuadC ψ η rTilde fSqrt dx
  if a = 0 then 0 else max ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) 0

/-- The RSAV relaxation coefficient always lies in `[0, 1]` when `0 ≤ ψ` and `0 ≤ η`. -/
theorem rsavRelaxCoeff_mem_Icc {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η)
    (rTilde fSqrt dx : ℝ) :
    rsavRelaxCoeff ψ η rTilde fSqrt dx ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [rsavRelaxCoeff, Set.mem_Icc]
  split_ifs with ha0
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
    have ha_pos : 0 < rsavQuadA rTilde fSqrt :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha0)
    have hdisc : 0 ≤ rsavQuadB rTilde fSqrt ^ 2 -
        4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx :=
      rsavQuad_discriminant_nonneg hψ hη rTilde fSqrt dx
    have h1 := rsavQuadEval_one_nonpos hψ hη rTilde fSqrt dx
    simp only [rsavQuadEval] at h1
    rw [div_le_one (by linarith)]
    have hsq : (2 * rsavQuadA rTilde fSqrt + rsavQuadB rTilde fSqrt) ^ 2 ≤
        rsavQuadB rTilde fSqrt ^ 2 -
          4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx := by
      nlinarith
    have hle_sqrt : -(2 * rsavQuadA rTilde fSqrt + rsavQuadB rTilde fSqrt) ≤
        Real.sqrt (rsavQuadB rTilde fSqrt ^ 2 -
          4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx) :=
      (neg_le_abs _).trans (Real.abs_le_sqrt hsq)
    linarith

/-- The RSAV relaxation coefficient satisfies the quadratic dissipation inequality
`rsavQuadEval ψ η rTilde fSqrt dx (rsavRelaxCoeff ψ η rTilde fSqrt dx) ≤ 0`. -/
theorem rsavQuad_eval_rsavRelaxCoeff_nonpos {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η)
    (rTilde fSqrt dx : ℝ) :
    rsavQuadEval ψ η rTilde fSqrt dx (rsavRelaxCoeff ψ η rTilde fSqrt dx) ≤ 0 := by
  simp only [rsavRelaxCoeff]
  split_ifs with ha0
  · have hfr : fSqrt = rTilde := sub_eq_zero.1 (sq_eq_zero_iff.1 ha0)
    rw [rsavQuadEval_eq_sub, hfr]
    have hnonneg : 0 ≤ (ψ / η) * dx ^ 2 := by positivity
    linarith
  · have ha_pos : 0 < rsavQuadA rTilde fSqrt :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha0)
    have ha_ne : rsavQuadA rTilde fSqrt ≠ 0 := ha_pos.ne'
    have hdisc : 0 ≤ rsavQuadB rTilde fSqrt ^ 2 -
        4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx :=
      rsavQuad_discriminant_nonneg hψ hη rTilde fSqrt dx
    let a := rsavQuadA rTilde fSqrt
    let b := rsavQuadB rTilde fSqrt
    let c := rsavQuadC ψ η rTilde fSqrt dx
    let disc := b ^ 2 - 4 * a * c
    let root := (-b - Real.sqrt disc) / (2 * a)
    have hdisc_nn : 0 ≤ disc := hdisc
    have ha_pos' : 0 < a := ha_pos
    rcases le_total root 0 with hroot_le | hroot_ge
    · rw [max_eq_right hroot_le]
      have hnum_le : -b - Real.sqrt disc ≤ 0 := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg hroot_le (by linarith : 0 ≤ 2 * a)
        have hcancel : root * (2 * a) = -b - Real.sqrt disc := by
          simp only [root]; exact div_mul_cancel₀ _ (by linarith)
        linarith
      have hsqrt_ge : -b ≤ Real.sqrt disc := by linarith
      have hc_le : c ≤ 0 := by
        rcases le_total 0 b with hb_ge | hb_lt
        · have h1 := rsavQuadEval_one_nonpos hψ hη rTilde fSqrt dx
          change a * 1 ^ 2 + b * 1 + c ≤ 0 at h1
          linarith
        · have hsq : (-b) ^ 2 ≤ Real.sqrt disc ^ 2 := by
            nlinarith [Real.sqrt_nonneg disc]
          rw [Real.sq_sqrt hdisc_nn] at hsq
          have h4ac : 4 * a * c ≤ 0 := by
            linarith [show (-b) ^ 2 = b ^ 2 by ring]
          nlinarith
      simpa [rsavQuadEval, c] using hc_le
    · rw [max_eq_left hroot_ge]
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nn
      have heval : a * root ^ 2 + b * root + c = 0 := by
        simp only [root]
        field_simp [ha_ne]
        linarith [show (-b - Real.sqrt disc) ^ 2 =
          b ^ 2 + 2 * b * Real.sqrt disc + Real.sqrt disc ^ 2 by ring]
      change a * root ^ 2 + b * root + c ≤ 0
      linarith

/-- Minimality (`\eqref{etai0}`): `rsavRelaxCoeff` is the smallest `ω ∈ [0, 1]` satisfying
`rsavQuadEval ψ η rTilde fSqrt dx ω ≤ 0`. -/
theorem rsavRelaxCoeff_le_of_quad_nonpos {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η)
    {rTilde fSqrt dx ω : ℝ} (hω0 : 0 ≤ ω)
    (heval : rsavQuadEval ψ η rTilde fSqrt dx ω ≤ 0) :
    rsavRelaxCoeff ψ η rTilde fSqrt dx ≤ ω := by
  simp only [rsavRelaxCoeff]
  split_ifs with ha0
  · exact hω0
  · refine max_le ?_ hω0
    have ha_pos : 0 < rsavQuadA rTilde fSqrt :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha0)
    have hdisc : 0 ≤ rsavQuadB rTilde fSqrt ^ 2 -
        4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx :=
      rsavQuad_discriminant_nonneg hψ hη rTilde fSqrt dx
    simp only [rsavQuadEval] at heval
    rw [div_le_iff₀ (by linarith)]
    have hsq : (2 * rsavQuadA rTilde fSqrt * ω + rsavQuadB rTilde fSqrt) ^ 2 ≤
        rsavQuadB rTilde fSqrt ^ 2 -
          4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx := by
      nlinarith
    have hle_sqrt : -(2 * rsavQuadA rTilde fSqrt * ω + rsavQuadB rTilde fSqrt) ≤
        Real.sqrt (rsavQuadB rTilde fSqrt ^ 2 -
          4 * rsavQuadA rTilde fSqrt * rsavQuadC ψ η rTilde fSqrt dx) :=
      (neg_le_abs _).trans (Real.abs_le_sqrt hsq)
    linarith

end RsavRelaxation

/-! ### Coordinate-wise VAV / ERSAV update and unconditional energy dissipation -/

section VavScheme

/-- Coordinate-wise intermediate auxiliary update `\tilde{r}_{t+1, i}` in VAV / ERSAV
(`\eqref{equation:ERSAV}`): `r i / (1 + η * g i ^ 2 / (2 * (fCur + c)))`. -/
noncomputable def vavStepRTilde {n : ℕ} (η c : ℝ) (r : Fin n → ℝ) (fCur : ℝ)
    (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  r i / (1 + η * g i ^ 2 / (2 * (fCur + c)))

/-- Coordinate-wise parameter update `x_{t+1, i}` in VAV / ERSAV (`\eqref{equation:ERSAV}`):
`x i - η * (\tilde{r}_{t+1, i} / √(fCur + c)) * g i`. -/
noncomputable def vavStepX {n : ℕ} (η c : ℝ) (x r : Fin n → ℝ) (fCur : ℝ)
    (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - η * (vavStepRTilde η c r fCur g i / Real.sqrt (fCur + c)) * g i

/-- Coordinate-wise relaxed auxiliary variable update `r_{t+1, i}` in VAV / ERSAV
(`\eqref{equation:ERSAV}`, Algorithm 1 `\label{alg:example}`):
`ω_i * \tilde{r}_{t+1, i} + (1 - ω_i) * √(fNext + c)`. -/
noncomputable def vavStepR {n : ℕ} (ψ η c : ℝ) (x r : Fin n → ℝ) (fCur fNext : ℝ)
    (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  let rTilde := vavStepRTilde η c r fCur g i
  let fSqrt := Real.sqrt (fNext + c)
  let dx := vavStepX η c x r fCur g i - x i
  let ω := rsavRelaxCoeff ψ η rTilde fSqrt dx
  ω * rTilde + (1 - ω) * fSqrt

/-- **Unconditional energy dissipation for VAV / ERSAV** (Remark A.2, line 450):
for `0 < η` and `0 ≤ ψ ≤ 1`,
`∑ i, r_{t+1, i} ^ 2 - ∑ i, r_{t, i} ^ 2 ≤`
`  -((1 - ψ) / η) * ∑ i, (x_{t+1, i} - x_{t, i}) ^ 2 ≤ 0`. -/
theorem vav_energy_dissipation {n : ℕ} {ψ η c : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    (hη : 0 < η) (x r : Fin n → ℝ) {fCur : ℝ} (hfCur : 0 < fCur + c) (fNext : ℝ)
    (g : Fin n → ℝ) :
    (∑ i : Fin n, vavStepR ψ η c x r fCur fNext g i ^ 2) - (∑ i : Fin n, r i ^ 2) ≤
      -((1 - ψ) / η) * (∑ i : Fin n, (vavStepX η c x r fCur g i - x i) ^ 2) ∧
      (∑ i : Fin n, vavStepR ψ η c x r fCur fNext g i ^ 2) - (∑ i : Fin n, r i ^ 2) ≤ 0 := by
  have hcoord : ∀ i : Fin n,
      vavStepR ψ η c x r fCur fNext g i ^ 2 - r i ^ 2 ≤
        -((1 - ψ) / η) * (vavStepX η c x r fCur g i - x i) ^ 2 := by
    intro i
    have hr_eq : vavStepRTilde η c r fCur g i = sgSavNextR η c (r i) fCur (g i) := by
      simp only [vavStepRTilde, sgSavNextR, Real.norm_eq_abs, sq_abs]
    have hx_eq : vavStepX η c x r fCur g i = sgSavNextX η c (x i) (r i) fCur (g i) := by
      simp only [vavStepX, sgSavNextX, hr_eq, smul_eq_mul]
      ring
    have hstep1d : IsSgSavStep η c (x i) (r i) fCur (g i)
        (vavStepX η c x r fCur g i) (vavStepRTilde η c r fCur g i) :=
      (isSgSavStep_iff_eq hη hfCur).2 ⟨hx_eq, hr_eq⟩
    have hdiss := (sgSav_pathwise_energy_dissipation hη hfCur hstep1d).1
    rw [Real.norm_eq_abs, sq_abs] at hdiss
    have hrel := rsavQuad_eval_rsavRelaxCoeff_nonpos hψ0 hη.le
      (vavStepRTilde η c r fCur g i) (Real.sqrt (fNext + c))
      (vavStepX η c x r fCur g i - x i)
    rw [rsavQuadEval_eq_sub] at hrel
    change vavStepR ψ η c x r fCur fNext g i ^ 2 -
      vavStepRTilde η c r fCur g i ^ 2 -
      (ψ / η) * (vavStepX η c x r fCur g i - x i) ^ 2 ≤ 0 at hrel
    have hsq_nonneg : 0 ≤ (vavStepRTilde η c r fCur g i - r i) ^ 2 := sq_nonneg _
    have hcomb : (ψ / η) * (vavStepX η c x r fCur g i - x i) ^ 2 -
        (1 / η) * (vavStepX η c x r fCur g i - x i) ^ 2 =
        -((1 - ψ) / η) * (vavStepX η c x r fCur g i - x i) ^ 2 := by
      field_simp [hη.ne']
      ring
    linarith
  have hsum : (∑ i : Fin n, vavStepR ψ η c x r fCur fNext g i ^ 2) - (∑ i : Fin n, r i ^ 2) ≤
      -((1 - ψ) / η) * (∑ i : Fin n, (vavStepX η c x r fCur g i - x i) ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  refine ⟨hsum, ?_⟩
  have hnonneg :
      0 ≤ ((1 - ψ) / η) * (∑ i : Fin n, (vavStepX η c x r fCur g i - x i) ^ 2) := by
    have h1ψ : 0 ≤ 1 - ψ := sub_nonneg.2 hψ1
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (vavStepX η c x r fCur g i - x i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    positivity
  linarith

end VavScheme

end Papers.arxiv_2411_06573
