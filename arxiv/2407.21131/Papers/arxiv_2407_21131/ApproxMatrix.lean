module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup and Andrei Stan, "A mutual control
   problem for semilinear systems via fixed point approach", arXiv:2407.21131,
   https://arxiv.org/abs/2407.21131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2407_21131.MatrixConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Approximate Exponential Matrix Family $\widetilde{M}(\theta)$ and Example 1

Formalization under standard Lean axioms of the second half of Section 2.1 of Radu Precup and
Andrei Stan, *A mutual control problem for semilinear systems via fixed point approach*
(`arXiv:2407.21131`, `main.tex`, lines 516–658), covering the
componentwise majorant $\widetilde{M}(\theta)$, its indicator function $\widetilde{h}(\theta)$,
convexity and convergence-to-zero characterization via the principal Lambert $W$ branch (Lemma 2),
and the numerical separation example (Example 1).

## Main declarations

* **Approximate parameterized matrix $\widetilde{M}(\theta)$**:
  `Papers.«arxiv-2407.21131».approxParamMatrix`,
  `Papers.«arxiv-2407.21131».paramMatrix_le_approxParamMatrix`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_paramMatrix_of_approx`,
  `Papers.«arxiv-2407.21131».approxParamCharFun`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_approxParamMatrix_iff`,
  `Papers.«arxiv-2407.21131».strictConvexOn_approxParamCharFun`,
  `Papers.«arxiv-2407.21131».approxCriticalTheta`,
  `Papers.«arxiv-2407.21131».approxCriticalTheta_spec`,
  `Papers.«arxiv-2407.21131».approxParamMatrix_lemma2_part_ii`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_approxParamMatrix_of_offDiag_zero_iff`.
* **Example 1 (`main.tex` lines 643–658)**: `Papers.«arxiv-2407.21131».exampleOne_tau_eq`,
  `Papers.«arxiv-2407.21131».exampleOne_h0_pos`,
  `Papers.«arxiv-2407.21131».exampleOne_not_isConvergentToZero_paramMatrix_zero`,
  `Papers.«arxiv-2407.21131».exampleOne_not_isConvergentToZero_approxParamMatrix`,
  `Papers.«arxiv-2407.21131».exampleOne_paramMatrix_converges_at_theta0`.

## Paper correspondence

* `main.tex` lines 516–536: `approxParamMatrix`, `paramMatrix_le_approxParamMatrix`,
  `isConvergentToZero_paramMatrix_of_approx`, `approxParamCharFun`,
  `isConvergentToZero_approxParamMatrix_iff`.
* `main.tex` lines 561–628 (Lemma 2): `strictConvexOn_approxParamCharFun`, `approxCriticalTheta`,
  `approxCriticalTheta_spec`, `approxParamCharFun_ge_at_criticalTheta`,
  `approxParamMatrix_lemma2_part_ii`, `isConvergentToZero_approxParamMatrix_of_offDiag_zero_iff`.
* `main.tex` lines 643–658 (Example 1): `exampleOne_tau_eq`, `exampleOne_h0_pos`,
  `exampleOne_not_isConvergentToZero_paramMatrix_zero`,
  `exampleOne_not_isConvergentToZero_approxParamMatrix`,
  `exampleOne_paramMatrix_converges_at_theta0`.

## Boundary notes

* In Lemma 2(ii) (`main.tex` lines 571–581), the formula
  $\theta_1 = \frac{1}{T}(W(\frac{\tau}{e a_{12} a_{21}}) + 1)$ with $W : \mathbb{R}_+ \to
  \mathbb{R}_+$ implicitly carries over $\tau > 0$ from part (i) and $a_{12} a_{21} > 0$; both are
  explicit in `approxParamMatrix_lemma2_part_ii`, while the complementary $a_{12} a_{21} = 0$
  regime is recorded in `isConvergentToZero_approxParamMatrix_of_offDiag_zero_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21131

open Filter Real Set Topology

section ApproxParameterizedMatrix

/-- Upper-bound `2 × 2` parameterized matrix `M̃(θ)` with entries `a₁₁`, `a₁₂ * expDiffDiv T θ`,
`a₂₁`, and `a₂₂ / θ`. -/
noncomputable def approxParamMatrix (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a₁₁
    | 0, 1 => a₁₂ * expDiffDiv T θ
    | 1, 0 => a₂₁
    | 1, 1 => a₂₂ / θ

/-- Definitional equation for `Papers.«arxiv-2407.21131».approxParamMatrix`. -/
lemma approxParamMatrix_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a₁₁
        | 0, 1 => a₁₂ * expDiffDiv T θ
        | 1, 0 => a₂₁
        | 1, 1 => a₂₂ / θ := rfl

@[simp, grind =] lemma approxParamMatrix_zero_zero (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ 0 0 = a₁₁ := rfl

@[simp, grind =] lemma approxParamMatrix_zero_one (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ 0 1 = a₁₂ * expDiffDiv T θ := rfl

@[simp, grind =] lemma approxParamMatrix_one_zero (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ 1 0 = a₂₁ := rfl

@[simp, grind =] lemma approxParamMatrix_one_one (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 = a₂₂ / θ := rfl

/-- Entrywise nonnegativity of `approxParamMatrix` for `0 ≤ T`, `0 ≤ aᵢⱼ`, and `0 ≤ θ`. -/
theorem approxParamMatrix_nonneg {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 ≤ T)
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    {θ : ℝ} (hθ : 0 ≤ θ) (i j : Fin 2) :
    0 ≤ approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ i j := by
  fin_cases i <;> fin_cases j
  · exact ha₁₁
  · exact mul_nonneg ha₁₂ (expDiffDiv_nonneg hT θ)
  · exact ha₂₁
  · exact div_nonneg ha₂₂ hθ

/-- Entrywise comparison `M(θ) ≤ M̃(θ)` for `0 ≤ a₂₂`, `0 < θ`. -/
theorem paramMatrix_le_approxParamMatrix {T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (ha₂₂ : 0 ≤ a₂₂) (hθ : 0 < θ) (i j : Fin 2) :
    paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ i j ≤
      approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ i j := by
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · change a₂₂ * oneSubExpNegDiv T θ ≤ a₂₂ / θ
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (oneSubExpNegDiv_le_inv hθ) ha₂₂

/-- Convergence to zero transfers from `M̃(θ)` down to `M(θ)`. -/
theorem isConvergentToZero_paramMatrix_of_approx {T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 ≤ T) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hθ : 0 < θ) (hconv : IsConvergentToZero (approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ)) :
    IsConvergentToZero (paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) :=
  isConvergentToZero_of_nonneg_of_le (paramMatrix_nonneg hT ha₁₁ ha₁₂ ha₂₁ ha₂₂ θ)
    (paramMatrix_le_approxParamMatrix ha₂₂ hθ) hconv

/-- Characteristic indicator function
`h̃(θ) = a₁₁ + a₂₂ / θ - 1 - a₁₁ * a₂₂ / θ + a₁₂ * a₂₁ * expDiffDiv T θ` for `θ > 0`. -/
noncomputable def approxParamCharFun (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : ℝ :=
  a₁₁ + a₂₂ / θ - 1 - a₁₁ * a₂₂ / θ + a₁₂ * a₂₁ * expDiffDiv T θ

/-- Definitional equation for `Papers.«arxiv-2407.21131».approxParamCharFun`. -/
lemma approxParamCharFun_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      a₁₁ + a₂₂ / θ - 1 - a₁₁ * a₂₂ / θ + a₁₂ * a₂₁ * expDiffDiv T θ := rfl

/-- Simplified representation for `θ ≠ 0`:
`h̃(θ) = a₁₁ - 1 + τ / θ + a₁₂ * a₂₁ * exp(θ * T) / θ`. -/
theorem approxParamCharFun_eq_tau_add_exp {T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ} (hθ : θ ≠ 0) :
    approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      a₁₁ - 1 + paramTau a₁₁ a₁₂ a₂₁ a₂₂ / θ +
        a₁₂ * a₂₁ * Real.exp (θ * T) / θ := by
  rw [approxParamCharFun_def, paramTau_def, expDiffDiv_of_ne_zero T hθ]
  ring

/-- Convergence-to-zero characterization for `M̃(θ)` (`0 < T`, `0 ≤ aᵢⱼ`, `a₁₁ < 1`, `θ > 0`). -/
theorem isConvergentToZero_approxParamMatrix_iff {T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ} (hT : 0 < T)
    (ha₁₁0 : 0 ≤ a₁₁) (ha₁₂0 : 0 ≤ a₁₂) (ha₂₁0 : 0 ≤ a₂₁) (ha₂₂0 : 0 ≤ a₂₂)
    (ha₁₁ : a₁₁ < 1) (hθ : 0 < θ) :
    IsConvergentToZero (approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) ↔
      approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ < 0 := by
  rw [isConvergentToZero_fin_two_iff
    (approxParamMatrix_nonneg hT.le ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0 hθ.le)]
  simp only [approxParamMatrix_zero_zero, approxParamMatrix_zero_one, approxParamMatrix_one_zero,
    approxParamMatrix_one_one]
  rw [approxParamCharFun_def]
  have hdiv_eq : a₁₁ * (a₂₂ / θ) = a₁₁ * a₂₂ / θ := by ring
  rw [hdiv_eq]
  constructor
  · rintro ⟨_, _, hsum⟩; linarith
  · intro hlt
    have heff : 0 ≤ a₁₂ * a₂₁ * expDiffDiv T θ :=
      mul_nonneg (mul_nonneg ha₁₂0 ha₂₁0) (expDiffDiv_nonneg hT.le θ)
    have hprod : 0 < (1 - a₁₁) * (1 - a₂₂ / θ) := by
      have hid : (1 - a₁₁) * (1 - a₂₂ / θ) =
          -(a₁₁ + a₂₂ / θ - 1 - a₁₁ * a₂₂ / θ) := by ring
      linarith
    have h22 : a₂₂ / θ < 1 := by
      have hpos : 0 < 1 - a₂₂ / θ := pos_of_mul_pos_right hprod (sub_pos.mpr ha₁₁).le
      linarith
    exact ⟨ha₁₁, h22, by linarith⟩

/-- Explicit derivative `h̃'(θ)` on `(0, ∞)`. -/
noncomputable def approxParamCharFunDeriv (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : ℝ :=
  (a₁₂ * a₂₁ * Real.exp (θ * T) * (θ * T - 1) - paramTau a₁₁ a₁₂ a₂₁ a₂₂) / θ ^ 2

/-- Definitional equation for `Papers.«arxiv-2407.21131».approxParamCharFunDeriv`. -/
lemma approxParamCharFunDeriv_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      (a₁₂ * a₂₁ * Real.exp (θ * T) * (θ * T - 1) - paramTau a₁₁ a₁₂ a₂₁ a₂₂) / θ ^ 2 := rfl

/-- Explicit second derivative `h̃''(θ)` on `(0, ∞)`. -/
noncomputable def approxParamCharFunDeriv2 (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : ℝ :=
  (a₁₂ * a₂₁ * Real.exp (θ * T) * (1 + (θ * T - 1) ^ 2) +
    2 * paramTau a₁₁ a₁₂ a₂₁ a₂₂) / θ ^ 3

/-- Definitional equation for `Papers.«arxiv-2407.21131».approxParamCharFunDeriv2`. -/
lemma approxParamCharFunDeriv2_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    approxParamCharFunDeriv2 T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      (a₁₂ * a₂₁ * Real.exp (θ * T) * (1 + (θ * T - 1) ^ 2) +
        2 * paramTau a₁₁ a₁₂ a₂₁ a₂₂) / θ ^ 3 := rfl

/-- Differentiability of `h̃` on `(0, ∞)`. -/
theorem hasDerivAt_approxParamCharFun (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂)
      (approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ) θ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℝ)⁻¹) (-(θ ^ 2)⁻¹) θ := hasDerivAt_inv hθ.ne'
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (u * T) / u)
      ((Real.exp (θ * T) * T * θ - Real.exp (θ * T) * 1) / θ ^ 2) θ := by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (u * T)) (Real.exp (θ * T) * T) θ := by
      simpa using ((hasDerivAt_id θ).mul_const T).exp
    exact he.div (hasDerivAt_id θ) hθ.ne'
  have hd := ((hasDerivAt_const θ (a₁₁ - 1)).add
    (h1.const_mul (paramTau a₁₁ a₁₂ a₂₁ a₂₂))).add (h2.const_mul (a₁₂ * a₂₁))
  have hcongr : (fun u : ℝ ↦ a₁₁ - 1 + paramTau a₁₁ a₁₂ a₂₁ a₂₂ * u⁻¹ +
      a₁₂ * a₂₁ * (Real.exp (u * T) / u)) =ᶠ[𝓝 θ]
      approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ := by
    filter_upwards [Ioi_mem_nhds hθ] with u hu
    rw [approxParamCharFun_eq_tau_add_exp hu.ne']
    ring
  refine (hd.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  rw [approxParamCharFunDeriv_def]
  field_simp [hθ.ne']
  ring

/-- Differentiability of `h̃'` on `(0, ∞)` with derivative `h̃''(θ)`. -/
theorem hasDerivAt_approxParamCharFunDeriv (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂)
      (approxParamCharFunDeriv2 T a₁₁ a₁₂ a₂₁ a₂₂ θ) θ := by
  have he : HasDerivAt (fun u : ℝ ↦ Real.exp (u * T)) (Real.exp (θ * T) * T) θ := by
    simpa using ((hasDerivAt_id θ).mul_const T).exp
  have hl : HasDerivAt (fun u : ℝ ↦ u * T - 1) T θ := by
    simpa using ((hasDerivAt_id θ).mul_const T).sub_const 1
  have hnum : HasDerivAt
      (fun u : ℝ ↦ a₁₂ * a₂₁ * Real.exp (u * T) * (u * T - 1) - paramTau a₁₁ a₁₂ a₂₁ a₂₂)
      ((a₁₂ * a₂₁ * (Real.exp (θ * T) * T)) * (θ * T - 1) +
        (a₁₂ * a₂₁ * Real.exp (θ * T)) * T) θ := by
    have hmul := ((he.const_mul (a₁₂ * a₂₁)).mul hl).sub_const (paramTau a₁₁ a₁₂ a₂₁ a₂₂)
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp only [Pi.mul_apply])
  have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * θ) θ := by
    simpa using hasDerivAt_pow 2 θ
  refine (hnum.div hden (pow_ne_zero 2 hθ.ne')).congr_deriv ?_
  rw [approxParamCharFunDeriv2_def]
  field_simp [hθ.ne']
  ring

/-- Continuity of `h̃` on `(0, ∞)`. -/
theorem continuousOn_approxParamCharFun (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    ContinuousOn (approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂) (Ioi 0) := fun _ hθ ↦
  (hasDerivAt_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ hθ).continuousAt.continuousWithinAt

/-- Continuity of `h̃'` on `(0, ∞)`. -/
theorem continuousOn_approxParamCharFunDeriv (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    ContinuousOn (approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂) (Ioi 0) := fun _ hθ ↦
  (hasDerivAt_approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ hθ).continuousAt.continuousWithinAt

private lemma strictMonoOn_approxParamCharFunDeriv {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (htau : 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂) :
    StrictMonoOn (approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn_approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂) fun θ hθ ↦ ?_
  rw [interior_Ioi] at hθ
  rw [(hasDerivAt_approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ hθ).deriv, approxParamCharFunDeriv2_def]
  have h1 : 0 ≤ a₁₂ * a₂₁ * Real.exp (θ * T) * (1 + (θ * T - 1) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha₁₂ ha₂₁) (Real.exp_pos _).le) (by positivity)
  exact div_pos (by linarith) (pow_pos hθ 3)

/-- If `0 ≤ a₁₂`, `0 ≤ a₂₁`, and `0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂`, then
`approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂` has positive second derivative and is strictly convex on
`(0, ∞)`. -/
theorem strictConvexOn_approxParamCharFun {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (htau : 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂) :
    StrictConvexOn ℝ (Ioi 0) (approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    (continuousOn_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂) fun θ hθ ↦ ?_
  rw [interior_Ioi] at hθ
  have hderiv_eq : ∀ᶠ u in 𝓝 θ,
      deriv (approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂) u =
        approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ u := by
    filter_upwards [Ioi_mem_nhds hθ] with u hu
    exact (hasDerivAt_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ hu).deriv
  have hd2 : HasDerivAt (deriv (approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂))
      (approxParamCharFunDeriv2 T a₁₁ a₁₂ a₂₁ a₂₂ θ) θ :=
    (hasDerivAt_approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ hθ).congr_of_eventuallyEq hderiv_eq
  rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv, approxParamCharFunDeriv2_def]
  have h1 : 0 ≤ a₁₂ * a₂₁ * Real.exp (θ * T) * (1 + (θ * T - 1) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha₁₂ ha₂₁) (Real.exp_pos _).le) (by positivity)
  exact div_pos (by linarith) (pow_pos hθ 3)

/-- Closed-form minimizer `θ₁ = (W₀(τ / (e * a₁₂ * a₂₁)) + 1) / T` of `h̃`. -/
noncomputable def approxCriticalTheta (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : ℝ :=
  (Real.lambertW (paramTau a₁₁ a₁₂ a₂₁ a₂₂ / (Real.exp 1 * (a₁₂ * a₂₁))) + 1) / T

/-- Definitional equation for `Papers.«arxiv-2407.21131».approxCriticalTheta`. -/
lemma approxCriticalTheta_def (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    approxCriticalTheta T a₁₁ a₁₂ a₂₁ a₂₂ =
      (Real.lambertW (paramTau a₁₁ a₁₂ a₂₁ a₂₂ / (Real.exp 1 * (a₁₂ * a₂₁))) + 1) / T := rfl

/-- When `T > 0`, `τ > 0`, and `a₁₂ * a₂₁ > 0`, `θ₁ = approxCriticalTheta` satisfies
`θ₁ > 1 / T > 0`, `h̃'(θ₁) = 0`, and `h̃(θ₁) = a₁₁ - 1 + a₁₂ * a₂₁ * T * exp(θ₁ * T)`. -/
theorem approxCriticalTheta_spec {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (hoff : 0 < a₁₂ * a₂₁) (htau : 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂) :
    let θ₁ := approxCriticalTheta T a₁₁ a₁₂ a₂₁ a₂₂
    1 / T < θ₁ ∧ 0 < θ₁ ∧
      approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ = 0 ∧
      approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ =
        a₁₁ - 1 + a₁₂ * a₂₁ * T * Real.exp (θ₁ * T) := by
  intro θ₁
  let x : ℝ := paramTau a₁₁ a₁₂ a₂₁ a₂₂ / (Real.exp 1 * (a₁₂ * a₂₁))
  have hx_pos : 0 < x := div_pos htau (mul_pos (Real.exp_pos 1) hoff)
  have hx_ge : -Real.exp (-1) ≤ x := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hx_pos.le
  have hW_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
  have hW_eq : Real.lambertW x * Real.exp (Real.lambertW x) = x := Real.lambertW_mul_exp hx_ge
  have hθ₁_gt : 1 / T < θ₁ := div_lt_div_of_pos_right (by linarith) hT
  have hθ₁_pos : 0 < θ₁ := (one_div_pos.mpr hT).trans hθ₁_gt
  have hθT_sub : θ₁ * T - 1 = Real.lambertW x := by
    have hθ₁_eq : θ₁ = (Real.lambertW x + 1) / T := approxCriticalTheta_def T a₁₁ a₁₂ a₂₁ a₂₂
    rw [hθ₁_eq, div_mul_cancel₀ _ hT.ne']
    ring
  have hroot : a₁₂ * a₂₁ * Real.exp (θ₁ * T) * (θ₁ * T - 1) = paramTau a₁₁ a₁₂ a₂₁ a₂₂ := by
    have hexp : Real.exp (θ₁ * T) = Real.exp 1 * Real.exp (Real.lambertW x) := by
      rw [← Real.exp_add, show 1 + Real.lambertW x = θ₁ * T by linarith]
    rw [hexp, hθT_sub]
    calc a₁₂ * a₂₁ * (Real.exp 1 * Real.exp (Real.lambertW x)) * Real.lambertW x
        = a₁₂ * a₂₁ * Real.exp 1 * (Real.lambertW x * Real.exp (Real.lambertW x)) := by ring
      _ = (Real.exp 1 * (a₁₂ * a₂₁)) * x := by rw [hW_eq]; ring
      _ = paramTau a₁₁ a₁₂ a₂₁ a₂₂ := by
        dsimp [x]
        rw [mul_div_cancel₀ _ (mul_pos (Real.exp_pos 1) hoff).ne']
  have hd_zero : approxParamCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ = 0 := by
    rw [approxParamCharFunDeriv_def, hroot, sub_self, zero_div]
  have hval : approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ =
      a₁₁ - 1 + a₁₂ * a₂₁ * T * Real.exp (θ₁ * T) := by
    rw [approxParamCharFun_eq_tau_add_exp hθ₁_pos.ne', ← hroot]
    field_simp [hθ₁_pos.ne']
    ring
  exact ⟨hθ₁_gt, hθ₁_pos, hd_zero, hval⟩

private lemma approxParamCharFun_anti_mono {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (hoff : 0 < a₁₂ * a₂₁)
    (htau : 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂) :
    let θ₁ := approxCriticalTheta T a₁₁ a₁₂ a₂₁ a₂₂
    StrictAntiOn (approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂) (Ioc 0 θ₁) ∧
      StrictMonoOn (approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂) (Ici θ₁) := by
  intro θ₁
  obtain ⟨_, hθ₁_pos, hθ₁_deriv, _⟩ := approxCriticalTheta_spec hT hoff htau
  have hd_mono := strictMonoOn_approxParamCharFunDeriv (T := T) ha₁₂ ha₂₁ htau
  refine ⟨?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioc 0 θ₁)
      ((continuousOn_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂).mono Ioc_subset_Ioi_self)
      fun θ hθ ↦ ?_
    rw [interior_Ioc] at hθ
    rw [(hasDerivAt_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ hθ.1).deriv, ← hθ₁_deriv]
    exact hd_mono hθ.1 hθ₁_pos hθ.2
  · refine strictMonoOn_of_deriv_pos (convex_Ici θ₁)
      ((continuousOn_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂).mono (Ici_subset_Ioi.mpr hθ₁_pos))
      fun θ hθ ↦ ?_
    rw [interior_Ici] at hθ
    have hθ_pos : 0 < θ := hθ₁_pos.trans hθ
    rw [(hasDerivAt_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ hθ_pos).deriv, ← hθ₁_deriv]
    exact hd_mono hθ₁_pos hθ_pos hθ

/-- Global minimum property: `h̃(θ₁) ≤ h̃(θ)` for all `θ > 0`. -/
theorem approxParamCharFun_ge_at_criticalTheta {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (hoff : 0 < a₁₂ * a₂₁)
    (htau : 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂) {θ : ℝ} (hθ : 0 < θ) :
    approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ (approxCriticalTheta T a₁₁ a₁₂ a₂₁ a₂₂) ≤
      approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
  obtain ⟨hanti, hmono⟩ := approxParamCharFun_anti_mono hT ha₁₂ ha₂₁ hoff htau
  obtain ⟨_, hθ₁_pos, _, _⟩ := approxCriticalTheta_spec hT hoff htau
  rcases le_total θ (approxCriticalTheta T a₁₁ a₁₂ a₂₁ a₂₂) with hle | hge
  · exact hanti.antitoneOn ⟨hθ, hle⟩ ⟨hθ₁_pos, le_rfl⟩ hle
  · exact hmono.monotoneOn self_mem_Ici hge hge

private lemma tendsto_approxParamCharFun_atTop {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₂₂ : 0 ≤ a₂₂) (ha₁₁ : a₁₁ < 1) (hoff : 0 < a₁₂ * a₂₁) :
    Tendsto (approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂) atTop atTop := by
  have hlow : ∀ᶠ θ in atTop,
      a₁₁ - 1 + a₁₂ * a₂₁ * expDiffDiv T θ ≤ approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    rw [approxParamCharFun_def]
    have hnn : 0 ≤ (1 - a₁₁) * (a₂₂ / θ) :=
      mul_nonneg (sub_pos.mpr ha₁₁).le (div_nonneg ha₂₂ hθ.le)
    have hid : a₁₁ - 1 + (1 - a₁₁) * (a₂₂ / θ) + a₁₂ * a₂₁ * expDiffDiv T θ =
        a₁₁ + a₂₂ / θ - 1 - a₁₁ * a₂₂ / θ + a₁₂ * a₂₁ * expDiffDiv T θ := by ring
    linarith
  exact tendsto_atTop_mono' _ hlow
    (tendsto_const_nhds.add_atTop ((tendsto_expDiffDiv_atTop hT).const_mul_atTop hoff))

private lemma exists_unique_zero_of_strictMono_interval {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b)) (hf_mono : StrictMonoOn f (Icc a b))
    (hfa : f a < 0) (hfb : 0 < f b) : ∃! x ∈ Icc a b, f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf_cont ⟨hfa.le, hfb.le⟩
  refine ⟨x, ⟨hx, hfx⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  exact hf_mono.injOn hy hx (hfy.trans hfx.symm)

/-- Assuming `0 < T`, `0 ≤ aᵢⱼ`, `a₁₁ < 1`, `0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂`, and
`0 < a₁₂ * a₂₁`, if `a₁₂ * a₂₁ * T * exp(θ₁ * T) < 1 - a₁₁` where `θ₁ = approxCriticalTheta`,
then `h̃(θ₁) < 0` and there exist `0 < σ₁ < θ₁ < σ₂` such that `approxParamMatrix` converges to
zero for `θ > 0` if and only if `θ ∈ (σ₁, σ₂)`. -/
theorem approxParamMatrix_lemma2_part_ii {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₁0 : 0 ≤ a₁₁) (ha₁₂0 : 0 ≤ a₁₂) (ha₂₁0 : 0 ≤ a₂₁) (ha₂₂0 : 0 ≤ a₂₂)
    (ha₁₁ : a₁₁ < 1) (htau : 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂) (hoff : 0 < a₁₂ * a₂₁)
    (hcond : a₁₂ * a₂₁ * T * Real.exp (approxCriticalTheta T a₁₁ a₁₂ a₂₁ a₂₂ * T) < 1 - a₁₁) :
    let θ₁ := approxCriticalTheta T a₁₁ a₁₂ a₂₁ a₂₂
    approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ < 0 ∧
      ∃ σ₁ σ₂ : ℝ, 0 < σ₁ ∧ σ₁ < θ₁ ∧ θ₁ < σ₂ ∧
        approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ σ₁ = 0 ∧
        approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ σ₂ = 0 ∧
        ∀ θ > 0, IsConvergentToZero (approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) ↔
          θ ∈ Ioo σ₁ σ₂ := by
  intro θ₁
  obtain ⟨_, hθ₁_pos, _, hθ₁_val⟩ := approxCriticalTheta_spec hT hoff htau
  have hhθ₁ : approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ < 0 := by linarith
  obtain ⟨hanti, hmono⟩ := approxParamCharFun_anti_mono hT ha₁₂0 ha₂₁0 hoff htau
  have hnum0 : 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂ + a₁₂ * a₂₁ := add_pos htau hoff
  have hlow0 : ∀ θ > 0, a₁₁ - 1 + (paramTau a₁₁ a₁₂ a₂₁ a₂₂ + a₁₂ * a₂₁) / θ <
      approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := fun θ hθ ↦ by
    rw [approxParamCharFun_eq_tau_add_exp hθ.ne']
    have hexp : 1 < Real.exp (θ * T) := Real.one_lt_exp_iff.mpr (mul_pos hθ hT)
    have hdiv : a₁₂ * a₂₁ / θ < a₁₂ * a₂₁ * Real.exp (θ * T) / θ :=
      div_lt_div_of_pos_right (lt_mul_of_one_lt_right hoff hexp) hθ
    linarith [show (paramTau a₁₁ a₁₂ a₂₁ a₂₂ + a₁₂ * a₂₁) / θ =
      paramTau a₁₁ a₁₂ a₂₁ a₂₂ / θ + a₁₂ * a₂₁ / θ by ring]
  let ε₁ : ℝ := min (θ₁ / 2) ((paramTau a₁₁ a₁₂ a₂₁ a₂₂ + a₁₂ * a₂₁) / (2 - a₁₁))
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hθ₁_pos) (div_pos hnum0 (by linarith))
  have hε₁_lt_θ₁ : ε₁ < θ₁ := (min_le_left _ _).trans_lt (half_lt_self hθ₁_pos)
  have hh_ε₁_pos : 0 < approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ ε₁ := by
    have hmult : ε₁ * (2 - a₁₁) ≤ paramTau a₁₁ a₁₂ a₂₁ a₂₂ + a₁₂ * a₂₁ :=
      (le_div_iff₀ (by linarith : 0 < 2 - a₁₁)).mp (min_le_right _ _)
    have h2 : 2 - a₁₁ ≤ (paramTau a₁₁ a₁₂ a₂₁ a₂₂ + a₁₂ * a₂₁) / ε₁ :=
      (le_div_iff₀ hε₁_pos).mpr (by linarith)
    linarith [hlow0 ε₁ hε₁_pos]
  obtain ⟨σ₁, hσ₁_mem, hσ₁_eq⟩ := intermediate_value_Icc' hε₁_lt_θ₁.le
    ((continuousOn_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂).mono
      fun _ h ↦ hε₁_pos.trans_le h.1)
    ⟨hhθ₁.le, hh_ε₁_pos.le⟩
  have hσ₁_pos : 0 < σ₁ := hε₁_pos.trans_le hσ₁_mem.1
  have hσ₁_lt_θ₁ : σ₁ < θ₁ := lt_of_le_of_ne hσ₁_mem.2 fun h ↦ by rw [h] at hσ₁_eq; linarith
  have htend := tendsto_approxParamCharFun_atTop hT ha₂₂0 ha₁₁ hoff
  obtain ⟨C, hC_pos, hC_gt⟩ := ((htend.eventually_gt_atTop 0).and (Ioi_mem_atTop θ₁)).exists
  obtain ⟨σ₂, ⟨hσ₂_mem, hσ₂_eq⟩, _⟩ := exists_unique_zero_of_strictMono_interval
    hC_gt ((continuousOn_approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂).mono
      fun _ h ↦ hθ₁_pos.trans_le h.1)
    (hmono.mono Icc_subset_Ici_self) hhθ₁ hC_pos
  have hθ₁_lt_σ₂ : θ₁ < σ₂ := lt_of_le_of_ne hσ₂_mem.1 fun h ↦ by rw [← h] at hσ₂_eq; linarith
  refine ⟨hhθ₁, σ₁, σ₂, hσ₁_pos, hσ₁_lt_θ₁, hθ₁_lt_σ₂, hσ₁_eq, hσ₂_eq, fun θ hθ ↦ ?_⟩
  rw [isConvergentToZero_approxParamMatrix_iff hT ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0 ha₁₁ hθ]
  constructor
  · intro hhθ
    have hσ₁_lt_θ : σ₁ < θ := by
      by_contra hle
      push Not at hle
      have hnonneg : 0 ≤ approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
        rw [← hσ₁_eq]
        exact hanti.antitoneOn ⟨hθ, hle.trans hσ₁_lt_θ₁.le⟩ ⟨hσ₁_pos, hσ₁_lt_θ₁.le⟩ hle
      linarith
    have hθ_lt_σ₂ : θ < σ₂ := by
      by_contra hge
      push Not at hge
      have hnonneg : 0 ≤ approxParamCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
        rw [← hσ₂_eq]
        exact hmono.monotoneOn hθ₁_lt_σ₂.le (hθ₁_lt_σ₂.le.trans hge) hge
      linarith
    exact ⟨hσ₁_lt_θ, hθ_lt_σ₂⟩
  · rintro ⟨hσ₁θ, hθσ₂⟩
    rcases le_total θ θ₁ with hle | hge
    · exact (hanti ⟨hσ₁_pos, hσ₁_lt_θ₁.le⟩ ⟨hθ, hle⟩ hσ₁θ).trans_eq hσ₁_eq
    · exact (hmono hge hθ₁_lt_σ₂.le hθσ₂).trans_eq hσ₂_eq

/-- Complementary off-diagonal vanishing case for `M̃(θ)`: when `a₁₂ * a₂₁ = 0` (`T > 0`, `θ > 0`),
`M̃(θ)` converges to zero if and only if `a₁₁ < 1` and `a₂₂ < θ`. -/
theorem isConvergentToZero_approxParamMatrix_of_offDiag_zero_iff {T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 < T) (ha₁₁0 : 0 ≤ a₁₁) (ha₁₂0 : 0 ≤ a₁₂) (ha₂₁0 : 0 ≤ a₂₁) (ha₂₂0 : 0 ≤ a₂₂)
    (hoff : a₁₂ * a₂₁ = 0) (hθ : 0 < θ) :
    IsConvergentToZero (approxParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) ↔ a₁₁ < 1 ∧ a₂₂ < θ := by
  rw [isConvergentToZero_fin_two_iff
    (approxParamMatrix_nonneg hT.le ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0 hθ.le)]
  simp only [approxParamMatrix_zero_zero, approxParamMatrix_zero_one, approxParamMatrix_one_zero,
    approxParamMatrix_one_one]
  have hmul0 : a₁₂ * expDiffDiv T θ * a₂₁ = 0 := by
    calc a₁₂ * expDiffDiv T θ * a₂₁ = a₁₂ * a₂₁ * expDiffDiv T θ := by ring
      _ = 0 := by rw [hoff, zero_mul]
  rw [hmul0, sub_zero]
  constructor
  · rintro ⟨ha₁₁, h22, _⟩
    exact ⟨ha₁₁, (div_lt_one hθ).mp h22⟩
  · rintro ⟨ha₁₁, ha₂₂θ⟩
    have h22 : a₂₂ / θ < 1 := (div_lt_one hθ).mpr ha₂₂θ
    have hsum : a₁₁ + a₂₂ / θ < 1 + a₁₁ * (a₂₂ / θ) := by nlinarith
    exact ⟨ha₁₁, h22, hsum⟩

end ApproxParameterizedMatrix

section Example1

/-- Evaluation of `paramTau` at parameters `(a₁₁, a₁₂, a₂₁, a₂₂) = (0.3, 0.62, 0.45, 0.63)`. -/
theorem exampleOne_tau_eq : paramTau 0.3 0.62 0.45 0.63 = 0.162 := by
  rw [paramTau_def]; norm_num

/-- Explicit evaluation `h(0) = 0.0056 > 0` for parameters
`(T, a₁₁, a₁₂, a₂₁, a₂₂) = (0.98, 0.3, 0.62, 0.45, 0.63)`. -/
theorem exampleOne_h0_pos :
    paramCharFun 0.98 0.3 0.62 0.45 0.63 0 = 0.0056 ∧
      0 < paramCharFun 0.98 0.3 0.62 0.45 0.63 0 := by
  rw [paramCharFun_zero]; constructor <;> norm_num

/-- Non-convergence of `paramMatrix 0.98 0.3 0.62 0.45 0.63 0` to zero. -/
theorem exampleOne_not_isConvergentToZero_paramMatrix_zero :
    ¬ IsConvergentToZero (paramMatrix 0.98 0.3 0.62 0.45 0.63 0) := by
  rw [isConvergentToZero_paramMatrix_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl]
  linarith [exampleOne_h0_pos.2]

/-- Separation witness: for `(T, a₁₁, a₁₂, a₂₁, a₂₂) = (0.98, 0.3, 0.62, 0.45, 0.63)`, the
majorant threshold `a₁₂ * a₂₁ * T * exp(θ₁ * T) < 1 - a₁₁` fails and `approxParamMatrix` does not
converge to zero for any `θ > 0`. -/
theorem exampleOne_not_isConvergentToZero_approxParamMatrix :
    1 - (0.3 : ℝ) <
        0.62 * 0.45 * 0.98 * Real.exp (approxCriticalTheta 0.98 0.3 0.62 0.45 0.63 * 0.98) ∧
      ∀ θ > 0, ¬ IsConvergentToZero (approxParamMatrix 0.98 0.3 0.62 0.45 0.63 θ) := by
  have hT : (0 : ℝ) < 0.98 := by norm_num
  have hoff : (0 : ℝ) < 0.62 * 0.45 := by norm_num
  have htau : 0 < paramTau 0.3 0.62 0.45 0.63 := by rw [exampleOne_tau_eq]; norm_num
  obtain ⟨hθ₁_gt, _, _, hθ₁_val⟩ := approxCriticalTheta_spec hT hoff htau
  have h1_lt : 1 < approxCriticalTheta 0.98 0.3 0.62 0.45 0.63 * 0.98 :=
    (div_lt_iff₀ hT).mp hθ₁_gt
  have hexp_gt : (2.7182818283 : ℝ) <
      Real.exp (approxCriticalTheta 0.98 0.3 0.62 0.45 0.63 * 0.98) :=
    Real.exp_one_gt_d9.trans (Real.exp_lt_exp.mpr h1_lt)
  have hfail : 1 - (0.3 : ℝ) <
      0.62 * 0.45 * 0.98 * Real.exp (approxCriticalTheta 0.98 0.3 0.62 0.45 0.63 * 0.98) := by
    nlinarith
  refine ⟨hfail, fun θ hθ ↦ ?_⟩
  rw [isConvergentToZero_approxParamMatrix_iff hT (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hθ]
  have hmin := approxParamCharFun_ge_at_criticalTheta hT (by norm_num) (by norm_num) hoff htau hθ
  linarith

/-- Separation witness: for `(T, a₁₁, a₁₂, a₂₁, a₂₂) = (0.98, 0.3, 0.62, 0.45, 0.63)` at
`θ₀ = 0.3505`, `h(θ₀) < 0` and `paramMatrix` converges to zero. -/
theorem exampleOne_paramMatrix_converges_at_theta0 :
    paramCharFun 0.98 0.3 0.62 0.45 0.63 0.3505 < 0 ∧
      IsConvergentToZero (paramMatrix 0.98 0.3 0.62 0.45 0.63 0.3505) := by
  let u : ℝ := 0.3505 * 0.98
  have hb_pos := Real.exp_bound (x := u) (by dsimp [u]; norm_num) (n := 4) (by norm_num)
  have hb_neg := Real.exp_bound (x := -u) (by dsimp [u]; norm_num) (n := 4) (by norm_num)
  have hexp_upper :
      Real.exp u ≤ (∑ m ∈ Finset.range 4, u ^ m / m.factorial) + |u| ^ 4 * (5 / 96) := by
    have h1 := (abs_sub_le_iff.mp hb_pos).1
    dsimp [u] at h1 ⊢
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1 ⊢
    linarith
  have hexp_neg_lower :
      (∑ m ∈ Finset.range 4, (-u) ^ m / m.factorial) - |-u| ^ 4 * (5 / 96) ≤ Real.exp (-u) := by
    have h2 := (abs_sub_le_iff.mp hb_neg).2
    dsimp [u] at h2 ⊢
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2 ⊢
    linarith
  have hh_neg : paramCharFun 0.98 0.3 0.62 0.45 0.63 0.3505 < 0 := by
    rw [paramCharFun_def, expDiffDiv_of_ne_zero _ (by norm_num),
      oneSubExpNegDiv_of_ne_zero _ (by norm_num)]
    rw [show (-0.3505 : ℝ) * 0.98 = -(34349 / 100000) by norm_num,
      show (0.3505 : ℝ) * 0.98 = 34349 / 100000 by norm_num]
    dsimp [u] at hexp_upper hexp_neg_lower
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp_upper hexp_neg_lower ⊢
    linarith
  refine ⟨hh_neg, ?_⟩
  exact (isConvergentToZero_paramMatrix_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr hh_neg

end Example1

end Papers.arxiv_2407_21131
