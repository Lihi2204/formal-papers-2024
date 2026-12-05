module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tod, "Rod Structures and Patching
   Matrices: a review", arXiv:2411.02096, https://arxiv.org/abs/2411.02096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_02096.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kerr, Taub-NUT, Taub-Bolt, and Kerr–Taub-Bolt Metrics

This module formalizes Sections 4.2, 4.3, and 4.4 of Paul Tod, *Rod Structures and Patching
Matrices: a review* (`arXiv:2411.02096`):

- **Section 4.2 (Kerr)**: Riemannian Gram matrix (31), Weyl–Papapetrou coordinates (32)–(33),
  rod kernel vectors, repaired twist potential `kerrPsi` satisfying the `(R, θ)` twist PDEs,
  disproof `erratum_k6_missing_cos` of the literal formula (34), patching matrices (35),
  (36), (37), and the unimodular conjugation preparing `P_+` for node passing.
- **Section 4.3 (Taub-NUT, self-dual Taub-NUT, Taub-bolt, and Hermiticity)**: Riemannian Gram
  matrix (40), determinant (41), rod kernel vectors, twist potential (43), patching
  matrices (44), (45), (46), self-dual Taub-NUT limit (47)–(48), repaired Taub-bolt
  patching matrix, disproof `erratum_tn10_offdiag_factor` of the literal (49) off-diagonal
  factor, and closedness of the conformally rescaled Kähler forms `(R ∓ N)⁻² Ω` via `extDeriv`.
- **Section 4.4 (Kerr–Taub-bolt)**: Metric functions, repaired `ktbPR` identity and Gram
  determinant, disproof `erratum_ktb_PR_power` of the literal `N² / (N² - a²)` power in `P_R`,
  patching matrix (50), and uniqueness of the two-node ansatz (51) from `det P_+ = -1`.

All results are proved under standard Lean axioms with zero `sorry`.
-/

namespace Papers.arxiv_2411_02096

noncomputable section

public section

open Matrix

/-! ### Section 4.2: Kerr -/

/-- The Riemannian Kerr metric function `Σ² = R² - a² cos² θ`. -/
def kerrSigmaSq (a R θ : ℝ) : ℝ :=
  R ^ 2 - a ^ 2 * Real.cos θ ^ 2

theorem kerrSigmaSq_def (a R θ : ℝ) :
    kerrSigmaSq a R θ = R ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by rfl

/-- The Riemannian Kerr radial discriminant `Δ = R² - 2 m R - a²`. -/
def kerrDelta (m a R : ℝ) : ℝ :=
  R ^ 2 - 2 * m * R - a ^ 2

theorem kerrDelta_def (m a R : ℝ) :
    kerrDelta m a R = R ^ 2 - 2 * m * R - a ^ 2 := by rfl

/-- The Riemannian Kerr `2 × 2` Gram (Yang) matrix `J` (equation (31)). -/
def kerrGram (m a R θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - 2 * m * R / kerrSigmaSq a R θ,
     2 * m * a * R * Real.sin θ ^ 2 / kerrSigmaSq a R θ;
     2 * m * a * R * Real.sin θ ^ 2 / kerrSigmaSq a R θ,
     (R ^ 2 - a ^ 2) * Real.sin θ ^ 2 -
       2 * m * a ^ 2 * R * Real.sin θ ^ 4 / kerrSigmaSq a R θ]

theorem kerrGram_def (m a R θ : ℝ) :
    kerrGram m a R θ =
      !![1 - 2 * m * R / kerrSigmaSq a R θ,
         2 * m * a * R * Real.sin θ ^ 2 / kerrSigmaSq a R θ;
         2 * m * a * R * Real.sin θ ^ 2 / kerrSigmaSq a R θ,
         (R ^ 2 - a ^ 2) * Real.sin θ ^ 2 -
           2 * m * a ^ 2 * R * Real.sin θ ^ 4 / kerrSigmaSq a R θ] := by rfl

@[simp]
theorem kerrGram_apply_00 (m a R θ : ℝ) :
    kerrGram m a R θ 0 0 = 1 - 2 * m * R / kerrSigmaSq a R θ := by rfl

@[simp]
theorem kerrGram_apply_01 (m a R θ : ℝ) :
    kerrGram m a R θ 0 1 = 2 * m * a * R * Real.sin θ ^ 2 / kerrSigmaSq a R θ := by rfl

@[simp]
theorem kerrGram_apply_10 (m a R θ : ℝ) :
    kerrGram m a R θ 1 0 = 2 * m * a * R * Real.sin θ ^ 2 / kerrSigmaSq a R θ := by rfl

@[simp]
theorem kerrGram_apply_11 (m a R θ : ℝ) :
    kerrGram m a R θ 1 1 =
      (R ^ 2 - a ^ 2) * Real.sin θ ^ 2 -
        2 * m * a ^ 2 * R * Real.sin θ ^ 4 / kerrSigmaSq a R θ := by rfl

/-- The Weyl–Papapetrou radial coordinate `r = √Δ sin θ` for Riemannian Kerr (equation (32)). -/
def kerrR (m a R θ : ℝ) : ℝ :=
  Real.sqrt (kerrDelta m a R) * Real.sin θ

theorem kerrR_def (m a R θ : ℝ) :
    kerrR m a R θ = Real.sqrt (kerrDelta m a R) * Real.sin θ := by rfl

/-- The Weyl–Papapetrou axial coordinate `z = (R - m) cos θ` for Riemannian Kerr (equation (33)). -/
def kerrZ (m R θ : ℝ) : ℝ :=
  (R - m) * Real.cos θ

theorem kerrZ_def (m R θ : ℝ) :
    kerrZ m R θ = (R - m) * Real.cos θ := by rfl

/-- Determinant of the Riemannian Kerr Gram matrix: `det J = Δ sin² θ` (equation (32)). -/
theorem det_kerrGram {a R θ : ℝ} (hS : kerrSigmaSq a R θ ≠ 0) (m : ℝ) :
    (kerrGram m a R θ).det = kerrDelta m a R * Real.sin θ ^ 2 := by
  rw [kerrGram_def, Matrix.det_fin_two_of]
  have htrig : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hS]
  rw [kerrSigmaSq_def, kerrDelta_def, htrig]
  ring

/-- On the top rod `θ = 0`, the Killing vector `∂_φ` lies in the kernel of `kerrGram`. -/
theorem kerrGram_mulVec_axis_zero (m a R : ℝ) :
    kerrGram m a R 0 *ᵥ ![0, 1] = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kerrGram_def]

/-- On the bottom rod `θ = π`, the Killing vector `∂_φ` lies in the kernel of `kerrGram`. -/
theorem kerrGram_mulVec_axis_pi (m a R : ℝ) :
    kerrGram m a R Real.pi *ᵥ ![0, 1] = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kerrGram_def]

/-- On the middle rod `R = R₊` (`kerrDelta m a R₊ = 0`), the Killing vector
`∂_t - (a / (2 m R₊)) ∂_φ` lies in the kernel of `kerrGram`. -/
theorem kerrGram_mulVec_bolt {m a R θ : ℝ} (hΔ : kerrDelta m a R = 0)
    (hm : m ≠ 0) (hR : R ≠ 0) (hS : kerrSigmaSq a R θ ≠ 0) :
    kerrGram m a R θ *ᵥ ![1, -a / (2 * m * R)] = 0 := by
  have hR2 : R ^ 2 = 2 * m * R + a ^ 2 := by
    rw [kerrDelta_def] at hΔ
    linarith
  have htrig : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hmR : 2 * m * R ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hR
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kerrGram_def]
    field_simp [hS, hmR]
    rw [kerrSigmaSq_def, htrig, hR2]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kerrGram_def]
    field_simp [hS, hmR]
    rw [kerrSigmaSq_def, htrig, hR2]
    ring_nf
    rw [hR2]
    ring

/-- Repaired twist potential `ψ = 2 m a cos θ / (R² - a² cos² θ)` for Riemannian Kerr
(restoring the missing `cos θ` factor in equation (34)). -/
def kerrPsi (m a R θ : ℝ) : ℝ :=
  2 * m * a * Real.cos θ / kerrSigmaSq a R θ

theorem kerrPsi_def (m a R θ : ℝ) :
    kerrPsi m a R θ = 2 * m * a * Real.cos θ / kerrSigmaSq a R θ := by rfl

/-- The literal compiled formula (34) omitting the `cos θ` factor in the numerator. -/
def kerrPsiLit (m a R θ : ℝ) : ℝ :=
  2 * m * a / kerrSigmaSq a R θ

theorem kerrPsiLit_def (m a R θ : ℝ) :
    kerrPsiLit m a R θ = 2 * m * a / kerrSigmaSq a R θ := by rfl

/-- The Kerr rotation function `ω = -(J 0 1) / (J 0 0)`. -/
def kerrOmega (m a R θ : ℝ) : ℝ :=
  -(kerrGram m a R θ 0 1) / kerrGram m a R θ 0 0

theorem kerrOmega_def (m a R θ : ℝ) :
    kerrOmega m a R θ = -(kerrGram m a R θ 0 1) / kerrGram m a R θ 0 0 := by rfl

private lemma kerrOmega_eq {m a R θ : ℝ} (hS : kerrSigmaSq a R θ ≠ 0) :
    kerrOmega m a R θ = -(2 * m * a * R * Real.sin θ ^ 2) / (kerrSigmaSq a R θ - 2 * m * R) := by
  rw [kerrOmega_def, kerrGram_apply_01, kerrGram_apply_00]
  have h1 : 1 - 2 * m * R / kerrSigmaSq a R θ =
      (kerrSigmaSq a R θ - 2 * m * R) / kerrSigmaSq a R θ := by
    field_simp [hS]
  rw [h1, ← neg_div, div_div_div_cancel_right₀ hS]

/-- The `R`-derivative of the repaired Kerr twist potential `kerrPsi`. -/
theorem hasDerivAt_kerrPsi_R {m a R θ : ℝ} (hS : kerrSigmaSq a R θ ≠ 0) :
    HasDerivAt (fun R' ↦ kerrPsi m a R' θ)
      (-(4 * m * a * R * Real.cos θ) / kerrSigmaSq a R θ ^ 2) R := by
  have hden : HasDerivAt (fun R' ↦ kerrSigmaSq a R' θ) (2 * R) R := by
    simp only [kerrSigmaSq_def]
    simpa [pow_one] using (hasDerivAt_pow 2 R).sub_const (a ^ 2 * Real.cos θ ^ 2)
  have hq := (hasDerivAt_const R (2 * m * a * Real.cos θ)).fun_div hden hS
  simp only [kerrPsi_def]
  convert hq using 1
  ring

/-- The `θ`-derivative of the repaired Kerr twist potential `kerrPsi`. -/
theorem hasDerivAt_kerrPsi_theta {m a R θ : ℝ} (hS : kerrSigmaSq a R θ ≠ 0) :
    HasDerivAt (fun θ' ↦ kerrPsi m a R θ')
      (-(2 * m * a * Real.sin θ * (R ^ 2 + a ^ 2 * Real.cos θ ^ 2)) /
        kerrSigmaSq a R θ ^ 2) θ := by
  have hnum : HasDerivAt (fun θ' ↦ 2 * m * a * Real.cos θ') (-(2 * m * a * Real.sin θ)) θ := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul (2 * m * a)
  have hcos2 : HasDerivAt (fun θ' ↦ Real.cos θ' ^ 2) (-(2 * Real.cos θ * Real.sin θ)) θ := by
    simpa [pow_one, mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).fun_pow 2
  have hden : HasDerivAt (fun θ' ↦ kerrSigmaSq a R θ')
      (2 * a ^ 2 * Real.cos θ * Real.sin θ) θ := by
    simp only [kerrSigmaSq_def]
    have h1 := (hasDerivAt_const θ (R ^ 2)).fun_sub (hcos2.const_mul (a ^ 2))
    convert h1 using 1
    ring
  have hq := hnum.fun_div hden hS
  simp only [kerrPsi_def]
  convert hq using 1
  rw [kerrSigmaSq_def]
  ring

/-- The `R`-derivative of the Kerr rotation function `kerrOmega`. -/
theorem hasDerivAt_kerrOmega_R {m a R θ : ℝ} (hS : kerrSigmaSq a R θ ≠ 0)
    (hD : kerrSigmaSq a R θ - 2 * m * R ≠ 0) :
    HasDerivAt (fun R' ↦ kerrOmega m a R' θ)
      (2 * m * a * Real.sin θ ^ 2 * (R ^ 2 + a ^ 2 * Real.cos θ ^ 2) /
        (kerrSigmaSq a R θ - 2 * m * R) ^ 2) R := by
  have hcontS : ContinuousAt (fun R' ↦ kerrSigmaSq a R' θ) R := by
    unfold kerrSigmaSq
    fun_prop
  have hev : (fun R' ↦ kerrOmega m a R' θ) =ᶠ[nhds R]
      (fun R' ↦ -(2 * m * a * R' * Real.sin θ ^ 2) / (kerrSigmaSq a R' θ - 2 * m * R')) := by
    filter_upwards [hcontS.eventually_ne hS] with R' hR'
    exact kerrOmega_eq hR'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun R' ↦ -(2 * m * a * R' * Real.sin θ ^ 2))
      (-(2 * m * a * Real.sin θ ^ 2)) R := by
    have h1 := ((hasDerivAt_id' R).const_mul (2 * m * a)).mul_const (Real.sin θ ^ 2)
    simpa [mul_assoc, neg_mul] using h1.fun_neg
  have hden : HasDerivAt (fun R' ↦ kerrSigmaSq a R' θ - 2 * m * R') (2 * R - 2 * m) R := by
    simp only [kerrSigmaSq_def]
    have h1 : HasDerivAt (fun R' : ℝ ↦ R' ^ 2 - a ^ 2 * Real.cos θ ^ 2) (2 * R) R := by
      simpa [pow_one] using (hasDerivAt_pow 2 R).sub_const (a ^ 2 * Real.cos θ ^ 2)
    have h2 : HasDerivAt (fun R' : ℝ ↦ 2 * m * R') (2 * m) R := by
      simpa using (hasDerivAt_id' R).const_mul (2 * m)
    exact h1.fun_sub h2
  have hq := hnum.fun_div hden hD
  convert hq using 1
  rw [kerrSigmaSq_def]
  ring

/-- The `θ`-derivative of the Kerr rotation function `kerrOmega`. -/
theorem hasDerivAt_kerrOmega_theta {m a R θ : ℝ} (hS : kerrSigmaSq a R θ ≠ 0)
    (hD : kerrSigmaSq a R θ - 2 * m * R ≠ 0) :
    HasDerivAt (fun θ' ↦ kerrOmega m a R θ')
      (-(4 * m * a * R * kerrDelta m a R * Real.sin θ * Real.cos θ) /
        (kerrSigmaSq a R θ - 2 * m * R) ^ 2) θ := by
  have hcontS : ContinuousAt (fun θ' ↦ kerrSigmaSq a R θ') θ := by
    unfold kerrSigmaSq
    fun_prop
  have hev : (fun θ' ↦ kerrOmega m a R θ') =ᶠ[nhds θ]
      (fun θ' ↦ -(2 * m * a * R * Real.sin θ' ^ 2) / (kerrSigmaSq a R θ' - 2 * m * R)) := by
    filter_upwards [hcontS.eventually_ne hS] with θ' hθ'
    exact kerrOmega_eq hθ'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsin2 : HasDerivAt (fun θ' ↦ Real.sin θ' ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    simpa [pow_one] using (Real.hasDerivAt_sin θ).fun_pow 2
  have hnum : HasDerivAt (fun θ' ↦ -(2 * m * a * R * Real.sin θ' ^ 2))
      (-(4 * m * a * R * Real.sin θ * Real.cos θ)) θ := by
    have h1 := (hsin2.const_mul (2 * m * a * R)).fun_neg
    convert h1 using 1
    ring
  have hcos2 : HasDerivAt (fun θ' ↦ Real.cos θ' ^ 2) (-(2 * Real.cos θ * Real.sin θ)) θ := by
    simpa [pow_one, mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).fun_pow 2
  have hden : HasDerivAt (fun θ' ↦ kerrSigmaSq a R θ' - 2 * m * R)
      (2 * a ^ 2 * Real.cos θ * Real.sin θ) θ := by
    simp only [kerrSigmaSq_def]
    have h1 := ((hasDerivAt_const θ (R ^ 2)).fun_sub (hcos2.const_mul (a ^ 2))).sub_const
      (2 * m * R)
    convert h1 using 1
    ring
  have hq := hnum.fun_div hden hD
  convert hq using 1
  have htrig : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [kerrSigmaSq_def, kerrDelta_def, htrig]
  ring

/-- The repaired Kerr twist potential `kerrPsi` satisfies the `(R, θ)` twist PDEs
`∂_R ψ = (f² / (Δ sin θ)) ∂_θ ω` and `∂_θ ψ = -(f² / sin θ) ∂_R ω`. -/
theorem kerrPsi_twist_pdes {m a R θ : ℝ} (hS : kerrSigmaSq a R θ ≠ 0)
    (hD : kerrSigmaSq a R θ - 2 * m * R ≠ 0) (hΔ : kerrDelta m a R ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun R' ↦ kerrPsi m a R' θ) R =
      (kerrGram m a R θ 0 0 ^ 2 / (kerrDelta m a R * Real.sin θ)) *
        deriv (fun θ' ↦ kerrOmega m a R θ') θ ∧
    deriv (fun θ' ↦ kerrPsi m a R θ') θ =
      -(kerrGram m a R θ 0 0 ^ 2 / Real.sin θ) *
        deriv (fun R' ↦ kerrOmega m a R' θ) R := by
  have hf : kerrGram m a R θ 0 0 = (kerrSigmaSq a R θ - 2 * m * R) / kerrSigmaSq a R θ := by
    rw [kerrGram_apply_00]
    field_simp [hS]
  rw [(hasDerivAt_kerrPsi_R hS).deriv, (hasDerivAt_kerrPsi_theta hS).deriv,
    (hasDerivAt_kerrOmega_R hS hD).deriv, (hasDerivAt_kerrOmega_theta hS hD).deriv, hf]
  constructor
  · field_simp [hS, hD, hΔ, hsin]
    rw [mul_div_cancel_right₀ _ (fun h ↦ hD (by linarith))]
  · field_simp [hS, hD, hsin]

/-- Erratum 2 (equation (34)): the literal compiled formula `ψ_lit = 2 m a / (R² - a² cos² θ)`
fails the `θ`-twist PDE `∂_θ ψ = -(f² / sin θ) ∂_R ω` at the regular Riemannian point
`(m, a, R, θ) = (1, 1, 3, π / 2)`. -/
theorem erratum_k6_missing_cos :
    kerrDelta 1 1 3 > 0 ∧
    kerrSigmaSq 1 3 (Real.pi / 2) > 0 ∧
    kerrGram 1 1 3 (Real.pi / 2) 0 0 > 0 ∧
    Real.sin (Real.pi / 2) = 1 ∧
    deriv (fun θ' ↦ kerrPsiLit 1 1 3 θ') (Real.pi / 2) ≠
      -(kerrGram 1 1 3 (Real.pi / 2) 0 0 ^ 2 / Real.sin (Real.pi / 2)) *
        deriv (fun R' ↦ kerrOmega 1 1 R' (Real.pi / 2)) 3 := by
  have hS : kerrSigmaSq 1 3 (Real.pi / 2) = 9 := by
    norm_num [kerrSigmaSq_def, Real.cos_pi_div_two]
  have hΔ : kerrDelta 1 1 3 = 2 := by
    norm_num [kerrDelta_def]
  have hD : kerrSigmaSq 1 3 (Real.pi / 2) - 2 * 1 * 3 = 3 := by
    rw [hS]; norm_num
  have hf : kerrGram 1 1 3 (Real.pi / 2) 0 0 = 1 / 3 := by
    rw [kerrGram_apply_00, hS]; norm_num
  have hcos2 : HasDerivAt (fun θ' ↦ Real.cos θ' ^ 2)
      (-(2 * Real.cos (Real.pi / 2) * Real.sin (Real.pi / 2))) (Real.pi / 2) := by
    simpa [pow_one, mul_neg, neg_mul] using (Real.hasDerivAt_cos (Real.pi / 2)).fun_pow 2
  have hden : HasDerivAt (fun θ' ↦ kerrSigmaSq 1 3 θ') 0 (Real.pi / 2) := by
    simp only [kerrSigmaSq_def]
    have h1 := (hasDerivAt_const (Real.pi / 2) ((3 : ℝ) ^ 2)).fun_sub (hcos2.const_mul (1 ^ 2))
    convert h1 using 1
    simp [Real.cos_pi_div_two]
  have hlit : HasDerivAt (fun θ' ↦ kerrPsiLit 1 1 3 θ') 0 (Real.pi / 2) := by
    simp only [kerrPsiLit_def]
    have hq := (hasDerivAt_const (Real.pi / 2) (2 * (1 : ℝ) * 1)).fun_div hden
      (by rw [hS]; norm_num)
    convert hq using 1
    ring
  have hωR := hasDerivAt_kerrOmega_R (m := 1) (a := 1) (R := 3) (θ := Real.pi / 2)
    (by rw [hS]; norm_num) (by rw [hD]; norm_num)
  refine ⟨by linarith, by linarith, by linarith, Real.sin_pi_div_two, ?_⟩
  rw [hlit.deriv, hωR.deriv, hf, Real.sin_pi_div_two, Real.cos_pi_div_two, hD]
  norm_num

/-- Top-rod patching matrix `P_+(z)` for Riemannian Kerr (equation (35)). -/
def kerrPPlus (m a z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - (m ^ 2 + a ^ 2))⁻¹ •
    !![(z + m) ^ 2 - a ^ 2, -(2 * m * a);
       -(2 * m * a), -((z - m) ^ 2) + a ^ 2]

theorem kerrPPlus_def (m a z : ℝ) :
    kerrPPlus m a z =
      (z ^ 2 - (m ^ 2 + a ^ 2))⁻¹ •
        !![(z + m) ^ 2 - a ^ 2, -(2 * m * a);
           -(2 * m * a), -((z - m) ^ 2) + a ^ 2] := by rfl

/-- Bottom-rod patching matrix `P_-(z)` for Riemannian Kerr (equation (36)). -/
def kerrPMinus (m a z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - (m ^ 2 + a ^ 2))⁻¹ •
    !![(z - m) ^ 2 - a ^ 2, -(2 * m * a);
       -(2 * m * a), -((z + m) ^ 2) + a ^ 2]

theorem kerrPMinus_def (m a z : ℝ) :
    kerrPMinus m a z =
      (z ^ 2 - (m ^ 2 + a ^ 2))⁻¹ •
        !![(z - m) ^ 2 - a ^ 2, -(2 * m * a);
           -(2 * m * a), -((z + m) ^ 2) + a ^ 2] := by rfl

/-- The discrete isometry `z ↦ -z` sends `kerrPPlus` to `kerrPMinus` (Section 4.2). -/
theorem kerrPMinus_eq_kerrPPlus_neg (m a z : ℝ) :
    kerrPMinus m a z = kerrPPlus m a (-z) := by
  rw [kerrPMinus_def, kerrPPlus_def]
  congr 1
  · ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Top-rod patching matrix `P_+(z)` for Lorentzian Kerr (equation (37)). -/
def lorentzianKerrPPlus (m a z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - (m ^ 2 - a ^ 2))⁻¹ •
    !![(z + m) ^ 2 + a ^ 2, 2 * m * a;
       2 * m * a, (z - m) ^ 2 + a ^ 2]

theorem lorentzianKerrPPlus_def (m a z : ℝ) :
    lorentzianKerrPPlus m a z =
      (z ^ 2 - (m ^ 2 - a ^ 2))⁻¹ •
        !![(z + m) ^ 2 + a ^ 2, 2 * m * a;
           2 * m * a, (z - m) ^ 2 + a ^ 2] := by rfl

/-- Evaluating `riemannianErnst` on the upper axis `θ = 0`, `R = z + m` reproduces `kerrPPlus`
(equation (35)). -/
theorem kerrPPlus_eq_riemannianErnst {m a z : ℝ} (hS : (z + m) ^ 2 - a ^ 2 ≠ 0)
    (hD : z ^ 2 - (m ^ 2 + a ^ 2) ≠ 0) :
    kerrPPlus m a z =
      riemannianErnst (kerrGram m a (z + m) 0 0 0) (kerrPsi m a (z + m) 0) := by
  have hS' : kerrSigmaSq a (z + m) 0 = (z + m) ^ 2 - a ^ 2 := by
    simp [kerrSigmaSq_def]
  have hf : kerrGram m a (z + m) 0 0 0 = (z ^ 2 - (m ^ 2 + a ^ 2)) / ((z + m) ^ 2 - a ^ 2) := by
    rw [kerrGram_apply_00, hS']
    field_simp [hS]
    ring
  have hψ : kerrPsi m a (z + m) 0 = 2 * m * a / ((z + m) ^ 2 - a ^ 2) := by
    simp [kerrPsi_def, hS']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrPPlus_def, hf, hψ]
  · field_simp [hS, hD]
  · field_simp [hS, hD]
  · field_simp [hS, hD]
  · field_simp [hS, hD]; ring

/-- Determinant of `kerrPPlus`: `det P_+ = -1` away from the nodes `z² = m² + a²`. -/
theorem det_kerrPPlus {m a z : ℝ} (hD : z ^ 2 - (m ^ 2 + a ^ 2) ≠ 0) :
    (kerrPPlus m a z).det = -1 := by
  rw [kerrPPlus_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  field_simp [hD]
  ring

/-- Determinant of `kerrPMinus`: `det P_- = -1` away from the nodes `z² = m² + a²`. -/
theorem det_kerrPMinus {m a z : ℝ} (hD : z ^ 2 - (m ^ 2 + a ^ 2) ≠ 0) :
    (kerrPMinus m a z).det = -1 := by
  rw [kerrPMinus_eq_kerrPPlus_neg]
  exact det_kerrPPlus (by simpa using hD)

/-- Determinant of `lorentzianKerrPPlus`: `det P_+ = 1` away from `z² = m² - a²`. -/
theorem det_lorentzianKerrPPlus {m a z : ℝ} (hD : z ^ 2 - (m ^ 2 - a ^ 2) ≠ 0) :
    (lorentzianKerrPPlus m a z).det = 1 := by
  rw [lorentzianKerrPPlus_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  field_simp [hD]
  ring

/-- Unimodular congruence preparing `kerrPPlus` for node passing at `z = σ = √(m² + a²)`
(Section 4.2): entry `(0, 0)` has a simple pole at `z = σ`, `(0, 1)` is regular at `z = σ`,
and `(1, 1)` has a simple zero at `z = σ`. -/
theorem patchConj_unitLower_kerrPPlus {m a σ z : ℝ} (hσ : σ ^ 2 = m ^ 2 + a ^ 2)
    (hmσ : m + σ ≠ 0) (hzp : z + σ ≠ 0) (hzm : z - σ ≠ 0) :
    patchConj (unitLower (a / (m + σ))) (kerrPPlus m a z) =
      !![((z + m) ^ 2 - a ^ 2) / ((z + σ) * (z - σ)),
         a * (z + 2 * m + σ) / ((m + σ) * (z + σ));
         a * (z + 2 * m + σ) / ((m + σ) * (z + σ)),
         -(2 * m * (z - σ)) / ((m + σ) * (z + σ))] := by
  have hD : z ^ 2 - (m ^ 2 + a ^ 2) = (z + σ) * (z - σ) := by
    rw [← hσ]; ring
  have hσ3 : σ ^ 3 = σ * (m ^ 2 + a ^ 2) := by rw [pow_succ, hσ]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [patchConj_def, unitLower_def, kerrPPlus_def, Matrix.mul_apply, Fin.sum_univ_two, hD]
  · field_simp [hzp, hzm]
  · field_simp [hmσ, hzp, hzm]
    ring_nf; simp only [hσ]; ring
  · field_simp [hmσ, hzp, hzm]
    ring_nf; simp only [hσ]; ring
  · field_simp [hmσ, hzp, hzm]
    ring_nf; simp only [hσ, hσ3]; ring

/-! ### Section 4.3: Taub-NUT, Self-Dual Taub-NUT, Taub-Bolt, and Hermiticity -/

/-- The Riemannian Taub-NUT metric function `U(R) = (R² - 2 m R + N²) / (R² - N²)`. -/
def taubNutU (m N R : ℝ) : ℝ :=
  (R ^ 2 - 2 * m * R + N ^ 2) / (R ^ 2 - N ^ 2)

theorem taubNutU_def (m N R : ℝ) :
    taubNutU m N R = (R ^ 2 - 2 * m * R + N ^ 2) / (R ^ 2 - N ^ 2) := by rfl

/-- The Riemannian Taub-NUT `2 × 2` Gram (Yang) matrix `J` (equation (40)). -/
def taubNutGram (m N R θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![taubNutU m N R, 2 * N * taubNutU m N R * Real.cos θ;
     2 * N * taubNutU m N R * Real.cos θ,
     4 * N ^ 2 * taubNutU m N R * Real.cos θ ^ 2 + (R ^ 2 - N ^ 2) * Real.sin θ ^ 2]

theorem taubNutGram_def (m N R θ : ℝ) :
    taubNutGram m N R θ =
      !![taubNutU m N R, 2 * N * taubNutU m N R * Real.cos θ;
         2 * N * taubNutU m N R * Real.cos θ,
         4 * N ^ 2 * taubNutU m N R * Real.cos θ ^ 2 + (R ^ 2 - N ^ 2) * Real.sin θ ^ 2] := by
  rfl

/-- Determinant of `taubNutGram`: `det J = (R² - 2 m R + N²) sin² θ` (equation (41)). -/
theorem det_taubNutGram {N R : ℝ} (hRN : R ^ 2 - N ^ 2 ≠ 0) (m θ : ℝ) :
    (taubNutGram m N R θ).det = (R ^ 2 - 2 * m * R + N ^ 2) * Real.sin θ ^ 2 := by
  rw [taubNutGram_def, Matrix.det_fin_two_of, taubNutU_def]
  field_simp [hRN]
  ring

/-- Rod kernel on `θ = 0`: `∂_φ - 2 N ∂_χ` lies in the kernel of `taubNutGram`. -/
theorem taubNutGram_mulVec_axis_zero (m N R : ℝ) :
    taubNutGram m N R 0 *ᵥ ![-(2 * N), 1] = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, taubNutGram_def] <;> ring

/-- Rod kernel on `R = R₊` (`R₊² - 2 m R₊ + N² = 0`): `∂_χ` lies in the kernel of `taubNutGram`. -/
theorem taubNutGram_mulVec_bolt {m N R θ : ℝ} (hR : R ^ 2 - 2 * m * R + N ^ 2 = 0) :
    taubNutGram m N R θ *ᵥ ![1, 0] = 0 := by
  have hU : taubNutU m N R = 0 := by
    rw [taubNutU_def, hR, zero_div]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, taubNutGram_def, hU]

/-- Rod kernel on `θ = π`: `∂_φ + 2 N ∂_χ` lies in the kernel of `taubNutGram`. -/
theorem taubNutGram_mulVec_axis_pi (m N R : ℝ) :
    taubNutGram m N R Real.pi *ᵥ ![2 * N, 1] = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, taubNutGram_def] <;> ring

/-- The Taub-NUT twist potential `ψ(R) = N (R - R₊)² / (R₊ (R² - N²))` with `R₊ = m + σ`
(equation (43)). -/
def taubNutPsi (m N σ R : ℝ) : ℝ :=
  N * (R - (m + σ)) ^ 2 / ((m + σ) * (R ^ 2 - N ^ 2))

theorem taubNutPsi_def (m N σ R : ℝ) :
    taubNutPsi m N σ R = N * (R - (m + σ)) ^ 2 / ((m + σ) * (R ^ 2 - N ^ 2)) := by rfl

/-- Normalization of `taubNutPsi`: `ψ(R₊) = 0`. -/
@[simp]
theorem taubNutPsi_at_bolt (m N σ : ℝ) :
    taubNutPsi m N σ (m + σ) = 0 := by
  simp [taubNutPsi_def]

/-- Radial derivative of `taubNutPsi`: `dψ/dR = 2 N (R² - 2 m R + N²) / (R² - N²)²`. -/
theorem hasDerivAt_taubNutPsi {m N σ R : ℝ} (hσ : σ ^ 2 = m ^ 2 - N ^ 2)
    (hmσ : m + σ ≠ 0) (hRN : R ^ 2 - N ^ 2 ≠ 0) :
    HasDerivAt (taubNutPsi m N σ)
      (2 * N * (R ^ 2 - 2 * m * R + N ^ 2) / (R ^ 2 - N ^ 2) ^ 2) R := by
  have hnum : HasDerivAt (fun R' ↦ N * (R' - (m + σ)) ^ 2) (2 * N * (R - (m + σ))) R := by
    have h1 := ((hasDerivAt_id' R).sub_const (m + σ)).fun_pow 2
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using h1.const_mul N
  have hden : HasDerivAt (fun R' ↦ (m + σ) * (R' ^ 2 - N ^ 2)) (2 * (m + σ) * R) R := by
    have h1 : HasDerivAt (fun R' : ℝ ↦ R' ^ 2 - N ^ 2) (2 * R) R := by
      simpa [pow_one] using (hasDerivAt_pow 2 R).sub_const (N ^ 2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1.const_mul (m + σ)
  have hq := hnum.fun_div hden (mul_ne_zero hmσ hRN)
  have heq : taubNutPsi m N σ =
      fun R' : ℝ ↦ N * (R' - (m + σ)) ^ 2 / ((m + σ) * (R' ^ 2 - N ^ 2)) :=
    funext (taubNutPsi_def m N σ)
  rw [heq]
  convert hq using 1
  field_simp [hmσ, hRN]
  ring_nf
  rw [hσ]
  ring

/-- Top-rod patching matrix `P_+(z)` for Riemannian Taub-NUT (equation (44)). -/
def taubNutPPlus (m N σ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![((z + m) ^ 2 - N ^ 2) / ((z - σ) * (z + σ)),
     -(N * (z - σ) / ((m + σ) * (z + σ)));
     -(N * (z - σ) / ((m + σ) * (z + σ))),
     -(2 * σ * (z - σ) / ((m + σ) * (z + σ)))]

theorem taubNutPPlus_def (m N σ z : ℝ) :
    taubNutPPlus m N σ z =
      !![((z + m) ^ 2 - N ^ 2) / ((z - σ) * (z + σ)),
         -(N * (z - σ) / ((m + σ) * (z + σ)));
         -(N * (z - σ) / ((m + σ) * (z + σ))),
         -(2 * σ * (z - σ) / ((m + σ) * (z + σ)))] := by rfl

/-- Normalized ALF patching matrix `P̃_+(z)` for Riemannian Taub-NUT (equation (45)). -/
def taubNutPTildePlus (m N z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - (m ^ 2 - N ^ 2))⁻¹ •
    !![(z + m) ^ 2 - N ^ 2, 2 * N * z;
       2 * N * z, -((z - m) ^ 2) + N ^ 2]

theorem taubNutPTildePlus_def (m N z : ℝ) :
    taubNutPTildePlus m N z =
      (z ^ 2 - (m ^ 2 - N ^ 2))⁻¹ •
        !![(z + m) ^ 2 - N ^ 2, 2 * N * z;
           2 * N * z, -((z - m) ^ 2) + N ^ 2] := by rfl

/-- Top-rod patching matrix `P_+(z)` for Lorentzian Taub-NUT (equation (46)). -/
def lorentzianTaubNutPPlus (m ℓ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - (m ^ 2 + ℓ ^ 2))⁻¹ •
    !![(z + m) ^ 2 + ℓ ^ 2, 2 * ℓ * z;
       2 * ℓ * z, (z - m) ^ 2 + ℓ ^ 2]

theorem lorentzianTaubNutPPlus_def (m ℓ z : ℝ) :
    lorentzianTaubNutPPlus m ℓ z =
      (z ^ 2 - (m ^ 2 + ℓ ^ 2))⁻¹ •
        !![(z + m) ^ 2 + ℓ ^ 2, 2 * ℓ * z;
           2 * ℓ * z, (z - m) ^ 2 + ℓ ^ 2] := by rfl

/-- Evaluating `riemannianErnst` at `R = z + m` reproduces `taubNutPPlus` (equation (44)). -/
theorem taubNutPPlus_eq_riemannianErnst {m N σ z : ℝ} (hσ : σ ^ 2 = m ^ 2 - N ^ 2)
    (hmσ : m + σ ≠ 0) (hRN : (z + m) ^ 2 - N ^ 2 ≠ 0) (hzm : z - σ ≠ 0) (hzp : z + σ ≠ 0) :
    taubNutPPlus m N σ z =
      riemannianErnst (taubNutU m N (z + m)) (taubNutPsi m N σ (z + m)) := by
  have hN2 : N ^ 2 = m ^ 2 - σ ^ 2 := by linarith
  have hU : taubNutU m N (z + m) = (z - σ) * (z + σ) / ((z + m) ^ 2 - N ^ 2) := by
    rw [taubNutU_def]
    congr 1
    linear_combination hσ
  have hψ : taubNutPsi m N σ (z + m) = N * (z - σ) ^ 2 / ((m + σ) * ((z + m) ^ 2 - N ^ 2)) := by
    rw [taubNutPsi_def]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [taubNutPPlus_def, hU, hψ]
  · field_simp [hmσ, hRN, hzm, hzp]
  · field_simp [hmσ, hRN, hzm, hzp]
  · field_simp [hmσ, hRN, hzm, hzp]
    rw [hN2]
    ring

/-- Determinant of `taubNutPPlus`: `det P_+ = -1`. -/
theorem det_taubNutPPlus {m N σ z : ℝ} (hσ : σ ^ 2 = m ^ 2 - N ^ 2)
    (hmσ : m + σ ≠ 0) (hzm : z - σ ≠ 0) (hzp : z + σ ≠ 0) :
    (taubNutPPlus m N σ z).det = -1 := by
  have hN2 : N ^ 2 = m ^ 2 - σ ^ 2 := by linarith
  rw [taubNutPPlus_def, Matrix.det_fin_two_of]
  field_simp [hmσ, hzm, hzp]
  rw [hN2]
  ring

/-- Congruence by `Cᵀ` with `C = unitUpper (N / (m + σ))` transforms `taubNutPPlus` into
`taubNutPTildePlus` (equation (45)). -/
theorem patchConj_taubNutPPlus_eq_tilde {m N σ z : ℝ} (hσ : σ ^ 2 = m ^ 2 - N ^ 2)
    (hmσ : m + σ ≠ 0) (hzm : z - σ ≠ 0) (hzp : z + σ ≠ 0) :
    patchConj (unitUpper (N / (m + σ)))ᵀ (taubNutPPlus m N σ z) =
      taubNutPTildePlus m N z := by
  have hD : z ^ 2 - (m ^ 2 - N ^ 2) = (z - σ) * (z + σ) := by
    rw [← hσ]; ring
  have hN2 : N ^ 2 = m ^ 2 - σ ^ 2 := by linarith
  have hN3 : N ^ 3 = N * (m ^ 2 - σ ^ 2) := by rw [pow_succ, hN2]; ring
  have hN4 : N ^ 4 = (m ^ 2 - σ ^ 2) ^ 2 := by rw [show N ^ 4 = (N ^ 2) ^ 2 by ring, hN2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [patchConj_def, unitUpper_def, taubNutPPlus_def, taubNutPTildePlus_def,
      Matrix.mul_apply, Fin.sum_univ_two, hD]
  · field_simp [hzm, hzp]
  · field_simp [hmσ, hzm, hzp]
    ring_nf; simp only [hN3]; ring
  · field_simp [hmσ, hzm, hzp]
    ring_nf; simp only [hN3]; ring
  · field_simp [hmσ, hzm, hzp]
    ring_nf; simp only [hN2, hN4]; ring

/-- Determinant of `lorentzianTaubNutPPlus`: `det P_+ = 1`. -/
theorem det_lorentzianTaubNutPPlus {m ℓ z : ℝ} (hD : z ^ 2 - (m ^ 2 + ℓ ^ 2) ≠ 0) :
    (lorentzianTaubNutPPlus m ℓ z).det = 1 := by
  rw [lorentzianTaubNutPPlus_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  field_simp [hD]
  ring

/-- Top-rod patching matrix `P_+(z)` for self-dual Taub-NUT (equation (47)). -/
def sdtnPPlus (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + 2 * m / z, -1; -1, 0]

theorem sdtnPPlus_def (m z : ℝ) :
    sdtnPPlus m z = !![1 + 2 * m / z, -1; -1, 0] := by rfl

/-- Bottom-rod patching matrix `P_-(z)` for self-dual Taub-NUT (equation (48)). -/
def sdtnPMinus (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - 2 * m / z, -1; -1, 0]

theorem sdtnPMinus_def (m z : ℝ) :
    sdtnPMinus m z = !![1 - 2 * m / z, -1; -1, 0] := by rfl

/-- Self-dual Taub-NUT specialization `m = N`, `σ = 0` recovers equation (47). -/
theorem taubNutPPlus_sdtn {m z : ℝ} (hm : m ≠ 0) (hz : z ≠ 0) :
    taubNutPPlus m m 0 z = sdtnPPlus m z := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [taubNutPPlus_def, sdtnPPlus_def, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    field_simp [hz]
    ring
  · simp only [taubNutPPlus_def, sdtnPPlus_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hm, hz]
    ring
  · simp only [taubNutPPlus_def, sdtnPPlus_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hm, hz]
    ring
  · simp [taubNutPPlus_def, sdtnPPlus_def]

/-- Repaired Taub-bolt patching matrix `P_+(z)` (fixing the off-diagonal denominator `4` → `2`
in equation (49)). -/
def taubBoltPPlus (σ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z + 3 * σ) * (z + σ / 3) / ((z - σ) * (z + σ)),
     -(z - σ) / (2 * (z + σ));
     -(z - σ) / (2 * (z + σ)),
     -(3 * (z - σ)) / (4 * (z + σ))]

theorem taubBoltPPlus_def (σ z : ℝ) :
    taubBoltPPlus σ z =
      !![(z + 3 * σ) * (z + σ / 3) / ((z - σ) * (z + σ)),
         -(z - σ) / (2 * (z + σ));
         -(z - σ) / (2 * (z + σ)),
         -(3 * (z - σ)) / (4 * (z + σ))] := by rfl

/-- Literal compiled Taub-bolt patching matrix (49) with off-diagonal
`-(z - σ) / (4 (z + σ))`. -/
def taubBoltPPlusLit (σ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z + 3 * σ) * (z + σ / 3) / ((z - σ) * (z + σ)),
     -(z - σ) / (4 * (z + σ));
     -(z - σ) / (4 * (z + σ)),
     -(3 * (z - σ)) / (4 * (z + σ))]

theorem taubBoltPPlusLit_def (σ z : ℝ) :
    taubBoltPPlusLit σ z =
      !![(z + 3 * σ) * (z + σ / 3) / ((z - σ) * (z + σ)),
         -(z - σ) / (4 * (z + σ));
         -(z - σ) / (4 * (z + σ)),
         -(3 * (z - σ)) / (4 * (z + σ))] := by rfl

/-- Specializing `taubNutPPlus` to `m = 5 N / 4`, `σ = 3 N / 4` yields the repaired
`taubBoltPPlus` with `det = -1`. -/
theorem taubNutPPlus_taubBolt {N z : ℝ} (hN : N ≠ 0) :
    taubNutPPlus (5 * N / 4) N (3 * N / 4) z = taubBoltPPlus (3 * N / 4) z := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [taubNutPPlus_def, taubBoltPPlus_def, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    congr 1; ring
  · simp only [taubNutPPlus_def, taubBoltPPlus_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    by_cases hz : z + 3 * N / 4 = 0
    · have h1 : (5 * N / 4 + 3 * N / 4) * (z + 3 * N / 4) = 0 := by rw [hz, mul_zero]
      have h2 : 2 * (z + 3 * N / 4) = 0 := by rw [hz, mul_zero]
      rw [h1, h2, div_zero, div_zero, neg_zero]
    · field_simp [hN, hz]; ring
  · simp only [taubNutPPlus_def, taubBoltPPlus_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    by_cases hz : z + 3 * N / 4 = 0
    · have h1 : (5 * N / 4 + 3 * N / 4) * (z + 3 * N / 4) = 0 := by rw [hz, mul_zero]
      have h2 : 2 * (z + 3 * N / 4) = 0 := by rw [hz, mul_zero]
      rw [h1, h2, div_zero, div_zero, neg_zero]
    · field_simp [hN, hz]; ring
  · simp only [taubNutPPlus_def, taubBoltPPlus_def, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hz : z + 3 * N / 4 = 0
    · have h1 : (5 * N / 4 + 3 * N / 4) * (z + 3 * N / 4) = 0 := by rw [hz, mul_zero]
      have h2 : 4 * (z + 3 * N / 4) = 0 := by rw [hz, mul_zero]
      rw [h1, h2, div_zero, div_zero, neg_zero]
    · field_simp [hN, hz]; ring

/-- Determinant of the repaired Taub-bolt patching matrix: `det P_+ = -1`. -/
theorem det_taubBoltPPlus {σ z : ℝ} (hzm : z - σ ≠ 0) (hzp : z + σ ≠ 0) :
    (taubBoltPPlus σ z).det = -1 := by
  rw [taubBoltPPlus_def, Matrix.det_fin_two_of]
  field_simp [hzm, hzp]
  ring

/-- Erratum 3 (equation (49)): the literal Taub-bolt matrix with off-diagonal
`-(z - σ) / (4 (z + σ))` fails `det P_+ = -1` and disagrees with `taubNutPPlus (5/4) 1 (3/4)`. -/
theorem erratum_tn10_offdiag_factor :
    (taubBoltPPlusLit 1 2).det ≠ -1 ∧
    taubBoltPPlusLit (3 / 4) 2 ≠ taubNutPPlus (5 / 4) 1 (3 / 4) 2 := by
  constructor
  · rw [taubBoltPPlusLit_def, Matrix.det_fin_two_of]
    norm_num
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [taubBoltPPlusLit_def, taubNutPPlus_def] at h01
    norm_num at h01

/-! ### Section 4.3.2: Hermiticity of Taub-NUT -/

/-- Coordinate 1-form `dx_i` on `EuclideanSpace ℝ (Fin 4)`. -/
def coordOneForm4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
    (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) i)

theorem coordOneForm4_def (i : Fin 4) :
    coordOneForm4 i =
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
        (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) i) := by rfl

@[simp]
theorem coordOneForm4_apply (i : Fin 4) (v : Fin 1 → EuclideanSpace ℝ (Fin 4)) :
    coordOneForm4 i v = v 0 i := by rfl

/-- The candidate Kähler 2-form `Ω = dR ∧ dχ + 2 N cos θ dR ∧ dφ + (R² - N²) sin θ dθ ∧ dφ`
on `ℝ⁴` with coordinates `(R, θ, φ, χ) = (x 0, x 1, x 2, x 3)` (Section 4.3.2). -/
def taubNutOmega (N : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  (coordOneForm4 0).wedge (coordOneForm4 3) +
    (2 * N * Real.cos (x 1)) • (coordOneForm4 0).wedge (coordOneForm4 2) +
    ((x 0 ^ 2 - N ^ 2) * Real.sin (x 1)) • (coordOneForm4 1).wedge (coordOneForm4 2)

theorem taubNutOmega_def (N : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    taubNutOmega N x =
      (coordOneForm4 0).wedge (coordOneForm4 3) +
        (2 * N * Real.cos (x 1)) • (coordOneForm4 0).wedge (coordOneForm4 2) +
        ((x 0 ^ 2 - N ^ 2) * Real.sin (x 1)) • (coordOneForm4 1).wedge (coordOneForm4 2) := by
  rfl

private lemma extDeriv_smul_const_twoForm {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : HasFDerivAt f L x) (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    extDeriv (fun y ↦ f y • α) x v =
      L (v 0) * α ![v 1, v 2] - L (v 1) * α ![v 0, v 2] + L (v 2) * α ![v 0, v 1] := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ f y • α) x := hf.differentiableAt.smul_const α
  rw [extDeriv_apply hdiff, Fin.sum_univ_three]
  have h0 : Fin.removeNth 0 v = ![v 1, v 2] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.removeNth 1 v = ![v 0, v 2] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.removeNth 2 v = ![v 0, v 1] := by
    ext i; fin_cases i <;> rfl
  have hfd (w : Fin 2 → EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 4)) :
      fderiv ℝ (fun y ↦ (f y • α) w) x u = L u * α w := by
    have hd : HasFDerivAt (fun y ↦ f y * α w) (α w • L) x := by
      simpa [mul_comm] using hf.const_mul (α w)
    have heq : (fun y ↦ (f y • α) w) = (fun y ↦ f y * α w) := rfl
    rw [heq, hd.fderiv]
    simp [mul_comm]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    neg_sq, one_pow, h0, h1, h2, hfd]
  ring

private lemma projCLM_hasFDerivAt (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i)
      (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) i) x :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt

/-- The conformally rescaled Kähler 2-form `Ω_K = (R - N)⁻² Ω` of Taub-NUT is closed on
`{R ≠ N}` (Section 4.3.2). -/
theorem extDeriv_taubNutOmegaK {N : ℝ} {x : EuclideanSpace ℝ (Fin 4)} (hx : x 0 ≠ N) :
    extDeriv (fun y ↦ (y 0 - N)⁻¹ ^ 2 • taubNutOmega N y) x = 0 := by
  let p0 := PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) (0 : Fin 4)
  let p1 := PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)
  let α03 := (coordOneForm4 0).wedge (coordOneForm4 3)
  let α02 := (coordOneForm4 0).wedge (coordOneForm4 2)
  let α12 := (coordOneForm4 1).wedge (coordOneForm4 2)
  have hsub : x 0 - N ≠ 0 := sub_ne_zero.mpr hx
  have hg1 : HasDerivAt (fun r : ℝ ↦ (r - N)⁻¹ ^ 2) (-(2 * (x 0 - N)⁻¹ ^ 3)) (x 0) := by
    have hinv : HasDerivAt (fun r : ℝ ↦ (r - N)⁻¹) (-1 / (x 0 - N) ^ 2) (x 0) :=
      ((hasDerivAt_id' (x 0)).sub_const N).fun_inv hsub
    have hp := hinv.fun_pow 2
    convert hp using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hsub]
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0 - N)⁻¹ ^ 2)
      (-((2 * (x 0 - N)⁻¹ ^ 3) • p0)) x := by
    simpa [Function.comp_def, neg_smul, p0] using hg1.comp_hasFDerivAt x (projCLM_hasFDerivAt 0 x)
  have hg3 : HasDerivAt (fun r : ℝ ↦ (r + N) / (r - N)) (-(2 * N * (x 0 - N)⁻¹ ^ 2)) (x 0) := by
    have hq := ((hasDerivAt_id' (x 0)).add_const N).fun_div
      ((hasDerivAt_id' (x 0)).sub_const N) hsub
    convert hq using 1
    field_simp [hsub]
    ring
  have hf3a : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0 + N) / (y 0 - N))
      (-((2 * N * (x 0 - N)⁻¹ ^ 2) • p0)) x := by
    simpa [Function.comp_def, neg_smul, p0] using hg3.comp_hasFDerivAt x (projCLM_hasFDerivAt 0 x)
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 2 * N * Real.cos (y 1))
      (-((2 * N * Real.sin (x 1)) • p1)) x := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ 2 * N * Real.cos θ) (-(2 * N * Real.sin (x 1))) (x 1) := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos (x 1)).const_mul (2 * N)
    simpa [Function.comp_def, neg_smul, p1] using h1.comp_hasFDerivAt x (projCLM_hasFDerivAt 1 x)
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (y 1))
      ((Real.cos (x 1)) • p1) x := by
    simpa [Function.comp_def, p1] using
      (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (projCLM_hasFDerivAt 1 x)
  have hf2 := hf1.fun_mul hcos
  have hf3 := hf3a.fun_mul hsin
  have hcont0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 - N) x :=
    ((projCLM_hasFDerivAt 0 x).sub_const N).continuousAt
  have hev : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0 - N)⁻¹ ^ 2 • taubNutOmega N y) =ᶠ[nhds x]
      (fun y ↦ ((y 0 - N)⁻¹ ^ 2 • α03 +
        ((y 0 - N)⁻¹ ^ 2 * (2 * N * Real.cos (y 1))) • α02) +
        ((y 0 + N) / (y 0 - N) * Real.sin (y 1)) • α12) := by
    filter_upwards [hcont0.eventually_ne hsub] with y hy
    simp only [taubNutOmega_def, α03, α02, α12, smul_add, smul_smul]
    congr 2
    field_simp [hy]
    ring
  rw [hev.extDeriv_eq,
    extDeriv_fun_add ((hf1.differentiableAt.smul_const α03).fun_add
      (hf2.differentiableAt.smul_const α02)) (hf3.differentiableAt.smul_const α12),
    extDeriv_fun_add (hf1.differentiableAt.smul_const α03) (hf2.differentiableAt.smul_const α02)]
  ext v
  simp only [ContinuousAlternatingMap.add_apply]
  rw [extDeriv_smul_const_twoForm hf1 α03 v,
    extDeriv_smul_const_twoForm hf2 α02 v,
    extDeriv_smul_const_twoForm hf3 α12 v]
  simp [α03, α02, α12, p0, p1, ContinuousAlternatingMap.wedge_apply_one_one]
  ring

/-- For the opposite orientation (`N ↦ -N`), the conformally rescaled Kähler 2-form
`(R + N)⁻² Ω(-N)` is closed on `{R ≠ -N}` (Section 4.3.2). -/
theorem extDeriv_taubNutOmegaK_opp {N : ℝ} {x : EuclideanSpace ℝ (Fin 4)} (hx : x 0 ≠ -N) :
    extDeriv (fun y ↦ (y 0 + N)⁻¹ ^ 2 • taubNutOmega (-N) y) x = 0 := by
  simpa [sub_neg_eq_add] using extDeriv_taubNutOmegaK (N := -N) hx

/-! ### Section 4.4: Kerr–Taub-Bolt -/

/-- The Kerr–Taub-bolt denominator `X = R² - (a cos θ + N)²`. -/
def ktbX (a N R θ : ℝ) : ℝ :=
  R ^ 2 - (a * Real.cos θ + N) ^ 2

theorem ktbX_def (a N R θ : ℝ) :
    ktbX a N R θ = R ^ 2 - (a * Real.cos θ + N) ^ 2 := by rfl

/-- The Kerr–Taub-bolt radial discriminant `Δ = R² - 2 m R + N² - a²`. -/
def ktbDelta (m a N R : ℝ) : ℝ :=
  R ^ 2 - 2 * m * R + N ^ 2 - a ^ 2

theorem ktbDelta_def (m a N R : ℝ) :
    ktbDelta m a N R = R ^ 2 - 2 * m * R + N ^ 2 - a ^ 2 := by rfl

/-- Repaired radial function `P_R = R² - a² - N⁴ / (N² - a²)` for Kerr–Taub-bolt
(fixing the typo `N² / (N² - a²)` in the source). -/
def ktbPR (a N R : ℝ) : ℝ :=
  R ^ 2 - a ^ 2 - N ^ 4 / (N ^ 2 - a ^ 2)

theorem ktbPR_def (a N R : ℝ) :
    ktbPR a N R = R ^ 2 - a ^ 2 - N ^ 4 / (N ^ 2 - a ^ 2) := by rfl

/-- Literal compiled `P_R = R² - a² - N² / (N² - a²)` from Section 4.4. -/
def ktbPRLit (a N R : ℝ) : ℝ :=
  R ^ 2 - a ^ 2 - N ^ 2 / (N ^ 2 - a ^ 2)

theorem ktbPRLit_def (a N R : ℝ) :
    ktbPRLit a N R = R ^ 2 - a ^ 2 - N ^ 2 / (N ^ 2 - a ^ 2) := by rfl

/-- The angular function `P_θ = -a sin² θ + 2 N cos θ - a N² / (N² - a²)` for Kerr–Taub-bolt. -/
def ktbPTheta (a N θ : ℝ) : ℝ :=
  -a * Real.sin θ ^ 2 + 2 * N * Real.cos θ - a * N ^ 2 / (N ^ 2 - a ^ 2)

theorem ktbPTheta_def (a N θ : ℝ) :
    ktbPTheta a N θ =
      -a * Real.sin θ ^ 2 + 2 * N * Real.cos θ - a * N ^ 2 / (N ^ 2 - a ^ 2) := by rfl

/-- Fundamental algebraic identity `P_R - a P_θ = X` for the repaired Kerr–Taub-bolt `P_R`. -/
theorem ktbPR_sub_mul_ktbPTheta {a N : ℝ} (hNa : N ^ 2 - a ^ 2 ≠ 0) (R θ : ℝ) :
    ktbPR a N R - a * ktbPTheta a N θ = ktbX a N R θ := by
  have htrig : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [ktbPR_def, ktbPTheta_def, ktbX_def, htrig]
  field_simp [hNa]
  ring

/-- The `2 × 2` Gram matrix for Kerr–Taub-bolt (using the repaired `ktbPR`). -/
def ktbGram (m a N R θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(ktbDelta m a N R + a ^ 2 * Real.sin θ ^ 2) / ktbX a N R θ,
     (ktbDelta m a N R * ktbPTheta a N θ + a * ktbPR a N R * Real.sin θ ^ 2) / ktbX a N R θ;
     (ktbDelta m a N R * ktbPTheta a N θ + a * ktbPR a N R * Real.sin θ ^ 2) / ktbX a N R θ,
     (ktbDelta m a N R * ktbPTheta a N θ ^ 2 + ktbPR a N R ^ 2 * Real.sin θ ^ 2) /
       ktbX a N R θ]

theorem ktbGram_def (m a N R θ : ℝ) :
    ktbGram m a N R θ =
      !![(ktbDelta m a N R + a ^ 2 * Real.sin θ ^ 2) / ktbX a N R θ,
         (ktbDelta m a N R * ktbPTheta a N θ + a * ktbPR a N R * Real.sin θ ^ 2) / ktbX a N R θ;
         (ktbDelta m a N R * ktbPTheta a N θ + a * ktbPR a N R * Real.sin θ ^ 2) / ktbX a N R θ,
         (ktbDelta m a N R * ktbPTheta a N θ ^ 2 + ktbPR a N R ^ 2 * Real.sin θ ^ 2) /
           ktbX a N R θ] := by rfl

/-- The `2 × 2` Gram matrix formed with the literal compiled `ktbPRLit`. -/
def ktbGramLit (m a N R θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(ktbDelta m a N R + a ^ 2 * Real.sin θ ^ 2) / ktbX a N R θ,
     (ktbDelta m a N R * ktbPTheta a N θ + a * ktbPRLit a N R * Real.sin θ ^ 2) / ktbX a N R θ;
     (ktbDelta m a N R * ktbPTheta a N θ + a * ktbPRLit a N R * Real.sin θ ^ 2) / ktbX a N R θ,
     (ktbDelta m a N R * ktbPTheta a N θ ^ 2 + ktbPRLit a N R ^ 2 * Real.sin θ ^ 2) /
       ktbX a N R θ]

theorem ktbGramLit_def (m a N R θ : ℝ) :
    ktbGramLit m a N R θ =
      !![(ktbDelta m a N R + a ^ 2 * Real.sin θ ^ 2) / ktbX a N R θ,
         (ktbDelta m a N R * ktbPTheta a N θ + a * ktbPRLit a N R * Real.sin θ ^ 2) /
           ktbX a N R θ;
         (ktbDelta m a N R * ktbPTheta a N θ + a * ktbPRLit a N R * Real.sin θ ^ 2) /
           ktbX a N R θ,
         (ktbDelta m a N R * ktbPTheta a N θ ^ 2 + ktbPRLit a N R ^ 2 * Real.sin θ ^ 2) /
           ktbX a N R θ] := by rfl

/-- Determinant of `ktbGram`: `det J = Δ sin² θ`. -/
theorem det_ktbGram {a N R θ : ℝ} (hNa : N ^ 2 - a ^ 2 ≠ 0) (hX : ktbX a N R θ ≠ 0) (m : ℝ) :
    (ktbGram m a N R θ).det = ktbDelta m a N R * Real.sin θ ^ 2 := by
  have hid := ktbPR_sub_mul_ktbPTheta hNa R θ
  rw [ktbGram_def, Matrix.det_fin_two_of]
  have h1 :
      (ktbDelta m a N R + a ^ 2 * Real.sin θ ^ 2) / ktbX a N R θ *
          ((ktbDelta m a N R * ktbPTheta a N θ ^ 2 + ktbPR a N R ^ 2 * Real.sin θ ^ 2) /
            ktbX a N R θ) -
        ((ktbDelta m a N R * ktbPTheta a N θ + a * ktbPR a N R * Real.sin θ ^ 2) /
          ktbX a N R θ) *
          ((ktbDelta m a N R * ktbPTheta a N θ + a * ktbPR a N R * Real.sin θ ^ 2) /
            ktbX a N R θ) =
      ktbDelta m a N R * Real.sin θ ^ 2 *
        (ktbPR a N R - a * ktbPTheta a N θ) ^ 2 / ktbX a N R θ ^ 2 := by
    field_simp [hX]
    ring
  rw [h1, hid]
  field_simp [hX]

/-- Erratum 4 (Section 4.4): the literal formula `P_R = R² - a² - N² / (N² - a²)` fails both
`P_R - a P_θ = X` and `det J = Δ sin² θ` at the regular Riemannian point
`(m, a, N, R, θ) = (2, 1, 2, 5, π / 2)` (and also at `(3, 1, 2, 5, π / 2)`). -/
theorem erratum_ktb_PR_power :
    ktbDelta 2 1 2 5 > 0 ∧
    ktbX 1 2 5 (Real.pi / 2) > 0 ∧
    ktbPRLit 1 2 5 - 1 * ktbPTheta 1 2 (Real.pi / 2) ≠ ktbX 1 2 5 (Real.pi / 2) ∧
    (ktbGramLit 2 1 2 5 (Real.pi / 2)).det ≠
      ktbDelta 2 1 2 5 * Real.sin (Real.pi / 2) ^ 2 := by
  refine ⟨by norm_num [ktbDelta_def], ?_, ?_, ?_⟩
  · simp [ktbX_def, Real.cos_pi_div_two]; norm_num
  · simp [ktbPRLit_def, ktbPTheta_def, ktbX_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · rw [ktbGramLit_def, Matrix.det_fin_two_of]
    simp [ktbDelta_def, ktbPRLit_def, ktbPTheta_def, ktbX_def, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    norm_num

/-- Twist potential `ψ = 2 (N R - m (a cos θ + N)) / X` for Kerr–Taub-bolt (Section 4.4). -/
def ktbPsi (m a N R θ : ℝ) : ℝ :=
  2 * (N * R - m * (a * Real.cos θ + N)) / ktbX a N R θ

theorem ktbPsi_def (m a N R θ : ℝ) :
    ktbPsi m a N R θ = 2 * (N * R - m * (a * Real.cos θ + N)) / ktbX a N R θ := by rfl

/-- Top-rod patching matrix `P_+(z)` for Kerr–Taub-bolt (equation (50)). -/
def ktbPPlus (m a N z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - (m ^ 2 + a ^ 2 - N ^ 2))⁻¹ •
    !![z ^ 2 + 2 * m * z + m ^ 2 - (a + N) ^ 2, 2 * (N * z - a * m);
       2 * (N * z - a * m), -(z ^ 2) + 2 * m * z - m ^ 2 + (a - N) ^ 2]

theorem ktbPPlus_def (m a N z : ℝ) :
    ktbPPlus m a N z =
      (z ^ 2 - (m ^ 2 + a ^ 2 - N ^ 2))⁻¹ •
        !![z ^ 2 + 2 * m * z + m ^ 2 - (a + N) ^ 2, 2 * (N * z - a * m);
           2 * (N * z - a * m), -(z ^ 2) + 2 * m * z - m ^ 2 + (a - N) ^ 2] := by rfl

/-- Determinant of `ktbPPlus`: `det P_+ = -1` away from `z² = m² + a² - N²`. -/
theorem det_ktbPPlus {m a N z : ℝ} (hD : z ^ 2 - (m ^ 2 + a ^ 2 - N ^ 2) ≠ 0) :
    (ktbPPlus m a N z).det = -1 := by
  rw [ktbPPlus_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  field_simp [hD]
  ring

/-- Evaluating `riemannianErnst` on the upper axis `θ = 0`, `R = z + m` with `-ktbPsi` yields
`ktbPPlus` (equation (50)). -/
theorem ktbPPlus_eq_riemannianErnst_neg {m a N z : ℝ}
    (hX : (z + m) ^ 2 - (a + N) ^ 2 ≠ 0) (hD : z ^ 2 - (m ^ 2 + a ^ 2 - N ^ 2) ≠ 0) :
    ktbPPlus m a N z =
      riemannianErnst (ktbGram m a N (z + m) 0 0 0) (-(ktbPsi m a N (z + m) 0)) := by
  have hX' : ktbX a N (z + m) 0 = (z + m) ^ 2 - (a + N) ^ 2 := by
    simp [ktbX_def]
  have hf : ktbGram m a N (z + m) 0 0 0 =
      (z ^ 2 - (m ^ 2 + a ^ 2 - N ^ 2)) / ((z + m) ^ 2 - (a + N) ^ 2) := by
    simp only [ktbGram_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Real.sin_zero, zero_pow two_ne_zero, mul_zero, add_zero, hX', ktbDelta_def]
    ring
  have hψ : ktbPsi m a N (z + m) 0 = 2 * (N * z - a * m) / ((z + m) ^ 2 - (a + N) ^ 2) := by
    simp only [ktbPsi_def, Real.cos_zero, mul_one, hX']
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ktbPPlus_def, hf, hψ] <;>
    field_simp [hX, hD] <;>
    ring

/-- Equivalently, `riemannianErnst` with `+ktbPsi` equals `patchConj !![1, 0; 0, -1] (ktbPPlus)`. -/
theorem riemannianErnst_ktb_eq_patchConj {m a N z : ℝ}
    (hX : (z + m) ^ 2 - (a + N) ^ 2 ≠ 0) (hD : z ^ 2 - (m ^ 2 + a ^ 2 - N ^ 2) ≠ 0) :
    riemannianErnst (ktbGram m a N (z + m) 0 0 0) (ktbPsi m a N (z + m) 0) =
      patchConj !![1, 0; 0, -1] (ktbPPlus m a N z) := by
  rw [ktbPPlus_eq_riemannianErnst_neg hX hD]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [patchConj_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The general two-node ansatz (51) with free parameters `(A, B, σ)`. -/
def ktbAnsatz (m a N A B σ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - σ ^ 2)⁻¹ •
    !![z ^ 2 + 2 * m * z + A, 2 * (N * z - a * m);
       2 * (N * z - a * m), -(z ^ 2) + 2 * m * z - m ^ 2 + B]

theorem ktbAnsatz_def (m a N A B σ z : ℝ) :
    ktbAnsatz m a N A B σ z =
      (z ^ 2 - σ ^ 2)⁻¹ •
        !![z ^ 2 + 2 * m * z + A, 2 * (N * z - a * m);
           2 * (N * z - a * m), -(z ^ 2) + 2 * m * z - m ^ 2 + B] := by rfl

/-- Uniqueness of the two-node ansatz (51): imposing `det (ktbAnsatz m a N A B σ z) = -1`
for all `z` with `z² ≠ σ²` (with `m ≠ 0` and `m² ≠ N²`) uniquely determines `A`, `B`, and `σ²`. -/
theorem ktbAnsatz_unique {m a N A B σ : ℝ} (hm : m ≠ 0) (hmN : m ^ 2 ≠ N ^ 2)
    (hdet : ∀ z : ℝ, z ^ 2 ≠ σ ^ 2 → (ktbAnsatz m a N A B σ z).det = -1) :
    A = m ^ 2 - (a + N) ^ 2 ∧ B = (a - N) ^ 2 ∧ σ ^ 2 = m ^ 2 + a ^ 2 - N ^ 2 := by
  have hpoly : ∀ z : ℝ, z ^ 2 ≠ σ ^ 2 →
      (3 * m ^ 2 + B - A - 4 * N ^ 2 - 2 * σ ^ 2) * z ^ 2 +
        2 * m * (A + B - m ^ 2 + 4 * a * N) * z +
        (A * (-m ^ 2 + B) - 4 * a ^ 2 * m ^ 2 + σ ^ 4) = 0 := by
    intro z hz
    have hd := hdet z hz
    rw [ktbAnsatz_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of] at hd
    have hD : z ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hz
    have hmul : ((z ^ 2 + 2 * m * z + A) * (-(z ^ 2) + 2 * m * z - m ^ 2 + B) -
        2 * (N * z - a * m) * (2 * (N * z - a * m))) = -((z ^ 2 - σ ^ 2) ^ 2) := by
      have h1 := congrArg (· * (z ^ 2 - σ ^ 2) ^ 2) hd
      field_simp [hD] at h1
      linarith
    linarith
  let z0 : ℝ := |σ| + 1
  have hz0 : z0 ^ 2 ≠ σ ^ 2 := by
    have h1 : |σ| < z0 := by dsimp [z0]; linarith
    have h2 : σ ^ 2 < z0 ^ 2 := by nlinarith [abs_nonneg σ, sq_abs σ]
    exact ne_of_gt h2
  have hz1 : (z0 + 1) ^ 2 ≠ σ ^ 2 := by
    have h1 : |σ| < z0 + 1 := by dsimp [z0]; linarith
    have h2 : σ ^ 2 < (z0 + 1) ^ 2 := by nlinarith [abs_nonneg σ, sq_abs σ]
    exact ne_of_gt h2
  have hz2 : (z0 + 2) ^ 2 ≠ σ ^ 2 := by
    have h1 : |σ| < z0 + 2 := by dsimp [z0]; linarith
    have h2 : σ ^ 2 < (z0 + 2) ^ 2 := by nlinarith [abs_nonneg σ, sq_abs σ]
    exact ne_of_gt h2
  have e0 := hpoly z0 hz0
  have e1 := hpoly (z0 + 1) hz1
  have e2 := hpoly (z0 + 2) hz2
  have hc2 : 3 * m ^ 2 + B - A - 4 * N ^ 2 - 2 * σ ^ 2 = 0 := by linarith
  have hc1 : 2 * m * (A + B - m ^ 2 + 4 * a * N) = 0 := by nlinarith
  have hc0 : A * (-m ^ 2 + B) - 4 * a ^ 2 * m ^ 2 + σ ^ 4 = 0 := by nlinarith
  have hAB : A + B = m ^ 2 - 4 * a * N := by
    have h1 : A + B - m ^ 2 + 4 * a * N = 0 := by
      rcases mul_eq_zero.mp hc1 with h2m | h
      · exact absurd h2m (mul_ne_zero two_ne_zero hm)
      · exact h
    linarith
  have hB : B = σ ^ 2 + 2 * N ^ 2 - m ^ 2 - 2 * a * N := by linarith
  have hA : A = 2 * m ^ 2 - σ ^ 2 - 2 * N ^ 2 - 2 * a * N := by linarith
  have hfac : 4 * (N ^ 2 - m ^ 2) * (a ^ 2 - σ ^ 2 - N ^ 2 + m ^ 2) = 0 := by
    rw [hA, hB] at hc0
    linarith
  have hσ : σ ^ 2 = m ^ 2 + a ^ 2 - N ^ 2 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso
      apply hmN
      linarith
    · linarith
  refine ⟨?_, ?_, hσ⟩ <;> linarith

end

end

end Papers.arxiv_2411_02096
