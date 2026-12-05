module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "Lorentzian
   anti-de Sitter plane", arXiv:2407.07172v1, https://arxiv.org/abs/2407.07172v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2407_07172.Extremals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# General Normal Extremals in Case `D > 1`

Formalization of the general Case `D > 1` solution of the normal Hamiltonian system with arbitrary
initial conditions and integration constants `(C₀, E₀)` and sign `ε ∈ {1, -1}` from Sections 1.6
and 2.6 of A. Z. Ali and Yu. L. Sachkov, *"Lorentzian anti-de Sitter plane"*
(`arXiv:2407.07172v1`, Russian original).

## Main declarations

* `Papers.arxiv_2407_07172.generalNormalTheta`, `generalNormalPsi`, `generalNormalPhi`,
  `generalNormalCurve`, `generalNormalControl`, `generalNormalCostate`
* `Papers.arxiv_2407_07172.generalNormalPhi_eq_arctan_tan`
* `Papers.arxiv_2407_07172.isPMPExtremalOn_generalNormalCurve`,
  `Papers.arxiv_2407_07172.isAdmissibleControlOn_generalNormalCurve`
* `Papers.arxiv_2407_07172.normal_extremal_case_D_gt_one`

## Source correspondence

* `variantAli.tex`:
  - §§1.6, 2.6 (`L238–242`, `L1111–1163`): general Case `D > 1` normal extremal family
    `θ(t) = arsinh (±√(D² - 1) sin(t + C₀))`,
    `ψ(t) = arsinh (±√(D² - 1) cos(t + C₀) / √(1 + (D² - 1) sin²(t + C₀)))`,
    `φ(t) = arctan (D tan(t + C₀)) + E₀` (and its global smooth continuation via `normalPhi`),
    together with the classification of arbitrary unit-speed normal extremals with `D > 1`.

## Formalization Notes

None in §§1.6 / 2.6 Case `D > 1`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2407_07172

/-! ### 1. General Case `D > 1` Normal Extremal Family -/

/-- Spacelike coordinate `θ(t) = arsinh (ε √(D² - 1) sin (t + C₀))` of a general Case `D > 1`
normal extremal (§§1.6, 2.6). -/
def generalNormalTheta (D ε C₀ t : ℝ) : ℝ :=
  Real.arsinh (ε * Real.sqrt (D ^ 2 - 1) * Real.sin (t + C₀))

/-- Hyperbolic angle `ψ(t) = arsinh (ε √(D² - 1) cos (t + C₀) / √(1 + (D² - 1) sin² (t + C₀)))`
of a general Case `D > 1` normal extremal (§§1.6, 2.6). -/
def generalNormalPsi (D ε C₀ t : ℝ) : ℝ :=
  Real.arsinh
    (ε * Real.sqrt (D ^ 2 - 1) * Real.cos (t + C₀) /
      Real.sqrt (1 + (D ^ 2 - 1) * Real.sin (t + C₀) ^ 2))

/-- Timelike coordinate `φ(t)` of a general Case `D > 1` normal extremal, globally extended via
`normalPhi (Real.arcosh D) (t + C₀) + E₀` (§§1.6–1.7, 2.6–2.7). -/
def generalNormalPhi (D C₀ E₀ t : ℝ) : ℝ :=
  normalPhi (Real.arcosh D) (t + C₀) + E₀

/-- State curve `(θ(t), φ(t))` of a general Case `D > 1` normal extremal. -/
def generalNormalCurve (D ε C₀ E₀ t : ℝ) : ℝ × ℝ :=
  (generalNormalTheta D ε C₀ t, generalNormalPhi D C₀ E₀ t)

/-- Unit-speed control `(cosh ψ(t), sinh ψ(t))` of a general Case `D > 1` normal extremal. -/
def generalNormalControl (D ε C₀ t : ℝ) : ℝ × ℝ :=
  (Real.cosh (generalNormalPsi D ε C₀ t), Real.sinh (generalNormalPsi D ε C₀ t))

/-- Costate `(sinh ψ(t), -D)` of a general Case `D > 1` normal extremal. -/
def generalNormalCostate (D ε C₀ t : ℝ) : ℝ × ℝ :=
  (Real.sinh (generalNormalPsi D ε C₀ t), -D)

theorem generalNormalTheta_def (D ε C₀ : ℝ) :
    generalNormalTheta D ε C₀ =
      fun t ↦ Real.arsinh (ε * Real.sqrt (D ^ 2 - 1) * Real.sin (t + C₀)) := by rfl

theorem generalNormalPsi_def (D ε C₀ : ℝ) :
    generalNormalPsi D ε C₀ = fun t ↦
      Real.arsinh (ε * Real.sqrt (D ^ 2 - 1) * Real.cos (t + C₀) /
        Real.sqrt (1 + (D ^ 2 - 1) * Real.sin (t + C₀) ^ 2)) := by rfl

theorem generalNormalPhi_def (D C₀ E₀ : ℝ) :
    generalNormalPhi D C₀ E₀ = fun t ↦ normalPhi (Real.arcosh D) (t + C₀) + E₀ := by rfl

theorem generalNormalCurve_def (D ε C₀ E₀ : ℝ) :
    generalNormalCurve D ε C₀ E₀ =
      fun t ↦ (generalNormalTheta D ε C₀ t, generalNormalPhi D C₀ E₀ t) := by rfl

@[simp]
theorem generalNormalTheta_apply (D ε C₀ t : ℝ) :
    generalNormalTheta D ε C₀ t =
      Real.arsinh (ε * Real.sqrt (D ^ 2 - 1) * Real.sin (t + C₀)) := by rfl

@[simp]
theorem generalNormalPsi_apply (D ε C₀ t : ℝ) :
    generalNormalPsi D ε C₀ t =
      Real.arsinh (ε * Real.sqrt (D ^ 2 - 1) * Real.cos (t + C₀) /
        Real.sqrt (1 + (D ^ 2 - 1) * Real.sin (t + C₀) ^ 2)) := by rfl

@[simp]
theorem generalNormalPhi_apply (D C₀ E₀ t : ℝ) :
    generalNormalPhi D C₀ E₀ t = normalPhi (Real.arcosh D) (t + C₀) + E₀ := by rfl

@[simp]
theorem generalNormalCurve_apply (D ε C₀ E₀ t : ℝ) :
    generalNormalCurve D ε C₀ E₀ t =
      (generalNormalTheta D ε C₀ t, generalNormalPhi D C₀ E₀ t) := by rfl

@[simp]
theorem generalNormalControl_apply (D ε C₀ t : ℝ) :
    generalNormalControl D ε C₀ t =
      (Real.cosh (generalNormalPsi D ε C₀ t), Real.sinh (generalNormalPsi D ε C₀ t)) := by rfl

@[simp]
theorem generalNormalCostate_apply (D ε C₀ t : ℝ) :
    generalNormalCostate D ε C₀ t = (Real.sinh (generalNormalPsi D ε C₀ t), -D) := by rfl

private theorem sinh_mul_arcosh {D ε : ℝ} (hD : 1 ≤ D) (hε : ε = 1 ∨ ε = -1) :
    Real.sinh (ε * Real.arcosh D) = ε * Real.sqrt (D ^ 2 - 1) := by
  rcases hε with rfl | rfl
  · simp [Real.sinh_arcosh hD]
  · simp [Real.sinh_arcosh hD]

private theorem cosh_mul_arcosh {D ε : ℝ} (hD : 1 ≤ D) (hε : ε = 1 ∨ ε = -1) :
    Real.cosh (ε * Real.arcosh D) = D := by
  rcases hε with rfl | rfl
  · simp [Real.cosh_arcosh hD]
  · simp [Real.cosh_arcosh hD]

private theorem sq_sinh_mul_arcosh {D ε : ℝ} (hD : 1 ≤ D) (hε : ε = 1 ∨ ε = -1) :
    Real.sinh (ε * Real.arcosh D) ^ 2 = D ^ 2 - 1 := by
  rw [sinh_mul_arcosh hD hε, mul_pow, Real.sq_sqrt (by nlinarith)]
  rcases hε with rfl | rfl <;> ring

/-- Identification of `generalNormalTheta` with a time-shifted `normalTheta`. -/
theorem generalNormalTheta_eq_normalTheta {D ε : ℝ} (hD : 1 ≤ D) (hε : ε = 1 ∨ ε = -1)
    (C₀ t : ℝ) :
    generalNormalTheta D ε C₀ t = normalTheta (ε * Real.arcosh D) (t + C₀) := by
  simp only [generalNormalTheta_apply, normalTheta_apply, sinh_mul_arcosh hD hε]

/-- Identification of `generalNormalPsi` with a time-shifted `normalPsi`. -/
theorem generalNormalPsi_eq_normalPsi {D ε : ℝ} (hD : 1 ≤ D) (hε : ε = 1 ∨ ε = -1)
    (C₀ t : ℝ) :
    generalNormalPsi D ε C₀ t = normalPsi (ε * Real.arcosh D) (t + C₀) := by
  rw [generalNormalPsi_apply, normalPsi_apply, sq_sinh_mul_arcosh hD hε,
    sinh_mul_arcosh hD hε]

/-- Identification of `generalNormalPhi` with a shifted `normalPhi (ε * arcosh D)`. -/
theorem generalNormalPhi_eq_normalPhi {D ε : ℝ} (hD : 1 ≤ D) (hε : ε = 1 ∨ ε = -1)
    (C₀ E₀ t : ℝ) :
    generalNormalPhi D C₀ E₀ t = normalPhi (ε * Real.arcosh D) (t + C₀) + E₀ := by
  simp only [generalNormalPhi_apply, normalPhi_apply, cosh_mul_arcosh hD hε,
    sq_sinh_mul_arcosh hD hε, Real.cosh_arcosh hD, Real.sinh_arcosh hD,
    Real.sq_sqrt (by nlinarith : 0 ≤ D ^ 2 - 1)]

/-- Explicit `arctan-tan` formula for Case `D > 1` on `t + C₀ ∈ (-π/2, π/2)`:
`φ(t) = arctan (D tan (t + C₀)) + E₀` (§§1.6, 2.6). -/
theorem generalNormalPhi_eq_arctan_tan {D : ℝ} (hD : 1 ≤ D) (C₀ E₀ : ℝ) {t : ℝ}
    (ht : t + C₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    generalNormalPhi D C₀ E₀ t = Real.arctan (D * Real.tan (t + C₀)) + E₀ := by
  rw [generalNormalPhi_apply, normalPhi_eq_arctan_tan (Real.arcosh D) ht, Real.cosh_arcosh hD]

/-- Every general Case `D > 1` curve is a smooth unit-speed normal PMP extremal with first
integral `D` on any interval `[t₀, t₁]` (§§1.6, 2.6). -/
theorem isPMPExtremalOn_generalNormalCurve {D ε : ℝ} (hD : 1 < D) (hε : ε = 1 ∨ ε = -1)
    (C₀ E₀ : ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsPMPExtremalOn (-1) (generalNormalCurve D ε C₀ E₀) (generalNormalCostate D ε C₀)
      (generalNormalControl D ε C₀) t₀ t₁ ∧
      (∀ t ∈ Icc t₀ t₁,
        (generalNormalControl D ε C₀ t).1 ^ 2 - (generalNormalControl D ε C₀ t).2 ^ 2 = 1) ∧
      (∀ t ∈ Icc t₀ t₁,
        Real.cosh (generalNormalPsi D ε C₀ t) * Real.cosh (generalNormalTheta D ε C₀ t) = D) := by
  set ψ₀ : ℝ := ε * Real.arcosh D
  have hD_le : 1 ≤ D := hD.le
  have hθ : generalNormalTheta D ε C₀ = fun t ↦ normalTheta ψ₀ (t + C₀) :=
    funext fun t ↦ generalNormalTheta_eq_normalTheta hD_le hε C₀ t
  have hψ : generalNormalPsi D ε C₀ = fun t ↦ normalPsi ψ₀ (t + C₀) :=
    funext fun t ↦ generalNormalPsi_eq_normalPsi hD_le hε C₀ t
  have hφ : generalNormalPhi D C₀ E₀ = fun t ↦ normalPhi ψ₀ (t + C₀) + E₀ :=
    funext fun t ↦ generalNormalPhi_eq_normalPhi hD_le hε C₀ E₀ t
  have hchψ₀ : Real.cosh ψ₀ = D := cosh_mul_arcosh hD_le hε
  refine ⟨(isPMPExtremalOn_iff _ _ _ _ _ _).mpr ⟨Or.inl rfl, ht, fun t _ ↦ ?_⟩,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hu : generalNormalControl D ε C₀ t ∈ controlSet := by
      rw [mem_controlSet_iff, generalNormalControl_apply, Real.cosh_sq_sub_sinh_sq]
      exact ⟨zero_le_one, Real.cosh_pos _⟩
    have hshift : HasDerivAt (fun s : ℝ ↦ s + C₀) 1 t := (hasDerivAt_id t).add_const C₀
    have hdθ : HasDerivWithinAt (fun s ↦ (generalNormalCurve D ε C₀ E₀ s).1)
        (generalNormalControl D ε C₀ t).2 (Icc t₀ t₁) t := by
      have h1 : HasDerivAt (fun s ↦ normalTheta ψ₀ (s + C₀))
          (Real.sinh (normalPsi ψ₀ (t + C₀))) t := by
        have hcomp := (hasDerivAt_normalTheta ψ₀ (t + C₀)).comp t hshift
        rwa [mul_one] at hcomp
      have hfun : (fun s ↦ (generalNormalCurve D ε C₀ E₀ s).1) =
          fun s ↦ normalTheta ψ₀ (s + C₀) := by
        funext s; exact congrFun hθ s
      rw [hfun, generalNormalControl_apply, hψ]
      exact h1.hasDerivWithinAt
    have hdφ : HasDerivWithinAt (fun s ↦ (generalNormalCurve D ε C₀ E₀ s).2)
        ((generalNormalControl D ε C₀ t).1 / Real.cosh (generalNormalCurve D ε C₀ E₀ t).1)
        (Icc t₀ t₁) t := by
      have h1 : HasDerivAt (fun s ↦ normalPhi ψ₀ (s + C₀) + E₀)
          (Real.cosh (normalPsi ψ₀ (t + C₀)) / Real.cosh (normalTheta ψ₀ (t + C₀))) t := by
        have hcomp := ((hasDerivAt_normalPhi ψ₀ (t + C₀)).comp t hshift).add_const E₀
        rwa [mul_one] at hcomp
      have hfun : (fun s ↦ (generalNormalCurve D ε C₀ E₀ s).2) =
          fun s ↦ normalPhi ψ₀ (s + C₀) + E₀ := by
        funext s; exact congrFun hφ s
      rw [hfun, generalNormalControl_apply, generalNormalCurve_apply, hθ, hψ]
      exact h1.hasDerivWithinAt
    have hdξ1 : HasDerivWithinAt (fun s ↦ (generalNormalCostate D ε C₀ s).1)
        ((generalNormalCostate D ε C₀ t).2 * (generalNormalControl D ε C₀ t).1 *
          Real.sinh (generalNormalCurve D ε C₀ E₀ t).1 /
          Real.cosh (generalNormalCurve D ε C₀ E₀ t).1 ^ 2) (Icc t₀ t₁) t := by
      have h1 : HasDerivAt (fun s ↦ Real.sinh (normalPsi ψ₀ (s + C₀)))
          (Real.cosh (normalPsi ψ₀ (t + C₀)) *
            (-Real.cosh (normalPsi ψ₀ (t + C₀)) * Real.tanh (normalTheta ψ₀ (t + C₀)))) t := by
        have hdp := (hasDerivAt_normalPsi ψ₀ (t + C₀)).comp t hshift
        rw [mul_one] at hdp
        exact (Real.hasDerivAt_sinh (normalPsi ψ₀ (t + C₀))).comp t hdp
      have hfun : (fun s ↦ (generalNormalCostate D ε C₀ s).1) =
          fun s ↦ Real.sinh (normalPsi ψ₀ (s + C₀)) := by
        funext s; rw [generalNormalCostate_apply, hψ]
      rw [hfun, generalNormalCostate_apply, generalNormalControl_apply, generalNormalCurve_apply,
        hθ, hψ]
      have heq : Real.cosh (normalPsi ψ₀ (t + C₀)) *
            (-Real.cosh (normalPsi ψ₀ (t + C₀)) * Real.tanh (normalTheta ψ₀ (t + C₀))) =
          -D * Real.cosh (normalPsi ψ₀ (t + C₀)) * Real.sinh (normalTheta ψ₀ (t + C₀)) /
            Real.cosh (normalTheta ψ₀ (t + C₀)) ^ 2 := by
        have hfi := cosh_normalPsi_mul_cosh_normalTheta ψ₀ (t + C₀)
        rw [hchψ₀] at hfi
        rw [Real.tanh_eq_sinh_div_cosh, ← hfi]
        field_simp [(Real.cosh_pos (normalTheta ψ₀ (t + C₀))).ne']
      rw [← heq]; exact h1.hasDerivWithinAt
    have hdξ2 : HasDerivWithinAt (fun s ↦ (generalNormalCostate D ε C₀ s).2) 0 (Icc t₀ t₁) t :=
      hasDerivWithinAt_const t _ (-D)
    have hh1 : linHam1 (generalNormalCurve D ε C₀ E₀ t) (generalNormalCostate D ε C₀ t) =
        -Real.cosh (generalNormalPsi D ε C₀ t) := by
      rw [linHam1_apply, generalNormalCurve_apply, generalNormalCostate_apply, hθ, hψ]
      have hfi := cosh_normalPsi_mul_cosh_normalTheta ψ₀ (t + C₀)
      rw [hchψ₀] at hfi
      rw [div_eq_iff (Real.cosh_pos _).ne']
      linarith
    have hh2 : linHam2 (generalNormalCurve D ε C₀ E₀ t) (generalNormalCostate D ε C₀ t) =
        Real.sinh (generalNormalPsi D ε C₀ t) := by rfl
    have hham0 : pmpHam (-1) (generalNormalCurve D ε C₀ E₀ t) (generalNormalCostate D ε C₀ t)
        (generalNormalControl D ε C₀ t) = 0 := by
      rw [pmpHam_apply, hh1, hh2, generalNormalControl_apply, Real.cosh_sq_sub_sinh_sq,
        Real.sqrt_one]
      have hsq := Real.cosh_sq_sub_sinh_sq (generalNormalPsi D ε C₀ t)
      nlinarith
    have hmax : ∀ u' ∈ controlSet,
        pmpHam (-1) (generalNormalCurve D ε C₀ E₀ t) (generalNormalCostate D ε C₀ t) u' ≤
          pmpHam (-1) (generalNormalCurve D ε C₀ E₀ t) (generalNormalCostate D ε C₀ t)
            (generalNormalControl D ε C₀ t) :=
      (normal_pmpHam_max_eq_zero_iff hh1 hh2 hu).mpr
        ⟨hham0, 1, zero_lt_one, by simp [generalNormalControl_apply]⟩
    exact ⟨hu, Or.inr (Or.inr (by norm_num)), hdξ1, hdξ2, hdθ, hdφ, hmax⟩
  · rw [generalNormalControl_apply, Real.cosh_sq_sub_sinh_sq]
  · rw [hθ, hψ, cosh_normalPsi_mul_cosh_normalTheta, hchψ₀]

/-- Every general Case `D > 1` curve is admissible with unit speed and length `t₁ - t₀`. -/
theorem isAdmissibleControlOn_generalNormalCurve {D ε : ℝ} (hD : 1 < D) (hε : ε = 1 ∨ ε = -1)
    (C₀ E₀ : ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsAdmissibleControlOn (generalNormalCurve D ε C₀ E₀) (generalNormalControl D ε C₀) t₀ t₁ ∧
      objectiveJ (generalNormalControl D ε C₀) t₀ t₁ = t₁ - t₀ := by
  set ψ₀ : ℝ := ε * Real.arcosh D
  have hD_le : 1 ≤ D := hD.le
  have hθ : generalNormalTheta D ε C₀ = fun t ↦ normalTheta ψ₀ (t + C₀) :=
    funext fun t ↦ generalNormalTheta_eq_normalTheta hD_le hε C₀ t
  have hψ : generalNormalPsi D ε C₀ = fun t ↦ normalPsi ψ₀ (t + C₀) :=
    funext fun t ↦ generalNormalPsi_eq_normalPsi hD_le hε C₀ t
  have hφ : generalNormalPhi D C₀ E₀ = fun t ↦ normalPhi ψ₀ (t + C₀) + E₀ :=
    funext fun t ↦ generalNormalPhi_eq_normalPhi hD_le hε C₀ E₀ t
  have hcd : ContDiff ℝ ∞ (generalNormalCurve D ε C₀ E₀) := by
    have hfun : generalNormalCurve D ε C₀ E₀ =
        fun t ↦ (normalTheta ψ₀ (t + C₀), normalPhi ψ₀ (t + C₀) + E₀) := by
      funext t; rw [generalNormalCurve_apply, hθ, hφ]
    rw [hfun]
    exact ((contDiff_normalTheta ψ₀).comp (contDiff_id.add contDiff_const)).prodMk
      (((contDiff_normalPhi ψ₀).comp (contDiff_id.add contDiff_const)).add contDiff_const)
  refine ⟨(isAdmissibleControlOn_iff _ _ _ _).mpr ⟨ht,
    (hcd.contMDiff.contMDiffOn.of_le (by simp)).isLocalLipschitzCurveOn (convex_Icc t₀ t₁),
    Filter.Eventually.of_forall fun t ↦ ?_⟩, ?_⟩
  · have hshift : HasDerivAt (fun s : ℝ ↦ s + C₀) 1 t := (hasDerivAt_id t).add_const C₀
    have hdθ : HasDerivAt (generalNormalTheta D ε C₀)
        (Real.sinh (generalNormalPsi D ε C₀ t)) t := by
      rw [hθ, hψ]
      have hcomp := (hasDerivAt_normalTheta ψ₀ (t + C₀)).comp t hshift
      rwa [mul_one] at hcomp
    have hdφ : HasDerivAt (generalNormalPhi D C₀ E₀)
        (Real.cosh (generalNormalPsi D ε C₀ t) / Real.cosh (generalNormalTheta D ε C₀ t)) t := by
      rw [hθ, hψ, hφ]
      have hcomp := ((hasDerivAt_normalPhi ψ₀ (t + C₀)).comp t hshift).add_const E₀
      rwa [mul_one] at hcomp
    refine ⟨?_, ?_⟩
    · have hprod : HasDerivAt (generalNormalCurve D ε C₀ E₀)
          (Real.sinh (generalNormalPsi D ε C₀ t),
            Real.cosh (generalNormalPsi D ε C₀ t) /
              Real.cosh (generalNormalTheta D ε C₀ t)) t :=
        hdθ.prodMk hdφ
      have hcf : (Real.sinh (generalNormalPsi D ε C₀ t),
          Real.cosh (generalNormalPsi D ε C₀ t) / Real.cosh (generalNormalTheta D ε C₀ t)) =
          controlField (generalNormalControl D ε C₀ t) (generalNormalCurve D ε C₀ E₀ t) := by
        simp [controlField_apply, generalNormalControl_apply, generalNormalCurve_apply]
      rwa [hcf] at hprod
    · rw [mem_controlSet_iff, generalNormalControl_apply, Real.cosh_sq_sub_sinh_sq]
      exact ⟨zero_le_one, Real.cosh_pos _⟩
  · change (∫ t in t₀..t₁, Real.sqrt
        ((generalNormalControl D ε C₀ t).1 ^ 2 - (generalNormalControl D ε C₀ t).2 ^ 2)) = t₁ - t₀
    simp only [generalNormalControl_apply, Real.cosh_sq_sub_sinh_sq, Real.sqrt_one,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-! ### 2. Classification of Arbitrary Unit-Speed Normal Extremals with `D > 1` -/

private theorem is_const_on_Icc_of_hasDerivWithinAt_zero_gen {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableWithinAt) (fun s hs ↦ ?_) ht (left_mem_Icc.mpr hab.le)
  rw [(hf s hs).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hab) s hs)]
  ext; simp

/-- **Classification of Case `D > 1` unit-speed normal extremals** (§§1.6, 2.6):
for any unit-speed normal PMP extremal `(q, ξ, u)` on `[t₀, t₁]` with first integral
`D := -(ξ t₀).2 > 1`, there exist a sign `ε ∈ {1, -1}` and integration constants `C₀, E₀ ∈ ℝ`
such that on `[t₀, t₁]`, `θ(t) = generalNormalTheta D ε C₀ t`,
`φ(t) = generalNormalPhi D C₀ E₀ t` (which equals `arctan (D tan (t + C₀)) + E₀` whenever
`t + C₀ ∈ (-π/2, π/2)`), and `arsinh (linHam2 (q t) (ξ t)) = generalNormalPsi D ε C₀ t`. -/
theorem normal_extremal_case_D_gt_one {q ξ u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsPMPExtremalOn (-1) q ξ u t₀ t₁) (hD : 1 < -(ξ t₀).2)
    (hunit : ∀ t ∈ Icc t₀ t₁, (u t).1 ^ 2 - (u t).2 ^ 2 = 1) :
    let D : ℝ := -(ξ t₀).2
    ∃ (ε C₀ E₀ : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ Icc t₀ t₁,
        (q t).1 = generalNormalTheta D ε C₀ t ∧
        (q t).2 = generalNormalPhi D C₀ E₀ t ∧
        Real.arsinh (linHam2 (q t) (ξ t)) = generalNormalPsi D ε C₀ t := by
  intro D
  have ht : t₀ < t₁ := ((isPMPExtremalOn_iff _ _ _ _ _ _).mp h).2.1
  have hfi := normal_extremal_first_integral h
  let ψ : ℝ → ℝ := fun t ↦ Real.arsinh (linHam2 (q t) (ξ t))
  let x : ℝ → ℝ := fun t ↦ Real.sinh (q t).1
  let y : ℝ → ℝ := fun t ↦ Real.cosh (q t).1 * Real.sinh (ψ t)
  have hR_pos : 0 < Real.sqrt (D ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  set R : ℝ := Real.sqrt (D ^ 2 - 1)
  have hR_sq : R ^ 2 = D ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hxy0 : x t₀ ^ 2 + y t₀ ^ 2 = R ^ 2 := by
    have h0 := (hfi.2.2 t₀ (left_mem_Icc.mpr ht.le)).2.2.1
    have hchψ : Real.cosh (ψ t₀) ^ 2 - Real.sinh (ψ t₀) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hchθ : Real.cosh (q t₀).1 ^ 2 - Real.sinh (q t₀).1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    dsimp only [x, y]
    rw [hR_sq]
    nlinarith [sq_nonneg (Real.cosh (q t₀).1)]
  set z : ℂ := ⟨y t₀, x t₀⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre : y t₀ = 0 := congrArg Complex.re h0
    have him : x t₀ = 0 := congrArg Complex.im h0
    rw [hre, him] at hxy0
    nlinarith [sq_pos_of_pos hR_pos]
  have hznorm : ‖z‖ = R := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (y t₀ * y t₀ + x t₀ * x t₀) = R
    rw [← sq, ← sq, add_comm, hxy0, Real.sqrt_sq hR_pos.le]
  set C₀ : ℝ := z.arg - t₀
  have hcos0 : R * Real.cos (t₀ + C₀) = y t₀ := by
    rw [show t₀ + C₀ = z.arg by ring, Complex.cos_arg hz_ne, hznorm]
    change R * (y t₀ / R) = y t₀
    field_simp [hR_pos.ne']
  have hsin0 : R * Real.sin (t₀ + C₀) = x t₀ := by
    rw [show t₀ + C₀ = z.arg by ring, Complex.sin_arg, hznorm]
    change R * (x t₀ / R) = x t₀
    field_simp [hR_pos.ne']
  let F : ℝ → ℝ := fun t ↦ (x t - R * Real.sin (t + C₀)) ^ 2 + (y t - R * Real.cos (t + C₀)) ^ 2
  have hF0 : F t₀ = 0 := by dsimp only [F]; rw [hsin0, hcos0]; ring
  have hF_const : ∀ t ∈ Icc t₀ t₁, F t = F t₀ :=
    is_const_on_Icc_of_hasDerivWithinAt_zero_gen ht fun t ht' ↦ by
      have hpt := hfi.2.2 t ht'
      have hdθ : HasDerivWithinAt (fun s ↦ (q s).1) (Real.sinh (ψ t)) (Icc t₀ t₁) t := by
        have h1 := hpt.2.2.2.2.2.2.1; dsimp only at h1
        rwa [hunit t ht', Real.sqrt_one, one_mul] at h1
      have hdψ : HasDerivWithinAt ψ (-Real.cosh (ψ t) * Real.tanh (q t).1) (Icc t₀ t₁) t := by
        have h1 := hpt.2.2.2.2.2.2.2.2; dsimp only at h1
        rwa [hunit t ht', Real.sqrt_one, neg_one_mul] at h1
      have hdx : HasDerivWithinAt x (y t) (Icc t₀ t₁) t := by
        have h1 := (Real.hasDerivAt_sinh (q t).1).comp_hasDerivWithinAt t hdθ
        exact h1
      have hdy : HasDerivWithinAt y (-x t) (Icc t₀ t₁) t := by
        have hc := (Real.hasDerivAt_cosh (q t).1).comp_hasDerivWithinAt t hdθ
        have hs := (Real.hasDerivAt_sinh (ψ t)).comp_hasDerivWithinAt t hdψ
        have hm := hc.mul hs
        have hval : Real.sinh (q t).1 * Real.sinh (ψ t) * Real.sinh (ψ t) +
            Real.cosh (q t).1 * (Real.cosh (ψ t) * (-Real.cosh (ψ t) * Real.tanh (q t).1)) =
            -x t := by
          dsimp only [x]; rw [Real.tanh_eq_sinh_div_cosh]
          have hch : Real.cosh (q t).1 ≠ 0 := (Real.cosh_pos _).ne'
          have hchψ : Real.cosh (ψ t) ^ 2 - Real.sinh (ψ t) ^ 2 = 1 :=
            Real.cosh_sq_sub_sinh_sq _
          field_simp [hch]
          rw [show Real.sinh (ψ t) ^ 2 + -Real.cosh (ψ t) ^ 2 = -1 by linarith]
          ring
        change HasDerivWithinAt y _ (Icc t₀ t₁) t at hm
        dsimp only [Function.comp_def] at hm
        rwa [hval] at hm
      have hsh : HasDerivAt (fun s : ℝ ↦ s + C₀) 1 t := (hasDerivAt_id t).add_const C₀
      have h1 : HasDerivWithinAt (fun s ↦ x s - R * Real.sin (s + C₀))
          (y t - R * Real.cos (t + C₀)) (Icc t₀ t₁) t := by
        have hsin := (((Real.hasDerivAt_sin (t + C₀)).comp t hsh).const_mul R).hasDerivWithinAt
          (s := Icc t₀ t₁)
        rw [mul_one] at hsin
        exact hdx.sub hsin
      have h2 : HasDerivWithinAt (fun s ↦ y s - R * Real.cos (s + C₀))
          (-x t + R * Real.sin (t + C₀)) (Icc t₀ t₁) t := by
        have hcos := (((Real.hasDerivAt_cos (t + C₀)).comp t hsh).const_mul R).hasDerivWithinAt
          (s := Icc t₀ t₁)
        rw [mul_one] at hcos
        have hsub : HasDerivWithinAt (fun s ↦ y s - R * Real.cos (s + C₀))
            (-x t - R * -Real.sin (t + C₀)) (Icc t₀ t₁) t := hdy.sub hcos
        rwa [show -x t - R * -Real.sin (t + C₀) = -x t + R * Real.sin (t + C₀) by ring] at hsub
      have hsq := (h1.pow 2).add (h2.pow 2)
      have hzero : (2 : ℝ) * (x t - R * Real.sin (t + C₀)) ^ (2 - 1) *
            (y t - R * Real.cos (t + C₀)) +
          (2 : ℝ) * (y t - R * Real.cos (t + C₀)) ^ (2 - 1) *
            (-x t + R * Real.sin (t + C₀)) = 0 := by
        norm_num; ring
      change HasDerivWithinAt F _ (Icc t₀ t₁) t at hsq
      rwa [show ((2 : ℕ) : ℝ) * (x t - R * Real.sin (t + C₀)) ^ (2 - 1) *
            (y t - R * Real.cos (t + C₀)) +
          ((2 : ℕ) : ℝ) * (y t - R * Real.cos (t + C₀)) ^ (2 - 1) *
            (-x t + R * Real.sin (t + C₀)) = 0 by exact_mod_cast hzero] at hsq
  have hxy_eq : ∀ t ∈ Icc t₀ t₁, x t = R * Real.sin (t + C₀) ∧ y t = R * Real.cos (t + C₀) :=
    fun t ht' ↦ by
      have hFt : F t = 0 := by rw [hF_const t ht', hF0]
      have hx0 : (x t - R * Real.sin (t + C₀)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x t - R * Real.sin (t + C₀)),
          sq_nonneg (y t - R * Real.cos (t + C₀))]
      have hy0 : (y t - R * Real.cos (t + C₀)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x t - R * Real.sin (t + C₀)),
          sq_nonneg (y t - R * Real.cos (t + C₀))]
      exact ⟨by linarith [sq_eq_zero_iff.mp hx0], by linarith [sq_eq_zero_iff.mp hy0]⟩
  set E₀ : ℝ := (q t₀).2 - normalPhi (Real.arcosh D) (t₀ + C₀)
  have hθ_eq : ∀ t ∈ Icc t₀ t₁, (q t).1 = generalNormalTheta D 1 C₀ t := fun t ht' ↦ by
    apply Real.sinh_injective
    rw [generalNormalTheta_apply, Real.sinh_arsinh, one_mul]
    exact (hxy_eq t ht').1
  have hch_eq : ∀ t ∈ Icc t₀ t₁,
      Real.cosh (q t).1 = Real.sqrt (1 + (D ^ 2 - 1) * Real.sin (t + C₀) ^ 2) := fun t ht' ↦ by
    rw [← Real.sqrt_sq (Real.cosh_pos (q t).1).le, Real.cosh_sq',
      show Real.sinh (q t).1 = R * Real.sin (t + C₀) from (hxy_eq t ht').1, mul_pow, hR_sq]
  have hψ_eq : ∀ t ∈ Icc t₀ t₁, ψ t = generalNormalPsi D 1 C₀ t := fun t ht' ↦ by
    apply Real.sinh_injective
    rw [generalNormalPsi_apply, Real.sinh_arsinh, Real.sinh_arsinh, one_mul, ← hch_eq t ht',
      eq_div_iff (Real.cosh_pos _).ne', mul_comm]
    have hy := (hxy_eq t ht').2
    dsimp only [y, ψ] at hy
    rwa [Real.sinh_arsinh] at hy
  have hφ_const : ∀ t ∈ Icc t₀ t₁,
      (q t).2 - generalNormalPhi D C₀ E₀ t = (q t₀).2 - generalNormalPhi D C₀ E₀ t₀ :=
    is_const_on_Icc_of_hasDerivWithinAt_zero_gen ht fun t ht' ↦ by
      have hdφ := (hfi.2.2 t ht').2.2.2.2.2.2.2.1; dsimp only at hdφ
      rw [hunit t ht', Real.sqrt_one, one_mul] at hdφ
      have hsh : HasDerivAt (fun s : ℝ ↦ s + C₀) 1 t := (hasDerivAt_id t).add_const C₀
      have hdg : HasDerivAt (generalNormalPhi D C₀ E₀)
          (Real.cosh (normalPsi (Real.arcosh D) (t + C₀)) /
            Real.cosh (normalTheta (Real.arcosh D) (t + C₀))) t := by
        rw [generalNormalPhi_def]
        have hcomp := ((hasDerivAt_normalPhi (Real.arcosh D) (t + C₀)).comp t hsh).add_const E₀
        rwa [mul_one] at hcomp
      have hsub := hdφ.sub hdg.hasDerivWithinAt
      have hψ' : ψ t = normalPsi (Real.arcosh D) (t + C₀) := by
        rw [hψ_eq t ht', generalNormalPsi_eq_normalPsi hD.le (Or.inl rfl), one_mul]
      have hθ' : (q t).1 = normalTheta (Real.arcosh D) (t + C₀) := by
        rw [hθ_eq t ht', generalNormalTheta_eq_normalTheta hD.le (Or.inl rfl), one_mul]
      change HasDerivWithinAt (fun s ↦ (q s).2 - generalNormalPhi D C₀ E₀ s)
        (Real.cosh (ψ t) / Real.cosh (q t).1 -
          Real.cosh (normalPsi (Real.arcosh D) (t + C₀)) /
            Real.cosh (normalTheta (Real.arcosh D) (t + C₀))) (Icc t₀ t₁) t at hsub
      rwa [hψ', hθ', sub_self] at hsub
  refine ⟨1, C₀, E₀, Or.inl rfl, fun t ht' ↦ ⟨hθ_eq t ht', ?_, hψ_eq t ht'⟩⟩
  have h0 := hφ_const t ht'
  have hE0 : (q t₀).2 - generalNormalPhi D C₀ E₀ t₀ = 0 := by
    rw [generalNormalPhi_apply]; dsimp only [E₀]; ring
  linarith

end Papers.arxiv_2407_07172

end
