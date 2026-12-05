module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Guy Caputo, Adel Hamdi, "Tracking
   disturbances in transmission networks", arXiv:2411.05462 (v1),
   https://arxiv.org/abs/2411.05462, DOI: https://doi.org/10.1088/1361-6420/ade4f8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2411_05462.Model

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Impulse-Response Scheme, Affine Quadrature, Localization, and Toeplitz System

This module formalizes the impulse-response inversion scheme, affine quadrature, localization
identities, and tridiagonal Toeplitz system from Section 5.2 and Appendix C of Jean-Guy Caputo
and Adel Hamdi, *"Tracking disturbances in transmission networks"* (`arXiv:2411.05462v1`), under
standard Lean axioms:

1. **Impulse response and integration by parts**: `impulseResponse` (`Left`/`Right`), Heaviside
   form, boundary and midpoint properties, unit derivative jump, and weak-derivative integration
   by parts `impulse_reconst_eq`.
2. **Affine quadrature, small-damping limit, and Simpson comparison**: `affineImpulseResponse`,
   pointwise small-damping limit `tendsto_impulseResponse_nhdsWithin`, quadratic exactness
   `own_numerical_scheme_exact` (`own_numerical_scheme_exact_poly`), and Simpson `4/3` bias
   `simpson_vs_own_const`.
3. **Localization and tridiagonal Toeplitz system**: `ownSchemeData`, `IsOwnSchemeAt`,
   `isOwnSchemeAt_of_isNetworkSolOn`, `localizationFactor ∈ (0, 1)`, active/passive averaging
   (`interpretation_active_eq`, `interpretation_passive_eq`,
   `interpretation_passive_neighbor_avg`), diagonal dominance (`≥ 8`), Varah `ℓ_∞` bound `1 / 8`,
   and positive definiteness (`posDef_tridiagToeplitzMatrix`).

## Main declarations

* `impulseResponseLeft`, `impulseResponseRight`, `impulseResponse`,
  `impulseResponse_eq_heaviside`, `impulseResponse_deriv_jump`, `impulse_reconst_eq`,
  `impulse_reconst_eq_of_memLp`.
* `affineImpulseResponse`, `tendsto_impulseResponseLeft_nhdsWithin`,
  `tendsto_impulseResponseRight_nhdsWithin`, `tendsto_impulseResponse_nhdsWithin`,
  `own_numerical_scheme_exact`, `own_numerical_scheme_exact_poly`, `simpsonApprox`,
  `simpson_vs_own_const`.
* `ownSchemeData`, `IsOwnSchemeAt`, `isOwnSchemeAt_of_isNetworkSolOn`, `localizationFactor`,
  `localizationFactor_mem_Ioo`, `interpretation_active_eq`, `interpretation_passive_eq`,
  `interpretation_passive_neighbor_avg`.
* `tridiagToeplitzMatrix`, `tridiagToeplitzMatrix_mulVec_eq_stencil`,
  `rowDomMargin_tridiagToeplitzMatrix_ge_eight`, `isUnit_tridiagToeplitzMatrix`,
  `norm_inv_mulVec_tridiagToeplitzMatrix_le`, `posDef_tridiagToeplitzMatrix`.

## Source correspondence (`ch.tex`)

* Section 5.2: `\label{ImpulseResponse_mi}`, `\label{Lin_Syst_Fm}`.
* Appendix C: `\label{Chasles}`, `\label{Chasles_ab}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set intervalIntegral
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2411_05462

/-! ### 1. Impulse Response and Integration by Parts -/

section ImpulseResponse

variable {V : Type*}

private lemma exp_two_mul_eq (x : ℝ) : Real.exp (2 * x) = Real.exp x * Real.exp x := by
  rw [show 2 * x = x + x by ring, Real.exp_add]

private lemma exp_two_mul_sub_one (x : ℝ) :
    Real.exp (2 * x) - 1 = (Real.exp x - 1) * (Real.exp x + 1) := by rw [exp_two_mul_eq]; ring

private lemma exp_sub_one_ne_zero {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) :
    Real.exp (η * Δt) - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by positivity)).ne'

private lemma exp_add_one_ne_zero (x : ℝ) : Real.exp x + 1 ≠ 0 := by positivity

/-- Left branch of the piecewise-exponential impulse response `φ_i` on `(t_{i-1}, t_i)`. -/
def impulseResponseLeft (η Δt tᵢ t : ℝ) : ℝ :=
  -((Real.exp (η * Δt) - 1) / (η * (Real.exp (2 * η * Δt) - 1))) *
    (Real.exp (η * (t - (tᵢ - Δt))) - 1)

theorem impulseResponseLeft_def (η Δt tᵢ t : ℝ) :
    impulseResponseLeft η Δt tᵢ t =
      -((Real.exp (η * Δt) - 1) / (η * (Real.exp (2 * η * Δt) - 1))) *
        (Real.exp (η * (t - (tᵢ - Δt))) - 1) := rfl

/-- Right branch of the piecewise-exponential impulse response `φ_i` on `[t_i, t_{i+1})`. -/
def impulseResponseRight (η Δt tᵢ t : ℝ) : ℝ :=
  (Real.exp (η * (t - tᵢ)) - 1) / η + impulseResponseLeft η Δt tᵢ t

theorem impulseResponseRight_def (η Δt tᵢ t : ℝ) :
    impulseResponseRight η Δt tᵢ t =
      (Real.exp (η * (t - tᵢ)) - 1) / η + impulseResponseLeft η Δt tᵢ t := rfl

/-- Impulse response `φ_i` solving `φ'' - η φ' = δ(· - t_i)` with `φ(t_i ± Δt) = 0`. -/
def impulseResponse (η Δt tᵢ t : ℝ) : ℝ :=
  if t < tᵢ then impulseResponseLeft η Δt tᵢ t else impulseResponseRight η Δt tᵢ t

theorem impulseResponse_def (η Δt tᵢ t : ℝ) : impulseResponse η Δt tᵢ t =
    if t < tᵢ then impulseResponseLeft η Δt tᵢ t else impulseResponseRight η Δt tᵢ t := rfl

theorem impulseResponse_eq_heaviside (η Δt tᵢ t : ℝ) :
    impulseResponse η Δt tᵢ t =
      ((Real.exp (η * (t - tᵢ)) - 1) / η) * (if tᵢ ≤ t then 1 else 0) -
        ((Real.exp (η * Δt) - 1) / (η * (Real.exp (2 * η * Δt) - 1))) *
          (Real.exp (η * (t - (tᵢ - Δt))) - 1) := by
  rw [impulseResponse_def]; by_cases h : t < tᵢ
  · simp [h, not_le.mpr h, impulseResponseLeft_def]
  · simp [h, not_lt.mp h, impulseResponseRight_def, impulseResponseLeft_def, sub_eq_add_neg]

@[simp] theorem impulseResponseLeft_sub_self (η Δt tᵢ : ℝ) :
    impulseResponseLeft η Δt tᵢ (tᵢ - Δt) = 0 := by simp [impulseResponseLeft_def]

@[simp] theorem impulseResponseRight_at_center (η Δt tᵢ : ℝ) :
    impulseResponseRight η Δt tᵢ tᵢ = impulseResponseLeft η Δt tᵢ tᵢ := by
  simp [impulseResponseRight_def]

@[simp] theorem impulseResponse_at_center (η Δt tᵢ : ℝ) :
    impulseResponse η Δt tᵢ tᵢ = impulseResponseLeft η Δt tᵢ tᵢ := by simp [impulseResponse_def]

theorem impulseResponse_eq_left_of_le {η Δt tᵢ t : ℝ} (ht : t ≤ tᵢ) :
    impulseResponse η Δt tᵢ t = impulseResponseLeft η Δt tᵢ t := by
  rw [impulseResponse_def]; rcases ht.lt_or_eq with hlt | rfl <;> simp [*]

theorem impulseResponse_eq_right_of_le {η Δt tᵢ t : ℝ} (ht : tᵢ ≤ t) :
    impulseResponse η Δt tᵢ t = impulseResponseRight η Δt tᵢ t := by
  rw [impulseResponse_def, ite_eq_right_iff]; exact fun hlt ↦ absurd hlt (not_lt.mpr ht)

theorem impulseResponse_sub {η Δt tᵢ : ℝ} (hΔ : 0 < Δt) :
    impulseResponse η Δt tᵢ (tᵢ - Δt) = 0 := by
  rw [impulseResponse_eq_left_of_le (by linarith), impulseResponseLeft_sub_self]

theorem impulseResponseRight_add_eq_zero {η : ℝ} (hη : 0 < η) (Δt tᵢ : ℝ) :
    impulseResponseRight η Δt tᵢ (tᵢ + Δt) = 0 := by
  rw [impulseResponseRight_def, impulseResponseLeft_def,
    show tᵢ + Δt - tᵢ = Δt by ring, show tᵢ + Δt - (tᵢ - Δt) = 2 * Δt by ring,
    show η * (2 * Δt) = 2 * (η * Δt) by ring, show 2 * η * Δt = 2 * (η * Δt) by ring,
    exp_two_mul_sub_one]
  by_cases hexp : Real.exp (η * Δt) - 1 = 0
  · simp [hexp]
  · field_simp [hη.ne', hexp, exp_add_one_ne_zero (η * Δt)]; ring

theorem impulseResponse_add {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) :
    impulseResponse η Δt tᵢ (tᵢ + Δt) = 0 := by
  rw [impulseResponse_eq_right_of_le (by linarith), impulseResponseRight_add_eq_zero hη Δt tᵢ]

theorem impulseResponse_mid_eq {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) :
    impulseResponse η Δt tᵢ tᵢ =
      -((Real.exp (η * Δt) - 1) / (η * (Real.exp (η * Δt) + 1))) := by
  rw [impulseResponse_at_center, impulseResponseLeft_def, show tᵢ - (tᵢ - Δt) = Δt by ring,
    show 2 * η * Δt = 2 * (η * Δt) by ring, exp_two_mul_sub_one]
  field_simp [hη.ne', exp_sub_one_ne_zero hη hΔ, exp_add_one_ne_zero (η * Δt)]

theorem impulseResponse_mid_neg {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) :
    impulseResponse η Δt tᵢ tᵢ < 0 := by
  rw [impulseResponse_mid_eq hη hΔ]
  have hnum : 0 < Real.exp (η * Δt) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  linarith [div_pos hnum (by positivity : 0 < η * (Real.exp (η * Δt) + 1))]

theorem impulseResponseLeft_eq_zero_center (η Δt tᵢ t : ℝ) :
    impulseResponseLeft η Δt tᵢ t = impulseResponseLeft η Δt 0 (t - tᵢ) := by
  rw [impulseResponseLeft_def, impulseResponseLeft_def,
    show t - tᵢ - (0 - Δt) = t - (tᵢ - Δt) by ring]

theorem impulseResponseRight_eq_zero_center (η Δt tᵢ t : ℝ) :
    impulseResponseRight η Δt tᵢ t = impulseResponseRight η Δt 0 (t - tᵢ) := by
  rw [impulseResponseRight_def, impulseResponseRight_def, sub_zero,
    impulseResponseLeft_eq_zero_center]

theorem impulseResponse_eq_zero_center (η Δt tᵢ t : ℝ) :
    impulseResponse η Δt tᵢ t = impulseResponse η Δt 0 (t - tᵢ) := by
  simp only [impulseResponse_def, sub_lt_zero]; split_ifs
  · exact impulseResponseLeft_eq_zero_center η Δt tᵢ t
  · exact impulseResponseRight_eq_zero_center η Δt tᵢ t

theorem contDiff_impulseResponseLeft (η Δt tᵢ : ℝ) :
    ContDiff ℝ ⊤ (impulseResponseLeft η Δt tᵢ) := by
  change ContDiff ℝ ⊤ fun t ↦ -((Real.exp (η * Δt) - 1) / (η * (Real.exp (2 * η * Δt) - 1))) *
    (Real.exp (η * (t - (tᵢ - Δt))) - 1)
  exact contDiff_const.mul ((Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub contDiff_const)

theorem contDiff_impulseResponseRight (η Δt tᵢ : ℝ) :
    ContDiff ℝ ⊤ (impulseResponseRight η Δt tᵢ) := by
  change ContDiff ℝ ⊤ fun t ↦ (Real.exp (η * (t - tᵢ)) - 1) / η + impulseResponseLeft η Δt tᵢ t
  exact (((Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
    contDiff_const).div_const η).add (contDiff_impulseResponseLeft η Δt tᵢ)

theorem continuous_impulseResponseLeft (η Δt tᵢ : ℝ) :
    Continuous (impulseResponseLeft η Δt tᵢ) := (contDiff_impulseResponseLeft η Δt tᵢ).continuous

theorem continuous_impulseResponseRight (η Δt tᵢ : ℝ) :
    Continuous (impulseResponseRight η Δt tᵢ) := (contDiff_impulseResponseRight η Δt tᵢ).continuous

theorem continuous_impulseResponse (η Δt tᵢ : ℝ) : Continuous (impulseResponse η Δt tᵢ) := by
  have hfun : impulseResponse η Δt tᵢ = fun t ↦
      if t ≤ tᵢ then impulseResponseLeft η Δt tᵢ t else impulseResponseRight η Δt tᵢ t := by
    ext t; rw [impulseResponse_def]; by_cases h₁ : t < tᵢ
    · simp [h₁, h₁.le]
    · by_cases h₂ : t ≤ tᵢ
      · have ht : t = tᵢ := le_antisymm h₂ (not_lt.mp h₁); subst ht; simp
      · simp [h₁, h₂]
  rw [hfun]; exact (continuous_impulseResponseLeft η Δt tᵢ).if_le
    (continuous_impulseResponseRight η Δt tᵢ) continuous_id continuous_const
    fun t ht ↦ by subst ht; simp

theorem hasDerivAt_impulseResponseLeft (η Δt tᵢ t : ℝ) :
    HasDerivAt (impulseResponseLeft η Δt tᵢ)
      (-((Real.exp (η * Δt) - 1) / (η * (Real.exp (2 * η * Δt) - 1))) *
        (η * Real.exp (η * (t - (tᵢ - Δt))))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ η * (s - (tᵢ - Δt))) η t :=
    (((hasDerivAt_id' t).sub_const _).const_mul η).congr_deriv (by ring)
  exact ((harg.exp.sub_const 1).const_mul _).congr_deriv (by ring)

theorem hasDerivAt_impulseResponseRight {η : ℝ} (hη : η ≠ 0) (Δt tᵢ t : ℝ) :
    HasDerivAt (impulseResponseRight η Δt tᵢ)
      (Real.exp (η * (t - tᵢ)) -
        ((Real.exp (η * Δt) - 1) / (η * (Real.exp (2 * η * Δt) - 1))) *
          (η * Real.exp (η * (t - (tᵢ - Δt))))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ η * (s - tᵢ)) η t :=
    (((hasDerivAt_id' t).sub_const _).const_mul η).congr_deriv (by ring)
  have hR := (((harg.exp.sub_const 1).div_const η).congr_deriv (by field_simp [hη]) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (η * (s - tᵢ)) - 1) / η) (Real.exp (η * (t - tᵢ))) t)
  exact (hR.add (hasDerivAt_impulseResponseLeft η Δt tᵢ t)).congr_deriv (by ring)

theorem impulseResponseLeft_ode (η Δt tᵢ t : ℝ) :
    deriv (deriv (impulseResponseLeft η Δt tᵢ)) t -
      η * deriv (impulseResponseLeft η Δt tᵢ) t = 0 := by
  let C : ℝ := -((Real.exp (η * Δt) - 1) / (η * (Real.exp (2 * η * Δt) - 1)))
  have hderiv : deriv (impulseResponseLeft η Δt tᵢ) =
      fun s ↦ C * (η * Real.exp (η * (s - (tᵢ - Δt)))) :=
    funext fun s ↦ (hasDerivAt_impulseResponseLeft η Δt tᵢ s).deriv
  have hd2 : HasDerivAt (deriv (impulseResponseLeft η Δt tᵢ))
      (C * (η * (η * Real.exp (η * (t - (tᵢ - Δt)))))) t := by
    rw [hderiv]; exact (((((hasDerivAt_id' t).sub_const _).const_mul η).congr_deriv
      (by ring)).exp.const_mul η |>.const_mul C).congr_deriv (by ring)
  rw [hd2.deriv, hderiv]; ring

theorem impulseResponseRight_ode {η : ℝ} (hη : 0 < η) (Δt tᵢ t : ℝ) :
    deriv (deriv (impulseResponseRight η Δt tᵢ)) t -
      η * deriv (impulseResponseRight η Δt tᵢ) t = 0 := by
  let C : ℝ := -((Real.exp (η * Δt) - 1) / (η * (Real.exp (2 * η * Δt) - 1)))
  have hderiv : deriv (impulseResponseRight η Δt tᵢ) =
      fun s ↦ Real.exp (η * (s - tᵢ)) + C * (η * Real.exp (η * (s - (tᵢ - Δt)))) :=
    funext fun s ↦ by
      rw [(hasDerivAt_impulseResponseRight hη.ne' Δt tᵢ s).deriv]; dsimp only [C]; ring
  have hd2 : HasDerivAt (deriv (impulseResponseRight η Δt tᵢ))
      (η * Real.exp (η * (t - tᵢ)) + C * (η * (η * Real.exp (η * (t - (tᵢ - Δt)))))) t := by
    rw [hderiv]
    exact (((((hasDerivAt_id' t).sub_const _).const_mul η).congr_deriv (by ring)).exp.congr_deriv
      (by ring)).add ((((((hasDerivAt_id' t).sub_const _).const_mul η).congr_deriv
        (by ring)).exp.const_mul η |>.const_mul C).congr_deriv (by ring))
  rw [hd2.deriv, hderiv]; ring

/-- Unit jump of the first derivative of the impulse response across `t = tᵢ`. -/
theorem impulseResponse_deriv_jump {η : ℝ} (hη : 0 < η) (Δt tᵢ : ℝ) :
    deriv (impulseResponseRight η Δt tᵢ) tᵢ - deriv (impulseResponseLeft η Δt tᵢ) tᵢ = 1 := by
  rw [(hasDerivAt_impulseResponseRight hη.ne' Δt tᵢ tᵢ).deriv,
    (hasDerivAt_impulseResponseLeft η Δt tᵢ tᵢ).deriv]
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

theorem deriv_impulseResponseLeft_sub_eq {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) (tᵢ : ℝ) :
    deriv (impulseResponseLeft η Δt tᵢ) (tᵢ - Δt) = -(1 / (Real.exp (η * Δt) + 1)) := by
  rw [(hasDerivAt_impulseResponseLeft η Δt tᵢ (tᵢ - Δt)).deriv,
    show 2 * η * Δt = 2 * (η * Δt) by ring, exp_two_mul_sub_one]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  field_simp [hη.ne', exp_sub_one_ne_zero hη hΔ, exp_add_one_ne_zero (η * Δt)]

theorem deriv_impulseResponseLeft_sub_neg {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) (tᵢ : ℝ) :
    deriv (impulseResponseLeft η Δt tᵢ) (tᵢ - Δt) < 0 := by
  rw [deriv_impulseResponseLeft_sub_eq hη hΔ tᵢ]
  linarith [one_div_pos.mpr (by positivity : 0 < Real.exp (η * Δt) + 1)]

theorem deriv_impulseResponseRight_add_eq {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) (tᵢ : ℝ) :
    deriv (impulseResponseRight η Δt tᵢ) (tᵢ + Δt) =
      Real.exp (η * Δt) / (Real.exp (η * Δt) + 1) := by
  rw [(hasDerivAt_impulseResponseRight hη.ne' Δt tᵢ (tᵢ + Δt)).deriv,
    show tᵢ + Δt - tᵢ = Δt by ring, show tᵢ + Δt - (tᵢ - Δt) = 2 * Δt by ring,
    show η * (2 * Δt) = 2 * (η * Δt) by ring, show 2 * η * Δt = 2 * (η * Δt) by ring,
    exp_two_mul_eq, show Real.exp (η * Δt) * Real.exp (η * Δt) - 1 =
      (Real.exp (η * Δt) - 1) * (Real.exp (η * Δt) + 1) by ring]
  field_simp [hη.ne', exp_sub_one_ne_zero hη hΔ, exp_add_one_ne_zero (η * Δt)]; ring

theorem deriv_impulseResponseRight_add_pos {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) (tᵢ : ℝ) :
    0 < deriv (impulseResponseRight η Δt tᵢ) (tᵢ + Δt) := by
  rw [deriv_impulseResponseRight_add_eq hη hΔ tᵢ]; positivity

theorem deriv_impulseResponseRight_add_eq_zero_center {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt)
    (tᵢ : ℝ) :
    deriv (impulseResponseRight η Δt tᵢ) (tᵢ + Δt) = deriv (impulseResponseRight η Δt 0) Δt := by
  rw [deriv_impulseResponseRight_add_eq hη hΔ tᵢ]
  simpa using (deriv_impulseResponseRight_add_eq hη hΔ 0).symm

private lemma hasWeakLineDerivOn_proj_int [Fintype V] {a b : ℝ}
    (proj : EuclideanSpace ℝ V →L[ℝ] ℝ) (U W : ℝ → EuclideanSpace ℝ V)
    (hW_int : IntegrableOn (fun t ↦ proj (W t)) (Ioo a b))
    (hW_ii : ∀ t ∈ Ioo a b, IntervalIntegrable W volume a t)
    (hI : ∀ t ∈ Icc a b, U t = U a + ∫ s in a..t, W s) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ proj (U t)) (fun t ↦ proj (W t)) 1 := by
  have hprim := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    (v := (1 : ℝ)) (proj (U a))).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hW_int)
  refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change proj (U a) + ∫ s in a..t, proj (W s) = proj (U t)
  rw [proj.intervalIntegral_comp_comm (hW_ii t ht), ← map_add, ← hI t (Ioo_subset_Icc_self ht)]

private lemma impulse_reconst_branch {a b η : ℝ} (hab : a ≤ b) (x v w φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ⊤ φ) (hode : ∀ t, deriv (deriv φ) t - η * deriv φ t = 0)
    (hx_cont : ContinuousOn x (Icc a b)) (hv_cont : ContinuousOn v (Icc a b))
    (hw_int : IntegrableOn w (Ioo a b))
    (hx_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ x v 1)
    (hv_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ v w 1) :
    ∫ t in a..b, (w t + η * v t) * φ t =
      (φ b * v b - φ a * v a) + η * (φ b * x b - φ a * x a) -
        (deriv φ b * x b - deriv φ a * x a) := by
  have hv_int : IntegrableOn v (Ioo a b) := (hv_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφd1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (hφ.of_le (by simp : (1 + 1 : ℕ∞ω) ≤ ⊤))).2.2
  have hibp1 := hx_weak.integral_deriv_smul_eq_sub hv_int hx_cont EventuallyEq.rfl hab hφ1
  have hibp2 := hv_weak.integral_deriv_smul_eq_sub hw_int hv_cont EventuallyEq.rfl hab hφ1
  have hibp3 := hx_weak.integral_deriv_smul_eq_sub hv_int hx_cont EventuallyEq.rfl hab hφd1
  simp only [smul_eq_mul] at hibp1 hibp2 hibp3
  have hw_ii : IntervalIntegrable (fun t ↦ φ t * w t) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) hab).mpr
      hw_int).continuousOn_mul hφ1.continuous.continuousOn
  have hv_ii : IntervalIntegrable (fun t ↦ φ t * v t) volume a b :=
    ((hφ1.continuous.continuousOn).mul hv_cont).intervalIntegrable_of_Icc hab
  have hode_int : (∫ t in a..b, deriv (deriv φ) t * x t) -
      η * ∫ t in a..b, deriv φ t * x t = 0 := by
    have hdx1 : IntervalIntegrable (fun t ↦ deriv (deriv φ) t * x t) volume a b :=
      ((hφd1.continuous_deriv le_rfl).continuousOn.mul hx_cont).intervalIntegrable_of_Icc hab
    have hdx2 : IntervalIntegrable (fun t ↦ η * (deriv φ t * x t)) volume a b :=
      (((hφ1.continuous_deriv le_rfl).continuousOn.mul hx_cont).const_smul
        η).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hdx1 hdx2,
      show (fun t : ℝ ↦ deriv (deriv φ) t * x t - η * (deriv φ t * x t)) = fun _ ↦ 0 from by
        ext t; linear_combination x t * hode t, intervalIntegral.integral_zero]
  rw [show (fun t ↦ (w t + η * v t) * φ t) = fun t ↦ φ t * w t + η * (φ t * v t) by ext t; ring,
    intervalIntegral.integral_add hw_ii (hv_ii.const_mul η), intervalIntegral.integral_const_mul]
  linear_combination hibp2 + η * hibp1 - hibp3 + hode_int

/-- **Adjoint integration-by-parts identity** for `X'' + η X' - Δ X = F` on `[tᵢ - Δt, tᵢ + Δt]`.
-/
theorem impulse_reconst_eq {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) {F : ℝ → EuclideanSpace ℝ V}
    (hF : IntegrableOn F (Ioo (tᵢ - Δt) (tᵢ + Δt)))
    {X Vdot : ℝ → EuclideanSpace ℝ V}
    (hsol : IsNetworkSolOn G η F (tᵢ - Δt) (tᵢ + Δt) X Vdot) (m : V) :
    ∫ t in (tᵢ - Δt)..(tᵢ + Δt), F t m * impulseResponse η Δt tᵢ t =
      X tᵢ m -
        (X (tᵢ + Δt) m * deriv (impulseResponseRight η Δt tᵢ) (tᵢ + Δt) -
          X (tᵢ - Δt) m * deriv (impulseResponseLeft η Δt tᵢ) (tᵢ - Δt)) -
        ∑ n : V, laplacianMatrix G m n *
          ∫ t in (tᵢ - Δt)..(tᵢ + Δt), X t n * impulseResponse η Δt tᵢ t := by
  let a := tᵢ - Δt; let b := tᵢ + Δt
  have hat : a ≤ tᵢ := by linarith
  have htb : tᵢ ≤ b := by linarith
  have hab : a ≤ b := hat.trans htb
  rw [isNetworkSolOn_def] at hsol; rcases hsol with ⟨hX, hV, hIx, hIv⟩
  let proj : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) m
  let x : ℝ → ℝ := fun t ↦ X t m; let v : ℝ → ℝ := fun t ↦ Vdot t m
  let w : ℝ → ℝ := fun t ↦ (laplacianToCLM G (X t) - η • Vdot t + F t) m
  have hx_cont : ContinuousOn x (Icc a b) := proj.continuous.comp_continuousOn hX
  have hv_cont : ContinuousOn v (Icc a b) := proj.continuous.comp_continuousOn hV
  have hv_int : IntegrableOn v (Ioo a b) := (hv_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hF_m : IntegrableOn (fun t ↦ F t m) (Ioo a b) := proj.integrable_comp hF
  have hw_int : IntegrableOn w (Ioo a b) := ((proj.continuous.comp_continuousOn
    (((laplacianToCLM G).continuous.comp_continuousOn hX).sub
      (ContinuousOn.const_smul hV η))).integrableOn_Icc.mono_set Ioo_subset_Icc_self).add hF_m
  have hx_weak := hasWeakLineDerivOn_proj_int proj X Vdot hv_int (fun t ht ↦
    (hV.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self ht))).intervalIntegrable) hIx
  have hv_weak := hasWeakLineDerivOn_proj_int proj Vdot
    (fun t ↦ laplacianToCLM G (X t) - η • Vdot t + F t) hw_int (fun t ht ↦
      ((((((laplacianToCLM G).continuous.comp_continuousOn hX).sub
        (ContinuousOn.const_smul hV η)).mono
          (uIcc_subset_Icc ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self ht))).intervalIntegrable).add
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) hab).2 hF).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))))) hIv
  have hsubL : Ioo a tᵢ ⊆ Ioo a b := Ioo_subset_Ioo le_rfl htb
  have hsubR : Ioo tᵢ b ⊆ Ioo a b := Ioo_subset_Ioo hat le_rfl
  have hL := impulse_reconst_branch hat x v w (impulseResponseLeft η Δt tᵢ)
    (contDiff_impulseResponseLeft η Δt tᵢ) (impulseResponseLeft_ode η Δt tᵢ)
    (hx_cont.mono (Icc_subset_Icc le_rfl htb)) (hv_cont.mono (Icc_subset_Icc le_rfl htb))
    (hw_int.mono_set hsubL) (hx_weak.mono hsubL) (hv_weak.mono hsubL)
  have hR := impulse_reconst_branch htb x v w (impulseResponseRight η Δt tᵢ)
    (contDiff_impulseResponseRight η Δt tᵢ) (impulseResponseRight_ode hη Δt tᵢ)
    (hx_cont.mono (Icc_subset_Icc hat le_rfl)) (hv_cont.mono (Icc_subset_Icc hat le_rfl))
    (hw_int.mono_set hsubR) (hx_weak.mono hsubR) (hv_weak.mono hsubR)
  have hL_eq := intervalIntegral.integral_congr (a := a) (b := tᵢ) (μ := volume)
    (f := fun t ↦ (w t + η * v t) * impulseResponseLeft η Δt tᵢ t)
    (g := fun t ↦ (w t + η * v t) * impulseResponse η Δt tᵢ t) fun t ht ↦ by
      rw [uIcc_of_le hat] at ht; dsimp only; rw [impulseResponse_eq_left_of_le ht.2]
  have hR_eq := intervalIntegral.integral_congr (a := tᵢ) (b := b) (μ := volume)
    (f := fun t ↦ (w t + η * v t) * impulseResponseRight η Δt tᵢ t)
    (g := fun t ↦ (w t + η * v t) * impulseResponse η Δt tᵢ t) fun t ht ↦ by
      rw [uIcc_of_le htb] at ht; dsimp only; rw [impulseResponse_eq_right_of_le ht.1]
  have hwv_ii : IntervalIntegrable (fun t ↦ (w t + η * v t) * impulseResponse η Δt tᵢ t)
      volume a b := (((intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) hab).mpr
    hw_int).add (((intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) hab).mpr
      hv_int).const_mul η)).mul_continuousOn (continuous_impulseResponse η Δt tᵢ).continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hwv_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hat, htb⟩)))
    (hwv_ii.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hat, htb⟩) right_mem_uIcc))
  rw [← hL_eq, ← hR_eq, hL, hR] at hsplit
  have hRHS : ∫ t in a..b, (w t + η * v t) * impulseResponse η Δt tᵢ t =
      x tᵢ - (x b * deriv (impulseResponseRight η Δt tᵢ) b -
        x a * deriv (impulseResponseLeft η Δt tᵢ) a) := by
    have hφLa := impulseResponseLeft_sub_self η Δt tᵢ
    have hφRb := impulseResponseRight_add_eq_zero hη Δt tᵢ
    have hφc := impulseResponseRight_at_center η Δt tᵢ
    have hjump := impulseResponse_deriv_jump hη Δt tᵢ
    linear_combination -hsplit + x tᵢ * hjump - (v tᵢ + η * x tᵢ) * hφc -
      (v a + η * x a) * hφLa + (v b + η * x b) * hφRb
  have hwv_expand : (fun t ↦ (w t + η * v t) * impulseResponse η Δt tᵢ t) =
      fun t ↦ (∑ n : V, laplacianMatrix G m n * (X t n * impulseResponse η Δt tᵢ t)) +
        F t m * impulseResponse η Δt tᵢ t := by
    ext t; have hlap : (laplacianToCLM G (X t) - η • Vdot t + F t) m + η * Vdot t m =
        (∑ n : V, laplacianMatrix G m n * X t n) + F t m := by
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        laplacianToCLM_apply, Matrix.mulVec, dotProduct]; ring
    dsimp only [w, v]; rw [hlap, add_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hF_ii : IntervalIntegrable (fun t ↦ F t m * impulseResponse η Δt tᵢ t) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) hab).mpr hF_m).mul_continuousOn
      (continuous_impulseResponse η Δt tᵢ).continuousOn
  have hX_ii : ∀ n : V, IntervalIntegrable (fun t ↦ X t n * impulseResponse η Δt tᵢ t)
      volume a b := fun n ↦
    (((PiLp.proj 2 (fun _ : V ↦ ℝ) n : EuclideanSpace ℝ V →L[ℝ] ℝ).continuous.comp_continuousOn
      hX).mul (continuous_impulseResponse η Δt tᵢ).continuousOn).intervalIntegrable_of_Icc hab
  have hsum_ii : IntervalIntegrable
      (fun t ↦ ∑ n : V, laplacianMatrix G m n * (X t n * impulseResponse η Δt tᵢ t))
      volume a b :=
    (continuousOn_finsetSum _ fun n _ ↦ continuousOn_const.mul
      (((PiLp.proj 2 (fun _ : V ↦ ℝ) n : EuclideanSpace ℝ V →L[ℝ] ℝ).continuous.comp_continuousOn
        hX).mul (continuous_impulseResponse η Δt tᵢ).continuousOn)).intervalIntegrable_of_Icc
      hab
  rw [hwv_expand, intervalIntegral.integral_add hsum_ii hF_ii,
    intervalIntegral.integral_finsetSum fun n _ ↦ (hX_ii n).const_mul _] at hRHS
  simp_rw [intervalIntegral.integral_const_mul] at hRHS
  exact eq_sub_of_add_eq' hRHS

theorem impulse_reconst_eq_of_memLp {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt)
    {F : ℝ → EuclideanSpace ℝ V} (hF : MemLp F 2 (volume.restrict (Ioo (tᵢ - Δt) (tᵢ + Δt))))
    {X Vdot : ℝ → EuclideanSpace ℝ V}
    (hsol : IsNetworkSolOn G η F (tᵢ - Δt) (tᵢ + Δt) X Vdot) (m : V) :
    ∫ t in (tᵢ - Δt)..(tᵢ + Δt), F t m * impulseResponse η Δt tᵢ t =
      X tᵢ m -
        (X (tᵢ + Δt) m * deriv (impulseResponseRight η Δt tᵢ) (tᵢ + Δt) -
          X (tᵢ - Δt) m * deriv (impulseResponseLeft η Δt tᵢ) (tᵢ - Δt)) -
        ∑ n : V, laplacianMatrix G m n *
          ∫ t in (tᵢ - Δt)..(tᵢ + Δt), X t n * impulseResponse η Δt tᵢ t :=
  impulse_reconst_eq hη hΔ (integrableOn_of_memLp hF) hsol m

end ImpulseResponse

/-! ### 2. Affine Quadrature, Small-Damping Limit, and Simpson Comparison -/

section AffineQuadrature

/-- Triangular affine approximation of the impulse response on `[a, b]`. -/
def affineImpulseResponse (a b t : ℝ) : ℝ :=
  if t ≤ (a + b) / 2 then -(t - a) / 2 else (t - b) / 2

theorem affineImpulseResponse_def (a b t : ℝ) :
    affineImpulseResponse a b t =
      if t ≤ (a + b) / 2 then -(t - a) / 2 else (t - b) / 2 := rfl

theorem affineImpulseResponse_eq_lt (a b t : ℝ) :
    affineImpulseResponse a b t =
      if t < (a + b) / 2 then -(t - a) / 2 else (t - b) / 2 := by
  rw [affineImpulseResponse_def]
  by_cases h₁ : t < (a + b) / 2
  · simp [h₁, h₁.le]
  · by_cases h₂ : t ≤ (a + b) / 2
    · have ht : t = (a + b) / 2 := le_antisymm h₂ (not_lt.mp h₁)
      subst ht; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h₁)]; ring
    · simp [h₁, h₂]

@[simp]
theorem affineImpulseResponse_mid (a b : ℝ) :
    affineImpulseResponse a b ((a + b) / 2) = -(b - a) / 4 := by
  rw [affineImpulseResponse_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; ring

theorem affineImpulseResponse_mid_sub_add (tᵢ Δt : ℝ) :
    affineImpulseResponse (tᵢ - Δt) (tᵢ + Δt) tᵢ = -Δt / 2 := by
  have h := affineImpulseResponse_mid (tᵢ - Δt) (tᵢ + Δt)
  rw [show ((tᵢ - Δt) + (tᵢ + Δt)) / 2 = tᵢ by ring] at h; linarith

theorem affineImpulseResponse_left_eq_zero {a b : ℝ} (hab : a ≤ b) :
    affineImpulseResponse a b a = 0 := by
  rw [affineImpulseResponse_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h)]; ring

theorem affineImpulseResponse_right_eq_zero {a b : ℝ} (hab : a ≤ b) :
    affineImpulseResponse a b b = 0 := by
  rw [affineImpulseResponse_def]
  by_cases h : b ≤ (a + b) / 2
  · have heq : a = b := by linarith
    subst heq; simp
  · simp [h]

theorem continuous_affineImpulseResponse (a b : ℝ) : Continuous (affineImpulseResponse a b) := by
  change Continuous fun t ↦ if t ≤ (a + b) / 2 then -(t - a) / 2 else (t - b) / 2
  exact ((continuous_id.sub continuous_const).neg.div_const 2).if_le
    ((continuous_id.sub continuous_const).div_const 2) continuous_id continuous_const
    fun t ht ↦ by simp only [Pi.neg_apply, Pi.sub_apply, id_eq]; linarith

private lemma tendsto_exp_mul_sub_one_div (c : ℝ) :
    Tendsto (fun η : ℝ ↦ (Real.exp (η * c) - 1) / η) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun η : ℝ ↦ Real.exp (η * c)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).exp
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)
  refine hsl.congr' (Eventually.of_forall fun η ↦ ?_)
  simp [slope_def_field, sub_zero]

/-- Small-damping limit `η → 0⁺` for the left branch `impulseResponseLeft`. -/
theorem tendsto_impulseResponseLeft_nhdsWithin {Δt : ℝ} (hΔ : 0 < Δt) (tᵢ t : ℝ) :
    Tendsto (fun η : ℝ ↦ impulseResponseLeft η Δt tᵢ t) (𝓝[>] 0)
      (𝓝 (-(t - (tᵢ - Δt)) / 2)) := by
  have hden : Tendsto (fun η : ℝ ↦ Real.exp (η * Δt) + 1) (𝓝[>] 0) (𝓝 2) := by
    have hcont : Continuous (fun η : ℝ ↦ Real.exp (η * Δt) + 1) :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).add continuous_const
    rw [show (2 : ℝ) = Real.exp (0 * Δt) + 1 by norm_num]
    exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hfactor : Tendsto (fun η : ℝ ↦ -(1 / (Real.exp (η * Δt) + 1))) (𝓝[>] 0)
      (𝓝 (-(1 / (2 : ℝ)))) :=
    (tendsto_const_nhds.div hden (by norm_num)).neg
  have hmul := hfactor.mul (tendsto_exp_mul_sub_one_div (t - (tᵢ - Δt)))
  rw [show -(1 / (2 : ℝ)) * (t - (tᵢ - Δt)) = -(t - (tᵢ - Δt)) / 2 by ring] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [impulseResponseLeft_def, show 2 * η * Δt = 2 * (η * Δt) by ring, exp_two_mul_sub_one]
  field_simp [hη.ne', exp_sub_one_ne_zero hη hΔ, exp_add_one_ne_zero (η * Δt)]

/-- Small-damping limit `η → 0⁺` for the right branch `impulseResponseRight`. -/
theorem tendsto_impulseResponseRight_nhdsWithin {Δt : ℝ} (hΔ : 0 < Δt) (tᵢ t : ℝ) :
    Tendsto (fun η : ℝ ↦ impulseResponseRight η Δt tᵢ t) (𝓝[>] 0)
      (𝓝 ((t - (tᵢ + Δt)) / 2)) := by
  have hsum := (tendsto_exp_mul_sub_one_div (t - tᵢ)).add
    (tendsto_impulseResponseLeft_nhdsWithin hΔ tᵢ t)
  rw [show (t - tᵢ) + -(t - (tᵢ - Δt)) / 2 = (t - (tᵢ + Δt)) / 2 by ring] at hsum
  simpa only [impulseResponseRight_def] using hsum

/-- Small-damping limit `η → 0⁺`: `impulseResponse` converges pointwise to the triangular
affine approximation `affineImpulseResponse`. -/
theorem tendsto_impulseResponse_nhdsWithin {Δt : ℝ} (hΔ : 0 < Δt) (tᵢ t : ℝ) :
    Tendsto (fun η : ℝ ↦ impulseResponse η Δt tᵢ t) (𝓝[>] 0)
      (𝓝 (affineImpulseResponse (tᵢ - Δt) (tᵢ + Δt) t)) := by
  have hmid : (tᵢ - Δt + (tᵢ + Δt)) / 2 = tᵢ := by ring
  by_cases ht : t < tᵢ
  · have hleft : affineImpulseResponse (tᵢ - Δt) (tᵢ + Δt) t = -(t - (tᵢ - Δt)) / 2 := by
      rw [affineImpulseResponse_def, hmid, ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
    rw [hleft]
    simpa [impulseResponse_def, ht] using tendsto_impulseResponseLeft_nhdsWithin hΔ tᵢ t
  · have hright : affineImpulseResponse (tᵢ - Δt) (tᵢ + Δt) t = (t - (tᵢ + Δt)) / 2 := by
      rw [affineImpulseResponse_eq_lt, hmid, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    rw [hright]
    simpa [impulseResponse_def, ht] using tendsto_impulseResponseRight_nhdsWithin hΔ tᵢ t

/-- Exact integration of degree `≤ 2` polynomials against the triangular affine impulse
response. -/
theorem own_numerical_scheme_exact {a b : ℝ} (hab : a < b) (α β γ : ℝ) :
    let g : ℝ → ℝ := fun t ↦ α * t ^ 2 + β * t + γ
    let tᵢ := (a + b) / 2
    ∫ t in a..b, g t * affineImpulseResponse a b t =
      ((g a + 10 * g tᵢ + g b) / 12) * affineImpulseResponse a b tᵢ * ((b - a) / 2) := by
  intro g tᵢ
  have hcont_g : Continuous g :=
    ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
      continuous_const
  have hii : IntervalIntegrable (fun t ↦ g t * affineImpulseResponse a b t) volume a b :=
    (hcont_g.mul (continuous_affineImpulseResponse a b)).intervalIntegrable a b
  have hat : a ≤ tᵢ := by dsimp only [tᵢ]; linarith
  have htb : tᵢ ≤ b := by dsimp only [tᵢ]; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hii.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hat, htb⟩)))
    (hii.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hat, htb⟩) right_mem_uIcc))
  let F₁ : ℝ → ℝ := fun t ↦
    -(1 / 2) * (α / 4 * t ^ 4 + (β - a * α) / 3 * t ^ 3 + (γ - β * a) / 2 * t ^ 2 - γ * a * t)
  let F₂ : ℝ → ℝ := fun t ↦
    (1 / 2) * (α / 4 * t ^ 4 + (β - b * α) / 3 * t ^ 3 + (γ - β * b) / 2 * t ^ 2 - γ * b * t)
  have hd1 : ∀ t ∈ uIcc a tᵢ, HasDerivAt F₁ (g t * (-(t - a) / 2)) t := fun t _ ↦
    ((((((hasDerivAt_pow 4 t).const_mul (α / 4)).add
      ((hasDerivAt_pow 3 t).const_mul ((β - a * α) / 3))).add
      ((hasDerivAt_pow 2 t).const_mul ((γ - β * a) / 2))).sub
      ((hasDerivAt_id t).const_mul (γ * a))).const_mul (-(1 / 2))).congr_deriv
      (by dsimp only [g]; ring)
  have hd2 : ∀ t ∈ uIcc tᵢ b, HasDerivAt F₂ (g t * ((t - b) / 2)) t := fun t _ ↦
    ((((((hasDerivAt_pow 4 t).const_mul (α / 4)).add
      ((hasDerivAt_pow 3 t).const_mul ((β - b * α) / 3))).add
      ((hasDerivAt_pow 2 t).const_mul ((γ - β * b) / 2))).sub
      ((hasDerivAt_id t).const_mul (γ * b))).const_mul (1 / 2)).congr_deriv
      (by dsimp only [g]; ring)
  have hI1 : ∫ t in a..tᵢ, g t * affineImpulseResponse a b t = F₁ tᵢ - F₁ a := by
    rw [intervalIntegral.integral_congr (f := fun t ↦ g t * affineImpulseResponse a b t)
      (g := fun t ↦ g t * (-(t - a) / 2)) fun t ht ↦ by
        rw [uIcc_of_le hat] at ht; dsimp only
        rw [affineImpulseResponse_def, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 ((hcont_g.mul
      ((continuous_id.sub continuous_const).neg.div_const 2)).intervalIntegrable a tᵢ)
  have hI2 : ∫ t in tᵢ..b, g t * affineImpulseResponse a b t = F₂ b - F₂ tᵢ := by
    rw [intervalIntegral.integral_congr (f := fun t ↦ g t * affineImpulseResponse a b t)
      (g := fun t ↦ g t * ((t - b) / 2)) fun t ht ↦ by
        rw [uIcc_of_le htb] at ht; dsimp only
        rw [affineImpulseResponse_eq_lt, ite_eq_right_iff.mpr fun h ↦ absurd ht.1 (not_le.mpr h)]]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      ((hcont_g.mul ((continuous_id.sub continuous_const).div_const 2)).intervalIntegrable tᵢ b)
  rw [← hsplit, hI1, hI2, affineImpulseResponse_mid]; dsimp only [F₁, F₂, g, tᵢ]; ring

theorem own_numerical_scheme_exact_poly {a b : ℝ} (hab : a < b) {g : ℝ[X]}
    (hg : g.natDegree ≤ 2) :
    let tᵢ := (a + b) / 2
    ∫ t in a..b, g.eval t * affineImpulseResponse a b t =
      ((g.eval a + 10 * g.eval tᵢ + g.eval b) / 12) * affineImpulseResponse a b tᵢ *
        ((b - a) / 2) := by
  have hdecomp : ∀ t : ℝ, g.eval t = g.coeff 2 * t ^ 2 + g.coeff 1 * t + g.coeff 0 := fun t ↦ by
    have hsum : g = ∑ i ∈ Finset.range 3, Polynomial.C (g.coeff i) * Polynomial.X ^ i := by
      ext i; rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hi
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg (not_lt.mp hi))
    conv_lhs => rw [hsum]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, pow_zero, mul_one, pow_one]; ring
  simp_rw [hdecomp]; exact own_numerical_scheme_exact hab (g.coeff 2) (g.coeff 1) (g.coeff 0)

/-- Composite Simpson approximation of `∫_a^b f(t) dt`. -/
def simpsonApprox (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ((f a + 4 * f ((a + b) / 2) + f b) / 6) * (b - a)

theorem simpsonApprox_def (f : ℝ → ℝ) (a b : ℝ) :
    simpsonApprox f a b = ((f a + 4 * f ((a + b) / 2) + f b) / 6) * (b - a) := rfl

/-- Exact integral vs. Simpson `4/3` bias on constant functions multiplied by the affine hat. -/
theorem simpson_vs_own_const (c tᵢ : ℝ) {Δt : ℝ} (hΔ : 0 < Δt) :
    (∫ t in (tᵢ - Δt)..(tᵢ + Δt), c * affineImpulseResponse (tᵢ - Δt) (tᵢ + Δt) t =
      c * (-Δt / 2) * Δt) ∧
      simpsonApprox (fun t ↦ c * affineImpulseResponse (tᵢ - Δt) (tᵢ + Δt) t)
          (tᵢ - Δt) (tᵢ + Δt) = (4 / 3 : ℝ) * c * (-Δt / 2) * Δt := by
  have hab : tᵢ - Δt < tᵢ + Δt := by linarith
  have hmid : ((tᵢ - Δt) + (tᵢ + Δt)) / 2 = tᵢ := by ring
  constructor
  · have hexact := own_numerical_scheme_exact hab 0 0 c
    simp only [zero_mul, zero_add] at hexact
    rw [hmid, affineImpulseResponse_mid_sub_add] at hexact; rw [hexact]; ring
  · rw [simpsonApprox_def, hmid, affineImpulseResponse_left_eq_zero hab.le,
      affineImpulseResponse_right_eq_zero hab.le, affineImpulseResponse_mid_sub_add]; ring

end AffineQuadrature

/-! ### 3. Localization Identity and Tridiagonal Toeplitz System -/

section LocalizationAndToeplitz

variable {V : Type*}

/-- Right-hand-side data `d_m^i` in the discrete impulse-response scheme. -/
def ownSchemeData (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η Δt tᵢ : ℝ) (x : ℝ → V → ℝ) (m : V) : ℝ :=
  x tᵢ m -
    (x (tᵢ + Δt) m * deriv (impulseResponseRight η Δt tᵢ) (tᵢ + Δt) -
      x (tᵢ - Δt) m * deriv (impulseResponseLeft η Δt tᵢ) (tᵢ - Δt)) -
    (Δt * impulseResponse η Δt tᵢ tᵢ / 12) *
      ∑ n : V, laplacianMatrix G m n * (x (tᵢ - Δt) n + 10 * x tᵢ n + x (tᵢ + Δt) n)

theorem ownSchemeData_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η Δt tᵢ : ℝ) (x : ℝ → V → ℝ) (m : V) :
    ownSchemeData G η Δt tᵢ x m =
      x tᵢ m -
        (x (tᵢ + Δt) m * deriv (impulseResponseRight η Δt tᵢ) (tᵢ + Δt) -
          x (tᵢ - Δt) m * deriv (impulseResponseLeft η Δt tᵢ) (tᵢ - Δt)) -
        (Δt * impulseResponse η Δt tᵢ tᵢ / 12) *
          ∑ n : V, laplacianMatrix G m n * (x (tᵢ - Δt) n + 10 * x tᵢ n + x (tᵢ + Δt) n) := rfl

/-- Discrete three-point impulse-response equation at time `tᵢ` and vertex `m`. -/
def IsOwnSchemeAt (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η Δt tᵢ : ℝ) (F x : ℝ → V → ℝ) (m : V) : Prop :=
  F (tᵢ - Δt) m + 10 * F tᵢ m + F (tᵢ + Δt) m =
    (12 / (Δt * impulseResponse η Δt tᵢ tᵢ)) * ownSchemeData G η Δt tᵢ x m

theorem isOwnSchemeAt_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η Δt tᵢ : ℝ) (F x : ℝ → V → ℝ) (m : V) :
    IsOwnSchemeAt G η Δt tᵢ F x m ↔
      F (tᵢ - Δt) m + 10 * F tᵢ m + F (tᵢ + Δt) m =
        (12 / (Δt * impulseResponse η Δt tᵢ tᵢ)) * ownSchemeData G η Δt tᵢ x m := Iff.rfl

/-- Bridge from the continuous adjoint identity `impulse_reconst_eq` to the discrete
three-point scheme `IsOwnSchemeAt` when the integrals are evaluated by the `(1, 10, 1)`
quadrature rule. -/
theorem isOwnSchemeAt_of_isNetworkSolOn {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt)
    {F : ℝ → EuclideanSpace ℝ V} (hF : IntegrableOn F (Ioo (tᵢ - Δt) (tᵢ + Δt)))
    {X Vdot : ℝ → EuclideanSpace ℝ V}
    (hsol : IsNetworkSolOn G η F (tᵢ - Δt) (tᵢ + Δt) X Vdot) (m : V)
    (hF_quad : ∫ t in (tᵢ - Δt)..(tᵢ + Δt), F t m * impulseResponse η Δt tᵢ t =
      ((F (tᵢ - Δt) m + 10 * F tᵢ m + F (tᵢ + Δt) m) / 12) *
        impulseResponse η Δt tᵢ tᵢ * Δt)
    (hX_quad : ∀ n : V, ∫ t in (tᵢ - Δt)..(tᵢ + Δt), X t n * impulseResponse η Δt tᵢ t =
      ((X (tᵢ - Δt) n + 10 * X tᵢ n + X (tᵢ + Δt) n) / 12) *
        impulseResponse η Δt tᵢ tᵢ * Δt) :
    IsOwnSchemeAt G η Δt tᵢ (fun t n ↦ F t n) (fun t n ↦ X t n) m := by
  have hrec := impulse_reconst_eq hη hΔ hF hsol m
  rw [hF_quad] at hrec
  simp_rw [hX_quad] at hrec
  have hφ0 : impulseResponse η Δt tᵢ tᵢ ≠ 0 := by
    rw [impulseResponse_eq_zero_center, sub_self]
    exact (impulseResponse_mid_neg hη hΔ).ne
  have hsum : (∑ n : V, laplacianMatrix G m n *
        (((X (tᵢ - Δt) n + 10 * X tᵢ n + X (tᵢ + Δt) n) / 12) *
          impulseResponse η Δt tᵢ tᵢ * Δt)) =
      (Δt * impulseResponse η Δt tᵢ tᵢ / 12) *
        ∑ n : V, laplacianMatrix G m n * (X (tᵢ - Δt) n + 10 * X tᵢ n + X (tᵢ + Δt) n) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
  rw [hsum] at hrec
  rw [isOwnSchemeAt_def, ownSchemeData_def]
  field_simp [hΔ.ne', hφ0]
  linear_combination 12 * hrec

/-- Vertex-wise localization attenuation factor `C_m` in `(0, 1)`. -/
def localizationFactor (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η Δt : ℝ) (m : V) : ℝ :=
  (1 + 12 * deriv (impulseResponseRight η Δt 0) Δt /
    (laplacianMatrix G m m * impulseResponse η Δt 0 0 * Δt))⁻¹

theorem localizationFactor_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η Δt : ℝ) (m : V) :
    localizationFactor G η Δt m =
      (1 + 12 * deriv (impulseResponseRight η Δt 0) Δt /
        (laplacianMatrix G m m * impulseResponse η Δt 0 0 * Δt))⁻¹ := rfl

private lemma localization_ratio_pos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) {m : V} (hm : 0 < G.degree m) :
    0 < 12 * deriv (impulseResponseRight η Δt 0) Δt /
      (laplacianMatrix G m m * impulseResponse η Δt 0 0 * Δt) := by
  have hderiv : 0 < deriv (impulseResponseRight η Δt 0) Δt := by
    simpa using deriv_impulseResponseRight_add_pos hη hΔ 0
  have hΔmm : laplacianMatrix G m m < 0 := by
    rw [laplacianMatrix_apply_self]; exact neg_lt_zero.mpr (Nat.cast_pos.mpr hm)
  exact div_pos (by positivity)
    (mul_pos (mul_pos_of_neg_of_neg hΔmm (impulseResponse_mid_neg hη hΔ)) hΔ)

theorem localizationFactor_pos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) {m : V}
    (hm : 0 < G.degree m) : 0 < localizationFactor G η Δt m := by
  rw [localizationFactor_def]; exact inv_pos.mpr (by linarith [localization_ratio_pos G hη hΔ hm])

theorem localizationFactor_lt_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) {m : V}
    (hm : 0 < G.degree m) : localizationFactor G η Δt m < 1 := by
  rw [localizationFactor_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [localization_ratio_pos G hη hΔ hm])

/-- The localization factor `C_m` lies strictly in `(0, 1)` for `0 < η`, `0 < Δt`, `0 < deg m`.
-/
theorem localizationFactor_mem_Ioo (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt : ℝ} (hη : 0 < η) (hΔ : 0 < Δt) {m : V} (hm : 0 < G.degree m) :
    0 < localizationFactor G η Δt m ∧ localizationFactor G η Δt m < 1 :=
  ⟨localizationFactor_pos G hη hΔ hm, localizationFactor_lt_one G hη hΔ hm⟩

/-- Active-vertex localization identity for an emerging disturbance at `t_{i+1}`. -/
theorem interpretation_active_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt)
    {F x : ℝ → V → ℝ} {m : V} (hm : 0 < G.degree m)
    (hscheme : IsOwnSchemeAt G η Δt tᵢ F x m)
    (hF_prev : F (tᵢ - Δt) m = 0) (hF_cur : F tᵢ m = 0)
    (hx_prev : ∀ n : V, x (tᵢ - Δt) n = 0) (hx_cur : ∀ n : V, x tᵢ n = 0) :
    x (tᵢ + Δt) m = localizationFactor G η Δt m *
      ((F (tᵢ + Δt) m + ∑ n ∈ Finset.univ.erase m, laplacianMatrix G m n * x (tᵢ + Δt) n) /
        (-laplacianMatrix G m m)) := by
  rw [isOwnSchemeAt_def, ownSchemeData_def, hF_prev, hF_cur, hx_cur m, hx_prev m] at hscheme
  have hsum : (∑ n : V, laplacianMatrix G m n * (x (tᵢ - Δt) n + 10 * x tᵢ n + x (tᵢ + Δt) n)) =
      laplacianMatrix G m m * x (tᵢ + Δt) m +
        ∑ n ∈ Finset.univ.erase m, laplacianMatrix G m n * x (tᵢ + Δt) n := by
    simp_rw [fun n : V ↦ show laplacianMatrix G m n *
        (x (tᵢ - Δt) n + 10 * x tᵢ n + x (tᵢ + Δt) n) =
        laplacianMatrix G m n * x (tᵢ + Δt) n from by rw [hx_prev n, hx_cur n]; ring]
    rw [← Finset.add_sum_erase Finset.univ (fun n ↦ laplacianMatrix G m n * x (tᵢ + Δt) n)
      (Finset.mem_univ m)]
  have hφ0 : impulseResponse η Δt tᵢ tᵢ = impulseResponse η Δt 0 0 := by
    rw [impulseResponse_eq_zero_center, sub_self]
  have hφ0_ne : impulseResponse η Δt 0 0 ≠ 0 := (impulseResponse_mid_neg hη hΔ).ne
  have hΔmm_ne : laplacianMatrix G m m ≠ 0 := by
    rw [laplacianMatrix_apply_self]; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
  have hden_ne : 1 + 12 * deriv (impulseResponseRight η Δt 0) Δt /
      (laplacianMatrix G m m * impulseResponse η Δt 0 0 * Δt) ≠ 0 :=
    (inv_pos.mp (localizationFactor_pos G hη hΔ hm)).ne'
  rw [hsum, deriv_impulseResponseRight_add_eq_zero_center hη hΔ tᵢ, hφ0] at hscheme
  have hcle : F (tᵢ + Δt) m +
        ∑ n ∈ Finset.univ.erase m, laplacianMatrix G m n * x (tᵢ + Δt) n =
      (-laplacianMatrix G m m) * (1 + 12 * deriv (impulseResponseRight η Δt 0) Δt /
        (laplacianMatrix G m m * impulseResponse η Δt 0 0 * Δt)) * x (tᵢ + Δt) m := by
    field_simp [hΔ.ne', hφ0_ne, hΔmm_ne] at hscheme ⊢; linear_combination hscheme
  rw [localizationFactor_def, hcle, mul_assoc (-laplacianMatrix G m m),
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr hΔmm_ne), ← mul_assoc, inv_mul_cancel₀ hden_ne,
    one_mul]

/-- Passive-vertex localization identity for an undisturbed vertex at `t_{i+1}`. -/
theorem interpretation_passive_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt)
    {F x : ℝ → V → ℝ} {m : V} (hm : 0 < G.degree m)
    (hscheme : IsOwnSchemeAt G η Δt tᵢ F x m)
    (hF_prev : F (tᵢ - Δt) m = 0) (hF_cur : F tᵢ m = 0) (hF_next : F (tᵢ + Δt) m = 0)
    (hx_prev : ∀ n : V, x (tᵢ - Δt) n = 0) (hx_cur : ∀ n : V, x tᵢ n = 0) :
    x (tᵢ + Δt) m = localizationFactor G η Δt m *
      ((∑ n ∈ Finset.univ.erase m, laplacianMatrix G m n * x (tᵢ + Δt) n) /
        (-laplacianMatrix G m m)) := by
  simpa [hF_next] using interpretation_active_eq G hη hΔ hm hscheme hF_prev hF_cur hx_prev hx_cur

theorem interpretation_passive_neighbor_avg (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η Δt tᵢ : ℝ} (hη : 0 < η) (hΔ : 0 < Δt)
    {F x : ℝ → V → ℝ} {m : V} (hm : 0 < G.degree m)
    (hscheme : IsOwnSchemeAt G η Δt tᵢ F x m)
    (hF_prev : F (tᵢ - Δt) m = 0) (hF_cur : F tᵢ m = 0) (hF_next : F (tᵢ + Δt) m = 0)
    (hx_prev : ∀ n : V, x (tᵢ - Δt) n = 0) (hx_cur : ∀ n : V, x tᵢ n = 0) :
    x (tᵢ + Δt) m = localizationFactor G η Δt m *
      ((∑ n ∈ G.neighborFinset m, x (tᵢ + Δt) n) / (G.degree m : ℝ)) := by
  have hpass :=
    interpretation_passive_eq G hη hΔ hm hscheme hF_prev hF_cur hF_next hx_prev hx_cur
  have hsum : ∑ n ∈ Finset.univ.erase m, laplacianMatrix G m n * x (tᵢ + Δt) n =
      ∑ n ∈ G.neighborFinset m, x (tᵢ + Δt) n := by
    have h1 : ∀ n ∈ Finset.univ.erase m, laplacianMatrix G m n * x (tᵢ + Δt) n =
        if n ∈ G.neighborFinset m then x (tᵢ + Δt) n else 0 := fun n hn ↦ by
      rw [laplacianMatrix_apply_ne G (Finset.mem_erase.mp hn).1.symm]
      by_cases hadj : G.Adj m n
      · simp [hadj, (SimpleGraph.mem_neighborFinset G m n).mpr hadj]
      · simp [hadj, mt (SimpleGraph.mem_neighborFinset G m n).mp hadj]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter,
      show (Finset.univ.erase m).filter (· ∈ G.neighborFinset m) = G.neighborFinset m from by
        ext n; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h.symm, h⟩⟩]
  rw [hpass, hsum, laplacianMatrix_apply_self, neg_neg]

/-- `M × M` tridiagonal Toeplitz matrix for the discrete disturbance system. -/
def tridiagToeplitzMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if i = j then if i.1 + 1 < M then 10 else 11
    else if |(i.1 : ℤ) - j.1| = 1 then 1 else 0

theorem tridiagToeplitzMatrix_def (M : ℕ) : tridiagToeplitzMatrix M = Matrix.of fun i j ↦
    if i = j then if i.1 + 1 < M then 10 else 11 else if |(i.1 : ℤ) - j.1| = 1 then 1 else 0 := rfl

theorem tridiagToeplitzMatrix_apply_diag_lt {M : ℕ} {i : Fin M} (hi : i.1 + 1 < M) :
    tridiagToeplitzMatrix M i i = 10 := by simp [tridiagToeplitzMatrix_def, hi]

theorem tridiagToeplitzMatrix_apply_diag_last {M : ℕ} {i : Fin M} (hi : i.1 + 1 = M) :
    tridiagToeplitzMatrix M i i = 11 := by simp [tridiagToeplitzMatrix_def, hi]

theorem tridiagToeplitzMatrix_apply_offDiag {M : ℕ} {i j : Fin M}
    (h : |(i.1 : ℤ) - j.1| = 1) : tridiagToeplitzMatrix M i j = 1 := by
  have hij : i ≠ j := fun heq ↦ by subst heq; simp at h
  simp [tridiagToeplitzMatrix_def, hij, h]

theorem tridiagToeplitzMatrix_apply_eq_zero {M : ℕ} {i j : Fin M} (hij : i ≠ j)
    (h : |(i.1 : ℤ) - j.1| ≠ 1) : tridiagToeplitzMatrix M i j = 0 := by
  simp [tridiagToeplitzMatrix_def, hij, h]

theorem isSymm_tridiagToeplitzMatrix (M : ℕ) : (tridiagToeplitzMatrix M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, tridiagToeplitzMatrix_def, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := fun h ↦ hij h.symm
    by_cases habs : |(j.1 : ℤ) - i.1| = 1
    · simp [hij, hji, habs, show |(i.1 : ℤ) - j.1| = 1 by rwa [abs_sub_comm]]
    · simp [hij, hji, habs, show |(i.1 : ℤ) - j.1| ≠ 1 from fun h ↦ habs (by rwa [abs_sub_comm])]

theorem isHermitian_tridiagToeplitzMatrix (M : ℕ) : (tridiagToeplitzMatrix M).IsHermitian :=
  isSymm_tridiagToeplitzMatrix M

private lemma abs_sub_fin_eq_one_iff {M : ℕ} (i j : Fin M) :
    |(i.1 : ℤ) - j.1| = 1 ↔ j.1 + 1 = i.1 ∨ j.1 = i.1 + 1 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

private lemma sum_fin_pred_eq {M : ℕ} (f : ℕ → ℝ) (i : Fin M) :
    (∑ j : Fin M, if j.1 + 1 = i.1 then f j.1 else 0) = if 0 < i.1 then f (i.1 - 1) else 0 := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · simp [hi0]
  · let j₀ : Fin M := ⟨i.1 - 1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hipos h), Finset.sum_eq_single j₀]
    · simp [j₀, Nat.sub_add_cancel hipos]
    · intro j _ hj; split_ifs with h
      · exact absurd (Fin.ext (by dsimp [j₀]; omega)) hj
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot

private lemma sum_fin_succ_eq {M : ℕ} (f : ℕ → ℝ) (i : Fin M) :
    (∑ j : Fin M, if j.1 = i.1 + 1 then f j.1 else 0) =
      if i.1 + 1 < M then f (i.1 + 1) else 0 := by
  by_cases hlt : i.1 + 1 < M
  · let j₁ : Fin M := ⟨i.1 + 1, hlt⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Finset.sum_eq_single j₁]
    · simp [j₁]
    · intro j _ hj; split_ifs with h
      · exact absurd (Fin.ext h) hj
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ j₁) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h
      · exact absurd (h ▸ j.isLt) hlt
      · rfl

theorem tridiagToeplitzMatrix_mulVec_eq_stencil {M : ℕ} (fExt : ℕ → ℝ)
    (hf0 : fExt 0 = 0) (hfM : fExt (M + 1) = fExt M) (i : Fin M) :
    (tridiagToeplitzMatrix M *ᵥ (fun k : Fin M ↦ fExt (k.1 + 1))) i =
      fExt i.1 + 10 * fExt (i.1 + 1) + fExt (i.1 + 2) := by
  have hmul : ∀ j : Fin M, tridiagToeplitzMatrix M i j * fExt (j.1 + 1) =
      (if j = i then (if i.1 + 1 < M then 10 * fExt (i.1 + 1) else 11 * fExt (i.1 + 1)) else 0) +
        (if j.1 + 1 = i.1 then fExt (j.1 + 1) else 0) +
        (if j.1 = i.1 + 1 then fExt (j.1 + 1) else 0) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [tridiagToeplitzMatrix_def]
    · have hij : i ≠ j := fun h ↦ hji h.symm
      by_cases hprev : j.1 + 1 = i.1
      · have hnext : j.1 ≠ i.1 + 1 := by omega
        have habs := (abs_sub_fin_eq_one_iff i j).mpr (Or.inl hprev)
        simp [tridiagToeplitzMatrix_def, hij, habs, hji, hprev, hnext]
      · by_cases hnext : j.1 = i.1 + 1
        · have habs := (abs_sub_fin_eq_one_iff i j).mpr (Or.inr hnext)
          have hprev' : i.1 + 1 + 1 ≠ i.1 := by omega
          rw [tridiagToeplitzMatrix_apply_offDiag habs, one_mul,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hji), hnext,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hprev'),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
        · have habs : |(i.1 : ℤ) - j.1| ≠ 1 := fun h ↦
            ((abs_sub_fin_eq_one_iff i j).mp h).elim hprev hnext
          simp [tridiagToeplitzMatrix_def, hij, habs, hji, hprev, hnext]
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ ↦ hmul j,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_pred_eq (fun k ↦ fExt (k + 1)) i, sum_fin_succ_eq (fun k ↦ fExt (k + 1)) i,
    show (if 0 < i.1 then fExt (i.1 - 1 + 1) else 0) = fExt i.1 from by
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos; · simp [hi0, hf0]
      · simp [hipos, Nat.sub_add_cancel hipos]]
  by_cases hlt : i.1 + 1 < M
  · simp [hlt]; ring
  · have his := i.isLt; have hlast : i.1 + 1 = M := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
      add_zero, show i.1 + 2 = M + 1 by omega, hfM, congrArg fExt hlast.symm]; ring

theorem offDiagRowSum_tridiagToeplitzMatrix_le {M : ℕ} (i : Fin M) :
    (tridiagToeplitzMatrix M).offDiagRowSum i ≤ if i.1 + 1 < M then 2 else 1 := by
  rw [Matrix.offDiagRowSum_def]
  have hbound : ∀ j ∈ Finset.univ.erase i, ‖tridiagToeplitzMatrix M i j‖ ≤
      (if j.1 + 1 = i.1 then (1 : ℝ) else 0) + (if j.1 = i.1 + 1 then (1 : ℝ) else 0) := by
    intro j hj; have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_cases habs : |(i.1 : ℤ) - j.1| = 1
    · rw [tridiagToeplitzMatrix_apply_offDiag habs, norm_one]
      rcases (abs_sub_fin_eq_one_iff i j).mp habs with h1 | h2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
      · have hite : (if j.1 = i.1 + 1 then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)
        rw [hite]; exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
    · rw [tridiagToeplitzMatrix_apply_eq_zero hij habs, norm_zero]; positivity
  have hsum_le : (∑ j ∈ Finset.univ.erase i, ‖tridiagToeplitzMatrix M i j‖) ≤
      (∑ j : Fin M, if j.1 + 1 = i.1 then (1 : ℝ) else 0) +
        (∑ j : Fin M, if j.1 = i.1 + 1 then (1 : ℝ) else 0) := by
    refine (Finset.sum_le_sum hbound).trans ?_; rw [Finset.sum_add_distrib]
    exact add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity)
  rw [sum_fin_pred_eq (fun _ ↦ (1 : ℝ)) i, sum_fin_succ_eq (fun _ ↦ (1 : ℝ)) i] at hsum_le
  refine hsum_le.trans ?_
  by_cases h0 : 0 < i.1 <;> by_cases hlt : i.1 + 1 < M <;> simp [h0, hlt]; norm_num

/-- Strict row diagonal-dominance margin of at least `8` for `tridiagToeplitzMatrix M`. -/
theorem rowDomMargin_tridiagToeplitzMatrix_ge_eight {M : ℕ} (i : Fin M) :
    8 ≤ (tridiagToeplitzMatrix M).rowDomMargin i := by
  rw [Matrix.rowDomMargin_def]; have hoff := offDiagRowSum_tridiagToeplitzMatrix_le i
  by_cases hlt : i.1 + 1 < M
  · simp only [hlt, ↓reduceIte] at hoff
    rw [tridiagToeplitzMatrix_apply_diag_lt hlt, Real.norm_ofNat]; linarith
  · simp only [hlt, ↓reduceIte] at hoff; have his := i.isLt
    rw [tridiagToeplitzMatrix_apply_diag_last (by omega), Real.norm_ofNat]; linarith

theorem isStrictlyRowDiagDominant_tridiagToeplitzMatrix (M : ℕ) :
    (tridiagToeplitzMatrix M).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 8)
    rowDomMargin_tridiagToeplitzMatrix_ge_eight

theorem det_tridiagToeplitzMatrix_ne_zero (M : ℕ) : (tridiagToeplitzMatrix M).det ≠ 0 :=
  (isStrictlyRowDiagDominant_tridiagToeplitzMatrix M).det_ne_zero

theorem isUnit_tridiagToeplitzMatrix (M : ℕ) : IsUnit (tridiagToeplitzMatrix M) :=
  (isStrictlyRowDiagDominant_tridiagToeplitzMatrix M).isUnit

theorem mulVec_bijective_tridiagToeplitzMatrix (M : ℕ) :
    Function.Bijective (tridiagToeplitzMatrix M).mulVec :=
  (isStrictlyRowDiagDominant_tridiagToeplitzMatrix M).mulVec_bijective

theorem norm_inv_mulVec_tridiagToeplitzMatrix_le (M : ℕ) (y : Fin M → ℝ) :
    ‖(tridiagToeplitzMatrix M)⁻¹ *ᵥ y‖ ≤ (1 / 8 : ℝ) * ‖y‖ := by
  simpa using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 8)
    rowDomMargin_tridiagToeplitzMatrix_ge_eight y

theorem posDef_tridiagToeplitzMatrix (M : ℕ) : (tridiagToeplitzMatrix M).PosDef := by
  refine (isHermitian_tridiagToeplitzMatrix M).posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ ?_) (isStrictlyRowDiagDominant_tridiagToeplitzMatrix M)
  have his := i.isLt
  by_cases hlt : i.1 + 1 < M
  · simp [tridiagToeplitzMatrix_apply_diag_lt hlt]
  · have hlast : i.1 + 1 = M := by omega
    simp [tridiagToeplitzMatrix_apply_diag_last hlast]

end LocalizationAndToeplitz

end Papers.arxiv_2411_05462

end
