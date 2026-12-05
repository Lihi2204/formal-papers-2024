module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwassi Anani, Mensah Folly-Gbetoula, "Exact
   solution to a class of problems for the Burgers' equation on bounded intervals",
   arXiv:2409.19240, https://arxiv.org/abs/2409.19240, DOI:
   https://doi.org/10.1016/j.padiff.2024.100977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19240/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.EndpointCorrection.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Example 2 (Part 1): Cole's Fourier Cosine Series and Initial Expansion (§3.2)

Formalizes the definitions, Hopf–Cole initial potential `(eq07)`, $O(n^{-4})$ Fourier cosine
coefficient decay, uniform series continuity, and $t = 0$ Fourier cosine expansion for Section 3.2
(`Anani_Folly_elsarticle-template-num_R1.tex`, L450–473) of Anani and Folly-Gbetoula
(`arXiv:2409.19240`).

## Main declarations

* `Papers.arxiv_2409_19240.coleTheta`, `Papers.arxiv_2409_19240.coleInitPotential`:
  exponent `θ(x) = (-1 + cos(π x)) / (2 a^2 π)` and initial potential `φ(x) = u₀ exp(θ(x))`.
* `Papers.arxiv_2409_19240.coleCosZero`, `Papers.arxiv_2409_19240.coleCosCoeff`,
  `Papers.arxiv_2409_19240.coleHeatNormalized`, `Papers.arxiv_2409_19240.coleHeatSeries`,
  `Papers.arxiv_2409_19240.coleBurgersSol`: Fourier cosine coefficients, heat potential series,
  and Cole's viscous Burgers solution `(eq33)`.
* `Papers.arxiv_2409_19240.hopfColeInitialPotential_coleInitData`: `(eq07)` verification.
* `Papers.arxiv_2409_19240.coleCosCoeff_decay`,
  `Papers.arxiv_2409_19240.summable_pow_mul_abs_coleCosCoeff`: $O(n^{-4})$ coefficient decay.
* `Papers.arxiv_2409_19240.coleHeatNormalized_at_zero`,
  `Papers.arxiv_2409_19240.coleHeatSeries_at_zero`: pointwise Fourier cosine expansion at `t = 0`.
-/

noncomputable section

@[expose] public section

namespace Papers.arxiv_2409_19240

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Initial potential, Fourier cosine coefficients, and series definitions -/

/-- Exponent `θ(ξ) = (-1 + cos(π ξ)) / (2 a^2 π)` in Example 2. -/
def coleTheta (a ξ : ℝ) : ℝ :=
  (-1 + Real.cos (Real.pi * ξ)) / (2 * a ^ 2 * Real.pi)

/-- Definitional unfolding of `coleTheta`. -/
theorem coleTheta_def (a : ℝ) :
    coleTheta a = fun ξ ↦ (-1 + Real.cos (Real.pi * ξ)) / (2 * a ^ 2 * Real.pi) := rfl

/-- Pointwise evaluation of `coleTheta`. -/
@[simp, grind =]
theorem coleTheta_apply (a ξ : ℝ) :
    coleTheta a ξ = (-1 + Real.cos (Real.pi * ξ)) / (2 * a ^ 2 * Real.pi) := rfl

/-- Hopf–Cole initial potential `φ(x) = u₀ exp(coleTheta a x)` in Example 2. -/
def coleInitPotential (a u₀ x : ℝ) : ℝ :=
  u₀ * Real.exp (coleTheta a x)

/-- Definitional unfolding of `coleInitPotential`. -/
theorem coleInitPotential_def (a u₀ : ℝ) :
    coleInitPotential a u₀ = fun x ↦ u₀ * Real.exp (coleTheta a x) := rfl

/-- Pointwise evaluation of `coleInitPotential`. -/
@[simp, grind =]
theorem coleInitPotential_apply (a u₀ x : ℝ) :
    coleInitPotential a u₀ x = u₀ * Real.exp (coleTheta a x) := rfl

/-- Zero-th Fourier cosine coefficient `c₀ = ∫₀¹ exp(coleTheta a x) dx`. -/
def coleCosZero (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp (coleTheta a x)

/-- Definitional unfolding of `coleCosZero`. -/
theorem coleCosZero_def (a : ℝ) :
    coleCosZero a = ∫ x in (0 : ℝ)..1, Real.exp (coleTheta a x) := rfl

/-- `n`-th Fourier cosine coefficient `cₙ = 2 ∫₀¹ exp(coleTheta a x) cos(n π x) dx`. -/
def coleCosCoeff (a : ℝ) (n : ℕ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, Real.exp (coleTheta a x) * Real.cos ((n : ℝ) * Real.pi * x)

/-- Definitional unfolding of `coleCosCoeff`. -/
theorem coleCosCoeff_def (a : ℝ) (n : ℕ) :
    coleCosCoeff a n =
      2 * ∫ x in (0 : ℝ)..1, Real.exp (coleTheta a x) * Real.cos ((n : ℝ) * Real.pi * x) := rfl

/-- Normalized spatial/temporal Cole cosine series (without the scalar `u₀` factor). -/
def coleHeatNormalized (a x t : ℝ) : ℝ :=
  coleCosZero a +
    ∑' n : ℕ,
      coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)

/-- Definitional unfolding of `coleHeatNormalized`. -/
theorem coleHeatNormalized_def (a : ℝ) :
    coleHeatNormalized a = fun x t ↦
      coleCosZero a +
        ∑' n : ℕ,
          coleCosCoeff a (n + 1) *
            Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
              Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := rfl

/-- Pointwise evaluation of `coleHeatNormalized`. -/
@[simp, grind =]
theorem coleHeatNormalized_apply (a x t : ℝ) :
    coleHeatNormalized a x t =
      coleCosZero a +
        ∑' n : ℕ,
          coleCosCoeff a (n + 1) *
            Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
              Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := rfl

/-- Cole heat potential series `u(x, t) = u₀ * coleHeatNormalized a x t`. -/
def coleHeatSeries (a u₀ x t : ℝ) : ℝ :=
  u₀ * coleHeatNormalized a x t

/-- Definitional unfolding of `coleHeatSeries`. -/
theorem coleHeatSeries_def (a u₀ : ℝ) :
    coleHeatSeries a u₀ = fun x t ↦ u₀ * coleHeatNormalized a x t := rfl

/-- Pointwise evaluation of `coleHeatSeries`. -/
@[simp, grind =]
theorem coleHeatSeries_apply (a u₀ x t : ℝ) :
    coleHeatSeries a u₀ x t = u₀ * coleHeatNormalized a x t := rfl

/-- Cole's infinite-series viscous Burgers solution `(eq33)` (`L463`):
`w(x, t) = 2 π a^2 (∑' n, (n+1) c_{n+1} exp(-(n+1)^2 π^2 a^2 t) sin((n+1)π x)) /`
`(c₀ + ∑' n, c_{n+1} exp(-(n+1)^2 π^2 a^2 t) cos((n+1)π x))`. -/
def coleBurgersSol (a x t : ℝ) : ℝ :=
  2 * Real.pi * a ^ 2 *
      (∑' n : ℕ,
        (((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
            Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x))) /
    coleHeatNormalized a x t

/-- Definitional unfolding of `coleBurgersSol`. -/
theorem coleBurgersSol_def (a : ℝ) :
    coleBurgersSol a = fun x t ↦
      2 * Real.pi * a ^ 2 *
          (∑' n : ℕ,
            (((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
              Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
                Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x))) /
        coleHeatNormalized a x t := rfl

/-- Pointwise evaluation of `coleBurgersSol`. -/
@[simp, grind =]
theorem coleBurgersSol_apply (a x t : ℝ) :
    coleBurgersSol a x t =
      2 * Real.pi * a ^ 2 *
          (∑' n : ℕ,
            (((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
              Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
                Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x))) /
        coleHeatNormalized a x t := rfl

/-! ### Initial potential `(eq07)` and Fourier cosine decay -/

/-- Verification of the initial potential formula `(eq07)` for Example 2 (`L458–460`). -/
theorem hopfColeInitialPotential_coleInitData {a : ℝ} (ha : a ≠ 0) (u₀ x : ℝ) :
    u₀ * Real.exp (-(1 / (2 * a ^ 2)) * ∫ y in (0 : ℝ)..x, Real.sin (Real.pi * y)) =
      coleInitPotential a u₀ x := by
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun z : ℝ ↦ -Real.cos (Real.pi * z) / Real.pi)
        (Real.sin (Real.pi * y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    exact (((Real.hasDerivAt_cos (Real.pi * y)).comp y h1).neg.div_const Real.pi).congr_deriv
      (by field_simp [Real.pi_ne_zero])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  rw [mul_zero, Real.cos_zero] at hftc
  rw [hftc, coleInitPotential_apply, coleTheta_apply]
  congr 2
  field_simp [ha, Real.pi_ne_zero]
  ring

private lemma coleTheta_periodic (a : ℝ) : Function.Periodic (coleTheta a) 2 := fun x ↦ by
  simp only [coleTheta_apply]
  rw [show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma coleTheta_even (a x : ℝ) : coleTheta a (-x) = coleTheta a x := by
  simp only [coleTheta_apply, mul_neg, Real.cos_neg]

private lemma contDiff_exp_coleTheta (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.exp (coleTheta a x)) := by
  simp_rw [coleTheta_apply]
  fun_prop

private lemma hasDerivAt_lin_mul (c x : ℝ) : HasDerivAt (fun z : ℝ ↦ c * z) c x := by
  simpa using (hasDerivAt_id x).const_mul c

/-- Spatial derivative of `coleTheta a`. -/
theorem hasDerivAt_coleTheta (a x : ℝ) :
    HasDerivAt (coleTheta a) (-Real.sin (Real.pi * x) / (2 * a ^ 2)) x :=
  ((((Real.hasDerivAt_cos (Real.pi * x)).comp x (hasDerivAt_lin_mul _ x)).const_add
    (-1)).div_const (2 * a ^ 2 * Real.pi)).congr_deriv (by field_simp [Real.pi_ne_zero])

private lemma integral_mul_trig_eq {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') {n : ℕ} (hn : 1 ≤ n) :
    ((∫ x in (0 : ℝ)..1, g x * Real.cos ((n : ℝ) * Real.pi * x)) =
      -(1 / ((n : ℝ) * Real.pi)) * ∫ x in (0 : ℝ)..1, g' x * Real.sin ((n : ℝ) * Real.pi * x)) ∧
    (g 0 = 0 → g 1 = 0 →
      (∫ x in (0 : ℝ)..1, g x * Real.sin ((n : ℝ) * Real.pi * x)) =
        (1 / ((n : ℝ) * Real.pi)) *
          ∫ x in (0 : ℝ)..1, g' x * Real.cos ((n : ℝ) * Real.pi * x)) := by
  have hnp : (n : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_pos.mpr hn).ne' Real.pi_ne_zero
  constructor
  · have hcos : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z ↦ Real.sin ((n : ℝ) * Real.pi * z) / ((n : ℝ) * Real.pi))
          (Real.cos ((n : ℝ) * Real.pi * x)) x := fun x _ ↦
      (((Real.hasDerivAt_sin _).comp x (hasDerivAt_lin_mul _ x)).div_const _).congr_deriv
        (by field_simp [hnp])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hg x) hcos
      (hg'.intervalIntegrable 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have heq : (∫ x in (0 : ℝ)..1, g' x * (Real.sin ((n : ℝ) * Real.pi * x) /
        ((n : ℝ) * Real.pi))) = (1 / ((n : ℝ) * Real.pi)) *
        ∫ x in (0 : ℝ)..1, g' x * Real.sin ((n : ℝ) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [mul_one, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero] at hibp
    simp only [zero_div, mul_zero, sub_zero, zero_sub] at hibp
    rw [hibp, heq]
    ring
  · intro hg0 hg1
    have hsin : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z ↦ -Real.cos ((n : ℝ) * Real.pi * z) / ((n : ℝ) * Real.pi))
          (Real.sin ((n : ℝ) * Real.pi * x)) x := fun x _ ↦
      ((((Real.hasDerivAt_cos _).comp x (hasDerivAt_lin_mul _ x)).neg).div_const _).congr_deriv
        (by field_simp [hnp])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hg x) hsin
      (hg'.intervalIntegrable 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have heq : (∫ x in (0 : ℝ)..1, g' x * (-Real.cos ((n : ℝ) * Real.pi * x) /
        ((n : ℝ) * Real.pi))) = -(1 / ((n : ℝ) * Real.pi)) *
        ∫ x in (0 : ℝ)..1, g' x * Real.cos ((n : ℝ) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hg1, hg0, zero_mul, zero_mul, sub_zero] at hibp
    rw [hibp, heq]
    ring

private lemma hasDerivAt_higher_exp_coleTheta (a : ℝ) :
    ∃ g₁ g₂ g₃ g₄ : ℝ → ℝ, Continuous g₁ ∧ Continuous g₂ ∧ Continuous g₃ ∧ Continuous g₄ ∧
      (∀ x, HasDerivAt (fun z ↦ Real.exp (coleTheta a z)) (g₁ x) x) ∧
      (∀ x, HasDerivAt g₁ (g₂ x) x) ∧ (∀ x, HasDerivAt g₂ (g₃ x) x) ∧
      (∀ x, HasDerivAt g₃ (g₄ x) x) ∧ g₁ 0 = 0 ∧ g₁ 1 = 0 ∧ g₃ 0 = 0 ∧ g₃ 1 = 0 := by
  set E : ℝ → ℝ := fun x ↦ Real.exp (coleTheta a x)
  set c : ℝ := -(1 / (2 * a ^ 2))
  set S : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  set C : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * x)
  have hE : ∀ x, HasDerivAt E (E x * c * S x) x := fun x ↦
    ((hasDerivAt_coleTheta a x).exp).congr_deriv (by dsimp [E, c, S]; ring)
  have hS : ∀ x, HasDerivAt S (Real.pi * C x) x := fun x ↦
    ((Real.hasDerivAt_sin (Real.pi * x)).comp x (hasDerivAt_lin_mul _ x)).congr_deriv
      (by dsimp [C]; ring)
  have hC : ∀ x, HasDerivAt C (-Real.pi * S x) x := fun x ↦
    ((Real.hasDerivAt_cos (Real.pi * x)).comp x (hasDerivAt_lin_mul _ x)).congr_deriv
      (by dsimp [S]; ring)
  let g₁ : ℝ → ℝ := fun x ↦ E x * (c * S x)
  let g₂ : ℝ → ℝ := fun x ↦ E x * (c ^ 2 * S x ^ 2 + c * Real.pi * C x)
  let g₃ : ℝ → ℝ := fun x ↦
    E x * S x * (c ^ 3 * S x ^ 2 + 3 * c ^ 2 * Real.pi * C x - c * Real.pi ^ 2)
  let g₄ : ℝ → ℝ := fun x ↦
    E x * (c * S x ^ 2 + Real.pi * C x) *
        (c ^ 3 * S x ^ 2 + 3 * c ^ 2 * Real.pi * C x - c * Real.pi ^ 2) +
      E x * S x * (2 * c ^ 3 * Real.pi * S x * C x - 3 * c ^ 2 * Real.pi ^ 2 * S x)
  have hg₁_cont : Continuous g₁ := by
    dsimp [g₁, E, S, coleTheta]; fun_prop
  have hg₂_cont : Continuous g₂ := by
    dsimp [g₂, E, S, C, coleTheta]; fun_prop
  have hg₃_cont : Continuous g₃ := by
    dsimp [g₃, E, S, C, coleTheta]; fun_prop
  have hg₄_cont : Continuous g₄ := by
    dsimp [g₄, E, S, C, coleTheta]; fun_prop
  refine ⟨g₁, g₂, g₃, g₄, hg₁_cont, hg₂_cont, hg₃_cont, hg₄_cont,
    fun x ↦ (hE x).congr_deriv (by dsimp [g₁]; ring),
    fun x ↦ ((hE x).mul ((hS x).const_mul c)).congr_deriv (by dsimp [g₂]; ring), ?_, ?_,
    by simp [g₁, S], by simp [g₁, S], by simp [g₃, S], by simp [g₃, S]⟩
  · intro x
    have hd_r : HasDerivAt (fun z ↦ c ^ 2 * S z ^ 2 + c * Real.pi * C z)
        (2 * c ^ 2 * Real.pi * S x * C x - c * Real.pi ^ 2 * S x) x :=
      ((((hS x).pow 2).const_mul (c ^ 2)).add
        ((hC x).const_mul (c * Real.pi))).congr_deriv (by ring)
    exact ((hE x).mul hd_r).congr_deriv (by dsimp [g₃]; ring)
  · intro x
    have hd_l : HasDerivAt (fun z ↦ E z * S z) (E x * (c * S x ^ 2 + Real.pi * C x)) x :=
      ((hE x).mul (hS x)).congr_deriv (by ring)
    have hd_r : HasDerivAt
        (fun z ↦ c ^ 3 * S z ^ 2 + 3 * c ^ 2 * Real.pi * C z - c * Real.pi ^ 2)
        (2 * c ^ 3 * Real.pi * S x * C x - 3 * c ^ 2 * Real.pi ^ 2 * S x) x :=
      (((((hS x).pow 2).const_mul (c ^ 3)).add
        ((hC x).const_mul (3 * c ^ 2 * Real.pi))).sub_const (c * Real.pi ^ 2)).congr_deriv
        (by ring)
    exact (hd_l.mul hd_r).congr_deriv (by dsimp [g₄])

/-- `O(n^{-4})` decay for `coleCosCoeff a n` (`n ≥ 1`), obtained by integrating by parts four times
on `[0, 1]` using `sin(n π * 0) = sin(n π * 1) = 0` and vanishing odd derivatives of
`exp(coleTheta a x)` at `0` and `1`. -/
theorem coleCosCoeff_decay (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |coleCosCoeff a n| ≤ C / (n : ℝ) ^ 4 := by
  obtain ⟨g₁, g₂, g₃, g₄, hg₁c, hg₂c, hg₃c, hg₄c, hf', hg₁, hg₂, hg₃, hg₁0, hg₁1, hg₃0, hg₃1⟩ :=
    hasDerivAt_higher_exp_coleTheta a
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hg₄c.continuousOn
  refine ⟨2 * max M 0 / Real.pi ^ 4, by positivity, fun n hn ↦ ?_⟩
  have h1 := (integral_mul_trig_eq hf' hg₁c hn).1
  have h2 := (integral_mul_trig_eq hg₁ hg₂c hn).2 hg₁0 hg₁1
  have h3 := (integral_mul_trig_eq hg₂ hg₃c hn).1
  have h4 := (integral_mul_trig_eq hg₃ hg₄c hn).2 hg₃0 hg₃1
  have hcoeff_eq : coleCosCoeff a n = (2 / ((n : ℝ) * Real.pi) ^ 4) *
      ∫ x in (0 : ℝ)..1, g₄ x * Real.cos ((n : ℝ) * Real.pi * x) := by
    rw [coleCosCoeff_def, h1, h2, h3, h4]; ring
  have hint_bd : |∫ x in (0 : ℝ)..1, g₄ x * Real.cos ((n : ℝ) * Real.pi * x)| ≤ max M 0 := by
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x ↦ g₄ x * Real.cos ((n : ℝ) * Real.pi * x)) (C := max M 0) fun x hx ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hdg : |g₄ x| ≤ max M 0 :=
        (Real.norm_eq_abs _ ▸ hM x (Set.Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
      simpa only [mul_one] using mul_le_mul hdg (Real.abs_cos_le_one _)
        (abs_nonneg _) (le_max_right _ _)
    simpa [sub_zero, abs_one, mul_one, Real.norm_eq_abs] using hnb
  rw [hcoeff_eq, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 / ((n : ℝ) * Real.pi) ^ 4 * |∫ x in (0 : ℝ)..1, g₄ x * Real.cos ((n : ℝ) * Real.pi * x)|
      ≤ 2 / ((n : ℝ) * Real.pi) ^ 4 * max M 0 := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (2 * max M 0 / Real.pi ^ 4) / (n : ℝ) ^ 4 := by rw [mul_pow]; ring

/-- For `k ≤ 2`, the weighted series `n ↦ (n+1)^k * |coleCosCoeff a (n+1)|` is summable. -/
theorem summable_pow_mul_abs_coleCosCoeff (a : ℝ) {k : ℕ} (hk : k ≤ 2) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)|) := by
  obtain ⟨C, _, hdec⟩ := coleCosCoeff_decay a
  have hp4 : Summable (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective).mul_left C |>.congr fun n ↦ by dsimp [Function.comp]; ring
  refine hp4.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)|
      ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (C / ((n + 1 : ℕ) : ℝ) ^ 4) :=
        mul_le_mul (pow_le_pow_right₀ hn_ge1 hk) (hdec (n + 1) (Nat.succ_pos n))
          (abs_nonneg _) (by positivity)
    _ = C / ((n + 1 : ℕ) : ℝ) ^ 2 := by field_simp [hpos]

private lemma periodic_mod_two_mem_Icc (x : ℝ) : x - 2 * ↑⌊x / 2⌋ ∈ Set.Icc (0 : ℝ) 2 := by
  have h1 : 0 ≤ x / 2 - ⌊x / 2⌋ := Int.fract_nonneg (x / 2)
  have h2 : x / 2 - ⌊x / 2⌋ < 1 := Int.fract_lt_one (x / 2)
  constructor <;> linarith

private lemma realFourierSinCoeff_exp_coleTheta_eq_zero (a : ℝ) (n : ℕ) :
    FourierSeries.realFourierSinCoeff 2 (fun x ↦ Real.exp (coleTheta a x)) n = 0 := by
  rw [FourierSeries.realFourierSinCoeff_def]
  set f : ℝ → ℝ := fun x ↦ Real.exp (coleTheta a x) * Real.sin (FourierSeries.fourierFreq 2 n * x)
  have hf_cont : Continuous f := (contDiff_exp_coleTheta a).continuous.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hper : Function.Periodic f 2 := fun x ↦ by
    change Real.exp (coleTheta a (x + 2)) * Real.sin (FourierSeries.fourierFreq 2 n * (x + 2)) = f x
    rw [coleTheta_periodic a x, show FourierSeries.fourierFreq 2 n * (x + 2) =
        FourierSeries.fourierFreq 2 n * x + (n : ℕ) * (2 * Real.pi) by
      rw [FourierSeries.fourierFreq_def]; ring, Real.sin_add_nat_mul_two_pi]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-1)
  simp only [zero_add, show (-1 : ℝ) + 2 = 1 by norm_num] at hshift
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (-1) 0 (μ := volume))
    (hf_cont.intervalIntegrable 0 1 (μ := volume))
  have hcomp : (∫ x in (-1 : ℝ)..0, f x) = -∫ x in (0 : ℝ)..1, f x := by
    have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (0 : ℝ)) (f := f)
    have hodd : ∀ x, f (-x) = -f x := fun x ↦ by
      change Real.exp (coleTheta a (-x)) * Real.sin (FourierSeries.fourierFreq 2 n * (-x)) = -f x
      rw [coleTheta_even a x, mul_neg, Real.sin_neg]; ring
    simp only [neg_neg, neg_zero] at hc
    simp_rw [hodd, intervalIntegral.integral_neg] at hc
    linarith
  have hzero : ∫ x in (0 : ℝ)..2, f x = 0 := by linarith
  change (2 / 2) * ∫ x in (0 : ℝ)..2, f x = 0
  rw [hzero, mul_zero]

private lemma realFourierCosCoeff_exp_coleTheta_eq (a : ℝ) (n : ℕ) :
    (if n = 0 then FourierSeries.realFourierCosCoeff 2 (fun x ↦ Real.exp (coleTheta a x)) 0 / 2
      else FourierSeries.realFourierCosCoeff 2 (fun x ↦ Real.exp (coleTheta a x)) n) =
      (if n = 0 then coleCosZero a else coleCosCoeff a n) := by
  set g : ℕ → ℝ → ℝ := fun k x ↦ Real.exp (coleTheta a x) * Real.cos ((k : ℝ) * Real.pi * x)
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦ (contDiff_exp_coleTheta a).continuous.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hint_eq : ∀ k : ℕ, ∫ x in (0 : ℝ)..2, g k x = 2 * ∫ x in (0 : ℝ)..1, g k x := fun k ↦ by
    have hper : Function.Periodic (g k) 2 := fun x ↦ by
      change Real.exp (coleTheta a (x + 2)) * Real.cos ((k : ℝ) * Real.pi * (x + 2)) = g k x
      rw [coleTheta_periodic a x, show (k : ℝ) * Real.pi * (x + 2) =
          (k : ℝ) * Real.pi * x + (k : ℕ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
    have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-1)
    simp only [zero_add, show (-1 : ℝ) + 2 = 1 by norm_num] at hshift
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont k).intervalIntegrable (-1) 0 (μ := volume))
      ((hg_cont k).intervalIntegrable 0 1 (μ := volume))
    have hneg : ∫ x in (-1 : ℝ)..0, g k x = ∫ x in (0 : ℝ)..1, g k x := by
      have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (0 : ℝ)) (f := g k)
      have heven : ∀ x, g k (-x) = g k x := fun x ↦ by
        change Real.exp (coleTheta a (-x)) * Real.cos ((k : ℝ) * Real.pi * (-x)) = g k x
        rw [coleTheta_even a x, mul_neg, Real.cos_neg]
      simp only [neg_neg, neg_zero] at hc
      simp_rw [heven] at hc
      exact hc
    linarith
  split_ifs with hn
  · subst hn
    rw [FourierSeries.realFourierCosCoeff_def, coleCosZero_def]
    simp only [FourierSeries.fourierFreq_zero, zero_mul, Real.cos_zero, mul_one]
    have h0 := hint_eq 0
    simp only [g, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
    rw [h0]; ring
  · rw [FourierSeries.realFourierCosCoeff_def, coleCosCoeff_def,
      show FourierSeries.fourierFreq 2 n = (n : ℝ) * Real.pi by
        rw [FourierSeries.fourierFreq_def]; ring]
    have hn_eq := hint_eq n
    change ∫ x in (0 : ℝ)..2, Real.exp (coleTheta a x) * Real.cos ((n : ℝ) * Real.pi * x) =
      2 * ∫ x in (0 : ℝ)..1, Real.exp (coleTheta a x) * Real.cos ((n : ℝ) * Real.pi * x) at hn_eq
    rw [hn_eq]; ring

/-- Spatial `2`-periodicity of `coleHeatNormalized a · t`. -/
theorem coleHeatNormalized_periodic (a t : ℝ) :
    Function.Periodic (fun y ↦ coleHeatNormalized a y t) 2 := fun y ↦ by
  simp only [coleHeatNormalized_apply]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [show ((n + 1 : ℕ) : ℝ) * Real.pi * (y + 2) =
      ((n + 1 : ℕ) : ℝ) * Real.pi * y + (n + 1 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

/-- Joint continuity of `(x, t) ↦ coleHeatNormalized a x (max t 0)` on `ℝ × ℝ`. -/
theorem coleHeatNormalized_continuous_strip (a : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ coleHeatNormalized a p.1 (max p.2 0)) := by
  simp_rw [coleHeatNormalized_apply]
  refine continuous_const.add (continuous_tsum (fun n ↦ by fun_prop)
    (summable_pow_mul_abs_coleCosCoeff a (k := 0) (Nat.zero_le 2)) fun n p ↦ ?_)
  change |coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * max p.2 0)) *
    Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * p.1)| ≤ _
  rw [pow_zero, one_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * max p.2 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hcos := Real.abs_cos_le_one (((n + 1 : ℕ) : ℝ) * Real.pi * p.1)
  have hprod : |coleCosCoeff a (n + 1)| *
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * max p.2 0)) ≤
      |coleCosCoeff a (n + 1)| :=
    mul_le_of_le_one_right (abs_nonneg _) hexp
  exact (mul_le_mul hprod hcos (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)

/-- Full Fourier cosine series identity at `t = 0`:
`coleCosZero a + ∑' n, coleCosCoeff a (n + 1) * cos((n + 1) π x) = exp(coleTheta a x)`
for every `x : ℝ`. -/
theorem coleHeatNormalized_at_zero (a x : ℝ) :
    coleHeatNormalized a x 0 = Real.exp (coleTheta a x) := by
  have hpoint : ∀ z ∈ Set.Ioo (0 : ℝ) 2,
      coleHeatNormalized a z 0 = Real.exp (coleTheta a z) := fun z hz ↦ by
    have hsumz : Summable (fun n : ℕ ↦
        coleCosCoeff a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * z)) := by
      refine (summable_pow_mul_abs_coleCosCoeff a (k := 0) (Nat.zero_le 2)).of_norm_bounded
        fun n ↦ ?_
      rw [pow_zero, one_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have ht' : Tendsto (fun N : ℕ ↦
        FourierSeries.realFourierPartialSum 2 (fun y ↦ Real.exp (coleTheta a y)) N z)
        atTop (nhds (coleHeatNormalized a z 0)) := by
      have hpartz : ∀ N : ℕ,
          FourierSeries.realFourierPartialSum 2 (fun y ↦ Real.exp (coleTheta a y)) N z =
            coleCosZero a + ∑ n ∈ Finset.range N,
              coleCosCoeff a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * z) := fun N ↦ by
        rw [FourierSeries.realFourierPartialSum_def]
        have h0 := realFourierCosCoeff_exp_coleTheta_eq a 0
        simp only [↓reduceIte] at h0
        rw [h0]
        congr 1
        have hIcc : Finset.Icc 1 N = Finset.image (· + 1) (Finset.range N) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨hm1, hmN⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩
        rw [hIcc, Finset.sum_image (fun _ _ _ _ hij ↦ Nat.succ.inj hij)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hcn := realFourierCosCoeff_exp_coleTheta_eq a (n + 1)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcn
        rw [hcn, realFourierSinCoeff_exp_coleTheta_eq_zero, zero_mul, add_zero,
          show FourierSeries.fourierFreq 2 (n + 1) = ((n + 1 : ℕ) : ℝ) * Real.pi by
            rw [FourierSeries.fourierFreq_def]; ring]
      simp_rw [hpartz]
      simpa [coleHeatNormalized_apply] using tendsto_const_nhds.add hsumz.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique ht' (FourierSeries.tendsto_realFourierPartialSum_of_contDiff
      zero_lt_two ((contDiff_exp_coleTheta a).of_le (by norm_num)) hz)
  have hcont_series : Continuous (fun z ↦ coleHeatNormalized a z 0) :=
    ((coleHeatNormalized_continuous_strip a).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)))).congr fun z ↦ by
      dsimp [Function.comp]
      rw [max_eq_right le_rfl]
  have hper_series : Function.Periodic (fun z ↦ coleHeatNormalized a z 0) 2 :=
    coleHeatNormalized_periodic a 0
  have hIcc : Set.EqOn (fun z ↦ coleHeatNormalized a z 0) (fun z ↦ Real.exp (coleTheta a z))
      (Set.Icc 0 2) := fun z hz ↦ Set.EqOn.closure hpoint hcont_series
    (contDiff_exp_coleTheta a).continuous ((closure_Ioo (by norm_num : (0 : ℝ) ≠ 2)) ▸ hz)
  have hper_exp : Function.Periodic (fun z ↦ Real.exp (coleTheta a z)) 2 := fun z ↦ by
    change Real.exp (coleTheta a (z + 2)) = Real.exp (coleTheta a z)
    rw [coleTheta_periodic a z]
  have hper1 := hper_series.sub_int_mul_eq (n := ⌊x / 2⌋) (x := x)
  have hper2 := hper_exp.sub_int_mul_eq (n := ⌊x / 2⌋) (x := x)
  rw [show (⌊x / 2⌋ : ℝ) * 2 = 2 * ↑⌊x / 2⌋ by ring] at hper1 hper2
  rw [← hper1, ← hper2]
  exact hIcc (periodic_mod_two_mem_Icc x)

/-- At `t = 0`, `coleHeatSeries a u₀ x 0 = coleInitPotential a u₀ x` for all `x : ℝ`. -/
theorem coleHeatSeries_at_zero (a u₀ x : ℝ) :
    coleHeatSeries a u₀ x 0 = coleInitPotential a u₀ x := by
  rw [coleHeatSeries_apply, coleHeatNormalized_at_zero, coleInitPotential_apply]

end Papers.arxiv_2409_19240
