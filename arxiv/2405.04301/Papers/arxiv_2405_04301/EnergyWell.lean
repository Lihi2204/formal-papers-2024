module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04301.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Half-Angle Reduction, First Integrals, Energy Wells, and Turning Points

Half-angle change of variables $u(\tau) = \sqrt{\varphi(2\tau)}$, conserved first integrals,
strict convexity and boundary limits of the energy wells $E_\gamma$ and $\bar{E}_\gamma$,
unique critical points $u_\gamma$, minimum energies $E_\gamma^*$ and $\bar{E}_\gamma^*$,
turning points $u_- < u_\gamma < u_+$, joint continuity, and Lemma 2.1 for `arXiv:2405.04301v1`
under standard Lean axioms.

## Main declarations

* `IsHalfAngleSol`, `IsHalfAngleWeightedSol`, `weightedHoroMinkowski_ode_iff_halfAngle_ode`,
  `horoMinkowski_ode_iff_halfAngle_ode`, `isWeightedHoroMinkowskiSol_iff_isHalfAngleWeightedSol`,
  `isHoroMinkowskiSol_iff_isHalfAngleSol`: half-angle ODE equivalence (Eqs. (2.2) and (6.4)).
* `hasDerivAt_halfAngleFirstIntegralPQ`, `halfAngleFirstIntegralPQ_const`,
  `halfAngleFirstIntegralP_const`: conserved first integrals (Eq. (2.3) and Section 6.2).
* `energyWellP`, `energyWellPQ`, `strictConvexOn_energyWellPQ`, `strictConvexOn_energyWellP`,
  `uCritPQ`, `uCritP`, `minEnergyPQ`, `minEnergyP`, `uMinusPQ`, `uPlusPQ`, `uMinusP`, `uPlusP`:
  energy wells, critical points, minimum energies, and turning points.
* `continuousOn_uCritPQ`, `continuousOn_minEnergyPQ`, `continuousOn_uPlusPQ`,
  `continuousOn_uMinusPQ`, `lemma_2_1_weighted`, `lemma_2_1`: continuity and Lemma 2.1.

## Source correspondence

* `main.tex` (`arXiv:2405.04301v1`) — Section 2 Eqs. (2.2)–(2.3),
  `\label{Lem 2.1}` (`lemma_2_1`), Section 6.2 Eq. (6.4), Eq. (6.17) (`uCritPQ_rpow_sub_eq`).

## Formalization Notes

None.
-/

@[expose] public section

open Hyperboloid Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2405_04301

/-! ### Part 3: Half-Angle Change, Energy Wells $E_\gamma, \bar{E}_\gamma$, and Lemma 2.1 -/

/-- Smooth $\pi$-periodic positive solution of the unweighted half-angle ODE
$u^{1 - 2p} (u'' + u - u^{-3}) = 2\gamma$. -/
def IsHalfAngleSol (p γ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ Function.Periodic u Real.pi ∧ (∀ τ, 0 < u τ) ∧
    ∀ τ, (u τ) ^ (1 - 2 * p) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 * γ

theorem isHalfAngleSol_def (p γ : ℝ) (u : ℝ → ℝ) :
    IsHalfAngleSol p γ u ↔ ContDiff ℝ ∞ u ∧ Function.Periodic u Real.pi ∧ (∀ τ, 0 < u τ) ∧
      ∀ τ, (u τ) ^ (1 - 2 * p) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 * γ := Iff.rfl

@[simp, grind =] theorem isHalfAngleSol_iff {p γ : ℝ} {u : ℝ → ℝ} :
    IsHalfAngleSol p γ u ↔ ContDiff ℝ ∞ u ∧ Function.Periodic u Real.pi ∧ (∀ τ, 0 < u τ) ∧
      ∀ τ, (u τ) ^ (1 - 2 * p) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 * γ := Iff.rfl

/-- Smooth $\pi$-periodic positive solution of the $q$-weighted half-angle ODE
$u^{1 - 2p} (u'^2 + u^2 + u^{-2})^{q - 1} (u'' + u - u^{-3}) = 2^q \gamma$. -/
def IsHalfAngleWeightedSol (p q γ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ Function.Periodic u Real.pi ∧ (∀ τ, 0 < u τ) ∧
    ∀ τ, (u τ) ^ (1 - 2 * p) * ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
      (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 ^ q * γ

theorem isHalfAngleWeightedSol_def (p q γ : ℝ) (u : ℝ → ℝ) :
    IsHalfAngleWeightedSol p q γ u ↔
      ContDiff ℝ ∞ u ∧ Function.Periodic u Real.pi ∧ (∀ τ, 0 < u τ) ∧
        ∀ τ, (u τ) ^ (1 - 2 * p) * ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
          (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 ^ q * γ := Iff.rfl

@[simp, grind =] theorem isHalfAngleWeightedSol_iff {p q γ : ℝ} {u : ℝ → ℝ} :
    IsHalfAngleWeightedSol p q γ u ↔
      ContDiff ℝ ∞ u ∧ Function.Periodic u Real.pi ∧ (∀ τ, 0 < u τ) ∧
        ∀ τ, (u τ) ^ (1 - 2 * p) * ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
          (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 ^ q * γ := Iff.rfl

/-- At $q = 1$, `IsHalfAngleWeightedSol` coincides with `IsHalfAngleSol`. -/
@[grind =] theorem isHalfAngleWeightedSol_one_iff {p γ : ℝ} {u : ℝ → ℝ} :
    IsHalfAngleWeightedSol p 1 γ u ↔ IsHalfAngleSol p γ u := by
  simp [IsHalfAngleWeightedSol, IsHalfAngleSol]

private lemma horoOperators_of_halfAngle_sq {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : ∀ τ, 0 < u τ) (τ : ℝ) :
    let φ := fun θ ↦ (u (θ / 2)) ^ 2
    planarHoroRadCosh φ (2 * τ) = ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) / 2 ∧
      planarHoroCurvOp φ (2 * τ) = u τ / 2 * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) := by
  intro φ
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hddu : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hd1_eq : deriv φ = fun θ ↦ u (θ / 2) * deriv u (θ / 2) := funext fun θ ↦ by
    have hd_half : HasDerivAt (fun x ↦ x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have hc := ((hdu (θ / 2)).hasDerivAt.comp θ hd_half).pow 2
    refine (hc.congr_deriv ?_).deriv
    change 2 * (u (θ / 2)) ^ (2 - 1) * (deriv u (θ / 2) * (1 / 2)) = u (θ / 2) * deriv u (θ / 2)
    ring
  have hd2_at : deriv (deriv φ) (2 * τ) = ((deriv u τ) ^ 2 + u τ * deriv (deriv u) τ) / 2 := by
    rw [hd1_eq]
    have hd_half : HasDerivAt (fun x ↦ x / 2) (1 / 2) (2 * τ) :=
      (hasDerivAt_id (2 * τ)).div_const 2
    have hc1 := (hdu (2 * τ / 2)).hasDerivAt.comp (2 * τ) hd_half
    have hc2 := (hddu (2 * τ / 2)).hasDerivAt.comp (2 * τ) hd_half
    refine ((hc1.mul hc2).congr_deriv ?_).deriv
    change deriv u (2 * τ / 2) * (1 / 2) * deriv u (2 * τ / 2) +
        u (2 * τ / 2) * (deriv (deriv u) (2 * τ / 2) * (1 / 2)) =
      ((deriv u τ) ^ 2 + u τ * deriv (deriv u) τ) / 2
    rw [show 2 * τ / 2 = τ by ring]; ring
  have hd1_at : deriv φ (2 * τ) = u τ * deriv u τ := by
    rw [hd1_eq]
    exact congrArg (fun t ↦ u t * deriv u t) (by ring : 2 * τ / 2 = τ)
  have hφ_at : φ (2 * τ) = (u τ) ^ 2 := by
    change (u (2 * τ / 2)) ^ 2 = (u τ) ^ 2
    rw [show 2 * τ / 2 = τ by ring]
  have hu_ne : u τ ≠ 0 := (hpos τ).ne'
  have hr2 : (u τ) ^ (-2 : ℝ) = ((u τ) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (hpos τ).le, Real.rpow_natCast]
  have hr3 : (u τ) ^ (-3 : ℝ) = ((u τ) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (hpos τ).le, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · rw [planarHoroRadCosh_def, hd1_at, hφ_at, hr2]; field_simp [hu_ne]; ring
  · rw [planarHoroCurvOp_def, hd2_at, hd1_at, hφ_at, hr3]; field_simp [hu_ne]; ring

/-- Pointwise $C^2$ equivalence between $\varphi$ solving the $q$-weighted horospherical
$p$-Minkowski ODE and $u(\tau) = \sqrt{\varphi(2\tau)}$ solving the weighted half-angle ODE. -/
theorem weightedHoroMinkowski_ode_iff_halfAngle_ode {p q γ : ℝ} {φ u : ℝ → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hu_pos : ∀ τ, 0 < u τ) (hφu : ∀ θ, φ θ = (u (θ / 2)) ^ 2) :
    (∀ θ, (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ) ↔
      ∀ τ, (u τ) ^ (1 - 2 * p) * ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
        (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 ^ q * γ := by
  have hφ_eq : φ = fun θ ↦ (u (θ / 2)) ^ 2 := funext hφu; subst hφ_eq
  have hkey : ∀ τ, (u τ ^ 2) ^ (-p) *
      (planarHoroRadCosh (fun θ ↦ (u (θ / 2)) ^ 2) (2 * τ)) ^ (q - 1) *
        planarHoroCurvOp (fun θ ↦ (u (θ / 2)) ^ 2) (2 * τ) =
      2 ^ (-q) * ((u τ) ^ (1 - 2 * p) *
        ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
        (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ))) := fun τ ↦ by
    obtain ⟨hw, hc⟩ := horoOperators_of_halfAngle_sq hu_c2 hu_pos τ
    have hup : 0 < u τ := hu_pos τ
    have hS_pos : 0 < (deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ) := by
      have := Real.rpow_pos_of_pos hup (-2 : ℝ); positivity
    have hpow_u : (u τ ^ 2) ^ (-p) * u τ = (u τ) ^ (1 - 2 * p) := by
      rw [← Real.rpow_natCast (u τ) 2, ← Real.rpow_mul hup.le, ← Real.rpow_add_one hup.ne']
      congr 1; push_cast; ring
    have hpow_2 : (2 : ℝ) ^ (-(q - 1)) * 2⁻¹ = 2 ^ (-q) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add zero_lt_two]; congr 1; ring
    rw [hw, hc, Real.div_rpow hS_pos.le zero_le_two, div_eq_mul_inv _ (2 ^ (q - 1)),
      ← Real.rpow_neg zero_le_two, show u τ / 2 = u τ * 2⁻¹ by ring]
    calc (u τ ^ 2) ^ (-p) *
          (((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) * 2 ^ (-(q - 1))) *
          (u τ * 2⁻¹ * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)))
        = ((2 : ℝ) ^ (-(q - 1)) * 2⁻¹) * (((u τ ^ 2) ^ (-p) * u τ) *
            ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
            (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ))) := by ring
      _ = _ := by rw [hpow_2, hpow_u]
  refine ⟨fun hode τ ↦ ?_, fun hode θ ↦ ?_⟩
  · have hτ := hode (2 * τ)
    change (u (2 * τ / 2) ^ 2) ^ (-p) *
        (planarHoroRadCosh (fun θ ↦ u (θ / 2) ^ 2) (2 * τ)) ^ (q - 1) *
        planarHoroCurvOp (fun θ ↦ u (θ / 2) ^ 2) (2 * τ) = γ at hτ
    rw [show 2 * τ / 2 = τ by ring, hkey τ] at hτ
    have hmul := congrArg (2 ^ q * ·) hτ
    change 2 ^ q * (2 ^ (-q) * (u τ ^ (1 - 2 * p) *
        (deriv u τ ^ 2 + u τ ^ 2 + u τ ^ (-2 : ℝ)) ^ (q - 1) *
        (deriv (deriv u) τ + u τ - u τ ^ (-3 : ℝ)))) = 2 ^ q * γ at hmul
    rwa [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  · have hk := hkey (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hk
    change (u (θ / 2) ^ 2) ^ (-p) * (planarHoroRadCosh (fun θ ↦ u (θ / 2) ^ 2) θ) ^ (q - 1) *
        planarHoroCurvOp (fun θ ↦ u (θ / 2) ^ 2) θ = γ
    rw [hk, hode (θ / 2), ← mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel,
      Real.rpow_zero, one_mul]

/-- Pointwise $C^2$ equivalence between the unweighted horospherical $p$-Minkowski ODE and
the unweighted half-angle ODE. -/
theorem horoMinkowski_ode_iff_halfAngle_ode {p γ : ℝ} {φ u : ℝ → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hu_pos : ∀ τ, 0 < u τ) (hφu : ∀ θ, φ θ = (u (θ / 2)) ^ 2) :
    (∀ θ, (φ θ) ^ (-p) * planarHoroCurvOp φ θ = γ) ↔
      ∀ τ, (u τ) ^ (1 - 2 * p) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 * γ := by
  simpa using weightedHoroMinkowski_ode_iff_halfAngle_ode (p := p) (q := 1) (γ := γ)
    hu_c2 hu_pos hφu

/-- Predicate equivalence between `IsWeightedHoroMinkowskiSol` and `IsHalfAngleWeightedSol`. -/
theorem isWeightedHoroMinkowskiSol_iff_isHalfAngleWeightedSol {p q γ : ℝ} {φ : ℝ → ℝ} :
    IsWeightedHoroMinkowskiSol p q γ φ ↔
      (∀ θ, 0 < φ θ) ∧ IsHalfAngleWeightedSol p q γ (fun τ ↦ Real.sqrt (φ (2 * τ))) := by
  refine ⟨fun ⟨hcd, hper, hpos, hode⟩ ↦ ?_, fun ⟨hpos, hu_cd, hu_per, hu_pos, hu_ode⟩ ↦ ?_⟩
  · set u := fun τ ↦ Real.sqrt (φ (2 * τ))
    have hu_cd : ContDiff ℝ ∞ u :=
      (hcd.comp (contDiff_const.mul contDiff_id)).sqrt fun τ ↦ (hpos (2 * τ)).ne'
    have hu_pos : ∀ τ, 0 < u τ := fun τ ↦ Real.sqrt_pos.mpr (hpos (2 * τ))
    have hφu : ∀ θ, φ θ = (u (θ / 2)) ^ 2 := fun θ ↦ by
      dsimp [u]; rw [show 2 * (θ / 2) = θ by ring, Real.sq_sqrt (hpos θ).le]
    exact ⟨hpos, hu_cd, fun τ ↦ by dsimp [u]; rw [mul_add, hper (2 * τ)], hu_pos,
      (weightedHoroMinkowski_ode_iff_halfAngle_ode (hu_cd.of_le (by simp)) hu_pos hφu).mp hode⟩
  · set u := fun τ ↦ Real.sqrt (φ (2 * τ))
    have hφu : ∀ θ, φ θ = (u (θ / 2)) ^ 2 := fun θ ↦ by
      dsimp [u]; rw [show 2 * (θ / 2) = θ by ring, Real.sq_sqrt (hpos θ).le]
    have hφ_cd : ContDiff ℝ ∞ φ := by
      rw [funext hφu]; exact (hu_cd.comp (contDiff_id.div_const 2)).pow 2
    have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
      rw [hφu (θ + 2 * Real.pi), hφu θ, show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring,
        hu_per (θ / 2)]
    exact ⟨hφ_cd, hφ_per, hpos,
      (weightedHoroMinkowski_ode_iff_halfAngle_ode (hu_cd.of_le (by simp)) hu_pos hφu).mpr hu_ode⟩

/-- Predicate equivalence between `IsHoroMinkowskiSol` and `IsHalfAngleSol`. -/
theorem isHoroMinkowskiSol_iff_isHalfAngleSol {p γ : ℝ} {φ : ℝ → ℝ} :
    IsHoroMinkowskiSol p γ φ ↔
      (∀ θ, 0 < φ θ) ∧ IsHalfAngleSol p γ (fun τ ↦ Real.sqrt (φ (2 * τ))) := by
  rw [← isWeightedHoroMinkowskiSol_one_iff, ← isHalfAngleWeightedSol_one_iff]
  exact isWeightedHoroMinkowskiSol_iff_isHalfAngleWeightedSol

/-- Zero derivative of the weighted half-angle first integral when $p \neq 0$ and $q \neq 0$. -/
theorem hasDerivAt_halfAngleFirstIntegralPQ {p q γ : ℝ} {u : ℝ → ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hu_c2 : ContDiff ℝ 2 u) (hu_pos : ∀ τ, 0 < u τ)
    (hode : ∀ τ, (u τ) ^ (1 - 2 * p) * ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
      (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 ^ q * γ) (τ : ℝ) :
    HasDerivAt (fun s ↦ ((deriv u s) ^ 2 + (u s) ^ 2 + (u s) ^ (-2 : ℝ)) ^ q / q -
      2 ^ q * γ / p * (u s) ^ (2 * p)) 0 τ := by
  have hup : 0 < u τ := hu_pos τ
  have hdu := (hu_c2.differentiable (by norm_num) τ).hasDerivAt
  have hddu := (hu_c2.differentiable_deriv_two τ).hasDerivAt
  set S := fun s ↦ (deriv u s) ^ 2 + (u s) ^ 2 + (u s) ^ (-2 : ℝ)
  have hS_pos : 0 < S τ := by dsimp [S]; have := Real.rpow_pos_of_pos hup (-2 : ℝ); positivity
  have hS_deriv : HasDerivAt S
      (2 * deriv u τ * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ))) τ := by
    convert ((hddu.pow 2).add (hdu.pow 2)).add
      (hdu.rpow_const (p := (-2 : ℝ)) (Or.inl hup.ne')) using 1
    rw [show (-2 : ℝ) - 1 = -3 by norm_num]; ring
  refine (((hS_deriv.rpow_const (p := q) (Or.inl hS_pos.ne')).div_const q).sub
    ((hdu.rpow_const (p := 2 * p) (Or.inl hup.ne')).const_mul (2 ^ q * γ / p))).congr_deriv ?_
  have hpow : u τ ^ (2 * p - 1) * u τ ^ (1 - 2 * p) = 1 := by
    rw [← Real.rpow_add hup, show 2 * p - 1 + (1 - 2 * p) = 0 by ring, Real.rpow_zero]
  have hrel : S τ ^ (q - 1) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) =
      2 ^ q * γ * (u τ) ^ (2 * p - 1) := by
    calc S τ ^ (q - 1) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ))
        = u τ ^ (2 * p - 1) * (u τ ^ (1 - 2 * p) * S τ ^ (q - 1) *
            (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ))) := by
          linear_combination -(S τ ^ (q - 1) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ))) * hpow
      _ = 2 ^ q * γ * (u τ) ^ (2 * p - 1) := by rw [hode τ]; ring
  rw [← show 2 * deriv u τ * (S τ ^ (q - 1) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) -
      2 ^ q * γ * (u τ) ^ (2 * p - 1)) = 0 by rw [hrel, sub_self, mul_zero]]
  field_simp [hp, hq]

/-- Conservation of the weighted half-angle first integral when $p \neq 0$ and $q \neq 0$. -/
theorem halfAngleFirstIntegralPQ_const {p q γ : ℝ} {u : ℝ → ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hu_c2 : ContDiff ℝ 2 u) (hu_pos : ∀ τ, 0 < u τ)
    (hode : ∀ τ, (u τ) ^ (1 - 2 * p) * ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
      (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 ^ q * γ) (τ₁ τ₂ : ℝ) :
    ((deriv u τ₁) ^ 2 + (u τ₁) ^ 2 + (u τ₁) ^ (-2 : ℝ)) ^ q / q -
        2 ^ q * γ / p * (u τ₁) ^ (2 * p) =
      ((deriv u τ₂) ^ 2 + (u τ₂) ^ 2 + (u τ₂) ^ (-2 : ℝ)) ^ q / q -
        2 ^ q * γ / p * (u τ₂) ^ (2 * p) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_halfAngleFirstIntegralPQ hp hq hu_c2 hu_pos hode s).differentiableAt)
    (fun s ↦ (hasDerivAt_halfAngleFirstIntegralPQ hp hq hu_c2 hu_pos hode s).deriv) τ₁ τ₂

/-- Conservation of the unweighted half-angle first integral $u'^2 + u^2 + u^{-2} -
\frac{2\gamma}{p} u^{2p}$ when $p \neq 0$. -/
theorem halfAngleFirstIntegralP_const {p γ : ℝ} {u : ℝ → ℝ}
    (hp : p ≠ 0) (hu_c2 : ContDiff ℝ 2 u) (hu_pos : ∀ τ, 0 < u τ)
    (hode : ∀ τ, (u τ) ^ (1 - 2 * p) * (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 * γ)
    (τ₁ τ₂ : ℝ) :
    (deriv u τ₁) ^ 2 + (u τ₁) ^ 2 + (u τ₁) ^ (-2 : ℝ) - 2 * γ / p * (u τ₁) ^ (2 * p) =
      (deriv u τ₂) ^ 2 + (u τ₂) ^ 2 + (u τ₂) ^ (-2 : ℝ) - 2 * γ / p * (u τ₂) ^ (2 * p) := by
  simpa using halfAngleFirstIntegralPQ_const (q := 1) hp one_ne_zero hu_c2 hu_pos
    (fun τ ↦ by simpa using hode τ) τ₁ τ₂

/-- Unweighted energy well $E_\gamma(u) = u^2 + u^{-2} - \frac{2\gamma}{p} u^{2p}$. -/
noncomputable def energyWellP (p γ u : ℝ) : ℝ := u ^ 2 + u ^ (-2 : ℝ) - 2 * γ / p * u ^ (2 * p)

theorem energyWellP_def (p γ u : ℝ) :
    energyWellP p γ u = u ^ 2 + u ^ (-2 : ℝ) - 2 * γ / p * u ^ (2 * p) := rfl

/-- Weighted energy well $\bar{E}_\gamma(u) = \frac{1}{q}(u^2 + u^{-2})^q -
\frac{2^q \gamma}{p} u^{2p}$. -/
noncomputable def energyWellPQ (p q γ u : ℝ) : ℝ :=
  (u ^ 2 + u ^ (-2 : ℝ)) ^ q / q - 2 ^ q * γ / p * u ^ (2 * p)

theorem energyWellPQ_def (p q γ u : ℝ) :
    energyWellPQ p q γ u = (u ^ 2 + u ^ (-2 : ℝ)) ^ q / q - 2 ^ q * γ / p * u ^ (2 * p) := rfl

@[simp, grind =] theorem energyWellPQ_one (p γ u : ℝ) :
    energyWellPQ p 1 γ u = energyWellP p γ u := by simp [energyWellPQ, energyWellP]

private lemma hasDerivAt_energyWellPQ {p q γ u : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hu : 0 < u) :
    HasDerivAt (energyWellPQ p q γ)
      ((u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * (2 * u - 2 * u ^ (-3 : ℝ)) -
        2 ^ (q + 1) * γ * u ^ (2 * p - 1)) u := by
  rw [funext (energyWellPQ_def p q γ)]
  have hw_pos : 0 < u ^ 2 + u ^ (-2 : ℝ) := by have := Real.rpow_pos_of_pos hu (-2 : ℝ); positivity
  have hdw : HasDerivAt (fun x : ℝ ↦ x ^ 2 + x ^ (-2 : ℝ)) (2 * u - 2 * u ^ (-3 : ℝ)) u := by
    have hr := (hasDerivAt_id u).rpow_const (p := (-2 : ℝ)) (Or.inl hu.ne')
    refine ((hasDerivAt_pow 2 u).add hr).congr_deriv ?_
    simp only [id_eq, one_mul, show (-2 : ℝ) - 1 = -3 by norm_num]; ring
  have hd_sub := ((hdw.rpow_const (p := q) (Or.inl hw_pos.ne')).div_const q).sub
    (((hasDerivAt_id u).rpow_const (p := 2 * p) (Or.inl hu.ne')).const_mul (2 ^ q * γ / p))
  refine hd_sub.congr_deriv ?_
  simp only [id_eq, one_mul]
  rw [Real.rpow_add_one zero_lt_two.ne']; field_simp [hp, hq]

private lemma continuousOn_energyWellPQ_Ioi (p q γ : ℝ) :
    ContinuousOn (energyWellPQ p q γ) (Ioi 0) := fun u hu ↦ by
  have hu_pos : 0 < u := hu
  have hw_pos : 0 < u ^ 2 + u ^ (-2 : ℝ) := by
    have := Real.rpow_pos_of_pos hu_pos (-2 : ℝ); positivity
  exact ((((continuousAt_id.pow 2).add
    (continuousAt_id.rpow_const (Or.inl hu_pos.ne'))).rpow_const
      (Or.inl hw_pos.ne')).div_const q |>.sub
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hu_pos.ne')))).continuousWithinAt

/-- Strict convexity of $\bar{E}_\gamma$ on $(0, \infty)$ for $p < 0$, $q \ge 1$, $\gamma > 0$. -/
theorem strictConvexOn_energyWellPQ {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    StrictConvexOn ℝ (Ioi 0) (energyWellPQ p q γ) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) (continuousOn_energyWellPQ_Ioi p q γ)
    fun u hu ↦ ?_
  have hu_pos : 0 < u := hu
  have hev : deriv (energyWellPQ p q γ) =ᶠ[𝓝 u] fun x ↦
      (x ^ 2 + x ^ (-2 : ℝ)) ^ (q - 1) * (2 * x - 2 * x ^ (-3 : ℝ)) -
        2 ^ (q + 1) * γ * x ^ (2 * p - 1) := by
    filter_upwards [Ioi_mem_nhds hu_pos] with x hx
    exact (hasDerivAt_energyWellPQ hp.ne hq_pos.ne' hx).deriv
  have hw_pos : 0 < u ^ 2 + u ^ (-2 : ℝ) := by
    have := Real.rpow_pos_of_pos hu_pos (-2 : ℝ); positivity
  have hdw : HasDerivAt (fun x : ℝ ↦ x ^ 2 + x ^ (-2 : ℝ)) (2 * u - 2 * u ^ (-3 : ℝ)) u := by
    have hr := (hasDerivAt_id u).rpow_const (p := (-2 : ℝ)) (Or.inl hu_pos.ne')
    refine ((hasDerivAt_pow 2 u).add hr).congr_deriv ?_
    simp only [id_eq, one_mul, show (-2 : ℝ) - 1 = -3 by norm_num]; ring
  have hddw : HasDerivAt (fun x : ℝ ↦ 2 * x - 2 * x ^ (-3 : ℝ)) (2 + 6 * u ^ (-4 : ℝ)) u := by
    have hr := ((hasDerivAt_id u).rpow_const (p := (-3 : ℝ)) (Or.inl hu_pos.ne')).const_mul 2
    refine (((hasDerivAt_id u).const_mul 2).sub hr).congr_deriv ?_
    simp only [id_eq, one_mul, show (-3 : ℝ) - 1 = -4 by norm_num]; ring
  have hd_prod := ((hdw.rpow_const (p := q - 1) (Or.inl hw_pos.ne')).mul hddw).sub
    (((hasDerivAt_id u).rpow_const (p := 2 * p - 1) (Or.inl hu_pos.ne')).const_mul
      (2 ^ (q + 1) * γ))
  rw [Function.iterate_succ_apply', Function.iterate_one, (hd_prod.congr_of_eventuallyEq hev).deriv]
  simp only [id_eq, one_mul]
  have ht1 : 0 ≤ (q - 1) * (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1 - 1) * (2 * u - 2 * u ^ (-3 : ℝ)) *
      (2 * u - 2 * u ^ (-3 : ℝ)) := by
    have hsq : 0 ≤ (2 * u - 2 * u ^ (-3 : ℝ)) ^ 2 := sq_nonneg _
    have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq
    have hrp : 0 ≤ (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1 - 1) :=
      (Real.rpow_pos_of_pos hw_pos _).le
    calc 0 ≤ (q - 1) * (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1 - 1) * (2 * u - 2 * u ^ (-3 : ℝ)) ^ 2 :=
          mul_nonneg (mul_nonneg hq1 hrp) hsq
      _ = _ := by ring
  have ht2 : 0 < (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * (2 + 6 * u ^ (-4 : ℝ)) :=
    mul_pos (Real.rpow_pos_of_pos hw_pos _)
      (by have := Real.rpow_pos_of_pos hu_pos (-4 : ℝ); positivity)
  have ht3 : 2 ^ (q + 1) * γ * ((2 * p - 1) * u ^ (2 * p - 1 - 1)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hu_pos _))
  linarith

/-- Strict convexity of $E_\gamma$ on $(0, \infty)$ for $p < 0$ and $\gamma > 0$. -/
theorem strictConvexOn_energyWellP {p γ : ℝ} (hp : p < 0) (hγ : 0 < γ) :
    StrictConvexOn ℝ (Ioi 0) (energyWellP p γ) := by
  have h := strictConvexOn_energyWellPQ hp le_rfl hγ
  rwa [show energyWellPQ p 1 γ = energyWellP p γ from funext (energyWellPQ_one p γ)] at h

/-- As $u \to 0^+$, $\bar{E}_\gamma(u) \to +\infty$ for $p < 0$, $q \ge 1$, $\gamma > 0$. -/
theorem tendsto_energyWellPQ_nhdsGT_zero {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    Tendsto (energyWellPQ p q γ) (𝓝[>] 0) atTop := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hinv2 : Tendsto (fun u : ℝ ↦ u ^ (-2 : ℝ)) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast, sq, mul_inv]
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) (f₁ := fun u : ℝ ↦ (u ^ (-2 : ℝ)) ^ q / q) ?_
    ((tendsto_rpow_atTop hq_pos).comp hinv2 |>.atTop_div_const hq_pos)
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [energyWellPQ_def]
  have hle_pow : (u ^ (-2 : ℝ)) ^ q / q ≤ (u ^ 2 + u ^ (-2 : ℝ)) ^ q / q :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow (Real.rpow_nonneg hu.le _)
      (by linarith [sq_nonneg u]) hq_pos.le) hq_pos.le
  have hneg : 2 ^ q * γ / p * u ^ (2 * p) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (by positivity) hp.le)
      (Real.rpow_nonneg hu.le _)
  linarith

/-- As $u \to +\infty$, $\bar{E}_\gamma(u) \to +\infty$ for $p < 0$, $q \ge 1$, $\gamma > 0$. -/
theorem tendsto_energyWellPQ_atTop {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    Tendsto (energyWellPQ p q γ) atTop atTop := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  refine Filter.tendsto_atTop_mono' atTop (f₁ := fun u : ℝ ↦ (u ^ 2) ^ q / q) ?_
    (((tendsto_rpow_atTop hq_pos).comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atTop_div_const
      hq_pos)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
  rw [energyWellPQ_def]
  have hle_pow : (u ^ 2) ^ q / q ≤ (u ^ 2 + u ^ (-2 : ℝ)) ^ q / q :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg u)
      (by linarith [Real.rpow_nonneg hu.le (-2 : ℝ)]) hq_pos.le) hq_pos.le
  have hneg : 2 ^ q * γ / p * u ^ (2 * p) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (by positivity) hp.le)
      (Real.rpow_nonneg hu.le _)
  linarith

/-- As $u \to 0^+$, $E_\gamma(u) \to +\infty$ for $p < 0$ and $\gamma > 0$. -/
theorem tendsto_energyWellP_nhdsGT_zero {p γ : ℝ} (hp : p < 0) (hγ : 0 < γ) :
    Tendsto (energyWellP p γ) (𝓝[>] 0) atTop := by
  have h := tendsto_energyWellPQ_nhdsGT_zero hp le_rfl hγ
  rwa [show energyWellPQ p 1 γ = energyWellP p γ from funext (energyWellPQ_one p γ)] at h

/-- As $u \to +\infty$, $E_\gamma(u) \to +\infty$ for $p < 0$ and $\gamma > 0$. -/
theorem tendsto_energyWellP_atTop {p γ : ℝ} (hp : p < 0) (hγ : 0 < γ) :
    Tendsto (energyWellP p γ) atTop atTop := by
  have h := tendsto_energyWellPQ_atTop hp le_rfl hγ
  rwa [show energyWellPQ p 1 γ = energyWellP p γ from funext (energyWellPQ_one p γ)] at h

private lemma critTerm_eq_two_rpow_mul_weightedConstLHS {p q u : ℝ} (hu : 0 < u) :
    (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * (u ^ (2 - 2 * p) - u ^ (-2 - 2 * p)) =
      2 ^ q * weightedConstLHS p q (u ^ 2) := by
  have hr2 : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast]
  have hw_pos : 0 < u ^ 2 + (u ^ 2)⁻¹ := by positivity
  have hpow1 : (u ^ 2) ^ (-p) * u ^ 2 = u ^ (2 - 2 * p) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    congr 1; push_cast; ring
  have hpow2 : (u ^ 2) ^ (-p) * (u ^ 2)⁻¹ = u ^ (-2 - 2 * p) := by
    rw [← Real.rpow_neg_one (u ^ 2), ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
      ← Real.rpow_mul hu.le, ← Real.rpow_add hu]; congr 1; push_cast; ring
  have hdiff : u ^ (2 - 2 * p) - u ^ (-2 - 2 * p) = (u ^ 2) ^ (-p) * (u ^ 2 - (u ^ 2)⁻¹) := by
    linear_combination -hpow1 + hpow2
  have h2q : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
    rw [← Real.rpow_add_one zero_lt_two.ne']; congr 1; ring
  rw [weightedConstLHS_def]
  rw [hr2, hdiff, Real.div_rpow hw_pos.le zero_le_two, h2q]
  field_simp [(Real.rpow_pos_of_pos zero_lt_two (q - 1)).ne']

private lemma deriv_energyWellPQ_eq_weightedConstLHS {p q γ u : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : 0 < u) :
    deriv (energyWellPQ p q γ) u =
      2 ^ (q + 1) * u ^ (2 * p - 1) * (weightedConstLHS p q (u ^ 2) - γ) := by
  rw [(hasDerivAt_energyWellPQ hp hq hu).deriv]
  have h1 : u ^ (2 * p - 1) * u ^ (2 - 2 * p) = u := by
    rw [← Real.rpow_add hu, show 2 * p - 1 + (2 - 2 * p) = 1 by ring, Real.rpow_one]
  have h2 : u ^ (2 * p - 1) * u ^ (-2 - 2 * p) = u ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have hfac : (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * (2 * u - 2 * u ^ (-3 : ℝ)) -
        2 ^ (q + 1) * γ * u ^ (2 * p - 1) =
      2 * u ^ (2 * p - 1) *
        ((u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * (u ^ (2 - 2 * p) - u ^ (-2 - 2 * p)) - 2 ^ q * γ) := by
    rw [Real.rpow_add_one zero_lt_two.ne']
    linear_combination -2 * (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * h1 +
      2 * (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * h2
  rw [hfac, critTerm_eq_two_rpow_mul_weightedConstLHS hu, Real.rpow_add_one zero_lt_two.ne']
  ring

/-- Existence and uniqueness of the positive critical point of $\bar{E}_\gamma$. -/
theorem existsUnique_critical_energyWellPQ {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    ∃! u : ℝ, 0 < u ∧ deriv (energyWellPQ p q γ) u = 0 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨c₀, ⟨hc₀_pos, hc₀_eq⟩, hc₀_uniq⟩ :=
    existsUnique_pos_root_weighted_const_ode_of_nonpos hp.le hq hγ
  set u₀ := Real.sqrt c₀
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr hc₀_pos
  refine ⟨u₀, ⟨hu₀_pos, ?_⟩, fun u ⟨hu_pos, hdu⟩ ↦ ?_⟩
  · rw [deriv_energyWellPQ_eq_weightedConstLHS hp.ne hq_pos.ne' hu₀_pos,
      Real.sq_sqrt hc₀_pos.le, hc₀_eq, sub_self, mul_zero]
  · rw [deriv_energyWellPQ_eq_weightedConstLHS hp.ne hq_pos.ne' hu_pos] at hdu
    have hpre : 2 ^ (q + 1) * u ^ (2 * p - 1) ≠ 0 := by positivity
    have hcsq := hc₀_uniq (u ^ 2) ⟨sq_pos_of_pos hu_pos,
      sub_eq_zero.mp ((mul_eq_zero.mp hdu).resolve_left hpre)⟩
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_pos.le).symm
      _ = u₀ := by rw [hcsq]

/-- Unique positive critical point $u_\gamma \in (1, \infty)$ of $\bar{E}_\gamma$. -/
noncomputable def uCritPQ (p q γ : ℝ) : ℝ := by
  classical
  exact if h : ∃ u : ℝ, 0 < u ∧ deriv (energyWellPQ p q γ) u = 0 then Classical.choose h else 1

theorem uCritPQ_def (p q γ : ℝ) :
    uCritPQ p q γ = (by
      classical
      exact if h : ∃ u : ℝ, 0 < u ∧ deriv (energyWellPQ p q γ) u = 0 then
        Classical.choose h else 1) := rfl

/-- Unique positive critical point $u_\gamma \in (1, \infty)$ of $E_\gamma$ ($q = 1$). -/
noncomputable def uCritP (p γ : ℝ) : ℝ := uCritPQ p 1 γ

theorem uCritP_def (p γ : ℝ) : uCritP p γ = uCritPQ p 1 γ := rfl

@[simp, grind =] theorem uCritPQ_one (p γ : ℝ) : uCritPQ p 1 γ = uCritP p γ := rfl

/-- Specification of `uCritPQ p q γ`: $1 < u_\gamma$ and $\bar{E}_\gamma'(u_\gamma) = 0$. -/
theorem uCritPQ_spec {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    1 < uCritPQ p q γ ∧ deriv (energyWellPQ p q γ) (uCritPQ p q γ) = 0 := by
  classical
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_critical_energyWellPQ hp hq hγ
  have hex : ∃ u : ℝ, 0 < u ∧ deriv (energyWellPQ p q γ) u = 0 := ⟨u₀, hu₀⟩
  obtain ⟨hu_pos, hdu⟩ : 0 < uCritPQ p q γ ∧ deriv (energyWellPQ p q γ) (uCritPQ p q γ) = 0 := by
    simpa [uCritPQ, hex] using Classical.choose_spec hex
  refine ⟨?_, hdu⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [deriv_energyWellPQ_eq_weightedConstLHS hp.ne hq_pos.ne' hu_pos] at hdu
  have hpre : 2 ^ (q + 1) * (uCritPQ p q γ) ^ (2 * p - 1) ≠ 0 := by positivity
  have hc_gt1 := one_lt_of_weighted_const_ode (sq_pos_of_pos hu_pos) hγ
    (sub_eq_zero.mp ((mul_eq_zero.mp hdu).resolve_left hpre))
  nlinarith [hu_pos]

private lemma weightedConstLHS_uCritPQ_sq {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    weightedConstLHS p q ((uCritPQ p q γ) ^ 2) = γ := by
  obtain ⟨hu_gt1, hdu⟩ := uCritPQ_spec hp hq hγ
  have hu_pos : 0 < uCritPQ p q γ := zero_lt_one.trans hu_gt1
  rw [deriv_energyWellPQ_eq_weightedConstLHS hp.ne (zero_lt_one.trans_le hq).ne' hu_pos] at hdu
  have hpre : 2 ^ (q + 1) * (uCritPQ p q γ) ^ (2 * p - 1) ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdu).resolve_left hpre)

/-- Critical-point identity $u_\gamma^{2 - 2p} - u_\gamma^{-2 - 2p} = 2^q \gamma
(u_\gamma^2 + u_\gamma^{-2})^{1 - q}$ for `uCritPQ p q γ`. -/
theorem uCritPQ_rpow_sub_eq {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    (uCritPQ p q γ) ^ (2 - 2 * p) - (uCritPQ p q γ) ^ (-2 - 2 * p) =
      2 ^ q * γ * ((uCritPQ p q γ) ^ 2 + (uCritPQ p q γ) ^ (-2 : ℝ)) ^ (1 - q) := by
  have hu_pos : 0 < uCritPQ p q γ := zero_lt_one.trans (uCritPQ_spec hp hq hγ).1
  have hsub : ((uCritPQ p q γ) ^ 2 + (uCritPQ p q γ) ^ (-2 : ℝ)) ^ (q - 1) *
      ((uCritPQ p q γ) ^ (2 - 2 * p) - (uCritPQ p q γ) ^ (-2 - 2 * p)) = 2 ^ q * γ := by
    rw [critTerm_eq_two_rpow_mul_weightedConstLHS hu_pos, weightedConstLHS_uCritPQ_sq hp hq hγ]
  have hw_pos : 0 < (uCritPQ p q γ) ^ 2 + (uCritPQ p q γ) ^ (-2 : ℝ) := by
    have := Real.rpow_pos_of_pos hu_pos (-2 : ℝ); positivity
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hw_pos (q - 1)).ne'
  rw [hsub, mul_left_comm, ← Real.rpow_add hw_pos, show q - 1 + (1 - q) = 0 by ring,
    Real.rpow_zero, mul_one]

/-- Critical-point identity $u_\gamma^{2 - 2p} - u_\gamma^{-2 - 2p} = 2\gamma$ for
`uCritP p γ`. -/
theorem uCritP_rpow_sub_eq {p γ : ℝ} (hp : p < 0) (hγ : 0 < γ) :
    (uCritP p γ) ^ (2 - 2 * p) - (uCritP p γ) ^ (-2 - 2 * p) = 2 * γ := by
  simpa using uCritPQ_rpow_sub_eq hp le_rfl hγ

/-- Minimum energy $\bar{E}_\gamma^* = \bar{E}_\gamma(u_\gamma)$. -/
noncomputable def minEnergyPQ (p q γ : ℝ) : ℝ := energyWellPQ p q γ (uCritPQ p q γ)

theorem minEnergyPQ_def (p q γ : ℝ) : minEnergyPQ p q γ = energyWellPQ p q γ (uCritPQ p q γ) := rfl

/-- Minimum energy $E_\gamma^* = E_\gamma(u_\gamma)$ ($q = 1$). -/
noncomputable def minEnergyP (p γ : ℝ) : ℝ := minEnergyPQ p 1 γ

theorem minEnergyP_def (p γ : ℝ) : minEnergyP p γ = minEnergyPQ p 1 γ := rfl

@[simp, grind =] theorem minEnergyPQ_one (p γ : ℝ) : minEnergyPQ p 1 γ = minEnergyP p γ := rfl

/-- Strict antitonicity of $\bar{E}_\gamma$ on $(0, u_\gamma]$ for $p < 0$, $q \ge 1$,
$\gamma > 0$. -/
theorem strictAntiOn_energyWellPQ_Ioc {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    StrictAntiOn (energyWellPQ p q γ) (Ioc 0 (uCritPQ p q γ)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hu₀_gt1 : 1 < uCritPQ p q γ := (uCritPQ_spec hp hq hγ).1
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (uCritPQ p q γ))
    ((continuousOn_energyWellPQ_Ioi p q γ).mono fun _ hx ↦ hx.1) fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  have hu_pos : 0 < u := hu.1
  rw [deriv_energyWellPQ_eq_weightedConstLHS hp.ne hq_pos.ne' hu_pos]
  have hlt_γ : weightedConstLHS p q (u ^ 2) < γ := by
    rcases le_or_gt u 1 with hle1 | hgt1
    · have hnonpos : weightedConstLHS p q (u ^ 2) ≤ 0 := by
        rw [weightedConstLHS_def]
        have husq_le1 : u ^ 2 ≤ 1 := by nlinarith
        have hinv : 1 ≤ (u ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hu_pos)).mpr husq_le1
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    · rw [← weightedConstLHS_uCritPQ_sq hp hq hγ]
      exact strictMonoOn_weightedConstLHS hp.le hq (by nlinarith : (1 : ℝ) ≤ u ^ 2)
        (by nlinarith : (1 : ℝ) ≤ (uCritPQ p q γ) ^ 2)
        (pow_lt_pow_left₀ hu.2 hu_pos.le two_ne_zero)
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- Strict monotonicity of $\bar{E}_\gamma$ on $[u_\gamma, \infty)$ for $p < 0$, $q \ge 1$,
$\gamma > 0$. -/
theorem strictMonoOn_energyWellPQ_Ici {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    StrictMonoOn (energyWellPQ p q γ) (Ici (uCritPQ p q γ)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hu₀_gt1 : 1 < uCritPQ p q γ := (uCritPQ_spec hp hq hγ).1
  refine strictMonoOn_of_deriv_pos (convex_Ici (uCritPQ p q γ))
    ((continuousOn_energyWellPQ_Ioi p q γ).mono fun _ hx ↦ (zero_lt_one.trans hu₀_gt1).trans_le hx)
    fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hu₀_pos : 0 < uCritPQ p q γ := zero_lt_one.trans hu₀_gt1
  have hu_pos : 0 < u := hu₀_pos.trans hu
  rw [deriv_energyWellPQ_eq_weightedConstLHS hp.ne hq_pos.ne' hu_pos,
    ← weightedConstLHS_uCritPQ_sq hp hq hγ]
  have h1_le_uc : (1 : ℝ) ≤ (uCritPQ p q γ) ^ 2 := by nlinarith [hu₀_gt1]
  have h1_le_u : (1 : ℝ) ≤ u ^ 2 := by
    have : 1 < u := hu₀_gt1.trans hu
    nlinarith
  have hgt_γ := strictMonoOn_weightedConstLHS hp.le hq h1_le_uc h1_le_u
    (pow_lt_pow_left₀ hu hu₀_pos.le two_ne_zero)
  exact mul_pos (by positivity) (by linarith)

/-- Global minimum bound $\bar{E}_\gamma^* \le \bar{E}_\gamma(u)$ on $(0, \infty)$. -/
theorem minEnergyPQ_le_energyWellPQ {p q γ u : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) (hu : 0 < u) :
    minEnergyPQ p q γ ≤ energyWellPQ p q γ u := by
  rw [minEnergyPQ_def]
  rcases le_or_gt u (uCritPQ p q γ) with hle | hgt
  · exact (strictAntiOn_energyWellPQ_Ioc hp hq hγ).antitoneOn ⟨hu, hle⟩
      ⟨zero_lt_one.trans (uCritPQ_spec hp hq hγ).1, le_rfl⟩ hle
  · exact (strictMonoOn_energyWellPQ_Ici hp hq hγ).monotoneOn le_rfl hgt.le hgt.le

/-- Existence and uniqueness of the lower turning point $u_- \in (0, u_\gamma)$ of
$\bar{E}_\gamma(u) = E$ for $E > \bar{E}_\gamma^*$. -/
theorem existsUnique_uMinusPQ {p q γ E : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    ∃! u : ℝ, u ∈ Ioo 0 (uCritPQ p q γ) ∧ energyWellPQ p q γ u = E := by
  set u₀ := uCritPQ p q γ
  have hu₀_pos : 0 < u₀ := zero_lt_one.trans (uCritPQ_spec hp hq hγ).1
  obtain ⟨a, ha_gt, ha_pos⟩ := ((tendsto_energyWellPQ_nhdsGT_zero hp hq hγ).eventually
    (Ioi_mem_atTop E) |>.and (Ioo_mem_nhdsGT hu₀_pos)).exists
  have ha_mem : a ∈ Ioo 0 u₀ := ha_pos
  have hmem : E ∈ Icc (energyWellPQ p q γ u₀) (energyWellPQ p q γ a) :=
    ⟨hE.le, (mem_Ioi.mp ha_gt).le⟩
  obtain ⟨u, hu_cc, hu_eq⟩ := intermediate_value_Icc' ha_mem.2.le
    ((continuousOn_energyWellPQ_Ioi p q γ).mono fun _ hx ↦ ha_mem.1.trans_le hx.1) hmem
  have hu_lt : u < u₀ := lt_of_le_of_ne hu_cc.2 fun h ↦ hE.ne' (hu_eq ▸ h ▸ rfl)
  have hu_oo : u ∈ Ioo 0 u₀ := ⟨ha_mem.1.trans_le hu_cc.1, hu_lt⟩
  exact ⟨u, ⟨hu_oo, hu_eq⟩, fun v ⟨hv_oo, hv_eq⟩ ↦
    (strictAntiOn_energyWellPQ_Ioc hp hq hγ).injOn ⟨hv_oo.1, hv_oo.2.le⟩ ⟨hu_oo.1, hu_oo.2.le⟩
      (hv_eq.trans hu_eq.symm)⟩

/-- Existence and uniqueness of the upper turning point $u_+ \in (u_\gamma, \infty)$ of
$\bar{E}_\gamma(u) = E$ for $E > \bar{E}_\gamma^*$. -/
theorem existsUnique_uPlusPQ {p q γ E : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    ∃! u : ℝ, u ∈ Ioi (uCritPQ p q γ) ∧ energyWellPQ p q γ u = E := by
  set u₀ := uCritPQ p q γ
  have hu₀_pos : 0 < u₀ := zero_lt_one.trans (uCritPQ_spec hp hq hγ).1
  obtain ⟨b, hb_gt, hb_ge⟩ := ((tendsto_energyWellPQ_atTop hp hq hγ).eventually
    (Ioi_mem_atTop E) |>.and (Ici_mem_atTop (u₀ + 1))).exists
  have hu₀_le_b : u₀ ≤ b := by linarith [mem_Ici.mp hb_ge]
  have hmem : E ∈ Icc (energyWellPQ p q γ u₀) (energyWellPQ p q γ b) :=
    ⟨hE.le, (mem_Ioi.mp hb_gt).le⟩
  obtain ⟨u, hu_cc, hu_eq⟩ := intermediate_value_Icc hu₀_le_b
    ((continuousOn_energyWellPQ_Ioi p q γ).mono fun _ hx ↦ hu₀_pos.trans_le hx.1) hmem
  have hu_gt : u₀ < u := lt_of_le_of_ne hu_cc.1 fun h ↦ by
    have : energyWellPQ p q γ u₀ = E := by rw [h, hu_eq]
    rw [← minEnergyPQ_def] at this; exact hE.ne this
  exact ⟨u, ⟨hu_gt, hu_eq⟩, fun v ⟨hv_gt, hv_eq⟩ ↦
    (strictMonoOn_energyWellPQ_Ici hp hq hγ).injOn hv_gt.le hu_gt.le (hv_eq.trans hu_eq.symm)⟩

/-- Lower turning point $u_-(p, q, \gamma, E) \in (0, u_\gamma)$ of $\bar{E}_\gamma(u) = E$. -/
noncomputable def uMinusPQ (p q γ E : ℝ) : ℝ := by
  classical
  exact if h : ∃ u : ℝ, u ∈ Ioo 0 (uCritPQ p q γ) ∧ energyWellPQ p q γ u = E then
    Classical.choose h else 1

theorem uMinusPQ_def (p q γ E : ℝ) :
    uMinusPQ p q γ E = (by
      classical
      exact if h : ∃ u : ℝ, u ∈ Ioo 0 (uCritPQ p q γ) ∧ energyWellPQ p q γ u = E then
        Classical.choose h else 1) := rfl

/-- Upper turning point $u_+(p, q, \gamma, E) \in (u_\gamma, \infty)$ of $\bar{E}_\gamma(u) = E$. -/
noncomputable def uPlusPQ (p q γ E : ℝ) : ℝ := by
  classical
  exact if h : ∃ u : ℝ, u ∈ Ioi (uCritPQ p q γ) ∧ energyWellPQ p q γ u = E then
    Classical.choose h else 1

theorem uPlusPQ_def (p q γ E : ℝ) :
    uPlusPQ p q γ E = (by
      classical
      exact if h : ∃ u : ℝ, u ∈ Ioi (uCritPQ p q γ) ∧ energyWellPQ p q γ u = E then
        Classical.choose h else 1) := rfl

/-- Unweighted lower turning point $u_-(p, \gamma, E)$ ($q = 1$). -/
noncomputable def uMinusP (p γ E : ℝ) : ℝ := uMinusPQ p 1 γ E

theorem uMinusP_def (p γ E : ℝ) : uMinusP p γ E = uMinusPQ p 1 γ E := rfl

@[simp, grind =] theorem uMinusPQ_one (p γ E : ℝ) : uMinusPQ p 1 γ E = uMinusP p γ E := rfl

/-- Unweighted upper turning point $u_+(p, \gamma, E)$ ($q = 1$). -/
noncomputable def uPlusP (p γ E : ℝ) : ℝ := uPlusPQ p 1 γ E

theorem uPlusP_def (p γ E : ℝ) : uPlusP p γ E = uPlusPQ p 1 γ E := rfl

@[simp, grind =] theorem uPlusPQ_one (p γ E : ℝ) : uPlusPQ p 1 γ E = uPlusP p γ E := rfl

/-- Specification of `uMinusPQ p q γ E` for $E > \bar{E}_\gamma^*$. -/
theorem uMinusPQ_spec {p q γ E : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    (0 < uMinusPQ p q γ E ∧ uMinusPQ p q γ E < uCritPQ p q γ) ∧
      energyWellPQ p q γ (uMinusPQ p q γ E) = E := by
  classical
  obtain ⟨u, hu, _⟩ := existsUnique_uMinusPQ hp hq hγ hE
  have hex : ∃ u : ℝ, u ∈ Ioo 0 (uCritPQ p q γ) ∧ energyWellPQ p q γ u = E := ⟨u, hu⟩
  rw [uMinusPQ_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Specification of `uPlusPQ p q γ E` for $E > \bar{E}_\gamma^*$. -/
theorem uPlusPQ_spec {p q γ E : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    uCritPQ p q γ < uPlusPQ p q γ E ∧ energyWellPQ p q γ (uPlusPQ p q γ E) = E := by
  classical
  obtain ⟨u, hu, _⟩ := existsUnique_uPlusPQ hp hq hγ hE
  have hex : ∃ u : ℝ, u ∈ Ioi (uCritPQ p q γ) ∧ energyWellPQ p q γ u = E := ⟨u, hu⟩
  rw [uPlusPQ_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Sublevel characterization: for $u > 0$ and $E > \bar{E}_\gamma^*$,
$\bar{E}_\gamma(u) < E \iff u \in (u_-, u_+)$ and
$\bar{E}_\gamma(u) = E \iff u \in \{u_-, u_+\}$. -/
theorem energyWellPQ_lt_and_eq_iff {p q γ E u : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) (hu : 0 < u) :
    (energyWellPQ p q γ u < E ↔ u ∈ Ioo (uMinusPQ p q γ E) (uPlusPQ p q γ E)) ∧
      (energyWellPQ p q γ u = E ↔ u = uMinusPQ p q γ E ∨ u = uPlusPQ p q γ E) := by
  obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp hq hγ hE
  obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp hq hγ hE
  have hanti := strictAntiOn_energyWellPQ_Ioc hp hq hγ
  have hmono := strictMonoOn_energyWellPQ_Ici hp hq hγ
  constructor
  · refine ⟨fun hlt ↦ ⟨?_, ?_⟩, fun ⟨hgt_m, hlt_p⟩ ↦ ?_⟩
    · by_contra! hle
      have := hanti.antitoneOn ⟨hu, hle.trans hum_lt.le⟩ ⟨hum_pos, hum_lt.le⟩ hle
      linarith
    · by_contra! hge
      have := hmono.monotoneOn hup_gt.le (hup_gt.le.trans hge) hge
      linarith
    · rcases le_or_gt u (uCritPQ p q γ) with hle | hgt
      · exact hum_eq ▸ hanti ⟨hum_pos, hum_lt.le⟩ ⟨hu, hle⟩ hgt_m
      · exact hup_eq ▸ hmono hgt.le hup_gt.le hlt_p
  · refine ⟨fun heq ↦ ?_, ?_⟩
    · rcases lt_trichotomy u (uCritPQ p q γ) with hlt | rfl | hgt
      · exact Or.inl (hanti.injOn ⟨hu, hlt.le⟩ ⟨hum_pos, hum_lt.le⟩ (heq.trans hum_eq.symm))
      · linarith [minEnergyPQ_def p q γ]
      · exact Or.inr (hmono.injOn hgt.le hup_gt.le (heq.trans hup_eq.symm))
    · rintro (rfl | rfl); exacts [hum_eq, hup_eq]

private lemma continuousAt_of_strictMonoOn_zero {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} {I : X → Set ℝ} {u : X → ℝ} {a₀ b₀ : ℝ} {z₀ : X}
    (hab : a₀ < u z₀ ∧ u z₀ < b₀)
    (hev : ∀ᶠ z in 𝓝 z₀, Ioo a₀ b₀ ⊆ I z ∧ u z ∈ I z ∧ F z (u z) = 0 ∧ StrictMonoOn (F z) (I z))
    (hcont : ∀ y ∈ Ioo a₀ b₀, ContinuousAt (fun z ↦ F z y) z₀) :
    ContinuousAt u z₀ := by
  obtain ⟨hsub₀, hu₀_mem, hFz₀, hmono₀⟩ := hev.self_of_nhds
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · set c' := max c ((a₀ + u z₀) / 2)
    have hc'_oo : c' ∈ Ioo a₀ b₀ := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
      (max_lt hc (by linarith)).trans hab.2⟩
    have hFc'_neg : F z₀ c' < 0 := hFz₀ ▸ hmono₀ (hsub₀ hc'_oo) hu₀_mem (max_lt hc (by linarith))
    filter_upwards [hev, (hcont c' hc'_oo).eventually (Iio_mem_nhds hFc'_neg)] with z
      ⟨hsub, hu_mem, hFz, hmono⟩ hFlt
    refine (le_max_left c ((a₀ + u z₀) / 2)).trans_lt ?_
    by_contra! hle; linarith [hmono.monotoneOn hu_mem (hsub hc'_oo) hle]
  · set c' := min c ((u z₀ + b₀) / 2)
    have hc'_oo : c' ∈ Ioo a₀ b₀ := ⟨hab.1.trans (lt_min hc (by linarith)),
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    have hFc'_pos : 0 < F z₀ c' := hFz₀ ▸ hmono₀ hu₀_mem (hsub₀ hc'_oo) (lt_min hc (by linarith))
    filter_upwards [hev, (hcont c' hc'_oo).eventually (Ioi_mem_nhds hFc'_pos)] with z
      ⟨hsub, hu_mem, hFz, hmono⟩ hFgt
    refine lt_of_lt_of_le ?_ (min_le_left c ((u z₀ + b₀) / 2))
    by_contra! hge; linarith [hmono.monotoneOn (hsub hc'_oo) hu_mem hge]

/-- Continuity of $\gamma \mapsto u_\gamma$ on $(0, \infty)$ for $p < 0$ and $q \ge 1$. -/
theorem continuousOn_uCritPQ {p q : ℝ} (hp : p < 0) (hq : 1 ≤ q) :
    ContinuousOn (uCritPQ p q) (Ioi 0) := fun γ₀ hγ₀ ↦ by
  have hγ₀_pos : 0 < γ₀ := hγ₀
  apply ContinuousAt.continuousWithinAt
  have hu₀_gt1 : 1 < uCritPQ p q γ₀ := (uCritPQ_spec hp hq hγ₀_pos).1
  refine continuousAt_of_strictMonoOn_zero (F := fun γ y ↦ weightedConstLHS p q (y ^ 2) - γ)
    (I := fun _ ↦ Ioi 1) (a₀ := 1) (b₀ := uCritPQ p q γ₀ + 1) ⟨hu₀_gt1, by linarith⟩ ?_
    fun _ _ ↦ continuousAt_const.sub continuousAt_id
  filter_upwards [Ioi_mem_nhds hγ₀_pos] with γ hγ_pos
  refine ⟨fun _ hx ↦ hx.1, (uCritPQ_spec hp hq hγ_pos).1,
    sub_eq_zero.mpr (weightedConstLHS_uCritPQ_sq hp hq hγ_pos), fun y₁ hy₁ y₂ hy₂ hlt ↦ ?_⟩
  have hy₁' : 1 < y₁ := mem_Ioi.mp hy₁
  have hy₂' : 1 < y₂ := mem_Ioi.mp hy₂
  have h1y₁ : (1 : ℝ) ≤ y₁ ^ 2 := by nlinarith
  have h1y₂ : (1 : ℝ) ≤ y₂ ^ 2 := by nlinarith
  exact sub_lt_sub_right (strictMonoOn_weightedConstLHS hp.le hq h1y₁ h1y₂
    (pow_lt_pow_left₀ hlt (zero_lt_one.trans hy₁').le two_ne_zero)) γ

/-- Continuity of $\gamma \mapsto \bar{E}_\gamma^*$ on $(0, \infty)$ for $p < 0$ and $q \ge 1$. -/
theorem continuousOn_minEnergyPQ {p q : ℝ} (hp : p < 0) (hq : 1 ≤ q) :
    ContinuousOn (minEnergyPQ p q) (Ioi 0) := fun γ hγ ↦ by
  have hγ_pos : 0 < γ := hγ
  have hu_cont : ContinuousAt (uCritPQ p q) γ :=
    (continuousOn_uCritPQ hp hq γ hγ).continuousAt (Ioi_mem_nhds hγ_pos)
  have hu_pos : 0 < uCritPQ p q γ := zero_lt_one.trans (uCritPQ_spec hp hq hγ_pos).1
  have hw_pos : 0 < (uCritPQ p q γ) ^ 2 + (uCritPQ p q γ) ^ (-2 : ℝ) := by
    have := Real.rpow_pos_of_pos hu_pos (-2 : ℝ); positivity
  exact (((((hu_cont.pow 2).add (hu_cont.rpow_const (Or.inl hu_pos.ne'))).rpow_const
    (Or.inl hw_pos.ne')).div_const q).sub
    (((continuousAt_id.const_mul (2 ^ q)).div_const p).mul
      (hu_cont.rpow_const (Or.inl hu_pos.ne')))).continuousWithinAt

/-- Joint continuity of $(\gamma, E) \mapsto u_+(p, q, \gamma, E)$ on
$\{(\gamma, E) \mid \gamma > 0 \land \bar{E}_\gamma^* < E\}$. -/
theorem continuousOn_uPlusPQ {p q : ℝ} (hp : p < 0) (hq : 1 ≤ q) :
    ContinuousOn (fun x : ℝ × ℝ ↦ uPlusPQ p q x.1 x.2)
      {x : ℝ × ℝ | 0 < x.1 ∧ minEnergyPQ p q x.1 < x.2} := by
  rintro ⟨γ₀, E₀⟩ ⟨hγ₀, hE₀⟩
  apply ContinuousAt.continuousWithinAt; dsimp only at hγ₀ hE₀
  obtain ⟨hu₀_gt, _⟩ := uPlusPQ_spec hp hq hγ₀ hE₀
  set a₀ := (uCritPQ p q γ₀ + uPlusPQ p q γ₀ E₀) / 2
  have hcrit_cont : ContinuousAt (fun x : ℝ × ℝ ↦ uCritPQ p q x.1) (γ₀, E₀) :=
    ContinuousAt.comp (f := Prod.fst) (g := uCritPQ p q)
      ((continuousOn_uCritPQ hp hq γ₀ hγ₀).continuousAt (Ioi_mem_nhds hγ₀))
      continuous_fst.continuousAt
  have hmin_cont : ContinuousAt (fun x : ℝ × ℝ ↦ minEnergyPQ p q x.1) (γ₀, E₀) :=
    ContinuousAt.comp (f := Prod.fst) (g := minEnergyPQ p q)
      ((continuousOn_minEnergyPQ hp hq γ₀ hγ₀).continuousAt (Ioi_mem_nhds hγ₀))
      continuous_fst.continuousAt
  have hE_open : ∀ᶠ x : ℝ × ℝ in 𝓝 (γ₀, E₀), minEnergyPQ p q x.1 < x.2 :=
    ((hmin_cont.sub continuous_snd.continuousAt).eventually
      (Iio_mem_nhds (sub_neg.mpr hE₀))).mono fun _ hx ↦ sub_neg.mp hx
  refine continuousAt_of_strictMonoOn_zero (F := fun x y ↦ energyWellPQ p q x.1 y - x.2)
    (I := fun x ↦ Ioi (uCritPQ p q x.1)) (a₀ := a₀) (b₀ := uPlusPQ p q γ₀ E₀ + 1)
    ⟨by dsimp [a₀]; linarith, by linarith⟩ ?_ fun y _ ↦ ?_
  · have hcrit_lt_ev : ∀ᶠ x : ℝ × ℝ in 𝓝 (γ₀, E₀), uCritPQ p q x.1 < a₀ :=
      hcrit_cont.eventually (Iio_mem_nhds (by dsimp [a₀]; linarith))
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hγ₀), hE_open,
      hcrit_lt_ev] with ⟨γ, E⟩ hγ hE hcrit_lt
    obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp hq hγ hE
    exact ⟨fun _ hy ↦ hcrit_lt.trans hy.1, hup_gt, sub_eq_zero.mpr hup_eq,
      fun _ hy₁ _ hy₂ hlt ↦ sub_lt_sub_right
        (strictMonoOn_energyWellPQ_Ici hp hq hγ hy₁.le hy₂.le hlt) E⟩
  · exact (((continuousAt_const (y := (y ^ 2 + y ^ (-2 : ℝ)) ^ q / q)).sub
      (((continuous_fst.continuousAt.const_mul (2 ^ q)).div_const p).mul
        (continuousAt_const (y := y ^ (2 * p))))).sub continuous_snd.continuousAt)

/-- Joint continuity of $(\gamma, E) \mapsto u_-(p, q, \gamma, E)$ on
$\{(\gamma, E) \mid \gamma > 0 \land \bar{E}_\gamma^* < E\}$. -/
theorem continuousOn_uMinusPQ {p q : ℝ} (hp : p < 0) (hq : 1 ≤ q) :
    ContinuousOn (fun x : ℝ × ℝ ↦ uMinusPQ p q x.1 x.2)
      {x : ℝ × ℝ | 0 < x.1 ∧ minEnergyPQ p q x.1 < x.2} := by
  rintro ⟨γ₀, E₀⟩ ⟨hγ₀, hE₀⟩
  apply ContinuousAt.continuousWithinAt; dsimp only at hγ₀ hE₀
  obtain ⟨⟨hu₀_pos, hu₀_lt⟩, _⟩ := uMinusPQ_spec hp hq hγ₀ hE₀
  set b₀ := (uMinusPQ p q γ₀ E₀ + uCritPQ p q γ₀) / 2
  have hcrit_cont : ContinuousAt (fun x : ℝ × ℝ ↦ uCritPQ p q x.1) (γ₀, E₀) :=
    ContinuousAt.comp (f := Prod.fst) (g := uCritPQ p q)
      ((continuousOn_uCritPQ hp hq γ₀ hγ₀).continuousAt (Ioi_mem_nhds hγ₀))
      continuous_fst.continuousAt
  have hmin_cont : ContinuousAt (fun x : ℝ × ℝ ↦ minEnergyPQ p q x.1) (γ₀, E₀) :=
    ContinuousAt.comp (f := Prod.fst) (g := minEnergyPQ p q)
      ((continuousOn_minEnergyPQ hp hq γ₀ hγ₀).continuousAt (Ioi_mem_nhds hγ₀))
      continuous_fst.continuousAt
  have hE_open : ∀ᶠ x : ℝ × ℝ in 𝓝 (γ₀, E₀), minEnergyPQ p q x.1 < x.2 :=
    ((hmin_cont.sub continuous_snd.continuousAt).eventually
      (Iio_mem_nhds (sub_neg.mpr hE₀))).mono fun _ hx ↦ sub_neg.mp hx
  refine continuousAt_of_strictMonoOn_zero (F := fun x y ↦ x.2 - energyWellPQ p q x.1 y)
    (I := fun x ↦ Ioo 0 (uCritPQ p q x.1)) (a₀ := uMinusPQ p q γ₀ E₀ / 2) (b₀ := b₀)
    ⟨by linarith, by dsimp [b₀]; linarith⟩ ?_ fun y _ ↦ ?_
  · have hcrit_gt_ev : ∀ᶠ x : ℝ × ℝ in 𝓝 (γ₀, E₀), b₀ < uCritPQ p q x.1 :=
      hcrit_cont.eventually (Ioi_mem_nhds (by dsimp [b₀]; linarith))
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hγ₀), hE_open,
      hcrit_gt_ev] with ⟨γ, E⟩ hγ hE hcrit_gt
    obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp hq hγ hE
    exact ⟨fun _ hy ↦ ⟨by linarith [hy.1], hy.2.trans hcrit_gt⟩, ⟨hum_pos, hum_lt⟩,
      sub_eq_zero.mpr hum_eq.symm, fun _ hy₁ _ hy₂ hlt ↦ sub_lt_sub_left
        (strictAntiOn_energyWellPQ_Ioc hp hq hγ ⟨hy₁.1, hy₁.2.le⟩ ⟨hy₂.1, hy₂.2.le⟩ hlt) E⟩
  · exact (continuous_snd.continuousAt.sub
      ((continuousAt_const (y := (y ^ 2 + y ^ (-2 : ℝ)) ^ q / q)).sub
        (((continuous_fst.continuousAt.const_mul (2 ^ q)).div_const p).mul
          (continuousAt_const (y := y ^ (2 * p))))))

/-- Monotonicity and asymptotics of the weighted turning points $u_\pm(p, q, \gamma, E)$ in
$E$, together with the
ordering $0 < u_-^{(2)} < u_-^{(1)} < u_+^{(1)} < u_+^{(2)}$ for $\gamma_1 > \gamma_2 > 0$. -/
theorem lemma_2_1_weighted {p q : ℝ} (hp : p < 0) (hq : 1 ≤ q) :
    (∀ γ > 0, StrictMonoOn (uPlusPQ p q γ) (Ioi (minEnergyPQ p q γ)) ∧
      StrictAntiOn (uMinusPQ p q γ) (Ioi (minEnergyPQ p q γ)) ∧
      Tendsto (uPlusPQ p q γ) atTop atTop ∧
      Tendsto (uMinusPQ p q γ) atTop (𝓝 0)) ∧
    ∀ {γ₁ γ₂ E : ℝ}, 0 < γ₂ → γ₂ < γ₁ → minEnergyPQ p q γ₁ < E → minEnergyPQ p q γ₂ < E →
      0 < uMinusPQ p q γ₂ E ∧ uMinusPQ p q γ₂ E < uMinusPQ p q γ₁ E ∧
        uMinusPQ p q γ₁ E < uPlusPQ p q γ₁ E ∧ uPlusPQ p q γ₁ E < uPlusPQ p q γ₂ E := by
  refine ⟨fun γ hγ ↦ ⟨?_, ?_, ?_, ?_⟩, fun {γ₁ γ₂ E} hγ₂ hγ_lt hE₁ hE₂ ↦ ?_⟩
  · intro E₁ hE₁ E₂ hE₂ hlt
    obtain ⟨hup₁_gt, hup₁_eq⟩ := uPlusPQ_spec hp hq hγ hE₁
    obtain ⟨hup₂_gt, hup₂_eq⟩ := uPlusPQ_spec hp hq hγ hE₂
    by_contra! hge
    linarith [(strictMonoOn_energyWellPQ_Ici hp hq hγ).monotoneOn hup₂_gt.le hup₁_gt.le hge]
  · intro E₁ hE₁ E₂ hE₂ hlt
    obtain ⟨⟨hum₁_pos, hum₁_lt⟩, hum₁_eq⟩ := uMinusPQ_spec hp hq hγ hE₁
    obtain ⟨⟨hum₂_pos, hum₂_lt⟩, hum₂_eq⟩ := uMinusPQ_spec hp hq hγ hE₂
    by_contra! hle
    linarith [(strictAntiOn_energyWellPQ_Ioc hp hq hγ).antitoneOn
      ⟨hum₁_pos, hum₁_lt.le⟩ ⟨hum₂_pos, hum₂_lt.le⟩ hle]
  · rw [tendsto_atTop_atTop]
    intro M
    set B := max M (uCritPQ p q γ + 1)
    refine ⟨max (minEnergyPQ p q γ + 1) (energyWellPQ p q γ B + 1), fun E hE ↦ ?_⟩
    have hE_gt : minEnergyPQ p q γ < E := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hE)
    obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp hq hγ hE_gt
    have hEB : energyWellPQ p q γ B < energyWellPQ p q γ (uPlusPQ p q γ E) := by
      rw [hup_eq]; exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hE)
    have hB_ge : uCritPQ p q γ ≤ B := by dsimp [B]; linarith [le_max_right M (uCritPQ p q γ + 1)]
    refine (le_max_left M (uCritPQ p q γ + 1)).trans ?_
    by_contra! hlt
    linarith [(strictMonoOn_energyWellPQ_Ici hp hq hγ).monotoneOn hup_gt.le hB_ge hlt.le]
  · rw [tendsto_order]
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · filter_upwards [Ioi_mem_atTop (minEnergyPQ p q γ)] with E hE
      exact hc.trans (uMinusPQ_spec hp hq hγ hE).1.1
    · set b := min (c / 2) (uCritPQ p q γ / 2)
      have hb_pos : 0 < b := lt_min (by linarith)
        (div_pos (zero_lt_one.trans (uCritPQ_spec hp hq hγ).1) zero_lt_two)
      have hb_le : b ≤ uCritPQ p q γ := (min_le_right _ _).trans
        (by linarith [zero_lt_one.trans (uCritPQ_spec hp hq hγ).1])
      filter_upwards [Ioi_mem_atTop (max (minEnergyPQ p q γ) (energyWellPQ p q γ b))] with E hE
      have hE_gt : minEnergyPQ p q γ < E := (le_max_left _ _).trans_lt hE
      obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp hq hγ hE_gt
      have hEb : energyWellPQ p q γ b < energyWellPQ p q γ (uMinusPQ p q γ E) :=
        hum_eq.symm ▸ (le_max_right _ _).trans_lt hE
      refine lt_of_lt_of_le ?_ ((min_le_left (c / 2) (uCritPQ p q γ / 2)).trans (by linarith))
      by_contra! hge
      linarith [(strictAntiOn_energyWellPQ_Ioc hp hq hγ).antitoneOn ⟨hb_pos, hb_le⟩
        ⟨hum_pos, hum_lt.le⟩ hge]
  · have hγ₁ : 0 < γ₁ := hγ₂.trans hγ_lt
    obtain ⟨⟨hum₁_pos, hum₁_lt⟩, hum₁_eq⟩ := uMinusPQ_spec hp hq hγ₁ hE₁
    obtain ⟨hup₁_gt, hup₁_eq⟩ := uPlusPQ_spec hp hq hγ₁ hE₁
    obtain ⟨⟨hum₂_pos, _⟩, _⟩ := uMinusPQ_spec hp hq hγ₂ hE₂
    have hup₁_pos : 0 < uPlusPQ p q γ₁ E := hum₁_pos.trans (hum₁_lt.trans hup₁_gt)
    have hlt_well : ∀ u > 0, energyWellPQ p q γ₂ u < energyWellPQ p q γ₁ u := fun u hu ↦ by
      rw [energyWellPQ_def, energyWellPQ_def]
      have hcoef : 2 ^ q * γ₁ / p < 2 ^ q * γ₂ / p :=
        div_lt_div_of_neg_of_lt hp (mul_lt_mul_of_pos_left hγ_lt (by positivity))
      linarith [mul_lt_mul_of_pos_right hcoef (Real.rpow_pos_of_pos hu (2 * p))]
    have hm_in := ((energyWellPQ_lt_and_eq_iff hp hq hγ₂ hE₂ hum₁_pos).1).mp
      (by simpa [hum₁_eq] using hlt_well _ hum₁_pos)
    have hp_in := ((energyWellPQ_lt_and_eq_iff hp hq hγ₂ hE₂ hup₁_pos).1).mp
      (by simpa [hup₁_eq] using hlt_well _ hup₁_pos)
    exact ⟨hum₂_pos, hm_in.1, hum₁_lt.trans hup₁_gt, hp_in.2⟩

/-- Monotonicity, asymptotics, and $\gamma$-comparison of the unweighted turning points
$u_\pm(p, \gamma, E)$. -/
theorem lemma_2_1 {p : ℝ} (hp : p < 0) :
    (∀ γ > 0, StrictMonoOn (uPlusP p γ) (Ioi (minEnergyP p γ)) ∧
      StrictAntiOn (uMinusP p γ) (Ioi (minEnergyP p γ)) ∧
      Tendsto (uPlusP p γ) atTop atTop ∧
      Tendsto (uMinusP p γ) atTop (𝓝 0)) ∧
    ∀ {γ₁ γ₂ E : ℝ}, 0 < γ₂ → γ₂ < γ₁ → minEnergyP p γ₁ < E → minEnergyP p γ₂ < E →
      0 < uMinusP p γ₂ E ∧ uMinusP p γ₂ E < uMinusP p γ₁ E ∧
        uMinusP p γ₁ E < uPlusP p γ₁ E ∧ uPlusP p γ₁ E < uPlusP p γ₂ E := by
  have h := lemma_2_1_weighted hp le_rfl
  change (∀ γ > 0, StrictMonoOn (uPlusP p γ) (Ioi (minEnergyP p γ)) ∧
      StrictAntiOn (uMinusP p γ) (Ioi (minEnergyP p γ)) ∧
      Tendsto (uPlusP p γ) atTop atTop ∧
      Tendsto (uMinusP p γ) atTop (𝓝 0)) ∧
    ∀ {γ₁ γ₂ E : ℝ}, 0 < γ₂ → γ₂ < γ₁ → minEnergyP p γ₁ < E → minEnergyP p γ₂ < E →
      0 < uMinusP p γ₂ E ∧ uMinusP p γ₂ E < uMinusP p γ₁ E ∧
        uMinusP p γ₁ E < uPlusP p γ₁ E ∧ uPlusP p γ₁ E < uPlusP p γ₂ E at h
  exact h


end Papers.arxiv_2405_04301
