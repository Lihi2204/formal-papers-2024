module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.Hamiltonian
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Vector Fields and Invariant Circular Subspace

This module verifies the exact Hamiltonian equations of motion derived from the $h$-averaged and
coplanar secular Hamiltonians of `arXiv:2405.14593v1` (Sections 3.2, 4.1, 5, and Appendix A):

* `rHAVFieldX`, `rHAVFieldY`, `rHAVField`: the slow-fast Delaunay $h$-averaged vector field
  `\eqref{Eq:EMotMoy}` (`\dot x = \partial_y H_{\AV}`, `\dot y = -\partial_x H_{\AV}`), proved via
  `hasDerivAt_rHAV_y` and `hasDerivAt_rHAV_x`.
* `calHAVFieldXi`, `calHAVFieldEta`, `calHAVField`: the Poincaré $h$-averaged vector field
  `\eqref{Eq:EMotMoyorigin}` (`\dot \xi = -\partial_\eta \mathcal{H}_{\AV}`,
  `\dot \eta = \partial_\xi \mathcal{H}_{\AV}`), proved via `hasDerivAt_calHAV_eta` and
  `hasDerivAt_calHAV_xi`.
* `hasDerivAt_calHCP_eta_zero`, `hasDerivAt_calHCP_xi_zero`: vanishing of `\partial_\eta` and
  `\partial_\xi` of `\mathcal{H}_{\CP}` along `\Pi = {\eta = \xi = 0}`, proving flow invariance.
* `calHCPCirc`, `calHCPCircDotH`, `calHCPCircDotGamma`, `calHCPCirc_eq`,
  `hasDerivAt_calHCPCirc_Gamma`, `hasDerivAt_calHCPCirc_h`: restriction of `\mathcal{H}_{\CP}` to
  `\Pi` and verification of the circular differential equations in Theorem
  `\ref{thm:existence_periodic_orbits}`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real

/-! ### Derivative Helpers for Radial Factor `y^{-5}` and `√P_1` -/

private lemma hasDerivAt_inv_pow_five {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ (t ^ 5)⁻¹) (-5 * (y ^ 6)⁻¹) y := by
  have hp : y ^ 5 ≠ 0 := pow_ne_zero 5 hy
  have hd := (hasDerivAt_pow 5 y).fun_inv hp
  refine hd.congr_deriv ?_
  norm_num
  field_simp [hy]

private lemma hasDerivAt_sqrt_P1 {y Γ : ℝ} (hp1 : 0 < P1 y Γ) :
    HasDerivAt (fun t ↦ Real.sqrt (P1 t Γ)) (P1' y Γ / (2 * Real.sqrt (P1 y Γ))) y := by
  have hd := (Real.hasStrictDerivAt_sqrt hp1.ne').hasDerivAt.comp y (P1_deriv y Γ)
  refine hd.congr_deriv ?_
  ring

private lemma hasDerivAt_calA0Alpha {L y Γ : ℝ} :
    HasDerivAt (fun t ↦ calA0Alpha L t Γ)
      (P0' y Γ * (L + (alpha L) ^ 3 * d0 * Q0 L y) +
        P0 y Γ * ((alpha L) ^ 3 * d0 * Q0' L y)) y := by
  have hL : HasDerivAt (fun t ↦ L + (alpha L) ^ 3 * d0 * Q0 L t)
      ((alpha L) ^ 3 * d0 * Q0' L y) y := by
    have hq := (Q0_deriv L y).const_mul ((alpha L) ^ 3 * d0)
    simpa only [zero_add] using (hasDerivAt_const y L).fun_add hq
  exact (P0_deriv y Γ).fun_mul hL

private lemma hasDerivAt_calA0Alpha_div_pow5 {L y Γ : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ calA0Alpha L t Γ / t ^ 5) (-(calB0Alpha L y Γ) / (2 * y ^ 6)) y := by
  have hp5 : y ^ 5 ≠ 0 := pow_ne_zero 5 hy
  have hd : HasDerivAt (fun t ↦ calA0Alpha L t Γ * (t ^ 5)⁻¹)
      ((P0' y Γ * (L + (alpha L) ^ 3 * d0 * Q0 L y) +
          P0 y Γ * ((alpha L) ^ 3 * d0 * Q0' L y)) * (y ^ 5)⁻¹ +
        calA0Alpha L y Γ * (-5 * (y ^ 6)⁻¹)) y :=
    hasDerivAt_calA0Alpha.fun_mul (hasDerivAt_inv_pow_five hy)
  have hd' : HasDerivAt (fun t ↦ calA0Alpha L t Γ / t ^ 5)
      ((P0' y Γ * (L + (alpha L) ^ 3 * d0 * Q0 L y) +
          P0 y Γ * ((alpha L) ^ 3 * d0 * Q0' L y)) * (y ^ 5)⁻¹ +
        calA0Alpha L y Γ * (-5 * (y ^ 6)⁻¹)) y := by
    simpa only [div_eq_mul_inv] using hd
  refine hd'.congr_deriv ?_
  rw [calB0Alpha_eq, calA0Alpha_def]
  field_simp [hy, hp5]
  ring

private lemma hasDerivAt_sqrtP1_Q1_div_pow5 {L y Γ : ℝ} (hy : y ≠ 0) (hp1 : 0 < P1 y Γ) :
    HasDerivAt (fun t ↦ Real.sqrt (P1 t Γ) * Q1 L t Γ / t ^ 5)
      (-(calB1 L y Γ) / (2 * d1 * y ^ 6 * Real.sqrt (P1 y Γ))) y := by
  have hd1 : d1 ≠ 0 := d1_pos.ne'
  have hs_ne : Real.sqrt (P1 y Γ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hp1_sq : Real.sqrt (P1 y Γ) ^ 2 = P1 y Γ := Real.sq_sqrt hp1.le
  have hprod : HasDerivAt (fun t ↦ Real.sqrt (P1 t Γ) * Q1 L t Γ)
      ((P1' y Γ / (2 * Real.sqrt (P1 y Γ))) * Q1 L y Γ +
        Real.sqrt (P1 y Γ) * Q1' L y Γ) y :=
    (hasDerivAt_sqrt_P1 hp1).fun_mul (Q1_deriv L y Γ)
  have hd : HasDerivAt (fun t ↦ (Real.sqrt (P1 t Γ) * Q1 L t Γ) * (t ^ 5)⁻¹)
      (((P1' y Γ / (2 * Real.sqrt (P1 y Γ))) * Q1 L y Γ +
          Real.sqrt (P1 y Γ) * Q1' L y Γ) * (y ^ 5)⁻¹ +
        (Real.sqrt (P1 y Γ) * Q1 L y Γ) * (-5 * (y ^ 6)⁻¹)) y :=
    hprod.fun_mul (hasDerivAt_inv_pow_five hy)
  simp_rw [div_eq_mul_inv]
  refine hd.congr_deriv ?_
  rw [calB1_def]
  simp only [inv_eq_one_div]
  field_simp [hy, hd1, hs_ne]
  rw [hp1_sq]
  ring

private lemma hasDerivAt_sqrtP1_Qt1_div_pow5 {L y Γ : ℝ} (hy : y ≠ 0) (hp1 : 0 < P1 y Γ) :
    HasDerivAt (fun t ↦ Real.sqrt (P1 t Γ) * Qt1 L t Γ / t ^ 5)
      (-(calBt1 L y Γ) / (2 * d1 * y ^ 6 * Real.sqrt (P1 y Γ))) y := by
  have hd1 : d1 ≠ 0 := d1_pos.ne'
  have hs_ne : Real.sqrt (P1 y Γ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hp1_sq : Real.sqrt (P1 y Γ) ^ 2 = P1 y Γ := Real.sq_sqrt hp1.le
  have hprod : HasDerivAt (fun t ↦ Real.sqrt (P1 t Γ) * Qt1 L t Γ)
      ((P1' y Γ / (2 * Real.sqrt (P1 y Γ))) * Qt1 L y Γ +
        Real.sqrt (P1 y Γ) * Qt1' L y Γ) y :=
    (hasDerivAt_sqrt_P1 hp1).fun_mul (Qt1_deriv L y Γ)
  have hd : HasDerivAt (fun t ↦ (Real.sqrt (P1 t Γ) * Qt1 L t Γ) * (t ^ 5)⁻¹)
      (((P1' y Γ / (2 * Real.sqrt (P1 y Γ))) * Qt1 L y Γ +
          Real.sqrt (P1 y Γ) * Qt1' L y Γ) * (y ^ 5)⁻¹ +
        (Real.sqrt (P1 y Γ) * Qt1 L y Γ) * (-5 * (y ^ 6)⁻¹)) y :=
    hprod.fun_mul (hasDerivAt_inv_pow_five hy)
  simp_rw [div_eq_mul_inv]
  refine hd.congr_deriv ?_
  rw [calBt1_def]
  simp only [inv_eq_one_div]
  field_simp [hy, hd1, hs_ne]
  rw [hp1_sq]
  ring

/-! ### Slow-Fast Delaunay $h$-Averaged Vector Field (`\eqref{Eq:EMotMoy}`) -/

/-- The `x`-component of the Delaunay $h$-averaged Hamiltonian vector field (`\dot x = \partial_y
H_{\AV}`) from `\eqref{Eq:EMotMoy}`. -/
noncomputable def rHAVFieldX (L y Γ x : ℝ) : ℝ :=
  -(rho0 / (256 * L ^ 4 * y ^ 6 * Real.sqrt (P1 y Γ))) *
    (Real.sqrt (P1 y Γ) * calB0Alpha L y Γ + (alpha L) ^ 3 * calB1 L y Γ * Real.cos x)

/-- The `y`-component of the Delaunay $h$-averaged Hamiltonian vector field (`\dot y = -\partial_x
H_{\AV}`) from `\eqref{Eq:EMotMoy}`. -/
noncomputable def rHAVFieldY (L y Γ x : ℝ) : ℝ :=
  (rho0 * (alpha L) ^ 3 / (128 * L ^ 4 * y ^ 5)) *
    Real.sqrt (P1 y Γ) * calA1 L y Γ * Real.sin x

/-- Full planar vector field `(x, y) ↦ (\dot x, \dot y)` of the slow-fast Delaunay $h$-averaged
system `\eqref{Eq:EMotMoy}`. -/
noncomputable def rHAVField (L Γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (rHAVFieldX L p.2 Γ p.1, rHAVFieldY L p.2 Γ p.1)

lemma hasDerivAt_rHAV_y {L y Γ x : ℝ} (hL : L ≠ 0) (hy : y ≠ 0) (hp1 : 0 < P1 y Γ) :
    HasDerivAt (fun t ↦ rHAV L t Γ x) (rHAVFieldX L y Γ x) y := by
  have hs_ne : Real.sqrt (P1 y Γ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hd1 : d1 ≠ 0 := d1_pos.ne'
  let f : ℝ → ℝ := fun t ↦
    (rho0 / (128 * L ^ 4)) *
      (calA0Alpha L t Γ / t ^ 5 +
        ((alpha L) ^ 3 * d1 * Real.cos x) * (Real.sqrt (P1 t Γ) * Q1 L t Γ / t ^ 5))
  have hf_eq : ∀ᶠ t in nhds y, rHAV L t Γ x = f t := by
    have hne : ∀ᶠ t in nhds y, t ≠ 0 := continuousAt_id.eventually_ne hy
    filter_upwards [hne] with t ht
    rw [rHAV_eq_poly hL ht]
    dsimp [f]
    rw [calA1_def]
    ring
  have hf_deriv : HasDerivAt f (rHAVFieldX L y Γ x) y := by
    have hsum := (hasDerivAt_calA0Alpha_div_pow5 (L := L) (Γ := Γ) hy).fun_add
      ((hasDerivAt_sqrtP1_Q1_div_pow5 (L := L) (Γ := Γ) hy hp1).const_mul
        ((alpha L) ^ 3 * d1 * Real.cos x))
    have hmul := hsum.const_mul (rho0 / (128 * L ^ 4))
    refine hmul.congr_deriv ?_
    dsimp [rHAVFieldX]
    field_simp [hL, hy, hs_ne, hd1]
    ring
  exact hf_deriv.congr_of_eventuallyEq hf_eq

lemma hasDerivAt_rHAV_x {L y Γ x : ℝ} (hL : L ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ rHAV L y Γ t) (-(rHAVFieldY L y Γ x)) x := by
  let f : ℝ → ℝ := fun t ↦
    rho0 / (128 * L ^ 4 * y ^ 5) *
      (calA0Alpha L y Γ + (alpha L) ^ 3 * Real.sqrt (P1 y Γ) * calA1 L y Γ * Real.cos t)
  have hf_eq : (fun t ↦ rHAV L y Γ t) = f := by
    funext t
    exact rHAV_eq_poly hL hy
  rw [hf_eq]
  have hcos : HasDerivAt (fun t ↦ calA0Alpha L y Γ +
      (alpha L) ^ 3 * Real.sqrt (P1 y Γ) * calA1 L y Γ * Real.cos t)
      (0 + (alpha L) ^ 3 * Real.sqrt (P1 y Γ) * calA1 L y Γ * (-Real.sin x)) x :=
    (hasDerivAt_const x (calA0Alpha L y Γ)).fun_add
      ((Real.hasDerivAt_cos x).const_mul ((alpha L) ^ 3 * Real.sqrt (P1 y Γ) * calA1 L y Γ))
  have hf_deriv : HasDerivAt f
      (rho0 / (128 * L ^ 4 * y ^ 5) *
        (0 + (alpha L) ^ 3 * Real.sqrt (P1 y Γ) * calA1 L y Γ * (-Real.sin x))) x :=
    hcos.const_mul (rho0 / (128 * L ^ 4 * y ^ 5))
  refine hf_deriv.congr_deriv ?_
  dsimp [rHAVFieldY]
  ring

/-! ### Poincaré $h$-Averaged Vector Field (`\eqref{Eq:EMotMoyorigin}`) -/

/-- The `ξ`-component of the Poincaré $h$-averaged Hamiltonian vector field
(`\dot ξ = -\partial_\eta \mathcal{H}_{\AV}`) from `\eqref{Eq:EMotMoyorigin}`. -/
noncomputable def calHAVFieldXi (L η Γ ξ : ℝ) : ℝ :=
  let y := yPoincare L η ξ;
  -(rho0 / (512 * L ^ 4 * y ^ 6 * Real.sqrt (P1 y Γ))) * η *
    (Real.sqrt (P1 y Γ) * calB0Alpha L y Γ -
      8 * y * (alpha L) ^ 3 * d1 * P1 y Γ * Qt1 L y Γ +
      (alpha L) ^ 3 * calBt1 L y Γ * (ξ ^ 2 - η ^ 2))

/-- The `η`-component of the Poincaré $h$-averaged Hamiltonian vector field
(`\dot η = \partial_\xi \mathcal{H}_{\AV}`) from `\eqref{Eq:EMotMoyorigin}`. -/
noncomputable def calHAVFieldEta (L η Γ ξ : ℝ) : ℝ :=
  let y := yPoincare L η ξ;
  (rho0 / (512 * L ^ 4 * y ^ 6 * Real.sqrt (P1 y Γ))) * ξ *
    (Real.sqrt (P1 y Γ) * calB0Alpha L y Γ +
      8 * y * (alpha L) ^ 3 * d1 * P1 y Γ * Qt1 L y Γ +
      (alpha L) ^ 3 * calBt1 L y Γ * (ξ ^ 2 - η ^ 2))

/-- Full planar vector field `(ξ, η) ↦ (\dot ξ, \dot η)` of the Poincaré $h$-averaged system
`\eqref{Eq:EMotMoyorigin}`. -/
noncomputable def calHAVField (L Γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (calHAVFieldXi L p.2 Γ p.1, calHAVFieldEta L p.2 Γ p.1)

private lemma y_sub_gamma_pos_of_pos_P1 {y Γ : ℝ} (hy : 0 < y) (hp1 : 0 < P1 y Γ) :
    0 < y - Γ := by
  rw [P1_def] at hp1
  rcases mul_pos_iff.mp hp1 with ⟨h1, _⟩ | ⟨_, _⟩
  · exact h1
  · linarith

lemma hasDerivAt_calHAV_eta {L η Γ ξ : ℝ} (hL : L ≠ 0) (hy : 0 < yPoincare L η ξ)
    (hp1 : 0 < P1 (yPoincare L η ξ) Γ) :
    HasDerivAt (fun t ↦ calHAV L t Γ ξ) (-(calHAVFieldXi L η Γ ξ)) η := by
  set y : ℝ := yPoincare L η ξ
  have hy_ne : y ≠ 0 := hy.ne'
  have hs_ne : Real.sqrt (P1 y Γ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hp1_sq : Real.sqrt (P1 y Γ) ^ 2 = P1 y Γ := Real.sq_sqrt hp1.le
  have hd1 : d1 ≠ 0 := d1_pos.ne'
  have h1_pos : 0 < y - Γ := y_sub_gamma_pos_of_pos_P1 hy hp1
  have hy_cont : Continuous fun t ↦ yPoincare L t ξ := by simp_rw [yPoincare_def]; fun_prop
  have hev_y : ∀ᶠ t in nhds η, yPoincare L t ξ ≠ 0 :=
    hy_cont.continuousAt.eventually_ne hy_ne
  have hev_h1 : ∀ᶠ t in nhds η, yPoincare L t ξ - Γ ≥ 0 := by
    have hlt : ∀ᶠ t in nhds η, 0 < yPoincare L t ξ - Γ :=
      (hy_cont.sub continuous_const).continuousAt.eventually (lt_mem_nhds h1_pos)
    filter_upwards [hlt] with t ht using ht.le
  let f : ℝ → ℝ := fun t ↦
    (rho0 / (128 * L ^ 4)) *
      (calA0Alpha L (yPoincare L t ξ) Γ / (yPoincare L t ξ) ^ 5 +
        ((alpha L) ^ 3 * d1) *
          ((Real.sqrt (P1 (yPoincare L t ξ) Γ) * Qt1 L (yPoincare L t ξ) Γ /
              (yPoincare L t ξ) ^ 5) *
            (ξ ^ 2 - t ^ 2)))
  have hf_eq : ∀ᶠ t in nhds η, calHAV L t Γ ξ = f t := by
    filter_upwards [hev_y, hev_h1] with t ht ht1
    rw [calHAV_eq_poly hL ht ht1]
    dsimp [f]
    ring
  have hy_deriv : HasDerivAt (fun t ↦ yPoincare L t ξ) (-(η / 2)) η := by
    simp_rw [yPoincare_def]
    have hnum := (hasDerivAt_const η (2 * L - ξ ^ 2)).fun_sub (hasDerivAt_pow 2 η)
    have hd := hnum.div_const 4
    refine hd.congr_deriv ?_
    ring
  have hA0 : HasDerivAt (fun t ↦ calA0Alpha L (yPoincare L t ξ) Γ / (yPoincare L t ξ) ^ 5)
      ((-(calB0Alpha L y Γ) / (2 * y ^ 6)) * (-(η / 2))) η := by
    have h := (hasDerivAt_calA0Alpha_div_pow5 (L := L) (Γ := Γ) hy_ne).comp η hy_deriv
    simpa only [Function.comp_def] using h
  have hQ1 : HasDerivAt
      (fun t ↦ Real.sqrt (P1 (yPoincare L t ξ) Γ) * Qt1 L (yPoincare L t ξ) Γ /
        (yPoincare L t ξ) ^ 5)
      ((-(calBt1 L y Γ) / (2 * d1 * y ^ 6 * Real.sqrt (P1 y Γ))) * (-(η / 2))) η := by
    have h := (hasDerivAt_sqrtP1_Qt1_div_pow5 (L := L) (Γ := Γ) hy_ne hp1).comp η hy_deriv
    simpa only [Function.comp_def] using h
  have hdiff : HasDerivAt (fun t : ℝ ↦ ξ ^ 2 - t ^ 2) (-2 * η) η := by
    have hd := (hasDerivAt_const η (ξ ^ 2)).fun_sub (hasDerivAt_pow 2 η)
    refine hd.congr_deriv ?_
    norm_num
  have hprod : HasDerivAt
      (fun t ↦ (Real.sqrt (P1 (yPoincare L t ξ) Γ) * Qt1 L (yPoincare L t ξ) Γ /
          (yPoincare L t ξ) ^ 5) * (ξ ^ 2 - t ^ 2))
      (((-(calBt1 L y Γ) / (2 * d1 * y ^ 6 * Real.sqrt (P1 y Γ))) * (-(η / 2))) *
          (ξ ^ 2 - η ^ 2) +
        (Real.sqrt (P1 y Γ) * Qt1 L y Γ / y ^ 5) * (-2 * η)) η :=
    hQ1.fun_mul hdiff
  have hf_deriv : HasDerivAt f (-(calHAVFieldXi L η Γ ξ)) η := by
    have htotal := (hA0.fun_add (hprod.const_mul ((alpha L) ^ 3 * d1))).const_mul
      (rho0 / (128 * L ^ 4))
    refine htotal.congr_deriv ?_
    dsimp [calHAVFieldXi]
    dsimp only [y] at hy_ne hs_ne hp1_sq ⊢
    field_simp [hL, hy_ne, hs_ne, hd1]
    rw [hp1_sq]
    ring
  exact hf_deriv.congr_of_eventuallyEq hf_eq

lemma hasDerivAt_calHAV_xi {L η Γ ξ : ℝ} (hL : L ≠ 0) (hy : 0 < yPoincare L η ξ)
    (hp1 : 0 < P1 (yPoincare L η ξ) Γ) :
    HasDerivAt (fun t ↦ calHAV L η Γ t) (calHAVFieldEta L η Γ ξ) ξ := by
  set y : ℝ := yPoincare L η ξ
  have hy_ne : y ≠ 0 := hy.ne'
  have hs_ne : Real.sqrt (P1 y Γ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hp1_sq : Real.sqrt (P1 y Γ) ^ 2 = P1 y Γ := Real.sq_sqrt hp1.le
  have hd1 : d1 ≠ 0 := d1_pos.ne'
  have h1_pos : 0 < y - Γ := y_sub_gamma_pos_of_pos_P1 hy hp1
  have hy_cont : Continuous fun t ↦ yPoincare L η t := by simp_rw [yPoincare_def]; fun_prop
  have hev_y : ∀ᶠ t in nhds ξ, yPoincare L η t ≠ 0 :=
    hy_cont.continuousAt.eventually_ne hy_ne
  have hev_h1 : ∀ᶠ t in nhds ξ, yPoincare L η t - Γ ≥ 0 := by
    have hlt : ∀ᶠ t in nhds ξ, 0 < yPoincare L η t - Γ :=
      (hy_cont.sub continuous_const).continuousAt.eventually (lt_mem_nhds h1_pos)
    filter_upwards [hlt] with t ht using ht.le
  let f : ℝ → ℝ := fun t ↦
    (rho0 / (128 * L ^ 4)) *
      (calA0Alpha L (yPoincare L η t) Γ / (yPoincare L η t) ^ 5 +
        ((alpha L) ^ 3 * d1) *
          ((Real.sqrt (P1 (yPoincare L η t) Γ) * Qt1 L (yPoincare L η t) Γ /
              (yPoincare L η t) ^ 5) *
            (t ^ 2 - η ^ 2)))
  have hf_eq : ∀ᶠ t in nhds ξ, calHAV L η Γ t = f t := by
    filter_upwards [hev_y, hev_h1] with t ht ht1
    rw [calHAV_eq_poly hL ht ht1]
    dsimp [f]
    ring
  have hy_deriv : HasDerivAt (fun t ↦ yPoincare L η t) (-(ξ / 2)) ξ := by
    have hrewrite : (fun t ↦ yPoincare L η t) = fun t ↦ (2 * L - t ^ 2 - η ^ 2) / 4 := by
      funext t; rw [yPoincare_def]
    rw [hrewrite]
    have hnum := ((hasDerivAt_const ξ (2 * L)).fun_sub (hasDerivAt_pow 2 ξ)).fun_sub
      (hasDerivAt_const ξ (η ^ 2))
    have hd := hnum.div_const 4
    refine hd.congr_deriv ?_
    ring
  have hA0 : HasDerivAt (fun t ↦ calA0Alpha L (yPoincare L η t) Γ / (yPoincare L η t) ^ 5)
      ((-(calB0Alpha L y Γ) / (2 * y ^ 6)) * (-(ξ / 2))) ξ := by
    have h := (hasDerivAt_calA0Alpha_div_pow5 (L := L) (Γ := Γ) hy_ne).comp ξ hy_deriv
    simpa only [Function.comp_def] using h
  have hQ1 : HasDerivAt
      (fun t ↦ Real.sqrt (P1 (yPoincare L η t) Γ) * Qt1 L (yPoincare L η t) Γ /
        (yPoincare L η t) ^ 5)
      ((-(calBt1 L y Γ) / (2 * d1 * y ^ 6 * Real.sqrt (P1 y Γ))) * (-(ξ / 2))) ξ := by
    have h := (hasDerivAt_sqrtP1_Qt1_div_pow5 (L := L) (Γ := Γ) hy_ne hp1).comp ξ hy_deriv
    simpa only [Function.comp_def] using h
  have hdiff : HasDerivAt (fun t : ℝ ↦ t ^ 2 - η ^ 2) (2 * ξ) ξ := by
    have hd := (hasDerivAt_pow 2 ξ).fun_sub (hasDerivAt_const ξ (η ^ 2))
    refine hd.congr_deriv ?_
    norm_num
  have hprod : HasDerivAt
      (fun t ↦ (Real.sqrt (P1 (yPoincare L η t) Γ) * Qt1 L (yPoincare L η t) Γ /
          (yPoincare L η t) ^ 5) * (t ^ 2 - η ^ 2))
      (((-(calBt1 L y Γ) / (2 * d1 * y ^ 6 * Real.sqrt (P1 y Γ))) * (-(ξ / 2))) *
          (ξ ^ 2 - η ^ 2) +
        (Real.sqrt (P1 y Γ) * Qt1 L y Γ / y ^ 5) * (2 * ξ)) ξ :=
    hQ1.fun_mul hdiff
  have hf_deriv : HasDerivAt f (calHAVFieldEta L η Γ ξ) ξ := by
    have htotal := (hA0.fun_add (hprod.const_mul ((alpha L) ^ 3 * d1))).const_mul
      (rho0 / (128 * L ^ 4))
    refine htotal.congr_deriv ?_
    dsimp [calHAVFieldEta]
    dsimp only [y] at hy_ne hs_ne hp1_sq ⊢
    field_simp [hL, hy_ne, hs_ne, hd1]
    rw [hp1_sq]
    ring
  exact hf_deriv.congr_of_eventuallyEq hf_eq

/-! ### Invariance of `Π = {η = ξ = 0}` and Circular Coplanar Equations -/

private noncomputable def calDPoincareM (L : ℝ) (m p : ℕ) (Γ M : ℝ) : ℝ :=
  let W := 2 * L - M
  match m, p with
  | 0, 0 => -(15 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ) * (4 * L - M)
  | 0, 1 => (1 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W ^ 2 - 24 * W * Γ - 48 * Γ ^ 2)
  | 0, 2 => -(15 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ) * (4 * L - M)
  | 1, 0 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * Real.sqrt (W - 4 * Γ) * (3 * W + 4 * Γ) *
      Real.sqrt (3 * W + 4 * Γ) * (4 * L - M)
  | 1, 1 => -(3 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * Real.sqrt ((W - 4 * Γ) * (3 * W + 4 * Γ)) *
      (W + 4 * Γ)
  | 1, 2 => -(15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * Real.sqrt (W - 4 * Γ) *
      Real.sqrt (3 * W + 4 * Γ) * (4 * L - M)
  | 2, 0 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (3 * W + 4 * Γ) ^ 2 * (4 * L - M)
  | 2, 1 => (3 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ)
  | 2, 2 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) ^ 2 * (4 * L - M)
  | _, _ => 0

private noncomputable def calHCPAlongAxis (L Γ h sgn M : ℝ) : ℝ :=
  (rho0 / 2) * ((2 * L - M) ^ 2 - 24 * (2 * L - M) * Γ - 48 * Γ ^ 2) /
      (L ^ 3 * (2 * L - M) ^ 5) +
    (alpha L) ^ 3 * (rho1Model / L ^ 2) * ∑ m ∈ Finset.range 3, cHat m * U2m0 m * (
      calDPoincareM L m 0 Γ M * ((sgn * M / 2) * Real.cos ((1 - (m : ℝ)) * h)) +
      calDPoincareM L m 1 Γ M * (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos ((m : ℝ) * h) +
      calDPoincareM L m 2 Γ M * ((sgn * M / 2) * Real.cos ((1 + (m : ℝ)) * h)))

private lemma calDPoincareM_differentiableAt {L Γ : ℝ} (hL : L ≠ 0)
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) (m p : ℕ) :
    DifferentiableAt ℝ (calDPoincareM L m p Γ) 0 := by
  have h2L : (2 * L : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hL
  have hW_diff : DifferentiableAt ℝ (fun M : ℝ ↦ 2 * L - M) 0 := by fun_prop
  have hW2_inv : DifferentiableAt ℝ (fun M : ℝ ↦ (2 * L - M)⁻¹ ^ 2) 0 :=
    ((hW_diff.inv (by simpa using h2L)).pow 2)
  have hsq1 : DifferentiableAt ℝ (fun M : ℝ ↦ Real.sqrt (2 * L - M - 4 * Γ)) 0 :=
    DifferentiableAt.sqrt (by fun_prop) (by simpa using h1.ne')
  have hsq2 : DifferentiableAt ℝ (fun M : ℝ ↦ Real.sqrt (3 * (2 * L - M) + 4 * Γ)) 0 :=
    DifferentiableAt.sqrt (by fun_prop) (by rw [sub_zero]; linarith)
  have hsq12 : DifferentiableAt ℝ
      (fun M : ℝ ↦ Real.sqrt ((2 * L - M - 4 * Γ) * (3 * (2 * L - M) + 4 * Γ))) 0 :=
    DifferentiableAt.sqrt (by fun_prop) (by
      rw [sub_zero]
      exact (mul_pos h1 (by linarith)).ne')
  unfold calDPoincareM
  rcases m with _ | _ | _ | m <;> rcases p with _ | _ | _ | p
  · exact ((((differentiableAt_const _).mul hW2_inv).mul (by fun_prop)).mul (by fun_prop)).mul
      (by fun_prop)
  · exact ((differentiableAt_const _).mul hW2_inv).mul (by fun_prop)
  · exact ((((differentiableAt_const _).mul hW2_inv).mul (by fun_prop)).mul (by fun_prop)).mul
      (by fun_prop)
  · exact differentiableAt_const (𝕜 := ℝ) (0 : ℝ)
  · exact (((((differentiableAt_const _).mul hW2_inv).mul hsq1).mul (by fun_prop)).mul hsq2).mul
      (by fun_prop)
  · exact (((differentiableAt_const _).mul hW2_inv).mul hsq12).mul (by fun_prop)
  · exact (((((differentiableAt_const _).mul hW2_inv).mul (by fun_prop)).mul hsq1).mul hsq2).mul
      (by fun_prop)
  · exact differentiableAt_const (𝕜 := ℝ) (0 : ℝ)
  · exact (((differentiableAt_const _).mul hW2_inv).mul (by fun_prop)).mul (by fun_prop)
  · exact (((differentiableAt_const _).mul hW2_inv).mul (by fun_prop)).mul (by fun_prop)
  · exact (((differentiableAt_const _).mul hW2_inv).mul (by fun_prop)).mul (by fun_prop)
  · exact differentiableAt_const (𝕜 := ℝ) (0 : ℝ)
  · exact differentiableAt_const (𝕜 := ℝ) (0 : ℝ)
  · exact differentiableAt_const (𝕜 := ℝ) (0 : ℝ)
  · exact differentiableAt_const (𝕜 := ℝ) (0 : ℝ)
  · exact differentiableAt_const (𝕜 := ℝ) (0 : ℝ)

private lemma calHCPAlongAxis_differentiableAt {L Γ : ℝ} (hL : L ≠ 0)
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) (h sgn : ℝ) :
    DifferentiableAt ℝ (calHCPAlongAxis L Γ h sgn) 0 := by
  have h2L : (2 * L : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hL
  have hden0 : L ^ 3 * (2 * L - (0 : ℝ)) ^ 5 ≠ 0 := by
    simp [mul_ne_zero (pow_ne_zero 3 hL) (pow_ne_zero 5 h2L)]
  have h0_num : DifferentiableAt ℝ
      (fun M : ℝ ↦ (rho0 / 2) * ((2 * L - M) ^ 2 - 24 * (2 * L - M) * Γ - 48 * Γ ^ 2)) 0 := by
    fun_prop
  have h0_den : DifferentiableAt ℝ (fun M : ℝ ↦ L ^ 3 * (2 * L - M) ^ 5) 0 := by fun_prop
  have h0_diff := h0_num.div h0_den hden0
  have hterm : ∀ m ∈ Finset.range 3, DifferentiableAt ℝ
      (fun M : ℝ ↦ cHat m * U2m0 m * (
        calDPoincareM L m 0 Γ M * ((sgn * M / 2) * Real.cos ((1 - (m : ℝ)) * h)) +
        calDPoincareM L m 1 Γ M * (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos ((m : ℝ) * h) +
        calDPoincareM L m 2 Γ M * ((sgn * M / 2) * Real.cos ((1 + (m : ℝ)) * h)))) 0 := by
    intro m _
    have hm0 := calDPoincareM_differentiableAt hL h1 h2 m 0
    have hm1 := calDPoincareM_differentiableAt hL h1 h2 m 1
    have hm2 := calDPoincareM_differentiableAt hL h1 h2 m 2
    exact ((hm0.mul (by fun_prop)).add ((hm1.mul (by fun_prop)).mul (by fun_prop))).add
      (hm2.mul (by fun_prop)) |>.const_mul _
  have hsum : DifferentiableAt ℝ
      (fun M : ℝ ↦ ∑ m ∈ Finset.range 3, cHat m * U2m0 m * (
        calDPoincareM L m 0 Γ M * ((sgn * M / 2) * Real.cos ((1 - (m : ℝ)) * h)) +
        calDPoincareM L m 1 Γ M * (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos ((m : ℝ) * h) +
        calDPoincareM L m 2 Γ M * ((sgn * M / 2) * Real.cos ((1 + (m : ℝ)) * h)))) 0 :=
    DifferentiableAt.fun_sum hterm
  exact h0_diff.add (hsum.const_mul _)

private lemma calDPoincare_eq_M (L : ℝ) (m p : ℕ) (η Γ ξ : ℝ) :
    calDPoincare L m p η Γ ξ = calDPoincareM L m p Γ (ξ ^ 2 + η ^ 2) := by
  rw [calDPoincare_def]
  rcases m with _ | _ | _ | m <;> rcases p with _ | _ | _ | p <;> rfl

lemma hasDerivAt_calHCP_eta_zero {L Γ h : ℝ} (hL : L ≠ 0)
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) :
    HasDerivAt (fun η ↦ calHCP L η Γ 0 h) 0 0 := by
  have heq : (fun η ↦ calHCP L η Γ 0 h) = fun η ↦ calHCPAlongAxis L Γ h (-1) (η ^ 2) := by
    funext η
    have h0 : calH0 L η Γ 0 =
        (rho0 / 2) * ((2 * L - η ^ 2) ^ 2 - 24 * (2 * L - η ^ 2) * Γ - 48 * Γ ^ 2) /
          (L ^ 3 * (2 * L - η ^ 2) ^ 5) := by
      rw [calH0_def]; ring
    have hsum :
        (∑ m ∈ Finset.range 3, cHat m * U2m0 m * (
          calDPoincare L m 0 η Γ 0 *
            (((0 ^ 2 - η ^ 2) / 2) * Real.cos ((1 - (m : ℝ)) * h) +
              (0 * η) * Real.sin ((1 - (m : ℝ)) * h)) +
          calDPoincare L m 1 η Γ 0 *
            (8 * L ^ 2 + 12 * L * (0 ^ 2 + η ^ 2) - 3 * (0 ^ 2 + η ^ 2) ^ 2) *
            Real.cos ((m : ℝ) * h) +
          calDPoincare L m 2 η Γ 0 *
            (((0 ^ 2 - η ^ 2) / 2) * Real.cos ((1 + (m : ℝ)) * h) +
              (0 * η) * Real.sin ((1 + (m : ℝ)) * h)))) =
        (∑ m ∈ Finset.range 3, cHat m * U2m0 m * (
          calDPoincareM L m 0 Γ (η ^ 2) * ((-1 * η ^ 2 / 2) * Real.cos ((1 - (m : ℝ)) * h)) +
          calDPoincareM L m 1 Γ (η ^ 2) * (8 * L ^ 2 + 12 * L * η ^ 2 - 3 * (η ^ 2) ^ 2) *
            Real.cos ((m : ℝ) * h) +
          calDPoincareM L m 2 Γ (η ^ 2) *
            ((-1 * η ^ 2 / 2) * Real.cos ((1 + (m : ℝ)) * h)))) :=
      Finset.sum_congr rfl fun m _ ↦ by
        simp_rw [calDPoincare_eq_M]
        simp only [zero_pow (by decide : 2 ≠ 0), zero_add, zero_sub, zero_mul, add_zero]
        ring
    rw [calHCP_def, calHCP1_def, calHCP1With_def]
    dsimp [calHCPAlongAxis]
    rw [h0, hsum]
    ring
  rw [heq]
  have hpow : HasDerivAt (fun η : ℝ ↦ η ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd0 := (calHCPAlongAxis_differentiableAt hL h1 h2 h (-1)).hasDerivAt
  rw [show (0 : ℝ) = (0 : ℝ) ^ 2 by norm_num] at hd0
  have hd := HasDerivAt.comp (0 : ℝ) (h := fun η : ℝ ↦ η ^ 2) hd0 hpow
  simpa only [Function.comp_def, mul_zero] using hd

lemma hasDerivAt_calHCP_xi_zero {L Γ h : ℝ} (hL : L ≠ 0)
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) :
    HasDerivAt (fun ξ ↦ calHCP L 0 Γ ξ h) 0 0 := by
  have heq : (fun ξ ↦ calHCP L 0 Γ ξ h) = fun ξ ↦ calHCPAlongAxis L Γ h 1 (ξ ^ 2) := by
    funext ξ
    have h0 : calH0 L 0 Γ ξ =
        (rho0 / 2) * ((2 * L - ξ ^ 2) ^ 2 - 24 * (2 * L - ξ ^ 2) * Γ - 48 * Γ ^ 2) /
          (L ^ 3 * (2 * L - ξ ^ 2) ^ 5) := by
      rw [calH0_def]; ring
    have hsum :
        (∑ m ∈ Finset.range 3, cHat m * U2m0 m * (
          calDPoincare L m 0 0 Γ ξ *
            (((ξ ^ 2 - 0 ^ 2) / 2) * Real.cos ((1 - (m : ℝ)) * h) +
              (ξ * 0) * Real.sin ((1 - (m : ℝ)) * h)) +
          calDPoincare L m 1 0 Γ ξ *
            (8 * L ^ 2 + 12 * L * (ξ ^ 2 + 0 ^ 2) - 3 * (ξ ^ 2 + 0 ^ 2) ^ 2) *
            Real.cos ((m : ℝ) * h) +
          calDPoincare L m 2 0 Γ ξ *
            (((ξ ^ 2 - 0 ^ 2) / 2) * Real.cos ((1 + (m : ℝ)) * h) +
              (ξ * 0) * Real.sin ((1 + (m : ℝ)) * h)))) =
        (∑ m ∈ Finset.range 3, cHat m * U2m0 m * (
          calDPoincareM L m 0 Γ (ξ ^ 2) * ((1 * ξ ^ 2 / 2) * Real.cos ((1 - (m : ℝ)) * h)) +
          calDPoincareM L m 1 Γ (ξ ^ 2) * (8 * L ^ 2 + 12 * L * ξ ^ 2 - 3 * (ξ ^ 2) ^ 2) *
            Real.cos ((m : ℝ) * h) +
          calDPoincareM L m 2 Γ (ξ ^ 2) *
            ((1 * ξ ^ 2 / 2) * Real.cos ((1 + (m : ℝ)) * h)))) :=
      Finset.sum_congr rfl fun m _ ↦ by
        simp_rw [calDPoincare_eq_M]
        simp only [zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, mul_zero]
        ring
    rw [calHCP_def, calHCP1_def, calHCP1With_def]
    dsimp [calHCPAlongAxis]
    rw [h0, hsum]
    ring
  rw [heq]
  have hpow : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd0 := (calHCPAlongAxis_differentiableAt hL h1 h2 h 1).hasDerivAt
  rw [show (0 : ℝ) = (0 : ℝ) ^ 2 by norm_num] at hd0
  have hd := HasDerivAt.comp (0 : ℝ) (h := fun ξ : ℝ ↦ ξ ^ 2) hd0 hpow
  simpa only [Function.comp_def, mul_zero] using hd

/-- Coplanar Hamiltonian restricted to the invariant circular plane `Π = {η = ξ = 0}`. -/
noncomputable def calHCPCirc (L Γ h : ℝ) : ℝ :=
  calHCP L 0 Γ 0 h

/-- Circular coplanar ODE for `\dot h = \partial_\Gamma \mathcal{H}_{\CP}(0, \Gamma, 0, h)` from
Theorem `\ref{thm:existence_periodic_orbits}`. -/
noncomputable def calHCPCircDotH (L Γ h : ℝ) : ℝ :=
  -(3 * rho0 * (L + 2 * Γ) / (4 * L ^ 8)) -
    (alpha L) ^ 3 * (3 * rho1Model / (8 * L ^ 4)) *
      (U2_00 * (L + 2 * Γ) +
        (4 / 3 : ℝ) * U2_10 *
          ((L ^ 2 - 4 * L * Γ - 4 * Γ ^ 2) / Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ))) *
          Real.cos h -
        (1 / 3 : ℝ) * U2_20 * (L + 2 * Γ) * Real.cos (2 * h))

/-- Circular coplanar ODE for `\dot \Gamma = -\partial_h \mathcal{H}_{\CP}(0, \Gamma, 0, h)` from
Theorem `\ref{thm:existence_periodic_orbits}`. -/
noncomputable def calHCPCircDotGamma (L Γ h : ℝ) : ℝ :=
  -(alpha L) ^ 3 * (rho1Model / (16 * L ^ 4)) *
    (2 * U2_10 * Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ)) * (2 * Γ + L) * Real.sin h +
      U2_20 * (L - 2 * Γ) * (3 * L + 2 * Γ) * Real.sin (2 * h))

lemma calHCPCirc_eq {L Γ h : ℝ} (hL : L ≠ 0) :
    calHCPCirc L Γ h =
      rho0 / (16 * L ^ 8) * (L ^ 2 - 12 * L * Γ - 12 * Γ ^ 2) +
        (alpha L) ^ 3 * (rho1Model / L ^ 4) *
          (U2_00 / 32 * (L ^ 2 - 12 * L * Γ - 12 * Γ ^ 2) -
            U2_10 / 8 * (L + 2 * Γ) * Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ)) * Real.cos h -
            U2_20 / 32 * (L - 2 * Γ) * (3 * L + 2 * Γ) * Real.cos (2 * h)) := by
  have h2L : (2 * L : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hL
  have hsqrt4 :
      Real.sqrt ((2 * L - 4 * Γ) * (3 * (2 * L) + 4 * Γ)) =
        2 * Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ)) := by
    rw [show (2 * L - 4 * Γ) * (3 * (2 * L) + 4 * Γ) =
        4 * ((L - 2 * Γ) * (3 * L + 2 * Γ)) by ring,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  dsimp [calHCPCirc]
  rw [calHCP_def, calH0_def, calHCP1_def, calHCP1With_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp_rw [calDPoincare_def]
  rw [cHat_zero, cHat_one, cHat_two, U2m0_zero, U2m0_one, U2m0_two]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, zero_mul, mul_zero,
    Nat.cast_zero, Nat.cast_one, Real.cos_zero]
  rw [hsqrt4]
  simp only [inv_eq_one_div]
  field_simp [hL, h2L]
  ring

lemma hasDerivAt_calHCPCirc_Gamma {L Γ h : ℝ} (hL : L ≠ 0)
    (hR : 0 < (L - 2 * Γ) * (3 * L + 2 * Γ)) :
    HasDerivAt (fun G ↦ calHCPCirc L G h) (calHCPCircDotH L Γ h) Γ := by
  set s : ℝ := Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hs_sq : s ^ 2 = (L - 2 * Γ) * (3 * L + 2 * Γ) := Real.sq_sqrt hR.le
  let f : ℝ → ℝ := fun G ↦
    rho0 / (16 * L ^ 8) * (L ^ 2 - 12 * L * G - 12 * G ^ 2) +
      (alpha L) ^ 3 * (rho1Model / L ^ 4) *
        (U2_00 / 32 * (L ^ 2 - 12 * L * G - 12 * G ^ 2) -
          U2_10 / 8 * (L + 2 * G) * Real.sqrt ((L - 2 * G) * (3 * L + 2 * G)) * Real.cos h -
          U2_20 / 32 * (L - 2 * G) * (3 * L + 2 * G) * Real.cos (2 * h))
  have hf_eq : (fun G ↦ calHCPCirc L G h) = f := by
    funext G
    exact calHCPCirc_eq hL
  rw [hf_eq]
  have hpoly : HasDerivAt (fun G ↦ L ^ 2 - 12 * L * G - 12 * G ^ 2) (-12 * L - 24 * Γ) Γ := by
    have hp := ((hasDerivAt_const Γ (L ^ 2)).fun_sub
      ((hasDerivAt_id' Γ).const_mul (12 * L))).fun_sub ((hasDerivAt_pow 2 Γ).const_mul 12)
    exact hp.congr_deriv (by norm_num; ring)
  have hR_deriv : HasDerivAt (fun G ↦ (L - 2 * G) * (3 * L + 2 * G)) (-4 * L - 8 * Γ) Γ := by
    have ha := (hasDerivAt_const Γ L).fun_sub ((hasDerivAt_id' Γ).const_mul 2)
    have hb := (hasDerivAt_const Γ (3 * L)).fun_add ((hasDerivAt_id' Γ).const_mul 2)
    exact (ha.fun_mul hb).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun G ↦ Real.sqrt ((L - 2 * G) * (3 * L + 2 * G)))
      ((-4 * L - 8 * Γ) / (2 * s)) Γ := by
    have hs := (Real.hasStrictDerivAt_sqrt hR.ne').hasDerivAt.comp Γ hR_deriv
    exact hs.congr_deriv (by dsimp [s]; ring)
  have hmid : HasDerivAt
      (fun G ↦ U2_10 / 8 * (L + 2 * G) * Real.sqrt ((L - 2 * G) * (3 * L + 2 * G)) *
        Real.cos h)
      (((U2_10 / 8 * 2) * s +
          (U2_10 / 8 * (L + 2 * Γ)) * ((-4 * L - 8 * Γ) / (2 * s))) *
        Real.cos h) Γ := by
    have hl : HasDerivAt (fun G ↦ U2_10 / 8 * (L + 2 * G)) (U2_10 / 8 * 2) Γ := by
      have ha := (hasDerivAt_const Γ L).fun_add ((hasDerivAt_id' Γ).const_mul 2)
      exact (ha.const_mul (U2_10 / 8)).congr_deriv (by ring)
    exact (hl.fun_mul hsqrt).mul_const (Real.cos h)
  have hlast : HasDerivAt
      (fun G ↦ U2_20 / 32 * (L - 2 * G) * (3 * L + 2 * G) * Real.cos (2 * h))
      ((U2_20 / 32 * (-4 * L - 8 * Γ)) * Real.cos (2 * h)) Γ := by
    have hq : HasDerivAt (fun G ↦ U2_20 / 32 * (L - 2 * G) * (3 * L + 2 * G))
        (U2_20 / 32 * (-4 * L - 8 * Γ)) Γ := by
      have hh : (fun G ↦ U2_20 / 32 * (L - 2 * G) * (3 * L + 2 * G)) =
          fun G ↦ U2_20 / 32 * ((L - 2 * G) * (3 * L + 2 * G)) := by funext G; ring
      rw [hh]
      exact hR_deriv.const_mul (U2_20 / 32)
    exact hq.mul_const (Real.cos (2 * h))
  have hfull := (hpoly.const_mul (rho0 / (16 * L ^ 8))).fun_add
    ((((hpoly.const_mul (U2_00 / 32)).fun_sub hmid).fun_sub hlast).const_mul
      ((alpha L) ^ 3 * (rho1Model / L ^ 4)))
  refine hfull.congr_deriv ?_
  dsimp [calHCPCircDotH]
  have hs_eq : Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ)) = s := rfl
  rw [hs_eq]
  field_simp [hL, hs_ne]
  rw [hs_sq]
  ring

lemma hasDerivAt_calHCPCirc_h {L Γ h : ℝ} (hL : L ≠ 0) :
    HasDerivAt (fun t ↦ calHCPCirc L Γ t) (-(calHCPCircDotGamma L Γ h)) h := by
  let f : ℝ → ℝ := fun t ↦
    rho0 / (16 * L ^ 8) * (L ^ 2 - 12 * L * Γ - 12 * Γ ^ 2) +
      (alpha L) ^ 3 * (rho1Model / L ^ 4) *
        (U2_00 / 32 * (L ^ 2 - 12 * L * Γ - 12 * Γ ^ 2) -
          U2_10 / 8 * (L + 2 * Γ) * Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ)) * Real.cos t -
          U2_20 / 32 * (L - 2 * Γ) * (3 * L + 2 * Γ) * Real.cos (2 * t))
  have hf_eq : (fun t ↦ calHCPCirc L Γ t) = f := by
    funext t
    exact calHCPCirc_eq hL
  rw [hf_eq]
  have hcos1 : HasDerivAt
      (fun t ↦ U2_10 / 8 * (L + 2 * Γ) * Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ)) *
        Real.cos t)
      (U2_10 / 8 * (L + 2 * Γ) * Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ)) * (-Real.sin h)) h :=
    (Real.hasDerivAt_cos h).const_mul _
  have hcos2 : HasDerivAt
      (fun t ↦ U2_20 / 32 * (L - 2 * Γ) * (3 * L + 2 * Γ) * Real.cos (2 * t))
      (U2_20 / 32 * (L - 2 * Γ) * (3 * L + 2 * Γ) * (-Real.sin (2 * h) * 2)) h := by
    have h2 : HasDerivAt (fun t ↦ 2 * t) 2 h := by
      simpa using (hasDerivAt_id' h).const_mul 2
    exact ((Real.hasDerivAt_cos (2 * h)).comp h h2).const_mul _
  have hfull :=
    (hasDerivAt_const h (rho0 / (16 * L ^ 8) * (L ^ 2 - 12 * L * Γ - 12 * Γ ^ 2))).fun_add
      ((((hasDerivAt_const h (U2_00 / 32 * (L ^ 2 - 12 * L * Γ - 12 * Γ ^ 2))).fun_sub
        hcos1).fun_sub hcos2).const_mul ((alpha L) ^ 3 * (rho1Model / L ^ 4)))
  refine hfull.congr_deriv ?_
  dsimp [calHCPCircDotGamma]
  ring

/-! ### Equational `*_def` Lemmas -/

lemma rHAVFieldX_def (L y Γ x : ℝ) :
    rHAVFieldX L y Γ x =
      -(rho0 / (256 * L ^ 4 * y ^ 6 * Real.sqrt (P1 y Γ))) *
        (Real.sqrt (P1 y Γ) * calB0Alpha L y Γ + (alpha L) ^ 3 * calB1 L y Γ * Real.cos x) :=
  rfl

lemma rHAVFieldY_def (L y Γ x : ℝ) :
    rHAVFieldY L y Γ x =
      (rho0 * (alpha L) ^ 3 / (128 * L ^ 4 * y ^ 5)) *
        Real.sqrt (P1 y Γ) * calA1 L y Γ * Real.sin x :=
  rfl

lemma rHAVField_def (L Γ : ℝ) (p : ℝ × ℝ) :
    rHAVField L Γ p = (rHAVFieldX L p.2 Γ p.1, rHAVFieldY L p.2 Γ p.1) := rfl

lemma calHAVFieldXi_def (L η Γ ξ : ℝ) :
    calHAVFieldXi L η Γ ξ =
      let y := yPoincare L η ξ;
      -(rho0 / (512 * L ^ 4 * y ^ 6 * Real.sqrt (P1 y Γ))) * η *
        (Real.sqrt (P1 y Γ) * calB0Alpha L y Γ -
          8 * y * (alpha L) ^ 3 * d1 * P1 y Γ * Qt1 L y Γ +
          (alpha L) ^ 3 * calBt1 L y Γ * (ξ ^ 2 - η ^ 2)) := rfl

lemma calHAVFieldEta_def (L η Γ ξ : ℝ) :
    calHAVFieldEta L η Γ ξ =
      let y := yPoincare L η ξ;
      (rho0 / (512 * L ^ 4 * y ^ 6 * Real.sqrt (P1 y Γ))) * ξ *
        (Real.sqrt (P1 y Γ) * calB0Alpha L y Γ +
          8 * y * (alpha L) ^ 3 * d1 * P1 y Γ * Qt1 L y Γ +
          (alpha L) ^ 3 * calBt1 L y Γ * (ξ ^ 2 - η ^ 2)) := rfl

lemma calHAVField_def (L Γ : ℝ) (p : ℝ × ℝ) :
    calHAVField L Γ p = (calHAVFieldXi L p.2 Γ p.1, calHAVFieldEta L p.2 Γ p.1) := rfl

lemma calHCPCirc_def (L Γ h : ℝ) : calHCPCirc L Γ h = calHCP L 0 Γ 0 h := rfl

lemma calHCPCircDotH_def (L Γ h : ℝ) :
    calHCPCircDotH L Γ h =
      -(3 * rho0 * (L + 2 * Γ) / (4 * L ^ 8)) -
        (alpha L) ^ 3 * (3 * rho1Model / (8 * L ^ 4)) *
          (U2_00 * (L + 2 * Γ) +
            (4 / 3 : ℝ) * U2_10 *
              ((L ^ 2 - 4 * L * Γ - 4 * Γ ^ 2) / Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ))) *
              Real.cos h -
            (1 / 3 : ℝ) * U2_20 * (L + 2 * Γ) * Real.cos (2 * h)) := rfl

lemma calHCPCircDotGamma_def (L Γ h : ℝ) :
    calHCPCircDotGamma L Γ h =
      -(alpha L) ^ 3 * (rho1Model / (16 * L ^ 4)) *
        (2 * U2_10 * Real.sqrt ((L - 2 * Γ) * (3 * L + 2 * Γ)) * (2 * Γ + L) * Real.sin h +
          U2_20 * (L - 2 * Γ) * (3 * L + 2 * Γ) * Real.sin (2 * h)) := rfl

end Papers.arxiv_2405_14593
