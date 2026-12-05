module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2412_05399.ContinuousSpectraBasic
public import Papers.arxiv_2412_05399.GoverningEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Analytic Solution for Case 3 via Laplace Transform and Characteristic Inversion

Formalization of the inhomogeneous Laplace-domain and time-domain analytic solution for Case 3
(`b = c = 0`, `h₀ = h_L = F = 0`, `f₁ = 0`, `f₂ ≠ 0`) from Section 5 (`\label{sec:verification}`,
lines 415–511) of Brittany A. Erickson, `arXiv:2412.05399`, under standard Lean axioms.

## Source correspondence and errata (`main.tex`, lines 415–511)

- `\eqref{eqn: comp}` (L434–438): `case3InhomGreen`, `case3InhomComponentSol` (repairing line 437
  `ŵ₁` → `ŵ₂`), `hasDerivWithinAt_case3InhomSol`.
- `\eqref{eqn: xi}` (L443–452): `heaviside`, `charTravelEquiv`, `charCoord`,
  `case3InhomGreen_eq_laplace`.
- `\eqref{eqn: R}` (L455–490): `case3Resolvent`, `case3Coeff1`, `case3Coeff2`,
  `case3Resolvent_eq_tsum` (repairing line 465 `ln(R₀ R_L)` → `Real.log |R₀ * R_L|` and including
  `R₀ * R_L = 0`), `case3YN`/`case3ZN`/`case3AlphaN`/`case3BetaN` (repairing unmatched parentheses
  in lines 479–480), `case3LaplaceW1_eq_tsum`, `case3LaplaceW2_eq_tsum`.
- `\eqref{eqn: final4}` (L494–510): formalized in `Papers.«arxiv-2412.05399».Case3TimeDomain`
  (`case3TimeW1`, `case3TimeW2`, `case3TimeSol`, Laplace-transform inversion, PDE/BC/IC
  verification, and `disproof_case3_line498_sign`).
-/

public section

namespace Papers.arxiv_2412_05399

open Filter MeasureTheory Set
open PaleyWiener (oneSidedLaplace oneSidedLaplace_def)
open scoped Matrix Topology

/-! ### 1. Heaviside Step and Characteristic Travel-Time Inverse -/

section CharacteristicCoords

/-- Heaviside step function `H(r) = 1` for `r > 0` and `0` for `r ≤ 0`. -/
noncomputable def heaviside (r : ℝ) : ℝ := if 0 < r then 1 else 0

theorem heaviside_def (r : ℝ) : heaviside r = if 0 < r then 1 else 0 := by rfl

@[simp] theorem heaviside_of_pos {r : ℝ} (hr : 0 < r) : heaviside r = 1 :=
  (heaviside_def r).trans (ite_eq_left_iff.mpr fun h ↦ False.elim (h hr))

@[simp] theorem heaviside_of_nonpos {r : ℝ} (hr : r ≤ 0) : heaviside r = 0 :=
  (heaviside_def r).trans (ite_eq_right_iff.mpr fun h ↦ False.elim (hr.not_gt h))

theorem heaviside_zero : heaviside 0 = 0 := heaviside_of_nonpos le_rfl

theorem heaviside_nonneg (r : ℝ) : 0 ≤ heaviside r := by rw [heaviside_def]; split_ifs <;> norm_num

theorem heaviside_le_one (r : ℝ) : heaviside r ≤ 1 := by rw [heaviside_def]; split_ifs <;> norm_num

theorem hasDerivAt_coeffTravelIntegral {cBar δ : ℝ → ℝ} (hδ : Continuous δ)
    (hcBar : Continuous cBar) (hcBar0 : ∀ y, cBar y ≠ 0) (x : ℝ) :
    HasDerivAt (coeffTravelIntegral cBar δ) (δ x / cBar x) x := by
  rw [show coeffTravelIntegral cBar δ = fun y ↦ ∫ τ in (0 : ℝ)..y, δ τ / cBar τ from
    funext (coeffTravelIntegral_def cBar δ)]
  exact ((hδ.div hcBar hcBar0).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem hasDerivAt_travelTimeIntegral {cBar : ℝ → ℝ} (hcBar : Continuous cBar)
    (hcBar0 : ∀ y, cBar y ≠ 0) (x : ℝ) :
    HasDerivAt (travelTimeIntegral cBar) (1 / cBar x) x := by
  rw [show travelTimeIntegral cBar = coeffTravelIntegral cBar (fun _ ↦ 1) from
    funext (travelTimeIntegral_def cBar)]
  exact hasDerivAt_coeffTravelIntegral continuous_const hcBar hcBar0 x

theorem continuous_coeffTravelIntegral {cBar δ : ℝ → ℝ} (hδ : Continuous δ)
    (hcBar : Continuous cBar) (hcBar0 : ∀ y, cBar y ≠ 0) :
    Continuous (coeffTravelIntegral cBar δ) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_coeffTravelIntegral hδ hcBar hcBar0 x).continuousAt

theorem continuous_travelTimeIntegral {cBar : ℝ → ℝ} (hcBar : Continuous cBar)
    (hcBar0 : ∀ y, cBar y ≠ 0) : Continuous (travelTimeIntegral cBar) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_travelTimeIntegral hcBar hcBar0 x).continuousAt

theorem strictMono_travelTimeIntegral {cBar : ℝ → ℝ} (hcBar : Continuous cBar)
    (hcBar_pos : ∀ y, 0 < cBar y) : StrictMono (travelTimeIntegral cBar) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_travelTimeIntegral hcBar fun y ↦ (hcBar_pos y).ne')
    fun x ↦ div_pos one_pos (hcBar_pos x)

/-- Bounded positive continuous wave speeds `0 < m ≤ cBar y ≤ M` guarantee `0 < cBar` and
`Tendsto (travelTimeIntegral cBar)` to `±∞` at `±∞`. -/
theorem tendsto_travelTimeIntegral_of_bounded {cBar : ℝ → ℝ} {m M : ℝ}
    (hcBar : Continuous cBar) (hm : 0 < m) (h_lower : ∀ y, m ≤ cBar y)
    (h_upper : ∀ y, cBar y ≤ M) :
    (∀ y, 0 < cBar y) ∧ Tendsto (travelTimeIntegral cBar) atTop atTop ∧
      Tendsto (travelTimeIntegral cBar) atBot atBot := by
  have hc_pos : ∀ y, 0 < cBar y := fun y ↦ lt_of_lt_of_le hm (h_lower y)
  have hM : 0 < M := lt_of_lt_of_le (hc_pos 0) (h_upper 0)
  have hinv : Continuous (fun y ↦ (1 : ℝ) / cBar y) :=
    continuous_const.div hcBar fun y ↦ (hc_pos y).ne'
  refine ⟨hc_pos, ?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hM)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [travelTimeIntegral_def, coeffTravelIntegral_def]
    have hle : ∫ _ in (0 : ℝ)..x, (1 : ℝ) / M ≤ ∫ y in (0 : ℝ)..x, (1 : ℝ) / cBar y :=
      intervalIntegral.integral_mono_on hx intervalIntegrable_const (hinv.intervalIntegrable 0 x)
        fun y _ ↦ one_div_le_one_div_of_le (hc_pos y) (h_upper y)
    simpa [div_eq_mul_inv] using hle
  · have hlim : Tendsto (fun x : ℝ ↦ x / M) atBot atBot := by
      simpa [div_eq_inv_mul] using tendsto_id.const_mul_atBot (inv_pos.mpr hM)
    refine tendsto_atBot_mono' atBot ?_ hlim
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have hsymm : travelTimeIntegral cBar x = -∫ y in x..(0 : ℝ), (1 : ℝ) / cBar y := by
      rw [travelTimeIntegral_def, coeffTravelIntegral_def, intervalIntegral.integral_symm x 0]; rfl
    have hle : ∫ _ in x..(0 : ℝ), (1 : ℝ) / M ≤ ∫ y in x..(0 : ℝ), (1 : ℝ) / cBar y :=
      intervalIntegral.integral_mono_on hx intervalIntegrable_const (hinv.intervalIntegrable x 0)
        fun y _ ↦ one_div_le_one_div_of_le (hc_pos y) (h_upper y)
    have hconst : ∫ _ in x..(0 : ℝ), (1 : ℝ) / M = -x / M := by
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub]; ring
    linarith [show -(-x / M) = x / M by ring]

section EquivAPI

variable (cBar : ℝ → ℝ) (hc : Continuous cBar) (hp : ∀ y, 0 < cBar y)
variable (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
variable (hb : Tendsto (travelTimeIntegral cBar) atBot atBot)

/-- Characteristic travel-time order isomorphism `I_{cBar} : ℝ ≃o ℝ`. -/
noncomputable def charTravelEquiv : ℝ ≃o ℝ :=
  (strictMono_travelTimeIntegral hc hp).orderIsoOfSurjective (travelTimeIntegral cBar)
    ((continuous_travelTimeIntegral hc fun y ↦ (hp y).ne').surjective ht hb)

theorem charTravelEquiv_def :
    (charTravelEquiv cBar hc hp ht hb : ℝ → ℝ) = travelTimeIntegral cBar := by rfl

@[simp] theorem charTravelEquiv_apply (x : ℝ) :
    charTravelEquiv cBar hc hp ht hb x = travelTimeIntegral cBar x := by rfl

@[simp] theorem travelTimeIntegral_charTravelEquiv_symm (u : ℝ) :
    travelTimeIntegral cBar ((charTravelEquiv cBar hc hp ht hb).symm u) = u :=
  (charTravelEquiv cBar hc hp ht hb).apply_symm_apply u

@[simp] theorem charTravelEquiv_symm_travelTimeIntegral (x : ℝ) :
    (charTravelEquiv cBar hc hp ht hb).symm (travelTimeIntegral cBar x) = x :=
  (charTravelEquiv cBar hc hp ht hb).symm_apply_apply x

@[simp] theorem charTravelEquiv_symm_zero :
    (charTravelEquiv cBar hc hp ht hb).symm 0 = 0 := by
  simpa using charTravelEquiv_symm_travelTimeIntegral cBar hc hp ht hb 0

theorem hasDerivAt_charTravelEquiv_symm (u : ℝ) :
    HasDerivAt (charTravelEquiv cBar hc hp ht hb).symm
      (cBar ((charTravelEquiv cBar hc hp ht hb).symm u)) u := by
  let e := charTravelEquiv cBar hc hp ht hb
  have hc0 : ∀ y, cBar y ≠ 0 := fun y ↦ (hp y).ne'
  simpa [one_div, inv_inv] using HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (hasDerivAt_travelTimeIntegral hc hc0 (e.symm u)) (one_div_ne_zero (hc0 (e.symm u)))
    (Eventually.of_forall fun y ↦ e.apply_symm_apply y)

/-- Characteristic coordinate `\eqref{eqn: xi}`: `ξ(x, t) = I_{cBar}⁻¹(I_{cBar}(x) - t)`. -/
noncomputable def charCoord (x t : ℝ) : ℝ :=
  (charTravelEquiv cBar hc hp ht hb).symm (travelTimeIntegral cBar x - t)

theorem charCoord_def (x t : ℝ) :
    charCoord cBar hc hp ht hb x t =
      (charTravelEquiv cBar hc hp ht hb).symm (travelTimeIntegral cBar x - t) := by rfl

@[simp] theorem charCoord_zero_time (x : ℝ) :
    charCoord cBar hc hp ht hb x 0 = x := by simp [charCoord_def]

theorem hasDerivAt_charCoord_time (x t : ℝ) :
    HasDerivAt (fun τ ↦ charCoord cBar hc hp ht hb x τ)
      (-cBar (charCoord cBar hc hp ht hb x t)) t := by
  have hinv := hasDerivAt_charTravelEquiv_symm cBar hc hp ht hb (travelTimeIntegral cBar x - t)
  have hlin : HasDerivAt (fun τ : ℝ ↦ travelTimeIntegral cBar x - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (travelTimeIntegral cBar x)
  rw [show (fun τ ↦ charCoord cBar hc hp ht hb x τ) =
      fun τ ↦ (charTravelEquiv cBar hc hp ht hb).symm (travelTimeIntegral cBar x - τ) from
    funext fun τ ↦ charCoord_def _ _ _ _ _ x τ]
  exact (hinv.comp t hlin).congr_deriv (by rw [charCoord_def]; ring)

theorem hasDerivAt_charCoord_space (x t : ℝ) :
    HasDerivAt (fun y ↦ charCoord cBar hc hp ht hb y t)
      (cBar (charCoord cBar hc hp ht hb x t) / cBar x) x := by
  have hinv := hasDerivAt_charTravelEquiv_symm cBar hc hp ht hb (travelTimeIntegral cBar x - t)
  have hI : HasDerivAt (fun y ↦ travelTimeIntegral cBar y - t) (1 / cBar x) x :=
    (hasDerivAt_travelTimeIntegral hc (fun y ↦ (hp y).ne') x).sub_const t
  rw [show (fun y ↦ charCoord cBar hc hp ht hb y t) =
      fun y ↦ (charTravelEquiv cBar hc hp ht hb).symm (travelTimeIntegral cBar y - t) from
    funext fun y ↦ charCoord_def _ _ _ _ _ y t]
  exact (hinv.comp x hI).congr_deriv (by rw [charCoord_def]; ring)

end EquivAPI

theorem charCoord_const {c₀ : ℝ} (hc₀ : 0 < c₀)
    (ht : Tendsto (travelTimeIntegral (fun _ ↦ c₀)) atTop atTop)
    (hb : Tendsto (travelTimeIntegral (fun _ ↦ c₀)) atBot atBot) (x t : ℝ) :
    charCoord (fun _ ↦ c₀) continuous_const (fun _ ↦ hc₀) ht hb x t = x - c₀ * t := by
  have heq : travelTimeIntegral (fun _ ↦ c₀) (x - c₀ * t) =
      travelTimeIntegral (fun _ ↦ c₀) x - t := by
    simp only [travelTimeIntegral_const]; field_simp [hc₀.ne']
  rw [charCoord_def, ← heq]
  exact charTravelEquiv_symm_travelTimeIntegral _ continuous_const (fun _ ↦ hc₀) ht hb _

end CharacteristicCoords

/-! ### 2. Inhomogeneous Green Function and Component Spectral ODE -/

section InhomogeneousGreen

/-- Inhomogeneous Green function `G₂(x, s)` from line 430 of `main.tex`. -/
noncomputable def case3InhomGreen (d cBar f₂ : ℝ → ℝ) (x : ℝ) (s : ℂ) : ℂ :=
  ∫ ξ in (0 : ℝ)..x, ((f₂ ξ / cBar ξ : ℝ) : ℂ) *
    Complex.exp ((coeffTravelIntegral cBar d x : ℂ) - (coeffTravelIntegral cBar d ξ : ℂ) -
      s * ((travelTimeIntegral cBar x : ℂ) - (travelTimeIntegral cBar ξ : ℂ)))

theorem case3InhomGreen_def (d cBar f₂ : ℝ → ℝ) (x : ℝ) (s : ℂ) :
    case3InhomGreen d cBar f₂ x s =
      ∫ ξ in (0 : ℝ)..x, ((f₂ ξ / cBar ξ : ℝ) : ℂ) *
        Complex.exp ((coeffTravelIntegral cBar d x : ℂ) - (coeffTravelIntegral cBar d ξ : ℂ) -
          s * ((travelTimeIntegral cBar x : ℂ) - (travelTimeIntegral cBar ξ : ℂ))) := by rfl

@[simp] theorem case3InhomGreen_zero (d cBar f₂ : ℝ → ℝ) (s : ℂ) :
    case3InhomGreen d cBar f₂ 0 s = 0 := by simp [case3InhomGreen_def]

/-- Inhomogeneous component solution `\eqref{eqn: comp}` (repairing `ŵ₁` to `ŵ₂` on line 437). -/
noncomputable def case3InhomComponentSol (a d cBar f₂ : ℝ → ℝ) (s C₁ C₂ : ℂ)
    (x : ℝ) : Fin 2 → ℂ :=
  ![C₁ * Complex.exp (-(coeffTravelIntegral cBar a x : ℂ) + s * (travelTimeIntegral cBar x : ℂ)),
    C₂ * Complex.exp ((coeffTravelIntegral cBar d x : ℂ) - s * (travelTimeIntegral cBar x : ℂ)) +
      case3InhomGreen d cBar f₂ x s]

theorem case3InhomComponentSol_def (a d cBar f₂ : ℝ → ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case3InhomComponentSol a d cBar f₂ s C₁ C₂ x =
      ![C₁ * Complex.exp (-(coeffTravelIntegral cBar a x : ℂ) +
          s * (travelTimeIntegral cBar x : ℂ)),
        C₂ * Complex.exp ((coeffTravelIntegral cBar d x : ℂ) -
          s * (travelTimeIntegral cBar x : ℂ)) + case3InhomGreen d cBar f₂ x s] := by rfl

@[simp] theorem case3InhomComponentSol_apply_zero (a d cBar f₂ : ℝ → ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case3InhomComponentSol a d cBar f₂ s C₁ C₂ x 0 =
      C₁ * Complex.exp (-(coeffTravelIntegral cBar a x : ℂ) +
        s * (travelTimeIntegral cBar x : ℂ)) := by rfl

@[simp] theorem case3InhomComponentSol_apply_one (a d cBar f₂ : ℝ → ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case3InhomComponentSol a d cBar f₂ s C₁ C₂ x 1 =
      C₂ * Complex.exp ((coeffTravelIntegral cBar d x : ℂ) -
        s * (travelTimeIntegral cBar x : ℂ)) + case3InhomGreen d cBar f₂ x s := by rfl

@[simp] theorem case3InhomComponentSol_zero (a d cBar f₂ : ℝ → ℝ) (s C₁ C₂ : ℂ) :
    case3InhomComponentSol a d cBar f₂ s C₁ C₂ 0 = ![C₁, C₂] := by
  ext i; fin_cases i <;> simp

private lemma hasDerivWithinAt_complexIntervalIntegral {g : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ContinuousOn g (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (fun y ↦ ∫ ξ in (0 : ℝ)..y, g ξ) (g x) (Icc 0 L) x := by
  let gExt : ℝ → ℂ := fun y ↦ g (projIcc 0 L hL y)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hgg : ∀ y ∈ Icc 0 L, gExt y = g y := fun y hy ↦ by simp [gExt, projIcc_of_mem hL hy]
  have hd : HasDerivWithinAt (fun y ↦ ∫ τ in (0 : ℝ)..y, gExt τ) (g x) (Icc 0 L) x := by
    rw [← hgg x hx]; exact (hgExt.integral_hasStrictDerivAt 0 x).hasDerivAt.hasDerivWithinAt
  exact hd.congr
    (fun y hy ↦ intervalIntegral.integral_congr fun τ hτ ↦
      (hgg τ ((convex_Icc 0 L).ordConnected.uIcc_subset (left_mem_Icc.mpr hL) hy hτ)).symm)
    (intervalIntegral.integral_congr fun τ hτ ↦
      (hgg τ ((convex_Icc 0 L).ordConnected.uIcc_subset (left_mem_Icc.mpr hL) hx hτ)).symm)

private lemma charWaveMatrix_inv_mulVec_zero_snd {cBar : ℝ → ℝ} {x : ℝ} (hc : cBar x ≠ 0)
    (z : ℂ) : (charWaveMatrix cBar x)⁻¹ *ᵥ ![0, z] = ![0, z / (cBar x : ℂ)] := by
  have hc_ne : (cBar x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hmul : charWaveMatrix cBar x *ᵥ ![0, z / (cBar x : ℂ)] = ![0, z] := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_div_cancel₀ _ hc_ne]
  have hunit : IsUnit (charWaveMatrix cBar x).det := by
    rw [show (charWaveMatrix cBar x).det = -((cBar x : ℂ) * (cBar x : ℂ)) by
      simp [charWaveMatrix_def], isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (mul_ne_zero hc_ne hc_ne)
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- `case3InhomComponentSol` satisfies the inhomogeneous spectral ODE
`Ŵ_x = M(x, s) Ŵ + Λ(x)⁻¹ [0, f₂(x)]ᵀ` on `[0, L]`. -/
theorem hasDerivWithinAt_case3InhomSol {a d cBar f₂ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha : ContinuousOn a (Icc 0 L)) (hd : ContinuousOn d (Icc 0 L))
    (hcBar : ContinuousOn cBar (Icc 0 L)) (hcBar0 : ∀ y ∈ Icc 0 L, cBar y ≠ 0)
    (hf₂ : ContinuousOn f₂ (Icc 0 L)) (s C₁ C₂ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (case3InhomComponentSol a d cBar f₂ s C₁ C₂)
      (charSystemMatrix a 0 0 d cBar x s *ᵥ case3InhomComponentSol a d cBar f₂ s C₁ C₂ x +
        (charWaveMatrix cBar x)⁻¹ *ᵥ ![0, (f₂ x : ℂ)]) (Icc 0 L) x := by
  have hId := hasDerivWithinAt_coeffTravelIntegral hL hd hcBar hcBar0 hx
  have hI1 := hasDerivWithinAt_coeffTravelIntegral hL
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 L)) hcBar hcBar0 hx
  have hI1_def : travelTimeIntegral cBar = coeffTravelIntegral cBar (fun _ ↦ 1) :=
    funext (travelTimeIntegral_def cBar)
  have hI1C : HasDerivWithinAt (fun y ↦ (travelTimeIntegral cBar y : ℂ))
      ((1 / cBar x : ℝ) : ℂ) (Icc 0 L) x := by rw [hI1_def]; exact hI1.ofReal_comp
  have hexp : HasDerivWithinAt (fun y ↦ Complex.exp ((coeffTravelIntegral cBar d y : ℂ) -
      s * (travelTimeIntegral cBar y : ℂ)))
      ((((d x : ℂ) - s) / (cBar x : ℂ)) * Complex.exp ((coeffTravelIntegral cBar d x : ℂ) -
        s * (travelTimeIntegral cBar x : ℂ))) (Icc 0 L) x :=
    ((hId.ofReal_comp.fun_sub (hI1C.const_mul s)).cexp).congr_deriv (by push_cast; ring)
  let g : ℝ → ℂ := fun ξ ↦ ((f₂ ξ / cBar ξ : ℝ) : ℂ) *
    Complex.exp (-(coeffTravelIntegral cBar d ξ : ℂ) + s * (travelTimeIntegral cBar ξ : ℂ))
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    (Complex.continuous_ofReal.comp_continuousOn (hf₂.div hcBar hcBar0)).mul
      (((Complex.continuous_ofReal.comp_continuousOn fun y hy ↦
        (hasDerivWithinAt_coeffTravelIntegral hL hd hcBar hcBar0 hy).continuousWithinAt).neg).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn fun y hy ↦ by
          rw [hI1_def]; exact (hasDerivWithinAt_coeffTravelIntegral hL continuousOn_const hcBar
            hcBar0 hy).continuousWithinAt))).cexp
  have hG2_eq : (fun y ↦ case3InhomGreen d cBar f₂ y s) =
      fun y ↦ Complex.exp ((coeffTravelIntegral cBar d y : ℂ) -
        s * (travelTimeIntegral cBar y : ℂ)) * ∫ ξ in (0 : ℝ)..y, g ξ := by
    funext y; rw [case3InhomGreen_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by
      simp only [g]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  have hG2_deriv : HasDerivWithinAt (fun y ↦ case3InhomGreen d cBar f₂ y s)
      ((((d x : ℂ) - s) / (cBar x : ℂ)) * case3InhomGreen d cBar f₂ x s +
        ((f₂ x : ℂ) / (cBar x : ℂ))) (Icc 0 L) x := by
    rw [hG2_eq]
    refine (hexp.mul (hasDerivWithinAt_complexIntervalIntegral hL hg_cont hx)).congr_deriv ?_
    rw [mul_assoc, ← congrFun hG2_eq x]
    simp only [g, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]; push_cast
    field_simp [Complex.exp_ne_zero]
  rw [charWaveMatrix_inv_mulVec_zero_snd (hcBar0 x hx), hasDerivWithinAt_pi]
  have hhom := hasDerivWithinAt_case3Sol hL ha hd hcBar hcBar0 s C₁ C₂ hx
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have h0 := (hasDerivWithinAt_pi.mp hhom) 0
    rw [show (fun y ↦ case3Sol a d cBar s C₁ C₂ y 0) = _ from
      funext (case3Sol_apply_zero a d cBar s C₁ C₂)] at h0
    rw [show (fun y ↦ case3InhomComponentSol a d cBar f₂ s C₁ C₂ y 0) = _ from
      funext (case3InhomComponentSol_apply_zero a d cBar f₂ s C₁ C₂)]
    refine h0.congr_deriv ?_
    simp only [case3InhomComponentSol_def, case3Sol_apply_zero, case3Sol_apply_one,
      charSystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply,
      Complex.ofReal_zero]
    ring
  · have hsum := ((hasDerivWithinAt_pi.mp hhom) 1).fun_add hG2_deriv
    simp only [case3Sol_apply_one] at hsum
    rw [show (fun y ↦ case3InhomComponentSol a d cBar f₂ s C₁ C₂ y 1) = _ from
      funext (case3InhomComponentSol_apply_one a d cBar f₂ s C₁ C₂)]
    refine hsum.congr_deriv ?_
    simp only [case3InhomComponentSol_def, case3Sol_apply_zero, case3Sol_apply_one,
      charSystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
    ring

/-- Laplace-transform representation of `G₂(x, s)` (line 443 of `main.tex`). -/
theorem case3InhomGreen_eq_laplace (d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hcpos : ∀ y, 0 < cBar y) (htop : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hbot : Tendsto (travelTimeIntegral cBar) atBot atBot) {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
    case3InhomGreen d cBar f₂ x s =
      Complex.exp (coeffTravelIntegral cBar d x : ℂ) *
        oneSidedLaplace (fun t ↦
          (f₂ (charCoord cBar hc hcpos htop hbot x t) *
            heaviside (charCoord cBar hc hcpos htop hbot x t) *
            Real.exp (-coeffTravelIntegral cBar d
              (charCoord cBar hc hcpos htop hbot x t)) : ℂ)) s := by
  let e := charTravelEquiv cBar hc hcpos htop hbot
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-s * t) *
    (f₂ (charCoord cBar hc hcpos htop hbot x t) *
      heaviside (charCoord cBar hc hcpos htop hbot x t) *
      Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hcpos htop hbot x t)) : ℂ)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hzero : ∀ t ∈ Ioi (0 : ℝ), g t = 0 := fun t ht ↦ by
      have hlt : charCoord cBar hc hcpos htop hbot 0 t < 0 := by
        rw [charCoord_def]
        simpa [e] using e.symm.strictMono (show travelTimeIntegral cBar 0 - t < 0 by
          simpa using ht)
      simp [g, heaviside_of_nonpos hlt.le]
    rw [case3InhomGreen_zero, oneSidedLaplace_def]
    have h0 : ∫ t in Ioi (0 : ℝ), g t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hzero]; simp
    change (0 : ℂ) = Complex.exp (coeffTravelIntegral cBar d 0 : ℂ) * ∫ t in Ioi (0 : ℝ), g t
    rw [h0, mul_zero]
  · let φ : ℝ → ℝ := fun y ↦ travelTimeIntegral cBar x - travelTimeIntegral cBar y
    have hφ_anti : StrictAnti φ := fun _ _ hab ↦
      sub_lt_sub_left (strictMono_travelTimeIntegral hc hcpos hab) (travelTimeIntegral cBar x)
    have hφ_img : φ '' Ioo 0 x = Ioo 0 (travelTimeIntegral cBar x) := by
      ext t; simp only [mem_image, mem_Ioo, φ]; constructor
      · rintro ⟨y, ⟨hy0, hyx⟩, rfl⟩
        exact ⟨sub_pos.mpr (strictMono_travelTimeIntegral hc hcpos hyx),
          sub_lt_self _ (by simpa using strictMono_travelTimeIntegral hc hcpos hy0)⟩
      · rintro ⟨ht0, htx⟩
        exact ⟨e.symm (travelTimeIntegral cBar x - t),
          ⟨by simpa [e] using e.symm.strictMono (sub_pos.mpr htx),
            by simpa [e] using e.symm.strictMono (sub_lt_self (travelTimeIntegral cBar x) ht0)⟩,
          by simp [e]⟩
    have hφ_deriv : ∀ y ∈ Ioo 0 x, HasDerivWithinAt φ (-1 / cBar y) (Ioo 0 x) y := fun y _ ↦ by
      simpa [φ, zero_sub, neg_div] using
        ((hasDerivAt_travelTimeIntegral hc (fun y ↦ (hcpos y).ne') y).const_sub
          (travelTimeIntegral cBar x)).hasDerivWithinAt
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hφ_deriv hφ_anti.injective.injOn g
    rw [hφ_img] at hjac
    have hsupp : (Ioi (0 : ℝ)).indicator g =
        (Ioo (0 : ℝ) (travelTimeIntegral cBar x)).indicator g := by
      ext t; by_cases ht0 : 0 < t
      · by_cases htx : t < travelTimeIntegral cBar x
        · simp [ht0, htx]
        · have hle : charCoord cBar hc hcpos htop hbot x t ≤ 0 := by
            rw [charCoord_def]; simpa [e] using e.symm.monotone (sub_nonpos.mpr (not_lt.mp htx))
          simp [ht0, htx, show g t = 0 by simp [g, heaviside_of_nonpos hle]]
      · simp [ht0]
    have hlap : oneSidedLaplace (fun t ↦
        (f₂ (charCoord cBar hc hcpos htop hbot x t) *
          heaviside (charCoord cBar hc hcpos htop hbot x t) *
          Real.exp (-coeffTravelIntegral cBar d
            (charCoord cBar hc hcpos htop hbot x t)) : ℂ)) s =
        ∫ t in Ioo 0 (travelTimeIntegral cBar x), g t := by
      rw [oneSidedLaplace_def, ← integral_indicator measurableSet_Ioi, hsupp,
        integral_indicator measurableSet_Ioo]
    rw [hlap, hjac, ← integral_const_mul, case3InhomGreen_def,
      intervalIntegral.integral_of_le hx_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hcoord_eq : charCoord cBar hc hcpos htop hbot x (φ y) = y := by
      simp only [charCoord_def, φ, sub_sub_cancel]
      exact charTravelEquiv_symm_travelTimeIntegral cBar hc hcpos htop hbot y
    rw [show |-1 / cBar y| = 1 / cBar y by
      rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (hcpos y))]; ring, Complex.real_smul]
    simp only [g, hcoord_eq, heaviside_of_pos hy.1, φ]; push_cast
    symm
    calc Complex.exp (coeffTravelIntegral cBar d x : ℂ) * ((1 : ℂ) / (cBar y : ℂ) *
          (Complex.exp (-s * ((travelTimeIntegral cBar x : ℂ) -
              (travelTimeIntegral cBar y : ℂ))) *
            ((f₂ y : ℂ) * 1 * Complex.exp (-(coeffTravelIntegral cBar d y : ℂ)))))
        = ((f₂ y : ℂ) / (cBar y : ℂ)) * (Complex.exp (coeffTravelIntegral cBar d x : ℂ) *
            (Complex.exp (-(coeffTravelIntegral cBar d y : ℂ)) *
              Complex.exp (-s * ((travelTimeIntegral cBar x : ℂ) -
                (travelTimeIntegral cBar y : ℂ))))) := by ring
      _ = ((f₂ y : ℂ) / (cBar y : ℂ)) * Complex.exp ((coeffTravelIntegral cBar d x : ℂ) -
            (coeffTravelIntegral cBar d y : ℂ) -
            s * ((travelTimeIntegral cBar x : ℂ) - (travelTimeIntegral cBar y : ℂ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; ring

end InhomogeneousGreen

/-! ### 3. Resolvent Geometric Series and Laplace-Space Series -/

section ResolventSeries

/-- Laplace-domain boundary resolvent factor $R(s)$ (`\eqref{eqn: R}`). -/
noncomputable def case3Resolvent (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) : ℂ :=
  (Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) + s * (travelTimeIntegral cBar L : ℂ)) -
    (R₀ : ℂ) * (R_L : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
      s * (travelTimeIntegral cBar L : ℂ)))⁻¹

theorem case3Resolvent_def (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) :
    case3Resolvent a d cBar L R₀ R_L s =
      (Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) + s * (travelTimeIntegral cBar L : ℂ)) -
        (R₀ : ℂ) * (R_L : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
          s * (travelTimeIntegral cBar L : ℂ)))⁻¹ := by rfl

/-- Homogeneous boundary coefficient $C_1(s)$ for Case 3 (`\eqref{eqn: R}`). -/
noncomputable def case3Coeff1 (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) : ℂ :=
  (R_L : ℂ) * case3Resolvent a d cBar L R₀ R_L s * case3InhomGreen d cBar f₂ L s

theorem case3Coeff1_def (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) :
    case3Coeff1 a d cBar f₂ L R₀ R_L s =
      (R_L : ℂ) * case3Resolvent a d cBar L R₀ R_L s * case3InhomGreen d cBar f₂ L s := by rfl

/-- Homogeneous boundary coefficient $C_2(s)$ for Case 3 (`\eqref{eqn: R}`). -/
noncomputable def case3Coeff2 (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) : ℂ :=
  (R₀ : ℂ) * (R_L : ℂ) * case3Resolvent a d cBar L R₀ R_L s * case3InhomGreen d cBar f₂ L s

theorem case3Coeff2_def (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) :
    case3Coeff2 a d cBar f₂ L R₀ R_L s =
      (R₀ : ℂ) * (R_L : ℂ) * case3Resolvent a d cBar L R₀ R_L s *
        case3InhomGreen d cBar f₂ L s := by rfl

private lemma case3Resolvent_denom_factor (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) :
    Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) + s * (travelTimeIntegral cBar L : ℂ)) -
      (R₀ : ℂ) * (R_L : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
        s * (travelTimeIntegral cBar L : ℂ)) =
      Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) + s * (travelTimeIntegral cBar L : ℂ)) *
        (1 - ((R₀ * R_L : ℝ) : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) +
          (coeffTravelIntegral cBar a L : ℂ) - 2 * s * (travelTimeIntegral cBar L : ℂ))) := by
  rw [mul_sub, mul_one, Complex.ofReal_mul]; congr 1
  rw [mul_left_comm _ ((R₀ : ℂ) * (R_L : ℂ)), ← Complex.exp_add]
  congr 3; ring

private lemma case3Resolvent_ratio_norm_lt_one (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ)
    (hI : 0 < travelTimeIntegral cBar L)
    (hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < s.re) :
    ‖((R₀ * R_L : ℝ) : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) +
      (coeffTravelIntegral cBar a L : ℂ) - 2 * s * (travelTimeIntegral cBar L : ℂ))‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_im, mul_zero]
  by_cases hR : R₀ * R_L = 0
  · simp [hR]
  · rcases hs with h0 | hlt
    · exact absurd h0 hR
    · have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * travelTimeIntegral cBar L)).mp hlt
      have hexp : |R₀ * R_L| < Real.exp (-(coeffTravelIntegral cBar d L +
          coeffTravelIntegral cBar a L - 2 * s.re * travelTimeIntegral cBar L)) := by
        rw [← Real.exp_log (abs_pos.mpr hR)]; exact Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg] at hexp
      have hprod := mul_lt_mul_of_pos_right hexp (Real.exp_pos (coeffTravelIntegral cBar d L +
        coeffTravelIntegral cBar a L - 2 * s.re * travelTimeIntegral cBar L))
      rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hprod

theorem case3Resolvent_eq_tsum (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ)
    (hI : 0 < travelTimeIntegral cBar L)
    (hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < s.re) :
    Summable (fun n : ℕ ↦ ((R₀ * R_L : ℝ) : ℂ) ^ n *
      Complex.exp ((n : ℂ) * ((coeffTravelIntegral cBar d L : ℂ) +
        (coeffTravelIntegral cBar a L : ℂ) - 2 * s * (travelTimeIntegral cBar L : ℂ)))) ∧
    case3Resolvent a d cBar L R₀ R_L s =
      Complex.exp ((coeffTravelIntegral cBar a L : ℂ) - s * (travelTimeIntegral cBar L : ℂ)) *
        ∑' n : ℕ, ((R₀ * R_L : ℝ) : ℂ) ^ n *
          Complex.exp ((n : ℂ) * ((coeffTravelIntegral cBar d L : ℂ) +
            (coeffTravelIntegral cBar a L : ℂ) - 2 * s * (travelTimeIntegral cBar L : ℂ))) := by
  let r : ℂ := ((R₀ * R_L : ℝ) : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) +
    (coeffTravelIntegral cBar a L : ℂ) - 2 * s * (travelTimeIntegral cBar L : ℂ))
  have hr : ‖r‖ < 1 := case3Resolvent_ratio_norm_lt_one a d cBar L R₀ R_L s hI hs
  rw [show (fun n : ℕ ↦ ((R₀ * R_L : ℝ) : ℂ) ^ n * Complex.exp ((n : ℂ) *
      ((coeffTravelIntegral cBar d L : ℂ) + (coeffTravelIntegral cBar a L : ℂ) -
        2 * s * (travelTimeIntegral cBar L : ℂ)))) = fun n ↦ r ^ n from
    funext fun n ↦ by simp only [r, mul_pow, ← Complex.exp_nat_mul]]
  refine ⟨summable_geometric_of_norm_lt_one hr, ?_⟩
  rw [tsum_geometric_of_norm_lt_one hr, case3Resolvent_def, case3Resolvent_denom_factor, mul_inv,
    ← Complex.exp_neg]
  congr 2; ring

theorem case3Resolvent_denom_ne_zero (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ)
    (hI : 0 < travelTimeIntegral cBar L)
    (hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < s.re) :
    Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) + s * (travelTimeIntegral cBar L : ℂ)) -
      (R₀ : ℂ) * (R_L : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
        s * (travelTimeIntegral cBar L : ℂ)) ≠ 0 := by
  rw [case3Resolvent_denom_factor]
  refine mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr fun h ↦ ?_)
  have hr := case3Resolvent_ratio_norm_lt_one a d cBar L R₀ R_L s hI hs
  rw [← h, norm_one] at hr; exact lt_irrefl 1 hr

/-- Reflected amplitude exponent $y_n(x)$ for the first Case 3 characteristic component. -/
noncomputable def case3YN (a d cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -coeffTravelIntegral cBar a x + coeffTravelIntegral cBar a L +
    (n : ℝ) * (coeffTravelIntegral cBar d L + coeffTravelIntegral cBar a L) +
    coeffTravelIntegral cBar d L

theorem case3YN_def (a d cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) :
    case3YN a d cBar L n x = -coeffTravelIntegral cBar a x + coeffTravelIntegral cBar a L +
      (n : ℝ) * (coeffTravelIntegral cBar d L + coeffTravelIntegral cBar a L) +
      coeffTravelIntegral cBar d L := by rfl

/-- Reflected amplitude exponent $z_n(x)$ for the second Case 3 characteristic component. -/
noncomputable def case3ZN (a d cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  coeffTravelIntegral cBar d x + coeffTravelIntegral cBar a L +
    (n : ℝ) * (coeffTravelIntegral cBar d L + coeffTravelIntegral cBar a L) +
    coeffTravelIntegral cBar d L

theorem case3ZN_def (a d cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) :
    case3ZN a d cBar L n x = coeffTravelIntegral cBar d x + coeffTravelIntegral cBar a L +
      (n : ℝ) * (coeffTravelIntegral cBar d L + coeffTravelIntegral cBar a L) +
      coeffTravelIntegral cBar d L := by rfl

/-- Arrival travel-time shift $\alpha_n(x)$ for the first Case 3 characteristic component. -/
noncomputable def case3AlphaN (cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -travelTimeIntegral cBar x + (2 * (n : ℝ) + 1) * travelTimeIntegral cBar L

theorem case3AlphaN_def (cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) :
    case3AlphaN cBar L n x =
      -travelTimeIntegral cBar x + (2 * (n : ℝ) + 1) * travelTimeIntegral cBar L := by rfl

/-- Arrival travel-time shift $\beta_n(x)$ for the second Case 3 characteristic component. -/
noncomputable def case3BetaN (cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  travelTimeIntegral cBar x + (2 * (n : ℝ) + 1) * travelTimeIntegral cBar L

theorem case3BetaN_def (cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) :
    case3BetaN cBar L n x =
      travelTimeIntegral cBar x + (2 * (n : ℝ) + 1) * travelTimeIntegral cBar L := by rfl

theorem case3YN_const (a₀ d₀ c₀ L : ℝ) (n : ℕ) (x : ℝ) :
    case3YN (fun _ ↦ a₀) (fun _ ↦ d₀) (fun _ ↦ c₀) L n x =
      (-a₀ * x + a₀ * L + (n : ℝ) * L * (a₀ + d₀) + d₀ * L) / c₀ := by
  simp only [case3YN_def, coeffTravelIntegral_const]; ring

theorem case3ZN_const (a₀ d₀ c₀ L : ℝ) (n : ℕ) (x : ℝ) :
    case3ZN (fun _ ↦ a₀) (fun _ ↦ d₀) (fun _ ↦ c₀) L n x =
      (d₀ * x + a₀ * L + (n : ℝ) * L * (a₀ + d₀) + d₀ * L) / c₀ := by
  simp only [case3ZN_def, coeffTravelIntegral_const]; ring

theorem case3AlphaN_const (c₀ L : ℝ) (n : ℕ) (x : ℝ) :
    case3AlphaN (fun _ ↦ c₀) L n x = ((2 * (n : ℝ) + 1) * L - x) / c₀ := by
  simp only [case3AlphaN_def, travelTimeIntegral_const]; ring

theorem case3BetaN_const (c₀ L : ℝ) (n : ℕ) (x : ℝ) :
    case3BetaN (fun _ ↦ c₀) L n x = ((2 * (n : ℝ) + 1) * L + x) / c₀ := by
  simp only [case3BetaN_def, travelTimeIntegral_const]; ring

/-- First Laplace-domain characteristic component $\hat{w}_1(x, s)$ for Case 3. -/
noncomputable def case3LaplaceW1 (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (x : ℝ) (s : ℂ) : ℂ :=
  case3InhomComponentSol a d cBar f₂ s (case3Coeff1 a d cBar f₂ L R₀ R_L s)
    (case3Coeff2 a d cBar f₂ L R₀ R_L s) x 0

theorem case3LaplaceW1_def (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (x : ℝ) (s : ℂ) :
    case3LaplaceW1 a d cBar f₂ L R₀ R_L x s = case3Coeff1 a d cBar f₂ L R₀ R_L s *
      Complex.exp (-(coeffTravelIntegral cBar a x : ℂ) + s * (travelTimeIntegral cBar x : ℂ)) := by
  rw [case3LaplaceW1, case3InhomComponentSol_apply_zero]

/-- Second Laplace-domain characteristic component $\hat{w}_2(x, s)$ for Case 3. -/
noncomputable def case3LaplaceW2 (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (x : ℝ) (s : ℂ) : ℂ :=
  case3InhomComponentSol a d cBar f₂ s (case3Coeff1 a d cBar f₂ L R₀ R_L s)
    (case3Coeff2 a d cBar f₂ L R₀ R_L s) x 1

theorem case3LaplaceW2_def (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (x : ℝ) (s : ℂ) :
    case3LaplaceW2 a d cBar f₂ L R₀ R_L x s = case3Coeff2 a d cBar f₂ L R₀ R_L s *
      Complex.exp ((coeffTravelIntegral cBar d x : ℂ) - s * (travelTimeIntegral cBar x : ℂ)) +
      case3InhomGreen d cBar f₂ x s := by
  rw [case3LaplaceW2, case3InhomComponentSol_apply_one]

theorem case3LaplaceSol_bc_zero (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) :
    case3LaplaceW2 a d cBar f₂ L R₀ R_L 0 s =
      (R₀ : ℂ) * case3LaplaceW1 a d cBar f₂ L R₀ R_L 0 s := by
  simp [case3LaplaceW1_def, case3LaplaceW2_def, case3Coeff1_def, case3Coeff2_def, mul_assoc]

theorem case3LaplaceSol_bc_L (a d cBar f₂ : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ)
    (hdenom : Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) +
        s * (travelTimeIntegral cBar L : ℂ)) -
      (R₀ : ℂ) * (R_L : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
        s * (travelTimeIntegral cBar L : ℂ)) ≠ 0) :
    case3LaplaceW1 a d cBar f₂ L R₀ R_L L s =
      (R_L : ℂ) * case3LaplaceW2 a d cBar f₂ L R₀ R_L L s := by
  rw [case3LaplaceW1_def, case3LaplaceW2_def, case3Coeff1_def, case3Coeff2_def, case3Resolvent_def]
  set E₁ := Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) + s * (travelTimeIntegral cBar L : ℂ))
  set E₂ := Complex.exp ((coeffTravelIntegral cBar d L : ℂ) - s * (travelTimeIntegral cBar L : ℂ))
  set G := case3InhomGreen d cBar f₂ L s
  have hinv : (E₁ - (R₀ : ℂ) * (R_L : ℂ) * E₂) * (E₁ - (R₀ : ℂ) * (R_L : ℂ) * E₂)⁻¹ = 1 :=
    mul_inv_cancel₀ hdenom
  calc (R_L : ℂ) * (E₁ - (R₀ : ℂ) * (R_L : ℂ) * E₂)⁻¹ * G * E₁
      = (R_L : ℂ) * G * (((E₁ - (R₀ : ℂ) * (R_L : ℂ) * E₂) + (R₀ : ℂ) * (R_L : ℂ) * E₂) *
          (E₁ - (R₀ : ℂ) * (R_L : ℂ) * E₂)⁻¹) := by ring
    _ = (R_L : ℂ) * G * (1 + (R₀ : ℂ) * (R_L : ℂ) * E₂ *
          (E₁ - (R₀ : ℂ) * (R_L : ℂ) * E₂)⁻¹) := by rw [add_mul, hinv]
    _ = (R_L : ℂ) * ((R₀ : ℂ) * (R_L : ℂ) * (E₁ - (R₀ : ℂ) * (R_L : ℂ) * E₂)⁻¹ * G * E₂ + G) :=
        by ring

theorem hasDerivWithinAt_case3LaplaceSol {a d cBar f₂ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha : ContinuousOn a (Icc 0 L)) (hd : ContinuousOn d (Icc 0 L))
    (hcBar : ContinuousOn cBar (Icc 0 L)) (hcBar0 : ∀ y ∈ Icc 0 L, cBar y ≠ 0)
    (hf₂ : ContinuousOn f₂ (Icc 0 L)) (R₀ R_L : ℝ) (s : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (fun y ↦ ![case3LaplaceW1 a d cBar f₂ L R₀ R_L y s,
        case3LaplaceW2 a d cBar f₂ L R₀ R_L y s])
      (charSystemMatrix a 0 0 d cBar x s *ᵥ ![case3LaplaceW1 a d cBar f₂ L R₀ R_L x s,
          case3LaplaceW2 a d cBar f₂ L R₀ R_L x s] +
        (charWaveMatrix cBar x)⁻¹ *ᵥ ![0, (f₂ x : ℂ)]) (Icc 0 L) x := by
  rw [show (fun y ↦ ![case3LaplaceW1 a d cBar f₂ L R₀ R_L y s,
      case3LaplaceW2 a d cBar f₂ L R₀ R_L y s]) =
      case3InhomComponentSol a d cBar f₂ s (case3Coeff1 a d cBar f₂ L R₀ R_L s)
        (case3Coeff2 a d cBar f₂ L R₀ R_L s) from funext fun y ↦ by ext i; fin_cases i <;> rfl]
  exact hasDerivWithinAt_case3InhomSol hL ha hd hcBar hcBar0 hf₂ s _ _ hx

private lemma case3_laplace_series_helper (P Lf aL dL xE sL sX : ℂ) {R : ℝ}
    (hsum : Summable (fun n : ℕ ↦ (R : ℂ) ^ n * Complex.exp ((n : ℂ) * (dL + aL - 2 * sL)))) :
    P * (Complex.exp (aL - sL) * ∑' n : ℕ, (R : ℂ) ^ n *
        Complex.exp ((n : ℂ) * (dL + aL - 2 * sL))) * (Complex.exp dL * Lf) *
        Complex.exp (xE - sX) =
      ∑' n : ℕ, P * (R : ℂ) ^ n *
        Complex.exp ((xE + aL + (n : ℂ) * (dL + aL) + dL) - (sX + (2 * (n : ℂ) + 1) * sL)) *
        Lf := by
  let f : ℕ → ℂ := fun n ↦ (R : ℂ) ^ n * Complex.exp ((n : ℂ) * (dL + aL - 2 * sL))
  let Q : ℂ := P * Complex.exp (aL - sL) * Complex.exp dL * Complex.exp (xE - sX)
  rw [show P * (Complex.exp (aL - sL) * ∑' n : ℕ, f n) * (Complex.exp dL * Lf) *
        Complex.exp (xE - sX) = Q * (∑' n : ℕ, f n) * Lf from by simp only [Q]; ring,
    ← hsum.tsum_mul_left, ← (hsum.mul_left Q).tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  rw [show Q * f n * Lf = P * (R : ℂ) ^ n *
      (Complex.exp (aL - sL) * Complex.exp dL * Complex.exp (xE - sX) *
        Complex.exp ((n : ℂ) * (dL + aL - 2 * sL))) * Lf from by simp only [Q, f]; ring,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 3; ring

theorem case3LaplaceW1_eq_tsum (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hcpos : ∀ y, 0 < cBar y) (htop : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hbot : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (R₀ R_L : ℝ) (s : ℂ)
    (hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < s.re) (x : ℝ) :
    case3LaplaceW1 a d cBar f₂ L R₀ R_L x s =
      ∑' n : ℕ, (R_L : ℂ) * ((R₀ * R_L : ℝ) : ℂ) ^ n *
        Complex.exp ((case3YN a d cBar L n x : ℂ) - s * (case3AlphaN cBar L n x : ℂ)) *
        oneSidedLaplace (fun t ↦ (f₂ (charCoord cBar hc hcpos htop hbot L t) *
          heaviside (charCoord cBar hc hcpos htop hbot L t) *
          Real.exp (-coeffTravelIntegral cBar d
            (charCoord cBar hc hcpos htop hbot L t)) : ℂ)) s := by
  have hI := travelTimeIntegral_pos hL hc.continuousOn fun y _ ↦ hcpos y
  obtain ⟨hsum, hres⟩ := case3Resolvent_eq_tsum a d cBar L R₀ R_L s hI hs
  let Lf : ℂ := oneSidedLaplace (fun t ↦ (f₂ (charCoord cBar hc hcpos htop hbot L t) *
    heaviside (charCoord cBar hc hcpos htop hbot L t) *
    Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hcpos htop hbot L t)) : ℂ)) s
  have hhelp := case3_laplace_series_helper (R := R₀ * R_L) (R_L : ℂ) Lf
    (coeffTravelIntegral cBar a L : ℂ) (coeffTravelIntegral cBar d L : ℂ)
    (-(coeffTravelIntegral cBar a x : ℂ)) (s * (travelTimeIntegral cBar L : ℂ))
    (-(s * (travelTimeIntegral cBar x : ℂ))) (by simpa only [mul_assoc] using hsum)
  rw [sub_neg_eq_add] at hhelp
  simp only [show (2 : ℂ) * (s * (travelTimeIntegral cBar L : ℂ)) =
    2 * s * (travelTimeIntegral cBar L : ℂ) from by ring] at hhelp
  rw [case3LaplaceW1_def, case3Coeff1_def, hres,
    case3InhomGreen_eq_laplace d cBar f₂ hc hcpos htop hbot hL.le s]
  dsimp only [Lf] at hhelp
  rw [hhelp]
  refine tsum_congr fun n ↦ ?_
  simp only [case3YN_def, case3AlphaN_def]; push_cast; congr 3; ring

theorem case3LaplaceW2_eq_tsum (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hcpos : ∀ y, 0 < cBar y) (htop : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hbot : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (R₀ R_L : ℝ) (s : ℂ)
    (hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < s.re) (x : ℝ) :
    case3LaplaceW2 a d cBar f₂ L R₀ R_L x s = case3InhomGreen d cBar f₂ x s +
      ∑' n : ℕ, ((R₀ * R_L : ℝ) : ℂ) ^ (n + 1) *
        Complex.exp ((case3ZN a d cBar L n x : ℂ) - s * (case3BetaN cBar L n x : ℂ)) *
        oneSidedLaplace (fun t ↦ (f₂ (charCoord cBar hc hcpos htop hbot L t) *
          heaviside (charCoord cBar hc hcpos htop hbot L t) *
          Real.exp (-coeffTravelIntegral cBar d
            (charCoord cBar hc hcpos htop hbot L t)) : ℂ)) s := by
  have hI := travelTimeIntegral_pos hL hc.continuousOn fun y _ ↦ hcpos y
  obtain ⟨hsum, hres⟩ := case3Resolvent_eq_tsum a d cBar L R₀ R_L s hI hs
  let Lf : ℂ := oneSidedLaplace (fun t ↦ (f₂ (charCoord cBar hc hcpos htop hbot L t) *
    heaviside (charCoord cBar hc hcpos htop hbot L t) *
    Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hcpos htop hbot L t)) : ℂ)) s
  have hhelp := case3_laplace_series_helper (R := R₀ * R_L) ((R₀ * R_L : ℝ) : ℂ) Lf
    (coeffTravelIntegral cBar a L : ℂ) (coeffTravelIntegral cBar d L : ℂ)
    (coeffTravelIntegral cBar d x : ℂ) (s * (travelTimeIntegral cBar L : ℂ))
    (s * (travelTimeIntegral cBar x : ℂ)) (by simpa only [mul_assoc] using hsum)
  simp only [show (2 : ℂ) * (s * (travelTimeIntegral cBar L : ℂ)) =
    2 * s * (travelTimeIntegral cBar L : ℂ) from by ring] at hhelp
  rw [case3LaplaceW2_def, case3Coeff2_def, hres,
    case3InhomGreen_eq_laplace d cBar f₂ hc hcpos htop hbot hL.le s, add_comm]
  congr 1
  rw [show (R₀ : ℂ) * (R_L : ℂ) = ((R₀ * R_L : ℝ) : ℂ) from by push_cast; ring]
  dsimp only [Lf] at hhelp
  rw [hhelp]
  refine tsum_congr fun n ↦ ?_
  simp only [pow_succ', case3ZN_def, case3BetaN_def]; push_cast; congr 3; ring

end ResolventSeries

end Papers.arxiv_2412_05399
