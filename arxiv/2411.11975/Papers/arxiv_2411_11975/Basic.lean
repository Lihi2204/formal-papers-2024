module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.Complex.WolffDenjoy
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import PaperLib.Analysis.Complex.InnerFunction.Cowen
import PaperLib.Analysis.Complex.WolffDenjoy.ErgodicRates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Foundations of the Slope Problem for Non-Elliptic Self-Maps

Section 1 foundations for discrete iteration on the unit disc `Metric.ball (0 : ℂ) 1` and the
upper half-plane `ℍ = {z : ℂ | 0 < z.im}`:

1. **Cayley Conjugation**: `cayleyToUHP` (`S(w) = i (τ + w) / (τ - w)`) and `cayleyFromUHP`
   (`S⁻¹(z) = τ (z - i) / (z + i)`) for `‖τ‖ = 1`, iterate conjugation, and the argument
   correspondence `arg (1 - conj τ * w_{n_k}) → s ↔ arg (S(w_{n_k})) → π / 2 - s`.
2. **Denjoy–Wolff Theorem on the Unit Disc**: `denjoy_wolff_disc`, proving
   locally uniform convergence of `g^[n]` to a unique boundary point `τ ∈ Metric.sphere (0 : ℂ) 1`.
3. **Slopes and Hyperbolic Step**: `slopeSet` (`Slope[f, z₀]`), `uhpHyperbolicDist`,
   `uhpHyperbolicStep`, parabolic/hyperbolic classification (`IsUHPParabolic`, `IsUHPHyperbolic`),
   and zero vs. positive hyperbolic step (`IsZeroHyperbolicStep`, `IsPositiveHyperbolicStep`).
4. **Slope Interval Theorem**:
   `slopeSet_eq_Icc_of_isUHPParabolic_isZeroHyperbolicStep`, showing that every parabolic self-map
   of `ℍ` of zero hyperbolic step with Denjoy–Wolff point `∞` has `Slope[f, z] = [a, b]` for some
   `0 ≤ a ≤ b ≤ π` independent of `z ∈ ℍ`.

## Main declarations

* `Papers.arxiv_2411_11975.cayleyToUHP`, `Papers.arxiv_2411_11975.cayleyFromUHP`,
  `Papers.arxiv_2411_11975.IsNonEllipticDiscSelfMap`, `Papers.arxiv_2411_11975.IsUHPSelfMap`,
  `Papers.arxiv_2411_11975.HasDenjoyWolffInfty`, `Papers.arxiv_2411_11975.slopeSet`,
  `Papers.arxiv_2411_11975.uhpHyperbolicDist`, `Papers.arxiv_2411_11975.uhpHyperbolicStep`,
  `Papers.arxiv_2411_11975.IsUHPParabolic`, `Papers.arxiv_2411_11975.IsUHPHyperbolic`,
  `Papers.arxiv_2411_11975.IsZeroHyperbolicStep`,
  `Papers.arxiv_2411_11975.IsPositiveHyperbolicStep`.
* `Papers.arxiv_2411_11975.denjoy_wolff_disc`.
* `Papers.arxiv_2411_11975.slopeSet_eq_Icc_of_isUHPParabolic_isZeroHyperbolicStep`.

## Source correspondence

* Section 1 (`arXiv:2411.11975v1`): `\label{thm:DW}`, Definition of `Slope[f, z₀]`,
  parabolic/hyperbolic classification, zero/positive hyperbolic step, `\label{thm:slope-0hs}`.
-/

public section

noncomputable section

open Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2411_11975

/-! ### Cayley Conjugation Between Unit Disc and Upper Half-Plane -/

/-- Cayley map `S(w) = i * (τ + w) / (τ - w)` sending `Metric.ball (0 : ℂ) 1` onto `ℍ` with
`τ ∈ Metric.sphere (0 : ℂ) 1` sent to `∞`. -/
def cayleyToUHP (τ w : ℂ) : ℂ :=
  Complex.I * (τ + w) / (τ - w)

/-- Inverse Cayley map `S⁻¹(z) = τ * (z - i) / (z + i)` sending `ℍ` onto `Metric.ball (0 : ℂ) 1`.
-/
def cayleyFromUHP (τ z : ℂ) : ℂ :=
  τ * ((z - Complex.I) / (z + Complex.I))

/-- Unfolding lemma for `cayleyToUHP`. -/
theorem cayleyToUHP_def (τ w : ℂ) : cayleyToUHP τ w = Complex.I * (τ + w) / (τ - w) := by rfl

/-- Unfolding lemma for `cayleyFromUHP`. -/
theorem cayleyFromUHP_def (τ z : ℂ) :
    cayleyFromUHP τ z = τ * ((z - Complex.I) / (z + Complex.I)) := by rfl

private lemma unit_mul_conj {τ : ℂ} (hτ : ‖τ‖ = 1) : τ * starRingEnd ℂ τ = 1 := by
  rw [mul_comm, Complex.conj_mul', hτ]; norm_num

private lemma unit_ne_zero {τ : ℂ} (hτ : ‖τ‖ = 1) : τ ≠ 0 := by
  intro h; simp [h] at hτ

private lemma cayleyToUHP_eq_rot {τ w : ℂ} (hτ : ‖τ‖ = 1) :
    cayleyToUHP τ w = Complex.I * (1 + starRingEnd ℂ τ * w) / (1 - starRingEnd ℂ τ * w) := by
  have hτ0 := unit_ne_zero hτ
  have hτc := unit_mul_conj hτ
  dsimp only [cayleyToUHP]
  rw [← show τ * (1 + starRingEnd ℂ τ * w) = τ + w by linear_combination w * hτc,
    ← show τ * (1 - starRingEnd ℂ τ * w) = τ - w by linear_combination -w * hτc]
  field_simp [hτ0]

/-- `cayleyToUHP τ` maps `Metric.ball (0 : ℂ) 1` into `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem cayleyToUHP_mapsTo {τ : ℂ} (hτ : ‖τ‖ = 1) :
    MapsTo (cayleyToUHP τ) (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  rw [cayleyToUHP_eq_rot hτ]
  have hrot : starRingEnd ℂ τ * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτ, one_mul]
    exact mem_ball_zero_iff.mp hw
  exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hrot

/-- `cayleyFromUHP τ` maps `UpperHalfPlane.upperHalfPlaneSet` into `Metric.ball (0 : ℂ) 1`. -/
theorem cayleyFromUHP_mapsTo {τ : ℂ} (hτ : ‖τ‖ = 1) :
    MapsTo (cayleyFromUHP τ) UpperHalfPlane.upperHalfPlaneSet (ball (0 : ℂ) 1) := by
  intro z hz
  dsimp only [cayleyFromUHP]
  rw [mem_ball_zero_iff, norm_mul, hτ, one_mul]
  exact mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz)

/-- Left inverse relation `cayleyFromUHP τ (cayleyToUHP τ w) = w` on `Metric.ball (0 : ℂ) 1`. -/
theorem cayleyFromUHP_cayleyToUHP {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) :
    cayleyFromUHP τ (cayleyToUHP τ w) = w := by
  have hτ0 := unit_ne_zero hτ
  have hτw : τ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, mem_ball_zero_iff, hτ] at hw; exact lt_irrefl 1 hw
  have him := cayleyToUHP_mapsTo hτ hw
  have hden : cayleyToUHP τ w + Complex.I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt him)
  dsimp only [cayleyFromUHP, cayleyToUHP] at hden ⊢
  field_simp [hden, hτw, hτ0]
  ring

/-- Right inverse relation `cayleyToUHP τ (cayleyFromUHP τ z) = z` on `upperHalfPlaneSet`. -/
theorem cayleyToUHP_cayleyFromUHP {τ z : ℂ} (hτ : ‖τ‖ = 1)
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cayleyToUHP τ (cayleyFromUHP τ z) = z := by
  have hτ0 := unit_ne_zero hτ
  have hzI : z + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  have hden : τ - cayleyFromUHP τ z ≠ 0 := by
    intro h0
    have hw := cayleyFromUHP_mapsTo hτ hz
    rw [← sub_eq_zero.mp h0, mem_ball_zero_iff, hτ] at hw
    exact lt_irrefl 1 hw
  dsimp only [cayleyToUHP, cayleyFromUHP] at hden ⊢
  rw [div_eq_iff hden]
  field_simp [hzI, hτ0]
  ring

/-- `cayleyToUHP τ` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_cayleyToUHP {τ : ℂ} (hτ : ‖τ‖ = 1) :
    DifferentiableOn ℂ (cayleyToUHP τ) (ball (0 : ℂ) 1) := by
  refine ((differentiableOn_const Complex.I).mul
    ((differentiableOn_const τ).add differentiableOn_id)).div
    ((differentiableOn_const τ).sub differentiableOn_id) fun w hw h0 ↦ ?_
  rw [← sub_eq_zero.mp h0, mem_ball_zero_iff, hτ] at hw
  exact lt_irrefl 1 hw

/-- `cayleyFromUHP τ` is holomorphic on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_cayleyFromUHP (τ : ℂ) :
    DifferentiableOn ℂ (cayleyFromUHP τ) UpperHalfPlane.upperHalfPlaneSet := by
  refine (differentiableOn_const τ).mul
    (((differentiableOn_id.sub (differentiableOn_const Complex.I)).div
      (differentiableOn_id.add (differentiableOn_const Complex.I)) fun z hz h0 ↦
        TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz) h0))

/-- Iteration compatibility for Cayley conjugation from `Metric.ball (0 : ℂ) 1` to `ℍ`. -/
theorem iterate_cayleyConj {g : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∀ (n : ℕ) {z : ℂ}, z ∈ UpperHalfPlane.upperHalfPlaneSet →
      (fun u ↦ cayleyToUHP τ (g (cayleyFromUHP τ u)))^[n] z =
        cayleyToUHP τ (g^[n] (cayleyFromUHP τ z))
  | 0, z, hz => by simp [cayleyToUHP_cayleyFromUHP hτ hz]
  | n + 1, z, hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterate_cayleyConj hτ hmaps n hz,
        cayleyFromUHP_cayleyToUHP hτ (hmaps.iterate n (cayleyFromUHP_mapsTo hτ hz))]

private lemma arg_mul_of_mem_Ioc {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hsum : Complex.arg x + Complex.arg y ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (x * y) = Complex.arg x + Complex.arg y := by
  have h1 : ((Complex.arg (x * y) : ℝ) : Real.Angle).toReal =
      (((Complex.arg x + Complex.arg y : ℝ) : Real.Angle)).toReal := by
    rw [Real.Angle.coe_add, Complex.arg_mul_coe_angle hx hy]
  rwa [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc _),
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hsum] at h1

private lemma arg_div_of_mem_Ioc {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdiff : Complex.arg x - Complex.arg y ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (x / y) = Complex.arg x - Complex.arg y := by
  have h1 : ((Complex.arg (x / y) : ℝ) : Real.Angle).toReal =
      (((Complex.arg x - Complex.arg y : ℝ) : Real.Angle)).toReal := by
    rw [Real.Angle.coe_sub, Complex.arg_div_coe_angle hx hy]
  rwa [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc _),
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hdiff] at h1

private lemma abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  rw [abs_lt]
  refine ⟨?_, Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)⟩
  have hconj_re : 0 < (starRingEnd ℂ z).re := by simpa using hz
  have hlt := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hconj_re)
  have hne : Complex.arg z ≠ Real.pi := fun h ↦ by
    have := (Complex.arg_eq_pi_iff.mp h).1
    linarith
  simp only [Complex.arg_conj, hne, ↓reduceIte] at hlt
  linarith

/-- Exact argument identity under Cayley conjugation: for `‖τ‖ = 1` and `w ∈ ball 0 1`,
`arg (cayleyToUHP τ w) = π / 2 + arg (1 + conj τ * w) - arg (1 - conj τ * w)`. -/
theorem arg_cayleyToUHP_eq {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.arg (cayleyToUHP τ w) =
      Real.pi / 2 + Complex.arg (1 + starRingEnd ℂ τ * w) -
        Complex.arg (1 - starRingEnd ℂ τ * w) := by
  have hrot : ‖starRingEnd ℂ τ * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj, hτ, one_mul]
    exact mem_ball_zero_iff.mp hw
  set u := starRingEnd ℂ τ * w
  have hu_re : |u.re| < 1 := (abs_re_le_norm u).trans_lt hrot
  have h1u_pos : 0 < (1 - u).re := by simp only [sub_re, one_re]; linarith [(abs_lt.mp hu_re).2]
  have h1pu_pos : 0 < (1 + u).re := by simp only [add_re, one_re]; linarith [(abs_lt.mp hu_re).1]
  have h1u_ne : (1 : ℂ) - u ≠ 0 := fun h0 ↦ by simp [h0] at h1u_pos
  have h1pu_ne : (1 : ℂ) + u ≠ 0 := fun h0 ↦ by simp [h0] at h1pu_pos
  have harg_sub : |Complex.arg (1 - u)| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos h1u_pos
  have harg_add : |Complex.arg (1 + u)| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos h1pu_pos
  have hquot_re : 0 < ((1 + u) / (1 - u)).re := by
    have him := cayleyToUHP_mapsTo hτ hw
    change 0 < (cayleyToUHP τ w).im at him
    rw [cayleyToUHP_eq_rot hτ,
      show Complex.I * (1 + u) / (1 - u) = Complex.I * ((1 + u) / (1 - u)) by ring,
      mul_im, I_re, zero_mul, I_im, one_mul, zero_add] at him
    exact him
  have harg_quot_pi2 : |Complex.arg ((1 + u) / (1 - u))| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_of_re_pos hquot_re
  have harg_quot : Complex.arg ((1 + u) / (1 - u)) =
      Complex.arg (1 + u) - Complex.arg (1 - u) := by
    refine arg_div_of_mem_Ioc h1pu_ne h1u_ne ⟨?_, ?_⟩
    · linarith [(abs_lt.mp harg_add).1, (abs_lt.mp harg_sub).2, Real.pi_pos]
    · linarith [(abs_lt.mp harg_add).2, (abs_lt.mp harg_sub).1, Real.pi_pos]
  rw [cayleyToUHP_eq_rot hτ,
    show Complex.I * (1 + u) / (1 - u) = Complex.I * ((1 + u) / (1 - u)) by ring,
    arg_mul_of_mem_Ioc Complex.I_ne_zero (div_ne_zero h1pu_ne h1u_ne) ⟨?_, ?_⟩,
    Complex.arg_I, harg_quot]
  · ring
  · rw [Complex.arg_I]; linarith [(abs_lt.mp harg_quot_pi2).1, Real.pi_pos]
  · rw [Complex.arg_I]; linarith [(abs_lt.mp harg_quot_pi2).2, Real.pi_pos]

/-- Subsequence slope equivalence between the unit disc at `τ` and `ℍ` at `∞`: if `w k → τ`
in `ball 0 1`, then `arg (1 - conj τ * w k) → s ↔ arg (cayleyToUHP τ (w k)) → π / 2 - s`. -/
theorem tendsto_arg_one_sub_iff_tendsto_arg_cayleyToUHP {τ : ℂ} (hτ : ‖τ‖ = 1)
    {w : ℕ → ℂ} (hw : ∀ k, w k ∈ ball (0 : ℂ) 1) (hlim : Tendsto w atTop (𝓝 τ)) (s : ℝ) :
    Tendsto (fun k ↦ Complex.arg (1 - starRingEnd ℂ τ * w k)) atTop (𝓝 s) ↔
      Tendsto (fun k ↦ Complex.arg (cayleyToUHP τ (w k))) atTop (𝓝 (Real.pi / 2 - s)) := by
  have htwo : Tendsto (fun k ↦ 1 + starRingEnd ℂ τ * w k) atTop (𝓝 (2 : ℂ)) := by
    have h1 : Tendsto (fun k ↦ 1 + starRingEnd ℂ τ * w k) atTop
        (𝓝 (1 + starRingEnd ℂ τ * τ)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hlim)
    have h2 : (1 : ℂ) + starRingEnd ℂ τ * τ = 2 := by
      rw [Complex.conj_mul', hτ]; norm_num
    rwa [h2] at h1
  have harg2 : Tendsto (fun k ↦ Complex.arg (1 + starRingEnd ℂ τ * w k)) atTop (𝓝 0) := by
    have hcont : ContinuousAt Complex.arg (2 : ℂ) :=
      Complex.continuousAt_arg (by norm_num : (2 : ℂ) ∈ Complex.slitPlane)
    have hcomp : Tendsto (fun k ↦ Complex.arg (1 + starRingEnd ℂ τ * w k)) atTop
        (𝓝 (Complex.arg (2 : ℂ))) := hcont.tendsto.comp htwo
    simpa [Complex.arg_ofReal_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using hcomp
  have hcongr : (fun k ↦ Complex.arg (cayleyToUHP τ (w k))) =
      fun k ↦ Real.pi / 2 + Complex.arg (1 + starRingEnd ℂ τ * w k) -
        Complex.arg (1 - starRingEnd ℂ τ * w k) :=
    funext fun k ↦ arg_cayleyToUHP_eq hτ (hw k)
  rw [hcongr]
  constructor
  · intro hs
    simpa using (tendsto_const_nhds.add harg2).sub hs
  · intro hS
    have hdiff : Tendsto (fun k ↦ Real.pi / 2 + Complex.arg (1 + starRingEnd ℂ τ * w k) -
        (Real.pi / 2 + Complex.arg (1 + starRingEnd ℂ τ * w k) -
          Complex.arg (1 - starRingEnd ℂ τ * w k))) atTop
        (𝓝 (Real.pi / 2 + 0 - (Real.pi / 2 - s))) :=
      (tendsto_const_nhds.add harg2).sub hS
    simpa using hdiff

/-! ### Section 1 Definitions and Denjoy–Wolff Theorem -/

/-- A holomorphic self-map of `Metric.ball (0 : ℂ) 1` is **non-elliptic** if it has no fixed point
in `Metric.ball (0 : ℂ) 1`. -/
def IsNonEllipticDiscSelfMap (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
    MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    ∀ w ∈ ball (0 : ℂ) 1, g w ≠ w

/-- Characterization of `IsNonEllipticDiscSelfMap`. -/
theorem isNonEllipticDiscSelfMap_iff {g : ℂ → ℂ} :
    IsNonEllipticDiscSelfMap g ↔
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
        ∀ w ∈ ball (0 : ℂ) 1, g w ≠ w :=
  Iff.rfl

/-- A holomorphic self-map of the upper half-plane `ℍ = {z : ℂ | 0 < z.im}`. -/
def IsUHPSelfMap (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
    MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet

/-- Characterization of `IsUHPSelfMap`. -/
theorem isUHPSelfMap_iff {f : ℂ → ℂ} :
    IsUHPSelfMap f ↔
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet :=
  Iff.rfl

/-- Holomorphicity accessor for `IsUHPSelfMap`. -/
theorem IsUHPSelfMap.differentiableOn {f : ℂ → ℂ} (hf : IsUHPSelfMap f) :
    DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet :=
  hf.1

/-- Self-map accessor for `IsUHPSelfMap`. -/
theorem IsUHPSelfMap.mapsTo {f : ℂ → ℂ} (hf : IsUHPSelfMap f) :
    MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet :=
  hf.2

/-- A holomorphic self-map `f : ℍ → ℍ` has **Denjoy–Wolff point `∞`** if its iterates `f^[n]`
diverge to `∞` (`Bornology.cobounded ℂ`) locally uniformly on `ℍ`. -/
def HasDenjoyWolffInfty (f : ℂ → ℂ) : Prop :=
  IsUHPSelfMap f ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ UpperHalfPlane.upperHalfPlaneSet →
      ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, R < ‖f^[n] z‖

/-- Characterization of `HasDenjoyWolffInfty`. -/
theorem hasDenjoyWolffInfty_iff {f : ℂ → ℂ} :
    HasDenjoyWolffInfty f ↔
      IsUHPSelfMap f ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ UpperHalfPlane.upperHalfPlaneSet →
          ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, R < ‖f^[n] z‖ :=
  Iff.rfl

/-- **Theorem 1.1 (`\label{thm:DW}`, Denjoy–Wolff Theorem)**: every non-elliptic holomorphic
self-map `g` of `Metric.ball (0 : ℂ) 1` admits a unique boundary point `τ ∈ sphere (0 : ℂ) 1`
such that `g^[n] → τ` locally uniformly on `Metric.ball (0 : ℂ) 1`. -/
theorem denjoy_wolff_disc {g : ℂ → ℂ} (hg : IsNonEllipticDiscSelfMap g) :
    ∃! τ ∈ sphere (0 : ℂ) 1,
      TendstoLocallyUniformlyOn (fun n w ↦ g^[n] w) (fun _ ↦ τ) atTop (ball (0 : ℂ) 1) ∧
        ∀ w ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ g^[n] w) atTop (𝓝 τ) := by
  rcases hg with ⟨hdiff, hmaps, hnofix⟩
  have hnot_aut : ¬ Complex.IsEllipticAut g := fun haut ↦ by
    obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := Complex.isEllipticAut_iff.mp haut
    exact hnofix z₀ hz₀ hgz₀
  rcases Complex.exists_fixedPt_or_denjoy_wolff_sphere hdiff hmaps hnot_aut with
    ⟨z₀, hz₀, hgz₀, _, _⟩ | ⟨_, τ, ⟨hτ, hconv, hnt, δ, hδ0, hδ1, hang⟩, huniq⟩
  · exact (hnofix z₀ hz₀ hgz₀).elim
  · refine ⟨τ, ⟨hτ, hconv, fun w hw ↦ hconv.tendsto_at hw⟩, ?_⟩
    rintro τ' ⟨hτ', hconv', _⟩
    have hτ_eq : τ' = τ := tendsto_nhds_unique (hconv'.tendsto_at (mem_ball_self one_pos))
      (hconv.tendsto_at (mem_ball_self one_pos))
    subst hτ_eq
    exact huniq τ' ⟨hτ', hconv', hnt, δ, hδ0, hδ1, hang⟩

/-- **Set of slopes** `Slope[f, z₀]` of a self-map `f` of `ℍ` at `z₀ ∈ ℍ`: the set of
`s ∈ [0, π]` admitting a strictly increasing subsequence `{n_k}` with `arg (f^[n_k] z₀) → s`. -/
def slopeSet (f : ℂ → ℂ) (z₀ : ℂ) : Set ℝ :=
  {s ∈ Icc (0 : ℝ) Real.pi |
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ Complex.arg (f^[φ k] z₀)) atTop (𝓝 s)}

/-- Unfolding lemma for `slopeSet`. -/
theorem slopeSet_def (f : ℂ → ℂ) (z₀ : ℂ) :
    slopeSet f z₀ = {s ∈ Icc (0 : ℝ) Real.pi |
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ Complex.arg (f^[φ k] z₀)) atTop (𝓝 s)} := by
  rfl

/-- Membership characterization for `slopeSet`. -/
@[simp, grind =]
theorem mem_slopeSet_iff {f : ℂ → ℂ} {z₀ : ℂ} {s : ℝ} :
    s ∈ slopeSet f z₀ ↔ s ∈ Icc (0 : ℝ) Real.pi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ Complex.arg (f^[φ k] z₀)) atTop (𝓝 s) := Iff.rfl

/-- Hyperbolic distance `k_ℍ(z, w)` on the upper half-plane `ℍ` (defaulting to `0` off `ℍ`). -/
def uhpHyperbolicDist (z w : ℂ) : ℝ :=
  if hz : z ∈ UpperHalfPlane.upperHalfPlaneSet then
    if hw : w ∈ UpperHalfPlane.upperHalfPlaneSet then dist (⟨z, hz⟩ : ℍ) ⟨w, hw⟩ else 0
  else 0

/-- Evaluation of `uhpHyperbolicDist` on points of `ℍ`. -/
theorem uhpHyperbolicDist_of_mem {z w : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    uhpHyperbolicDist z w = dist (⟨z, hz⟩ : ℍ) ⟨w, hw⟩ := by
  simp [uhpHyperbolicDist, hz, hw]

/-- Nonnegativity of `uhpHyperbolicDist`. -/
theorem uhpHyperbolicDist_nonneg (z w : ℂ) : 0 ≤ uhpHyperbolicDist z w := by
  dsimp only [uhpHyperbolicDist]
  split_ifs <;> [exact dist_nonneg; exact le_rfl; exact le_rfl]

/-- Symmetry of `uhpHyperbolicDist`. -/
theorem uhpHyperbolicDist_comm (z w : ℂ) : uhpHyperbolicDist z w = uhpHyperbolicDist w z := by
  by_cases hz : z ∈ UpperHalfPlane.upperHalfPlaneSet <;>
    by_cases hw : w ∈ UpperHalfPlane.upperHalfPlaneSet <;>
    simp [uhpHyperbolicDist, hz, hw, UpperHalfPlane.dist_comm]

/-- Schwarz–Pick monotone descent of `n ↦ uhpHyperbolicDist (f^[n + 1] z) (f^[n] z)` for a
holomorphic self-map `f : ℍ → ℍ`. -/
theorem antitone_uhpHyperbolicStepSeq {f : ℂ → ℂ} (hf : IsUHPSelfMap f)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Antitone (fun n : ℕ ↦ uhpHyperbolicDist (f^[n + 1] z) (f^[n] z)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hn : f^[n] z ∈ UpperHalfPlane.upperHalfPlaneSet := hf.2.iterate n hz
  have hn1 : f^[n + 1] z ∈ UpperHalfPlane.upperHalfPlaneSet := hf.2.iterate (n + 1) hz
  have hn2 : f^[n + 2] z ∈ UpperHalfPlane.upperHalfPlaneSet := hf.2.iterate (n + 2) hz
  rw [uhpHyperbolicDist_of_mem hn2 hn1, uhpHyperbolicDist_of_mem hn1 hn]
  have hsp := Fuchsian.dist_map_le_of_differentiableOn_upperHalfPlane hf.1 hf.2
    ⟨f^[n + 1] z, hn1⟩ ⟨f^[n] z, hn⟩
  simpa only [Function.iterate_succ_apply'] using hsp

/-- Limiting hyperbolic step `lim_{n → ∞} k_ℍ(f^[n + 1] z, f^[n] z)` of `f` at `z ∈ ℍ`. -/
def uhpHyperbolicStep (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  liminf (fun n : ℕ ↦ uhpHyperbolicDist (f^[n + 1] z) (f^[n] z)) atTop

/-- For a holomorphic self-map `f : ℍ → ℍ` and `z ∈ ℍ`, the hyperbolic step sequence converges to
`uhpHyperbolicStep f z`. -/
theorem tendsto_uhpHyperbolicStepSeq {f : ℂ → ℂ} (hf : IsUHPSelfMap f)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ uhpHyperbolicDist (f^[n + 1] z) (f^[n] z)) atTop
      (𝓝 (uhpHyperbolicStep f z)) := by
  have hant := antitone_uhpHyperbolicStepSeq hf hz
  have hbdd : BddBelow (range fun n : ℕ ↦ uhpHyperbolicDist (f^[n + 1] z) (f^[n] z)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact uhpHyperbolicDist_nonneg _ _⟩
  have ht := tendsto_atTop_ciInf hant hbdd
  have hlim : liminf (fun n : ℕ ↦ uhpHyperbolicDist (f^[n + 1] z) (f^[n] z)) atTop =
      ⨅ n : ℕ, uhpHyperbolicDist (f^[n + 1] z) (f^[n] z) := ht.liminf_eq
  rwa [uhpHyperbolicStep, hlim]

/-- A holomorphic self-map `f : ℍ → ℍ` has **zero hyperbolic step** if
`lim_{n → ∞} k_ℍ(f^[n + 1] z, f^[n] z) = 0` for all `z ∈ ℍ`. -/
def IsZeroHyperbolicStep (f : ℂ → ℂ) : Prop :=
  IsUHPSelfMap f ∧ ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, uhpHyperbolicStep f z = 0

/-- Characterization of `IsZeroHyperbolicStep`. -/
theorem isZeroHyperbolicStep_iff {f : ℂ → ℂ} :
    IsZeroHyperbolicStep f ↔
      IsUHPSelfMap f ∧ ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, uhpHyperbolicStep f z = 0 :=
  Iff.rfl

/-- A holomorphic self-map `f : ℍ → ℍ` has **positive hyperbolic step** if
`0 < lim_{n → ∞} k_ℍ(f^[n + 1] z, f^[n] z)` for all `z ∈ ℍ`. -/
def IsPositiveHyperbolicStep (f : ℂ → ℂ) : Prop :=
  IsUHPSelfMap f ∧ ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < uhpHyperbolicStep f z

/-- Characterization of `IsPositiveHyperbolicStep`. -/
theorem isPositiveHyperbolicStep_iff {f : ℂ → ℂ} :
    IsPositiveHyperbolicStep f ↔
      IsUHPSelfMap f ∧ ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < uhpHyperbolicStep f z :=
  Iff.rfl

/-- A holomorphic self-map `f : ℍ → ℍ` is **parabolic with Denjoy–Wolff point `∞`** if its
Cayley conjugate `g(w) = (f(i(1+w)/(1-w)) - i) / (f(i(1+w)/(1-w)) + i)` on `ball 0 1` has no
interior fixed point, converges locally uniformly to `1`, and has angular derivative `1` at `1`. -/
def IsUHPParabolic (f : ℂ → ℂ) : Prop :=
  IsUHPSelfMap f ∧
    let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
    (∀ w ∈ ball (0 : ℂ) 1, g w ≠ w) ∧
      TendstoLocallyUniformlyOn (fun n w ↦ g^[n] w) (fun _ ↦ (1 : ℂ)) atTop (ball (0 : ℂ) 1) ∧
      Complex.HasAngularDerivAt g 1 1 1

/-- Characterization of `IsUHPParabolic`. -/
theorem isUHPParabolic_iff {f : ℂ → ℂ} :
    IsUHPParabolic f ↔
      IsUHPSelfMap f ∧
        let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
        (∀ w ∈ ball (0 : ℂ) 1, g w ≠ w) ∧
          TendstoLocallyUniformlyOn (fun n w ↦ g^[n] w) (fun _ ↦ (1 : ℂ)) atTop (ball (0 : ℂ) 1) ∧
          Complex.HasAngularDerivAt g 1 1 1 :=
  Iff.rfl

/-- A holomorphic self-map `f : ℍ → ℍ` is **hyperbolic with Denjoy–Wolff point `∞`** if its
Cayley conjugate `g` on `ball 0 1` converges locally uniformly to `1` and has angular derivative
`δ ∈ (0, 1)` at `1`. -/
def IsUHPHyperbolic (f : ℂ → ℂ) : Prop :=
  IsUHPSelfMap f ∧
    let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
    TendstoLocallyUniformlyOn (fun n w ↦ g^[n] w) (fun _ ↦ (1 : ℂ)) atTop (ball (0 : ℂ) 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Complex.HasAngularDerivAt g 1 1 (δ : ℂ)

/-- Characterization of `IsUHPHyperbolic`. -/
theorem isUHPHyperbolic_iff {f : ℂ → ℂ} :
    IsUHPHyperbolic f ↔
      IsUHPSelfMap f ∧
        let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
        TendstoLocallyUniformlyOn (fun n w ↦ g^[n] w) (fun _ ↦ (1 : ℂ)) atTop (ball (0 : ℂ) 1) ∧
          ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Complex.HasAngularDerivAt g 1 1 (δ : ℂ) :=
  Iff.rfl

/-! ### Slope Interval Theorem for Parabolic Self-Maps of Zero Hyperbolic Step -/

/-- Upper-half-plane hyperbolic distance controls the difference of arguments:
`|arg z - arg w| ≤ 4 * π * sinh (k_ℍ(z, w) / 2) * exp (k_ℍ(z, w) / 2)` for `z, w ∈ ℍ`. -/
theorem abs_arg_sub_arg_le_of_uhpHyperbolicDist {z w : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    |Complex.arg z - Complex.arg w| ≤
      4 * Real.pi * Real.sinh (uhpHyperbolicDist z w / 2) *
        Real.exp (uhpHyperbolicDist z w / 2) := by
  let uz : ℍ := ⟨z, hz⟩
  let uw : ℍ := ⟨w, hw⟩
  have hdist_eq : uhpHyperbolicDist z w = dist uz uw := uhpHyperbolicDist_of_mem hz hw
  rw [hdist_eq]
  have hsinh := UpperHalfPlane.sinh_half_dist uz uw
  have him_ratio : uw.im / uz.im ≤ Real.exp (dist uz uw) := by
    have hlog := UpperHalfPlane.dist_log_im_le uw uz
    rw [UpperHalfPlane.dist_comm, Real.dist_eq, ← Real.log_div uw.im_ne_zero uz.im_ne_zero]
      at hlog
    have hle := (le_abs_self _).trans hlog
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log (div_pos uw.im_pos uz.im_pos)] at hexp
  have hnorm_div : ‖w / z - 1‖ ≤
      2 * Real.sinh (dist uz uw / 2) * Real.exp (dist uz uw / 2) := by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hzw : w / z - 1 = (w - z) / z := by field_simp [hz0]
    rw [hzw, norm_div]
    have hdist_zw : ‖w - z‖ = 2 * Real.sinh (dist uz uw / 2) * √(uz.im * uw.im) := by
      have hc : dist (uz : ℂ) uw = ‖z - w‖ := Complex.dist_eq z w
      have hden_ne : (2 : ℝ) * √(uz.im * uw.im) ≠ 0 := by positivity
      rw [eq_div_iff hden_ne] at hsinh
      rw [norm_sub_rev, ← hc]
      linarith
    have him_le : uz.im ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm z)
    have hsqrt_le : √(uz.im * uw.im) ≤ uz.im * Real.exp (dist uz uw / 2) := by
      have hprod : uz.im * uw.im ≤ (uz.im * Real.exp (dist uz uw / 2)) ^ 2 := by
        calc uz.im * uw.im = uz.im ^ 2 * (uw.im / uz.im) := by field_simp [uz.im_ne_zero]
          _ ≤ uz.im ^ 2 * Real.exp (dist uz uw) := by gcongr
          _ = (uz.im * Real.exp (dist uz uw / 2)) ^ 2 := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩
    rw [hdist_zw, div_le_iff₀ (norm_pos_iff.mpr hz0)]
    calc 2 * Real.sinh (dist uz uw / 2) * √(uz.im * uw.im)
        ≤ 2 * Real.sinh (dist uz uw / 2) * (uz.im * Real.exp (dist uz uw / 2)) := by
            gcongr
      _ ≤ 2 * Real.sinh (dist uz uw / 2) * (‖z‖ * Real.exp (dist uz uw / 2)) := by
            gcongr
      _ = 2 * Real.sinh (dist uz uw / 2) * Real.exp (dist uz uw / 2) * ‖z‖ := by ring
  have harg_diff : Complex.arg w - Complex.arg z = Complex.arg (w / z) := by
    have hz_pos : 0 < Complex.arg z :=
      lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h ↦
        hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
    have hw_pos : 0 < Complex.arg w :=
      lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le) fun h ↦
        hw.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
    have hz_lt : Complex.arg z < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
    have hw_lt : Complex.arg w < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
    refine (arg_div_of_mem_Ioc (fun h ↦ by simp [h] at hw) (fun h ↦ by simp [h] at hz)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).symm
  have harg_wz_le : |Complex.arg (w / z)| ≤ 2 * Real.pi * ‖w / z - 1‖ := by
    by_cases hnorm : 1 / 2 ≤ ‖w / z - 1‖
    · have hpi : |Complex.arg (w / z)| ≤ Real.pi :=
        abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      nlinarith [Real.pi_pos]
    · push Not at hnorm
      have hre : 1 / 2 < (w / z).re := by
        have h1 : |(w / z).re - 1| < 1 / 2 := by
          have := abs_re_le_norm (w / z - 1)
          simp only [sub_re, one_re] at this
          exact this.trans_lt hnorm
        linarith [(abs_lt.mp h1).1]
      have hnorm_ge : 1 / 2 < ‖w / z‖ := hre.trans_le ((le_abs_self _).trans (abs_re_le_norm _))
      have hpi2 : |Complex.arg (w / z)| < Real.pi / 2 :=
        abs_arg_lt_pi_div_two_of_re_pos (by linarith)
      have hsin_le : |Real.sin (Complex.arg (w / z))| ≤ 2 * ‖w / z - 1‖ := by
        rw [Complex.sin_arg, abs_div, abs_of_pos (by linarith : (0 : ℝ) < ‖w / z‖)]
        have him_le' : |(w / z).im| ≤ ‖w / z - 1‖ := by
          simpa using abs_im_le_norm (w / z - 1)
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (w / z - 1)]
      have hmul_sin : 2 / Real.pi * |Complex.arg (w / z)| ≤ |Real.sin (Complex.arg (w / z))| := by
        rcases le_total 0 (Complex.arg (w / z)) with h0 | h0
        · rw [abs_of_nonneg h0]
          exact (Real.mul_le_sin h0 (abs_lt.mp hpi2).2.le).trans (le_abs_self _)
        · rw [abs_of_nonpos h0]
          have h1 := Real.mul_le_sin (neg_nonneg.mpr h0) (by linarith [(abs_lt.mp hpi2).1])
          rw [Real.sin_neg] at h1
          exact h1.trans (neg_le_abs _)
      have h1 : |Complex.arg (w / z)| ≤ Real.pi * ‖w / z - 1‖ := by
        have hpos : 0 < Real.pi := Real.pi_pos
        have h2 := hmul_sin.trans hsin_le
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at h2
        linarith
      nlinarith [Real.pi_pos, norm_nonneg (w / z - 1)]
  rw [abs_sub_comm, harg_diff]
  calc |Complex.arg (w / z)| ≤ 2 * Real.pi * ‖w / z - 1‖ := harg_wz_le
    _ ≤ 2 * Real.pi * (2 * Real.sinh (dist uz uw / 2) * Real.exp (dist uz uw / 2)) := by
        have hpi0 : 0 ≤ 2 * Real.pi := by positivity
        exact mul_le_mul_of_nonneg_left hnorm_div hpi0
    _ = 4 * Real.pi * Real.sinh (dist uz uw / 2) * Real.exp (dist uz uw / 2) := by ring

/-- If two sequences in `ℍ` have vanishing hyperbolic distance `k_ℍ(u_n, v_n) → 0`, then
`|arg (u_n) - arg (v_n)| → 0`. -/
theorem tendsto_abs_arg_sub_zero_of_tendsto_uhpHyperbolicDist {u v : ℕ → ℂ}
    (hu : ∀ n, u n ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hv : ∀ n, v n ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hdist : Tendsto (fun n ↦ uhpHyperbolicDist (u n) (v n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ |Complex.arg (u n) - Complex.arg (v n)|) atTop (𝓝 0) := by
  have hlim0 : Tendsto (fun n ↦
      4 * Real.pi * Real.sinh (uhpHyperbolicDist (u n) (v n) / 2) *
        Real.exp (uhpHyperbolicDist (u n) (v n) / 2)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n ↦ uhpHyperbolicDist (u n) (v n) / 2) atTop (𝓝 0) := by
      simpa using hdist.div_const 2
    have hsinh := (Real.continuous_sinh.tendsto 0).comp hhalf
    have hexp := (Real.continuous_exp.tendsto 0).comp hhalf
    simpa using (tendsto_const_nhds.mul hsinh).mul hexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
    (fun _ ↦ abs_nonneg _) (fun n ↦ abs_arg_sub_arg_le_of_uhpHyperbolicDist (hu n) (hv n))

/-- The cluster point set `{s ∈ [0, π] | ∃ φ strictMono, x (φ k) → s}` of a sequence in `[0, π]`
with vanishing increments `|x (n + 1) - x n| → 0` is a nonempty compact interval `Set.Icc a b`. -/
theorem exists_Icc_eq_subseqLimits_of_vanishing_step {x : ℕ → ℝ}
    (hx_mem : ∀ n, x n ∈ Icc (0 : ℝ) Real.pi)
    (hx_step : Tendsto (fun n ↦ |x (n + 1) - x n|) atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ Real.pi ∧
      {s ∈ Icc (0 : ℝ) Real.pi | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 s)} =
        Icc a b := by
  let S := {s ∈ Icc (0 : ℝ) Real.pi | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 s)}
  have hS_ne : S.Nonempty := by
    obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx_mem
    exact ⟨s, hs, φ, hφ, hlim⟩
  have hS_sub : S ⊆ Icc 0 Real.pi := fun _ hs ↦ hs.1
  have hS_bddB : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS_bddA : BddAbove S := ⟨Real.pi, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_clusterPt]
    intro c hc
    have hc_mem : c ∈ Icc (0 : ℝ) Real.pi :=
      isClosed_Icc.closure_subset (closure_mono hS_sub (mem_closure_iff_clusterPt.mpr hc))
    refine ⟨hc_mem, ?_⟩
    have hfreq : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, |x n - c| < ε := by
      intro ε hε N
      rw [clusterPt_principal_iff] at hc
      obtain ⟨s, hs_ball, hs_S⟩ := hc (Metric.ball c (ε / 2))
        (Metric.ball_mem_nhds c (half_pos hε))
      obtain ⟨φ, hφ, hlim⟩ := hs_S.2
      obtain ⟨K, hK⟩ := ((Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).and
        (eventually_ge_atTop N)).exists
      refine ⟨φ K, le_trans hK.2 (hφ.id_le K), ?_⟩
      have h1 : |x (φ K) - s| < ε / 2 := by simpa [Real.dist_eq] using hK.1
      have h2 : |s - c| < ε / 2 := by simpa [Real.dist_eq] using hs_ball
      calc |x (φ K) - c| = |(x (φ K) - s) + (s - c)| := by ring_nf
        _ ≤ |x (φ K) - s| + |s - c| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    let φ : ℕ → ℕ := Nat.rec
      (Classical.choose (hfreq 1 zero_lt_one 0))
      (fun k prev ↦ Classical.choose
        (hfreq (1 / (k + 2 : ℝ)) (by positivity) (prev + 1)))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec
        (hfreq (1 / (k + 2 : ℝ)) (by positivity) (φ k + 1))).1
    have hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 c) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop (K + 1)] with k hk
      rcases k with _ | k
      · omega
      · have hspec := (Classical.choose_spec
          (hfreq (1 / (k + 2 : ℝ)) (by positivity) (φ k + 1))).2
        have hlt : 1 / (k + 2 : ℝ) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hk1 : (K : ℝ) < (k + 2 : ℝ) := by exact_mod_cast (by omega : K < k + 2)
          have h1e := (div_lt_iff₀ hε).mp hK
          nlinarith
        simpa [Real.dist_eq, φ] using hspec.trans hlt
    exact ⟨φ, hφ_mono, hφ_lim⟩
  have hS_ord : S.OrdConnected := by
    rw [ordConnected_iff]
    intro u hu v hv huv c hc
    rcases eq_or_lt_of_le hc.1 with rfl | huc
    · exact hu
    rcases eq_or_lt_of_le hc.2 with rfl | hcv
    · exact hv
    by_contra hcS
    let S₁ := S ∩ Iic c
    let S₂ := S ∩ Ici c
    have hS₁_closed : IsClosed S₁ := hS_closed.inter isClosed_Iic
    have hS₂_closed : IsClosed S₂ := hS_closed.inter isClosed_Ici
    have hS₁_ne : S₁.Nonempty := ⟨u, hu, huc.le⟩
    have hS₂_ne : S₂.Nonempty := ⟨v, hv, hcv.le⟩
    have hS₁_bddA : BddAbove S₁ := ⟨c, fun _ h ↦ h.2⟩
    have hS₂_bddB : BddBelow S₂ := ⟨c, fun _ h ↦ h.2⟩
    let u₀ := sSup S₁
    let v₀ := sInf S₂
    have hu₀_mem : u₀ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bddA
    have hv₀_mem : v₀ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bddB
    have hu₀_lt_c : u₀ < c := lt_of_le_of_ne hu₀_mem.2 fun heq ↦ hcS (heq ▸ hu₀_mem.1)
    have hc_lt_v₀ : c < v₀ := lt_of_le_of_ne hv₀_mem.2 fun heq ↦ hcS (heq.symm ▸ hv₀_mem.1)
    have hgap : ∀ s ∈ S, s ≤ u₀ ∨ v₀ ≤ s := by
      intro s hs
      rcases le_total s c with hsc | hcs
      · exact Or.inl (le_csSup hS₁_bddA ⟨hs, hsc⟩)
      · exact Or.inr (csInf_le hS₂_bddB ⟨hs, hcs⟩)
    let m := (u₀ + v₀) / 2
    let ε := (v₀ - u₀) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hno_mid : ∀ᶠ n in atTop, x n ∉ Icc (m - ε) (m + ε) := by
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop, x n ∈ Icc (m - ε) (m + ε) := by
        simpa only [Filter.not_eventually, Classical.not_not] using hnot
      obtain ⟨φ, hφ, hφ_mem⟩ := extraction_of_frequently_atTop hfreq
      have hmid_comp : IsCompact (Icc (m - ε) (m + ε)) := isCompact_Icc
      obtain ⟨s, hs_mid, ψ, hψ, hlim⟩ := hmid_comp.tendsto_subseq hφ_mem
      have hs_S : s ∈ S :=
        ⟨isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ hx_mem _),
          φ ∘ ψ, hφ.comp hψ, hlim⟩
      rcases hgap s hs_S with hle | hge
      · dsimp [m, ε] at hs_mid; linarith [hs_mid.1]
      · dsimp [m, ε] at hs_mid; linarith [hs_mid.2]
    have hstep_small : ∀ᶠ n in atTop, |x (n + 1) - x n| < ε :=
      (Metric.tendsto_nhds.mp hx_step ε hε).mono fun n hn ↦ by simpa [Real.dist_eq] using hn
    obtain ⟨N, hN⟩ := (hno_mid.and hstep_small).exists_forall_of_atTop
    obtain ⟨φ₁, hφ₁, hlim₁⟩ := hu₀_mem.1.2
    obtain ⟨K₁, hK₁⟩ := ((Metric.tendsto_nhds.mp hlim₁ ε hε).and (eventually_ge_atTop N)).exists
    let n₁ := φ₁ K₁
    have hn₁_ge : N ≤ n₁ := le_trans hK₁.2 (hφ₁.id_le K₁)
    have hn₁_lt : x n₁ < m - ε := by
      have h1 : |x n₁ - u₀| < ε := by simpa [Real.dist_eq, n₁] using hK₁.1
      have h2 := (abs_lt.mp h1).2
      dsimp [m, ε] at h2 ⊢; linarith
    obtain ⟨φ₂, hφ₂, hlim₂⟩ := hv₀_mem.1.2
    obtain ⟨K₂, hK₂⟩ := ((Metric.tendsto_nhds.mp hlim₂ ε hε).and
      (eventually_ge_atTop (n₁ + 1))).exists
    let n₂ := φ₂ K₂
    have hn₂_gt : n₁ < n₂ := Nat.lt_of_succ_le (le_trans hK₂.2 (hφ₂.id_le K₂))
    have hn₂_gt_m : m + ε < x n₂ := by
      have h1 : |x n₂ - v₀| < ε := by simpa [Real.dist_eq, n₂] using hK₂.1
      have h2 := (abs_lt.mp h1).1
      dsimp [m, ε] at h2 ⊢; linarith
    have hind : ∀ d : ℕ, x (n₁ + d) < m - ε := by
      intro d
      induction d with
      | zero => simpa using hn₁_lt
      | succ d ih =>
          have hst := (hN (n₁ + d) (by omega)).2
          have hnotm := (hN (n₁ + d + 1) (by omega)).1
          have hst_lt : x (n₁ + d + 1) < m + ε := by
            have := (abs_lt.mp hst).2; linarith
          by_contra hge
          push Not at hge
          exact hnotm ⟨hge, hst_lt.le⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hn₂_gt
    have hcontra := hind (d + 1)
    rw [show n₁ + (d + 1) = n₂ by omega] at hcontra
    linarith
  refine ⟨sInf S, sSup S, le_csInf hS_ne fun _ hs ↦ (hS_sub hs).1,
    csInf_le_csSup hS_ne hS_bddB hS_bddA,
    csSup_le hS_ne fun _ hs ↦ (hS_sub hs).2, ?_⟩
  ext t
  refine ⟨fun ht ↦ ⟨csInf_le hS_bddB ht, le_csSup hS_bddA ht⟩, fun ht ↦ ?_⟩
  exact hS_ord.out (hS_closed.csInf_mem hS_ne hS_bddB) (hS_closed.csSup_mem hS_ne hS_bddA) ht

/-- **Theorem 1.3**: Let `f : ℍ → ℍ` be a parabolic self-map of zero
hyperbolic step whose Denjoy–Wolff point is `∞`. Then there exists `0 ≤ a ≤ b ≤ π` such that
`Slope[f, z] = [a, b]` for all `z ∈ ℍ`. -/
theorem slopeSet_eq_Icc_of_isUHPParabolic_isZeroHyperbolicStep {f : ℂ → ℂ}
    (hpar : IsUHPParabolic f) (h0 : IsZeroHyperbolicStep f) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ Real.pi ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, slopeSet f z = Icc a b := by
  let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (differentiableOn_cayleyFromUHP 1).comp
      (hpar.1.1.comp (differentiableOn_cayleyToUHP h1) (cayleyToUHP_mapsTo h1))
      (fun w hw ↦ hpar.1.2 (cayleyToUHP_mapsTo h1 hw))
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
    cayleyFromUHP_mapsTo h1 (hpar.1.2 (cayleyToUHP_mapsTo h1 hw))
  have hcowen := Complex.hasCowenType_of_denjoyWolff_sphere hg_diff hg_maps
    (mem_sphere_zero_iff_norm.mpr h1) (fun w hw ↦ hpar.2.2.1.tendsto_at hw)
  have hdp : Complex.HasCowenType g .doublyParabolic := by
    rcases hcowen with hdp | hhyp | hsp
    · exact hdp
    · obtain ⟨p', hp', hconv', δ, hδ0, hδ1, hang'⟩ :=
        Complex.exists_hasAngularDerivAt_lt_one_of_hyperbolic hg_diff hg_maps hhyp
      have hp1 : p' = 1 := tendsto_nhds_unique (hconv'.tendsto_at (mem_ball_self one_pos))
        (hpar.2.2.1.tendsto_at (mem_ball_self one_pos))
      subst hp1
      have hdeq : (δ : ℂ) = (1 : ℂ) := hang'.unique_deriv hpar.2.2.2
      have : δ = 1 := by exact_mod_cast hdeq
      linarith
    · rw [Complex.hasCowenType_simplyParabolic_iff] at hsp
      obtain ⟨s, hs, hmod⟩ := hsp
      rw [Complex.hasCowenModel_iff] at hmod
      obtain ⟨V, hmodV⟩ := hmod
      rw [Complex.hasCowenModelFor_iff] at hmodV
      obtain ⟨_, ψ, hψ_diff, hψ_maps, _, _, hsemi⟩ := hmodV
      exfalso
      have hw0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hz0 : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
      have hstep0 := h0.2 Complex.I hz0
      have ht := tendsto_uhpHyperbolicStepSeq h0.1 hz0
      rw [hstep0] at ht
      have hψ0 : ψ 0 ∈ UpperHalfPlane.upperHalfPlaneSet := hψ_maps hw0
      let u₀ : ℍ := ⟨ψ 0, hψ0⟩
      have hψ_it : ∀ n : ℕ, ψ (g^[n] 0) = ψ 0 + (n : ℂ) * (s : ℂ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Function.iterate_succ_apply', hsemi _ (hg_maps.iterate n hw0), ih]
            push_cast; ring
      have hI_eq : cayleyFromUHP 1 Complex.I = 0 := by simp [cayleyFromUHP]
      have hfn_eq : ∀ n : ℕ, f^[n] Complex.I = cayleyToUHP 1 (g^[n] 0) := by
        intro n
        have hit_f : ∀ m : ℕ, f^[m] Complex.I =
            (fun u ↦ cayleyToUHP 1 (g (cayleyFromUHP 1 u)))^[m] Complex.I := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
              dsimp only [g]
              rw [cayleyToUHP_cayleyFromUHP h1 (hpar.1.2.iterate m hz0)]
              exact (cayleyToUHP_cayleyFromUHP h1 (hpar.1.2 (hpar.1.2.iterate m hz0))).symm
        rw [hit_f n, iterate_cayleyConj h1 hg_maps n hz0, hI_eq]
      have hlow : ∀ n : ℕ, 2 * Real.arsinh (1 / (2 * u₀.im)) ≤
          uhpHyperbolicDist (f^[n + 1] Complex.I) (f^[n] Complex.I) := by
        intro n
        rw [uhpHyperbolicDist_of_mem (h0.1.2.iterate (n + 1) hz0) (h0.1.2.iterate n hz0)]
        have h2d : dist (⟨f^[n + 1] Complex.I, h0.1.2.iterate (n + 1) hz0⟩ : ℍ)
            ⟨f^[n] Complex.I, h0.1.2.iterate n hz0⟩ =
            2 * TauCeti.hyperbolicDist (g^[n + 1] 0) (g^[n] 0) := by
          rw [Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
          congr 2
          · dsimp only [UpperHalfPlane.coe_mk]
            rw [hfn_eq (n + 1)]
            simpa [cayleyFromUHP] using cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate (n + 1) hw0)
          · dsimp only [UpperHalfPlane.coe_mk]
            rw [hfn_eq n]
            simpa [cayleyFromUHP] using cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate n hw0)
        rw [h2d]
        have hsp_ψ : dist (⟨ψ (g^[n + 1] 0), hψ_maps (hg_maps.iterate (n + 1) hw0)⟩ : ℍ)
            ⟨ψ (g^[n] 0), hψ_maps (hg_maps.iterate n hw0)⟩ ≤
            2 * TauCeti.hyperbolicDist (g^[n + 1] 0) (g^[n] 0) := by
          let Φ : ℂ → ℂ := fun z ↦ ψ (cayleyFromUHP 1 z)
          have hΦ_diff : DifferentiableOn ℂ Φ UpperHalfPlane.upperHalfPlaneSet :=
            hψ_diff.comp (differentiableOn_cayleyFromUHP 1) (cayleyFromUHP_mapsTo h1)
          have hΦ_maps : MapsTo Φ UpperHalfPlane.upperHalfPlaneSet
              UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
            hψ_maps (cayleyFromUHP_mapsTo h1 hz)
          let w₁ : ℍ := ⟨cayleyToUHP 1 (g^[n + 1] 0),
            cayleyToUHP_mapsTo h1 (hg_maps.iterate (n + 1) hw0)⟩
          let w₀ : ℍ := ⟨cayleyToUHP 1 (g^[n] 0), cayleyToUHP_mapsTo h1 (hg_maps.iterate n hw0)⟩
          have hsp := Fuchsian.dist_map_le_of_differentiableOn_upperHalfPlane hΦ_diff hΦ_maps w₁ w₀
          have hΦw₁ : Φ w₁ = ψ (g^[n + 1] 0) := by
            dsimp only [Φ, w₁, UpperHalfPlane.coe_mk]
            rw [cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate (n + 1) hw0)]
          have hΦw₀ : Φ w₀ = ψ (g^[n] 0) := by
            dsimp only [Φ, w₀, UpperHalfPlane.coe_mk]
            rw [cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate n hw0)]
          have hw_dist : dist w₁ w₀ = 2 * TauCeti.hyperbolicDist (g^[n + 1] 0) (g^[n] 0) := by
            rw [Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
            congr 2
            · dsimp only [w₁, UpperHalfPlane.coe_mk]
              simpa [cayleyFromUHP] using cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate (n + 1) hw0)
            · dsimp only [w₀, UpperHalfPlane.coe_mk]
              simpa [cayleyFromUHP] using cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate n hw0)
          calc dist (⟨ψ (g^[n + 1] 0), hψ_maps (hg_maps.iterate (n + 1) hw0)⟩ : ℍ)
                ⟨ψ (g^[n] 0), hψ_maps (hg_maps.iterate n hw0)⟩
              = dist (⟨Φ w₁, hΦ_maps w₁.2⟩ : ℍ) ⟨Φ w₀, hΦ_maps w₀.2⟩ := by
                congr 1 <;> exact UpperHalfPlane.ext (by simp [hΦw₁, hΦw₀])
            _ ≤ dist w₁ w₀ := hsp
            _ = 2 * TauCeti.hyperbolicDist (g^[n + 1] 0) (g^[n] 0) := hw_dist
        have hconst_dist : dist (⟨ψ (g^[n + 1] 0), hψ_maps (hg_maps.iterate (n + 1) hw0)⟩ : ℍ)
            ⟨ψ (g^[n] 0), hψ_maps (hg_maps.iterate n hw0)⟩ =
            2 * Real.arsinh (1 / (2 * u₀.im)) := by
          rw [UpperHalfPlane.dist_eq]
          congr 2
          have him1 : (ψ (g^[n + 1] 0)).im = u₀.im := by
            rw [hψ_it (n + 1)]; simp [u₀]
          have him0 : (ψ (g^[n] 0)).im = u₀.im := by
            rw [hψ_it n]; simp [u₀]
          have hcd : dist (ψ (g^[n + 1] 0)) (ψ (g^[n] 0)) = 1 := by
            rw [Complex.dist_eq, hψ_it (n + 1), hψ_it n]
            have hsub : ψ 0 + ((n + 1 : ℕ) : ℂ) * (s : ℂ) -
                (ψ 0 + (n : ℂ) * (s : ℂ)) = (s : ℂ) := by
              push_cast; ring
            rw [hsub, Complex.norm_real]
            rcases hs with rfl | rfl <;> norm_num
          have hnum : dist (⟨ψ (g^[n + 1] 0), hψ_maps (hg_maps.iterate (n + 1) hw0)⟩ : ℍ).coe
              (⟨ψ (g^[n] 0), hψ_maps (hg_maps.iterate n hw0)⟩ : ℍ).coe = 1 := hcd
          have hden : √((⟨ψ (g^[n + 1] 0), hψ_maps (hg_maps.iterate (n + 1) hw0)⟩ : ℍ).im *
              (⟨ψ (g^[n] 0), hψ_maps (hg_maps.iterate n hw0)⟩ : ℍ).im) = u₀.im := by
            change √((ψ (g^[n + 1] 0)).im * (ψ (g^[n] 0)).im) = u₀.im
            rw [him1, him0, ← sq, Real.sqrt_sq u₀.im_pos.le]
          rw [hnum, hden]
        linarith
      have hlim_ge := ge_of_tendsto' ht hlow
      have hpos : 0 < 2 * Real.arsinh (1 / (2 * u₀.im)) := by
        have : 0 < 1 / (2 * u₀.im) := div_pos one_pos (mul_pos two_pos u₀.im_pos)
        linarith [Real.arsinh_pos_iff.mpr this]
      linarith
  have hzI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
  have hx_mem : ∀ n : ℕ, Complex.arg (f^[n] Complex.I) ∈ Icc (0 : ℝ) Real.pi := fun n ↦
    ⟨Complex.arg_nonneg_iff.mpr (h0.1.2.iterate n hzI).le, Complex.arg_le_pi _⟩
  have hx_step : Tendsto (fun n ↦
      |Complex.arg (f^[n + 1] Complex.I) - Complex.arg (f^[n] Complex.I)|) atTop (𝓝 0) := by
    refine tendsto_abs_arg_sub_zero_of_tendsto_uhpHyperbolicDist
      (fun n ↦ h0.1.2.iterate (n + 1) hzI) (fun n ↦ h0.1.2.iterate n hzI) ?_
    simpa [h0.2 Complex.I hzI] using tendsto_uhpHyperbolicStepSeq h0.1 hzI
  obtain ⟨a, b, ha0, hab, hbpi, hSI⟩ := exists_Icc_eq_subseqLimits_of_vanishing_step hx_mem hx_step
  refine ⟨a, b, ha0, hab, hbpi, fun z hz ↦ ?_⟩
  have hpair_dist : Tendsto (fun n ↦
      uhpHyperbolicDist (f^[n] z) (f^[n] Complex.I)) atTop (𝓝 0) := by
    have hdp_lim :=
      Complex.hyperbolicDist_iterate_tendsto_zero_of_doublyParabolic hg_diff hg_maps hdp
      (cayleyFromUHP_mapsTo h1 hz) (cayleyFromUHP_mapsTo h1 hzI)
    have heq : (fun n ↦ uhpHyperbolicDist (f^[n] z) (f^[n] Complex.I)) =
        fun n ↦ 2 * TauCeti.hyperbolicDist (g^[n] (cayleyFromUHP 1 z))
          (g^[n] (cayleyFromUHP 1 Complex.I)) := by
      ext n
      have hfnz : f^[n] z = cayleyToUHP 1 (g^[n] (cayleyFromUHP 1 z)) := by
        have hit_f : ∀ m : ℕ, f^[m] z =
            (fun u ↦ cayleyToUHP 1 (g (cayleyFromUHP 1 u)))^[m] z := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
              dsimp only [g]
              rw [cayleyToUHP_cayleyFromUHP h1 (hpar.1.2.iterate m hz)]
              exact (cayleyToUHP_cayleyFromUHP h1 (hpar.1.2 (hpar.1.2.iterate m hz))).symm
        rw [hit_f n, iterate_cayleyConj h1 hg_maps n hz]
      have hfnI : f^[n] Complex.I = cayleyToUHP 1 (g^[n] (cayleyFromUHP 1 Complex.I)) := by
        have hit_f : ∀ m : ℕ, f^[m] Complex.I =
            (fun u ↦ cayleyToUHP 1 (g (cayleyFromUHP 1 u)))^[m] Complex.I := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
              dsimp only [g]
              rw [cayleyToUHP_cayleyFromUHP h1 (hpar.1.2.iterate m hzI)]
              exact (cayleyToUHP_cayleyFromUHP h1 (hpar.1.2 (hpar.1.2.iterate m hzI))).symm
        rw [hit_f n, iterate_cayleyConj h1 hg_maps n hzI]
      rw [uhpHyperbolicDist_of_mem (h0.1.2.iterate n hz) (h0.1.2.iterate n hzI),
        Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
      congr 2
      · dsimp only [UpperHalfPlane.coe_mk]
        rw [hfnz]
        simpa [cayleyFromUHP] using cayleyFromUHP_cayleyToUHP h1
          (hg_maps.iterate n (cayleyFromUHP_mapsTo h1 hz))
      · dsimp only [UpperHalfPlane.coe_mk]
        rw [hfnI]
        simpa [cayleyFromUHP] using cayleyFromUHP_cayleyToUHP h1
          (hg_maps.iterate n (cayleyFromUHP_mapsTo h1 hzI))
    rw [heq]
    simpa using hdp_lim.const_mul 2
  have harg_diff := tendsto_abs_arg_sub_zero_of_tendsto_uhpHyperbolicDist
    (fun n ↦ h0.1.2.iterate n hz) (fun n ↦ h0.1.2.iterate n hzI) hpair_dist
  have hsame : slopeSet f z = slopeSet f Complex.I := by
    ext s
    simp only [mem_slopeSet_iff, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨φ, hφ, hlim⟩
      refine ⟨φ, hφ, ?_⟩
      have hsub : Tendsto (fun k ↦
          Complex.arg (f^[φ k] Complex.I) - Complex.arg (f^[φ k] z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hc := harg_diff.comp hφ.tendsto_atTop
        simpa [Function.comp_def, Real.norm_eq_abs, abs_sub_comm] using hc
      simpa using hlim.add hsub
    · rintro ⟨φ, hφ, hlim⟩
      refine ⟨φ, hφ, ?_⟩
      have hsub : Tendsto (fun k ↦
          Complex.arg (f^[φ k] z) - Complex.arg (f^[φ k] Complex.I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hc := harg_diff.comp hφ.tendsto_atTop
        simpa [Function.comp_def, Real.norm_eq_abs] using hc
      simpa using hlim.add hsub
  rw [hsame, slopeSet_def]
  exact hSI

end Papers.arxiv_2411_11975
