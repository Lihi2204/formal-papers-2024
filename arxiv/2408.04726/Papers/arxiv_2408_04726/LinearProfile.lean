module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Menon, Celia Anteneodo, "Random search
   with resetting in heterogeneous environments", arXiv:2408.04726 (v1),
   https://arxiv.org/abs/2408.04726v1, DOI: https://doi.org/10.1103/PhysRevE.110.054111. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04726.Defs
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2408_04726.Uniqueness

/-!
# Exact Mean First-Passage Time for Linear Diffusivity Profiles

Exact analytical solution of the backward Fokker-Planck mean first-passage time (MFPT) boundary
value problem on `[0, L]` with absorbing target at `x = 0` and reflecting boundary at `x = L` for
`D(x) = D₀ + α * (x - L / 2)` under arbitrary noise prescription `A ≥ 0`, together with the
Stratonovich reduction (`A = 1`), the homogeneous limit (`α → 0`), and the right-boundary duality
`(α, A) ↔ (-α, 2 - A)`.

## Main declarations

- `Papers.arxiv_2408_04726.travelTime_linearDiffusivity`: closed-form travel-time coordinate
  `y(x) = (2 / α) * (√D(x) - √D(0))`.
- `Papers.arxiv_2408_04726.besselAuxU_pos`, `Papers.arxiv_2408_04726.besselAuxU_self`:
  positivity and diagonal Lommel reduction `U_A(z, z) = 1 / z`.
- `Papers.arxiv_2408_04726.linearBesselArg`, `Papers.arxiv_2408_04726.linearBesselArg_def`,
  `Papers.arxiv_2408_04726.linearReflectingMFPT`,
  `Papers.arxiv_2408_04726.linearReflectingMFPT_def`: positive Bessel argument and closed-form
  reflecting MFPT.
- `Papers.arxiv_2408_04726.isReflectingMFPT_linearReflectingMFPT`,
  `Papers.arxiv_2408_04726.linearReflectingMFPT_one`,
  `Papers.arxiv_2408_04726.tendsto_linearReflectingMFPT_zero`,
  `Papers.arxiv_2408_04726.linearReflectingMFPT_right_symm`: BVP verification, Stratonovich
  reduction, homogeneous limit, and right-boundary reflection duality.

## Source correspondence

- `MAIN.tex` (`arXiv:2408.04726v1`):
  Section `sec:linear`, Eq. (`eq:linearD`)-(`eq:homo_reflect`), lines 164-212 & line 270;
  Appendix `app:mfpt-linear`, Eq. (`eq:tau_trans`)-(`eq:T0prelim`), lines 657-711.
-/

namespace Papers.arxiv_2408_04726

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

public section

/-! ### Travel-Time Coordinate and Bessel Auxiliary Function `U_A` -/

/-- Derivative of the linear diffusivity profile `D(x) = D₀ + α * (x - L / 2)`. -/
theorem hasDerivAt_linearDiffusivity (D₀ α L x : ℝ) :
    HasDerivAt (linearDiffusivity D₀ α L) α x := by
  have h := (((hasDerivAt_id x).sub_const (L / 2)).const_mul α).const_add D₀
  rw [show (fun x ↦ D₀ + α * (id x - L / 2)) = linearDiffusivity D₀ α L from
    funext fun u ↦ (linearDiffusivity_def D₀ α L u).symm] at h
  exact h.congr_deriv (mul_one α)

/-- Closed-form Lamperti travel-time coordinate `y(x) = (2 / α) * (√D(x) - √D(0))` for the
linear diffusivity profile `D(x) = D₀ + α * (x - L / 2)` on `[0, L]` when `α ≠ 0`. -/
theorem travelTime_linearDiffusivity {D₀ α L x : ℝ} (hL : 0 < L)
    (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0) (hx : x ∈ Icc 0 L) :
    travelTime (linearDiffusivity D₀ α L) x =
      (2 / α) * (Real.sqrt (linearDiffusivity D₀ α L x) -
        Real.sqrt (linearDiffusivity D₀ α L 0)) := by
  have hpos_u : ∀ u ∈ uIcc (0 : ℝ) x, 0 < linearDiffusivity D₀ α L u := fun u hu ↦ by
    rw [uIcc_of_le hx.1] at hu; exact linearDiffusivity_pos hL hα ⟨hu.1, hu.2.trans hx.2⟩
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) x, HasDerivAt (fun v ↦ (2 / α) *
      Real.sqrt (linearDiffusivity D₀ α L v)) ((linearDiffusivity D₀ α L u) ^ (-(1 / 2 : ℝ))) u :=
    fun u hu ↦ (((hasDerivAt_linearDiffusivity D₀ α L u).sqrt (hpos_u u hu).ne').const_mul
      (2 / α)).congr_deriv (by
        rw [Real.sqrt_eq_rpow, rpow_neg (hpos_u u hu).le, div_eq_mul_inv]
        field_simp [hα_ne, (rpow_pos_of_pos (hpos_u u hu) (1 / 2)).ne'])
  have hint : IntervalIntegrable (fun u ↦ (linearDiffusivity D₀ α L u) ^ (-(1 / 2 : ℝ)))
      volume 0 x :=
    ContinuousOn.intervalIntegrable fun u hu ↦ ((differentiable_linearDiffusivity D₀ α L
      ).continuous.continuousOn u hu).rpow_const (Or.inl (hpos_u u hu).ne')
  rw [travelTime_def, integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Positivity `0 < besselAuxU A v w` for `0 ≤ A` and `0 < v, w`. -/
theorem besselAuxU_pos {A v w : ℝ} (hA : 0 ≤ A) (hv : 0 < v) (hw : 0 < w) :
    0 < besselAuxU A v w := by
  rw [besselAuxU_def]
  have hK1 := Real.besselK_pos (A / 2) hv
  have hI1 := Real.besselI_pos (by linarith : -1 < A / 2) hv
  have hK2 := Real.besselK_pos ((A - 2) / 2) hw
  have hI2 : 0 < Real.besselI ((A - 2) / 2) w := by
    rcases eq_or_lt_of_le hA with rfl | hA_pos
    · rw [show ((0 - 2) / 2 : ℝ) = -((1 : ℤ) : ℝ) by norm_num, Real.besselI_neg_int]
      exact Real.besselI_pos (by norm_num) hw
    · exact Real.besselI_pos (by linarith) hw
  positivity

/-- Diagonal Lommel identity `besselAuxU A z z = 1 / z` for `0 < z`. -/
theorem besselAuxU_self (A : ℝ) {z : ℝ} (hz : 0 < z) : besselAuxU A z z = 1 / z := by
  rw [besselAuxU_def, mul_comm (Real.besselK (A / 2) z)]
  have h := Real.besselI_mul_besselK_add_one_add ((A - 2) / 2) hz
  rwa [show (A - 2) / 2 + 1 = A / 2 by ring] at h

/-- Positive Bessel argument `ζ(x) = (2 * √r / |α|) * √D(x)` for the linear diffusivity profile. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearBesselArg (D₀ α r L x : ℝ) : ℝ :=
  (2 * Real.sqrt r / |α|) * Real.sqrt (linearDiffusivity D₀ α L x)

/-- Unfolding lemma for `linearBesselArg`. -/
theorem linearBesselArg_def (D₀ α r L x : ℝ) :
    linearBesselArg D₀ α r L x =
      (2 * Real.sqrt r / |α|) * Real.sqrt (linearDiffusivity D₀ α L x) := rfl

/-- Nonnegativity of `linearBesselArg` for all parameters. -/
theorem linearBesselArg_nonneg (D₀ α r L x : ℝ) : 0 ≤ linearBesselArg D₀ α r L x := by
  rw [linearBesselArg_def]; positivity

/-- Positivity of `linearBesselArg` whenever `0 < r`, `α ≠ 0`, and `0 < linearDiffusivity D₀ α L x`.
-/
theorem linearBesselArg_pos {D₀ α r L x : ℝ} (hr : 0 < r) (hα_ne : α ≠ 0)
    (hD : 0 < linearDiffusivity D₀ α L x) : 0 < linearBesselArg D₀ α r L x := by
  rw [linearBesselArg_def]
  exact mul_pos (div_pos (by positivity) (abs_pos.mpr hα_ne)) (Real.sqrt_pos.mpr hD)

/-- Derivative of `linearBesselArg` at any point where `0 < linearDiffusivity D₀ α L x`. -/
theorem hasDerivAt_linearBesselArg {D₀ α r L x : ℝ} (hα_ne : α ≠ 0)
    (hD : 0 < linearDiffusivity D₀ α L x) :
    HasDerivAt (linearBesselArg D₀ α r L)
      ((α / |α|) * Real.sqrt r * (linearDiffusivity D₀ α L x) ^ (-(1 / 2 : ℝ))) x := by
  rw [show linearBesselArg D₀ α r L =
    fun u ↦ (2 * Real.sqrt r / |α|) * Real.sqrt (linearDiffusivity D₀ α L u) from
    funext (linearBesselArg_def D₀ α r L)]
  refine (((hasDerivAt_linearDiffusivity D₀ α L x).sqrt hD.ne').const_mul
    (2 * Real.sqrt r / |α|)).congr_deriv ?_
  rw [Real.sqrt_eq_rpow (linearDiffusivity D₀ α L x), rpow_neg hD.le, div_eq_mul_inv]
  field_simp [abs_ne_zero.mpr hα_ne, (rpow_pos_of_pos hD (1 / 2)).ne']

/-- Exact closed-form MFPT for the linear diffusivity profile `D(x) = D₀ + α * (x - L / 2)` on
`[0, L]` with absorbing target at `0` and reflecting boundary at `L`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearReflectingMFPT (D₀ α A r L x_r x₀ : ℝ) : ℝ :=
  ((linearBesselArg D₀ α r L 0 / linearBesselArg D₀ α r L x_r) ^ (A / 2) *
      besselAuxU A (linearBesselArg D₀ α r L 0) (linearBesselArg D₀ α r L L) -
    (linearBesselArg D₀ α r L x₀ / linearBesselArg D₀ α r L x_r) ^ (A / 2) *
      besselAuxU A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L L)) /
    (r * besselAuxU A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L L))

/-- Unfolding lemma for `linearReflectingMFPT`. -/
theorem linearReflectingMFPT_def (D₀ α A r L x_r x₀ : ℝ) :
    linearReflectingMFPT D₀ α A r L x_r x₀ =
      ((linearBesselArg D₀ α r L 0 / linearBesselArg D₀ α r L x_r) ^ (A / 2) *
          besselAuxU A (linearBesselArg D₀ α r L 0) (linearBesselArg D₀ α r L L) -
        (linearBesselArg D₀ α r L x₀ / linearBesselArg D₀ α r L x_r) ^ (A / 2) *
          besselAuxU A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L L)) /
        (r * besselAuxU A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L L)) := rfl

/-! ### Bessel ODE and Spatial Operator Composition on Linear Diffusivity -/

/-- Derivative of `z^(A/2) * K_{A/2}(z)` for `z > 0`: equals `-z^(A/2) * K_{(A-2)/2}(z)`. -/
theorem hasDerivAt_rpow_mul_besselK (A : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ t ^ (A / 2) * Real.besselK (A / 2) t)
      (-(z ^ (A / 2) * Real.besselK ((A - 2) / 2) z)) z := by
  have hrec := Real.besselK_add_one_sub_besselK_sub_one (A / 2) hz
  rw [show A / 2 - 1 = (A - 2) / 2 by ring] at hrec
  refine (((hasDerivAt_id z).rpow_const (p := A / 2) (Or.inl hz.ne')).mul
    (Real.hasDerivAt_besselK (A / 2) hz)).congr_deriv ?_
  dsimp only [id]
  rw [rpow_sub_one hz.ne', show A / 2 - 1 = (A - 2) / 2 by ring,
    show Real.besselK (A / 2 + 1) z = Real.besselK ((A - 2) / 2) z +
      (2 * (A / 2) / z) * Real.besselK (A / 2) z by linarith]
  field_simp [hz.ne']; ring

/-- Second-derivative identity for `z^(A/2) * K_{A/2}(z)` on `(0, ∞)`. -/
theorem hasDerivAt_rpow_mul_besselK_deriv (A : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ -(t ^ (A / 2) * Real.besselK ((A - 2) / 2) t))
      (z ^ (A / 2) * Real.besselK (A / 2) z +
        ((1 - A) / z) * (z ^ (A / 2) * Real.besselK ((A - 2) / 2) z)) z := by
  have hrec := Real.besselK_add_one_sub_besselK_sub_one ((A - 2) / 2) hz
  rw [show (A - 2) / 2 + 1 = A / 2 by ring] at hrec
  refine (((hasDerivAt_id z).rpow_const (p := A / 2) (Or.inl hz.ne')).mul
    (Real.hasDerivAt_besselK ((A - 2) / 2) hz)).neg.congr_deriv ?_
  dsimp only [id]
  rw [rpow_sub_one hz.ne', show (A - 2) / 2 + 1 = A / 2 by ring,
    show Real.besselK ((A - 2) / 2 - 1) z = Real.besselK (A / 2) z -
      (2 * ((A - 2) / 2) / z) * Real.besselK ((A - 2) / 2) z by linarith]
  field_simp [hz.ne']; ring

/-- Derivative of `z^(A/2) * I_{A/2}(z)` for `z > 0`: equals `z^(A/2) * I_{(A-2)/2}(z)`. -/
theorem hasDerivAt_rpow_mul_besselI (A : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ t ^ (A / 2) * Real.besselI (A / 2) t)
      (z ^ (A / 2) * Real.besselI ((A - 2) / 2) z) z := by
  have hrec := Real.two_mul_self_mul_besselI (A / 2) z
  rw [show A / 2 - 1 = (A - 2) / 2 by ring] at hrec
  refine (((hasDerivAt_id z).rpow_const (p := A / 2) (Or.inl hz.ne')).mul
    (Real.hasDerivAt_besselI_div (A / 2) hz.ne')).congr_deriv ?_
  dsimp only [id]
  rw [rpow_sub_one hz.ne', show A / 2 - 1 = (A - 2) / 2 by ring,
    show Real.besselI (A / 2 + 1) z = Real.besselI ((A - 2) / 2) z -
      (2 * (A / 2) / z) * Real.besselI (A / 2) z by
        rw [div_mul_eq_mul_div, hrec, mul_div_cancel_left₀ _ hz.ne', sub_sub_cancel]]
  field_simp [hz.ne']; ring

/-- Second-derivative identity for `z^(A/2) * I_{A/2}(z)` on `(0, ∞)`. -/
theorem hasDerivAt_rpow_mul_besselI_deriv (A : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ t ^ (A / 2) * Real.besselI ((A - 2) / 2) t)
      (z ^ (A / 2) * Real.besselI (A / 2) z -
        ((1 - A) / z) * (z ^ (A / 2) * Real.besselI ((A - 2) / 2) z)) z := by
  have hrec := Real.two_mul_self_mul_besselI ((A - 2) / 2) z
  rw [show (A - 2) / 2 + 1 = A / 2 by ring] at hrec
  refine (((hasDerivAt_id z).rpow_const (p := A / 2) (Or.inl hz.ne')).mul
    (Real.hasDerivAt_besselI_div ((A - 2) / 2) hz.ne')).congr_deriv ?_
  dsimp only [id]
  rw [rpow_sub_one hz.ne', show (A - 2) / 2 + 1 = A / 2 by ring,
    show Real.besselI ((A - 2) / 2 - 1) z = Real.besselI (A / 2) z +
      (2 * ((A - 2) / 2) / z) * Real.besselI ((A - 2) / 2) z by
        rw [div_mul_eq_mul_div, hrec, mul_div_cancel_left₀ _ hz.ne']; ring]
  field_simp [hz.ne']; ring

/-- Linearity of `mfptSpatialOp D A` on `C^2` functions `u ↦ C₁ - C₂ * φ u`. -/
theorem mfptSpatialOp_const_sub_const_mul {D φ : ℝ → ℝ} {A C₁ C₂ x : ℝ}
    (hφ_ev : ∀ᶠ u in nhds x, DifferentiableAt ℝ φ u)
    (hF_diff : DifferentiableAt ℝ (fun u ↦ D u ^ (1 - A / 2) * deriv φ u) x) :
    mfptSpatialOp D A (fun u ↦ C₁ - C₂ * φ u) x = -C₂ * mfptSpatialOp D A φ x := by
  rw [mfptSpatialOp_def, mfptSpatialOp_def]
  have h1 : (fun u ↦ D u ^ (1 - A / 2) * deriv (fun t ↦ C₁ - C₂ * φ t) u) =ᶠ[nhds x]
      fun u ↦ (-C₂) * (D u ^ (1 - A / 2) * deriv φ u) := by
    filter_upwards [hφ_ev] with u hu
    rw [((hu.hasDerivAt.const_mul C₂).const_sub C₁).deriv]; ring
  rw [h1.deriv_eq, (hF_diff.hasDerivAt.const_mul (-C₂)).deriv]; ring

/-- Composition of `mfptSpatialOp (linearDiffusivity D₀ α L) A` with `g ∘ linearBesselArg D₀ α r L`
for any `C^2` solution `g` of `g''(z) + ((1 - A) / z) * g'(z) = g(z)` on `(0, ∞)`. -/
theorem mfptSpatialOp_comp_linearBesselArg {D₀ α A r L x : ℝ} {g g' g'' : ℝ → ℝ}
    (hr : 0 < r) (hα_ne : α ≠ 0) (hD : 0 < linearDiffusivity D₀ α L x)
    (hg' : ∀ z : ℝ, 0 < z → HasDerivAt g (g' z) z)
    (hg'' : ∀ z : ℝ, 0 < z → HasDerivAt g' (g'' z) z)
    (hode : ∀ z : ℝ, 0 < z → g'' z + ((1 - A) / z) * g' z = g z) :
    mfptSpatialOp (linearDiffusivity D₀ α L) A (fun u ↦ g (linearBesselArg D₀ α r L u)) x =
      r * g (linearBesselArg D₀ α r L x) := by
  let D := linearDiffusivity D₀ α L; let ζ := linearBesselArg D₀ α r L
  have hD_nhds : ∀ᶠ u in nhds x, 0 < D u :=
    (differentiable_linearDiffusivity D₀ α L).continuous.continuousAt.eventually (lt_mem_nhds hD)
  have h_ev : (fun u ↦ D u ^ (1 - A / 2) * deriv (fun t ↦ g (ζ t)) u) =ᶠ[nhds x]
      (fun u ↦ D u ^ ((1 - A) / 2) * ((α / |α|) * Real.sqrt r * g' (ζ u))) := by
    filter_upwards [hD_nhds] with u hDu
    have hcomp : HasDerivAt (fun t ↦ g (ζ t))
        (g' (ζ u) * ((α / |α|) * Real.sqrt r * D u ^ (-(1 / 2 : ℝ)))) u :=
      HasDerivAt.comp u (hg' (ζ u) (linearBesselArg_pos hr hα_ne hDu))
        (hasDerivAt_linearBesselArg hα_ne hDu)
    rw [hcomp.deriv,
      show D u ^ (1 - A / 2) * (g' (ζ u) * ((α / |α|) * Real.sqrt r * D u ^ (-(1 / 2 : ℝ)))) =
        (D u ^ (-(1 / 2 : ℝ)) * D u ^ (1 - A / 2)) * ((α / |α|) * Real.sqrt r * g' (ζ u)) by ring,
      ← rpow_add hDu, show -(1 / 2 : ℝ) + (1 - A / 2) = (1 - A) / 2 by ring]
  have hp1 : HasDerivAt (fun u ↦ D u ^ ((1 - A) / 2))
      (((1 - A) / 2) * D x ^ ((1 - A) / 2 - 1) * α) x := by
    convert (hasDerivAt_linearDiffusivity D₀ α L x).rpow_const (Or.inl hD.ne') using 1; ring
  have hp2 : HasDerivAt (fun u ↦ (α / |α|) * Real.sqrt r * g' (ζ u))
      ((α / |α|) * Real.sqrt r *
        (g'' (ζ x) * ((α / |α|) * Real.sqrt r * D x ^ (-(1 / 2 : ℝ))))) x :=
    (HasDerivAt.comp x (hg'' (ζ x) (linearBesselArg_pos hr hα_ne hD))
      (hasDerivAt_linearBesselArg hα_ne hD)).const_mul _
  rw [mfptSpatialOp_def, h_ev.deriv_eq]
  change D x ^ (A / 2) * deriv ((fun u ↦ D u ^ ((1 - A) / 2)) *
    fun u ↦ (α / |α|) * Real.sqrt r * g' (ζ u)) x = r * g (ζ x)
  rw [(hp1.mul hp2).deriv]
  have hs_sq : (α / |α|) ^ 2 = 1 := by rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hα_ne)]
  have hpow1 : D x ^ (A / 2) * (D x ^ ((1 - A) / 2) * D x ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [← mul_assoc, ← rpow_add hD, ← rpow_add hD,
      show A / 2 + (1 - A) / 2 + -(1 / 2 : ℝ) = 0 by ring, rpow_zero]
  have hpow2 : D x ^ (A / 2) * D x ^ ((1 - A) / 2 - 1) * α =
      (α / |α|) * (2 * Real.sqrt r / ζ x) := by
    rw [← rpow_add hD, show A / 2 + ((1 - A) / 2 - 1) = -(1 / 2 : ℝ) by ring,
      rpow_neg hD.le, ← Real.sqrt_eq_rpow]
    dsimp only [ζ, D]; rw [linearBesselArg_def]
    conv_lhs => rw [show α = (α / |α|) * |α| by field_simp [abs_ne_zero.mpr hα_ne]]
    field_simp [abs_ne_zero.mpr hα_ne, (Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hD).ne']
  have hζx := linearBesselArg_pos hr hα_ne hD
  calc D x ^ (A / 2) * (((1 - A) / 2) * D x ^ ((1 - A) / 2 - 1) * α *
          ((α / |α|) * Real.sqrt r * g' (ζ x)) + D x ^ ((1 - A) / 2) * ((α / |α|) * Real.sqrt r *
            (g'' (ζ x) * ((α / |α|) * Real.sqrt r * D x ^ (-(1 / 2 : ℝ))))))
      = ((1 - A) / 2) * (D x ^ (A / 2) * D x ^ ((1 - A) / 2 - 1) * α) *
          ((α / |α|) * Real.sqrt r * g' (ζ x)) + (D x ^ (A / 2) * (D x ^ ((1 - A) / 2) *
            D x ^ (-(1 / 2 : ℝ)))) * ((α / |α|) ^ 2 * Real.sqrt r ^ 2) * g'' (ζ x) := by ring
    _ = ((α / |α|) ^ 2 * Real.sqrt r ^ 2) * (g'' (ζ x) + ((1 - A) / ζ x) * g' (ζ x)) := by
        rw [hpow1, hpow2]; field_simp [hζx.ne']; ring
    _ = r * g (ζ x) := by rw [hs_sq, Real.sq_sqrt hr.le, one_mul, hode (ζ x) hζx]

/-- General linear-profile BVP ansatz verification: if `T(x) = C₁ - C₂ * g(ζ(x))` with `g` solving
`g''(z) + ((1 - A) / z) * g'(z) = g(z)` on `(0, ∞)` and `1 + r * T x_r = r * C₁`, then `T` is
twice differentiable on `[0, L]` and satisfies the interior MFPT differential equation. -/
theorem mfpt_bessel_ansatz_spec {D₀ α A r L x_r C₁ C₂ : ℝ} {g g' g'' : ℝ → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0)
    (hg' : ∀ z : ℝ, 0 < z → HasDerivAt g (g' z) z)
    (hg'' : ∀ z : ℝ, 0 < z → HasDerivAt g' (g'' z) z)
    (hode : ∀ z : ℝ, 0 < z → g'' z + ((1 - A) / z) * g' z = g z)
    (T : ℝ → ℝ) (hT_eq : ∀ x, T x = C₁ - C₂ * g (linearBesselArg D₀ α r L x))
    (hTxr : 1 + r * T x_r = r * C₁) :
    DifferentiableOn ℝ T (Icc 0 L) ∧ DifferentiableOn ℝ (deriv T) (Icc 0 L) ∧
    (∀ x ∈ Icc 0 L, mfptSpatialOp (linearDiffusivity D₀ α L) A T x + r * T x_r - r * T x = -1) ∧
    (∀ x ∈ Icc 0 L, HasDerivAt T (-C₂ * (g' (linearBesselArg D₀ α r L x) *
      ((α / |α|) * Real.sqrt r * (linearDiffusivity D₀ α L x) ^ (-(1 / 2 : ℝ))))) x) := by
  let D := linearDiffusivity D₀ α L; let ζ := linearBesselArg D₀ α r L
  let T' : ℝ → ℝ := fun u ↦ -C₂ * (g' (ζ u) * ((α / |α|) * Real.sqrt r * D u ^ (-(1 / 2 : ℝ))))
  have hT_fun : T = fun u ↦ C₁ - C₂ * g (ζ u) := funext hT_eq
  have hT_deriv : ∀ u, 0 < D u → HasDerivAt T (T' u) u := fun u hDu ↦ by
    rw [hT_fun]
    exact (((HasDerivAt.comp u (hg' (ζ u) (linearBesselArg_pos hr hα_ne hDu))
      (hasDerivAt_linearBesselArg hα_ne hDu)).const_mul C₂).const_sub C₁).congr_deriv (by
        dsimp only [T']; ring)
  have hD_nhds : ∀ x ∈ Icc 0 L, ∀ᶠ u in nhds x, 0 < D u := fun x hx ↦
    (differentiable_linearDiffusivity D₀ α L).continuous.continuousAt.eventually
      (lt_mem_nhds (linearDiffusivity_pos hL hα hx))
  refine ⟨fun x hx ↦ (hT_deriv x (linearDiffusivity_pos hL hα hx)).differentiableAt
      |>.differentiableWithinAt, ?_, ?_, fun x hx ↦ hT_deriv x (linearDiffusivity_pos hL hα hx)⟩
  · intro x hx; have hDx := linearDiffusivity_pos hL hα hx
    have h_ev : deriv T =ᶠ[nhds x] T' := by
      filter_upwards [hD_nhds x hx] with u hDu; exact (hT_deriv u hDu).deriv
    exact (h_ev.differentiableAt_iff.mpr
      ((((hg'' (ζ x) (linearBesselArg_pos hr hα_ne hDx)).differentiableAt.comp x
        (hasDerivAt_linearBesselArg hα_ne hDx).differentiableAt).mul
        (((differentiable_linearDiffusivity D₀ α L x).rpow_const (Or.inl hDx.ne')).const_mul
          _)).const_mul (-C₂))).differentiableWithinAt
  · intro x hx; have hDx := linearDiffusivity_pos hL hα hx
    have hφ_ev : ∀ᶠ u in nhds x, DifferentiableAt ℝ (fun t ↦ g (ζ t)) u := by
      filter_upwards [hD_nhds x hx] with u hDu
      exact (hg' (ζ u) (linearBesselArg_pos hr hα_ne hDu)).differentiableAt.comp u
        (hasDerivAt_linearBesselArg hα_ne hDu).differentiableAt
    have hF_diff :
        DifferentiableAt ℝ (fun u ↦ D u ^ (1 - A / 2) * deriv (fun t ↦ g (ζ t)) u) x := by
      have h_ev2 : (fun u ↦ D u ^ (1 - A / 2) * deriv (fun t ↦ g (ζ t)) u) =ᶠ[nhds x]
          fun u ↦ D u ^ ((1 - A) / 2) * ((α / |α|) * Real.sqrt r * g' (ζ u)) := by
        filter_upwards [hD_nhds x hx] with u hDu
        have hcomp : HasDerivAt (fun t ↦ g (ζ t))
            (g' (ζ u) * ((α / |α|) * Real.sqrt r * D u ^ (-(1 / 2 : ℝ)))) u :=
          HasDerivAt.comp u (hg' (ζ u) (linearBesselArg_pos hr hα_ne hDu))
            (hasDerivAt_linearBesselArg hα_ne hDu)
        rw [hcomp.deriv,
          show D u ^ (1 - A / 2) * (g' (ζ u) * ((α / |α|) * Real.sqrt r * D u ^ (-(1 / 2 : ℝ)))) =
            (D u ^ (-(1 / 2 : ℝ)) * D u ^ (1 - A / 2)) * ((α / |α|) * Real.sqrt r * g' (ζ u)) by
            ring, ← rpow_add hDu, show -(1 / 2 : ℝ) + (1 - A / 2) = (1 - A) / 2 by ring]
      exact h_ev2.differentiableAt_iff.mpr
        (((differentiable_linearDiffusivity D₀ α L x).rpow_const (Or.inl hDx.ne')).mul
          (((hg'' (ζ x) (linearBesselArg_pos hr hα_ne hDx)).differentiableAt.comp x
            (hasDerivAt_linearBesselArg hα_ne hDx).differentiableAt).const_mul _))
    have hop : mfptSpatialOp D A T x = -C₂ * (r * g (ζ x)) := by
      rw [hT_fun, mfptSpatialOp_const_sub_const_mul hφ_ev hF_diff,
        mfptSpatialOp_comp_linearBesselArg hr hα_ne hDx hg' hg'' hode]
    have hTx : T x = C₁ - C₂ * g (ζ x) := hT_eq x
    dsimp only [D] at hop; rw [hop, hTx]; linarith [hTxr]

/-- Verification that `linearReflectingMFPT D₀ α A r L x_r` solves `IsReflectingMFPT` on `[0, L]`
for `0 < L`, `0 < r`, `|α| < 2 * D₀ / L`, `α ≠ 0`, `0 ≤ A`, and `x_r ∈ [0, L]`. -/
theorem isReflectingMFPT_linearReflectingMFPT {D₀ α A r L x_r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0) (hA : 0 ≤ A) (hx_r : x_r ∈ Icc 0 L) :
    IsReflectingMFPT (linearDiffusivity D₀ α L) A r L x_r
      (linearReflectingMFPT D₀ α A r L x_r) := by
  let ζ := linearBesselArg D₀ α r L; let zr := ζ x_r; let zL := ζ L
  have hzr := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα hx_r)
  have hzL := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα (right_mem_Icc.mpr hL.le))
  have hU_pos := besselAuxU_pos hA hzr hzL
  let cK := Real.besselI ((A - 2) / 2) zL; let cI := Real.besselK ((A - 2) / 2) zL
  let g : ℝ → ℝ := fun z ↦
    cK * (z ^ (A / 2) * Real.besselK (A / 2) z) + cI * (z ^ (A / 2) * Real.besselI (A / 2) z)
  let g' : ℝ → ℝ := fun z ↦ cK * (-(z ^ (A / 2) * Real.besselK ((A - 2) / 2) z)) +
    cI * (z ^ (A / 2) * Real.besselI ((A - 2) / 2) z)
  let g'' : ℝ → ℝ := fun z ↦
    cK * (z ^ (A / 2) * Real.besselK (A / 2) z +
      ((1 - A) / z) * (z ^ (A / 2) * Real.besselK ((A - 2) / 2) z)) +
    cI * (z ^ (A / 2) * Real.besselI (A / 2) z -
      ((1 - A) / z) * (z ^ (A / 2) * Real.besselI ((A - 2) / 2) z))
  let C₁ := ((ζ 0 / zr) ^ (A / 2) * besselAuxU A (ζ 0) zL) / (r * besselAuxU A zr zL)
  let C₂ := 1 / (r * zr ^ (A / 2) * besselAuxU A zr zL)
  have hspec := mfpt_bessel_ansatz_spec (D₀ := D₀) (α := α) (A := A) (r := r) (L := L)
    (x_r := x_r) (C₁ := C₁) (C₂ := C₂) (g := g) (g' := g') (g'' := g'')
    hL hr hα hα_ne
    (fun z hz ↦ ((hasDerivAt_rpow_mul_besselK A hz).const_mul cK).add
      ((hasDerivAt_rpow_mul_besselI A hz).const_mul cI))
    (fun z hz ↦ ((hasDerivAt_rpow_mul_besselK_deriv A hz).const_mul cK).add
      ((hasDerivAt_rpow_mul_besselI_deriv A hz).const_mul cI))
    (fun z _ ↦ by dsimp only [g, g', g'']; ring)
    (linearReflectingMFPT D₀ α A r L x_r)
    (fun x ↦ by
      rw [linearReflectingMFPT_def]; dsimp only [C₁, C₂, g, cK, cI, zr, zL, ζ]
      rw [sub_div, div_rpow (linearBesselArg_nonneg D₀ α r L x) hzr.le,
        besselAuxU_def A (linearBesselArg D₀ α r L x) (linearBesselArg D₀ α r L L)]
      congr 1; simp only [div_eq_mul_inv, mul_inv]; ring)
    (by
      rw [linearReflectingMFPT_def]; dsimp only [C₁, zr, zL, ζ]
      rw [div_self hzr.ne', one_rpow, one_mul, sub_div, mul_sub]
      have h1 : r * (besselAuxU A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L L) /
          (r * besselAuxU A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L L))) = 1 := by
        field_simp [hr.ne', hU_pos.ne']
      rw [h1]; ring)
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, by rw [linearReflectingMFPT_def]; simp, ?_⟩
  rw [(hspec.2.2.2 L (right_mem_Icc.mpr hL.le)).deriv]
  dsimp only [g', cK, cI, zL, ζ]; ring

/-- Uniqueness characterization for the linear diffusivity reflecting MFPT: every solution `T` of
`IsReflectingMFPT (linearDiffusivity D₀ α L) A r L x_r T` equals `linearReflectingMFPT` on
`[0, L]` under standard Lean axioms. -/
theorem eq_linearReflectingMFPT_of_isReflectingMFPT {D₀ α A r L x_r : ℝ} {T : ℝ → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0) (hA : 0 ≤ A)
    (hx_r : x_r ∈ Icc 0 L) (hT : IsReflectingMFPT (linearDiffusivity D₀ α L) A r L x_r T) :
    ∀ x ∈ Icc 0 L, T x = linearReflectingMFPT D₀ α A r L x_r x :=
  eq_of_isReflectingMFPT hL hr hx_r
    ((differentiable_linearDiffusivity D₀ α L).differentiableOn)
    (fun _ hx ↦ linearDiffusivity_pos hL hα hx) hT
    (isReflectingMFPT_linearReflectingMFPT hL hr hα hα_ne hA hx_r)

/-! ### Stratonovich (`A = 1`), Homogeneous Limit (`α → 0`), and Reflection Duality -/

private lemma besselAuxU_one {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    besselAuxU 1 v w = Real.cosh (w - v) / Real.sqrt (v * w) := by
  rw [besselAuxU_def, show ((1 : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num, Real.besselK_neg_left,
    show -(1 / 2 : ℝ) = -1 / 2 by ring, Real.besselK_one_half hv, Real.besselI_neg_one_half hw,
    Real.besselI_one_half hv, Real.besselK_one_half hw]
  have hsq : ∀ a b : ℝ, 0 < a → 0 < b →
      Real.sqrt (Real.pi / (2 * a)) * Real.sqrt (2 / (Real.pi * b)) = (Real.sqrt (a * b))⁻¹ :=
    fun a b ha hb ↦ by
      rw [← Real.sqrt_mul (by positivity),
        show Real.pi / (2 * a) * (2 / (Real.pi * b)) = (a * b)⁻¹ by
          field_simp [Real.pi_ne_zero, ha.ne', hb.ne'], Real.sqrt_inv]
  have h1 := hsq v w hv hw; have h2 := hsq w v hw hv; rw [mul_comm w v] at h2
  calc Real.sqrt (Real.pi / (2 * v)) * Real.exp (-v) * (Real.sqrt (2 / (Real.pi * w)) *
          Real.cosh w) + Real.sqrt (2 / (Real.pi * v)) * Real.sinh v *
          (Real.sqrt (Real.pi / (2 * w)) * Real.exp (-w))
      = (Real.sqrt (v * w))⁻¹ * (Real.exp (-v) * Real.cosh w + Real.sinh v * Real.exp (-w)) := by
        calc _ = (Real.sqrt (Real.pi / (2 * v)) * Real.sqrt (2 / (Real.pi * w))) *
                  (Real.exp (-v) * Real.cosh w) + (Real.sqrt (Real.pi / (2 * w)) *
                    Real.sqrt (2 / (Real.pi * v))) * (Real.sinh v * Real.exp (-w)) := by ring
          _ = _ := by rw [h1, h2]; ring
    _ = Real.cosh (w - v) / Real.sqrt (v * w) := by
        have he1 : Real.exp (-v) * Real.exp w = Real.exp (w - v) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp v * Real.exp (-w) = Real.exp (-(w - v)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, div_eq_mul_inv, mul_comm]; congr 1; linarith

/-- Specialization of `linearReflectingMFPT` at `A = 1` (Stratonovich interpretation) to the
closed-form hyperbolic expression in terms of the travel-time coordinate `y(x)`. -/
theorem linearReflectingMFPT_one {D₀ α r L x_r x₀ : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0) (hx_r : x_r ∈ Icc 0 L) (hx₀ : x₀ ∈ Icc 0 L) :
    linearReflectingMFPT D₀ α 1 r L x_r x₀ =
      (Real.cosh (Real.sqrt r * travelTime (linearDiffusivity D₀ α L) L) -
        Real.cosh (Real.sqrt r *
          (travelTime (linearDiffusivity D₀ α L) L -
            travelTime (linearDiffusivity D₀ α L) x₀))) /
      (r * Real.cosh (Real.sqrt r *
        (travelTime (linearDiffusivity D₀ α L) L -
          travelTime (linearDiffusivity D₀ α L) x_r))) := by
  let D := linearDiffusivity D₀ α L; let y := travelTime D; let ζ := linearBesselArg D₀ α r L
  have hz₀ := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα (left_mem_Icc.mpr hL.le))
  have hzr := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα hx_r)
  have hzx₀ := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα hx₀)
  have hzL := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα (right_mem_Icc.mpr hL.le))
  have hterm : ∀ v : ℝ, 0 < v → (v / ζ x_r) ^ ((1 : ℝ) / 2) * besselAuxU 1 v (ζ L) =
      Real.cosh (ζ L - v) / (Real.sqrt (ζ x_r) * Real.sqrt (ζ L)) := fun v hv ↦ by
    rw [besselAuxU_one hv hzL, ← Real.sqrt_eq_rpow, Real.sqrt_div hv.le, Real.sqrt_mul hv.le,
      div_mul_div_comm, mul_comm (Real.sqrt (ζ x_r)), mul_assoc,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr hv).ne', mul_comm (Real.sqrt (ζ L))]
  rw [linearReflectingMFPT_def]
  change ((ζ 0 / ζ x_r) ^ ((1 : ℝ) / 2) * besselAuxU 1 (ζ 0) (ζ L) -
      (ζ x₀ / ζ x_r) ^ ((1 : ℝ) / 2) * besselAuxU 1 (ζ x₀) (ζ L)) /
    (r * besselAuxU 1 (ζ x_r) (ζ L)) = _
  rw [hterm (ζ 0) hz₀, hterm (ζ x₀) hzx₀, besselAuxU_one hzr hzL, Real.sqrt_mul hzr.le, ← sub_div,
    mul_div_assoc', div_div_div_cancel_right₀
      (mul_ne_zero (Real.sqrt_pos.mpr hzr).ne' (Real.sqrt_pos.mpr hzL).ne')]
  have hcosh_eq : ∀ x ∈ Icc 0 L, Real.cosh (ζ L - ζ x) = Real.cosh (Real.sqrt r * (y L - y x)) :=
    fun x hx ↦ by
      dsimp only [ζ, y]; rw [linearBesselArg_def, linearBesselArg_def,
        travelTime_linearDiffusivity hL hα hα_ne (right_mem_Icc.mpr hL.le),
        travelTime_linearDiffusivity hL hα hα_ne hx]
      rw [show (2 * Real.sqrt r / |α|) * Real.sqrt (D L) -
          (2 * Real.sqrt r / |α|) * Real.sqrt (D x) = (α / |α|) * (Real.sqrt r *
            ((2 / α) * (Real.sqrt (D L) - Real.sqrt (D 0)) - (2 / α) * (Real.sqrt (D x) -
              Real.sqrt (D 0)))) by
        conv_rhs => rw [show α = (α / |α|) * |α| by field_simp [abs_ne_zero.mpr hα_ne]]
        field_simp [hα_ne, abs_ne_zero.mpr hα_ne]; ring]
      rcases lt_or_gt_of_ne hα_ne with hneg | hpos
      · rw [abs_of_neg hneg, show α / -α = -1 by field_simp [hneg.ne], neg_one_mul, Real.cosh_neg]
      · rw [abs_of_pos hpos, div_self hpos.ne', one_mul]
  rw [hcosh_eq 0 (left_mem_Icc.mpr hL.le), hcosh_eq x₀ hx₀, hcosh_eq x_r hx_r]
  dsimp only [y]; rw [travelTime_zero D, sub_zero]

private lemma one_add_sq_div_two_le_cosh_aux (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  simpa [Finset.sum_range_succ, Nat.factorial] using sum_le_hasSum (Finset.range 2)
    (fun n _ ↦ by rw [mul_comm 2 n, pow_mul]; positivity) (Real.hasSum_cosh t)

private lemma cosh_bound_aux {t : ℝ} (ht : |t| ≤ 1) : Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 2 := by
  set u : ℝ := t ^ 2 / 2
  have hu1 : 2 * u ≤ 1 := by dsimp [u]; nlinarith [abs_le.mp ht]
  have hmul : (1 - u) * Real.exp u ≤ 1 := by
    calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)]) (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp : Real.exp u ≤ 1 + u + 2 * u ^ 2 := le_of_mul_le_mul_left
    (hmul.trans (by linarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1)])) (by linarith)
  exact (Real.cosh_le_exp_half_sq t).trans (by
    simpa [u, show 1 + u + 2 * u ^ 2 = 1 + t ^ 2 / 2 + t ^ 4 / 2 by dsimp [u]; ring] using hexp)

/-- Large-argument asymptotic normalization `√(2 * x / π) * exp x * K_ν(x) → 1` as `x → ∞`. -/
theorem tendsto_sqrt_mul_exp_mul_besselK (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt (2 * x / Real.pi) * Real.exp x * Real.besselK ν x)
      atTop (𝓝 1) := by
  let F : ℝ → ℝ → ℝ := fun x u ↦
    Real.exp (-x * (Real.cosh (u / Real.sqrt x) - 1)) * Real.cosh (ν * (u / Real.sqrt x))
  let bound : ℝ → ℝ := fun u ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2 + |ν| * u)
  have hquad : ∀ {x u : ℝ}, 0 < x → x * ((u / Real.sqrt x) ^ 2 / 2) = (1 / 2 : ℝ) * u ^ 2 :=
    fun {x u} hx ↦ by rw [div_pow, Real.sq_sqrt hx.le]; field_simp [hx.ne']
  have hb_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right |ν|
      |>.const_mul (Real.exp (|ν| ^ 2 / 2))).integrableOn.congr_fun
      (fun u _ ↦ by dsimp only [bound]; rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi
  have hdom : Tendsto (fun x : ℝ ↦ ∫ u in Ioi (0 : ℝ), F x u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun _ ↦ (by fun_prop : Continuous (F _)).aestronglyMeasurable) ?_
      hb_int ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      have hx : 0 < x := zero_lt_one.trans_le hx1
      have hsq1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.cosh_pos _))]
      have hcosh_ge := one_add_sq_div_two_le_cosh_aux (u / Real.sqrt x)
      have h1 := hquad (u := u) hx
      have hcosh_le : Real.cosh (ν * (u / Real.sqrt x)) ≤ Real.exp (|ν| * u) := by
        have hle : |ν * (u / Real.sqrt x)| ≤ |ν| * u := by
          rw [abs_mul, abs_of_pos (div_pos hu (Real.sqrt_pos.mpr hx))]
          exact mul_le_mul_of_nonneg_left (div_le_self hu.le hsq1) (abs_nonneg ν)
        have h2 : Real.cosh (ν * (u / Real.sqrt x)) ≤ Real.exp |ν * (u / Real.sqrt x)| := by
          rw [Real.cosh_eq]; rcases le_or_gt 0 (ν * (u / Real.sqrt x)) with hnt | hnt
          · rw [abs_of_nonneg hnt]; linarith [Real.exp_le_exp.mpr (by linarith :
              -(ν * (u / Real.sqrt x)) ≤ ν * (u / Real.sqrt x))]
          · rw [abs_of_neg hnt]; linarith [Real.exp_le_exp.mpr (by linarith :
              ν * (u / Real.sqrt x) ≤ -(ν * (u / Real.sqrt x)))]
        exact h2.trans (Real.exp_le_exp.mpr hle)
      calc Real.exp (-x * (Real.cosh (u / Real.sqrt x) - 1)) * Real.cosh (ν * (u / Real.sqrt x))
          ≤ Real.exp (-x * (Real.cosh (u / Real.sqrt x) - 1)) * Real.exp (|ν| * u) :=
            mul_le_mul_of_nonneg_left hcosh_le (Real.exp_pos _).le
        _ = Real.exp (-x * (Real.cosh (u / Real.sqrt x) - 1) + |ν| * u) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2 + |ν| * u) := Real.exp_le_exp.mpr (by nlinarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hlim_c : Tendsto (fun x : ℝ ↦ Real.cosh (ν * (u / Real.sqrt x))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_cosh.tendsto (ν * 0)).comp
          ((tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).const_mul ν)
      have hlim_q : Tendsto (fun x : ℝ ↦ -x * (Real.cosh (u / Real.sqrt x) - 1))
          atTop (𝓝 (-(1 / 2 : ℝ) * u ^ 2)) := by
        have h_up : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * u ^ 2 - u ^ 4 / (2 * x))
            atTop (𝓝 (-(1 / 2 : ℝ) * u ^ 2)) := by
          have h0 : Tendsto (fun x : ℝ ↦ u ^ 4 / (2 * x)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
          have hsub := (tendsto_const_nhds (x := -(1 / 2 : ℝ) * u ^ 2)).sub h0
          rw [sub_zero] at hsub; exact hsub
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_up tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop (max 1 (u ^ 2))] with x hx
          have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
          have hs1 : |u / Real.sqrt x| ≤ 1 := by
            rw [abs_of_pos (div_pos hu (Real.sqrt_pos.mpr hx0)), div_le_one (Real.sqrt_pos.mpr hx0),
              ← Real.sqrt_sq hu.le]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
          have hc4 := cosh_bound_aux hs1; have h1 := hquad (u := u) hx0
          have h2 : x * ((u / Real.sqrt x) ^ 4 / 2) = u ^ 4 / (2 * x) := by
            rw [div_pow, show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring,
              Real.sq_sqrt hx0.le]; field_simp [hx0.ne']
          nlinarith
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
          have hx0 : 0 < x := zero_lt_one.trans_le hx1
          have hc2 := one_add_sq_div_two_le_cosh_aux (u / Real.sqrt x)
          have h1 := hquad (u := u) hx0; nlinarith
      simpa [F] using (Real.continuous_exp.tendsto _ |>.comp hlim_q).mul hlim_c
  rw [integral_gaussian_Ioi (1 / 2)] at hdom
  have hpref : Real.sqrt (2 / Real.pi) * (Real.sqrt (Real.pi / (1 / 2)) / 2) = 1 := by
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_mul zero_le_two,
      Real.sqrt_div zero_le_two]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [Real.sq_sqrt zero_le_two]
  rw [← hpref]; refine (hdom.const_mul (Real.sqrt (2 / Real.pi))).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) 0
    (inv_pos.mpr (Real.sqrt_pos.mpr hx))
  rw [mul_zero, smul_eq_mul, inv_inv] at hsub
  have hint_eq : Real.exp x * (Real.sqrt x * Real.besselK ν x) =
      ∫ u in Ioi (0 : ℝ), F x u := by
    rw [Real.besselK_def, ← hsub, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [F]; rw [← mul_assoc, ← Real.exp_add, inv_mul_eq_div]; congr 2; ring
  have hsqrt_x : Real.sqrt (2 * x / Real.pi) = Real.sqrt (2 / Real.pi) * Real.sqrt x := by
    rw [show 2 * x / Real.pi = (2 / Real.pi) * x by ring, Real.sqrt_mul (by positivity)]
  rw [← hint_eq, hsqrt_x]; ring

private lemma bessel_prod_asymp_congr {μ ν v w p₁ p₂ σ : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hp₁ : p₁ = (Real.sqrt (2 * v / Real.pi) * Real.exp v * Real.besselK μ v) *
      (Real.sqrt (2 * Real.pi * w) * Real.exp (-w) * Real.besselI ν w))
    (hp₂ : p₂ = (Real.sqrt (2 * Real.pi * v) * Real.exp (-v) * Real.besselI μ v) *
      (Real.sqrt (2 * w / Real.pi) * Real.exp w * Real.besselK ν w)) :
    (p₁ * Real.exp (w - v) + σ * (p₂ * Real.exp (-(w - v)))) / 2 =
      Real.sqrt (v * w) * (Real.besselK μ v * Real.besselI ν w +
        σ * Real.besselI μ v * Real.besselK ν w) := by
  have hsq : ∀ a b : ℝ, 0 < a → 0 < b →
      Real.sqrt (2 * a / Real.pi) * Real.sqrt (2 * Real.pi * b) = 2 * Real.sqrt (a * b) :=
    fun a b ha hb ↦ by
      rw [← Real.sqrt_mul (by positivity), show 2 * a / Real.pi * (2 * Real.pi * b) =
        2 ^ 2 * (a * b) by field_simp [Real.pi_ne_zero],
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have he1 : Real.exp v * Real.exp (-w) * Real.exp (w - v) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he2 : Real.exp (-v) * Real.exp w * Real.exp (-(w - v)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h1 := hsq _ _ hv hw; have h2 := hsq _ _ hw hv; rw [mul_comm w v] at h2
  have ht1 : p₁ * Real.exp (w - v) =
      2 * Real.sqrt (v * w) * (Real.besselK μ v * Real.besselI ν w) := by
    rw [hp₁]; calc _ = (Real.sqrt (2 * v / Real.pi) * Real.sqrt (2 * Real.pi * w)) *
        (Real.exp v * Real.exp (-w) * Real.exp (w - v)) *
        (Real.besselK μ v * Real.besselI ν w) := by ring
      _ = _ := by rw [h1, he1]; ring
  have ht2 : p₂ * Real.exp (-(w - v)) =
      2 * Real.sqrt (v * w) * (Real.besselI μ v * Real.besselK ν w) := by
    rw [hp₂]; calc _ = (Real.sqrt (2 * w / Real.pi) * Real.sqrt (2 * Real.pi * v)) *
        (Real.exp (-v) * Real.exp w * Real.exp (-(w - v))) *
        (Real.besselI μ v * Real.besselK ν w) := by ring
      _ = _ := by rw [h2, he2]; ring
  rw [ht1, ht2]; ring

/-- General large-argument asymptotic limit for linear combinations
`√(v(i) * w(i)) * (K_μ(v(i)) * I_ν(w(i)) + σ * I_μ(v(i)) * K_ν(w(i)))` when `v, w → ∞` and
`w(i) - v(i) → δ`. -/
theorem tendsto_sqrt_mul_bessel_combo {ι : Type*} {l : Filter ι} {v w : ι → ℝ} {μ ν σ δ : ℝ}
    (hv : Tendsto v l atTop) (hw : Tendsto w l atTop)
    (hdiff : Tendsto (fun i ↦ w i - v i) l (𝓝 δ)) :
    Tendsto (fun i ↦ Real.sqrt (v i * w i) *
      (Real.besselK μ (v i) * Real.besselI ν (w i) +
        σ * Real.besselI μ (v i) * Real.besselK ν (w i))) l
      (𝓝 ((Real.exp δ + σ * Real.exp (-δ)) / 2)) := by
  let p₁ : ι → ℝ := fun i ↦
    (Real.sqrt (2 * v i / Real.pi) * Real.exp (v i) * Real.besselK μ (v i)) *
      (Real.sqrt (2 * Real.pi * w i) * Real.exp (-w i) * Real.besselI ν (w i))
  let p₂ : ι → ℝ := fun i ↦
    (Real.sqrt (2 * Real.pi * v i) * Real.exp (-v i) * Real.besselI μ (v i)) *
      (Real.sqrt (2 * w i / Real.pi) * Real.exp (w i) * Real.besselK ν (w i))
  have hp₁ : Tendsto p₁ l (𝓝 1) := by
    simpa [p₁] using ((tendsto_sqrt_mul_exp_mul_besselK μ).comp hv).mul
      ((Real.tendsto_sqrt_mul_exp_neg_mul_besselI ν).comp hw)
  have hp₂ : Tendsto p₂ l (𝓝 1) := by
    simpa [p₂] using ((Real.tendsto_sqrt_mul_exp_neg_mul_besselI μ).comp hv).mul
      ((tendsto_sqrt_mul_exp_mul_besselK ν).comp hw)
  have hlim1 : Tendsto (fun i ↦ p₁ i * Real.exp (w i - v i)) l (𝓝 (Real.exp δ)) := by
    simpa using hp₁.mul ((Real.continuous_exp.tendsto δ).comp hdiff)
  have hlim2 : Tendsto (fun i ↦ p₂ i * Real.exp (-(w i - v i))) l (𝓝 (Real.exp (-δ))) := by
    simpa using hp₂.mul ((Real.continuous_exp.tendsto (-δ)).comp hdiff.neg)
  refine ((hlim1.add (hlim2.const_mul σ)).div_const 2).congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0), hw.eventually (eventually_gt_atTop 0)]
    with i hvi hwi
  exact bessel_prod_asymp_congr hvi hwi rfl rfl

/-- Large-argument asymptotic limit for `besselAuxU` using `|w(i) - v(i)| → δ`. -/
theorem tendsto_sqrt_mul_besselAuxU_abs {ι : Type*} {l : Filter ι} {v w : ι → ℝ} {A δ : ℝ}
    (hv : Tendsto v l atTop) (hw : Tendsto w l atTop)
    (hdiff : Tendsto (fun i ↦ |w i - v i|) l (𝓝 δ)) :
    Tendsto (fun i ↦ Real.sqrt (v i * w i) * besselAuxU A (v i) (w i)) l (𝓝 (Real.cosh δ)) := by
  have herr : ∀ (p s : ι → ℝ), Tendsto p l (𝓝 1) → (∀ i, s i ≤ |w i - v i|) →
      Tendsto (fun i ↦ (p i - 1) * Real.exp (s i)) l (𝓝 0) := fun p s hp hs ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hp).mul_const (Real.exp (δ + 1)))
    filter_upwards [hdiff.eventually (gt_mem_nhds (by linarith : δ < δ + 1))] with i hi
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((hs i).trans hi.le)) (abs_nonneg _)
  let p₁ : ι → ℝ := fun i ↦
    (Real.sqrt (2 * v i / Real.pi) * Real.exp (v i) * Real.besselK (A / 2) (v i)) *
      (Real.sqrt (2 * Real.pi * w i) * Real.exp (-w i) * Real.besselI ((A - 2) / 2) (w i))
  let p₂ : ι → ℝ := fun i ↦
    (Real.sqrt (2 * Real.pi * v i) * Real.exp (-v i) * Real.besselI (A / 2) (v i)) *
      (Real.sqrt (2 * w i / Real.pi) * Real.exp (w i) * Real.besselK ((A - 2) / 2) (w i))
  have hp₁ : Tendsto p₁ l (𝓝 1) := by
    simpa [p₁] using ((tendsto_sqrt_mul_exp_mul_besselK (A / 2)).comp hv).mul
      ((Real.tendsto_sqrt_mul_exp_neg_mul_besselI ((A - 2) / 2)).comp hw)
  have hp₂ : Tendsto p₂ l (𝓝 1) := by
    simpa [p₂] using ((Real.tendsto_sqrt_mul_exp_neg_mul_besselI (A / 2)).comp hv).mul
      ((tendsto_sqrt_mul_exp_mul_besselK ((A - 2) / 2)).comp hw)
  have hsum := ((Real.continuous_cosh.tendsto δ).comp hdiff).add
    (((herr p₁ (fun i ↦ w i - v i) hp₁ (fun _ ↦ le_abs_self _)).add
      (herr p₂ (fun i ↦ -(w i - v i)) hp₂ (fun _ ↦ neg_le_abs _))).div_const 2)
  norm_num at hsum; refine hsum.congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0), hw.eventually (eventually_gt_atTop 0)]
    with i hvi hwi
  have hc := bessel_prod_asymp_congr (μ := A / 2) (ν := (A - 2) / 2) (σ := 1) hvi hwi
    (rfl : p₁ i = _) (rfl : p₂ i = _)
  rw [one_mul, one_mul, ← besselAuxU_def] at hc
  rw [Real.cosh_eq, show v i - w i = -(w i - v i) by ring]
  linarith

private lemma tendsto_sqrt_linearDiffusivity (D₀ L z : ℝ) :
    Tendsto (fun α : ℝ ↦ Real.sqrt (linearDiffusivity D₀ α L z)) (𝓝[≠] 0) (𝓝 (Real.sqrt D₀)) := by
  have hc : Continuous (fun α : ℝ ↦ Real.sqrt (D₀ + α * (z - L / 2))) := by fun_prop
  simpa [linearDiffusivity_def] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- As `α → 0` (`α ≠ 0`), `linearBesselArg D₀ α r L x → ∞` for `0 < D₀`, `0 < r`. -/
theorem tendsto_linearBesselArg_atTop {D₀ r L x : ℝ} (hD₀ : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun α : ℝ ↦ linearBesselArg D₀ α r L x) (𝓝[≠] 0) atTop :=
  (Tendsto.atTop_mul_pos (Real.sqrt_pos.mpr hD₀)
    (Tendsto.const_mul_atTop (r := 2 * Real.sqrt r) (by positivity)
      (tendsto_inv_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero))
    (tendsto_sqrt_linearDiffusivity D₀ L x)).congr
    fun _ ↦ by dsimp only [Function.comp_def]; rw [linearBesselArg_def, div_eq_mul_inv]

/-- As `α → 0` (`α ≠ 0`), `|linearBesselArg D₀ α r L x - linearBesselArg D₀ α r L y|` converges to
`√(r / D₀) * |x - y|`. -/
theorem tendsto_abs_linearBesselArg_sub {D₀ r L x y : ℝ} (hD₀ : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun α : ℝ ↦ |linearBesselArg D₀ α r L x - linearBesselArg D₀ α r L y|)
      (𝓝[≠] 0) (𝓝 (Real.sqrt (r / D₀) * |x - y|)) := by
  have hsum : Tendsto (fun α : ℝ ↦
      Real.sqrt (linearDiffusivity D₀ α L x) + Real.sqrt (linearDiffusivity D₀ α L y))
      (𝓝[≠] 0) (𝓝 (2 * Real.sqrt D₀)) := by
    simpa [two_mul] using
      (tendsto_sqrt_linearDiffusivity D₀ L x).add (tendsto_sqrt_linearDiffusivity D₀ L y)
  have hlim : Tendsto (fun α : ℝ ↦ 2 * Real.sqrt r * |x - y| /
      (Real.sqrt (linearDiffusivity D₀ α L x) + Real.sqrt (linearDiffusivity D₀ α L y)))
      (𝓝[≠] 0) (𝓝 (Real.sqrt (r / D₀) * |x - y|)) := by
    convert (tendsto_const_nhds (x := 2 * Real.sqrt r * |x - y|)).div hsum
      (by positivity : 2 * Real.sqrt D₀ ≠ 0) using 2
    rw [Real.sqrt_div hr.le]; field_simp [(Real.sqrt_pos.mpr hD₀).ne']
  refine hlim.congr' ?_
  have hmem : ∀ z : ℝ, {α : ℝ | 0 < linearDiffusivity D₀ α L z} ∈ 𝓝[≠] 0 := fun z ↦
    nhdsWithin_le_nhds (((by fun_prop : Continuous (fun α : ℝ ↦ D₀ + α * (z - L / 2))).tendsto 0
      |>.eventually (by simpa using lt_mem_nhds hD₀)))
  filter_upwards [self_mem_nhdsWithin, hmem x, hmem y] with α (hα_ne : α ≠ 0) hDx hDy
  rw [linearBesselArg_def, linearBesselArg_def, ← mul_sub]
  have hdiff_sqrt :
      Real.sqrt (linearDiffusivity D₀ α L x) - Real.sqrt (linearDiffusivity D₀ α L y) =
        α * (x - y) /
          (Real.sqrt (linearDiffusivity D₀ α L x) + Real.sqrt (linearDiffusivity D₀ α L y)) := by
    rw [eq_div_iff (add_pos (Real.sqrt_pos.mpr hDx) (Real.sqrt_pos.mpr hDy)).ne']
    nlinarith [Real.sq_sqrt hDx.le, Real.sq_sqrt hDy.le,
      linearDiffusivity_def D₀ α L x, linearDiffusivity_def D₀ α L y]
  rw [hdiff_sqrt, abs_mul, abs_of_pos (div_pos (by positivity) (abs_pos.mpr hα_ne)),
    abs_div, abs_mul, abs_of_pos (add_pos (Real.sqrt_pos.mpr hDx) (Real.sqrt_pos.mpr hDy))]
  field_simp [abs_ne_zero.mpr hα_ne]

/-- As `α → 0` (`α ≠ 0`), `linearBesselArg D₀ α r L x / linearBesselArg D₀ α r L y → 1` for
`0 < D₀`, `0 < r`. -/
theorem tendsto_linearBesselArg_div {D₀ r L x y : ℝ} (hD₀ : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun α : ℝ ↦ linearBesselArg D₀ α r L x / linearBesselArg D₀ α r L y)
      (𝓝[≠] 0) (𝓝 1) := by
  have hq := (tendsto_sqrt_linearDiffusivity D₀ L x).div (tendsto_sqrt_linearDiffusivity D₀ L y)
    (Real.sqrt_pos.mpr hD₀).ne'
  rw [div_self (Real.sqrt_pos.mpr hD₀).ne'] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα_ne : α ≠ 0)
  dsimp only [Pi.div_apply]; rw [linearBesselArg_def, linearBesselArg_def]
  field_simp [show 2 * Real.sqrt r / |α| ≠ 0 by positivity]

/-- Homogeneous limit `α → 0` (`α ≠ 0`) of `linearReflectingMFPT`, recovering the known
constant-diffusivity reflecting MFPT (`eq:homo_reflect`). -/
theorem tendsto_linearReflectingMFPT_zero {D₀ A r L x_r x₀ : ℝ}
    (hD₀ : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun α : ℝ ↦ linearReflectingMFPT D₀ α A r L x_r x₀) (𝓝[≠] 0)
      (𝓝 ((Real.cosh (Real.sqrt (r / D₀) * L) -
          Real.cosh (Real.sqrt (r / D₀) * (x₀ - L))) /
        (r * Real.cosh (Real.sqrt (r / D₀) * (L - x_r))))) := by
  let ζ : ℝ → ℝ → ℝ := fun α x ↦ linearBesselArg D₀ α r L x
  have hU_lim : ∀ x : ℝ, Tendsto (fun α : ℝ ↦ Real.sqrt (ζ α x * ζ α L) *
      besselAuxU A (ζ α x) (ζ α L)) (𝓝[≠] 0) (𝓝 (Real.cosh (Real.sqrt (r / D₀) * (L - x)))) :=
    fun x ↦ by
      have htarget : Real.cosh (Real.sqrt (r / D₀) * |L - x|) =
          Real.cosh (Real.sqrt (r / D₀) * (L - x)) := by
        rcases le_total x L with hle | hge
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [abs_of_nonpos (sub_nonpos.mpr hge), mul_neg, Real.cosh_neg]
      rw [← htarget]
      exact tendsto_sqrt_mul_besselAuxU_abs (tendsto_linearBesselArg_atTop hD₀ hr)
        (tendsto_linearBesselArg_atTop hD₀ hr) (tendsto_abs_linearBesselArg_sub hD₀ hr)
  have hterm_lim : ∀ x : ℝ, Tendsto (fun α : ℝ ↦ (ζ α x / ζ α x_r) ^ (A / 2) *
      (Real.sqrt (ζ α x * ζ α L) * besselAuxU A (ζ α x) (ζ α L)) *
      Real.sqrt (ζ α x_r / ζ α x)) (𝓝[≠] 0) (𝓝 (Real.cosh (Real.sqrt (r / D₀) * (L - x)))) :=
    fun x ↦ by
      have hpow : Tendsto (fun α : ℝ ↦ (ζ α x / ζ α x_r) ^ (A / 2)) (𝓝[≠] 0) (𝓝 1) := by
        simpa using (tendsto_linearBesselArg_div (D₀ := D₀) (r := r) (L := L)
          (x := x) (y := x_r) hD₀ hr).rpow_const (Or.inl one_ne_zero)
      have hsq : Tendsto (fun α : ℝ ↦ Real.sqrt (ζ α x_r / ζ α x)) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp
          (tendsto_linearBesselArg_div (D₀ := D₀) (r := r) (L := L) (x := x_r) (y := x) hD₀ hr)
      simpa using (hpow.mul (hU_lim x)).mul hsq
  have hx₀_lim := hterm_lim x₀
  have h0_lim : Tendsto (fun α : ℝ ↦ (ζ α 0 / ζ α x_r) ^ (A / 2) *
      (Real.sqrt (ζ α 0 * ζ α L) * besselAuxU A (ζ α 0) (ζ α L)) *
      Real.sqrt (ζ α x_r / ζ α 0)) (𝓝[≠] 0) (𝓝 (Real.cosh (Real.sqrt (r / D₀) * L))) := by
    simpa using hterm_lim 0
  rw [show Real.cosh (Real.sqrt (r / D₀) * (L - x₀)) =
    Real.cosh (Real.sqrt (r / D₀) * (x₀ - L)) by rw [← Real.cosh_neg]; congr 1; ring] at hx₀_lim
  refine ((h0_lim.sub hx₀_lim).div ((hU_lim x_r).const_mul r)
    (mul_ne_zero hr.ne' (Real.cosh_pos _).ne')).congr' ?_
  have hpos_ev : ∀ z : ℝ, ∀ᶠ α : ℝ in 𝓝[≠] 0, 0 < ζ α z := fun z ↦
    (tendsto_linearBesselArg_atTop (D₀ := D₀) (r := r) (L := L) (x := z) hD₀ hr).eventually
      (eventually_gt_atTop 0)
  filter_upwards [hpos_ev 0, hpos_ev x₀, hpos_ev x_r, hpos_ev L] with α hz₀ hzx₀ hzr hzL
  dsimp only [Pi.div_apply, ζ]; rw [linearReflectingMFPT_def]
  have hcancel : ∀ v : ℝ, 0 < v → Real.sqrt (v * ζ α L) * Real.sqrt (ζ α x_r / v) =
      Real.sqrt (ζ α x_r * ζ α L) := fun v hv ↦ by
    rw [← Real.sqrt_mul (by positivity),
      show v * ζ α L * (ζ α x_r / v) = ζ α x_r * ζ α L by field_simp [hv.ne']]
  calc ((ζ α 0 / ζ α x_r) ^ (A / 2) * (Real.sqrt (ζ α 0 * ζ α L) * besselAuxU A (ζ α 0) (ζ α L)) *
          Real.sqrt (ζ α x_r / ζ α 0) - (ζ α x₀ / ζ α x_r) ^ (A / 2) *
          (Real.sqrt (ζ α x₀ * ζ α L) * besselAuxU A (ζ α x₀) (ζ α L)) *
          Real.sqrt (ζ α x_r / ζ α x₀)) /
        (r * (Real.sqrt (ζ α x_r * ζ α L) * besselAuxU A (ζ α x_r) (ζ α L)))
      = (((ζ α 0 / ζ α x_r) ^ (A / 2) * besselAuxU A (ζ α 0) (ζ α L) -
            (ζ α x₀ / ζ α x_r) ^ (A / 2) * besselAuxU A (ζ α x₀) (ζ α L)) *
          Real.sqrt (ζ α x_r * ζ α L)) /
        ((r * besselAuxU A (ζ α x_r) (ζ α L)) * Real.sqrt (ζ α x_r * ζ α L)) := by
        calc _ = ((ζ α 0 / ζ α x_r) ^ (A / 2) * besselAuxU A (ζ α 0) (ζ α L) *
                  (Real.sqrt (ζ α 0 * ζ α L) * Real.sqrt (ζ α x_r / ζ α 0)) -
                (ζ α x₀ / ζ α x_r) ^ (A / 2) * besselAuxU A (ζ α x₀) (ζ α L) *
                  (Real.sqrt (ζ α x₀ * ζ α L) * Real.sqrt (ζ α x_r / ζ α x₀))) /
                ((r * besselAuxU A (ζ α x_r) (ζ α L)) * Real.sqrt (ζ α x_r * ζ α L)) := by ring
          _ = _ := by rw [hcancel _ hz₀, hcancel _ hzx₀]; ring
    _ = _ := mul_div_mul_right _ _ (Real.sqrt_pos.mpr (mul_pos hzr hzL)).ne'

/-- Reflection duality `(α, A) ↔ (-α, 2 - A)` at the right boundary `x₀ = x_r = L`
for arbitrary noise prescription `A : ℝ` (`MAIN.tex`, line 270). -/
theorem linearReflectingMFPT_right_symm {D₀ α A r L : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0) :
    linearReflectingMFPT D₀ (-α) (2 - A) r L L L = linearReflectingMFPT D₀ α A r L L L := by
  have hz_swap0 : linearBesselArg D₀ (-α) r L 0 = linearBesselArg D₀ α r L L := by
    rw [linearBesselArg_def, linearBesselArg_def, abs_neg, linearDiffusivity_def,
      linearDiffusivity_def]; ring_nf
  have hz_swapL : linearBesselArg D₀ (-α) r L L = linearBesselArg D₀ α r L 0 := by
    rw [linearBesselArg_def, linearBesselArg_def, abs_neg, linearDiffusivity_def,
      linearDiffusivity_def]; ring_nf
  let z₀ := linearBesselArg D₀ α r L 0; let zL := linearBesselArg D₀ α r L L
  have hz₀ := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα (left_mem_Icc.mpr hL.le))
  have hzL := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα (right_mem_Icc.mpr hL.le))
  have hU_symm : besselAuxU (2 - A) zL z₀ = besselAuxU A z₀ zL := by
    have hKμ : Real.besselK (((2 - A) - 2) / 2) z₀ = Real.besselK (A / 2) z₀ := by
      rw [show ((2 - A) - 2) / 2 = -(A / 2) by ring, Real.besselK_neg_left]
    have hKν : Real.besselK ((2 - A) / 2) zL = Real.besselK ((A - 2) / 2) zL := by
      rw [show (2 - A) / 2 = -((A - 2) / 2) by ring, Real.besselK_neg_left]
    have hconn1 := Real.two_mul_sin_pi_mul_besselK (A / 2) hz₀
    have hconn2 := Real.two_mul_sin_pi_mul_besselK ((A - 2) / 2) hzL
    have hsin : Real.sin (Real.pi * ((A - 2) / 2)) = -Real.sin (Real.pi * (A / 2)) := by
      rw [show Real.pi * ((A - 2) / 2) = Real.pi * (A / 2) - Real.pi by ring, Real.sin_sub_pi]
    have hpi_diff : Real.pi * (besselAuxU (2 - A) zL z₀ - besselAuxU A z₀ zL) = 0 := by
      rw [besselAuxU_def, besselAuxU_def, hKμ, hKν,
        show ((2 - A) - 2) / 2 = -(A / 2) by ring,
        show (2 - A) / 2 = -((A - 2) / 2) by ring]
      calc Real.pi * (Real.besselK ((A - 2) / 2) zL * Real.besselI (-(A / 2)) z₀ +
              Real.besselI (-((A - 2) / 2)) zL * Real.besselK (A / 2) z₀ -
              (Real.besselK (A / 2) z₀ * Real.besselI ((A - 2) / 2) zL +
                Real.besselI (A / 2) z₀ * Real.besselK ((A - 2) / 2) zL))
          = Real.besselK ((A - 2) / 2) zL *
              (Real.pi * (Real.besselI (-(A / 2)) z₀ - Real.besselI (A / 2) z₀)) +
            Real.besselK (A / 2) z₀ *
              (Real.pi * (Real.besselI (-((A - 2) / 2)) zL - Real.besselI ((A - 2) / 2) zL)) := by
            ring
        _ = Real.besselK ((A - 2) / 2) zL *
              (2 * Real.sin (Real.pi * (A / 2)) * Real.besselK (A / 2) z₀) +
            Real.besselK (A / 2) z₀ *
              (2 * Real.sin (Real.pi * ((A - 2) / 2)) * Real.besselK ((A - 2) / 2) zL) := by
            rw [← hconn1, ← hconn2]
        _ = 0 := by rw [hsin]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpi_diff).resolve_left Real.pi_ne_zero)
  have hpow_symm : (zL / z₀) ^ ((2 - A) / 2) * z₀ = (z₀ / zL) ^ (A / 2) * zL := by
    rw [div_rpow hzL.le hz₀.le, div_rpow hz₀.le hzL.le, show (2 - A) / 2 = 1 - A / 2 by ring,
      rpow_sub hzL, rpow_sub hz₀, rpow_one, rpow_one, div_div_div_eq, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (rpow_pos_of_pos hzL _).ne' hz₀.ne')
        (rpow_pos_of_pos hzL _).ne']; ring
  rw [linearReflectingMFPT_def, linearReflectingMFPT_def, hz_swap0, hz_swapL]
  change ((zL / z₀) ^ ((2 - A) / 2) * besselAuxU (2 - A) zL z₀ -
      (z₀ / z₀) ^ ((2 - A) / 2) * besselAuxU (2 - A) z₀ z₀) / (r * besselAuxU (2 - A) z₀ z₀) =
    ((z₀ / zL) ^ (A / 2) * besselAuxU A z₀ zL -
      (zL / zL) ^ (A / 2) * besselAuxU A zL zL) / (r * besselAuxU A zL zL)
  rw [div_self hz₀.ne', div_self hzL.ne', one_rpow, one_rpow, one_mul, one_mul,
    besselAuxU_self (2 - A) hz₀, besselAuxU_self A hzL, hU_symm]
  have hnorm : ∀ (c z : ℝ), z ≠ 0 → (c * besselAuxU A z₀ zL - 1 / z) / (r * (1 / z)) =
      (c * z * besselAuxU A z₀ zL - 1) / r := fun c z hz ↦ by
    rw [← mul_div_mul_right _ _ hz, sub_mul, one_div_mul_cancel hz, mul_assoc r,
      one_div_mul_cancel hz, mul_one]; ring
  rw [hnorm _ z₀ hz₀.ne', hnorm _ zL hzL.ne', hpow_symm]

end

end Papers.arxiv_2408_04726
