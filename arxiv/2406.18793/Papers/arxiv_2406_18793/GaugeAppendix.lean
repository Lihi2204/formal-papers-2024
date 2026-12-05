module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_18793.SolutionSpaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Appendix A: The Gauge Transformation (`arXiv:2406.18793`)

Dispersion-removal gauge transformation (`\label{108}`) reducing the moving-boundary higher-order
nonlinear Schrödinger equation (`\label{101}`) to the nonlinear complex Airy equation on the
Galilean-shifted moving domain `\widetilde{Q}_T`, spatial and `L^p([0, T]; L²)` norm equality
(`σ = 0`), fixed-time and `L^p([0, T]; H¹)` bicontinuity on `TauCeti.IsInH1Interval` (`σ = 1`),
and fixed-time and `L^p([0, T]; H²)` two-sided norm bounds on `ContDiff ℝ 2` spatial slices
(`σ = 2`; weak `H²` membership and fractional `σ` are outside scope), plus cylindrical reduction
(`\label{eq47}`–`\label{eq50}`), verified under standard Lean axioms. Source notes
(`arXiv:2406.18793v1`): `toAiryGauge_zero` and `gauge_init_chi_erratum_counterexample` record
`d₂ = γ / (3 χ)` at `s = 0`; `hasMovingThreeBC_fromAiryGauge_iff` records the shifted boundary
traces for `w`; and `airyCylOp_eq_zero_iff_rhs` alongside
`airyCylOp_nonlinear_sign_erratum_counterexample` record `-i|u|²u`.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

section GaugeParameters
/-- Galilean drift speed `d₁ = γ² / (3 χ)` of the dispersion-removal gauge transformation. -/
noncomputable def gaugeD1 (γ χ : ℝ) : ℝ := γ ^ 2 / (3 * χ)
theorem gaugeD1_def (γ χ : ℝ) : gaugeD1 γ χ = γ ^ 2 / (3 * χ) := by rfl
@[simp, grind =] theorem gaugeD1_apply (γ χ : ℝ) : gaugeD1 γ χ = γ ^ 2 / (3 * χ) := by rfl
/-- Spatial wave-number shift `d₂ = γ / (3 χ)` of the dispersion-removal gauge. -/
noncomputable def gaugeD2 (γ χ : ℝ) : ℝ := γ / (3 * χ)
theorem gaugeD2_def (γ χ : ℝ) : gaugeD2 γ χ = γ / (3 * χ) := by rfl
@[simp, grind =] theorem gaugeD2_apply (γ χ : ℝ) : gaugeD2 γ χ = γ / (3 * χ) := by rfl
/-- Temporal frequency shift `d₃ = -2 γ³ / (27 χ²)` of the dispersion-removal gauge phase. -/
noncomputable def gaugeD3 (γ χ : ℝ) : ℝ := -2 * γ ^ 3 / (27 * χ ^ 2)
theorem gaugeD3_def (γ χ : ℝ) : gaugeD3 γ χ = -2 * γ ^ 3 / (27 * χ ^ 2) := by rfl
@[simp, grind =] theorem gaugeD3_apply (γ χ : ℝ) :
    gaugeD3 γ χ = -2 * γ ^ 3 / (27 * χ ^ 2) := by rfl
theorem gauge_disp_dxx_cancel {γ χ : ℝ} (hχ : χ ≠ 0) : γ - 3 * χ * gaugeD2 γ χ = 0 := by
  rw [gaugeD2_apply]; field_simp [hχ]; ring
theorem gauge_disp_dx_cancel {γ χ : ℝ} (hχ : χ ≠ 0) : -gaugeD1 γ χ + 2 * γ * gaugeD2 γ χ -
    3 * χ * gaugeD2 γ χ ^ 2 = 0 := by rw [gaugeD1_apply, gaugeD2_apply]; field_simp [hχ]; ring
theorem gauge_disp_zero_cancel {γ χ : ℝ} (hχ : χ ≠ 0) : -gaugeD3 γ χ - γ * gaugeD2 γ χ ^ 2 +
    χ * gaugeD2 γ χ ^ 3 = 0 := by rw [gaugeD2_apply, gaugeD3_apply]; field_simp [hχ]; ring
/-- Unimodular gauge phase `e^{i (d₂ ξ + d₃ τ)}`. -/
noncomputable def gaugePhase (γ χ ξ τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((gaugeD2 γ χ * ξ + gaugeD3 γ χ * τ : ℝ) : ℂ))
theorem gaugePhase_def (γ χ ξ τ : ℝ) : gaugePhase γ χ ξ τ =
    Complex.exp (Complex.I * ((gaugeD2 γ χ * ξ + gaugeD3 γ χ * τ : ℝ) : ℂ)) := by rfl
@[simp, grind =] theorem gaugePhase_apply (γ χ ξ τ : ℝ) : gaugePhase γ χ ξ τ =
    Complex.exp (Complex.I * ((gaugeD2 γ χ * ξ + gaugeD3 γ χ * τ : ℝ) : ℂ)) := by rfl
theorem norm_gaugePhase (γ χ ξ τ : ℝ) : ‖gaugePhase γ χ ξ τ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _
theorem gaugePhase_ne_zero (γ χ ξ τ : ℝ) : gaugePhase γ χ ξ τ ≠ 0 := Complex.exp_ne_zero _
theorem star_gaugePhase (γ χ ξ τ : ℝ) : star (gaugePhase γ χ ξ τ) =
    Complex.exp (-Complex.I * ((gaugeD2 γ χ * ξ + gaugeD3 γ χ * τ : ℝ) : ℂ)) := by
  rw [gaugePhase_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul]
theorem star_mul_gaugePhase (γ χ ξ τ : ℝ) : star (gaugePhase γ χ ξ τ) * gaugePhase γ χ ξ τ = 1 :=
  by rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_gaugePhase]; simp
theorem gaugePhase_mul_star (γ χ ξ τ : ℝ) : gaugePhase γ χ ξ τ * star (gaugePhase γ χ ξ τ) = 1 :=
  by rw [Complex.star_def, Complex.mul_conj', norm_gaugePhase]; simp
end GaugeParameters
section ShiftedDomain
variable {α β : ℝ → ℝ} {γ χ α₀ β₀ s τ T : ℝ}
/-- Left moving boundary `α̃(s) = α(s) - d₁ s` after the Galilean drift shift. -/
noncomputable def gaugeAlpha (γ χ : ℝ) (α : ℝ → ℝ) (s : ℝ) : ℝ := α s - gaugeD1 γ χ * s
theorem gaugeAlpha_def (γ χ : ℝ) (α : ℝ → ℝ) (s : ℝ) :
    gaugeAlpha γ χ α s = α s - gaugeD1 γ χ * s := by rfl
@[simp, grind =] theorem gaugeAlpha_apply (γ χ : ℝ) (α : ℝ → ℝ) (s : ℝ) :
    gaugeAlpha γ χ α s = α s - gaugeD1 γ χ * s := by rfl
/-- Right moving boundary `β̃(s) = β(s) - d₁ s` after the Galilean drift shift. -/
noncomputable def gaugeBeta (γ χ : ℝ) (β : ℝ → ℝ) (s : ℝ) : ℝ := β s - gaugeD1 γ χ * s
theorem gaugeBeta_def (γ χ : ℝ) (β : ℝ → ℝ) (s : ℝ) :
    gaugeBeta γ χ β s = β s - gaugeD1 γ χ * s := by rfl
@[simp, grind =] theorem gaugeBeta_apply (γ χ : ℝ) (β : ℝ → ℝ) (s : ℝ) :
    gaugeBeta γ χ β s = β s - gaugeD1 γ χ * s := by rfl
theorem gaugeBeta_sub_gaugeAlpha (γ χ : ℝ) (α β : ℝ → ℝ) (s : ℝ) : gaugeBeta γ χ β s -
    gaugeAlpha γ χ α s = β s - α s := by simp only [gaugeAlpha_apply, gaugeBeta_apply]; ring
theorem mem_movingInterval_gauge_iff {ξ : ℝ} : ξ - gaugeD1 γ χ * s ∈ movingInterval
    (gaugeAlpha γ χ α) (gaugeBeta γ χ β) s ↔ ξ ∈ movingInterval α β s := by
  simp [sub_lt_sub_iff_right]
theorem mem_movingDomain_gauge_iff {ξ : ℝ} : (ξ - gaugeD1 γ χ * τ, τ) ∈ movingDomain
    (gaugeAlpha γ χ α) (gaugeBeta γ χ β) T ↔ (ξ, τ) ∈ movingDomain α β T := by
  simp only [mem_movingDomain_iff, mem_movingInterval_gauge_iff]
theorem widthInv_gaugeAlpha_gaugeBeta (γ χ : ℝ) (α β : ℝ → ℝ) : widthInv (gaugeAlpha γ χ α)
    (gaugeBeta γ χ β) = widthInv α β := funext fun s ↦ by simp
theorem coeffB_gaugeAlpha_gaugeBeta (γ χ : ℝ) (α β : ℝ → ℝ) : coeffB (gaugeAlpha γ χ α)
    (gaugeBeta γ χ β) = coeffB α β := funext fun s ↦ by simp
theorem coeffC_gaugeAlpha_gaugeBeta (γ χ : ℝ) (α β : ℝ → ℝ) : coeffC (gaugeAlpha γ χ α)
    (gaugeBeta γ χ β) = coeffC α β := funext fun s ↦ by simp
theorem isBoundedMovingWidth_gauge_iff : IsBoundedMovingWidth (gaugeAlpha γ χ α)
    (gaugeBeta γ χ β) α₀ β₀ ↔ IsBoundedMovingWidth α β α₀ β₀ := by simp
end ShiftedDomain
section GaugeTransforms
variable {γ χ ξ τ y s : ℝ} {w v : ℝ → ℝ → ℂ}
/-- Forward gauge transform `v(ξ, τ) = e^{i(d₂ ξ + d₃ τ)} w(ξ - d₁ τ, τ)`. -/
noncomputable def fromAiryGauge (γ χ : ℝ) (w : ℝ → ℝ → ℂ) (ξ τ : ℝ) : ℂ :=
  gaugePhase γ χ ξ τ * w (ξ - gaugeD1 γ χ * τ) τ
theorem fromAiryGauge_def (γ χ : ℝ) (w : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    fromAiryGauge γ χ w ξ τ = gaugePhase γ χ ξ τ * w (ξ - gaugeD1 γ χ * τ) τ := by rfl
@[simp, grind =] theorem fromAiryGauge_apply (γ χ : ℝ) (w : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    fromAiryGauge γ χ w ξ τ = gaugePhase γ χ ξ τ * w (ξ - gaugeD1 γ χ * τ) τ := by rfl
/-- Inverse gauge transform `w(y, s) = e^{-i(d₂ (y + d₁ s) + d₃ s)} v(y + d₁ s, s)`. -/
noncomputable def toAiryGauge (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (y s : ℝ) : ℂ :=
  star (gaugePhase γ χ (y + gaugeD1 γ χ * s) s) * v (y + gaugeD1 γ χ * s) s
theorem toAiryGauge_def (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (y s : ℝ) : toAiryGauge γ χ v y s =
    star (gaugePhase γ χ (y + gaugeD1 γ χ * s) s) * v (y + gaugeD1 γ χ * s) s := by rfl
@[simp, grind =] theorem toAiryGauge_apply (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (y s : ℝ) : toAiryGauge γ χ
    v y s = star (gaugePhase γ χ (y + gaugeD1 γ χ * s) s) * v (y + gaugeD1 γ χ * s) s := by rfl
theorem toAiryGauge_fromAiryGauge (γ χ : ℝ) (w : ℝ → ℝ → ℂ) (y s : ℝ) :
    toAiryGauge γ χ (fromAiryGauge γ χ w) y s = w y s := by rw [toAiryGauge_apply,
  fromAiryGauge_apply, ← mul_assoc, star_mul_gaugePhase, one_mul, add_sub_cancel_right]
theorem fromAiryGauge_toAiryGauge (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    fromAiryGauge γ χ (toAiryGauge γ χ v) ξ τ = v ξ τ := by rw [fromAiryGauge_apply,
  toAiryGauge_apply, sub_add_cancel, ← mul_assoc, gaugePhase_mul_star, one_mul]
theorem toAiryGauge_comp_fromAiryGauge (γ χ : ℝ) (w : ℝ → ℝ → ℂ) : toAiryGauge γ χ
    (fromAiryGauge γ χ w) = w := funext₂ (toAiryGauge_fromAiryGauge γ χ w)
theorem fromAiryGauge_comp_toAiryGauge (γ χ : ℝ) (v : ℝ → ℝ → ℂ) : fromAiryGauge γ χ
    (toAiryGauge γ χ v) = v := funext₂ (fromAiryGauge_toAiryGauge γ χ v)
theorem norm_fromAiryGauge (γ χ : ℝ) (w : ℝ → ℝ → ℂ) (ξ τ : ℝ) : ‖fromAiryGauge γ χ w ξ τ‖ =
    ‖w (ξ - gaugeD1 γ χ * τ) τ‖ := by rw [fromAiryGauge_apply, norm_mul, norm_gaugePhase, one_mul]
theorem norm_toAiryGauge (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (y s : ℝ) : ‖toAiryGauge γ χ v y s‖ =
    ‖v (y + gaugeD1 γ χ * s) s‖ := by rw [toAiryGauge_apply, norm_mul, norm_star,
  norm_gaugePhase, one_mul]
private noncomputable def linPhase (d c₀ x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((d * x + c₀ : ℝ) : ℂ))
private lemma norm_linPhase (d c₀ x : ℝ) : ‖linPhase d c₀ x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _
private lemma contDiff_linPhase (d c₀ : ℝ) : ContDiff ℝ ⊤ (linPhase d c₀) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)))
private lemma hasDerivAt_linPhase (d c₀ x : ℝ) :
    HasDerivAt (linPhase d c₀) (Complex.I * (d : ℂ) * linPhase d c₀ x) x :=
  have hr := (((hasDerivAt_id' x).const_mul d).add (hasDerivAt_const x c₀)).congr_deriv (by ring)
  (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr).const_mul Complex.I)).congr_deriv
    (by simp [linPhase])
private lemma hasDerivAt_shift_sub (c x : ℝ) : HasDerivAt (fun z : ℝ ↦ z - c) 1 x :=
  ((hasDerivAt_id' x).sub_const c).congr_deriv (by ring)
private lemma hasDerivAt_linPhase_shift {d c₀ a x : ℝ} {f : ℝ → ℂ}
    (hf : DifferentiableAt ℝ f (x - a)) : HasDerivAt (fun z ↦ linPhase d c₀ z * f (z - a))
      (Complex.I * (d : ℂ) * linPhase d c₀ x * f (x - a) + linPhase d c₀ x * deriv f (x - a)) x :=
  (hasDerivAt_linPhase d c₀ x).mul <| by
    simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_one, one_mul] using
      HasDerivAt.scomp x hf.hasDerivAt (hasDerivAt_shift_sub a x)
private lemma deriv_linPhase_shift {d c₀ a x : ℝ} {f : ℝ → ℂ}
    (hf : DifferentiableAt ℝ f (x - a)) : deriv (fun z ↦ linPhase d c₀ z * f (z - a)) x =
      Complex.I * (d : ℂ) * linPhase d c₀ x * f (x - a) + linPhase d c₀ x * deriv f (x - a) :=
  (hasDerivAt_linPhase_shift hf).deriv
private lemma iteratedDeriv_two_linPhase_shift {d c₀ a x : ℝ} {f : ℝ → ℂ}
    (hf : ContDiffAt ℝ 2 f (x - a)) : iteratedDeriv 2 (fun z ↦ linPhase d c₀ z * f (z - a)) x =
      -((d : ℂ) ^ 2) * linPhase d c₀ x * f (x - a) + 2 * Complex.I * (d : ℂ) * linPhase d c₀ x *
        deriv f (x - a) + linPhase d c₀ x * iteratedDeriv 2 f (x - a) := by
  have hev : deriv (fun z ↦ linPhase d c₀ z * f (z - a)) =ᶠ[𝓝 x] fun z ↦
      Complex.I * (d : ℂ) * (linPhase d c₀ z * f (z - a)) +
        linPhase d c₀ z * deriv f (z - a) := by
    filter_upwards [(continuousAt_id.sub continuousAt_const).eventually
      ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp))] with z hz
    dsimp only [id, Pi.sub_apply] at hz
    rw [deriv_linPhase_shift (hz.differentiableAt one_ne_zero)]; ring
  have hd : HasDerivAt (fun z ↦ Complex.I * (d : ℂ) * (linPhase d c₀ z * f (z - a)) +
      linPhase d c₀ z * deriv f (z - a))
      (-((d : ℂ) ^ 2) * linPhase d c₀ x * f (x - a) + 2 * Complex.I * (d : ℂ) *
        linPhase d c₀ x * deriv f (x - a) + linPhase d c₀ x * iteratedDeriv 2 f (x - a)) x :=
    (((hasDerivAt_linPhase_shift (hf.differentiableAt (by norm_num))).const_mul
      (Complex.I * (d : ℂ))).add (hasDerivAt_linPhase_shift
        ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero))).congr_deriv (by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ]
      linear_combination ((d : ℂ) ^ 2 * linPhase d c₀ x * f (x - a)) * Complex.I_sq)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv]
private lemma iteratedDeriv_three_linPhase_shift {d c₀ a x : ℝ} {f : ℝ → ℂ}
    (hf : ContDiffAt ℝ 3 f (x - a)) : iteratedDeriv 3 (fun z ↦ linPhase d c₀ z * f (z - a)) x =
      -Complex.I * ((d : ℂ) ^ 3) * linPhase d c₀ x * f (x - a) - 3 * ((d : ℂ) ^ 2) *
        linPhase d c₀ x * deriv f (x - a) + 3 * Complex.I * (d : ℂ) * linPhase d c₀ x *
        iteratedDeriv 2 f (x - a) + linPhase d c₀ x * iteratedDeriv 3 f (x - a) := by
  have hev : iteratedDeriv 2 (fun z ↦ linPhase d c₀ z * f (z - a)) =ᶠ[𝓝 x] fun z ↦
      -((d : ℂ) ^ 2) * (linPhase d c₀ z * f (z - a)) + 2 * Complex.I * (d : ℂ) *
        (linPhase d c₀ z * deriv f (z - a)) + linPhase d c₀ z * iteratedDeriv 2 f (z - a) := by
    filter_upwards [(continuousAt_id.sub continuousAt_const).eventually
      ((hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp))] with z hz
    dsimp only [id, Pi.sub_apply] at hz; rw [iteratedDeriv_two_linPhase_shift hz]; ring
  have hc1 := hf.derivWithin (m := 2) le_rfl
  have hf2 : DifferentiableAt ℝ (iteratedDeriv 2 f) (x - a) := by
    rw [show iteratedDeriv 2 f = deriv (deriv f) by ext; simp [iteratedDeriv_succ]]
    exact (hc1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd : HasDerivAt (fun z ↦ -((d : ℂ) ^ 2) * (linPhase d c₀ z * f (z - a)) +
      2 * Complex.I * (d : ℂ) * (linPhase d c₀ z * deriv f (z - a)) +
      linPhase d c₀ z * iteratedDeriv 2 f (z - a))
      (-Complex.I * ((d : ℂ) ^ 3) * linPhase d c₀ x * f (x - a) - 3 * ((d : ℂ) ^ 2) *
        linPhase d c₀ x * deriv f (x - a) + 3 * Complex.I * (d : ℂ) * linPhase d c₀ x *
        iteratedDeriv 2 f (x - a) + linPhase d c₀ x * iteratedDeriv 3 f (x - a)) x :=
    ((((hasDerivAt_linPhase_shift (hf.differentiableAt (by norm_num))).const_mul
      (-((d : ℂ) ^ 2))).add ((hasDerivAt_linPhase_shift (hc1.differentiableAt
        (by norm_num))).const_mul (2 * Complex.I * (d : ℂ)))).add
      (hasDerivAt_linPhase_shift hf2)).congr_deriv (by
      rw [show deriv (deriv f) (x - a) = iteratedDeriv 2 f (x - a) by simp [iteratedDeriv_succ],
        (congrFun (iteratedDeriv_succ (n := 2) (f := f)) (x - a)).symm]
      linear_combination (2 * (d : ℂ) ^ 2 * linPhase d c₀ x * deriv f (x - a)) * Complex.I_sq)
  rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
private lemma fun_toAiryGauge_eq (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (s : ℝ) :
    (fun y ↦ toAiryGauge γ χ v y s) = fun y ↦ linPhase (-gaugeD2 γ χ)
      (-(gaugeD2 γ χ * gaugeD1 γ χ * s + gaugeD3 γ χ * s)) y * v (y - -(gaugeD1 γ χ * s)) s := by
  ext y; rw [toAiryGauge_apply, star_gaugePhase, linPhase]
  exact congrArg₂ (· * ·) (congrArg Complex.exp (by push_cast; ring)) (congrArg (v · s) (by ring))
theorem dx_fromAiryGauge (hw : DifferentiableAt ℝ (fun y ↦ w y τ) (ξ - gaugeD1 γ χ * τ)) :
    dx (fromAiryGauge γ χ w) ξ τ = Complex.I * (gaugeD2 γ χ : ℂ) * gaugePhase γ χ ξ τ *
      w (ξ - gaugeD1 γ χ * τ) τ + gaugePhase γ χ ξ τ * dx w (ξ - gaugeD1 γ χ * τ) τ := by
  simpa only [dx_apply, fromAiryGauge_apply, gaugePhase_apply, linPhase] using
    deriv_linPhase_shift (d := gaugeD2 γ χ) (c₀ := gaugeD3 γ χ * τ) (a := gaugeD1 γ χ * τ) hw
theorem dxx_fromAiryGauge (hw : ContDiffAt ℝ 2 (fun y ↦ w y τ) (ξ - gaugeD1 γ χ * τ)) :
    dxx (fromAiryGauge γ χ w) ξ τ = -((gaugeD2 γ χ : ℂ) ^ 2) * gaugePhase γ χ ξ τ *
        w (ξ - gaugeD1 γ χ * τ) τ + 2 * Complex.I * (gaugeD2 γ χ : ℂ) * gaugePhase γ χ ξ τ *
        dx w (ξ - gaugeD1 γ χ * τ) τ + gaugePhase γ χ ξ τ * dxx w (ξ - gaugeD1 γ χ * τ) τ := by
  simpa only [dxx_apply, dx_apply, fromAiryGauge_apply, gaugePhase_apply, linPhase] using
    iteratedDeriv_two_linPhase_shift (d := gaugeD2 γ χ) (c₀ := gaugeD3 γ χ * τ)
      (a := gaugeD1 γ χ * τ) hw
theorem dxxx_fromAiryGauge (hw : ContDiffAt ℝ 3 (fun y ↦ w y τ) (ξ - gaugeD1 γ χ * τ)) :
    dxxx (fromAiryGauge γ χ w) ξ τ = -Complex.I * ((gaugeD2 γ χ : ℂ) ^ 3) * gaugePhase γ χ ξ τ *
        w (ξ - gaugeD1 γ χ * τ) τ - 3 * ((gaugeD2 γ χ : ℂ) ^ 2) * gaugePhase γ χ ξ τ *
        dx w (ξ - gaugeD1 γ χ * τ) τ + 3 * Complex.I * (gaugeD2 γ χ : ℂ) * gaugePhase γ χ ξ τ *
        dxx w (ξ - gaugeD1 γ χ * τ) τ + gaugePhase γ χ ξ τ * dxxx w (ξ - gaugeD1 γ χ * τ) τ := by
  simpa only [dxxx_apply, dxx_apply, dx_apply, fromAiryGauge_apply, gaugePhase_apply, linPhase]
    using iteratedDeriv_three_linPhase_shift (d := gaugeD2 γ χ) (c₀ := gaugeD3 γ χ * τ)
      (a := gaugeD1 γ χ * τ) hw
theorem dx_toAiryGauge (hv : DifferentiableAt ℝ (fun ξ ↦ v ξ s) (y + gaugeD1 γ χ * s)) :
    dx (toAiryGauge γ χ v) y s = -Complex.I * (gaugeD2 γ χ : ℂ) *
        star (gaugePhase γ χ (y + gaugeD1 γ χ * s) s) * v (y + gaugeD1 γ χ * s) s +
        star (gaugePhase γ χ (y + gaugeD1 γ χ * s) s) * dx v (y + gaugeD1 γ χ * s) s := by
  have hd := deriv_linPhase_shift (d := -gaugeD2 γ χ)
    (c₀ := -(gaugeD2 γ χ * gaugeD1 γ χ * s + gaugeD3 γ χ * s)) (a := -(gaugeD1 γ χ * s))
    (by simpa only [sub_neg_eq_add] using hv)
  have hph : linPhase (-gaugeD2 γ χ) (-(gaugeD2 γ χ * gaugeD1 γ χ * s + gaugeD3 γ χ * s)) y =
      star (gaugePhase γ χ (y + gaugeD1 γ χ * s) s) := by
    rw [star_gaugePhase, linPhase]; congr 1; push_cast; ring
  rw [dx_apply, fun_toAiryGauge_eq, hd, hph, sub_neg_eq_add, dx_apply]; push_cast; ring
theorem dt_fromAiryGauge (hw : DifferentiableAt ℝ (Function.uncurry w) (ξ - gaugeD1 γ χ * τ, τ)) :
    dt (fromAiryGauge γ χ w) ξ τ = Complex.I * (gaugeD3 γ χ : ℂ) * gaugePhase γ χ ξ τ *
        w (ξ - gaugeD1 γ χ * τ) τ - (gaugeD1 γ χ : ℂ) * gaugePhase γ χ ξ τ *
        dx w (ξ - gaugeD1 γ χ * τ) τ + gaugePhase γ χ ξ τ * dt w (ξ - gaugeD1 γ χ * τ) τ := by
  set y₀ := ξ - gaugeD1 γ χ * τ; set L := fderiv ℝ (Function.uncurry w) (y₀, τ)
  have hF : HasFDerivAt (Function.uncurry w) L (y₀, τ) := hw.hasFDerivAt
  have hc1 : HasDerivAt (fun y : ℝ ↦ (y, τ)) ((1 : ℝ), (0 : ℝ)) y₀ :=
    (hasDerivAt_id' y₀).prodMk (hasDerivAt_const y₀ τ)
  have hc2 : HasDerivAt (fun s : ℝ ↦ (y₀, s)) ((0 : ℝ), (1 : ℝ)) τ :=
    (hasDerivAt_const τ y₀).prodMk (hasDerivAt_id' τ)
  have hdx : dx w y₀ τ = L (1, 0) := by
    simpa [dx_apply, Function.comp_def] using (hF.comp_hasDerivAt y₀ hc1).deriv
  have hdt : dt w y₀ τ = L (0, 1) := by
    simpa [dt_apply, Function.comp_def] using (hF.comp_hasDerivAt τ hc2).deriv
  let γc : ℝ → ℝ × ℝ := fun s ↦ (ξ - gaugeD1 γ χ * s, s)
  have hg : HasDerivAt (fun s : ℝ ↦ ξ - gaugeD1 γ χ * s) (-gaugeD1 γ χ) τ :=
    ((hasDerivAt_const τ ξ).sub
      (((hasDerivAt_id' τ).const_mul (gaugeD1 γ χ)).congr_deriv (by ring))).congr_deriv (by ring)
  have hγc : HasDerivAt γc (-gaugeD1 γ χ, (1 : ℝ)) τ := hg.prodMk (hasDerivAt_id' τ)
  have hw_s : HasDerivAt (fun s ↦ w (ξ - gaugeD1 γ χ * s) s)
      (-(gaugeD1 γ χ : ℂ) * dx w y₀ τ + dt w y₀ τ) τ := by
    have hF' : HasFDerivAt (Function.uncurry w) L (γc τ) := hF
    refine (hF'.comp_hasDerivAt τ hγc).congr_deriv ?_
    rw [show (-gaugeD1 γ χ, (1 : ℝ)) = (-gaugeD1 γ χ) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))
      by ext <;> simp, map_add, map_smul, Complex.real_smul, hdx, hdt]; push_cast; ring
  have hph : HasDerivAt (fun s ↦ gaugePhase γ χ ξ s) (Complex.I * (gaugeD3 γ χ : ℂ) *
      gaugePhase γ χ ξ τ) τ := ((hasDerivAt_linPhase (gaugeD3 γ χ) (gaugeD2 γ χ * ξ)
    τ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      rw [gaugePhase_apply, linPhase, add_comm])).congr_deriv (by
      rw [gaugePhase_apply, linPhase, add_comm])
  rw [dt_apply]; exact ((hph.mul hw_s).congr_deriv (by ring)).deriv
end GaugeTransforms
section DispersionRemoval
variable {α β : ℝ → ℝ} {γ χ ξ τ s T : ℝ} {w v : ℝ → ℝ → ℂ}
/-- Moving-boundary nonlinear complex Airy operator `w_s + χ w_{yyy} + i |w|² w`. -/
noncomputable def airyMovingOp (χ : ℝ) (w : ℝ → ℝ → ℂ) (y s : ℝ) : ℂ :=
  dt w y s + (χ : ℂ) * dxxx w y s + Complex.I * ((‖w y s‖ ^ 2 : ℝ) : ℂ) * w y s
theorem airyMovingOp_def (χ : ℝ) (w : ℝ → ℝ → ℂ) (y s : ℝ) : airyMovingOp χ w y s =
    dt w y s + (χ : ℂ) * dxxx w y s + Complex.I * ((‖w y s‖ ^ 2 : ℝ) : ℂ) * w y s := by rfl
@[simp, grind =] theorem airyMovingOp_apply (χ : ℝ) (w : ℝ → ℝ → ℂ) (y s : ℝ) : airyMovingOp χ w
    y s = dt w y s + (χ : ℂ) * dxxx w y s + Complex.I * ((‖w y s‖ ^ 2 : ℝ) : ℂ) * w y s := by rfl
/-- Dispersion-removal identity reducing `movingHnlsOp γ χ (fromAiryGauge γ χ w)` to
`airyMovingOp`. -/
theorem movingHnlsOp_fromAiryGauge (hχ : χ ≠ 0)
    (hw_t : DifferentiableAt ℝ (Function.uncurry w) (ξ - gaugeD1 γ χ * τ, τ))
    (hw_x : ContDiffAt ℝ 3 (fun y ↦ w y τ) (ξ - gaugeD1 γ χ * τ)) :
    movingHnlsOp γ χ (fromAiryGauge γ χ w) ξ τ =
      Complex.I * gaugePhase γ χ ξ τ * airyMovingOp χ w (ξ - gaugeD1 γ χ * τ) τ := by
  rw [movingHnlsOp_apply, airyMovingOp_apply, dt_fromAiryGauge hw_t,
    dxx_fromAiryGauge (hw_x.of_le (by norm_num)), dxxx_fromAiryGauge hw_x,
    norm_fromAiryGauge, fromAiryGauge_apply]
  have hc2 := Complex.ofReal_eq_zero.2 (gauge_disp_dxx_cancel (γ := γ) hχ)
  have hc1 := Complex.ofReal_eq_zero.2 (gauge_disp_dx_cancel (γ := γ) hχ)
  have hc0 := Complex.ofReal_eq_zero.2 (gauge_disp_zero_cancel (γ := γ) hχ)
  push_cast at hc2 hc1 hc0; set y := ξ - gaugeD1 γ χ * τ; set P := gaugePhase γ χ ξ τ
  linear_combination (P * dxx w y τ) * hc2 + (Complex.I * P * dx w y τ) * hc1 + (P * w y τ) * hc0
    + (((gaugeD3 γ χ : ℂ) - (χ : ℂ) * (gaugeD2 γ χ : ℂ) ^ 3 - ((‖w y τ‖ ^ 2 : ℝ) : ℂ)) *
      P * w y τ + 3 * (χ : ℂ) * (gaugeD2 γ χ : ℂ) * P * dxx w y τ) * Complex.I_sq
theorem movingHnlsOp_fromAiryGauge_eq_zero_iff (hχ : χ ≠ 0)
    (hw_t : DifferentiableAt ℝ (Function.uncurry w) (ξ - gaugeD1 γ χ * τ, τ))
    (hw_x : ContDiffAt ℝ 3 (fun y ↦ w y τ) (ξ - gaugeD1 γ χ * τ)) : movingHnlsOp γ χ
    (fromAiryGauge γ χ w) ξ τ = 0 ↔ airyMovingOp χ w (ξ - gaugeD1 γ χ * τ) τ = 0 := by
  rw [movingHnlsOp_fromAiryGauge hχ hw_t hw_x]; simp [Complex.I_ne_zero]
theorem fromAiryGauge_zero (γ χ : ℝ) (w : ℝ → ℝ → ℂ) (ξ : ℝ) : fromAiryGauge γ χ w ξ 0 =
    Complex.exp (Complex.I * ((γ / (3 * χ) * ξ : ℝ) : ℂ)) * w ξ 0 := by
  simp [fromAiryGauge_apply, gaugePhase_apply, gaugeD2_apply]
theorem toAiryGauge_zero (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (y : ℝ) : toAiryGauge γ χ v y 0 =
    Complex.exp (-Complex.I * ((γ / (3 * χ) * y : ℝ) : ℂ)) * v y 0 := by
  rw [toAiryGauge_apply, star_gaugePhase]; simp [gaugeD2_apply]
/-- Witness at `γ = 3, χ = 2, y = π, v ≡ 1` showing `χ` is needed in `d₂ = γ/(3χ)` at `s = 0`. -/
theorem gauge_init_chi_erratum_counterexample : toAiryGauge 3 2 (fun _ _ ↦ 1) Real.pi 0 ≠
    Complex.exp (-Complex.I * ((3 / 3 * Real.pi : ℝ) : ℂ)) := by
  rw [toAiryGauge_zero, mul_one]; intro heq; have hre := congrArg Complex.re heq
  rw [show -Complex.I * (((3 : ℝ) / (3 * 2) * Real.pi : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) *
    Complex.I by push_cast; ring, show -Complex.I * (((3 : ℝ) / 3 * Real.pi : ℝ) : ℂ) =
    ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_neg, Real.cos_pi_div_two, Real.cos_pi]
    at hre; linarith
theorem fromAiryGauge_alpha (γ χ : ℝ) (α : ℝ → ℝ) (w : ℝ → ℝ → ℂ) (s : ℝ) : fromAiryGauge γ χ w
    (α s) s = gaugePhase γ χ (α s) s * w (gaugeAlpha γ χ α s) s := by rw [fromAiryGauge_apply,
  gaugeAlpha_apply]
theorem fromAiryGauge_beta (γ χ : ℝ) (β : ℝ → ℝ) (w : ℝ → ℝ → ℂ) (s : ℝ) : fromAiryGauge γ χ w
    (β s) s = gaugePhase γ χ (β s) s * w (gaugeBeta γ χ β s) s := by rw [fromAiryGauge_apply,
  gaugeBeta_apply]
theorem dx_fromAiryGauge_beta (hw : DifferentiableAt ℝ (fun y ↦ w y s) (gaugeBeta γ χ β s)) :
    dx (fromAiryGauge γ χ w) (β s) s = gaugePhase γ χ (β s) s * (Complex.I * (gaugeD2 γ χ : ℂ) *
      w (gaugeBeta γ χ β s) s + dx w (gaugeBeta γ χ β s) s) := by
  rw [dx_fromAiryGauge hw, ← gaugeBeta_apply]; ring
theorem toAiryGauge_gaugeAlpha (γ χ : ℝ) (α : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (s : ℝ) : toAiryGauge γ χ v
    (gaugeAlpha γ χ α s) s = star (gaugePhase γ χ (α s) s) * v (α s) s := by
  rw [toAiryGauge_apply, gaugeAlpha_apply, sub_add_cancel]
theorem toAiryGauge_gaugeBeta (γ χ : ℝ) (β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (s : ℝ) : toAiryGauge γ χ v
    (gaugeBeta γ χ β s) s = star (gaugePhase γ χ (β s) s) * v (β s) s := by
  rw [toAiryGauge_apply, gaugeBeta_apply, sub_add_cancel]
theorem dx_toAiryGauge_gaugeBeta (hv : DifferentiableAt ℝ (fun ξ ↦ v ξ s) (β s)) :
    dx (toAiryGauge γ χ v) (gaugeBeta γ χ β s) s = star (gaugePhase γ χ (β s) s) *
      (-Complex.I * (gaugeD2 γ χ : ℂ) * v (β s) s + dx v (β s) s) := by
  rw [dx_toAiryGauge (by simpa only [gaugeBeta_apply, sub_add_cancel] using hv),
    gaugeBeta_apply, sub_add_cancel]; ring
private lemma dx_fromAiryGauge_eq_of_zero (hw0 : w (ξ - gaugeD1 γ χ * s) s = 0) :
    dx (fromAiryGauge γ χ w) ξ s = gaugePhase γ χ ξ s * dx w (ξ - gaugeD1 γ χ * s) s := by
  set y₀ := ξ - gaugeD1 γ χ * s; by_cases hd : DifferentiableAt ℝ (fun y ↦ w y s) y₀
  · rw [dx_fromAiryGauge hd, hw0]; ring
  · have hnd : ¬ DifferentiableAt ℝ (fun ζ ↦ fromAiryGauge γ χ w ζ s) ξ := fun hg ↦ hd <| by
      have hg' : DifferentiableAt ℝ (fun ζ ↦ fromAiryGauge γ χ w ζ s) (y₀ - -(gaugeD1 γ χ * s)) :=
        by simpa only [sub_neg_eq_add, y₀, sub_add_cancel] using hg
      have hw' := (hasDerivAt_linPhase_shift (d := -gaugeD2 γ χ)
        (c₀ := -(gaugeD2 γ χ * gaugeD1 γ χ * s + gaugeD3 γ χ * s)) hg').differentiableAt
      exact ((fun_toAiryGauge_eq γ χ (fromAiryGauge γ χ w) s).symm ▸
        (funext fun y ↦ toAiryGauge_fromAiryGauge γ χ w y s)) ▸ hw'
    rw [dx_apply, dx_apply, deriv_zero_of_not_differentiableAt hnd,
      deriv_zero_of_not_differentiableAt hd, mul_zero]
/-- Homogeneous three-BC equivalence between `fromAiryGauge γ χ w` on `(α, β)` and `w`. -/
theorem hasMovingThreeBC_fromAiryGauge_iff : HasMovingThreeBC α β (fromAiryGauge γ χ w) T ↔
    HasMovingThreeBC (gaugeAlpha γ χ α) (gaugeBeta γ χ β) w T := by
  rw [hasMovingThreeBC_iff, hasMovingThreeBC_iff]; refine forall₂_congr fun s _ ↦ ?_
  have hpα := gaugePhase_ne_zero γ χ (α s) s; have hpβ := gaugePhase_ne_zero γ χ (β s) s
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨hwα, hwβ, hdwβ⟩ ↦ ?_⟩
  · rw [fromAiryGauge_alpha] at h1; rw [fromAiryGauge_beta] at h2
    have hwβ : w (gaugeBeta γ χ β s) s = 0 := (mul_eq_zero.1 h2).resolve_left hpβ
    rw [dx_fromAiryGauge_eq_of_zero hwβ] at h3
    exact ⟨(mul_eq_zero.1 h1).resolve_left hpα, hwβ, (mul_eq_zero.1 h3).resolve_left hpβ⟩
  · exact ⟨by rw [fromAiryGauge_alpha, hwα, mul_zero], by rw [fromAiryGauge_beta, hwβ, mul_zero],
      by rw [dx_fromAiryGauge_eq_of_zero hwβ, ← gaugeBeta_apply, hdwβ, mul_zero]⟩
end DispersionRemoval
section SobolevAndCylindrical
variable {α β : ℝ → ℝ} {γ χ x t s : ℝ} {w v u : ℝ → ℝ → ℂ}
private lemma measurePreserving_sub_right_Ioo (a b c : ℝ) : MeasurePreserving (fun x : ℝ ↦ x - c)
    (volume.restrict (Ioo a b)) (volume.restrict (Ioo (a - c) (b - c))) := by
  refine ⟨measurable_sub_const c, ?_⟩; ext t ht
  rw [Measure.map_apply (measurable_sub_const c) ht, Measure.restrict_apply ht,
    Measure.restrict_apply (measurable_sub_const c ht)]
  have hpre : (fun x : ℝ ↦ x - c) ⁻¹' t ∩ Ioo a b =
      (fun x : ℝ ↦ x - c) ⁻¹' (t ∩ Ioo (a - c) (b - c)) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioo, sub_lt_sub_iff_right]
  rw [hpre, ← Measure.map_apply (measurable_sub_const c) (ht.inter measurableSet_Ioo),
    (measurePreserving_sub_right (volume : Measure ℝ) c).map_eq]
private lemma memLp_two_linPhase_shift {a b d c₀ shift : ℝ} {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Ioo (a - shift) (b - shift)))) :
    MemLp (fun x ↦ linPhase d c₀ x * g (x - shift)) 2 (volume.restrict (Ioo a b)) := by
  have hg' := hg.comp_measurePreserving (measurePreserving_sub_right_Ioo a b shift)
  have hm : AEStronglyMeasurable (fun x ↦ linPhase d c₀ x * g (x - shift))
      (volume.restrict (Ioo a b)) :=
    ((contDiff_linPhase d c₀).continuous.aestronglyMeasurable).mul hg'.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simpa only [Function.comp_apply, norm_mul, norm_linPhase, one_mul] using
    (memLp_two_iff_integrable_sq_norm hg'.aestronglyMeasurable).1 hg'
theorem integral_norm_sq_fromAiryGauge (γ χ : ℝ) (α β : ℝ → ℝ) (w : ℝ → ℝ → ℂ) (s : ℝ) :
    (∫ ξ in α s..β s, ‖fromAiryGauge γ χ w ξ s‖ ^ 2) =
      ∫ y in gaugeAlpha γ χ α s..gaugeBeta γ χ β s, ‖w y s‖ ^ 2 := by
  simp only [norm_fromAiryGauge, gaugeAlpha_apply, gaugeBeta_apply]
  exact intervalIntegral.integral_comp_sub_right (fun y ↦ ‖w y s‖ ^ 2) (gaugeD1 γ χ * s)
theorem integral_norm_sq_toAiryGauge (γ χ : ℝ) (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (s : ℝ) :
    (∫ y in gaugeAlpha γ χ α s..gaugeBeta γ χ β s, ‖toAiryGauge γ χ v y s‖ ^ 2) =
      ∫ ξ in α s..β s, ‖v ξ s‖ ^ 2 := by simpa only [fromAiryGauge_comp_toAiryGauge] using
  (integral_norm_sq_fromAiryGauge γ χ α β (toAiryGauge γ χ v) s).symm
theorem integral_rpow_norm_sq_fromAiryGauge (γ χ : ℝ) (α β : ℝ → ℝ) (w : ℝ → ℝ → ℂ) (p T : ℝ) :
    (∫ s in (0 : ℝ)..T, (∫ ξ in α s..β s, ‖fromAiryGauge γ χ w ξ s‖ ^ 2) ^ (p / 2)) =
      ∫ s in (0 : ℝ)..T, (∫ y in gaugeAlpha γ χ α s..gaugeBeta γ χ β s, ‖w y s‖ ^ 2) ^ (p / 2) :=
  by simp only [integral_norm_sq_fromAiryGauge]
private lemma isInH1Interval_linPhase_shift {a b d c₀ shift : ℝ} {f : ℝ → ℂ}
    (hf : TauCeti.IsInH1Interval (a - shift) (b - shift) f) :
    TauCeti.IsInH1Interval a b (fun x ↦ linPhase d c₀ x * f (x - shift)) := by
  have hF_cont : ContinuousOn (fun x ↦ f (x - shift)) (Icc a b) := hf.continuousOn.comp
    (continuousOn_id.sub continuousOn_const) fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hW_cont := (contDiff_linPhase d c₀).continuous.continuousOn.mul hF_cont
  rcases le_or_gt b a with hba | hab
  · exact TauCeti.isInH1Interval_iff.2 ⟨hW_cont, 0, TauCeti.hasWeakLineDerivOn_zero.congr_ae
      (by simp [Ioo_eq_empty_of_le hba, EventuallyEq]), MemLp.zero⟩
  have hle : a - shift ≤ b - shift := sub_le_sub_right hab.le shift
  have hF_h1 : TauCeti.IsInH1Interval a b (fun x ↦ f (x - shift)) :=
    TauCeti.isInH1Interval_of_integral_eq_sub hF_cont
      (hf.memLp_deriv.comp_measurePreserving (measurePreserving_sub_right_Ioo a b shift))
      fun t ht ↦ by
        change (∫ s in a..t, deriv f (s - shift)) = _
        rw [intervalIntegral.integral_comp_sub_right (deriv f) shift]
        exact hf.integral_deriv_eq_sub ⟨le_rfl, hle⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set g : ℝ → ℂ := fun x ↦ Complex.I * (d : ℂ) * linPhase d c₀ x * f (x - shift) +
    linPhase d c₀ x * deriv f (x - shift)
  have hg_lp : MemLp g 2 (volume.restrict (Ioo a b)) :=
    (TauCeti.isInL2Interval_iff.1 (((TauCeti.isInL2Interval_of_continuousOn hW_cont).const_smul
      (Complex.I * (d : ℂ))).congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring))).add
      (memLp_two_linPhase_shift hf.memLp_deriv)
  have hdF_ae : ∀ᵐ r ∂volume.restrict (Ioo a b),
      deriv (fun x ↦ f (x - shift)) r = deriv f (r - shift) := by
    have hf_ae : ∀ᵐ y ∂volume.restrict (Ioo (a - shift) (b - shift)),
        HasDerivAt f (deriv f y) y := by
      rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards [hf.ae_hasDerivAt hle] with y hy hI
      exact hy (by rw [uIoc_of_le hle]; exact Ioo_subset_Ioc_self hI)
    filter_upwards [(measurePreserving_sub_right_Ioo a b shift).quasiMeasurePreserving.ae hf_ae]
      with r hr; simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_one, one_mul]
        using (HasDerivAt.scomp r hr (hasDerivAt_shift_sub shift r)).deriv
  refine TauCeti.isInH1Interval_of_integral_eq_sub hW_cont hg_lp fun t ht ↦ ?_
  have hF_at : TauCeti.IsInH1Interval a t (fun x ↦ f (x - shift)) :=
    TauCeti.isInH1Interval_of_integral_eq_sub (hF_cont.mono (Icc_subset_Icc_right ht.2.le))
      (hF_h1.memLp_deriv.mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
      fun r hr ↦ hF_h1.integral_deriv_eq_sub
        (left_mem_Icc.2 hab.le) ⟨hr.1.le, (hr.2.trans ht.2).le⟩
  have hΦ_at : TauCeti.IsInH1Interval a t (fun y ↦ star (linPhase d c₀ y)) :=
    (TauCeti.isInH1Interval_of_contDiff (a := a) (b := t)
      ((contDiff_linPhase d c₀).of_le le_top)).star
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star ht.1.le hF_at hΦ_at
  have hdΦ : ∀ r, star (deriv (fun y ↦ star (linPhase d c₀ y)) r) =
      Complex.I * (d : ℂ) * linPhase d c₀ r := fun r ↦ by
    rw [TauCeti.deriv_star_complex, star_star, (hasDerivAt_linPhase d c₀ r).deriv]
  have hi1' := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval ht.1.le
    (TauCeti.isInL2Interval_iff.2 hF_at.memLp_deriv) hΦ_at.isInL2Interval
  have hi1 : IntervalIntegrable (fun r ↦ deriv (fun x ↦ f (x - shift)) r * linPhase d c₀ r)
      volume a t := by simpa only [star_star] using hi1'
  have hi2 : IntervalIntegrable
      (fun r ↦ f (r - shift) * (Complex.I * (d : ℂ) * linPhase d c₀ r)) volume a t := by
    simpa only [hdΦ] using TauCeti.intervalIntegrable_mul_star_of_isInL2Interval ht.1.le
      hF_at.isInL2Interval (TauCeti.isInL2Interval_iff.2 hΦ_at.memLp_deriv)
  simp only [star_star, hdΦ] at hibp
  have hae_at : ∀ᵐ r ∂volume, r ∈ uIoc a t →
      f (r - shift) * (Complex.I * (d : ℂ) * linPhase d c₀ r) +
        deriv (fun x ↦ f (x - shift)) r * linPhase d c₀ r = g r := by
    rw [uIoc_of_le ht.1.le, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)
      hdF_ae] with r hr; simp only [g, hr]; ring
  rw [← intervalIntegral.integral_congr_ae hae_at, intervalIntegral.integral_add hi2 hi1]
  linear_combination hibp
/-- Spatial `H¹` (`TauCeti.IsInH1Interval`) equivalence under `fromAiryGauge`. -/
theorem isInH1Interval_fromAiryGauge_iff :
    TauCeti.IsInH1Interval (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s) ↔
      TauCeti.IsInH1Interval (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s) := by
  refine ⟨fun hv ↦ ?_, fun hw ↦ isInH1Interval_linPhase_shift
    (d := gaugeD2 γ χ) (c₀ := gaugeD3 γ χ * s) (shift := gaugeD1 γ χ * s) hw⟩
  have h := isInH1Interval_linPhase_shift (a := gaugeAlpha γ χ α s) (b := gaugeBeta γ χ β s)
    (d := -gaugeD2 γ χ) (c₀ := -(gaugeD2 γ χ * gaugeD1 γ χ * s + gaugeD3 γ χ * s))
    (shift := -(gaugeD1 γ χ * s))
    (by simpa only [gaugeAlpha_apply, gaugeBeta_apply, sub_neg_eq_add, sub_add_cancel] using hv)
  simpa only [← fun_toAiryGauge_eq, toAiryGauge_fromAiryGauge] using h
/-- Squared `H¹(a, b; ℂ)` norm `(∫ x in a..b, ‖f x‖ ^ 2) + ∫ x in a..b, ‖deriv f x‖ ^ 2`. -/
noncomputable def h1IntervalSqNorm (a b : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ x in a..b, ‖f x‖ ^ 2) + ∫ x in a..b, ‖deriv f x‖ ^ 2
theorem h1IntervalSqNorm_def (a b : ℝ) (f : ℝ → ℂ) :
    h1IntervalSqNorm a b f = (∫ x in a..b, ‖f x‖ ^ 2) + ∫ x in a..b, ‖deriv f x‖ ^ 2 := by rfl
@[simp, grind =] theorem h1IntervalSqNorm_apply (a b : ℝ) (f : ℝ → ℂ) :
    h1IntervalSqNorm a b f = (∫ x in a..b, ‖f x‖ ^ 2) + ∫ x in a..b, ‖deriv f x‖ ^ 2 := by rfl
/-- Explicit `H¹` Sobolev bicontinuity constant `2 + 2 |d₂|²` in `|gaugeD2 γ χ|`. -/
noncomputable def gaugeH1Const (γ χ : ℝ) : ℝ := 2 + 2 * |gaugeD2 γ χ| ^ 2
theorem gaugeH1Const_def (γ χ : ℝ) : gaugeH1Const γ χ = 2 + 2 * |gaugeD2 γ χ| ^ 2 := by rfl
@[simp, grind =] theorem gaugeH1Const_apply (γ χ : ℝ) :
    gaugeH1Const γ χ = 2 + 2 * |gaugeD2 γ χ| ^ 2 := by rfl
theorem gaugeH1Const_pos (γ χ : ℝ) : 0 < gaugeH1Const γ χ := by
  rw [gaugeH1Const_apply]; positivity
/-- Squared `H²(a, b; ℂ)` norm summing `L²` norms of `f`, `deriv f`, and `iteratedDeriv 2 f`. -/
noncomputable def h2IntervalSqNorm (a b : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ x in a..b, ‖f x‖ ^ 2) + (∫ x in a..b, ‖deriv f x‖ ^ 2) +
    ∫ x in a..b, ‖iteratedDeriv 2 f x‖ ^ 2
theorem h2IntervalSqNorm_def (a b : ℝ) (f : ℝ → ℂ) : h2IntervalSqNorm a b f = (∫ x in a..b,
    ‖f x‖ ^ 2) + (∫ x in a..b, ‖deriv f x‖ ^ 2) + ∫ x in a..b, ‖iteratedDeriv 2 f x‖ ^ 2 := by rfl
@[simp, grind =] theorem h2IntervalSqNorm_apply (a b : ℝ) (f : ℝ → ℂ) : h2IntervalSqNorm a b f =
    (∫ x in a..b, ‖f x‖ ^ 2) + (∫ x in a..b, ‖deriv f x‖ ^ 2) +
      ∫ x in a..b, ‖iteratedDeriv 2 f x‖ ^ 2 := by rfl
/-- Explicit `H²` Sobolev bicontinuity constant `3 + 12 |d₂|² + 3 |d₂|⁴` in `|gaugeD2 γ χ|`. -/
noncomputable def gaugeH2Const (γ χ : ℝ) : ℝ := 3 + 12 * |gaugeD2 γ χ| ^ 2 + 3 * |gaugeD2 γ χ| ^ 4
theorem gaugeH2Const_def (γ χ : ℝ) : gaugeH2Const γ χ =
    3 + 12 * |gaugeD2 γ χ| ^ 2 + 3 * |gaugeD2 γ χ| ^ 4 := by rfl
@[simp, grind =] theorem gaugeH2Const_apply (γ χ : ℝ) : gaugeH2Const γ χ =
    3 + 12 * |gaugeD2 γ χ| ^ 2 + 3 * |gaugeD2 γ χ| ^ 4 := by rfl
theorem gaugeH2Const_pos (γ χ : ℝ) : 0 < gaugeH2Const γ χ := by
  rw [gaugeH2Const_apply]; positivity
private lemma norm_sq_linPhase_deriv_le (d c₀ x : ℝ) (u u' : ℂ) :
    ‖Complex.I * (d : ℂ) * linPhase d c₀ x * u + linPhase d c₀ x * u'‖ ^ 2 ≤
      2 * |d| ^ 2 * ‖u‖ ^ 2 + 2 * ‖u'‖ ^ 2 := by
  have htri := norm_add_le (Complex.I * (d : ℂ) * linPhase d c₀ x * u) (linPhase d c₀ x * u')
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, norm_linPhase,
    one_mul] at htri
  nlinarith [sq_nonneg (|d| * ‖u‖ - ‖u'‖), mul_self_le_mul_self (norm_nonneg _) htri]
private lemma intervalIntegrable_norm_sq_shift {a b shift : ℝ} {g : ℝ → ℂ} (hab : a ≤ b)
    (hg : MemLp g 2 (volume.restrict (Ioo (a - shift) (b - shift)))) :
    IntervalIntegrable (fun x ↦ ‖g (x - shift)‖ ^ 2) volume a b :=
  have hm := hg.comp_measurePreserving (measurePreserving_sub_right_Ioo a b shift)
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm)
private lemma h1IntervalSqNorm_linPhase_shift_le {a b d c₀ shift : ℝ} {f : ℝ → ℂ} (hab : a ≤ b)
    (hf : TauCeti.IsInH1Interval (a - shift) (b - shift) f) :
    h1IntervalSqNorm a b (fun x ↦ linPhase d c₀ x * f (x - shift)) ≤
      (2 + 2 * |d| ^ 2) * h1IntervalSqNorm (a - shift) (b - shift) f := by
  rcases hab.eq_or_lt with rfl | _; · simp [h1IntervalSqNorm_apply]
  have hle : a - shift ≤ b - shift := sub_le_sub_right hab shift
  have hW := isInH1Interval_linPhase_shift (d := d) (c₀ := c₀) hf
  have hae : (fun x ↦ ‖deriv (fun z ↦ linPhase d c₀ z * f (z - shift)) x‖ ^ 2) ≤ᵐ[
      volume.restrict (Icc a b)]
      fun x ↦ 2 * |d| ^ 2 * ‖f (x - shift)‖ ^ 2 + 2 * ‖deriv f (x - shift)‖ ^ 2 := by
    rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hf_ae : ∀ᵐ y ∂volume.restrict (Ioo (a - shift) (b - shift)), DifferentiableAt ℝ f y := by
      rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards [hf.ae_hasDerivAt hle] with y hy hI
      exact (hy (by rw [uIoc_of_le hle]; exact Ioo_subset_Ioc_self hI)).differentiableAt
    filter_upwards [(measurePreserving_sub_right_Ioo a b shift).quasiMeasurePreserving.ae hf_ae]
      with x hx; rw [deriv_linPhase_shift hx]; exact norm_sq_linPhase_deriv_le d c₀ x _ _
  have hi_lhs := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
    ((memLp_two_iff_integrable_sq_norm hW.memLp_deriv.aestronglyMeasurable).1 hW.memLp_deriv)
  have hi_f0s := intervalIntegrable_norm_sq_shift hab
    (TauCeti.isInL2Interval_iff.1 hf.isInL2Interval)
  have hi_f1s := intervalIntegrable_norm_sq_shift hab hf.memLp_deriv
  have hmono := intervalIntegral.integral_mono_ae_restrict hab hi_lhs
    ((hi_f0s.const_mul (2 * |d| ^ 2)).add (hi_f1s.const_mul 2)) hae
  rw [intervalIntegral.integral_add (hi_f0s.const_mul _) (hi_f1s.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun y ↦ ‖f y‖ ^ 2) shift,
    intervalIntegral.integral_comp_sub_right (fun y ↦ ‖deriv f y‖ ^ 2) shift] at hmono
  have hl2 : (∫ x in a..b, ‖linPhase d c₀ x * f (x - shift)‖ ^ 2) =
      ∫ y in a - shift..b - shift, ‖f y‖ ^ 2 := by
    simp only [norm_mul, norm_linPhase, one_mul]
    exact intervalIntegral.integral_comp_sub_right (fun y ↦ ‖f y‖ ^ 2) shift
  rw [h1IntervalSqNorm_apply, h1IntervalSqNorm_apply, hl2]; nlinarith [sq_nonneg |d|,
    intervalIntegral.integral_nonneg (μ := volume) hle fun x _ ↦ sq_nonneg ‖f x‖,
    intervalIntegral.integral_nonneg (μ := volume) hle fun x _ ↦ sq_nonneg ‖deriv f x‖]
theorem h1IntervalSqNorm_fromAiryGauge_le (hab : α s ≤ β s)
    (hw : TauCeti.IsInH1Interval (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) :
    h1IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s) ≤ gaugeH1Const γ χ *
      h1IntervalSqNorm (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s) :=
  h1IntervalSqNorm_linPhase_shift_le hab hw
theorem h1IntervalSqNorm_toAiryGauge_le (hab : α s ≤ β s)
    (hv : TauCeti.IsInH1Interval (α s) (β s) (fun ξ ↦ v ξ s)) :
    h1IntervalSqNorm (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ toAiryGauge γ χ v y s) ≤
      gaugeH1Const γ χ * h1IntervalSqNorm (α s) (β s) (fun ξ ↦ v ξ s) := by
  have h := h1IntervalSqNorm_linPhase_shift_le (a := gaugeAlpha γ χ α s) (b := gaugeBeta γ χ β s)
    (d := -gaugeD2 γ χ) (c₀ := -(gaugeD2 γ χ * gaugeD1 γ χ * s + gaugeD3 γ χ * s))
    (shift := -(gaugeD1 γ χ * s)) (by simp only [gaugeAlpha_apply, gaugeBeta_apply]; linarith)
    (by simpa only [gaugeAlpha_apply, gaugeBeta_apply, sub_neg_eq_add, sub_add_cancel] using hv)
  rw [← fun_toAiryGauge_eq] at h; simpa only [abs_neg, gaugeAlpha_apply, gaugeBeta_apply,
    sub_neg_eq_add, sub_add_cancel, gaugeH1Const_apply] using h
theorem h1IntervalSqNorm_le_fromAiryGauge (hab : α s ≤ β s)
    (hw : TauCeti.IsInH1Interval (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) :
    h1IntervalSqNorm (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s) ≤ gaugeH1Const γ χ *
      h1IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s) := by
  have h := h1IntervalSqNorm_toAiryGauge_le (γ := γ) (χ := χ) hab
    (isInH1Interval_fromAiryGauge_iff.2 hw)
  simpa only [toAiryGauge_comp_fromAiryGauge] using h
private lemma h1IntervalSqNorm_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) :
    0 ≤ h1IntervalSqNorm a b f :=
  add_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
/-- Time-integrated `L^p([0, T]; H¹)` upper bound under `fromAiryGauge` for `0 ≤ p`, `0 ≤ T`. -/
theorem integral_rpow_h1IntervalSqNorm_fromAiryGauge_le {p T : ℝ} (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hab : ∀ s ∈ Icc 0 T, α s ≤ β s)
    (hw : ∀ s ∈ Icc 0 T,
      TauCeti.IsInH1Interval (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s))
    (hiL : IntervalIntegrable
      (fun s ↦ (h1IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s)) ^ (p / 2))
      volume 0 T)
    (hiR : IntervalIntegrable (fun s ↦ (h1IntervalSqNorm
      (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) ^ (p / 2)) volume 0 T) :
    (∫ s in (0 : ℝ)..T,
      (h1IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s)) ^ (p / 2)) ≤
      (gaugeH1Const γ χ) ^ (p / 2) * ∫ s in (0 : ℝ)..T, (h1IntervalSqNorm
        (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) ^ (p / 2) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT hiL (hiR.const_mul _) fun s hs ↦ ?_
  have hle := h1IntervalSqNorm_fromAiryGauge_le (γ := γ) (χ := χ) (hab s hs) (hw s hs)
  have hsub : gaugeAlpha γ χ α s ≤ gaugeBeta γ χ β s := by
    simp only [gaugeAlpha_apply, gaugeBeta_apply]; linarith [hab s hs]
  have hrp := Real.rpow_le_rpow (h1IntervalSqNorm_nonneg (hab s hs) _) hle
    (div_nonneg hp zero_le_two)
  exact hrp.trans_eq (Real.mul_rpow (gaugeH1Const_pos γ χ).le (h1IntervalSqNorm_nonneg hsub _))
/-- Reverse time-integrated `L^p([0, T]; H¹)` bound under `fromAiryGauge` for `0 ≤ p`, `0 ≤ T`. -/
theorem integral_rpow_h1IntervalSqNorm_le_fromAiryGauge {p T : ℝ} (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hab : ∀ s ∈ Icc 0 T, α s ≤ β s)
    (hw : ∀ s ∈ Icc 0 T,
      TauCeti.IsInH1Interval (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s))
    (hiL : IntervalIntegrable (fun s ↦ (h1IntervalSqNorm
      (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) ^ (p / 2)) volume 0 T)
    (hiR : IntervalIntegrable
      (fun s ↦ (h1IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s)) ^ (p / 2))
      volume 0 T) :
    (∫ s in (0 : ℝ)..T, (h1IntervalSqNorm
      (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) ^ (p / 2)) ≤
      (gaugeH1Const γ χ) ^ (p / 2) * ∫ s in (0 : ℝ)..T,
        (h1IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s)) ^ (p / 2) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT hiL (hiR.const_mul _) fun s hs ↦ ?_
  have hle := h1IntervalSqNorm_le_fromAiryGauge (γ := γ) (χ := χ) (hab s hs) (hw s hs)
  have hsub : gaugeAlpha γ χ α s ≤ gaugeBeta γ χ β s := by
    simp only [gaugeAlpha_apply, gaugeBeta_apply]; linarith [hab s hs]
  have hrp := Real.rpow_le_rpow (h1IntervalSqNorm_nonneg hsub _) hle (div_nonneg hp zero_le_two)
  exact hrp.trans_eq
    (Real.mul_rpow (gaugeH1Const_pos γ χ).le (h1IntervalSqNorm_nonneg (hab s hs) _))
private lemma h2IntervalSqNorm_linPhase_shift_le {a b d c₀ shift : ℝ} {f : ℝ → ℂ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) : h2IntervalSqNorm a b (fun x ↦ linPhase d c₀ x * f (x - shift)) ≤
      (3 + 12 * |d| ^ 2 + 3 * |d| ^ 4) * h2IntervalSqNorm (a - shift) (b - shift) f := by
  set W : ℝ → ℂ := fun x ↦ linPhase d c₀ x * f (x - shift); have hle : a - shift ≤ b - shift :=
    sub_le_sub_right hab shift
  have hW_cd : ContDiff ℝ 2 W :=
    ((contDiff_linPhase d c₀).of_le le_top).mul (hf.comp (contDiff_id.sub contDiff_const))
  have hpt2 : ∀ x ∈ Icc a b, ‖iteratedDeriv 2 W x‖ ^ 2 ≤ 3 * |d| ^ 4 * ‖f (x - shift)‖ ^ 2 +
      12 * |d| ^ 2 * ‖deriv f (x - shift)‖ ^ 2 + 3 * ‖iteratedDeriv 2 f (x - shift)‖ ^ 2 := by
    intro x _; rw [iteratedDeriv_two_linPhase_shift hf.contDiffAt]
    set T1 : ℂ := -((d : ℂ) ^ 2) * linPhase d c₀ x * f (x - shift)
    set T2 : ℂ := 2 * Complex.I * (d : ℂ) * linPhase d c₀ x * deriv f (x - shift)
    set T3 : ℂ := linPhase d c₀ x * iteratedDeriv 2 f (x - shift)
    have htri : ‖T1 + T2 + T3‖ ≤ |d| ^ 2 * ‖f (x - shift)‖ + 2 * |d| * ‖deriv f (x - shift)‖ +
        ‖iteratedDeriv 2 f (x - shift)‖ := by
      have h123 := (norm_add_le (T1 + T2) T3).trans (add_le_add (norm_add_le T1 T2) le_rfl)
      simpa [T1, T2, T3, Complex.norm_real, Real.norm_eq_abs, norm_linPhase] using h123
    nlinarith [sq_nonneg (|d| ^ 2 * ‖f (x - shift)‖ - 2 * |d| * ‖deriv f (x - shift)‖),
      sq_nonneg (|d| ^ 2 * ‖f (x - shift)‖ - ‖iteratedDeriv 2 f (x - shift)‖),
      sq_nonneg (2 * |d| * ‖deriv f (x - shift)‖ - ‖iteratedDeriv 2 f (x - shift)‖),
      mul_self_le_mul_self (norm_nonneg (T1 + T2 + T3)) htri]
  have hsub_c : Continuous (fun x : ℝ ↦ x - shift) := continuous_id.sub continuous_const
  have hi0 : IntervalIntegrable (fun x ↦ ‖f (x - shift)‖ ^ 2) volume a b :=
    ((hf.continuous.comp hsub_c).norm.pow 2).intervalIntegrable a b
  have hi1 : IntervalIntegrable (fun x ↦ ‖deriv f (x - shift)‖ ^ 2) volume a b :=
    (((hf.continuous_deriv (by norm_num)).comp hsub_c).norm.pow 2).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x ↦ ‖iteratedDeriv 2 f (x - shift)‖ ^ 2) volume a b :=
    (((hf.continuous_iteratedDeriv' 2).comp hsub_c).norm.pow 2).intervalIntegrable a b
  set I0 := ∫ y in a - shift..b - shift, ‖f y‖ ^ 2; set I1 := ∫ y in a - shift..b - shift,
    ‖deriv f y‖ ^ 2; set I2 := ∫ y in a - shift..b - shift, ‖iteratedDeriv 2 f y‖ ^ 2
  have hm2 : ∫ x in a..b, ‖iteratedDeriv 2 W x‖ ^ 2 ≤ 3 * |d| ^ 4 * I0 + 12 * |d| ^ 2 * I1 +
      3 * I2 := by
    have h := intervalIntegral.integral_mono_on hab
      (((hW_cd.continuous_iteratedDeriv' 2).norm.pow 2).intervalIntegrable a b)
      (((hi0.const_mul _).add (hi1.const_mul _)).add (hi2.const_mul _)) hpt2
    rwa [intervalIntegral.integral_add ((hi0.const_mul _).add (hi1.const_mul _))
        (hi2.const_mul _), intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
        (fun y ↦ ‖f y‖ ^ 2) shift, intervalIntegral.integral_comp_sub_right
        (fun y ↦ ‖deriv f y‖ ^ 2) shift, intervalIntegral.integral_comp_sub_right
        (fun y ↦ ‖iteratedDeriv 2 f y‖ ^ 2) shift] at h
  have hh1 : (∫ x in a..b, ‖W x‖ ^ 2) + ∫ x in a..b, ‖deriv W x‖ ^ 2 ≤ (2 + 2 * |d| ^ 2) *
      (I0 + I1) := by
    have h := h1IntervalSqNorm_linPhase_shift_le (d := d) (c₀ := c₀) (shift := shift) hab
      (TauCeti.isInH1Interval_of_contDiff (hf.of_le (by norm_num)))
    simpa only [h1IntervalSqNorm_apply] using h
  have hI0 := intervalIntegral.integral_nonneg (μ := volume) hle fun y _ ↦ sq_nonneg ‖f y‖
  have hI1 := intervalIntegral.integral_nonneg (μ := volume) hle fun y _ ↦ sq_nonneg ‖deriv f y‖
  have hI2 := intervalIntegral.integral_nonneg (μ := volume) hle fun y _ ↦ sq_nonneg
    ‖iteratedDeriv 2 f y‖
  rw [h2IntervalSqNorm_apply, h2IntervalSqNorm_apply]
  change (∫ x in a..b, ‖W x‖ ^ 2) + (∫ x in a..b, ‖deriv W x‖ ^ 2) +
      (∫ x in a..b, ‖iteratedDeriv 2 W x‖ ^ 2) ≤ (3 + 12 * |d| ^ 2 + 3 * |d| ^ 4) * (I0 + I1 + I2)
  nlinarith [sq_nonneg |d|, sq_nonneg (|d| ^ 2 - 1), mul_nonneg (sq_nonneg |d|) hI0,
    mul_nonneg (sq_nonneg |d|) hI1, mul_nonneg (sq_nonneg (|d| ^ 2 - 1)) hI1,
    mul_nonneg (sq_nonneg (|d| ^ 2)) hI2, mul_nonneg (sq_nonneg |d|)
      (mul_nonneg (sq_nonneg |d|) hI2)]
theorem h2IntervalSqNorm_fromAiryGauge_le (hab : α s ≤ β s) (hw : ContDiff ℝ 2 (fun y ↦ w y s)) :
    h2IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s) ≤ gaugeH2Const γ χ *
      h2IntervalSqNorm (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s) :=
  h2IntervalSqNorm_linPhase_shift_le hab hw
theorem h2IntervalSqNorm_toAiryGauge_le (hab : α s ≤ β s) (hv : ContDiff ℝ 2 (fun ξ ↦ v ξ s)) :
    h2IntervalSqNorm (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ toAiryGauge γ χ v y s) ≤
      gaugeH2Const γ χ * h2IntervalSqNorm (α s) (β s) (fun ξ ↦ v ξ s) := by
  have h := h2IntervalSqNorm_linPhase_shift_le (a := gaugeAlpha γ χ α s) (b := gaugeBeta γ χ β s)
    (d := -gaugeD2 γ χ) (c₀ := -(gaugeD2 γ χ * gaugeD1 γ χ * s + gaugeD3 γ χ * s))
    (shift := -(gaugeD1 γ χ * s)) (by simp only [gaugeAlpha_apply, gaugeBeta_apply]; linarith)
    (by simpa only [gaugeAlpha_apply, gaugeBeta_apply, sub_neg_eq_add, sub_add_cancel] using hv)
  rw [← fun_toAiryGauge_eq] at h; simpa only [abs_neg, gaugeAlpha_apply, gaugeBeta_apply,
    sub_neg_eq_add, sub_add_cancel, gaugeH2Const_apply] using h
theorem h2IntervalSqNorm_le_fromAiryGauge (hab : α s ≤ β s) (hw : ContDiff ℝ 2 (fun y ↦ w y s)) :
    h2IntervalSqNorm (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s) ≤ gaugeH2Const γ χ *
      h2IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s) := by
  have hv : ContDiff ℝ 2 (fun ξ ↦ fromAiryGauge γ χ w ξ s) := ((contDiff_linPhase (gaugeD2 γ χ)
    (gaugeD3 γ χ * s)).of_le le_top).mul (hw.comp (contDiff_id.sub contDiff_const))
  simpa only [toAiryGauge_comp_fromAiryGauge] using h2IntervalSqNorm_toAiryGauge_le
    (γ := γ) (χ := χ) hab hv
private lemma h2IntervalSqNorm_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) :
    0 ≤ h2IntervalSqNorm a b f :=
  add_nonneg (h1IntervalSqNorm_nonneg hab f)
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
/-- Time-integrated `L^p([0, T]; H²)` upper bound under `fromAiryGauge` on `ContDiff ℝ 2` slices. -/
theorem integral_rpow_h2IntervalSqNorm_fromAiryGauge_le {p T : ℝ} (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hab : ∀ s ∈ Icc 0 T, α s ≤ β s) (hw : ∀ s ∈ Icc 0 T, ContDiff ℝ 2 (fun y ↦ w y s))
    (hiL : IntervalIntegrable
      (fun s ↦ (h2IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s)) ^ (p / 2))
      volume 0 T)
    (hiR : IntervalIntegrable (fun s ↦ (h2IntervalSqNorm
      (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) ^ (p / 2)) volume 0 T) :
    (∫ s in (0 : ℝ)..T,
      (h2IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s)) ^ (p / 2)) ≤
      (gaugeH2Const γ χ) ^ (p / 2) * ∫ s in (0 : ℝ)..T, (h2IntervalSqNorm
        (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) ^ (p / 2) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT hiL (hiR.const_mul _) fun s hs ↦ ?_
  have hle := h2IntervalSqNorm_fromAiryGauge_le (γ := γ) (χ := χ) (hab s hs) (hw s hs)
  have hsub : gaugeAlpha γ χ α s ≤ gaugeBeta γ χ β s := by
    simp only [gaugeAlpha_apply, gaugeBeta_apply]; linarith [hab s hs]
  have hrp := Real.rpow_le_rpow (h2IntervalSqNorm_nonneg (hab s hs) _) hle
    (div_nonneg hp zero_le_two)
  exact hrp.trans_eq (Real.mul_rpow (gaugeH2Const_pos γ χ).le (h2IntervalSqNorm_nonneg hsub _))
/-- Reverse time-integrated `L^p([0, T]; H²)` bound under `fromAiryGauge` on
`ContDiff ℝ 2` slices. -/
theorem integral_rpow_h2IntervalSqNorm_le_fromAiryGauge {p T : ℝ} (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hab : ∀ s ∈ Icc 0 T, α s ≤ β s) (hw : ∀ s ∈ Icc 0 T, ContDiff ℝ 2 (fun y ↦ w y s))
    (hiL : IntervalIntegrable (fun s ↦ (h2IntervalSqNorm
      (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) ^ (p / 2)) volume 0 T)
    (hiR : IntervalIntegrable
      (fun s ↦ (h2IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s)) ^ (p / 2))
      volume 0 T) :
    (∫ s in (0 : ℝ)..T, (h2IntervalSqNorm
      (gaugeAlpha γ χ α s) (gaugeBeta γ χ β s) (fun y ↦ w y s)) ^ (p / 2)) ≤
      (gaugeH2Const γ χ) ^ (p / 2) * ∫ s in (0 : ℝ)..T,
        (h2IntervalSqNorm (α s) (β s) (fun ξ ↦ fromAiryGauge γ χ w ξ s)) ^ (p / 2) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT hiL (hiR.const_mul _) fun s hs ↦ ?_
  have hle := h2IntervalSqNorm_le_fromAiryGauge (γ := γ) (χ := χ) (hab s hs) (hw s hs)
  have hsub : gaugeAlpha γ χ α s ≤ gaugeBeta γ χ β s := by
    simp only [gaugeAlpha_apply, gaugeBeta_apply]; linarith [hab s hs]
  have hrp := Real.rpow_le_rpow (h2IntervalSqNorm_nonneg hsub _) hle (div_nonneg hp zero_le_two)
  exact hrp.trans_eq
    (Real.mul_rpow (gaugeH2Const_pos γ χ).le (h2IntervalSqNorm_nonneg (hab s hs) _))
theorem pullbackMoving_fromAiryGauge (γ χ : ℝ) (α β : ℝ → ℝ) (w : ℝ → ℝ → ℂ) (x t : ℝ) :
    pullbackMoving α β (fromAiryGauge γ χ w) x t = gaugePhase γ χ (α t + (β t - α t) * x) t *
      pullbackMoving (gaugeAlpha γ χ α) (gaugeBeta γ χ β) w x t := by
  simp only [pullbackMoving_apply, fromAiryGauge_apply, gaugeAlpha_apply, gaugeBeta_apply]
  congr 2; ring
/-- Cylindrical complex Airy operator `u_t + χ B(t) u_{xxx} - i I(x, t) u_x + i |u|² u`. -/
noncomputable def airyCylOp (α β : ℝ → ℝ) (χ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  dt u x t + (χ : ℂ) * (coeffB α β t : ℂ) * dxxx u x t -
    Complex.I * coeffI α β x t * dx u x t + Complex.I * ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t
theorem airyCylOp_def (α β : ℝ → ℝ) (χ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : airyCylOp α β χ u x t =
    dt u x t + (χ : ℂ) * (coeffB α β t : ℂ) * dxxx u x t - Complex.I * coeffI α β x t * dx u x t
      + Complex.I * ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t := by rfl
@[simp, grind =] theorem airyCylOp_apply (α β : ℝ → ℝ) (χ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    airyCylOp α β χ u x t = dt u x t + (χ : ℂ) * (coeffB α β t : ℂ) * dxxx u x t -
      Complex.I * coeffI α β x t * dx u x t +
        Complex.I * ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t := by rfl
theorem I_mul_airyCylOp_eq_hnlsOp_zero (α β : ℝ → ℝ) (χ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    Complex.I * airyCylOp α β χ u x t = hnlsOp α β 0 χ u x t := by
  rw [airyCylOp_apply, hnlsOp_apply, Complex.ofReal_zero, zero_mul, zero_mul, add_zero]
  linear_combination (-coeffI α β x t * dx u x t + ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t) * Complex.I_sq
theorem airyCylOp_eq_zero_iff_rhs : airyCylOp α β χ u x t = 0 ↔ dt u x t + (χ : ℂ) *
    (coeffB α β t : ℂ) * dxxx u x t - Complex.I * coeffI α β x t * dx u x t =
      -Complex.I * ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t := by
  rw [airyCylOp_apply]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
/-- Pullback identity reducing `airyMovingOp χ w` on `(α̃, β̃)` to `airyCylOp` on `(0, 1)`. -/
theorem airyMovingOp_eq_airyCylOp_pullbackMoving (hw : DifferentiableAt ℝ (Function.uncurry w)
      (gaugeAlpha γ χ α t + (gaugeBeta γ χ β t - gaugeAlpha γ χ α t) * x, t))
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hne : β t - α t ≠ 0) :
    airyMovingOp χ w (gaugeAlpha γ χ α t + (gaugeBeta γ χ β t - gaugeAlpha γ χ α t) * x) t =
      airyCylOp (gaugeAlpha γ χ α) (gaugeBeta γ χ β) χ
        (pullbackMoving (gaugeAlpha γ χ α) (gaugeBeta γ χ β) w) x t := by
  set α' := gaugeAlpha γ χ α; set β' := gaugeBeta γ χ β
  have hα' : DifferentiableAt ℝ α' t := hα.sub (differentiableAt_id.const_mul (gaugeD1 γ χ))
  have hβ' : DifferentiableAt ℝ β' t := hβ.sub (differentiableAt_id.const_mul (gaugeD1 γ χ))
  have hne' : β' t - α' t ≠ 0 := by rwa [gaugeBeta_sub_gaugeAlpha]
  rw [airyMovingOp_apply, airyCylOp_apply, dt_eq_dt_pullbackMoving_add hw hα' hβ' hne',
    dxxx_eq_dxxx_pullbackMoving_mul_coeffB hne', coeffI_apply, pullbackMoving_apply]
  linear_combination ((coeffL α' β' x t : ℂ) * dx (pullbackMoving α' β' w) x t) * Complex.I_sq
theorem movingHnlsOp_fromAiryGauge_eq_cyl (hχ : χ ≠ 0)
    (hw_t : DifferentiableAt ℝ (Function.uncurry w)
      (gaugeAlpha γ χ α t + (gaugeBeta γ χ β t - gaugeAlpha γ χ α t) * x, t))
    (hw_x : ContDiffAt ℝ 3 (fun y ↦ w y t)
      (gaugeAlpha γ χ α t + (gaugeBeta γ χ β t - gaugeAlpha γ χ α t) * x))
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hne : β t - α t ≠ 0) :
    movingHnlsOp γ χ (fromAiryGauge γ χ w) (α t + (β t - α t) * x) t =
      Complex.I * gaugePhase γ χ (α t + (β t - α t) * x) t *
        airyCylOp (gaugeAlpha γ χ α) (gaugeBeta γ χ β) χ
          (pullbackMoving (gaugeAlpha γ χ α) (gaugeBeta γ χ β) w) x t := by
  have hy : α t + (β t - α t) * x - gaugeD1 γ χ * t = gaugeAlpha γ χ α t +
      (gaugeBeta γ χ β t - gaugeAlpha γ χ α t) * x := by
    simp only [gaugeAlpha_apply, gaugeBeta_apply]; ring
  rw [movingHnlsOp_fromAiryGauge hχ (hy.symm ▸ hw_t) (hy.symm ▸ hw_x), hy,
    airyMovingOp_eq_airyCylOp_pullbackMoving hw_t hα hβ hne]
/-- Witness on `(α, β) = (0, 1)` with `w(y, s) = e^{-i s}` verifying `-i |u|² u ≠ +|u|² u`. -/
theorem airyCylOp_nonlinear_sign_erratum_counterexample :
    let α : ℝ → ℝ := fun _ ↦ 0; let β : ℝ → ℝ := fun _ ↦ 1
    let w : ℝ → ℝ → ℂ := fun _ s ↦ Complex.exp (-Complex.I * (s : ℂ))
    let u := pullbackMoving α β w
    IsBoundedMovingWidth α β 1 1 ∧ (∀ y s, airyMovingOp 1 w y s = 0) ∧
      (∀ x t, airyCylOp α β 1 u x t = 0) ∧
      dt u (1 / 2) 0 + (1 : ℂ) * (coeffB α β 0 : ℂ) * dxxx u (1 / 2) 0 -
        Complex.I * coeffI α β (1 / 2) 0 * dx u (1 / 2) 0 ≠
          ((‖u (1 / 2) 0‖ ^ 2 : ℝ) : ℂ) * u (1 / 2) 0 := by
  dsimp only
  rw [show (fun (_ : ℝ) (s : ℝ) ↦ Complex.exp (-Complex.I * (s : ℂ))) =
    fun _ s ↦ linPhase (-1) 0 s by ext _ s; rw [linPhase]; congr 1; push_cast; ring]
  set w : ℝ → ℝ → ℂ := fun _ s ↦ linPhase (-1) 0 s
  have hw_dt : ∀ y s, dt w y s = -Complex.I * linPhase (-1) 0 s := fun y s ↦ by
    rw [dt_apply, (hasDerivAt_linPhase (-1) 0 s).deriv]; push_cast; ring
  have hw_dx : ∀ y s, dx w y s = 0 := fun y s ↦ by
    rw [dx_apply, show (fun z ↦ w z s) = fun _ ↦ linPhase (-1) 0 s from rfl, deriv_const]
  have hw_dxxx : ∀ y s, dxxx w y s = 0 := fun y s ↦ by
    rw [dxxx_eq_deriv_dxx, funext fun z ↦ dxx_eq_deriv_dx w z s, funext fun z ↦ hw_dx z s]; simp
  have hu_eq : pullbackMoving (fun _ ↦ 0) (fun _ ↦ 1) w = w := by ext x t; simp [w]
  refine ⟨isBoundedMovingWidth_iff.2 ⟨zero_lt_one, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩,
    fun y s ↦ by
      rw [airyMovingOp_apply, hw_dt, hw_dxxx]; dsimp only [w]; rw [norm_linPhase]; simp,
    fun x t ↦ by
      rw [hu_eq, airyCylOp_apply, hw_dt, hw_dxxx, hw_dx]; dsimp only [w]
      rw [norm_linPhase]; simp,
    by rw [hu_eq, hw_dt, hw_dxxx, hw_dx]; dsimp only [w]; rw [norm_linPhase]
       intro h; have hre := congrArg Complex.re h; simp [linPhase] at hre⟩
end SobolevAndCylindrical
end Papers.arxiv_2406_18793
