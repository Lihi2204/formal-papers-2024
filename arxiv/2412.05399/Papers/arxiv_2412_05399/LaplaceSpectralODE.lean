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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.Analysis.ODE.Gronwall

/-!
# Laplace Transform and Spatial Spectral ODE System for 2×2 Hyperbolic Systems

Formalization of the PDE-to-ODE reduction under the canonical one-sided Laplace transform
`PaleyWiener.oneSidedLaplace` (both homogeneous and with nonzero initial data), spatial
eigenmode predicate, and Picard uniqueness for general variable-coefficient 2×2 hyperbolic
systems from Section 4 (`\label{sec:cont_spec}`) and Section 4.4 (Case 4) of
Brittany A. Erickson, `arXiv:2412.05399v3`.

## Main declarations

- `Papers.«arxiv-2412.05399».integrableOn_laplace_of_exp_bound`,
  `Papers.«arxiv-2412.05399».oneSidedLaplace_hasDerivWithinAt`,
  `Papers.«arxiv-2412.05399».oneSidedLaplace_hasDerivAt`,
  `Papers.«arxiv-2412.05399».oneSidedLaplace_shift`: exponential-growth integrability,
  derivative, and shift rules for `PaleyWiener.oneSidedLaplace`.
- `Papers.«arxiv-2412.05399».charWaveMatrix`,
  `Papers.«arxiv-2412.05399».charCouplingMatrix`,
  `Papers.«arxiv-2412.05399».charSystemMatrix`,
  `Papers.«arxiv-2412.05399».charSystemMatrix_eq_inv_mul`.
- `Papers.«arxiv-2412.05399».oneSidedLaplace_pde_ode_with_ic`,
  `Papers.«arxiv-2412.05399».oneSidedLaplace_pde_ode`.
- `Papers.«arxiv-2412.05399».IsContinuousEigenmode`,
  `Papers.«arxiv-2412.05399».eq_of_hasDerivWithinAt_charSystemMatrix`.

## Source correspondence

- `main.tex` (`arXiv:2412.05399v3`):
  - Section 4 (`\label{sec:cont_spec}`): `\eqref{eqn: laplace}`
    (`PaleyWiener.oneSidedLaplace`, `oneSidedLaplace_hasDerivAt`), `\eqref{eqn: char1}`–
    `\eqref{eqn: char2}` (`charWaveMatrix`, `charCouplingMatrix`, `charSystemMatrix`,
    `charSystemMatrix_eq_inv_mul`, `oneSidedLaplace_pde_ode`, `IsContinuousEigenmode`), clarifying
    the standing `cBar x ≠ 0`, `C¹` regularity, and uniform exponential growth abscissa `σ < s.re`
    hypotheses.
  - Section 4.4 (Case 4): `eq_of_hasDerivWithinAt_charSystemMatrix` (ODE uniqueness for general
    variable-coefficient non-diagonal systems on `[0, L]`).
  - Section 6 (`\label{sec:verification}`): `oneSidedLaplace_pde_ode_with_ic` (inhomogeneous
    spectral ODE reduction with nonzero initial condition `f`).
-/

public section

namespace Papers.arxiv_2412_05399

open Filter MeasureTheory Set
open PaleyWiener (oneSidedLaplace oneSidedLaplace_def oneSidedLaplace_zero_left
  oneSidedLaplace_smul)
open scoped Matrix Topology

/-! ### 1. One-Sided Laplace Transform Calculus Rules -/

section LaplaceTransform

/-- Scaling a function by a complex constant scales its one-sided Laplace transform. -/
theorem oneSidedLaplace_const_mul (c : ℂ) (h : ℝ → ℂ) (s : ℂ) :
    oneSidedLaplace (fun t ↦ c * h t) s = c * oneSidedLaplace h s :=
  oneSidedLaplace_smul c h s

/-- Negation linearity of `PaleyWiener.oneSidedLaplace`. -/
theorem oneSidedLaplace_neg (h : ℝ → ℂ) (s : ℂ) :
    oneSidedLaplace (-h) s = -oneSidedLaplace h s := by
  simp only [oneSidedLaplace_def, Pi.neg_apply, mul_neg, integral_neg]

/-- Congruence of `PaleyWiener.oneSidedLaplace` on `(0, ∞)`. -/
theorem oneSidedLaplace_congr {h₁ h₂ : ℝ → ℂ} {s : ℂ} (h : ∀ t ∈ Ioi (0 : ℝ), h₁ t = h₂ t) :
    oneSidedLaplace h₁ s = oneSidedLaplace h₂ s := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [h t ht]

/-- Additivity of `PaleyWiener.oneSidedLaplace` for Laplace-integrable functions. -/
theorem oneSidedLaplace_add_integrable {h₁ h₂ : ℝ → ℂ} {s : ℂ}
    (hh₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * h₁ t) (Ioi 0))
    (hh₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * h₂ t) (Ioi 0)) :
    oneSidedLaplace (h₁ + h₂) s = oneSidedLaplace h₁ s + oneSidedLaplace h₂ s := by
  simp only [oneSidedLaplace_def, Pi.add_apply, mul_add]
  exact integral_add hh₁ hh₂

/-- Subtractivity of `PaleyWiener.oneSidedLaplace` for Laplace-integrable functions. -/
theorem oneSidedLaplace_sub_integrable {h₁ h₂ : ℝ → ℂ} {s : ℂ}
    (hh₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * h₁ t) (Ioi 0))
    (hh₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * h₂ t) (Ioi 0)) :
    oneSidedLaplace (h₁ - h₂) s = oneSidedLaplace h₁ s - oneSidedLaplace h₂ s := by
  simp only [oneSidedLaplace_def, Pi.sub_apply, mul_sub]
  exact integral_sub hh₁ hh₂

/-- Exponential growth `‖h t‖ ≤ C * Real.exp (σ * t)` on `[0, ∞)` ensures Laplace integrability
whenever `σ < s.re`, proved via `TauCeti.integrableOn_mul_cexp_neg_mul`. -/
theorem integrableOn_laplace_of_exp_bound {h : ℝ → ℂ} {C σ : ℝ} {s : ℂ}
    (hm : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hbd : ∀ t ∈ Ici (0 : ℝ), ‖h t‖ ≤ C * Real.exp (σ * t)) (hσ : σ < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * h t) (Ioi 0) := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(σ : ℂ) * t) * h t
  have hfm : AEStronglyMeasurable f (volume.restrict (Ici 0)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * t)).aestronglyMeasurable.mul hm
  have hfb : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ C := by
    intro t ht
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal]
    calc Real.exp (-(σ * t)) * ‖h t‖
        ≤ Real.exp (-(σ * t)) * (C * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left (hbd t ht) (Real.exp_pos _).le
      _ = C := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hz : 0 < (s - (σ : ℂ)).re := by simpa [Complex.sub_re] using sub_pos.mpr hσ
  have hint := TauCeti.integrableOn_mul_cexp_neg_mul hfm hfb hz
  rw [integrableOn_Ici_iff_integrableOn_Ioi] at hint
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [f]
  rw [mul_right_comm _ (h t), ← Complex.exp_add]
  congr 2
  ring

/-- Derivative rule for `PaleyWiener.oneSidedLaplace` with right-hand derivative on `[0, ∞)`. -/
theorem oneSidedLaplace_hasDerivWithinAt {h h' : ℝ → ℂ} {C σ : ℝ} {s : ℂ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt h (h' t) (Ici 0) t)
    (hcont : ContinuousOn h' (Ici 0))
    (hbd : ∀ t ∈ Ici (0 : ℝ), ‖h t‖ ≤ C * Real.exp (σ * t))
    (hbd' : ∀ t ∈ Ici (0 : ℝ), ‖h' t‖ ≤ C * Real.exp (σ * t))
    (hσ : σ < s.re) :
    oneSidedLaplace h' s = s * oneSidedLaplace h s - h 0 := by
  have hcont_h : ContinuousOn h (Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hint_h : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * h t) (Ioi 0) :=
    integrableOn_laplace_of_exp_bound
      (hcont_h.aestronglyMeasurable measurableSet_Ici) hbd hσ
  have hint_h' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * h' t) (Ioi 0) :=
    integrableOn_laplace_of_exp_bound
      (hcont.aestronglyMeasurable measurableSet_Ici) hbd' hσ
  have hibp : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * h' t) -
        s * (∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * h t) =
      Complex.exp (-s * T) * h T - h 0 := by
    intro T hT
    let F : ℝ → ℂ := fun t ↦ Complex.exp (-s * t) * h t
    let F' : ℝ → ℂ :=
      fun t ↦ Complex.exp (-s * t) * h' t + (-s) * (Complex.exp (-s * t) * h t)
    have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ ht ↦ ht.1
    have hF_cont : ContinuousOn F (Icc 0 T) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).continuousOn.mul
        (hcont_h.mono hsub)
    have hF'_cont : ContinuousOn F' (Icc 0 T) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).continuousOn.mul
        (hcont.mono hsub)).add (continuousOn_const.mul hF_cont)
    have hF_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t := by
      intro t ht
      have hmem : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht.1
      have h1 : HasDerivAt h (h' t) t := (hderiv t (le_of_lt ht.1)).hasDerivAt hmem
      have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-s * τ))
          ((-s) * Complex.exp (-s * t)) t := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -s * (τ : ℂ)) (-s) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
        simpa [mul_comm] using hlin.cexp
      convert h2.mul h1 using 1
      simp only [F']
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hF_cont hF_deriv
      (hF'_cont.intervalIntegrable_of_Icc hT)
    have hi1 : IntervalIntegrable (fun t ↦ Complex.exp (-s * t) * h' t) volume 0 T :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).continuousOn.mul
        (hcont.mono hsub)).intervalIntegrable_of_Icc hT
    have hi2 : IntervalIntegrable (fun t ↦ (-s) * (Complex.exp (-s * t) * h t)) volume 0 T :=
      (continuousOn_const.mul hF_cont).intervalIntegrable_of_Icc hT
    have hsplit : ∫ t in (0 : ℝ)..T, F' t =
        (∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * h' t) +
          (-s) * (∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * h t) := by
      simpa only [F', intervalIntegral.integral_const_mul] using
        intervalIntegral.integral_add hi1 hi2
    rw [hsplit] at hftc
    simpa [F, sub_eq_add_neg, neg_mul] using hftc
  have hlim_h' : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * h' t)
      atTop (𝓝 (oneSidedLaplace h' s)) := by
    simpa [oneSidedLaplace_def] using intervalIntegral_tendsto_integral_Ioi 0 hint_h' tendsto_id
  have hlim_h : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * h t)
      atTop (𝓝 (oneSidedLaplace h s)) := by
    simpa [oneSidedLaplace_def] using intervalIntegral_tendsto_integral_Ioi 0 hint_h tendsto_id
  have hlim_lhs : Tendsto (fun T : ℝ ↦
      (∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * h' t) -
        s * (∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * h t))
      atTop (𝓝 (oneSidedLaplace h' s - s * oneSidedLaplace h s)) :=
    hlim_h'.sub (tendsto_const_nhds.mul hlim_h)
  have hlim_tail : Tendsto (fun T : ℝ ↦ Complex.exp (-s * T) * h T) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp : Tendsto (fun T : ℝ ↦ C * Real.exp ((σ - s.re) * T)) atTop (𝓝 0) := by
      have hneg : σ - s.re < 0 := sub_neg.mpr hσ
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hneg)).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal]
    calc Real.exp (-(s.re * T)) * ‖h T‖
        ≤ Real.exp (-(s.re * T)) * (C * Real.exp (σ * T)) :=
          mul_le_mul_of_nonneg_left (hbd T hT) (Real.exp_pos _).le
      _ = C * Real.exp ((σ - s.re) * T) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have hlim_rhs : Tendsto (fun T : ℝ ↦ Complex.exp (-s * T) * h T - h 0) atTop (𝓝 (-h 0)) := by
    simpa using hlim_tail.sub tendsto_const_nhds
  have hlim_eq : Tendsto (fun T : ℝ ↦ Complex.exp (-s * T) * h T - h 0)
      atTop (𝓝 (oneSidedLaplace h' s - s * oneSidedLaplace h s)) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact hibp T hT
  have heq := tendsto_nhds_unique hlim_eq hlim_rhs
  exact sub_eq_iff_eq_add.mp heq |>.trans (by ring)

/-- Derivative rule for `PaleyWiener.oneSidedLaplace` (`\eqref{eqn: laplace}`): for `h`
differentiable on `[0, ∞)` with continuous derivative `h'` and exponential growth `C * exp (σ * t)`
(`σ < s.re`), `oneSidedLaplace h' s = s * oneSidedLaplace h s - h 0`. -/
theorem oneSidedLaplace_hasDerivAt {h h' : ℝ → ℂ} {C σ : ℝ} {s : ℂ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h (h' t) t)
    (hcont : ContinuousOn h' (Ici 0))
    (hbd : ∀ t ∈ Ici (0 : ℝ), ‖h t‖ ≤ C * Real.exp (σ * t))
    (hbd' : ∀ t ∈ Ici (0 : ℝ), ‖h' t‖ ≤ C * Real.exp (σ * t))
    (hσ : σ < s.re) :
    oneSidedLaplace h' s = s * oneSidedLaplace h s - h 0 :=
  oneSidedLaplace_hasDerivWithinAt (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hcont hbd hbd' hσ

/-- Time-shift property of `PaleyWiener.oneSidedLaplace`: for `0 ≤ α`, shifting `h` right by `α`
(padded by `0` on `[0, α)`) multiplies the Laplace transform by `Complex.exp (-s * α)`. -/
theorem oneSidedLaplace_shift {α : ℝ} (hα : 0 ≤ α) (h : ℝ → ℂ) (s : ℂ) :
    oneSidedLaplace (fun t ↦ if t < α then 0 else h (t - α)) s =
      Complex.exp (-s * α) * oneSidedLaplace h s := by
  rw [oneSidedLaplace_def, oneSidedLaplace_def]
  have hae : (fun t : ℝ ↦ Complex.exp (-s * t) * (if t < α then 0 else h (t - α))) =ᵐ[
      volume.restrict (Ioi 0)]
      (Ioi α).indicator (fun t : ℝ ↦ Complex.exp (-s * t) * h (t - α)) := by
    have hne : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ α :=
      ae_iff.mpr (by simp)
    refine hne.mono fun t ht ↦ ?_
    rcases lt_trichotomy t α with hlt | rfl | hgt
    · simp [hlt, Set.indicator_of_notMem (notMem_Ioi.mpr hlt.le)]
    · exact False.elim (ht rfl)
    · simp [not_lt.mpr hgt.le, Set.indicator_of_mem (mem_Ioi.mpr hgt)]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right hα]
  let φ : ℝ → ℝ := fun u ↦ u + α
  have hpre : φ ⁻¹' Ioi α = Ioi 0 := by
    ext u
    simp [φ]
  have hmp : MeasurePreserving φ volume volume := measurePreserving_add_right volume α
  have hemb : MeasurableEmbedding φ := measurableEmbedding_addRight α
  have hch := hmp.setIntegral_preimage_emb hemb
    (fun t : ℝ ↦ Complex.exp (-s * t) * h (t - α)) (Ioi α)
  rw [hpre] at hch
  rw [← hch, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [φ, add_sub_cancel_right, Complex.ofReal_add]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end LaplaceTransform

/-! ### 2. Spectral ODE System and Continuous Eigenmodes -/

section SpectralODE

/-- The diagonal wave-speed matrix `Λ(x) = diag(-cBar x, cBar x)` over `ℂ`. -/
noncomputable def charWaveMatrix (cBar : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![-(cBar x : ℂ), (cBar x : ℂ)]

/-- Definitional unfolding of `charWaveMatrix`. -/
theorem charWaveMatrix_def (cBar : ℝ → ℝ) (x : ℝ) :
    charWaveMatrix cBar x = Matrix.diagonal ![-(cBar x : ℂ), (cBar x : ℂ)] := by rfl

/-- Entry formulas for `charWaveMatrix`. -/
@[simp] theorem charWaveMatrix_apply (cBar : ℝ → ℝ) (x : ℝ) :
    charWaveMatrix cBar x 0 0 = -(cBar x : ℂ) ∧
    charWaveMatrix cBar x 0 1 = 0 ∧
    charWaveMatrix cBar x 1 0 = 0 ∧
    charWaveMatrix cBar x 1 1 = (cBar x : ℂ) := by
  simp [charWaveMatrix_def]

/-- The coupling matrix `B̃(x) = Matrix.of ![![a x, b x], ![c x, d x]]` over `ℂ`. -/
def charCouplingMatrix (a b c d : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(a x : ℂ), (b x : ℂ)], ![(c x : ℂ), (d x : ℂ)]]

/-- Definitional unfolding of `charCouplingMatrix`. -/
theorem charCouplingMatrix_def (a b c d : ℝ → ℝ) (x : ℝ) :
    charCouplingMatrix a b c d x =
      Matrix.of ![![(a x : ℂ), (b x : ℂ)], ![(c x : ℂ), (d x : ℂ)]] := by rfl

/-- Entry formulas for `charCouplingMatrix`. -/
@[simp] theorem charCouplingMatrix_apply (a b c d : ℝ → ℝ) (x : ℝ) :
    charCouplingMatrix a b c d x 0 0 = (a x : ℂ) ∧
    charCouplingMatrix a b c d x 0 1 = (b x : ℂ) ∧
    charCouplingMatrix a b c d x 1 0 = (c x : ℂ) ∧
    charCouplingMatrix a b c d x 1 1 = (d x : ℂ) := by
  simp [charCouplingMatrix_def]

/-- The spectral ODE coefficient matrix `M(x, s)` from `\eqref{eqn: char2}`. -/
noncomputable def charSystemMatrix (a b c d cBar : ℝ → ℝ) (x : ℝ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-((a x : ℂ) - s) / (cBar x : ℂ), -(b x : ℂ) / (cBar x : ℂ)],
    ![(c x : ℂ) / (cBar x : ℂ), ((d x : ℂ) - s) / (cBar x : ℂ)]]

/-- Definitional unfolding of `charSystemMatrix`. -/
theorem charSystemMatrix_def (a b c d cBar : ℝ → ℝ) (x : ℝ) (s : ℂ) :
    charSystemMatrix a b c d cBar x s =
      Matrix.of ![![-((a x : ℂ) - s) / (cBar x : ℂ), -(b x : ℂ) / (cBar x : ℂ)],
        ![(c x : ℂ) / (cBar x : ℂ), ((d x : ℂ) - s) / (cBar x : ℂ)]] := by rfl

/-- Entry formulas for `charSystemMatrix`. -/
@[simp] theorem charSystemMatrix_apply (a b c d cBar : ℝ → ℝ) (x : ℝ) (s : ℂ) :
    charSystemMatrix a b c d cBar x s 0 0 = -((a x : ℂ) - s) / (cBar x : ℂ) ∧
    charSystemMatrix a b c d cBar x s 0 1 = -(b x : ℂ) / (cBar x : ℂ) ∧
    charSystemMatrix a b c d cBar x s 1 0 = (c x : ℂ) / (cBar x : ℂ) ∧
    charSystemMatrix a b c d cBar x s 1 1 = ((d x : ℂ) - s) / (cBar x : ℂ) := by
  simp [charSystemMatrix_def]

/-- Matrix identity `M(x, s) = Λ(x)⁻¹ * (B̃(x) - s • 1)` whenever `cBar x ≠ 0`. -/
theorem charSystemMatrix_eq_inv_mul (a b c d cBar : ℝ → ℝ) {x : ℝ} (hcBar : cBar x ≠ 0)
    (s : ℂ) :
    charSystemMatrix a b c d cBar x s =
      (charWaveMatrix cBar x)⁻¹ *
        (charCouplingMatrix a b c d x - s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hc : (cBar x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  have hmul : charWaveMatrix cBar x * charSystemMatrix a b c d cBar x s =
      charCouplingMatrix a b c d x - s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [charWaveMatrix_def, charSystemMatrix_def, charCouplingMatrix_def, Matrix.mul_apply,
        Fin.sum_univ_two]
    · field_simp; ring
    · field_simp
    · field_simp
    · field_simp
  have hunit : IsUnit (charWaveMatrix cBar x).det := by
    have hdet : (charWaveMatrix cBar x).det = -((cBar x : ℂ) * (cBar x : ℂ)) := by
      simp [charWaveMatrix_def]
    rw [hdet, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (mul_ne_zero hc hc)
  calc charSystemMatrix a b c d cBar x s
      = (charWaveMatrix cBar x)⁻¹ *
          (charWaveMatrix cBar x * charSystemMatrix a b c d cBar x s) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    _ = (charWaveMatrix cBar x)⁻¹ *
          (charCouplingMatrix a b c d x - s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [hmul]

/-- Spatial differentiation under `PaleyWiener.oneSidedLaplace` on `[0, L]` under a uniform
exponential growth bound in `t`. -/
private theorem hasDerivWithinAt_oneSidedLaplace_coord {L C σ : ℝ} {s : ℂ}
    (W Wx : ℝ → ℝ → ℝ)
    (hWx_deriv : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, HasDerivWithinAt (fun y ↦ W y t) (Wx x t) (Icc 0 L) x)
    (hW_cont : ∀ x ∈ Icc 0 L, ContinuousOn (fun t ↦ W x t) (Ici 0))
    (hWx_cont : ∀ x ∈ Icc 0 L, ContinuousOn (fun t ↦ Wx x t) (Ici 0))
    (hW_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ‖W x t‖ ≤ C * Real.exp (σ * t))
    (hWx_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ‖Wx x t‖ ≤ C * Real.exp (σ * t))
    (hσ : σ < s.re) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 L) :
    HasDerivWithinAt (fun x ↦ oneSidedLaplace (fun t ↦ (W x t : ℂ)) s)
      (oneSidedLaplace (fun t ↦ (Wx x₀ t : ℂ)) s) (Icc 0 L) x₀ := by
  let F : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-s * t) * (W x t : ℂ)
  let F' : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-s * t) * (Wx x t : ℂ)
  let bound : ℝ → ℝ := fun t ↦ C * Real.exp ((σ - s.re) * t)
  have hC : 0 ≤ C := by
    have h0 := hW_bd x₀ hx₀ 0 (mem_Ici.mpr le_rfl)
    simpa using (norm_nonneg (W x₀ 0)).trans h0
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hneg : σ - s.re < 0 := sub_neg.mpr hσ
    exact (integrableOn_exp_mul_Ioi hneg 0).const_mul C
  have hF_int : ∀ x ∈ Icc 0 L, IntegrableOn (F x) (Ioi 0) := by
    intro x hx
    refine integrableOn_laplace_of_exp_bound
      ((Complex.continuous_ofReal.comp_continuousOn (hW_cont x hx)).aestronglyMeasurable
        measurableSet_Ici)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hW_bd x hx t ht) hσ
  have hF'_int : IntegrableOn (F' x₀) (Ioi 0) :=
    integrableOn_laplace_of_exp_bound
      ((Complex.continuous_ofReal.comp_continuousOn (hWx_cont x₀ hx₀)).aestronglyMeasurable
        measurableSet_Ici)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hWx_bd x₀ hx₀ t ht) hσ
  have hF_deriv : ∀ x ∈ Icc 0 L, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun y ↦ F y t) (F' x t) (Icc 0 L) x := by
    intro x hx t ht
    have hW_c : HasDerivWithinAt (fun y ↦ (W y t : ℂ)) (Wx x t : ℂ) (Icc 0 L) x :=
      (hWx_deriv x hx t (le_of_lt ht)).ofReal_comp
    simpa [F, F'] using hW_c.const_mul (Complex.exp (-s * t))
  have hF'_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ioi (0 : ℝ), ‖F' x t‖ ≤ bound t := by
    intro x hx t ht
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, neg_mul, Complex.neg_re,
      Complex.re_mul_ofReal]
    calc Real.exp (-(s.re * t)) * ‖Wx x t‖
        ≤ Real.exp (-(s.re * t)) * (C * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left (hWx_bd x hx t (le_of_lt ht)) (Real.exp_pos _).le
      _ = bound t := by
          simp only [bound]
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have h_lip : ∀ x ∈ Icc 0 L, ∀ t ∈ Ioi (0 : ℝ), ‖F x t - F x₀ t‖ ≤ bound t * ‖x - x₀‖ := by
    intro x hx t ht
    exact (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ hF_deriv y hy t ht) (fun y hy ↦ hF'_bd y hy t ht) hx₀ hx
  rw [hasDerivWithinAt_iff_tendsto]
  let quotInt : ℝ → ℂ := fun x ↦
    ∫ t in Ioi (0 : ℝ), ‖x - x₀‖⁻¹ • (F x t - F x₀ t - (x - x₀) • F' x₀ t)
  have hquot_eq : ∀ x ∈ Icc 0 L,
      ‖x - x₀‖⁻¹ * ‖oneSidedLaplace (fun t ↦ (W x t : ℂ)) s -
        oneSidedLaplace (fun t ↦ (W x₀ t : ℂ)) s -
        (x - x₀) • oneSidedLaplace (fun t ↦ (Wx x₀ t : ℂ)) s‖ = ‖quotInt x‖ := by
    intro x hx
    simp only [quotInt, oneSidedLaplace_def]
    change ‖x - x₀‖⁻¹ * ‖(∫ t in Ioi 0, F x t) - (∫ t in Ioi 0, F x₀ t) -
        (x - x₀) • ∫ t in Ioi 0, F' x₀ t‖ =
      ‖∫ t in Ioi 0, ‖x - x₀‖⁻¹ • (F x t - F x₀ t - (x - x₀) • F' x₀ t)‖
    rw [← norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), integral_smul, integral_sub,
      integral_sub, ← integral_smul]
    · exact hF_int x hx
    · exact hF_int x₀ hx₀
    · exact (hF_int x hx).sub (hF_int x₀ hx₀)
    · exact (hF'_int.smul (x - x₀))
  have hquot_lim : Tendsto quotInt (𝓝[Icc 0 L] x₀) (𝓝 0) := by
    have hzero : (∫ t in Ioi (0 : ℝ), (0 : ℂ)) = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun t ↦ 2 * bound t) ?_ ?_
      (hbound_int.const_mul 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have haesm : AEStronglyMeasurable
          (‖x - x₀‖⁻¹ • (F x - F x₀ - (x - x₀) • F' x₀)) (volume.restrict (Ioi 0)) :=
        (((hF_int x hx).1.sub (hF_int x₀ hx₀).1).sub
          ((hF'_int.1).const_smul (x - x₀))).const_smul (‖x - x₀‖⁻¹)
      exact haesm
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases hxx₀ : x = x₀
      · subst hxx₀
        simp only [sub_self, norm_zero, inv_zero, zero_smul, mul_nonneg_iff_of_pos_left,
          zero_lt_two]
        exact mul_nonneg hC (Real.exp_pos _).le
      · have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx₀)
        calc ‖‖x - x₀‖⁻¹ • (F x t - F x₀ t - (x - x₀) • F' x₀ t)‖
            = ‖x - x₀‖⁻¹ * ‖F x t - F x₀ t - (x - x₀) • F' x₀ t‖ := by
              rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          _ ≤ ‖x - x₀‖⁻¹ * (‖F x t - F x₀ t‖ + ‖(x - x₀) • F' x₀ t‖) := by
              gcongr
              exact norm_sub_le _ _
          _ ≤ ‖x - x₀‖⁻¹ * (bound t * ‖x - x₀‖ + ‖x - x₀‖ * bound t) := by
              gcongr
              · exact h_lip x hx t ht
              · rw [norm_smul]
                exact mul_le_mul_of_nonneg_left (hF'_bd x₀ hx₀ t ht) (norm_nonneg _)
          _ = 2 * bound t := by
              have hne : ‖x - x₀‖ ≠ 0 := hpos.ne'
              field_simp
              ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hd := hF_deriv x₀ hx₀ t ht
      rw [hasDerivWithinAt_iff_tendsto] at hd
      have hd' : Tendsto (fun x ↦ ‖‖x - x₀‖⁻¹ • (F x t - F x₀ t - (x - x₀) • F' x₀ t)‖)
          (𝓝[Icc 0 L] x₀) (𝓝 0) := by
        refine hd.congr (fun x ↦ ?_)
        rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hd'
  have hnorm_lim : Tendsto (fun x ↦ ‖quotInt x‖) (𝓝[Icc 0 L] x₀) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hquot_lim
  refine hnorm_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hquot_eq x hx).symm

/-- Laplace transform reduction of the homogeneous hyperbolic PDE
`W_t + Λ(x) W_x = B̃(x) W` with initial condition `W(x, 0) = f(x)` on `[0, L] × [0, ∞)` to
`s Ŵ + Λ(x) Ŵ_x = B̃(x) Ŵ + f(x)` and
`Ŵ_x = M(x, s) Ŵ + Λ(x)⁻¹ f(x)`. -/
theorem oneSidedLaplace_pde_ode_with_ic {a b c d cBar : ℝ → ℝ} {L C σ : ℝ} {s : ℂ}
    {W Wx Wt : ℝ → ℝ → Fin 2 → ℝ} {f : ℝ → Fin 2 → ℝ}
    (hWt_deriv : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun τ ↦ W x τ) (Wt x t) (Ici 0) t)
    (hWt_cont : ∀ x ∈ Icc 0 L, ContinuousOn (fun t ↦ Wt x t) (Ici 0))
    (hWx_deriv : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun y ↦ W y t) (Wx x t) (Icc 0 L) x)
    (hWx_cont : ∀ x ∈ Icc 0 L, ContinuousOn (fun t ↦ Wx x t) (Ici 0))
    (hW_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ‖W x t‖ ≤ C * Real.exp (σ * t))
    (hWt_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ‖Wt x t‖ ≤ C * Real.exp (σ * t))
    (hWx_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ‖Wx x t‖ ≤ C * Real.exp (σ * t))
    (hW_ic : ∀ x ∈ Icc 0 L, W x 0 = f x)
    (hpde : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0,
      Wt x t + Matrix.diagonal ![-(cBar x), cBar x] *ᵥ Wx x t =
        Matrix.of ![![a x, b x], ![c x, d x]] *ᵥ W x t)
    (hcBar : ∀ x ∈ Icc 0 L, cBar x ≠ 0)
    (hσ : σ < s.re) :
    let What : ℝ → Fin 2 → ℂ := fun x i ↦ oneSidedLaplace (fun t ↦ (W x t i : ℂ)) s
    let What' : ℝ → Fin 2 → ℂ := fun x i ↦ oneSidedLaplace (fun t ↦ (Wx x t i : ℂ)) s
    ∀ x ∈ Icc 0 L,
      (s • What x + charWaveMatrix cBar x *ᵥ What' x =
        charCouplingMatrix a b c d x *ᵥ What x + (fun i ↦ (f x i : ℂ))) ∧
      HasDerivWithinAt What
        (charSystemMatrix a b c d cBar x s *ᵥ What x +
          (charWaveMatrix cBar x)⁻¹ *ᵥ (fun i ↦ (f x i : ℂ)))
        (Icc 0 L) x := by
  intro What What' x hx
  have hW_cont : ∀ y ∈ Icc 0 L, ContinuousOn (fun t ↦ W y t) (Ici 0) :=
    fun y hy t ht ↦ (hWt_deriv y hy t ht).continuousWithinAt
  have hderiv_What : HasDerivWithinAt What (What' x) (Icc 0 L) x := by
    rw [hasDerivWithinAt_pi]
    intro i
    exact hasDerivWithinAt_oneSidedLaplace_coord (fun y t ↦ W y t i) (fun y t ↦ Wx y t i)
      (fun y hy t ht ↦ (hasDerivWithinAt_pi.mp (hWx_deriv y hy t ht)) i)
      (fun y hy ↦ (continuousOn_pi.mp (hW_cont y hy)) i)
      (fun y hy ↦ (continuousOn_pi.mp (hWx_cont y hy)) i)
      (fun y hy t ht ↦ by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (W y t) i).trans (hW_bd y hy t ht))
      (fun y hy t ht ↦ by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (Wx y t) i).trans (hWx_bd y hy t ht))
      hσ hx
  have h_lap_Wt : ∀ i : Fin 2,
      oneSidedLaplace (fun t ↦ (Wt x t i : ℂ)) s = s * What x i - (f x i : ℂ) := by
    intro i
    have h1 := oneSidedLaplace_hasDerivWithinAt
      (h := fun t ↦ (W x t i : ℂ)) (h' := fun t ↦ (Wt x t i : ℂ))
      (fun t ht ↦ ((hasDerivWithinAt_pi.mp (hWt_deriv x hx t ht)) i).ofReal_comp)
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_pi.mp (hWt_cont x hx)) i))
      (fun t ht ↦ by
        simpa [Complex.norm_real, Real.norm_eq_abs] using
          (norm_le_pi_norm (W x t) i).trans (hW_bd x hx t ht))
      (fun t ht ↦ by
        simpa [Complex.norm_real, Real.norm_eq_abs] using
          (norm_le_pi_norm (Wt x t) i).trans (hWt_bd x hx t ht))
      hσ
    have h0 : (W x 0 i : ℂ) = (f x i : ℂ) := congrArg (fun v : Fin 2 → ℝ ↦ (v i : ℂ)) (hW_ic x hx)
    simpa [What, h0] using h1
  have hint_coord : ∀ (F : ℝ → ℝ → Fin 2 → ℝ),
      ContinuousOn (fun t ↦ F x t) (Ici 0) →
      (∀ t ∈ Ici 0, ‖F x t‖ ≤ C * Real.exp (σ * t)) →
      ∀ i : Fin 2, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (F x t i : ℂ)) (Ioi 0) :=
    fun F hF_cont hF_bd i ↦ integrableOn_laplace_of_exp_bound
      ((Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_pi.mp hF_cont) i)).aestronglyMeasurable measurableSet_Ici)
      (fun t ht ↦ by
        simpa [Complex.norm_real, Real.norm_eq_abs] using
          (norm_le_pi_norm (F x t) i).trans (hF_bd t ht))
      hσ
  have hint_W := hint_coord W (hW_cont x hx) (hW_bd x hx)
  have hint_Wx := hint_coord Wx (hWx_cont x hx) (hWx_bd x hx)
  have hint_Wt := hint_coord Wt (hWt_cont x hx) (hWt_bd x hx)
  have hlap_lin : ∀ (α₁ α₂ : ℂ) (f₁ f₂ : ℝ → ℂ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f₁ t) (Ioi 0) →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f₂ t) (Ioi 0) →
      oneSidedLaplace (fun t ↦ α₁ * f₁ t + α₂ * f₂ t) s =
        α₁ * oneSidedLaplace f₁ s + α₂ * oneSidedLaplace f₂ s := by
    intro α₁ α₂ f₁ f₂ hf₁ hf₂
    have h1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (α₁ * f₁ t)) (Ioi 0) := by
      simpa only [IntegrableOn, mul_left_comm (Complex.exp (-s * _)) α₁] using hf₁.const_mul α₁
    have h2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (α₂ * f₂ t)) (Ioi 0) := by
      simpa only [IntegrableOn, mul_left_comm (Complex.exp (-s * _)) α₂] using hf₂.const_mul α₂
    change oneSidedLaplace ((fun t ↦ α₁ * f₁ t) + fun t ↦ α₂ * f₂ t) s = _
    rw [oneSidedLaplace_add_integrable h1 h2, oneSidedLaplace_const_mul, oneSidedLaplace_const_mul]
  have hchar1 : s • What x + charWaveMatrix cBar x *ᵥ What' x =
      charCouplingMatrix a b c d x *ᵥ What x + (fun i ↦ (f x i : ℂ)) := by
    ext i
    have hpde_i : ∀ t ∈ Ioi (0 : ℝ),
        (Wt x t i : ℂ) + (Matrix.diagonal ![-(cBar x : ℂ), (cBar x : ℂ)] *ᵥ
          fun j ↦ (Wx x t j : ℂ)) i =
        (Matrix.of ![![(a x : ℂ), (b x : ℂ)], ![(c x : ℂ), (d x : ℂ)]] *ᵥ
          fun j ↦ (W x t j : ℂ)) i := by
      intro t ht
      have heq := congrArg (fun v : Fin 2 → ℝ ↦ (v i : ℂ)) (hpde x hx t (le_of_lt ht))
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using heq
    have hlap_eq := oneSidedLaplace_congr (s := s) hpde_i
    fin_cases i
    · have hlhs : oneSidedLaplace (fun t ↦ (Wt x t 0 : ℂ) +
          (Matrix.diagonal ![-(cBar x : ℂ), (cBar x : ℂ)] *ᵥ fun j ↦ (Wx x t j : ℂ)) 0) s =
          (s * What x 0 - (f x 0 : ℂ)) + -(cBar x : ℂ) * What' x 0 := by
        rw [oneSidedLaplace_congr (h₂ := fun t ↦
            (1 : ℂ) * (Wt x t 0 : ℂ) + -(cBar x : ℂ) * (Wx x t 0 : ℂ))
            (fun t _ ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]),
          hlap_lin 1 (-(cBar x : ℂ)) _ _ (hint_Wt 0) (hint_Wx 0), one_mul, h_lap_Wt 0]
      have hrhs : oneSidedLaplace (fun t ↦
          (Matrix.of ![![(a x : ℂ), (b x : ℂ)], ![(c x : ℂ), (d x : ℂ)]] *ᵥ
            fun j ↦ (W x t j : ℂ)) 0) s =
          (a x : ℂ) * What x 0 + (b x : ℂ) * What x 1 := by
        rw [oneSidedLaplace_congr (h₂ := fun t ↦
            (a x : ℂ) * (W x t 0 : ℂ) + (b x : ℂ) * (W x t 1 : ℂ))
            (fun t _ ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]),
          hlap_lin (a x : ℂ) (b x : ℂ) _ _ (hint_W 0) (hint_W 1)]
      change oneSidedLaplace (fun t ↦ (Wt x t 0 : ℂ) +
          (Matrix.diagonal ![-(cBar x : ℂ), (cBar x : ℂ)] *ᵥ fun j ↦ (Wx x t j : ℂ)) 0) s =
        oneSidedLaplace (fun t ↦
          (Matrix.of ![![(a x : ℂ), (b x : ℂ)], ![(c x : ℂ), (d x : ℂ)]] *ᵥ
            fun j ↦ (W x t j : ℂ)) 0) s at hlap_eq
      rw [hlhs, hrhs] at hlap_eq
      have hfin : s * What x 0 + -(cBar x : ℂ) * What' x 0 =
          (a x : ℂ) * What x 0 + (b x : ℂ) * What x 1 + (f x 0 : ℂ) :=
        eq_add_of_sub_eq (by linear_combination hlap_eq)
      simpa [charWaveMatrix_def, charCouplingMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hfin
    · have hlhs : oneSidedLaplace (fun t ↦ (Wt x t 1 : ℂ) +
          (Matrix.diagonal ![-(cBar x : ℂ), (cBar x : ℂ)] *ᵥ fun j ↦ (Wx x t j : ℂ)) 1) s =
          (s * What x 1 - (f x 1 : ℂ)) + (cBar x : ℂ) * What' x 1 := by
        rw [oneSidedLaplace_congr (h₂ := fun t ↦
            (1 : ℂ) * (Wt x t 1 : ℂ) + (cBar x : ℂ) * (Wx x t 1 : ℂ))
            (fun t _ ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]),
          hlap_lin 1 (cBar x : ℂ) _ _ (hint_Wt 1) (hint_Wx 1), one_mul, h_lap_Wt 1]
      have hrhs : oneSidedLaplace (fun t ↦
          (Matrix.of ![![(a x : ℂ), (b x : ℂ)], ![(c x : ℂ), (d x : ℂ)]] *ᵥ
            fun j ↦ (W x t j : ℂ)) 1) s =
          (c x : ℂ) * What x 0 + (d x : ℂ) * What x 1 := by
        rw [oneSidedLaplace_congr (h₂ := fun t ↦
            (c x : ℂ) * (W x t 0 : ℂ) + (d x : ℂ) * (W x t 1 : ℂ))
            (fun t _ ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]),
          hlap_lin (c x : ℂ) (d x : ℂ) _ _ (hint_W 0) (hint_W 1)]
      change oneSidedLaplace (fun t ↦ (Wt x t 1 : ℂ) +
          (Matrix.diagonal ![-(cBar x : ℂ), (cBar x : ℂ)] *ᵥ fun j ↦ (Wx x t j : ℂ)) 1) s =
        oneSidedLaplace (fun t ↦
          (Matrix.of ![![(a x : ℂ), (b x : ℂ)], ![(c x : ℂ), (d x : ℂ)]] *ᵥ
            fun j ↦ (W x t j : ℂ)) 1) s at hlap_eq
      rw [hlhs, hrhs] at hlap_eq
      have hfin : s * What x 1 + (cBar x : ℂ) * What' x 1 =
          (c x : ℂ) * What x 0 + (d x : ℂ) * What x 1 + (f x 1 : ℂ) :=
        eq_add_of_sub_eq (by linear_combination hlap_eq)
      simpa [charWaveMatrix_def, charCouplingMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hfin
  refine ⟨hchar1, ?_⟩
  have hunit : IsUnit (charWaveMatrix cBar x).det := by
    have hc : (cBar x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcBar x hx)
    have hdet : (charWaveMatrix cBar x).det = -((cBar x : ℂ) * (cBar x : ℂ)) := by
      simp [charWaveMatrix_def]
    rw [hdet, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (mul_ne_zero hc hc)
  have hlin : charWaveMatrix cBar x *ᵥ What' x =
      (charCouplingMatrix a b c d x - s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ What x +
        (fun i ↦ (f x i : ℂ)) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsub := eq_sub_of_add_eq' hchar1
    rw [hsub]
    abel
  have hWhat'_eq : What' x = charSystemMatrix a b c d cBar x s *ᵥ What x +
      (charWaveMatrix cBar x)⁻¹ *ᵥ (fun i ↦ (f x i : ℂ)) := by
    calc What' x
        = ((charWaveMatrix cBar x)⁻¹ * charWaveMatrix cBar x) *ᵥ What' x := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (charWaveMatrix cBar x)⁻¹ *ᵥ (charWaveMatrix cBar x *ᵥ What' x) := by
          rw [Matrix.mulVec_mulVec]
      _ = (charWaveMatrix cBar x)⁻¹ *ᵥ
            ((charCouplingMatrix a b c d x - s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ What x +
              (fun i ↦ (f x i : ℂ))) := by
          rw [hlin]
      _ = ((charWaveMatrix cBar x)⁻¹ *
            (charCouplingMatrix a b c d x - s • (1 : Matrix (Fin 2) (Fin 2) ℂ))) *ᵥ What x +
            (charWaveMatrix cBar x)⁻¹ *ᵥ (fun i ↦ (f x i : ℂ)) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
      _ = charSystemMatrix a b c d cBar x s *ᵥ What x +
            (charWaveMatrix cBar x)⁻¹ *ᵥ (fun i ↦ (f x i : ℂ)) := by
          rw [charSystemMatrix_eq_inv_mul a b c d cBar (hcBar x hx) s]
  rwa [← hWhat'_eq]

/-- Laplace transform reduction of the homogeneous hyperbolic PDE
`W_t + Λ(x) W_x = B̃(x) W`, `W(x, 0) = 0` on `[0, L] × [0, ∞)` to the spectral system
`s Ŵ + Λ(x) Ŵ_x = B̃(x) Ŵ` (`\eqref{eqn: char1}`) and `Ŵ_x = M(x, s) Ŵ` (`\eqref{eqn: char2}`).
-/
theorem oneSidedLaplace_pde_ode {a b c d cBar : ℝ → ℝ} {L C σ : ℝ} {s : ℂ}
    {W Wx Wt : ℝ → ℝ → Fin 2 → ℝ}
    (hWt_deriv : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun τ ↦ W x τ) (Wt x t) (Ici 0) t)
    (hWt_cont : ∀ x ∈ Icc 0 L, ContinuousOn (fun t ↦ Wt x t) (Ici 0))
    (hWx_deriv : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun y ↦ W y t) (Wx x t) (Icc 0 L) x)
    (hWx_cont : ∀ x ∈ Icc 0 L, ContinuousOn (fun t ↦ Wx x t) (Ici 0))
    (hW_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ‖W x t‖ ≤ C * Real.exp (σ * t))
    (hWt_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ‖Wt x t‖ ≤ C * Real.exp (σ * t))
    (hWx_bd : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ‖Wx x t‖ ≤ C * Real.exp (σ * t))
    (hW_zero : ∀ x ∈ Icc 0 L, W x 0 = 0)
    (hpde : ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0,
      Wt x t + Matrix.diagonal ![-(cBar x), cBar x] *ᵥ Wx x t =
        Matrix.of ![![a x, b x], ![c x, d x]] *ᵥ W x t)
    (hcBar : ∀ x ∈ Icc 0 L, cBar x ≠ 0)
    (hσ : σ < s.re) :
    let What : ℝ → Fin 2 → ℂ := fun x i ↦ oneSidedLaplace (fun t ↦ (W x t i : ℂ)) s
    let What' : ℝ → Fin 2 → ℂ := fun x i ↦ oneSidedLaplace (fun t ↦ (Wx x t i : ℂ)) s
    ∀ x ∈ Icc 0 L,
      (s • What x + charWaveMatrix cBar x *ᵥ What' x =
        charCouplingMatrix a b c d x *ᵥ What x) ∧
      HasDerivWithinAt What (charSystemMatrix a b c d cBar x s *ᵥ What x) (Icc 0 L) x := by
  have h := oneSidedLaplace_pde_ode_with_ic (f := 0) hWt_deriv hWt_cont hWx_deriv hWx_cont
    hW_bd hWt_bd hWx_bd hW_zero hpde hcBar hσ
  have hz : (fun _ : Fin 2 ↦ ((0 : ℝ) : ℂ)) = 0 := by ext i; simp
  intro What What' x hx
  obtain ⟨h1, h2⟩ := h x hx
  simp only [Pi.zero_apply, hz, add_zero, Matrix.mulVec_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- A nontrivial solution `What` of the spatial spectral ODE `\eqref{eqn: char2}` on `[0, L]`
satisfying the homogeneous reflection boundary conditions `ŵ₂(0) = R₀ ŵ₁(0)` and
`ŵ₁(L) = R_L ŵ₂(L)`. -/
def IsContinuousEigenmode (a b c d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ)
    (What : ℝ → Fin 2 → ℂ) : Prop :=
  (∃ x ∈ Icc 0 L, What x ≠ 0) ∧
    (∀ x ∈ Icc 0 L,
      HasDerivWithinAt What (charSystemMatrix a b c d cBar x s *ᵥ What x) (Icc 0 L) x) ∧
    What 0 1 = (R₀ : ℂ) * What 0 0 ∧
    What L 0 = (R_L : ℂ) * What L 1

/-- Definitional unfolding of `IsContinuousEigenmode`. -/
theorem isContinuousEigenmode_def (a b c d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ)
    (What : ℝ → Fin 2 → ℂ) :
    IsContinuousEigenmode a b c d cBar L R₀ R_L s What =
      ((∃ x ∈ Icc 0 L, What x ≠ 0) ∧
        (∀ x ∈ Icc 0 L,
          HasDerivWithinAt What (charSystemMatrix a b c d cBar x s *ᵥ What x) (Icc 0 L) x) ∧
        What 0 1 = (R₀ : ℂ) * What 0 0 ∧
        What L 0 = (R_L : ℂ) * What L 1) := by rfl

/-- Characterization of `IsContinuousEigenmode`. -/
@[grind =] theorem isContinuousEigenmode_iff {a b c d cBar : ℝ → ℝ} {L R₀ R_L : ℝ} {s : ℂ}
    {What : ℝ → Fin 2 → ℂ} :
    IsContinuousEigenmode a b c d cBar L R₀ R_L s What ↔
      (∃ x ∈ Icc 0 L, What x ≠ 0) ∧
        (∀ x ∈ Icc 0 L,
          HasDerivWithinAt What (charSystemMatrix a b c d cBar x s *ᵥ What x) (Icc 0 L) x) ∧
        What 0 1 = (R₀ : ℂ) * What 0 0 ∧
        What L 0 = (R_L : ℂ) * What L 1 := Iff.rfl

/-- General uniqueness for the linear spatial spectral ODE on `[0, L]` (applicable to Cases 1–4,
including general variable-coefficient non-diagonal systems) via
`TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc`. -/
theorem eq_of_hasDerivWithinAt_charSystemMatrix {a b c d cBar : ℝ → ℝ} {L : ℝ} {s : ℂ}
    (ha : ContinuousOn a (Icc 0 L)) (hb : ContinuousOn b (Icc 0 L))
    (hc : ContinuousOn c (Icc 0 L)) (hd : ContinuousOn d (Icc 0 L))
    (hcBar : ContinuousOn cBar (Icc 0 L)) (hcBar0 : ∀ x ∈ Icc 0 L, cBar x ≠ 0)
    {U V : ℝ → Fin 2 → ℂ}
    (hU : ∀ x ∈ Icc 0 L,
      HasDerivWithinAt U (charSystemMatrix a b c d cBar x s *ᵥ U x) (Icc 0 L) x)
    (hV : ∀ x ∈ Icc 0 L,
      HasDerivWithinAt V (charSystemMatrix a b c d cBar x s *ᵥ V x) (Icc 0 L) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 L) (hinit : U x₀ = V x₀) :
    ∀ x ∈ Icc 0 L, U x = V x := by
  have hcontM : ∀ i j : Fin 2, ContinuousOn
      (fun x ↦ charSystemMatrix a b c d cBar x s i j) (Icc 0 L) := by
    intro i j
    have hc_nz : ∀ x ∈ Icc 0 L, (cBar x : ℂ) ≠ 0 :=
      fun x hx ↦ Complex.ofReal_ne_zero.mpr (hcBar0 x hx)
    have haC : ContinuousOn (fun x ↦ (a x : ℂ)) (Icc 0 L) :=
      Complex.continuous_ofReal.comp_continuousOn ha
    have hbC : ContinuousOn (fun x ↦ (b x : ℂ)) (Icc 0 L) :=
      Complex.continuous_ofReal.comp_continuousOn hb
    have hcC : ContinuousOn (fun x ↦ (c x : ℂ)) (Icc 0 L) :=
      Complex.continuous_ofReal.comp_continuousOn hc
    have hdC : ContinuousOn (fun x ↦ (d x : ℂ)) (Icc 0 L) :=
      Complex.continuous_ofReal.comp_continuousOn hd
    have hcBarC : ContinuousOn (fun x ↦ (cBar x : ℂ)) (Icc 0 L) :=
      Complex.continuous_ofReal.comp_continuousOn hcBar
    fin_cases i <;> fin_cases j <;> simp only
    · exact ((haC.sub continuousOn_const).neg).div hcBarC hc_nz
    · exact (hbC.neg).div hcBarC hc_nz
    · exact hcC.div hcBarC hc_nz
    · exact (hdC.sub continuousOn_const).div hcBarC hc_nz
  let normM : ℝ → ℝ := fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, ‖charSystemMatrix a b c d cBar x s i j‖
  have hnormM_cont : ContinuousOn normM (Icc 0 L) := by
    simp only [normM, Fin.sum_univ_two]
    exact (((hcontM 0 0).norm.add (hcontM 0 1).norm).add
      ((hcontM 1 0).norm.add (hcontM 1 1).norm))
  have hne : (Icc 0 L).Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨xm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hnormM_cont
  let K : ℝ := normM xm
  have hbound : ∀ x ∈ Icc 0 L,
      ‖charSystemMatrix a b c d cBar x s *ᵥ (U x - V x)‖ ≤ K * ‖U x - V x‖ := by
    intro x hx
    have hK0 : 0 ≤ K :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))]
    intro i
    calc ‖(charSystemMatrix a b c d cBar x s *ᵥ (U x - V x)) i‖
        = ‖∑ j : Fin 2, charSystemMatrix a b c d cBar x s i j * (U x j - V x j)‖ := rfl
      _ ≤ ∑ j : Fin 2, ‖charSystemMatrix a b c d cBar x s i j * (U x j - V x j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin 2, ‖charSystemMatrix a b c d cBar x s i j‖ * ‖U x - V x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (U x - V x) j) (norm_nonneg _)
      _ = (∑ j : Fin 2, ‖charSystemMatrix a b c d cBar x s i j‖) * ‖U x - V x‖ := by
          rw [Finset.sum_mul]
      _ ≤ normM x * ‖U x - V x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin 2,
            ‖charSystemMatrix a b c d cBar x s i' j‖)
            (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      _ ≤ K * ‖U x - V x‖ := mul_le_mul_of_nonneg_right (hmax hx) (norm_nonneg _)
  have hdiff := fun x hx ↦ ((hU x hx).fun_sub (hV x hx)).congr_deriv
    (Matrix.mulVec_sub (charSystemMatrix a b c d cBar x s) (U x) (V x)).symm
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hdiff hbound hx₀ (sub_eq_zero.mpr hinit)
  intro x hx
  exact sub_eq_zero.mp (hzero x hx)

end SpectralODE

end Papers.arxiv_2412_05399
