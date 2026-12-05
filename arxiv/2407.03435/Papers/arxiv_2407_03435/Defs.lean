module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Optimal synchronisation to a limit cycle", arXiv:2407.03435,
   https://arxiv.org/abs/2407.03435v2, DOI: https://doi.org/10.1063/5.0227287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LienardFlow
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model Definitions, Work Decomposition, and Auxiliary Primitives

Core definitions and basic identities for the driven van der Pol and Liénard synchronization
problem (`arXiv:2407.03435`, Sections 2, 3, and 4) on the canonical `PaperLib` carriers
`ODE.IsLienard`, `ODE.classicalLienardField`, `ODE.drivenLienardField`, `ODE.vanDerPolDamping`,
`ODE.vanDerPolPotential`, and `ODE.classicalLienardEnergy`.

## Main declarations

* `Papers.arxiv_2407_03435.lienardTotalEnergy`, `vanDerPolTotalEnergy`: total mechanical energy
  `E(x₁, x₂) = V(x₁) + x₂² / 2`.
* `Papers.arxiv_2407_03435.nonConservativeWork`, `totalExternalWork`: non-conservative work
  `W_nc = μ ∫₀^{t_f} h(x₁) x₂² dt` and total external work `W = ∫₀^{t_f} F(t) x₂(t) dt`.
* `Papers.arxiv_2407_03435.IsDrivenLienardTraj`: piecewise-`C¹` driven Liénard trajectories
  with exact work-energy decomposition `totalExternalWork_eq`.
* `Papers.arxiv_2407_03435.HasUniquePositiveRoot`: dissipative boundary `b > 0` where
  `h(x) ≥ 0 ↔ |x| ≥ b`.
* `Papers.arxiv_2407_03435.IsLienardLimitCycle`, `IsSymmLienardLimitCycle`,
  `limitCycleMaxAmp`, `limitCycleMinAmp`, `postSyncTraj`, `postSyncForce`: limit-cycle orbits of
  `ODE.classicalLienardField` and post-synchronization force-switch-off continuation (`t ≥ t_f`).
* `Papers.arxiv_2407_03435.heaviside`, `vanDerPolG`, `lienardG`: Heaviside step function and
  damping-root primitives `g(x)`.

## Source correspondence

* `RPGyP24-Chaos-v2.tex` (`arXiv:2407.03435`):
  - Section 2: `\eqref{eq:driven-vdP}`,
    `\eqref{eq:dvdPE-phase-space}`, force switch-off invariance (line 183), `\eqref{eq:W-def}`,
    `\eqref{E-and-Wnc-defs}`, `\eqref{eq:bc}`.
  - Section 3.2: `g(x)` definition (line 331).
  - Section 3.4: `H(x)` (line 433).
  - Section 4.1: `\eqref{eq:driven-lienard-phase-space}`,
    `\eqref{eq:Wnc-lienard}`, `\eqref{eq:hx1>0}` (`b`), `g'(x) = √(h(x))`.
  - Section 4.2: `\eqref{eq:total-work}`.

## Formalization Notes

None in the model definitions of this module; downstream errata are isolated in
`Papers/arxiv_2407_03435/ErrataCounterexamples.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2407_03435

/-! ### 1. Energy, External Work, and Non-Conservative Work -/

section WorkAndEnergy

/-- Total mechanical energy `E(x) = V(x₁) + x₂² / 2` for a Liénard system with potential `V`. -/
noncomputable def lienardTotalEnergy (V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  V (x 0) + x 1 ^ 2 / 2

theorem lienardTotalEnergy_def (V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lienardTotalEnergy V x = V (x 0) + x 1 ^ 2 / 2 := by
  unfold lienardTotalEnergy; rfl

@[simp, grind =]
theorem lienardTotalEnergy_apply (V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lienardTotalEnergy V x = V (x 0) + x 1 ^ 2 / 2 := by
  unfold lienardTotalEnergy; rfl

theorem lienardTotalEnergy_vec2 (V : ℝ → ℝ) (x₁ x₂ : ℝ) :
    lienardTotalEnergy V (ODE.vec2 x₁ x₂) = V x₁ + x₂ ^ 2 / 2 := by
  rw [lienardTotalEnergy_apply, ODE.vec2_zero, ODE.vec2_one]

theorem lienardTotalEnergy_eq_classicalLienardEnergy_add (V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lienardTotalEnergy V x = ODE.classicalLienardEnergy V x + V 0 := by
  rw [lienardTotalEnergy_apply, ODE.classicalLienardEnergy_def]; ring

theorem lienardTotalEnergy_sub_eq_classicalLienardEnergy_sub (V : ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    lienardTotalEnergy V x - lienardTotalEnergy V y =
      ODE.classicalLienardEnergy V x - ODE.classicalLienardEnergy V y := by
  rw [lienardTotalEnergy_eq_classicalLienardEnergy_add,
    lienardTotalEnergy_eq_classicalLienardEnergy_add]; ring

/-- Total mechanical energy for the van der Pol oscillator `E(x) = (x₁² + x₂²) / 2`. -/
noncomputable def vanDerPolTotalEnergy (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lienardTotalEnergy ODE.vanDerPolPotential x

theorem vanDerPolTotalEnergy_def (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolTotalEnergy x = lienardTotalEnergy ODE.vanDerPolPotential x := by
  unfold vanDerPolTotalEnergy; rfl

@[simp, grind =]
theorem vanDerPolTotalEnergy_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolTotalEnergy x = (x 0 ^ 2 + x 1 ^ 2) / 2 := by
  rw [vanDerPolTotalEnergy_def, lienardTotalEnergy_apply, ODE.vanDerPolPotential_apply]; ring

/-- Non-conservative dissipative work `W_nc = μ ∫₀^{t_f} h(x₁(t)) x₂(t)² dt`. -/
noncomputable def nonConservativeWork (μ : ℝ) (h : ℝ → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  μ * ∫ t in (0 : ℝ)..tf, h (x t 0) * x t 1 ^ 2

theorem nonConservativeWork_def (μ : ℝ) (h : ℝ → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    nonConservativeWork μ h tf x = μ * ∫ t in (0 : ℝ)..tf, h (x t 0) * x t 1 ^ 2 := by
  unfold nonConservativeWork; rfl

@[simp, grind =]
theorem nonConservativeWork_apply (μ : ℝ) (h : ℝ → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    nonConservativeWork μ h tf x = μ * ∫ t in (0 : ℝ)..tf, h (x t 0) * x t 1 ^ 2 := by
  unfold nonConservativeWork; rfl

theorem nonConservativeWork_zero (μ : ℝ) (h : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    nonConservativeWork μ h 0 x = 0 := by
  rw [nonConservativeWork_apply, intervalIntegral.integral_same, mul_zero]

/-- Total work `W = ∫₀^{t_f} F(t) x₂(t) dt` performed by the external driving force `F`. -/
noncomputable def totalExternalWork (F : ℝ → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..tf, F t * x t 1

theorem totalExternalWork_def (F : ℝ → ℝ) (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    totalExternalWork F tf x = ∫ t in (0 : ℝ)..tf, F t * x t 1 := by
  unfold totalExternalWork; rfl

@[simp, grind =]
theorem totalExternalWork_apply (F : ℝ → ℝ) (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    totalExternalWork F tf x = ∫ t in (0 : ℝ)..tf, F t * x t 1 := by
  unfold totalExternalWork; rfl

theorem totalExternalWork_zero (F : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    totalExternalWork F 0 x = 0 := by
  rw [totalExternalWork_apply, intervalIntegral.integral_same]

/-- A piecewise-`C¹` trajectory `x : ℝ → EuclideanSpace ℝ (Fin 2)` driven on `[0, t_f]` by force
`F : ℝ → ℝ` under `ODE.drivenLienardField μ h V`, satisfying the ODE outside a finite breakpoint
set `B` and having integrable external power and non-conservative dissipation. -/
def IsDrivenLienardTraj (μ : ℝ) (h V : ℝ → ℝ) (F : ℝ → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ tf ∧ ContinuousOn x (Icc 0 tf) ∧
    IntervalIntegrable (fun t ↦ F t * x t 1) volume 0 tf ∧
    IntervalIntegrable (fun t ↦ h (x t 0) * x t 1 ^ 2) volume 0 tf ∧
    ∃ B : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (B : Set ℝ),
      HasDerivAt x (ODE.drivenLienardField μ h V (x t, F t)) t

theorem isDrivenLienardTraj_def (μ : ℝ) (h V F : ℝ → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsDrivenLienardTraj μ h V F tf x =
      (0 ≤ tf ∧ ContinuousOn x (Icc 0 tf) ∧
        IntervalIntegrable (fun t ↦ F t * x t 1) volume 0 tf ∧
        IntervalIntegrable (fun t ↦ h (x t 0) * x t 1 ^ 2) volume 0 tf ∧
        ∃ B : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (B : Set ℝ),
          HasDerivAt x (ODE.drivenLienardField μ h V (x t, F t)) t) := by
  unfold IsDrivenLienardTraj; rfl

@[simp, grind =]
theorem isDrivenLienardTraj_iff {μ : ℝ} {h V F : ℝ → ℝ} {tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsDrivenLienardTraj μ h V F tf x ↔
      0 ≤ tf ∧ ContinuousOn x (Icc 0 tf) ∧
        IntervalIntegrable (fun t ↦ F t * x t 1) volume 0 tf ∧
        IntervalIntegrable (fun t ↦ h (x t 0) * x t 1 ^ 2) volume 0 tf ∧
        ∃ B : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (B : Set ℝ),
          HasDerivAt x (ODE.drivenLienardField μ h V (x t, F t)) t := by
  unfold IsDrivenLienardTraj; exact Iff.rfl

/-- Smooth `C¹` driven Liénard trajectories with continuous forcing `F` satisfy
`IsDrivenLienardTraj`. -/
theorem IsDrivenLienardTraj.of_continuousOn {μ : ℝ} {h V F : ℝ → ℝ} {tf : ℝ}
    (htf : 0 ≤ tf) (hh : Continuous h)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx_cont : ContinuousOn x (Icc 0 tf))
    (hF_cont : ContinuousOn F (Icc 0 tf))
    (hode : ∀ t ∈ Ioo 0 tf, HasDerivAt x (ODE.drivenLienardField μ h V (x t, F t)) t) :
    IsDrivenLienardTraj μ h V F tf x := by
  rw [isDrivenLienardTraj_iff]
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 tf) :=
    (ODE.continuousOn_iff_coord.mp hx_cont).1
  have hx1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 tf) :=
    (ODE.continuousOn_iff_coord.mp hx_cont).2
  refine ⟨htf, hx_cont,
    (hF_cont.mul hx1).intervalIntegrable_of_Icc htf,
    ((hh.comp_continuousOn hx0).mul (hx1.pow 2)).intervalIntegrable_of_Icc htf,
    ∅, fun t ht ↦ hode t ht.1⟩

/-- Bridge from `IsDrivenLienardTraj` to `Dynamics.IsPiecewiseAdmissibleProcess` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem IsDrivenLienardTraj.to_isPiecewiseAdmissibleProcess {μ : ℝ} {h V F : ℝ → ℝ} {tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (htraj : IsDrivenLienardTraj μ h V F tf x)
    (hh : Continuous h) (hV : ContDiff ℝ 1 V) (hF_int : IntervalIntegrable F volume 0 tf) :
    Dynamics.IsPiecewiseAdmissibleProcess
      (fun _ y u ↦ ODE.drivenLienardField μ h V (y, u))
      (fun _ y _ ↦ μ * h (y 0) * y 1 ^ 2) Set.univ 0 tf (x 0) x F := by
  rw [isDrivenLienardTraj_iff] at htraj
  rcases htraj with ⟨htf, hx_cont, -, hL_int, B, hode⟩
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 tf) :=
    (ODE.continuousOn_iff_coord.mp hx_cont).1
  have hx1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 tf) :=
    (ODE.continuousOn_iff_coord.mp hx_cont).2
  have hdv : Continuous (deriv V) := hV.continuous_deriv_one
  have hf_int : IntervalIntegrable
      (fun t ↦ ODE.drivenLienardField μ h V (x t, F t)) volume 0 tf := by
    have h0_int : IntervalIntegrable (fun t ↦ x t 1) volume 0 tf :=
      hx1.intervalIntegrable_of_Icc htf
    have h1_int : IntervalIntegrable
        (fun t ↦ -μ * h (x t 0) * x t 1 - deriv V (x t 0) + F t) volume 0 tf :=
      ((((continuousOn_const.mul (hh.comp_continuousOn hx0)).mul hx1).sub
        (hdv.comp_continuousOn hx0)).intervalIntegrable_of_Icc htf).add hF_int
    have hsum : (fun t ↦ ODE.drivenLienardField μ h V (x t, F t)) =
        fun t ↦ ODE.basisVec0CLM (x t 1) +
          ODE.basisVec1CLM (-μ * h (x t 0) * x t 1 - deriv V (x t 0) + F t) := by
      funext t
      rw [ODE.vec2_ext_iff]
      simp only [ODE.drivenLienardField_zero_coord, ODE.drivenLienardField_one_coord,
        PiLp.add_apply]
      have hb0 : ∀ r : ℝ, ODE.basisVec0CLM r = ODE.vec2 r 0 := fun r ↦ by
        change r • ODE.vec2 1 0 = ODE.vec2 r 0
        rw [ODE.vec2_smul, mul_one, mul_zero]
      have hb1 : ∀ r : ℝ, ODE.basisVec1CLM r = ODE.vec2 0 r := fun r ↦ by
        change r • ODE.vec2 0 1 = ODE.vec2 0 r
        rw [ODE.vec2_smul, mul_zero, mul_one]
      rw [hb0, hb1]
      simp only [add_zero, zero_add, ODE.vec2_zero, ODE.vec2_one, and_self]
    rw [hsum]
    have hb0_int : IntervalIntegrable (fun t ↦ ODE.basisVec0CLM (x t 1)) volume 0 tf :=
      ⟨ODE.basisVec0CLM.integrable_comp h0_int.1, ODE.basisVec0CLM.integrable_comp h0_int.2⟩
    have hb1_int : IntervalIntegrable
        (fun t ↦ ODE.basisVec1CLM (-μ * h (x t 0) * x t 1 - deriv V (x t 0) + F t)) volume 0 tf :=
      ⟨ODE.basisVec1CLM.integrable_comp h1_int.1, ODE.basisVec1CLM.integrable_comp h1_int.2⟩
    exact hb0_int.add hb1_int
  have hL_int' : IntervalIntegrable (fun t ↦ μ * h (x t 0) * x t 1 ^ 2) volume 0 tf := by
    simpa only [mul_assoc] using hL_int.const_mul μ
  exact ⟨rfl, hx_cont, fun _ _ ↦ trivial, hf_int, hL_int', B, hode⟩

/-- **Work-energy identity** (`\eqref{eq:W-def}`, `\eqref{eq:total-work}`): along any driven Liénard
trajectory, `W = ΔE + W_nc`. -/
theorem IsDrivenLienardTraj.totalExternalWork_eq {μ : ℝ} {h V F : ℝ → ℝ} {tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (htraj : IsDrivenLienardTraj μ h V F tf x)
    (hV_diff : Differentiable ℝ V) :
    totalExternalWork F tf x =
      (lienardTotalEnergy V (x tf) - lienardTotalEnergy V (x 0)) +
        nonConservativeWork μ h tf x := by
  rw [isDrivenLienardTraj_iff] at htraj
  rcases htraj with ⟨htf, hx_cont, hF_int, hnc_int, B, hode⟩
  have hE_cont : ContinuousOn (fun t ↦ lienardTotalEnergy V (x t)) (uIcc 0 tf) := by
    rw [uIcc_of_le htf]
    have hx0 := (ODE.continuousOn_iff_coord.mp hx_cont).1
    have hx1 := (ODE.continuousOn_iff_coord.mp hx_cont).2
    have hsum : (fun t ↦ lienardTotalEnergy V (x t)) = fun t ↦ V (x t 0) + x t 1 ^ 2 / 2 := by
      funext t; exact lienardTotalEnergy_apply V (x t)
    rw [hsum]
    exact (hV_diff.continuous.comp_continuousOn hx0).add ((hx1.pow 2).div_const 2)
  have hE_deriv : ∀ t ∈ Ioo (min 0 tf) (max 0 tf) \ (B : Set ℝ),
      HasDerivAt (fun s ↦ lienardTotalEnergy V (x s))
        (F t * x t 1 - μ * (h (x t 0) * x t 1 ^ 2)) t := by
    rw [min_eq_left htf, max_eq_right htf]
    intro t ht
    have hxd := ODE.hasDerivAt_iff_coord.mp (hode t ht)
    have hVd : HasDerivAt (fun s ↦ V (x s 0)) (deriv V (x t 0) * x t 1) t :=
      (hV_diff (x t 0)).hasDerivAt.comp t hxd.1
    have hx1d : HasDerivAt (fun s ↦ x s 1 ^ 2 / 2)
        (x t 1 * (-μ * h (x t 0) * x t 1 - deriv V (x t 0) + F t)) t := by
      have h1 : HasDerivAt (fun s ↦ x s 1)
          (-μ * h (x t 0) * x t 1 - deriv V (x t 0) + F t) t := by
        simpa only [ODE.drivenLienardField_one_coord] using hxd.2
      exact ((h1.pow 2).div_const 2).congr_deriv (by ring)
    have hsum_eq : (fun s ↦ lienardTotalEnergy V (x s)) = fun s ↦ V (x s 0) + x s 1 ^ 2 / 2 := by
      funext s; exact lienardTotalEnergy_apply V (x s)
    rw [hsum_eq]
    exact (hVd.add hx1d).congr_deriv (by ring)
  have hint_diff : IntervalIntegrable
      (fun t ↦ F t * x t 1 - μ * (h (x t 0) * x t 1 ^ 2)) volume 0 tf :=
    hF_int.sub (hnc_int.const_mul μ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hE_cont hE_deriv hint_diff
  rw [intervalIntegral.integral_sub hF_int (hnc_int.const_mul μ),
    intervalIntegral.integral_const_mul] at hftc
  rw [totalExternalWork_apply, nonConservativeWork_apply]
  linarith

end WorkAndEnergy

/-! ### 2. Dissipative Boundary and Limit-Cycle Predicates -/

section LimitCycleAndBoundary

/-- Unique positive root `b > 0` of an even damping profile `h`, separating the active region
`h(x) < 0` on `|x| < b` from the dissipative region `h(x) ≥ 0` on `|x| ≥ b`. -/
def HasUniquePositiveRoot (h : ℝ → ℝ) (b : ℝ) : Prop :=
  0 < b ∧ h b = 0 ∧ (∀ x ∈ Ico 0 b, h x < 0) ∧ (∀ x, b < x → 0 < h x)

theorem hasUniquePositiveRoot_def (h : ℝ → ℝ) (b : ℝ) :
    HasUniquePositiveRoot h b =
      (0 < b ∧ h b = 0 ∧ (∀ x ∈ Ico 0 b, h x < 0) ∧ (∀ x, b < x → 0 < h x)) := by
  unfold HasUniquePositiveRoot; rfl

@[simp, grind =]
theorem hasUniquePositiveRoot_iff {h : ℝ → ℝ} {b : ℝ} :
    HasUniquePositiveRoot h b ↔
      0 < b ∧ h b = 0 ∧ (∀ x ∈ Ico 0 b, h x < 0) ∧ (∀ x, b < x → 0 < h x) := by
  unfold HasUniquePositiveRoot; exact Iff.rfl

theorem HasUniquePositiveRoot.pos {h : ℝ → ℝ} {b : ℝ} (hb : HasUniquePositiveRoot h b) :
    0 < b := (hasUniquePositiveRoot_iff.mp hb).1

theorem HasUniquePositiveRoot.root {h : ℝ → ℝ} {b : ℝ} (hb : HasUniquePositiveRoot h b) :
    h b = 0 := (hasUniquePositiveRoot_iff.mp hb).2.1

theorem HasUniquePositiveRoot.nonneg_iff {h : ℝ → ℝ} {b : ℝ} (heven : Function.Even h)
    (hb : HasUniquePositiveRoot h b) {x : ℝ} : 0 ≤ h x ↔ b ≤ |x| := by
  rw [hasUniquePositiveRoot_iff] at hb
  have he : h x = h |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, heven x]
  rw [he]
  constructor
  · intro hhx
    by_contra hlt
    rw [not_le] at hlt
    exact (hb.2.2.1 |x| ⟨abs_nonneg x, hlt⟩).not_ge hhx
  · intro hbx
    rcases eq_or_lt_of_le hbx with h_eq | h_gt
    · rw [← h_eq, hb.2.1]
    · exact (hb.2.2.2 |x| h_gt).le

theorem HasUniquePositiveRoot.pos_iff {h : ℝ → ℝ} {b : ℝ} (heven : Function.Even h)
    (hb : HasUniquePositiveRoot h b) {x : ℝ} : 0 < h x ↔ b < |x| := by
  rw [hasUniquePositiveRoot_iff] at hb
  have he : h x = h |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, heven x]
  rw [he]
  constructor
  · intro hhx
    by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · rw [h_eq, hb.2.1] at hhx; exact lt_irrefl 0 hhx
    · exact (hb.2.2.1 |x| ⟨abs_nonneg x, h_lt⟩).not_gt hhx
  · intro hbx; exact hb.2.2.2 |x| hbx

theorem HasUniquePositiveRoot.eq_zero_iff {h : ℝ → ℝ} {b : ℝ} (heven : Function.Even h)
    (hb : HasUniquePositiveRoot h b) {x : ℝ} : h x = 0 ↔ |x| = b := by
  conv_rhs => rw [le_antisymm_iff]
  constructor
  · intro h0
    refine ⟨?_, ?_⟩
    · by_contra hgt
      rw [not_le] at hgt
      exact (hb.pos_iff heven).mpr hgt |>.ne' h0
    · exact (hb.nonneg_iff heven).mp h0.ge
  · rintro ⟨h1, h2⟩
    have heq : |x| = b := le_antisymm h1 h2
    have he : h x = h |x| := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, heven x]
    rw [he, heq, hb.root]

/-- The van der Pol damping profile `h(x) = x² - 1` has unique positive root `b = 1`. -/
theorem hasUniquePositiveRoot_vanDerPol :
    HasUniquePositiveRoot ODE.vanDerPolDamping 1 := by
  rw [hasUniquePositiveRoot_iff]
  refine ⟨zero_lt_one, by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [ODE.vanDerPolDamping_apply]; nlinarith [hx.1, hx.2]
  · simp only [ODE.vanDerPolDamping_apply]; nlinarith

/-- A nonconstant `T`-periodic orbit `γ` of the autonomous Liénard field
`ODE.classicalLienardField μ h V` representing the system's limit cycle. -/
def IsLienardLimitCycle (μ : ℝ) (h V : ℝ → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧
    ∀ t : ℝ, HasDerivAt γ (ODE.classicalLienardField μ h V (γ t)) t

theorem isLienardLimitCycle_def (μ : ℝ) (h V : ℝ → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    IsLienardLimitCycle μ h V γ T =
      (0 < T ∧ Function.Periodic γ T ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧
        ∀ t : ℝ, HasDerivAt γ (ODE.classicalLienardField μ h V (γ t)) t) := by
  unfold IsLienardLimitCycle; rfl

@[simp, grind =]
theorem isLienardLimitCycle_iff {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} :
    IsLienardLimitCycle μ h V γ T ↔
      0 < T ∧ Function.Periodic γ T ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧
        ∀ t : ℝ, HasDerivAt γ (ODE.classicalLienardField μ h V (γ t)) t := by
  unfold IsLienardLimitCycle; exact Iff.rfl

/-- A point-reflection symmetric Liénard limit cycle (`-range γ = range γ`). -/
def IsSymmLienardLimitCycle (μ : ℝ) (h V : ℝ → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : Prop :=
  IsLienardLimitCycle μ h V γ T ∧ ∀ p, p ∈ Set.range γ → -p ∈ Set.range γ

theorem isSymmLienardLimitCycle_def (μ : ℝ) (h V : ℝ → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    IsSymmLienardLimitCycle μ h V γ T =
      (IsLienardLimitCycle μ h V γ T ∧ ∀ p, p ∈ Set.range γ → -p ∈ Set.range γ) := by
  unfold IsSymmLienardLimitCycle; rfl

@[simp, grind =]
theorem isSymmLienardLimitCycle_iff {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} :
    IsSymmLienardLimitCycle μ h V γ T ↔
      IsLienardLimitCycle μ h V γ T ∧ ∀ p, p ∈ Set.range γ → -p ∈ Set.range γ := by
  unfold IsSymmLienardLimitCycle; exact Iff.rfl

/-- Maximum position amplitude `x_ℓc^{max}` attained along a periodic orbit `γ`. -/
noncomputable def limitCycleMaxAmp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (Set.range fun t ↦ γ t 0)

theorem limitCycleMaxAmp_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    limitCycleMaxAmp γ = sSup (Set.range fun t ↦ γ t 0) := by
  unfold limitCycleMaxAmp; rfl

/-- Minimum position `x_ℓc^{min}` attained along a periodic orbit `γ`. -/
noncomputable def limitCycleMinAmp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (Set.range fun t ↦ γ t 0)

theorem limitCycleMinAmp_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    limitCycleMinAmp γ = sInf (Set.range fun t ↦ γ t 0) := by
  unfold limitCycleMinAmp; rfl

/-- Post-synchronization phase-space trajectory splicing a driven trajectory `x` on `[0, t_f]` to
the autonomous limit-cycle evolution `γ(t_lc + (t - t_f))` for `t > t_f` (Section 2, line 183). -/
noncomputable def postSyncTraj (tf : ℝ) (x γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t_lc t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if t ≤ tf then x t else γ (t_lc + (t - tf))

theorem postSyncTraj_def (tf : ℝ) (x γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t_lc t : ℝ) :
    postSyncTraj tf x γ t_lc t = if t ≤ tf then x t else γ (t_lc + (t - tf)) := by
  unfold postSyncTraj; rfl

@[simp, grind =]
theorem postSyncTraj_apply (tf : ℝ) (x γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t_lc t : ℝ) :
    postSyncTraj tf x γ t_lc t = if t ≤ tf then x t else γ (t_lc + (t - tf)) := by
  unfold postSyncTraj; rfl

/-- Driving protocol switched off (`F(t) = 0`) for `t ≥ t_f` once synchronization is reached. -/
noncomputable def postSyncForce (tf : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < tf then F t else 0

theorem postSyncForce_def (tf : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    postSyncForce tf F t = if t < tf then F t else 0 := by
  unfold postSyncForce; rfl

@[simp, grind =]
theorem postSyncForce_apply (tf : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    postSyncForce tf F t = if t < tf then F t else 0 := by
  unfold postSyncForce; rfl

/-- Once `x(t_f) = γ(t_lc)` reaches the limit cycle, `postSyncTraj` remains on `Set.range γ` for
all `t ≥ t_f`. -/
theorem postSyncTraj_mem_limitCycle {tf t_lc : ℝ} {x γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxf : x tf = γ t_lc) {t : ℝ} (ht : tf ≤ t) :
    postSyncTraj tf x γ t_lc t ∈ Set.range γ := by
  rw [postSyncTraj_apply]
  split_ifs with hle
  · rw [le_antisymm hle ht, hxf]; exact ⟨t_lc, rfl⟩
  · exact ⟨t_lc + (t - tf), rfl⟩

private lemma ite_true {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Switching off the driving force at `t = t_f` produces an admissible driven Liénard trajectory
on `[0, t₁]` for every `t₁ ≥ t_f` with zero additional external work after `t_f`. -/
theorem isDrivenLienardTraj_postSync {μ : ℝ} {h V F : ℝ → ℝ} {tf t₁ t_lc T : ℝ}
    {x γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hh : Continuous h)
    (htraj : IsDrivenLienardTraj μ h V F tf x) (hγ : IsLienardLimitCycle μ h V γ T)
    (hxf : x tf = γ t_lc) (ht₁ : tf ≤ t₁) :
    IsDrivenLienardTraj μ h V (postSyncForce tf F) t₁ (postSyncTraj tf x γ t_lc) ∧
      totalExternalWork (postSyncForce tf F) t₁ (postSyncTraj tf x γ t_lc) =
        totalExternalWork F tf x := by
  classical
  rcases isDrivenLienardTraj_iff.mp htraj with ⟨htf, hx_cont, hF_int, hnc_int, B, hode⟩
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (ODE.classicalLienardField μ h V (γ s)) s :=
    (isLienardLimitCycle_iff.mp hγ).2.2.2
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ_deriv s).continuousAt
  have hshift_cont : Continuous fun t ↦ γ (t_lc + (t - tf)) :=
    hγ_cont.comp (continuous_const.add (continuous_id.sub continuous_const))
  have hp_cont : ContinuousOn (postSyncTraj tf x γ t_lc) (Icc 0 t₁) := by
    have hunion : Icc 0 tf ∪ Icc tf t₁ = Icc 0 t₁ := Icc_union_Icc_eq_Icc htf ht₁
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hx_cont.congr fun t ht ↦ by rw [postSyncTraj_apply, ite_true ht.2]
    · refine hshift_cont.continuousOn.congr fun t ht ↦ ?_
      dsimp only
      rw [postSyncTraj_apply]
      split_ifs with hle
      · have h_eq : t = tf := le_antisymm hle ht.1
        rw [h_eq, hxf, sub_self, add_zero]
      · rfl
  have hFp_left : IntervalIntegrable
      (fun t ↦ postSyncForce tf F t * postSyncTraj tf x γ t_lc t 1) volume 0 tf := by
    refine hF_int.congr_ae ?_
    have hne : ∀ᵐ t ∂volume.restrict (uIoc 0 tf), t ≠ tf :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton tf))
    filter_upwards [hne, ae_restrict_mem measurableSet_uIoc] with t ht_ne ht_mem
    rw [uIoc_of_le htf] at ht_mem
    have hlt : t < tf := lt_of_le_of_ne ht_mem.2 ht_ne
    rw [postSyncForce_apply, ite_true hlt, postSyncTraj_apply, ite_true hlt.le]
  have hFp_right_eq : EqOn (fun t ↦ postSyncForce tf F t * postSyncTraj tf x γ t_lc t 1)
      (fun _ ↦ 0) (uIoc tf t₁) := fun t ht ↦ by
    rw [uIoc_of_le ht₁] at ht
    dsimp only
    rw [postSyncForce_apply, ite_false ht.1.not_gt, zero_mul]
  have hFp_right : IntervalIntegrable
      (fun t ↦ postSyncForce tf F t * postSyncTraj tf x γ t_lc t 1) volume tf t₁ :=
    intervalIntegrable_const.congr (fun t ht ↦ (hFp_right_eq ht).symm)
  have hnc_left : IntervalIntegrable
      (fun t ↦ h (postSyncTraj tf x γ t_lc t 0) * postSyncTraj tf x γ t_lc t 1 ^ 2)
      volume 0 tf :=
    hnc_int.congr fun t ht ↦ by
      rw [uIoc_of_le htf] at ht
      dsimp only
      rw [postSyncTraj_apply, ite_true ht.2]
  have hnc_right : IntervalIntegrable
      (fun t ↦ h (postSyncTraj tf x γ t_lc t 0) * postSyncTraj tf x γ t_lc t 1 ^ 2)
      volume tf t₁ := by
    have hp_sub : ContinuousOn (postSyncTraj tf x γ t_lc) (Icc tf t₁) :=
      hp_cont.mono (Icc_subset_Icc_left htf)
    have hc := ODE.continuousOn_iff_coord.mp hp_sub
    exact ((hh.comp_continuousOn hc.1).mul (hc.2.pow 2)).intervalIntegrable_of_Icc ht₁
  refine ⟨isDrivenLienardTraj_iff.mpr ⟨htf.trans ht₁, hp_cont, hFp_left.trans hFp_right,
      hnc_left.trans hnc_right, insert tf B, fun t ht ↦ ?_⟩, ?_⟩
  · have ht_ne_tf : t ≠ tf := by
      rintro rfl; exact ht.2 (Finset.mem_coe.mpr (Finset.mem_insert_self t B))
    have ht_not_B : t ∉ (B : Set ℝ) := fun hm ↦
      ht.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm))
    rcases lt_or_gt_of_ne ht_ne_tf with hlt | hgt
    · have hev : postSyncTraj tf x γ t_lc =ᶠ[𝓝 t] x :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
          rw [postSyncTraj_apply, ite_true hs.out.le]
      have hd := (hode t ⟨⟨ht.1.1, hlt⟩, ht_not_B⟩).congr_of_eventuallyEq hev
      rwa [postSyncForce_apply, ite_true hlt, postSyncTraj_apply, ite_true hlt.le]
    · have hsh : HasDerivAt (fun s ↦ t_lc + (s - tf)) 1 t :=
        (((hasDerivAt_id t).sub_const tf).const_add t_lc).congr_deriv (by ring)
      have hev : postSyncTraj tf x γ t_lc =ᶠ[𝓝 t] fun s ↦ γ (t_lc + (s - tf)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
          rw [postSyncTraj_apply, ite_false hs.out.not_ge]
      have hd := ((hγ_deriv (t_lc + (t - tf))).scomp t hsh).congr_of_eventuallyEq hev
      rw [one_smul] at hd
      refine hd.congr_deriv ?_
      rw [postSyncForce_apply, ite_false hgt.not_gt, postSyncTraj_apply, ite_false hgt.not_ge,
        ODE.vec2_ext_iff]
      simp
  · rw [totalExternalWork_apply, totalExternalWork_apply,
      ← intervalIntegral.integral_add_adjacent_intervals hFp_left hFp_right]
    have h1 : ∫ t in (0 : ℝ)..tf, postSyncForce tf F t * postSyncTraj tf x γ t_lc t 1 =
        ∫ t in (0 : ℝ)..tf, F t * x t 1 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton tf)] with t ht_ne ht_mem
      rw [uIoc_of_le htf] at ht_mem
      have hlt : t < tf := lt_of_le_of_ne ht_mem.2 ht_ne
      rw [postSyncForce_apply, ite_true hlt, postSyncTraj_apply, ite_true hlt.le]
    have h2 : ∫ t in tf..t₁, postSyncForce tf F t * postSyncTraj tf x γ t_lc t 1 = 0 := by
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ hFp_right_eq ht),
        intervalIntegral.integral_zero]
    rw [h1, h2, add_zero]

end LimitCycleAndBoundary

/-! ### 3. Heaviside Step Function and Damping-Root Primitives `g(x)` -/

section StepAndPrimitives

/-- Heaviside step function: `H(x) = 1` for `x > 0` and `H(x) = 0` for `x ≤ 0`. -/
noncomputable def heaviside (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := by
  unfold heaviside; rfl

@[simp]
theorem heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  rw [heaviside_def]; split_ifs; rfl

@[simp]
theorem heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := by
  rw [heaviside_def]; split_ifs with h
  · exact absurd h hx.not_gt
  · rfl

theorem heaviside_nonneg (x : ℝ) : 0 ≤ heaviside x := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [heaviside_of_pos hx]; exact zero_le_one
  · rw [heaviside_of_nonpos hx]

/-- Explicit van der Pol optimal-path primitive
`g(x) = (x √(x² - 1) - log |x + √(x² - 1)|) / 2` from Section 3.2. -/
noncomputable def vanDerPolG (x : ℝ) : ℝ :=
  (x * Real.sqrt (x ^ 2 - 1) - Real.log |x + Real.sqrt (x ^ 2 - 1)|) / 2

theorem vanDerPolG_def (x : ℝ) :
    vanDerPolG x = (x * Real.sqrt (x ^ 2 - 1) - Real.log |x + Real.sqrt (x ^ 2 - 1)|) / 2 := by
  unfold vanDerPolG; rfl

@[simp, grind =]
theorem vanDerPolG_apply (x : ℝ) :
    vanDerPolG x = (x * Real.sqrt (x ^ 2 - 1) - Real.log |x + Real.sqrt (x ^ 2 - 1)|) / 2 := by
  unfold vanDerPolG; rfl

theorem vanDerPolG_one : vanDerPolG 1 = 0 := by
  rw [vanDerPolG_apply]; norm_num

theorem vanDerPolG_neg_one : vanDerPolG (-1) = 0 := by
  rw [vanDerPolG_apply]; norm_num

/-- Odd symmetry of `vanDerPolG` on `{x | 1 ≤ |x|}`. -/
theorem vanDerPolG_neg {x : ℝ} (hx : 1 ≤ |x|) : vanDerPolG (-x) = -vanDerPolG x := by
  have hx2 : 1 ≤ x ^ 2 := by
    have : (1 : ℝ) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ zero_le_one hx 2
    simpa [sq_abs] using this
  have hdiff : 0 ≤ x ^ 2 - 1 := sub_nonneg.mpr hx2
  have hprod : (x - Real.sqrt (x ^ 2 - 1)) * (x + Real.sqrt (x ^ 2 - 1)) = 1 := by
    nlinarith [Real.sq_sqrt hdiff]
  have habs_inv : |-x + Real.sqrt ((-x) ^ 2 - 1)| = |x + Real.sqrt (x ^ 2 - 1)|⁻¹ := by
    have h1 : -x + Real.sqrt ((-x) ^ 2 - 1) = -(x - Real.sqrt (x ^ 2 - 1)) := by
      rw [neg_sq]; ring
    rw [h1, abs_neg, ← abs_inv]
    congr 1
    exact eq_inv_of_mul_eq_one_left hprod
  rw [vanDerPolG_apply, vanDerPolG_apply, habs_inv, neg_sq, Real.log_inv]
  ring

/-- Odd-symmetric Liénard primitive `g(x) = sgn(x) ∫_b^{|x|} √(h(s)) ds` normalized by `g(±b) = 0`,
satisfying `g'(x) = √(h(x))` for `|x| > b`. -/
noncomputable def lienardG (h : ℝ → ℝ) (b x : ℝ) : ℝ :=
  if 0 < x then ∫ s in b..x, Real.sqrt (h s)
  else if x < 0 then -(∫ s in b..(-x), Real.sqrt (h s))
  else 0

theorem lienardG_def (h : ℝ → ℝ) (b x : ℝ) :
    lienardG h b x =
      (if 0 < x then ∫ s in b..x, Real.sqrt (h s)
      else if x < 0 then -(∫ s in b..(-x), Real.sqrt (h s))
      else 0) := by
  unfold lienardG; rfl

@[simp]
theorem lienardG_zero (h : ℝ → ℝ) (b : ℝ) : lienardG h b 0 = 0 := by
  rw [lienardG_def]; simp

theorem lienardG_of_pos {h : ℝ → ℝ} {b x : ℝ} (hx : 0 < x) :
    lienardG h b x = ∫ s in b..x, Real.sqrt (h s) := by
  rw [lienardG_def]; split_ifs; rfl

theorem lienardG_of_neg {h : ℝ → ℝ} {b x : ℝ} (hx : x < 0) :
    lienardG h b x = -(∫ s in b..(-x), Real.sqrt (h s)) := by
  rw [lienardG_def]; split_ifs with h1
  · exact absurd h1 hx.not_gt
  · rfl

theorem lienardG_neg (h : ℝ → ℝ) (b x : ℝ) : lienardG h b (-x) = -lienardG h b x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [lienardG_of_neg hx, lienardG_of_pos (neg_pos.mpr hx), neg_neg]
  · simp
  · rw [lienardG_of_pos hx, lienardG_of_neg (neg_lt_zero.mpr hx), neg_neg]

theorem lienardG_at_root {h : ℝ → ℝ} {b : ℝ} (hb : 0 < b) : lienardG h b b = 0 := by
  rw [lienardG_of_pos hb, intervalIntegral.integral_same]

theorem lienardG_at_neg_root {h : ℝ → ℝ} {b : ℝ} (hb : 0 < b) : lienardG h b (-b) = 0 := by
  rw [lienardG_neg, lienardG_at_root hb, neg_zero]

/-- Derivative of `vanDerPolG` on `{x | 1 < |x|}` is `√(x² - 1)`. -/
theorem hasDerivAt_vanDerPolG {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt vanDerPolG (Real.sqrt (x ^ 2 - 1)) x := by
  have hx_pos_case : ∀ u : ℝ, 1 < u → HasDerivAt vanDerPolG (Real.sqrt (u ^ 2 - 1)) u := by
    intro u hu
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr hu2
    have hsum_pos : 0 < u + Real.sqrt (u ^ 2 - 1) := by linarith
    have hrad : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).sub_const 1
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1))
        (u / Real.sqrt (u ^ 2 - 1)) u :=
      (hrad.sqrt hu2.ne').congr_deriv (by field_simp [hsqrt_pos.ne'])
    have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (t ^ 2 - 1))
        (Real.sqrt (u ^ 2 - 1) + u * (u / Real.sqrt (u ^ 2 - 1))) u := by
      simpa using (hasDerivAt_id u).fun_mul hsq
    have harg : HasDerivAt (fun t : ℝ ↦ t + Real.sqrt (t ^ 2 - 1))
        (1 + u / Real.sqrt (u ^ 2 - 1)) u :=
      (hasDerivAt_id u).fun_add hsq
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t + Real.sqrt (t ^ 2 - 1)))
        ((1 + u / Real.sqrt (u ^ 2 - 1)) / (u + Real.sqrt (u ^ 2 - 1))) u :=
      (harg.log hsum_pos.ne').congr_deriv (by ring)
    have hlog_abs : HasDerivAt (fun t : ℝ ↦ Real.log |t + Real.sqrt (t ^ 2 - 1)|)
        ((1 + u / Real.sqrt (u ^ 2 - 1)) / (u + Real.sqrt (u ^ 2 - 1))) u := by
      refine hlog.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [abs_of_pos (add_pos_of_pos_of_nonneg ht_pos (Real.sqrt_nonneg _))]
    have htot : HasDerivAt (fun t : ℝ ↦
        (t * Real.sqrt (t ^ 2 - 1) - Real.log |t + Real.sqrt (t ^ 2 - 1)|) / 2)
        (Real.sqrt (u ^ 2 - 1)) u := by
      refine ((hprod.fun_sub hlog_abs).div_const 2).congr_deriv ?_
      have hsq_eq : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt hu2.le
      field_simp [hsqrt_pos.ne', hsum_pos.ne']
      nlinarith
    have heq : vanDerPolG = fun t : ℝ ↦
        (t * Real.sqrt (t ^ 2 - 1) - Real.log |t + Real.sqrt (t ^ 2 - 1)|) / 2 := by
      funext t; exact vanDerPolG_apply t
    rwa [← heq] at htot
  have hx_ne : x ≠ 0 := by
    intro h0; subst h0; norm_num at hx
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · have hux : 1 < -x := by rwa [abs_of_neg hx_neg] at hx
    have hcomp := (hx_pos_case (-x) hux).scomp x (hasDerivAt_neg x)
    have hneg_comp : HasDerivAt (fun t : ℝ ↦ -vanDerPolG (-t))
        (Real.sqrt ((-x) ^ 2 - 1)) x := by
      simpa [Function.comp_def] using hcomp.fun_neg
    refine (hneg_comp.congr_of_eventuallyEq ?_).congr_deriv (by rw [neg_sq])
    filter_upwards [Iio_mem_nhds (by linarith [hux] : x < -1)] with t ht
    have h1t : 1 ≤ |t| := by rw [abs_of_neg (by linarith [ht.out])]; linarith [ht.out]
    rw [vanDerPolG_neg h1t, neg_neg]
  · rw [abs_of_pos hx_pos] at hx
    exact hx_pos_case x hx

/-- Equivalence between the explicit van der Pol primitive `vanDerPolG` and the general integral
primitive `lienardG ODE.vanDerPolDamping 1` on `{x | 1 ≤ |x|}`. -/
theorem vanDerPolG_eq_lienardG {x : ℝ} (hx : 1 ≤ |x|) :
    vanDerPolG x = lienardG ODE.vanDerPolDamping 1 x := by
  have hpos_eq : ∀ u : ℝ, 1 ≤ u → vanDerPolG u = lienardG ODE.vanDerPolDamping 1 u := by
    intro u hu
    rw [lienardG_of_pos (zero_lt_one.trans_le hu)]
    have hcont : ContinuousOn vanDerPolG (Icc 1 u) := by
      intro s hs
      have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
      have hsum_pos : 0 < s + Real.sqrt (s ^ 2 - 1) :=
        add_pos_of_pos_of_nonneg hs_pos (Real.sqrt_nonneg _)
      have heq : vanDerPolG = fun t : ℝ ↦
          (t * Real.sqrt (t ^ 2 - 1) - Real.log |t + Real.sqrt (t ^ 2 - 1)|) / 2 := by
        funext t; exact vanDerPolG_apply t
      rw [heq]
      have hlog_ca : ContinuousAt
          (fun t : ℝ ↦ Real.log |t + Real.sqrt (t ^ 2 - 1)|) s :=
        ((continuousAt_id.add (((continuousAt_id.pow 2).sub continuousAt_const).sqrt)).abs).log
          (abs_ne_zero.mpr hsum_pos.ne')
      exact ((continuousAt_id.mul (((continuousAt_id.pow 2).sub continuousAt_const).sqrt)).sub
        hlog_ca).div_const 2 |>.continuousWithinAt
    have hderiv : ∀ s ∈ Ioo 1 u, HasDerivAt vanDerPolG (Real.sqrt (ODE.vanDerPolDamping s)) s := by
      intro s hs
      rw [ODE.vanDerPolDamping_apply]
      exact hasDerivAt_vanDerPolG (by rw [abs_of_pos (zero_lt_one.trans hs.1)]; exact hs.1)
    have hint : IntervalIntegrable (fun s ↦ Real.sqrt (ODE.vanDerPolDamping s)) volume 1 u :=
      (Real.continuous_sqrt.comp
        ((continuous_id.pow 2).sub continuous_const)).intervalIntegrable 1 u
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hcont hderiv hint
    rw [vanDerPolG_one, sub_zero] at hftc
    exact hftc.symm
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    exact hpos_eq x hx
  · have hux : 1 ≤ -x := by rwa [abs_of_nonpos hx0] at hx
    have hux_abs : 1 ≤ |-x| := by rwa [abs_of_nonneg (by linarith)]
    rw [← neg_neg x, vanDerPolG_neg hux_abs, lienardG_neg, hpos_eq (-x) hux]

end StepAndPrimitives

end Papers.arxiv_2407_03435
