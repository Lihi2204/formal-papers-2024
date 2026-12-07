module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v2), https://arxiv.org/abs/2411.12232v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic

/-!
# Acid-Mediated Cancer Invasion PDE Hierarchy and 3D Traveling-Wave ODE Model

This module formalizes under standard Lean axioms the hierarchy of reaction--diffusion partial
differential equation (PDE) models of acid-mediated cancer invasion, initial-value and front-speed
asymptotic structures, and the reduction to the three-dimensional autonomous traveling-wave ordinary
differential equation (ODE) system studied by Yuhui Chen and Michael C. Dallaston in
`arXiv:2411.12232v2`.

## Main declarations

* `Papers.arxiv_2411_12232.IsFisherKPPSolution`: classical Fisher--KPP PDE solutions on `t > 0`.
* `Papers.arxiv_2411_12232.fkppSelectedSpeed`: Aronson--Weinberger wavespeed selection function
  for exponentially decaying initial data `e^{-a x}`.
* `Papers.arxiv_2411_12232.fkppCutoffFactor`,
  `Papers.arxiv_2411_12232.IsFisherKPPCutoffSolution`,
  `Papers.arxiv_2411_12232.fkppCutoffAsymptoticSpeed`: Brunet--Derrida Fisher--KPP cut-off PDE and
  logarithmic wavespeed shift `2 - π² / (log ε)²`.
* `Papers.arxiv_2411_12232.IsGatenbyGawlinskiSolution`,
  `Papers.arxiv_2411_12232.IsMasciaSolution`,
  `Papers.arxiv_2411_12232.IsColsonSolution`: three-species Gatenby--Gawlinski model and its
  two-species Mascia and Colson reductions with cross-diffusion flux `∂_x ((1 - v) ∂_x u)`.
* `Papers.arxiv_2411_12232.IsAcidInvasionPDESolution`,
  `Papers.arxiv_2411_12232.SatisfiesUniformResidentIC`: the two-species acid-mediated cancer
  invasion PDE system and spatially localized / uniform resident initial conditions, together with
  exact integration of `∂_t v = -γ u v`, preservation of non-degenerate diffusion `0 < v < 1`, and
  exact reduction to Fisher--KPP when `v = 0`.
* `Papers.arxiv_2411_12232.bramsonFrontAsymptotic`: logarithmic front-position asymptotic ansatz
  `x_f(t) = c t + k₀ log t + k₁ + o(1)` and recovery of the asymptotic speed `x_f(t) / t → c`.
* `Papers.arxiv_2411_12232.invasionODEField`,
  `Papers.arxiv_2411_12232.IsTravelingWaveODESolution`: the 3D autonomous traveling-wave ODE
  vector field on `Fin 3 → ℝ` and its solution predicate, together with `C^n` smoothness off
  `{V = 1}` and exact equivalence with traveling-wave solutions `(x, t) ↦ (U(x - c t), V(x - c t))`
  of the acid-invasion PDE.
* `Papers.arxiv_2411_12232.invadedEquilibrium`,
  `Papers.arxiv_2411_12232.residentEquilibrium`: exact equilibrium classification in `{V ≠ 1}`,
  isolation of `(1, 0, 0)`, and non-isolation along the `V`-axis `(0, V_∞, 0)`.
* `Papers.arxiv_2411_12232.IsHeteroclinicTravelingWave`: heteroclinic traveling fronts connecting
  `(1, 0, 0)` at `-∞` to `(0, V_∞, 0)` at `+∞`, monotonicity and exponential integral formula for
  `V`, exact collapse to Fisher--KPP at `V_∞ = 0`, and non-degenerate witness constructed from
  `TauCeti.PDE.kppFront`.

## Source correspondence

* Section 1 (`article.tex`, lines 36--119): Fisher--KPP PDE (`eq:fkpp`), wavespeed selection,
  Brunet--Derrida cut-off model (`eq:fkppCutoff`, `eq:fkppCutoffSpeed`), Gatenby--Gawlinski system
  (`eqs:gg`), Mascia model (`eq:mascia`), Colson model (`eq:colson`), and the main acid-mediated
  invasion PDE system (`eqs:PDEs`, `eq:uPDE`, `eq:vPDE`).
* Section 2 (`article.tex`, lines 120--153): initial conditions (`eq:IC`), reduction to Fisher--KPP
  at `v₀ = 0`, non-degeneracy for `0 < v₀ < 1`, and logarithmic front fit (`eq:waveSpeedFit`).
* Section 3 (`article.tex`, lines 205--246): traveling-wave coordinate `z = x - c t`, 3D autonomous
  ODE system (`eqs:odeSystem`, `eq:Ueq`--`eq:Weq`), isolated and non-isolated equilibria, and
  heteroclinic traveling-wave properties including reduction at `V_∞ = 0`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_12232

open Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### 1. Fisher--KPP PDE, Wavespeed Selection, and Cut-Off Perturbation -/

/-- Classical solution of the one-dimensional nondimensional Fisher--KPP equation
`∂_t u = ∂_x² u + u (1 - u)` on `x ∈ ℝ` and `t > 0`, with explicit temporal differentiability and
spatial `C²` regularity so that no derivative is totalized junk. -/
def IsFisherKPPSolution (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv fun y ↦ u y t) x ∧
      deriv (fun s ↦ u x s) t = deriv (deriv fun y ↦ u y t) x + u x t * (1 - u x t)

theorem isFisherKPPSolution_def (u : ℝ → ℝ → ℝ) :
    IsFisherKPPSolution u = ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (deriv fun y ↦ u y t) x ∧
        deriv (fun s ↦ u x s) t = deriv (deriv fun y ↦ u y t) x + u x t * (1 - u x t) := by rfl

@[simp, grind =]
theorem isFisherKPPSolution_iff (u : ℝ → ℝ → ℝ) :
    IsFisherKPPSolution u ↔ ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (deriv fun y ↦ u y t) x ∧
        deriv (fun s ↦ u x s) t = deriv (deriv fun y ↦ u y t) x + u x t * (1 - u x t) := Iff.rfl

/-- The Aronson--Weinberger Fisher--KPP selected wavespeed as a function of the spatial exponential
decay rate `a`: `2` when `1 ≤ a` and `a + 1 / a` when `a < 1`. -/
def fkppSelectedSpeed (a : ℝ) : ℝ := if 1 ≤ a then 2 else a + 1 / a

theorem fkppSelectedSpeed_def (a : ℝ) :
    fkppSelectedSpeed a = if 1 ≤ a then 2 else a + 1 / a := by rfl

@[simp, grind =]
theorem fkppSelectedSpeed_of_one_le {a : ℝ} (ha : 1 ≤ a) : fkppSelectedSpeed a = 2 := by
  rw [fkppSelectedSpeed_def, ite_eq_left ha]

@[simp, grind =]
theorem fkppSelectedSpeed_of_lt_one {a : ℝ} (ha : a < 1) : fkppSelectedSpeed a = a + 1 / a := by
  rw [fkppSelectedSpeed_def, ite_eq_right (not_le_of_gt ha)]

theorem fkppSelectedSpeed_one : fkppSelectedSpeed 1 = 2 := fkppSelectedSpeed_of_one_le le_rfl

/-- The Fisher--KPP selected wavespeed is continuous on `(0, ∞)` (including at `a = 1`). -/
theorem continuousOn_fkppSelectedSpeed : ContinuousOn fkppSelectedSpeed (Ioi 0) := by
  intro a ha
  change 0 < a at ha
  rcases lt_trichotomy a 1 with hlt | rfl | hgt
  · have hcongr : fkppSelectedSpeed =ᶠ[𝓝 a] fun x ↦ x + 1 / x := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ha, hlt⟩] with x hx
      exact fkppSelectedSpeed_of_lt_one hx.2
    exact ((continuousAt_id.add (continuousAt_const.div continuousAt_id ha.ne')).congr
      hcongr.symm).continuousWithinAt
  · rw [ContinuousWithinAt, fkppSelectedSpeed_one, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), fun x _ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_or_gt 1 x with hx1 | hx1
    · rw [fkppSelectedSpeed_of_one_le hx1, sub_self, abs_zero]; exact hε
    · rw [fkppSelectedSpeed_of_lt_one hx1]
      have h1 : |x - 1| < 1 / 2 := hdist.trans_le (min_le_left _ _)
      have h2 : |x - 1| < ε / 2 := hdist.trans_le (min_le_right _ _)
      have hx_gt_half : 1 / 2 < x := by rw [abs_lt] at h1; linarith
      have hx_pos : 0 < x := by linarith
      have hcalc : x + 1 / x - 2 = (x - 1) ^ 2 / x := by field_simp [hx_pos.ne']; ring
      rw [hcalc, abs_div, abs_sq, abs_of_pos hx_pos, div_lt_iff₀ hx_pos]
      have hsq : (x - 1) ^ 2 ≤ (1 / 2) * |x - 1| := by rw [← sq_abs]; nlinarith [abs_nonneg (x - 1)]
      nlinarith
  · have hcongr : fkppSelectedSpeed =ᶠ[𝓝 a] fun _ ↦ (2 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
      exact fkppSelectedSpeed_of_one_le hx.le
    exact (continuousAt_const.congr hcongr.symm).continuousWithinAt

/-- Continuity of `fkppSelectedSpeed` at the critical decay rate `a = 1`. -/
theorem continuousAt_fkppSelectedSpeed_one : ContinuousAt fkppSelectedSpeed 1 :=
  (continuousOn_fkppSelectedSpeed 1 one_pos).continuousAt (Ioi_mem_nhds one_pos)

/-- For every positive decay rate `a > 0`, `2 ≤ fkppSelectedSpeed a`. -/
theorem two_le_fkppSelectedSpeed {a : ℝ} (ha : 0 < a) : 2 ≤ fkppSelectedSpeed a := by
  rcases le_or_gt 1 a with ha1 | ha1
  · rw [fkppSelectedSpeed_of_one_le ha1]
  · rw [fkppSelectedSpeed_of_lt_one ha1]
    have h : 0 ≤ (a - 1) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
    have hid : a + 1 / a - 2 = (a - 1) ^ 2 / a := by field_simp [ha.ne']; ring
    linarith

/-- For `0 < a < 1`, the selected Fisher--KPP wavespeed strictly exceeds `2`. -/
theorem two_lt_fkppSelectedSpeed {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    2 < fkppSelectedSpeed a := by
  rw [fkppSelectedSpeed_of_lt_one ha1]
  have h : 0 < (a - 1) ^ 2 / a := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha1.ne)) ha0
  have hid : a + 1 / a - 2 = (a - 1) ^ 2 / a := by field_simp [ha0.ne']; ring
  linarith

/-- On `(0, 1]`, slower spatial decay strictly increases the selected wavespeed. -/
theorem strictAntiOn_fkppSelectedSpeed_Ioc : StrictAntiOn fkppSelectedSpeed (Ioc 0 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have ha_lt : a < 1 := hab.trans_le hb.2
  have hval_b : fkppSelectedSpeed b = b + 1 / b := by
    rcases eq_or_lt_of_le hb.2 with rfl | hblt
    · rw [fkppSelectedSpeed_one]; norm_num
    · exact fkppSelectedSpeed_of_lt_one hblt
  rw [fkppSelectedSpeed_of_lt_one ha_lt, hval_b]
  have hdiff : a + 1 / a - (b + 1 / b) = (b - a) * (1 - a * b) / (a * b) := by
    field_simp [ha0.ne', hb0.ne']; ring
  have hpos : 0 < (b - a) * (1 - a * b) / (a * b) :=
    div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (by nlinarith [hb.2]))) (mul_pos ha0 hb0)
  linarith

/-- In the steep/compactly-supported limit `a → +∞`, the selected wavespeed tends to `2`. -/
theorem tendsto_fkppSelectedSpeed_atTop : Tendsto fkppSelectedSpeed atTop (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  exact (fkppSelectedSpeed_of_one_le ha).symm

/-- The Brunet--Derrida reaction cut-off factor `f(u; ε) = 1` for `u > ε` and `0` for `u ≤ ε`. -/
def fkppCutoffFactor (ε u : ℝ) : ℝ := if ε < u then 1 else 0

theorem fkppCutoffFactor_def (ε u : ℝ) : fkppCutoffFactor ε u = if ε < u then 1 else 0 := by rfl

@[simp, grind =]
theorem fkppCutoffFactor_of_lt {ε u : ℝ} (h : ε < u) : fkppCutoffFactor ε u = 1 := by
  rw [fkppCutoffFactor_def, ite_eq_left h]

@[simp, grind =]
theorem fkppCutoffFactor_of_le {ε u : ℝ} (h : u ≤ ε) : fkppCutoffFactor ε u = 0 := by
  rw [fkppCutoffFactor_def, ite_eq_right (not_lt_of_ge h)]

/-- Classical solution of the Fisher--KPP PDE with Brunet--Derrida cut-off on `t > 0`. -/
def IsFisherKPPCutoffSolution (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv fun y ↦ u y t) x ∧
      deriv (fun s ↦ u x s) t =
        deriv (deriv fun y ↦ u y t) x + u x t * (1 - u x t) * fkppCutoffFactor ε (u x t)

theorem isFisherKPPCutoffSolution_def (ε : ℝ) (u : ℝ → ℝ → ℝ) :
    IsFisherKPPCutoffSolution ε u = ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (deriv fun y ↦ u y t) x ∧
        deriv (fun s ↦ u x s) t =
          deriv (deriv fun y ↦ u y t) x + u x t * (1 - u x t) * fkppCutoffFactor ε (u x t) := by
  rfl

@[simp, grind =]
theorem isFisherKPPCutoffSolution_iff (ε : ℝ) (u : ℝ → ℝ → ℝ) :
    IsFisherKPPCutoffSolution ε u ↔ ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (deriv fun y ↦ u y t) x ∧
        deriv (fun s ↦ u x s) t =
          deriv (deriv fun y ↦ u y t) x + u x t * (1 - u x t) * fkppCutoffFactor ε (u x t) :=
  Iff.rfl

/-- Leading-order Brunet--Derrida asymptotic wavespeed `c(ε) = 2 - π² / (log ε)²`. -/
def fkppCutoffAsymptoticSpeed (ε : ℝ) : ℝ := 2 - Real.pi ^ 2 / (Real.log ε) ^ 2

theorem fkppCutoffAsymptoticSpeed_def (ε : ℝ) :
    fkppCutoffAsymptoticSpeed ε = 2 - Real.pi ^ 2 / (Real.log ε) ^ 2 := by rfl

/-- For every `ε ∈ (0, 1)`, the logarithmic cut-off correction strictly lowers the wavespeed below
`2`. -/
theorem fkppCutoffAsymptoticSpeed_lt_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    fkppCutoffAsymptoticSpeed ε < 2 := by
  rw [fkppCutoffAsymptoticSpeed_def]
  have hpos : 0 < Real.pi ^ 2 / (Real.log ε) ^ 2 :=
    div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_ne_zero (Real.log_neg hε0 hε1).ne)
  linarith

/-- When `0 < ε < exp (-π / √2)`, the asymptotic cut-off wavespeed is strictly positive. -/
theorem fkppCutoffAsymptoticSpeed_pos {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < Real.exp (-Real.pi / Real.sqrt 2)) :
    0 < fkppCutoffAsymptoticSpeed ε := by
  rw [fkppCutoffAsymptoticSpeed_def]
  have hlog_lt : Real.log ε < -Real.pi / Real.sqrt 2 := by
    simpa [Real.log_exp] using Real.log_lt_log hε0 hε
  have hpi_div_pos : 0 < Real.pi / Real.sqrt 2 :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hneg_gt : Real.pi / Real.sqrt 2 < -Real.log ε := by
    have : -Real.pi / Real.sqrt 2 = -(Real.pi / Real.sqrt 2) := neg_div _ _
    linarith
  have hsq : (Real.pi / Real.sqrt 2) ^ 2 < (Real.log ε) ^ 2 := by
    rw [← neg_sq (Real.log ε)]
    exact pow_lt_pow_left₀ hneg_gt hpi_div_pos.le (by norm_num)
  rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
  have hlog_sq_pos : 0 < (Real.log ε) ^ 2 := lt_trans (by positivity) hsq
  have hdiv_lt : Real.pi ^ 2 / (Real.log ε) ^ 2 < 2 := (div_lt_iff₀ hlog_sq_pos).mpr (by linarith)
  linarith

/-- As `ε → 0⁺`, `fkppCutoffAsymptoticSpeed ε → 2`. -/
theorem tendsto_fkppCutoffAsymptoticSpeed_nhdsGT_zero :
    Tendsto fkppCutoffAsymptoticSpeed (𝓝[>] 0) (𝓝 2) := by
  have hsq' : Tendsto (fun ε : ℝ ↦ (-Real.log ε) ^ 2) (𝓝[>] 0) atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hsq : Tendsto (fun ε : ℝ ↦ (Real.log ε) ^ 2) (𝓝[>] 0) atTop :=
    hsq'.congr fun ε ↦ neg_sq (Real.log ε)
  have hdiv : Tendsto (fun ε : ℝ ↦ Real.pi ^ 2 / (Real.log ε) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hsub : Tendsto (fun ε : ℝ ↦ 2 - Real.pi ^ 2 / (Real.log ε) ^ 2) (𝓝[>] 0) (𝓝 2) := by
    simpa using tendsto_const_nhds.sub hdiv
  exact hsub.congr fun ε ↦ (fkppCutoffAsymptoticSpeed_def ε).symm

/-! ### 2. Hierarchy of Cancer Invasion Reaction--Diffusion PDE Systems -/

/-- Three-component Gatenby--Gawlinski acid-mediated tumour invasion PDE system on `x ∈ ℝ`,
`t > 0`, with genuine nonlinear cross-diffusion flux `∂_x ((1 - v) ∂_x u)`. -/
def IsGatenbyGawlinskiSolution (α γ₁ γ₂ D : ℝ) (u v h : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧ DifferentiableAt ℝ (fun s ↦ h x s) t ∧
      DifferentiableAt ℝ (fun y ↦ h y t) x ∧ DifferentiableAt ℝ (deriv fun y ↦ h y t) x ∧
      deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
      deriv (fun s ↦ v x s) t = γ₁ * v x t * (1 - v x t - α * h x t) ∧
      D * deriv (fun s ↦ h x s) t = γ₂ * (u x t - h x t) + deriv (deriv fun y ↦ h y t) x

theorem isGatenbyGawlinskiSolution_def (α γ₁ γ₂ D : ℝ) (u v h : ℝ → ℝ → ℝ) :
    IsGatenbyGawlinskiSolution α γ₁ γ₂ D u v h = ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧ DifferentiableAt ℝ (fun s ↦ h x s) t ∧
        DifferentiableAt ℝ (fun y ↦ h y t) x ∧ DifferentiableAt ℝ (deriv fun y ↦ h y t) x ∧
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
        deriv (fun s ↦ v x s) t = γ₁ * v x t * (1 - v x t - α * h x t) ∧
        D * deriv (fun s ↦ h x s) t = γ₂ * (u x t - h x t) + deriv (deriv fun y ↦ h y t) x := by
  rfl

@[simp, grind =]
theorem isGatenbyGawlinskiSolution_iff (α γ₁ γ₂ D : ℝ) (u v h : ℝ → ℝ → ℝ) :
    IsGatenbyGawlinskiSolution α γ₁ γ₂ D u v h ↔ ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧ DifferentiableAt ℝ (fun s ↦ h x s) t ∧
        DifferentiableAt ℝ (fun y ↦ h y t) x ∧ DifferentiableAt ℝ (deriv fun y ↦ h y t) x ∧
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
        deriv (fun s ↦ v x s) t = γ₁ * v x t * (1 - v x t - α * h x t) ∧
        D * deriv (fun s ↦ h x s) t = γ₂ * (u x t - h x t) + deriv (deriv fun y ↦ h y t) x :=
  Iff.rfl

/-- Two-species Gallay--Mascia reduced cross-diffusion model obtained in the strong acid-coupling
regime `h = u`. -/
def IsMasciaSolution (α γ₁ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
      deriv (fun s ↦ v x s) t = γ₁ * v x t * (1 - v x t - α * u x t)

theorem isMasciaSolution_def (α γ₁ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsMasciaSolution α γ₁ u v = ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
        deriv (fun s ↦ v x s) t = γ₁ * v x t * (1 - v x t - α * u x t) := by rfl

@[simp, grind =]
theorem isMasciaSolution_iff (α γ₁ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsMasciaSolution α γ₁ u v ↔ ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
        deriv (fun s ↦ v x s) t = γ₁ * v x t * (1 - v x t - α * u x t) := Iff.rfl

/-- Any Gatenby--Gawlinski solution with `h = u` has `(u, v)` solving the Mascia system. -/
theorem IsGatenbyGawlinskiSolution.to_isMasciaSolution {α γ₁ γ₂ D : ℝ} {u v : ℝ → ℝ → ℝ}
    (hgg : IsGatenbyGawlinskiSolution α γ₁ γ₂ D u v u) :
    IsMasciaSolution α γ₁ u v := by
  intro x t ht
  obtain ⟨hut, hux, hflux, hvt, -, -, -, hu_eq, hv_eq, -⟩ := hgg x t ht
  exact ⟨hut, hux, hflux, hvt, hu_eq, hv_eq⟩

/-- When `v = 0`, a Gatenby--Gawlinski solution reduces in its `u`-component to Fisher--KPP. -/
theorem IsGatenbyGawlinskiSolution.to_isFisherKPPSolution_of_v_zero
    {α γ₁ γ₂ D : ℝ} {u h : ℝ → ℝ → ℝ}
    (hgg : IsGatenbyGawlinskiSolution α γ₁ γ₂ D u 0 h) :
    IsFisherKPPSolution u := by
  intro x t ht
  obtain ⟨hut, hux, hflux, -, -, -, -, hu_eq, -, -⟩ := hgg x t ht
  have hflux_eq : (fun y ↦ (1 - (0 : ℝ → ℝ → ℝ) y t) * deriv (fun z ↦ u z t) y) =
      deriv fun z ↦ u z t := funext fun _ ↦ by simp
  rw [hflux_eq] at hflux hu_eq
  exact ⟨hut, hux, hflux, hu_eq⟩

/-- Two-species Colson model where resident cells degrade without recovery (`∂_t v = -γ u v`) and
inhibit invading-cell diffusion `(1 - v) ∂_x u` but not carrying capacity `u (1 - u)`. -/
def IsColsonSolution (γ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
      deriv (fun s ↦ v x s) t = -γ * u x t * v x t

theorem isColsonSolution_def (γ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsColsonSolution γ u v = ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
        deriv (fun s ↦ v x s) t = -γ * u x t * v x t := by rfl

@[simp, grind =]
theorem isColsonSolution_iff (γ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsColsonSolution γ u v ↔ ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t) ∧
        deriv (fun s ↦ v x s) t = -γ * u x t * v x t := Iff.rfl

/-- Rescaled Mascia resident-cell reaction converges pointwise as `ε → 0` (setting `γ₁ = ε` and
`α = γ / ε`) to the Colson degradation law `-γ u v`. -/
theorem tendsto_mascia_resident_reaction_colson (γ u_val v_val : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε * v_val * (1 - v_val - (γ / ε) * u_val)) (𝓝[≠] 0)
      (𝓝 (-γ * u_val * v_val)) := by
  have hcongr : (fun ε : ℝ ↦ ε * v_val * (1 - v_val - (γ / ε) * u_val)) =ᶠ[𝓝[≠] 0]
      fun ε : ℝ ↦ ε * v_val * (1 - v_val) - γ * u_val * v_val := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    field_simp [hε0]
  refine Tendsto.congr' hcongr.symm ?_
  have hlin : Tendsto (fun ε : ℝ ↦ ε * v_val * (1 - v_val) - γ * u_val * v_val) (𝓝 0)
      (𝓝 (0 * v_val * (1 - v_val) - γ * u_val * v_val)) :=
    (((continuous_id.mul continuous_const).mul continuous_const).sub continuous_const).tendsto 0
  simpa using hlin.mono_left nhdsWithin_le_nhds

/-- The Browning--El-Hachem--Simpson--Chen--Dallaston two-species acid-mediated cancer invasion PDE
system on `x ∈ ℝ` and `t > 0`, where resident cells inhibit both the diffusive flux `(1 - v) ∂_x u`
and the carrying capacity `u (1 - u - v)`. -/
def IsAcidInvasionPDESolution (γ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t - v x t) ∧
      deriv (fun s ↦ v x s) t = -γ * u x t * v x t

theorem isAcidInvasionPDESolution_def (γ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsAcidInvasionPDESolution γ u v = ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t - v x t) ∧
        deriv (fun s ↦ v x s) t = -γ * u x t * v x t := by rfl

@[simp, grind =]
theorem isAcidInvasionPDESolution_iff (γ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsAcidInvasionPDESolution γ u v ↔ ∀ x t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t - v x t) ∧
        deriv (fun s ↦ v x s) t = -γ * u x t * v x t := Iff.rfl

/-- Whenever the crowding inhibition term `u * v` vanishes identically on `t > 0`, the main
acid-invasion PDE system and the Colson PDE system coincide. -/
theorem isAcidInvasionPDESolution_iff_isColsonSolution_of_mul_eq_zero
    {γ : ℝ} {u v : ℝ → ℝ → ℝ} (huv : ∀ x t, 0 < t → u x t * v x t = 0) :
    IsAcidInvasionPDESolution γ u v ↔ IsColsonSolution γ u v := by
  simp only [isAcidInvasionPDESolution_iff, isColsonSolution_iff]
  refine forall_congr' fun x ↦ forall_congr' fun t ↦ imp_congr_right fun ht ↦ ?_
  have hreact : u x t * (1 - u x t - v x t) = u x t * (1 - u x t) := by
    linarith [huv x t ht, show u x t * (1 - u x t - v x t) = u x t * (1 - u x t) - u x t * v x t
      by ring]
  rw [hreact]

/-- When the resident population `v` vanishes identically (`v = 0`), `(u, 0)` solves the
acid-mediated invasion PDE system if and only if `u` solves the classical Fisher--KPP equation. -/
theorem isAcidInvasionPDESolution_zero_right_iff (γ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsAcidInvasionPDESolution γ u 0 ↔ IsFisherKPPSolution u := by
  simp only [isAcidInvasionPDESolution_iff, isFisherKPPSolution_iff]
  refine forall_congr' fun x ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  have hflux : (fun y ↦ (1 - (0 : ℝ → ℝ → ℝ) y t) * deriv (fun z ↦ u z t) y) =
      deriv fun z ↦ u z t := funext fun _ ↦ by simp
  have hv_diff : DifferentiableAt ℝ (fun s ↦ (0 : ℝ → ℝ → ℝ) x s) t := differentiableAt_const 0
  have hv_deriv :
      deriv (fun s ↦ (0 : ℝ → ℝ → ℝ) x s) t = -γ * u x t * (0 : ℝ → ℝ → ℝ) x t := by
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) t = -γ * u x t * 0; simp
  rw [hflux]
  exact ⟨fun ⟨hut, hux, huxx, _, hu_eq, _⟩ ↦ ⟨hut, hux, huxx, by simpa using hu_eq⟩,
    fun ⟨hut, hux, huxx, hu_eq⟩ ↦ ⟨hut, hux, huxx, hv_diff, by simpa using hu_eq, hv_deriv⟩⟩

/-! ### 3. Initial Conditions, Exact Resident-Cell Integration, and Bramson Asymptotics -/

/-- Initial condition pairing an initial invading-cell profile `u₀ : ℝ → ℝ` with a spatially uniform
initial resident-cell density `v₀ : ℝ`. -/
def SatisfiesUniformResidentIC (u₀ : ℝ → ℝ) (v₀ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, u x 0 = u₀ x ∧ v x 0 = v₀

theorem satisfiesUniformResidentIC_def (u₀ : ℝ → ℝ) (v₀ : ℝ) (u v : ℝ → ℝ → ℝ) :
    SatisfiesUniformResidentIC u₀ v₀ u v = ∀ x : ℝ, u x 0 = u₀ x ∧ v x 0 = v₀ := by rfl

@[simp, grind =]
theorem satisfiesUniformResidentIC_iff (u₀ : ℝ → ℝ) (v₀ : ℝ) (u v : ℝ → ℝ → ℝ) :
    SatisfiesUniformResidentIC u₀ v₀ u v ↔ ∀ x : ℝ, u x 0 = u₀ x ∧ v x 0 = v₀ := Iff.rfl

/-- Integrating-factor lemma on `[0, ∞)`: any continuous `g` on `[0, ∞)` differentiable on `(0, ∞)`
with `g'(t) = k * f(t) * g(t)` satisfies `g(t) = g(0) * exp (k * ∫_0^t f(s) ds)` for `t ≥ 0`. -/
private theorem eq_mul_exp_integral_of_deriv_Ici {f g : ℝ → ℝ} {k : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hg_diff : ∀ t, 0 < t → DifferentiableAt ℝ g t)
    (hg_ode : ∀ t, 0 < t → deriv g t = k * f t * g t) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 * Real.exp (k * ∫ s in (0 : ℝ)..t, f s) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, f s
    let H : ℝ → ℝ := fun r ↦ g r * Real.exp (-k * I r)
    have hI_deriv : ∀ r, 0 < r → HasDerivAt I (f r) r := by
      intro r hr
      have hint : IntervalIntegrable f volume 0 r :=
        (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le
      have hcont_at : ContinuousAt f r := (hf r hr.le).continuousAt (Ici_mem_nhds hr)
      have hmeas : StronglyMeasurableAtFilter f (𝓝 r) :=
        (hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    have hI_cont : ContinuousOn I (Icc 0 t) := by
      have hint : IntervalIntegrable f volume 0 t :=
        (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le
      have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      rwa [uIcc_of_le ht_pos.le] at hprim
    have hH_cont : ContinuousOn H (Icc 0 t) :=
      (hg_cont.mono Icc_subset_Ici_self).mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hI_cont))
    have hH_deriv : ∀ r ∈ Ioo 0 t, HasDerivAt H 0 r := by
      intro r hr
      have hgr : HasDerivAt g (k * f r * g r) r := by
        rw [← hg_ode r hr.1]; exact (hg_diff r hr.1).hasDerivAt
      have hexp : HasDerivAt (fun s ↦ Real.exp (-k * I s))
          (Real.exp (-k * I r) * (-k * f r)) r := by
        simpa [mul_comm] using ((hI_deriv r hr.1).const_mul (-k)).exp
      convert hgr.mul hexp using 1; ring
    obtain ⟨_, -, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ (0 : ℝ)) ht_pos hH_cont hH_deriv
    have hnum : H t - H 0 = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
    have h0 : H 0 = g 0 := by simp [H, I]
    have hH_eq : H t = g 0 := by linarith
    calc
      g t = H t * Real.exp (k * I t) := by dsimp only [H]; rw [mul_assoc, ← Real.exp_add]; simp
      _ = g 0 * Real.exp (k * I t) := by rw [hH_eq]

/-- Global integrating-factor lemma on `ℝ`: if `f` is continuous and `g' = k * f * g` on `ℝ`, then
`g(z) = g(z₀) * exp (k * ∫_{z₀}^z f(s) ds)`. -/
private theorem eq_mul_exp_integral_of_deriv_univ {f g : ℝ → ℝ} {k : ℝ}
    (hf : Continuous f) (hg : Differentiable ℝ g)
    (hg_ode : ∀ z : ℝ, deriv g z = k * f z * g z) (z₀ z : ℝ) :
    g z = g z₀ * Real.exp (k * ∫ s in z₀..z, f s) := by
  let I : ℝ → ℝ := fun r ↦ ∫ s in z₀..r, f s
  let H : ℝ → ℝ := fun r ↦ g r * Real.exp (-k * I r)
  have hI_deriv : ∀ r : ℝ, HasDerivAt I (f r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable z₀ r)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hH_deriv : ∀ r : ℝ, HasDerivAt H 0 r := by
    intro r
    have hgr : HasDerivAt g (k * f r * g r) r := by rw [← hg_ode r]; exact (hg r).hasDerivAt
    have hexp : HasDerivAt (fun s ↦ Real.exp (-k * I s))
        (Real.exp (-k * I r) * (-k * f r)) r := by
      simpa [mul_comm] using ((hI_deriv r).const_mul (-k)).exp
    convert hgr.mul hexp using 1; ring
  have hH_const : H z = H z₀ :=
    is_const_of_deriv_eq_zero (fun r ↦ (hH_deriv r).differentiableAt)
      (fun r ↦ (hH_deriv r).deriv) z z₀
  have hHz0 : H z₀ = g z₀ := by simp [H, I]
  calc
    g z = H z * Real.exp (k * I z) := by dsimp only [H]; rw [mul_assoc, ← Real.exp_add]; simp
    _ = g z₀ * Real.exp (k * I z) := by rw [hH_const, hHz0]

/-- Exact integration of the resident-cell ODE `∂_t v = -γ u v` on `[0, ∞)`: if `t ↦ u x t` and
`t ↦ v x t` are continuous on `[0, ∞)` and `∂_t v = -γ u v` on `(0, ∞)` with `v x 0 = v₀`, then
`v(x, t) = v₀ * exp (-γ ∫_0^t u(x, s) ds)` for all `t ≥ 0`. -/
theorem resident_cell_exponential_formula {γ v₀ : ℝ} {u v : ℝ → ℝ → ℝ} {x : ℝ}
    (hu_cont : ContinuousOn (fun s ↦ u x s) (Ici 0))
    (hv_cont : ContinuousOn (fun s ↦ v x s) (Ici 0))
    (hv_diff : ∀ t, 0 < t → DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hv_ode : ∀ t, 0 < t → deriv (fun s ↦ v x s) t = -γ * u x t * v x t)
    (hv0 : v x 0 = v₀) {t : ℝ} (ht : 0 ≤ t) :
    v x t = v₀ * Real.exp (-γ * ∫ s in (0 : ℝ)..t, u x s) := by
  rw [← hv0]
  exact eq_mul_exp_integral_of_deriv_Ici hu_cont hv_cont hv_diff hv_ode ht

/-- Exponential formula for `v(x, t)` along any solution of `IsAcidInvasionPDESolution γ u v`
continuous down to `t = 0` with uniform resident initial condition `v(x, 0) = v₀`. -/
theorem IsAcidInvasionPDESolution.resident_eq_exp {γ v₀ : ℝ} {u₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hpde : IsAcidInvasionPDESolution γ u v) (hic : SatisfiesUniformResidentIC u₀ v₀ u v)
    (hu_cont : ∀ x, ContinuousOn (fun s ↦ u x s) (Ici 0))
    (hv_cont : ∀ x, ContinuousOn (fun s ↦ v x s) (Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    v x t = v₀ * Real.exp (-γ * ∫ s in (0 : ℝ)..t, u x s) :=
  resident_cell_exponential_formula (hu_cont x) (hv_cont x)
    (fun s hs ↦ (hpde x s hs).2.2.2.1) (fun s hs ↦ (hpde x s hs).2.2.2.2.2) (hic x).2 ht

/-- Uniqueness of the zero resident state: if `v₀ = 0`, then `v(x, t) = 0` for all `x` and `t ≥ 0`,
and `u` solves the classical Fisher--KPP PDE on `t > 0`. -/
theorem IsAcidInvasionPDESolution.v_eq_zero_and_fkpp_of_v0_eq_zero
    {γ : ℝ} {u₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hpde : IsAcidInvasionPDESolution γ u v) (hic : SatisfiesUniformResidentIC u₀ 0 u v)
    (hu_cont : ∀ x, ContinuousOn (fun s ↦ u x s) (Ici 0))
    (hv_cont : ∀ x, ContinuousOn (fun s ↦ v x s) (Ici 0)) :
    (∀ x t, 0 ≤ t → v x t = 0) ∧ IsFisherKPPSolution u := by
  have hv_zero : ∀ x t, 0 ≤ t → v x t = 0 := fun x t ht ↦ by
    rw [hpde.resident_eq_exp hic hu_cont hv_cont x ht, zero_mul]
  refine ⟨hv_zero, fun x t ht ↦ ?_⟩
  obtain ⟨hut, hux, hflux, -, hu_eq, -⟩ := hpde x t ht
  have hflux_eq : (fun y ↦ (1 - v y t) * deriv (fun z ↦ u z t) y) = deriv fun z ↦ u z t :=
    funext fun y ↦ by rw [hv_zero y t ht.le, sub_zero, one_mul]
  rw [hflux_eq] at hflux hu_eq
  rw [hv_zero x t ht.le, sub_zero] at hu_eq
  exact ⟨hut, hux, hflux, hu_eq⟩

/-- Preservation of strict positivity and non-degenerate diffusivity: when `0 < v₀ < 1`, `γ ≥ 0`,
and `u ≥ 0` on `[0, ∞)`, we have `0 < v(x, t) ≤ v₀ < 1` and `0 < 1 - v(x, t)` for all `t ≥ 0`. -/
theorem IsAcidInvasionPDESolution.resident_bounds_and_nondegenerate_diffusion
    {γ v₀ : ℝ} {u₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hpde : IsAcidInvasionPDESolution γ u v) (hic : SatisfiesUniformResidentIC u₀ v₀ u v)
    (hu_cont : ∀ x, ContinuousOn (fun s ↦ u x s) (Ici 0))
    (hv_cont : ∀ x, ContinuousOn (fun s ↦ v x s) (Ici 0))
    (hγ : 0 ≤ γ) (hv0_pos : 0 < v₀) (hv0_lt : v₀ < 1)
    (hu_nonneg : ∀ x s, 0 ≤ s → 0 ≤ u x s) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < v x t ∧ v x t ≤ v₀ ∧ v x t < 1 ∧ 0 < 1 - v x t := by
  have hform := hpde.resident_eq_exp hic hu_cont hv_cont x ht
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, u x s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ hu_nonneg x s hs.1
  have hexp_le_one : Real.exp (-γ * ∫ s in (0 : ℝ)..t, u x s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hv_pos : 0 < v x t := hform ▸ mul_pos hv0_pos (Real.exp_pos _)
  have hv_le : v x t ≤ v₀ := hform ▸ mul_le_of_le_one_right hv0_pos.le hexp_le_one
  have hv_lt : v x t < 1 := hv_le.trans_lt hv0_lt
  exact ⟨hv_pos, hv_le, hv_lt, sub_pos.mpr hv_lt⟩

/-- Bramson logarithmic front-position asymptotic ansatz:
`x_f(t) = c t + k₀ log t + k₁ + o(1)` as `t → +∞`. -/
def bramsonFrontAsymptotic (c k₀ k₁ : ℝ) (x_f : ℝ → ℝ) : Prop :=
  Tendsto (fun t ↦ x_f t - (c * t + k₀ * Real.log t + k₁)) atTop (𝓝 0)

theorem bramsonFrontAsymptotic_def (c k₀ k₁ : ℝ) (x_f : ℝ → ℝ) :
    bramsonFrontAsymptotic c k₀ k₁ x_f =
      Tendsto (fun t ↦ x_f t - (c * t + k₀ * Real.log t + k₁)) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem bramsonFrontAsymptotic_iff (c k₀ k₁ : ℝ) (x_f : ℝ → ℝ) :
    bramsonFrontAsymptotic c k₀ k₁ x_f ↔
      Tendsto (fun t ↦ x_f t - (c * t + k₀ * Real.log t + k₁)) atTop (𝓝 0) := Iff.rfl

/-- Any front position `x_f` satisfying `bramsonFrontAsymptotic c k₀ k₁ x_f` has asymptotic
wavespeed `lim_{t → ∞} x_f(t) / t = c`. -/
theorem bramsonFrontAsymptotic.tendsto_div_atTop {c k₀ k₁ : ℝ} {x_f : ℝ → ℝ}
    (h : bramsonFrontAsymptotic c k₀ k₁ x_f) :
    Tendsto (fun t ↦ x_f t / t) atTop (𝓝 c) := by
  let r : ℝ → ℝ := fun t ↦ x_f t - (c * t + k₀ * Real.log t + k₁)
  have hr : Tendsto (fun t ↦ r t / t) atTop (𝓝 0) := h.div_atTop tendsto_id
  have hlog : Tendsto (fun t ↦ k₀ * (Real.log t / t)) atTop (𝓝 (k₀ * 0)) :=
    tendsto_const_nhds.mul (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have hconst : Tendsto (fun t : ℝ ↦ k₁ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsum : Tendsto (fun t ↦ c + k₀ * (Real.log t / t) + k₁ / t + r t / t) atTop
      (𝓝 (c + k₀ * 0 + 0 + 0)) := ((tendsto_const_nhds.add hlog).add hconst).add hr
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [r]; field_simp [ht.ne']; ring

/-- Even with an `O(1)` bounded error `x_f(t) - (c t + k₀ log t) =O[atTop] 1` (as in Bramson's
theorem for Fisher--KPP with `c = 2`, `k₀ = -3/2`), the speed `x_f(t) / t` tends to `c`. -/
theorem tendsto_div_atTop_of_sub_isBigO_one {c k₀ : ℝ} {x_f : ℝ → ℝ}
    (h : (fun t ↦ x_f t - (c * t + k₀ * Real.log t)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    Tendsto (fun t ↦ x_f t / t) atTop (𝓝 c) := by
  let r : ℝ → ℝ := fun t ↦ x_f t - (c * t + k₀ * Real.log t)
  have hr : Tendsto (fun t ↦ r t / t) atTop (𝓝 0) :=
    (h.trans_isLittleO (Asymptotics.isLittleO_const_id_atTop (1 : ℝ))).tendsto_div_nhds_zero
  have hlog : Tendsto (fun t ↦ k₀ * (Real.log t / t)) atTop (𝓝 (k₀ * 0)) :=
    tendsto_const_nhds.mul (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have hsum : Tendsto (fun t ↦ c + k₀ * (Real.log t / t) + r t / t) atTop
      (𝓝 (c + k₀ * 0 + 0)) := (tendsto_const_nhds.add hlog).add hr
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [r]; field_simp [ht.ne']; ring

/-! ### 4. Autonomous 3D Traveling-Wave ODE System and Exact PDE Reduction -/

/-- The autonomous 3D traveling-wave ODE vector field in state coordinates `p = ![U, V, W]` for
resident-cell death rate `γ` and wavespeed `c`:
`U' = W`, `V' = (γ / c) U V`, `W' = (1 / (1 - V)) ((γ / c) U V W - c W - U (1 - U - V))`. -/
def invasionODEField (γ c : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 2,
    (γ / c) * p 0 * p 1,
    (1 / (1 - p 1)) * ((γ / c) * p 0 * p 1 * p 2 - c * p 2 - p 0 * (1 - p 0 - p 1))]

theorem invasionODEField_def (γ c : ℝ) (p : Fin 3 → ℝ) :
    invasionODEField γ c p =
      ![p 2, (γ / c) * p 0 * p 1,
        (1 / (1 - p 1)) * ((γ / c) * p 0 * p 1 * p 2 - c * p 2 - p 0 * (1 - p 0 - p 1))] := by rfl

@[simp, grind =]
theorem invasionODEField_apply_zero (γ c : ℝ) (p : Fin 3 → ℝ) :
    invasionODEField γ c p 0 = p 2 := by rfl

@[simp, grind =]
theorem invasionODEField_apply_one (γ c : ℝ) (p : Fin 3 → ℝ) :
    invasionODEField γ c p 1 = (γ / c) * p 0 * p 1 := by rfl

@[simp, grind =]
theorem invasionODEField_apply_two (γ c : ℝ) (p : Fin 3 → ℝ) :
    invasionODEField γ c p 2 =
      (1 / (1 - p 1)) * ((γ / c) * p 0 * p 1 * p 2 - c * p 2 - p 0 * (1 - p 0 - p 1)) := by rfl

/-- Smooth (`C^n`) regularity of `invasionODEField γ c` at every point `p` with `p 1 ≠ 1`. -/
theorem contDiffAt_invasionODEField (γ c : ℝ) (n : WithTop ℕ∞) {p : Fin 3 → ℝ}
    (hp : p 1 ≠ 1) :
    ContDiffAt ℝ n (invasionODEField γ c) p := by
  rw [contDiffAt_pi]
  intro i
  have hp0 := contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) (n := n) 0 p
  have hp1 := contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) (n := n) 1 p
  have hp2 := contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) (n := n) 2 p
  fin_cases i
  · exact hp2
  · exact (contDiffAt_const.mul hp0).mul hp1
  · exact (contDiffAt_const.div (contDiffAt_const.sub hp1) (sub_ne_zero.mpr hp.symm)).mul
      (((((contDiffAt_const.mul hp0).mul hp1).mul hp2).sub (contDiffAt_const.mul hp2)).sub
        (hp0.mul ((contDiffAt_const.sub hp0).sub hp1)))

/-- Solution predicate for the autonomous 3D traveling-wave ODE system on `ℝ`, requiring
non-singularity `V z ≠ 1` everywhere and genuine vector-valued differentiability. -/
def IsTravelingWaveODESolution (γ c : ℝ) (U V W : ℝ → ℝ) : Prop :=
  Differentiable ℝ U ∧ Differentiable ℝ V ∧ Differentiable ℝ W ∧
    (∀ z : ℝ, V z ≠ 1) ∧
    ∀ z : ℝ, HasDerivAt (fun s ↦ ![U s, V s, W s]) (invasionODEField γ c ![U z, V z, W z]) z

theorem isTravelingWaveODESolution_def (γ c : ℝ) (U V W : ℝ → ℝ) :
    IsTravelingWaveODESolution γ c U V W =
      (Differentiable ℝ U ∧ Differentiable ℝ V ∧ Differentiable ℝ W ∧ (∀ z : ℝ, V z ≠ 1) ∧
        ∀ z : ℝ, HasDerivAt (fun s ↦ ![U s, V s, W s])
          (invasionODEField γ c ![U z, V z, W z]) z) := by rfl

/-- Componentwise characterization of `IsTravelingWaveODESolution` in terms of `deriv U`, `deriv V`,
and `deriv W`. -/
@[simp, grind =]
theorem isTravelingWaveODESolution_iff_components (γ c : ℝ) (U V W : ℝ → ℝ) :
    IsTravelingWaveODESolution γ c U V W ↔
      Differentiable ℝ U ∧ Differentiable ℝ V ∧ Differentiable ℝ W ∧ (∀ z : ℝ, V z ≠ 1) ∧
        (∀ z : ℝ, deriv U z = W z) ∧
        (∀ z : ℝ, deriv V z = (γ / c) * U z * V z) ∧
        (∀ z : ℝ, deriv W z =
          (1 / (1 - V z)) * ((γ / c) * U z * V z * W z - c * W z - U z * (1 - U z - V z))) := by
  constructor
  · rintro ⟨hU, hV, hW, hVne, hvec⟩
    exact ⟨hU, hV, hW, hVne,
      fun z ↦ by simpa using ((hasDerivAt_pi.mp (hvec z)) 0).deriv,
      fun z ↦ by simpa using ((hasDerivAt_pi.mp (hvec z)) 1).deriv,
      fun z ↦ by simpa using ((hasDerivAt_pi.mp (hvec z)) 2).deriv⟩
  · rintro ⟨hU, hV, hW, hVne, hdU, hdV, hdW⟩
    refine ⟨hU, hV, hW, hVne, fun z ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
    fin_cases i
    · change HasDerivAt U (W z) z; rw [← hdU z]; exact (hU z).hasDerivAt
    · change HasDerivAt V ((γ / c) * U z * V z) z; rw [← hdV z]; exact (hV z).hasDerivAt
    · change HasDerivAt W
        ((1 / (1 - V z)) * ((γ / c) * U z * V z * W z - c * W z - U z * (1 - U z - V z))) z
      rw [← hdW z]; exact (hW z).hasDerivAt

/-- **Exact Traveling-Wave Reduction Theorem**: for any `c ≠ 0` and differentiable profiles
`U, V, W : ℝ → ℝ` with `V z ≠ 1` everywhere and `W = deriv U`, `(U, V, W)` solves
`IsTravelingWaveODESolution γ c U V W` if and only if `u(x, t) := U(x - c * t)` and
`v(x, t) := V(x - c * t)` solve `IsAcidInvasionPDESolution γ u v`. -/
theorem isTravelingWaveODESolution_iff_isAcidInvasionPDESolution {γ c : ℝ} (hc : c ≠ 0)
    {U V W : ℝ → ℝ} (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hW : Differentiable ℝ W) (hVne : ∀ z : ℝ, V z ≠ 1) (hWU : ∀ z : ℝ, deriv U z = W z) :
    IsTravelingWaveODESolution γ c U V W ↔
      IsAcidInvasionPDESolution γ (fun x t ↦ U (x - c * t)) (fun x t ↦ V (x - c * t)) := by
  rw [isTravelingWaveODESolution_iff_components]
  have hshift_x : ∀ (F : ℝ → ℝ), Differentiable ℝ F → ∀ x t : ℝ,
      HasDerivAt (fun y ↦ F (y - c * t)) (deriv F (x - c * t)) x := fun F hF x t ↦ by
    simpa [Function.comp_def] using
      (hF (x - c * t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))
  have hshift_t : ∀ (F : ℝ → ℝ), Differentiable ℝ F → ∀ x t : ℝ,
      HasDerivAt (fun s ↦ F (x - c * s)) (-c * deriv F (x - c * t)) t := by
    intro F hF x t
    have hinner : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      have hmul : HasDerivAt (fun s ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa using hmul.const_sub x
    have hcomp := (hF (x - c * t)).hasDerivAt.comp t hinner
    simpa [Function.comp_def, mul_comm] using hcomp
  have hflux_hasDeriv : ∀ x t : ℝ,
      HasDerivAt (fun y ↦ (1 - V (y - c * t)) * deriv (fun z ↦ U (z - c * t)) y)
        (-deriv V (x - c * t) * W (x - c * t) + (1 - V (x - c * t)) * deriv W (x - c * t)) x := by
    intro x t
    have hfun : (fun y ↦ (1 - V (y - c * t)) * deriv (fun z ↦ U (z - c * t)) y) =
        fun y ↦ (1 - V (y - c * t)) * W (y - c * t) :=
      funext fun y ↦ by rw [(hshift_x U hU y t).deriv, hWU]
    rw [hfun]
    have h1 : HasDerivAt (fun y ↦ 1 - V (y - c * t)) (-deriv V (x - c * t)) x :=
      (hshift_x V hV x t).const_sub 1
    exact h1.mul (hshift_x W hW x t)
  constructor
  · rintro ⟨-, -, -, -, -, hdV, hdW⟩ x t _
    set z := x - c * t
    have hut : HasDerivAt (fun s ↦ U (x - c * s)) (-c * W z) t := by
      simpa [z, hWU z] using hshift_t U hU x t
    have hvt := hshift_t V hV x t
    have hux := hshift_x U hU x t
    have hfl := hflux_hasDeriv x t
    refine ⟨hut.differentiableAt, hux.differentiableAt, hfl.differentiableAt,
      hvt.differentiableAt, ?_, ?_⟩
    · rw [hut.deriv, hfl.deriv]
      change -c * W z = -deriv V z * W z + (1 - V z) * deriv W z + U z * (1 - U z - V z)
      have hden : 1 - V z ≠ 0 := sub_ne_zero.mpr (hVne z).symm
      rw [hdV z, hdW z]; field_simp [hden]; ring
    · rw [hvt.deriv]
      change -c * deriv V z = -γ * U z * V z
      rw [hdV z]; field_simp [hc]
  · intro hpde
    have hdV_all : ∀ z : ℝ, deriv V z = (γ / c) * U z * V z := by
      intro z
      obtain ⟨-, -, -, -, -, hv_eq⟩ := hpde (z + c * 1) 1 one_pos
      dsimp only at hv_eq
      have hz_id : z + c * 1 - c * 1 = z := by ring
      rw [(hshift_t V hV (z + c * 1) 1).deriv, hz_id] at hv_eq
      rw [eq_div_of_mul_eq (neg_ne_zero.mpr hc) (by linarith : deriv V z * -c = -γ * U z * V z)]
      field_simp [hc]
    refine ⟨hU, hV, hW, hVne, hWU, hdV_all, fun z ↦ ?_⟩
    obtain ⟨-, -, -, -, hu_eq, -⟩ := hpde (z + c * 1) 1 one_pos
    dsimp only at hu_eq
    have hz_id : z + c * 1 - c * 1 = z := by ring
    rw [(hshift_t U hU (z + c * 1) 1).deriv, (hflux_hasDeriv (z + c * 1) 1).deriv,
      hz_id, hWU z, hdV_all z] at hu_eq
    have hden : 1 - V z ≠ 0 := sub_ne_zero.mpr (hVne z).symm
    have hmul : (1 - V z) * deriv W z =
        (γ / c) * U z * V z * W z - c * W z - U z * (1 - U z - V z) := by linarith
    rw [← hmul]; field_simp [hden]

/-! ### 5. Equilibria Classification, Isolation, and Non-Isolation -/

/-- The invaded (tumour-dominated) equilibrium `(U, V, W) = (1, 0, 0)`. -/
def invadedEquilibrium : Fin 3 → ℝ := ![1, 0, 0]

theorem invadedEquilibrium_def : invadedEquilibrium = ![1, 0, 0] := by rfl

@[simp, grind =] theorem invadedEquilibrium_zero : invadedEquilibrium 0 = 1 := by rfl
@[simp, grind =] theorem invadedEquilibrium_one : invadedEquilibrium 1 = 0 := by rfl
@[simp, grind =] theorem invadedEquilibrium_two : invadedEquilibrium 2 = 0 := by rfl

/-- The family of resident (tumour-free) equilibria `(U, V, W) = (0, V_∞, 0)` along the `V`-axis. -/
def residentEquilibrium (V_inf : ℝ) : Fin 3 → ℝ := ![0, V_inf, 0]

theorem residentEquilibrium_def (V_inf : ℝ) : residentEquilibrium V_inf = ![0, V_inf, 0] := by rfl

@[simp, grind =]
theorem residentEquilibrium_zero (V_inf : ℝ) : residentEquilibrium V_inf 0 = 0 := by rfl

@[simp, grind =]
theorem residentEquilibrium_one (V_inf : ℝ) : residentEquilibrium V_inf 1 = V_inf := by rfl

@[simp, grind =]
theorem residentEquilibrium_two (V_inf : ℝ) : residentEquilibrium V_inf 2 = 0 := by rfl

/-- Exact classification of all equilibria of `invasionODEField γ c` in `{p | p 1 ≠ 1}` when
`γ ≠ 0` and `c ≠ 0`: `p` is an equilibrium iff `p = (1, 0, 0)` or `p = (0, V_∞, 0)`. -/
theorem invasionODEField_eq_zero_iff {γ c : ℝ} (hγ : γ ≠ 0) (hc : c ≠ 0) {p : Fin 3 → ℝ}
    (hp : p 1 ≠ 1) :
    invasionODEField γ c p = 0 ↔
      p = invadedEquilibrium ∨ ∃ V_inf : ℝ, p = residentEquilibrium V_inf := by
  constructor
  · intro hzero
    have h0 : p 2 = 0 := by simpa using congrFun hzero 0
    have h1 : (γ / c) * p 0 * p 1 = 0 := by simpa using congrFun hzero 1
    have h2 : (1 / (1 - p 1)) *
        ((γ / c) * p 0 * p 1 * p 2 - c * p 2 - p 0 * (1 - p 0 - p 1)) = 0 := by
      simpa using congrFun hzero 2
    have hprod : p 0 * p 1 = 0 := by
      rcases mul_eq_zero.mp h1 with hgp0 | hp1
      · exact mul_eq_zero_of_left ((mul_eq_zero.mp hgp0).resolve_left (div_ne_zero hγ hc)) _
      · exact mul_eq_zero_of_right _ hp1
    have hnum : (γ / c) * p 0 * p 1 * p 2 - c * p 2 - p 0 * (1 - p 0 - p 1) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (one_div_ne_zero (sub_ne_zero.mpr hp.symm))
    rw [h0] at hnum
    simp only [mul_zero, sub_zero, zero_sub, neg_eq_zero] at hnum
    by_cases hp0 : p 0 = 0
    · exact Or.inr ⟨p 1, by ext i; fin_cases i <;> simp [residentEquilibrium, hp0, h0]⟩
    · left
      have hp1 : p 1 = 0 := (mul_eq_zero.mp hprod).resolve_left hp0
      rw [hp1, sub_zero] at hnum
      have hp0_one : p 0 = 1 := by linarith [(mul_eq_zero.mp hnum).resolve_left hp0]
      ext i; fin_cases i <;> simp [invadedEquilibrium, hp0_one, hp1, h0]
  · rintro (rfl | ⟨V_inf, rfl⟩) <;>
      (ext i; fin_cases i <;> simp [invasionODEField, invadedEquilibrium, residentEquilibrium])

/-- The invaded equilibrium `(1, 0, 0)` is an isolated equilibrium of `invasionODEField γ c`: every
zero `p` in `Metric.ball invadedEquilibrium 1` equals `invadedEquilibrium`. -/
theorem isIsolated_invadedEquilibrium {γ c : ℝ} (hγ : γ ≠ 0) (hc : c ≠ 0) :
    ∀ p ∈ Metric.ball invadedEquilibrium 1,
      invasionODEField γ c p = 0 → p = invadedEquilibrium := by
  intro p hp hzero
  rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one] at hp
  have hp1_lt : |p 1| < 1 := by simpa [Real.dist_eq] using hp 1
  have hp1_ne : p 1 ≠ 1 := fun h1 ↦ by rw [h1, abs_one] at hp1_lt; exact lt_irrefl 1 hp1_lt
  rcases (invasionODEField_eq_zero_iff hγ hc hp1_ne).mp hzero with rfl | ⟨V_inf, rfl⟩
  · rfl
  · exfalso
    have hp0_lt : dist (residentEquilibrium V_inf 0) (invadedEquilibrium 0) < 1 := hp 0
    simp [Real.dist_eq] at hp0_lt

/-- Every equilibrium `residentEquilibrium V_inf` (`V_inf ≠ 1`) on the `V`-axis is non-isolated:
every neighborhood contains a distinct equilibrium `q` with `q 1 ≠ 1`. -/
theorem not_isolated_residentEquilibrium (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1)
    {U_nbhd : Set (Fin 3 → ℝ)} (hU : U_nbhd ∈ 𝓝 (residentEquilibrium V_inf)) :
    ∃ q ∈ U_nbhd, q ≠ residentEquilibrium V_inf ∧ q 1 ≠ 1 ∧ invasionODEField γ c q = 0 := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (r / 2) (|1 - V_inf| / 2)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hr_pos) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hV.symm)))
  let q : Fin 3 → ℝ := residentEquilibrium (V_inf + δ)
  have hq_dist : dist q (residentEquilibrium V_inf) < r := by
    rw [dist_pi_lt_iff hr_pos]
    intro i; fin_cases i
    · simpa [q] using hr_pos
    · change dist (V_inf + δ) V_inf < r
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    · simpa [q] using hr_pos
  have hq_ne : q ≠ residentEquilibrium V_inf := fun heq ↦ by
    have h1 := congrFun heq 1; simp only [q, residentEquilibrium_one] at h1; linarith
  have hq1_ne : q 1 ≠ 1 := by
    change V_inf + δ ≠ 1
    intro heq
    have hle : δ ≤ |1 - V_inf| / 2 := min_le_right _ _
    have hval : 1 - V_inf = δ := by linarith
    rw [hval, abs_of_pos hδ_pos] at hle; linarith
  have hq_zero : invasionODEField γ c q = 0 := by
    ext i; fin_cases i <;> simp [q, invasionODEField, residentEquilibrium]
  exact ⟨q, hball hq_dist, hq_ne, hq1_ne, hq_zero⟩

/-! ### 6. Heteroclinic Traveling Fronts, Qualitative Properties, and Non-Vacuity Witness -/

/-- A heteroclinic traveling-wave solution of speed `c` and far-field resident density `V_∞`
connects `(1, 0, 0)` at `-∞` to `(0, V_∞, 0)` at `+∞` while remaining in `0 ≤ U`, `0 ≤ V < 1`. -/
def IsHeteroclinicTravelingWave (γ c V_inf : ℝ) (U V W : ℝ → ℝ) : Prop :=
  IsTravelingWaveODESolution γ c U V W ∧
    Tendsto (fun z ↦ ![U z, V z, W z]) atBot (𝓝 invadedEquilibrium) ∧
    Tendsto (fun z ↦ ![U z, V z, W z]) atTop (𝓝 (residentEquilibrium V_inf)) ∧
    ∀ z : ℝ, 0 ≤ U z ∧ 0 ≤ V z ∧ V z < 1

theorem isHeteroclinicTravelingWave_def (γ c V_inf : ℝ) (U V W : ℝ → ℝ) :
    IsHeteroclinicTravelingWave γ c V_inf U V W =
      (IsTravelingWaveODESolution γ c U V W ∧
        Tendsto (fun z ↦ ![U z, V z, W z]) atBot (𝓝 invadedEquilibrium) ∧
        Tendsto (fun z ↦ ![U z, V z, W z]) atTop (𝓝 (residentEquilibrium V_inf)) ∧
        ∀ z : ℝ, 0 ≤ U z ∧ 0 ≤ V z ∧ V z < 1) := by rfl

@[simp, grind =]
theorem isHeteroclinicTravelingWave_iff (γ c V_inf : ℝ) (U V W : ℝ → ℝ) :
    IsHeteroclinicTravelingWave γ c V_inf U V W ↔
      IsTravelingWaveODESolution γ c U V W ∧
        Tendsto (fun z ↦ ![U z, V z, W z]) atBot (𝓝 invadedEquilibrium) ∧
        Tendsto (fun z ↦ ![U z, V z, W z]) atTop (𝓝 (residentEquilibrium V_inf)) ∧
        ∀ z : ℝ, 0 ≤ U z ∧ 0 ≤ V z ∧ V z < 1 := Iff.rfl

section HeteroclinicProperties

variable {γ c V_inf : ℝ} {U V W : ℝ → ℝ}

theorem IsHeteroclinicTravelingWave.odeSolution
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) : IsTravelingWaveODESolution γ c U V W :=
  hw.1

theorem IsHeteroclinicTravelingWave.tendsto_U_atBot
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) : Tendsto U atBot (𝓝 1) := by
  simpa using (tendsto_pi_nhds.mp hw.2.1) 0

theorem IsHeteroclinicTravelingWave.tendsto_V_atBot
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) : Tendsto V atBot (𝓝 0) := by
  simpa using (tendsto_pi_nhds.mp hw.2.1) 1

theorem IsHeteroclinicTravelingWave.tendsto_W_atBot
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) : Tendsto W atBot (𝓝 0) := by
  simpa using (tendsto_pi_nhds.mp hw.2.1) 2

theorem IsHeteroclinicTravelingWave.tendsto_U_atTop
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) : Tendsto U atTop (𝓝 0) := by
  simpa using (tendsto_pi_nhds.mp hw.2.2.1) 0

theorem IsHeteroclinicTravelingWave.tendsto_V_atTop
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) : Tendsto V atTop (𝓝 V_inf) := by
  simpa using (tendsto_pi_nhds.mp hw.2.2.1) 1

theorem IsHeteroclinicTravelingWave.tendsto_W_atTop
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) : Tendsto W atTop (𝓝 0) := by
  simpa using (tendsto_pi_nhds.mp hw.2.2.1) 2

/-- Along any traveling-wave ODE solution `(U, V, W)`, integrating `V' = (γ / c) U V` yields
`V(z) = V(z₀) * exp ((γ / c) * ∫ s in z₀..z, U s)` for every `z₀, z : ℝ`. -/
theorem IsTravelingWaveODESolution.V_eq_mul_exp_integral
    (hode : IsTravelingWaveODESolution γ c U V W) (z₀ z : ℝ) :
    V z = V z₀ * Real.exp ((γ / c) * ∫ s in z₀..z, U s) := by
  obtain ⟨hU, hV, -, -, -, hdV, -⟩ := (isTravelingWaveODESolution_iff_components γ c U V W).mp hode
  exact eq_mul_exp_integral_of_deriv_univ hU.continuous hV hdV z₀ z

/-- Specialization at `z₀ = 0`: `V(z) = V(0) * exp ((γ / c) * ∫_0^z U(s) ds)`. -/
theorem IsHeteroclinicTravelingWave.V_eq_V_zero_mul_exp
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) (z : ℝ) :
    V z = V 0 * Real.exp ((γ / c) * ∫ s in (0 : ℝ)..z, U s) :=
  hw.odeSolution.V_eq_mul_exp_integral 0 z

/-- Backward exponential suppression: `V(z) = V(z₁) * exp (-(γ / c) * ∫ s in z..z₁, U s)`. -/
theorem IsHeteroclinicTravelingWave.V_eq_V_right_mul_exp_neg
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) (z z₁ : ℝ) :
    V z = V z₁ * Real.exp (-(γ / c) * ∫ s in z..z₁, U s) := by
  rw [hw.odeSolution.V_eq_mul_exp_integral z₁ z, intervalIntegral.integral_symm]; ring_nf

/-- Along any nonnegative heteroclinic wave with `γ ≥ 0` and `c > 0`, `V` is monotone on `ℝ`. -/
theorem IsHeteroclinicTravelingWave.monotone_V
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) (hγ : 0 ≤ γ) (hc : 0 < c) :
    Monotone V := by
  have hode := (isTravelingWaveODESolution_iff_components γ c U V W).mp hw.1
  refine monotone_of_deriv_nonneg hode.2.1 fun z ↦ ?_
  rw [hode.2.2.2.2.2.1 z]
  exact mul_nonneg (mul_nonneg (div_nonneg hγ hc.le) (hw.2.2.2 z).1) (hw.2.2.2 z).2.1

/-- On any convex set `S ⊆ ℝ` where both `U > 0` and `V > 0`, a traveling-wave ODE solution with
`γ > 0` and `c > 0` has strictly increasing resident profile `V`. -/
theorem IsTravelingWaveODESolution.strictMonoOn_V
    (hode : IsTravelingWaveODESolution γ c U V W) (hγ : 0 < γ) (hc : 0 < c)
    {S : Set ℝ} (hS : Convex ℝ S) (hpos : ∀ z ∈ S, 0 < U z ∧ 0 < V z) :
    StrictMonoOn V S := by
  have hcomp := (isTravelingWaveODESolution_iff_components γ c U V W).mp hode
  refine strictMonoOn_of_deriv_pos hS hcomp.2.1.continuous.continuousOn fun z hz ↦ ?_
  rw [hcomp.2.2.2.2.2.1 z]
  exact mul_pos (mul_pos (div_pos hγ hc) (hpos z (interior_subset hz)).1)
    (hpos z (interior_subset hz)).2

/-- Upper bound `V(z) ≤ V_∞` along a nonnegative heteroclinic traveling wave (`γ ≥ 0`, `c > 0`). -/
theorem IsHeteroclinicTravelingWave.V_le_V_inf
    (hw : IsHeteroclinicTravelingWave γ c V_inf U V W) (hγ : 0 ≤ γ) (hc : 0 < c) (z : ℝ) :
    V z ≤ V_inf := by
  refine ge_of_tendsto hw.tendsto_V_atTop ?_
  filter_upwards [eventually_ge_atTop z] with s hs using hw.monotone_V hγ hc hs

/-- **Exact Collapse to Fisher--KPP at `V_∞ = 0`**: for any nonnegative heteroclinic traveling wave
at `V_∞ = 0` with `γ ≥ 0` and `c > 0`, `V` vanishes identically (`∀ z, V z = 0`) and `(U, W)` solves
the planar Fisher--KPP traveling-wave ODE `U' = W`, `W' = -c W - U (1 - U)`. -/
theorem IsHeteroclinicTravelingWave.eq_zero_and_fkpp_ode_of_V_inf_zero
    (hw : IsHeteroclinicTravelingWave γ c 0 U V W) (hγ : 0 ≤ γ) (hc : 0 < c) :
    (∀ z : ℝ, V z = 0) ∧
      (∀ z : ℝ, deriv U z = W z ∧ deriv W z = -c * W z - U z * (1 - U z)) := by
  have hV_zero : ∀ z : ℝ, V z = 0 := fun z ↦ le_antisymm (hw.V_le_V_inf hγ hc z) (hw.2.2.2 z).2.1
  have hcomp := (isTravelingWaveODESolution_iff_components γ c U V W).mp hw.1
  refine ⟨hV_zero, fun z ↦ ⟨hcomp.2.2.2.2.1 z, ?_⟩⟩
  have hdW := hcomp.2.2.2.2.2.2 z; rw [hV_zero z] at hdW
  linarith [show (1 / (1 - (0 : ℝ))) * ((γ / c) * U z * 0 * W z - c * W z - U z * (1 - U z - 0)) =
    -c * W z - U z * (1 - U z) by ring]

end HeteroclinicProperties

/-! ### 7. Non-Degenerate Intended-Domain Witnesses via `TauCeti.PDE.kppFront` -/

section Witnesses

/-- The canonical minimal-speed (`c = 2`) Fisher--KPP traveling front profile
`U_kpp(z) = kppFront (fun s ↦ s * (1 - s)) z` imported from `PaperLib`. -/
def kppCanonicalProfile : ℝ → ℝ := TauCeti.PDE.kppFront (fun s : ℝ ↦ s * (1 - s))

theorem kppCanonicalProfile_def :
    kppCanonicalProfile = TauCeti.PDE.kppFront (fun s : ℝ ↦ s * (1 - s)) := by rfl

/-- `deriv kppCanonicalProfile` tends to `0` at both `-∞` and `+∞`. -/
private theorem tendsto_deriv_kppCanonicalProfile_atBot_and_atTop :
    Tendsto (deriv kppCanonicalProfile) atBot (𝓝 0) ∧
      Tendsto (deriv kppCanonicalProfile) atTop (𝓝 0) := by
  have hf := TauCeti.PDE.isFisherKPP_logistic
  have hfront : TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 2 kppCanonicalProfile := by
    rw [kppCanonicalProfile_def, ← TauCeti.PDE.kppMinimalSpeed_logistic]
    exact TauCeti.PDE.isTravelingFront_kppFront hf
  let U := kppCanonicalProfile
  let W := deriv U
  let F : ℝ → ℝ := fun r ↦ Real.exp (2 * r) * W r
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (-Real.exp (2 * r) * (U r * (1 - U r))) r := fun r ↦ by
    have h1 := hfront.ode r
    rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hfront.mem_Ioo r))] at h1
    have hode : deriv W r = -2 * W r - U r * (1 - U r) := by
      change deriv W r + 2 * W r + U r * (1 - U r) = 0 at h1; linarith
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * s)) (Real.exp (2 * r) * 2) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul 2).exp
    have hWr : HasDerivAt W (-2 * W r - U r * (1 - U r)) r := by
      rw [← hode]; exact (hfront.differentiable_deriv r).hasDerivAt
    convert hexp.mul hWr using 1; ring
  have hW_bound : ∀ z : ℝ, |W z| ≤ |U z - U (z - 1)| + min (U (z - 1)) (1 - U z) := fun z ↦ by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope U W (by linarith : z - 1 < z)
      hfront.differentiable.continuous.continuousOn fun r _ ↦ (hfront.differentiable r).hasDerivAt
    rw [show z - (z - 1) = 1 by ring, div_one] at hξ_eq
    obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope F
      (fun r ↦ -Real.exp (2 * r) * (U r * (1 - U r))) hξ.2
      (fun r _ ↦ (hF_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hF_deriv r)
    have hF_diff : F z - F ξ = -(z - ξ) * Real.exp (2 * η) * (U η * (1 - U η)) := by
      have := (div_eq_iff (sub_ne_zero.mpr hξ.2.ne')).mp hη_eq.symm; linarith
    have hWz : W z = Real.exp (2 * (ξ - z)) * W ξ -
        (z - ξ) * Real.exp (2 * (η - z)) * (U η * (1 - U η)) := by
      have h1 : Real.exp (2 * z) * W z =
          Real.exp (2 * ξ) * W ξ - (z - ξ) * Real.exp (2 * η) * (U η * (1 - U η)) := by
        dsimp only [F] at hF_diff; linarith
      have he1 : Real.exp (-(2 * z)) * Real.exp (2 * ξ) = Real.exp (2 * (ξ - z)) := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(2 * z)) * Real.exp (2 * η) = Real.exp (2 * (η - z)) := by
        rw [← Real.exp_add]; ring_nf
      calc
        W z = (Real.exp (2 * z))⁻¹ * (Real.exp (2 * z) * W z) := by
          field_simp [(Real.exp_pos (2 * z)).ne']
        _ = Real.exp (-(2 * z)) *
            (Real.exp (2 * ξ) * W ξ - (z - ξ) * Real.exp (2 * η) * (U η * (1 - U η))) := by
          rw [h1, Real.exp_neg]
        _ = Real.exp (2 * (ξ - z)) * W ξ -
            (z - ξ) * Real.exp (2 * (η - z)) * (U η * (1 - U η)) := by
          linear_combination W ξ * he1 - (z - ξ) * (U η * (1 - U η)) * he2
    have hexp_ξ : Real.exp (2 * (ξ - z)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.2])
    have hexp_η : Real.exp (2 * (η - z)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hη.2])
    have hzξ_pos : 0 < z - ξ := sub_pos.mpr hξ.2
    have hzξ_le : z - ξ ≤ 1 := by linarith [hξ.1]
    have hUη_mem : U η ∈ Ioo 0 1 := hfront.mem_Ioo η
    have hprod_nonneg : 0 ≤ U η * (1 - U η) :=
      mul_nonneg hUη_mem.1.le (sub_nonneg.mpr hUη_mem.2.le)
    have hprod_le_min : U η * (1 - U η) ≤ min (U (z - 1)) (1 - U z) :=
      le_min (by nlinarith [hUη_mem.1, hfront.strictAnti.antitone (hξ.1.trans hη.1).le])
        (by nlinarith [hUη_mem.2, hfront.strictAnti.antitone hη.2.le])
    have hterm1 : |Real.exp (2 * (ξ - z)) * W ξ| ≤ |U z - U (z - 1)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hξ_eq]
      exact mul_le_of_le_one_left (abs_nonneg _) hexp_ξ
    have hterm2 : |(z - ξ) * Real.exp (2 * (η - z)) * (U η * (1 - U η))| ≤
        min (U (z - 1)) (1 - U z) := by
      rw [abs_mul, abs_mul, abs_of_pos hzξ_pos, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hprod_nonneg]
      have h12 : (z - ξ) * Real.exp (2 * (η - z)) ≤ 1 := by nlinarith [Real.exp_pos (2 * (η - z))]
      exact (mul_le_of_le_one_left hprod_nonneg h12).trans hprod_le_min
    rw [hWz]; exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  have hshift_bot : Tendsto (fun z : ℝ ↦ U (z - 1)) atBot (𝓝 1) :=
    hfront.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)
  have hshift_top : Tendsto (fun z : ℝ ↦ U (z - 1)) atTop (𝓝 0) :=
    hfront.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine ⟨squeeze_zero_norm (a := fun z ↦ |U z - U (z - 1)| + (1 - U z)) (fun z ↦ ?_) ?_,
    squeeze_zero_norm (a := fun z ↦ |U z - U (z - 1)| + U (z - 1)) (fun z ↦ ?_) ?_⟩
  · rw [Real.norm_eq_abs]; exact (hW_bound z).trans (add_le_add le_rfl (min_le_right _ _))
  · simpa using ((hfront.tendsto_atBot.sub hshift_bot).abs).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hfront.tendsto_atBot)
  · rw [Real.norm_eq_abs]; exact (hW_bound z).trans (add_le_add le_rfl (min_le_left _ _))
  · simpa using ((hfront.tendsto_atTop.sub hshift_top).abs).add hshift_top

/-- **Non-Degenerate Intended-Domain Witness**: for any resident-cell death rate `γ`, the canonical
minimal-speed Fisher--KPP traveling front `U = kppCanonicalProfile` paired with `V = 0` and
`W = deriv kppCanonicalProfile` at speed `c = 2` is a genuine `C²`, strictly decreasing,
non-constant `IsHeteroclinicTravelingWave γ 2 0 U 0 W` with `U(0) = 1 / 2`, and its traveling-wave
lift `(x, t) ↦ (U(x - 2 t), 0)` solves both `IsAcidInvasionPDESolution γ` and
`IsFisherKPPSolution`. -/
theorem kppCanonicalProfile_heteroclinic_and_pde_witness (γ : ℝ) :
    IsHeteroclinicTravelingWave γ 2 0 kppCanonicalProfile (fun _ ↦ 0)
      (deriv kppCanonicalProfile) ∧
      kppCanonicalProfile 0 = 1 / 2 ∧ StrictAnti kppCanonicalProfile ∧
      IsAcidInvasionPDESolution γ (fun x t ↦ kppCanonicalProfile (x - 2 * t)) 0 ∧
      IsFisherKPPSolution (fun x t ↦ kppCanonicalProfile (x - 2 * t)) := by
  have hf := TauCeti.PDE.isFisherKPP_logistic
  have hfront : TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 2 kppCanonicalProfile := by
    rw [kppCanonicalProfile_def, ← TauCeti.PDE.kppMinimalSpeed_logistic]
    exact TauCeti.PDE.isTravelingFront_kppFront hf
  obtain ⟨hW_bot, hW_top⟩ := tendsto_deriv_kppCanonicalProfile_atBot_and_atTop
  have hode : IsTravelingWaveODESolution γ 2 kppCanonicalProfile (fun _ ↦ 0)
      (deriv kppCanonicalProfile) := by
    rw [isTravelingWaveODESolution_iff_components]
    refine ⟨hfront.differentiable, differentiable_const 0, hfront.differentiable_deriv,
      fun _ ↦ zero_ne_one, fun _ ↦ rfl, fun _ ↦ by simp, fun z ↦ ?_⟩
    have h := hfront.ode z
    rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hfront.mem_Ioo z))] at h
    simp only [sub_zero, div_one, one_mul, mul_zero, zero_mul, zero_sub]; linarith
  have hhet : IsHeteroclinicTravelingWave γ 2 0 kppCanonicalProfile (fun _ ↦ 0)
      (deriv kppCanonicalProfile) := by
    refine ⟨hode, tendsto_pi_nhds.mpr fun i ↦ ?_, tendsto_pi_nhds.mpr fun i ↦ ?_,
      fun z ↦ ⟨(hfront.mem_Ioo z).1.le, le_rfl, zero_lt_one⟩⟩
    · fin_cases i
      · exact hfront.tendsto_atBot
      · exact tendsto_const_nhds
      · exact hW_bot
    · fin_cases i
      · exact hfront.tendsto_atTop
      · exact tendsto_const_nhds
      · exact hW_top
  have hpde : IsAcidInvasionPDESolution γ (fun x t ↦ kppCanonicalProfile (x - 2 * t)) 0 :=
    (isTravelingWaveODESolution_iff_isAcidInvasionPDESolution two_ne_zero hfront.differentiable
      (differentiable_const 0) hfront.differentiable_deriv (fun _ ↦ zero_ne_one)
      (fun _ ↦ rfl)).mp hode
  exact ⟨hhet, kppCanonicalProfile_def ▸ TauCeti.PDE.kppFront_zero hf, hfront.strictAnti, hpde,
    (isAcidInvasionPDESolution_zero_right_iff γ _).mp hpde⟩

end Witnesses

end Papers.arxiv_2411_12232
