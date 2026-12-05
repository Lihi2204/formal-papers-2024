module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mahdi, Jan Sieber, Krasimira
   Tsaneva-Atanasova, "Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations",
   arXiv:2411.16449, https://arxiv.org/abs/2411.16449. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimensional Jansen–Rit Neural Mass Model and Sigmoidal Activation Calculus

This module formalizes the dimensional single-column Jansen–Rit cortical circuit model of Mahdi,
Sieber, and Tsaneva-Atanasova (`arXiv:2411.16449`), coupling three neural populations—pyramidal
cells ($Y_1$), inhibitory interneurons ($Y_2$), and excitatory interneurons ($Y_3$)—via
second-order postsynaptic potential (PSP) linear filters and sigmoidal firing-rate activations.

## Main declarations

* `Papers.arxiv_2411_16449.DimensionalParams`: physical parameter record for the three-population
  Jansen–Rit cortical column, together with `DimensionalParams.IsValid` and the canonical
  Jansen–Rit parameter configuration `jansenRitBaseline`.
* `Papers.arxiv_2411_16449.sigm`: dimensional sigmoidal firing-rate activation function
  $\mathrm{Sigm}(Y) = 2 e_0 / (1 + \exp(r (y_0 - Y)))$, with threshold evaluation, range bounds,
  strict monotonicity, asymptotic limits, derivative `hasDerivAt_sigm`, and threshold slope
  `deriv_sigm_at_threshold` ($\mathrm{Sigm}'(y_0) = e_0 r / 2$).
* `Papers.arxiv_2411_16449.IsDimensionalSolution`,
  `Papers.arxiv_2411_16449.dimensionalPhaseField`,
  `Papers.arxiv_2411_16449.isDimensionalSolution_iff_phaseField`: second-order ODE system and
  first-order six-dimensional phase-space formulation.
* `Papers.arxiv_2411_16449.sigm_baseline_deriv_counterexample`: explicit verification at the
  baseline parameter values ($2 e_0 = 5$, $r = 0.56$, $y_0 = 6$) that
  $\mathrm{Sigm}'(y_0) = 7 / 10 \ne 56 / 100 = r$.

## Source correspondence

* `main.tex`, Section 2:
  - Dimensional ODE system `\eqref{jansenrit}`: `IsDimensionalSolution`, `dimensionalPhaseField`.
  - Sigmoidal activation `\eqref{orginsigm}`: `sigm`, `sigm_at_threshold`, `hasDerivAt_sigm`,
    `deriv_sigm_at_threshold`.
  - Baseline parameter table: `DimensionalParams`,
    `jansenRitBaseline`.

## Formalization Notes

* In Section 2 (text following `\eqref{orginsigm}` and Table 1), $r$ is described as the slope
  $\mathrm{Sigm}'(y_0)$ of $\mathrm{Sigm}$ at $y = y_0$. Differentiation gives
  $\mathrm{Sigm}'(y_0) = e_0 r / 2$, which equals $0.7 \ne 0.56 = r$ at the baseline values
  $2 e_0 = 5\,\mathrm{s}^{-1}$, $r = 0.56\,\mathrm{mV}^{-1}$ (`sigm_baseline_deriv_counterexample`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2411_16449

/-! ### 1. Dimensional Jansen–Rit Parameters -/

/-- Physical parameters for the dimensional single-column Jansen–Rit neural mass model:
half-maximum firing rate `e0`, switching threshold `y0`, normalized steepness `r`, excitatory and
inhibitory PSP amplitudes `A` and `B`, excitatory and inhibitory decay rates `a` and `b`,
dimensionless connectivity ratios `alpha1`–`alpha4`, and baseline connectivity scale `C1`. -/
@[ext]
structure DimensionalParams where
  /-- Half-maximum firing rate `e₀` (in `s⁻¹`). -/
  e0 : ℝ
  /-- Activation threshold `y₀` (in `mV`). -/
  y0 : ℝ
  /-- Normalized sigmoid steepness `r` (in `mV⁻¹`). -/
  r : ℝ
  /-- Maximal amplitude `A` of excitatory PSP (in `mV`). -/
  A : ℝ
  /-- Maximal amplitude `B` of inhibitory PSP (in `mV`). -/
  B : ℝ
  /-- Decay rate `a` of excitatory populations (in `s⁻¹`). -/
  a : ℝ
  /-- Decay rate `b` of inhibitory population (in `s⁻¹`). -/
  b : ℝ
  /-- Synaptic connection factor `α₁` from pyramidal cells to excitatory interneurons. -/
  alpha1 : ℝ
  /-- Synaptic connection factor `α₂` from excitatory interneurons to pyramidal cells. -/
  alpha2 : ℝ
  /-- Synaptic connection factor `α₃` from pyramidal cells to inhibitory interneurons. -/
  alpha3 : ℝ
  /-- Synaptic connection factor `α₄` from inhibitory interneurons to pyramidal cells. -/
  alpha4 : ℝ
  /-- Reference connectivity strength `C₁`. -/
  C1 : ℝ

namespace DimensionalParams

/-- Connectivity strength `C₂ = α₂ C₁` from excitatory interneurons to pyramidal cells. -/
def c2 (P : DimensionalParams) : ℝ := P.alpha2 * P.C1

theorem c2_def (P : DimensionalParams) : P.c2 = P.alpha2 * P.C1 := rfl

/-- Connectivity strength `C₃ = α₃ C₁` from pyramidal cells to inhibitory interneurons. -/
def c3 (P : DimensionalParams) : ℝ := P.alpha3 * P.C1

theorem c3_def (P : DimensionalParams) : P.c3 = P.alpha3 * P.C1 := rfl

/-- Connectivity strength `C₄ = α₄ C₁` from inhibitory interneurons to pyramidal cells. -/
def c4 (P : DimensionalParams) : ℝ := P.alpha4 * P.C1

theorem c4_def (P : DimensionalParams) : P.c4 = P.alpha4 * P.C1 := rfl

/-- Positivity and structural consistency conditions for dimensional Jansen–Rit parameters. -/
def IsValid (P : DimensionalParams) : Prop :=
  0 < P.e0 ∧ 0 < P.r ∧ 0 < P.A ∧ 0 < P.B ∧ 0 < P.a ∧ 0 < P.b ∧
    0 < P.alpha1 ∧ 0 < P.alpha2 ∧ 0 < P.alpha3 ∧ 0 < P.alpha4 ∧ 0 < P.C1

theorem isValid_def (P : DimensionalParams) :
    P.IsValid = (0 < P.e0 ∧ 0 < P.r ∧ 0 < P.A ∧ 0 < P.B ∧ 0 < P.a ∧ 0 < P.b ∧
      0 < P.alpha1 ∧ 0 < P.alpha2 ∧ 0 < P.alpha3 ∧ 0 < P.alpha4 ∧ 0 < P.C1) := rfl

@[simp, grind =]
theorem isValid_iff {P : DimensionalParams} :
    P.IsValid ↔ 0 < P.e0 ∧ 0 < P.r ∧ 0 < P.A ∧ 0 < P.B ∧ 0 < P.a ∧ 0 < P.b ∧
      0 < P.alpha1 ∧ 0 < P.alpha2 ∧ 0 < P.alpha3 ∧ 0 < P.alpha4 ∧ 0 < P.C1 := Iff.rfl

end DimensionalParams

/-- Baseline Jansen–Rit cortical column parameter configuration (`2 e₀ = 5 s⁻¹`, `y₀ = 6 mV`,
`r = 0.56 mV⁻¹`, `A = 3.25 mV`, `B = 22 mV`, `a = 100 s⁻¹`, `b = 50 s⁻¹`, `α₁ = 1`, `α₂ = 0.8`,
`α₃ = 0.25`, `α₄ = 0.25`, `C₁ = 135`). -/
noncomputable def jansenRitBaseline : DimensionalParams where
  e0 := 5 / 2
  y0 := 6
  r := 56 / 100
  A := 325 / 100
  B := 22
  a := 100
  b := 50
  alpha1 := 1
  alpha2 := 8 / 10
  alpha3 := 1 / 4
  alpha4 := 1 / 4
  C1 := 135

theorem jansenRitBaseline_def :
    jansenRitBaseline =
      { e0 := 5 / 2, y0 := 6, r := 56 / 100, A := 325 / 100, B := 22,
        a := 100, b := 50, alpha1 := 1, alpha2 := 8 / 10,
        alpha3 := 1 / 4, alpha4 := 1 / 4, C1 := 135 } := rfl

/-- The baseline Jansen–Rit parameter configuration satisfies all positivity assumptions. -/
theorem jansenRitBaseline_isValid : jansenRitBaseline.IsValid := by
  rw [DimensionalParams.isValid_iff, jansenRitBaseline_def]
  norm_num

/-! ### 2. Dimensional Sigmoidal Activation Function -/

/-- Dimensional sigmoidal activation function converting average postsynaptic potential `Y`
(in `mV`) into firing rate (in `s⁻¹`): `Sigm(Y) = 2 * e₀ / (1 + exp (r * (y₀ - Y)))`. -/
noncomputable def sigm (e0 r y0 Y : ℝ) : ℝ :=
  2 * e0 / (1 + Real.exp (r * (y0 - Y)))

theorem sigm_def (e0 r y0 Y : ℝ) :
    sigm e0 r y0 Y = 2 * e0 / (1 + Real.exp (r * (y0 - Y))) := rfl

/-- At the switching threshold `Y = y₀`, the dimensional sigmoid attains half its maximum `e₀`. -/
@[simp, grind =]
theorem sigm_at_threshold (e0 r y0 : ℝ) : sigm e0 r y0 y0 = e0 := by
  rw [sigm_def, sub_self, mul_zero, Real.exp_zero]
  ring

/-- For `e₀ > 0`, the dimensional sigmoid is strictly positive everywhere. -/
theorem sigm_pos {e0 : ℝ} (he0 : 0 < e0) (r y0 Y : ℝ) : 0 < sigm e0 r y0 Y := by
  rw [sigm_def]
  positivity

/-- For `e₀ > 0`, the dimensional sigmoid is strictly bounded above by `2 * e₀`. -/
theorem sigm_lt_two_mul {e0 : ℝ} (he0 : 0 < e0) (r y0 Y : ℝ) : sigm e0 r y0 Y < 2 * e0 := by
  rw [sigm_def]
  have hexp : 0 < Real.exp (r * (y0 - Y)) := Real.exp_pos _
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- For `e₀ > 0` and `r > 0`, `Y ↦ sigm e0 r y0 Y` is strictly increasing on `ℝ`. -/
theorem strictMono_sigm {e0 r : ℝ} (he0 : 0 < e0) (hr : 0 < r) (y0 : ℝ) :
    StrictMono (sigm e0 r y0) := by
  intro Y₁ Y₂ hlt
  rw [sigm_def, sigm_def]
  have hpos₁ : 0 < 1 + Real.exp (r * (y0 - Y₁)) := by positivity
  have hpos₂ : 0 < 1 + Real.exp (r * (y0 - Y₂)) := by positivity
  refine div_lt_div_of_pos_left (by positivity) hpos₂ ?_
  have hexp : Real.exp (r * (y0 - Y₂)) < Real.exp (r * (y0 - Y₁)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left hlt y0) hr)
  linarith

/-- As `Y → +∞` with `r > 0`, `sigm e0 r y0 Y` converges to its asymptotic maximum `2 * e₀`. -/
theorem tendsto_sigm_atTop (e0 : ℝ) {r : ℝ} (hr : 0 < r) (y0 : ℝ) :
    Tendsto (sigm e0 r y0) atTop (𝓝 (2 * e0)) := by
  have hlin : Tendsto (fun Y : ℝ ↦ r * (y0 - Y)) atTop atBot := by
    have h1 : Tendsto (fun Y : ℝ ↦ y0 - Y) atTop atBot :=
      Filter.tendsto_atBot.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨y0 - b, fun Y hY ↦ by linarith⟩
    exact Tendsto.const_mul_atBot hr h1
  have hexp : Tendsto (fun Y : ℝ ↦ 1 + Real.exp (r * (y0 - Y))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hlin)
  have hdiv : Tendsto (fun Y : ℝ ↦ 2 * e0 / (1 + Real.exp (r * (y0 - Y)))) atTop
      (𝓝 (2 * e0 / (1 + 0))) :=
    tendsto_const_nhds.div hexp (by norm_num)
  have hfn : sigm e0 r y0 = fun Y : ℝ ↦ 2 * e0 / (1 + Real.exp (r * (y0 - Y))) :=
    funext (sigm_def e0 r y0)
  rw [hfn]
  simpa using hdiv

/-- As `Y → -∞` with `r > 0`, `sigm e0 r y0 Y` converges to `0`. -/
theorem tendsto_sigm_atBot (e0 : ℝ) {r : ℝ} (hr : 0 < r) (y0 : ℝ) :
    Tendsto (sigm e0 r y0) atBot (𝓝 0) := by
  have hlin : Tendsto (fun Y : ℝ ↦ r * (y0 - Y)) atBot atTop := by
    have h1 : Tendsto (fun Y : ℝ ↦ y0 - Y) atBot atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atBot.mpr ⟨y0 - b, fun Y hY ↦ by linarith⟩
    exact Tendsto.const_mul_atTop hr h1
  have hexp : Tendsto (fun Y : ℝ ↦ 1 + Real.exp (r * (y0 - Y))) atBot atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp hlin)
  have hdiv := tendsto_const_nhds (x := 2 * e0) |>.div_atTop hexp
  have hfn : sigm e0 r y0 = fun Y : ℝ ↦ 2 * e0 / (1 + Real.exp (r * (y0 - Y))) :=
    funext (sigm_def e0 r y0)
  rw [hfn]
  exact hdiv

/-- Exact derivative of the dimensional sigmoid `sigm e0 r y0` at every `Y : ℝ`. -/
theorem hasDerivAt_sigm (e0 r y0 Y : ℝ) :
    HasDerivAt (sigm e0 r y0)
      (2 * e0 * r * Real.exp (r * (y0 - Y)) / (1 + Real.exp (r * (y0 - Y))) ^ 2) Y := by
  have hinner : HasDerivAt (fun x : ℝ ↦ r * (y0 - x)) (-r) Y := by
    have h := ((hasDerivAt_const Y y0).sub (hasDerivAt_id Y)).const_mul r
    simpa using h
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (r * (y0 - x)))
      (-r * Real.exp (r * (y0 - Y))) Y := by
    simpa [mul_comm] using (hasDerivAt_const Y (1 : ℝ)).fun_add hinner.exp
  have hne : 1 + Real.exp (r * (y0 - Y)) ≠ 0 := by positivity
  have hinv := (hden.inv hne).const_mul (2 * e0)
  refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [sigm_def, div_eq_mul_inv]
  · ring

/-- At the threshold `Y = y₀`, the slope of `sigm e0 r y0` is `e₀ * r / 2`. -/
theorem deriv_sigm_at_threshold (e0 r y0 : ℝ) :
    deriv (sigm e0 r y0) y0 = e0 * r / 2 := by
  rw [(hasDerivAt_sigm e0 r y0 y0).deriv, sub_self, mul_zero, Real.exp_zero]
  ring

/-- Counterexample to the textual identification `Sigm'(y₀) = r` in Section 2 and Table 1:
for the baseline Jansen–Rit parameters (`2 e₀ = 5`, `y₀ = 6`, `r = 56 / 100`), the actual
derivative at `y₀ = 6` is `7 / 10 ≠ 56 / 100`. -/
theorem sigm_baseline_deriv_counterexample :
    deriv (sigm jansenRitBaseline.e0 jansenRitBaseline.r jansenRitBaseline.y0)
      jansenRitBaseline.y0 = 7 / 10 ∧
    deriv (sigm jansenRitBaseline.e0 jansenRitBaseline.r jansenRitBaseline.y0)
      jansenRitBaseline.y0 ≠ jansenRitBaseline.r := by
  rw [deriv_sigm_at_threshold, jansenRitBaseline_def]
  norm_num

/-! ### 3. Dimensional Jansen–Rit Second-Order ODE System -/

/-- A triple `(Y₁, Y₂, Y₃)` of functions `ℝ → ℝ` is a solution of the dimensional Jansen–Rit
cortical column ODE system with parameters `P` and external input `p : ℝ → ℝ` if there exist
velocity functions `(V₁, V₂, V₃)` such that `Yᵢ' = Vᵢ` and `Vᵢ'` satisfies the coupled
second-order equations everywhere on `ℝ`. -/
def IsDimensionalSolution (P : DimensionalParams) (p : ℝ → ℝ)
    (Y₁ Y₂ Y₃ : ℝ → ℝ) : Prop :=
  ∃ V₁ V₂ V₃ : ℝ → ℝ, ∀ t : ℝ,
    HasDerivAt Y₁ (V₁ t) t ∧
    HasDerivAt Y₂ (V₂ t) t ∧
    HasDerivAt Y₃ (V₃ t) t ∧
    HasDerivAt V₁
      (P.A * P.a * sigm P.e0 P.r P.y0 (Y₃ t - Y₂ t) - 2 * P.a * V₁ t - P.a ^ 2 * Y₁ t) t ∧
    HasDerivAt V₂
      (P.B * P.b * (P.c4 * sigm P.e0 P.r P.y0 (P.c3 * Y₁ t)) -
        2 * P.b * V₂ t - P.b ^ 2 * Y₂ t) t ∧
    HasDerivAt V₃
      (P.A * P.a * (p t + P.c2 * sigm P.e0 P.r P.y0 (P.C1 * Y₁ t)) -
        2 * P.a * V₃ t - P.a ^ 2 * Y₃ t) t

theorem isDimensionalSolution_def (P : DimensionalParams) (p : ℝ → ℝ)
    (Y₁ Y₂ Y₃ : ℝ → ℝ) :
    IsDimensionalSolution P p Y₁ Y₂ Y₃ =
      (∃ V₁ V₂ V₃ : ℝ → ℝ, ∀ t : ℝ,
        HasDerivAt Y₁ (V₁ t) t ∧
        HasDerivAt Y₂ (V₂ t) t ∧
        HasDerivAt Y₃ (V₃ t) t ∧
        HasDerivAt V₁
          (P.A * P.a * sigm P.e0 P.r P.y0 (Y₃ t - Y₂ t) -
            2 * P.a * V₁ t - P.a ^ 2 * Y₁ t) t ∧
        HasDerivAt V₂
          (P.B * P.b * (P.c4 * sigm P.e0 P.r P.y0 (P.c3 * Y₁ t)) -
            2 * P.b * V₂ t - P.b ^ 2 * Y₂ t) t ∧
        HasDerivAt V₃
          (P.A * P.a * (p t + P.c2 * sigm P.e0 P.r P.y0 (P.C1 * Y₁ t)) -
            2 * P.a * V₃ t - P.a ^ 2 * Y₃ t) t) := rfl

/-- Six-dimensional first-order vector field `(Y, V) ↦ (V, Y'')` for the dimensional Jansen–Rit
model on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
noncomputable def dimensionalPhaseField (P : DimensionalParams) (p : ℝ → ℝ) (t : ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (x.2, ![
    P.A * P.a * sigm P.e0 P.r P.y0 (x.1 2 - x.1 1) - 2 * P.a * x.2 0 - P.a ^ 2 * x.1 0,
    P.B * P.b * (P.c4 * sigm P.e0 P.r P.y0 (P.c3 * x.1 0)) - 2 * P.b * x.2 1 - P.b ^ 2 * x.1 1,
    P.A * P.a * (p t + P.c2 * sigm P.e0 P.r P.y0 (P.C1 * x.1 0)) -
      2 * P.a * x.2 2 - P.a ^ 2 * x.1 2
  ])

theorem dimensionalPhaseField_def (P : DimensionalParams) (p : ℝ → ℝ) (t : ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    dimensionalPhaseField P p t x =
      (x.2, ![
        P.A * P.a * sigm P.e0 P.r P.y0 (x.1 2 - x.1 1) - 2 * P.a * x.2 0 - P.a ^ 2 * x.1 0,
        P.B * P.b * (P.c4 * sigm P.e0 P.r P.y0 (P.c3 * x.1 0)) -
          2 * P.b * x.2 1 - P.b ^ 2 * x.1 1,
        P.A * P.a * (p t + P.c2 * sigm P.e0 P.r P.y0 (P.C1 * x.1 0)) -
          2 * P.a * x.2 2 - P.a ^ 2 * x.1 2
      ]) := rfl

/-- Equivalence between `IsDimensionalSolution` and componentwise derivatives matching
`dimensionalPhaseField`. -/
theorem isDimensionalSolution_iff_phaseField (P : DimensionalParams) (p : ℝ → ℝ)
    (Y₁ Y₂ Y₃ : ℝ → ℝ) :
    IsDimensionalSolution P p Y₁ Y₂ Y₃ ↔
      ∃ V₁ V₂ V₃ : ℝ → ℝ, ∀ t : ℝ,
        let state : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![Y₁ t, Y₂ t, Y₃ t], ![V₁ t, V₂ t, V₃ t])
        let rhs := dimensionalPhaseField P p t state
        HasDerivAt Y₁ (rhs.1 0) t ∧
        HasDerivAt Y₂ (rhs.1 1) t ∧
        HasDerivAt Y₃ (rhs.1 2) t ∧
        HasDerivAt V₁ (rhs.2 0) t ∧
        HasDerivAt V₂ (rhs.2 1) t ∧
        HasDerivAt V₃ (rhs.2 2) t := by
  simp only [isDimensionalSolution_def, dimensionalPhaseField_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rfl

end Papers.arxiv_2411_16449
