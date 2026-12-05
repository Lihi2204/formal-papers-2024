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

public import Papers.arxiv_2411_16449.JansenRit

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Dimensionalisation and Singular Sigmoid Limit of the Jansen–Rit Model

This module formalizes the non-dimensionalisation of the Jansen–Rit neural mass model and the
singular limit $\epsilon \to 0^+$ replacing the rescaled sigmoidal activation functions with
all-or-nothing Heaviside switches.

## Main declarations

* `Papers.arxiv_2411_16449.NondimParams`, `Papers.arxiv_2411_16449.NondimParams.IsValid`,
  `Papers.arxiv_2411_16449.nondimEpsilon`,
  `Papers.arxiv_2411_16449.NondimParams.ofDimensional`,
  `Papers.arxiv_2411_16449.nondimBaseline`: dimensionless parameters $(G, b^*, \alpha_2,
  \alpha_4, y_{0,1}, y_{0,2}, y_{0,3}, a_1, a_2, a_3)$ and the singular perturbation parameter
  $\epsilon = 2 a / (B r C_1 (2 e_0))$.
* `Papers.arxiv_2411_16449.dimlessSigm`, `Papers.arxiv_2411_16449.deriv_dimlessSigm_zero`,
  `Papers.arxiv_2411_16449.tendsto_dimlessSigm_lt`,
  `Papers.arxiv_2411_16449.tendsto_dimlessSigm_gt`: dimensionless sigmoid
  $S_\epsilon(y) = (1 + \exp(-y / \epsilon))^{-1}$ with threshold slope $(4 \epsilon)^{-1}$ and
  pointwise convergence off threshold as $\epsilon \to 0^+$ to the Heaviside step function.
* `Papers.arxiv_2411_16449.IsNondimSolution`,
  `Papers.arxiv_2411_16449.isNondimSolution_iff_isDimensionalSolution`: dimensionless
  second-order ODE system and its exact chain-rule equivalence with `IsDimensionalSolution`.

## Source correspondence

* `main.tex`, Sections 3.1–3.2:
  - Small parameter `\eqref{def:epsilon}` and state rescaling `\eqref{def:yscale}`:
    `nondimEpsilon`, `rescaleY1`, `rescaleY2`, `rescaleY3`, `rescaleInput`.
  - Dimensionless ODE system `\eqref{nondimwitheps}` and sigmoid `\eqref{newsigwitheps}`:
    `IsNondimSolution`, `dimlessSigm`, `isNondimSolution_iff_isDimensionalSolution`.
  - Dimensionless parameter table and thresholds
    `\eqref{def:nondim:y0}`: `NondimParams`, `NondimParams.ofDimensional`, `nondimBaseline`.
  - Singular limit `\eqref{switches}`: `tendsto_dimlessSigm_lt`, `tendsto_dimlessSigm_gt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2411_16449

/-! ### 1. Non-Dimensional Parameters and Rescaling -/

/-- Dimensionless parameter record for the rescaled Jansen–Rit neural mass model:
feedback amplitude ratio `G = B / A`, decay-rate ratio `bStar = b / a`, synaptic connection
ratios `alpha2` and `alpha4`, rescaled activation thresholds `y01`, `y02`, `y03`, and population
sigmoid slope factors `a1`, `a2`, `a3`. -/
@[ext]
structure NondimParams where
  /-- Ratio `G = B / A` of inhibitory to excitatory PSP amplitudes. -/
  G : ℝ
  /-- Ratio `b* = b / a` of inhibitory to excitatory decay rates. -/
  bStar : ℝ
  /-- Synaptic connection factor `α₂`. -/
  alpha2 : ℝ
  /-- Synaptic connection factor `α₄`. -/
  alpha4 : ℝ
  /-- Dimensionless threshold `y_{0,1}` for pyramidal cell activation. -/
  y01 : ℝ
  /-- Dimensionless threshold `y_{0,2}` for inhibitory interneuron activation. -/
  y02 : ℝ
  /-- Dimensionless threshold `y_{0,3}` for excitatory interneuron activation. -/
  y03 : ℝ
  /-- Sigmoid slope factor `a₁` for pyramidal cells. -/
  a1 : ℝ
  /-- Sigmoid slope factor `a₂` for inhibitory interneurons. -/
  a2 : ℝ
  /-- Sigmoid slope factor `a₃` for excitatory interneurons. -/
  a3 : ℝ

namespace NondimParams

/-- Standing positivity and threshold-ordering assumptions (`0 < y_{0,3} < y_{0,2}`, `0 < y_{0,1}`)
for the dimensionless Jansen–Rit model. -/
def IsValid (Q : NondimParams) : Prop :=
  0 < Q.G ∧ 0 < Q.bStar ∧ 0 < Q.alpha2 ∧ 0 < Q.alpha4 ∧
    0 < Q.y01 ∧ 0 < Q.y02 ∧ 0 < Q.y03 ∧ Q.y03 < Q.y02 ∧
    0 < Q.a1 ∧ 0 < Q.a2 ∧ 0 < Q.a3

theorem isValid_def (Q : NondimParams) :
    Q.IsValid = (0 < Q.G ∧ 0 < Q.bStar ∧ 0 < Q.alpha2 ∧ 0 < Q.alpha4 ∧
      0 < Q.y01 ∧ 0 < Q.y02 ∧ 0 < Q.y03 ∧ Q.y03 < Q.y02 ∧
      0 < Q.a1 ∧ 0 < Q.a2 ∧ 0 < Q.a3) := rfl

@[simp, grind =]
theorem isValid_iff {Q : NondimParams} :
    Q.IsValid ↔ 0 < Q.G ∧ 0 < Q.bStar ∧ 0 < Q.alpha2 ∧ 0 < Q.alpha4 ∧
      0 < Q.y01 ∧ 0 < Q.y02 ∧ 0 < Q.y03 ∧ Q.y03 < Q.y02 ∧
      0 < Q.a1 ∧ 0 < Q.a2 ∧ 0 < Q.a3 := Iff.rfl

end NondimParams

/-- Dimensionless singular perturbation parameter `ε = 2 a / (B r C₁ (2 e₀))`. -/
noncomputable def nondimEpsilon (P : DimensionalParams) : ℝ :=
  2 * P.a / (P.B * P.r * P.C1 * (2 * P.e0))

theorem nondimEpsilon_def (P : DimensionalParams) :
    nondimEpsilon P = 2 * P.a / (P.B * P.r * P.C1 * (2 * P.e0)) := rfl

/-- For valid dimensional parameters, `nondimEpsilon P` is strictly positive. -/
theorem nondimEpsilon_pos {P : DimensionalParams} (hP : P.IsValid) :
    0 < nondimEpsilon P := by
  rw [nondimEpsilon_def]
  have he0 := hP.1
  have hr := hP.2.1
  have hB := hP.2.2.2.1
  have ha := hP.2.2.2.2.1
  have hC1 := hP.2.2.2.2.2.2.2.2.2.2
  positivity

/-- Exact rational value `50 / 2079` and interval bounds `(0.024, 0.0241)` of `ε` for
`jansenRitBaseline`. -/
theorem nondimEpsilon_baseline_eq :
    nondimEpsilon jansenRitBaseline = 50 / 2079 := by
  rw [nondimEpsilon_def, jansenRitBaseline_def]
  norm_num

theorem nondimEpsilon_baseline_bounds :
    (24 / 1000 : ℝ) < nondimEpsilon jansenRitBaseline ∧
      nondimEpsilon jansenRitBaseline < 241 / 10000 := by
  rw [nondimEpsilon_baseline_eq]
  constructor <;> norm_num

namespace NondimParams

/-- Dimensionless parameter record induced by dimensional Jansen–Rit parameters `P` via
`G = B / A`, `b* = b / a`, `a₁ = a₃ = 1`, `a₂ = 1 / 4`, and `y_{0,i} = (r y₀ / aᵢ) ε`. -/
noncomputable def ofDimensional (P : DimensionalParams) : NondimParams where
  G := P.B / P.A
  bStar := P.b / P.a
  alpha2 := P.alpha2
  alpha4 := P.alpha4
  y01 := P.r * P.y0 / 1 * nondimEpsilon P
  y02 := P.r * P.y0 / (1 / 4) * nondimEpsilon P
  y03 := P.r * P.y0 / 1 * nondimEpsilon P
  a1 := 1
  a2 := 1 / 4
  a3 := 1

theorem ofDimensional_def (P : DimensionalParams) :
    ofDimensional P =
      { G := P.B / P.A, bStar := P.b / P.a, alpha2 := P.alpha2, alpha4 := P.alpha4,
        y01 := P.r * P.y0 / 1 * nondimEpsilon P,
        y02 := P.r * P.y0 / (1 / 4) * nondimEpsilon P,
        y03 := P.r * P.y0 / 1 * nondimEpsilon P,
        a1 := 1, a2 := 1 / 4, a3 := 1 } := rfl

theorem ofDimensional_G (P : DimensionalParams) :
    (ofDimensional P).G = P.B / P.A := rfl

theorem ofDimensional_bStar (P : DimensionalParams) :
    (ofDimensional P).bStar = P.b / P.a := rfl

theorem ofDimensional_y01 (P : DimensionalParams) :
    (ofDimensional P).y01 = P.r * P.y0 / 1 * nondimEpsilon P := rfl

theorem ofDimensional_y02 (P : DimensionalParams) :
    (ofDimensional P).y02 = P.r * P.y0 / (1 / 4) * nondimEpsilon P := rfl

theorem ofDimensional_y03 (P : DimensionalParams) :
    (ofDimensional P).y03 = P.r * P.y0 / 1 * nondimEpsilon P := rfl

theorem ofDimensional_alpha2 (P : DimensionalParams) :
    (ofDimensional P).alpha2 = P.alpha2 := rfl

theorem ofDimensional_alpha4 (P : DimensionalParams) :
    (ofDimensional P).alpha4 = P.alpha4 := rfl

theorem ofDimensional_a1 (P : DimensionalParams) :
    (ofDimensional P).a1 = 1 := rfl

theorem ofDimensional_a2 (P : DimensionalParams) :
    (ofDimensional P).a2 = 1 / 4 := rfl

theorem ofDimensional_a3 (P : DimensionalParams) :
    (ofDimensional P).a3 = 1 := rfl

/-- When `P` is valid and `P.y0 > 0`, `ofDimensional P` satisfies `NondimParams.IsValid`. -/
theorem isValid_ofDimensional {P : DimensionalParams} (hP : P.IsValid) (hy0 : 0 < P.y0) :
    (ofDimensional P).IsValid := by
  have hε := nondimEpsilon_pos hP
  rcases hP with ⟨_, hr, hA, hB, ha, hb, _, hα2, _, hα4, _⟩
  simp only [isValid_iff, ofDimensional]
  refine ⟨div_pos hB hA, div_pos hb ha, hα2, hα4, ?_, ?_, ?_, ?_,
    zero_lt_one, by norm_num, zero_lt_one⟩
  · positivity
  · positivity
  · positivity
  · have hpos : 0 < P.r * P.y0 * nondimEpsilon P := by positivity
    linarith

end NondimParams

/-- Dimensionless parameter configuration corresponding to `jansenRitBaseline`. -/
noncomputable def nondimBaseline : NondimParams :=
  NondimParams.ofDimensional jansenRitBaseline

theorem nondimBaseline_def :
    nondimBaseline = NondimParams.ofDimensional jansenRitBaseline := rfl

/-- `nondimBaseline` satisfies `NondimParams.IsValid` and its exact threshold values are
`y_{0,1} = y_{0,3} = 8 / 99` and `y_{0,2} = 32 / 99`. -/
theorem nondimBaseline_isValid : nondimBaseline.IsValid :=
  NondimParams.isValid_ofDimensional jansenRitBaseline_isValid
    (by rw [jansenRitBaseline_def]; norm_num)

theorem nondimBaseline_thresholds :
    nondimBaseline.y01 = 8 / 99 ∧
    nondimBaseline.y02 = 32 / 99 ∧
    nondimBaseline.y03 = 8 / 99 := by
  rw [nondimBaseline_def, NondimParams.ofDimensional_y01, NondimParams.ofDimensional_y02,
    NondimParams.ofDimensional_y03, nondimEpsilon_baseline_eq, jansenRitBaseline_def]
  norm_num

/-! ### 2. Dimensionless Sigmoid and Singular Limit `ε → 0⁺` -/

/-- Dimensionless sigmoidal activation function `S_ε(y) = 1 / (1 + exp (-y / ε))`. -/
noncomputable def dimlessSigm (ε y : ℝ) : ℝ :=
  1 / (1 + Real.exp (-y / ε))

theorem dimlessSigm_def (ε y : ℝ) :
    dimlessSigm ε y = 1 / (1 + Real.exp (-y / ε)) := rfl

/-- At `y = 0`, the dimensionless sigmoid evaluates to `1 / 2`. -/
@[simp, grind =]
theorem dimlessSigm_zero (ε : ℝ) : dimlessSigm ε 0 = 1 / 2 := by
  rw [dimlessSigm_def, neg_zero, zero_div, Real.exp_zero]
  norm_num

/-- `dimlessSigm ε y` is strictly positive for all `ε, y : ℝ`. -/
theorem dimlessSigm_pos (ε y : ℝ) : 0 < dimlessSigm ε y := by
  rw [dimlessSigm_def]
  positivity

/-- `dimlessSigm ε y` is strictly less than `1` for all `ε, y : ℝ`. -/
theorem dimlessSigm_lt_one (ε y : ℝ) : dimlessSigm ε y < 1 := by
  rw [dimlessSigm_def]
  have hexp : 0 < Real.exp (-y / ε) := Real.exp_pos _
  rw [div_lt_one (by linarith)]
  linarith

/-- Exact derivative of `y ↦ dimlessSigm ε y` for `ε ≠ 0`. -/
theorem hasDerivAt_dimlessSigm {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) :
    HasDerivAt (dimlessSigm ε)
      (Real.exp (-y / ε) / (ε * (1 + Real.exp (-y / ε)) ^ 2)) y := by
  have hinner : HasDerivAt (fun x : ℝ ↦ -x / ε) (-1 / ε) y := by
    have h := (hasDerivAt_id y).neg.div_const ε
    simpa [neg_div] using h
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x / ε))
      ((-1 / ε) * Real.exp (-y / ε)) y := by
    simpa [mul_comm] using (hasDerivAt_const y (1 : ℝ)).fun_add hinner.exp
  have hne : 1 + Real.exp (-y / ε) ≠ 0 := by positivity
  refine ((hden.inv hne).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [dimlessSigm_def]
  · field_simp [hε]

/-- At `y = 0`, the slope of `dimlessSigm ε` is `1 / (4 * ε)`. -/
theorem deriv_dimlessSigm_zero {ε : ℝ} (hε : ε ≠ 0) :
    deriv (dimlessSigm ε) 0 = 1 / (4 * ε) := by
  rw [(hasDerivAt_dimlessSigm hε 0).deriv, neg_zero, zero_div, Real.exp_zero]
  ring

/-- At threshold `y = y₀`, the rescaled population activation `y ↦ dimlessSigm (ε / a) (y - y₀)`
has slope `a / (4 * ε)` (yielding `1 / (16 * ε)` for inhibitory interneurons with `a₂ = 1 / 4`). -/
theorem deriv_dimlessSigm_sub_at_threshold {ε a : ℝ} (hε : ε ≠ 0) (ha : a ≠ 0) (y0 : ℝ) :
    deriv (fun y : ℝ ↦ dimlessSigm (ε / a) (y - y0)) y0 = a / (4 * ε) := by
  have hinner : HasDerivAt (fun x : ℝ ↦ -(x - y0) / (ε / a)) (-1 / (ε / a)) y0 := by
    have h := ((hasDerivAt_id' y0).sub_const y0).neg.div_const (ε / a)
    simpa [neg_div] using h
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-(x - y0) / (ε / a)))
      ((-1 / (ε / a)) * Real.exp (-(y0 - y0) / (ε / a))) y0 := by
    simpa [mul_comm] using (hasDerivAt_const y0 (1 : ℝ)).fun_add hinner.exp
  have hne : 1 + Real.exp (-(y0 - y0) / (ε / a)) ≠ 0 := by positivity
  have htot : HasDerivAt (fun x : ℝ ↦ dimlessSigm (ε / a) (x - y0))
      (-((-1 / (ε / a)) * Real.exp (-(y0 - y0) / (ε / a))) /
        (1 + Real.exp (-(y0 - y0) / (ε / a))) ^ 2) y0 :=
    (hden.inv hne).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [dimlessSigm_def])
  rw [htot.deriv, sub_self, neg_zero, zero_div, Real.exp_zero]
  field_simp [hε, ha]
  ring

/-- Algebraic rescaling bridge between `sigm` and `dimlessSigm`. -/
theorem sigm_eq_two_mul_dimlessSigm {e0 r y0 ε a C Y : ℝ}
    (hε : ε ≠ 0) (ha : a ≠ 0) :
    sigm e0 r y0 (a * C * Y) =
      2 * e0 * dimlessSigm (ε / a) (r * C * ε * Y - r * y0 / a * ε) := by
  rw [sigm_def, dimlessSigm_def]
  have harg : -(r * C * ε * Y - r * y0 / a * ε) / (ε / a) = r * (y0 - a * C * Y) := by
    field_simp [hε, ha]
    ring
  rw [harg]
  ring

/-- Singular limit for sub-threshold inputs (`y < y₀`): `S_{ε/a}(y - y₀) → 0` as `ε → 0⁺`. -/
theorem tendsto_dimlessSigm_lt {y y0 a : ℝ} (hy : y < y0) (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / a) (y - y0)) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < a * (y0 - y) := mul_pos ha (sub_pos.mpr hy)
  have harg : Tendsto (fun ε : ℝ ↦ -(y - y0) / (ε / a)) (𝓝[>] 0) atTop := by
    have h1 := tendsto_inv_nhdsGT_zero.const_mul_atTop hc
    refine h1.congr' (Eventually.of_forall fun ε ↦ ?_)
    dsimp only
    rw [div_div_eq_mul_div, div_eq_mul_inv]
    ring
  have hexp : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (-(y - y0) / (ε / a))) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp harg)
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hexp
  have hfn : (fun ε : ℝ ↦ dimlessSigm (ε / a) (y - y0)) =
      fun ε : ℝ ↦ 1 / (1 + Real.exp (-(y - y0) / (ε / a))) :=
    funext fun ε ↦ dimlessSigm_def (ε / a) (y - y0)
  rw [hfn]
  exact hdiv

/-- Singular limit for supra-threshold inputs (`y₀ < y`): `S_{ε/a}(y - y₀) → 1` as `ε → 0⁺`. -/
theorem tendsto_dimlessSigm_gt {y y0 a : ℝ} (hy : y0 < y) (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / a) (y - y0)) (𝓝[>] 0) (𝓝 1) := by
  have hc : 0 < a * (y - y0) := mul_pos ha (sub_pos.mpr hy)
  have harg : Tendsto (fun ε : ℝ ↦ -(y - y0) / (ε / a)) (𝓝[>] 0) atBot := by
    have h1 := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
    refine h1.congr' (Eventually.of_forall fun ε ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [div_div_eq_mul_div, div_eq_mul_inv]
    ring
  have hexp : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (-(y - y0) / (ε / a))) (𝓝[>] 0) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp harg)
  have hdiv : Tendsto (fun ε : ℝ ↦ 1 / (1 + Real.exp (-(y - y0) / (ε / a)))) (𝓝[>] 0)
      (𝓝 (1 / (1 + 0))) :=
    tendsto_const_nhds.div hexp (by norm_num)
  have hfn : (fun ε : ℝ ↦ dimlessSigm (ε / a) (y - y0)) =
      fun ε : ℝ ↦ 1 / (1 + Real.exp (-(y - y0) / (ε / a))) :=
    funext fun ε ↦ dimlessSigm_def (ε / a) (y - y0)
  rw [hfn]
  simpa using hdiv

/-! ### 3. Non-Dimensionalised Second-Order ODE System and Equivalence -/

/-- A triple `(y₁, y₂, y₃)` of functions `ℝ → ℝ` solves the dimensionless Jansen–Rit ODE system
with parameters `Q`, sigmoid scale `ε`, and external input `P : ℝ → ℝ` if there exist velocity
functions `(v₁, v₂, v₃)` satisfying `yᵢ' = vᵢ` and the rescaled second-order equations on `ℝ`. -/
def IsNondimSolution (Q : NondimParams) (ε : ℝ) (P : ℝ → ℝ)
    (y1 y2 y3 : ℝ → ℝ) : Prop :=
  ∃ v1 v2 v3 : ℝ → ℝ, ∀ τ : ℝ,
    HasDerivAt y1 (v1 τ) τ ∧
    HasDerivAt y2 (v2 τ) τ ∧
    HasDerivAt y3 (v3 τ) τ ∧
    HasDerivAt v1
      ((2 / Q.G) * dimlessSigm (ε / Q.a1) (y3 τ - y2 τ - Q.y01) - 2 * v1 τ - y1 τ) τ ∧
    HasDerivAt v2
      (2 * Q.bStar * Q.alpha4 * dimlessSigm (ε / Q.a2) (y1 τ - Q.y02) -
        2 * Q.bStar * v2 τ - Q.bStar ^ 2 * y2 τ) τ ∧
    HasDerivAt v3
      (P τ / Q.G + (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 τ - Q.y03) -
        2 * v3 τ - y3 τ) τ

theorem isNondimSolution_def (Q : NondimParams) (ε : ℝ) (P : ℝ → ℝ)
    (y1 y2 y3 : ℝ → ℝ) :
    IsNondimSolution Q ε P y1 y2 y3 =
      (∃ v1 v2 v3 : ℝ → ℝ, ∀ τ : ℝ,
        HasDerivAt y1 (v1 τ) τ ∧
        HasDerivAt y2 (v2 τ) τ ∧
        HasDerivAt y3 (v3 τ) τ ∧
        HasDerivAt v1
          ((2 / Q.G) * dimlessSigm (ε / Q.a1) (y3 τ - y2 τ - Q.y01) -
            2 * v1 τ - y1 τ) τ ∧
        HasDerivAt v2
          (2 * Q.bStar * Q.alpha4 * dimlessSigm (ε / Q.a2) (y1 τ - Q.y02) -
            2 * Q.bStar * v2 τ - Q.bStar ^ 2 * y2 τ) τ ∧
        HasDerivAt v3
          (P τ / Q.G + (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 τ - Q.y03) -
            2 * v3 τ - y3 τ) τ) := rfl

/-- Dimensionless pyramidal PSP variable `y₁(τ) = r C₁ ε Y₁(τ / a)`. -/
noncomputable def rescaleY1 (P : DimensionalParams) (Y1 : ℝ → ℝ) (τ : ℝ) : ℝ :=
  P.r * P.C1 * nondimEpsilon P * Y1 (τ / P.a)

theorem rescaleY1_def (P : DimensionalParams) (Y1 : ℝ → ℝ) (τ : ℝ) :
    rescaleY1 P Y1 τ = P.r * P.C1 * nondimEpsilon P * Y1 (τ / P.a) := rfl

/-- Dimensionless inhibitory interneuron PSP variable `y₂(τ) = r ε Y₂(τ / a)`. -/
noncomputable def rescaleY2 (P : DimensionalParams) (Y2 : ℝ → ℝ) (τ : ℝ) : ℝ :=
  P.r * nondimEpsilon P * Y2 (τ / P.a)

theorem rescaleY2_def (P : DimensionalParams) (Y2 : ℝ → ℝ) (τ : ℝ) :
    rescaleY2 P Y2 τ = P.r * nondimEpsilon P * Y2 (τ / P.a) := rfl

/-- Dimensionless excitatory interneuron PSP variable `y₃(τ) = r ε Y₃(τ / a)`. -/
noncomputable def rescaleY3 (P : DimensionalParams) (Y3 : ℝ → ℝ) (τ : ℝ) : ℝ :=
  P.r * nondimEpsilon P * Y3 (τ / P.a)

theorem rescaleY3_def (P : DimensionalParams) (Y3 : ℝ → ℝ) (τ : ℝ) :
    rescaleY3 P Y3 τ = P.r * nondimEpsilon P * Y3 (τ / P.a) := rfl

/-- Dimensionless external input `P_dimless(τ) = ε B r p(τ / a) / a`. -/
noncomputable def rescaleInput (P : DimensionalParams) (p : ℝ → ℝ) (τ : ℝ) : ℝ :=
  nondimEpsilon P * P.B * P.r * p (τ / P.a) / P.a

theorem rescaleInput_def (P : DimensionalParams) (p : ℝ → ℝ) (τ : ℝ) :
    rescaleInput P p τ = nondimEpsilon P * P.B * P.r * p (τ / P.a) / P.a := rfl

private lemma hasDerivAt_rescale_comp (s a : ℝ) (ha : a ≠ 0) {F V : ℝ → ℝ}
    (hF : ∀ t : ℝ, HasDerivAt F (V t) t) (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ s * F (x / a)) (s * V (τ / a) / a) τ := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / a) (1 / a) τ := (hasDerivAt_id τ).div_const a
  have hcomp := (hF (τ / a)).comp τ hdiv
  refine (hcomp.const_mul s).congr_deriv ?_
  field_simp [ha]

private lemma hasDerivAt_unscale_comp (c s a : ℝ) {f v : ℝ → ℝ}
    (hf : ∀ τ : ℝ, HasDerivAt f (v τ) τ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * f (a * x) / s) (c * a * v (a * t) / s) t := by
  have hmul : HasDerivAt (fun x : ℝ ↦ a * x) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hcomp := ((hf (a * t)).comp t hmul).const_mul c
  refine (hcomp.div_const s).congr_deriv ?_
  ring

private lemma ofDimensional_y01_eq (P : DimensionalParams) :
    (NondimParams.ofDimensional P).y01 = P.r * P.y0 * nondimEpsilon P := by
  rw [NondimParams.ofDimensional_y01]
  ring

private lemma ofDimensional_y02_eq (P : DimensionalParams) :
    (NondimParams.ofDimensional P).y02 = 4 * (P.r * P.y0 * nondimEpsilon P) := by
  rw [NondimParams.ofDimensional_y02]
  ring

private lemma ofDimensional_y03_eq (P : DimensionalParams) :
    (NondimParams.ofDimensional P).y03 = P.r * P.y0 * nondimEpsilon P := by
  rw [NondimParams.ofDimensional_y03]
  ring

/-- **Exact Non-Dimensionalisation Equivalence**: when `P.IsValid` and `P.alpha3 = 1 / 4`
(so `C₃ = a₂ C₁` with `a₂ = 1 / 4`), `(Y₁, Y₂, Y₃)` solves the dimensional Jansen–Rit system
with input `p` if and only if `(rescaleY1 P Y₁, rescaleY2 P Y₂, rescaleY3 P Y₃)` solves the
dimensionless system with parameters `NondimParams.ofDimensional P`, `ε = nondimEpsilon P`, and
input `rescaleInput P p`. -/
theorem isNondimSolution_iff_isDimensionalSolution {P : DimensionalParams}
    (hP : P.IsValid) (hα3 : P.alpha3 = 1 / 4) (p Y1 Y2 Y3 : ℝ → ℝ) :
    IsNondimSolution (NondimParams.ofDimensional P) (nondimEpsilon P)
      (rescaleInput P p) (rescaleY1 P Y1) (rescaleY2 P Y2) (rescaleY3 P Y3) ↔
      IsDimensionalSolution P p Y1 Y2 Y3 := by
  have hε_pos := nondimEpsilon_pos hP
  have hε : nondimEpsilon P ≠ 0 := hε_pos.ne'
  rcases hP with ⟨he0, hr, hA, hB, ha, hb, _, hα2, _, hα4, hC1⟩
  have ha_ne : P.a ≠ 0 := ha.ne'
  have hr_ne : P.r ≠ 0 := hr.ne'
  have hA_ne : P.A ≠ 0 := hA.ne'
  have hB_ne : P.B ≠ 0 := hB.ne'
  have hC1_ne : P.C1 ≠ 0 := hC1.ne'
  have he0_ne : P.e0 ≠ 0 := he0.ne'
  have hε_eq : nondimEpsilon P = 2 * P.a / (P.B * P.r * P.C1 * (2 * P.e0)) :=
    nondimEpsilon_def P
  constructor
  · rintro ⟨v1, v2, v3, hv⟩
    let s1 : ℝ := P.r * P.C1 * nondimEpsilon P
    let s2 : ℝ := P.r * nondimEpsilon P
    refine ⟨fun t ↦ P.a * v1 (P.a * t) / s1,
            fun t ↦ P.a * v2 (P.a * t) / s2,
            fun t ↦ P.a * v3 (P.a * t) / s2, fun t ↦ ?_⟩
    have hY1_eq : Y1 = fun x : ℝ ↦ 1 * rescaleY1 P Y1 (P.a * x) / s1 := by
      ext x
      rw [rescaleY1_def]
      simp only [s1]
      field_simp [hr_ne, hC1_ne, hε, ha_ne]
    have hY2_eq : Y2 = fun x : ℝ ↦ 1 * rescaleY2 P Y2 (P.a * x) / s2 := by
      ext x
      rw [rescaleY2_def]
      simp only [s2]
      field_simp [hr_ne, hε, ha_ne]
    have hY3_eq : Y3 = fun x : ℝ ↦ 1 * rescaleY3 P Y3 (P.a * x) / s2 := by
      ext x
      rw [rescaleY3_def]
      simp only [s2]
      field_simp [hr_ne, hε, ha_ne]
    have hdiv : P.a * t / P.a = t := by field_simp [ha_ne]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hY1_eq]
      simpa using hasDerivAt_unscale_comp 1 s1 P.a (fun τ ↦ (hv τ).1) t
    · rw [hY2_eq]
      simpa using hasDerivAt_unscale_comp 1 s2 P.a (fun τ ↦ (hv τ).2.1) t
    · rw [hY3_eq]
      simpa using hasDerivAt_unscale_comp 1 s2 P.a (fun τ ↦ (hv τ).2.2.1) t
    · have hd1 := hasDerivAt_unscale_comp P.a s1 P.a (fun τ ↦ (hv τ).2.2.2.1) t
      refine hd1.congr_deriv ?_
      have hsigm1 : sigm P.e0 P.r P.y0 (Y3 t - Y2 t) =
          2 * P.e0 * dimlessSigm (nondimEpsilon P / (NondimParams.ofDimensional P).a1)
            (rescaleY3 P Y3 (P.a * t) - rescaleY2 P Y2 (P.a * t) -
              (NondimParams.ofDimensional P).y01) := by
        have h := sigm_eq_two_mul_dimlessSigm (e0 := P.e0) (r := P.r) (y0 := P.y0)
          (ε := nondimEpsilon P) (a := (1 : ℝ)) (C := (1 : ℝ)) (Y := Y3 t - Y2 t)
          hε one_ne_zero
        simp only [one_mul, mul_one, div_one] at h
        rw [h, NondimParams.ofDimensional_a1, div_one]
        congr 2
        rw [rescaleY3_def, rescaleY2_def, ofDimensional_y01_eq, hdiv]
        ring
      rw [hsigm1, rescaleY1_def, NondimParams.ofDimensional_G, NondimParams.ofDimensional_a1, hdiv]
      simp only [s1]
      rw [hε_eq]
      field_simp [hA_ne, hB_ne, ha_ne, hr_ne, hC1_ne, he0_ne]
    · have hd2 := hasDerivAt_unscale_comp P.a s2 P.a (fun τ ↦ (hv τ).2.2.2.2.1) t
      refine hd2.congr_deriv ?_
      have hsigm2 : sigm P.e0 P.r P.y0 (P.c3 * Y1 t) =
          2 * P.e0 * dimlessSigm (nondimEpsilon P / (NondimParams.ofDimensional P).a2)
            (rescaleY1 P Y1 (P.a * t) - (NondimParams.ofDimensional P).y02) := by
        have h := sigm_eq_two_mul_dimlessSigm (e0 := P.e0) (r := P.r) (y0 := P.y0)
          (ε := nondimEpsilon P) (a := (1 / 4 : ℝ)) (C := P.C1) (Y := Y1 t)
          hε (by norm_num)
        have hc3 : (1 / 4 : ℝ) * P.C1 * Y1 t = P.c3 * Y1 t := by
          rw [DimensionalParams.c3_def, hα3]
        rw [hc3] at h
        rw [h, NondimParams.ofDimensional_a2]
        congr 2
        rw [rescaleY1_def, ofDimensional_y02_eq, hdiv]
        ring
      rw [hsigm2, rescaleY2_def, DimensionalParams.c4_def, NondimParams.ofDimensional_bStar,
        NondimParams.ofDimensional_alpha4, NondimParams.ofDimensional_a2, hdiv]
      simp only [s2]
      rw [hε_eq]
      field_simp [hB_ne, ha_ne, hr_ne, hC1_ne, he0_ne]
    · have hd3 := hasDerivAt_unscale_comp P.a s2 P.a (fun τ ↦ (hv τ).2.2.2.2.2) t
      refine hd3.congr_deriv ?_
      have hsigm3 : sigm P.e0 P.r P.y0 (P.C1 * Y1 t) =
          2 * P.e0 * dimlessSigm (nondimEpsilon P / (NondimParams.ofDimensional P).a3)
            (rescaleY1 P Y1 (P.a * t) - (NondimParams.ofDimensional P).y03) := by
        have h := sigm_eq_two_mul_dimlessSigm (e0 := P.e0) (r := P.r) (y0 := P.y0)
          (ε := nondimEpsilon P) (a := (1 : ℝ)) (C := P.C1) (Y := Y1 t)
          hε one_ne_zero
        simp only [one_mul, div_one] at h
        rw [h, NondimParams.ofDimensional_a3, div_one]
        congr 2
        rw [rescaleY1_def, ofDimensional_y03_eq, hdiv]
      rw [hsigm3, rescaleY3_def, rescaleInput_def, DimensionalParams.c2_def,
        NondimParams.ofDimensional_G, NondimParams.ofDimensional_alpha2,
        NondimParams.ofDimensional_a3, hdiv]
      simp only [s2]
      rw [hε_eq]
      field_simp [hA_ne, hB_ne, ha_ne, hr_ne, hC1_ne, he0_ne]
  · rintro ⟨V1, V2, V3, hV⟩
    let s1 : ℝ := P.r * P.C1 * nondimEpsilon P
    let s2 : ℝ := P.r * nondimEpsilon P
    refine ⟨fun τ ↦ s1 * V1 (τ / P.a) / P.a,
            fun τ ↦ s2 * V2 (τ / P.a) / P.a,
            fun τ ↦ s2 * V3 (τ / P.a) / P.a, fun τ ↦ ?_⟩
    have hy1_eq : rescaleY1 P Y1 = fun x : ℝ ↦ s1 * Y1 (x / P.a) :=
      funext fun x ↦ rescaleY1_def P Y1 x
    have hy2_eq : rescaleY2 P Y2 = fun x : ℝ ↦ s2 * Y2 (x / P.a) :=
      funext fun x ↦ rescaleY2_def P Y2 x
    have hy3_eq : rescaleY3 P Y3 = fun x : ℝ ↦ s2 * Y3 (x / P.a) :=
      funext fun x ↦ rescaleY3_def P Y3 x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy1_eq]
      exact hasDerivAt_rescale_comp s1 P.a ha_ne (fun t ↦ (hV t).1) τ
    · rw [hy2_eq]
      exact hasDerivAt_rescale_comp s2 P.a ha_ne (fun t ↦ (hV t).2.1) τ
    · rw [hy3_eq]
      exact hasDerivAt_rescale_comp s2 P.a ha_ne (fun t ↦ (hV t).2.2.1) τ
    · have hd1 := (hasDerivAt_rescale_comp s1 P.a ha_ne (fun t ↦ (hV t).2.2.2.1) τ).div_const P.a
      refine hd1.congr_deriv ?_
      have hsigm1 : sigm P.e0 P.r P.y0 (Y3 (τ / P.a) - Y2 (τ / P.a)) =
          2 * P.e0 * dimlessSigm (nondimEpsilon P / (NondimParams.ofDimensional P).a1)
            (rescaleY3 P Y3 τ - rescaleY2 P Y2 τ - (NondimParams.ofDimensional P).y01) := by
        have h := sigm_eq_two_mul_dimlessSigm (e0 := P.e0) (r := P.r) (y0 := P.y0)
          (ε := nondimEpsilon P) (a := (1 : ℝ)) (C := (1 : ℝ)) (Y := Y3 (τ / P.a) - Y2 (τ / P.a))
          hε one_ne_zero
        simp only [one_mul, mul_one, div_one] at h
        rw [h, NondimParams.ofDimensional_a1, div_one]
        congr 2
        rw [rescaleY3_def, rescaleY2_def, ofDimensional_y01_eq]
        ring
      rw [hsigm1, rescaleY1_def, NondimParams.ofDimensional_G, NondimParams.ofDimensional_a1]
      simp only [s1]
      rw [hε_eq]
      field_simp [hA_ne, hB_ne, ha_ne, hr_ne, hC1_ne, he0_ne]
    · have hd2 := (hasDerivAt_rescale_comp s2 P.a ha_ne
        (fun t ↦ (hV t).2.2.2.2.1) τ).div_const P.a
      refine hd2.congr_deriv ?_
      have hsigm2 : sigm P.e0 P.r P.y0 (P.c3 * Y1 (τ / P.a)) =
          2 * P.e0 * dimlessSigm (nondimEpsilon P / (NondimParams.ofDimensional P).a2)
            (rescaleY1 P Y1 τ - (NondimParams.ofDimensional P).y02) := by
        have h := sigm_eq_two_mul_dimlessSigm (e0 := P.e0) (r := P.r) (y0 := P.y0)
          (ε := nondimEpsilon P) (a := (1 / 4 : ℝ)) (C := P.C1) (Y := Y1 (τ / P.a))
          hε (by norm_num)
        have hc3 : (1 / 4 : ℝ) * P.C1 * Y1 (τ / P.a) = P.c3 * Y1 (τ / P.a) := by
          rw [DimensionalParams.c3_def, hα3]
        rw [hc3] at h
        rw [h, NondimParams.ofDimensional_a2]
        congr 2
      rw [hsigm2, rescaleY2_def, DimensionalParams.c4_def, NondimParams.ofDimensional_bStar,
        NondimParams.ofDimensional_alpha4, NondimParams.ofDimensional_a2]
      simp only [s2]
      rw [hε_eq]
      field_simp [hB_ne, ha_ne, hr_ne, hC1_ne, he0_ne]
    · have hd3 := (hasDerivAt_rescale_comp s2 P.a ha_ne
        (fun t ↦ (hV t).2.2.2.2.2) τ).div_const P.a
      refine hd3.congr_deriv ?_
      have hsigm3 : sigm P.e0 P.r P.y0 (P.C1 * Y1 (τ / P.a)) =
          2 * P.e0 * dimlessSigm (nondimEpsilon P / (NondimParams.ofDimensional P).a3)
            (rescaleY1 P Y1 τ - (NondimParams.ofDimensional P).y03) := by
        have h := sigm_eq_two_mul_dimlessSigm (e0 := P.e0) (r := P.r) (y0 := P.y0)
          (ε := nondimEpsilon P) (a := (1 : ℝ)) (C := P.C1) (Y := Y1 (τ / P.a))
          hε one_ne_zero
        simp only [one_mul, div_one] at h
        rw [h, NondimParams.ofDimensional_a3, div_one]
        congr 2
        rw [rescaleY1_def, ofDimensional_y03_eq]
      rw [hsigm3, rescaleY3_def, rescaleInput_def, DimensionalParams.c2_def,
        NondimParams.ofDimensional_G, NondimParams.ofDimensional_alpha2,
        NondimParams.ofDimensional_a3]
      simp only [s2]
      rw [hε_eq]
      field_simp [hA_ne, hB_ne, ha_ne, hr_ne, hC1_ne, he0_ne]

end Papers.arxiv_2411_16449
