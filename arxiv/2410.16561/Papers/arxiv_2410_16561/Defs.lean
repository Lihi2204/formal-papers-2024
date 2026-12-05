module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun, Xinwang Liu, Kun Yuan, "Revisiting
   Gradient Normalization and Clipping for Nonconvex SGD under Heavy-Tailed Noise: Necessity,
   Sufficiency, and Acceleration", arXiv:2410.16561 (v1), https://arxiv.org/abs/2410.16561.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_16561/README.md.
-/

public import PaperLib.Optimization.FirstOrder.GradientClippingExt
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Positivity

/-!
# Definitions, Standing Assumptions, and Algorithms (`arXiv:2410.16561v1`)

This module formalizes the stochastic optimization model, standing assumptions, gradient clipping
and general normalization operators, all seven algorithms, and sample-path filtration
infrastructure for Tao Sun, Xinwang Liu, and Kun Yuan, *Revisiting Gradient Normalization and
Clipping for Nonconvex SGD under Heavy-Tailed Noise: Necessity, Sufficiency, and Acceleration*
(`arXiv:2410.16561v1`).

## Main declarations

* Standing assumptions: `IsHeavyTailedNoise`, `IsGlobalSmoothObjective`
  (`Assumption 2'`), `IsIndivSmoothObjective`, and
  `IsSecondOrderSmoothObjective`.
* Operators & extensions: `clip` (`\Ch_h`), `IsGeneralNormalization` (Definition 6).
* Algorithm trajectories: `sgdcW`, `nsgdcW`/`nsgdcM`,
  `nsgdcvrW`/`nsgdcvrM`, `nsgdW`/`nsgdM`,
  `nsgdvrW`/`nsgdvrM`, `ansgdcW`/`ansgdcM`/`ansgdcV`, and
  `ansgdW`/`ansgdM`/`ansgdV`.
* Sample-path bounds & filtration: `dataFiltration`, `indep_succ_dataFiltration`,
  `norm_normalizedMomentumW_sub_init_le`, `norm_normalizedMomentumW_succ_sub_le`, and
  `exists_joint_standing_assumptions_witness`.

## Source correspondence

* `eq:model`, `\label{alg0}`–`\label{alg2-c}`, `Assumption 2'`, Definition 6, and
  `\label{alg3}` in `heavy-tailednoise2.tex`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2410_16561

/-! ### Standing assumptions -/

section Assumptions

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [mΞ : MeasurableSpace Ξ]

/-- Heavy-tailed stochastic gradient noise assumption: there exist constants
`0 < σ` and `p ∈ (1, 2]` such that `sup_w 𝔼_{ξ ~ D} ‖gF w ξ - gf w‖^p ≤ σ^p`. -/
structure IsHeavyTailedNoise (gF : E → Ξ → E) (gf : E → E) (D : Measure Ξ)
    (σ p : ℝ) : Prop where
  sigma_pos : 0 < σ
  one_lt_p : 1 < p
  p_le_two : p ≤ 2
  integrable_moment : ∀ w : E, Integrable (fun z ↦ ‖gF w z - gf w‖ ^ p) D
  moment_bound : ∀ w : E, ∫ z, ‖gF w z - gf w‖ ^ p ∂D ≤ σ ^ p

/-- Global gradient Lipschitz smoothness and unbiased stochastic gradient assumption
(`Assumption 2'`): `0 < L`, `f` has `L`-Lipschitz gradient `gf`, `f` is bounded below, and `gF` is
a jointly measurable unbiased stochastic gradient oracle under `D`. -/
structure IsGlobalSmoothObjective [MeasurableSpace E] (f : E → ℝ) (gf : E → E)
    (gF : E → Ξ → E) (D : Measure Ξ) (L : ℝ) : Prop where
  L_pos : 0 < L
  hasLipschitzGrad : TauCeti.HasLipschitzGrad L f gf
  bddBelow : BddBelow (Set.range f)
  stronglyMeasurable_gF : StronglyMeasurable (Function.uncurry gF)
  integrable_gF : ∀ w : E, Integrable (fun z ↦ gF w z) D
  unbiased : ∀ w : E, ∫ z, gF w z ∂D = gf w

/-- Individual gradient Lipschitz smoothness: each `F (·) z` is `L`-smooth with
gradient `gF (·) z`, bounded below, unbiased for `(f, gf)` under `D`, and `D`-a.s. bounded at
`w0` by `0 < B`. -/
structure IsIndivSmoothObjective [MeasurableSpace E] (F : E → Ξ → ℝ) (gF : E → Ξ → E)
    (f : E → ℝ) (gf : E → E) (D : Measure Ξ) (w0 : E) (L B : ℝ) : Prop where
  L_pos : 0 < L
  B_pos : 0 < B
  hasLipschitzGrad_indiv :
    ∀ z : Ξ, TauCeti.HasLipschitzGrad L (fun w ↦ F w z) (fun w ↦ gF w z)
  measurable_F : ∀ w : E, Measurable (fun z ↦ F w z)
  measurable_gF : ∀ w : E, Measurable (fun z ↦ gF w z)
  integrable_F : ∀ w : E, Integrable (fun z ↦ F w z) D
  integrable_gF : ∀ w : E, Integrable (fun z ↦ gF w z) D
  expectation_F : ∀ w : E, ∫ z, F w z ∂D = f w
  expectation_gF : ∀ w : E, ∫ z, gF w z ∂D = gf w
  bddBelow_indiv : ∀ z : Ξ, BddBelow (Set.range (fun w ↦ F w z))
  bddBelow_f : BddBelow (Set.range f)
  ae_bound_init : ∀ᵐ z ∂D, ‖gF w0 z‖ ≤ B

/-- Second-order smoothness: `0 < H` and `f` has `H`-Lipschitz Hessian. -/
structure IsSecondOrderSmoothObjective [CompleteSpace E] (f : E → ℝ) (H : ℝ) : Prop where
  H_pos : 0 < H
  hasLipschitzHessian : PaperLib.Optimization.HasLipschitzHessian H f

/-- General gradient normalization (Definition 6): an operator `G : E → E` with positive bounds
`l, U > 0` and a definite norm `n` satisfying `⟪x, G x⟫_ℝ ≥ l * n x` and `‖G x‖ ≤ U`. -/
structure IsGeneralNormalization (G : E → E) (n : Seminorm ℝ E) (l U : ℝ) : Prop where
  l_pos : 0 < l
  U_pos : 0 < U
  norm_definite : ∀ x : E, n x = 0 → x = 0
  inner_lower : ∀ x : E, l * n x ≤ ⟪x, G x⟫_ℝ
  norm_upper : ∀ x : E, ‖G x‖ ≤ U

end Assumptions

/-! ### Clipping, standard normalization, and derived smoothness facts -/

section ClipAndDir

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gradient clipping operator `\Ch_h(w) = \min\{1, h / ‖w‖\} w`, defined as the Euclidean
closed-ball projection `TauCeti.projClosedBall 0 h`. -/
def clip (h : ℝ) (w : E) : E :=
  TauCeti.projClosedBall (0 : E) h w

/-- Defining equation for `clip`. -/
theorem clip_def (h : ℝ) (w : E) : clip h w = TauCeti.projClosedBall (0 : E) h w := by rfl

/-- Pointwise norm bound `‖clip h w‖ ≤ h` for `0 ≤ h`. -/
theorem norm_clip_le {h : ℝ} (hh : 0 ≤ h) (w : E) : ‖clip h w‖ ≤ h := by
  simpa only [clip_def, sub_zero] using TauCeti.norm_projClosedBall_sub_le (c := (0 : E)) hh w

/-- Measurability of `clip h`. -/
theorem measurable_clip [MeasurableSpace E] [BorelSpace E] (h : ℝ) :
    Measurable (clip (E := E) h) := by
  have heq : clip (E := E) h = TauCeti.projClosedBall (0 : E) h := funext (clip_def h)
  rw [heq]
  exact TauCeti.measurable_projClosedBall (0 : E) h

/-- Measurability of `Optimization.normalizedDir`. -/
theorem measurable_normalizedDir [MeasurableSpace E] [BorelSpace E] :
    Measurable (Optimization.normalizedDir (E := E)) := by
  have heq : Optimization.normalizedDir (E := E) = fun x : E ↦ ‖x‖⁻¹ • x :=
    funext Optimization.normalizedDir_def
  rw [heq]
  exact measurable_norm.inv.smul measurable_id

end ClipAndDir

section ClipAndSmooth

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ξ]

/-- Standard gradient normalization `Optimization.normalizedDir` satisfies Definition 6 with
`l = 1`, `U = 1`, and the Euclidean norm. -/
theorem isGeneralNormalization_normalizedDir :
    IsGeneralNormalization (Optimization.normalizedDir (E := E))
      (normSeminorm ℝ E) 1 1 where
  l_pos := zero_lt_one
  U_pos := zero_lt_one
  norm_definite x hx := norm_eq_zero.1 hx
  inner_lower x := by simp
  norm_upper := Optimization.norm_normalizedDir_le_one

/-- Componentwise sign on `EuclideanSpace ℝ (Fin d)` satisfies Definition 6 with `l = 1`,
`U = Real.sqrt d`, and the `ℓ₁` norm. -/
theorem isGeneralNormalization_sign (d : ℕ) [NeZero d] :
    ∃ (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (n : Seminorm ℝ (EuclideanSpace ℝ (Fin d))),
      IsGeneralNormalization G n 1 (Real.sqrt d) := by
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
      (fun i ↦ if 0 < x i then 1 else if x i < 0 then -1 else 0)
  let n : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x ↦ ∑ i : Fin d, |x i|
      map_zero' := by simp
      add_le' x y := by
        calc
          ∑ i : Fin d, |(x + y) i| ≤ ∑ i : Fin d, (|x i| + |y i|) :=
            Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
          _ = ∑ i : Fin d, |x i| + ∑ i : Fin d, |y i| := Finset.sum_add_distrib
      neg' x := by simp [abs_neg]
      smul' c x := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, Real.norm_eq_abs] }
  refine ⟨G, n, zero_lt_one, Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d)), ?_, ?_, ?_⟩
  · intro x hx
    ext i
    have hle : |x i| ≤ ∑ j : Fin d, |x j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    have h0 : |x i| = 0 := le_antisymm (hx ▸ hle) (abs_nonneg _)
    exact abs_eq_zero.1 h0
  · intro x
    rw [one_mul, EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i : Fin d, |x i|) ≤
        ∑ i : Fin d, (if 0 < x i then (1 : ℝ) else if x i < 0 then -1 else 0) * x i
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h1 h2
    · rw [abs_of_pos h1, one_mul]
    · rw [abs_of_neg h2]
      linarith
    · have hx0 : x i = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      simp [hx0]
  · intro x
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖G x i‖ ^ 2 ≤ (d : ℝ) := by
      calc
        ∑ i : Fin d, ‖G x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change |if 0 < x i then (1 : ℝ) else if x i < 0 then -1 else 0| ^ 2 ≤ 1
          split_ifs <;> norm_num
        _ = d := by simp
    exact Real.sqrt_le_sqrt hsum

/-- Individual Lipschitz smoothness on a separable Hilbert space implies global
Lipschitz smoothness (`Assumption 2'`). -/
theorem IsIndivSmoothObjective.toIsGlobalSmoothObjective
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    {w0 : E} {L B : ℝ}
    (h : IsIndivSmoothObjective F gF f gf D w0 L B) :
    IsGlobalSmoothObjective f gf gF D L where
  L_pos := h.L_pos
  hasLipschitzGrad := by
    refine ⟨h.L_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hf_eq : f = fun w ↦ ∫ z, F w z ∂D := funext fun w ↦ (h.expectation_F w).symm
      have hgf_eq : gf x = ∫ z, gF x z ∂D := (h.expectation_gF x).symm
      rw [hf_eq, hgf_eq]
      have hmeas_F : ∀ᶠ w in 𝓝 x, AEStronglyMeasurable (F w) D :=
        Eventually.of_forall fun w ↦ (h.measurable_F w).aestronglyMeasurable
      have hint_Fx : Integrable (F x) D := h.integrable_F x
      have hmeas_g : AEStronglyMeasurable (fun z ↦ innerSL ℝ (gF x z)) D :=
        (innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable
          (h.measurable_gF x).aestronglyMeasurable
      have hbound : ∀ᵐ z ∂D, ∀ y ∈ Metric.ball x 1,
          ‖innerSL ℝ (gF y z)‖ ≤ B + L * (‖x - w0‖ + 1) := by
        filter_upwards [h.ae_bound_init] with z hz y hy
        have hnorm : ‖innerSL ℝ (gF y z)‖ = ‖gF y z‖ := by simp
        rw [hnorm]
        have h1 : ‖gF y z - gF w0 z‖ ≤ L * ‖y - w0‖ := (h.hasLipschitzGrad_indiv z).lipschitz y w0
        have h2 : ‖gF y z‖ ≤ ‖gF w0 z‖ + ‖gF y z - gF w0 z‖ := by
          simpa [sub_add_cancel] using norm_add_le (gF w0 z) (gF y z - gF w0 z)
        have h3 : ‖y - w0‖ ≤ ‖x - w0‖ + 1 := by
          have hyx : ‖y - x‖ < 1 := by
            simpa [dist_eq_norm] using Metric.mem_ball.1 hy
          have htri := norm_add_le (y - x) (x - w0)
          rw [sub_add_sub_cancel] at htri
          linarith
        nlinarith [h.L_pos]
      have hint_bound : Integrable (fun _ : Ξ ↦ B + L * (‖x - w0‖ + 1)) D := integrable_const _
      have hfd_indiv : ∀ᵐ z ∂D, ∀ y ∈ Metric.ball x 1,
          HasFDerivAt (fun w ↦ F w z) (innerSL ℝ (gF y z)) y :=
        Eventually.of_forall fun z y _ ↦ (h.hasLipschitzGrad_indiv z).hasFDerivAt y
      have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (Metric.ball_mem_nhds x zero_lt_one) hmeas_F hint_Fx hmeas_g hbound hint_bound hfd_indiv
      have hcomp : ∫ z, innerSL ℝ (gF x z) ∂D = innerSL ℝ (∫ z, gF x z ∂D) :=
        (innerSL ℝ (E := E)).integral_comp_comm (h.integrable_gF x)
      rw [hcomp] at hparam
      exact hparam
    · rw [← h.expectation_gF x, ← h.expectation_gF y,
        ← integral_sub (h.integrable_gF x) (h.integrable_gF y)]
      calc
        ‖∫ z, (gF x z - gF y z) ∂D‖
            ≤ ∫ z, ‖gF x z - gF y z‖ ∂D := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ξ, L * ‖x - y‖ ∂D := by
            refine integral_mono ((h.integrable_gF x).sub (h.integrable_gF y)).norm
              (integrable_const _) fun z ↦ (h.hasLipschitzGrad_indiv z).lipschitz x y
        _ = L * ‖x - y‖ := by simp
  bddBelow := h.bddBelow_f
  stronglyMeasurable_gF := by
    have hcont : ∀ z : Ξ, Continuous (fun w : E ↦ gF w z) :=
      fun z ↦ (h.hasLipschitzGrad_indiv z).continuous_grad
    have hm : ∀ w : E, StronglyMeasurable (fun z : Ξ ↦ gF w z) :=
      fun w ↦ (h.measurable_gF w).stronglyMeasurable
    have hunc := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont hm
    simpa [Function.uncurry_def] using hunc
  integrable_gF := h.integrable_gF
  unbiased := h.expectation_gF

end ClipAndSmooth

/-! ### The seven algorithms and shared sample-path geometry -/

section Algorithms

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Deterministic trajectory generator for normalized momentum algorithms: stores
`(w t, w (t + 1), m t)` at step `t`, initialized at `(w0, w0, 0)`, with step rule
`stepM m_prev w_curr w_prev ξ_next`. -/
def normalizedMomentumState
    (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E) (z : ℕ → Ξ) : ℕ → E × E × E
  | 0 => (w0, w0, 0)
  | k + 1 =>
    let st := normalizedMomentumState stepM γ w0 z k
    let mNext := stepM st.2.2 st.2.1 st.1 (z (k + 1))
    (st.2.1, st.2.1 - γ • Optimization.normalizedDir mNext, mNext)

/-- Iterate `w^t` extracted from `normalizedMomentumState`. -/
def normalizedMomentumW
    (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  (normalizedMomentumState stepM γ w0 z t).1

/-- Momentum `m^t` extracted from `normalizedMomentumState`. -/
def normalizedMomentumM
    (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  (normalizedMomentumState stepM γ w0 z t).2.2

@[simp]
theorem normalizedMomentumState_zero (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E)
    (z : ℕ → Ξ) :
    normalizedMomentumState stepM γ w0 z 0 = (w0, w0, 0) := by rfl

@[simp]
theorem normalizedMomentumState_succ (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (k : ℕ) :
    normalizedMomentumState stepM γ w0 z (k + 1) =
      let st := normalizedMomentumState stepM γ w0 z k
      let mNext := stepM st.2.2 st.2.1 st.1 (z (k + 1))
      (st.2.1, st.2.1 - γ • Optimization.normalizedDir mNext, mNext) := by rfl

@[simp]
theorem normalizedMomentumW_zero (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    normalizedMomentumW stepM γ w0 z 0 = w0 := by rfl

@[simp]
theorem normalizedMomentumW_one (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    normalizedMomentumW stepM γ w0 z 1 = w0 := by rfl

@[simp]
theorem normalizedMomentumM_zero (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    normalizedMomentumM stepM γ w0 z 0 = 0 := by rfl

theorem normalizedMomentumW_succ_eq_snd (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (k : ℕ) :
    normalizedMomentumW stepM γ w0 z (k + 1) =
      (normalizedMomentumState stepM γ w0 z k).2.1 := by rfl

theorem normalizedMomentumW_add_two (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (k : ℕ) :
    normalizedMomentumW stepM γ w0 z (k + 2) =
      normalizedMomentumW stepM γ w0 z (k + 1) -
        γ • Optimization.normalizedDir (normalizedMomentumM stepM γ w0 z (k + 1)) := by rfl

theorem normalizedMomentumM_succ (stepM : E → E → E → Ξ → E) (γ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (k : ℕ) :
    normalizedMomentumM stepM γ w0 z (k + 1) =
      stepM (normalizedMomentumM stepM γ w0 z k)
        (normalizedMomentumW stepM γ w0 z (k + 1))
        (normalizedMomentumW stepM γ w0 z k)
        (z (k + 1)) := by rfl

/-- Single-step distance bound `‖w^{t+1} - w^t‖ ≤ γ` for any `0 ≤ γ`. -/
theorem norm_normalizedMomentumW_succ_sub_le (stepM : E → E → E → Ξ → E) {γ : ℝ} (hγ : 0 ≤ γ)
    (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    ‖normalizedMomentumW stepM γ w0 z (t + 1) - normalizedMomentumW stepM γ w0 z t‖ ≤ γ := by
  cases t with
  | zero =>
    simp [hγ]
  | succ k =>
    rw [normalizedMomentumW_add_two, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Optimization.norm_normalizedDir_le_one _) hγ

/-- Trajectory drift bound `‖w^t - w^0‖ ≤ γ * t` for any `0 ≤ γ`. -/
theorem norm_normalizedMomentumW_sub_init_le (stepM : E → E → E → Ξ → E) {γ : ℝ} (hγ : 0 ≤ γ)
    (w0 : E) (z : ℕ → Ξ) :
    ∀ t : ℕ, ‖normalizedMomentumW stepM γ w0 z t - w0‖ ≤ γ * t
  | 0 => by simp
  | k + 1 => by
    have ih := norm_normalizedMomentumW_sub_init_le stepM hγ w0 z k
    have hstep := norm_normalizedMomentumW_succ_sub_le stepM hγ w0 z k
    have htri : ‖normalizedMomentumW stepM γ w0 z (k + 1) - w0‖ ≤
        ‖normalizedMomentumW stepM γ w0 z (k + 1) - normalizedMomentumW stepM γ w0 z k‖ +
          ‖normalizedMomentumW stepM γ w0 z k - w0‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (normalizedMomentumW stepM γ w0 z (k + 1) -
          normalizedMomentumW stepM γ w0 z k) (normalizedMomentumW stepM γ w0 z k - w0)
    push_cast
    linarith

/-- Algorithm 1: SGD with Clipping (SGDC),
`w^{t+1} = w^t - γ Clip_h(gF w^t ξ^{t+1})`. -/
def sgdcW (gF : E → Ξ → E) (γ h : ℝ) (w0 : E) (z : ℕ → Ξ) : ℕ → E
  | 0 => w0
  | t + 1 => sgdcW gF γ h w0 z t - γ • clip h (gF (sgdcW gF γ h w0 z t) (z (t + 1)))

@[simp]
theorem sgdcW_zero (gF : E → Ξ → E) (γ h : ℝ) (w0 : E) (z : ℕ → Ξ) :
    sgdcW gF γ h w0 z 0 = w0 := by rfl

@[simp]
theorem sgdcW_succ (gF : E → Ξ → E) (γ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    sgdcW gF γ h w0 z (t + 1) =
      sgdcW gF γ h w0 z t - γ • clip h (gF (sgdcW gF γ h w0 z t) (z (t + 1))) := by rfl

/-- Step rule for NSGDC. -/
def nsgdcStepM (gF : E → Ξ → E) (θ h : ℝ) (mPrev wCurr _wPrev : E) (ξCurr : Ξ) : E :=
  θ • mPrev + (1 - θ) • clip h (gF wCurr ξCurr)

theorem nsgdcStepM_def (gF : E → Ξ → E) (θ h : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) :
    nsgdcStepM gF θ h mPrev wCurr wPrev ξCurr =
      θ • mPrev + (1 - θ) • clip h (gF wCurr ξCurr) := by rfl

/-- Iterate `w^t` of NSGDC. -/
def nsgdcW (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumW (nsgdcStepM gF θ h) γ w0 z t

/-- Momentum `m^t` of NSGDC. -/
def nsgdcM (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumM (nsgdcStepM gF θ h) γ w0 z t

theorem nsgdcW_eq (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdcW gF γ θ h w0 z t = normalizedMomentumW (nsgdcStepM gF θ h) γ w0 z t := by rfl

theorem nsgdcM_eq (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdcM gF γ θ h w0 z t = normalizedMomentumM (nsgdcStepM gF θ h) γ w0 z t := by rfl

@[simp]
theorem nsgdcW_zero (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdcW gF γ θ h w0 z 0 = w0 := by rfl

@[simp]
theorem nsgdcW_one (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdcW gF γ θ h w0 z 1 = w0 := by rfl

@[simp]
theorem nsgdcM_zero (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdcM gF γ θ h w0 z 0 = 0 := by rfl

theorem nsgdcM_succ (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdcM gF γ θ h w0 z (k + 1) =
      θ • nsgdcM gF γ θ h w0 z k +
        (1 - θ) • clip h (gF (nsgdcW gF γ θ h w0 z (k + 1)) (z (k + 1))) := by rfl

theorem nsgdcW_add_two (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdcW gF γ θ h w0 z (k + 2) =
      nsgdcW gF γ θ h w0 z (k + 1) -
        γ • Optimization.normalizedDir (nsgdcM gF γ θ h w0 z (k + 1)) := by rfl

/-- Step rule for NSGDC-VR. -/
def nsgdcvrStepM (gF : E → Ξ → E) (θ h : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) : E :=
  θ • mPrev + (1 - θ) • clip h (gF wCurr ξCurr) + θ • (gF wCurr ξCurr - gF wPrev ξCurr)

theorem nsgdcvrStepM_def (gF : E → Ξ → E) (θ h : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) :
    nsgdcvrStepM gF θ h mPrev wCurr wPrev ξCurr =
      θ • mPrev + (1 - θ) • clip h (gF wCurr ξCurr) +
        θ • (gF wCurr ξCurr - gF wPrev ξCurr) := by rfl

/-- Iterate `w^t` of NSGDC-VR. -/
def nsgdcvrW (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumW (nsgdcvrStepM gF θ h) γ w0 z t

/-- Momentum `m^t` of NSGDC-VR. -/
def nsgdcvrM (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumM (nsgdcvrStepM gF θ h) γ w0 z t

theorem nsgdcvrW_eq (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdcvrW gF γ θ h w0 z t = normalizedMomentumW (nsgdcvrStepM gF θ h) γ w0 z t := by rfl

theorem nsgdcvrM_eq (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdcvrM gF γ θ h w0 z t = normalizedMomentumM (nsgdcvrStepM gF θ h) γ w0 z t := by rfl

@[simp]
theorem nsgdcvrW_zero (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdcvrW gF γ θ h w0 z 0 = w0 := by rfl

@[simp]
theorem nsgdcvrW_one (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdcvrW gF γ θ h w0 z 1 = w0 := by rfl

@[simp]
theorem nsgdcvrM_zero (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdcvrM gF γ θ h w0 z 0 = 0 := by rfl

theorem nsgdcvrM_succ (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdcvrM gF γ θ h w0 z (k + 1) =
      θ • nsgdcvrM gF γ θ h w0 z k +
        (1 - θ) • clip h (gF (nsgdcvrW gF γ θ h w0 z (k + 1)) (z (k + 1))) +
        θ • (gF (nsgdcvrW gF γ θ h w0 z (k + 1)) (z (k + 1)) -
          gF (nsgdcvrW gF γ θ h w0 z k) (z (k + 1))) := by rfl

theorem nsgdcvrW_add_two (gF : E → Ξ → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdcvrW gF γ θ h w0 z (k + 2) =
      nsgdcvrW gF γ θ h w0 z (k + 1) -
        γ • Optimization.normalizedDir (nsgdcvrM gF γ θ h w0 z (k + 1)) := by rfl

/-- Step rule for NSGD. -/
def nsgdStepM (gF : E → Ξ → E) (θ : ℝ) (mPrev wCurr _wPrev : E) (ξCurr : Ξ) : E :=
  θ • mPrev + (1 - θ) • gF wCurr ξCurr

theorem nsgdStepM_def (gF : E → Ξ → E) (θ : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) :
    nsgdStepM gF θ mPrev wCurr wPrev ξCurr =
      θ • mPrev + (1 - θ) • gF wCurr ξCurr := by rfl

/-- Iterate `w^t` of NSGD. -/
def nsgdW (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumW (nsgdStepM gF θ) γ w0 z t

/-- Momentum `m^t` of NSGD. -/
def nsgdM (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumM (nsgdStepM gF θ) γ w0 z t

theorem nsgdW_eq (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdW gF γ θ w0 z t = normalizedMomentumW (nsgdStepM gF θ) γ w0 z t := by rfl

theorem nsgdM_eq (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdM gF γ θ w0 z t = normalizedMomentumM (nsgdStepM gF θ) γ w0 z t := by rfl

@[simp]
theorem nsgdW_zero (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdW gF γ θ w0 z 0 = w0 := by rfl

@[simp]
theorem nsgdW_one (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdW gF γ θ w0 z 1 = w0 := by rfl

@[simp]
theorem nsgdM_zero (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdM gF γ θ w0 z 0 = 0 := by rfl

theorem nsgdM_succ (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdM gF γ θ w0 z (k + 1) =
      θ • nsgdM gF γ θ w0 z k + (1 - θ) • gF (nsgdW gF γ θ w0 z (k + 1)) (z (k + 1)) := by rfl

theorem nsgdW_add_two (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdW gF γ θ w0 z (k + 2) =
      nsgdW gF γ θ w0 z (k + 1) -
        γ • Optimization.normalizedDir (nsgdM gF γ θ w0 z (k + 1)) := by rfl

/-- Step rule for NSGD-VR. -/
def nsgdvrStepM (gF : E → Ξ → E) (θ : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) : E :=
  θ • mPrev + gF wCurr ξCurr - θ • gF wPrev ξCurr

theorem nsgdvrStepM_def (gF : E → Ξ → E) (θ : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) :
    nsgdvrStepM gF θ mPrev wCurr wPrev ξCurr =
      θ • mPrev + gF wCurr ξCurr - θ • gF wPrev ξCurr := by rfl

/-- Iterate `w^t` of NSGD-VR. -/
def nsgdvrW (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumW (nsgdvrStepM gF θ) γ w0 z t

/-- Momentum `m^t` of NSGD-VR. -/
def nsgdvrM (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumM (nsgdvrStepM gF θ) γ w0 z t

theorem nsgdvrW_eq (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdvrW gF γ θ w0 z t = normalizedMomentumW (nsgdvrStepM gF θ) γ w0 z t := by rfl

theorem nsgdvrM_eq (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdvrM gF γ θ w0 z t = normalizedMomentumM (nsgdvrStepM gF θ) γ w0 z t := by rfl

@[simp]
theorem nsgdvrW_zero (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdvrW gF γ θ w0 z 0 = w0 := by rfl

@[simp]
theorem nsgdvrW_one (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdvrW gF γ θ w0 z 1 = w0 := by rfl

@[simp]
theorem nsgdvrM_zero (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdvrM gF γ θ w0 z 0 = 0 := by rfl

theorem nsgdvrM_succ (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdvrM gF γ θ w0 z (k + 1) =
      θ • nsgdvrM gF γ θ w0 z k +
        gF (nsgdvrW gF γ θ w0 z (k + 1)) (z (k + 1)) -
        θ • gF (nsgdvrW gF γ θ w0 z k) (z (k + 1)) := by rfl

theorem nsgdvrW_add_two (gF : E → Ξ → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdvrW gF γ θ w0 z (k + 2) =
      nsgdvrW gF γ θ w0 z (k + 1) -
        γ • Optimization.normalizedDir (nsgdvrM gF γ θ w0 z (k + 1)) := by rfl

/-- Step rule for A-NSGDC. -/
def ansgdcStepM (gF : E → Ξ → E) (θ h ζ : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) : E :=
  let v := wCurr + ζ • (wCurr - wPrev)
  θ • mPrev + (1 - θ) • clip h (gF v ξCurr)

theorem ansgdcStepM_def (gF : E → Ξ → E) (θ h ζ : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) :
    ansgdcStepM gF θ h ζ mPrev wCurr wPrev ξCurr =
      θ • mPrev + (1 - θ) • clip h (gF (wCurr + ζ • (wCurr - wPrev)) ξCurr) := by rfl

/-- Iterate `w^t` of A-NSGDC. -/
def ansgdcW (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumW (ansgdcStepM gF θ h ζ) γ w0 z t

/-- Momentum `m^t` of A-NSGDC. -/
def ansgdcM (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumM (ansgdcStepM gF θ h ζ) γ w0 z t

/-- Extrapolated point `v^t = w^t + ζ (w^t - w^{t-1})` of A-NSGDC. -/
def ansgdcV (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  ansgdcW gF γ θ h ζ w0 z t +
    ζ • (ansgdcW gF γ θ h ζ w0 z t - ansgdcW gF γ θ h ζ w0 z (t - 1))

theorem ansgdcW_eq (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    ansgdcW gF γ θ h ζ w0 z t = normalizedMomentumW (ansgdcStepM gF θ h ζ) γ w0 z t := by rfl

theorem ansgdcM_eq (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    ansgdcM gF γ θ h ζ w0 z t = normalizedMomentumM (ansgdcStepM gF θ h ζ) γ w0 z t := by rfl

@[simp]
theorem ansgdcW_zero (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    ansgdcW gF γ θ h ζ w0 z 0 = w0 := by rfl

@[simp]
theorem ansgdcW_one (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    ansgdcW gF γ θ h ζ w0 z 1 = w0 := by rfl

@[simp]
theorem ansgdcM_zero (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    ansgdcM gF γ θ h ζ w0 z 0 = 0 := by rfl

theorem ansgdcV_succ (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    ansgdcV gF γ θ h ζ w0 z (k + 1) =
      ansgdcW gF γ θ h ζ w0 z (k + 1) +
        ζ • (ansgdcW gF γ θ h ζ w0 z (k + 1) - ansgdcW gF γ θ h ζ w0 z k) := by rfl

theorem ansgdcM_succ (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    ansgdcM gF γ θ h ζ w0 z (k + 1) =
      θ • ansgdcM gF γ θ h ζ w0 z k +
        (1 - θ) • clip h (gF (ansgdcV gF γ θ h ζ w0 z (k + 1)) (z (k + 1))) := by rfl

theorem ansgdcW_add_two (gF : E → Ξ → E) (γ θ h ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    ansgdcW gF γ θ h ζ w0 z (k + 2) =
      ansgdcW gF γ θ h ζ w0 z (k + 1) -
        γ • Optimization.normalizedDir (ansgdcM gF γ θ h ζ w0 z (k + 1)) := by rfl

/-- Step rule for A-NSGD. -/
def ansgdStepM (gF : E → Ξ → E) (θ ζ : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) : E :=
  let v := wCurr + ζ • (wCurr - wPrev)
  θ • mPrev + (1 - θ) • gF v ξCurr

theorem ansgdStepM_def (gF : E → Ξ → E) (θ ζ : ℝ) (mPrev wCurr wPrev : E) (ξCurr : Ξ) :
    ansgdStepM gF θ ζ mPrev wCurr wPrev ξCurr =
      θ • mPrev + (1 - θ) • gF (wCurr + ζ • (wCurr - wPrev)) ξCurr := by rfl

/-- Iterate `w^t` of A-NSGD. -/
def ansgdW (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumW (ansgdStepM gF θ ζ) γ w0 z t

/-- Momentum `m^t` of A-NSGD. -/
def ansgdM (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  normalizedMomentumM (ansgdStepM gF θ ζ) γ w0 z t

/-- Extrapolated point `v^t = w^t + ζ (w^t - w^{t-1})` of A-NSGD. -/
def ansgdV (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) : E :=
  ansgdW gF γ θ ζ w0 z t +
    ζ • (ansgdW gF γ θ ζ w0 z t - ansgdW gF γ θ ζ w0 z (t - 1))

theorem ansgdW_eq (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    ansgdW gF γ θ ζ w0 z t = normalizedMomentumW (ansgdStepM gF θ ζ) γ w0 z t := by rfl

theorem ansgdM_eq (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    ansgdM gF γ θ ζ w0 z t = normalizedMomentumM (ansgdStepM gF θ ζ) γ w0 z t := by rfl

@[simp]
theorem ansgdW_zero (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    ansgdW gF γ θ ζ w0 z 0 = w0 := by rfl

@[simp]
theorem ansgdW_one (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    ansgdW gF γ θ ζ w0 z 1 = w0 := by rfl

@[simp]
theorem ansgdM_zero (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    ansgdM gF γ θ ζ w0 z 0 = 0 := by rfl

theorem ansgdV_succ (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    ansgdV gF γ θ ζ w0 z (k + 1) =
      ansgdW gF γ θ ζ w0 z (k + 1) +
        ζ • (ansgdW gF γ θ ζ w0 z (k + 1) - ansgdW gF γ θ ζ w0 z k) := by rfl

theorem ansgdM_succ (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    ansgdM gF γ θ ζ w0 z (k + 1) =
      θ • ansgdM gF γ θ ζ w0 z k +
        (1 - θ) • gF (ansgdV gF γ θ ζ w0 z (k + 1)) (z (k + 1)) := by rfl

theorem ansgdW_add_two (gF : E → Ξ → E) (γ θ ζ : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    ansgdW gF γ θ ζ w0 z (k + 2) =
      ansgdW gF γ θ ζ w0 z (k + 1) -
        γ • Optimization.normalizedDir (ansgdM gF γ θ ζ w0 z (k + 1)) := by rfl

end Algorithms

/-! ### Natural filtration of the data stream and measurability -/

section FiltrationAndMeasurability

variable {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Natural filtration generated by the sample stream `ξ 1, …, ξ n`
(`dataFiltration _ _ _ 0 = ⊥`). -/
def dataFiltration (ξ : ℕ → Ω → Ξ) (hξ : ∀ i, Measurable (ξ i)) : Filtration ℕ mΩ where
  seq n := ⨆ i ∈ Finset.Ioc 0 n, MeasurableSpace.comap (ξ i) mΞ
  mono' _ _ hij := iSup₂_le fun i hi ↦
    le_iSup₂_of_le i
      (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hi).1, (Finset.mem_Ioc.1 hi).2.trans hij⟩) le_rfl
  le' _ := iSup₂_le fun i _ ↦ (hξ i).comap_le

theorem dataFiltration_apply (ξ : ℕ → Ω → Ξ) (hξ : ∀ i, Measurable (ξ i)) (n : ℕ) :
    dataFiltration ξ hξ n = ⨆ i ∈ Finset.Ioc 0 n, MeasurableSpace.comap (ξ i) mΞ := by rfl

@[simp]
theorem dataFiltration_zero (ξ : ℕ → Ω → Ξ) (hξ : ∀ i, Measurable (ξ i)) :
    dataFiltration ξ hξ 0 = ⊥ := by
  rw [dataFiltration_apply]
  simp

/-- `ξ (n + 1)` is measurable with respect to `dataFiltration ξ hξ (n + 1)`. -/
theorem measurable_succ_dataFiltration (ξ : ℕ → Ω → Ξ) (hξ : ∀ i, Measurable (ξ i)) (n : ℕ) :
    Measurable[dataFiltration ξ hξ (n + 1)] (ξ (n + 1)) := by
  rw [dataFiltration_apply]
  exact Measurable.mono (comap_measurable (ξ (n + 1)))
    (le_iSup₂_of_le (n + 1) (Finset.mem_Ioc.2 ⟨Nat.succ_pos n, le_rfl⟩) le_rfl) le_rfl

/-- When `(ξ i)` are mutually independent, `ξ (n + 1)` is independent of
`dataFiltration ξ hξ n`. -/
theorem indep_succ_dataFiltration {μ : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (n : ℕ) :
    Indep (mΞ.comap (ξ (n + 1))) (dataFiltration ξ hξ n) μ := by
  have h1 : Indep (⨆ i ∈ ({n + 1} : Set ℕ), mΞ.comap (ξ i))
      (⨆ i ∈ (Finset.Ioc 0 n : Set ℕ), mΞ.comap (ξ i)) μ :=
    ProbabilityTheory.indep_iSup_of_disjoint (fun i ↦ (hξ i).comap_le) hind.iIndep
      (by simp : Disjoint ({n + 1} : Set ℕ) (Finset.Ioc 0 n : Set ℕ))
  have hsingle : (⨆ i ∈ ({n + 1} : Set ℕ), mΞ.comap (ξ i)) = mΞ.comap (ξ (n + 1)) := by simp
  have hfin : (⨆ i ∈ (Finset.Ioc 0 n : Set ℕ), mΞ.comap (ξ i)) = dataFiltration ξ hξ n := by
    rw [dataFiltration_apply]
    simp
  rwa [hsingle, hfin] at h1

/-- Joint measurability of `normalizedMomentumState` with respect to `dataFiltration`. -/
theorem measurable_normalizedMomentumState {stepM : E → E → E → Ξ → E}
    (hstep : Measurable (fun p : E × E × E × Ξ ↦ stepM p.1 p.2.1 p.2.2.1 p.2.2.2))
    (γ : ℝ) (w0 : E) {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (k : ℕ) :
    Measurable[dataFiltration ξ hξ k]
      (fun ω ↦ normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k) := by
  induction k with
  | zero =>
    simp_rw [normalizedMomentumState_zero]
    exact measurable_const
  | succ k ih =>
    have ih' : Measurable[dataFiltration ξ hξ (k + 1)]
        (fun ω ↦ normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k) :=
      ih.mono ((dataFiltration ξ hξ).mono (Nat.le_succ k)) le_rfl
    have hξk : Measurable[dataFiltration ξ hξ (k + 1)] (ξ (k + 1)) :=
      measurable_succ_dataFiltration ξ hξ k
    have hmNext : Measurable[dataFiltration ξ hξ (k + 1)]
        (fun ω ↦
          let st := normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k
          stepM st.2.2 st.2.1 st.1 (ξ (k + 1) ω)) :=
      hstep.comp (ih'.snd.snd.prodMk (ih'.snd.fst.prodMk (ih'.fst.prodMk hξk)))
    have hnormDir : Measurable[dataFiltration ξ hξ (k + 1)]
        (fun ω ↦
          let st := normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k
          Optimization.normalizedDir (stepM st.2.2 st.2.1 st.1 (ξ (k + 1) ω))) :=
      measurable_normalizedDir.comp hmNext
    have hdir : Measurable[dataFiltration ξ hξ (k + 1)]
        (fun ω ↦
          let st := normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k
          st.2.1 - γ • Optimization.normalizedDir (stepM st.2.2 st.2.1 st.1 (ξ (k + 1) ω))) :=
      ih'.snd.fst.sub (hnormDir.const_smul γ)
    have hrec : (fun ω ↦ normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) (k + 1)) =
        fun ω ↦
          let st := normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k
          let mNext := stepM st.2.2 st.2.1 st.1 (ξ (k + 1) ω)
          (st.2.1, st.2.1 - γ • Optimization.normalizedDir mNext, mNext) := by
      funext ω
      exact normalizedMomentumState_succ stepM γ w0 (fun t ↦ ξ t ω) k
    rw [hrec]
    exact ih'.snd.fst.prodMk (hdir.prodMk hmNext)

/-- `w (k + 1)` is measurable with respect to `dataFiltration ξ hξ k`. -/
theorem measurable_normalizedMomentumW_succ {stepM : E → E → E → Ξ → E}
    (hstep : Measurable (fun p : E × E × E × Ξ ↦ stepM p.1 p.2.1 p.2.2.1 p.2.2.2))
    (γ : ℝ) (w0 : E) {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (k : ℕ) :
    Measurable[dataFiltration ξ hξ k]
      (fun ω ↦ normalizedMomentumW stepM γ w0 (fun t ↦ ξ t ω) (k + 1)) := by
  have heq : (fun ω ↦ normalizedMomentumW stepM γ w0 (fun t ↦ ξ t ω) (k + 1)) =
      fun ω ↦ (normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k).2.1 := by
    funext ω
    exact normalizedMomentumW_succ_eq_snd stepM γ w0 (fun t ↦ ξ t ω) k
  rw [heq]
  exact (measurable_normalizedMomentumState hstep γ w0 hξ k).snd.fst

/-- `w k` is measurable with respect to `dataFiltration ξ hξ k`. -/
theorem measurable_normalizedMomentumW {stepM : E → E → E → Ξ → E}
    (hstep : Measurable (fun p : E × E × E × Ξ ↦ stepM p.1 p.2.1 p.2.2.1 p.2.2.2))
    (γ : ℝ) (w0 : E) {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (k : ℕ) :
    Measurable[dataFiltration ξ hξ k]
      (fun ω ↦ normalizedMomentumW stepM γ w0 (fun t ↦ ξ t ω) k) := by
  have heq : (fun ω ↦ normalizedMomentumW stepM γ w0 (fun t ↦ ξ t ω) k) =
      fun ω ↦ (normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k).1 := by rfl
  rw [heq]
  exact (measurable_normalizedMomentumState hstep γ w0 hξ k).fst

/-- `m k` is measurable with respect to `dataFiltration ξ hξ k`. -/
theorem measurable_normalizedMomentumM {stepM : E → E → E → Ξ → E}
    (hstep : Measurable (fun p : E × E × E × Ξ ↦ stepM p.1 p.2.1 p.2.2.1 p.2.2.2))
    (γ : ℝ) (w0 : E) {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (k : ℕ) :
    Measurable[dataFiltration ξ hξ k]
      (fun ω ↦ normalizedMomentumM stepM γ w0 (fun t ↦ ξ t ω) k) := by
  have heq : (fun ω ↦ normalizedMomentumM stepM γ w0 (fun t ↦ ξ t ω) k) =
      fun ω ↦ (normalizedMomentumState stepM γ w0 (fun t ↦ ξ t ω) k).2.2 := by rfl
  rw [heq]
  exact (measurable_normalizedMomentumState hstep γ w0 hξ k).snd.snd

/-- Joint measurability of the `nsgdcStepM` update map. -/
theorem measurable_nsgdcStepM {gF : E → Ξ → E}
    (hgF : StronglyMeasurable (Function.uncurry gF)) (θ h : ℝ) :
    Measurable (fun p : E × E × E × Ξ ↦ nsgdcStepM gF θ h p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [nsgdcStepM_def]
  have hg1 : Measurable (fun p : E × E × E × Ξ ↦ gF p.2.1 p.2.2.2) :=
    hgF.measurable.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  exact (measurable_fst.const_smul θ).add
    (((measurable_clip h).comp hg1).const_smul (1 - θ))

/-- Joint measurability of the `nsgdcvrStepM` update map. -/
theorem measurable_nsgdcvrStepM {gF : E → Ξ → E}
    (hgF : StronglyMeasurable (Function.uncurry gF)) (θ h : ℝ) :
    Measurable (fun p : E × E × E × Ξ ↦ nsgdcvrStepM gF θ h p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [nsgdcvrStepM_def]
  have hg1 : Measurable (fun p : E × E × E × Ξ ↦ gF p.2.1 p.2.2.2) :=
    hgF.measurable.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have hg0 : Measurable (fun p : E × E × E × Ξ ↦ gF p.2.2.1 p.2.2.2) :=
    hgF.measurable.comp (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)
  exact ((measurable_fst.const_smul θ).add
    (((measurable_clip h).comp hg1).const_smul (1 - θ))).add ((hg1.sub hg0).const_smul θ)

/-- Joint measurability of the `nsgdStepM` update map. -/
theorem measurable_nsgdStepM {gF : E → Ξ → E}
    (hgF : StronglyMeasurable (Function.uncurry gF)) (θ : ℝ) :
    Measurable (fun p : E × E × E × Ξ ↦ nsgdStepM gF θ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [nsgdStepM_def]
  have hg1 : Measurable (fun p : E × E × E × Ξ ↦ gF p.2.1 p.2.2.2) :=
    hgF.measurable.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  exact (measurable_fst.const_smul θ).add (hg1.const_smul (1 - θ))

/-- Joint measurability of the `nsgdvrStepM` update map. -/
theorem measurable_nsgdvrStepM {gF : E → Ξ → E}
    (hgF : StronglyMeasurable (Function.uncurry gF)) (θ : ℝ) :
    Measurable (fun p : E × E × E × Ξ ↦ nsgdvrStepM gF θ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [nsgdvrStepM_def]
  have hg1 : Measurable (fun p : E × E × E × Ξ ↦ gF p.2.1 p.2.2.2) :=
    hgF.measurable.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have hg0 : Measurable (fun p : E × E × E × Ξ ↦ gF p.2.2.1 p.2.2.2) :=
    hgF.measurable.comp (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)
  exact ((measurable_fst.const_smul θ).add hg1).sub (hg0.const_smul θ)

end FiltrationAndMeasurability

/-! ### Standing-hypothesis non-vacuity witness -/

section Witness

/-- Concrete joint non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)` with `Ξ = Fin 2 → Bool`,
symmetric product Bernoulli noise `D`, and `F w z = ‖w‖^2 / 2 + ⟪rademacher z, w⟫_ℝ`, all four
standing assumptions (`IsHeavyTailedNoise`, `IsGlobalSmoothObjective`, `IsIndivSmoothObjective`,
`IsSecondOrderSmoothObjective`) hold jointly at `w0 ≠ 0` with `L = 1`, `H = 1`, `p = 3 / 2`,
`σ = √2`, `B = √2 / 2 + √2`, and a `IsGeneralNormalization` operator exists. -/
theorem exists_joint_standing_assumptions_witness :
    ∃ (Ξ : Type) (mΞ : MeasurableSpace Ξ) (D : @Measure Ξ mΞ)
      (_ : @IsProbabilityMeasure Ξ mΞ D)
      (F : EuclideanSpace ℝ (Fin 2) → Ξ → ℝ)
      (gF : EuclideanSpace ℝ (Fin 2) → Ξ → EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w0 : EuclideanSpace ℝ (Fin 2)) (σ p L B H : ℝ),
      IsHeavyTailedNoise (mΞ := mΞ) gF gf D σ p ∧
      IsGlobalSmoothObjective (mΞ := mΞ) f gf gF D L ∧
      IsIndivSmoothObjective (mΞ := mΞ) F gF f gf D w0 L B ∧
      IsSecondOrderSmoothObjective f H ∧
      (∃ (n : Seminorm ℝ (EuclideanSpace ℝ (Fin 2))) (l U : ℝ)
        (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsGeneralNormalization G n l U) := by
  let D1 : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hD1 : IsProbabilityMeasure D1 := by
    refine ⟨?_⟩
    dsimp only [D1]
    simp [ENNReal.inv_two_add_inv_two]
  let D : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ D1)
  have hD : IsProbabilityMeasure D := inferInstance
  let rademacher : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ if z i then 1 else -1)
  let F : EuclideanSpace ℝ (Fin 2) → (Fin 2 → Bool) → ℝ :=
    fun w z ↦ ‖w‖ ^ 2 / 2 + ⟪rademacher z, w⟫_ℝ
  let gF : EuclideanSpace ℝ (Fin 2) → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun w z ↦ w + rademacher z
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
  let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let w0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ ↦ 1 / 2)
  have hr_norm : ∀ z : Fin 2 → Bool, ‖rademacher z‖ = Real.sqrt 2 := by
    intro z
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖rademacher z i‖ ^ 2 = 2 := by
      simp [rademacher]
    rw [hsum]
  have hr_int : Integrable rademacher D := Integrable.of_finite
  have hr_exp : ∫ z, rademacher z ∂D = 0 := by
    ext i
    have hcoord : (∫ z, rademacher z ∂D) i = ∫ z, (rademacher z) i ∂D := by
      let ev : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (ev.integral_comp_comm hr_int).symm
    rw [hcoord, PiLp.zero_apply]
    have hpi : ∫ z : Fin 2 → Bool, (if z i then (1 : ℝ) else -1) ∂D =
        ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂D1 := by
      have hm := (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ D1) i)
      rw [← hm.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable
          (Measurable.of_discrete
            (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).aestronglyMeasurable]
    change ∫ z : Fin 2 → Bool, (if z i then (1 : ℝ) else -1) ∂D = 0
    rw [hpi]
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have ht : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    have hf : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    simp only [D1, integral_add_measure ht hf, integral_smul_measure, integral_dirac]
    norm_num
  have hindiv : IsIndivSmoothObjective F gF f gf D w0 1 (Real.sqrt 2 / 2 + Real.sqrt 2) := by
    refine
      { L_pos := zero_lt_one
        B_pos := by positivity
        hasLipschitzGrad_indiv := fun z ↦ by
          refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
          · have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
            have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪rademacher z, w⟫_ℝ)
                (innerSL ℝ (rademacher z)) x :=
              (innerSL ℝ (rademacher z)).hasFDerivAt
            have hadd := h1.add h2
            refine hadd.congr_fderiv ?_
            ext v
            simp [gF]
          · simp [gF]
        measurable_F := fun _ ↦ Measurable.of_discrete
        measurable_gF := fun _ ↦ Measurable.of_discrete
        integrable_F := fun _ ↦ Integrable.of_finite
        integrable_gF := fun _ ↦ Integrable.of_finite
        expectation_F := fun w ↦ by
          have hint1 : Integrable (fun _ : Fin 2 → Bool ↦ ‖w‖ ^ 2 / 2) D := integrable_const _
          have hint2 : Integrable (fun z ↦ ⟪rademacher z, w⟫_ℝ) D := Integrable.of_finite
          change ∫ z, (‖w‖ ^ 2 / 2 + ⟪rademacher z, w⟫_ℝ) ∂D = ‖w‖ ^ 2 / 2
          rw [integral_add hint1 hint2, integral_const]
          have hin : ∫ z, ⟪rademacher z, w⟫_ℝ ∂D = ⟪∫ z, rademacher z ∂D, w⟫_ℝ := by
            have hin_r : ∀ z, ⟪rademacher z, w⟫_ℝ = ⟪w, rademacher z⟫_ℝ :=
              fun z ↦ real_inner_comm _ _
            simp_rw [hin_r]
            rw [integral_inner hr_int w, real_inner_comm]
          rw [hin, hr_exp, inner_zero_left]
          simp
        expectation_gF := fun w ↦ by
          change ∫ z, (w + rademacher z) ∂D = w
          rw [integral_add (integrable_const w) hr_int, integral_const, hr_exp]
          simp
        bddBelow_indiv := fun z ↦ by
          refine ⟨-(‖rademacher z‖ ^ 2 / 2), ?_⟩
          rintro _ ⟨w, rfl⟩
          have hcs := abs_real_inner_le_norm (rademacher z) w
          have hlo : -(‖rademacher z‖ * ‖w‖) ≤ ⟪rademacher z, w⟫_ℝ := (abs_le.1 hcs).1
          have hsq : 0 ≤ (‖w‖ - ‖rademacher z‖) ^ 2 := sq_nonneg _
          dsimp only [F]
          nlinarith
        bddBelow_f := ⟨0, by rintro _ ⟨w, rfl⟩; dsimp only [f]; positivity⟩
        ae_bound_init := Filter.Eventually.of_forall fun z ↦ by
          have hw0 : ‖w0‖ = Real.sqrt 2 / 2 := by
            rw [EuclideanSpace.norm_eq]
            have hs : ∑ i : Fin 2, ‖w0 i‖ ^ 2 = 1 / 2 := by
              simp [w0]
              norm_num
            rw [hs, show (1 / 2 : ℝ) = 2 / 4 by norm_num, Real.sqrt_div zero_le_two,
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          calc
            ‖gF w0 z‖ = ‖w0 + rademacher z‖ := rfl
            _ ≤ ‖w0‖ + ‖rademacher z‖ := norm_add_le _ _
            _ = Real.sqrt 2 / 2 + Real.sqrt 2 := by rw [hw0, hr_norm z] }
  have hht : IsHeavyTailedNoise gF gf D (Real.sqrt 2) (3 / 2) := by
    refine ⟨Real.sqrt_pos.2 zero_lt_two, by norm_num, by norm_num,
      fun _ ↦ Integrable.of_finite, ?_⟩
    intro w
    have hconst : (fun z ↦ ‖gF w z - gf w‖ ^ (3 / 2 : ℝ)) =
        fun _ ↦ Real.sqrt 2 ^ (3 / 2 : ℝ) := by
      ext z
      simp [gF, gf, hr_norm z]
    rw [hconst, integral_const]
    simp
  have h2nd : IsSecondOrderSmoothObjective f 1 :=
    ⟨zero_lt_one, PaperLib.Optimization.hasLipschitzHessian_half_norm_sq.mono zero_le_one⟩
  exact ⟨Fin 2 → Bool, inferInstance, D, hD, F, gF, f, gf, w0, Real.sqrt 2, 3 / 2, 1,
    Real.sqrt 2 / 2 + Real.sqrt 2, 1, hht, hindiv.toIsGlobalSmoothObjective, hindiv, h2nd,
    ⟨normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)), 1, 1,
      Optimization.normalizedDir (E := EuclideanSpace ℝ (Fin 2)),
      isGeneralNormalization_normalizedDir⟩⟩

end Witness

end Papers.arxiv_2410_16561

end
