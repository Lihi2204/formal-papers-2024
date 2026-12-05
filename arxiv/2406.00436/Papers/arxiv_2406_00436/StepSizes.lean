module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "A computationally efficient
   arc-search interior-point algorithm for nonlinear constrained optimization", arXiv:2406.00436
   (v1), https://arxiv.org/abs/2406.00436. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00436.ArcSearch
public import Papers.arxiv_2406_00436.Defs
public import Papers.arxiv_2406_00436.IterateBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.UniformSpace.Compact

/-!
# Uniform Step-Size Lower Bounds (`arxiv-2406.00436`)

This module formalizes Assumption `(B4)` and the uniform positive step-size lower bounds of
Lemmas 4.9, 4.10, 4.11 (including both the Armijo repair and the fixed-decrease quadratic
interval), 4.13, and 4.14 for all three arc-search interior-point algorithms of Yaguang Yang's
paper, under standard Lean axioms.

## Main declarations

- `AssumptionB4`, `merit_arcEval_le_quadratic`: one-sided Lipschitz derivative assumption on the
  merit function along the elliptic arc and the resulting quadratic upper bound.
- `tildeAlphaBound`, `tildeAlphaBound_pos`, `tildeAlpha_positivity_of_bounds`,
  `exists_uniform_tildeAlpha`: repaired uniform positive lower bound for positivity preservation
  (Lemma 4.9 / `\label{tildeAlpha}`).
- `exists_uniform_barAlpha`: uniform positive lower bound for strict inequality feasibility
  (Lemma 4.10 / `\label{barAlpha}`).
- `armijoStepBound`, `armijoStepBound_pos`, `armijo_of_le_armijoStepBound`,
  `fixedDelta2_decrease_on_interval`: uniform positive lower bound for Armijo descent and the
  exact fixed-decrease quadratic interval (Lemma 4.11 / `\label{checkAlpha}`).
- `hatMeasure`, `exists_uniform_hatAlpha`: uniform positive lower bound preserving the wide
  neighborhood complementarity condition (Lemma 4.13 / `\label{AlphaH}`).
- `ArcStepAccepted`, `exists_uniform_stepSize`: simultaneous uniform positive step-size lower
  bound combining all four acceptance criteria (Lemma 4.14 / `\label{alphaKS}`).
-/

public section

namespace Papers.arxiv_2406_00436

open scoped BigOperators Matrix Gradient Topology
open Filter Matrix Optimization

/-! ### 1. Assumption `(B4)` and Quadratic Merit Bound -/

/-- One-sided Lipschitz derivative hypothesis on the merit function along the elliptic arcs
`t ↦ φ(v^k(t))` on `[0, π / 2]`. -/
def AssumptionB4 {n m p : ℕ} (P : NLP n m p) (v vdot vddot : ℕ → State n m p) : Prop :=
  ∃ L > 0, ∀ k, ∃ φ' : ℝ → ℝ,
    (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ merit P (arcEval (v k) (vdot k) (vddot k) t)) (φ' α) α) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ' α - φ' 0 ≤ L * α)

theorem assumptionB4_def {n m p : ℕ} (P : NLP n m p) (v vdot vddot : ℕ → State n m p) :
    AssumptionB4 P v vdot vddot =
      (∃ L > 0, ∀ k, ∃ φ' : ℝ → ℝ,
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t ↦ merit P (arcEval (v k) (vdot k) (vddot k) t)) (φ' α) α) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ' α - φ' 0 ≤ L * α)) := by rfl

@[simp] theorem assumptionB4_iff {n m p : ℕ} (P : NLP n m p) (v vdot vddot : ℕ → State n m p) :
    AssumptionB4 P v vdot vddot ↔
      ∃ L > 0, ∀ k, ∃ φ' : ℝ → ℝ,
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t ↦ merit P (arcEval (v k) (vdot k) (vddot k) t)) (φ' α) α) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ' α - φ' 0 ≤ L * α) := by rfl

/-- Quadratic upper bound on the merit function along an elliptic arc under a one-sided
Lipschitz derivative bound on `[0, π / 2]`. -/
theorem merit_arcEval_le_quadratic {n m p : ℕ} {P : NLP n m p} {v vdot vddot : State n m p}
    {φ' : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ merit P (arcEval v vdot vddot t)) (φ' α) α)
    (hlip : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ' α - φ' 0 ≤ L * α)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    merit P (arcEval v vdot vddot α) ≤ merit P v + φ' 0 * α + (1 / 2 : ℝ) * L * α ^ 2 := by
  let g : ℝ → ℝ := fun t ↦
    merit P (arcEval v vdot vddot t) - merit P v - φ' 0 * t - (1 / 2 : ℝ) * L * t ^ 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt g (φ' t - φ' 0 - L * t) t := by
    intro t ht
    have h1 := hderiv t ht
    have h2 : HasDerivAt (fun _ : ℝ ↦ merit P v) 0 t := hasDerivAt_const t _
    have h3 : HasDerivAt (fun s : ℝ ↦ φ' 0 * s) (φ' 0 * 1) t :=
      (hasDerivAt_id t).const_mul (φ' 0)
    have h4 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * L * s ^ 2)
        ((1 / 2 : ℝ) * L * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * L)
    convert ((h1.sub h2).sub h3).sub h4 using 1
    ring
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) (Real.pi / 2))) :=
    fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hg_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) (Real.pi / 2)), deriv g t ≤ 0 := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := interior_subset ht
    rw [(hg_deriv t ht').deriv]
    linarith [hlip t ht']
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2)) hg_cont hg_diff hg_nonpos
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hle : g α ≤ g 0 := hanti h0mem hα hα.1
  have hg0 : g 0 = 0 := by simp [g, arcEval_zero]
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-! ### 2. Positivity-Preserving Step-Size Lower Bound (Lemma 4.9) -/

/-- Repaired explicit positive root lower bound for positivity preservation along the elliptic
arc: `min (π / 2) ((-ζ₁ + √(ζ₁² + 4 (1 - δ₁) ζ₀ ζ₂)) / (2 ζ₂))`. -/
noncomputable def tildeAlphaBound (δ₁ ζ₀ ζ₁ ζ₂ : ℝ) : ℝ :=
  min (Real.pi / 2)
    ((-ζ₁ + Real.sqrt (ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂)) / (2 * ζ₂))

theorem tildeAlphaBound_def (δ₁ ζ₀ ζ₁ ζ₂ : ℝ) :
    tildeAlphaBound δ₁ ζ₀ ζ₁ ζ₂ =
      min (Real.pi / 2)
        ((-ζ₁ + Real.sqrt (ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂)) / (2 * ζ₂)) := by rfl

/-- Strict positivity and upper bound `π / 2` for `tildeAlphaBound`. -/
theorem tildeAlphaBound_pos {δ₁ ζ₀ ζ₁ ζ₂ : ℝ}
    (hδ₁_lt : δ₁ < 1) (hζ₀ : 0 < ζ₀) (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 < ζ₂) :
    0 < tildeAlphaBound δ₁ ζ₀ ζ₁ ζ₂ ∧ tildeAlphaBound δ₁ ζ₀ ζ₁ ζ₂ ≤ Real.pi / 2 := by
  rw [tildeAlphaBound_def]
  refine ⟨lt_min (by positivity) ?_, min_le_left _ _⟩
  refine div_pos ?_ (by positivity)
  have hpos : 0 < 4 * (1 - δ₁) * ζ₀ * ζ₂ := by
    have h1 : 0 < 1 - δ₁ := by linarith
    positivity
  have hlt : ζ₁ ^ 2 < ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂ := by linarith
  have hsq : ζ₁ < Real.sqrt (ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂) := by
    calc ζ₁ = Real.sqrt (ζ₁ ^ 2) := (Real.sqrt_sq hζ₁).symm
      _ < Real.sqrt (ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂) := Real.sqrt_lt_sqrt (sq_nonneg ζ₁) hlt
  linarith

private lemma one_sub_cos_le_sq {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    1 - Real.cos α ≤ α ^ 2 := by
  have hcos_nn : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hsin_le : Real.sin α ≤ α := Real.sin_le hα.1
  have h1 : 1 - Real.cos α ≤ (1 - Real.cos α) * (1 + Real.cos α) := by nlinarith
  have h2 : (1 - Real.cos α) * (1 + Real.cos α) = Real.sin α ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  have h3 : Real.sin α ^ 2 ≤ α ^ 2 := by nlinarith
  linarith

private lemma arc_coord_ge_of_bounds {a b c δ₁ ζ₀ ζ₁ ζ₂ α : ℝ}
    (hδ₁_lt : δ₁ < 1) (hζ₀ : 0 < ζ₀) (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 < ζ₂)
    (ha : ζ₀ ≤ a) (hb : |b| ≤ ζ₁) (hc : |c| ≤ ζ₂)
    (hα : α ∈ Set.Icc (0 : ℝ) (tildeAlphaBound δ₁ ζ₀ ζ₁ ζ₂)) :
    δ₁ * a ≤ a - b * Real.sin α + c * (1 - Real.cos α) := by
  have hα_pi : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨hα.1, le_trans hα.2 (by rw [tildeAlphaBound_def]; exact min_le_left _ _)⟩
  have hα_root : α ≤ (-ζ₁ + Real.sqrt (ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂)) / (2 * ζ₂) :=
    le_trans hα.2 (by rw [tildeAlphaBound_def]; exact min_le_right _ _)
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_pi.1 (by linarith [hα_pi.2, Real.pi_pos])
  have hsin_le : Real.sin α ≤ α := Real.sin_le hα_pi.1
  have hcos_nn : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
  have hcos_le : 1 - Real.cos α ≤ α ^ 2 := one_sub_cos_le_sq hα_pi
  have hdisc_nn : 0 ≤ ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂ := by
    have h1 : 0 < 1 - δ₁ := by linarith
    positivity
  have hlin : 2 * ζ₂ * α + ζ₁ ≤ Real.sqrt (ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂) := by
    have hmul := (le_div_iff₀ (show (0 : ℝ) < 2 * ζ₂ by positivity)).mp hα_root
    linarith
  have hsq : (2 * ζ₂ * α + ζ₁) ^ 2 ≤ ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂ := by
    have h0 : 0 ≤ 2 * ζ₂ * α + ζ₁ := by nlinarith [hα.1]
    have := pow_le_pow_left₀ h0 hlin 2
    rwa [Real.sq_sqrt hdisc_nn] at this
  have hquad : 0 ≤ (1 - δ₁) * ζ₀ - ζ₁ * α - ζ₂ * α ^ 2 := by nlinarith
  have hb_le : b ≤ ζ₁ := le_trans (le_abs_self b) hb
  have hc_ge : -ζ₂ ≤ c := by linarith [(abs_le.mp hc).1]
  have h1 : (1 - δ₁) * ζ₀ ≤ (1 - δ₁) * a := mul_le_mul_of_nonneg_left ha (by linarith)
  have h2 : b * Real.sin α ≤ ζ₁ * α := by
    calc b * Real.sin α ≤ ζ₁ * Real.sin α := mul_le_mul_of_nonneg_right hb_le hsin_nn
      _ ≤ ζ₁ * α := mul_le_mul_of_nonneg_left hsin_le hζ₁
  have h3 : -(ζ₂ * α ^ 2) ≤ c * (1 - Real.cos α) := by
    calc -(ζ₂ * α ^ 2) = (-ζ₂) * α ^ 2 := by ring
      _ ≤ (-ζ₂) * (1 - Real.cos α) := by nlinarith
      _ ≤ c * (1 - Real.cos α) := mul_le_mul_of_nonneg_right hc_ge hcos_nn
  linarith

/-- Pointwise positivity preservation along the elliptic arc on `[0, tildeAlphaBound]`. -/
theorem tildeAlpha_positivity_of_bounds {n m p : ℕ} {v vdot vddot : State n m p}
    {δ₁ ζ₀ ζ₁ ζ₂ : ℝ}
    (hδ₁_lt : δ₁ < 1) (hζ₀ : 0 < ζ₀) (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 < ζ₂)
    (hw₀ : ∀ i, ζ₀ ≤ v.w i) (hs₀ : ∀ i, ζ₀ ≤ v.s i) (hz₀ : ∀ i, ζ₀ ≤ v.z i)
    (hw₁ : ∀ i, |vdot.w i| ≤ ζ₁) (hs₁ : ∀ i, |vdot.s i| ≤ ζ₁) (hz₁ : ∀ i, |vdot.z i| ≤ ζ₁)
    (hw₂ : ∀ i, |vddot.w i| ≤ ζ₂) (hs₂ : ∀ i, |vddot.s i| ≤ ζ₂) (hz₂ : ∀ i, |vddot.z i| ≤ ζ₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (tildeAlphaBound δ₁ ζ₀ ζ₁ ζ₂)) (i : Fin p) :
    δ₁ * v.w i ≤ (arcEval v vdot vddot α).w i ∧
    δ₁ * v.s i ≤ (arcEval v vdot vddot α).s i ∧
    δ₁ * v.z i ≤ (arcEval v vdot vddot α).z i := by
  simp only [arcEval_w, arcEval_s, arcEval_z]
  exact ⟨arc_coord_ge_of_bounds hδ₁_lt hζ₀ hζ₁ hζ₂ (hw₀ i) (hw₁ i) (hw₂ i) hα,
    arc_coord_ge_of_bounds hδ₁_lt hζ₀ hζ₁ hζ₂ (hs₀ i) (hs₁ i) (hs₂ i) hα,
    arc_coord_ge_of_bounds hδ₁_lt hζ₀ hζ₁ hζ₂ (hz₀ i) (hz₁ i) (hz₂ i) hα⟩

/-- Uniform positivity-preserving step-size lower bound along a bounded primal-dual sequence. -/
theorem exists_uniform_tildeAlpha {n m p : ℕ} (v vdot vddot : ℕ → State n m p)
    {δ₁ ζ₀ M₁ M₂ : ℝ}
    (hδ₁_lt : δ₁ < 1) (hζ₀ : 0 < ζ₀)
    (hlow : ∀ k i, ζ₀ ≤ (v k).w i ∧ ζ₀ ≤ (v k).s i ∧ ζ₀ ≤ (v k).z i)
    (hM₁ : ∀ k idx, |stateToVec (vdot k) idx| ≤ M₁)
    (hM₂ : ∀ k idx, |stateToVec (vddot k) idx| ≤ M₂) :
    ∃ α_tilde > 0, α_tilde ≤ Real.pi / 2 ∧
      ∀ k i, ∀ α ∈ Set.Icc (0 : ℝ) α_tilde,
        δ₁ * (v k).w i ≤ (arcEval (v k) (vdot k) (vddot k) α).w i ∧
        δ₁ * (v k).s i ≤ (arcEval (v k) (vdot k) (vddot k) α).s i ∧
        δ₁ * (v k).z i ≤ (arcEval (v k) (vdot k) (vddot k) α).z i := by
  let ζ₁ : ℝ := max 0 M₁
  let ζ₂ : ℝ := max 1 M₂
  have hζ₁ : 0 ≤ ζ₁ := le_max_left 0 M₁
  have hζ₂ : 0 < ζ₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₂)
  obtain ⟨hpos, hpi⟩ := tildeAlphaBound_pos hδ₁_lt hζ₀ hζ₁ hζ₂
  refine ⟨tildeAlphaBound δ₁ ζ₀ ζ₁ ζ₂, hpos, hpi, fun k i α hα ↦ ?_⟩
  exact tildeAlpha_positivity_of_bounds hδ₁_lt hζ₀ hζ₁ hζ₂
    (fun j ↦ (hlow k j).1) (fun j ↦ (hlow k j).2.1) (fun j ↦ (hlow k j).2.2)
    (fun j ↦ le_trans (by simpa using hM₁ k (Sum.inr (Sum.inl j))) (le_max_right 0 M₁))
    (fun j ↦ le_trans (by simpa using hM₁ k (Sum.inr (Sum.inr (Sum.inl j)))) (le_max_right 0 M₁))
    (fun j ↦ le_trans (by simpa using hM₁ k (Sum.inr (Sum.inr (Sum.inr j)))) (le_max_right 0 M₁))
    (fun j ↦ le_trans (by simpa using hM₂ k (Sum.inr (Sum.inl j))) (le_max_right 1 M₂))
    (fun j ↦ le_trans (by simpa using hM₂ k (Sum.inr (Sum.inr (Sum.inl j)))) (le_max_right 1 M₂))
    (fun j ↦ le_trans (by simpa using hM₂ k (Sum.inr (Sum.inr (Sum.inr j)))) (le_max_right 1 M₂))
    hα i

/-! ### 3. Inequality Feasibility Step-Size Lower Bound (Lemma 4.10) -/

/-- Uniform step-size lower bound preserving strict inequality feasibility along the elliptic
arcs via uniform continuity on a compact ball. -/
theorem exists_uniform_barAlpha {n m p : ℕ} (P : NLP n m p) (v vdot vddot : ℕ → State n m p)
    {δ₁ ζ₀ M₁ M₂ : ℝ}
    (hB1 : AssumptionB1 v)
    (hM₁ : ∀ k idx, |stateToVec (vdot k) idx| ≤ M₁)
    (hM₂ : ∀ k idx, |stateToVec (vddot k) idx| ≤ M₂)
    (hContG : ∀ i, Continuous (P.ineqCon i))
    (hδ₁ : δ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hζ₀ : 0 < ζ₀)
    (hs_lb : ∀ k i, ζ₀ ≤ (v k).s i)
    (hs_le_g : ∀ k i, (v k).s i ≤ P.ineqCon i (v k).x) :
    ∃ α_bar > 0, α_bar ≤ Real.pi / 2 ∧
      ∀ k i, ∀ α ∈ Set.Icc (0 : ℝ) α_bar,
        δ₁ * (v k).s i ≤ P.ineqCon i (arcEval (v k) (vdot k) (vddot k) α).x ∧
        0 < P.ineqCon i (arcEval (v k) (vdot k) (vddot k) α).x := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨Real.pi / 2, by positivity, le_rfl, fun _ i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hp⟩, Finset.mem_univ _⟩
    obtain ⟨M_x, hMx⟩ := (assumptionB1_iff v).mp hB1
    let R₀ : ℝ := max M_x 0
    let C₁ : ℝ := max M₁ 0
    let C₂ : ℝ := max M₂ 0
    have hC₁ : 0 ≤ C₁ := le_max_right M₁ 0
    have hC₂ : 0 ≤ C₂ := le_max_right M₂ 0
    let K_lip : ℝ := Real.sqrt (n : ℝ) * (C₁ + C₂ * (Real.pi / 2)) + 1
    have hK_pos : 0 < K_lip := by
      have : 0 ≤ Real.sqrt (n : ℝ) * (C₁ + C₂ * (Real.pi / 2)) := by positivity
      dsimp only [K_lip]; linarith
    have hdist_le : ∀ k, ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        dist (arcEval (v k) (vdot k) (vddot k) α).x (v k).x ≤ K_lip * α := by
      intro k α hα
      rw [dist_eq_norm]
      have hcoord : ∀ j : Fin n,
          |((arcEval (v k) (vdot k) (vddot k) α).x - (v k).x).ofLp j| ≤
            (C₁ + C₂ * (Real.pi / 2)) * α := by
        intro j
        have hsub : ((arcEval (v k) (vdot k) (vddot k) α).x - (v k).x).ofLp j =
            -((vdot k).x.ofLp j * Real.sin α) + (vddot k).x.ofLp j * (1 - Real.cos α) := by
          simp only [PiLp.sub_apply, arcEval_x]
          ring
        rw [hsub]
        have hsin_nn : 0 ≤ Real.sin α :=
          Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
        have hsin_le : Real.sin α ≤ α := Real.sin_le hα.1
        have hcos_nn : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
        have hcos_le : 1 - Real.cos α ≤ α ^ 2 := one_sub_cos_le_sq hα
        have hd1 : |(vdot k).x.ofLp j| ≤ C₁ :=
          le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl j))) (le_max_left M₁ 0)
        have hd2 : |(vddot k).x.ofLp j| ≤ C₂ :=
          le_trans (by simpa using hM₂ k (Sum.inl (Sum.inl j))) (le_max_left M₂ 0)
        have h1 : |(vdot k).x.ofLp j * Real.sin α| ≤ C₁ * α := by
          rw [abs_mul, abs_of_nonneg hsin_nn]
          exact le_trans (mul_le_mul_of_nonneg_right hd1 hsin_nn)
            (mul_le_mul_of_nonneg_left hsin_le hC₁)
        have h2 : |(vddot k).x.ofLp j * (1 - Real.cos α)| ≤ C₂ * (Real.pi / 2) * α := by
          rw [abs_mul, abs_of_nonneg hcos_nn]
          have hsq : α ^ 2 ≤ (Real.pi / 2) * α := by nlinarith [hα.1, hα.2]
          calc |(vddot k).x.ofLp j| * (1 - Real.cos α)
              ≤ C₂ * (1 - Real.cos α) := mul_le_mul_of_nonneg_right hd2 hcos_nn
            _ ≤ C₂ * α ^ 2 := mul_le_mul_of_nonneg_left hcos_le hC₂
            _ ≤ C₂ * ((Real.pi / 2) * α) := mul_le_mul_of_nonneg_left hsq hC₂
            _ = C₂ * (Real.pi / 2) * α := by ring
        calc |-((vdot k).x.ofLp j * Real.sin α) + (vddot k).x.ofLp j * (1 - Real.cos α)|
            ≤ |-((vdot k).x.ofLp j * Real.sin α)| +
                |(vddot k).x.ofLp j * (1 - Real.cos α)| := abs_add_le _ _
          _ = |(vdot k).x.ofLp j * Real.sin α| +
                |(vddot k).x.ofLp j * (1 - Real.cos α)| := by rw [abs_neg]
          _ ≤ (C₁ + C₂ * (Real.pi / 2)) * α := by linarith
      have hsq : ‖(arcEval (v k) (vdot k) (vddot k) α).x - (v k).x‖ ^ 2 ≤
          (Real.sqrt (n : ℝ) * (C₁ + C₂ * (Real.pi / 2)) * α) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ j : Fin n, ‖((arcEval (v k) (vdot k) (vddot k) α).x - (v k).x).ofLp j‖ ^ 2 ≤
            ∑ _j : Fin n, ((C₁ + C₂ * (Real.pi / 2)) * α) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
        have hrhs : (Real.sqrt (n : ℝ) * (C₁ + C₂ * (Real.pi / 2)) * α) ^ 2 =
            (n : ℝ) * ((C₁ + C₂ * (Real.pi / 2)) * α) ^ 2 := by
          have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          calc (Real.sqrt (n : ℝ) * (C₁ + C₂ * (Real.pi / 2)) * α) ^ 2
              = Real.sqrt (n : ℝ) ^ 2 * ((C₁ + C₂ * (Real.pi / 2)) * α) ^ 2 := by ring
            _ = (n : ℝ) * ((C₁ + C₂ * (Real.pi / 2)) * α) ^ 2 := by rw [hsqn]
        simpa [hrhs] using hsum
      have hnorm_le : ‖(arcEval (v k) (vdot k) (vddot k) α).x - (v k).x‖ ≤
          Real.sqrt (n : ℝ) * (C₁ + C₂ * (Real.pi / 2)) * α := by
        have hrhs_nn : 0 ≤ Real.sqrt (n : ℝ) * (C₁ + C₂ * (Real.pi / 2)) * α := by
          have := hα.1; positivity
        nlinarith [norm_nonneg ((arcEval (v k) (vdot k) (vddot k) α).x - (v k).x)]
      dsimp only [K_lip]
      linarith [hα.1]
    let R : ℝ := R₀ + K_lip * (Real.pi / 2) + 1
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
    have hB_comp : IsCompact B := isCompact_closedBall 0 R
    have htol_pos : 0 < (1 - δ₁) * ζ₀ := by
      have : 0 < 1 - δ₁ := by linarith [hδ₁.2]
      positivity
    have huc : ∀ i : Fin p, ∃ δ > 0, ∀ x ∈ B, ∀ y ∈ B,
        dist x y < δ → |P.ineqCon i x - P.ineqCon i y| < (1 - δ₁) * ζ₀ := by
      intro i
      have h := Metric.uniformContinuousOn_iff.mp
        (hB_comp.uniformContinuousOn_of_continuous (hContG i).continuousOn)
        ((1 - δ₁) * ζ₀) htol_pos
      rcases h with ⟨δ, hδ_pos, hδ⟩
      exact ⟨δ, hδ_pos, fun x hx y hy hxy ↦ by simpa [Real.dist_eq] using hδ x hx y hy hxy⟩
    choose δ hδ_pos hδ using huc
    let δ_min : ℝ := Finset.univ.inf' hne δ
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_pos i
    let α_bar : ℝ := min (Real.pi / 2) (δ_min / (2 * K_lip))
    have hα_bar_pos : 0 < α_bar := lt_min (by positivity) (div_pos hδ_min_pos (by positivity))
    refine ⟨α_bar, hα_bar_pos, min_le_left _ _, fun k i α hα ↦ ?_⟩
    have hα_pi : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hα.1, le_trans hα.2 (min_le_left _ _)⟩
    have hx_mem : (v k).x ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖(v k).x‖ ≤ R₀ := le_trans (hMx k) (le_max_left M_x 0)
      have h2 : 0 ≤ K_lip * (Real.pi / 2) := by positivity
      dsimp only [R]; linarith
    have hxα_mem : (arcEval (v k) (vdot k) (vddot k) α).x ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖(arcEval (v k) (vdot k) (vddot k) α).x‖ ≤
          ‖(arcEval (v k) (vdot k) (vddot k) α).x - (v k).x‖ + ‖(v k).x‖ := by
        simpa [sub_add_cancel] using
          norm_add_le ((arcEval (v k) (vdot k) (vddot k) α).x - (v k).x) (v k).x
      have hd := hdist_le k α hα_pi
      rw [dist_eq_norm] at hd
      have h1 : ‖(v k).x‖ ≤ R₀ := le_trans (hMx k) (le_max_left M_x 0)
      have h2 : K_lip * α ≤ K_lip * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hα_pi.2 (le_of_lt hK_pos)
      dsimp only [R]; linarith
    have hdist_lt : dist (arcEval (v k) (vdot k) (vddot k) α).x (v k).x < δ i := by
      have h1 : dist (arcEval (v k) (vdot k) (vddot k) α).x (v k).x ≤ K_lip * α :=
        hdist_le k α hα_pi
      have h2 : K_lip * α ≤ δ_min / 2 := by
        have hle : α ≤ δ_min / (2 * K_lip) := le_trans hα.2 (min_le_right _ _)
        have hmul := (le_div_iff₀ (show (0 : ℝ) < 2 * K_lip by positivity)).mp hle
        linarith
      have h3 : δ_min ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
      linarith
    have hdiff := hδ i _ hxα_mem _ hx_mem hdist_lt
    have hmargin : (1 - δ₁) * ζ₀ ≤ (1 - δ₁) * (v k).s i :=
      mul_le_mul_of_nonneg_left (hs_lb k i) (by linarith [hδ₁.2])
    have hge : δ₁ * (v k).s i ≤ P.ineqCon i (arcEval (v k) (vdot k) (vddot k) α).x := by
      linarith [(abs_lt.mp hdiff).1, hs_le_g k i]
    have hpos : 0 < δ₁ * (v k).s i := mul_pos hδ₁.1 (lt_of_lt_of_le hζ₀ (hs_lb k i))
    exact ⟨hge, lt_of_lt_of_le hpos hge⟩

/-! ### 4. Armijo Descent and Fixed-Decrease Quadratic Interval (Lemma 4.11) -/

/-- Uniform step-size upper threshold guaranteeing the Armijo condition along an elliptic arc. -/
noncomputable def armijoStepBound (ε ρ σ_max L : ℝ) : ℝ :=
  min (Real.pi / 2) (4 * ε * (1 - ρ) * (1 - σ_max) / L)

theorem armijoStepBound_def (ε ρ σ_max L : ℝ) :
    armijoStepBound ε ρ σ_max L =
      min (Real.pi / 2) (4 * ε * (1 - ρ) * (1 - σ_max) / L) := by rfl

/-- Strict positivity and upper bound `π / 2` for `armijoStepBound`. -/
theorem armijoStepBound_pos {ε ρ σ_max L : ℝ}
    (hε : 0 < ε) (hρ : ρ < 1) (hσ_max : σ_max < 1) (hL : 0 < L) :
    0 < armijoStepBound ε ρ σ_max L ∧ armijoStepBound ε ρ σ_max L ≤ Real.pi / 2 := by
  rw [armijoStepBound_def]
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1σ : 0 < 1 - σ_max := by linarith
  exact ⟨lt_min (by positivity) (by positivity), min_le_left _ _⟩

/-- Every angle `α ∈ [0, armijoStepBound ε ρ σ_max L]` satisfies both the Armijo sufficient
decrease inequality and its multiplicative contraction corollary. -/
theorem armijo_of_le_armijoStepBound {n m p : ℕ} {P : NLP n m p} {v vdot vddot : State n m p}
    {φ' : ℝ → ℝ} {ε ρ σ σ_max L : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : 0 ≤ σ) (hσ_le : σ ≤ σ_max) (hσ_max : σ_max < 1) (hL : 0 < L)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (h1 : FirstOrderSystem P v σ vdot)
    (hφ_ge : ε ≤ merit P v)
    (hderiv : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ merit P (arcEval v vdot vddot t)) (φ' α) α)
    (hlip : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ' α - φ' 0 ≤ L * α)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (armijoStepBound ε ρ σ_max L)) :
    merit P (arcEval v vdot vddot α) ≤
      merit P v + ρ * Real.sin α * (-2 * merit P v + 2 * σ * (p : ℝ) * (dualMeasure v) ^ 2) ∧
    merit P (arcEval v vdot vddot α) ≤ merit P v * (1 - 2 * ρ * (1 - σ) * Real.sin α) := by
  have hα_pi : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨hα.1, le_trans hα.2 (by rw [armijoStepBound_def]; exact min_le_left _ _)⟩
  have hα_ub : α ≤ 4 * ε * (1 - ρ) * (1 - σ_max) / L :=
    le_trans hα.2 (by rw [armijoStepBound_def]; exact min_le_right _ _)
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hφ'0_eq : φ' 0 = deriv (fun t ↦ merit P (arcEval v vdot vddot t)) 0 :=
    (hderiv 0 h0mem).deriv.symm
  have hφ'0_val : φ' 0 = -2 * merit P v + 2 * σ * (p : ℝ) * (dualMeasure v) ^ 2 := by
    rw [hφ'0_eq, (hasDerivAt_merit_arcEval P v vdot vddot hf hEq hIneq).deriv,
      merit_arcEval_deriv_eq hp h1]
  have hφ'0_le : φ' 0 ≤ -2 * (1 - σ) * merit P v := by
    rw [hφ'0_eq]
    exact merit_arcEval_deriv_le hp hσ hf hEq hIneq h1
  have hφ'0_eps : φ' 0 ≤ -2 * (1 - σ_max) * ε := by
    have h1σ : 0 < 1 - σ_max := by linarith
    have h2 : (1 - σ_max) * ε ≤ (1 - σ) * merit P v := by nlinarith
    linarith
  have hφ'0_nonpos : φ' 0 ≤ 0 := by nlinarith [hσ_max, hε]
  have hquad := merit_arcEval_le_quadratic hderiv hlip hα_pi
  have hLα : L * α ≤ 4 * ε * (1 - ρ) * (1 - σ_max) := by
    have hmul := (le_div_iff₀ hL).mp hα_ub
    linarith
  have hcoeff : (1 - ρ) * φ' 0 + (1 / 2 : ℝ) * L * α ≤ 0 := by
    have h1ρ : 0 < 1 - ρ := by linarith [hρ.2]
    nlinarith
  have hlin : φ' 0 * α + (1 / 2 : ℝ) * L * α ^ 2 ≤ ρ * α * φ' 0 := by
    nlinarith [hα.1]
  have hsin_le : Real.sin α ≤ α := Real.sin_le hα.1
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_pi.1 (by linarith [hα_pi.2, Real.pi_pos])
  have hsin_term : ρ * α * φ' 0 ≤ ρ * Real.sin α * φ' 0 := by
    have : ρ * Real.sin α ≤ ρ * α := mul_le_mul_of_nonneg_left hsin_le (le_of_lt hρ.1)
    nlinarith
  have harmijo : merit P (arcEval v vdot vddot α) ≤
      merit P v + ρ * Real.sin α * (-2 * merit P v + 2 * σ * (p : ℝ) * (dualMeasure v) ^ 2) := by
    rw [← hφ'0_val]
    linarith
  refine ⟨harmijo, ?_⟩
  have hmul : ρ * Real.sin α * φ' 0 ≤ ρ * Real.sin α * (-2 * (1 - σ) * merit P v) :=
    mul_le_mul_of_nonneg_left hφ'0_le (mul_nonneg (le_of_lt hρ.1) hsin_nn)
  rw [← hφ'0_val] at harmijo
  linarith

/-- Exact quadratic fixed-decrease interval `[α_lo, min (π / 2) α_hi]` for a fixed target reduction
`0 < δ₂ ≤ 2 ε² (1 - σ_max)² / L`, with `α_hi ≥ 2 ε (1 - σ_max) / L`. -/
theorem fixedDelta2_decrease_on_interval {n m p : ℕ} {P : NLP n m p} {v vdot vddot : State n m p}
    {φ' : ℝ → ℝ} {ε σ σ_max L δ₂ : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hσ : 0 ≤ σ) (hσ_le : σ ≤ σ_max) (hσ_max : σ_max < 1)
    (hL : 0 < L) (hδ₂_pos : 0 < δ₂) (hδ₂_le : δ₂ ≤ 2 * ε ^ 2 * (1 - σ_max) ^ 2 / L)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (h1 : FirstOrderSystem P v σ vdot)
    (hφ_ge : ε ≤ merit P v)
    (hderiv : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ merit P (arcEval v vdot vddot t)) (φ' α) α)
    (hlip : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ' α - φ' 0 ≤ L * α) :
    let α_lo := (-φ' 0 - Real.sqrt ((φ' 0) ^ 2 - 2 * L * δ₂)) / L
    let α_hi := (-φ' 0 + Real.sqrt ((φ' 0) ^ 2 - 2 * L * δ₂)) / L
    0 < α_lo ∧ α_lo ≤ α_hi ∧ 2 * ε * (1 - σ_max) / L ≤ α_hi ∧
      ∀ α ∈ Set.Icc α_lo (min (Real.pi / 2) α_hi),
        merit P (arcEval v vdot vddot α) ≤ merit P v - δ₂ := by
  intro α_lo α_hi
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hφ'0_le : φ' 0 ≤ -2 * (1 - σ) * merit P v := by
    rw [(hderiv 0 h0mem).deriv.symm]
    exact merit_arcEval_deriv_le hp hσ hf hEq hIneq h1
  have hd_ge : 2 * ε * (1 - σ_max) ≤ -φ' 0 := by
    have h1σ : 0 < 1 - σ_max := by linarith
    nlinarith
  have hd_pos : 0 < -φ' 0 := by
    have h1σ : 0 < 1 - σ_max := by linarith
    nlinarith
  have hdisc_nn : 0 ≤ (φ' 0) ^ 2 - 2 * L * δ₂ := by
    have h1 : 2 * L * δ₂ ≤ 4 * ε ^ 2 * (1 - σ_max) ^ 2 := by
      have := (le_div_iff₀ hL).mp hδ₂_le
      linarith
    have h1σ : 0 < 1 - σ_max := by linarith
    have hsq : (2 * ε * (1 - σ_max)) ^ 2 ≤ (-φ' 0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd_ge 2
    have h4 : (2 * ε * (1 - σ_max)) ^ 2 = 4 * ε ^ 2 * (1 - σ_max) ^ 2 := by ring
    have hneg : (-φ' 0) ^ 2 = (φ' 0) ^ 2 := by ring
    linarith
  have hsqrt_lt : Real.sqrt ((φ' 0) ^ 2 - 2 * L * δ₂) < -φ' 0 := by
    have hlt : (φ' 0) ^ 2 - 2 * L * δ₂ < (-φ' 0) ^ 2 := by nlinarith
    calc Real.sqrt ((φ' 0) ^ 2 - 2 * L * δ₂)
        < Real.sqrt ((-φ' 0) ^ 2) := Real.sqrt_lt_sqrt hdisc_nn hlt
      _ = -φ' 0 := Real.sqrt_sq (le_of_lt hd_pos)
  have hα_lo_pos : 0 < α_lo := div_pos (by linarith) hL
  have hα_lo_le_hi : α_lo ≤ α_hi := by
    have hnn : 0 ≤ Real.sqrt ((φ' 0) ^ 2 - 2 * L * δ₂) := Real.sqrt_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL)
  have hα_hi_ge : 2 * ε * (1 - σ_max) / L ≤ α_hi := by
    have hnn : 0 ≤ Real.sqrt ((φ' 0) ^ 2 - 2 * L * δ₂) := Real.sqrt_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL)
  refine ⟨hα_lo_pos, hα_lo_le_hi, hα_hi_ge, fun α hα ↦ ?_⟩
  have hα_pi : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨le_of_lt (lt_of_lt_of_le hα_lo_pos hα.1), le_trans hα.2 (min_le_left _ _)⟩
  have hα_le_hi : α ≤ α_hi := le_trans hα.2 (min_le_right _ _)
  have hprod_nonpos : (α - α_lo) * (α - α_hi) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hα.1]) (by linarith)
  have hsum : α_lo + α_hi = -2 * φ' 0 / L := by
    dsimp only [α_lo, α_hi]; ring
  have hmul : α_lo * α_hi = 2 * δ₂ / L := by
    dsimp only [α_lo, α_hi]
    have hsq : Real.sqrt ((φ' 0) ^ 2 - 2 * L * δ₂) ^ 2 = (φ' 0) ^ 2 - 2 * L * δ₂ :=
      Real.sq_sqrt hdisc_nn
    have hLne : L ≠ 0 := ne_of_gt hL
    field_simp [hLne]
    nlinarith
  have hident : φ' 0 * α + (1 / 2 : ℝ) * L * α ^ 2 + δ₂ =
      (1 / 2 : ℝ) * L * ((α - α_lo) * (α - α_hi)) := by
    have hLne : L ≠ 0 := ne_of_gt hL
    calc φ' 0 * α + (1 / 2 : ℝ) * L * α ^ 2 + δ₂
        = (1 / 2 : ℝ) * L * (α ^ 2 - (-2 * φ' 0 / L) * α + 2 * δ₂ / L) := by
          field_simp [hLne]; ring
      _ = (1 / 2 : ℝ) * L * (α ^ 2 - (α_lo + α_hi) * α + α_lo * α_hi) := by rw [hsum, hmul]
      _ = (1 / 2 : ℝ) * L * ((α - α_lo) * (α - α_hi)) := by ring
  have hquad := merit_arcEval_le_quadratic hderiv hlip hα_pi
  have hnonpos : φ' 0 * α + (1 / 2 : ℝ) * L * α ^ 2 + δ₂ ≤ 0 := by
    rw [hident]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hprod_nonpos
  linarith

/-! ### 5. Wide-Neighborhood Complementarity Margin (Lemma 4.13) -/

/-- Wide-neighborhood complementarity margin `min_i (z_i(α) s_i(α)) - (1 / 2) min (Z⁰ s⁰) ·
φ(v(α)) / φ(v⁰)` along an elliptic arc. -/
noncomputable def hatMeasure {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (α : ℝ) : ℝ :=
  minCompl (arcEval v vdot vddot α) -
    (1 / 2 : ℝ) * minCompl v₀ * (merit P (arcEval v vdot vddot α) / merit P v₀)

theorem hatMeasure_def {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (α : ℝ) :
    hatMeasure P v₀ v vdot vddot α =
      minCompl (arcEval v vdot vddot α) -
        (1 / 2 : ℝ) * minCompl v₀ * (merit P (arcEval v vdot vddot α) / merit P v₀) := by rfl

/-- Uniform positive step-size lower bound preserving nonnegativity of `hatMeasure` along a
sequence in `Ω(ε)`. -/
theorem exists_uniform_hatAlpha {n m p : ℕ} [NeZero p] (alg : AlgoVariant) (P : NLP n m p)
    (v₀ : State n m p) (v vdot vddot : ℕ → State n m p) (σ : ℕ → ℝ)
    {ε σ_max M₁ M₂ : ℝ}
    (hv₀ : IsStrictlyPositive v₀) (hφ₀ : 0 < merit P v₀) (hε : 0 < ε)
    (hΩ : ∀ k, v k ∈ omegaSet P v₀ ε)
    (h1 : ∀ k, FirstOrderSystem P (v k) (σ k) (vdot k))
    (h2 : ∀ k, SecondOrderSystem alg P (v k) (vdot k) (vddot k))
    (hσ_nonneg : ∀ k, 0 ≤ σ k) (hσ_le : ∀ k, σ k ≤ σ_max) (hσ_max : σ_max < 1)
    (hM₁ : ∀ k idx, |stateToVec (vdot k) idx| ≤ M₁)
    (hM₂ : ∀ k idx, |stateToVec (vddot k) idx| ≤ M₂)
    (hf : ∀ k, ContDiffAt ℝ 2 P.obj (v k).x)
    (hEq : ∀ k j, ContDiffAt ℝ 2 (P.eqCon j) (v k).x)
    (hIneq : ∀ k i, ContDiffAt ℝ 2 (P.ineqCon i) (v k).x)
    (hB4 : AssumptionB4 P v vdot vddot) :
    ∃ α_hat > 0, α_hat ≤ Real.pi / 2 ∧
      ∀ k, ∀ α ∈ Set.Icc (0 : ℝ) α_hat, 0 ≤ hatMeasure P v₀ (v k) (vdot k) (vddot k) α := by
  obtain ⟨L, hL_pos, hL⟩ := hB4
  let γ₀ : ℝ := (1 / 2 : ℝ) * minCompl v₀ / merit P v₀
  have hγ₀_pos : 0 < γ₀ := by
    have hmin0 : 0 < minCompl v₀ := minCompl_pos hv₀
    positivity
  let C₁ : ℝ := max 0 M₁
  let C₂ : ℝ := max 0 M₂
  have hC₁ : 0 ≤ C₁ := le_max_left 0 M₁
  have hC₂ : 0 ≤ C₂ := le_max_left 0 M₂
  let K_hat : ℝ := (1 / 2 : ℝ) * γ₀ * L + 2 * C₁ * C₂ + C₂ ^ 2 + C₁ ^ 2
  have hK_pos : 0 < K_hat := by positivity
  have h1σ_pos : 0 < 1 - σ_max := by linarith
  let α_hat : ℝ := min 1 (min (Real.pi / 2) ((1 - σ_max) * γ₀ * ε / K_hat))
  have hα_hat_pos : 0 < α_hat :=
    lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hα_hat_pi : α_hat ≤ Real.pi / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  refine ⟨α_hat, hα_hat_pos, hα_hat_pi, fun k α hα ↦ ?_⟩
  rw [hatMeasure_def, sub_nonneg, le_minCompl_iff]
  have hα_le1 : α ≤ 1 := le_trans hα.2 (min_le_left _ _)
  have hα_pi : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hα.1, le_trans hα.2 hα_hat_pi⟩
  have hα_K : K_hat * α ≤ (1 - σ_max) * γ₀ * ε := by
    have hmul :=
      (le_div_iff₀ hK_pos).mp (le_trans hα.2 (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith only [hmul]
  have hΩk := (mem_omegaSet_iff P v₀ ε (v k)).mp (hΩ k)
  obtain ⟨φ', hderiv, hlip⟩ := hL k
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hφ'0_le : φ' 0 ≤ -2 * (1 - σ k) * merit P (v k) := by
    rw [(hderiv 0 h0mem).deriv.symm]
    exact merit_arcEval_deriv_le (NeZero.pos p) (hσ_nonneg k) (hf k) (hEq k) (hIneq k) (h1 k)
  have hquad := merit_arcEval_le_quadratic hderiv hlip hα_pi
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_pi.1 (by linarith only [hα_pi.2, Real.pi_pos])
  have hsin_le : Real.sin α ≤ α := Real.sin_le hα_pi.1
  have hsin_le1 : Real.sin α ≤ 1 := Real.sin_le_one α
  have hcos_nn : 0 ≤ 1 - Real.cos α := by linarith only [Real.cos_le_one α]
  have hcos_le : 1 - Real.cos α ≤ α ^ 2 := one_sub_cos_le_sq hα_pi
  have hγ_phi : γ₀ * merit P (v k) ≤ minCompl (v k) := by
    have heq : γ₀ * merit P (v k) =
        (1 / 2 : ℝ) * minCompl v₀ * (merit P (v k) / merit P v₀) := by
      dsimp only [γ₀]; ring
    rw [heq]
    exact hΩk.2.2.2
  have hμ_ge : γ₀ * merit P (v k) ≤ dualMeasure (v k) :=
    le_trans hγ_phi (minCompl_le_dualMeasure (v k))
  intro i
  have hzs_eq := arcEval_z_mul_s (h1 k) (h2 k) i α
  have hzs_ge : γ₀ * merit P (v k) ≤ (v k).z i * (v k).s i :=
    le_trans hγ_phi (minCompl_le (v k) i)
  have hdz : |(vdot k).z i| ≤ C₁ :=
    le_trans (by simpa using hM₁ k (Sum.inr (Sum.inr (Sum.inr i)))) (le_max_right 0 M₁)
  have hds : |(vdot k).s i| ≤ C₁ :=
    le_trans (by simpa using hM₁ k (Sum.inr (Sum.inr (Sum.inl i)))) (le_max_right 0 M₁)
  have hddz : |(vddot k).z i| ≤ C₂ :=
    le_trans (by simpa using hM₂ k (Sum.inr (Sum.inr (Sum.inr i)))) (le_max_right 0 M₂)
  have hdds : |(vddot k).s i| ≤ C₂ :=
    le_trans (by simpa using hM₂ k (Sum.inr (Sum.inr (Sum.inl i)))) (le_max_right 0 M₂)
  have hη₁_bound : |((vdot k).z i * (vddot k).s i + (vddot k).z i * (vdot k).s i)| ≤
      2 * C₁ * C₂ := by
    have hp1 : |(vdot k).z i * (vddot k).s i| ≤ C₁ * C₂ := by
      rw [abs_mul]; exact mul_le_mul hdz hdds (abs_nonneg _) hC₁
    have hp2 : |(vddot k).z i * (vdot k).s i| ≤ C₂ * C₁ := by
      rw [abs_mul]; exact mul_le_mul hddz hds (abs_nonneg _) hC₂
    calc |(vdot k).z i * (vddot k).s i + (vddot k).z i * (vdot k).s i|
        ≤ |(vdot k).z i * (vddot k).s i| + |(vddot k).z i * (vdot k).s i| := abs_add_le _ _
      _ ≤ 2 * C₁ * C₂ := by linarith only [hp1, hp2]
  have hη₂_bound : |((vddot k).z i * (vddot k).s i - (vdot k).z i * (vdot k).s i)| ≤
      C₂ ^ 2 + C₁ ^ 2 := by
    have hp1 : |(vddot k).z i * (vddot k).s i| ≤ C₂ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hddz hdds (abs_nonneg _) hC₂
    have hp2 : |(vdot k).z i * (vdot k).s i| ≤ C₁ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hdz hds (abs_nonneg _) hC₁
    calc |(vddot k).z i * (vddot k).s i - (vdot k).z i * (vdot k).s i|
        ≤ |(vddot k).z i * (vddot k).s i| + |(vdot k).z i * (vdot k).s i| := abs_sub _ _
      _ ≤ C₂ ^ 2 + C₁ ^ 2 := by linarith only [hp1, hp2]
  have hterm1 : (γ₀ * merit P (v k)) * (1 - Real.sin α) ≤
      (v k).z i * (v k).s i * (1 - Real.sin α) :=
    mul_le_mul_of_nonneg_right hzs_ge (by linarith only [hsin_le1])
  have hterm2 : σ k * (γ₀ * merit P (v k)) * Real.sin α ≤
      σ k * dualMeasure (v k) * Real.sin α :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hμ_ge (hσ_nonneg k)) hsin_nn
  have hα3 : Real.sin α * (1 - Real.cos α) ≤ α ^ 2 := by
    calc Real.sin α * (1 - Real.cos α)
        ≤ 1 * (1 - Real.cos α) := mul_le_mul_of_nonneg_right hsin_le1 hcos_nn
      _ = 1 - Real.cos α := one_mul _
      _ ≤ α ^ 2 := hcos_le
  have hα4 : (1 - Real.cos α) ^ 2 ≤ α ^ 2 := by
    have hα_sq_le1 : α ^ 2 ≤ 1 := by
      calc α ^ 2 = α * α := sq α
        _ ≤ 1 * 1 := mul_le_mul hα_le1 hα_le1 hα.1 zero_le_one
        _ = 1 := one_mul 1
    calc (1 - Real.cos α) ^ 2
        ≤ (α ^ 2) ^ 2 := pow_le_pow_left₀ hcos_nn hcos_le 2
      _ = α ^ 2 * α ^ 2 := sq (α ^ 2)
      _ ≤ 1 * α ^ 2 := mul_le_mul_of_nonneg_right hα_sq_le1 (sq_nonneg α)
      _ = α ^ 2 := one_mul _
  have hterm3 : -((2 * C₁ * C₂) * α ^ 2) ≤
      -((vdot k).z i * (vddot k).s i + (vddot k).z i * (vdot k).s i) *
        Real.sin α * (1 - Real.cos α) := by
    have hprod_nn : 0 ≤ Real.sin α * (1 - Real.cos α) := mul_nonneg hsin_nn hcos_nn
    have h1 : ((vdot k).z i * (vddot k).s i + (vddot k).z i * (vdot k).s i) *
        (Real.sin α * (1 - Real.cos α)) ≤ (2 * C₁ * C₂) * α ^ 2 := by
      calc ((vdot k).z i * (vddot k).s i + (vddot k).z i * (vdot k).s i) *
            (Real.sin α * (1 - Real.cos α))
          ≤ (2 * C₁ * C₂) * (Real.sin α * (1 - Real.cos α)) :=
            mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hη₁_bound) hprod_nn
        _ ≤ (2 * C₁ * C₂) * α ^ 2 := mul_le_mul_of_nonneg_left hα3 (by positivity)
    linarith only [h1]
  have hterm4 : -((C₂ ^ 2 + C₁ ^ 2) * α ^ 2) ≤
      ((vddot k).z i * (vddot k).s i - (vdot k).z i * (vdot k).s i) * (1 - Real.cos α) ^ 2 := by
    have h1 : -(C₂ ^ 2 + C₁ ^ 2) ≤
        (vddot k).z i * (vddot k).s i - (vdot k).z i * (vdot k).s i := by
      linarith only [(abs_le.mp hη₂_bound).1]
    have hC_nn : 0 ≤ C₂ ^ 2 + C₁ ^ 2 := by positivity
    have h2 : (C₂ ^ 2 + C₁ ^ 2) * (1 - Real.cos α) ^ 2 ≤ (C₂ ^ 2 + C₁ ^ 2) * α ^ 2 :=
      mul_le_mul_of_nonneg_left hα4 hC_nn
    have h3 : (-(C₂ ^ 2 + C₁ ^ 2)) * (1 - Real.cos α) ^ 2 ≤
        ((vddot k).z i * (vddot k).s i - (vdot k).z i * (vdot k).s i) *
          (1 - Real.cos α) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith only [h2, h3]
  have hmerit_ub : (1 / 2 : ℝ) * minCompl v₀ *
      (merit P (arcEval (v k) (vdot k) (vddot k) α) / merit P v₀) ≤
      γ₀ * (merit P (v k) - 2 * (1 - σ k) * merit P (v k) * α + (1 / 2 : ℝ) * L * α ^ 2) := by
    have heq : (1 / 2 : ℝ) * minCompl v₀ *
        (merit P (arcEval (v k) (vdot k) (vddot k) α) / merit P v₀) =
        γ₀ * merit P (arcEval (v k) (vdot k) (vddot k) α) := by
      dsimp only [γ₀]; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hγ₀_pos)
    have hα_deriv : φ' 0 * α ≤ -2 * (1 - σ k) * merit P (v k) * α :=
      mul_le_mul_of_nonneg_right hφ'0_le hα.1
    linarith only [hquad, hα_deriv]
  have hlin_gain : (1 - σ_max) * γ₀ * ε * α ≤
      (1 - σ k) * γ₀ * merit P (v k) * (2 * α - Real.sin α) := by
    have h1a : 1 - σ_max ≤ 1 - σ k := by linarith only [hσ_le k]
    have h1 : (1 - σ_max) * ε ≤ (1 - σ k) * merit P (v k) :=
      mul_le_mul h1a hΩk.2.1 (le_of_lt hε) (by linarith only [h1a, h1σ_pos])
    have h2 : α ≤ 2 * α - Real.sin α := by linarith only [hsin_le]
    have h3 : (1 - σ_max) * γ₀ * ε ≤ (1 - σ k) * γ₀ * merit P (v k) := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hγ₀_pos)
      linarith only [this]
    have h4 : 0 ≤ (1 - σ k) * γ₀ * merit P (v k) :=
      mul_nonneg (mul_nonneg (by linarith only [h1a, h1σ_pos]) (le_of_lt hγ₀_pos))
        (le_trans (le_of_lt hε) hΩk.2.1)
    exact mul_le_mul h3 h2 hα.1 h4
  have hquad_margin : K_hat * α ^ 2 ≤ (1 - σ_max) * γ₀ * ε * α := by
    have := mul_le_mul_of_nonneg_right hα_K hα.1
    have hsq : K_hat * α * α = K_hat * α ^ 2 := by ring
    linarith only [this, hsq]
  rw [hzs_eq]
  have hcomb : γ₀ * (merit P (v k) - 2 * (1 - σ k) * merit P (v k) * α +
        (1 / 2 : ℝ) * L * α ^ 2) ≤
      (γ₀ * merit P (v k)) * (1 - Real.sin α) + σ k * (γ₀ * merit P (v k)) * Real.sin α -
        (2 * C₁ * C₂) * α ^ 2 - (C₂ ^ 2 + C₁ ^ 2) * α ^ 2 := by
    have hid : (γ₀ * merit P (v k)) * (1 - Real.sin α) +
        σ k * (γ₀ * merit P (v k)) * Real.sin α -
        γ₀ * (merit P (v k) - 2 * (1 - σ k) * merit P (v k) * α + (1 / 2 : ℝ) * L * α ^ 2) -
        (2 * C₁ * C₂) * α ^ 2 - (C₂ ^ 2 + C₁ ^ 2) * α ^ 2 =
        (1 - σ k) * γ₀ * merit P (v k) * (2 * α - Real.sin α) - K_hat * α ^ 2 := by
      dsimp only [K_hat]; ring
    linarith only [hid, hlin_gain, hquad_margin]
  linarith only [hterm1, hterm2, hterm3, hterm4, hmerit_ub, hcomb]

/-! ### 6. Combined Uniform Step-Size Lower Bound (Lemma 4.14) -/

/-- Simultaneous four acceptance criteria at iterate `v` with directions `(vdot, vddot)`,
centering parameter `σ`, and angle `α`. -/
def ArcStepAccepted {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (δ₁ ρ σ α : ℝ) : Prop :=
  (∀ i, δ₁ * v.w i ≤ (arcEval v vdot vddot α).w i ∧
    δ₁ * v.s i ≤ (arcEval v vdot vddot α).s i ∧
    δ₁ * v.z i ≤ (arcEval v vdot vddot α).z i) ∧
  (∀ i, δ₁ * v.s i ≤ P.ineqCon i (arcEval v vdot vddot α).x ∧
    0 < P.ineqCon i (arcEval v vdot vddot α).x) ∧
  (merit P (arcEval v vdot vddot α) ≤
    merit P v + ρ * Real.sin α * (-2 * merit P v + 2 * σ * (p : ℝ) * (dualMeasure v) ^ 2) ∧
    merit P (arcEval v vdot vddot α) ≤ merit P v * (1 - 2 * ρ * (1 - σ) * Real.sin α)) ∧
  0 ≤ hatMeasure P v₀ v vdot vddot α

theorem arcStepAccepted_def {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (δ₁ ρ σ α : ℝ) :
    ArcStepAccepted P v₀ v vdot vddot δ₁ ρ σ α =
      ((∀ i, δ₁ * v.w i ≤ (arcEval v vdot vddot α).w i ∧
        δ₁ * v.s i ≤ (arcEval v vdot vddot α).s i ∧
        δ₁ * v.z i ≤ (arcEval v vdot vddot α).z i) ∧
      (∀ i, δ₁ * v.s i ≤ P.ineqCon i (arcEval v vdot vddot α).x ∧
        0 < P.ineqCon i (arcEval v vdot vddot α).x) ∧
      (merit P (arcEval v vdot vddot α) ≤
        merit P v + ρ * Real.sin α * (-2 * merit P v + 2 * σ * (p : ℝ) * (dualMeasure v) ^ 2) ∧
        merit P (arcEval v vdot vddot α) ≤ merit P v * (1 - 2 * ρ * (1 - σ) * Real.sin α)) ∧
      0 ≤ hatMeasure P v₀ v vdot vddot α) := by rfl

@[simp] theorem arcStepAccepted_iff {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (δ₁ ρ σ α : ℝ) :
    ArcStepAccepted P v₀ v vdot vddot δ₁ ρ σ α ↔
      (∀ i, δ₁ * v.w i ≤ (arcEval v vdot vddot α).w i ∧
        δ₁ * v.s i ≤ (arcEval v vdot vddot α).s i ∧
        δ₁ * v.z i ≤ (arcEval v vdot vddot α).z i) ∧
      (∀ i, δ₁ * v.s i ≤ P.ineqCon i (arcEval v vdot vddot α).x ∧
        0 < P.ineqCon i (arcEval v vdot vddot α).x) ∧
      (merit P (arcEval v vdot vddot α) ≤
        merit P v + ρ * Real.sin α * (-2 * merit P v + 2 * σ * (p : ℝ) * (dualMeasure v) ^ 2) ∧
        merit P (arcEval v vdot vddot α) ≤ merit P v * (1 - 2 * ρ * (1 - σ) * Real.sin α)) ∧
      0 ≤ hatMeasure P v₀ v vdot vddot α := by rfl

/-- Uniform positive step-size lower bound `α_* ∈ (0, π / 2]` such that all four step-size
acceptance conditions hold simultaneously on `(0, α_*]` for every iteration `k`. -/
theorem exists_uniform_stepSize {n m p : ℕ} [NeZero p] (alg : AlgoVariant) (P : NLP n m p)
    (v₀ : State n m p) (v vdot vddot : ℕ → State n m p) (σ : ℕ → ℝ)
    {ε δ₁ ρ σ_max M₁ M₂ ζ₀ : ℝ}
    (hv₀ : IsStrictlyPositive v₀) (hφ₀ : 0 < merit P v₀) (hε : 0 < ε)
    (hδ₁ : δ₁ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ_nonneg : ∀ k, 0 ≤ σ k) (hσ_le : ∀ k, σ k ≤ σ_max) (hσ_max : σ_max < 1)
    (hΩ : ∀ k, v k ∈ omegaSet P v₀ ε)
    (hB1 : AssumptionB1 v)
    (hζ₀ : 0 < ζ₀) (hlow : ∀ k i, ζ₀ ≤ (v k).w i ∧ ζ₀ ≤ (v k).s i ∧ ζ₀ ≤ (v k).z i)
    (hs_le_g : ∀ k i, (v k).s i ≤ P.ineqCon i (v k).x)
    (hM₁ : ∀ k idx, |stateToVec (vdot k) idx| ≤ M₁)
    (hM₂ : ∀ k idx, |stateToVec (vddot k) idx| ≤ M₂)
    (h1 : ∀ k, FirstOrderSystem P (v k) (σ k) (vdot k))
    (h2 : ∀ k, SecondOrderSystem alg P (v k) (vdot k) (vddot k))
    (hContG : ∀ i, Continuous (P.ineqCon i))
    (hf : ∀ k, ContDiffAt ℝ 2 P.obj (v k).x)
    (hEq : ∀ k j, ContDiffAt ℝ 2 (P.eqCon j) (v k).x)
    (hIneq : ∀ k i, ContDiffAt ℝ 2 (P.ineqCon i) (v k).x)
    (hB4 : AssumptionB4 P v vdot vddot) :
    ∃ α_star > 0, α_star ≤ Real.pi / 2 ∧
      ∀ k, ∀ α ∈ Set.Ioc (0 : ℝ) α_star,
        ArcStepAccepted P v₀ (v k) (vdot k) (vddot k) δ₁ ρ (σ k) α := by
  obtain ⟨α_tilde, hαt_pos, hαt_pi, htilde⟩ :=
    exists_uniform_tildeAlpha v vdot vddot hδ₁.2 hζ₀ hlow hM₁ hM₂
  obtain ⟨α_bar, hαb_pos, _, hbar⟩ :=
    exists_uniform_barAlpha P v vdot vddot hB1 hM₁ hM₂ hContG hδ₁ hζ₀
      (fun k i ↦ (hlow k i).2.1) hs_le_g
  obtain ⟨L, hL_pos, hL⟩ := hB4
  have hρ_lt1 : ρ < 1 := by linarith only [hρ.2]
  obtain ⟨hαc_pos, _⟩ := armijoStepBound_pos hε hρ_lt1 hσ_max hL_pos
  obtain ⟨α_hat, hαh_pos, _, hhat⟩ :=
    exists_uniform_hatAlpha alg P v₀ v vdot vddot σ hv₀ hφ₀ hε hΩ h1 h2
      hσ_nonneg hσ_le hσ_max hM₁ hM₂ hf hEq hIneq ⟨L, hL_pos, hL⟩
  let α_star : ℝ := min (min α_tilde α_bar) (min (armijoStepBound ε ρ σ_max L) α_hat)
  have hα_pos : 0 < α_star := lt_min (lt_min hαt_pos hαb_pos) (lt_min hαc_pos hαh_pos)
  have hα_pi : α_star ≤ Real.pi / 2 :=
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hαt_pi
  refine ⟨α_star, hα_pos, hα_pi, fun k α hα ↦ ?_⟩
  have hα_t : α ∈ Set.Icc (0 : ℝ) α_tilde :=
    ⟨le_of_lt hα.1, le_trans hα.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  have hα_b : α ∈ Set.Icc (0 : ℝ) α_bar :=
    ⟨le_of_lt hα.1, le_trans hα.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  have hα_c : α ∈ Set.Icc (0 : ℝ) (armijoStepBound ε ρ σ_max L) :=
    ⟨le_of_lt hα.1, le_trans hα.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hα_h : α ∈ Set.Icc (0 : ℝ) α_hat :=
    ⟨le_of_lt hα.1, le_trans hα.2 (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  obtain ⟨φ', hderiv, hlip⟩ := hL k
  have hφ_ge : ε ≤ merit P (v k) := ((mem_omegaSet_iff P v₀ ε (v k)).mp (hΩ k)).2.1
  exact ⟨fun i ↦ htilde k i α hα_t, fun i ↦ hbar k i α hα_b,
    armijo_of_le_armijoStepBound (NeZero.pos p) hε hρ (hσ_nonneg k) (hσ_le k) hσ_max hL_pos
      (hf k) (hEq k) (hIneq k) (h1 k) hφ_ge hderiv hlip hα_c,
    hhat k α hα_h⟩


end Papers.arxiv_2406_00436
