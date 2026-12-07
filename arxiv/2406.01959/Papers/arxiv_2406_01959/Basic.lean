module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ada-STORM: Problem Formulation, Iterates, and Core Variance-Reduction Lemmas

Formalization of Assumptions 1–3, Algorithm 1 (`Ada-STORM`), adaptedness/`L²` regularity, and
Lemmas 1–3 from Wei Jiang, Sifan Yang, Yibo Wang, and Lijun Zhang, *Adaptive Variance Reduction
for Stochastic Optimization under Weaker Assumptions* (`arXiv:2406.01959v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_01959.AdaStormProblem`,
  `Papers.arxiv_2406_01959.AdaStormProblem.hasLipschitzGrad`: stochastic optimization problem
  on a separable complete real inner product space `H` and derived deterministic `L`-smoothness.
* `Papers.arxiv_2406_01959.adaStormB₀`, `Papers.arxiv_2406_01959.adaStormM`,
  `Papers.arxiv_2406_01959.adaStormBeta`, `Papers.arxiv_2406_01959.adaStormX`,
  `Papers.arxiv_2406_01959.adaStormV`, `Papers.arxiv_2406_01959.adaStormEta`:
  Algorithm 1 hyperparameters and iterate sequence.
* `Papers.arxiv_2406_01959.adaStormFiltration`,
  `Papers.arxiv_2406_01959.adaStorm_measurable_L2`,
  `Papers.arxiv_2406_01959.adaStorm_eta_integrable`,
  `Papers.arxiv_2406_01959.adaStorm_eta_pow_norm_v_sq_integrable`: filtration, adaptedness,
  and `L²` integrability.
* `Papers.arxiv_2406_01959.adaStorm_lemma1`, `Papers.arxiv_2406_01959.adaStorm_eq144`,
  `Papers.arxiv_2406_01959.adaStorm_lemma2`, `Papers.arxiv_2406_01959.adaStorm_lemma3`:
  cumulative fractional-power sum bounds, weighted STORM error telescoping, smooth descent, and
  unweighted error sum bounds.

## Source correspondence

From `neurips_2024.tex`:
* Section 3.1 (`\label{ass1}`–`\label{ass3}`): `AdaStormProblem`,
  `AdaStormProblem.hasLipschitzGrad`.
* Section 3.2 (Algorithm `\label{alg:storm}`, equation `\label{main:eq}`): `adaStormB₀`,
  `adaStormM`, `adaStormBeta`, `adaStormX`, `adaStormV`, `adaStormEta`.
* Appendix A, Lemma `\label{lem1}`: `adaStorm_lemma1`.
* Appendix A, Lemma `\label{lem2}` and equation `\label{144}`: `adaStorm_eq144`,
  `adaStorm_lemma2`.
* Appendix A, Lemma `\label{lem3}`: `adaStorm_lemma3`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 1. Problem formulation and Assumptions 1–3 -/

section ProblemFormulation

/-- Stochastic non-convex optimization problem `(f, gradf, gradEst)` on a separable complete
real inner product space `H` with oracle noise distribution `(Ξ, μ)`, bundling average
smoothness, bounded variance, global lower boundedness, and Carathéodory `L²` regularity. -/
structure AdaStormProblem (H Ξ : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] where
  /-- Objective function `f : H → ℝ`. -/
  f : H → ℝ
  /-- Exact gradient field `∇f : H → H`. -/
  gradf : H → H
  /-- Stochastic gradient estimator `(x, ξ) ↦ ∇f(x; ξ)`. -/
  gradEst : H → Ξ → H
  /-- Initial iterate `x₁` (0-indexed `x₀`). -/
  x₀ : H
  /-- Average smoothness constant `L ≥ 0` (`Ass1`). -/
  L : ℝ
  /-- Gradient variance upper bound `σ ≥ 0` (`Ass2`). -/
  σ : ℝ
  /-- Lower bound `f_* ≤ inf_x f(x)` (`Ass3`). -/
  fStar : ℝ
  /-- Initial suboptimality bound `Δf ≥ f(x₀) - f_*` (`Ass3`). -/
  Δf : ℝ
  hL_nonneg : 0 ≤ L
  hσ_nonneg : 0 ≤ σ
  hFDeriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x
  hEst_cont : ∀ z : Ξ, Continuous (fun x ↦ gradEst x z)
  hEst_meas : ∀ x : H, StronglyMeasurable (gradEst x)
  hEst_L2 : ∀ x : H, MemLp (gradEst x) 2 μ
  hUnbiased : ∀ x : H, ∫ z, gradEst x z ∂μ = gradf x
  hSmooth : ∀ x y : H, ∫ z, ‖gradEst x z - gradEst y z‖ ^ 2 ∂μ ≤ L ^ 2 * ‖x - y‖ ^ 2
  hVar : ∀ x : H, ∫ z, ‖gradEst x z - gradf x‖ ^ 2 ∂μ ≤ σ ^ 2
  hf_lower : ∀ y : H, fStar ≤ f y
  hInit_gap : f x₀ - fStar ≤ Δf

variable {H Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {mΞ : MeasurableSpace Ξ} {μ : Measure Ξ} [IsProbabilityMeasure μ]

/-- Nonnegativity of the initial suboptimality bound `Δf` from the global lower bound. -/
theorem AdaStormProblem.Δf_nonneg (prob : AdaStormProblem H Ξ μ) : 0 ≤ prob.Δf :=
  le_trans (sub_nonneg.2 (prob.hf_lower prob.x₀)) prob.hInit_gap

/-- Average smoothness and unbiasedness imply deterministic `L`-smoothness
(`TauCeti.HasLipschitzGrad prob.L prob.f prob.gradf`). -/
theorem AdaStormProblem.hasLipschitzGrad (prob : AdaStormProblem H Ξ μ) :
    TauCeti.HasLipschitzGrad prob.L prob.f prob.gradf := by
  refine ⟨prob.hL_nonneg, prob.hFDeriv, fun x y ↦ ?_⟩
  have hdiff_eq :
      prob.gradf x - prob.gradf y = ∫ z, (prob.gradEst x z - prob.gradEst y z) ∂μ := by
    rw [← prob.hUnbiased x, ← prob.hUnbiased y,
      integral_sub ((prob.hEst_L2 x).integrable one_le_two)
        ((prob.hEst_L2 y).integrable one_le_two)]
  have hnorm_le :
      ‖prob.gradf x - prob.gradf y‖ ≤ ∫ z, ‖prob.gradEst x z - prob.gradEst y z‖ ∂μ := by
    rw [hdiff_eq]
    exact norm_integral_le_integral_norm _
  have hsq_int : Integrable (fun z ↦ ‖prob.gradEst x z - prob.gradEst y z‖ ^ 2) μ :=
    ((prob.hEst_L2 x).sub (prob.hEst_L2 y)).integrable_norm_pow (by norm_num)
  have hjen := (ProbabilityTheory.integrable_and_integral_sqrt_le_sqrt_integral
    (Eventually.of_forall fun z ↦ sq_nonneg ‖prob.gradEst x z - prob.gradEst y z‖) hsq_int).2
  have hsqrt_eq : (fun z ↦ Real.sqrt (‖prob.gradEst x z - prob.gradEst y z‖ ^ 2)) =
      fun z ↦ ‖prob.gradEst x z - prob.gradEst y z‖ := by
    ext z
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hsqrt_eq] at hjen
  have hsqrt_smooth : Real.sqrt (∫ z, ‖prob.gradEst x z - prob.gradEst y z‖ ^ 2 ∂μ) ≤
      prob.L * ‖x - y‖ := by
    have h1 := Real.sqrt_le_sqrt (prob.hSmooth x y)
    have hsq_rhs : (prob.L * ‖x - y‖) ^ 2 = prob.L ^ 2 * ‖x - y‖ ^ 2 := by ring
    rw [← hsq_rhs, Real.sqrt_sq (mul_nonneg prob.hL_nonneg (norm_nonneg _))] at h1
    exact h1
  exact hnorm_le.trans (hjen.trans hsqrt_smooth)

/-- Continuity of the exact gradient field `prob.gradf`. -/
theorem AdaStormProblem.continuous_gradf (prob : AdaStormProblem H Ξ μ) :
    Continuous prob.gradf :=
  prob.hasLipschitzGrad.continuous_grad

end ProblemFormulation

/-! ### 2. Algorithm 1 (Ada-STORM) hyperparameters and iterates -/

section AlgorithmDef

/-- Initial mini-batch size `B₀ = ⌈T^{1/3}⌉` for horizon `T`. -/
def adaStormB₀ (T : ℕ) : ℕ :=
  Nat.ceil ((T : ℝ) ^ (1 / 3 : ℝ))

private lemma adaStormB₀_def (T : ℕ) : adaStormB₀ T = Nat.ceil ((T : ℝ) ^ (1 / 3 : ℝ)) := rfl

/-- Positivity of `adaStormB₀ T` for `1 ≤ T`. -/
theorem adaStormB₀_pos {T : ℕ} (hT : 1 ≤ T) : 0 < adaStormB₀ T := by
  rw [adaStormB₀_def, Nat.ceil_pos]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hT) _

private lemma rpow_one_third_le_adaStormB₀ (T : ℕ) : (T : ℝ) ^ (1 / 3 : ℝ) ≤ (adaStormB₀ T : ℝ) :=
  Nat.le_ceil _

/-- Step-size clipping threshold `M = T^{1/3}`. -/
def adaStormM (T : ℕ) : ℝ :=
  (T : ℝ) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `adaStormM`. -/
theorem adaStormM_def (T : ℕ) : adaStormM T = (T : ℝ) ^ (1 / 3 : ℝ) := rfl

/-- Lower bound `1 ≤ adaStormM T` for `1 ≤ T`. -/
theorem one_le_adaStormM {T : ℕ} (hT : 1 ≤ T) : 1 ≤ adaStormM T := by
  rw [adaStormM_def]
  exact Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)

/-- Strict positivity of `adaStormM T` for `1 ≤ T`. -/
theorem adaStormM_pos {T : ℕ} (hT : 1 ≤ T) : 0 < adaStormM T :=
  lt_of_lt_of_le zero_lt_one (one_le_adaStormM hT)

/-- Momentum parameter `β = T^{-2/3}`. -/
def adaStormBeta (T : ℕ) : ℝ :=
  (T : ℝ) ^ (-2 / 3 : ℝ)

/-- Definitional unfolding of `adaStormBeta`. -/
theorem adaStormBeta_def (T : ℕ) : adaStormBeta T = (T : ℝ) ^ (-2 / 3 : ℝ) := rfl

/-- Strict positivity of `adaStormBeta T` for `1 ≤ T`. -/
theorem adaStormBeta_pos {T : ℕ} (hT : 1 ≤ T) : 0 < adaStormBeta T := by
  rw [adaStormBeta_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hT) _

/-- Upper bound `adaStormBeta T ≤ 1` for `1 ≤ T`. -/
theorem adaStormBeta_le_one {T : ℕ} (hT : 1 ≤ T) : adaStormBeta T ≤ 1 := by
  rw [adaStormBeta_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hT) (by norm_num)

/-- Identity `(adaStormBeta T)⁻¹ = (adaStormM T) ^ 2` for `1 ≤ T`. -/
theorem adaStormBeta_inv_eq_M_sq {T : ℕ} (hT : 1 ≤ T) :
    (adaStormBeta T)⁻¹ = (adaStormM T) ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  rw [adaStormBeta_def, adaStormM_def, ← Real.rpow_neg hT_pos.le,
    ← Real.rpow_natCast ((T : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]
  congr 1
  norm_num

/-- Key variance-budget bound `(adaStormBeta T)⁻¹ * (adaStormM T)⁻¹ / adaStormB₀ T ≤ 1` for
`1 ≤ T`. -/
theorem adaStormBeta_inv_mul_M_inv_div_B₀_le_one {T : ℕ} (hT : 1 ≤ T) :
    (adaStormBeta T)⁻¹ * (adaStormM T)⁻¹ / (adaStormB₀ T : ℝ) ≤ 1 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hB₀_pos : (0 : ℝ) < adaStormB₀ T := Nat.cast_pos.2 (adaStormB₀_pos hT)
  have hprod : (adaStormBeta T)⁻¹ * (adaStormM T)⁻¹ = (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [adaStormBeta_def, adaStormM_def, ← Real.rpow_neg hT_pos.le,
      ← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos]
    congr 1
    norm_num
  rw [hprod, div_le_one hB₀_pos]
  exact rpow_one_third_le_adaStormB₀ T

section Iterates

variable {H Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Recursive state tuple `(x_t, v_{0..t})` supporting structural recursion on `t : ℕ` for
`adaStormX` and `adaStormV`. -/
def adaStormState (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → H × (ℕ → H)
  | 0, ω =>
    let v₀ := ((adaStormB₀ T : ℝ)⁻¹ • ∑ i : Fin (adaStormB₀ T), gradEst x₀ (ξ₀ i ω))
    (x₀, fun _ ↦ v₀)
  | k + 1, ω =>
    let st := adaStormState x₀ gradEst T α ξ₀ ξ k ω
    let xk := st.1
    let vh := st.2
    let vk := vh k
    let ηk := Optimization.adaptiveClippedStep (adaStormM T) α (fun i ↦ ‖vh i‖ ^ 2) k
    let xk1 := xk - ηk • vk
    let β := adaStormBeta T
    let v_next := (1 - β) • vk + β • gradEst xk1 (ξ k ω) +
      (1 - β) • (gradEst xk1 (ξ k ω) - gradEst xk (ξ k ω))
    (xk1, fun i ↦ if i ≤ k then vh i else v_next)

/-- Ada-STORM iterate sequence `x_t`. -/
def adaStormX (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : H :=
  (adaStormState x₀ gradEst T α ξ₀ ξ t ω).1

/-- Ada-STORM variance-reduced gradient estimator sequence `v_t`. -/
def adaStormV (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : H :=
  (adaStormState x₀ gradEst T α ξ₀ ξ t ω).2 t

/-- Ada-STORM adaptive clipped learning rate sequence `η_t`. -/
def adaStormEta (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  Optimization.adaptiveClippedStep (adaStormM T) α
    (fun i ↦ ‖adaStormV x₀ gradEst T α ξ₀ ξ i ω‖ ^ 2) t

private lemma adaStormState_snd_eq_adaStormV (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    ∀ t i : ℕ, i ≤ t →
      (adaStormState x₀ gradEst T α ξ₀ ξ t ω).2 i = adaStormV x₀ gradEst T α ξ₀ ξ i ω := by
  intro t; induction t with
  | zero => intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; rfl
  | succ k ih =>
    intro i hi; rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hk : i ≤ k := Nat.lt_succ_iff.1 hlt
      simp only [adaStormState, hk, ↓reduceIte]; exact ih i hk

private lemma adaStormState_eta_eq (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    Optimization.adaptiveClippedStep (adaStormM T) α
        (fun i ↦ ‖(adaStormState x₀ gradEst T α ξ₀ ξ k ω).2 i‖ ^ 2) k =
      adaStormEta x₀ gradEst T α ξ₀ ξ k ω := by
  rw [adaStormEta, Optimization.adaptiveClippedStep_def, Optimization.adaptiveClippedStep_def]
  have hsum : ∑ i ∈ Finset.range (k + 1), ‖(adaStormState x₀ gradEst T α ξ₀ ξ k ω).2 i‖ ^ 2 =
      ∑ i ∈ Finset.range (k + 1), ‖adaStormV x₀ gradEst T α ξ₀ ξ i ω‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [adaStormState_snd_eq_adaStormV x₀ gradEst T α ξ₀ ξ ω k i
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [hsum]

/-- Definitional unfolding of `adaStormEta`. -/
theorem adaStormEta_def (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    adaStormEta x₀ gradEst T α ξ₀ ξ t ω =
      Optimization.adaptiveClippedStep (adaStormM T) α
        (fun i ↦ ‖adaStormV x₀ gradEst T α ξ₀ ξ i ω‖ ^ 2) t := rfl

/-- Initial Ada-STORM iterate `x_0 = x₀`. -/
@[simp, grind =]
theorem adaStormX_zero (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    adaStormX x₀ gradEst T α ξ₀ ξ 0 ω = x₀ := rfl

/-- One-step Ada-STORM iterate update `x_{t+1} = x_t - η_t • v_t`. -/
theorem adaStormX_succ (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    adaStormX x₀ gradEst T α ξ₀ ξ (t + 1) ω =
      adaStormX x₀ gradEst T α ξ₀ ξ t ω -
        adaStormEta x₀ gradEst T α ξ₀ ξ t ω • adaStormV x₀ gradEst T α ξ₀ ξ t ω := by
  change (adaStormState x₀ gradEst T α ξ₀ ξ (t + 1) ω).1 = _
  dsimp only [adaStormState]; rw [adaStormState_eta_eq]; rfl

/-- Definitional recurrence of `adaStormX`. -/
theorem adaStormX_def (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    adaStormX x₀ gradEst T α ξ₀ ξ t ω =
      match t with
      | 0 => x₀
      | k + 1 => adaStormX x₀ gradEst T α ξ₀ ξ k ω -
          adaStormEta x₀ gradEst T α ξ₀ ξ k ω • adaStormV x₀ gradEst T α ξ₀ ξ k ω := by
  cases t with | zero => rfl | succ k => exact adaStormX_succ _ _ _ _ _ _ k _

/-- Initial Ada-STORM mini-batch gradient estimator `v_0`. -/
@[simp, grind =]
theorem adaStormV_zero (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    adaStormV x₀ gradEst T α ξ₀ ξ 0 ω =
      (adaStormB₀ T : ℝ)⁻¹ • ∑ i : Fin (adaStormB₀ T), gradEst x₀ (ξ₀ i ω) := rfl

/-- One-step Ada-STORM estimator update `v_{t+1}`. -/
theorem adaStormV_succ (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    adaStormV x₀ gradEst T α ξ₀ ξ (t + 1) ω =
      (1 - adaStormBeta T) • adaStormV x₀ gradEst T α ξ₀ ξ t ω +
        adaStormBeta T • gradEst (adaStormX x₀ gradEst T α ξ₀ ξ (t + 1) ω) (ξ t ω) +
        (1 - adaStormBeta T) •
          (gradEst (adaStormX x₀ gradEst T α ξ₀ ξ (t + 1) ω) (ξ t ω) -
            gradEst (adaStormX x₀ gradEst T α ξ₀ ξ t ω) (ξ t ω)) := by
  change (adaStormState x₀ gradEst T α ξ₀ ξ (t + 1) ω).2 (t + 1) = _
  dsimp only [adaStormState]; simp only [Nat.not_succ_le_self, ↓reduceIte]
  rw [adaStormX_succ, adaStormState_eta_eq]; rfl

/-- Definitional recurrence of `adaStormV`. -/
theorem adaStormV_def (x₀ : H) (gradEst : H → Ξ → H) (T : ℕ) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    adaStormV x₀ gradEst T α ξ₀ ξ t ω =
      match t with
      | 0 => (adaStormB₀ T : ℝ)⁻¹ • ∑ i : Fin (adaStormB₀ T), gradEst x₀ (ξ₀ i ω)
      | k + 1 =>
          let β := adaStormBeta T
          let xk := adaStormX x₀ gradEst T α ξ₀ ξ k ω
          let xk1 := adaStormX x₀ gradEst T α ξ₀ ξ (k + 1) ω
          (1 - β) • adaStormV x₀ gradEst T α ξ₀ ξ k ω +
            β • gradEst xk1 (ξ k ω) +
            (1 - β) • (gradEst xk1 (ξ k ω) - gradEst xk (ξ k ω)) := by
  cases t with | zero => rfl | succ k => exact adaStormV_succ _ _ _ _ _ _ k _

/-- Nonnegativity of `adaStormEta` for `1 ≤ T`. -/
theorem adaStormEta_nonneg {T : ℕ} (hT : 1 ≤ T) (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    0 ≤ adaStormEta x₀ gradEst T α ξ₀ ξ t ω :=
  Optimization.adaptiveClippedStep_nonneg (adaStormM_pos hT).le α (fun _ ↦ sq_nonneg _) t

/-- Uniform upper envelope `η_t ≤ M⁻¹` for `adaStormEta` when `1 ≤ T` and `0 ≤ α`. -/
theorem adaStormEta_le_inv {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α) (x₀ : H)
    (gradEst : H → Ξ → H) (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    adaStormEta x₀ gradEst T α ξ₀ ξ t ω ≤ (adaStormM T)⁻¹ :=
  Optimization.adaptiveClippedStep_le_inv (adaStormM_pos hT) hα _ t

/-- Pathwise antitonicity of `adaStormEta` in time `t` for `1 ≤ T` and `0 ≤ α`. -/
theorem adaStormEta_antitone {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α) (x₀ : H)
    (gradEst : H → Ξ → H) (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    Antitone (fun t ↦ adaStormEta x₀ gradEst T α ξ₀ ξ t ω) := fun _ _ ht ↦
  Optimization.adaptiveClippedStep_antitone (adaStormM_pos hT) hα (fun _ ↦ sq_nonneg _) ht

end Iterates

end AlgorithmDef

/-! ### 3. Filtration, adaptedness, independence, and L² integrability -/

section StochasticAnalysis

variable {H Ξ : Type*} {mΞ : MeasurableSpace Ξ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Canonical filtration generated by the initial mini-batch `ξ₀` and step oracle draws
`ξ₀..ξ_{t-1}`. -/
noncomputable def adaStormFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℕ}
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ)
    (hξ₀ : ∀ i, Measurable (ξ₀ i)) (hξ : ∀ t, Measurable (ξ t)) : Filtration ℕ mΩ where
  seq t := (⨆ i : Fin (adaStormB₀ T), mΞ.comap (ξ₀ i)) ⊔ (⨆ s ∈ Set.Iio t, mΞ.comap (ξ s))
  mono' _ _ hij := sup_le_sup_left (iSup_le_iSup_of_subset fun _ h ↦ lt_of_lt_of_le h hij) _
  le' _ := sup_le (iSup_le fun i ↦ (hξ₀ i).comap_le) (iSup₂_le fun s _ ↦ (hξ s).comap_le)

private lemma adaStorm_indep_xi {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ}
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ)
    (hξ₀ : ∀ i, Measurable (ξ₀ i)) (hξ : ∀ t, Measurable (ξ t))
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) (t : ℕ) :
    Indep (mΞ.comap (ξ t)) (adaStormFiltration ξ₀ ξ hξ₀ hξ t) P := by
  let mFam : Fin (adaStormB₀ T) ⊕ ℕ → MeasurableSpace Ω :=
    Sum.elim (fun i ↦ mΞ.comap (ξ₀ i)) (fun s ↦ mΞ.comap (ξ s))
  have hmFam_le : ∀ k, mFam k ≤ mΩ := fun k ↦ by
    cases k with | inl i => exact (hξ₀ i).comap_le | inr s => exact (hξ s).comap_le
  have hmFam_ind : iIndep mFam P := (iIndep_iff _ P).2 fun s f hf ↦
    ((iIndep_iff _ P).1 hIndep.iIndep) s fun k hk ↦ by
      cases k with | inl i => exact hf (Sum.inl i) hk | inr u => exact hf (Sum.inr u) hk
  let S : Set (Fin (adaStormB₀ T) ⊕ ℕ) := {Sum.inr t}
  let U : Set (Fin (adaStormB₀ T) ⊕ ℕ) := Set.range Sum.inl ∪ Sum.inr '' Set.Iio t
  have hdisj : Disjoint S U := by
    rw [Set.disjoint_singleton_left]
    rintro (⟨_, hi⟩ | ⟨_, hs, hst⟩)
    · exact Sum.inl_ne_inr hi
    · cases hst; exact lt_irrefl t hs
  have hind := ProbabilityTheory.indep_iSup_of_disjoint hmFam_le hmFam_ind hdisj
  have hS_eq : (⨆ k ∈ S, mFam k) = mΞ.comap (ξ t) := by simp [S, mFam]
  have hU_eq : (⨆ k ∈ U, mFam k) = adaStormFiltration ξ₀ ξ hξ₀ hξ t := by
    apply le_antisymm
    · refine iSup₂_le fun k hk ↦ ?_
      rcases hk with ⟨i, rfl⟩ | ⟨s, hs, rfl⟩
      · exact le_sup_of_le_left (le_iSup (fun i ↦ mΞ.comap (ξ₀ i)) i)
      · exact le_sup_of_le_right
          (le_iSup₂ (f := fun s (_ : s ∈ Set.Iio t) ↦ mΞ.comap (ξ s)) s hs)
    · refine sup_le (iSup_le fun i ↦ ?_) (iSup₂_le fun s hs ↦ ?_)
      · exact le_iSup₂ (f := fun k (_ : k ∈ U) ↦ mFam k) (Sum.inl i) (Or.inl ⟨i, rfl⟩)
      · exact le_iSup₂ (f := fun k (_ : k ∈ U) ↦ mFam k) (Sum.inr s) (Or.inr ⟨s, hs, rfl⟩)
  rwa [hS_eq, hU_eq] at hind

/-- `L²` integrability of `prob.gradf ∘ X` for any `L²` random variable `X`. -/
theorem memLp_gradf_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (prob : AdaStormProblem H Ξ μ) {X : Ω → H} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ prob.gradf (X ω)) 2 P := by
  have hLip := prob.hasLipschitzGrad
  have hbd : MemLp (fun ω ↦ ‖prob.gradf 0‖ + prob.L * ‖X ω‖) 2 P :=
    (memLp_const ‖prob.gradf 0‖).add (hX.norm.const_mul prob.L)
  refine hbd.mono' (hLip.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 := hLip.lipschitz (X ω) 0; rw [sub_zero] at h1
  linarith [norm_le_insert' (prob.gradf (X ω)) (prob.gradf 0)]

private lemma memLp_gradEst_comp {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (prob : AdaStormProblem H Ξ μ) (hm : m ≤ mΩ) {X : Ω → H}
    {Z : Ω → Ξ} (hX_meas : Measurable[m] X) (hX_L2 : MemLp X 2 P) (hZ_meas : Measurable Z)
    (hZ_map : P.map Z = μ) (hind : Indep (mΞ.comap Z) m P) :
    MemLp (fun ω ↦ prob.gradEst (X ω) (Z ω)) 2 P := by
  let M_bd : H → ℝ := fun a ↦
    2 * prob.σ ^ 2 + 4 * ‖prob.gradf 0‖ ^ 2 + 4 * prob.L ^ 2 * ‖a‖ ^ 2
  have hφ := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    prob.hEst_cont prob.hEst_meas
  have hφ_int : ∀ a : H, Integrable (fun z ↦ ‖prob.gradEst a z‖ ^ 2) (P.map Z) := fun a ↦ by
    rw [hZ_map]; exact (prob.hEst_L2 a).integrable_norm_pow (by norm_num)
  have hφ_bd : ∀ a : H, ∫ z, ‖prob.gradEst a z‖ ^ 2 ∂(P.map Z) ≤ M_bd a := fun a ↦ by
    rw [hZ_map]
    have hpt : ∀ z, ‖prob.gradEst a z‖ ^ 2 ≤
        2 * ‖prob.gradEst a z - prob.gradf a‖ ^ 2 + 2 * ‖prob.gradf a‖ ^ 2 := fun z ↦ by
      have htri : ‖prob.gradEst a z‖ ≤ ‖prob.gradEst a z - prob.gradf a‖ + ‖prob.gradf a‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (prob.gradEst a z - prob.gradf a) (prob.gradf a)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖prob.gradEst a z - prob.gradf a‖ - ‖prob.gradf a‖)]
    have hv_int : Integrable (fun z ↦ ‖prob.gradEst a z - prob.gradf a‖ ^ 2) μ :=
      ((prob.hEst_L2 a).sub (memLp_const (prob.gradf a))).integrable_norm_pow (by norm_num)
    have hrhs : Integrable (fun z ↦
        2 * ‖prob.gradEst a z - prob.gradf a‖ ^ 2 + 2 * ‖prob.gradf a‖ ^ 2) μ :=
      (hv_int.const_mul 2).add (integrable_const _)
    have hint_le := integral_mono ((prob.hEst_L2 a).integrable_norm_pow (by norm_num)) hrhs hpt
    rw [integral_add (hv_int.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint_le
    have h1 := prob.hasLipschitzGrad.lipschitz a 0; rw [sub_zero] at h1
    have h2 : ‖prob.gradf a‖ ≤ ‖prob.gradf 0‖ + prob.L * ‖a‖ :=
      (norm_le_insert' (prob.gradf a) (prob.gradf 0)).trans (by linarith)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖prob.gradf 0‖ - prob.L * ‖a‖), prob.hVar a]
  exact memLp_two_comp_prodMk_of_indep hm hX_meas hZ_meas hind hφ hφ_int hφ_bd
    (fun a ↦ by dsimp only [M_bd]; positivity)
    ((integrable_const (2 * prob.σ ^ 2 + 4 * ‖prob.gradf 0‖ ^ 2)).add
      ((hX_L2.integrable_norm_pow (by norm_num)).const_mul (4 * prob.L ^ 2)))

private lemma integrable_mul_norm_sq_of_bound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] {w : Ω → ℝ} {u : Ω → E} {C : ℝ}
    (hw_meas : AEStronglyMeasurable w P) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_bd : ∀ ω, w ω ≤ C)
    (hu : MemLp u 2 P) : Integrable (fun ω ↦ w ω * ‖u ω‖ ^ 2) P := by
  refine ((hu.integrable_norm_pow (by norm_num)).const_mul C).mono'
    (hw_meas.mul (hu.aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hw_nn ω) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hw_bd ω) (sq_nonneg _)

private lemma integral_le_add₃_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {g a b c : Ω → ℝ} (hg : Integrable g P) (ha : Integrable a P) (hb : Integrable b P)
    (hc : Integrable c P) (hle : g ≤ᵐ[P] fun ω ↦ a ω + b ω + c ω) :
    ∫ ω, g ω ∂P ≤ ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by
  have hab : Integrable (fun ω ↦ a ω + b ω) P := ha.add hb
  calc ∫ ω, g ω ∂P ≤ ∫ ω, (a ω + b ω + c ω) ∂P := integral_mono_ae hg (hab.add hc) hle
    _ = ∫ ω, (a ω + b ω) ∂P + ∫ ω, c ω ∂P := integral_add hab hc
    _ = ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by rw [integral_add ha hb]

/-- Adaptedness and `L²` integrability of `adaStormV`, `adaStormX`, and `adaStormEta` with
respect to `adaStormFiltration`. -/
theorem adaStorm_measurable_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα : 0 ≤ α) {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) :
    ∀ t : ℕ, ∀ k ≤ t,
      Measurable[adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas k]
        (adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ k) ∧
      Measurable[adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas k]
        (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ k) ∧
      Measurable[adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas k]
        (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ (k + 1)) ∧
      Measurable[adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas k]
        (adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ k) ∧
      MemLp (adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ k) 2 P ∧
      MemLp (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ k) 2 P ∧
      MemLp (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ (k + 1)) 2 P := by
  let ℱ := adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas
  let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
  let x := adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ
  let η := adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ
  have hη_meas_of : ∀ k, (∀ j ≤ k, Measurable[ℱ j] (v j)) → Measurable[ℱ k] (η k) := by
    intro k hvj
    let : MeasurableSpace Ω := ℱ k
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (k + 1), ‖v i ω‖ ^ 2
    have hS : Measurable[ℱ k] S := Finset.measurable_sum _ fun i hi ↦
      ((hvj i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono
        (ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) le_rfl).norm.pow_const 2
    rw [show η k = fun ω ↦ if S ω ≤ adaStormM T then (adaStormM T)⁻¹
        else adaStormM T ^ (-(1 - α)) * (S ω) ^ (-α) from funext fun ω ↦ by
      dsimp only [η]; rw [adaStormEta_def, Optimization.adaptiveClippedStep_def]]
    exact Measurable.ite (measurableSet_le hS measurable_const) measurable_const
      (measurable_const.mul (hS.pow_const (-α)))
  have hη_L2_smul : ∀ k, Measurable[ℱ k] (η k) → MemLp (v k) 2 P →
      MemLp (fun ω ↦ η k ω • v k ω) 2 P := fun k hηk hvk ↦ by
    refine (hvk.norm.const_mul (adaStormM T)⁻¹).mono'
      ((hηk.mono (ℱ.le k) le_rfl).stronglyMeasurable.aestronglyMeasurable.smul
        hvk.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (adaStormEta_nonneg hT prob.x₀ prob.gradEst α ξ₀ ξ k ω)]
    exact mul_le_mul_of_nonneg_right (adaStormEta_le_inv hT hα prob.x₀ prob.gradEst ξ₀ ξ k ω)
      (norm_nonneg _)
  intro t; induction t with
  | zero =>
    intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk
    have hv0_eq : v 0 = fun ω ↦ (adaStormB₀ T : ℝ)⁻¹ •
        ∑ i : Fin (adaStormB₀ T), prob.gradEst prob.x₀ (ξ₀ i ω) :=
      funext fun ω ↦ adaStormV_zero _ _ _ _ _ _ _
    have hx0_eq : x 0 = fun _ ↦ prob.x₀ := funext fun ω ↦ adaStormX_zero _ _ _ _ _ _ _
    have hv0_meas : Measurable[ℱ 0] (v 0) := by
      let : MeasurableSpace Ω := ℱ 0; rw [hv0_eq]
      exact measurable_const.smul (Finset.measurable_sum Finset.univ fun i _ ↦
        (prob.hEst_meas prob.x₀).measurable.comp (Measurable.of_comap_le
          (le_sup_of_le_left (le_iSup (fun j ↦ mΞ.comap (ξ₀ j)) i))))
    have hx0_meas : Measurable[ℱ 0] (x 0) := by rw [hx0_eq]; exact measurable_const
    have hv0_L2 : MemLp (v 0) 2 P := by
      rw [hv0_eq]; refine MemLp.const_smul (memLp_finsetSum _ fun i _ ↦ ?_) _
      have hL2 : MemLp (prob.gradEst prob.x₀) 2 (P.map (ξ₀ i)) := by
        rw [hξ₀_map i]; exact prob.hEst_L2 prob.x₀
      exact (memLp_map_measure_iff hL2.aestronglyMeasurable (hξ₀_meas i).aemeasurable).1 hL2
    have hx0_L2 : MemLp (x 0) 2 P := by rw [hx0_eq]; exact memLp_const _
    have hη0_meas : Measurable[ℱ 0] (η 0) :=
      hη_meas_of 0 fun j hj ↦ (Nat.eq_zero_of_le_zero hj) ▸ hv0_meas
    have hx1_eq : x 1 = fun ω ↦ x 0 ω - η 0 ω • v 0 ω :=
      funext fun ω ↦ adaStormX_succ _ _ _ _ _ _ 0 ω
    have hx1_meas : Measurable[ℱ 0] (x 1) := by
      let : MeasurableSpace Ω := ℱ 0; rw [hx1_eq]; exact hx0_meas.sub (hη0_meas.smul hv0_meas)
    have hx1_L2 : MemLp (x 1) 2 P := hx1_eq ▸ hx0_L2.sub (hη_L2_smul 0 hη0_meas hv0_L2)
    exact ⟨hv0_meas, hx0_meas, hx1_meas, hη0_meas, hv0_L2, hx0_L2, hx1_L2⟩
  | succ m ih =>
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hlt
    · obtain ⟨hvm_meas, hxm_meas, hxm1_meas_m, _, hvm_L2, hxm_L2, hxm1_L2⟩ := ih m le_rfl
      have hxm1_meas : Measurable[ℱ (m + 1)] (x (m + 1)) :=
        hxm1_meas_m.mono (ℱ.mono (Nat.le_succ m)) le_rfl
      have hvm_meas' : Measurable[ℱ (m + 1)] (v m) :=
        hvm_meas.mono (ℱ.mono (Nat.le_succ m)) le_rfl
      have hxm_meas' : Measurable[ℱ (m + 1)] (x m) :=
        hxm_meas.mono (ℱ.mono (Nat.le_succ m)) le_rfl
      have hξm_meas : Measurable[ℱ (m + 1)] (ξ m) := Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂ (f := fun s (_ : s ∈ Set.Iio (m + 1)) ↦ mΞ.comap (ξ s)) m
          (Nat.lt_succ_self m)))
      have hEst_joint : Measurable (Function.uncurry prob.gradEst) :=
        (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          prob.hEst_cont prob.hEst_meas).measurable
      have hg1_meas : Measurable[ℱ (m + 1)] (fun ω ↦ prob.gradEst (x (m + 1) ω) (ξ m ω)) := by
        let : MeasurableSpace Ω := ℱ (m + 1); exact hEst_joint.comp (hxm1_meas.prodMk hξm_meas)
      have hg0_meas : Measurable[ℱ (m + 1)] (fun ω ↦ prob.gradEst (x m ω) (ξ m ω)) := by
        let : MeasurableSpace Ω := ℱ (m + 1); exact hEst_joint.comp (hxm_meas'.prodMk hξm_meas)
      have hveq : v (m + 1) = fun ω ↦ (1 - adaStormBeta T) • v m ω +
          adaStormBeta T • prob.gradEst (x (m + 1) ω) (ξ m ω) +
          (1 - adaStormBeta T) • (prob.gradEst (x (m + 1) ω) (ξ m ω) -
            prob.gradEst (x m ω) (ξ m ω)) := funext fun ω ↦ adaStormV_succ _ _ _ _ _ _ m ω
      have hvm1_meas : Measurable[ℱ (m + 1)] (v (m + 1)) := by
        let : MeasurableSpace Ω := ℱ (m + 1); rw [hveq]
        exact ((hvm_meas'.const_smul _).add (hg1_meas.const_smul _)).add
          ((hg1_meas.sub hg0_meas).const_smul _)
      have hind_m := adaStorm_indep_xi ξ₀ ξ hξ₀_meas hξ_meas hIndep m
      have hg1_L2 := memLp_gradEst_comp prob (ℱ.le m) hxm1_meas_m hxm1_L2
        (hξ_meas m) (hξ_map m) hind_m
      have hg0_L2 := memLp_gradEst_comp prob (ℱ.le m) hxm_meas hxm_L2
        (hξ_meas m) (hξ_map m) hind_m
      have hvm1_L2 : MemLp (v (m + 1)) 2 P := by
        rw [hveq]
        exact ((hvm_L2.const_smul _).add (hg1_L2.const_smul _)).add
          ((hg1_L2.sub hg0_L2).const_smul _)
      have hηm1_meas : Measurable[ℱ (m + 1)] (η (m + 1)) := hη_meas_of (m + 1) fun j hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hjlt
        · exact hvm1_meas
        · exact (ih j (Nat.lt_succ_iff.1 hjlt)).1
      have hxeq : x (m + 2) = fun ω ↦ x (m + 1) ω - η (m + 1) ω • v (m + 1) ω :=
        funext fun ω ↦ adaStormX_succ _ _ _ _ _ _ (m + 1) ω
      have hxm2_meas : Measurable[ℱ (m + 1)] (x (m + 2)) := by
        let : MeasurableSpace Ω := ℱ (m + 1)
        rw [hxeq]; exact hxm1_meas.sub (hηm1_meas.smul hvm1_meas)
      have hxm2_L2 : MemLp (x (m + 2)) 2 P :=
        hxeq ▸ hxm1_L2.sub (hη_L2_smul (m + 1) hηm1_meas hvm1_L2)
      exact ⟨hvm1_meas, hxm1_meas, hxm2_meas, hηm1_meas, hvm1_L2, hxm1_L2, hxm2_L2⟩
    · exact ih k (Nat.lt_succ_iff.1 hlt)

end StochasticAnalysis

/-! ### 4. Lemmas 1, 2, and 3 (McMahan–Streeter sum, weighted/unweighted error bounds) -/

section CoreLemmas

/-- McMahan–Streeter fractional-power cumulative sum-of-ratios two-sided inequality. -/
theorem adaStorm_lemma1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {c : ℕ → ℝ}
    (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    (∑ i ∈ Finset.range n, c i) ^ (1 - α) ≤
        ∑ i ∈ Finset.range n, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ α ∧
      ∑ i ∈ Finset.range n, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ α ≤
        (1 / (1 - α)) * (∑ i ∈ Finset.range n, c i) ^ (1 - α) :=
  Optimization.sum_range_div_rpow_two_sided hα0 hα1 hc n

section CoreHelpers

variable {H Ξ Ω : Type*} {mΞ : MeasurableSpace Ξ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma adaStorm_init_error_sq_le (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T)
    (α : ℝ) {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} (ξ : ℕ → Ω → Ξ)
    (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ)
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) :
    ∫ ω, ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ 0 ω -
        prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ 0 ω)‖ ^ 2 ∂P ≤
      prob.σ ^ 2 / (adaStormB₀ T : ℝ) := by
  let Y : Fin (adaStormB₀ T) → Ω → H := fun i ω ↦ prob.gradEst prob.x₀ (ξ₀ i ω)
  have hY_meas : ∀ i, StronglyMeasurable (Y i) := fun i ↦
    (prob.hEst_meas prob.x₀).comp_measurable (hξ₀_meas i)
  have hIndep₀ : iIndepFun ξ₀ P := by
    simpa [Function.comp_def] using hIndep.precomp (g := Sum.inl) Sum.inl_injective
  have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i ↦ by
    have hL2 : MemLp (prob.gradEst prob.x₀) 2 (P.map (ξ₀ i)) := by
      rw [hξ₀_map i]; exact prob.hEst_L2 prob.x₀
    exact (memLp_map_measure_iff hL2.aestronglyMeasurable (hξ₀_meas i).aemeasurable).1 hL2
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = prob.gradf prob.x₀ := fun i ↦ by
    rw [← integral_map (hξ₀_meas i).aemeasurable (prob.hEst_meas prob.x₀).aestronglyMeasurable,
      hξ₀_map i, prob.hUnbiased prob.x₀]
  have hY_var : ∀ i, ∫ ω, ‖Y i ω - prob.gradf prob.x₀‖ ^ 2 ∂P ≤ prob.σ ^ 2 := fun i ↦ by
    let g : Ξ → ℝ := fun z ↦ ‖prob.gradEst prob.x₀ z - prob.gradf prob.x₀‖ ^ 2
    have hg : StronglyMeasurable g :=
      ((prob.hEst_meas prob.x₀).sub stronglyMeasurable_const).norm.pow 2
    rw [← integral_map (hξ₀_meas i).aemeasurable hg.aestronglyMeasurable (f := g), hξ₀_map i]
    exact prob.hVar prob.x₀
  simpa only [adaStormV_zero, adaStormX_zero] using ProbabilityTheory.integral_norm_avg_sub_sq_le
    (adaStormB₀_pos hT) hY_meas hY_L2 hY_mean (fun _ _ hij ↦ (hIndep₀.indepFun hij).comp
      (prob.hEst_meas prob.x₀).measurable (prob.hEst_meas prob.x₀).measurable) hY_var

private lemma adaStorm_one_step_condExp (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα : 0 ≤ α) {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) (t : ℕ) :
    P[fun ω ↦ ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ (t + 1) ω -
        prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ (t + 1) ω)‖ ^ 2 |
      adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas t] ≤ᵐ[P]
    fun ω ↦ (1 - adaStormBeta T) *
        ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω -
          prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ t ω)‖ ^ 2 +
      2 * (prob.L ^ 2 * ((adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω) ^ 2 *
        ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω‖ ^ 2)) +
      2 * (adaStormBeta T) ^ 2 * prob.σ ^ 2 := by
  let ℱ := adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas
  let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
  let x := adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ
  let η := adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ
  let β := adaStormBeta T
  let e : ℕ → Ω → H := fun k ω ↦ v k ω - prob.gradf (x k ω)
  obtain ⟨hvt_meas, hxt_meas, hxt1_meas, _, hvt_L2, hxt_L2, hxt1_L2⟩ :=
    adaStorm_measurable_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep t t le_rfl
  have het_meas : StronglyMeasurable[ℱ t] (e t) := by
    let : MeasurableSpace Ω := ℱ t
    exact (hvt_meas.sub (prob.continuous_gradf.measurable.comp hxt_meas)).stronglyMeasurable
  have het_L2 : MemLp (e t) 2 P := hvt_L2.sub (memLp_gradf_of_memLp prob hxt_L2)
  have hind := adaStorm_indep_xi ξ₀ ξ hξ₀_meas hξ_meas hIndep t
  let φ₁ : (H × H) → Ξ → H := fun p z ↦
    (prob.gradEst p.1 z - prob.gradEst p.2 z) - (prob.gradf p.1 - prob.gradf p.2)
  let φ₂ : H → Ξ → H := fun a z ↦ prob.gradEst a z - prob.gradf a
  let X₁ : Ω → H × H := fun ω ↦ (x (t + 1) ω, x t ω)
  let δ₁ : Ω → H := fun ω ↦ φ₁ (X₁ ω) (ξ t ω)
  let δ₂ : Ω → H := fun ω ↦ φ₂ (x t ω) (ξ t ω)
  have hX₁_meas : Measurable[ℱ t] X₁ := hxt1_meas.prodMk hxt_meas
  have hφ₁_cont : ∀ z, Continuous (fun p : H × H ↦ φ₁ p z) := fun z ↦
    (((prob.hEst_cont z).comp continuous_fst).sub ((prob.hEst_cont z).comp continuous_snd)).sub
      ((prob.continuous_gradf.comp continuous_fst).sub (prob.continuous_gradf.comp continuous_snd))
  have hφ₁_meas : ∀ p : H × H, StronglyMeasurable (φ₁ p) := fun p ↦
    ((prob.hEst_meas p.1).sub (prob.hEst_meas p.2)).sub stronglyMeasurable_const
  have hφ₁_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hφ₁_cont hφ₁_meas
  have hφ₂_cont : ∀ z, Continuous (fun a : H ↦ φ₂ a z) := fun z ↦
    (prob.hEst_cont z).sub prob.continuous_gradf
  have hφ₂_meas : ∀ a : H, StronglyMeasurable (φ₂ a) := fun a ↦
    (prob.hEst_meas a).sub stronglyMeasurable_const
  have hφ₂_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hφ₂_cont hφ₂_meas
  have hφ₁_int : ∀ p : H × H, Integrable (fun z ↦ ‖φ₁ p z‖ ^ 2) (P.map (ξ t)) := fun p ↦ by
    rw [hξ_map t]
    exact (((prob.hEst_L2 p.1).sub (prob.hEst_L2 p.2)).sub (memLp_const _)).integrable_norm_pow
      (by norm_num)
  have hφ₁_bd :
      ∀ p : H × H, ∫ z, ‖φ₁ p z‖ ^ 2 ∂(P.map (ξ t)) ≤ prob.L ^ 2 * ‖p.1 - p.2‖ ^ 2 := fun p ↦ by
    rw [hξ_map t]
    let U : Ξ → H := fun z ↦ prob.gradEst p.1 z - prob.gradEst p.2 z
    let c : H := prob.gradf p.1 - prob.gradf p.2
    have hU_mean : ∫ z, U z ∂μ = c := by
      simp only [U, c]
      rw [integral_sub ((prob.hEst_L2 p.1).integrable one_le_two)
        ((prob.hEst_L2 p.2).integrable one_le_two), prob.hUnbiased p.1, prob.hUnbiased p.2]
    have hce_bot : μ[U | ⊥] =ᵐ[μ] fun _ ↦ c := by
      rw [condExp_bot' U]; exact Eventually.of_forall fun _ ↦ by
        rw [hU_mean, measureReal_def, measure_univ, ENNReal.toReal_one, inv_one, one_smul]
    have hint_le : ∫ z, ‖U z - c‖ ^ 2 ∂μ ≤ ∫ z, ‖U z‖ ^ 2 ∂μ := by
      have h1 := integral_mono_ae integrable_condExp integrable_condExp
        (ProbabilityTheory.condExp_norm_sub_condExp_sq_ae_le (bot_le : ⊥ ≤ mΞ)
          ((prob.hEst_L2 p.1).sub (prob.hEst_L2 p.2)) stronglyMeasurable_const
          (memLp_const c) hce_bot)
      rwa [integral_condExp bot_le, integral_condExp bot_le] at h1
    exact hint_le.trans (prob.hSmooth p.1 p.2)
  have hM₁_int : Integrable (fun ω ↦ prob.L ^ 2 * ‖(X₁ ω).1 - (X₁ ω).2‖ ^ 2) P :=
    ((hxt1_L2.sub hxt_L2).integrable_norm_pow (by norm_num)).const_mul _
  have hδ₁_L2 : MemLp δ₁ 2 P := memLp_two_comp_prodMk_of_indep (ℱ.le t) hX₁_meas (hξ_meas t) hind
    hφ₁_sm hφ₁_int hφ₁_bd (fun _ ↦ by positivity) hM₁_int
  have hφ₂_int : ∀ a : H, Integrable (fun z ↦ ‖φ₂ a z‖ ^ 2) (P.map (ξ t)) := fun a ↦ by
    rw [hξ_map t]
    exact ((prob.hEst_L2 a).sub (memLp_const (prob.gradf a))).integrable_norm_pow (by norm_num)
  have hφ₂_bd : ∀ a : H, ∫ z, ‖φ₂ a z‖ ^ 2 ∂(P.map (ξ t)) ≤ prob.σ ^ 2 := fun a ↦ by
    rw [hξ_map t]; exact prob.hVar a
  have hδ₂_L2 : MemLp δ₂ 2 P := memLp_two_comp_prodMk_of_indep (ℱ.le t) hxt_meas (hξ_meas t) hind
    hφ₂_sm hφ₂_int hφ₂_bd (fun _ ↦ sq_nonneg prob.σ) (integrable_const _)
  have hδ₁_zero : P[δ₁ | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [ProbabilityTheory.condExp_comp_prodMk_ae_eq_integral_of_caratheodory
      (ℱ.le t) hX₁_meas (hξ_meas t) hind hφ₁_cont hφ₁_meas (hδ₁_L2.integrable one_le_two)]
      with ω hω
    rw [hω, Pi.zero_apply, hξ_map t]; dsimp only [φ₁]
    have h12 : Integrable (fun z ↦ prob.gradEst (X₁ ω).1 z - prob.gradEst (X₁ ω).2 z) μ :=
      ((prob.hEst_L2 (X₁ ω).1).sub (prob.hEst_L2 (X₁ ω).2)).integrable one_le_two
    rw [integral_sub h12 (integrable_const _),
      integral_sub ((prob.hEst_L2 (X₁ ω).1).integrable one_le_two)
        ((prob.hEst_L2 (X₁ ω).2).integrable one_le_two),
      prob.hUnbiased, prob.hUnbiased, integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hδ₂_zero : P[δ₂ | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [ProbabilityTheory.condExp_comp_prodMk_ae_eq_integral_of_caratheodory
      (ℱ.le t) hxt_meas (hξ_meas t) hind hφ₂_cont hφ₂_meas (hδ₂_L2.integrable one_le_two)]
      with ω hω
    rw [hω, Pi.zero_apply, hξ_map t]; dsimp only [φ₂]
    rw [integral_sub ((prob.hEst_L2 (x t ω)).integrable one_le_two) (integrable_const _),
      prob.hUnbiased, integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hstep : e (t + 1) =ᵐ[P] fun ω ↦ (1 - β) • e t ω + δ₁ ω + β • δ₂ ω :=
    Eventually.of_forall fun ω ↦ by
      dsimp only [e, δ₁, δ₂, φ₁, φ₂, X₁, v, x, β]; rw [adaStormV_succ]; module
  have hstorm := ProbabilityTheory.condExp_storm_error_sq_le (ℱ.le t)
    (adaStormBeta_pos hT).le (adaStormBeta_le_one hT) het_meas het_L2 hδ₁_L2 hδ₂_L2
    hδ₁_zero hδ₂_zero hstep
  have hbd₁ := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep (ℱ.le t) hX₁_meas
    (hξ_meas t) hind hφ₁_sm hφ₁_int hφ₁_bd (fun _ ↦ by positivity) hM₁_int
  have hbd₂ := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep (ℱ.le t) hxt_meas
    (hξ_meas t) hind hφ₂_sm hφ₂_int hφ₂_bd (fun _ ↦ sq_nonneg prob.σ) (integrable_const _)
  filter_upwards [hstorm, hbd₁, hbd₂] with ω hst h1 h2
  have hdiff_sq : prob.L ^ 2 * ‖(X₁ ω).1 - (X₁ ω).2‖ ^ 2 =
      prob.L ^ 2 * ((η t ω) ^ 2 * ‖v t ω‖ ^ 2) := by
    dsimp only [X₁, x, η, v]
    rw [adaStormX_succ, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (adaStormEta_nonneg hT prob.x₀ prob.gradEst α ξ₀ ξ t ω), mul_pow]
  rw [hdiff_sq] at h1
  dsimp only [δ₁, δ₂, e, η, v, x, β] at hst h1 h2
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * adaStormBeta T ^ 2)
  change P[fun ω ↦ ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ (t + 1) ω -
      prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ (t + 1) ω)‖ ^ 2 | ℱ t] ω ≤ _
  linarith

section EtaHelpers

variable (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
  {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
  (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
  (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
  (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P)

include hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep in
/-- Integrability of the Ada-STORM adaptive learning rate `η_k`. -/
theorem adaStorm_eta_integrable (k : ℕ) :
    Integrable (adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ k) P := by
  have hml := adaStorm_measurable_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k k le_rfl
  refine (integrable_const (adaStormM T)⁻¹).mono'
    ((hml.2.2.2.1.mono ((adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas).le k) le_rfl).stronglyMeasurable
      |>.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (adaStormEta_nonneg hT prob.x₀ prob.gradEst α ξ₀ ξ k ω)]
  exact adaStormEta_le_inv hT hα prob.x₀ prob.gradEst ξ₀ ξ k ω

include hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep in
/-- Integrability of `η_k^p * ‖v_k‖^2` for any exponent `p : ℕ`. -/
theorem adaStorm_eta_pow_norm_v_sq_integrable (k p : ℕ) :
    Integrable (fun ω ↦ (adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ k ω) ^ p *
      ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ k ω‖ ^ 2) P := by
  have hml := adaStorm_measurable_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k k le_rfl
  exact integrable_mul_norm_sq_of_bound
    (((hml.2.2.2.1.mono ((adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas).le k) le_rfl).pow_const p)
      |>.stronglyMeasurable.aestronglyMeasurable)
    (fun ω ↦ pow_nonneg (adaStormEta_nonneg hT prob.x₀ prob.gradEst α ξ₀ ξ k ω) p)
    (fun ω ↦ pow_le_pow_left₀ (adaStormEta_nonneg hT prob.x₀ prob.gradEst α ξ₀ ξ k ω)
      (adaStormEta_le_inv hT hα prob.x₀ prob.gradEst ξ₀ ξ k ω) p) hml.2.2.2.2.1

include hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep in
private lemma adaStorm_eta_norm_e_sq_integrable (j k : ℕ) :
    Integrable (fun ω ↦ adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ j ω *
      ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ k ω -
        prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ k ω)‖ ^ 2) P := by
  have hmlj := adaStorm_measurable_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep j j le_rfl
  have hmlk := adaStorm_measurable_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k k le_rfl
  exact integrable_mul_norm_sq_of_bound
    ((hmlj.2.2.2.1.mono ((adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas).le j) le_rfl).stronglyMeasurable
      |>.aestronglyMeasurable)
    (fun ω ↦ adaStormEta_nonneg hT prob.x₀ prob.gradEst α ξ₀ ξ j ω)
    (fun ω ↦ adaStormEta_le_inv hT hα prob.x₀ prob.gradEst ξ₀ ξ j ω)
    (hmlk.2.2.2.2.1.sub (memLp_gradf_of_memLp prob hmlk.2.2.2.2.2.1))

include hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep in
private lemma adaStorm_err_L2 (k : ℕ) :
    MemLp (fun ω ↦ adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ k ω -
      prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ k ω)) 2 P := by
  have hml := adaStorm_measurable_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k k le_rfl
  exact hml.2.2.2.2.1.sub (memLp_gradf_of_memLp prob hml.2.2.2.2.2.1)

end EtaHelpers

end CoreHelpers

section CorePublic

variable {H Ξ Ω : Type*} {mΞ : MeasurableSpace Ξ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Weighted STORM finite-horizon error telescoping bound (equation `\label{144}`). -/
theorem adaStorm_eq144 (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
    {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) :
    ∑ t ∈ Finset.range T,
      ∫ ω, adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω *
        ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω -
          prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ t ω)‖ ^ 2 ∂P ≤
      prob.σ ^ 2 +
        2 * adaStormBeta T * prob.σ ^ 2 *
          ∑ t ∈ Finset.range T, ∫ ω, adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω ∂P +
        (2 * prob.L ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω) ^ 3 *
              ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω‖ ^ 2 ∂P := by
  let ℱ := adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas
  let η := adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ
  let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
  let β := adaStormBeta T
  let e : ℕ → Ω → H := fun k ω ↦ v k ω - prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ k ω)
  have hml := adaStorm_measurable_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have he_L2 : ∀ k, MemLp (e k) 2 P :=
    adaStorm_err_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hη_nn : ∀ k ω, 0 ≤ η k ω := fun k ω ↦ adaStormEta_nonneg hT prob.x₀ prob.gradEst α ξ₀ ξ k ω
  have hη_bd : ∀ k ω, η k ω ≤ (adaStormM T)⁻¹ := fun k ω ↦
    adaStormEta_le_inv hT hα prob.x₀ prob.gradEst ξ₀ ξ k ω
  have hη_int := adaStorm_eta_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hη3v_int := fun k ↦
    adaStorm_eta_pow_norm_v_sq_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k 3
  have hηe_int :=
    adaStorm_eta_norm_e_sq_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  let A_seq : ℕ → ℝ := fun t ↦ prob.L ^ 2 * ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P
  let B_seq : ℕ → ℝ := fun t ↦ prob.σ ^ 2 * ∫ ω, η t ω ∂P
  have hstep : ∀ t < T, ∫ ω, η t ω * ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, η t ω * ‖e t ω‖ ^ 2 ∂P + 2 * A_seq t + 2 * β ^ 2 * B_seq t := fun t _ ↦ by
    have hce := adaStorm_one_step_condExp prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep t
    have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le t)
      (hml t t le_rfl).2.2.2.1.stronglyMeasurable
      ((he_L2 (t + 1)).integrable_norm_pow (by norm_num)) (adaStormM T)⁻¹
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hη_nn t ω)]; exact hη_bd t ω)
    have hce_mul : P[fun ω ↦ η t ω * ‖e (t + 1) ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
        (1 - β) * (η t ω * ‖e t ω‖ ^ 2) + 2 * (prob.L ^ 2 * ((η t ω) ^ 3 * ‖v t ω‖ ^ 2)) +
          2 * β ^ 2 * (prob.σ ^ 2 * η t ω) := by
      filter_upwards [hpull, hce] with ω hp hc
      have hp' : P[(fun ω ↦ η t ω * ‖e (t + 1) ω‖ ^ 2) | ℱ t] ω =
          η t ω * P[(fun ω ↦ ‖e (t + 1) ω‖ ^ 2) | ℱ t] ω := hp
      rw [hp']; exact (mul_le_mul_of_nonneg_left hc (hη_nn t ω)).trans_eq (by ring)
    have hint := integral_le_add₃_ae (integrable_condExp (m := ℱ t))
      ((hηe_int t t).const_mul (1 - β)) (((hη3v_int t).const_mul (prob.L ^ 2)).const_mul 2)
      (((hη_int t).const_mul (prob.σ ^ 2)).const_mul (2 * β ^ 2)) hce_mul
    rw [integral_condExp (ℱ.le t), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul] at hint
    exact hint
  have htel := ProbabilityTheory.integral_storm_weighted_error_sum_le
    (adaStormBeta_pos hT) (T := T) (η := η) (e := e) (A := A_seq) (B := B_seq)
    (Eventually.of_forall (hη_nn 0)) (fun t _ ↦ Eventually.of_forall (hη_nn t))
    (fun t _ ↦ Eventually.of_forall fun ω ↦ adaStormEta_antitone hT hα prob.x₀ prob.gradEst ξ₀ ξ ω
      (Nat.le_succ t)) (fun t _ ↦ hηe_int t t) (fun t _ ↦ hηe_int t (t + 1)) hstep
  have hinit_le : β⁻¹ * ∫ ω, η 0 ω * ‖e 0 ω‖ ^ 2 ∂P ≤ prob.σ ^ 2 := by
    have hint0 := integral_mono (hηe_int 0 0)
      ((he_L2 0).integrable_norm_pow (by norm_num) |>.const_mul (adaStormM T)⁻¹)
      fun ω ↦ mul_le_mul_of_nonneg_right (hη_bd 0 ω) (sq_nonneg _)
    rw [integral_const_mul] at hint0
    have hmul0 := mul_le_mul_of_nonneg_left
      (hint0.trans (mul_le_mul_of_nonneg_left (adaStorm_init_error_sq_le prob hT α ξ hξ₀_meas
        hξ₀_map hIndep) (inv_nonneg.2 (adaStormM_pos hT).le)))
      (inv_nonneg.2 (adaStormBeta_pos hT).le)
    rw [show β⁻¹ * ((adaStormM T)⁻¹ * (prob.σ ^ 2 / (adaStormB₀ T : ℝ))) =
      (β⁻¹ * (adaStormM T)⁻¹ / (adaStormB₀ T : ℝ)) * prob.σ ^ 2 by ring] at hmul0
    exact hmul0.trans ((mul_le_mul_of_nonneg_right (adaStormBeta_inv_mul_M_inv_div_B₀_le_one hT)
      (sq_nonneg prob.σ)).trans_eq (one_mul _))
  have hsum_eq : ∑ t ∈ Finset.range T, (2 * β⁻¹ * A_seq t + 2 * β * B_seq t) =
      2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P +
        (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [A_seq, B_seq]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  linarith

/-- Smooth descent plus STORM error recursion (`Lemma 2`). -/
theorem adaStorm_lemma2 (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
    {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) :
    ∑ t ∈ Finset.range T,
      ∫ ω, adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω *
        ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω‖ ^ 2 ∂P ≤
      (2 * prob.Δf + prob.σ ^ 2) +
        ∫ ω, (2 * prob.L ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            (adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω) ^ 3 *
              ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω‖ ^ 2 ∂P +
        ∫ ω, prob.L *
          ∑ t ∈ Finset.range T,
            (adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω) ^ 2 *
              ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω‖ ^ 2 ∂P +
        ∫ ω, 2 * adaStormBeta T * prob.σ ^ 2 *
          ∑ t ∈ Finset.range T, adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω ∂P := by
  let x := adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ
  let η := adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ
  let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
  let β := adaStormBeta T
  let e : ℕ → Ω → H := fun k ω ↦ v k ω - prob.gradf (x k ω)
  have hη_nn : ∀ k ω, 0 ≤ η k ω := fun k ω ↦ adaStormEta_nonneg hT prob.x₀ prob.gradEst α ξ₀ ξ k ω
  have hη_int := adaStorm_eta_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hηv_int : ∀ k, Integrable (fun ω ↦ η k ω * ‖v k ω‖ ^ 2) P := fun k ↦ by
    simpa only [pow_one] using
      adaStorm_eta_pow_norm_v_sq_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k 1
  have hη2v_int := fun k ↦
    adaStorm_eta_pow_norm_v_sq_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k 2
  have hη3v_int := fun k ↦
    adaStorm_eta_pow_norm_v_sq_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k 3
  have hηe_int :=
    adaStorm_eta_norm_e_sq_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hdesc_int := integral_le_add₃_ae
    (integrable_finsetSum _ fun t _ ↦ hηv_int t) (integrable_const (2 * prob.Δf))
    (integrable_finsetSum _ fun t _ ↦ hηe_int t t)
    ((integrable_finsetSum _ fun t _ ↦ hη2v_int t).const_mul prob.L)
    (Eventually.of_forall fun ω ↦ by
      have hdesc := ProbabilityTheory.smooth_descent_with_error_sum_le prob.hasLipschitzGrad
        (T := T) (x := fun t ↦ x t ω) (v := fun t ↦ v t ω) (η := fun t ↦ η t ω)
        (fun t _ ↦ adaStormX_succ _ _ _ _ _ _ t ω) (fun t _ ↦ hη_nn t ω) prob.hf_lower
      rw [show x 0 ω = prob.x₀ from adaStormX_zero _ _ _ _ _ _ _,
        show ∑ t ∈ Finset.range T, η t ω * ‖prob.gradf (x t ω) - v t ω‖ ^ 2 =
          ∑ t ∈ Finset.range T, η t ω * ‖e t ω‖ ^ 2 from
          Finset.sum_congr rfl fun t _ ↦ by rw [norm_sub_rev]] at hdesc
      linarith [prob.hInit_gap])
  rw [integral_finsetSum _ fun t _ ↦ hηv_int t, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun t _ ↦ hηe_int t t] at hdesc_int
  have h144 := adaStorm_eq144 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have heq_η3 : (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P =
      ∫ ω, (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P := by
    rw [← integral_finsetSum _ fun t _ ↦ hη3v_int t, ← integral_const_mul]
  have heq_η : 2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P =
      ∫ ω, 2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, η t ω ∂P := by
    rw [← integral_finsetSum _ fun t _ ↦ hη_int t, ← integral_const_mul]
  linarith

/-- Unweighted STORM finite-horizon squared-error sum bound (`Lemma 3`). -/
theorem adaStorm_lemma3 (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
    {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) :
    ∑ t ∈ Finset.range T,
      ∫ ω, ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω -
        prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ t ω)‖ ^ 2 ∂P ≤
      3 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
        ∫ ω, (2 * prob.L ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            (adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ t ω) ^ 2 *
              ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω‖ ^ 2 ∂P := by
  let β := adaStormBeta T
  let ℱ := adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas
  let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
  let η := adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ
  let e : ℕ → Ω → H := fun k ω ↦ v k ω - prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ k ω)
  have he_L2 : ∀ k, MemLp (e k) 2 P :=
    adaStorm_err_L2 prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hη2v_int := fun k ↦
    adaStorm_eta_pow_norm_v_sq_integrable prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k 2
  let A_seq : ℕ → ℝ := fun t ↦ prob.L ^ 2 * ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P
  let B_seq : ℕ → ℝ := fun _ ↦ prob.σ ^ 2
  have hstep : ∀ t < T, ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, ‖e t ω‖ ^ 2 ∂P + 2 * A_seq t + 2 * β ^ 2 * B_seq t := fun t _ ↦ by
    have hint := integral_le_add₃_ae (integrable_condExp (m := ℱ t))
      (((he_L2 t).integrable_norm_pow (by norm_num)).const_mul (1 - β))
      (((hη2v_int t).const_mul (prob.L ^ 2)).const_mul 2)
      (integrable_const (2 * β ^ 2 * prob.σ ^ 2))
      (adaStorm_one_step_condExp prob hT hα hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep t)
    rw [integral_condExp (ℱ.le t), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint
    exact hint
  have htel := ProbabilityTheory.integral_storm_error_sum_le
    (adaStormBeta_pos hT) (T := T) (e := e) (A := A_seq) (B := B_seq) (fun k _ ↦ he_L2 k) hstep
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hB₀_pos : (0 : ℝ) < adaStormB₀ T := Nat.cast_pos.2 (adaStormB₀_pos hT)
  have hβ_inv_B₀ : β⁻¹ / (adaStormB₀ T : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show β⁻¹ = (T : ℝ) ^ (2 / 3 : ℝ) by
        dsimp only [β]; rw [adaStormBeta_def, ← Real.rpow_neg hT_pos.le]; congr 1; norm_num,
      div_le_iff₀ hB₀_pos]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (rpow_one_third_le_adaStormB₀ T)
      (Real.rpow_nonneg hT_pos.le (1 / 3 : ℝ)))
    rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  have hinit : β⁻¹ * ∫ ω, ‖e 0 ω‖ ^ 2 ∂P ≤ prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (adaStorm_init_error_sq_le prob hT α ξ hξ₀_meas hξ₀_map
      hIndep) (inv_nonneg.2 (adaStormBeta_pos hT).le)
    rw [show β⁻¹ * (prob.σ ^ 2 / (adaStormB₀ T : ℝ)) =
      prob.σ ^ 2 * (β⁻¹ / (adaStormB₀ T : ℝ)) by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hβ_inv_B₀ (sq_nonneg prob.σ))
  have hsum_B : ∑ _t ∈ Finset.range T, 2 * β * prob.σ ^ 2 =
      2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hT_beta : (T : ℝ) * β = (T : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp only [β]; rw [adaStormBeta_def]
      conv_lhs => lhs; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    calc (T : ℝ) * (2 * β * prob.σ ^ 2) = 2 * prob.σ ^ 2 * ((T : ℝ) * β) := by ring
      _ = 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by rw [hT_beta]
  have hsum_split : ∑ t ∈ Finset.range T, (2 * β⁻¹ * A_seq t + 2 * β * B_seq t) =
      (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P +
        2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Finset.sum_add_distrib]; dsimp only [A_seq, B_seq]
    rw [hsum_B, ← Finset.mul_sum, ← Finset.mul_sum]; congr 1; ring
  have heq_int : (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P =
      ∫ ω, (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P := by
    rw [← integral_finsetSum _ fun t _ ↦ hη2v_int t, ← integral_const_mul]
  linarith

end CorePublic

end CoreLemmas

end Papers.arxiv_2406_01959

end

end
