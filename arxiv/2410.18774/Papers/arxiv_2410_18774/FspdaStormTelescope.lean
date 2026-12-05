module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaStormPotential

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Horizon Trajectory Adapter and Prefix Telescoping for `FSPDA-STORM`

This module constructs the finite-horizon $T$-step trajectory adapter for `FSPDA-STORM` in
`arXiv:2410.18774` under standard Lean axioms and proves product-measure measurability,
integrability, and prefix-telescoped Lyapunov expectation bounds across iterates `0, …, T`:
- `fspdaStormHorizonState` and `fspdaStormHorizonState_eq_fspdaStormTraj`: finite-horizon $T$-step
  trajectory adapter over `Fin T → ((∀ i, Ξ_i i) × Ξ_a)` agreeing with `fspdaStormTraj` for `k ≤ T`.
- `fspdaStorm_prefix_telescope`: prefix-measure integrability and telescoped Lyapunov inequality on
  `Measure.pi fun _ : Fin k ↦ (Measure.pi P_i).prod P_a`.
- `fspdaStorm_horizon_observables`: lifting measurability, integrability, and expectation of the
  stationarity and consensus observables from prefix measures to the full horizon product measure.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 2: `FSPDA-STORM` recursion (`\label{eq:fspdavr_mom_main}`,
  lines 415–438).
- Appendix D: multi-step telescoping of the `FSPDA-STORM` Lyapunov descent inequality
  (`\label{lem:potential_storm}`, lines 1902–1936).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Finite-Horizon Trajectory Adapter and Coordinate Measurability -/

/-- Finite-horizon $T$-step `FSPDA-STORM` trajectory adapter evaluating `fspdaStormStep` on a
finite sample sequence `ω : Fin T → ((∀ i, Ξ_i i) × Ξ_a)` for `k ≤ T` and holding constant past
horizon `T`. -/
def fspdaStormHorizonState {n d T : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (mask : Ξ_a → E × Fin d → ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d) (ω : Fin T → ((∀ i, Ξ_i i) × Ξ_a)) :
    ℕ → FspdaStormState E n d
  | 0 => s₀
  | k + 1 =>
    if hk : k < T then
      fspdaStormStep α β η γ a_x a_lam stocGrad A
        (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω k)
        (ω ⟨k, hk⟩).1 (mask (ω ⟨k, hk⟩).2)
    else
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω k

/-- Initial value of `fspdaStormHorizonState` at iterate `0`. -/
@[simp] theorem fspdaStormHorizonState_zero {n d T : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (mask : Ξ_a → E × Fin d → ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d) (ω : Fin T → ((∀ i, Ξ_i i) × Ξ_a)) :
    fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω 0 = s₀ := rfl

/-- Step recurrence of `fspdaStormHorizonState` for `k < T`. -/
@[simp] theorem fspdaStormHorizonState_succ_of_lt {n d T : ℕ} {Ξ_i : Fin n → Type*}
    {Ξ_a E : Type*} [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (mask : Ξ_a → E × Fin d → ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d) (ω : Fin T → ((∀ i, Ξ_i i) × Ξ_a)) {k : ℕ} (hk : k < T) :
    fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω (k + 1) =
      fspdaStormStep α β η γ a_x a_lam stocGrad A
        (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω k)
        (ω ⟨k, hk⟩).1 (mask (ω ⟨k, hk⟩).2) := by simp [fspdaStormHorizonState, hk]

/-- Agreement between `fspdaStormHorizonState` and `fspdaStormTraj` for all `k ≤ T` whenever
`(ζ (t + 1), ξ_a (t + 1))` matches `(ω t).1` and `mask (ω t).2` for every `t : Fin T`. -/
theorem fspdaStormHorizonState_eq_fspdaStormTraj {n d T : ℕ} {Ξ_i : Fin n → Type*}
    {Ξ_a E : Type*} [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (mask : Ξ_a → E × Fin d → ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d) (ω : Fin T → ((∀ i, Ξ_i i) × Ξ_a))
    (ζ : ℕ → ∀ i, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ)
    (hζ : ∀ t : Fin T, ζ (t.val + 1) = (ω t).1)
    (hξ : ∀ t : Fin T, ξ_a (t.val + 1) = mask (ω t).2) :
    ∀ k : ℕ, k ≤ T →
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω k =
        fspdaStormTraj α β η γ a_x a_lam stocGrad A s₀ ζ ξ_a k := by
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < T := Nat.lt_of_succ_le hk
    rw [fspdaStormHorizonState_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hlt, fspdaStormTraj_succ,
      ih (Nat.le_of_lt hlt), hζ ⟨k, hlt⟩, hξ ⟨k, hlt⟩]

private theorem fspdaStormHorizonState_prefix_eq {n d T₁ T₂ : ℕ} {Ξ_i : Fin n → Type*}
    {Ξ_a E : Type*} [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (mask : Ξ_a → E × Fin d → ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d) (ω₁ : Fin T₁ → ((∀ i, Ξ_i i) × Ξ_a))
    (ω₂ : Fin T₂ → ((∀ i, Ξ_i i) × Ξ_a)) {k : ℕ} (hk1 : k ≤ T₁) (hk2 : k ≤ T₂)
    (hagree : ∀ j : ℕ, (hj : j < k) → ω₁ ⟨j, hj.trans_le hk1⟩ = ω₂ ⟨j, hj.trans_le hk2⟩) :
    fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω₁ k =
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : k < T₁ := Nat.lt_of_succ_le hk1; have h2 : k < T₂ := Nat.lt_of_succ_le hk2
    rw [fspdaStormHorizonState_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ h1,
      fspdaStormHorizonState_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ h2,
      ih (Nat.le_of_lt h1) (Nat.le_of_lt h2) (fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj)),
      hagree k (Nat.lt_succ_self k)]

private theorem measurePreserving_prefixProj {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] : ∀ (k T : ℕ) (hk : k ≤ T),
    MeasurePreserving (fun ω : Fin T → Ω ↦ fun j : Fin k ↦ ω ⟨j.val, j.isLt.trans_le hk⟩)
      (Measure.pi fun _ : Fin T ↦ ν) (Measure.pi fun _ : Fin k ↦ ν) := by
  intro k T hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    have hid : (fun ω : Fin (k + 0) → Ω ↦ fun j : Fin k ↦ ω ⟨j.val, j.isLt.trans_le hk⟩) = id :=
      by ext ω j; rfl
    rw [hid]; exact MeasurePreserving.id _
  | succ m ih =>
    let mp_last := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + m + 1) ↦ ν)
      (Fin.last (k + m))
    have hdrop : MeasurePreserving
        (fun ω : Fin (k + m + 1) → Ω ↦ fun j : Fin (k + m) ↦ ω j.castSucc)
        (Measure.pi fun _ : Fin (k + m + 1) ↦ ν) (Measure.pi fun _ : Fin (k + m) ↦ ν) := by
      convert MeasureTheory.measurePreserving_snd.comp mp_last using 1
      ext ω j; simp [MeasurableEquiv.piFinSuccAbove, Fin.init]
    exact (ih (Nat.le_add_right k m)).comp hdrop

private def coordCLM {ι : Type*} [Fintype ι] (e : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def toLpCLM (ι : Type*) [Fintype ι] : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem measurable_coord {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {f : Ω → EuclideanSpace ℝ ι} (hf : Measurable f) (e : ι) : Measurable fun ω ↦ f ω e := by
  cases nonempty_fintype ι; exact (coordCLM e).continuous.measurable.comp hf

private theorem measurable_euclideanSpace_of_coord {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {f : Ω → EuclideanSpace ℝ ι} (hf : ∀ e : ι, Measurable fun ω ↦ f ω e) : Measurable f := by
  cases nonempty_fintype ι
  have heq : f = fun ω ↦ toLpCLM ι (fun e ↦ f ω e) := rfl
  rw [heq]; exact (toLpCLM ι).continuous.measurable.comp (Measurable.of_eval hf)

private theorem measurable_euclid_add {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {u v : Ω → EuclideanSpace ℝ ι} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun ω ↦ u ω + v ω :=
  measurable_euclideanSpace_of_coord fun e ↦ (measurable_coord hu e).add (measurable_coord hv e)

private theorem measurable_euclid_sub {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {u v : Ω → EuclideanSpace ℝ ι} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun ω ↦ u ω - v ω :=
  measurable_euclideanSpace_of_coord fun e ↦ (measurable_coord hu e).sub (measurable_coord hv e)

private theorem measurable_euclid_smul {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] (c : ℝ)
    {u : Ω → EuclideanSpace ℝ ι} (hu : Measurable u) : Measurable fun ω ↦ c • u ω :=
  measurable_euclideanSpace_of_coord fun e ↦ (measurable_coord hu e).const_mul c

private theorem measurable_euclid_finsetSum {Ω α ι : Type*} [MeasurableSpace Ω] [Finite ι]
    (s : Finset α) {f : α → Ω → EuclideanSpace ℝ ι} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable fun ω ↦ ∑ a ∈ s, f a ω :=
  measurable_euclideanSpace_of_coord fun e ↦ by
    simpa only [WithLp.ofLp_sum, Finset.sum_apply] using
      Finset.measurable_sum s fun a ha ↦ measurable_coord (hf a ha) e

private theorem measurable_normSq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {u : Ω → EuclideanSpace ℝ ι} (hu : Measurable u) : Measurable fun ω ↦ ‖u ω‖ ^ 2 :=
  ((continuous_pow 2).comp continuous_norm).measurable.comp hu

private theorem measurable_weightedInner {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (W : Matrix ι ι ℝ) {u v : Ω → EuclideanSpace ℝ ι}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun ω ↦ W.weightedInner (u ω) (v ω) := by
  have hw : Measurable fun ω ↦ W.toEuclideanLin (v ω) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).continuous.measurable.comp hv
  have heq : (fun ω ↦ W.weightedInner (u ω) (v ω)) =
      fun ω ↦ ∑ e : ι, W.toEuclideanLin (v ω) e * u ω e := funext fun _ ↦ by
    rw [Matrix.weightedInner_def, PiLp.inner_apply]; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun e _ ↦
    (measurable_coord hw e).mul (measurable_coord hu e)

private theorem measurable_weightedNormSq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (W : Matrix ι ι ℝ) {u : Ω → EuclideanSpace ℝ ι} (hu : Measurable u) :
    Measurable fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (u ω) := by
  have heq : (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (u ω)) =
      fun ω ↦ W.weightedInner (u ω) (u ω) :=
    funext fun _ ↦ matWeightedNormSq_eq_weightedInner W _
  rw [heq]; exact measurable_weightedInner W hu hu

private theorem measurable_fspdaStormStep_fields {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {α β η γ a_x a_lam : ℝ}
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {mask : Ξ_a → E × Fin d → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsg : ∀ i, Measurable (Function.uncurry (stocGrad i))) (hmask : Measurable mask)
    {Ω : Type*} [MeasurableSpace Ω] {s : Ω → FspdaStormState E n d}
    (hx : Measurable fun ω ↦ (s ω).x) (hlam : Measurable fun ω ↦ (s ω).lam)
    (hmx : Measurable fun ω ↦ (s ω).mx) (hmlam : Measurable fun ω ↦ (s ω).mlam)
    {ζ : Ω → ∀ i, Ξ_i i} {ξ : Ω → Ξ_a} (hζ : Measurable ζ) (hξ : Measurable ξ) :
    let s' := fun ω ↦ fspdaStormStep α β η γ a_x a_lam stocGrad A (s ω) (ζ ω) (mask (ξ ω))
    Measurable (fun ω ↦ (s' ω).x) ∧ Measurable (fun ω ↦ (s' ω).lam) ∧
    Measurable (fun ω ↦ (s' ω).mx) ∧ Measurable (fun ω ↦ (s' ω).mlam) := by
  dsimp only
  have hx' := measurable_euclid_sub hx (measurable_euclid_smul α hmx)
  have hlam' := measurable_euclid_add hlam (measurable_euclid_smul β hmlam)
  have hmask_ξ : Measurable fun ω ↦ mask (ξ ω) := hmask.comp hξ
  have hrandAct : ∀ {v : Ω → EuclideanSpace ℝ (Fin n × Fin d)}, Measurable v →
      Measurable fun ω ↦ (randIncidence A (mask (ξ ω))).toEuclideanLin (v ω) := fun {v} hv ↦ by
    refine measurable_euclideanSpace_of_coord fun e ↦ ?_
    have heq : (fun ω ↦ (randIncidence A (mask (ξ ω))).toEuclideanLin (v ω) e) =
        fun ω ↦ mask (ξ ω) e * A.toEuclideanLin (v ω) e :=
      funext fun _ ↦ by rw [randIncidence_def, toEuclideanLin_mul, toEuclideanLin_maskDiag_apply]
    rw [heq]; exact ((measurable_pi_apply e).comp hmask_ξ).mul
      (measurable_coord (A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hv) e)
  have hstoc : ∀ {v : Ω → EuclideanSpace ℝ (Fin n × Fin d)}, Measurable v →
      Measurable fun ω ↦ stackedStocGrad stocGrad (v ω) (ζ ω) := fun {v} hv ↦ by
    refine measurable_euclideanSpace_of_coord fun ⟨i, j⟩ ↦ ?_
    have hbi : Measurable fun ω ↦ agentBlock (v ω) i :=
      measurable_euclideanSpace_of_coord fun l ↦ measurable_coord hv (i, l)
    have heq : (fun ω ↦ stackedStocGrad stocGrad (v ω) (ζ ω) (i, j)) =
        fun ω ↦ stocGrad i (agentBlock (v ω) i) (ζ ω i) j :=
      funext fun _ ↦ by rw [stackedStocGrad_def, ofAgentBlocks_apply]
    rw [heq]; exact measurable_coord
      ((hsg i).comp (hbi.prodMk ((measurable_pi_apply i).comp hζ))) j
  have hL : ∀ {v : Ω → EuclideanSpace ℝ (Fin n × Fin d)} {l : Ω → EuclideanSpace ℝ (E × Fin d)},
      Measurable v → Measurable l → Measurable fun ω ↦
        stocLagPrimalGrad α η γ (stackedStocGrad stocGrad (v ω) (ζ ω)) A
          (mask (ξ ω)) (v ω) (l ω) := fun {v l} hv hl ↦ by
    have heq : (fun ω ↦ stocLagPrimalGrad α η γ (stackedStocGrad stocGrad (v ω) (ζ ω)) A
        (mask (ξ ω)) (v ω) (l ω)) = fun ω ↦
        stackedStocGrad stocGrad (v ω) (ζ ω) + (η / α) • Aᵀ.toEuclideanLin (l ω) +
          (γ / α) • Aᵀ.toEuclideanLin ((randIncidence A (mask (ξ ω))).toEuclideanLin (v ω)) :=
      funext fun _ ↦ by rw [stocLagPrimalGrad_def, toEuclideanLin_mul]
    rw [heq]; exact measurable_euclid_add (measurable_euclid_add (hstoc hv)
      (measurable_euclid_smul _ (Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        hl)))
      (measurable_euclid_smul _ (Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        (hrandAct hv)))
  refine ⟨by simpa only [fspdaStormStep_x] using hx',
    by simpa only [fspdaStormStep_lam] using hlam', ?_, ?_⟩
  · have heq := funext fun ω ↦ fspdaStormStep_mx α β η γ a_x a_lam stocGrad A (s ω) (ζ ω)
      (mask (ξ ω))
    rw [heq]; exact measurable_euclid_add (hL hx' hlam')
      (measurable_euclid_smul _ (measurable_euclid_sub hmx (hL hx hlam)))
  · have heq := funext fun ω ↦ fspdaStormStep_mlam α β η γ a_x a_lam stocGrad A (s ω) (ζ ω)
      (mask (ξ ω))
    rw [heq]; exact measurable_euclid_add (hrandAct hx')
      (measurable_euclid_smul _ (measurable_euclid_sub hmlam (hrandAct hx)))

private theorem measurable_fspdaStormHorizonState_fields {n d T : ℕ} {Ξ_i : Fin n → Type*}
    {Ξ_a E : Type*} [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E]
    [DecidableEq E] {α β η γ a_x a_lam : ℝ}
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {mask : Ξ_a → E × Fin d → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsg : ∀ i, Measurable (Function.uncurry (stocGrad i))) (hmask : Measurable mask)
    (s₀ : FspdaStormState E n d) : ∀ k : ℕ,
    let s := fun ω : Fin T → ((∀ i, Ξ_i i) × Ξ_a) ↦
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω k
    Measurable (fun ω ↦ (s ω).x) ∧ Measurable (fun ω ↦ (s ω).lam) ∧
    Measurable (fun ω ↦ (s ω).mx) ∧ Measurable (fun ω ↦ (s ω).mlam) := by
  intro k; dsimp only; induction k with
  | zero =>
    simp only [fspdaStormHorizonState_zero]
    exact ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
  | succ k ih =>
    by_cases hk : k < T
    · simp only [fspdaStormHorizonState_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hk]
      exact measurable_fspdaStormStep_fields hsg hmask ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
        (measurable_fst.comp (measurable_pi_apply (⟨k, hk⟩ : Fin T)))
        (measurable_snd.comp (measurable_pi_apply (⟨k, hk⟩ : Fin T)))
    · simp only [fspdaStormHorizonState, hk, ↓reduceDIte]; exact ih

private theorem measurable_fspdaStormObservables {n d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {L f_star a b c d_p e f_p g_p α η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    {Ω : Type*} [MeasurableSpace Ω] {s : Ω → FspdaStormState E n d}
    (hx : Measurable fun ω ↦ (s ω).x) (hlam : Measurable fun ω ↦ (s ω).lam)
    (hmx : Measurable fun ω ↦ (s ω).mx) (hmlam : Measurable fun ω ↦ (s ω).mlam) :
    Measurable (fun ω ↦ fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R (s ω)) ∧
    Measurable (fun ω ↦ ‖globalGrad gradf (netAvg (s ω).x)‖ ^ 2) ∧
    Measurable
      (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s ω).x) := by
  have hm_f : ∀ i, Measurable (f i) := fun i ↦
    (continuous_iff_continuousAt.mpr fun z ↦ ((hsmooth.1 i).hasFDerivAt z).continuousAt).measurable
  have hm_g : ∀ i, Measurable (gradf i) := fun i ↦
    (LipschitzWith.continuous (K := ⟨L, (hsmooth.1 i).nonneg⟩)
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact (hsmooth.1 i).lipschitz x y)).measurable
  let avgCLM : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := netAvg, map_add' := netAvg_add, map_smul' := netAvg_smul }
  let oneCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := oneTensor n, map_add' := oneTensor_add n, map_smul' := oneTensor_smul n }
  have hm_avg : ∀ {v : Ω → EuclideanSpace ℝ (Fin n × Fin d)}, Measurable v →
      Measurable fun ω ↦ netAvg (v ω) := fun hv ↦ avgCLM.continuous.measurable.comp hv
  have hm_sg : ∀ {v : Ω → EuclideanSpace ℝ (Fin n × Fin d)}, Measurable v →
      Measurable fun ω ↦ stackedGrad gradf (v ω) := fun {v} hv ↦ by
    refine measurable_euclideanSpace_of_coord fun ⟨i, j⟩ ↦ ?_
    have hbi : Measurable fun ω ↦ agentBlock (v ω) i :=
      measurable_euclideanSpace_of_coord fun l ↦ measurable_coord hv (i, l)
    have heq : (fun ω ↦ stackedGrad gradf (v ω) (i, j)) =
        fun ω ↦ gradf i (agentBlock (v ω) i) j :=
      funext fun _ ↦ by rw [stackedGrad_def, ofAgentBlocks_apply]
    rw [heq]; exact measurable_coord ((hm_g i).comp hbi) j
  have hm_obj : Measurable fun ω ↦ globalObj f (netAvg (s ω).x) := by
    have heq := funext fun ω ↦ globalObj_def f (netAvg (s ω).x); rw [heq]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (hm_f i).comp (hm_avg hx)).const_mul _
  have hm_gg_vec : Measurable fun ω ↦ globalGrad gradf (netAvg (s ω).x) := by
    have heq := funext fun ω ↦ globalGrad_def gradf (netAvg (s ω).x); rw [heq]
    exact measurable_euclid_smul _
      (measurable_euclid_finsetSum Finset.univ fun i _ ↦ (hm_g i).comp (hm_avg hx))
  have hm_v : Measurable fun ω ↦ dualTrackVec α η gradf A (s ω).x (s ω).lam := by
    have heq := funext fun ω ↦ dualTrackVec_def α η gradf A (s ω).x (s ω).lam; rw [heq]
    exact measurable_euclid_add
      (Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hlam)
      (measurable_euclid_smul _ (hm_sg (oneCLM.continuous.measurable.comp (hm_avg hx))))
  have hm_lpg : Measurable fun ω ↦ lagPrimalGrad α η γ gradf A R (s ω).x (s ω).lam := by
    have heq := funext fun ω ↦ lagPrimalGrad_def α η γ gradf A R (s ω).x (s ω).lam; rw [heq]
    exact measurable_euclid_add (measurable_euclid_add (hm_sg hx)
      (measurable_euclid_smul _
        (Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hlam)))
      (measurable_euclid_smul _
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * R * A)).continuous.measurable.comp hx))
  refine ⟨?_, measurable_normSq hm_gg_vec, measurable_weightedNormSq (consensusMat n d) hx⟩
  have hpot : (fun ω ↦ fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R (s ω)) =
      fun ω ↦ globalObj f (netAvg (s ω).x) +
        a * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s ω).x +
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (b • lapPinv A R + c • consensusMat n d)).weightedNormSq
          (dualTrackVec α η gradf A (s ω).x (s ω).lam) +
        d_p * (consensusMat n d).weightedInner (s ω).x
          (dualTrackVec α η gradf A (s ω).x (s ω).lam) +
        e * ‖netAvg (s ω).mx - netAvg (stackedGrad gradf (s ω).x)‖ ^ 2 +
        f_p * ‖(s ω).mx - lagPrimalGrad α η γ gradf A R (s ω).x (s ω).lam‖ ^ 2 +
        g_p * ‖Aᵀ.toEuclideanLin (s ω).mlam - (Aᵀ * R * A).toEuclideanLin (s ω).x‖ ^ 2 :=
    funext fun _ ↦ by rw [fspdaStormPointPotential_def, netAvgMom_def]
  rw [hpot]
  exact ((((((hm_obj.add ((measurable_weightedNormSq _ hx).const_mul a)).add
    (measurable_weightedNormSq _ hm_v)).add
    ((measurable_weightedInner _ hx hm_v).const_mul d_p)).add
    ((measurable_normSq (measurable_euclid_sub (hm_avg hmx) (hm_avg (hm_sg hx)))).const_mul e)).add
    ((measurable_normSq (measurable_euclid_sub hmx hm_lpg)).const_mul f_p)).add
    ((measurable_normSq (measurable_euclid_sub
      (Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hmlam)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * R * A)).continuous.measurable.comp hx))).const_mul
      g_p))

/-! ### 2. Prefix Telescoping and Horizon Observable Lifting -/

/-- Prefix-measure integrability and telescoped Lyapunov expectation inequality for `FSPDA-STORM`
over `k` i.i.d. steps on `Measure.pi fun _ : Fin k ↦ (Measure.pi P_i).prod P_a`. -/
theorem fspdaStorm_prefix_telescope {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {L L_s f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hgvar : HasBoundedGraphVar P_a mask A σ_A)
    (hsamp : HasSampleSmoothness P_i L_s stocGrad) (hn : 0 < n)
    (hreg : IsFspdaStormStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A
      a b c d_p e f_p g_p α β η γ a_x a_lam) (s₀ : FspdaStormState E n d) (k : ℕ) :
    let R := expectedMask P_a mask; let K := consensusMat n d; let ν := (Measure.pi P_i).prod P_a
    let σ_term := (e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ))) * avgVar σ
    let μ_k := Measure.pi fun _ : Fin k ↦ ν
    let s_k := fun ω : Fin k → ((∀ i, Ξ_i i) × Ξ_a) ↦
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω k
    Integrable (fun ω ↦ fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R (s_k ω) -
      f_star) μ_k ∧
    Integrable (fun ω ↦ ‖globalGrad gradf (netAvg (s_k ω).x)‖ ^ 2) μ_k ∧
    Integrable (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_k ω).x) μ_k ∧
    (∫ ω, (fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R (s_k ω) - f_star)
        ∂μ_k) +
      ∑ j : Fin k, ((α / 4) * (∫ ω : Fin j.val → ((∀ i, Ξ_i i) × Ξ_a),
          ‖globalGrad gradf (netAvg
            (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω j.val).x)‖ ^ 2
          ∂(Measure.pi fun _ : Fin j.val ↦ ν)) +
        a * (γ * ρ_min / 8) * (∫ ω : Fin j.val → ((∀ i, Ξ_i i) × Ξ_a),
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
            (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω j.val).x
          ∂(Measure.pi fun _ : Fin j.val ↦ ν))) ≤
      (fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s₀ - f_star) +
        (k : ℝ) * σ_term := by
  dsimp only
  let R := expectedMask P_a mask; let K := consensusMat n d
  let Ω := (∀ i, Ξ_i i) × Ξ_a; let ν : Measure Ω := (Measure.pi P_i).prod P_a
  let σ_term := (e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ))) * avgVar σ
  let Ψ := fun s ↦ fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s - f_star
  have hmask : IsRandomMask mask := (hasBoundedGraphVar_iff.mp hgvar).1
  have hm_mask : Measurable mask := (isRandomMask_iff.mp hmask).1
  have hm_sg : ∀ i, Measurable (Function.uncurry (stocGrad i)) := (hasBoundedGradVar_iff.mp hvar).1
  rcases isFspdaStormStepRegime_iff.mp hreg with ⟨ha, hb, _, hd_p, he, hf_p, hg_p, hα, _, _, hη, _,
    _, hγ, _, _, hax0, _, halam0, _, _, hdom, _⟩
  have hρ_min : 0 < ρ_min := hspec.1
  have hΨ_nn : ∀ s, 0 ≤ Ψ s := fun s ↦ sub_nonneg.mpr
    (le_fspdaStormPointPotential hsmooth hspec hn ha hb.le hd_p he.le hf_p.le hg_p.le hdom s)
  have hstep_int : ∀ s, Integrable (fun u : Ω ↦ Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A
      s u.1 (mask u.2))) ν := fun s ↦
    (integrable_fspdaStormPointPotential_step hspec hvar hmask hn s).2.2.2.sub
      (integrable_const f_star)
  have hstep_ineq : ∀ s, (∫ u : Ω, Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A s u.1
        (mask u.2)) ∂ν) + (α / 4) * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        a * (γ * ρ_min / 8) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x ≤
        Ψ s + σ_term := fun s ↦ by
    have hpot_int := (integrable_fspdaStormPointPotential_step (a := a) (b := b) (c := c)
      (d_p := d_p) (e := e) (f_p := f_p) (g_p := g_p) (α := α) (β := β) (η := η) (γ := γ)
      (a_x := a_x) (a_lam := a_lam) (f := f) hspec hvar hmask hn s).2.2.2
    have hint_sub : ∫ u : Ω, Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A s u.1 (mask u.2)) ∂ν =
        (∫ u : Ω, fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R
          (fspdaStormStep α β η γ a_x a_lam stocGrad A s u.1 (mask u.2)) ∂ν) - f_star := by
      rw [integral_sub hpot_int (integrable_const f_star), integral_const, probReal_univ, one_smul]
    have hmain := fspdaStorm_potential_step hsmooth hspec hvar hgvar hsamp hn hreg s
    have hnn_v : 0 ≤ d_p * (η / 4) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (dualTrackVec α η gradf A s.x s.lam) :=
      mul_nonneg (by positivity)
        (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)
    have hnn_m : 0 ≤ (α / 8) * ‖netAvgMom s.mx‖ ^ 2 +
        e * (a_x / 2) * ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖ ^ 2 +
        f_p * (a_x / 8) * ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
        g_p * (a_lam / 2) *
          ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2 := by positivity
    dsimp only [Ψ, R, K, ν, σ_term] at hint_sub hmain ⊢; linarith
  have hstep_int_nn : ∀ s, 0 ≤ ∫ u : Ω, Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A s u.1
      (mask u.2)) ∂ν := fun s ↦ integral_nonneg
    (f := fun u : Ω ↦ Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A s u.1 (mask u.2)))
    (fun _ ↦ hΨ_nn _)
  have hobs_int : ∀ (m : ℕ),
      let μ_m := Measure.pi fun _ : Fin m ↦ ν
      let s_m := fun ω : Fin m → Ω ↦ fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω m
      Integrable (fun ω ↦ Ψ (s_m ω)) μ_m →
      Integrable (fun ω ↦ ‖globalGrad gradf (netAvg (s_m ω).x)‖ ^ 2) μ_m ∧
        Integrable (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_m ω).x) μ_m :=
    fun m hΨm ↦ by
      dsimp only
      let μ_m := Measure.pi fun _ : Fin m ↦ ν
      let s_m := fun ω : Fin m → Ω ↦
        fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω m
      have hmf := measurable_fspdaStormHorizonState_fields (T := m) (α := α) (β := β) (η := η)
        (γ := γ) (a_x := a_x) (a_lam := a_lam) (A := A) hm_sg hm_mask s₀ m
      obtain ⟨_, hm_gg, hm_cons⟩ := measurable_fspdaStormObservables (a := a) (b := b) (c := c)
        (d_p := d_p) (e := e) (f_p := f_p) (g_p := g_p) (α := α) (η := η) (γ := γ) (A := A)
        (R := R) hsmooth hmf.1 hmf.2.1 hmf.2.2.1 hmf.2.2.2
      have hbd_int : ∀ {g : (Fin m → Ω) → ℝ} {κ : ℝ}, Measurable g → 0 < κ →
          (∀ ω, 0 ≤ g ω ∧ κ * g ω ≤ Ψ (s_m ω) + σ_term) → Integrable g μ_m :=
        fun {g κ} hmg hκ hle ↦ ((hΨm.add (integrable_const σ_term)).const_mul κ⁻¹).mono'
          hmg.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hle ω).1]
            exact (mul_le_mul_of_nonneg_left (hle ω).2 (inv_nonneg.mpr hκ.le)).trans_eq'
              (inv_mul_cancel_left₀ hκ.ne' _))
      refine ⟨hbd_int hm_gg (by positivity : 0 < α / 4) fun ω ↦ ⟨sq_nonneg _, ?_⟩,
        hbd_int hm_cons (by positivity : 0 < a * (γ * ρ_min / 8)) fun ω ↦
          ⟨matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _, ?_⟩⟩
      · have hc0 : 0 ≤ a * (γ * ρ_min / 8) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_m ω).x :=
          mul_nonneg (by positivity)
            (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)
        linarith [hstep_ineq (s_m ω), hstep_int_nn (s_m ω)]
      · linarith [hstep_ineq (s_m ω), hstep_int_nn (s_m ω),
          show 0 ≤ (α / 4) * ‖globalGrad gradf (netAvg (s_m ω).x)‖ ^ 2 by positivity]
  induction k with
  | zero =>
    simp only [fspdaStormHorizonState_zero]
    exact ⟨integrable_const _, integrable_const _, integrable_const _,
      by simp [integral_const, probReal_univ]⟩
  | succ k ih =>
    rcases ih with ⟨hΨ_k, hgg_k, hcons_k, htele_k⟩
    let μ_k := Measure.pi fun _ : Fin k ↦ ν
    let μ_k1 := Measure.pi fun _ : Fin (k + 1) ↦ ν
    let s_k := fun ω : Fin k → Ω ↦ fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω k
    let s_k1 := fun ω : Fin (k + 1) → Ω ↦
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω (k + 1)
    let f_fwd := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Ω) (Fin.last k)
    have mp_symm : MeasurePreserving f_fwd.symm (ν.prod μ_k) μ_k1 :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) (Fin.last k)).symm
    have he_eq : ∀ p : Ω × (Fin k → Ω), s_k1 (f_fwd.symm p) =
        fspdaStormStep α β η γ a_x a_lam stocGrad A (s_k p.2) p.1.1 (mask p.1.2) :=
      fun ⟨u, ω_k⟩ ↦ by
        have happ := f_fwd.apply_symm_apply (u, ω_k)
        have hlast : (f_fwd.symm (u, ω_k)) (Fin.last k) = u := congrArg Prod.fst happ
        have hcast : ∀ j : Fin k, (f_fwd.symm (u, ω_k)) j.castSucc = ω_k j := fun j ↦ by
          rw [← Fin.succAbove_last]; exact congrFun (congrArg Prod.snd happ) j
        have hpref := fspdaStormHorizonState_prefix_eq α β η γ a_x a_lam stocGrad mask A s₀
          (f_fwd.symm (u, ω_k)) ω_k (Nat.le_succ k) le_rfl (fun j hj ↦ hcast ⟨j, hj⟩)
        dsimp only [s_k1]
        rw [fspdaStormHorizonState_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_self k), hpref]
        have hidx : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hidx, hlast]
    have hmf1 := measurable_fspdaStormHorizonState_fields (T := k + 1) (α := α) (β := β) (η := η)
      (γ := γ) (a_x := a_x) (a_lam := a_lam) (A := A) hm_sg hm_mask s₀ (k + 1)
    have hm_Ψ1 : Measurable fun ω : Fin (k + 1) → Ω ↦ Ψ (s_k1 ω) :=
      ((measurable_fspdaStormObservables (a := a) (b := b) (c := c) (d_p := d_p) (e := e)
        (f_p := f_p) (g_p := g_p) (α := α) (η := η) (γ := γ) (A := A) (R := R) hsmooth
        hmf1.1 hmf1.2.1 hmf1.2.2.1 hmf1.2.2.2).1).sub measurable_const
    let G_prod : Ω × (Fin k → Ω) → ℝ := fun p ↦ Ψ (s_k1 (f_fwd.symm p))
    have hm_G : Measurable G_prod := hm_Ψ1.comp f_fwd.symm.measurable
    have hint_G : Integrable G_prod (ν.prod μ_k) := by
      refine (integrable_prod_iff' hm_G.aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun ω_k ↦ by simpa only [G_prod, he_eq] using hstep_int _, ?_⟩
      refine (hΨ_k.add (integrable_const σ_term)).mono'
        hm_G.aestronglyMeasurable.prod_swap.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun ω_k ↦ ?_)
      have hnorm_eq : (∫ u : Ω, ‖G_prod (u, ω_k)‖ ∂ν) =
          ∫ u : Ω, Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A (s_k ω_k) u.1 (mask u.2)) ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [G_prod]; rw [he_eq, Real.norm_of_nonneg (hΨ_nn _)])
      rw [hnorm_eq, Real.norm_of_nonneg (hstep_int_nn (s_k ω_k))]
      have hc0 : 0 ≤ a * (γ * ρ_min / 8) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_k ω_k).x :=
        mul_nonneg (by positivity)
          (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)
      have hsi := hstep_ineq (s_k ω_k)
      simp only [Pi.add_apply]; dsimp only [Ψ, R, K, σ_term, s_k] at hsi hc0 ⊢
      linarith [show 0 ≤ (α / 4) * ‖globalGrad gradf (netAvg (s_k ω_k).x)‖ ^ 2 by positivity]
    have hΨ_k1 : Integrable (fun ω : Fin (k + 1) → Ω ↦ Ψ (s_k1 ω)) μ_k1 :=
      (mp_symm.integrable_comp_emb f_fwd.symm.measurableEmbedding).mp hint_G
    obtain ⟨hgg_k1, hcons_k1⟩ := hobs_int (k + 1) hΨ_k1
    refine ⟨hΨ_k1, hgg_k1, hcons_k1, ?_⟩
    have hint_inner : Integrable (fun ω_k : Fin k → Ω ↦
        ∫ u : Ω, Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A (s_k ω_k) u.1 (mask u.2)) ∂ν)
        μ_k := by
      have heq_in : (fun ω_k : Fin k → Ω ↦ ∫ u : Ω, G_prod (u, ω_k) ∂ν) =
          fun ω_k ↦ ∫ u : Ω, Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A (s_k ω_k) u.1
            (mask u.2)) ∂ν := funext fun _ ↦ by simp only [G_prod, he_eq]
      rw [← heq_in]; exact hint_G.integral_prod_right
    have hint_eq : (∫ ω, Ψ (s_k1 ω) ∂μ_k1) =
        ∫ ω_k, (∫ u : Ω, Ψ (fspdaStormStep α β η γ a_x a_lam stocGrad A (s_k ω_k) u.1
          (mask u.2)) ∂ν) ∂μ_k := by
      rw [← mp_symm.integral_comp' (fun ω ↦ Ψ (s_k1 ω))]
      change ∫ p, G_prod p ∂(ν.prod μ_k) = _; rw [integral_prod_symm G_prod hint_G]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp only [G_prod, he_eq])
    have hint_step := integral_mono
      ((hint_inner.add (hgg_k.const_mul (α / 4))).add (hcons_k.const_mul (a * (γ * ρ_min / 8))))
      (hΨ_k.add (integrable_const σ_term)) fun ω_k ↦ hstep_ineq (s_k ω_k)
    simp only [Pi.add_apply] at hint_step
    rw [integral_add (by exact hint_inner.add (hgg_k.const_mul (α / 4)))
        (hcons_k.const_mul (a * (γ * ρ_min / 8))),
      integral_add hint_inner (hgg_k.const_mul (α / 4)), integral_const_mul, integral_const_mul,
      integral_add hΨ_k (integrable_const σ_term), integral_const, probReal_univ, smul_eq_mul,
      one_mul, ← hint_eq] at hint_step
    dsimp only [Ψ, R, K, ν, σ_term, μ_k, μ_k1, s_k, s_k1] at hint_step ⊢
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; push_cast; linarith

/-- Measurability, integrability, and prefix-projection expectation identity on the full horizon
product measure `Measure.pi fun _ : Fin T ↦ (Measure.pi P_i).prod P_a` at step `t : Fin T`. -/
theorem fspdaStorm_horizon_observables {n d T : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {L L_s f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hgvar : HasBoundedGraphVar P_a mask A σ_A)
    (hsamp : HasSampleSmoothness P_i L_s stocGrad) (hn : 0 < n)
    (hreg : IsFspdaStormStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A
      a b c d_p e f_p g_p α β η γ a_x a_lam) (s₀ : FspdaStormState E n d) (t : Fin T) :
    let ν := (Measure.pi P_i).prod P_a; let K := consensusMat n d
    let μ_T := Measure.pi fun _ : Fin T ↦ ν; let μ_t := Measure.pi fun _ : Fin t.val ↦ ν
    let s_T := fun ω : Fin T → ((∀ i, Ξ_i i) × Ξ_a) ↦
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω t.val
    let s_t := fun ω : Fin t.val → ((∀ i, Ξ_i i) × Ξ_a) ↦
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω t.val
    (Measurable fun ω ↦ ‖globalGrad gradf (netAvg (s_T ω).x)‖ ^ 2) ∧
    (Measurable fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_T ω).x) ∧
    Integrable (fun ω ↦ ‖globalGrad gradf (netAvg (s_T ω).x)‖ ^ 2) μ_T ∧
    Integrable (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_T ω).x) μ_T ∧
    (∫ ω, ‖globalGrad gradf (netAvg (s_T ω).x)‖ ^ 2 ∂μ_T) =
      (∫ ω, ‖globalGrad gradf (netAvg (s_t ω).x)‖ ^ 2 ∂μ_t) ∧
    (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_T ω).x ∂μ_T) =
      (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).x ∂μ_t) := by
  dsimp only
  let Ω := (∀ i, Ξ_i i) × Ξ_a; let ν : Measure Ω := (Measure.pi P_i).prod P_a
  let R := expectedMask P_a mask; let K := consensusMat n d
  have hm_mask : Measurable mask := (isRandomMask_iff.mp (hasBoundedGraphVar_iff.mp hgvar).1).1
  have hm_sg : ∀ i, Measurable (Function.uncurry (stocGrad i)) := (hasBoundedGradVar_iff.mp hvar).1
  have ht_le : t.val ≤ T := t.isLt.le
  let proj := fun ω : Fin T → Ω ↦ fun j : Fin t.val ↦ ω ⟨j.val, j.isLt.trans_le ht_le⟩
  have mp_proj := measurePreserving_prefixProj ν t.val T ht_le
  have hmf_T := measurable_fspdaStormHorizonState_fields (T := T) (α := α) (β := β) (η := η)
    (γ := γ) (a_x := a_x) (a_lam := a_lam) (A := A) hm_sg hm_mask s₀ t.val
  obtain ⟨_, hm_gg_T, hm_cons_T⟩ := measurable_fspdaStormObservables (a := a) (b := b) (c := c)
    (d_p := d_p) (e := e) (f_p := f_p) (g_p := g_p) (α := α) (η := η) (γ := γ) (A := A) (R := R)
    hsmooth hmf_T.1 hmf_T.2.1 hmf_T.2.2.1 hmf_T.2.2.2
  obtain ⟨_, hgg_t, hcons_t, _⟩ :=
    fspdaStorm_prefix_telescope hsmooth hspec hvar hgvar hsamp hn hreg s₀ t.val
  have hpref_eq : ∀ ω : Fin T → Ω,
      fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω t.val =
        fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ (proj ω) t.val := fun ω ↦
    fspdaStormHorizonState_prefix_eq α β η γ a_x a_lam stocGrad mask A s₀ ω (proj ω)
      ht_le le_rfl (fun _ _ ↦ rfl)
  have hgg_fn : (fun ω : Fin T → Ω ↦ ‖globalGrad gradf (netAvg
      (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω t.val).x)‖ ^ 2) =
      (fun ω : Fin t.val → Ω ↦ ‖globalGrad gradf (netAvg
        (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω t.val).x)‖ ^ 2) ∘ proj :=
    funext fun ω ↦ by dsimp only [Function.comp_apply]; rw [hpref_eq ω]
  have hcons_fn : (fun ω : Fin T → Ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
      (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω t.val).x) =
      (fun ω : Fin t.val → Ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
        (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ ω t.val).x) ∘ proj :=
    funext fun ω ↦ by dsimp only [Function.comp_apply]; rw [hpref_eq ω]
  refine ⟨hm_gg_T, hm_cons_T, hgg_fn ▸ mp_proj.integrable_comp_of_integrable hgg_t,
    hcons_fn ▸ mp_proj.integrable_comp_of_integrable hcons_t, ?_, ?_⟩
  · rw [hgg_fn]; exact (mp_proj.map_eq ▸ MeasureTheory.integral_map
      mp_proj.measurable.aemeasurable (mp_proj.map_eq.symm ▸ hgg_t.aestronglyMeasurable)).symm
  · rw [hcons_fn]; exact (mp_proj.map_eq ▸ MeasureTheory.integral_map
      mp_proj.measurable.aemeasurable (mp_proj.map_eq.symm ▸ hcons_t.aestronglyMeasurable)).symm

end Papers.arxiv_2410_18774

end
