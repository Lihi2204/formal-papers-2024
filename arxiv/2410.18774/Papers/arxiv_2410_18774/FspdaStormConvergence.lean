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

public import Papers.arxiv_2410_18774.FspdaStormTelescope
public import Papers.arxiv_2410_18774.FspdaStormScaling
public import Papers.arxiv_2410_18774.RandomGraph

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Horizon and $\mathcal{O}(T^{-2/3})$ Convergence of `FSPDA-STORM`

This module establishes the finite-horizon random-stopping convergence guarantees and explicit
$\mathcal{O}(T^{-2/3})$ stationarity and consensus rates of `FSPDA-STORM` in `arXiv:2410.18774`
under standard Lean axioms:
1. Main finite-horizon random-stopping convergence (`fspdaStorm_main_convergence`) over the joint
   product law `(Measure.pi fun _ : Fin T ↦ (Measure.pi P_i).prod P_a).prod (uniformOn Set.univ)`.
2. Canonical consensual stationary-dual initialization (`fspdaStormInitState`), where the initial
   Lyapunov potential equals the horizon-independent value `globalObj f z₀`
   (`fspdaStormPointPotential_initState`), yielding the explicit $\mathcal{O}(T^{-2/3})$ rate
   (`fspdaStorm_rate_two_thirds`) with asymptotic constants independent of `Ξ_i, Ξ_a, E, P_i, P_a,
   f, σ, z₀, T` and explicit `(sbar ^ (2/3), n * ρ_min⁻¹)` scaling.
3. End-to-end non-degenerate instantiation (`fspdaStorm_complete_bernoulli_convergence`) on the
   heterogeneous complete-graph Bernoulli network problem from `RandomGraph.lean`.

## Main declarations
- `fspdaStorm_main_convergence`: finite-horizon random-stopping stationarity and consensus bounds.
- `fspdaStormInitState`, `fspdaStormPointPotential_initState`, `fspdaStorm_rate_two_thirds`.
- `fspdaStorm_complete_bernoulli_convergence`: non-vacuous end-to-end convergence witness.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 3: main variance-reduced convergence theorem (`\label{thm:main_vr}`, lines 609–617)
  and $\mathcal{O}(T^{-2/3})$ rate
  (`\label{eq:storm_rate}`, lines 620–625).
- Appendix D: telescoping of the `FSPDA-STORM` Lyapunov descent inequality and step-size
  substitution (`\label{eq:ss_choice_storm_start}`–`\label{eq:ss_choice_storm_end}`,
  lines 1909–1936).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Joint Random-Stopping Expectation and Main Finite-Horizon Convergence -/

private theorem integrable_and_integral_joint_uniformFin {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : ℕ} {g : X × Fin T → ℝ}
    (hm : ∀ t : Fin T, Measurable fun ω : X ↦ g (ω, t))
    (hint : ∀ t : Fin T, Integrable (fun ω : X ↦ g (ω, t)) μ) :
    let μ_joint := μ.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))
    Integrable g μ_joint ∧
      (∫ p, g p ∂μ_joint) = (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, g (ω, t) ∂μ := by
  dsimp only; let ν_T := ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))
  have hm_joint : Measurable g := by
    have heq : g = fun p : X × Fin T ↦ ∑ s : Fin T, if p.2 = s then g (p.1, s) else 0 := by
      ext ⟨ω, t⟩; simp
    rw [heq]; refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    exact Measurable.ite (measurable_snd (MeasurableSet.singleton s)) ((hm s).comp measurable_fst)
      measurable_const
  have hint_joint : Integrable g (μ.prod ν_T) :=
    (integrable_prod_iff' hm_joint.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hint, Integrable.of_finite⟩
  exact ⟨hint_joint, by rw [integral_prod_symm g hint_joint, integral_uniformOn_univ_fin,
    smul_eq_mul]⟩

/-- Main finite-horizon random-stopping convergence bound for `FSPDA-STORM`: for any `0 < T` and
step-size/Lyapunov parameters satisfying `IsFspdaStormStepRegime`, both the squared global gradient
norm at the network average and the consensus error are integrable on the joint product law
`(Measure.pi fun _ : Fin T ↦ (Measure.pi P_i).prod P_a).prod (uniformOn Set.univ)` and satisfy the
telescoped $\mathcal{O}(1/T) + \mathcal{O}(a_x^2 \bar{\sigma}^2)$ upper bounds. -/
theorem fspdaStorm_main_convergence {n d T : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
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
    (hsamp : HasSampleSmoothness P_i L_s stocGrad) (hn : 0 < n) (hT : 0 < T)
    (hreg : IsFspdaStormStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A
      a b c d_p e f_p g_p α β η γ a_x a_lam) (s₀ : FspdaStormState E n d) :
    let R := expectedMask P_a mask
    let μ_traj := Measure.pi fun _ : Fin T ↦ (Measure.pi P_i).prod P_a
    let μ_joint := μ_traj.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))
    let Δ₀ := fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s₀ - f_star
    let σ_term := (e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ))) * avgVar σ
    let x_stop := fun p : (Fin T → ((∀ i, Ξ_i i) × Ξ_a)) × Fin T ↦
      (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ p.1 p.2.val).x
    Integrable (fun p ↦ ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2) μ_joint ∧
    Integrable (fun p ↦ ∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2) μ_joint ∧
    (∫ p, ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2 ∂μ_joint) ≤
      (4 / α) * (Δ₀ / (T : ℝ) + σ_term) ∧
    (∫ p, (∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2) ∂μ_joint) ≤
      (8 / (a * γ * ρ_min)) * (Δ₀ / (T : ℝ) + σ_term) := by
  dsimp only
  let Ω := (∀ i, Ξ_i i) × Ξ_a; let ν : Measure Ω := (Measure.pi P_i).prod P_a
  let R := expectedMask P_a mask; let K := consensusMat n d
  let μ_T := Measure.pi fun _ : Fin T ↦ ν
  let traj := fspdaStormHorizonState (T := T) α β η γ a_x a_lam stocGrad mask A s₀
  rcases isFspdaStormStepRegime_iff.mp hreg with ⟨ha, hb, _, hd_p, he, hf_p, hg_p, hα, _, _, _, _,
    _, hγ, _, _, _, _, _, _, _, hdom, _⟩
  have hρ_min : 0 < ρ_min := hspec.1; have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlift := fspdaStorm_horizon_observables (T := T) hsmooth hspec hvar hgvar hsamp hn hreg s₀
  obtain ⟨hint_gg_joint, heq_gg_joint⟩ := integrable_and_integral_joint_uniformFin (μ := μ_T)
    (g := fun p : (Fin T → Ω) × Fin T ↦ ‖globalGrad gradf (netAvg (traj p.1 p.2.val).x)‖ ^ 2)
    (fun t ↦ (hlift t).1) (fun t ↦ (hlift t).2.2.1)
  have hcons_sum_eq : (fun p : (Fin T → Ω) × Fin T ↦
      ∑ i : Fin n, ‖agentBlock (traj p.1 p.2.val).x i - netAvg (traj p.1 p.2.val).x‖ ^ 2) =
      fun p ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (traj p.1 p.2.val).x :=
    funext fun _ ↦ (weightedNormSq_consensusMat_eq_sum hn _).symm
  obtain ⟨hint_cons_joint, heq_cons_joint⟩ := integrable_and_integral_joint_uniformFin
    (μ := μ_T)
    (g := fun p : (Fin T → Ω) × Fin T ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (traj p.1 p.2.val).x)
    (fun t ↦ (hlift t).2.1) (fun t ↦ (hlift t).2.2.2.1)
  obtain ⟨_, _, _, htele_T⟩ :=
    fspdaStorm_prefix_telescope hsmooth hspec hvar hgvar hsamp hn hreg s₀ T
  have hΨ_T_nn : 0 ≤ ∫ ω, (fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R
      (traj ω T) - f_star) ∂μ_T :=
    integral_nonneg (f := fun ω : Fin T → Ω ↦
      fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R (traj ω T) - f_star)
      fun _ ↦ sub_nonneg.mpr
        (le_fspdaStormPointPotential hsmooth hspec hn ha hb.le hd_p he.le hf_p.le hg_p.le hdom _)
  let S_gg := ∑ t : Fin T, ∫ ω, ‖globalGrad gradf (netAvg (traj ω t.val).x)‖ ^ 2 ∂μ_T
  let S_cons := ∑ t : Fin T,
    ∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (traj ω t.val).x ∂μ_T
  let B_rhs := (fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s₀ - f_star) +
    (T : ℝ) * ((e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ))) * avgVar σ)
  have hsum_split : (α / 4) * S_gg + a * (γ * ρ_min / 8) * S_cons ≤ B_rhs := by
    dsimp only [S_gg, S_cons, B_rhs]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum_eq : (∑ t : Fin T,
        ((α / 4) * (∫ ω, ‖globalGrad gradf (netAvg (traj ω t.val).x)‖ ^ 2 ∂μ_T) +
          a * (γ * ρ_min / 8) *
            (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (traj ω t.val).x ∂μ_T))) =
        _ :=
      Finset.sum_congr rfl fun t _ ↦ by rw [(hlift t).2.2.2.2.1, (hlift t).2.2.2.2.2]
    rw [hsum_eq]; dsimp only [R, K, ν, μ_T, traj] at hΨ_T_nn ⊢; linarith
  have hgg_nn : 0 ≤ S_gg := Finset.sum_nonneg fun _ _ ↦ integral_nonneg
    (f := fun ω : Fin T → Ω ↦ ‖globalGrad gradf (netAvg (traj ω _).x)‖ ^ 2) fun _ ↦ sq_nonneg _
  have hcons_nn : 0 ≤ S_cons := Finset.sum_nonneg fun _ _ ↦ integral_nonneg
    (f := fun ω : Fin T → Ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (traj ω _).x)
    fun _ ↦ matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _
  have hcons_int_joint : Integrable (fun p : (Fin T → Ω) × Fin T ↦
      ∑ i : Fin n, ‖agentBlock (traj p.1 p.2.val).x i - netAvg (traj p.1 p.2.val).x‖ ^ 2)
      (μ_T.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) :=
    hcons_sum_eq ▸ hint_cons_joint
  have hcons_eq_joint : (∫ p, (∑ i : Fin n, ‖agentBlock (traj p.1 p.2.val).x i -
      netAvg (traj p.1 p.2.val).x‖ ^ 2)
      ∂(μ_T.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))) = (T : ℝ)⁻¹ * S_cons := by
    rw [hcons_sum_eq, heq_cons_joint]
  have hgg_eq_joint : (∫ p, ‖globalGrad gradf (netAvg (traj p.1 p.2.val).x)‖ ^ 2
      ∂(μ_T.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))) = (T : ℝ)⁻¹ * S_gg :=
    heq_gg_joint
  dsimp only [traj, μ_T, ν] at hint_gg_joint hcons_int_joint hgg_eq_joint hcons_eq_joint
  refine ⟨hint_gg_joint, hcons_int_joint, ?_, ?_⟩
  · rw [hgg_eq_joint]
    have h1 : (α / 4) * S_gg ≤ B_rhs := by
      linarith [mul_nonneg (by positivity : 0 ≤ a * (γ * ρ_min / 8)) hcons_nn]
    dsimp only [B_rhs, R] at h1
    convert mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (4 / α) * (T : ℝ)⁻¹) using 1 <;>
      field_simp [hα.ne', hT_pos.ne']
  · rw [hcons_eq_joint]
    have h1 : a * (γ * ρ_min / 8) * S_cons ≤ B_rhs := by
      linarith [mul_nonneg (by positivity : 0 ≤ α / 4) hgg_nn]
    dsimp only [B_rhs, R] at h1
    convert mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ (8 / (a * γ * ρ_min)) * (T : ℝ)⁻¹) using 1 <;>
      field_simp [ha.ne', hγ.ne', hρ_min.ne', hT_pos.ne']

/-! ### 2. Stationary-Dual Initialization and $\mathcal{O}(T^{-2/3})$ Convergence Rate -/

/-- Canonical consensual stationary-dual initial state for `FSPDA-STORM` seeded at
`z₀ : EuclideanSpace ℝ (Fin d)`: all agents start at `z₀` with primal momentum
`oneTensor n (globalGrad gradf z₀)`, zero dual momentum, and stationary dual variable aligning
`dualTrackVec` and `lagPrimalGrad` with the consensual initial state. -/
def fspdaStormInitState {E : Type*} [Fintype E] {n d : ℕ} (α η : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) : FspdaStormState E n d where
  x := oneTensor n z₀
  lam := (α / η) • (R * A * lapPinv A R).toEuclideanLin
    (oneTensor n (globalGrad gradf z₀) - stackedGrad gradf (oneTensor n z₀))
  mx := oneTensor n (globalGrad gradf z₀)
  mlam := 0

/-- Primal field of `fspdaStormInitState`. -/
@[simp] theorem fspdaStormInitState_x {E : Type*} [Fintype E] {n d : ℕ} (α η : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    (fspdaStormInitState α η gradf A R z₀).x = oneTensor n z₀ := rfl

/-- Dual field of `fspdaStormInitState`. -/
@[simp] theorem fspdaStormInitState_lam {E : Type*} [Fintype E] {n d : ℕ}
    (α η : ℝ) (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    (fspdaStormInitState α η gradf A R z₀).lam =
      (α / η) • (R * A * lapPinv A R).toEuclideanLin
        (oneTensor n (globalGrad gradf z₀) - stackedGrad gradf (oneTensor n z₀)) := rfl

/-- Primal momentum field of `fspdaStormInitState`. -/
@[simp] theorem fspdaStormInitState_mx {E : Type*} [Fintype E] {n d : ℕ}
    (α η : ℝ) (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    (fspdaStormInitState α η gradf A R z₀).mx = oneTensor n (globalGrad gradf z₀) := rfl

/-- Dual momentum field of `fspdaStormInitState`. -/
@[simp] theorem fspdaStormInitState_mlam {E : Type*} [Fintype E] {n d : ℕ}
    (α η : ℝ) (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    (fspdaStormInitState α η gradf A R z₀).mlam = 0 := rfl

/-- At `fspdaStormInitState α η gradf A R z₀`, all six consensus, dual-tracking, cross, and
momentum-tracking terms in `fspdaStormPointPotential` vanish identically, so the initial potential
equals the horizon-independent objective value `globalObj f z₀`. -/
theorem fspdaStormPointPotential_initState {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {ρ_min ρ_max bar_ρ_min bar_ρ_max a b c d_p e f_p g_p α η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (hn : 0 < n) (hα : α ≠ 0) (hη : η ≠ 0) (z₀ : EuclideanSpace ℝ (Fin d)) :
    fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R
      (fspdaStormInitState α η gradf A R z₀) = globalObj f z₀ := by
  let w := oneTensor n (globalGrad gradf z₀) - stackedGrad gradf (oneTensor n z₀)
  have hw_avg : netAvg w = 0 := by
    dsimp only [w]; rw [netAvg_sub, netAvg_oneTensor hn, netAvg_stackedGrad_oneTensor, sub_self]
  have hAt_lam : Aᵀ.toEuclideanLin (fspdaStormInitState α η gradf A R z₀).lam = (α / η) • w := by
    rw [fspdaStormInitState_lam, map_smul, ← toEuclideanLin_mul]
    have hmul : Aᵀ * (R * A * lapPinv A R) = consensusMat n d := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hspec.lap_mul_lapPinv]
    rw [hmul, toEuclideanLin_consensusMat_eq_self_of_netAvg_eq_zero hn hw_avg]
  have hv_eq : dualTrackVec α η gradf A (fspdaStormInitState α η gradf A R z₀).x
      (fspdaStormInitState α η gradf A R z₀).lam =
      (α / η) • oneTensor n (globalGrad gradf z₀) := by
    rw [dualTrackVec_def, fspdaStormInitState_x, netAvg_oneTensor hn, hAt_lam]
    dsimp only [w]; rw [smul_sub, sub_add_cancel]
  have hlap_one : ∀ u : EuclideanSpace ℝ (Fin d),
      (lapPinv A R).toEuclideanLin (oneTensor n u) = 0 := fun u ↦ by
    rw [← hspec.lapPinv_mul_consensusMat, toEuclideanLin_mul, toEuclideanLin_consensusMat_oneTensor,
      map_zero]
  have hK_x : (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
      (oneTensor n z₀) = 0 := by
    rw [matWeightedNormSq_eq_inner, toEuclideanLin_consensusMat_oneTensor, inner_zero_right]
  have hW_v :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (b • lapPinv A R + c • consensusMat n d)).weightedNormSq
        ((α / η) • oneTensor n (globalGrad gradf z₀)) = 0 := by
    rw [matWeightedNormSq_add_mat, matWeightedNormSq_smul_mat, matWeightedNormSq_smul_mat,
      ContinuousLinearMap.weightedNormSq_smul, ContinuousLinearMap.weightedNormSq_smul,
      matWeightedNormSq_eq_inner, matWeightedNormSq_eq_inner, hlap_one,
      toEuclideanLin_consensusMat_oneTensor, inner_zero_right]
    simp only [mul_zero, add_zero]
  have hcross : (consensusMat n d).weightedInner (oneTensor n z₀)
      ((α / η) • oneTensor n (globalGrad gradf z₀)) = 0 := by
    rw [Matrix.weightedInner_def, map_smul, toEuclideanLin_consensusMat_oneTensor, smul_zero,
      inner_zero_right]
  have hlpg : lagPrimalGrad α η γ gradf A R (fspdaStormInitState α η gradf A R z₀).x
      (fspdaStormInitState α η gradf A R z₀).lam = oneTensor n (globalGrad gradf z₀) := by
    rw [lagPrimalGrad_def, hAt_lam, fspdaStormInitState_x, smul_smul,
      div_mul_div_cancel₀ hα, div_self hη, one_smul, toEuclideanLin_mul,
      hspec.map_oneTensor_eq_zero, map_zero, smul_zero, add_zero]
    dsimp only [w]; abel
  rw [fspdaStormPointPotential_def, hv_eq, hlpg]
  simp only [fspdaStormInitState_x, fspdaStormInitState_mx, fspdaStormInitState_mlam,
    netAvg_oneTensor hn, netAvgMom_def, netAvg_stackedGrad_oneTensor, hK_x, hW_v, hcross,
    map_zero, toEuclideanLin_mul, hspec.map_oneTensor_eq_zero, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]

/-- Explicit $\mathcal{O}(T^{-2/3})$ convergence rate of `FSPDA-STORM`: for fixed problem
parameters `(n, d, L, L_s, ρ_min, ρ_max, bar_ρ_max, σ_A, sbar)` with `0 < n`, `0 ≤ L`,
`0 < ρ_min ≤ ρ_max`, `0 ≤ σ_A`, and `0 < sbar`, there exist uniform scaling constants, a horizon
threshold `T₀ ≥ 1`, and positive constants `C_grad, C_cons > 0` (independent of sample spaces,
objectives, noise realizations with `avgVar σ ≤ sbar ^ 2`, initialization `z₀`, and horizon
`T ≥ T₀`) achieving the explicit $\mathcal{O}((\bar{\sigma}^{2/3} \Delta_0 + \bar{\sigma}^{2/3})
/ T^{2/3})$ stationarity rate and $\mathcal{O}((n \rho_{\min}^{-1})(\Delta_0 +
\bar{\sigma}^{-2/3}) / T^{2/3})$ consensus rate. -/
theorem fspdaStorm_rate_two_thirds.{u₁, u₂, u₃}
    {n d : ℕ} {L L_s ρ_min ρ_max bar_ρ_max σ_A sbar : ℝ}
    (hn : 0 < n) (hL : 0 ≤ L) (hρ_min : 0 < ρ_min) (hρ_le : ρ_min ≤ ρ_max) (hσ_A : 0 ≤ σ_A)
    (hsbar : 0 < sbar) :
    ∃ (c_γ c_α c_alam c_η c_β c_ax : ℝ) (T₀ : ℕ) (C_grad C_cons : ℝ),
      0 < c_γ ∧ 0 < c_α ∧ 0 < c_alam ∧ 0 < c_η ∧ 0 < c_β ∧ 0 < c_ax ∧
      1 ≤ T₀ ∧ 0 < C_grad ∧ 0 < C_cons ∧
      ∀ {Ξ_i : Fin n → Type u₁} {Ξ_a : Type u₂} {E : Type u₃}
        [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
        {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
        {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
        {f_star bar_ρ_min : ℝ}
        {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
        {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
        {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ},
        IsSmoothLowerBounded L f_star f gradf →
        HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask) →
        HasBoundedGradVar P_i gradf stocGrad σ →
        HasBoundedGraphVar P_a mask A σ_A →
        HasSampleSmoothness P_i L_s stocGrad →
        avgVar σ ≤ sbar ^ 2 →
        ∀ (z₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ), T₀ ≤ T →
          let s : ℝ := (T : ℝ) ^ (1 / 3 : ℝ)
          let α := c_α / (sbar ^ (2 / 3 : ℝ) * s)
          let β := c_β / ((n : ℝ) * s ^ 2)
          let η := c_η * (n : ℝ)
          let γ := c_γ / s
          let a_x := c_ax / (sbar ^ (4 / 3 : ℝ) * s ^ 2)
          let a_lam := c_alam / s
          let s₀ := fspdaStormInitState α η gradf A (expectedMask P_a mask) z₀
          let μ_traj := Measure.pi fun _ : Fin T ↦ (Measure.pi P_i).prod P_a
          let μ_joint := μ_traj.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))
          let x_stop := fun p : (Fin T → ((∀ i, Ξ_i i) × Ξ_a)) × Fin T ↦
            (fspdaStormHorizonState α β η γ a_x a_lam stocGrad mask A s₀ p.1 p.2.val).x
          let Δ₀ := globalObj f z₀ - f_star
          Integrable (fun p ↦ ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2) μ_joint ∧
          Integrable (fun p ↦ ∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2)
            μ_joint ∧
          (∫ p, ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2 ∂μ_joint) ≤
            ((4 / c_α) * sbar ^ (2 / 3 : ℝ) * Δ₀ + C_grad * (1 + sbar ^ (2 / 3 : ℝ))) /
              (T : ℝ) ^ (2 / 3 : ℝ) ∧
          (∫ p, (∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2) ∂μ_joint) ≤
            ((n : ℝ) * ρ_min⁻¹) * ((8 / c_γ) * Δ₀ + C_cons * (1 + sbar ^ (-2 / 3 : ℝ))) /
              (T : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨c_γ, c_α, c_alam, c_η, c_β, c_ax, c_d, c_e, c_f, c_g, T₀,
    hcγ, hcα, hcalam, hcη, hcβ, hcax, _, hce, hcf, _, hT₀, hscale⟩ :=
    exists_isFspdaStormStepRegime_scaling (L_s := L_s) (bar_ρ_max := bar_ρ_max)
      hn hL hρ_min hρ_le hσ_A hsbar
  let C_grad : ℝ := 8 * c_e * c_ax ^ 2 / c_α + 16 * c_f * c_ax ^ 2 / c_α
  let C_cons : ℝ := 16 * c_e * c_ax ^ 2 / c_γ + 32 * c_f * c_ax ^ 2 / c_γ
  refine ⟨c_γ, c_α, c_alam, c_η, c_β, c_ax, T₀, C_grad, C_cons,
    hcγ, hcα, hcalam, hcη, hcβ, hcax, hT₀, by dsimp only [C_grad]; positivity,
    by dsimp only [C_cons]; positivity, ?_⟩
  intro Ξ_i Ξ_a E _ _ _ _ P_i _ P_a _ f_star bar_ρ_min f gradf stocGrad σ mask A
    hsmooth hspec hvar hgvar hsamp havg z₀ T hT
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hT_pos_nat : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos_nat
  let s : ℝ := (T : ℝ) ^ (1 / 3 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hT_pos _
  have hs_cube : s ^ 3 = (T : ℝ) := by
    dsimp only [s]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hT_pos.le]; norm_num
  have hs_sq : s ^ 2 = (T : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [s]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]; norm_num
  let σ_p : ℝ := sbar ^ (2 / 3 : ℝ)
  have hσp : 0 < σ_p := Real.rpow_pos_of_pos hsbar _
  have hσp_sq : sbar ^ (4 / 3 : ℝ) = σ_p ^ 2 := by
    dsimp only [σ_p]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsbar.le]; norm_num
  have hσp_cube : sbar ^ 2 = σ_p ^ 3 := by
    dsimp only [σ_p]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hsbar.le]; norm_num
  have hσn_eq : σ_p⁻¹ = sbar ^ (-2 / 3 : ℝ) := by
    dsimp only [σ_p]; rw [← Real.rpow_neg hsbar.le]; norm_num
  let a : ℝ := (n : ℝ)⁻¹; let γ := c_γ / s; let α := c_α / (σ_p * s)
  let a_lam := c_alam / s; let η := c_η * (n : ℝ); let β := c_β / ((n : ℝ) * s ^ 2)
  let a_x := c_ax / (sbar ^ (4 / 3 : ℝ) * s ^ 2); let d_p := c_d * s
  let e := c_e * σ_p * s; let f_p := c_f * s / (n : ℝ); let g_p := c_g * s / (n : ℝ)
  let b := a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min))
  let c := (d_p * (γ + η * β) - 2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) / (2 * β)
  let s₀ := fspdaStormInitState α η gradf A (expectedMask P_a mask) z₀
  obtain ⟨hint_gg, hint_cons, hbd_gg, hbd_cons⟩ :=
    fspdaStorm_main_convergence hsmooth hspec hvar hgvar hsamp hn hT_pos_nat (hscale T hT) s₀
  have hpot_init : fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A
      (expectedMask P_a mask) s₀ = globalObj f z₀ :=
    fspdaStormPointPotential_initState hspec hn (by dsimp only [α]; positivity)
      (by dsimp only [η]; positivity) z₀
  let Δ₀ := globalObj f z₀ - f_star
  have hσ_term_le : (e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ))) * avgVar σ ≤
      (2 * c_e * c_ax ^ 2 + 4 * c_f * c_ax ^ 2 / σ_p) / s ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left havg
      (by dsimp only [e, f_p, a_x]; positivity :
        0 ≤ e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ)))
    refine h1.trans_eq ?_
    dsimp only [e, f_p, a_x]; rw [hσp_sq, hσp_cube]
    field_simp [hs_pos.ne', hσp.ne', hn_pos.ne']
  rw [hpot_init] at hbd_gg hbd_cons
  refine ⟨hint_gg, hint_cons, hbd_gg.trans ?_, hbd_cons.trans ?_⟩
  · have hstep1 : (4 / α) * (Δ₀ / (T : ℝ) +
        (e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ))) * avgVar σ) ≤
        (4 / α) * (Δ₀ / s ^ 3 + (2 * c_e * c_ax ^ 2 + 4 * c_f * c_ax ^ 2 / σ_p) / s ^ 3) := by
      rw [← hs_cube]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hσ_term_le)
        (by dsimp only [α]; positivity)
    have hstep2 : (4 / α) * (Δ₀ / s ^ 3 +
          (2 * c_e * c_ax ^ 2 + 4 * c_f * c_ax ^ 2 / σ_p) / s ^ 3) =
        ((4 / c_α) * σ_p * Δ₀ +
          ((8 * c_e * c_ax ^ 2 / c_α) * σ_p + 16 * c_f * c_ax ^ 2 / c_α)) /
          (T : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← hs_sq]; dsimp only [α]; field_simp [hcα.ne', hσp.ne', hs_pos.ne']; ring
    have hstep3 : (8 * c_e * c_ax ^ 2 / c_α) * σ_p + 16 * c_f * c_ax ^ 2 / c_α ≤
        C_grad * (1 + σ_p) := by
      dsimp only [C_grad]
      have hnn1 : 0 ≤ (8 * c_e * c_ax ^ 2 / c_α) := by positivity
      have hnn2 : 0 ≤ (16 * c_f * c_ax ^ 2 / c_α) * σ_p := by positivity
      linarith only [hnn1, hnn2, show (8 * c_e * c_ax ^ 2 / c_α + 16 * c_f * c_ax ^ 2 / c_α) *
        (1 + σ_p) = ((8 * c_e * c_ax ^ 2 / c_α) * σ_p + 16 * c_f * c_ax ^ 2 / c_α) +
        (8 * c_e * c_ax ^ 2 / c_α) + (16 * c_f * c_ax ^ 2 / c_α) * σ_p by ring]
    exact hstep1.trans ((hstep2 ▸ div_le_div_of_nonneg_right (add_le_add le_rfl hstep3)
      (Real.rpow_nonneg hT_pos.le _)))
  · have hstep1 : (8 / (a * γ * ρ_min)) * (Δ₀ / (T : ℝ) +
        (e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ))) * avgVar σ) ≤
        (8 / (a * γ * ρ_min)) *
          (Δ₀ / s ^ 3 + (2 * c_e * c_ax ^ 2 + 4 * c_f * c_ax ^ 2 / σ_p) / s ^ 3) := by
      rw [← hs_cube]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hσ_term_le)
        (by dsimp only [a, γ]; positivity)
    have hstep2 : (8 / (a * γ * ρ_min)) * (Δ₀ / s ^ 3 +
          (2 * c_e * c_ax ^ 2 + 4 * c_f * c_ax ^ 2 / σ_p) / s ^ 3) =
        ((n : ℝ) * ρ_min⁻¹) * ((8 / c_γ) * Δ₀ +
          (16 * c_e * c_ax ^ 2 / c_γ + (32 * c_f * c_ax ^ 2 / c_γ) * sbar ^ (-2 / 3 : ℝ))) /
          (T : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← hs_sq, ← hσn_eq]; dsimp only [a, γ]
      field_simp [hn_pos.ne', hcγ.ne', hρ_min.ne', hs_pos.ne', hσp.ne']; ring
    have hstep3 : 16 * c_e * c_ax ^ 2 / c_γ + (32 * c_f * c_ax ^ 2 / c_γ) * sbar ^ (-2 / 3 : ℝ) ≤
        C_cons * (1 + sbar ^ (-2 / 3 : ℝ)) := by
      dsimp only [C_cons]
      have hσn_nn : 0 ≤ sbar ^ (-2 / 3 : ℝ) := Real.rpow_nonneg hsbar.le _
      have hnn1 : 0 ≤ (16 * c_e * c_ax ^ 2 / c_γ) * sbar ^ (-2 / 3 : ℝ) := by positivity
      have hnn2 : 0 ≤ 32 * c_f * c_ax ^ 2 / c_γ := by positivity
      linarith only [hnn1, hnn2, show (16 * c_e * c_ax ^ 2 / c_γ + 32 * c_f * c_ax ^ 2 / c_γ) *
        (1 + sbar ^ (-2 / 3 : ℝ)) = (16 * c_e * c_ax ^ 2 / c_γ + (32 * c_f * c_ax ^ 2 / c_γ) *
        sbar ^ (-2 / 3 : ℝ)) + (16 * c_e * c_ax ^ 2 / c_γ) * sbar ^ (-2 / 3 : ℝ) +
        32 * c_f * c_ax ^ 2 / c_γ by ring]
    exact hstep1.trans (hstep2 ▸ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hstep3) (by positivity))
      (Real.rpow_nonneg hT_pos.le _))

/-! ### 3. End-to-End Non-Vacuous Instantiation on Bernoulli Random Complete Networks -/

/-- Non-vacuous end-to-end instantiation of `fspdaStorm_rate_two_thirds` on the heterogeneous
strongly convex objective and Bernoulli random complete-graph network (`2 ≤ n`, `0 < d`,
`σ_i = 1 > 0`, `σ_A = n / 2 > 0`) constructed in `exists_joint_assumptions_top_bernoulli`. -/
theorem fspdaStorm_complete_bernoulli_convergence {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (D : Digraph (Fin n)) (_ : DecidableRel D.Adj)
      (P_i : Fin n → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (P_i i))
      (P_a : Measure Bool) (_ : IsProbabilityMeasure P_a)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (stocGrad : Fin n → EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
      (σ : Fin n → ℝ) (f_star σ_A c_γ c_α c_alam c_η c_β c_ax : ℝ) (T₀ : ℕ) (C : ℝ),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin n)) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin d), f ⟨0, by omega⟩ x₀ ≠ f ⟨1, by omega⟩ x₀) ∧
      (∀ i, 0 < σ i) ∧ 0 < σ_A ∧
      IsSmoothLowerBounded 1 f_star f gradf ∧
      HasSpectralGap ((n : ℝ) / 2) ((n : ℝ) / 2) (n : ℝ) (n : ℝ)
        (graphIncidence D d) (expectedMask P_a uniformBoolMask) ∧
      HasBoundedGradVar P_i gradf stocGrad σ ∧
      HasBoundedGraphVar P_a uniformBoolMask (graphIncidence D d) σ_A ∧
      HasSampleSmoothness P_i 1 stocGrad ∧
      0 < c_γ ∧ 0 < c_α ∧ 0 < c_alam ∧ 0 < c_η ∧ 0 < c_β ∧ 0 < c_ax ∧ 1 ≤ T₀ ∧ 0 < C ∧
      ∀ T : ℕ, T₀ ≤ T →
        let s : ℝ := (T : ℝ) ^ (1 / 3 : ℝ)
        let α := c_α / s; let β := c_β / ((n : ℝ) * s ^ 2); let η := c_η * (n : ℝ)
        let γ := c_γ / s; let a_x := c_ax / s ^ 2; let a_lam := c_alam / s
        let A := graphIncidence D d
        let s₀ := fspdaStormInitState α η gradf A (expectedMask P_a uniformBoolMask) z₀
        let μ_traj := Measure.pi fun _ : Fin T ↦ (Measure.pi P_i).prod P_a
        let μ_joint := μ_traj.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))
        let x_stop := fun p : (Fin T → ((∀ _ : Fin n, Bool) × Bool)) × Fin T ↦
          (fspdaStormHorizonState α β η γ a_x a_lam stocGrad uniformBoolMask A s₀ p.1 p.2.val).x
        Integrable (fun p ↦ ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2) μ_joint ∧
        Integrable (fun p ↦ ∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2)
          μ_joint ∧
        (∫ p, ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2 ∂μ_joint) ≤
          C / (T : ℝ) ^ (2 / 3 : ℝ) ∧
        (∫ p, (∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2) ∂μ_joint) ≤
          C / (T : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, hdec, P_i, hPi, P_a, hPa, f, gradf, stocGrad, σ, _, f_star, σ_A,
    horient, hhet, hσ_pos, hσA_pos, hsmooth, hspec, hvar, hgvar, _, hsamp⟩ :=
    exists_joint_assumptions_top_bernoulli hn hd
  have hn0 : 0 < n := by omega
  have havg_nn : 0 ≤ avgVar σ := by
    rw [avgVar_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let sbar : ℝ := 1 + avgVar σ
  have hsbar : 0 < sbar := by dsimp only [sbar]; linarith
  have havg_le : avgVar σ ≤ sbar ^ 2 := by dsimp only [sbar]; nlinarith
  obtain ⟨c_γ, c_α, c_alam, c_η, c_β, c_ax, T₀, C_grad, C_cons,
    hcγ, hcα, hcalam, hcη, hcβ, hcax, hT₀, hCgrad, hCcons, hrate⟩ :=
    fspdaStorm_rate_two_thirds (n := n) (d := d) (L := 1) (L_s := 1)
      (ρ_min := (n : ℝ) / 2) (ρ_max := (n : ℝ) / 2) (bar_ρ_max := (n : ℝ)) (σ_A := σ_A)
      (sbar := sbar) hn0 zero_le_one hspec.1 hspec.2.1 (hasBoundedGraphVar_iff.mp hgvar).2.1 hsbar
  let c_α' : ℝ := c_α / sbar ^ (2 / 3 : ℝ)
  let c_ax' : ℝ := c_ax / sbar ^ (4 / 3 : ℝ)
  have hcα' : 0 < c_α' := div_pos hcα (Real.rpow_pos_of_pos hsbar _)
  have hcax' : 0 < c_ax' := div_pos hcax (Real.rpow_pos_of_pos hsbar _)
  let Δ₀ := globalObj f z₀ - f_star
  let B_grad := (4 / c_α) * sbar ^ (2 / 3 : ℝ) * Δ₀ + C_grad * (1 + sbar ^ (2 / 3 : ℝ))
  let B_cons := ((n : ℝ) * ((n : ℝ) / 2)⁻¹) *
    ((8 / c_γ) * Δ₀ + C_cons * (1 + sbar ^ (-2 / 3 : ℝ)))
  let C : ℝ := 1 + max B_grad B_cons
  have hC_pos : 0 < C := by
    have hΔ0 : 0 ≤ Δ₀ := sub_nonneg.mpr (hsmooth.le_globalObj hn0 z₀)
    have hB1 : 0 ≤ B_grad := by
      dsimp only [B_grad]; have := Real.rpow_nonneg hsbar.le (2 / 3 : ℝ); positivity
    dsimp only [C]; linarith [le_max_left B_grad B_cons]
  refine ⟨D, hdec, P_i, hPi, P_a, hPa, f, gradf, stocGrad, σ, f_star, σ_A,
    c_γ, c_α', c_alam, c_η, c_β, c_ax', T₀, C, horient, hhet, hσ_pos, hσA_pos,
    hsmooth, hspec, hvar, hgvar, hsamp, hcγ, hcα', hcalam, hcη, hcβ, hcax', hT₀, hC_pos,
    fun T hT ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hrate hsmooth hspec hvar hgvar hsamp havg_le z₀ T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have h0 : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT); exact_mod_cast h0
  dsimp only
  have hα_eq : c_α' / (T : ℝ) ^ (1 / 3 : ℝ) =
      c_α / (sbar ^ (2 / 3 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ)) := by
    dsimp only [c_α']; rw [div_div]
  have hax_eq : c_ax' / ((T : ℝ) ^ (1 / 3 : ℝ)) ^ 2 =
      c_ax / (sbar ^ (4 / 3 : ℝ) * ((T : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by
    dsimp only [c_ax']; rw [div_div]
  rw [hα_eq, hax_eq]
  refine ⟨h1, h2, h3.trans ?_, h4.trans ?_⟩
  · have hle : B_grad ≤ C := by dsimp only [C]; linarith [le_max_left B_grad B_cons]
    dsimp only [B_grad, Δ₀] at hle
    exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hT_pos.le _)
  · have hle : B_cons ≤ C := by dsimp only [C]; linarith [le_max_right B_grad B_cons]
    dsimp only [B_cons, Δ₀] at hle
    exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hT_pos.le _)

end Papers.arxiv_2410_18774

end
