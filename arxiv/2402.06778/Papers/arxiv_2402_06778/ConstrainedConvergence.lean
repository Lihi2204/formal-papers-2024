module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06778.ConstrainedDescent

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Global Convergence of Equality-Constrained Distributed Quasi-Newton (EC-DQN)

Formalizes Theorem 3 of `arXiv:2402.06778v1` (*Distributed Quasi-Newton Method for Multi-Agent
Optimization*, Ola Shorinwa & Mac Schwager) for general smooth convex coercive multi-agent
objectives (`IsSmoothConvexCoercive`) from arbitrary (possibly infeasible) initialization under
heterogeneous bounded step-size schedules (`IsBoundedStepSchedule`), under standard Lean axioms.

## Main declarations

* **Theorem 3 (General smooth convex coercive EC-DQN convergence)**: `ecdqn_convergence` — proves
  vanishing projected stationarity residual, vanishing multi-agent primal feasibility residual,
  asymptotic primal and gradient-tracking consensus, vanishing step directions, global objective
  convergence, KKT optimality of every subsequential limit point, and existence of a convergent
  subsequence to a KKT pair `(xInf, βInf)` with dual convergence.
* **Theorem 3 (Full-sequence convergence under unique constrained minimizer)**:
  `ecdqn_convergence_of_unique_min` — upgrades subsequential convergence to full-sequence
  convergence of all agents' primal iterates, gradient trackers, step directions, dual multipliers,
  and joint objective whenever the constrained minimizer is unique (without requiring strong
  convexity).

## Source correspondence

* `sections/distributed_constrained_optimization.tex` (`arXiv:2402.06778v1`, `L149–154`,
  Theorem 3).

## Formalization notes

See `Papers/arxiv-2402.06778/README.md` (`## Formalization Notes`) for the standing hypotheses
made explicit in Theorem 3 (full row-rank `A`, uniform `HasSpectralBounds` on `B k i`, and the
constructive step-size bound `ecdqnStepBound`).
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

/-! ### Internal Euclidean & Convergence Helpers -/

section Helpers

private lemma inner_toEuclideanLin_eq' {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (A : Matrix μ κ ℝ) (β : EuclideanSpace ℝ μ)
    (x : EuclideanSpace ℝ κ) : ⟪β, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin β, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change (A *ᵥ x.ofLp) ⬝ᵥ β.ofLp = x.ofLp ⬝ᵥ (Aᵀ *ᵥ β.ofLp)
  rw [dotProduct_comm _ β.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]

private lemma toEuclideanLin_mul_apply' {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec _ _ _).symm

private lemma toEuclideanLin_one_apply' {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin x = x :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec _)

private lemma posDef_mul_transpose {κ μ : Type*} [Fintype κ] [Fintype μ]
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) : (A * Aᵀ).PosDef := by
  have hinj : Function.Injective (Matrix.vecMul · A) := by
    simpa only [← Matrix.mulVec_transpose] using hA
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self A hinj

private lemma mul_rightInv_eq_one {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) : A * (Aᵀ * (A * Aᵀ)⁻¹) = 1 := by
  classical
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (A * Aᵀ)
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_mul_transpose hA).isUnit)

private lemma leftInv_mul_transpose_eq_one {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) : ((A * Aᵀ)⁻¹ * A) * Aᵀ = 1 := by
  classical
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (A * Aᵀ)
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_mul_transpose hA).isUnit)

private lemma continuous_aggSumObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) : Continuous (aggSumObj f) := by
  classical
  have hs : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert j s hj ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert j s, f i x) = f j + fun x ↦ ∑ i ∈ s, f i x := by
        ext x; simp [Finset.sum_insert hj]
      rw [hfun]
      exact (((isSmoothConvexCoercive_iff f g L).mp hf j).2.2.2.continuous).add ih
  have heq : aggSumObj f = fun x ↦ ∑ i ∈ Finset.univ, f i x := by ext x; rw [aggSumObj_def]
  rw [heq]; exact hs Finset.univ

private lemma tendsto_sum_univ {ι E : Type*} [Fintype ι] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {u : ι → ℕ → E} {a : ι → E}
    (hu : ∀ i, Filter.Tendsto (u i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun k ↦ ∑ i : ι, u i k) Filter.atTop (nhds (∑ i : ι, a i)) := by
  classical
  have hs : ∀ s : Finset ι, Filter.Tendsto (fun k ↦ ∑ i ∈ s, u i k) Filter.atTop
      (nhds (∑ i ∈ s, a i)) := fun s ↦
    Finset.induction_on s (by simpa using tendsto_const_nhds) fun j s hj ih ↦ by
      simpa [Finset.sum_insert hj] using (hu j).add ih
  exact hs Finset.univ

private lemma norm_agentMeanVec_le_norm {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : PiLp 2 fun _ : ι ↦ E) :
    ‖agentMeanVec u‖ ≤ ‖u‖ := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc
  have hle : Real.sqrt (Fintype.card ι : ℝ) * ‖agentMeanVec u‖ ≤ ‖u‖ := by
    rw [← norm_agentMean_eq]; exact norm_agentMean_le u
  nlinarith only [h1, hle, norm_nonneg (agentMeanVec u)]

private lemma exists_bdd_of_tendsto_zero {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) : ∃ R : ℝ, 0 ≤ R ∧ ∀ k, ‖u k‖ ≤ R := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp hu) 1 zero_lt_one
  refine ⟨1 + ∑ l ∈ Finset.range K, ‖u l‖,
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), fun k ↦ ?_⟩
  by_cases hk : k < K
  · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)).trans
      (by linarith only)
  · have hlt := hK k (Nat.not_lt.mp hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith only [hlt, Finset.sum_nonneg (s := Finset.range K) fun l _ ↦ norm_nonneg (u l)]

private lemma exists_kkt_of_fullRowRank {ι κ μ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (b : EuclideanSpace ℝ μ) :
    ∃ xStar : EuclideanSpace ℝ κ, ∃ βStar : EuclideanSpace ℝ μ,
      IsConstrainedKKT g A b xStar βStar := by
  have hx₀ : A.toEuclideanLin ((Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin b) = b := by
    rw [← toEuclideanLin_mul_apply', mul_rightInv_eq_one hA, toEuclideanLin_one_apply']
  exact exists_isConstrainedKKT_of_feasible hf hA ⟨_, hx₀⟩

private lemma tendsto_dual_of_subseq {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) {b : EuclideanSpace ℝ μ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB γB : ℝ} (hB : ∀ k i, HasSpectralBounds (B k i) μB γB)
    {xInf : EuclideanSpace ℝ κ} {βInf : EuclideanSpace ℝ μ}
    (hKKT : IsConstrainedKKT g A b xInf βInf) {φ : ℕ → ℕ}
    (hx_sub : ∀ i, Filter.Tendsto (fun m ↦ x (φ m) i) Filter.atTop (nhds xInf))
    (hv_dis : Filter.Tendsto (fun m ↦ agentDisagreement (v (φ m))) Filter.atTop (nhds 0))
    (hdx_sub : Filter.Tendsto (fun m ↦ dx (φ m)) Filter.atTop (nhds 0)) :
    (∀ i, Filter.Tendsto (fun m ↦ v (φ m) i) Filter.atTop (nhds (aggAvgGrad g xInf))) ∧
      (∀ i, Filter.Tendsto (fun m ↦ β (φ m + 1) i) Filter.atTop
        (nhds ((Fintype.card ι : ℝ)⁻¹ • βInf))) := by
  have hfg := fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2
  have hv_i : ∀ i, Filter.Tendsto (fun m ↦ v (φ m) i) Filter.atTop (nhds (aggAvgGrad g xInf)) :=
    fun i ↦ by
      have hmean_v : Filter.Tendsto (fun m ↦ agentMeanVec (v (φ m))) Filter.atTop
          (nhds (aggAvgGrad g xInf)) := by
        rw [show (fun m ↦ agentMeanVec (v (φ m))) =
            fun m ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, g j (x (φ m) j) from funext fun m ↦ by
          rw [ecdqn_agentMeanVec_v_eq hW hseq (φ m), agentMeanVec_def, jointGrad_def],
          aggAvgGrad_def]
        exact (tendsto_sum_univ fun j ↦
          ((hfg j).continuous_grad.tendsto xInf).comp (hx_sub j)).const_smul _
      have hdis := (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp hv_dis
      rw [show (fun m ↦ v (φ m) i) = fun m ↦ agentMeanVec (v (φ m)) +
        agentDisagreement (v (φ m)) i from funext fun m ↦ by rw [agentDisagreement_apply]; abel]
      simpa using hmean_v.add hdis
  refine ⟨hv_i, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let CL := ‖((A * Aᵀ)⁻¹ * A).toEuclideanLin.toContinuousLinearMap‖
  have hdx_i : Filter.Tendsto (fun m ↦ dx (φ m) i) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, PiLp.zero_apply] using
      (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp hdx_sub
  have hpt : ∀ m, ‖β (φ m + 1) i - (Fintype.card ι : ℝ)⁻¹ • βInf‖ ≤
      CL * (‖v (φ m) i - aggAvgGrad g xInf‖ + γB * ‖dx (φ m) i‖) := fun m ↦ by
    have hloc := ((isLocalKKTStep_iff ..).mp (((isECDQNSequence_iff ..).mp hseq).2.1 (φ m) i)).1
    have hAT0 : Aᵀ.toEuclideanLin ((Fintype.card ι : ℝ)⁻¹ • βInf) = -aggAvgGrad g xInf := by
      rw [map_smul, aggAvgGrad_def, ← smul_neg,
        ← eq_neg_of_add_eq_zero_right ((isConstrainedKKT_iff ..).mp hKKT).1]
    have hAT : Aᵀ.toEuclideanLin (β (φ m + 1) i - (Fintype.card ι : ℝ)⁻¹ • βInf) =
        (aggAvgGrad g xInf - v (φ m) i) - (B (φ m) i).toEuclideanLin (dx (φ m) i) := by
      rw [map_sub, hAT0, eq_sub_of_add_eq' hloc]; abel
    have hleft := congrArg ((A * Aᵀ)⁻¹ * A).toEuclideanLin hAT
    rw [← toEuclideanLin_mul_apply', leftInv_mul_transpose_eq_one hA, toEuclideanLin_one_apply']
      at hleft
    rw [hleft]; exact (((A * Aᵀ)⁻¹ * A).toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
        (by rw [norm_sub_rev]) ((hB (φ m) i).norm_toEuclideanLin_le (dx (φ m) i))))
        (norm_nonneg _))
  have hup : Filter.Tendsto (fun m ↦ CL * (‖v (φ m) i - aggAvgGrad g xInf‖ + γB * ‖dx (φ m) i‖))
      Filter.atTop (nhds 0) := by
    have hv0 := tendsto_iff_norm_sub_tendsto_zero.mp (hv_i i)
    have hdx0 := tendsto_zero_iff_norm_tendsto_zero.mp hdx_i
    simpa using (hv0.add (hdx0.const_mul γB)).const_mul CL
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ ↦ norm_nonneg _) hpt

private lemma tendsto_of_subseq_limit_in_compact {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) {u : ℕ → E} (hu : ∀ k, u k ∈ K) {xStar : E}
    (hlim : ∀ (xInf : E) (φ : ℕ → ℕ), StrictMono φ →
      Filter.Tendsto (fun m ↦ u (φ m)) Filter.atTop (nhds xInf) → xInf = xStar) :
    Filter.Tendsto u Filter.atTop (nhds xStar) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ dist (u n) xStar := hfar
  choose next hnext_ge hnext_far using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ m)) (hnext_ge (φ m + 1))
  have hφ_far : ∀ m, ε ≤ dist (u (φ m)) xStar := fun m ↦ by
    cases m with
    | zero => exact hnext_far 0
    | succ m => exact hnext_far (φ m + 1)
  obtain ⟨xInf, _, ψ, hψ_mono, hψ_tend⟩ := hK.tendsto_subseq fun m ↦ hu (φ m)
  have heq : xInf = xStar := hlim xInf (φ ∘ ψ) (hφ_mono.comp hψ_mono) hψ_tend
  rw [heq] at hψ_tend
  have hdist0 : Filter.Tendsto (fun m ↦ dist (u (φ (ψ m))) xStar) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hψ_tend
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdist0 ε hε
  have hlt := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
  linarith only [hlt, hφ_far (ψ M)]

end Helpers

/-! ### 1. Theorem 3: General EC-DQN Global Convergence (Smooth Convex Coercive, Arbitrary Init) -/

section GeneralConvergence

/-- **Theorem 3 (EC-DQN global convergence, general smooth convex coercive objectives, arbitrary
initialization, heterogeneous bounded step sizes)**: under Assumptions 1–3 with full row-rank `A`,
uniformly spectrally bounded local Hessian estimates `HasSpectralBounds (B k i) μB γB`, and any
heterogeneous bounded step-size schedule `IsBoundedStepSchedule α αmax rα` satisfying
`αmax < ecdqnStepBound (mixingRate W) Lmax μB γB rα |ι|`, the projected stationarity residual,
multi-agent primal feasibility residual, primal and gradient-tracking disagreements, and step
directions all converge to `0`; the average, sum, and joint objectives converge to the global
constrained minimum; every subsequential limit point satisfies the KKT conditions; and there exists
a convergent subsequence to a KKT pair `(xInf, βInf)` with dual convergence. -/
theorem ecdqn_convergence {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 < Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB γB : ℝ} (hB : ∀ k i, HasSpectralBounds (B k i) μB γB)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (hα_lt : αmax < ecdqnStepBound (mixingRate W) Lmax μB γB rα (Fintype.card ι)) :
    Filter.Tendsto (fun k ↦ ‖(LinearMap.ker A.toEuclideanLin).starProjection
        (aggAvgGrad g (agentMeanVec (x k)))‖) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ ecdqnPrimalRes A b (x k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ agentDisagreement (x k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ agentDisagreement (v k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto dx Filter.atTop (nhds 0) ∧ Filter.Tendsto d Filter.atTop (nhds 0) ∧
      (∀ (xInf : EuclideanSpace ℝ κ) (φ : ℕ → ℕ), StrictMono φ →
        Filter.Tendsto (fun m ↦ agentMeanVec (x (φ m))) Filter.atTop (nhds xInf) →
        ∃ βInf : EuclideanSpace ℝ μ, IsConstrainedKKT g A b xInf βInf) ∧
      ∃ xInf : EuclideanSpace ℝ κ, ∃ βInf : EuclideanSpace ℝ μ,
        IsConstrainedKKT g A b xInf βInf ∧
        Filter.Tendsto (fun k ↦ aggAvgObj f (agentMeanVec (x k))) Filter.atTop
          (nhds (aggAvgObj f xInf)) ∧
        Filter.Tendsto (fun k ↦ aggSumObj f (agentMeanVec (x k))) Filter.atTop
          (nhds (aggSumObj f xInf)) ∧
        Filter.Tendsto (fun k ↦ jointObj f (x k)) Filter.atTop (nhds (aggSumObj f xInf)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (∀ i, Filter.Tendsto (fun m ↦ x (φ m) i) Filter.atTop (nhds xInf)) ∧
          (∀ i, Filter.Tendsto (fun m ↦ v (φ m) i) Filter.atTop (nhds (aggAvgGrad g xInf))) ∧
          (∀ i, Filter.Tendsto (fun m ↦ β (φ m + 1) i) Filter.atTop
            (nhds ((Fintype.card ι : ℝ)⁻¹ • βInf))) := by
  have hW' := (isConsensusMixing_iff W).mp hW
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨xStar, βStar, hKKT⟩ := exists_kkt_of_fullRowRank hf hA b
  obtain ⟨hp_tend, hr_tend, hx_tend, hv_tend, hdx_tend, hd_tend, ⟨M, hPsi_bd⟩⟩ :=
    ecdqn_descent_general hW hf hLmax hL hA hseq hB hα hα_lt hKKT
  let rbar : ℕ → EuclideanSpace ℝ μ := fun k ↦ A.toEuclideanLin (agentMeanVec (x k)) - b
  have hrbar_norm_le : ∀ k, ‖rbar k‖ ≤ ‖ecdqnPrimalRes A b (x k)‖ := fun k ↦ by
    dsimp only [rbar]; rw [← agentMeanVec_ecdqnPrimalRes]; exact norm_agentMeanVec_le_norm _
  have hrbar_tend : Filter.Tendsto rbar Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.mp hr_tend)
      (fun _ ↦ norm_nonneg _) hrbar_norm_le)
  obtain ⟨Rres, hRres0, hRres_bd⟩ := exists_bdd_of_tendsto_zero hrbar_tend
  have hAvg_bd : ∀ k, aggAvgObj f (agentMeanVec (x k)) ≤
      M + (Fintype.card ι : ℝ)⁻¹ * ‖βStar‖ * Rres := fun k ↦ by
    have hpsi := hPsi_bd k
    rw [shiftedConstrainedObj_def] at hpsi
    have hcs := (abs_le.mp (abs_real_inner_le_norm βStar (rbar k))).1
    have hbd := mul_le_mul_of_nonneg_left (hRres_bd k) (norm_nonneg βStar)
    have hinv : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr hcard_pos.le
    have hin : -((Fintype.card ι : ℝ)⁻¹ * (‖βStar‖ * Rres)) ≤
        (Fintype.card ι : ℝ)⁻¹ * ⟪βStar, rbar k⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left (by linarith only [hcs, hbd] :
        -(‖βStar‖ * Rres) ≤ ⟪βStar, rbar k⟫_ℝ) hinv
      linarith only [this]
    dsimp only [rbar] at hin; linarith only [hpsi, hin]
  have hxbar_bd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k, ‖agentMeanVec (x k)‖ ≤ R := by
    let M' := M + (Fintype.card ι : ℝ)⁻¹ * ‖βStar‖ * Rres
    obtain ⟨s, hs, hle⟩ :=
      (Filter.tendsto_atTop.mp (tendsto_aggAvgObj_cobounded hf) (M' + 1)).exists_mem
    have hbd : Bornology.IsBounded sᶜ :=
      Bornology.isCobounded_compl_iff.mp (by simpa using Bornology.isCobounded_def.mpr hs)
    obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ κ)
    refine ⟨max R₀ 0, le_max_right _ _, fun k ↦ ?_⟩
    have hmem := hR₀ (fun hm ↦ by linarith only [hle _ hm, hAvg_bd k])
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; exact hmem.trans (le_max_left _ _)
  obtain ⟨R, hR0, hR_bd⟩ := hxbar_bd
  have hΨ_min := isMinOn_shiftedConstrainedObj_of_kkt hf hKKT
  have hfg := fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2
  have hlip_avg := (hasLipschitzGrad_aggAvgObj hf hLmax.le hL).lipschitz
  let CA := ‖(Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖
  have hpsi_gap : Filter.Tendsto (fun k ↦ shiftedConstrainedObj f A b βStar (agentMeanVec (x k)) -
      shiftedConstrainedObj f A b βStar xStar) Filter.atTop (nhds 0) := by
    have hupper : ∀ k, shiftedConstrainedObj f A b βStar (agentMeanVec (x k)) -
        shiftedConstrainedObj f A b βStar xStar ≤
        ‖(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g (agentMeanVec (x k)))‖ *
          (R + ‖xStar‖ + CA * Rres) + Lmax * (R + ‖xStar‖) * CA * ‖rbar k‖ := fun k ↦ by
      let y := agentMeanVec (x k)
      let y_perp := (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin (rbar k)
      let y_ker := y - xStar - y_perp
      have hA_perp : A.toEuclideanLin y_perp = rbar k := by
        dsimp only [y_perp]
        rw [← toEuclideanLin_mul_apply', mul_rightInv_eq_one hA, toEuclideanLin_one_apply']
      have hker : y_ker ∈ LinearMap.ker A.toEuclideanLin := by
        rw [LinearMap.mem_ker]; dsimp only [y_ker]
        rw [map_sub, map_sub, hA_perp, ((isConstrainedKKT_iff ..).mp hKKT).2]
        dsimp only [rbar]; abel
      have hy_perp_norm : ‖y_perp‖ ≤ CA * ‖rbar k‖ :=
        (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap.le_opNorm (rbar k)
      have hy_ker_norm : ‖y_ker‖ ≤ R + ‖xStar‖ + CA * Rres := by
        have h1 : ‖y - xStar‖ ≤ R + ‖xStar‖ :=
          (norm_sub_le y xStar).trans (add_le_add (hR_bd k) le_rfl)
        have h2 : ‖y_perp‖ ≤ CA * Rres :=
          hy_perp_norm.trans (mul_le_mul_of_nonneg_left (hRres_bd k) (norm_nonneg _))
        exact (norm_sub_le (y - xStar) y_perp).trans (add_le_add h1 h2)
      let gradΨy := aggAvgGrad g y + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar
      have htan : shiftedConstrainedObj f A b βStar y + ⟪gradΨy, xStar - y⟫_ℝ ≤
          shiftedConstrainedObj f A b βStar xStar :=
        (convexOn_shiftedConstrainedObj hf A b βStar).add_inner_le_of_hasFDerivAt
          (g := fun z ↦ aggAvgGrad g z + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar)
          (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_shiftedConstrainedObj hfg A b βStar y))
          xStar
      have hgrad0 : aggAvgGrad g xStar + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar = 0 := by
        rw [aggAvgGrad_def, ← smul_add, ((isConstrainedKKT_iff ..).mp hKKT).1, smul_zero]
      have hgrad_norm : ‖gradΨy‖ ≤ Lmax * (R + ‖xStar‖) := by
        have heq : gradΨy = aggAvgGrad g y - aggAvgGrad g xStar := by
          rw [← sub_zero gradΨy, ← hgrad0]; dsimp only [gradΨy]; abel
        rw [heq]; exact (hlip_avg y xStar).trans (mul_le_mul_of_nonneg_left
          ((norm_sub_le y xStar).trans (add_le_add (hR_bd k) le_rfl)) hLmax.le)
      have horth_β : ⟪(Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar, y_ker⟫_ℝ = 0 := by
        rw [inner_smul_left, ← inner_toEuclideanLin_eq', LinearMap.mem_ker.mp hker,
          inner_zero_right, mul_zero]
      have horth_p : ⟪aggAvgGrad g y, y_ker⟫_ℝ =
          ⟪(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g y), y_ker⟫_ℝ := by
        have hsub := Submodule.starProjection_inner_eq_zero (aggAvgGrad g y) y_ker hker
        rw [inner_sub_left] at hsub; linarith only [hsub]
      have hdecomp : -⟪gradΨy, xStar - y⟫_ℝ =
          ⟪(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g y), y_ker⟫_ℝ +
          ⟪gradΨy, y_perp⟫_ℝ := by
        rw [← inner_neg_right, neg_sub, show y - xStar = y_ker + y_perp by dsimp only [y_ker]; abel,
          inner_add_right, show ⟪gradΨy, y_ker⟫_ℝ =
            ⟪(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g y), y_ker⟫_ℝ by
              dsimp only [gradΨy]; rw [inner_add_left, horth_β, add_zero, horth_p]]
      have ht1 : ⟪(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g y), y_ker⟫_ℝ ≤
          ‖(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g y)‖ *
            (R + ‖xStar‖ + CA * Rres) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy_ker_norm (norm_nonneg _))
      have ht2 : ⟪gradΨy, y_perp⟫_ℝ ≤ Lmax * (R + ‖xStar‖) * CA * ‖rbar k‖ :=
        ((real_inner_le_norm _ _).trans (mul_le_mul hgrad_norm hy_perp_norm
          (norm_nonneg _) (by positivity))).trans_eq (by ring)
      linarith only [htan, hdecomp, ht1, ht2]
    have hlower : ∀ k, 0 ≤ shiftedConstrainedObj f A b βStar (agentMeanVec (x k)) -
        shiftedConstrainedObj f A b βStar xStar := fun k ↦
      sub_nonneg.mpr (hΨ_min (Set.mem_univ _))
    have hupper_tend : Filter.Tendsto
        (fun k ↦ ‖(LinearMap.ker A.toEuclideanLin).starProjection
          (aggAvgGrad g (agentMeanVec (x k)))‖ * (R + ‖xStar‖ + CA * Rres) +
          Lmax * (R + ‖xStar‖) * CA * ‖rbar k‖) Filter.atTop (nhds 0) := by
      simpa using (hp_tend.mul_const (R + ‖xStar‖ + CA * Rres)).add
        ((tendsto_zero_iff_norm_tendsto_zero.mp hrbar_tend).const_mul
          (Lmax * (R + ‖xStar‖) * CA))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend hlower hupper
  have hAvg_tend : Filter.Tendsto (fun k ↦ aggAvgObj f (agentMeanVec (x k))) Filter.atTop
      (nhds (aggAvgObj f xStar)) := by
    have hlin : Filter.Tendsto (fun k ↦ (Fintype.card ι : ℝ)⁻¹ * ⟪βStar, rbar k⟫_ℝ)
        Filter.atTop (nhds 0) := by
      have hin0 : Filter.Tendsto (fun k ↦ ⟪βStar, rbar k⟫_ℝ) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds (by simpa using
            (tendsto_zero_iff_norm_tendsto_zero.mp hrbar_tend).const_mul ‖βStar‖)
          (fun _ ↦ norm_nonneg _) fun k ↦ by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm βStar (rbar k))
      simpa using hin0.const_mul (Fintype.card ι : ℝ)⁻¹
    have hsub := hpsi_gap.sub hlin
    rw [sub_zero] at hsub
    have heq : (fun k ↦ aggAvgObj f (agentMeanVec (x k)) - aggAvgObj f xStar) =
        fun k ↦ (shiftedConstrainedObj f A b βStar (agentMeanVec (x k)) -
          shiftedConstrainedObj f A b βStar xStar) - (Fintype.card ι : ℝ)⁻¹ * ⟪βStar, rbar k⟫_ℝ :=
      funext fun k ↦ by
        rw [shiftedConstrainedObj_def,
          shiftedConstrainedObj_eq_of_feasible f A b βStar ((isConstrainedKKT_iff ..).mp hKKT).2]
        dsimp only [rbar]; ring
    rw [← heq] at hsub
    simpa using hsub.add_const (aggAvgObj f xStar)
  have hSum_tend : Filter.Tendsto (fun k ↦ aggSumObj f (agentMeanVec (x k))) Filter.atTop
      (nhds (aggSumObj f xStar)) := by
    have heq : ∀ y : EuclideanSpace ℝ κ, aggSumObj f y = (Fintype.card ι : ℝ) * aggAvgObj f y :=
      fun y ↦ by rw [aggAvgObj_def, aggSumObj_def]; field_simp [hcard_pos.ne']
    simp_rw [heq]; exact hAvg_tend.const_mul _
  have hJoint_tend : Filter.Tendsto (fun k ↦ jointObj f (x k)) Filter.atTop
      (nhds (aggSumObj f xStar)) := by
    have hpt : ∀ i k, ‖f i (x k i) - f i (agentMeanVec (x k))‖ ≤
        (‖g i 0‖ + Lmax * R) * ‖agentDisagreement (x k)‖ +
          (Lmax / 2) * ‖agentDisagreement (x k)‖ ^ 2 := fun i k ↦ by
      have hup := (hfg i).apply_le_add_inner_add_div_norm_sq (agentMeanVec (x k)) (x k i)
      have hlo := ((isSmoothConvexCoercive_iff f g L).mp hf i).1.add_inner_le_of_hasFDerivAt
        ((hfg i).hasFDerivAt (agentMeanVec (x k))) (x k i)
      rw [← agentDisagreement_apply (x k) i] at hup hlo
      have hgi : ‖g i (agentMeanVec (x k))‖ ≤ ‖g i 0‖ + Lmax * R := by
        have hli := ((hfg i).lipschitz (agentMeanVec (x k)) 0).trans
          (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
        rw [sub_zero] at hli; exact (norm_le_norm_sub_add _ _).trans (by nlinarith [hli, hR_bd k])
      have hcs := abs_real_inner_le_norm (g i (agentMeanVec (x k))) (agentDisagreement (x k) i)
      have hLnn : 0 ≤ L i / 2 * ‖agentDisagreement (x k) i‖ ^ 2 := by
        have hLi := ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.1; positivity
      have hni : ‖agentDisagreement (x k) i‖ ≤ ‖agentDisagreement (x k)‖ := PiLp.norm_apply_le _ i
      have hLi : L i ≤ Lmax := hL i
      have h1 : |f i (x k i) - f i (agentMeanVec (x k))| ≤
          ‖g i (agentMeanVec (x k))‖ * ‖agentDisagreement (x k) i‖ +
            L i / 2 * ‖agentDisagreement (x k) i‖ ^ 2 :=
        abs_le.mpr ⟨by linarith only [hlo, (abs_le.mp hcs).1, hLnn],
          by linarith only [hup, (abs_le.mp hcs).2]⟩
      rw [Real.norm_eq_abs]; exact h1.trans (by gcongr)
    have hcoord : ∀ i, Filter.Tendsto (fun k ↦ f i (x k i) - f i (agentMeanVec (x k)))
        Filter.atTop (nhds 0) := fun i ↦ tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by have hx0 := tendsto_zero_iff_norm_tendsto_zero.mp hx_tend
            simpa using (hx0.const_mul (‖g i 0‖ + Lmax * R)).add
              ((hx0.pow 2).const_mul (Lmax / 2))) (fun _ ↦ norm_nonneg _) (hpt i))
    have hdiff : Filter.Tendsto (fun k ↦ jointObj f (x k) - aggSumObj f (agentMeanVec (x k)))
        Filter.atTop (nhds 0) := by
      rw [show (fun k ↦ jointObj f (x k) - aggSumObj f (agentMeanVec (x k))) =
        fun k ↦ ∑ i : ι, (f i (x k i) - f i (agentMeanVec (x k))) from
        funext fun k ↦ by rw [jointObj_def, aggSumObj_def, Finset.sum_sub_distrib]]
      simpa using tendsto_sum_univ hcoord
    simpa using hdiff.add hSum_tend
  have hEveryLimit : ∀ (xInf : EuclideanSpace ℝ κ) (φ : ℕ → ℕ), StrictMono φ →
      Filter.Tendsto (fun m ↦ agentMeanVec (x (φ m))) Filter.atTop (nhds xInf) →
      ∃ βInf : EuclideanSpace ℝ μ, IsConstrainedKKT g A b xInf βInf := fun xInf φ hφ_mono hφ_t ↦ by
    have hxInf_feas : A.toEuclideanLin xInf = b := by
      have hlim := ((A.toEuclideanLin.toContinuousLinearMap.continuous.tendsto xInf).comp hφ_t).sub
        (tendsto_const_nhds (x := b))
      have hsub0 : A.toEuclideanLin xInf - b = 0 :=
        tendsto_nhds_unique hlim (hrbar_tend.comp hφ_mono.tendsto_atTop)
      exact sub_eq_zero.mp hsub0
    have hxInf_val : aggSumObj f xInf = aggSumObj f xStar :=
      tendsto_nhds_unique (((continuous_aggSumObj hf).tendsto xInf).comp hφ_t)
        (hSum_tend.comp hφ_mono.tendsto_atTop)
    have hxInf_min : IsMinOn (aggSumObj f) {y | A.toEuclideanLin y = b} xInf := fun y hy ↦ by
      rw [hxInf_val]; exact (isConstrainedKKT_implies_isMinOn
        (fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).1) hfg hKKT).2 hy
    obtain ⟨βInf, hβInf, _⟩ := existsUnique_isConstrainedKKT_of_isMinOn hfg hA hxInf_feas hxInf_min
    exact ⟨βInf, hβInf⟩
  obtain ⟨xInf, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R).tendsto_subseq
      (fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR_bd k)
  obtain ⟨βInf, hβInf⟩ := hEveryLimit xInf φ hφ_mono hφ_tend
  have hsum_eq : aggSumObj f xInf = aggSumObj f xStar :=
    tendsto_nhds_unique (((continuous_aggSumObj hf).tendsto xInf).comp hφ_tend)
      (hSum_tend.comp hφ_mono.tendsto_atTop)
  have havg_eq : aggAvgObj f xInf = aggAvgObj f xStar := by
    rw [aggAvgObj_def, aggAvgObj_def, ← aggSumObj_def, ← aggSumObj_def, hsum_eq]
  have hx_sub : ∀ i, Filter.Tendsto (fun m ↦ x (φ m) i) Filter.atTop (nhds xInf) := fun i ↦ by
    have hdis := (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp
      (hx_tend.comp hφ_mono.tendsto_atTop)
    rw [show (fun m ↦ x (φ m) i) = fun m ↦ agentMeanVec (x (φ m)) +
      agentDisagreement (x (φ m)) i from funext fun m ↦ by rw [agentDisagreement_apply]; abel]
    simpa using hφ_tend.add hdis
  obtain ⟨hv_sub, hβ_sub⟩ := tendsto_dual_of_subseq hW'.1 hf hA hseq hB hβInf hx_sub
    (hv_tend.comp hφ_mono.tendsto_atTop) (hdx_tend.comp hφ_mono.tendsto_atTop)
  exact ⟨hp_tend, hr_tend, hx_tend, hv_tend, hdx_tend, hd_tend, hEveryLimit,
    xInf, βInf, hβInf, havg_eq ▸ hAvg_tend, hsum_eq ▸ hSum_tend, hsum_eq ▸ hJoint_tend,
    φ, hφ_mono, hx_sub, hv_sub, hβ_sub⟩

end GeneralConvergence

/-! ### 2. Theorem 3 (Full-Sequence Convergence under Unique Constrained Minimizer) -/

section UniqueMinimizerConvergence

/-- **Theorem 3 (Full-sequence EC-DQN convergence under unique constrained minimizer)**:
under the exact standing assumptions of `ecdqn_convergence` (smooth convex coercive objectives,
arbitrary initialization, heterogeneous bounded step sizes, full row-rank `A`, uniform spectral
bounds) together with uniqueness of the constrained minimizer on `{y | A y = b}`, the full
sequences of agent means, local iterates, gradient trackers, step directions, dual multipliers, and
joint objective converge globally to the unique KKT solution `(xStar, βStar)`. -/
theorem ecdqn_convergence_of_unique_min {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 < Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB γB : ℝ} (hB : ∀ k i, HasSpectralBounds (B k i) μB γB)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (hα_lt : αmax < ecdqnStepBound (mixingRate W) Lmax μB γB rα (Fintype.card ι))
    (huniq : ∀ x₁ x₂ : EuclideanSpace ℝ κ,
      A.toEuclideanLin x₁ = b → IsMinOn (aggSumObj f) {y | A.toEuclideanLin y = b} x₁ →
      A.toEuclideanLin x₂ = b → IsMinOn (aggSumObj f) {y | A.toEuclideanLin y = b} x₂ →
      x₁ = x₂) :
    ∃ xStar : EuclideanSpace ℝ κ, ∃ βStar : EuclideanSpace ℝ μ,
      IsConstrainedKKT g A b xStar βStar ∧
      (∀ x' : EuclideanSpace ℝ κ, ∀ β' : EuclideanSpace ℝ μ,
        IsConstrainedKKT g A b x' β' → x' = xStar ∧ β' = βStar) ∧
      Filter.Tendsto (fun k ↦ agentMeanVec (x k)) Filter.atTop (nhds xStar) ∧
      (∀ i, Filter.Tendsto (fun k ↦ x k i) Filter.atTop (nhds xStar)) ∧
      (∀ i, Filter.Tendsto (fun k ↦ v k i) Filter.atTop (nhds (aggAvgGrad g xStar))) ∧
      (∀ i, Filter.Tendsto (fun k ↦ dx k i) Filter.atTop (nhds 0)) ∧
      (∀ i, Filter.Tendsto (fun k ↦ d k i) Filter.atTop (nhds 0)) ∧
      (∀ i, Filter.Tendsto (fun k ↦ β (k + 1) i) Filter.atTop
        (nhds ((Fintype.card ι : ℝ)⁻¹ • βStar))) ∧
      Filter.Tendsto (fun k ↦ jointObj f (x k)) Filter.atTop (nhds (aggSumObj f xStar)) := by
  have hW' := (isConsensusMixing_iff W).mp hW
  have hfg := fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2
  have hcvx := fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).1
  obtain ⟨_, _, hx_tend, hv_tend, hdx_tend, hd_tend, hEveryLimit,
    xStar, βStar, hKKT, hAvg_tend, _, hJoint_tend, _⟩ :=
    ecdqn_convergence hW hf hLmax hL hA hseq hB hα hα_lt
  have hKKT_uniq : ∀ x' β', IsConstrainedKKT g A b x' β' → x' = xStar ∧ β' = βStar :=
    fun x' β' h' ↦ by
      have hm1 := isConstrainedKKT_implies_isMinOn hcvx hfg hKKT
      have hm2 := isConstrainedKKT_implies_isMinOn hcvx hfg h'
      have hx_eq : x' = xStar := huniq x' xStar hm2.1 hm2.2 hm1.1 hm1.2
      rw [hx_eq] at h'
      exact ⟨hx_eq, (existsUnique_isConstrainedKKT_of_isMinOn hfg hA hm1.1 hm1.2).unique h' hKKT⟩
  have hAvg_bdd : ∃ M : ℝ, ∀ k, aggAvgObj f (agentMeanVec (x k)) ≤ M := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hAvg_tend 1 zero_lt_one
    refine ⟨max (aggAvgObj f xStar + 1) 0 +
      ∑ l ∈ Finset.range K, |aggAvgObj f (agentMeanVec (x l))|, fun k ↦ ?_⟩
    by_cases hk : k < K
    · have hle := Finset.single_le_sum (fun l _ ↦ abs_nonneg (aggAvgObj f (agentMeanVec (x l))))
        (Finset.mem_range.mpr hk)
      have h1 := le_abs_self (aggAvgObj f (agentMeanVec (x k)))
      linarith only [hle, h1, le_max_right (aggAvgObj f xStar + 1) 0]
    · have hlt := hK k (Nat.not_lt.mp hk)
      rw [Real.dist_eq] at hlt
      have h2 := Finset.sum_nonneg (s := Finset.range K) fun l _ ↦
        abs_nonneg (aggAvgObj f (agentMeanVec (x l)))
      linarith only [(abs_lt.mp hlt).2, h2, le_max_left (aggAvgObj f xStar + 1) 0]
  obtain ⟨M, hM_bd⟩ := hAvg_bdd
  have hxbar_bd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k, ‖agentMeanVec (x k)‖ ≤ R := by
    obtain ⟨s, hs, hle⟩ :=
      (Filter.tendsto_atTop.mp (tendsto_aggAvgObj_cobounded hf) (M + 1)).exists_mem
    have hbd : Bornology.IsBounded sᶜ :=
      Bornology.isCobounded_compl_iff.mp (by simpa using Bornology.isCobounded_def.mpr hs)
    obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ κ)
    refine ⟨max R₀ 0, le_max_right _ _, fun k ↦ ?_⟩
    have hmem := hR₀ (fun hm ↦ by linarith only [hle _ hm, hM_bd k])
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; exact hmem.trans (le_max_left _ _)
  obtain ⟨R, _, hR_bd⟩ := hxbar_bd
  have hxbar_tend : Filter.Tendsto (fun k ↦ agentMeanVec (x k)) Filter.atTop (nhds xStar) :=
    tendsto_of_subseq_limit_in_compact (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R)
      (fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR_bd k)
      fun xInf φ hφ_mono hφ_t ↦ by
        obtain ⟨βInf, hβInf⟩ := hEveryLimit xInf φ hφ_mono hφ_t
        exact (hKKT_uniq xInf βInf hβInf).1
  have hx_i_tend : ∀ i, Filter.Tendsto (fun k ↦ x k i) Filter.atTop (nhds xStar) := fun i ↦ by
    have hdis := (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp hx_tend
    rw [show (fun k ↦ x k i) = fun k ↦ agentMeanVec (x k) + agentDisagreement (x k) i from
      funext fun k ↦ by rw [agentDisagreement_apply]; abel]
    simpa using hxbar_tend.add hdis
  obtain ⟨hv_i_tend, hβ_i_tend⟩ := tendsto_dual_of_subseq (φ := id) hW'.1 hf hA hseq hB hKKT
    hx_i_tend hv_tend hdx_tend
  have hdx_i_tend : ∀ i, Filter.Tendsto (fun k ↦ dx k i) Filter.atTop (nhds 0) := fun i ↦ by
    simpa only [Function.comp_def, PiLp.zero_apply] using
      (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp hdx_tend
  have hd_i_tend : ∀ i, Filter.Tendsto (fun k ↦ d k i) Filter.atTop (nhds 0) := fun i ↦ by
    simpa only [Function.comp_def, PiLp.zero_apply] using
      (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp hd_tend
  exact ⟨xStar, βStar, hKKT, hKKT_uniq, hxbar_tend, hx_i_tend, hv_i_tend, hdx_i_tend, hd_i_tend,
    hβ_i_tend, hJoint_tend⟩

end UniqueMinimizerConvergence

end

end Papers.arxiv_2402_06778
