module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2408_00991.EmpiricalConcentration
public import Papers.arxiv_2408_00991.InfinitePopulationBellman

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Population Team MDPs and Measure-Valued Reduction

Constrained finite-state dynamic programming, the `N`-agent vector team MDP, the measure-valued
`N`-agent empirical MDP, symmetric open-loop and closed-loop execution, lossless measure-valued
reduction, and a three-agent counterexample showing that uncoordinated local policies cannot
achieve team optimality under stochastic transitions, from Sections 1.2 and 1.4 of Erhan Bayraktar
and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field Control*,
`arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Source correspondence & errata

Corresponds to `decentralized_mean_field_JMLR_final.tex`,
Sections 1.2 and 1.4 (`\label{opt_cost}`, `\label{opt_cost2}`, Theorem 1.1). For Theorem 1.1(ii)
(L496--501), `counterexample_thm1_1_local_policy` disproves optimality of agent-level local
policies `γ^i : X × P_N(X) → P(U)` when `N = 3`, and `thm1_1_optimal_stationary_policy`
repairs the construction using coordinated vector-state policies `γCoord : Fin N → (Fin N → X) → U`;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_00991

open Filter ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

section ConstrainedMDP

universe u v

/-- Expectation of `v : γ → ℝ` under a pushforward `p.map f` on finite types. -/
lemma sum_map_toReal_mul {α γ : Type*} [Fintype α] [Fintype γ]
    (p : PMF α) (f : α → γ) (v : γ → ℝ) :
    ∑ y : γ, ((p.map f) y).toReal * v y = ∑ a : α, (p a).toReal * v (f a) := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset γ))
    (g := f) (fun _ _ ↦ Finset.mem_univ _) (f := fun a ↦ (p a).toReal * v (f a))
  rw [← hfib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hconst : ∀ a ∈ Finset.univ.filter (fun a : α ↦ f a = y),
      (p a).toReal * v (f a) = (p a).toReal * v y :=
    fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]; congr 1
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
    split_ifs <;> [exact PMF.apply_ne_top _ a; exact ENNReal.zero_ne_top])]
  simp_rw [@eq_comm _ y, apply_ite ENNReal.toReal, ENNReal.toReal_zero, ← Finset.sum_filter]

/-- Expectation of `v : γ → ℝ` under `p.bind q` on finite types. -/
lemma sum_bind_toReal_mul {α γ : Type*} [Fintype α] [Fintype γ]
    (p : PMF α) (q : α → PMF γ) (v : γ → ℝ) :
    ∑ y : γ, ((p.bind q) y).toReal * v y =
      ∑ a : α, (p a).toReal * ∑ y : γ, (q a y).toReal * v y := by
  have happ (y : γ) : ((p.bind q) y).toReal = ∑ a : α, (p a).toReal * (q a y).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top y))]
    simp_rw [ENNReal.toReal_mul]
  simp_rw [happ, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

private lemma tendsto_pow_mul_sum_toReal_zero {Ω : ℕ → Type*} [∀ T, Fintype (Ω T)]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (law : ∀ T, PMF (Ω T)) (f : ∀ T, Ω T → ℝ)
    {M : ℝ} (hf : ∀ T ω, |f T ω| ≤ M) :
    Tendsto (fun T : ℕ ↦ β ^ T * ∑ ω : Ω T, (law T ω).toReal * f T ω) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun T ↦ ?_)
    (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const M)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 T)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_nonneg hβ0 T)
  refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (law T), one_mul])
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf T ω) ENNReal.toReal_nonneg

/-- Summability of the discounted stage-cost series defining `finHistCost` for `0 ≤ β < 1`. -/
lemma summable_finHistCost {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s₀ : S)
    (π : (t : ℕ) → FinHist S A t → PMF A) :
    Summable (fun t : ℕ ↦ β ^ t * ∑ h : FinHist S A t,
      (finHistLaw P π s₀ t h).toReal * ∑ a : A, (π t h a).toReal * c (finHistCurrent h) a) := by
  let M : ℝ := ∑ s : S, ∑ a : A, |c s a|
  have hM (s : S) (a : A) : |c s a| ≤ M :=
    (Finset.single_le_sum (fun b _ ↦ abs_nonneg (c s b)) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (c u b))
        (Finset.mem_univ s))
  refine ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M).of_norm_bounded fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_nonneg hβ0 t)
  refine (Finset.sum_le_sum fun h _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (finHistLaw P π s₀ t), one_mul])
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (π t h), one_mul])
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hM _ _) ENNReal.toReal_nonneg

/-- Shifting the stage cost of a finite MDP by `a` shifts `finHistCost` by `a / (1 - β)`. -/
theorem finHistCost_add_const {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (a : ℝ) (s₀ : S) (π : (t : ℕ) → FinHist S A t → PMF A) :
    finHistCost P (fun s u ↦ c s u + a) β s₀ π = finHistCost P c β s₀ π + a / (1 - β) := by
  have hs := summable_finHistCost P c hβ0 hβ1 s₀ π
  have hga := (summable_geometric_of_lt_one hβ0 hβ1).mul_right a
  have hterm (t : ℕ) : β ^ t * ∑ h : FinHist S A t, (finHistLaw P π s₀ t h).toReal *
      ∑ u : A, (π t h u).toReal * (c (finHistCurrent h) u + a) =
      (β ^ t * ∑ h : FinHist S A t, (finHistLaw P π s₀ t h).toReal *
        ∑ u : A, (π t h u).toReal * c (finHistCurrent h) u) + β ^ t * a := by
    have hin (h : FinHist S A t) : ∑ u : A, (π t h u).toReal * (c (finHistCurrent h) u + a) =
        (∑ u : A, (π t h u).toReal * c (finHistCurrent h) u) + a := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one (π t h), one_mul]
    simp_rw [hin, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one (finHistLaw P π s₀ t), one_mul]; ring
  rw [finHistCost_def, finHistCost_def]; simp_rw [hterm]
  rw [hs.tsum_add hga, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul, mul_comm]

/-- Bellman optimality operator for a finite-state MDP with state-dependent admissible sets. -/
noncomputable def conBellmanOp {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (V : S → ℝ) (s : S) : ℝ :=
  (U s).inf' (hU s) fun a ↦ c s a + β * ∑ s' : S, (P s a s').toReal * V s'
/-- Unfolding formula for `conBellmanOp`. -/
lemma conBellmanOp_def {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (V : S → ℝ) (s : S) : conBellmanOp U hU P c β V s =
      (U s).inf' (hU s) fun a ↦ c s a + β * ∑ s' : S, (P s a s').toReal * V s' := (rfl)

private lemma dist_inf'_finset_le {A : Type*} (s : Finset A) (hs : s.Nonempty) {g₁ g₂ : A → ℝ}
    {C : ℝ} (h : ∀ a ∈ s, dist (g₁ a) (g₂ a) ≤ C) : dist (s.inf' hs g₁) (s.inf' hs g₂) ≤ C := by
  have hsub : ∀ f₁ f₂ : A → ℝ, (∀ a ∈ s, f₁ a - f₂ a ≤ C) → s.inf' hs f₁ - s.inf' hs f₂ ≤ C :=
    fun f₁ f₂ hf ↦ by
      suffices s.inf' hs f₁ - C ≤ s.inf' hs f₂ by linarith
      rw [Finset.le_inf'_iff]; exact fun a ha ↦ by linarith [Finset.inf'_le f₁ ha, hf a ha]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hsub g₁ g₂ fun a ha ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ a) (g₂ a) ▸ h a ha)).1,
    hsub g₂ g₁ fun a ha ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ a) (g₂ a) ▸ h a ha)).2⟩

/-- `conBellmanOp` is `β`-contracting in the supremum metric on `S → ℝ` for `0 ≤ β < 1`. -/
theorem contractingWith_conBellmanOp {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (conBellmanOp U hU P c β) := by
  refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).mpr fun s ↦ ?_
  rw [conBellmanOp_def, conBellmanOp_def]; refine dist_inf'_finset_le (U s) (hU s) fun a _ ↦ ?_
  rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  refine mul_le_mul_of_nonneg_left ?_ hβ0; rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s' _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (P s a), one_mul]))
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist V₁ V₂ s') ENNReal.toReal_nonneg

/-- Unique Bellman fixed-point value function of a constrained finite-state MDP. -/
noncomputable def conOptVal {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : S → ℝ :=
  (contractingWith_conBellmanOp U hU P c hβ0 hβ1).fixedPoint (conBellmanOp U hU P c β)

/-- `conOptVal` is a fixed point of `conBellmanOp`. -/
theorem conBellmanOp_conOptVal {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    conBellmanOp U hU P c β (conOptVal U hU P c hβ0 hβ1) = conOptVal U hU P c hβ0 hβ1 :=
  (contractingWith_conBellmanOp U hU P c hβ0 hβ1).fixedPoint_isFixedPt

/-- Bellman inequality for `conOptVal` at any admissible action `a ∈ U s`. -/
theorem conOptVal_le_bellman {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : S) {a : A} (ha : a ∈ U s) :
    conOptVal U hU P c hβ0 hβ1 s ≤
      c s a + β * ∑ s' : S, (P s a s').toReal * conOptVal U hU P c hβ0 hβ1 s' := by
  rw [← congrFun (conBellmanOp_conOptVal U hU P c hβ0 hβ1) s, conBellmanOp_def]
  exact Finset.inf'_le _ ha

/-- Uniqueness of the Bellman fixed point: any fixed point of `conBellmanOp` equals `conOptVal`. -/
theorem eq_conOptVal_of_fixedPt {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : S → ℝ}
    (hV : conBellmanOp U hU P c β V = V) : V = conOptVal U hU P c hβ0 hβ1 :=
  (contractingWith_conBellmanOp U hU P c hβ0 hβ1).fixedPoint_unique hV

/-- Every admissible history-dependent randomized policy has cost at least `conOptVal`. -/
theorem conOptVal_le_finHistCost {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s₀ : S) {π : (t : ℕ) → FinHist S A t → PMF A}
    (hπ : ∀ t h a, π t h a ≠ 0 → a ∈ U (finHistCurrent h)) :
    conOptVal U hU P c hβ0 hβ1 s₀ ≤ finHistCost P c β s₀ π := by
  let V := conOptVal U hU P c hβ0 hβ1
  have hstep_sum (t : ℕ) :
      ∑ h : FinHist S A t, (finHistLaw P π s₀ t h).toReal * V (finHistCurrent h) ≤
        (∑ h : FinHist S A t, (finHistLaw P π s₀ t h).toReal *
          ∑ a : A, (π t h a).toReal * c (finHistCurrent h) a) +
        β * ∑ h' : FinHist S A (t + 1),
          (finHistLaw P π s₀ (t + 1) h').toReal * V (finHistCurrent h') := by
    have hpt (h : FinHist S A t) : V (finHistCurrent h) ≤
        (∑ a : A, (π t h a).toReal * c (finHistCurrent h) a) +
          β * ∑ a : A, (π t h a).toReal * ∑ s' : S, (P (finHistCurrent h) a s').toReal * V s' := by
      calc V (finHistCurrent h)
          = ∑ a : A, (π t h a).toReal * V (finHistCurrent h) := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (π t h), one_mul]
        _ ≤ ∑ a : A, (π t h a).toReal * (c (finHistCurrent h) a +
              β * ∑ s' : S, (P (finHistCurrent h) a s').toReal * V s') :=
            Finset.sum_le_sum fun a _ ↦ by
              by_cases ha0 : π t h a = 0
              · simp [ha0]
              · exact mul_le_mul_of_nonneg_left
                  (conOptVal_le_bellman U hU P c hβ0 hβ1 _ (hπ t h a ha0)) ENNReal.toReal_nonneg
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ β, ← Finset.mul_sum]
    have hlaw_succ : ∑ h' : FinHist S A (t + 1),
          (finHistLaw P π s₀ (t + 1) h').toReal * V (finHistCurrent h') =
        ∑ h : FinHist S A t, (finHistLaw P π s₀ t h).toReal *
          ∑ a : A, (π t h a).toReal * ∑ s' : S, (P (finHistCurrent h) a s').toReal * V s' := by
      rw [finHistLaw_succ, sum_bind_toReal_mul]
      refine Finset.sum_congr rfl fun h _ ↦ congrArg ((finHistLaw P π s₀ t h).toReal * ·) ?_
      rw [sum_bind_toReal_mul]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg ((π t h a).toReal * ·) ?_
      simpa using sum_map_toReal_mul (P (finHistCurrent h) a) (fun s' ↦ FinHist.snoc h a s')
        (fun h' ↦ V (finHistCurrent h'))
    rw [hlaw_succ]
    refine (Finset.sum_le_sum fun h _ ↦
      mul_le_mul_of_nonneg_left (hpt h) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ β, ← Finset.mul_sum]
  have hfin (T : ℕ) : V s₀ ≤
      (∑ t ∈ Finset.range T, β ^ t * ∑ h : FinHist S A t,
        (finHistLaw P π s₀ t h).toReal * ∑ a : A, (π t h a).toReal * c (finHistCurrent h) a) +
      β ^ T * ∑ h : FinHist S A T, (finHistLaw P π s₀ T h).toReal * V (finHistCurrent h) := by
    induction T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, finHistLaw_zero]
      rw [Finset.sum_eq_single (.init s₀)
        (fun h _ hh ↦ by rw [PMF.pure_apply_of_ne (.init s₀) h hh]; simp)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    | succ T ih =>
      have hmul := mul_le_mul_of_nonneg_left (hstep_sum T) (pow_nonneg hβ0 T)
      rw [Finset.sum_range_succ, pow_succ']; linarith
  let M : ℝ := ∑ s : S, |V s|
  have hMV : ∀ T (h : FinHist S A T), |V (finHistCurrent h)| ≤ M := fun _ h ↦
    Finset.single_le_sum (fun u _ ↦ abs_nonneg (V u)) (Finset.mem_univ (finHistCurrent h))
  have hrem := tendsto_pow_mul_sum_toReal_zero (Ω := FinHist S A) hβ0 hβ1
    (finHistLaw P π s₀) (fun _ h ↦ V (finHistCurrent h)) hMV
  exact ge_of_tendsto (by simpa only [finHistCost_def, add_zero] using
      (summable_finHistCost P c hβ0 hβ1 s₀ π).hasSum.tendsto_sum_nat.add hrem)
    (Eventually.of_forall hfin)

/-- Stationary deterministic Bellman-greedy selector attaining the minimum in `conBellmanOp`. -/
noncomputable def conGreedy {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : S) : A :=
  (Finset.exists_mem_eq_inf' (hU s)
    (fun a ↦ c s a + β * ∑ s' : S, (P s a s').toReal * conOptVal U hU P c hβ0 hβ1 s')).choose

/-- `conGreedy` always selects an admissible action in `U s`. -/
theorem conGreedy_mem {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : S) : conGreedy U hU P c hβ0 hβ1 s ∈ U s :=
  (Finset.exists_mem_eq_inf' (hU s) _).choose_spec.1

/-- `conGreedy` attains the Bellman optimality equation for `conOptVal` at every state `s`. -/
theorem conGreedy_bellman {S : Type u} {A : Type v} [Fintype S]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : S) :
    c s (conGreedy U hU P c hβ0 hβ1 s) +
      β * ∑ s' : S, (P s (conGreedy U hU P c hβ0 hβ1 s) s').toReal *
        conOptVal U hU P c hβ0 hβ1 s' = conOptVal U hU P c hβ0 hβ1 s := by
  have hspec := (Finset.exists_mem_eq_inf' (hU s) (fun a ↦ c s a +
    β * ∑ s' : S, (P s a s').toReal * conOptVal U hU P c hβ0 hβ1 s')).choose_spec.2
  dsimp only [conGreedy]; rw [← hspec, ← conBellmanOp_def]
  exact congrFun (conBellmanOp_conOptVal U hU P c hβ0 hβ1) s

/-- State distribution at step `t` under a time-dependent Markov randomized policy `πSeq`. -/
noncomputable def markovStateLaw {S : Type u} {A : Type v} (P : S → A → PMF S)
    (πSeq : ℕ → S → PMF A) (s₀ : S) : ℕ → PMF S
  | 0 => PMF.pure s₀
  | t + 1 => (markovStateLaw P πSeq s₀ t).bind fun s ↦ (πSeq t s).bind (P s)
@[simp] lemma markovStateLaw_zero {S : Type u} {A : Type v} (P : S → A → PMF S)
    (πSeq : ℕ → S → PMF A) (s₀ : S) : markovStateLaw P πSeq s₀ 0 = PMF.pure s₀ := (rfl)
@[simp] lemma markovStateLaw_succ {S : Type u} {A : Type v} (P : S → A → PMF S)
    (πSeq : ℕ → S → PMF A) (s₀ : S) (t : ℕ) : markovStateLaw P πSeq s₀ (t + 1) =
      (markovStateLaw P πSeq s₀ t).bind fun s ↦ (πSeq t s).bind (P s) := (rfl)

/-- Pushing `finHistLaw` forward by `finHistCurrent` under a Markov policy recovers
`markovStateLaw`. -/
lemma finHistLaw_map_current_markov {S : Type u} {A : Type v} (P : S → A → PMF S)
    (πSeq : ℕ → S → PMF A) (s₀ : S) (t : ℕ) :
    (finHistLaw P (fun k h ↦ πSeq k (finHistCurrent h)) s₀ t).map finHistCurrent =
      markovStateLaw P πSeq s₀ t := by
  induction t with
  | zero => rw [finHistLaw_zero, markovStateLaw_zero, PMF.pure_map, finHistCurrent_init]
  | succ t ih =>
    rw [finHistLaw_succ, PMF.map_bind, markovStateLaw_succ, ← ih, PMF.bind_map]
    refine congrArg (PMF.bind (finHistLaw P (fun k h ↦ πSeq k (finHistCurrent h)) s₀ t)) ?_
    funext h; rw [PMF.map_bind]
    refine congrArg (PMF.bind (πSeq t (finHistCurrent h))) (funext fun a ↦ ?_)
    have hcomp : (finHistCurrent ∘ fun s' ↦ FinHist.snoc h a s') = id :=
      funext fun s' ↦ finHistCurrent_snoc h a s'
    rw [PMF.map_comp, hcomp, PMF.map_id]

/-- `finHistCost` of a Markov policy reduces to the state-marginal discounted sum. -/
theorem finHistCost_markov {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (πSeq : ℕ → S → PMF A) (s₀ : S) :
    finHistCost P c β s₀ (fun t h ↦ πSeq t (finHistCurrent h)) =
      ∑' t : ℕ, β ^ t * ∑ s : S, (markovStateLaw P πSeq s₀ t s).toReal *
        ∑ a : A, (πSeq t s a).toReal * c s a := by
  rw [finHistCost_def]; refine tsum_congr fun t ↦ congrArg (β ^ t * ·) ?_
  rw [← finHistLaw_map_current_markov P πSeq s₀ t]
  exact (sum_map_toReal_mul _ finHistCurrent fun s ↦ ∑ a : A, (πSeq t s a).toReal * c s a).symm

/-- Exact Bellman equation for any stationary Markov randomized policy `π₀ : S → PMF A`. -/
theorem finHistCost_stationary_bellman {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (π₀ : S → PMF A) (s₀ : S) :
    finHistCost P c β s₀ (fun _ h ↦ π₀ (finHistCurrent h)) =
      (∑ a : A, (π₀ s₀ a).toReal * c s₀ a) +
        β * ∑ s₁ : S, (((π₀ s₀).bind (P s₀)) s₁).toReal *
          finHistCost P c β s₁ (fun _ h ↦ π₀ (finHistCurrent h)) := by
  have hshift (t : ℕ) : markovStateLaw P (fun _ ↦ π₀) s₀ (t + 1) =
      ((π₀ s₀).bind (P s₀)).bind fun s₁ ↦ markovStateLaw P (fun _ ↦ π₀) s₁ t := by
    induction t with
    | zero => simp
    | succ t ih => rw [markovStateLaw_succ, ih, PMF.bind_bind]; rfl
  let stg (s : S) : ℝ := ∑ a : A, (π₀ s a).toReal * c s a
  have hs (sInit : S) : Summable (fun t : ℕ ↦
      β ^ t * ∑ s : S, (markovStateLaw P (fun _ ↦ π₀) sInit t s).toReal * stg s) := by
    refine (summable_finHistCost P c hβ0 hβ1 sInit (fun _ h ↦ π₀ (finHistCurrent h))).congr
      fun t ↦ congrArg (β ^ t * ·) ?_
    rw [← finHistLaw_map_current_markov P (fun _ ↦ π₀) sInit t]
    exact (sum_map_toReal_mul _ finHistCurrent stg).symm
  rw [finHistCost_markov P c β (fun _ ↦ π₀) s₀]
  change (∑' t, β ^ t * ∑ s, (markovStateLaw P (fun _ ↦ π₀) s₀ t s).toReal * stg s) = _
  rw [← (hs s₀).sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, one_mul,
    markovStateLaw_zero, Finset.sum_eq_single s₀
      (fun s _ hsne ↦ by rw [PMF.pure_apply_of_ne s₀ s hsne]; simp)
      (fun hm ↦ absurd (Finset.mem_univ s₀) hm), PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  congr 1
  have hterm (t : ℕ) : β ^ (t + 1) *
      ∑ s : S, (markovStateLaw P (fun _ ↦ π₀) s₀ (t + 1) s).toReal * stg s =
      β * ∑ s₁ : S, (((π₀ s₀).bind (P s₀)) s₁).toReal *
        (β ^ t * ∑ s : S, (markovStateLaw P (fun _ ↦ π₀) s₁ t s).toReal * stg s) := by
    rw [hshift t, sum_bind_toReal_mul, pow_succ', mul_assoc, Finset.mul_sum]
    exact congrArg (β * ·) (Finset.sum_congr rfl fun s₁ _ ↦ by ring)
  simp_rw [hterm]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun s₁ _ ↦ (hs s₁).mul_left _)]
  congr 1; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [tsum_mul_left, ← finHistCost_markov P c β (fun _ ↦ π₀) s₁]

/-- State distribution at step `t` under a deterministic stationary Markov policy `d : S → A`. -/
noncomputable def finHistDetMarkov {S : Type u} {A : Type v} (P : S → A → PMF S)
    (d : S → A) (s₀ : S) : ℕ → PMF S :=
  markovStateLaw P (fun _ s ↦ PMF.pure (d s)) s₀
@[simp] lemma finHistDetMarkov_zero {S : Type u} {A : Type v} (P : S → A → PMF S)
    (d : S → A) (s₀ : S) : finHistDetMarkov P d s₀ 0 = PMF.pure s₀ := (rfl)
lemma finHistDetMarkov_succ {S : Type u} {A : Type v} (P : S → A → PMF S)
    (d : S → A) (s₀ : S) (t : ℕ) :
    finHistDetMarkov P d s₀ (t + 1) = (finHistDetMarkov P d s₀ t).bind fun s ↦ P s (d s) := by
  simp [finHistDetMarkov]

/-- Discounted cost of a deterministic stationary Markov policy `d : S → A`. -/
theorem finHistCost_detMarkov {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (d : S → A) (s₀ : S) :
    finHistCost P c β s₀ (fun _ h ↦ PMF.pure (d (finHistCurrent h))) =
      ∑' t : ℕ, β ^ t * ∑ s : S, (finHistDetMarkov P d s₀ t s).toReal * c s (d s) := by
  rw [finHistCost_markov P c β (fun _ s ↦ PMF.pure (d s)) s₀]
  refine tsum_congr fun t ↦ congrArg (β ^ t * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [Finset.sum_eq_single (d s) (fun a _ ha ↦ by rw [PMF.pure_apply_of_ne (d s) a ha]; simp)
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [finHistDetMarkov]

/-- Any deterministic stationary policy `d` satisfying the Bellman equation for `V` has discounted
cost `V s₀`. -/
theorem finHistCost_detMarkov_eq_of_bellman {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {d : S → A} {V : S → ℝ}
    (hV : ∀ s, c s (d s) + β * ∑ s' : S, (P s (d s) s').toReal * V s' = V s) (s₀ : S) :
    finHistCost P c β s₀ (fun _ h ↦ PMF.pure (d (finHistCurrent h))) = V s₀ := by
  let Ud : S → Finset A := fun s ↦ {d s}
  let hUd : ∀ s, (Ud s).Nonempty := fun s ↦ Finset.singleton_nonempty (d s)
  let W : S → ℝ := fun s ↦ finHistCost P c β s (fun _ h ↦ PMF.pure (d (finHistCurrent h)))
  have hW_fix : conBellmanOp Ud hUd P c β W = W := funext fun s ↦ by
    rw [conBellmanOp_def]; dsimp only [Ud]; rw [Finset.inf'_singleton]
    have hb := finHistCost_stationary_bellman P c hβ0 hβ1 (fun u ↦ PMF.pure (d u)) s
    rw [Finset.sum_eq_single (d s) (fun a _ ha ↦ by rw [PMF.pure_apply_of_ne (d s) a ha]; simp)
      (fun hm ↦ absurd (Finset.mem_univ _) hm), PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      PMF.pure_bind] at hb
    exact hb.symm
  have hV_fix : conBellmanOp Ud hUd P c β V = V := funext fun s ↦ by
    rw [conBellmanOp_def]; dsimp only [Ud]; rw [Finset.inf'_singleton]; exact hV s
  exact congrFun ((eq_conOptVal_of_fixedPt Ud hUd P c hβ0 hβ1 hW_fix).trans
    (eq_conOptVal_of_fixedPt Ud hUd P c hβ0 hβ1 hV_fix).symm) s₀

/-- The deterministic stationary greedy policy `conGreedy` attains `conOptVal` everywhere. -/
theorem conGreedy_attains_conOptVal {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (U : S → Finset A) (hU : ∀ s, (U s).Nonempty) (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s₀ : S) :
    finHistCost P c β s₀ (fun _ h ↦ PMF.pure (conGreedy U hU P c hβ0 hβ1 (finHistCurrent h))) =
      conOptVal U hU P c hβ0 hβ1 s₀ :=
  finHistCost_detMarkov_eq_of_bellman P c hβ0 hβ1 (conGreedy_bellman U hU P c hβ0 hβ1) s₀

end ConstrainedMDP

section VectorTeamMDP

variable {X U : Type*}

/-- `N`-agent joint transition kernel `\prod_i T(· | x^i, u^i, μ_x)`. -/
noncomputable def vecTeamStep [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (xVec : Fin N → X) (uVec : Fin N → U) : PMF (Fin N → X) :=
  prodPMF (fun i ↦ T (xVec i) (uVec i) (empiricalPMF xVec))
/-- Unfolding formula for `vecTeamStep`. -/
lemma vecTeamStep_def [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (xVec : Fin N → X) (uVec : Fin N → U) :
    vecTeamStep N T xVec uVec = prodPMF (fun i ↦ T (xVec i) (uVec i) (empiricalPMF xVec)) := (rfl)

/-- `N`-agent average stage-wise cost `(1 / N) ∑_i c(x^i, u^i, μ_x)`. -/
noncomputable def vecTeamStageCost (N : ℕ) [NeZero N]
    (c : X → U → PMF X → ℝ) (xVec : Fin N → X) (uVec : Fin N → U) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, c (xVec i) (uVec i) (empiricalPMF xVec)
/-- Unfolding formula for `vecTeamStageCost`. -/
lemma vecTeamStageCost_def (N : ℕ) [NeZero N]
    (c : X → U → PMF X → ℝ) (xVec : Fin N → X) (uVec : Fin N → U) : vecTeamStageCost N c xVec uVec =
      (N : ℝ)⁻¹ * ∑ i : Fin N, c (xVec i) (uVec i) (empiricalPMF xVec) := (rfl)

/-- Discounted expected cost `J_β^N(x_0, π)` of a history-dependent `N`-agent team policy `π`. -/
noncomputable def vecTeamCost [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X)
    (π : (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF (Fin N → U)) : ℝ :=
  finHistCost (vecTeamStep N T) (vecTeamStageCost N c) β x₀ π
/-- Unfolding formula for `vecTeamCost`. -/
lemma vecTeamCost_def [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X)
    (π : (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF (Fin N → U)) :
    vecTeamCost N T c β x₀ π = finHistCost (vecTeamStep N T) (vecTeamStageCost N c) β x₀ π := (rfl)

/-- Joint team policy assembled from `N` agent-level policies via independent randomization. -/
noncomputable def indepAgentTeamPolicy [Fintype U] (N : ℕ)
    (γ : Fin N → (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF U)
    (t : ℕ) (h : FinHist (Fin N → X) (Fin N → U) t) : PMF (Fin N → U) :=
  prodPMF (fun i ↦ γ i t h)
/-- Unfolding formula for `indepAgentTeamPolicy`. -/
lemma indepAgentTeamPolicy_def [Fintype U] (N : ℕ)
    (γ : Fin N → (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF U)
    (t : ℕ) (h : FinHist (Fin N → X) (Fin N → U) t) :
    indepAgentTeamPolicy N γ t h = prodPMF (fun i ↦ γ i t h) := (rfl)

/-- Optimal `N`-agent discounted cost `J_β^{N,*}(x_0)` over all history-dependent team policies. -/
noncomputable def vecTeamOptCost [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X) : ℝ :=
  sInf {v | ∃ π : (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF (Fin N → U),
    v = vecTeamCost N T c β x₀ π}
/-- Unfolding formula for `vecTeamOptCost`. -/
lemma vecTeamOptCost_def [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X) :
    vecTeamOptCost N T c β x₀ =
      sInf {v | ∃ π : (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF (Fin N → U),
        v = vecTeamCost N T c β x₀ π} := (rfl)

/-- Optimal `N`-agent discounted cost over independently randomized agent policies. -/
noncomputable def vecTeamIndepOptCost [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X) : ℝ :=
  sInf {v | ∃ γ : Fin N → (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF U,
    v = vecTeamCost N T c β x₀ (indepAgentTeamPolicy N γ)}
/-- Unfolding formula for `vecTeamIndepOptCost`. -/
lemma vecTeamIndepOptCost_def [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X) :
    vecTeamIndepOptCost N T c β x₀ =
      sInf {v | ∃ γ : Fin N → (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF U,
        v = vecTeamCost N T c β x₀ (indepAgentTeamPolicy N γ)} := (rfl)

private lemma prodPMF_pure {I α : Type*} [Fintype I] [Fintype α] (f : I → α) :
    prodPMF (fun i ↦ PMF.pure (f i)) = PMF.pure f := by
  classical
  ext g; rw [prodPMF_apply]
  by_cases hfg : g = f
  · subst hfg; simp
  · have hex : ∃ i, g i ≠ f i := by by_contra hall; push Not at hall; exact hfg (funext hall)
    obtain ⟨i, hi⟩ := hex; rw [PMF.pure_apply_of_ne f g hfg]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (PMF.pure_apply_of_ne (f i) (g i) hi)

/-- `vecTeamOptCost` coincides with the unconstrained Bellman fixed point `conOptVal`. -/
theorem vecTeamOptCost_eq_conOptVal [Fintype X] [Fintype U] [Nonempty U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : Fin N → X) :
    vecTeamOptCost N T c β x₀ =
      conOptVal (fun _ : Fin N → X ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
        (vecTeamStep N T) (vecTeamStageCost N c) hβ0 hβ1 x₀ := by
  let hUniv : ∀ _ : Fin N → X, (Finset.univ : Finset (Fin N → U)).Nonempty :=
    fun _ ↦ Finset.univ_nonempty
  let V := conOptVal (fun _ ↦ Finset.univ) hUniv (vecTeamStep N T) (vecTeamStageCost N c) hβ0 hβ1
  let d := conGreedy (fun _ ↦ Finset.univ) hUniv (vecTeamStep N T) (vecTeamStageCost N c) hβ0 hβ1
  let πStar : (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF (Fin N → U) :=
    fun _ h ↦ PMF.pure (d (finHistCurrent h))
  have hatt : vecTeamCost N T c β x₀ πStar = V x₀ :=
    conGreedy_attains_conOptVal (fun _ ↦ Finset.univ) hUniv (vecTeamStep N T)
      (vecTeamStageCost N c) hβ0 hβ1 x₀
  let S_v : Set ℝ := {v | ∃ π, v = vecTeamCost N T c β x₀ π}
  have hlo : ∀ v ∈ S_v, V x₀ ≤ v := by
    rintro _ ⟨π, rfl⟩
    exact conOptVal_le_finHistCost (fun _ ↦ Finset.univ) hUniv (vecTeamStep N T)
      (vecTeamStageCost N c) hβ0 hβ1 x₀ fun _ _ _ _ ↦ Finset.mem_univ _
  rw [vecTeamOptCost_def]
  exact le_antisymm ((csInf_le ⟨V x₀, hlo⟩ ⟨πStar, rfl⟩).trans_eq hatt)
    (le_csInf ⟨_, πStar, rfl⟩ hlo)

/-- Every team policy has cost at least `vecTeamOptCost`. -/
theorem vecTeamOptCost_le_vecTeamCost [Fintype X] [Fintype U] [Nonempty U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : Fin N → X)
    (π : (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF (Fin N → U)) :
    vecTeamOptCost N T c β x₀ ≤ vecTeamCost N T c β x₀ π := by
  rw [vecTeamOptCost_eq_conOptVal N T c hβ0 hβ1 x₀, vecTeamCost_def]
  exact conOptVal_le_finHistCost (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
    (vecTeamStep N T) (vecTeamStageCost N c) hβ0 hβ1 x₀ fun _ _ _ _ ↦ Finset.mem_univ _

/-- Independently randomized agent policies achieve the exact same optimal value as general
jointly randomized team policies. -/
theorem vecTeamIndepOptCost_eq_vecTeamOptCost [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : Fin N → X) :
    vecTeamIndepOptCost N T c β x₀ = vecTeamOptCost N T c β x₀ := by
  let hUniv : ∀ _ : Fin N → X, (Finset.univ : Finset (Fin N → U)).Nonempty :=
    fun _ ↦ Finset.univ_nonempty
  let d := conGreedy (fun _ ↦ Finset.univ) hUniv (vecTeamStep N T) (vecTeamStageCost N c) hβ0 hβ1
  let γStar : Fin N → (t : ℕ) → FinHist (Fin N → X) (Fin N → U) t → PMF U :=
    fun i _ h ↦ PMF.pure (d (finHistCurrent h) i)
  have hpol : indepAgentTeamPolicy N γStar = fun _ h ↦ PMF.pure (d (finHistCurrent h)) :=
    funext fun _ ↦ funext fun h ↦ prodPMF_pure (d (finHistCurrent h))
  have hatt : vecTeamCost N T c β x₀ (indepAgentTeamPolicy N γStar) =
      vecTeamOptCost N T c β x₀ := by
    rw [hpol, vecTeamCost_def, conGreedy_attains_conOptVal, vecTeamOptCost_eq_conOptVal]
  let S_i : Set ℝ := {v | ∃ γ, v = vecTeamCost N T c β x₀ (indepAgentTeamPolicy N γ)}
  have hlo : ∀ v ∈ S_i, vecTeamOptCost N T c β x₀ ≤ v := by
    rintro _ ⟨γ, rfl⟩
    exact vecTeamOptCost_le_vecTeamCost N T c hβ0 hβ1 x₀ (indepAgentTeamPolicy N γ)
  rw [vecTeamIndepOptCost_def]
  exact le_antisymm ((csInf_le ⟨_, hlo⟩ ⟨γStar, rfl⟩).trans_eq hatt)
    (le_csInf ⟨_, γStar, rfl⟩ hlo)

end VectorTeamMDP

section MeasureValuedMDP

/-- Finite state space `\mathcal{P}_N(X)` of `N`-agent empirical distributions on `X`. -/
abbrev EmpState (X : Type*) (N : ℕ) [NeZero N] : Type _ := {μ : PMF X // isEmpiricalPMF N μ}

/-- Construct an `EmpState X N` from an `N`-agent state vector `xVec : Fin N → X`. -/
noncomputable def mkEmpState {X : Type*} {N : ℕ} [NeZero N] (xVec : Fin N → X) : EmpState X N :=
  ⟨empiricalPMF xVec, (isEmpiricalPMF_iff N (empiricalPMF xVec)).mpr ⟨xVec, rfl⟩⟩
@[simp] lemma coe_mkEmpState {X : Type*} {N : ℕ} [NeZero N] (xVec : Fin N → X) :
    (mkEmpState xVec).1 = empiricalPMF xVec := (rfl)

/-- Surjectivity of `mkEmpState : (Fin N → X) → EmpState X N`. -/
lemma mkEmpState_surjective {X : Type*} {N : ℕ} [NeZero N] :
    Function.Surjective (mkEmpState (X := X) (N := N)) := fun ⟨μ, hμ⟩ ↦ by
  obtain ⟨xVec, hx⟩ := (isEmpiricalPMF_iff N μ).mp hμ; exact ⟨xVec, Subtype.ext hx⟩

/-- Canonical `Fintype` instance on `EmpState X N` obtained from `mkEmpState` surjectivity. -/
noncomputable instance instFintypeEmpState (X : Type*) [Fintype X] (N : ℕ) [NeZero N] :
    Fintype (EmpState X N) :=
  let _ : DecidableEq (EmpState X N) := Classical.decEq _
  Fintype.ofSurjective mkEmpState mkEmpState_surjective

/-- Admissible finite action set `U(μ) ⊆ \mathcal{P}_N(X × U)` at empirical state `μ`. -/
noncomputable def empAdmActions {X : Type*} (U : Type*) [Fintype X] [Fintype U]
    {N : ℕ} [NeZero N] (μ : EmpState X N) : Finset (EmpState (X × U) N) :=
  @Finset.filter (EmpState (X × U) N) (fun Θ ↦ Θ.1.map Prod.fst = μ.1)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp] lemma mem_empAdmActions_iff {X U : Type*} [Fintype X] [Fintype U]
    {N : ℕ} [NeZero N] {μ : EmpState X N} {Θ : EmpState (X × U) N} :
    Θ ∈ empAdmActions U μ ↔ Θ.1.map Prod.fst = μ.1 := by simp [empAdmActions]

/-- `empAdmActions U μ` equals the image of `uVec ↦ mkEmpState (fun i ↦ (xVec i, uVec i))` for any
representative `xVec` with `empiricalPMF xVec = μ.1`. -/
lemma empAdmActions_eq_image {X U : Type*} [Fintype X] [Fintype U]
    {N : ℕ} [NeZero N] (μ : EmpState X N) {xVec : Fin N → X} (hx : empiricalPMF xVec = μ.1) :
    empAdmActions U μ =
      @Finset.image (Fin N → U) (EmpState (X × U) N) (Classical.decEq _)
        (fun uVec ↦ mkEmpState (fun i ↦ (xVec i, uVec i))) Finset.univ := by
  ext Θ; rw [mem_empAdmActions_iff, @Finset.mem_image _ _ (Classical.decEq _)]
  refine ⟨fun hmap ↦ ?_, ?_⟩
  · obtain ⟨xu, hxu⟩ := (isEmpiricalPMF_iff N Θ.1).mp Θ.2
    have hfst : empiricalPMF (Prod.fst ∘ xu) = empiricalPMF xVec := by
      rw [← empiricalPMF_map, hxu, hmap, hx]
    obtain ⟨σ, hσ⟩ := (empiricalPMF_eq_iff_exists_perm (Prod.fst ∘ xu) xVec).mp hfst
    refine ⟨fun i ↦ (xu (σ i)).2, Finset.mem_univ _, Subtype.ext ?_⟩
    rw [coe_mkEmpState, ← hxu, ← empiricalPMF_comp_equiv σ xu]
    exact congrArg empiricalPMF (funext fun i ↦ Prod.ext (congrFun hσ i).symm rfl)
  · rintro ⟨uVec, _, rfl⟩; rw [coe_mkEmpState, empiricalPMF_map]; exact hx

/-- Nonemptiness of `empAdmActions U μ` whenever `U` is nonempty. -/
lemma empAdmActions_nonempty {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    {N : ℕ} [NeZero N] (μ : EmpState X N) : (empAdmActions U μ).Nonempty := by
  obtain ⟨xVec, hx⟩ := (isEmpiricalPMF_iff N μ.1).mp μ.2
  refine ⟨mkEmpState (fun i ↦ (xVec i, Classical.arbitrary U)), ?_⟩
  rw [mem_empAdmActions_iff, coe_mkEmpState, empiricalPMF_map]; exact hx

/-- Transition kernel `η(· | μ, Θ)` of the measure-valued `N`-agent MDP on `EmpState X N`. -/
noncomputable def empMdpStep {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (μ : EmpState X N) (Θ : EmpState (X × U) N) :
    PMF (EmpState X N) :=
  @dite _ (Θ.1.map Prod.fst = μ.1) (Classical.propDecidable _)
    (fun _ ↦
      let hx := (isEmpiricalPMF_iff N Θ.1).mp Θ.2
      (prodPMF (fun i ↦ T (hx.choose i).1 (hx.choose i).2 μ.1)).map mkEmpState)
    (fun _ ↦ PMF.pure μ)

/-- Pushing `empMdpStep` to `PMF X` via `Subtype.val` recovers `empiricalTransitionKernel`. -/
theorem empMdpStep_map_val {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (μ : EmpState X N) (Θ : EmpState (X × U) N) :
    (empMdpStep N T μ Θ).map Subtype.val = empiricalTransitionKernel N T μ.1 Θ.1 := by
  classical
  dsimp only [empMdpStep]; rw [empiricalTransitionKernel_def]
  have hadm_iff : Θ.1 ∈ admissibleJointEmpirical N μ.1 ↔ Θ.1.map Prod.fst = μ.1 :=
    ⟨fun h ↦ (mem_admissibleJointEmpirical_iff.mp h).2,
     fun h ↦ mem_admissibleJointEmpirical_iff.mpr ⟨Θ.2, h⟩⟩
  split_ifs with hfst hadm hadm
  · rw [PMF.map_comp]; rfl
  · exact absurd (hadm_iff.mpr hfst) hadm
  · exact absurd (hadm_iff.mp hadm) hfst
  · exact PMF.pure_map Subtype.val μ

private lemma pmf_map_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {p q : PMF α} (h : p.map f = q.map f) : p = q := by
  classical
  ext a
  have happ (r : PMF α) : (r.map f) (f a) = r a := by
    rw [PMF.map_apply,
      tsum_eq_single a (fun b hba ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc (hf.ne hba.symm))]
    simp
  rw [← happ p, ← happ q, h]

/-- Evaluating `empMdpStep` on `mkEmpState xVec` pushes `vecTeamStep N T xVec uVec` forward. -/
theorem empMdpStep_mkEmpState {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (xVec : Fin N → X) (uVec : Fin N → U) :
    empMdpStep N T (mkEmpState xVec) (mkEmpState (fun i ↦ (xVec i, uVec i))) =
      (vecTeamStep N T xVec uVec).map mkEmpState := by
  apply pmf_map_injective Subtype.val_injective
  rw [empMdpStep_map_val, coe_mkEmpState, coe_mkEmpState,
    empiricalTransitionKernel_eq_map_prodPMF N T (empiricalPMF xVec) xVec uVec rfl,
    PMF.map_comp, vecTeamStep_def]; rfl

/-- Discounted expected cost `K_β^N(μ_0, g)` of a history-dependent measure-valued policy `g`. -/
noncomputable def measMdpCost {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : EmpState X N)
    (g : (t : ℕ) → FinHist (EmpState X N) (EmpState (X × U) N) t → PMF (EmpState (X × U) N)) :
    ℝ :=
  finHistCost (empMdpStep N T) (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) β μ₀ g
/-- Unfolding formula for `measMdpCost`. -/
lemma measMdpCost_def {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : EmpState X N)
    (g : (t : ℕ) → FinHist (EmpState X N) (EmpState (X × U) N) t → PMF (EmpState (X × U) N)) :
    measMdpCost N T c β μ₀ g =
      finHistCost (empMdpStep N T) (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) β μ₀ g := (rfl)

/-- Optimal discounted cost `K_β^{N,*}(μ_0)` of the measure-valued `N`-agent MDP. -/
noncomputable def measMdpOptCost {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : EmpState X N) : ℝ :=
  sInf {v | ∃ g : (t : ℕ) → FinHist (EmpState X N) (EmpState (X × U) N) t →
      PMF (EmpState (X × U) N),
    (∀ t h Θ, g t h Θ ≠ 0 → Θ ∈ empAdmActions U (finHistCurrent h)) ∧ v = measMdpCost N T c β μ₀ g}
/-- Unfolding formula for `measMdpOptCost`. -/
lemma measMdpOptCost_def {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : EmpState X N) :
    measMdpOptCost N T c β μ₀ =
      sInf {v | ∃ g : (t : ℕ) → FinHist (EmpState X N) (EmpState (X × U) N) t →
          PMF (EmpState (X × U) N),
        (∀ t h Θ, g t h Θ ≠ 0 → Θ ∈ empAdmActions U (finHistCurrent h)) ∧
          v = measMdpCost N T c β μ₀ g} := (rfl)

/-- `measMdpOptCost` equals the constrained Bellman fixed point `conOptVal` on `EmpState X N`. -/
theorem measMdpOptCost_eq_conOptVal {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ₀ : EmpState X N) :
    measMdpOptCost N T c β μ₀ =
      conOptVal (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
        (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1 μ₀ := by
  let V := conOptVal (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
    (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1
  let d := conGreedy (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
    (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1
  let gStar : (t : ℕ) → FinHist (EmpState X N) (EmpState (X × U) N) t →
      PMF (EmpState (X × U) N) := fun _ h ↦ PMF.pure (d (finHistCurrent h))
  have hg_adm : ∀ t h Θ, gStar t h Θ ≠ 0 → Θ ∈ empAdmActions U (finHistCurrent h) := by
    intro _ h Θ hne
    have heq : Θ = d (finHistCurrent h) := by
      by_contra hne'; exact hne (PMF.pure_apply_of_ne (d (finHistCurrent h)) Θ hne')
    rw [heq]; exact conGreedy_mem _ _ _ _ hβ0 hβ1 _
  have hatt : measMdpCost N T c β μ₀ gStar = V μ₀ :=
    conGreedy_attains_conOptVal (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
      (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1 μ₀
  let S_m : Set ℝ := {v | ∃ g, (∀ t h Θ, g t h Θ ≠ 0 → Θ ∈ empAdmActions U (finHistCurrent h)) ∧
    v = measMdpCost N T c β μ₀ g}
  have hlo : ∀ v ∈ S_m, V μ₀ ≤ v := by
    rintro _ ⟨g, hg, rfl⟩
    exact conOptVal_le_finHistCost (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
      (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1 μ₀ hg
  rw [measMdpOptCost_def]
  exact le_antisymm ((csInf_le ⟨V μ₀, hlo⟩ ⟨gStar, hg_adm, rfl⟩).trans_eq hatt)
    (le_csInf ⟨_, gStar, hg_adm, rfl⟩ hlo)

/-- Bellman inequality for `measMdpOptCost` at any `Θ ∈ empAdmActions U μ`. -/
theorem measMdpOptCost_le_bellman {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : EmpState X N)
    {Θ : EmpState (X × U) N} (hΘ : Θ ∈ empAdmActions U μ) :
    measMdpOptCost N T c β μ ≤ empiricalStageCost c μ.1 Θ.1 +
      β * ∑ μ' : EmpState X N, (empMdpStep N T μ Θ μ').toReal * measMdpOptCost N T c β μ' := by
  simp_rw [measMdpOptCost_eq_conOptVal N T c hβ0 hβ1]
  exact conOptVal_le_bellman (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
    (fun ν Ψ ↦ empiricalStageCost c ν.1 Ψ.1) hβ0 hβ1 μ hΘ

/-- Shifting `c` by a constant `a` shifts `measMdpOptCost` by `a / (1 - β)`. -/
theorem measMdpOptCost_add_const {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a : ℝ) (μ₀ : EmpState X N) :
    measMdpOptCost N T (fun x u ν ↦ c x u ν + a) β μ₀ =
      measMdpOptCost N T c β μ₀ + a / (1 - β) := by
  let V := conOptVal (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
    (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1
  have hfix : conBellmanOp (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
      (fun μ Θ ↦ empiricalStageCost (fun x u ν ↦ c x u ν + a) μ.1 Θ.1) β
      (fun μ ↦ V μ + a / (1 - β)) = fun μ ↦ V μ + a / (1 - β) := funext fun μ ↦ by
    let f₀ (Θ : EmpState (X × U) N) : ℝ :=
      empiricalStageCost c μ.1 Θ.1 + β * ∑ μ', (empMdpStep N T μ Θ μ').toReal * V μ'
    have hst (Θ : EmpState (X × U) N) :
        empiricalStageCost (fun x u ν ↦ c x u ν + a) μ.1 Θ.1 +
          β * ∑ μ', (empMdpStep N T μ Θ μ').toReal * (V μ' + a / (1 - β)) =
        f₀ Θ + a / (1 - β) := by
      dsimp only [f₀]; rw [empiricalStageCost_def, empiricalStageCost_def]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one Θ.1,
        PMF.sum_toReal_eq_one (empMdpStep N T μ Θ), one_mul]
      field_simp [(sub_pos.mpr hβ1).ne']; ring
    have hb := congrFun (conBellmanOp_conOptVal (empAdmActions U) empAdmActions_nonempty
      (empMdpStep N T) (fun ν Ψ ↦ empiricalStageCost c ν.1 Ψ.1) hβ0 hβ1) μ
    rw [conBellmanOp_def] at hb ⊢; simp_rw [hst]
    change (empAdmActions U μ).inf' (empAdmActions_nonempty μ) f₀ = V μ at hb; rw [← hb]
    refine le_antisymm ?_ ?_
    · obtain ⟨Θ, hΘ, heq⟩ := Finset.exists_mem_eq_inf' (empAdmActions_nonempty μ) f₀
      rw [heq]; exact Finset.inf'_le (fun Ψ ↦ f₀ Ψ + a / (1 - β)) hΘ
    · rw [Finset.le_inf'_iff]; intro Θ hΘ; linarith [Finset.inf'_le f₀ hΘ]
  rw [measMdpOptCost_eq_conOptVal N T _ hβ0 hβ1, measMdpOptCost_eq_conOptVal N T c hβ0 hβ1,
    ← congrFun (eq_conOptVal_of_fixedPt _ _ _ _ hβ0 hβ1 hfix) μ₀]

end MeasureValuedMDP

section MeasureValuedReduction

/-- Value equivalence between the measure-valued `N`-agent MDP and the `N`-agent vector team MDP:
`measMdpOptCost N T c β (mkEmpState x₀) = vecTeamOptCost N T c β x₀` for all `0 ≤ β < 1`. -/
theorem thm1_1_value_eq {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : Fin N → X) :
    measMdpOptCost N T c β (mkEmpState x₀) = vecTeamOptCost N T c β x₀ := by
  classical
  let Vm := conOptVal (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
    (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1
  let W : (Fin N → X) → ℝ := fun xVec ↦ Vm (mkEmpState xVec)
  have hfixed : conBellmanOp (fun _ : Fin N → X ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
      (vecTeamStep N T) (vecTeamStageCost N c) β W = W := funext fun xVec ↦ by
    let Φ : (Fin N → U) → EmpState (X × U) N := fun uVec ↦ mkEmpState (fun i ↦ (xVec i, uVec i))
    let gm (Θ : EmpState (X × U) N) : ℝ := empiricalStageCost c (mkEmpState xVec).1 Θ.1 +
      β * ∑ μ' : EmpState X N, (empMdpStep N T (mkEmpState xVec) Θ μ').toReal * Vm μ'
    have hterm (uVec : Fin N → U) : vecTeamStageCost N c xVec uVec +
        β * ∑ x' : Fin N → X, (vecTeamStep N T xVec uVec x').toReal * W x' = gm (Φ uVec) := by
      dsimp only [gm, W]
      rw [coe_mkEmpState, coe_mkEmpState, empiricalStageCost_empiricalPMF, ← vecTeamStageCost_def,
        empMdpStep_mkEmpState, sum_map_toReal_mul]
    have himg : empAdmActions U (mkEmpState xVec) = Finset.univ.image Φ := by
      convert empAdmActions_eq_image (mkEmpState xVec) rfl
    have hbell := congrFun (conBellmanOp_conOptVal (empAdmActions U) empAdmActions_nonempty
      (empMdpStep N T) (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1) (mkEmpState xVec)
    rw [conBellmanOp_def] at hbell ⊢; simp_rw [hterm]
    change (empAdmActions U (mkEmpState xVec)).inf' (empAdmActions_nonempty (mkEmpState xVec))
      gm = W xVec at hbell
    rw [← hbell]; refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; intro Θ hΘ
      rw [himg, Finset.mem_image] at hΘ; obtain ⟨uVec, _, rfl⟩ := hΘ
      exact Finset.inf'_le (fun u ↦ gm (Φ u)) (Finset.mem_univ uVec)
    · rw [Finset.le_inf'_iff]; intro uVec _
      exact Finset.inf'_le gm (by rw [himg]; exact Finset.mem_image_of_mem Φ (Finset.mem_univ uVec))
  have heq := eq_conOptVal_of_fixedPt (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
    (vecTeamStep N T) (vecTeamStageCost N c) hβ0 hβ1 hfixed
  rw [measMdpOptCost_eq_conOptVal N T c hβ0 hβ1, vecTeamOptCost_eq_conOptVal N T c hβ0 hβ1, ← heq]

/-- Existence of an optimal stationary Markov policy `gStar` for the measure-valued `N`-agent MDP
and coordinated agent-level Markov policies `γ^1, ..., γ^N` attaining `vecTeamOptCost`. -/
theorem thm1_1_optimal_stationary_policy {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (gStar : EmpState X N → EmpState (X × U) N) (γCoord : Fin N → (Fin N → X) → U),
      (∀ μ, gStar μ ∈ empAdmActions U μ) ∧
      (∀ μ₀, measMdpCost N T c β μ₀ (fun _ h ↦ PMF.pure (gStar (finHistCurrent h))) =
        measMdpOptCost N T c β μ₀) ∧
      (∀ xVec, mkEmpState (fun i ↦ (xVec i, γCoord i xVec)) = gStar (mkEmpState xVec)) ∧
      (∀ x₀, vecTeamCost N T c β x₀
        (indepAgentTeamPolicy N (fun i _ h ↦ PMF.pure (γCoord i (finHistCurrent h)))) =
        vecTeamOptCost N T c β x₀) := by
  classical
  let gStar := conGreedy (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
    (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1
  have hmem (μ : EmpState X N) : gStar μ ∈ empAdmActions U μ := conGreedy_mem _ _ _ _ hβ0 hβ1 μ
  have hex (xVec : Fin N → X) :
      ∃ uVec : Fin N → U, mkEmpState (fun i ↦ (xVec i, uVec i)) = gStar (mkEmpState xVec) := by
    have hm := hmem (mkEmpState xVec)
    rw [empAdmActions_eq_image (mkEmpState xVec) rfl, @Finset.mem_image _ _ (Classical.decEq _)]
      at hm
    obtain ⟨uVec, _, hu⟩ := hm; exact ⟨uVec, hu⟩
  let dCoord : (Fin N → X) → Fin N → U := fun xVec ↦ (hex xVec).choose
  let Vm := conOptVal (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
    (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1
  refine ⟨gStar, fun i xVec ↦ dCoord xVec i, hmem, fun μ₀ ↦ ?_, fun xVec ↦ (hex xVec).choose_spec,
    fun x₀ ↦ ?_⟩
  · rw [measMdpCost_def, conGreedy_attains_conOptVal, measMdpOptCost_eq_conOptVal]
  · have hpol : indepAgentTeamPolicy N (fun i _ h ↦ PMF.pure (dCoord (finHistCurrent h) i)) =
        fun _ h ↦ PMF.pure (dCoord (finHistCurrent h)) :=
      funext fun _ ↦ funext fun h ↦ prodPMF_pure (dCoord (finHistCurrent h))
    rw [hpol, vecTeamCost_def, ← thm1_1_value_eq N T c hβ0 hβ1 x₀,
      measMdpOptCost_eq_conOptVal N T c hβ0 hβ1]
    refine finHistCost_detMarkov_eq_of_bellman (vecTeamStep N T) (vecTeamStageCost N c)
      hβ0 hβ1 (d := dCoord) (V := fun xVec ↦ Vm (mkEmpState xVec)) (fun xVec ↦ ?_) x₀
    have hd : mkEmpState (fun i ↦ (xVec i, dCoord xVec i)) = gStar (mkEmpState xVec) :=
      (hex xVec).choose_spec
    have hgb := conGreedy_bellman (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
      (fun μ Θ ↦ empiricalStageCost c μ.1 Θ.1) hβ0 hβ1 (mkEmpState xVec)
    rw [vecTeamStageCost_def, ← empiricalStageCost_empiricalPMF, ← coe_mkEmpState,
      ← coe_mkEmpState (fun i ↦ (xVec i, dCoord xVec i)), ← sum_map_toReal_mul,
      ← empMdpStep_mkEmpState, hd]
    exact hgb

end MeasureValuedReduction

section SymmetricExecution

/-- Single-step joint state distribution of `N` agents under symmetric randomized policy `γ`. -/
noncomputable def symStepLaw {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (xVec : Fin N → X) (γ : X → PMF U) : PMF (Fin N → X) :=
  prodPMF (fun i ↦ policyStepKernel T (empiricalPMF xVec) γ (xVec i))
/-- Unfolding formula for `symStepLaw`. -/
lemma symStepLaw_def {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (xVec : Fin N → X) (γ : X → PMF U) :
    symStepLaw N T xVec γ =
      prodPMF (fun i ↦ policyStepKernel T (empiricalPMF xVec) γ (xVec i)) := (rfl)

private lemma prodPMF_bind_vecTeamStep {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (xVec : Fin N → X) (γ : X → PMF U) :
    (prodPMF (fun i ↦ γ (xVec i))).bind (vecTeamStep N T xVec) = symStepLaw N T xVec γ := by
  ext yVec; rw [PMF.bind_apply, symStepLaw_def, prodPMF_apply, tsum_fintype]
  simp_rw [vecTeamStep_def, prodPMF_apply, policyStepKernel_def, PMF.bind_apply, tsum_fintype,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i u ↦ γ (xVec i) u * T (xVec i) u (empiricalPMF xVec) (yVec i)).symm

private lemma sum_prodPMF_vecTeamStageCost {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (c : X → U → PMF X → ℝ) (xVec : Fin N → X) (γ : X → PMF U) :
    ∑ uVec : Fin N → U,
        (prodPMF (fun i ↦ γ (xVec i)) uVec).toReal * vecTeamStageCost N c xVec uVec =
      meanFieldCost c (empiricalPMF xVec) γ := by
  have coord (i : Fin N) : ∑ uVec : Fin N → U,
      (prodPMF (fun j ↦ γ (xVec j)) uVec).toReal * c (xVec i) (uVec i) (empiricalPMF xVec) =
      ∑ u : U, (γ (xVec i) u).toReal * c (xVec i) u (empiricalPMF xVec) := by
    have hm := sum_map_toReal_mul (prodPMF fun j ↦ γ (xVec j)) (fun uVec ↦ uVec i)
      (fun u ↦ c (xVec i) u (empiricalPMF xVec))
    rw [map_eval_prodPMF] at hm; exact hm.symm
  have hswap : ∑ uVec : Fin N → U,
      (prodPMF (fun i ↦ γ (xVec i)) uVec).toReal * vecTeamStageCost N c xVec uVec =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ uVec : Fin N → U,
        (prodPMF (fun j ↦ γ (xVec j)) uVec).toReal * c (xVec i) (uVec i) (empiricalPMF xVec) := by
    simp_rw [vecTeamStageCost_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun uVec _ ↦ by ring
  rw [hswap]; simp_rw [coord]
  have hemp := sum_map_toReal_mul (uniformFinPMF N) xVec
    (fun x ↦ ∑ u : U, (γ x u).toReal * c x u (empiricalPMF xVec))
  rw [← empiricalPMF_def, ← meanFieldCost_def] at hemp; rw [hemp]
  simp_rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]

/-- Joint `N`-agent state distribution at step `t` under symmetric open-loop `γSeq`. -/
noncomputable def symOpenStateLaw {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γSeq : ℕ → X → PMF U) (x₀ : Fin N → X) : ℕ → PMF (Fin N → X)
  | 0 => PMF.pure x₀
  | t + 1 => (symOpenStateLaw N T γSeq x₀ t).bind fun xVec ↦ symStepLaw N T xVec (γSeq t)
@[simp] lemma symOpenStateLaw_zero {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γSeq : ℕ → X → PMF U) (x₀ : Fin N → X) :
    symOpenStateLaw N T γSeq x₀ 0 = PMF.pure x₀ := (rfl)
@[simp] lemma symOpenStateLaw_succ {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γSeq : ℕ → X → PMF U) (x₀ : Fin N → X) (t : ℕ) :
    symOpenStateLaw N T γSeq x₀ (t + 1) =
      (symOpenStateLaw N T γSeq x₀ t).bind fun xVec ↦ symStepLaw N T xVec (γSeq t) := (rfl)

/-- Joint `N`-agent state distribution at step `t` under symmetric closed-loop `g`. -/
noncomputable def symClosedStateLaw {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (g : PMF X → X → PMF U) (x₀ : Fin N → X) : ℕ → PMF (Fin N → X)
  | 0 => PMF.pure x₀
  | t + 1 => (symClosedStateLaw N T g x₀ t).bind fun xVec ↦
      symStepLaw N T xVec (g (empiricalPMF xVec))
@[simp] lemma symClosedStateLaw_zero {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (g : PMF X → X → PMF U) (x₀ : Fin N → X) :
    symClosedStateLaw N T g x₀ 0 = PMF.pure x₀ := (rfl)
@[simp] lemma symClosedStateLaw_succ {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (g : PMF X → X → PMF U) (x₀ : Fin N → X) (t : ℕ) :
    symClosedStateLaw N T g x₀ (t + 1) = (symClosedStateLaw N T g x₀ t).bind fun xVec ↦
      symStepLaw N T xVec (g (empiricalPMF xVec)) := (rfl)

/-- Finite-population discounted cost when `N` agents execute symmetric open-loop `γSeq`. -/
noncomputable def symOpenLoopCost {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X)
    (γSeq : ℕ → X → PMF U) : ℝ :=
  vecTeamCost N T c β x₀ (fun t h ↦ prodPMF (fun i ↦ γSeq t (finHistCurrent h i)))
/-- Unfolding formula for `symOpenLoopCost`. -/
lemma symOpenLoopCost_def {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X)
    (γSeq : ℕ → X → PMF U) : symOpenLoopCost N T c β x₀ γSeq =
      vecTeamCost N T c β x₀ (fun t h ↦ prodPMF (fun i ↦ γSeq t (finHistCurrent h i))) := (rfl)

/-- Finite-population discounted cost when `N` agents execute symmetric closed-loop `g`. -/
noncomputable def symClosedLoopCost {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X)
    (g : PMF X → X → PMF U) : ℝ :=
  vecTeamCost N T c β x₀
    (fun _ h ↦ prodPMF (fun i ↦ g (empiricalPMF (finHistCurrent h)) (finHistCurrent h i)))
/-- Unfolding formula for `symClosedLoopCost`. -/
lemma symClosedLoopCost_def {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X)
    (g : PMF X → X → PMF U) : symClosedLoopCost N T c β x₀ g = vecTeamCost N T c β x₀
      (fun _ h ↦ prodPMF (fun i ↦ g (empiricalPMF (finHistCurrent h)) (finHistCurrent h i))) :=
  (rfl)

private lemma vecTeamStageCost_add_const {X U : Type*} (N : ℕ) [NeZero N]
    (c : X → U → PMF X → ℝ) (a : ℝ) :
    vecTeamStageCost N (fun x u ν ↦ c x u ν + a) = fun xVec uVec ↦
      vecTeamStageCost N c xVec uVec + a := by
  funext xVec uVec
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [vecTeamStageCost_def, vecTeamStageCost_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- Shifting `c` by `a` shifts `symOpenLoopCost` by `a / (1 - β)`. -/
theorem symOpenLoopCost_add_const {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (a : ℝ) (x₀ : Fin N → X) (γSeq : ℕ → X → PMF U) :
    symOpenLoopCost N T (fun x u ν ↦ c x u ν + a) β x₀ γSeq =
      symOpenLoopCost N T c β x₀ γSeq + a / (1 - β) := by
  rw [symOpenLoopCost_def, symOpenLoopCost_def, vecTeamCost_def, vecTeamCost_def,
    vecTeamStageCost_add_const]
  exact finHistCost_add_const _ _ hβ0 hβ1 a x₀ _

/-- Shifting `c` by `a` shifts `symClosedLoopCost` by `a / (1 - β)`. -/
theorem symClosedLoopCost_add_const {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (a : ℝ) (x₀ : Fin N → X) (g : PMF X → X → PMF U) :
    symClosedLoopCost N T (fun x u ν ↦ c x u ν + a) β x₀ g =
      symClosedLoopCost N T c β x₀ g + a / (1 - β) := by
  rw [symClosedLoopCost_def, symClosedLoopCost_def, vecTeamCost_def, vecTeamCost_def,
    vecTeamStageCost_add_const]
  exact finHistCost_add_const _ _ hβ0 hβ1 a x₀ _

/-- `symOpenLoopCost` expressed as the discounted expectation of `meanFieldCost` along
`symOpenStateLaw`. -/
theorem symOpenLoopCost_eq_tsum {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X)
    (γSeq : ℕ → X → PMF U) :
    symOpenLoopCost N T c β x₀ γSeq = ∑' t : ℕ, β ^ t * ∑ xVec : Fin N → X,
      (symOpenStateLaw N T γSeq x₀ t xVec).toReal *
        meanFieldCost c (empiricalPMF xVec) (γSeq t) := by
  have hlaw (t : ℕ) :
      markovStateLaw (vecTeamStep N T) (fun k xVec ↦ prodPMF (fun i ↦ γSeq k (xVec i))) x₀ t =
        symOpenStateLaw N T γSeq x₀ t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [ih, prodPMF_bind_vecTeamStep]
  rw [symOpenLoopCost_def, vecTeamCost_def, finHistCost_markov (vecTeamStep N T)
    (vecTeamStageCost N c) β (fun k xVec ↦ prodPMF (fun i ↦ γSeq k (xVec i))) x₀]
  exact tsum_congr fun t ↦ by rw [hlaw t]; simp_rw [sum_prodPMF_vecTeamStageCost]

/-- `symClosedLoopCost` expressed as the discounted expectation of `meanFieldCost` along
`symClosedStateLaw`. -/
theorem symClosedLoopCost_eq_tsum {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (x₀ : Fin N → X)
    (g : PMF X → X → PMF U) :
    symClosedLoopCost N T c β x₀ g = ∑' t : ℕ, β ^ t * ∑ xVec : Fin N → X,
      (symClosedStateLaw N T g x₀ t xVec).toReal *
        meanFieldCost c (empiricalPMF xVec) (g (empiricalPMF xVec)) := by
  have hlaw (t : ℕ) : markovStateLaw (vecTeamStep N T)
      (fun _ xVec ↦ prodPMF (fun i ↦ g (empiricalPMF xVec) (xVec i))) x₀ t =
        symClosedStateLaw N T g x₀ t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [ih, prodPMF_bind_vecTeamStep]
  rw [symClosedLoopCost_def, vecTeamCost_def, finHistCost_markov (vecTeamStep N T)
    (vecTeamStageCost N c) β (fun _ xVec ↦ prodPMF (fun i ↦ g (empiricalPMF xVec) (xVec i))) x₀]
  exact tsum_congr fun t ↦ by rw [hlaw t]; simp_rw [sum_prodPMF_vecTeamStageCost]

/-- Optimality lower bound: `measMdpOptCost ≤ symOpenLoopCost` for `0 ≤ β < 1`. -/
theorem measMdpOptCost_le_symOpenLoopCost {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : Fin N → X) (γSeq : ℕ → X → PMF U) :
    measMdpOptCost N T c β (mkEmpState x₀) ≤ symOpenLoopCost N T c β x₀ γSeq := by
  rw [thm1_1_value_eq N T c hβ0 hβ1 x₀, symOpenLoopCost_def]
  exact vecTeamOptCost_le_vecTeamCost N T c hβ0 hβ1 x₀ _

/-- Optimality lower bound: `measMdpOptCost ≤ symClosedLoopCost` for `0 ≤ β < 1`. -/
theorem measMdpOptCost_le_symClosedLoopCost {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : Fin N → X) (g : PMF X → X → PMF U) :
    measMdpOptCost N T c β (mkEmpState x₀) ≤ symClosedLoopCost N T c β x₀ g := by
  rw [thm1_1_value_eq N T c hβ0 hβ1 x₀, symClosedLoopCost_def]
  exact vecTeamOptCost_le_vecTeamCost N T c hβ0 hβ1 x₀ _

private lemma symStepLaw_comp_perm {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (xVec : Fin N → X) (γ : X → PMF U) (σ : Equiv.Perm (Fin N)) :
    symStepLaw N T (xVec ∘ σ) γ = (symStepLaw N T xVec γ).map (fun y ↦ y ∘ σ) := by
  classical
  ext z; rw [PMF.map_apply]
  have huniq (y : Fin N → X) : z = y ∘ σ ↔ y = z ∘ σ.symm :=
    ⟨fun h ↦ funext fun j ↦ by simpa using (congrFun h (σ.symm j)).symm,
     fun h ↦ funext fun i ↦ by simpa using (congrFun h (σ i)).symm⟩
  simp_rw [huniq]
  rw [tsum_eq_single (z ∘ σ.symm) (fun _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy)]
  simp only [↓reduceIte, symStepLaw_def, empiricalPMF_comp_equiv, prodPMF_apply]
  simpa [Function.comp_apply] using
    (Equiv.prod_comp σ fun j ↦ policyStepKernel T (empiricalPMF xVec) γ (xVec j) (z (σ.symm j)))

/-- Permutation invariance of `symOpenLoopCost` across initial states with equal empirical law. -/
theorem symOpenLoopCost_eq_of_empiricalPMF_eq {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ)
    {x₀ y₀ : Fin N → X} (hxy : empiricalPMF x₀ = empiricalPMF y₀) (γSeq : ℕ → X → PMF U) :
    symOpenLoopCost N T c β x₀ γSeq = symOpenLoopCost N T c β y₀ γSeq := by
  obtain ⟨σ, rfl⟩ := (empiricalPMF_eq_iff_exists_perm x₀ y₀).mp hxy
  have hlaw (t : ℕ) : symOpenStateLaw N T γSeq (x₀ ∘ σ) t =
      (symOpenStateLaw N T γSeq x₀ t).map (fun y ↦ y ∘ σ) := by
    induction t with
    | zero => simp [PMF.pure_map]
    | succ t ih =>
      rw [symOpenStateLaw_succ, symOpenStateLaw_succ, ih, PMF.bind_map, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun xVec ↦ symStepLaw_comp_perm N T xVec (γSeq t) σ)
  rw [symOpenLoopCost_eq_tsum, symOpenLoopCost_eq_tsum]
  refine tsum_congr fun t ↦ congrArg (β ^ t * ·) ?_
  rw [hlaw t, sum_map_toReal_mul]
  exact Finset.sum_congr rfl fun xVec _ ↦ by rw [empiricalPMF_comp_equiv]

/-- Permutation invariance of `symClosedLoopCost` across initial states with equal empirical law. -/
theorem symClosedLoopCost_eq_of_empiricalPMF_eq {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ)
    {x₀ y₀ : Fin N → X} (hxy : empiricalPMF x₀ = empiricalPMF y₀) (g : PMF X → X → PMF U) :
    symClosedLoopCost N T c β x₀ g = symClosedLoopCost N T c β y₀ g := by
  obtain ⟨σ, rfl⟩ := (empiricalPMF_eq_iff_exists_perm x₀ y₀).mp hxy
  have hlaw (t : ℕ) : symClosedStateLaw N T g (x₀ ∘ σ) t =
      (symClosedStateLaw N T g x₀ t).map (fun y ↦ y ∘ σ) := by
    induction t with
    | zero => simp [PMF.pure_map]
    | succ t ih =>
      rw [symClosedStateLaw_succ, symClosedStateLaw_succ, ih, PMF.bind_map, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun xVec ↦ ?_)
      dsimp only [Function.comp_apply]; rw [empiricalPMF_comp_equiv]
      exact symStepLaw_comp_perm N T xVec (g (empiricalPMF xVec)) σ
  rw [symClosedLoopCost_eq_tsum, symClosedLoopCost_eq_tsum]
  refine tsum_congr fun t ↦ congrArg (β ^ t * ·) ?_
  rw [hlaw t, sum_map_toReal_mul]
  exact Finset.sum_congr rfl fun xVec _ ↦ by rw [empiricalPMF_comp_equiv]

/-- Exact Bellman equation for `symClosedLoopCost` when `0 ≤ β < 1`. -/
theorem symClosedLoopCost_bellman {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x₀ : Fin N → X) (g : PMF X → X → PMF U) :
    symClosedLoopCost N T c β x₀ g =
      meanFieldCost c (empiricalPMF x₀) (g (empiricalPMF x₀)) +
        β * ∑ x₁ : Fin N → X,
          (symStepLaw N T x₀ (g (empiricalPMF x₀)) x₁).toReal *
            symClosedLoopCost N T c β x₁ g := by
  simpa only [symClosedLoopCost_def, vecTeamCost_def, sum_prodPMF_vecTeamStageCost,
    prodPMF_bind_vecTeamStep] using
    finHistCost_stationary_bellman (vecTeamStep N T) (vecTeamStageCost N c) hβ0 hβ1
      (fun xVec ↦ prodPMF (fun i ↦ g (empiricalPMF xVec) (xVec i))) x₀

end SymmetricExecution

section LocalPolicyCounterexample

private noncomputable def ceLocalT (x : Fin 3) (u : Fin 2) (_ : PMF (Fin 3)) : PMF (Fin 3) :=
  if x = 0 then PMF.pure 0 else if x = 1 then PMF.pure u.castSucc else uniformFin2.map Fin.castSucc

private noncomputable def ceLocalCost (_ : Fin 3) (_ : Fin 2) (μ : PMF (Fin 3)) : ℝ :=
  |(μ 0).toReal - 2 / 3|

private def ceLocalInit : Fin 3 → Fin 3 := fun _ ↦ 2

private def ceCoordAct (xVec : Fin 3 → Fin 3) (i : Fin 3) : Fin 2 :=
  if (Finset.univ.filter fun j : Fin 3 ↦ xVec j = 0).card +
      (Finset.univ.filter fun j : Fin 3 ↦ j < i ∧ xVec j = 1).card < 2 then 0 else 1

private def ceCoordNext (xVec : Fin 3 → Fin 3) (i : Fin 3) : Fin 3 :=
  if xVec i = 0 then 0 else (ceCoordAct xVec i).castSucc

private lemma ceLocalCost_isLipschitz : IsLipschitzCost ceLocalCost 1 := by
  rw [isLipschitzCost_iff]; intro _ _ μ μ'
  have hsumμ := PMF.sum_toReal_eq_one μ; rw [Fin.sum_univ_three] at hsumμ
  have hsumμ' := PMF.sum_toReal_eq_one μ'; rw [Fin.sum_univ_three] at hsumμ'
  have habs0 : |(μ 0).toReal - (μ' 0).toReal| ≤
      |(μ 1).toReal - (μ' 1).toReal| + |(μ 2).toReal - (μ' 2).toReal| := by
    have h0 : (μ 0).toReal - (μ' 0).toReal =
      -(((μ 1).toReal - (μ' 1).toReal) + ((μ 2).toReal - (μ' 2).toReal)) := by linarith
    rw [h0, abs_neg]; exact abs_add_le _ _
  have htri : |(|(μ 0).toReal - 2 / 3|) - (|(μ' 0).toReal - 2 / 3|)| ≤
      |(μ 0).toReal - (μ' 0).toReal| := by
    have h := abs_abs_sub_abs_le_abs_sub ((μ 0).toReal - 2 / 3) ((μ' 0).toReal - 2 / 3)
    rwa [show (μ 0).toReal - 2 / 3 - ((μ' 0).toReal - 2 / 3) = (μ 0).toReal - (μ' 0).toReal
      by ring] at h
  rw [pmfTvDist_def, Fin.sum_univ_three]; dsimp only [ceLocalCost]; linarith

private lemma ceLocal_pair_poly (p₀ p₁ p₂ : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) (hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 1) :
    3 / 4 ≤ (p₀ * p₁ + (1 - p₀) * (1 - p₁)) +
      (p₀ * p₂ + (1 - p₀) * (1 - p₂)) + (p₁ * p₂ + (1 - p₁) * (1 - p₂)) := by
  have hid : (p₀ * p₁ + (1 - p₀) * (1 - p₁)) +
      (p₀ * p₂ + (1 - p₀) * (1 - p₂)) + (p₁ * p₂ + (1 - p₁) * (1 - p₂)) =
      3 / 4 + (p₀ + p₁ + p₂ - 3 / 2) ^ 2 +
        p₀ * (1 - p₀) + p₁ * (1 - p₁) + p₂ * (1 - p₂) := by ring
  rw [hid]; nlinarith [sq_nonneg (p₀ + p₁ + p₂ - 3 / 2), hp₀.1, hp₀.2, hp₁.1, hp₁.2, hp₂.1, hp₂.2]

private lemma ceLocal_detStep (xVec : Fin 3 → Fin 3) (hx2 : ∀ i, xVec i ≠ 2)
    (uVec : Fin 3 → Fin 2) :
    vecTeamStep 3 ceLocalT xVec uVec =
      PMF.pure (fun i ↦ if xVec i = 0 then (0 : Fin 3) else (uVec i).castSucc) := by
  rw [vecTeamStep_def]
  have hpt (i : Fin 3) : ceLocalT (xVec i) (uVec i) (empiricalPMF xVec) =
      PMF.pure (if xVec i = 0 then (0 : Fin 3) else (uVec i).castSucc) := by
    have hi2 := hx2 i
    fin_cases i <;> revert hi2 <;> (generalize xVec _ = a; fin_cases a <;> simp [ceLocalT])
  simp_rw [hpt]; exact prodPMF_pure _

private lemma ceCoordNext_step_spec (xVec : Fin 3 → Fin 3) (hx2 : ∀ i, xVec i ≠ 2)
    (hne0 : xVec ≠ fun _ ↦ 0) :
    (∀ i, ceCoordNext xVec i ≠ 2) ∧
      (Finset.univ.filter fun i : Fin 3 ↦ ceCoordNext xVec i = 0).card = 2 := by
  have h01 (i : Fin 3) : xVec i = 0 ∨ xVec i = 1 := by
    have hi := hx2 i
    match h : xVec i with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | 2 => exact absurd h hi
  have hx : xVec = ![xVec 0, xVec 1, xVec 2] := by
    ext i; fin_cases i <;> rfl
  rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1 <;> rcases h01 2 with h2 | h2
  · exact absurd (by funext i; fin_cases i <;> simp [h0, h1, h2]) hne0
  all_goals rw [hx, h0, h1, h2]; decide

private lemma ceCoordNext_iter_spec : ∀ (k : ℕ) (xVec : Fin 3 → Fin 3),
    (∀ i, xVec i ≠ 2) → xVec ≠ (fun _ ↦ 0) →
    (∀ i, ceCoordNext^[k + 1] xVec i ≠ 2) ∧
      (Finset.univ.filter fun i : Fin 3 ↦ ceCoordNext^[k + 1] xVec i = 0).card = 2
  | 0, xVec, hx2, hne0 => ceCoordNext_step_spec xVec hx2 hne0
  | k + 1, xVec, hx2, hne0 => by
    obtain ⟨hz2, hc⟩ := ceCoordNext_iter_spec k xVec hx2 hne0
    have hne : ceCoordNext^[k + 1] xVec ≠ (fun _ ↦ 0) := fun heq ↦ by
      rw [heq] at hc; exact absurd hc (by decide)
    rw [Function.iterate_succ_apply']
    exact ceCoordNext_step_spec _ hz2 hne

private lemma ceCoordNext_iter_zero : ∀ m : ℕ, ceCoordNext^[m] (fun _ ↦ 0) = fun _ ↦ 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', ceCoordNext_iter_zero m]; rfl

private lemma ceLocal_stageCost_eq (xVec : Fin 3 → Fin 3) (uVec : Fin 3 → Fin 2) :
    vecTeamStageCost 3 ceLocalCost xVec uVec = |(empiricalPMF xVec 0).toReal - 2 / 3| := by
  dsimp only [vecTeamStageCost, ceLocalCost]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma sum_fin3_fin2 (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ u : Fin 3 → Fin 2, f u = ∑ u₀ : Fin 2, ∑ u₁ : Fin 2, ∑ u₂ : Fin 2, f ![u₀, u₁, u₂] := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun ⟨u₀, u₁, u₂⟩ ↦ ![u₀, u₁, u₂]
      invFun := fun u ↦ (u 0, u 1, u 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun u ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rfl

/-- Three-agent counterexample (`N = 3`, `X = Fin 3`, `U = Fin 2`) showing that personalized
randomized local policies `γ^i : X → PMF X → PMF U` cannot achieve `vecTeamOptCost` for any
`0 < β < 1`, even under Lipschitz kernel and cost (`K_f = 0`, `K_c = 1`). -/
theorem counterexample_thm1_1_local_policy {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (T : Fin 3 → Fin 2 → PMF (Fin 3) → PMF (Fin 3))
      (c : Fin 3 → Fin 2 → PMF (Fin 3) → ℝ) (x₀ : Fin 3 → Fin 3),
      IsLipschitzKernel T 0 ∧ IsLipschitzCost c 1 ∧ IsBoundedCost c (2 / 3) ∧
      ∀ γLoc : Fin 3 → Fin 3 → PMF (Fin 3) → PMF (Fin 2),
        vecTeamOptCost 3 T c β x₀ <
          vecTeamCost 3 T c β x₀
            (indepAgentTeamPolicy (X := Fin 3) 3 fun i _ h ↦
              γLoc i (finHistCurrent h i) (empiricalPMF (finHistCurrent h))) := by
  refine ⟨ceLocalT, ceLocalCost, ceLocalInit,
    (isLipschitzKernel_iff _ _).mpr fun _ _ _ _ ↦ by simp [ceLocalT],
    ceLocalCost_isLipschitz, (isBoundedCost_iff _ _).mpr fun _ _ μ ↦ ?_, fun γLoc ↦ ?_⟩
  · have h0 : 0 ≤ (μ 0).toReal := ENNReal.toReal_nonneg
    have h1 : (μ 0).toReal ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_univ 0)).trans_eq μ.sum_toReal_eq_one
    dsimp only [ceLocalCost]; rw [abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · let z0 : Fin 3 → Fin 3 := fun _ ↦ 0
    let πLoc : ℕ → (Fin 3 → Fin 3) → PMF (Fin 3 → Fin 2) :=
      fun _ xVec ↦ prodPMF (fun i ↦ γLoc i (xVec i) (empiricalPMF xVec))
    let law1 : PMF (Fin 3 → Fin 3) := prodPMF (fun _ : Fin 3 ↦ uniformFin2.map Fin.castSucc)
    have hstep_init (uVec : Fin 3 → Fin 2) : vecTeamStep 3 ceLocalT ceLocalInit uVec = law1 := rfl
    have hstep_zero (uVec : Fin 3 → Fin 2) : vecTeamStep 3 ceLocalT z0 uVec = PMF.pure z0 :=
      ceLocal_detStep z0 (by decide) uVec
    have hstep_coord (xVec : Fin 3 → Fin 3) (hx2 : ∀ i, xVec i ≠ 2) :
        vecTeamStep 3 ceLocalT xVec (ceCoordAct xVec) = PMF.pure (ceCoordNext xVec) :=
      ceLocal_detStep xVec hx2 (ceCoordAct xVec)
    have hlaw1_loc : markovStateLaw (vecTeamStep 3 ceLocalT) πLoc ceLocalInit 1 = law1 := by
      rw [markovStateLaw_succ, markovStateLaw_zero, PMF.pure_bind]
      exact (πLoc 0 ceLocalInit).bind_const law1
    have hsupp_law1 (x₁ : Fin 3 → Fin 3) (hx₁ : law1 x₁ ≠ 0) : ∀ i, x₁ i ≠ 2 := fun i hi ↦
      hx₁ <| by
        rw [prodPMF_apply]; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hi, PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun b _ ↦ by fin_cases b <;> simp
    have hzero_emp : |(empiricalPMF z0 0).toReal - 2 / 3| = 1 / 3 := by
      rw [toReal_empiricalPMF_apply]
      have hc : (Finset.univ.filter fun i : Fin 3 ↦ z0 i = 0).card = 3 := rfl
      rw [hc]; norm_num
    have hcoord_law (k : ℕ) :
        finHistDetMarkov (vecTeamStep 3 ceLocalT) ceCoordAct ceLocalInit (k + 1) =
          law1.map (ceCoordNext^[k]) := by
      induction k with
      | zero =>
        rw [finHistDetMarkov_succ, finHistDetMarkov_zero, PMF.pure_bind, hstep_init]
        exact (PMF.map_id law1).symm
      | succ k ih =>
        rw [finHistDetMarkov_succ, ih, PMF.bind_map]; ext yVec
        rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        by_cases hx1 : law1 x₁ = 0
        · simp [hx1]
        · have hz2 : ∀ i, ceCoordNext^[k] x₁ i ≠ 2 := by
            cases k with
            | zero => exact hsupp_law1 x₁ hx1
            | succ k' =>
              by_cases hx0 : x₁ = z0
              · subst hx0; rw [ceCoordNext_iter_zero]; decide
              · exact (ceCoordNext_iter_spec k' x₁ (hsupp_law1 x₁ hx1) hx0).1
          dsimp only [Function.comp_apply]
          rw [hstep_coord _ hz2, Function.iterate_succ_apply', PMF.pure_apply]; split_ifs <;> simp
    have hcoord_t (t : ℕ) :
        ∑ s, (finHistDetMarkov (vecTeamStep 3 ceLocalT) ceCoordAct ceLocalInit (t + 2) s).toReal *
          |(empiricalPMF s 0).toReal - 2 / 3| = (law1 z0).toReal * (1 / 3) := by
      rw [show t + 2 = (t + 1) + 1 from rfl, hcoord_law (t + 1), sum_map_toReal_mul,
        Finset.sum_eq_single z0]
      · rw [ceCoordNext_iter_zero, hzero_emp]
      · intro x₁ _ hx0
        by_cases hx1 : law1 x₁ = 0
        · simp [hx1]
        · have hc := (ceCoordNext_iter_spec t x₁ (hsupp_law1 x₁ hx1) hx0).2
          rw [toReal_empiricalPMF_apply, hc]; norm_num
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hsimpl_loc (k : ℕ) (s : Fin 3 → Fin 3) :
        ∑ a, (πLoc k s a).toReal * vecTeamStageCost 3 ceLocalCost s a =
          |(empiricalPMF s 0).toReal - 2 / 3| := by
      simp_rw [ceLocal_stageCost_eq, ← Finset.sum_mul, PMF.sum_toReal_eq_one (πLoc k s), one_mul]
    have hloc_t (t : ℕ) : (law1 z0).toReal * (1 / 3) ≤
        ∑ s, (markovStateLaw (vecTeamStep 3 ceLocalT) πLoc ceLocalInit (t + 2) s).toReal *
          ∑ a, (πLoc (t + 2) s a).toReal * vecTeamStageCost 3 ceLocalCost s a := by
      have hprob_ge (k : ℕ) : (law1 z0).toReal ≤ (markovStateLaw
          (vecTeamStep 3 ceLocalT) πLoc ceLocalInit (k + 1) z0).toReal := by
        induction k with
        | zero => rw [hlaw1_loc]
        | succ k ih =>
          refine ih.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
          conv_rhs => rw [markovStateLaw_succ, PMF.bind_apply, tsum_fintype]
          refine (le_of_eq ?_).trans (Finset.single_le_sum (fun _ _ ↦ zero_le)
            (Finset.mem_univ z0))
          have hconst : (πLoc (k + 1) z0).bind (vecTeamStep 3 ceLocalT z0) = PMF.pure z0 := by
            rw [funext hstep_zero, PMF.bind_const]
          rw [hconst, PMF.pure_apply_self, mul_one]
      simp_rw [hsimpl_loc (t + 2)]
      refine (mul_le_mul_of_nonneg_right (hprob_ge (t + 1)) (by norm_num)).trans ?_
      rw [← hzero_emp]
      exact Finset.single_le_sum (f := fun s ↦
        (markovStateLaw (vecTeamStep 3 ceLocalT) πLoc ceLocalInit (t + 2) s).toReal *
          |(empiricalPMF s 0).toReal - 2 / 3|)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Finset.mem_univ z0)
    let sA : Fin 3 → Fin 3 := ![1, 1, 0]
    let sB : Fin 3 → Fin 3 := ![1, 0, 1]
    let sC : Fin 3 → Fin 3 := ![0, 1, 1]
    let μStar : PMF (Fin 3) := empiricalPMF sA
    have hμB : empiricalPMF sB = μStar :=
      (empiricalPMF_eq_iff_exists_perm _ _).mpr ⟨Equiv.swap 1 2, by decide⟩
    have hμC : empiricalPMF sC = μStar :=
      (empiricalPMF_eq_iff_exists_perm _ _).mpr ⟨Equiv.swap 0 2, by decide⟩
    have hprob_eight (x : Fin 3 → Fin 3) (hx : ∀ i, x i ≠ 2) : (law1 x).toReal = 1 / 8 := by
      rw [toReal_prodPMF_apply]
      have hi (i : Fin 3) : ((uniformFin2.map Fin.castSucc) (x i)).toReal = 1 / 2 := by
        have hi2 := hx i; rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
        revert hi2; generalize x i = a; fin_cases a <;> simp
      rw [Fin.prod_univ_three, hi 0, hi 1, hi 2]; norm_num
    let p : Fin 3 → ℝ := fun i ↦ (γLoc i 1 μStar 0).toReal
    have hp_bd (i : Fin 3) : 0 ≤ p i ∧ p i ≤ 1 :=
      ⟨ENNReal.toReal_nonneg, (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ 0)).trans_eq (γLoc i 1 μStar).sum_toReal_eq_one⟩
    have hp1 (i : Fin 3) : (γLoc i 1 μStar 1).toReal = 1 - p i := by
      have hs := (γLoc i 1 μStar).sum_toReal_eq_one; rw [Fin.sum_univ_two] at hs
      dsimp only [p] at *; linarith
    have hq1 (k : Fin 3) : (γLoc k 0 μStar 1).toReal = 1 - (γLoc k 0 μStar 0).toReal := by
      have hs := (γLoc k 0 μStar).sum_toReal_eq_one; rw [Fin.sum_univ_two] at hs; linarith
    have hstep_bind (x₁ : Fin 3 → Fin 3) (hx2 : ∀ i, x₁ i ≠ 2) (hμ : empiricalPMF x₁ = μStar) :
        ∑ s, (((πLoc 1 x₁).bind (vecTeamStep 3 ceLocalT x₁) s).toReal *
          |(empiricalPMF s 0).toReal - 2 / 3|) =
          ∑ u : Fin 3 → Fin 2, (∏ m : Fin 3, (γLoc m (x₁ m) μStar (u m)).toReal) *
            |(empiricalPMF (fun m ↦ if x₁ m = 0 then (0 : Fin 3) else (u m).castSucc) 0).toReal -
              2 / 3| := by
      have hbind : (πLoc 1 x₁).bind (vecTeamStep 3 ceLocalT x₁) =
          (prodPMF fun m ↦ γLoc m (x₁ m) μStar).map
            (fun u m ↦ if x₁ m = 0 then (0 : Fin 3) else (u m).castSucc) := by
        dsimp only [πLoc]; rw [hμ]; ext yVec; rw [PMF.bind_apply, PMF.map_apply]
        refine tsum_congr fun a ↦ ?_
        rw [ceLocal_detStep x₁ hx2, PMF.pure_apply]; split_ifs <;> simp
      rw [hbind, sum_map_toReal_mul]; simp_rw [toReal_prodPMF_apply]
    have hemp_eval (z : Fin 3 → Fin 3) :
        (empiricalPMF z 0).toReal =
          (3 : ℝ)⁻¹ * (((if z 0 = 0 then 1 else 0) + (if z 1 = 0 then 1 else 0) +
            (if z 2 = 0 then 1 else 0) : ℕ) : ℝ) := by
      rw [toReal_empiricalPMF_apply, Finset.card_filter, Fin.sum_univ_three]; norm_num
    have ht2_gap : (law1 z0).toReal * (1 / 3) + 1 / 32 ≤
        ∑ s, (markovStateLaw (vecTeamStep 3 ceLocalT) πLoc ceLocalInit 2 s).toReal *
          ∑ a, (πLoc 2 s a).toReal * vecTeamStageCost 3 ceLocalCost s a := by
      simp_rw [hsimpl_loc 2]
      rw [markovStateLaw_succ (vecTeamStep 3 ceLocalT) πLoc ceLocalInit 1, hlaw1_loc,
        sum_bind_toReal_mul]
      let F : (Fin 3 → Fin 3) → ℝ := fun x₁ ↦ (law1 x₁).toReal *
        ∑ s, (((πLoc 1 x₁).bind (vecTeamStep 3 ceLocalT x₁) s).toReal *
          |(empiricalPMF s 0).toReal - 2 / 3|)
      let sub4 : Finset (Fin 3 → Fin 3) := {z0, sA, sB, sC}
      have hsub_le : ∑ x₁ ∈ sub4, F x₁ ≤ ∑ x₁ : Fin 3 → Fin 3, F x₁ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      have hsum4 : ∑ x₁ ∈ sub4, F x₁ = F z0 + F sA + F sB + F sC := by
        dsimp only [sub4]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]; ring
      have hF0 : F z0 = (law1 z0).toReal * (1 / 3) := by
        dsimp only [F]; congr 1
        have hc : (πLoc 1 z0).bind (vecTeamStep 3 ceLocalT z0) = PMF.pure z0 := by
          rw [funext hstep_zero, PMF.bind_const]
        rw [hc, Finset.sum_eq_single z0
          (fun s _ hs ↦ by rw [PMF.pure_apply_of_ne z0 s hs]; simp)
          (fun hm ↦ absurd (Finset.mem_univ _) hm), PMF.pure_apply_self, ENNReal.toReal_one,
          one_mul, hzero_emp]
      have hFA : F sA = (1 / 8) * ((1 / 3) * (p 0 * p 1 + (1 - p 0) * (1 - p 1))) := by
        dsimp only [F]; rw [hprob_eight sA (by decide), hstep_bind sA (by decide) rfl,
          sum_fin3_fin2]
        simp_rw [Fin.prod_univ_three, hemp_eval]
        simp only [Fin.sum_univ_two, sA, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
        norm_num; dsimp only [p] at hp1 ⊢; rw [hp1 0, hp1 1, hq1 2]; ring
      have hFB : F sB = (1 / 8) * ((1 / 3) * (p 0 * p 2 + (1 - p 0) * (1 - p 2))) := by
        dsimp only [F]; rw [hprob_eight sB (by decide), hstep_bind sB (by decide) hμB,
          sum_fin3_fin2]
        simp_rw [Fin.prod_univ_three, hemp_eval]
        simp only [Fin.sum_univ_two, sB, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
        norm_num; dsimp only [p] at hp1 ⊢; rw [hp1 0, hp1 2, hq1 1]; ring
      have hFC : F sC = (1 / 8) * ((1 / 3) * (p 1 * p 2 + (1 - p 1) * (1 - p 2))) := by
        dsimp only [F]; rw [hprob_eight sC (by decide), hstep_bind sC (by decide) hμC,
          sum_fin3_fin2]
        simp_rw [Fin.prod_univ_three, hemp_eval]
        simp only [Fin.sum_univ_two, sC, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
        norm_num; dsimp only [p] at hp1 ⊢; rw [hp1 1, hp1 2, hq1 0]; ring
      linarith [ceLocal_pair_poly (p 0) (p 1) (p 2) (hp_bd 0) (hp_bd 1) (hp_bd 2)]
    let πCoordHist : (t : ℕ) → FinHist (Fin 3 → Fin 3) (Fin 3 → Fin 2) t → PMF (Fin 3 → Fin 2) :=
      fun _ h ↦ PMF.pure (ceCoordAct (finHistCurrent h))
    let πLocHist : (t : ℕ) → FinHist (Fin 3 → Fin 3) (Fin 3 → Fin 2) t → PMF (Fin 3 → Fin 2) :=
      indepAgentTeamPolicy (X := Fin 3) 3 fun i _ h ↦
        γLoc i (finHistCurrent h i) (empiricalPMF (finHistCurrent h))
    have hopt_le := vecTeamOptCost_le_vecTeamCost 3 ceLocalT ceLocalCost hβ0.le hβ1
      ceLocalInit πCoordHist
    let termC (t : ℕ) : ℝ := β ^ t * ∑ s,
      (finHistDetMarkov (vecTeamStep 3 ceLocalT) ceCoordAct ceLocalInit t s).toReal *
        vecTeamStageCost 3 ceLocalCost s (ceCoordAct s)
    let termL (t : ℕ) : ℝ := β ^ t * ∑ s,
      (markovStateLaw (vecTeamStep 3 ceLocalT) πLoc ceLocalInit t s).toReal *
        ∑ a, (πLoc t s a).toReal * vecTeamStageCost 3 ceLocalCost s a
    have hcostC : vecTeamCost 3 ceLocalT ceLocalCost β ceLocalInit πCoordHist = ∑' t, termC t :=
      finHistCost_detMarkov (vecTeamStep 3 ceLocalT) (vecTeamStageCost 3 ceLocalCost) β
        ceCoordAct ceLocalInit
    have hcostL : vecTeamCost 3 ceLocalT ceLocalCost β ceLocalInit πLocHist = ∑' t, termL t :=
      finHistCost_markov _ _ β πLoc ceLocalInit
    have hsC : Summable termC := by
      refine (summable_finHistCost (vecTeamStep 3 ceLocalT) (vecTeamStageCost 3 ceLocalCost)
        hβ0.le hβ1 ceLocalInit πCoordHist).congr fun t ↦ congrArg (β ^ t * ·) ?_
      dsimp only [finHistDetMarkov]
      rw [← finHistLaw_map_current_markov (vecTeamStep 3 ceLocalT)
        (fun _ s ↦ PMF.pure (ceCoordAct s)) ceLocalInit t, sum_map_toReal_mul]
      refine Finset.sum_congr rfl fun h _ ↦ congrArg (_ * ·) ?_
      dsimp only [πCoordHist]
      rw [Finset.sum_eq_single (ceCoordAct (finHistCurrent h))
        (fun a _ ha ↦ by rw [PMF.pure_apply_of_ne _ a ha]; simp)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    have hsL : Summable termL := by
      refine (summable_finHistCost (vecTeamStep 3 ceLocalT) (vecTeamStageCost 3 ceLocalCost)
        hβ0.le hβ1 ceLocalInit (fun t h ↦ πLoc t (finHistCurrent h))).congr
        fun t ↦ congrArg (β ^ t * ·) ?_
      rw [← finHistLaw_map_current_markov (vecTeamStep 3 ceLocalT) πLoc ceLocalInit t,
        sum_map_toReal_mul]
    have ht0 : termC 0 = termL 0 := by
      dsimp only [termC, termL]; simp_rw [hsimpl_loc 0, ceLocal_stageCost_eq]; rfl
    have ht1 : termC 1 = termL 1 := by
      have h1c : finHistDetMarkov (vecTeamStep 3 ceLocalT) ceCoordAct ceLocalInit 1 = law1 := by
        rw [finHistDetMarkov_succ, finHistDetMarkov_zero, PMF.pure_bind, hstep_init]
      dsimp only [termC, termL]; simp_rw [hsimpl_loc 1, ceLocal_stageCost_eq]
      rw [h1c, hlaw1_loc]
    have ht2 : termC 2 + β ^ 2 * (1 / 32) ≤ termL 2 := by
      dsimp only [termC]; simp_rw [ceLocal_stageCost_eq]
      rw [hcoord_t 0, ← mul_add]; exact mul_le_mul_of_nonneg_left ht2_gap (pow_nonneg hβ0.le 2)
    have htail (t : ℕ) : termC (t + 3) ≤ termL (t + 3) := by
      dsimp only [termC]; simp_rw [ceLocal_stageCost_eq]; rw [hcoord_t (t + 1)]
      exact mul_le_mul_of_nonneg_left (hloc_t (t + 1)) (pow_nonneg hβ0.le _)
    have hsplitC := hsC.sum_add_tsum_nat_add 3
    have hsplitL := hsL.sum_add_tsum_nat_add 3
    have htail_le : (∑' t, termC (t + 3)) ≤ ∑' t, termL (t + 3) :=
      ((summable_nat_add_iff 3).mpr hsC).tsum_le_tsum htail ((summable_nat_add_iff 3).mpr hsL)
    have hpref : (∑ t ∈ Finset.range 3, termC t) + β ^ 2 * (1 / 32) ≤
        ∑ t ∈ Finset.range 3, termL t := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      linarith [ht0, ht1, ht2]
    have hpos : 0 < β ^ 2 * (1 / 32) := by positivity
    linarith [hopt_le, hcostC, hcostL, hsplitC, hsplitL, htail_le, hpref]

end LocalPolicyCounterexample

end Papers.arxiv_2408_00991

end
