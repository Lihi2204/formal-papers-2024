module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Raimundo
   Saona, Jakub Svoboda, "Deterministic Sub-exponential Algorithm for Discounted-sum Games with
   Unary Weights", arXiv:2405.02479, https://arxiv.org/abs/2405.02479. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2405_02479.PolynomialLowerBound
public import Papers.arxiv_2405_02479.TurnBasedGames

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strategy Iteration and Sub-exponential Complexity for Unary Weights

Formalizes Section 5 and the Strategy Iteration theorems of Section 3
of Asadi, Chatterjee, Saona, and Svoboda (`arXiv:2405.02479`).

## Main definitions

* `Papers.arxiv_2405_02479.TurnBasedGame.bellmanExtract₁`,
  `Papers.arxiv_2405_02479.TurnBasedGame.bellmanExtract₂`: Bellman strategy extractors
  `B_{G, λ}(f)` with deterministic least-index tie breaking.
* `Papers.arxiv_2405_02479.TurnBasedGame.bestResponse₂`: deterministic player-2 best response.
* `Papers.arxiv_2405_02479.TurnBasedGame.siStep`,
  `Papers.arxiv_2405_02479.TurnBasedGame.siIter`,
  `Papers.arxiv_2405_02479.TurnBasedGame.siTerminatesAt`,
  `Papers.arxiv_2405_02479.TurnBasedGame.siTermSteps`,
  `Papers.arxiv_2405_02479.TurnBasedGame.siOutput`: Algorithm 1.
* `Papers.arxiv_2405_02479.TurnBasedGame.thresholdDiscount`: the critical discount factor
  `λ₀ = 1 - (24 W (2n + 1)^(7 W^(1/4) √n + 6))⁻¹`.

## Main results

* `Papers.arxiv_2405_02479.TurnBasedGame.si_iteration_bound_hmz` (`Theorem 3.1(2)`,
  , Hansen–Miltersen–Zwick 2013): unconditional
  proof that SI solves `DiscVal` in `≤ 5 (m / (1 - λ)) log(n / (1 - λ))` iterations (`n ≥ 2`).
* `Papers.arxiv_2405_02479.TurnBasedGame.ordering_of_strategy_profiles` (`Lemma 5.3`,
  ) and
  `Papers.arxiv_2405_02479.TurnBasedGame.ordering_of_strategy_profiles_eq` (`Remark 5.4`).
* `Papers.arxiv_2405_02479.TurnBasedGame.equivalence_of_si_sequences`,
  `Papers.arxiv_2405_02479.TurnBasedGame.siOutput_eq_of_ge_threshold` (`Corollary 5.5`,
  ).
* `Papers.arxiv_2405_02479.si_subexp_iteration_bound` (`Theorem 3.2`, Main
  Result, ): SI terminates at an optimal
  player-1 strategy in `n^{O(W^{1/4} √n)}` iterations.
-/

public section

namespace Papers.arxiv_2405_02479

open Polynomial
open scoped BigOperators

/-! ### Deterministic Argmax / Argmin with Least-Index Tie Breaking -/

/-- Least element (with respect to `[LinearOrder V]`) of a nonempty `Finset V` maximizing `g`. -/
noncomputable def argmaxLeast {V : Type*} [LinearOrder V]
    (s : Finset V) (hs : s.Nonempty) (g : V → ℝ) : V := by
  classical
  let m := s.sup' hs g
  let opt := s.filter (fun u ↦ g u = m)
  have hopt : opt.Nonempty := by
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image s g hs
    exact ⟨u, Finset.mem_filter.mpr
      ⟨hu, le_antisymm (Finset.le_sup' g hu) (Finset.sup'_le hs g hmax)⟩⟩
  exact opt.min' hopt

/-- Least element (with respect to `[LinearOrder V]`) of a nonempty `Finset V` minimizing `g`. -/
noncomputable def argminLeast {V : Type*} [LinearOrder V]
    (s : Finset V) (hs : s.Nonempty) (g : V → ℝ) : V := by
  classical
  let m := s.inf' hs g
  let opt := s.filter (fun u ↦ g u = m)
  have hopt : opt.Nonempty := by
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image s g hs
    exact ⟨u, Finset.mem_filter.mpr
      ⟨hu, le_antisymm (Finset.le_inf' hs g hmin) (Finset.inf'_le g hu)⟩⟩
  exact opt.min' hopt

/-- The vertex selected by `argmaxLeast` belongs to the candidate set `s`. -/
theorem argmaxLeast_mem {V : Type*} [LinearOrder V]
    (s : Finset V) (hs : s.Nonempty) (g : V → ℝ) :
    argmaxLeast s hs g ∈ s := by
  classical
  unfold argmaxLeast
  exact (Finset.mem_filter.mp (Finset.min'_mem (s.filter (fun u ↦ g u = s.sup' hs g)) _)).1

/-- The vertex selected by `argmaxLeast` achieves the maximum value on `s`. -/
theorem argmaxLeast_eq_sup' {V : Type*} [LinearOrder V]
    (s : Finset V) (hs : s.Nonempty) (g : V → ℝ) :
    g (argmaxLeast s hs g) = s.sup' hs g := by
  classical
  unfold argmaxLeast
  exact (Finset.mem_filter.mp (Finset.min'_mem (s.filter (fun u ↦ g u = s.sup' hs g)) _)).2

/-- The vertex selected by `argminLeast` belongs to the candidate set `s`. -/
theorem argminLeast_mem {V : Type*} [LinearOrder V]
    (s : Finset V) (hs : s.Nonempty) (g : V → ℝ) :
    argminLeast s hs g ∈ s := by
  classical
  unfold argminLeast
  exact (Finset.mem_filter.mp (Finset.min'_mem (s.filter (fun u ↦ g u = s.inf' hs g)) _)).1

/-- The vertex selected by `argminLeast` achieves the minimum value on `s`. -/
theorem argminLeast_eq_inf' {V : Type*} [LinearOrder V]
    (s : Finset V) (hs : s.Nonempty) (g : V → ℝ) :
    g (argminLeast s hs g) = s.inf' hs g := by
  classical
  unfold argminLeast
  exact (Finset.mem_filter.mp (Finset.min'_mem (s.filter (fun u ↦ g u = s.inf' hs g)) _)).2

/-- Order-invariance of `argmaxLeast`: two objectives with the same pairwise ordering on `s`
select the exact same least-index maximizer. -/
theorem argmaxLeast_congr_order {V : Type*} [LinearOrder V]
    (s : Finset V) (hs : s.Nonempty) {g₁ g₂ : V → ℝ}
    (hord : ∀ u₁ ∈ s, ∀ u₂ ∈ s, g₁ u₁ ≤ g₁ u₂ ↔ g₂ u₁ ≤ g₂ u₂) :
    argmaxLeast s hs g₁ = argmaxLeast s hs g₂ := by
  classical
  have hopt_eq :
      s.filter (fun u ↦ g₁ u = s.sup' hs g₁) = s.filter (fun u ↦ g₂ u = s.sup' hs g₂) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hmax⟩
      refine ⟨hu, le_antisymm (Finset.le_sup' g₂ hu) (Finset.sup'_le hs g₂ fun w hw ↦ ?_)⟩
      exact (hord w hw u hu).mp (hmax ▸ Finset.le_sup' g₁ hw)
    · rintro ⟨hu, hmax⟩
      refine ⟨hu, le_antisymm (Finset.le_sup' g₁ hu) (Finset.sup'_le hs g₁ fun w hw ↦ ?_)⟩
      exact (hord w hw u hu).mpr (hmax ▸ Finset.le_sup' g₂ hw)
  simp only [argmaxLeast, hopt_eq]

/-- Order-invariance of `argminLeast`: two objectives with the same pairwise ordering on `s`
select the exact same least-index minimizer. -/
theorem argminLeast_congr_order {V : Type*} [LinearOrder V]
    (s : Finset V) (hs : s.Nonempty) {g₁ g₂ : V → ℝ}
    (hord : ∀ u₁ ∈ s, ∀ u₂ ∈ s, g₁ u₁ ≤ g₁ u₂ ↔ g₂ u₁ ≤ g₂ u₂) :
    argminLeast s hs g₁ = argminLeast s hs g₂ := by
  classical
  have hopt_eq :
      s.filter (fun u ↦ g₁ u = s.inf' hs g₁) = s.filter (fun u ↦ g₂ u = s.inf' hs g₂) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hmin⟩
      refine ⟨hu, le_antisymm (Finset.le_inf' hs g₂ fun w hw ↦ ?_) (Finset.inf'_le g₂ hu)⟩
      exact (hord u hu w hw).mp (hmin ▸ Finset.inf'_le g₁ hw)
    · rintro ⟨hu, hmin⟩
      refine ⟨hu, le_antisymm (Finset.le_inf' hs g₁ fun w hw ↦ ?_) (Finset.inf'_le g₁ hu)⟩
      exact (hord u hu w hw).mpr (hmin ▸ Finset.inf'_le g₂ hw)
  simp only [argminLeast, hopt_eq]

/-! ### Bellman Strategy Extractor and Strategy Iteration (Algorithm 1) -/

namespace TurnBasedGame

variable {V : Type*} [Fintype V] [LinearOrder V] (G : TurnBasedGame V)

/-- Player-1 Bellman strategy extractor `B_{G, λ}(f)` on `V_1` with least-index tie breaking. -/
noncomputable def bellmanExtract₁ (r : V → V → ℤ) (lam : ℝ) (f : V → ℝ) : Strategy₁ G where
  next v _ := argmaxLeast (G.succs v) (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u)
  mem_edge _ _ := G.mem_succs.mp (argmaxLeast_mem _ _ _)

/-- Player-2 Bellman strategy extractor `B_{G, λ}(f)` on `V_2` with least-index tie breaking. -/
noncomputable def bellmanExtract₂ (r : V → V → ℤ) (lam : ℝ) (f : V → ℝ) : Strategy₂ G where
  next v _ := argminLeast (G.succs v) (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u)
  mem_edge _ _ := G.mem_succs.mp (argminLeast_mem _ _ _)

theorem bellmanExtract₁_eval (r : V → V → ℤ) (lam : ℝ) (f : V → ℝ)
    {v : V} (hv : G.owner v = .one) :
    (r v ((G.bellmanExtract₁ r lam f).next v hv) : ℝ) +
        lam * f ((G.bellmanExtract₁ r lam f).next v hv) =
      G.bellmanOp r lam f v := by
  rw [G.bellmanOp_of_owner_one r lam f hv]
  exact argmaxLeast_eq_sup' (G.succs v) (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u)

theorem bellmanExtract₂_eval (r : V → V → ℤ) (lam : ℝ) (f : V → ℝ)
    {v : V} (hv : G.owner v = .two) :
    (r v ((G.bellmanExtract₂ r lam f).next v hv) : ℝ) +
        lam * f ((G.bellmanExtract₂ r lam f).next v hv) =
      G.bellmanOp r lam f v := by
  rw [G.bellmanOp_of_owner_two r lam f hv]
  exact argminLeast_eq_inf' (G.succs v) (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u)

/-- Canonical player-2 best response to `σ`, breaking ties deterministically via least index. -/
noncomputable def bestResponse₂ (r : V → V → ℤ) (lam : ℝ) (σ : Strategy₁ G) : Strategy₂ G :=
  G.bellmanExtract₂ r lam (G.minPayoffFor₁ r lam σ)

theorem bestResponse₂_isBestResponse₂ (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) :
    G.IsBestResponse₂ r lam σ (G.bestResponse₂ r lam σ) := by
  obtain ⟨τ₀, hτ₀, hpay₀⟩ := G.exists_bestResponse₂ r hlam0 hlam1 σ
  set w := (G.bellmanOpP1_contracting r hlam0 hlam1 σ).fixedPoint (G.bellmanOpP1 r lam σ)
  have hw_eq : G.minPayoffFor₁ r lam σ = w := by
    funext v
    rw [G.minPayoffFor₁_eq_of_isBestResponse₂ r lam hτ₀ v, hpay₀]
  have hfix : G.bellmanOpP1 r lam σ w = w :=
    (G.bellmanOpP1_contracting r hlam0 hlam1 σ).fixedPoint_isFixedPt
  have hpay : G.discountedPayoff r lam σ (G.bestResponse₂ r lam σ) = w := by
    rw [G.discountedPayoff_eq_fixedPoint r hlam0 hlam1 σ (G.bestResponse₂ r lam σ)]
    refine ((G.bellmanOpProfile_contracting r hlam0 hlam1 σ _).fixedPoint_unique ?_).symm
    funext v
    have hv := congrFun hfix v
    rw [← hv, G.bellmanOpProfile_eq]
    cases h : G.owner v with
    | one =>
      rw [G.bellmanOpP1_of_owner_one r lam σ w h, G.step_of_owner_one σ _ h]
    | two =>
      rw [G.bellmanOpP1_of_owner_two r lam σ w h, G.step_of_owner_two σ _ h]
      unfold bestResponse₂
      rw [hw_eq]
      have hbell := G.bellmanExtract₂_eval r lam w h
      rw [G.bellmanOp_of_owner_two r lam w h] at hbell
      exact hbell
  rw [G.isBestResponse₂_iff]
  intro τ' v
  rw [hpay, ← hw_eq]
  exact G.minPayoffFor₁_le r lam σ τ' v

/-- One iteration of Algorithm 1 (Strategy Iteration): compute player-2 best response `τ` to `σ`
and extract `B_{G, λ}(Disc_λ(G^{σ, τ}))` on `V_1`. -/
noncomputable def siStep (r : V → V → ℤ) (lam : ℝ) (σ : Strategy₁ G) : Strategy₁ G :=
  G.bellmanExtract₁ r lam (G.discountedPayoff r lam σ (G.bestResponse₂ r lam σ))

/-- Player-1 strategy `σ^k` after `k` iterations of `SI(G, λ, σ^0)`. -/
noncomputable def siIter (r : V → V → ℤ) (lam : ℝ) (σ₀ : Strategy₁ G) (k : ℕ) : Strategy₁ G :=
  (G.siStep r lam)^[k] σ₀

/-- Value vector `v^k = Disc_λ(G^{σ^k, τ^k})` at iteration `k` of Strategy Iteration. -/
noncomputable def siValue (r : V → V → ℤ) (lam : ℝ) (σ₀ : Strategy₁ G) (k : ℕ) : V → ℝ :=
  let σ := G.siIter r lam σ₀ k
  G.discountedPayoff r lam σ (G.bestResponse₂ r lam σ)

/-- Algorithm 1 termination predicate at iteration `k`: `k > 0` and `σ^k = σ^{k-1}`. -/
def siTerminatesAt (r : V → V → ℤ) (lam : ℝ) (σ₀ : Strategy₁ G) (k : ℕ) : Prop :=
  0 < k ∧ G.siIter r lam σ₀ k = G.siIter r lam σ₀ (k - 1)

@[simp]
theorem siIter_zero (r : V → V → ℤ) (lam : ℝ) (σ₀ : Strategy₁ G) :
    G.siIter r lam σ₀ 0 = σ₀ := by
  unfold siIter
  rfl

theorem siIter_succ (r : V → V → ℤ) (lam : ℝ) (σ₀ : Strategy₁ G) (k : ℕ) :
    G.siIter r lam σ₀ (k + 1) = G.siStep r lam (G.siIter r lam σ₀ k) :=
  Function.iterate_succ_apply' (G.siStep r lam) k σ₀

theorem siValue_eq_minPayoffFor₁ (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) (k : ℕ) (v : V) :
    G.siValue r lam σ₀ k v = G.minPayoffFor₁ r lam (G.siIter r lam σ₀ k) v :=
  (G.minPayoffFor₁_eq_of_isBestResponse₂ r lam
    (G.bestResponse₂_isBestResponse₂ r hlam0 hlam1 _) v).symm

theorem siValue_le_gameValue (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) (k : ℕ) :
    G.siValue r lam σ₀ k ≤ G.gameValue r lam := by
  intro v
  rw [G.siValue_eq_minPayoffFor₁ r hlam0 hlam1 σ₀ k v]
  exact G.minPayoffFor₁_le_gameValue r lam (G.siIter r lam σ₀ k) v

/-- Monotonicity of Strategy Iteration values: `v^k ≤ v^{k+1}` componentwise. -/
theorem siValue_le_succ (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) (k : ℕ) :
    G.siValue r lam σ₀ k ≤ G.siValue r lam σ₀ (k + 1) := by
  set σk := G.siIter r lam σ₀ k
  set τk := G.bestResponse₂ r lam σk
  set vk := G.siValue r lam σ₀ k
  set σk1 := G.siIter r lam σ₀ (k + 1)
  set τk1 := G.bestResponse₂ r lam σk1
  have hσk1 : σk1 = G.bellmanExtract₁ r lam vk := G.siIter_succ r lam σ₀ k
  have hvk_fix : G.bellmanOpP1 r lam σk vk = vk := by
    have hbr := G.bestResponse₂_isBestResponse₂ r hlam0 hlam1 σk
    have hfp := G.discountedPayoff_of_isBestResponse₂ r hlam0 hlam1 hbr
    change G.bellmanOpP1 r lam σk (G.discountedPayoff r lam σk τk) = G.discountedPayoff r lam σk τk
    rw [hfp]
    exact (G.bellmanOpP1_contracting r hlam0 hlam1 σk).fixedPoint_isFixedPt
  change vk ≤ G.discountedPayoff r lam σk1 τk1
  rw [G.discountedPayoff_eq_fixedPoint r hlam0 hlam1 σk1 τk1]
  refine le_fixedPoint_of_le_apply (G.bellmanOpProfile_contracting r hlam0 hlam1 σk1 τk1)
    (G.bellmanOpProfile_monotone r hlam0 σk1 τk1) ?_
  intro v
  rw [G.bellmanOpProfile_eq]
  cases h : G.owner v with
  | one =>
    rw [G.step_of_owner_one σk1 τk1 h, hσk1, G.bellmanExtract₁_eval r lam vk h,
      G.bellmanOp_of_owner_one r lam vk h]
    have hv := congrFun hvk_fix v
    rw [G.bellmanOpP1_of_owner_one r lam σk vk h] at hv
    rw [← hv]
    exact Finset.le_sup' (fun u ↦ (r v u : ℝ) + lam * vk u)
      (G.mem_succs.mpr (σk.mem_edge v h))
  | two =>
    rw [G.step_of_owner_two σk1 τk1 h]
    have hv := congrFun hvk_fix v
    rw [G.bellmanOpP1_of_owner_two r lam σk vk h] at hv
    rw [← hv]
    exact Finset.inf'_le (fun u ↦ (r v u : ℝ) + lam * vk u)
      (G.mem_succs.mpr (τk1.mem_edge v h))

theorem siValue_monotone (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) :
    Monotone (G.siValue r lam σ₀) :=
  monotone_nat_of_le_succ (G.siValue_le_succ r hlam0 hlam1 σ₀)

/-- Bellman progress inequality: `T(v^k) ≤ v^{k+1}`. -/
theorem bellmanOp_siValue_le_succ (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) (k : ℕ) :
    G.bellmanOp r lam (G.siValue r lam σ₀ k) ≤ G.siValue r lam σ₀ (k + 1) := by
  set σk1 := G.siIter r lam σ₀ (k + 1)
  set τk1 := G.bestResponse₂ r lam σk1
  set vk := G.siValue r lam σ₀ k
  set vk1 := G.siValue r lam σ₀ (k + 1)
  have hle : vk ≤ vk1 := G.siValue_le_succ r hlam0 hlam1 σ₀ k
  have hσk1 : σk1 = G.bellmanExtract₁ r lam vk := G.siIter_succ r lam σ₀ k
  have hfix : ∀ v : V, vk1 v = (r v (G.step σk1 τk1 v) : ℝ) + lam * vk1 (G.step σk1 τk1 v) :=
    fun v ↦ G.discountedPayoff_eq_step r hlam0 hlam1 σk1 τk1 v
  intro v
  rw [hfix v]
  cases h : G.owner v with
  | one =>
    rw [G.step_of_owner_one σk1 τk1 h, hσk1, ← G.bellmanExtract₁_eval r lam vk h]
    have := hle ((G.bellmanExtract₁ r lam vk).next v h)
    nlinarith
  | two =>
    rw [G.step_of_owner_two σk1 τk1 h, G.bellmanOp_of_owner_two r lam vk h]
    have hinf := Finset.inf'_le (fun u ↦ (r v u : ℝ) + lam * vk u)
      (G.mem_succs.mpr (τk1.mem_edge v h))
    have := hle (τk1.next v h)
    nlinarith

/-- One-step geometric contraction of the Strategy Iteration value error:
`dist (val_λ) (v^{k+1}) ≤ λ * dist (val_λ) (v^k)`. -/
theorem dist_gameValue_siValue_succ_le (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) (k : ℕ) :
    dist (G.gameValue r lam) (G.siValue r lam σ₀ (k + 1)) ≤
      lam * dist (G.gameValue r lam) (G.siValue r lam σ₀ k) := by
  have hT := G.bellmanOp_contracting r hlam0 hlam1
  have hfix : G.bellmanOp r lam (G.gameValue r lam) = G.gameValue r lam :=
    G.gameValue_isFixedPt r hlam0 hlam1
  have hlip : dist (G.bellmanOp r lam (G.gameValue r lam))
      (G.bellmanOp r lam (G.siValue r lam σ₀ k)) ≤
      lam * dist (G.gameValue r lam) (G.siValue r lam σ₀ k) :=
    hT.2.dist_le_mul (G.gameValue r lam) (G.siValue r lam σ₀ k)
  rw [hfix] at hlip
  refine le_trans ?_ hlip
  rw [dist_pi_le_iff dist_nonneg]
  intro v
  rw [Real.dist_eq]
  have h1 : G.siValue r lam σ₀ (k + 1) v ≤ G.gameValue r lam v :=
    G.siValue_le_gameValue r hlam0 hlam1 σ₀ (k + 1) v
  have h2 : G.bellmanOp r lam (G.siValue r lam σ₀ k) v ≤ G.siValue r lam σ₀ (k + 1) v :=
    G.bellmanOp_siValue_le_succ r hlam0 hlam1 σ₀ k v
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  have h3 : G.gameValue r lam v - G.siValue r lam σ₀ (k + 1) v ≤
      |G.gameValue r lam v - G.bellmanOp r lam (G.siValue r lam σ₀ k) v| := by
    have : G.gameValue r lam v - G.siValue r lam σ₀ (k + 1) v ≤
        G.gameValue r lam v - G.bellmanOp r lam (G.siValue r lam σ₀ k) v := by linarith
    exact this.trans (le_abs_self _)
  rw [← Real.dist_eq] at h3
  exact h3.trans (dist_le_pi_dist _ _ v)

theorem dist_gameValue_siValue_add_le (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) (k t : ℕ) :
    dist (G.gameValue r lam) (G.siValue r lam σ₀ (k + t)) ≤
      lam ^ t * dist (G.gameValue r lam) (G.siValue r lam σ₀ k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, pow_succ', mul_assoc]
    exact (G.dist_gameValue_siValue_succ_le r hlam0 hlam1 σ₀ (k + t)).trans
      (mul_le_mul_of_nonneg_left ih hlam0)

/-- Correctness upon termination: if `σ^k = σ^{k-1}`, then `σ^k` is optimal for player 1. -/
theorem isOptimal₁_of_siTerminatesAt (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {σ₀ : Strategy₁ G} {k : ℕ}
    (hterm : G.siTerminatesAt r lam σ₀ k) :
    G.IsOptimal₁ r lam (G.siIter r lam σ₀ k) := by
  rcases hterm with ⟨hkpos, heq⟩
  set m := k - 1
  have hkm : k = m + 1 := (Nat.sub_add_cancel hkpos).symm
  have hval_eq : G.siValue r lam σ₀ k = G.siValue r lam σ₀ m := by
    unfold siValue
    rw [heq]
  have hdist_le :
      dist (G.gameValue r lam) (G.siValue r lam σ₀ m) ≤
        lam * dist (G.gameValue r lam) (G.siValue r lam σ₀ m) := by
    have := G.dist_gameValue_siValue_succ_le r hlam0 hlam1 σ₀ m
    rwa [← hkm, hval_eq] at this
  have hdist0 : dist (G.gameValue r lam) (G.siValue r lam σ₀ m) = 0 := by
    have hnn : 0 ≤ dist (G.gameValue r lam) (G.siValue r lam σ₀ m) := dist_nonneg
    nlinarith
  have hvm_eq : G.siValue r lam σ₀ m = G.gameValue r lam :=
    (dist_eq_zero.mp hdist0).symm
  rw [G.isOptimal₁_iff]
  intro v
  rw [← G.siValue_eq_minPayoffFor₁ r hlam0 hlam1 σ₀ k v, hval_eq, hvm_eq]

/-! ### Theorem 3.1(2): Unconditional Hansen–Miltersen–Zwick (2013) Iteration Bound -/

/-- If `v^k ≠ val_λ` and `λ^t < 1 - λ` (`t ≥ 1`), then there exists a player-1 vertex `u` whose
current outgoing edge `(u, σ^k(u))` is never chosen again at any iteration `l ≥ k + t`. -/
private lemma exists_eliminated_edge (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) (k : ℕ) {t : ℕ}
    (ht1 : 1 ≤ t) (htlam : lam ^ t < 1 - lam)
    (hne : G.siValue r lam σ₀ k ≠ G.gameValue r lam) :
    ∃ (u : V) (hu : G.owner u = .one),
      ∀ l ≥ k + t, (G.siIter r lam σ₀ l).next u hu ≠ (G.siIter r lam σ₀ k).next u hu := by
  set σk := G.siIter r lam σ₀ k
  set τk := G.bestResponse₂ r lam σk
  set vk := G.siValue r lam σ₀ k
  set vstar := G.gameValue r lam
  have hDpos : 0 < dist vstar vk := dist_pos.mpr hne.symm
  have hVne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (funext fun v ↦ isEmptyElim v)
  obtain ⟨u₀, _, hu₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ vstar v - vk v) Finset.univ_nonempty
  have hDu₀ : vstar u₀ - vk u₀ = dist vstar vk := by
    apply le_antisymm
    · have hle : vk u₀ ≤ vstar u₀ := G.siValue_le_gameValue r hlam0 hlam1 σ₀ k u₀
      rw [← abs_of_nonneg (sub_nonneg.mpr hle), ← Real.dist_eq]
      exact dist_le_pi_dist vstar vk u₀
    · rw [dist_pi_le_iff (sub_nonneg.mpr (G.siValue_le_gameValue r hlam0 hlam1 σ₀ k u₀))]
      intro v
      rw [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (G.siValue_le_gameValue r hlam0 hlam1 σ₀ k v))]
      exact hu₀_max v (Finset.mem_univ v)
  -- Define player-1 suboptimality gap δ(u) = v*(u) - (r(u, σ^k(u)) + λ v*(σ^k(u))) ≥ 0
  have hfix : G.bellmanOp r lam vstar = vstar := G.gameValue_isFixedPt r hlam0 hlam1
  let gap : V → ℝ := fun u ↦ vstar u - ((r u (G.step σk τk u) : ℝ) + lam * vstar (G.step σk τk u))
  have hgap_two : ∀ u : V, G.owner u = .two → gap u ≤ 0 := by
    intro u hu
    have hv := congrFun hfix u
    rw [G.bellmanOp_of_owner_two r lam vstar hu] at hv
    have hinf := Finset.inf'_le (fun w ↦ (r u w : ℝ) + lam * vstar w)
      (G.mem_succs.mpr (G.step_mem_edge σk τk u))
    dsimp only [gap]
    linarith
  have hgap_one : ∀ u : V, G.owner u = .one → 0 ≤ gap u := by
    intro u hu
    have hv := congrFun hfix u
    rw [G.bellmanOp_of_owner_one r lam vstar hu] at hv
    have hsup := Finset.le_sup' (fun w ↦ (r u w : ℝ) + lam * vstar w)
      (G.mem_succs.mpr (G.step_mem_edge σk τk u))
    dsimp only [gap]
    linarith
  -- Show there exists u with owner u = .one and gap u ≥ (1 - lam) * dist vstar vk
  have hex_gap : ∃ (u : V), G.owner u = .one ∧ (1 - lam) * dist vstar vk ≤ gap u := by
    by_contra hall
    push Not at hall
    -- Find M < (1 - lam) * dist vstar vk upper-bounding gap u for all u ∈ V
    have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ M < (1 - lam) * dist vstar vk ∧ ∀ u : V, gap u ≤ M := by
      classical
      set V1 := (Finset.univ : Finset V).filter (fun u ↦ G.owner u = .one)
      by_cases hV1 : V1.Nonempty
      · obtain ⟨u₁, hu₁, hmax₁⟩ := Finset.exists_max_image V1 gap hV1
        have hu₁_own : G.owner u₁ = .one := (Finset.mem_filter.mp hu₁).2
        refine ⟨gap u₁, hgap_one u₁ hu₁_own, hall u₁ hu₁_own, fun u ↦ ?_⟩
        cases h : G.owner u with
        | one => exact hmax₁ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        | two => exact (hgap_two u h).trans (hgap_one u₁ hu₁_own)
      · refine ⟨0, le_rfl, mul_pos (sub_pos.mpr hlam1) hDpos, fun u ↦ ?_⟩
        cases h : G.owner u with
        | one =>
          exfalso
          exact hV1 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩
        | two => exact hgap_two u h
    obtain ⟨M, hM0, hMlt, hgap_le⟩ := hM_exists
    -- Telescope v*(u₀) - vk(u₀) along play G_{u₀}^{σk, τk} for every horizon N
    have htele : ∀ N : ℕ,
        vstar u₀ - vk u₀ ≤
          M / (1 - lam) + lam ^ N * (vstar (G.play σk τk u₀ N) - vk (G.play σk τk u₀ N)) := by
      intro N
      have hvstarN :
          vstar u₀ - lam ^ N * vstar (G.play σk τk u₀ N) =
            ∑ i ∈ Finset.range N,
              lam ^ i * (vstar (G.play σk τk u₀ i) - lam * vstar (G.play σk τk u₀ (i + 1))) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ← ih, pow_succ]
          ring
      have hpayN := G.discountedPayoff_eq_sum_add_tail r hlam0 hlam1 σk τk u₀ N
      have hdiff :
          (vstar u₀ - vk u₀) -
              lam ^ N * (vstar (G.play σk τk u₀ N) - vk (G.play σk τk u₀ N)) =
            ∑ i ∈ Finset.range N, lam ^ i * gap (G.play σk τk u₀ i) := by
        have hsum_eq :
            ∑ i ∈ Finset.range N, lam ^ i * gap (G.play σk τk u₀ i) =
              (∑ i ∈ Finset.range N,
                lam ^ i * (vstar (G.play σk τk u₀ i) - lam * vstar (G.play σk τk u₀ (i + 1)))) -
              ∑ i ∈ Finset.range N,
                lam ^ i * (r (G.play σk τk u₀ i) (G.play σk τk u₀ (i + 1)) : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [gap]
          rw [G.play_succ σk τk u₀ i]
          ring
        rw [hsum_eq, ← hvstarN]
        change (vstar u₀ - G.discountedPayoff r lam σk τk u₀) -
            lam ^ N * (vstar (G.play σk τk u₀ N) -
              G.discountedPayoff r lam σk τk (G.play σk τk u₀ N)) = _
        linarith
      have hsum_le :
          ∑ i ∈ Finset.range N, lam ^ i * gap (G.play σk τk u₀ i) ≤ M / (1 - lam) := by
        calc
          ∑ i ∈ Finset.range N, lam ^ i * gap (G.play σk τk u₀ i)
            ≤ ∑ i ∈ Finset.range N, lam ^ i * M := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (hgap_le _) (pow_nonneg hlam0 i)
          _ = (∑ i ∈ Finset.range N, lam ^ i) * M := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 / (1 - lam)) * M := by
              gcongr
              rw [geom_sum_eq hlam1.ne]
              have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
              have hpow_nn : 0 ≤ lam ^ N := pow_nonneg hlam0 N
              have hrewrite : (lam ^ N - 1) / (lam - 1) = (1 - lam ^ N) / (1 - lam) := by
                have hne : lam - 1 ≠ 0 := by linarith
                field_simp [hne, h1m.ne']
                ring
              rw [hrewrite]
              gcongr
              linarith
          _ = M / (1 - lam) := by ring
      linarith
    -- Take N → ∞ to get dist vstar vk ≤ M / (1 - lam), contradicting M < (1 - lam) * dist vstar vk
    have hDle : dist vstar vk ≤ M / (1 - lam) := by
      have htend : Filter.Tendsto (fun N : ℕ ↦ M / (1 - lam) + lam ^ N * dist vstar vk)
          Filter.atTop (nhds (M / (1 - lam) + 0 * dist vstar vk)) :=
        tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul_const _)
      rw [zero_mul, add_zero] at htend
      refine ge_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
      have h1 := htele N
      have h2 : vstar (G.play σk τk u₀ N) - vk (G.play σk τk u₀ N) ≤ dist vstar vk := by
        rw [← hDu₀]
        exact hu₀_max _ (Finset.mem_univ _)
      have h3 : lam ^ N * (vstar (G.play σk τk u₀ N) - vk (G.play σk τk u₀ N)) ≤
          lam ^ N * dist vstar vk :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hlam0 N)
      linarith
    have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
    have hmul := (le_div_iff₀ h1m).mp hDle
    linarith
  obtain ⟨u, hu, hgap_ge⟩ := hex_gap
  refine ⟨u, hu, fun l hl hsame ↦ ?_⟩
  have hlpos : 1 ≤ l := by omega
  set w := σk.next u hu
  have hσl : G.siIter r lam σ₀ l = G.bellmanExtract₁ r lam (G.siValue r lam σ₀ (l - 1)) := by
    have : l = (l - 1) + 1 := (Nat.sub_add_cancel hlpos).symm
    conv_lhs => rw [this]
    exact G.siIter_succ r lam σ₀ (l - 1)
  have hmax : (r u w : ℝ) + lam * G.siValue r lam σ₀ (l - 1) w =
      G.bellmanOp r lam (G.siValue r lam σ₀ (l - 1)) u := by
    have hev := G.bellmanExtract₁_eval r lam (G.siValue r lam σ₀ (l - 1)) hu
    have hnext : (G.bellmanExtract₁ r lam (G.siValue r lam σ₀ (l - 1))).next u hu = w := by
      rw [← hσl]
      exact hsame
    rwa [hnext] at hev
  have hlow : vstar u - lam * dist vstar (G.siValue r lam σ₀ (l - 1)) ≤
      G.bellmanOp r lam (G.siValue r lam σ₀ (l - 1)) u := by
    have hT := G.bellmanOp_contracting r hlam0 hlam1
    have hdist : dist (G.bellmanOp r lam vstar) (G.bellmanOp r lam (G.siValue r lam σ₀ (l - 1))) ≤
        lam * dist vstar (G.siValue r lam σ₀ (l - 1)) :=
      hT.2.dist_le_mul vstar (G.siValue r lam σ₀ (l - 1))
    rw [hfix] at hdist
    have hpt : |vstar u - G.bellmanOp r lam (G.siValue r lam σ₀ (l - 1)) u| ≤
        lam * dist vstar (G.siValue r lam σ₀ (l - 1)) := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ u).trans hdist
    linarith [(abs_sub_le_iff.mp hpt).1]
  have hhigh : (r u w : ℝ) + lam * G.siValue r lam σ₀ (l - 1) w ≤ vstar u - gap u := by
    have hvw : G.siValue r lam σ₀ (l - 1) w ≤ vstar w :=
      G.siValue_le_gameValue r hlam0 hlam1 σ₀ (l - 1) w
    have hstep : G.step σk τk u = w := G.step_of_owner_one σk τk hu
    dsimp only [gap]
    rw [hstep]
    nlinarith
  have hgap_upper : gap u ≤ lam * dist vstar (G.siValue r lam σ₀ (l - 1)) := by linarith
  have hdecay : dist vstar (G.siValue r lam σ₀ (l - 1)) ≤ lam ^ (l - 1 - k) * dist vstar vk := by
    have hadd : l - 1 = k + (l - 1 - k) := by omega
    conv_lhs => rw [hadd]
    exact G.dist_gameValue_siValue_add_le r hlam0 hlam1 σ₀ k (l - 1 - k)
  have hpow_le : lam ^ (l - k) ≤ lam ^ t := by
    have hge : t ≤ l - k := by omega
    exact pow_le_pow_of_le_one hlam0 hlam1.le hge
  have hlam_mul : lam * (lam ^ (l - 1 - k) * dist vstar vk) = lam ^ (l - k) * dist vstar vk := by
    rw [← mul_assoc, ← pow_succ', show l - 1 - k + 1 = l - k by omega]
  have hfinal : gap u ≤ lam ^ t * dist vstar vk := by
    calc
      gap u ≤ lam * dist vstar (G.siValue r lam σ₀ (l - 1)) := hgap_upper
      _ ≤ lam * (lam ^ (l - 1 - k) * dist vstar vk) := mul_le_mul_of_nonneg_left hdecay hlam0
      _ = lam ^ (l - k) * dist vstar vk := hlam_mul
      _ ≤ lam ^ t * dist vstar vk := mul_le_mul_of_nonneg_right hpow_le dist_nonneg
  have hstrict : lam ^ t * dist vstar vk < (1 - lam) * dist vstar vk :=
    mul_lt_mul_of_pos_right htlam hDpos
  linarith

/-- Core combinatorial bound for Strategy Iteration: if `1 ≤ t` and `λ^t < 1 - λ`, then SI
terminates at an optimal strategy in at most `m * t + 2` iterations. -/
theorem si_terminates_within_mul_add_two (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) {t : ℕ}
    (ht1 : 1 ≤ t) (htlam : lam ^ t < 1 - lam) :
    ∃ k ≤ G.edgeCount * t + 2, G.siTerminatesAt r lam σ₀ k := by
  set m := G.edgeCount
  have hval_opt : G.siValue r lam σ₀ (m * t) = G.gameValue r lam := by
    by_contra hne
    have hall_ne : ∀ j : Fin (m + 1), G.siValue r lam σ₀ (j.1 * t) ≠ G.gameValue r lam := by
      intro j heq
      apply hne
      have hle1 : G.gameValue r lam ≤ G.siValue r lam σ₀ (m * t) := by
        rw [← heq]
        exact G.siValue_monotone r hlam0 hlam1 σ₀ (Nat.mul_le_mul_right t (Nat.le_of_lt_succ j.2))
      exact le_antisymm (G.siValue_le_gameValue r hlam0 hlam1 σ₀ (m * t)) hle1
    have hex : ∀ j : Fin (m + 1), ∃ (u : V) (hu : G.owner u = .one),
        ∀ l ≥ j.1 * t + t,
          (G.siIter r lam σ₀ l).next u hu ≠ (G.siIter r lam σ₀ (j.1 * t)).next u hu :=
      fun j ↦ G.exists_eliminated_edge r hlam0 hlam1 σ₀ (j.1 * t) ht1 htlam (hall_ne j)
    let f : Fin (m + 1) → G.edgeSet := fun j ↦
      let u := (hex j).choose
      let hu := (hex j).choose_spec.choose
      ⟨(u, (G.siIter r lam σ₀ (j.1 * t)).next u hu),
        G.mem_edgeSet.mpr ((G.siIter r lam σ₀ (j.1 * t)).mem_edge u hu)⟩
    have hcard : Fintype.card G.edgeSet < Fintype.card (Fin (m + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin, ← G.edgeCount_eq_card_edgeSet]
      exact Nat.lt_succ_self m
    obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ((hex j₁).choose,
          (G.siIter r lam σ₀ (j₁.1 * t)).next (hex j₁).choose (hex j₁).choose_spec.choose) =
        ((hex j₂).choose,
          (G.siIter r lam σ₀ (j₂.1 * t)).next (hex j₂).choose (hex j₂).choose_spec.choose) :=
      congrArg Subtype.val hfeq
    have hu_eq : (hex j₁).choose = (hex j₂).choose := congrArg Prod.fst hpair
    have hw_eq :
        (G.siIter r lam σ₀ (j₁.1 * t)).next (hex j₁).choose (hex j₁).choose_spec.choose =
        (G.siIter r lam σ₀ (j₂.1 * t)).next (hex j₂).choose (hex j₂).choose_spec.choose :=
      congrArg Prod.snd hpair
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · have hge : j₁.1 * t + t ≤ j₂.1 * t := by
        have : (j₁.1 + 1) * t ≤ j₂.1 * t := Nat.mul_le_mul_right t hlt
        linarith
      have hcontra := (hex j₁).choose_spec.choose_spec (j₂.1 * t) hge
      apply hcontra
      rw [hw_eq]
      congr 1
    · have hge : j₂.1 * t + t ≤ j₁.1 * t := by
        have : (j₂.1 + 1) * t ≤ j₁.1 * t := Nat.mul_le_mul_right t hgt
        linarith
      have hcontra := (hex j₂).choose_spec.choose_spec (j₁.1 * t) hge
      apply hcontra
      rw [← hw_eq]
      congr 1
      exact hu_eq.symm
  -- Once v^{m*t} = val_λ, we also have v^{m*t + 1} = val_λ, so σ^{m*t + 2} = σ^{m*t + 1}!
  have hval_succ : G.siValue r lam σ₀ (m * t + 1) = G.gameValue r lam := by
    apply le_antisymm (G.siValue_le_gameValue r hlam0 hlam1 σ₀ (m * t + 1))
    rw [← hval_opt]
    exact G.siValue_le_succ r hlam0 hlam1 σ₀ (m * t)
  refine ⟨m * t + 2, le_rfl, by omega, ?_⟩
  rw [show m * t + 2 = (m * t + 1) + 1 by omega, show m * t + 1 + 1 - 1 = m * t + 1 by omega]
  conv_lhs => rw [G.siIter_succ r lam σ₀ (m * t + 1)]
  conv_rhs => rw [G.siIter_succ r lam σ₀ (m * t)]
  unfold siStep
  change G.bellmanExtract₁ r lam (G.siValue r lam σ₀ (m * t + 1)) =
    G.bellmanExtract₁ r lam (G.siValue r lam σ₀ (m * t))
  rw [hval_succ, hval_opt]

/-- Choosing `t = ⌊log(1 / (1 - λ)) / (1 - λ)⌋ + 1` ensures `λ^t < 1 - λ` for all `λ ∈ [0, 1)`. -/
private lemma pow_contract_step_lt {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let t := ⌊Real.log (1 / (1 - lam)) / (1 - lam)⌋₊ + 1
    lam ^ t < 1 - lam := by
  intro t
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases h0 : lam = 0
  · subst h0
    simp [t]
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
    have hlog_pos : 0 < Real.log (1 / (1 - lam)) := by
      refine Real.log_pos ?_
      rw [one_lt_div h1m]
      linarith
    have ht_gt : Real.log (1 / (1 - lam)) / (1 - lam) < (t : ℝ) := by
      simpa [t] using Nat.lt_floor_add_one (Real.log (1 / (1 - lam)) / (1 - lam))
    have hmul_gt : Real.log (1 / (1 - lam)) < (t : ℝ) * (1 - lam) :=
      (div_lt_iff₀ h1m).mp ht_gt
    have hle_exp : lam ≤ Real.exp (-(1 - lam)) := by
      have := Real.add_one_le_exp (-(1 - lam))
      linarith
    calc
      lam ^ t ≤ (Real.exp (-(1 - lam))) ^ t := pow_le_pow_left₀ hlam0 hle_exp t
      _ = Real.exp (-((t : ℝ) * (1 - lam))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ < Real.exp (-Real.log (1 / (1 - lam))) := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 - lam := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- Unconditional termination of Strategy Iteration for every finite game and `λ ∈ [0, 1)`. -/
theorem si_terminates (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) :
    ∃ k : ℕ, G.siTerminatesAt r lam σ₀ k := by
  obtain ⟨k, _, hterm⟩ := G.si_terminates_within_mul_add_two r hlam0 hlam1 σ₀
    (Nat.succ_le_succ (Nat.zero_le _)) (pow_contract_step_lt hlam0 hlam1)
  exact ⟨k, hterm⟩

/-- Number of iterations until Algorithm 1 terminates on `(G, r, λ, σ^0)`. -/
noncomputable def siTermSteps (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) : ℕ := by
  classical
  exact Nat.find (G.si_terminates r hlam0 hlam1 σ₀)

/-- Final strategy `σ*` returned by Algorithm 1 on `(G, r, λ, σ^0)`. -/
noncomputable def siOutput (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) : Strategy₁ G :=
  G.siIter r lam σ₀ (G.siTermSteps r hlam0 hlam1 σ₀)

theorem siTermSteps_spec (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) :
    G.siTerminatesAt r lam σ₀ (G.siTermSteps r hlam0 hlam1 σ₀) := by
  classical
  exact Nat.find_spec (G.si_terminates r hlam0 hlam1 σ₀)

theorem siTermSteps_le_of_terminatesAt (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) {k : ℕ}
    (hk : G.siTerminatesAt r lam σ₀ k) :
    G.siTermSteps r hlam0 hlam1 σ₀ ≤ k := by
  classical
  exact Nat.find_min' (G.si_terminates r hlam0 hlam1 σ₀) hk

/-- Algorithm 1 always returns an optimal player-1 strategy. -/
theorem siOutput_isOptimal₁ (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ₀ : Strategy₁ G) :
    G.IsOptimal₁ r lam (G.siOutput r hlam0 hlam1 σ₀) :=
  G.isOptimal₁_of_siTerminatesAt r hlam0 hlam1 (G.siTermSteps_spec r hlam0 hlam1 σ₀)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have h2 : (3 / 4 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 2 := by gcongr
  have hexp : (Real.exp (-(1 / 4 : ℝ))) ^ 2 = (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    norm_num
  rw [hexp] at h2
  have hgt : (1 / 2 : ℝ) < (3 / 4 : ℝ) ^ 2 := by norm_num
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hgt h2) hpos
  rw [inv_mul_cancel₀ hpos.ne'] at hmul
  linarith

/-- Theorem 3.1(2) (, Hansen–Miltersen–Zwick
2013): for every turn-based game with `n ≥ 2` vertices and `m` edges, reward function `r`, and
discount factor `λ ∈ [0, 1)`, Strategy Iteration terminates at an optimal player-1 strategy in at
most `5 * (m / (1 - λ)) * log (n / (1 - λ))` iterations. -/
theorem si_iteration_bound_hmz (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hn : 2 ≤ Fintype.card V) (σ₀ : Strategy₁ G) :
    (G.siTermSteps r hlam0 hlam1 σ₀ : ℝ) ≤
      5 * ((G.edgeCount : ℝ) / (1 - lam)) * Real.log ((Fintype.card V : ℝ) / (1 - lam)) := by
  set t := ⌊Real.log (1 / (1 - lam)) / (1 - lam)⌋₊ + 1
  obtain ⟨k, hk_le, hterm⟩ := G.si_terminates_within_mul_add_two r hlam0 hlam1 σ₀
    (Nat.succ_le_succ (Nat.zero_le _)) (pow_contract_step_lt hlam0 hlam1)
  have hsteps : G.siTermSteps r hlam0 hlam1 σ₀ ≤ G.edgeCount * t + 2 :=
    (G.siTermSteps_le_of_terminatesAt r hlam0 hlam1 σ₀ hterm).trans hk_le
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1m_le1 : 1 - lam ≤ 1 := by linarith
  have hm_ge2 : 2 ≤ G.edgeCount := hn.trans G.card_le_edgeCount
  have hm_r : (2 : ℝ) ≤ (G.edgeCount : ℝ) := by exact_mod_cast hm_ge2
  have hn_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log ((Fintype.card V : ℝ) / (1 - lam)) := by
    have hge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) / (1 - lam) := by
      rw [le_div_iff₀ h1m]
      nlinarith
    exact log_two_gt_half.le.trans (Real.log_le_log (by norm_num) hge2)
  have hlog_mono :
      Real.log (1 / (1 - lam)) ≤ Real.log ((Fintype.card V : ℝ) / (1 - lam)) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
    linarith
  have hlog_nn : 0 ≤ Real.log (1 / (1 - lam)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div h1m]
    linarith
  have ht_le : (t : ℝ) ≤ Real.log (1 / (1 - lam)) / (1 - lam) + 1 := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ Real.log (1 / (1 - lam)) / (1 - lam))
    push_cast [t]
    linarith
  have hone_le_inv : (1 : ℝ) ≤ 1 / (1 - lam) := by
    rw [one_le_div h1m]; linarith
  have hsteps_r : (G.siTermSteps r hlam0 hlam1 σ₀ : ℝ) ≤ (G.edgeCount : ℝ) * (t : ℝ) + 2 := by
    exact_mod_cast hsteps
  set L := Real.log ((Fintype.card V : ℝ) / (1 - lam))
  have hterm1 : (G.edgeCount : ℝ) * (Real.log (1 / (1 - lam)) / (1 - lam)) ≤
      ((G.edgeCount : ℝ) / (1 - lam)) * L := by
    have : (G.edgeCount : ℝ) * (Real.log (1 / (1 - lam)) / (1 - lam)) =
        ((G.edgeCount : ℝ) / (1 - lam)) * Real.log (1 / (1 - lam)) := by ring
    rw [this]
    gcongr
  have hterm2 : (G.edgeCount : ℝ) ≤ 2 * ((G.edgeCount : ℝ) / (1 - lam)) * L := by
    have h1 : (1 : ℝ) ≤ 2 * (1 / (1 - lam)) * L := by nlinarith
    have h2 : (G.edgeCount : ℝ) * 1 ≤ (G.edgeCount : ℝ) * (2 * (1 / (1 - lam)) * L) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (G.edgeCount : ℝ) * (2 * (1 / (1 - lam)) * L) =
        2 * ((G.edgeCount : ℝ) / (1 - lam)) * L := by ring
    linarith
  calc
    (G.siTermSteps r hlam0 hlam1 σ₀ : ℝ)
      ≤ (G.edgeCount : ℝ) * (t : ℝ) + 2 := hsteps_r
    _ ≤ (G.edgeCount : ℝ) * (Real.log (1 / (1 - lam)) / (1 - lam) + 1) + (G.edgeCount : ℝ) := by
        nlinarith
    _ = (G.edgeCount : ℝ) * (Real.log (1 / (1 - lam)) / (1 - lam)) + 2 * (G.edgeCount : ℝ) := by
        ring
    _ ≤ ((G.edgeCount : ℝ) / (1 - lam)) * L + 2 * (2 * ((G.edgeCount : ℝ) / (1 - lam)) * L) := by
        linarith
    _ = 5 * ((G.edgeCount : ℝ) / (1 - lam)) * L := by ring

/-- Edge case `n = 1`: when `|V| = 1`, there is a unique positional strategy, so SI terminates in
exactly `1` iteration. -/
theorem si_iteration_bound_card_one (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hn : Fintype.card V = 1) (σ₀ : Strategy₁ G) :
    G.siTermSteps r hlam0 hlam1 σ₀ = 1 := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn.le
  have hterm1 : G.siTerminatesAt r lam σ₀ 1 := by
    refine ⟨Nat.one_pos, ?_⟩
    ext v hv
    exact Subsingleton.elim _ _
  have hle1 := G.siTermSteps_le_of_terminatesAt r hlam0 hlam1 σ₀ hterm1
  have hpos := (G.siTermSteps_spec r hlam0 hlam1 σ₀).1
  omega

/-- Edge case `W = 0`: when all edge rewards are `0`, SI terminates in at most `2` iterations. -/
theorem si_iteration_bound_zero_reward (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hW0 : G.maxAbsReward r = 0) (σ₀ : Strategy₁ G) :
    G.siTermSteps r hlam0 hlam1 σ₀ ≤ 2 := by
  have hpay0 :
      ∀ (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V), G.discountedPayoff r lam σ τ v = 0 := by
    intro σ τ v
    have hle := G.abs_discountedPayoff_le r hlam0 hlam1 σ τ v
    rw [hW0] at hle
    simp only [Nat.cast_zero, zero_div] at hle
    exact abs_nonpos_iff.mp hle
  have hterm2 : G.siTerminatesAt r lam σ₀ 2 := by
    refine ⟨by decide, ?_⟩
    rw [show (2 : ℕ) - 1 = 1 by rfl]
    conv_lhs => rw [G.siIter_succ r lam σ₀ 1]
    conv_rhs => rw [G.siIter_succ r lam σ₀ 0]
    unfold siStep
    have heq : G.discountedPayoff r lam (G.siIter r lam σ₀ 1)
          (G.bestResponse₂ r lam (G.siIter r lam σ₀ 1)) =
        G.discountedPayoff r lam (G.siIter r lam σ₀ 0)
          (G.bestResponse₂ r lam (G.siIter r lam σ₀ 0)) := by
      funext v
      rw [hpay0, hpay0]
    rw [heq]
  exact G.siTermSteps_le_of_terminatesAt r hlam0 hlam1 σ₀ hterm2

/-! ### Lemma 5.3, Corollary 5.5, and Theorem 3.2 (Main Result) -/

/-- Critical discount threshold from Lemma 5.3 and Corollary 5.5:
`λ₀ = 1 - (24 W (2n + 1)^(7 W^(1/4) √n + 6))⁻¹`. -/
noncomputable def thresholdDiscount (n W : ℕ) : ℝ :=
  1 - (24 * (W : ℝ) * (2 * (n : ℝ) + 1) ^ (7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6))⁻¹

theorem thresholdDiscount_nonneg {n W : ℕ} (hn : 0 < n) (hW : 0 < W) :
    0 ≤ thresholdDiscount n W := by
  unfold thresholdDiscount
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hbase : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
  have hexp : (0 : ℝ) ≤ 7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6 := by positivity
  have hpow : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ (7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6) :=
    Real.one_le_rpow hbase hexp
  have hden : (1 : ℝ) ≤ 24 * (W : ℝ) *
      (2 * (n : ℝ) + 1) ^ (7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6) := by nlinarith
  have hinv : (24 * (W : ℝ) *
      (2 * (n : ℝ) + 1) ^ (7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hden
  linarith

theorem thresholdDiscount_lt_one {n W : ℕ} (hn : 0 < n) (hW : 0 < W) :
    thresholdDiscount n W < 1 := by
  unfold thresholdDiscount
  have hden_pos :
      0 < 24 * (W : ℝ) * (2 * (n : ℝ) + 1) ^ (7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6) := by
    have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    have hnpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    positivity
  have hinv_pos : 0 < (24 * (W : ℝ) *
      (2 * (n : ℝ) + 1) ^ (7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6))⁻¹ :=
    inv_pos.mpr hden_pos
  linarith

/-- Nonzero cross-difference `F = P₁ (1 - X^{c₂}) - P₂ (1 - X^{c₁})` has no real roots in
`[thresholdDiscount n W, 1)` when `deg P_i ≤ n`, `IsCoeffBounded P_i (3W)`, and `c_i ≤ n`. -/
private lemma rational_diff_no_root_above_threshold {n W c₁ c₂ : ℕ}
    (hn : 0 < n) (hW : 0 < W) (hc₁n : c₁ ≤ n) (hc₂n : c₂ ≤ n)
    {P₁ P₂ : ℤ[X]} (hd₁ : P₁.natDegree ≤ n) (hd₂ : P₂.natDegree ≤ n)
    (hb₁ : IsCoeffBounded P₁ (3 * W)) (hb₂ : IsCoeffBounded P₂ (3 * W))
    (hF0 : P₁ * lassoDenPoly c₂ - P₂ * lassoDenPoly c₁ ≠ 0)
    {x : ℝ} (hx_lo : thresholdDiscount n W ≤ x) (hx_hi : x < 1) :
    ((P₁ * lassoDenPoly c₂ - P₂ * lassoDenPoly c₁).map (Int.castRingHom ℝ)).eval x ≠ 0 := by
  intro hroot
  set F : ℤ[X] := P₁ * lassoDenPoly c₂ - P₂ * lassoDenPoly c₁
  have hF_deg : F.natDegree ≤ 2 * n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by have := lassoDenPoly_natDegree_le c₂; omega)
    · exact Polynomial.natDegree_mul_le.trans (by have := lassoDenPoly_natDegree_le c₁; omega)
  have hF_W : IsCoeffBounded F (12 * W) := by
    have h1 : IsCoeffBounded (P₁ * lassoDenPoly c₂) (6 * W) := by
      simpa [show 2 * (3 * W) = 6 * W by omega] using isCoeffBounded_mul_lassoDenPoly hb₁ c₂
    have h2 : IsCoeffBounded (P₂ * lassoDenPoly c₁) (6 * W) := by
      simpa [show 2 * (3 * W) = 6 * W by omega] using isCoeffBounded_mul_lassoDenPoly hb₂ c₁
    simpa [F, show 6 * W + 6 * W = 12 * W by omega] using isCoeffBounded_sub h1 h2
  have hsub := subexp_root_lower_bound hF0 hF_deg hF_W (by omega : 0 < 12 * W) hroot hx_hi.ne
  have hconst : (16 / 7 : ℝ) * ((12 * W : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 * n : ℕ) <
      7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n := by
    have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h12 : ((12 * W : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
        (12 : ℝ) ^ (1 / 4 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Nat.cast_mul, Real.mul_rpow (by norm_num) hWpos.le]; norm_num
    have h2n : Real.sqrt ((2 * n : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt n := by
      rw [Nat.cast_mul, Real.sqrt_mul (by norm_num)]; norm_num
    rw [h12, h2n]
    have hnum : (16 / 7 : ℝ) * (12 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 < 7 := by
      have hpow4 : ((16 / 7 : ℝ) * (12 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 4 < (7 : ℝ) ^ 4 := by
        have h12_4 : ((12 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 12 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have h2_4 : (Real.sqrt 2) ^ 4 = 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
        rw [mul_pow, mul_pow, h12_4, h2_4]; norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4
    have hfac : 0 < (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n := by positivity
    nlinarith
  set e₁ : ℝ := (16 / 7 : ℝ) * ((12 * W : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 * n : ℕ) + 6
  set e₂ : ℝ := 7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6
  have he_lt : e₁ < e₂ := by dsimp only [e₁, e₂]; linarith
  have hbase_gt1 : (1 : ℝ) < 2 * (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_lt : (2 * (n : ℝ) + 1) ^ e₁ < (2 * (n : ℝ) + 1) ^ e₂ :=
    Real.rpow_lt_rpow_of_exponent_lt hbase_gt1 he_lt
  have h24 : 2 * ((12 * W : ℕ) : ℝ) = 24 * (W : ℝ) := by push_cast; ring
  have h2n1 : ((2 * n : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
  have hWpos : (0 : ℝ) < 24 * (W : ℝ) := by
    have : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    positivity
  have hden_lt :
      2 * ((12 * W : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + 1) ^ e₁ <
        24 * (W : ℝ) * (2 * (n : ℝ) + 1) ^ e₂ := by
    rw [h24, h2n1]
    exact mul_lt_mul_of_pos_left hpow_lt hWpos
  have hden_pos1 : 0 < 2 * ((12 * W : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + 1) ^ e₁ := by
    rw [h24, h2n1]
    positivity
  have hinv_lt :
      (24 * (W : ℝ) * (2 * (n : ℝ) + 1) ^ e₂)⁻¹ <
        1 / (2 * ((12 * W : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + 1) ^ e₁) := by
    rw [one_div]
    exact inv_strictAnti₀ hden_pos1 hden_lt
  have h1ml : 1 - thresholdDiscount n W = (24 * (W : ℝ) * (2 * (n : ℝ) + 1) ^ e₂)⁻¹ := by
    unfold thresholdDiscount
    dsimp only [e₂]
    ring
  have h1mx : |1 - x| = 1 - x := abs_of_pos (sub_pos.mpr hx_hi)
  rw [h1mx] at hsub
  change 1 / (2 * ((12 * W : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + 1) ^ e₁) < 1 - x at hsub
  linarith

/-- Core polynomial sign-persistence lemma above `thresholdDiscount n W`: for any two rational
functions `P₁ / (1 - X^{c₁})` and `P₂ / (1 - X^{c₂})` with `deg P_i ≤ n`, `IsCoeffBounded P_i (3W)`,
and `0 < c_i ≤ n`, the inequality `(P₁ / Q₁)(λ₀) ≥ (P₂ / Q₂)(λ₀)` implies
`(P₁ / Q₁)(λ) ≥ (P₂ / Q₂)(λ)` for all `λ ∈ [λ₀, 1)`. -/
private lemma rational_le_invariant_above_threshold {n W c₁ c₂ : ℕ}
    (hn : 0 < n) (hW : 0 < W) (hc₁ : 0 < c₁) (hc₁n : c₁ ≤ n) (hc₂ : 0 < c₂) (hc₂n : c₂ ≤ n)
    {P₁ P₂ : ℤ[X]} (hd₁ : P₁.natDegree ≤ n) (hd₂ : P₂.natDegree ≤ n)
    (hb₁ : IsCoeffBounded P₁ (3 * W)) (hb₂ : IsCoeffBounded P₂ (3 * W))
    {lam : ℝ} (hlam_lo : thresholdDiscount n W ≤ lam) (hlam_hi : lam < 1)
    (hge0 :
      (P₂.map (Int.castRingHom ℝ)).eval (thresholdDiscount n W) /
          ((lassoDenPoly c₂).map (Int.castRingHom ℝ)).eval (thresholdDiscount n W) ≤
        (P₁.map (Int.castRingHom ℝ)).eval (thresholdDiscount n W) /
          ((lassoDenPoly c₁).map (Int.castRingHom ℝ)).eval (thresholdDiscount n W)) :
    (P₂.map (Int.castRingHom ℝ)).eval lam /
        ((lassoDenPoly c₂).map (Int.castRingHom ℝ)).eval lam ≤
      (P₁.map (Int.castRingHom ℝ)).eval lam /
        ((lassoDenPoly c₁).map (Int.castRingHom ℝ)).eval lam := by
  set lam₀ := thresholdDiscount n W
  have hlam₀0 : 0 ≤ lam₀ := thresholdDiscount_nonneg hn hW
  have hlam₀1 : lam₀ < 1 := thresholdDiscount_lt_one hn hW
  have hlam0 : 0 ≤ lam := hlam₀0.trans hlam_lo
  set F : ℤ[X] := P₁ * lassoDenPoly c₂ - P₂ * lassoDenPoly c₁
  have hF_eval : ∀ x : ℝ, (F.map (Int.castRingHom ℝ)).eval x =
      (P₁.map (Int.castRingHom ℝ)).eval x * ((lassoDenPoly c₂).map (Int.castRingHom ℝ)).eval x -
      (P₂.map (Int.castRingHom ℝ)).eval x * ((lassoDenPoly c₁).map (Int.castRingHom ℝ)).eval x := by
    intro x
    simp [F]
  have hF_lam₀_nn : 0 ≤ (F.map (Int.castRingHom ℝ)).eval lam₀ := by
    have hq₁ := lassoDenPoly_eval_pos hc₁ hlam₀0 hlam₀1
    have hq₂ := lassoDenPoly_eval_pos hc₂ hlam₀0 hlam₀1
    rw [div_le_div_iff₀ hq₂ hq₁] at hge0
    rw [hF_eval lam₀]
    linarith
  suffices hF_lam_nn : 0 ≤ (F.map (Int.castRingHom ℝ)).eval lam by
    have hq₁ := lassoDenPoly_eval_pos hc₁ hlam0 hlam_hi
    have hq₂ := lassoDenPoly_eval_pos hc₂ hlam0 hlam_hi
    rw [div_le_div_iff₀ hq₂ hq₁]
    rw [hF_eval lam] at hF_lam_nn
    linarith
  by_cases hF0 : F = 0
  · simp [hF0]
  · by_contra hneg
    push Not at hneg
    have hF_lam₀_pos : 0 < (F.map (Int.castRingHom ℝ)).eval lam₀ :=
      lt_of_le_of_ne hF_lam₀_nn
        (Ne.symm (rational_diff_no_root_above_threshold hn hW hc₁n hc₂n hd₁ hd₂ hb₁ hb₂ hF0
          le_rfl hlam₀1))
    have hcont : ContinuousOn (fun x : ℝ ↦ (F.map (Int.castRingHom ℝ)).eval x) (Set.Icc lam₀ lam) :=
      (F.map (Int.castRingHom ℝ)).continuous.continuousOn
    obtain ⟨c, hc_mem, hc_root⟩ := intermediate_value_Icc' hlam_lo hcont ⟨hneg.le, hF_lam₀_pos.le⟩
    exact rational_diff_no_root_above_threshold hn hW hc₁n hc₂n hd₁ hd₂ hb₁ hb₂ hF0
      hc_mem.1 (hc_mem.2.trans_lt hlam_hi) hc_root

omit [LinearOrder V] in
/-- Lemma 5.3: with
`λ₀ = 1 - (24 W (2n + 1)^(7 W^(1/4) √n + 6))⁻¹`, the comparison between any two strategy profiles
at vertex `v` is invariant across the entire interval `[λ₀, 1)`. -/
theorem ordering_of_strategy_profiles (r : V → V → ℤ)
    (hW : 0 < G.maxAbsReward r) (v : V)
    (σ₁ : Strategy₁ G) (τ₁ : Strategy₂ G) (σ₂ : Strategy₁ G) (τ₂ : Strategy₂ G)
    {lam : ℝ}
    (hlam_lo : thresholdDiscount (Fintype.card V) (G.maxAbsReward r) ≤ lam)
    (hlam_hi : lam < 1)
    (hge : G.discountedPayoff r (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) σ₂ τ₂ v ≤
      G.discountedPayoff r (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) σ₁ τ₁ v) :
    G.discountedPayoff r lam σ₂ τ₂ v ≤ G.discountedPayoff r lam σ₁ τ₁ v := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hlam₀0 := thresholdDiscount_nonneg hn hW
  have hlam₀1 := thresholdDiscount_lt_one hn hW
  obtain ⟨P₁, c₁, hc₁, hc₁n, hd₁, hb₁, hrep₁⟩ := G.exists_lasso_poly_representation r σ₁ τ₁ v
  obtain ⟨P₂, c₂, hc₂, hc₂n, hd₂, hb₂, hrep₂⟩ := G.exists_lasso_poly_representation r σ₂ τ₂ v
  rw [hrep₁ _ hlam₀0 hlam₀1, hrep₂ _ hlam₀0 hlam₀1] at hge
  rw [hrep₁ _ (hlam₀0.trans hlam_lo) hlam_hi, hrep₂ _ (hlam₀0.trans hlam_lo) hlam_hi]
  exact rational_le_invariant_above_threshold hn hW hc₁ hc₁n hc₂ hc₂n hd₁ hd₂ hb₁ hb₂
    hlam_lo hlam_hi hge

omit [LinearOrder V] in
/-- Remark 5.4: equality of two strategy profiles at `λ₀` implies equality on all of `[λ₀, 1)`. -/
theorem ordering_of_strategy_profiles_eq (r : V → V → ℤ)
    (hW : 0 < G.maxAbsReward r) (v : V)
    (σ₁ : Strategy₁ G) (τ₁ : Strategy₂ G) (σ₂ : Strategy₁ G) (τ₂ : Strategy₂ G)
    {lam : ℝ}
    (hlam_lo : thresholdDiscount (Fintype.card V) (G.maxAbsReward r) ≤ lam)
    (hlam_hi : lam < 1)
    (heq : G.discountedPayoff r (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) σ₁ τ₁ v =
      G.discountedPayoff r (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) σ₂ τ₂ v) :
    G.discountedPayoff r lam σ₁ τ₁ v = G.discountedPayoff r lam σ₂ τ₂ v :=
  le_antisymm
    (G.ordering_of_strategy_profiles r hW v σ₂ τ₂ σ₁ τ₁ hlam_lo hlam_hi heq.le)
    (G.ordering_of_strategy_profiles r hW v σ₁ τ₁ σ₂ τ₂ hlam_lo hlam_hi heq.ge)

omit [LinearOrder V] in
/-- Bidirectional one-step Bellman comparison invariance above `thresholdDiscount n W`: for any
edges `(v, u₁)` and `(v, u₂)` and profile `(σ, τ)`, the ordering of
`r(v, u_i) + λ Disc_λ(G_{u_i}^{σ, τ})` is identical at `λ₀` and at every `λ ∈ [λ₀, 1)`. -/
theorem ordering_of_bellman_step (r : V → V → ℤ)
    (hW : 0 < G.maxAbsReward r) {v u₁ u₂ : V} (hu₁ : G.edge v u₁) (hu₂ : G.edge v u₂)
    (σ : Strategy₁ G) (τ : Strategy₂ G)
    {lam : ℝ}
    (hlam_lo : thresholdDiscount (Fintype.card V) (G.maxAbsReward r) ≤ lam)
    (hlam_hi : lam < 1) :
    ((r v u₁ : ℝ) + thresholdDiscount (Fintype.card V) (G.maxAbsReward r) *
        G.discountedPayoff r (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) σ τ u₁ ≤
      (r v u₂ : ℝ) + thresholdDiscount (Fintype.card V) (G.maxAbsReward r) *
        G.discountedPayoff r (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) σ τ u₂) ↔
    ((r v u₁ : ℝ) + lam * G.discountedPayoff r lam σ τ u₁ ≤
      (r v u₂ : ℝ) + lam * G.discountedPayoff r lam σ τ u₂) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hlam₀0 := thresholdDiscount_nonneg hn hW
  have hlam₀1 := thresholdDiscount_lt_one hn hW
  obtain ⟨P₁, c₁, hc₁, hc₁n, hd₁, hb₁, hrep₁⟩ :=
    G.exists_bellman_step_poly_representation r hu₁ σ τ
  obtain ⟨P₂, c₂, hc₂, hc₂n, hd₂, hb₂, hrep₂⟩ :=
    G.exists_bellman_step_poly_representation r hu₂ σ τ
  rw [hrep₁ _ hlam₀0 hlam₀1, hrep₂ _ hlam₀0 hlam₀1,
    hrep₁ _ (hlam₀0.trans hlam_lo) hlam_hi, hrep₂ _ (hlam₀0.trans hlam_lo) hlam_hi]
  constructor
  · exact rational_le_invariant_above_threshold hn hW hc₂ hc₂n hc₁ hc₁n hd₂ hd₁ hb₂ hb₁
      hlam_lo hlam_hi
  · intro hlam_le
    by_contra hnot
    push Not at hnot
    have hrev := rational_le_invariant_above_threshold hn hW hc₁ hc₁n hc₂ hc₂n hd₁ hd₂ hb₁ hb₂
      hlam_lo hlam_hi hnot.le
    have heq_lam :
        (P₁.map (Int.castRingHom ℝ)).eval lam /
            ((lassoDenPoly c₁).map (Int.castRingHom ℝ)).eval lam =
          (P₂.map (Int.castRingHom ℝ)).eval lam /
            ((lassoDenPoly c₂).map (Int.castRingHom ℝ)).eval lam :=
      le_antisymm hlam_le hrev
    set F : ℤ[X] := P₁ * lassoDenPoly c₂ - P₂ * lassoDenPoly c₁
    have hq₁ := lassoDenPoly_eval_pos hc₁ (hlam₀0.trans hlam_lo) hlam_hi
    have hq₂ := lassoDenPoly_eval_pos hc₂ (hlam₀0.trans hlam_lo) hlam_hi
    have hFlam0 : (F.map (Int.castRingHom ℝ)).eval lam = 0 := by
      rw [div_eq_div_iff hq₁.ne' hq₂.ne'] at heq_lam
      simp only [F, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
        Polynomial.eval_mul]
      linarith
    have hFzero : F = 0 := by
      by_contra hFne
      exact rational_diff_no_root_above_threshold hn hW hc₁n hc₂n hd₁ hd₂ hb₁ hb₂ hFne
        hlam_lo hlam_hi hFlam0
    have hFlam₀ : (F.map (Int.castRingHom ℝ)).eval
        (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) = 0 := by
      rw [hFzero]; simp
    have hq₁₀ := lassoDenPoly_eval_pos hc₁ hlam₀0 hlam₀1
    have hq₂₀ := lassoDenPoly_eval_pos hc₂ hlam₀0 hlam₀1
    simp only [F, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
      Polynomial.eval_mul] at hFlam₀
    have heq0 :
        (P₁.map (Int.castRingHom ℝ)).eval (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) /
            ((lassoDenPoly c₁).map (Int.castRingHom ℝ)).eval
              (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) =
          (P₂.map (Int.castRingHom ℝ)).eval
              (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) /
            ((lassoDenPoly c₂).map (Int.castRingHom ℝ)).eval
              (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) := by
      rw [div_eq_div_iff hq₁₀.ne' hq₂₀.ne']
      linarith
    linarith

/-- Corollary 5.5: for any discount
factor `λ ∈ [λ₀, 1)` and initial strategy `σ^0`, Strategy Iteration generates the exact same
sequence of player-1 strategies (and player-2 best responses) for `λ₀` and `λ`. -/
theorem equivalence_of_si_sequences (r : V → V → ℤ)
    (hW : 0 < G.maxAbsReward r) {lam : ℝ}
    (hlam_lo : thresholdDiscount (Fintype.card V) (G.maxAbsReward r) ≤ lam)
    (hlam_hi : lam < 1) (σ₀ : Strategy₁ G) (k : ℕ) :
    G.siIter r (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) σ₀ k =
      G.siIter r lam σ₀ k := by
  set lam₀ := thresholdDiscount (Fintype.card V) (G.maxAbsReward r)
  by_cases hV : Nonempty V
  · have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV
    have hlam₀0 : 0 ≤ lam₀ := thresholdDiscount_nonneg hn hW
    have hlam₀1 : lam₀ < 1 := thresholdDiscount_lt_one hn hW
    have hlam0 : 0 ≤ lam := hlam₀0.trans hlam_lo
    induction k with
    | zero => simp
    | succ k ih =>
      rw [G.siIter_succ, G.siIter_succ, ← ih]
      set σ := G.siIter r lam₀ σ₀ k
      set τ₀ := G.bestResponse₂ r lam₀ σ
      have hτ₀_br0 : G.IsBestResponse₂ r lam₀ σ τ₀ :=
        G.bestResponse₂_isBestResponse₂ r hlam₀0 hlam₀1 σ
      have hτ₀_br : G.IsBestResponse₂ r lam σ τ₀ := by
        rw [G.isBestResponse₂_iff]
        intro τ' v
        exact G.ordering_of_strategy_profiles r hW v σ τ' σ τ₀ hlam_lo hlam_hi
          ((G.isBestResponse₂_iff r lam₀ σ τ₀).mp hτ₀_br0 τ' v)
      have hbr_eq : G.bestResponse₂ r lam₀ σ = G.bestResponse₂ r lam σ := by
        ext v hv
        unfold bestResponse₂ bellmanExtract₂
        dsimp only
        refine argminLeast_congr_order (G.succs v) (G.succs_nonempty v) fun u₁ hu₁ u₂ hu₂ ↦ ?_
        rw [G.minPayoffFor₁_eq_of_isBestResponse₂ r lam₀ hτ₀_br0 u₁,
          G.minPayoffFor₁_eq_of_isBestResponse₂ r lam₀ hτ₀_br0 u₂,
          G.minPayoffFor₁_eq_of_isBestResponse₂ r lam hτ₀_br u₁,
          G.minPayoffFor₁_eq_of_isBestResponse₂ r lam hτ₀_br u₂]
        exact G.ordering_of_bellman_step r hW (G.mem_succs.mp hu₁) (G.mem_succs.mp hu₂)
          σ τ₀ hlam_lo hlam_hi
      unfold siStep
      rw [← hbr_eq]
      ext v hv
      unfold bellmanExtract₁
      dsimp only
      exact argmaxLeast_congr_order (G.succs v) (G.succs_nonempty v) fun u₁ hu₁ u₂ hu₂ ↦
        G.ordering_of_bellman_step r hW (G.mem_succs.mp hu₁) (G.mem_succs.mp hu₂)
          σ τ₀ hlam_lo hlam_hi
  · ext v hv
    exact False.elim (hV ⟨v⟩)

/-- Equality of Strategy Iteration termination step counts across `[λ₀, 1)`. -/
theorem siTermSteps_eq_of_ge_threshold (r : V → V → ℤ)
    (hn : 0 < Fintype.card V) (hW : 0 < G.maxAbsReward r) {lam : ℝ}
    (hlam_lo : thresholdDiscount (Fintype.card V) (G.maxAbsReward r) ≤ lam)
    (hlam_hi : lam < 1) (σ₀ : Strategy₁ G) :
    G.siTermSteps r (thresholdDiscount_nonneg hn hW) (thresholdDiscount_lt_one hn hW) σ₀ =
      G.siTermSteps r ((thresholdDiscount_nonneg hn hW).trans hlam_lo) hlam_hi σ₀ := by
  have heq : ∀ k : ℕ,
      G.siTerminatesAt r (thresholdDiscount (Fintype.card V) (G.maxAbsReward r)) σ₀ k ↔
        G.siTerminatesAt r lam σ₀ k := by
    intro k
    unfold siTerminatesAt
    rw [G.equivalence_of_si_sequences r hW hlam_lo hlam_hi σ₀ k,
      G.equivalence_of_si_sequences r hW hlam_lo hlam_hi σ₀ (k - 1)]
  apply le_antisymm
  · exact G.siTermSteps_le_of_terminatesAt r _ _ σ₀ ((heq _).mpr (G.siTermSteps_spec r _ _ σ₀))
  · exact G.siTermSteps_le_of_terminatesAt r _ _ σ₀ ((heq _).mp (G.siTermSteps_spec r _ _ σ₀))

/-- Corollary 5.5 (output identity): `SI(G, λ₀, σ^0) = SI(G, λ, σ^0)` for all `λ ∈ [λ₀, 1)`. -/
theorem siOutput_eq_of_ge_threshold (r : V → V → ℤ)
    (hn : 0 < Fintype.card V) (hW : 0 < G.maxAbsReward r) {lam : ℝ}
    (hlam_lo : thresholdDiscount (Fintype.card V) (G.maxAbsReward r) ≤ lam)
    (hlam_hi : lam < 1) (σ₀ : Strategy₁ G) :
    G.siOutput r (thresholdDiscount_nonneg hn hW) (thresholdDiscount_lt_one hn hW) σ₀ =
      G.siOutput r ((thresholdDiscount_nonneg hn hW).trans hlam_lo) hlam_hi σ₀ := by
  unfold siOutput
  rw [G.siTermSteps_eq_of_ge_threshold r hn hW hlam_lo hlam_hi σ₀]
  exact G.equivalence_of_si_sequences r hW hlam_lo hlam_hi σ₀ _

/-- Theorem 3.2 (Main Result, ):
there exists a universal constant `C > 0` (explicitly `C = 110`) such that for every finite
turn-based discounted-sum game `G` with `n ≥ 2` vertices, integer reward function `r` with largest
absolute weight `W ≥ 1`, discount factor `λ ∈ [0, 1)`, and initial player-1 strategy `σ^0`,
Strategy Iteration terminates at an optimal player-1 strategy in at most `n^(C W^(1/4) √n)`
iterations. -/
theorem si_subexp_iteration_bound_explicit (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hn : 2 ≤ Fintype.card V) (hW : 1 ≤ G.maxAbsReward r) (σ₀ : Strategy₁ G) :
    (G.siTermSteps r hlam0 hlam1 σ₀ : ℝ) ≤
      (Fintype.card V : ℝ) ^
        (110 * (G.maxAbsReward r : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Fintype.card V)) := by
  set n := Fintype.card V
  set W := G.maxAbsReward r
  set lam₀ := thresholdDiscount n W
  have hn_pos : 0 < n := by omega
  have hW_pos : 0 < W := by omega
  have hlam₀0 : 0 ≤ lam₀ := thresholdDiscount_nonneg hn_pos hW_pos
  have hlam₀1 : lam₀ < 1 := thresholdDiscount_lt_one hn_pos hW_pos
  set A : ℝ := 24 * (W : ℝ) * (2 * (n : ℝ) + 1) ^ (7 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n + 6)
  have hA_eq : 1 - lam₀ = A⁻¹ := by
    unfold lam₀ thresholdDiscount
    dsimp only [A]
    ring
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hW_r : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hA_pos : 0 < A := by positivity
  have hhmz_A : (G.siTermSteps r hlam0 hlam1 σ₀ : ℝ) ≤
      5 * ((G.edgeCount : ℝ) * A) * Real.log ((n : ℝ) * A) := by
    by_cases hle : lam ≤ lam₀
    · have h1m_ge : A⁻¹ ≤ 1 - lam := by rw [← hA_eq]; linarith
      have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam1
      have hinv_le : 1 / (1 - lam) ≤ A := by
        rw [one_div]
        exact (inv_le_comm₀ hA_pos h1m_pos).mp h1m_ge
      have hhmz := G.si_iteration_bound_hmz r hlam0 hlam1 hn σ₀
      have hlog_le : Real.log ((n : ℝ) / (1 - lam)) ≤ Real.log ((n : ℝ) * A) := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_eq_mul_inv]
        have : (1 - lam)⁻¹ ≤ A := by rwa [one_div] at hinv_le
        gcongr
      have hm_nn : (0 : ℝ) ≤ (G.edgeCount : ℝ) := Nat.cast_nonneg _
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (1 - lam)) := by
        refine Real.log_nonneg ?_
        rw [one_le_div h1m_pos]
        linarith
      calc
        (G.siTermSteps r hlam0 hlam1 σ₀ : ℝ)
          ≤ 5 * ((G.edgeCount : ℝ) / (1 - lam)) * Real.log ((n : ℝ) / (1 - lam)) := hhmz
        _ = 5 * ((G.edgeCount : ℝ) * (1 / (1 - lam))) * Real.log ((n : ℝ) / (1 - lam)) := by ring
        _ ≤ 5 * ((G.edgeCount : ℝ) * A) * Real.log ((n : ℝ) * A) := by gcongr
    · push Not at hle
      have heq := G.siTermSteps_eq_of_ge_threshold r hn_pos hW_pos hle.le hlam1 σ₀
      rw [← heq]
      have hhmz := G.si_iteration_bound_hmz r hlam₀0 hlam₀1 hn σ₀
      have hdiv : (1 - lam₀)⁻¹ = A := by rw [hA_eq, inv_inv]
      have h1 : (G.edgeCount : ℝ) / (1 - lam₀) = (G.edgeCount : ℝ) * A := by
        rw [div_eq_mul_inv, hdiv]
      have h2 : (n : ℝ) / (1 - lam₀) = (n : ℝ) * A := by
        rw [div_eq_mul_inv, hdiv]
      rwa [h1, h2] at hhmz
  set S : ℝ := (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n
  have hS_ge1 : 1 ≤ S := by
    have h1 : (1 : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hW_r (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    nlinarith
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by positivity
  have h24_le : (24 : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : (2 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hn_r 5
    norm_num at this
    linarith
  have hW_le : (W : ℝ) ≤ (n : ℝ) ^ (8 * S) := by
    have hlogW : Real.log (W : ℝ) ≤ 4 * (W : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (W : ℝ) ^ (1 / 4 : ℝ))
      rw [Real.log_rpow (by positivity)] at h1
      linarith
    have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      log_two_gt_half.le.trans (Real.log_le_log (by norm_num) hn_r)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hlog_ineq : Real.log (W : ℝ) ≤ (8 * S) * Real.log (n : ℝ) := by
      have h1 : 4 * (W : ℝ) ^ (1 / 4 : ℝ) ≤ 4 * S := by
        dsimp only [S]; nlinarith [show (0 : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) by positivity]
      have h2 : 4 * S ≤ (8 * S) * Real.log (n : ℝ) := by nlinarith
      linarith
    calc
      (W : ℝ) = Real.exp (Real.log (W : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((8 * S) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog_ineq
      _ = (n : ℝ) ^ (8 * S) := by rw [Real.rpow_def_of_pos hn_pos_r, mul_comm]
  have h2n1_le : 2 * (n : ℝ) + 1 ≤ (n : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcub : 4 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      rw [pow_succ]
      nlinarith
    linarith
  have hpow_A : (2 * (n : ℝ) + 1) ^ (7 * S + 6) ≤ (n : ℝ) ^ (21 * S + 18) := by
    calc
      (2 * (n : ℝ) + 1) ^ (7 * S + 6)
        ≤ ((n : ℝ) ^ (3 : ℝ)) ^ (7 * S + 6) :=
          Real.rpow_le_rpow (by positivity) h2n1_le (by positivity)
      _ = (n : ℝ) ^ (21 * S + 18) := by rw [← Real.rpow_mul hn_pos_r.le]; ring_nf
  have hA_le : A ≤ (n : ℝ) ^ (52 * S) := by
    have hA_rw : A = 24 * (W : ℝ) * (2 * (n : ℝ) + 1) ^ (7 * S + 6) := by
      dsimp only [A, S]
      rw [mul_assoc 7]
    calc
      A = 24 * (W : ℝ) * (2 * (n : ℝ) + 1) ^ (7 * S + 6) := hA_rw
      _ ≤ (n : ℝ) ^ (5 : ℝ) * (n : ℝ) ^ (8 * S) * (n : ℝ) ^ (21 * S + 18) := by gcongr
      _ = (n : ℝ) ^ (5 + 8 * S + (21 * S + 18)) := by
          rw [← Real.rpow_add hn_pos_r, ← Real.rpow_add hn_pos_r]
      _ ≤ (n : ℝ) ^ (52 * S) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlog_nA : Real.log ((n : ℝ) * A) ≤ (n : ℝ) * A :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hm_le : (G.edgeCount : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast G.edgeCount_le_sq
  have h5_le : (5 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn_r 3
    norm_num at this
    linarith
  have hA_sq : A ^ 2 ≤ (n : ℝ) ^ (104 * S) := by
    calc
      A ^ 2 ≤ ((n : ℝ) ^ (52 * S)) ^ 2 := pow_le_pow_left₀ hA_pos.le hA_le 2
      _ = (n : ℝ) ^ (104 * S) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos_r.le]; ring_nf
  calc
    (G.siTermSteps r hlam0 hlam1 σ₀ : ℝ)
      ≤ 5 * ((G.edgeCount : ℝ) * A) * Real.log ((n : ℝ) * A) := hhmz_A
    _ ≤ 5 * ((G.edgeCount : ℝ) * A) * ((n : ℝ) * A) := by gcongr
    _ = 5 * (G.edgeCount : ℝ) * (n : ℝ) * A ^ 2 := by ring
    _ ≤ (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (104 * S) := by
        rw [Real.rpow_one]
        gcongr
    _ = (n : ℝ) ^ (3 + 2 + 1 + 104 * S) := by
        rw [← Real.rpow_add hn_pos_r, ← Real.rpow_add hn_pos_r, ← Real.rpow_add hn_pos_r]
    _ ≤ (n : ℝ) ^ (110 * S) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (n : ℝ) ^ (110 * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n) := by simp only [S]; ring_nf

end TurnBasedGame

/-- Theorem 3.2 (Main Result, existential big-`O` form, ): there exists an absolute constant `C
> 0` such that Strategy Iteration solves `DiscVal`
in at most `n^(C W^(1/4) √n)` iterations for every finite turn-based game with `n ≥ 2` vertices and
largest absolute reward `W ≥ 1`. -/
theorem si_subexp_iteration_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U : Type*} [Fintype U] [LinearOrder U] (G : TurnBasedGame U) (r : U → U → ℤ)
        {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1),
        2 ≤ Fintype.card U → 1 ≤ G.maxAbsReward r → ∀ σ₀ : Strategy₁ G,
          G.IsOptimal₁ r lam (G.siOutput r hlam0 hlam1 σ₀) ∧
          (G.siTermSteps r hlam0 hlam1 σ₀ : ℝ) ≤
            (Fintype.card U : ℝ) ^
              (C * (G.maxAbsReward r : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Fintype.card U)) :=
  ⟨110, by norm_num, fun {_ _ _} G r {_} hlam0 hlam1 hn hW σ₀ ↦
    ⟨G.siOutput_isOptimal₁ r hlam0 hlam1 σ₀,
     G.si_subexp_iteration_bound_explicit r hlam0 hlam1 hn hW σ₀⟩⟩

end Papers.arxiv_2405_02479

end
