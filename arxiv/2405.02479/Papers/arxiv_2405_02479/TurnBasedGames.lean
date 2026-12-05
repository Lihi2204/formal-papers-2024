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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2405_02479.PolynomialLowerBound

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turn-Based Discounted-Sum Games, Determinacy, and Lasso Polynomials

Formalizes Section 2 and Section 5.1 of Asadi, Chatterjee, Saona, and Svoboda (`arXiv:2405.02479`).

## Main definitions

* `Papers.arxiv_2405_02479.Player`: the two players (`one` maximizing, `two` minimizing).
* `Papers.arxiv_2405_02479.TurnBasedGame`: finite directed game graph `G = (V_1 ⊔ V_2, E)`
  where every vertex has at least one outgoing edge.
* `Papers.arxiv_2405_02479.Strategy₁`, `Papers.arxiv_2405_02479.Strategy₂`: positional
  strategies for player 1 and player 2.
* `Papers.arxiv_2405_02479.TurnBasedGame.play`,
  `Papers.arxiv_2405_02479.TurnBasedGame.discountedPayoff`: infinite play induced by a strategy
  profile and its discounted-sum payoff `Disc_λ(G_v^{σ, τ})`.
* `Papers.arxiv_2405_02479.TurnBasedGame.bellmanOp`,
  `Papers.arxiv_2405_02479.TurnBasedGame.bellmanOpP1`,
  `Papers.arxiv_2405_02479.TurnBasedGame.bellmanOpProfile`: Bellman contraction operators.
* `Papers.arxiv_2405_02479.TurnBasedGame.gameValue`,
  `Papers.arxiv_2405_02479.TurnBasedGame.maxMinValue`,
  `Papers.arxiv_2405_02479.TurnBasedGame.minMaxValue`: value functions.
* `Papers.arxiv_2405_02479.TurnBasedGame.IsOptimal₁`,
  `Papers.arxiv_2405_02479.TurnBasedGame.IsOptimal₂`,
  `Papers.arxiv_2405_02479.TurnBasedGame.IsBestResponse₂`: optimality and best-response
  predicates.
* `Papers.arxiv_2405_02479.TurnBasedGame.lassoNumPoly`,
  `Papers.arxiv_2405_02479.TurnBasedGame.lassoDenPoly`,
  `Papers.arxiv_2405_02479.TurnBasedGame.bellmanStepNumPoly`: integer polynomial representation
  of lasso-shaped plays and one-step Bellman lookaheads.

## Main results

* `Papers.arxiv_2405_02479.TurnBasedGame.determinacy_of_tbgs` (`Theorem 2.1`,
  , Condon 1992): unconditional proof of positional
  determinacy `max_σ min_τ Disc_λ(G_v^{σ,τ}) = min_τ max_σ Disc_λ(G_v^{σ,τ})`.
* `Papers.arxiv_2405_02479.TurnBasedGame.exists_optimal_strategy₁`,
  `Papers.arxiv_2405_02479.TurnBasedGame.exists_optimal_strategy₂`,
  `Papers.arxiv_2405_02479.TurnBasedGame.exists_bestResponse₂`: existence of globally optimal
  positional strategies and player-2 best responses.
* `Papers.arxiv_2405_02479.TurnBasedGame.exists_lasso_poly_representation`,
  `Papers.arxiv_2405_02479.TurnBasedGame.exists_bellman_step_poly_representation`: rational
  polynomial representations of degree at most `n` with integer coefficients bounded by `3W`.
-/

public section

namespace Papers.arxiv_2405_02479

open Polynomial
open scoped BigOperators Topology

/-- The two players in a turn-based game: player 1 maximizes and player 2 minimizes. -/
inductive Player where
  | one
  | two
  deriving DecidableEq, Repr

/-- A turn-based game `G = (V = V_1 ⊔ V_2, E)` on a vertex type `V`, where every vertex has at
least one outgoing edge. -/
@[ext]
structure TurnBasedGame (V : Type*) where
  /-- Partition of vertices between player 1 and player 2. -/
  owner : V → Player
  /-- Directed edge relation `edge v u` iff `(v, u) ∈ E`. -/
  edge : V → V → Prop
  /-- Every vertex has at least one outgoing edge. -/
  hasSucc : ∀ v : V, ∃ u : V, edge v u

namespace TurnBasedGame

variable {V : Type*} (G : TurnBasedGame V)

/-- Finite set of outgoing neighbors `E(v) = {u | (v, u) ∈ E}`. -/
noncomputable def succs [Fintype V] (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u ↦ G.edge v u)

theorem mem_succs [Fintype V] {v u : V} : u ∈ G.succs v ↔ G.edge v u := by
  classical
  simp [succs]

theorem succs_nonempty [Fintype V] (v : V) : (G.succs v).Nonempty := by
  obtain ⟨u, hu⟩ := G.hasSucc v
  exact ⟨u, G.mem_succs.mpr hu⟩

/-- Finite set of directed edges `E ⊆ V × V`. -/
noncomputable def edgeSet [Fintype V] : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e ↦ G.edge e.1 e.2)

theorem mem_edgeSet [Fintype V] {e : V × V} : e ∈ G.edgeSet ↔ G.edge e.1 e.2 := by
  classical
  simp [edgeSet]

/-- Number of edges `m = |E|`. -/
noncomputable def edgeCount [Fintype V] : ℕ :=
  G.edgeSet.card

/-- The edge count equals the cardinality of the finite edge set. -/
theorem edgeCount_eq_card_edgeSet [Fintype V] : G.edgeCount = G.edgeSet.card := by
  unfold edgeCount
  rfl

theorem card_le_edgeCount [Fintype V] : Fintype.card V ≤ G.edgeCount := by
  classical
  let f : V → V × V := fun v ↦ (v, (G.hasSucc v).choose)
  have hinj : Function.Injective f := fun v₁ v₂ h ↦ congrArg Prod.fst h
  have hsub : Finset.univ.image f ⊆ G.edgeSet := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
    exact G.mem_edgeSet.mpr (G.hasSucc v).choose_spec
  calc
    Fintype.card V = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ G.edgeSet.card := Finset.card_le_card hsub

theorem edgeCount_le_sq [Fintype V] : G.edgeCount ≤ (Fintype.card V) ^ 2 := by
  calc
    G.edgeSet.card ≤ (Finset.univ : Finset (V × V)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = (Fintype.card V) ^ 2 := by simp [sq]

/-- Largest absolute edge reward `W = max { |r(v, u)| | (v, u) ∈ E }`. -/
noncomputable def maxAbsReward [Fintype V] (r : V → V → ℤ) : ℕ :=
  G.edgeSet.sup (fun e ↦ (r e.1 e.2).natAbs)

/-- Upper bound on `maxAbsReward` from a uniform edgewise bound on `|r(v, u)|`. -/
theorem maxAbsReward_le [Fintype V] {r : V → V → ℤ} {B : ℕ}
    (h : ∀ v u : V, G.edge v u → (r v u).natAbs ≤ B) :
    G.maxAbsReward r ≤ B := by
  unfold maxAbsReward
  refine Finset.sup_le fun e he ↦ h e.1 e.2 (G.mem_edgeSet.mp he)

theorem abs_reward_le_maxAbsReward [Fintype V] (r : V → V → ℤ) {v u : V} (h : G.edge v u) :
    |r v u| ≤ (G.maxAbsReward r : ℤ) := by
  have hmem : (v, u) ∈ G.edgeSet := G.mem_edgeSet.mpr h
  have hle : (r v u).natAbs ≤ G.maxAbsReward r :=
    Finset.le_sup (f := fun e : V × V ↦ (r e.1 e.2).natAbs) hmem
  have : ((r v u).natAbs : ℤ) ≤ (G.maxAbsReward r : ℤ) := by exact_mod_cast hle
  simpa [Int.natCast_natAbs] using this

theorem abs_reward_real_le_maxAbsReward [Fintype V] (r : V → V → ℤ) {v u : V} (h : G.edge v u) :
    |(r v u : ℝ)| ≤ (G.maxAbsReward r : ℝ) := by
  have := G.abs_reward_le_maxAbsReward r h
  exact_mod_cast this

end TurnBasedGame

/-- Positional strategy `σ : V_1 → V` for player 1. -/
@[ext]
structure Strategy₁ {V : Type*} (G : TurnBasedGame V) where
  /-- Next vertex chosen at each player-1 vertex. -/
  next : ∀ v : V, G.owner v = .one → V
  /-- Chosen vertex is a valid successor in `G`. -/
  mem_edge : ∀ (v : V) (hv : G.owner v = .one), G.edge v (next v hv)

/-- Positional strategy `τ : V_2 → V` for player 2. -/
@[ext]
structure Strategy₂ {V : Type*} (G : TurnBasedGame V) where
  /-- Next vertex chosen at each player-2 vertex. -/
  next : ∀ v : V, G.owner v = .two → V
  /-- Chosen vertex is a valid successor in `G`. -/
  mem_edge : ∀ (v : V) (hv : G.owner v = .two), G.edge v (next v hv)

noncomputable instance instNonemptyStrategy₁ {V : Type*} (G : TurnBasedGame V) :
    Nonempty (Strategy₁ G) :=
  ⟨{ next := fun v _ ↦ (G.hasSucc v).choose
     mem_edge := fun v _ ↦ (G.hasSucc v).choose_spec }⟩

noncomputable instance instNonemptyStrategy₂ {V : Type*} (G : TurnBasedGame V) :
    Nonempty (Strategy₂ G) :=
  ⟨{ next := fun v _ ↦ (G.hasSucc v).choose
     mem_edge := fun v _ ↦ (G.hasSucc v).choose_spec }⟩

instance instFiniteStrategy₁ {V : Type*} [Finite V] (G : TurnBasedGame V) :
    Finite (Strategy₁ G) := by
  refine Finite.of_injective (f := fun σ : Strategy₁ G ↦ fun (v : {v : V // G.owner v = .one}) ↦
    σ.next v.1 v.2) ?_
  intro σ₁ σ₂ h
  ext v hv
  exact congrFun h ⟨v, hv⟩

instance instFiniteStrategy₂ {V : Type*} [Finite V] (G : TurnBasedGame V) :
    Finite (Strategy₂ G) := by
  refine Finite.of_injective (f := fun τ : Strategy₂ G ↦ fun (v : {v : V // G.owner v = .two}) ↦
    τ.next v.1 v.2) ?_
  intro τ₁ τ₂ h
  ext v hv
  exact congrFun h ⟨v, hv⟩

namespace TurnBasedGame

variable {V : Type*} (G : TurnBasedGame V)

/-- One step of the play determined by strategy profile `(σ, τ)` from vertex `v`. -/
def step (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) : V :=
  match h : G.owner v with
  | .one => σ.next v h
  | .two => τ.next v h

theorem step_of_owner_one (σ : Strategy₁ G) (τ : Strategy₂ G) {v : V} (hv : G.owner v = .one) :
    G.step σ τ v = σ.next v hv := by
  unfold step
  split
  · rfl
  · rename_i h'
    rw [hv] at h'
    cases h'

theorem step_of_owner_two (σ : Strategy₁ G) (τ : Strategy₂ G) {v : V} (hv : G.owner v = .two) :
    G.step σ τ v = τ.next v hv := by
  unfold step
  split
  · rename_i h'
    rw [hv] at h'
    cases h'
  · rfl

theorem step_mem_edge (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    G.edge v (G.step σ τ v) := by
  cases h : G.owner v with
  | one =>
    rw [G.step_of_owner_one σ τ h]
    exact σ.mem_edge v h
  | two =>
    rw [G.step_of_owner_two σ τ h]
    exact τ.mem_edge v h

/-- Infinite play `G_v^{σ, τ} = ⟨v_0, v_1, ...⟩` starting from `v` under `(σ, τ)`. -/
def play (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) (t : ℕ) : V :=
  (G.step σ τ)^[t] v

@[simp]
theorem play_zero (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    G.play σ τ v 0 = v := by
  unfold play
  rfl

theorem play_succ (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) (t : ℕ) :
    G.play σ τ v (t + 1) = G.step σ τ (G.play σ τ v t) :=
  Function.iterate_succ_apply' (G.step σ τ) t v

theorem play_succ_left (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) (t : ℕ) :
    G.play σ τ v (t + 1) = G.play σ τ (G.step σ τ v) t :=
  Function.iterate_succ_apply (G.step σ τ) t v

theorem play_add (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) (a b : ℕ) :
    G.play σ τ v (a + b) = G.play σ τ (G.play σ τ v a) b := by
  unfold play
  rw [← Function.iterate_add_apply, add_comm]

theorem play_edge (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) (t : ℕ) :
    G.edge (G.play σ τ v t) (G.play σ τ v (t + 1)) := by
  rw [play_succ]
  exact G.step_mem_edge σ τ _

/-- Discounted-sum payoff `Disc_λ(G_v^{σ, τ}) = ∑_{i ≥ 0} λ^i r(v_i, v_{i+1})`. -/
noncomputable def discountedPayoff (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) : ℝ :=
  ∑' i : ℕ, lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ)

theorem summable_discountedPayoff [Finite V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    Summable fun i : ℕ ↦ lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ) := by
  let _ := Fintype.ofFinite V
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ lam ^ i * (G.maxAbsReward r : ℝ)) ?_ ?_
  · exact (summable_geometric_of_lt_one hlam0 hlam1).mul_right _
  · intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0 i)]
    gcongr
    exact G.abs_reward_real_le_maxAbsReward r (G.play_edge σ τ v i)

theorem discountedPayoff_eq_step [Finite V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    G.discountedPayoff r lam σ τ v =
      (r v (G.step σ τ v) : ℝ) + lam * G.discountedPayoff r lam σ τ (G.step σ τ v) := by
  unfold discountedPayoff
  rw [(G.summable_discountedPayoff r hlam0 hlam1 σ τ v).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, play_zero, show G.play σ τ v 1 = G.step σ τ v from
    G.play_succ σ τ v 0]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [G.play_succ_left σ τ v i, G.play_succ_left σ τ v (i + 1), pow_succ']
  ring

theorem discountedPayoff_eq_sum_add_tail [Finite V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) (k : ℕ) :
    G.discountedPayoff r lam σ τ v =
      (∑ i ∈ Finset.range k, lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ)) +
        lam ^ k * G.discountedPayoff r lam σ τ (G.play σ τ v k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    rw [G.discountedPayoff_eq_step r hlam0 hlam1 σ τ (G.play σ τ v k), mul_add, ← mul_assoc,
      ← pow_succ, play_succ]

theorem abs_discountedPayoff_le [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    |G.discountedPayoff r lam σ τ v| ≤ (G.maxAbsReward r : ℝ) / (1 - lam) := by
  have hnorm : Summable fun i : ℕ ↦ lam ^ i * (G.maxAbsReward r : ℝ) :=
    (summable_geometric_of_lt_one hlam0 hlam1).mul_right _
  have hbound : ∀ i : ℕ,
      ‖lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ)‖ ≤
        lam ^ i * (G.maxAbsReward r : ℝ) := by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0 i)]
    gcongr
    exact G.abs_reward_real_le_maxAbsReward r (G.play_edge σ τ v i)
  have hsnorm : Summable fun i : ℕ ↦
      ‖lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hnorm
  calc
    |G.discountedPayoff r lam σ τ v|
      = ‖∑' i : ℕ, lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' i : ℕ, ‖lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ)‖ :=
        norm_tsum_le_tsum_norm hsnorm
    _ ≤ ∑' i : ℕ, lam ^ i * (G.maxAbsReward r : ℝ) :=
        hsnorm.tsum_le_tsum hbound hnorm
    _ = (∑' i : ℕ, lam ^ i) * (G.maxAbsReward r : ℝ) := tsum_mul_right
    _ = (G.maxAbsReward r : ℝ) / (1 - lam) := by
        rw [tsum_geometric_of_lt_one hlam0 hlam1]
        ring

/-! ### Bellman Operators and Contraction Fixed Points -/

private lemma abs_sup'_sub_sup'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} {C : ℝ} (hfg : ∀ u ∈ s, |f u - g u| ≤ C) :
    |s.sup' hs f - s.sup' hs g| ≤ C := by
  rw [abs_sub_le_iff]
  constructor
  · have hle : s.sup' hs f ≤ s.sup' hs g + C := by
      refine Finset.sup'_le hs f fun u hu ↦ ?_
      have h1 : f u - g u ≤ C := (abs_sub_le_iff.mp (hfg u hu)).1
      have h2 : g u ≤ s.sup' hs g := Finset.le_sup' g hu
      linarith
    linarith
  · have hle : s.sup' hs g ≤ s.sup' hs f + C := by
      refine Finset.sup'_le hs g fun u hu ↦ ?_
      have h1 : g u - f u ≤ C := (abs_sub_le_iff.mp (hfg u hu)).2
      have h2 : f u ≤ s.sup' hs f := Finset.le_sup' f hu
      linarith
    linarith

private lemma abs_inf'_sub_inf'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} {C : ℝ} (hfg : ∀ u ∈ s, |f u - g u| ≤ C) :
    |s.inf' hs f - s.inf' hs g| ≤ C := by
  rw [abs_sub_le_iff]
  constructor
  · have hle : s.inf' hs f - C ≤ s.inf' hs g := by
      refine Finset.le_inf' hs g fun u hu ↦ ?_
      have h1 : f u - g u ≤ C := (abs_sub_le_iff.mp (hfg u hu)).1
      have h2 : s.inf' hs f ≤ f u := Finset.inf'_le f hu
      linarith
    linarith
  · have hle : s.inf' hs g - C ≤ s.inf' hs f := by
      refine Finset.le_inf' hs f fun u hu ↦ ?_
      have h1 : g u - f u ≤ C := (abs_sub_le_iff.mp (hfg u hu)).2
      have h2 : s.inf' hs g ≤ g u := Finset.inf'_le g hu
      linarith
    linarith

/-- Profile Bellman operator `T_{σ, τ}(f)(v) = r(v, step(v)) + λ f(step(v))`. -/
def bellmanOpProfile (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (τ : Strategy₂ G) (f : V → ℝ) (v : V) : ℝ :=
  (r v (G.step σ τ v) : ℝ) + lam * f (G.step σ τ v)

/-- Evaluation formula for the profile Bellman operator. -/
theorem bellmanOpProfile_eq (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (τ : Strategy₂ G) (f : V → ℝ) (v : V) :
    G.bellmanOpProfile r lam σ τ f v = (r v (G.step σ τ v) : ℝ) + lam * f (G.step σ τ v) := by
  unfold bellmanOpProfile
  rfl

/-- Player-1-fixed Bellman operator `T_σ(f)`: follows `σ` on `V_1` and minimizes over `E(v)` on
`V_2`. -/
noncomputable def bellmanOpP1 [Fintype V] (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (f : V → ℝ) (v : V) : ℝ :=
  match h : G.owner v with
  | .one => (r v (σ.next v h) : ℝ) + lam * f (σ.next v h)
  | .two => (G.succs v).inf' (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u)

/-- Two-player Bellman operator `T(f)`: maximizes on `V_1` and minimizes on `V_2`. -/
noncomputable def bellmanOp [Fintype V] (r : V → V → ℤ) (lam : ℝ) (f : V → ℝ) (v : V) : ℝ :=
  match G.owner v with
  | .one => (G.succs v).sup' (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u)
  | .two => (G.succs v).inf' (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u)

theorem bellmanOpP1_of_owner_one [Fintype V] (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (f : V → ℝ) {v : V} (hv : G.owner v = .one) :
    G.bellmanOpP1 r lam σ f v = (r v (σ.next v hv) : ℝ) + lam * f (σ.next v hv) := by
  unfold bellmanOpP1
  split
  · rfl
  · rename_i h'
    rw [hv] at h'
    cases h'

theorem bellmanOpP1_of_owner_two [Fintype V] (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (f : V → ℝ) {v : V} (hv : G.owner v = .two) :
    G.bellmanOpP1 r lam σ f v =
      (G.succs v).inf' (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u) := by
  unfold bellmanOpP1
  split
  · rename_i h'
    rw [hv] at h'
    cases h'
  · rfl

theorem bellmanOp_of_owner_one [Fintype V] (r : V → V → ℤ) (lam : ℝ)
    (f : V → ℝ) {v : V} (hv : G.owner v = .one) :
    G.bellmanOp r lam f v =
      (G.succs v).sup' (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u) := by
  simp [bellmanOp, hv]

theorem bellmanOp_of_owner_two [Fintype V] (r : V → V → ℤ) (lam : ℝ)
    (f : V → ℝ) {v : V} (hv : G.owner v = .two) :
    G.bellmanOp r lam f v =
      (G.succs v).inf' (G.succs_nonempty v) (fun u ↦ (r v u : ℝ) + lam * f u) := by
  simp [bellmanOp, hv]

theorem bellmanOpProfile_monotone (r : V → V → ℤ) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (σ : Strategy₁ G) (τ : Strategy₂ G) :
    Monotone (G.bellmanOpProfile r lam σ τ) := by
  intro f g hfg v
  unfold bellmanOpProfile
  have := hfg (G.step σ τ v)
  nlinarith

theorem bellmanOpP1_monotone [Fintype V] (r : V → V → ℤ) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (σ : Strategy₁ G) :
    Monotone (G.bellmanOpP1 r lam σ) := by
  intro f g hfg v
  cases h : G.owner v with
  | one =>
    rw [G.bellmanOpP1_of_owner_one r lam σ f h, G.bellmanOpP1_of_owner_one r lam σ g h]
    have := hfg (σ.next v h)
    nlinarith
  | two =>
    rw [G.bellmanOpP1_of_owner_two r lam σ f h, G.bellmanOpP1_of_owner_two r lam σ g h]
    refine Finset.le_inf' (G.succs_nonempty v) _ fun u hu ↦ ?_
    refine le_trans (Finset.inf'_le (fun w ↦ (r v w : ℝ) + lam * f w) hu) ?_
    have := hfg u
    nlinarith

theorem bellmanOp_monotone [Fintype V] (r : V → V → ℤ) {lam : ℝ} (hlam0 : 0 ≤ lam) :
    Monotone (G.bellmanOp r lam) := by
  intro f g hfg v
  cases h : G.owner v with
  | one =>
    rw [G.bellmanOp_of_owner_one r lam f h, G.bellmanOp_of_owner_one r lam g h]
    refine Finset.sup'_le (G.succs_nonempty v) _ fun u hu ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (fun w ↦ (r v w : ℝ) + lam * g w) hu)
    have := hfg u
    nlinarith
  | two =>
    rw [G.bellmanOp_of_owner_two r lam f h, G.bellmanOp_of_owner_two r lam g h]
    refine Finset.le_inf' (G.succs_nonempty v) _ fun u hu ↦ ?_
    refine le_trans (Finset.inf'_le (fun w ↦ (r v w : ℝ) + lam * f w) hu) ?_
    have := hfg u
    nlinarith

theorem bellmanOpProfile_contracting [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) (τ : Strategy₂ G) :
    ContractingWith ⟨lam, hlam0⟩ (G.bellmanOpProfile r lam σ τ) := by
  refine ⟨by exact_mod_cast hlam1, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  change dist _ _ ≤ lam * dist f g
  rw [dist_pi_le_iff (mul_nonneg hlam0 dist_nonneg)]
  intro v
  rw [Real.dist_eq]
  unfold bellmanOpProfile
  have hsub :
      ((r v (G.step σ τ v) : ℝ) + lam * f (G.step σ τ v)) -
        ((r v (G.step σ τ v) : ℝ) + lam * g (G.step σ τ v)) =
      lam * (f (G.step σ τ v) - g (G.step σ τ v)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg hlam0]
  have hd : |f (G.step σ τ v) - g (G.step σ τ v)| ≤ dist f g := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist f g (G.step σ τ v)
  exact mul_le_mul_of_nonneg_left hd hlam0

theorem bellmanOpP1_contracting [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) :
    ContractingWith ⟨lam, hlam0⟩ (G.bellmanOpP1 r lam σ) := by
  refine ⟨by exact_mod_cast hlam1, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  change dist _ _ ≤ lam * dist f g
  rw [dist_pi_le_iff (mul_nonneg hlam0 dist_nonneg)]
  intro v
  rw [Real.dist_eq]
  cases h : G.owner v with
  | one =>
    rw [G.bellmanOpP1_of_owner_one r lam σ f h, G.bellmanOpP1_of_owner_one r lam σ g h]
    have hsub :
        ((r v (σ.next v h) : ℝ) + lam * f (σ.next v h)) -
          ((r v (σ.next v h) : ℝ) + lam * g (σ.next v h)) =
        lam * (f (σ.next v h) - g (σ.next v h)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg hlam0]
    have hd : |f (σ.next v h) - g (σ.next v h)| ≤ dist f g := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist f g (σ.next v h)
    exact mul_le_mul_of_nonneg_left hd hlam0
  | two =>
    rw [G.bellmanOpP1_of_owner_two r lam σ f h, G.bellmanOpP1_of_owner_two r lam σ g h]
    refine abs_inf'_sub_inf'_le (G.succs_nonempty v) fun u _ ↦ ?_
    have hsub : ((r v u : ℝ) + lam * f u) - ((r v u : ℝ) + lam * g u) = lam * (f u - g u) := by
      ring
    rw [hsub, abs_mul, abs_of_nonneg hlam0]
    have hd : |f u - g u| ≤ dist f g := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist f g u
    exact mul_le_mul_of_nonneg_left hd hlam0

theorem bellmanOp_contracting [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ContractingWith ⟨lam, hlam0⟩ (G.bellmanOp r lam) := by
  refine ⟨by exact_mod_cast hlam1, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  change dist _ _ ≤ lam * dist f g
  rw [dist_pi_le_iff (mul_nonneg hlam0 dist_nonneg)]
  intro v
  rw [Real.dist_eq]
  cases h : G.owner v with
  | one =>
    rw [G.bellmanOp_of_owner_one r lam f h, G.bellmanOp_of_owner_one r lam g h]
    refine abs_sup'_sub_sup'_le (G.succs_nonempty v) fun u _ ↦ ?_
    have hsub : ((r v u : ℝ) + lam * f u) - ((r v u : ℝ) + lam * g u) = lam * (f u - g u) := by
      ring
    rw [hsub, abs_mul, abs_of_nonneg hlam0]
    have hd : |f u - g u| ≤ dist f g := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist f g u
    exact mul_le_mul_of_nonneg_left hd hlam0
  | two =>
    rw [G.bellmanOp_of_owner_two r lam f h, G.bellmanOp_of_owner_two r lam g h]
    refine abs_inf'_sub_inf'_le (G.succs_nonempty v) fun u _ ↦ ?_
    have hsub : ((r v u : ℝ) + lam * f u) - ((r v u : ℝ) + lam * g u) = lam * (f u - g u) := by
      ring
    rw [hsub, abs_mul, abs_of_nonneg hlam0]
    have hd : |f u - g u| ≤ dist f g := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist f g u
    exact mul_le_mul_of_nonneg_left hd hlam0

/-- Monotone contraction comparison: if `f ≤ T f` and `T` is a monotone contraction, then
`f ≤ fixedPoint T`. -/
theorem le_fixedPoint_of_le_apply [Fintype V] {K : NNReal} {T : (V → ℝ) → (V → ℝ)}
    (hT : ContractingWith K T) (hmono : Monotone T) {f : V → ℝ} (hf : f ≤ T f) :
    f ≤ hT.fixedPoint T := by
  have hiter : ∀ n : ℕ, f ≤ T^[n] f := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hf.trans (hmono ih)
  intro v
  have htend := tendsto_pi_nhds.mp (hT.tendsto_iterate_fixedPoint f) v
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hiter n v)

/-- Monotone contraction comparison: if `T f ≤ f` and `T` is a monotone contraction, then
`fixedPoint T ≤ f`. -/
theorem fixedPoint_le_of_apply_le [Fintype V] {K : NNReal} {T : (V → ℝ) → (V → ℝ)}
    (hT : ContractingWith K T) (hmono : Monotone T) {f : V → ℝ} (hf : T f ≤ f) :
    hT.fixedPoint T ≤ f := by
  have hiter : ∀ n : ℕ, T^[n] f ≤ f := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono ih).trans hf
  intro v
  have htend := tendsto_pi_nhds.mp (hT.tendsto_iterate_fixedPoint f) v
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hiter n v)

theorem discountedPayoff_isFixedPt [Finite V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) (τ : Strategy₂ G) :
    Function.IsFixedPt (G.bellmanOpProfile r lam σ τ) (G.discountedPayoff r lam σ τ) := by
  funext v
  exact (G.discountedPayoff_eq_step r hlam0 hlam1 σ τ v).symm

theorem discountedPayoff_eq_fixedPoint [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) (τ : Strategy₂ G) :
    G.discountedPayoff r lam σ τ =
      (G.bellmanOpProfile_contracting r hlam0 hlam1 σ τ).fixedPoint
        (G.bellmanOpProfile r lam σ τ) :=
  (G.bellmanOpProfile_contracting r hlam0 hlam1 σ τ).fixedPoint_unique
    (G.discountedPayoff_isFixedPt r hlam0 hlam1 σ τ)

/-! ### Value, Determinacy (Theorem 2.1), Optimal Strategies, and Best Responses -/

/-- Minimum payoff guaranteed by player-1 strategy `σ` from vertex `v`. -/
noncomputable def minPayoffFor₁ (r : V → V → ℤ) (lam : ℝ) (σ : Strategy₁ G) (v : V) : ℝ :=
  sInf (Set.range fun τ : Strategy₂ G ↦ G.discountedPayoff r lam σ τ v)

/-- Maximum payoff player 1 can achieve against player-2 strategy `τ` from vertex `v`. -/
noncomputable def maxPayoffFor₂ (r : V → V → ℤ) (lam : ℝ) (τ : Strategy₂ G) (v : V) : ℝ :=
  sSup (Set.range fun σ : Strategy₁ G ↦ G.discountedPayoff r lam σ τ v)

/-- Lower (max-min) value `max_{σ ∈ Σ^P} min_{τ ∈ Γ^P} Disc_λ(G_v^{σ, τ})`. -/
noncomputable def maxMinValue (r : V → V → ℤ) (lam : ℝ) (v : V) : ℝ :=
  sSup (Set.range fun σ : Strategy₁ G ↦ G.minPayoffFor₁ r lam σ v)

/-- Upper (min-max) value `min_{τ ∈ Γ^P} max_{σ ∈ Σ^P} Disc_λ(G_v^{σ, τ})`. -/
noncomputable def minMaxValue (r : V → V → ℤ) (lam : ℝ) (v : V) : ℝ :=
  sInf (Set.range fun τ : Strategy₂ G ↦ G.maxPayoffFor₂ r lam τ v)

/-- Game value function `val_λ(v)`, defined as the max-min value (equal to the unique Bellman
fixed point by `determinacy_of_tbgs`). -/
noncomputable def gameValue (r : V → V → ℤ) (lam : ℝ) (v : V) : ℝ :=
  G.maxMinValue r lam v

/-- A positional strategy `σ` for player 1 is optimal if it attains `val_λ(v)` for all `v`. -/
def IsOptimal₁ (r : V → V → ℤ) (lam : ℝ) (σ : Strategy₁ G) : Prop :=
  ∀ v : V, G.minPayoffFor₁ r lam σ v = G.gameValue r lam v

/-- Characterization of player-1 strategy optimality. -/
theorem isOptimal₁_iff (r : V → V → ℤ) (lam : ℝ) (σ : Strategy₁ G) :
    G.IsOptimal₁ r lam σ ↔ ∀ v : V, G.minPayoffFor₁ r lam σ v = G.gameValue r lam v :=
  Iff.rfl

/-- A positional strategy `τ` for player 2 is optimal if it limits player 1 to `val_λ(v)` for
all `v`. -/
def IsOptimal₂ (r : V → V → ℤ) (lam : ℝ) (τ : Strategy₂ G) : Prop :=
  ∀ v : V, G.maxPayoffFor₂ r lam τ v = G.gameValue r lam v

/-- Characterization of player-2 strategy optimality. -/
theorem isOptimal₂_iff (r : V → V → ℤ) (lam : ℝ) (τ : Strategy₂ G) :
    G.IsOptimal₂ r lam τ ↔ ∀ v : V, G.maxPayoffFor₂ r lam τ v = G.gameValue r lam v :=
  Iff.rfl

/-- A positional strategy `τ` for player 2 is a best response to `σ` if it minimizes
`Disc_λ(G_v^{σ, τ})` simultaneously at every vertex `v`. -/
def IsBestResponse₂ (r : V → V → ℤ) (lam : ℝ) (σ : Strategy₁ G) (τ : Strategy₂ G) : Prop :=
  ∀ (τ' : Strategy₂ G) (v : V),
    G.discountedPayoff r lam σ τ v ≤ G.discountedPayoff r lam σ τ' v

/-- Characterization of player-2 best responses. -/
theorem isBestResponse₂_iff (r : V → V → ℤ) (lam : ℝ) (σ : Strategy₁ G) (τ : Strategy₂ G) :
    G.IsBestResponse₂ r lam σ τ ↔
      ∀ (τ' : Strategy₂ G) (v : V),
        G.discountedPayoff r lam σ τ v ≤ G.discountedPayoff r lam σ τ' v :=
  Iff.rfl

theorem minPayoffFor₁_le [Finite V] (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    G.minPayoffFor₁ r lam σ v ≤ G.discountedPayoff r lam σ τ v :=
  csInf_le (Set.finite_range _).bddBelow ⟨τ, rfl⟩

theorem le_minPayoffFor₁ (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (v : V) {x : ℝ}
    (hx : ∀ τ : Strategy₂ G, x ≤ G.discountedPayoff r lam σ τ v) :
    x ≤ G.minPayoffFor₁ r lam σ v := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨τ, rfl⟩
  exact hx τ

/-- Every player-1 strategy's worst-case payoff is at most the game value. -/
theorem minPayoffFor₁_le_gameValue [Finite V] (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (v : V) :
    G.minPayoffFor₁ r lam σ v ≤ G.gameValue r lam v :=
  le_csSup (Set.finite_range _).bddAbove ⟨σ, rfl⟩

theorem le_maxPayoffFor₂ [Finite V] (r : V → V → ℤ) (lam : ℝ)
    (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    G.discountedPayoff r lam σ τ v ≤ G.maxPayoffFor₂ r lam τ v :=
  le_csSup (Set.finite_range _).bddAbove ⟨σ, rfl⟩

theorem maxPayoffFor₂_le (r : V → V → ℤ) (lam : ℝ)
    (τ : Strategy₂ G) (v : V) {x : ℝ}
    (hx : ∀ σ : Strategy₁ G, G.discountedPayoff r lam σ τ v ≤ x) :
    G.maxPayoffFor₂ r lam τ v ≤ x := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨σ, rfl⟩
  exact hx σ

theorem bellmanOp_fixedPoint_characterization [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ (σs : Strategy₁ G) (τs : Strategy₂ G),
      let vstar := (G.bellmanOp_contracting r hlam0 hlam1).fixedPoint (G.bellmanOp r lam)
      (∀ τ : Strategy₂ G, vstar ≤ G.discountedPayoff r lam σs τ) ∧
      (∀ σ : Strategy₁ G, G.discountedPayoff r lam σ τs ≤ vstar) := by
  set hC := G.bellmanOp_contracting r hlam0 hlam1
  set vstar := hC.fixedPoint (G.bellmanOp r lam)
  have hfix : G.bellmanOp r lam vstar = vstar := hC.fixedPoint_isFixedPt
  have hex₁ : ∀ v : V, ∃ u ∈ G.succs v,
      (G.succs v).sup' (G.succs_nonempty v) (fun w ↦ (r v w : ℝ) + lam * vstar w) =
        (r v u : ℝ) + lam * vstar u := by
    intro v
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (G.succs v)
      (fun w ↦ (r v w : ℝ) + lam * vstar w) (G.succs_nonempty v)
    refine ⟨u, hu, le_antisymm (Finset.sup'_le _ _ hmax)
      (Finset.le_sup' (fun w ↦ (r v w : ℝ) + lam * vstar w) hu)⟩
  have hex₂ : ∀ v : V, ∃ u ∈ G.succs v,
      (G.succs v).inf' (G.succs_nonempty v) (fun w ↦ (r v w : ℝ) + lam * vstar w) =
        (r v u : ℝ) + lam * vstar u := by
    intro v
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (G.succs v)
      (fun w ↦ (r v w : ℝ) + lam * vstar w) (G.succs_nonempty v)
    refine ⟨u, hu, le_antisymm
      (Finset.inf'_le (fun w ↦ (r v w : ℝ) + lam * vstar w) hu) (Finset.le_inf' _ _ hmin)⟩
  let σs : Strategy₁ G :=
    { next := fun v _ ↦ (hex₁ v).choose
      mem_edge := fun v _ ↦ G.mem_succs.mp (hex₁ v).choose_spec.1 }
  let τs : Strategy₂ G :=
    { next := fun v _ ↦ (hex₂ v).choose
      mem_edge := fun v _ ↦ G.mem_succs.mp (hex₂ v).choose_spec.1 }
  refine ⟨σs, τs, ?_, ?_⟩
  · intro τ
    rw [G.discountedPayoff_eq_fixedPoint r hlam0 hlam1 σs τ]
    refine le_fixedPoint_of_le_apply (G.bellmanOpProfile_contracting r hlam0 hlam1 σs τ)
      (G.bellmanOpProfile_monotone r hlam0 σs τ) ?_
    intro v
    have hv := congrFun hfix v
    rw [← hv]
    unfold bellmanOpProfile
    cases h : G.owner v with
    | one =>
      rw [G.bellmanOp_of_owner_one r lam vstar h, G.step_of_owner_one σs τ h]
      exact (hex₁ v).choose_spec.2.le
    | two =>
      rw [G.bellmanOp_of_owner_two r lam vstar h, G.step_of_owner_two σs τ h]
      exact Finset.inf'_le (fun w ↦ (r v w : ℝ) + lam * vstar w)
        (G.mem_succs.mpr (τ.mem_edge v h))
  · intro σ
    rw [G.discountedPayoff_eq_fixedPoint r hlam0 hlam1 σ τs]
    refine fixedPoint_le_of_apply_le (G.bellmanOpProfile_contracting r hlam0 hlam1 σ τs)
      (G.bellmanOpProfile_monotone r hlam0 σ τs) ?_
    intro v
    have hv := congrFun hfix v
    rw [← hv]
    unfold bellmanOpProfile
    cases h : G.owner v with
    | one =>
      rw [G.bellmanOp_of_owner_one r lam vstar h, G.step_of_owner_one σ τs h]
      exact Finset.le_sup' (fun w ↦ (r v w : ℝ) + lam * vstar w)
        (G.mem_succs.mpr (σ.mem_edge v h))
    | two =>
      rw [G.bellmanOp_of_owner_two r lam vstar h, G.step_of_owner_two σ τs h]
      exact (hex₂ v).choose_spec.2.symm.le

/-- The game value equals the unique fixed point of the Bellman operator `bellmanOp`. -/
theorem gameValue_eq_bellmanOp_fixedPoint [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    G.gameValue r lam =
      (G.bellmanOp_contracting r hlam0 hlam1).fixedPoint (G.bellmanOp r lam) := by
  obtain ⟨σs, τs, hσs, hτs⟩ := G.bellmanOp_fixedPoint_characterization r hlam0 hlam1
  funext v
  unfold gameValue maxMinValue
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨σ, rfl⟩
    exact (G.minPayoffFor₁_le r lam σ τs v).trans (hτs σ v)
  · refine le_trans ?_ (le_csSup (Set.finite_range _).bddAbove ⟨σs, rfl⟩)
    exact G.le_minPayoffFor₁ r lam σs v (fun τ ↦ hσs τ v)

theorem gameValue_isFixedPt [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Function.IsFixedPt (G.bellmanOp r lam) (G.gameValue r lam) := by
  rw [G.gameValue_eq_bellmanOp_fixedPoint r hlam0 hlam1]
  exact (G.bellmanOp_contracting r hlam0 hlam1).fixedPoint_isFixedPt

/-- Theorem 2.1 (, Condon 1992):
for all turn-based games `G`, vertices `v`, reward functions `r`, and discount factors
`λ ∈ [0, 1)`, `max_σ min_τ Disc_λ(G_v^{σ,τ}) = min_τ max_σ Disc_λ(G_v^{σ,τ})`. -/
theorem determinacy_of_tbgs [Finite V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (v : V) :
    G.maxMinValue r lam v = G.minMaxValue r lam v := by
  let _ := Fintype.ofFinite V
  obtain ⟨σs, τs, hσs, hτs⟩ := G.bellmanOp_fixedPoint_characterization r hlam0 hlam1
  set vstar := (G.bellmanOp_contracting r hlam0 hlam1).fixedPoint (G.bellmanOp r lam)
  have h1 : G.maxMinValue r lam v = vstar v :=
    congrFun (G.gameValue_eq_bellmanOp_fixedPoint r hlam0 hlam1) v
  have h2 : G.minMaxValue r lam v = vstar v := by
    unfold minMaxValue
    apply le_antisymm
    · refine le_trans (csInf_le (Set.finite_range _).bddBelow ⟨τs, rfl⟩) ?_
      exact G.maxPayoffFor₂_le r lam τs v (fun σ ↦ hτs σ v)
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨τ, rfl⟩
      exact (hσs τ v).trans (G.le_maxPayoffFor₂ r lam σs τ v)
  rw [h1, h2]

/-- Existence of a globally optimal positional strategy for player 1. -/
theorem exists_optimal_strategy₁ [Finite V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ σ : Strategy₁ G, G.IsOptimal₁ r lam σ := by
  let _ := Fintype.ofFinite V
  obtain ⟨σs, τs, hσs, hτs⟩ := G.bellmanOp_fixedPoint_characterization r hlam0 hlam1
  refine ⟨σs, fun v ↦ ?_⟩
  rw [congrFun (G.gameValue_eq_bellmanOp_fixedPoint r hlam0 hlam1) v]
  exact le_antisymm ((G.minPayoffFor₁_le r lam σs τs v).trans (hτs σs v))
    (G.le_minPayoffFor₁ r lam σs v fun τ ↦ hσs τ v)

/-- Existence of a globally optimal positional strategy for player 2. -/
theorem exists_optimal_strategy₂ [Finite V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ τ : Strategy₂ G, G.IsOptimal₂ r lam τ := by
  let _ := Fintype.ofFinite V
  obtain ⟨σs, τs, hσs, hτs⟩ := G.bellmanOp_fixedPoint_characterization r hlam0 hlam1
  refine ⟨τs, fun v ↦ ?_⟩
  rw [congrFun (G.gameValue_eq_bellmanOp_fixedPoint r hlam0 hlam1) v]
  exact le_antisymm (G.maxPayoffFor₂_le r lam τs v fun σ ↦ hτs σ v)
    ((hσs τs v).trans (G.le_maxPayoffFor₂ r lam σs τs v))

/-- Existence of a simultaneous player-2 best response to any player-1 strategy `σ`, with payoff
equal to the unique fixed point of `bellmanOpP1 G r lam σ`. -/
theorem exists_bestResponse₂ [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) :
    ∃ τ : Strategy₂ G, G.IsBestResponse₂ r lam σ τ ∧
      G.discountedPayoff r lam σ τ =
        (G.bellmanOpP1_contracting r hlam0 hlam1 σ).fixedPoint (G.bellmanOpP1 r lam σ) := by
  set hC := G.bellmanOpP1_contracting r hlam0 hlam1 σ
  set w := hC.fixedPoint (G.bellmanOpP1 r lam σ)
  have hfix : G.bellmanOpP1 r lam σ w = w := hC.fixedPoint_isFixedPt
  have hex₂ : ∀ v : V, ∃ u ∈ G.succs v,
      (G.succs v).inf' (G.succs_nonempty v) (fun x ↦ (r v x : ℝ) + lam * w x) =
        (r v u : ℝ) + lam * w u := by
    intro v
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (G.succs v)
      (fun x ↦ (r v x : ℝ) + lam * w x) (G.succs_nonempty v)
    refine ⟨u, hu, le_antisymm
      (Finset.inf'_le (fun x ↦ (r v x : ℝ) + lam * w x) hu) (Finset.le_inf' _ _ hmin)⟩
  let τ : Strategy₂ G :=
    { next := fun v _ ↦ (hex₂ v).choose
      mem_edge := fun v _ ↦ G.mem_succs.mp (hex₂ v).choose_spec.1 }
  have hpay : G.discountedPayoff r lam σ τ = w := by
    rw [G.discountedPayoff_eq_fixedPoint r hlam0 hlam1 σ τ]
    refine ((G.bellmanOpProfile_contracting r hlam0 hlam1 σ τ).fixedPoint_unique ?_).symm
    funext v
    have hv := congrFun hfix v
    rw [← hv]
    unfold bellmanOpProfile
    cases h : G.owner v with
    | one =>
      rw [G.bellmanOpP1_of_owner_one r lam σ w h, G.step_of_owner_one σ τ h]
    | two =>
      rw [G.bellmanOpP1_of_owner_two r lam σ w h, G.step_of_owner_two σ τ h]
      exact (hex₂ v).choose_spec.2.symm
  refine ⟨τ, ?_, hpay⟩
  intro τ' v
  rw [hpay]
  have hle : w ≤ G.discountedPayoff r lam σ τ' := by
    rw [G.discountedPayoff_eq_fixedPoint r hlam0 hlam1 σ τ']
    refine le_fixedPoint_of_le_apply (G.bellmanOpProfile_contracting r hlam0 hlam1 σ τ')
      (G.bellmanOpProfile_monotone r hlam0 σ τ') ?_
    intro u
    have hu := congrFun hfix u
    rw [← hu]
    unfold bellmanOpProfile
    cases h : G.owner u with
    | one =>
      rw [G.bellmanOpP1_of_owner_one r lam σ w h, G.step_of_owner_one σ τ' h]
    | two =>
      rw [G.bellmanOpP1_of_owner_two r lam σ w h, G.step_of_owner_two σ τ' h]
      exact Finset.inf'_le (fun x ↦ (r u x : ℝ) + lam * w x)
        (G.mem_succs.mpr (τ'.mem_edge u h))
  exact hle v

theorem discountedPayoff_of_isBestResponse₂ [Fintype V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {σ : Strategy₁ G} {τ : Strategy₂ G}
    (hτ : G.IsBestResponse₂ r lam σ τ) :
    G.discountedPayoff r lam σ τ =
      (G.bellmanOpP1_contracting r hlam0 hlam1 σ).fixedPoint (G.bellmanOpP1 r lam σ) := by
  obtain ⟨τ₀, hτ₀, hpay₀⟩ := G.exists_bestResponse₂ r hlam0 hlam1 σ
  funext v
  rw [← hpay₀]
  exact le_antisymm (hτ τ₀ v) (hτ₀ τ v)

theorem minPayoffFor₁_eq_of_isBestResponse₂ (r : V → V → ℤ)
    {σ : Strategy₁ G} {τ : Strategy₂ G} (lam : ℝ)
    (hτ : G.IsBestResponse₂ r lam σ τ) (v : V) :
    G.minPayoffFor₁ r lam σ v = G.discountedPayoff r lam σ τ v := by
  apply le_antisymm
  · exact csInf_le ⟨G.discountedPayoff r lam σ τ v, by rintro _ ⟨τ', rfl⟩; exact hτ τ' v⟩ ⟨τ, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨τ', rfl⟩
    exact hτ τ' v

/-! ### Lasso Decomposition and Polynomial Representation (Section 5.1) -/

/-- Every infinite play `G_v^{σ, τ}` on a finite turn-based game is lasso-shaped with simple path
length `p` and cycle length `c ≥ 1` satisfying `p + c ≤ |V|`. -/
theorem exists_lasso_decomposition [Fintype V] (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    ∃ p c : ℕ, 0 < c ∧ p + c ≤ Fintype.card V ∧
      G.play σ τ v (p + c) = G.play σ τ v p := by
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) ↦ G.play σ τ v k.1) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · refine ⟨i.1, j.1 - i.1, by omega, by omega, ?_⟩
    rw [Nat.add_sub_of_le hlt'.le]
    exact heq.symm
  · refine ⟨j.1, i.1 - j.1, by omega, by omega, ?_⟩
    rw [Nat.add_sub_of_le hgt'.le]
    exact heq

/-- Numerator polynomial `P(x) = (1 - x^c) ∑_{i < p} r_i x^i + ∑_{j < c} r_{p+j} x^{p+j}`
for a lasso-shaped play with path length `p` and cycle length `c`. -/
noncomputable def lassoNumPoly (r : V → V → ℤ) (σ : Strategy₁ G) (τ : Strategy₂ G)
    (v : V) (p c : ℕ) : ℤ[X] :=
  (1 - Polynomial.X ^ c) *
      (∑ i ∈ Finset.range p, Polynomial.C (r (G.play σ τ v i) (G.play σ τ v (i + 1))) *
        Polynomial.X ^ i) +
    ∑ j ∈ Finset.range c, Polynomial.C (r (G.play σ τ v (p + j)) (G.play σ τ v (p + j + 1))) *
      Polynomial.X ^ (p + j)

/-- Denominator polynomial `Q(x) = 1 - x^c` for a lasso-shaped play of cycle length `c`. -/
noncomputable def lassoDenPoly (c : ℕ) : ℤ[X] :=
  1 - Polynomial.X ^ c

/-- Evaluation of the lasso denominator polynomial `1 - X^c`. -/
theorem lassoDenPoly_eval (c : ℕ) (x : ℝ) :
    ((lassoDenPoly c).map (Int.castRingHom ℝ)).eval x = 1 - x ^ c := by
  simp [lassoDenPoly]

/-- Degree bound for the lasso denominator polynomial `1 - X^c`. -/
theorem lassoDenPoly_natDegree_le (c : ℕ) : (lassoDenPoly c).natDegree ≤ c := by
  unfold lassoDenPoly
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact Polynomial.natDegree_X_pow_le c

/-- Multiplying a `W`-bounded integer polynomial by `1 - X^c` yields a `2W`-bounded polynomial. -/
theorem isCoeffBounded_mul_lassoDenPoly {P : ℤ[X]} {W : ℕ}
    (hP : IsCoeffBounded P W) (c : ℕ) :
    IsCoeffBounded (P * lassoDenPoly c) (2 * W) := by
  rw [isCoeffBounded_iff] at hP ⊢
  intro d
  unfold lassoDenPoly
  rw [mul_sub, mul_one, Polynomial.coeff_sub, mul_comm P (Polynomial.X ^ c),
    Polynomial.coeff_X_pow_mul']
  have h1 := hP d
  have h2 : |(if c ≤ d then P.coeff (d - c) else 0)| ≤ (W : ℤ) := by
    split_ifs
    · exact hP (d - c)
    · simp
  have htri := abs_sub (P.coeff d) (if c ≤ d then P.coeff (d - c) else 0)
  push_cast
  linarith

theorem lassoDenPoly_eval_pos {c : ℕ} (hc : 0 < c) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    0 < ((lassoDenPoly c).map (Int.castRingHom ℝ)).eval lam := by
  have hpow : lam ^ c < 1 := pow_lt_one₀ hlam0 hlam1 hc.ne'
  rw [lassoDenPoly_eval]
  linarith

private lemma coeff_sum_C_mul_X_pow (a : ℕ → ℤ) (m d : ℕ) :
    (∑ i ∈ Finset.range m, Polynomial.C (a i) * Polynomial.X ^ i).coeff d =
      if d < m then a d else 0 := by
  change (Polynomial.lcoeff ℤ d) (∑ i ∈ Finset.range m, Polynomial.C (a i) * Polynomial.X ^ i) = _
  rw [map_sum]
  by_cases hdm : d < m
  · rw [ite_eq_left hdm, Finset.sum_eq_single d]
    · simp
    · intro i _ hid
      change (Polynomial.C (a i) * Polynomial.X ^ i).coeff d = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hid), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hdm) hnot
  · rw [ite_eq_right hdm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hid : d ≠ i := by
      have := Finset.mem_range.mp hi
      omega
    change (Polynomial.C (a i) * Polynomial.X ^ i).coeff d = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hid, mul_zero]

private lemma coeff_sum_C_mul_X_pow_shift (a : ℕ → ℤ) (p c d : ℕ) :
    (∑ j ∈ Finset.range c, Polynomial.C (a (p + j)) * Polynomial.X ^ (p + j)).coeff d =
      if p ≤ d ∧ d < p + c then a d else 0 := by
  change (Polynomial.lcoeff ℤ d)
      (∑ j ∈ Finset.range c, Polynomial.C (a (p + j)) * Polynomial.X ^ (p + j)) = _
  rw [map_sum]
  by_cases hd : p ≤ d ∧ d < p + c
  · rw [ite_eq_left hd, Finset.sum_eq_single (d - p)]
    · have hadd : p + (d - p) = d := by omega
      simp [hadd]
    · intro j _ hjd
      have hne : d ≠ p + j := by omega
      change (Polynomial.C (a (p + j)) * Polynomial.X ^ (p + j)).coeff d = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjc := Finset.mem_range.mp hj
    have hne : d ≠ p + j := by omega
    change (Polynomial.C (a (p + j)) * Polynomial.X ^ (p + j)).coeff d = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero]

theorem lassoNumPoly_natDegree_le (r : V → V → ℤ) (σ : Strategy₁ G) (τ : Strategy₂ G)
    (v : V) (p : ℕ) {c : ℕ} (hc : 0 < c) :
    (G.lassoNumPoly r σ τ v p c).natDegree ≤ p + c - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  let a : ℕ → ℤ := fun t ↦ r (G.play σ τ v t) (G.play σ τ v (t + 1))
  unfold lassoNumPoly
  rw [sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow_mul']
  change (∑ i ∈ Finset.range p, Polynomial.C (a i) * Polynomial.X ^ i).coeff d -
      (if c ≤ d then (∑ i ∈ Finset.range p, Polynomial.C (a i) * Polynomial.X ^ i).coeff (d - c)
        else 0) +
      (∑ j ∈ Finset.range c, Polynomial.C (a (p + j)) * Polynomial.X ^ (p + j)).coeff d = 0
  rw [coeff_sum_C_mul_X_pow a p d, coeff_sum_C_mul_X_pow a p (d - c),
    coeff_sum_C_mul_X_pow_shift a p c d]
  have h1 : ¬d < p := by omega
  have h2 : ¬(p ≤ d ∧ d < p + c) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with hcd hsub
  · omega
  · simp
  · simp

theorem lassoNumPoly_isCoeffBounded [Fintype V] (r : V → V → ℤ) (σ : Strategy₁ G) (τ : Strategy₂ G)
    (v : V) (p c : ℕ) :
    IsCoeffBounded (G.lassoNumPoly r σ τ v p c) (2 * G.maxAbsReward r) := by
  rw [isCoeffBounded_iff]
  intro d
  let a : ℕ → ℤ := fun t ↦ r (G.play σ τ v t) (G.play σ τ v (t + 1))
  unfold lassoNumPoly
  rw [sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow_mul']
  change |(∑ i ∈ Finset.range p, Polynomial.C (a i) * Polynomial.X ^ i).coeff d -
      (if c ≤ d then (∑ i ∈ Finset.range p, Polynomial.C (a i) * Polynomial.X ^ i).coeff (d - c)
        else 0) +
      (∑ j ∈ Finset.range c, Polynomial.C (a (p + j)) * Polynomial.X ^ (p + j)).coeff d| ≤
    ((2 * G.maxAbsReward r : ℕ) : ℤ)
  rw [coeff_sum_C_mul_X_pow a p d, coeff_sum_C_mul_X_pow a p (d - c),
    coeff_sum_C_mul_X_pow_shift a p c d]
  have hW : ∀ t : ℕ, |a t| ≤ (G.maxAbsReward r : ℤ) :=
    fun t ↦ G.abs_reward_le_maxAbsReward r (G.play_edge σ τ v t)
  have h13 :
      |(if d < p then a d else 0) + (if p ≤ d ∧ d < p + c then a d else 0)| ≤
        (G.maxAbsReward r : ℤ) := by
    by_cases hdp : d < p
    · have hnot : ¬(p ≤ d ∧ d < p + c) := by omega
      rw [ite_eq_left hdp, ite_eq_right hnot, add_zero]
      exact hW d
    · rw [ite_eq_right hdp, zero_add]
      split_ifs
      · exact hW d
      · simp
  have h2 :
      |if c ≤ d then if d - c < p then a (d - c) else 0 else 0| ≤ (G.maxAbsReward r : ℤ) := by
    split_ifs
    · exact hW (d - c)
    · simp
    · simp
  have hrearr :
      (if d < p then a d else 0) -
          (if c ≤ d then if d - c < p then a (d - c) else 0 else 0) +
          (if p ≤ d ∧ d < p + c then a d else 0) =
        ((if d < p then a d else 0) + (if p ≤ d ∧ d < p + c then a d else 0)) -
          (if c ≤ d then if d - c < p then a (d - c) else 0 else 0) := by ring
  rw [hrearr]
  have htri := abs_sub
    ((if d < p then a d else 0) + (if p ≤ d ∧ d < p + c then a d else 0))
    (if c ≤ d then if d - c < p then a (d - c) else 0 else 0)
  push_cast
  linarith

theorem discountedPayoff_eq_div_lassoPoly [Finite V] (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V)
    {p c : ℕ} (hc : 0 < c) (hcyc : G.play σ τ v (p + c) = G.play σ τ v p) :
    G.discountedPayoff r lam σ τ v =
      ((G.lassoNumPoly r σ τ v p c).map (Int.castRingHom ℝ)).eval lam /
        ((lassoDenPoly c).map (Int.castRingHom ℝ)).eval lam := by
  have hden_pos := lassoDenPoly_eval_pos hc hlam0 hlam1
  rw [eq_div_iff hden_pos.ne']
  have htail_p := G.discountedPayoff_eq_sum_add_tail r hlam0 hlam1 σ τ v p
  have htail_c := G.discountedPayoff_eq_sum_add_tail r hlam0 hlam1 σ τ (G.play σ τ v p) c
  rw [← G.play_add σ τ v p c, hcyc] at htail_c
  have hcyc_eq :
      (1 - lam ^ c) * G.discountedPayoff r lam σ τ (G.play σ τ v p) =
        ∑ j ∈ Finset.range c,
          lam ^ j * (r (G.play σ τ v (p + j)) (G.play σ τ v (p + j + 1)) : ℝ) := by
    have hsum_eq :
        ∑ j ∈ Finset.range c,
            lam ^ j * (r (G.play σ τ (G.play σ τ v p) j)
              (G.play σ τ (G.play σ τ v p) (j + 1)) : ℝ) =
          ∑ j ∈ Finset.range c,
            lam ^ j * (r (G.play σ τ v (p + j)) (G.play σ τ v (p + j + 1)) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← G.play_add σ τ v p j, ← G.play_add σ τ v p (j + 1), add_assoc]
    linarith
  have heval_den : ((lassoDenPoly c).map (Int.castRingHom ℝ)).eval lam = 1 - lam ^ c := by
    simp [lassoDenPoly]
  have heval_num :
      ((G.lassoNumPoly r σ τ v p c).map (Int.castRingHom ℝ)).eval lam =
        (1 - lam ^ c) * (∑ i ∈ Finset.range p,
            lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ)) +
          lam ^ p * ∑ j ∈ Finset.range c,
            lam ^ j * (r (G.play σ τ v (p + j)) (G.play σ τ v (p + j + 1)) : ℝ) := by
    unfold lassoNumPoly
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_sum,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hsum1 :
        (∑ i ∈ Finset.range p,
            Polynomial.map (Int.castRingHom ℝ)
              (Polynomial.C (r (G.play σ τ v i) (G.play σ τ v (i + 1))) *
                Polynomial.X ^ i)).eval lam =
          ∑ i ∈ Finset.range p, lam ^ i * (r (G.play σ τ v i) (G.play σ τ v (i + 1)) : ℝ) := by
      change (Polynomial.evalRingHom lam) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    have hsum2 :
        (∑ j ∈ Finset.range c,
            Polynomial.map (Int.castRingHom ℝ)
              (Polynomial.C (r (G.play σ τ v (p + j)) (G.play σ τ v (p + j + 1))) *
                Polynomial.X ^ (p + j))).eval lam =
          lam ^ p * ∑ j ∈ Finset.range c,
            lam ^ j * (r (G.play σ τ v (p + j)) (G.play σ τ v (p + j + 1)) : ℝ) := by
      change (Polynomial.evalRingHom lam) _ = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (Polynomial.map (Int.castRingHom ℝ)
          (Polynomial.C (r (G.play σ τ v (p + j)) (G.play σ τ v (p + j + 1))) *
            Polynomial.X ^ (p + j))).eval lam = _
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Int.coe_castRingHom, pow_add]
      ring
    rw [hsum1, hsum2]
  rw [heval_den, heval_num, mul_comm (G.discountedPayoff r lam σ τ v), htail_p, mul_add]
  congr 1
  calc
    (1 - lam ^ c) * (lam ^ p * G.discountedPayoff r lam σ τ (G.play σ τ v p))
      = lam ^ p * ((1 - lam ^ c) * G.discountedPayoff r lam σ τ (G.play σ τ v p)) := by ring
    _ = lam ^ p * ∑ j ∈ Finset.range c,
          lam ^ j * (r (G.play σ τ v (p + j)) (G.play σ τ v (p + j + 1)) : ℝ) := by
        rw [hcyc_eq]

/-- Rational polynomial representation of a strategy profile's discounted payoff (Section 5.1):
there exist integer polynomials `P` and `Q = 1 - X^c` (`0 < c ≤ n`) with `deg P ≤ n`,
`IsCoeffBounded P (3 * W)`, and `Disc_λ(G_v^{σ, τ}) = P(λ) / Q(λ)` for all `λ ∈ [0, 1)`. -/
theorem exists_lasso_poly_representation [Fintype V] (r : V → V → ℤ)
    (σ : Strategy₁ G) (τ : Strategy₂ G) (v : V) :
    ∃ (P : ℤ[X]) (c : ℕ), 0 < c ∧ c ≤ Fintype.card V ∧
      P.natDegree ≤ Fintype.card V ∧ IsCoeffBounded P (3 * G.maxAbsReward r) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
        G.discountedPayoff r lam σ τ v =
          (P.map (Int.castRingHom ℝ)).eval lam /
            ((lassoDenPoly c).map (Int.castRingHom ℝ)).eval lam := by
  obtain ⟨p, c, hc, hpc, hcyc⟩ := G.exists_lasso_decomposition σ τ v
  refine ⟨G.lassoNumPoly r σ τ v p c, c, hc, by omega,
    (G.lassoNumPoly_natDegree_le r σ τ v p hc).trans (by omega),
    isCoeffBounded_mono (G.lassoNumPoly_isCoeffBounded r σ τ v p c) (by omega),
    fun lam h0 h1 ↦ G.discountedPayoff_eq_div_lassoPoly r h0 h1 σ τ v hc hcyc⟩

/-- One-step Bellman numerator polynomial `P̃(x) = r(v, u) (1 - x^c) + x P(x)` representing
`r(v, u) + λ Disc_λ(G_u^{σ, τ}) = P̃(λ) / (1 - λ^c)`. -/
noncomputable def bellmanStepNumPoly (r : V → V → ℤ) (v u : V)
    (σ : Strategy₁ G) (τ : Strategy₂ G) (p c : ℕ) : ℤ[X] :=
  Polynomial.C (r v u) * lassoDenPoly c + Polynomial.X * G.lassoNumPoly r σ τ u p c

/-- Rational polynomial representation of a one-step Bellman lookahead
`r(v, u) + λ Disc_λ(G_u^{σ, τ})`: degree at most `n`, coefficients bounded by `3W`, and
denominator `1 - X^c`. -/
theorem exists_bellman_step_poly_representation [Fintype V] (r : V → V → ℤ)
    {v u : V} (hvu : G.edge v u) (σ : Strategy₁ G) (τ : Strategy₂ G) :
    ∃ (P : ℤ[X]) (c : ℕ), 0 < c ∧ c ≤ Fintype.card V ∧
      P.natDegree ≤ Fintype.card V ∧ IsCoeffBounded P (3 * G.maxAbsReward r) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
        (r v u : ℝ) + lam * G.discountedPayoff r lam σ τ u =
          (P.map (Int.castRingHom ℝ)).eval lam /
            ((lassoDenPoly c).map (Int.castRingHom ℝ)).eval lam := by
  obtain ⟨p, c, hc, hpc, hcyc⟩ := G.exists_lasso_decomposition σ τ u
  refine ⟨G.bellmanStepNumPoly r v u σ τ p c, c, hc, by omega, ?_, ?_, ?_⟩
  · unfold bellmanStepNumPoly lassoDenPoly
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans
        ((Polynomial.natDegree_sub_le _ _).trans (by simp; omega))
    · have h1 : (Polynomial.X * G.lassoNumPoly r σ τ u p c).natDegree ≤
          1 + (G.lassoNumPoly r σ τ u p c).natDegree :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h2 := G.lassoNumPoly_natDegree_le r σ τ u p hc
      omega
  · rw [isCoeffBounded_iff]
    intro d
    unfold bellmanStepNumPoly lassoDenPoly
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]
    have hWvu := G.abs_reward_le_maxAbsReward r hvu
    have h2W := G.lassoNumPoly_isCoeffBounded r σ τ u p c
    have hX : |(Polynomial.X * G.lassoNumPoly r σ τ u p c).coeff d| ≤
        (2 * G.maxAbsReward r : ℤ) := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Polynomial.coeff_X_mul]
        exact (isCoeffBounded_iff _ _).mp h2W d
    have hden : |r v u * ((if d = 0 then (1 : ℤ) else 0) - if d = c then 1 else 0)| ≤
        (G.maxAbsReward r : ℤ) := by
      have h10 : |(if d = 0 then (1 : ℤ) else 0) - if d = c then 1 else 0| ≤ 1 := by
        split_ifs <;> norm_num
      rw [abs_mul]
      have hnn : (0 : ℤ) ≤ |r v u| := abs_nonneg _
      have hle : |r v u| * |(if d = 0 then (1 : ℤ) else 0) - if d = c then 1 else 0| ≤
          |r v u| * 1 := mul_le_mul_of_nonneg_left h10 hnn
      linarith
    have htri := abs_add_le
      (r v u * ((if d = 0 then (1 : ℤ) else 0) - if d = c then 1 else 0))
      ((Polynomial.X * G.lassoNumPoly r σ τ u p c).coeff d)
    push_cast
    linarith
  · intro lam hlam0 hlam1
    have hden_pos := lassoDenPoly_eval_pos hc hlam0 hlam1
    rw [G.discountedPayoff_eq_div_lassoPoly r hlam0 hlam1 σ τ u hc hcyc]
    unfold bellmanStepNumPoly
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Int.coe_castRingHom]
    field_simp

end TurnBasedGame

end Papers.arxiv_2405_02479

end
