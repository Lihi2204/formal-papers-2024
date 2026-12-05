module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagato Sanyal, "Randomized query
   composition and product distributions", arXiv:2401.15352, https://arxiv.org/abs/2401.15352.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15352.Defs
public import Papers.arxiv_2401_15352.ProductComplexity
public import Papers.arxiv_2401_15352.Sabotage
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Probability.Minimax.Value
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Query Composition via Sabotage Complexity (Corollary `cor:toth1`)

This module proves the Ben-David–Kothari sabotage composition theorem under standard Lean axioms,
and derives the sharp repaired forms of Corollary `cor:toth1` of `arXiv:2401.15352`
(`main.tex:117-120`):

* Minimax hard pair distribution for `RS_E(g)` (`exists_hard_sabotagePair_dist`).
* Ben-David–Kothari composition lower bounds:
  - Expected query cost for arbitrary total relations:
    `R̄_ε(f) · RS_E(g) ≤ R̄_ε(f ∘ g^n)` (`relExpectedRandomizedComplexity_mul_sabotage_le`).
  - Worst-case depth for arbitrary total relations with an error gap `0 ≤ ε < ε'`:
    `(ε' - ε) · R_{ε'}(f) · RS_E(g) ≤ R_ε(f ∘ g^n)` (`relRandomizedComplexity_mul_sabotage_le`).
  - Worst-case depth for any total function `f : (ι → Bool) → S` (using Chebyshev majority
    amplification via `Poincare.lean`):
    `R_{1/3}(f) · RS_E(g) ≤ 294 · R_{1/3}(f ∘ g^n)` (`funRandomizedComplexity_mul_sabotage_le`).
* Sharp repaired Corollary `cor:toth1` combining the above with Theorem `thm:th1`:
  - `cor_toth1_for_functions`:
    `R_{1/3}(f) · (D^prod(g) / log(D^prod(g) + 2)) ≤ 39690 · R_{1/3}(f ∘ g^n)`.
  - `cor_toth1_for_relations_expected`:
    `R̄_ε(f) · (D^prod(g) / log(D^prod(g) + 2)) ≤ 135 · R̄_ε(f ∘ g^n)`.
  - `cor_toth1_for_relations_error_gap`: for `0 ≤ ε < ε'`,
    `(ε' - ε) · R_{ε'}(f) · (D^prod(g) / log(D^prod(g) + 2)) ≤ 135 · R_ε(f ∘ g^n)`.
-/

public section

open scoped NNReal BigOperators
open Cslib Convexity Finset

namespace Papers.arxiv_2401_15352

/-! ### Part 1: Sabotage Pruning and Minimax Hard Pair Distribution -/

/-- A `0`/`1` input pair `(x, y)` for a Boolean function `g : (κ → Bool) → Bool`. -/
abbrev SabotagePair {κ : Type*} (g : (κ → Bool) → Bool) : Type _ :=
  { xy : (κ → Bool) × (κ → Bool) // g xy.1 = false ∧ g xy.2 = true }

private theorem prune_sabotage_spec {κ β : Type*} [DecidableEq κ] (t : DecisionTree κ β)
    (ρ : Cslib.BitString.PartialAssignment κ) {x y : κ → Bool}
    (hx : ρ.Agrees x) (hy : ρ.Agrees y) :
    (Distinguishes (t.prune ρ) x y ↔ Distinguishes t x y) ∧
      sabotageCost (t.prune ρ) x y ≤ sabotageCost t x y := by
  induction t generalizing ρ with
  | leaf b =>
    simp [DecisionTree.prune, distinguishes_leaf_iff, sabotageCost_leaf]
  | node i l r ihl ihr =>
    cases hρ : ρ i with
    | some b =>
      have hxi : x i = b := hx i b hρ
      have hyi : y i = b := hy i b hρ
      cases b with
      | false =>
        obtain ⟨hd, hc⟩ := ihl ρ hx hy
        simp only [DecisionTree.prune, hρ]
        refine ⟨?_, ?_⟩
        · rw [hd]
          simp [distinguishes_node_iff, hxi, hyi]
        · simp only [sabotageCost_node, hxi, hyi, ne_eq, not_true_eq_false, ↓reduceIte,
            Bool.cond_false]
          exact hc.trans (Nat.le_succ _)
      | true =>
        obtain ⟨hd, hc⟩ := ihr ρ hx hy
        simp only [DecisionTree.prune, hρ]
        refine ⟨?_, ?_⟩
        · rw [hd]
          simp [distinguishes_node_iff, hxi, hyi]
        · simp only [sabotageCost_node, hxi, hyi, ne_eq, not_true_eq_false, ↓reduceIte,
            Bool.cond_true]
          exact hc.trans (Nat.le_succ _)
    | none =>
      by_cases hneq : x i ≠ y i
      · simp only [DecisionTree.prune, hρ, sabotageCost_node, ite_eq_left hneq]
        refine ⟨?_, le_rfl⟩
        simp [distinguishes_node_iff, hneq]
      · have hxy : x i = y i := not_ne_iff.mp hneq
        cases hxi : x i with
        | false =>
          have hyi : y i = false := hxy.symm.trans hxi
          obtain ⟨hd, hc⟩ := ihl (Function.update ρ i (some false))
            (hx.update hxi) (hy.update hyi)
          simp only [DecisionTree.prune, hρ]
          refine ⟨?_, ?_⟩
          · simp only [distinguishes_node_iff, hxi, hyi, ne_eq, not_true_eq_false,
              Bool.cond_false, false_or]
            exact hd
          · simp only [sabotageCost_node, hxi, hyi, ne_eq, not_true_eq_false, ↓reduceIte,
              Bool.cond_false]
            exact Nat.add_le_add_right hc 1
        | true =>
          have hyi : y i = true := hxy.symm.trans hxi
          obtain ⟨hd, hc⟩ := ihr (Function.update ρ i (some true))
            (hx.update hxi) (hy.update hyi)
          simp only [DecisionTree.prune, hρ]
          refine ⟨?_, ?_⟩
          · simp only [distinguishes_node_iff, hxi, hyi, ne_eq, not_true_eq_false,
              Bool.cond_true, false_or]
            exact hd
          · simp only [sabotageCost_node, hxi, hyi, ne_eq, not_true_eq_false, ↓reduceIte,
              Bool.cond_true]
            exact Nat.add_le_add_right hc 1

private theorem distinguishes_prune_empty_iff {κ β : Type*} [DecidableEq κ]
    (t : DecisionTree κ β) (x y : κ → Bool) :
    Distinguishes (t.prune Cslib.BitString.PartialAssignment.empty) x y ↔ Distinguishes t x y :=
  (prune_sabotage_spec t _ (Cslib.BitString.PartialAssignment.agrees_empty x)
    (Cslib.BitString.PartialAssignment.agrees_empty y)).1

private theorem sabotageCost_prune_empty_le {κ β : Type*} [DecidableEq κ]
    (t : DecisionTree κ β) (x y : κ → Bool) :
    sabotageCost (t.prune Cslib.BitString.PartialAssignment.empty) x y ≤ sabotageCost t x y :=
  (prune_sabotage_spec t _ (Cslib.BitString.PartialAssignment.agrees_empty x)
    (Cslib.BitString.PartialAssignment.agrees_empty y)).2

private theorem sabotageCost_map {κ β γ : Type*} (f : β → γ) (t : DecisionTree κ β)
    (x y : κ → Bool) : sabotageCost (t.map f) x y = sabotageCost t x y := by
  induction t with
  | leaf => rfl
  | node i l r ihl ihr =>
    simp only [DecisionTree.map, sabotageCost_node]
    split_ifs
    · rfl
    · cases x i <;> simp [ihl, ihr]

/-- Finite sabotage-profile action set for a Boolean function `g` on `κ → Bool`. -/
private def SabotageProfile {κ : Type*} [Fintype κ] [DecidableEq κ] (g : (κ → Bool) → Bool) :=
  { p : SabotagePair g → Fin (Fintype.card κ + 1) × Bool //
    ∃ t : DecisionTree κ Unit, ∀ xy : SabotagePair g,
      sabotageCost t xy.1.1 xy.1.2 = (p xy).1.val ∧
        decide (Distinguishes t xy.1.1 xy.1.2) = (p xy).2 }

private noncomputable instance instFintypeSabotageProfile {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → Bool) → Bool) : Fintype (SabotageProfile g) := by
  classical
  unfold SabotageProfile
  infer_instance

private theorem sabotageProfile_nonempty {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → Bool) → Bool) : Nonempty (SabotageProfile g) :=
  ⟨⟨fun _ ↦ (⟨0, Nat.zero_lt_succ _⟩, false), DecisionTree.leaf (), fun _ ↦ by
    simp [sabotageCost_leaf, distinguishes_leaf_iff]⟩⟩

private noncomputable def sabotageProfileTree {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (a : SabotageProfile g) : DecisionTree κ Unit :=
  Classical.choose a.property

private theorem sabotageProfileTree_cost {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (a : SabotageProfile g) (xy : SabotagePair g) :
    sabotageCost (sabotageProfileTree g a) xy.1.1 xy.1.2 = (a.val xy).1.val :=
  (Classical.choose_spec a.property xy).1

private theorem sabotageProfileTree_dist {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (a : SabotageProfile g) (xy : SabotagePair g) :
    decide (Distinguishes (sabotageProfileTree g a) xy.1.1 xy.1.2) = (a.val xy).2 :=
  (Classical.choose_spec a.property xy).2

private theorem exists_sabotageProfile_le {κ β : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (t : DecisionTree κ β) :
    ∃ a : SabotageProfile g, ∀ xy : SabotagePair g,
      (a.val xy).1.val ≤ sabotageCost t xy.1.1 xy.1.2 ∧
        ((a.val xy).2 = true ↔ Distinguishes t xy.1.1 xy.1.2) := by
  set s : DecisionTree κ Unit :=
    (t.map fun _ ↦ ()).prune Cslib.BitString.PartialAssignment.empty
  have hle (xy : SabotagePair g) : sabotageCost s xy.1.1 xy.1.2 ≤ Fintype.card κ :=
    (sabotageCost_le_cost s xy.1.1 xy.1.2).trans
      ((s.cost_le_depth xy.1.1).trans (DecisionTree.depth_prune_empty_le_card _))
  refine ⟨⟨fun xy ↦ (⟨sabotageCost s xy.1.1 xy.1.2, Nat.lt_succ_of_le (hle xy)⟩,
      decide (Distinguishes s xy.1.1 xy.1.2)), s, fun _ ↦ ⟨rfl, rfl⟩⟩, fun xy ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · simpa only [sabotageCost_map] using sabotageCost_prune_empty_le (t.map fun _ ↦ ()) xy.1.1 xy.1.2
  · rw [decide_eq_true_eq, distinguishes_prune_empty_iff, distinguishes_map_iff]

/-- Minimax hard pair distribution for expected sabotage complexity: for any non-constant Boolean
function `g` and any `0 ≤ lam < RS_E(g)`, there is a distribution `q` over `0`/`1` pairs of `g`
such that every deterministic decision tree `t` pays at least `lam` times its distinguishing
probability under `q`. -/
theorem exists_hard_sabotagePair_dist {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → Bool) → Bool) [Nonempty (SabotagePair g)] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < expectedSabotageComplexity g) :
    ∃ q : StdSimplex ℝ (SabotagePair g), ∀ {β : Type*} (t : DecisionTree κ β),
      lam * (∑ xy : SabotagePair g,
          q.weights xy * if Distinguishes t xy.1.1 xy.1.2 then (1 : ℝ) else 0) ≤
        ∑ xy : SabotagePair g, q.weights xy * (sabotageCost t xy.1.1 xy.1.2 : ℝ) := by
  classical
  have := sabotageProfile_nonempty g
  let M : SabotageProfile g → SabotagePair g → ℝ := fun a xy ↦
    ((a.val xy).1.val : ℝ) - lam * (if (a.val xy).2 then 1 else 0)
  obtain ⟨v, ⟨p, hp⟩, q, hq⟩ := Probability.exists_isMinimaxValue M
  have hv0 : 0 ≤ v := by
    by_contra hvneg
    push Not at hvneg
    set μ : RandomizedDecisionTree κ Unit := p.map (sabotageProfileTree g)
    have hμ_pay (xy : SabotagePair g) :
        expectedSabotageCost μ xy.1.1 xy.1.2 -
          lam * (1 - sabotageFailProb μ xy.1.1 xy.1.2) ≤ v := by
      have hcost : expectedSabotageCost μ xy.1.1 xy.1.2 =
          ∑ a : SabotageProfile g, p.weights a * ((a.val xy).1.val : ℝ) := by
        rw [expectedSabotageCost_eq_sum, StdSimplex.weights_map,
          Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [sabotageProfileTree_cost]
      have hhit : 1 - sabotageFailProb μ xy.1.1 xy.1.2 =
          ∑ a : SabotageProfile g, p.weights a * if (a.val xy).2 then (1 : ℝ) else 0 := by
        rw [sabotageFailProb_eq_sum, StdSimplex.weights_map,
          Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
        have htot : ∑ a : SabotageProfile g, p.weights a = 1 := p.total_of_fintype
        have hsum :
            (∑ a : SabotageProfile g, p.weights a * if (a.val xy).2 then (1 : ℝ) else 0) +
              (∑ a : SabotageProfile g,
                p.weights a *
                  if Distinguishes (sabotageProfileTree g a) xy.1.1 xy.1.2 then (0 : ℝ) else 1) =
              1 := by
          rw [← Finset.sum_add_distrib, ← htot]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← sabotageProfileTree_dist g a xy]
          by_cases hd : Distinguishes (sabotageProfileTree g a) xy.1.1 xy.1.2 <;>
            simp [hd]
        linarith
      rw [hcost, hhit]
      calc (∑ a, p.weights a * ((a.val xy).1.val : ℝ)) -
              lam * (∑ a, p.weights a * if (a.val xy).2 then (1 : ℝ) else 0)
          = ∑ a, p.weights a * M a xy := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp only [M]; ring
        _ ≤ v := hp xy
    have hfail_lt (xy : SabotagePair g) : sabotageFailProb μ xy.1.1 xy.1.2 < 1 := by
      have hpay := hμ_pay xy
      have hnn := expectedSabotageCost_nonneg μ xy.1.1 xy.1.2
      have hle1 : sabotageFailProb μ xy.1.1 xy.1.2 ≤ 1 := StdSimplex.errorProb_le_one
      by_contra hge
      push Not at hge
      have heq : sabotageFailProb μ xy.1.1 xy.1.2 = 1 := le_antisymm hle1 hge
      rw [heq, sub_self, mul_zero, sub_zero] at hpay
      linarith
    obtain ⟨xy_max, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun xy : SabotagePair g ↦ sabotageFailProb μ xy.1.1 xy.1.2) Finset.univ_nonempty
    set e_max := sabotageFailProb μ xy_max.1.1 xy_max.1.2
    have he_nn : 0 ≤ e_max := StdSimplex.errorProb_nonneg
    have he_lt : e_max < 1 := hfail_lt xy_max
    obtain ⟨t_end, ht_end, -⟩ := DecisionTree.exists_computes_depth_eq_complexity g
    have htend : Filter.Tendsto (fun k : ℕ ↦ e_max ^ k * (t_end.depth : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one he_nn he_lt).mul_const (t_end.depth : ℝ)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend) (-v) (by linarith)
    have hrem : e_max ^ k * (t_end.depth : ℝ) ≤ -v := by
      have hdist := hk k le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg he_nn k) (Nat.cast_nonneg _))] at hdist
      linarith
    have hrs_le : expectedSabotageComplexity g ≤ lam := by
      refine expectedSabotageComplexity_le hlam0 (computes_zero_repeatSeqThen μ ht_end k) ?_
      intro x y hx hy
      set xy : SabotagePair g := ⟨(x, y), hx, hy⟩
      have hexy_lt : sabotageFailProb μ x y < 1 := hfail_lt xy
      have h1e_pos : 0 < 1 - sabotageFailProb μ x y := sub_pos.mpr hexy_lt
      have h1e_le1 : 1 - sabotageFailProb μ x y ≤ 1 := by
        have : 0 ≤ sabotageFailProb μ x y := StdSimplex.errorProb_nonneg
        linarith
      have hdiv : expectedSabotageCost μ x y / (1 - sabotageFailProb μ x y) ≤ lam + v := by
        rw [div_le_iff₀ h1e_pos]
        have hpay := hμ_pay xy
        have hv_mul : v ≤ v * (1 - sabotageFailProb μ x y) := by nlinarith
        linarith
      have hpow_le : sabotageFailProb μ x y ^ k ≤ e_max ^ k :=
        pow_le_pow_left₀ StdSimplex.errorProb_nonneg (hmax xy (Finset.mem_univ xy)) k
      have hbound := expectedSabotageCost_repeatSeqThen_le μ t_end x y le_rfl le_rfl
        StdSimplex.errorProb_nonneg hexy_lt k
      have hrem_xy : sabotageFailProb μ x y ^ k * (t_end.depth : ℝ) ≤ -v :=
        (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans hrem
      linarith
    linarith
  refine ⟨q, fun {β} t ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_sabotageProfile_le g t
  have hqa : 0 ≤ ∑ xy : SabotagePair g, q.weights xy * M a xy := hv0.trans (hq a)
  have hsub :
      ∑ xy : SabotagePair g, q.weights xy * M a xy =
        (∑ xy : SabotagePair g, q.weights xy * ((a.val xy).1.val : ℝ)) -
          lam * ∑ xy : SabotagePair g, q.weights xy * if (a.val xy).2 then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    simp only [M]; ring
  have hcost_le :
      (∑ xy : SabotagePair g, q.weights xy * ((a.val xy).1.val : ℝ)) ≤
        ∑ xy : SabotagePair g, q.weights xy * (sabotageCost t xy.1.1 xy.1.2 : ℝ) :=
    Finset.sum_le_sum fun xy _ ↦
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ha xy).1) (q.weights_nonneg xy)
  have hdist_eq :
      (∑ xy : SabotagePair g, q.weights xy * if (a.val xy).2 then (1 : ℝ) else 0) =
        ∑ xy : SabotagePair g,
          q.weights xy * if Distinguishes t xy.1.1 xy.1.2 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    congr 1
    by_cases hd : Distinguishes t xy.1.1 xy.1.2
    · rw [ite_eq_left hd, ite_eq_left ((ha xy).2.mpr hd)]
    · rw [ite_eq_right hd, ite_eq_right (mt (ha xy).2.mp hd)]
  rw [hdist_eq] at hsub
  linarith

/-! ### Part 2: Finite Product Distributions on `ι → α` and Block Simulation -/

/-- Independent product distribution `q^ι` on `ι → α` for finite `ι` and `α`. -/
private noncomputable def simplexPi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : StdSimplex ℝ α) : StdSimplex ℝ (ι → α) where
  weights := Finsupp.equivFunOnFinite.symm fun v ↦ ∏ i : ι, q.weights (v i)
  nonneg v := Finset.prod_nonneg fun i _ ↦ q.weights_nonneg (v i)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ v : ι → α, ∏ i : ι, q.weights (v i) = 1
    rw [← Fintype.prod_sum fun (_ : ι) (a : α) ↦ q.weights a]
    exact Finset.prod_eq_one fun _ _ ↦ q.total_of_fintype

private theorem weights_simplexPi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : StdSimplex ℝ α) (v : ι → α) :
    (simplexPi q).weights v = ∏ i : ι, q.weights (v i) :=
  rfl

/-- Resampling coordinate `i` independently from `q` leaves expectations under `simplexPi q`
unchanged. -/
private theorem sum_simplexPi_resample {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : StdSimplex ℝ α) (i : ι) (F : (ι → α) → ℝ) :
    (∑ v : ι → α, (simplexPi q).weights v * F v) =
      ∑ v : ι → α, (simplexPi q).weights v *
        ∑ a : α, q.weights a * F (Function.update v i a) := by
  let e : (ι → α) ≃ α × ({k : ι // k ≠ i} → α) := Equiv.piSplitAt i (fun _ ↦ α)
  have hprod (v : ι → α) :
      (simplexPi q).weights v =
        q.weights (v i) * ∏ k : {k : ι // k ≠ i}, q.weights (v k.1) := by
    rw [weights_simplexPi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase i)
      (fun k ↦ by simp [Finset.mem_erase]) (fun k ↦ q.weights (v k))
  have hupd_eq (b a : α) (r : {k : ι // k ≠ i} → α) :
      Function.update (e.symm (b, r)) i a = e.symm (a, r) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [e]
    · simp [e, hk]
  have hrhs :
      (∑ v : ι → α, (simplexPi q).weights v *
          ∑ a : α, q.weights a * F (Function.update v i a)) =
        ∑ r : {k : ι // k ≠ i} → α,
          (∏ k : {k : ι // k ≠ i}, q.weights (r k)) *
            ∑ a : α, q.weights a * F (e.symm (a, r)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpt (b : α) :
        (simplexPi q).weights (e.symm (b, r)) *
            (∑ a : α, q.weights a * F (Function.update (e.symm (b, r)) i a)) =
          q.weights b * ((∏ k : {k : ι // k ≠ i}, q.weights (r k)) *
            ∑ a : α, q.weights a * F (e.symm (a, r))) := by
      rw [hprod]
      have hvi : e.symm (b, r) i = b := by simp [e]
      have hvk (k : {k : ι // k ≠ i}) : e.symm (b, r) k.1 = r k := by
        simp [e, k.2]
      simp_rw [hvi, hvk, hupd_eq]
      ring
    simp_rw [hpt, ← Finset.sum_mul, q.total_of_fintype, one_mul]
  have hlhs :
      (∑ v : ι → α, (simplexPi q).weights v * F v) =
        ∑ r : {k : ι // k ≠ i} → α,
          (∏ k : {k : ι // k ≠ i}, q.weights (r k)) *
            ∑ a : α, q.weights a * F (e.symm (a, r)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hprod]
    have hvi : e.symm (a, r) i = a := by simp [e]
    have hvk (k : {k : ι // k ≠ i}) : e.symm (a, r) k.1 = r k := by
      simp [e, k.2]
    simp_rw [hvi, hvk]
    ring
  rw [hlhs, hrhs]

/-- Embed an outer input `z : ι → Bool` into `ι × κ → Bool` by placing `(xy i).1.1` in block `i`
when `z i = false` and `(xy i).1.2` when `z i = true`. -/
private def embedInput {ι κ : Type*} {g : (κ → Bool) → Bool}
    (xy : ι → SabotagePair g) (z : ι → Bool) : ι × κ → Bool :=
  fun p ↦ cond (z p.1) ((xy p.1).1.2 p.2) ((xy p.1).1.1 p.2)

private theorem g_embedInput {ι κ : Type*} {g : (κ → Bool) → Bool}
    (xy : ι → SabotagePair g) (z : ι → Bool) (i : ι) :
    g (fun j ↦ embedInput xy z (i, j)) = z i := by
  cases hz : z i with
  | false =>
    simp only [embedInput, hz, Bool.cond_false]
    exact (xy i).2.1
  | true =>
    simp only [embedInput, hz, Bool.cond_true]
    exact (xy i).2.2

/-- Simulate a composed decision tree `T` on `embedInput xy z`, querying outer coordinate `i`
only the first time `T` probes a coordinate `j` where `(xy i).1.1 j ≠ (xy i).1.2 j`. -/
private def simOuterAux {ι κ S : Type*} [DecidableEq ι] {g : (κ → Bool) → Bool}
    (xy : ι → SabotagePair g) :
    DecisionTree (ι × κ) S → Cslib.BitString.PartialAssignment ι → DecisionTree ι S
  | .leaf s, _ => .leaf s
  | .node (i, j) t₀ t₁, ρ =>
      match ρ i with
      | some b =>
          if cond b ((xy i).1.2 j) ((xy i).1.1 j) then simOuterAux xy t₁ ρ
          else simOuterAux xy t₀ ρ
      | none =>
          if (xy i).1.1 j = (xy i).1.2 j then
            if (xy i).1.1 j then simOuterAux xy t₁ ρ else simOuterAux xy t₀ ρ
          else
            .node i
              (if (xy i).1.1 j then simOuterAux xy t₁ (Function.update ρ i (some false))
               else simOuterAux xy t₀ (Function.update ρ i (some false)))
              (if (xy i).1.2 j then simOuterAux xy t₁ (Function.update ρ i (some true))
               else simOuterAux xy t₀ (Function.update ρ i (some true)))

/-- Project a composed tree `T` onto block `i` by fixing all blocks `k ≠ i` according to
`embedInput xy z`. Note that this tree does not depend on `xy i`. -/
private def projBlock {ι κ S : Type*} [DecidableEq ι] {g : (κ → Bool) → Bool}
    (xy : ι → SabotagePair g) (z : ι → Bool) (i : ι) :
    DecisionTree (ι × κ) S → DecisionTree κ S
  | .leaf s => .leaf s
  | .node (k, j) t₀ t₁ =>
      if k = i then .node j (projBlock xy z i t₀) (projBlock xy z i t₁)
      else if embedInput xy z (k, j) then projBlock xy z i t₁ else projBlock xy z i t₀

private theorem projBlock_update_self {ι κ S : Type*} [DecidableEq ι] {g : (κ → Bool) → Bool}
    (xy : ι → SabotagePair g) (z : ι → Bool) (i : ι) (p : SabotagePair g)
    (T : DecisionTree (ι × κ) S) :
    projBlock (Function.update xy i p) z i T = projBlock xy z i T := by
  induction T with
  | leaf s => rfl
  | node kj t₀ t₁ ih₀ ih₁ =>
    rcases kj with ⟨k, j⟩
    simp only [projBlock]
    by_cases hki : k = i
    · rw [ite_eq_left hki, ite_eq_left hki, ih₀, ih₁]
    · rw [ite_eq_right hki, ite_eq_right hki]
      have hemb : embedInput (Function.update xy i p) z (k, j) = embedInput xy z (k, j) := by
        simp [embedInput, Function.update_of_ne hki]
      rw [hemb, ih₀, ih₁]

private theorem eval_simOuterAux {ι κ S : Type*} [DecidableEq ι] {g : (κ → Bool) → Bool}
    (xy : ι → SabotagePair g) (T : DecisionTree (ι × κ) S)
    (ρ : Cslib.BitString.PartialAssignment ι) {z : ι → Bool} (hρ : ρ.Agrees z) :
    (simOuterAux xy T ρ).eval z = T.eval (embedInput xy z) := by
  induction T generalizing ρ with
  | leaf s => rfl
  | node kj t₀ t₁ ih₀ ih₁ =>
    rcases kj with ⟨i, j⟩
    simp only [simOuterAux, DecisionTree.eval_node]
    cases hρi : ρ i with
    | some b =>
      dsimp only
      have hzi : z i = b := hρ i b hρi
      cases b with
      | false =>
        have hemb : embedInput xy z (i, j) = (xy i).1.1 j := by simp [embedInput, hzi]
        rw [hemb]
        cases (xy i).1.1 j
        · simpa using ih₀ ρ hρ
        · simpa using ih₁ ρ hρ
      | true =>
        have hemb : embedInput xy z (i, j) = (xy i).1.2 j := by simp [embedInput, hzi]
        rw [hemb]
        cases (xy i).1.2 j
        · simpa using ih₀ ρ hρ
        · simpa using ih₁ ρ hρ
    | none =>
      dsimp only
      by_cases heq : (xy i).1.1 j = (xy i).1.2 j
      · rw [ite_eq_left heq]
        have hemb : embedInput xy z (i, j) = (xy i).1.1 j := by
          simp only [embedInput]
          cases z i <;> simp [heq]
        rw [hemb]
        cases (xy i).1.1 j
        · simpa using ih₀ ρ hρ
        · simpa using ih₁ ρ hρ
      · rw [ite_eq_right heq, DecisionTree.eval_node]
        cases hzi : z i with
        | false =>
          have hemb : embedInput xy z (i, j) = (xy i).1.1 j := by simp [embedInput, hzi]
          rw [hemb]
          cases (xy i).1.1 j
          · simpa using ih₀ _ (hρ.update hzi)
          · simpa using ih₁ _ (hρ.update hzi)
        | true =>
          have hemb : embedInput xy z (i, j) = (xy i).1.2 j := by simp [embedInput, hzi]
          rw [hemb]
          cases (xy i).1.2 j
          · simpa using ih₀ _ (hρ.update hzi)
          · simpa using ih₁ _ (hρ.update hzi)

private theorem simOuterAux_cost_and_queries {ι κ S : Type*} [DecidableEq ι] {g : (κ → Bool) → Bool}
    (xy : ι → SabotagePair g) (T : DecisionTree (ι × κ) S)
    (ρ : Cslib.BitString.PartialAssignment ι) {z : ι → Bool} (hρ : ρ.Agrees z) :
    (∀ i ∈ (simOuterAux xy T ρ).queries z, ρ i = none) ∧
      (simOuterAux xy T ρ).cost z = ((simOuterAux xy T ρ).queries z).card := by
  induction T generalizing ρ with
  | leaf s => simp [simOuterAux]
  | node kj t₀ t₁ ih₀ ih₁ =>
    rcases kj with ⟨i, j⟩
    simp only [simOuterAux]
    cases hρi : ρ i with
    | some b =>
      dsimp only
      split_ifs
      · exact ih₁ ρ hρ
      · exact ih₀ ρ hρ
    | none =>
      dsimp only
      by_cases heq : (xy i).1.1 j = (xy i).1.2 j
      · rw [ite_eq_left heq]
        split_ifs
        · exact ih₁ ρ hρ
        · exact ih₀ ρ hρ
      · rw [ite_eq_right heq]
        simp only [DecisionTree.queries_node, DecisionTree.cost_node]
        cases hzi : z i with
        | false =>
          simp only [Bool.cond_false]
          have hsub :
              (∀ k ∈ (if (xy i).1.1 j then simOuterAux xy t₁ (Function.update ρ i (some false))
                else simOuterAux xy t₀ (Function.update ρ i (some false))).queries z,
                  Function.update ρ i (some false) k = none) ∧
              (if (xy i).1.1 j then simOuterAux xy t₁ (Function.update ρ i (some false))
                else simOuterAux xy t₀ (Function.update ρ i (some false))).cost z =
                ((if (xy i).1.1 j then simOuterAux xy t₁ (Function.update ρ i (some false))
                  else simOuterAux xy t₀ (Function.update ρ i (some false))).queries z).card := by
            split_ifs
            · exact ih₁ _ (hρ.update hzi)
            · exact ih₀ _ (hρ.update hzi)
          refine ⟨fun k hk ↦ ?_, ?_⟩
          · rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact hρi
            · have hnone := hsub.1 k hk'
              by_cases hki : k = i
              · subst hki; simp at hnone
              · rwa [Function.update_of_ne hki] at hnone
          · have hnot : i ∉ (if (xy i).1.1 j then
                simOuterAux xy t₁ (Function.update ρ i (some false))
                else simOuterAux xy t₀ (Function.update ρ i (some false))).queries z := by
              intro hmem
              have := hsub.1 i hmem
              simp at this
            rw [Finset.card_insert_of_notMem hnot, hsub.2]
        | true =>
          simp only [Bool.cond_true]
          have hsub :
              (∀ k ∈ (if (xy i).1.2 j then simOuterAux xy t₁ (Function.update ρ i (some true))
                else simOuterAux xy t₀ (Function.update ρ i (some true))).queries z,
                  Function.update ρ i (some true) k = none) ∧
              (if (xy i).1.2 j then simOuterAux xy t₁ (Function.update ρ i (some true))
                else simOuterAux xy t₀ (Function.update ρ i (some true))).cost z =
                ((if (xy i).1.2 j then simOuterAux xy t₁ (Function.update ρ i (some true))
                  else simOuterAux xy t₀ (Function.update ρ i (some true))).queries z).card := by
            split_ifs
            · exact ih₁ _ (hρ.update hzi)
            · exact ih₀ _ (hρ.update hzi)
          refine ⟨fun k hk ↦ ?_, ?_⟩
          · rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact hρi
            · have hnone := hsub.1 k hk'
              by_cases hki : k = i
              · subst hki; simp at hnone
              · rwa [Function.update_of_ne hki] at hnone
          · have hnot : i ∉ (if (xy i).1.2 j then
                simOuterAux xy t₁ (Function.update ρ i (some true))
                else simOuterAux xy t₀ (Function.update ρ i (some true))).queries z := by
              intro hmem
              have := hsub.1 i hmem
              simp at this
            rw [Finset.card_insert_of_notMem hnot, hsub.2]

private theorem mem_queries_simOuterAux_iff_distinguishes {ι κ S : Type*} [DecidableEq ι]
    [DecidableEq κ] {g : (κ → Bool) → Bool} (xy : ι → SabotagePair g)
    (T : DecisionTree (ι × κ) S) (ρ : Cslib.BitString.PartialAssignment ι) {z : ι → Bool}
    (hρ : ρ.Agrees z) {i : ι} (hρi : ρ i = none) :
    i ∈ (simOuterAux xy T ρ).queries z ↔
      Distinguishes (projBlock xy z i T) (xy i).1.1 (xy i).1.2 := by
  induction T generalizing ρ with
  | leaf s =>
    simp [simOuterAux, projBlock, distinguishes_leaf_iff]
  | node kj t₀ t₁ ih₀ ih₁ =>
    rcases kj with ⟨k, j⟩
    by_cases hki : k = i
    · subst hki
      simp only [simOuterAux, hρi, projBlock, ↓reduceIte]
      by_cases heq : (xy k).1.1 j = (xy k).1.2 j
      · rw [ite_eq_left heq]
        have hneq : ¬ (xy k).1.1 j ≠ (xy k).1.2 j := not_not.mpr heq
        simp only [distinguishes_node_iff, hneq, false_or]
        cases hbit : (xy k).1.1 j with
        | false =>
          simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
          exact ih₀ ρ hρ hρi
        | true =>
          simp only [Bool.cond_true, ↓reduceIte]
          exact ih₁ ρ hρ hρi
      · rw [ite_eq_right heq]
        simp only [DecisionTree.queries_node, Finset.mem_insert, true_or,
          distinguishes_node_iff, heq, ne_eq, not_false_eq_true]
    · simp only [simOuterAux, projBlock, ite_eq_right hki]
      cases hρk : ρ k with
      | some b =>
        dsimp only
        have hzk : z k = b := hρ k b hρk
        cases b with
        | false =>
          have hemb : embedInput xy z (k, j) = (xy k).1.1 j := by simp [embedInput, hzk]
          rw [hemb]
          cases (xy k).1.1 j
          · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]; exact ih₀ ρ hρ hρi
          · simp only [Bool.cond_false, ↓reduceIte]; exact ih₁ ρ hρ hρi
        | true =>
          have hemb : embedInput xy z (k, j) = (xy k).1.2 j := by simp [embedInput, hzk]
          rw [hemb]
          cases (xy k).1.2 j
          · simp only [Bool.cond_true, Bool.false_eq_true, ↓reduceIte]; exact ih₀ ρ hρ hρi
          · simp only [Bool.cond_true, ↓reduceIte]; exact ih₁ ρ hρ hρi
      | none =>
        dsimp only
        by_cases heq : (xy k).1.1 j = (xy k).1.2 j
        · rw [ite_eq_left heq]
          have hemb : embedInput xy z (k, j) = (xy k).1.1 j := by
            simp only [embedInput]
            cases z k <;> simp [heq]
          rw [hemb]
          cases (xy k).1.1 j
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih₀ ρ hρ hρi
          · simp only [↓reduceIte]; exact ih₁ ρ hρ hρi
        · rw [ite_eq_right heq, DecisionTree.queries_node, Finset.mem_insert]
          have hik : i ≠ k := Ne.symm hki
          simp only [hik, false_or]
          have hupd_none (b : Bool) : Function.update ρ k (some b) i = none := by
            rw [Function.update_of_ne hik]; exact hρi
          cases hzk : z k with
          | false =>
            have hemb : embedInput xy z (k, j) = (xy k).1.1 j := by simp [embedInput, hzk]
            rw [hemb]
            cases (xy k).1.1 j
            · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
              exact ih₀ _ (hρ.update hzk) (hupd_none false)
            · simp only [Bool.cond_false, ↓reduceIte]
              exact ih₁ _ (hρ.update hzk) (hupd_none false)
          | true =>
            have hemb : embedInput xy z (k, j) = (xy k).1.2 j := by simp [embedInput, hzk]
            rw [hemb]
            cases (xy k).1.2 j
            · simp only [Bool.cond_true, Bool.false_eq_true, ↓reduceIte]
              exact ih₀ _ (hρ.update hzk) (hupd_none true)
            · simp only [Bool.cond_true, ↓reduceIte]
              exact ih₁ _ (hρ.update hzk) (hupd_none true)

/-- Number of queries made by `T` on input `X` that lie inside block `i`. -/
private def blockCost {ι κ S : Type*} [DecidableEq ι] (T : DecisionTree (ι × κ) S)
    (i : ι) (X : ι × κ → Bool) : ℕ :=
  T.weightedCost (fun p ↦ if p.1 = i then 1 else 0) X

private theorem sum_blockCost {ι κ S : Type*} [Fintype ι] [DecidableEq ι]
    (T : DecisionTree (ι × κ) S) (X : ι × κ → Bool) :
    ∑ i : ι, blockCost T i X = T.cost X := by
  induction T with
  | leaf s => simp [blockCost]
  | node kj t₀ t₁ ih₀ ih₁ =>
    rcases kj with ⟨k, j⟩
    simp only [blockCost, DecisionTree.weightedCost_node, DecisionTree.cost_node] at ih₀ ih₁ ⊢
    rw [Finset.sum_add_distrib]
    have hhead : (∑ i : ι, if k = i then 1 else 0) = 1 := by
      simp [Finset.sum_ite_eq]
    rw [hhead]
    cases X (k, j)
    · simp only [Bool.cond_false, ih₀]
    · simp only [Bool.cond_true, ih₁]

private theorem cost_projBlock_eq_blockCost {ι κ S : Type*} [DecidableEq ι]
    {g : (κ → Bool) → Bool} (xy : ι → SabotagePair g) (z : ι → Bool) (i : ι)
    (T : DecisionTree (ι × κ) S) :
    (projBlock xy z i T).cost (cond (z i) (xy i).1.2 (xy i).1.1) =
      blockCost T i (embedInput xy z) := by
  induction T with
  | leaf s => simp [projBlock, blockCost]
  | node kj t₀ t₁ ih₀ ih₁ =>
    rcases kj with ⟨k, j⟩
    simp only [projBlock, blockCost, DecisionTree.weightedCost_node]
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl, ite_eq_left rfl, DecisionTree.cost_node]
      have hbit : cond (z k) (xy k).1.2 (xy k).1.1 j = embedInput xy z (k, j) := by
        cases hz : z k <;> simp [embedInput, hz]
      rw [hbit]
      cases embedInput xy z (k, j)
      · simp only [Bool.cond_false, ih₀, blockCost]
      · simp only [Bool.cond_true, ih₁, blockCost]
    · simp only [ite_eq_right hki, add_zero]
      cases embedInput xy z (k, j)
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, ih₀, blockCost]
      · simp only [Bool.cond_true, ↓reduceIte, ih₁, blockCost]

private theorem sabotageCost_projBlock_le_blockCost {ι κ S : Type*} [DecidableEq ι]
    {g : (κ → Bool) → Bool} (xy : ι → SabotagePair g) (z : ι → Bool) (i : ι)
    (T : DecisionTree (ι × κ) S) :
    sabotageCost (projBlock xy z i T) (xy i).1.1 (xy i).1.2 ≤
      blockCost T i (embedInput xy z) := by
  rw [← cost_projBlock_eq_blockCost xy z i T]
  cases hz : z i with
  | false =>
    simp only [Bool.cond_false]
    exact sabotageCost_le_cost _ _ _
  | true =>
    simp only [Bool.cond_true]
    rw [sabotageCost_comm]
    exact sabotageCost_le_cost _ _ _

/-! ### Part 3: Ben-David–Kothari Composition Theorem -/

/-- Core Ben-David–Kothari simulation theorem: for any `0 ≤ lam < RS_E(g)` and any randomized
decision tree `μ` solving `f ∘ g^n` with error `ε`, there exists a randomized decision tree `ν`
solving `f` with error `ε` whose expected cost on every `z` satisfies
`lam · E[cost(ν, z)] ≤ sup_X E[cost(μ, X)]`. -/
theorem exists_outer_tree_of_composed {ι κ S : Type*} [Finite ι] [Finite κ]
    {f : (ι → Bool) → S → Prop} {g : (κ → Bool) → Bool}
    {ε C lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < expectedSabotageComplexity g)
    {μ : RandomizedDecisionTree (ι × κ) S}
    (hμ : ∀ X, StdSimplex.errorProb (fun T : DecisionTree (ι × κ) S ↦
      composeRel f g X (T.eval X)) μ ≤ ε)
    (hC : ∀ X, μ.expectedCost X ≤ C) :
    ∃ ν : RandomizedDecisionTree ι S,
      (∀ z, StdSimplex.errorProb (fun t : DecisionTree ι S ↦ f z (t.eval z)) ν ≤ ε) ∧
        ∀ z, lam * ν.expectedCost z ≤ C := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hpair : Nonempty (SabotagePair g) := by
    by_contra hemp
    have hconst : Function.IsConst g := by
      intro x y
      by_contra hne
      cases hgx : g x <;> cases hgy : g y
      · exact hne (hgx.trans hgy.symm)
      · exact hemp ⟨⟨(x, y), hgx, hgy⟩⟩
      · exact hemp ⟨⟨(y, x), hgy, hgx⟩⟩
      · exact hne (hgx.trans hgy.symm)
    rw [expectedSabotageComplexity_eq_zero_of_isConst hconst] at hlam
    linarith
  obtain ⟨q, hq⟩ := exists_hard_sabotagePair_dist g hlam0 hlam
  set Q : StdSimplex ℝ (ι → SabotagePair g) := simplexPi q
  set ν : RandomizedDecisionTree ι S :=
    (simplexProd μ Q).map fun p ↦ simOuterAux p.2 p.1 Cslib.BitString.PartialAssignment.empty
  refine ⟨ν, fun z ↦ ?_, fun z ↦ ?_⟩
  · -- Error bound for `ν` on `z`: average the error of `μ` over `embedInput xy z`.
    rw [StdSimplex.errorProb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      sum_simplexProd]
    have hswap :
        (μ.weights.sum fun T wT ↦ Q.weights.sum fun xy wxy ↦
          wT * wxy *
            if f z ((simOuterAux xy T Cslib.BitString.PartialAssignment.empty).eval z)
            then (0 : ℝ) else 1) =
        Q.weights.sum fun xy wxy ↦
          wxy * StdSimplex.errorProb (fun T : DecisionTree (ι × κ) S ↦
            composeRel f g (embedInput xy z) (T.eval (embedInput xy z))) μ := by
      simp only [Finsupp.sum, StdSimplex.errorProb_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
      rw [eval_simOuterAux xy T _ (Cslib.BitString.PartialAssignment.agrees_empty z)]
      have hrel : f z (T.eval (embedInput xy z)) ↔
          composeRel f g (embedInput xy z) (T.eval (embedInput xy z)) := by
        rw [composeRel_iff]
        have hfun : (fun i ↦ g fun j ↦ embedInput xy z (i, j)) = z :=
          funext (g_embedInput xy z)
        rw [hfun]
      by_cases hfz : f z (T.eval (embedInput xy z))
      · rw [ite_eq_left hfz, ite_eq_left (hrel.mp hfz)]; ring
      · rw [ite_eq_right hfz, ite_eq_right (mt hrel.mpr hfz)]; ring
    rw [hswap]
    exact StdSimplex.sum_mul_le_of_forall_le fun xy _ ↦ hμ (embedInput xy z)
  · -- Expected cost bound for `ν` on `z`.
    have hexp_ν :
        ν.expectedCost z =
          μ.weights.sum fun T wT ↦
            wT * ∑ xy : ι → SabotagePair g,
              Q.weights xy *
                ((simOuterAux xy T Cslib.BitString.PartialAssignment.empty).cost z : ℝ) := by
      rw [RandomizedDecisionTree.expectedCost_eq_sum, StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        sum_simplexProd]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      dsimp only
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ ↦ by ring
    have htree (T : DecisionTree (ι × κ) S) :
        lam * (∑ xy : ι → SabotagePair g, Q.weights xy *
            ((simOuterAux xy T Cslib.BitString.PartialAssignment.empty).cost z : ℝ)) ≤
          ∑ xy : ι → SabotagePair g, Q.weights xy * (T.cost (embedInput xy z) : ℝ) := by
      have hcost_sum (xy : ι → SabotagePair g) :
          ((simOuterAux xy T Cslib.BitString.PartialAssignment.empty).cost z : ℝ) =
            ∑ i : ι,
              if i ∈ (simOuterAux xy T Cslib.BitString.PartialAssignment.empty).queries z
              then (1 : ℝ) else 0 := by
        rw [(simOuterAux_cost_and_queries xy T _
          (Cslib.BitString.PartialAssignment.agrees_empty z)).2]
        have hfilt : (simOuterAux xy T Cslib.BitString.PartialAssignment.empty).queries z =
            Finset.univ.filter (fun i ↦
              i ∈ (simOuterAux xy T Cslib.BitString.PartialAssignment.empty).queries z) := by
          ext i; simp
        conv_lhs => rw [hfilt, Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hT_sum (xy : ι → SabotagePair g) :
          (T.cost (embedInput xy z) : ℝ) = ∑ i : ι, (blockCost T i (embedInput xy z) : ℝ) := by
        rw [← sum_blockCost T (embedInput xy z), Nat.cast_sum]
      simp_rw [hcost_sum, hT_sum, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      -- Resample coordinate `i` from `q` and apply the minimax inequality to `projBlock`.
      rw [sum_simplexPi_resample q i (fun xy ↦
          if i ∈ (simOuterAux xy T Cslib.BitString.PartialAssignment.empty).queries z
          then (1 : ℝ) else 0),
        sum_simplexPi_resample q i (fun xy ↦ (blockCost T i (embedInput xy z) : ℝ)),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun xy _ ↦ ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Q.weights_nonneg xy)
      set t_i : DecisionTree κ S := projBlock xy z i T
      have hq_ti := hq t_i
      have hleft :
          (∑ a : SabotagePair g, q.weights a *
              if i ∈ (simOuterAux (Function.update xy i a) T
                Cslib.BitString.PartialAssignment.empty).queries z then (1 : ℝ) else 0) =
            ∑ a : SabotagePair g,
              q.weights a * if Distinguishes t_i a.1.1 a.1.2 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        have hiff := mem_queries_simOuterAux_iff_distinguishes (Function.update xy i a) T
          Cslib.BitString.PartialAssignment.empty
          (Cslib.BitString.PartialAssignment.agrees_empty z) (i := i) rfl
        rw [projBlock_update_self, Function.update_self] at hiff
        by_cases hd : Distinguishes t_i a.1.1 a.1.2
        · rw [ite_eq_left hd, ite_eq_left (hiff.mpr hd)]
        · rw [ite_eq_right hd, ite_eq_right (mt hiff.mp hd)]
      have hright :
          (∑ a : SabotagePair g, q.weights a * (sabotageCost t_i a.1.1 a.1.2 : ℝ)) ≤
            ∑ a : SabotagePair g,
              q.weights a * (blockCost T i (embedInput (Function.update xy i a) z) : ℝ) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (q.weights_nonneg a)
        have hle := sabotageCost_projBlock_le_blockCost (Function.update xy i a) z i T
        rw [projBlock_update_self, Function.update_self] at hle
        exact_mod_cast hle
      rw [hleft]
      exact hq_ti.trans hright
    rw [hexp_ν, Finsupp.sum, Finset.mul_sum]
    calc ∑ T ∈ μ.weights.support, lam * (μ.weights T * ∑ xy : ι → SabotagePair g,
              Q.weights xy *
                ((simOuterAux xy T Cslib.BitString.PartialAssignment.empty).cost z : ℝ))
        ≤ ∑ T ∈ μ.weights.support, μ.weights T * ∑ xy : ι → SabotagePair g,
              Q.weights xy * (T.cost (embedInput xy z) : ℝ) := by
            refine Finset.sum_le_sum fun T _ ↦ ?_
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (htree T) (μ.weights_nonneg T)
      _ = ∑ xy : ι → SabotagePair g, Q.weights xy * μ.expectedCost (embedInput xy z) := by
            simp only [RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun xy _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring
      _ ≤ ∑ xy : ι → SabotagePair g, Q.weights xy * C :=
            Finset.sum_le_sum fun xy _ ↦
              mul_le_mul_of_nonneg_left (hC (embedInput xy z)) (Q.weights_nonneg xy)
      _ = C := by rw [← Finset.sum_mul, Q.total_of_fintype, one_mul]

/-- Ben-David–Kothari composition theorem for expected randomized query complexity of any total
relation `f : (ι → Bool) → S → Prop`:
`R̄_ε(f) · RS_E(g) ≤ R̄_ε(f ∘ g^n)`. -/
theorem relExpectedRandomizedComplexity_mul_sabotage_le {ι κ S : Type*} [Finite ι] [Finite κ]
    (ε : ℝ≥0) (f : (ι → Bool) → S → Prop)
    (hf : ∀ z, ∃ s, f z s) (g : (κ → Bool) → Bool) :
    relExpectedRandomizedComplexity ε f * expectedSabotageComplexity g ≤
      relExpectedRandomizedComplexity ε (composeRel f g) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hf_ne : {c | 0 ≤ c ∧ ∃ ν : RandomizedDecisionTree ι S,
      (∀ z, StdSimplex.errorProb (fun t : DecisionTree ι S ↦ f z (t.eval z)) ν ≤ ε) ∧
        ∀ z, ν.expectedCost z ≤ c}.Nonempty := by
    choose s hs using hf
    obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes s
    refine ⟨t.depth, Nat.cast_nonneg _, StdSimplex.single t, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [StdSimplex.errorProb_single_of_pos (Acc := fun t : DecisionTree ι S ↦ f z (t.eval z))
        (by rw [ht z]; exact hs z)]
      exact ε.coe_nonneg
    · rw [RandomizedDecisionTree.expectedCost_single]
      exact_mod_cast t.cost_le_depth z
  have hfg_ne : {c | 0 ≤ c ∧ ∃ μ : RandomizedDecisionTree (ι × κ) S,
      (∀ X, StdSimplex.errorProb (fun T : DecisionTree (ι × κ) S ↦
        composeRel f g X (T.eval X)) μ ≤ ε) ∧
        ∀ X, μ.expectedCost X ≤ c}.Nonempty := by
    choose s hs using hf
    obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes (fun X : ι × κ → Bool ↦
      s (fun i ↦ g fun j ↦ X (i, j)))
    refine ⟨t.depth, Nat.cast_nonneg _, StdSimplex.single t, fun X ↦ ?_, fun X ↦ ?_⟩
    · rw [StdSimplex.errorProb_single_of_pos
        (Acc := fun T : DecisionTree (ι × κ) S ↦ composeRel f g X (T.eval X))
        (by rw [ht X]; exact hs _)]
      exact ε.coe_nonneg
    · rw [RandomizedDecisionTree.expectedCost_single]
      exact_mod_cast t.cost_le_depth X
  have hf_nn : 0 ≤ relExpectedRandomizedComplexity ε f := le_csInf hf_ne fun _ h ↦ h.1
  have hfg_nn : 0 ≤ relExpectedRandomizedComplexity ε (composeRel f g) :=
    le_csInf hfg_ne fun _ h ↦ h.1
  rcases eq_or_lt_of_le (expectedSabotageComplexity_nonneg g) with hrs0 | hrs_pos
  · rw [← hrs0, mul_zero]; exact hfg_nn
  · refine le_csInf hfg_ne ?_
    rintro C ⟨hC0, μ, hμ, hμC⟩
    have hfor (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam < expectedSabotageComplexity g) :
        relExpectedRandomizedComplexity ε f * lam ≤ C := by
      obtain ⟨ν, hν, hνcost⟩ := exists_outer_tree_of_composed hlam0.le hlam hμ hμC
      have hle : relExpectedRandomizedComplexity ε f ≤ C / lam :=
        csInf_le ⟨0, fun _ h ↦ h.1⟩
          ⟨div_nonneg hC0 hlam0.le, ν, hν, fun z ↦ (le_div_iff₀ hlam0).mpr (by linarith [hνcost z])⟩
      exact (le_div_iff₀ hlam0).mp hle
    by_contra hgt
    push Not at hgt
    have hf_pos : 0 < relExpectedRandomizedComplexity ε f := by
      by_contra h0
      have : relExpectedRandomizedComplexity ε f = 0 := le_antisymm (not_lt.mp h0) hf_nn
      rw [this, zero_mul] at hgt
      linarith
    have hlt_rs : C / relExpectedRandomizedComplexity ε f < expectedSabotageComplexity g :=
      (div_lt_iff₀ hf_pos).mpr (by linarith)
    set lam := max (expectedSabotageComplexity g / 2)
      ((C / relExpectedRandomizedComplexity ε f + expectedSabotageComplexity g) / 2)
    have hlam0 : 0 < lam := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hlam_lt : lam < expectedSabotageComplexity g := max_lt (by linarith) (by linarith)
    have hlam_gt : C / relExpectedRandomizedComplexity ε f < lam :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbound := hfor lam hlam0 hlam_lt
    have hmul_gt : C < relExpectedRandomizedComplexity ε f * lam := by
      have := (div_lt_iff₀ hf_pos).mp hlam_gt
      linarith
    linarith

/-- Truncation error bound for a randomized decision tree solving a relation `f`:
truncating every tree in `ν` at depth `k` adds error at most `ν.expectedCost z / (k + 1)`. -/
private theorem errorProb_truncate_relation_le {ι S : Type*} (default : S)
    (f : (ι → Bool) → S → Prop) (ν : RandomizedDecisionTree ι S) (k : ℕ) (z : ι → Bool) :
    StdSimplex.errorProb (fun t : DecisionTree ι S ↦ f z (t.eval z))
        (ν.map (truncate default k)) ≤
      StdSimplex.errorProb (fun t : DecisionTree ι S ↦ f z (t.eval z)) ν +
        ν.expectedCost z / ((k + 1 : ℕ) : ℝ) := by
  classical
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [StdSimplex.errorProb_eq_sum, StdSimplex.errorProb_eq_sum,
    RandomizedDecisionTree.expectedCost_eq_sum, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hw := ν.weights_nonneg t
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw
  by_cases hok : f z ((truncate default k t).eval z)
  · rw [ite_eq_left hok]
    exact add_nonneg (by split_ifs <;> norm_num) (div_nonneg (Nat.cast_nonneg _) hkpos.le)
  · rw [ite_eq_right hok]
    by_cases hok_orig : f z (t.eval z)
    · rw [ite_eq_left hok_orig, zero_add]
      have hgt : k + 1 ≤ t.cost z := by
        by_contra hle
        push Not at hle
        exact hok
          ((eval_truncate_of_cost_le default (k := k) (t := t) (x := z) (by omega)).symm ▸
            hok_orig)
      exact (one_le_div hkpos).mpr (by exact_mod_cast hgt)
    · rw [ite_eq_right hok_orig]
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (t.cost z)) hkpos.le]

/-- Ben-David–Kothari composition theorem for worst-case randomized query complexity of any total
relation `f` with an error gap `0 ≤ ε < ε'`:
`(ε' - ε) · R_{ε'}(f) · RS_E(g) ≤ R_ε(f ∘ g^n)`. -/
theorem relRandomizedComplexity_mul_sabotage_le {ι κ S : Type*} [Finite ι] [Finite κ]
    {ε ε' : ℝ≥0} (hε : (ε : ℝ) < (ε' : ℝ))
    (f : (ι → Bool) → S → Prop) (hf : ∀ z, ∃ s, f z s) (g : (κ → Bool) → Bool) :
    ((ε' : ℝ) - (ε : ℝ)) * (relRandomizedComplexity ε' f : ℝ) * expectedSabotageComplexity g ≤
      (relRandomizedComplexity ε (composeRel f g) : ℝ) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hgap : 0 < (ε' : ℝ) - (ε : ℝ) := sub_pos.mpr hε
  obtain ⟨s₀, _⟩ := hf (fun _ ↦ false)
  rcases eq_or_lt_of_le (expectedSabotageComplexity_nonneg g) with hrs0 | hrs_pos
  · rw [← hrs0, mul_zero]; exact Nat.cast_nonneg _
  · choose s hs using hf
    have hex_fg : ∃ T : DecisionTree (ι × κ) S,
        ∀ X, composeRel f g X (T.eval X) := by
      obtain ⟨T, hT, -⟩ :=
        DecisionTree.exists_computes (fun X : ι × κ → Bool ↦ s (fun i ↦ g fun j ↦ X (i, j)))
      exact ⟨T, fun X ↦ by rw [hT X]; exact hs _⟩
    obtain ⟨μ, hμ, hμd⟩ := RandomizedCost.exists_simplexComplexity_eq
      (C := DecisionTree.randomizedCost (ι × κ) S) (ε := ε) hex_fg
    have hμC (X : ι × κ → Bool) :
        RandomizedDecisionTree.expectedCost μ X ≤
          (relRandomizedComplexity ε (composeRel f g) : ℝ) := by
      rw [relRandomizedComplexity_eq, ← hμd, RandomizedDecisionTree.expectedCost_eq_sum]
      exact StdSimplex.sum_mul_le_of_forall_le fun T hT ↦ by
        exact_mod_cast (T.cost_le_depth X).trans (StdSimplex.le_maxCost hT)
    have hfor (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam < expectedSabotageComplexity g) :
        ((ε' : ℝ) - (ε : ℝ)) * (relRandomizedComplexity ε' f : ℝ) * lam ≤
          (relRandomizedComplexity ε (composeRel f g) : ℝ) := by
      obtain ⟨ν, hν, hνcost⟩ := exists_outer_tree_of_composed hlam0.le hlam hμ hμC
      set B : ℝ := (relRandomizedComplexity ε (composeRel f g) : ℝ) / lam
      have hB0 : 0 ≤ B := div_nonneg (Nat.cast_nonneg _) hlam0.le
      set k : ℕ := Nat.floor (B / ((ε' : ℝ) - (ε : ℝ)))
      have hk_gt : B / ((ε' : ℝ) - (ε : ℝ)) < ((k + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (B / ((ε' : ℝ) - (ε : ℝ)))
      have hk_le : (k : ℝ) ≤ B / ((ε' : ℝ) - (ε : ℝ)) := Nat.floor_le (div_nonneg hB0 hgap.le)
      set ν' : RandomizedDecisionTree ι S := ν.map (truncate s₀ k)
      have hν'_err (z : ι → Bool) :
          StdSimplex.errorProb (fun t : DecisionTree ι S ↦ f z (t.eval z)) ν' ≤ (ε' : ℝ) := by
        have htr := errorProb_truncate_relation_le s₀ f ν k z
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hcost_le : ν.expectedCost z ≤ B := (le_div_iff₀ hlam0).mpr (by linarith [hνcost z])
        have hdiv_le : ν.expectedCost z / ((k + 1 : ℕ) : ℝ) ≤ (ε' : ℝ) - (ε : ℝ) := by
          rw [div_le_iff₀ hkpos]
          have hBlt : B < ((k + 1 : ℕ) : ℝ) * ((ε' : ℝ) - (ε : ℝ)) := (div_lt_iff₀ hgap).mp hk_gt
          linarith
        linarith [hν z]
      have hν'_depth : ν'.maxCost DecisionTree.depth ≤ k := by
        refine StdSimplex.maxCost_le_iff.mpr fun t ht ↦ ?_
        obtain ⟨u, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
        exact depth_truncate_le s₀ k u
      have hr_le : relRandomizedComplexity ε' f ≤ k :=
        (RandomizedCost.simplexComplexity_le_maxCost hν'_err).trans hν'_depth
      have hr_cast : (relRandomizedComplexity ε' f : ℝ) ≤ B / ((ε' : ℝ) - (ε : ℝ)) :=
        (Nat.cast_le.mpr hr_le).trans hk_le
      have h1 : (relRandomizedComplexity ε' f : ℝ) * ((ε' : ℝ) - (ε : ℝ)) ≤ B :=
        (le_div_iff₀ hgap).mp hr_cast
      have h2 := (le_div_iff₀ hlam0).mp h1
      linarith
    by_contra hgt
    push Not at hgt
    set A := ((ε' : ℝ) - (ε : ℝ)) * (relRandomizedComplexity ε' f : ℝ)
    have hA_pos : 0 < A := by
      by_contra h0
      have hA_le : A ≤ 0 := not_lt.mp h0
      have hA_nn : 0 ≤ A := mul_nonneg hgap.le (Nat.cast_nonneg _)
      have : A = 0 := le_antisymm hA_le hA_nn
      rw [this, zero_mul] at hgt
      linarith [Nat.cast_nonneg (α := ℝ) (relRandomizedComplexity ε (composeRel f g))]
    set R := (relRandomizedComplexity ε (composeRel f g) : ℝ)
    have hlt_rs : R / A < expectedSabotageComplexity g := (div_lt_iff₀ hA_pos).mpr (by linarith)
    set lam := max (expectedSabotageComplexity g / 2) ((R / A + expectedSabotageComplexity g) / 2)
    have hlam0 : 0 < lam := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hlam_lt : lam < expectedSabotageComplexity g := max_lt (by linarith) (by linarith)
    have hlam_gt : R / A < lam := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbound := hfor lam hlam0 hlam_lt
    have hmul_gt : R < A * lam := by
      have := (div_lt_iff₀ hA_pos).mp hlam_gt
      linarith
    linarith

/-! ### Part 4: Error Amplification for General Functions and Repaired Corollary `cor:toth1` -/

/-- Strict-majority aggregator on `Fin 49 → S`: outputs the unique value appearing at least `25`
times if one exists, and `v 0` otherwise. -/
private noncomputable def strictMajority49 {S : Type*} [DecidableEq S] (v : Fin 49 → S) : S := by
  classical
  exact if h : ∃ s : S, 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ v j = s).card then
    Classical.choose h
  else
    v 0

private theorem strictMajority49_eq_of_lt {S : Type*} [DecidableEq S] (v : Fin 49 → S) (s₀ : S)
    (hbad : (Finset.univ.filter fun j : Fin 49 ↦ v j ≠ s₀).card < 25) :
    strictMajority49 v = s₀ := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 49)))
    (fun j ↦ v j = s₀)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hbad' : (Finset.univ.filter fun j : Fin 49 ↦ ¬ v j = s₀).card < 25 := hbad
  have hgood : 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ v j = s₀).card := by omega
  have hex : ∃ s : S, 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ v j = s).card := ⟨s₀, hgood⟩
  unfold strictMajority49
  rw [dite_eq_left hex]
  set s := Classical.choose hex
  have hs : 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ v j = s).card := Classical.choose_spec hex
  by_contra hne
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin 49 ↦ v j = s)
      (Finset.univ.filter fun j : Fin 49 ↦ v j = s₀) := by
    refine Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hcard_le :
      (Finset.univ.filter fun j : Fin 49 ↦ v j = s).card +
        (Finset.univ.filter fun j : Fin 49 ↦ v j = s₀).card ≤ 49 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 49)
  omega

/-- Chebyshev tail bound via the Efron–Stein inequality (`Poincare.lean`): for `49` independent
Bernoulli(`p`) bits with `p ≤ 1 / 3`, the probability of at least `25` ones is at most `1 / 6`. -/
private theorem chebyshev_49_le_one_sixth {p : ℝ} (hp0 : 0 ≤ p) (hp13 : p ≤ 1 / 3) :
    let P : ProductDist (Fin 49) :=
      { prob := fun _ ↦ p, prob_nonneg := fun _ ↦ hp0, prob_le_one := fun _ ↦ by linarith }
    P.probEvent (fun b ↦ 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ b j = true).card) ≤ 1 / 6 := by
  intro P
  let F : (Fin 49 → Bool) → ℝ := fun b ↦ ∑ j : Fin 49, if b j then (1 : ℝ) else 0
  have hF_eq (b : Fin 49 → Bool) :
      F b = ((Finset.univ.filter fun j : Fin 49 ↦ b j = true).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [F, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hmean : P.expect F = 49 * p := by
    have hcoord (j : Fin 49) : P.expect (fun b ↦ if b j then (1 : ℝ) else 0) = p := by
      let ρj : Cslib.BitString.PartialAssignment (Fin 49) :=
        Function.update Cslib.BitString.PartialAssignment.empty j (some true)
      have := P.probEvent_agrees ρj
      have hprob : P.probEvent (fun b ↦ b j = true) = p := by
        have hagr (b : Fin 49 → Bool) : ρj.Agrees b ↔ b j = true := by
          rw [Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none
            (ρ := Cslib.BitString.PartialAssignment.empty) rfl true b]
          simp [Cslib.BitString.PartialAssignment.agrees_empty]
        have h1 : P.probEvent (fun b ↦ b j = true) = P.probEvent ρj.Agrees := by
          rw [ProductDist.probEvent_eq_sum, ProductDist.probEvent_eq_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by simp [hagr]
        rw [h1, this]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        rw [Finset.prod_eq_one (fun i hi ↦ ?_), mul_one]
        · simp [ρj, ProductDist.coordWeight_true, P]
        · have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [ρj, Function.update_of_ne hij]
      simpa [ProductDist.probEvent_eq_expect] using hprob
    rw [show F = fun b ↦ ∑ j : Fin 49, if b j then (1 : ℝ) else 0 from rfl, P.expect_sum]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hdiff (b : Fin 49 → Bool) (j : Fin 49) :
      F (Function.update b j true) - F (Function.update b j false) = 1 := by
    simp only [F, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Function.update_of_ne hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hvar : P.variance F ≤ 49 * p * (1 - p) := by
    have h1 := P.variance_le_sum_coord_sq F
    simp_rw [hdiff, one_pow, P.expect_const, mul_one] at h1
    simpa [P, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using h1
  have hvar_le : P.variance F ≤ 98 / 9 := by
    have hquad : p * (1 - p) ≤ 2 / 9 := by nlinarith
    linarith
  have hmarkov :
      (676 / 9 : ℝ) *
          P.probEvent (fun b ↦ 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ b j = true).card) ≤
        P.variance F := by
    rw [ProductDist.probEvent_eq_expect, ProductDist.variance_eq_expect, ← P.expect_const_mul]
    refine P.expect_mono fun b ↦ ?_
    by_cases hge : 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ b j = true).card
    · rw [ite_eq_left hge, mul_one]
      have hFb : (25 : ℝ) ≤ F b := by rw [hF_eq]; exact_mod_cast hge
      rw [hmean]
      nlinarith
    · rw [ite_eq_right hge, mul_zero]
      exact sq_nonneg _
  linarith

/-- Pushing `simplexIID μ k` through a Boolean indicator yields the constant-`p` product
distribution `ProductDist (Fin k)`. -/
private theorem simplexIID_indicator_eq_productDist {α : Type*} (μ : StdSimplex ℝ α)
    (P : α → Bool) (k : ℕ) (E : (Fin k → Bool) → Prop) [DecidablePred E] :
    let p : ℝ := μ.weights.sum fun a w ↦ w * if P a then 1 else 0
    have hp0 : 0 ≤ p :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (μ.weights_nonneg a) (by split_ifs <;> norm_num)
    have hp1 : p ≤ 1 := by
      have h := StdSimplex.sum_mul_le_of_forall_le (μ := μ)
        (g := fun a ↦ if P a then (1 : ℝ) else 0) (c := 1) (fun a _ ↦ by split_ifs <;> norm_num)
      exact h
    let Q : ProductDist (Fin k) :=
      { prob := fun _ ↦ p, prob_nonneg := fun _ ↦ hp0, prob_le_one := fun _ ↦ hp1 }
    ((simplexIID μ k).weights.sum fun v w ↦ w * if E (fun j ↦ P (v j)) then (1 : ℝ) else 0) =
      Q.probEvent E := by
  intro p hp0 hp1 Q
  have hsum_ind (v : Fin k → α) :
      (if E (fun j ↦ P (v j)) then (1 : ℝ) else 0) =
        ∑ b : Fin k → Bool,
          (if E b then (1 : ℝ) else 0) * ∏ j : Fin k, if P (v j) = b j then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (fun j ↦ P (v j))]
    · simp
    · intro b _ hb
      have hex : ∃ j : Fin k, P (v j) ≠ b j := by
        by_contra hall
        push Not at hall
        exact hb (funext fun j ↦ (hall j).symm)
      obtain ⟨j, hj⟩ := hex
      have hzero : (∏ j' : Fin k, if P (v j') = b j' then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (f := fun j' : Fin k ↦ if P (v j') = b j' then (1 : ℝ) else 0)
          (Finset.mem_univ j) (ite_eq_right hj)
      rw [hzero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hsum_ind]
  rw [Finsupp.sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [ProductDist.probEvent_eq_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hpull :
      (∑ v ∈ (simplexIID μ k).weights.support,
          (simplexIID μ k).weights v *
            ((if E b then (1 : ℝ) else 0) *
              ∏ j : Fin k, if P (v j) = b j then (1 : ℝ) else 0)) =
        (if E b then (1 : ℝ) else 0) *
          ((simplexIID μ k).weights.sum fun v w ↦
            w * ∏ j : Fin k, if P (v j) = b j then (1 : ℝ) else 0) := by
    rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hpull]
  have hprod :
      ((simplexIID μ k).weights.sum fun v w ↦
          w * ∏ j : Fin k, if P (v j) = b j then (1 : ℝ) else 0) =
        Q.weight b := by
    have hrec : ∀ (n : ℕ) (b : Fin n → Bool),
        ((simplexIID μ n).weights.sum fun v w ↦
            w * ∏ j : Fin n, if P (v j) = b j then (1 : ℝ) else 0) =
          ∏ j : Fin n, if b j then p else 1 - p := by
      intro n
      induction n with
      | zero =>
        intro b
        simp only [simplexIID_zero, StdSimplex.weights_single, Finset.univ_eq_empty,
          Finset.prod_empty, mul_one]
        exact Finsupp.sum_single_index rfl
      | succ n ih =>
        intro b
        rw [simplexIID_succ, StdSimplex.weights_map,
          Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          sum_simplexProd]
        have hstep (a : α) (wa : ℝ) :
            ((simplexIID μ n).weights.sum fun r wr ↦
              wa * wr * ∏ j : Fin (n + 1),
                if P ((Fin.cons a r : Fin (n + 1) → α) j) = b j then (1 : ℝ) else 0) =
            (wa * if P a = b 0 then (1 : ℝ) else 0) *
              ((simplexIID μ n).weights.sum fun r wr ↦
                wr * ∏ j : Fin n, if P (r j) = b j.succ then (1 : ℝ) else 0) := by
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        simp_rw [hstep, ih (fun j ↦ b j.succ)]
        rw [Finsupp.sum, ← Finset.sum_mul, Fin.prod_univ_succ]
        congr 1
        cases hb0 : b 0 with
        | true =>
          simp only [↓reduceIte, p, Finsupp.sum]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, p, Finsupp.sum]
          have htot : ∑ a ∈ μ.weights.support, μ.weights a = 1 := μ.total
          have hsum :
              (∑ a ∈ μ.weights.support, μ.weights a * if P a = false then (1 : ℝ) else 0) +
                (∑ a ∈ μ.weights.support, μ.weights a * if P a then (1 : ℝ) else 0) = 1 := by
            rw [← Finset.sum_add_distrib]
            conv_rhs => rw [← htot]
            refine Finset.sum_congr rfl fun a _ ↦ by cases P a <;> simp
          linarith
    rw [hrec k b, ProductDist.weight_eq_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases b j <;> simp [ProductDist.coordWeight_false, ProductDist.coordWeight_true, Q]
  rw [hprod]
  split_ifs <;> ring

/-- Error amplification from `1 / 3` to `1 / 6` for any total function `h : (ι → Bool) → S`
with arbitrary output type `S`: `R_{1/6}(h) ≤ 49 · R_{1/3}(h)`. -/
theorem randomizedComplexity_one_sixth_le_49_mul_one_third {ι S : Type*} [Finite ι]
    (h : (ι → Bool) → S) :
    Cslib.QueryComplexity.randomizedComplexity (1 / 6) h ≤
      49 * Cslib.QueryComplexity.randomizedComplexity (1 / 3) h := by
  classical
  obtain ⟨μ, hμ, hμd⟩ :=
    Cslib.QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := (1 / 3 : ℝ≥0)) h
  set μ49 : RandomizedDecisionTree ι S :=
    (simplexIID μ 49).map fun ts ↦ (DecisionTree.seqFin ts).map strictMajority49
  have hdepth : μ49.depth ≤ 49 * μ.depth := by
    refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht ↦ ?_
    obtain ⟨ts, hts, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    rw [DecisionTree.depth_map]
    exact DecisionTree.depth_seqFin_le ts fun j ↦
      RandomizedDecisionTree.depth_le_depth (mem_support_simplexIID hts j)
  have hcomp : μ49.Computes ((1 / 6 : ℝ≥0) : ℝ) h := by
    intro x
    let P : DecisionTree ι S → Bool := fun t ↦ decide (t.eval x ≠ h x)
    set p : ℝ := μ.weights.sum fun t w ↦ w * if P t then 1 else 0
    have hp_eq : p = μ.errorProb h x := by
      rw [RandomizedDecisionTree.errorProb_eq_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases heq : t.eval x = h x <;> simp [P, heq]
    have hp0 : 0 ≤ p := hp_eq ▸ RandomizedDecisionTree.errorProb_nonneg
    have hp13 : p ≤ 1 / 3 := by
      have := hμ x
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at this
      linarith
    have hstep1 :
        μ49.errorProb h x ≤
          (simplexIID μ 49).weights.sum fun ts w ↦
            w * if 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ P (ts j) = true).card
              then (1 : ℝ) else 0 := by
      rw [RandomizedDecisionTree.errorProb_eq_sum, StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum, Finsupp.sum]
      refine Finset.sum_le_sum fun ts _ ↦
        mul_le_mul_of_nonneg_left ?_ ((simplexIID μ 49).weights_nonneg ts)
      by_cases hge : 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ P (ts j) = true).card
      · rw [ite_eq_left hge]
        split_ifs <;> norm_num
      · rw [ite_eq_right hge]
        have hlt : (Finset.univ.filter fun j : Fin 49 ↦ (ts j).eval x ≠ h x).card < 25 := by
          have heqf : (Finset.univ.filter fun j : Fin 49 ↦ P (ts j) = true) =
              (Finset.univ.filter fun j : Fin 49 ↦ (ts j).eval x ≠ h x) := by
            ext j; simp [P]
          rw [heqf] at hge
          omega
        have hev : ((DecisionTree.seqFin ts).map strictMajority49).eval x = h x := by
          rw [DecisionTree.eval_map, DecisionTree.eval_seqFin]
          exact strictMajority49_eq_of_lt (fun j ↦ (ts j).eval x) (h x) hlt
        rw [ite_eq_left hev]
    have hstep2 := simplexIID_indicator_eq_productDist μ P 49
      (fun b ↦ 25 ≤ (Finset.univ.filter fun j : Fin 49 ↦ b j = true).card)
    have hcheb := chebyshev_49_le_one_sixth hp0 hp13
    have hcoe : ((1 / 6 : ℝ≥0) : ℝ) = 1 / 6 := by norm_num
    rw [hcoe]
    exact hstep1.trans (hstep2.trans_le hcheb)
  exact (Cslib.QueryComplexity.randomizedComplexity_le_depth hcomp).trans
    (hdepth.trans (by rw [hμd]))

/-- Ben-David–Kothari worst-case composition theorem for any total function `f : (ι → Bool) → S`
with arbitrary output type `S`:
`R_{1/3}(f) · RS_E(g) ≤ 294 · R_{1/3}(f ∘ g^n)`. -/
theorem funRandomizedComplexity_mul_sabotage_le {ι κ S : Type*} [Finite ι] [Finite κ]
    (f : (ι → Bool) → S) (g : (κ → Bool) → Bool) :
    (Cslib.QueryComplexity.randomizedComplexity (1 / 3) f : ℝ) * expectedSabotageComplexity g ≤
      294 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (composeFun f g) : ℝ) := by
  have hcomp := relRandomizedComplexity_mul_sabotage_le (ε := (1 / 6 : ℝ≥0)) (ε' := (1 / 3 : ℝ≥0))
    (by norm_num) (fun z s ↦ s = f z) (fun z ↦ ⟨f z, rfl⟩) g
  have hrel_f : relRandomizedComplexity (1 / 3) (fun z s ↦ s = f z) =
      Cslib.QueryComplexity.randomizedComplexity (1 / 3) f := rfl
  have hrel_fg : relRandomizedComplexity (1 / 6) (composeRel (fun z s ↦ s = f z) g) =
      Cslib.QueryComplexity.randomizedComplexity (1 / 6) (composeFun f g) := rfl
  rw [hrel_f, hrel_fg] at hcomp
  have hamp : (Cslib.QueryComplexity.randomizedComplexity (1 / 6) (composeFun f g) : ℝ) ≤
      49 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (composeFun f g) : ℝ) := by
    exact_mod_cast randomizedComplexity_one_sixth_le_49_mul_one_third (composeFun f g)
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hcomp
  linarith

private theorem prodDistributionalComplexity_div_log_le_135_mul_expectedSabotage {κ : Type*}
    [Fintype κ] [DecidableEq κ] (g : (κ → Bool) → Bool) :
    (prodDistributionalComplexityDefault g : ℝ) /
        Real.log ((prodDistributionalComplexityDefault g : ℝ) + 2) ≤
      135 * expectedSabotageComplexity g := by
  have h1 := prodDistributionalComplexity_div_log_le_sabotageComplexity g
  have h2 := sabotageComplexity_le_div_expectedSabotageComplexity (ε := (1 / 3 : ℝ≥0))
    (by norm_num) g
  have h2' : (sabotageComplexityDefault g : ℝ) ≤ 3 * expectedSabotageComplexity g := by
    rw [sabotageComplexityDefault_eq]
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h2
    linarith
  linarith

/-- Sharp repaired Corollary `cor:toth1` for arbitrary total functions `f : (ι → Bool) → S`:
`R(f ∘ g^n) = Ω̃(R(f) · D^prod(g))`, with explicit constant `39690`. -/
theorem cor_toth1_for_functions {ι κ S : Type*} [Finite ι]
    [Fintype κ] [DecidableEq κ] (f : (ι → Bool) → S) (g : (κ → Bool) → Bool) :
    (Cslib.QueryComplexity.randomizedComplexity (1 / 3) f : ℝ) *
        ((prodDistributionalComplexityDefault g : ℝ) /
          Real.log ((prodDistributionalComplexityDefault g : ℝ) + 2)) ≤
      39690 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (composeFun f g) : ℝ) := by
  have hd_le := prodDistributionalComplexity_div_log_le_135_mul_expectedSabotage g
  have h3 := funRandomizedComplexity_mul_sabotage_le f g
  have hRf_nn : 0 ≤ (Cslib.QueryComplexity.randomizedComplexity (1 / 3) f : ℝ) :=
    Nat.cast_nonneg _
  calc (Cslib.QueryComplexity.randomizedComplexity (1 / 3) f : ℝ) *
        ((prodDistributionalComplexityDefault g : ℝ) /
          Real.log ((prodDistributionalComplexityDefault g : ℝ) + 2))
      ≤ (Cslib.QueryComplexity.randomizedComplexity (1 / 3) f : ℝ) *
          (135 * expectedSabotageComplexity g) :=
        mul_le_mul_of_nonneg_left hd_le hRf_nn
    _ = 135 * ((Cslib.QueryComplexity.randomizedComplexity (1 / 3) f : ℝ) *
          expectedSabotageComplexity g) := by ring
    _ ≤ 135 * (294 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (composeFun f g) : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 39690 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (composeFun f g) : ℝ) := by
        ring

/-- Sharp repaired Corollary `cor:toth1` for arbitrary total relations under expected query cost:
`R̄_ε(f ∘ g^n) = Ω̃(R̄_ε(f) · D^prod(g))`. -/
theorem cor_toth1_for_relations_expected {ι κ S : Type*} [Finite ι]
    [Fintype κ] [DecidableEq κ] (ε : ℝ≥0) (f : (ι → Bool) → S → Prop)
    (hf : ∀ z, ∃ s, f z s) (g : (κ → Bool) → Bool) :
    relExpectedRandomizedComplexity ε f *
        ((prodDistributionalComplexityDefault g : ℝ) /
          Real.log ((prodDistributionalComplexityDefault g : ℝ) + 2)) ≤
      135 * relExpectedRandomizedComplexity ε (composeRel f g) := by
  let _ := Fintype.ofFinite ι
  have hd_le := prodDistributionalComplexity_div_log_le_135_mul_expectedSabotage g
  have h3 := relExpectedRandomizedComplexity_mul_sabotage_le ε f hf g
  have hf_ne : {c | 0 ≤ c ∧ ∃ ν : RandomizedDecisionTree ι S,
      (∀ z, StdSimplex.errorProb (fun t : DecisionTree ι S ↦ f z (t.eval z)) ν ≤ ε) ∧
        ∀ z, ν.expectedCost z ≤ c}.Nonempty := by
    choose s hs using hf
    obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes s
    refine ⟨t.depth, Nat.cast_nonneg _, StdSimplex.single t, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [StdSimplex.errorProb_single_of_pos (Acc := fun t : DecisionTree ι S ↦ f z (t.eval z))
        (by rw [ht z]; exact hs z)]
      exact ε.coe_nonneg
    · rw [RandomizedDecisionTree.expectedCost_single]
      exact_mod_cast t.cost_le_depth z
  have hf_nn : 0 ≤ relExpectedRandomizedComplexity ε f := le_csInf hf_ne fun _ h ↦ h.1
  calc relExpectedRandomizedComplexity ε f *
        ((prodDistributionalComplexityDefault g : ℝ) /
          Real.log ((prodDistributionalComplexityDefault g : ℝ) + 2))
      ≤ relExpectedRandomizedComplexity ε f * (135 * expectedSabotageComplexity g) :=
        mul_le_mul_of_nonneg_left hd_le hf_nn
    _ = 135 * (relExpectedRandomizedComplexity ε f * expectedSabotageComplexity g) := by ring
    _ ≤ 135 * relExpectedRandomizedComplexity ε (composeRel f g) := by linarith

/-- Sharp repaired Corollary `cor:toth1` for arbitrary total relations under worst-case depth with
any error gap `0 ≤ ε < ε'`. -/
theorem cor_toth1_for_relations_error_gap {ι κ S : Type*} [Finite ι]
    [Fintype κ] [DecidableEq κ] {ε ε' : ℝ≥0} (hε : (ε : ℝ) < (ε' : ℝ))
    (f : (ι → Bool) → S → Prop) (hf : ∀ z, ∃ s, f z s) (g : (κ → Bool) → Bool) :
    ((ε' : ℝ) - (ε : ℝ)) * (relRandomizedComplexity ε' f : ℝ) *
        ((prodDistributionalComplexityDefault g : ℝ) /
          Real.log ((prodDistributionalComplexityDefault g : ℝ) + 2)) ≤
      135 * (relRandomizedComplexity ε (composeRel f g) : ℝ) := by
  have hd_le := prodDistributionalComplexity_div_log_le_135_mul_expectedSabotage g
  have h3 := relRandomizedComplexity_mul_sabotage_le hε f hf g
  have hcoef_nn : 0 ≤ ((ε' : ℝ) - (ε : ℝ)) * (relRandomizedComplexity ε' f : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hε.le) (Nat.cast_nonneg _)
  calc ((ε' : ℝ) - (ε : ℝ)) * (relRandomizedComplexity ε' f : ℝ) *
        ((prodDistributionalComplexityDefault g : ℝ) /
          Real.log ((prodDistributionalComplexityDefault g : ℝ) + 2))
      ≤ ((ε' : ℝ) - (ε : ℝ)) * (relRandomizedComplexity ε' f : ℝ) *
          (135 * expectedSabotageComplexity g) :=
        mul_le_mul_of_nonneg_left hd_le hcoef_nn
    _ = 135 * (((ε' : ℝ) - (ε : ℝ)) * (relRandomizedComplexity ε' f : ℝ) *
          expectedSabotageComplexity g) := by ring
    _ ≤ 135 * (relRandomizedComplexity ε (composeRel f g) : ℝ) := by linarith

end Papers.arxiv_2401_15352
