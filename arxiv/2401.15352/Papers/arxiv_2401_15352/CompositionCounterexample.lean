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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Worst-Case Relation Composition (`cor:toth1`)

This module constructs an explicit infinite family of total relations `f` on `Fin n → Bool` (with
`n = O(log m)`) and inner Boolean functions `g = OR_m` showing that the literal worst-case
`R_{1/3}` statement of Corollary `cor:toth1` (`arXiv:2401.15352`, `main.tex:117-120`) fails for
arbitrary total relations: `R_{1/3}(f) = 1`, `R_{1/3}(f ∘ g^n) ≤ 1`, while `D^prod(g) > m / 4`.
See `Composition.lean` for the sharp repaired versions (total functions, expected query cost for
relations, and worst-case depth with an error gap for relations).
-/

public section

open scoped NNReal BigOperators
open Cslib Convexity Finset

namespace Papers.arxiv_2401_15352

/-! ### Part 5: Counterexample Refuting Literal Corollary `cor:toth1` for Arbitrary Relations -/

/-- The `m`-bit Boolean OR function. -/
@[expose] def orFun (m : ℕ) : (Fin m → Bool) → Bool :=
  fun x ↦ decide (∃ j : Fin m, x j = true)

/-- Product distributional lower bound for `orFun m`: `m / 4 < D^prod(OR_m)` for all `m ≥ 1`. -/
theorem div_four_lt_prodDistributionalComplexity_orFun {m : ℕ} (hm : 1 ≤ m) :
    m / 4 < prodDistributionalComplexityDefault (orFun m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set a : ℝ := (2 / 5 : ℝ) ^ ((1 : ℝ) / (m : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha_lt_one : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have ha_pow : a ^ m = 2 / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    simp [hm_ne]
  let p : ProductDist (Fin m) :=
    { prob := fun _ ↦ 1 - a
      prob_nonneg := fun _ ↦ by linarith
      prob_le_one := fun _ ↦ by linarith }
  have hp_dist : m / 4 < Cslib.QueryComplexity.distributionalComplexity (1 / 3) p.toStdSimplex
      (orFun m) := by
    by_contra hle
    push Not at hle
    obtain ⟨t, herr, hdepth⟩ :=
      Cslib.QueryComplexity.exists_distributionalError_le_depth_eq_distributionalComplexity
        (ε := (1 / 3 : ℝ≥0)) p.toStdSimplex (orFun m)
    have hd : t.depth ≤ m / 4 := hdepth.trans_le hle
    set x₀ : Fin m → Bool := fun _ ↦ false
    have hor0 : orFun m x₀ = false := by simp [orFun, x₀]
    have hw0 : p.weight x₀ = 2 / 5 := by
      rw [ProductDist.weight_eq_prod]
      simp [ProductDist.coordWeight_false, p, x₀, ha_pow]
    cases hb : t.eval x₀ with
    | true =>
      have hge : p.weight x₀ ≤ t.distributionalError p.toStdSimplex (orFun m) := by
        rw [DecisionTree.distributionalError_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
        have hterm : p.weight x₀ = p.toStdSimplex.weights x₀ *
            if t.eval x₀ = orFun m x₀ then (0 : ℝ) else 1 := by
          simp [hb, hor0]
        rw [hterm]
        exact Finset.single_le_sum
          (f := fun x ↦ p.toStdSimplex.weights x * if t.eval x = orFun m x then (0 : ℝ) else 1)
          (fun x _ ↦ mul_nonneg (p.toStdSimplex.weights_nonneg x) (by split_ifs <;> norm_num))
          (Finset.mem_univ x₀)
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at herr
      linarith
    | false =>
      set Q : Finset (Fin m) := t.queries x₀
      have hQ_card : Q.card ≤ m / 4 := (t.card_queries_le_depth x₀).trans hd
      let ρ : Cslib.BitString.PartialAssignment (Fin m) :=
        fun j ↦ if j ∈ Q then some false else none
      have hρ_mass : p.probEvent ρ.Agrees = a ^ Q.card := by
        rw [p.probEvent_agrees]
        trans (∏ j : Fin m, if j ∈ Q then a else 1)
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ Q
          · simp [ρ, hj, ProductDist.coordWeight_false, p]
          · simp [ρ, hj]
        · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2
          ext j
          simp
      have hge : p.probEvent ρ.Agrees - p.weight x₀ ≤
          t.distributionalError p.toStdSimplex (orFun m) := by
        rw [DecisionTree.distributionalError_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
        have hsub : p.probEvent ρ.Agrees - p.weight x₀ =
            ∑ x : Fin m → Bool, if ρ.Agrees x ∧ x ≠ x₀ then p.weight x else 0 := by
          rw [ProductDist.probEvent_eq_sum]
          have hx0_agr : ρ.Agrees x₀ := by
            intro j b hjb
            simp only [ρ] at hjb
            split_ifs at hjb
            cases hjb
            rfl
          have hsplit (x : Fin m → Bool) :
              (if ρ.Agrees x then p.weight x else 0) =
                (if ρ.Agrees x ∧ x ≠ x₀ then p.weight x else 0) +
                  if x = x₀ then p.weight x else 0 := by
            by_cases hx : x = x₀
            · subst hx; simp [hx0_agr]
            · by_cases ha : ρ.Agrees x <;> simp [hx, ha]
          simp_rw [hsplit]
          simp [Finset.sum_add_distrib]
        rw [hsub]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx : ρ.Agrees x ∧ x ≠ x₀
        · rw [ite_eq_left hx]
          have heval : t.eval x = false := by
            rw [← hb]
            refine t.eval_eq_of_forall_mem_queries fun j hj ↦ ?_
            exact hx.1 j false (by change j ∈ Q at hj; simp [ρ, hj])
          have horx : orFun m x = true := by
            simp only [orFun, decide_eq_true_eq]
            by_contra hall
            push Not at hall
            exact hx.2 (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
          simp [heval, horx]
        · rw [ite_eq_right hx]
          exact mul_nonneg (p.toStdSimplex.weights_nonneg x) (by split_ifs <;> norm_num)
      have ha_gt : (11 / 15 : ℝ) < a ^ Q.card := by
        have h4q : 4 * Q.card ≤ m := by omega
        have hpow_lt : ((11 / 15 : ℝ) ^ m) < (a ^ Q.card) ^ m := by
          have h1 : (11 / 15 : ℝ) ^ 4 < 2 / 5 := by norm_num
          have h2 : (11 / 15 : ℝ) ^ m ≤ (11 / 15 : ℝ) ^ (4 * Q.card) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h4q
          have h3 : (11 / 15 : ℝ) ^ (4 * Q.card) = ((11 / 15 : ℝ) ^ 4) ^ Q.card := by
            rw [pow_mul]
          have h4 : ((11 / 15 : ℝ) ^ 4) ^ Q.card ≤ (2 / 5 : ℝ) ^ Q.card :=
            pow_le_pow_left₀ (by positivity) h1.le Q.card
          have h5 : (a ^ Q.card) ^ m = (2 / 5 : ℝ) ^ Q.card := by
            rw [← pow_mul, mul_comm, pow_mul, ha_pow]
          rw [h5]
          rcases Nat.eq_zero_or_pos Q.card with hq0 | hq_pos
          · rw [hq0, pow_zero]
            exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
          · exact h2.trans_lt (h3.trans_lt (pow_lt_pow_left₀ h1 (by positivity) hq_pos.ne'))
        by_contra hnot
        push Not at hnot
        have := pow_le_pow_left₀ (pow_nonneg ha_pos.le _) hnot m
        linarith
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at herr
      linarith
  exact hp_dist.trans_le
    (distributionalComplexity_le_prodDistributionalComplexity (1 / 3) p (orFun m))

/-- Output space of the counterexample relation on `Fin n → Bool`: subsets of size
`r(n) = (2^n + 1) / 3`. -/
abbrev CounterexampleOutput (n : ℕ) : Type :=
  { s : Finset (Fin n → Bool) // s.card = (2 ^ n + 1) / 3 }

/-- Counterexample outer relation on `Fin n → Bool`: output any subset `s` of size `(2^n + 1) / 3`
not containing the input `z`. -/
@[expose] def counterexampleRel (n : ℕ) : (Fin n → Bool) → CounterexampleOutput n → Prop :=
  fun z s ↦ z ∉ s.1

private theorem three_mul_card_eq_two_pow_add_one {n : ℕ} (hn : Odd n) :
    3 * ((2 ^ n + 1) / 3) = 2 ^ n + 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hdvd : 3 ∣ 2 ^ (2 * k + 1) + 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨4 * q - 1, ?_⟩
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega
  exact Nat.mul_div_cancel' hdvd

private theorem counterexampleRel_card_lt_half {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    (2 ^ n + 1) / 3 ≤ 2 ^ (n - 1) := by
  have h3r := three_mul_card_eq_two_pow_add_one hn
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hge4 : 4 ≤ 2 ^ (n - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem exists_avoid_coord {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (i : Fin n) (b : Bool) :
    ∃ s : CounterexampleOutput n, ∀ z : Fin n → Bool, z i = b → z ∉ s.1 := by
  set H : Finset (Fin n → Bool) := Finset.univ.filter fun z ↦ z i = !b
  have hH_card : H.card = 2 ^ (n - 1) := by
    let e : { z : Fin n → Bool // z i = !b } ≃ ({k : Fin n // k ≠ i} → Bool) :=
      { toFun := fun z k ↦ z.1 k.1
        invFun := fun r ↦ ⟨fun k ↦ if hk : k = i then !b else r ⟨k, hk⟩, by simp⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (funext fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp [hz]
          · simp [hk])
        right_inv := fun r ↦ funext fun ⟨k, hk⟩ ↦ by simp [hk] }
    have hc1 : H.card = Fintype.card { z : Fin n → Bool // z i = !b } := by
      rw [Fintype.card_subtype]
    rw [hc1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq]
  obtain ⟨s, hsH, hscard⟩ :=
    Finset.exists_subset_card_eq (hH_card ▸ counterexampleRel_card_lt_half hn h3)
  refine ⟨⟨s, hscard⟩, fun z hzb hmem ↦ ?_⟩
  have hzH := (Finset.mem_filter.mp (hsH hmem)).2
  rw [hzb] at hzH
  cases b <;> simp at hzH

/-- The counterexample outer relation `counterexampleRel n` is total for every odd `n ≥ 3`. -/
theorem counterexampleRel_total {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    ∀ z : Fin n → Bool, ∃ s : CounterexampleOutput n, counterexampleRel n z s := by
  intro z
  have h0 : Fin n := ⟨0, by omega⟩
  obtain ⟨s, hs⟩ := exists_avoid_coord hn h3 h0 (z h0)
  exact ⟨s, hs z rfl⟩

/-- `R_{1/3}(counterexampleRel n) = 1` for every odd `n ≥ 3`. -/
theorem relRandomizedComplexity_counterexampleRel {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    relRandomizedComplexity (1 / 3) (counterexampleRel n) = 1 := by
  classical
  have h0 : Fin n := ⟨0, by omega⟩
  obtain ⟨sF, hsF⟩ := exists_avoid_coord hn h3 h0 false
  obtain ⟨sT, hsT⟩ := exists_avoid_coord hn h3 h0 true
  have hle : relRandomizedComplexity (1 / 3) (counterexampleRel n) ≤ 1 := by
    set t : DecisionTree (Fin n) (CounterexampleOutput n) := .node h0 (.leaf sF) (.leaf sT)
    have hcomp : ∀ z, counterexampleRel n z (t.eval z) := by
      intro z
      simp only [t, DecisionTree.eval_node, counterexampleRel]
      cases hz : z h0
      · exact hsF z hz
      · exact hsT z hz
    have hμ : ∀ z, StdSimplex.errorProb
        (fun s : DecisionTree (Fin n) (CounterexampleOutput n) ↦ counterexampleRel n z (s.eval z))
        (StdSimplex.single t) ≤ ((1 / 3 : ℝ≥0) : ℝ) := fun z ↦ by
      rw [StdSimplex.errorProb_single_of_pos
        (Acc := fun s : DecisionTree (Fin n) (CounterexampleOutput n) ↦
          counterexampleRel n z (s.eval z)) (hcomp z)]
      exact NNReal.coe_nonneg _
    exact (RandomizedCost.simplexComplexity_le_maxCost hμ).trans_eq
      (by simp [t, DecisionTree.randomizedCost])
  have hge : 1 ≤ relRandomizedComplexity (1 / 3) (counterexampleRel n) := by
    by_contra hlt
    have hzero : relRandomizedComplexity (1 / 3) (counterexampleRel n) = 0 := by omega
    have hex : ∃ t : DecisionTree (Fin n) (CounterexampleOutput n),
        ∀ z, counterexampleRel n z (t.eval z) := by
      refine ⟨.node h0 (.leaf sF) (.leaf sT), fun z ↦ ?_⟩
      simp only [DecisionTree.eval_node, counterexampleRel]
      cases hz : z h0
      · exact hsF z hz
      · exact hsT z hz
    obtain ⟨μ, hμ, hμd⟩ := RandomizedCost.exists_simplexComplexity_eq
      (C := DecisionTree.randomizedCost (Fin n) (CounterexampleOutput n)) (ε := (1 / 3 : ℝ≥0)) hex
    rw [relRandomizedComplexity_eq] at hzero
    rw [hzero] at hμd
    set u : StdSimplex ℝ (Fin n → Bool) := (ProductDist.uniform (Fin n)).toStdSimplex
    obtain ⟨t, ht, herr⟩ := StdSimplex.exists_errorProb_le
      (fun (t : DecisionTree (Fin n) (CounterexampleOutput n)) (z : Fin n → Bool) ↦
        counterexampleRel n z (t.eval z)) μ u hμ
    have ht0 : t.depth = 0 := Nat.le_zero.mp ((StdSimplex.le_maxCost ht).trans_eq hμd)
    cases t with
    | node _ _ _ => simp [DecisionTree.depth] at ht0
    | leaf s =>
      rw [StdSimplex.errorProb_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at herr
      have hcalc : (∑ z : Fin n → Bool, u.weights z *
          if counterexampleRel n z ((DecisionTree.leaf s).eval z) then (0 : ℝ) else 1) =
          (((2 ^ n + 1) / 3 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
        have hu (z : Fin n → Bool) : u.weights z = (1 / 2 : ℝ) ^ n := by
          simp [u, ProductDist.weight_uniform]
        have hterm (z : Fin n → Bool) :
            u.weights z *
              (if counterexampleRel n z ((DecisionTree.leaf s).eval z) then (0 : ℝ) else 1) =
              (1 / 2 : ℝ) ^ n * if z ∈ s.1 then 1 else 0 := by
          rw [hu, DecisionTree.eval_leaf]
          by_cases h : z ∈ s.1 <;> simp [counterexampleRel, h]
        simp_rw [hterm]
        rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          s.2, one_div, inv_pow, div_eq_mul_inv, mul_comm]
      rw [hcalc] at herr
      have h3r : (3 : ℝ) * (((2 ^ n + 1) / 3 : ℕ) : ℝ) = (2 ^ n : ℝ) + 1 := by
        exact_mod_cast three_mul_card_eq_two_pow_add_one hn
      have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hgt : (1 / 3 : ℝ) < (((2 ^ n + 1) / 3 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num) hpos]
        linarith
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at herr
      linarith
  omega

/-- On `composeRel (counterexampleRel n) (orFun m)`, a single random query suffices whenever
`2^n > 2 n m + 1`: `R_{1/3}(counterexampleRel n ∘ OR_m^n) ≤ 1`. -/
theorem relRandomizedComplexity_compose_counterexampleRel_le_one {n m : ℕ}
    (hn : Odd n) (h3 : 3 ≤ n) (hm : 1 ≤ m) (hN : 2 * n * m + 1 < 2 ^ n) :
    relRandomizedComplexity (1 / 3) (composeRel (counterexampleRel n) (orFun m)) ≤ 1 := by
  classical
  set z₀ : Fin n → Bool := fun _ ↦ false
  set T₀ : Finset (CounterexampleOutput n) := Finset.univ.filter fun s ↦ z₀ ∉ s.1
  have hT₀_ne : T₀.Nonempty := by
    obtain ⟨s, hs⟩ := counterexampleRel_total hn h3 z₀
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  have hT₀_pos : (0 : ℝ) < (T₀.card : ℝ) := by exact_mod_cast hT₀_ne.card_pos
  -- Double counting: for each `z ≠ z₀`, `T₀.card * r / (2^n - 1)` sets in `T₀` contain `z`.
  have hdouble (z : Fin n → Bool) (hz : z ≠ z₀) :
      ((2 ^ n - 1 : ℕ) : ℝ) * ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ) =
        (T₀.card : ℝ) * (((2 ^ n + 1) / 3 : ℕ) : ℝ) := by
    set U : Finset (Fin n → Bool) := Finset.univ.erase z₀
    have hU_card : U.card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hsame (w : Fin n → Bool) (hw : w ∈ U) :
        (T₀.filter fun s ↦ w ∈ s.1).card = (T₀.filter fun s ↦ z ∈ s.1).card := by
      let σ : Equiv.Perm (Fin n → Bool) := Equiv.swap w z
      have hσ0 : σ z₀ = z₀ := Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hw).1.symm hz.symm
      refine Finset.card_bij (fun s _ ↦ ⟨s.1.map σ.toEmbedding, by simp [s.2]⟩) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro hmem
          obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hmem
          have hu0 : u = z₀ := σ.injective (heq.trans hσ0.symm)
          exact (Finset.mem_filter.mp hs.1).2 (hu0 ▸ hu)
        · exact Finset.mem_map.mpr ⟨w, hs.2, Equiv.swap_apply_left w z⟩
      · intro s₁ _ s₂ _ heq
        apply Subtype.ext
        have h1 : s₁.1.map σ.toEmbedding = s₂.1.map σ.toEmbedding := congrArg Subtype.val heq
        ext u
        constructor
        · intro hu
          have : σ u ∈ s₂.1.map σ.toEmbedding := h1 ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩
          obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp this
          exact (σ.injective hvu) ▸ hv
        · intro hu
          have : σ u ∈ s₁.1.map σ.toEmbedding := h1.symm ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩
          obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp this
          exact (σ.injective hvu) ▸ hv
      · intro s hs
        rw [Finset.mem_filter] at hs
        refine ⟨⟨s.1.map σ.toEmbedding, by simp [s.2]⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro hmem
            obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hmem
            have hu0 : u = z₀ := σ.injective (heq.trans hσ0.symm)
            exact (Finset.mem_filter.mp hs.1).2 (hu0 ▸ hu)
          · exact Finset.mem_map.mpr ⟨z, hs.2, Equiv.swap_apply_right w z⟩
        · apply Subtype.ext
          ext u
          simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨v, ⟨w', hw', rfl⟩, rfl⟩
            simpa [σ] using hw'
          · intro hu
            exact ⟨σ u, ⟨u, hu, rfl⟩, Equiv.swap_apply_self w z u⟩
    have hnat : U.card * (T₀.filter fun s ↦ z ∈ s.1).card = T₀.card * ((2 ^ n + 1) / 3) := by
      calc U.card * (T₀.filter fun s ↦ z ∈ s.1).card
          = ∑ _w ∈ U, (T₀.filter fun s ↦ z ∈ s.1).card := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ w ∈ U, (T₀.filter fun s ↦ w ∈ s.1).card :=
              Finset.sum_congr rfl fun w hw ↦ (hsame w hw).symm
        _ = ∑ w ∈ U, ∑ s ∈ T₀, if w ∈ s.1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun w _ ↦ by rw [Finset.card_filter]
        _ = ∑ s ∈ T₀, ∑ w ∈ U, if w ∈ s.1 then 1 else 0 := Finset.sum_comm
        _ = ∑ s ∈ T₀, (2 ^ n + 1) / 3 := by
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hz0_not : z₀ ∉ s.1 := (Finset.mem_filter.mp hs).2
              rw [← Finset.card_filter]
              have hfilt : U.filter (fun w ↦ w ∈ s.1) = s.1 := by
                ext w
                simp only [Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ, and_true]
                exact ⟨fun h ↦ h.2, fun hw ↦ ⟨fun h0 ↦ hz0_not (h0 ▸ hw), hw⟩⟩
              rw [hfilt, s.2]
        _ = T₀.card * ((2 ^ n + 1) / 3) := by rw [Finset.sum_const, smul_eq_mul]
    rw [← hU_card]
    exact_mod_cast hnat
  -- Choose `avoidOne i` avoiding all `z` with `z i = true`.
  choose avoidOne havoid using fun i : Fin n ↦ exists_avoid_coord hn h3 i true
  let treeOf : (Fin n × Fin m) × CounterexampleOutput n →
      DecisionTree (Fin n × Fin m) (CounterexampleOutput n) :=
    fun p ↦ .node p.1 (.leaf p.2) (.leaf (avoidOne p.1.1))
  let idxSet : Finset ((Fin n × Fin m) × CounterexampleOutput n) :=
    Finset.univ ×ˢ T₀
  have hidx_card : idxSet.card = n * m * T₀.card := by
    simp [idxSet, Finset.card_product]
  have hidx_pos : (0 : ℝ) < (idxSet.card : ℝ) := by
    rw [hidx_card]
    have : 0 < n * m * T₀.card := Nat.mul_pos (Nat.mul_pos (by omega) hm) hT₀_ne.card_pos
    exact_mod_cast this
  let unifIdx : StdSimplex ℝ ((Fin n × Fin m) × CounterexampleOutput n) :=
    { weights := Finsupp.onFinset idxSet (fun p ↦ if p ∈ idxSet then (idxSet.card : ℝ)⁻¹ else 0)
        (fun p hp ↦ by by_contra hnot; exact hp (by simp [hnot]))
      nonneg := fun p ↦ by
        simp only [Finsupp.onFinset_apply]
        split_ifs
        · exact inv_nonneg.mpr hidx_pos.le
        · exact le_rfl
      total := by
        rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
        simp only [Finsupp.onFinset_apply]
        calc ∑ p ∈ idxSet, (if p ∈ idxSet then (idxSet.card : ℝ)⁻¹ else 0)
            = ∑ _p ∈ idxSet, (idxSet.card : ℝ)⁻¹ :=
              Finset.sum_congr rfl fun p hp ↦ ite_eq_left hp
          _ = (idxSet.card : ℝ) * (idxSet.card : ℝ)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := mul_inv_cancel₀ hidx_pos.ne' }
  set μ : RandomizedDecisionTree (Fin n × Fin m) (CounterexampleOutput n) := unifIdx.map treeOf
  have hdepth : μ.maxCost DecisionTree.depth ≤ 1 := by
    refine StdSimplex.maxCost_le_iff.mpr fun t ht ↦ ?_
    obtain ⟨p, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    simp [treeOf]
  have hsolves : ∀ X : Fin n × Fin m → Bool,
      StdSimplex.errorProb (fun T : DecisionTree (Fin n × Fin m) (CounterexampleOutput n) ↦
        composeRel (counterexampleRel n) (orFun m) X (T.eval X)) μ ≤ ((1 / 3 : ℝ≥0) : ℝ) := by
    intro X
    set z : Fin n → Bool := fun i ↦ orFun m fun j ↦ X (i, j)
    rw [StdSimplex.errorProb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ zero_mul _)]
    have hsum_eq :
        (∑ p ∈ idxSet, unifIdx.weights p *
            if composeRel (counterexampleRel n) (orFun m) X ((treeOf p).eval X)
            then (0 : ℝ) else 1) =
          (idxSet.card : ℝ)⁻¹ *
            ∑ ij : Fin n × Fin m, ∑ s ∈ T₀,
              if composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X)
              then (0 : ℝ) else 1 := by
      rw [Finset.mul_sum]
      change (∑ p ∈ Finset.univ ×ˢ T₀, _) = _
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hmem : (ij, s) ∈ idxSet := Finset.mem_product.mpr ⟨Finset.mem_univ ij, hs⟩
      simp [unifIdx, hmem]
    rw [hsum_eq]
    by_cases hz : z = z₀
    · -- All bits of `X` are `false`, so every branch outputs `s ∈ T₀` with `z₀ ∉ s.1`: error `0`.
      have hzero :
          (∑ ij : Fin n × Fin m, ∑ s ∈ T₀,
              if composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X)
              then (0 : ℝ) else 1) = 0 := by
        refine Finset.sum_eq_zero fun ij _ ↦ Finset.sum_eq_zero fun s hs ↦ ?_
        have hXij : X ij = false := by
          have hzi : z ij.1 = false := by rw [hz]
          simp only [z, orFun, decide_eq_false_iff_not, not_exists] at hzi
          exact Bool.eq_false_iff.mpr (hzi ij.2)
        have hok : composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X) := by
          change z ∉ ((treeOf (ij, s)).eval X).1
          rw [hz]
          simp only [treeOf, DecisionTree.eval_node, hXij, Bool.cond_false, DecisionTree.eval_leaf]
          exact (Finset.mem_filter.mp hs).2
        rw [ite_eq_left hok]
      rw [hzero, mul_zero]
      exact NNReal.coe_nonneg _
    · -- Some `(i₀, j₀)` has `X (i₀, j₀) = true`, giving error `0` there and `r / (2^n - 1)` else.
      have hex1 : ∃ ij₀ : Fin n × Fin m, X ij₀ = true := by
        by_contra hall
        push Not at hall
        apply hz
        funext i
        simp only [z, z₀, orFun, decide_eq_false_iff_not, not_exists]
        intro j
        exact hall (i, j)
      obtain ⟨ij₀, hij₀⟩ := hex1
      have hinner_true (ij : Fin n × Fin m) (hXij : X ij = true) :
          (∑ s ∈ T₀, if composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X)
            then (0 : ℝ) else 1) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hzi : z ij.1 = true := by
          simp only [z, orFun, decide_eq_true_eq]
          exact ⟨ij.2, hXij⟩
        have hok : composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X) := by
          change z ∉ ((treeOf (ij, s)).eval X).1
          simp only [treeOf, DecisionTree.eval_node, hXij, Bool.cond_true, DecisionTree.eval_leaf]
          exact havoid ij.1 z hzi
        rw [ite_eq_left hok]
      have hinner_le (ij : Fin n × Fin m) :
          (∑ s ∈ T₀, if composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X)
            then (0 : ℝ) else 1) ≤ ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ) := by
        cases hXij : X ij with
        | true => rw [hinner_true ij hXij]; exact Nat.cast_nonneg _
        | false =>
          have heq :
              (∑ s ∈ T₀, if composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X)
                then (0 : ℝ) else 1) =
                ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hev : (treeOf (ij, s)).eval X = s := by
              simp [treeOf, DecisionTree.eval_node, hXij]
            have hrel : composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X) ↔
                z ∉ s.1 := by
              rw [hev]; rfl
            by_cases hmem : z ∈ s.1
            · rw [ite_eq_right (mt hrel.mp (not_not.mpr hmem)), ite_eq_left hmem, Nat.cast_one]
            · rw [ite_eq_left (hrel.mpr hmem), ite_eq_right hmem, Nat.cast_zero]
          exact heq.le
      have hsum_le :
          (∑ ij : Fin n × Fin m, ∑ s ∈ T₀,
              if composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X)
              then (0 : ℝ) else 1) ≤
            ((n * m - 1 : ℕ) : ℝ) * ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ij₀), hinner_true ij₀ hij₀, zero_add]
        calc ∑ ij ∈ Finset.univ.erase ij₀, _
            ≤ ∑ _ij ∈ Finset.univ.erase ij₀, ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ) :=
              Finset.sum_le_sum fun ij _ ↦ hinner_le ij
          _ = ((Finset.univ.erase ij₀).card : ℝ) * ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((n * m - 1 : ℕ) : ℝ) * ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ ij₀), Finset.card_univ,
                Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have h3r : (3 : ℝ) * (((2 ^ n + 1) / 3 : ℕ) : ℝ) = (2 ^ n : ℝ) + 1 := by
        exact_mod_cast three_mul_card_eq_two_pow_add_one hn
      have hdbl := hdouble z hz
      have hN1_pos : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
        have : 1 ≤ 2 ^ n - 1 := by
          have : 8 ≤ 2 ^ n := calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
          omega
        exact_mod_cast this
      have hN1_eq : ((2 ^ n - 1 : ℕ) : ℝ) = (2 ^ n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hnm1_eq : ((n * m - 1 : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) - 1 := by
        have h1 : 1 ≤ n * m := Nat.mul_pos (by omega) hm
        rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
      have hN_gt : 2 * (n : ℝ) * (m : ℝ) + 1 < (2 ^ n : ℝ) := by exact_mod_cast hN
      have hcoe : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
      rw [hcoe]
      calc (idxSet.card : ℝ)⁻¹ *
              (∑ ij : Fin n × Fin m, ∑ s ∈ T₀,
                if composeRel (counterexampleRel n) (orFun m) X ((treeOf (ij, s)).eval X)
                then (0 : ℝ) else 1)
          ≤ (idxSet.card : ℝ)⁻¹ *
              (((n * m - 1 : ℕ) : ℝ) * ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hidx_pos.le)
        _ ≤ 1 / 3 := by
            rw [inv_mul_le_iff₀ hidx_pos, hidx_card]
            push_cast
            have hT0_ne : (T₀.card : ℝ) ≠ 0 := hT₀_pos.ne'
            have hcnt : ((T₀.filter fun s ↦ z ∈ s.1).card : ℝ) =
                (T₀.card : ℝ) * (((2 ^ n + 1) / 3 : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ) := by
              rw [eq_div_iff hN1_pos.ne']
              linarith
            rw [hcnt, hnm1_eq, hN1_eq]
            have hden : (0 : ℝ) < (2 ^ n : ℝ) - 1 := by linarith
            rw [mul_div_assoc', div_le_iff₀ hden]
            have hcore : ((n : ℝ) * (m : ℝ) - 1) * (((2 ^ n + 1) / 3 : ℕ) : ℝ) ≤
                (n : ℝ) * (m : ℝ) * (1 / 3) * ((2 ^ n : ℝ) - 1) := by nlinarith
            have hmul := mul_le_mul_of_nonneg_left hcore hT₀_pos.le
            linarith
  exact (RandomizedCost.simplexComplexity_le_maxCost hsolves).trans hdepth

/-- Elementary bound `(log x)^k ≤ (2 k + 2)^k · √x` for all `x ≥ 1` and `k : ℕ`. -/
private theorem log_pow_le_const_mul_sqrt (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ k ≤ ((2 * k + 2 : ℕ) : ℝ) ^ k * √x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hx_pos : 0 < x := by linarith
  have hbase : Real.log x ≤ ((2 * k + 2 : ℕ) : ℝ) * x ^ ((1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) := by
    set d : ℝ := ((2 * k + 2 : ℕ) : ℝ)
    have hd_pos : 0 < d := by positivity
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / d))
    have hlog_rpow : Real.log (x ^ (1 / d)) = (1 / d) * Real.log x := Real.log_rpow hx_pos (1 / d)
    rw [hlog_rpow] at h1
    have h2 : Real.log x / d ≤ x ^ (1 / d) := by
      have : (1 / d) * Real.log x = Real.log x / d := by ring
      linarith
    have h3 := (div_le_iff₀ hd_pos).mp h2
    linarith
  have hpow := pow_le_pow_left₀ hlog_nn hbase k
  rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le] at hpow
  have hexp : (1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ) * (k : ℝ) ≤ 1 / 2 := by
    have hd : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
    rw [one_div_mul_eq_div, div_le_div_iff₀ hd (by norm_num)]
    push_cast
    linarith
  have hrpow_le : x ^ ((1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ) * (k : ℝ)) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx hexp
  exact hpow.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))

private theorem two_mul_log_bound (m : ℕ) :
    2 * (2 * Nat.log 2 (m + 4) + 5) * m + 1 < 2 ^ (2 * Nat.log 2 (m + 4) + 5) := by
  set L := Nat.log 2 (m + 4)
  set n := 2 * L + 5
  have hL_le : L ≤ m + 4 :=
    (Nat.lt_two_pow_self (n := L)).le.trans (Nat.pow_log_le_self 2 (by omega))
  have hm4_lt : m + 4 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m + 4)
  have hpow : 2 ^ n = 8 * (2 ^ (L + 1)) ^ 2 := by
    have hn : n = (L + 1) * 2 + 3 := by omega
    rw [hn, pow_add, pow_mul]
    ring
  have hsq : (m + 5) ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn_le : n ≤ 2 * m + 13 := by omega
  have h1 : 2 * n * m + 1 ≤ 2 * (2 * m + 13) * m + 1 := by
    have := Nat.mul_le_mul_left 2 hn_le
    have := Nat.mul_le_mul_right m this
    omega
  have h2 : 8 * (m + 5) ^ 2 ≤ 2 ^ n := by
    rw [hpow]
    exact Nat.mul_le_mul_left 8 hsq
  have h3 : 2 * (2 * m + 13) * m + 1 < 8 * (m + 5) ^ 2 := by nlinarith
  omega

/-- Public refutation of the literal worst-case `R_{1/3}` statement of Corollary `cor:toth1`
(`main.tex:117-120`) for arbitrary total relations: for every constant `c > 0` and polylogarithmic
exponent `k : ℕ`, there exist positive integers `n, m` (with `n = O(log m)`), a total relation
`f` on `Fin n → Bool` with finite output type `S`, and a total Boolean function `g` on
`Fin m → Bool` (`g = OR_m`) such that `R_{1/3}(f) = 1`, `R_{1/3}(f ∘ g^n) ≤ 1`, and yet
`R_{1/3}(f ∘ g^n) < c · R_{1/3}(f) · D^prod(g) / (log(n + m + 2)) ^ k`. -/
theorem cor_toth1_false_for_general_relations_worst_case (c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ (n m : ℕ) (S : Type) (f : (Fin n → Bool) → S → Prop) (g : (Fin m → Bool) → Bool),
      (∀ z, ∃ s, f z s) ∧
        relRandomizedComplexity (1 / 3) f = 1 ∧
        relRandomizedComplexity (1 / 3) (composeRel f g) ≤ 1 ∧
        (relRandomizedComplexity (1 / 3) (composeRel f g) : ℝ) <
          c * (relRandomizedComplexity (1 / 3) f : ℝ) *
            (prodDistributionalComplexityDefault g : ℝ) /
            (Real.log ((n : ℝ) + (m : ℝ) + 2)) ^ k := by
  set K : ℝ := ((2 * k + 2 : ℕ) : ℝ) ^ k
  have hK_pos : 0 < K := by positivity
  set M0 : ℕ := Nat.ceil ((32 * K / c) ^ 2) + 20
  set m : ℕ := M0
  have hm1 : 1 ≤ m := by omega
  set L : ℕ := Nat.log 2 (m + 4)
  set n : ℕ := 2 * L + 5
  have hn_odd : Odd n := ⟨L + 2, by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hL_le : L ≤ m + 4 :=
    (Nat.lt_two_pow_self (n := L)).le.trans (Nat.pow_log_le_self 2 (by omega))
  have hN : 2 * n * m + 1 < 2 ^ n := two_mul_log_bound m
  refine ⟨n, m, CounterexampleOutput n, counterexampleRel n, orFun m,
    counterexampleRel_total hn_odd hn3,
    relRandomizedComplexity_counterexampleRel hn_odd hn3,
    relRandomizedComplexity_compose_counterexampleRel_le_one hn_odd hn3 hm1 hN, ?_⟩
  rw [relRandomizedComplexity_counterexampleRel hn_odd hn3, Nat.cast_one, mul_one]
  have hcomp_le : (relRandomizedComplexity (1 / 3) (composeRel (counterexampleRel n) (orFun m)) : ℝ)
      ≤ 1 := by
    exact_mod_cast relRandomizedComplexity_compose_counterexampleRel_le_one hn_odd hn3 hm1 hN
  have hd_gt : ((m : ℝ) / 4) ≤ (prodDistributionalComplexityDefault (orFun m) : ℝ) := by
    have hnat := div_four_lt_prodDistributionalComplexity_orFun hm1
    have hnat' : m < 4 * prodDistributionalComplexityDefault (orFun m) := by omega
    have hcast : (m : ℝ) < 4 * (prodDistributionalComplexityDefault (orFun m) : ℝ) := by
      exact_mod_cast hnat'
    linarith
  have hnm_le : (n : ℝ) + (m : ℝ) + 2 ≤ 4 * (m : ℝ) := by
    have : n + m + 2 ≤ 4 * m := by omega
    exact_mod_cast this
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hlog_pos : 0 < Real.log ((n : ℝ) + (m : ℝ) + 2) :=
    Real.log_pos (by linarith)
  have hlog_pow_pos : 0 < (Real.log ((n : ℝ) + (m : ℝ) + 2)) ^ k := pow_pos hlog_pos k
  have hlog_le : (Real.log ((n : ℝ) + (m : ℝ) + 2)) ^ k ≤ 2 * K * √(m : ℝ) := by
    have h1 := log_pow_le_const_mul_sqrt k (x := (n : ℝ) + (m : ℝ) + 2) (by linarith)
    have h2 : √((n : ℝ) + (m : ℝ) + 2) ≤ 2 * √(m : ℝ) := by
      calc √((n : ℝ) + (m : ℝ) + 2)
          ≤ √(4 * (m : ℝ)) := Real.sqrt_le_sqrt hnm_le
        _ = √4 * √(m : ℝ) := Real.sqrt_mul (by norm_num) (m : ℝ)
        _ = 2 * √(m : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc (Real.log ((n : ℝ) + (m : ℝ) + 2)) ^ k
        ≤ K * √((n : ℝ) + (m : ℝ) + 2) := h1
      _ ≤ K * (2 * √(m : ℝ)) := mul_le_mul_of_nonneg_left h2 hK_pos.le
      _ = 2 * K * √(m : ℝ) := by ring
  have hsqrt_gt : 32 * K / c < √(m : ℝ) := by
    have hm_gt : (32 * K / c) ^ 2 < (m : ℝ) := by
      have hceil : (32 * K / c) ^ 2 ≤ (Nat.ceil ((32 * K / c) ^ 2) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil ((32 * K / c) ^ 2) : ℝ) + 20 = (m : ℝ) := by
        simp [m, M0]
      linarith
    exact (Real.lt_sqrt (by positivity)).mpr hm_gt
  have hstrict : 1 < c * (prodDistributionalComplexityDefault (orFun m) : ℝ) /
      (Real.log ((n : ℝ) + (m : ℝ) + 2)) ^ k := by
    rw [one_lt_div hlog_pow_pos]
    have hsq : (√(m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_nn
    have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
    have h1 : 32 * K < c * √(m : ℝ) := by
      have := (div_lt_iff₀ hc).mp hsqrt_gt
      linarith
    have h2 : 2 * K * √(m : ℝ) < c * ((m : ℝ) / 4) := by
      have hmul : 32 * K * √(m : ℝ) < (c * √(m : ℝ)) * √(m : ℝ) :=
        mul_lt_mul_of_pos_right h1 hsqrt_pos
      have hsq' : (c * √(m : ℝ)) * √(m : ℝ) = c * (m : ℝ) := by
        rw [mul_assoc, ← sq, hsq]
      rw [hsq'] at hmul
      linarith
    have h3 : c * ((m : ℝ) / 4) ≤ c * (prodDistributionalComplexityDefault (orFun m) : ℝ) :=
      mul_le_mul_of_nonneg_left hd_gt hc.le
    linarith
  linarith

end Papers.arxiv_2401_15352
