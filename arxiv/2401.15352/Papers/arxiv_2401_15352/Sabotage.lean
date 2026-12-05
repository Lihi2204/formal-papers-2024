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
public import Papers.arxiv_2401_15352.NandUpper
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sabotage Complexity: Repetition, Sensitivity, and Expected-Cost Equivalence

This module formalizes the core properties of sabotage complexity from Section 2.4, Section 3, and
Section 5 of `arXiv:2401.15352`:

* Finite independent products (`simplexProd`, `simplexIID`) and sequential repetition (`repeatSeq`,
  `repeatSeqThen`) of randomized decision trees.
* Lemma `lem:rs_and_sens_ip` (`sabotageComplexity_le_iff_exists_sensitive_hit`): distinguishing
  every `0`/`1` pair with error `ε` is equivalent to querying every sensitive bit of every input
  with failure probability at most `ε`.
* Fact `fact:error_red` (`sabotageComplexity_error_reduction`): one-sided sabotage error reduction
  `RS_ε(g) ≤ 2 · RS_{ε'}(g) · log(1 / ε) / log(1 / ε')`, and `RS_{1/3}(g) ≤ 3 · RS_{2/3}(g)`.
* Fact `fact:RS>s` (`sensitivity_le_sabotageComplexity`): `(1 - ε) s(g) ≤ RS_ε(g)`, hence
  `2 s(g) ≤ 3 RS(g)`.
* Constant-factor equivalence between bounded-error sabotage complexity `RS_ε(g)` and zero-error
  expected sabotage complexity `RS_E(g)`: `(1 - ε) RS_E(g) ≤ RS_ε(g) ≤ RS_E(g) / ε`.
* Comparison with randomized query complexity: `RS(g) ≤ 3 R(g)`.
-/

public section

open scoped NNReal BigOperators
open Cslib Convexity Finset

namespace Papers.arxiv_2401_15352

/-! ### Independent products and sequential repetition on `StdSimplex` -/

/-- Product of two finitely supported distributions on `α` and `β`. -/
@[expose] noncomputable def simplexProd {α β : Type*}
    (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) : StdSimplex ℝ (α × β) where
  weights :=
    let _ := Classical.decEq α
    let _ := Classical.decEq β
    Finsupp.onFinset (μ.weights.support ×ˢ ν.weights.support)
      (fun p ↦ μ.weights p.1 * ν.weights p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finsupp.mem_support_iff, ne_eq]
        exact ⟨fun h ↦ hp (by simp [h]), fun h ↦ hp (by simp [h])⟩)
  nonneg p := mul_nonneg (μ.weights_nonneg p.1) (ν.weights_nonneg p.2)
  total := by
    classical
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (fun _ _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    have hμ : ∑ a ∈ μ.weights.support, μ.weights a = 1 := μ.total
    have hν : ∑ b ∈ ν.weights.support, ν.weights b = 1 := ν.total
    rw [hμ, hν, mul_one]

theorem weights_simplexProd {α β : Type*} (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β)
    (p : α × β) : (simplexProd μ ν).weights p = μ.weights p.1 * ν.weights p.2 :=
  rfl

theorem mem_support_simplexProd {α β : Type*} {μ : StdSimplex ℝ α} {ν : StdSimplex ℝ β}
    {p : α × β} (hp : p ∈ (simplexProd μ ν).weights.support) :
    p.1 ∈ μ.weights.support ∧ p.2 ∈ ν.weights.support := by
  rw [Finsupp.mem_support_iff, weights_simplexProd, mul_ne_zero_iff] at hp
  exact ⟨Finsupp.mem_support_iff.mpr hp.1, Finsupp.mem_support_iff.mpr hp.2⟩

theorem sum_simplexProd {α β : Type*} (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β)
    (f : α × β → ℝ) :
    ((simplexProd μ ν).weights.sum fun p w ↦ w * f p) =
      μ.weights.sum fun a wa ↦ ν.weights.sum fun b wb ↦ wa * wb * f (a, b) := by
  classical
  have hsub : (simplexProd μ ν).weights.support ⊆ μ.weights.support ×ˢ ν.weights.support := by
    intro p hp
    exact Finset.mem_product.mpr (mem_support_simplexProd hp)
  rw [Finsupp.sum_of_support_subset _ hsub (fun p w ↦ w * f p) (fun p _ ↦ zero_mul (f p)),
    Finset.sum_product]
  simp only [weights_simplexProd, Finsupp.sum]

/-- `k` independent draws from a finitely supported distribution `μ : StdSimplex ℝ α`. -/
@[expose] noncomputable def simplexIID {α : Type*} (μ : StdSimplex ℝ α) :
    (k : ℕ) → StdSimplex ℝ (Fin k → α)
  | 0 => StdSimplex.single Fin.elim0
  | k + 1 => (simplexProd μ (simplexIID μ k)).map fun p ↦ Fin.cons p.1 p.2

/-- Zero-draw case of `simplexIID`. -/
theorem simplexIID_zero {α : Type*} (μ : StdSimplex ℝ α) :
    simplexIID μ 0 = StdSimplex.single Fin.elim0 := rfl

/-- Successor step of `simplexIID`. -/
theorem simplexIID_succ {α : Type*} (μ : StdSimplex ℝ α) (k : ℕ) :
    simplexIID μ (k + 1) = (simplexProd μ (simplexIID μ k)).map fun p ↦ Fin.cons p.1 p.2 := rfl

theorem mem_support_simplexIID {α : Type*} {μ : StdSimplex ℝ α} :
    ∀ {k : ℕ} {v : Fin k → α}, v ∈ (simplexIID μ k).weights.support →
      ∀ j, v j ∈ μ.weights.support
  | 0, _, _, j => j.elim0
  | k + 1, v, hv, j => by
    obtain ⟨⟨a, r⟩, har, rfl⟩ := StdSimplex.exists_of_mem_support_map hv
    obtain ⟨ha, hr⟩ := mem_support_simplexProd har
    exact Fin.cases ha (fun j' ↦ mem_support_simplexIID hr j') j

theorem sum_simplexIID_prod {α : Type*} (μ : StdSimplex ℝ α) (f : α → ℝ) :
    ∀ k : ℕ, ((simplexIID μ k).weights.sum fun v w ↦ w * ∏ j : Fin k, f (v j)) =
      (μ.weights.sum fun a w ↦ w * f a) ^ k
  | 0 => by
    simp only [simplexIID, StdSimplex.weights_single, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, pow_zero]
    exact Finsupp.sum_single_index rfl
  | k + 1 => by
    rw [simplexIID, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      sum_simplexProd]
    have hstep (a : α) (wa : ℝ) :
        ((simplexIID μ k).weights.sum fun r wr ↦
          wa * wr * ∏ j : Fin (k + 1), f ((Fin.cons a r : Fin (k + 1) → α) j)) =
        (wa * f a) * ((simplexIID μ k).weights.sum fun r wr ↦ wr * ∏ j : Fin k, f (r j)) := by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hstep, sum_simplexIID_prod μ f k]
    rw [Finsupp.sum, ← Finset.sum_mul, pow_succ']
    rfl

/-- Variables queried by `DecisionTree.bind t k` are the union of those queried by `t` and the
selected continuation. -/
theorem queries_bind {ι β γ : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    (k : β → DecisionTree ι γ) (x : ι → Bool) :
    (t.bind k).queries x = t.queries x ∪ (k (t.eval x)).queries x := by
  induction t with
  | leaf b => simp [DecisionTree.bind, DecisionTree.queries, DecisionTree.eval]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.node_bind, DecisionTree.queries_node, DecisionTree.eval_node]
    cases hx : x i
    · simp only [Bool.cond_false, ih₀, Finset.insert_union]
    · simp only [Bool.cond_true, ih₁, Finset.insert_union]

/-- Variables queried by `DecisionTree.seqFin ts` are the union of the variables queried by each
tree `ts j`. -/
theorem queries_seqFin {ι β : Type*} [DecidableEq ι] :
    ∀ {k : ℕ} (ts : Fin k → DecisionTree ι β) (x : ι → Bool),
      (DecisionTree.seqFin ts).queries x = Finset.univ.biUnion fun j ↦ (ts j).queries x
  | 0, _, _ => by simp [DecisionTree.seqFin]
  | k + 1, ts, x => by
    simp only [DecisionTree.seqFin, queries_bind, DecisionTree.queries_leaf, Finset.union_empty,
      queries_seqFin (fun j ↦ ts j.succ) x]
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨0, h⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨j, hj⟩
      refine Fin.cases ?_ ?_ j hj
      · exact fun h0 ↦ Or.inl h0
      · exact fun j' h' ↦ Or.inr ⟨j', h'⟩

/-- Independent sequential repetition of a randomized decision tree `μ` with unlabelled leaves
`k` times. -/
@[expose] noncomputable def repeatSeq {ι : Type*} (μ : RandomizedDecisionTree ι Unit) (k : ℕ) :
    RandomizedDecisionTree ι Unit :=
  (simplexIID μ k).map fun ts ↦ (DecisionTree.seqFin ts).map fun _ ↦ ()

theorem depth_repeatSeq_le {ι : Type*} (μ : RandomizedDecisionTree ι Unit) (k : ℕ) :
    (repeatSeq μ k).depth ≤ k * μ.depth := by
  refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht ↦ ?_
  obtain ⟨ts, hts, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
  rw [DecisionTree.depth_map]
  refine DecisionTree.depth_seqFin_le ts fun j ↦ ?_
  exact RandomizedDecisionTree.depth_le_depth (mem_support_simplexIID hts j)

/-- Failure probability of querying a fixed coordinate `i` on `x` decays exponentially under
independent sequential repetition. -/
theorem missQueryProb_repeatSeq {ι : Type*} [DecidableEq ι] (μ : RandomizedDecisionTree ι Unit)
    (k : ℕ) (x : ι → Bool) (i : ι) :
    StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) (repeatSeq μ k) =
      StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) μ ^ k := by
  rw [StdSimplex.errorProb_eq_sum, repeatSeq, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  have hprod (ts : Fin k → DecisionTree ι Unit) :
      (if i ∈ ((DecisionTree.seqFin ts).map fun _ ↦ ()).queries x then (0 : ℝ) else 1) =
        ∏ j : Fin k, if i ∈ (ts j).queries x then (0 : ℝ) else 1 := by
    rw [queries_map, queries_seqFin]
    by_cases h : ∃ j : Fin k, i ∈ (ts j).queries x
    · obtain ⟨j, hj⟩ := h
      have hmem : i ∈ Finset.univ.biUnion fun j' ↦ (ts j').queries x :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
      rw [ite_eq_left hmem,
        Finset.prod_eq_zero (f := fun j' : Fin k ↦ if i ∈ (ts j').queries x then (0 : ℝ) else 1)
          (Finset.mem_univ j) (ite_eq_left hj)]
    · push Not at h
      have hnot : i ∉ Finset.univ.biUnion fun j' ↦ (ts j').queries x := by
        simp [h]
      rw [ite_eq_right hnot, Finset.prod_eq_one fun j _ ↦ ite_eq_right (h j)]
  simp_rw [hprod]
  rw [sum_simplexIID_prod μ
      (fun t : DecisionTree ι Unit ↦ if i ∈ t.queries x then (0 : ℝ) else 1) k,
    StdSimplex.errorProb_eq_sum]

/-- Sabotage failure probability decays exponentially under independent sequential repetition. -/
theorem sabotageFailProb_repeatSeq {ι : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (k : ℕ) (x y : ι → Bool) :
    sabotageFailProb (repeatSeq μ k) x y = sabotageFailProb μ x y ^ k := by
  rw [sabotageFailProb_eq_sum, repeatSeq, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  have hprod (ts : Fin k → DecisionTree ι Unit) :
      (if Distinguishes ((DecisionTree.seqFin ts).map fun _ ↦ ()) x y then (0 : ℝ) else 1) =
        ∏ j : Fin k, if Distinguishes (ts j) x y then (0 : ℝ) else 1 := by
    have hiff : Distinguishes ((DecisionTree.seqFin ts).map fun _ ↦ ()) x y ↔
        ∃ j : Fin k, Distinguishes (ts j) x y := by
      simp only [distinguishes_iff, queries_map, queries_seqFin, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, ⟨j, hj⟩, hne⟩ ↦ ⟨j, i, hj, hne⟩, fun ⟨j, i, hj, hne⟩ ↦ ⟨i, ⟨j, hj⟩, hne⟩⟩
    by_cases h : ∃ j : Fin k, Distinguishes (ts j) x y
    · obtain ⟨j, hj⟩ := h
      rw [ite_eq_left (hiff.mpr ⟨j, hj⟩),
        Finset.prod_eq_zero (f := fun j' : Fin k ↦ if Distinguishes (ts j') x y then (0 : ℝ) else 1)
          (Finset.mem_univ j) (ite_eq_left hj)]
    · push Not at h
      rw [ite_eq_right (mt hiff.mp (by push Not; exact h)),
        Finset.prod_eq_one fun j _ ↦ ite_eq_right (h j)]
  simp_rw [hprod]
  rw [sum_simplexIID_prod μ (fun t : DecisionTree ι Unit ↦
      if Distinguishes t x y then (0 : ℝ) else 1) k,
    sabotageFailProb_eq_sum]

/-! ### Lemma `lem:rs_and_sens_ip`: Sabotage Complexity and Sensitive Bits -/

/-- Flipping coordinate `i` is distinguished by `t` iff `t` queries `i` on `x`. -/
theorem distinguishes_update_iff {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    (x : ι → Bool) (i : ι) :
    Distinguishes t x (Function.update x i (!x i)) ↔ i ∈ t.queries x := by
  constructor
  · rintro ⟨j, hj, hne⟩
    by_cases hji : j = i
    · exact hji ▸ hj
    · exfalso; exact hne (Function.update_of_ne hji _ _).symm
  · intro hi
    exact ⟨i, hi, by rw [Function.update_self]; cases x i <;> simp⟩

/-- Along any pair `(w, y)` with `g w = false` and `g y = true`, there is an intermediate input `u`
agreeing with `w` outside `{i | w i ≠ y i}` and a coordinate `m` with `w m ≠ y m` that is
sensitive for `g` at `u`. -/
private theorem exists_sensitive_bridge {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} {w y : ι → Bool} (hw : g w = false) (hy : g y = true) :
    ∃ (u : ι → Bool) (m : ι),
      (∀ i, w i = y i → u i = w i) ∧ w m ≠ y m ∧ IsSensitive g u m := by
  let _ := Fintype.ofFinite ι
  suffices ∀ (k : ℕ) (S : Finset ι) (w : ι → Bool), S.card = k →
      (∀ i ∈ S, w i ≠ y i) → (∀ i ∉ S, w i = y i) → g w = false →
      ∃ (u : ι → Bool) (m : ι),
        (∀ i ∉ S, u i = w i) ∧ m ∈ S ∧ IsSensitive g u m by
    set S : Finset ι := Finset.univ.filter fun i ↦ w i ≠ y i
    obtain ⟨u, m, hu, hmS, hsens⟩ := this S.card S w rfl
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i hi ↦ not_ne_iff.mp fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      hw
    exact ⟨u, m, fun i hwi ↦ hu i (by simp [S, hwi]), (Finset.mem_filter.mp hmS).2, hsens⟩
  intro k
  induction k with
  | zero =>
    intro S w hcard _ hall hw0
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    have hwy : w = y := funext fun i ↦ hall i (by simp [hS])
    rw [hwy, hy] at hw0
    exact Bool.noConfusion hw0
  | succ k ih =>
    intro S w hcard hne hall hw0
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hSne
    set w' := Function.update w a (!w a)
    by_cases hgw' : g w' = true
    · exact ⟨w, a, fun _ _ ↦ rfl, ha, by rw [isSensitive_iff, hw0, hgw']; decide⟩
    · have hgw'0 : g w' = false := Bool.eq_false_iff.mpr hgw'
      have hcard' : (S.erase a).card = k := by
        have := Finset.card_erase_of_mem ha
        omega
      have hne' : ∀ i ∈ S.erase a, w' i ≠ y i := by
        intro i hi
        have ⟨hia, hiS⟩ := Finset.mem_erase.mp hi
        simpa [w', Function.update_of_ne hia] using hne i hiS
      have hall' : ∀ i ∉ S.erase a, w' i = y i := by
        intro i hi
        by_cases hia : i = a
        · subst hia
          have hwa := hne i ha
          simp only [w', Function.update_self]
          cases h1 : w i <;> cases h2 : y i <;> simp_all
        · have hiS : i ∉ S := fun hS ↦ hi (Finset.mem_erase.mpr ⟨hia, hS⟩)
          simpa [w', Function.update_of_ne hia] using hall i hiS
      obtain ⟨u, m, hu, hm, hsens⟩ := ih (S.erase a) w' hcard' hne' hall' hgw'0
      refine ⟨u, m, fun i hiS ↦ ?_, Finset.erase_subset a S hm, hsens⟩
      have hia : i ≠ a := fun h ↦ hiS (h ▸ ha)
      have hi' : i ∉ S.erase a := fun h ↦ hiS (Finset.erase_subset a S h)
      rw [hu i hi']
      exact Function.update_of_ne hia _ _

/-- Lemma `lem:rs_and_sens_ip` (randomized-tree form): a randomized tree `μ` solves sabotage for `g`
with error `ε` iff for every input `x` and every sensitive coordinate `i` of `x`, `μ` fails to
query `i` on `x` with probability at most `ε`. -/
theorem sabotageComputes_iff_forall_sensitive_miss_le {ι β : Type*} [Finite ι] [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (ε : ℝ) (g : (ι → Bool) → Bool) :
    SabotageComputes μ ε g ↔
      ∀ x i, IsSensitive g x i →
        StdSimplex.errorProb (fun t : DecisionTree ι β ↦ i ∈ t.queries x) μ ≤ ε := by
  constructor
  · intro hμ x i hi
    have hprob :
        StdSimplex.errorProb (fun t : DecisionTree ι β ↦ i ∈ t.queries x) μ =
          sabotageFailProb μ x (Function.update x i (!x i)) := by
      rw [StdSimplex.errorProb_eq_sum, sabotageFailProb_eq_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [distinguishes_update_iff]
    rw [hprob]
    cases hgx : g x with
    | false =>
      have hgf : g (Function.update x i (!x i)) = true := by
        have : g (Function.update x i (!x i)) ≠ false := hgx ▸ hi
        exact Bool.eq_true_of_not_eq_false this
      exact hμ x (Function.update x i (!x i)) hgx hgf
    | true =>
      have hgf : g (Function.update x i (!x i)) = false := by
        have : g (Function.update x i (!x i)) ≠ true := hgx ▸ hi
        exact Bool.eq_false_iff.mpr this
      rw [sabotageFailProb_comm]
      exact hμ (Function.update x i (!x i)) x hgf hgx
  · intro hsens w y hw hy
    obtain ⟨u, m, hu, hmne, hmsens⟩ := exists_sensitive_bridge hw hy
    refine le_trans ?_ (hsens u m hmsens)
    rw [sabotageFailProb_eq_sum, StdSimplex.errorProb_eq_sum]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
    by_cases hdist : Distinguishes t w y
    · rw [ite_eq_left hdist]
      split_ifs <;> norm_num
    · rw [ite_eq_right hdist]
      have hnotm : m ∉ t.queries u := by
        have hq : t.queries u = t.queries w := by
          refine t.queries_eq_of_forall_mem_queries fun i hi ↦ ?_
          have hwi : w i = y i := by
            by_contra hne
            exact hdist ⟨i, hi, hne⟩
          exact hu i hwi
        rw [hq]
        intro hm
        exact hdist ⟨m, hm, hmne⟩
      rw [ite_eq_right hnotm]

/-- Lemma `lem:rs_and_sens_ip`: `RS_ε(g) ≤ r` if and only if there is a randomized decision tree
of depth at most `r` that queries every sensitive coordinate of every input with probability at
least `1 - ε`. -/
theorem sabotageComplexity_le_iff_exists_sensitive_hit {ι : Type*} [Finite ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) (r : ℕ) :
    sabotageComplexity ε g ≤ r ↔
      ∃ μ : RandomizedDecisionTree ι Unit, μ.depth ≤ r ∧
        ∀ x i, IsSensitive g x i →
          StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) μ ≤ ε := by
  rw [sabotageComplexity_le_iff]
  refine ⟨fun ⟨μ, hμ, hd⟩ ↦ ⟨μ, hd, (sabotageComputes_iff_forall_sensitive_miss_le μ ε g).mp hμ⟩,
    fun ⟨μ, hd, hsens⟩ ↦ ⟨μ, (sabotageComputes_iff_forall_sensitive_miss_le μ ε g).mpr hsens, hd⟩⟩

/-! ### Fact `fact:error_red`: Sabotage Error Reduction -/

/-- Exact repetition bound for sabotage complexity: `RS_{(ε')^k}(g) ≤ k · RS_{ε'}(g)`. -/
theorem sabotageComplexity_pow_le {ι : Type*} [Finite ι] [DecidableEq ι]
    (ε' : ℝ≥0) (k : ℕ) (g : (ι → Bool) → Bool) :
    sabotageComplexity (ε' ^ k) g ≤ k * sabotageComplexity ε' g := by
  obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq ε' g
  have hrep : SabotageComputes (repeatSeq μ k) ((ε' ^ k : ℝ≥0) : ℝ) g := by
    intro x y hx hy
    rw [sabotageFailProb_repeatSeq, NNReal.coe_pow]
    exact pow_le_pow_left₀ StdSimplex.errorProb_nonneg (hμ x y hx hy) k
  exact (sabotageComplexity_le_depth hrep).trans ((depth_repeatSeq_le μ k).trans (by rw [hd]))

/-- Concrete error reduction from `2 / 3` to `1 / 3`: `RS_{1/3}(g) ≤ 3 · RS_{2/3}(g)`. -/
theorem sabotageComplexity_one_third_le_three_mul_two_thirds {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) :
    sabotageComplexityDefault g ≤ 3 * sabotageComplexity (2 / 3) g := by
  have hle : ((2 / 3 : ℝ≥0) ^ 3) ≤ (1 / 3 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    norm_num
  exact (sabotageComplexity_antitone hle g).trans (sabotageComplexity_pow_le (2 / 3) 3 g)

/-- Fact `fact:error_red`: For all `0 < ε < ε' < 1`,
`RS_ε(g) ≤ 2 · RS_{ε'}(g) · (log(1 / ε) / log(1 / ε'))`. -/
theorem sabotageComplexity_error_reduction {ι : Type*} [Finite ι] [DecidableEq ι]
    {ε ε' : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεlt : (ε : ℝ) < (ε' : ℝ)) (hε'1 : (ε' : ℝ) < 1)
    (g : (ι → Bool) → Bool) :
    (sabotageComplexity ε g : ℝ) ≤
      2 * (sabotageComplexity ε' g : ℝ) * (Real.log (1 / (ε : ℝ)) / Real.log (1 / (ε' : ℝ))) := by
  have hε'0 : 0 < (ε' : ℝ) := hε0.trans hεlt
  have hlogε' : 0 < Real.log (1 / (ε' : ℝ)) :=
    Real.log_pos ((one_lt_div hε'0).mpr hε'1)
  have hlog_lt : Real.log (1 / (ε' : ℝ)) < Real.log (1 / (ε : ℝ)) :=
    Real.log_lt_log (div_pos one_pos hε'0) (one_div_lt_one_div_of_lt hε0 hεlt)
  set ratio : ℝ := Real.log (1 / (ε : ℝ)) / Real.log (1 / (ε' : ℝ))
  have hratio_gt_one : 1 < ratio := (one_lt_div hlogε').mpr hlog_lt
  set k : ℕ := Nat.ceil ratio
  have hk_ge : ratio ≤ (k : ℝ) := Nat.le_ceil ratio
  have hk_le : (k : ℝ) ≤ 2 * ratio := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ ratio)
    linarith
  have hpow_le : ((ε' : ℝ) ^ k) ≤ (ε : ℝ) := by
    have hlog_neg : Real.log (ε' : ℝ) = -Real.log (1 / (ε' : ℝ)) := by
      rw [one_div, Real.log_inv, neg_neg]
    have hlog_neg_ε : Real.log (ε : ℝ) = -Real.log (1 / (ε : ℝ)) := by
      rw [one_div, Real.log_inv, neg_neg]
    have h1 : Real.log ((ε' : ℝ) ^ k) ≤ Real.log (ε : ℝ) := by
      rw [Real.log_pow, hlog_neg, hlog_neg_ε]
      have hmul : Real.log (1 / (ε : ℝ)) ≤ (k : ℝ) * Real.log (1 / (ε' : ℝ)) :=
        (div_le_iff₀ hlogε').mp hk_ge
      linarith
    exact (Real.log_le_log_iff (pow_pos hε'0 k) hε0).mp h1
  have hpow_nn : (ε' ^ k : ℝ≥0) ≤ ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_pow]
    exact hpow_le
  have hstep : sabotageComplexity ε g ≤ k * sabotageComplexity ε' g :=
    (sabotageComplexity_antitone hpow_nn g).trans (sabotageComplexity_pow_le ε' k g)
  calc (sabotageComplexity ε g : ℝ)
      ≤ (k : ℝ) * (sabotageComplexity ε' g : ℝ) := by exact_mod_cast hstep
    _ ≤ (2 * ratio) * (sabotageComplexity ε' g : ℝ) :=
        mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)
    _ = 2 * (sabotageComplexity ε' g : ℝ) * ratio := by ring

/-! ### Fact `fact:RS>s`: Sabotage Complexity Lower Bounded by Sensitivity -/

/-- General sensitivity lower bound: `(1 - ε) · s(g) ≤ RS_ε(g)`. -/
theorem one_sub_mul_sensitivity_le_sabotageComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) :
    (1 - (ε : ℝ)) * (sensitivity g : ℝ) ≤ (sabotageComplexity ε g : ℝ) := by
  obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq ε g
  have hsens := (sabotageComputes_iff_forall_sensitive_miss_le μ ε g).mp hμ
  obtain ⟨x, -, hx⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (sensitivityAt g)
  rw [sensitivity, hx, sensitivityAt_eq_card]
  set S := sensitiveCoords g x
  -- For each sensitive coordinate `i ∈ S`, `Pr[i ∈ queries x] ≥ 1 - ε`.
  have hhit (i : ι) (hi : i ∈ S) :
      1 - (ε : ℝ) ≤ μ.weights.sum fun t w ↦ w * if i ∈ t.queries x then 1 else 0 := by
    have hmiss := hsens x i (mem_sensitiveCoords.mp hi)
    rw [StdSimplex.errorProb_eq_sum] at hmiss
    have hsum :
        (μ.weights.sum fun t w ↦ w * if i ∈ t.queries x then (1 : ℝ) else 0) +
          (μ.weights.sum fun t w ↦ w * if i ∈ t.queries x then (0 : ℝ) else 1) = 1 := by
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      have hpt (t : DecisionTree ι Unit) :
          μ.weights t * (if i ∈ t.queries x then (1 : ℝ) else 0) +
            μ.weights t * (if i ∈ t.queries x then (0 : ℝ) else 1) = μ.weights t := by
        split_ifs <;> ring
      simp_rw [hpt]
      exact μ.total
    linarith
  have htotal :
      (1 - (ε : ℝ)) * (S.card : ℝ) ≤
        μ.weights.sum fun t w ↦ w * ((t.queries x).card : ℝ) := by
    calc (1 - (ε : ℝ)) * (S.card : ℝ)
        = ∑ _i ∈ S, (1 - (ε : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, μ.weights.sum fun t w ↦ w * if i ∈ t.queries x then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hhit
      _ = μ.weights.sum fun t w ↦ w * ((S.filter fun i ↦ i ∈ t.queries x).card : ℝ) := by
          simp only [Finsupp.sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ ≤ μ.weights.sum fun t w ↦ w * ((t.queries x).card : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
          exact_mod_cast Finset.card_le_card (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  refine htotal.trans ?_
  rw [← hd]
  exact StdSimplex.sum_mul_le_of_forall_le fun t ht ↦ by
    exact_mod_cast (t.card_queries_le_depth x).trans (RandomizedDecisionTree.depth_le_depth ht)

/-- Fact `fact:RS>s` (`BK15`): `RS(g) = Ω(s(g))`, explicitly `2 · s(g) ≤ 3 · RS(g)`. -/
theorem two_mul_sensitivity_le_three_mul_sabotageComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) :
    2 * sensitivity g ≤ 3 * sabotageComplexityDefault g := by
  have h := one_sub_mul_sensitivity_le_sabotageComplexity (1 / 3 : ℝ≥0) g
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [sabotageComplexityDefault_eq]
  exact_mod_cast (by linarith :
    (2 * sensitivity g : ℝ) ≤ 3 * (sabotageComplexity (1 / 3) g : ℝ))

/-! ### Comparison with `R_{1/3}(g)` and Equivalence of `RS_ε(g)` and `RS_E(g)` -/

/-- Any randomized decision tree computing `g` with error `ε` solves sabotage with error `2 ε`. -/
theorem sabotageComplexity_two_mul_le_randomizedComplexity {ι : Type*} [Finite ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) :
    sabotageComplexity (2 * ε) g ≤ Cslib.QueryComplexity.randomizedComplexity ε g := by
  obtain ⟨μ, hμ, hd⟩ :=
    Cslib.QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := ε) g
  set μ' : RandomizedDecisionTree ι Unit := μ.map fun t ↦ t.map fun _ ↦ ()
  have hdepth : μ'.depth ≤ μ.depth := by
    refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht ↦ ?_
    obtain ⟨s, hs, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    rw [DecisionTree.depth_map]
    exact RandomizedDecisionTree.depth_le_depth hs
  have hsab : SabotageComputes μ' ((2 * ε : ℝ≥0) : ℝ) g := by
    intro x y hx hy
    rw [sabotageFailProb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    have hpt (t : DecisionTree ι Bool) :
        (if Distinguishes (t.map fun _ ↦ ()) x y then (0 : ℝ) else 1) ≤
          (if t.eval x = g x then 0 else 1) + (if t.eval y = g y then 0 else 1) := by
      by_cases hdist : Distinguishes (t.map fun _ ↦ ()) x y
      · rw [ite_eq_left hdist]
        split_ifs <;> norm_num
      · rw [ite_eq_right hdist]
        have heq : t.eval y = t.eval x := by
          refine t.eval_eq_of_forall_mem_queries fun i hi ↦ ?_
          by_contra hne
          exact hdist ⟨i, by rw [queries_map]; exact hi, Ne.symm hne⟩
        rw [heq, hx, hy]
        cases t.eval x <;> norm_num
    have hsum :
        (μ.weights.sum fun t w ↦
            w * if Distinguishes (t.map fun _ ↦ ()) x y then (0 : ℝ) else 1) ≤
          μ.errorProb g x + μ.errorProb g y := by
      rw [RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.errorProb_eq_sum]
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt t) (μ.weights_nonneg t)
    have hεx := hμ x
    have hεy := hμ y
    have h2 : ((2 * ε : ℝ≥0) : ℝ) = (ε : ℝ) + (ε : ℝ) := by push_cast; ring
    linarith
  exact (sabotageComplexity_le_depth hsab).trans (hdepth.trans hd.le)

/-- `RS(g) ≤ 3 · R(g)`. -/
theorem sabotageComplexityDefault_le_three_mul_randomizedComplexity {ι : Type*} [Finite ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    sabotageComplexityDefault g ≤ 3 * Cslib.QueryComplexity.randomizedComplexity (1 / 3) g := by
  have h1 := sabotageComplexity_one_third_le_three_mul_two_thirds g
  have h2 := sabotageComplexity_two_mul_le_randomizedComplexity (1 / 3 : ℝ≥0) g
  have h23 : (2 * (1 / 3 : ℝ≥0)) = (2 / 3 : ℝ≥0) := by
    rw [← NNReal.coe_inj]; norm_num
  rw [h23] at h2
  omega

/-- If `t` distinguishes `(x, y)` in at most `k` queries (`sabotageCost t x y ≤ k`), then
truncating `t` at depth `k` still distinguishes `(x, y)`. -/
theorem distinguishes_truncate_of_sabotageCost_le {ι β : Type*} [DecidableEq ι] (default : β) :
    ∀ {k : ℕ} {t : DecisionTree ι β} {x y : ι → Bool},
      Distinguishes t x y → sabotageCost t x y ≤ k →
        Distinguishes (truncate default k t) x y
  | 0, .leaf _, _, _, hdist, _ =>
      (not_distinguishes_leaf _ _ _ hdist).elim
  | 0, .node i t₀ t₁, x, y, _, hcost => by
      rw [sabotageCost_node] at hcost
      split_ifs at hcost <;> omega
  | k + 1, .leaf _, _, _, hdist, _ =>
      (not_distinguishes_leaf _ _ _ hdist).elim
  | k + 1, .node i t₀ t₁, x, y, hdist, hcost => by
      simp only [truncate, distinguishes_node_iff]
      by_cases hxi : x i ≠ y i
      · exact Or.inl hxi
      · right
        rw [sabotageCost_node, ite_eq_right hxi] at hcost
        simp only [distinguishes_node_iff, hxi, false_or] at hdist
        cases hx : x i
        · simp only [hx, Bool.cond_false] at hcost hdist ⊢
          exact distinguishes_truncate_of_sabotageCost_le default hdist (by omega)
        · simp only [hx, Bool.cond_true] at hcost hdist ⊢
          exact distinguishes_truncate_of_sabotageCost_le default hdist (by omega)

/-- Markov bound from expected sabotage complexity to bounded-error sabotage complexity:
for `ε > 0`, `RS_ε(g) ≤ RS_E(g) / ε`. -/
theorem sabotageComplexity_le_div_expectedSabotageComplexity {ι : Type*} [Finite ι] [DecidableEq ι]
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (g : (ι → Bool) → Bool) :
    (sabotageComplexity ε g : ℝ) ≤ expectedSabotageComplexity g / (ε : ℝ) := by
  refine (le_div_iff₀ hε).mpr (le_expectedSabotageComplexity fun μ c hc0 hμ hc ↦ ?_)
  set k : ℕ := Nat.floor (c / (ε : ℝ))
  have hk_gt : c / (ε : ℝ) < (k + 1 : ℕ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (c / (ε : ℝ))
  have hk_le : (k : ℝ) ≤ c / (ε : ℝ) := Nat.floor_le (div_nonneg hc0 hε.le)
  set μ' : RandomizedDecisionTree ι Unit :=
    μ.map fun t ↦ (truncate false k t).map fun _ ↦ ()
  have hdepth : μ'.depth ≤ k := by
    refine RandomizedDecisionTree.depth_le_iff.mpr fun s hs ↦ ?_
    obtain ⟨t, -, rfl⟩ := StdSimplex.exists_of_mem_support_map hs
    rw [DecisionTree.depth_map]
    exact depth_truncate_le false k t
  have hsab : SabotageComputes μ' (ε : ℝ) g := by
    intro x y hx hy
    have hmarkov : ((k + 1 : ℕ) : ℝ) * sabotageFailProb μ' x y ≤ expectedSabotageCost μ x y := by
      rw [sabotageFailProb_eq_sum, expectedSabotageCost_eq_sum, StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hcomp : t.Computes g := RandomizedDecisionTree.computes_zero_iff.mp hμ t ht
      have hdist_t : Distinguishes t x y := by
        by_contra hnot
        simp only [distinguishes_iff, not_exists, not_and, not_not] at hnot
        have hev := t.eval_eq_of_forall_mem_queries fun i hi ↦ (hnot i hi).symm
        rw [hcomp y, hcomp x, hx, hy] at hev
        exact Bool.noConfusion hev
      by_cases hd' : Distinguishes ((truncate false k t).map fun _ ↦ ()) x y
      · rw [ite_eq_left hd', mul_zero, mul_zero]
        exact mul_nonneg (μ.weights_nonneg t) (Nat.cast_nonneg _)
      · rw [ite_eq_right hd', mul_one]
        have hgt : k + 1 ≤ sabotageCost t x y := by
          by_contra hle
          push Not at hle
          have := distinguishes_truncate_of_sabotageCost_le false (k := k) hdist_t (by omega)
          exact hd' ((distinguishes_map_iff _ _ _ _).mpr this)
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (sabotageCost t x y : ℝ) := by exact_mod_cast hgt
        nlinarith [μ.weights_nonneg t]
    have hbound := hmarkov.trans (hc x y hx hy)
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hclt : c < ((k + 1 : ℕ) : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε).mp hk_gt
    nlinarith
  have hle_k : (sabotageComplexity ε g : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (sabotageComplexity_le_depth hsab).trans hdepth
  exact (le_div_iff₀ hε).mp (hle_k.trans hk_le)

/-- Exact sabotage cost of sequentially composing `t₁` with a continuation `t₂`. -/
theorem sabotageCost_bind_const {ι β γ : Type*} [DecidableEq ι] (t₁ : DecisionTree ι β)
    (t₂ : DecisionTree ι γ) (x y : ι → Bool) :
    sabotageCost (t₁.bind fun _ ↦ t₂) x y =
      sabotageCost t₁ x y + if Distinguishes t₁ x y then 0 else sabotageCost t₂ x y := by
  induction t₁ with
  | leaf b =>
    simp [DecisionTree.bind, sabotageCost_leaf, distinguishes_leaf_iff]
  | node i l r ihl ihr =>
    by_cases hxi : x i ≠ y i
    · simp [DecisionTree.node_bind, sabotageCost_node, distinguishes_node_iff, hxi]
    · have hdist : Distinguishes (.node i l r) x y ↔ Distinguishes (cond (x i) r l) x y := by
        simp [distinguishes_node_iff, hxi]
      simp only [DecisionTree.node_bind, sabotageCost_node, hxi, ↓reduceIte, hdist]
      cases x i
      · simp only [Bool.cond_false, ihl]; omega
      · simp only [Bool.cond_true, ihr]; omega

/-- Sequentially run `k` independent draws from `μ` followed by a fixed zero-error fallback tree
`t_end`. -/
@[expose] noncomputable def repeatSeqThen {ι : Type*} (μ : RandomizedDecisionTree ι Unit)
    (t_end : DecisionTree ι Bool) : ℕ → RandomizedDecisionTree ι Bool
  | 0 => StdSimplex.single t_end
  | k + 1 => (simplexProd μ (repeatSeqThen μ t_end k)).map fun p ↦ p.1.bind fun _ ↦ p.2

theorem computes_zero_repeatSeqThen {ι : Type*} (μ : RandomizedDecisionTree ι Unit)
    {t_end : DecisionTree ι Bool} {g : (ι → Bool) → Bool} (ht : t_end.Computes g) :
    ∀ k : ℕ, (repeatSeqThen μ t_end k).Computes 0 g
  | 0 => RandomizedDecisionTree.computes_single ht le_rfl
  | k + 1 => by
    refine RandomizedDecisionTree.computes_zero_iff.mpr fun t hmem ↦ ?_
    obtain ⟨⟨t₁, t₂⟩, hprod, rfl⟩ := StdSimplex.exists_of_mem_support_map hmem
    have ht₂ :=
      RandomizedDecisionTree.computes_zero_iff.mp (computes_zero_repeatSeqThen μ ht k) t₂
        (mem_support_simplexProd hprod).2
    intro x
    rw [DecisionTree.eval_bind]
    exact ht₂ x

/-- Exact geometric recurrence for the expected sabotage cost of `repeatSeqThen`. -/
theorem expectedSabotageCost_repeatSeqThen_succ {ι : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (t_end : DecisionTree ι Bool) (k : ℕ)
    (x y : ι → Bool) :
    expectedSabotageCost (repeatSeqThen μ t_end (k + 1)) x y =
      expectedSabotageCost μ x y +
        sabotageFailProb μ x y * expectedSabotageCost (repeatSeqThen μ t_end k) x y := by
  rw [expectedSabotageCost_eq_sum, repeatSeqThen, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    sum_simplexProd]
  have hinner (t₁ : DecisionTree ι Unit) (w₁ : ℝ) :
      ((repeatSeqThen μ t_end k).weights.sum fun t₂ w₂ ↦
        w₁ * w₂ * (sabotageCost (t₁.bind fun _ ↦ t₂) x y : ℝ)) =
      w₁ * (sabotageCost t₁ x y : ℝ) +
        (w₁ * if Distinguishes t₁ x y then (0 : ℝ) else 1) *
          expectedSabotageCost (repeatSeqThen μ t_end k) x y := by
    have hpt (t₂ : DecisionTree ι Bool) (w₂ : ℝ) :
        w₁ * w₂ * (sabotageCost (t₁.bind fun _ ↦ t₂) x y : ℝ) =
          w₂ * (w₁ * (sabotageCost t₁ x y : ℝ)) +
            (w₁ * if Distinguishes t₁ x y then (0 : ℝ) else 1) *
              (w₂ * (sabotageCost t₂ x y : ℝ)) := by
      rw [sabotageCost_bind_const, Nat.cast_add]
      by_cases hdist : Distinguishes t₁ x y
      · simp [hdist]; ring
      · simp [hdist]; ring
    simp only [Finsupp.sum, hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have htot : ∑ t₂ ∈ (repeatSeqThen μ t_end k).weights.support,
        (repeatSeqThen μ t_end k).weights t₂ = 1 := (repeatSeqThen μ t_end k).total
    rw [htot, one_mul]
    rfl
  simp_rw [hinner]
  rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    expectedSabotageCost_eq_sum, sabotageFailProb_eq_sum]
  rfl

/-- Closed-form upper bound on `expectedSabotageCost (repeatSeqThen μ t_end k)`:
if `e = sabotageFailProb μ x y < 1`, then
`RS_E(repeatSeqThen μ t_end k, x, y) ≤ RS_E(μ, x, y) / (1 - e) + e^k · t_end.depth`. -/
theorem expectedSabotageCost_repeatSeqThen_le {ι : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (t_end : DecisionTree ι Bool) (x y : ι → Bool)
    {c e : ℝ} (hc : expectedSabotageCost μ x y ≤ c) (he : sabotageFailProb μ x y ≤ e)
    (he0 : 0 ≤ e) (he1 : e < 1) :
    ∀ k : ℕ, expectedSabotageCost (repeatSeqThen μ t_end k) x y ≤
      c / (1 - e) + e ^ k * (t_end.depth : ℝ)
  | 0 => by
    rw [repeatSeqThen, expectedSabotageCost, StdSimplex.weights_single,
      Finsupp.sum_single_index (zero_mul _), one_mul, pow_zero, one_mul]
    have hc0 : 0 ≤ c := (expectedSabotageCost_nonneg μ x y).trans hc
    have hdiv : 0 ≤ c / (1 - e) := div_nonneg hc0 (sub_nonneg.mpr he1.le)
    have hle : (sabotageCost t_end x y : ℝ) ≤ (t_end.depth : ℝ) := by
      exact_mod_cast (sabotageCost_le_cost t_end x y).trans (t_end.cost_le_depth x)
    linarith
  | k + 1 => by
    rw [expectedSabotageCost_repeatSeqThen_succ]
    have ih := expectedSabotageCost_repeatSeqThen_le μ t_end x y hc he he0 he1 k
    have hnn := expectedSabotageCost_nonneg (repeatSeqThen μ t_end k) x y
    have hstep :
        expectedSabotageCost μ x y +
          sabotageFailProb μ x y * expectedSabotageCost (repeatSeqThen μ t_end k) x y ≤
          c + e * (c / (1 - e) + e ^ k * (t_end.depth : ℝ)) := by
      have h1 : sabotageFailProb μ x y * expectedSabotageCost (repeatSeqThen μ t_end k) x y ≤
          e * expectedSabotageCost (repeatSeqThen μ t_end k) x y :=
        mul_le_mul_of_nonneg_right he hnn
      have h2 : e * expectedSabotageCost (repeatSeqThen μ t_end k) x y ≤
          e * (c / (1 - e) + e ^ k * (t_end.depth : ℝ)) :=
        mul_le_mul_of_nonneg_left ih he0
      linarith
    refine hstep.trans_eq ?_
    have h1e : 1 - e ≠ 0 := (sub_pos.mpr he1).ne'
    rw [pow_succ']
    field_simp [h1e]
    ring

/-- Converse equivalence between expected and bounded-error sabotage complexity:
for `ε < 1`, `(1 - ε) · RS_E(g) ≤ RS_ε(g)`. -/
theorem one_sub_mul_expectedSabotageComplexity_le_sabotageComplexity {ι : Type*} [Finite ι]
    [DecidableEq ι] {ε : ℝ≥0} (hε1 : (ε : ℝ) < 1) (g : (ι → Bool) → Bool) :
    (1 - (ε : ℝ)) * expectedSabotageComplexity g ≤ (sabotageComplexity ε g : ℝ) := by
  obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq ε g
  obtain ⟨t_end, ht_end, -⟩ := DecisionTree.exists_computes_depth_eq_complexity g
  have h1e : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
  have hle_all (k : ℕ) :
      expectedSabotageComplexity g ≤
        (sabotageComplexity ε g : ℝ) / (1 - (ε : ℝ)) + (ε : ℝ) ^ k * (t_end.depth : ℝ) := by
    refine expectedSabotageComplexity_le
      (add_nonneg (div_nonneg (Nat.cast_nonneg _) h1e.le)
        (mul_nonneg (pow_nonneg ε.coe_nonneg k) (Nat.cast_nonneg _)))
      (computes_zero_repeatSeqThen μ ht_end k) ?_
    intro x y hx hy
    have hcost : expectedSabotageCost μ x y ≤ (sabotageComplexity ε g : ℝ) := by
      rw [← hd]
      exact StdSimplex.sum_mul_le_of_forall_le fun t ht ↦ by
        exact_mod_cast (sabotageCost_le_cost t x y).trans
          ((t.cost_le_depth x).trans (RandomizedDecisionTree.depth_le_depth ht))
    exact expectedSabotageCost_repeatSeqThen_le μ t_end x y hcost (hμ x y hx hy)
      ε.coe_nonneg hε1 k
  -- Let `k → ∞`: since `ε < 1`, `ε ^ k * t_end.depth → 0`.
  have hle_div : expectedSabotageComplexity g ≤ (sabotageComplexity ε g : ℝ) / (1 - (ε : ℝ)) := by
    by_contra hgt
    push Not at hgt
    set gap := expectedSabotageComplexity g - (sabotageComplexity ε g : ℝ) / (1 - (ε : ℝ))
    have hgap : 0 < gap := sub_pos.mpr hgt
    have htend : Filter.Tendsto (fun k : ℕ ↦ (ε : ℝ) ^ k * (t_end.depth : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ε.coe_nonneg hε1).mul_const
        (t_end.depth : ℝ)
    have hev := (Metric.tendsto_atTop.mp htend) gap hgap
    obtain ⟨k, hk⟩ := hev
    have hdist := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (pow_nonneg ε.coe_nonneg k) (Nat.cast_nonneg _))] at hdist
    have := hle_all k
    linarith
  linarith [(le_div_iff₀ h1e).mp hle_div]

/-- Concrete equivalence for `ε = 1 / 3`: `2 · RS_E(g) ≤ 3 · RS(g)`. -/
theorem two_mul_expectedSabotageComplexity_le_three_mul_sabotageComplexity {ι : Type*} [Finite ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    2 * expectedSabotageComplexity g ≤ 3 * (sabotageComplexityDefault g : ℝ) := by
  have h := one_sub_mul_expectedSabotageComplexity_le_sabotageComplexity
    (ε := (1 / 3 : ℝ≥0)) (by norm_num) g
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [sabotageComplexityDefault]
  linarith

end Papers.arxiv_2401_15352
