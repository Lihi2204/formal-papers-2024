module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import Papers.arxiv_2401_13066.Defs

import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2401_13066.Predictors

/-!
# Section 3 (Part I): Weighted Test Predictors and Universal Sequential Tests

Provides the shared computability, prefix-sum, weighted test predictor (`weightedTestPredictor`),
and universal word sequential test (`universalWordTest`) machinery for Section 3 of Lenhart K.
Schubert, *Predictability and Randomness* (`arXiv:2401.13066v1`):

- Basic logarithm, real/EReal, computability, and predictor/distribution helpers (`logb2_le`,
  `logb2_pow`, `zpow_neg_nat`, `exp_half_le_two`, `limsup_eq_top_of_forall_coe`,
  `primrec_nat_pow`, `primrec_list_getD`, `rePred_exists`, `lowerRatApprox`,
  `isIncrementable_of_isRecursiveRealFn`, `mlSeqTestFor_of_predictor_ratio`,
  `mlSeqTestFor_bddAbove`, `mem_of_le_criticalLevel`, `criticalLevel_mono_of_pos`).
- General weighted test predictor construction `weightedTestPredictor` with additivity
  (`weightedTestPredictor_isAdditivePredictor`), incrementability
  (`weightedTestPredictor_isIncrementable`), and pointwise lower bound
  (`weightedTestPredictor_ge_self`).
- Universal sequential word test `universalWordTest`, its Martin-Löf test property
  (`isMLSeqTest_universalWordTest`), and additive dominance over every `IsMLSeqTest`
  (`universalWordTest_dominates`).

## Source correspondence

- `main.tex`:
  - Construction and monotonicity/convergence of `q(x, n)` and `p'(x)` (`main.tex:786-872`)
  - Universal sequential test `U` (`main.tex:891-897`, `994-1003`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

/-! ### Computability, Logarithm, and Real/EReal Helpers -/

lemma logb2_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Real.logb 2 a ≤ Real.logb 2 b :=
  (Real.logb_le_logb one_lt_two ha (ha.trans_le hab)).mpr hab

lemma logb2_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

lemma zpow_neg_nat (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]

lemma exp_half_le_two : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹) (Real.exp_pos (1 / 2 : ℝ)).le
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul; linarith

lemma limsup_eq_top_of_forall_coe {f : ℕ → EReal}
    (h : ∀ r : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r : EReal) ≤ f n) : limsup f atTop = ⊤ := by
  refine top_le_iff.mp (le_of_forall_lt fun (a : EReal) ha ↦ ?_)
  rcases eq_or_lt_of_le (bot_le : (⊥ : EReal) ≤ a) with rfl | hbot
  · obtain ⟨N, hN⟩ := h 0
    exact (EReal.bot_lt_coe 0).trans_le
      (le_limsup_of_frequently_le ((eventually_atTop.mpr ⟨N, hN⟩).frequently))
  · obtain ⟨r, har, _⟩ := EReal.exists_between_coe_real ha; obtain ⟨N, hN⟩ := h r
    exact har.trans_le (le_limsup_of_frequently_le ((eventually_atTop.mpr ⟨N, hN⟩).frequently))

lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ ↦ a ^ b) :=
  Primrec.of_eq (Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).to₂) fun p ↦ by
    induction p.2 with | zero => rfl | succ b ih => simp [pow_succ, ← ih]

lemma primrec_list_getD {α : Type*} [Primcodable α] :
    Primrec (fun p : (List α × ℕ) × α ↦ p.1.1.getD p.1.2 p.2) :=
  (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    Primrec.snd).of_eq fun p ↦ by simp [List.getD_eq_getElem?_getD]

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α)
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β] {R : α × β → Prop}
    (hR : ComputablePred R) : REPred (fun a : α ↦ ∃ b : β, R (a, b)) := by
  classical
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hR
  let g : α × ℕ → Bool := fun an ↦
    Option.casesOn (Encodable.decode (α := β) an.2) false (fun b ↦ f (an.1, b))
  have hg : Computable g :=
    Computable.option_casesOn (Computable.decode.comp Computable.snd) (Computable.const false)
      (hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  have hdom : ∀ a : α, (Nat.rfind (fun n ↦ (pure (g (a, n)) : Part Bool))).Dom ↔
      ∃ b : β, R (a, b) := by
    intro a; let p : ℕ →. Bool := fun n ↦ pure (g (a, n))
    change (Nat.rfind p).Dom ↔ _
    rw [Nat.rfind_dom]; refine ⟨fun ⟨n, hn, _⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · dsimp [p, g] at hn; cases hdec : Encodable.decode (α := β) n with
      | none => simp only [hdec, Part.mem_some_iff] at hn; cases hn
      | some b =>
        simp only [hdec, Part.mem_some_iff] at hn
        exact ⟨b, (congr_fun hfeq (a, b)).mpr hn.symm⟩
    · have hex : ∃ n, true ∈ p n :=
        ⟨Encodable.encode b, by simp [p, g, Encodable.encodek, (congr_fun hfeq (a, b)).mp hb]⟩
      exact ⟨Nat.find hex, Nat.find_spec hex, fun {m} _ ↦ by simp [p]⟩
  exact (Partrec.rfind hg.partrec.to₂).dom_re.of_eq hdom

private lemma computable_rat_max {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a ↦ max (f a) (g a)) :=
  (Computable.cond (Computability.computablePred_rat_le.decide.comp (hf.pair hg)) hg hf).of_eq
    fun a ↦ by simp [max_def]

private lemma computable_rat_min {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a ↦ min (f a) (g a)) :=
  (Computable.cond (Computability.computablePred_rat_le.decide.comp (hf.pair hg)) hf hg).of_eq
    fun a ↦ by simp [min_def]

private def runningMaxRat {α : Type*} (f : α → ℕ → ℚ) (a : α) : ℕ → ℚ
  | 0 => f a 0
  | n + 1 => max (runningMaxRat f a n) (f a (n + 1))

private lemma monotone_runningMaxRat {α : Type*} (f : α → ℕ → ℚ) (a : α) :
    Monotone (runningMaxRat f a) := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma le_runningMaxRat {α : Type*} (f : α → ℕ → ℚ) (a : α) (n : ℕ) :
    f a n ≤ runningMaxRat f a n := by
  cases n with | zero => exact le_rfl | succ _ => exact le_max_right _ _

private lemma runningMaxRat_le_of_forall_le {α : Type*} {f : α → ℕ → ℚ} {a : α} {B : ℝ}
    (hB : ∀ k : ℕ, (f a k : ℝ) ≤ B) (n : ℕ) : (runningMaxRat f a n : ℝ) ≤ B := by
  induction n with
  | zero => exact hB 0
  | succ n ih => rw [runningMaxRat, Rat.cast_max]; exact max_le ih (hB (n + 1))

private lemma runningMaxRat_le_of_forall_le_rat {α : Type*} {f : α → ℕ → ℚ} {a : α} {B : ℚ}
    (hB : ∀ k : ℕ, f a k ≤ B) (n : ℕ) : runningMaxRat f a n ≤ B := by
  induction n with
  | zero => exact hB 0
  | succ n ih => rw [runningMaxRat]; exact max_le ih (hB (n + 1))

private lemma computable_runningMaxRat {α : Type*} [Primcodable α] {f : α → ℕ → ℚ}
    (hf : Computable₂ f) : Computable₂ (runningMaxRat f) := by
  have hstep : Computable (fun p : (α × ℕ) × (ℕ × ℚ) ↦ max p.2.2 (f p.1.1 (p.2.1 + 1))) :=
    computable_rat_max (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec Computable.snd (hf.comp Computable.fst (Computable.const 0))
    hstep.to₂).to₂.of_eq fun ⟨a, n⟩ ↦ ?_
  induction n with | zero => rfl | succ n ih => simp [runningMaxRat, ← ih]

private lemma computable_rat_rangeSum {α : Type*} [Primcodable α] {N : α → ℕ}
    (hN : Computable N) {f : α → ℕ → ℚ} (hf : Computable₂ f) :
    Computable (fun a ↦ ∑ i ∈ Finset.range (N a), f a i) := by
  refine (Computable.nat_rec hN (Computable.const (0 : ℚ))
    (Computability.computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ ?_
  induction N a with | zero => simp | succ k ih => simp [Finset.sum_range_succ, ← ih]

/-! ### Basic Predictor, Distribution, and Redundancy Helpers -/

lemma recSeqDist_uniform : IsRecursiveSeqDist uniformDistribution :=
  isRecursiveSeqDist_iff.mpr ⟨isSeqDistribution_uniformDistribution, isRecursiveRealFn_iff.mpr
    ⟨fun x _ ↦ (2 : ℚ)⁻¹ ^ x.length, ((Computability.computable_rat_pow.comp
      (Computable.const (2 : ℚ)⁻¹) (Primrec.list_length.to_comp.comp Computable.fst)).comp
      (Computable.fst.pair Computable.snd)).to₂,
      fun x _ ↦ by simp [uniformDistribution_apply]⟩⟩

lemma incPred_uniform : IsIncrementablePredictor uniformDistribution :=
  isIncrementablePredictor_iff.mpr ⟨isSeqDistribution_uniformDistribution.isPredictor,
    isIncrementable_iff.mpr ⟨fun xn ↦ (2 : ℚ)⁻¹ ^ xn.1.length,
      underlies_iff.mpr ⟨Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Primrec.list_length.to_comp.comp Computable.fst),
        fun _ _ ↦ ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩,
        fun _ _ _ _ ↦ le_rfl, fun x ↦ by simp [uniformDistribution_apply]⟩⟩⟩

lemma wordRedundancyEReal_uniform (x : List Bool) :
    wordRedundancyEReal uniformDistribution x = (0 : EReal) := by
  rw [wordRedundancyEReal_def]
  have hpos : ¬ uniformDistribution x ≤ 0 := by simp [uniformDistribution_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), uniformDistribution_apply, inv_pow,
    Real.logb_inv, logb2_pow, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

lemma wordRedundancyEReal_le_length {p : List Bool → ℝ} (hp : IsPredictor p)
    (x : List Bool) : wordRedundancyEReal p x ≤ ((x.length : ℝ) : EReal) := by
  rw [wordRedundancyEReal_def]; split_ifs with hle
  · exact bot_le
  · push Not at hle; exact EReal.coe_le_coe_iff.mpr
      (by linarith [Real.logb_nonpos one_lt_two hle.le (hp.le_one x)])

lemma wordRedundancyEReal_eq_coe_of_pos {p : List Bool → ℝ} {x : List Bool}
    (hx : 0 < p x) :
    wordRedundancyEReal p x = (((x.length : ℝ) + Real.logb 2 (p x)) : EReal) := by
  rw [wordRedundancyEReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))]

lemma incPred_singleton_branch {z : ℕ → Bool} (hz : Computable z) :
    IsIncrementablePredictor (fun w : List Bool ↦
      if w = Computability.prefixWord z w.length then (1 : ℝ) else 0) := by
  refine isIncrementablePredictor_iff.mpr ⟨isPredictor_iff.mpr
    ⟨fun w ↦ by split_ifs <;> norm_num, fun w ↦ ?_⟩, isIncrementable_iff.mpr ?_⟩
  · have htake_eq : ∀ b : Bool, w ++ [b] = Computability.prefixWord z (w ++ [b]).length →
        w = Computability.prefixWord z w.length := fun b hb ↦ by
      have h := congr_arg (List.take w.length) hb
      rwa [List.take_append_of_le_length le_rfl, List.take_length, List.length_append,
        List.length_singleton, Computability.take_prefixWord z (Nat.le_succ w.length)] at h
    by_cases h0 : w ++ [false] = Computability.prefixWord z (w ++ [false]).length
    · have h1 : w ++ [true] ≠ Computability.prefixWord z (w ++ [true]).length := fun h1 ↦ by
        have h0' := h0; have h1' := h1
        simp only [List.length_append, List.length_singleton] at h0' h1'
        have heq := h0'.trans h1'.symm; simp at heq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd (htake_eq false h0) h), add_zero]
    · by_cases h1 : w ++ [true] = Computability.prefixWord z (w ++ [true]).length
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (htake_eq true h1) h), zero_add]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero]; split_ifs <;> norm_num
  · refine ⟨fun wn ↦ if wn.1 = Computability.prefixWord z wn.1.length then 1 else 0,
      underlies_iff.mpr ⟨?_, fun _ _ ↦ by dsimp; split_ifs <;> norm_num, fun _ _ _ _ ↦ le_rfl,
        fun w ↦ by dsimp; split_ifs <;> simp⟩⟩
    have hpred : Computable (fun wn : List Bool × ℕ ↦
        decide (wn.1 = Computability.prefixWord z wn.1.length)) :=
      Primrec.eq.decide.to_comp.comp Computable.fst
        ((Computability.computable_prefixWord hz).comp
          (Primrec.list_length.to_comp.comp Computable.fst))
    exact (Computable.cond hpred (Computable.const 1) (Computable.const 0)).of_eq fun wn ↦ by
      by_cases h : wn.1 = Computability.prefixWord z wn.1.length
      · rw [decide_eq_true h, Bool.cond_true, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      · rw [decide_eq_false h, Bool.cond_false, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]

lemma seqRedundancy_singleton_branch (z : ℕ → Bool) :
    seqRedundancy (fun w : List Bool ↦
      if w = Computability.prefixWord z w.length then (1 : ℝ) else 0) z = ⊤ := by
  rw [seqRedundancy_def]
  refine limsup_eq_top_of_forall_coe fun r ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine ⟨N, fun n hn ↦ ?_⟩; rw [wordRedundancyEReal_def]
  have heq : (if Computability.prefixWord z n =
      Computability.prefixWord z (Computability.prefixWord z n).length then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Computability.length_prefixWord]) h
  rw [heq, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr zero_lt_one)),
    Computability.length_prefixWord, Real.logb_one, EReal.coe_zero, add_zero]
  exact EReal.coe_le_coe_iff.mpr (hN.trans (Nat.cast_le.mpr hn))

/-! ### Prefix Extensions and Kraft-Type Sums -/

private noncomputable def extWordsFinset (y : List Bool) (N : ℕ) : Finset (List Bool) :=
  (Computability.stringsOfLength N).filter (fun w ↦ y <+: w)

private lemma mem_extWordsFinset {y w : List Bool} {N : ℕ} :
    w ∈ extWordsFinset y N ↔ w.length = N ∧ y <+: w := by
  simp [extWordsFinset, Computability.mem_stringsOfLength]

private lemma extWordsFinset_self (y : List Bool) : extWordsFinset y y.length = {y} := by
  ext w; rw [mem_extWordsFinset, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, ⟨t, ht⟩⟩ ↦ ?_, fun h ↦ ⟨by simp [h], by simp [h]⟩⟩
  subst ht; have ht0 : t = [] := List.eq_nil_of_length_eq_zero
    (by rw [List.length_append] at hlen; omega); simp [ht0]

private lemma extWordsFinset_succ (y : List Bool) {N : ℕ} (hN : y.length ≤ N) :
    extWordsFinset y (N + 1) =
      (extWordsFinset y N).biUnion (fun u ↦ {u ++ [false], u ++ [true]}) := by
  ext w; simp only [mem_extWordsFinset, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hpref⟩ ↦ ?_, ?_⟩
  · induction w using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton u b _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      refine ⟨u, ⟨hlen, ?_⟩, by cases b <;> simp⟩
      rcases hpref with ⟨t, ht⟩; cases t using List.reverseRecOn with
      | nil =>
        simp only [List.append_nil] at ht
        have := congr_arg List.length ht; simp at this; omega
      | append_singleton t' c =>
        rw [← List.append_assoc] at ht; have h1 := congr_arg List.dropLast ht
        simp only [List.dropLast_concat] at h1; exact ⟨t', h1⟩
  · rintro ⟨u, ⟨rfl, hpref⟩, rfl | rfl⟩
    · exact ⟨by simp, hpref.trans (List.prefix_append u [false])⟩
    · exact ⟨by simp, hpref.trans (List.prefix_append u [true])⟩

private lemma disjoint_extWordsFinset {y₁ y₂ : List Bool}
    (hpf : ¬ y₁ <+: y₂ ∧ ¬ y₂ <+: y₁) (N : ℕ) :
    Disjoint (extWordsFinset y₁ N) (extWordsFinset y₂ N) := by
  rw [Finset.disjoint_left]; intro w hw₁ hw₂; rw [mem_extWordsFinset] at hw₁ hw₂
  rcases List.prefix_or_prefix_of_prefix hw₁.2 hw₂.2 with h12 | h21
  · exact hpf.1 h12
  · exact hpf.2 h21

private lemma disjoint_append_bool_pair (u₁ u₂ : List Bool) (hne : u₁ ≠ u₂) :
    Disjoint ({u₁ ++ [false], u₁ ++ [true]} : Finset (List Bool))
      {u₂ ++ [false], u₂ ++ [true]} := by
  rw [Finset.disjoint_left]; intro w hw₁ hw₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;>
    (have h1 := congr_arg List.dropLast h; simp only [List.dropLast_concat] at h1; exact hne h1)

private lemma seqDist_sum_extWordsFinset_eq {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    (y : List Bool) {N : ℕ} (hN : y.length ≤ N) : ∑ w ∈ extWordsFinset y N, p w = p y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN; clear hN; induction k with
  | zero => simp [extWordsFinset_self]
  | succ k ih =>
    rw [← Nat.add_assoc, extWordsFinset_succ y (Nat.le_add_right y.length k),
      Finset.sum_biUnion (fun u₁ _ u₂ _ hne ↦ disjoint_append_bool_pair u₁ u₂ hne)]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans ih
    rw [Finset.sum_pair (by simp)]; exact hp.children_sum_eq u

private lemma pred_sum_prefixFree_le_aux {p : List Bool → ℝ} (hp : IsPredictor p) :
    ∀ (N : ℕ) (x : List Bool) (F : Finset (List Bool)),
      InformationTheory.IsPrefixFree (F : Set (List Bool)) →
      (∀ y ∈ F, x <+: y ∧ y.length ≤ x.length + N) → ∑ y ∈ F, p y ≤ p x := by
  classical
  intro N; induction N with
  | zero =>
    intro x F _ hFsub
    have hsub : F ⊆ {x} := fun y hy ↦ Finset.mem_singleton.mpr <| by
      obtain ⟨⟨t, rfl⟩, hlen⟩ := hFsub y hy
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hlen; omega)
      simp [ht]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hp.nonneg y).trans (by simp)
  | succ N ih =>
    intro x F hFpf hFsub; by_cases hxF : x ∈ F
    · have hsub : F ⊆ {x} := fun y hy ↦ Finset.mem_singleton.mpr
        (hFpf x (Finset.mem_coe.mpr hxF) y (Finset.mem_coe.mpr hy) (hFsub y hy).1).symm
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hp.nonneg y).trans (by simp)
    · let F₀ := F.filter (fun y ↦ x ++ [false] <+: y)
      let F₁ := F.filter (fun y ↦ x ++ [true] <+: y)
      have hunion : F = F₀ ∪ F₁ := by
        ext y; simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hy ↦ ?_, fun h ↦ by rcases h with ⟨hy, _⟩ | ⟨hy, _⟩ <;> exact hy⟩
        obtain ⟨⟨t, rfl⟩, _⟩ := hFsub y hy; cases t with
        | nil => exact absurd (by simpa using hy) hxF
        | cons b ts => cases b <;> [exact Or.inl ⟨hy, ts, by simp⟩; exact Or.inr ⟨hy, ts, by simp⟩]
      have hdisj : Disjoint F₀ F₁ := by
        rw [Finset.disjoint_left]; intro y hy₀ hy₁; simp only [F₀, F₁, Finset.mem_filter] at hy₀ hy₁
        rcases hy₀.2 with ⟨t₀, ht₀⟩; rcases hy₁.2 with ⟨t₁, ht₁⟩
        have hget := congr_arg (fun l : List Bool ↦ l[x.length]?) (ht₀.trans ht₁.symm); simp at hget
      have hpf_sub : ∀ (G : Finset (List Bool)), G ⊆ F →
          InformationTheory.IsPrefixFree (G : Set (List Bool)) := fun G hGF a ha b hb ↦
        hFpf a (Finset.mem_coe.mpr (hGF (Finset.mem_coe.mp ha)))
          b (Finset.mem_coe.mpr (hGF (Finset.mem_coe.mp hb)))
      rw [hunion, Finset.sum_union hdisj]
      refine (add_le_add
        (ih (x ++ [false]) F₀ (hpf_sub F₀ (Finset.filter_subset _ _)) fun y hy ↦ ?_)
        (ih (x ++ [true]) F₁ (hpf_sub F₁ (Finset.filter_subset _ _)) fun y hy ↦ ?_)).trans
          (hp.children_sum_le x)
      · simp only [F₀, Finset.mem_filter] at hy
        exact ⟨hy.2, by have := (hFsub y hy.1).2; simp at this ⊢; omega⟩
      · simp only [F₁, Finset.mem_filter] at hy
        exact ⟨hy.2, by have := (hFsub y hy.1).2; simp at this ⊢; omega⟩

private lemma pred_sum_prefixFree_le_one {p : List Bool → ℝ} (hp : IsPredictor p)
    {F : Finset (List Bool)} (hF : InformationTheory.IsPrefixFree (F : Set (List Bool))) :
    ∑ y ∈ F, p y ≤ 1 :=
  (pred_sum_prefixFree_le_aux hp (F.sup List.length) [] F hF
    fun y hy ↦ ⟨List.nil_prefix, by simpa using Finset.le_sup hy⟩).trans (hp.le_one [])

/-! ### Incrementability of Recursive Functions & Critical-Level Bounds -/

/-- Clamped lower rational approximation `max 0 (min 1 (μ(x, k) - 2⁻ᵏ))` in `[0, 1]`. -/
def lowerRatApprox (μ : List Bool → ℕ → ℚ) (x : List Bool) (k : ℕ) : ℚ :=
  max 0 (min 1 (μ x k - (2 : ℚ)⁻¹ ^ k))

lemma computable_lowerRatApprox {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ (lowerRatApprox μ) :=
  (computable_rat_max (Computable.const 0)
    (computable_rat_min (Computable.const 1)
      (Computability.computable_rat_sub.comp (hμ.comp Computable.fst Computable.snd)
        (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.snd)))).to₂

lemma lowerRatApprox_bounds (μ : List Bool → ℕ → ℚ) (x : List Bool) (k : ℕ) :
    0 ≤ lowerRatApprox μ x k ∧ lowerRatApprox μ x k ≤ 1 := by
  dsimp [lowerRatApprox]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma lowerRatApprox_le {p : List Bool → ℝ} (hp : IsPredictor p)
    {μ : List Bool → ℕ → ℚ} (hμ : ∀ x ℓ, |p x - (μ x ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)))
    (x : List Bool) (k : ℕ) : (lowerRatApprox μ x k : ℝ) ≤ p x := by
  have herr := (abs_le.mp (hμ x k)).1; rw [zpow_neg_nat] at herr; dsimp [lowerRatApprox]; push_cast
  exact max_le (hp.nonneg x) ((min_le_right _ _).trans (by linarith))

lemma tendsto_lowerRatApprox {p : List Bool → ℝ} (hp : IsPredictor p)
    {μ : List Bool → ℕ → ℚ} (hμ : ∀ x ℓ, |p x - (μ x ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)))
    (x : List Bool) : Tendsto (fun k : ℕ ↦ (lowerRatApprox μ x k : ℝ)) atTop (𝓝 (p x)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (p x - a) / 2)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
    have herr := (abs_le.mp (hμ x m)).1; have herr2 := (abs_le.mp (hμ x m)).2
    rw [zpow_neg_nat] at herr herr2
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hm
    dsimp [lowerRatApprox]; push_cast
    rw [min_eq_right (by linarith [hp.le_one x])]
    exact lt_max_of_lt_right (by linarith)
  · exact eventually_atTop.mpr ⟨0, fun m _ ↦ (lowerRatApprox_le hp hμ x m).trans_lt hb⟩

lemma isIncrementable_of_isRecursiveRealFn {p : List Bool → ℝ} (hp : IsPredictor p)
    (hrec : IsRecursiveRealFn p) : IsIncrementable p := by
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hrec
  refine isIncrementable_iff.mpr ⟨fun xn ↦ runningMaxRat (lowerRatApprox μ) xn.1 xn.2,
    underlies_iff.mpr ⟨(computable_runningMaxRat (computable_lowerRatApprox hμ_comp)).comp
      Computable.fst Computable.snd, ?_, fun x ↦ monotone_runningMaxRat _ x, ?_⟩⟩
  · intro x n
    exact ⟨(lowerRatApprox_bounds μ x 0).1.trans (monotone_runningMaxRat _ x (Nat.zero_le n)),
      (Rat.cast_le (K := ℝ)).mp <| by
        rw [Rat.cast_one]; exact runningMaxRat_le_of_forall_le
          (fun k ↦ (lowerRatApprox_le hp hμ_err x k).trans (hp.le_one x)) n⟩
  · intro x; refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_order.mp (tendsto_lowerRatApprox hp hμ_err x)).1 a ha)
      exact eventually_atTop.mpr ⟨N, fun n hn ↦
        (hN n hn).trans_le (Rat.cast_mono (le_runningMaxRat _ x n))⟩
    · exact eventually_atTop.mpr ⟨0, fun n _ ↦
        (runningMaxRat_le_of_forall_le (fun k ↦ lowerRatApprox_le hp hμ_err x k) n).trans_lt hb⟩

private lemma summable_of_length_eq {α : Type*} (f : List Bool → α) [AddCommMonoid α]
    [TopologicalSpace α] (n : ℕ) (P : List Bool → Prop) :
    Summable (fun y : {x : List Bool // x.length = n ∧ P x} ↦ f y.1) := by
  classical
  have : Fintype {x : List Bool // x.length = n ∧ P x} :=
    Fintype.subtype ((Computability.stringsOfLength n).filter P)
      (by simp [Computability.mem_stringsOfLength])
  exact (hasSum_fintype _).summable

private lemma tsum_subtype_length_eq {n : ℕ} (P : List Bool → Prop) [DecidablePred P]
    (f : List Bool → ℝ) :
    (∑' y : {x : List Bool // x.length = n ∧ P x}, f y.1) =
      ∑ x ∈ (Computability.stringsOfLength n).filter P, f x := by
  have : Fintype {x : List Bool // x.length = n ∧ P x} :=
    Fintype.subtype ((Computability.stringsOfLength n).filter P)
      (by simp [Computability.mem_stringsOfLength])
  rw [tsum_fintype]; refine Finset.sum_bij (fun y _ ↦ y.1)
    (fun y _ ↦ by simp [Computability.mem_stringsOfLength, y.2.1, y.2.2])
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ by
      simp only [Finset.mem_filter, Computability.mem_stringsOfLength] at hx
      exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

lemma mlSeqTestFor_bddAbove {p : List Bool → ℝ} (hp : IsPredictor p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {x : List Bool} (hx : 0 < p x) :
    BddAbove {m : ℕ | (x, m) ∈ V} := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨K, fun m hm ↦ ?_⟩; by_contra hlt; push Not at hlt
  have hnum := (isMLSeqTestFor_iff.mp hV).2.2.1 m x.length
  have hle : p x ≤ ∑' y : {y : List Bool // y.length = x.length ∧ (y, m) ∈ V}, p y.1 :=
    Summable.le_tsum (summable_of_length_eq p x.length _) ⟨x, rfl, hm⟩
      (fun y _ ↦ hp.nonneg y.1)
  have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hlt.le; linarith

lemma mem_of_le_criticalLevel {p : List Bool → ℝ} (hp : IsPredictor p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {x : List Bool} (hx : 0 < p x)
    {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ criticalLevel V x) : (x, m) ∈ V := by
  rw [criticalLevel_def] at hle
  have hne : {k : ℕ | (x, k) ∈ V}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, csSup_empty] at hle; simp at hle; omega
  have hmem : (x, sSup {k : ℕ | (x, k) ∈ V}) ∈ V :=
    Nat.sSup_mem hne (mlSeqTestFor_bddAbove hp hV hx)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle; rw [hd] at hmem; clear hle hd; induction d with
  | zero => simpa using hmem
  | succ d ih =>
    rw [← Nat.add_assoc] at hmem; exact ih ((isMLSeqTestFor_iff.mp hV).2.1 x (m + d) hmem)

lemma criticalLevel_mono_of_pos {p : List Bool → ℝ} (hp : IsPredictor p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {u v : List Bool} (huv : u <+: v)
    (hv : 0 < p v) : criticalLevel V u ≤ criticalLevel V v := by
  rw [criticalLevel_def, criticalLevel_def]
  by_cases hne : {m : ℕ | (u, m) ∈ V}.Nonempty
  · exact csSup_le_csSup (mlSeqTestFor_bddAbove hp hV hv) hne fun m hm ↦ by
      obtain ⟨t, rfl⟩ := huv; exact (isMLSeqTestFor_iff.mp hV).2.2.2 u t m hm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-! ### Predictor-Ratio Tests & General Weighted Test Predictors -/

lemma mlSeqTestFor_of_predictor_ratio {p p' : List Bool → ℝ}
    (hp : IsRecursiveSeqDist p) (hp' : IsIncrementablePredictor p') :
    IsMLSeqTestFor p
      {xm : List Bool × ℕ | ∃ y : List Bool, y <+: xm.1 ∧ (2 : ℝ) ^ xm.2 * p y < p' y} := by
  classical
  let V : Set (List Bool × ℕ) :=
    {xm : List Bool × ℕ | ∃ y : List Bool, y <+: xm.1 ∧ (2 : ℝ) ^ xm.2 * p y < p' y}
  obtain ⟨hp_dist, hp_rec⟩ := isRecursiveSeqDist_iff.mp hp
  have hp_pred := hp_dist.isPredictor
  obtain ⟨hp'_pred, hp'_inc⟩ := isIncrementablePredictor_iff.mp hp'
  refine isMLSeqTestFor_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hp_rec
    obtain ⟨g, hg_und⟩ := isIncrementable_iff.mp hp'_inc
    obtain ⟨hg_comp, _, hg_mono, hg_tend⟩ := underlies_iff.mp hg_und
    let lhsQ : (List Bool × ℕ) × (List Bool × (ℕ × ℕ)) → ℚ := fun q ↦
      (2 : ℚ) ^ q.1.2 * (μ q.2.1 q.2.2.1 + (2 : ℚ)⁻¹ ^ q.2.2.1)
    let rhsQ : (List Bool × ℕ) × (List Bool × (ℕ × ℕ)) → ℚ := fun q ↦ g (q.2.1, q.2.2.2)
    let R : (List Bool × ℕ) × (List Bool × (ℕ × ℕ)) → Prop := fun q ↦
      q.2.1 <+: q.1.1 ∧ lhsQ q < rhsQ q
    have hR_comp : ComputablePred R := by
      have hpref : PrimrecPred (fun q : (List Bool × ℕ) × (List Bool × (ℕ × ℕ)) ↦
          q.2.1 <+: q.1.1) :=
        List.primrecRel_isPrefix.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
      have hlhs : Computable lhsQ :=
        Computability.computable_rat_mul.comp
          (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ))
            (Computable.snd.comp Computable.fst))
          (Computability.computable_rat_add.comp
            (hμ_comp.comp (Computable.fst.comp Computable.snd)
              (Computable.fst.comp (Computable.snd.comp Computable.snd)))
            (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
              (Computable.fst.comp (Computable.snd.comp Computable.snd))))
      have hrhs : Computable rhsQ :=
        hg_comp.comp ((Computable.fst.comp Computable.snd).pair
          (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      obtain ⟨_, h1⟩ := hpref.computablePred
      obtain ⟨_, h2⟩ := Computability.computablePred_rat_lt
      exact ⟨inferInstance,
        (Primrec.and.to_comp.comp h1 (h2.comp (hlhs.pair hrhs))).of_eq fun q ↦ by
          dsimp [R]; simp only [Bool.decide_and]; congr 1; congr 1⟩
    refine (rePred_exists hR_comp).of_eq fun xm ↦ ?_; simp only [R, lhsQ, rhsQ]
    refine ⟨fun ⟨b, hyx, hq⟩ ↦ ?_, fun ⟨y, hyx, hlt⟩ ↦ ?_⟩
    · have herr := (abs_le.mp (hμ_err b.1 b.2.1)).2; rw [zpow_neg_nat] at herr
      have hqR := (Rat.cast_strictMono (K := ℝ)) hq; push_cast at hqR
      have hg_le : (g (b.1, b.2.2) : ℝ) ≤ p' b.1 := ge_of_tendsto (hg_tend b.1)
        (eventually_atTop.mpr ⟨b.2.2, fun _ hnm ↦ Rat.cast_mono (hg_mono b.1 hnm)⟩)
      have hmul_p : (2 : ℝ) ^ xm.2 * p b.1 ≤
          (2 : ℝ) ^ xm.2 * ((μ b.1 b.2.1 : ℝ) + (2 : ℝ)⁻¹ ^ b.2.1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact ⟨b.1, hyx, by linarith⟩
    · have hdiff : 0 < p' y - (2 : ℝ) ^ xm.2 * p y := sub_pos.mpr hlt
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
        (by positivity : 0 < (p' y - (2 : ℝ) ^ xm.2 * p y) / (4 * (2 : ℝ) ^ xm.2))
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      have herr := (abs_le.mp (hμ_err y k)).1; rw [zpow_neg_nat] at herr
      have hmul : (2 : ℝ) ^ xm.2 * (2 : ℝ)⁻¹ ^ k < (p' y - (2 : ℝ) ^ xm.2 * p y) / 4 := by
        have h1 := mul_lt_mul_of_pos_left hk (by positivity : (0 : ℝ) < 4 * (2 : ℝ) ^ xm.2)
        rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
      have hlt_y : (2 : ℝ) ^ xm.2 * ((μ y k : ℝ) + (2 : ℝ)⁻¹ ^ k) < p' y := by
        have h1 : (2 : ℝ) ^ xm.2 * ((μ y k : ℝ) + (2 : ℝ)⁻¹ ^ k) ≤
            (2 : ℝ) ^ xm.2 * (p y + 2 * (2 : ℝ)⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (2 : ℝ) ^ xm.2 * (p y + 2 * (2 : ℝ)⁻¹ ^ k) =
            (2 : ℝ) ^ xm.2 * p y + 2 * ((2 : ℝ) ^ xm.2 * (2 : ℝ)⁻¹ ^ k) := by ring
        linarith
      obtain ⟨n, hn⟩ := ((tendsto_order.mp (hg_tend y)).1
        ((2 : ℝ) ^ xm.2 * ((μ y k : ℝ) + (2 : ℝ)⁻¹ ^ k)) hlt_y).exists
      refine ⟨(y, (k, n)), hyx, (Rat.cast_lt (K := ℝ)).mp ?_⟩; push_cast; exact hn
  · intro x m ⟨y, hyx, hlt⟩
    exact ⟨y, hyx, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.le_succ m)) (hp_pred.nonneg y)) hlt⟩
  · intro m n
    let S : Set (List Bool) := {y : List Bool | y.length ≤ n ∧ (2 : ℝ) ^ m * p y < p' y}
    have hMfin : (Computability.minimalPrefixes S).Finite :=
      ((Computability.finite_length_lt (n + 1)).subset fun y hy ↦ by
        dsimp [S] at hy; exact Nat.lt_succ_of_le hy.1).subset
        (Computability.minimalPrefixes_subset S)
    let F : Finset (List Bool) := hMfin.toFinset
    have hFpf : InformationTheory.IsPrefixFree (F : Set (List Bool)) := by
      simpa [F] using Computability.isPrefixFree_minimalPrefixes S
    let A : Finset (List Bool) := (Computability.stringsOfLength n).filter (fun x ↦ (x, m) ∈ V)
    have hAeq : A = F.biUnion (fun y ↦ extWordsFinset y n) := by
      ext x; simp only [A, F, Finset.mem_filter, Computability.mem_stringsOfLength,
        Finset.mem_biUnion, Set.Finite.mem_toFinset, mem_extWordsFinset]
      refine ⟨fun ⟨hlen, y, hyx, hlt⟩ ↦ ?_, fun ⟨y, hyM, ⟨hlen, hyx⟩⟩ ↦ ?_⟩
      · obtain ⟨z, hzM, hzy⟩ := Computability.exists_mem_minimalPrefixes_isPrefix
          (show y ∈ S from ⟨hlen ▸ hyx.length_le, hlt⟩)
        exact ⟨z, hzM, hlen, hzy.trans hyx⟩
      · exact ⟨hlen, ⟨y, hyx, (Computability.minimalPrefixes_subset S hyM).2⟩⟩
    have hsumA : ∑ x ∈ A, p x = ∑ y ∈ F, p y := by
      rw [hAeq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun y hy ↦ seqDist_sum_extWordsFinset_eq hp_dist y
          (Computability.minimalPrefixes_subset S (hMfin.mem_toFinset.mp hy)).1
      · intro y₁ hy₁ y₂ hy₂ hne
        have hy₁M := hMfin.mem_toFinset.mp (Finset.mem_coe.mp hy₁)
        have hy₂M := hMfin.mem_toFinset.mp (Finset.mem_coe.mp hy₂)
        exact disjoint_extWordsFinset
          ⟨fun h12 ↦ hne (Computability.isPrefixFree_minimalPrefixes S y₁ hy₁M y₂ hy₂M h12),
            fun h21 ↦ hne.symm (Computability.isPrefixFree_minimalPrefixes S y₂ hy₂M y₁ hy₁M h21)⟩
          n
    rw [tsum_subtype_length_eq (fun x ↦ (x, m) ∈ V) p, hsumA]
    have hmul : (2 : ℝ) ^ m * ∑ y ∈ F, p y ≤ 1 := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun y hy ↦
        (Computability.minimalPrefixes_subset S (hMfin.mem_toFinset.mp hy)).2.le).trans
        (pred_sum_prefixFree_le_one hp'_pred hFpf)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [inv_pow]
    calc ∑ y ∈ F, p y = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * ∑ y ∈ F, p y) := by field_simp [hpos.ne']
      _ ≤ ((2 : ℝ) ^ m)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = ((2 : ℝ) ^ m)⁻¹ := mul_one _
  · intro x w m ⟨y, hyx, hlt⟩; exact ⟨y, hyx.trans (List.prefix_append x w), hlt⟩

private def testLevelStage (cV : Nat.Partrec.Code) (y : List Bool) (k : ℕ) : ℕ :=
  ((List.range (k + 1)).filter (fun m ↦
    (List.range (k + 1)).any (fun s ↦
      (cV.evaln s (Encodable.encode (y, m))).isSome))).foldr max 0

private lemma computable_testLevelStage (cV : Nat.Partrec.Code) :
    Computable₂ (testLevelStage cV) := by
  have heval : Primrec (fun sq : ℕ × (List Bool × ℕ) ↦
      (cV.evaln sq.1 (Encodable.encode (sq.2.1, sq.2.2))).isSome) :=
    Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.fst.pair (Primrec.const cV)).pair
        (Primrec.encode.comp ((Primrec.fst.comp Primrec.snd).pair
          (Primrec.snd.comp Primrec.snd)))))
  have hany_step : Primrec₂ (fun (q : (List Bool × ℕ) × ℕ) (sb : ℕ × Bool) ↦
      (cV.evaln sb.1 (Encodable.encode (q.1.1, q.2))).isSome || sb.2) :=
    (Primrec.or.comp (heval.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)).to₂
  have hany : Primrec (fun q : (List Bool × ℕ) × ℕ ↦
      (List.range (q.1.2 + 1)).foldr
        (fun s b ↦ (cV.evaln s (Encodable.encode (q.1.1, q.2))).isSome || b) false) :=
    Primrec.list_foldr
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const false) hany_step
  have hstep : Primrec₂ (fun (yk : List Bool × ℕ) (mc : ℕ × ℕ) ↦
      if (List.range (yk.2 + 1)).foldr
        (fun s b ↦ (cV.evaln s (Encodable.encode (yk.1, mc.1))).isSome || b) false = true
      then max mc.1 mc.2 else mc.2) :=
    (Primrec.ite (Primrec.eq.comp (hany.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.const true)) (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (Primrec.const 0) hstep).to_comp.to₂.of_eq fun ⟨y, k⟩ ↦ ?_
  have hfold : ∀ (l : List ℕ) (m : ℕ),
      (l.foldr (fun s b ↦ (cV.evaln s (Nat.pair (Encodable.encode y) m)).isSome || b) false =
        true) ↔
      l.any (fun s ↦ (cV.evaln s (Nat.pair (Encodable.encode y) m)).isSome) = true := by
    intro l m; induction l with
    | nil => simp
    | cons s ss ih =>
      simp only [List.foldr_cons, Bool.or_eq_true, List.any_cons]
      exact or_congr_right ih
  have houter : ∀ L : List ℕ,
      L.foldr (fun b s ↦
        if (List.range (k + 1)).any
            (fun s ↦ (cV.evaln s (Nat.pair (Encodable.encode y) b)).isSome) = true then
          max b s else s) 0 =
      (L.filter (fun m ↦
        (List.range (k + 1)).any
          (fun s ↦ (cV.evaln s (Nat.pair (Encodable.encode y) m)).isSome))).foldr max 0 := by
    intro L; induction L with
    | nil => rfl
    | cons m ms ih => simp only [List.filter_cons, List.foldr_cons, ih]; split_ifs <;> simp
  dsimp [testLevelStage]; simp only [hfold]; exact houter (List.range (k + 1))

private lemma testLevelStage_props {p : List Bool → ℝ} (hp : IsPredictor p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {cV : Nat.Partrec.Code}
    (hcV : ∀ (y : List Bool) (m : ℕ),
      (y, m) ∈ V ↔ ∃ s : ℕ, (cV.evaln s (Encodable.encode (y, m))).isSome = true) :
    (∀ y k, 0 < p y → testLevelStage cV y k ≤ criticalLevel V y) ∧
      (∀ y, 0 < p y →
        Tendsto (fun k : ℕ ↦ (testLevelStage cV y k : ℝ)) atTop (𝓝 (criticalLevel V y))) := by
  have hle : ∀ y k, 0 < p y → testLevelStage cV y k ≤ criticalLevel V y := by
    intro y k hpy
    have hsub : ∀ l : List ℕ, (∀ m ∈ l, (y, m) ∈ V) → l.foldr max 0 ≤ criticalLevel V y := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ihl =>
        simp only [List.foldr_cons, max_le_iff]
        refine ⟨?_, ihl fun m hm ↦ hl m (List.mem_cons_of_mem _ hm)⟩
        rw [criticalLevel_def]
        exact le_csSup (mlSeqTestFor_bddAbove hp hV hpy) (hl a List.mem_cons_self)
    refine hsub _ fun m hm ↦ ?_; simp only [List.mem_filter, List.any_eq_true] at hm
    obtain ⟨s, _, hs⟩ := hm.2; exact (hcV y m).mpr ⟨s, hs⟩
  refine ⟨hle, fun y hpy ↦ ?_⟩
  have hev : ∀ᶠ k in atTop, testLevelStage cV y k = criticalLevel V y := by
    by_cases hne : {m : ℕ | (y, m) ∈ V}.Nonempty
    · have hmem : (y, criticalLevel V y) ∈ V := by
        rw [criticalLevel_def]; exact Nat.sSup_mem hne (mlSeqTestFor_bddAbove hp hV hpy)
      obtain ⟨s₀, hs₀⟩ := (hcV y (criticalLevel V y)).mp hmem
      refine eventually_atTop.mpr ⟨max (criticalLevel V y) s₀, fun k hk ↦ ?_⟩
      refine le_antisymm (hle y k hpy) ?_
      have hmem_filt : criticalLevel V y ∈ (List.range (k + 1)).filter (fun m ↦
          (List.range (k + 1)).any (fun s ↦
            (cV.evaln s (Encodable.encode (y, m))).isSome)) := by
        simp only [List.mem_filter, List.mem_range, List.any_eq_true]
        exact ⟨Nat.lt_succ_of_le ((le_max_left _ _).trans hk),
          ⟨s₀, Nat.lt_succ_of_le ((le_max_right _ _).trans hk), hs₀⟩⟩
      have hle_fold : ∀ (l : List ℕ) {a : ℕ}, a ∈ l → a ≤ l.foldr max 0 := fun l a ha ↦ by
        induction l with
        | nil => simp at ha
        | cons b l ihl =>
          rcases List.mem_cons.mp ha with rfl | ha
          · exact le_max_left _ _
          · exact (ihl ha).trans (le_max_right _ _)
      exact hle_fold _ hmem_filt
    · have h0 : criticalLevel V y = 0 := by
        rw [criticalLevel_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero]
      exact eventually_atTop.mpr ⟨0, fun k _ ↦ le_antisymm (hle y k hpy) (h0 ▸ Nat.zero_le _)⟩
  exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk])

private noncomputable def weightedTestApprox (p : List Bool → ℝ) (V : Set (List Bool × ℕ))
    (f : ℕ → ℝ) (x : List Bool) (n : ℕ) : ℝ :=
  ∑ y ∈ extWordsFinset x (max (x.length + 1) n), f (criticalLevel V y) * p y

/-- Weighted test predictor `p'(x) = sup_n ∑_{y ⊒ x, |y|=max(|x|+1, n)} f(m_V(y)) p(y)`. -/
noncomputable def weightedTestPredictor (p : List Bool → ℝ) (V : Set (List Bool × ℕ))
    (f : ℕ → ℝ) (x : List Bool) : ℝ :=
  ⨆ n : ℕ, weightedTestApprox p V f x n

private lemma weightedTestApprox_step {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : ℕ → ℝ} (hf_mono : Monotone f)
    (x : List Bool) {N : ℕ} (hN : x.length ≤ N) :
    ∑ y ∈ extWordsFinset x N, f (criticalLevel V y) * p y ≤
      ∑ y ∈ extWordsFinset x (N + 1), f (criticalLevel V y) * p y := by
  have hp_pred := hp.isPredictor
  rw [extWordsFinset_succ x hN,
    Finset.sum_biUnion (fun u₁ _ u₂ _ hne ↦ disjoint_append_bool_pair u₁ u₂ hne)]
  refine Finset.sum_le_sum fun u _ ↦ ?_; rw [Finset.sum_pair (by simp)]
  have hstep (b : Bool) :
      f (criticalLevel V u) * p (u ++ [b]) ≤ f (criticalLevel V (u ++ [b])) * p (u ++ [b]) := by
    by_cases hb : 0 < p (u ++ [b])
    · exact mul_le_mul_of_nonneg_right
        (hf_mono (criticalLevel_mono_of_pos hp_pred hV (List.prefix_append u [b]) hb)) hb.le
    · have h0 : p (u ++ [b]) = 0 :=
        le_antisymm (not_lt.mp hb) (hp_pred.nonneg _); simp [h0]
  calc f (criticalLevel V u) * p u
      = f (criticalLevel V u) * (p (u ++ [false]) + p (u ++ [true])) := by
          rw [hp.children_sum_eq u]
    _ ≤ f (criticalLevel V (u ++ [false])) * p (u ++ [false]) +
          f (criticalLevel V (u ++ [true])) * p (u ++ [true]) := by
        linarith [hstep false, hstep true]

private lemma weightedTestApprox_mono {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : ℕ → ℝ} (hf_mono : Monotone f)
    (x : List Bool) : Monotone (weightedTestApprox p V f x) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_; dsimp [weightedTestApprox]
  by_cases hn : n < x.length + 1
  · rw [Nat.max_eq_left (by omega), Nat.max_eq_left (by omega)]
  · push Not at hn; rw [Nat.max_eq_right hn, Nat.max_eq_right (by omega)]
    exact weightedTestApprox_step hp hV hf_mono x (by omega)

private lemma weightedTestApprox_nil_le_one {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f 0) (hsumm : Summable (fun m : ℕ ↦ f m * (2 : ℝ)⁻¹ ^ (m + 1)))
    (hsum_le : ∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1) (n : ℕ) :
    weightedTestApprox p V f [] n ≤ 1 := by
  classical
  have hp_pred := hp.isPredictor
  let N := max 1 n; let K0 := (extWordsFinset [] N).sup (fun y ↦ criticalLevel V y)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp
    ((tendsto_order.mp hsumm.tendsto_atTop_zero).2 (ε / 2) (half_pos hε))
  let K := max K0 K1
  have hterm : ∀ y ∈ extWordsFinset [] N, f (criticalLevel V y) * p y ≤
      (f 0 + ∑ m ∈ Finset.Icc 1 K, if (y, m) ∈ V then (f m - f (m - 1)) else 0) * p y := by
    intro y hy; by_cases hpy : 0 < p y
    · refine mul_le_mul_of_nonneg_right ?_ hpy.le
      have hMyK : criticalLevel V y ≤ K :=
        (Finset.le_sup (f := fun z ↦ criticalLevel V z) hy).trans (le_max_left _ _)
      by_cases hMy0 : criticalLevel V y = 0
      · rw [hMy0]
        have hzero : ∀ m ∈ Finset.Icc 1 K, (y, m) ∉ V := fun m hm hmem ↦ by
          rw [Finset.mem_Icc] at hm
          have hle : m ≤ criticalLevel V y := by
            rw [criticalLevel_def]; exact le_csSup (mlSeqTestFor_bddAbove hp_pred hV hpy) hmem
          omega
        rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (hzero m hm)),
          add_zero]
      · have hMy_pos : 1 ≤ criticalLevel V y := Nat.one_le_iff_ne_zero.mpr hMy0
        have hiff : ∀ m ∈ Finset.Icc 1 K, (y, m) ∈ V ↔ m ≤ criticalLevel V y := fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          refine ⟨fun hmem ↦ ?_, mem_of_le_criticalLevel hp_pred hV hpy hm.1⟩
          rw [criticalLevel_def]; exact le_csSup (mlSeqTestFor_bddAbove hp_pred hV hpy) hmem
        have hsum_eq : (∑ m ∈ Finset.Icc 1 K, if (y, m) ∈ V then (f m - f (m - 1)) else 0) =
            ∑ m ∈ Finset.Icc 1 (criticalLevel V y), (f m - f (m - 1)) := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hm, hmem⟩ ↦ ⟨hm.1, (hiff m (Finset.mem_Icc.mpr hm)).mp hmem⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hMyK⟩,
              (hiff m (Finset.mem_Icc.mpr ⟨h1, h2.trans hMyK⟩)).mpr h2⟩⟩
        rw [hsum_eq]; generalize criticalLevel V y = M at hMy_pos; induction M with
        | zero => omega
        | succ M ih =>
          rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
          by_cases hM0 : M = 0
          · subst hM0; simp
          · linarith [ih (Nat.one_le_iff_ne_zero.mpr hM0)]
    · have h0 : p y = 0 := le_antisymm (not_lt.mp hpy) (hp_pred.nonneg y); simp [h0]
  have hslice_le : ∀ m : ℕ,
      ∑ y ∈ (extWordsFinset [] N).filter (fun y ↦ (y, m) ∈ V), p y ≤ (2 : ℝ)⁻¹ ^ m := by
    intro m; refine le_trans ?_ ((isMLSeqTestFor_iff.mp hV).2.2.1 m N)
    rw [tsum_subtype_length_eq (fun y ↦ (y, m) ∈ V) p]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) (fun y _ _ ↦ hp_pred.nonneg y)
    simp only [Finset.mem_filter, mem_extWordsFinset] at hy
    exact Finset.mem_filter.mpr ⟨Computability.mem_stringsOfLength.mpr hy.1.1, hy.2⟩
  have htele_sum : f 0 + ∑ m ∈ Finset.Icc 1 K, (f m - f (m - 1)) * (2 : ℝ)⁻¹ ^ m =
      (∑ m ∈ Finset.range K, f m * (2 : ℝ)⁻¹ ^ (m + 1)) + 2 * (f K * (2 : ℝ)⁻¹ ^ (K + 1)) := by
    induction K with
    | zero => simp; ring
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, Nat.add_sub_cancel,
        pow_succ' (2 : ℝ)⁻¹ (K + 1)]; linarith
  calc weightedTestApprox p V f [] n
      ≤ ∑ y ∈ extWordsFinset [] N,
          (f 0 + ∑ m ∈ Finset.Icc 1 K, if (y, m) ∈ V then (f m - f (m - 1)) else 0) * p y :=
        Finset.sum_le_sum hterm
    _ = f 0 * ∑ y ∈ extWordsFinset [] N, p y +
          ∑ m ∈ Finset.Icc 1 K,
            (f m - f (m - 1)) * ∑ y ∈ (extWordsFinset [] N).filter (fun y ↦ (y, m) ∈ V), p y := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
    _ ≤ f 0 + ∑ m ∈ Finset.Icc 1 K, (f m - f (m - 1)) * (2 : ℝ)⁻¹ ^ m := by
        rw [seqDist_sum_extWordsFinset_eq hp [] (Nat.zero_le N), hp.nil_eq_one, mul_one]
        exact add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (hslice_le m) (sub_nonneg.mpr (hf_mono (Nat.sub_le m 1))))
    _ ≤ (∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1)) + 2 * (ε / 2) := by
        rw [htele_sum]; exact add_le_add
          (hsumm.sum_le_tsum (Finset.range K) fun m _ ↦
            mul_nonneg (hf0.trans (hf_mono (Nat.zero_le m))) (by positivity))
          (mul_le_mul_of_nonneg_left (hK1 K (le_max_right _ _)).le (by norm_num))
    _ ≤ 1 + ε := by linarith

private lemma weightedTestApprox_le_one {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f 0) (hsumm : Summable (fun m : ℕ ↦ f m * (2 : ℝ)⁻¹ ^ (m + 1)))
    (hsum_le : ∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1) (x : List Bool) (n : ℕ) :
    weightedTestApprox p V f x n ≤ 1 := by
  have hp_pred := hp.isPredictor
  have hsub : weightedTestApprox p V f x n ≤
      weightedTestApprox p V f [] (max (x.length + 1) n) := by
    dsimp [weightedTestApprox]
    have hmax : max 1 (max (x.length + 1) n) = max (x.length + 1) n := by omega
    rw [hmax]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy ↦ mem_extWordsFinset.mpr ⟨(mem_extWordsFinset.mp hy).1, List.nil_prefix⟩)
      (fun y _ _ ↦ mul_nonneg (hf0.trans (hf_mono (Nat.zero_le _))) (hp_pred.nonneg y))
  exact hsub.trans (weightedTestApprox_nil_le_one hp hV hf_mono hf0 hsumm hsum_le _)

private lemma weightedTestPredictor_bddAbove {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f 0) (hsumm : Summable (fun m : ℕ ↦ f m * (2 : ℝ)⁻¹ ^ (m + 1)))
    (hsum_le : ∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1) (x : List Bool) :
    BddAbove (Set.range (weightedTestApprox p V f x)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact weightedTestApprox_le_one hp hV hf_mono hf0 hsumm hsum_le x n⟩

lemma weightedTestPredictor_isAdditivePredictor {p : List Bool → ℝ}
    (hp : IsSeqDistribution p) {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V)
    {f : ℕ → ℝ} (hf_mono : Monotone f) (hf0 : 0 ≤ f 0)
    (hsumm : Summable (fun m : ℕ ↦ f m * (2 : ℝ)⁻¹ ^ (m + 1)))
    (hsum_le : ∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1) :
    IsAdditivePredictor (weightedTestPredictor p V f) := by
  have hp_pred := hp.isPredictor
  have hbdd := weightedTestPredictor_bddAbove hp hV hf_mono hf0 hsumm hsum_le
  have htend : ∀ x,
      Tendsto (weightedTestApprox p V f x) atTop (𝓝 (weightedTestPredictor p V f x)) :=
    fun x ↦ tendsto_atTop_ciSup (weightedTestApprox_mono hp hV hf_mono x) (hbdd x)
  have hadd : ∀ x, weightedTestPredictor p V f (x ++ [false]) +
      weightedTestPredictor p V f (x ++ [true]) = weightedTestPredictor p V f x := by
    intro x
    refine tendsto_nhds_unique (((htend (x ++ [false])).add (htend (x ++ [true]))).congr'
      (eventually_atTop.mpr ⟨x.length + 2, fun n hn ↦ ?_⟩)) (htend x)
    have hlen_f : (x ++ [false]).length + 1 ≤ n := by simp; omega
    have hlen_t : (x ++ [true]).length + 1 ≤ n := by simp; omega
    dsimp [weightedTestApprox]
    rw [Nat.max_eq_right hlen_f, Nat.max_eq_right hlen_t, Nat.max_eq_right (by omega)]
    have hunion : extWordsFinset x n =
        extWordsFinset (x ++ [false]) n ∪ extWordsFinset (x ++ [true]) n := by
      ext y; simp only [mem_extWordsFinset, Finset.mem_union]
      refine ⟨fun ⟨hlen, ⟨t, ht⟩⟩ ↦ ?_, fun h ↦ ?_⟩
      · subst ht; cases t with
        | nil => simp at hlen; omega
        | cons b ts =>
          cases b <;> [exact Or.inl ⟨hlen, ts, by simp⟩; exact Or.inr ⟨hlen, ts, by simp⟩]
      · rcases h with ⟨hlen, hpref⟩ | ⟨hlen, hpref⟩
        · exact ⟨hlen, (List.prefix_append x [false]).trans hpref⟩
        · exact ⟨hlen, (List.prefix_append x [true]).trans hpref⟩
    have hdisj :
        Disjoint (extWordsFinset (x ++ [false]) n) (extWordsFinset (x ++ [true]) n) :=
      disjoint_extWordsFinset ⟨fun ⟨t, ht⟩ ↦ by
        have := congr_arg (fun l : List Bool ↦ l[x.length]?) ht; simp at this,
        fun ⟨t, ht⟩ ↦ by
        have := congr_arg (fun l : List Bool ↦ l[x.length]?) ht; simp at this⟩ n
    rw [hunion, Finset.sum_union hdisj, add_comm]
  refine isAdditivePredictor_iff.mpr
    ⟨isPredictor_iff.mpr ⟨fun x ↦ ⟨?_, ?_⟩, fun x ↦ (hadd x).le⟩, hadd⟩
  · exact (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hf0.trans (hf_mono (Nat.zero_le _)))
      (hp_pred.nonneg y)).trans (le_ciSup (hbdd x) 0)
  · exact ciSup_le fun n ↦ weightedTestApprox_le_one hp hV hf_mono hf0 hsumm hsum_le x n

lemma tendsto_weightedTestPredictor {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f 0) (hsumm : Summable (fun m : ℕ ↦ f m * (2 : ℝ)⁻¹ ^ (m + 1)))
    (hsum_le : ∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1) (x : List Bool) :
    Tendsto (fun n : ℕ ↦ ∑ y ∈ (Computability.stringsOfLength n).filter (fun y ↦ x <+: y),
      f (criticalLevel V y) * p y) atTop (𝓝 (weightedTestPredictor p V f x)) :=
  (tendsto_atTop_ciSup (weightedTestApprox_mono hp hV hf_mono x)
    (weightedTestPredictor_bddAbove hp hV hf_mono hf0 hsumm hsum_le x)).congr'
    (eventually_atTop.mpr ⟨x.length + 1, fun n hn ↦ by
      dsimp [weightedTestApprox, extWordsFinset]; rw [Nat.max_eq_right hn]⟩)

lemma weightedTestPredictor_ge_self {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f 0) (hsumm : Summable (fun m : ℕ ↦ f m * (2 : ℝ)⁻¹ ^ (m + 1)))
    (hsum_le : ∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1) (x : List Bool) :
    f (criticalLevel V x) * p x ≤ weightedTestPredictor p V f x := by
  have h0 : weightedTestApprox p V f x 0 =
      ∑ y ∈ extWordsFinset x (x.length + 1), f (criticalLevel V y) * p y := by
    dsimp [weightedTestApprox]; simp
  have hstep : f (criticalLevel V x) * p x ≤
      ∑ y ∈ extWordsFinset x (x.length + 1), f (criticalLevel V y) * p y := by
    simpa [extWordsFinset_self] using
      weightedTestApprox_step hp hV hf_mono x (le_rfl : x.length ≤ x.length)
  exact hstep.trans (h0 ▸ le_ciSup
    (weightedTestPredictor_bddAbove hp hV hf_mono hf0 hsumm hsum_le x) 0)

private def decodeWord (e : ℕ) : List Bool :=
  Option.casesOn (Encodable.decode (α := (List Bool × ℕ) × ℕ) e) [] (fun xNk ↦ xNk.1.1)

private def decodeLen (e : ℕ) : ℕ :=
  Option.casesOn (Encodable.decode (α := (List Bool × ℕ) × ℕ) e) 0 (fun xNk ↦ xNk.1.2)

private def decodeStage (e : ℕ) : ℕ :=
  Option.casesOn (Encodable.decode (α := (List Bool × ℕ) × ℕ) e) 0 (fun xNk ↦ xNk.2)

private lemma primrec_decodeWord : Primrec decodeWord :=
  Primrec.option_casesOn Primrec.decode (Primrec.const [])
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to₂

private lemma primrec_decodeLen : Primrec decodeLen :=
  Primrec.option_casesOn Primrec.decode (Primrec.const 0)
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).to₂

private lemma primrec_decodeStage : Primrec decodeStage :=
  Primrec.option_casesOn Primrec.decode (Primrec.const 0)
    (Primrec.snd.comp Primrec.snd).to₂

private def weightedStageTermNat (cV : Nat.Partrec.Code) (μ : List Bool → ℕ → ℚ)
    (fLow : ℕ → ℕ → ℚ) (e i : ℕ) : ℚ :=
  let y := (Computability.wordsOfLength (decodeLen e)).getD i []
  cond ((Encodable.decode (α := (List Bool × ℕ) × ℕ) e).isSome && decide (decodeWord e <+: y))
    (fLow (testLevelStage cV y (decodeStage e)) (decodeStage e) *
      lowerRatApprox μ y (decodeStage e)) 0

private def weightedRawLen (xs : List Bool × ℕ) : ℕ :=
  max (xs.1.length + 1) xs.2.unpair.1

private def weightedRawArgs (xs : List Bool × ℕ) : ℕ × ℕ :=
  (Encodable.encode ((xs.1, weightedRawLen xs), xs.2.unpair.2), 2 ^ weightedRawLen xs)

private def weightedStageRangeSum (cV : Nat.Partrec.Code) (μ : List Bool → ℕ → ℚ)
    (fLow : ℕ → ℕ → ℚ) (eb : ℕ × ℕ) : ℚ :=
  ∑ i ∈ Finset.range eb.2, weightedStageTermNat cV μ fLow eb.1 i

private def weightedStageRaw (cV : Nat.Partrec.Code) (μ : List Bool → ℕ → ℚ)
    (fLow : ℕ → ℕ → ℚ) (xs : List Bool × ℕ) : ℚ :=
  min 1 (weightedStageRangeSum cV μ fLow (weightedRawArgs xs))

private lemma weightedStageRaw_eq_sum (cV : Nat.Partrec.Code) (μ : List Bool → ℕ → ℚ)
    (fLow : ℕ → ℕ → ℚ) (x : List Bool) (s : ℕ) :
    let N := max (x.length + 1) s.unpair.1; let k := s.unpair.2
    weightedStageRaw cV μ fLow (x, s) =
      min 1 (∑ y ∈ extWordsFinset x N, fLow (testLevelStage cV y k) k * lowerRatApprox μ y k) := by
  intro N k
  have hterm : ∀ i, weightedStageTermNat cV μ fLow (Encodable.encode ((x, N), k)) i =
      let y := (Computability.wordsOfLength N).getD i []
      if x <+: y then fLow (testLevelStage cV y k) k * lowerRatApprox μ y k else 0 := by
    intro i; simp [weightedStageTermNat, decodeWord, decodeLen, decodeStage, Encodable.encodek]
  change min 1 (∑ i ∈ Finset.range (2 ^ N),
    weightedStageTermNat cV μ fLow (Encodable.encode ((x, N), k)) i) = _
  simp_rw [hterm]; congr 1
  have hlen : (Computability.wordsOfLength N).length = 2 ^ N := by
    rw [← List.toFinset_card_of_nodup (Computability.nodup_wordsOfLength N),
      Computability.toFinset_wordsOfLength, Computability.card_stringsOfLength]
  have hbij : ∑ i ∈ Finset.range (2 ^ N),
      (let y := (Computability.wordsOfLength N).getD i []
       if x <+: y then fLow (testLevelStage cV y k) k * lowerRatApprox μ y k else 0) =
      ∑ y ∈ Computability.stringsOfLength N,
        if x <+: y then fLow (testLevelStage cV y k) k * lowerRatApprox μ y k else 0 := by
    refine Finset.sum_bij (fun i _ ↦ (Computability.wordsOfLength N).getD i [])
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range, ← hlen] at hi
      rw [list_getD_eq_getElem _ _ _ hi, ← Computability.toFinset_wordsOfLength, List.mem_toFinset]
      exact List.getElem_mem hi
    · rw [Finset.mem_range, ← hlen] at hi₁ hi₂
      rw [list_getD_eq_getElem _ _ _ hi₁, list_getD_eq_getElem _ _ _ hi₂] at heq
      exact (List.Nodup.getElem_inj_iff (Computability.nodup_wordsOfLength N)).mp heq
    · rw [← Computability.toFinset_wordsOfLength, List.mem_toFinset] at hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ⟨i, Finset.mem_range.mpr (hlen ▸ hi), list_getD_eq_getElem _ _ _ hi⟩
  rw [hbij, extWordsFinset, Finset.sum_filter]

private lemma computable_weightedStageTermNat (cV : Nat.Partrec.Code) {μ : List Bool → ℕ → ℚ}
    (hμ_comp : Computable₂ μ) {fLow : ℕ → ℕ → ℚ} (hfLow_comp : Computable₂ fLow) :
    Computable₂ (weightedStageTermNat cV μ fLow) := by
  have hvalid : Primrec (fun ei : ℕ × ℕ ↦
      (Encodable.decode (α := (List Bool × ℕ) × ℕ) ei.1).isSome) :=
    Primrec.option_isSome.comp (Primrec.decode.comp Primrec.fst)
  have hy_prim : Primrec (fun ei : ℕ × ℕ ↦
      (Computability.wordsOfLength (decodeLen ei.1)).getD ei.2 []) :=
    primrec_list_getD.comp
      (((Computability.primrec_wordsOfLength.comp (primrec_decodeLen.comp Primrec.fst)).pair
        Primrec.snd).pair (Primrec.const []))
  have hpref_prim : Primrec (fun ei : ℕ × ℕ ↦
      decide (decodeWord ei.1 <+: (Computability.wordsOfLength (decodeLen ei.1)).getD ei.2 [])) :=
    (List.primrecRel_isPrefix.comp (primrec_decodeWord.comp Primrec.fst) hy_prim).decide
  have hcond_prim : Primrec (fun ei : ℕ × ℕ ↦
      (Encodable.decode (α := (List Bool × ℕ) × ℕ) ei.1).isSome &&
        decide (decodeWord ei.1 <+: (Computability.wordsOfLength (decodeLen ei.1)).getD ei.2 [])) :=
    Primrec.and.comp hvalid hpref_prim
  have hy : Computable (fun ei : ℕ × ℕ ↦
      (Computability.wordsOfLength (decodeLen ei.1)).getD ei.2 []) := hy_prim.to_comp
  have hk : Computable (fun ei : ℕ × ℕ ↦ decodeStage ei.1) :=
    (primrec_decodeStage.comp Primrec.fst).to_comp
  have hmul : Computable (fun ei : ℕ × ℕ ↦
      fLow (testLevelStage cV ((Computability.wordsOfLength (decodeLen ei.1)).getD ei.2 [])
        (decodeStage ei.1)) (decodeStage ei.1) *
      lowerRatApprox μ ((Computability.wordsOfLength (decodeLen ei.1)).getD ei.2 [])
        (decodeStage ei.1)) :=
    Computability.computable_rat_mul.comp
      (hfLow_comp.comp ((computable_testLevelStage cV).comp hy hk) hk)
      ((computable_lowerRatApprox hμ_comp).comp hy hk)
  exact (Computable.cond hcond_prim.to_comp hmul (Computable.const (0 : ℚ))).to₂

private lemma primrec_weightedRawLen : Primrec weightedRawLen :=
  Primrec.nat_max.comp
    (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))

private lemma primrec_weightedRawArgs : Primrec weightedRawArgs :=
  (Primrec.encode.comp
    ((Primrec.fst.pair primrec_weightedRawLen).pair
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).pair
    (primrec_nat_pow.comp (Primrec.const 2) primrec_weightedRawLen)

private lemma computable_weightedStageRangeSum (cV : Nat.Partrec.Code) {μ : List Bool → ℕ → ℚ}
    (hμ_comp : Computable₂ μ) {fLow : ℕ → ℕ → ℚ} (hfLow_comp : Computable₂ fLow) :
    Computable (weightedStageRangeSum cV μ fLow) := by
  have hf : Computable (fun q : ℕ × ℕ ↦ weightedStageTermNat cV μ fLow q.1 q.2) :=
    computable_weightedStageTermNat cV hμ_comp hfLow_comp
  have hp : Computable (fun p : (ℕ × ℕ) × ℕ ↦ (p.1.1, p.2)) :=
    ((@Computable.fst ℕ ℕ _ _).comp (@Computable.fst (ℕ × ℕ) ℕ _ _)).pair
      (@Computable.snd (ℕ × ℕ) ℕ _ _)
  have hterm : Computable₂ (fun (eb : ℕ × ℕ) (i : ℕ) ↦
      weightedStageTermNat cV μ fLow eb.1 i) :=
    (hf.comp hp).to₂
  exact computable_rat_rangeSum (@Computable.snd ℕ ℕ _ _) hterm

private lemma computable_weightedStageRaw (cV : Nat.Partrec.Code) {μ : List Bool → ℕ → ℚ}
    (hμ_comp : Computable₂ μ) {fLow : ℕ → ℕ → ℚ} (hfLow_comp : Computable₂ fLow) :
    Computable (weightedStageRaw cV μ fLow) :=
  computable_rat_min (Computable.const 1)
    ((computable_weightedStageRangeSum cV hμ_comp hfLow_comp).comp primrec_weightedRawArgs.to_comp)

private lemma weightedTestPredictor_tendsto {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f 0) (hsumm : Summable (fun m : ℕ ↦ f m * (2 : ℝ)⁻¹ ^ (m + 1)))
    (hsum_le : ∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1) {μ : List Bool → ℕ → ℚ}
    (hμ_err : ∀ (x : List Bool) (ℓ : ℕ), |p x - (μ x ℓ : ℝ)| ≤ 2 ^ (-(ℓ : ℤ)))
    {cV : Nat.Partrec.Code}
    (hmStage_le : ∀ y k, 0 < p y → testLevelStage cV y k ≤ criticalLevel V y)
    (hmStage_tend : ∀ y, 0 < p y →
      Tendsto (fun k : ℕ ↦ (testLevelStage cV y k : ℝ)) atTop (𝓝 (criticalLevel V y)))
    {fLow : ℕ → ℕ → ℚ}
    (hfLow_tend : ∀ m, Tendsto (fun k : ℕ ↦ (fLow m k : ℝ)) atTop (𝓝 (f m)))
    (hraw_le : ∀ x s, (weightedStageRaw cV μ fLow (x, s) : ℝ) ≤ weightedTestPredictor p V f x)
    (x : List Bool) :
    Tendsto (fun t : ℕ ↦ (runningMaxRat (fun y s ↦ weightedStageRaw cV μ fLow (y, s)) x t : ℝ))
      atTop (𝓝 (weightedTestPredictor p V f x)) := by
  have hp_pred := hp.isPredictor
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup ha
    have hterm_tend : Tendsto (fun k : ℕ ↦
        ∑ y ∈ extWordsFinset x (max (x.length + 1) n),
          (fLow (testLevelStage cV y k) k : ℝ) * (lowerRatApprox μ y k : ℝ))
        atTop (𝓝 (weightedTestApprox p V f x n)) := by
      dsimp [weightedTestApprox]
      induction extWordsFinset x (max (x.length + 1) n) using Finset.induction_on with
      | empty => simp
      | @insert y s hy ih =>
        simp only [Finset.sum_insert hy]
        refine Tendsto.add ?_ ih
        by_cases hpy : 0 < p y
        · have hev_m : ∀ᶠ k in atTop, testLevelStage cV y k = criticalLevel V y := by
            obtain ⟨K, hK⟩ := eventually_atTop.mp
              ((tendsto_order.mp (hmStage_tend y hpy)).1
                ((criticalLevel V y : ℝ) - 1 / 2) (by linarith))
            refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
            have h1 := hK k hk; have h2 := hmStage_le y k hpy
            have h3 : criticalLevel V y ≤ testLevelStage cV y k := by
              by_contra hlt; push Not at hlt
              have : (testLevelStage cV y k : ℝ) + 1 ≤ (criticalLevel V y : ℝ) := by
                exact_mod_cast hlt
              linarith
            omega
          exact ((hfLow_tend (criticalLevel V y)).congr'
            (hev_m.mono fun k hk ↦ by simp [hk])).mul (tendsto_lowerRatApprox hp_pred hμ_err y)
        · have h0 : p y = 0 := le_antisymm (not_lt.mp hpy) (hp_pred.nonneg y)
          have hlow0 : ∀ k, (lowerRatApprox μ y k : ℝ) = 0 := fun k ↦
            le_antisymm (h0 ▸ lowerRatApprox_le hp_pred hμ_err y k)
              (Rat.cast_nonneg.mpr (lowerRatApprox_bounds μ y k).1)
          simp [h0, hlow0]
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hterm_tend).1 a hn).exists
    let s := Nat.pair n k
    have hraw_gt : a < (weightedStageRaw cV μ fLow (x, s) : ℝ) := by
      have hs1 : s.unpair.1 = n := Nat.unpair_pair n k ▸ rfl
      have hs2 : s.unpair.2 = k := Nat.unpair_pair n k ▸ rfl
      have hlt1 : a < 1 := hn.trans_le
        (weightedTestApprox_le_one hp hV hf_mono hf0 hsumm hsum_le x n)
      rw [weightedStageRaw_eq_sum, hs1, hs2, Rat.cast_min, Rat.cast_one, Rat.cast_sum]
      refine lt_min hlt1 ?_; simpa [Rat.cast_mul] using hk
    exact eventually_atTop.mpr ⟨s, fun t ht ↦
      hraw_gt.trans_le (Rat.cast_mono
        ((le_runningMaxRat (fun y s ↦ weightedStageRaw cV μ fLow (y, s)) x s).trans
          (monotone_runningMaxRat (fun y s ↦ weightedStageRaw cV μ fLow (y, s)) x ht)))⟩
  · exact eventually_atTop.mpr ⟨0, fun t _ ↦
      (runningMaxRat_le_of_forall_le (hraw_le x) t).trans_lt hb⟩

private lemma runningMaxRat_bounds_of_raw {raw : List Bool → ℕ → ℚ}
    (h0 : ∀ x, 0 ≤ raw x 0) (h1 : ∀ x s, raw x s ≤ 1) (x : List Bool) (t : ℕ) :
    0 ≤ runningMaxRat raw x t ∧ runningMaxRat raw x t ≤ 1 :=
  ⟨(h0 x).trans (monotone_runningMaxRat raw x (Nat.zero_le t)),
    runningMaxRat_le_of_forall_le_rat (h1 x) t⟩

lemma weightedTestPredictor_isIncrementable {p : List Bool → ℝ}
    (hp : IsRecursiveSeqDist p) {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V)
    {f : ℕ → ℝ} (hf_mono : Monotone f) (hf0 : 0 ≤ f 0)
    (hsumm : Summable (fun m : ℕ ↦ f m * (2 : ℝ)⁻¹ ^ (m + 1)))
    (hsum_le : ∑' m : ℕ, f m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1)
    {fLow : ℕ → ℕ → ℚ} (hfLow_comp : Computable₂ fLow) (hfLow_nonneg : ∀ m k, 0 ≤ fLow m k)
    (hfLow_le : ∀ m k, (fLow m k : ℝ) ≤ f m)
    (hfLow_tend : ∀ m, Tendsto (fun k : ℕ ↦ (fLow m k : ℝ)) atTop (𝓝 (f m))) :
    IsIncrementable (weightedTestPredictor p V f) := by
  obtain ⟨hp_dist, hp_rec⟩ := isRecursiveSeqDist_iff.mp hp
  have hp_pred := hp_dist.isPredictor
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hp_rec
  obtain ⟨cV, hcV⟩ := Nat.Partrec.Code.exists_code.mp (isMLSeqTestFor_iff.mp hV).1
  have hcV_iff : ∀ (y : List Bool) (m : ℕ),
      (y, m) ∈ V ↔ ∃ s : ℕ, (cV.evaln s (Encodable.encode (y, m))).isSome = true := by
    intro y m
    have ha := congr_fun hcV (Encodable.encode (y, m)); simp only [Encodable.encodek] at ha
    have hmem_iff : (y, m) ∈ V ↔ ∃ u, u ∈ cV.eval (Encodable.encode (y, m)) := by
      rw [ha]; simp [Part.mem_map_iff, Part.mem_assert_iff]
    rw [hmem_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hu
      exact ⟨s, Option.isSome_iff_exists.mpr ⟨u, hs⟩⟩
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs; exact ⟨u, Nat.Partrec.Code.evaln_sound hu⟩
  obtain ⟨hmStage_le, hmStage_tend⟩ := testLevelStage_props hp_pred hV hcV_iff
  have hbdd := weightedTestPredictor_bddAbove hp_dist hV hf_mono hf0 hsumm hsum_le
  have hle1 := (isAdditivePredictor_iff.mp
    (weightedTestPredictor_isAdditivePredictor hp_dist hV hf_mono hf0 hsumm hsum_le)).1
  have hraw_le : ∀ x s,
      (weightedStageRaw cV μ fLow (x, s) : ℝ) ≤ weightedTestPredictor p V f x := by
    intro x s
    rw [weightedStageRaw_eq_sum cV μ fLow x s, Rat.cast_min, Rat.cast_one, Rat.cast_sum]
    refine (min_le_right _ _).trans
      ((Finset.sum_le_sum fun y _ ↦ ?_).trans (le_ciSup (hbdd x) s.unpair.1))
    rw [Rat.cast_mul]
    by_cases hpy : 0 < p y
    · exact mul_le_mul ((hfLow_le _ s.unpair.2).trans (hf_mono (hmStage_le y s.unpair.2 hpy)))
        (lowerRatApprox_le hp_pred hμ_err y s.unpair.2)
        (Rat.cast_nonneg.mpr (lowerRatApprox_bounds μ y s.unpair.2).1)
        (hf0.trans (hf_mono (Nat.zero_le _)))
    · have h0 : p y = 0 := le_antisymm (not_lt.mp hpy) (hp_pred.nonneg y)
      have hlow0 : (lowerRatApprox μ y s.unpair.2 : ℝ) = 0 :=
        le_antisymm (h0 ▸ lowerRatApprox_le hp_pred hμ_err y s.unpair.2)
          (Rat.cast_nonneg.mpr (lowerRatApprox_bounds μ y s.unpair.2).1)
      rw [hlow0, mul_zero]
      exact mul_nonneg (hf0.trans (hf_mono (Nat.zero_le _))) (hp_pred.nonneg y)
  have hbound0 : ∀ x, 0 ≤ weightedStageRaw cV μ fLow (x, 0) := fun x ↦ by
    rw [weightedStageRaw_eq_sum]
    exact le_min zero_le_one (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hfLow_nonneg _ _) (lowerRatApprox_bounds μ y _).1)
  have hbound1 : ∀ x s, weightedStageRaw cV μ fLow (x, s) ≤ 1 := fun x s ↦
    (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_one]; exact (hraw_le x s).trans (hle1.le_one x))
  refine isIncrementable_iff.mpr
    ⟨fun xt ↦ runningMaxRat (fun y s ↦ weightedStageRaw cV μ fLow (y, s)) xt.1 xt.2,
      underlies_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (computable_runningMaxRat (computable_weightedStageRaw cV hμ_comp hfLow_comp).to₂).comp
      Computable.fst Computable.snd
  · exact runningMaxRat_bounds_of_raw hbound0 hbound1
  · intro x; exact monotone_runningMaxRat (fun y s ↦ weightedStageRaw cV μ fLow (y, s)) x
  · exact weightedTestPredictor_tendsto hp_dist hV hf_mono hf0 hsumm hsum_le hμ_err
      hmStage_le hmStage_tend hfLow_tend hraw_le

lemma tsum_nat_mul_two_inv_pow :
    Summable (fun m : ℕ ↦ (m : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1)) ∧
      ∑' m : ℕ, (m : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := by
  have hpart : ∀ K : ℕ,
      (∑ m ∈ Finset.range K, (m : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1)) +
        (K : ℝ) * (2 : ℝ)⁻¹ ^ K = 1 - (2 : ℝ)⁻¹ ^ K := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have h1 : (2 : ℝ)⁻¹ ^ (K + 1) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ K := by
        rw [pow_succ' (2 : ℝ)⁻¹ K]; norm_num
      rw [h1]; linarith
  have hsumm : Summable (fun m : ℕ ↦ (m : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1)) :=
    summable_of_sum_range_le (c := 1) (fun m ↦ by positivity) fun K ↦ by
      have : 0 ≤ (2 : ℝ)⁻¹ ^ K + (K : ℝ) * (2 : ℝ)⁻¹ ^ K := by positivity
      linarith [hpart K]
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le fun K ↦ by
    have : 0 ≤ (2 : ℝ)⁻¹ ^ K + (K : ℝ) * (2 : ℝ)⁻¹ ^ K := by positivity
    linarith [hpart K]⟩

lemma weightedTestPredictor_nat_props {p : List Bool → ℝ} (hp : IsRecursiveSeqDist p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) :
    IsAdditivePredictor (weightedTestPredictor p V (fun m : ℕ ↦ (m : ℝ))) ∧
      IsIncrementable (weightedTestPredictor p V (fun m : ℕ ↦ (m : ℝ))) ∧
      ∀ x : List Bool, (criticalLevel V x : ℝ) * p x ≤
        weightedTestPredictor p V (fun m : ℕ ↦ (m : ℝ)) x := by
  have hp_dist := (isRecursiveSeqDist_iff.mp hp).1
  refine ⟨weightedTestPredictor_isAdditivePredictor hp_dist hV
      (fun _ _ hab ↦ Nat.cast_le.mpr hab) (by simp)
      tsum_nat_mul_two_inv_pow.1 tsum_nat_mul_two_inv_pow.2,
    weightedTestPredictor_isIncrementable hp hV
      (fun _ _ hab ↦ Nat.cast_le.mpr hab) (by simp)
      tsum_nat_mul_two_inv_pow.1 tsum_nat_mul_two_inv_pow.2
      (fLow := fun m _ ↦ (m : ℚ))
      (Computability.computable_rat_ofNat.comp Computable.fst).to₂
      (fun m _ ↦ Nat.cast_nonneg m) (fun _ _ ↦ le_rfl) (fun _ ↦ tendsto_const_nhds),
    weightedTestPredictor_ge_self hp_dist hV
      (fun _ _ hab ↦ Nat.cast_le.mpr hab) (by simp)
      tsum_nat_mul_two_inv_pow.1 tsum_nat_mul_two_inv_pow.2⟩

/-! ### Universal Word Sequential Test -/

/-- Universal sequential word test built from `Computability.universalMLTest`. -/
def universalWordTest : Set (List Bool × ℕ) :=
  {xm : List Bool × ℕ | ∀ k ≤ xm.2, PiNat.wordCylinder xm.1 ⊆ Computability.universalMLTest k}

lemma universalWordTest_def :
    universalWordTest =
      {xm : List Bool × ℕ |
        ∀ k ≤ xm.2, PiNat.wordCylinder xm.1 ⊆ Computability.universalMLTest k} := by
  rfl

@[simp] lemma mem_universalWordTest_iff {xm : List Bool × ℕ} :
    xm ∈ universalWordTest ↔
      ∀ k ≤ xm.2, PiNat.wordCylinder xm.1 ⊆ Computability.universalMLTest k := by
  rfl

lemma isMLSeqTest_universalWordTest : IsMLSeqTest universalWordTest := by
  rw [isMLSeqTest_iff]
  refine isMLSeqTestFor_iff.mpr ⟨?_, fun _ _ h k hk ↦ h k (hk.trans (Nat.le_succ _)), ?_,
    fun x w _ h k hk ↦ (List.prefix_append x w).wordCylinder_subset.trans (h k hk)⟩
  · let Q := (List Bool × ℕ) × List (List ((ℕ × ℕ) × List Bool))
    let R : Q → Prop := fun q ↦ q.1.2 < q.2.length ∧ ∀ k ∈ List.range (q.1.2 + 1),
      (∀ t ∈ q.2.getD k [],
        t.2 ∈ Computability.trimmedStageList t.1.1 (k + t.1.1 + 1) t.1.2) ∧
      Computability.cylinderDiffList q.1.1 ((q.2.getD k []).map Prod.snd) = []
    have hR_comp : ComputablePred R := by
      have hlen : PrimrecPred (fun q : Q ↦ q.1.2 < q.2.length) :=
        Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
      have hget : Primrec (fun qk : Q × ℕ ↦ qk.1.2.getD qk.2 []) :=
        primrec_list_getD.comp (((Primrec.snd.comp Primrec.fst).pair Primrec.snd).pair
          (Primrec.const []))
      have hmem_bool : Primrec (fun kt : ℕ × ((ℕ × ℕ) × List Bool) ↦
          decide (kt.2.2 ∈ Computability.trimmedStageList kt.2.1.1
            (kt.1 + kt.2.1.1 + 1) kt.2.1.2)) := by
        have hhe : Primrec (fun kt : ℕ × ((ℕ × ℕ) × List Bool) ↦ kt.2.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
        have hhs : Primrec (fun kt : ℕ × ((ℕ × ℕ) × List Bool) ↦ kt.2.1.2) :=
          Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
        have hhr : Primrec (fun kt : ℕ × ((ℕ × ℕ) × List Bool) ↦ kt.1 + kt.2.1.1 + 1) :=
          Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst hhe)
        have hlist : Primrec (fun kt : ℕ × ((ℕ × ℕ) × List Bool) ↦
            Computability.trimmedStageList kt.2.1.1 (kt.1 + kt.2.1.1 + 1) kt.2.1.2) :=
          Computability.primrec_trimmedStageList.comp ((hhe.pair hhr).pair hhs)
        have hstep : Primrec₂ (fun (kt : ℕ × ((ℕ × ℕ) × List Bool)) (wb : List Bool × Bool) ↦
            decide (kt.2.2 = wb.1) || wb.2) :=
          (Primrec.or.comp (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.fst.comp Primrec.snd)).decide (Primrec.snd.comp Primrec.snd)).to₂
        refine (Primrec.list_foldr hlist (Primrec.const false) hstep).of_eq fun kt ↦ ?_
        dsimp only
        induction Computability.trimmedStageList kt.2.1.1 (kt.1 + kt.2.1.1 + 1) kt.2.1.2 with
        | nil => simp
        | cons w ws ih => simp [List.foldr_cons, ih]
      have htrim_bool : Primrec (fun kL : ℕ × List ((ℕ × ℕ) × List Bool) ↦ kL.2.foldr
          (fun t b ↦ decide (t.2 ∈ Computability.trimmedStageList t.1.1
            (kL.1 + t.1.1 + 1) t.1.2) && b) true) :=
        Primrec.list_foldr Primrec.snd (Primrec.const true)
          (Primrec.and.comp (hmem_bool.comp ((Primrec.fst.comp Primrec.fst).pair
            (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)).to₂
      have hcd_bool : Primrec (fun xL : List Bool × List ((ℕ × ℕ) × List Bool) ↦
          decide (Computability.cylinderDiffList xL.1 (xL.2.map Prod.snd) = [])) :=
        (Primrec.eq.comp (Computability.primrec_cylinderDiffList.comp Primrec.fst
          (Primrec.list_map Primrec.snd (Primrec.snd.comp Primrec.snd).to₂))
          (Primrec.const [])).decide
      have hall_step : Primrec₂ (fun (q : Q) (kb : ℕ × Bool) ↦
          (((q.2.getD kb.1 []).foldr (fun t b ↦ decide (t.2 ∈ Computability.trimmedStageList
            t.1.1 (kb.1 + t.1.1 + 1) t.1.2) && b) true) &&
            decide (Computability.cylinderDiffList q.1.1 ((q.2.getD kb.1 []).map Prod.snd) = []))
            && kb.2) := by
        have hqk : Primrec (fun p : Q × (ℕ × Bool) ↦ (p.1, p.2.1)) :=
          Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
        have hL : Primrec (fun p : Q × (ℕ × Bool) ↦ p.1.2.getD p.2.1 []) := hget.comp hqk
        have hk : Primrec (fun p : Q × (ℕ × Bool) ↦ p.2.1) :=
          (@Primrec.fst ℕ Bool _ _).comp (@Primrec.snd Q (ℕ × Bool) _ _)
        have hx : Primrec (fun p : Q × (ℕ × Bool) ↦ p.1.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp (@Primrec.fst Q (ℕ × Bool) _ _))
        have hb : Primrec (fun p : Q × (ℕ × Bool) ↦ p.2.2) :=
          (@Primrec.snd ℕ Bool _ _).comp (@Primrec.snd Q (ℕ × Bool) _ _)
        exact (Primrec.and.comp
          (Primrec.and.comp (htrim_bool.comp (hk.pair hL)) (hcd_bool.comp (hx.pair hL))) hb).to₂
      have hall : PrimrecPred (fun q : Q ↦ ∀ k ∈ List.range q.1.2.succ,
          (∀ t ∈ q.2.getD k [],
            t.2 ∈ Computability.trimmedStageList t.1.1 (k + t.1.1 + 1) t.1.2) ∧
          Computability.cylinderDiffList q.1.1 ((q.2.getD k []).map Prod.snd) = []) := by
        refine (Primrec.eq.comp (Primrec.list_foldr
          (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.const true) hall_step) (Primrec.const true)).of_eq fun q ↦ ?_
        change (List.range q.1.2.succ).foldr (fun k acc ↦
          (((q.2.getD k []).foldr (fun t b ↦ decide (t.2 ∈ Computability.trimmedStageList
            t.1.1 (k + t.1.1 + 1) t.1.2) && b) true) &&
            decide (Computability.cylinderDiffList q.1.1 ((q.2.getD k []).map Prod.snd) = [])) &&
            acc) true = true ↔ _
        have hfold_t : ∀ (L : List ((ℕ × ℕ) × List Bool)) (k : ℕ),
            (L.foldr (fun t b ↦ decide (t.2 ∈ Computability.trimmedStageList
              t.1.1 (k + t.1.1 + 1) t.1.2) && b) true = true) ↔
            ∀ t ∈ L, t.2 ∈ Computability.trimmedStageList t.1.1 (k + t.1.1 + 1) t.1.2 := by
          intro L k; induction L with | nil => simp | cons t ts ih => simp [List.foldr_cons, ih]
        induction List.range q.1.2.succ with
        | nil => simp
        | cons k ks ih =>
          simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq, hfold_t,
            List.mem_cons, forall_eq_or_imp, ih, and_assoc]
      exact (hlen.and hall).computablePred
    refine (rePred_exists hR_comp).of_eq fun xm ↦ ?_
    simp only [universalWordTest, R, Set.mem_ofPred_eq]
    refine ⟨fun ⟨Ls, hlen, hLs⟩ k hk ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨htrim, hcd⟩ := hLs k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
      have hdiff : PiNat.wordCylinder xm.1 \
          (⋃ ρ ∈ ((Ls.getD k []).map Prod.snd), PiNat.wordCylinder ρ) = ∅ := by
        rw [Computability.wordCylinder_diff_biUnion_eq_cylinderDiffList, hcd]; simp
      rw [Set.sdiff_eq_empty] at hdiff; intro X hX
      obtain ⟨ρ, hρ, hXρ⟩ := Set.mem_iUnion₂.mp (hdiff hX)
      obtain ⟨t, htL, rfl⟩ := List.mem_map.mp hρ
      rw [Computability.mem_universalMLTest_iff]
      exact ⟨t.1.1, Computability.mem_trimmedOpenSet_iff.mpr ⟨t.1.2, t.2, htrim t htL, hXρ⟩⟩
    · have hex : ∀ k ≤ xm.2, ∃ L : List ((ℕ × ℕ) × List Bool),
          (∀ t ∈ L, t.2 ∈ Computability.trimmedStageList t.1.1 (k + t.1.1 + 1) t.1.2) ∧
          Computability.cylinderDiffList xm.1 (L.map Prod.snd) = [] := by
        intro k hk
        have hsub : PiNat.wordCylinder xm.1 ⊆ ⋃ t : (ℕ × ℕ) × List Bool,
            if t.2 ∈ Computability.trimmedStageList t.1.1 (k + t.1.1 + 1) t.1.2 then
              PiNat.wordCylinder t.2 else ∅ := by
          intro X hX; obtain ⟨e, he⟩ := Computability.mem_universalMLTest_iff.mp (h k hk hX)
          obtain ⟨s, σ, hσ, hXσ⟩ := Computability.mem_trimmedOpenSet_iff.mp he
          refine Set.mem_iUnion.mpr ⟨((e, s), σ), ?_⟩
          rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hσ h')]; exact hXσ
        obtain ⟨F, hF⟩ := (Computability.isCompact_wordCylinder xm.1).elim_finite_subcover
          (fun t : (ℕ × ℕ) × List Bool ↦
            if t.2 ∈ Computability.trimmedStageList t.1.1 (k + t.1.1 + 1) t.1.2 then
              PiNat.wordCylinder t.2 else ∅)
          (fun t ↦ by split_ifs <;> [exact PiNat.isOpen_wordCylinder t.2; exact isOpen_empty])
          hsub
        let L := F.toList.filter (fun t ↦
          decide (t.2 ∈ Computability.trimmedStageList t.1.1 (k + t.1.1 + 1) t.1.2))
        refine ⟨L, fun t ht ↦ ?_, ?_⟩
        · simp only [L, List.mem_filter, decide_eq_true_eq] at ht; exact ht.2
        · have hdiff : PiNat.wordCylinder xm.1 \
              (⋃ ρ ∈ L.map Prod.snd, PiNat.wordCylinder ρ) = ∅ := by
            rw [Set.sdiff_eq_empty]; intro X hX
            obtain ⟨t, htF, hXt⟩ := Set.mem_iUnion₂.mp (hF hX)
            split_ifs at hXt with htrim
            · refine Set.mem_iUnion₂.mpr ⟨t.2, List.mem_map.mpr ⟨t, ?_, rfl⟩, hXt⟩
              simp [L, Finset.mem_toList.mpr htF, htrim]
            · exact absurd hXt (Set.notMem_empty X)
          rw [Computability.wordCylinder_diff_biUnion_eq_cylinderDiffList] at hdiff
          cases hcd : Computability.cylinderDiffList xm.1 (L.map Prod.snd) with
          | nil => rfl
          | cons τ τs =>
            obtain ⟨X, hX⟩ := PiNat.wordCylinder_nonempty τ
            have hmem : X ∈ ⋃ ρ ∈ Computability.cylinderDiffList xm.1 (L.map Prod.snd),
                PiNat.wordCylinder ρ := Set.mem_iUnion₂.mpr ⟨τ, by simp [hcd], hX⟩
            rw [hdiff] at hmem; exact absurd hmem (Set.notMem_empty X)
      choose f hf using hex
      refine ⟨(List.range (xm.2 + 1)).map (fun k ↦ if hk : k ≤ xm.2 then f k hk else []),
        by simp, fun k hk ↦ ?_⟩
      simp only [List.mem_range, Nat.lt_succ_iff] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hk)]
      by_cases h' : k ≤ xm.2
      · simp only [Option.map_some, Option.getD_some, h', ↓reduceDIte]
        exact hf k h'
      · exact absurd hk h'
  · intro m n; classical
    let A : Finset (List Bool) :=
      (Computability.stringsOfLength n).filter (fun x ↦ (x, m) ∈ universalWordTest)
    rw [tsum_subtype_length_eq (fun x ↦ (x, m) ∈ universalWordTest) uniformDistribution]
    have hsum : ∑ x ∈ A, uniformDistribution x = (A.card : ℝ) * (2 : ℝ)⁻¹ ^ n := by
      rw [Finset.sum_congr rfl fun x hx ↦ by
        simp only [A, Finset.mem_filter, Computability.mem_stringsOfLength] at hx
        rw [uniformDistribution_apply, hx.1], Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hsub : (⋃ x ∈ A, PiNat.wordCylinder x) ⊆ Computability.universalMLTest m := by
      intro X hX; obtain ⟨x, hxA, hXx⟩ := Set.mem_iUnion₂.mp hX
      simp only [A, Finset.mem_filter] at hxA; exact hxA.2 m le_rfl hXx
    have hmeas : Computability.fairCoinMeasure (⋃ x ∈ A, PiNat.wordCylinder x) =
        (A.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [MeasureTheory.measure_biUnion_finset]
      · rw [Finset.sum_congr rfl fun x hx ↦ by
          simp only [A, Finset.mem_filter, Computability.mem_stringsOfLength] at hx
          rw [Computability.fairCoinMeasure_wordCylinder, hx.1], Finset.sum_const, nsmul_eq_mul]
      · intro x₁ hx₁ x₂ hx₂ hne
        rw [Finset.mem_coe, Finset.mem_filter, Computability.mem_stringsOfLength] at hx₁ hx₂
        dsimp [Function.onFun]; rw [PiNat.disjoint_wordCylinder_iff]
        rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
        · have ht : t = [] := List.eq_nil_of_length_eq_zero <| by
            have := hx₂.1; rw [List.length_append, hx₁.1] at this; omega
          exact hne (by simp [ht])
        · have ht : t = [] := List.eq_nil_of_length_eq_zero <| by
            have := hx₁.1; rw [List.length_append, hx₂.1] at this; omega
          exact hne (by simp [ht])
      · intro x _; exact PiNat.measurableSet_wordCylinder x
    have hle_enn : (A.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
      hmeas ▸ (MeasureTheory.measure_mono hsub).trans
        (Computability.isMartinLofTest_universalMLTest.measure_le m)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using
      ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) hle_enn

lemma universalWordTest_dominates {V : Set (List Bool × ℕ)} (hV : IsMLSeqTest V) :
    ∃ a : ℕ, ∀ (x : List Bool) (r : ℕ), (x, r + a) ∈ V → (x, r) ∈ universalWordTest := by
  classical
  have hV' := isMLSeqTest_iff.mp hV
  let Vcyl : ℕ → Set (ℕ → Bool) := fun m ↦
    ⋃ (x : List Bool) (_ : (x, m) ∈ V), PiNat.wordCylinder x
  have hVcyl : Computability.IsMartinLofTest Vcyl := by
    refine Computability.isMartinLofTest_iff.mpr ⟨?_, fun m ↦ ?_⟩
    · refine Computability.isUniformCEOpenSeq_iff.mpr
        ⟨fun mx : ℕ × List Bool ↦ (mx.2, mx.1) ∈ V, ?_, fun _ ↦ rfl⟩
      exact (isMLSeqTestFor_iff.mp hV').1.comp (Primrec.snd.pair Primrec.fst).to_comp
    · have hVeq : Vcyl m = ⋃ σ ∈ {x : List Bool | (x, m) ∈ V}, PiNat.wordCylinder σ := rfl
      rw [hVeq, ← Computability.biUnion_minimalPrefixes_wordCylinder,
        Computability.fairCoinMeasure_biUnion_of_isPrefixFree
          (Computability.isPrefixFree_minimalPrefixes _), tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      let F' : Finset (List Bool) := F.map ⟨Subtype.val, Subtype.val_injective⟩
      let N := F'.sup List.length
      have hF'pf : InformationTheory.IsPrefixFree (F' : Set (List Bool)) := by
        intro a ha b hb hpref
        obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hb
        exact Computability.isPrefixFree_minimalPrefixes _ a'.1 a'.2 b'.1 b'.2 hpref
      have hF'mem : ∀ σ ∈ F', (σ, m) ∈ V := fun σ hσ ↦ by
        obtain ⟨σ', _, rfl⟩ := Finset.mem_map.mp hσ
        exact Computability.minimalPrefixes_subset _ σ'.2
      have hsum_real : ∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.1.length ≤ (2 : ℝ)⁻¹ ^ m := by
        have hsum_eq : ∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.1.length =
            ∑ σ ∈ F', ∑ w ∈ extWordsFinset σ N, uniformDistribution w := by
          simp only [F', Finset.sum_map, Function.Embedding.coeFn_mk]
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          rw [seqDist_sum_extWordsFinset_eq isSeqDistribution_uniformDistribution σ.1
            (Finset.le_sup (Finset.mem_map.mpr ⟨σ, hσ, rfl⟩)), uniformDistribution_apply]
        rw [hsum_eq, ← Finset.sum_biUnion]
        · have hsub : F'.biUnion (fun σ ↦ extWordsFinset σ N) ⊆
              (Computability.stringsOfLength N).filter (fun w ↦ (w, m) ∈ V) := by
            intro w hw; obtain ⟨σ, hσF', hww⟩ := Finset.mem_biUnion.mp hw
            rw [mem_extWordsFinset] at hww
            simp only [Finset.mem_filter, Computability.mem_stringsOfLength]
            refine ⟨hww.1, ?_⟩; obtain ⟨t, rfl⟩ := hww.2
            exact (isMLSeqTestFor_iff.mp hV').2.2.2 σ t m (hF'mem σ hσF')
          have hle_tsum : ∑ w ∈ F'.biUnion (fun σ ↦ extWordsFinset σ N), uniformDistribution w ≤
              ∑' y : {w : List Bool // w.length = N ∧ (w, m) ∈ V}, uniformDistribution y.1 := by
            rw [tsum_subtype_length_eq (fun w ↦ (w, m) ∈ V) uniformDistribution]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by simp)
          exact hle_tsum.trans ((isMLSeqTestFor_iff.mp hV').2.2.1 m N)
        · intro σ₁ hσ₁ σ₂ hσ₂ hne; refine disjoint_extWordsFinset ⟨fun h12 ↦
            hne (hF'pf σ₁ hσ₁ σ₂ hσ₂ h12), fun h21 ↦ hne.symm (hF'pf σ₂ hσ₂ σ₁ hσ₁ h21)⟩ N
      have hconv : (∑ σ ∈ F, (2 : ℝ≥0∞)⁻¹ ^ σ.1.length) =
          ENNReal.ofReal (∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.1.length) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      rw [hconv]; refine (ENNReal.ofReal_le_ofReal hsum_real).trans_eq ?_
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
  obtain ⟨a, ha⟩ := Computability.subset_universalMLTest_of_isMartinLofTest hVcyl
  refine ⟨a, fun x r hxr k hk ↦ ?_⟩
  have hka : (x, k + a) ∈ V := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk; subst hd; clear hk
    induction d with
    | zero => simpa using hxr
    | succ d ih =>
      have heq : k + (d + 1) + a = (k + d + a) + 1 := by omega
      rw [heq] at hxr; exact ih ((isMLSeqTestFor_iff.mp hV').2.1 x (k + d + a) hxr)
  exact (Set.subset_iUnion₂ (s := fun (y : List Bool) (_ : (y, k + a) ∈ V) ↦ PiNat.wordCylinder y)
    x hka).trans (ha k)

end Papers.arxiv_2401_13066
