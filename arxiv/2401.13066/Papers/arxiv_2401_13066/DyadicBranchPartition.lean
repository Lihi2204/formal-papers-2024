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

public import Papers.arxiv_2401_13066.Defs

import PaperLib.Computability.AlgorithmicRandomness.Basic
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 5 (Part IIIa): Computable Combinators and Distinct-Length Dyadic Branch Partition

Provides computable list combinators, dyadic exponent extraction (`dyadExp`), and the computable
distinct-length dyadic branch partitioning algorithm (`dyadicBranchPartition`) used in the proof
of Theorem 13 and Corollaries 1–2 of Lenhart K. Schubert, *Predictability and Randomness*
(`arXiv:2401.13066v1`, `main.tex:1769-1905`).
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

/-! ### Part 1: Computable Combinators and Dyadic Exponent Representation -/

lemma computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a) := by
  have hstep : Computable₂ fun (a : α) (q : ℕ × σ) ↦
      Option.elim (f a)[q.1]? q.2 fun b ↦ h a (q.2, b) := Computable₂.mk <|
    (Computable.option_casesOn ((Primrec.list_getElem? (α := β)).to_comp.comp
        (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd) (Computable₂.mk <| hh.comp
        (Computable.fst.comp Computable.fst)
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).of_eq
      fun p ↦ by cases (f p.1)[p.2.1]? <;> rfl
  refine (Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg hstep).of_eq fun a ↦ ?_
  suffices ∀ k, @Nat.rec (fun _ ↦ σ) (g a)
      (fun i acc ↦ Option.elim (f a)[i]? acc fun b ↦ h a (acc, b)) k =
      ((f a).take k).foldl (fun s b ↦ h a (s, b)) (g a) by simpa using this (f a).length
  intro k; induction k with | zero => rfl | succ i ih =>
    dsimp only; rw [ih]; by_cases hi : i < (f a).length
    · rw [List.getElem?_eq_getElem hi, List.take_succ_eq_append_getElem hi, List.foldl_append]; rfl
    · have hle := not_lt.mp hi; rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ i))]; rfl

private lemma computable_ite_rat_le {α σ : Type*} [Primcodable α] [Primcodable σ]
    {a b : α → ℚ} {t e : α → σ} (ha : Computable a) (hb : Computable b)
    (ht : Computable t) (he : Computable e) :
    Computable fun x ↦ if a x ≤ b x then t x else e x := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  have hiff (x : α) : f (a x, b x) = true ↔ a x ≤ b x :=
    (by simpa using congr_fun hfeq (a x, b x) : _ ↔ f (a x, b x) = true).symm
  exact (Computable.cond (hf.comp (ha.pair hb)) ht he).of_eq fun x ↦ by simp [Bool.cond_eq_ite,
    hiff]

lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).filter (p a) := by
  have hstep : Computable₂ fun (a : α) (accb : List β × β) ↦
      if p a accb.2 then accb.2 :: accb.1 else accb.1 :=
    Computable₂.mk <| (Computable.cond
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Primrec.list_cons.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd))
      (Computable.fst.comp Computable.snd)).of_eq fun _ ↦ Bool.cond_eq_ite _ _ _
  refine (Primrec.list_reverse.to_comp.comp
    (computable_list_foldl hf (Computable.const []) hstep)).of_eq fun a ↦ ?_
  suffices ∀ acc : List β,
      ((f a).foldl (fun acc b ↦ if p a b then b :: acc else acc) acc).reverse =
        acc.reverse ++ (f a).filter (p a) by simpa using this []
  induction f a with
  | nil => intro acc; simp
  | cons b t ih =>
    intro acc; simp only [List.foldl_cons, List.filter_cons]; cases p a b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
    · simp only [↓reduceIte, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

lemma computable_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → List β} {g : α → β → List γ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a ↦ (f a).flatMap (g a) := by
  have hstep : Computable₂ fun (a : α) (accb : List γ × β) ↦ accb.1 ++ g a accb.2 :=
    Computable₂.mk <| Primrec.list_append.to_comp.comp
      (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd))
  refine (computable_list_foldl hf (Computable.const ([] : List γ)) hstep).of_eq fun a ↦ ?_
  suffices ∀ acc : List γ, (f a).foldl (fun acc b ↦ acc ++ g a b) acc =
      acc ++ (f a).flatMap (g a) by simpa using this []
  induction f a with
  | nil => intro acc; simp
  | cons b t ih => intro acc; simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

/-- Minimal dyadic exponent `k < r.den` such that `r * 2 ^ k` is an integer (`0` if none). -/
def dyadExp (r : ℚ) : ℕ :=
  ((List.range r.den).filter fun k ↦ decide ((r * (2 : ℚ) ^ k).den = 1)).headD 0

private lemma dyadExp_def (r : ℚ) :
    dyadExp r = ((List.range r.den).filter fun k ↦ decide ((r * (2 : ℚ) ^ k).den = 1)).headD 0 := by
  unfold dyadExp; rfl

attribute [local irreducible] dyadExp

lemma computable_dyadExp : Computable dyadExp := by
  have hpred : Computable₂ fun (r : ℚ) (k : ℕ) ↦ decide ((r * (2 : ℚ) ^ k).den = 1) :=
    Computable₂.mk <| Primrec.eq.decide.to_comp.comp
      (Computability.computable_rat_den.comp
        (Computability.computable_rat_mul.comp Computable.fst
          (Computability.computable_rat_pow.comp (Computable.const 2) Computable.snd)))
      (Computable.const 1)
  have hhead : Computable fun l : List ℕ ↦ l.headD 0 :=
    (Primrec.option_getD.comp Primrec.list_head? (Primrec.const 0)).to_comp.of_eq fun l ↦ by
      cases l <;> rfl
  have hflt : Computable fun r : ℚ ↦
      (List.range r.den).filter fun k ↦ decide ((r * (2 : ℚ) ^ k).den = 1) :=
    computable_list_filter (Primrec.list_range.to_comp.comp Computability.computable_rat_den) hpred
  exact (hhead.comp hflt).of_eq fun r ↦ (dyadExp_def r).symm

lemma rat_mul_two_pow_den_eq_one_of_le {r : ℚ} (hr : IsDyadicRat r) {M : ℕ}
    (hM : dyadExp r ≤ M) : (r * (2 : ℚ) ^ M).den = 1 := by
  obtain ⟨a, m, hm⟩ := isDyadicRat_iff.mp hr
  have hdvd : r.den ∣ 2 ^ m := by
    have h1 : (r.num : ℚ) / r.den = (a : ℚ) / (2 : ℚ) ^ m := by rw [Rat.num_div_den, hm]
    have h2 : (r.num : ℤ) * (2 ^ m : ℕ) = a * (r.den : ℤ) := by
      exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz) (by positivity)).mp h1
    have h3 : r.den ∣ (r.num * ((2 ^ m : ℕ) : ℤ)).natAbs :=
      Int.ofNat_dvd_left.mp ⟨a, h2.trans (mul_comm _ _)⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
    exact r.reduced.symm.dvd_of_dvd_mul_left h3
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hj_den : (r * (2 : ℚ) ^ j).den = 1 := by
    have hq : r * (2 : ℚ) ^ j = (r.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den r]
      rw [hj]; push_cast; field_simp
    rw [hq, Rat.den_intCast]
  let L := (List.range r.den).filter fun k ↦ decide ((r * (2 : ℚ) ^ k).den = 1)
  have hj_mem : j ∈ L :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (hj ▸ Nat.lt_two_pow_self), by simp [hj_den]⟩
  have hhead : dyadExp r ∈ L := by
    rw [dyadExp_def]; change L.headD 0 ∈ L
    cases hL : L <;> [simp [hL] at hj_mem; simp [List.headD]]
  have hden0 : (r * (2 : ℚ) ^ dyadExp r).den = 1 := by simpa [L] using (List.mem_filter.mp hhead).2
  have hpow : r * (2 : ℚ) ^ M =
      (r * (2 : ℚ) ^ dyadExp r) * ((2 ^ (M - dyadExp r) : ℤ) : ℚ) := by
    calc r * (2 : ℚ) ^ M = r * (2 : ℚ) ^ (dyadExp r + (M - dyadExp r)) := by
          rw [Nat.add_sub_of_le hM]
      _ = (r * (2 : ℚ) ^ dyadExp r) * ((2 ^ (M - dyadExp r) : ℤ) : ℚ) := by
          rw [pow_add, mul_assoc]; push_cast; rfl
  rw [hpow, ((Rat.den_eq_one_iff _).mp hden0).symm]; norm_cast

/-! ### Part 2: Distinct-Length Dyadic Branch Partition -/

private abbrev DyadicState :=
  (List (List Bool) × List (List Bool)) × (List (List Bool) × (ℚ × ℚ))

/-- Kraft weight sum `∑ w ∈ L, 2 ^ (-|w|)` in `ℚ`. -/
def kraftSum (L : List (List Bool)) : ℚ :=
  (L.map fun w ↦ (2 : ℚ)⁻¹ ^ w.length).sum
lemma kraftSum_def (L : List (List Bool)) :
    kraftSum L = (L.map fun w ↦ (2 : ℚ)⁻¹ ^ w.length).sum := by
  unfold kraftSum; rfl
attribute [local irreducible] kraftSum

lemma kraftSum_nil : kraftSum [] = 0 := by simp [kraftSum_def]
lemma kraftSum_cons (w : List Bool) (L : List (List Bool)) :
    kraftSum (w :: L) = (2 : ℚ)⁻¹ ^ w.length + kraftSum L := by simp [kraftSum_def]
private lemma kraftSum_append (L₁ L₂ : List (List Bool)) :
    kraftSum (L₁ ++ L₂) = kraftSum L₁ + kraftSum L₂ := by simp [kraftSum_def]
private lemma kraftSum_perm {L₁ L₂ : List (List Bool)} (h : L₁.Perm L₂) :
    kraftSum L₁ = kraftSum L₂ := by rw [kraftSum_def, kraftSum_def]; exact (h.map _).sum_eq
private lemma kraftSum_nonneg (L : List (List Bool)) : 0 ≤ kraftSum L := by
  induction L with | nil => exact kraftSum_nil.ge | cons w t ih => rw [kraftSum_cons]; positivity
private lemma kraftSum_split (w : List Bool) :
    (2 : ℚ)⁻¹ ^ w.length =
      (2 : ℚ)⁻¹ ^ (w ++ [false]).length + (2 : ℚ)⁻¹ ^ (w ++ [true]).length := by
  simp [pow_succ']; ring

lemma le_foldr_max (L : List (List Bool)) (init : ℕ) :
    init ≤ L.foldr (fun w m ↦ max w.length m) init ∧
      ∀ w ∈ L, w.length ≤ L.foldr (fun w m ↦ max w.length m) init := by
  induction L with
  | nil => simp
  | cons a t ih =>
    refine ⟨ih.1.trans (le_max_right _ _), fun w hw ↦ ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [le_max_left _ _, (ih.2 w hw).trans (le_max_right _ _)]

lemma list_sum_map_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {L : List α} (hL : L.Nodup) (f : α → β) : ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hL.1),
      List.map_cons, List.sum_cons, ih hL.2]

lemma kraftSum_lt_of_gt_nodup {L : List (List Bool)} {k : ℕ}
    (hnd : (L.map List.length).Nodup) (hgt : ∀ w ∈ L, k < w.length) :
    kraftSum L < (2 : ℚ)⁻¹ ^ k := by
  let N := L.foldr (fun w m ↦ max w.length m) (k + 1)
  have hle := (le_foldr_max L (k + 1)).2
  have hkN := (le_foldr_max L (k + 1)).1
  have hsum_eq : kraftSum L = ∑ j ∈ (L.map List.length).toFinset, (2 : ℚ)⁻¹ ^ j := by
    rw [list_sum_map_toFinset hnd, List.map_map, kraftSum_def]; rfl
  have hsub : (L.map List.length).toFinset ⊆ Finset.Ico (k + 1) (N + 1) := fun j hj ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact Finset.mem_Ico.mpr ⟨hgt w hw, Nat.lt_succ_of_le (hle w hw)⟩
  have hle_ico : ∑ j ∈ (L.map List.length).toFinset, (2 : ℚ)⁻¹ ^ j ≤
      ∑ j ∈ Finset.Ico (k + 1) (N + 1), (2 : ℚ)⁻¹ ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hgeom : ∀ M, k ≤ M →
      ∑ j ∈ Finset.Ico (k + 1) (M + 1), (2 : ℚ)⁻¹ ^ j = (2 : ℚ)⁻¹ ^ k - (2 : ℚ)⁻¹ ^ M := by
    intro M; induction M with
    | zero =>
      intro hM; obtain rfl : k = 0 := by omega
      rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.Ico_self]; norm_num
    | succ m ih =>
      intro hM; rcases eq_or_lt_of_le hM with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), pow_succ']; ring
  have hg := hgeom N (Nat.le_of_succ_le hkN)
  have hp : (0 : ℚ) < (2 : ℚ)⁻¹ ^ N := by positivity
  rw [hsum_eq]; linarith

private def dyadicAtK (pool : List (List Bool)) (k : ℕ) : List (List Bool) :=
  pool.filter fun w ↦ decide (w.length = k)
private def dyadicGtK (pool : List (List Bool)) (k : ℕ) : List (List Bool) :=
  pool.filter fun w ↦ !decide (w.length = k)
private def splitChildren (L : List (List Bool)) : List (List Bool) :=
  L.flatMap fun w ↦ [w ++ [false], w ++ [true]]
private def takeBranch (S atK : List (List Bool)) (rem c : ℚ) :
    List (List Bool) × List (List Bool) × ℚ :=
  if c ≤ rem then match atK with | w :: rest => (w :: S, rest, rem - c) | [] => (S, [], rem)
  else (S, atK, rem)
private def dyadicStep (st : DyadicState) (k : ℕ) : DyadicState :=
  let c : ℚ := (2 : ℚ)⁻¹ ^ k
  let r0Res := takeBranch st.1.1 (dyadicAtK st.2.1 k) st.2.2.1 c
  let r1Res := takeBranch st.1.2 r0Res.2.1 st.2.2.2 c
  ((r0Res.1, r1Res.1), (dyadicGtK st.2.1 k ++ splitChildren r1Res.2.1, (r0Res.2.2, r1Res.2.2)))

/-- Partition a distinct-length prefix-free list `S` into two distinct-length prefix-free lists
with Kraft weights `r₀` and `r₁` (`kraftSum S = r₀ + r₁`). -/
def dyadicBranchPartition (S : List (List Bool)) (r₀ r₁ : ℚ) :
    List (List Bool) × List (List Bool) :=
  let M := max (S.foldr (fun w m ↦ max w.length m) 0) (max (dyadExp r₀) (dyadExp r₁))
  ((List.range (M + 1)).foldl dyadicStep (([], []), (S, (r₀, r₁)))).1

private lemma dyadicAtK_def (pool : List (List Bool)) (k : ℕ) :
    dyadicAtK pool k = pool.filter fun w ↦ decide (w.length = k) := rfl
private lemma dyadicGtK_def (pool : List (List Bool)) (k : ℕ) :
    dyadicGtK pool k = pool.filter fun w ↦ !decide (w.length = k) := rfl
private lemma splitChildren_def (L : List (List Bool)) :
    splitChildren L = L.flatMap fun w ↦ [w ++ [false], w ++ [true]] := rfl
private lemma takeBranch_eq_ite (S atK : List (List Bool)) (rem c : ℚ) :
    takeBranch S atK rem c = if c ≤ rem then
      if atK = [] then (S, [], rem) else (atK.headD [] :: S, List.tail atK, rem - c)
    else (S, atK, rem) := by dsimp only [takeBranch]; cases atK <;> simp
private lemma dyadicStep_def (st : DyadicState) (k : ℕ) :
    dyadicStep st k =
      let c : ℚ := (2 : ℚ)⁻¹ ^ k
      let r0Res := takeBranch st.1.1 (dyadicAtK st.2.1 k) st.2.2.1 c
      let r1Res := takeBranch st.1.2 r0Res.2.1 st.2.2.2 c
      ((r0Res.1, r1Res.1),
        (dyadicGtK st.2.1 k ++ splitChildren r1Res.2.1, (r0Res.2.2, r1Res.2.2))) := rfl
private lemma dyadicBranchPartition_def (S : List (List Bool)) (r₀ r₁ : ℚ) :
    dyadicBranchPartition S r₀ r₁ =
      ((List.range (max (S.foldr (fun w m ↦ max w.length m) 0)
        (max (dyadExp r₀) (dyadExp r₁)) + 1)).foldl dyadicStep (([], []), (S, (r₀, r₁)))).1 := by
  unfold dyadicBranchPartition; rfl

attribute [local irreducible]
  dyadicAtK dyadicGtK splitChildren takeBranch dyadicStep dyadicBranchPartition

private lemma computable_dyadicAtK : Computable₂ dyadicAtK := by
  refine Computable₂.mk ?_
  have hp : Computable₂ fun (x : List (List Bool) × ℕ) (w : List Bool) ↦ decide (w.length = x.2) :=
    Computable₂.mk <| Primrec.eq.decide.to_comp.comp
      (Primrec.list_length.to_comp.comp Computable.snd) (Computable.snd.comp Computable.fst)
  exact (computable_list_filter Computable.fst hp).of_eq fun x ↦ (dyadicAtK_def x.1 x.2).symm

private lemma computable_dyadicGtK : Computable₂ dyadicGtK := by
  refine Computable₂.mk ?_
  have hp : Computable₂ fun (x : List (List Bool) × ℕ) (w : List Bool) ↦ !decide (w.length = x.2) :=
    Computable₂.mk <| Primrec.not.to_comp.comp <| Primrec.eq.decide.to_comp.comp
      (Primrec.list_length.to_comp.comp Computable.snd) (Computable.snd.comp Computable.fst)
  exact (computable_list_filter Computable.fst hp).of_eq fun x ↦ (dyadicGtK_def x.1 x.2).symm

private lemma computable_splitChildren : Computable splitChildren := by
  have hc : Computable fun w : List Bool ↦ [w ++ [false], w ++ [true]] :=
    Primrec.list_cons.to_comp.comp
      (Primrec.list_append.to_comp.comp Computable.id (Computable.const [false]))
      (Primrec.list_cons.to_comp.comp
        (Primrec.list_append.to_comp.comp Computable.id (Computable.const [true]))
        (Computable.const []))
  exact (computable_list_flatMap Computable.id (Computable₂.mk <| hc.comp Computable.snd)).of_eq
    fun L ↦ (splitChildren_def L).symm

private lemma computable_takeBranch {α : Type*} [Primcodable α]
    {S atK : α → List (List Bool)} {rem c : α → ℚ}
    (hS : Computable S) (hat : Computable atK) (hrem : Computable rem) (hc : Computable c) :
    Computable fun p : α ↦ takeBranch (S p) (atK p) (rem p) (c p) := by
  have hhead : Computable fun l : List (List Bool) ↦ l.headD [] :=
    (Primrec.option_getD.comp Primrec.list_head? (Primrec.const ([] : List Bool))).to_comp.of_eq
      fun l ↦ by cases l <;> rfl
  have hcons : Computable fun p : α ↦
      ((atK p).headD [] :: S p, (List.tail (atK p), rem p - c p)) :=
    (Primrec.list_cons.to_comp.comp (hhead.comp hat) hS).pair
      ((Primrec.list_tail.to_comp.comp hat).pair (Computability.computable_rat_sub.comp hrem hc))
  have haux : Computable fun p : α ↦
      if atK p = [] then (S p, (([] : List (List Bool)), rem p))
      else ((atK p).headD [] :: S p, (List.tail (atK p), rem p - c p)) :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp hat (Computable.const []))
      (hS.pair ((Computable.const ([] : List (List Bool))).pair hrem)) hcons).of_eq
      fun p ↦ by cases h : decide (atK p = []) <;> simp_all [Bool.cond_eq_ite]
  exact (computable_ite_rat_le hc hrem haux
    (hS.pair (hat.pair hrem))).of_eq fun p ↦ (takeBranch_eq_ite _ _ _ _).symm

private lemma computable_dyadicStep : Computable₂ dyadicStep := by
  refine Computable₂.mk ?_
  let Arg := DyadicState × ℕ
  have hS₀ : Computable fun p : Arg ↦ p.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hS₁ : Computable fun p : Arg ↦ p.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hpool : Computable fun p : Arg ↦ p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hrem₀ : Computable fun p : Arg ↦ p.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hrem₁ : Computable fun p : Arg ↦ p.1.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hatK : Computable fun p : Arg ↦ dyadicAtK p.1.2.1 p.2 :=
    computable_dyadicAtK.comp hpool Computable.snd
  have hgtK : Computable fun p : Arg ↦ dyadicGtK p.1.2.1 p.2 :=
    computable_dyadicGtK.comp hpool Computable.snd
  have hc : Computable fun p : Arg ↦ (2 : ℚ)⁻¹ ^ p.2 :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.snd
  have hr0 := computable_takeBranch hS₀ hatK hrem₀ hc
  have hr1 := computable_takeBranch hS₁ (Computable.fst.comp (Computable.snd.comp hr0)) hrem₁ hc
  have hsp := computable_splitChildren.comp (Computable.fst.comp (Computable.snd.comp hr1))
  exact (((Computable.fst.comp hr0).pair (Computable.fst.comp hr1)).pair
    ((Primrec.list_append.to_comp.comp hgtK hsp).pair
      ((Computable.snd.comp (Computable.snd.comp hr0)).pair
        (Computable.snd.comp (Computable.snd.comp hr1))))).of_eq fun p ↦
    (dyadicStep_def p.1 p.2).symm

lemma computable_dyadicBranchPartition :
    Computable fun x : List (List Bool) × (ℚ × ℚ) ↦ dyadicBranchPartition x.1 x.2.1 x.2.2 := by
  let Arg := List (List Bool) × (ℚ × ℚ)
  have hrange : Computable fun x : Arg ↦
      List.range (max (x.1.foldr (fun w m ↦ max w.length m) 0)
        (max (dyadExp x.2.1) (dyadExp x.2.2)) + 1) :=
    Primrec.list_range.to_comp.comp (Computable.succ.comp (Primrec.nat_max.to_comp.comp
      (Computability.primrec_maxLenList.to_comp.comp Computable.fst)
      (Primrec.nat_max.to_comp.comp (computable_dyadExp.comp (Computable.fst.comp Computable.snd))
        (computable_dyadExp.comp (Computable.snd.comp Computable.snd)))))
  have hinit : Computable fun x : Arg ↦
      ((([], []), (x.1, x.2)) : DyadicState) :=
    (Computable.const (([] : List (List Bool)), ([] : List (List Bool)))).pair
      (Computable.fst.pair Computable.snd)
  have hstep : Computable₂ fun (_ : Arg) (q : DyadicState × ℕ) ↦ dyadicStep q.1 q.2 :=
    Computable₂.mk <| computable_dyadicStep.comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  exact (Computable.fst.comp (computable_list_foldl hrange hinit hstep)).of_eq fun x ↦
    (dyadicBranchPartition_def x.1 x.2.1 x.2.2).symm

lemma eq_of_prefix_len {α : Type*} {a b : List α} (h : a <+: b)
    (hlen : a.length = b.length) : a = b := by obtain ⟨t, rfl⟩ := h; cases t <;> simp_all

private lemma prefix_append_singleton_cases {u w : List Bool} {b : Bool}
    (h : u <+: w ++ [b]) : u <+: w ∨ u = w ++ [b] := by
  obtain ⟨t, ht⟩ := h
  cases hrev : t using List.reverseRecOn with
  | nil => right; simpa [hrev] using ht
  | append_singleton t' _ =>
    left; rw [hrev, ← List.append_assoc] at ht
    have h1 := congr_arg List.dropLast ht
    simp only [List.dropLast_concat] at h1; exact ⟨t', h1⟩

private lemma nodup_isPrefixFree_replace {L : List (List Bool)} {w : List Bool}
    (hnd : (w :: L).Nodup) (hpf : InformationTheory.IsPrefixFree {u | u ∈ w :: L}) :
    ((w ++ [false]) :: (w ++ [true]) :: L).Nodup ∧
      InformationTheory.IsPrefixFree {u | u ∈ (w ++ [false]) :: (w ++ [true]) :: L} := by
  obtain ⟨hw_not_mem, hLnd⟩ := List.nodup_cons.mp hnd
  have hno_pref : ∀ u ∈ L, ¬ u <+: w ∧ ¬ w <+: u := fun u hu ↦
    have hne : u ≠ w := fun heq ↦ hw_not_mem (heq ▸ hu)
    ⟨fun h ↦ hne (hpf u (by simp [hu]) w (by simp) h),
     fun h ↦ hne.symm (hpf w (by simp) u (by simp [hu]) h)⟩
  have hnot_c (b : Bool) : w ++ [b] ∉ L :=
    fun hmem ↦ (hno_pref _ hmem).2 (List.prefix_append w [b])
  refine ⟨List.nodup_cons.mpr ⟨by simp [hnot_c false],
      List.nodup_cons.mpr ⟨hnot_c true, hLnd⟩⟩, fun u₁ hu₁ u₂ hu₂ hpref ↦ ?_⟩
  simp only [List.mem_cons] at hu₁ hu₂
  rcases hu₁ with rfl | rfl | hu₁ <;> rcases hu₂ with rfl | rfl | hu₂
  · rfl
  · exfalso; exact absurd hpref (by simp [List.prefix_append_right_inj])
  · exfalso; exact (hno_pref u₂ hu₂).2 ((List.prefix_append w [false]).trans hpref)
  · exfalso; exact absurd hpref (by simp [List.prefix_append_right_inj])
  · rfl
  · exfalso; exact (hno_pref u₂ hu₂).2 ((List.prefix_append w [true]).trans hpref)
  · exfalso; rcases prefix_append_singleton_cases hpref with h | rfl
    exacts [(hno_pref u₁ hu₁).1 h, hnot_c false hu₁]
  · exfalso; rcases prefix_append_singleton_cases hpref with h | rfl
    exacts [(hno_pref u₁ hu₁).1 h, hnot_c true hu₁]
  · exact hpf u₁ (by simp [hu₁]) u₂ (by simp [hu₂]) hpref

private lemma dyadicStep_list_perm_split {pool : List (List Bool)} {k : ℕ} :
    pool.Perm (dyadicAtK pool k ++ dyadicGtK pool k) := by
  rw [dyadicAtK_def, dyadicGtK_def]
  induction pool with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]; by_cases h : a.length = k
    · simp only [h, decide_true, Bool.not_true]; exact ih.cons a
    · simp only [h, decide_false, Bool.not_false, Bool.false_eq_true]
      exact (ih.cons a).trans List.perm_middle.symm

private lemma list_filter_congr' {α : Type*} {L : List α} {p q : α → Bool}
    (h : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, h a List.mem_cons_self]
    cases q a <;> simp [ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private structure DyadicInv (S : List (List Bool)) (M : ℕ) (r₀ r₁ : ℚ) (k : ℕ)
    (st : DyadicState) : Prop where
  nodup_len₀ : (st.1.1.map List.length).Nodup
  nodup_len₁ : (st.1.2.map List.length).Nodup
  len_lt₀ : ∀ w ∈ st.1.1, w.length < k
  len_lt₁ : ∀ w ∈ st.1.2, w.length < k
  pool_ge : ∀ w ∈ st.2.1, k ≤ w.length
  pool_le : ∀ w ∈ st.2.1, w.length ≤ M
  pool_gt_nodup : ((st.2.1.filter fun w ↦ decide (k < w.length)).map List.length).Nodup
  all_nodup : (st.1.1 ++ st.1.2 ++ st.2.1).Nodup
  all_pf : InformationTheory.IsPrefixFree {w | w ∈ st.1.1 ++ st.1.2 ++ st.2.1}
  all_cov : (⋃ w ∈ st.1.1 ++ st.1.2 ++ st.2.1, PiNat.wordCylinder w) =
    ⋃ w ∈ S, PiNat.wordCylinder w
  all_ext : ∀ w ∈ st.1.1 ++ st.1.2 ++ st.2.1, ∃ u ∈ S, u <+: w
  rem₀_nonneg : 0 ≤ st.2.2.1
  rem₁_nonneg : 0 ≤ st.2.2.2
  rem₀_lt : st.2.2.1 < 2 * (2 : ℚ)⁻¹ ^ k
  rem₁_lt : st.2.2.2 < 2 * (2 : ℚ)⁻¹ ^ k
  rem₀_den : (st.2.2.1 * (2 : ℚ) ^ M).den = 1
  rem₁_den : (st.2.2.2 * (2 : ℚ) ^ M).den = 1
  sum₀ : kraftSum st.1.1 + st.2.2.1 = r₀
  sum₁ : kraftSum st.1.2 + st.2.2.2 = r₁
  sum_pool : kraftSum st.2.1 = st.2.2.1 + st.2.2.2

private lemma rat_mul_two_pow_sub_den_eq_one {rem : ℚ} {k M : ℕ} (hkM : k ≤ M)
    (hrem : (rem * (2 : ℚ) ^ M).den = 1) :
    ((rem - (2 : ℚ)⁻¹ ^ k) * (2 : ℚ) ^ M).den = 1 := by
  have hsub : (rem - (2 : ℚ)⁻¹ ^ k) * (2 : ℚ) ^ M =
      rem * (2 : ℚ) ^ M - ((2 ^ (M - k) : ℤ) : ℚ) := by
    rw [sub_mul, inv_pow]
    have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ k * (2 : ℚ) ^ (M - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkM]
    rw [hpow]; push_cast; field_simp
  rw [hsub, ((Rat.den_eq_one_iff _).mp hrem).symm]; norm_cast

private lemma takeBranch_inv {S rem_list : List (List Bool)} {rem : ℚ} {k M : ℕ}
    (hkM : k ≤ M) (hnd : (S.map List.length).Nodup) (hlt : ∀ w ∈ S, w.length < k)
    (hrem_nn : 0 ≤ rem) (hrem_lt : rem < 2 * (2 : ℚ)⁻¹ ^ k)
    (hrem_den : (rem * (2 : ℚ) ^ M).den = 1) (hrem_len : ∀ w ∈ rem_list, w.length = k)
    (hle_at : (if (2 : ℚ)⁻¹ ^ k ≤ rem then 1 else 0) ≤ rem_list.length) :
    let res := takeBranch S rem_list rem ((2 : ℚ)⁻¹ ^ k)
    (res.1.map List.length).Nodup ∧ (∀ w ∈ res.1, w.length < k + 1) ∧
      0 ≤ res.2.2 ∧ res.2.2 < 2 * (2 : ℚ)⁻¹ ^ (k + 1) ∧
      (res.2.2 * (2 : ℚ) ^ M).den = 1 ∧
      ∃ picked : List (List Bool),
        rem_list.Perm (picked ++ res.2.1) ∧
        picked.length = (if (2 : ℚ)⁻¹ ^ k ≤ rem then 1 else 0) ∧
        res.1 = picked ++ S ∧ kraftSum res.1 + res.2.2 = kraftSum S + rem := by
  have hc2 : 2 * (2 : ℚ)⁻¹ ^ (k + 1) = (2 : ℚ)⁻¹ ^ k := by rw [pow_succ']; ring
  by_cases hc : (2 : ℚ)⁻¹ ^ k ≤ rem
  · cases rem_list with
    | nil => simp only [hc, ↓reduceIte, List.length_nil] at hle_at; omega
    | cons w rest =>
      have hw_len : w.length = k := hrem_len w List.mem_cons_self
      rw [takeBranch_eq_ite]
      simp only [hc, ↓reduceIte, List.cons_ne_nil, List.headD_cons, List.tail_cons]
      refine ⟨?_, ?_, sub_nonneg.mpr hc, ?_, rat_mul_two_pow_sub_den_eq_one hkM hrem_den,
        [w], by simp, by simp, rfl, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hm ↦ by obtain ⟨u, hu, huw⟩ := List.mem_map.mp hm; have := hlt u hu; omega, hnd⟩
      · intro u hu; rcases List.mem_cons.mp hu with rfl | hu
        exacts [by omega, Nat.lt_succ_of_lt (hlt u hu)]
      · rw [hc2]; linarith
      · rw [kraftSum_cons, hw_len]; ring
  · rw [takeBranch_eq_ite]; simp only [hc, ↓reduceIte]
    exact ⟨hnd, fun w hw ↦ Nat.lt_succ_of_lt (hlt w hw), hrem_nn, hc2 ▸ lt_of_not_ge hc,
      hrem_den, [], by simp, by simp, rfl, by simp⟩

private lemma rem_zero_or_eq_of_eq_M {rem : ℚ} {M : ℕ}
    (hnn : 0 ≤ rem) (hlt : rem < 2 * (2 : ℚ)⁻¹ ^ M) (hden : (rem * (2 : ℚ) ^ M).den = 1) :
    rem = 0 ∨ rem = (2 : ℚ)⁻¹ ^ M := by
  have h0 : 0 ≤ (rem * (2 : ℚ) ^ M).num := Rat.num_nonneg.mpr (mul_nonneg hnn (by positivity))
  have h1 : (rem * (2 : ℚ) ^ M).num < 2 := by
    have h2 : (2 : ℚ)⁻¹ ^ M * (2 : ℚ) ^ M = 1 := by rw [inv_pow]; field_simp
    have hmul : rem * (2 : ℚ) ^ M < 2 :=
      (mul_lt_mul_of_pos_right hlt (by positivity)).trans_eq (by rw [mul_assoc, h2, mul_one])
    rw [← (Rat.den_eq_one_iff _).mp hden] at hmul; exact_mod_cast hmul
  rcases (by omega : (rem * (2 : ℚ) ^ M).num = 0 ∨ (rem * (2 : ℚ) ^ M).num = 1) with hz | hone
  · left; exact (mul_eq_zero.mp (by rw [← (Rat.den_eq_one_iff _).mp hden, hz]; simp)).resolve_right
      (by positivity)
  · right; rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rw [← (Rat.den_eq_one_iff _).mp hden, hone]; simp)

private lemma splitChildren_spec {A gtK rem₁ : List (List Bool)} {k : ℕ}
    (hlen1 : rem₁.length ≤ 1) (hrem_len : ∀ w ∈ rem₁, w.length = k)
    (hnd_mid : (A ++ (gtK ++ rem₁)).Nodup)
    (hpf_mid : InformationTheory.IsPrefixFree {w | w ∈ A ++ (gtK ++ rem₁)}) :
    (A ++ (gtK ++ splitChildren rem₁)).Nodup ∧
      InformationTheory.IsPrefixFree {w | w ∈ A ++ (gtK ++ splitChildren rem₁)} ∧
      (⋃ w ∈ rem₁, PiNat.wordCylinder w) =
        (⋃ w ∈ splitChildren rem₁, PiNat.wordCylinder w) ∧
      kraftSum (splitChildren rem₁) = kraftSum rem₁ ∧
      (∀ w ∈ splitChildren rem₁, w.length = k + 1) ∧
      (∀ w ∈ splitChildren rem₁, ∃ u ∈ rem₁, u <+: w) := by
  rw [splitChildren_def]
  rcases rem₁ with _ | ⟨w, _ | ⟨u, t⟩⟩
  · simp only [List.flatMap_nil, List.append_nil] at hnd_mid hpf_mid ⊢
    exact ⟨hnd_mid, hpf_mid, by simp, by simp, by simp, by simp⟩
  · have hw_len : w.length = k := hrem_len w List.mem_cons_self
    have hperm_w : (A ++ (gtK ++ [w])).Perm (w :: (A ++ gtK)) := by
      rw [List.perm_iff_count]; intro x
      simp only [List.count_append, List.count_cons, List.count_nil]; ring
    obtain ⟨hnd_rep, hpf_rep⟩ := nodup_isPrefixFree_replace
      (hperm_w.nodup_iff.mp hnd_mid)
      (fun a ha b hb ↦ hpf_mid a (hperm_w.symm.subset ha) b (hperm_w.symm.subset hb))
    have hperm_end : (A ++ (gtK ++ [w ++ [false], w ++ [true]])).Perm
        ((w ++ [false]) :: (w ++ [true]) :: (A ++ gtK)) := by
      rw [List.perm_iff_count]; intro x
      simp only [List.count_append, List.count_cons, List.count_nil]; ring
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨hperm_end.nodup_iff.mpr hnd_rep,
      fun a ha b hb ↦ hpf_rep a (hperm_end.subset ha) b (hperm_end.subset hb), ?_, ?_, ?_, ?_⟩
    · have hu1 : (⋃ z ∈ [w], PiNat.wordCylinder z) = PiNat.wordCylinder w := by ext z; simp
      have hu2 : (⋃ z ∈ [w ++ [false], w ++ [true]], PiNat.wordCylinder z) =
          PiNat.wordCylinder (w ++ [false]) ∪ PiNat.wordCylinder (w ++ [true]) := by
        ext z; simp
      rw [hu1, hu2, ← Computability.wordCylinder_eq_union_children w]
    · simp [kraftSum_cons, kraftSum_nil, kraftSum_split w]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl) <;> simp [hw_len]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl) <;> exact ⟨w, by simp, List.prefix_append w _⟩
  · simp at hlen1

private lemma dyadicStep_counts {atK_len d₀ d₁ : ℕ} {c rem₀ rem₁ sum_pool sum_gtK : ℚ}
    (hc0 : 0 ≤ c) (hd₀ : d₀ = if c ≤ rem₀ then 1 else 0) (hd₁ : d₁ = if c ≤ rem₁ then 1 else 0)
    (hsum : sum_pool = (atK_len : ℚ) * c + sum_gtK) (hsp : sum_pool = rem₀ + rem₁)
    (hgtK_lt : sum_gtK < c) (hgtK_nn : 0 ≤ sum_gtK) (hr0_nn : 0 ≤ rem₀) (hr1_nn : 0 ≤ rem₁)
    (hr0_lt : rem₀ < 2 * c) (hr1_lt : rem₁ < 2 * c) :
    d₀ + d₁ ≤ atK_len ∧ atK_len - (d₀ + d₁) ≤ 1 := by
  have hrem_bnds : ∀ rem : ℚ, 0 ≤ rem → rem < 2 * c →
      0 ≤ (if c ≤ rem then rem - c else rem) ∧ (if c ≤ rem then rem - c else rem) < c := by
    intro rem hnn hlt; split_ifs with h
    exacts [⟨sub_nonneg.mpr h, by linarith⟩, ⟨hnn, lt_of_not_ge h⟩]
  have hrem₀_new := hrem_bnds rem₀ hr0_nn hr0_lt
  have hrem₁_new := hrem_bnds rem₁ hr1_nn hr1_lt
  have hrem_sum_new : (if c ≤ rem₀ then rem₀ - c else rem₀) +
      (if c ≤ rem₁ then rem₁ - c else rem₁) = rem₀ + rem₁ - ((d₀ + d₁ : ℕ) : ℚ) * c := by
    by_cases h0 : c ≤ rem₀ <;> by_cases h1 : c ≤ rem₁ <;> simp [hd₀, hd₁, h0, h1] <;> ring
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hcast : ((atK_len : ℚ) + 1) * c ≤ ((d₀ + d₁ : ℕ) : ℚ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_of_not_ge hlt) hc0
    have hneg : (if c ≤ rem₀ then rem₀ - c else rem₀) +
        (if c ≤ rem₁ then rem₁ - c else rem₁) < 0 := by rw [hrem_sum_new, ← hsp, hsum]; linarith
    linarith [hrem₀_new.1, hrem₁_new.1]
  · by_contra hgt
    have hcast : (((d₀ + d₁ : ℕ) : ℚ) + 2) * c ≤ (atK_len : ℚ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d₀ + d₁ + 2 ≤ atK_len)) hc0
    have hbig : 2 * c ≤ (if c ≤ rem₀ then rem₀ - c else rem₀) +
        (if c ≤ rem₁ then rem₁ - c else rem₁) := by rw [hrem_sum_new, ← hsp, hsum]; linarith
    linarith [hrem₀_new.2, hrem₁_new.2]

private lemma dyadicStep_preserves_inv {S : List (List Bool)} {M : ℕ} {r₀ r₁ : ℚ}
    {k : ℕ} (hkM : k ≤ M) {st : DyadicState} (hinv : DyadicInv S M r₀ r₁ k st) :
    DyadicInv S M r₀ r₁ (k + 1) (dyadicStep st k) := by
  rcases st with ⟨⟨S₀, S₁⟩, ⟨pool, ⟨rem₀, rem₁⟩⟩⟩
  rw [dyadicStep_def]; dsimp only at hinv ⊢
  let atK := dyadicAtK pool k
  let gtK := dyadicGtK pool k
  let c : ℚ := (2 : ℚ)⁻¹ ^ k
  have hgtK_eq : gtK = pool.filter fun w ↦ decide (k < w.length) := by
    dsimp only [gtK]; rw [dyadicGtK_def]; exact list_filter_congr' fun w hw ↦ by
      have := hinv.pool_ge w hw; rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega
  have hgtK_nd : (gtK.map List.length).Nodup := hgtK_eq ▸ hinv.pool_gt_nodup
  have hgtK_lt : kraftSum gtK < c := kraftSum_lt_of_gt_nodup hgtK_nd fun w hw ↦ by
    rw [hgtK_eq, List.mem_filter, decide_eq_true_eq] at hw; exact hw.2
  have hperm_pool : pool.Perm (atK ++ gtK) := dyadicStep_list_perm_split
  have hatK_len : ∀ w ∈ atK, w.length = k := fun w hw ↦ by
    dsimp only [atK] at hw; rw [dyadicAtK_def, List.mem_filter, decide_eq_true_eq] at hw; exact hw.2
  have hsum_pool : kraftSum pool = (atK.length : ℚ) * c + kraftSum gtK := by
    rw [kraftSum_perm hperm_pool, kraftSum_append]
    have hatK_sum : ∀ L' : List (List Bool), (∀ w ∈ L', w.length = k) →
        kraftSum L' = (L'.length : ℚ) * c := fun L' hL' ↦ by
      induction L' with
      | nil => simp [kraftSum_nil]
      | cons a t ih =>
        rw [kraftSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          hL' a List.mem_cons_self, ih fun w hw ↦ hL' w (List.mem_cons_of_mem _ hw)]; ring
    rw [hatK_sum atK hatK_len]
  obtain ⟨d₀, hd₀⟩ : ∃ d : ℕ, d = if c ≤ rem₀ then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨d₁, hd₁⟩ : ∃ d : ℕ, d = if c ≤ rem₁ then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨hdiff_ge, hdiff_le⟩ := dyadicStep_counts (by positivity : 0 ≤ c) hd₀ hd₁ hsum_pool
    hinv.sum_pool hgtK_lt (kraftSum_nonneg gtK) hinv.rem₀_nonneg hinv.rem₁_nonneg
    hinv.rem₀_lt hinv.rem₁_lt
  obtain ⟨r0Res, hr0_eq⟩ : ∃ x, x = takeBranch S₀ atK rem₀ c := ⟨_, rfl⟩
  obtain ⟨hnd₀, hlt₀, hrem₀_nn, hrem₀_lt, hrem₀_den, P₀, hperm₀, hP₀_len, hS₀', hsum₀'⟩ :=
    takeBranch_inv (S := S₀) (rem_list := atK) (rem := rem₀) hkM hinv.nodup_len₀ hinv.len_lt₀
      hinv.rem₀_nonneg hinv.rem₀_lt hinv.rem₀_den hatK_len
      (by omega : (if c ≤ rem₀ then 1 else 0) ≤ atK.length)
  rw [show (2 : ℚ)⁻¹ ^ k = c from rfl] at hP₀_len
  rw [show (2 : ℚ)⁻¹ ^ k = c from rfl, ← hr0_eq] at hnd₀ hlt₀ hrem₀_nn hrem₀_lt
  rw [show (2 : ℚ)⁻¹ ^ k = c from rfl, ← hr0_eq] at hrem₀_den hperm₀ hS₀' hsum₀'
  have hrem₁_len : ∀ w ∈ r0Res.2.1, w.length = k := fun w hw ↦
    hatK_len w (hperm₀.symm.subset (List.mem_append_right P₀ hw))
  have hr0_len : r0Res.2.1.length = atK.length - d₀ := by
    have := hperm₀.length_eq; rw [List.length_append, hP₀_len] at this; omega
  obtain ⟨r1Res, hr1_eq⟩ : ∃ x, x = takeBranch S₁ r0Res.2.1 rem₁ c := ⟨_, rfl⟩
  obtain ⟨hnd₁, hlt₁, hrem₁_nn, hrem₁_lt, hrem₁_den, P₁, hperm₁, hP₁_len, hS₁', hsum₁'⟩ :=
    takeBranch_inv (S := S₁) (rem_list := r0Res.2.1) (rem := rem₁) hkM hinv.nodup_len₁
      hinv.len_lt₁ hinv.rem₁_nonneg hinv.rem₁_lt hinv.rem₁_den hrem₁_len
      (by omega : (if c ≤ rem₁ then 1 else 0) ≤ r0Res.2.1.length)
  rw [show (2 : ℚ)⁻¹ ^ k = c from rfl] at hP₁_len
  rw [show (2 : ℚ)⁻¹ ^ k = c from rfl, ← hr1_eq] at hnd₁ hlt₁ hrem₁_nn hrem₁_lt
  rw [show (2 : ℚ)⁻¹ ^ k = c from rfl, ← hr1_eq] at hrem₁_den hperm₁ hS₁' hsum₁'
  have hr1_len : r1Res.2.1.length = atK.length - (d₀ + d₁) := by
    have := hperm₁.length_eq; rw [List.length_append, hP₁_len] at this; omega
  have hperm_pool' : pool.Perm ((P₀ ++ P₁ ++ r1Res.2.1) ++ gtK) :=
    hperm_pool.trans ((hperm₀.append_right gtK).trans
      (by simpa [List.append_assoc] using List.Perm.append_left P₀ (hperm₁.append_right gtK)))
  have hperm_step : (S₀ ++ S₁ ++ pool).Perm (r0Res.1 ++ r1Res.1 ++ (gtK ++ r1Res.2.1)) := by
    rw [hS₀', hS₁', List.perm_iff_count]
    intro x
    have hc := hperm_pool'.count_eq x
    simp only [List.count_append] at hc ⊢
    omega
  have hrem_r1 : ∀ w ∈ r1Res.2.1, w.length = k := fun w hw ↦
    hrem₁_len w (hperm₁.symm.subset (List.mem_append_right P₁ hw))
  obtain ⟨hnd_all, hpf_all, hcov_sp, hsum_sp, hlen_sp, hext_sp⟩ :=
    splitChildren_spec (by omega : r1Res.2.1.length ≤ 1) hrem_r1
      (hperm_step.nodup_iff.mp hinv.all_nodup)
      (fun a ha b hb ↦ hinv.all_pf a (hperm_step.symm.subset ha) b (hperm_step.symm.subset hb))
  let pool' := gtK ++ splitChildren r1Res.2.1
  have hcov_all : (⋃ w ∈ r0Res.1 ++ r1Res.1 ++ pool', PiNat.wordCylinder w) =
      ⋃ w ∈ S, PiNat.wordCylinder w := by
    rw [← hinv.all_cov]
    have hcov_mid : (⋃ w ∈ S₀ ++ S₁ ++ pool, PiNat.wordCylinder w) =
        ⋃ w ∈ r0Res.1 ++ r1Res.1 ++ (gtK ++ r1Res.2.1), PiNat.wordCylinder w := by
      ext z; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨w, hw, hz⟩ ↦ ⟨w, hperm_step.subset hw, hz⟩,
        fun ⟨w, hw, hz⟩ ↦ ⟨w, hperm_step.symm.subset hw, hz⟩⟩
    have hsplit_u (A B : List (List Bool)) :
        (⋃ w ∈ A ++ B, PiNat.wordCylinder w) =
          (⋃ w ∈ A, PiNat.wordCylinder w) ∪ (⋃ w ∈ B, PiNat.wordCylinder w) := by
      ext z; simp [or_and_right, exists_or]
    rw [hcov_mid, hsplit_u (r0Res.1 ++ r1Res.1) pool', hsplit_u gtK (splitChildren r1Res.2.1),
      hsplit_u (r0Res.1 ++ r1Res.1) (gtK ++ r1Res.2.1), hsplit_u gtK r1Res.2.1, hcov_sp]
  have hext_all : ∀ w ∈ r0Res.1 ++ r1Res.1 ++ pool', ∃ u ∈ S, u <+: w := fun w hw ↦ by
    rcases List.mem_append.mp hw with hw01 | hw_pool'
    · exact hinv.all_ext w (hperm_step.symm.subset (List.mem_append_left _ hw01))
    · rcases List.mem_append.mp hw_pool' with hw_gt | hw_sp
      · exact hinv.all_ext w
          (hperm_step.symm.subset (List.mem_append_right _ (List.mem_append_left _ hw_gt)))
      · obtain ⟨u, hu, huw⟩ := hext_sp w hw_sp
        obtain ⟨s, hs, hsu⟩ := hinv.all_ext u
          (hperm_step.symm.subset (List.mem_append_right _ (List.mem_append_right _ hu)))
        exact ⟨s, hs, hsu.trans huw⟩
  have hpool_ge' : ∀ w ∈ pool', k + 1 ≤ w.length := fun w hw ↦ by
    rcases List.mem_append.mp hw with hw_gt | hw_sp
    · rw [hgtK_eq, List.mem_filter, decide_eq_true_eq] at hw_gt; exact hw_gt.2
    · rw [hlen_sp w hw_sp]
  have hpool_le' : ∀ w ∈ pool', w.length ≤ M := fun w hw ↦ by
    rcases List.mem_append.mp hw with hw_gt | hw_sp
    · dsimp only [gtK] at hw_gt; rw [dyadicGtK_def] at hw_gt
      exact hinv.pool_le w (List.mem_of_mem_filter hw_gt)
    · rw [hlen_sp w hw_sp]; by_cases hkm : k = M
      · exfalso
        have hgt_nil : gtK = [] := by
          dsimp only [gtK]; rw [dyadicGtK_def]; exact List.filter_eq_nil_iff.mpr fun x hx ↦ by
            have := hinv.pool_le x hx; have := hinv.pool_ge x hx; simp [show x.length = k by omega]
        have hc_pos : (0 : ℚ) < c := by positivity
        have hrem_eq : ∀ rem : ℚ, 0 ≤ rem → rem < 2 * c → (rem * (2 : ℚ) ^ M).den = 1 →
            ((if c ≤ rem then (1 : ℕ) else 0) : ℚ) * c = rem := fun rem hnn hlt hden ↦ by
          rcases rem_zero_or_eq_of_eq_M hnn (hkm ▸ hlt) hden with rfl | rfl
          exacts [by simp [not_le.mpr hc_pos], by simp [c, hkm]]
        have hmul_eq : (atK.length : ℚ) * c = ((d₀ + d₁ : ℕ) : ℚ) * c := by
          have h0 := hrem_eq rem₀ hinv.rem₀_nonneg hinv.rem₀_lt hinv.rem₀_den
          have h1 := hrem_eq rem₁ hinv.rem₁_nonneg hinv.rem₁_lt hinv.rem₁_den
          have hsp : kraftSum pool = (atK.length : ℚ) * c := by
            rw [hsum_pool, hgt_nil, kraftSum_nil, add_zero]
          calc (atK.length : ℚ) * c = kraftSum pool := hsp.symm
            _ = rem₀ + rem₁ := hinv.sum_pool
            _ = ((if c ≤ rem₀ then (1 : ℕ) else 0) : ℚ) * c +
                  ((if c ≤ rem₁ then (1 : ℕ) else 0) : ℚ) * c := congrArg₂ (· + ·) h0.symm h1.symm
            _ = ((d₀ + d₁ : ℕ) : ℚ) * c := by rw [hd₀, hd₁]; push_cast; ring
        have hat_eq : atK.length = d₀ + d₁ :=
          by exact_mod_cast mul_right_cancel₀ hc_pos.ne' hmul_eq
        have hr1_nil : r1Res.2.1 = [] := List.length_eq_zero_iff.mp (by omega)
        simp [splitChildren_def, hr1_nil] at hw_sp
      · omega
  have hpool_gt_nd' : ((pool'.filter fun w ↦ decide (k + 1 < w.length)).map List.length).Nodup := by
    have hsp_nil : (splitChildren r1Res.2.1).filter (fun w ↦ decide (k + 1 < w.length)) = [] :=
      List.filter_eq_nil_iff.mpr fun w hw ↦ by simp [hlen_sp w hw]
    rw [List.filter_append, hsp_nil, List.append_nil]
    exact List.Sublist.nodup (List.filter_sublist.map List.length) hgtK_nd
  have hsum_pool' : kraftSum pool' = r0Res.2.2 + r1Res.2.2 := by
    rw [kraftSum_append, hsum_sp]
    have hpool_sum1 : kraftSum pool = kraftSum P₀ + kraftSum P₁ + kraftSum (gtK ++ r1Res.2.1) := by
      have hp' : pool.Perm (P₀ ++ P₁ ++ (gtK ++ r1Res.2.1)) :=
        hperm_pool'.trans (by
          rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
      rw [kraftSum_perm hp', kraftSum_append, kraftSum_append, add_assoc]
    have hp0 : kraftSum r0Res.1 = kraftSum P₀ + kraftSum S₀ := by rw [hS₀', kraftSum_append]
    have hp1 : kraftSum r1Res.1 = kraftSum P₁ + kraftSum S₁ := by rw [hS₁', kraftSum_append]
    rw [kraftSum_append] at hpool_sum1
    linarith [hinv.sum_pool, hsum₀', hsum₁', hp0, hp1]
  have hsum₀_fin : kraftSum r0Res.1 + r0Res.2.2 = r₀ := by linarith [hinv.sum₀, hsum₀']
  have hsum₁_fin : kraftSum r1Res.1 + r1Res.2.2 = r₁ := by linarith [hinv.sum₁, hsum₁']
  subst hr0_eq hr1_eq
  exact ⟨hnd₀, hnd₁, hlt₀, hlt₁, hpool_ge', hpool_le', hpool_gt_nd', hnd_all, hpf_all, hcov_all,
    hext_all, hrem₀_nn, hrem₁_nn, hrem₀_lt, hrem₁_lt, hrem₀_den, hrem₁_den,
    hsum₀_fin, hsum₁_fin, hsum_pool'⟩

lemma kraftSum_toFinset_real {S : List (List Bool)} (hS : S.Nodup) :
    ∑ x ∈ S.toFinset, (2 : ℝ)⁻¹ ^ x.length = (kraftSum S : ℝ) := by
  rw [list_sum_map_toFinset hS, kraftSum_def]
  simp [Function.comp_def]

lemma dyadicBranchPartition_spec {S : List (List Bool)} {r₀ r₁ : ℚ}
    (hS_len : (S.map List.length).Nodup)
    (hS_pf : InformationTheory.IsPrefixFree {w | w ∈ S})
    (hr₀_nn : 0 ≤ r₀) (hr₁_nn : 0 ≤ r₁)
    (hr₀_dy : IsDyadicRat r₀) (hr₁_dy : IsDyadicRat r₁)
    (hsum : kraftSum S = r₀ + r₁) :
    let res := dyadicBranchPartition S r₀ r₁
    (res.1.map List.length).Nodup ∧ (res.2.map List.length).Nodup ∧
      (res.1 ++ res.2).Nodup ∧
      InformationTheory.IsPrefixFree {w | w ∈ res.1 ++ res.2} ∧
      (⋃ w ∈ res.1 ++ res.2, PiNat.wordCylinder w) = ⋃ w ∈ S, PiNat.wordCylinder w ∧
      (∀ w ∈ res.1 ++ res.2, ∃ u ∈ S, u <+: w) ∧
      kraftSum res.1 = r₀ ∧ kraftSum res.2 = r₁ := by
  let M := max (S.foldr (fun w m ↦ max w.length m) 0) (max (dyadExp r₀) (dyadExp r₁))
  have hS_le : ∀ w ∈ S, w.length ≤ M := fun w hw ↦
    ((le_foldr_max S 0).2 w hw).trans (le_max_left _ _)
  have hkraft_le_one : kraftSum S ≤ 1 := by
    have hpf' : InformationTheory.IsPrefixFree (S.toFinset : Set (List Bool)) :=
      fun a ha b hb hab ↦ hS_pf a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) hab
    have hleR : (kraftSum S : ℝ) ≤ 1 := by
      rw [← kraftSum_toFinset_real (List.Nodup.of_map List.length hS_len)]
      exact hpf'.sum_two_inv_pow_length_le_one
    exact Rat.cast_le (K := ℝ).mp (by simpa using hleR)
  have hinit : DyadicInv S M r₀ r₁ 0 (([], []), (S, (r₀, r₁))) :=
    ⟨List.nodup_nil, List.nodup_nil, by simp, by simp, fun _ _ ↦ Nat.zero_le _, hS_le,
      List.Sublist.nodup (List.filter_sublist.map List.length) hS_len,
      List.Nodup.of_map List.length hS_len, hS_pf, by simp, fun w hw ↦ ⟨w, hw, List.prefix_refl _⟩,
      hr₀_nn, hr₁_nn, by linarith, by linarith,
      rat_mul_two_pow_den_eq_one_of_le hr₀_dy ((le_max_left _ _).trans (le_max_right _ _)),
      rat_mul_two_pow_den_eq_one_of_le hr₁_dy ((le_max_right _ _).trans (le_max_right _ _)),
      by simp [kraftSum_nil], by simp [kraftSum_nil], hsum⟩
  have hloop : ∀ m ≤ M + 1,
      DyadicInv S M r₀ r₁ m ((List.range m).foldl dyadicStep (([], []), (S, (r₀, r₁)))) :=
    fun m hm ↦ by
      induction m with
      | zero => simpa using hinit
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact dyadicStep_preserves_inv (by omega) (ih (by omega))
  have hfin := hloop (M + 1) le_rfl
  rw [dyadicBranchPartition_def]
  let finSt := (List.range (M + 1)).foldl dyadicStep (([], []), (S, (r₀, r₁)))
  dsimp only
  change (finSt.1.1.map List.length).Nodup ∧ (finSt.1.2.map List.length).Nodup ∧
    (finSt.1.1 ++ finSt.1.2).Nodup ∧
    InformationTheory.IsPrefixFree {w | w ∈ finSt.1.1 ++ finSt.1.2} ∧
    (⋃ w ∈ finSt.1.1 ++ finSt.1.2, PiNat.wordCylinder w) = ⋃ w ∈ S, PiNat.wordCylinder w ∧
    (∀ w ∈ finSt.1.1 ++ finSt.1.2, ∃ u ∈ S, u <+: w) ∧
    kraftSum finSt.1.1 = r₀ ∧ kraftSum finSt.1.2 = r₁
  have hpool_nil : finSt.2.1 = [] := by
    cases hp : finSt.2.1 with
    | nil => rfl
    | cons w tail =>
      have hwmem : w ∈ (List.foldl dyadicStep (([], []), S, r₀, r₁) (List.range (M + 1))).2.1 :=
        by change w ∈ finSt.2.1; rw [hp]; simp
      have := hfin.pool_ge w hwmem; have := hfin.pool_le w hwmem; omega
  have hsp := hfin.sum_pool
  rw [hpool_nil, kraftSum_nil] at hsp
  have hrem₀_0 : finSt.2.2.1 = 0 := by linarith [hfin.rem₀_nonneg, hfin.rem₁_nonneg]
  have hrem₁_0 : finSt.2.2.2 = 0 := by linarith [hfin.rem₀_nonneg, hfin.rem₁_nonneg]
  refine ⟨hfin.nodup_len₀, hfin.nodup_len₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnd := hfin.all_nodup
    change (finSt.1.1 ++ finSt.1.2 ++ finSt.2.1).Nodup at hnd
    simpa [hpool_nil] using hnd
  · have hpf := hfin.all_pf
    change InformationTheory.IsPrefixFree {w | w ∈ finSt.1.1 ++ finSt.1.2 ++ finSt.2.1} at hpf
    simpa [hpool_nil] using hpf
  · have hcov := hfin.all_cov
    change (⋃ w ∈ finSt.1.1 ++ finSt.1.2 ++ finSt.2.1, PiNat.wordCylinder w) = _ at hcov
    simpa [hpool_nil] using hcov
  · intro w hw
    have hext := hfin.all_ext w
    change w ∈ finSt.1.1 ++ finSt.1.2 ++ finSt.2.1 → _ at hext
    exact hext (by simpa [hpool_nil] using hw)
  · linarith [hfin.sum₀, hrem₀_0]
  · linarith [hfin.sum₁, hrem₁_0]

end Papers.arxiv_2401_13066
