module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Zimand, "On one-way functions and
   the average time complexity of almost-optimal compression", arXiv:2412.03392,
   https://arxiv.org/abs/2412.03392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03392.OnlinePeeling
public import Papers.arxiv_2412_03392.Defs
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import Mathlib.Computability.PartrecCode
import CslibFrontier.Computability.Kolmogorov.Basic
import CslibFrontier.Computability.Kolmogorov.KraftChaitin
import CslibFrontier.Computability.Kolmogorov.Partrec
import CslibFrontier.Computability.Kolmogorov.PrefixFree
import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Foundations.Data.Nat.Primrec
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix-Free Universal Decoder and Dovetailing Enumeration

Builds the Kraft cardinality bound, compression parameter schedule, prefix-monotone dovetailing
enumeration `enumK`, and single fixed prefix-free partial recursive decoder `bauwensZimandDecode`
supporting Theorem 3 (`t:bau-zim`, `main.tex:182-188`) in `UniversalCompression.lean`.

## Main definitions

* `Papers.arxiv_2412_03392.bzFPNeed`: fingerprint width parameter schedule.
* `Papers.arxiv_2412_03392.appendNew`, `enumKStep`, `enumK`: prefix-monotone, duplicate-free
  dovetailing enumeration of length-`n` strings with `K(y) ≤ m`.
* `Papers.arxiv_2412_03392.bzCondOutLen`, `bzParse`, `bauwensZimandStep`,
  `bauwensZimandDecode`: single fixed prefix-free partial recursive decoder.

## Main results

* `Papers.arxiv_2412_03392.card_filter_K_le`: Kraft cardinality bound
  `#{y : BitString n | K (List.ofFn y) ≤ m} ≤ 2 ^ m`.
* `Papers.arxiv_2412_03392.exists_bauwensZimandCode`: every output of `bauwensZimandDecode`
  is produced by `universalPrefixBits` with a fixed code header prefix.
-/

public section

namespace Papers.arxiv_2412_03392

open Cslib Cslib.BitString Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Encodable Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Kraft cardinality bound for prefix-free Kolmogorov complexity -/

/-- At most `2 ^ m` binary strings of length `n` have prefix-free Kolmogorov complexity `≤ m`. -/
theorem card_filter_K_le (n m : ℕ) :
    (Finset.univ.filter fun y : BitString n => K (List.ofFn y) ≤ m).card ≤ 2 ^ m := by
  classical
  let S : Finset (BitString n) := Finset.univ.filter fun y : BitString n => K (List.ofFn y) ≤ m
  choose prog hprog_prod hprog_len using fun y : BitString n =>
    exists_program_length_eq_K (List.ofFn y)
  have hinj : Set.InjOn prog (S : Set (BitString n)) := by
    intro y₁ _ y₂ _ heq
    have h1 := hprog_prod y₁
    have h2 := hprog_prod y₂
    rw [heq] at h1
    exact List.ofFn_injective (h1.unique h2)
  let P : Finset (List Bool) := S.image prog
  have hP_sub : (P : Set (List Bool)) ⊆ universalPrefixBits.haltingSet := by
    intro w hw
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact ⟨List.ofFn y, hprog_prod y⟩
  have hkraft : ∑ w ∈ P, (2 : ℝ)⁻¹ ^ w.length ≤ 1 :=
    isPrefixFree_universalPrefixBits.finsetSum_two_inv_pow_length_le_one hP_sub
  have hsum_ge : (S.card : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ ∑ w ∈ P, (2 : ℝ)⁻¹ ^ w.length := by
    rw [Finset.sum_image hinj]
    calc (S.card : ℝ) * (2 : ℝ)⁻¹ ^ m
        = ∑ _y ∈ S, (2 : ℝ)⁻¹ ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ S, (2 : ℝ)⁻¹ ^ (prog y).length := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hle : (prog y).length ≤ m := by
            rw [hprog_len y]; exact (Finset.mem_filter.mp hy).2
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) hle
  have hreal : (S.card : ℝ) ≤ (2 : ℝ) ^ m := by
    have hle1 : (S.card : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ 1 := hsum_ge.trans hkraft
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [inv_pow] at hle1
    have := mul_le_mul_of_nonneg_right hle1 hpos.le
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
    exact this
  exact_mod_cast hreal

/-! ### 2. Fingerprint width parameter schedule and arithmetic bounds -/

/-- Fingerprint width parameter ensuring collision probability `≤ 2 ^ (-(eLog + 3))`. -/
@[expose] def bzFPNeed (n m eLog : ℕ) : ℕ :=
  allScalesLoss n m (eLog + 3) + Nat.clog 2 (m + 2) + Nat.clog 2 (n + 2) + 2 * eLog + 10

/-- Formula for `bzFPNeed`. -/
theorem bzFPNeed_eq_add (n m eLog : ℕ) :
    bzFPNeed n m eLog =
      allScalesLoss n m (eLog + 3) + Nat.clog 2 (m + 2) + Nat.clog 2 (n + 2) + 2 * eLog + 10 := rfl

/-- Fingerprint width bound required by `peelRun_good_recovery`. -/
theorem bzFPNeed_satisfies_bound (n m eLog : ℕ) :
    (m + 1) * 2 ^ (allScalesLoss n m (eLog + 3) + eLog + 5) * n * 2 ^ (eLog + 3) ≤
      2 ^ (2 * 3 ^ fpExp (bzFPNeed n m eLog)) := by
  have hm : m + 1 ≤ 2 ^ Nat.clog 2 (m + 2) :=
    (Nat.le_succ (m + 1)).trans (Nat.le_pow_clog (by decide) (m + 2))
  have hn : n ≤ 2 ^ Nat.clog 2 (n + 2) :=
    (by omega : n ≤ n + 2).trans (Nat.le_pow_clog (by decide) (n + 2))
  have h1 : (m + 1) * 2 ^ (allScalesLoss n m (eLog + 3) + eLog + 5) * n * 2 ^ (eLog + 3) ≤
      2 ^ (Nat.clog 2 (m + 2) + (allScalesLoss n m (eLog + 3) + eLog + 5) +
        Nat.clog 2 (n + 2) + (eLog + 3)) := by
    calc (m + 1) * 2 ^ (allScalesLoss n m (eLog + 3) + eLog + 5) * n * 2 ^ (eLog + 3)
        ≤ 2 ^ Nat.clog 2 (m + 2) * 2 ^ (allScalesLoss n m (eLog + 3) + eLog + 5) *
            2 ^ Nat.clog 2 (n + 2) * 2 ^ (eLog + 3) := by gcongr
      _ = 2 ^ (Nat.clog 2 (m + 2) + (allScalesLoss n m (eLog + 3) + eLog + 5) +
            Nat.clog 2 (n + 2) + (eLog + 3)) := by simp only [← pow_add]
  have hw : Nat.clog 2 (m + 2) + (allScalesLoss n m (eLog + 3) + eLog + 5) +
      Nat.clog 2 (n + 2) + (eLog + 3) ≤ 2 * 3 ^ fpExp (bzFPNeed n m eLog) := by
    have hge := fpWidth_ge (bzFPNeed n m eLog)
    rw [fpWidth_eq_two_mul_three_pow] at hge
    unfold bzFPNeed at hge ⊢
    omega
  exact h1.trans (Nat.pow_le_pow_right (by decide) hw)

/-- Bit length `k.size` is at most `k`. -/
theorem nat_size_le_self (k : ℕ) : k.size ≤ k := by
  rw [Nat.size_le]
  exact Nat.lt_two_pow_self

/-- Bit length `k.size` is at most `⌈log₂(k + 2)⌉`. -/
theorem nat_size_le_clog_add_two (k : ℕ) : k.size ≤ Nat.clog 2 (k + 2) := by
  rw [Nat.size_le]
  calc k < k + 2 := by omega
    _ ≤ 2 ^ Nat.clog 2 (k + 2) := Nat.le_pow_clog (by decide) (k + 2)

/-- `⌈log₂(k + 2)⌉ ≤ 2 * log₂(k + 2)` for every `k : ℕ`. -/
theorem clog_add_two_le_two_mul_logb (k : ℕ) :
    (Nat.clog 2 (k + 2) : ℝ) ≤ 2 * Real.logb 2 ((k : ℝ) + 2) := by
  have h1 : 1 ≤ Real.logb 2 ((k : ℝ) + 2) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 ((k : ℝ) + 2) :=
          Real.logb_le_logb_of_le one_lt_two two_pos (by linarith)
  have hc1 : 1 ≤ Nat.clog 2 (k + 2) := Nat.clog_pos (by decide) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (k + 2) - 1) < k + 2 := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k + 2)
  have hreal : ((Nat.clog 2 (k + 2) - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) := by
    have hpow : ((2 : ℝ) ^ (Nat.clog 2 (k + 2) - 1)) ≤ (k : ℝ) + 2 := by exact_mod_cast hlt.le
    calc ((Nat.clog 2 (k + 2) - 1 : ℕ) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 (k + 2) - 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ Real.logb 2 ((k : ℝ) + 2) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
  have hsub : ((Nat.clog 2 (k + 2) - 1 : ℕ) : ℝ) = (Nat.clog 2 (k + 2) : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  linarith

/-! ### 3. General `Computable` list combinators -/

private theorem computable_list_foldl {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  have hget : Computable fun q : α × (ℕ × σ) => (f q.1)[q.2.1]? :=
    Primrec.list_getElem?.to_comp.comp
      (hf.comp (Computable.fst : Computable fun q : α × (ℕ × σ) => q.1))
      (Computable.fst.comp (Computable.snd : Computable fun q : α × (ℕ × σ) => q.2))
  have hsome : Computable₂ fun (q : α × (ℕ × σ)) (b : β) => h q.1 (q.2.2, b) :=
    hh.comp
      (Computable.fst.comp (Computable.fst : Computable fun q : (α × (ℕ × σ)) × β => q.1))
      (Computable.pair
        (Computable.snd.comp (Computable.snd.comp
          (Computable.fst : Computable fun q : (α × (ℕ × σ)) × β => q.1)))
        (Computable.snd : Computable fun q : (α × (ℕ × σ)) × β => q.2))
  have hstep : Computable₂ fun (a : α) (p : ℕ × σ) =>
      Option.casesOn (motive := fun _ => σ) ((f a)[p.1]?) p.2 (fun b => h a (p.2, b)) :=
    Computable.option_casesOn hget
      (Computable.snd.comp (Computable.snd : Computable fun q : α × (ℕ × σ) => q.2))
      hsome
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg hstep
  refine hrec.of_eq fun a => ?_
  have htake : ∀ k ≤ (f a).length,
      Nat.rec (motive := fun _ => σ) (g a)
        (fun i ih =>
          Option.casesOn (motive := fun _ => σ) ((f a)[i]?) ih (fun b => h a (ih, b))) k =
        ((f a).take k).foldl (fun s b => h a (s, b)) (g a) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt : k < (f a).length := by omega
      simp only [ih hlt.le, List.getElem?_eq_getElem hlt, List.take_add_one, List.foldl_append,
        Option.toList_some, List.foldl_cons, List.foldl_nil]
  simpa only [List.take_length] using htake (f a).length le_rfl

private theorem computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).filter (p a) := by
  have hstep : Computable₂ fun (a : α) (sb : List β × β) =>
      cond (p a sb.2) (sb.1 ++ [sb.2]) sb.1 :=
    Computable₂.mk <| Computable.cond
      (hp.comp (Computable.fst : Computable fun q : α × (List β × β) => q.1)
        (Computable.snd.comp (Computable.snd : Computable fun q : α × (List β × β) => q.2)))
      (Primrec.list_concat.to_comp.comp
        (Computable.fst.comp (Computable.snd : Computable fun q : α × (List β × β) => q.2))
        (Computable.snd.comp (Computable.snd : Computable fun q : α × (List β × β) => q.2)))
      (Computable.fst.comp (Computable.snd : Computable fun q : α × (List β × β) => q.2))
  have hfold := computable_list_foldl hf (Computable.const ([] : List β)) hstep
  refine hfold.of_eq fun a => ?_
  have hgen : ∀ (l acc : List β),
      l.foldl (fun s b => cond (p a b) (s ++ [b]) s) acc = acc ++ l.filter (p a) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih =>
      intro acc
      rw [List.foldl_cons, List.filter_cons]
      cases hpb : p a b
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
        exact ih acc
      · simp only [Bool.cond_true, ↓reduceIte]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (acc ++ [b])
  simpa using hgen (f a) []

private theorem computable_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).find? (p a) := by
  have hstep : Computable₂ fun (a : α) (sb : Option β × β) =>
      Option.casesOn (motive := fun _ => Option β) sb.1
        (cond (p a sb.2) (some sb.2) (none : Option β)) some :=
    Computable₂.mk <| Computable.option_casesOn
      (Computable.fst.comp (Computable.snd : Computable fun q : α × (Option β × β) => q.2))
      (Computable.cond
        (hp.comp (Computable.fst : Computable fun q : α × (Option β × β) => q.1)
          (Computable.snd.comp (Computable.snd : Computable fun q : α × (Option β × β) => q.2)))
        (Primrec.option_some.to_comp.comp
          (Computable.snd.comp (Computable.snd : Computable fun q : α × (Option β × β) => q.2)))
        (Computable.const (none : Option β)))
      (Computable₂.mk <| Primrec.option_some.to_comp.comp
        (Computable.snd : Computable fun q : (α × (Option β × β)) × β => q.2))
  have hfold := computable_list_foldl hf (Computable.const (none : Option β)) hstep
  refine hfold.of_eq fun a => ?_
  have hnone : ∀ (l : List β) (x : β),
      l.foldl (fun acc b => Option.casesOn (motive := fun _ => Option β) acc
        (cond (p a b) (some b) none) some) (some x) = some x := by
    intro l x; induction l with | nil => rfl | cons _ _ ih => exact ih
  have hgen : ∀ (l : List β),
      l.foldl (fun acc b => Option.casesOn (motive := fun _ => Option β) acc
        (cond (p a b) (some b) none) some) none = l.find? (p a) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.foldl_cons, List.find?_cons]
      cases p a b
      · exact ih
      · exact hnone l b
  exact hgen (f a)

private theorem primrec_list_set {α : Type*} [Primcodable α] :
    Primrec fun p : (List α × ℕ) × α => p.1.1.set p.1.2 p.2 := by
  have hf : Primrec fun p : (List α × ℕ) × α =>
      cond (decide (p.1.2 < p.1.1.length))
        (p.1.1.take p.1.2 ++ p.2 :: p.1.1.drop (p.1.2 + 1)) p.1.1 := by
    refine Primrec.cond
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))).decide
      (Primrec.list_append.comp
        (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd
          (Primrec.list_drop.comp
            (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.fst.comp Primrec.fst))))
      (Primrec.fst.comp Primrec.fst)
  refine hf.of_eq fun ⟨⟨l, j⟩, v⟩ => ?_
  by_cases hj : j < l.length
  · simp only [hj, decide_true, Bool.cond_true]
    apply List.ext_getElem (by simp; omega)
    intro i hi hi'
    by_cases h1 : i < j
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take,
        List.getElem_set_ne (by omega)]
    · by_cases h2 : i = j
      · subst h2
        rw [List.getElem_append_right (by simp)]
        simp [hj.le]
      · rw [List.getElem_append_right (by simp; omega)]
        have hlen_t : (l.take j).length = j := by simp [hj.le]
        have hge : i - (l.take j).length = (i - j - 1) + 1 := by omega
        have hne : j ≠ i := by omega
        simp only [hge, List.getElem_cons_succ, List.getElem_drop, List.getElem_set_ne hne]
        congr 1; omega
  · simp only [hj, decide_false, Bool.cond_false, List.set_eq_of_length_le (Nat.le_of_not_lt hj)]

private theorem primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (List.replicate : ℕ → α → List α) := by
  have hstep : Primrec₂ fun (p : ℕ × α) (q : ℕ × List α) => p.2 :: q.2 :=
    Primrec₂.mk <| Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)
  have hr := Primrec.nat_rec' (Primrec.fst : Primrec fun p : ℕ × α => p.1)
    (Primrec.const ([] : List α)) hstep
  refine Primrec₂.mk <| hr.of_eq fun ⟨n, a⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem primrec_enumList : Primrec BitString.enumList := by
  have hstep : Primrec₂ fun (_ : ℕ) (ih : List (List Bool)) =>
      ih.flatMap fun w => [false :: w, true :: w] :=
    Primrec₂.mk <| Primrec.list_flatMap Primrec.snd <| Primrec₂.mk <|
      Primrec.list_cons.comp
        (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
        (Primrec.list_cons.comp
          (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
          (Primrec.const ([] : List (List Bool))))
  have hr : Primrec (Nat.rec (motive := fun _ => List (List Bool)) ([[]] : List (List Bool))
      (fun _ ih => ih.flatMap fun w => [false :: w, true :: w])) :=
    Primrec.nat_rec₁ ([[]] : List (List Bool)) hstep
  refine hr.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [BitString.enumList_succ, ← ih]

/-! ### 4. Prefix-monotone dovetailing enumeration of `{y : |y| = n ∧ K(y) ≤ m}` -/

/-- Append elements from `cand` that do not already occur in `acc`, preserving order. -/
@[expose] def appendNew (acc cand : List (List Bool)) : List (List Bool) :=
  cand.foldl (fun a y => if y ∈ a then a else a ++ [y]) acc

private theorem appendNew_prefix (acc cand : List (List Bool)) :
    acc <+: appendNew acc cand := by
  unfold appendNew
  induction cand generalizing acc with
  | nil => exact List.prefix_rfl
  | cons y cand ih =>
    rw [List.foldl_cons]
    split_ifs
    · exact ih acc
    · exact (List.prefix_append acc [y]).trans (ih (acc ++ [y]))

private theorem appendNew_nodup {acc : List (List Bool)} (hnd : acc.Nodup)
    (cand : List (List Bool)) : (appendNew acc cand).Nodup := by
  unfold appendNew
  induction cand generalizing acc with
  | nil => exact hnd
  | cons y cand ih =>
    rw [List.foldl_cons]
    split_ifs with hy
    · exact ih hnd
    · refine ih (List.nodup_append.mpr ⟨hnd, List.nodup_singleton y, fun a ha b hb heq => ?_⟩)
      simp only [List.mem_singleton] at hb
      subst hb; subst heq; exact hy ha

private theorem mem_appendNew_iff (acc cand : List (List Bool)) (y : List Bool) :
    y ∈ appendNew acc cand ↔ y ∈ acc ∨ y ∈ cand := by
  unfold appendNew
  induction cand generalizing acc with
  | nil => simp
  | cons z cand ih =>
    rw [List.foldl_cons, ih]
    split_ifs with hz
    · constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl hz
          · exact Or.inr h'
    · simp only [List.mem_append, List.mem_cons]
      tauto

/-- Candidate strings of length `n` produced within `t` steps by programs of length `≤ m`. -/
@[expose] def enumKStep (cU : Nat.Partrec.Code) (n m t : ℕ) : List (List Bool) :=
  (List.range (m + 1)).flatMap fun ℓ =>
    (BitString.enumList ℓ).flatMap fun p =>
      match Nat.Partrec.Code.evaln t cU (encode p) with
      | none => []
      | some k =>
        let y := (decode (α := List Bool) k).getD []
        if y.length = n then [y] else []

/-- Prefix-monotone, duplicate-free dovetailing enumeration of `{y : |y| = n ∧ K(y) ≤ m}`. -/
@[expose] def enumK (cU : Nat.Partrec.Code) (n m : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | t + 1 => appendNew (enumK cU n m t) (enumKStep cU n m t)

/-- `enumK` grows by appending new elements as the dovetailing step `t` increases. -/
theorem enumK_prefix_mono (cU : Nat.Partrec.Code) (n m : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    enumK cU n m t₁ <+: enumK cU n m t₂ := by
  induction ht with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (appendNew_prefix _ _)

/-- `enumK cU n m t` is always duplicate-free. -/
theorem enumK_nodup (cU : Nat.Partrec.Code) (n m t : ℕ) : (enumK cU n m t).Nodup := by
  induction t with
  | zero => exact List.nodup_nil
  | succ t ih => exact appendNew_nodup ih _

/-- Every string enumerated by `enumK cU n m t` has length `n` and complexity `K y ≤ m`. -/
theorem enumK_sound {cU : Nat.Partrec.Code}
    (hcU : ∀ p k, universalPrefix.Produces p k ↔ k ∈ cU.eval (encode p))
    (n m t : ℕ) :
    ∀ y ∈ enumK cU n m t, y.length = n ∧ K y ≤ m := by
  induction t with
  | zero => intro y hy; simp [enumK] at hy
  | succ t ih =>
    intro y hy
    rw [enumK, mem_appendNew_iff] at hy
    rcases hy with hy | hy
    · exact ih y hy
    · unfold enumKStep at hy
      simp only [List.mem_flatMap, List.mem_range] at hy
      obtain ⟨ℓ, hℓ, p, hp, hy'⟩ := hy
      cases hev : Nat.Partrec.Code.evaln t cU (encode p) with
      | none => rw [hev] at hy'; simp at hy'
      | some k =>
        rw [hev] at hy'
        dsimp only at hy'
        split_ifs at hy' with hlen
        · simp only [List.mem_singleton] at hy'
          subst hy'
          refine ⟨hlen, ?_⟩
          have hk_eval : k ∈ cU.eval (encode p) := Nat.Partrec.Code.evaln_sound hev
          have hup : universalPrefix.Produces p k := (hcU p k).mpr hk_eval
          have hupb : universalPrefixBits.Produces p ((decode (α := List Bool) k).getD []) :=
            map_produces_iff.mpr ⟨k, hup, rfl⟩
          have hpl : p.length = ℓ := BitString.length_of_mem_enumList hp
          have hK := K_le_length_of_produces hupb
          omega
        · simp at hy'

/-- At most `2 ^ m` strings ever appear in `enumK cU n m t`. -/
theorem enumK_length_le {cU : Nat.Partrec.Code}
    (hcU : ∀ p k, universalPrefix.Produces p k ↔ k ∈ cU.eval (encode p))
    (n m t : ℕ) :
    (enumK cU n m t).length ≤ 2 ^ m := by
  classical
  let S : Finset (BitString n) := Finset.univ.filter fun y : BitString n => K (List.ofFn y) ≤ m
  have hle : (enumK cU n m t).toFinset.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun y => fun i : Fin n => y.getD i.1 false) ?_ ?_
    · intro y hy
      obtain ⟨hyl, hyK⟩ := enumK_sound hcU n m t y (List.mem_toFinset.mp hy)
      have hof : List.ofFn (fun i : Fin n => y.getD i.1 false) = y := by
        apply List.ext_getElem (by simp [hyl])
        intro i hi hi'
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hof]⟩)
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (enumK_sound hcU n m t y₁ (List.mem_toFinset.mp hy₁)).1
      have h2 := (enumK_sound hcU n m t y₂ (List.mem_toFinset.mp hy₂)).1
      apply List.ext_getElem (by omega)
      intro i hi₁ hi₂
      have hval := congrFun heq ⟨i, by omega⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂] using hval
  rw [List.toFinset_card_of_nodup (enumK_nodup cU n m t)] at hle
  exact hle.trans (card_filter_K_le n m)

/-- Every length-`n` string `x` with `K x ≤ m` eventually appears in `enumK cU n m t`. -/
theorem enumK_complete {cU : Nat.Partrec.Code}
    (hcU : ∀ p k, universalPrefix.Produces p k ↔ k ∈ cU.eval (encode p))
    {n m : ℕ} {x : List Bool} (hxl : x.length = n) (hxK : K x ≤ m) :
    ∃ t : ℕ, x ∈ enumK cU n m t := by
  obtain ⟨p, hp_prod, hp_len⟩ := exists_program_length_eq_K x
  obtain ⟨k, hup, hdec⟩ := map_produces_iff.mp hp_prod
  have hk_eval : k ∈ cU.eval (encode p) := (hcU p k).mp hup
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hk_eval
  refine ⟨t + 1, ?_⟩
  rw [enumK, mem_appendNew_iff]
  right
  unfold enumKStep
  rw [List.mem_flatMap]
  refine ⟨p.length, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨p, BitString.mem_enumList.mpr rfl, ?_⟩
  have hev : Nat.Partrec.Code.evaln t cU (encode p) = some k := Option.mem_def.mp ht
  rw [hev]
  dsimp only
  rw [hdec, hxl]
  simp

private theorem primrec_appendNew : Primrec₂ appendNew := by
  refine Primrec₂.mk ?_
  unfold appendNew
  have hmem : PrimrecRel (fun (a : List (List Bool)) (y : List Bool) => y ∈ a) := by
    have hany : Primrec fun p : List (List Bool) × List Bool =>
        p.1.any fun z => decide (z = p.2) :=
      Primrec.list_any (f := fun p : List (List Bool) × List Bool => p.1) Primrec.fst
        (Primrec₂.mk <|
          (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide)
    refine (hany.of_eq fun ⟨a, y⟩ => ?_).primrecPred
    by_cases h : y ∈ a
    · simp only [h, decide_true, List.any_eq_true, decide_eq_true_eq]
      exact ⟨y, h, rfl⟩
    · simp only [h, decide_false]
      rw [Bool.eq_false_iff]
      intro hany_t
      obtain ⟨z, hz, heq⟩ := List.any_eq_true.mp hany_t
      rw [decide_eq_true_eq] at heq
      subst heq; exact h hz
  have hstep : Primrec₂ fun (_ : List (List Bool) × List (List Bool))
      (ay : List (List Bool) × List Bool) =>
      if ay.2 ∈ ay.1 then ay.1 else ay.1 ++ [ay.2] := by
    refine Primrec₂.mk ?_
    let Q := (List (List Bool) × List (List Bool)) × (List (List Bool) × List Bool)
    have h1 : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
    have h2 : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
    have hcond := Primrec.cond (hmem.comp h1 h2).decide h1 (Primrec.list_concat.comp h1 h2)
    exact hcond.of_eq fun ⟨_, ⟨a, y⟩⟩ => by by_cases h : y ∈ a <;> simp [h]
  exact Primrec.list_foldl Primrec.snd Primrec.fst hstep

private theorem primrec_enumKStep (cU : Nat.Partrec.Code) :
    Primrec fun p : (ℕ × ℕ) × ℕ => enumKStep cU p.1.1 p.1.2 p.2 := by
  unfold enumKStep
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))) ?_
  refine Primrec₂.mk <| Primrec.list_flatMap (primrec_enumList.comp Primrec.snd) ?_
  refine Primrec₂.mk ?_
  have hev : Primrec fun q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool =>
      Nat.Partrec.Code.evaln q.1.1.2 cU (encode q.2) :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const cU)).pair
        (Primrec.encode.comp Primrec.snd))
  have hsome : Primrec₂ fun (q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool) (k : ℕ) =>
      let y := (decode (α := List Bool) k).getD []
      if y.length = q.1.1.1.1 then [y] else [] := by
    refine Primrec₂.mk ?_
    have hy : Primrec fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
        (decode (α := List Bool) r.2).getD [] :=
      Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const ([] : List Bool))
    have hcond := Primrec.cond
      (Primrec.eq.comp (Primrec.list_length.comp hy)
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
          (Primrec.fst.comp Primrec.fst))))).decide
      (Primrec.list_cons.comp hy (Primrec.const ([] : List (List Bool))))
      (Primrec.const ([] : List (List Bool)))
    exact hcond.of_eq fun r => by
      dsimp only
      by_cases h : ((decode (α := List Bool) r.2).getD []).length = r.1.1.1.1.1 <;> simp [h]
  exact (Primrec.option_casesOn hev (Primrec.const ([] : List (List Bool))) hsome).of_eq fun q => by
    cases Nat.Partrec.Code.evaln q.1.1.2 cU (encode q.2) <;> rfl

private theorem primrec_enumK (cU : Nat.Partrec.Code) :
    Primrec fun p : (ℕ × ℕ) × ℕ => enumK cU p.1.1 p.1.2 p.2 := by
  have hstep : Primrec₂ fun (p : (ℕ × ℕ) × ℕ) (q : ℕ × List (List Bool)) =>
      appendNew q.2 (enumKStep cU p.1.1 p.1.2 q.1) :=
    Primrec₂.mk <| primrec_appendNew.comp (Primrec.snd.comp Primrec.snd)
      ((primrec_enumKStep cU).comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
  have hr := Primrec.nat_rec' (Primrec.snd : Primrec fun p : (ℕ × ℕ) × ℕ => p.2)
    (Primrec.const ([] : List (List Bool))) hstep
  refine hr.of_eq fun ⟨⟨n, m⟩, t⟩ => ?_
  induction t with
  | zero => rfl
  | succ t ih => simp only [enumK, ← ih]

/-! ### 5. Single fixed prefix-free `Partrec` decoder -/

/-- Exact condenser output length computed from `allScalesCondBits` on all-zero inputs. -/
@[expose] def bzCondOutLen (n m eLog : ℕ) : ℕ :=
  (allScalesCondBits n m (eLog + 3) (List.replicate n false)
    (List.replicate (allScalesSeedLen n m (eLog + 3)) false)).length

/-- `bzCondOutLen n m eLog` equals `allScalesOutLen n m (eLog + 3)`. -/
theorem bzCondOutLen_eq (n m eLog : ℕ) :
    bzCondOutLen n m eLog = allScalesOutLen n m (eLog + 3) := by
  unfold bzCondOutLen
  have h1 : List.replicate n false = List.ofFn (fun _ : Fin n => false) := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  have h2 : List.replicate (allScalesSeedLen n m (eLog + 3)) false =
      List.ofFn (fun _ : Fin (allScalesSeedLen n m (eLog + 3)) => false) := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [h1, h2, allScalesCondBits_ofFn, List.length_ofFn]

/-- Parse the fixed-length payload `(s, v, α, fp)` once `(n, m, eLog)` have been decoded. -/
@[expose] def bzParsePayload (n m eLog : ℕ) (rem : List Bool) :
    Option (List Bool ⊕ ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool))) :=
  if eLog = 0 then none
  else
    let d_c := allScalesSeedLen n m (eLog + 3)
    let L_c := bzCondOutLen n m eLog
    let w_fp := fpWidth (bzFPNeed n m eLog)
    if rem.length = d_c + L_c + w_fp + w_fp then
      let s := rem.take d_c
      let rem1 := rem.drop d_c
      let v := rem1.take L_c
      let rem2 := rem1.drop L_c
      let α := rem2.take w_fp
      let fp := rem2.drop w_fp
      some (Sum.inr ((n, m, eLog), (s, v, α, fp)))
    else none

/-- Prefix-free payload parser for the universal compressor's decoder. -/
@[expose] def bzParse (p : List Bool) :
    Option (List Bool ⊕ ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool))) :=
  match p with
  | [] => none
  | false :: rest =>
    match decodeSelfDelimiting? rest with
    | some (x, []) => some (Sum.inl x)
    | _ => none
  | true :: rest =>
    match decodeSelfDelimiting? rest with
    | none => none
    | some (bn, r1) =>
      match decodeSelfDelimiting? r1 with
      | none => none
      | some (bm, r2) =>
        match decodeSelfDelimiting? r2 with
        | none => none
        | some (be, rem) =>
          bzParsePayload (bn.foldr Nat.bit 0) (bm.foldr Nat.bit 0) (be.foldr Nat.bit 0) rem

private theorem isPrefixFree_bzParse :
    InformationTheory.IsPrefixFree {p : List Bool | (bzParse p).isSome} := by
  intro p₁ hp₁ p₂ hp₂ hpref
  obtain ⟨suff, rfl⟩ := hpref
  cases p₁ with
  | nil => simp [bzParse] at hp₁
  | cons b₁ rest₁ =>
    cases b₁
    · simp only [Set.mem_ofPred_eq, bzParse, List.cons_append] at hp₁ hp₂
      cases hd₁ : decodeSelfDelimiting? rest₁ with
      | none => rw [hd₁] at hp₁; simp at hp₁
      | some pair₁ =>
        obtain ⟨x₁, tail₁⟩ := pair₁
        rw [hd₁] at hp₁
        cases tail₁ with
        | cons _ _ => simp at hp₁
        | nil =>
          have h1 : selfDelimitingCode x₁ = rest₁ := by
            simpa using (decodeSelfDelimiting?_eq_some_iff.mp hd₁)
          cases hd₂ : decodeSelfDelimiting? (rest₁ ++ suff) with
          | none => rw [hd₂] at hp₂; simp at hp₂
          | some pair₂ =>
            obtain ⟨x₂, tail₂⟩ := pair₂
            rw [hd₂] at hp₂
            cases tail₂ with
            | cons _ _ => simp at hp₂
            | nil =>
              have h2 : selfDelimitingCode x₂ = rest₁ ++ suff := by
                simpa using (decodeSelfDelimiting?_eq_some_iff.mp hd₂)
              have heq : selfDelimitingCode x₁ ++ suff = selfDelimitingCode x₂ ++ [] := by
                rw [h1, h2, List.append_nil]
              have ⟨_, hsuff⟩ := selfDelimitingCode_append_inj heq
              subst hsuff; simp
    · simp only [Set.mem_ofPred_eq, bzParse, List.cons_append] at hp₁ hp₂
      cases hn₁ : decodeSelfDelimiting? rest₁ with
      | none => rw [hn₁] at hp₁; simp at hp₁
      | some pn₁ =>
        obtain ⟨bn₁, r1₁⟩ := pn₁
        rw [hn₁] at hp₁; dsimp only at hp₁
        have h1eq := decodeSelfDelimiting?_eq_some_iff.mp hn₁
        cases hn₂ : decodeSelfDelimiting? (rest₁ ++ suff) with
        | none => rw [hn₂] at hp₂; simp at hp₂
        | some pn₂ =>
          obtain ⟨bn₂, r1₂⟩ := pn₂
          rw [hn₂] at hp₂; dsimp only at hp₂
          have h2eq := decodeSelfDelimiting?_eq_some_iff.mp hn₂
          have ⟨hbn, hr1⟩ := selfDelimitingCode_append_inj
            (by rw [← List.append_assoc, h1eq, h2eq] :
              selfDelimitingCode bn₁ ++ (r1₁ ++ suff) = selfDelimitingCode bn₂ ++ r1₂)
          subst hbn
          cases hm₁ : decodeSelfDelimiting? r1₁ with
          | none => rw [hm₁] at hp₁; simp at hp₁
          | some pm₁ =>
            obtain ⟨bm₁, r2₁⟩ := pm₁
            rw [hm₁] at hp₁; dsimp only at hp₁
            have h3eq := decodeSelfDelimiting?_eq_some_iff.mp hm₁
            cases hm₂ : decodeSelfDelimiting? r1₂ with
            | none => rw [hm₂] at hp₂; simp at hp₂
            | some pm₂ =>
              obtain ⟨bm₂, r2₂⟩ := pm₂
              rw [hm₂] at hp₂; dsimp only at hp₂
              have h4eq := decodeSelfDelimiting?_eq_some_iff.mp hm₂
              have ⟨hbm, hr2⟩ := selfDelimitingCode_append_inj
                (by rw [← List.append_assoc, h3eq, hr1, h4eq] :
                  selfDelimitingCode bm₁ ++ (r2₁ ++ suff) = selfDelimitingCode bm₂ ++ r2₂)
              subst hbm
              cases he₁ : decodeSelfDelimiting? r2₁ with
              | none => rw [he₁] at hp₁; simp at hp₁
              | some pe₁ =>
                obtain ⟨be₁, rem₁⟩ := pe₁
                rw [he₁] at hp₁; dsimp only at hp₁
                have h5eq := decodeSelfDelimiting?_eq_some_iff.mp he₁
                cases he₂ : decodeSelfDelimiting? r2₂ with
                | none => rw [he₂] at hp₂; simp at hp₂
                | some pe₂ =>
                  obtain ⟨be₂, rem₂⟩ := pe₂
                  rw [he₂] at hp₂
                  have h6eq := decodeSelfDelimiting?_eq_some_iff.mp he₂
                  have ⟨hbe, hrem⟩ := selfDelimitingCode_append_inj
                    (by rw [← List.append_assoc, h5eq, hr2, h6eq] :
                      selfDelimitingCode be₁ ++ (rem₁ ++ suff) = selfDelimitingCode be₂ ++ rem₂)
                  subst hbe
                  unfold bzParsePayload at hp₁ hp₂
                  dsimp only at hp₁ hp₂
                  split_ifs at hp₁ with h0 hlen₁
                  · simp at hp₁
                  · simp only [h0, ↓reduceIte] at hp₂
                    split_ifs at hp₂ with hlen₂
                    · have hslen : rem₁.length + suff.length = rem₂.length := by
                        rw [← List.length_append, hrem]
                      have hs0 : suff = [] := List.eq_nil_of_length_eq_zero (by omega)
                      subst hs0; simp
                    · simp at hp₂
                  · simp at hp₁

/-- `bzParse` recovers `Sum.inl x` on fallback codewords `false :: selfDelimitingCode x`. -/
theorem bzParse_false (x : List Bool) :
    bzParse (false :: selfDelimitingCode x) = some (Sum.inl x) := by
  simp [bzParse, decodeSelfDelimiting?_selfDelimitingCode]

/-- `bzParse` recovers all fields on structured compression codewords. -/
theorem bzParse_true {n m eLog : ℕ} (heLog : 1 ≤ eLog)
    {s v α fp : List Bool}
    (hs : s.length = allScalesSeedLen n m (eLog + 3))
    (hv : v.length = allScalesOutLen n m (eLog + 3))
    (hα : α.length = fpWidth (bzFPNeed n m eLog))
    (hfp : fp.length = fpWidth (bzFPNeed n m eLog)) :
    bzParse (true :: (selfDelimitingCode n.bits ++ selfDelimitingCode m.bits ++
        selfDelimitingCode eLog.bits ++ s ++ v ++ α ++ fp)) =
      some (Sum.inr ((n, m, eLog), (s, v, α, fp))) := by
  unfold bzParse bzParsePayload
  simp only [List.append_assoc, decodeSelfDelimiting?_selfDelimitingCode_append,
    Nat.foldr_bit_bits, show eLog ≠ 0 by omega, ↓reduceIte, bzCondOutLen_eq]
  have hlen : (s ++ (v ++ (α ++ fp))).length =
      allScalesSeedLen n m (eLog + 3) + allScalesOutLen n m (eLog + 3) +
        fpWidth (bzFPNeed n m eLog) + fpWidth (bzFPNeed n m eLog) := by
    simp [hs, hv, hα, hfp]; omega
  rw [hlen]
  simp only [↓reduceIte, List.take_left' hs, List.drop_left' hs,
    List.take_left' hv, List.drop_left' hv, List.take_left' hα, List.drop_left' hα]

/-- Single time-step evaluation of the universal compressor's decoder. -/
@[expose] def bauwensZimandStep (cU : Nat.Partrec.Code) (p : List Bool) (t : ℕ) :
    Option (List Bool) :=
  match bzParse p with
  | none => none
  | some (Sum.inl x) => some x
  | some (Sum.inr ((n, m, eLog), (s, v, α, fp))) =>
    peelRun (allScalesCondBits n m (eLog + 3))
      (polyFPBits (fpLimb (bzFPNeed n m eLog)))
      (BitString.enumList (allScalesSeedLen n m (eLog + 3)))
      m (2 ^ (allScalesLoss n m (eLog + 3) + eLog + 5)) eLog
      (allScalesSeedLen n m (eLog + 3)) s v α fp (enumK cU n m t)

/-- `bauwensZimandStep` returns `some x` on fallback codewords `false :: selfDelimitingCode x`. -/
theorem bauwensZimandStep_false (cU : Nat.Partrec.Code) (x : List Bool) (t : ℕ) :
    bauwensZimandStep cU (false :: selfDelimitingCode x) t = some x := by
  simp [bauwensZimandStep, bzParse_false]

/-- `bauwensZimandStep` runs `peelRun` on well-formed structured codewords. -/
theorem bauwensZimandStep_true (cU : Nat.Partrec.Code) {n m eLog : ℕ} (heLog : 1 ≤ eLog)
    {s v α fp : List Bool}
    (hs : s.length = allScalesSeedLen n m (eLog + 3))
    (hv : v.length = allScalesOutLen n m (eLog + 3))
    (hα : α.length = fpWidth (bzFPNeed n m eLog))
    (hfp : fp.length = fpWidth (bzFPNeed n m eLog)) (t : ℕ) :
    bauwensZimandStep cU
        (true :: (selfDelimitingCode n.bits ++ selfDelimitingCode m.bits ++
          selfDelimitingCode eLog.bits ++ s ++ v ++ α ++ fp)) t =
      peelRun (allScalesCondBits n m (eLog + 3)) (polyFPBits (fpLimb (bzFPNeed n m eLog)))
        (BitString.enumList (allScalesSeedLen n m (eLog + 3))) m
        (2 ^ (allScalesLoss n m (eLog + 3) + eLog + 5)) eLog
        (allScalesSeedLen n m (eLog + 3)) s v α fp (enumK cU n m t) := by
  unfold bauwensZimandStep
  rw [bzParse_true heLog hs hv hα hfp]

/-- Fixed prefix-free partial recursive decoder for universal compression. -/
@[expose] def bauwensZimandDecode (cU : Nat.Partrec.Code) (p : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (bauwensZimandStep cU p)

private theorem bauwensZimandStep_mono (cU : Nat.Partrec.Code) (p : List Bool) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {x : List Bool} (hx : x ∈ bauwensZimandStep cU p t₁) :
    x ∈ bauwensZimandStep cU p t₂ := by
  unfold bauwensZimandStep at hx ⊢
  cases hp : bzParse p with
  | none => rw [hp] at hx; simp at hx
  | some res =>
    rw [hp] at hx
    cases res with
    | inl y => exact hx
    | inr payload =>
      obtain ⟨⟨n, m, eLog⟩, ⟨s, v, α, fp⟩⟩ := payload
      exact peelRun_prefix_mono _ _ _ _ _ _ _ _ _ _ _
        (enumK_prefix_mono cU n m ht) hx

/-- Membership in `bauwensZimandDecode cU p` is equivalent to returning at some finite stage `t`. -/
theorem mem_bauwensZimandDecode_iff (cU : Nat.Partrec.Code) (p x : List Bool) :
    x ∈ bauwensZimandDecode cU p ↔ ∃ t, x ∈ bauwensZimandStep cU p t :=
  Nat.rfindOpt_mono fun ht hx => bauwensZimandStep_mono cU p ht hx

private theorem isPrefixFree_bauwensZimandDecode (cU : Nat.Partrec.Code) :
    InformationTheory.IsPrefixFree {p : List Bool | (bauwensZimandDecode cU p).Dom} := by
  intro p₁ hp₁ p₂ hp₂ hpref
  have hsub (p : List Bool) (hp : (bauwensZimandDecode cU p).Dom) : (bzParse p).isSome := by
    obtain ⟨t, x, hx⟩ := Nat.rfindOpt_dom.mp hp
    unfold bauwensZimandStep at hx
    cases h : bzParse p with
    | none => rw [h] at hx; simp at hx
    | some _ => simp
  exact isPrefixFree_bzParse p₁ (hsub p₁ hp₁) p₂ (hsub p₂ hp₂) hpref

/-! ### 6. Computability of `bzParse` and `bauwensZimandDecode` -/

section Computability

attribute [local irreducible] allScalesSeedLen allScalesLoss allScalesCondBits
  fpLimb fpWidth polyFPBits Computable

private theorem computable_allScalesSeedLen :
    Computable fun p : (ℕ × ℕ) × ℕ => allScalesSeedLen p.1.1 p.1.2 p.2 :=
  computableInPolyTime_allScalesSeedLen.isComputable.computable
    (computable_encPair (computable_encPair computable_encUnary computable_encUnary)
      computable_encUnary)
    Primrec.list_length.to_comp (fun n => by simp [encUnary_apply])

private theorem computable_allScalesLoss :
    Computable fun p : (ℕ × ℕ) × ℕ => allScalesLoss p.1.1 p.1.2 p.2 :=
  computableInPolyTime_allScalesLoss.isComputable.computable
    (computable_encPair (computable_encPair computable_encUnary computable_encUnary)
      computable_encUnary)
    Primrec.list_length.to_comp (fun n => by simp [encUnary_apply])

private theorem computable_allScalesCondBits :
    Computable fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
      allScalesCondBits p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 :=
  computableInPolyTime_allScalesCondBits.isComputable.computable
    (computable_encPair
      (computable_encPair (computable_encPair computable_encUnary computable_encUnary)
        computable_encUnary)
      (computable_encPair Computable.id Computable.id))
    Computable.id (fun _ => rfl)

private theorem computable_fpLimb : Computable fpLimb :=
  computableInPolyTime_fpLimb.isComputable.computable
    computable_encUnary Primrec.list_length.to_comp (fun n => by simp [encUnary_apply])

private theorem computable_fpWidth : Computable fpWidth :=
  computableInPolyTime_fpWidth.isComputable.computable
    computable_encUnary Primrec.list_length.to_comp (fun n => by simp [encUnary_apply])

private theorem computable_polyFPBits :
    Computable fun p : ℕ × (List Bool × List Bool) => polyFPBits p.1 p.2.1 p.2.2 :=
  computableInPolyTime_polyFPBits.isComputable.computable
    (computable_encPair computable_encUnary (computable_encPair Computable.id Computable.id))
    Computable.id (fun _ => rfl)

private theorem computable_clog2 : Computable (Nat.clog 2) :=
  (unary_clog_const 2).isComputable.computable
    computable_encUnary Primrec.list_length.to_comp (fun n => by simp [encUnary_apply])

private theorem computable_bzFPNeed :
    Computable fun p : (ℕ × ℕ) × ℕ => bzFPNeed p.1.1 p.1.2 p.2 := by
  unfold bzFPNeed
  have hn : Computable fun p : (ℕ × ℕ) × ℕ => p.1.1 := Computable.fst.comp Computable.fst
  have hm : Computable fun p : (ℕ × ℕ) × ℕ => p.1.2 := Computable.snd.comp Computable.fst
  have he : Computable fun p : (ℕ × ℕ) × ℕ => p.2 := Computable.snd
  have hloss : Computable fun p : (ℕ × ℕ) × ℕ => allScalesLoss p.1.1 p.1.2 (p.2 + 3) :=
    computable_allScalesLoss.comp
      ((hn.pair hm).pair (Primrec.nat_add.to_comp.comp he (Computable.const 3)))
  have hcm : Computable fun p : (ℕ × ℕ) × ℕ => Nat.clog 2 (p.1.2 + 2) :=
    computable_clog2.comp (Primrec.nat_add.to_comp.comp hm (Computable.const 2))
  have hcn : Computable fun p : (ℕ × ℕ) × ℕ => Nat.clog 2 (p.1.1 + 2) :=
    computable_clog2.comp (Primrec.nat_add.to_comp.comp hn (Computable.const 2))
  have h2e : Computable fun p : (ℕ × ℕ) × ℕ => 2 * p.2 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) he
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp hloss hcm) hcn) h2e)
    (Computable.const 10)

private theorem computable_bzCondOutLen :
    Computable fun p : (ℕ × ℕ) × ℕ => bzCondOutLen p.1.1 p.1.2 p.2 := by
  unfold bzCondOutLen
  have hn : Computable fun p : (ℕ × ℕ) × ℕ => p.1.1 := Computable.fst.comp Computable.fst
  have hm : Computable fun p : (ℕ × ℕ) × ℕ => p.1.2 := Computable.snd.comp Computable.fst
  have he : Computable fun p : (ℕ × ℕ) × ℕ => p.2 := Computable.snd
  have he3 : Computable fun p : (ℕ × ℕ) × ℕ => p.2 + 3 :=
    Primrec.nat_add.to_comp.comp he (Computable.const 3)
  have hd : Computable fun p : (ℕ × ℕ) × ℕ => allScalesSeedLen p.1.1 p.1.2 (p.2 + 3) :=
    computable_allScalesSeedLen.comp ((hn.pair hm).pair he3)
  have hrx : Computable fun p : (ℕ × ℕ) × ℕ => List.replicate p.1.1 false :=
    primrec_list_replicate.to_comp.comp hn (Computable.const false)
  have hrs : Computable fun p : (ℕ × ℕ) × ℕ =>
      List.replicate (allScalesSeedLen p.1.1 p.1.2 (p.2 + 3)) false :=
    primrec_list_replicate.to_comp.comp hd (Computable.const false)
  exact Primrec.list_length.to_comp.comp
    (computable_allScalesCondBits.comp (((hn.pair hm).pair he3).pair (hrx.pair hrs)))

attribute [local irreducible] bzFPNeed bzCondOutLen

private theorem computable_bzParsePayload :
    Computable fun q : ((ℕ × ℕ) × ℕ) × List Bool =>
      bzParsePayload q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  let Res := List Bool ⊕ ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool))
  let Q := ((ℕ × ℕ) × ℕ) × List Bool
  have hnme : Computable (fun q : Q => q.1) := Computable.fst
  have hn : Computable (fun q : Q => q.1.1.1) := Computable.fst.comp (Computable.fst.comp hnme)
  have hm : Computable (fun q : Q => q.1.1.2) := Computable.snd.comp (Computable.fst.comp hnme)
  have he : Computable (fun q : Q => q.1.2) := Computable.snd.comp hnme
  have hrem : Computable (fun q : Q => q.2) := Computable.snd
  have he3 : Computable (fun q : Q => q.1.2 + 3) :=
    Primrec.nat_add.to_comp.comp he (Computable.const 3)
  have hdc := computable_allScalesSeedLen.comp ((hn.pair hm).pair he3)
  have hLc := computable_bzCondOutLen.comp hnme
  have hwfp := computable_fpWidth.comp (computable_bzFPNeed.comp hnme)
  have htot := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hdc hLc) hwfp) hwfp
  have hs := Primrec.list_take.to_comp.comp hdc hrem
  have hrem1 := Primrec.list_drop.to_comp.comp hdc hrem
  have hv := Primrec.list_take.to_comp.comp hLc hrem1
  have hrem2 := Primrec.list_drop.to_comp.comp hLc hrem1
  have hα := Primrec.list_take.to_comp.comp hwfp hrem2
  have hfp := Primrec.list_drop.to_comp.comp hwfp hrem2
  have hsome : Computable (fun q : Q =>
      some (Sum.inr ((q.1.1.1, q.1.1.2, q.1.2),
        (q.2.take (allScalesSeedLen q.1.1.1 q.1.1.2 (q.1.2 + 3)),
          (q.2.drop (allScalesSeedLen q.1.1.1 q.1.1.2 (q.1.2 + 3))).take
            (bzCondOutLen q.1.1.1 q.1.1.2 q.1.2),
          ((q.2.drop (allScalesSeedLen q.1.1.1 q.1.1.2 (q.1.2 + 3))).drop
            (bzCondOutLen q.1.1.1 q.1.1.2 q.1.2)).take
            (fpWidth (bzFPNeed q.1.1.1 q.1.1.2 q.1.2)),
          ((q.2.drop (allScalesSeedLen q.1.1.1 q.1.1.2 (q.1.2 + 3))).drop
            (bzCondOutLen q.1.1.1 q.1.1.2 q.1.2)).drop
            (fpWidth (bzFPNeed q.1.1.1 q.1.1.2 q.1.2)))) : Res)) :=
    Primrec.option_some.to_comp.comp
      (Primrec.sumInr.to_comp.comp
        ((hn.pair (hm.pair he)).pair (hs.pair (hv.pair (hα.pair hfp)))))
  have hinner := Computable.cond
    (Primrec.eq.decide.to_comp.comp (Primrec.list_length.to_comp.comp hrem) htot)
    hsome (Computable.const (none : Option Res))
  have hfull := Computable.cond
    (Primrec.eq.decide.to_comp.comp he (Computable.const 0))
    (Computable.const (none : Option Res)) hinner
  refine hfull.of_eq fun ⟨⟨⟨n, m⟩, eLog⟩, rem⟩ => ?_
  unfold bzParsePayload
  by_cases h0 : eLog = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.cond_false, ↓reduceIte]
    by_cases hlen : rem.length = allScalesSeedLen n m (eLog + 3) + bzCondOutLen n m eLog +
        fpWidth (bzFPNeed n m eLog) + fpWidth (bzFPNeed n m eLog)
    · simp [hlen]
    · simp [hlen]

attribute [local irreducible] bzParsePayload

private theorem computable_bzParse : Computable bzParse := by
  let Res := List Bool ⊕ ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool))
  have hnil : Computable (fun p : List Bool => decide (p = [])) :=
    (Primrec.eq.comp Primrec.id (Primrec.const ([] : List Bool))).decide.to_comp
  have hhead : Computable (fun p : List Bool => p.head?.getD false) :=
    (Primrec.option_getD.comp Primrec.list_head? (Primrec.const false)).to_comp
  have htail : Computable (fun p : List Bool => p.tail) := Primrec.list_tail.to_comp
  have hfalseStep : Computable₂ fun (_ : List Bool) (pair : List Bool × List Bool) =>
      cond (decide (pair.2 = [])) (some (Sum.inl pair.1 : Res)) none :=
    Computable.cond
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.const ([] : List Bool))).decide.to_comp)
      (Primrec.option_some.to_comp.comp
        (Primrec.sumInl.to_comp.comp
          (Computable.fst.comp
            (Computable.snd : Computable fun q : List Bool × (List Bool × List Bool) => q.2))))
      (Computable.const (none : Option Res))
  have hfalseBranch := Computable.option_casesOn primrec_decodeSelfDelimiting?.to_comp
    (Computable.const (none : Option Res)) hfalseStep
  let T := (((List Bool × (List Bool × List Bool)) × (List Bool × List Bool)) ×
    (List Bool × List Bool))
  have hn : Computable (fun q : T => q.1.1.2.1.foldr Nat.bit 0) :=
    Primrec.list_foldr_nat_bit.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  have hm : Computable (fun q : T => q.1.2.1.foldr Nat.bit 0) :=
    Primrec.list_foldr_nat_bit.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have he : Computable (fun q : T => q.2.1.foldr Nat.bit 0) :=
    Primrec.list_foldr_nat_bit.to_comp.comp (Computable.fst.comp Computable.snd)
  have hrem : Computable (fun q : T => q.2.2) := Computable.snd.comp Computable.snd
  have hleaf : Computable₂ fun
      (q : (List Bool × (List Bool × List Bool)) × (List Bool × List Bool))
      (pe : List Bool × List Bool) =>
      bzParsePayload (q.1.2.1.foldr Nat.bit 0) (q.2.1.foldr Nat.bit 0)
        (pe.1.foldr Nat.bit 0) pe.2 :=
    computable_bzParsePayload.comp (((hn.pair hm).pair he).pair hrem)
  have hstep3 : Computable₂ fun (q : List Bool × (List Bool × List Bool))
      (pm : List Bool × List Bool) =>
      Option.casesOn (motive := fun _ => Option Res) (decodeSelfDelimiting? pm.2)
        (none : Option Res) (fun pe =>
          bzParsePayload (q.2.1.foldr Nat.bit 0) (pm.1.foldr Nat.bit 0)
            (pe.1.foldr Nat.bit 0) pe.2) :=
    Computable.option_casesOn
      (primrec_decodeSelfDelimiting?.to_comp.comp
        (Computable.snd.comp
          (Computable.snd : Computable fun q :
            (List Bool × (List Bool × List Bool)) × (List Bool × List Bool) => q.2)))
      (Computable.const (none : Option Res)) hleaf
  have hstep2 : Computable₂ fun (_ : List Bool) (pn : List Bool × List Bool) =>
      Option.casesOn (motive := fun _ => Option Res) (decodeSelfDelimiting? pn.2)
        (none : Option Res) (fun pm =>
          Option.casesOn (motive := fun _ => Option Res) (decodeSelfDelimiting? pm.2)
            (none : Option Res) (fun pe =>
              bzParsePayload (pn.1.foldr Nat.bit 0) (pm.1.foldr Nat.bit 0)
                (pe.1.foldr Nat.bit 0) pe.2)) :=
    Computable.option_casesOn
      (primrec_decodeSelfDelimiting?.to_comp.comp
        (Computable.snd.comp
          (Computable.snd : Computable fun q : List Bool × (List Bool × List Bool) => q.2)))
      (Computable.const (none : Option Res)) hstep3
  have htrueBranch := Computable.option_casesOn primrec_decodeSelfDelimiting?.to_comp
    (Computable.const (none : Option Res)) hstep2
  have hmain := Computable.cond hnil (Computable.const (none : Option Res))
    (Computable.cond hhead (htrueBranch.comp htail) (hfalseBranch.comp htail))
  refine hmain.of_eq fun p => ?_
  cases p with
  | nil => rfl
  | cons b rest =>
    cases b
    · simp only [bzParse, List.cons_ne_nil, decide_false, Bool.cond_false, List.head?_cons,
        Option.getD_some, List.tail_cons]
      cases h1 : decodeSelfDelimiting? rest with
      | none => rfl
      | some pair =>
        obtain ⟨x, tail⟩ := pair
        cases tail <;> rfl
    · simp only [bzParse, List.cons_ne_nil, decide_false, Bool.cond_false, List.head?_cons,
        Option.getD_some, Bool.cond_true, List.tail_cons]
      cases h1 : decodeSelfDelimiting? rest with
      | none => rfl
      | some pn =>
        obtain ⟨bn, r1⟩ := pn
        dsimp only
        cases h2 : decodeSelfDelimiting? r1 with
        | none => rfl
        | some pm =>
          obtain ⟨bm, r2⟩ := pm
          dsimp only
          cases h3 : decodeSelfDelimiting? r2 with
          | none => rfl
          | some pe => rfl

private theorem computable_peelBucketCount_allScales :
    Computable fun q : (((ℕ × ℕ) × ℕ) × List (List Bool)) × (List Bool × List Bool) =>
      peelBucketCount (allScalesCondBits q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3)) q.1.2 q.2.1 q.2.2 := by
  simp_rw [peelBucketCount_eq_length_filter]
  let P := (((ℕ × ℕ) × ℕ) × List (List Bool)) × (List Bool × List Bool)
  let R := P × List Bool
  have hlayer : Computable (fun q : P => q.1.2) :=
    Computable.snd.comp (Computable.fst : Computable fun q : P => q.1)
  have hq : Computable (fun r : R => r.1) := Computable.fst
  have hz : Computable (fun r : R => r.2) := Computable.snd
  have hnme : Computable (fun r : R => r.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp hq)
  have hnm : Computable (fun r : R => r.1.1.1.1) := Computable.fst.comp hnme
  have he : Computable (fun r : R => r.1.1.1.2) := Computable.snd.comp hnme
  have hs : Computable (fun r : R => r.1.2.1) := Computable.fst.comp (Computable.snd.comp hq)
  have hv : Computable (fun r : R => r.1.2.2) := Computable.snd.comp (Computable.snd.comp hq)
  have he3 : Computable (fun r : R => r.1.1.1.2 + 3) :=
    Primrec.nat_add.to_comp.comp he (Computable.const 3)
  have hC : Computable (fun r : R =>
      allScalesCondBits r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3) r.2 r.1.2.1) :=
    computable_allScalesCondBits.comp ((hnm.pair he3).pair (hz.pair hs))
  have hpred : Computable₂ fun (q : P) (z : List Bool) =>
      decide (allScalesCondBits q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3) z q.2.1 = q.2.2) :=
    Computable₂.mk <| Primrec.eq.decide.to_comp.comp hC hv
  exact Primrec.list_length.to_comp.comp (computable_list_filter hlayer hpred)

private theorem computable_peelFindLayer_allScales :
    Computable fun q : (((ℕ × ℕ) × ℕ) × List Bool) × List (List (List Bool)) =>
      peelFindLayer (allScalesCondBits q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3))
        (BitString.enumList (allScalesSeedLen q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3)))
        (2 ^ (allScalesLoss q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3) + q.1.1.2 + 5))
        q.1.1.2 (allScalesSeedLen q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3)) q.1.2 q.2 := by
  simp_rw [peelFindLayer_eq_find?]
  let P := (((ℕ × ℕ) × ℕ) × List Bool) × List (List (List Bool))
  let Q := P × ℕ
  have hrange : Computable (fun q : P => List.range q.2.length) :=
    Primrec.list_range.to_comp.comp
      (Primrec.list_length.to_comp.comp (Computable.snd : Computable fun q : P => q.2))
  have hq : Computable (fun r : Q => r.1) := Computable.fst
  have hj : Computable (fun r : Q => r.2) := Computable.snd
  have hnme : Computable (fun r : Q => r.1.1.1) := Computable.fst.comp (Computable.fst.comp hq)
  have hnm : Computable (fun r : Q => r.1.1.1.1) := Computable.fst.comp hnme
  have he : Computable (fun r : Q => r.1.1.1.2) := Computable.snd.comp hnme
  have hy : Computable (fun r : Q => r.1.1.2) := Computable.snd.comp (Computable.fst.comp hq)
  have hlayers : Computable (fun r : Q => r.1.2) := Computable.snd.comp hq
  have he3 : Computable (fun r : Q => r.1.1.1.2 + 3) :=
    Primrec.nat_add.to_comp.comp he (Computable.const 3)
  have hd : Computable (fun r : Q => allScalesSeedLen r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3)) :=
    computable_allScalesSeedLen.comp (hnm.pair he3)
  have hseeds : Computable (fun r : Q =>
      BitString.enumList (allScalesSeedLen r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3))) :=
    primrec_enumList.to_comp.comp hd
  have hB : Computable (fun r : Q =>
      2 ^ (allScalesLoss r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3) + r.1.1.1.2 + 5)) :=
    primrec_two_pow.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (computable_allScalesLoss.comp (hnm.pair he3)) he)
        (Computable.const 5))
  have hlayer : Computable (fun r : Q => r.1.2.getD r.2 []) :=
    (Primrec.list_getD ([] : List (List Bool))).to_comp.comp hlayers hj
  have hbad : Computable (fun r : Q =>
      peelBadSeedCount (allScalesCondBits r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3))
        (BitString.enumList (allScalesSeedLen r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3)))
        (2 ^ (allScalesLoss r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3) + r.1.1.1.2 + 5))
        r.1.1.2 (r.1.2.getD r.2 [])) := by
    simp_rw [peelBadSeedCount_eq_length_filter]
    let U := Q × List Bool
    have hr : Computable (fun u : U => u.1) := Computable.fst
    have hs' : Computable (fun u : U => u.2) := Computable.snd
    have hCy : Computable (fun u : U =>
        allScalesCondBits u.1.1.1.1.1.1 u.1.1.1.1.1.2 (u.1.1.1.1.2 + 3) u.1.1.1.2 u.2) :=
      computable_allScalesCondBits.comp
        (((hnm.comp hr).pair (he3.comp hr)).pair ((hy.comp hr).pair hs'))
    have hcnt : Computable (fun u : U =>
        peelBucketCount (allScalesCondBits u.1.1.1.1.1.1 u.1.1.1.1.1.2 (u.1.1.1.1.2 + 3))
          (u.1.1.2.getD u.1.2 []) u.2
          (allScalesCondBits u.1.1.1.1.1.1 u.1.1.1.1.1.2 (u.1.1.1.1.2 + 3) u.1.1.1.2 u.2)) :=
      computable_peelBucketCount_allScales.comp
        (((hnme.comp hr).pair (hlayer.comp hr)).pair (hs'.pair hCy))
    have hpred : Computable₂ fun (r : Q) (s' : List Bool) =>
        decide (2 ^ (allScalesLoss r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3) + r.1.1.1.2 + 5) ≤
          peelBucketCount (allScalesCondBits r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3))
            (r.1.2.getD r.2 []) s'
            (allScalesCondBits r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3) r.1.1.2 s')) :=
      Primrec.nat_le.decide.to_comp.comp (hB.comp hr) hcnt
    exact Primrec.list_length.to_comp.comp (computable_list_filter hseeds hpred)
  have hlhs : Computable (fun r : Q =>
      peelBadSeedCount (allScalesCondBits r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3))
          (BitString.enumList (allScalesSeedLen r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3)))
          (2 ^ (allScalesLoss r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3) + r.1.1.1.2 + 5))
          r.1.1.2 (r.1.2.getD r.2 []) *
        2 ^ (r.1.1.1.2 + 2)) :=
    Primrec.nat_mul.to_comp.comp hbad
      (primrec_two_pow.to_comp.comp (Primrec.nat_add.to_comp.comp he (Computable.const 2)))
  have hrhs : Computable (fun r : Q =>
      2 ^ allScalesSeedLen r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + 3)) :=
    primrec_two_pow.to_comp.comp hd
  have hfindPred : Computable₂ fun (q : P) (j : ℕ) =>
      decide (peelBadSeedCount (allScalesCondBits q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3))
          (BitString.enumList (allScalesSeedLen q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3)))
          (2 ^ (allScalesLoss q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3) + q.1.1.2 + 5))
          q.1.2 (q.2.getD j []) * 2 ^ (q.1.1.2 + 2) <
        2 ^ allScalesSeedLen q.1.1.1.1 q.1.1.1.2 (q.1.1.2 + 3)) :=
    Primrec.nat_lt.decide.to_comp.comp hlhs hrhs
  exact computable_list_find? hrange hfindPred

attribute [local irreducible] bzParse peelBucketCount peelFindLayer peelStep peelRun enumK
  BitString.enumList

private theorem computable_peelStep_allScales :
    Computable₂ fun
      (q : (List Bool × ℕ) × ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool)))
      (sy : (List (List (List Bool)) × Option (List Bool)) × List Bool) =>
      peelStep (allScalesCondBits q.2.1.1 q.2.1.2.1 (q.2.1.2.2 + 3))
        (polyFPBits (fpLimb (bzFPNeed q.2.1.1 q.2.1.2.1 q.2.1.2.2)))
        (BitString.enumList (allScalesSeedLen q.2.1.1 q.2.1.2.1 (q.2.1.2.2 + 3)))
        (2 ^ (allScalesLoss q.2.1.1 q.2.1.2.1 (q.2.1.2.2 + 3) + q.2.1.2.2 + 5))
        q.2.1.2.2 (allScalesSeedLen q.2.1.1 q.2.1.2.1 (q.2.1.2.2 + 3))
        q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 sy.1 sy.2 := by
  let S := (List Bool × ℕ) × ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool))
  let St := List (List (List Bool)) × Option (List Bool)
  let R := S × (St × List Bool)
  have hq : Computable (fun r : R => r.1) := Computable.fst
  have h2 : Computable (fun q : S => q.2) := Computable.snd
  have hn : Computable (fun q : S => q.2.1.1) := Computable.fst.comp (Computable.fst.comp h2)
  have hm : Computable (fun q : S => q.2.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp h2))
  have he : Computable (fun q : S => q.2.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp h2))
  have hs : Computable (fun q : S => q.2.2.1) := Computable.fst.comp (Computable.snd.comp h2)
  have hv : Computable (fun q : S => q.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp h2))
  have hα : Computable (fun q : S => q.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp h2)))
  have hfp : Computable (fun q : S => q.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp h2)))
  have hst : Computable (fun r : R => r.2.1) :=
    Computable.fst.comp (Computable.snd : Computable fun r : R => r.2)
  have hlayers : Computable (fun r : R => r.2.1.1) := Computable.fst.comp hst
  have hfound : Computable (fun r : R => r.2.1.2) := Computable.snd.comp hst
  have hy : Computable (fun r : R => r.2.2) :=
    Computable.snd.comp (Computable.snd : Computable fun r : R => r.2)
  have hnR := hn.comp hq
  have hmR := hm.comp hq
  have heR := he.comp hq
  have he3R : Computable (fun r : R => r.1.2.1.2.2 + 3) :=
    Primrec.nat_add.to_comp.comp heR (Computable.const 3)
  have hnmeR := (hnR.pair hmR).pair heR
  have hfind : Computable (fun r : R =>
      peelFindLayer (allScalesCondBits r.1.2.1.1 r.1.2.1.2.1 (r.1.2.1.2.2 + 3))
        (BitString.enumList (allScalesSeedLen r.1.2.1.1 r.1.2.1.2.1 (r.1.2.1.2.2 + 3)))
        (2 ^ (allScalesLoss r.1.2.1.1 r.1.2.1.2.1 (r.1.2.1.2.2 + 3) + r.1.2.1.2.2 + 5))
        r.1.2.1.2.2 (allScalesSeedLen r.1.2.1.1 r.1.2.1.2.1 (r.1.2.1.2.2 + 3))
        r.2.2 r.2.1.1) :=
    computable_peelFindLayer_allScales.comp ((hnmeR.pair hy).pair hlayers)
  let U := R × ℕ
  have huR : Computable (fun u : U => u.1) := Computable.fst
  have huj : Computable (fun u : U => u.2) := Computable.snd
  have hL : Computable (fun u : U => u.1.2.1.1.getD u.2 []) :=
    (Primrec.list_getD ([] : List (List Bool))).to_comp.comp (hlayers.comp huR) huj
  have hlayers' : Computable (fun u : U =>
      u.1.2.1.1.set u.2 (u.1.2.1.1.getD u.2 [] ++ [u.1.2.2])) :=
    primrec_list_set.to_comp.comp
      (((hlayers.comp huR).pair huj).pair (Primrec.list_concat.to_comp.comp hL (hy.comp huR)))
  have hC : Computable (fun u : U =>
      allScalesCondBits u.1.1.2.1.1 u.1.1.2.1.2.1 (u.1.1.2.1.2.2 + 3) u.1.2.2 u.1.1.2.2.1) :=
    computable_allScalesCondBits.comp
      ((((hnR.comp huR).pair (hmR.comp huR)).pair (he3R.comp huR)).pair
        ((hy.comp huR).pair (hs.comp (hq.comp huR))))
  have hc1 := Primrec.eq.decide.to_comp.comp hC (hv.comp (hq.comp huR))
  have hcnt := computable_peelBucketCount_allScales.comp
    (((hnmeR.comp huR).pair hL).pair ((hs.comp (hq.comp huR)).pair (hv.comp (hq.comp huR))))
  have hB : Computable (fun u : U =>
      2 ^ (allScalesLoss u.1.1.2.1.1 u.1.1.2.1.2.1 (u.1.1.2.1.2.2 + 3) +
        u.1.1.2.1.2.2 + 5)) :=
    primrec_two_pow.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (computable_allScalesLoss.comp
            (((hnR.comp huR).pair (hmR.comp huR)).pair (he3R.comp huR)))
          (heR.comp huR))
        (Computable.const 5))
  have hc2 := Primrec.nat_lt.decide.to_comp.comp hcnt hB
  have hfpVal := computable_polyFPBits.comp
    ((computable_fpLimb.comp (computable_bzFPNeed.comp (hnmeR.comp huR))).pair
      ((hy.comp huR).pair (hα.comp (hq.comp huR))))
  have hc3 := Primrec.eq.decide.to_comp.comp hfpVal (hfp.comp (hq.comp huR))
  have hcondAll := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hc1 hc2) hc3
  have hbranch : Computable₂ fun (r : R) (j : ℕ) =>
      let L := r.2.1.1.getD j []
      let layers' := r.2.1.1.set j (L ++ [r.2.2])
      cond
        ((decide (allScalesCondBits r.1.2.1.1 r.1.2.1.2.1 (r.1.2.1.2.2 + 3) r.2.2 r.1.2.2.1 =
            r.1.2.2.2.1) &&
          decide (peelBucketCount
            (allScalesCondBits r.1.2.1.1 r.1.2.1.2.1 (r.1.2.1.2.2 + 3)) L r.1.2.2.1
            r.1.2.2.2.1 <
            2 ^ (allScalesLoss r.1.2.1.1 r.1.2.1.2.1 (r.1.2.1.2.2 + 3) + r.1.2.1.2.2 + 5))) &&
          decide (polyFPBits (fpLimb (bzFPNeed r.1.2.1.1 r.1.2.1.2.1 r.1.2.1.2.2)) r.2.2
            r.1.2.2.2.2.1 = r.1.2.2.2.2.2))
        (layers', some r.2.2) (layers', (none : Option (List Bool))) :=
    Computable.cond hcondAll
      (hlayers'.pair (Primrec.option_some.to_comp.comp (hy.comp huR)))
      (hlayers'.pair (Computable.const (none : Option (List Bool))))
  have hsomeCase := Computable.option_casesOn hfind
    (hlayers.pair (Computable.const (none : Option (List Bool)))) hbranch
  have hfoundSome : Computable₂ fun (r : R) (z : List Bool) => (r.2.1.1, some z) :=
    (hlayers.comp (Computable.fst : Computable fun u : R × List Bool => u.1)).pair
      (Primrec.option_some.to_comp.comp
        (Computable.snd : Computable fun u : R × List Bool => u.2))
  refine (Computable.option_casesOn hfound hsomeCase hfoundSome).of_eq ?_
  rintro ⟨q, ⟨⟨layers, found⟩, y⟩⟩
  cases found with
  | some z => dsimp only; rw [peelStep_some]
  | none =>
    dsimp only
    rw [peelStep_none]
    cases hfl : peelFindLayer (allScalesCondBits q.2.1.1 q.2.1.2.1 (q.2.1.2.2 + 3))
        (BitString.enumList (allScalesSeedLen q.2.1.1 q.2.1.2.1 (q.2.1.2.2 + 3)))
        (2 ^ (allScalesLoss q.2.1.1 q.2.1.2.1 (q.2.1.2.2 + 3) + q.2.1.2.2 + 5))
        q.2.1.2.2 (allScalesSeedLen q.2.1.1 q.2.1.2.1 (q.2.1.2.2 + 3)) y layers with
    | none => rfl
    | some j => simp only [Bool.cond_eq_ite]

private theorem computable₂_bauwensZimandStep (cU : Nat.Partrec.Code) :
    Computable₂ (bauwensZimandStep cU) := by
  let S := (List Bool × ℕ) × ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool))
  have ht : Computable (fun q : S => q.1.2) :=
    Computable.snd.comp (Computable.fst : Computable fun q : S => q.1)
  have h2 : Computable (fun q : S => q.2) := Computable.snd
  have hn : Computable (fun q : S => q.2.1.1) := Computable.fst.comp (Computable.fst.comp h2)
  have hm : Computable (fun q : S => q.2.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp h2))
  have hys : Computable (fun q : S => enumK cU q.2.1.1 q.2.1.2.1 q.1.2) :=
    (primrec_enumK cU).to_comp.comp ((hn.pair hm).pair ht)
  have hinit : Computable (fun q : S =>
      (List.replicate (q.2.1.2.1 + 1) ([] : List (List Bool)), (none : Option (List Bool)))) :=
    (primrec_list_replicate.to_comp.comp
      (Primrec.succ.to_comp.comp hm) (Computable.const ([] : List (List Bool)))).pair
      (Computable.const (none : Option (List Bool)))
  have hinr : Computable₂ fun (pt : List Bool × ℕ)
      (payload : (ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool)) =>
      peelRun (allScalesCondBits payload.1.1 payload.1.2.1 (payload.1.2.2 + 3))
        (polyFPBits (fpLimb (bzFPNeed payload.1.1 payload.1.2.1 payload.1.2.2)))
        (BitString.enumList (allScalesSeedLen payload.1.1 payload.1.2.1 (payload.1.2.2 + 3)))
        payload.1.2.1
        (2 ^ (allScalesLoss payload.1.1 payload.1.2.1 (payload.1.2.2 + 3) + payload.1.2.2 + 5))
        payload.1.2.2 (allScalesSeedLen payload.1.1 payload.1.2.1 (payload.1.2.2 + 3))
        payload.2.1 payload.2.2.1 payload.2.2.2.1 payload.2.2.2.2
        (enumK cU payload.1.1 payload.1.2.1 pt.2) :=
    (Computable.snd.comp (computable_list_foldl hys hinit computable_peelStep_allScales)).of_eq
      fun _ => by dsimp only; rw [peelRun_eq_foldl_snd]
  let Res := List Bool ⊕ ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool))
  let W := (List Bool × ℕ) × Res
  have hinl : Computable₂ fun (_ : W) (x : List Bool) => some x :=
    Primrec.option_some.to_comp.comp
      (Computable.snd : Computable fun p : W × List Bool => p.2)
  have hinr' : Computable₂ fun (w : W)
      (payload : (ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool)) =>
      peelRun (allScalesCondBits payload.1.1 payload.1.2.1 (payload.1.2.2 + 3))
        (polyFPBits (fpLimb (bzFPNeed payload.1.1 payload.1.2.1 payload.1.2.2)))
        (BitString.enumList (allScalesSeedLen payload.1.1 payload.1.2.1 (payload.1.2.2 + 3)))
        payload.1.2.1
        (2 ^ (allScalesLoss payload.1.1 payload.1.2.1 (payload.1.2.2 + 3) + payload.1.2.2 + 5))
        payload.1.2.2 (allScalesSeedLen payload.1.1 payload.1.2.1 (payload.1.2.2 + 3))
        payload.2.1 payload.2.2.1 payload.2.2.2.1 payload.2.2.2.2
        (enumK cU payload.1.1 payload.1.2.1 w.1.2) :=
    hinr.comp
      (Computable.fst.comp (Computable.fst : Computable fun u :
        W × ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool)) => u.1))
      (Computable.snd : Computable fun u :
        W × ((ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool)) => u.2)
  have hsum : Computable₂ fun (pt : List Bool × ℕ) (res : Res) =>
      Sum.casesOn (motive := fun _ => Option (List Bool)) res some fun payload =>
        peelRun (allScalesCondBits payload.1.1 payload.1.2.1 (payload.1.2.2 + 3))
          (polyFPBits (fpLimb (bzFPNeed payload.1.1 payload.1.2.1 payload.1.2.2)))
          (BitString.enumList (allScalesSeedLen payload.1.1 payload.1.2.1 (payload.1.2.2 + 3)))
          payload.1.2.1
          (2 ^ (allScalesLoss payload.1.1 payload.1.2.1 (payload.1.2.2 + 3) + payload.1.2.2 + 5))
          payload.1.2.2 (allScalesSeedLen payload.1.1 payload.1.2.1 (payload.1.2.2 + 3))
          payload.2.1 payload.2.2.1 payload.2.2.2.1 payload.2.2.2.2
          (enumK cU payload.1.1 payload.1.2.1 pt.2) :=
    Computable.sumCasesOn (Computable.snd : Computable fun q : W => q.2) hinl hinr'
  have hmain := Computable.option_casesOn
    (computable_bzParse.comp (Computable.fst : Computable fun p : List Bool × ℕ => p.1))
    (Computable.const (none : Option (List Bool))) hsum
  refine hmain.of_eq fun ⟨p, t⟩ => ?_
  unfold bauwensZimandStep
  cases h : bzParse p with
  | none => rfl
  | some res => cases res <;> rfl

private theorem partrec_bauwensZimandDecode (cU : Nat.Partrec.Code) :
    Partrec (bauwensZimandDecode cU) :=
  Partrec.rfindOpt (computable₂_bauwensZimandStep cU)

end Computability

/-- There exists a fixed prefix-free `Nat.Partrec.Code` whose `universalPrefixBits`-prefix
`codeHeader c ++ p` produces `x` whenever `x ∈ bauwensZimandDecode cU p`. -/
theorem exists_bauwensZimandCode (cU : Nat.Partrec.Code) :
    ∃ c : Nat.Partrec.Code, ∀ p x, x ∈ bauwensZimandDecode cU p →
      universalPrefixBits.Produces (codeHeader c ++ p) x := by
  have hpart : Partrec fun p : List Bool => (bauwensZimandDecode cU p).map encode :=
    (partrec_bauwensZimandDecode cU).map (Computable.encode.comp Computable.snd)
  have hnat : Nat.Partrec fun n : ℕ =>
      Part.bind (decode₂ (List Bool) n) fun p => (bauwensZimandDecode cU p).map encode :=
    Partrec.bind_decode₂_iff.mp hpart
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hnat
  have heval (p : List Bool) (k : ℕ) :
      k ∈ c.eval (encode p) ↔ k ∈ (bauwensZimandDecode cU p).map encode := by
    have hfun := congrFun hc (encode p)
    rw [hfun, decode₂_encode]
    simp
  have hpf : (ofCode c).IsPrefixFree := by
    intro p₁ hp₁ p₂ hp₂ hpref
    obtain ⟨k₁, hk₁⟩ := hp₁
    obtain ⟨k₂, hk₂⟩ := hp₂
    rw [ofCode_produces_iff, heval] at hk₁ hk₂
    have hd₁ : (bauwensZimandDecode cU p₁).Dom :=
      ((Part.mem_map_iff encode).mp hk₁).elim fun _ h => Part.dom_iff_mem.mpr ⟨_, h.1⟩
    have hd₂ : (bauwensZimandDecode cU p₂).Dom :=
      ((Part.mem_map_iff encode).mp hk₂).elim fun _ h => Part.dom_iff_mem.mpr ⟨_, h.1⟩
    exact isPrefixFree_bauwensZimandDecode cU p₁ hd₁ p₂ hd₂ hpref
  refine ⟨c, fun p x hx => ?_⟩
  have hof : (ofCode c).Produces p (encode x) := by
    rw [ofCode_produces_iff, heval]
    exact Part.mem_map encode hx
  have hpref : (ofPrefixCode c).Produces p (encode x) :=
    (ofPrefixCode_produces_iff_of_isPrefixFree hpf).mpr hof
  have hup : universalPrefix.Produces (codeHeader c ++ p) (encode x) :=
    universalPrefix_produces_codeHeader_append.mpr hpref
  exact map_produces_iff.mpr ⟨encode x, hup, by simp [encodek]⟩

end Papers.arxiv_2412_03392
