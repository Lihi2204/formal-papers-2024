module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Input
public import Papers.arxiv_2411_00946.DualOracleCircuit
public import Papers.arxiv_2411_00946.Multilinear

import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sparse-Proof Circuit Compilation and Subset Enumeration

Foundation for compiling a `DualOracleGateCode` quantum circuit on sparse indicator proofs `1_S`
(`|S| ≤ d`) into proof-free circuits, together with canonical polynomial-time enumeration of
low-cardinality subsets and the heterogeneous disjoint-block tensor product lemma.

## Main definitions

* `bernoulliPMF`: two-point `PMF Bool` with `P(true) = p`.
* `indicatorBits`: length-`N` indicator bitstring of a subset `S : List ℕ`.
* `subsetsExact`, `subsetsUpTo`: strictly sorted lists of indices in `0 .. N - 1` of size `= k`
  and `≤ d`, in canonical bijection with `{T : Finset (Fin N) | #T ≤ d}`.
* `finsetToSortedList`, `listToFinset`: canonical conversion between `Finset (Fin N)` and sorted
  `List ℕ`.
* `compileSparseGate`, `compileSparseGates`: proof-free compilation of a `DualOracleGateCode` list
  on a fixed sparse proof `S`, using `w + 1` zero-initialized ancillas.

## Main results

* `mem_subsetsUpTo_iff`, `nodup_subsetsUpTo`, `length_subsetsUpTo`,
  `computableInPolyTime_subsetsUpTo`: exact enumeration, cardinality `monomialCount N d`, and
  polynomial-time computability of `subsetsUpTo d`.
* `eval_toCircuit_compileSparseGates`: exact simulation of `toCircuit w O (indicatorBits N S)` by
  `compileSparseGates w S` on zero-initialized ancillas.
* `matrix_flatMap_mapWires_hetero`: heterogeneous disjoint-block tensor product lemma for quantum
  circuits.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Bernoulli `PMF` and Indicator Bitstrings -/

/-- A Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

@[simp] theorem bernoulliPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by
  simp [bernoulliPMF]

@[simp] theorem bernoulliPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
  simp [bernoulliPMF]

/-- The indicator bitstring of length `N` for a list of indices `S : List ℕ`. -/
@[expose] def indicatorBits (N : ℕ) (S : List ℕ) : List Bool :=
  (List.range N).map fun i => decide (i ∈ S)

@[simp] theorem length_indicatorBits (N : ℕ) (S : List ℕ) :
    (indicatorBits N S).length = N := by
  simp [indicatorBits]

/-- Reading bit `idx` of `indicatorBits N S` equals `decide (idx ∈ S)` whenever every element of
`S` is strictly below `N`. -/
theorem getD_indicatorBits {N : ℕ} {S : List ℕ} (hS : ∀ a ∈ S, a < N) (idx : ℕ) :
    (indicatorBits N S).getD idx false = decide (idx ∈ S) := by
  by_cases hlt : idx < N
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some]
    simp [indicatorBits]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    have hnot : idx ∉ S := fun hm => hlt (hS idx hm)
    simp [hnot]

/-- `indicatorBits N S` matches `List.ofFn (fun i : Fin N => decide (i ∈ T))` when `S` and `T`
represent the same subset of `Fin N`. -/
theorem indicatorBits_eq_ofFn {N : ℕ} {S : List ℕ} {T : Finset (Fin N)}
    (hST : ∀ i : Fin N, i.1 ∈ S ↔ i ∈ T) :
    indicatorBits N S = List.ofFn fun i : Fin N => decide (i ∈ T) := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  have hi : i < N := by simpa using hi₁
  simp [indicatorBits, hST ⟨i, hi⟩]

/-! ### Sorted Low-Cardinality Subset Enumeration -/

/-- Strictly increasing lists of length `k` with entries in `0 .. N - 1`. -/
@[expose] def subsetsExact : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, N =>
    (subsetsExact k N).flatMap fun s =>
      (List.range N).flatMap fun a =>
        if s.all (fun b => decide (b < a)) then [s ++ [a]] else []

/-- Strictly increasing lists of length at most `d` with entries in `0 .. N - 1`. -/
@[expose] def subsetsUpTo : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, N => subsetsUpTo d N ++ subsetsExact (d + 1) N

/-- Exact membership characterization of `subsetsExact k N`. -/
theorem mem_subsetsExact_iff {k N : ℕ} {s : List ℕ} :
    s ∈ subsetsExact k N ↔ s.length = k ∧ s.Pairwise (· < ·) ∧ ∀ a ∈ s, a < N := by
  induction k generalizing s with
  | zero =>
    simp only [subsetsExact, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [subsetsExact, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨t, ht, a, ha, hs⟩
      obtain ⟨htlen, htpw, htlt⟩ := ih.mp ht
      split_ifs at hs with hall
      · obtain rfl := List.mem_singleton.mp hs
        have hall' : ∀ b ∈ t, b < a := by
          simpa [List.all_eq_true] using hall
        refine ⟨by simp [htlen], List.pairwise_append.mpr ⟨htpw, List.pairwise_singleton _ _,
          fun b hb c hc => by obtain rfl := List.mem_singleton.mp hc; exact hall' b hb⟩,
          fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact htlt x hx
        · obtain rfl := List.mem_singleton.mp hx; exact ha
      · simp at hs
    · rintro ⟨hlen, hpw, hlt⟩
      rcases List.eq_nil_or_concat s with rfl | ⟨t, a, rfl⟩
      · simp at hlen
      · rw [List.concat_eq_append] at hlen hpw hlt ⊢
        have htlen : t.length = k := by simp at hlen; omega
        have hpair := List.pairwise_append.mp hpw
        have ha_lt : a < N := hlt a (by simp)
        have hall : t.all (fun b => decide (b < a)) = true := by
          rw [List.all_eq_true]
          intro b hb
          exact decide_eq_true (hpair.2.2 b hb a (List.mem_singleton_self a))
        refine ⟨t, ih.mpr ⟨htlen, hpair.1, fun b hb => hlt b (by simp [hb])⟩, a, ha_lt, ?_⟩
        simp [hall]

/-- `subsetsExact k N` contains no duplicate lists. -/
theorem nodup_subsetsExact (k N : ℕ) : (subsetsExact k N).Nodup := by
  induction k with
  | zero => simp [subsetsExact]
  | succ k ih =>
    rw [subsetsExact, List.nodup_flatMap]
    refine ⟨fun s _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun a _ => by split_ifs <;> simp, ?_⟩
      refine (List.nodup_range).imp fun {a b} hne => List.disjoint_left.mpr fun u hu₁ hu₂ => ?_
      dsimp only at hu₁ hu₂
      split_ifs at hu₁ hu₂
      · obtain rfl := List.mem_singleton.mp hu₁
        have heq := List.mem_singleton.mp hu₂
        have : a = b := by simpa using congrArg List.getLast? heq
        exact hne this
      · simp at hu₂
      · simp at hu₁
      · simp at hu₁
    · refine ih.imp fun {s₁ s₂} hne => List.disjoint_left.mpr fun u hu₁ hu₂ => ?_
      obtain ⟨a₁, _, hu₁⟩ := List.mem_flatMap.mp hu₁
      obtain ⟨a₂, _, hu₂⟩ := List.mem_flatMap.mp hu₂
      split_ifs at hu₁ hu₂
      · obtain rfl := List.mem_singleton.mp hu₁
        have heq := List.mem_singleton.mp hu₂
        exact hne (List.append_inj_left' heq rfl)
      · simp at hu₂
      · simp at hu₁
      · simp at hu₁

/-- Exact membership characterization of `subsetsUpTo d N`. -/
theorem mem_subsetsUpTo_iff {d N : ℕ} {s : List ℕ} :
    s ∈ subsetsUpTo d N ↔ s.length ≤ d ∧ s.Pairwise (· < ·) ∧ ∀ a ∈ s, a < N := by
  induction d with
  | zero =>
    simp only [subsetsUpTo, List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ d ih =>
    rw [subsetsUpTo, List.mem_append, ih, mem_subsetsExact_iff]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hle : s.length ≤ d
      · exact Or.inl ⟨hle, h2, h3⟩
      · exact Or.inr ⟨by omega, h2, h3⟩

/-- `subsetsUpTo d N` contains no duplicate lists. -/
theorem nodup_subsetsUpTo (d N : ℕ) : (subsetsUpTo d N).Nodup := by
  induction d with
  | zero => simp [subsetsUpTo]
  | succ d ih =>
    rw [subsetsUpTo, List.nodup_append]
    refine ⟨ih, nodup_subsetsExact (d + 1) N, fun s hs₁ t ht₂ heq => ?_⟩
    subst heq
    have h1 := (mem_subsetsUpTo_iff.mp hs₁).1
    have h2 := (mem_subsetsExact_iff.mp ht₂).1
    omega

/-- Convert a subset `T : Finset (Fin N)` to its canonical strictly sorted list of `ℕ` indices. -/
def finsetToSortedList {N : ℕ} (T : Finset (Fin N)) : List ℕ :=
  (T.map Fin.valEmbedding).sort (· ≤ ·)

/-- Convert a list of `ℕ` indices to the corresponding `Finset (Fin N)`. -/
@[expose] def listToFinset (N : ℕ) (s : List ℕ) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter fun i => i.1 ∈ s

/-- Membership in `listToFinset N s`. -/
@[simp] theorem mem_listToFinset {N : ℕ} {s : List ℕ} {i : Fin N} :
    i ∈ listToFinset N s ↔ i.1 ∈ s := by
  simp [listToFinset]

/-- `listToFinset` on the empty list is empty. -/
@[simp] theorem listToFinset_nil (N : ℕ) : listToFinset N [] = ∅ := by
  ext i; simp

theorem mem_finsetToSortedList {N : ℕ} (T : Finset (Fin N)) (a : ℕ) :
    a ∈ finsetToSortedList T ↔ ∃ h : a < N, ⟨a, h⟩ ∈ T := by
  simp only [finsetToSortedList, Finset.mem_sort, Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
  · rintro ⟨h, hi⟩; exact ⟨⟨a, h⟩, hi, rfl⟩

theorem mem_finsetToSortedList_fin {N : ℕ} (T : Finset (Fin N)) (i : Fin N) :
    i.1 ∈ finsetToSortedList T ↔ i ∈ T := by
  rw [mem_finsetToSortedList]
  exact ⟨fun ⟨_, hi⟩ => hi, fun hi => ⟨i.2, hi⟩⟩

theorem finsetToSortedList_mem_subsetsUpTo {N d : ℕ} {T : Finset (Fin N)} (hT : #T ≤ d) :
    finsetToSortedList T ∈ subsetsUpTo d N := by
  rw [mem_subsetsUpTo_iff]
  have hlen : (finsetToSortedList T).length = #T := by
    simp [finsetToSortedList]
  have hnd : (finsetToSortedList T).Nodup := Finset.sort_nodup _ _
  have hle : (finsetToSortedList T).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hlt : (finsetToSortedList T).Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  refine ⟨by omega, hlt, fun a ha => ((mem_finsetToSortedList T a).mp ha).1⟩

theorem listToFinset_finsetToSortedList {N : ℕ} (T : Finset (Fin N)) :
    listToFinset N (finsetToSortedList T) = T := by
  ext i
  simp [listToFinset, mem_finsetToSortedList_fin]

/-- Two `≤`-sorted permutations of natural numbers are identical. -/
private theorem eq_of_perm_of_pairwise_le : ∀ {l₁ l₂ : List ℕ},
    l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: t₁, b :: t₂, hp, h₁, h₂ => by
    obtain ⟨ha, ht₁⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb, ht₂⟩ := List.pairwise_cons.mp h₂
    have ha_mem : a ∈ b :: t₂ := hp.subset (List.mem_cons_self ..)
    have hb_mem : b ∈ a :: t₁ := hp.symm.subset (List.mem_cons_self ..)
    have hab : a ≤ b := by
      rcases List.mem_cons.mp hb_mem with rfl | hb'
      · exact le_rfl
      · exact ha b hb'
    have hba : b ≤ a := by
      rcases List.mem_cons.mp ha_mem with rfl | ha'
      · exact le_rfl
      · exact hb a ha'
    have heq : a = b := le_antisymm hab hba
    subst heq
    exact congrArg (a :: ·) (eq_of_perm_of_pairwise_le (hp.cons_inv) ht₁ ht₂)

theorem finsetToSortedList_listToFinset {N : ℕ} {s : List ℕ}
    (hpw : s.Pairwise (· < ·)) (hlt : ∀ a ∈ s, a < N) :
    finsetToSortedList (listToFinset N s) = s := by
  have hle1 : (finsetToSortedList (listToFinset N s)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hle2 : s.Pairwise (· ≤ ·) := hpw.imp le_of_lt
  have hnd1 : (finsetToSortedList (listToFinset N s)).Nodup := Finset.sort_nodup _ _
  have hperm : (finsetToSortedList (listToFinset N s)).Perm s := by
    rw [List.perm_ext_iff_of_nodup hnd1 (hpw.imp ne_of_lt)]
    intro a
    rw [mem_finsetToSortedList]
    simp only [listToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ha⟩ => ha, fun ha => ⟨hlt a ha, ha⟩⟩
  exact eq_of_perm_of_pairwise_le hperm hle1 hle2

theorem card_listToFinset_le {N d : ℕ} {s : List ℕ} (hs : s ∈ subsetsUpTo d N) :
    #(listToFinset N s) ≤ d := by
  obtain ⟨hlen, hpw, hlt⟩ := mem_subsetsUpTo_iff.mp hs
  have hcard : #(listToFinset N s) = (finsetToSortedList (listToFinset N s)).length := by
    simp [finsetToSortedList]
  rw [hcard, finsetToSortedList_listToFinset hpw hlt]
  exact hlen

/-- The number of subsets enumerated by `subsetsUpTo d N` equals `monomialCount N d`. -/
theorem length_subsetsUpTo (d N : ℕ) : (subsetsUpTo d N).length = monomialCount N d := by
  rw [← card_filter_card_le_eq_monomialCount,
    ← List.toFinset_card_of_nodup (nodup_subsetsUpTo d N)]
  refine Finset.card_bij (fun s _ => listToFinset N s) ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_listToFinset_le (List.mem_toFinset.mp hs)⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨_, hpw₁, hlt₁⟩ := mem_subsetsUpTo_iff.mp (List.mem_toFinset.mp hs₁)
    obtain ⟨_, hpw₂, hlt₂⟩ := mem_subsetsUpTo_iff.mp (List.mem_toFinset.mp hs₂)
    rw [← finsetToSortedList_listToFinset hpw₁ hlt₁,
      ← finsetToSortedList_listToFinset hpw₂ hlt₂, heq]
  · intro T hT
    refine ⟨finsetToSortedList T, List.mem_toFinset.mpr
      (finsetToSortedList_mem_subsetsUpTo (Finset.mem_filter.mp hT).2),
      listToFinset_finsetToSortedList T⟩

/-- For any fixed `k`, `subsetsExact k` is polynomial-time computable in unary `N`. -/
theorem computableInPolyTime_subsetsExact (k : ℕ) :
    ComputableInPolyTime (subsetsExact k) encUnary (encList (encList encUnary)) := by
  induction k with
  | zero => exact .const [[]]
  | succ k ih =>
    change ComputableInPolyTime (fun N =>
      (subsetsExact k N).flatMap fun s =>
        (List.range N).flatMap fun a =>
          if s.all (fun b => decide (b < a)) then [s ++ [a]] else [])
      encUnary (encList (encList encUnary))
    refine ComputableInPolyTime.flatMapWithInput ih ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary (encList encUnary))) ?_
    have hlt : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => decide (q.2 < q.1.2))
        (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_lt'
        (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hall : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × ℕ => p.1.2.all fun b => decide (b < p.2))
        (encPair (encPair encUnary (encList encUnary)) encUnary) encBool :=
      ComputableInPolyTime.allWithInput
        ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp
          (ComputableInPolyTime.fst (encPair encUnary (encList encUnary)) encUnary))
        hlt
    have hsnoc : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => [p.1.2 ++ [p.2]])
        (encPair (encPair encUnary (encList encUnary)) encUnary) (encList (encList encUnary)) := by
      have hs : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.2)
          (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) :=
        (ComputableInPolyTime.snd encUnary (encList encUnary)).comp
          (ComputableInPolyTime.fst (encPair encUnary (encList encUnary)) encUnary)
      have ha : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => [p.2])
          (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) :=
        ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _) (.const [])
      exact ComputableInPolyTime.cons' (ComputableInPolyTime.listAppend' hs ha) (.const [])
    exact (hall.ite' hsnoc (.const [])).of_enc_eq fun p => by
      cases p.1.2.all (fun b => decide (b < p.2)) <;> rfl

/-- For any fixed degree `d`, `subsetsUpTo d` is polynomial-time computable in unary `N`. -/
theorem computableInPolyTime_subsetsUpTo (d : ℕ) :
    ComputableInPolyTime (subsetsUpTo d) encUnary (encList (encList encUnary)) := by
  induction d with
  | zero => exact .const [[]]
  | succ d ih =>
    exact ComputableInPolyTime.listAppend' ih (computableInPolyTime_subsetsExact (d + 1))

/-! ### Polynomial-Time Compilation of Sparse Proof Queries -/

/-- Exact binary-width check avoiding exponential unary computation:
`a < 2 ^ w` iff `(binaryWord w a).length ≤ w`. -/
theorem lt_two_pow_iff_length_binaryWord_le {w a : ℕ} :
    a < 2 ^ w ↔ (binaryWord w a).length ≤ w := by
  constructor
  · intro h; rw [length_binaryWord h]
  · intro h
    have hlen : a.bits.length ≤ w := by
      simp only [binaryWord, List.length_append, List.length_replicate, List.length_reverse] at h
      omega
    have hsize : a.size ≤ w := by simpa [Nat.size_eq_bits_len] using hlen
    exact Nat.size_le.mp hsize

/-- `matchAddrCodes` is polynomial-time computable. -/
private theorem computableInPolyTime_matchAddrCodes :
    ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ => matchAddrCodes p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encBits) encUnary) (encList encGateCode) := by
  simp_rw [matchAddrCodes_eq_cons_flatMap]
  let encIn := encPair (encPair (encList encUnary) encBits) encUnary
  have hanc : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hhead : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ =>
      ((false, p.2, []) : GateCode)) encIn encGateCode :=
    (ComputableInPolyTime.const false).prod (hanc.prod (.const []))
  have hws : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.1.1)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) encBits).comp (ComputableInPolyTime.fst _ _)
  have hbits : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.1.2)
      encIn (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp
      ((ComputableInPolyTime.snd (encList encUnary) encBits).comp (ComputableInPolyTime.fst _ _))
  have hzip : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ => (p.1.1.zip p.1.2).zipIdx)
      encIn (encList (encPair (encPair encUnary encBool) encUnary)) :=
    (ComputableInPolyTime.zipIdx _).comp
      ((ComputableInPolyTime.zip encUnary encBool).comp (hws.prod hbits))
  let encQ := encPair encIn (encPair (encPair encUnary encBool) encUnary)
  have hanc' : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hi' : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) => q.2.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hw' : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) => q.2.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hb' : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) => q.2.1.2) encQ encBool :=
    (ComputableInPolyTime.snd encUnary encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hsum : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) => q.1.2 + q.2.2) encQ encUnary :=
    ComputableInPolyTime.unary_add' hanc' hi'
  have hsum1 : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) => q.1.2 + q.2.2 + 1) encQ encUnary :=
    ComputableInPolyTime.unary_add' hsum (.const 1)
  have hctrl : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) => [q.1.2 + q.2.2, q.2.1.1])
      encQ (encList encUnary) :=
    ComputableInPolyTime.cons' hsum (ComputableInPolyTime.cons' hw' (.const []))
  have htoff : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) =>
        ((false, q.1.2 + q.2.2 + 1, [q.1.2 + q.2.2, q.2.1.1]) : GateCode)) encQ encGateCode :=
    (ComputableInPolyTime.const false).prod (hsum1.prod hctrl)
  have hnotw : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) =>
        ((false, q.2.1.1, []) : GateCode)) encQ encGateCode :=
    (ComputableInPolyTime.const false).prod (hw'.prod (.const []))
  have ht : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) =>
        [((false, q.1.2 + q.2.2 + 1, [q.1.2 + q.2.2, q.2.1.1]) : GateCode)])
      encQ (encList encGateCode) :=
    ComputableInPolyTime.cons' htoff (.const [])
  have hf : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) =>
        [((false, q.2.1.1, []) : GateCode),
         (false, q.1.2 + q.2.2 + 1, [q.1.2 + q.2.2, q.2.1.1]),
         (false, q.2.1.1, [])])
      encQ (encList encGateCode) :=
    ComputableInPolyTime.cons' hnotw
      (ComputableInPolyTime.cons' htoff (ComputableInPolyTime.cons' hnotw (.const [])))
  have hbody : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ((ℕ × Bool) × ℕ) =>
        if q.2.1.2 then [((false, q.1.2 + q.2.2 + 1, [q.1.2 + q.2.2, q.2.1.1]) : GateCode)]
        else [(false, q.2.1.1, []), (false, q.1.2 + q.2.2 + 1, [q.1.2 + q.2.2, q.2.1.1]),
          (false, q.2.1.1, [])])
      encQ (encList encGateCode) :=
    (hb'.ite' ht hf).of_enc_eq fun q => by cases q.2.1.2 <;> rfl
  exact ComputableInPolyTime.cons' hhead
    (ComputableInPolyTime.flatMapWithInput hzip hbody)

/-- Match-toggle-uncompute body inside `compileSparseProofQueryOne`. -/
private def compileSparseProofQueryBody (addrWires : List ℕ) (bits : List Bool)
    (target ancStart : ℕ) : List GateCode :=
  let m := matchAddrCodes addrWires bits ancStart
  m ++ [(false, target, [ancStart + addrWires.length])] ++ m.reverse

private theorem computableInPolyTime_compileSparseProofQueryBody :
    ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) =>
        compileSparseProofQueryBody q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary))
      (encList encGateCode) := by
  have hws : ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) => q.1.1)
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary))
      (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hbits : ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) => q.1.2)
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary)) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ht : ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) => q.2.1)
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary)) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hanc : ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) => q.2.2)
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary)) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hlen : ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) => q.1.1.length)
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary)) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hws
  have hm := computableInPolyTime_matchAddrCodes.comp ((hws.prod hbits).prod hanc)
  dsimp only [Function.comp_def] at hm
  have hctrl : ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) => [q.2.2 + q.1.1.length])
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary))
      (encList encUnary) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.unary_add' hanc hlen) (.const [])
  have hmidGate : ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) =>
        ((false, q.2.1, [q.2.2 + q.1.1.length]) : GateCode))
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary)) encGateCode :=
    (ComputableInPolyTime.const false).prod (ht.prod hctrl)
  have hmid : ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × (ℕ × ℕ) =>
        [((false, q.2.1, [q.2.2 + q.1.1.length]) : GateCode)])
      (encPair (encPair (encList encUnary) encBits) (encPair encUnary encUnary))
      (encList encGateCode) :=
    ComputableInPolyTime.cons' hmidGate (.const [])
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hm hmid)
    ((ComputableInPolyTime.listReverse encGateCode).comp hm)

/-- Single index contribution inside `compileSparseProofQuery`. -/
private def compileSparseProofQueryOne (addrWires : List ℕ) (target ancStart idx : ℕ) :
    List GateCode :=
  if idx < 2 ^ addrWires.length then
    compileSparseProofQueryBody addrWires (binaryWord addrWires.length idx) target ancStart
  else []

private theorem computableInPolyTime_compileSparseProofQueryOne :
    ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ =>
        compileSparseProofQueryOne q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary)
      (encList encGateCode) := by
  have hws : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.1.1.1)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary)
      (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have ht : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.1.1.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hanc : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hidx : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hlen : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.length)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hws
  have hbw : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => binaryWord q.1.1.1.length q.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary) encBits :=
    binaryWord_polyTime hlen (ComputableInPolyTime.unary_to_binary.comp hidx)
  have hcond : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ =>
        decide ((binaryWord q.1.1.1.length q.2).length ≤ q.1.1.1.length))
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hbw) hlen
  have hbody := computableInPolyTime_compileSparseProofQueryBody.comp
    ((hws.prod hbw).prod (ht.prod hanc))
  dsimp only [Function.comp_def] at hbody
  exact (hcond.ite' hbody (.const [])).of_enc_eq fun q => congrArg (encList encGateCode) (by
    simp only [compileSparseProofQueryOne, decide_eq_true_eq,
      ← lt_two_pow_iff_length_binaryWord_le])

/-- `compileSparseProofQuery` is polynomial-time computable in unary arguments. -/
private theorem computableInPolyTime_compileSparseProofQuery :
    ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × ℕ) × List ℕ =>
        compileSparseProofQuery p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary))
      (encList encGateCode) := by
  change ComputableInPolyTime
    (fun p : ((List ℕ × ℕ) × ℕ) × List ℕ =>
      p.2.flatMap (fun idx => compileSparseProofQueryOne p.1.1.1 p.1.1.2 p.1.2 idx))
    (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary))
    (encList encGateCode)
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ((List ℕ × ℕ) × ℕ) × List ℕ) (idx : ℕ) =>
      compileSparseProofQueryOne p.1.1.1 p.1.1.2 p.1.2 idx)
    (ComputableInPolyTime.snd _ _)
    (computableInPolyTime_compileSparseProofQueryOne.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))

/-- Compile one `DualOracleGateCode` on `w` working qubits with fixed sparse proof `S`, placing
ancillas on wires `w .. 2 * w`. -/
@[expose] def compileSparseGate (w : ℕ) (S : List ℕ) :
    DualOracleGateCode → List DualOracleGateCode
  | .elem g => [.elem g]
  | .extQuery as t => [.extQuery as t]
  | .proofQuery as t => (compileSparseProofQuery as t w S).map .elem

/-- Compile a `DualOracleGateCode` list on `w` working qubits with fixed sparse proof `S`. -/
@[expose] def compileSparseGates (w : ℕ) (S : List ℕ) (cs : List DualOracleGateCode) :
    List DualOracleGateCode :=
  cs.flatMap (compileSparseGate w S)

/-- `compileSparseGate` is polynomial-time computable. -/
private theorem computableInPolyTime_compileSparseGate :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × DualOracleGateCode => compileSparseGate p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) DualOracleGateCode.enc)
      (encList DualOracleGateCode.enc) := by
  let encP := encPair (encPair encUnary (encList encUnary)) DualOracleGateCode.enc
  have htup : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × DualOracleGateCode => DualOracleGateCode.toTupleEquiv p.2)
      encP (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) :=
    (ComputableInPolyTime.of_eq (f := DualOracleGateCode.toTupleEquiv)
      (encIn := DualOracleGateCode.enc) fun _ => rfl).comp (ComputableInPolyTime.snd _ _)
  have hb1 : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × DualOracleGateCode => (DualOracleGateCode.toTupleEquiv p.2).1)
      encP encBool :=
    (ComputableInPolyTime.fst _ _).comp htup
  have hb2 : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × DualOracleGateCode => (DualOracleGateCode.toTupleEquiv p.2).2.1)
      encP encBool :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htup)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × DualOracleGateCode =>
        (DualOracleGateCode.toTupleEquiv p.2).1 && (DualOracleGateCode.toTupleEquiv p.2).2.1)
      encP encBool :=
    ComputableInPolyTime.bool_and.comp (hb1.prod hb2)
  have htarget : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × DualOracleGateCode => (DualOracleGateCode.toTupleEquiv p.2).2.2.1)
      encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup))
  have hwires : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × DualOracleGateCode => (DualOracleGateCode.toTupleEquiv p.2).2.2.2)
      encP (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup))
  have hw : ComputableInPolyTime (fun p : (ℕ × List ℕ) × DualOracleGateCode => p.1.1)
      encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hS : ComputableInPolyTime (fun p : (ℕ × List ℕ) × DualOracleGateCode => p.1.2)
      encP (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcompiled := (ComputableInPolyTime.map
      (DualOracleGateCode.computableInPolyTime_elem .id')).comp
    (computableInPolyTime_compileSparseProofQuery.comp (((hwires.prod htarget).prod hw).prod hS))
  dsimp only [Function.comp_def] at hcompiled
  have hsing : ComputableInPolyTime (fun p : (ℕ × List ℕ) × DualOracleGateCode => [p.2])
      encP (encList DualOracleGateCode.enc) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _) (.const [])
  exact (hcond.ite' hcompiled hsing).of_enc_eq fun p =>
    congrArg (encList DualOracleGateCode.enc) (by
      rcases p with ⟨⟨w, S⟩, g⟩
      cases g <;> rfl)

/-- `compileSparseGates` is polynomial-time computable. -/
theorem computableInPolyTime_compileSparseGates {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ℕ} {S : γ → List ℕ} {cs : γ → List DualOracleGateCode}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hS : ComputableInPolyTime S encIn (encList encUnary))
    (hcs : ComputableInPolyTime cs encIn (encList DualOracleGateCode.enc)) :
    ComputableInPolyTime (fun x => compileSparseGates (w x) (S x) (cs x))
      encIn (encList DualOracleGateCode.enc) := by
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun x c => compileSparseGate (w x) (S x) c)
    hcs
    (computableInPolyTime_compileSparseGate.comp
      (((hw.prod hS).comp (ComputableInPolyTime.fst encIn DualOracleGateCode.enc)).prod
        (ComputableInPolyTime.snd encIn DualOracleGateCode.enc)))

/-- Every well-formed `.proofQuery as t` on `w` qubits satisfies `as.length ≤ w`. -/
private theorem length_le_of_wellFormed_proofQuery {w : ℕ} {as : List ℕ} {t : ℕ}
    (hwf : DualOracleGateCode.WellFormed w (.proofQuery as t)) : as.length ≤ w := by
  have hnd : as.Nodup := (List.nodup_cons.mp hwf.1).2
  have hsub : as.toFinset ⊆ Finset.range w := fun a ha =>
    Finset.mem_range.mpr (hwf.2 a (List.mem_cons_of_mem _ (List.mem_toFinset.mp ha)))
  calc as.length = as.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range w).card := Finset.card_le_card hsub
    _ = w := Finset.card_range w

/-- `compileSparseGates w S cs` is well-formed on `2 * w + 1` qubits whenever `cs` is well-formed
on `w` qubits. -/
theorem wellFormed_compileSparseGates {w : ℕ} {S : List ℕ} {cs : List DualOracleGateCode}
    (hcs : ∀ c ∈ cs, c.WellFormed w) :
    ∀ g ∈ compileSparseGates w S cs, g.WellFormed (2 * w + 1) := by
  intro g hg
  obtain ⟨c, hc, hg⟩ := List.mem_flatMap.mp hg
  have hwf := hcs c hc
  cases c with
  | elem e =>
    obtain rfl := List.mem_singleton.mp hg
    simpa using (DualOracleGateCode.WellFormed.shift (o := 0) (N := 2 * w + 1) (by omega) hwf)
  | extQuery as t =>
    obtain rfl := List.mem_singleton.mp hg
    simpa using (DualOracleGateCode.WellFormed.shift (o := 0) (N := 2 * w + 1) (by omega) hwf)
  | proofQuery as t =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    have hlen : as.length ≤ w := length_le_of_wellFormed_proofQuery hwf
    have ht : t < w := hwf.2 t (List.mem_cons_self ..)
    have haddr : ∀ a ∈ as, a < w := fun a ha => hwf.2 a (List.mem_cons_of_mem _ ha)
    exact (isClassical_compileSparseProofQuery (W := 2 * w + 1) (by omega) (Or.inl ht)
      (fun a ha => by have := haddr a ha; omega) (fun a ha => Or.inl (haddr a ha))
      (by omega) e he).2

/-- `compileSparseGates` eliminates all proof oracle queries. -/
@[simp] theorem proofQueryCount_compileSparseGates (w : ℕ) (S : List ℕ)
    (cs : List DualOracleGateCode) :
    DualOracleGateCode.proofQueryCount (compileSparseGates w S cs) = 0 := by
  rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
  intro g hg
  obtain ⟨c, _, hg⟩ := List.mem_flatMap.mp hg
  cases c with
  | elem _ => obtain rfl := List.mem_singleton.mp hg; simp
  | extQuery _ _ => obtain rfl := List.mem_singleton.mp hg; simp
  | proofQuery _ _ =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp

/-- `compileSparseGates` preserves oracle-freeness. -/
theorem extQueryCount_compileSparseGates_eq_zero {w : ℕ} {S : List ℕ}
    {cs : List DualOracleGateCode} (h : DualOracleGateCode.extQueryCount cs = 0) :
    DualOracleGateCode.extQueryCount (compileSparseGates w S cs) = 0 := by
  rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
  intro g hg
  obtain ⟨c, hc, hg⟩ := List.mem_flatMap.mp hg
  have hc0 := List.countP_eq_zero.mp h c hc
  cases c with
  | elem _ => obtain rfl := List.mem_singleton.mp hg; simp
  | extQuery _ _ => simp at hc0
  | proofQuery _ _ =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp

/-- **Exact sparse-compilation simulation**: running `compileSparseGates w S cs` on `2 * w + 1`
qubits starting from `embedState (blockEmb 0 _) u φ` with zeroed ancillas `w .. 2 * w` produces the
exact embedded output of `toCircuit w O (indicatorBits N S) cs` on `φ`. -/
theorem eval_toCircuit_compileSparseGates {w N : ℕ} (O : Set (List Bool))
    {S : List ℕ} (hSnd : S.Nodup) (hSlt : ∀ a ∈ S, a < N)
    {cs : List DualOracleGateCode} (hcs : ∀ c ∈ cs, c.WellFormed w)
    (u : Fin (2 * w + 1) → Bool) (hu : ∀ j, w ≤ j → readBit u j = false) (φ : Qubits w) :
    Circuit.eval (DualOracleGateCode.toCircuit (2 * w + 1) O [] (compileSparseGates w S cs))
      (embedState (blockEmb 0 (by omega)) u φ) =
      embedState (blockEmb 0 (by omega)) u
        (Circuit.eval (DualOracleGateCode.toCircuit w O (indicatorBits N S) cs) φ) := by
  let emb : Fin w ↪ Fin (2 * w + 1) := blockEmb 0 (by omega)
  induction cs generalizing φ with
  | nil => simp [compileSparseGates]
  | cons c cs ih =>
    have hc : c.WellFormed w := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ g ∈ cs, g.WellFormed w := fun g hg => hcs g (List.mem_cons_of_mem _ hg)
    rw [compileSparseGates, List.flatMap_cons, DualOracleGateCode.toCircuit_append,
      Circuit.eval_append, DualOracleGateCode.toCircuit_cons, Circuit.eval_append]
    have hstep : Circuit.eval
        (DualOracleGateCode.toCircuit (2 * w + 1) O [] (compileSparseGate w S c))
        (embedState emb u φ) =
        embedState emb u
          (Circuit.eval (DualOracleGateCode.toCircuit w O (indicatorBits N S) [c]) φ) := by
      cases c with
      | elem g =>
        have hsh : ([DualOracleGateCode.elem g].map (DualOracleGateCode.shift 0)) =
            [DualOracleGateCode.elem g] := by simp
        have hpf : DualOracleGateCode.toCircuit w O [] [DualOracleGateCode.elem g] =
            DualOracleGateCode.toCircuit w O (indicatorBits N S) [DualOracleGateCode.elem g] :=
          DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero w O [] _ (by
            simp)
        dsimp only [compileSparseGate]
        calc
          Circuit.eval
              (DualOracleGateCode.toCircuit (2 * w + 1) O [] [DualOracleGateCode.elem g])
              (embedState emb u φ)
            = Circuit.eval
                (DualOracleGateCode.toCircuit (2 * w + 1) O []
                  ([DualOracleGateCode.elem g].map (DualOracleGateCode.shift 0)))
                (embedState emb u φ) := by rw [hsh]
          _ = embedState emb u
                (Circuit.eval (DualOracleGateCode.toCircuit w O []
                  [DualOracleGateCode.elem g]) φ) := by
              rw [DualOracleGateCode.eval_toCircuit_map_shift (show 0 + w ≤ 2 * w + 1 by omega)
                  O [] (fun g' hg' => by obtain rfl := List.mem_singleton.mp hg'; exact hc),
                Circuit.eval_mapWires_embedState]
          _ = embedState emb u
                (Circuit.eval (DualOracleGateCode.toCircuit w O (indicatorBits N S)
                  [DualOracleGateCode.elem g]) φ) := by rw [hpf]
      | extQuery as t =>
        have hsh : ([DualOracleGateCode.extQuery as t].map (DualOracleGateCode.shift 0)) =
            [DualOracleGateCode.extQuery as t] := by simp
        have hpf : DualOracleGateCode.toCircuit w O [] [DualOracleGateCode.extQuery as t] =
            DualOracleGateCode.toCircuit w O (indicatorBits N S)
              [DualOracleGateCode.extQuery as t] :=
          DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero w O [] _ (by
            simp)
        dsimp only [compileSparseGate]
        calc
          Circuit.eval
              (DualOracleGateCode.toCircuit (2 * w + 1) O [] [DualOracleGateCode.extQuery as t])
              (embedState emb u φ)
            = Circuit.eval
                (DualOracleGateCode.toCircuit (2 * w + 1) O []
                  ([DualOracleGateCode.extQuery as t].map (DualOracleGateCode.shift 0)))
                (embedState emb u φ) := by rw [hsh]
          _ = embedState emb u
                (Circuit.eval (DualOracleGateCode.toCircuit w O []
                  [DualOracleGateCode.extQuery as t]) φ) := by
              rw [DualOracleGateCode.eval_toCircuit_map_shift (show 0 + w ≤ 2 * w + 1 by omega)
                  O [] (fun g' hg' => by obtain rfl := List.mem_singleton.mp hg'; exact hc),
                Circuit.eval_mapWires_embedState]
          _ = embedState emb u
                (Circuit.eval (DualOracleGateCode.toCircuit w O (indicatorBits N S)
                  [DualOracleGateCode.extQuery as t]) φ) := by rw [hpf]
      | proofQuery as t =>
        have hlen : as.length ≤ w := length_le_of_wellFormed_proofQuery hc
        have ht : t < w := hc.2 t (List.mem_cons_self ..)
        have ht_not : t ∉ as := (List.nodup_cons.mp hc.1).1
        have haddr : ∀ a ∈ as, a < w := fun a ha => hc.2 a (List.mem_cons_of_mem _ ha)
        have hcl : GateCode.IsClassical (2 * w + 1) (compileSparseProofQuery as t w S) :=
          isClassical_compileSparseProofQuery (by omega) (Or.inl ht)
            (fun a ha => by have := haddr a ha; omega) (fun a ha => Or.inl (haddr a ha)) (by omega)
        dsimp only [compileSparseGate]
        rw [DualOracleGateCode.toCircuit_map_elem,
          DualOracleGateCode.toCircuit_singleton_proofQuery O (indicatorBits N S) as t hc]
        have hphi : φ = ∑ z : Fin w → Bool, φ.ofLp z • ket z := by
          ext z; simp [ket_apply]
        conv_lhs => rw [hphi]
        conv_rhs => rw [hphi]
        simp only [map_sum, map_smul]
        refine sum_congr rfl fun z _ => ?_
        congr 1
        rw [embedState_ket, Circuit.eval_ofCodes_ket hcl, Circuit.eval_cons, Circuit.eval_nil,
          DualOracleGateCode.eval_xorQuery_wireEmb_ket as t hc
            (fun l => (indicatorBits N S).getD (binaryValue l) false),
          embedState_ket]
        congr 1
        apply funext_readBit; intro p
        have hzero : ∀ j ≤ as.length, readBit (glue emb z u) (w + j) = false := fun j _ => by
          rw [GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
            simp only [emb, blockEmb_apply_val]; omega]
          exact hu (w + j) (by omega)
        rw [readBit_classicalRun_compileSparseProofQuery hSnd (by omega) ht_not (Or.inl ht)
          (fun a ha => by have := haddr a ha; omega) (fun a ha => Or.inl (haddr a ha)) (by omega)
          (glue emb z u) hzero p]
        have haddr_eq : as.map (readBit (glue emb z u)) = as.map (readBit z) := by
          refine List.map_congr_left fun a ha => ?_
          have haw : a < w := haddr a ha
          have hpos : a = ((emb ⟨a, haw⟩ : Fin (2 * w + 1)) : ℕ) := by
            simp [emb, blockEmb_apply_val]
          conv_lhs => rw [hpos]
          rw [readBit_fin, glue_apply_emb, readBit_of_lt z haw]
        by_cases hp : p < w
        · have hpos : p = ((emb ⟨p, hp⟩ : Fin (2 * w + 1)) : ℕ) := by
            simp [emb, blockEmb_apply_val]
          conv_rhs => rw [hpos]
          rw [readBit_fin, glue_apply_emb]
          by_cases hpt : p = t
          · subst hpt
            have hfin : (⟨p, hp⟩ : Fin w) = ⟨p, hc.2 p (List.mem_cons_self ..)⟩ := rfl
            rw [ite_eq_left rfl, hfin, Function.update_self, haddr_eq,
              getD_indicatorBits hSlt]
            conv_lhs => rw [hpos]
            rw [readBit_fin, glue_apply_emb]
          · have hne : (⟨p, hp⟩ : Fin w) ≠ ⟨t, hc.2 t (List.mem_cons_self ..)⟩ :=
              fun h => hpt (congrArg Fin.val h)
            rw [ite_eq_right hpt, Function.update_of_ne hne]
            conv_lhs => rw [hpos]
            rw [readBit_fin, glue_apply_emb]
        · rw [ite_eq_right (by omega),
            GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
              simp only [emb, blockEmb_apply_val]; omega,
            GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
              simp only [emb, blockEmb_apply_val]; omega]
    rw [hstep]
    exact ih hcs' _

/-! ### Heterogeneous Disjoint-Block Tensor Product Lemma -/

/-- **Heterogeneous disjoint-block tensor product**: circuits running on pairwise disjoint
embeddings `L : List ((Fin m ↪ Fin N) × Circuit m)` act independently as a tensor product, with
each matrix entry equal to the product of the corresponding block entries when the basis strings
agree off all blocks. -/
theorem matrix_flatMap_mapWires_hetero {m N : ℕ} (L : List ((Fin m ↪ Fin N) × Circuit m))
    (hL : L.Pairwise fun p q => ∀ i i', p.1 i ≠ q.1 i') (y x : Fin N → Bool) :
    (Circuit.matrix (L.flatMap fun p => Circuit.mapWires p.1 p.2) : Matrix _ _ ℂ) y x =
      if ∀ j, (∀ p ∈ L, ∀ i, p.1 i ≠ j) → y j = x j then
        (L.map fun p => (Circuit.matrix p.2 : Matrix _ _ ℂ) (y ∘ p.1) (x ∘ p.1)).prod
      else 0 := by
  induction L generalizing y x with
  | nil =>
    simp [OneMemClass.coe_one, Matrix.one_apply, funext_iff]
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := List.pairwise_cons.mp hL
    rw [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [ih hL, Circuit.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    let z₀ (j : Fin N) : Bool := if ∃ i, p.1 i = j then y j else x j
    have hdisj (q : (Fin m ↪ Fin N) × Circuit m) (hq : q ∈ L) (i i' : Fin m) :
        q.1 i ≠ p.1 i' :=
      fun h => hp q hq i' i h.symm
    rw [sum_eq_single z₀]
    · have hz₀p : z₀ ∘ p.1 = y ∘ p.1 := funext fun i => ite_eq_left ⟨i, rfl⟩
      have hz₀x : AgreeOff p.1 z₀ x := fun j hj => ite_eq_right (by simpa using hj)
      have hcond : (∀ j, (∀ q ∈ L, ∀ i, q.1 i ≠ j) → y j = z₀ j) ↔
          ∀ j, (∀ q ∈ p :: L, ∀ i, q.1 i ≠ j) → y j = x j :=
        ⟨fun h j hj => (h j fun q hq => hj q (List.mem_cons_of_mem _ hq)).trans
            (ite_eq_right fun ⟨i, hi⟩ => hj p List.mem_cons_self i hi),
          fun h j hj => by
            by_cases hj' : ∃ i, p.1 i = j
            · exact (ite_eq_left hj').symm
            · exact (h j (List.forall_mem_cons.mpr ⟨forall_not_of_not_exists hj', hj⟩)).trans
                (ite_eq_right hj').symm⟩
      simp only [hz₀x, true_and, hcond, hz₀p, List.map_cons, List.prod_cons]
      split_ifs
      · have hz₀L (q : (Fin m ↪ Fin N) × Circuit m) (hq : q ∈ L) : z₀ ∘ q.1 = x ∘ q.1 :=
          funext fun i => ite_eq_right fun ⟨i', hi'⟩ => hdisj q hq i i' hi'.symm
        rw [List.map_congr_left fun q hq => by rw [hz₀L q hq], mul_comm]
      · rfl
    · intro z _ hz
      refine ite_eq_right fun ⟨h₁, h₂⟩ => hz (funext fun j => ?_)
      by_cases hj : ∃ i, p.1 i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (h₂ (p.1 i) fun q hq i' => hdisj q hq i' i).symm.trans (ite_eq_left ⟨i, rfl⟩).symm
      · exact (h₁ j (forall_not_of_not_exists hj)).trans (ite_eq_right hj).symm
    · exact fun h => absurd (mem_univ _) h

end Papers.arxiv_2411_00946
