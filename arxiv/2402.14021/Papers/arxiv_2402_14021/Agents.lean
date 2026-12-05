module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhimanyu Pallavi Sudhir, Long Tran-Thanh,
   "Betting on what is neither verifiable nor falsifiable", arXiv:2402.14021,
   https://arxiv.org/abs/2402.14021. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2402_14021.Correspondence
public import Papers.arxiv_2402_14021.Demand
public import Papers.arxiv_2402_14021.Sentences

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Labeled Partitions, Empirical Reality, and Polynomial-Time Market Agents

Constructs the remaining domain carriers for Definition 2.2 (`def:vfmarket`) of
*Betting on what is neither verifiable nor falsifiable* (`arXiv:2402.14021`):

1. **Labeled inventory partitions (`LabeledSegment`, `LabeledPartition`)**: finite lists of
   nonnegative labeled intervals supporting `totalLen`, `preimageLen`, `prefixLabels`,
   prefix-free agent tags `agentPrefix`, and `slice` (`takeLen`/`dropLen`), with exact
   partition-sum telescoping (`sum_preimageLen_slice_range`) for opponent matchups
   (Figure 3, `fig:matchup`).
2. **Empirical reality (`EmpiricalReality env`)**: monotone, complete, negation-consistent,
   sound resolution processes on `Δ₀`, together with `canonicalEmpiricalReality env`.
3. **Polynomial-time agents (`AgentCore`, `IsPolyTimeAgent`, `PolyTimeAgentCore`)**: genuine
   multi-tape Turing machine polynomial-time agents (`CslibFrontier`), proved both `Countable`
   (via `Turing.MultiTapeTM.countable_setOf_isComputable`) and `Infinite`, yielding a genuine
   bijection `ℕ ≃ PolyTimeAgentCore`, plus explicit polytime agents (`trivialAgent`,
   `passiveBuyer`, `buyOnlyAgent`, `buySellAgent`, `buyPlayAgent`, `correspAgent`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

open Turing.MultiTapeTM

/-! ### Part 1: Labeled Inventory Partitions -/

/-- One interval segment of length `len ≥ 0` carrying an optional string label. -/
@[ext]
structure LabeledSegment where
  /-- Nonnegative rational length of the interval segment. -/
  len : ℚ
  /-- Optional string label carried by the segment (`none` for unlabeled). -/
  label : Option String
  len_nonneg : 0 ≤ len
  deriving DecidableEq

/-- A labeled partition of `[0, totalLen)` represented as a finite list of segments. -/
abbrev LabeledPartition := List LabeledSegment

/-- Total length of a labeled partition. -/
def LabeledPartition.totalLen (L : LabeledPartition) : ℚ :=
  (L.map LabeledSegment.len).sum

/-- Total length of segments carrying label `some l`. -/
def LabeledPartition.preimageLen (L : LabeledPartition) (l : String) : ℚ :=
  ((L.filter (fun s => decide (s.label = some l))).map LabeledSegment.len).sum

/-- Prepend a prefix string `pfx` to every present label in `L`. -/
def LabeledPartition.prefixLabels (pfx : String) (L : LabeledPartition) : LabeledPartition :=
  L.map (fun s => ⟨s.len, s.label.map (pfx ++ ·), s.len_nonneg⟩)

/-- Drop the initial prefix of length `d` from `L`. -/
def LabeledPartition.dropLen : LabeledPartition → ℚ → LabeledPartition
  | [], _ => []
  | s :: rest, d =>
    if _ : d ≤ 0 then s :: rest
    else if _ : s.len ≤ d then dropLen rest (d - s.len)
    else ⟨s.len - d, s.label, by linarith⟩ :: rest

/-- Take the initial prefix of length `d` from `L`. -/
def LabeledPartition.takeLen : LabeledPartition → ℚ → LabeledPartition
  | [], _ => []
  | s :: rest, d =>
    if _ : d ≤ 0 then []
    else if _ : s.len ≤ d then s :: takeLen rest (d - s.len)
    else [⟨d, s.label, by linarith⟩]

/-- Slice `L` to the sub-interval `[lo, hi)`. -/
def LabeledPartition.slice (L : LabeledPartition) (lo hi : ℚ) : LabeledPartition :=
  (L.dropLen lo).takeLen (hi - lo)

theorem LabeledPartition.totalLen_nonneg (L : LabeledPartition) : 0 ≤ L.totalLen := by
  induction L with
  | nil => simp [totalLen]
  | cons s rest ih =>
    simp only [totalLen, List.map_cons, List.sum_cons]
    exact add_nonneg s.len_nonneg ih

theorem LabeledPartition.preimageLen_nonneg (L : LabeledPartition) (l : String) :
    0 ≤ L.preimageLen l := by
  induction L with
  | nil => simp [preimageLen]
  | cons s rest ih =>
    unfold preimageLen at ih ⊢
    by_cases h : s.label = some l
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      exact add_nonneg s.len_nonneg ih
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem LabeledPartition.totalLen_append (L₁ L₂ : LabeledPartition) :
    (L₁ ++ L₂).totalLen = L₁.totalLen + L₂.totalLen := by
  simp [totalLen]

theorem LabeledPartition.preimageLen_append (L₁ L₂ : LabeledPartition) (l : String) :
    (L₁ ++ L₂).preimageLen l = L₁.preimageLen l + L₂.preimageLen l := by
  simp [preimageLen, List.filter_append]

theorem LabeledPartition.totalLen_prefixLabels (pfx : String) (L : LabeledPartition) :
    (L.prefixLabels pfx).totalLen = L.totalLen := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    simp only [prefixLabels, totalLen, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem LabeledPartition.totalLen_takeLen (L : LabeledPartition) {d : ℚ} (hd : 0 ≤ d) :
    (L.takeLen d).totalLen = min d L.totalLen := by
  induction L generalizing d with
  | nil =>
    simp [takeLen, totalLen, hd]
  | cons s rest ih =>
    unfold takeLen
    by_cases h0 : d ≤ 0
    · have hdeq : d = 0 := le_antisymm h0 hd
      subst hdeq
      have hnn := LabeledPartition.totalLen_nonneg (s :: rest)
      simp only [le_refl, ↓reduceDIte, totalLen, List.map_nil, List.sum_nil]
      exact (min_eq_left hnn).symm
    · by_cases hs : s.len ≤ d
      · simp only [h0, hs, ↓reduceDIte, totalLen, List.map_cons, List.sum_cons]
        have hih := ih (sub_nonneg.mpr hs)
        unfold totalLen at hih
        rw [hih]
        by_cases hcmp : d - s.len ≤ (rest.map LabeledSegment.len).sum
        · rw [min_eq_left hcmp, min_eq_left (by linarith)]; ring
        · rw [min_eq_right (le_of_not_ge hcmp), min_eq_right (by linarith)]
      · simp only [h0, hs, ↓reduceDIte, totalLen, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        have hnn := LabeledPartition.totalLen_nonneg rest
        unfold totalLen at hnn
        rw [min_eq_left (by linarith)]

theorem LabeledPartition.preimageLen_take_add_drop (L : LabeledPartition) (d : ℚ) (l : String) :
    (L.takeLen d).preimageLen l + (L.dropLen d).preimageLen l = L.preimageLen l := by
  induction L generalizing d with
  | nil => simp [takeLen, dropLen, preimageLen]
  | cons s rest ih =>
    unfold takeLen dropLen
    by_cases h0 : d ≤ 0
    · simp [h0, preimageLen]
    · by_cases hs : s.len ≤ d
      · simp only [h0, hs, ↓reduceDIte]
        unfold preimageLen at ih ⊢
        by_cases hl : s.label = some l
        · simp only [List.filter_cons, hl, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          linarith [ih (d - s.len)]
        · simp only [List.filter_cons, hl, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih (d - s.len)
      · simp only [h0, hs, ↓reduceDIte]
        unfold preimageLen
        by_cases hl : s.label = some l
        · simp only [List.filter_cons, List.filter_nil, hl, decide_true, ↓reduceIte,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          ring
        · simp only [List.filter_cons, List.filter_nil, hl, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.map_nil, List.sum_nil, zero_add]

theorem LabeledPartition.dropLen_zero (L : LabeledPartition) : L.dropLen 0 = L := by
  cases L <;> simp [dropLen]

theorem LabeledPartition.dropLen_dropLen (L : LabeledPartition) {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (L.dropLen a).dropLen b = L.dropLen (a + b) := by
  induction L generalizing a b with
  | nil => simp [dropLen]
  | cons s rest ih =>
    by_cases ha0 : a ≤ 0
    · have haeq : a = 0 := le_antisymm ha0 ha
      subst haeq
      simp [dropLen_zero]
    · have ha_pos : 0 < a := lt_of_not_ge ha0
      have hab_pos : ¬ a + b ≤ 0 := by linarith
      by_cases hsa : s.len ≤ a
      · have hsab : s.len ≤ a + b := by linarith
        simp only [dropLen, ha0, hsa, hab_pos, hsab, ↓reduceDIte]
        rw [ih (sub_nonneg.mpr hsa) hb]
        congr 1; ring
      · simp only [dropLen, ha0, hsa, hab_pos, ↓reduceDIte]
        by_cases hb0 : b ≤ 0
        · have hbeq : b = 0 := le_antisymm hb0 hb
          subst hbeq
          simp only [add_zero, hsa, hb0, ↓reduceDIte]
        · by_cases hsab : s.len - a ≤ b
          · have hsab' : s.len ≤ a + b := by linarith
            simp only [hb0, hsab, hsab', ↓reduceDIte]
            congr 1; ring
          · have hsab' : ¬ s.len ≤ a + b := by linarith
            simp only [hb0, hsab, hsab', ↓reduceDIte]
            congr 1; ext <;> simp; ring

theorem LabeledPartition.totalLen_dropLen (L : LabeledPartition) {d : ℚ} (hd : 0 ≤ d) :
    (L.dropLen d).totalLen = max 0 (L.totalLen - d) := by
  induction L generalizing d with
  | nil => simp [dropLen, totalLen, hd]
  | cons s rest ih =>
    unfold dropLen
    by_cases h0 : d ≤ 0
    · have hdeq : d = 0 := le_antisymm h0 hd
      subst hdeq
      have hnn := LabeledPartition.totalLen_nonneg (s :: rest)
      simp [sub_zero, max_eq_right hnn]
    · by_cases hs : s.len ≤ d
      · simp only [h0, hs, ↓reduceDIte]
        rw [ih (sub_nonneg.mpr hs)]
        simp only [totalLen, List.map_cons, List.sum_cons]
        congr 1; ring
      · simp only [h0, hs, ↓reduceDIte, totalLen, List.map_cons, List.sum_cons]
        have hnn := LabeledPartition.totalLen_nonneg rest
        unfold totalLen at hnn
        rw [max_eq_right (by linarith)]
        ring

theorem LabeledPartition.sum_preimageLen_le_totalLen (L : LabeledPartition) (S : Finset String) :
    ∑ l ∈ S, L.preimageLen l ≤ L.totalLen := by
  induction L with
  | nil => simp [preimageLen, totalLen]
  | cons s rest ih =>
    have hstep : ∀ l, LabeledPartition.preimageLen (s :: rest) l =
        (if s.label = some l then s.len else 0) + LabeledPartition.preimageLen rest l := by
      intro l
      unfold preimageLen
      by_cases hl : s.label = some l
      · simp [hl]
      · simp [hl]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hind : ∑ l ∈ S, (if s.label = some l then s.len else 0) ≤ s.len := by
      cases hlbl : s.label with
      | none => simp [s.len_nonneg]
      | some w =>
        have : ∀ l, (some w = some l) ↔ l = w := fun l => by
          constructor <;> intro h
          · exact (Option.some.inj h).symm
          · rw [h]
        simp_rw [this]
        by_cases hw : w ∈ S
        · rw [Finset.sum_ite_eq' S w (fun _ => s.len)]; simp only [hw, ↓reduceIte, le_rfl]
        · rw [Finset.sum_ite_eq' S w (fun _ => s.len)]
          simp only [hw, ↓reduceIte]
          exact s.len_nonneg
    unfold totalLen at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem LabeledPartition.preimageLen_le_totalLen (L : LabeledPartition) (l : String) :
    L.preimageLen l ≤ L.totalLen := by
  simpa using L.sum_preimageLen_le_totalLen {l}

theorem LabeledPartition.preimageLen_dropLen_eq_zero (L : LabeledPartition) {d : ℚ}
    (hd : L.totalLen ≤ d) (l : String) :
    (L.dropLen d).preimageLen l = 0 := by
  have hd0 : 0 ≤ d := le_trans L.totalLen_nonneg hd
  have h1 := (L.dropLen d).preimageLen_nonneg l
  have h2 := (L.dropLen d).preimageLen_le_totalLen l
  rw [L.totalLen_dropLen hd0, max_eq_left (by linarith)] at h2
  linarith

/-- Telescoping partition-sum identity for Figure 3 (`fig:matchup`) opponent slicing:
if `f 0, ..., f (n - 1) ≥ 0` sum to `L.totalLen`, then slicing `L` at the cumulative offsets
`∑_{i < k} f i` partitions `L.preimageLen l` exactly across `k < n`. -/
theorem LabeledPartition.sum_preimageLen_slice_range (L : LabeledPartition) (n : ℕ)
    (f : ℕ → ℚ) (hf : ∀ k, 0 ≤ f k) (hsum : ∑ k ∈ Finset.range n, f k = L.totalLen)
    (l : String) :
    ∑ k ∈ Finset.range n,
      (L.slice (∑ i ∈ Finset.range k, f i) (∑ i ∈ Finset.range (k + 1), f i)).preimageLen l =
    L.preimageLen l := by
  have htele : ∀ m : ℕ,
      ∑ k ∈ Finset.range m,
        (L.slice (∑ i ∈ Finset.range k, f i) (∑ i ∈ Finset.range (k + 1), f i)).preimageLen l +
      (L.dropLen (∑ i ∈ Finset.range m, f i)).preimageLen l =
      L.preimageLen l := by
    intro m
    induction m with
    | zero => simp [dropLen_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hlo : 0 ≤ ∑ i ∈ Finset.range m, f i := Finset.sum_nonneg fun i _ => hf i
      have hdiff : ∑ i ∈ Finset.range (m + 1), f i - ∑ i ∈ Finset.range m, f i = f m := by
        rw [Finset.sum_range_succ]; ring
      have hdrop : L.dropLen (∑ i ∈ Finset.range (m + 1), f i) =
          (L.dropLen (∑ i ∈ Finset.range m, f i)).dropLen (f m) := by
        rw [Finset.sum_range_succ, L.dropLen_dropLen hlo (hf m)]
      unfold slice
      rw [hdiff, hdrop, preimageLen_take_add_drop]
      exact ih
  have hn := htele n
  rw [hsum, L.preimageLen_dropLen_eq_zero le_rfl, add_zero] at hn
  exact hn

theorem LabeledPartition.totalLen_slice_le (L : LabeledPartition) {lo hi : ℚ} (h : lo ≤ hi) :
    (L.slice lo hi).totalLen ≤ hi - lo := by
  unfold slice
  rw [totalLen_takeLen _ (sub_nonneg.mpr h)]
  exact min_le_left _ _

/-- Prefix-free string tag `⟨k⟩` for agent index `k` (`"a...a:"`). -/
def agentPrefix (k : ℕ) : String :=
  String.ofList (List.replicate k 'a' ++ [':'])

theorem agentPrefix_eq (k : ℕ) :
    agentPrefix k = String.ofList (List.replicate k 'a' ++ [':']) := by rfl

private theorem replicate_colon_inj :
    ∀ {k₁ k₂ : ℕ} {xs₁ xs₂ : List Char},
      List.replicate k₁ 'a' ++ ':' :: xs₁ = List.replicate k₂ 'a' ++ ':' :: xs₂ →
      k₁ = k₂ ∧ xs₁ = xs₂
  | 0, 0, _, _, h => by simpa using h
  | 0, _ + 1, _, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | _ + 1, 0, _, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | k₁ + 1, k₂ + 1, xs₁, xs₂, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hk, hxs⟩ := replicate_colon_inj h
    exact ⟨congrArg Nat.succ hk, hxs⟩

theorem agentPrefix_append_inj {k₁ k₂ : ℕ} {l₁ l₂ : String}
    (h : agentPrefix k₁ ++ l₁ = agentPrefix k₂ ++ l₂) :
    k₁ = k₂ ∧ l₁ = l₂ := by
  have hl : (agentPrefix k₁ ++ l₁).toList = (agentPrefix k₂ ++ l₂).toList :=
    congrArg String.toList h
  simp only [String.toList_append, agentPrefix, String.toList_ofList,
    List.append_assoc, List.singleton_append] at hl
  obtain ⟨hk, hxs⟩ := replicate_colon_inj hl
  exact ⟨hk, String.ext_iff.mpr (by simpa [String.toList] using hxs)⟩

theorem LabeledPartition.preimageLen_prefixLabels_same (k : ℕ) (L : LabeledPartition)
    (l : String) :
    (L.prefixLabels (agentPrefix k)).preimageLen (agentPrefix k ++ l) = L.preimageLen l := by
  induction L with
  | nil => simp [prefixLabels, preimageLen]
  | cons s rest ih =>
    unfold prefixLabels preimageLen at ih ⊢
    cases hs : s.label with
    | none => simp [hs, ih]
    | some w =>
      have hiff : agentPrefix k ++ w = agentPrefix k ++ l ↔ w = l :=
        ⟨fun h => (agentPrefix_append_inj h).2, fun h => by rw [h]⟩
      by_cases hw : w = l
      · simp [hs, hw, ih]
      · have hne : agentPrefix k ++ w ≠ agentPrefix k ++ l := mt hiff.mp hw
        simp [hs, hw, hne, ih]

theorem LabeledPartition.preimageLen_prefixLabels_ne {j k : ℕ} (hjk : j ≠ k)
    (L : LabeledPartition) (l : String) :
    (L.prefixLabels (agentPrefix k)).preimageLen (agentPrefix j ++ l) = 0 := by
  induction L with
  | nil => simp [prefixLabels, preimageLen]
  | cons s rest ih =>
    unfold prefixLabels preimageLen at ih ⊢
    cases hs : s.label with
    | none => simp [hs, ih]
    | some w =>
      have hne : agentPrefix k ++ w ≠ agentPrefix j ++ l := fun h =>
        hjk (agentPrefix_append_inj h).1.symm
      simp [hs, hne, ih]

/-- Aggregate concatenation `μ^#` of the first `n` agents' labeled partitions. -/
def concatLabeled (n : ℕ) (f : ℕ → LabeledPartition) : LabeledPartition :=
  (List.range n).flatMap (fun k => (f k).prefixLabels (agentPrefix k))

theorem totalLen_concatLabeled (n : ℕ) (f : ℕ → LabeledPartition) :
    (concatLabeled n f).totalLen = ∑ k ∈ Finset.range n, (f k).totalLen := by
  induction n with
  | zero => simp [concatLabeled, LabeledPartition.totalLen]
  | succ n ih =>
    rw [concatLabeled, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      LabeledPartition.totalLen_append, LabeledPartition.totalLen_prefixLabels,
      Finset.sum_range_succ]
    exact congrArg (· + (f n).totalLen) ih

theorem preimageLen_concatLabeled (n : ℕ) (f : ℕ → LabeledPartition) (k : ℕ) (l : String) :
    (concatLabeled n f).preimageLen (agentPrefix k ++ l) =
      if k < n then (f k).preimageLen l else 0 := by
  induction n with
  | zero => simp [concatLabeled, LabeledPartition.preimageLen]
  | succ n ih =>
    rw [concatLabeled, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      LabeledPartition.preimageLen_append]
    change (concatLabeled n f).preimageLen (agentPrefix k ++ l) +
        ((f n).prefixLabels (agentPrefix n)).preimageLen (agentPrefix k ++ l) = _
    rw [ih]
    by_cases hkn : k = n
    · subst hkn
      simp [LabeledPartition.preimageLen_prefixLabels_same]
    · rw [LabeledPartition.preimageLen_prefixLabels_ne hkn, add_zero]
      by_cases hlt : k < n
      · have hlt' : k < n + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hlt' : ¬ k < n + 1 := by omega
        simp [hlt, hlt']

/-! ### Part 2: Empirical Reality (`ξ` in `def:vfmarket`) -/

/-- An empirical reality process `ξ : ℕ → Sentence → Option Bool` (`def:vfmarket`, line 460)
resolving every `Δ₀` sentence monotonically, completely, negation-consistently, and soundly
with respect to atomic environment `env`. -/
structure EmpiricalReality (env : ℕ → ℕ → Bool) where
  /-- Resolution oracle `ξ(t, P)` returning `some b` once `Δ₀` sentence `P` is resolved. -/
  resolve : ℕ → Sentence → Option Bool
  delta0_only : ∀ t P b, resolve t P = some b → P.IsDelta0
  mono : ∀ {s t P b}, s ≤ t → resolve s P = some b → resolve t P = some b
  complete : ∀ P, P.IsDelta0 → ∃ t b, resolve t P = some b
  neg_consistent : ∀ t P, resolve t P.neg = (resolve t P).map (!·)
  sound : ∀ t P b, resolve t P = some b → (evalSentence env P ↔ b = true)

/-- Canonical empirical reality resolving every `Δ₀` sentence immediately according to `env`. -/
def canonicalEmpiricalReality (env : ℕ → ℕ → Bool) : EmpiricalReality env where
  resolve := fun _ P =>
    match P with
    | .delta0 φ => some (evalQF env (fun _ => 0) φ)
    | .quant _ _ _ => none
  delta0_only := fun _ P _ h => by
    cases P with
    | delta0 _ => trivial
    | quant _ _ _ => simp at h
  mono := fun _ h => h
  complete := fun P hP => by
    cases P with
    | delta0 φ => exact ⟨0, evalQF env (fun _ => 0) φ, rfl⟩
    | quant _ _ _ => cases hP
  neg_consistent := fun _ P => by
    cases P with
    | delta0 φ =>
      simp only [Sentence.neg_delta0, Option.map_some, Option.some.injEq]
      exact evalQF_neg env (fun _ => 0) φ
    | quant pol r body =>
      simp only [Sentence.neg_quant, Option.map_none]
  sound := fun _ P b h => by
    cases P with
    | delta0 φ =>
      have hb : evalQF env (fun _ => 0) φ = b := Option.some.inj h
      rw [← hb]
      exact evalSentence_delta0_iff env φ
    | quant _ _ _ => simp at h

/-! ### Part 3: Inventories, Canonical Encodings, and Poly-Time Agents -/

/-- Agent or market inventory `Prop →₀ ℚ` (finitely supported rational holdings). -/
abbrev Inventory := Sentence →₀ ℚ

/-- Agent trader output `Prop →₀ DemandSchedule` (finitely supported demand schedules). -/
abbrev DemandMap := Sentence →₀ DemandSchedule

/-- Canonical sorted association list of a finitely supported map on `Sentence`. -/
def sortedPairs {α : Type*} [Zero α] (f : Sentence →₀ α) : List (Sentence × α) :=
  ((f.support.image encodeSentence).sort (· ≤ ·)).map
    (fun n => (decodeSentence n, f (decodeSentence n)))

theorem mem_sortedPairs_iff {α : Type*} [Zero α] (f : Sentence →₀ α)
    (P : Sentence) (a : α) :
    (P, a) ∈ sortedPairs f ↔ P ∈ f.support ∧ f P = a := by
  unfold sortedPairs
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨n, ⟨Q, hQ, rfl⟩, hP, ha⟩
    rw [decodeSentence_encode] at hP ha
    subst hP
    exact ⟨hQ, ha⟩
  · rintro ⟨hP, ha⟩
    exact ⟨encodeSentence P, ⟨P, hP, rfl⟩, decodeSentence_encode P,
      by rw [decodeSentence_encode, ha]⟩

theorem sortedPairs_injective {α : Type*} [Zero α] :
    Function.Injective (sortedPairs (α := α)) := by
  intro f g h
  ext P
  by_cases hf : P ∈ f.support
  · have hmem : (P, f P) ∈ sortedPairs g := h ▸ (mem_sortedPairs_iff f P (f P)).mpr ⟨hf, rfl⟩
    exact ((mem_sortedPairs_iff g P (f P)).mp hmem).2.symm
  · by_cases hg : P ∈ g.support
    · have hmem : (P, g P) ∈ sortedPairs f := h.symm ▸ (mem_sortedPairs_iff g P (g P)).mpr ⟨hg, rfl⟩
      exact ((mem_sortedPairs_iff f P (g P)).mp hmem).2
    · rw [Finsupp.notMem_support_iff.mp hf, Finsupp.notMem_support_iff.mp hg]

theorem sortedPairs_find?_eq {α : Type*} [Zero α] (f : Sentence →₀ α)
    (P : Sentence) :
    (((sortedPairs f).find? (fun x => decide (x.1 = P))).map Prod.snd).getD 0 = f P := by
  cases hfind : (sortedPairs f).find? (fun x => decide (x.1 = P)) with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    by_contra hne
    have hmem : (P, f P) ∈ sortedPairs f :=
      (mem_sortedPairs_iff f P (f P)).mpr ⟨Finsupp.mem_support_iff.mpr (Ne.symm hne), rfl⟩
    have hno := List.find?_eq_none.mp hfind (P, f P) hmem
    simp at hno
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    have hmem : x ∈ sortedPairs f := List.mem_of_find?_eq_some hfind
    have hpred : decide (x.1 = P) = true := List.find?_some (a := x) hfind
    have hx1 : x.1 = P := of_decide_eq_true hpred
    have hspec := (mem_sortedPairs_iff f x.1 x.2).mp (by rwa [Prod.mk.eta])
    rw [← hx1, hspec.2]

theorem sortedPairs_single {α : Type*} [Zero α] [DecidableEq α] (P : Sentence) (a : α) :
    sortedPairs (Finsupp.single P a) = if a = 0 then [] else [(P, a)] := by
  by_cases ha : a = 0
  · subst ha
    simp [sortedPairs]
  · simp only [ha, ↓reduceIte, sortedPairs]
    have hsupp : (Finsupp.single P a).support = {P} := by
      simp [Finsupp.support_single, ha]
    rw [hsupp, Finset.image_singleton, Finset.sort_singleton]
    simp [decodeSentence_encode]

/-- Bit-word encoding of `DemandSchedule` via its knot list. -/
def encDemandSchedule : DemandSchedule ↪ List Bool :=
  (⟨DemandSchedule.knots, fun _ _ h => DemandSchedule.ext h⟩ :
    DemandSchedule ↪ List (ℚ × ℚ)).trans (encList (encPair encRat encRat))

theorem encDemandSchedule_apply (d : DemandSchedule) :
    encDemandSchedule d = encList (encPair encRat encRat) d.knots := by rfl

/-- Bit-word encoding of `LabeledSegment`. -/
def encLabeledSegment : LabeledSegment ↪ List Bool :=
  (⟨fun s => (s.len, s.label), fun a b h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact LabeledSegment.ext h1 h2⟩ : LabeledSegment ↪ ℚ × Option String).trans
    (encPair encRat (encOption encString))

/-- Bit-word encoding of `LabeledPartition`. -/
def encLabeledPartition : LabeledPartition ↪ List Bool :=
  encList encLabeledSegment

theorem encLabeledSegment_apply (s : LabeledSegment) :
    encLabeledSegment s = encPair encRat (encOption encString) (s.len, s.label) := by rfl

theorem encLabeledPartition_nil :
    encLabeledPartition [] = encList (encPair encRat (encOption encString)) [] := by rfl

theorem encLabeledPartition_singleton (s : LabeledSegment) :
    encLabeledPartition [s] =
      encList (encPair encRat (encOption encString)) [(s.len, s.label)] := by
  simp only [encLabeledPartition, encList_cons, encList_nil, encLabeledSegment_apply]

/-- Bit-word encoding of `Inventory := Sentence →₀ ℚ`. -/
def encInventory : Inventory ↪ List Bool :=
  (⟨sortedPairs, sortedPairs_injective⟩ : Inventory ↪ List (Sentence × ℚ)).trans
    (encList (encPair encSentence encRat))

/-- Bit-word encoding of `DemandMap := Sentence →₀ DemandSchedule`. -/
def encDemandMap : DemandMap ↪ List Bool :=
  (⟨sortedPairs, sortedPairs_injective⟩ : DemandMap ↪ List (Sentence × DemandSchedule)).trans
    (encList (encPair encSentence encDemandSchedule))

/-- Functional core `(trader, player, labeler)` (`tpler` in `def:vfmarket`, line 461) of an agent,
prior to attaching an endowment and birthday. -/
@[ext]
structure AgentCore where
  /-- Round-`t` demand schedule map submitted given current inventory `inv`. -/
  trader : ℕ → Inventory → DemandMap
  /-- Round-`t` VF-game move output `Option (Finset ℕ)` on `(P, label)` (`none` = pass). -/
  player : ℕ → Sentence → String → Option (Finset ℕ)
  /-- Round-`t` labeled partition of the agent's holdings of sentence `P`. -/
  labeler : ℕ → Inventory → Sentence → LabeledPartition
  player_finite_support : ∀ t, ∃ S : Finset (Sentence × String),
    ∀ P l, (player t P l).isSome → (P, l) ∈ S
  labeler_len : ∀ t inv P, (∀ Q, 0 ≤ inv Q) → (labeler t inv P).totalLen = inv P

/-- Genuine polynomial-time computability of an `AgentCore` (multi-tape Turing machine,
time `t` encoded in unary `encUnary`). -/
def IsPolyTimeAgent (a : AgentCore) : Prop :=
  ComputableInPolyTime (fun x : ℕ × Inventory => a.trader x.1 x.2)
    (encPair encUnary encInventory) encDemandMap ∧
  ComputableInPolyTime (fun x : ℕ × Sentence × String => a.player x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encSentence encString)) (encOption encFinsetNat) ∧
  ComputableInPolyTime (fun x : ℕ × Inventory × Sentence => a.labeler x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encInventory encSentence)) encLabeledPartition

/-- The subtype of polynomial-time agent cores (`tpler` in `def:vfmarket`). -/
abbrev PolyTimeAgentCore := { a : AgentCore // IsPolyTimeAgent a }

/-- `PolyTimeAgentCore` is countable (via `Turing.MultiTapeTM.countable_setOf_isComputable`). -/
theorem countable_polyTimeAgentCore : Countable PolyTimeAgentCore := by
  let S₁ := { f : ℕ × Inventory → DemandMap |
    IsComputable f (encPair encUnary encInventory) encDemandMap }
  let S₂ := { f : ℕ × Sentence × String → Option (Finset ℕ) |
    IsComputable f (encPair encUnary (encPair encSentence encString)) (encOption encFinsetNat) }
  let S₃ := { f : ℕ × Inventory × Sentence → LabeledPartition |
    IsComputable f (encPair encUnary (encPair encInventory encSentence)) encLabeledPartition }
  have : Countable S₁ :=
    Set.countable_coe_iff.mpr (countable_setOf_isComputable _ _)
  have : Countable S₂ :=
    Set.countable_coe_iff.mpr (countable_setOf_isComputable _ _)
  have : Countable S₃ :=
    Set.countable_coe_iff.mpr (countable_setOf_isComputable _ _)
  let emb : PolyTimeAgentCore → S₁ × S₂ × S₃ := fun a =>
    (⟨fun x => a.1.trader x.1 x.2, a.2.1.isComputable⟩,
     ⟨fun x => a.1.player x.1 x.2.1 x.2.2, a.2.2.1.isComputable⟩,
     ⟨fun x => a.1.labeler x.1 x.2.1 x.2.2, a.2.2.2.isComputable⟩)
  have hinj : Function.Injective emb := by
    intro a b h
    have h1 : (fun x : ℕ × Inventory => a.1.trader x.1 x.2) =
        fun x => b.1.trader x.1 x.2 := congrArg (fun z => z.1.1) h
    have h2 : (fun x : ℕ × Sentence × String => a.1.player x.1 x.2.1 x.2.2) =
        fun x => b.1.player x.1 x.2.1 x.2.2 := congrArg (fun z => z.2.1.1) h
    have h3 : (fun x : ℕ × Inventory × Sentence => a.1.labeler x.1 x.2.1 x.2.2) =
        fun x => b.1.labeler x.1 x.2.1 x.2.2 := congrArg (fun z => z.2.2.1) h
    apply Subtype.ext
    apply AgentCore.ext
    · funext t inv; exact congrFun h1 (t, inv)
    · funext t P l; exact congrFun h2 (t, P, l)
    · funext t inv P; exact congrFun h3 (t, inv, P)
  exact Function.Injective.countable hinj

/-! ### Part 4: Polynomial-Time Building Blocks and Concrete Agents -/

/-- Evaluating `inv P` is polynomial-time computable in any polytime `(inv, P)`. -/
theorem computableInPolyTime_inv_eval' {α : Type} {encIn : α ↪ List Bool}
    {f : α → Inventory} {g : α → Sentence}
    (hf : ComputableInPolyTime f encIn encInventory)
    (hg : ComputableInPolyTime g encIn encSentence) :
    ComputableInPolyTime (fun x => f x (g x)) encIn encRat := by
  have hlist : ComputableInPolyTime (fun x => sortedPairs (f x))
      encIn (encList (encPair encSentence encRat)) :=
    hf.of_enc_eq fun _ => rfl
  have htest : ComputableInPolyTime
      (fun q : Sentence × (Sentence × ℚ) => decide (q.2.1 = q.1))
      (encPair encSentence (encPair encSentence encRat)) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.fst'
        (ComputableInPolyTime.snd encSentence (encPair encSentence encRat)))
      (ComputableInPolyTime.fst encSentence (encPair encSentence encRat))
  have hfind : ComputableInPolyTime
      (fun x => (sortedPairs (f x)).find? (fun y => decide (y.1 = g x)))
      encIn (encOption (encPair encSentence encRat)) :=
    ComputableInPolyTime.findWith htest hg hlist
  have hmap : ComputableInPolyTime
      (fun x => ((sortedPairs (f x)).find? (fun y => decide (y.1 = g x))).map Prod.snd)
      encIn (encOption encRat) :=
    ComputableInPolyTime.optionMapWithInput hfind
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd encIn (encPair encSentence encRat)))
  have hget : ComputableInPolyTime
      (fun x => (((sortedPairs (f x)).find? (fun y => decide (y.1 = g x))).map Prod.snd).getD 0)
      encIn encRat :=
    ComputableInPolyTime.optionGetDWithInput hmap (ComputableInPolyTime.const 0)
  have heq : (fun x =>
      (((sortedPairs (f x)).find? (fun y => decide (y.1 = g x))).map Prod.snd).getD 0) =
      fun x => f x (g x) := by
    funext x; exact sortedPairs_find?_eq (f x) (g x)
  rwa [heq] at hget

/-- Evaluating `inv P` is polynomial-time computable in `(inv, P)`. -/
theorem computableInPolyTime_inv_eval :
    ComputableInPolyTime (fun p : Inventory × Sentence => p.1 p.2)
      (encPair encInventory encSentence) encRat :=
  computableInPolyTime_inv_eval'
    (ComputableInPolyTime.fst encInventory encSentence)
    (ComputableInPolyTime.snd encInventory encSentence)

private theorem computableInPolyTime_inv_at (Q : Sentence) :
    ComputableInPolyTime (fun x : ℕ × Inventory => x.2 Q)
      (encPair encUnary encInventory) encRat :=
  computableInPolyTime_inv_eval'
    (ComputableInPolyTime.snd encUnary encInventory)
    (ComputableInPolyTime.const Q)

/-- Standard constant-`"foo"` labeler placing the entire nonnegative stock `inv P` under `"foo"`. -/
def constFooLabeler (_ : ℕ) (inv : Inventory) (P : Sentence) : LabeledPartition :=
  if h : 0 ≤ inv P then [⟨inv P, some fooLabel, h⟩] else []

theorem constFooLabeler_len (t : ℕ) (inv : Inventory) (P : Sentence)
    (hinv : ∀ Q, 0 ≤ inv Q) :
    (constFooLabeler t inv P).totalLen = inv P := by
  unfold constFooLabeler
  simp [hinv P, LabeledPartition.totalLen]

theorem constFooLabeler_preimageLen_foo (t : ℕ) (inv : Inventory) (P : Sentence)
    (h : 0 ≤ inv P) :
    (constFooLabeler t inv P).preimageLen fooLabel = inv P := by
  unfold constFooLabeler
  simp [h, LabeledPartition.preimageLen]

private theorem computableInPolyTime_snd_fst {α β γ : Type}
    (eA : α ↪ List Bool) (eB : β ↪ List Bool) (eC : γ ↪ List Bool) :
    ComputableInPolyTime (fun x : α × β × γ => x.2.1) (encPair eA (encPair eB eC)) eB :=
  ComputableInPolyTime.fst' (ComputableInPolyTime.snd eA (encPair eB eC))

private theorem computableInPolyTime_snd_snd {α β γ : Type}
    (eA : α ↪ List Bool) (eB : β ↪ List Bool) (eC : γ ↪ List Bool) :
    ComputableInPolyTime (fun x : α × β × γ => x.2.2) (encPair eA (encPair eB eC)) eC :=
  ComputableInPolyTime.snd' (ComputableInPolyTime.snd eA (encPair eB eC))

private theorem computableInPolyTime_singleton {α β : Type}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun x => [f x]) encIn (encList encB) :=
  (ComputableInPolyTime.cons encB).comp'
    (ComputableInPolyTime.prod hf (ComputableInPolyTime.const (encOut := encList encB) []))

private theorem computableInPolyTime_constFooLabeler' {α : Type} {encIn : α ↪ List Bool}
    {q : α → ℚ} (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime
      (fun x => if h : (0 : ℚ) ≤ q x then [⟨q x, some fooLabel, h⟩] else ([] : LabeledPartition))
      encIn encLabeledPartition := by
  have hnum : ComputableInPolyTime (fun x => (q x).num) encIn encIntBin :=
    ComputableInPolyTime.rat_num.comp' hq
  have hneg : ComputableInPolyTime (fun x => decide ((q x).num < 0)) encIn encBool :=
    ComputableInPolyTime.intBin_isNeg.comp' hnum
  have hraw_seg : ComputableInPolyTime (fun x => (q x, some fooLabel)) encIn
      (encPair encRat (encOption encString)) :=
    ComputableInPolyTime.prod hq
      (ComputableInPolyTime.const (encOut := encOption encString) (some fooLabel))
  have hraw_list := computableInPolyTime_singleton hraw_seg
  have hraw_ite := ComputableInPolyTime.ite' hneg
    (ComputableInPolyTime.const (encOut := encList (encPair encRat (encOption encString))) [])
    hraw_list
  exact hraw_ite.of_enc_eq fun x => by
    by_cases h : (0 : ℚ) ≤ q x
    · have hnn : ¬ ((q x).num < 0) := not_lt.mpr (Rat.num_nonneg.mpr h)
      simp only [h, hnn, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact (encLabeledPartition_singleton ⟨q x, some fooLabel, h⟩).symm
    · have hlt : (q x).num < 0 := lt_of_not_ge (mt Rat.num_nonneg.mp h)
      simp only [h, hlt, decide_true, ↓reduceIte, ↓reduceDIte]
      exact encLabeledPartition_nil.symm

theorem computableInPolyTime_constFooLabeler :
    ComputableInPolyTime (fun x : ℕ × Inventory × Sentence => constFooLabeler x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encInventory encSentence)) encLabeledPartition :=
  computableInPolyTime_constFooLabeler'
    (computableInPolyTime_inv_eval'
      (computableInPolyTime_snd_fst encUnary encInventory encSentence)
      (computableInPolyTime_snd_snd encUnary encInventory encSentence))

theorem computableInPolyTime_single_demand {α : Type} {encIn : α ↪ List Bool}
    (P : Sentence) {d : α → DemandSchedule}
    (hd : ComputableInPolyTime d encIn encDemandSchedule) :
    ComputableInPolyTime (fun x => Finsupp.single P (d x)) encIn encDemandMap := by
  have hzero : ComputableInPolyTime (fun x => decide (d x = 0)) encIn encBool :=
    ComputableInPolyTime.decide_eq' hd (ComputableInPolyTime.const 0)
  have hpair : ComputableInPolyTime (fun x => (P, d x))
      encIn (encPair encSentence encDemandSchedule) :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const P) hd
  have hsing : ComputableInPolyTime (fun x => [(P, d x)])
      encIn (encList (encPair encSentence encDemandSchedule)) :=
    (ComputableInPolyTime.cons (encPair encSentence encDemandSchedule)).comp'
      (ComputableInPolyTime.prod hpair (ComputableInPolyTime.const []))
  have hite : ComputableInPolyTime (fun x => if decide (d x = 0) then [] else [(P, d x)])
      encIn (encList (encPair encSentence encDemandSchedule)) :=
    ComputableInPolyTime.ite' hzero (ComputableInPolyTime.const []) hsing
  exact hite.of_enc_eq fun x => by
    unfold encDemandMap
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, sortedPairs_single]
    by_cases h : d x = 0 <;> simp [h]

private theorem computableInPolyTime_max_zero {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℚ} (hf : ComputableInPolyTime f encIn encRat) :
    ComputableInPolyTime (fun x => max 0 (f x)) encIn encRat := by
  have hle := ComputableInPolyTime.rat_le' hf (ComputableInPolyTime.const 0)
  have hite := ComputableInPolyTime.ite' hle (ComputableInPolyTime.const (0 : ℚ)) hf
  have heq : (fun x => if decide (f x ≤ 0) then (0 : ℚ) else f x) = fun x => max 0 (f x) := by
    funext x
    by_cases h : f x ≤ 0
    · simp [h]
    · simp [h, max_eq_right (le_of_not_ge h)]
  rwa [heq] at hite

theorem computableInPolyTime_buyRamp {α : Type} {encIn : α ↪ List Bool}
    (a b : ℚ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {amt : α → ℚ} (hamt : ComputableInPolyTime amt encIn encRat) :
    ComputableInPolyTime
      (fun x => DemandSchedule.buyRamp a b ha hab hb (max 0 (amt x)) (le_max_left _ _))
      encIn encDemandSchedule := by
  have hy := computableInPolyTime_max_zero hamt
  let eP := encPair encRat encRat
  have hp0 : ComputableInPolyTime (fun x => ((0 : ℚ), max 0 (amt x))) encIn eP :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encRat) 0) hy
  have hpa : ComputableInPolyTime (fun x => (a, max 0 (amt x))) encIn eP :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encRat) a) hy
  have htail : ComputableInPolyTime (fun _ : α => [(b, (0 : ℚ)), (1, 0)]) encIn (encList eP) :=
    ComputableInPolyTime.const [(b, (0 : ℚ)), (1, 0)]
  have hl1 := (ComputableInPolyTime.cons eP).comp' (ComputableInPolyTime.prod hpa htail)
  have hl0 := (ComputableInPolyTime.cons eP).comp' (ComputableInPolyTime.prod hp0 hl1)
  exact hl0.of_enc_eq fun x => by
    rw [encDemandSchedule_apply, DemandSchedule.knots_buyRamp]

theorem computableInPolyTime_buySellRamp {α : Type} {encIn : α ↪ List Bool}
    (a₁ a₂ b₁ b₂ : ℚ) (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    {buyAmt sellAmt : α → ℚ}
    (hbuy : ComputableInPolyTime buyAmt encIn encRat)
    (hsell : ComputableInPolyTime sellAmt encIn encRat) :
    ComputableInPolyTime
      (fun x => DemandSchedule.buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4
        (max 0 (buyAmt x)) (max 0 (sellAmt x)) (le_max_left _ _) (le_max_left _ _))
      encIn encDemandSchedule := by
  have hby := computableInPolyTime_max_zero hbuy
  have hsy := computableInPolyTime_max_zero hsell
  have hnsy := ComputableInPolyTime.rat_neg' hsy
  let eP := encPair encRat encRat
  have hq5 : ComputableInPolyTime (fun x => ((1 : ℚ), -max 0 (sellAmt x))) encIn eP :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)) hnsy
  have hq4 : ComputableInPolyTime (fun x => (b₂, -max 0 (sellAmt x))) encIn eP :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encRat) b₂) hnsy
  have hq1 : ComputableInPolyTime (fun x => (a₁, max 0 (buyAmt x))) encIn eP :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encRat) a₁) hby
  have hq0 : ComputableInPolyTime (fun x => ((0 : ℚ), max 0 (buyAmt x))) encIn eP :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ)) hby
  have hl5 := (ComputableInPolyTime.cons eP).comp'
    (ComputableInPolyTime.prod hq5 (ComputableInPolyTime.const (encOut := encList eP) []))
  have hl4 := (ComputableInPolyTime.cons eP).comp' (ComputableInPolyTime.prod hq4 hl5)
  have hl3 := (ComputableInPolyTime.cons eP).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := eP) (b₁, (0 : ℚ))) hl4)
  have hl2 := (ComputableInPolyTime.cons eP).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := eP) (a₂, (0 : ℚ))) hl3)
  have hl1 := (ComputableInPolyTime.cons eP).comp' (ComputableInPolyTime.prod hq1 hl2)
  have hl0 := (ComputableInPolyTime.cons eP).comp' (ComputableInPolyTime.prod hq0 hl1)
  exact hl0.of_enc_eq fun x => by
    rw [encDemandSchedule_apply, DemandSchedule.knots_buySellRamp]

/-- Trivial polynomial-time agent: never trades and never plays moves. -/
def trivialAgent : PolyTimeAgentCore :=
  ⟨{ trader := fun _ _ => 0
     player := fun _ _ _ => none
     labeler := constFooLabeler
     player_finite_support := fun _ => ⟨∅, fun _ _ h => by simp at h⟩
     labeler_len := constFooLabeler_len },
   ⟨ComputableInPolyTime.const 0, ComputableInPolyTime.const none,
     computableInPolyTime_constFooLabeler⟩⟩

/-- Passive buyer agent on sentence `P` with constant buy ramp `amt` on `[0, 1/4]`, dropping
linearly to `0` at `1/2`, and trivial player `none` (used for the refutation of
Theorem 3.4 and Corollary 3.5). -/
noncomputable def passiveBuyer (P : Sentence) (amt : ℚ) (hamt : 0 ≤ amt) : PolyTimeAgentCore :=
  let sched : DemandSchedule :=
    DemandSchedule.buyRamp (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) amt hamt
  ⟨{ trader := fun _ _ => Finsupp.single P sched
     player := fun _ _ _ => none
     labeler := constFooLabeler
     player_finite_support := fun _ => ⟨∅, fun _ _ h => by simp at h⟩
     labeler_len := constFooLabeler_len },
   ⟨ComputableInPolyTime.const (Finsupp.single P sched),
     ComputableInPolyTime.const none,
     computableInPolyTime_constFooLabeler⟩⟩

/-- Polynomial-time buy-only agent on `P` bidding `buyRamp a b (max 0 (inv ⊤))` with trivial
player `none` (used for `Δ₀` convergence and `Δ₀` truth learning). -/
noncomputable def buyOnlyAgent (P : Sentence) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    PolyTimeAgentCore :=
  ⟨{ trader := fun _ inv =>
       Finsupp.single P (DemandSchedule.buyRamp a b ha hab hb (max 0 (inv Sentence.top))
         (le_max_left _ _))
     player := fun _ _ _ => none
     labeler := constFooLabeler
     player_finite_support := fun _ => ⟨∅, fun _ _ h => by simp at h⟩
     labeler_len := constFooLabeler_len },
   ⟨computableInPolyTime_single_demand P
      (computableInPolyTime_buyRamp a b ha hab hb (computableInPolyTime_inv_at Sentence.top)),
     ComputableInPolyTime.const none,
     computableInPolyTime_constFooLabeler⟩⟩

/-- Polynomial-time buy-low / sell-high agent on `P` bidding
`buySellRamp a₁ a₂ b₁ b₂ (max 0 (inv ⊤)) (max 0 (inv P))` with trivial player `none`
(used for Theorem 3.2 `thm:convergence`). -/
noncomputable def buySellAgent (P : Sentence) (a₁ a₂ b₁ b₂ : ℚ)
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1) :
    PolyTimeAgentCore :=
  ⟨{ trader := fun _ inv =>
       Finsupp.single P (DemandSchedule.buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4
         (max 0 (inv Sentence.top)) (max 0 (inv P)) (le_max_left _ _) (le_max_left _ _))
     player := fun _ _ _ => none
     labeler := constFooLabeler
     player_finite_support := fun _ => ⟨∅, fun _ _ h => by simp at h⟩
     labeler_len := constFooLabeler_len },
   ⟨computableInPolyTime_single_demand P (computableInPolyTime_buySellRamp a₁ a₂ b₁ b₂
      h0 h1 h2 h3 h4 (computableInPolyTime_inv_at Sentence.top) (computableInPolyTime_inv_at P)),
     ComputableInPolyTime.const none,
     computableInPolyTime_constFooLabeler⟩⟩

/-- Polynomial-time buy-and-play agent on `P`: buys `P` with `buyRamp a b (max 0 (inv ⊤))`
and immediately plays move `S` on `(P, "foo")` (used for `Σ₁` truth learning). -/
noncomputable def buyPlayAgent (P : Sentence) (S : Finset ℕ) (a b : ℚ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) : PolyTimeAgentCore :=
  ⟨{ trader := fun _ inv =>
       Finsupp.single P (DemandSchedule.buyRamp a b ha hab hb (max 0 (inv Sentence.top))
         (le_max_left _ _))
     player := fun _ Q l => if Q = P ∧ l = fooLabel then some S else none
     labeler := constFooLabeler
     player_finite_support := fun _ => ⟨{(P, fooLabel)}, fun Q l h => by
       by_cases hc : Q = P ∧ l = fooLabel
       · simp [hc.1, hc.2]
       · simp [hc] at h⟩
     labeler_len := constFooLabeler_len },
   ⟨computableInPolyTime_single_demand P
      (computableInPolyTime_buyRamp a b ha hab hb (computableInPolyTime_inv_at Sentence.top)),
     by
       have hPl := ComputableInPolyTime.snd encUnary (encPair encSentence encString)
       have hQ := (ComputableInPolyTime.fst encSentence encString).comp' hPl
       have hl := (ComputableInPolyTime.snd encSentence encString).comp' hPl
       have hcond := ComputableInPolyTime.decide_and
         (ComputableInPolyTime.decide_eq' hQ (ComputableInPolyTime.const P))
         (ComputableInPolyTime.decide_eq' hl (ComputableInPolyTime.const fooLabel))
       have hite : ComputableInPolyTime
           (fun x : ℕ × Sentence × String =>
             if decide (x.2.1 = P ∧ x.2.2 = fooLabel) then some S else none)
           (encPair encUnary (encPair encSentence encString)) (encOption encFinsetNat) :=
         ComputableInPolyTime.ite' hcond
           (ComputableInPolyTime.const (encOut := encOption encFinsetNat) (some S))
           (ComputableInPolyTime.const (encOut := encOption encFinsetNat) none)
       have heq : (fun x : ℕ × Sentence × String =>
           if decide (x.2.1 = P ∧ x.2.2 = fooLabel) then some S else none) =
           fun x => if x.2.1 = P ∧ x.2.2 = fooLabel then some S else none := by
         funext x; by_cases h : x.2.1 = P ∧ x.2.2 = fooLabel <;> simp [h]
       rwa [heq] at hite,
     computableInPolyTime_constFooLabeler⟩⟩

/-- Polynomial-time agent wrapping `correspPlayerTM d` (Lemma 3.3, `lem:correspondence`). -/
def correspAgent (d : Universal.Desc) : PolyTimeAgentCore :=
  ⟨{ trader := fun _ _ => 0
     player := correspPlayerTM d
     labeler := constFooLabeler
     player_finite_support := fun t =>
       ⟨(Finset.range (t + 1)).image (fun n => (decodeSentence n, fooLabel)), fun P l h => by
         obtain ⟨hle, hl⟩ := correspPlayerTM_finite_support d t P l h
         rw [Finset.mem_image]
         exact ⟨encodeSentence P, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
           by rw [decodeSentence_encode, hl]⟩⟩
     labeler_len := constFooLabeler_len },
   ⟨ComputableInPolyTime.const 0, correspPlayerTM_polyTime d,
     computableInPolyTime_constFooLabeler⟩⟩

/-- `PolyTimeAgentCore` is infinite (witnessed by distinct `passiveBuyer` agents). -/
theorem infinite_polyTimeAgentCore : Infinite PolyTimeAgentCore := by
  refine Infinite.of_injective
    (fun n : ℕ => passiveBuyer existsBot (n + 1 : ℚ) (by positivity)) ?_
  intro m n h
  have htr := congrFun (congrFun (congrArg (fun a : PolyTimeAgentCore => a.1.trader) h) 0) 0
  have hev := congrArg (fun dm : DemandMap => (dm existsBot).eval 0) htr
  dsimp only [passiveBuyer] at hev
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same,
    DemandSchedule.eval_buyRamp_le (by norm_num) (by norm_num) (by norm_num) _ (by norm_num),
    DemandSchedule.eval_buyRamp_le (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)] at hev
  exact Nat.cast_injective (by linarith : (m : ℚ) = (n : ℚ))

/-- There exists a genuine bijection `ℕ ≃ PolyTimeAgentCore` (so `FatherOfAgents` is
unconditionally inhabited). -/
theorem nonempty_equiv_polyTimeAgentCore : Nonempty (ℕ ≃ PolyTimeAgentCore) := by
  have _ : Countable PolyTimeAgentCore := countable_polyTimeAgentCore
  have _ : Infinite PolyTimeAgentCore := infinite_polyTimeAgentCore
  let _ : Encodable PolyTimeAgentCore := Encodable.ofCountable PolyTimeAgentCore
  exact ⟨(Denumerable.ofEncodableOfInfinite PolyTimeAgentCore).eqv.symm⟩

theorem passiveBuyer_trader (P : Sentence) (amt : ℚ) (hamt : 0 ≤ amt) (t : ℕ) (inv : Inventory) :
    (passiveBuyer P amt hamt).1.trader t inv =
      Finsupp.single P (DemandSchedule.buyRamp (1 / 4) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) amt hamt) := by rfl

theorem passiveBuyer_player (P : Sentence) (amt : ℚ) (hamt : 0 ≤ amt)
    (t : ℕ) (Q : Sentence) (l : String) :
    (passiveBuyer P amt hamt).1.player t Q l = none := by rfl

theorem buyOnlyAgent_trader (P : Sentence) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (t : ℕ) (inv : Inventory) :
    (buyOnlyAgent P a b ha hab hb).1.trader t inv =
      Finsupp.single P (DemandSchedule.buyRamp a b ha hab hb
        (max 0 (inv Sentence.top)) (le_max_left _ _)) := by rfl

theorem buyOnlyAgent_player (P : Sentence) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (t : ℕ) (Q : Sentence) (l : String) :
    (buyOnlyAgent P a b ha hab hb).1.player t Q l = none := by rfl

theorem buySellAgent_trader (P : Sentence) (a₁ a₂ b₁ b₂ : ℚ)
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    (t : ℕ) (inv : Inventory) :
    (buySellAgent P a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4).1.trader t inv =
      Finsupp.single P (DemandSchedule.buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4
        (max 0 (inv Sentence.top)) (max 0 (inv P)) (le_max_left _ _) (le_max_left _ _)) := by rfl

theorem buySellAgent_player (P : Sentence) (a₁ a₂ b₁ b₂ : ℚ)
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    (t : ℕ) (Q : Sentence) (l : String) :
    (buySellAgent P a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4).1.player t Q l = none := by rfl

theorem buyPlayAgent_trader (P : Sentence) (S : Finset ℕ) (a b : ℚ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (t : ℕ) (inv : Inventory) :
    (buyPlayAgent P S a b ha hab hb).1.trader t inv =
      Finsupp.single P (DemandSchedule.buyRamp a b ha hab hb
        (max 0 (inv Sentence.top)) (le_max_left _ _)) := by rfl

theorem buyPlayAgent_player (P : Sentence) (S : Finset ℕ) (a b : ℚ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (t : ℕ) (Q : Sentence) (l : String) :
    (buyPlayAgent P S a b ha hab hb).1.player t Q l =
      if Q = P ∧ l = fooLabel then some S else none := by rfl

theorem buyPlayAgent_labeler (P : Sentence) (S : Finset ℕ) (a b : ℚ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (buyPlayAgent P S a b ha hab hb).1.labeler = constFooLabeler := by rfl

end Papers.arxiv_2402_14021
