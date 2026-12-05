module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashob Kumar Roy, Md Hasibul Haque Moon, Md
   Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung, "Mining Sequential Patterns in
   Uncertain Databases Using Hierarchical Index Structure", arXiv:2404.01347,
   https://arxiv.org/abs/2404.01347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.List.Forall2
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2404_01347.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Uncertain Sequential Databases and Exact Support Measures

Uncertain events (`UncertainEvent`), uncertain data sequences (`UncertainSeq`), uncertain
sequential databases (`UncertainDB`), exact sequence probabilities (`maxPrSeq`, `maxPrEndingAt`),
and database-level support, expected support (`expSup`), sequence weight (`sWeight`), weighted
expected support (`WES`), `WAM`, and `minWES` from Sections 2–3 of Roy et al. (`arXiv:2404.01347`).

## Main definitions

- `UncertainEvent`, `UncertainSeq`, `UncertainDB`: uncertain database model.
- `UncertainSeq.OccursIn`, `UncertainSeq.embProb`, `UncertainSeq.maxPrSeq`,
  `UncertainSeq.maxPrEndingAt`: exact pattern occurrence and maximum match probabilities.
- `support`, `expSup`, `sWeight`, `WES`, `itemFreq`, `dbItems`, `WAM`, `minWES`: database-level
  measures and thresholds.
-/

public section

namespace Papers.arxiv_2404_01347

universe u

/-! ### Uncertain Events -/

/-- An uncertain event assigns each item an existential probability in `[0, 1]`, finitely
supported on the items present in the event (Section 2). -/
@[ext]
public structure UncertainEvent (ι : Type u) where
  /-- Existential probability function (supported on items present in the event). -/
  prob : ι →₀ ℝ
  /-- Every item probability is nonnegative. -/
  prob_nonneg : ∀ i, 0 ≤ prob i
  /-- Every item probability is at most `1`. -/
  prob_le_one : ∀ i, prob i ≤ 1

namespace UncertainEvent

variable {ι : Type u}

/-- The empty uncertain event containing no items. -/
public def empty : UncertainEvent ι :=
  ⟨0, fun _ ↦ le_refl 0, fun _ ↦ zero_le_one⟩

/-- Probability of every item in the empty event is `0`. -/
@[simp]
public theorem prob_empty (i : ι) : (empty (ι := ι)).prob i = 0 := by rfl

/-- The finite set of items present in an uncertain event (those with positive probability). -/
public def items (e : UncertainEvent ι) : Finset ι :=
  e.prob.support

/-- The empty event has no items. -/
@[simp]
public theorem items_empty : (empty (ι := ι)).items = ∅ := by rfl

/-- An item is in `e.items` iff its probability in `e` is strictly positive. -/
public theorem prob_pos_iff (e : UncertainEvent ι) (i : ι) :
    0 < e.prob i ↔ i ∈ e.items := by
  unfold items
  rw [Finsupp.mem_support_iff]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (e.prob_nonneg i) h.symm⟩

/-- An item is absent from `e.items` iff its probability in `e` is `0`. -/
public theorem prob_eq_zero_iff (e : UncertainEvent ι) (i : ι) :
    e.prob i = 0 ↔ i ∉ e.items := by
  unfold items
  rw [Finsupp.notMem_support_iff]

/-- Probability of an itemset `A` occurring in uncertain event `e` under item independence. -/
public def eventProb (e : UncertainEvent ι) (A : Finset ι) : ℝ :=
  ∏ i ∈ A, e.prob i

/-- Event probability is nonnegative. -/
public theorem eventProb_nonneg (e : UncertainEvent ι) (A : Finset ι) :
    0 ≤ e.eventProb A :=
  Finset.prod_nonneg fun i _ ↦ e.prob_nonneg i

private theorem finset_prod_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx)
    have hs1 : ∏ x ∈ s, f x ≤ 1 :=
      ih (fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

/-- Event probability is at most `1`. -/
public theorem eventProb_le_one (e : UncertainEvent ι) (A : Finset ι) :
    e.eventProb A ≤ 1 :=
  finset_prod_le_one A (fun i ↦ e.prob i) (fun i _ ↦ e.prob_nonneg i) (fun i _ ↦ e.prob_le_one i)

/-- `e.eventProb A > 0` iff `A ⊆ e.items`. -/
public theorem eventProb_pos_iff (e : UncertainEvent ι) (A : Finset ι) :
    0 < e.eventProb A ↔ A ⊆ e.items := by
  unfold eventProb
  constructor
  · intro h i hi
    rw [← prob_pos_iff]
    by_contra hle
    have h0 : e.prob i = 0 := le_antisymm (not_lt.mp hle) (e.prob_nonneg i)
    have hprod0 : ∏ j ∈ A, e.prob j = 0 := Finset.prod_eq_zero hi h0
    linarith
  · intro hsub
    exact Finset.prod_pos fun i hi ↦ (prob_pos_iff e i).mpr (hsub hi)

/-- `e.eventProb A = 0` iff `¬ A ⊆ e.items`. -/
public theorem eventProb_eq_zero_iff (e : UncertainEvent ι) (A : Finset ι) :
    e.eventProb A = 0 ↔ ¬ A ⊆ e.items := by
  rw [← eventProb_pos_iff]
  constructor
  · intro h0 hpos; linarith
  · intro hnot; exact le_antisymm (not_lt.mp hnot) (eventProb_nonneg e A)

/-- `eventProb` is antitone in the itemset (adding items multiplies by factors in `[0, 1]`). -/
public theorem eventProb_anti (e : UncertainEvent ι) {A B : Finset ι} (h : A ⊆ B) :
    e.eventProb B ≤ e.eventProb A := by
  classical
  unfold eventProb
  rw [← Finset.prod_sdiff h]
  calc
    (∏ i ∈ B \ A, e.prob i) * ∏ i ∈ A, e.prob i
        ≤ 1 * ∏ i ∈ A, e.prob i := by
          gcongr
          · exact Finset.prod_nonneg fun i _ ↦ e.prob_nonneg i
          · exact finset_prod_le_one (B \ A) (fun i ↦ e.prob i)
              (fun i _ ↦ e.prob_nonneg i) (fun i _ ↦ e.prob_le_one i)
    _ = ∏ i ∈ A, e.prob i := one_mul _

/-- Event probability of a singleton itemset `{i}` is `e.prob i`. -/
@[simp]
public theorem eventProb_singleton (e : UncertainEvent ι) (i : ι) :
    e.eventProb {i} = e.prob i := by
  simp [eventProb]

/-- Event probability of inserting a fresh item multiplies by `e.prob i`. -/
public theorem eventProb_insert [DecidableEq ι] (e : UncertainEvent ι) {A : Finset ι} {i : ι}
    (hi : i ∉ A) :
    e.eventProb (insert i A) = e.eventProb A * e.prob i := by
  unfold eventProb
  rw [Finset.prod_insert hi, mul_comm]

/-- Restrict an uncertain event to items strictly greater than `a` (for PrefixSpan partial
events). -/
public def restrictAbove [LinearOrder ι] (e : UncertainEvent ι) (a : ι) : UncertainEvent ι where
  prob := e.prob.filter (fun i ↦ a < i)
  prob_nonneg i := by
    by_cases h : a < i
    · simp [Finsupp.filter_apply_pos, h, e.prob_nonneg i]
    · simp [Finsupp.filter_apply_neg, h]
  prob_le_one i := by
    by_cases h : a < i
    · simp [Finsupp.filter_apply_pos, h, e.prob_le_one i]
    · simp [Finsupp.filter_apply_neg, h]

/-- Evaluation of `restrictAbove`. -/
public theorem restrictAbove_prob [LinearOrder ι] (e : UncertainEvent ι) (a i : ι) :
    (e.restrictAbove a).prob i = if a < i then e.prob i else 0 := by
  by_cases h : a < i
  · simp [restrictAbove, Finsupp.filter_apply_pos, h]
  · simp [restrictAbove, Finsupp.filter_apply_neg, h]

/-- Items of `restrictAbove`. -/
public theorem mem_items_restrictAbove [LinearOrder ι] (e : UncertainEvent ι) (a i : ι) :
    i ∈ (e.restrictAbove a).items ↔ i ∈ e.items ∧ a < i := by
  simp [items, restrictAbove, Finsupp.support_filter]

end UncertainEvent

/-! ### Uncertain Sequences and Databases -/

/-- An uncertain data sequence: an ordered list of uncertain events (Section 2). -/
@[ext]
public structure UncertainSeq (ι : Type u) where
  /-- Ordered list of uncertain events in the data sequence. -/
  events : List (UncertainEvent ι)

/-- An uncertain sequential database: a list (collection) of uncertain data sequences. -/
public abbrev UncertainDB (ι : Type u) := List (UncertainSeq ι)

namespace UncertainSeq

variable {ι : Type u}

/-- Pattern `α` occurs in uncertain sequence `S` if its events embed as subsets of a strictly
increasing sublist of `S.events`. -/
public def OccursIn (S : UncertainSeq ι) (α : Pattern ι) : Prop :=
  List.SublistForall₂ (fun A e ↦ A ⊆ e.items) α.events S.events

/-- Characterization of `OccursIn` via `List.SublistForall₂`. -/
public theorem occursIn_iff_sublistForall₂ (S : UncertainSeq ι) (α : Pattern ι) :
    S.OccursIn α ↔ List.SublistForall₂ (fun A e ↦ A ⊆ e.items) α.events S.events := Iff.rfl

/-- The empty pattern occurs in every uncertain sequence. -/
@[simp]
public theorem occursIn_empty (S : UncertainSeq ι) : S.OccursIn Pattern.empty := by
  rw [occursIn_iff_sublistForall₂, Pattern.events_empty]
  exact List.SublistForall₂.nil

/-- Occurrence characterization via strictly monotone embeddings. -/
public theorem occursIn_iff_exists_strictMono (S : UncertainSeq ι) (α : Pattern ι) :
    S.OccursIn α ↔
      ∃ f : Fin α.events.length → Fin S.events.length,
        StrictMono f ∧ ∀ k, α.events[k] ⊆ (S.events[f k]).items :=
  Pattern.sublistForall₂_iff_exists_strictMono

/-- If `α` is a subsequence of `β` and `β` occurs in `S`, then `α` occurs in `S`. -/
public theorem occursIn_of_isSubsequence {S : UncertainSeq ι} {α β : Pattern ι}
    (hsub : α.IsSubsequence β) (hocc : S.OccursIn β) : S.OccursIn α :=
  Pattern.sublistForall₂_trans
    (R₁ := fun (A B : Finset ι) ↦ A ⊆ B)
    (R₂ := fun (B : Finset ι) (e : UncertainEvent ι) ↦ B ⊆ e.items)
    (R₃ := fun (A : Finset ι) (e : UncertainEvent ι) ↦ A ⊆ e.items)
    (fun _ _ _ h1 h2 ↦ Finset.Subset.trans h1 h2)
    ((Pattern.isSubsequence_iff α β).mp hsub) hocc

/-- Probability of a specific embedding `f` of pattern `α` into uncertain sequence `S`. -/
public def embProb (S : UncertainSeq ι) (α : Pattern ι)
    (f : Fin α.events.length → Fin S.events.length) : ℝ :=
  ∏ k : Fin α.events.length, (S.events[f k]).eventProb (α.events[k])

/-- Equation expressing `embProb` as a product over pattern event indices. -/
public theorem embProb_eq (S : UncertainSeq ι) (α : Pattern ι)
    (f : Fin α.events.length → Fin S.events.length) :
    S.embProb α f = ∏ k : Fin α.events.length, (S.events[f k]).eventProb (α.events[k]) := by rfl

/-- Every embedding probability is nonnegative. -/
public theorem embProb_nonneg (S : UncertainSeq ι) (α : Pattern ι)
    (f : Fin α.events.length → Fin S.events.length) :
    0 ≤ S.embProb α f :=
  Finset.prod_nonneg fun k _ ↦ (S.events[f k]).eventProb_nonneg _

/-- Every embedding probability is at most `1`. -/
public theorem embProb_le_one (S : UncertainSeq ι) (α : Pattern ι)
    (f : Fin α.events.length → Fin S.events.length) :
    S.embProb α f ≤ 1 :=
  UncertainEvent.finset_prod_le_one Finset.univ
    (fun k ↦ (S.events[f k]).eventProb (α.events[k]))
    (fun k _ ↦ (S.events[f k]).eventProb_nonneg _)
    (fun k _ ↦ (S.events[f k]).eventProb_le_one _)

/-- An embedding has strictly positive probability iff every pattern event is contained in the
matched data event. -/
public theorem embProb_pos_iff (S : UncertainSeq ι) (α : Pattern ι)
    (f : Fin α.events.length → Fin S.events.length) :
    0 < S.embProb α f ↔ ∀ k, α.events[k] ⊆ (S.events[f k]).items := by
  unfold embProb
  constructor
  · intro hpos k
    rw [← UncertainEvent.eventProb_pos_iff]
    by_contra hle
    have h0 : (S.events[f k]).eventProb (α.events[k]) = 0 :=
      le_antisymm (not_lt.mp hle) ((S.events[f k]).eventProb_nonneg _)
    have hprod0 := Finset.prod_eq_zero (f := fun j ↦ (S.events[f j]).eventProb (α.events[j]))
      (Finset.mem_univ k) h0
    linarith
  · intro hall
    exact Finset.prod_pos fun k _ ↦ (UncertainEvent.eventProb_pos_iff _ _).mpr (hall k)

/-- Maximum possible probability `maxPr_S(α)` of pattern `α` in a single uncertain sequence `S`
(Section 2 and Section 3). Returns `0` when `α` does not occur in `S` and `1` for empty `α`. -/
public noncomputable def maxPrSeq (S : UncertainSeq ι) (α : Pattern ι) : ℝ := by
  classical
  exact if h : ∃ f : Fin α.events.length → Fin S.events.length, StrictMono f then
    (Finset.univ.filter (fun f : Fin α.events.length → Fin S.events.length ↦
      StrictMono f)).sup' (by
        rcases h with ⟨f, hf⟩
        exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩⟩)
      (S.embProb α)
  else 0

/-- `maxPrSeq` is always nonnegative. -/
public theorem maxPrSeq_nonneg (S : UncertainSeq ι) (α : Pattern ι) :
    0 ≤ S.maxPrSeq α := by
  classical
  unfold maxPrSeq
  split_ifs with h
  · rcases h with ⟨f, hf⟩
    exact le_trans (S.embProb_nonneg α f)
      (Finset.le_sup' (S.embProb α) (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩))
  · exact le_refl 0

/-- `maxPrSeq` is at most `1`. -/
public theorem maxPrSeq_le_one (S : UncertainSeq ι) (α : Pattern ι) :
    S.maxPrSeq α ≤ 1 := by
  classical
  unfold maxPrSeq
  split_ifs with h
  · exact Finset.sup'_le _ _ fun f _ ↦ S.embProb_le_one α f
  · exact zero_le_one

/-- `maxPrSeq` of the empty pattern is `1`. -/
@[simp]
public theorem maxPrSeq_empty (S : UncertainSeq ι) :
    S.maxPrSeq Pattern.empty = 1 := by
  classical
  unfold maxPrSeq
  have hlen : (Pattern.empty (ι := ι)).events.length = 0 := by simp
  have hex : ∃ f : Fin (Pattern.empty (ι := ι)).events.length → Fin S.events.length,
      StrictMono f :=
    ⟨fun i ↦ Fin.elim0 (hlen ▸ i), fun i ↦ Fin.elim0 (hlen ▸ i)⟩
  split_ifs
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun _ _ ↦ by
      unfold embProb
      have : IsEmpty (Fin (Pattern.empty (ι := ι)).events.length) :=
        ⟨fun i ↦ Fin.elim0 (hlen ▸ i)⟩
      simp
  · let f0 : Fin (Pattern.empty (ι := ι)).events.length → Fin S.events.length :=
      fun i ↦ Fin.elim0 (hlen ▸ i)
    have hmem : f0 ∈
        Finset.univ.filter (fun f : Fin (Pattern.empty (ι := ι)).events.length →
          Fin S.events.length ↦ StrictMono f) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ Fin.elim0 (hlen ▸ i)⟩
    have hle := Finset.le_sup' (S.embProb Pattern.empty) hmem
    have h1 : S.embProb Pattern.empty f0 = 1 := by
      unfold embProb
      have : IsEmpty (Fin (Pattern.empty (ι := ι)).events.length) :=
        ⟨fun i ↦ Fin.elim0 (hlen ▸ i)⟩
      simp
    linarith

/-- Every strictly monotone embedding probability is at most `maxPrSeq`. -/
public theorem embProb_le_maxPrSeq (S : UncertainSeq ι) (α : Pattern ι)
    {f : Fin α.events.length → Fin S.events.length} (hf : StrictMono f) :
    S.embProb α f ≤ S.maxPrSeq α := by
  classical
  unfold maxPrSeq
  split_ifs with h
  · exact Finset.le_sup' (S.embProb α) (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩)
  · exact (h ⟨f, hf⟩).elim

/-- `maxPrSeq S α ≤ B` whenever `0 ≤ B` and every strictly monotone embedding has probability
at most `B`. -/
public theorem maxPrSeq_le (S : UncertainSeq ι) (α : Pattern ι) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ f : Fin α.events.length → Fin S.events.length, StrictMono f → S.embProb α f ≤ B) :
    S.maxPrSeq α ≤ B := by
  classical
  unfold maxPrSeq
  split_ifs with hex
  · exact Finset.sup'_le _ _ fun f hf ↦ h f (Finset.mem_filter.mp hf).2
  · exact hB

/-- If `maxPrSeq S α > 0`, some strictly monotone valid embedding achieves `maxPrSeq S α`. -/
public theorem exists_strictMono_eq_maxPrSeq {S : UncertainSeq ι} {α : Pattern ι}
    (hpos : 0 < S.maxPrSeq α) :
    ∃ f : Fin α.events.length → Fin S.events.length,
      StrictMono f ∧ S.embProb α f = S.maxPrSeq α ∧
        ∀ k, α.events[k] ⊆ (S.events[f k]).items := by
  classical
  unfold maxPrSeq at hpos ⊢
  split_ifs at hpos ⊢ with hex
  · obtain ⟨f, hfmem, hfeq⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.univ.filter (fun f : Fin α.events.length → Fin S.events.length ↦ StrictMono f))
      (by rcases hex with ⟨g, hg⟩; exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩)
      (S.embProb α)
    have hf : StrictMono f := (Finset.mem_filter.mp hfmem).2
    have hpos_f : 0 < S.embProb α f := by linarith
    exact ⟨f, hf, hfeq.symm, (S.embProb_pos_iff α f).mp hpos_f⟩
  · linarith

/-- `0 < S.maxPrSeq α` iff `α` occurs in `S`. -/
public theorem maxPrSeq_pos_iff (S : UncertainSeq ι) (α : Pattern ι) :
    0 < S.maxPrSeq α ↔ S.OccursIn α := by
  rw [occursIn_iff_exists_strictMono]
  constructor
  · intro hpos
    obtain ⟨f, hf, _, hsub⟩ := exists_strictMono_eq_maxPrSeq hpos
    exact ⟨f, hf, hsub⟩
  · rintro ⟨f, hf, hsub⟩
    exact lt_of_lt_of_le ((S.embProb_pos_iff α f).mpr hsub) (S.embProb_le_maxPrSeq α hf)

/-- `S.maxPrSeq α = 0` iff `α` does not occur in `S`. -/
public theorem maxPrSeq_eq_zero_iff (S : UncertainSeq ι) (α : Pattern ι) :
    S.maxPrSeq α = 0 ↔ ¬ S.OccursIn α := by
  rw [← maxPrSeq_pos_iff]
  constructor
  · intro h0 hpos; linarith
  · intro hnot; exact le_antisymm (not_lt.mp hnot) (maxPrSeq_nonneg S α)

/-- Maximum probability of an occurrence of nonempty pattern `α` in `S` whose last event lands
at position `m : Fin S.events.length` (the exact quantity computed by `SupCalc` in Section 3.1).
Returns `0` if `α` is empty or has no embedding ending at `m`. -/
public noncomputable def maxPrEndingAt (S : UncertainSeq ι) (α : Pattern ι)
    (m : Fin S.events.length) : ℝ := by
  classical
  exact if hne : 0 < α.events.length then
    if hex : ∃ f : Fin α.events.length → Fin S.events.length,
        StrictMono f ∧ f ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩ = m then
      (Finset.univ.filter (fun f : Fin α.events.length → Fin S.events.length ↦
        StrictMono f ∧ f ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩ = m)).sup'
        (by
          rcases hex with ⟨f, hf⟩
          exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩⟩)
        (S.embProb α)
    else 0
  else 0

/-- `maxPrEndingAt` is always nonnegative. -/
public theorem maxPrEndingAt_nonneg (S : UncertainSeq ι) (α : Pattern ι)
    (m : Fin S.events.length) : 0 ≤ S.maxPrEndingAt α m := by
  classical
  unfold maxPrEndingAt
  split_ifs with hne hex
  · rcases hex with ⟨f, hf⟩
    exact le_trans (S.embProb_nonneg α f)
      (Finset.le_sup' (S.embProb α) (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩))
  · exact le_refl 0
  · exact le_refl 0

/-- Every embedding ending at `m` has probability at most `maxPrEndingAt S α m`. -/
public theorem embProb_le_maxPrEndingAt (S : UncertainSeq ι) (α : Pattern ι)
    (hne : 0 < α.events.length) {f : Fin α.events.length → Fin S.events.length}
    (hf : StrictMono f) {m : Fin S.events.length}
    (hm : f ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩ = m) :
    S.embProb α f ≤ S.maxPrEndingAt α m := by
  classical
  unfold maxPrEndingAt
  split_ifs with hex
  · exact Finset.le_sup' (S.embProb α) (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf, hm⟩)
  · exact (hex ⟨f, hf, hm⟩).elim

/-- Upper bound criterion for `maxPrEndingAt`. -/
public theorem maxPrEndingAt_le (S : UncertainSeq ι) (α : Pattern ι)
    (m : Fin S.events.length) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (hne : 0 < α.events.length) (f : Fin α.events.length → Fin S.events.length),
      StrictMono f → f ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩ = m →
      S.embProb α f ≤ B) :
    S.maxPrEndingAt α m ≤ B := by
  classical
  unfold maxPrEndingAt
  split_ifs with hne hex
  · exact Finset.sup'_le _ _ fun f hf ↦ by
      have hf' := (Finset.mem_filter.mp hf).2
      exact h hne f hf'.1 hf'.2
  · exact hB
  · exact hB

/-- If `maxPrEndingAt S α m > 0`, some strictly monotone embedding ending at `m` achieves it. -/
public theorem exists_strictMono_eq_maxPrEndingAt {S : UncertainSeq ι} {α : Pattern ι}
    {m : Fin S.events.length} (hpos : 0 < S.maxPrEndingAt α m) :
    ∃ (hne : 0 < α.events.length) (f : Fin α.events.length → Fin S.events.length),
      StrictMono f ∧ f ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩ = m ∧
        S.embProb α f = S.maxPrEndingAt α m := by
  classical
  unfold maxPrEndingAt at hpos ⊢
  split_ifs at hpos ⊢ with hne hex
  · obtain ⟨f, hfmem, hfeq⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.univ.filter (fun f : Fin α.events.length → Fin S.events.length ↦
        StrictMono f ∧ f ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩ = m))
      (by
        rcases hex with ⟨g, hg⟩
        exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩)
      (S.embProb α)
    have hf := (Finset.mem_filter.mp hfmem).2
    exact ⟨hne, f, hf.1, hf.2, hfeq.symm⟩
  · linarith
  · linarith

/-- `maxPrEndingAt` is bounded above by `maxPrSeq`. -/
public theorem maxPrEndingAt_le_maxPrSeq (S : UncertainSeq ι) (α : Pattern ι)
    (m : Fin S.events.length) : S.maxPrEndingAt α m ≤ S.maxPrSeq α :=
  S.maxPrEndingAt_le α m (S.maxPrSeq_nonneg α) fun _ _ hf _ ↦ S.embProb_le_maxPrSeq α hf

/-- For nonempty `α`, `maxPrSeq S α` equals `listMaxReal` over all ending positions `m`. -/
public theorem maxPrSeq_eq_listMaxReal_maxPrEndingAt (S : UncertainSeq ι) (α : Pattern ι)
    (hα : α.Nonempty) :
    S.maxPrSeq α = listMaxReal ((List.finRange S.events.length).map (S.maxPrEndingAt α)) := by
  have hlen : 0 < α.events.length := List.length_pos_iff.mpr ((Pattern.nonempty_iff α).mp hα)
  apply le_antisymm
  · apply S.maxPrSeq_le α (listMaxReal_nonneg _)
    intro f hf
    let m : Fin S.events.length := f ⟨α.events.length - 1, Nat.sub_lt hlen Nat.one_pos⟩
    calc
      S.embProb α f ≤ S.maxPrEndingAt α m := S.embProb_le_maxPrEndingAt α hlen hf rfl
      _ ≤ listMaxReal ((List.finRange S.events.length).map (S.maxPrEndingAt α)) :=
        le_listMaxReal (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
  · apply listMaxReal_le (S.maxPrSeq_nonneg α)
    intro x hx
    rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
    exact S.maxPrEndingAt_le_maxPrSeq α m

/-- Total number of item occurrences across all events of `S`. -/
public def totalItems (S : UncertainSeq ι) : ℕ :=
  (S.events.map (fun e ↦ e.items.card)).sum

/-- Every pattern occurring in `S` has item length at most `S.totalItems`. -/
public theorem itemLength_le_totalItems_of_occursIn {S : UncertainSeq ι} {α : Pattern ι}
    (h : S.OccursIn α) : α.itemLength ≤ S.totalItems := by
  unfold OccursIn at h
  rw [Pattern.itemLength_eq]
  unfold totalItems
  generalize α.events = l₁ at h
  generalize S.events = l₂ at h
  induction h with
  | nil => simp
  | cons hsub _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have hcard := Finset.card_le_card hsub
    omega
  | cons_right _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

end UncertainSeq

/-! ### Database-Level Support, Expected Support, Weights, and WES -/

section DatabaseMeasures

variable {ι : Type u}

/-- Support count of `α` in `DB`: number of data sequences containing `α` (Section 2). -/
public noncomputable def support (DB : UncertainDB ι) (α : Pattern ι) : ℕ := by
  classical
  exact (DB.filter (fun S ↦ S.OccursIn α)).length

/-- Support of any pattern in the empty database is `0`. -/
@[simp]
public theorem support_nil (α : Pattern ι) : support ([] : UncertainDB ι) α = 0 := by rfl

/-- Support increases by `1` when prepending a sequence in which `α` occurs. -/
public theorem support_cons_of_occurs {S : UncertainSeq ι} {DB : UncertainDB ι} {α : Pattern ι}
    (h : S.OccursIn α) : support (S :: DB) α = support DB α + 1 := by
  classical
  simp [support, h]

/-- Support is unchanged when prepending a sequence in which `α` does not occur. -/
public theorem support_cons_of_not_occurs {S : UncertainSeq ι} {DB : UncertainDB ι} {α : Pattern ι}
    (h : ¬ S.OccursIn α) : support (S :: DB) α = support DB α := by
  classical
  simp [support, h]

/-- Expected support `expSup(α)` of `α` in `DB`: sum of `maxPr_S(α)` over all `S ∈ DB`
(Section 2). -/
public noncomputable def expSup (DB : UncertainDB ι) (α : Pattern ι) : ℝ :=
  (DB.map (fun S ↦ S.maxPrSeq α)).sum

/-- Equation expressing `expSup` as the sum of `maxPrSeq` over `DB`. -/
public theorem expSup_eq (DB : UncertainDB ι) (α : Pattern ι) :
    expSup DB α = (DB.map (fun S ↦ S.maxPrSeq α)).sum := by rfl

/-- `expSup` is nonnegative. -/
public theorem expSup_nonneg (DB : UncertainDB ι) (α : Pattern ι) : 0 ≤ expSup DB α :=
  List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨S, _, rfl⟩
    exact S.maxPrSeq_nonneg α

/-- `expSup` is additive under database concatenation `DB ++ ΔDB`. -/
public theorem expSup_append (DB₁ DB₂ : UncertainDB ι) (α : Pattern ι) :
    expSup (DB₁ ++ DB₂) α = expSup DB₁ α + expSup DB₂ α := by
  simp [expSup]

/-- `expSup` of a pattern is `0` when the pattern occurs in no sequence of `DB`. -/
public theorem expSup_eq_zero_of_not_occurs {DB : UncertainDB ι} {α : Pattern ι}
    (h : ∀ S ∈ DB, ¬ S.OccursIn α) : expSup DB α = 0 := by
  unfold expSup
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨S, hS, rfl⟩
  exact (S.maxPrSeq_eq_zero_iff α).mpr (h S hS)

/-- If `0 < expSup DB α`, then `α` occurs in at least one sequence of `DB`. -/
public theorem exists_occursIn_of_expSup_pos {DB : UncertainDB ι} {α : Pattern ι}
    (h : 0 < expSup DB α) : ∃ S ∈ DB, S.OccursIn α := by
  by_contra hnone
  push Not at hnone
  have h0 := expSup_eq_zero_of_not_occurs hnone
  linarith

/-- Sequence weight `sWeight(α)` (Section 2): sum of item weights in `α` divided by `|α|`. -/
public noncomputable def sWeight (w : ι → ℝ) (α : Pattern ι) : ℝ :=
  (α.events.map (fun e ↦ ∑ i ∈ e, w i)).sum / (α.itemLength : ℝ)

/-- Equation expressing `sWeight` as average item weight across events of `α`. -/
public theorem sWeight_eq (w : ι → ℝ) (α : Pattern ι) :
    sWeight w α = (α.events.map (fun e ↦ ∑ i ∈ e, w i)).sum / (α.itemLength : ℝ) := by rfl

/-- `sWeight` is nonnegative when item weights are nonnegative. -/
public theorem sWeight_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (α : Pattern ι) :
    0 ≤ sWeight w α := by
  unfold sWeight
  apply div_nonneg
  · exact List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ hw i
  · exact Nat.cast_nonneg _

/-- Weighted expected support `WES(α) = expSup(α) * sWeight(α)` (Section 3). -/
public noncomputable def WES (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) : ℝ :=
  expSup DB α * sWeight w α

/-- Equation expressing `WES` as `expSup * sWeight`. -/
public theorem wes_eq (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    WES DB w α = expSup DB α * sWeight w α := by rfl

/-- `WES` is nonnegative when item weights are nonnegative. -/
public theorem wes_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (DB : UncertainDB ι) (α : Pattern ι) :
    0 ≤ WES DB w α :=
  mul_nonneg (expSup_nonneg DB α) (sWeight_nonneg hw α)

/-- `WES` is additive under database concatenation `DB ++ ΔDB`. -/
public theorem wes_append (DB₁ DB₂ : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    WES (DB₁ ++ DB₂) w α = WES DB₁ w α + WES DB₂ w α := by
  simp [WES, expSup_append, add_mul]

/-- Total occurrence frequency `f_i` of item `i` across all events in `DB` (Section 3). -/
public noncomputable def itemFreq (DB : UncertainDB ι) (i : ι) : ℕ := by
  classical
  exact (DB.map (fun S ↦ (S.events.filter (fun e ↦ i ∈ e.items)).length)).sum

/-- Finite set of all distinct items appearing in `DB`. -/
public def dbItems [DecidableEq ι] (DB : UncertainDB ι) : Finset ι :=
  DB.foldr (fun S acc ↦ S.events.foldr (fun e acc' ↦ e.items ∪ acc') acc) ∅

/-- Membership in `dbItems DB`. -/
public theorem mem_dbItems_iff [DecidableEq ι] (DB : UncertainDB ι) (i : ι) :
    i ∈ dbItems DB ↔ ∃ S ∈ DB, ∃ e ∈ S.events, i ∈ e.items := by
  unfold dbItems
  induction DB with
  | nil => simp
  | cons S rest ih =>
    have hfold : ∀ (evs : List (UncertainEvent ι)) (acc : Finset ι),
        i ∈ evs.foldr (fun e acc' ↦ e.items ∪ acc') acc ↔
          (∃ e ∈ evs, i ∈ e.items) ∨ i ∈ acc := by
      intro evs acc
      induction evs with
      | nil => simp
      | cons e es ihe =>
        simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ihe,
          or_assoc]
    simp only [List.foldr_cons, hfold, ih, List.mem_cons, exists_eq_or_imp]

/-- Weighted arithmetic mean `WAM` of item weights in `DB` (Section 3). -/
public noncomputable def WAM [DecidableEq ι] (DB : UncertainDB ι) (w : ι → ℝ) : ℝ :=
  (∑ i ∈ dbItems DB, w i * (itemFreq DB i : ℝ)) /
    (∑ i ∈ dbItems DB, (itemFreq DB i : ℝ))

/-- Minimum weighted expected support threshold `minWES = min_sup * |DB| * WAM * wgtFct`
(Section 3). -/
public noncomputable def minWES [DecidableEq ι] (DB : UncertainDB ι) (w : ι → ℝ)
    (minSup wgtFct : ℝ) : ℝ :=
  minSup * (DB.length : ℝ) * WAM DB w * wgtFct

end DatabaseMeasures

end Papers.arxiv_2404_01347
