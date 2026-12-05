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
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Forall2
public import Mathlib.Order.Fin.Basic

/-!
# Uncertain Sequential Pattern Mining: Patterns and Canonical Extensions

Sequential patterns (ordered lists of nonempty itemsets), sequence/itemset extensions
(`ExtKind`, `ExtStep`), the subsequence relation `Pattern.IsSubsequence`, and canonical
lexicographical extension steps `Pattern.toSteps` with prefix-extension order
`Pattern.IsPrefixExt`, from Sections 2–3 of Roy et al., *Mining Sequential Patterns in
Uncertain Databases Using Hierarchical Index Structure* (`arXiv:2404.01347`).

## Main definitions

- `listMaxReal`: nonnegative real list maximum.
- `ExtKind`, `ExtStep`: sequence (`s-extension`) and itemset (`i-extension`) steps.
- `Pattern`: ordered list of nonempty finite itemsets with `itemLength`, `itemsFinset`,
  `lastEvent`, `IsSubsequence`, `extend`, `toSteps`, `ofSteps`, `IsPrefixExt`, `init`,
  and `lastStep?`.
-/

public section

namespace Papers.arxiv_2404_01347

universe u

/-! ### List Maximum Helper on Nonnegative Reals -/

/-- Maximum of a list of real numbers bounded below by `0` (returns `0` on the empty list). -/
public def listMaxReal (l : List ℝ) : ℝ :=
  l.foldr max 0

/-- The list maximum of the empty list is `0`. -/
@[simp]
public theorem listMaxReal_nil : listMaxReal [] = 0 := by rfl

/-- The list maximum of a cons list is `max x (listMaxReal xs)`. -/
@[simp]
public theorem listMaxReal_cons (x : ℝ) (xs : List ℝ) :
    listMaxReal (x :: xs) = max x (listMaxReal xs) := by rfl

/-- The list maximum is always nonnegative. -/
public theorem listMaxReal_nonneg (l : List ℝ) : 0 ≤ listMaxReal l := by
  induction l with
  | nil => simp
  | cons x xs ih => exact le_trans ih (le_max_right x _)

/-- Every element of a list is bounded above by `listMaxReal`. -/
public theorem le_listMaxReal {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ listMaxReal l := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact le_max_left _ _
    · exact le_trans (ih hys) (le_max_right _ _)

/-- `listMaxReal l ≤ B` whenever `0 ≤ B` and every element of `l` is at most `B`. -/
public theorem listMaxReal_le {l : List ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ l, x ≤ B) :
    listMaxReal l ≤ B := by
  induction l with
  | nil => simpa using hB
  | cons y ys ih =>
    exact max_le (h y List.mem_cons_self)
      (ih fun z hz ↦ h z (List.mem_cons_of_mem y hz))

/-- `listMaxReal` is monotone under list inclusion. -/
public theorem listMaxReal_mono_subset {l₁ l₂ : List ℝ} (h : ∀ x ∈ l₁, x ∈ l₂) :
    listMaxReal l₁ ≤ listMaxReal l₂ :=
  listMaxReal_le (listMaxReal_nonneg l₂) fun x hx ↦ le_listMaxReal (h x hx)

/-- `listMaxReal` distributes over list append as `max`. -/
public theorem listMaxReal_append (l₁ l₂ : List ℝ) :
    listMaxReal (l₁ ++ l₂) = max (listMaxReal l₁) (listMaxReal l₂) := by
  induction l₁ with
  | nil => simp [max_eq_right (listMaxReal_nonneg l₂)]
  | cons x xs ih => simp [ih, max_assoc]

/-- If `listMaxReal l > 0`, then some element of `l` achieves `listMaxReal l`. -/
public theorem exists_eq_listMaxReal_of_pos {l : List ℝ} (h : 0 < listMaxReal l) :
    ∃ x ∈ l, x = listMaxReal l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [listMaxReal_cons] at h ⊢
    rcases le_total y (listMaxReal ys) with hy | hy
    · rw [max_eq_right hy] at h ⊢
      obtain ⟨x, hx, hxeq⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem y hx, hxeq⟩
    · rw [max_eq_left hy]
      exact ⟨y, List.mem_cons_self, rfl⟩

/-! ### Sequential Patterns and Extensions -/

/-- Kind of single-item extension of a sequential pattern (Section 2). -/
public inductive ExtKind : Type
  /-- Sequence extension (`s-extension`): appends a new singleton event. -/
  | sExt
  /-- Itemset extension (`i-extension`): inserts an item into the last event. -/
  | iExt
  deriving DecidableEq, Repr

/-- A single-item extension step (`s-extension` or `i-extension` with an item). -/
@[ext]
public structure ExtStep (ι : Type u) where
  /-- Whether the item opens a new event or extends the last event. -/
  kind : ExtKind
  /-- The item added by this extension step. -/
  item : ι
  deriving DecidableEq, Repr

/-- A sequential pattern: an ordered list of nonempty finite itemsets (events). -/
@[ext]
public structure Pattern (ι : Type u) where
  /-- Ordered list of events in the pattern. -/
  events : List (Finset ι)
  /-- Every event in a pattern is nonempty. -/
  nonempty_events : ∀ e ∈ events, e.Nonempty

namespace Pattern

variable {ι : Type u}

/-- The empty sequential pattern `⟨⟩`. -/
public def empty : Pattern ι := ⟨[], by simp⟩

/-- The empty pattern has no events. -/
@[simp]
public theorem events_empty : (empty (ι := ι)).events = [] := by rfl

/-- A pattern is nonempty if it contains at least one event. -/
public def Nonempty (α : Pattern ι) : Prop := α.events ≠ []

/-- A pattern is nonempty iff its event list is nonempty. -/
public theorem nonempty_iff (α : Pattern ι) : α.Nonempty ↔ α.events ≠ [] := Iff.rfl

/-- `α = Pattern.empty` iff `α.events = []`. -/
public theorem eq_empty_iff (α : Pattern ι) : α = empty ↔ α.events = [] :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ Pattern.ext h⟩

/-- The singleton pattern `⟨(i)⟩` consisting of one singleton event. -/
public def singleton (i : ι) : Pattern ι :=
  ⟨[{i}], by simp⟩

/-- Events of a singleton pattern. -/
@[simp]
public theorem events_singleton (i : ι) : (singleton i).events = [{i}] := by rfl

/-- Total number of item occurrences `|α|` in a pattern (sum of event cardinalities). -/
public def itemLength (α : Pattern ι) : ℕ :=
  (α.events.map Finset.card).sum

/-- Equation expressing `itemLength` as the sum of event cardinalities. -/
public theorem itemLength_eq (α : Pattern ι) :
    α.itemLength = (α.events.map Finset.card).sum := by rfl

/-- The empty pattern has item length `0`. -/
@[simp]
public theorem itemLength_empty : (empty (ι := ι)).itemLength = 0 := by rfl

/-- The singleton pattern has item length `1`. -/
@[simp]
public theorem itemLength_singleton (i : ι) : (singleton i).itemLength = 1 := by
  simp [singleton, itemLength]

/-- A pattern has positive item length iff it is nonempty. -/
public theorem itemLength_pos_iff (α : Pattern ι) : 0 < α.itemLength ↔ α.Nonempty := by
  constructor
  · intro h hnil
    simp [itemLength, hnil] at h
  · intro hne
    cases h : α.events with
    | nil => exact (hne h).elim
    | cons e es =>
      have he : e.Nonempty := α.nonempty_events e (by simp [h])
      have hcard : 0 < e.card := Finset.card_pos.mpr he
      simp only [itemLength, h, List.map_cons, List.sum_cons]
      omega

/-- The last event of a pattern, if it is nonempty. -/
public def lastEvent (α : Pattern ι) : Option (Finset ι) :=
  α.events.getLast?

/-- Equation expressing `lastEvent` via `List.getLast?`. -/
public theorem lastEvent_eq (α : Pattern ι) : α.lastEvent = α.events.getLast? := by rfl

/-- `lastEvent` is `some` iff the pattern is nonempty. -/
public theorem lastEvent_isSome_iff (α : Pattern ι) : α.lastEvent.isSome ↔ α.Nonempty := by
  simp [lastEvent, Nonempty]

/-- The finite set of all distinct items occurring in a pattern. -/
public def itemsFinset [DecidableEq ι] (α : Pattern ι) : Finset ι :=
  α.events.foldr (· ∪ ·) ∅

/-- Membership in `α.itemsFinset`. -/
public theorem mem_itemsFinset_iff [DecidableEq ι] (α : Pattern ι) (i : ι) :
    i ∈ α.itemsFinset ↔ ∃ e ∈ α.events, i ∈ e := by
  unfold itemsFinset
  induction α.events with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

/-- `α` is a subsequence of `β` (`α ⊆ β`) if the events of `α` embed as subsets into a
strictly increasing sublist of the events of `β`. -/
public def IsSubsequence (α β : Pattern ι) : Prop :=
  List.SublistForall₂ (· ⊆ ·) α.events β.events

/-- Characterization of `IsSubsequence` via `List.SublistForall₂`. -/
public theorem isSubsequence_iff (α β : Pattern ι) :
    α.IsSubsequence β ↔ List.SublistForall₂ (· ⊆ ·) α.events β.events := Iff.rfl

/-- Subsequence is reflexive. -/
public theorem IsSubsequence.refl (α : Pattern ι) : α.IsSubsequence α := by
  unfold IsSubsequence
  induction α.events with
  | nil => exact List.SublistForall₂.nil
  | cons e es ih => exact List.SublistForall₂.cons Finset.Subset.rfl ih

/-- Transitivity of `List.SublistForall₂` along a relational composition. -/
public theorem sublistForall₂_trans {α β γ : Type*} {R₁ : α → β → Prop} {R₂ : β → γ → Prop}
    {R₃ : α → γ → Prop} (htr : ∀ a b c, R₁ a b → R₂ b c → R₃ a c)
    {l₁ : List α} {l₂ : List β} {l₃ : List γ}
    (h₁ : List.SublistForall₂ R₁ l₁ l₂) (h₂ : List.SublistForall₂ R₂ l₂ l₃) :
    List.SublistForall₂ R₃ l₁ l₃ := by
  induction h₂ generalizing l₁ with
  | nil => cases h₁; exact List.SublistForall₂.nil
  | cons hbc _ ih =>
    cases h₁ with
    | nil => exact List.SublistForall₂.nil
    | cons hab h₁' => exact List.SublistForall₂.cons (htr _ _ _ hab hbc) (ih h₁')
    | cons_right h₁' => exact List.SublistForall₂.cons_right (ih h₁')
  | cons_right _ ih => exact List.SublistForall₂.cons_right (ih h₁)

/-- Subsequence is transitive. -/
public theorem IsSubsequence.trans {α β γ : Pattern ι}
    (h₁ : α.IsSubsequence β) (h₂ : β.IsSubsequence γ) : α.IsSubsequence γ := by
  unfold IsSubsequence at h₁ h₂ ⊢
  exact sublistForall₂_trans
    (R₁ := fun (s t : Finset ι) ↦ s ⊆ t)
    (R₂ := fun (s t : Finset ι) ↦ s ⊆ t)
    (R₃ := fun (s t : Finset ι) ↦ s ⊆ t)
    (fun _ _ _ h12 h23 ↦ Finset.Subset.trans h12 h23) h₁ h₂

/-- Equivalence between `List.SublistForall₂` and existence of a strictly monotone embedding. -/
public theorem sublistForall₂_iff_exists_strictMono {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} :
    List.SublistForall₂ R l₁ l₂ ↔
      ∃ f : Fin l₁.length → Fin l₂.length, StrictMono f ∧ ∀ k, R l₁[k] l₂[f k] := by
  induction l₁ generalizing l₂ with
  | nil =>
    constructor
    · intro _
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · intro _; exact List.SublistForall₂.nil
  | cons a l₁ ih =>
    induction l₂ with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨f, -, -⟩; exact Fin.elim0 (f ⟨0, by simp⟩)
    | cons b l₂ ihl₂ =>
      constructor
      · intro h
        cases h with
        | cons hab hrest =>
          obtain ⟨f, hf, hR⟩ := ih.mp hrest
          refine ⟨Fin.cases ⟨0, by simp⟩ (fun k ↦ (f k).succ), ?_, ?_⟩
          · intro i j
            refine Fin.cases ?_ (fun i' ↦ ?_) i
            · refine Fin.cases (fun h0 ↦ (lt_irrefl _ h0).elim) (fun j' _ ↦ ?_) j
              exact Fin.succ_pos _
            · refine Fin.cases (fun h0 ↦ (Nat.not_lt_zero _ h0).elim) (fun j' hlt ↦ ?_) j
              exact Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp hlt))
          · intro k
            refine Fin.cases ?_ (fun k' ↦ ?_) k
            · simpa using hab
            · simpa using hR k'
        | cons_right hrest =>
          obtain ⟨f, hf, hR⟩ := ihl₂.mp hrest
          refine ⟨fun k ↦ (f k).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hf hij), ?_⟩
          intro k; simpa using hR k
      · rintro ⟨f, hf, hR⟩
        by_cases h0 : (f ⟨0, by simp⟩).val = 0
        · apply List.SublistForall₂.cons
          · have h0' := hR ⟨0, by simp⟩
            have hget1 : (a :: l₁)[(⟨0, by simp⟩ : Fin (a :: l₁).length)] = a := rfl
            have hget2 : (b :: l₂)[f ⟨0, by simp⟩] = b := by
              change (b :: l₂)[(f ⟨0, by simp⟩).val] = b
              simp only [h0, List.getElem_cons_zero]
            rwa [hget1, hget2] at h0'
          · apply ih.mpr
            have hpos : ∀ k : Fin l₁.length, 0 < (f k.succ).val := fun k ↦ by
              have hlt := hf (show (⟨0, by simp⟩ : Fin (l₁.length + 1)) < k.succ from
                Fin.succ_pos k)
              exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
            refine ⟨fun k ↦ ⟨(f k.succ).val - 1, by
              have hlt : (f k.succ).val < l₂.length + 1 := (f k.succ).isLt
              have hp := hpos k; omega⟩, ?_, ?_⟩
            · intro i j hij
              have h1 := hf (Fin.succ_lt_succ_iff.mpr hij)
              have hi := hpos i
              change (f i.succ).val - 1 < (f j.succ).val - 1
              omega
            · intro k
              have hk := hR k.succ
              have hp := hpos k
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
              have hm_lt : m < l₂.length := by
                have hlt' : (f k.succ).val < l₂.length + 1 := (f k.succ).isLt
                omega
              have hget1 : (a :: l₁)[k.succ] = l₁[k] := rfl
              have hget2 : (b :: l₂)[f k.succ] = l₂[m]'hm_lt := by
                change (b :: l₂)[(f k.succ).val] = l₂[m]'hm_lt
                simp [hm]
              have hsub1 : (f k.succ).val - 1 = m := by omega
              rw [hget1, hget2] at hk
              simpa [hsub1] using hk
        · apply List.SublistForall₂.cons_right
          apply ihl₂.mpr
          have hpos : ∀ k : Fin (l₁.length + 1), 0 < (f k).val := fun k ↦ by
            by_cases hk0 : k.val = 0
            · have hk : k = ⟨0, by simp⟩ := Fin.ext hk0
              rw [hk]; omega
            · have hlt := hf (show (⟨0, by simp⟩ : Fin (l₁.length + 1)) < k from
                Nat.pos_of_ne_zero hk0)
              omega
          refine ⟨fun k ↦ ⟨(f k).val - 1, by
            have hlt : (f k).val < l₂.length + 1 := (f k).isLt
            have hp := hpos k; omega⟩, ?_, ?_⟩
          · intro i j hij
            have h1 := hf hij
            have hi := hpos i
            change (f i).val - 1 < (f j).val - 1
            omega
          · intro k
            have hk := hR k
            have hp := hpos k
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
            have hm_lt : m < l₂.length := by
              have hlt' : (f k).val < l₂.length + 1 := (f k).isLt
              omega
            have hget2 : (b :: l₂)[f k] = l₂[m]'hm_lt := by
              change (b :: l₂)[(f k).val] = l₂[m]'hm_lt
              simp [hm]
            have hsub1 : (f k).val - 1 = m := by omega
            rw [hget2] at hk
            simpa [hsub1] using hk

/-- Subsequence characterization via strictly monotone event embeddings. -/
public theorem isSubsequence_iff_exists_strictMono (α β : Pattern ι) :
    α.IsSubsequence β ↔
      ∃ f : Fin α.events.length → Fin β.events.length,
        StrictMono f ∧ ∀ k, α.events[k] ⊆ β.events[f k] :=
  sublistForall₂_iff_exists_strictMono

private def insertLastEvent [DecidableEq ι] (evs : List (Finset ι)) (i : ι) : List (Finset ι) :=
  match evs with
  | [] => [{i}]
  | [last] => [insert i last]
  | e :: rest => e :: insertLastEvent rest i

private theorem insertLastEvent_nonempty [DecidableEq ι] (evs : List (Finset ι)) (i : ι) :
    insertLastEvent evs i ≠ [] := by
  cases evs with
  | nil => simp [insertLastEvent]
  | cons e rest =>
    cases rest with
    | nil => simp [insertLastEvent]
    | cons _ _ => simp [insertLastEvent]

private theorem insertLastEvent_events_nonempty [DecidableEq ι] {evs : List (Finset ι)} (i : ι)
    (h : ∀ e ∈ evs, e.Nonempty) : ∀ e ∈ insertLastEvent evs i, e.Nonempty := by
  induction evs with
  | nil => simp [insertLastEvent]
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro e he
      simp only [insertLastEvent, List.mem_singleton] at he
      subst he
      exact Finset.insert_nonempty _ _
    | cons b bs =>
      intro e he
      simp only [insertLastEvent, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact h e List.mem_cons_self
      · exact ih (fun e' he' ↦ h e' (List.mem_cons_of_mem a he')) e hrest

private theorem insertLastEvent_append_singleton [DecidableEq ι] (init : List (Finset ι))
    (last : Finset ι) (i : ι) :
    insertLastEvent (init ++ [last]) i = init ++ [insert i last] := by
  induction init with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [insertLastEvent]
    | cons b bs =>
      simp only [List.cons_append] at ih ⊢
      change a :: insertLastEvent (b :: (bs ++ [last])) i = a :: b :: (bs ++ [insert i last])
      rw [ih]

/-- Extend a pattern by one `s-extension` or `i-extension` step. -/
public def extend [DecidableEq ι] (α : Pattern ι) (step : ExtStep ι) : Pattern ι :=
  match step.kind with
  | .sExt =>
    ⟨α.events ++ [{step.item}], by
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact α.nonempty_events e he
      · exact Finset.singleton_nonempty _⟩
  | .iExt =>
    ⟨insertLastEvent α.events step.item,
      insertLastEvent_events_nonempty step.item α.nonempty_events⟩

/-- Events of an `s-extension`. -/
@[simp]
public theorem events_extend_sExt [DecidableEq ι] (α : Pattern ι) (i : ι) :
    (α.extend ⟨.sExt, i⟩).events = α.events ++ [{i}] := by rfl

/-- Events of an `i-extension` when the pattern ends with event `last`. -/
public theorem events_extend_iExt [DecidableEq ι] (α : Pattern ι) (i : ι)
    (init : List (Finset ι)) (last : Finset ι) (h : α.events = init ++ [last]) :
    (α.extend ⟨.iExt, i⟩).events = init ++ [insert i last] := by
  unfold extend
  simp only [h]
  exact insertLastEvent_append_singleton init last i

/-- Extending any pattern yields a nonempty pattern. -/
public theorem extend_nonempty [DecidableEq ι] (α : Pattern ι) (step : ExtStep ι) :
    (α.extend step).Nonempty := by
  unfold extend Nonempty
  cases step.kind with
  | sExt => simp
  | iExt => exact insertLastEvent_nonempty α.events step.item

/-- Item length increases by `1` under `s-extension`. -/
public theorem itemLength_extend_sExt [DecidableEq ι] (α : Pattern ι) (i : ι) :
    (α.extend ⟨.sExt, i⟩).itemLength = α.itemLength + 1 := by
  simp [itemLength]

/-- Item length increases by `1` under `i-extension` by a fresh item in the last event. -/
public theorem itemLength_extend_iExt [DecidableEq ι] (α : Pattern ι) (i : ι)
    (init : List (Finset ι)) (last : Finset ι) (h : α.events = init ++ [last])
    (hi : i ∉ last) :
    (α.extend ⟨.iExt, i⟩).itemLength = α.itemLength + 1 := by
  have hev := events_extend_iExt α i init last h
  simp only [itemLength, hev, h, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton, Finset.card_insert_of_notMem hi]
  omega

/-! #### Canonical Extension Steps and Prefix Order -/

section LinearOrder

variable [LinearOrder ι]

/-- Predicate characterizing canonical extension step lists: if nonempty, the first step is an
`s-extension`, and every `i-extension` has an item strictly greater than the preceding step. -/
public def IsCanonicalSteps : List (ExtStep ι) → Prop
  | [] => True
  | s :: rest =>
    s.kind = .sExt ∧ (s :: rest).IsChain (fun a b ↦ b.kind = .iExt → a.item < b.item)

/-- The empty step list is canonical. -/
@[simp]
public theorem isCanonicalSteps_nil : IsCanonicalSteps (ι := ι) [] := trivial

/-- A singleton step list is canonical iff its step is an `s-extension`. -/
public theorem isCanonicalSteps_singleton_iff (s : ExtStep ι) :
    IsCanonicalSteps [s] ↔ s.kind = .sExt := by
  simp [IsCanonicalSteps]

/-- Any pair of `s-extension` steps is canonical. -/
public theorem isCanonicalSteps_pair_sExt (i j : ι) :
    IsCanonicalSteps [⟨.sExt, i⟩, ⟨.sExt, j⟩] := by
  simp [IsCanonicalSteps]

/-- An `s-extension` followed by a strictly greater `i-extension` is canonical. -/
public theorem isCanonicalSteps_pair_iExt {i j : ι} (h : i < j) :
    IsCanonicalSteps [⟨.sExt, i⟩, ⟨.iExt, j⟩] := by
  simp [IsCanonicalSteps, h]

private theorem isChain_of_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih h.2⟩

/-- Every prefix of a canonical step list is canonical. -/
public theorem isCanonicalSteps_of_prefix {p s : List (ExtStep ι)}
    (hp : p <+: s) (hs : IsCanonicalSteps s) : IsCanonicalSteps p := by
  rcases hp with ⟨t, rfl⟩
  cases p with
  | nil => trivial
  | cons a p' =>
    rcases hs with ⟨ha, hchain⟩
    exact ⟨ha, isChain_of_append hchain⟩

/-- Canonical step list of a single nonempty event, sorted in ascending item order. -/
private def eventToSteps (e : Finset ι) : List (ExtStep ι) :=
  match e.sort (· ≤ ·) with
  | [] => []
  | x :: xs => ⟨.sExt, x⟩ :: xs.map (fun y ↦ ⟨.iExt, y⟩)

/-- Canonical sequence of extension steps representing a pattern (items within each event
ordered ascending via `[LinearOrder ι]`, matching Section 3.2 step 1). -/
public def toSteps (α : Pattern ι) : List (ExtStep ι) :=
  α.events.flatMap eventToSteps

/-- Reconstruct a pattern by folding extension steps from the empty pattern. -/
public def ofSteps (steps : List (ExtStep ι)) : Pattern ι :=
  steps.foldl Pattern.extend Pattern.empty

/-- `ofSteps` folds `Pattern.extend` starting from `Pattern.empty`. -/
public theorem ofSteps_eq (steps : List (ExtStep ι)) :
    ofSteps steps = steps.foldl Pattern.extend Pattern.empty := by rfl

/-- `ofSteps` on the empty step list returns `Pattern.empty`. -/
@[simp]
public theorem ofSteps_nil : ofSteps (ι := ι) [] = empty := by rfl

/-- `ofSteps` distributes over list append as folding `extend`. -/
public theorem ofSteps_append (l₁ l₂ : List (ExtStep ι)) :
    ofSteps (l₁ ++ l₂) = l₂.foldl Pattern.extend (ofSteps l₁) := by
  simp [ofSteps]

private theorem eventToSteps_length (e : Finset ι) :
    (eventToSteps e).length = e.card := by
  unfold eventToSteps
  have hlen : (e.sort (· ≤ ·)).length = e.card := Finset.length_sort _
  cases hs : e.sort (· ≤ ·) with
  | nil => rw [hs] at hlen; simpa using hlen
  | cons x xs => rw [hs] at hlen; simpa using hlen

private theorem eventToSteps_ne_nil {e : Finset ι} (he : e.Nonempty) :
    eventToSteps e ≠ [] := by
  intro h
  have hlen := eventToSteps_length e
  rw [h, List.length_nil] at hlen
  exact (Finset.card_pos.mpr he).ne' hlen.symm

private theorem eventToSteps_head {e : Finset ι} (he : e.Nonempty) :
    ∃ x xs, e.sort (· ≤ ·) = x :: xs ∧
      eventToSteps e = ⟨.sExt, x⟩ :: xs.map (fun y ↦ ⟨.iExt, y⟩) := by
  cases hs : e.sort (· ≤ ·) with
  | nil =>
    have hlen : (e.sort (· ≤ ·)).length = e.card := Finset.length_sort _
    rw [hs] at hlen
    exact ((Finset.card_pos.mpr he).ne' hlen.symm).elim
  | cons x xs =>
    exact ⟨x, xs, rfl, by simp [eventToSteps, hs]⟩

private theorem pairwise_lt_sort (e : Finset ι) : (e.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (e.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort e (· ≤ ·)
  have hnd : (e.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup e (· ≤ ·)
  exact (hle.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2

private theorem isChain_eventToSteps (e : Finset ι) :
    (eventToSteps e).IsChain (fun a b ↦ b.kind = .iExt → a.item < b.item) := by
  unfold eventToSteps
  have hpw : (e.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort e
  cases hs : e.sort (· ≤ ·) with
  | nil => simp
  | cons x xs =>
    rw [hs] at hpw
    have hch : (x :: xs).IsChain (· < ·) := List.Pairwise.isChain hpw
    clear hs hpw
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons]
      rw [List.isChain_cons_cons] at hch ⊢
      refine ⟨fun _ ↦ hch.1, ?_⟩
      have hsub := ih y hch.2
      cases ys with
      | nil => simp
      | cons z zs =>
        simp only [List.map_cons, List.isChain_cons_cons] at hsub ⊢
        exact hsub

private theorem isChain_append_sExt {l₁ l₂ : List (ExtStep ι)}
    (h₁ : l₁.IsChain (fun a b ↦ b.kind = .iExt → a.item < b.item))
    (h₂ : l₂.IsChain (fun a b ↦ b.kind = .iExt → a.item < b.item))
    (hhead : ∀ s rest, l₂ = s :: rest → s.kind = .sExt) :
    (l₁ ++ l₂).IsChain (fun a b ↦ b.kind = .iExt → a.item < b.item) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b rest =>
        simp only [List.singleton_append, List.isChain_cons_cons]
        refine ⟨fun hb ↦ ?_, h₂⟩
        have := hhead b rest rfl
        rw [this] at hb
        cases hb
    | cons b t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

/-- `α.toSteps` is always canonical. -/
public theorem isCanonicalSteps_toSteps (α : Pattern ι) : IsCanonicalSteps α.toSteps := by
  unfold toSteps
  rcases α with ⟨evs, hne⟩
  induction evs with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons]
    have he : e.Nonempty := hne e List.mem_cons_self
    obtain ⟨x, xs, _, heq⟩ := eventToSteps_head he
    have hch_e := isChain_eventToSteps e
    have hes_ih := ih (fun e' he' ↦ hne e' (List.mem_cons_of_mem e he'))
    have hch_es : (es.flatMap eventToSteps).IsChain
        (fun a b ↦ b.kind = .iExt → a.item < b.item) := by
      cases hflat : es.flatMap eventToSteps with
      | nil => simp
      | cons s rs =>
        rw [hflat] at hes_ih
        exact hes_ih.2
    have hhead_es : ∀ s rest, es.flatMap eventToSteps = s :: rest → s.kind = .sExt := by
      intro s rest hflat
      rw [hflat] at hes_ih
      exact hes_ih.1
    have hch_all := isChain_append_sExt hch_e hch_es hhead_es
    rw [heq] at hch_all ⊢
    exact ⟨rfl, hch_all⟩

/-- The length of `α.toSteps` equals `α.itemLength`. -/
public theorem length_toSteps (α : Pattern ι) : α.toSteps.length = α.itemLength := by
  unfold toSteps itemLength
  simp [List.length_flatMap, eventToSteps_length]

/-- `toSteps` of the empty pattern is `[]`. -/
@[simp]
public theorem toSteps_empty : (empty (ι := ι)).toSteps = [] := by rfl

/-- `α.toSteps = []` iff `α = Pattern.empty`. -/
public theorem toSteps_eq_nil_iff (α : Pattern ι) : α.toSteps = [] ↔ α = empty := by
  constructor
  · intro h
    have hlen : α.itemLength = 0 := by rw [← length_toSteps, h]; rfl
    have hnil : α.events = [] := by
      by_contra hne
      have hpos := (itemLength_pos_iff α).mpr hne
      omega
    exact (eq_empty_iff α).mpr hnil
  · rintro rfl; rfl

/-- `α.toSteps ≠ []` iff `α` is nonempty. -/
public theorem toSteps_ne_nil_iff (α : Pattern ι) : α.toSteps ≠ [] ↔ α.Nonempty := by
  rw [ne_eq, toSteps_eq_nil_iff, nonempty_iff, ne_eq, eq_empty_iff]

private theorem foldl_iExt_events (init : List (Finset ι)) (base : Finset ι)
    (hinit : ∀ e ∈ init ++ [base], e.Nonempty) (xs : List ι) :
    ((xs.map fun y ↦ (⟨.iExt, y⟩ : ExtStep ι)).foldl Pattern.extend
      ⟨init ++ [base], hinit⟩).events =
      init ++ [xs.foldl (fun s y ↦ insert y s) base] := by
  induction xs generalizing base with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hev : (Pattern.extend ⟨init ++ [base], hinit⟩ ⟨.iExt, y⟩).events =
        init ++ [insert y base] :=
      events_extend_iExt ⟨init ++ [base], hinit⟩ y init base rfl
    have hpat : Pattern.extend ⟨init ++ [base], hinit⟩ ⟨.iExt, y⟩ =
        ⟨init ++ [insert y base], by
          rw [← hev]
          exact (Pattern.extend ⟨init ++ [base], hinit⟩ ⟨.iExt, y⟩).nonempty_events⟩ :=
      Pattern.ext hev
    rw [hpat]
    exact ih (insert y base) _

private theorem foldl_insert_eq_toFinset (xs : List ι) (base : Finset ι) :
    xs.foldl (fun s y ↦ insert y s) base = xs.toFinset ∪ base := by
  induction xs generalizing base with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.toFinset_cons, ih]
    ext z
    simp [or_comm]

private theorem foldl_eventToSteps (α : Pattern ι) (e : Finset ι) (he : e.Nonempty) :
    ((eventToSteps e).foldl Pattern.extend α).events = α.events ++ [e] := by
  obtain ⟨x, xs, hsort, heq⟩ := eventToSteps_head he
  rw [heq, List.foldl_cons]
  have hne_ext : ∀ e' ∈ α.events ++ [{x}], e'.Nonempty := by
    rw [← events_extend_sExt α x]
    exact (α.extend ⟨.sExt, x⟩).nonempty_events
  have hstep : α.extend ⟨.sExt, x⟩ = ⟨α.events ++ [{x}], hne_ext⟩ :=
    Pattern.ext (events_extend_sExt α x)
  rw [hstep, foldl_iExt_events α.events {x} hne_ext xs, foldl_insert_eq_toFinset]
  congr 1
  congr 1
  ext z
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
  have hmem : z ∈ e.sort (· ≤ ·) ↔ z ∈ e := Finset.mem_sort (· ≤ ·)
  rw [← hmem, hsort, List.mem_cons, or_comm]

/-- `ofSteps` is a left inverse to `toSteps`. -/
public theorem ofSteps_toSteps (α : Pattern ι) : ofSteps α.toSteps = α := by
  apply Pattern.ext
  unfold ofSteps toSteps
  suffices h : ∀ (evs : List (Finset ι)) (hne : ∀ e ∈ evs, e.Nonempty) (acc : Pattern ι),
      ((evs.flatMap eventToSteps).foldl Pattern.extend acc).events = acc.events ++ evs by
    simpa [empty] using h α.events α.nonempty_events empty
  intro evs
  induction evs with
  | nil => intro _ acc; simp
  | cons e es ih =>
    intro hne acc
    simp only [List.flatMap_cons, List.foldl_append]
    rw [ih (fun e' he' ↦ hne e' (List.mem_cons_of_mem e he'))]
    rw [foldl_eventToSteps acc e (hne e List.mem_cons_self), List.append_assoc,
      List.singleton_append]

/-- `toSteps` is injective on patterns. -/
public theorem toSteps_injective : Function.Injective (toSteps (ι := ι)) := by
  intro α β h
  have := congrArg ofSteps h
  rwa [ofSteps_toSteps, ofSteps_toSteps] at this

private theorem sort_insert_of_gt {s : Finset ι} {y : ι} (h : ∀ z ∈ s, z < y) :
    (insert y s).sort (· ≤ ·) = s.sort (· ≤ ·) ++ [y] := by
  have hperm : ((insert y s).sort (· ≤ ·)).Perm (s.sort (· ≤ ·) ++ [y]) := by
    have hnot : y ∉ s := fun hy ↦ lt_irrefl y (h y hy)
    have h1 := Finset.sort_perm_toList (insert y s) (· ≤ ·)
    have h2 : (insert y s).toList.Perm (y :: s.toList) := Finset.toList_insert hnot
    have h3 : (y :: s.toList).Perm (s.toList ++ [y]) := (List.perm_append_singleton y s.toList).symm
    have h4 := List.Perm.append_right [y] (Finset.sort_perm_toList s (· ≤ ·)).symm
    exact h1.trans (h2.trans (h3.trans h4))
  refine hperm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hab hba)
    (Finset.pairwise_sort _ (· ≤ ·)) ?_
  rw [List.pairwise_append]
  refine ⟨Finset.pairwise_sort _ (· ≤ ·), by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  exact le_of_lt (h a ((Finset.mem_sort _).mp ha))

omit [LinearOrder ι] in
private theorem getLast_map_iExt {ys : List ι} (hne : ys ≠ []) :
    ((ys.map fun y ↦ (⟨.iExt, y⟩ : ExtStep ι)).getLast (by simpa using hne)).item =
      ys.getLast hne := by
  induction ys with
  | nil => exact (hne rfl).elim
  | cons y rest ih =>
    cases rest with
    | nil => rfl
    | cons z zs =>
      simp only [List.map_cons, List.getLast_cons (by simp : (z :: zs) ≠ []),
        List.getLast_cons (by simp :
          (⟨.iExt, z⟩ : ExtStep ι) :: zs.map (fun y ↦ ⟨.iExt, y⟩) ≠ [])]
      exact ih (by simp)

private theorem isChain_of_suffix {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => simpa using h
  | cons a t ih =>
    cases h1 : t ++ l₂ with
    | nil =>
      have : l₂ = [] := (List.append_eq_nil_iff.mp h1).2
      simp [this]
    | cons b r =>
      rw [List.cons_append, h1, List.isChain_cons_cons] at h
      exact ih (h1 ▸ h.2)

/-- Appending a canonical extension step to `α.toSteps` equals `(α.extend step).toSteps`. -/
public theorem toSteps_extend_of_canonical (α : Pattern ι) (step : ExtStep ι)
    (hcan : IsCanonicalSteps (α.toSteps ++ [step])) :
    (α.extend step).toSteps = α.toSteps ++ [step] := by
  cases hkind : step.kind with
  | sExt =>
    have hstep : step = ⟨.sExt, step.item⟩ := by cases step; cases hkind; rfl
    rw [hstep]
    unfold toSteps
    simp only [events_extend_sExt, List.flatMap_append, List.flatMap_singleton]
    congr 1
    simp [eventToSteps, Finset.sort_singleton]
  | iExt =>
    have hstep : step = ⟨.iExt, step.item⟩ := by cases step; cases hkind; rfl
    rw [hstep] at hcan ⊢
    cases hne : α.events.reverse with
    | nil =>
      have hα : α = empty := (eq_empty_iff α).mpr (List.reverse_eq_nil_iff.mp hne)
      rw [hα, toSteps_empty, List.nil_append] at hcan
      rcases hcan with ⟨hcontra, _⟩
      cases hcontra
    | cons last revInit =>
      have hev : α.events = revInit.reverse ++ [last] := by
        have := congrArg List.reverse hne
        simpa using this
      have hlast_ne : last.Nonempty := α.nonempty_events last (by rw [hev]; simp)
      obtain ⟨x, xs, hsort, heq⟩ := eventToSteps_head hlast_ne
      have hsteps_α : α.toSteps = revInit.reverse.flatMap eventToSteps ++ eventToSteps last := by
        unfold toSteps; rw [hev, List.flatMap_append, List.flatMap_singleton]
      have hlt_all : ∀ z ∈ last, z < step.item := by
        have hne_ts : α.toSteps ≠ [] := by
          rw [hsteps_α]; simp [eventToSteps_ne_nil hlast_ne]
        have hlast_step : α.toSteps.getLast hne_ts =
            (eventToSteps last).getLast (eventToSteps_ne_nil hlast_ne) := by
          simp only [hsteps_α]
          exact List.getLast_append_of_ne_nil _ (eventToSteps_ne_nil hlast_ne)
        have hlt_last : ((eventToSteps last).getLast (eventToSteps_ne_nil hlast_ne)).item <
            step.item := by
          let si : ExtStep ι := ⟨.iExt, step.item⟩
          have hch_tail : (α.toSteps ++ [si]).IsChain
              (fun a b ↦ b.kind = .iExt → a.item < b.item) := by
            cases hts : α.toSteps ++ [si] with
            | nil => simp at hts
            | cons a t => rw [hts] at hcan; exact hcan.2
          have hsplit_ts : α.toSteps ++ [si] =
              α.toSteps.dropLast ++ [α.toSteps.getLast hne_ts, si] := by
            rw [show [α.toSteps.getLast hne_ts, si] =
              [α.toSteps.getLast hne_ts] ++ [si] from rfl,
              ← List.append_assoc, List.dropLast_append_getLast hne_ts]
          rw [hsplit_ts] at hch_tail
          have hch2 := isChain_of_suffix hch_tail
          simp only [List.isChain_cons_cons] at hch2
          rw [← hlast_step]
          exact hch2.1 rfl
        have hpw : (last.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort last
        have hmax_eq : ((eventToSteps last).getLast (eventToSteps_ne_nil hlast_ne)).item =
            (last.sort (· ≤ ·)).getLast (by rw [hsort]; simp) := by
          cases xs with
          | nil => simp [heq, hsort]
          | cons y ys =>
            simp only [heq, hsort, List.getLast_cons (by simp : (y :: ys) ≠ []),
              List.getLast_cons (by simp :
                (List.map (fun z ↦ (⟨.iExt, z⟩ : ExtStep ι)) (y :: ys)) ≠ [])]
            exact getLast_map_iExt (by simp)
        intro z hz
        have hz' : z ∈ last.sort (· ≤ ·) := (Finset.mem_sort _).mpr hz
        have hne_s : last.sort (· ≤ ·) ≠ [] := by rw [hsort]; simp
        have hle : z ≤ (last.sort (· ≤ ·)).getLast hne_s := by
          have hsplit : last.sort (· ≤ ·) = (last.sort (· ≤ ·)).dropLast ++
              [(last.sort (· ≤ ·)).getLast hne_s] := (List.dropLast_append_getLast hne_s).symm
          rw [hsplit] at hz' hpw
          simp only [List.mem_append, List.mem_singleton] at hz'
          rcases hz' with hdrop | rfl
          · exact le_of_lt ((List.pairwise_append.mp hpw).2.2 z hdrop _ List.mem_cons_self)
          · exact le_refl _
        exact lt_of_le_of_lt hle (hmax_eq ▸ hlt_last)
      have hev_ext := events_extend_iExt α step.item revInit.reverse last hev
      rw [toSteps, hev_ext, List.flatMap_append, List.flatMap_singleton, hsteps_α,
        List.append_assoc]
      congr 1
      have hsort_ins := sort_insert_of_gt hlt_all
      unfold eventToSteps
      rw [hsort_ins, hsort]
      simp [List.map_append]

/-- `toSteps` is a right inverse to `ofSteps` on canonical step lists. -/
public theorem toSteps_ofSteps {steps : List (ExtStep ι)} (h : IsCanonicalSteps steps) :
    (ofSteps steps).toSteps = steps := by
  induction steps using List.reverseRecOn with
  | nil => simp [ofSteps]
  | append_singleton p s ih =>
    have hp : IsCanonicalSteps p := isCanonicalSteps_of_prefix ⟨[s], rfl⟩ h
    have hof : ofSteps (p ++ [s]) = (ofSteps p).extend s := by
      simp [ofSteps]
    rw [hof]
    have hcan' : IsCanonicalSteps ((ofSteps p).toSteps ++ [s]) := by
      rw [ih hp]; exact h
    rw [toSteps_extend_of_canonical (ofSteps p) s hcan', ih hp]

/-- Prefix-extension order `α ≼_pref β`: `α.toSteps` is a prefix of `β.toSteps`, matching
PrefixSpan / FUSP / USeq-Trie pattern growth. -/
public def IsPrefixExt (α β : Pattern ι) : Prop :=
  α.toSteps <+: β.toSteps

/-- Characterization of `IsPrefixExt` via step-list prefix. -/
public theorem isPrefixExt_iff (α β : Pattern ι) :
    α.IsPrefixExt β ↔ α.toSteps <+: β.toSteps := Iff.rfl

/-- Prefix extension is reflexive. -/
public theorem IsPrefixExt.refl (α : Pattern ι) : α.IsPrefixExt α :=
  List.prefix_refl _

/-- Prefix extension is transitive. -/
public theorem IsPrefixExt.trans {α β γ : Pattern ι}
    (h₁ : α.IsPrefixExt β) (h₂ : β.IsPrefixExt γ) : α.IsPrefixExt γ :=
  List.IsPrefix.trans h₁ h₂

/-- Prefix extension is antisymmetric. -/
public theorem IsPrefixExt.antisymm {α β : Pattern ι}
    (h₁ : α.IsPrefixExt β) (h₂ : β.IsPrefixExt α) : α = β := by
  apply toSteps_injective
  have hlen : α.toSteps.length = β.toSteps.length :=
    le_antisymm h₁.length_le h₂.length_le
  rcases h₁ with ⟨t, ht⟩
  have htnil : t = [] := by
    have := congrArg List.length ht
    simp only [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  simpa [htnil] using ht

/-- `toSteps` of a singleton pattern is `[⟨.sExt, i⟩]`. -/
@[simp]
public theorem toSteps_singleton (i : ι) : (singleton i).toSteps = [⟨.sExt, i⟩] := by
  simp [toSteps, singleton, eventToSteps, Finset.sort_singleton]

/-- Every single canonical extension is a prefix extension. -/
public theorem isPrefixExt_extend (α : Pattern ι) (step : ExtStep ι)
    (hcan : IsCanonicalSteps (α.toSteps ++ [step])) :
    α.IsPrefixExt (α.extend step) := by
  unfold IsPrefixExt
  rw [toSteps_extend_of_canonical α step hcan]
  exact ⟨[step], rfl⟩

/-- Every `s-extension` is a canonical prefix extension. -/
public theorem isPrefixExt_extend_sExt (α : Pattern ι) (i : ι) :
    α.IsPrefixExt (α.extend ⟨.sExt, i⟩) := by
  apply isPrefixExt_extend
  have hcan := isCanonicalSteps_toSteps α
  cases hts : α.toSteps with
  | nil => simp [IsCanonicalSteps]
  | cons a rest =>
    rw [hts] at hcan
    refine ⟨hcan.1, ?_⟩
    exact isChain_append_sExt hcan.2 (by simp) fun s _ hs ↦ by
      simp only [List.cons.injEq] at hs
      rw [← hs.1]

/-- Single extension preserves the subsequence relation. -/
public theorem isSubsequence_extend (α : Pattern ι) (step : ExtStep ι) :
    α.IsSubsequence (α.extend step) := by
  cases hkind : step.kind with
  | sExt =>
    have hstep : step = ⟨.sExt, step.item⟩ := by cases step; cases hkind; rfl
    rw [hstep]
    unfold IsSubsequence
    rw [events_extend_sExt]
    induction α.events with
    | nil => exact List.SublistForall₂.nil
    | cons e es ih => exact List.SublistForall₂.cons Finset.Subset.rfl ih
  | iExt =>
    have hstep : step = ⟨.iExt, step.item⟩ := by cases step; cases hkind; rfl
    rw [hstep]
    cases hrev : α.events.reverse with
    | nil =>
      have hnil : α.events = [] := List.reverse_eq_nil_iff.mp hrev
      unfold IsSubsequence; rw [hnil]; exact List.SublistForall₂.nil
    | cons last revInit =>
      have hev : α.events = revInit.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hev_ext := events_extend_iExt α step.item revInit.reverse last hev
      unfold IsSubsequence
      rw [hev, hev_ext]
      induction revInit.reverse with
      | nil =>
        exact List.SublistForall₂.cons (Finset.subset_insert _ _) List.SublistForall₂.nil
      | cons e es ih =>
        exact List.SublistForall₂.cons Finset.Subset.rfl ih

/-- Every prefix extension is a subsequence. -/
public theorem IsPrefixExt.isSubsequence {α β : Pattern ι} (h : α.IsPrefixExt β) :
    α.IsSubsequence β := by
  rcases h with ⟨tail, htail⟩
  have hβ : β = tail.foldl Pattern.extend α := by
    have := congrArg ofSteps htail
    rw [ofSteps_toSteps] at this
    rw [← this]
    unfold ofSteps
    rw [List.foldl_append]
    have hof : α.toSteps.foldl Pattern.extend empty = α := ofSteps_toSteps α
    rw [hof]
  rw [hβ]
  clear htail hβ
  induction tail generalizing α with
  | nil => exact IsSubsequence.refl α
  | cons s rest ih =>
    simp only [List.foldl_cons]
    exact (isSubsequence_extend α s).trans ih

/-- The parent prefix `α_{m-1}` obtained by dropping the last extension step of `α`. -/
public def init (α : Pattern ι) : Pattern ι :=
  ofSteps α.toSteps.dropLast

/-- The final extension step `(kind, i_m)` of a nonempty pattern `α`, or `none` if `α` is empty. -/
public def lastStep? (α : Pattern ι) : Option (ExtStep ι) :=
  α.toSteps.getLast?

/-- Equation expressing `lastStep?` via `List.getLast?`. -/
public theorem lastStep?_eq (α : Pattern ι) : α.lastStep? = α.toSteps.getLast? := by rfl

/-- `lastStep?` is `some` iff `α` is nonempty. -/
public theorem lastStep?_isSome_iff (α : Pattern ι) : α.lastStep?.isSome ↔ α.Nonempty := by
  unfold lastStep?
  rw [Option.isSome_iff_ne_none, ne_eq, List.getLast?_eq_none_iff, toSteps_eq_nil_iff]
  constructor
  · intro h hnil; exact h ((eq_empty_iff α).mpr hnil)
  · intro h heq; exact h (congrArg events heq)

/-- If `α.lastStep? = some s`, then `α.toSteps = α.init.toSteps ++ [s]`. -/
public theorem toSteps_eq_init_append {α : Pattern ι} {s : ExtStep ι}
    (h : α.lastStep? = some s) :
    α.toSteps = α.init.toSteps ++ [s] := by
  have hne : α.toSteps ≠ [] := by
    intro hnil; simp [lastStep?, hnil] at h
  have hlast : α.toSteps.getLast hne = s := by
    rw [lastStep?, List.getLast?_eq_getLast_of_ne_nil hne] at h
    exact Option.some.inj h
  have hdrop : α.toSteps.dropLast ++ [s] = α.toSteps := by
    rw [← hlast]; exact List.dropLast_append_getLast hne
  have hcan_drop : IsCanonicalSteps α.toSteps.dropLast :=
    isCanonicalSteps_of_prefix ⟨[s], hdrop⟩ (isCanonicalSteps_toSteps α)
  unfold init
  rw [toSteps_ofSteps hcan_drop, hdrop]

/-- Extending `α.init` by `α.lastStep?` recovers `α`. -/
public theorem init_extend_lastStep {α : Pattern ι} {s : ExtStep ι}
    (h : α.lastStep? = some s) :
    α.init.extend s = α := by
  apply toSteps_injective
  have hsteps := toSteps_eq_init_append h
  have hcan : IsCanonicalSteps (α.init.toSteps ++ [s]) := by
    rw [← hsteps]; exact isCanonicalSteps_toSteps α
  rw [toSteps_extend_of_canonical α.init s hcan, ← hsteps]

/-- `α.init` is a prefix extension of `α`. -/
public theorem init_isPrefixExt (α : Pattern ι) : α.init.IsPrefixExt α := by
  cases h : α.lastStep? with
  | none =>
    have hnil : α.toSteps = [] := by
      unfold lastStep? at h
      exact List.getLast?_eq_none_iff.mp h
    simp [IsPrefixExt, init, hnil, ofSteps]
  | some s =>
    rw [IsPrefixExt, toSteps_eq_init_append h]
    exact ⟨[s], rfl⟩

/-- `α.init` has item length one less than `α` when `α` is nonempty. -/
public theorem itemLength_init_add_one {α : Pattern ι} (h : α.Nonempty) :
    α.init.itemLength + 1 = α.itemLength := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((lastStep?_isSome_iff α).mpr h)
  have hsteps := toSteps_eq_init_append hs
  have hlen := congrArg List.length hsteps
  simp only [length_toSteps, List.length_append, List.length_singleton] at hlen
  exact hlen.symm

/-- If the last extension step of `α` is an `i-extension`, then `α.init` is nonempty and
the extended item is strictly greater than every item in `α.init`'s last event. -/
public theorem lt_of_lastStep_iExt {α : Pattern ι} {i : ι}
    (h : α.lastStep? = some ⟨.iExt, i⟩) :
    α.init.Nonempty ∧ ∀ e, α.init.lastEvent = some e → ∀ x ∈ e, x < i := by
  have hsteps := toSteps_eq_init_append h
  have hcan := isCanonicalSteps_toSteps α
  rw [hsteps] at hcan
  have hne_init : α.init.Nonempty := by
    intro hnil
    have h0 : α.init = empty := (eq_empty_iff α.init).mpr hnil
    rw [h0, toSteps_empty, List.nil_append] at hcan
    cases hcan.1
  refine ⟨hne_init, ?_⟩
  intro e he x hx
  cases hrev : α.init.events.reverse with
  | nil => exact (hne_init (List.reverse_eq_nil_iff.mp hrev)).elim
  | cons last revInit =>
    have hev : α.init.events = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    have helast : last = e := by
      rw [lastEvent, hev, List.getLast?_append_of_ne_nil _ (by simp)] at he
      simpa using he
    subst helast
    have hlast_ne : last.Nonempty := α.init.nonempty_events last (by rw [hev]; simp)
    obtain ⟨a, xs, hsort, heq⟩ := eventToSteps_head hlast_ne
    have hts : α.init.toSteps = revInit.reverse.flatMap eventToSteps ++ eventToSteps last := by
      unfold toSteps; rw [hev, List.flatMap_append, List.flatMap_singleton]
    have hne_ts : α.init.toSteps ≠ [] := by
      rw [hts]; simp [eventToSteps_ne_nil hlast_ne]
    let si : ExtStep ι := ⟨.iExt, i⟩
    have hch_all : (α.init.toSteps ++ [si]).IsChain
        (fun a b ↦ b.kind = .iExt → a.item < b.item) := by
      cases h1 : α.init.toSteps ++ [si] with
      | nil => simp at h1
      | cons hd tl => rw [h1] at hcan; exact hcan.2
    have hsplit_ts : α.init.toSteps ++ [si] =
        α.init.toSteps.dropLast ++ [α.init.toSteps.getLast hne_ts, si] := by
      rw [show [α.init.toSteps.getLast hne_ts, si] =
        [α.init.toSteps.getLast hne_ts] ++ [si] from rfl,
        ← List.append_assoc, List.dropLast_append_getLast hne_ts]
    rw [hsplit_ts] at hch_all
    have hch2 := isChain_of_suffix hch_all
    simp only [List.isChain_cons_cons] at hch2
    have hlt_last : ((eventToSteps last).getLast (eventToSteps_ne_nil hlast_ne)).item < i := by
      have hgl : α.init.toSteps.getLast hne_ts =
          (eventToSteps last).getLast (eventToSteps_ne_nil hlast_ne) := by
        simp only [hts]
        exact List.getLast_append_of_ne_nil _ (eventToSteps_ne_nil hlast_ne)
      rw [← hgl]
      exact hch2.1 rfl
    have hmax_eq : ((eventToSteps last).getLast (eventToSteps_ne_nil hlast_ne)).item =
        (last.sort (· ≤ ·)).getLast (by rw [hsort]; simp) := by
      cases xs with
      | nil => simp [heq, hsort]
      | cons y ys =>
        simp only [heq, hsort, List.getLast_cons (by simp : (y :: ys) ≠ []),
          List.getLast_cons (by simp :
            (List.map (fun z ↦ (⟨.iExt, z⟩ : ExtStep ι)) (y :: ys)) ≠ [])]
        exact getLast_map_iExt (by simp)
    have hpw : (last.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort last
    have hx' : x ∈ last.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
    have hne_s : last.sort (· ≤ ·) ≠ [] := by rw [hsort]; simp
    have hsplit : last.sort (· ≤ ·) = (last.sort (· ≤ ·)).dropLast ++
        [(last.sort (· ≤ ·)).getLast hne_s] := (List.dropLast_append_getLast hne_s).symm
    rw [hsplit] at hx' hpw
    simp only [List.mem_append, List.mem_singleton] at hx'
    have hle : x ≤ (last.sort (· ≤ ·)).getLast hne_s := by
      rcases hx' with hdrop | rfl
      · exact le_of_lt ((List.pairwise_append.mp hpw).2.2 x hdrop _ List.mem_cons_self)
      · exact le_refl _
    exact lt_of_le_of_lt hle (hmax_eq ▸ hlt_last)

end LinearOrder

end Pattern

end Papers.arxiv_2404_01347
