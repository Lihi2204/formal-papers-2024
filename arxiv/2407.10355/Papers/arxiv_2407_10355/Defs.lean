module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Order.WellQuasiOrder

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-!
# Preliminaries on Subword-Closed Languages and State Complexity

This module formalizes Section 1 (Preliminaries) of Jérôme Guyot,
*On state complexity for subword-closed languages* (`arXiv:2407.10355`), together with the
dividing-set definitions and facts recalled in Appendix A (`main.tex:209-373, 1139-1151`).

## Main definitions

- `downClosure`, `IsDownwardClosed`: downward closure `↓(L)` under `List.Sublist` (`main.tex:232`)
- `upClosure`, `IsUpwardClosed`: upward closure `↑(L)` under `List.Sublist` (`main.tex:246`)
- `ShuffleWord`, `shuffle`: word and language shuffle (`main.tex:260, 1220`)
- `quotientSet`, `quotientComplexity`, `stateComplexity`: left quotients `ℛ(L)`, `κ(L)`, and
  `sc(L)` (`main.tex:296-314`)
- `IsDividingSet`: dividing sets for a language (`main.tex:366, 1139`)
- `wordAlphabet`, `langAlphabet`, `distinctWord`: letter sets `Σ(u)`, `Σ(L)`, and `V_n`

## Main results

- `sublist_iff_exists_factorization`, `example_subword_abba`: factorization characterization and
  example of subwords (`main.tex:215-225`)
- `isDownwardClosed_iff_compl_isUpwardClosed`: complement duality (`main.tex:288`)
- `wellQuasiOrdered_sublist`, `isRegular_of_isUpwardClosed`, `isRegular_of_isDownwardClosed`:
  Higman's lemma and Haines' theorem (`main.tex:292`)
- `stateComplexity_eq_quotientComplexity`: Myhill–Nerode equality `sc(L) = κ(L)` (`main.tex:312`)
- `quotientComplexity_downClosure_singleton`: `κ(↓(w)) = |w| + 2` (`main.tex:331`)
- `leftQuotient_anti_of_isDownwardClosed`: `x <+ y → L / y ⊆ L / x` (`main.tex:346`)
- `dividingSet_card_le_quotientComplexity`, `dividingSet_card_le_da_states`: dividing-set bounds
-/

public section

namespace Papers.arxiv_2407_10355

open scoped Computability List

variable {α : Type*}

/-! ### Subwords, alphabets, and `V_n` -/

/-- The set of letters occurring in a word `u`, denoted `Σ(u)`. -/
def wordAlphabet (u : List α) : Set α :=
  { a | a ∈ u }

/-- The set of letters occurring in at least one word of a language `L`, denoted `Σ(L)`. -/
def langAlphabet (L : Language α) : Set α :=
  { a | ∃ u ∈ L, a ∈ u }

/-- Membership in `wordAlphabet u`. -/
@[simp]
theorem mem_wordAlphabet {u : List α} {a : α} : a ∈ wordAlphabet u ↔ a ∈ u :=
  Iff.rfl

/-- Membership in `langAlphabet L`. -/
@[simp]
theorem mem_langAlphabet {L : Language α} {a : α} : a ∈ langAlphabet L ↔ ∃ u ∈ L, a ∈ u :=
  Iff.rfl

/-- The empty word has empty alphabet. -/
@[simp]
theorem wordAlphabet_nil : wordAlphabet ([] : List α) = ∅ := by
  ext a
  simp

/-- The alphabet of a concatenation is the union of the alphabets. -/
@[simp]
theorem wordAlphabet_append (u v : List α) :
    wordAlphabet (u ++ v) = wordAlphabet u ∪ wordAlphabet v := by
  ext a
  simp

/-- Monotonicity of `wordAlphabet` under subwords. -/
theorem wordAlphabet_subset_of_sublist {u v : List α} (h : u <+ v) :
    wordAlphabet u ⊆ wordAlphabet v :=
  fun _ ha ↦ h.subset ha

/-- Monotonicity of `langAlphabet` under language inclusion. -/
theorem langAlphabet_mono {L₁ L₂ : Language α} (h : L₁ ≤ L₂) :
    langAlphabet L₁ ⊆ langAlphabet L₂ :=
  fun _ ⟨u, hu, ha⟩ ↦ ⟨u, h hu, ha⟩

/-- The alphabet of a left quotient is contained in the alphabet of the language. -/
theorem langAlphabet_leftQuotient_subset (L : Language α) (x : List α) :
    langAlphabet (L.leftQuotient x) ⊆ langAlphabet L := by
  rintro a ⟨y, hy, ha⟩
  exact ⟨x ++ y, hy, List.mem_append_right x ha⟩

/-- The `n`-letter word `V_n = a_0 a_1 ⋯ a_{n-1}` associated to an embedding `a : Fin n ↪ α`
of `n` distinct letters into `α` (`main.tex:409`). -/
def distinctWord {n : ℕ} (a : Fin n ↪ α) : List α :=
  List.ofFn a

/-- Length of `distinctWord a`. -/
@[simp]
theorem length_distinctWord {n : ℕ} (a : Fin n ↪ α) : (distinctWord a).length = n :=
  List.length_ofFn

/-- All letters of `distinctWord a` are distinct. -/
theorem nodup_distinctWord {n : ℕ} (a : Fin n ↪ α) : (distinctWord a).Nodup := by
  rw [distinctWord, List.nodup_ofFn]
  exact a.injective

/-- Membership in `distinctWord a`. -/
@[simp]
theorem mem_distinctWord {n : ℕ} (a : Fin n ↪ α) {x : α} :
    x ∈ distinctWord a ↔ x ∈ Set.range a := by
  simp [distinctWord]

/-- Splitting a word `w` along a subword concatenation `x ++ y <+ w`. -/
theorem exists_split_of_append_sublist {x y w : List α} (h : x ++ y <+ w) :
    ∃ j ≤ w.length, x <+ w.take j ∧ y <+ w.drop j := by
  induction w generalizing x y with
  | nil =>
    rcases List.append_eq_nil_iff.mp (List.sublist_nil.mp h) with ⟨rfl, rfl⟩
    exact ⟨0, le_rfl, List.Sublist.slnil, List.Sublist.slnil⟩
  | cons a w ih =>
    cases x with
    | nil => exact ⟨0, Nat.zero_le _, List.nil_sublist _, h⟩
    | cons b x' =>
      cases h with
      | cons _ hsub =>
        rcases ih hsub with ⟨j, hj, hx', hy'⟩
        exact ⟨j + 1, Nat.succ_le_succ hj, List.Sublist.cons a hx', hy'⟩
      | cons_cons _ hsub =>
        rcases ih hsub with ⟨j, hj, hx', hy'⟩
        exact ⟨j + 1, Nat.succ_le_succ hj, List.Sublist.cons_cons a hx', hy'⟩

/-- Definition `subword_def` (`main.tex:215-221`): a word `x` is a subword of `y` (`x <+ y`) iff
`y` admits an interleaved factorization `u_0 x_0 u_1 x_1 ⋯ x_{k-1} u_k` for a factorization
`x = x_0 ⋯ x_{k-1}`. -/
theorem sublist_iff_exists_factorization {x y : List α} :
    x <+ y ↔
      ∃ (xs : List (List α)) (us : List (List α)) (uEnd : List α),
        xs.length = us.length ∧
        x = xs.flatten ∧
        y = (us.zipWith (· ++ ·) xs).flatten ++ uEnd := by
  constructor
  · intro h
    induction h with
    | slnil =>
      exact ⟨[], [], [], rfl, rfl, rfl⟩
    | @cons l₁ l₂ a _ ih =>
      rcases ih with ⟨xs, us, uEnd, hlen, rfl, rfl⟩
      cases us with
      | nil =>
        cases xs with
        | nil => exact ⟨[], [], a :: uEnd, rfl, rfl, rfl⟩
        | cons _ _ => simp at hlen
      | cons u us' =>
        cases xs with
        | nil => simp at hlen
        | cons x₀ xs' =>
          refine ⟨x₀ :: xs', (a :: u) :: us', uEnd, by simpa using hlen, rfl, ?_⟩
          simp [List.zipWith_cons_cons]
    | @cons_cons l₁ l₂ a _ ih =>
      rcases ih with ⟨xs, us, uEnd, hlen, rfl, rfl⟩
      refine ⟨[a] :: xs, [] :: us, uEnd, by simp [hlen], by simp, ?_⟩
      simp [List.zipWith_cons_cons]
  · rintro ⟨xs, us, uEnd, hlen, rfl, rfl⟩
    have hsub : xs.flatten <+ (us.zipWith (· ++ ·) xs).flatten := by
      induction xs generalizing us with
      | nil =>
        cases us <;> simp at hlen ⊢
      | cons x₀ xs' ih =>
        cases us with
        | nil => simp at hlen
        | cons u₀ us' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.flatten_cons, List.zipWith_cons_cons]
          exact (List.sublist_append_right u₀ x₀).append (ih us' hlen)
    exact hsub.trans (List.sublist_append_left _ uEnd)

/-- Example (`main.tex:223-227`): `abba` is a subword of `accbebda`. -/
theorem example_subword_abba :
    (['a', 'b', 'b', 'a'] : List Char) <+ ['a', 'c', 'c', 'b', 'e', 'b', 'd', 'a'] := by
  decide

/-! ### Downward closure, upward closure, and shuffle -/

/-- Definition `down_closure_def` (`main.tex:232-236`): the downward closure `↓(L)` of a language
`L` consists of all subwords of words in `L`. -/
def downClosure (L : Language α) : Language α :=
  { x | ∃ y ∈ L, x <+ y }

/-- A language `L` is downward closed (subword-closed) iff `↓(L) = L` (`main.tex:234`). -/
def IsDownwardClosed (L : Language α) : Prop :=
  downClosure L = L

/-- Definition `up_closure_def` (`main.tex:246-250`): the upward closure `↑(L)` of a language `L`
consists of all superwords of words in `L`. -/
def upClosure (L : Language α) : Language α :=
  { x | ∃ y ∈ L, y <+ x }

/-- A language `L` is upward closed (superword-closed) iff `↑(L) = L` (`main.tex:248`). -/
def IsUpwardClosed (L : Language α) : Prop :=
  upClosure L = L

/-- Membership in `downClosure L`. -/
@[simp]
theorem mem_downClosure {L : Language α} {x : List α} :
    x ∈ downClosure L ↔ ∃ y ∈ L, x <+ y :=
  Iff.rfl

/-- Membership in `upClosure L`. -/
@[simp]
theorem mem_upClosure {L : Language α} {x : List α} :
    x ∈ upClosure L ↔ ∃ y ∈ L, y <+ x :=
  Iff.rfl

/-- Membership in `downClosure {w}`. -/
theorem mem_downClosure_singleton {w x : List α} :
    x ∈ downClosure ({w} : Language α) ↔ x <+ w :=
  ⟨fun ⟨_, hy, h⟩ ↦ (Set.mem_singleton_iff.mp hy) ▸ h, fun h ↦ ⟨w, rfl, h⟩⟩

/-- Membership in `upClosure {w}`. -/
theorem mem_upClosure_singleton {w x : List α} :
    x ∈ upClosure ({w} : Language α) ↔ w <+ x :=
  ⟨fun ⟨_, hy, h⟩ ↦ (Set.mem_singleton_iff.mp hy) ▸ h, fun h ↦ ⟨w, rfl, h⟩⟩

/-- Characterization of `IsDownwardClosed L`. -/
theorem isDownwardClosed_iff {L : Language α} :
    IsDownwardClosed L ↔ ∀ ⦃x y : List α⦄, x <+ y → y ∈ L → x ∈ L := by
  constructor
  · intro h x y hxy hy
    rw [← h]
    exact ⟨y, hy, hxy⟩
  · intro h
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ h hxy hy, fun hx ↦ ⟨x, hx, List.Sublist.refl x⟩⟩

/-- Characterization of `IsUpwardClosed L`. -/
theorem isUpwardClosed_iff {L : Language α} :
    IsUpwardClosed L ↔ ∀ ⦃x y : List α⦄, y <+ x → y ∈ L → x ∈ L := by
  constructor
  · intro h x y hyx hy
    rw [← h]
    exact ⟨y, hy, hyx⟩
  · intro h
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ h hyx hy, fun hx ↦ ⟨x, hx, List.Sublist.refl x⟩⟩

/-- Downward-closed languages are closed under taking subwords. -/
theorem IsDownwardClosed.sublist {L : Language α} (hL : IsDownwardClosed L)
    {x y : List α} (hxy : x <+ y) (hy : y ∈ L) : x ∈ L :=
  (isDownwardClosed_iff.mp hL) hxy hy

/-- Upward-closed languages are closed under taking superwords. -/
theorem IsUpwardClosed.superlist {L : Language α} (hL : IsUpwardClosed L)
    {x y : List α} (hyx : y <+ x) (hy : y ∈ L) : x ∈ L :=
  (isUpwardClosed_iff.mp hL) hyx hy

/-- A nonempty downward-closed language contains the empty word `[]`. -/
theorem IsDownwardClosed.nil_mem {L : Language α} (hL : IsDownwardClosed L) (hne : L ≠ 0) :
    ([] : List α) ∈ L := by
  have hne' : (L : Set (List α)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  rcases hne' with ⟨w, hw⟩
  exact hL.sublist (List.nil_sublist w) hw

/-- Monotonicity of `downClosure`. -/
@[gcongr]
theorem downClosure_mono {L₁ L₂ : Language α} (h : L₁ ≤ L₂) :
    downClosure L₁ ≤ downClosure L₂ :=
  fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, h hy, hxy⟩

/-- Monotonicity of `upClosure`. -/
@[gcongr]
theorem upClosure_mono {L₁ L₂ : Language α} (h : L₁ ≤ L₂) :
    upClosure L₁ ≤ upClosure L₂ :=
  fun _ ⟨y, hy, hyx⟩ ↦ ⟨y, h hy, hyx⟩

/-- Remark (`main.tex:269-284`): Kuratowski closure axiom `↓(∅) = ∅`. -/
@[simp]
theorem downClosure_zero : downClosure (0 : Language α) = 0 := by
  ext x
  simp

/-- Remark (`main.tex:269-284`): Kuratowski closure axiom `↑(∅) = ∅`. -/
@[simp]
theorem upClosure_zero : upClosure (0 : Language α) = 0 := by
  ext x
  simp

/-- Remark (`main.tex:269-284`): Kuratowski extensivity `L ⊆ ↓(L)`. -/
theorem subset_downClosure (L : Language α) : L ≤ downClosure L :=
  fun x hx ↦ ⟨x, hx, List.Sublist.refl x⟩

/-- Remark (`main.tex:269-284`): Kuratowski extensivity `L ⊆ ↑(L)`. -/
theorem subset_upClosure (L : Language α) : L ≤ upClosure L :=
  fun x hx ↦ ⟨x, hx, List.Sublist.refl x⟩

/-- Remark (`main.tex:269-284`): Kuratowski idempotence `↓(↓(L)) = ↓(L)`. -/
@[simp]
theorem downClosure_idem (L : Language α) : downClosure (downClosure L) = downClosure L := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, hyz⟩, hxy⟩
    exact ⟨z, hz, hxy.trans hyz⟩
  · exact fun hx ↦ subset_downClosure _ hx

/-- Remark (`main.tex:269-284`): Kuratowski idempotence `↑(↑(L)) = ↑(L)`. -/
@[simp]
theorem upClosure_idem (L : Language α) : upClosure (upClosure L) = upClosure L := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
    exact ⟨z, hz, hzy.trans hyx⟩
  · exact fun hx ↦ subset_upClosure _ hx

/-- `↓(L)` is always downward closed. -/
theorem isDownwardClosed_downClosure (L : Language α) : IsDownwardClosed (downClosure L) :=
  downClosure_idem L

/-- `↑(L)` is always upward closed. -/
theorem isUpwardClosed_upClosure (L : Language α) : IsUpwardClosed (upClosure L) :=
  upClosure_idem L

/-- Remark (`main.tex:269-284`): Kuratowski additivity `↓(L + K) = ↓(L) + ↓(K)`. -/
@[simp]
theorem downClosure_add (L K : Language α) :
    downClosure (L + K) = downClosure L + downClosure K := by
  ext x
  simp only [mem_downClosure, Language.mem_add]
  constructor
  · rintro ⟨y, hy | hy, hxy⟩
    · exact Or.inl ⟨y, hy, hxy⟩
    · exact Or.inr ⟨y, hy, hxy⟩
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · exact ⟨y, Or.inl hy, hxy⟩
    · exact ⟨y, Or.inr hy, hxy⟩

/-- Remark (`main.tex:269-284`): Kuratowski additivity `↑(L + K) = ↑(L) + ↑(K)`. -/
@[simp]
theorem upClosure_add (L K : Language α) :
    upClosure (L + K) = upClosure L + upClosure K := by
  ext x
  simp only [mem_upClosure, Language.mem_add]
  constructor
  · rintro ⟨y, hy | hy, hyx⟩
    · exact Or.inl ⟨y, hy, hyx⟩
    · exact Or.inr ⟨y, hy, hyx⟩
  · rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
    · exact ⟨y, Or.inl hy, hyx⟩
    · exact ⟨y, Or.inr hy, hyx⟩

/-- Downward closure distributes over concatenation. -/
theorem downClosure_mul (L K : Language α) :
    downClosure (L * K) = downClosure L * downClosure K := by
  ext x
  constructor
  · rintro ⟨z, ⟨u, hu, v, hv, rfl⟩, hxz⟩
    rcases List.sublist_append_iff.mp hxz with ⟨x₁, x₂, rfl, hx₁, hx₂⟩
    exact ⟨x₁, ⟨u, hu, hx₁⟩, x₂, ⟨v, hv, hx₂⟩, rfl⟩
  · rintro ⟨x₁, ⟨u, hu, hx₁⟩, x₂, ⟨v, hv, hx₂⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, hx₁.append hx₂⟩

/-- The empty language is downward closed. -/
theorem isDownwardClosed_zero : IsDownwardClosed (0 : Language α) :=
  downClosure_zero

/-- The singleton `{[]}` is downward closed. -/
theorem isDownwardClosed_one : IsDownwardClosed (1 : Language α) := by
  rw [isDownwardClosed_iff]
  intro x y hxy hy
  rw [Language.mem_one] at hy ⊢
  subst hy
  exact List.sublist_nil.mp hxy

/-- The universal language `⊤` is downward closed. -/
theorem isDownwardClosed_top : IsDownwardClosed (⊤ : Language α) := by
  rw [isDownwardClosed_iff]
  intro _ _ _ _
  trivial

/-- The empty language is upward closed. -/
theorem isUpwardClosed_zero : IsUpwardClosed (0 : Language α) :=
  upClosure_zero

/-- The universal language `⊤` is upward closed. -/
theorem isUpwardClosed_top : IsUpwardClosed (⊤ : Language α) := by
  rw [isUpwardClosed_iff]
  intro _ _ _ _
  trivial

/-- Union of downward-closed languages is downward closed. -/
theorem IsDownwardClosed.add {L K : Language α}
    (hL : IsDownwardClosed L) (hK : IsDownwardClosed K) : IsDownwardClosed (L + K) := by
  rw [IsDownwardClosed, downClosure_add, hL, hK]

/-- Concatenation of downward-closed languages is downward closed. -/
theorem IsDownwardClosed.mul {L K : Language α}
    (hL : IsDownwardClosed L) (hK : IsDownwardClosed K) : IsDownwardClosed (L * K) := by
  rw [IsDownwardClosed, downClosure_mul, hL, hK]

/-- Concatenation of upward-closed languages is upward closed. -/
theorem IsUpwardClosed.mul {L K : Language α}
    (hL : IsUpwardClosed L) (hK : IsUpwardClosed K) : IsUpwardClosed (L * K) := by
  rw [isUpwardClosed_iff]
  rintro x y hyx ⟨u, hu, v, hv, rfl⟩
  rcases exists_split_of_append_sublist hyx with ⟨j, -, hux, hvx⟩
  exact ⟨x.take j, hL.superlist hux hu, x.drop j, hK.superlist hvx hv, List.take_append_drop j x⟩

/-- Any positive power of an upward-closed language is upward closed. -/
theorem IsUpwardClosed.pow {L : Language α} (hL : IsUpwardClosed L) {k : ℕ} (hk : 1 ≤ k) :
    IsUpwardClosed (L ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using hL
  | succ m ih =>
    rw [pow_succ]
    exact (ih (Nat.succ_pos m)).mul hL

/-- Left quotient preserves downward closedness. -/
theorem IsDownwardClosed.leftQuotient {L : Language α} (hL : IsDownwardClosed L) (x : List α) :
    IsDownwardClosed (L.leftQuotient x) := by
  rw [isDownwardClosed_iff]
  intro u v huv hv
  exact hL.sublist ((List.Sublist.refl x).append huv) hv

/-- Left quotient preserves upward closedness. -/
theorem IsUpwardClosed.leftQuotient {L : Language α} (hL : IsUpwardClosed L) (x : List α) :
    IsUpwardClosed (L.leftQuotient x) := by
  rw [isUpwardClosed_iff]
  intro u v hvu hv
  exact hL.superlist ((List.Sublist.refl x).append hvu) hv

/-- Fact (`main.tex:288-290`): `L` is downward closed iff its complement `Lᶜ` is upward closed. -/
theorem isDownwardClosed_iff_compl_isUpwardClosed (L : Language α) :
    IsDownwardClosed L ↔ IsUpwardClosed Lᶜ := by
  rw [isDownwardClosed_iff, isUpwardClosed_iff]
  constructor
  · intro h x y hyx hy hx
    exact hy (h hyx hx)
  · intro h x y hxy hy
    by_contra hx
    exact h hxy hx hy

/-- Fact (`main.tex:288-290`): `L` is upward closed iff its complement `Lᶜ` is downward closed. -/
theorem isUpwardClosed_iff_compl_isDownwardClosed (L : Language α) :
    IsUpwardClosed L ↔ IsDownwardClosed Lᶜ := by
  rw [isDownwardClosed_iff_compl_isUpwardClosed, compl_compl]

/-- Example (`main.tex:238-242`): `↓(a^m) = {a^i | 0 ≤ i ≤ m}`. -/
theorem example_downClosure_replicate (a : α) (m : ℕ) :
    downClosure ({List.replicate m a} : Language α) =
      { x | ∃ i ≤ m, x = List.replicate i a } := by
  ext x
  simp only [mem_downClosure_singleton]
  constructor
  · intro h
    refine ⟨x.length, h.length_le.trans_eq List.length_replicate, ?_⟩
    apply List.eq_replicate_iff.mpr
    exact ⟨rfl, fun b hb ↦ List.eq_of_mem_replicate (h.subset hb)⟩
  · rintro ⟨i, hi, rfl⟩
    exact (List.replicate_sublist_replicate a).mpr hi

/-- Example (`main.tex:238-242`): `↓(ab) = {ε, a, b, ab}` and is downward closed. -/
theorem example_downClosure_pair (a b : α) :
    downClosure ({[a, b]} : Language α) = {[], [a], [b], [a, b]} ∧
      IsDownwardClosed ({[], [a], [b], [a, b]} : Language α) := by
  have hEq : downClosure ({[a, b]} : Language α) = {[], [a], [b], [a, b]} := by
    ext x
    rw [mem_downClosure_singleton]
    change x <+ [a, b] ↔ x = [] ∨ x = [a] ∨ x = [b] ∨ x = [a, b]
    constructor
    · intro h
      have hmem : x ∈ List.sublists' [a, b] := List.mem_sublists'.mpr h
      simpa [List.sublists'_cons, List.sublists'_nil, or_assoc, or_left_comm, or_comm] using hmem
    · rintro (rfl | rfl | rfl | rfl)
      · exact List.nil_sublist _
      · exact List.Sublist.cons_cons a (List.nil_sublist [b])
      · exact List.Sublist.cons a (List.Sublist.refl [b])
      · exact List.Sublist.refl [a, b]
  exact ⟨hEq, hEq ▸ isDownwardClosed_downClosure _⟩

/-- Example (`main.tex:252-256`): over a unary alphabet `Unit`, `↑(a^m) = a^m a^*` and is
upward closed. -/
theorem example_upClosure_unary (m : ℕ) :
    upClosure ({List.replicate m ()} : Language Unit) =
      ({List.replicate m ()} : Language Unit) * ({[()]} : Language Unit)∗ ∧
      IsUpwardClosed (({List.replicate m ()} : Language Unit) * ({[()]} : Language Unit)∗) := by
  have hEq :
      upClosure ({List.replicate m ()} : Language Unit) =
        ({List.replicate m ()} : Language Unit) * ({[()]} : Language Unit)∗ := by
    ext x
    have hx : x = List.replicate x.length () :=
      List.eq_replicate_iff.mpr ⟨rfl, fun b _ ↦ Subsingleton.elim b ()⟩
    simp only [mem_upClosure_singleton, Language.mem_mul, Language.mem_kstar]
    constructor
    · intro h
      have hm : m ≤ x.length := by simpa using h.length_le
      refine ⟨List.replicate m (), rfl, List.replicate (x.length - m) (), ?_, ?_⟩
      · refine ⟨List.replicate (x.length - m) [()], ?_, fun y hy ↦ by
          simpa using List.eq_of_mem_replicate hy⟩
        induction (x.length - m) with
        | zero => rfl
        | succ k ih =>
          rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ih]
          rfl
      · rw [← List.replicate_add, Nat.add_sub_of_le hm, ← hx]
    · rintro ⟨u, hu, v, -, rfl⟩
      have hu' : u = List.replicate m () := hu
      subst hu'
      exact List.sublist_append_left _ v
  exact ⟨hEq, hEq ▸ isUpwardClosed_upClosure _⟩

/-- `ShuffleWord t v w` holds when `w` is an interleaving (shuffle) of `t` and `v`. -/
inductive ShuffleWord : List α → List α → List α → Prop
  /-- The empty word is a shuffle of `[]` and `[]`. -/
  | nil : ShuffleWord [] [] []
  /-- Prepending a letter from the left word. -/
  | left (a : α) {t v w : List α} : ShuffleWord t v w → ShuffleWord (a :: t) v (a :: w)
  /-- Prepending a letter from the right word. -/
  | right (b : α) {t v w : List α} : ShuffleWord t v w → ShuffleWord t (b :: v) (b :: w)

/-- Language shuffle `L₁ ⧢ L₂` (`main.tex:260, 614, 1221`). -/
def shuffle (L₁ L₂ : Language α) : Language α :=
  { w | ∃ t ∈ L₁, ∃ v ∈ L₂, ShuffleWord t v w }

/-- Membership in `shuffle L₁ L₂`. -/
@[simp]
theorem mem_shuffle {L₁ L₂ : Language α} {w : List α} :
    w ∈ shuffle L₁ L₂ ↔ ∃ t ∈ L₁, ∃ v ∈ L₂, ShuffleWord t v w :=
  Iff.rfl

/-- The left input of a shuffle is a subword of the result. -/
theorem ShuffleWord.sublist_left {t v w : List α} (h : ShuffleWord t v w) : t <+ w := by
  induction h with
  | nil => exact List.Sublist.slnil
  | left a _ ih => exact List.Sublist.cons_cons a ih
  | right b _ ih => exact List.Sublist.cons b ih

/-- The right input of a shuffle is a subword of the result. -/
theorem ShuffleWord.sublist_right {t v w : List α} (h : ShuffleWord t v w) : v <+ w := by
  induction h with
  | nil => exact List.Sublist.slnil
  | left a _ ih => exact List.Sublist.cons a ih
  | right b _ ih => exact List.Sublist.cons_cons b ih

/-- Symmetry of word shuffle. -/
theorem ShuffleWord.symm {t v w : List α} (h : ShuffleWord t v w) : ShuffleWord v t w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right b _ ih => exact .left b ih

/-- Length of a shuffled word. -/
theorem ShuffleWord.length {t v w : List α} (h : ShuffleWord t v w) :
    w.length = t.length + v.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp only [List.length_cons]; omega
  | right _ _ ih => simp only [List.length_cons]; omega

/-- A shuffle of `t` and `v` is a permutation of `t ++ v`. -/
theorem ShuffleWord.perm {t v w : List α} (h : ShuffleWord t v w) : w.Perm (t ++ v) := by
  induction h with
  | nil => exact List.Perm.nil
  | left a _ ih => simpa using ih.cons a
  | right b _ ih => exact (ih.cons b).trans List.perm_middle.symm

/-- Every word `v` is a shuffle of `[]` and `v`. -/
theorem ShuffleWord.nil_left (v : List α) : ShuffleWord [] v v := by
  induction v with
  | nil => exact .nil
  | cons b v ih => exact .right b ih

/-- Every word `t` is a shuffle of `t` and `[]`. -/
theorem ShuffleWord.nil_right (t : List α) : ShuffleWord t [] t :=
  (ShuffleWord.nil_left t).symm

/-- `ShuffleWord [] v w` iff `w = v`. -/
theorem shuffleWord_nil_left_iff {v w : List α} : ShuffleWord [] v w ↔ w = v := by
  constructor
  · intro h
    induction v generalizing w with
    | nil => cases h; rfl
    | cons b v ih =>
      cases h with
      | right _ h' => rw [ih h']
  · intro h
    subst h
    exact ShuffleWord.nil_left _

/-- `ShuffleWord t [] w` iff `w = t`. -/
theorem shuffleWord_nil_right_iff {t w : List α} : ShuffleWord t [] w ↔ w = t := by
  constructor
  · intro h
    exact shuffleWord_nil_left_iff.mp h.symm
  · intro h
    subst h
    exact ShuffleWord.nil_right _

/-- Concatenation of two shuffles is a shuffle of the concatenations. -/
theorem ShuffleWord.append {t₁ v₁ w₁ t₂ v₂ w₂ : List α}
    (h₁ : ShuffleWord t₁ v₁ w₁) (h₂ : ShuffleWord t₂ v₂ w₂) :
    ShuffleWord (t₁ ++ t₂) (v₁ ++ v₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | left a _ ih => simpa using ShuffleWord.left a ih
  | right b _ ih => simpa using ShuffleWord.right b ih

/-- Every subword relation `t <+ w` has a complementary word `v` with `ShuffleWord t v w`. -/
theorem exists_shuffleWord_of_sublist {t w : List α} (h : t <+ w) :
    ∃ v : List α, ShuffleWord t v w := by
  induction h with
  | slnil => exact ⟨[], .nil⟩
  | cons a _ ih =>
    rcases ih with ⟨v, hv⟩
    exact ⟨a :: v, .right a hv⟩
  | cons_cons a _ ih =>
    rcases ih with ⟨v, hv⟩
    exact ⟨v, .left a hv⟩

/-- Remark (`main.tex:258-267`): `↑(L) = L ⧢ Σ^*`. -/
theorem upClosure_eq_shuffle_top (L : Language α) : upClosure L = shuffle L ⊤ := by
  ext w
  simp only [mem_upClosure, mem_shuffle]
  constructor
  · rintro ⟨t, ht, htw⟩
    rcases exists_shuffleWord_of_sublist htw with ⟨v, hv⟩
    exact ⟨t, ht, v, trivial, hv⟩
  · rintro ⟨t, ht, _, _, hv⟩
    exact ⟨t, ht, ShuffleWord.sublist_left hv⟩

/-! ### Higman's lemma and Haines' theorem (`main.tex:95, 292`) -/

private theorem sublist_of_sublistForall₂_eq {l₁ l₂ : List α}
    (h : List.SublistForall₂ (· = ·) l₁ l₂) : l₁ <+ l₂ := by
  induction h with
  | nil => exact List.nil_sublist _
  | cons hab _ ih =>
    subst hab
    exact List.Sublist.cons_cons _ ih
  | cons_right _ ih => exact List.Sublist.cons _ ih

/-- Higman's lemma specialized to `List.Sublist` on a finite alphabet `α`: the subword order
`(<+)` is a well-quasi-order on `List α`. -/
theorem wellQuasiOrdered_sublist [Finite α] : WellQuasiOrdered (List.Sublist (α := α)) := by
  have hfin : (Set.univ : Set α).PartiallyWellOrderedOn (· = ·) :=
    Set.partiallyWellOrderedOn_univ_iff.mpr (Finite.wellQuasiOrdered (· = ·))
  have hhig := hfin.partiallyWellOrderedOn_sublistForall₂ (· = ·)
  have huniv : { l : List α | ∀ x, x ∈ l → x ∈ (Set.univ : Set α) } = Set.univ := by
    ext l
    simp
  rw [huniv, Set.partiallyWellOrderedOn_univ_iff] at hhig
  intro f
  rcases hhig f with ⟨m, n, hmn, hrel⟩
  exact ⟨m, n, hmn, sublist_of_sublistForall₂_eq hrel⟩

/-- Every element of a nonempty set of words has a `<+`-minimal element below it. -/
theorem exists_minimal_sublist {L : Language α} {w : List α} (hw : w ∈ L) :
    ∃ u ∈ L, u <+ w ∧ ∀ v ∈ L, v <+ u → v = u := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hmin : ∀ v ∈ L, v <+ w → v = w
    · exact ⟨w, hw, List.Sublist.refl w, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨v, hv, hvw, hvne⟩
      have hvlt : v.length < n := by
        subst hn
        exact lt_of_le_of_ne hvw.length_le fun heq ↦ hvne (hvw.eq_of_length heq)
      rcases ih v.length hvlt hv rfl with ⟨u, hu, huv, humin⟩
      exact ⟨u, hu, huv.trans hvw, humin⟩

/-- Every upward-closed language over a finite alphabet is generated by finitely many minimal
words. -/
theorem exists_finset_upClosure_eq [Finite α] {L : Language α} (hL : IsUpwardClosed L) :
    ∃ M : Finset (List α), L = upClosure (M : Set (List α)) := by
  classical
  let minSet : Set (List α) := { u ∈ L | ∀ v ∈ L, v <+ u → v = u }
  have hanti : IsAntichain (List.Sublist (α := α)) minSet := by
    intro u hu v hv hne huv
    exact hne (hv.2 u hu.1 huv)
  have hfin : minSet.Finite := hanti.finite_of_wellQuasiOrdered wellQuasiOrdered_sublist
  refine ⟨hfin.toFinset, ?_⟩
  ext w
  constructor
  · intro hw
    rcases exists_minimal_sublist hw with ⟨u, hu, huw, humin⟩
    exact ⟨u, hfin.mem_toFinset.mpr ⟨hu, humin⟩, huw⟩
  · rintro ⟨u, hu, huw⟩
    exact hL.superlist huw (hfin.mem_toFinset.mp hu).1

private theorem isRegular_upClosure_singleton (w : List α) :
    (upClosure ({w} : Language α)).IsRegular := by
  induction w with
  | nil =>
    have hEq : upClosure ({[]} : Language α) = ⊤ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨[], rfl, List.nil_sublist x⟩⟩
    rw [hEq]
    exact Cslib.Language.IsRegular.top
  | cons a w ih =>
    have hEq : upClosure ({a :: w} : Language α) =
        (⊤ : Language α) * ({[a]} : Language α) * upClosure ({w} : Language α) := by
      ext x
      simp only [mem_upClosure_singleton, Language.mem_mul]
      constructor
      · intro h
        rcases List.cons_sublist_iff.mp h with ⟨l₁, l₂, rfl, ha, hw⟩
        rcases List.append_of_mem ha with ⟨s₁, s₂, rfl⟩
        refine ⟨s₁ ++ [a], ⟨s₁, trivial, [a], rfl, rfl⟩, s₂ ++ l₂,
          hw.trans (List.sublist_append_right s₂ l₂), ?_⟩
        simp [List.append_assoc]
      · rintro ⟨-, ⟨l₁, -, u, hu, rfl⟩, l₂, hsub, rfl⟩
        have hu' : u = [a] := hu
        subst hu'
        simpa [List.append_assoc] using
          (List.Sublist.cons_cons a hsub).trans (List.sublist_append_right l₁ (a :: l₂))
    rw [hEq]
    exact Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul Cslib.Language.IsRegular.top
        (Cslib.Language.IsRegular.char a)) ih

/-- Haines' theorem (`main.tex:292`): every upward-closed language over a finite alphabet is
regular. -/
theorem isRegular_of_isUpwardClosed [Finite α] {L : Language α} (hL : IsUpwardClosed L) :
    L.IsRegular := by
  rcases exists_finset_upClosure_eq hL with ⟨M, rfl⟩
  have hEq : upClosure (M : Set (List α)) =
      ⨆ (w : M) (_ : w ∈ (Set.univ : Set M)), upClosure ({w.1} : Language α) := by
    ext x
    simp only [Language.mem_iSup, Set.mem_univ, exists_true_left, Subtype.exists]
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨w, hw, w, rfl, hwx⟩,
      fun ⟨w, hw, _, hy, hyx⟩ ↦ ⟨w, hw, (Set.mem_singleton_iff.mp hy) ▸ hyx⟩⟩
  rw [hEq]
  exact Cslib.Language.IsRegular.iSup fun w _ ↦ isRegular_upClosure_singleton w.1

/-- Haines' theorem (`main.tex:292`): every downward-closed language over a finite alphabet is
regular. -/
theorem isRegular_of_isDownwardClosed [Finite α] {L : Language α} (hL : IsDownwardClosed L) :
    L.IsRegular := by
  have hc : (Lᶜ).IsRegular :=
    isRegular_of_isUpwardClosed ((isDownwardClosed_iff_compl_isUpwardClosed L).mp hL)
  simpa using Cslib.Language.IsRegular.compl hc

/-! ### Left quotients, state complexity, Myhill–Nerode, and dividing sets -/

/-- The set `ℛ(L)` of left quotients of a language `L` (`main.tex:309`). -/
def quotientSet (L : Language α) : Set (Language α) :=
  Set.range L.leftQuotient

/-- The quotient complexity `κ(L) = |ℛ(L)|` of a language `L` (`main.tex:310`). -/
noncomputable def quotientComplexity (L : Language α) : ℕ :=
  Nat.card (quotientSet L)

/-- Definition `state_complexity_def` (`main.tex:296-301`): the state complexity `sc(L)` of a
language `L` is the minimum number of states of a finite DFA recognizing `L`. -/
noncomputable def stateComplexity (L : Language α) : ℕ :=
  sInf { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
    M.accepts = L ∧ Fintype.card σ = n }

/-- Membership in `quotientSet L`. -/
@[simp]
theorem mem_quotientSet {L R : Language α} :
    R ∈ quotientSet L ↔ ∃ x : List α, L.leftQuotient x = R :=
  Iff.rfl

/-- `L` is always a quotient of itself (`L / [] = L`). -/
theorem self_mem_quotientSet (L : Language α) : L ∈ quotientSet L :=
  ⟨[], L.leftQuotient_nil⟩

/-- Left quotient of a quotient is again a quotient. -/
theorem leftQuotient_mem_quotientSet {L R : Language α} (hR : R ∈ quotientSet L) (y : List α) :
    R.leftQuotient y ∈ quotientSet L := by
  rcases hR with ⟨x, rfl⟩
  exact ⟨x ++ y, L.leftQuotient_append x y⟩

/-- For a regular language `L`, `quotientSet L` is finite. -/
theorem finite_quotientSet_of_isRegular {L : Language α} (hL : L.IsRegular) :
    (quotientSet L).Finite :=
  hL.finite_range_leftQuotient

/-- For a regular language `L`, `1 ≤ κ(L)`. -/
theorem one_le_quotientComplexity_of_isRegular {L : Language α} (hL : L.IsRegular) :
    1 ≤ quotientComplexity L := by
  have hfin : (quotientSet L).Finite := finite_quotientSet_of_isRegular hL
  have hne : (quotientSet L).Nonempty := ⟨L, self_mem_quotientSet L⟩
  have : Finite (quotientSet L) := hfin.to_subtype
  have : Nonempty (quotientSet L) := hne.to_subtype
  exact Nat.card_pos

/-- For a regular language `L`, every DFA recognizing `L` has at least `κ(L)` states. -/
theorem quotientComplexity_le_dfa_card {σ : Type*} [Fintype σ] {L : Language α}
    (M : DFA α σ) (hM : M.accepts = L) : quotientComplexity L ≤ Fintype.card σ := by
  have hsub : quotientSet L ⊆ Set.range M.acceptsFrom := by
    rintro R ⟨x, rfl⟩
    rw [← hM, Language.leftQuotient_accepts_apply]
    exact ⟨M.eval x, rfl⟩
  have hfin : (Set.range M.acceptsFrom).Finite := Set.finite_range _
  have hle₁ : Nat.card (quotientSet L) ≤ Nat.card (Set.range M.acceptsFrom) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub hfin
  have hle₂ : Nat.card (Set.range M.acceptsFrom) ≤ Fintype.card σ := by
    have := Nat.card_le_card_of_surjective (Set.rangeFactorization M.acceptsFrom)
      Set.rangeFactorization_surjective
    simpa [Nat.card_eq_fintype_card] using this
  exact hle₁.trans hle₂

/-- Theorem (`main.tex:312-314`, Myhill–Nerode / Brzozowski): for any regular language `L`,
`sc(L) = κ(L)`. -/
theorem stateComplexity_eq_quotientComplexity {L : Language α} (hL : L.IsRegular) :
    stateComplexity L = quotientComplexity L := by
  have hfin : (Set.range L.leftQuotient).Finite := finite_quotientSet_of_isRegular hL
  have : Finite (Set.range L.leftQuotient) := hfin.to_subtype
  let e : Set.range L.leftQuotient ≃ Fin (quotientComplexity L) :=
    Finite.equivFin (Set.range L.leftQuotient)
  let M : DFA α (Fin (quotientComplexity L)) :=
    { step := fun s a ↦ e (L.toDFA.step (e.symm s) a)
      start := e L.toDFA.start
      accept := e.symm ⁻¹' L.toDFA.accept }
  have heval : ∀ (x : List α), M.eval x = e (L.toDFA.eval x) := by
    intro x
    induction x using List.reverseRecOn with
    | nil => simp [M]
    | append_singleton x a ih =>
      simp [M, ih]
  have hMacc : M.accepts = L := by
    ext x
    have hmem : x ∈ M.accepts ↔ x ∈ L.toDFA.accepts := by
      simp only [M, DFA.mem_accepts, heval, Set.mem_preimage, Equiv.symm_apply_apply]
    rw [L.accepts_toDFA] at hmem
    exact hmem
  have hmem : quotientComplexity L ∈
      { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
        M.accepts = L ∧ Fintype.card σ = n } :=
    ⟨Fin (quotientComplexity L), inferInstance, M, hMacc, Fintype.card_fin _⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨quotientComplexity L, hmem⟩ ?_
    rintro n ⟨σ, hF, M', hM', rfl⟩
    exact quotientComplexity_le_dfa_card M' hM'

/-- Bridge to Cslib's `Language.NerodeQuotient`: `κ(L) = Nat.card L.NerodeQuotient`. -/
theorem quotientComplexity_eq_card_nerodeQuotient {α : Type} (L : Language α) :
    quotientComplexity L = Nat.card L.NerodeQuotient := by
  let f : L.NerodeQuotient → quotientSet L :=
    Quotient.lift (fun x ↦ ⟨L.leftQuotient x, ⟨x, rfl⟩⟩) fun x y hxy ↦ by
      apply Subtype.ext
      ext z
      exact hxy z
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | h x =>
        induction q₂ using Quotient.inductionOn with
        | h y =>
          apply Quotient.sound
          intro z
          have heq : L.leftQuotient x = L.leftQuotient y := congrArg Subtype.val hq
          exact Set.ext_iff.mp heq z
    · rintro ⟨R, ⟨x, rfl⟩⟩
      exact ⟨⟦x⟧, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- Bridge to Cslib's minimal deterministic automaton (`DA.FinAcc.IsMinimalAutomaton`):
for any regular language `L` and minimal DFA `M` accepting `L`, `sc(L) = Nat.card State`. -/
theorem stateComplexity_eq_minimal_da_card {α : Type} {State : Type}
    {L : Language α} {M : Cslib.Automata.DA.FinAcc State α}
    (hL : L.IsRegular) (hm : M.IsMinimalAutomaton L) :
    stateComplexity L = Nat.card State := by
  rw [stateComplexity_eq_quotientComplexity hL, quotientComplexity_eq_card_nerodeQuotient, hm.2]

/-- Lemma (`main.tex:346-350`): if `L` is downward closed and `x <+ y`, then `L / y ⊆ L / x`. -/
theorem leftQuotient_anti_of_isDownwardClosed {L : Language α} (hL : IsDownwardClosed L)
    {x y : List α} (hxy : x <+ y) : L.leftQuotient y ≤ L.leftQuotient x :=
  fun w hw ↦ hL.sublist (hxy.append (List.Sublist.refl w)) hw

/-- For a downward-closed language `L`, every left quotient is contained in `L`. -/
theorem leftQuotient_le_of_isDownwardClosed {L : Language α} (hL : IsDownwardClosed L)
    (x : List α) : L.leftQuotient x ≤ L := by
  simpa using leftQuotient_anti_of_isDownwardClosed hL (List.nil_sublist x)

/-- Remark (`main.tex:359-362`): for a downward-closed language `L`, `∅` is a quotient of `L` iff
`L ≠ ⊤` (`Σ^*`). -/
theorem zero_mem_quotientSet_iff_of_isDownwardClosed {L : Language α} (hL : IsDownwardClosed L) :
    (0 : Language α) ∈ quotientSet L ↔ L ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ htop
    subst htop
    have : ([] : List α) ∈ (⊤ : Language α).leftQuotient x := trivial
    rw [hx] at this
    exact this
  · intro hne
    have hex : ∃ x : List α, x ∉ L := by
      by_contra h
      push Not at h
      exact hne (Language.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x⟩)
    rcases hex with ⟨x, hx⟩
    refine ⟨x, Language.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ False.elim hy⟩⟩
    exact False.elim (hx (hL.sublist (List.sublist_append_left x y) hy))

/-- Counterexample showing that Remark (`main.tex:359-362`) requires downward closedness: for
`L = ↑([()])` over `Unit`, `L ≠ ⊤` yet `0 ∉ quotientSet L`. -/
theorem not_zero_mem_quotientSet_upClosure_singleton :
    upClosure ({[()]} : Language Unit) ≠ ⊤ ∧
      (0 : Language Unit) ∉ quotientSet (upClosure ({[()]} : Language Unit)) := by
  constructor
  · intro h
    have hnil : ([] : List Unit) ∈ upClosure ({[()]} : Language Unit) := h.symm ▸ trivial
    simp at hnil
  · rintro ⟨x, hx⟩
    have hmem : [()] ∈ (upClosure ({[()]} : Language Unit)).leftQuotient x := by
      simp [Language.mem_leftQuotient]
    rw [hx] at hmem
    exact hmem

/-- Definition (`main.tex:366-368, 1139-1143`): a set of words `F` is a dividing set for `L` iff
distinct elements of `F` yield distinct left quotients of `L`. -/
def IsDividingSet (L : Language α) (F : Set (List α)) : Prop :=
  F.Pairwise fun x y ↦ L.leftQuotient x ≠ L.leftQuotient y

/-- Equivalence with the separating-suffix formulation of dividing sets (`main.tex:1139-1143`). -/
theorem isDividingSet_iff_exists_sep {L : Language α} {F : Set (List α)} :
    IsDividingSet L F ↔
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
        ∃ z : List α, (x ++ z ∈ L ∧ y ++ z ∉ L) ∨ (x ++ z ∉ L ∧ y ++ z ∈ L) := by
  constructor
  · intro hF x hx y hy hne
    have hq : L.leftQuotient x ≠ L.leftQuotient y := hF hx hy hne
    by_contra hall
    push Not at hall
    apply hq
    ext z
    specialize hall z
    tauto
  · intro h x hx y hy hne heq
    rcases h x hx y hy hne with ⟨z, ⟨hxz, hyz⟩ | ⟨hxz, hyz⟩⟩
    · have : z ∈ L.leftQuotient y := heq ▸ hxz
      exact hyz this
    · have : z ∈ L.leftQuotient x := heq.symm ▸ hyz
      exact hxz this

/-- Remark (`main.tex:370-372`): if `F` is a dividing set for a language `L` with finite
`quotientSet L`, then `|F| ≤ κ(L)`. -/
theorem dividingSet_card_le_quotientComplexity {L : Language α} {F : Set (List α)}
    (hL : (quotientSet L).Finite) (hF : IsDividingSet L F) :
    Nat.card F ≤ quotientComplexity L := by
  have hinj : Set.InjOn L.leftQuotient F := fun x hx y hy hxy ↦ by
    by_contra hne
    exact hF hx hy hne hxy
  have hsub : L.leftQuotient '' F ⊆ quotientSet L := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have hFfin : F.Finite := (hL.subset hsub).of_finite_image hinj
  have : Finite F := hFfin.to_subtype
  have : Finite (quotientSet L) := hL.to_subtype
  let f : F → quotientSet L := fun x ↦ ⟨L.leftQuotient x.1, ⟨x.1, rfl⟩⟩
  have hfinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  exact Nat.card_le_card_of_injective f hfinj

/-- Fact (`main.tex:1147-1151`): any finite DFA (`Cslib.Automata.DA.FinAcc`) recognizing `L` has at
least `|F|` states for any finite dividing set `F` of `L`. -/
theorem dividingSet_card_le_da_states {α : Type} {L : Language α} {F : Set (List α)} [Finite F]
    (hF : IsDividingSet L F) {State : Type*} [Finite State]
    {M : Cslib.Automata.DA.FinAcc State α} (hm : Cslib.Automata.Acceptor.language M = L) :
    Nat.card F ≤ Nat.card State := by
  apply Language.dfa_num_state_ge _ hm
  intro x hx y hy hne hrel
  apply hF hx hy hne
  ext z
  exact hrel z

/-- Fact (`main.tex:1147-1151`), Mathlib `DFA` form: any finite `DFA α σ` recognizing `L` has at
least `|F|` states for any dividing set `F` of `L`. -/
theorem dividingSet_card_le_dfa_card {σ : Type*} [Fintype σ] {L : Language α}
    {F : Set (List α)} (hF : IsDividingSet L F)
    (M : DFA α σ) (hM : M.accepts = L) :
    Nat.card F ≤ Fintype.card σ := by
  have hreg : L.IsRegular := Language.isRegular_iff.mpr ⟨σ, inferInstance, M, hM⟩
  exact (dividingSet_card_le_quotientComplexity (finite_quotientSet_of_isRegular hreg) hF).trans
    (quotientComplexity_le_dfa_card M hM)

/-! ### Quotients of `↓(w)` and Example `{a^m}` (`main.tex:323-341`) -/

/-- Example (`main.tex:323-327`): for any letter `a : α` and `m : ℕ`, `κ({a^m}) = m + 2`. -/
theorem example_quotientComplexity_singleton_replicate (a : α) (m : ℕ) :
    quotientComplexity ({List.replicate m a} : Language α) = m + 2 := by
  let L : Language α := {List.replicate m a}
  have hq_rep : ∀ i ≤ m, L.leftQuotient (List.replicate i a) = {List.replicate (m - i) a} := by
    intro i hi
    ext y
    change List.replicate i a ++ y = List.replicate m a ↔ y = List.replicate (m - i) a
    constructor
    · intro h
      have hlen : y.length = m - i := by
        have := congrArg List.length h
        simp only [List.length_append, List.length_replicate] at this
        omega
      have hrep : y = List.replicate y.length a := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun b hb ↦ List.eq_of_mem_replicate (n := m) ?_⟩
        rw [← h]
        exact List.mem_append_right _ hb
      rw [hrep, hlen]
    · rintro rfl
      rw [← List.replicate_add, Nat.add_sub_of_le hi]
  have hq_zero : L.leftQuotient (List.replicate (m + 1) a) = 0 := by
    ext y
    change List.replicate (m + 1) a ++ y = List.replicate m a ↔ False
    simp only [iff_false]
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hRange : quotientSet L =
      insert (0 : Language α)
        (Set.range fun i : Fin (m + 1) ↦ ({List.replicate i.1 a} : Language α)) := by
    ext R
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : ∃ y, x ++ y = List.replicate m a
      · rcases hx with ⟨y, hxy⟩
        have hxlen : x.length ≤ m := by
          have := congrArg List.length hxy
          simp only [List.length_append, List.length_replicate] at this
          omega
        have hxrep : x = List.replicate x.length a := by
          apply List.eq_replicate_iff.mpr
          refine ⟨rfl, fun b hb ↦ List.eq_of_mem_replicate (n := m) ?_⟩
          rw [← hxy]
          exact List.mem_append_left _ hb
        right
        refine ⟨⟨m - x.length, by omega⟩, ?_⟩
        dsimp only
        rw [← hq_rep x.length hxlen, ← hxrep]
      · left
        ext y
        change x ++ y = List.replicate m a ↔ False
        exact ⟨fun hxy ↦ hx ⟨y, hxy⟩, False.elim⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨List.replicate (m + 1) a, hq_zero⟩
      · refine ⟨List.replicate (m - i.1) a, ?_⟩
        rw [hq_rep (m - i.1) (Nat.sub_le m i.1), Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2)]
  have hinj : Function.Injective
      (fun i : Fin (m + 1) ↦ ({List.replicate i.1 a} : Language α)) := by
    intro i j hij
    have hEq : ({List.replicate i.1 a} : Language α) = {List.replicate j.1 a} := hij
    have hmem : List.replicate i.1 a ∈ ({List.replicate j.1 a} : Language α) := by
      rw [← hEq]
      rfl
    have heq : List.replicate i.1 a = List.replicate j.1 a := hmem
    have := congrArg List.length heq
    simp only [List.length_replicate] at this
    exact Fin.ext this
  have hnotmem : (0 : Language α) ∉
      Set.range (fun i : Fin (m + 1) ↦ ({List.replicate i.1 a} : Language α)) := by
    rintro ⟨i, hi⟩
    have hmem : List.replicate i.1 a ∈ (0 : Language α) := by
      rw [← hi]
      rfl
    exact hmem
  unfold quotientComplexity
  rw [hRange, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnotmem (Set.finite_range _),
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Shortest prefix of `w` containing `x` as a subword yields a suffix `w.drop k` with
`↓(w) / x = ↓(w.drop k)`. -/
theorem leftQuotient_downClosure_singleton_of_sublist {w x : List α} (hx : x <+ w) :
    ∃ k ≤ w.length, (downClosure ({w} : Language α)).leftQuotient x =
      downClosure ({w.drop k} : Language α) := by
  have hex : ∃ k, k ≤ w.length ∧ x <+ w.take k := ⟨w.length, le_rfl, by simpa using hx⟩
  classical
  let k := Nat.find hex
  have hk : k ≤ w.length ∧ x <+ w.take k := Nat.find_spec hex
  have hmin : ∀ j < k, ¬(x <+ w.take j) := fun j hj hsub ↦
    Nat.find_min hex hj ⟨hj.le.trans hk.1, hsub⟩
  refine ⟨k, hk.1, ?_⟩
  ext y
  simp only [Language.mem_leftQuotient, mem_downClosure_singleton]
  constructor
  · intro hxy
    rcases exists_split_of_append_sublist hxy with ⟨j, hj, hxj, hyj⟩
    have hkj : k ≤ j := by
      by_contra hlt
      exact hmin j (not_le.mp hlt) hxj
    have hdrop : w.drop j <+ w.drop k := by
      rw [← Nat.add_sub_of_le hkj, ← List.drop_drop]
      exact List.drop_sublist (j - k) (w.drop k)
    exact hyj.trans hdrop
  · intro hy
    rw [← List.take_append_drop k w]
    exact hk.2.append hy

/-- Left quotient of `↓(w)` by a prefix `w.take k` equals `↓(w.drop k)`. -/
theorem leftQuotient_downClosure_take (w : List α) {k : ℕ} (hk : k ≤ w.length) :
    (downClosure ({w} : Language α)).leftQuotient (w.take k) =
      downClosure ({w.drop k} : Language α) := by
  ext y
  simp only [Language.mem_leftQuotient, mem_downClosure_singleton]
  constructor
  · intro h
    rcases exists_split_of_append_sublist h with ⟨j, hj, hkj_sub, hyj⟩
    have hkj : k ≤ j := by
      have := hkj_sub.length_le
      rw [List.length_take_of_le hk, List.length_take_of_le hj] at this
      exact this
    have hdrop : w.drop j <+ w.drop k := by
      rw [← Nat.add_sub_of_le hkj, ← List.drop_drop]
      exact List.drop_sublist (j - k) (w.drop k)
    exact hyj.trans hdrop
  · intro hy
    conv_rhs => rw [← List.take_append_drop k w]
    exact (List.Sublist.refl _).append hy

/-- Exact description of `ℛ(↓(w))` over a nonempty alphabet (`main.tex:331-341`). -/
theorem quotientSet_downClosure_singleton [Nonempty α] (w : List α) :
    quotientSet (downClosure ({w} : Language α)) =
      insert (0 : Language α)
        (Set.range fun k : Fin (w.length + 1) ↦ downClosure ({w.drop k.1} : Language α)) := by
  ext R
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x <+ w
    · rcases leftQuotient_downClosure_singleton_of_sublist hx with ⟨k, hk, hEq⟩
      exact Or.inr ⟨⟨k, Nat.lt_succ_of_le hk⟩, hEq.symm⟩
    · left
      ext y
      simp only [Language.mem_leftQuotient, mem_downClosure_singleton,
        Language.notMem_zero, iff_false]
      intro hxy
      exact hx ((List.sublist_append_left x y).trans hxy)
  · rintro (rfl | ⟨k, rfl⟩)
    · obtain ⟨a⟩ := ‹Nonempty α›
      refine ⟨List.replicate (w.length + 1) a, ?_⟩
      ext y
      simp only [Language.mem_leftQuotient, mem_downClosure_singleton,
        Language.notMem_zero, iff_false]
      intro h
      have := h.length_le
      simp only [List.length_append, List.length_replicate] at this
      omega
    · exact ⟨w.take k.1, leftQuotient_downClosure_take w (Nat.lt_succ_iff.mp k.2)⟩

/-- Lemma `state_complexity_word` (`main.tex:331-333`): for any word `w` over a nonempty alphabet,
`κ(↓(w)) = |w| + 2`. -/
theorem quotientComplexity_downClosure_singleton [Nonempty α] (w : List α) :
    quotientComplexity (downClosure ({w} : Language α)) = w.length + 2 := by
  have hinj : Function.Injective
      (fun k : Fin (w.length + 1) ↦ downClosure ({w.drop k.1} : Language α)) := by
    intro i j hij
    have hEq : downClosure ({w.drop i.1} : Language α) = downClosure ({w.drop j.1} : Language α) :=
      hij
    have h₁ : w.drop i.1 <+ w.drop j.1 := by
      have : w.drop i.1 ∈ downClosure ({w.drop j.1} : Language α) := by
        rw [← hEq]
        exact mem_downClosure_singleton.mpr (List.Sublist.refl _)
      exact mem_downClosure_singleton.mp this
    have h₂ : w.drop j.1 <+ w.drop i.1 := by
      have : w.drop j.1 ∈ downClosure ({w.drop i.1} : Language α) := by
        rw [hEq]
        exact mem_downClosure_singleton.mpr (List.Sublist.refl _)
      exact mem_downClosure_singleton.mp this
    have hlen₁ := h₁.length_le
    have hlen₂ := h₂.length_le
    simp only [List.length_drop] at hlen₁ hlen₂
    exact Fin.ext (by omega)
  have hnotmem : (0 : Language α) ∉
      Set.range (fun k : Fin (w.length + 1) ↦ downClosure ({w.drop k.1} : Language α)) := by
    rintro ⟨k, hk⟩
    have hnil : ([] : List α) ∈ (0 : Language α) := by
      rw [← hk]
      exact mem_downClosure_singleton.mpr (List.nil_sublist _)
    exact hnil
  unfold quotientComplexity
  rw [quotientSet_downClosure_singleton, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem hnotmem (Set.finite_range _),
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Downward closure of a single word is regular (without needing `[Finite α]`). -/
theorem isRegular_downClosure_singleton (w : List α) :
    (downClosure ({w} : Language α)).IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  have hsub : Set.range (downClosure ({w} : Language α)).leftQuotient ⊆
      insert (0 : Language α)
        (Set.range fun k : Fin (w.length + 1) ↦ downClosure ({w.drop k.1} : Language α)) := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x <+ w
    · rcases leftQuotient_downClosure_singleton_of_sublist hx with ⟨k, hk, hEq⟩
      exact Or.inr ⟨⟨k, Nat.lt_succ_of_le hk⟩, hEq.symm⟩
    · left
      ext y
      simp only [Language.mem_leftQuotient, mem_downClosure_singleton,
        Language.notMem_zero, iff_false]
      intro hxy
      exact hx ((List.sublist_append_left x y).trans hxy)
  exact ((Set.finite_range _).insert 0).subset hsub

/-- `quotientComplexity L` equals the `Set.ncard` of `quotientSet L`. -/
theorem quotientComplexity_eq_ncard (L : Language α) :
    quotientComplexity L = (quotientSet L).ncard := by
  unfold quotientComplexity
  exact Nat.card_coe_set_eq (quotientSet L)

/-- Pairwise distinctness characterization of `IsDividingSet`. -/
theorem isDividingSet_iff {L : Language α} {F : Set (List α)} :
    IsDividingSet L F ↔ F.Pairwise fun x y ↦ L.leftQuotient x ≠ L.leftQuotient y :=
  Iff.rfl

/-- `distinctWord a` as `List.ofFn a`. -/
theorem distinctWord_eq_ofFn {n : ℕ} (a : Fin n ↪ α) : distinctWord a = List.ofFn a := by
  unfold distinctWord
  rfl

/-- Indexing into `distinctWord a`. -/
theorem distinctWord_getElem {n : ℕ} (a : Fin n ↪ α) (i : ℕ) (hi : i < (distinctWord a).length) :
    (distinctWord a)[i] = a ⟨i, by rwa [length_distinctWord] at hi⟩ := by
  simp [distinctWord]

/-- The list of sublists of a duplicate-free word has no duplicates. -/
theorem nodup_sublists'_of_nodup {w : List α} (h : w.Nodup) : w.sublists'.Nodup := by
  induction h with
  | nil => simp [List.sublists'_nil]
  | @cons c l hcl _ ih =>
    rw [List.sublists'_cons, List.nodup_append]
    refine ⟨ih, ih.map List.cons_injective, ?_⟩
    intro u hu v hv heq
    rcases List.mem_map.mp hv with ⟨v', -, rfl⟩
    subst heq
    exact hcl c ((List.mem_sublists'.mp hu).subset List.mem_cons_self) rfl

/-- Inclusion of `wordAlphabet`s in terms of list membership. -/
theorem subset_wordAlphabet_iff {u v : List α} :
    wordAlphabet u ⊆ wordAlphabet v ↔ ∀ c ∈ u, c ∈ v :=
  Iff.rfl

end Papers.arxiv_2407_10355

end
