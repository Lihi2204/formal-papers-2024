module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakashima, Dominik Köppl, Mitsuru
   Funakoshi, Shunsuke Inenaga, Hideo Bannai, "Edit and Alphabet-Ordering Sensitivity of
   Lex-parse", arXiv:2402.19223, https://arxiv.org/abs/2402.19223. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19223.Defs
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Lattice.Nat

/-!
# Bidirectional Macro Schemes and Lex-parse Complexity Bounds

This module formalizes Storer–Szymanski bidirectional macro schemes (BMS) and proves the
three foundational bounds used in Section 3 of *Edit and Alphabet-Ordering Sensitivity of
Lex-parse* (`arXiv:2402.19223`) under standard Lean axioms:

- **Lex-parse ≥ BMS (`bmsSize_le_lexParseSize`)**: Navarro–Ochoa–Prezza (2021, Lemma 25),
  showing `b(w) ≤ v(w)`.
- **Substring complexity (`card_substringsOfLen_le_bmsSize_mul`)**: Kempa–Prezza bound
  `d_w(L) ≤ b(w) · L`.
- **Lex-parse ≤ O(b(w) log |w|) (`lexParseSize_le_bmsSize_mul_log`)**: Navarro–Ochoa–Prezza
  (2021, Theorem 26), showing `v(w) ≤ 7 · b(w) · (Nat.log 2 |w| + 1)`.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Bidirectional Macro Schemes -/

/-- A single phrase in a bidirectional macro scheme: `start` is the `0`-based target start
position, `len` is its positive length, and `src` is `none` for an explicit single-character
phrase or `some s` for a copy from `0`-based source position `s`. -/
structure BmsPhrase where
  /-- `0`-based starting position of the phrase in the string. -/
  start : ℕ
  /-- Length of the phrase (at least `1`). -/
  len : ℕ
  /-- `none` for an explicit length-`1` phrase, or `some s` for a copy from position `s`. -/
  src : Option ℕ
  deriving DecidableEq

/-- Predicate asserting that `ps` partitions the half-open interval `[pos, total)` into
contiguous phrases of positive length. -/
def IsPartitionFrom (pos total : ℕ) : List BmsPhrase → Prop
  | [] => pos = total
  | p :: ps => p.start = pos ∧ 1 ≤ p.len ∧ IsPartitionFrom (pos + p.len) total ps

@[simp]
theorem isPartitionFrom_nil (pos total : ℕ) :
    IsPartitionFrom pos total [] ↔ pos = total := by
  simp [IsPartitionFrom]

@[simp]
theorem isPartitionFrom_cons (pos total : ℕ) (p : BmsPhrase) (ps : List BmsPhrase) :
    IsPartitionFrom pos total (p :: ps) ↔
      p.start = pos ∧ 1 ≤ p.len ∧ IsPartitionFrom (pos + p.len) total ps := by
  simp [IsPartitionFrom]

/-- A *bidirectional macro scheme* (BMS) for `w` partitions `[0, |w|)` into explicit and copied
phrases such that the induced character-level reference graph is acyclic (`WellFounded`). -/
structure BidirectionalMacroScheme {α : Type*} (w : List α) where
  /-- Contiguous list of phrases partitioning `[0, w.length)`. -/
  phrases : List BmsPhrase
  /-- Character-level source pointer induced by the phrases. -/
  ptr : ℕ → Option ℕ
  /-- The phrases form a contiguous partition of `[0, w.length)`. -/
  partition : IsPartitionFrom 0 w.length phrases
  /-- Every phrase matches its source substring (or has length `1` when explicit). -/
  valid : ∀ p ∈ phrases, 1 ≤ p.len ∧ p.start + p.len ≤ w.length ∧
    match p.src with
    | none => p.len = 1
    | some s => s + p.len ≤ w.length ∧ (w.drop p.start).take p.len = (w.drop s).take p.len
  /-- Every position `i < w.length` lies in a phrase consistent with `ptr i`. -/
  cover : ∀ i < w.length, ∃ p ∈ phrases, p.start ≤ i ∧ i < p.start + p.len ∧
    match p.src with
    | none => ptr i = none
    | some s => ptr i = some (s + (i - p.start))
  /-- The decoding dependency relation is acyclic (well-founded). -/
  wf : WellFounded (fun j i ↦ i < w.length ∧ ptr i = some j)

/-- The smallest size `b(w)` (number of phrases) of any bidirectional macro scheme for `w`. -/
noncomputable def bmsSize {α : Type*} (w : List α) : ℕ :=
  sInf { k : ℕ | ∃ S : BidirectionalMacroScheme w, S.phrases.length = k }

theorem isPartitionFrom_append {a b c : ℕ} {ps₁ ps₂ : List BmsPhrase}
    (h1 : IsPartitionFrom a b ps₁) (h2 : IsPartitionFrom b c ps₂) :
    IsPartitionFrom a c (ps₁ ++ ps₂) := by
  induction ps₁ generalizing a with
  | nil => simp only [isPartitionFrom_nil] at h1; subst h1; exact h2
  | cons p ps ih =>
    rw [isPartitionFrom_cons] at h1
    rcases h1 with ⟨rfl, hlen, hrest⟩
    exact (isPartitionFrom_cons ..).mpr ⟨rfl, hlen, ih hrest⟩

theorem isPartitionFrom_le {a b : ℕ} {ps : List BmsPhrase}
    (h : IsPartitionFrom a b ps) : a ≤ b := by
  induction ps generalizing a with
  | nil => simp only [isPartitionFrom_nil] at h; omega
  | cons p ps ih =>
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨_, hlen, hrest⟩
    have := ih hrest
    omega

theorem isPartitionFrom_mem_bounds {a b : ℕ} {ps : List BmsPhrase}
    (h : IsPartitionFrom a b ps) {p : BmsPhrase} (hp : p ∈ ps) :
    a ≤ p.start ∧ 1 ≤ p.len ∧ p.start + p.len ≤ b := by
  induction ps generalizing a with
  | nil => cases hp
  | cons q qs ih =>
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨rfl, hqlen, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨le_rfl, hqlen, isPartitionFrom_le hrest⟩
    · obtain ⟨h1, h2, h3⟩ := ih hrest hmem; exact ⟨by omega, h2, h3⟩

theorem isPartitionFrom_exists_mem {a b : ℕ} {ps : List BmsPhrase}
    (h : IsPartitionFrom a b ps) {i : ℕ} (ha : a ≤ i) (hb : i < b) :
    ∃ p ∈ ps, p.start ≤ i ∧ i < p.start + p.len := by
  induction ps generalizing a with
  | nil => simp only [isPartitionFrom_nil] at h; omega
  | cons q qs ih =>
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨rfl, hqlen, hrest⟩
    by_cases hilt : i < q.start + q.len
    · exact ⟨q, List.mem_cons_self .., ha, hilt⟩
    · obtain ⟨p, hp, h1, h2⟩ := ih hrest (by omega)
      exact ⟨p, List.mem_cons_of_mem q hp, h1, h2⟩

theorem isPartitionFrom_unique {a b : ℕ} {ps : List BmsPhrase}
    (h : IsPartitionFrom a b ps) {p₁ p₂ : BmsPhrase} (h1 : p₁ ∈ ps) (h2 : p₂ ∈ ps)
    {i : ℕ} (hi1 : p₁.start ≤ i) (hi1' : i < p₁.start + p₁.len)
    (hi2 : p₂.start ≤ i) (hi2' : i < p₂.start + p₂.len) : p₁ = p₂ := by
  induction ps generalizing a with
  | nil => cases h1
  | cons r rs ih =>
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨rfl, _, hrest⟩
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · have := (isPartitionFrom_mem_bounds hrest h2').1; omega
    · have := (isPartitionFrom_mem_bounds hrest h1').1; omega
    · exact ih hrest h1' h2'

theorem isPartitionFrom_next_start {a b : ℕ} {ps : List BmsPhrase}
    (h : IsPartitionFrom a b ps) {p : BmsPhrase} (hp : p ∈ ps)
    (hlt : p.start + p.len < b) :
    ∃ q ∈ ps, q.start = p.start + p.len := by
  induction ps generalizing a with
  | nil => cases hp
  | cons r rs ih =>
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨rfl, hrlen, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · cases rs with
      | nil => simp only [isPartitionFrom_nil] at hrest; omega
      | cons q qs =>
        exact ⟨q, List.mem_cons_of_mem p (List.mem_cons_self ..),
          ((isPartitionFrom_cons ..).mp hrest).1⟩
    · obtain ⟨q, hq, hqeq⟩ := ih hrest hmem
      exact ⟨q, List.mem_cons_of_mem r hq, hqeq⟩

theorem isPartitionFrom_flatMap {a b : ℕ} {ps : List BmsPhrase}
    {f : BmsPhrase → List BmsPhrase} (hpart : IsPartitionFrom a b ps)
    (hf : ∀ p ∈ ps, IsPartitionFrom p.start (p.start + p.len) (f p)) :
    IsPartitionFrom a b (ps.flatMap f) := by
  induction ps generalizing a with
  | nil => simpa using hpart
  | cons p qs ih =>
    rw [isPartitionFrom_cons] at hpart
    rcases hpart with ⟨rfl, _, hrest⟩
    rw [List.flatMap_cons]
    exact isPartitionFrom_append (hf p (List.mem_cons_self ..))
      (ih hrest fun q hq ↦ hf q (List.mem_cons_of_mem p hq))

theorem take_drop_eq_of_subinterval {α : Type*} {w : List α}
    {a b len off L : ℕ} (hsub : (w.drop a).take len = (w.drop b).take len)
    (hL : off + L ≤ len) :
    (w.drop (a + off)).take L = (w.drop (b + off)).take L := by
  have h1 : ∀ x : ℕ, (w.drop (x + off)).take L = (((w.drop x).take len).drop off).take L := by
    intro x
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
  rw [h1 a, h1 b, hsub]

/-- Canonical character-level pointer function induced by a phrase partition of `[0, |w|)`. -/
noncomputable def ptrOfPartition {α : Type*} (w : List α) (ps : List BmsPhrase)
    (hpart : IsPartitionFrom 0 w.length ps) (i : ℕ) : Option ℕ :=
  if hi : i < w.length then
    let p := Classical.choose (isPartitionFrom_exists_mem hpart (Nat.zero_le i) hi)
    match p.src with
    | none => none
    | some s => some (s + (i - p.start))
  else
    none

theorem cover_ptrOfPartition {α : Type*} (w : List α) (ps : List BmsPhrase)
    (hpart : IsPartitionFrom 0 w.length ps) :
    ∀ i < w.length, ∃ p ∈ ps, p.start ≤ i ∧ i < p.start + p.len ∧
      match p.src with
      | none => ptrOfPartition w ps hpart i = none
      | some s => ptrOfPartition w ps hpart i = some (s + (i - p.start)) := by
  intro i hi
  have hex := isPartitionFrom_exists_mem hpart (Nat.zero_le i) hi
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1,
    (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2, ?_⟩
  simp only [ptrOfPartition, hi, ↓reduceDIte]
  cases (Classical.choose hex).src <;> rfl

private def explicitPhrases (start len : ℕ) : List BmsPhrase :=
  match len with
  | 0 => []
  | n + 1 => ⟨start, 1, none⟩ :: explicitPhrases (start + 1) n

private theorem isPartitionFrom_explicitPhrases (start len : ℕ) :
    IsPartitionFrom start (start + len) (explicitPhrases start len) := by
  induction len generalizing start with
  | zero => simp [explicitPhrases]
  | succ n ih =>
    rw [explicitPhrases, isPartitionFrom_cons]
    refine ⟨rfl, le_rfl, ?_⟩
    have h := ih (start + 1)
    rwa [show start + 1 + n = start + (n + 1) by omega] at h

private theorem mem_explicitPhrases_iff {start len : ℕ} {p : BmsPhrase} :
    p ∈ explicitPhrases start len ↔
      ∃ i, start ≤ i ∧ i < start + len ∧ p = ⟨i, 1, none⟩ := by
  induction len generalizing start with
  | zero => simp [explicitPhrases]; omega
  | succ n ih =>
    simp only [explicitPhrases, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, h1, h2, rfl⟩)
      · exact ⟨start, le_rfl, by omega, rfl⟩
      · exact ⟨i, by omega, by omega, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, by omega, rfl⟩

/-- Every string admits a trivial all-explicit bidirectional macro scheme of size `|w|`. -/
def trivialBms {α : Type*} (w : List α) : BidirectionalMacroScheme w where
  phrases := explicitPhrases 0 w.length
  ptr := fun _ ↦ none
  partition := by simpa using isPartitionFrom_explicitPhrases 0 w.length
  valid := by
    intro p hp
    obtain ⟨i, _, hi, rfl⟩ := mem_explicitPhrases_iff.mp hp
    dsimp only
    exact ⟨le_rfl, by omega, rfl⟩
  cover := by
    intro i hi
    refine ⟨⟨i, 1, none⟩, mem_explicitPhrases_iff.mpr ⟨i, Nat.zero_le _, by simpa using hi, rfl⟩,
      le_rfl, by dsimp only; omega, rfl⟩
  wf := WellFounded.intro fun _ ↦ Acc.intro _ fun _ h ↦ absurd h.2 (by simp)

theorem bmsSize_le {α : Type*} {w : List α} (S : BidirectionalMacroScheme w) :
    bmsSize w ≤ S.phrases.length :=
  Nat.sInf_le ⟨S, rfl⟩

theorem exists_opt_bms {α : Type*} (w : List α) :
    ∃ S : BidirectionalMacroScheme w, S.phrases.length = bmsSize w :=
  Nat.sInf_mem (s := { k | ∃ S : BidirectionalMacroScheme w, S.phrases.length = k })
    ⟨(trivialBms w).phrases.length, trivialBms w, rfl⟩

theorem bmsSize_pos {α : Type*} {w : List α} (hw : w ≠ []) : 0 < bmsSize w := by
  obtain ⟨S, hS⟩ := exists_opt_bms w
  rw [← hS]
  cases h : S.phrases with
  | nil =>
    have hp := S.partition
    rw [h, isPartitionFrom_nil] at hp
    exact absurd (List.eq_nil_of_length_eq_zero hp.symm) hw
  | cons _ _ => exact Nat.succ_pos _

/-! ## Lemma: `b(w) ≤ v(w)` (Navarro–Ochoa–Prezza 2021, Lemma 25) -/

private theorem append_lt_append_left_iff {α : Type*} [LinearOrder α] :
    ∀ (u x y : List α), u ++ x < u ++ y ↔ x < y
  | [], _, _ => Iff.rfl
  | c :: us, x, y => by
    simp only [List.cons_append]
    have hcons : (c :: (us ++ x) < c :: (us ++ y)) ↔ (us ++ x < us ++ y) := by
      constructor
      · intro h
        cases h with
        | rel hlt => exact absurd hlt (lt_irrefl _)
        | cons h => exact h
      · exact List.Lex.cons
    rw [hcons]
    exact append_lt_append_left_iff us x y

private theorem drop_add_lt_of_drop_lt_of_lt_lcpLen {α : Type*} [LinearOrder α] {w : List α}
    {i j t : ℕ} (hlt : w.drop j < w.drop i)
    (ht : t < List.lcpLen (w.drop i) (w.drop j)) :
    w.drop (j + t) < w.drop (i + t) := by
  have htake : (w.drop i).take t = (w.drop j).take t :=
    (List.le_lcpLen_iff.mp (le_of_lt ht)).2.2
  have hi : w.drop i = (w.drop i).take t ++ w.drop (i + t) := by
    rw [← List.drop_drop, List.take_append_drop]
  have hj : w.drop j = (w.drop i).take t ++ w.drop (j + t) := by
    rw [htake, ← List.drop_drop, List.take_append_drop]
  rw [hi, hj] at hlt
  exact (append_lt_append_left_iff _ _ _).mp hlt

private def lexParseBmsHead {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) : BmsPhrase :=
  match prevSuffixPos w i with
  | none => ⟨i, 1, none⟩
  | some j =>
    if List.lcpLen (w.drop i) (w.drop j) = 0 then ⟨i, 1, none⟩
    else ⟨i, List.lcpLen (w.drop i) (w.drop j), some j⟩

private def lexParseBmsPhrases {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    List BmsPhrase :=
  if i < w.length then
    lexParseBmsHead w i :: lexParseBmsPhrases w (i + lexStep w i)
  else
    []
termination_by w.length - i
decreasing_by
  have h1 := one_le_lexStep w i
  omega

private theorem lexParseBmsPhrases_length {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    (lexParseBmsPhrases w i).length = (lexParseFrom w i).length := by
  by_cases hi : i < w.length
  · rw [lexParseBmsPhrases, lexParseFrom_of_lt hi]
    simp only [hi, ↓reduceIte, List.length_cons]
    congr 1
    exact lexParseBmsPhrases_length w (i + lexStep w i)
  · rw [lexParseBmsPhrases, lexParseFrom_of_ge (not_lt.mp hi)]
    simp [hi]
termination_by w.length - i
decreasing_by
  have h1 := one_le_lexStep w i
  omega

private theorem lexParseBmsHead_start {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    (lexParseBmsHead w i).start = i := by
  unfold lexParseBmsHead
  cases prevSuffixPos w i with
  | none => rfl
  | some j => dsimp only; split_ifs <;> rfl

private theorem lexParseBmsHead_len {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    (hi : i < w.length) :
    (lexParseBmsHead w i).len = lexStep w i := by
  rw [lexStep_eq_max]
  unfold lexParseBmsHead
  cases h : prevSuffixPos w i with
  | none =>
    have hl := lexLcp_eq_zero_of_min hi ((prevSuffixPos_eq_none_iff hi).mp h)
    rw [hl]; rfl
  | some j =>
    have hl := lexLcp_eq_of_isPrevSuffix hi ((prevSuffixPos_eq_some_iff hi).mp h)
    rw [hl]
    dsimp only
    split_ifs with hz
    · rw [hz]; rfl
    · dsimp only; omega

private theorem isPartitionFrom_lexParseBmsPhrases {α : Type*} [LinearOrder α]
    (w : List α) (i : ℕ) (hi : i ≤ w.length) :
    IsPartitionFrom i w.length (lexParseBmsPhrases w i) := by
  by_cases hlt : i < w.length
  · rw [lexParseBmsPhrases]
    simp only [hlt, ↓reduceIte, isPartitionFrom_cons]
    have hlen_eq := lexParseBmsHead_len hlt
    have h1 := one_le_lexStep w i
    have hrem := lexStep_le_remaining hlt
    refine ⟨lexParseBmsHead_start w i, by omega, ?_⟩
    rw [hlen_eq]
    exact isPartitionFrom_lexParseBmsPhrases w (i + lexStep w i) (by omega)
  · rw [lexParseBmsPhrases]
    simp only [hlt, ↓reduceIte, isPartitionFrom_nil]
    omega
termination_by w.length - i
decreasing_by
  have := one_le_lexStep w i
  omega

private theorem lexParseBmsPhrases_valid {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    ∀ p ∈ lexParseBmsPhrases w i,
      1 ≤ p.len ∧ p.start + p.len ≤ w.length ∧
      match p.src with
      | none => p.len = 1
      | some s =>
        s + p.len ≤ w.length ∧ (w.drop p.start).take p.len = (w.drop s).take p.len ∧
        w.drop s < w.drop p.start ∧ p.len ≤ List.lcpLen (w.drop p.start) (w.drop s) := by
  by_cases hlt : i < w.length
  · intro p hp
    rw [lexParseBmsPhrases] at hp
    simp only [hlt, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · unfold lexParseBmsHead
      cases hprev : prevSuffixPos w i with
      | none => dsimp only; exact ⟨le_rfl, by omega, rfl⟩
      | some j =>
        have hspec := (prevSuffixPos_eq_some_iff hlt).mp hprev
        dsimp only
        split_ifs with hz
        · dsimp only; exact ⟨le_rfl, by omega, rfl⟩
        · dsimp only
          have hlcp_pos : 1 ≤ List.lcpLen (w.drop i) (w.drop j) := by omega
          have hle_i := List.lcpLen_le_length_left (w.drop i) (w.drop j)
          have hle_j := List.lcpLen_le_length_right (w.drop i) (w.drop j)
          rw [List.length_drop] at hle_i hle_j
          have htake := ((List.le_lcpLen_iff (u := w.drop i) (v := w.drop j)).mp le_rfl).2.2
          exact ⟨hlcp_pos, by omega, by omega, htake, hspec.drop_lt, le_rfl⟩
    · exact lexParseBmsPhrases_valid w (i + lexStep w i) p hp'
  · intro p hp
    rw [lexParseBmsPhrases] at hp
    simp [hlt] at hp
termination_by w.length - i
decreasing_by
  have := one_le_lexStep w i
  omega

/-- **Navarro–Ochoa–Prezza (2021, Lemma 25)**: The size `b(w)` of the smallest bidirectional
macro scheme never exceeds the lex-parse size `v(w)`. -/
theorem bmsSize_le_lexParseSize {α : Type*} [LinearOrder α] (w : List α) :
    bmsSize w ≤ lexParseSize w := by
  classical
  let ps := lexParseBmsPhrases w 0
  have hpart : IsPartitionFrom 0 w.length ps :=
    isPartitionFrom_lexParseBmsPhrases w 0 (Nat.zero_le _)
  have hval := lexParseBmsPhrases_valid w 0
  let ptr : ℕ → Option ℕ := ptrOfPartition w ps hpart
  have hcover := cover_ptrOfPartition w ps hpart
  have hwf : WellFounded (fun j i ↦ i < w.length ∧ ptr i = some j) := by
    let rank : ℕ → ℕ := fun i ↦ (suffixArray w).idxOf i
    refine Subrelation.wf (r := InvImage (· < ·) rank) ?_ (InvImage.wf rank Nat.lt_wfRel.wf)
    intro j i ⟨hi, hptr⟩
    obtain ⟨p, hp, hpi, hip, hmatch⟩ := hcover i hi
    have hpv := hval p hp
    cases hsrc : p.src with
    | none =>
      rw [hsrc] at hmatch
      change ptr i = none at hmatch
      rw [hmatch] at hptr
      exact absurd hptr (by simp)
    | some s =>
      rw [hsrc] at hmatch hpv
      change ptr i = some (s + (i - p.start)) at hmatch
      rw [hmatch] at hptr
      have hj_eq : j = s + (i - p.start) := Option.some.inj hptr.symm
      subst hj_eq
      have hdrop_lt : w.drop (s + (i - p.start)) < w.drop i := by
        have hi_eq : i = p.start + (i - p.start) := by omega
        conv_rhs => rw [hi_eq]
        exact drop_add_lt_of_drop_lt_of_lt_lcpLen hpv.2.2.2.2.1 (by omega)
      have hj_lt : s + (i - p.start) < w.length := by omega
      have hsa := isSuffixArray_suffixArray w
      have hrank_eq : ∀ x (hx : x < w.length) r (hr : r < (suffixArray w).length),
          (suffixArray w)[r] = x → rank x = r := by
        intro x _ r hr hrx
        have hmem : x ∈ suffixArray w := by rw [← hrx]; exact List.getElem_mem hr
        have hlt_idx := List.idxOf_lt_length_iff.mpr hmem
        have hget : (suffixArray w)[(suffixArray w).idxOf x]'hlt_idx = x :=
          List.getElem_idxOf hlt_idx
        exact (hsa.getElem_eq_getElem_iff hlt_idx hr).mp (hget.trans hrx.symm)
      obtain ⟨ri, hri, hri_eq⟩ := hsa.exists_getElem_eq hi
      obtain ⟨rj, hrj, hrj_eq⟩ := hsa.exists_getElem_eq hj_lt
      change rank (s + (i - p.start)) < rank i
      rw [hrank_eq i hi ri hri hri_eq, hrank_eq _ hj_lt rj hrj hrj_eq,
        hsa.lt_iff_drop_lt hrj hri, hrj_eq, hri_eq]
      exact hdrop_lt
  let S : BidirectionalMacroScheme w :=
    { phrases := ps
      ptr := ptr
      partition := hpart
      valid := fun p hp ↦ by
        have hv := hval p hp
        refine ⟨hv.1, hv.2.1, ?_⟩
        cases hsrc : p.src with
        | none => simpa [hsrc] using hv.2.2
        | some s => rw [hsrc] at hv; exact ⟨hv.2.2.1, hv.2.2.2.1⟩
      cover := hcover
      wf := hwf }
  calc bmsSize w ≤ S.phrases.length := bmsSize_le S
    _ = (lexParseFrom w 0).length := lexParseBmsPhrases_length w 0
    _ = lexParseSize w := by rw [lexParseSize_eq_length, lexParse_eq_from_zero]

/-! ## Substring Complexity Bound: `d_w(L) ≤ b(w) · L` -/

/-- The finite set of distinct substrings of `w` of exact length `L`. -/
def substringsOfLen {α : Type*} [DecidableEq α] (w : List α) (L : ℕ) : Finset (List α) :=
  ((Finset.range (w.length + 1)).filter (fun i ↦ i + L ≤ w.length)).image
    (fun i ↦ (w.drop i).take L)

/-- **Kempa–Prezza substring complexity bound**: for any BMS `S` of `w` and `L ≥ 1`, every
length-`L` substring occurs covering some phrase starting position, so `d_w(L) ≤ |S| · L`. -/
theorem card_substringsOfLen_le_bms {α : Type*} [DecidableEq α] {w : List α}
    (S : BidirectionalMacroScheme w) {L : ℕ} (hL : 1 ≤ L) :
    (substringsOfLen w L).card ≤ S.phrases.length * L := by
  have htrace : ∀ i, i + L ≤ w.length →
      ∃ (i' : ℕ) (p : BmsPhrase), p ∈ S.phrases ∧ i' + L ≤ w.length ∧
        (w.drop i').take L = (w.drop i).take L ∧ i' ≤ p.start ∧ p.start < i' + L := by
    intro i
    refine S.wf.induction (C := fun i ↦ i + L ≤ w.length →
      ∃ (i' : ℕ) (p : BmsPhrase), p ∈ S.phrases ∧ i' + L ≤ w.length ∧
        (w.drop i').take L = (w.drop i).take L ∧ i' ≤ p.start ∧ p.start < i' + L) i ?_
    intro x ih hxL
    have hx : x < w.length := by omega
    obtain ⟨p, hp, hpx, hxp, hmatch⟩ := S.cover x hx
    have hpv := S.valid p hp
    rcases eq_or_lt_of_le hpx with rfl | hplt
    · exact ⟨p.start, p, hp, hxL, rfl, le_rfl, by omega⟩
    · by_cases hend : p.start + p.len < x + L
      · obtain ⟨q, hq, hqstart⟩ := isPartitionFrom_next_start S.partition hp (by omega)
        exact ⟨x, q, hq, hxL, rfl, by omega, by omega⟩
      · cases hsrc : p.src with
        | none => rw [hsrc] at hpv; omega
        | some s =>
          rw [hsrc] at hmatch hpv
          have hx'L : s + (x - p.start) + L ≤ w.length := by omega
          have heq : (w.drop (s + (x - p.start))).take L = (w.drop x).take L := by
            have hx_eq : x = p.start + (x - p.start) := by omega
            conv_rhs => rw [hx_eq]
            exact (take_drop_eq_of_subinterval hpv.2.2.2 (by omega)).symm
          obtain ⟨i', q, hq, hi'L, heq', h1, h2⟩ :=
            ih (s + (x - p.start)) ⟨hx, hmatch⟩ hx'L
          exact ⟨i', q, hq, hi'L, heq'.trans heq, h1, h2⟩
  let g : ℕ × ℕ → List α := fun k ↦
    match S.phrases[k.1]? with
    | none => []
    | some p => (w.drop (p.start - k.2)).take L
  have hsub : substringsOfLen w L ⊆
      ((Finset.range S.phrases.length) ×ˢ (Finset.range L)).image g := by
    intro u hu
    simp only [substringsOfLen, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨i, ⟨_, hiL⟩, rfl⟩ := hu
    obtain ⟨i', p, hp, _, heq, h1, h2⟩ := htrace i hiL
    obtain ⟨m, hm, hpm⟩ := List.mem_iff_getElem.mp hp
    refine Finset.mem_image.mpr ⟨(m, p.start - i'), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm, Finset.mem_range.mpr (by omega)⟩
    · simp only [g, List.getElem?_eq_getElem hm, hpm]
      rw [show p.start - (p.start - i') = i' by omega, heq]
  calc (substringsOfLen w L).card
      ≤ (((Finset.range S.phrases.length) ×ˢ (Finset.range L)).image g).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range S.phrases.length) ×ˢ (Finset.range L)).card := Finset.card_image_le
    _ = S.phrases.length * L := by simp [Finset.card_product]

theorem card_substringsOfLen_le_bmsSize_mul {α : Type*} [DecidableEq α] (w : List α)
    {L : ℕ} (hL : 1 ≤ L) :
    (substringsOfLen w L).card ≤ bmsSize w * L := by
  obtain ⟨S, hS⟩ := exists_opt_bms w
  rw [← hS]
  exact card_substringsOfLen_le_bms S hL

/-! ## Lemma: `v(w) ≤ 7 · b(w) · (log₂ |w| + 1)` (Navarro–Ochoa–Prezza 2021, Theorem 26) -/

private def lexParseSpans {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) : List (ℕ × ℕ) :=
  if i < w.length then
    (i, lexStep w i) :: lexParseSpans w (i + lexStep w i)
  else
    []
termination_by w.length - i
decreasing_by
  have := one_le_lexStep w i
  omega

private theorem lexParseSpans_length {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    (lexParseSpans w i).length = (lexParseFrom w i).length := by
  by_cases hi : i < w.length
  · rw [lexParseSpans, lexParseFrom_of_lt hi]
    simp only [hi, ↓reduceIte, List.length_cons]
    congr 1
    exact lexParseSpans_length w (i + lexStep w i)
  · rw [lexParseSpans, lexParseFrom_of_ge (not_lt.mp hi)]
    simp [hi]
termination_by w.length - i
decreasing_by
  have := one_le_lexStep w i
  omega

private theorem lexParseSpans_mem_spec {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    ∀ p ∈ lexParseSpans w i,
      i ≤ p.1 ∧ p.1 < w.length ∧ p.2 = lexStep w p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ w.length := by
  by_cases hi : i < w.length
  · intro p hp
    rw [lexParseSpans] at hp
    simp only [hi, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨le_rfl, hi, rfl, one_le_lexStep w i, by have := lexStep_le_remaining hi; omega⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := lexParseSpans_mem_spec w (i + lexStep w i) p hp'
      exact ⟨by have := one_le_lexStep w i; omega, h2, h3, h4, h5⟩
  · intro p hp
    rw [lexParseSpans] at hp
    simp [hi] at hp
termination_by w.length - i
decreasing_by
  have := one_le_lexStep w i
  omega

private theorem lexParseSpans_pairwise {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    (lexParseSpans w i).Pairwise (fun p q ↦ p.1 + p.2 ≤ q.1) := by
  by_cases hi : i < w.length
  · rw [lexParseSpans]
    simp only [hi, ↓reduceIte, List.pairwise_cons]
    refine ⟨fun q hq ↦ (lexParseSpans_mem_spec w (i + lexStep w i) q hq).1,
      lexParseSpans_pairwise w (i + lexStep w i)⟩
  · rw [lexParseSpans]
    simp [hi]
termination_by w.length - i
decreasing_by
  have := one_le_lexStep w i
  omega

private theorem pairwise_disjoint_of_le_start {l : List (ℕ × ℕ)}
    (hpw : l.Pairwise (fun p q ↦ p.1 + p.2 ≤ q.1))
    (hpos : ∀ p ∈ l, 1 ≤ p.2) : l.Nodup := by
  refine hpw.imp_of_mem ?_
  intro p q hp _ hle heq
  subst heq
  have := hpos p hp
  omega

private theorem card_filter_le_of_step_ge {l : List (ℕ × ℕ)}
    (hpw : l.Pairwise (fun p q ↦ p.1 + p.2 ≤ q.1)) {M : ℕ}
    (hM : ∀ p ∈ l, M ≤ p.2) :
    ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i ≤ j → l[i].1 + (j - i) * M ≤ l[j].1 := by
  induction l with
  | nil => intro i j hi; simp at hi
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j' =>
        have hxM : M ≤ x.2 := hM x (List.mem_cons_self ..)
        have hxs := ih hpw.2 (fun p hp ↦ hM p (List.mem_cons_of_mem x hp))
          (i := 0) (j := j') (by simp at hj; omega) (by simp at hj; omega) (Nat.zero_le _)
        have hx0 : x.1 + x.2 ≤ (xs[0]'(by simp at hj; omega)).1 :=
          hpw.1 _ (List.getElem_mem _)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.sub_zero] at hxs ⊢
        rw [Nat.add_one_mul]
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact ih hpw.2 (fun p hp ↦ hM p (List.mem_cons_of_mem x hp))
          (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- **Navarro–Ochoa–Prezza (2021, Theorem 26)**: For any nonempty string `w`, the lex-parse size
satisfies `v(w) ≤ 7 · b(w) · (Nat.log 2 |w| + 1)`. -/
theorem lexParseSize_le_bmsSize_mul_log {α : Type*} [LinearOrder α] {w : List α} (hw : w ≠ []) :
    lexParseSize w ≤ 7 * bmsSize w * (Nat.log 2 w.length + 1) := by
  let spans := lexParseSpans w 0
  have hspans_len : spans.length = lexParseSize w := by
    rw [lexParseSize_eq_length, lexParse_eq_from_zero]
    exact lexParseSpans_length w 0
  have hspec : ∀ p ∈ spans,
      0 ≤ p.1 ∧ p.1 < w.length ∧ p.2 = lexStep w p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ w.length :=
    lexParseSpans_mem_spec w 0
  have hpw : spans.Pairwise (fun p q ↦ p.1 + p.2 ≤ q.1) := lexParseSpans_pairwise w 0
  have hnodup : spans.Nodup :=
    pairwise_disjoint_of_le_start hpw (fun p hp ↦ (hspec p hp).2.2.2.1)
  have hb_pos : 1 ≤ bmsSize w := bmsSize_pos hw
  let expl := spans.toFinset.filter (fun p ↦ lexLcp w p.1 = 0)
  let copy := spans.toFinset.filter (fun p ↦ 1 ≤ lexLcp w p.1)
  have hcard_total : spans.toFinset.card = expl.card + copy.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [expl, copy, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h0 : lexLcp w p.1 = 0
        · exact Or.inl ⟨hp, h0⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [expl, copy, Finset.mem_filter] at h1 h2
      omega
  have hexpl_le : expl.card ≤ bmsSize w := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (w.drop p.1).take 1) (expl : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      dsimp only at heq
      simp only [Finset.mem_coe, expl, Finset.mem_filter, List.mem_toFinset] at hp hq
      have hp_lt := (hspec p hp.1).2.1
      have hq_lt := (hspec q hq.1).2.1
      have hp_head : (w.drop p.1).take 1 = [w[p.1]] := by
        rw [List.drop_eq_getElem_cons hp_lt]; rfl
      have hq_head : (w.drop q.1).take 1 = [w[q.1]] := by
        rw [List.drop_eq_getElem_cons hq_lt]; rfl
      rw [hp_head, hq_head, List.singleton_inj] at heq
      have hp_min := (isExplicitAt_iff_min_with_head hp_lt).mp
        (isExplicitAt_iff.mpr ⟨hp_lt, hp.2⟩) q.1 hq_lt heq.symm
      have hq_min := (isExplicitAt_iff_min_with_head hq_lt).mp
        (isExplicitAt_iff.mpr ⟨hq_lt, hq.2⟩) p.1 hp_lt heq
      have hdrop_eq : w.drop p.1 = w.drop q.1 := le_antisymm hp_min hq_min
      have hlen_eq := congrArg List.length hdrop_eq
      simp only [List.length_drop] at hlen_eq
      have h1 : p.1 = q.1 := by omega
      have h2 : p.2 = q.2 := by rw [(hspec p hp.1).2.2.1, (hspec q hq.1).2.2.1, h1]
      exact Prod.ext h1 h2
    have himg : expl.image (fun p ↦ (w.drop p.1).take 1) ⊆ substringsOfLen w 1 := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      simp only [expl, Finset.mem_filter, List.mem_toFinset] at hp
      have hp_lt := (hspec p hp.1).2.1
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩
    calc expl.card = (expl.image (fun p ↦ (w.drop p.1).take 1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (substringsOfLen w 1).card := Finset.card_le_card himg
      _ ≤ bmsSize w * 1 := card_substringsOfLen_le_bmsSize_mul w le_rfl
      _ = bmsSize w := Nat.mul_one _
  let bucket (r : ℕ) : Finset (ℕ × ℕ) := copy.filter (fun p ↦ Nat.log 2 p.2 = r)
  have hcopy_eq : copy.card = ∑ r ∈ Finset.range (Nat.log 2 w.length + 1), (bucket r).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [bucket, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hp
        have hp_sp : p ∈ spans := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
        have hp_le : p.2 ≤ w.length := by have := (hspec p hp_sp).2.2.2.2; omega
        exact ⟨Nat.log 2 p.2, Nat.lt_succ_of_le (Nat.log_mono_right hp_le), hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro r₁ _ r₂ _ hne
      change Disjoint (bucket r₁) (bucket r₂)
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [bucket, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hbucket_le : ∀ r, (bucket r).card ≤ 3 * bmsSize w + 3 := by
    intro r
    let M := 2 ^ r
    have hM_pos : 1 ≤ M := Nat.one_le_two_pow
    have hbucket_len : ∀ p ∈ bucket r, M ≤ p.2 ∧ p.2 < 2 * M ∧ lexLcp w p.1 = p.2 := by
      intro p hp
      simp only [bucket, copy, Finset.mem_filter, List.mem_toFinset] at hp
      have hp1 : 1 ≤ p.2 := (hspec p hp.1.1).2.2.2.1
      have hlo : M ≤ p.2 := by
        dsimp only [M]; rw [← hp.2]; exact Nat.pow_log_le_self 2 (by omega)
      have hhi : p.2 < 2 * M := by
        have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) p.2
        rw [hp.2, pow_succ'] at this
        exact this
      have hlcp : lexLcp w p.1 = p.2 := by
        rw [(hspec p hp.1.1).2.2.1, lexStep_eq_max, max_eq_right hp.1.2]
      exact ⟨hlo, hhi, hlcp⟩
    let K := (bucket r).filter (fun p ↦ M - 1 ≤ p.1 ∧ p.1 + 3 * M ≤ w.length)
    let leftB := (bucket r).filter (fun p ↦ p.1 < M - 1)
    let rightB := (bucket r).filter (fun p ↦ w.length < p.1 + 3 * M)
    have hbucket_sub : bucket r ⊆ K ∪ leftB ∪ rightB := by
      intro p hp
      simp only [K, leftB, rightB, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : p.1 < M - 1
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
      · by_cases h2 : w.length < p.1 + 3 * M
        · exact Or.inr ⟨hp, h2⟩
        · exact Or.inl (Or.inl ⟨hp, by omega, by omega⟩)
    have hleft_le : leftB.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      simp only [leftB, Finset.mem_filter] at hp hq
      have hp_sp : p ∈ spans := List.mem_toFinset.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hp.1).1).1
      have hq_sp : q ∈ spans := List.mem_toFinset.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hq.1).1).1
      have hpM := (hbucket_len p hp.1).1
      have hqM := (hbucket_len q hq.1).1
      obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hp_sp
      obtain ⟨iq, hiq, rfl⟩ := List.mem_iff_getElem.mp hq_sp
      rcases lt_trichotomy ip iq with hlt | heq | hgt
      · have := List.pairwise_iff_getElem.mp hpw ip iq hip hiq hlt; omega
      · subst heq; rfl
      · have := List.pairwise_iff_getElem.mp hpw iq ip hiq hip hgt; omega
    have hright_le : rightB.card ≤ 2 := by
      let rlist := spans.filter (fun p ↦ p ∈ rightB)
      have hrlist_mem : ∀ p, p ∈ rlist ↔ p ∈ spans ∧ p ∈ rightB := fun p ↦ by simp [rlist]
      have hrlist_pw : rlist.Pairwise (fun p q ↦ p.1 + p.2 ≤ q.1) := hpw.filter _
      have hrlist_nodup : rlist.Nodup := hnodup.filter _
      have hrcard : rightB.card = rlist.length := by
        have hperm : rlist.toFinset = rightB := by
          ext p
          rw [List.mem_toFinset, hrlist_mem, and_iff_right_iff_imp]
          intro hp
          exact List.mem_toFinset.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        rw [← hperm, List.toFinset_card_of_nodup hrlist_nodup]
      rw [hrcard]
      by_contra hgt
      push Not at hgt
      have h0 : 0 < rlist.length := by omega
      have h2 : 2 < rlist.length := by omega
      have hM_all : ∀ p ∈ rlist, M ≤ p.2 := fun p hp ↦
        (hbucket_len p (Finset.mem_filter.mp ((hrlist_mem p).mp hp).2).1).1
      have hsep := card_filter_le_of_step_ge hrlist_pw hM_all h0 h2 (Nat.zero_le 2)
      have h0_mem : rlist[0] ∈ rightB := ((hrlist_mem _).mp (List.getElem_mem h0)).2
      have h0_gt : w.length < rlist[0].1 + 3 * M := (Finset.mem_filter.mp h0_mem).2
      have h2_M : M ≤ rlist[2].2 := hM_all _ (List.getElem_mem h2)
      have h2_sp : rlist[2] ∈ spans := ((hrlist_mem _).mp (List.getElem_mem h2)).1
      have h2_end : rlist[2].1 + rlist[2].2 ≤ w.length := (hspec _ h2_sp).2.2.2.2
      omega
    have hK_le : K.card ≤ 3 * bmsSize w := by
      let f : (ℕ × ℕ) × ℕ → List α := fun x ↦ (w.drop (x.1.1 - x.2)).take (3 * M)
      have hmin_prop : ∀ p ∈ K, ∀ t < M, ∀ q, q + 3 * M ≤ w.length →
          (w.drop q).take (3 * M) = (w.drop (p.1 - t)).take (3 * M) →
          ¬(w.drop q < w.drop (p.1 - t)) := by
        intro p hp t ht q hqL heq hlt
        have hp_b : p ∈ bucket r := (Finset.mem_filter.mp hp).1
        have hp_bounds := (Finset.mem_filter.mp hp).2
        have hp_len := hbucket_len p hp_b
        have hp_sp : p ∈ spans := List.mem_toFinset.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hp_b).1).1
        have hp_lt : p.1 < w.length := (hspec p hp_sp).2.1
        have hlcp_ge : 3 * M ≤ List.lcpLen (w.drop (p.1 - t)) (w.drop q) := by
          rw [List.le_lcpLen_iff, List.length_drop, List.length_drop]
          exact ⟨by omega, by omega, heq.symm⟩
        have hqt_lt_p : w.drop (q + t) < w.drop p.1 := by
          have h1 : p.1 = (p.1 - t) + t := by omega
          conv_rhs => rw [h1]
          exact drop_add_lt_of_drop_lt_of_lt_lcpLen hlt (by omega)
        have hqt_in : q + t < w.length := by omega
        obtain ⟨j, hj⟩ : ∃ j, prevSuffixPos w p.1 = some j := by
          cases hpr : prevSuffixPos w p.1 with
          | none =>
            exact absurd ((prevSuffixPos_eq_none_iff hp_lt).mp hpr (q + t) hqt_in)
              (not_le_of_gt hqt_lt_p)
          | some j => exact ⟨j, rfl⟩
        have hprev := (prevSuffixPos_eq_some_iff hp_lt).mp hj
        have hqt_le_j : w.drop (q + t) ≤ w.drop j := hprev.max_lt (q + t) hqt_in hqt_lt_p
        have hlcp_qt : 3 * M - t ≤ List.lcpLen (w.drop (q + t)) (w.drop p.1) := by
          rw [List.le_lcpLen_iff, List.length_drop, List.length_drop]
          refine ⟨by omega, by omega, ?_⟩
          have h1 : p.1 = (p.1 - t) + t := by omega
          conv_rhs => rw [h1]
          exact take_drop_eq_of_subinterval heq (by omega)
        have hlcp_j : List.lcpLen (w.drop (q + t)) (w.drop p.1) ≤
            List.lcpLen (w.drop j) (w.drop p.1) :=
          List.lcpLen_le_lcpLen_of_le_of_le_right hqt_le_j (le_of_lt hprev.drop_lt)
        have hlcp_eq : lexLcp w p.1 = List.lcpLen (w.drop p.1) (w.drop j) :=
          lexLcp_eq_of_isPrevSuffix hp_lt hprev
        rw [List.lcpLen_comm] at hlcp_eq
        omega
      have hinj : Set.InjOn f ((K ×ˢ Finset.range M : Finset _) : Set _) := by
        intro ⟨p₁, t₁⟩ h1 ⟨p₂, t₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
        have hpos_eq : p₁.1 - t₁ = p₂.1 - t₂ := by
          have h1L : p₁.1 - t₁ + 3 * M ≤ w.length := by
            have := (Finset.mem_filter.mp h1.1).2; omega
          have h2L : p₂.1 - t₂ + 3 * M ≤ w.length := by
            have := (Finset.mem_filter.mp h2.1).2; omega
          have hnot1 : ¬(w.drop (p₂.1 - t₂) < w.drop (p₁.1 - t₁)) :=
            hmin_prop p₁ h1.1 t₁ h1.2 (p₂.1 - t₂) h2L heq.symm
          have hnot2 : ¬(w.drop (p₁.1 - t₁) < w.drop (p₂.1 - t₂)) :=
            hmin_prop p₂ h2.1 t₂ h2.2 (p₁.1 - t₁) h1L heq
          have hdrop_eq : w.drop (p₁.1 - t₁) = w.drop (p₂.1 - t₂) :=
            le_antisymm (not_lt.mp hnot1) (not_lt.mp hnot2)
          have hlen_eq := congrArg List.length hdrop_eq
          simp only [List.length_drop] at hlen_eq
          omega
        have hp_eq : p₁ = p₂ := by
          have hp₁_sp : p₁ ∈ spans := List.mem_toFinset.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).1).1
          have hp₂_sp : p₂ ∈ spans := List.mem_toFinset.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).1).1
          have hM₁ := (hbucket_len p₁ (Finset.mem_filter.mp h1.1).1).1
          have hM₂ := (hbucket_len p₂ (Finset.mem_filter.mp h2.1).1).1
          have hb₁ := (Finset.mem_filter.mp h1.1).2.1
          have hb₂ := (Finset.mem_filter.mp h2.1).2.1
          obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hp₁_sp
          obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hp₂_sp
          rcases lt_trichotomy i₁ i₂ with hlt | heq' | hgt
          · have := List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ hlt; omega
          · subst heq'; rfl
          · have := List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ hgt; omega
        subst hp_eq
        have hb₁ := (Finset.mem_filter.mp h1.1).2.1
        have ht_eq : t₁ = t₂ := by omega
        rw [ht_eq]
      have himg : (K ×ˢ Finset.range M).image f ⊆ substringsOfLen w (3 * M) := by
        intro u hu
        obtain ⟨⟨p, t⟩, hpt, rfl⟩ := Finset.mem_image.mp hu
        simp only [Finset.mem_product, Finset.mem_range] at hpt
        have hpb := (Finset.mem_filter.mp hpt.1).2
        exact Finset.mem_image.mpr ⟨p.1 - t, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩
      have hprod : K.card * M ≤ 3 * bmsSize w * M := by
        calc K.card * M = (K ×ˢ Finset.range M).card := by simp [Finset.card_product]
          _ = ((K ×ˢ Finset.range M).image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (substringsOfLen w (3 * M)).card := Finset.card_le_card himg
          _ ≤ bmsSize w * (3 * M) := card_substringsOfLen_le_bmsSize_mul w (by omega)
          _ = 3 * bmsSize w * M := by ring
      exact Nat.le_of_mul_le_mul_right hprod hM_pos
    calc (bucket r).card ≤ (K ∪ leftB ∪ rightB).card := Finset.card_le_card hbucket_sub
      _ ≤ (K ∪ leftB).card + rightB.card := Finset.card_union_le _ _
      _ ≤ K.card + leftB.card + rightB.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 * bmsSize w + 1 + 2 := by omega
      _ = 3 * bmsSize w + 3 := by omega
  have hcopy_le : copy.card ≤ (3 * bmsSize w + 3) * (Nat.log 2 w.length + 1) := by
    calc copy.card = ∑ r ∈ Finset.range (Nat.log 2 w.length + 1), (bucket r).card := hcopy_eq
      _ ≤ ∑ _ ∈ Finset.range (Nat.log 2 w.length + 1), (3 * bmsSize w + 3) :=
        Finset.sum_le_sum fun r _ ↦ hbucket_le r
      _ = (Nat.log 2 w.length + 1) * (3 * bmsSize w + 3) := by simp
      _ = (3 * bmsSize w + 3) * (Nat.log 2 w.length + 1) := Nat.mul_comm _ _
  have htot : lexParseSize w = expl.card + copy.card := by
    rw [← hspans_len, ← List.toFinset_card_of_nodup hnodup, hcard_total]
  have h1 : 3 * bmsSize w + 3 ≤ 6 * bmsSize w := by omega
  have h2 : copy.card ≤ 6 * bmsSize w * (Nat.log 2 w.length + 1) :=
    le_trans hcopy_le (Nat.mul_le_mul_right _ h1)
  have h3 : bmsSize w ≤ bmsSize w * (Nat.log 2 w.length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  calc lexParseSize w = expl.card + copy.card := htot
    _ ≤ bmsSize w + 6 * bmsSize w * (Nat.log 2 w.length + 1) := Nat.add_le_add hexpl_le h2
    _ ≤ bmsSize w * (Nat.log 2 w.length + 1) + 6 * bmsSize w * (Nat.log 2 w.length + 1) :=
      Nat.add_le_add_right h3 _
    _ = 7 * bmsSize w * (Nat.log 2 w.length + 1) := by ring

end Papers.arxiv_2402_19223
