module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Data.List.Nodup

import Mathlib.Data.Nat.Basic

/-!
# Polycyclic Normal-Form Ordering and 1-Indexed GAP Lookup

This module provides the polycyclic normal-form element-ordering infrastructure and 1-indexed
GAP `Elements(G)` table-lookup helpers used in the formalization of Andrew C. Brady,
*New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*
(`arXiv:2406.09550v2`), in Lean with standard Lean axioms:

1. **GAP polycyclic normal-form `shortlex` ordering (`pcgsExpandedWord`, `pcgsShortLexLt`,
   `isPcgsShortLexSorted`)**:
   In GAP's `SmallGrp` library, elements of a polycyclic group (`PcGroup`) with normal-form
   exponent vectors `(e₀, …, e_{m-1})` are ordered by `shortlex` on the expanded generator word
   `0^{e₀} 1^{e₁} … (m - 1)^{e_{m-1}}`, comparing total word length `∑ᵢ eᵢ` first and breaking
   ties lexicographically (`pcgsExpandedWord`, `pcgsShortLexLt`, `isPcgsShortLexSorted`).
2. **Tail-safe length verification and 1-indexed GAP lookup (`checkLengthEq`,
   `selectOneIndexed`, `checkValidOneIndexed`)**:
   Partial difference sets reported in GAP's 1-indexed `Elements(G)` convention are extracted
   via `selectOneIndexed` and validated via `checkValidOneIndexed`, preserving length and
   duplicate-freeness while excluding the identity element at index `1`.

## Main declarations

- `pcgsExpandedWordAux`, `pcgsExpandedWord`, `length_pcgsExpandedWord`,
  `pcgsExpandedWord_injective_of_length_eq`.
- `listLexLt`, `pcgsShortLexLt`, `pcgsShortLexLt_irrefl`, `pcgsShortLexLt_trans`,
  `pcgsShortLexLt_trichotomy_of_length_eq`, `nodup_of_pairwise_pcgsShortLexLt`,
  `isPcgsShortLexSorted`, `pairwise_pcgsShortLexLt_of_isPcgsShortLexSorted`,
  `nodup_of_isPcgsShortLexSorted`.
- `checkLengthEq`, `selectOneIndexed`, `checkValidOneIndexed`, `length_selectOneIndexed`,
  `nodup_selectOneIndexed`, `not_mem_selectOneIndexed_of_head_eq`,
  `selectOneIndexed_pcgsShortLex_zmod_five`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Section `\label{newPDSsec}` and Table `\label{newSRG}` (1-indexed GAP `Elements(G)` indexing of
    explicit partial difference sets in polycyclic groups): `pcgsExpandedWord`, `pcgsShortLexLt`,
    `selectOneIndexed`, `checkValidOneIndexed`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09550

/-! ### Polycyclic normal-form `shortlex` ordering -/

/-- Expands a polycyclic exponent tail `(c₀, c₁, …)` starting at generator index `idx` into the
normal-form generator word `idx^{c₀} (idx + 1)^{c₁} …`. -/
def pcgsExpandedWordAux (idx : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => List.replicate c idx ++ pcgsExpandedWordAux (idx + 1) cs

@[simp, grind =]
lemma pcgsExpandedWordAux_nil (idx : ℕ) : pcgsExpandedWordAux idx [] = [] := rfl

@[simp, grind =]
lemma pcgsExpandedWordAux_cons (idx c : ℕ) (cs : List ℕ) :
    pcgsExpandedWordAux idx (c :: cs) =
      List.replicate c idx ++ pcgsExpandedWordAux (idx + 1) cs := rfl

/-- Expands a normal-form polycyclic exponent vector `(e₀, …, e_{m-1})` into the GAP generator
word `0^{e₀} 1^{e₁} … (m - 1)^{e_{m-1}}`. -/
def pcgsExpandedWord (e : List ℕ) : List ℕ :=
  pcgsExpandedWordAux 0 e

lemma pcgsExpandedWord_def (e : List ℕ) :
    pcgsExpandedWord e = pcgsExpandedWordAux 0 e := rfl

@[simp, grind =]
lemma pcgsExpandedWord_nil : pcgsExpandedWord [] = [] := rfl

/-- The length of `pcgsExpandedWordAux idx e` equals the sum of exponents `e.sum`. -/
theorem length_pcgsExpandedWordAux (idx : ℕ) (e : List ℕ) :
    (pcgsExpandedWordAux idx e).length = e.sum := by
  induction e generalizing idx with
  | nil => simp
  | cons c cs ih => simp [ih (idx + 1)]

/-- The length of `pcgsExpandedWord e` equals the total exponent sum `e.sum`. -/
@[simp, grind =]
theorem length_pcgsExpandedWord (e : List ℕ) :
    (pcgsExpandedWord e).length = e.sum :=
  length_pcgsExpandedWordAux 0 e

/-- No generator index strictly below `idx` occurs in `pcgsExpandedWordAux idx e`. -/
theorem count_pcgsExpandedWordAux_of_lt {k idx : ℕ} (hk : k < idx) (e : List ℕ) :
    (pcgsExpandedWordAux idx e).count k = 0 := by
  induction e generalizing idx with
  | nil => simp
  | cons c cs ih =>
    have hne : idx ≠ k := Nat.ne_of_gt hk
    simp [pcgsExpandedWordAux_cons, List.count_replicate, hne, ih (Nat.lt_succ_of_lt hk)]

/-- The multiplicity of `idx` in `pcgsExpandedWordAux idx (c :: cs)` is `c`. -/
theorem count_pcgsExpandedWordAux_self (idx c : ℕ) (cs : List ℕ) :
    (pcgsExpandedWordAux idx (c :: cs)).count idx = c := by
  rw [pcgsExpandedWordAux_cons, List.count_append, List.count_replicate_self,
    count_pcgsExpandedWordAux_of_lt (Nat.lt_succ_self idx) cs, Nat.add_zero]

private lemma pcgsExpandedWordAux_injective_of_length_eq (idx : ℕ) {e₁ e₂ : List ℕ}
    (hlen : e₁.length = e₂.length)
    (h : pcgsExpandedWordAux idx e₁ = pcgsExpandedWordAux idx e₂) : e₁ = e₂ := by
  induction e₁ generalizing idx e₂ with
  | nil =>
    cases e₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c₁ cs₁ ih =>
    cases e₂ with
    | nil => simp at hlen
    | cons c₂ cs₂ =>
      have hc : c₁ = c₂ := by
        have hcnt := congrArg (fun w ↦ w.count idx) h
        simpa only [count_pcgsExpandedWordAux_self] using hcnt
      subst hc
      rw [pcgsExpandedWordAux_cons, pcgsExpandedWordAux_cons] at h
      have htail : pcgsExpandedWordAux (idx + 1) cs₁ = pcgsExpandedWordAux (idx + 1) cs₂ :=
        List.append_cancel_left h
      have hlen' : cs₁.length = cs₂.length := Nat.succ.inj hlen
      exact congrArg (c₁ :: ·) (ih (idx + 1) hlen' htail)

/-- Expanding polycyclic exponent vectors into normal-form generator words is injective on vectors
of equal length. -/
theorem pcgsExpandedWord_injective_of_length_eq {e₁ e₂ : List ℕ} (hlen : e₁.length = e₂.length)
    (h : pcgsExpandedWord e₁ = pcgsExpandedWord e₂) : e₁ = e₂ :=
  pcgsExpandedWordAux_injective_of_length_eq 0 hlen h

/-- Computable strict lexicographic comparator on lists of natural numbers. -/
def listLexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else listLexLt as bs

@[simp, grind =]
lemma listLexLt_nil_nil : listLexLt [] [] = false := rfl

@[simp, grind =]
lemma listLexLt_nil_cons (b : ℕ) (bs : List ℕ) : listLexLt [] (b :: bs) = true := rfl

@[simp, grind =]
lemma listLexLt_cons_nil (a : ℕ) (as : List ℕ) : listLexLt (a :: as) [] = false := rfl

lemma listLexLt_cons_cons (a b : ℕ) (as bs : List ℕ) :
    listLexLt (a :: as) (b :: bs) =
      if a < b then true else if b < a then false else listLexLt as bs := rfl

/-- `listLexLt` is irreflexive. -/
@[simp, grind =]
theorem listLexLt_irrefl (xs : List ℕ) : listLexLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [listLexLt_cons_cons, ih]

/-- `listLexLt` is transitive. -/
theorem listLexLt_trans {xs ys zs : List ℕ} (hxy : listLexLt xs ys = true)
    (hyz : listLexLt ys zs = true) : listLexLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => simp at hxy
    | cons _ _ =>
      cases zs with
      | nil => simp at hyz
      | cons _ _ => rfl
  | cons a as ih =>
    cases ys with
    | nil => simp at hxy
    | cons b bs =>
      cases zs with
      | nil => simp at hyz
      | cons c cs =>
        rw [listLexLt_cons_cons] at hxy hyz ⊢
        split_ifs at hxy with hab hba
        · split_ifs at hyz with hbc hcb
          · simp [Nat.lt_trans hab hbc]
          · have hbc_eq : b = c := Nat.le_antisymm (Nat.not_lt.mp hcb) (Nat.not_lt.mp hbc)
            subst hbc_eq
            simp [hab]
        · have hab_eq : a = b := Nat.le_antisymm (Nat.not_lt.mp hba) (Nat.not_lt.mp hab)
          subst hab_eq
          split_ifs at hyz with hbc hcb
          · simp [hbc]
          · have hbc_eq : a = c := Nat.le_antisymm (Nat.not_lt.mp hcb) (Nat.not_lt.mp hbc)
            subst hbc_eq
            simp [ih hxy hyz]

/-- Any two lists of natural numbers satisfy trichotomy under `listLexLt`. -/
theorem listLexLt_trichotomy (xs ys : List ℕ) :
    listLexLt xs ys = true ∨ xs = ys ∨ listLexLt ys xs = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons a as ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b bs =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (by simp [listLexLt_cons_cons, hab])
      · rcases ih bs with hlt | rfl | hgt
        · exact Or.inl (by simp [listLexLt_cons_cons, hlt])
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [listLexLt_cons_cons, hgt]))
      · exact Or.inr (Or.inr (by simp [listLexLt_cons_cons, hba]))

/-- Computable strict `shortlex` comparator on polycyclic normal-form exponent vectors, comparing
total generator-word length `e.sum` first and breaking ties via `listLexLt` on
`pcgsExpandedWord`. -/
def pcgsShortLexLt (e₁ e₂ : List ℕ) : Bool :=
  if e₁.sum < e₂.sum then true
  else if e₂.sum < e₁.sum then false
  else listLexLt (pcgsExpandedWord e₁) (pcgsExpandedWord e₂)

lemma pcgsShortLexLt_def (e₁ e₂ : List ℕ) :
    pcgsShortLexLt e₁ e₂ =
      if e₁.sum < e₂.sum then true
      else if e₂.sum < e₁.sum then false
      else listLexLt (pcgsExpandedWord e₁) (pcgsExpandedWord e₂) := rfl

/-- `pcgsShortLexLt` is irreflexive. -/
@[simp, grind =]
theorem pcgsShortLexLt_irrefl (e : List ℕ) : pcgsShortLexLt e e = false := by
  simp [pcgsShortLexLt]

/-- `pcgsShortLexLt` is transitive. -/
theorem pcgsShortLexLt_trans {e₁ e₂ e₃ : List ℕ} (h₁₂ : pcgsShortLexLt e₁ e₂ = true)
    (h₂₃ : pcgsShortLexLt e₂ e₃ = true) : pcgsShortLexLt e₁ e₃ = true := by
  rw [pcgsShortLexLt_def] at h₁₂ h₂₃ ⊢
  split_ifs at h₁₂ with h12 h21
  · split_ifs at h₂₃ with h23 h32
    · simp [Nat.lt_trans h12 h23]
    · have heq : e₂.sum = e₃.sum := Nat.le_antisymm (Nat.not_lt.mp h32) (Nat.not_lt.mp h23)
      simp [heq ▸ h12]
  · have heq12 : e₁.sum = e₂.sum := Nat.le_antisymm (Nat.not_lt.mp h21) (Nat.not_lt.mp h12)
    split_ifs at h₂₃ with h23 h32
    · simp [heq12.symm ▸ h23]
    · have heq23 : e₂.sum = e₃.sum := Nat.le_antisymm (Nat.not_lt.mp h32) (Nat.not_lt.mp h23)
      have heq13 : e₁.sum = e₃.sum := heq12.trans heq23
      simp [heq13, listLexLt_trans h₁₂ h₂₃]

/-- `pcgsShortLexLt` is asymmetric. -/
theorem pcgsShortLexLt_asymm {e₁ e₂ : List ℕ} (h : pcgsShortLexLt e₁ e₂ = true) :
    pcgsShortLexLt e₂ e₁ = false := by
  cases h21 : pcgsShortLexLt e₂ e₁
  · rfl
  · have := pcgsShortLexLt_trans h h21
    rw [pcgsShortLexLt_irrefl] at this
    cases this

/-- Polycyclic exponent vectors of equal length satisfy trichotomy under `pcgsShortLexLt`. -/
theorem pcgsShortLexLt_trichotomy_of_length_eq {e₁ e₂ : List ℕ}
    (hlen : e₁.length = e₂.length) :
    pcgsShortLexLt e₁ e₂ = true ∨ e₁ = e₂ ∨ pcgsShortLexLt e₂ e₁ = true := by
  rcases lt_trichotomy e₁.sum e₂.sum with hlt | heq | hgt
  · exact Or.inl (by simp [pcgsShortLexLt_def, hlt])
  · rcases listLexLt_trichotomy (pcgsExpandedWord e₁) (pcgsExpandedWord e₂) with hwlt | hweq | hwgt
    · exact Or.inl (by simp [pcgsShortLexLt_def, heq, hwlt])
    · exact Or.inr (Or.inl (pcgsExpandedWord_injective_of_length_eq hlen hweq))
    · exact Or.inr (Or.inr (by simp [pcgsShortLexLt_def, heq, hwgt]))
  · exact Or.inr (Or.inr (by simp [pcgsShortLexLt_def, hgt]))

/-- Strictly `shortlex`-ordered polycyclic exponent vectors are distinct. -/
theorem ne_of_pcgsShortLexLt {e₁ e₂ : List ℕ} (h : pcgsShortLexLt e₁ e₂ = true) : e₁ ≠ e₂ := by
  rintro rfl
  rw [pcgsShortLexLt_irrefl] at h
  cases h

/-- Any list of exponent vectors pairwise ordered by `pcgsShortLexLt` has no duplicates. -/
theorem nodup_of_pairwise_pcgsShortLexLt {L : List (List ℕ)}
    (h : L.Pairwise (fun a b ↦ pcgsShortLexLt a b = true)) : L.Nodup :=
  h.imp ne_of_pcgsShortLexLt

/-- Linear-time computable check that a list of polycyclic exponent vectors is strictly sorted
under `pcgsShortLexLt`. -/
def isPcgsShortLexSorted : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => pcgsShortLexLt a b && isPcgsShortLexSorted (b :: rest)

@[simp, grind =]
lemma isPcgsShortLexSorted_nil : isPcgsShortLexSorted [] = true := rfl

@[simp, grind =]
lemma isPcgsShortLexSorted_singleton (a : List ℕ) : isPcgsShortLexSorted [a] = true := rfl

lemma isPcgsShortLexSorted_cons_cons (a b : List ℕ) (rest : List (List ℕ)) :
    isPcgsShortLexSorted (a :: b :: rest) =
      (pcgsShortLexLt a b && isPcgsShortLexSorted (b :: rest)) := rfl

/-- Adjacent `isPcgsShortLexSorted` implies full `List.Pairwise` ordering by transitivity of
`pcgsShortLexLt`. -/
theorem pairwise_pcgsShortLexLt_of_isPcgsShortLexSorted {L : List (List ℕ)}
    (h : isPcgsShortLexSorted L = true) :
    L.Pairwise (fun a b ↦ pcgsShortLexLt a b = true) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.Pairwise.cons (fun _ hx ↦ nomatch hx) List.Pairwise.nil
    | cons b tail =>
      rw [isPcgsShortLexSorted_cons_cons, Bool.and_eq_true] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun c hc ↦ ?_, List.Pairwise.cons hpw.1 hpw.2⟩
      rcases List.mem_cons.mp hc with rfl | hctail
      · exact h.1
      · exact pcgsShortLexLt_trans h.1 (hpw.1 c hctail)

/-- Every list passing `isPcgsShortLexSorted` is duplicate-free. -/
theorem nodup_of_isPcgsShortLexSorted {L : List (List ℕ)}
    (h : isPcgsShortLexSorted L = true) : L.Nodup :=
  nodup_of_pairwise_pcgsShortLexLt (pairwise_pcgsShortLexLt_of_isPcgsShortLexSorted h)

/-! ### Tail-safe length verification and 1-indexed GAP table lookup -/

/-- Stack-safe strict length comparison `L.length == n` avoiding unary accumulator buildup in
kernel `decide`. -/
def checkLengthEq {α : Type*} : List α → ℕ → Bool
  | [], n => n == 0
  | _ :: xs, n => !(n == 0) && checkLengthEq xs (n - 1)

@[simp, grind =]
lemma checkLengthEq_nil {α : Type*} (n : ℕ) :
    checkLengthEq ([] : List α) n = (n == 0) := rfl

lemma checkLengthEq_cons {α : Type*} (x : α) (xs : List α) (n : ℕ) :
    checkLengthEq (x :: xs) n = (!(n == 0) && checkLengthEq xs (n - 1)) := rfl

/-- `checkLengthEq L n = true` holds if and only if `L.length = n`. -/
@[simp, grind =]
theorem checkLengthEq_eq_true_iff {α : Type*} {L : List α} {n : ℕ} :
    checkLengthEq L n = true ↔ L.length = n := by
  induction L generalizing n with
  | nil => rw [checkLengthEq_nil, beq_iff_eq, List.length_nil, eq_comm]
  | cons x xs ih =>
    cases n with
    | zero => simp [checkLengthEq]
    | succ m => simp [checkLengthEq, ih]

/-- Extracts elements from `table` at 1-indexed GAP positions `indices1`, ignoring out-of-range
indices and `0`. -/
def selectOneIndexed {α : Type*} (table : List α) (indices1 : List ℕ) : List α :=
  indices1.filterMap fun i ↦ if i = 0 then none else table[i - 1]?

lemma selectOneIndexed_def {α : Type*} (table : List α) (indices1 : List ℕ) :
    selectOneIndexed table indices1 =
      indices1.filterMap fun i ↦ if i = 0 then none else table[i - 1]? := rfl

@[simp, grind =]
lemma selectOneIndexed_nil {α : Type*} (table : List α) :
    selectOneIndexed table [] = [] := rfl

lemma selectOneIndexed_cons {α : Type*} (table : List α) (i : ℕ) (is : List ℕ) :
    selectOneIndexed table (i :: is) =
      match if i = 0 then none else table[i - 1]? with
      | none => selectOneIndexed table is
      | some x => x :: selectOneIndexed table is := rfl

/-- Computable check that all 1-indexed positions in `indices1` satisfy `1 ≤ i ∧ i ≤ n`. -/
def checkValidOneIndexed (n : ℕ) (indices1 : List ℕ) : Bool :=
  indices1.all fun i ↦ decide (1 ≤ i ∧ i ≤ n)

lemma checkValidOneIndexed_def (n : ℕ) (indices1 : List ℕ) :
    checkValidOneIndexed n indices1 = indices1.all fun i ↦ decide (1 ≤ i ∧ i ≤ n) := rfl

@[simp, grind =]
theorem checkValidOneIndexed_eq_true_iff {n : ℕ} {indices1 : List ℕ} :
    checkValidOneIndexed n indices1 = true ↔ ∀ i ∈ indices1, 1 ≤ i ∧ i ≤ n := by
  simp [checkValidOneIndexed]

/-- When all indices in `indices1` lie in `1 … table.length`, `selectOneIndexed` preserves list
length. -/
theorem length_selectOneIndexed {α : Type*} {table : List α} {indices1 : List ℕ}
    (hvalid : ∀ i ∈ indices1, 1 ≤ i ∧ i ≤ table.length) :
    (selectOneIndexed table indices1).length = indices1.length := by
  induction indices1 with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi1, hile⟩ := hvalid i List.mem_cons_self
    have hi0 : i ≠ 0 := by omega
    have hilt : i - 1 < table.length := by omega
    have hrest : ∀ j ∈ is, 1 ≤ j ∧ j ≤ table.length :=
      fun j hj ↦ hvalid j (List.mem_cons_of_mem i hj)
    simp [selectOneIndexed_cons, hi0, List.getElem?_eq_getElem hilt, ih hrest]

/-- `Bool`-checker specialization of `length_selectOneIndexed`. -/
theorem length_selectOneIndexed_of_checkValidOneIndexed {α : Type*} {table : List α}
    {indices1 : List ℕ} (hvalid : checkValidOneIndexed table.length indices1 = true) :
    (selectOneIndexed table indices1).length = indices1.length :=
  length_selectOneIndexed (checkValidOneIndexed_eq_true_iff.mp hvalid)

/-- Membership in `selectOneIndexed table indices1` for valid 1-indexed positions. -/
theorem mem_selectOneIndexed_iff {α : Type*} {table : List α} {indices1 : List ℕ}
    (hvalid : ∀ i ∈ indices1, 1 ≤ i ∧ i ≤ table.length) {x : α} :
    x ∈ selectOneIndexed table indices1 ↔
      ∃ i ∈ indices1, ∃ hi : i - 1 < table.length, table[i - 1] = x := by
  rw [selectOneIndexed_def, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi_mem, hi_eq⟩
    obtain ⟨hi1, hile⟩ := hvalid i hi_mem
    have hi0 : i ≠ 0 := by omega
    have hilt : i - 1 < table.length := by omega
    simp only [hi0, ↓reduceIte, List.getElem?_eq_getElem hilt, Option.some.injEq] at hi_eq
    exact ⟨i, hi_mem, hilt, hi_eq⟩
  · rintro ⟨i, hi_mem, hilt, rfl⟩
    obtain ⟨hi1, _⟩ := hvalid i hi_mem
    have hi0 : i ≠ 0 := by omega
    exact ⟨i, hi_mem, by simp [hi0, List.getElem?_eq_getElem hilt]⟩

/-- When `table` and `indices1` are duplicate-free and all indices lie in `1 … table.length`,
`selectOneIndexed table indices1` is duplicate-free. -/
theorem nodup_selectOneIndexed {α : Type*} {table : List α} {indices1 : List ℕ}
    (htable : table.Nodup) (hidx : indices1.Nodup)
    (hvalid : ∀ i ∈ indices1, 1 ≤ i ∧ i ≤ table.length) :
    (selectOneIndexed table indices1).Nodup := by
  induction indices1 with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at hidx
    obtain ⟨hi1, hile⟩ := hvalid i List.mem_cons_self
    have hi0 : i ≠ 0 := by omega
    have hilt : i - 1 < table.length := by omega
    have hrest : ∀ j ∈ is, 1 ≤ j ∧ j ≤ table.length :=
      fun j hj ↦ hvalid j (List.mem_cons_of_mem i hj)
    simp only [selectOneIndexed_cons, hi0, ↓reduceIte, List.getElem?_eq_getElem hilt]
    rw [List.nodup_cons]
    refine ⟨?_, ih hidx.2 hrest⟩
    rw [mem_selectOneIndexed_iff hrest]
    rintro ⟨j, hj_mem, hjlt, hjeq⟩
    have hidx_eq : j - 1 = i - 1 := (htable.getElem_inj_iff (i := j - 1) (j := i - 1)).mp hjeq
    obtain ⟨hj1, _⟩ := hrest j hj_mem
    have hji : j = i := by omega
    exact hidx.1 (hji ▸ hj_mem)

/-- `Bool`-checker specialization of `nodup_selectOneIndexed`. -/
theorem nodup_selectOneIndexed_of_checkValidOneIndexed {α : Type*} {table : List α}
    {indices1 : List ℕ} (htable : table.Nodup) (hidx : indices1.Nodup)
    (hvalid : checkValidOneIndexed table.length indices1 = true) :
    (selectOneIndexed table indices1).Nodup :=
  nodup_selectOneIndexed htable hidx (checkValidOneIndexed_eq_true_iff.mp hvalid)

/-- If `table` is duplicate-free with head `oneC` at GAP 1-indexed position `1` (`table[0]? = some
oneC`) and `1 ∉ indices1`, then `oneC ∉ selectOneIndexed table indices1`. -/
theorem not_mem_selectOneIndexed_of_head_eq {α : Type*} {table : List α} {indices1 : List ℕ}
    {oneC : α} (htable : table.Nodup) (hvalid : ∀ i ∈ indices1, 1 ≤ i ∧ i ≤ table.length)
    (hone : table[0]? = some oneC) (h1 : 1 ∉ indices1) :
    oneC ∉ selectOneIndexed table indices1 := by
  rw [mem_selectOneIndexed_iff hvalid]
  rintro ⟨i, hi_mem, hilt, hieq⟩
  obtain ⟨h0lt, h0eq⟩ := List.getElem?_eq_some_iff.mp hone
  have h0_eq : i - 1 = 0 :=
    (htable.getElem_inj_iff (i := i - 1) (j := 0)).mp (hieq.trans h0eq.symm)
  obtain ⟨hi1, _⟩ := hvalid i hi_mem
  have hi_one : i = 1 := by omega
  exact h1 (hi_one ▸ hi_mem)

/-- `Bool`-checker specialization of `not_mem_selectOneIndexed_of_head_eq`. -/
theorem not_mem_selectOneIndexed_of_checkValidOneIndexed {α : Type*} {table : List α}
    {indices1 : List ℕ} {oneC : α} (htable : table.Nodup)
    (hvalid : checkValidOneIndexed table.length indices1 = true)
    (hone : table[0]? = some oneC) (h1 : 1 ∉ indices1) :
    oneC ∉ selectOneIndexed table indices1 :=
  not_mem_selectOneIndexed_of_head_eq htable (checkValidOneIndexed_eq_true_iff.mp hvalid)
    hone h1

/-- Concrete sanity witness for GAP `shortlex` sortedness and 1-indexed lookup on single-generator
polycyclic exponent vectors. -/
theorem selectOneIndexed_pcgsShortLex_zmod_five :
    isPcgsShortLexSorted [[0], [1], [2], [3], [4]] = true ∧
      selectOneIndexed [[0], [1], [2], [3], [4]] [2, 5] = [[1], [4]] := by
  decide

end Papers.arxiv_2406_09550
