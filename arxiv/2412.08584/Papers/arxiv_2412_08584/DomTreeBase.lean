module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Kaymakov, D. S. Malyshev, "Efficient
   search of a minimum tree on points in a space with the $l_1$-norm", arXiv:2412.08584,
   https://arxiv.org/abs/2412.08584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08584.Defs
public import Papers.arxiv_2412_08584.MergeSortTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base 2D Deletions-Only Dominance Tree and Lexicographic Keys (`arXiv:2412.08584`)

This module provides the optional real-maximum helpers (`maxOpt`, `geOpt`, `IsMaxOpt`),
lexicographic tie-breaking keys (`lexLEPair`, `lexLTPair`, `lexLePairBool`), and the base
2-dimensional deletions-only dominance reporting tree `DomTree1 n` inside
`Cslib.Algorithms.Lean.TimeM ℕ`.

`DomTree1 n` is a balanced static-skeleton binary tree ordered by `(x0 p, p.1)` whose nodes track
the maximum `x1`-coordinate over currently active leaves, supporting:
* `DomTree1.build`: $O(m \log m)$ build with height `≤ Nat.clog 2 m`.
* `DomTree1.query`: duplicate-free reporting of all active points dominating `(q0, q1)` in time
  `≤ 3 * (height + 1) + 3 * K * (height + 1)`.
* `DomTree1.delete`: single-point deletion in time `≤ height + 1`.

## Main definitions

* `maxOpt`, `geOpt`, `IsMaxOpt`: optional real maximum over finite sets.
* `lexLEPair`, `lexLTPair`, `lexLePairBool`: lexicographic key comparison on `ℝ × ℕ`.
* `DomTree1`, `DomTree1.Valid`, `DomTree1.build`, `DomTree1.query`, `DomTree1.delete`.

## Main results

* `DomTree1.build_valid`, `DomTree1.build_height`, `DomTree1.build_time_le`.
* `DomTree1.query_spec`, `DomTree1.query_time_le`.
* `DomTree1.delete_valid`, `DomTree1.delete_height`, `DomTree1.delete_time_le`.
-/

public section

namespace Papers.arxiv_2412_08584

open Cslib.Algorithms.Lean (TimeM)

/-! ### Optional real maximum and lexicographic keys -/

/-- Maximum of two `Option ℝ` values, where `none` represents $-\infty$ (empty active set). -/
noncomputable def maxOpt : Option ℝ → Option ℝ → Option ℝ
  | none, b => b
  | a, none => a
  | some x, some y => some (max x y)

/-- Boolean test checking whether an `Option ℝ` maximum is at least `q`. -/
noncomputable def geOpt (q : ℝ) : Option ℝ → Bool
  | none => false
  | some m => realLeBool q m

/-- `IsMaxOpt S f o` states that `o` is `none` iff `S = ∅`, and `some m` iff `m` is the maximum
value of `f` on `S`. -/
def IsMaxOpt {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) : Option ℝ → Prop
  | none => S = ∅
  | some m => (∃ p ∈ S, f p = m) ∧ ∀ p ∈ S, f p ≤ m

private theorem isMaxOpt_empty {n : ℕ} (f : Fin n → ℝ) : IsMaxOpt (∅ : Finset (Fin n)) f none :=
  rfl

private theorem isMaxOpt_singleton {n : ℕ} (f : Fin n → ℝ) (p : Fin n) :
    IsMaxOpt ({p} : Finset (Fin n)) f (some (f p)) :=
  ⟨⟨p, Finset.mem_singleton_self p, rfl⟩, fun q hq => by
    rw [Finset.mem_singleton.mp hq]⟩

private theorem isMaxOpt_union {n : ℕ} {S₁ S₂ : Finset (Fin n)} {f : Fin n → ℝ}
    {o₁ o₂ : Option ℝ} (h₁ : IsMaxOpt S₁ f o₁) (h₂ : IsMaxOpt S₂ f o₂) :
    IsMaxOpt (S₁ ∪ S₂) f (maxOpt o₁ o₂) := by
  cases o₁ with
  | none =>
    simp only [IsMaxOpt] at h₁
    subst h₁
    simpa [maxOpt] using h₂
  | some m₁ =>
    cases o₂ with
    | none =>
      simp only [IsMaxOpt] at h₂
      subst h₂
      simpa [maxOpt] using h₁
    | some m₂ =>
      simp only [maxOpt, IsMaxOpt] at h₁ h₂ ⊢
      refine ⟨?_, fun p hp => ?_⟩
      · rcases le_total m₁ m₂ with hle | hle
        · rw [max_eq_right hle]
          obtain ⟨p, hp, hfp⟩ := h₂.1
          exact ⟨p, Finset.mem_union_right S₁ hp, hfp⟩
        · rw [max_eq_left hle]
          obtain ⟨p, hp, hfp⟩ := h₁.1
          exact ⟨p, Finset.mem_union_left S₂ hp, hfp⟩
      · rcases Finset.mem_union.mp hp with hp₁ | hp₂
        · exact (h₁.2 p hp₁).trans (le_max_left _ _)
        · exact (h₂.2 p hp₂).trans (le_max_right _ _)

private theorem geOpt_eq_true_iff {n : ℕ} {S : Finset (Fin n)} {f : Fin n → ℝ}
    {o : Option ℝ} (h : IsMaxOpt S f o) (q : ℝ) :
    geOpt q o = true ↔ ∃ p ∈ S, q ≤ f p := by
  cases o with
  | none =>
    simp only [IsMaxOpt] at h
    subst h
    simp [geOpt]
  | some m =>
    simp only [geOpt, realLeBool_eq_true]
    constructor
    · intro hqm
      obtain ⟨p, hp, hfp⟩ := h.1
      exact ⟨p, hp, hfp ▸ hqm⟩
    · rintro ⟨p, hp, hqp⟩
      exact hqp.trans (h.2 p hp)

private theorem geOpt_eq_false_iff {n : ℕ} {S : Finset (Fin n)} {f : Fin n → ℝ}
    {o : Option ℝ} (h : IsMaxOpt S f o) (q : ℝ) :
    geOpt q o = false ↔ ∀ p ∈ S, f p < q := by
  rw [Bool.eq_false_iff, ne_eq, geOpt_eq_true_iff h]
  push Not
  rfl

/-- Lexicographic `≤` on `ℝ × ℕ`. -/
def lexLEPair (a b : ℝ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Strict lexicographic `<` on `ℝ × ℕ`. -/
def lexLTPair (a b : ℝ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Boolean decision for `lexLEPair`. -/
noncomputable def lexLePairBool (a b : ℝ × ℕ) : Bool :=
  if realLeBool a.1 b.1 then
    if realLeBool b.1 a.1 then decide (a.2 ≤ b.2) else true
  else
    false

/-- Characterization of `lexLePairBool a b = true`. -/
theorem lexLePairBool_eq_true (a b : ℝ × ℕ) :
    lexLePairBool a b = true ↔ lexLEPair a b := by
  unfold lexLePairBool lexLEPair
  by_cases h1 : a.1 ≤ b.1
  · have hb1 : realLeBool a.1 b.1 = true := (realLeBool_eq_true _ _).mpr h1
    rw [hb1]
    simp only [↓reduceIte]
    by_cases h2 : b.1 ≤ a.1
    · have hb2 : realLeBool b.1 a.1 = true := (realLeBool_eq_true _ _).mpr h2
      rw [hb2]
      have heq : a.1 = b.1 := le_antisymm h1 h2
      simp only [↓reduceIte, decide_eq_true_eq, heq, lt_irrefl, false_or, true_and]
    · have hb2 : realLeBool b.1 a.1 = false := (realLeBool_eq_false _ _).mpr (lt_of_not_ge h2)
      rw [hb2]
      have hlt : a.1 < b.1 := lt_of_not_ge h2
      simp [hlt]
  · have hb1 : realLeBool a.1 b.1 = false := (realLeBool_eq_false _ _).mpr (lt_of_not_ge h1)
    rw [hb1]
    have hgt : b.1 < a.1 := lt_of_not_ge h1
    simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_or, not_lt, not_and]
    exact ⟨hgt.le, fun heq => absurd heq (ne_of_gt hgt)⟩

/-- Characterization of `lexLePairBool a b = false`. -/
theorem lexLePairBool_eq_false (a b : ℝ × ℕ) :
    lexLePairBool a b = false ↔ lexLTPair b a := by
  rw [Bool.eq_false_iff, ne_eq, lexLePairBool_eq_true]
  unfold lexLEPair lexLTPair
  constructor
  · intro h
    push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, h.2 heq.symm⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · rintro (h | ⟨heq', _⟩) <;> linarith
    · rintro (h | ⟨_, hle⟩)
      · linarith
      · omega

/-- Reflexivity of `lexLEPair`. -/
theorem lexLEPair_refl (a : ℝ × ℕ) : lexLEPair a a :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Transitivity of `lexLEPair`. -/
theorem lexLEPair_trans {a b c : ℝ × ℕ}
    (hab : lexLEPair a b) (hbc : lexLEPair b c) : lexLEPair a c := by
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

/-- Totality of `lexLEPair`. -/
theorem lexLEPair_total (a b : ℝ × ℕ) : lexLEPair a b ∨ lexLEPair b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a.2 b.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

/-- Strict lexicographic order from `lexLEPair` and distinct second coordinates. -/
theorem lexLTPair_of_le_of_ne_snd {a b : ℝ × ℕ} (hle : lexLEPair a b) (hne : a.2 ≠ b.2) :
    lexLTPair a b := by
  rcases hle with h | ⟨heq, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨heq, lt_of_le_of_ne h2 hne⟩

/-- First-coordinate monotonicity of `lexLEPair`. -/
theorem lexLEPair_fst_le {a b : ℝ × ℕ} (h : lexLEPair a b) : a.1 ≤ b.1 := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- First-coordinate monotonicity of `lexLTPair`. -/
theorem lexLTPair_fst_le {a b : ℝ × ℕ} (h : lexLTPair a b) : a.1 ≤ b.1 := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Strict lexicographic order implies non-strict lexicographic order. -/
theorem lexLEPair_of_lexLTPair {a b : ℝ × ℕ} (h : lexLTPair a b) : lexLEPair a b := by
  rcases h with hlt | ⟨heq, h2⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, h2.le⟩

/-- Asymmetry between `lexLTPair` and `lexLEPair`. -/
theorem lexLTPair_not_le {a b : ℝ × ℕ} (h : lexLTPair a b) : ¬ lexLEPair b a := by
  rcases h with hlt | ⟨heq, h2⟩
  · rintro (h' | ⟨heq', _⟩) <;> linarith
  · rintro (h' | ⟨_, h2'⟩)
    · linarith
    · omega

/-- Transitivity of the induced Boolean comparator on `Fin n`. -/
theorem lexKey_comp_trans {n : ℕ} (x0 : Fin n → ℝ) :
    ∀ a b c : Fin n,
      lexLePairBool (x0 a, a.1) (x0 b, b.1) = true →
      lexLePairBool (x0 b, b.1) (x0 c, c.1) = true →
      lexLePairBool (x0 a, a.1) (x0 c, c.1) = true := by
  intro a b c hab hbc
  rw [lexLePairBool_eq_true] at hab hbc ⊢
  exact lexLEPair_trans hab hbc

/-- Totality of the induced Boolean comparator on `Fin n`. -/
theorem lexKey_comp_total {n : ℕ} (x0 : Fin n → ℝ) :
    ∀ a b : Fin n,
      lexLePairBool (x0 a, a.1) (x0 b, b.1) = true ∨
      lexLePairBool (x0 b, b.1) (x0 a, a.1) = true := by
  intro a b
  rw [lexLePairBool_eq_true, lexLePairBool_eq_true]
  exact lexLEPair_total _ _

/-- Elementary identity `h ^ (r + 1) + (h + 1) ^ r ≤ (h + 1) ^ (r + 1)` for range-tree build
recurrences. -/
theorem pow_add_succ_pow_le (h r : ℕ) :
    h ^ (r + 1) + (h + 1) ^ r ≤ (h + 1) ^ (r + 1) := by
  have h1 : h ^ (r + 1) = h * h ^ r := by ring
  have h2 : h ^ r ≤ (h + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ h) r
  have h3 : h * h ^ r ≤ h * (h + 1) ^ r := Nat.mul_le_mul_left h h2
  have h4 : (h + 1) ^ (r + 1) = h * (h + 1) ^ r + (h + 1) ^ r := by ring
  omega

/-- Helper: permuted lists have identical `toFinset`. -/
theorem list_perm_toFinset_eq {α : Type*} [DecidableEq α] {xs ys : List α} (h : xs.Perm ys) :
    xs.toFinset = ys.toFinset := by
  ext z
  simp only [List.mem_toFinset]
  exact h.mem_iff

/-! ### Base 2D Dominance Tree (`DomTree1`) -/

/-- Balanced static-skeleton 2D dominance tree over indices `Fin n`, ordered by `(x0 p, p.1)` and
augmented with `maxVal : Option ℝ` (maximum of `x1` over active leaves in the subtree). -/
inductive DomTree1 (n : ℕ) : Type
  /-- Empty tree. -/
  | empty
  /-- Single point leaf with coordinates `(x0, x1)` and activity flag. -/
  | leaf (elem : Fin n) (x0 x1 : ℝ) (active : Bool)
  /-- Internal node storing `minX0`, rightmost key `maxKey`, left-child split key `splitKey`,
  and active `x1`-maximum `maxVal`. -/
  | node (minX0 : ℝ) (maxKey splitKey : ℝ × ℕ) (maxVal : Option ℝ)
      (left right : DomTree1 n)

namespace DomTree1

/-- Height of a `DomTree1`. -/
def height {n : ℕ} : DomTree1 n → ℕ
  | empty => 0
  | leaf _ _ _ _ => 0
  | node _ _ _ _ l r => max l.height r.height + 1

/-- Minimum `x0`-coordinate stored at the root of a `DomTree1` (`0` for `empty`). -/
def minX0 {n : ℕ} : DomTree1 n → ℝ
  | empty => 0
  | leaf _ a _ _ => a
  | node mn _ _ _ _ _ => mn

/-- Maximum lexicographic key `(x0, idx)` stored at the root of a `DomTree1`. -/
def maxKey {n : ℕ} : DomTree1 n → ℝ × ℕ
  | empty => (0, 0)
  | leaf p a _ _ => (a, p.1)
  | node _ mx _ _ _ _ => mx

/-- Maximum active `x1`-coordinate stored at the root of a `DomTree1`. -/
def maxVal {n : ℕ} : DomTree1 n → Option ℝ
  | empty => none
  | leaf _ _ b act => if act then some b else none
  | node _ _ _ my _ _ => my

/-- Structural validity invariant of a `DomTree1` with skeleton element set `S` and active set
`A`. -/
def Valid {n : ℕ} (x0 x1 : Fin n → ℝ) : Finset (Fin n) → Finset (Fin n) → DomTree1 n → Prop
  | S, _, empty => S = ∅
  | S, A, leaf p a b act =>
      S = {p} ∧ a = x0 p ∧ b = x1 p ∧ (act = true ↔ p ∈ A)
  | S, A, node mn mx sk my l r =>
      ∃ SL SR : Finset (Fin n),
        S = SL ∪ SR ∧ SL.Nonempty ∧ SR.Nonempty ∧ Disjoint SL SR ∧
        l.Valid x0 x1 SL A ∧ r.Valid x0 x1 SR A ∧
        mn = l.minX0 ∧ mx = r.maxKey ∧ sk = l.maxKey ∧
        (∀ p ∈ SL, ∀ q ∈ SR, lexLTPair (x0 p, p.1) (x0 q, q.1)) ∧
        my = maxOpt l.maxVal r.maxVal

private theorem valid_minX0 {n : ℕ} {x0 x1 : Fin n → ℝ} {S A : Finset (Fin n)} {t : DomTree1 n}
    (hv : t.Valid x0 x1 S A) (hne : S.Nonempty) :
    (∃ p ∈ S, x0 p = t.minX0) ∧ ∀ p ∈ S, t.minX0 ≤ x0 p := by
  induction t generalizing S with
  | empty =>
    simp only [Valid] at hv
    exact absurd hv hne.ne_empty
  | leaf p a b act =>
    obtain ⟨rfl, rfl, -, -⟩ := hv
    exact ⟨⟨p, Finset.mem_singleton_self p, rfl⟩, fun q hq => by
      rw [Finset.mem_singleton.mp hq]; exact le_rfl⟩
  | node mn mx sk my l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, -, hvL, hvR, rfl, -, -, hord, -⟩ := hv
    obtain ⟨⟨pL, hpL, hminL⟩, hleL⟩ := ihL hvL hSL
    refine ⟨⟨pL, Finset.mem_union_left SR hpL, hminL⟩, fun q hq => ?_⟩
    rcases Finset.mem_union.mp hq with hqL | hqR
    · exact hleL q hqL
    · exact hminL ▸ lexLTPair_fst_le (hord pL hpL q hqR)

private theorem valid_maxKey {n : ℕ} {x0 x1 : Fin n → ℝ} {S A : Finset (Fin n)} {t : DomTree1 n}
    (hv : t.Valid x0 x1 S A) (hne : S.Nonempty) :
    (∃ p ∈ S, (x0 p, p.1) = t.maxKey) ∧ ∀ p ∈ S, lexLEPair (x0 p, p.1) t.maxKey := by
  induction t generalizing S with
  | empty =>
    simp only [Valid] at hv
    exact absurd hv hne.ne_empty
  | leaf p a b act =>
    obtain ⟨rfl, rfl, -, -⟩ := hv
    exact ⟨⟨p, Finset.mem_singleton_self p, rfl⟩, fun q hq => by
      rw [Finset.mem_singleton.mp hq]; exact lexLEPair_refl _⟩
  | node mn mx sk my l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, -, hvL, hvR, -, rfl, -, hord, -⟩ := hv
    obtain ⟨⟨pR, hpR, hmaxR⟩, hleR⟩ := ihR hvR hSR
    refine ⟨⟨pR, Finset.mem_union_right SL hpR, hmaxR⟩, fun q hq => ?_⟩
    rcases Finset.mem_union.mp hq with hqL | hqR
    · have hlt := hord q hqL pR hpR
      rw [hmaxR] at hlt
      rcases hlt with h | ⟨e, l⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, l.le⟩
    · exact hleR q hqR

private theorem valid_isMaxOpt {n : ℕ} {x0 x1 : Fin n → ℝ} {S A : Finset (Fin n)}
    {t : DomTree1 n} (hv : t.Valid x0 x1 S A) :
    IsMaxOpt (S ∩ A) x1 t.maxVal := by
  induction t generalizing S with
  | empty =>
    simp only [Valid] at hv
    subst hv
    simp [maxVal, isMaxOpt_empty]
  | leaf p a b act =>
    obtain ⟨rfl, -, rfl, hact⟩ := hv
    cases act with
    | false =>
      have hp : p ∉ A := by
        intro h
        exact absurd (hact.mpr h) (by decide)
      have hempty : ({p} : Finset (Fin n)) ∩ A = ∅ := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact hp
      rw [hempty]
      exact isMaxOpt_empty x1
    | true =>
      have hp : p ∈ A := hact.mp rfl
      have hsing : ({p} : Finset (Fin n)) ∩ A = {p} := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
      rw [hsing]
      exact isMaxOpt_singleton x1 p
  | node mn mx sk my l r ihL ihR =>
    obtain ⟨SL, SR, rfl, -, -, -, hvL, hvR, -, -, -, -, rfl⟩ := hv
    rw [Finset.union_inter_distrib_right]
    exact isMaxOpt_union (ihL hvL) (ihR hvR)

/-- Build a balanced `DomTree1` from a list sorted strictly in `(x0 p, p.1)`. -/
noncomputable def buildSorted {n : ℕ} (x0 x1 : Fin n → ℝ) (xs : List (Fin n)) :
    TimeM ℕ (DomTree1 n) :=
  match xs with
  | [] => ⟨.empty, 1⟩
  | [p] => ⟨.leaf p (x0 p) (x1 p) true, 1⟩
  | a :: b :: rest =>
      let ys := a :: b :: rest
      let half := ys.length / 2
      do
        TimeM.tick (ys.length + 1)
        let tL ← buildSorted x0 x1 (ys.take half)
        let tR ← buildSorted x0 x1 (ys.drop half)
        pure (.node tL.minX0 tR.maxKey tL.maxKey (maxOpt tL.maxVal tR.maxVal) tL tR)
termination_by xs.length
decreasing_by
  · simp
    omega
  · simp
    omega

/-- Build a `DomTree1` from an arbitrary list of points by sorting on `(x0 p, p.1)` first. -/
noncomputable def build {n : ℕ} (x0 x1 : Fin n → ℝ) (xs : List (Fin n)) :
    TimeM ℕ (DomTree1 n) := do
  let sorted ← mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs
  buildSorted x0 x1 sorted

private theorem buildSorted_valid {n : ℕ} (x0 x1 : Fin n → ℝ) (xs : List (Fin n))
    (hord : xs.Pairwise (fun a b => lexLTPair (x0 a, a.1) (x0 b, b.1))) :
    (buildSorted x0 x1 xs).ret.Valid x0 x1 xs.toFinset xs.toFinset := by
  have hgen : ∀ (ys : List (Fin n)) (A : Finset (Fin n)),
      ys.Pairwise (fun a b => lexLTPair (x0 a, a.1) (x0 b, b.1)) →
      ys.toFinset ⊆ A →
      (buildSorted x0 x1 ys).ret.Valid x0 x1 ys.toFinset A := by
    intro ys
    fun_induction buildSorted x0 x1 ys with
    | case1 =>
      intro A _ _
      simp [Valid]
    | case2 p =>
      intro A _ hsub
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hsub ⊢
      exact ⟨rfl, rfl, rfl, by simp [hsub (Finset.mem_singleton_self p)]⟩
    | case3 a b rest ys half ihL ihR =>
      intro A hpw hsub
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      change ys.Pairwise (fun a b => lexLTPair (x0 a, a.1) (x0 b, b.1)) at hpw
      change ys.toFinset ⊆ A at hsub
      change (node _ _ _ _ _ _).Valid x0 x1 ys.toFinset A
      have hsplit : ys = ys.take half ++ ys.drop half := (List.take_append_drop half ys).symm
      rw [hsplit, List.pairwise_append] at hpw
      have hsubL : (ys.take half).toFinset ⊆ A := fun p hp =>
        hsub (List.mem_toFinset.mpr (hsplit ▸ List.mem_append_left _ (List.mem_toFinset.mp hp)))
      have hsubR : (ys.drop half).toFinset ⊆ A := fun p hp =>
        hsub (List.mem_toFinset.mpr (hsplit ▸ List.mem_append_right _ (List.mem_toFinset.mp hp)))
      have hlenL : 0 < (ys.take half).length := by simp [ys, half]
      have hlenR : 0 < (ys.drop half).length := by simp [ys, half]; omega
      have hneL : (ys.take half).toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlenL
        exact ⟨x, List.mem_toFinset.mpr hx⟩
      have hneR : (ys.drop half).toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlenR
        exact ⟨x, List.mem_toFinset.mpr hx⟩
      have hdisj : Disjoint (ys.take half).toFinset (ys.drop half).toFinset := by
        rw [Finset.disjoint_left]
        intro p hpL hpR
        exact lexLTPair_not_le
          (hpw.2.2 p (List.mem_toFinset.mp hpL) p (List.mem_toFinset.mp hpR)) (lexLEPair_refl _)
      have hunion : ys.toFinset = (ys.take half).toFinset ∪ (ys.drop half).toFinset := by
        conv_lhs => rw [hsplit]
        exact List.toFinset_append
      exact ⟨(ys.take half).toFinset, (ys.drop half).toFinset, hunion, hneL, hneR, hdisj,
        ihL A hpw.1 hsubL, ihR A hpw.2.1 hsubR, rfl, rfl, rfl, fun p hp q hq =>
          hpw.2.2 p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq), rfl⟩
  exact hgen xs xs.toFinset hord Finset.Subset.rfl

private theorem buildSorted_height {n : ℕ} (x0 x1 : Fin n → ℝ) (xs : List (Fin n)) :
    (buildSorted x0 x1 xs).ret.height ≤ Nat.clog 2 xs.length := by
  fun_induction buildSorted x0 x1 xs with
  | case1 => simp [height]
  | case2 p => simp [height]
  | case3 a b rest ys half ihL ihR =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, height]
    change max _ _ + 1 ≤ Nat.clog 2 ys.length
    set m := ys.length
    have hm : 2 ≤ m := by simp [m, ys]
    have hlenL : (ys.take half).length = m / 2 := by simp [m, half]; omega
    have hlenR : (ys.drop half).length = (m + 1) / 2 := by simp [m, half]; omega
    rw [hlenL] at ihL
    rw [hlenR] at ihR
    have h1 := clog2_floor_half_le hm
    have h2 := clog2_ceil_half_le hm
    omega

private theorem buildSorted_time_le {n : ℕ} (x0 x1 : Fin n → ℝ) (xs : List (Fin n)) :
    (buildSorted x0 x1 xs).time ≤ 2 * xs.length * (Nat.clog 2 xs.length + 1) + 1 := by
  have haux : ∀ ys : List (Fin n), 1 ≤ ys.length →
      (buildSorted x0 x1 ys).time ≤ 2 * ys.length * (Nat.clog 2 ys.length + 1) := by
    intro ys
    fun_induction buildSorted x0 x1 ys with
    | case1 => intro h; simp at h
    | case2 p => intro _; simp
    | case3 a b rest ys half ihL ihR =>
      intro _
      change _ ≤ 2 * ys.length * (Nat.clog 2 ys.length + 1)
      set m := ys.length
      have hm : 2 ≤ m := by simp [m, ys]
      set mL := m / 2
      set mR := m - m / 2
      have hlenL : (ys.take half).length = mL := by simp [m, mL, half]; omega
      have hlenR : (ys.drop half).length = mR := by simp [m, mR, half]
      have hsum : mL + mR = m := by omega
      have hL := ihL (by rw [hlenL]; omega)
      have hR := ihR (by rw [hlenR]; omega)
      rw [hlenL] at hL
      rw [hlenR] at hR
      have hclogL : Nat.clog 2 mL + 1 ≤ Nat.clog 2 m := clog2_floor_half_le hm
      have hclogR : Nat.clog 2 mR + 1 ≤ Nat.clog 2 m := by
        have hmr : mR = (m + 1) / 2 := by omega
        rw [hmr]
        exact le_of_eq (clog2_ceil_half_le hm)
      have hL' : (buildSorted x0 x1 (ys.take half)).time ≤ 2 * mL * Nat.clog 2 m :=
        hL.trans (Nat.mul_le_mul_left (2 * mL) hclogL)
      have hR' : (buildSorted x0 x1 (ys.drop half)).time ≤ 2 * mR * Nat.clog 2 m :=
        hR.trans (Nat.mul_le_mul_left (2 * mR) hclogR)
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have hcomb : 2 * mL * Nat.clog 2 m + 2 * mR * Nat.clog 2 m = 2 * m * Nat.clog 2 m := by
        calc
          2 * mL * Nat.clog 2 m + 2 * mR * Nat.clog 2 m
              = 2 * (mL + mR) * Nat.clog 2 m := by ring
          _ = 2 * m * Nat.clog 2 m := by rw [hsum]
      have hexp : 2 * m * (Nat.clog 2 m + 1) = 2 * m * Nat.clog 2 m + 2 * m := by ring
      omega
  cases xs with
  | nil => simp [buildSorted]
  | cons p ps =>
    have h := haux (p :: ps) (by simp)
    omega

/-- `build` produces a valid `DomTree1` with active set `xs.toFinset` whenever `xs.Nodup`. -/
theorem build_valid {n : ℕ} (x0 x1 : Fin n → ℝ) {xs : List (Fin n)} (hnodup : xs.Nodup) :
    (build x0 x1 xs).ret.Valid x0 x1 xs.toFinset xs.toFinset := by
  simp only [build, TimeM.ret_bind]
  set sorted := (mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs).ret
  have hperm : sorted.Perm xs := mergeSortTime_perm _ xs
  have hsorted : sorted.Pairwise (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1) = true) :=
    mergeSortTime_sorted (lexKey_comp_trans x0) (lexKey_comp_total x0) xs
  have hnodup' : sorted.Nodup := hperm.nodup_iff.mpr hnodup
  have hstrict : sorted.Pairwise (fun a b => lexLTPair (x0 a, a.1) (x0 b, b.1)) :=
    (hsorted.and hnodup').imp fun {a b} ⟨hle, hne⟩ =>
      lexLTPair_of_le_of_ne_snd ((lexLePairBool_eq_true _ _).mp hle) (Fin.val_ne_of_ne hne)
  rw [← list_perm_toFinset_eq hperm]
  exact buildSorted_valid x0 x1 sorted hstrict

/-- `build` produces a tree of height at most `Nat.clog 2 xs.length`. -/
theorem build_height {n : ℕ} (x0 x1 : Fin n → ℝ) (xs : List (Fin n)) :
    (build x0 x1 xs).ret.height ≤ Nat.clog 2 xs.length := by
  simp only [build, TimeM.ret_bind]
  have h := buildSorted_height x0 x1
    (mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs).ret
  rwa [mergeSortTime_length] at h

/-- `build` runs in time at most `6 * xs.length * (Nat.clog 2 xs.length + 1) + 2`. -/
theorem build_time_le {n : ℕ} (x0 x1 : Fin n → ℝ) (xs : List (Fin n)) :
    (build x0 x1 xs).time ≤ 6 * xs.length * (Nat.clog 2 xs.length + 1) + 2 := by
  simp only [build, TimeM.time_bind]
  have h1 := mergeSortTime_time_le (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs
  have h2 := buildSorted_time_le x0 x1
    (mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs).ret
  rw [mergeSortTime_length] at h2
  have hsum :
      4 * xs.length * (Nat.clog 2 xs.length + 1) + 2 * xs.length * (Nat.clog 2 xs.length + 1) =
        6 * xs.length * (Nat.clog 2 xs.length + 1) := by ring
  omega

/-- Report all active points in `t` dominating `(q0, q1)`, prepending to `acc`. -/
noncomputable def query {n : ℕ} (q0 q1 : ℝ) : DomTree1 n → List (Fin n) → TimeM ℕ (List (Fin n))
  | empty, acc => ⟨acc, 1⟩
  | leaf p a b act, acc =>
      if act && realLeBool q0 a && realLeBool q1 b then ⟨p :: acc, 1⟩ else ⟨acc, 1⟩
  | node _ mx _ my l r, acc =>
      if !realLeBool q0 mx.1 || !geOpt q1 my then
        ⟨acc, 1⟩
      else
        do
          TimeM.tick 1
          let acc1 ← query q0 q1 r acc
          query q0 q1 l acc1

/-- Exact reporting specification of `DomTree1.query`: returns `res ++ acc` where `res` is
duplicate-free and contains exactly those `p ∈ S ∩ A` with `q0 ≤ x0 p ∧ q1 ≤ x1 p`. -/
theorem query_spec {n : ℕ} {x0 x1 : Fin n → ℝ} {S A : Finset (Fin n)} {t : DomTree1 n}
    (hv : t.Valid x0 x1 S A) (q0 q1 : ℝ) (acc : List (Fin n)) :
    ∃ res : List (Fin n),
      (query q0 q1 t acc).ret = res ++ acc ∧
      res.Nodup ∧
      ∀ p : Fin n, p ∈ res ↔ p ∈ S ∧ p ∈ A ∧ q0 ≤ x0 p ∧ q1 ≤ x1 p := by
  induction t generalizing S acc with
  | empty =>
    simp only [Valid] at hv
    subst hv
    exact ⟨[], by simp [query], List.nodup_nil, fun p => by simp⟩
  | leaf p a b act =>
    obtain ⟨rfl, rfl, rfl, hact⟩ := hv
    by_cases hcond : act && realLeBool q0 (x0 p) && realLeBool q1 (x1 p)
    · refine ⟨[p], by simp [query, hcond], List.nodup_singleton p, fun z => ?_⟩
      simp only [Bool.and_eq_true, realLeBool_eq_true] at hcond
      simp only [List.mem_singleton, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, hact.mp hcond.1.1, hcond.1.2, hcond.2⟩
      · rintro ⟨rfl, -, -, -⟩
        rfl
    · refine ⟨[], by simp [query, hcond], List.nodup_nil, fun z => ?_⟩
      simp only [Bool.not_eq_true, Bool.and_eq_false_iff, realLeBool_eq_false] at hcond
      simp only [List.not_mem_nil, Finset.mem_singleton, false_iff, not_and]
      rintro rfl hA h0 h1
      rcases hcond with (hfa | hlt0) | hlt1
      · exact absurd (hact.mpr hA) (by simp [hfa])
      · linarith
      · linarith
  | node mn mx sk my l r ihL ihR =>
    have hmaxOpt := valid_isMaxOpt hv
    simp only [maxVal] at hmaxOpt
    have hmaxK_fn := valid_maxKey hv
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, -, -, -, -, -⟩ := hv
    have hmaxK := hmaxK_fn (hSL.mono Finset.subset_union_left)
    simp only [maxKey] at hmaxK
    by_cases hprune : !realLeBool q0 mx.1 || !geOpt q1 my
    · refine ⟨[], by simp [query, hprune], List.nodup_nil, fun z => ?_⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hzS hzA h0 h1
      simp only [Bool.or_eq_true, Bool.not_eq_true', realLeBool_eq_false] at hprune
      rcases hprune with hlt0 | hge
      · have hle := lexLEPair_fst_le (hmaxK.2 z hzS)
        linarith
      · have hlt1 := (geOpt_eq_false_iff hmaxOpt q1).mp hge z (Finset.mem_inter.mpr ⟨hzS, hzA⟩)
        linarith
    · have hprune_f : (!realLeBool q0 mx.1 || !geOpt q1 my) = false :=
        Bool.eq_false_iff.mpr hprune
      obtain ⟨resR, hretR, hnodR, hmemR⟩ := ihR hvR acc
      obtain ⟨resL, hretL, hnodL, hmemL⟩ := ihL hvL (resR ++ acc)
      refine ⟨resL ++ resR, ?_, ?_, fun z => ?_⟩
      · simp [query, hprune_f, TimeM.ret_bind, hretR, hretL, List.append_assoc]
      · rw [List.nodup_append]
        refine ⟨hnodL, hnodR, fun p hpL q hpR hpq => ?_⟩
        subst hpq
        exact Finset.disjoint_left.mp hdisj ((hmemL p).mp hpL).1 ((hmemR p).mp hpR).1
      · rw [List.mem_append, hmemL, hmemR, Finset.mem_union]
        tauto

private theorem query_contained_time_le {n : ℕ} {x0 x1 : Fin n → ℝ} {S A : Finset (Fin n)}
    {t : DomTree1 n} (hv : t.Valid x0 x1 S A) {q0 q1 : ℝ}
    (hmin : S.Nonempty → q0 ≤ t.minX0) (acc : List (Fin n)) :
    let K := ((S ∩ A).filter (fun p => q0 ≤ x0 p ∧ q1 ≤ x1 p)).card
    (K = 0 → (query q0 q1 t acc).time ≤ 1) ∧
    (1 ≤ K → (query q0 q1 t acc).time ≤ 3 * K * (t.height + 1)) := by
  classical
  induction t generalizing S acc with
  | empty =>
    simp only [Valid] at hv
    subst hv
    simp [query]
  | leaf p a b act =>
    simp only [query, height]
    constructor
    · intro _; split_ifs <;> dsimp only <;> omega
    · intro hK; split_ifs <;> dsimp only <;> omega
  | node mn mx sk my l r ihL ihR =>
    have hmaxOpt := valid_isMaxOpt hv
    have hmin_fn := valid_minX0 hv
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, rfl, rfl, rfl, hord, rfl⟩ := hv
    change IsMaxOpt ((SL ∪ SR) ∩ A) x1 (maxOpt l.maxVal r.maxVal) at hmaxOpt
    have hmin_node := hmin_fn (hSL.mono Finset.subset_union_left)
    change (∃ p ∈ SL ∪ SR, x0 p = l.minX0) ∧ ∀ p ∈ SL ∪ SR, l.minX0 ≤ x0 p at hmin_node
    have hmin_all : q0 ≤ l.minX0 := hmin (hSL.mono Finset.subset_union_left)
    have hminL : SL.Nonempty → q0 ≤ l.minX0 := fun _ => hmin_all
    have hminR : SR.Nonempty → q0 ≤ r.minX0 := by
      intro _
      obtain ⟨pL, hpL, hleL⟩ := (valid_minX0 hvL hSL).1
      obtain ⟨pR, hpR, hminR⟩ := (valid_minX0 hvR hSR).1
      have h1 : x0 pL ≤ x0 pR := lexLTPair_fst_le (hord pL hpL pR hpR)
      linarith
    set FL := (SL ∩ A).filter (fun p => q0 ≤ x0 p ∧ q1 ≤ x1 p)
    set FR := (SR ∩ A).filter (fun p => q0 ≤ x0 p ∧ q1 ≤ x1 p)
    set F := ((SL ∪ SR) ∩ A).filter (fun p => q0 ≤ x0 p ∧ q1 ≤ x1 p)
    have hF_eq : F = FL ∪ FR := by
      ext p
      simp only [F, FL, FR, Finset.mem_filter, Finset.mem_inter, Finset.mem_union]
      tauto
    have hF_disj : Disjoint FL FR := by
      rw [Finset.disjoint_left]
      intro p hpL hpR
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_inter.mp (Finset.mem_filter.mp hpL).1).1
        (Finset.mem_inter.mp (Finset.mem_filter.mp hpR).1).1
    have hcard : F.card = FL.card + FR.card := by
      rw [hF_eq, Finset.card_union_of_disjoint hF_disj]
    have hL_ih := ihL hvL hminL ((query q0 q1 r acc).ret)
    have hR_ih := ihR hvR hminR acc
    constructor
    · intro hK0
      have hge_false : geOpt q1 (maxOpt l.maxVal r.maxVal) = false := by
        rw [geOpt_eq_false_iff hmaxOpt]
        intro p hp
        by_contra hnot
        have h1 : q1 ≤ x1 p := not_lt.mp hnot
        have hpS : p ∈ SL ∪ SR := (Finset.mem_inter.mp hp).1
        have h0 : q0 ≤ x0 p := by
          have hle := hmin_node.2 p hpS
          linarith
        have hmemF : p ∈ F := Finset.mem_filter.mpr ⟨hp, h0, h1⟩
        have hpos : 0 < F.card := Finset.card_pos.mpr ⟨p, hmemF⟩
        omega
      simp [query, hge_false]
    · intro hK1
      set h := max l.height r.height
      have hLh : l.height ≤ h := le_max_left _ _
      have hRh : r.height ≤ h := le_max_right _ _
      by_cases hprune : !realLeBool q0 r.maxKey.1 || !geOpt q1 (maxOpt l.maxVal r.maxVal)
      · simp only [query, hprune, ↓reduceIte, height]
        have h1 : 1 ≤ 3 * F.card * (h + 2) := Nat.mul_pos (by omega) (by omega)
        exact h1
      · have hprune_f : (!realLeBool q0 r.maxKey.1 || !geOpt q1 (maxOpt l.maxVal r.maxVal)) =
            false := Bool.eq_false_iff.mpr hprune
        simp only [query, hprune_f, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
          TimeM.time_tick, height]
        change 1 + ((query q0 q1 r acc).time + (query q0 q1 l (query q0 q1 r acc).ret).time) ≤
          3 * F.card * (h + 2)
        by_cases hKL : FL.card = 0
        · have hKR : 1 ≤ FR.card := by omega
          have htL : (query q0 q1 l (query q0 q1 r acc).ret).time ≤ 1 := hL_ih.1 hKL
          have htR : (query q0 q1 r acc).time ≤ 3 * FR.card * (h + 1) :=
            (hR_ih.2 hKR).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hRh 1))
          have hstep : 3 * FR.card * (h + 2) = 3 * FR.card * (h + 1) + 3 * FR.card := by ring
          have hcard' : F.card = FR.card := by omega
          rw [hcard']
          omega
        · by_cases hKR : FR.card = 0
          · have hKL' : 1 ≤ FL.card := by omega
            have htR : (query q0 q1 r acc).time ≤ 1 := hR_ih.1 hKR
            have htL : (query q0 q1 l (query q0 q1 r acc).ret).time ≤ 3 * FL.card * (h + 1) :=
              (hL_ih.2 hKL').trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hLh 1))
            have hstep : 3 * FL.card * (h + 2) = 3 * FL.card * (h + 1) + 3 * FL.card := by ring
            have hcard' : F.card = FL.card := by omega
            rw [hcard']
            omega
          · have hKL' : 1 ≤ FL.card := by omega
            have hKR' : 1 ≤ FR.card := by omega
            have htL : (query q0 q1 l (query q0 q1 r acc).ret).time ≤ 3 * FL.card * (h + 1) :=
              (hL_ih.2 hKL').trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hLh 1))
            have htR : (query q0 q1 r acc).time ≤ 3 * FR.card * (h + 1) :=
              (hR_ih.2 hKR').trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hRh 1))
            have hstep : 3 * FL.card * (h + 1) + 3 * FR.card * (h + 1) =
                3 * F.card * (h + 1) := by
              rw [hcard]
              ring
            have hstep2 : 3 * F.card * (h + 2) = 3 * F.card * (h + 1) + 3 * F.card := by ring
            omega

/-- Full time bound for `DomTree1.query`:
`time ≤ 3 * (t.height + 1) + 3 * K * (t.height + 1)`, where `K` is the number of reported
points. -/
theorem query_time_le {n : ℕ} {x0 x1 : Fin n → ℝ} {S A : Finset (Fin n)}
    {t : DomTree1 n} (hv : t.Valid x0 x1 S A) (q0 q1 : ℝ) (acc : List (Fin n)) :
    (query q0 q1 t acc).time ≤
      3 * (t.height + 1) +
        3 * ((query q0 q1 t acc).ret.length - acc.length) * (t.height + 1) := by
  classical
  have hK_eq : ∀ {S' : Finset (Fin n)} {t' : DomTree1 n} (_ : t'.Valid x0 x1 S' A)
      (acc' : List (Fin n)),
      (query q0 q1 t' acc').ret.length - acc'.length =
        ((S' ∩ A).filter (fun p => q0 ≤ x0 p ∧ q1 ≤ x1 p)).card := by
    intro S' t' hv' acc'
    obtain ⟨res, hret, hnod, hmem⟩ := query_spec hv' q0 q1 acc'
    rw [hret, List.length_append, Nat.add_sub_cancel, ← List.toFinset_card_of_nodup hnod]
    congr 1
    ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_inter, hmem]
    tauto
  rw [hK_eq hv acc]
  induction t generalizing S acc with
  | empty =>
    simp only [query, height]
    omega
  | leaf p a b act =>
    simp only [query, height]
    split_ifs <;> dsimp only <;> omega
  | node mn mx sk my l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, rfl, rfl, rfl, hord, rfl⟩ := hv
    set FL := (SL ∩ A).filter (fun p => q0 ≤ x0 p ∧ q1 ≤ x1 p)
    set FR := (SR ∩ A).filter (fun p => q0 ≤ x0 p ∧ q1 ≤ x1 p)
    set F := ((SL ∪ SR) ∩ A).filter (fun p => q0 ≤ x0 p ∧ q1 ≤ x1 p)
    have hcard : F.card = FL.card + FR.card := by
      have hF_eq : F = FL ∪ FR := by
        ext p
        simp only [F, FL, FR, Finset.mem_filter, Finset.mem_inter, Finset.mem_union]
        tauto
      have hF_disj : Disjoint FL FR := by
        rw [Finset.disjoint_left]
        intro p hpL hpR
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_inter.mp (Finset.mem_filter.mp hpL).1).1
          (Finset.mem_inter.mp (Finset.mem_filter.mp hpR).1).1
      rw [hF_eq, Finset.card_union_of_disjoint hF_disj]
    set h := max l.height r.height
    have hLh : l.height ≤ h := le_max_left _ _
    have hRh : r.height ≤ h := le_max_right _ _
    by_cases hprune : !realLeBool q0 r.maxKey.1 || !geOpt q1 (maxOpt l.maxVal r.maxVal)
    · simp only [query, hprune, ↓reduceIte, height]
      omega
    · have hprune_f : (!realLeBool q0 r.maxKey.1 || !geOpt q1 (maxOpt l.maxVal r.maxVal)) =
          false := Bool.eq_false_iff.mpr hprune
      simp only [query, hprune_f, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
        TimeM.time_tick, height]
      change 1 + ((query q0 q1 r acc).time + (query q0 q1 l (query q0 q1 r acc).ret).time) ≤
        3 * (h + 2) + 3 * F.card * (h + 2)
      by_cases hqL : q0 ≤ l.maxKey.1
      · have hminR : SR.Nonempty → q0 ≤ r.minX0 := by
          intro _
          obtain ⟨pL, hpL, hmaxL⟩ := (valid_maxKey hvL hSL).1
          obtain ⟨pR, hpR, hminR⟩ := (valid_minX0 hvR hSR).1
          have h1 : x0 pL = l.maxKey.1 := congrArg Prod.fst hmaxL
          have h2 : x0 pL ≤ x0 pR := lexLTPair_fst_le (hord pL hpL pR hpR)
          linarith
        have hR_cont := query_contained_time_le hvR (q1 := q1) hminR acc
        change (FR.card = 0 → (query q0 q1 r acc).time ≤ 1) ∧
          (1 ≤ FR.card → (query q0 q1 r acc).time ≤ 3 * FR.card * (r.height + 1)) at hR_cont
        have htR : (query q0 q1 r acc).time ≤ 1 + 3 * FR.card * (h + 1) := by
          by_cases h0 : FR.card = 0
          · have := hR_cont.1 h0
            omega
          · have := (hR_cont.2 (by omega)).trans
              (Nat.mul_le_mul_left _ (Nat.add_le_add_right hRh 1))
            omega
        have htL : (query q0 q1 l (query q0 q1 r acc).ret).time ≤
            3 * (h + 1) + 3 * FL.card * (h + 1) := by
          have hraw := ihL hvL ((query q0 q1 r acc).ret)
          change (query q0 q1 l (query q0 q1 r acc).ret).time ≤
            3 * (l.height + 1) + 3 * FL.card * (l.height + 1) at hraw
          have h1 : 3 * (l.height + 1) ≤ 3 * (h + 1) := by omega
          have h2 : 3 * FL.card * (l.height + 1) ≤ 3 * FL.card * (h + 1) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right hLh 1)
          omega
        have hcomb : 3 * FL.card * (h + 1) + 3 * FR.card * (h + 1) ≤ 3 * F.card * (h + 2) := by
          rw [hcard]
          have : 3 * (FL.card + FR.card) * (h + 2) =
              3 * FL.card * (h + 1) + 3 * FR.card * (h + 1) + 3 * (FL.card + FR.card) := by ring
          omega
        omega
      · have hl_lt : l.maxKey.1 < q0 := lt_of_not_ge hqL
        have htL : (query q0 q1 l (query q0 q1 r acc).ret).time ≤ 1 := by
          cases l with
          | empty => simp [query]
          | leaf _ _ _ _ => simp only [query]; split_ifs <;> dsimp only <;> omega
          | node _ mxL _ _ _ _ =>
            have hfalse : realLeBool q0 mxL.1 = false := (realLeBool_eq_false _ _).mpr hl_lt
            simp [query, hfalse]
        have htR : (query q0 q1 r acc).time ≤ 3 * (h + 1) + 3 * FR.card * (h + 1) := by
          have hraw := ihR hvR acc
          change (query q0 q1 r acc).time ≤
            3 * (r.height + 1) + 3 * FR.card * (r.height + 1) at hraw
          have h1 : 3 * (r.height + 1) ≤ 3 * (h + 1) := by omega
          have h2 : 3 * FR.card * (r.height + 1) ≤ 3 * FR.card * (h + 1) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right hRh 1)
          omega
        have hFR_le : FR.card ≤ F.card := by omega
        have hcomb : 3 * FR.card * (h + 1) ≤ 3 * F.card * (h + 2) := by
          have h1 : 3 * FR.card * (h + 1) ≤ 3 * F.card * (h + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hFR_le)
          have h2 : 3 * F.card * (h + 1) ≤ 3 * F.card * (h + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          exact h1.trans h2
        omega

/-- Delete a single point `p` from a `DomTree1`, updating `maxVal` along the root-to-leaf path. -/
noncomputable def delete {n : ℕ} (x0 : Fin n → ℝ) (p : Fin n) :
    DomTree1 n → TimeM ℕ (DomTree1 n)
  | empty => ⟨.empty, 1⟩
  | leaf e a b act =>
      if e == p then ⟨.leaf e a b false, 1⟩ else ⟨.leaf e a b act, 1⟩
  | node mn mx sk _ l r =>
      if lexLePairBool (x0 p, p.1) sk then
        do
          TimeM.tick 1
          let l' ← delete x0 p l
          pure (.node mn mx sk (maxOpt l'.maxVal r.maxVal) l' r)
      else
        do
          TimeM.tick 1
          let r' ← delete x0 p r
          pure (.node mn mx sk (maxOpt l.maxVal r'.maxVal) l r')

private theorem delete_minX0 {n : ℕ} (x0 : Fin n → ℝ) (p : Fin n) (t : DomTree1 n) :
    (delete x0 p t).ret.minX0 = t.minX0 := by
  cases t with
  | empty => rfl
  | leaf e a b act =>
    simp only [delete]
    split_ifs <;> rfl
  | node mn mx sk my l r =>
    simp only [delete]
    split_ifs <;> simp [TimeM.ret_bind, minX0]

private theorem delete_maxKey {n : ℕ} (x0 : Fin n → ℝ) (p : Fin n) (t : DomTree1 n) :
    (delete x0 p t).ret.maxKey = t.maxKey := by
  cases t with
  | empty => rfl
  | leaf e a b act =>
    simp only [delete]
    split_ifs <;> rfl
  | node mn mx sk my l r =>
    simp only [delete]
    split_ifs <;> simp [TimeM.ret_bind, maxKey]

private theorem valid_erase_of_notMem {n : ℕ} {x0 x1 : Fin n → ℝ} {S A : Finset (Fin n)}
    {t : DomTree1 n} (hv : t.Valid x0 x1 S A) {p : Fin n} (hp : p ∉ S) :
    t.Valid x0 x1 S (A.erase p) := by
  induction t generalizing S with
  | empty => exact hv
  | leaf e a b act =>
    obtain ⟨rfl, rfl, rfl, hact⟩ := hv
    have hne : e ≠ p := fun h => hp (h ▸ Finset.mem_singleton_self p)
    exact ⟨rfl, rfl, rfl, by simp [hact, hne]⟩
  | node mn mx sk my l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, hmn, hmx, hsk, hord, hmy⟩ := hv
    have hpL : p ∉ SL := fun h => hp (Finset.mem_union_left SR h)
    have hpR : p ∉ SR := fun h => hp (Finset.mem_union_right SL h)
    exact ⟨SL, SR, rfl, hSL, hSR, hdisj, ihL hvL hpL, ihR hvR hpR, hmn, hmx, hsk, hord, hmy⟩

/-- `DomTree1.delete` preserves validity with active set `A.erase p`. -/
theorem delete_valid {n : ℕ} {x0 x1 : Fin n → ℝ} {S A : Finset (Fin n)}
    {t : DomTree1 n} (hv : t.Valid x0 x1 S A) (p : Fin n) :
    (delete x0 p t).ret.Valid x0 x1 S (A.erase p) := by
  induction t generalizing S with
  | empty => exact hv
  | leaf e a b act =>
    obtain ⟨rfl, rfl, rfl, hact⟩ := hv
    by_cases hep : e = p
    · subst hep
      simp [delete, Valid]
    · have hbeq : (e == p) = false := beq_false_of_ne hep
      simp only [delete, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, by simp [hact, hep]⟩
  | node mn mx sk my l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, rfl, rfl, rfl, hord, rfl⟩ := hv
    by_cases hle : lexLePairBool (x0 p, p.1) l.maxKey
    · simp only [delete, hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hpR : p ∉ SR := by
        intro hpR
        obtain ⟨qL, hqL, hmaxL⟩ := (valid_maxKey hvL hSL).1
        have hlt := hord qL hqL p hpR
        rw [hmaxL] at hlt
        exact lexLTPair_not_le hlt ((lexLePairBool_eq_true _ _).mp hle)
      refine ⟨SL, SR, rfl, hSL, hSR, hdisj, ihL hvL, valid_erase_of_notMem hvR hpR, ?_, rfl, ?_,
        hord, rfl⟩
      · exact (delete_minX0 x0 p l).symm
      · exact (delete_maxKey x0 p l).symm
    · have hle_f : lexLePairBool (x0 p, p.1) l.maxKey = false := Bool.eq_false_iff.mpr hle
      simp only [delete, hle_f, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hpL : p ∉ SL := by
        intro hpL
        have h1 := (valid_maxKey hvL hSL).2 p hpL
        have h2 := (lexLePairBool_eq_false _ _).mp hle_f
        exact lexLTPair_not_le h2 h1
      refine ⟨SL, SR, rfl, hSL, hSR, hdisj, valid_erase_of_notMem hvL hpL, ihR hvR, rfl, ?_, rfl,
        hord, rfl⟩
      exact (delete_maxKey x0 p r).symm

/-- `DomTree1.delete` preserves tree height. -/
theorem delete_height {n : ℕ} (x0 : Fin n → ℝ) (p : Fin n) (t : DomTree1 n) :
    (delete x0 p t).ret.height = t.height := by
  induction t with
  | empty => rfl
  | leaf e a b act =>
    simp only [delete]
    split_ifs <;> rfl
  | node mn mx sk my l r ihL ihR =>
    simp only [delete]
    split_ifs <;> simp [TimeM.ret_bind, height, ihL, ihR]

/-- `DomTree1.Valid` depends only on the restriction of the active set `A` to `S`. -/
theorem valid_congr_active {n : ℕ} {x0 x1 : Fin n → ℝ}
    {S A₁ A₂ : Finset (Fin n)} {t : DomTree1 n}
    (hv : t.Valid x0 x1 S A₁) (heq : ∀ p ∈ S, p ∈ A₁ ↔ p ∈ A₂) :
    t.Valid x0 x1 S A₂ := by
  induction t generalizing S with
  | empty => exact hv
  | leaf p a b act =>
    obtain ⟨rfl, rfl, rfl, hact⟩ := hv
    exact ⟨rfl, rfl, rfl, hact.trans (heq p (Finset.mem_singleton_self p))⟩
  | node mn mx sk my l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, hmn, hmx, hsk, hord, hmy⟩ := hv
    exact ⟨SL, SR, rfl, hSL, hSR, hdisj,
      ihL hvL fun p hp => heq p (Finset.mem_union_left SR hp),
      ihR hvR fun p hp => heq p (Finset.mem_union_right SL hp), hmn, hmx, hsk, hord, hmy⟩

/-- `DomTree1.delete` runs in time at most `t.height + 1`. -/
theorem delete_time_le {n : ℕ} (x0 : Fin n → ℝ) (p : Fin n) (t : DomTree1 n) :
    (delete x0 p t).time ≤ t.height + 1 := by
  induction t with
  | empty => simp [delete, height]
  | leaf e a b act =>
    simp only [delete, height]
    split_ifs <;> dsimp only <;> omega
  | node mn mx sk my l r ihL ihR =>
    simp only [delete, height]
    split_ifs <;> simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure] <;> omega

end DomTree1

end Papers.arxiv_2412_08584
