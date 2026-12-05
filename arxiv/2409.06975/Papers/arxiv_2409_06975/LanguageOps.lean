module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Computability.MyhillNerode

import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn

/-!
# Language Operations for Repetitive Finite Automata with Translucent Letters

This module formalizes the Section 3 language operations from František Mráz and Friedrich Otto,
*Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`): commutative closure,
word and language shuffle, subalphabet projections, disjoint shuffle, and Kleene plus.

## Main definitions

* `Papers.arxiv_2409_06975.LetterEquiv`, `Papers.arxiv_2409_06975.commutativeClosure`
* `Papers.arxiv_2409_06975.IsShuffle`, `Papers.arxiv_2409_06975.wordShuffle`,
  `Papers.arxiv_2409_06975.langShuffle`
* `Papers.arxiv_2409_06975.projSubalphabet`, `Papers.arxiv_2409_06975.disjointShuffle`
* `Papers.arxiv_2409_06975.kleenePlus`

## Main results

* `isShuffle_iff_exists_blocks`: equivalence of `IsShuffle` with the paper's block-interleaving
  definition (`main.tex:962-963`).
* `isShuffle_iff_proj_of_disjoint`: characterization of disjoint shuffle via subalphabet
  projections (`main.tex:1247-1249`).
-/

public section

namespace Papers.arxiv_2409_06975

universe u v

/-- Two words `u` and `v` over `α` are *letter-equivalent* if every letter occurs the same
number of times in `u` and in `v` (Section 3, `main.tex:952-954`). -/
def LetterEquiv {α : Type u} [DecidableEq α] (u v : List α) : Prop :=
  ∀ a : α, u.count a = v.count a

/-- Characterization of `LetterEquiv`. -/
theorem letterEquiv_iff {α : Type u} [DecidableEq α] (u v : List α) :
    LetterEquiv u v ↔ ∀ a : α, u.count a = v.count a := Iff.rfl

/-- The *commutative closure* `com(L)` of a language `L` (Section 3, `main.tex:955-957`). -/
def commutativeClosure {α : Type u} [DecidableEq α] (L : Language α) : Language α :=
  {w | ∃ u ∈ L, LetterEquiv u w}

/-- Membership in `commutativeClosure L`. -/
theorem mem_commutativeClosure_iff {α : Type u} [DecidableEq α]
    (L : Language α) (w : List α) :
    w ∈ commutativeClosure L ↔ ∃ u ∈ L, LetterEquiv u w := Iff.rfl

/-- Inductive interleaving relation `IsShuffle u v w` expressing `w ∈ u ⧢ v`. -/
inductive IsShuffle {α : Type u} : List α → List α → List α → Prop where
  /-- The empty word is a shuffle of `[]` and `[]`. -/
  | nil : IsShuffle [] [] []
  /-- Take the next letter from the left word `u`. -/
  | left (a : α) {u v w : List α} : IsShuffle u v w → IsShuffle (a :: u) v (a :: w)
  /-- Take the next letter from the right word `v`. -/
  | right (b : α) {u v w : List α} : IsShuffle u v w → IsShuffle u (b :: v) (b :: w)

/-- Letter counts add under shuffling. -/
theorem IsShuffle.count_eq {α : Type u} [DecidableEq α] {u v w : List α}
    (h : IsShuffle u v w) (a : α) : w.count a = u.count a + v.count a := by
  induction h with
  | nil => simp
  | left x _ ih =>
    simp only [List.count_cons, ih]
    omega
  | right y _ ih =>
    simp only [List.count_cons, ih]
    omega

/-- Appending two shuffles yields a shuffle. -/
theorem IsShuffle.append {α : Type u} {u₁ v₁ w₁ u₂ v₂ w₂ : List α}
    (h₁ : IsShuffle u₁ v₁ w₁) (h₂ : IsShuffle u₂ v₂ w₂) :
    IsShuffle (u₁ ++ u₂) (v₁ ++ v₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | left a _ ih => exact .left a ih
  | right b _ ih => exact .right b ih

/-- Shuffling a word with `[]` yields the word itself. -/
theorem isShuffle_nil_right {α : Type u} (u : List α) : IsShuffle u [] u := by
  induction u with
  | nil => exact .nil
  | cons a u ih => exact .left a ih

/-- Shuffling `[]` with a word yields the word itself. -/
theorem isShuffle_nil_left {α : Type u} (v : List α) : IsShuffle [] v v := by
  induction v with
  | nil => exact .nil
  | cons b v ih => exact .right b ih

private theorem isShuffle_of_blocks {α : Type u} :
    ∀ {m : ℕ} (us vs : Fin m → List α),
      IsShuffle (List.ofFn us).flatten (List.ofFn vs).flatten
        (List.ofFn fun i => us i ++ vs i).flatten
  | 0, _, _ => by simp [IsShuffle.nil]
  | m + 1, us, vs => by
    simp only [List.ofFn_succ, List.flatten_cons]
    have h0 : IsShuffle (us 0) (vs 0) (us 0 ++ vs 0) := by
      simpa using (isShuffle_nil_right (us 0)).append (isShuffle_nil_left (vs 0))
    exact h0.append (isShuffle_of_blocks (fun i => us i.succ) (fun i => vs i.succ))

/-- Equivalence of `IsShuffle u v w` with the block-interleaving definition
`w = u₁ v₁ ⋯ uₘ vₘ` (`m ≥ 1`) in Section 3 (`main.tex:962-963`). -/
theorem isShuffle_iff_exists_blocks {α : Type u} {u v w : List α} :
    IsShuffle u v w ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (us vs : Fin m → List α),
        u = (List.ofFn us).flatten ∧
        v = (List.ofFn vs).flatten ∧
        w = (List.ofFn fun i => us i ++ vs i).flatten := by
  constructor
  · intro h
    induction h with
    | nil =>
      refine ⟨1, le_rfl, fun _ => [], fun _ => [], by simp, by simp, by simp⟩
    | left a _ ih =>
      obtain ⟨m, _, us, vs, hu, hv, hw⟩ := ih
      refine ⟨m + 1, Nat.le_add_left 1 m,
        Fin.cons [a] us, Fin.cons [] vs, ?_, ?_, ?_⟩
      · simp [List.ofFn_succ, hu]
      · simp [List.ofFn_succ, hv]
      · simp [List.ofFn_succ, hw]
    | right b _ ih =>
      obtain ⟨m, _, us, vs, hu, hv, hw⟩ := ih
      refine ⟨m + 1, Nat.le_add_left 1 m,
        Fin.cons [] us, Fin.cons [b] vs, ?_, ?_, ?_⟩
      · simp [List.ofFn_succ, hu]
      · simp [List.ofFn_succ, hv]
      · simp [List.ofFn_succ, hw]
  · rintro ⟨m, _, us, vs, rfl, rfl, rfl⟩
    exact isShuffle_of_blocks us vs

/-- The shuffle `u ⧢ v` of two words `u, v ∈ α*` (Section 3, `main.tex:960-963`). -/
def wordShuffle {α : Type u} (u v : List α) : Language α :=
  {w | IsShuffle u v w}

/-- Membership in `wordShuffle u v`. -/
theorem mem_wordShuffle_iff {α : Type u} (u v w : List α) :
    w ∈ wordShuffle u v ↔ IsShuffle u v w := Iff.rfl

/-- The shuffle `L₁ ⧢ L₂` of two languages over `α` (Section 3, `main.tex:964-965`). -/
def langShuffle {α : Type u} (L₁ L₂ : Language α) : Language α :=
  {w | ∃ u ∈ L₁, ∃ v ∈ L₂, IsShuffle u v w}

/-- Membership in `langShuffle L₁ L₂`. -/
theorem mem_langShuffle_iff {α : Type u} (L₁ L₂ : Language α) (w : List α) :
    w ∈ langShuffle L₁ L₂ ↔ ∃ u ∈ L₁, ∃ v ∈ L₂, IsShuffle u v w := Iff.rfl

/-- Projection `P_Δ : α* → α*` retaining only letters in a subalphabet `Δ ⊆ α` (Section 3,
`main.tex:1240-1245`). -/
noncomputable def projSubalphabet {α : Type u} (Δ : Set α) (w : List α) : List α := by
  classical
  exact w.filter (fun a => decide (a ∈ Δ))

/-- Every letter of `projSubalphabet Δ w` belongs to `Δ`. -/
theorem mem_projSubalphabet_iff {α : Type u} (Δ : Set α) (w : List α) (a : α) :
    a ∈ projSubalphabet Δ w ↔ a ∈ w ∧ a ∈ Δ := by
  classical
  simp [projSubalphabet]

/-- Projection of the empty word is empty. -/
@[simp]
theorem projSubalphabet_nil {α : Type u} (Δ : Set α) :
    projSubalphabet Δ [] = [] := by
  classical
  simp [projSubalphabet]

/-- Projection retains a leading letter in `Δ`. -/
theorem projSubalphabet_cons_of_mem {α : Type u} {Δ : Set α} {a : α}
    (ha : a ∈ Δ) (w : List α) :
    projSubalphabet Δ (a :: w) = a :: projSubalphabet Δ w := by
  classical
  simp [projSubalphabet, ha]

/-- Projection drops a leading letter outside `Δ`. -/
theorem projSubalphabet_cons_of_notMem {α : Type u} {Δ : Set α} {a : α}
    (ha : a ∉ Δ) (w : List α) :
    projSubalphabet Δ (a :: w) = projSubalphabet Δ w := by
  classical
  simp [projSubalphabet, ha]

/-- Projection commutes with list append. -/
theorem projSubalphabet_append {α : Type u} (Δ : Set α) (u v : List α) :
    projSubalphabet Δ (u ++ v) = projSubalphabet Δ u ++ projSubalphabet Δ v := by
  classical
  simp [projSubalphabet]

/-- Projection is the identity on words over `Δ`. -/
theorem projSubalphabet_eq_self {α : Type u} {Δ : Set α} {w : List α}
    (hw : ∀ a ∈ w, a ∈ Δ) : projSubalphabet Δ w = w := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    rw [projSubalphabet_cons_of_mem (hw a List.mem_cons_self),
      ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))]

/-- Projection is empty on words disjoint from `Δ`. -/
theorem projSubalphabet_eq_nil {α : Type u} {Δ : Set α} {w : List α}
    (hw : ∀ a ∈ w, a ∉ Δ) : projSubalphabet Δ w = [] := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    rw [projSubalphabet_cons_of_notMem (hw a List.mem_cons_self),
      ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))]

/-- Disjoint-alphabet shuffle characterization (Section 3, `main.tex:1247-1249`): for disjoint
subalphabets `Δ₁, Δ₂ ⊆ α` and `u ∈ Δ₁*`, `v ∈ Δ₂*`, we have `w ∈ u ⧢ v` iff `w ∈ (Δ₁ ∪ Δ₂)*`,
`P_{Δ₁}(w) = u`, and `P_{Δ₂}(w) = v`. -/
theorem isShuffle_iff_proj_of_disjoint {α : Type u} {Δ₁ Δ₂ : Set α}
    (hdisj : Disjoint Δ₁ Δ₂) {u v w : List α}
    (hu : ∀ a ∈ u, a ∈ Δ₁) (hv : ∀ b ∈ v, b ∈ Δ₂) :
    IsShuffle u v w ↔
      (∀ c ∈ w, c ∈ Δ₁ ∪ Δ₂) ∧ projSubalphabet Δ₁ w = u ∧ projSubalphabet Δ₂ w = v := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | left a _ ih =>
      have haA : a ∈ Δ₁ := hu a List.mem_cons_self
      have haB : a ∉ Δ₂ := Set.disjoint_left.mp hdisj haA
      obtain ⟨hall, hpA, hpB⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx)) hv
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hcw
        · exact Or.inl haA
        · exact hall c hcw
      · rw [projSubalphabet_cons_of_mem haA, hpA]
      · rw [projSubalphabet_cons_of_notMem haB, hpB]
    | right b _ ih =>
      have hbB : b ∈ Δ₂ := hv b List.mem_cons_self
      have hbA : b ∉ Δ₁ := Set.disjoint_right.mp hdisj hbB
      obtain ⟨hall, hpA, hpB⟩ := ih hu (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hcw
        · exact Or.inr hbB
        · exact hall c hcw
      · rw [projSubalphabet_cons_of_notMem hbA, hpA]
      · rw [projSubalphabet_cons_of_mem hbB, hpB]
  · rintro ⟨hall, rfl, rfl⟩
    clear hu hv
    induction w with
    | nil => simpa using IsShuffle.nil
    | cons c ws ih =>
      have ih' := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rcases hall c List.mem_cons_self with hcA | hcB
      · have hcB : c ∉ Δ₂ := Set.disjoint_left.mp hdisj hcA
        rw [projSubalphabet_cons_of_mem hcA, projSubalphabet_cons_of_notMem hcB]
        exact .left c ih'
      · have hcA : c ∉ Δ₁ := Set.disjoint_right.mp hdisj hcB
        rw [projSubalphabet_cons_of_notMem hcA, projSubalphabet_cons_of_mem hcB]
        exact .right c ih'

/-- Disjoint shuffle of `L₁ : Language α₁` and `L₂ : Language α₂` over the disjoint union
alphabet `α₁ ⊕ α₂`. -/
def disjointShuffle {α₁ : Type u} {α₂ : Type v} (L₁ : Language α₁) (L₂ : Language α₂) :
    Language (α₁ ⊕ α₂) :=
  langShuffle (Language.map Sum.inl L₁) (Language.map Sum.inr L₂)

/-- Formula expressing `disjointShuffle` via `langShuffle` and `Language.map`. -/
theorem disjointShuffle_eq {α₁ : Type u} {α₂ : Type v} (L₁ : Language α₁) (L₂ : Language α₂) :
    disjointShuffle L₁ L₂ = langShuffle (Language.map Sum.inl L₁) (Language.map Sum.inr L₂) := by
  rfl

/-- Membership in `disjointShuffle L₁ L₂`. -/
theorem mem_disjointShuffle_iff {α₁ : Type u} {α₂ : Type v}
    (L₁ : Language α₁) (L₂ : Language α₂) (w : List (α₁ ⊕ α₂)) :
    w ∈ disjointShuffle L₁ L₂ ↔
      ∃ u ∈ L₁, ∃ v ∈ L₂, IsShuffle (u.map Sum.inl) (v.map Sum.inr) w := by
  simp only [disjointShuffle, mem_langShuffle_iff, Language.map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hsh⟩
    exact ⟨u, hu, v, hv, hsh⟩
  · rintro ⟨u, hu, v, hv, hsh⟩
    exact ⟨u.map Sum.inl, ⟨u, hu, rfl⟩, v.map Sum.inr, ⟨v, hv, rfl⟩, hsh⟩

/-- Kleene plus `L⁺ = L * L*` of a language `L` (used in Lemma `LemLc` and Corollary
`CorProduct`). -/
def kleenePlus {α : Type u} (L : Language α) : Language α :=
  L * KStar.kstar L

/-- Membership in `kleenePlus L`: a word belongs to `L⁺` iff it is the flattening of a nonempty
list of words in `L`. -/
theorem mem_kleenePlus_iff {α : Type u} (L : Language α) (w : List α) :
    w ∈ kleenePlus L ↔ ∃ xs : List (List α), xs ≠ [] ∧ w = xs.flatten ∧ ∀ y ∈ xs, y ∈ L := by
  simp only [kleenePlus, Language.mem_mul, Language.mem_kstar]
  constructor
  · rintro ⟨a, ha, b, ⟨ys, rfl, hys⟩, rfl⟩
    refine ⟨a :: ys, List.cons_ne_nil _ _, rfl, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact ha
    · exact hys y h
  · rintro ⟨xs, hne, rfl, hxs⟩
    cases xs with
    | nil => exact absurd rfl hne
    | cons a ys =>
      exact ⟨a, hxs a List.mem_cons_self, ys.flatten,
        ⟨ys, rfl, fun y hy => hxs y (List.mem_cons_of_mem _ hy)⟩, rfl⟩

end Papers.arxiv_2409_06975

end
