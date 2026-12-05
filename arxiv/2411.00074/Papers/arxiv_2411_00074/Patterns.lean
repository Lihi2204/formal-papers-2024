module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamine Diop, Marc Plantevit, Arnaud Soulet,
   "RPS: A Generic Reservoir Patterns Sampler", arXiv:2411.00074 (v1),
   https://arxiv.org/abs/2411.00074. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi

/-!
# Patterns, Itemsets, Generalization Order, and First Occurrences

Formalizes the structured pattern languages $\mathcal{L}_I$ (itemsets) and $\mathcal{L}_S$
(sequences of itemsets), pattern norm, pattern generalization $\varphi \preceq \gamma$,
canonical subpattern enumeration, and the lexicographic first occurrence of a pattern in an
instance (`tex/problem.tex` and `tex/contribution.tex` of `arXiv:2411.00074v1`).

## Main declarations

* `Papers.arxiv_2411_00074.Itemset` — non-empty finite subsets of an item universe.
* `Papers.arxiv_2411_00074.Pattern` — non-empty sequences of non-empty itemsets, with
  `Pattern.length`, `Pattern.norm`, `Pattern.isItemset`, `Pattern.isSequence`, and
  `PartialOrder` (`Pattern.le`).
* `Papers.arxiv_2411_00074.Occurrence` — strictly increasing index embeddings witnessing
  $\varphi \preceq \gamma$, equipped with lexicographic `LinearOrder` and `firstOccurrence`.
* `Papers.arxiv_2411_00074.subpatterns` and `Papers.arxiv_2411_00074.subpatternsOfNorm` —
  finite enumeration of generalized patterns of a given instance.

## Source correspondence

* `tex/problem.tex:7-16` — itemsets, sequences, norm, and Definition 1 (Pattern generalization).
* `tex/contribution.tex:141-148` — Definition (`def:first_occ`, First occurrence) and Example.
-/

public section

namespace Papers.arxiv_2411_00074

section Itemset

variable {ι : Type*}

/-- A non-empty finite subset of an item universe $\mathcal{I}$, representing an itemset in
$\mathcal{L}_I$. -/
@[ext]
structure Itemset (ι : Type*) where
  /-- Underlying finite set of items. -/
  support : Finset ι
  /-- Itemsets are non-empty. -/
  nonempty : support.Nonempty

instance instDecidableEqItemset [DecidableEq ι] : DecidableEq (Itemset ι) := fun X Y ↦
  decidable_of_iff (X.support = Y.support) Itemset.ext_iff.symm

instance instPartialOrderItemset : PartialOrder (Itemset ι) where
  le X Y := X.support ⊆ Y.support
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Itemset.ext (Finset.Subset.antisymm h₁ h₂)

lemma Itemset.le_def (X Y : Itemset ι) : (X ≤ Y) = (X.support ⊆ Y.support) := rfl

@[simp]
lemma Itemset.le_iff {X Y : Itemset ι} : X ≤ Y ↔ X.support ⊆ Y.support := Iff.rfl

instance instDecidableLEItemset [DecidableEq ι] :
    DecidableRel (· ≤ · : Itemset ι → Itemset ι → Prop) :=
  fun X Y ↦ inferInstanceAs (Decidable (X.support ⊆ Y.support))

/-- The cardinality $|X|$ of an itemset. -/
def Itemset.card (X : Itemset ι) : ℕ := X.support.card

lemma Itemset.card_def (X : Itemset ι) : X.card = X.support.card := by rw [Itemset.card]

@[simp]
lemma Itemset.card_pos (X : Itemset ι) : 0 < X.card := by
  rw [Itemset.card_def]
  exact X.nonempty.card_pos

/-- Singleton itemset `{e}`. -/
def Itemset.singleton (e : ι) : Itemset ι where
  support := {e}
  nonempty := Finset.singleton_nonempty e

@[simp]
lemma Itemset.singleton_support (e : ι) : (Itemset.singleton e).support = {e} := by
  rw [Itemset.singleton]

/-- All non-empty sub-itemsets `Y ≤ X` of an itemset `X`. -/
def Itemset.subItemsets [DecidableEq ι] (X : Itemset ι) : Finset (Itemset ι) :=
  (X.support.powerset.erase ∅).attach.image fun s ↦
    ⟨s.1, Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 s.2).1⟩

@[simp]
lemma Itemset.mem_subItemsets_iff [DecidableEq ι] {X Y : Itemset ι} :
    Y ∈ X.subItemsets ↔ Y ≤ X := by
  rw [Itemset.subItemsets]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨s, ⟨_, hsX⟩, hYs⟩
    rw [← hYs]
    exact hsX
  · intro hYX
    refine ⟨Y.support, ⟨Y.nonempty.ne_empty, hYX⟩, rfl⟩

end Itemset

section Pattern

variable {ι : Type*}

/-- A sequential pattern (or transaction, when of length `1`): a non-empty ordered list of
non-empty itemsets over `ι`. -/
@[ext]
structure Pattern (ι : Type*) where
  /-- Ordered list of itemsets composing the pattern or instance. -/
  toList : List (Itemset ι)
  /-- Every pattern contains at least one itemset. -/
  ne_nil : toList ≠ []

instance instDecidableEqPattern [DecidableEq ι] : DecidableEq (Pattern ι) := fun φ ψ ↦
  decidable_of_iff (φ.toList = ψ.toList) Pattern.ext_iff.symm

/-- Number of itemsets $|\varphi|$ in a pattern or sequence. -/
def Pattern.length (φ : Pattern ι) : ℕ := φ.toList.length

lemma Pattern.length_def (φ : Pattern ι) : φ.length = φ.toList.length := by rw [Pattern.length]

@[simp]
lemma Pattern.length_pos (φ : Pattern ι) : 0 < φ.length := by
  rw [Pattern.length_def]
  exact List.length_pos_of_ne_nil φ.ne_nil

/-- Sum of itemset cardinalities $\|\varphi\| = \sum_{i} |X_i|$. -/
def Pattern.norm (φ : Pattern ι) : ℕ := (φ.toList.map Itemset.card).sum

lemma Pattern.norm_def (φ : Pattern ι) :
    φ.norm = (φ.toList.map Itemset.card).sum := by
  rw [Pattern.norm]

@[simp]
lemma Pattern.norm_pos (φ : Pattern ι) : 0 < φ.norm := by
  rw [norm_def]
  obtain ⟨X, L, hL⟩ := List.exists_cons_of_ne_nil φ.ne_nil
  rw [hL, List.map_cons, List.sum_cons]
  exact Nat.add_pos_left X.card_pos _

lemma Pattern.norm_ne_zero (φ : Pattern ι) : φ.norm ≠ 0 := φ.norm_pos.ne'

/-- Predicate identifying itemset patterns in $\mathcal{L}_I$ (`length = 1`). -/
def Pattern.isItemset (φ : Pattern ι) : Prop := φ.length = 1

lemma Pattern.isItemset_iff (φ : Pattern ι) : φ.isItemset ↔ φ.length = 1 := by
  rw [Pattern.isItemset]

/-- Predicate identifying multi-itemset sequences in $\mathcal{L}_S$ (`1 < length`). -/
def Pattern.isSequence (φ : Pattern ι) : Prop := 1 < φ.length

lemma Pattern.isSequence_iff (φ : Pattern ι) : φ.isSequence ↔ 1 < φ.length := by
  rw [Pattern.isSequence]

/-- Single-itemset pattern $\langle X \rangle$. -/
def Pattern.singleton (X : Itemset ι) : Pattern ι where
  toList := [X]
  ne_nil := List.cons_ne_nil _ _

@[simp]
lemma Pattern.toList_singleton (X : Itemset ι) : (Pattern.singleton X).toList = [X] := by
  rw [Pattern.singleton]

@[simp]
lemma Pattern.length_singleton (X : Itemset ι) : (Pattern.singleton X).length = 1 := by
  rw [Pattern.length_def, Pattern.toList_singleton, List.length_singleton]

@[simp]
lemma Pattern.norm_singleton (X : Itemset ι) : (Pattern.singleton X).norm = X.card := by
  simp [norm_def]

/-- Inductive list-level pattern generalization: `P` embeds strictly into `Q` with elementwise
itemset inclusion. -/
inductive PatternLeList {ι : Type*} : List (Itemset ι) → List (Itemset ι) → Prop
  | nil (Q : List (Itemset ι)) : PatternLeList [] Q
  | cons {X Y : Itemset ι} {P Q : List (Itemset ι)} :
      X ≤ Y → PatternLeList P Q → PatternLeList (X :: P) (Y :: Q)
  | skip {P : List (Itemset ι)} (Y : Itemset ι) {Q : List (Itemset ι)} :
      PatternLeList P Q → PatternLeList P (Y :: Q)

lemma patternLeList_length_le {ι : Type*} {P Q : List (Itemset ι)}
    (h : PatternLeList P Q) : P.length ≤ Q.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih]
  | skip _ _ ih => simp; omega

lemma patternLeList_refl {ι : Type*} : ∀ P : List (Itemset ι), PatternLeList P P
  | [] => .nil []
  | _ :: P => .cons le_rfl (patternLeList_refl P)

lemma patternLeList_trans {ι : Type*} {P Q R : List (Itemset ι)}
    (hPQ : PatternLeList P Q) (hQR : PatternLeList Q R) : PatternLeList P R := by
  induction hQR generalizing P with
  | nil =>
    cases hPQ
    exact .nil _
  | @cons Y Z Q' R' hYZ hQR' ih =>
    cases hPQ with
    | nil => exact .nil _
    | cons hXY hPQ' => exact .cons (hXY.trans hYZ) (ih hPQ')
    | skip _ hPQ' => exact .skip Z (ih hPQ')
  | @skip Q' Z R' hQR' ih =>
    exact .skip Z (ih hPQ)

lemma patternLeList_antisymm {ι : Type*} {P Q : List (Itemset ι)}
    (hPQ : PatternLeList P Q) (hQP : PatternLeList Q P) : P = Q := by
  induction hPQ with
  | nil Q' =>
    have hlen := patternLeList_length_le hQP
    simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
    exact hlen.symm
  | @cons X Y P' Q' hXY hPQ' ih =>
    cases hQP with
    | cons hYX hQP' => exact congrArg₂ (· :: ·) (le_antisymm hXY hYX) (ih hQP')
    | skip _ hQP' =>
      exfalso
      have h1 := patternLeList_length_le hPQ'
      have h2 := patternLeList_length_le hQP'
      simp only [List.length_cons] at h2
      omega
  | @skip P' _ Q' hPQ' =>
    exfalso
    have h1 := patternLeList_length_le hPQ'
    have h2 := patternLeList_length_le hQP
    simp only [List.length_cons] at h1 h2
    omega

lemma patternLeList_cons_iff {ι : Type*} {X Y : Itemset ι} {P Q : List (Itemset ι)} :
    PatternLeList (X :: P) (Y :: Q) ↔
      (X ≤ Y ∧ PatternLeList P Q) ∨ PatternLeList (X :: P) Q := by
  constructor
  · intro h
    cases h with
    | cons hXY hPQ => exact Or.inl ⟨hXY, hPQ⟩
    | skip _ h => exact Or.inr h
  · rintro (⟨hXY, hPQ⟩ | h)
    · exact .cons hXY hPQ
    · exact .skip Y h

lemma not_patternLeList_cons_nil {ι : Type*} (X : Itemset ι) (P : List (Itemset ι)) :
    ¬ PatternLeList (X :: P) [] := fun h ↦ by
  have hlen : (X :: P).length ≤ ([] : List (Itemset ι)).length := by
    cases h
  simp at hlen

instance instDecidablePatternLeList [DecidableEq ι] :
    ∀ (P Q : List (Itemset ι)), Decidable (PatternLeList P Q)
  | [], Q => isTrue (.nil Q)
  | X :: P, [] => isFalse (not_patternLeList_cons_nil X P)
  | X :: P, _Y :: Q =>
    let _inst₁ := instDecidablePatternLeList P Q
    let _inst₂ := instDecidablePatternLeList (X :: P) Q
    decidable_of_iff' _ patternLeList_cons_iff

instance instPartialOrderPattern : PartialOrder (Pattern ι) where
  le φ γ := PatternLeList φ.toList γ.toList
  le_refl φ := patternLeList_refl φ.toList
  le_trans _ _ _ := patternLeList_trans
  le_antisymm _ _ h₁ h₂ := Pattern.ext (patternLeList_antisymm h₁ h₂)

lemma Pattern.le_def (φ γ : Pattern ι) : (φ ≤ γ) = PatternLeList φ.toList γ.toList := rfl

instance instDecidableLEPattern [DecidableEq ι] :
    DecidableRel (· ≤ · : Pattern ι → Pattern ι → Prop) := fun φ γ ↦
  instDecidablePatternLeList φ.toList γ.toList

lemma Pattern.length_le_of_le {φ γ : Pattern ι} (h : φ ≤ γ) : φ.length ≤ γ.length := by
  rw [Pattern.length_def, Pattern.length_def]
  exact patternLeList_length_le h

lemma Pattern.norm_le_of_le {φ γ : Pattern ι} (h : φ ≤ γ) : φ.norm ≤ γ.norm := by
  rw [Pattern.norm_def, Pattern.norm_def]
  have aux : ∀ {P Q : List (Itemset ι)}, PatternLeList P Q →
      (P.map Itemset.card).sum ≤ (Q.map Itemset.card).sum := by
    intro P Q hpq
    induction hpq with
    | nil _ => simp
    | cons hXY _ ih =>
      simp only [List.map_cons, List.sum_cons, Itemset.card_def]
      exact Nat.add_le_add (Finset.card_le_card hXY) ih
    | skip Y _ ih =>
      simp only [List.map_cons, List.sum_cons]
      omega
  exact aux h

end Pattern

section Occurrence

variable {ι : Type*}

/-- An occurrence of pattern `φ` inside instance `γ`: a strictly increasing index sequence
$1 \le i_1 < \dots < i_{n'} \le n$ with $X'_j \subseteq X_{i_j}$ for all $j$. -/
@[ext]
structure Occurrence (φ γ : Pattern ι) where
  /-- Strictly increasing position map into `γ`. -/
  idx : Fin φ.length → Fin γ.length
  /-- Strict monotonicity of the position sequence. -/
  strictMono : StrictMono idx
  /-- Elementwise itemset inclusion at matched positions. -/
  subset : ∀ j : Fin φ.length, φ.toList[j] ≤ γ.toList[idx j]

instance instDecidableEqOccurrence {φ γ : Pattern ι} : DecidableEq (Occurrence φ γ) :=
  fun o₁ o₂ ↦ decidable_of_iff (o₁.idx = o₂.idx) Occurrence.ext_iff.symm

noncomputable instance instFintypeOccurrence {φ γ : Pattern ι} :
    Fintype (Occurrence φ γ) :=
  Fintype.ofInjective Occurrence.idx fun _ _ h ↦ Occurrence.ext h

private lemma patternLeList_of_index_map {ι : Type*} :
    ∀ {P Q : List (Itemset ι)} (idx : Fin P.length → Fin Q.length),
      StrictMono idx → (∀ j : Fin P.length, P[j] ≤ Q[idx j]) → PatternLeList P Q
  | [], Q, _, _, _ => .nil Q
  | _ :: _, [], idx, _, _ => absurd (idx ⟨0, by simp⟩).isLt (by simp)
  | X :: P, Y :: Q, idx, hmono, hsub => by
    rcases Nat.eq_zero_or_pos (idx 0 : ℕ) with hzero0 | hpos
    · have hzero : idx 0 = 0 := Fin.ext hzero0
      have hsucc_pos : ∀ j : Fin P.length, (0 : ℕ) < (idx j.succ : ℕ) := by
        intro j
        have := hmono (show (0 : Fin (X :: P).length) < j.succ from by
          change (0 : ℕ) < j.1 + 1; omega)
        rw [hzero] at this
        exact this
      let idx' : Fin P.length → Fin Q.length := fun j ↦
        ⟨(idx j.succ : ℕ) - 1, by
          have hlt := (idx j.succ).isLt
          have := hsucc_pos j
          simp only [List.length_cons] at hlt
          omega⟩
      refine .cons ?_ (patternLeList_of_index_map idx' (fun a b hab ↦ ?_) (fun j ↦ ?_))
      · simpa [hzero] using hsub 0
      · have ha := hsucc_pos a
        have hb := hsucc_pos b
        have hlt := hmono (Fin.succ_lt_succ_iff.2 hab)
        change (idx a.succ : ℕ) - 1 < (idx b.succ : ℕ) - 1
        omega
      · have hj := hsub j.succ
        have ha := hsucc_pos j
        have hidx : (idx j.succ : ℕ) = (idx' j : ℕ) + 1 := by
          change (idx j.succ : ℕ) = (idx j.succ : ℕ) - 1 + 1
          omega
        have hget : (Y :: Q)[idx j.succ] = Q[idx' j] := by
          simp [Fin.getElem_fin, hidx]
        simpa [hget] using hj
    · have hj_pos : ∀ j : Fin (X :: P).length, (0 : ℕ) < (idx j : ℕ) := by
        intro j
        by_cases hj0 : j = 0
        · simpa [hj0] using hpos
        · exact lt_trans hpos (hmono (Fin.pos_iff_ne_zero.2 hj0))
      let idx' : Fin (X :: P).length → Fin Q.length := fun j ↦
        ⟨(idx j : ℕ) - 1, by
          have hlt := (idx j).isLt
          have := hj_pos j
          simp only [List.length_cons] at hlt
          omega⟩
      refine .skip Y (patternLeList_of_index_map idx' (fun a b hab ↦ ?_) (fun j ↦ ?_))
      · have ha := hj_pos a
        have hb := hj_pos b
        have hlt := hmono hab
        change (idx a : ℕ) - 1 < (idx b : ℕ) - 1
        omega
      · have hj := hsub j
        have ha := hj_pos j
        have hidx : (idx j : ℕ) = (idx' j : ℕ) + 1 := by
          change (idx j : ℕ) = (idx j : ℕ) - 1 + 1
          omega
        have hget : (Y :: Q)[idx j] = Q[idx' j] := by
          simp [Fin.getElem_fin, hidx]
        simpa [hget] using hj

private lemma index_map_of_patternLeList {ι : Type*} :
    ∀ {P Q : List (Itemset ι)}, PatternLeList P Q →
      ∃ idx : Fin P.length → Fin Q.length, StrictMono idx ∧ ∀ j : Fin P.length, P[j] ≤ Q[idx j]
  | [], _, .nil _ => ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | X :: P, Y :: Q, .cons hXY hPQ => by
    obtain ⟨idx, hmono, hsub⟩ := index_map_of_patternLeList hPQ
    refine ⟨Fin.cons 0 (fun j ↦ (idx j).succ), ?_, ?_⟩
    · intro a b hab
      refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
      · refine Fin.cases (fun h ↦ by cases h) (fun b' _ ↦ by
          change (0 : ℕ) < (idx b' : ℕ) + 1; omega) b hab
      · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun b' h ↦ ?_) b hab
        exact Fin.succ_lt_succ_iff.2 (hmono (Fin.succ_lt_succ_iff.1 h))
    · intro j
      refine Fin.cases ?_ ?_ j
      · simpa using hXY
      · intro j'
        simpa using hsub j'
  | P, Y :: Q, .skip _ hPQ => by
    obtain ⟨idx, hmono, hsub⟩ := index_map_of_patternLeList hPQ
    refine ⟨fun j ↦ (idx j).succ, fun a b hab ↦ Fin.succ_lt_succ_iff.2 (hmono hab), fun j ↦ ?_⟩
    simpa using hsub j

/-- Equivalence between `φ ≤ γ` and existence of an occurrence embedding (`def:first_occ` /
Definition 1). -/
theorem Pattern.le_iff_nonempty_occurrence {φ γ : Pattern ι} :
    φ ≤ γ ↔ Nonempty (Occurrence φ γ) := by
  constructor
  · intro h
    rw [Pattern.le_def] at h
    obtain ⟨idx, hmono, hsub⟩ := index_map_of_patternLeList h
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · intro j
      exact (idx ⟨j.1, by rw [← Pattern.length_def]; exact j.2⟩).cast
        (Pattern.length_def γ).symm
    · intro a b hab
      exact hmono hab
    · intro j
      exact hsub ⟨j.1, by rw [← Pattern.length_def]; exact j.2⟩
  · rintro ⟨o⟩
    rw [Pattern.le_def]
    refine patternLeList_of_index_map
      (fun j ↦ (o.idx ⟨j.1, by rw [Pattern.length_def]; exact j.2⟩).cast (Pattern.length_def γ))
      (fun a b hab ↦ o.strictMono hab)
      (fun j ↦ o.subset ⟨j.1, by rw [Pattern.length_def]; exact j.2⟩)

/-- Lexicographic strict order on occurrences (`def:first_occ`). -/
@[expose] def Occurrence.lt {φ γ : Pattern ι} (o₁ o₂ : Occurrence φ γ) : Prop :=
  ∃ k : Fin φ.length, (∀ j : Fin φ.length, j < k → o₁.idx j = o₂.idx j) ∧ o₁.idx k < o₂.idx k

/-- Lexicographic non-strict order on occurrences. -/
@[expose] def Occurrence.le {φ γ : Pattern ι} (o₁ o₂ : Occurrence φ γ) : Prop :=
  o₁ = o₂ ∨ Occurrence.lt o₁ o₂

instance instDecidableLTOccurrence {φ γ : Pattern ι} :
    DecidableRel (Occurrence.lt : Occurrence φ γ → Occurrence φ γ → Prop) := fun o₁ o₂ ↦
  inferInstanceAs (Decidable (∃ k : Fin φ.length,
    (∀ j : Fin φ.length, j < k → o₁.idx j = o₂.idx j) ∧ o₁.idx k < o₂.idx k))

instance instDecidableLEOccurrence {φ γ : Pattern ι} :
    DecidableRel (Occurrence.le : Occurrence φ γ → Occurrence φ γ → Prop) := fun o₁ o₂ ↦
  inferInstanceAs (Decidable (o₁ = o₂ ∨ Occurrence.lt o₁ o₂))

lemma occurrence_lt_irrefl {φ γ : Pattern ι} (o : Occurrence φ γ) : ¬ Occurrence.lt o o := by
  rintro ⟨k, _, hk⟩
  exact lt_irrefl _ hk

lemma occurrence_lt_trans {φ γ : Pattern ι} {o₁ o₂ o₃ : Occurrence φ γ}
    (h₁₂ : Occurrence.lt o₁ o₂) (h₂₃ : Occurrence.lt o₂ o₃) : Occurrence.lt o₁ o₃ := by
  obtain ⟨k₁, hk₁_eq, hk₁_lt⟩ := h₁₂
  obtain ⟨k₂, hk₂_eq, hk₂_lt⟩ := h₂₃
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun j hj ↦ (hk₁_eq j hj).trans (hk₂_eq j (hj.trans hlt)), ?_⟩
    rw [← hk₂_eq k₁ hlt]
    exact hk₁_lt
  · exact ⟨k₁, fun j hj ↦ (hk₁_eq j hj).trans (hk₂_eq j hj), hk₁_lt.trans hk₂_lt⟩
  · refine ⟨k₂, fun j hj ↦ (hk₁_eq j (hj.trans hgt)).trans (hk₂_eq j hj), ?_⟩
    rw [hk₁_eq k₂ hgt]
    exact hk₂_lt

lemma occurrence_lt_or_eq_or_gt {φ γ : Pattern ι} (o₁ o₂ : Occurrence φ γ) :
    Occurrence.lt o₁ o₂ ∨ o₁ = o₂ ∨ Occurrence.lt o₂ o₁ := by
  by_cases heq : o₁.idx = o₂.idx
  · exact Or.inr (Or.inl (Occurrence.ext heq))
  · have hne : ∃ k : Fin φ.length, o₁.idx k ≠ o₂.idx k := by
      by_contra h
      push Not at h
      exact heq (funext h)
    let S : Finset (Fin φ.length) := Finset.univ.filter fun k ↦ o₁.idx k ≠ o₂.idx k
    have hS : S.Nonempty := by
      obtain ⟨k, hk⟩ := hne
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
    let k := S.min' hS
    have hk_ne : o₁.idx k ≠ o₂.idx k := (Finset.mem_filter.1 (S.min'_mem hS)).2
    have hk_min : ∀ j : Fin φ.length, j < k → o₁.idx j = o₂.idx j := by
      intro j hj
      by_contra hjne
      have hjmem : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjne⟩
      exact absurd (S.min'_le j hjmem) (not_le.2 hj)
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Or.inl ⟨k, hk_min, hlt⟩
    · exact Or.inr (Or.inr ⟨k, fun j hj ↦ (hk_min j hj).symm, hgt⟩)

instance instLinearOrderOccurrence {φ γ : Pattern ι} :
    LinearOrder (Occurrence φ γ) where
  le := Occurrence.le
  lt := Occurrence.lt
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (occurrence_lt_trans hab hbc)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · exact occurrence_lt_irrefl _ h
      · exact occurrence_lt_irrefl a (occurrence_lt_trans h hba)
    · rintro ⟨rfl | hab, hnot⟩
      · exfalso
        exact hnot (Or.inl rfl)
      · exact hab
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact absurd (occurrence_lt_trans hab hba) (occurrence_lt_irrefl a)
  le_total a b := by
    rcases occurrence_lt_or_eq_or_gt a b with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  toDecidableLE := instDecidableLEOccurrence
  toDecidableLT := instDecidableLTOccurrence
  toDecidableEq := instDecidableEqOccurrence

lemma Occurrence.lt_def {φ γ : Pattern ι} (o₁ o₂ : Occurrence φ γ) :
    (o₁ < o₂) = Occurrence.lt o₁ o₂ := rfl

/-- Canonical first occurrence of `φ` in `γ` (`def:first_occ`): the lexicographically smallest
occurrence whenever `φ ≤ γ`. -/
noncomputable def firstOccurrence (φ γ : Pattern ι) (h : φ ≤ γ) :
    Occurrence φ γ :=
  have : Nonempty (Occurrence φ γ) := Pattern.le_iff_nonempty_occurrence.1 h
  (Finset.univ : Finset (Occurrence φ γ)).min' Finset.univ_nonempty

lemma firstOccurrence_le {φ γ : Pattern ι} (h : φ ≤ γ)
    (o : Occurrence φ γ) : firstOccurrence φ γ h ≤ o := by
  rw [firstOccurrence]
  exact Finset.min'_le _ o (Finset.mem_univ o)

lemma eq_firstOccurrence_of_le {φ γ : Pattern ι} (h : φ ≤ γ)
    {o : Occurrence φ γ} (ho : ∀ o' : Occurrence φ γ, o ≤ o') :
    o = firstOccurrence φ γ h :=
  le_antisymm (ho _) (firstOccurrence_le h o)

end Occurrence

section Subpatterns

variable {ι : Type*} [DecidableEq ι]

private def listSubpatterns :
    List (Itemset ι) → Finset (List (Itemset ι))
  | [] => {[]}
  | X :: L =>
    let rest := listSubpatterns L
    rest ∪ X.subItemsets.biUnion fun Y ↦ rest.image (Y :: ·)

private lemma mem_listSubpatterns_iff :
    ∀ (L P : List (Itemset ι)), P ∈ listSubpatterns L ↔ PatternLeList P L
  | [], P => by
    simp only [listSubpatterns, Finset.mem_singleton]
    constructor
    · rintro rfl; exact .nil []
    · intro h
      cases h
      rfl
  | X :: L, P => by
    simp only [listSubpatterns, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Itemset.mem_subItemsets_iff]
    constructor
    · rintro (hP | ⟨Y, hYX, P', hP', rfl⟩)
      · exact .skip X ((mem_listSubpatterns_iff L P).1 hP)
      · exact .cons hYX ((mem_listSubpatterns_iff L P').1 hP')
    · intro h
      cases h with
      | nil =>
        left
        exact (mem_listSubpatterns_iff L []).2 (.nil L)
      | @cons Y _ P' _ hYX hP' =>
        right
        exact ⟨Y, hYX, P', (mem_listSubpatterns_iff L P').2 hP', rfl⟩
      | skip _ hP =>
        left
        exact (mem_listSubpatterns_iff L P).2 hP

/-- Finite set of all generalized patterns `φ ≤ γ` of an instance `γ`. -/
def subpatterns (γ : Pattern ι) : Finset (Pattern ι) :=
  ((listSubpatterns γ.toList).erase []).attach.image fun P ↦
    ⟨P.1, (Finset.mem_erase.1 P.2).1⟩

@[simp]
theorem mem_subpatterns_iff {φ γ : Pattern ι} : φ ∈ subpatterns γ ↔ φ ≤ γ := by
  rw [subpatterns]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_erase, mem_listSubpatterns_iff]
  constructor
  · rintro ⟨P, ⟨_, hP⟩, hφ⟩
    rw [Pattern.le_def, ← hφ]
    exact hP
  · intro h
    rw [Pattern.le_def] at h
    exact ⟨φ.toList, ⟨φ.ne_nil, h⟩, rfl⟩

/-- Finite set of all generalized patterns `φ ≤ γ` having exact norm `ℓ`. -/
def subpatternsOfNorm (γ : Pattern ι) (ℓ : ℕ) : Finset (Pattern ι) :=
  (subpatterns γ).filter fun φ ↦ φ.norm = ℓ

@[simp]
theorem mem_subpatternsOfNorm_iff {φ γ : Pattern ι} {ℓ : ℕ} :
    φ ∈ subpatternsOfNorm γ ℓ ↔ φ ≤ γ ∧ φ.norm = ℓ := by
  simp [subpatternsOfNorm]

end Subpatterns

section ExampleTwo

/-- Example from `tex/contribution.tex:146-148`: $\varphi = \langle \{A\}\{C\} \rangle$ has
two occurrences $\langle 0, 1\rangle$ and $\langle 0, 2\rangle$ inside
$\gamma_2 = \langle \{A,B,C\}\{C\}\{A,C\}\rangle$, with $\langle 0, 1\rangle$ as its
first occurrence. -/
theorem example_firstOccurrence_seq :
    let X_A : Itemset (Fin 3) := ⟨{0}, by simp⟩
    let X_C : Itemset (Fin 3) := ⟨{2}, by simp⟩
    let X_ABC : Itemset (Fin 3) := ⟨{0, 1, 2}, by simp⟩
    let X_AC : Itemset (Fin 3) := ⟨{0, 2}, by simp⟩
    let φ : Pattern (Fin 3) := ⟨[X_A, X_C], by simp⟩
    let γ₂ : Pattern (Fin 3) := ⟨[X_ABC, X_C, X_AC], by simp⟩
    let o₁ : Occurrence φ γ₂ :=
      ⟨fun j ↦ ⟨j.1, by
        have hj : j.1 < 2 := by simpa [φ, Pattern.length_def] using j.isLt
        simp only [γ₂, Pattern.length_def, List.length_cons, List.length_nil]
        omega⟩,
        fun _ _ hab ↦ hab,
        fun j ↦ by
          have hj : j.1 < 2 := by simpa [φ, Pattern.length_def] using j.isLt
          rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h0 | h1
          · simp [φ, γ₂, h0, X_A, X_ABC]
          · simp [φ, γ₂, h1, X_C]⟩
    let o₂ : Occurrence φ γ₂ :=
      ⟨fun j ↦ ⟨2 * j.1, by
        have hj : j.1 < 2 := by simpa [φ, Pattern.length_def] using j.isLt
        simp only [γ₂, Pattern.length_def, List.length_cons, List.length_nil]
        omega⟩,
        fun a b hab ↦ by
          change 2 * a.1 < 2 * b.1
          exact Nat.mul_lt_mul_of_pos_left hab (by decide),
        fun j ↦ by
          have hj : j.1 < 2 := by simpa [φ, Pattern.length_def] using j.isLt
          rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h0 | h1
          · simp [φ, γ₂, h0, X_A, X_ABC]
          · simp [φ, γ₂, h1, X_C, X_AC]⟩
    φ ≤ γ₂ ∧ o₁ < o₂ ∧ (∀ h : φ ≤ γ₂, firstOccurrence φ γ₂ h = o₁) := by
  intro X_A X_C X_ABC X_AC φ γ₂ o₁ o₂
  have hle : φ ≤ γ₂ := Pattern.le_iff_nonempty_occurrence.2 ⟨o₁⟩
  refine ⟨hle, ?_, fun h ↦ ?_⟩
  · rw [Occurrence.lt_def]
    refine ⟨⟨1, by simp [φ, Pattern.length_def]⟩, fun j hj ↦ ?_, by decide⟩
    have hj0 : j.1 = 0 := by
      change j.1 < 1 at hj
      omega
    exact Fin.ext (by change j.1 = 2 * j.1; omega)
  · symm
    refine eq_firstOccurrence_of_le h fun o ↦ ?_
    have ho0 : (o.idx ⟨0, by simp [φ, Pattern.length_def]⟩ : ℕ) = 0 := by
      have h0 := o.subset ⟨0, by simp [φ, Pattern.length_def]⟩
      have hlt : (o.idx ⟨0, by simp [φ, Pattern.length_def]⟩ : ℕ) < 3 := by
        simpa [γ₂, Pattern.length_def] using (o.idx ⟨0, by simp [φ, Pattern.length_def]⟩).isLt
      rcases (by omega : (o.idx ⟨0, by simp [φ, Pattern.length_def]⟩ : ℕ) = 0 ∨
          (o.idx ⟨0, by simp [φ, Pattern.length_def]⟩ : ℕ) = 1 ∨
          (o.idx ⟨0, by simp [φ, Pattern.length_def]⟩ : ℕ) = 2) with hidx | hidx | hidx
      · exact hidx
      · exfalso
        have hmem : (0 : Fin 3) ∈ γ₂.toList[o.idx ⟨0, by simp [φ, Pattern.length_def]⟩].support :=
          h0 (by simp [φ, X_A])
        simp [γ₂, hidx, X_C] at hmem
      · exfalso
        have hmono := o.strictMono (show (⟨0, by simp [φ, Pattern.length_def]⟩ : Fin φ.length) <
          ⟨1, by simp [φ, Pattern.length_def]⟩ by decide)
        have h1lt : (o.idx ⟨1, by simp [φ, Pattern.length_def]⟩ : ℕ) < 3 := by
          simpa [γ₂, Pattern.length_def] using (o.idx ⟨1, by simp [φ, Pattern.length_def]⟩).isLt
        change (o.idx ⟨0, _⟩ : ℕ) < (o.idx ⟨1, _⟩ : ℕ) at hmono
        omega
    have ho1 : 1 ≤ (o.idx ⟨1, by simp [φ, Pattern.length_def]⟩ : ℕ) := by
      have hmono := o.strictMono (show (⟨0, by simp [φ, Pattern.length_def]⟩ : Fin φ.length) <
        ⟨1, by simp [φ, Pattern.length_def]⟩ by decide)
      change (o.idx ⟨0, _⟩ : ℕ) < (o.idx ⟨1, _⟩ : ℕ) at hmono
      omega
    by_cases h1 : (o.idx ⟨1, by simp [φ, Pattern.length_def]⟩ : ℕ) = 1
    · left
      ext j
      have hj2 : j.1 < 2 := by simpa [φ, Pattern.length_def] using j.isLt
      rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
      · have hjeq : j = ⟨0, by simp [φ, Pattern.length_def]⟩ := Fin.ext hj0
        rw [hjeq]
        simpa [o₁] using ho0.symm
      · have hjeq : j = ⟨1, by simp [φ, Pattern.length_def]⟩ := Fin.ext hj1
        rw [hjeq]
        simpa [o₁] using h1.symm
    · right
      refine ⟨⟨1, by simp [φ, Pattern.length_def]⟩, fun j hj ↦ ?_, ?_⟩
      · have hj0 : j.1 = 0 := by
          change j.1 < 1 at hj
          omega
        have hjeq : j = ⟨0, by simp [φ, Pattern.length_def]⟩ := Fin.ext hj0
        rw [hjeq]
        exact Fin.ext (by simpa [o₁] using ho0.symm)
      · change 1 < (o.idx ⟨1, by simp [φ, Pattern.length_def]⟩ : ℕ)
        omega

end ExampleTwo

end Papers.arxiv_2411_00074
