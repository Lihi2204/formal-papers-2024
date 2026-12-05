module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, "A Hopf algebra
   generalization of the symmetric functions in partially commutative variables",
   arXiv:2412.11013, https://arxiv.org/abs/2412.11013. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2412_11013.PSentences
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.Partitions

/-!
# Colored Semistandard Young Tableaux and Colored Kostka Triangularity

Formalization of colored diagrams, colored semistandard Young tableaux (`CSSYT`), bottom-to-top
left-to-right reading order, sentence types, colored Kostka numbers `\mathcal{K}_{P, J}`,
upper-unitriangularity of the colored Kostka matrix, and the unary alphabet correspondence in Lean
under standard Lean axioms, following Spencer Daugherty's paper *A Hopf algebra generalization of
the symmetric functions in partially commutative variables* (`arXiv:2412.11013v1`, Section 5).

## Main declarations

- **Colored diagrams & CSSYT**: `PSentence.diagram`, `PSentence.map_size_toSentence_eq_sort_parts`,
  `PSentence.mem_diagram_iff`, `PSentence.diagram_rowLen`, `PSentence.diagram_colLen`,
  `PSentence.diagram_card`, `PSentence.colorAt`, `PSentence.colorAt_of_mem`, `CSSYT`.
- **Reading order & sentence type**: `CSSYT.row_ge_of_col_lt`, `CSSYT.row_eq_of_col_eq`,
  `readingLE`, `wordAtEntry`, `wordAtEntry_eq_readingOrder`, `length_wordAtEntry`,
  `cssytHasType`, `cssytHasTypeEquivBounded`, `coloredKostka`, `coloredKostka_eq_natCard`,
  `size_eq_of_cssytHasType`, `size_eq_of_coloredKostka_ne_zero`.
- **Upper-unitriangularity**: `coloredKostka_self`, `dominates_of_coloredKostka_ne_zero`,
  `eq_of_wlPartition_eq_of_coloredKostka_ne_zero`, `psentKey`, `psentSubtypeLinearOrder`,
  `coloredKostkaMatrix`, `isUpperTriangular_coloredKostkaMatrix`, `coloredKostkaMatrix_diag`,
  `det_coloredKostkaMatrix`, `coloredKostkaMatrix_mul_inv`, `inv_mul_coloredKostkaMatrix`.
- **Unary alphabet correspondence**: `cssytHasTypeEquivContent`, `coloredKostka_eq_kostkaNumber`.

## Source correspondence

- Section 5: colored diagrams, `CSSYT`, reading order and type,
  colored Kostka numbers, upper-unitriangularity of the colored Kostka matrix, and unary-alphabet
  reduction to classical Kostka numbers.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

/-! ### Colored Diagrams and Colored Semistandard Young Tableaux -/

section ColoredDiagram

variable {A : Type*} [LinearOrder A]

namespace PSentence

/-- The Young diagram associated with a p-sentence `P`, built from its word-length partition
`P.wlPartition`. -/
def diagram (P : PSentence A) : YoungDiagram :=
  YoungDiagram.ofPartition P.wlPartition

theorem diagram_def (P : PSentence A) :
    P.diagram = YoungDiagram.ofPartition P.wlPartition := rfl

/-- Because the words of a p-sentence `P` are weakly decreasing in graded lexicographic order,
their sizes are already sorted in weakly decreasing order and coincide with
`P.wlPartition.parts.sort (· ≥ ·)`. -/
theorem map_size_toSentence_eq_sort_parts (P : PSentence A) :
    P.toSentence.map NonemptyWord.size = P.wlPartition.parts.sort (· ≥ ·) := by
  have hpair : (P.toSentence.map NonemptyWord.size).Pairwise (· ≥ ·) :=
    P.sorted.map NonemptyWord.size fun _ _ h ↦ NonemptyWord.size_le_of_le h
  have hperm : (P.toSentence.map NonemptyWord.size).Perm (P.wlPartition.parts.sort (· ≥ ·)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, wlPartition_parts]
  exact hperm.eq_of_pairwise' hpair (Multiset.pairwise_sort _ _)

/-- The `r`-th row length of `P.diagram` equals the `r`-th word length in `P.toSentence`, padded
by `0`. -/
@[simp, grind =]
theorem diagram_rowLen (P : PSentence A) (r : ℕ) :
    P.diagram.rowLen r = (P.toSentence.map NonemptyWord.size).getD r 0 := by
  rw [diagram, YoungDiagram.rowLen_ofPartition, map_size_toSentence_eq_sort_parts]

theorem diagram_rowLen_of_lt (P : PSentence A) {r : ℕ} (hr : r < P.length) :
    P.diagram.rowLen r = (P.toSentence[r]'(Sentence.length_eq_list_length _ ▸ hr)).size := by
  have hr' : r < (P.toSentence.map NonemptyWord.size).length := by
    simpa [length_def] using hr
  rw [diagram_rowLen, List.getD_eq_getElem _ _ hr', List.getElem_map]

theorem diagram_rowLen_of_ge (P : PSentence A) {r : ℕ} (hr : P.length ≤ r) :
    P.diagram.rowLen r = 0 := by
  have hr' : (P.toSentence.map NonemptyWord.size).length ≤ r := by
    simpa [length_def] using hr
  rw [diagram_rowLen, List.getD_eq_default _ _ hr']

/-- The number of rows of `P.diagram` equals `P.length`. -/
@[simp, grind =]
theorem diagram_colLen_zero (P : PSentence A) : P.diagram.colLen 0 = P.length := by
  rw [diagram, YoungDiagram.colLen_zero_ofPartition, wlPartition_parts, Multiset.coe_card,
    List.length_map, length_def, Sentence.length_eq_list_length]

/-- The length of column `c` of `P.diagram` counts the words in `P` of size strictly greater
than `c`. -/
theorem diagram_colLen (P : PSentence A) (c : ℕ) :
    P.diagram.colLen c = (P.toSentence.filter fun w ↦ c < w.size).length := by
  rw [diagram, YoungDiagram.colLen_ofPartition, wlPartition_parts, Multiset.filter_coe,
    Multiset.coe_card, List.filter_map, List.length_map]
  simp only [Function.comp_def]

/-- The number of cells of `P.diagram` equals `P.size`. -/
@[simp, grind =]
theorem diagram_card (P : PSentence A) : P.diagram.card = P.size := by
  rw [diagram, YoungDiagram.card_ofPartition]

theorem mem_diagram_iff_lt_getD (P : PSentence A) {r c : ℕ} :
    (r, c) ∈ P.diagram ↔ c < (P.toSentence.map NonemptyWord.size).getD r 0 := by
  rw [YoungDiagram.mem_iff_lt_rowLen, diagram_rowLen]

/-- Membership of `(r, c)` in `P.diagram`: `r < P.length` and `c` is smaller than the length of
the `r`-th word of `P`. -/
theorem mem_diagram_iff (P : PSentence A) {r c : ℕ} :
    (r, c) ∈ P.diagram ↔
      ∃ hr : r < P.length,
        c < (P.toSentence[r]'(Sentence.length_eq_list_length _ ▸ hr)).size := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · intro hc
    by_cases hr : r < P.length
    · exact ⟨hr, by rwa [diagram_rowLen_of_lt P hr] at hc⟩
    · have h0 := diagram_rowLen_of_ge P (Nat.le_of_not_lt hr)
      omega
  · rintro ⟨hr, hc⟩
    rwa [diagram_rowLen_of_lt P hr]

/-- The optional color at cell `(r, c)` of `P.diagram`, returning `some a` on cells of
`P.diagram` and `none` outside. -/
def colorAt (P : PSentence A) (r c : ℕ) : Option A :=
  P.toSentence[r]?.bind fun w ↦ w.val[c]?

theorem colorAt_def (P : PSentence A) (r c : ℕ) :
    P.colorAt r c = P.toSentence[r]?.bind fun w ↦ w.val[c]? := rfl

/-- The color at a cell `(r, c) ∈ P.diagram`. -/
def colorAt_of_mem (P : PSentence A) {r c : ℕ} (h : (r, c) ∈ P.diagram) : A :=
  have hm := P.mem_diagram_iff.mp h
  (P.toSentence[r]'(Sentence.length_eq_list_length _ ▸ hm.1)).val[c]'hm.2

@[simp]
theorem colorAt_eq_some (P : PSentence A) {r c : ℕ} (h : (r, c) ∈ P.diagram) :
    P.colorAt r c = some (P.colorAt_of_mem h) := by
  have hm := P.mem_diagram_iff.mp h
  have hr : r < List.length P.toSentence := Sentence.length_eq_list_length _ ▸ hm.1
  have hc : c < (P.toSentence[r]'hr).val.length := hm.2
  simp [colorAt, colorAt_of_mem, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hc]
  rfl

@[simp]
theorem colorAt_eq_none (P : PSentence A) {r c : ℕ} (h : (r, c) ∉ P.diagram) :
    P.colorAt r c = none := by
  by_cases hr : r < P.length
  · have hr' : r < P.toSentence.length := hr
    have hc : (P.toSentence[r]'hr').val.length ≤ c := by
      by_contra hlt
      exact h (P.mem_diagram_iff.mpr ⟨hr, Nat.lt_of_not_le hlt⟩)
    simp [colorAt, List.getElem?_eq_getElem hr', List.getElem?_eq_none hc]
  · have hr' : P.toSentence.length ≤ r := Nat.le_of_not_lt hr
    simp [colorAt, List.getElem?_eq_none hr']

theorem colorAt_eq_ite (P : PSentence A) (r c : ℕ) :
    P.colorAt r c = if h : (r, c) ∈ P.diagram then some (P.colorAt_of_mem h) else none := by
  split_ifs with h
  · exact colorAt_eq_some P h
  · exact colorAt_eq_none P h

theorem colorAt_isSome_iff (P : PSentence A) {r c : ℕ} :
    (P.colorAt r c).isSome ↔ (r, c) ∈ P.diagram := by
  rw [colorAt_eq_ite]
  split_ifs with h <;> simp [h]

theorem word_eq_ofFn_colorAt_of_mem (P : PSentence A) {r : ℕ} (hr : r < P.length) :
    (P.toSentence[r]'(Sentence.length_eq_list_length _ ▸ hr)).val =
      List.ofFn fun c : Fin (P.diagram.rowLen r) ↦
        P.colorAt_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr c.2) := by
  have hlen :
      (P.toSentence[r]'(Sentence.length_eq_list_length _ ▸ hr)).val.length =
        P.diagram.rowLen r := by
    rw [diagram_rowLen_of_lt P hr]; rfl
  refine List.ext_getElem (by simp [hlen]) fun i _ _ ↦ ?_
  simp only [List.getElem_ofFn, colorAt_of_mem]
  rfl

end PSentence

end ColoredDiagram

/-- A colored semistandard Young tableau (CSSYT) of shape `P` is a semistandard Young tableau of
shape `P.diagram`. -/
abbrev CSSYT (A : Type*) [LinearOrder A] (P : PSentence A) : Type :=
  SemistandardYoungTableau P.diagram

/-! ### Reading Order, Entry Words, and Sentence Type -/

section ReadingOrder

/-- Bottom-to-top, left-to-right reading order on cells `(r, c) : ℕ × ℕ`:
descending in row `r`, then ascending in column `c`. -/
def readingLE (p q : ℕ × ℕ) : Prop :=
  q.1 < p.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

theorem readingLE_iff_toLex (p q : ℕ × ℕ) :
    readingLE p q ↔
      toLex (OrderDual.toDual p.1, p.2) ≤ toLex (OrderDual.toDual q.1, q.2) := by
  simp [readingLE, Prod.Lex.toLex_le_toLex]

instance instDecidableRelReadingLE : DecidableRel readingLE := fun p q ↦
  inferInstanceAs (Decidable (q.1 < p.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)))

instance instIsTransReadingLE : IsTrans (ℕ × ℕ) readingLE where
  trans _ _ _ h1 h2 := (readingLE_iff_toLex _ _).mpr <|
    le_trans ((readingLE_iff_toLex _ _).mp h1) ((readingLE_iff_toLex _ _).mp h2)

instance instAntisymmReadingLE : Std.Antisymm readingLE where
  antisymm p q h1 h2 := by
    have h := le_antisymm ((readingLE_iff_toLex p q).mp h1) ((readingLE_iff_toLex q p).mp h2)
    have h1' := congrArg (fun x ↦ OrderDual.ofDual (ofLex x).1) h
    have h2' := congrArg (fun x ↦ (ofLex x).2) h
    exact Prod.ext h1' h2'

instance instTotalReadingLE : Std.Total readingLE where
  total p q := by
    simpa only [← readingLE_iff_toLex] using
      le_total (toLex (OrderDual.toDual p.1, p.2)) (toLex (OrderDual.toDual q.1, q.2))

variable {A : Type*} [LinearOrder A]

namespace CSSYT

/-- Key reading-order lemma: in a semistandard Young tableau, equal entries occurring in strictly
increasing columns must lie in weakly decreasing rows. -/
theorem row_ge_of_col_lt {P : PSentence A} (T : CSSYT A P) {r₁ c₁ r₂ c₂ i : ℕ}
    (_ : (r₁, c₁) ∈ P.diagram) (h₂ : (r₂, c₂) ∈ P.diagram)
    (e₁ : T r₁ c₁ = i) (e₂ : T r₂ c₂ = i) (hc : c₁ < c₂) : r₂ ≤ r₁ := by
  by_contra hlt
  have hr : r₁ < r₂ := Nat.lt_of_not_ge hlt
  have hmem : (r₂, c₁) ∈ P.diagram := P.diagram.up_left_mem le_rfl hc.le h₂
  have hcol : T r₁ c₁ < T r₂ c₁ := T.col_strict hr hmem
  have hrow : T r₂ c₁ ≤ T r₂ c₂ := T.row_weak hc h₂
  omega

/-- Each column of a semistandard Young tableau contains at most one occurrence of a given entry
`i`. -/
theorem row_eq_of_col_eq {P : PSentence A} (T : CSSYT A P) {r₁ r₂ c i : ℕ}
    (h₁ : (r₁, c) ∈ P.diagram) (h₂ : (r₂, c) ∈ P.diagram)
    (e₁ : T r₁ c = i) (e₂ : T r₂ c = i) : r₁ = r₂ := by
  rcases Nat.lt_trichotomy r₁ r₂ with h | rfl | h
  · have hc := T.col_strict h h₂; omega
  · rfl
  · have hc := T.col_strict h h₁; omega

end CSSYT

private lemma list_range_find?_col {P : PSentence A} (T : CSSYT A P) (i c r : ℕ) :
    (List.range (P.diagram.colLen c)).find? (fun k ↦ decide (T k c = i)) = some r ↔
      r < P.diagram.colLen c ∧ T r c = i := by
  constructor
  · intro h
    rw [List.find?_eq_some_iff_append] at h
    rcases h with ⟨hdec, _, _, hsplit, _⟩
    have hmem : r ∈ List.range (P.diagram.colLen c) := by
      rw [hsplit]; simp
    exact ⟨List.mem_range.mp hmem, of_decide_eq_true hdec⟩
  · rintro ⟨hr, hT⟩
    rw [List.find?_eq_some_iff_append]
    refine ⟨decide_eq_true hT, List.range r,
      (List.range (P.diagram.colLen c)).drop (r + 1), ?_, ?_⟩
    · have htake : List.range r = (List.range (P.diagram.colLen c)).take r := by
        rw [List.take_range, min_eq_left hr.le]
      have hdrop : (List.range (P.diagram.colLen c)).drop r =
          r :: (List.range (P.diagram.colLen c)).drop (r + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hr)]
        simp
      rw [htake, ← hdrop, List.take_append_drop]
    · intro k hk
      rw [List.mem_range] at hk
      have hne : k ≠ r := hk.ne
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      intro hkT
      exact hne (CSSYT.row_eq_of_col_eq T
        (YoungDiagram.mem_iff_lt_colLen.mpr (hk.trans hr))
        (YoungDiagram.mem_iff_lt_colLen.mpr hr) hkT hT)

private def cellsAtEntry (P : PSentence A) (T : CSSYT A P)
    (i : ℕ) : List (ℕ × ℕ) :=
  (List.range (P.diagram.rowLen 0)).filterMap fun c ↦
    ((List.range (P.diagram.colLen c)).find? fun r ↦ decide (T r c = i)).map fun r ↦ (r, c)

private lemma mem_cellsAtEntry_iff {P : PSentence A} {T : CSSYT A P} {i : ℕ} {rc : ℕ × ℕ} :
    rc ∈ cellsAtEntry P T i ↔ rc ∈ P.diagram ∧ T rc.1 rc.2 = i := by
  rcases rc with ⟨r, c⟩
  simp only [cellsAtEntry, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨c', _, r', hfind, rfl, rfl⟩
    have hrc := (list_range_find?_col T i c' r').mp hfind
    exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr hrc.1, hrc.2⟩
  · rintro ⟨hmem, hT⟩
    have hc0 : c < P.diagram.rowLen 0 :=
      lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hmem)
        (P.diagram.rowLen_anti 0 r (Nat.zero_le _))
    have hr : r < P.diagram.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem
    exact ⟨c, hc0, r, (list_range_find?_col T i c r).mpr ⟨hr, hT⟩, rfl, rfl⟩

private lemma filterMap_pairwise_col_lt (P : PSentence A) (T : CSSYT A P) (i : ℕ) :
    ∀ l : List ℕ, l.Pairwise (· < ·) →
      (l.filterMap fun c ↦
        ((List.range (P.diagram.colLen c)).find? fun r ↦ decide (T r c = i)).map
          fun r ↦ (r, c)).Pairwise (fun p q ↦ p.2 < q.2)
  | [], _ => List.Pairwise.nil
  | c :: cs, hpair => by
    rw [List.pairwise_cons] at hpair
    have ih := filterMap_pairwise_col_lt P T i cs hpair.2
    rw [List.filterMap_cons]
    cases hf : ((List.range (P.diagram.colLen c)).find? fun r ↦ decide (T r c = i)).map
        (fun r ↦ (r, c)) with
    | none => exact ih
    | some p =>
      rw [List.pairwise_cons]
      refine ⟨fun q hq ↦ ?_, ih⟩
      rw [List.mem_filterMap] at hq
      rcases hq with ⟨c', hc', hfc'⟩
      have hcc' : c < c' := hpair.1 c' hc'
      have hp2 : p.2 = c := by
        rcases Option.map_eq_some_iff.mp hf with ⟨r, _, rfl⟩; rfl
      have hq2 : q.2 = c' := by
        rcases Option.map_eq_some_iff.mp hfc' with ⟨r', _, rfl⟩; rfl
      rw [hp2, hq2]
      exact hcc'

private lemma cellsAtEntry_pairwise_col_lt {P : PSentence A} (T : CSSYT A P) (i : ℕ) :
    (cellsAtEntry P T i).Pairwise (fun p q ↦ p.2 < q.2) :=
  filterMap_pairwise_col_lt P T i (List.range (P.diagram.rowLen 0)) List.pairwise_lt_range

private lemma cellsAtEntry_eq_sort {P : PSentence A} (T : CSSYT A P) (i : ℕ) :
    cellsAtEntry P T i =
      (P.diagram.cells.filter fun rc ↦ T rc.1 rc.2 = i).sort readingLE := by
  have hcol := cellsAtEntry_pairwise_col_lt T i
  have hnodup : (cellsAtEntry P T i).Nodup :=
    hcol.imp fun {p q} h (heq : p = q) ↦ lt_irrefl p.2 (heq ▸ h)
  have hpair : (cellsAtEntry P T i).Pairwise readingLE := by
    refine List.Pairwise.imp_of_mem ?_ hcol
    intro p q hp hq hpq
    rw [mem_cellsAtEntry_iff] at hp hq
    have hrow : q.1 ≤ p.1 := CSSYT.row_ge_of_col_lt T hp.1 hq.1 hp.2 hq.2 hpq
    rcases eq_or_lt_of_le hrow with heq | hlt
    · exact Or.inr ⟨heq.symm, hpq.le⟩
    · exact Or.inl hlt
  have hperm : (cellsAtEntry P T i).Perm
      ((P.diagram.cells.filter fun rc ↦ T rc.1 rc.2 = i).sort readingLE) := by
    rw [List.perm_ext_iff_of_nodup hnodup (Finset.sort_nodup _ _)]
    intro rc
    rw [mem_cellsAtEntry_iff, Finset.mem_sort, Finset.mem_filter, YoungDiagram.mem_cells]
  exact hperm.eq_of_pairwise' hpair (Finset.pairwise_sort _ _)

/-- The word read from a CSSYT `T` at entry `i`, traversing columns
`0, 1, ..., P.diagram.rowLen 0 - 1` and collecting the color of the unique cell in column `c`
carrying `i` (if any). -/
def wordAtEntry (P : PSentence A) (T : CSSYT A P) (i : ℕ) : List A :=
  (List.range (P.diagram.rowLen 0)).filterMap fun c ↦
    ((List.range (P.diagram.colLen c)).find? fun r ↦ decide (T r c = i)).bind
      fun r ↦ P.colorAt r c

theorem wordAtEntry_eq (P : PSentence A) (T : CSSYT A P) (i : ℕ) :
    wordAtEntry P T i =
      (List.range ((P.toSentence.map NonemptyWord.size).getD 0 0)).filterMap fun c ↦
        ((List.range (P.toSentence.filter fun w ↦ c < w.size).length).find?
          fun r ↦ decide (T r c = i)).bind fun r ↦ P.colorAt r c := by
  simp only [wordAtEntry, PSentence.diagram_rowLen, PSentence.diagram_colLen]

private lemma wordAtEntry_eq_cellsAtEntry_filterMap (P : PSentence A) (T : CSSYT A P) (i : ℕ) :
    wordAtEntry P T i = (cellsAtEntry P T i).filterMap fun rc ↦ P.colorAt rc.1 rc.2 := by
  rw [wordAtEntry, cellsAtEntry]
  induction (List.range (P.diagram.rowLen 0)) with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.filterMap_cons]
    cases hf : (List.range (P.diagram.colLen c)).find? (fun r ↦ decide (T r c = i)) with
    | none => simp [ih]
    | some r =>
      have hrc := (list_range_find?_col T i c r).mp hf
      have hmem : (r, c) ∈ P.diagram := YoungDiagram.mem_iff_lt_colLen.mpr hrc.1
      simp [P.colorAt_eq_some hmem, ih]

/-- `wordAtEntry` coincides with the bottom-to-top, left-to-right reading order over all cells of
`P.diagram` carrying entry `i`. -/
theorem wordAtEntry_eq_readingOrder (P : PSentence A) (T : CSSYT A P) (i : ℕ) :
    wordAtEntry P T i =
      ((P.diagram.cells.filter fun rc ↦ T rc.1 rc.2 = i).sort readingLE).filterMap
        fun rc ↦ P.colorAt rc.1 rc.2 := by
  rw [wordAtEntry_eq_cellsAtEntry_filterMap, cellsAtEntry_eq_sort]

private lemma map_some_filterMap_of_isSome {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → (l.filterMap f).map some = l.map f
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    simp only [List.filterMap_cons, hb, List.map_cons,
      map_some_filterMap_of_isSome f l fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

theorem map_some_wordAtEntry_eq_readingOrder (P : PSentence A) (T : CSSYT A P) (i : ℕ) :
    (wordAtEntry P T i).map some =
      ((P.diagram.cells.filter fun rc ↦ T rc.1 rc.2 = i).sort readingLE).map
        fun rc ↦ P.colorAt rc.1 rc.2 := by
  rw [wordAtEntry_eq_readingOrder]
  refine map_some_filterMap_of_isSome _ _ fun rc hrc ↦ ?_
  rw [Finset.mem_sort, Finset.mem_filter, YoungDiagram.mem_cells] at hrc
  exact P.colorAt_isSome_iff.mpr hrc.1

/-- The length of `wordAtEntry P T i` equals the tableau content `T.content i`. -/
@[simp, grind =]
theorem length_wordAtEntry (P : PSentence A) (T : CSSYT A P) (i : ℕ) :
    (wordAtEntry P T i).length = T.content i := by
  have hmap := congrArg List.length (map_some_wordAtEntry_eq_readingOrder P T i)
  simp only [List.length_map, Finset.length_sort] at hmap
  rw [SemistandardYoungTableau.content_apply]
  exact hmap

/-- A CSSYT `T` of shape `P` has sentence type `J` when every entry of `T` on `P.diagram` is
strictly below `J.length`, and for each `i < J.length`, the reading word `wordAtEntry P T i`
equals `J[i].val`. -/
def cssytHasType (P : PSentence A) (T : CSSYT A P) (J : Sentence A) : Prop :=
  (∀ r c, (r, c) ∈ P.diagram → T r c < J.length) ∧
    ∀ i : Fin J.length, wordAtEntry P T i.1 = J[i.1].val

theorem cssytHasType_def (P : PSentence A) (T : CSSYT A P) (J : Sentence A) :
    cssytHasType P T J =
      ((∀ r c, (r, c) ∈ P.diagram → T r c < J.length) ∧
        ∀ i : Fin J.length, wordAtEntry P T i.1 = J[i.1].val) := rfl

theorem cssytHasType_iff (P : PSentence A) (T : CSSYT A P) (J : Sentence A) :
    cssytHasType P T J ↔
      (∀ r c, (r, c) ∈ P.diagram → T r c < J.length) ∧
        ∀ i : Fin J.length, wordAtEntry P T i.1 = J[i.1].val := Iff.rfl

/-- Equivalence between CSSYTs of shape `P` and type `J` and bounded semistandard Young tableaux
in `TauCeti.BoundedSSYT J.length P.diagram` matching each reading word `J[i]`. -/
def cssytHasTypeEquivBounded (P : PSentence A) (J : Sentence A) :
    {T : CSSYT A P // cssytHasType P T J} ≃
      {T : TauCeti.BoundedSSYT J.length P.diagram //
        ∀ i : Fin J.length, wordAtEntry P T.1 i.1 = J[i.1].val} where
  toFun T := ⟨⟨T.1, T.2.1⟩, T.2.2⟩
  invFun T := ⟨T.1.1, ⟨T.1.2, T.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteSubtypeCssytHasType (P : PSentence A) (J : Sentence A) :
    Finite {T : CSSYT A P // cssytHasType P T J} :=
  Finite.of_equiv _ (cssytHasTypeEquivBounded P J).symm

/-- The colored Kostka number `\mathcal{K}_{P, J}`: the number of colored semistandard Young
tableaux of shape `P` and sentence type `J`. -/
noncomputable def coloredKostka (P : PSentence A) (J : Sentence A) : ℕ :=
  Fintype.card
    {T : TauCeti.BoundedSSYT J.length P.diagram //
      ∀ i : Fin J.length, wordAtEntry P T.1 i.1 = J[i.1].val}

theorem coloredKostka_def (P : PSentence A) (J : Sentence A) :
    coloredKostka P J =
      Fintype.card
        {T : TauCeti.BoundedSSYT J.length P.diagram //
          ∀ i : Fin J.length, wordAtEntry P T.1 i.1 = J[i.1].val} := rfl

theorem coloredKostka_eq_natCard (P : PSentence A) (J : Sentence A) :
    coloredKostka P J = Nat.card {T : CSSYT A P // cssytHasType P T J} := by
  rw [coloredKostka_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (cssytHasTypeEquivBounded P J).symm

theorem coloredKostka_ne_zero_iff (P : PSentence A) (J : Sentence A) :
    coloredKostka P J ≠ 0 ↔ ∃ T : CSSYT A P, cssytHasType P T J := by
  rw [coloredKostka_eq_natCard, Nat.card_ne_zero]
  exact ⟨fun h ↦ h.1.elim fun T ↦ ⟨T.1, T.2⟩,
    fun ⟨T, hT⟩ ↦ ⟨⟨⟨T, hT⟩⟩, inferInstance⟩⟩

theorem coloredKostka_eq_one_iff (P : PSentence A) (J : Sentence A) :
    coloredKostka P J = 1 ↔ ∃! T : CSSYT A P, cssytHasType P T J := by
  rw [coloredKostka_eq_natCard, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, ⟨⟨T, hT⟩⟩⟩
    exact ⟨T, hT, fun T' hT' ↦ congrArg Subtype.val (hsub.allEq ⟨T', hT'⟩ ⟨T, hT⟩)⟩
  · rintro ⟨T, hT, huniq⟩
    exact ⟨⟨fun T₁ T₂ ↦ Subtype.ext ((huniq T₁.1 T₁.2).trans (huniq T₂.1 T₂.2).symm)⟩, ⟨⟨T, hT⟩⟩⟩

/-- If a CSSYT of shape `P` has type `J`, then `J` and `P` have the same size. -/
theorem size_eq_of_cssytHasType {P : PSentence A} {T : CSSYT A P} {J : Sentence A}
    (h : cssytHasType P T J) : J.size = P.size := by
  have hsum_j : J.size = ∑ i : Fin J.length, (J[i.1]).size := by
    rw [Sentence.size_def]
    conv_lhs => rw [← List.ofFn_getElem (xs := J)]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have hsum_t : (∑ i : Fin J.length, (J[i.1]).size) =
      ∑ i ∈ Finset.range J.length, T.content i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [NonemptyWord.size_def, ← h.2 i, length_wordAtEntry]
  have hcard : (∑ i ∈ Finset.range J.length, T.content i) = P.diagram.card :=
    SemistandardYoungTableau.sum_content_eq_card fun c hc ↦
      h.1 c.1 c.2 ((YoungDiagram.mem_cells _).mp hc)
  rw [hsum_j, hsum_t, hcard, P.diagram_card]

/-- If `\mathcal{K}_{P, J} ≠ 0`, then `J` and `P` have the same size. -/
theorem size_eq_of_coloredKostka_ne_zero {P : PSentence A} {J : Sentence A}
    (h : coloredKostka P J ≠ 0) : J.size = P.size := by
  obtain ⟨_, hT⟩ := (coloredKostka_ne_zero_iff P J).mp h
  exact size_eq_of_cssytHasType hT

end ReadingOrder

/-! ### Upper-Unitriangularity of the Colored Kostka Matrix (Proposition 5.4) -/

section Unitriangularity

variable {A : Type*} [LinearOrder A]

private lemma filterMap_eq_map_of_forall_mem {α β : Type*} (l : List α) (f : α → Option β)
    (g : α → β) (h : ∀ a ∈ l, f a = some (g a)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self, List.map_cons,
      ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private lemma wordAtEntry_highestWeight_of_lt (P : PSentence A) {i : ℕ} (hi : i < P.length) :
    wordAtEntry P (SemistandardYoungTableau.highestWeight P.diagram) i =
      (P.toSentence[i]'(Sentence.length_eq_list_length _ ▸ hi)).val := by
  rw [wordAtEntry, P.word_eq_ofFn_colorAt_of_mem hi]
  have hrow_le : P.diagram.rowLen i ≤ P.diagram.rowLen 0 :=
    P.diagram.rowLen_anti 0 i (Nat.zero_le i)
  have htake : List.range (P.diagram.rowLen 0) =
      List.range (P.diagram.rowLen i) ++
        (List.range (P.diagram.rowLen 0)).drop (P.diagram.rowLen i) := by
    have ht : (List.range (P.diagram.rowLen 0)).take (P.diagram.rowLen i) =
        List.range (P.diagram.rowLen i) := by
      rw [List.take_range, min_eq_left hrow_le]
    conv_lhs => rw [← List.take_append_drop (P.diagram.rowLen i) (List.range (P.diagram.rowLen 0))]
    rw [ht]
  rw [htake, List.filterMap_append]
  have h1 : (List.range (P.diagram.rowLen i)).filterMap
      (fun c ↦ ((List.range (P.diagram.colLen c)).find?
        fun r ↦ decide (SemistandardYoungTableau.highestWeight P.diagram r c = i)).bind
          fun r ↦ P.colorAt r c) =
      List.ofFn fun c : Fin (P.diagram.rowLen i) ↦
        P.colorAt_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr c.2) := by
    have hfor : ∀ c ∈ List.range (P.diagram.rowLen i),
        (((List.range (P.diagram.colLen c)).find?
          fun r ↦ decide (SemistandardYoungTableau.highestWeight P.diagram r c = i)).bind
            fun r ↦ P.colorAt r c) =
          some (if hc : c < P.diagram.rowLen i then
            P.colorAt_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hc)
          else (P.toSentence[0]'(Nat.zero_lt_of_lt hi)).val[0]'
            (P.toSentence[0]'(Nat.zero_lt_of_lt hi)).size_pos) := by
      intro c hc
      have hclt : c < P.diagram.rowLen i := List.mem_range.mp hc
      have hmem : (i, c) ∈ P.diagram := YoungDiagram.mem_iff_lt_rowLen.mpr hclt
      have hic : i < P.diagram.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem
      have hfind : (List.range (P.diagram.colLen c)).find?
          (fun r ↦ decide (SemistandardYoungTableau.highestWeight P.diagram r c = i)) =
          some i := by
        rw [list_range_find?_col]
        exact ⟨hic, by simp [SemistandardYoungTableau.highestWeight_apply, hmem]⟩
      rw [hfind, Option.bind_some, P.colorAt_eq_some hmem]
      split_ifs
      rfl
    rw [filterMap_eq_map_of_forall_mem _ _ _ hfor]
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hklt : k < P.diagram.rowLen i := by simpa using hk1
    split_ifs
    rfl
  have h2 : ((List.range (P.diagram.rowLen 0)).drop (P.diagram.rowLen i)).filterMap
      (fun c ↦ ((List.range (P.diagram.colLen c)).find?
        fun r ↦ decide (SemistandardYoungTableau.highestWeight P.diagram r c = i)).bind
          fun r ↦ P.colorAt r c) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro c hc
    have hge : P.diagram.rowLen i ≤ c := by
      obtain ⟨k, _, hkc⟩ := List.mem_iff_getElem.mp hc
      rw [List.getElem_drop, List.getElem_range] at hkc
      omega
    have hnot : (i, c) ∉ P.diagram := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hcol_le : P.diagram.colLen c ≤ i := by
      rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen]
      exact hnot
    have hfind : (List.range (P.diagram.colLen c)).find?
        (fun r ↦ decide (SemistandardYoungTableau.highestWeight P.diagram r c = i)) = none := by
      rw [List.find?_eq_none]
      intro r hr
      rw [List.mem_range] at hr
      have hrc : (r, c) ∈ P.diagram := YoungDiagram.mem_iff_lt_colLen.mpr hr
      simp [SemistandardYoungTableau.highestWeight_apply, hrc, (hr.trans_le hcol_le).ne]
    rw [hfind]
    rfl
  rw [h1, h2, List.append_nil]

theorem cssytHasType_highestWeight (P : PSentence A) :
    cssytHasType P (SemistandardYoungTableau.highestWeight P.diagram) P.toSentence := by
  refine ⟨fun r c hrc ↦ ?_, fun i ↦ ?_⟩
  · have hlt : r < P.diagram.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hrc
    rw [PSentence.diagram_colLen_zero, PSentence.length_def] at hlt
    simpa [SemistandardYoungTableau.highestWeight_apply, hrc] using hlt
  · exact wordAtEntry_highestWeight_of_lt P (by simpa [PSentence.length_def] using i.2)

/-- If a CSSYT `T` of shape `P` has sentence type `Q.toSentence`, then its content equals the
row lengths of `Q.diagram`. -/
theorem content_eq_diagram_rowLen_of_cssytHasType {P Q : PSentence A} {T : CSSYT A P}
    (h : cssytHasType P T Q.toSentence) : ⇑T.content = Q.diagram.rowLen := by
  funext i
  by_cases hi : i < Q.length
  · have hlen := congrArg List.length (h.2 ⟨i, Q.length_def ▸ hi⟩)
    rw [length_wordAtEntry] at hlen
    rw [hlen, Q.diagram_rowLen_of_lt hi, NonemptyWord.size_def]
  · have hge : Q.length ≤ i := Nat.le_of_not_lt hi
    rw [Q.diagram_rowLen_of_ge hge]
    rw [SemistandardYoungTableau.content_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro rc hrc hTi
    have hlt := h.1 rc.1 rc.2 ((YoungDiagram.mem_cells _).mp hrc)
    have hlen : Q.toSentence.length = Q.length := Q.length_def.symm
    omega

/-- Diagonal colored Kostka numbers are `1`: `\mathcal{K}_{P, P} = 1`. -/
@[simp]
theorem coloredKostka_self (P : PSentence A) : coloredKostka P P.toSentence = 1 := by
  rw [coloredKostka_eq_one_iff]
  refine ⟨SemistandardYoungTableau.highestWeight P.diagram, cssytHasType_highestWeight P, ?_⟩
  intro T hT
  exact SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen
    (content_eq_diagram_rowLen_of_cssytHasType hT)

private lemma ofPartition_cast {m n : ℕ} (h : m = n) (μ : m.Partition) :
    YoungDiagram.ofPartition (h ▸ μ) = YoungDiagram.ofPartition μ := by
  subst h; rfl

/-- Dominance condition for nonzero colored Kostka numbers: `\mathcal{K}_{P, Q} ≠ 0` implies
`wℓ(P)` dominates `wℓ(Q)`. -/
theorem dominates_of_coloredKostka_ne_zero {P Q : PSentence A}
    (h : coloredKostka P Q.toSentence ≠ 0) :
    P.wlPartition.Dominates
      ((show Q.size = P.size from size_eq_of_coloredKostka_ne_zero h) ▸ Q.wlPartition) := by
  obtain ⟨T, hT⟩ := (coloredKostka_ne_zero_iff P Q.toSentence).mp h
  have hsz : Q.size = P.size := size_eq_of_coloredKostka_ne_zero h
  have hcontent : ⇑T.content = (YoungDiagram.ofPartition (hsz ▸ Q.wlPartition)).rowLen := by
    rw [ofPartition_cast]
    exact content_eq_diagram_rowLen_of_cssytHasType hT
  exact TauCeti.dominates_of_kostkaNumber_ne_zero
    (TauCeti.kostkaNumber_ne_zero_iff.mpr ⟨T, hcontent⟩)

/-- Equality from matching partitions on a nonzero colored Kostka number: if
`\mathcal{K}_{P, Q} ≠ 0` and `wℓ(Q) = wℓ(P)`, then `Q = P`. -/
theorem eq_of_wlPartition_eq_of_coloredKostka_ne_zero {P Q : PSentence A}
    (h : coloredKostka P Q.toSentence ≠ 0) {hsz : Q.size = P.size}
    (hp : (hsz ▸ Q.wlPartition) = P.wlPartition) : Q = P := by
  obtain ⟨T, hT⟩ := (coloredKostka_ne_zero_iff P Q.toSentence).mp h
  have hdiag : Q.diagram = P.diagram := by
    rw [PSentence.diagram, ← ofPartition_cast hsz, hp]
    rfl
  have hcontent : ⇑T.content = P.diagram.rowLen := by
    rw [content_eq_diagram_rowLen_of_cssytHasType hT, hdiag]
  have hT_eq : T = SemistandardYoungTableau.highestWeight P.diagram :=
    SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen hcontent
  have hlen : Q.toSentence.length = P.toSentence.length := by
    rw [← Q.length_def, ← Q.diagram_colLen_zero, hdiag, P.diagram_colLen_zero, P.length_def]
  apply PSentence.ext
  refine List.ext_getElem hlen fun i hiQ hiP ↦ ?_
  apply NonemptyWord.ext
  have hwQ := hT.2 ⟨i, hiQ⟩
  have hwP := wordAtEntry_highestWeight_of_lt P (show i < P.length from hiP)
  rw [hT_eq] at hwQ
  exact hwQ.symm.trans hwP

section MatrixOrder

open scoped TauCeti.PartitionLex

/-- Order key for p-sentences of size `n`: reverse lexicographic order on `wlPartition`, broken by
lexicographic order on `toSentence`. -/
def psentKey {n : ℕ} (P : {P : PSentence A // P.size = n}) :
    OrderDual n.Partition ×ₗ List (NonemptyWord A) :=
  toLex (OrderDual.toDual (P.2 ▸ P.1.wlPartition), P.1.toSentence)

theorem psentKey_def {n : ℕ} (P : {P : PSentence A // P.size = n}) :
    psentKey P = toLex (OrderDual.toDual (P.2 ▸ P.1.wlPartition), P.1.toSentence) := rfl

theorem psentKey_injective (n : ℕ) :
    Function.Injective (psentKey (A := A) (n := n)) := by
  intro P Q h
  have hs : P.1.toSentence = Q.1.toSentence :=
    congrArg (fun x ↦ (ofLex x).2) h
  exact Subtype.ext (PSentence.ext hs)

/-- Linear order on `{P : PSentence A // P.size = n}` induced by `psentKey` (reverse lexicographic
on word-length partitions, then lexicographic on sentences). -/
scoped instance psentSubtypeLinearOrder (n : ℕ) :
    LinearOrder {P : PSentence A // P.size = n} :=
  LinearOrder.lift' (psentKey (A := A) (n := n)) (psentKey_injective n)

theorem psentSubtype_lt_iff {n : ℕ} {P Q : {P : PSentence A // P.size = n}} :
    P < Q ↔ psentKey P < psentKey Q := Iff.rfl

theorem psentSubtype_le_iff {n : ℕ} {P Q : {P : PSentence A // P.size = n}} :
    P ≤ Q ↔ psentKey P ≤ psentKey Q := Iff.rfl

private lemma dominates_subtype_of_coloredKostka_ne_zero {n : ℕ}
    {P Q : {P : PSentence A // P.size = n}} (h : coloredKostka P.1 Q.1.toSentence ≠ 0) :
    (P.2 ▸ P.1.wlPartition).Dominates (Q.2 ▸ Q.1.wlPartition) := by
  rcases P with ⟨P, rfl⟩
  rcases Q with ⟨Q, hQ⟩
  exact dominates_of_coloredKostka_ne_zero h

end MatrixOrder

end Unitriangularity

section KostkaMatrix

open scoped TauCeti.PartitionLex

/-- The degree-`n` colored Kostka transition matrix `(\mathcal{K}_{P, Q})` over `R` indexed by
p-sentences of size `n`. -/
noncomputable def coloredKostkaMatrix (A : Type*) [LinearOrder A]
    (R : Type*) [CommRing R] (n : ℕ) :
    Matrix {P : PSentence A // P.size = n} {P : PSentence A // P.size = n} R :=
  Matrix.of fun P Q ↦ (coloredKostka P.1 Q.1.toSentence : R)

theorem coloredKostkaMatrix_apply (A : Type*) [LinearOrder A]
    (R : Type*) [CommRing R] (n : ℕ) (P Q : {P : PSentence A // P.size = n}) :
    coloredKostkaMatrix A R n P Q = (coloredKostka P.1 Q.1.toSentence : R) := rfl

@[simp]
theorem coloredKostkaMatrix_diag (A : Type*) [LinearOrder A]
    (R : Type*) [CommRing R] (n : ℕ) (P : {P : PSentence A // P.size = n}) :
    coloredKostkaMatrix A R n P P = 1 := by
  rw [coloredKostkaMatrix_apply, coloredKostka_self, Nat.cast_one]

/-- **Proposition 5.4 (Upper-unitriangularity of the colored Kostka matrix)**: under the order
`psentSubtypeLinearOrder n`, `coloredKostkaMatrix A R n` is upper triangular with `1`s on the
diagonal. -/
theorem isUpperTriangular_coloredKostkaMatrix (A : Type*) [LinearOrder A]
    (R : Type*) [CommRing R] (n : ℕ) :
    (coloredKostkaMatrix A R n).IsUpperTriangular := by
  intro P Q hQP
  rw [coloredKostkaMatrix_apply]
  suffices h0 : coloredKostka P.1 Q.1.toSentence = 0 by rw [h0, Nat.cast_zero]
  by_contra hne
  have hdom := dominates_subtype_of_coloredKostka_ne_zero hne
  by_cases hpart : (Q.2 ▸ Q.1.wlPartition) = (P.2 ▸ P.1.wlPartition)
  · rcases P with ⟨P, rfl⟩
    rcases Q with ⟨Q, hQ⟩
    have hPQ : Q = P := eq_of_wlPartition_eq_of_coloredKostka_ne_zero hne hpart
    subst hPQ
    exact lt_irrefl _ hQP
  · have hsdom : (P.2 ▸ P.1.wlPartition).StrictlyDominates (Q.2 ▸ Q.1.wlPartition) :=
      Nat.Partition.strictlyDominates_iff.mpr ⟨hdom, Ne.symm hpart⟩
    have hlex : (Q.2 ▸ Q.1.wlPartition) < (P.2 ▸ P.1.wlPartition) :=
      Nat.Partition.lex_lt_of_strictlyDominates hsdom
    have hdual : OrderDual.toDual (P.2 ▸ P.1.wlPartition) <
        OrderDual.toDual (Q.2 ▸ Q.1.wlPartition) := OrderDual.toDual_lt_toDual.mpr hlex
    have hlt : P < Q := (psentSubtype_lt_iff).mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hdual))
    exact lt_asymm hQP hlt

@[simp]
theorem det_coloredKostkaMatrix (A : Type*) [LinearOrder A] [Fintype A]
    (R : Type*) [CommRing R] (n : ℕ) :
    (coloredKostkaMatrix A R n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_coloredKostkaMatrix A R n)]
  exact Finset.prod_eq_one fun P _ ↦ coloredKostkaMatrix_diag A R n P

theorem isUnit_det_coloredKostkaMatrix (A : Type*) [LinearOrder A] [Fintype A]
    (R : Type*) [CommRing R] (n : ℕ) :
    IsUnit (coloredKostkaMatrix A R n).det := by
  rw [det_coloredKostkaMatrix]
  exact isUnit_one

theorem coloredKostkaMatrix_mul_inv (A : Type*) [LinearOrder A] [Fintype A]
    (R : Type*) [CommRing R] (n : ℕ) :
    coloredKostkaMatrix A R n * (coloredKostkaMatrix A R n)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_coloredKostkaMatrix A R n)

theorem inv_mul_coloredKostkaMatrix (A : Type*) [LinearOrder A] [Fintype A]
    (R : Type*) [CommRing R] (n : ℕ) :
    (coloredKostkaMatrix A R n)⁻¹ * coloredKostkaMatrix A R n = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_coloredKostkaMatrix A R n)

end KostkaMatrix

/-! ### Unary Alphabet Correspondence (Proposition 5.6 Prerequisite) -/

section UnaryAlphabet

variable {A : Type*} [LinearOrder A]

theorem cssytHasType_iff_content_eq_rowLen [Unique A] (P Q : PSentence A) (T : CSSYT A P) :
    cssytHasType P T Q.toSentence ↔ ⇑T.content = Q.diagram.rowLen := by
  constructor
  · exact content_eq_diagram_rowLen_of_cssytHasType
  · intro hc
    refine ⟨fun r c hrc ↦ ?_, fun i ↦ ?_⟩
    · have hpos : 0 < T.content (T r c) := by
        rw [SemistandardYoungTableau.content_apply, Finset.card_pos]
        exact ⟨(r, c), Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc, rfl⟩⟩
      rw [hc] at hpos
      by_contra hge
      have h0 := Q.diagram_rowLen_of_ge
        (Nat.le_of_not_lt (by simpa [PSentence.length_def] using hge))
      omega
    · have hlen : (wordAtEntry P T i.1).length = (Q.toSentence[i.1]).val.length := by
        rw [length_wordAtEntry, hc, Q.diagram_rowLen_of_lt (show i.1 < Q.length from i.2),
          NonemptyWord.size_def]
      exact List.ext_getElem hlen fun _ _ _ ↦ Subsingleton.elim _ _

/-- Over a unary alphabet, CSSYTs of shape `P` and type `Q` are in bijection with SSYTs of shape
`P.diagram` and content `Q.diagram.rowLen`. -/
def cssytHasTypeEquivContent [Unique A] (P Q : PSentence A) :
    {T : CSSYT A P // cssytHasType P T Q.toSentence} ≃
      {T : CSSYT A P // ⇑T.content = Q.diagram.rowLen} :=
  Equiv.subtypeEquivRight (cssytHasType_iff_content_eq_rowLen P Q)

/-- Over a unary alphabet `[Unique A]`, the colored Kostka number `\mathcal{K}_{P, Q}` equals
the classical Kostka number `K_{wℓ(P), wℓ(Q)}`. -/
theorem coloredKostka_eq_kostkaNumber [Unique A] {n : ℕ}
    (P Q : {P : PSentence A // P.size = n}) :
    coloredKostka P.1 Q.1.toSentence =
      TauCeti.kostkaNumber (P.2 ▸ P.1.wlPartition) (Q.2 ▸ Q.1.wlPartition) := by
  rcases P with ⟨P, rfl⟩
  rcases Q with ⟨Q, hQ⟩
  rw [coloredKostka_eq_natCard, Nat.card_congr (cssytHasTypeEquivContent P Q),
    TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def]
  dsimp only [CSSYT, PSentence.diagram]
  rw [ofPartition_cast]

end UnaryAlphabet

end Papers.arxiv_2412_11013
