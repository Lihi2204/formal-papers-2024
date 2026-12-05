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

public import Papers.arxiv_2412_11013.ColoredTableaux

import Mathlib.Tactic.FinCases

/-!
# Concrete Examples of Colored Semistandard Young Tableaux and Kostka Numbers

Verified computations of colored Kostka numbers `\mathcal{K}_{P, Q}` for the two concrete
examples in Section 5 of Spencer Daugherty's paper *A Hopf algebra generalization of the symmetric
functions in partially commutative variables* (`arXiv:2412.11013v1`), formalized under standard
Lean axioms.

## Main declarations

- **Example 5.3 (`P = (abb, ca)` over `Fin 3`)**: `ex2610P`, `ex2610Q2`, `ex2610Q3`,
  `coloredKostka_ex2610P_self`, `coloredKostka_ex2610P_q2`, `coloredKostka_ex2610P_q3`,
  `coloredKostka_ex2610P_eq_zero_of_not_mem`.
- **Example 5.7 (`P = (aaa, aa)` over `Unit`)**: `ex2657P32`, `ex2657Q221`, `ex2657Q2111`,
  `ex2657Q11111`, `coloredKostka_ex2657_32`, `coloredKostka_ex2657_221`,
  `coloredKostka_ex2657_2111`, `coloredKostka_ex2657_11111`, `kostkaNumber_ex2657`.

## Source correspondence

- `arXiv:2412.11013v1`, Section 5, Example 5.3 (`L2610–2631`) and Example 5.7 (`L2657–2659`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11013

/-! #### Example 5.3: `P = (abb, ca)` over `Fin 3` (`0 = c < 1 = b < 2 = a`) -/

section Example2610

private def cLetter : Fin 3 := 0
private def bLetter : Fin 3 := 1
private def aLetter : Fin 3 := 2

private def wA : NonemptyWord (Fin 3) := NonemptyWord.singleton aLetter
private def wB : NonemptyWord (Fin 3) := NonemptyWord.singleton bLetter
private def wC : NonemptyWord (Fin 3) := NonemptyWord.singleton cLetter
private def wAB : NonemptyWord (Fin 3) := ⟨[aLetter, bLetter], List.cons_ne_nil _ _⟩
private def wCB : NonemptyWord (Fin 3) := ⟨[cLetter, bLetter], List.cons_ne_nil _ _⟩
private def wCA : NonemptyWord (Fin 3) := ⟨[cLetter, aLetter], List.cons_ne_nil _ _⟩
private def wABB : NonemptyWord (Fin 3) := ⟨[aLetter, bLetter, bLetter], List.cons_ne_nil _ _⟩

/-- The p-sentence `(abb, ca)` over `Fin 3` (`0 = c < 1 = b < 2 = a`). -/
@[expose] def ex2610P : PSentence (Fin 3) where
  toSentence := [⟨[2, 1, 1], List.cons_ne_nil _ _⟩, ⟨[0, 2], List.cons_ne_nil _ _⟩]
  sorted := by
    rw [List.pairwise_cons]
    exact ⟨fun w hw ↦ by
      simp only [List.mem_singleton] at hw
      subst hw
      exact (NonemptyWord.lt_of_size_lt (by decide : wCA.size < wABB.size)).le,
      List.pairwise_singleton _ _⟩

/-- The p-sentence `(ab, cb, a)` over `Fin 3` (`0 = c < 1 = b < 2 = a`). -/
@[expose] def ex2610Q2 : PSentence (Fin 3) where
  toSentence :=
    [⟨[2, 1], List.cons_ne_nil _ _⟩, ⟨[0, 1], List.cons_ne_nil _ _⟩,
      NonemptyWord.singleton 2]
  sorted := by
    refine List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_,
      List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact le_of_lt
          (show wCB < wAB from Or.inr ⟨rfl, List.Lex.rel (by decide : cLetter < aLetter)⟩)
      · exact (NonemptyWord.lt_of_size_lt (by decide : wA.size < wAB.size)).le
    · simp only [List.mem_singleton] at hw
      subst hw
      exact (NonemptyWord.lt_of_size_lt (by decide : wA.size < wCB.size)).le

/-- The p-sentence `(ab, ca, b)` over `Fin 3` (`0 = c < 1 = b < 2 = a`). -/
@[expose] def ex2610Q3 : PSentence (Fin 3) where
  toSentence :=
    [⟨[2, 1], List.cons_ne_nil _ _⟩, ⟨[0, 2], List.cons_ne_nil _ _⟩,
      NonemptyWord.singleton 1]
  sorted := by
    refine List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_,
      List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact le_of_lt
          (show wCA < wAB from Or.inr ⟨rfl, List.Lex.rel (by decide : cLetter < aLetter)⟩)
      · exact (NonemptyWord.lt_of_size_lt (by decide : wB.size < wAB.size)).le
    · simp only [List.mem_singleton] at hw
      subst hw
      exact (NonemptyWord.lt_of_size_lt (by decide : wB.size < wCA.size)).le

@[simp] theorem ex2610P_size : ex2610P.size = 5 := rfl
@[simp] theorem ex2610Q2_size : ex2610Q2.size = 5 := rfl
@[simp] theorem ex2610Q3_size : ex2610Q3.size = 5 := rfl
@[simp] theorem ex2610P_length : ex2610P.length = 2 := rfl
@[simp] theorem ex2610Q2_length : ex2610Q2.length = 3 := rfl
@[simp] theorem ex2610Q3_length : ex2610Q3.length = 3 := rfl

theorem ex2610P_ne_q2 : ex2610P ≠ ex2610Q2 := by
  intro h; have := congrArg PSentence.length h; simp at this

theorem ex2610P_ne_q3 : ex2610P ≠ ex2610Q3 := by
  intro h; have := congrArg PSentence.length h; simp at this

theorem ex2610Q2_ne_q3 : ex2610Q2 ≠ ex2610Q3 := by
  intro h
  have hs := congrArg (fun P : PSentence (Fin 3) ↦ P.toSentence) h
  have hneq : ([wAB, wCB, wA] : Sentence (Fin 3)) ≠ [wAB, wCA, wB] := by decide
  exact hneq hs

private lemma mem_ex2610P_diagram_iff {r c : ℕ} :
    (r, c) ∈ ex2610P.diagram ↔ (r = 0 ∧ c < 3) ∨ (r = 1 ∧ c < 2) := by
  rw [PSentence.mem_diagram_iff]
  change (∃ hr : r < 2, c < ([wABB, wCA][r]'hr).size) ↔ _
  constructor
  · rintro ⟨hr, hc⟩
    rcases r with _ | _ | r
    · exact Or.inl ⟨rfl, hc⟩
    · exact Or.inr ⟨rfl, hc⟩
    · omega
  · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · exact ⟨by omega, hc⟩
    · exact ⟨by omega, hc⟩

private lemma ex2610P_cells :
    ex2610P.diagram.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, mem_ex2610P_diagram_iff, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

private def makeEx2610SSYT (t00 t01 t02 t10 t11 : ℕ)
    (h01 : t00 ≤ t01) (h12 : t01 ≤ t02) (h101 : t10 ≤ t11)
    (hc0 : t00 < t10) (hc1 : t01 < t11) : CSSYT (Fin 3) ex2610P where
  entry r c :=
    if r = 0 then
      if c = 0 then t00 else if c = 1 then t01 else if c = 2 then t02 else 0
    else if r = 1 then
      if c = 0 then t10 else if c = 1 then t11 else 0
    else 0
  row_weak' {i j₁ j₂} hj hcell := by
    rw [mem_ex2610P_diagram_iff] at hcell
    rcases hcell with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases j₂ with _ | _ | _ | j₂ <;> rcases j₁ with _ | _ | _ | j₁ <;>
        simp_all <;> omega
    · rcases j₂ with _ | _ | j₂ <;> rcases j₁ with _ | _ | j₁ <;>
        simp_all
  col_strict' {i₁ i₂ j} hi hcell := by
    rw [mem_ex2610P_diagram_iff] at hcell
    rcases hcell with ⟨rfl, _⟩ | ⟨rfl, hc⟩
    · omega
    · have hi0 : i₁ = 0 := by omega
      subst hi0
      rcases j with _ | _ | j <;> simp_all
  zeros' {i j} hnot := by
    rw [mem_ex2610P_diagram_iff] at hnot
    by_cases hi0 : i = 0
    · subst hi0
      have hj : 3 ≤ j := by omega
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
    · by_cases hi1 : i = 1
      · subst hi1
        have hj : 2 ≤ j := by omega
        simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
      · simp [hi0, hi1]

private lemma makeEx2610SSYT_apply (t00 t01 t02 t10 t11 : ℕ)
    {h01 h12 h101 hc0 hc1} (r c : ℕ) :
    (makeEx2610SSYT t00 t01 t02 t10 t11 h01 h12 h101 hc0 hc1) r c =
      if r = 0 then
        if c = 0 then t00 else if c = 1 then t01 else if c = 2 then t02 else 0
      else if r = 1 then
        if c = 0 then t10 else if c = 1 then t11 else 0
      else 0 := rfl

private def ex2610T2 : CSSYT (Fin 3) ex2610P :=
  makeEx2610SSYT 0 0 1 1 2 le_rfl (by decide) (by decide) (by decide) (by decide)

private def ex2610T3 : CSSYT (Fin 3) ex2610P :=
  makeEx2610SSYT 0 0 2 1 1 le_rfl (by decide) le_rfl (by decide) (by decide)

private lemma ex2610T2_hasType : cssytHasType ex2610P ex2610T2 ex2610Q2.toSentence := by
  refine ⟨fun r c hrc ↦ ?_, fun i ↦ ?_⟩
  · rw [mem_ex2610P_diagram_iff] at hrc
    rcases hrc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases c with _ | _ | _ | c <;> [decide; decide; decide; omega]
    · rcases c with _ | _ | c <;> [decide; decide; omega]
  · rcases i with ⟨_ | _ | _ | k, hk⟩
    · change wordAtEntry ex2610P ex2610T2 0 = wAB.val
      rw [wordAtEntry_eq]; decide
    · change wordAtEntry ex2610P ex2610T2 1 = wCB.val
      rw [wordAtEntry_eq]; decide
    · change wordAtEntry ex2610P ex2610T2 2 = wA.val
      rw [wordAtEntry_eq]; decide
    · exfalso
      have : ex2610Q2.toSentence.length = 3 := rfl
      omega

private lemma ex2610T3_hasType : cssytHasType ex2610P ex2610T3 ex2610Q3.toSentence := by
  refine ⟨fun r c hrc ↦ ?_, fun i ↦ ?_⟩
  · rw [mem_ex2610P_diagram_iff] at hrc
    rcases hrc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases c with _ | _ | _ | c <;> [decide; decide; decide; omega]
    · rcases c with _ | _ | c <;> [decide; decide; omega]
  · rcases i with ⟨_ | _ | _ | k, hk⟩
    · change wordAtEntry ex2610P ex2610T3 0 = wAB.val
      rw [wordAtEntry_eq]; decide
    · change wordAtEntry ex2610P ex2610T3 1 = wCA.val
      rw [wordAtEntry_eq]; decide
    · change wordAtEntry ex2610P ex2610T3 2 = wB.val
      rw [wordAtEntry_eq]; decide
    · exfalso
      have : ex2610Q3.toSentence.length = 3 := rfl
      omega

private lemma ex2610_content_sum (T : CSSYT (Fin 3) ex2610P) {N : ℕ}
    (hN : ∀ r c, (r, c) ∈ ex2610P.diagram → T r c < N) :
    ∑ i ∈ Finset.range N, T.content i = 5 := by
  have h := SemistandardYoungTableau.sum_content_eq_card (T := T) (N := N)
    fun c hc ↦ hN c.1 c.2 ((YoungDiagram.mem_cells _).mp hc)
  rw [ex2610P.diagram_card, ex2610P_size] at h
  exact h

private lemma ex2610_content_apply (T : CSSYT (Fin 3) ex2610P) (i : ℕ) :
    T.content i =
      (if T 0 0 = i then 1 else 0) + (if T 0 1 = i then 1 else 0) +
      (if T 0 2 = i then 1 else 0) + (if T 1 0 = i then 1 else 0) +
      (if T 1 1 = i then 1 else 0) := by
  rw [SemistandardYoungTableau.content_apply, ex2610P_cells, Finset.card_filter]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  omega

private lemma ex2610_word_color_mem {T : CSSYT (Fin 3) ex2610P} {r c i : ℕ}
    (hrc : (r, c) ∈ ex2610P.diagram) (hT : T r c = i) :
    ex2610P.colorAt_of_mem hrc ∈ wordAtEntry ex2610P T i := by
  rw [wordAtEntry_eq_readingOrder, List.mem_filterMap]
  exact ⟨(r, c), (Finset.mem_sort readingLE).mpr
    (Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc, hT⟩),
    ex2610P.colorAt_eq_some hrc⟩

private lemma ex2610_eq_makeSSYT {T : CSSYT (Fin 3) ex2610P} {t00 t01 t02 t10 t11 : ℕ}
    {h01 h12 h101 hc0 hc1} (e00 : T 0 0 = t00) (e01 : T 0 1 = t01) (e02 : T 0 2 = t02)
    (e10 : T 1 0 = t10) (e11 : T 1 1 = t11) :
    T = makeEx2610SSYT t00 t01 t02 t10 t11 h01 h12 h101 hc0 hc1 := by
  ext r c
  by_cases hrc : (r, c) ∈ ex2610P.diagram
  · rw [makeEx2610SSYT_apply]
    rw [mem_ex2610P_diagram_iff] at hrc
    rcases hrc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases c with _ | _ | _ | c <;> simp [e00, e01, e02]; omega
    · rcases c with _ | _ | c <;> simp [e10, e11]; omega
  · rw [T.zeros hrc, (makeEx2610SSYT t00 t01 t02 t10 t11 h01 h12 h101 hc0 hc1).zeros hrc]

private lemma ex2610_classify {Q : PSentence (Fin 3)} {T : CSSYT (Fin 3) ex2610P}
    (h : cssytHasType ex2610P T Q.toSentence) :
    (Q = ex2610P ∧ T = SemistandardYoungTableau.highestWeight ex2610P.diagram) ∨
    (Q = ex2610Q2 ∧ T = ex2610T2) ∨
    (Q = ex2610Q3 ∧ T = ex2610T3) := by
  have hcnt : ⇑T.content = Q.diagram.rowLen := content_eq_diagram_rowLen_of_cssytHasType h
  have hrow01 : T 0 0 ≤ T 0 1 :=
    T.row_weak (by decide) (mem_ex2610P_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
  have hrow12 : T 0 1 ≤ T 0 2 :=
    T.row_weak (by decide) (mem_ex2610P_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
  have hrow1 : T 1 0 ≤ T 1 1 :=
    T.row_weak (by decide) (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
  have hcol0 : T 0 0 < T 1 0 :=
    T.col_strict (by decide) (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
  have hcol1 : T 0 1 < T 1 1 :=
    T.col_strict (by decide) (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
  have hsum5 : ∑ i ∈ Finset.range Q.length, T.content i = 5 := ex2610_content_sum T h.1
  have hQlen_pos : 0 < Q.length := by
    by_contra h0
    have hql : Q.length = 0 := Nat.eq_zero_of_not_pos h0
    rw [hql, Finset.range_zero, Finset.sum_empty] at hsum5
    omega
  have hc0_pos : 0 < T.content 0 := by
    rw [hcnt, Q.diagram_rowLen_of_lt hQlen_pos]
    exact (Q.toSentence[0]'(show 0 < Q.toSentence.length from hQlen_pos)).size_pos
  have hc0_le3 : T.content 0 ≤ 3 := by
    rw [ex2610_content_apply]
    have h10 : T 1 0 ≠ 0 := by omega
    have h11 : T 1 1 ≠ 0 := by omega
    simp only [h10, ↓reduceIte, h11, add_zero]
    split_ifs <;> omega
  have ht00 : T 0 0 = 0 := by
    by_contra hne
    rw [ex2610_content_apply] at hc0_pos
    have h01' : T 0 1 ≠ 0 := by omega
    have h02' : T 0 2 ≠ 0 := by omega
    have h10' : T 1 0 ≠ 0 := by omega
    have h11' : T 1 1 ≠ 0 := by omega
    simp [hne, h01', h02', h10', h11'] at hc0_pos
  have hanti : ∀ a b, a ≤ b → T.content b ≤ T.content a := by
    intro a b hab
    rw [hcnt]
    exact Q.diagram.rowLen_anti a b hab
  have hc0_cases : T.content 0 = 1 ∨ T.content 0 = 2 ∨ T.content 0 = 3 := by omega
  rcases hc0_cases with hc0 | hc0 | hc0
  · exfalso
    have hci_le1 : ∀ i, T.content i ≤ 1 := fun i ↦ (hanti 0 i (Nat.zero_le _)).trans_eq hc0
    have hq_all1 : ∀ i : Fin Q.length, (Q.toSentence[i.1]).size = 1 := by
      intro i
      have hle := hci_le1 i.1
      rw [hcnt, Q.diagram_rowLen_of_lt (show i.1 < Q.length from i.2)] at hle
      have hpos := (Q.toSentence[i.1]).size_pos
      omega
    have hqlen5 : Q.length = 5 := by
      have hsum' : ∑ i : Fin Q.length, T.content i.1 = 5 := by
        simpa [Fin.sum_univ_eq_sum_range] using hsum5
      have h1 : ∀ i : Fin Q.length, T.content i.1 = 1 := by
        intro i
        rw [hcnt, Q.diagram_rowLen_of_lt (show i.1 < Q.length from i.2)]
        exact hq_all1 i
      simpa [h1] using hsum'
    have h11_ne1 : T 1 1 ≠ 1 := by
      intro h11
      have h10 : T 1 0 = 1 := by omega
      have h2 := hci_le1 1
      rw [ex2610_content_apply, h10, h11] at h2
      simp only [↓reduceIte] at h2
      omega
    have hT11_lt : T 1 1 < Q.length :=
      h.1 1 1 (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have h11_ne0 : T 1 1 ≠ 0 := by omega
    have hw11 : wordAtEntry ex2610P T (T 1 1) = Q.toSentence[T 1 1].val :=
      h.2 ⟨T 1 1, hT11_lt⟩
    have hlen1 : (Q.toSentence[T 1 1]).val.length = 1 :=
      hq_all1 ⟨T 1 1, hT11_lt⟩
    have ha_in : aLetter ∈ wordAtEntry ex2610P T (T 1 1) :=
      ex2610_word_color_mem (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩)) rfl
    rw [hw11] at ha_in
    have hval : Q.toSentence[T 1 1].val = [aLetter] := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
      rw [hx, List.mem_singleton] at ha_in
      rw [hx, ha_in]
    have hiA : Q.toSentence[T 1 1] = wA := NonemptyWord.ext hval
    have h11_ge2 : 2 ≤ T 1 1 := by omega
    have h1_lt : 1 < List.length Q.toSentence := by
      rw [← Sentence.length_eq_list_length, ← Q.length_def]; omega
    have hsorted := List.pairwise_iff_getElem.mp Q.sorted 1 (T 1 1) h1_lt hT11_lt h11_ge2
    have hsz1 : (Q.toSentence[1]'h1_lt).size = 1 :=
      hq_all1 ⟨1, by rw [Q.length_def, Sentence.length_eq_list_length]; exact h1_lt⟩
    have h1_eq_wA : Q.toSentence[1]'h1_lt = wA := by
      rcases NonemptyWord.le_iff_grlex.mp (hiA ▸ hsorted) with heq | hlen | ⟨_, hlex⟩
      · exact heq.symm
      · rw [hsz1] at hlen; exact absurd hlen (by decide)
      · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsz1
        rw [wA, NonemptyWord.val_singleton, hx] at hlex
        cases hlex with
        | rel hlt => exact absurd (lt_of_lt_of_le hlt (Fin.le_last x)) (lt_irrefl _)
        | cons hnil => cases hnil
    have hw1 : wordAtEntry ex2610P T 1 = [aLetter] := by
      have h2 := h.2 ⟨1, Sentence.length_eq_list_length _ ▸ h1_lt⟩
      change wordAtEntry ex2610P T 1 = (Q.toSentence[1]'h1_lt).val at h2
      rw [h2, h1_eq_wA]; rfl
    have hc1_eq : T.content 1 = 1 := by
      have h1Q : 1 < Q.length := by rw [Q.length_def, Sentence.length_eq_list_length]; exact h1_lt
      rw [hcnt, Q.diagram_rowLen_of_lt h1Q, h1_eq_wA]
      rfl
    have h01_ne1 : T 0 1 ≠ 1 := fun h01 ↦ by
      have hmem : (0, 1) ∈ ex2610P.diagram := mem_ex2610P_diagram_iff.mpr (.inl ⟨rfl, by decide⟩)
      have hb := ex2610_word_color_mem hmem h01
      have hc : ex2610P.colorAt_of_mem hmem = bLetter := rfl
      rw [hw1, hc] at hb
      exact absurd hb (by decide)
    have h02_ne1 : T 0 2 ≠ 1 := fun h02 ↦ by
      have hmem : (0, 2) ∈ ex2610P.diagram := mem_ex2610P_diagram_iff.mpr (.inl ⟨rfl, by decide⟩)
      have hb := ex2610_word_color_mem hmem h02
      have hc : ex2610P.colorAt_of_mem hmem = bLetter := rfl
      rw [hw1, hc] at hb
      exact absurd hb (by decide)
    have h10_ne1 : T 1 0 ≠ 1 := fun h10 ↦ by
      have hmem : (1, 0) ∈ ex2610P.diagram := mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by decide⟩)
      have hc := ex2610_word_color_mem hmem h10
      have hc' : ex2610P.colorAt_of_mem hmem = cLetter := rfl
      rw [hw1, hc'] at hc
      exact absurd hc (by decide)
    rw [ex2610_content_apply, ht00] at hc1_eq
    simp [h01_ne1, h02_ne1, h10_ne1, h11_ne1] at hc1_eq
  · have h01 : T 0 1 = 0 := by
      by_contra hne
      rw [ex2610_content_apply, ht00] at hc0
      have h02' : T 0 2 ≠ 0 := by omega
      have h10' : T 1 0 ≠ 0 := by omega
      have h11' : T 1 1 ≠ 0 := by omega
      simp [hne, h02', h10', h11'] at hc0
    have h02_ge1 : 1 ≤ T 0 2 := by
      by_contra hlt
      have h02 : T 0 2 = 0 := by omega
      rw [ex2610_content_apply, ht00, h01, h02] at hc0
      simp only [↓reduceIte] at hc0
      omega
    have hQlen_ge2 : 2 ≤ Q.length := by
      by_contra hlt
      have hq1 : Q.length = 1 := by omega
      rw [hq1, Finset.range_one, Finset.sum_singleton, hc0] at hsum5
      omega
    have hc1_pos : 0 < T.content 1 := by
      rw [hcnt, Q.diagram_rowLen_of_lt hQlen_ge2]
      exact (Q.toSentence[1]'(show 1 < Q.toSentence.length from hQlen_ge2)).size_pos
    have hc1_le2 : T.content 1 ≤ 2 := (hanti 0 1 (Nat.zero_le _)).trans_eq hc0
    rcases (by omega : T.content 1 = 1 ∨ T.content 1 = 2) with hc1 | hc1
    · exfalso
      have hci_le1 : ∀ i, 1 ≤ i → T.content i ≤ 1 := fun i hi ↦ (hanti 1 i hi).trans_eq hc1
      have hq_all1 : ∀ i : Fin Q.toSentence.length, 1 ≤ i.1 →
          (Q.toSentence[i.1]).size = 1 := by
        intro i hi
        have hle := hci_le1 i.1 hi
        have hiQ : i.1 < Q.length := by
          have hi' : i.1 < Q.toSentence.length := i.2
          rwa [Q.length_def]
        rw [hcnt, Q.diagram_rowLen_of_lt hiQ] at hle
        have hpos := (Q.toSentence[i.1]).size_pos
        omega
      have h11_ne1 : T 1 1 ≠ 1 := by
        intro h11
        have h10 : T 1 0 = 1 := by omega
        have h2 := hci_le1 1 le_rfl
        rw [ex2610_content_apply, h10, h11] at h2
        simp only [↓reduceIte] at h2
        omega
      have hT11_lt : T 1 1 < Q.toSentence.length :=
        h.1 1 1 (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
      have hT11_ge2 : 2 ≤ T 1 1 := by omega
      have ha_in : aLetter ∈ wordAtEntry ex2610P T (T 1 1) :=
        ex2610_word_color_mem (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩)) rfl
      rw [h.2 ⟨T 1 1, hT11_lt⟩] at ha_in
      have hsz11 : (Q.toSentence[T 1 1]'hT11_lt).size = 1 :=
        hq_all1 ⟨T 1 1, hT11_lt⟩ (show 1 ≤ T 1 1 by omega)
      have hval11 : (Q.toSentence[T 1 1]'hT11_lt).val = [aLetter] := by
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsz11
        change aLetter ∈ (Q.toSentence[T 1 1]'hT11_lt).val at ha_in
        rw [hx, List.mem_singleton] at ha_in
        rw [hx, ha_in]
      have hQ11_eq : Q.toSentence[T 1 1]'hT11_lt = wA := NonemptyWord.ext hval11
      have h1_lt : 1 < List.length Q.toSentence := by
        rw [← Sentence.length_eq_list_length, ← Q.length_def]; exact hQlen_ge2
      have hsorted := List.pairwise_iff_getElem.mp Q.sorted 1 (T 1 1) h1_lt hT11_lt hT11_ge2
      have hsz1 : (Q.toSentence[1]'h1_lt).size = 1 :=
        hq_all1 ⟨1, Sentence.length_eq_list_length _ ▸ h1_lt⟩ le_rfl
      have h1_eq_wA : Q.toSentence[1]'h1_lt = wA := by
        rcases NonemptyWord.le_iff_grlex.mp (hQ11_eq ▸ hsorted) with heq | hlen | ⟨_, hlex⟩
        · exact heq.symm
        · rw [hsz1] at hlen; exact absurd hlen (by decide)
        · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsz1
          rw [wA, NonemptyWord.val_singleton, hx] at hlex
          cases hlex with
          | rel hlt => exact absurd (lt_of_lt_of_le hlt (Fin.le_last x)) (lt_irrefl _)
          | cons hnil => cases hnil
      have hw1 : wordAtEntry ex2610P T 1 = [aLetter] := by
        have h2 := h.2 ⟨1, Sentence.length_eq_list_length _ ▸ h1_lt⟩
        change wordAtEntry ex2610P T 1 = (Q.toSentence[1]'h1_lt).val at h2
        rw [h2, h1_eq_wA]; rfl
      have h02_ne1 : T 0 2 ≠ 1 := fun h02 ↦ by
        have hmem : (0, 2) ∈ ex2610P.diagram := mem_ex2610P_diagram_iff.mpr (.inl ⟨rfl, by decide⟩)
        have hb := ex2610_word_color_mem hmem h02
        have hc' : ex2610P.colorAt_of_mem hmem = bLetter := rfl
        rw [hw1, hc'] at hb
        exact absurd hb (by decide)
      have h10_ne1 : T 1 0 ≠ 1 := fun h10 ↦ by
        have hmem : (1, 0) ∈ ex2610P.diagram := mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by decide⟩)
        have hc := ex2610_word_color_mem hmem h10
        have hc' : ex2610P.colorAt_of_mem hmem = cLetter := rfl
        rw [hw1, hc'] at hc
        exact absurd hc (by decide)
      rw [ex2610_content_apply, ht00, h01] at hc1
      simp [h02_ne1, h10_ne1, h11_ne1] at hc1
    · have hQlen3 : Q.length = 3 := by
        have hQlen_ge3 : 3 ≤ Q.length := by
          by_contra hlt
          have hq2 : Q.length = 2 := by omega
          rw [hq2, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1] at hsum5
          omega
        have hc2_pos : 0 < T.content 2 := by
          rw [hcnt, Q.diagram_rowLen_of_lt hQlen_ge3]
          exact (Q.toSentence[2]'(show 2 < Q.toSentence.length from hQlen_ge3)).size_pos
        by_contra hne3
        have hQlen_ge4 : 4 ≤ Q.length := by omega
        have hc3_pos : 0 < T.content 3 := by
          rw [hcnt, Q.diagram_rowLen_of_lt hQlen_ge4]
          exact (Q.toSentence[3]'(show 3 < Q.toSentence.length from hQlen_ge4)).size_pos
        have hle := Finset.sum_le_sum_of_subset (f := T.content) (Finset.range_mono hQlen_ge4)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle
        omega
      have hc2 : T.content 2 = 1 := by
        rw [hQlen3] at hsum5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1] at hsum5
        omega
      have hQslen : List.length Q.toSentence = 3 := by
        rw [← Sentence.length_eq_list_length, ← Q.length_def]; exact hQlen3
      have h02_lt : T 0 2 < 3 :=
        Nat.lt_of_lt_of_eq (h.1 0 2 (mem_ex2610P_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))) hQslen
      have h10_lt : T 1 0 < 3 :=
        Nat.lt_of_lt_of_eq (h.1 1 0 (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))) hQslen
      have h11_lt : T 1 1 < 3 :=
        Nat.lt_of_lt_of_eq (h.1 1 1 (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))) hQslen
      rw [ex2610_content_apply, ht00, h01] at hc1 hc2
      simp only [zero_ne_one, ↓reduceIte, zero_add] at hc1
      simp only [show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_add] at hc2
      rcases (by omega : T 0 2 = 1 ∨ T 0 2 = 2) with h02 | h02
      · rw [h02] at hc1 hc2
        simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by decide, zero_add] at hc1 hc2
        have h10 : T 1 0 = 1 := by
          by_contra hne
          have h10_2 : T 1 0 = 2 := by omega
          have h11_2 : T 1 1 = 2 := by omega
          rw [h10_2, h11_2] at hc1
          simp at hc1
        have h11 : T 1 1 = 2 := by
          rw [h10] at hc1
          simp only [↓reduceIte] at hc1
          have h11_ne1 : T 1 1 ≠ 1 := fun h1 ↦ by simp only [h1, ↓reduceIte] at hc1; omega
          omega
        have hTeq : T = ex2610T2 := ex2610_eq_makeSSYT ht00 h01 h02 h10 h11
        subst hTeq
        refine Or.inr (Or.inl ⟨?_, rfl⟩)
        apply PSentence.ext
        refine List.ext_getElem (by rw [hQslen]; rfl) fun i hiQ hi2 ↦ ?_
        apply NonemptyWord.ext
        exact (h.2 ⟨i, hiQ⟩).symm.trans (ex2610T2_hasType.2 ⟨i, hi2⟩)
      · rw [h02] at hc1 hc2
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at hc1 hc2
        have h10 : T 1 0 = 1 := by
          by_contra hne
          have h10_2 : T 1 0 = 2 := by omega
          have h11_2 : T 1 1 = 2 := by omega
          rw [h10_2, h11_2] at hc1
          simp at hc1
        have h11 : T 1 1 = 1 := by
          rw [h10] at hc2
          simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hc2
          by_contra hne
          have h11_2 : T 1 1 = 2 := by omega
          rw [h11_2] at hc2
          simp at hc2
        have hTeq : T = ex2610T3 := ex2610_eq_makeSSYT ht00 h01 h02 h10 h11
        subst hTeq
        refine Or.inr (Or.inr ⟨?_, rfl⟩)
        apply PSentence.ext
        refine List.ext_getElem (by rw [hQslen]; rfl) fun i hiQ hi3 ↦ ?_
        apply NonemptyWord.ext
        exact (h.2 ⟨i, hiQ⟩).symm.trans (ex2610T3_hasType.2 ⟨i, hi3⟩)
  · have h01 : T 0 1 = 0 := by
      by_contra hne
      rw [ex2610_content_apply, ht00] at hc0
      have h02' : T 0 2 ≠ 0 := by omega
      have h10' : T 1 0 ≠ 0 := by omega
      have h11' : T 1 1 ≠ 0 := by omega
      simp [hne, h02', h10', h11'] at hc0
    have h02 : T 0 2 = 0 := by
      by_contra hne
      rw [ex2610_content_apply, ht00, h01] at hc0
      have h10' : T 1 0 ≠ 0 := by omega
      have h11' : T 1 1 ≠ 0 := by omega
      simp [hne, h10', h11'] at hc0
    have hQlen_ge2 : 2 ≤ Q.length := by
      by_contra hlt
      have hq1 : Q.length = 1 := by omega
      rw [hq1, Finset.range_one, Finset.sum_singleton, hc0] at hsum5
      omega
    have hc1_pos : 0 < T.content 1 := by
      rw [hcnt, Q.diagram_rowLen_of_lt hQlen_ge2]
      exact (Q.toSentence[1]'(show 1 < Q.toSentence.length from hQlen_ge2)).size_pos
    have hc1_le2 : T.content 1 ≤ 2 := by
      rw [ex2610_content_apply, ht00, h01, h02]
      simp only [show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_add]
      split_ifs <;> omega
    rcases (by omega : T.content 1 = 1 ∨ T.content 1 = 2) with hc1 | hc1
    · exfalso
      have hQlen3 : Q.length = 3 := by
        have hQlen_ge3 : 3 ≤ Q.length := by
          by_contra hlt
          have hq2 : Q.length = 2 := by omega
          rw [hq2, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1] at hsum5
          omega
        have hc2_pos : 0 < T.content 2 := by
          rw [hcnt, Q.diagram_rowLen_of_lt hQlen_ge3]
          exact (Q.toSentence[2]'(show 2 < Q.toSentence.length from hQlen_ge3)).size_pos
        by_contra hne3
        have hQlen_ge4 : 4 ≤ Q.length := by omega
        have hc3_pos : 0 < T.content 3 := by
          rw [hcnt, Q.diagram_rowLen_of_lt hQlen_ge4]
          exact (Q.toSentence[3]'(show 3 < Q.toSentence.length from hQlen_ge4)).size_pos
        have hle := Finset.sum_le_sum_of_subset (f := T.content) (Finset.range_mono hQlen_ge4)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle
        omega
      have hc2 : T.content 2 = 1 := by
        rw [hQlen3] at hsum5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1] at hsum5
        omega
      have hQslen : List.length Q.toSentence = 3 := by
        rw [← Sentence.length_eq_list_length, ← Q.length_def]; exact hQlen3
      have h10_lt : T 1 0 < 3 :=
        Nat.lt_of_lt_of_eq (h.1 1 0 (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))) hQslen
      have h11_lt : T 1 1 < 3 :=
        Nat.lt_of_lt_of_eq (h.1 1 1 (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))) hQslen
      rw [ex2610_content_apply, ht00, h01, h02] at hc1 hc2
      simp only [zero_ne_one, ↓reduceIte, zero_add] at hc1
      simp only [show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_add] at hc2
      have h10 : T 1 0 = 1 := by
        by_contra hne
        have h10_2 : T 1 0 = 2 := by omega
        have h11_2 : T 1 1 = 2 := by omega
        rw [h10_2, h11_2] at hc1
        simp at hc1
      have h11 : T 1 1 = 2 := by
        rw [h10] at hc1
        simp only [↓reduceIte] at hc1
        by_contra hne
        have h11_1 : T 1 1 = 1 := by omega
        rw [h11_1] at hc1
        simp at hc1
      have hc_in : cLetter ∈ wordAtEntry ex2610P T 1 :=
        ex2610_word_color_mem (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩)) h10
      have ha_in : aLetter ∈ wordAtEntry ex2610P T 2 :=
        ex2610_word_color_mem (mem_ex2610P_diagram_iff.mpr (.inr ⟨rfl, by omega⟩)) h11
      have h1Q : 1 < Q.length := by omega
      have h2Q : 2 < Q.length := by omega
      have h1s : 1 < List.length Q.toSentence := by omega
      have h2s : 2 < List.length Q.toSentence := by omega
      rw [h.2 ⟨1, Sentence.length_eq_list_length _ ▸ h1s⟩] at hc_in
      rw [h.2 ⟨2, Sentence.length_eq_list_length _ ▸ h2s⟩] at ha_in
      have hsz1 : (Q.toSentence[1]'h1s).val.length = 1 := by
        change (Q.toSentence[1]'h1s).size = 1
        rw [← Q.diagram_rowLen_of_lt h1Q, ← hcnt, ex2610_content_apply, ht00, h01, h02, h10, h11]
        rfl
      have hsz2 : (Q.toSentence[2]'h2s).val.length = 1 := by
        change (Q.toSentence[2]'h2s).size = 1
        rw [← Q.diagram_rowLen_of_lt h2Q, ← hcnt, ex2610_content_apply, ht00, h01, h02, h10, h11]
        rfl
      have hval1 : (Q.toSentence[1]'h1s).val = [cLetter] := by
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsz1
        change cLetter ∈ (Q.toSentence[1]'h1s).val at hc_in
        rw [hx, List.mem_singleton] at hc_in
        rw [hx, hc_in]
      have hval2 : (Q.toSentence[2]'h2s).val = [aLetter] := by
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsz2
        change aLetter ∈ (Q.toSentence[2]'h2s).val at ha_in
        rw [hx, List.mem_singleton] at ha_in
        rw [hx, ha_in]
      have hsorted := List.pairwise_iff_getElem.mp Q.sorted 1 2 h1s h2s (by decide)
      have hle_words : wA ≤ wC := by
        have h1 : Q.toSentence[1]'h1s = wC := NonemptyWord.ext hval1
        have h2 : Q.toSentence[2]'h2s = wA := NonemptyWord.ext hval2
        rwa [h1, h2] at hsorted
      exact absurd hle_words (by decide)
    · have h10 : T 1 0 = 1 := by
        by_contra hne
        rw [ex2610_content_apply, ht00, h01, h02] at hc1
        simp only [zero_ne_one, ↓reduceIte, zero_add, hne] at hc1
        have : (if T 1 1 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      have h11 : T 1 1 = 1 := by
        by_contra hne
        rw [ex2610_content_apply, ht00, h01, h02, h10] at hc1
        simp [hne] at hc1
      have hQlen2 : Q.length = 2 := by
        by_contra hne2
        have hQlen_ge3 : 3 ≤ Q.length := by omega
        have hc2_pos : 0 < T.content 2 := by
          rw [hcnt, Q.diagram_rowLen_of_lt hQlen_ge3]
          exact (Q.toSentence[2]'(show 2 < Q.toSentence.length from hQlen_ge3)).size_pos
        have hle := Finset.sum_le_sum_of_subset (f := T.content) (Finset.range_mono hQlen_ge3)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1] at hle
        omega
      have hQslen : List.length Q.toSentence = 2 := by
        rw [← Sentence.length_eq_list_length, ← Q.length_def]; exact hQlen2
      have hTeq : T = SemistandardYoungTableau.highestWeight ex2610P.diagram := by
        ext r c
        by_cases hrc : (r, c) ∈ ex2610P.diagram
        · rw [mem_ex2610P_diagram_iff] at hrc
          rcases hrc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
          · rcases c with _ | _ | _ | c
            · simp [SemistandardYoungTableau.highestWeight_apply, mem_ex2610P_diagram_iff, ht00]
            · simp [SemistandardYoungTableau.highestWeight_apply, mem_ex2610P_diagram_iff, h01]
            · simp [SemistandardYoungTableau.highestWeight_apply, mem_ex2610P_diagram_iff, h02]
            · omega
          · rcases c with _ | _ | c
            · simp [SemistandardYoungTableau.highestWeight_apply, mem_ex2610P_diagram_iff, h10]
            · simp [SemistandardYoungTableau.highestWeight_apply, mem_ex2610P_diagram_iff, h11]
            · omega
        · rw [T.zeros hrc, (SemistandardYoungTableau.highestWeight ex2610P.diagram).zeros hrc]
      subst hTeq
      refine Or.inl ⟨?_, rfl⟩
      apply PSentence.ext
      refine List.ext_getElem (by rw [hQslen]; rfl) fun i hiQ hiP ↦ ?_
      apply NonemptyWord.ext
      exact (h.2 ⟨i, hiQ⟩).symm.trans ((cssytHasType_highestWeight ex2610P).2 ⟨i, hiP⟩)

/-- Example 5.3: `\mathcal{K}_{(abb, ca), (abb, ca)} = 1`. -/
theorem coloredKostka_ex2610P_self :
    coloredKostka ex2610P ex2610P.toSentence = 1 :=
  coloredKostka_self ex2610P

/-- Example 5.3: `\mathcal{K}_{(abb, ca), (ab, cb, a)} = 1`. -/
theorem coloredKostka_ex2610P_q2 :
    coloredKostka ex2610P ex2610Q2.toSentence = 1 := by
  rw [coloredKostka_eq_one_iff]
  refine ⟨ex2610T2, ex2610T2_hasType, fun T hT ↦ ?_⟩
  rcases ex2610_classify hT with ⟨hQ, _⟩ | ⟨_, hTeq⟩ | ⟨hQ, _⟩
  · exact absurd hQ ex2610P_ne_q2.symm
  · exact hTeq
  · exact absurd hQ ex2610Q2_ne_q3

/-- Example 5.3: `\mathcal{K}_{(abb, ca), (ab, ca, b)} = 1`. -/
theorem coloredKostka_ex2610P_q3 :
    coloredKostka ex2610P ex2610Q3.toSentence = 1 := by
  rw [coloredKostka_eq_one_iff]
  refine ⟨ex2610T3, ex2610T3_hasType, fun T hT ↦ ?_⟩
  rcases ex2610_classify hT with ⟨hQ, _⟩ | ⟨hQ, _⟩ | ⟨_, hTeq⟩
  · exact absurd hQ ex2610P_ne_q3.symm
  · exact absurd hQ ex2610Q2_ne_q3.symm
  · exact hTeq

/-- Example 5.3: `\mathcal{K}_{(abb, ca), Q} = 0` for every p-sentence `Q` outside
`{(abb, ca), (ab, cb, a), (ab, ca, b)}`. -/
theorem coloredKostka_ex2610P_eq_zero_of_not_mem {Q : PSentence (Fin 3)}
    (h1 : Q ≠ ex2610P) (h2 : Q ≠ ex2610Q2) (h3 : Q ≠ ex2610Q3) :
    coloredKostka ex2610P Q.toSentence = 0 := by
  by_contra hne
  obtain ⟨T, hT⟩ := (coloredKostka_ne_zero_iff ex2610P Q.toSentence).mp hne
  rcases ex2610_classify hT with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩
  · exact h1 hq
  · exact h2 hq
  · exact h3 hq

end Example2610

/-! #### Example 5.7: Shape `(3, 2)` over `Unit` -/

section Example2657

private def u1 : NonemptyWord Unit := NonemptyWord.replicate () 1 (by omega)
private def u2 : NonemptyWord Unit := NonemptyWord.replicate () 2 (by omega)
private def u3 : NonemptyWord Unit := NonemptyWord.replicate () 3 (by omega)

/-- The p-sentence `(aaa, aa)` over `Unit`. -/
@[expose] def ex2657P32 : PSentence Unit where
  toSentence := [NonemptyWord.replicate () 3 (by omega), NonemptyWord.replicate () 2 (by omega)]
  sorted := by
    rw [List.pairwise_cons]
    exact ⟨fun w hw ↦ by
      simp only [List.mem_singleton] at hw
      subst hw
      exact (NonemptyWord.lt_of_size_lt (by decide : u2.size < u3.size)).le,
      List.pairwise_singleton _ _⟩

/-- The p-sentence `(aa, aa, a)` over `Unit`. -/
@[expose] def ex2657Q221 : PSentence Unit where
  toSentence :=
    [NonemptyWord.replicate () 2 (by omega), NonemptyWord.replicate () 2 (by omega),
      NonemptyWord.replicate () 1 (by omega)]
  sorted := by
    refine List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_,
      List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact le_rfl
      · exact (NonemptyWord.lt_of_size_lt (by decide : u1.size < u2.size)).le
    · simp only [List.mem_singleton] at hw
      subst hw
      exact (NonemptyWord.lt_of_size_lt (by decide : u1.size < u2.size)).le

/-- The p-sentence `(aa, a, a, a)` over `Unit`. -/
@[expose] def ex2657Q2111 : PSentence Unit where
  toSentence :=
    [NonemptyWord.replicate () 2 (by omega), NonemptyWord.replicate () 1 (by omega),
      NonemptyWord.replicate () 1 (by omega), NonemptyWord.replicate () 1 (by omega)]
  sorted := by
    refine List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_,
      List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact (NonemptyWord.lt_of_size_lt (by decide : u1.size < u2.size)).le
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact le_rfl
    · simp only [List.mem_singleton] at hw
      subst hw; exact le_rfl

/-- The p-sentence `(a, a, a, a, a)` over `Unit`. -/
@[expose] def ex2657Q11111 : PSentence Unit where
  toSentence := List.replicate 5 (NonemptyWord.replicate () 1 (by omega))
  sorted := List.pairwise_replicate.mpr (Or.inr le_rfl)

@[simp] theorem ex2657P32_size : ex2657P32.size = 5 := rfl
@[simp] theorem ex2657Q221_size : ex2657Q221.size = 5 := rfl
@[simp] theorem ex2657Q2111_size : ex2657Q2111.size = 5 := rfl
@[simp] theorem ex2657Q11111_size : ex2657Q11111.size = 5 := rfl

private lemma mem_ex2657P32_diagram_iff {r c : ℕ} :
    (r, c) ∈ ex2657P32.diagram ↔ (r = 0 ∧ c < 3) ∨ (r = 1 ∧ c < 2) := by
  rw [PSentence.mem_diagram_iff]
  change (∃ hr : r < 2, c < ([u3, u2][r]'hr).size) ↔ _
  constructor
  · rintro ⟨hr, hc⟩
    rcases r with _ | _ | r
    · exact Or.inl ⟨rfl, hc⟩
    · exact Or.inr ⟨rfl, hc⟩
    · omega
  · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · exact ⟨by omega, hc⟩
    · exact ⟨by omega, hc⟩

private lemma ex2657P32_cells :
    ex2657P32.diagram.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, mem_ex2657P32_diagram_iff, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

private def makeEx2657SSYT (t00 t01 t02 t10 t11 : ℕ)
    (h01 : t00 ≤ t01) (h12 : t01 ≤ t02) (h101 : t10 ≤ t11)
    (hc0 : t00 < t10) (hc1 : t01 < t11) : CSSYT Unit ex2657P32 where
  entry r c :=
    if r = 0 then
      if c = 0 then t00 else if c = 1 then t01 else if c = 2 then t02 else 0
    else if r = 1 then
      if c = 0 then t10 else if c = 1 then t11 else 0
    else 0
  row_weak' {i j₁ j₂} hj hcell := by
    rw [mem_ex2657P32_diagram_iff] at hcell
    rcases hcell with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases j₂ with _ | _ | _ | j₂ <;> rcases j₁ with _ | _ | _ | j₁ <;>
        simp_all <;> omega
    · rcases j₂ with _ | _ | j₂ <;> rcases j₁ with _ | _ | j₁ <;>
        simp_all
  col_strict' {i₁ i₂ j} hi hcell := by
    rw [mem_ex2657P32_diagram_iff] at hcell
    rcases hcell with ⟨rfl, _⟩ | ⟨rfl, hc⟩
    · omega
    · have hi0 : i₁ = 0 := by omega
      subst hi0
      rcases j with _ | _ | j <;> simp_all
  zeros' {i j} hnot := by
    rw [mem_ex2657P32_diagram_iff] at hnot
    by_cases hi0 : i = 0
    · subst hi0
      have hj : 3 ≤ j := by omega
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
    · by_cases hi1 : i = 1
      · subst hi1
        have hj : 2 ≤ j := by omega
        simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
      · simp [hi0, hi1]

private lemma makeEx2657SSYT_apply (t00 t01 t02 t10 t11 : ℕ)
    {h01 h12 h101 hc0 hc1} (r c : ℕ) :
    (makeEx2657SSYT t00 t01 t02 t10 t11 h01 h12 h101 hc0 hc1) r c =
      if r = 0 then
        if c = 0 then t00 else if c = 1 then t01 else if c = 2 then t02 else 0
      else if r = 1 then
        if c = 0 then t10 else if c = 1 then t11 else 0
      else 0 := rfl

private lemma ex2657_bounds (T : CSSYT Unit ex2657P32) :
    T 0 0 ≤ T 0 1 ∧ T 0 1 ≤ T 0 2 ∧ T 1 0 ≤ T 1 1 ∧ T 0 0 < T 1 0 ∧ T 0 1 < T 1 1 :=
  ⟨T.row_weak (by decide) (mem_ex2657P32_diagram_iff.mpr (.inl ⟨rfl, by omega⟩)),
    T.row_weak (by decide) (mem_ex2657P32_diagram_iff.mpr (.inl ⟨rfl, by omega⟩)),
    T.row_weak (by decide) (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩)),
    T.col_strict (by decide) (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩)),
    T.col_strict (by decide) (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))⟩

private lemma ex2657_content_apply (T : CSSYT Unit ex2657P32) (i : ℕ) :
    T.content i =
      (if T 0 0 = i then 1 else 0) + (if T 0 1 = i then 1 else 0) +
      (if T 0 2 = i then 1 else 0) + (if T 1 0 = i then 1 else 0) +
      (if T 1 1 = i then 1 else 0) := by
  rw [SemistandardYoungTableau.content_apply, ex2657P32_cells, Finset.card_filter]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  omega

private lemma ex2657_cssyt_ext {T S : CSSYT Unit ex2657P32}
    (e00 : T 0 0 = S 0 0) (e01 : T 0 1 = S 0 1) (e02 : T 0 2 = S 0 2)
    (e10 : T 1 0 = S 1 0) (e11 : T 1 1 = S 1 1) : T = S := by
  ext r c
  by_cases hrc : (r, c) ∈ ex2657P32.diagram
  · rw [mem_ex2657P32_diagram_iff] at hrc
    rcases hrc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases c with _ | _ | _ | c <;> [exact e00; exact e01; exact e02; omega]
    · rcases c with _ | _ | c <;> [exact e10; exact e11; omega]
  · rw [T.zeros hrc, S.zeros hrc]

private lemma ex2657_entry_00_eq_zero {T : CSSYT Unit ex2657P32}
    (hc0 : 0 < T.content 0) : T 0 0 = 0 := by
  rcases ex2657_bounds T with ⟨h01, h12, h101, hcol0, hcol1⟩
  rw [ex2657_content_apply] at hc0
  by_contra hne
  have h01' : T 0 1 ≠ 0 := by omega
  have h02' : T 0 2 ≠ 0 := by omega
  have h10' : T 1 0 ≠ 0 := by omega
  have h11' : T 1 1 ≠ 0 := by omega
  simp [hne, h01', h02', h10', h11'] at hc0

private lemma makeEx2657_hasType_of_content {t00 t01 t02 t10 t11 : ℕ}
    {h01 h12 h101 hc0 hc1} {Q : PSentence Unit}
    (h : ⇑(makeEx2657SSYT t00 t01 t02 t10 t11 h01 h12 h101 hc0 hc1).content = Q.diagram.rowLen) :
    cssytHasType ex2657P32 (makeEx2657SSYT t00 t01 t02 t10 t11 h01 h12 h101 hc0 hc1)
      Q.toSentence :=
  (cssytHasType_iff_content_eq_rowLen ex2657P32 Q _).mpr h

private lemma ex2657Q221_rowLen (i : ℕ) :
    ex2657Q221.diagram.rowLen i =
      if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 1 else 0 := by
  rcases i with _ | _ | _ | i
  · rw [ex2657Q221.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q221.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q221.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q221.diagram_rowLen_of_ge (show ex2657Q221.length ≤ i + 3 by
      have : ex2657Q221.length = 3 := rfl; omega)]
    rfl

private lemma ex2657Q2111_rowLen (i : ℕ) :
    ex2657Q2111.diagram.rowLen i =
      if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0 := by
  rcases i with _ | _ | _ | _ | i
  · rw [ex2657Q2111.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q2111.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q2111.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q2111.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q2111.diagram_rowLen_of_ge (show ex2657Q2111.length ≤ i + 4 by
      have : ex2657Q2111.length = 4 := rfl; omega)]
    rfl

private lemma ex2657Q11111_rowLen (i : ℕ) :
    ex2657Q11111.diagram.rowLen i = if i < 5 then 1 else 0 := by
  by_cases hi : i < 5
  · rw [ex2657Q11111.diagram_rowLen_of_lt hi]
    simp only [hi, ↓reduceIte]
    rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega
  · rw [ex2657Q11111.diagram_rowLen_of_ge (show ex2657Q11111.length ≤ i by
      have : ex2657Q11111.length = 5 := rfl; omega)]
    simp only [hi, ↓reduceIte]

/-- Example 5.7: `\mathcal{K}_{(aaa, aa), (aaa, aa)} = 1`. -/
theorem coloredKostka_ex2657_32 :
    coloredKostka ex2657P32 ex2657P32.toSentence = 1 :=
  coloredKostka_self ex2657P32

/-- Example 5.7: `\mathcal{K}_{(aaa, aa), (aa, aa, a)} = 2`. -/
theorem coloredKostka_ex2657_221 :
    coloredKostka ex2657P32 ex2657Q221.toSentence = 2 := by
  let T₁ := makeEx2657SSYT 0 0 1 1 2 le_rfl (by decide) (by decide) (by decide) (by decide)
  let T₂ := makeEx2657SSYT 0 0 2 1 1 le_rfl (by decide) le_rfl (by decide) (by decide)
  have hT₁ : cssytHasType ex2657P32 T₁ ex2657Q221.toSentence := by
    apply makeEx2657_hasType_of_content
    funext i
    rw [ex2657_content_apply, ex2657Q221_rowLen]
    rcases i with _ | _ | _ | i <;> simp [makeEx2657SSYT_apply]
  have hT₂ : cssytHasType ex2657P32 T₂ ex2657Q221.toSentence := by
    apply makeEx2657_hasType_of_content
    funext i
    rw [ex2657_content_apply, ex2657Q221_rowLen]
    rcases i with _ | _ | _ | i <;> simp [makeEx2657SSYT_apply]
  have heq : {T : CSSYT Unit ex2657P32 // cssytHasType ex2657P32 T ex2657Q221.toSentence} ≃
      Fin 2 :=
    { toFun := fun T ↦ if T.1 0 2 = 1 then 0 else 1
      invFun := fun k ↦ if k = 0 then ⟨T₁, hT₁⟩ else ⟨T₂, hT₂⟩
      left_inv := by
        rintro ⟨T, hT⟩
        have hc := content_eq_diagram_rowLen_of_cssytHasType hT
        have hc0 : T.content 0 = 2 := by rw [hc, ex2657Q221_rowLen]; rfl
        have hc1 : T.content 1 = 2 := by rw [hc, ex2657Q221_rowLen]; rfl
        have hc2 : T.content 2 = 1 := by rw [hc, ex2657Q221_rowLen]; rfl
        have e00 : T 0 0 = 0 := ex2657_entry_00_eq_zero (by omega)
        rcases ex2657_bounds T with ⟨h01, h12, h101, hcol0, hcol1⟩
        have h02_lt : T 0 2 < 3 :=
          hT.1 0 2 (mem_ex2657P32_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
        have h10_lt : T 1 0 < 3 :=
          hT.1 1 0 (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
        have h11_lt : T 1 1 < 3 :=
          hT.1 1 1 (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
        rw [ex2657_content_apply] at hc0 hc1 hc2
        have e01 : T 0 1 = 0 := by
          by_contra hne
          have h02' : T 0 2 ≠ 0 := by omega
          have h10' : T 1 0 ≠ 0 := by omega
          have h11' : T 1 1 ≠ 0 := by omega
          simp [e00, hne, h02', h10', h11'] at hc0
        rw [e00, e01] at hc0 hc1 hc2
        simp only [↓reduceIte, zero_ne_one] at hc0 hc1
        simp only [show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_add] at hc2
        by_cases h02 : T 0 2 = 1
        · simp only [h02, ↓reduceIte]
          rw [h02] at hc1 hc2
          simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by decide, zero_add] at hc1 hc2
          have e10 : T 1 0 = 1 := by
            by_contra hne
            have h10_2 : T 1 0 = 2 := by omega
            have h11_2 : T 1 1 = 2 := by omega
            simp [h10_2, h11_2] at hc1
          have e11 : T 1 1 = 2 := by
            have h11_ne1 : T 1 1 ≠ 1 := fun h1 ↦ by simp only [e10, h1, ↓reduceIte] at hc1; omega
            omega
          ext1; symm; exact ex2657_cssyt_ext e00 e01 h02 e10 e11
        · have e02 : T 0 2 = 2 := by
            have h02_ne0 : T 0 2 ≠ 0 := fun h0 ↦ by simp only [h0, ↓reduceIte] at hc0; omega
            omega
          simp only [h02, ↓reduceIte]
          rw [e02] at hc1 hc2
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at hc1 hc2
          have e10 : T 1 0 = 1 := by
            by_contra hne
            have h10_2 : T 1 0 = 2 := by omega
            have h11_2 : T 1 1 = 2 := by omega
            simp [h10_2, h11_2] at hc1
          have e11 : T 1 1 = 1 := by
            have h11_ne2 : T 1 1 ≠ 2 := fun h2 ↦ by simp only [e10, h2, ↓reduceIte] at hc2; omega
            omega
          ext1; symm; exact ex2657_cssyt_ext e00 e01 e02 e10 e11
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  rw [coloredKostka_eq_natCard, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Example 5.7: `\mathcal{K}_{(aaa, aa), (aa, a, a, a)} = 3`. -/
theorem coloredKostka_ex2657_2111 :
    coloredKostka ex2657P32 ex2657Q2111.toSentence = 3 := by
  let T₁ := makeEx2657SSYT 0 0 1 2 3 le_rfl (by decide) (by decide) (by decide) (by decide)
  let T₂ := makeEx2657SSYT 0 0 2 1 3 le_rfl (by decide) (by decide) (by decide) (by decide)
  let T₃ := makeEx2657SSYT 0 0 3 1 2 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hT (T : CSSYT Unit ex2657P32) (h00 : T 0 0 = 0) (h01 : T 0 1 = 0)
      (h123 : T 0 2 = 1 ∧ T 1 0 = 2 ∧ T 1 1 = 3 ∨
        T 0 2 = 2 ∧ T 1 0 = 1 ∧ T 1 1 = 3 ∨
        T 0 2 = 3 ∧ T 1 0 = 1 ∧ T 1 1 = 2) :
      cssytHasType ex2657P32 T ex2657Q2111.toSentence := by
    rw [cssytHasType_iff_content_eq_rowLen]
    funext i
    rw [ex2657_content_apply, ex2657Q2111_rowLen, h00, h01]
    rcases i with _ | _ | _ | _ | i <;>
      rcases h123 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> simp [e1, e2, e3]
  have hT₁ : cssytHasType ex2657P32 T₁ ex2657Q2111.toSentence :=
    hT T₁ rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
  have hT₂ : cssytHasType ex2657P32 T₂ ex2657Q2111.toSentence :=
    hT T₂ rfl rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have hT₃ : cssytHasType ex2657P32 T₃ ex2657Q2111.toSentence :=
    hT T₃ rfl rfl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have heq : {T : CSSYT Unit ex2657P32 // cssytHasType ex2657P32 T ex2657Q2111.toSentence} ≃
      Fin 3 :=
    { toFun := fun T ↦ if T.1 0 2 = 1 then 0 else if T.1 0 2 = 2 then 1 else 2
      invFun := fun k ↦ if k = 0 then ⟨T₁, hT₁⟩ else if k = 1 then ⟨T₂, hT₂⟩ else ⟨T₃, hT₃⟩
      left_inv := by
        rintro ⟨T, hT'⟩
        have hc := content_eq_diagram_rowLen_of_cssytHasType hT'
        have hc0 : T.content 0 = 2 := by rw [hc, ex2657Q2111_rowLen]; rfl
        have hc1 : T.content 1 = 1 := by rw [hc, ex2657Q2111_rowLen]; rfl
        have hc2 : T.content 2 = 1 := by rw [hc, ex2657Q2111_rowLen]; rfl
        have hc3 : T.content 3 = 1 := by rw [hc, ex2657Q2111_rowLen]; rfl
        have e00 : T 0 0 = 0 := ex2657_entry_00_eq_zero (by omega)
        rcases ex2657_bounds T with ⟨h01, h12, h101, hcol0, hcol1⟩
        have h02_lt : T 0 2 < 4 :=
          hT'.1 0 2 (mem_ex2657P32_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
        have h10_lt : T 1 0 < 4 :=
          hT'.1 1 0 (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
        have h11_lt : T 1 1 < 4 :=
          hT'.1 1 1 (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
        rw [ex2657_content_apply] at hc0 hc1 hc2 hc3
        have e01 : T 0 1 = 0 := by
          by_contra hne
          have h02' : T 0 2 ≠ 0 := by omega
          have h10' : T 1 0 ≠ 0 := by omega
          have h11' : T 1 1 ≠ 0 := by omega
          simp [e00, hne, h02', h10', h11'] at hc0
        rw [e00, e01] at hc0 hc1 hc2 hc3
        simp only [↓reduceIte, zero_ne_one] at hc0 hc1
        simp only [show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_add] at hc2
        simp only [show (0 : ℕ) ≠ 3 by omega, ↓reduceIte, zero_add] at hc3
        have h02_ne0 : T 0 2 ≠ 0 := fun h0 ↦ by simp only [h0, ↓reduceIte] at hc0; omega
        rcases (by omega : T 0 2 = 1 ∨ T 0 2 = 2 ∨ T 0 2 = 3) with h02 | h02 | h02
        · simp only [h02, ↓reduceIte]
          rw [h02] at hc1 hc2 hc3
          simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
            zero_add] at hc1 hc2 hc3
          have h10_ne1 : T 1 0 ≠ 1 := fun h1 ↦ by simp only [h1, ↓reduceIte] at hc1; omega
          have h11_ne1 : T 1 1 ≠ 1 := fun h1 ↦ by simp only [h1, ↓reduceIte] at hc1; omega
          have e10 : T 1 0 = 2 := by
            by_contra hne
            have h10_3 : T 1 0 = 3 := by omega
            have h11_3 : T 1 1 = 3 := by omega
            simp [h10_3, h11_3] at hc2
          have e11 : T 1 1 = 3 := by
            have h11_ne2 : T 1 1 ≠ 2 := fun h2 ↦ by simp only [e10, h2, ↓reduceIte] at hc2; omega
            omega
          ext1; symm; exact ex2657_cssyt_ext e00 e01 h02 e10 e11
        · simp only [h02, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
          rw [h02] at hc1 hc2 hc3
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide,
            zero_add] at hc1 hc2 hc3
          have h10_ne2 : T 1 0 ≠ 2 := fun h2 ↦ by simp only [h2, ↓reduceIte] at hc2; omega
          have h11_ne2 : T 1 1 ≠ 2 := fun h2 ↦ by simp only [h2, ↓reduceIte] at hc2; omega
          have e10 : T 1 0 = 1 := by
            by_contra hne
            have h10_3 : T 1 0 = 3 := by omega
            have h11_3 : T 1 1 = 3 := by omega
            simp [h10_3, h11_3] at hc1
          have e11 : T 1 1 = 3 := by
            have h11_ne1 : T 1 1 ≠ 1 := fun h1 ↦ by simp only [e10, h1, ↓reduceIte] at hc1; omega
            omega
          ext1; symm; exact ex2657_cssyt_ext e00 e01 h02 e10 e11
        · simp only [h02, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          rw [h02] at hc1 hc2 hc3
          simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
            zero_add] at hc1 hc2 hc3
          have h10_ne3 : T 1 0 ≠ 3 := fun h3 ↦ by simp only [h3, ↓reduceIte] at hc3; omega
          have h11_ne3 : T 1 1 ≠ 3 := fun h3 ↦ by simp only [h3, ↓reduceIte] at hc3; omega
          have e10 : T 1 0 = 1 := by
            by_contra hne
            have h10_2 : T 1 0 = 2 := by omega
            have h11_2 : T 1 1 = 2 := by omega
            simp [h10_2, h11_2] at hc1
          have e11 : T 1 1 = 2 := by
            have h11_ne1 : T 1 1 ≠ 1 := fun h1 ↦ by simp only [e10, h1, ↓reduceIte] at hc1; omega
            omega
          ext1; symm; exact ex2657_cssyt_ext e00 e01 h02 e10 e11
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  rw [coloredKostka_eq_natCard, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Example 5.7: `\mathcal{K}_{(aaa, aa), (a, a, a, a, a)} = 5`. -/
theorem coloredKostka_ex2657_11111 :
    coloredKostka ex2657P32 ex2657Q11111.toSentence = 5 := by
  let T₀ := makeEx2657SSYT 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  let T₁ := makeEx2657SSYT 0 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  let T₂ := makeEx2657SSYT 0 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  let T₃ := makeEx2657SSYT 0 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  let T₄ := makeEx2657SSYT 0 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT (T : CSSYT Unit ex2657P32) (h00 : T 0 0 = 0)
      (hc : (T 0 1 = 1 ∧ T 0 2 = 2 ∧ T 1 0 = 3 ∧ T 1 1 = 4) ∨
        (T 0 1 = 1 ∧ T 0 2 = 3 ∧ T 1 0 = 2 ∧ T 1 1 = 4) ∨
        (T 0 1 = 1 ∧ T 0 2 = 4 ∧ T 1 0 = 2 ∧ T 1 1 = 3) ∨
        (T 0 1 = 2 ∧ T 0 2 = 3 ∧ T 1 0 = 1 ∧ T 1 1 = 4) ∨
        (T 0 1 = 2 ∧ T 0 2 = 4 ∧ T 1 0 = 1 ∧ T 1 1 = 3)) :
      cssytHasType ex2657P32 T ex2657Q11111.toSentence := by
    rw [cssytHasType_iff_content_eq_rowLen]
    funext i
    rw [ex2657_content_apply, ex2657Q11111_rowLen, h00]
    rcases i with _ | _ | _ | _ | _ | i <;>
      rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
        simp [a, b, c, d]
  have hT₀ := hT T₀ rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have hT₁ := hT T₁ rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  have hT₂ := hT T₂ rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
  have hT₃ := hT T₃ rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
  have hT₄ := hT T₄ rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))
  have heq : {T : CSSYT Unit ex2657P32 // cssytHasType ex2657P32 T ex2657Q11111.toSentence} ≃
      Fin 5 :=
    { toFun := fun T ↦
        if T.1 0 1 = 1 then
          if T.1 0 2 = 2 then 0 else if T.1 0 2 = 3 then 1 else 2
        else
          if T.1 0 2 = 3 then 3 else 4
      invFun := fun k ↦
        if k = 0 then ⟨T₀, hT₀⟩ else if k = 1 then ⟨T₁, hT₁⟩ else
          if k = 2 then ⟨T₂, hT₂⟩ else if k = 3 then ⟨T₃, hT₃⟩ else ⟨T₄, hT₄⟩
      left_inv := by
        rintro ⟨T, hT'⟩
        have hc := content_eq_diagram_rowLen_of_cssytHasType hT'
        have hc0 : T.content 0 = 1 := by rw [hc, ex2657Q11111_rowLen]; rfl
        have hc1 : T.content 1 = 1 := by rw [hc, ex2657Q11111_rowLen]; rfl
        have hc2 : T.content 2 = 1 := by rw [hc, ex2657Q11111_rowLen]; rfl
        have hc3 : T.content 3 = 1 := by rw [hc, ex2657Q11111_rowLen]; rfl
        have hc4 : T.content 4 = 1 := by rw [hc, ex2657Q11111_rowLen]; rfl
        have e00 : T 0 0 = 0 := ex2657_entry_00_eq_zero (by omega)
        rcases ex2657_bounds T with ⟨h01, h12, h101, hcol0, hcol1⟩
        have h01_lt : T 0 1 < 5 :=
          hT'.1 0 1 (mem_ex2657P32_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
        have h02_lt : T 0 2 < 5 :=
          hT'.1 0 2 (mem_ex2657P32_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
        have h10_lt : T 1 0 < 5 :=
          hT'.1 1 0 (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
        have h11_lt : T 1 1 < 5 :=
          hT'.1 1 1 (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
        rw [ex2657_content_apply] at hc0 hc1 hc2 hc3 hc4
        rw [e00] at hc0 hc1 hc2 hc3 hc4
        simp only [↓reduceIte, zero_ne_one, zero_add] at hc0 hc1
        simp only [show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_add] at hc2
        simp only [show (0 : ℕ) ≠ 3 by omega, ↓reduceIte, zero_add] at hc3
        simp only [show (0 : ℕ) ≠ 4 by omega, ↓reduceIte, zero_add] at hc4
        have h01_ne0 : T 0 1 ≠ 0 := fun h0 ↦ by simp only [h0, ↓reduceIte] at hc0; omega
        have h02_ne0 : T 0 2 ≠ 0 := fun h0 ↦ by simp only [h0, ↓reduceIte] at hc0; omega
        have h10_ne0 : T 1 0 ≠ 0 := fun h0 ↦ by simp only [h0, ↓reduceIte] at hc0; omega
        have h11_ne0 : T 1 1 ≠ 0 := fun h0 ↦ by simp only [h0, ↓reduceIte] at hc0; omega
        by_cases h01_eq1 : T 0 1 = 1
        · simp only [h01_eq1, ↓reduceIte]
          rw [h01_eq1] at hc1 hc2 hc3 hc4
          simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
            show (1 : ℕ) ≠ 4 by decide, zero_add] at hc1 hc2 hc3 hc4
          have h02_ne1 : T 0 2 ≠ 1 := fun h1 ↦ by simp only [h1, ↓reduceIte] at hc1; omega
          have h10_ne1 : T 1 0 ≠ 1 := fun h1 ↦ by simp only [h1, ↓reduceIte] at hc1; omega
          have h11_ne1 : T 1 1 ≠ 1 := fun h1 ↦ by simp only [h1, ↓reduceIte] at hc1; omega
          rcases (by omega : T 0 2 = 2 ∨ T 0 2 = 3 ∨ T 0 2 = 4) with h02 | h02 | h02
          · simp only [h02, ↓reduceIte]
            rw [h02] at hc2 hc3 hc4
            simp only [↓reduceIte, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
              zero_add] at hc2 hc3 hc4
            have h10_ne2 : T 1 0 ≠ 2 := fun h2 ↦ by simp only [h2, ↓reduceIte] at hc2; omega
            have h11_ne2 : T 1 1 ≠ 2 := fun h2 ↦ by simp only [h2, ↓reduceIte] at hc2; omega
            have e10 : T 1 0 = 3 := by
              by_contra hne3
              have h10_4 : T 1 0 = 4 := by omega
              have h11_4 : T 1 1 = 4 := by omega
              rw [h10_4, h11_4] at hc3; simp at hc3
            have e11 : T 1 1 = 4 := by
              have h11_ne3 : T 1 1 ≠ 3 := fun h3 ↦ by simp only [e10, h3, ↓reduceIte] at hc3; omega
              omega
            ext1; symm; exact ex2657_cssyt_ext e00 h01_eq1 h02 e10 e11
          · simp only [h02, ↓reduceIte, show (3 : ℕ) ≠ 2 by decide]
            rw [h02] at hc2 hc3 hc4
            simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, show (3 : ℕ) ≠ 4 by decide,
              zero_add] at hc2 hc3 hc4
            have h10_ne3 : T 1 0 ≠ 3 := fun h3 ↦ by simp only [h3, ↓reduceIte] at hc3; omega
            have h11_ne3 : T 1 1 ≠ 3 := fun h3 ↦ by simp only [h3, ↓reduceIte] at hc3; omega
            have e10 : T 1 0 = 2 := by
              by_contra hne2
              have h10_4 : T 1 0 = 4 := by omega
              have h11_4 : T 1 1 = 4 := by omega
              rw [h10_4, h11_4] at hc2; simp at hc2
            have e11 : T 1 1 = 4 := by
              have h11_ne2 : T 1 1 ≠ 2 := fun h2 ↦ by simp only [e10, h2, ↓reduceIte] at hc2; omega
              omega
            ext1; symm; exact ex2657_cssyt_ext e00 h01_eq1 h02 e10 e11
          · simp only [h02, ↓reduceIte, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
            rw [h02] at hc2 hc3 hc4
            simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
              zero_add] at hc2 hc3 hc4
            have h10_ne4 : T 1 0 ≠ 4 := fun h4 ↦ by simp only [h4, ↓reduceIte] at hc4; omega
            have h11_ne4 : T 1 1 ≠ 4 := fun h4 ↦ by simp only [h4, ↓reduceIte] at hc4; omega
            have e10 : T 1 0 = 2 := by
              by_contra hne2
              have h10_3 : T 1 0 = 3 := by omega
              have h11_3 : T 1 1 = 3 := by omega
              rw [h10_3, h11_3] at hc2; simp at hc2
            have e11 : T 1 1 = 3 := by
              have h11_ne2 : T 1 1 ≠ 2 := fun h2 ↦ by simp only [e10, h2, ↓reduceIte] at hc2; omega
              omega
            ext1; symm; exact ex2657_cssyt_ext e00 h01_eq1 h02 e10 e11
        · have e10 : T 1 0 = 1 := by
            by_contra hne1
            have h01_ge2 : 2 ≤ T 0 1 := by omega
            have h02_ne1 : T 0 2 ≠ 1 := by omega
            have h11_ne1 : T 1 1 ≠ 1 := by omega
            simp [h01_eq1, h02_ne1, hne1, h11_ne1] at hc1
          rw [e10] at hc1 hc2 hc3 hc4
          simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
            show (1 : ℕ) ≠ 4 by decide] at hc1 hc2 hc3 hc4
          have h01_ne1 : T 0 1 ≠ 1 := h01_eq1
          have h02_ne1 : T 0 2 ≠ 1 := fun h1 ↦ by simp only [h01_ne1, h1, ↓reduceIte] at hc1; omega
          have h11_ne1 : T 1 1 ≠ 1 := fun h1 ↦ by simp only [h01_ne1, h1, ↓reduceIte] at hc1; omega
          have e01 : T 0 1 = 2 := by
            by_contra hne2
            have h01_ge3 : 3 ≤ T 0 1 := by omega
            have h02_ne2 : T 0 2 ≠ 2 := by omega
            have h11_ne2 : T 1 1 ≠ 2 := by omega
            simp [hne2, h02_ne2, h11_ne2] at hc2
          rw [e01] at hc2 hc3 hc4
          simp only [↓reduceIte, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
            zero_add] at hc2 hc3 hc4
          have h02_ne2 : T 0 2 ≠ 2 := fun h2 ↦ by simp only [h2, ↓reduceIte] at hc2; omega
          have h11_ne2 : T 1 1 ≠ 2 := fun h2 ↦ by simp only [h2, ↓reduceIte] at hc2; omega
          simp only [h01_eq1, ↓reduceIte]
          by_cases h02_eq3 : T 0 2 = 3
          · simp only [h02_eq3, ↓reduceIte]
            rw [h02_eq3] at hc3 hc4
            simp only [↓reduceIte, show (3 : ℕ) ≠ 4 by decide, zero_add] at hc3 hc4
            have e11 : T 1 1 = 4 := by
              have h11_ne3 : T 1 1 ≠ 3 := fun h3 ↦ by simp only [h3, ↓reduceIte] at hc3; omega
              omega
            ext1; symm; exact ex2657_cssyt_ext e00 e01 h02_eq3 e10 e11
          · have e02 : T 0 2 = 4 := by omega
            simp only [h02_eq3, ↓reduceIte]
            rw [e02] at hc3 hc4
            simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, zero_add] at hc3 hc4
            have e11 : T 1 1 = 3 := by
              have h11_ne4 : T 1 1 ≠ 4 := fun h4 ↦ by simp only [h4, ↓reduceIte] at hc4; omega
              omega
            ext1; symm; exact ex2657_cssyt_ext e00 e01 e02 e10 e11
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  rw [coloredKostka_eq_natCard, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Example 5.7 (partition Kostka numbers for `(3, 2)`): `K_{(3,2), \mu} = 1, 2, 3, 5`. -/
theorem kostkaNumber_ex2657 :
    TauCeti.kostkaNumber ex2657P32.wlPartition ex2657P32.wlPartition = 1 ∧
    TauCeti.kostkaNumber ex2657P32.wlPartition ex2657Q221.wlPartition = 2 ∧
    TauCeti.kostkaNumber ex2657P32.wlPartition ex2657Q2111.wlPartition = 3 ∧
    TauCeti.kostkaNumber ex2657P32.wlPartition ex2657Q11111.wlPartition = 5 := by
  have h1 := coloredKostka_eq_kostkaNumber ⟨ex2657P32, rfl⟩ ⟨ex2657P32, rfl⟩
  have h2 := coloredKostka_eq_kostkaNumber ⟨ex2657P32, rfl⟩ ⟨ex2657Q221, rfl⟩
  have h3 := coloredKostka_eq_kostkaNumber ⟨ex2657P32, rfl⟩ ⟨ex2657Q2111, rfl⟩
  have h5 := coloredKostka_eq_kostkaNumber ⟨ex2657P32, rfl⟩ ⟨ex2657Q11111, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h1.symm.trans coloredKostka_ex2657_32
  · exact h2.symm.trans coloredKostka_ex2657_221
  · exact h3.symm.trans coloredKostka_ex2657_2111
  · exact h5.symm.trans coloredKostka_ex2657_11111

end Example2657

end Papers.arxiv_2412_11013
