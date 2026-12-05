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

public import Papers.arxiv_2412_11013.ClassicalQSym
public import Papers.arxiv_2412_11013.ColoredTableaux
public import Papers.arxiv_2412_11013.QSymA

import Mathlib.Tactic.FinCases

/-!
# Section 2 Background Examples (`Sym`, `QSym`, Words, and Sentences)

Formal verification of all compiled Section 2.1–2.4.1 examples in Spencer Daugherty's paper
*A Hopf algebra generalization of the symmetric functions in partially commutative variables*
(`arXiv:2412.11013v1`), under standard Lean axioms.

## Main declarations

- **Classical symmetric & tableaux examples (`§2.1`)**: `ex177Lam22`, `ex177Lam1111`,
  `ex177T₁`–`ex177T₆`, `example_L177_card_ssyt`, `example_L177_weights`, `example_L177_kostka_syt`.
- **Classical quasisymmetric examples (`§2.2`)**: `example_L328_monomial_12`, `example_L328_f_3`,
  `example_L335_mul`, `example_L335_comul`.
- **Colored words, sentences & operations (`§2.4.1`)**: `example_L379_sentence`,
  `example_L388_refinements`, `example_L388_lex_chain`, `example_L393_concat_nearConcat_splits`,
  `example_L398_reverse_complement`, `example_L404_containment_flatten`, `example_L405_erratum_ne`.

## Source correspondence

- `arXiv:2412.11013v1`, Section 2:
  - Example L177 (`main.tex` L177–L190): `example_L177_card_ssyt`, `example_L177_weights`,
    `example_L177_kostka_syt`.
  - Example L328 (`main.tex` L328–L331): `example_L328_monomial_12`, `example_L328_f_3`.
  - Example L335 (`main.tex` L335–L338): `example_L335_mul`, `example_L335_comul`.
  - Example L379 (`main.tex` L379–L381): `example_L379_sentence`.
  - Example L388 (`main.tex` L388–L389): `example_L388_refinements`, `example_L388_lex_chain`.
  - Example L393 (`main.tex` L393–L394): `example_L393_concat_nearConcat_splits`.
  - Example L398 (`main.tex` L398–L400): `example_L398_reverse_complement`.
  - Example L404 (`main.tex` L404–L406): `example_L404_containment_flatten`,
    `example_L405_erratum_ne`.

## Formalization Notes

- Example L388 (`main.tex` L388) assumes `a < b < c`, opposite to the `{a, b, c}` ordering used
  in Sections 3–4 (`L476`, `L2309`, `L2337`, `L2448`).
- Example L405 (`main.tex` L405) states `I /_L K = (c, f)` for `I = (abc, def)` and `K = (a, de)`,
  whereas the left quotient of `(abc, def)` by `(a, de)` is `(bc, f)`
  (`example_L404_containment_flatten`, `example_L405_erratum_ne`); `(c, f)` corresponds to
  `K = (ab, de)`.
- Example L405 (`main.tex` L404–L406) also reuses the name `I` for `(abc, def)` and `(∅, ab, ∅, c)`.
-/

public section

namespace Papers.arxiv_2412_11013

open TensorProduct Coalgebra Finset

/-! ### Section 2.1: SSYTs and SYTs of Shape `(2, 2)` (`main.tex` L177–L190) -/

section Example177

/-- The partition `(2, 2) ⊢ 4`. -/
@[expose] def ex177Lam22 : (4 : ℕ).Partition where
  parts := {2, 2}
  parts_pos := by decide
  parts_sum := by decide

/-- The partition `(1, 1, 1, 1) ⊢ 4`. -/
@[expose] def ex177Lam1111 : (4 : ℕ).Partition where
  parts := {1, 1, 1, 1}
  parts_pos := by decide
  parts_sum := by decide

private lemma ex177Lam22_parts : ex177Lam22.parts = ({2, 2} : Multiset ℕ) := rfl
private lemma ex177Lam1111_parts : ex177Lam1111.parts = ({1, 1, 1, 1} : Multiset ℕ) := rfl

private lemma mem_ex177Lam22_diagram_iff {r c : ℕ} :
    (r, c) ∈ YoungDiagram.ofPartition ex177Lam22 ↔ (r = 0 ∧ c < 2) ∨ (r = 1 ∧ c < 2) := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition, ex177Lam22_parts]
  have hperm : (({2, 2} : Multiset ℕ).sort (· ≥ ·)).Perm [2, 2] := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; rfl
  have hsort : ({2, 2} : Multiset ℕ).sort (· ≥ ·) = [2, 2] :=
    hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by decide)
  rw [hsort]
  rcases r with _ | _ | r <;> simp

private lemma ex177_diagram_cells :
    (YoungDiagram.ofPartition ex177Lam22).cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, mem_ex177Lam22_diagram_iff, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

private def make22SSYT {D : YoungDiagram}
    (hD : ∀ {r c : ℕ}, (r, c) ∈ D ↔ (r = 0 ∧ c < 2) ∨ (r = 1 ∧ c < 2))
    (x00 x01 x10 x11 : ℕ) (h01 : x00 ≤ x01) (h23 : x10 ≤ x11)
    (h02 : x00 < x10) (h13 : x01 < x11) : SemistandardYoungTableau D where
  entry r c :=
    if r = 0 then (if c = 0 then x00 else if c = 1 then x01 else 0)
    else if r = 1 then (if c = 0 then x10 else if c = 1 then x11 else 0)
    else 0
  row_weak' {i j₁ j₂} hj hcell := by
    rw [hD] at hcell
    rcases hcell with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases j₂ with _ | _ | j₂ <;> rcases j₁ with _ | _ | j₁ <;> simp_all
    · rcases j₂ with _ | _ | j₂ <;> rcases j₁ with _ | _ | j₁ <;> simp_all
  col_strict' {i₁ i₂ j} hi hcell := by
    rw [hD] at hcell
    rcases hcell with ⟨rfl, _⟩ | ⟨rfl, hc⟩
    · omega
    · have hi0 : i₁ = 0 := by omega
      subst hi0
      rcases j with _ | _ | j <;> simp_all
  zeros' {i j} hnot := by
    rw [hD] at hnot
    by_cases hi0 : i = 0
    · subst hi0; have hj : 2 ≤ j := by omega
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
    · by_cases hi1 : i = 1
      · subst hi1; have hj : 2 ≤ j := by omega
        simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
      · simp [hi0, hi1]

private lemma make22SSYT_val {D : YoungDiagram}
    {hD : ∀ {r c : ℕ}, (r, c) ∈ D ↔ (r = 0 ∧ c < 2) ∨ (r = 1 ∧ c < 2)}
    (x00 x01 x10 x11 : ℕ) {h01 h23 h02 h13} :
    (make22SSYT hD x00 x01 x10 x11 h01 h23 h02 h13) 0 0 = x00 ∧
      (make22SSYT hD x00 x01 x10 x11 h01 h23 h02 h13) 0 1 = x01 ∧
      (make22SSYT hD x00 x01 x10 x11 h01 h23 h02 h13) 1 0 = x10 ∧
      (make22SSYT hD x00 x01 x10 x11 h01 h23 h02 h13) 1 1 = x11 :=
  ⟨rfl, rfl, rfl, rfl⟩

private def make22Bounded3 (x00 x01 x10 x11 : ℕ) (h01 : x00 ≤ x01) (h23 : x10 ≤ x11)
    (h02 : x00 < x10) (h13 : x01 < x11) (hd : x11 < 3) :
    TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) :=
  ⟨make22SSYT mem_ex177Lam22_diagram_iff x00 x01 x10 x11 h01 h23 h02 h13, fun r c hrc ↦ by
    rw [mem_ex177Lam22_diagram_iff] at hrc
    rcases hrc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases c with _ | _ | c
      · change x00 < 3; omega
      · change x01 < 3; omega
      · omega
    · rcases c with _ | _ | c
      · change x10 < 3; omega
      · change x11 < 3; omega
      · omega⟩

private lemma make22Bounded3_val (x00 x01 x10 x11 : ℕ) {h01 h23 h02 h13 hd} :
    (make22Bounded3 x00 x01 x10 x11 h01 h23 h02 h13 hd).1 0 0 = x00 ∧
      (make22Bounded3 x00 x01 x10 x11 h01 h23 h02 h13 hd).1 0 1 = x01 ∧
      (make22Bounded3 x00 x01 x10 x11 h01 h23 h02 h13 hd).1 1 0 = x10 ∧
      (make22Bounded3 x00 x01 x10 x11 h01 h23 h02 h13 hd).1 1 1 = x11 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- First of the six SSYTs of shape `(2, 2)` over `{1, 2, 3}` (`main.tex` L178). -/
def ex177T₁ : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) :=
  make22Bounded3 0 0 1 1 le_rfl le_rfl (by omega) (by omega) (by omega)

/-- Second of the six SSYTs of shape `(2, 2)` over `{1, 2, 3}` (`main.tex` L179). -/
def ex177T₂ : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) :=
  make22Bounded3 0 0 1 2 le_rfl (by omega) (by omega) (by omega) (by omega)

/-- Third of the six SSYTs of shape `(2, 2)` over `{1, 2, 3}` (`main.tex` L180). -/
def ex177T₃ : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) :=
  make22Bounded3 0 0 2 2 le_rfl le_rfl (by omega) (by omega) (by omega)

/-- Fourth of the six SSYTs of shape `(2, 2)` over `{1, 2, 3}` (`main.tex` L181). -/
def ex177T₄ : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) :=
  make22Bounded3 0 1 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Fifth of the six SSYTs of shape `(2, 2)` over `{1, 2, 3}` (`main.tex` L182). -/
def ex177T₅ : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) :=
  make22Bounded3 0 1 2 2 (by omega) le_rfl (by omega) (by omega) (by omega)

/-- Sixth of the six SSYTs of shape `(2, 2)` over `{1, 2, 3}` (`main.tex` L183). -/
def ex177T₆ : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) :=
  make22Bounded3 1 1 2 2 le_rfl le_rfl (by omega) (by omega) (by omega)

private lemma ssyt_eq_ext {D : YoungDiagram}
    (hD : ∀ {r c : ℕ}, (r, c) ∈ D ↔ (r = 0 ∧ c < 2) ∨ (r = 1 ∧ c < 2))
    {T S : SemistandardYoungTableau D}
    (h00 : T 0 0 = S 0 0) (h01 : T 0 1 = S 0 1) (h10 : T 1 0 = S 1 0) (h11 : T 1 1 = S 1 1) :
    T = S := by
  ext r c
  by_cases hrc : (r, c) ∈ D
  · rw [hD] at hrc
    rcases hrc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rcases c with _ | _ | c <;> [exact h00; exact h01; omega]
    · rcases c with _ | _ | c <;> [exact h10; exact h11; omega]
  · exact (T.zeros hrc).trans (S.zeros hrc).symm

private lemma bounded3_eq_ext {T S : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22)}
    (h00 : T.1 0 0 = S.1 0 0) (h01 : T.1 0 1 = S.1 0 1)
    (h10 : T.1 1 0 = S.1 1 0) (h11 : T.1 1 1 = S.1 1 1) : T = S :=
  Subtype.ext (ssyt_eq_ext mem_ex177Lam22_diagram_iff h00 h01 h10 h11)

/-- **Example L177 (`main.tex` L177–L185)**: there are exactly `6` SSYTs of shape `(2, 2)` with
entries in `{1, 2, 3}`. -/
theorem example_L177_card_ssyt :
    Nat.card (TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22)) = 6 := by
  let f : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) → Fin 6 := fun T ↦
    if T.1 0 0 = 1 then 5
    else if T.1 0 1 = 1 then (if T.1 1 0 = 1 then 3 else 4)
    else if T.1 1 0 = 2 then 2
    else if T.1 1 1 = 1 then 0 else 1
  let g : Fin 6 → TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22) := fun k ↦
    match k with
    | ⟨0, _⟩ => ex177T₁
    | ⟨1, _⟩ => ex177T₂
    | ⟨2, _⟩ => ex177T₃
    | ⟨3, _⟩ => ex177T₄
    | ⟨4, _⟩ => ex177T₅
    | ⟨5, _⟩ => ex177T₆
  refine (Nat.card_congr ⟨f, g, fun T ↦ ?_, fun k ↦ ?_⟩).trans (Nat.card_fin 6)
  · have h01 : T.1 0 0 ≤ T.1 0 1 :=
      T.1.row_weak (by decide) (mem_ex177Lam22_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
    have h23 : T.1 1 0 ≤ T.1 1 1 :=
      T.1.row_weak (by decide) (mem_ex177Lam22_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have h02 : T.1 0 0 < T.1 1 0 :=
      T.1.col_strict (by decide) (mem_ex177Lam22_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have h13 : T.1 0 1 < T.1 1 1 :=
      T.1.col_strict (by decide) (mem_ex177Lam22_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have b01 : T.1 0 1 < 3 := T.2 0 1 (mem_ex177Lam22_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
    have b10 : T.1 1 0 < 3 := T.2 1 0 (mem_ex177Lam22_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have b11 : T.1 1 1 < 3 := T.2 1 1 (mem_ex177Lam22_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    by_cases c00 : T.1 0 0 = 1
    · have e01 : T.1 0 1 = 1 := by omega
      have e10 : T.1 1 0 = 2 := by omega
      have e11 : T.1 1 1 = 2 := by omega
      change g (f T) = T
      dsimp only [f]; simp only [c00, ↓reduceIte, g]
      exact (bounded3_eq_ext c00 e01 e10 e11).symm
    · have e00 : T.1 0 0 = 0 := by omega
      by_cases c01 : T.1 0 1 = 1
      · have e11 : T.1 1 1 = 2 := by omega
        by_cases c10 : T.1 1 0 = 1
        · change g (f T) = T
          dsimp only [f]; simp only [c00, ↓reduceIte, c01, c10, g]
          exact (bounded3_eq_ext e00 c01 c10 e11).symm
        · have e10 : T.1 1 0 = 2 := by omega
          change g (f T) = T
          dsimp only [f]; simp only [c00, ↓reduceIte, c01, c10, g]
          exact (bounded3_eq_ext e00 c01 e10 e11).symm
      · have e01 : T.1 0 1 = 0 := by omega
        by_cases c10 : T.1 1 0 = 2
        · have e11 : T.1 1 1 = 2 := by omega
          change g (f T) = T
          dsimp only [f]; simp only [c00, ↓reduceIte, c01, c10, g]
          exact (bounded3_eq_ext e00 e01 c10 e11).symm
        · have e10 : T.1 1 0 = 1 := by omega
          by_cases c11 : T.1 1 1 = 1
          · change g (f T) = T
            dsimp only [f]; simp only [c00, ↓reduceIte, c01, c10, c11, g]
            exact (bounded3_eq_ext e00 e01 e10 c11).symm
          · have e11 : T.1 1 1 = 2 := by omega
            change g (f T) = T
            dsimp only [f]; simp only [c00, ↓reduceIte, c01, c10, c11, g]
            exact (bounded3_eq_ext e00 e01 e10 e11).symm
  · fin_cases k <;>
      simp [f, g, ex177T₁, ex177T₂, ex177T₃, ex177T₄, ex177T₅, ex177T₆, make22Bounded3_val]

/-- **Example L177 (`main.tex` L185)**: entry weights of `ex177T₁`–`ex177T₆` corresponding to
`x₁²x₂², x₁²x₂x₃, x₁²x₃², x₁x₂²x₃, x₁x₂x₃², x₂²x₃²`. -/
theorem example_L177_weights :
    (ex177T₁.weight 0, ex177T₁.weight 1, ex177T₁.weight 2) = (2, 2, 0) ∧
    (ex177T₂.weight 0, ex177T₂.weight 1, ex177T₂.weight 2) = (2, 1, 1) ∧
    (ex177T₃.weight 0, ex177T₃.weight 1, ex177T₃.weight 2) = (2, 0, 2) ∧
    (ex177T₄.weight 0, ex177T₄.weight 1, ex177T₄.weight 2) = (1, 2, 1) ∧
    (ex177T₅.weight 0, ex177T₅.weight 1, ex177T₅.weight 2) = (1, 1, 2) ∧
    (ex177T₆.weight 0, ex177T₆.weight 1, ex177T₆.weight 2) = (0, 2, 2) := by
  have hwt : ∀ (T : TauCeti.BoundedSSYT 3 (YoungDiagram.ofPartition ex177Lam22)) (i : Fin 3),
      T.weight i =
        (if T.1 0 0 = i.1 then 1 else 0) + (if T.1 0 1 = i.1 then 1 else 0) +
        (if T.1 1 0 = i.1 then 1 else 0) + (if T.1 1 1 = i.1 then 1 else 0) := by
    intro T i
    rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply,
      ex177_diagram_cells, Finset.card_filter,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; omega
  simp [hwt, ex177T₁, ex177T₂, ex177T₃, ex177T₄, ex177T₅, ex177T₆, make22Bounded3_val]

/-- **Example L177 (`main.tex` L186–L189)**: there are `2` standard Young tableaux (content
`(1, 1, 1, 1)`) of shape `(2, 2)`. -/
theorem example_L177_kostka_syt :
    TauCeti.kostkaNumber ex177Lam22 ex177Lam1111 = 2 := by
  let P22 : PSentence Unit :=
    ⟨[NonemptyWord.replicate () 2 (by decide), NonemptyWord.replicate () 2 (by decide)], by
      rw [List.pairwise_cons]
      exact ⟨fun w hw ↦ (List.mem_singleton.mp hw) ▸ le_rfl, List.pairwise_singleton _ _⟩⟩
  let Q1111 : PSentence Unit :=
    ⟨List.replicate 4 (NonemptyWord.singleton ()), List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
  have hP : P22.wlPartition = ex177Lam22 := Nat.Partition.ext (by
    rw [PSentence.wlPartition_parts, ex177Lam22_parts]; decide)
  have hQ : Q1111.wlPartition = ex177Lam1111 := Nat.Partition.ext (by
    rw [PSentence.wlPartition_parts, ex177Lam1111_parts]; decide)
  rw [← hP, ← hQ, ← coloredKostka_eq_kostkaNumber (A := Unit) (n := 4) ⟨P22, rfl⟩ ⟨Q1111, rfl⟩]
  have hmemP : ∀ {r c : ℕ}, (r, c) ∈ P22.diagram ↔ (r = 0 ∧ c < 2) ∨ (r = 1 ∧ c < 2) := by
    intro r c
    rw [PSentence.mem_diagram_iff_lt_getD,
      show P22.toSentence.map NonemptyWord.size = [2, 2] from rfl]
    rcases r with _ | _ | r <;> simp
  let S₁ : CSSYT Unit P22 := make22SSYT hmemP 0 1 2 3 (by omega) (by omega) (by omega) (by omega)
  let S₂ : CSSYT Unit P22 := make22SSYT hmemP 0 2 1 3 (by omega) (by omega) (by omega) (by omega)
  have hcells : P22.diagram.cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, hmemP, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  have hc_apply : ∀ (T : CSSYT Unit P22) (i : ℕ),
      T.content i =
        (if T 0 0 = i then 1 else 0) + (if T 0 1 = i then 1 else 0) +
        (if T 1 0 = i then 1 else 0) + (if T 1 1 = i then 1 else 0) := fun T i ↦ by
    rw [SemistandardYoungTableau.content_apply, hcells, Finset.card_filter,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; omega
  have hQrow : ∀ i : ℕ, Q1111.diagram.rowLen i = if i < 4 then 1 else 0 := fun i ↦ by
    by_cases hi : i < 4
    · simp only [hi, ↓reduceIte]
      rw [Q1111.diagram_rowLen_of_lt hi]
      rcases i with _ | _ | _ | _ | i <;> [rfl; rfl; rfl; rfl; omega]
    · simp only [hi, ↓reduceIte]
      exact Q1111.diagram_rowLen_of_ge (by change 4 ≤ i; omega)
  have hS₁ : cssytHasType P22 S₁ Q1111.toSentence :=
    (cssytHasType_iff_content_eq_rowLen P22 Q1111 S₁).mpr (funext fun i ↦ by
      rw [hc_apply, hQrow, (make22SSYT_val (hD := hmemP) 0 1 2 3).1,
        (make22SSYT_val (hD := hmemP) 0 1 2 3).2.1,
        (make22SSYT_val (hD := hmemP) 0 1 2 3).2.2.1,
        (make22SSYT_val (hD := hmemP) 0 1 2 3).2.2.2]
      rcases i with _ | _ | _ | _ | i
      · simp
      · simp
      · simp
      · simp
      · simp [show ¬(i + 4 < 4) by omega])
  have hS₂ : cssytHasType P22 S₂ Q1111.toSentence :=
    (cssytHasType_iff_content_eq_rowLen P22 Q1111 S₂).mpr (funext fun i ↦ by
      rw [hc_apply, hQrow, (make22SSYT_val (hD := hmemP) 0 2 1 3).1,
        (make22SSYT_val (hD := hmemP) 0 2 1 3).2.1,
        (make22SSYT_val (hD := hmemP) 0 2 1 3).2.2.1,
        (make22SSYT_val (hD := hmemP) 0 2 1 3).2.2.2]
      rcases i with _ | _ | _ | _ | i
      · simp
      · simp
      · simp
      · simp
      · simp [show ¬(i + 4 < 4) by omega])
  have heq : {T : CSSYT Unit P22 // cssytHasType P22 T Q1111.toSentence} ≃ Fin 2 :=
    { toFun := fun T ↦ if T.1 0 1 = 1 then 0 else 1
      invFun := fun k ↦ if k = 0 then ⟨S₁, hS₁⟩ else ⟨S₂, hS₂⟩
      left_inv := by
        rintro ⟨T, hT⟩
        have hc := content_eq_diagram_rowLen_of_cssytHasType hT
        have hc0 : T.content 0 = 1 := by rw [hc, hQrow]; decide
        have hc1 : T.content 1 = 1 := by rw [hc, hQrow]; decide
        have hc2 : T.content 2 = 1 := by rw [hc, hQrow]; decide
        have hc3 : T.content 3 = 1 := by rw [hc, hQrow]; decide
        have hm01 : (0, 1) ∈ P22.diagram := hmemP.mpr (.inl ⟨rfl, by omega⟩)
        have hm10 : (1, 0) ∈ P22.diagram := hmemP.mpr (.inr ⟨rfl, by omega⟩)
        have hm11 : (1, 1) ∈ P22.diagram := hmemP.mpr (.inr ⟨rfl, by omega⟩)
        have h01 : T 0 0 ≤ T 0 1 := T.row_weak (by decide) hm01
        have h23 : T 1 0 ≤ T 1 1 := T.row_weak (by decide) hm11
        have h02 : T 0 0 < T 1 0 := T.col_strict (by decide) hm10
        have h13 : T 0 1 < T 1 1 := T.col_strict (by decide) hm11
        have b11 : T 1 1 < 4 := hT.1 1 1 hm11
        rw [hc_apply] at hc0 hc1 hc2 hc3
        have e00 : T 0 0 = 0 := by
          by_contra h
          simp [h, show T 0 1 ≠ 0 by omega, show T 1 0 ≠ 0 by omega,
            show T 1 1 ≠ 0 by omega] at hc0
        have e11 : T 1 1 = 3 := by
          by_contra h
          simp [e00, h, show T 0 1 ≠ 3 by omega, show T 1 0 ≠ 3 by omega] at hc3
        have h01_ne0 : T 0 1 ≠ 0 := by
          intro h01_0; simp [e00, h01_0] at hc0; omega
        have h10_ne3 : T 1 0 ≠ 3 := by
          intro h10_3; simp [e00, e11, h10_3] at hc3
        by_cases c01 : T 0 1 = 1
        · have e10 : T 1 0 = 2 := by
            by_contra h
            have h10_1 : T 1 0 = 1 := by omega
            simp [e00, c01, h10_1, e11] at hc1
          simp only [c01, ↓reduceIte]
          ext1
          exact (ssyt_eq_ext hmemP e00 c01 e10 e11).symm
        · have e01 : T 0 1 = 2 := by omega
          have e10 : T 1 0 = 1 := by
            by_contra h
            have h10_2 : T 1 0 = 2 := by omega
            simp [e00, e01, h10_2, e11] at hc2
          simp only [c01, ↓reduceIte]
          ext1
          exact (ssyt_eq_ext hmemP e00 e01 e10 e11).symm
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  rw [coloredKostka_eq_natCard, Nat.card_congr heq, Nat.card_fin]

end Example177

/-! ### Section 2.2: Quasisymmetric Function Examples (`main.tex` L328–L338) -/

section QSymExamples

/-- **Example L328 (`main.tex` L329)**: `M_{(1,2)}` gives coefficient `1` to `x_i^1 x_j^2` for
`i < j` (evaluated via `qsymAM` over `Unit`). -/
theorem example_L328_monomial_12 {i j : ℕ} (hij : i < j) :
    let m : PCMonomial Unit :=
      PCMonomial.wordVar (NonemptyWord.singleton ()) i *
        PCMonomial.wordVar (NonemptyWord.replicate () 2 (by decide)) j
    (qsymAM (compEquivSentenceUnit [1, 2])).val.coeff m = 1 := by
  intro m
  rw [compEquivSentenceUnit_cons, compEquivSentenceUnit_cons, compEquivSentenceUnit_nil,
    show NonemptyWord.replicate () (1 : ℕ+).val (1 : ℕ+).pos = NonemptyWord.singleton () from
      NonemptyWord.ext rfl]
  exact val_qsymAM_pair_coeff _ _ hij

/-- **Example L328 (`main.tex` L330)**:
`F_{(3)} = M_{(3)} + M_{(2,1)} + M_{(1,2)} + M_{(1,1,1)}`. -/
theorem example_L328_f_3 :
    qsymF [3] = qsymM [3] + qsymM [2, 1] + qsymM [1, 2] + qsymM [1, 1, 1] := by
  have href : refinements ([3] : List ℕ+) = {[3], [2, 1], [1, 2], [1, 1, 1]} := by
    ext β
    simp only [mem_refinements_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hw : NSym.compWeight β = 3 := (NSym.compWeight_eq_of_coarsens h).symm
      rcases β with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
      · simp only [NSym.compWeight_nil] at hw; omega
      · simp only [NSym.compWeight_cons, NSym.compWeight_nil, add_zero] at hw
        exact Or.inl (congrArg (· :: []) (PNat.eq (by simp [hw])))
      · simp only [NSym.compWeight_cons, NSym.compWeight_nil, add_zero] at hw
        have ha_pos := a.pos
        have hb_pos := b.pos
        have ha : a.val = 1 ∨ a.val = 2 := by omega
        rcases ha with ha | ha
        · have hb : b.val = 2 := by omega
          exact Or.inr (Or.inr (Or.inl (congrArg₂ List.cons (PNat.eq (by simp [ha]))
            (congrArg (· :: []) (PNat.eq (by simp [hb]))))))
        · have hb : b.val = 1 := by omega
          exact Or.inr (Or.inl (congrArg₂ List.cons (PNat.eq (by simp [ha]))
            (congrArg (· :: []) (PNat.eq (by simp [hb])))))
      · simp only [NSym.compWeight_cons, NSym.compWeight_nil, add_zero] at hw
        have ha_pos := a.pos; have hb_pos := b.pos; have hc_pos := c.pos
        have ha : a.val = 1 := by omega
        have hb : b.val = 1 := by omega
        have hc : c.val = 1 := by omega
        exact Or.inr (Or.inr (Or.inr (congrArg₂ List.cons (PNat.eq (by simp [ha]))
          (congrArg₂ List.cons (PNat.eq (by simp [hb]))
            (congrArg (· :: []) (PNat.eq (by simp [hc])))))))
      · simp only [NSym.compWeight_cons] at hw
        have ha_pos := a.pos; have hb_pos := b.pos
        have hc_pos := c.pos; have hd_pos := d.pos
        omega
    · rintro (rfl | rfl | rfl | rfl) <;> exact coarsens_singleton_right.mpr rfl
  rw [qsymF_eq_sum_refinements_qsymM, href,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- **Example L335 (`main.tex` L336)**:
`M_{(1)} M_{(2,1)} = M_{(1,2,1)} + 2 M_{(2,1,1)} + M_{(3,1)} + M_{(2,2)}`. -/
theorem example_L335_mul :
    qsymM [1] * qsymM [2, 1] =
      qsymM [1, 2, 1] + (2 : ℚ) • qsymM [2, 1, 1] + qsymM [3, 1] + qsymM [2, 2] := by
  let u1 : NonemptyWord Unit := NonemptyWord.replicate () 1 (by decide)
  let u2 : NonemptyWord Unit := NonemptyWord.replicate () 2 (by decide)
  let u3 : NonemptyWord Unit := NonemptyWord.replicate () 3 (by decide)
  have hu : u1 ++ u2 = u3 := NonemptyWord.ext rfl
  have h12 : u1 ++ u1 = u2 := NonemptyWord.ext rfl
  have hinv : ∀ (α : List ℕ+) (I : Sentence Unit),
      compEquivSentenceUnit α = I → compEquivSentenceUnit.symm I = α := fun α I h ↦
    compEquivSentenceUnit.injective (by rw [Equiv.apply_symm_apply, h])
  rw [qsymM_mul, show compEquivSentenceUnit [1] = [u1] from rfl,
    show compEquivSentenceUnit [2, 1] = [u2, u1] from rfl,
    Sentence.quasishuffle_cons_cons, Sentence.quasishuffle_cons_cons,
    Sentence.quasishuffle_nil_left, Sentence.quasishuffle_nil_right,
    Sentence.quasishuffle_nil_left, Sentence.quasishuffle_nil_left, hu, h12]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
  rw [hinv [1, 2, 1] [u1, u2, u1] rfl, hinv [3, 1] [u3, u1] rfl,
    hinv [2, 1, 1] [u2, u1, u1] rfl, hinv [2, 2] [u2, u2] rfl]
  rw [show (2 : ℚ) • qsymM [2, 1, 1] = qsymM [2, 1, 1] + qsymM [2, 1, 1] by
    rw [← two_smul ℚ (qsymM [2, 1, 1])]]
  abel

/-- **Example L335 (`main.tex` L337)**:
`Δ(M_{(2,1,1)}) = 1 ⊗ M_{(2,1,1)} + M_{(2)} ⊗ M_{(1,1)} + M_{(2,1)} ⊗ M_{(1)} + M_{(2,1,1)} ⊗ 1`. -/
theorem example_L335_comul :
    Coalgebra.comul (R := ℚ) (qsymM [2, 1, 1]) =
      1 ⊗ₜ[ℚ] qsymM [2, 1, 1] + qsymM [2] ⊗ₜ[ℚ] qsymM [1, 1] +
        qsymM [2, 1] ⊗ₜ[ℚ] qsymM [1] + qsymM [2, 1, 1] ⊗ₜ[ℚ] 1 := by
  have hsp : compSplits ([2, 1, 1] : List ℕ+) =
      {([], [2, 1, 1]), ([2], [1, 1]), ([2, 1], [1]), ([2, 1, 1], [])} := by
    ext ⟨α, β⟩
    simp only [mem_compSplits_iff, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · intro h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      rcases α with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | t⟩⟩⟩
      · exact Or.inl ⟨rfl, h⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact Or.inr (Or.inl ⟨congrArg (· :: []) h.1, h.2⟩)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact Or.inr (Or.inr (Or.inl ⟨congrArg₂ List.cons h.1 (congrArg (· :: []) h.2.1), h.2.2⟩))
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact Or.inr (Or.inr (Or.inr ⟨by rw [h.1, h.2.1, h.2.2.1], h.2.2.2⟩))
      · simp at hlen; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rw [comul_qsymM, hsp,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, qsymM_nil]
  abel

end QSymExamples

/-! ### Section 2.4.1: Colored Words, Sentences, and Operations (`main.tex` L379–L406) -/

section WordAndSentenceExamples

/-- **Example L379 (`main.tex` L379–L381)**: for `I = (cb, aaa, c)` (`0 = a, 1 = b, 2 = c`),
word sizes are `2, 3, 1`, `|I| = 6`, `ℓ(I) = 3`, `wℓ(I) = (2, 3, 1)`, and `w(I) = cbaaac`. -/
theorem example_L379_sentence :
    let w₁ : NonemptyWord (Fin 3) := ⟨[2, 1], List.cons_ne_nil _ _⟩
    let w₂ : NonemptyWord (Fin 3) := ⟨[0, 0, 0], List.cons_ne_nil _ _⟩
    let w₃ : NonemptyWord (Fin 3) := NonemptyWord.singleton 2
    let I : Sentence (Fin 3) := [w₁, w₂, w₃]
    w₁.size = 2 ∧ w₂.size = 3 ∧ w₃.size = 1 ∧
      I.size = 6 ∧ I.length = 3 ∧
      compPNatOfSentence I = [2, 3, 1] ∧
      I.maxWord = [2, 1, 0, 0, 0, 2] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Example L388 (`main.tex` L388, refinements)**: the refinements of `(bac)` are
`(bac), (b, ac), (ba, c), (b, a, c)`. -/
theorem example_L388_refinements :
    let wa : NonemptyWord (Fin 3) := NonemptyWord.singleton 0
    let wb : NonemptyWord (Fin 3) := NonemptyWord.singleton 1
    let wc : NonemptyWord (Fin 3) := NonemptyWord.singleton 2
    let wba : NonemptyWord (Fin 3) := ⟨[1, 0], List.cons_ne_nil _ _⟩
    let wac : NonemptyWord (Fin 3) := ⟨[0, 2], List.cons_ne_nil _ _⟩
    let wbac : NonemptyWord (Fin 3) := ⟨[1, 0, 2], List.cons_ne_nil _ _⟩
    Sentence.refinesFinset [wbac] =
      {[wbac], [wb, wac], [wba, wc], [wb, wa, wc]} := by
  intro wa wb wc wba wac wbac
  ext J
  simp only [Sentence.mem_refinesFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hmw : J.maxWord = [1, 0, 2] := h.maxWord_eq
    have hsz : J.size = 3 := h.size_eq
    rcases J with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, _ | ⟨u₄, t⟩⟩⟩⟩
    · simp at hsz
    · exact Or.inl (congrArg (· :: []) (NonemptyWord.ext (by
        simpa [Sentence.maxWord_singleton] using hmw)))
    · have h1 := u₁.size_pos; have h2 := u₂.size_pos
      have hs : u₁.val.length + u₂.val.length = 3 := by
        simpa [Sentence.size_cons, Sentence.size_nil, NonemptyWord.size_def] using hsz
      have hlen1 : u₁.val.length = 1 ∨ u₁.val.length = 2 := by
        rw [NonemptyWord.size_def] at h1 h2; omega
      rcases hlen1 with s1 | s1
      · have s2 : u₂.val.length = 2 := by omega
        rcases u₁ with ⟨_ | ⟨x₁, _ | _⟩, _⟩ <;> rcases u₂ with ⟨_ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩, _⟩ <;>
          simp at s1 s2
        simp only [Sentence.maxWord_cons, Sentence.maxWord_nil, List.append_nil,
          List.singleton_append, List.cons.injEq, and_true] at hmw
        rcases hmw with ⟨rfl, rfl, rfl⟩
        exact Or.inr (Or.inl rfl)
      · have s2 : u₂.val.length = 1 := by omega
        rcases u₁ with ⟨_ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩, _⟩ <;> rcases u₂ with ⟨_ | ⟨y₁, _ | _⟩, _⟩ <;>
          simp at s1 s2
        simp only [Sentence.maxWord_cons, Sentence.maxWord_nil, List.append_nil,
          List.cons_append, List.nil_append, List.cons.injEq, and_true] at hmw
        rcases hmw with ⟨rfl, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl rfl))
    · have h1 := u₁.size_pos; have h2 := u₂.size_pos; have h3 := u₃.size_pos
      have hs : u₁.size + u₂.size + u₃.size = 3 := by
        simpa [Sentence.size_cons, Sentence.size_nil, add_assoc] using hsz
      have s1 : u₁.val.length = 1 := by rw [← NonemptyWord.size_def]; omega
      have s2 : u₂.val.length = 1 := by rw [← NonemptyWord.size_def]; omega
      have s3 : u₃.val.length = 1 := by rw [← NonemptyWord.size_def]; omega
      rcases u₁ with ⟨_ | ⟨x₁, _ | _⟩, _⟩ <;> rcases u₂ with ⟨_ | ⟨y₁, _ | _⟩, _⟩ <;>
        rcases u₃ with ⟨_ | ⟨z₁, _ | _⟩, _⟩ <;> simp at s1 s2 s3
      simp only [Sentence.maxWord_cons, Sentence.maxWord_nil, List.append_nil,
        List.singleton_append, List.cons.injEq, and_true] at hmw
      rcases hmw with ⟨rfl, rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inr rfl))
    · have h1 := u₁.size_pos; have h2 := u₂.size_pos
      have h3 := u₃.size_pos; have h4 := u₄.size_pos
      have hs : 4 ≤ u₁.size + (u₂.size + (u₃.size + (u₄.size + Sentence.size t))) := by omega
      rw [← Sentence.size_cons, ← Sentence.size_cons, ← Sentence.size_cons,
        ← Sentence.size_cons, hsz] at hs
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact Sentence.refines_refl _
    · exact ⟨rfl, rfl, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
    · exact ⟨rfl, rfl, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
    · exact ⟨rfl, rfl, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩

/-- **Example L388 (`main.tex` L389, lexicographic chain)**: for `a < b < c` (`0 < 1 < 2`),
`abc < acb < bac < bca < cab < cba`. -/
theorem example_L388_lex_chain :
    let w_abc : NonemptyWord (Fin 3) := ⟨[0, 1, 2], List.cons_ne_nil _ _⟩
    let w_acb : NonemptyWord (Fin 3) := ⟨[0, 2, 1], List.cons_ne_nil _ _⟩
    let w_bac : NonemptyWord (Fin 3) := ⟨[1, 0, 2], List.cons_ne_nil _ _⟩
    let w_bca : NonemptyWord (Fin 3) := ⟨[1, 2, 0], List.cons_ne_nil _ _⟩
    let w_cab : NonemptyWord (Fin 3) := ⟨[2, 0, 1], List.cons_ne_nil _ _⟩
    let w_cba : NonemptyWord (Fin 3) := ⟨[2, 1, 0], List.cons_ne_nil _ _⟩
    w_abc < w_acb ∧ w_acb < w_bac ∧ w_bac < w_bca ∧ w_bca < w_cab ∧ w_cab < w_cba := by
  decide

/-- **Example L393 (`main.tex` L393–L394)**: for `I = (bc, a)` and `J = (b, ac)`,
`I ⋅ J = (bc, a, b, ac)`, `I ⊙ J = (bc, ab, ac)`, and `I ⋅ J` splits after entries `2, 3, 4`. -/
theorem example_L393_concat_nearConcat_splits :
    let wa : NonemptyWord (Fin 3) := NonemptyWord.singleton 0
    let wb : NonemptyWord (Fin 3) := NonemptyWord.singleton 1
    let wbc : NonemptyWord (Fin 3) := ⟨[1, 2], List.cons_ne_nil _ _⟩
    let wac : NonemptyWord (Fin 3) := ⟨[0, 2], List.cons_ne_nil _ _⟩
    let wab : NonemptyWord (Fin 3) := ⟨[0, 1], List.cons_ne_nil _ _⟩
    let I : Sentence (Fin 3) := [wbc, wa]
    let J : Sentence (Fin 3) := [wb, wac]
    I ++ J = [wbc, wa, wb, wac] ∧
      I.nearConcat J = [wbc, wab, wac] ∧
      (∀ k : Fin 7, k ∈ (I ++ J).splitPoints ↔ k ∈ ({0, 2, 3, 4, 6} : Finset (Fin 7))) := by
  intro wa wb wbc wac wab I J
  refine ⟨rfl, rfl, fun k ↦ ?_⟩
  rw [show (k ∈ (I ++ J).splitPoints) =
    (∃ j : Fin ((I ++ J).length + 1), ((I ++ J).wordLengths.sizeUpTo j : ℕ) = k.1) from
    propext (Sentence.mem_splitPoints_iff (I ++ J))]
  have hval : ∀ j : Fin ((I ++ J).length + 1),
      ((I ++ J).wordLengths.sizeUpTo j : ℕ) =
        if j.1 = 0 then 0 else if j.1 = 1 then 2 else if j.1 = 2 then 3
        else if j.1 = 3 then 4 else 6 := fun ⟨j, hj⟩ ↦ by
    change j < 5 at hj
    rcases j with _ | _ | _ | _ | _ | j <;> [rfl; rfl; rfl; rfl; rfl; omega]
  fin_cases k
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨0, by decide⟩, rfl⟩⟩
  · exact ⟨fun ⟨j, hj⟩ ↦ by rw [hval] at hj; change _ = 1 at hj; split_ifs at hj <;> omega,
      fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨1, by decide⟩, rfl⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨2, by decide⟩, rfl⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨3, by decide⟩, rfl⟩⟩
  · exact ⟨fun ⟨j, hj⟩ ↦ by rw [hval] at hj; change _ = 5 at hj; split_ifs at hj <;> omega,
      fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨4, by decide⟩, rfl⟩⟩

/-- **Example L398 (`main.tex` L398–L400)**: for `I = (ab, cde)`, `I^r = (cde, ab)` and
`I^c = (a, bc, d, e)`. -/
theorem example_L398_reverse_complement :
    let wa : NonemptyWord (Fin 5) := NonemptyWord.singleton 0
    let wd : NonemptyWord (Fin 5) := NonemptyWord.singleton 3
    let we : NonemptyWord (Fin 5) := NonemptyWord.singleton 4
    let wab : NonemptyWord (Fin 5) := ⟨[0, 1], List.cons_ne_nil _ _⟩
    let wbc : NonemptyWord (Fin 5) := ⟨[1, 2], List.cons_ne_nil _ _⟩
    let wcde : NonemptyWord (Fin 5) := ⟨[2, 3, 4], List.cons_ne_nil _ _⟩
    let I : Sentence (Fin 5) := [wab, wcde]
    I.reverse = [wcde, wab] ∧ I.complement = [wa, wbc, wd, we] := by
  intro wa wd we wab wbc wcde I
  let J : Sentence (Fin 5) := [wa, wbc, wd, we]
  refine ⟨rfl,
    (Sentence.eq_complement_iff (I := I) (J := J).mpr ⟨rfl, rfl, fun k hk0 hkl ↦ ?_⟩).symm⟩
  have hvalI : ∀ j : Fin (I.length + 1), (I.wordLengths.sizeUpTo j : ℕ) =
      if j.1 = 0 then 0 else if j.1 = 1 then 2 else 5 := fun ⟨j, hj⟩ ↦ by
    change j < 3 at hj
    rcases j with _ | _ | _ | j <;> [rfl; rfl; rfl; omega]
  have hvalJ : ∀ j : Fin (J.length + 1), (J.wordLengths.sizeUpTo j : ℕ) =
      if j.1 = 0 then 0 else if j.1 = 1 then 1 else if j.1 = 2 then 3
      else if j.1 = 3 then 4 else 5 := fun ⟨j, hj⟩ ↦ by
    change j < 5 at hj
    rcases j with _ | _ | _ | _ | _ | j <;> [rfl; rfl; rfl; rfl; rfl; omega]
  rcases k with ⟨k, hk⟩
  change k < 6 at hk
  rw [Sentence.mem_splitPoints_iff, Sentence.mem_splitPoints_iff]
  rcases k with _ | _ | _ | _ | _ | _ | k
  · exact absurd rfl hk0
  · exact iff_of_true ⟨⟨1, by decide⟩, rfl⟩
      fun ⟨j, hj⟩ ↦ by rw [hvalI] at hj; change _ = 1 at hj; split_ifs at hj <;> omega
  · exact iff_of_false
      (fun ⟨j, hj⟩ ↦ by rw [hvalJ] at hj; change _ = 2 at hj; split_ifs at hj <;> omega)
      (not_not.mpr ⟨⟨1, by decide⟩, rfl⟩)
  · exact iff_of_true ⟨⟨2, by decide⟩, rfl⟩
      fun ⟨j, hj⟩ ↦ by rw [hvalI] at hj; change _ = 3 at hj; split_ifs at hj <;> omega
  · exact iff_of_true ⟨⟨3, by decide⟩, rfl⟩
      fun ⟨j, hj⟩ ↦ by rw [hvalI] at hj; change _ = 4 at hj; split_ifs at hj <;> omega
  · exact absurd rfl hkl
  · omega

/-- **Example L404 (`main.tex` L404–L406, corrected)**: for `I = (abc, def)`, `J = (c, ef)`,
`K = (a, de)`, we have `J ⊆_R I` with `I /_R J = (ab, d)` and `K ⊆_L I` with `I /_L K = (bc, f)`;
and the flattening of `(∅, ab, ∅, c)` is `(ab, c)`. -/
theorem example_L404_containment_flatten :
    let wabc : NonemptyWord (Fin 6) := ⟨[0, 1, 2], List.cons_ne_nil _ _⟩
    let wdef : NonemptyWord (Fin 6) := ⟨[3, 4, 5], List.cons_ne_nil _ _⟩
    let wab : NonemptyWord (Fin 6) := ⟨[0, 1], List.cons_ne_nil _ _⟩
    let wc : NonemptyWord (Fin 6) := NonemptyWord.singleton 2
    let I : Sentence (Fin 6) := [wabc, wdef]
    let J : WeakSentence (Fin 6) := [[2], [4, 5]]
    let K : WeakSentence (Fin 6) := [[0], [3, 4]]
    (WeakSentence.RightContained J I ∧ WeakSentence.rightDiv I J = [[0, 1], [3]]) ∧
      (WeakSentence.LeftContained K I ∧ WeakSentence.leftDiv I K = [[1, 2], [5]]) ∧
      WeakSentence.flatten ([[], [0, 1], [], [2]] : WeakSentence (Fin 6)) = [wab, wc] := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, rfl⟩
  · simp only [WeakSentence.rightContained_cons, WeakSentence.rightContained_nil_right,
      List.IsSuffix, and_true]
    exact ⟨⟨[0, 1], rfl⟩, ⟨[3], rfl⟩⟩
  · simp [WeakSentence.leftContained_cons]

/-- Erratum witness for `main.tex` L405: `I /_L K` for `I = (abc, def)` and `K = (a, de)` is
`(bc, f)`, not `(c, f)`. -/
theorem example_L405_erratum_ne :
    let wabc : NonemptyWord (Fin 6) := ⟨[0, 1, 2], List.cons_ne_nil _ _⟩
    let wdef : NonemptyWord (Fin 6) := ⟨[3, 4, 5], List.cons_ne_nil _ _⟩
    let I : Sentence (Fin 6) := [wabc, wdef]
    let K : WeakSentence (Fin 6) := [[0], [3, 4]]
    WeakSentence.leftDiv I K ≠ [[2], [5]] := by
  decide

end WordAndSentenceExamples

end Papers.arxiv_2412_11013
