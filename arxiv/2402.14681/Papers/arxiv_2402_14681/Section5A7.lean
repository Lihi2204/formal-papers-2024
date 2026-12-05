module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystyna Mruczek-Nasieniewska, Mateusz
   Klonowski, "Decomposition of P{\l}onka sums into direct systems", arXiv:2402.14681,
   https://arxiv.org/abs/2402.14681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14681.Section5Examples

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Section 5: Algebra `A₇` and Repaired System Classification

This module formalizes the Section 5 analysis of algebra `A₇` (on `Fin 11`) from
Mruczek-Nasieniewska and Klonowski, *Decomposition of Płonka sums into direct systems*
(`arXiv:2402.14681`), including formal disproofs and sharp repairs for the Step 2 / Figure 2
system classification.

## Main declarations

- `A7`, `a7Op`, `a7Mem`, `a7Iso`, `a7Iso_surjective`: binary algebra `A₇` and classification of
  its 6 isolated subalgebras `A₇¹..A₇⁶`.
- `a7_isolatedFrame_iff`, `a7_frame_eq_image`: classification of the 27 frames of `A₇`.
- `a7_frame1_paper_phoms`: verification of the valid P-homomorphisms in frame `(1)`.
- `a7_no_hom_from_5`, `fig1_mem_4_count`: no homomorphism `A₇⁵⁻ → A₇⁶ \ A₇⁵` (ruling out all 12
  frames containing `5`).
- `a7_system_frame_forbids_3_4_5`: disproof ruling out all 12 `5`-free frames containing `3` or `4`.
- `a7_paper_phi16_or_phi26_not_isPHom`: disproof showing the source's `φ₁₆` and `φ₂₆` fail
  `IsPHom` at `(a₁, a₉)` and `(a₃, a₉)` on `{1,2,6}`, `{2,6}`, `{1,6}`.
- `a7System22`, `a7System23`, `a7System24`, `a7_has_isolatedSystem_iff`,
  `a7_isNontrivialPlonkaSum`: repaired P-homomorphisms yielding the 3 valid systems of isolated
  algebras for `A₇`, concluding that `A₇` is a non-trivial Płonka sum.

## Source correspondence

- Section 5, Table `Def.oper.A7` (`main.tex:825–845`), Step 1.1–1.2, Step 2 (`main.tex:1461–1478`),
  and Figure 2 (`A7-Spl-System`, `main.tex:1492–1782`).

## Formalization notes

At `main.tex:1461–1478` and Figure 2, three discrepancies occur: (1) `φ₄₆(a₈) = a₁₂` (outside the
11-element universe; intended value `a₁₀`); (2) the 12 frames containing `A₇⁵` list `(14)` instead
of `(17)`; (3) the 12 `5`-free frames containing `A₇³` or `A₇⁴` admit no `IsolatedSystem`, and the
listed `φ₁₆`/`φ₂₆` fail `IsPHom` on `{1,2,6}`, `{2,6}`, `{1,6}`. Formal disproofs and the repaired
3-frame classification (`φ₁₆(a₁)=a₅, φ₂₆(a₃)=a₅`) are proved here; the conclusion that `A₇` is a
non-trivial Płonka sum holds (`a7_isNontrivialPlonkaSum`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section AlgebraA7Step1

/-- Carrier of algebra `A₇`, indexing `a₁, …, a₁₁` by `0, …, 10 : Fin 11`. -/
abbrev A7 := Fin 11

/-- Binary operation `*` of algebra `A₇`. -/
@[expose] def a7Op (x y : A7) : A7 :=
  match x with
  | 0 | 1 => match y with
    | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 5 | 5 => 4
    | 6 => 7 | 7 => 6 | 8 => 8 | 9 => 10 | 10 => 9
  | 2 | 3 => match y with
    | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
    | 6 => 7 | 7 => 6 | 8 => 8 | 9 => 10 | 10 => 9
  | 4 | 5 => match y with
    | 0 => 5 | 1 => 4 | 2 => 5 | 3 => 4 | 4 => 5 | 5 => 4
    | 6 => 7 | 7 => 6 | 8 => 8 | 9 => 10 | 10 => 9
  | 6 | 7 => match y with
    | 0 => 7 | 1 => 6 | 2 => 7 | 3 => 6 | 4 => 7 | 5 => 6
    | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 10 | 10 => 9
  | 8 => match y with
    | 0 => 8 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8 | 5 => 8
    | 6 => 9 | 7 => 10 | 8 => 8 | 9 => 10 | 10 => 9
  | 9 | 10 => match y with
    | 0 => 9 | 1 => 10 | 2 => 9 | 3 => 10 | 4 => 9 | 5 => 10
    | 6 => 9 | 7 => 10 | 8 => 9 | 9 => 10 | 10 => 9

instance : sec5Lang.Structure A7 where
  funMap {n} fn x :=
    match n, fn with
    | 2, PUnit.unit => a7Op (x 0) (x 1)
    | 0, fn | 1, fn | _ + 3, fn => Empty.elim fn

@[simp] theorem a7_funMap_apply (a : Fin 2 → A7) :
    funMap (M := A7) (L := sec5Lang) (n := 2) PUnit.unit a = a7Op (a 0) (a 1) := rfl

/-- Decidable membership predicate for the six isolated subalgebras `A₇¹..A₇⁶` of `A₇`. -/
@[expose] def a7Mem (i : Fin 6) (x : A7) : Prop :=
  match i with
  | 0 => x.val ≤ 1
  | 1 => x = 2 ∨ x = 3
  | 2 => x.val ≤ 5
  | 3 => x.val ≤ 7
  | 4 => x.val ≤ 5 ∨ x = 8
  | 5 => True

instance : DecidableRel a7Mem := fun i x ↦
  match i with
  | 0 => inferInstanceAs (Decidable (x.val ≤ 1))
  | 1 => inferInstanceAs (Decidable (x = 2 ∨ x = 3))
  | 2 => inferInstanceAs (Decidable (x.val ≤ 5))
  | 3 => inferInstanceAs (Decidable (x.val ≤ 7))
  | 4 => inferInstanceAs (Decidable (x.val ≤ 5 ∨ x = 8))
  | 5 => inferInstanceAs (Decidable True)

/-- Indexing `Fin 6 → IsoSub sec5Lang A7` of the six isolated subalgebras `A₇¹..A₇⁶`. -/
def a7Iso : Fin 6 → IsoSub sec5Lang A7
  | 0 => mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 0) (by decide) ⟨0, by decide⟩ (by decide)
  | 1 => mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 1) (by decide) ⟨2, by decide⟩ (by decide)
  | 2 => mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 2) (by decide) ⟨0, by decide⟩ (by decide)
  | 3 => mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 3) (by decide) ⟨0, by decide⟩ (by decide)
  | 4 => mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 4) (by decide) ⟨0, by decide⟩ (by decide)
  | 5 => ⊤

@[simp] theorem mem_a7Iso_iff (i : Fin 6) (x : A7) : x ∈ a7Iso i ↔ a7Mem i x := by
  fin_cases i
  · exact mem_mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 0) _ _ _ x
  · exact mem_mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 1) _ _ _ x
  · exact mem_mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 2) _ _ _ x
  · exact mem_mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 3) _ _ _ x
  · exact mem_mkSec5IsoSub a7Op a7_funMap_apply (a7Mem 4) _ _ _ x
  · exact Iff.rfl

theorem a7Iso_top : a7Iso 5 = ⊤ := by
  unfold a7Iso
  rfl

theorem a7Iso_le_iff (i j : Fin 6) : a7Iso i ≤ a7Iso j ↔ fig1Le i j := by
  have h : (∀ x : A7, a7Mem i x → a7Mem j x) ↔ fig1Le i j :=
    (by decide : ∀ i j : Fin 6, (∀ x : A7, a7Mem i x → a7Mem j x) ↔ fig1Le i j) i j
  simpa only [IsConcreteLE.le_iff, mem_a7Iso_iff] using h

theorem a7Iso_injective : Function.Injective a7Iso := fun i j h ↦
  (by decide : ∀ i j : Fin 6, fig1Le i j → fig1Le j i → i = j) i j
    ((a7Iso_le_iff i j).mp (le_of_eq h)) ((a7Iso_le_iff j i).mp (le_of_eq h.symm))

theorem a7Iso_inter_34 : (a7Iso 3 : Set A7) ∩ (a7Iso 4 : Set A7) = (a7Iso 2 : Set A7) := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_a7Iso_iff]
  exact (by decide : ∀ x : A7, a7Mem 3 x ∧ a7Mem 4 x ↔ a7Mem 2 x) x

/-- Every isolated subalgebra of `A₇` is one of `a7Iso 0, …, a7Iso 5`. -/
theorem a7Iso_surjective : Function.Surjective a7Iso := by
  intro B
  have hcl := op_mem_of_mem a7Op a7_funMap_apply B
  have hbk := mem_of_op_mem a7Op a7_funMap_apply B
  have h01 : (0 : A7) ∈ B ↔ (1 : A7) ∈ B := ⟨fun h ↦ hcl 0 0 h h, fun h ↦ hcl 1 1 h h⟩
  have h23 : (2 : A7) ∈ B ↔ (3 : A7) ∈ B := ⟨fun h ↦ hcl 2 2 h h, fun h ↦ hcl 3 3 h h⟩
  have h45 : (4 : A7) ∈ B ↔ (5 : A7) ∈ B := ⟨fun h ↦ hcl 4 4 h h, fun h ↦ hcl 5 5 h h⟩
  have h67 : (6 : A7) ∈ B ↔ (7 : A7) ∈ B := ⟨fun h ↦ hcl 6 6 h h, fun h ↦ hcl 7 7 h h⟩
  have h910 : (9 : A7) ∈ B ↔ (10 : A7) ∈ B := ⟨fun h ↦ hcl 9 9 h h, fun h ↦ hcl 10 10 h h⟩
  have h5_iff : (5 : A7) ∈ B ↔ (0 : A7) ∈ B ∧ (2 : A7) ∈ B :=
    ⟨fun h ↦ hbk 0 2 h, fun ⟨h0, h2⟩ ↦ hcl 0 2 h0 h2⟩
  have h7_imp : (7 : A7) ∈ B → (0 : A7) ∈ B ∧ (2 : A7) ∈ B :=
    fun h ↦ ⟨(hbk 0 6 h).1, (hbk 2 6 h).1⟩
  have h8_imp : (8 : A7) ∈ B → (0 : A7) ∈ B ∧ (2 : A7) ∈ B :=
    fun h ↦ ⟨(hbk 0 8 h).1, (hbk 2 8 h).1⟩
  have h9_iff : (9 : A7) ∈ B ↔ (6 : A7) ∈ B ∧ (8 : A7) ∈ B :=
    ⟨fun h ↦ hbk 6 8 h, fun ⟨h6, h8⟩ ↦ hcl 6 8 h6 h8⟩
  have hdone : ∀ (i : Fin 6), (∀ x : A7, a7Mem i x ↔ x ∈ B) → ∃ k, a7Iso k = B :=
    fun i h ↦ ⟨i, SetLike.ext fun x ↦ (mem_a7Iso_iff i x).trans (h x)⟩
  by_cases h6 : (6 : A7) ∈ B
  · have h7 := h67.mp h6; obtain ⟨h0, h2⟩ := h7_imp h7
    have h1 := h01.mp h0; have h3 := h23.mp h2; have h5 := h5_iff.mpr ⟨h0, h2⟩
    have h4 := h45.mpr h5
    by_cases h8 : (8 : A7) ∈ B
    · have h9 := h9_iff.mpr ⟨h6, h8⟩; have h10 := h910.mp h9
      refine hdone 5 fun x ↦ ?_
      fin_cases x <;> exact iff_of_true (by decide) ‹_›
    · have h9 : (9 : A7) ∉ B := fun h ↦ h8 (h9_iff.mp h).2
      have h10 : (10 : A7) ∉ B := fun h ↦ h9 (h910.mpr h)
      refine hdone 3 fun x ↦ ?_
      fin_cases x <;> first
        | exact iff_of_true (by decide) ‹_›
        | exact iff_of_false (by decide) ‹_›
  · have h7 : (7 : A7) ∉ B := fun h ↦ h6 (h67.mpr h)
    have h9 : (9 : A7) ∉ B := fun h ↦ h6 (h9_iff.mp h).1
    have h10 : (10 : A7) ∉ B := fun h ↦ h9 (h910.mpr h)
    by_cases h8 : (8 : A7) ∈ B
    · obtain ⟨h0, h2⟩ := h8_imp h8
      have h1 := h01.mp h0; have h3 := h23.mp h2; have h5 := h5_iff.mpr ⟨h0, h2⟩
      have h4 := h45.mpr h5
      refine hdone 4 fun x ↦ ?_
      fin_cases x <;> first
        | exact iff_of_true (by decide) ‹_›
        | exact iff_of_false (by decide) ‹_›
    · by_cases h0 : (0 : A7) ∈ B
      · have h1 := h01.mp h0
        by_cases h2 : (2 : A7) ∈ B
        · have h3 := h23.mp h2; have h5 := h5_iff.mpr ⟨h0, h2⟩; have h4 := h45.mpr h5
          refine hdone 2 fun x ↦ ?_
          fin_cases x <;> first
            | exact iff_of_true (by decide) ‹_›
            | exact iff_of_false (by decide) ‹_›
        · have h3 : (3 : A7) ∉ B := fun h ↦ h2 (h23.mpr h)
          have h5 : (5 : A7) ∉ B := fun h ↦ h2 (h5_iff.mp h).2
          have h4 : (4 : A7) ∉ B := fun h ↦ h5 (h45.mp h)
          refine hdone 0 fun x ↦ ?_
          fin_cases x <;> first
            | exact iff_of_true (by decide) ‹_›
            | exact iff_of_false (by decide) ‹_›
      · have h1 : (1 : A7) ∉ B := fun h ↦ h0 (h01.mpr h)
        have h5 : (5 : A7) ∉ B := fun h ↦ h0 (h5_iff.mp h).1
        have h4 : (4 : A7) ∉ B := fun h ↦ h5 (h45.mp h)
        by_cases h2 : (2 : A7) ∈ B
        · have h3 := h23.mp h2
          refine hdone 1 fun x ↦ ?_
          fin_cases x <;> first
            | exact iff_of_true (by decide) ‹_›
            | exact iff_of_false (by decide) ‹_›
        · exfalso
          have h3 : (3 : A7) ∉ B := fun h ↦ h2 (h23.mpr h)
          obtain ⟨x, hx⟩ := B.isIsolated.nonempty
          fin_cases x <;> exact absurd hx ‹_›

instance : Finite (IsoSub sec5Lang A7) :=
  Finite.of_surjective a7Iso a7Iso_surjective

/-- A subset `S ⊆ Fin 6` determines an `IsolatedFrame` of `A₇` iff `S` belongs to
`fig1FrameList`. -/
theorem a7_isolatedFrame_iff (S : Finset (Fin 6)) :
    (∃ F : IsolatedFrame sec5Lang A7, F.carrier = a7Iso '' (S : Set (Fin 6))) ↔
      S ∈ fig1FrameList :=
  fig1_isolatedFrame_iff a7Iso a7Iso_injective a7Iso_surjective a7Iso_top
    a7Iso_le_iff a7Iso_inter_34 S

/-- Every `IsolatedFrame` of `A₇` has carrier equal to `a7Iso '' S` for one of the 27 listed
frames `S ∈ fig1FrameList`. -/
theorem a7_frame_eq_image (F : IsolatedFrame sec5Lang A7) :
    ∃ S ∈ fig1FrameList, F.carrier = a7Iso '' (S : Set (Fin 6)) :=
  fig1_frame_eq_image a7Iso a7Iso_injective a7Iso_surjective a7Iso_top
    a7Iso_le_iff a7Iso_inter_34 F

end AlgebraA7Step1

section AlgebraA7Step2

/-- Concrete frame of `A₇` associated to any `S ∈ fig1FrameList`. -/
noncomputable def a7FrameOf (S : Finset (Fin 6)) (hS : S ∈ fig1FrameList) :
    IsolatedFrame sec5Lang A7 :=
  ((a7_isolatedFrame_iff S).mpr hS).choose

theorem a7FrameOf_carrier (S : Finset (Fin 6)) (hS : S ∈ fig1FrameList) :
    (a7FrameOf S hS).carrier = a7Iso '' (S : Set (Fin 6)) :=
  ((a7_isolatedFrame_iff S).mpr hS).choose_spec

/-- Element `a7Iso i` inside `a7FrameOf S hS` for `i ∈ S`. -/
@[expose] noncomputable def a7FrameElem (S : Finset (Fin 6)) (hS : S ∈ fig1FrameList)
    (i : Fin 6) (hi : i ∈ S) : (a7FrameOf S hS).Elem :=
  ⟨a7Iso i, (a7FrameOf_carrier S hS).symm ▸ ⟨i, hi, rfl⟩⟩

theorem a7_mem_compSub_of_frame (S : Finset (Fin 6)) (hS : S ∈ fig1FrameList)
    (i : Fin 6) (hi : i ∈ S) (x : A7) :
    x ∈ (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS i hi) ↔
      (a7Mem i x ∧ ∀ j ∈ S, fig1Le j i → j ≠ i → ¬a7Mem j x) := by
  rw [(a7FrameOf S hS).mem_compSub_iff]
  simp only [a7FrameElem, mem_a7Iso_iff]
  constructor
  · rintro ⟨hix, hmin⟩
    refine ⟨hix, fun j hjS hji hjne hjx ↦ ?_⟩
    have hjlt : a7FrameElem S hS j hjS < a7FrameElem S hS i hi :=
      lt_of_le_of_ne ((a7Iso_le_iff j i).mpr hji)
        (fun h ↦ hjne (a7Iso_injective (congrArg Subtype.val h)))
    exact hmin _ hjlt ((mem_a7Iso_iff j x).mpr hjx)
  · rintro ⟨hix, hmin⟩
    refine ⟨hix, fun e he hxe ↦ ?_⟩
    have he' : e.1 ∈ a7Iso '' (S : Set (Fin 6)) :=
      (Set.ext_iff.mp (a7FrameOf_carrier S hS) e.1).mp e.2
    obtain ⟨j, hjS, hjeq⟩ := he'
    have hji : fig1Le j i := (a7Iso_le_iff j i).mp (hjeq ▸ le_of_lt he)
    have hjne : j ≠ i := fun h ↦ ne_of_lt he (Subtype.ext (hjeq.symm.trans (congrArg a7Iso h)))
    exact hmin j hjS hji hjne ((mem_a7Iso_iff j x).mp (hjeq ▸ hxe))

private lemma a7_isPHom_check (S : Finset (Fin 6)) (hS : S ∈ fig1FrameList)
    (i j : Fin 6) (hi : i ∈ S) (hj : j ∈ S) (hji : fig1Le i j) (hne : i ≠ j)
    (g : A7 → A7)
    (hmem : ∀ x : A7, (a7Mem i x ∧ ∀ t ∈ S, fig1Le t i → t ≠ i → ¬a7Mem t x) →
      (a7Mem j (g x) ∧ ∀ t ∈ S, fig1Le t j → t ≠ j → ¬a7Mem t (g x)))
    (hmap : ∀ x y : A7,
      (a7Mem i x ∧ ∀ t ∈ S, fig1Le t i → t ≠ i → ¬a7Mem t x) →
      (a7Mem i y ∧ ∀ t ∈ S, fig1Le t i → t ≠ i → ¬a7Mem t y) →
      g (a7Op x y) = a7Op (g x) (g y))
    (hph : ∀ x y : A7,
      (∃ k ∈ S, fig1Le j k ∧ a7Mem k (a7Op x y) ∧
        ∀ t ∈ S, fig1Le t k → t ≠ k → ¬a7Mem t (a7Op x y)) →
      a7Op x y = a7Op
        (if a7Mem i x ∧ ∀ t ∈ S, fig1Le t i → t ≠ i → ¬a7Mem t x then g x else x)
        (if a7Mem i y ∧ ∀ t ∈ S, fig1Le t i → t ≠ i → ¬a7Mem t y then g y else y)) :
    ∃ φ : (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS i hi) →[sec5Lang]
        (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS j hj),
      (∀ x, (φ x : A7) = g x.1) ∧
      IsPHom ((a7FrameOf S hS).compSub sec5_hasArityGE2) φ := by
  let φ : (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS i hi) →[sec5Lang]
      (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS j hj) :=
    mkSec5Hom a7Op a7_funMap_apply g
      (fun x hx ↦ (a7_mem_compSub_of_frame S hS j hj (g x)).mpr
        (hmem x ((a7_mem_compSub_of_frame S hS i hi x).mp hx)))
      (fun x y hx hy ↦ hmap x y
        ((a7_mem_compSub_of_frame S hS i hi x).mp hx)
        ((a7_mem_compSub_of_frame S hS i hi y).mp hy))
  refine ⟨φ, fun x ↦ mkSec5Hom_apply a7Op a7_funMap_apply g _ _ x, ?_⟩
  have hlt : a7FrameElem S hS i hi < a7FrameElem S hS j hj :=
    lt_of_le_of_ne ((a7Iso_le_iff i j).mpr hji)
      (fun h ↦ hne (a7Iso_injective (congrArg Subtype.val h)))
  refine sec5_isPHom_of_lt a7Op a7_funMap_apply _ hlt φ fun x y hk ↦ ?_
  have hk' : ∃ k ∈ S, fig1Le j k ∧ a7Mem k (a7Op x y) ∧
      ∀ t ∈ S, fig1Le t k → t ≠ k → ¬a7Mem t (a7Op x y) := by
    obtain ⟨ek, hjk, hmemk⟩ := hk
    have hek2 : ek.1 ∈ a7Iso '' (S : Set (Fin 6)) :=
      (Set.ext_iff.mp (a7FrameOf_carrier S hS) ek.1).mp ek.2
    obtain ⟨k, hkS, hkeq⟩ := hek2
    have hek_eq : ek = a7FrameElem S hS k hkS := Subtype.ext hkeq.symm
    rw [hek_eq] at hjk hmemk
    exact ⟨k, hkS, (a7Iso_le_iff j k).mp hjk, (a7_mem_compSub_of_frame S hS k hkS _).mp hmemk⟩
  have hpw : ∀ z : A7, piecewiseFun φ z =
      if a7Mem i z ∧ ∀ t ∈ S, fig1Le t i → t ≠ i → ¬a7Mem t z then g z else z := fun z ↦ by
    by_cases hz : z ∈ (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS i hi)
    · have hz' := (a7_mem_compSub_of_frame S hS i hi z).mp hz
      rw [piecewiseFun_of_mem _ hz, ite_eq_left_iff.mpr (fun h ↦ absurd hz' h)]
      exact mkSec5Hom_apply a7Op a7_funMap_apply g _ _ ⟨z, hz⟩
    · have hz' : ¬(a7Mem i z ∧ ∀ t ∈ S, fig1Le t i → t ≠ i → ¬a7Mem t z) :=
        fun h ↦ hz ((a7_mem_compSub_of_frame S hS i hi z).mpr h)
      rw [piecewiseFun_of_not_mem _ hz, ite_eq_right_iff.mpr (fun h ↦ absurd h hz')]
  rw [hpw x, hpw y]
  exact hph x y hk'

/-- Verification of the valid P-homomorphisms (`φ₁₃, φ₁₄, φ₂₃, φ₂₄, φ₃₄, φ₃₆, φ₄₆`, with
`φ₄₆(a₈) = a₁₀`) in the full frame `{1,2,3,4,5,6}` of `A₇`. -/
theorem a7_frame1_paper_phoms :
    let S : Finset (Fin 6) := {0, 1, 2, 3, 4, 5}
    let hS : S ∈ fig1FrameList := by decide
    let F := a7FrameOf S hS
    let e : Fin 6 → F.Elem := fun i ↦ a7FrameElem S hS i (by fin_cases i <;> decide)
    (∃ φ : F.compSub sec5_hasArityGE2 (e 0) →[sec5Lang] F.compSub sec5_hasArityGE2 (e 2),
      (∀ x, (φ x : A7) = if x.1 = 0 then 4 else 5) ∧
      IsPHom (F.compSub sec5_hasArityGE2) φ) ∧
    (∃ φ : F.compSub sec5_hasArityGE2 (e 0) →[sec5Lang] F.compSub sec5_hasArityGE2 (e 3),
      (∀ x, (φ x : A7) = if x.1 = 0 then 6 else 7) ∧
      IsPHom (F.compSub sec5_hasArityGE2) φ) ∧
    (∃ φ : F.compSub sec5_hasArityGE2 (e 1) →[sec5Lang] F.compSub sec5_hasArityGE2 (e 2),
      (∀ x, (φ x : A7) = if x.1 = 2 then 4 else 5) ∧
      IsPHom (F.compSub sec5_hasArityGE2) φ) ∧
    (∃ φ : F.compSub sec5_hasArityGE2 (e 1) →[sec5Lang] F.compSub sec5_hasArityGE2 (e 3),
      (∀ x, (φ x : A7) = if x.1 = 2 then 6 else 7) ∧
      IsPHom (F.compSub sec5_hasArityGE2) φ) ∧
    (∃ φ : F.compSub sec5_hasArityGE2 (e 2) →[sec5Lang] F.compSub sec5_hasArityGE2 (e 3),
      (∀ x, (φ x : A7) = if x.1 = 4 then 6 else 7) ∧
      IsPHom (F.compSub sec5_hasArityGE2) φ) ∧
    (∃ φ : F.compSub sec5_hasArityGE2 (e 2) →[sec5Lang] F.compSub sec5_hasArityGE2 (e 5),
      (∀ x, (φ x : A7) = if x.1 = 4 then 10 else 9) ∧
      IsPHom (F.compSub sec5_hasArityGE2) φ) ∧
    (∃ φ : F.compSub sec5_hasArityGE2 (e 3) →[sec5Lang] F.compSub sec5_hasArityGE2 (e 5),
      (∀ x, (φ x : A7) = if x.1 = 6 then 10 else 9) ∧
      IsPHom (F.compSub sec5_hasArityGE2) φ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact a7_isPHom_check {0, 1, 2, 3, 4, 5} (by decide) 0 2 (by decide) (by decide)
      (by decide) (by decide) (fun x ↦ if x = 0 then 4 else 5) (by decide) (by decide) (by decide)
  · exact a7_isPHom_check {0, 1, 2, 3, 4, 5} (by decide) 0 3 (by decide) (by decide)
      (by decide) (by decide) (fun x ↦ if x = 0 then 6 else 7) (by decide) (by decide) (by decide)
  · exact a7_isPHom_check {0, 1, 2, 3, 4, 5} (by decide) 1 2 (by decide) (by decide)
      (by decide) (by decide) (fun x ↦ if x = 2 then 4 else 5) (by decide) (by decide) (by decide)
  · exact a7_isPHom_check {0, 1, 2, 3, 4, 5} (by decide) 1 3 (by decide) (by decide)
      (by decide) (by decide) (fun x ↦ if x = 2 then 6 else 7) (by decide) (by decide) (by decide)
  · exact a7_isPHom_check {0, 1, 2, 3, 4, 5} (by decide) 2 3 (by decide) (by decide)
      (by decide) (by decide) (fun x ↦ if x = 4 then 6 else 7) (by decide) (by decide) (by decide)
  · exact a7_isPHom_check {0, 1, 2, 3, 4, 5} (by decide) 2 5 (by decide) (by decide)
      (by decide) (by decide) (fun x ↦ if x = 4 then 10 else 9) (by decide) (by decide) (by decide)
  · exact a7_isPHom_check {0, 1, 2, 3, 4, 5} (by decide) 3 5 (by decide) (by decide)
      (by decide) (by decide) (fun x ↦ if x = 6 then 10 else 9) (by decide) (by decide) (by decide)

private lemma a7Iso_elem_lt_top {F : IsolatedFrame sec5Lang A7} (k : Fin 6) (hk : k ≠ 5)
    (hmem : a7Iso k ∈ F.carrier) : (⟨a7Iso k, hmem⟩ : F.Elem) < ⊤ :=
  lt_of_le_of_ne le_top fun h ↦
    hk (a7Iso_injective ((congrArg Subtype.val h).trans a7Iso_top.symm))

/-- No homomorphism exists from `A₇⁵⁻` (which contains the idempotent `a₉`) into `A₇⁶ \ A₇⁵`
(which contains no idempotent), ruling out all 12 frames containing `A₇⁵`. -/
theorem a7_no_hom_from_5 (F : IsolatedFrame sec5Lang A7) (h5 : a7Iso 4 ∈ F.carrier) :
    IsEmpty (F.compSub sec5_hasArityGE2 ⟨a7Iso 4, h5⟩ →[sec5Lang]
      F.compSub sec5_hasArityGE2 ⊤) := by
  refine ⟨fun φ ↦ ?_⟩
  have h8mem : (8 : A7) ∈ F.compSub sec5_hasArityGE2 ⟨a7Iso 4, h5⟩ := by
    rw [F.mem_compSub_iff]
    refine ⟨(mem_a7Iso_iff 4 8).mpr (by decide), fun j hj h8j ↦ ?_⟩
    obtain ⟨k, hk⟩ := a7Iso_surjective j.1
    have hlt : fig1Le k 4 ∧ k ≠ 4 :=
      ⟨(a7Iso_le_iff k 4).mp (hk ▸ le_of_lt hj),
       fun heq ↦ ne_of_lt hj (Subtype.ext (hk.symm.trans (congrArg a7Iso heq)))⟩
    exact (by decide : ∀ k : Fin 6, fig1Le k 4 ∧ k ≠ 4 → ¬a7Mem k 8)
      k hlt ((mem_a7Iso_iff k 8).mp (hk ▸ h8j))
  let z : A7 := (φ ⟨8, h8mem⟩ : A7)
  have hz_idem : z = a7Op z z :=
    sec5_hom_map_op a7Op a7_funMap_apply φ (x := ⟨8, h8mem⟩) (y := ⟨8, h8mem⟩) (z := ⟨8, h8mem⟩) rfl
  have hz_not5 : ¬a7Mem 4 z := fun h ↦
    ((F.mem_compSub_iff sec5_hasArityGE2 ⊤ z).mp (φ ⟨8, h8mem⟩).2).2 ⟨a7Iso 4, h5⟩
      (a7Iso_elem_lt_top 4 (by decide) h5) ((mem_a7Iso_iff 4 z).mpr h)
  exact hz_not5 ((by decide : ∀ z : A7, z = a7Op z z → a7Mem 4 z) z hz_idem)

/-- Exactly 12 frames in `fig1FrameList` contain index `4` (`A₇⁵`). -/
theorem fig1_mem_4_count : (fig1FrameList.filter fun S ↦ (4 : Fin 6) ∈ S).length = 12 := by
  decide

/-- In any `IsolatedSystem` for `A₇`, the frame cannot contain `A₇³`, `A₇⁴`, or `A₇⁵` (ruling out
all 12 `5`-containing frames and all 12 `5`-free frames containing `3` or `4`). -/
theorem a7_system_frame_forbids_3_4_5 (S : IsolatedSystem sec5_hasArityGE2 A7) :
    a7Iso 2 ∉ S.frame.carrier ∧ a7Iso 3 ∉ S.frame.carrier ∧ a7Iso 4 ∉ S.frame.carrier := by
  have hno5 : a7Iso 4 ∉ S.frame.carrier := fun h5 ↦
    (a7_no_hom_from_5 S.frame h5).false (S.hom (i := ⟨a7Iso 4, h5⟩) (j := ⊤) le_top)
  have htop_mem : ∀ x : A7, x = 8 ∨ x = 9 ∨ x = 10 →
      x ∈ S.frame.compSub sec5_hasArityGE2 ⊤ := fun x hx ↦ by
    rw [S.frame.mem_compSub_iff]
    refine ⟨trivial, fun j hj hxj ↦ ?_⟩
    obtain ⟨k, hk⟩ := a7Iso_surjective j.1
    have hk5 : k ≠ 5 := fun h ↦
      ne_of_lt hj (Subtype.ext (hk.symm.trans ((congrArg a7Iso h).trans a7Iso_top)))
    have hk4 : k ≠ 4 := fun h ↦ hno5 (h ▸ hk ▸ j.2)
    exact (by decide : ∀ k : Fin 6, ∀ x : A7,
      (x = 8 ∨ x = 9 ∨ x = 10) → k ≠ 5 → k ≠ 4 → ¬a7Mem k x)
      k x hx hk5 hk4 ((mem_a7Iso_iff k x).mp (hk ▸ hxj))
  have hcontra : ∀ (i : S.frame.Elem), (5 : A7) ∈ S.frame.compSub sec5_hasArityGE2 i →
      (a7Iso 2 ≤ i.1) → i < ⊤ → False := fun i h5i h2i hilt ↦ by
    let φ := S.hom (le_of_lt hilt)
    have hph := S.isPHom (le_of_lt hilt)
    have h8top := htop_mem 8 (Or.inl rfl)
    have h10top := htop_mem 10 (Or.inr (Or.inr rfl))
    have h8ni : (8 : A7) ∉ S.frame.compSub sec5_hasArityGE2 i := fun h ↦
      Set.disjoint_left.mp (S.frame.compSub_pairwise_disjoint sec5_hasArityGE2 (ne_of_lt hilt))
        h h8top
    have h9ni : (9 : A7) ∉ S.frame.compSub sec5_hasArityGE2 i := fun h ↦
      Set.disjoint_left.mp (S.frame.compSub_pairwise_disjoint sec5_hasArityGE2 (ne_of_lt hilt))
        h (htop_mem 9 (Or.inr (Or.inl rfl)))
    let z : A7 := (φ ⟨5, h5i⟩ : A7)
    have hzn2 : ¬a7Mem 2 z := fun h ↦
      ((S.frame.mem_compSub_iff sec5_hasArityGE2 ⊤ z).mp (φ ⟨5, h5i⟩).2).2 i hilt
        (h2i ((mem_a7Iso_iff 2 z).mpr h))
    have h58 : a7Op 5 8 = a7Op z 8 := by
      have h := hph.2.2 hilt (n := 2) PUnit.unit ![5, 8] ⟨⊤, le_rfl, h8top⟩
      simpa only [a7_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        piecewiseFun_of_mem _ h5i, piecewiseFun_of_not_mem _ h8ni] using h
    have hz8 : z = 8 :=
      (by decide : ∀ z : A7, ¬a7Mem 2 z → a7Op 5 8 = a7Op z 8 → z = 8) z hzn2 h58
    have h95 : a7Op 9 5 = a7Op 9 z := by
      have h := hph.2.2 hilt (n := 2) PUnit.unit ![9, 5] ⟨⊤, le_rfl, h10top⟩
      simpa only [a7_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        piecewiseFun_of_not_mem _ h9ni, piecewiseFun_of_mem _ h5i] using h
    rw [hz8] at h95
    exact absurd h95 (by decide)
  have hno3 : a7Iso 2 ∉ S.frame.carrier := fun h3 ↦ by
    have h5mem : (5 : A7) ∈ S.frame.compSub sec5_hasArityGE2 ⟨a7Iso 2, h3⟩ := by
      rw [S.frame.mem_compSub_iff]
      refine ⟨(mem_a7Iso_iff 2 5).mpr (by decide), fun j hj h5j ↦ ?_⟩
      obtain ⟨k, hk⟩ := a7Iso_surjective j.1
      have hlt : fig1Le k 2 ∧ k ≠ 2 :=
        ⟨(a7Iso_le_iff k 2).mp (hk ▸ le_of_lt hj),
         fun heq ↦ ne_of_lt hj (Subtype.ext (hk.symm.trans (congrArg a7Iso heq)))⟩
      exact (by decide : ∀ k : Fin 6, fig1Le k 2 ∧ k ≠ 2 → ¬a7Mem k 5)
        k hlt ((mem_a7Iso_iff k 5).mp (hk ▸ h5j))
    exact hcontra ⟨a7Iso 2, h3⟩ h5mem le_rfl (a7Iso_elem_lt_top 2 (by decide) h3)
  have hno4 : a7Iso 3 ∉ S.frame.carrier := fun h4 ↦ by
    have h5mem : (5 : A7) ∈ S.frame.compSub sec5_hasArityGE2 ⟨a7Iso 3, h4⟩ := by
      rw [S.frame.mem_compSub_iff]
      refine ⟨(mem_a7Iso_iff 3 5).mpr (by decide), fun j hj h5j ↦ ?_⟩
      obtain ⟨k, hk⟩ := a7Iso_surjective j.1
      have hlt : fig1Le k 3 ∧ k ≠ 3 :=
        ⟨(a7Iso_le_iff k 3).mp (hk ▸ le_of_lt hj),
         fun heq ↦ ne_of_lt hj (Subtype.ext (hk.symm.trans (congrArg a7Iso heq)))⟩
      have hk2 : k ≠ 2 := fun h ↦ hno3 (h ▸ hk ▸ j.2)
      exact (by decide : ∀ k : Fin 6, fig1Le k 3 ∧ k ≠ 3 → k ≠ 2 → ¬a7Mem k 5)
        k hlt hk2 ((mem_a7Iso_iff k 5).mp (hk ▸ h5j))
    exact hcontra ⟨a7Iso 3, h4⟩ h5mem ((a7Iso_le_iff 2 3).mpr (by decide))
      (a7Iso_elem_lt_top 3 (by decide) h4)
  exact ⟨hno3, hno4, hno5⟩

/-- On any `5`-free frame containing `A₇¹` or `A₇²`, any homomorphism sending `a₁ ↦ a₁₁` (for
`i = 0`) or `a₃ ↦ a₁₁` (for `i = 1`) fails `IsPHom` at `(a₁, a₉)` or `(a₃, a₉)`. -/
theorem a7_paper_phi16_or_phi26_not_isPHom (S : Finset (Fin 6)) (hS : S ∈ fig1FrameList)
    (i : Fin 6) (hi01 : i = 0 ∨ i = 1) (hiS : i ∈ S) (h4 : (4 : Fin 6) ∉ S)
    (φ : (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS i hiS) →[sec5Lang]
      (a7FrameOf S hS).compSub sec5_hasArityGE2 ⊤)
    (hval : (φ ⟨if i = 0 then 0 else 2, (a7_mem_compSub_of_frame S hS i hiS _).mpr (by
      rcases hi01 with rfl | rfl
      · exact ⟨by decide, fun j _ hji hjne ↦
          (by decide : ∀ j : Fin 6, fig1Le j 0 → j ≠ 0 → ¬a7Mem j 0) j hji hjne⟩
      · exact ⟨by decide, fun j _ hji hjne ↦
          (by decide : ∀ j : Fin 6, fig1Le j 1 → j ≠ 1 → ¬a7Mem j 2) j hji hjne⟩)⟩ : A7) = 10) :
    ¬IsPHom ((a7FrameOf S hS).compSub sec5_hasArityGE2) φ := by
  intro hph
  let a : A7 := if i = 0 then 0 else 2
  have hi5 : i ≠ 5 := by rcases hi01 with rfl | rfl <;> decide
  have hlt : a7FrameElem S hS i hiS < ⊤ := a7Iso_elem_lt_top i hi5 _
  have ham : a ∈ (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS i hiS) := by
    rw [a7_mem_compSub_of_frame]
    rcases hi01 with rfl | rfl
    · exact ⟨by decide, fun j _ hji hjne ↦
        (by decide : ∀ j : Fin 6, fig1Le j 0 → j ≠ 0 → ¬a7Mem j 0) j hji hjne⟩
    · exact ⟨by decide, fun j _ hji hjne ↦
        (by decide : ∀ j : Fin 6, fig1Le j 1 → j ≠ 1 → ¬a7Mem j 2) j hji hjne⟩
  have h8top : (8 : A7) ∈ (a7FrameOf S hS).compSub sec5_hasArityGE2 ⊤ := by
    rw [(a7FrameOf S hS).mem_compSub_iff]
    refine ⟨trivial, fun j hj h8j ↦ ?_⟩
    have hj2 : j.1 ∈ a7Iso '' (S : Set (Fin 6)) :=
      (Set.ext_iff.mp (a7FrameOf_carrier S hS) j.1).mp j.2
    obtain ⟨k, hkS, hkeq⟩ := hj2
    have hk5 : k ≠ 5 := fun h ↦
      ne_of_lt hj (Subtype.ext (hkeq.symm.trans ((congrArg a7Iso h).trans a7Iso_top)))
    have hk4 : k ≠ 4 := fun h ↦ h4 (h ▸ hkS)
    exact (by decide : ∀ k : Fin 6, k ≠ 5 → k ≠ 4 → ¬a7Mem k 8)
      k hk5 hk4 ((mem_a7Iso_iff k 8).mp (hkeq ▸ h8j))
  have h8ni : (8 : A7) ∉ (a7FrameOf S hS).compSub sec5_hasArityGE2 (a7FrameElem S hS i hiS) :=
    fun h ↦ by
      have h8m := ((a7_mem_compSub_of_frame S hS i hiS 8).mp h).1
      rcases hi01 with rfl | rfl <;> exact absurd h8m (by decide)
  have h8eq : a7Op a 8 = 8 := by rcases hi01 with rfl | rfl <;> decide
  have hfun8 : funMap (L := sec5Lang) (n := 2) PUnit.unit ![a, 8] ∈
      (a7FrameOf S hS).compSub sec5_hasArityGE2 ⊤ := by
    rw [a7_funMap_apply]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, h8eq] using h8top
  have heq := hph.2.2 hlt (n := 2) PUnit.unit ![a, 8] ⟨⊤, le_rfl, hfun8⟩
  simp only [a7_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    piecewiseFun_of_mem _ ham, piecewiseFun_of_not_mem _ h8ni] at heq
  change a7Op a 8 = a7Op (φ ⟨a, ham⟩ : A7) 8 at heq
  rw [hval, h8eq] at heq
  exact absurd heq (by decide)

/-- Repaired underlying transition map for `A₇`: sends `a₁, a₃ ↦ a₅` (`0, 2 ↦ 4`) and
`a₂, a₄ ↦ a₆` (`1, 3 ↦ 5`). -/
@[expose] def a7RepFun (x : A7) : A7 :=
  match x with
  | 0 | 2 => 4
  | 1 | 3 => 5
  | y => y

private noncomputable def mkA7RepSystem (S : Finset (Fin 6)) (hS : S ∈ fig1FrameList)
    (hsub : ∀ k ∈ S, k = 0 ∨ k = 1 ∨ k = 5) : IsolatedSystem sec5_hasArityGE2 A7 := by
  classical
  let F := a7FrameOf S hS
  have he_cases : ∀ e : F.Elem, e.1 = a7Iso 0 ∨ e.1 = a7Iso 1 ∨ e.1 = a7Iso 5 := fun e ↦ by
    have he2 : e.1 ∈ a7Iso '' (S : Set (Fin 6)) :=
      (Set.ext_iff.mp (a7FrameOf_carrier S hS) e.1).mp e.2
    obtain ⟨k, hkS, hkeq⟩ := he2
    rcases hsub k hkS with rfl | rfl | rfl
    · exact Or.inl hkeq.symm
    · exact Or.inr (Or.inl hkeq.symm)
    · exact Or.inr (Or.inr hkeq.symm)
  have hlt_cases : ∀ {i j : F.Elem}, i < j → (i.1 = a7Iso 0 ∨ i.1 = a7Iso 1) ∧ j = ⊤ := by
    intro i j hij
    rcases he_cases i with hi | hi | hi <;> rcases he_cases j with hj | hj | hj
    · exact absurd (Subtype.ext (hi.trans hj.symm)) (ne_of_lt hij)
    · exact absurd ((a7Iso_le_iff 0 1).mp (hi ▸ hj ▸ le_of_lt hij)) (by decide)
    · exact ⟨Or.inl hi, Subtype.ext (hj.trans a7Iso_top)⟩
    · exact absurd ((a7Iso_le_iff 1 0).mp (hi ▸ hj ▸ le_of_lt hij)) (by decide)
    · exact absurd (Subtype.ext (hi.trans hj.symm)) (ne_of_lt hij)
    · exact ⟨Or.inr hi, Subtype.ext (hj.trans a7Iso_top)⟩
    · exact absurd ((a7Iso_le_iff 5 0).mp (hi ▸ hj ▸ le_of_lt hij)) (by decide)
    · exact absurd ((a7Iso_le_iff 5 1).mp (hi ▸ hj ▸ le_of_lt hij)) (by decide)
    · exact absurd (Subtype.ext (hi.trans hj.symm)) (ne_of_lt hij)
  have h45_top : ∀ x : A7, x = 4 ∨ x = 5 → x ∈ F.compSub sec5_hasArityGE2 ⊤ := fun x hx ↦ by
    rw [F.mem_compSub_iff]
    refine ⟨trivial, fun j hj hxj ↦ ?_⟩
    rcases he_cases j with h | h | h
    · exact (by decide : ∀ x : A7, x = 4 ∨ x = 5 → ¬a7Mem 0 x)
        x hx ((mem_a7Iso_iff 0 x).mp (h ▸ hxj))
    · exact (by decide : ∀ x : A7, x = 4 ∨ x = 5 → ¬a7Mem 1 x)
        x hx ((mem_a7Iso_iff 1 x).mp (h ▸ hxj))
    · exact ne_of_lt hj (Subtype.ext (h.trans a7Iso_top))
  let hom : ∀ ⦃i j : F.Elem⦄, i ≤ j →
      F.compSub sec5_hasArityGE2 i →[sec5Lang] F.compSub sec5_hasArityGE2 j :=
    fun i j hij ↦
      if h : i = j then
        h ▸ Hom.id sec5Lang (F.compSub sec5_hasArityGE2 i)
      else
        mkSec5Hom a7Op a7_funMap_apply a7RepFun
          (fun x hx ↦ by
            obtain ⟨hi, rfl⟩ := hlt_cases (lt_of_le_of_ne hij h)
            have hxi := ((F.mem_compSub_iff sec5_hasArityGE2 i x).mp hx).1
            rcases hi with hi | hi
            · exact h45_top (a7RepFun x)
                ((by decide : ∀ x : A7, a7Mem 0 x → a7RepFun x = 4 ∨ a7RepFun x = 5)
                  x ((mem_a7Iso_iff 0 x).mp (hi ▸ hxi)))
            · exact h45_top (a7RepFun x)
                ((by decide : ∀ x : A7, a7Mem 1 x → a7RepFun x = 4 ∨ a7RepFun x = 5)
                  x ((mem_a7Iso_iff 1 x).mp (hi ▸ hxi))))
          (fun x y hx hy ↦ by
            obtain ⟨hi, _⟩ := hlt_cases (lt_of_le_of_ne hij h)
            have hxi := ((F.mem_compSub_iff sec5_hasArityGE2 i x).mp hx).1
            have hyi := ((F.mem_compSub_iff sec5_hasArityGE2 i y).mp hy).1
            rcases hi with hi | hi
            · exact (by decide : ∀ x y : A7, a7Mem 0 x → a7Mem 0 y →
                a7RepFun (a7Op x y) = a7Op (a7RepFun x) (a7RepFun y))
                x y ((mem_a7Iso_iff 0 x).mp (hi ▸ hxi)) ((mem_a7Iso_iff 0 y).mp (hi ▸ hyi))
            · exact (by decide : ∀ x y : A7, a7Mem 1 x → a7Mem 1 y →
                a7RepFun (a7Op x y) = a7Op (a7RepFun x) (a7RepFun y))
                x y ((mem_a7Iso_iff 1 x).mp (hi ▸ hxi)) ((mem_a7Iso_iff 1 y).mp (hi ▸ hyi)))
  have hds : DirectedSystem (fun i ↦ F.compSub sec5_hasArityGE2 i) (fun _ _ h ↦ hom h) :=
    { map_self := fun i x ↦ by simp [hom]
      map_map := fun k j i hij hjk x ↦ by
        rcases eq_or_lt_of_le hij with rfl | hij_lt
        · simp [hom]
        · rcases eq_or_lt_of_le hjk with rfl | hjk_lt
          · simp [hom]
          · obtain ⟨_, rfl⟩ := hlt_cases hij_lt
            exact absurd hjk_lt (not_lt_of_ge le_top) }
  have hph : ∀ {i j : F.Elem} (hij : i ≤ j),
      IsPHom (F.compSub sec5_hasArityGE2) (hom hij) := fun {i j} hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp only [hom, ↓reduceDIte]
      exact isPHom_id _ i
    · have hne : i ≠ j := ne_of_lt hlt
      obtain ⟨hi, rfl⟩ := hlt_cases hlt
      refine sec5_isPHom_of_lt a7Op a7_funMap_apply _ hlt (hom hij) fun x y ⟨k, hjk, hxyk⟩ ↦ ?_
      have hk : k = ⊤ := eq_top_iff.mpr hjk
      subst hk
      have hxy_ni : a7Op x y ∉ i.1 :=
        ((F.mem_compSub_iff sec5_hasArityGE2 ⊤ _).mp hxyk).2 i hlt
      have hcomp_eq : ∀ z : A7, z ∈ F.compSub sec5_hasArityGE2 i ↔ z ∈ i.1 := fun z ↦ by
        rw [F.mem_compSub_iff]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun t hti _ ↦ ?_⟩⟩
        obtain ⟨_, rfl⟩ := hlt_cases hti
        exact absurd hlt (not_lt_of_ge le_top)
      have hpw : ∀ z : A7,
          piecewiseFun (hom hij) z = if z ∈ i.1 then a7RepFun z else z := fun z ↦ by
        by_cases hz : z ∈ F.compSub sec5_hasArityGE2 i
        · have hz' := (hcomp_eq z).mp hz
          rw [piecewiseFun_of_mem _ hz, ite_eq_left_iff.mpr (fun h ↦ absurd hz' h)]
          simp only [hom, hne, ↓reduceDIte, mkSec5Hom_apply]
        · have hz' : z ∉ i.1 := fun h ↦ hz ((hcomp_eq z).mpr h)
          rw [piecewiseFun_of_not_mem _ hz, ite_eq_right_iff.mpr (fun h ↦ absurd h hz')]
      rw [hpw x, hpw y]
      rcases hi with hi | hi
      · have hxy0 : ¬a7Mem 0 (a7Op x y) := fun h ↦ hxy_ni (hi ▸ (mem_a7Iso_iff 0 _).mpr h)
        have hiff : ∀ z : A7, (z ∈ i.1) ↔ a7Mem 0 z := fun z ↦ by rw [hi, mem_a7Iso_iff]
        simp only [hiff]
        exact (by decide : ∀ x y : A7, ¬a7Mem 0 (a7Op x y) →
          a7Op x y = a7Op (if a7Mem 0 x then a7RepFun x else x)
            (if a7Mem 0 y then a7RepFun y else y)) x y hxy0
      · have hxy1 : ¬a7Mem 1 (a7Op x y) := fun h ↦ hxy_ni (hi ▸ (mem_a7Iso_iff 1 _).mpr h)
        have hiff : ∀ z : A7, (z ∈ i.1) ↔ a7Mem 1 z := fun z ↦ by rw [hi, mem_a7Iso_iff]
        simp only [hiff]
        exact (by decide : ∀ x y : A7, ¬a7Mem 1 (a7Op x y) →
          a7Op x y = a7Op (if a7Mem 1 x then a7RepFun x else x)
            (if a7Mem 1 y then a7RepFun y else y)) x y hxy1
  exact ⟨F, hom, isSoundPHomSet_of_directedSystem_isPHom sec5_hasArityGE2 F hom hds hph⟩

/-- Repaired system of isolated algebras for `A₇` on frame `{1, 2, 6}`. -/
noncomputable def a7System22 : IsolatedSystem sec5_hasArityGE2 A7 :=
  mkA7RepSystem {0, 1, 5} (by decide) (by decide)

/-- Repaired system of isolated algebras for `A₇` on frame `{2, 6}`. -/
noncomputable def a7System23 : IsolatedSystem sec5_hasArityGE2 A7 :=
  mkA7RepSystem {1, 5} (by decide) (by decide)

/-- Repaired system of isolated algebras for `A₇` on frame `{1, 6}`. -/
noncomputable def a7System24 : IsolatedSystem sec5_hasArityGE2 A7 :=
  mkA7RepSystem {0, 5} (by decide) (by decide)

/-- Complete repaired classification of frames of `A₇` admitting a system of isolated algebras
(see `README.md#formalization-notes`): a frame `S ∈ fig1FrameList` admits an `IsolatedSystem` iff
`S` is one of the
three frames `{1, 2, 6}`, `{2, 6}`, `{1, 6}`. -/
theorem a7_has_isolatedSystem_iff (S : Finset (Fin 6)) :
    (∃ sys : IsolatedSystem sec5_hasArityGE2 A7, sys.frame.carrier = a7Iso '' (S : Set (Fin 6))) ↔
      S = {0, 1, 5} ∨ S = {1, 5} ∨ S = {0, 5} := by
  constructor
  · rintro ⟨sys, hcar⟩
    have hS : S ∈ fig1FrameList := (a7_isolatedFrame_iff S).mp ⟨sys.frame, hcar⟩
    obtain ⟨hno2, hno3, hno4⟩ := a7_system_frame_forbids_3_4_5 sys
    have h2 : (2 : Fin 6) ∉ S := fun h ↦ hno2 (hcar.symm ▸ ⟨2, h, rfl⟩)
    have h3 : (3 : Fin 6) ∉ S := fun h ↦ hno3 (hcar.symm ▸ ⟨3, h, rfl⟩)
    have h4 : (4 : Fin 6) ∉ S := fun h ↦ hno4 (hcar.symm ▸ ⟨4, h, rfl⟩)
    exact (by decide : ∀ S : Finset (Fin 6), S ∈ fig1FrameList → (2 : Fin 6) ∉ S →
      (3 : Fin 6) ∉ S → (4 : Fin 6) ∉ S → S = {0, 1, 5} ∨ S = {1, 5} ∨ S = {0, 5}) S hS h2 h3 h4
  · rintro (rfl | rfl | rfl)
    · exact ⟨a7System22, a7FrameOf_carrier {0, 1, 5} (by decide)⟩
    · exact ⟨a7System23, a7FrameOf_carrier {1, 5} (by decide)⟩
    · exact ⟨a7System24, a7FrameOf_carrier {0, 5} (by decide)⟩

/-- The algebra `A₇` is a non-trivial Płonka sum. -/
theorem a7_isNontrivialPlonkaSum : IsNontrivialPlonkaSum sec5Lang A7 :=
  (decomposition_thm a7System22).2.2

end AlgebraA7Step2

end Papers.arxiv_2402_14681
