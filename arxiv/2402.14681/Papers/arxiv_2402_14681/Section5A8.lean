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
# Section 5: Algebra `A₈` (Non-Decomposability as a Płonka Sum)

This module formalizes the Section 5 analysis of algebra `A₈` (on `Fin 10`) from
Mruczek-Nasieniewska and Klonowski, *Decomposition of Płonka sums into direct systems*
(`arXiv:2402.14681`).

## Main declarations

- `A8`, `a8Op`, `a8Mem`, `a8Iso`, `a8Iso_surjective`: binary algebra `A₈` and classification of
  its 6 isolated subalgebras `A₈¹..A₈⁶`.
- `a8_isolatedFrame_iff`, `a8_frame_eq_image`: classification of the 27 frames of `A₈`.
- `a8_no_hom_12_to_36`, `a8_no_phom_12_to_45`: negative homomorphism and P-homomorphism witnesses
  for frame `(1)`.
- `a8_isEmpty_isolatedSystem`, `a8_not_isNontrivialPlonkaSum`: proof across all 27 frames that
  `A₈` admits no system of isolated algebras and is therefore not a non-trivial Płonka sum.

## Source correspondence

- Section 5, Table `Def.oper.A8` (`main.tex:853–872`), Step 1.1–1.2, and Step 2 (`main.tex:1783–
  1890`), applying Corollary 27 (`wn:decomposition`).
-/

public section

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section AlgebraA8Step1

/-- Carrier of algebra `A₈`, indexing `a₁, …, a₁₀` by `0, …, 9 : Fin 10`. -/
abbrev A8 := Fin 10

/-- Binary operation `*` of algebra `A₈`. -/
@[expose] def a8Op (x y : A8) : A8 :=
  match x with
  | 0 => match y with
    | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 5
    | 5 => 5 | 6 => 7 | 7 => 7 | 8 => 8 | 9 => 8
  | 1 => match y with
    | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 5
    | 5 => 5 | 6 => 7 | 7 => 7 | 8 => 8 | 9 => 8
  | 2 => match y with
    | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 4
    | 5 => 4 | 6 => 6 | 7 => 6 | 8 => 9 | 9 => 9
  | 3 => match y with
    | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 4
    | 5 => 4 | 6 => 6 | 7 => 6 | 8 => 9 | 9 => 9
  | 4 | 5 => match y with
    | 0 => 5 | 1 => 5 | 2 => 4 | 3 => 4 | 4 => 4
    | 5 => 4 | 6 => 8 | 7 => 8 | 8 => 8 | 9 => 8
  | 6 | 7 => match y with
    | 0 => 7 | 1 => 7 | 2 => 6 | 3 => 6 | 4 => 8
    | 5 => 8 | 6 => 6 | 7 => 6 | 8 => 8 | 9 => 8
  | 8 => match y with
    | 0 => 8 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8
    | 5 => 8 | 6 => 8 | 7 => 8 | 8 => 9 | 9 => 8
  | 9 => match y with
    | 0 => 8 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8
    | 5 => 8 | 6 => 8 | 7 => 8 | 8 => 8 | 9 => 8

instance : sec5Lang.Structure A8 where
  funMap {n} fn x :=
    match n, fn with
    | 2, PUnit.unit => a8Op (x 0) (x 1)
    | 0, fn | 1, fn | _ + 3, fn => Empty.elim fn

@[simp] theorem a8_funMap_apply (a : Fin 2 → A8) :
    funMap (M := A8) (L := sec5Lang) (n := 2) PUnit.unit a = a8Op (a 0) (a 1) := rfl

/-- Decidable membership predicate for the six isolated subalgebras `A₈¹..A₈⁶` of `A₈`. -/
@[expose] def a8Mem (i : Fin 6) (x : A8) : Prop :=
  match i with
  | 0 => x = 0
  | 1 => x = 1
  | 2 => x.val ≤ 3
  | 3 => x.val ≤ 5
  | 4 => x.val ≤ 3 ∨ x = 6 ∨ x = 7
  | 5 => True

instance : DecidableRel a8Mem := fun i x ↦
  match i with
  | 0 => inferInstanceAs (Decidable (x = 0))
  | 1 => inferInstanceAs (Decidable (x = 1))
  | 2 => inferInstanceAs (Decidable (x.val ≤ 3))
  | 3 => inferInstanceAs (Decidable (x.val ≤ 5))
  | 4 => inferInstanceAs (Decidable (x.val ≤ 3 ∨ x = 6 ∨ x = 7))
  | 5 => inferInstanceAs (Decidable True)

/-- Indexing `Fin 6 → IsoSub sec5Lang A8` of the six isolated subalgebras `A₈¹..A₈⁶`. -/
def a8Iso : Fin 6 → IsoSub sec5Lang A8
  | 0 => mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 0) (by decide) ⟨0, by decide⟩ (by decide)
  | 1 => mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 1) (by decide) ⟨1, by decide⟩ (by decide)
  | 2 => mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 2) (by decide) ⟨0, by decide⟩ (by decide)
  | 3 => mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 3) (by decide) ⟨0, by decide⟩ (by decide)
  | 4 => mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 4) (by decide) ⟨0, by decide⟩ (by decide)
  | 5 => ⊤

@[simp] theorem mem_a8Iso_iff (i : Fin 6) (x : A8) : x ∈ a8Iso i ↔ a8Mem i x := by
  fin_cases i
  · exact mem_mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 0) _ _ _ x
  · exact mem_mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 1) _ _ _ x
  · exact mem_mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 2) _ _ _ x
  · exact mem_mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 3) _ _ _ x
  · exact mem_mkSec5IsoSub a8Op a8_funMap_apply (a8Mem 4) _ _ _ x
  · exact Iff.rfl

theorem a8Iso_top : a8Iso 5 = ⊤ := by
  unfold a8Iso
  rfl

theorem a8Iso_le_iff (i j : Fin 6) : a8Iso i ≤ a8Iso j ↔ fig1Le i j := by
  have h : (∀ x : A8, a8Mem i x → a8Mem j x) ↔ fig1Le i j :=
    (by decide : ∀ i j : Fin 6, (∀ x : A8, a8Mem i x → a8Mem j x) ↔ fig1Le i j) i j
  simpa only [IsConcreteLE.le_iff, mem_a8Iso_iff] using h

theorem a8Iso_injective : Function.Injective a8Iso := fun i j h ↦
  (by decide : ∀ i j : Fin 6, fig1Le i j → fig1Le j i → i = j) i j
    ((a8Iso_le_iff i j).mp (le_of_eq h)) ((a8Iso_le_iff j i).mp (le_of_eq h.symm))

theorem a8Iso_inter_34 : (a8Iso 3 : Set A8) ∩ (a8Iso 4 : Set A8) = (a8Iso 2 : Set A8) := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_a8Iso_iff]
  exact (by decide : ∀ x : A8, a8Mem 3 x ∧ a8Mem 4 x ↔ a8Mem 2 x) x

/-- Every isolated subalgebra of `A₈` is one of `a8Iso 0, …, a8Iso 5`. -/
theorem a8Iso_surjective : Function.Surjective a8Iso := by
  intro B
  have hcl := op_mem_of_mem a8Op a8_funMap_apply B
  have hbk := mem_of_op_mem a8Op a8_funMap_apply B
  have h23 : (2 : A8) ∈ B ↔ (3 : A8) ∈ B := ⟨fun h ↦ hcl 2 2 h h, fun h ↦ hcl 3 3 h h⟩
  have h2_iff : (2 : A8) ∈ B ↔ (0 : A8) ∈ B ∧ (1 : A8) ∈ B :=
    ⟨fun h ↦ hbk 0 1 h, fun ⟨h0, h1⟩ ↦ hcl 0 1 h0 h1⟩
  have h4_imp2 : (4 : A8) ∈ B → (2 : A8) ∈ B := fun h ↦ (hbk 2 4 h).1
  have h45 : (4 : A8) ∈ B ↔ (5 : A8) ∈ B :=
    ⟨fun h ↦ hcl 0 4 (h2_iff.mp (h4_imp2 h)).1 h, fun h ↦ hcl 5 5 h h⟩
  have h6_imp2 : (6 : A8) ∈ B → (2 : A8) ∈ B := fun h ↦ (hbk 2 6 h).1
  have h67 : (6 : A8) ∈ B ↔ (7 : A8) ∈ B :=
    ⟨fun h ↦ hcl 0 6 (h2_iff.mp (h6_imp2 h)).1 h, fun h ↦ hcl 7 7 h h⟩
  have h89 : (8 : A8) ∈ B ↔ (9 : A8) ∈ B := ⟨fun h ↦ hcl 8 8 h h, fun h ↦ hcl 9 9 h h⟩
  have h8_iff : (8 : A8) ∈ B ↔ (4 : A8) ∈ B ∧ (6 : A8) ∈ B :=
    ⟨fun h ↦ hbk 4 6 h, fun ⟨h4, h6⟩ ↦ hcl 4 6 h4 h6⟩
  have hdone : ∀ (i : Fin 6), (∀ x : A8, a8Mem i x ↔ x ∈ B) → ∃ k, a8Iso k = B :=
    fun i h ↦ ⟨i, SetLike.ext fun x ↦ (mem_a8Iso_iff i x).trans (h x)⟩
  by_cases h4 : (4 : A8) ∈ B
  · have h2 := h4_imp2 h4; obtain ⟨h0, h1⟩ := h2_iff.mp h2
    have h3 := h23.mp h2; have h5 := h45.mp h4
    by_cases h6 : (6 : A8) ∈ B
    · have h7 := h67.mp h6; have h8 := h8_iff.mpr ⟨h4, h6⟩; have h9 := h89.mp h8
      refine hdone 5 fun x ↦ ?_
      fin_cases x <;> exact iff_of_true (by decide) ‹_›
    · have h7 : (7 : A8) ∉ B := fun h ↦ h6 (h67.mpr h)
      have h8 : (8 : A8) ∉ B := fun h ↦ h6 (h8_iff.mp h).2
      have h9 : (9 : A8) ∉ B := fun h ↦ h8 (h89.mpr h)
      refine hdone 3 fun x ↦ ?_
      fin_cases x <;> first
        | exact iff_of_true (by decide) ‹_›
        | exact iff_of_false (by decide) ‹_›
  · have h5 : (5 : A8) ∉ B := fun h ↦ h4 (h45.mpr h)
    have h8 : (8 : A8) ∉ B := fun h ↦ h4 (h8_iff.mp h).1
    have h9 : (9 : A8) ∉ B := fun h ↦ h8 (h89.mpr h)
    by_cases h6 : (6 : A8) ∈ B
    · have h2 := h6_imp2 h6; obtain ⟨h0, h1⟩ := h2_iff.mp h2
      have h3 := h23.mp h2; have h7 := h67.mp h6
      refine hdone 4 fun x ↦ ?_
      fin_cases x <;> first
        | exact iff_of_true (by decide) ‹_›
        | exact iff_of_false (by decide) ‹_›
    · have h7 : (7 : A8) ∉ B := fun h ↦ h6 (h67.mpr h)
      by_cases h0 : (0 : A8) ∈ B
      · by_cases h1 : (1 : A8) ∈ B
        · have h2 := h2_iff.mpr ⟨h0, h1⟩; have h3 := h23.mp h2
          refine hdone 2 fun x ↦ ?_
          fin_cases x <;> first
            | exact iff_of_true (by decide) ‹_›
            | exact iff_of_false (by decide) ‹_›
        · have h2 : (2 : A8) ∉ B := fun h ↦ h1 (h2_iff.mp h).2
          have h3 : (3 : A8) ∉ B := fun h ↦ h2 (h23.mpr h)
          refine hdone 0 fun x ↦ ?_
          fin_cases x <;> first
            | exact iff_of_true (by decide) ‹_›
            | exact iff_of_false (by decide) ‹_›
      · have h2 : (2 : A8) ∉ B := fun h ↦ h0 (h2_iff.mp h).1
        have h3 : (3 : A8) ∉ B := fun h ↦ h2 (h23.mpr h)
        by_cases h1 : (1 : A8) ∈ B
        · refine hdone 1 fun x ↦ ?_
          fin_cases x <;> first
            | exact iff_of_true (by decide) ‹_›
            | exact iff_of_false (by decide) ‹_›
        · exfalso
          obtain ⟨x, hx⟩ := B.isIsolated.nonempty
          fin_cases x <;> exact absurd hx ‹_›

instance : Finite (IsoSub sec5Lang A8) :=
  Finite.of_surjective a8Iso a8Iso_surjective

/-- A subset `S ⊆ Fin 6` determines an `IsolatedFrame` of `A₈` iff `S` belongs to
`fig1FrameList`. -/
theorem a8_isolatedFrame_iff (S : Finset (Fin 6)) :
    (∃ F : IsolatedFrame sec5Lang A8, F.carrier = a8Iso '' (S : Set (Fin 6))) ↔
      S ∈ fig1FrameList :=
  fig1_isolatedFrame_iff a8Iso a8Iso_injective a8Iso_surjective a8Iso_top
    a8Iso_le_iff a8Iso_inter_34 S

/-- Every `IsolatedFrame` of `A₈` has carrier equal to `a8Iso '' S` for some `S ∈ fig1FrameList`. -/
theorem a8_frame_eq_image (F : IsolatedFrame sec5Lang A8) :
    ∃ S ∈ fig1FrameList, F.carrier = a8Iso '' (S : Set (Fin 6)) :=
  fig1_frame_eq_image a8Iso a8Iso_injective a8Iso_surjective a8Iso_top
    a8Iso_le_iff a8Iso_inter_34 F

end AlgebraA8Step1

section AlgebraA8Step2

/-- The full isolated frame of `A₈` containing all six isolated subalgebras. -/
noncomputable def a8Frame1 : IsolatedFrame sec5Lang A8 :=
  ((a8_isolatedFrame_iff ({0, 1, 2, 3, 4, 5} : Finset (Fin 6))).mpr (by decide)).choose

theorem a8Frame1_carrier :
    a8Frame1.carrier = a8Iso '' (({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
  ((a8_isolatedFrame_iff ({0, 1, 2, 3, 4, 5} : Finset (Fin 6))).mpr (by decide)).choose_spec

/-- Element `a8Iso i` inside `a8Frame1`. -/
@[expose] noncomputable def a8F1Elem (i : Fin 6) : a8Frame1.Elem :=
  ⟨a8Iso i, a8Frame1_carrier.symm ▸ ⟨i, by fin_cases i <;> decide, rfl⟩⟩

theorem a8F1_mem_compSub (i : Fin 6) (x : A8) :
    x ∈ a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem i) ↔
      (a8Mem i x ∧ ∀ j : Fin 6, fig1Le j i → j ≠ i → ¬a8Mem j x) := by
  rw [a8Frame1.mem_compSub_iff]
  simp only [a8F1Elem, mem_a8Iso_iff]
  constructor
  · rintro ⟨hix, hmin⟩
    refine ⟨hix, fun j hji hjne hjx ↦ hmin (a8F1Elem j) ?_ ((mem_a8Iso_iff j x).mpr hjx)⟩
    exact lt_of_le_of_ne ((a8Iso_le_iff j i).mpr hji)
      (fun h ↦ hjne (a8Iso_injective (congrArg Subtype.val h)))
  · rintro ⟨hix, hmin⟩
    refine ⟨hix, fun e he hxe ↦ ?_⟩
    have he' : e.1 ∈ a8Iso '' (({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
      (Set.ext_iff.mp a8Frame1_carrier e.1).mp e.2
    obtain ⟨j, _, hjeq⟩ := he'
    have hji : fig1Le j i := (a8Iso_le_iff j i).mp (hjeq ▸ le_of_lt he)
    have hjne : j ≠ i := fun h ↦ ne_of_lt he (Subtype.ext (hjeq.symm.trans (congrArg a8Iso h)))
    exact hmin j hji hjne ((mem_a8Iso_iff j x).mp (hjeq ▸ hxe))

/-- In the full frame of `A₈`, no homomorphism exists from `A₈¹⁻` or `A₈²⁻` to `A₈³⁻` or `A₈⁶⁻`,
because `a₁, a₂` are idempotent while `{a₃, a₄}` and `{a₉, a₁₀}` have no idempotents. -/
theorem a8_no_hom_12_to_36 (i : Fin 6) (hi : i = 0 ∨ i = 1) (j : Fin 6) (hj : j = 2 ∨ j = 5) :
    IsEmpty (a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem i) →[sec5Lang]
      a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem j)) := by
  refine ⟨fun φ ↦ ?_⟩
  let a : A8 := if i = 0 then 0 else 1
  have ha : a ∈ a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem i) := by
    rw [a8F1_mem_compSub]; rcases hi with rfl | rfl <;> decide
  have ha_idem : a = a8Op a a := by rcases hi with rfl | rfl <;> decide
  let z : A8 := (φ ⟨a, ha⟩ : A8)
  have hz_idem : z = a8Op z z :=
    sec5_hom_map_op a8Op a8_funMap_apply φ (x := ⟨a, ha⟩) (y := ⟨a, ha⟩) (z := ⟨a, ha⟩) ha_idem
  have hz_mem := (a8F1_mem_compSub j z).mp (φ ⟨a, ha⟩).2
  rcases hj with rfl | rfl
  · exact (by decide : ∀ z : A8, z = a8Op z z →
      ¬(a8Mem 2 z ∧ ∀ k : Fin 6, fig1Le k 2 → k ≠ 2 → ¬a8Mem k z)) z hz_idem hz_mem
  · exact (by decide : ∀ z : A8, z = a8Op z z →
      ¬(a8Mem 5 z ∧ ∀ k : Fin 6, fig1Le k 5 → k ≠ 5 → ¬a8Mem k z)) z hz_idem hz_mem

/-- In the full frame of `A₈`, every homomorphism from `A₈¹⁻` or `A₈²⁻` to `A₈⁴⁻` (resp. `A₈⁵⁻`)
maps the generator to `a₅` (resp. `a₇`) and fails `IsPHom` (since `a₁*a₅ = a₆ ≠ a₅*a₅`,
`a₂*a₅ = a₆ ≠ a₅*a₅`, `a₁*a₇ = a₈ ≠ a₇*a₇`, `a₂*a₇ = a₈ ≠ a₇*a₇`). -/
theorem a8_no_phom_12_to_45 (i : Fin 6) (hi : i = 0 ∨ i = 1) (j : Fin 6) (hj : j = 3 ∨ j = 4)
    (φ : a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem i) →[sec5Lang]
      a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem j)) :
    ¬IsPHom (a8Frame1.compSub sec5_hasArityGE2) φ := by
  intro hph
  let a : A8 := if i = 0 then 0 else 1
  let b : A8 := if j = 3 then 4 else 6
  have ha : a ∈ a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem i) := by
    rw [a8F1_mem_compSub]; rcases hi with rfl | rfl <;> decide
  have ha_idem : a = a8Op a a := by rcases hi with rfl | rfl <;> decide
  let z : A8 := (φ ⟨a, ha⟩ : A8)
  have hz_idem : z = a8Op z z :=
    sec5_hom_map_op a8Op a8_funMap_apply φ (x := ⟨a, ha⟩) (y := ⟨a, ha⟩) (z := ⟨a, ha⟩) ha_idem
  have hz_mem := (a8F1_mem_compSub j z).mp (φ ⟨a, ha⟩).2
  have hzb : z = b := by
    rcases hj with rfl | rfl
    · exact (by decide : ∀ z : A8, z = a8Op z z →
        (a8Mem 3 z ∧ ∀ k : Fin 6, fig1Le k 3 → k ≠ 3 → ¬a8Mem k z) → z = 4) z hz_idem hz_mem
    · exact (by decide : ∀ z : A8, z = a8Op z z →
        (a8Mem 4 z ∧ ∀ k : Fin 6, fig1Le k 4 → k ≠ 4 → ¬a8Mem k z) → z = 6) z hz_idem hz_mem
  have hlt : a8F1Elem i < a8F1Elem j :=
    lt_of_le_of_ne ((a8Iso_le_iff i j).mpr (by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide))
      (fun h ↦ by
        have hij := a8Iso_injective (congrArg Subtype.val h)
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> exact absurd hij (by decide))
  have hab_mem : a8Op a b ∈ a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem j) := by
    rw [a8F1_mem_compSub]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  have hb_ni : b ∉ a8Frame1.compSub sec5_hasArityGE2 (a8F1Elem i) := by
    rw [a8F1_mem_compSub]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  have heq := hph.2.2 hlt (n := 2) PUnit.unit ![a, b] ⟨a8F1Elem j, le_rfl, hab_mem⟩
  simp only [a8_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    piecewiseFun_of_mem _ ha, piecewiseFun_of_not_mem _ hb_ni] at heq
  change a8Op a b = a8Op z b at heq
  rw [hzb] at heq
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> exact absurd heq (by decide)

/-- Across all 27 frames, no frame of `A₈` admits a system of isolated algebras. -/
theorem a8_isEmpty_isolatedSystem : IsEmpty (IsolatedSystem sec5_hasArityGE2 A8) := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨e₁, e₂, hene⟩ := exists_pair_ne S.frame.Elem
  have ⟨e, helt⟩ : ∃ e : S.frame.Elem, e < ⊤ := by
    by_cases h1 : e₁ = ⊤
    · exact ⟨e₂, lt_of_le_of_ne le_top (fun h2 ↦ hene (h1.trans h2.symm))⟩
    · exact ⟨e₁, lt_of_le_of_ne le_top h1⟩
  obtain ⟨k, hkeq⟩ := a8Iso_surjective e.1
  have hk5 : k ≠ 5 := fun h ↦
    ne_of_lt helt (Subtype.ext (hkeq.symm.trans ((congrArg a8Iso h).trans a8Iso_top)))
  let φ := S.hom (le_of_lt helt)
  have hph := S.isPHom (le_of_lt helt)
  have hmem_top_89 : ∀ x : A8, x = 8 ∨ x = 9 → x ∈ S.frame.compSub sec5_hasArityGE2 ⊤ :=
    fun x hx ↦ by
      rw [S.frame.mem_compSub_iff]
      refine ⟨trivial, fun j hj hxj ↦ ?_⟩
      obtain ⟨m, hm⟩ := a8Iso_surjective j.1
      have hm5 : m ≠ 5 := fun h ↦
        ne_of_lt hj (Subtype.ext (hm.symm.trans ((congrArg a8Iso h).trans a8Iso_top)))
      exact (by decide : ∀ m : Fin 6, ∀ x : A8, (x = 8 ∨ x = 9) → m ≠ 5 → ¬a8Mem m x)
        m x hx hm5 ((mem_a8Iso_iff m x).mp (hm ▸ hxj))
  have hnot_top_of_mem_e : ∀ x : A8, a8Mem k x → x ∉ S.frame.compSub sec5_hasArityGE2 ⊤ :=
    fun x hxk hxtop ↦ ((S.frame.mem_compSub_iff sec5_hasArityGE2 ⊤ x).mp hxtop).2 e helt
      (hkeq ▸ (mem_a8Iso_iff k x).mpr hxk)
  have hpair_top : ∀ x y : A8, (∀ m : Fin 6, a8Mem m x ↔ a8Mem m y) →
      x ∈ S.frame.compSub sec5_hasArityGE2 ⊤ → y ∈ S.frame.compSub sec5_hasArityGE2 ⊤ :=
    fun x y hxy hx ↦ by
      rw [S.frame.mem_compSub_iff] at hx ⊢
      refine ⟨trivial, fun j hj hyj ↦ hx.2 j hj ?_⟩
      obtain ⟨m, hm⟩ := a8Iso_surjective j.1
      exact hm ▸ (mem_a8Iso_iff m x).mpr ((hxy m).mpr ((mem_a8Iso_iff m y).mp (hm ▸ hyj)))
  have hmem_e_of : ∀ x : A8, a8Mem k x → (∀ m : Fin 6, fig1Le m k → m ≠ k → ¬a8Mem m x) →
      x ∈ S.frame.compSub sec5_hasArityGE2 e := fun x hxk hmin ↦ by
    rw [S.frame.mem_compSub_iff]
    refine ⟨hkeq ▸ (mem_a8Iso_iff k x).mpr hxk, fun j hj hxj ↦ ?_⟩
    obtain ⟨m, hm⟩ := a8Iso_surjective j.1
    have hmk : fig1Le m k := (a8Iso_le_iff m k).mp (hm ▸ hkeq ▸ le_of_lt hj)
    have hmne : m ≠ k := fun h ↦ ne_of_lt hj (Subtype.ext (hm.symm.trans (h ▸ hkeq)))
    exact hmin m hmk hmne ((mem_a8Iso_iff m x).mp (hm ▸ hxj))
  have hdisj : ∀ x : A8, x ∈ S.frame.compSub sec5_hasArityGE2 ⊤ →
      x ∉ S.frame.compSub sec5_hasArityGE2 e := fun x hx hxe ↦
    Set.disjoint_left.mp (S.frame.compSub_pairwise_disjoint sec5_hasArityGE2 (ne_of_lt helt))
      hxe hx
  fin_cases k
  · -- k = 0: A₈¹ = {0}
    have h0e : (0 : A8) ∈ S.frame.compSub sec5_hasArityGE2 e :=
      hmem_e_of 0 (by decide) (by decide)
    let z : A8 := (φ ⟨0, h0e⟩ : A8)
    have hz_idem : z = a8Op z z :=
      sec5_hom_map_op a8Op a8_funMap_apply φ (x := ⟨0, h0e⟩) (y := ⟨0, h0e⟩) (z := ⟨0, h0e⟩) rfl
    have hz_top : z ∈ S.frame.compSub sec5_hasArityGE2 ⊤ := (φ ⟨0, h0e⟩).2
    have hz_ne0 : z ≠ 0 := fun h ↦ hnot_top_of_mem_e 0 (by decide) (h ▸ hz_top)
    have hcases : z = 1 ∨ z = 4 ∨ z = 6 :=
      (by decide : ∀ z : A8, z = a8Op z z → z ≠ 0 → z = 1 ∨ z = 4 ∨ z = 6) z hz_idem hz_ne0
    have h0z_top : a8Op 0 z ∈ S.frame.compSub sec5_hasArityGE2 ⊤ := by
      rcases hcases with hz | hz | hz
      · rw [hz] at hz_top ⊢
        rw [S.frame.mem_compSub_iff] at hz_top ⊢
        refine ⟨trivial, fun j hj h2j ↦ hz_top.2 j hj ?_⟩
        obtain ⟨m, hm⟩ := a8Iso_surjective j.1
        exact hm ▸ (mem_a8Iso_iff m 1).mpr
          ((by decide : ∀ m : Fin 6, a8Mem m 2 → a8Mem m 1) m ((mem_a8Iso_iff m 2).mp (hm ▸ h2j)))
      · rw [hz] at hz_top ⊢; exact hpair_top 4 5 (by decide) hz_top
      · rw [hz] at hz_top ⊢; exact hpair_top 6 7 (by decide) hz_top
    have heq := hph.2.2 helt (n := 2) PUnit.unit ![0, z] ⟨⊤, le_rfl, h0z_top⟩
    simp only [a8_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      piecewiseFun_of_mem _ h0e, piecewiseFun_of_not_mem _ (hdisj z hz_top)] at heq
    change a8Op 0 z = a8Op z z at heq
    rcases hcases with hz | hz | hz <;> (rw [hz] at heq; exact absurd heq (by decide))
  · -- k = 1: A₈² = {1}
    have h1e : (1 : A8) ∈ S.frame.compSub sec5_hasArityGE2 e :=
      hmem_e_of 1 (by decide) (by decide)
    let z : A8 := (φ ⟨1, h1e⟩ : A8)
    have hz_idem : z = a8Op z z :=
      sec5_hom_map_op a8Op a8_funMap_apply φ (x := ⟨1, h1e⟩) (y := ⟨1, h1e⟩) (z := ⟨1, h1e⟩) rfl
    have hz_top : z ∈ S.frame.compSub sec5_hasArityGE2 ⊤ := (φ ⟨1, h1e⟩).2
    have hz_ne1 : z ≠ 1 := fun h ↦ hnot_top_of_mem_e 1 (by decide) (h ▸ hz_top)
    have hcases : z = 0 ∨ z = 4 ∨ z = 6 :=
      (by decide : ∀ z : A8, z = a8Op z z → z ≠ 1 → z = 0 ∨ z = 4 ∨ z = 6) z hz_idem hz_ne1
    have h1z_top : a8Op 1 z ∈ S.frame.compSub sec5_hasArityGE2 ⊤ := by
      rcases hcases with hz | hz | hz
      · rw [hz] at hz_top ⊢
        rw [S.frame.mem_compSub_iff] at hz_top ⊢
        refine ⟨trivial, fun j hj h2j ↦ hz_top.2 j hj ?_⟩
        obtain ⟨m, hm⟩ := a8Iso_surjective j.1
        exact hm ▸ (mem_a8Iso_iff m 0).mpr
          ((by decide : ∀ m : Fin 6, a8Mem m 2 → a8Mem m 0) m ((mem_a8Iso_iff m 2).mp (hm ▸ h2j)))
      · rw [hz] at hz_top ⊢; exact hpair_top 4 5 (by decide) hz_top
      · rw [hz] at hz_top ⊢; exact hpair_top 6 7 (by decide) hz_top
    have heq := hph.2.2 helt (n := 2) PUnit.unit ![1, z] ⟨⊤, le_rfl, h1z_top⟩
    simp only [a8_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      piecewiseFun_of_mem _ h1e, piecewiseFun_of_not_mem _ (hdisj z hz_top)] at heq
    change a8Op 1 z = a8Op z z at heq
    rcases hcases with hz | hz | hz <;> (rw [hz] at heq; exact absurd heq (by decide))
  · -- k = 2: A₈³ = {0,1,2,3}
    have h2e : (2 : A8) ∈ S.frame.compSub sec5_hasArityGE2 e :=
      hmem_e_of 2 (by decide) (by decide)
    have h3e : (3 : A8) ∈ S.frame.compSub sec5_hasArityGE2 e :=
      hmem_e_of 3 (by decide) (by decide)
    have h8top := hmem_top_89 8 (Or.inl rfl)
    have h9top := hmem_top_89 9 (Or.inr rfl)
    let z2 : A8 := (φ ⟨2, h2e⟩ : A8)
    let z3 : A8 := (φ ⟨3, h3e⟩ : A8)
    have hz2_ge4 : ¬a8Mem 2 z2 := fun h ↦ hnot_top_of_mem_e z2 h (φ ⟨2, h2e⟩).2
    have hz3_ge4 : ¬a8Mem 2 z3 := fun h ↦ hnot_top_of_mem_e z3 h (φ ⟨3, h3e⟩).2
    have h28 : a8Op 2 8 = a8Op z2 8 := by
      have h := hph.2.2 helt (n := 2) PUnit.unit ![2, 8] ⟨⊤, le_rfl, h9top⟩
      simpa only [a8_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        piecewiseFun_of_mem _ h2e, piecewiseFun_of_not_mem _ (hdisj 8 h8top)] using h
    have h38 : a8Op 3 8 = a8Op z3 8 := by
      have h := hph.2.2 helt (n := 2) PUnit.unit ![3, 8] ⟨⊤, le_rfl, h9top⟩
      simpa only [a8_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        piecewiseFun_of_mem _ h3e, piecewiseFun_of_not_mem _ (hdisj 8 h8top)] using h
    have hz2_eq : z2 = 8 :=
      (by decide : ∀ z : A8, ¬a8Mem 2 z → a8Op 2 8 = a8Op z 8 → z = 8) z2 hz2_ge4 h28
    have hz3_eq : z3 = 8 :=
      (by decide : ∀ z : A8, ¬a8Mem 2 z → a8Op 3 8 = a8Op z 8 → z = 8) z3 hz3_ge4 h38
    have hEq : z3 = a8Op z2 z2 :=
      sec5_hom_map_op a8Op a8_funMap_apply φ (x := ⟨2, h2e⟩) (y := ⟨2, h2e⟩) (z := ⟨3, h3e⟩) rfl
    rw [hz2_eq, hz3_eq] at hEq
    exact absurd hEq (by decide)
  · -- k = 3: A₈⁴ = {0..5}
    have h4e : (4 : A8) ∈ S.frame.compSub sec5_hasArityGE2 e :=
      hmem_e_of 4 (by decide) (by decide)
    let z : A8 := (φ ⟨4, h4e⟩ : A8)
    have hz_idem : z = a8Op z z :=
      sec5_hom_map_op a8Op a8_funMap_apply φ (x := ⟨4, h4e⟩) (y := ⟨4, h4e⟩) (z := ⟨4, h4e⟩) rfl
    have hz_top : z ∈ S.frame.compSub sec5_hasArityGE2 ⊤ := (φ ⟨4, h4e⟩).2
    have hz_n3 : ¬a8Mem 3 z := fun h ↦ hnot_top_of_mem_e z h hz_top
    have hz6 : z = 6 :=
      (by decide : ∀ z : A8, z = a8Op z z → ¬a8Mem 3 z → z = 6) z hz_idem hz_n3
    have h6ni : (6 : A8) ∉ S.frame.compSub sec5_hasArityGE2 e := hdisj 6 (hz6 ▸ hz_top)
    have heq := hph.2.2 helt (n := 2) PUnit.unit ![4, 6] ⟨⊤, le_rfl, hmem_top_89 8 (Or.inl rfl)⟩
    simp only [a8_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      piecewiseFun_of_mem _ h4e, piecewiseFun_of_not_mem _ h6ni] at heq
    change a8Op 4 6 = a8Op z 6 at heq
    rw [hz6] at heq
    exact absurd heq (by decide)
  · -- k = 4: A₈⁵ = {0..3, 6, 7}
    have h6e : (6 : A8) ∈ S.frame.compSub sec5_hasArityGE2 e :=
      hmem_e_of 6 (by decide) (by decide)
    let z : A8 := (φ ⟨6, h6e⟩ : A8)
    have hz_idem : z = a8Op z z :=
      sec5_hom_map_op a8Op a8_funMap_apply φ (x := ⟨6, h6e⟩) (y := ⟨6, h6e⟩) (z := ⟨6, h6e⟩) rfl
    have hz_top : z ∈ S.frame.compSub sec5_hasArityGE2 ⊤ := (φ ⟨6, h6e⟩).2
    have hz_n4 : ¬a8Mem 4 z := fun h ↦ hnot_top_of_mem_e z h hz_top
    have hz4 : z = 4 :=
      (by decide : ∀ z : A8, z = a8Op z z → ¬a8Mem 4 z → z = 4) z hz_idem hz_n4
    have h4ni : (4 : A8) ∉ S.frame.compSub sec5_hasArityGE2 e := hdisj 4 (hz4 ▸ hz_top)
    have heq := hph.2.2 helt (n := 2) PUnit.unit ![6, 4] ⟨⊤, le_rfl, hmem_top_89 8 (Or.inl rfl)⟩
    simp only [a8_funMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      piecewiseFun_of_mem _ h6e, piecewiseFun_of_not_mem _ h4ni] at heq
    change a8Op 6 4 = a8Op z 4 at heq
    rw [hz4] at heq
    exact absurd heq (by decide)
  · exact absurd rfl hk5

/-- The algebra `A₈` is not a non-trivial Płonka sum. -/
theorem a8_not_isNontrivialPlonkaSum : ¬IsNontrivialPlonkaSum sec5Lang A8 := by
  rw [isNontrivialPlonkaSum_iff_nonempty_isolatedSystem sec5_hasArityGE2]
  exact not_nonempty_iff.mpr a8_isEmpty_isolatedSystem

end AlgebraA8Step2

end Papers.arxiv_2402_14681
