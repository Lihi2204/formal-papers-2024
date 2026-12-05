module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Cruz, "Towards a zk-SNARK compiler
   for Wolfram language", arXiv:2401.02935, https://arxiv.org/abs/2401.02935. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Coloring Program Definition and Polynomial Encoding

This module formalizes Section 3.1 (`main.tex:171-193`, Equations `(eqF1)` and `(eqF2)`) of
Armando Cruz, *Towards a zk-SNARK compiler for Wolfram language* (`arXiv:2401.02935`).

## Main definitions

* `Papers.arxiv_2401_02935.wheelGraph5`: the 5-vertex, 8-edge wheel graph `G = (U, E)` from
  `main.tex:172-178` (vertices `u₁..u₅` indexed by `Fin 5`).
* `Papers.arxiv_2401_02935.polyF1`: the edge-difference product `f₁` (`eqF1`, `main.tex:182-186`).
* `Papers.arxiv_2401_02935.polyF2`: the summed cubic polynomial `f₂` (`eqF2`, `main.tex:187-191`).
* `Papers.arxiv_2401_02935.polyF2Vertex` and `Papers.arxiv_2401_02935.polyF2Sq`: per-vertex
  cubic constraint `(1 - x)(2 - x)(3 - x)` and sum-of-squares repair.

## Main results

* `Papers.arxiv_2401_02935.wheelGraph5_chromaticNumber`: `wheelGraph5` has chromatic number `3`.
* `Papers.arxiv_2401_02935.polyF1_ne_zero_iff_proper`: over any integral domain, `polyF1 c ≠ 0`
  holds iff no two adjacent vertices of `wheelGraph5` share a color (`main.tex:192`).
* `Papers.arxiv_2401_02935.polyF2_counterexample_five_colors`: formalization-note counterexample
  showing that over every integral domain with `2 ≠ 0` and `3 ≠ 0` (in particular every field of
  characteristic `≠ 2, 3`), `c = ![0, 4, 1, 2, 3]` satisfies `polyF1 c ≠ 0 ∧ polyF2 c = 0` while
  assigning 5 pairwise distinct colors.
* `Papers.arxiv_2401_02935.threeColoring_iff_polyF1_and_perVertex` and
  `Papers.arxiv_2401_02935.threeColoring_iff_polyF1_and_polyF2Sq`: sharp repairs characterizing
  proper 3-colorings `wheelGraph5.Coloring (Fin 3)` exactly.
-/

public section

namespace Papers.arxiv_2401_02935

/-- The 5-vertex, 8-edge wheel graph `G = (U, E)` from `main.tex:172-178`, with hub `0` (`u₁`)
adjacent to the 4-cycle `1 - 2 - 3 - 4 - 1` (`u₂ - u₃ - u₄ - u₅ - u₂`). -/
def wheelGraph5 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun u v h ↦ by
    rcases h with h | h | h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Explicit adjacency characterization of `wheelGraph5`. -/
theorem wheelGraph5_adj (u v : Fin 5) :
    wheelGraph5.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) :=
  Iff.rfl

/-- Decidability of adjacency in `wheelGraph5`. -/
local instance instDecidableRelWheelGraph5 : DecidableRel wheelGraph5.Adj := fun u v ↦
  decidable_of_iff _ (wheelGraph5_adj u v).symm

/-- Explicit proper 3-coloring of `wheelGraph5`: hub gets color `0`, cycle alternates `1, 2, 1, 2`
(corresponding to `{1, 2, 3, 2, 3}` in 1-based notation). -/
def wheelGraph5Coloring : wheelGraph5.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk ![0, 1, 2, 1, 2] fun {u v} h ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [wheelGraph5]

/-- `wheelGraph5` is 3-colorable. -/
theorem wheelGraph5_colorable_three : wheelGraph5.Colorable 3 :=
  ⟨wheelGraph5Coloring⟩

/-- `wheelGraph5` is not 2-colorable (vertices `0, 1, 2` form a triangle). -/
theorem wheelGraph5_not_colorable_two : ¬ wheelGraph5.Colorable 2 := by
  rintro ⟨C⟩
  have h01 : C 0 ≠ C 1 := C.valid ((wheelGraph5_adj 0 1).mpr (by decide))
  have h02 : C 0 ≠ C 2 := C.valid ((wheelGraph5_adj 0 2).mpr (by decide))
  have h12 : C 1 ≠ C 2 := C.valid ((wheelGraph5_adj 1 2).mpr (by decide))
  generalize hc0 : C 0 = c0 at h01 h02
  generalize hc1 : C 1 = c1 at h01 h12
  generalize hc2 : C 2 = c2 at h02 h12
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all

/-- `wheelGraph5` has chromatic number exactly `3`. -/
theorem wheelGraph5_chromaticNumber : wheelGraph5.chromaticNumber = 3 := by
  apply le_antisymm
  · exact wheelGraph5_colorable_three.chromaticNumber_le
  · by_contra hlt
    have hle : wheelGraph5.chromaticNumber ≤ 2 := by
      rcases lt_or_ge wheelGraph5.chromaticNumber 3 with h | h
      · exact Order.le_of_lt_add_one h
      · exact absurd h hlt
    have hne : wheelGraph5.chromaticNumber ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      simp at hle
    have hcol : wheelGraph5.Colorable 2 :=
      (SimpleGraph.colorable_of_chromaticNumber_ne_top hne).mono
        (ENat.toNat_le_of_le_natCast hle)
    exact wheelGraph5_not_colorable_two hcol

/-- The polynomial `f₁(c₁, …, c₅)` of `eqF1` (`main.tex:182-186`): the product of color
differences across all 8 edges of `wheelGraph5`. -/
@[expose] def polyF1 {F : Type*} [CommRing F] (c : Fin 5 → F) : F :=
  (c 0 - c 1) * (c 0 - c 2) * (c 0 - c 3) * (c 0 - c 4) *
    (c 1 - c 4) * (c 1 - c 2) * (c 2 - c 3) * (c 3 - c 4)

/-- Per-vertex cubic color-domain polynomial `(1 - x)(2 - x)(3 - x)`. -/
@[expose] def polyF2Vertex {F : Type*} [CommRing F] (x : F) : F :=
  (1 - x) * (2 - x) * (3 - x)

/-- The polynomial `f₂(c₁, …, c₅)` of `eqF2` (`main.tex:187-191`): the sum of
`(1 - cᵢ)(2 - cᵢ)(3 - cᵢ)` over all 5 vertices. -/
@[expose] def polyF2 {F : Type*} [CommRing F] (c : Fin 5 → F) : F :=
  ∑ i : Fin 5, polyF2Vertex (c i)

/-- Sum-of-squares repair of `f₂` for ordered rings: `∑ i, ((1 - cᵢ)(2 - cᵢ)(3 - cᵢ))²`. -/
def polyF2Sq {F : Type*} [CommRing F] (c : Fin 5 → F) : F :=
  ∑ i : Fin 5, (polyF2Vertex (c i)) ^ 2

/-- First condition of `main.tex:192`: over any integral domain, `polyF1 c ≠ 0` holds if and only
if no two adjacent vertices of `wheelGraph5` receive the same color. -/
theorem polyF1_ne_zero_iff_proper {F : Type*} [CommRing F] [IsDomain F] (c : Fin 5 → F) :
    polyF1 c ≠ 0 ↔ ∀ u v : Fin 5, wheelGraph5.Adj u v → c u ≠ c v := by
  simp only [polyF1, mul_ne_zero_iff, sub_ne_zero]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h14⟩, h12⟩, h23⟩, h34⟩ u v huv
    fin_cases u <;> fin_cases v <;> simp [wheelGraph5] at huv <;>
      first | exact h01 | exact h01.symm | exact h02 | exact h02.symm |
              exact h03 | exact h03.symm | exact h04 | exact h04.symm |
              exact h14 | exact h14.symm | exact h12 | exact h12.symm |
              exact h23 | exact h23.symm | exact h34 | exact h34.symm
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨h 0 1 ((wheelGraph5_adj 0 1).mpr (by decide)),
      h 0 2 ((wheelGraph5_adj 0 2).mpr (by decide))⟩,
      h 0 3 ((wheelGraph5_adj 0 3).mpr (by decide))⟩,
      h 0 4 ((wheelGraph5_adj 0 4).mpr (by decide))⟩,
      h 1 4 ((wheelGraph5_adj 1 4).mpr (by decide))⟩,
      h 1 2 ((wheelGraph5_adj 1 2).mpr (by decide))⟩,
      h 2 3 ((wheelGraph5_adj 2 3).mpr (by decide))⟩,
      h 3 4 ((wheelGraph5_adj 3 4).mpr (by decide))⟩

/-- Per-vertex cubic root characterization over an integral domain. -/
theorem polyF2Vertex_eq_zero_iff {F : Type*} [CommRing F] [IsDomain F] (x : F) :
    polyF2Vertex x = 0 ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
  simp only [polyF2Vertex, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (rfl | rfl | rfl) <;> simp

/-- Forward direction of `eqF2` (`main.tex:187-192`): every assignment taking values in `{1, 2, 3}`
satisfies `polyF2 c = 0`. -/
theorem polyF2_eq_zero_of_colors_in_three {F : Type*} [CommRing F] (c : Fin 5 → F)
    (hc : ∀ i : Fin 5, c i = 1 ∨ c i = 2 ∨ c i = 3) : polyF2 c = 0 := by
  rw [polyF2]
  apply Finset.sum_eq_zero
  intro i _
  rcases hc i with h | h | h <;> simp [polyF2Vertex, h]

/-- Counterexample assignment `![0, 4, 1, 2, 3]` demonstrating that `polyF1 c ≠ 0 ∧ polyF2 c = 0`
does not restrict to at most three colors (`main.tex:192`). -/
def fiveColorCounterexample (F : Type*) [CommRing F] : Fin 5 → F :=
  ![0, 4, 1, 2, 3]

/-- Formalization-note counterexample to the sufficiency claim for `eqF2` (`main.tex:192`): over
every integral domain `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` (in particular every field of
characteristic `≠ 2, 3`), `fiveColorCounterexample F = ![0, 4, 1, 2, 3]` satisfies both
`polyF1 c ≠ 0` and `polyF2 c = 0`, yet assigns 5 pairwise distinct colors (not at most 3 colors). -/
theorem polyF2_counterexample_five_colors {F : Type*} [CommRing F] [IsDomain F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    polyF1 (fiveColorCounterexample F) ≠ 0 ∧
      polyF2 (fiveColorCounterexample F) = 0 ∧
      Function.Injective (fiveColorCounterexample F) ∧
      fiveColorCounterexample F 0 ∉ ({1, 2, 3} : Set F) := by
  let c : Fin 5 → F := fiveColorCounterexample F
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have h4 : (4 : F) ≠ 0 := by
    have h4eq : (4 : F) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hf1 : polyF1 c ≠ 0 := by
    have hval : polyF1 c = (2 : F) ^ 3 * (3 : F) ^ 2 := by
      simp only [polyF1, c, fiveColorCounterexample, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hval]
    exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 h3)
  have hf2 : polyF2 c = 0 := by
    simp only [polyF2, polyF2Vertex, Fin.sum_univ_five, c, fiveColorCounterexample,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hinj : Function.Injective c := by
    intro i j hij
    have h12 : (1 : F) ≠ 2 := fun h ↦ h1 (by linear_combination -h)
    have h13 : (1 : F) ≠ 3 := fun h ↦ h2 (by linear_combination -h)
    have h14 : (1 : F) ≠ 4 := fun h ↦ h3 (by linear_combination -h)
    have h23 : (2 : F) ≠ 3 := fun h ↦ h1 (by linear_combination -h)
    have h24 : (2 : F) ≠ 4 := fun h ↦ h2 (by linear_combination -h)
    have h34 : (3 : F) ≠ 4 := fun h ↦ h1 (by linear_combination -h)
    fin_cases i <;> fin_cases j <;>
      dsimp only [c, fiveColorCounterexample, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hij <;>
      first | rfl | exact absurd hij h1.symm | exact absurd hij h1 |
              exact absurd hij h2.symm | exact absurd hij h2 |
              exact absurd hij h3.symm | exact absurd hij h3 |
              exact absurd hij h4.symm | exact absurd hij h4 |
              exact absurd hij h12 | exact absurd hij h12.symm |
              exact absurd hij h13 | exact absurd hij h13.symm |
              exact absurd hij h14 | exact absurd hij h14.symm |
              exact absurd hij h23 | exact absurd hij h23.symm |
              exact absurd hij h24 | exact absurd hij h24.symm |
              exact absurd hij h34 | exact absurd hij h34.symm
  have hnot : c 0 ∉ ({1, 2, 3} : Set F) := by
    simp only [c, fiveColorCounterexample, Matrix.cons_val_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  exact ⟨hf1, hf2, hinj, hnot⟩

/-- Concrete unconditional finite-field witness of `polyF2_counterexample_five_colors` over
`ZMod 5`: all 5 elements of `ZMod 5` are used simultaneously while `polyF1 c ≠ 0` and
`polyF2 c = 0`. -/
theorem polyF2_counterexample_zmod5 :
    polyF1 (fiveColorCounterexample (ZMod 5)) ≠ 0 ∧
      polyF2 (fiveColorCounterexample (ZMod 5)) = 0 ∧
      (Finset.univ.image (fiveColorCounterexample (ZMod 5))).card = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := polyF2_counterexample_five_colors (F := ZMod 5) (by decide) (by decide)
  refine ⟨h.1, h.2.1, ?_⟩
  rw [Finset.card_image_of_injective _ h.2.2.1]
  simp

/-- Sharp field-general repair of Section 3.1 (`main.tex:182-192`): over any integral domain with
`2 ≠ 0`, replacing `f₂(c) = 0` by the 5 per-vertex constraints `(1 - cᵢ)(2 - cᵢ)(3 - cᵢ) = 0`
characterizes proper 3-colorings `wheelGraph5.Coloring (Fin 3)` exactly. -/
theorem threeColoring_iff_polyF1_and_perVertex {F : Type*} [CommRing F] [IsDomain F]
    (h2 : (2 : F) ≠ 0) (c : Fin 5 → F) :
    (polyF1 c ≠ 0 ∧ ∀ i : Fin 5, polyF2Vertex (c i) = 0) ↔
      ∃ χ : wheelGraph5.Coloring (Fin 3), ∀ i : Fin 5, c i = ((χ i).1 + 1 : ℕ) := by
  classical
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have h12 : (1 : F) ≠ 2 := fun h ↦ h1 (by linear_combination -h)
  have h13 : (1 : F) ≠ 3 := fun h ↦ h2 (by linear_combination -h)
  have h23 : (2 : F) ≠ 3 := fun h ↦ h1 (by linear_combination -h)
  constructor
  · rintro ⟨hf1, hdom⟩
    have hprop := (polyF1_ne_zero_iff_proper c).mp hf1
    let toCol : Fin 5 → Fin 3 := fun i ↦
      if c i = 1 then 0 else if c i = 2 then 1 else 2
    have hval : ∀ i : Fin 5, c i = ((toCol i).1 + 1 : ℕ) := by
      intro i
      rcases (polyF2Vertex_eq_zero_iff (c i)).mp (hdom i) with h | h | h
      · simp [toCol, h]
      · simp [toCol, h, h12.symm]
      · simp [toCol, h, h13.symm, h23.symm]
    refine ⟨SimpleGraph.Coloring.mk toCol ?_, hval⟩
    intro u v huv hEq
    exact hprop u v huv (by rw [hval u, hval v, hEq])
  · rintro ⟨χ, hχ⟩
    refine ⟨(polyF1_ne_zero_iff_proper c).mpr fun u v huv hEq ↦ ?_, fun i ↦ ?_⟩
    · rw [hχ u, hχ v] at hEq
      have hne : χ u ≠ χ v := χ.valid huv
      generalize hu : χ u = cu at hEq hne
      generalize hv : χ v = cv at hEq hne
      fin_cases cu <;> fin_cases cv <;>
        simp_all [h12.symm, h13.symm, h23.symm]
    · rw [polyF2Vertex_eq_zero_iff, hχ i]
      generalize hi : χ i = ci
      fin_cases ci <;> norm_num

/-- Sharp single-polynomial repair over any strict ordered ring (`ℤ`, `ℚ`, `ℝ`): `polyF1 c ≠ 0`
together with the sum-of-squares constraint `polyF2Sq c = 0` characterizes proper 3-colorings of
`wheelGraph5` exactly. -/
theorem threeColoring_iff_polyF1_and_polyF2Sq {F : Type*} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] (c : Fin 5 → F) :
    (polyF1 c ≠ 0 ∧ polyF2Sq c = 0) ↔
      ∃ χ : wheelGraph5.Coloring (Fin 3), ∀ i : Fin 5, c i = ((χ i).1 + 1 : ℕ) := by
  have h2 : (2 : F) ≠ 0 := by positivity
  rw [← threeColoring_iff_polyF1_and_perVertex h2 c]
  constructor
  · rintro ⟨hf1, hsq⟩
    refine ⟨hf1, fun i ↦ ?_⟩
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ (polyF2Vertex (c j)) ^ 2 :=
      fun j _ ↦ sq_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro ⟨hf1, hdom⟩
    refine ⟨hf1, ?_⟩
    rw [polyF2Sq]
    apply Finset.sum_eq_zero
    intro i _
    simp [hdom i]

end Papers.arxiv_2401_02935
