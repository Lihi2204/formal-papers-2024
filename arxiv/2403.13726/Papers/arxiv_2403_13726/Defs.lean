module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Montejano, "Rainbow considerations
   around the Hales-Jewett theorem", arXiv:2403.13726, https://arxiv.org/abs/2403.13726.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PositionalGame.GeometricLine
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Core Definitions, Hales–Jewett Theorem, and Base Cases (`arXiv:2403.13726`)

Foundational definitions and preliminary results for Amanda Montejano's
*Rainbow considerations around the Hales-Jewett theorem* (`arXiv:2403.13726v1`).

## Main declarations

- `Papers.arxiv_2403_13726.IsCombinatorialLine`,
  `Papers.arxiv_2403_13726.combinatorialLines`: combinatorial lines in the cube `Fin n → Fin t`
  via `Combinatorics.Line`, together with coordinate-wise arithmetic-progression characterizations
  for both geometric and combinatorial lines.
- `Papers.arxiv_2403_13726.colorClass`, `Papers.arxiv_2403_13726.IsBalancedColoring`,
  `Papers.arxiv_2403_13726.IsMonochromatic`, `Papers.arxiv_2403_13726.IsRainbow`,
  `Papers.arxiv_2403_13726.IsRainbowFree`:
  color classes, balanced colorings, monochromatic subsets, rainbow subsets, and rainbow-free
  colorings.
- `Papers.arxiv_2403_13726.halesJewettNumber`,
  `Papers.arxiv_2403_13726.geometricHalesJewettNumber`,
  `Papers.arxiv_2403_13726.halesJewett_theorem`,
  `Papers.arxiv_2403_13726.geometricHalesJewett_theorem`,
  `Papers.arxiv_2403_13726.isLeast_halesJewettNumber`,
  `Papers.arxiv_2403_13726.isLeast_geometricHalesJewettNumber`:
  Hales–Jewett theorem and least-threshold characterizations for combinatorial and geometric
  lines derived from `Combinatorics.Line.exists_mono_in_high_dimension`.
- `Papers.arxiv_2403_13726.exists_rainbow_combinatorialLine_dim_one`,
  `Papers.arxiv_2403_13726.exists_rainbow_geometricLine_dim_one`,
  `Papers.arxiv_2403_13726.exists_rainbow_geometricLine_base_two`,
  `Papers.arxiv_2403_13726.exists_rainbow_combinatorialLine_base_two`:
  base cases `n = 1` and `t = 2` for Question 1.2.

## Source correspondence

- `main.tex` Section 1:
  cube `C_t^n`, geometric and combinatorial lines (`main.tex:86-89`), colorings, balanced
  colorings, rainbow-free colorings (`main.tex:91, 107, 144`), Hales–Jewett theorem
  (`main.tex:95-98`), and base cases `n = 1` and `t = 2` (`main.tex:119`).

## Formalization Notes

- `main.tex:89` equation `(3)` writes `x_{i j} = n - i` instead of `x_{i j} = t - 1 - i`
  (`Fin.rev i`). The intended condition is used here via `Combinatorics.IsGeometricLine`.
- `main.tex:97` writes `n ≥ HJ(k, t)` instead of `n ≥ HJ(t, k)`; `halesJewett_theorem` proves the
  correct threshold `HJ(t, k) ≤ n`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_13726

/-! ### 1. Cubes, Geometric Lines, and Combinatorial Lines -/

section Lines

/-- A subset `g ⊆ Fin n → Fin t` is a *combinatorial line* if it is the image of a Mathlib
combinatorial line `l : Combinatorics.Line (Fin t) (Fin n)`. -/
def IsCombinatorialLine {t n : ℕ} (g : Finset (Fin n → Fin t)) : Prop :=
  ∃ l : Combinatorics.Line (Fin t) (Fin n), Finset.univ.image l = g

/-- Definitional unfolding of `IsCombinatorialLine`. -/
lemma isCombinatorialLine_def {t n : ℕ} (g : Finset (Fin n → Fin t)) :
    IsCombinatorialLine g ↔
      ∃ l : Combinatorics.Line (Fin t) (Fin n), Finset.univ.image l = g :=
  Iff.rfl

/-- Logical characterization of `IsCombinatorialLine`. -/
@[simp, grind =]
theorem isCombinatorialLine_iff {t n : ℕ} {g : Finset (Fin n → Fin t)} :
    IsCombinatorialLine g ↔
      ∃ l : Combinatorics.Line (Fin t) (Fin n), Finset.univ.image l = g :=
  Iff.rfl

/-- Every combinatorial line is a geometric line. -/
theorem IsCombinatorialLine.isGeometricLine {t n : ℕ} {g : Finset (Fin n → Fin t)}
    (hg : IsCombinatorialLine g) : Combinatorics.IsGeometricLine g := by
  obtain ⟨l, rfl⟩ := hg
  exact l.isGeometricLine_image

/-- Every combinatorial line belongs to `Combinatorics.geometricLines t n`. -/
theorem IsCombinatorialLine.mem_geometricLines {t n : ℕ} {g : Finset (Fin n → Fin t)}
    (hg : IsCombinatorialLine g) : g ∈ Combinatorics.geometricLines t n :=
  Combinatorics.mem_geometricLines.mpr hg.isGeometricLine

/-- Every combinatorial line in `C_t^n` has cardinality `t`. -/
theorem IsCombinatorialLine.card_eq {t n : ℕ} {g : Finset (Fin n → Fin t)}
    (hg : IsCombinatorialLine g) : g.card = t :=
  hg.isGeometricLine.card_eq

/-- The finite collection of all combinatorial lines in `Fin n → Fin t`. -/
noncomputable def combinatorialLines (t n : ℕ) : Finset (Finset (Fin n → Fin t)) :=
  @Finset.filter (Finset (Fin n → Fin t)) IsCombinatorialLine (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `combinatorialLines`. -/
lemma combinatorialLines_def (t n : ℕ) :
    combinatorialLines t n =
      @Finset.filter (Finset (Fin n → Fin t)) IsCombinatorialLine (Classical.decPred _)
        Finset.univ := by
  rw [combinatorialLines]

/-- Membership characterization for `combinatorialLines`. -/
@[simp, grind =]
theorem mem_combinatorialLines {t n : ℕ} {g : Finset (Fin n → Fin t)} :
    g ∈ combinatorialLines t n ↔ IsCombinatorialLine g := by
  rw [combinatorialLines_def, @Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ g)

/-- The combinatorial lines in `C_t^n` form a subset of the geometric lines. -/
theorem combinatorialLines_subset_geometricLines (t n : ℕ) :
    combinatorialLines t n ⊆ Combinatorics.geometricLines t n := by
  intro g hg
  exact (mem_combinatorialLines.mp hg).mem_geometricLines

/-- For `1 ≤ t`, `Combinatorics.IsGeometricLine g` matches the paper's sequence definition with
each coordinate satisfying condition (1) constant, (2) `x i j = i`, or (3) `x i j = t - 1 - i`. -/
theorem isGeometricLine_iff_exists_seq {t n : ℕ} (ht : 1 ≤ t)
    {g : Finset (Fin n → Fin t)} :
    Combinatorics.IsGeometricLine g ↔
      ∃ v : Fin t → (Fin n → Fin t), Function.Injective v ∧ Finset.univ.image v = g ∧
        ∀ j : Fin n,
          (∀ i₁ i₂ : Fin t, v i₁ j = v i₂ j) ∨
          (∀ i : Fin t, (v i j : ℕ) = (i : ℕ)) ∨
          (∀ i : Fin t, (v i j : ℕ) = t - 1 - (i : ℕ)) := by
  rw [Combinatorics.isGeometricLine_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun j ↦ ?_
  rw [Combinatorics.column_arithProg_iff_cases ht]
  constructor
  · rintro (hid | hrev | ⟨c, hc⟩)
    · exact Or.inr (Or.inl fun i ↦ by rw [hid i])
    · exact Or.inr (Or.inr fun i ↦ by rw [hrev i, Fin.val_rev]; omega)
    · exact Or.inl fun i₁ i₂ ↦ by rw [hc i₁, hc i₂]
  · rintro (hconst | hid | hrev)
    · exact Or.inr (Or.inr ⟨v ⟨0, ht⟩ j, fun i ↦ hconst i ⟨0, ht⟩⟩)
    · exact Or.inl fun i ↦ Fin.ext (hid i)
    · exact Or.inr (Or.inl fun i ↦ Fin.ext (by rw [Fin.val_rev, hrev i]; omega))

/-- For `2 ≤ t`, a subset `g ⊆ Fin n → Fin t` is a combinatorial line if and only if it is
enumerated by `t` distinct points whose coordinates each satisfy condition (1) or condition (2). -/
theorem isCombinatorialLine_iff_exists_seq {t n : ℕ} (ht : 2 ≤ t)
    {g : Finset (Fin n → Fin t)} :
    IsCombinatorialLine g ↔
      ∃ v : Fin t → (Fin n → Fin t), Function.Injective v ∧ Finset.univ.image v = g ∧
        ∀ j : Fin n,
          (∀ i₁ i₂ : Fin t, v i₁ j = v i₂ j) ∨
          (∀ i : Fin t, (v i j : ℕ) = (i : ℕ)) := by
  classical
  have ht1 : 1 ≤ t := by omega
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨l, ?_, rfl, fun j ↦ ?_⟩
    · obtain ⟨j₀, hj₀⟩ := l.proper
      intro i₁ i₂ hEq
      have h := congr_fun hEq j₀
      rwa [l.apply_none i₁ j₀ hj₀, l.apply_none i₂ j₀ hj₀] at h
    · cases h : l.idxFun j with
      | none => exact Or.inr fun i ↦ by rw [l.apply_none i j h]
      | some c => exact Or.inl fun i₁ i₂ ↦ by rw [l.apply_some h, l.apply_some h]
  · rintro ⟨v, hv, rfl, hcoord⟩
    have hactive : ∃ j : Fin n, ¬ (∀ i₁ i₂ : Fin t, v i₁ j = v i₂ j) := by
      by_contra hno
      push Not at hno
      have hv01 : v ⟨0, by omega⟩ = v ⟨1, by omega⟩ :=
        funext fun j ↦ hno j ⟨0, by omega⟩ ⟨1, by omega⟩
      have h01 := hv hv01
      simp only [Fin.mk.injEq, zero_ne_one] at h01
    let idxFun : Fin n → Option (Fin t) := fun j ↦
      if h : (∀ i₁ i₂ : Fin t, v i₁ j = v i₂ j) then some (v ⟨0, ht1⟩ j) else none
    have hproper : ∃ j : Fin n, idxFun j = none := by
      obtain ⟨j, hj⟩ := hactive
      exact ⟨j, dite_eq_right_iff.mpr fun h ↦ absurd h hj⟩
    refine ⟨⟨idxFun, hproper⟩, ?_⟩
    congr 1
    funext i j
    simp only [Combinatorics.Line.coe_apply, idxFun]
    split_ifs with hconst
    · simp only [Option.getD_some]
      exact (hconst i ⟨0, ht1⟩).symm
    · simp only [Option.getD_none]
      rcases hcoord j with h1 | h2
      · exact absurd h1 hconst
      · exact Fin.ext (h2 i).symm

end Lines

/-! ### 2. Colorings, Balanced Colorings, and Rainbow-Free Colorings -/

section Colorings

/-- The color class `f⁻¹(c)` inside a finite vertex type `V`. -/
noncomputable def colorClass {V C : Type*} [Fintype V] (f : V → C) (c : C) : Finset V :=
  @Finset.filter V (fun x ↦ f x = c) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `colorClass`. -/
lemma colorClass_def {V C : Type*} [Fintype V] (f : V → C) (c : C) :
    colorClass f c = @Finset.filter V (fun x ↦ f x = c) (Classical.decPred _) Finset.univ := by
  rw [colorClass]

/-- Membership characterization for `colorClass`. -/
@[simp, grind =]
theorem mem_colorClass {V C : Type*} [Fintype V] {f : V → C} {c : C} {x : V} :
    x ∈ colorClass f c ↔ f x = c := by
  rw [colorClass_def, @Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

/-- The color classes of `f : V → C` partition `V`, so their cardinalities sum to
`Fintype.card V`. -/
theorem sum_card_colorClass {V C : Type*} [Fintype V] [Fintype C] (f : V → C) :
    ∑ c : C, (colorClass f c).card = Fintype.card V := by
  classical
  have hpart :
      ∑ c : C, (colorClass f c).card =
        ∑ c : C, (Finset.univ.filter (fun x : V ↦ f x = c)).card := by
    refine Finset.sum_congr rfl fun c _ ↦ congrArg Finset.card ?_
    ext x
    simp
  rw [hpart, ← Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (f x),
    Finset.card_univ]

/-- A coloring `f : V → C` of a finite domain `V` is *balanced* if every two colors have the same
color-class cardinality. -/
def IsBalancedColoring {V C : Type*} [Fintype V] (f : V → C) : Prop :=
  ∀ c₁ c₂ : C, (colorClass f c₁).card = (colorClass f c₂).card

/-- Definitional unfolding of `IsBalancedColoring`. -/
lemma isBalancedColoring_def {V C : Type*} [Fintype V] (f : V → C) :
    IsBalancedColoring f ↔ ∀ c₁ c₂ : C, (colorClass f c₁).card = (colorClass f c₂).card :=
  Iff.rfl

/-- Logical characterization of `IsBalancedColoring`. -/
@[simp, grind =]
theorem isBalancedColoring_iff {V C : Type*} [Fintype V] {f : V → C} :
    IsBalancedColoring f ↔ ∀ c₁ c₂ : C, (colorClass f c₁).card = (colorClass f c₂).card :=
  Iff.rfl

/-- When the color palette `C` is nonempty, `f : V → C` is balanced iff all color classes share a
common cardinality `m`. -/
theorem isBalancedColoring_iff_exists_card_eq {V C : Type*} [Fintype V] [Nonempty C]
    {f : V → C} :
    IsBalancedColoring f ↔ ∃ m : ℕ, ∀ c : C, (colorClass f c).card = m := by
  constructor
  · intro hf
    obtain ⟨c₀⟩ := ‹Nonempty C›
    exact ⟨(colorClass f c₀).card, fun c ↦ hf c c₀⟩
  · rintro ⟨m, hm⟩ c₁ c₂
    rw [hm c₁, hm c₂]

/-- In a balanced coloring `f : V → C` with `Fintype.card V = Fintype.card C * m`, every color
class has cardinality `m`. -/
theorem IsBalancedColoring.card_colorClass_eq {V C : Type*} [Fintype V] [Fintype C]
    {f : V → C} (hf : IsBalancedColoring f) {m : ℕ}
    (hcard : Fintype.card V = Fintype.card C * m) (c : C) :
    (colorClass f c).card = m := by
  have hsum : ∑ c' : C, (colorClass f c').card = Fintype.card C * (colorClass f c).card := by
    calc ∑ c' : C, (colorClass f c').card
        = ∑ _c' : C, (colorClass f c).card := Finset.sum_congr rfl fun c' _ ↦ hf c' c
      _ = Fintype.card C * (colorClass f c).card := by simp
  rw [sum_card_colorClass, hcard] at hsum
  have hcpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c⟩
  exact Nat.eq_of_mul_eq_mul_left hcpos hsum.symm

/-- A balanced coloring `f : V → C` has constant color-class size `m` whenever
`Fintype.card V = Fintype.card C * m`. -/
theorem isBalancedColoring_iff_card_eq_of_eq {V C : Type*} [Fintype V] [Fintype C]
    {f : V → C} {m : ℕ} (hcard : Fintype.card V = Fintype.card C * m) :
    IsBalancedColoring f ↔ ∀ c : C, (colorClass f c).card = m :=
  ⟨fun hf c ↦ hf.card_colorClass_eq hcard c, fun h c₁ c₂ ↦ by rw [h c₁, h c₂]⟩

/-- Every balanced coloring on a nonempty finite set is surjective onto its finite palette. -/
theorem IsBalancedColoring.surjective {V C : Type*} [Fintype V] [Nonempty V] [Finite C]
    {f : V → C} (hf : IsBalancedColoring f) : Function.Surjective f := by
  let _ : Fintype C := Fintype.ofFinite C
  intro c
  by_contra hnone
  push Not at hnone
  have hempty : colorClass f c = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hnone x (mem_colorClass.mp hx)
  have hzero : ∀ c' : C, (colorClass f c').card = 0 := fun c' ↦ by
    rw [hf c' c, hempty, Finset.card_empty]
  have hsum := sum_card_colorClass f
  have hsum0 : ∑ c' : C, (colorClass f c').card = 0 := by
    simp [hzero]
  rw [hsum0] at hsum
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- A subset `S : Finset V` is *monochromatic* under `f : V → C` if there is a color `c : C` to
which every element of `S` is mapped. -/
def IsMonochromatic {V C : Type*} (f : V → C) (S : Finset V) : Prop :=
  ∃ c : C, ∀ x ∈ S, f x = c

/-- Definitional unfolding of `IsMonochromatic`. -/
lemma isMonochromatic_def {V C : Type*} (f : V → C) (S : Finset V) :
    IsMonochromatic f S ↔ ∃ c : C, ∀ x ∈ S, f x = c :=
  Iff.rfl

/-- Logical characterization of `IsMonochromatic`. -/
@[simp, grind =]
theorem isMonochromatic_iff {V C : Type*} {f : V → C} {S : Finset V} :
    IsMonochromatic f S ↔ ∃ c : C, ∀ x ∈ S, f x = c :=
  Iff.rfl

/-- On a finite vertex type `V`, `S` is monochromatic under `f` iff `S` is contained in a single
color class `colorClass f c`. -/
theorem isMonochromatic_iff_subset_colorClass {V C : Type*} [Fintype V] {f : V → C}
    {S : Finset V} :
    IsMonochromatic f S ↔ ∃ c : C, S ⊆ colorClass f c := by
  rw [isMonochromatic_iff]
  refine exists_congr fun c ↦ ⟨fun h x hx ↦ mem_colorClass.mpr (h x hx),
    fun h x hx ↦ mem_colorClass.mp (h hx)⟩

/-- A combinatorial line `l : Combinatorics.Line α ι` with `[Fintype α]` is monochromatic in
Mathlib's `Line.IsMono` sense iff its point set `Finset.univ.image l` satisfies
`IsMonochromatic`. -/
theorem isMono_iff_isMonochromatic {α ι C : Type*} [Fintype α] [DecidableEq (ι → α)]
    {f : (ι → α) → C} {l : Combinatorics.Line α ι} :
    l.IsMono f ↔ IsMonochromatic f (Finset.univ.image l) := by
  rw [Combinatorics.Line.IsMono, isMonochromatic_iff]
  refine exists_congr fun c ↦ ⟨fun h y hy ↦ ?_, fun h a ↦
    h (l a) (Finset.mem_image_of_mem l (Finset.mem_univ a))⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
  exact h a

/-- A subset `S : Finset V` is *rainbow* under `f : V → C` if `f` is injective on `S`. -/
def IsRainbow {V C : Type*} (f : V → C) (S : Finset V) : Prop :=
  Set.InjOn f (S : Set V)

/-- Definitional unfolding of `IsRainbow`. -/
lemma isRainbow_def {V C : Type*} (f : V → C) (S : Finset V) :
    IsRainbow f S ↔ Set.InjOn f (S : Set V) :=
  Iff.rfl

/-- Logical characterization of `IsRainbow`. -/
@[simp, grind =]
theorem isRainbow_iff {V C : Type*} {f : V → C} {S : Finset V} :
    IsRainbow f S ↔ ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y :=
  Iff.rfl

/-- `S` is rainbow under `f` iff `(S.image f).card = S.card`. -/
theorem isRainbow_iff_card_image {V C : Type*} [DecidableEq C] {f : V → C} {S : Finset V} :
    IsRainbow f S ↔ (S.image f).card = S.card :=
  (Finset.card_image_iff (s := S) (f := f)).symm

/-- A coloring `f` of `C_t^n` is *rainbow-free* if no geometric line in `C_t^n` is rainbow. -/
def IsRainbowFree (t n : ℕ) {C : Type*} (f : (Fin n → Fin t) → C) : Prop :=
  ∀ g ∈ Combinatorics.geometricLines t n, ¬ IsRainbow f g

/-- Definitional unfolding of `IsRainbowFree`. -/
lemma isRainbowFree_def (t n : ℕ) {C : Type*} (f : (Fin n → Fin t) → C) :
    IsRainbowFree t n f ↔ ∀ g ∈ Combinatorics.geometricLines t n, ¬ IsRainbow f g :=
  Iff.rfl

/-- Logical characterization of `IsRainbowFree`. -/
@[simp, grind =]
theorem isRainbowFree_iff {t n : ℕ} {C : Type*} {f : (Fin n → Fin t) → C} :
    IsRainbowFree t n f ↔ ∀ g ∈ Combinatorics.geometricLines t n, ¬ IsRainbow f g :=
  Iff.rfl

/-- A rainbow-free coloring contains no rainbow combinatorial line. -/
theorem IsRainbowFree.no_rainbow_combinatorialLine {t n : ℕ} {C : Type*}
    {f : (Fin n → Fin t) → C} (hf : IsRainbowFree t n f) :
    ∀ g ∈ combinatorialLines t n, ¬ IsRainbow f g :=
  fun g hg ↦ hf g (combinatorialLines_subset_geometricLines t n hg)

/-- A rainbow-free coloring assigns equal colors to some pair of distinct points on any
enumerated geometric line `v : Fin t → (Fin n → Fin t)`. -/
theorem IsRainbowFree.not_injective_of_isGeometricLine {t n : ℕ} {C : Type*}
    {f : (Fin n → Fin t) → C} (hf : IsRainbowFree t n f)
    {v : Fin t → (Fin n → Fin t)} (hg : Combinatorics.IsGeometricLine (Finset.univ.image v)) :
    ¬ Function.Injective (fun i ↦ f (v i)) := by
  intro hinj
  apply hf (Finset.univ.image v) (Combinatorics.mem_geometricLines.mpr hg)
  rintro x hx y hy hxy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact congrArg v (hinj hxy)

/-- For `2 ≤ t`, `IsRainbowFree t n f` is equivalent to non-injectivity along every non-constant
direction word `w : Fin n → Bool ⊕ Fin t`. -/
theorem isRainbowFree_iff_forall_word {t n : ℕ} (ht : 2 ≤ t) {C : Type*}
    {f : (Fin n → Fin t) → C} :
    IsRainbowFree t n f ↔
      ∀ w : Fin n → Bool ⊕ Fin t, (∃ j, (w j).isLeft) →
        ¬ Function.Injective (fun i ↦ f (Combinatorics.geometricLineOfWord w i)) := by
  constructor
  · intro hf w hw
    apply hf.not_injective_of_isGeometricLine
    exact (Combinatorics.isGeometricLine_iff_exists_word ht).mpr ⟨w, hw, rfl⟩
  · intro h g hg hr
    obtain ⟨w, hw, rfl⟩ :=
      (Combinatorics.isGeometricLine_iff_exists_word ht).mp
        (Combinatorics.mem_geometricLines.mp hg)
    apply h w hw
    intro i₁ i₂ hEq
    have hpt := hr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i₁)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i₂))) hEq
    have hinj : Function.Injective (Combinatorics.geometricLineOfWord w) := by
      obtain ⟨j, hj⟩ := hw
      intro a b hab
      have hcoord := congr_fun hab j
      rw [Combinatorics.geometricLineOfWord_def, Combinatorics.geometricLineOfWord_def] at hcoord
      rcases hwj : w j with (_ | _) | c
      · rw [hwj] at hcoord
        exact Fin.rev_injective hcoord
      · rwa [hwj] at hcoord
      · rw [hwj] at hj
        simp at hj
    exact hinj hpt

/-- In dimension `0` with `2 ≤ t`, every coloring is vacuously rainbow-free. -/
theorem isRainbowFree_zero {t : ℕ} (ht : 2 ≤ t) {C : Type*} (f : (Fin 0 → Fin t) → C) :
    IsRainbowFree t 0 f := by
  intro g hg
  rw [Combinatorics.geometricLines_zero ht] at hg
  exact absurd hg (Finset.notMem_empty g)

end Colorings

/-! ### 3. The Hales–Jewett Theorem -/

section HalesJewett

/-- `n` is a Hales–Jewett threshold for alphabet size `t` and `k` colors if `1 ≤ n` and every
`k`-coloring of `C_t^n` contains a monochromatic combinatorial line. -/
def IsHJThreshold (t k n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ C : (Fin n → Fin t) → Fin k, ∃ l : Combinatorics.Line (Fin t) (Fin n), l.IsMono C

/-- Definitional unfolding of `IsHJThreshold`. -/
lemma isHJThreshold_def (t k n : ℕ) :
    IsHJThreshold t k n ↔
      1 ≤ n ∧ ∀ C : (Fin n → Fin t) → Fin k,
        ∃ l : Combinatorics.Line (Fin t) (Fin n), l.IsMono C :=
  Iff.rfl

/-- `n` is a geometric Hales–Jewett threshold for alphabet size `t` and `k` colors if `1 ≤ n` and
every `k`-coloring of `C_t^n` contains a monochromatic geometric line. -/
def IsGeometricHJThreshold (t k n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ C : (Fin n → Fin t) → Fin k,
    ∃ g ∈ Combinatorics.geometricLines t n, ∃ c : Fin k, ∀ x ∈ g, C x = c

/-- Definitional unfolding of `IsGeometricHJThreshold`. -/
lemma isGeometricHJThreshold_def (t k n : ℕ) :
    IsGeometricHJThreshold t k n ↔
      1 ≤ n ∧ ∀ C : (Fin n → Fin t) → Fin k,
        ∃ g ∈ Combinatorics.geometricLines t n, ∃ c : Fin k, ∀ x ∈ g, C x = c :=
  Iff.rfl

/-- Every combinatorial Hales–Jewett threshold is a geometric Hales–Jewett threshold. -/
theorem IsHJThreshold.toGeometric {t k n : ℕ} (h : IsHJThreshold t k n) :
    IsGeometricHJThreshold t k n := by
  refine ⟨h.1, fun C ↦ ?_⟩
  obtain ⟨l, c, hl⟩ := h.2 C
  refine ⟨Finset.univ.image l, l.image_mem_geometricLines, c, fun x hx ↦ ?_⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  exact hl a

/-- Monotonicity of `IsHJThreshold` in the dimension `n` for `1 ≤ t`. -/
theorem IsHJThreshold.mono {t k n m : ℕ} (ht : 1 ≤ t) (hnm : n ≤ m) (h : IsHJThreshold t k n) :
    IsHJThreshold t k m := by
  refine ⟨h.1.trans hnm, fun C ↦ ?_⟩
  let emb : (Fin n → Fin t) → (Fin m → Fin t) :=
    fun x j ↦ if hj : j.1 < n then x ⟨j.1, hj⟩ else ⟨0, ht⟩
  obtain ⟨l, c, hl⟩ := h.2 (C ∘ emb)
  let l' : Combinatorics.Line (Fin t) (Fin m) :=
    { idxFun := fun j ↦ if hj : j.1 < n then l.idxFun ⟨j.1, hj⟩ else some ⟨0, ht⟩
      proper := by
        obtain ⟨j₀, hj₀⟩ := l.proper
        refine ⟨⟨j₀.1, j₀.2.trans_le hnm⟩, ?_⟩
        simp [j₀.2, hj₀] }
  refine ⟨l', c, fun x ↦ ?_⟩
  have hEq : l' x = emb (l x) := by
    ext j
    simp only [Combinatorics.Line.coe_apply, l', emb]
    split_ifs with hj <;> rfl
  rw [hEq]
  exact hl x

/-- Monotonicity of `IsGeometricHJThreshold` in the dimension `n` for `1 ≤ t`. -/
theorem IsGeometricHJThreshold.mono {t k n m : ℕ} (ht : 1 ≤ t) (hnm : n ≤ m)
    (h : IsGeometricHJThreshold t k n) : IsGeometricHJThreshold t k m := by
  refine ⟨h.1.trans hnm, fun C ↦ ?_⟩
  let emb : (Fin n → Fin t) → (Fin m → Fin t) :=
    fun x j ↦ if hj : j.1 < n then x ⟨j.1, hj⟩ else ⟨0, ht⟩
  have hEmbInj : Function.Injective emb := fun x₁ x₂ hEq ↦ funext fun i ↦ by
    simpa [emb, i.2] using congr_fun hEq ⟨i.1, i.2.trans_le hnm⟩
  obtain ⟨g, hg, c, hc⟩ := h.2 (C ∘ emb)
  obtain ⟨v, hv, rfl, hcol⟩ :=
    Combinatorics.isGeometricLine_iff.mp (Combinatorics.mem_geometricLines.mp hg)
  refine ⟨Finset.univ.image (emb ∘ v), Combinatorics.mem_geometricLines.mpr ?_, c, fun y hy ↦ ?_⟩
  · refine ⟨emb ∘ v, hEmbInj.comp hv, rfl, fun j ↦ ?_⟩
    by_cases hj : j.1 < n
    · obtain ⟨a, δ, hδ, hk⟩ := hcol ⟨j.1, hj⟩
      exact ⟨a, δ, hδ, fun i ↦ by simpa [emb, hj] using hk i⟩
    · exact ⟨0, 0, Or.inr (Or.inl rfl), fun i ↦ by simp [emb, hj]⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hc (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))

private lemma nonempty_isHJThreshold {t k : ℕ} (hk : 1 ≤ k) :
    {n : ℕ | IsHJThreshold t k n}.Nonempty := by
  obtain ⟨ι, hFin, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin t) (Fin k)
  let _ : Fintype ι := hFin
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hpos : 1 ≤ Fintype.card ι := by
    obtain ⟨l, -⟩ := hHJ (fun _ ↦ ⟨0, hk⟩)
    obtain ⟨i, -⟩ := l.proper
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨Fintype.card ι, hpos, fun C ↦ ?_⟩
  obtain ⟨l, c, hl⟩ := hHJ (fun v ↦ C (v ∘ e.symm))
  let l' : Combinatorics.Line (Fin t) (Fin (Fintype.card ι)) :=
    { idxFun := l.idxFun ∘ e.symm
      proper := let ⟨i, hi⟩ := l.proper; ⟨e i, by simp [hi]⟩ }
  refine ⟨l', c, fun x ↦ ?_⟩
  have hEq : l' x = l x ∘ e.symm := rfl
  rw [hEq]
  exact hl x

private lemma nonempty_isGeometricHJThreshold {t k : ℕ} (hk : 1 ≤ k) :
    {n : ℕ | IsGeometricHJThreshold t k n}.Nonempty :=
  let ⟨n, hn⟩ := nonempty_isHJThreshold hk
  ⟨n, hn.toGeometric⟩

/-- The Hales–Jewett number `HJ(t, k)`: the least positive dimension `n` such that every
`k`-coloring of `C_t^n` contains a monochromatic combinatorial line. -/
noncomputable def halesJewettNumber (t k : ℕ) : ℕ :=
  sInf {n : ℕ | IsHJThreshold t k n}

/-- Definitional unfolding of `halesJewettNumber`. -/
lemma halesJewettNumber_def (t k : ℕ) :
    halesJewettNumber t k = sInf {n : ℕ | IsHJThreshold t k n} := by
  rw [halesJewettNumber]

/-- The geometric Hales–Jewett number `HJ_geom(t, k)`: the least positive dimension `n` such that
every `k`-coloring of `C_t^n` contains a monochromatic geometric line. -/
noncomputable def geometricHalesJewettNumber (t k : ℕ) : ℕ :=
  sInf {n : ℕ | IsGeometricHJThreshold t k n}

/-- Definitional unfolding of `geometricHalesJewettNumber`. -/
lemma geometricHalesJewettNumber_def (t k : ℕ) :
    geometricHalesJewettNumber t k = sInf {n : ℕ | IsGeometricHJThreshold t k n} := by
  rw [geometricHalesJewettNumber]

/-- `geometricHalesJewettNumber t k ≤ halesJewettNumber t k` whenever `1 ≤ k`. -/
theorem geometricHalesJewettNumber_le_halesJewettNumber {t k : ℕ} (hk : 1 ≤ k) :
    geometricHalesJewettNumber t k ≤ halesJewettNumber t k :=
  Nat.sInf_le ((Nat.sInf_mem (nonempty_isHJThreshold hk)).toGeometric)

/-- **Hales–Jewett theorem**: for every `t ≥ 1` and `k ≥ 1`, `HJ(t, k) ≥ 1`, and for all
`n ≥ HJ(t, k)` every `k`-coloring of `C_t^n` contains a monochromatic combinatorial line (and
hence a monochromatic geometric line). -/
theorem halesJewett_theorem {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    1 ≤ halesJewettNumber t k ∧
      ∀ n ≥ halesJewettNumber t k, ∀ C : (Fin n → Fin t) → Fin k,
        ∃ l : Combinatorics.Line (Fin t) (Fin n), l.IsMono C := by
  have hmem := Nat.sInf_mem (nonempty_isHJThreshold (t := t) hk)
  exact ⟨hmem.1, fun n hn ↦ (hmem.mono ht hn).2⟩

/-- Geometric-line form of the **Hales–Jewett theorem**: for `t ≥ 1` and `k ≥ 1`,
`HJ_geom(t, k) ≥ 1`, and for all `n ≥ HJ_geom(t, k)` every `k`-coloring of `C_t^n` contains a
monochromatic geometric line. -/
theorem geometricHalesJewett_theorem {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    1 ≤ geometricHalesJewettNumber t k ∧
      ∀ n ≥ geometricHalesJewettNumber t k, ∀ C : (Fin n → Fin t) → Fin k,
        ∃ g ∈ Combinatorics.geometricLines t n, ∃ c : Fin k, ∀ x ∈ g, C x = c := by
  have hmem := Nat.sInf_mem (nonempty_isGeometricHJThreshold (t := t) hk)
  exact ⟨hmem.1, fun n hn ↦ (hmem.mono ht hn).2⟩

/-- `halesJewettNumber t k` is the least positive integer `N` such that for all `n ≥ N`, every
`k`-coloring of `C_t^n` contains a monochromatic combinatorial line. -/
theorem isLeast_halesJewettNumber {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    IsLeast
      {N : ℕ | 1 ≤ N ∧ ∀ n ≥ N, ∀ C : (Fin n → Fin t) → Fin k,
        ∃ l : Combinatorics.Line (Fin t) (Fin n), l.IsMono C}
      (halesJewettNumber t k) := by
  refine ⟨halesJewett_theorem ht hk, fun N hN ↦ ?_⟩
  exact Nat.sInf_le ⟨hN.1, hN.2 N le_rfl⟩

/-- Sharpness of `halesJewettNumber t k`: for every `1 ≤ n < halesJewettNumber t k`, there exists
a `k`-coloring of `C_t^n` with no monochromatic combinatorial line. -/
theorem exists_no_mono_of_lt_halesJewettNumber {t k n : ℕ} (hn1 : 1 ≤ n)
    (hlt : n < halesJewettNumber t k) :
    ∃ C : (Fin n → Fin t) → Fin k, ∀ l : Combinatorics.Line (Fin t) (Fin n), ¬ l.IsMono C := by
  by_contra hno
  push Not at hno
  have hle : halesJewettNumber t k ≤ n := Nat.sInf_le ⟨hn1, hno⟩
  omega

/-- `geometricHalesJewettNumber t k` is the least positive integer `N` such that for all `n ≥ N`,
every `k`-coloring of `C_t^n` contains a monochromatic geometric line. -/
theorem isLeast_geometricHalesJewettNumber {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    IsLeast
      {N : ℕ | 1 ≤ N ∧ ∀ n ≥ N, ∀ C : (Fin n → Fin t) → Fin k,
        ∃ g ∈ Combinatorics.geometricLines t n, IsMonochromatic C g}
      (geometricHalesJewettNumber t k) := by
  refine ⟨geometricHalesJewett_theorem ht hk, fun N hN ↦ ?_⟩
  exact Nat.sInf_le ⟨hN.1, hN.2 N le_rfl⟩

/-- Sharpness of `geometricHalesJewettNumber t k`: for every
`1 ≤ n < geometricHalesJewettNumber t k`, there exists a `k`-coloring of `C_t^n` with no
monochromatic geometric line. -/
theorem exists_no_mono_of_lt_geometricHalesJewettNumber {t k n : ℕ} (hn1 : 1 ≤ n)
    (hlt : n < geometricHalesJewettNumber t k) :
    ∃ C : (Fin n → Fin t) → Fin k,
      ∀ g ∈ Combinatorics.geometricLines t n, ¬ IsMonochromatic C g := by
  by_contra hno
  push Not at hno
  have hle : geometricHalesJewettNumber t k ≤ n := Nat.sInf_le ⟨hn1, hno⟩
  omega

end HalesJewett

/-! ### 4. Trivial and Base Cases (`n = 1` and `t = 2`) -/

section BaseCases

/-- For `n = 1` and every `t ≥ 1`, every balanced `t`-coloring of `C_t^1` contains a rainbow
combinatorial line. -/
theorem exists_rainbow_combinatorialLine_dim_one {t : ℕ} (ht : 1 ≤ t)
    {f : (Fin 1 → Fin t) → Fin t} (hf : IsBalancedColoring f) :
    ∃ g ∈ combinatorialLines t 1, IsRainbow f g := by
  have hsurj : Function.Surjective f :=
    @IsBalancedColoring.surjective (Fin 1 → Fin t) (Fin t) _ ⟨fun _ ↦ ⟨0, ht⟩⟩ _ _ hf
  have hcard : Fintype.card (Fin 1 → Fin t) = Fintype.card (Fin t) := by simp
  have hinj : Function.Injective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩ |>.1
  let l : Combinatorics.Line (Fin t) (Fin 1) := Combinatorics.Line.diagonal (Fin t) (Fin 1)
  refine ⟨Finset.univ.image l, mem_combinatorialLines.mpr ⟨l, rfl⟩, ?_⟩
  intro x _ y _ hxy
  exact hinj hxy

/-- For `n = 1` and every `t ≥ 1`, every balanced `t`-coloring of `C_t^1` contains a rainbow
geometric line. -/
theorem exists_rainbow_geometricLine_dim_one {t : ℕ} (ht : 1 ≤ t)
    {f : (Fin 1 → Fin t) → Fin t} (hf : IsBalancedColoring f) :
    ∃ g ∈ Combinatorics.geometricLines t 1, IsRainbow f g := by
  obtain ⟨g, hg, hrain⟩ := exists_rainbow_combinatorialLine_dim_one ht hf
  exact ⟨g, combinatorialLines_subset_geometricLines t 1 hg, hrain⟩

/-- For `t = 2` and every `n ≥ 1`, every balanced `2`-coloring of `C_2^n` contains a rainbow
geometric line. -/
theorem exists_rainbow_geometricLine_base_two {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Fin 2) → Fin 2} (hf : IsBalancedColoring f) :
    ∃ g ∈ Combinatorics.geometricLines 2 n, IsRainbow f g := by
  have hcard : Fintype.card (Fin n → Fin 2) = Fintype.card (Fin 2) * 2 ^ (n - 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
  have hc0 : (colorClass f 0).Nonempty :=
    Finset.card_pos.mp ((hf.card_colorClass_eq hcard 0).symm ▸ hpos)
  have hc1 : (colorClass f 1).Nonempty :=
    Finset.card_pos.mp ((hf.card_colorClass_eq hcard 1).symm ▸ hpos)
  obtain ⟨x₀, hx₀mem⟩ := hc0
  obtain ⟨x₁, hx₁mem⟩ := hc1
  have hx₀ : f x₀ = 0 := mem_colorClass.mp hx₀mem
  have hx₁ : f x₁ = 1 := mem_colorClass.mp hx₁mem
  have hxne : x₀ ≠ x₁ := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := by rw [← hx₀, ← hx₁, h]
    exact absurd h01 (by decide)
  let v : Fin 2 → (Fin n → Fin 2) := fun i ↦ if i = 0 then x₀ else x₁
  have hvinj : Function.Injective v := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hxne
    · exact absurd hab.symm hxne
    · rfl
  have hgeom : Combinatorics.IsGeometricLine (Finset.univ.image v) := by
    rw [isGeometricLine_iff_exists_seq (by decide)]
    refine ⟨v, hvinj, rfl, fun j ↦ ?_⟩
    have ha : x₀ j = 0 ∨ x₀ j = 1 := by
      rcases eq_or_ne (x₀ j) 0 with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext (by have := (x₀ j).2; omega))
    have hb : x₁ j = 0 ∨ x₁ j = 1 := by
      rcases eq_or_ne (x₁ j) 0 with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext (by have := (x₁ j).2; omega))
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl fun i₁ i₂ ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp [v, ha, hb]
    · exact Or.inr (Or.inl fun i ↦ by fin_cases i <;> simp [v, ha, hb])
    · exact Or.inr (Or.inr fun i ↦ by fin_cases i <;> simp [v, ha, hb])
    · exact Or.inl fun i₁ i₂ ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp [v, ha, hb]
  refine ⟨Finset.univ.image v, Combinatorics.mem_geometricLines.mpr hgeom, ?_⟩
  rintro x hx y hy hxy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  fin_cases i <;> fin_cases k
  · rfl
  · exfalso; simp [v, hx₀, hx₁] at hxy
  · exfalso; simp [v, hx₀, hx₁] at hxy
  · rfl

/-- For `t = 2` and every `n ≥ 1`, every balanced `2`-coloring of `C_2^n` also contains a rainbow
combinatorial line. -/
theorem exists_rainbow_combinatorialLine_base_two {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Fin 2) → Fin 2} (hf : IsBalancedColoring f) :
    ∃ g ∈ combinatorialLines 2 n, IsRainbow f g := by
  have hcard : Fintype.card (Fin n → Fin 2) = Fintype.card (Fin 2) * 2 ^ (n - 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
  let y₀ : Fin n → Fin 2 := fun _ ↦ 0
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Fin n → Fin 2, f y₁ ≠ f y₀ := by
    rcases eq_or_ne (f y₀) 0 with h | h
    · obtain ⟨y₁, hy₁mem⟩ := Finset.card_pos.mp ((hf.card_colorClass_eq hcard 1).symm ▸ hpos)
      exact ⟨y₁, by rw [h, mem_colorClass.mp hy₁mem]; decide⟩
    · obtain ⟨y₁, hy₁mem⟩ := Finset.card_pos.mp ((hf.card_colorClass_eq hcard 0).symm ▸ hpos)
      exact ⟨y₁, by rw [mem_colorClass.mp hy₁mem]; exact h.symm⟩
  let pt : ℕ → (Fin n → Fin 2) := fun k j ↦ if j.1 < k then y₁ j else 0
  have hpt0 : pt 0 = y₀ := by ext j; simp [pt, y₀]
  have hptn : pt n = y₁ := by ext j; simp [pt, j.2]
  have hstep : ∃ m : ℕ, m < n ∧ f (pt m) ≠ f (pt (m + 1)) := by
    by_contra hno
    push Not at hno
    have hconst : ∀ m ≤ n, f (pt m) = f (pt 0) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        exact (hno m (Nat.lt_of_succ_le hm)).symm.trans (ih (Nat.le_of_lt hm))
    exact hy₁ (by rw [← hptn, ← hpt0]; exact hconst n le_rfl)
  obtain ⟨m, hm, hmne⟩ := hstep
  have hmnept : pt m ≠ pt (m + 1) := fun h ↦ hmne (congrArg f h)
  have hy1m : y₁ ⟨m, hm⟩ = 1 := by
    by_contra h0
    have hy0 : y₁ ⟨m, hm⟩ = 0 := Fin.ext (by have := (y₁ ⟨m, hm⟩).2; omega)
    apply hmnept
    ext j
    simp only [pt]
    by_cases hj1 : j.1 < m
    · have hj2 : j.1 < m + 1 := Nat.lt_succ_of_lt hj1
      simp [hj1, hj2]
    · by_cases hjm : j.1 = m
      · have hjEq : j = ⟨m, hm⟩ := Fin.ext hjm
        simp [hjEq, hy0]
      · have hj2 : ¬ j.1 < m + 1 := by omega
        simp [hj1, hj2]
  let l : Combinatorics.Line (Fin 2) (Fin n) :=
    { idxFun := fun j ↦ if j.1 = m then none else some (pt m j)
      proper := ⟨⟨m, hm⟩, by simp⟩ }
  have hl0 : l 0 = pt m := by
    ext j
    simp only [Combinatorics.Line.coe_apply, l]
    split_ifs with hjm
    · simp only [Option.getD_none, pt, hjm, lt_self_iff_false, ↓reduceIte]
    · rfl
  have hl1 : l 1 = pt (m + 1) := by
    ext j
    simp only [Combinatorics.Line.coe_apply, l]
    split_ifs with hjm
    · have hjEq : j = ⟨m, hm⟩ := Fin.ext hjm
      simp only [Option.getD_none, pt, lt_add_one, ↓reduceIte, hjEq, hy1m]
    · have hlt : j.1 < m ↔ j.1 < m + 1 := by omega
      simp [pt, hlt]
  refine ⟨Finset.univ.image l, mem_combinatorialLines.mpr ⟨l, rfl⟩, ?_⟩
  rintro x hx y hy hxy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  fin_cases i <;> fin_cases k
  · rfl
  · exfalso
    change f (l 0) = f (l 1) at hxy
    rw [hl0, hl1] at hxy
    exact hmne hxy
  · exfalso
    change f (l 1) = f (l 0) at hxy
    rw [hl1, hl0] at hxy
    exact hmne hxy.symm
  · rfl

end BaseCases

end Papers.arxiv_2403_13726
