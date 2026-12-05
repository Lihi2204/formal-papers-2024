module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Rui Prezado,
   "Effective descent morphisms of ordered families", arXiv:2407.08573,
   https://arxiv.org/abs/2407.08573. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.DescentMorphism
public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2407_08573.Characterization
public import Papers.arxiv_2407_08573.Defs

import Mathlib.Order.CompleteLatticeIntervals
import Papers.arxiv_2407_08573.LaxCommaRegularEpi
import Papers.arxiv_2407_08573.PreorderDescent

/-!
# Examples of Effective Descent and Stable Regular Epimorphisms on `[0, 1]`

This module formalizes the two examples over the closed unit interval `X = [0, 1]` from
*Effective descent morphisms of ordered families* (`arXiv:2407.08573`) under standard Lean axioms.

Both examples share the underlying set `A = {(x, y) ∈ [0, 1]² | y < x ∨ y = x = 0}` together with
weighting `α = π₂` and underlying map `f = π₁` into `([0, 1], id)` in `LaxCommaPreord [0, 1]`:

1. **Product order on `A`** (`exampleIObj`, `exampleIMor`):
   - `f` is an effective descent morphism in `Preord` (`exampleIMor_isEffectiveDescent_preord`).
   - `f` is an effective descent morphism in `LaxCommaPreord [0, 1]`
     (`exampleIMor_isEffectiveDescent`).
   - Not every upper-fiber restriction `upperFiberMap f x` is surjective
     (`exampleIMor_not_all_upperFiber_surjective`), demonstrating that the upper-fiber criterion
     is strictly stronger than the general characterization.
2. **Custom order on `A`** (`ExampleIICarrier`, `exampleIIObj`, `exampleIIMor`), where
   `(x, y) ≤ (x', y') ↔ (x, y) = (x', y') ∨ (x ≤ x' ∧ y = 0 ∧ y' = 0)`:
   - `f` is an effective descent morphism in `Preord` (`exampleIIMor_isEffectiveDescent_preord`).
   - `f` is a pullback-stable regular epimorphism and hence a descent morphism in
     `LaxCommaPreord [0, 1]` (`exampleIIMor_isStableRegularEpi`, `exampleIIMor_isDescent`).
   - `f` is not an effective descent morphism in `LaxCommaPreord [0, 1]`
     (`exampleIIMor_not_isEffectiveDescent`).

## Main declarations
- `Papers.arxiv_2407_08573.UnitInterval`, `Papers.arxiv_2407_08573.ExampleCarrier`,
  `Papers.arxiv_2407_08573.unitIntervalIdObj`
- `Papers.arxiv_2407_08573.instIsCompletePreorderUnitInterval`,
  `Papers.arxiv_2407_08573.instIsCartesianClosedPreorderUnitInterval`,
  `Papers.arxiv_2407_08573.instIsLocallyFrameUnitInterval`,
  `Papers.arxiv_2407_08573.unitInterval_isLocallyComplete`,
  `Papers.arxiv_2407_08573.unitInterval_isLocallyCartesianClosed`
- `Papers.arxiv_2407_08573.exampleIObj`, `Papers.arxiv_2407_08573.exampleIMor`,
  `Papers.arxiv_2407_08573.exampleIMor_isEffectiveDescent_preord`,
  `Papers.arxiv_2407_08573.exampleIMor_isEffectiveDescent`,
  `Papers.arxiv_2407_08573.exampleIMor_not_all_upperFiber_surjective`,
  `Papers.arxiv_2407_08573.exampleIMor_not_all_upperFiber_isDescent`
- `Papers.arxiv_2407_08573.ExampleIICarrier`,
  `Papers.arxiv_2407_08573.instPartialOrderExampleIICarrier`,
  `Papers.arxiv_2407_08573.exampleIIObj`, `Papers.arxiv_2407_08573.exampleIIMor`,
  `Papers.arxiv_2407_08573.exampleIIMor_isEffectiveDescent_preord`,
  `Papers.arxiv_2407_08573.exampleIIMor_isStableRegularEpi`,
  `Papers.arxiv_2407_08573.exampleIIMor_isDescent`,
  `Papers.arxiv_2407_08573.exampleIIMor_not_isEffectiveDescent`

## Source correspondence
Matches `main.tex` (`arXiv:2407.08573`):
- Section 3, Examples `ex:int` (I) and (II) (lines 806--878).

## Formalization Notes
None.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace Papers.arxiv_2407_08573

open scoped Papers.arxiv_2407_08573

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed
section UnitIntervalCarrier

/-- The closed unit interval `[0, 1] ⊆ ℝ` with its standard order. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- The closed unit interval `[0, 1]` is a complete preorder. -/
instance instIsCompletePreorderUnitInterval : IsCompletePreorder (Set.Icc (0 : ℝ) 1) := by
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  exact instIsCompletePreorderOfCompleteLattice

/-- The closed unit interval `[0, 1]` is a cartesian closed preorder, with binary meets given by
`min` and exponentials `z ^ y = if y ≤ z then 1 else z`. -/
instance instIsCartesianClosedPreorderUnitInterval :
    IsCartesianClosedPreorder (Set.Icc (0 : ℝ) 1) where
  hasBinaryMeets := inferInstance
  exists_exp y z := by
    classical
    refine ⟨if y ≤ z then ⟨1, zero_le_one, le_rfl⟩ else z, fun x m hm ↦ ?_⟩
    have hm_eq : m = min x y := IsGLB.unique hm isGLB_pair
    subst hm_eq
    split_ifs with hyz
    · exact ⟨fun _ ↦ x.2.2, fun _ ↦ (min_le_right x y).trans hyz⟩
    · refine ⟨fun h ↦ ?_, fun hx ↦ (min_le_left x y).trans hx⟩
      rcases le_total x y with hxy | hyx
      · rwa [min_eq_left hxy] at h
      · rw [min_eq_right hyx] at h
        exact absurd h hyz

/-- The closed unit interval `[0, 1]` is locally a frame, as it is a complete linear order. -/
instance instIsLocallyFrameUnitInterval : IsLocallyFrame (Set.Icc (0 : ℝ) 1) := by
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  exact instIsLocallyFrameOfFrame

/-- The closed unit interval `[0, 1]` is locally complete. -/
theorem unitInterval_isLocallyComplete : IsLocallyComplete (Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- The closed unit interval `[0, 1]` is locally cartesian closed. -/
theorem unitInterval_isLocallyCartesianClosed : IsLocallyCartesianClosed (Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- Underlying subset `A = {(x, y) ∈ [0, 1]² | y < x ∨ y = x = 0}` used in the examples over
`[0, 1]`. -/
abbrev ExampleCarrier : Type :=
  { p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 //
    p.2 < p.1 ∨ (p.2.1 = 0 ∧ p.1.1 = 0) }

/-- The identity object `([0, 1], id)` in `LaxCommaPreord (Set.Icc (0 : ℝ) 1)`. -/
@[expose] def unitIntervalIdObj : LaxCommaPreord (Set.Icc (0 : ℝ) 1) :=
  ⟨Preord.of (Set.Icc (0 : ℝ) 1), OrderHom.id⟩

/-- Evaluation of `unitIntervalIdObj.val`. -/
@[simp, grind =]
theorem unitIntervalIdObj_val_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalIdObj.val x = x :=
  rfl

private def unitZero : Set.Icc (0 : ℝ) 1 :=
  ⟨0, le_rfl, zero_le_one⟩

private def unitOne : Set.Icc (0 : ℝ) 1 :=
  ⟨1, zero_le_one, le_rfl⟩

private noncomputable def unitHalf : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

/-- Every pair `(x, y)` in `ExampleCarrier` satisfies `y ≤ x`. -/
lemma exampleCarrier_snd_le_fst (p : ExampleCarrier) : p.1.2 ≤ p.1.1 := by
  rcases p.2 with hlt | ⟨hy, hx⟩
  · exact le_of_lt hlt
  · exact le_of_eq (Subtype.ext (hy.trans hx.symm))

private def mkZeroPair (x : Set.Icc (0 : ℝ) 1) : ExampleCarrier :=
  ⟨(x, unitZero), by
    rcases eq_or_lt_of_le x.2.1 with h0 | hpos
    · exact Or.inr ⟨rfl, h0.symm⟩
    · exact Or.inl hpos⟩

private lemma exists_between_unitInterval {u b : Set.Icc (0 : ℝ) 1} (hub : u < b) :
    ∃ y : Set.Icc (0 : ℝ) 1, u < y ∧ y < b := by
  have hub' : u.1 < b.1 := hub
  let yVal : ℝ := (u.1 + b.1) / 2
  have huy : u.1 < yVal := by
    dsimp only [yVal]
    linarith
  have hyb : yVal < b.1 := by
    dsimp only [yVal]
    linarith
  have hy_mem : yVal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans u.2.1 (le_of_lt huy), le_trans (le_of_lt hyb) b.2.2⟩
  exact ⟨⟨yVal, hy_mem⟩, huy, hyb⟩

end UnitIntervalCarrier

section ExampleI

/-- Object `(A, π₂)` in `LaxCommaPreord (Set.Icc (0 : ℝ) 1)` where `A` carries the product
order inherited from `[0, 1]²`. -/
@[expose] def exampleIObj : LaxCommaPreord (Set.Icc (0 : ℝ) 1) where
  base := Preord.of ExampleCarrier
  val := ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2⟩

/-- Evaluation of `exampleIObj.val`. -/
@[simp, grind =]
theorem exampleIObj_val_apply (p : ExampleCarrier) :
    exampleIObj.val p = p.1.2 :=
  rfl

/-- Morphism `f = π₁ : (A, π₂) ⟶ ([0, 1], id)` in `LaxCommaPreord (Set.Icc (0 : ℝ) 1)` for the
product order on `A`. -/
@[expose] def exampleIMor : exampleIObj ⟶ unitIntervalIdObj where
  hom := Preord.ofHom ⟨fun p ↦ p.1.1, fun _ _ h ↦ h.1⟩
  le_val p := exampleCarrier_snd_le_fst p

/-- Evaluation of `exampleIMor.hom`. -/
@[simp, grind =]
theorem exampleIMor_hom_apply (p : ExampleCarrier) :
    exampleIMor.hom p = p.1.1 :=
  rfl

/-- The underlying monotone map `f = π₁` in Example (I) is an effective descent morphism in
`Preord`. -/
theorem exampleIMor_isEffectiveDescent_preord : IsEffectiveDescent exampleIMor.hom := by
  rw [preord_isEffectiveDescent_iff]
  intro x₀ x₁ x₂ h01 h12
  exact ⟨mkZeroPair x₀, mkZeroPair x₁, mkZeroPair x₂, ⟨h01, le_rfl⟩, ⟨h12, le_rfl⟩, rfl, rfl, rfl⟩

/-- The morphism `f = π₁ : (A, π₂) ⟶ ([0, 1], id)` with the product order on `A` is an effective
descent morphism in `LaxCommaPreord (Set.Icc (0 : ℝ) 1)`. -/
theorem exampleIMor_isEffectiveDescent : IsEffectiveDescent exampleIMor := by
  rw [laxComma_isEffectiveDescent_iff_of_locallyCartesianClosed]
  refine ⟨exampleIMor_isEffectiveDescent_preord, fun b₀ b₁ hb ↦ ?_⟩
  refine ⟨le_rfl, ?_, fun u hub hu ↦ ?_⟩
  · rintro z ⟨a₀, _, _, h₀, _, rfl⟩
    exact (exampleCarrier_snd_le_fst a₀).trans_eq h₀
  · by_contra hnot
    have hub_lt : u < b₀ := lt_of_not_ge hnot
    obtain ⟨y, huy, hyb₀⟩ := exists_between_unitInterval hub_lt
    have hyb₁ : y < b₁ := lt_of_lt_of_le hyb₀ hb
    let a₀ : ExampleCarrier := ⟨(b₀, y), Or.inl hyb₀⟩
    let a₁ : ExampleCarrier := ⟨(b₁, y), Or.inl hyb₁⟩
    have ha : a₀ ≤ a₁ := ⟨hb, le_rfl⟩
    have hy_le_u : y ≤ u := hu y ⟨a₀, a₁, ha, rfl, rfl, rfl⟩
    exact not_lt_of_ge hy_le_u huy

/-- Not every upper-fiber restriction `upperFiberMap exampleIMor x` is surjective (specifically,
the upper fiber over `x = 1` fails to be surjective). -/
theorem exampleIMor_not_all_upperFiber_surjective :
    ∃ x : Set.Icc (0 : ℝ) 1, ¬ Function.Surjective (upperFiberMap exampleIMor x) := by
  refine ⟨unitOne, fun hsurj ↦ ?_⟩
  obtain ⟨a, ha⟩ := hsurj ⟨unitOne, le_rfl⟩
  have ha_fst : a.1.1.1 = unitOne := congrArg Subtype.val ha
  have ha_ge : unitOne ≤ a.1.1.2 := a.2
  rcases a.1.2 with hlt | ⟨hy0, hx0⟩
  · have hlt' : a.1.1.2 < unitOne := by rwa [ha_fst] at hlt
    exact not_lt_of_ge ha_ge hlt'
  · have h10 : (1 : ℝ) = 0 := (congrArg Subtype.val ha_fst).symm.trans hx0
    norm_num at h10

/-- Consequently, `exampleIMor` does not satisfy the sufficient condition that every upper-fiber
restriction be a descent morphism in `Preord`. -/
theorem exampleIMor_not_all_upperFiber_isDescent :
    ∃ x : Set.Icc (0 : ℝ) 1, ¬ IsDescent (upperFiberMap exampleIMor x) := by
  obtain ⟨x, hx⟩ := exampleIMor_not_all_upperFiber_surjective
  refine ⟨x, fun hDesc ↦ hx fun b ↦ ?_⟩
  obtain ⟨a, _, _, ha, _⟩ :=
    (preord_isDescent_iff (upperFiberMap exampleIMor x)).mp hDesc b b le_rfl
  exact ⟨a, ha⟩

end ExampleI

section ExampleII

/-- Wrapper around `ExampleCarrier` equipped with the custom partial order
`(x, y) ≤ (x', y') ↔ (x, y) = (x', y') ∨ (x ≤ x' ∧ y = 0 ∧ y' = 0)`. -/
@[ext]
structure ExampleIICarrier : Type where
  /-- The underlying pair in `ExampleCarrier`. -/
  val : ExampleCarrier

/-- Partial order on `ExampleIICarrier` given by equality together with `x ≤ x'` along the bottom
slice `y = y' = 0`. -/
instance instPartialOrderExampleIICarrier : PartialOrder ExampleIICarrier where
  le p q := p.val = q.val ∨ (p.val.1.1 ≤ q.val.1.1 ∧ p.val.1.2.1 = 0 ∧ q.val.1.2.1 = 0)
  le_refl _ := Or.inl rfl
  le_trans p q r hpq hqr := by
    rcases hpq with hpq | ⟨h1, hy1, hy2⟩
    · rwa [hpq]
    · rcases hqr with hqr | ⟨h2, _, hy3⟩
      · rw [← hqr]
        exact Or.inr ⟨h1, hy1, hy2⟩
      · exact Or.inr ⟨h1.trans h2, hy1, hy3⟩
  le_antisymm p q hpq hqp := by
    rcases hpq with hpq | ⟨h1, hy1, hy2⟩
    · exact ExampleIICarrier.ext hpq
    · rcases hqp with hqp | ⟨h2, _, _⟩
      · exact ExampleIICarrier.ext hqp.symm
      · apply ExampleIICarrier.ext
        apply Subtype.ext
        exact Prod.ext (le_antisymm h1 h2) (Subtype.ext (hy1.trans hy2.symm))

/-- Explicit characterization of the order on `ExampleIICarrier`. -/
@[simp, grind =]
theorem exampleIICarrier_le_iff (p q : ExampleIICarrier) :
    p ≤ q ↔ p.val = q.val ∨ (p.val.1.1 ≤ q.val.1.1 ∧ p.val.1.2.1 = 0 ∧ q.val.1.2.1 = 0) :=
  Iff.rfl

private def mkIIZeroPair (x : Set.Icc (0 : ℝ) 1) : ExampleIICarrier :=
  ⟨mkZeroPair x⟩

private lemma mkIIZeroPair_le {x y : Set.Icc (0 : ℝ) 1} (h : x ≤ y) :
    mkIIZeroPair x ≤ mkIIZeroPair y :=
  Or.inr ⟨h, rfl, rfl⟩

/-- Object `(A, π₂)` in `LaxCommaPreord (Set.Icc (0 : ℝ) 1)` where `A` carries the custom order
of `ExampleIICarrier`. -/
@[expose] def exampleIIObj : LaxCommaPreord (Set.Icc (0 : ℝ) 1) where
  base := Preord.of ExampleIICarrier
  val :=
    ⟨fun p ↦ p.val.1.2, fun p q hpq ↦ by
      rcases (exampleIICarrier_le_iff p q).mp hpq with h | ⟨_, hp0, hq0⟩
      · exact le_of_eq (congrArg (fun r : ExampleCarrier ↦ r.1.2) h)
      · exact le_of_eq (Subtype.ext (hp0.trans hq0.symm))⟩

/-- Evaluation of `exampleIIObj.val`. -/
@[simp, grind =]
theorem exampleIIObj_val_apply (p : ExampleIICarrier) :
    exampleIIObj.val p = p.val.1.2 :=
  rfl

/-- Morphism `f = π₁ : (A, π₂) ⟶ ([0, 1], id)` in `LaxCommaPreord (Set.Icc (0 : ℝ) 1)` for the
custom order `ExampleIICarrier`. -/
@[expose] def exampleIIMor : exampleIIObj ⟶ unitIntervalIdObj where
  hom := Preord.ofHom
    ⟨fun p ↦ p.val.1.1, fun p q hpq ↦ by
      rcases (exampleIICarrier_le_iff p q).mp hpq with h | ⟨hle, _, _⟩
      · exact le_of_eq (congrArg (fun r : ExampleCarrier ↦ r.1.1) h)
      · exact hle⟩
  le_val p := exampleCarrier_snd_le_fst p.val

/-- Evaluation of `exampleIIMor.hom`. -/
@[simp, grind =]
theorem exampleIIMor_hom_apply (p : ExampleIICarrier) :
    exampleIIMor.hom p = p.val.1.1 :=
  rfl

/-- The underlying monotone map `f = π₁` in Example (II) is an effective descent morphism in
`Preord`. -/
theorem exampleIIMor_isEffectiveDescent_preord : IsEffectiveDescent exampleIIMor.hom := by
  rw [preord_isEffectiveDescent_iff]
  intro x₀ x₁ x₂ h01 h12
  exact ⟨mkIIZeroPair x₀, mkIIZeroPair x₁, mkIIZeroPair x₂,
    mkIIZeroPair_le h01, mkIIZeroPair_le h12, rfl, rfl, rfl⟩

/-- The morphism `f = π₁ : (A, π₂) ⟶ ([0, 1], id)` with the custom order `ExampleIICarrier` is a
pullback-stable regular epimorphism in `LaxCommaPreord (Set.Icc (0 : ℝ) 1)`. -/
theorem exampleIIMor_isStableRegularEpi : IsStableRegularEpi exampleIIMor := by
  rw [laxComma_isStableRegularEpi_iff_of_hasBinaryMeets]
  refine ⟨(preord_isDescent_iff_isStableRegularEpi exampleIIMor.hom).mp
      exampleIIMor_isEffectiveDescent_preord.isDescent, fun b w hw ↦ ?_⟩
  refine ⟨hw, ?_, fun u hub hu ↦ ?_⟩
  · rintro z ⟨a, ha, rfl⟩
    exact localMeet_le_left hw ((exampleIIMor.le_val a).trans_eq (congrArg _ ha))
  · by_contra hnot
    have huw : u < w := lt_of_not_ge hnot
    obtain ⟨y, huy, hyw⟩ := exists_between_unitInterval huw
    have hyb : y < b := lt_of_lt_of_le hyw hw
    let a : ExampleIICarrier := ⟨⟨(b, y), Or.inl hyb⟩⟩
    have ha : exampleIIMor.hom a = b := rfl
    have hy_le_meet :
        y ≤ localMeet hw ((exampleIIMor.le_val a).trans_eq (congrArg _ ha)) :=
      le_localMeet hw ((exampleIIMor.le_val a).trans_eq (congrArg _ ha)) (le_of_lt hyw) le_rfl
    have hy_le_u : y ≤ u :=
      hy_le_meet.trans (hu _ ⟨a, ha, rfl⟩)
    exact not_lt_of_ge hy_le_u huy

/-- The morphism `f = π₁` with the custom order `ExampleIICarrier` is a descent morphism in
`LaxCommaPreord (Set.Icc (0 : ℝ) 1)`. -/
theorem exampleIIMor_isDescent : IsDescent exampleIIMor :=
  (laxComma_isDescent_iff_isStableRegularEpi exampleIIMor).mpr exampleIIMor_isStableRegularEpi

/-- For any `x ∈ (0, 1)` and any comparable pair `a₀ ≤ a₁` in `ExampleIICarrier` lying over
`x ≤ 1`, the weighting `α(a₀)` must be `0`. -/
private lemma exampleII_val_eq_zero_of_le_one {x : Set.Icc (0 : ℝ) 1} (hx1 : x < unitOne)
    {a₀ a₁ : ExampleIICarrier} (hle : a₀ ≤ a₁)
    (h₀ : exampleIIMor.hom a₀ = x) (h₁ : exampleIIMor.hom a₁ = unitOne) :
    exampleIIObj.val a₀ = unitZero := by
  rcases (exampleIICarrier_le_iff a₀ a₁).mp hle with heq | ⟨_, hy0, _⟩
  · have hx_eq : x = unitOne :=
      h₀.symm.trans ((congrArg (fun r : ExampleCarrier ↦ r.1.1) heq).trans h₁)
    exact absurd hx_eq (ne_of_lt hx1)
  · exact Subtype.ext hy0

/-- The morphism `f = π₁` with the custom order `ExampleIICarrier` is not an effective descent
morphism in `LaxCommaPreord (Set.Icc (0 : ℝ) 1)`. -/
theorem exampleIIMor_not_isEffectiveDescent : ¬ IsEffectiveDescent exampleIIMor := by
  intro hf
  have hLub := ((laxComma_isEffectiveDescent_iff_of_locallyCartesianClosed exampleIIMor).mp hf).2
    unitHalf unitOne (by change (1 : ℝ) / 2 ≤ 1; norm_num)
  have h0_le_half : unitZero ≤ unitHalf := by
    change (0 : ℝ) ≤ (1 : ℝ) / 2
    norm_num
  have hhalf_lt_one : unitHalf < unitOne := by
    change (1 : ℝ) / 2 < (1 : ℝ)
    norm_num
  have hhalf_le_zero : unitHalf ≤ unitZero := by
    refine hLub.2.2 unitZero h0_le_half ?_
    rintro z ⟨a₀, a₁, hle, h₀, h₁, rfl⟩
    exact le_of_eq (exampleII_val_eq_zero_of_le_one hhalf_lt_one hle h₀ h₁)
  have hcontra : (1 : ℝ) / 2 ≤ 0 := hhalf_le_zero
  norm_num at hcontra

end ExampleII

end Papers.arxiv_2407_08573
