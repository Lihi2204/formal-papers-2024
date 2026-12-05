module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 9", arXiv:2410.23459 (v1), https://arxiv.org/abs/2410.23459.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Edelstein
public import Papers.arxiv_2410_23459.Preliminaries

/-!
# Digital Contraction Maps, Iterated Images, and Complexity Measure

Formalization of Subsections 3.1–3.6 of Laurence Boxer, *Remarks on Fixed Point Assertions in
Digital Topology, 9*, arXiv:2410.23459v1 (`10-30-24.tex`,
lines 417–691), reusing canonical `PaperLib` carriers:
- `SimpleGraph.DigitalContinuous`, `SimpleGraph.IsDigitalConnected`,
  `SimpleGraph.digitalGridGraph`, `SimpleGraph.AdjOrEq`
- `IsEdelsteinContractive`, `ContractingWith.isEdelsteinContractive`,
  `IsEdelsteinContractive.existsUnique_fixedPt_of_compactSpace`.

## Main declarations

- **Fixed point property (§3.1, `Papers.arxiv_2410_23459`)**: `HasFixedPointProperty`,
  `hasFixedPointProperty_iff_isDigitallyContinuousOn`, `hasFixedPointProperty_iff_encard_eq_one`,
  `hasFixedPointProperty_iff_ncard_eq_one`.
- **Digital contractions & Digital Banach Principle (§3.3)**: `IsDigitalContraction`,
  `isDigitalContraction_iff_exists_contractingWith`, `IsDigitalContraction.existsUnique_fixedPt`,
  `existsUnique_fixedPt_euclidean_of_isDigitalContraction`.
- **Discontinuous contraction counterexample (§3.4)**: `hanCounterexampleX0`,
  `hanCounterexampleX1`, `hanCounterexampleX2`, `hanCounterexampleSet`, `hanCounterexampleMap`,
  `isDigitalConnected_hanCounterexampleSet`, `isDigitalContraction_hanCounterexampleMap`,
  `not_isDigitallyContinuousMap_hanCounterexampleMap`.
- **Iterated images & finite Edelstein collapse (§3.5)**: `powersOfTwoSet`, `halvingContractionMap`,
  `range_iterate_halvingContractionMap`,
  `not_exists_pos_range_iterate_halvingContractionMap_eq_singleton`, `diam_image_lt_of_dist_lt`,
  `existsUnique_fixedPt_and_iterate_image_eq_singleton_of_dist_lt`,
  `exists_pos_range_iterate_eq_singleton_of_dist_lt`,
  `existsUnique_fixedPt_and_iterate_image_eq_singleton_of_isEdelsteinContractive`.
- **Contraction complexity measure (§3.6)**: `contractionComplexitySet`, `contractionComplexity`,
  `one_mem_contractionComplexitySet_of_nontrivial`, `bddAbove_contractionComplexitySet_of_finite`,
  `isGreatest_contractionComplexity_of_finite_nontrivial`,
  `contractionComplexity_hanCounterexampleSet`, `exists_isDigitalIso_contractionComplexity_ne`.

## Source correspondence

- §3.1 (`\label{FPPcharacterize}`): `HasFixedPointProperty`,
  `hasFixedPointProperty_iff_isDigitallyContinuousOn`, `hasFixedPointProperty_iff_encard_eq_one`,
  `hasFixedPointProperty_iff_ncard_eq_one`.
- §3.2 (lines 463–473): prose remark on unused digital surface definitions in the literature.
- §3.3 (`\label{Han-kDC}`, `\label{DBPthm}`): `IsDigitalContraction`,
  `isDigitalContraction_iff_exists_contractingWith`, `IsDigitalContraction.existsUnique_fixedPt`,
  `existsUnique_fixedPt_euclidean_of_isDigitalContraction`.
- §3.4 (`\label{counterHan5.1}`, `\label{BxStExlIneq}`): `hanCounterexampleX0`,
  `hanCounterexampleX1`, `hanCounterexampleX2`, `hanCounterexampleSet`, `hanCounterexampleMap`,
  `dist_hanCounterexample_pt0_pt1`, `dist_hanCounterexample_pt0_pt2`,
  `dist_hanCounterexample_pt1_pt2`, `two_lt_sqrt_five`,
  `digitalGridGraph_hanCounterexample_x0_x2`, `digitalGridGraph_hanCounterexample_x2_x1`,
  `not_digitalGridGraph_hanCounterexample_x0_x1`, `isDigitalConnected_hanCounterexampleSet`,
  `dist_hanCounterexampleMap_le`, `isDigitalContraction_hanCounterexampleMap`,
  `not_isDigitallyContinuousMap_hanCounterexampleMap`.
- §3.5 (`\label{Han(4.1)}`, Example 3.6, `\label{Han(4.1)corrected}`): `powersOfTwoSet`,
  `halvingContractionMap`, `dist_halvingContractionMap_one_pow_lt`,
  `dist_halvingContractionMap_pow_eq`, `isDigitalContraction_halvingContractionMap`,
  `isFixedPt_halvingContractionMap_one`, `range_iterate_halvingContractionMap`,
  `not_exists_pos_range_iterate_halvingContractionMap_eq_singleton`, `diam_image_lt_of_dist_lt`,
  `existsUnique_fixedPt_and_iterate_image_eq_singleton_of_dist_lt`,
  `exists_pos_range_iterate_eq_singleton_of_dist_lt`,
  `existsUnique_fixedPt_and_iterate_image_eq_singleton_of_isEdelsteinContractive`.
- §3.6 (`\label{HanComplexity}`): `contractionComplexitySet`, `contractionComplexity`,
  `one_mem_contractionComplexitySet_of_nontrivial`, `bddAbove_contractionComplexitySet_of_finite`,
  `isGreatest_contractionComplexity_of_finite_nontrivial`,
  `contractionComplexity_hanCounterexampleSet`, `exists_isDigitalIso_contractionComplexity_ne`.

## Formalization notes

- Standing nonemptiness of metric spaces in Subsections 3.1–3.6 is made explicit via
  `[Nonempty X]`.
-/

public section

namespace Papers.arxiv_2410_23459

open Finset
open scoped ENNReal NNReal Topology

/-! ### 1. Fixed Point Property of Digital Images -/

section FixedPointProperty
variable {α : Type*} {κ : SimpleGraph α} {X : Set α}

/-- Fixed point property of `(X, κ)`: every `κ`-continuous `f : X → X` admits a fixed point. -/
@[expose] def HasFixedPointProperty (κ : SimpleGraph α) (X : Set α) : Prop :=
  ∀ f : X → X, (κ.induce X).DigitalContinuous (κ.induce X) f → ∃ x : X, Function.IsFixedPt f x

theorem hasFixedPointProperty_def (κ : SimpleGraph α) (X : Set α) : HasFixedPointProperty κ X =
    (∀ f : X → X, (κ.induce X).DigitalContinuous (κ.induce X) f →
      ∃ x : X, Function.IsFixedPt f x) := rfl

@[simp, grind =] theorem hasFixedPointProperty_iff : HasFixedPointProperty κ X ↔
    ∀ f : X → X, (κ.induce X).DigitalContinuous (κ.induce X) f →
      ∃ x : X, Function.IsFixedPt f x := Iff.rfl

/-- Ambient characterization of `HasFixedPointProperty` via `IsDigitallyContinuousOn`. -/
theorem hasFixedPointProperty_iff_isDigitallyContinuousOn : HasFixedPointProperty κ X ↔
    ∀ g : α → α, IsDigitallyContinuousOn κ X g → ∃ x ∈ X, Function.IsFixedPt g x := by
  refine ⟨fun h g hg ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (hg.1.restrict g X X) hg.2
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  · classical
    let g : α → α := fun a ↦ if ha : a ∈ X then (f ⟨a, ha⟩).1 else a
    have hmaps : Set.MapsTo g X X := fun a ha ↦ by
      simp only [g, ha, ↓reduceDIte, Subtype.coe_prop]
    have hrest : hmaps.restrict g X X = f := by
      ext x; simp only [Set.MapsTo.val_restrict_apply, g, x.2, ↓reduceDIte]
    have hg : IsDigitallyContinuousOn κ X g := ⟨hmaps, by rw [hrest]; exact hf⟩
    obtain ⟨x, hxX, hgx⟩ := h g hg
    change g x = x at hgx
    simp only [g, hxX, ↓reduceDIte] at hgx
    exact ⟨⟨x, hxX⟩, Subtype.ext hgx⟩

private lemma twoValMap_no_fixedPt {a b : α} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) [DecidableEq α]
    (x : X) :
    ¬ Function.IsFixedPt (fun z : X ↦ if z.1 = a then (⟨b, hb⟩ : X) else ⟨a, ha⟩) x := by
  intro hfix
  have hval := congrArg Subtype.val hfix
  dsimp only at hval
  split_ifs at hval with hxa
  · change b = x.1 at hval; exact hab (hxa.symm.trans hval.symm)
  · change a = x.1 at hval; exact hxa hval.symm

private lemma hasFixedPointProperty_iff_exists_eq_singleton :
    HasFixedPointProperty κ X ↔ ∃ a : α, X = {a} := by
  refine ⟨fun hFPP ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ fun _ _ ↦ ⟨⟨a, rfl⟩, Subsingleton.elim _ _⟩⟩
  obtain ⟨x₀, -⟩ :=
    hFPP id (digitalContinuous_induce_iff_adjOrEq.mpr fun _ _ hadj ↦ Or.inl hadj)
  have hsub : X.Subsingleton := by
    by_contra hnot
    have hnt : X.Nontrivial := Set.not_subsingleton_iff.mp hnot
    classical
    by_cases hadj_ex : ∃ a ∈ X, ∃ b ∈ X, κ.Adj a b
    · obtain ⟨a, ha, b, hb, hab_adj⟩ := hadj_ex
      let f : X → X := fun z ↦ if z.1 = a then ⟨b, hb⟩ else ⟨a, ha⟩
      have hf : (κ.induce X).DigitalContinuous (κ.induce X) f := by
        rw [digitalContinuous_induce_iff_adjOrEq]
        intro u v _
        rw [SimpleGraph.adjOrEq_iff]
        by_cases hua : u.1 = a <;> by_cases hva : v.1 = a <;>
          simp only [f, hua, hva, ↓reduceIte]
        exacts [Or.inr trivial, Or.inl hab_adj.symm, Or.inl hab_adj, Or.inr trivial]
      obtain ⟨x, hx⟩ := hFPP f hf
      exact twoValMap_no_fixedPt ha hb (κ.ne_of_adj hab_adj) x hx
    · obtain ⟨a, ha, b, hb, hab⟩ := hnt
      obtain ⟨x, hx⟩ := hFPP (fun z ↦ if z.1 = a then ⟨b, hb⟩ else ⟨a, ha⟩)
        (digitalContinuous_induce_iff_adjOrEq.mpr fun u v huv ↦
          (hadj_ex ⟨u.1, u.2, v.1, v.2, huv⟩).elim)
      exact twoValMap_no_fixedPt ha hb hab x hx
  exact ⟨x₀.1, Set.eq_singleton_iff_unique_mem.mpr ⟨x₀.2, fun _ hy ↦ hsub hy x₀.2⟩⟩

/-- A digital image `(X, κ)` has the fixed point property if and only if `X.encard = 1`. -/
theorem hasFixedPointProperty_iff_encard_eq_one : HasFixedPointProperty κ X ↔ X.encard = 1 :=
  hasFixedPointProperty_iff_exists_eq_singleton.trans Set.encard_eq_one.symm

/-- A digital image `(X, κ)` has the fixed point property if and only if `X.ncard = 1`. -/
theorem hasFixedPointProperty_iff_ncard_eq_one : HasFixedPointProperty κ X ↔ X.ncard = 1 :=
  hasFixedPointProperty_iff_exists_eq_singleton.trans Set.ncard_eq_one.symm

end FixedPointProperty

/-! ### 2. Digital Contractions and the Digital Banach Principle -/

section DigitalContractions

/-- Contraction on a pseudometric space: `∃ γ ∈ [0, 1), ∀ x y, dist (f x) (f y) ≤ γ * dist x y`. -/
@[expose] def IsDigitalContraction {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ γ * dist x y

theorem isDigitalContraction_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsDigitalContraction f =
      (∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ γ * dist x y) := rfl

@[simp, grind =] theorem isDigitalContraction_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsDigitalContraction f ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ γ * dist x y := Iff.rfl

/-- Equivalence between `IsDigitalContraction` and `∃ K : ℝ≥0, ContractingWith K f`. -/
theorem isDigitalContraction_iff_exists_contractingWith {X : Type*} [MetricSpace X] {f : X → X} :
    IsDigitalContraction f ↔ ∃ K : ℝ≥0, ContractingWith K f :=
  ⟨fun ⟨γ, hγ0, hγ1, hle⟩ ↦ ⟨⟨γ, hγ0⟩, NNReal.coe_lt_one.mp hγ1, LipschitzWith.of_dist_le_mul hle⟩,
    fun ⟨K, hK⟩ ↦ ⟨K, K.2, NNReal.coe_lt_one.mpr hK.1, hK.2.dist_le_mul⟩⟩

theorem IsDigitalContraction.dist_lt_of_ne {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsDigitalContraction f) {x y : X} (hne : x ≠ y) : dist (f x) (f y) < dist x y :=
  ((isDigitalContraction_iff_exists_contractingWith.mp hf).choose_spec.isEdelsteinContractive) hne

/-- Every digital contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem IsDigitalContraction.existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {f : X → X} (hf : IsDigitalContraction f) : ∃! x : X, Function.IsFixedPt f x := by
  obtain ⟨K, hK⟩ := isDigitalContraction_iff_exists_contractingWith.mp hf
  exact ⟨hK.fixedPoint f, hK.fixedPoint_isFixedPt, fun _ hy ↦ hK.fixedPoint_unique hy⟩

/-- Unique fixed point of any digital contraction on a nonempty Euclidean digital metric space. -/
theorem existsUnique_fixedPt_euclidean_of_isDigitalContraction {n : ℕ}
    {X : Set (Fin n → ℤ)} (hX : X.Nonempty) {f : X → X}
    (hf : @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f) :
    ∃! x : X, Function.IsFixedPt f x :=
  @IsDigitalContraction.existsUnique_fixedPt X (euclideanMetricSpace X)
    (@completeSpace_of_isUniformlyDiscreteSpace X (euclideanMetricSpace X)
      (isUniformlyDiscreteSpace_euclideanMetricSpace X)) hX.to_subtype f hf

/-- Euclidean specialization of `IsDigitalContraction` via `toEuclidean`. -/
theorem isDigitalContraction_euclidean_iff {n : ℕ} {X : Set (Fin n → ℤ)} {f : X → X} :
    @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
        ∀ x y : X, dist (toEuclidean (f x).1) (toEuclidean (f y).1) ≤
          γ * dist (toEuclidean x.1) (toEuclidean y.1) := by
  simp only [@isDigitalContraction_iff X (euclideanMetricSpace X).toPseudoMetricSpace,
    euclideanMetricSpace_dist_toEuclidean]

/-- Every Euclidean digital contraction strictly decreases positive distances between distinct
points in `X`. -/
theorem dist_toEuclidean_lt_of_isDigitalContraction {n : ℕ} {X : Set (Fin n → ℤ)} {f : X → X}
    (hf : @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f)
    {x y : X} (hne : x ≠ y) :
    dist (toEuclidean (f x).1) (toEuclidean (f y).1) <
      dist (toEuclidean x.1) (toEuclidean y.1) := by
  obtain ⟨γ, -, hγ1, hle⟩ := isDigitalContraction_euclidean_iff.mp hf
  have hpos := dist_pos.mpr (toEuclidean_inj.not.mpr (Subtype.coe_ne_coe.mpr hne))
  exact (hle x y).trans_lt (by nlinarith)

end DigitalContractions

/-! ### 3. Counterexample to Digital Continuity of Digital Contractions -/

section DiscontinuousContractionCounterexample

/-- First vertex `(0, 0, 0, 0, 0)` of the three-point counterexample in `ℤ^5`. -/
@[expose] def hanCounterexampleX0 : Fin 5 → ℤ := ![0, 0, 0, 0, 0]
theorem hanCounterexampleX0_def : hanCounterexampleX0 = ![0, 0, 0, 0, 0] := rfl

/-- Second vertex `(2, 0, 0, 0, 0)` of the three-point counterexample in `ℤ^5`. -/
@[expose] def hanCounterexampleX1 : Fin 5 → ℤ := ![2, 0, 0, 0, 0]
theorem hanCounterexampleX1_def : hanCounterexampleX1 = ![2, 0, 0, 0, 0] := rfl

/-- Third vertex `(1, 1, 1, 1, 1)` of the three-point counterexample in `ℤ^5`. -/
@[expose] def hanCounterexampleX2 : Fin 5 → ℤ := ![1, 1, 1, 1, 1]
theorem hanCounterexampleX2_def : hanCounterexampleX2 = ![1, 1, 1, 1, 1] := rfl

/-- Three-point digital image `{x_0, x_1, x_2} ⊆ Fin 5 → ℤ` carrying a discontinuous contraction. -/
@[expose] def hanCounterexampleSet : Set (Fin 5 → ℤ) :=
  {hanCounterexampleX0, hanCounterexampleX1, hanCounterexampleX2}

theorem hanCounterexampleSet_def : hanCounterexampleSet =
    {hanCounterexampleX0, hanCounterexampleX1, hanCounterexampleX2} := rfl

@[simp, grind =] theorem mem_hanCounterexampleSet_iff {x : Fin 5 → ℤ} : x ∈ hanCounterexampleSet ↔
    x = hanCounterexampleX0 ∨ x = hanCounterexampleX1 ∨ x = hanCounterexampleX2 := Iff.rfl

/-- Subtype element `x_0` in `hanCounterexampleSet`. -/
@[expose] def hanPt0 : hanCounterexampleSet := ⟨hanCounterexampleX0, Or.inl rfl⟩
theorem hanPt0_def : hanPt0 = ⟨hanCounterexampleX0, Or.inl rfl⟩ := rfl
@[simp, grind =] theorem coe_hanPt0 : (hanPt0 : Fin 5 → ℤ) = hanCounterexampleX0 := rfl

/-- Subtype element `x_1` in `hanCounterexampleSet`. -/
@[expose] def hanPt1 : hanCounterexampleSet := ⟨hanCounterexampleX1, Or.inr (Or.inl rfl)⟩
theorem hanPt1_def : hanPt1 = ⟨hanCounterexampleX1, Or.inr (Or.inl rfl)⟩ := rfl
@[simp, grind =] theorem coe_hanPt1 : (hanPt1 : Fin 5 → ℤ) = hanCounterexampleX1 := rfl

/-- Subtype element `x_2` in `hanCounterexampleSet`. -/
@[expose] def hanPt2 : hanCounterexampleSet := ⟨hanCounterexampleX2, Or.inr (Or.inr rfl)⟩
theorem hanPt2_def : hanPt2 = ⟨hanCounterexampleX2, Or.inr (Or.inr rfl)⟩ := rfl
@[simp, grind =] theorem coe_hanPt2 : (hanPt2 : Fin 5 → ℤ) = hanCounterexampleX2 := rfl

theorem hanCounterexampleX0_ne_X1 : hanCounterexampleX0 ≠ hanCounterexampleX1 := by decide
theorem hanCounterexampleX0_ne_X2 : hanCounterexampleX0 ≠ hanCounterexampleX2 := by decide
theorem hanCounterexampleX1_ne_X2 : hanCounterexampleX1 ≠ hanCounterexampleX2 := by decide

theorem hanPt_cases (a : hanCounterexampleSet) : a = hanPt0 ∨ a = hanPt1 ∨ a = hanPt2 := by
  rcases a with ⟨_, rfl | rfl | rfl⟩; exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

private def hanFinset : Finset (Fin 5 → ℤ) :=
  {hanCounterexampleX0, hanCounterexampleX1, hanCounterexampleX2}

private lemma coe_hanFinset : (hanFinset : Set (Fin 5 → ℤ)) = hanCounterexampleSet := by
  ext x; simp only [hanFinset, hanCounterexampleSet_def, coe_insert, coe_singleton]

/-- `hanCounterexampleSet` is finite. -/
theorem finite_hanCounterexampleSet : hanCounterexampleSet.Finite :=
  coe_hanFinset ▸ hanFinset.finite_toSet

/-- `hanCounterexampleSet` is nonempty. -/
theorem hanCounterexampleSet_nonempty : hanCounterexampleSet.Nonempty :=
  ⟨hanCounterexampleX0, Or.inl rfl⟩

/-- `hanCounterexampleSet` has cardinality `3`. -/
theorem ncard_hanCounterexampleSet : hanCounterexampleSet.ncard = 3 := by
  rw [← coe_hanFinset, Set.ncard_coe_finset]; decide

/-- Self-map on `hanCounterexampleSet` sending `x_0 ↦ x_0`, `x_1 ↦ x_0`, and `x_2 ↦ x_1`. -/
@[expose] def hanCounterexampleMap (x : hanCounterexampleSet) : hanCounterexampleSet :=
  if x.1 = hanCounterexampleX2 then hanPt1 else hanPt0

theorem hanCounterexampleMap_def (x : hanCounterexampleSet) :
    hanCounterexampleMap x = if x.1 = hanCounterexampleX2 then hanPt1 else hanPt0 := rfl

@[simp, grind =] theorem hanCounterexampleMap_pt0 :
    hanCounterexampleMap hanPt0 = hanPt0 := by decide

@[simp, grind =] theorem hanCounterexampleMap_pt1 :
    hanCounterexampleMap hanPt1 = hanPt0 := by decide

@[simp, grind =] theorem hanCounterexampleMap_pt2 :
    hanCounterexampleMap hanPt2 = hanPt1 := by decide

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- In `ℤ^5`, `hanCounterexampleX0` and `hanCounterexampleX2` are `c_5`-adjacent. -/
theorem digitalGridGraph_hanCounterexample_x0_x2 :
    (SimpleGraph.digitalGridGraph 5 5).Adj hanCounterexampleX0 hanCounterexampleX2 := by
  rw [digitalGridGraph_self_adj_iff]
  exact ⟨by decide, fun j ↦ by fin_cases j <;> decide⟩

/-- In `ℤ^5`, `hanCounterexampleX2` and `hanCounterexampleX1` are `c_5`-adjacent. -/
theorem digitalGridGraph_hanCounterexample_x2_x1 :
    (SimpleGraph.digitalGridGraph 5 5).Adj hanCounterexampleX2 hanCounterexampleX1 := by
  rw [digitalGridGraph_self_adj_iff]
  exact ⟨by decide, fun j ↦ by fin_cases j <;> decide⟩

/-- In `ℤ^5`, `hanCounterexampleX0` and `hanCounterexampleX1` are not `c_5`-adjacent. -/
theorem not_digitalGridGraph_hanCounterexample_x0_x1 :
    ¬ (SimpleGraph.digitalGridGraph 5 5).Adj hanCounterexampleX0 hanCounterexampleX1 := by
  rw [digitalGridGraph_self_adj_iff]
  rintro ⟨_, h⟩
  have := h 0
  revert this
  decide

/-- Euclidean distance between `hanPt0` and `hanPt1` is `2`. -/
theorem dist_hanCounterexample_pt0_pt1 :
    @Dist.dist _ (euclideanMetricSpace hanCounterexampleSet).toDist hanPt0 hanPt1 = 2 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_five]
  simp only [coe_hanPt0, coe_hanPt1, hanCounterexampleX0_def, hanCounterexampleX1_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  rw [show ((0 : ℤ) : ℝ) - (2 : ℤ) = -2 by norm_num]
  simp

/-- Euclidean distance between `hanPt0` and `hanPt2` is `√5`. -/
theorem dist_hanCounterexample_pt0_pt2 :
    @Dist.dist _ (euclideanMetricSpace hanCounterexampleSet).toDist hanPt0 hanPt2 =
      Real.sqrt 5 := by
  have hcard : #{i : Fin 5 | |hanCounterexampleX0 i - hanCounterexampleX2 i| = 1} = 5 := by decide
  rw [dist_euclideanMetricSpace_eq_sqrt_of_digitalGridGraph
      digitalGridGraph_hanCounterexample_x0_x2, coe_hanPt0, coe_hanPt2, hcard]
  norm_num

/-- Euclidean distance between `hanPt1` and `hanPt2` is `√5`. -/
theorem dist_hanCounterexample_pt1_pt2 :
    @Dist.dist _ (euclideanMetricSpace hanCounterexampleSet).toDist hanPt1 hanPt2 =
      Real.sqrt 5 := by
  have hcard : #{i : Fin 5 | |hanCounterexampleX1 i - hanCounterexampleX2 i| = 1} = 5 := by decide
  rw [dist_euclideanMetricSpace_eq_sqrt_of_digitalGridGraph
      digitalGridGraph_hanCounterexample_x2_x1.symm, coe_hanPt1, coe_hanPt2, hcard]
  norm_num

private lemma dist_han_01 : dist (toEuclidean hanCounterexampleX0)
    (toEuclidean hanCounterexampleX1) = 2 := by
  simpa [euclideanMetricSpace_dist_toEuclidean] using dist_hanCounterexample_pt0_pt1

private lemma dist_han_02 : dist (toEuclidean hanCounterexampleX0)
    (toEuclidean hanCounterexampleX2) = Real.sqrt 5 := by
  simpa [euclideanMetricSpace_dist_toEuclidean] using dist_hanCounterexample_pt0_pt2

private lemma dist_han_12 : dist (toEuclidean hanCounterexampleX1)
    (toEuclidean hanCounterexampleX2) = Real.sqrt 5 := by
  simpa [euclideanMetricSpace_dist_toEuclidean] using dist_hanCounterexample_pt1_pt2

/-- Strict inequality `2 < √5` comparing the distances in `hanCounterexampleSet`. -/
theorem two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  rw [← sqrt_four_eq_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The three-point digital image `hanCounterexampleSet` is `c_5`-connected. -/
theorem isDigitalConnected_hanCounterexampleSet :
    ((SimpleGraph.digitalGridGraph 5 5).induce hanCounterexampleSet).IsDigitalConnected := by
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  have hreach : ∀ u : hanCounterexampleSet,
      ((SimpleGraph.digitalGridGraph 5 5).induce hanCounterexampleSet).Reachable u hanPt2 :=
    fun u ↦ by
      rcases hanPt_cases u with rfl | rfl | rfl
      exacts [SimpleGraph.Adj.reachable digitalGridGraph_hanCounterexample_x0_x2,
        SimpleGraph.Adj.reachable digitalGridGraph_hanCounterexample_x2_x1.symm,
        SimpleGraph.Reachable.refl _]
  exact fun u v ↦ (hreach u).trans (hreach v).symm

/-- Euclidean Lipschitz contraction bound with constant `2 / √5` for `hanCounterexampleMap`. -/
theorem dist_hanCounterexampleMap_le (a b : hanCounterexampleSet) :
    @Dist.dist _ (euclideanMetricSpace hanCounterexampleSet).toDist
      (hanCounterexampleMap a) (hanCounterexampleMap b) ≤
      (2 / Real.sqrt 5) * @Dist.dist _ (euclideanMetricSpace hanCounterexampleSet).toDist a b := by
  have hmul : (2 / Real.sqrt 5) * Real.sqrt 5 = 2 :=
    div_mul_cancel₀ 2 (by positivity : (0 : ℝ) < Real.sqrt 5).ne'
  rw [euclideanMetricSpace_dist_toEuclidean, euclideanMetricSpace_dist_toEuclidean]
  rcases hanPt_cases a with rfl | rfl | rfl <;> rcases hanPt_cases b with rfl | rfl | rfl <;>
    simp only [hanCounterexampleMap_pt0, hanCounterexampleMap_pt1, hanCounterexampleMap_pt2,
      coe_hanPt0, coe_hanPt1, coe_hanPt2, dist_self]
  exacts [(by linarith), (by positivity), (by rw [dist_han_01, dist_han_02, hmul]),
    (by positivity), (by linarith), (by rw [dist_han_01, dist_han_12, hmul]),
    (by rw [dist_comm (toEuclidean hanCounterexampleX1),
      dist_comm (toEuclidean hanCounterexampleX2), dist_han_01, dist_han_02, hmul]),
    (by rw [dist_comm (toEuclidean hanCounterexampleX1),
      dist_comm (toEuclidean hanCounterexampleX2), dist_han_01, dist_han_12, hmul]), (by linarith)]

/-- The map `hanCounterexampleMap` is a Euclidean digital contraction on `hanCounterexampleSet`. -/
theorem isDigitalContraction_hanCounterexampleMap : @IsDigitalContraction hanCounterexampleSet
    (euclideanMetricSpace hanCounterexampleSet).toPseudoMetricSpace hanCounterexampleMap :=
  ⟨2 / Real.sqrt 5, by positivity, (div_lt_one (by positivity)).mpr two_lt_sqrt_five,
    dist_hanCounterexampleMap_le⟩

/-- The Euclidean digital contraction `hanCounterexampleMap` is not `c_5`-continuous. -/
theorem not_isDigitallyContinuousMap_hanCounterexampleMap :
    ¬ ((SimpleGraph.digitalGridGraph 5 5).induce hanCounterexampleSet).DigitalContinuous
        ((SimpleGraph.digitalGridGraph 5 5).induce hanCounterexampleSet) hanCounterexampleMap := by
  rw [digitalContinuous_induce_iff_adjOrEq]
  intro h
  have hadj_eq := h hanPt0 hanPt2 digitalGridGraph_hanCounterexample_x0_x2
  rw [hanCounterexampleMap_pt0, hanCounterexampleMap_pt2, coe_hanPt0, coe_hanPt1,
    SimpleGraph.adjOrEq_iff] at hadj_eq
  exact hadj_eq.elim not_digitalGridGraph_hanCounterexample_x0_x1 hanCounterexampleX0_ne_X1

end DiscontinuousContractionCounterexample

/-! ### 4. Iterated Images of Contractions and Finite Edelstein Contractions -/

section IteratedImages

/-- Infinite one-dimensional digital image `{2^n : n ∈ ℕ} ⊆ Fin 1 → ℤ`. -/
@[expose] def powersOfTwoSet : Set (Fin 1 → ℤ) :=
  Set.range (fun n : ℕ ↦ fun _ : Fin 1 ↦ (2 ^ n : ℤ))

theorem powersOfTwoSet_def :
    powersOfTwoSet = Set.range (fun n : ℕ ↦ fun _ : Fin 1 ↦ (2 ^ n : ℤ)) := rfl

/-- The `n`-th power-of-two point `(2^n)` inside `powersOfTwoSet`. -/
@[expose] def powTwoPt (n : ℕ) : powersOfTwoSet := ⟨fun _ ↦ (2 ^ n : ℤ), ⟨n, rfl⟩⟩

theorem powTwoPt_def (n : ℕ) : powTwoPt n = ⟨fun _ ↦ (2 ^ n : ℤ), ⟨n, rfl⟩⟩ := rfl

@[simp, grind =] theorem coe_powTwoPt_apply (n : ℕ) (i : Fin 1) :
    (powTwoPt n : Fin 1 → ℤ) i = (2 ^ n : ℤ) := rfl

private lemma powTwoPt_surjective : Function.Surjective powTwoPt :=
  fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩

/-- Halving contraction map on `powersOfTwoSet`: sends `1 ↦ 1` and `2^(n+1) ↦ 2^n`. -/
@[expose] def halvingContractionMap (x : powersOfTwoSet) : powersOfTwoSet :=
  if h : x.1 0 = 1 then powTwoPt 0 else ⟨fun _ ↦ x.1 0 / 2, by
    obtain ⟨n, hn⟩ := x.2
    rcases n with _ | k
    · exact (h (congrFun hn 0).symm).elim
    · exact ⟨k, funext fun _ ↦ by
        rw [← hn]; dsimp only; rw [pow_succ', Int.mul_ediv_cancel_left _ (by norm_num)]⟩⟩

theorem halvingContractionMap_def (x : powersOfTwoSet) : (halvingContractionMap x : Fin 1 → ℤ) =
    if x.1 0 = 1 then fun _ ↦ 1 else fun _ ↦ x.1 0 / 2 := by
  unfold halvingContractionMap; split_ifs <;> rfl

@[simp, grind =] theorem halvingContractionMap_zero :
    halvingContractionMap (powTwoPt 0) = powTwoPt 0 := rfl

@[simp, grind =] theorem halvingContractionMap_succ (n : ℕ) :
    halvingContractionMap (powTwoPt (n + 1)) = powTwoPt n := by
  have hpos : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hne : ((2 : ℤ) ^ (n + 1)) ≠ 1 := by rw [pow_succ']; omega
  ext i
  rw [halvingContractionMap_def]
  simp only [coe_powTwoPt_apply, hne, ↓reduceIte]
  rw [pow_succ', Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma dist_powTwoPt_of_le {m n : ℕ} (hmn : m ≤ n) :
    @Dist.dist _ (euclideanMetricSpace powersOfTwoSet).toDist (powTwoPt m) (powTwoPt n) =
      (2 : ℝ) ^ n - (2 : ℝ) ^ m := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_one, coe_powTwoPt_apply, coe_powTwoPt_apply,
    Real.sqrt_sq_eq_abs]
  push_cast
  rw [abs_sub_comm, abs_of_nonneg]
  exact sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) hmn)

/-- For `n > 0`, `dist (f 1) (f (2^n)) < (1 / 2) * dist 1 (2^n)` under `halvingContractionMap`. -/
theorem dist_halvingContractionMap_one_pow_lt {n : ℕ} (hn : 0 < n) :
    @Dist.dist _ (euclideanMetricSpace powersOfTwoSet).toDist
      (halvingContractionMap (powTwoPt 0)) (halvingContractionMap (powTwoPt n)) < (1 / 2 : ℝ) *
        @Dist.dist _ (euclideanMetricSpace powersOfTwoSet).toDist (powTwoPt 0) (powTwoPt n) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩
  rw [halvingContractionMap_zero, halvingContractionMap_succ, dist_powTwoPt_of_le (Nat.zero_le k),
    dist_powTwoPt_of_le (Nat.zero_le (k + 1)), pow_zero, pow_succ']
  linarith

/-- For `1 ≤ m ≤ n`, `dist (f (2^m)) (f (2^n)) = (1 / 2) * dist (2^m) (2^n)`. -/
theorem dist_halvingContractionMap_pow_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    @Dist.dist _ (euclideanMetricSpace powersOfTwoSet).toDist
      (halvingContractionMap (powTwoPt m)) (halvingContractionMap (powTwoPt n)) = (1 / 2 : ℝ) *
        @Dist.dist _ (euclideanMetricSpace powersOfTwoSet).toDist (powTwoPt m) (powTwoPt n) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨a, rfl⟩
  rcases Nat.exists_eq_add_of_le' (le_trans hm hmn) with ⟨b, rfl⟩
  rw [halvingContractionMap_succ, halvingContractionMap_succ, dist_powTwoPt_of_le (by omega),
    dist_powTwoPt_of_le hmn, pow_succ', pow_succ']
  ring

/-- The map `halvingContractionMap` is a Euclidean digital contraction on `powersOfTwoSet`. -/
theorem isDigitalContraction_halvingContractionMap : @IsDigitalContraction powersOfTwoSet
    (euclideanMetricSpace powersOfTwoSet).toPseudoMetricSpace halvingContractionMap := by
  rw [isDigitalContraction_euclidean_iff]
  have hle : ∀ m n : ℕ, m ≤ n → dist (toEuclidean (halvingContractionMap (powTwoPt m)).1)
      (toEuclidean (halvingContractionMap (powTwoPt n)).1) ≤
      (1 / 2 : ℝ) * dist (toEuclidean (powTwoPt m).1) (toEuclidean (powTwoPt n).1) :=
    fun m n hmn ↦ by
      rw [← euclideanMetricSpace_dist_toEuclidean, ← euclideanMetricSpace_dist_toEuclidean]
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · rcases eq_or_lt_of_le hmn with rfl | hn_pos
        · rw [halvingContractionMap_zero, dist_powTwoPt_of_le le_rfl]; norm_num
        · exact (dist_halvingContractionMap_one_pow_lt hn_pos).le
      · exact (dist_halvingContractionMap_pow_eq hm_pos hmn).le
  refine ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ ?_⟩
  obtain ⟨m, rfl⟩ := powTwoPt_surjective x
  obtain ⟨n, rfl⟩ := powTwoPt_surjective y
  rcases le_total m n with hmn | hnm
  · exact hle m n hmn
  · rw [dist_comm (toEuclidean (halvingContractionMap (powTwoPt m)).1),
      dist_comm (toEuclidean (powTwoPt m).1)]
    exact hle n m hnm

/-- The point `1 = powTwoPt 0` is a fixed point of `halvingContractionMap`. -/
theorem isFixedPt_halvingContractionMap_one :
    Function.IsFixedPt halvingContractionMap (powTwoPt 0) := rfl

private lemma iterate_halvingContractionMap_add (k n : ℕ) :
    halvingContractionMap^[k] (powTwoPt (n + k)) = powTwoPt n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show n + (k + 1) = (n + k) + 1 by omega, Function.iterate_succ_apply,
      halvingContractionMap_succ, ih]

/-- Every iterate `halvingContractionMap^[n]` has full range `Set.univ` on `powersOfTwoSet`. -/
theorem range_iterate_halvingContractionMap (n : ℕ) :
    Set.range (halvingContractionMap^[n]) = Set.univ := by
  ext y
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨m, rfl⟩ := powTwoPt_surjective y
  exact ⟨powTwoPt (m + n), iterate_halvingContractionMap_add n m⟩

/-- No positive iterate of `halvingContractionMap` collapses `powersOfTwoSet` to `{powTwoPt 0}`. -/
theorem not_exists_pos_range_iterate_halvingContractionMap_eq_singleton :
    ¬ ∃ n : ℕ, 0 < n ∧ Set.range (halvingContractionMap^[n]) = {powTwoPt 0} := by
  rintro ⟨n, -, hn⟩
  rw [range_iterate_halvingContractionMap] at hn
  have hmem : powTwoPt 1 ∈ ({powTwoPt 0} : Set powersOfTwoSet) := hn ▸ Set.mem_univ _
  have heq : (2 : ℤ) = 1 :=
    congrArg (fun z : powersOfTwoSet ↦ z.1 0) (Set.mem_singleton_iff.mp hmem)
  omega

theorem exists_ne_of_one_lt_ncard {α : Type*} {S : Set α} (hfin : S.Finite)
    (hcard : 1 < S.ncard) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  have h1 : (1 : ℕ∞) < S.encard := by rw [← hfin.cast_ncard_eq]; exact_mod_cast hcard
  obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp h1
  exact ⟨a, ha, b, hb, hab⟩

private lemma range_iterate_succ {α : Type*} (f : α → α) (k : ℕ) :
    Set.range (f^[k + 1]) = f '' Set.range (f^[k]) := by
  ext z
  simp only [Set.mem_range, Set.mem_image, Function.iterate_succ_apply']
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨f^[k] x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hz⟩ ↦ ⟨x, hz⟩⟩

theorem range_iterate_antitone {α : Type*} (f : α → α) {i j : ℕ} (hij : i ≤ j) :
    Set.range (f^[j]) ⊆ Set.range (f^[i]) := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => rintro _ ⟨x, hx⟩; exact ih ⟨f x, (Function.iterate_succ_apply f _ x).symm.trans hx⟩

/-- Strict diameter decrease `Metric.diam (f '' S) < Metric.diam S` when `1 < S.ncard`. -/
theorem diam_image_lt_of_dist_lt {X : Type*} [MetricSpace X] {S : Set X} (hfin : S.Finite)
    {f : X → X} (hf : ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) (hcard : 1 < S.ncard) :
    Metric.diam (f '' S) < Metric.diam S := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_of_one_lt_ncard hfin hcard
  have hne : S.Nonempty := ⟨a, ha⟩
  have hgreat := isGreatest_dist_diam_of_finite hfin hne
  have hdiam_pos : 0 < Metric.diam S :=
    (dist_pos.mpr hab).trans_le (hgreat.2 ⟨(a, b), ⟨ha, hb⟩, rfl⟩)
  obtain ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, hdiam_img⟩ :=
    exists_mem_dist_eq_diam_of_finite (hfin.image f) (hne.image f)
  rw [hdiam_img]
  by_cases hxy : x = y
  · subst hxy; simpa using hdiam_pos
  · exact (hf x y hxy).trans_le (hgreat.2 ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

theorem ncard_range_iterate_add_le {X : Type*} [MetricSpace X] [Finite X] {f : X → X}
    (hf : ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) {m : ℕ}
    (hgt : 1 < (Set.range (f^[m])).ncard) : (Set.range (f^[m])).ncard + m ≤ Nat.card X := by
  have hstep : ∀ k < m, (Set.range (f^[k + 1])).ncard < (Set.range (f^[k])).ncard := fun k hk ↦ by
    have hk1 : 1 < (Set.range (f^[k])).ncard :=
      hgt.trans_le (Set.ncard_le_ncard (range_iterate_antitone f (by omega)) (Set.toFinite _))
    have hdiam : Metric.diam (Set.range (f^[k + 1])) < Metric.diam (Set.range (f^[k])) := by
      rw [range_iterate_succ]; exact diam_image_lt_of_dist_lt (Set.toFinite _) hf hk1
    exact Set.ncard_lt_ncard ((range_iterate_antitone f (Nat.le_succ k)).ssubset_of_ne
      fun heq ↦ hdiam.ne (congrArg Metric.diam heq)) (Set.toFinite _)
  have hind : ∀ k ≤ m, (Set.range (f^[k])).ncard + k ≤ Nat.card X := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih => have := hstep k (by omega); have := ih (by omega); omega
  exact hind m le_rfl

/-- On a finite nonempty metric space `X`, any `f : X → X` strictly shrinking distances between
distinct points has a unique fixed point `x'` and some `n > 0` with
`(f^[n]) '' Set.univ = {x'}`. -/
theorem existsUnique_fixedPt_and_iterate_image_eq_singleton_of_dist_lt {X : Type*} [MetricSpace X]
    [Finite X] [Nonempty X] {f : X → X} (hf : ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) :
    (∃! x' : X, Function.IsFixedPt f x') ∧
      ∃ x' : X, Function.IsFixedPt f x' ∧ ∃ n : ℕ, 0 < n ∧ (f^[n]) '' Set.univ = {x'} := by
  have hexu : ∃! x' : X, Function.IsFixedPt f x' :=
    (isEdelsteinContractive_iff.mpr fun _ _ hxy ↦ hf _ _ hxy).existsUnique_fixedPt_of_compactSpace
  let x' : X := hexu.choose
  have hx' : Function.IsFixedPt f x' := hexu.choose_spec.1
  refine ⟨hexu, x', hx', Nat.card X, Nat.card_pos, ?_⟩
  have hle1 : (Set.range (f^[Nat.card X])).ncard ≤ 1 := by
    by_contra hgt; push Not at hgt; have := ncard_range_iterate_add_le hf hgt; omega
  rw [Set.image_univ]
  ext y
  refine ⟨fun hy ↦ Set.mem_singleton_iff.mpr ?_,
    fun hy ↦ Set.mem_singleton_iff.mp hy ▸ ⟨x', hx'.iterate (Nat.card X)⟩⟩
  by_contra hyx
  have hsub : ({y, x'} : Set X) ⊆ Set.range (f^[Nat.card X]) := by
    rintro z (rfl | rfl) <;> [exact hy; exact ⟨x', hx'.iterate (Nat.card X)⟩]
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hyx] at h2
  omega

/-- Range formulation of finite contractive collapse: `∃ n > 0, Set.range (f^[n]) = {x'}`. -/
theorem exists_pos_range_iterate_eq_singleton_of_dist_lt {X : Type*} [MetricSpace X] [Finite X]
    [Nonempty X] {f : X → X} (hf : ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃ x' : X, Function.IsFixedPt f x' ∧ ∃ n : ℕ, 0 < n ∧ Set.range (f^[n]) = {x'} := by
  obtain ⟨-, x', hx', n, hn, himg⟩ :=
    existsUnique_fixedPt_and_iterate_image_eq_singleton_of_dist_lt hf
  exact ⟨x', hx', n, hn, by rwa [Set.image_univ] at himg⟩

/-- Finite-space specialization for `IsEdelsteinContractive` self-maps. -/
theorem existsUnique_fixedPt_and_iterate_image_eq_singleton_of_isEdelsteinContractive
    {X : Type*} [MetricSpace X] [Finite X] [Nonempty X] {f : X → X}
    (hf : IsEdelsteinContractive f) : (∃! x' : X, Function.IsFixedPt f x') ∧
      ∃ x' : X, Function.IsFixedPt f x' ∧ ∃ n : ℕ, 0 < n ∧ (f^[n]) '' Set.univ = {x'} :=
  existsUnique_fixedPt_and_iterate_image_eq_singleton_of_dist_lt fun _ _ hxy ↦ hf.dist_lt hxy

end IteratedImages

/-! ### 5. Contraction Complexity Measure and Non-Invariance -/

section ContractionComplexity

/-- Set of positive `m` for which some Euclidean digital contraction `f : X → X` satisfies
`1 < (Set.range (f^[m - 1])).encard` and `(Set.range (f^[m])).encard = 1`. -/
@[expose] def contractionComplexitySet (n : ℕ) (X : Set (Fin n → ℤ)) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∃ f : X → X,
    @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f ∧
    1 < (Set.range (f^[m - 1])).encard ∧ (Set.range (f^[m])).encard = 1}

theorem contractionComplexitySet_def (n : ℕ) (X : Set (Fin n → ℤ)) :
    contractionComplexitySet n X = {m : ℕ | 0 < m ∧ ∃ f : X → X,
      @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f ∧
      1 < (Set.range (f^[m - 1])).encard ∧ (Set.range (f^[m])).encard = 1} := rfl

@[simp, grind =] theorem mem_contractionComplexitySet_iff {n : ℕ}
    {X : Set (Fin n → ℤ)} {m : ℕ} : m ∈ contractionComplexitySet n X ↔ 0 < m ∧ ∃ f : X → X,
      @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f ∧
      1 < (Set.range (f^[m - 1])).encard ∧ (Set.range (f^[m])).encard = 1 := Iff.rfl

/-- Contraction complexity measure $C^\sharp(X, \kappa)$, defined via `sSup`. -/
@[expose] noncomputable def contractionComplexity (n : ℕ) (X : Set (Fin n → ℤ)) : ℕ :=
  sSup (contractionComplexitySet n X)

theorem contractionComplexity_def (n : ℕ) (X : Set (Fin n → ℤ)) :
    contractionComplexity n X = sSup (contractionComplexitySet n X) := rfl

/-- Every nontrivial digital image `X ⊆ Fin n → ℤ` satisfies
`1 ∈ contractionComplexitySet n X`. -/
theorem one_mem_contractionComplexitySet_of_nontrivial {n : ℕ} {X : Set (Fin n → ℤ)}
    (hX : X.Nontrivial) : 1 ∈ contractionComplexitySet n X := by
  obtain ⟨a, ha, b, hb, hab⟩ := hX
  refine ⟨Nat.one_pos, fun _ ↦ ⟨a, ha⟩, isDigitalContraction_euclidean_iff.mpr
    ⟨0, le_rfl, zero_lt_one, fun _ _ ↦ by simp⟩, ?_, ?_⟩
  · simp only [Nat.sub_self, Function.iterate_zero, Set.range_id]
    exact Set.one_lt_encard_iff.mpr ⟨⟨a, ha⟩, ⟨b, hb⟩, trivial, trivial, Subtype.coe_ne_coe.mp hab⟩
  · simp only [Function.iterate_one]
    have hrng : Set.range (fun _ : X ↦ (⟨a, ha⟩ : X)) = {⟨a, ha⟩} := by
      ext z; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hz⟩ ↦ hz.symm, fun hz ↦ ⟨⟨a, ha⟩, hz.symm⟩⟩
    rw [hrng, Set.encard_singleton]

theorem le_ncard_sub_one_of_mem_contractionComplexitySet {n : ℕ}
    {X : Set (Fin n → ℤ)} (hfin : X.Finite) {m : ℕ} (hm : m ∈ contractionComplexitySet n X) :
    m ≤ X.ncard - 1 := by
  obtain ⟨hm_pos, f, hf, hgt, -⟩ := hm
  have hfinX : Finite X := hfin.to_subtype
  rw [← Set.Finite.cast_ncard_eq (Set.toFinite (Set.range (f^[m - 1])))] at hgt
  have h1_nc : 1 < (Set.range (f^[m - 1])).ncard := by exact_mod_cast hgt
  have hbound := @ncard_range_iterate_add_le X (euclideanMetricSpace X) hfinX f
    (fun _ _ hne ↦ @IsDigitalContraction.dist_lt_of_ne X (euclideanMetricSpace X) f hf _ _ hne)
    (m - 1) h1_nc
  rw [Nat.card_coe_set_eq X] at hbound
  omega

/-- For any finite digital image `X`, `contractionComplexitySet n X` is bounded above. -/
theorem bddAbove_contractionComplexitySet_of_finite {n : ℕ} {X : Set (Fin n → ℤ)}
    (hfin : X.Finite) : BddAbove (contractionComplexitySet n X) :=
  ⟨X.ncard - 1, fun _ hm ↦ le_ncard_sub_one_of_mem_contractionComplexitySet hfin hm⟩

/-- On finite nontrivial `X`, `contractionComplexity n X` attains the maximum complexity. -/
theorem isGreatest_contractionComplexity_of_finite_nontrivial {n : ℕ}
    {X : Set (Fin n → ℤ)} (hfin : X.Finite) (hnt : X.Nontrivial) :
    IsGreatest (contractionComplexitySet n X) (contractionComplexity n X) :=
  have hbdd := bddAbove_contractionComplexitySet_of_finite hfin
  ⟨Nat.sSup_mem ⟨1, one_mem_contractionComplexitySet_of_nontrivial hnt⟩ hbdd,
    fun _ hm ↦ le_csSup hbdd hm⟩

/-- On a `c₁`-connected finite nontrivial `X ⊆ Fin n → ℤ`, `contractionComplexity n X = 1`. -/
theorem contractionComplexity_eq_one_of_digitalGridGraph_one {n : ℕ} {X : Set (Fin n → ℤ)}
    (hfin : X.Finite) (hnt : X.Nontrivial)
    (hconn : ((SimpleGraph.digitalGridGraph n 1).induce X).IsDigitalConnected) :
    contractionComplexity n X = 1 := by
  obtain ⟨x₀, hx₀⟩ := hnt.nonempty
  have hge1 := (isGreatest_contractionComplexity_of_finite_nontrivial hfin hnt).2
    (one_mem_contractionComplexitySet_of_nontrivial hnt)
  refine le_antisymm (csSup_le ⟨1, one_mem_contractionComplexitySet_of_nontrivial hnt⟩
    fun m hm ↦ ?_) hge1
  obtain ⟨-, f, hf, hgt, -⟩ := hm
  by_contra hm_gt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - 1 ≠ 0)
  have hconst : ∀ a b : X, f a = f b := fun a b ↦ by
    obtain ⟨γ, -, hγ1, hle⟩ := hf
    refine eq_of_isDigitalConnected_of_adj_eq hconn (fun x y hadj ↦ by_contra fun hne ↦ ?_) a b
    have h1 := one_le_dist_lpMetricSpace_of_ne 2 hne
    have hstep := hle x y
    rw [dist_lpMetricSpace_eq_one_of_digitalGridGraph_one 2 hadj, mul_one] at hstep
    linarith
  have hsub : Set.range (f^[m - 1]) ⊆ {f ⟨x₀, hx₀⟩} := fun _ ⟨z, hz⟩ ↦ hz ▸ by
    rw [hk, Function.iterate_succ_apply']
    exact hconst _ _
  exact not_lt_of_ge ((Set.encard_le_encard hsub).trans (by simp)) hgt

/-- Contraction complexity of `hanCounterexampleSet` equals `2`. -/
theorem contractionComplexity_hanCounterexampleSet :
    contractionComplexity 5 hanCounterexampleSet = 2 := by
  have hnt : hanCounterexampleSet.Nontrivial := ⟨hanCounterexampleX0, Or.inl rfl,
    hanCounterexampleX1, Or.inr (Or.inl rfl), hanCounterexampleX0_ne_X1⟩
  have hgreat :=
    isGreatest_contractionComplexity_of_finite_nontrivial finite_hanCounterexampleSet hnt
  have hle : contractionComplexity 5 hanCounterexampleSet ≤ 2 := by
    have hb := le_ncard_sub_one_of_mem_contractionComplexitySet finite_hanCounterexampleSet hgreat.1
    rwa [ncard_hanCounterexampleSet] at hb
  refine le_antisymm hle (hgreat.2 ⟨by decide, hanCounterexampleMap,
    isDigitalContraction_hanCounterexampleMap, ?_, ?_⟩)
  · change 1 < (Set.range hanCounterexampleMap).encard
    exact Set.one_lt_encard_iff.mpr ⟨hanPt0, hanPt1, ⟨hanPt0, hanCounterexampleMap_pt0⟩,
      ⟨hanPt2, hanCounterexampleMap_pt2⟩, Subtype.coe_ne_coe.mp hanCounterexampleX0_ne_X1⟩
  · have hrng : Set.range (hanCounterexampleMap^[2]) = {hanPt0} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hz ↦ ⟨hanPt0, by rw [hz]; rfl⟩⟩
      change hanCounterexampleMap (hanCounterexampleMap x) = z at hx
      rcases hanPt_cases x with rfl | rfl | rfl <;> simp at hx <;> exact hx.symm
    rw [hrng, Set.encard_singleton]

/-- Contraction complexity is not a digital topological invariant (`\cite{Han19}`, Theorem 6.1):
`lpTriangleCounterexampleSet` (`c_1`) and `hanCounterexampleSet` (`c_5`) are digitally isomorphic
with complexities `1 ≠ 2`. -/
theorem exists_isDigitalIso_contractionComplexity_ne :
    ∃ (X : Set (Fin 2 → ℤ)) (Y : Set (Fin 5 → ℤ))
      (κ : SimpleGraph (Fin 2 → ℤ)) (lam : SimpleGraph (Fin 5 → ℤ)) (e : X → Y),
      X.Finite ∧ Y.Finite ∧ IsDigitalIso (κ.induce X) (lam.induce Y) e ∧
        contractionComplexity 2 X ≠ contractionComplexity 5 Y := by
  let q : Fin 3 → lpTriangleCounterexampleSet :=
    ![⟨![0, 0], by simp [lpTriangleCounterexampleSet_def]⟩,
      ⟨![1, 0], by simp [lpTriangleCounterexampleSet_def]⟩,
      ⟨![1, 1], by simp [lpTriangleCounterexampleSet_def]⟩]
  let p : Fin 3 → hanCounterexampleSet := ![hanPt0, hanPt2, hanPt1]
  have hq_surj : Function.Surjective q := fun ⟨x, hx⟩ ↦ by
    rw [lpTriangleCounterexampleSet_def] at hx
    rcases hx with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hp_surj : Function.Surjective p := fun v ↦ by
    rcases hanPt_cases v with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
  let e : lpTriangleCounterexampleSet → hanCounterexampleSet := fun u ↦
    if u = q 0 then p 0 else if u = q 1 then p 1 else p 2
  let g : hanCounterexampleSet → lpTriangleCounterexampleSet := fun v ↦
    if v = p 0 then q 0 else if v = p 1 then q 1 else q 2
  have heq_p : ∀ i : Fin 3, e (q i) = p i := by decide
  have hge_q : ∀ i : Fin 3, g (p i) = q i := by decide
  have hleft : Function.LeftInverse g e := fun u ↦ by
    obtain ⟨i, rfl⟩ := hq_surj u; rw [heq_p, hge_q]
  have hright : Function.RightInverse g e := fun v ↦ by
    obtain ⟨i, rfl⟩ := hp_surj v; rw [hge_q, heq_p]
  have he_adj : ∀ i j : Fin 3,
      (SimpleGraph.digitalGridGraph 5 5).Adj (e (q i)).1 (e (q j)).1 ↔
        (SimpleGraph.digitalGridGraph 2 1).Adj (q i).1 (q j).1 := fun i j ↦ by
    rw [heq_p i, heq_p j, digitalGridGraph_self_adj_iff, digitalGridGraph_one_adj_iff_sum_abs,
      Fin.sum_univ_two, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ, Fin.forall_fin_succ]
    fin_cases i <;> fin_cases j <;> decide
  have hnt : lpTriangleCounterexampleSet.Nontrivial := ⟨![0, 0],
    by simp [lpTriangleCounterexampleSet_def], ![1, 0], by simp [lpTriangleCounterexampleSet_def],
    by decide⟩
  refine ⟨lpTriangleCounterexampleSet, hanCounterexampleSet,
    SimpleGraph.digitalGridGraph 2 1, SimpleGraph.digitalGridGraph 5 5, e,
    finite_lpTriangleCounterexampleSet, finite_hanCounterexampleSet, ?_, ?_⟩
  · rw [isDigitalIso_iff_bijective_and_adj_iff]
    refine ⟨⟨hleft.injective, hright.surjective⟩, fun u v ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hq_surj u
    obtain ⟨j, rfl⟩ := hq_surj v
    exact he_adj i j
  · rw [contractionComplexity_eq_one_of_digitalGridGraph_one finite_lpTriangleCounterexampleSet hnt
      isDigitalConnected_lpTriangleCounterexampleSet, contractionComplexity_hanCounterexampleSet]
    decide

end ContractionComplexity

end Papers.arxiv_2410_23459
