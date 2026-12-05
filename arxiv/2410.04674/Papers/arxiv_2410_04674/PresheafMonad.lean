module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Dexue Zhang, "The bounded ideal
   monad on the category of quasi-metric spaces and its algebras", arXiv:2410.04674,
   https://arxiv.org/abs/2410.04674v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monad.Basic
public import Papers.arxiv_2410_04674.Defs

/-!
# Distributors, Weights, Enriched Adjunctions, and the Presheaf Monad

This module formalizes the first part of Section 3 of Kai Wang and Dexue Zhang,
*"The bounded ideal monad on the category of quasi-metric spaces and its algebras"*
(`arXiv:2410.04674`), up to the presheaf monad `ℙ = (𝒫, m, y)` on `QMet`:

- Distributors `Distributor X Y`, composition `Distributor.comp`, graph `Distributor.graph`
  (`f_*`), cograph `Distributor.cograph` (`f^*`), and the adjunction inequalities
  `f^* ∘ f_* ≤ d_X` and `d_Y ≤ f_* ∘ f^*`.
- Weights `IsWeight`, `Weight X` (`𝒫 X`) with its inherited quasi-metric `powerDist` (`ρ_X`),
  characterizations via distributors and non-expansive maps to `ENNRealL`/`ENNRealR`, and
  closure under representable weights `Weight.rep`, arbitrary infima/suprema, binary pointwise
  meets, constant addition, and constant truncated subtraction.
- **Lemma 3.1 (Yoneda lemma)**: `qdist (Weight.rep x) φ = φ x`,
  showing that the Yoneda embedding `yonedaEmb X` is isometric.
- Enriched adjunctions `IsLeftAdjointMap` (`f ⊣ g`), equivalence with Galois connections on
  `SpecOrder`, and the pushforward-pullback adjunction `f^→ ⊣ f^←` on `Weight`.
- Weighted colimits (`IsWeightedColimit`, `IsWeightColimit`), cocompleteness (`IsCocomplete`) with
  its three-way characterization, coweights (`Coweight X`), weighted limits (`IsWeightedLimit`),
  completeness (`IsComplete`), and equivalence `IsCocomplete X ↔ IsComplete X`.
- **Example 3.2**: `Weight X` is cocomplete and complete with explicit `colim Φ = ⨅ φ, Φ φ + φ`
  and `lim Ψ = ⨆ φ, φ - Ψ φ`.
- The presheaf functor `presheafFunctor` (`𝒫`), unit `yonedaNatTrans` (`y`), multiplication
  `presheafMul` (`m`), and presheaf monad `presheafMonad` (`ℙ`).

## Main declarations

* `Papers.arxiv_2410_04674.Distributor`, `Papers.arxiv_2410_04674.Distributor.comp`,
  `Papers.arxiv_2410_04674.Distributor.graph`, `Papers.arxiv_2410_04674.Distributor.cograph`
* `Papers.arxiv_2410_04674.IsWeight`, `Papers.arxiv_2410_04674.Weight`,
  `Papers.arxiv_2410_04674.Weight.rep`, `Papers.arxiv_2410_04674.yonedaEmb`,
  `Papers.arxiv_2410_04674.yonedaLemma`
* `Papers.arxiv_2410_04674.IsLeftAdjointMap`, `Papers.arxiv_2410_04674.Weight.pushforward`,
  `Papers.arxiv_2410_04674.Weight.pullback`
* `Papers.arxiv_2410_04674.IsWeightedColimit`, `Papers.arxiv_2410_04674.IsWeightColimit`,
  `Papers.arxiv_2410_04674.IsCocomplete`, `Papers.arxiv_2410_04674.Coweight`,
  `Papers.arxiv_2410_04674.IsWeightedLimit`, `Papers.arxiv_2410_04674.IsComplete`
* `Papers.arxiv_2410_04674.presheafFunctor`, `Papers.arxiv_2410_04674.presheafMonad`

## Source correspondence

* `main.tex`, Section 3 (lines 209–271):
  - Distributors, composition, graph and cograph (lines 214–219)
  - Weights, closure properties, and `(𝒫 X, ρ_X)` (lines 220–230)
  - Yoneda lemma (`\label{yoneda lemma}`, lines 231–237)
  - Enriched adjunctions and Kan extensions `f^→ ⊣ f^←` (lines 240–248)
  - Weighted colimits, limits, and equivalence of completeness and cocompleteness (lines 250–260)
  - Example 3.2 and presheaf monad `ℙ = (𝒫, m, y)` (lines 261–270)

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory

namespace Papers.arxiv_2410_04674

universe u v w

/-! ### Distributors, Composition, Graph, and Cograph -/

/-- A map `φ : X → Y → ℝ≥0∞` is a *distributor* `(X, d_X) ⇸ (Y, d_Y)` if
`φ x' y' ≤ qdist y y' + φ x y + qdist x' x` for all `x, x' : X` and `y, y' : Y`
(main.tex, line 214). -/
def IsDistributor {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (φ : X → Y → ℝ≥0∞) : Prop :=
  ∀ x x' : X, ∀ y y' : Y, φ x' y' ≤ qdist y y' + φ x y + qdist x' x

@[simp, grind =]
theorem isDistributor_iff {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    {φ : X → Y → ℝ≥0∞} :
    IsDistributor φ ↔ ∀ x x' : X, ∀ y y' : Y, φ x' y' ≤ qdist y y' + φ x y + qdist x' x :=
  Iff.rfl

/-- Bundled distributor `φ : (X, d_X) ⇸ (Y, d_Y)` (main.tex, line 214). -/
structure Distributor (X : Type u) (Y : Type v) [QuasiMetricSpace X] [QuasiMetricSpace Y] where
  /-- Underlying `ℝ≥0∞`-valued pairing. -/
  toFun : X → Y → ℝ≥0∞
  /-- Distributor functoriality / triangle axiom. -/
  isDistributor' : IsDistributor toFun

instance instFunLikeDistributor (X : Type u) (Y : Type v)
    [QuasiMetricSpace X] [QuasiMetricSpace Y] :
    FunLike (Distributor X Y) X (Y → ℝ≥0∞) where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext]
theorem Distributor.ext {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    {φ ψ : Distributor X Y} (h : ∀ x y, φ x y = ψ x y) : φ = ψ :=
  DFunLike.ext φ ψ fun x ↦ funext (h x)

theorem Distributor.le_add {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (φ : Distributor X Y) (x x' : X) (y y' : Y) :
    φ x' y' ≤ qdist y y' + φ x y + qdist x' x :=
  φ.isDistributor' x x' y y'

/-- Identity distributor `(x, y) ↦ qdist x y` on `X`. -/
def Distributor.id (X : Type u) [QuasiMetricSpace X] : Distributor X X where
  toFun x y := qdist x y
  isDistributor' x x' y y' := by
    calc
      qdist x' y' ≤ qdist x' x + qdist x y' := qdist_triangle x' x y'
      _ ≤ qdist x' x + (qdist x y + qdist y y') := add_le_add le_rfl (qdist_triangle x y y')
      _ = qdist y y' + qdist x y + qdist x' x := by ac_rfl

@[simp]
theorem Distributor.id_apply {X : Type u} [QuasiMetricSpace X] (x y : X) :
    Distributor.id X x y = qdist x y := by rfl

/-- Composition of distributors `(ψ ∘ φ)(x, z) = ⨅ y, ψ y z + φ x y` (main.tex, line 216). -/
noncomputable def Distributor.comp {X : Type u} {Y : Type v} {Z : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] [QuasiMetricSpace Z]
    (ψ : Distributor Y Z) (φ : Distributor X Y) : Distributor X Z where
  toFun x z := ⨅ y : Y, (ψ y z + φ x y)
  isDistributor' x x' z z' := by
    have hle : (⨅ y : Y, (ψ y z' + φ x' y)) ≤
        ⨅ y : Y, (qdist z z' + (ψ y z + φ x y) + qdist x' x) := by
      refine iInf_mono fun y ↦ ?_
      have hψ := ψ.le_add y y z z'
      rw [qdist_self, add_zero] at hψ
      have hφ := φ.le_add x x' y y
      rw [qdist_self, zero_add] at hφ
      calc
        ψ y z' + φ x' y ≤ (qdist z z' + ψ y z) + (φ x y + qdist x' x) := add_le_add hψ hφ
        _ = qdist z z' + (ψ y z + φ x y) + qdist x' x := by ac_rfl
    refine hle.trans_eq ?_
    simp_rw [ENNReal.add_iInf, ENNReal.iInf_add]

@[simp]
theorem Distributor.comp_apply {X : Type u} {Y : Type v} {Z : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] [QuasiMetricSpace Z]
    (ψ : Distributor Y Z) (φ : Distributor X Y) (x : X) (z : Z) :
    ψ.comp φ x z = ⨅ y : Y, (ψ y z + φ x y) := by rfl

/-- Graph distributor `f_* : X ⇸ Y` defined by `(x, y) ↦ qdist (f x) y` (main.tex, line 218). -/
def Distributor.graph {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) : Distributor X Y where
  toFun x y := qdist (f x) y
  isDistributor' x x' y y' := by
    calc
      qdist (f x') y' ≤ qdist (f x') (f x) + qdist (f x) y' := qdist_triangle _ _ _
      _ ≤ qdist x' x + (qdist (f x) y + qdist y y') :=
        add_le_add (f.qdist_le x' x) (qdist_triangle _ _ _)
      _ = qdist y y' + qdist (f x) y + qdist x' x := by ac_rfl

@[simp]
theorem Distributor.graph_apply {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (x : X) (y : Y) :
    Distributor.graph f x y = qdist (f x) y := by rfl

/-- Cograph distributor `f^* : Y ⇸ X` defined by `(y, x) ↦ qdist y (f x)` (main.tex, line 218). -/
def Distributor.cograph {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) : Distributor Y X where
  toFun y x := qdist y (f x)
  isDistributor' y y' x x' := by
    calc
      qdist y' (f x') ≤ qdist y' y + qdist y (f x') := qdist_triangle _ _ _
      _ ≤ qdist y' y + (qdist y (f x) + qdist (f x) (f x')) :=
        add_le_add le_rfl (qdist_triangle _ _ _)
      _ ≤ qdist y' y + (qdist y (f x) + qdist x x') :=
        add_le_add le_rfl (add_le_add le_rfl (f.qdist_le x x'))
      _ = qdist x x' + qdist y (f x) + qdist y' y := by ac_rfl

@[simp]
theorem Distributor.cograph_apply {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (y : Y) (x : X) :
    Distributor.cograph f y x = qdist y (f x) := by rfl

/-- Graph–cograph adjunction unit inequality `(f^* ∘ f_*)(x, x') ≤ qdist x x'`
(main.tex, line 218). -/
theorem Distributor.cograph_comp_graph_le {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (x x' : X) :
    (Distributor.cograph f).comp (Distributor.graph f) x x' ≤ qdist x x' := by
  refine (iInf_le _ (f x)).trans ?_
  simp only [cograph_apply, graph_apply, qdist_self, add_zero]
  exact f.qdist_le x x'

/-- Graph–cograph adjunction counit inequality `qdist y y' ≤ (f_* ∘ f^*)(y, y')`
(main.tex, line 218). -/
theorem Distributor.le_graph_comp_cograph {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (y y' : Y) :
    qdist y y' ≤ (Distributor.graph f).comp (Distributor.cograph f) y y' :=
  le_iInf fun x ↦ by
    simpa [add_comm] using qdist_triangle y (f x) y'

/-! ### Weights and the Presheaf Space `(𝒫 X, ρ_X)` -/

/-- A function `φ : X → ℝ≥0∞` is a *weight* of `(X, d)` if `φ x ≤ φ y + qdist x y` for all
`x, y : X` (main.tex, line 220). -/
def IsWeight {X : Type u} [QuasiMetricSpace X] (φ : X → ℝ≥0∞) : Prop :=
  ∀ x y : X, φ x ≤ φ y + qdist x y

@[simp, grind =]
theorem isWeight_iff {X : Type u} [QuasiMetricSpace X] {φ : X → ℝ≥0∞} :
    IsWeight φ ↔ ∀ x y : X, φ x ≤ φ y + qdist x y := Iff.rfl

/-- Characterization of weights as distributors `(X, d) ⇸ ⋆` (main.tex, line 220). -/
theorem isWeight_iff_isDistributor_punit {X : Type u} [QuasiMetricSpace X] (φ : X → ℝ≥0∞) :
    IsWeight φ ↔ IsDistributor (X := X) (Y := PUnit) (fun x _ ↦ φ x) := by
  constructor
  · intro h x x' _ _
    simp only [qdist_punit, zero_add]
    exact h x' x
  · intro h x y
    have hxy := h y x PUnit.unit PUnit.unit
    simpa [qdist_punit] using hxy

/-- Characterization of weights as non-expansive maps `X → ([0, ∞], d_R)`
(main.tex, line 220). -/
theorem isWeight_iff_isNonExpansive_ennrealR {X : Type u} [QuasiMetricSpace X] (φ : X → ℝ≥0∞) :
    IsWeight φ ↔ IsNonExpansive (X := X) (Y := ENNRealR) (fun x ↦ ⟨φ x⟩) := by
  simp [isWeight_iff, isNonExpansive_iff, add_comm]

/-- Characterization of weights as non-expansive maps `(X, d^op) → ([0, ∞], d_L)`
(main.tex, line 220). -/
theorem isWeight_iff_isNonExpansive_op_ennrealL {X : Type u} [QuasiMetricSpace X]
    (φ : X → ℝ≥0∞) :
    IsWeight φ ↔ IsNonExpansive (X := OpQuasiMetric X) (Y := ENNRealL) (fun x ↦ ⟨φ x.unop⟩) := by
  constructor
  · intro h x y
    simpa [qdist_op, qdist_ennrealL, add_comm] using tsub_le_iff_left.mpr (h y.unop x.unop)
  · intro h x y
    have hxy := h (toOp y) (toOp x)
    simpa [qdist_op, qdist_ennrealL, tsub_le_iff_left, add_comm] using hxy

/-- The space `𝒫 X` of all weights of `(X, d)` (main.tex, line 229). -/
@[ext]
structure Weight (X : Type u) [QuasiMetricSpace X] where
  /-- Underlying function `X → ℝ≥0∞`. -/
  toFun : X → ℝ≥0∞
  /-- Weight inequality `φ x ≤ φ y + qdist x y`. -/
  isWeight' : IsWeight toFun

instance instFunLikeWeight (X : Type u) [QuasiMetricSpace X] : FunLike (Weight X) X ℝ≥0∞ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext]
theorem Weight.ext' {X : Type u} [QuasiMetricSpace X] {φ ψ : Weight X}
    (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem Weight.isWeight {X : Type u} [QuasiMetricSpace X] (φ : Weight X) : IsWeight φ :=
  φ.isWeight'

theorem Weight.le_add_qdist {X : Type u} [QuasiMetricSpace X] (φ : Weight X) (x y : X) :
    φ x ≤ φ y + qdist x y :=
  φ.isWeight' x y

theorem Weight.sub_le_qdist {X : Type u} [QuasiMetricSpace X] (φ : Weight X) (x y : X) :
    φ x - φ y ≤ qdist x y :=
  tsub_le_iff_left.mpr (φ.le_add_qdist x y)

/-- Quasi-metric space `(𝒫 X, ρ_X)` inherited from `([0, ∞]^X, ρ_X)` (main.tex, line 229). -/
noncomputable instance instQuasiMetricSpaceWeight (X : Type u) [QuasiMetricSpace X] :
    QuasiMetricSpace (Weight X) where
  qdist φ ψ := powerDist φ ψ
  qdist_self φ := by simp [powerDist_apply]
  qdist_triangle φ ψ χ := by
    simp only [powerDist_apply]
    refine iSup_le fun x ↦ ?_
    calc
      χ x - φ x ≤ (χ x - ψ x) + (ψ x - φ x) := tsub_le_tsub_add_tsub
      _ = (ψ x - φ x) + (χ x - ψ x) := add_comm _ _
      _ ≤ (⨆ y : X, (ψ y - φ y)) + ⨆ y : X, (χ y - ψ y) :=
        add_le_add (le_iSup (fun y : X ↦ ψ y - φ y) x) (le_iSup (fun y : X ↦ χ y - ψ y) x)
  eq_of_qdist_eq_zero {φ ψ} hφψ hψφ := by
    simp only [powerDist_apply] at hφψ hψφ
    ext x
    have h₁ : ψ x - φ x = 0 :=
      nonpos_iff_eq_zero.mp ((le_iSup (fun y : X ↦ ψ y - φ y) x).trans (le_of_eq hφψ))
    have h₂ : φ x - ψ x = 0 :=
      nonpos_iff_eq_zero.mp ((le_iSup (fun y : X ↦ φ y - ψ y) x).trans (le_of_eq hψφ))
    exact le_antisymm (tsub_eq_zero_iff_le.mp h₂) (tsub_eq_zero_iff_le.mp h₁)

@[simp, grind =]
theorem qdist_weight {X : Type u} [QuasiMetricSpace X] (φ ψ : Weight X) :
    qdist φ ψ = ⨆ x : X, (ψ x - φ x) := by rfl

theorem specLE_weight_iff {X : Type u} [QuasiMetricSpace X] {φ ψ : Weight X} :
    specLE φ ψ ↔ ∀ x : X, ψ x ≤ φ x := by
  rw [specLE_iff, qdist_weight, ← nonpos_iff_eq_zero, iSup_le_iff]
  simp [tsub_eq_zero_iff_le]

/-- Canonical embedding of `Weight X` into `PowerQMet X`. -/
def Weight.toPowerQMet {X : Type u} [QuasiMetricSpace X] (φ : Weight X) : PowerQMet X :=
  ⟨φ⟩

theorem Weight.isIsometric_toPowerQMet (X : Type u) [QuasiMetricSpace X] :
    IsIsometric (Weight.toPowerQMet (X := X)) :=
  fun _ _ ↦ rfl

/-- Representable weight `d(-, x)` for `x : X` (main.tex, line 224). -/
def Weight.rep {X : Type u} [QuasiMetricSpace X] (x : X) : Weight X where
  toFun y := qdist y x
  isWeight' y z := qdist_triangle y z x |>.trans_eq (add_comm _ _)

@[simp]
theorem Weight.rep_apply {X : Type u} [QuasiMetricSpace X] (x y : X) :
    Weight.rep x y = qdist y x := by rfl

/-- Indexed infimum of weights `⨅ i, φ i` (main.tex, line 225). -/
noncomputable def Weight.pwInf {X : Type u} [QuasiMetricSpace X] {ι : Type*}
    (φ : ι → Weight X) : Weight X where
  toFun x := ⨅ i : ι, φ i x
  isWeight' x y := by
    have hle : (⨅ i : ι, φ i x) ≤ ⨅ i : ι, (φ i y + qdist x y) :=
      iInf_mono fun i ↦ (φ i).le_add_qdist x y
    simpa [ENNReal.iInf_add] using hle

@[simp]
theorem Weight.pwInf_apply {X : Type u} [QuasiMetricSpace X] {ι : Type*}
    (φ : ι → Weight X) (x : X) : Weight.pwInf φ x = ⨅ i : ι, φ i x := by rfl

/-- Indexed supremum of weights `⨆ i, φ i` (main.tex, line 225). -/
noncomputable def Weight.pwSup {X : Type u} [QuasiMetricSpace X] {ι : Type*}
    (φ : ι → Weight X) : Weight X where
  toFun x := ⨆ i : ι, φ i x
  isWeight' x y := iSup_le fun i ↦
    ((φ i).le_add_qdist x y).trans (add_le_add (le_iSup (fun j ↦ φ j y) i) le_rfl)

@[simp]
theorem Weight.pwSup_apply {X : Type u} [QuasiMetricSpace X] {ι : Type*}
    (φ : ι → Weight X) (x : X) : Weight.pwSup φ x = ⨆ i : ι, φ i x := by rfl

/-- Pointwise binary meet `φ₁ ⊓ φ₂` of weights (main.tex, lines 225 and 300). -/
def Weight.pwMin {X : Type u} [QuasiMetricSpace X] (φ₁ φ₂ : Weight X) : Weight X where
  toFun x := min (φ₁ x) (φ₂ x)
  isWeight' x y :=
    le_min ((min_le_left _ _).trans (φ₁.le_add_qdist x y))
      ((min_le_right _ _).trans (φ₂.le_add_qdist x y)) |>.trans_eq (min_add _ _ _).symm

@[simp]
theorem Weight.pwMin_apply {X : Type u} [QuasiMetricSpace X] (φ₁ φ₂ : Weight X) (x : X) :
    Weight.pwMin φ₁ φ₂ x = min (φ₁ x) (φ₂ x) := by rfl

/-- Constant addition `r + φ` on weights (main.tex, line 226). -/
def Weight.addConst {X : Type u} [QuasiMetricSpace X] (r : ℝ≥0∞) (φ : Weight X) : Weight X where
  toFun x := r + φ x
  isWeight' x y := by
    calc
      r + φ x ≤ r + (φ y + qdist x y) := add_le_add le_rfl (φ.le_add_qdist x y)
      _ = (r + φ y) + qdist x y := (add_assoc _ _ _).symm

@[simp]
theorem Weight.addConst_apply {X : Type u} [QuasiMetricSpace X]
    (r : ℝ≥0∞) (φ : Weight X) (x : X) :
    Weight.addConst r φ x = r + φ x := by rfl

/-- Constant truncated subtraction `φ ⊖ r` on weights (main.tex, line 226). -/
def Weight.subConst {X : Type u} [QuasiMetricSpace X] (φ : Weight X) (r : ℝ≥0∞) : Weight X where
  toFun x := φ x - r
  isWeight' x y := by
    rw [tsub_le_iff_left]
    calc
      φ x ≤ φ y + qdist x y := φ.le_add_qdist x y
      _ ≤ (r + (φ y - r)) + qdist x y := add_le_add (by rw [add_comm]; exact le_tsub_add) le_rfl
      _ = r + ((φ y - r) + qdist x y) := add_assoc _ _ _

@[simp]
theorem Weight.subConst_apply {X : Type u} [QuasiMetricSpace X]
    (φ : Weight X) (r : ℝ≥0∞) (x : X) :
    Weight.subConst φ r x = φ x - r := by rfl

/-- Constant weight `x ↦ r`. -/
def Weight.const {X : Type u} [QuasiMetricSpace X] (r : ℝ≥0∞) : Weight X where
  toFun _ := r
  isWeight' _ _ := le_self_add

@[simp]
theorem Weight.const_apply {X : Type u} [QuasiMetricSpace X] (r : ℝ≥0∞) (x : X) :
    Weight.const (X := X) r x = r := by rfl

instance instNonemptyWeight {X : Type u} [QuasiMetricSpace X] : Nonempty (Weight X) :=
  ⟨Weight.const 0⟩

/-! ### Lemma 3.1: Yoneda Lemma and the Yoneda Embedding -/

/-- **Lemma 3.1 (Yoneda lemma)**: for every `x : X` and `φ : Weight X`,
`qdist (Weight.rep x) φ = φ x`. -/
theorem yonedaLemma {X : Type u} [QuasiMetricSpace X] (x : X) (φ : Weight X) :
    qdist (Weight.rep x) φ = φ x := by
  rw [qdist_weight]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y ↦ ?_
    simp only [Weight.rep_apply]
    exact tsub_le_iff_left.mpr ((φ.le_add_qdist y x).trans_eq (add_comm _ _))
  · refine (le_iSup (fun y ↦ φ y - Weight.rep x y) x).trans_eq' ?_
    simp [Weight.rep_apply]

/-- The Yoneda embedding `y_X : (X, d) → (𝒫 X, ρ_X)` sending `x ↦ d(-, x)`
(main.tex, line 232). -/
noncomputable def yonedaEmb (X : Type u) [QuasiMetricSpace X] : NonExpansiveMap X (Weight X) where
  toFun := Weight.rep
  nonExpansive' x₁ x₂ := by
    rw [yonedaLemma x₁ (Weight.rep x₂), Weight.rep_apply]

@[simp]
theorem yonedaEmb_apply {X : Type u} [QuasiMetricSpace X] (x : X) :
    yonedaEmb X x = Weight.rep x := by rfl

/-- The Yoneda embedding `yonedaEmb X` is isometric (main.tex, line 233). -/
theorem yonedaEmb_isIsometric (X : Type u) [QuasiMetricSpace X] :
    IsIsometric (yonedaEmb X) := by
  intro x₁ x₂
  simp only [yonedaEmb_apply, yonedaLemma, Weight.rep_apply]

/-! ### Enriched Adjunctions and Kan Extensions `f^→ ⊣ f^←` -/

/-- A non-expansive map `f : X → Y` is *left adjoint* to `g : Y → X` (`f ⊣ g`) if
`qdist (f x) y = qdist x (g y)` for all `x : X` and `y : Y` (main.tex, line 240). -/
def IsLeftAdjointMap {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) (g : NonExpansiveMap Y X) : Prop :=
  ∀ x : X, ∀ y : Y, qdist (f x) y = qdist x (g y)

@[simp, grind =]
theorem isLeftAdjointMap_iff {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y]
    {f : NonExpansiveMap X Y} {g : NonExpansiveMap Y X} :
    IsLeftAdjointMap f g ↔ ∀ x : X, ∀ y : Y, qdist (f x) y = qdist x (g y) := Iff.rfl

/-- Characterization of enriched adjunctions `f ⊣ g` as Galois connections between underlying
specialization orders (main.tex, line 240). -/
theorem isLeftAdjointMap_iff_galoisConnection {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) (g : NonExpansiveMap Y X) :
    IsLeftAdjointMap f g ↔
      GaloisConnection (fun x : SpecOrder X ↦ toSpec (f x.ofSpec))
        (fun y : SpecOrder Y ↦ toSpec (g y.ofSpec)) := by
  constructor
  · intro h ⟨x⟩ ⟨y⟩
    simp only [specOrder_le_iff, ofSpec_toSpec, h x y]
  · intro hgc x y
    have hunit : qdist x (g (f x)) = 0 := by
      have h := (hgc (toSpec x) (toSpec (f x))).mp (by simp)
      simpa using h
    have hcounit : qdist (f (g y)) y = 0 := by
      have h := (hgc (toSpec (g y)) (toSpec y)).mpr (by simp)
      simpa using h
    refine le_antisymm ?_ ?_
    · calc
        qdist (f x) y ≤ qdist (f x) (f (g y)) + qdist (f (g y)) y := qdist_triangle _ _ _
        _ = qdist (f x) (f (g y)) := by rw [hcounit, add_zero]
        _ ≤ qdist x (g y) := f.qdist_le x (g y)
    · calc
        qdist x (g y) ≤ qdist x (g (f x)) + qdist (g (f x)) (g y) := qdist_triangle _ _ _
        _ = qdist (g (f x)) (g y) := by rw [hunit, zero_add]
        _ ≤ qdist (f x) y := g.qdist_le (f x) y

/-- Pushforward of weights `f^→ : 𝒫 X → 𝒫 Y` given by `(f^→ φ) y = ⨅ x, qdist y (f x) + φ x`
(i.e. `φ ∘ f^*`; main.tex, line 243). -/
noncomputable def Weight.pushforward {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) : NonExpansiveMap (Weight X) (Weight Y) where
  toFun φ :=
    { toFun := fun y ↦ ⨅ x : X, (qdist y (f x) + φ x)
      isWeight' := fun y y' ↦ by
        have hle : (⨅ x : X, (qdist y (f x) + φ x)) ≤
            ⨅ x : X, ((qdist y' (f x) + φ x) + qdist y y') := by
          refine iInf_mono fun x ↦ ?_
          calc
            qdist y (f x) + φ x ≤ (qdist y y' + qdist y' (f x)) + φ x :=
              add_le_add (qdist_triangle y y' (f x)) le_rfl
            _ = (qdist y' (f x) + φ x) + qdist y y' := by ac_rfl
        simpa [ENNReal.iInf_add] using hle }
  nonExpansive' φ ψ := by
    rw [qdist_weight, qdist_weight]
    refine iSup_le fun y ↦ tsub_le_iff_left.mpr ?_
    change (⨅ x : X, (qdist y (f x) + ψ x)) ≤
      (⨅ x : X, (qdist y (f x) + φ x)) + ⨆ x : X, (ψ x - φ x)
    rw [ENNReal.iInf_add]
    refine iInf_mono fun x ↦ ?_
    calc
      qdist y (f x) + ψ x ≤ qdist y (f x) + (φ x + ⨆ x' : X, (ψ x' - φ x')) :=
        add_le_add le_rfl (le_tsub_add.trans
          (add_le_add (le_iSup (fun x' ↦ ψ x' - φ x') x) le_rfl) |>.trans_eq (add_comm _ _))
      _ = (qdist y (f x) + φ x) + ⨆ x' : X, (ψ x' - φ x') := (add_assoc _ _ _).symm

@[simp]
theorem Weight.pushforward_apply {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) (φ : Weight X) (y : Y) :
    Weight.pushforward f φ y = ⨅ x : X, (qdist y (f x) + φ x) := by rfl

/-- Pullback of weights `f^← : 𝒫 Y → 𝒫 X` given by `(f^← ψ) x = ψ (f x)`
(which equals `ψ ∘ f_*`; main.tex, line 244). -/
def Weight.pullback {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) : NonExpansiveMap (Weight Y) (Weight X) where
  toFun ψ :=
    { toFun := fun x ↦ ψ (f x)
      isWeight' := fun x₁ x₂ ↦
        (ψ.le_add_qdist (f x₁) (f x₂)).trans (add_le_add le_rfl (f.qdist_le x₁ x₂)) }
  nonExpansive' ψ₁ ψ₂ := by
    rw [qdist_weight, qdist_weight]
    refine iSup_le fun x ↦ le_iSup (fun y ↦ ψ₂ y - ψ₁ y) (f x)

@[simp]
theorem Weight.pullback_apply {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) (ψ : Weight Y) (x : X) :
    Weight.pullback f ψ x = ψ (f x) := by rfl

/-- Agreement of `Weight.pullback f ψ x` with the distributor composition `(ψ ∘ f_*)(x)`
(main.tex, line 244). -/
theorem Weight.pullback_eq_comp_graph {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) (ψ : Weight Y) (x : X) :
    Weight.pullback f ψ x = ⨅ y : Y, (ψ y + Distributor.graph f x y) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ ?_
    simpa [Distributor.graph_apply] using ψ.le_add_qdist (f x) y
  · refine (iInf_le _ (f x)).trans_eq ?_
    simp [Distributor.graph_apply]

/-- **Adjunction `f^→ ⊣ f^←`** (`Weight.pushforward f` is left adjoint to `Weight.pullback f`;
main.tex, line 242). -/
theorem Weight.pushforward_isLeftAdjoint {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) :
    IsLeftAdjointMap (Weight.pushforward f) (Weight.pullback f) := by
  intro φ ψ
  rw [qdist_weight, qdist_weight]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y ↦ ?_
    rw [Weight.pushforward_apply, tsub_le_iff_right]
    change ψ y ≤ (⨆ x : X, (Weight.pullback f ψ x - φ x)) + ⨅ x : X, (qdist y (f x) + φ x)
    rw [ENNReal.add_iInf]
    refine le_iInf fun x ↦ ?_
    have h1 : ψ y ≤ ψ (f x) + qdist y (f x) := ψ.le_add_qdist y (f x)
    have h2 : ψ (f x) ≤ (⨆ x' : X, (Weight.pullback f ψ x' - φ x')) + φ x :=
      le_tsub_add.trans (add_le_add (le_iSup (fun x' ↦ ψ (f x') - φ x') x) le_rfl)
    calc
      ψ y ≤ ((⨆ x' : X, (Weight.pullback f ψ x' - φ x')) + φ x) + qdist y (f x) :=
        h1.trans (add_le_add h2 le_rfl)
      _ = (⨆ x' : X, (Weight.pullback f ψ x' - φ x')) + (qdist y (f x) + φ x) := by ac_rfl
  · refine iSup_le fun x ↦ ?_
    refine le_trans ?_ (le_iSup (fun y ↦ ψ y - Weight.pushforward f φ y) (f x))
    rw [Weight.pullback_apply, Weight.pushforward_apply]
    refine tsub_le_tsub le_rfl ?_
    refine (iInf_le _ x).trans_eq ?_
    simp

/-- Pushforward of a representable weight: `f^→(d_X(-, x)) = d_Y(-, f x)`. -/
@[simp]
theorem Weight.pushforward_rep {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (x : X) :
    Weight.pushforward f (Weight.rep x) = Weight.rep (f x) := by
  ext y
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ x).trans_eq ?_
    simp
  · refine le_iInf fun x' ↦ ?_
    exact (qdist_triangle y (f x') (f x)).trans (add_le_add le_rfl (f.qdist_le x' x))

@[simp]
theorem Weight.pushforward_id (X : Type u) [QuasiMetricSpace X] :
    Weight.pushforward (NonExpansiveMap.id X) = NonExpansiveMap.id (Weight X) := by
  ext φ x
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ x).trans_eq ?_
    simp
  · refine le_iInf fun x' ↦ ?_
    simpa [add_comm] using φ.le_add_qdist x x'

theorem Weight.pushforward_comp {X : Type u} {Y : Type v} {Z : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] [QuasiMetricSpace Z]
    (g : NonExpansiveMap Y Z) (f : NonExpansiveMap X Y) :
    Weight.pushforward (g.comp f) = (Weight.pushforward g).comp (Weight.pushforward f) := by
  ext φ z
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ ?_
    rw [Weight.pushforward_apply, Weight.pushforward_apply, ENNReal.add_iInf]
    refine le_iInf fun x ↦ ?_
    have hcomp : Weight.pushforward (g.comp f) φ z ≤ qdist z (g (f x)) + φ x :=
      (iInf_le _ x).trans_eq (by simp)
    refine hcomp.trans ?_
    exact (add_le_add ((qdist_triangle z (g y) (g (f x))).trans
      (add_le_add le_rfl (g.qdist_le y (f x)))) le_rfl).trans_eq (add_assoc _ _ _)
  · refine le_iInf fun x ↦ ?_
    refine (iInf_le _ (f x)).trans ?_
    refine add_le_add le_rfl ((iInf_le _ x).trans_eq ?_)
    simp

/-! ### Weighted Colimits, Weighted Limits, Cocompleteness, and Completeness -/

/-- `b : X` is a *colimit of `f : K → X` weighted by `φ : Weight K`* (`colim_φ f`) if
`qdist b x = qdist (f^→ φ) (Weight.rep x)` (equivalently `qdist φ (f^← (Weight.rep x))`) for all
`x : X` (main.tex, line 250). -/
def IsWeightedColimit {K : Type u} {X : Type v} [QuasiMetricSpace K] [QuasiMetricSpace X]
    (f : NonExpansiveMap K X) (φ : Weight K) (b : X) : Prop :=
  ∀ x : X, qdist b x = qdist (Weight.pushforward f φ) (Weight.rep x)

/-- Equivalent pullback formula for `IsWeightedColimit`: `qdist b x = qdist φ (f^← (Weight.rep x))`
(main.tex, line 250). -/
theorem isWeightedColimit_iff_pullback {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X]
    (f : NonExpansiveMap K X) (φ : Weight K) (b : X) :
    IsWeightedColimit f φ b ↔
      ∀ x : X, qdist b x = qdist φ (Weight.pullback f (Weight.rep x)) := by
  simp [IsWeightedColimit, Weight.pushforward_isLeftAdjoint f φ _]

/-- Explicit supremum characterization: `b` is a colimit of `f` weighted by `φ` iff
`qdist b x = ⨆ k, (qdist (f k) x - φ k)` for all `x : X`. -/
theorem isWeightedColimit_iff_iSup {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X]
    (f : NonExpansiveMap K X) (φ : Weight K) (b : X) :
    IsWeightedColimit f φ b ↔
      ∀ x : X, qdist b x = ⨆ k : K, (qdist (f k) x - φ k) := by
  rw [isWeightedColimit_iff_pullback]
  simp [qdist_weight]

theorem IsWeightedColimit.qdist_eq {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X]
    {f : NonExpansiveMap K X} {φ : Weight K} {b : X}
    (hb : IsWeightedColimit f φ b) (x : X) :
    qdist b x = qdist (Weight.pushforward f φ) (Weight.rep x) :=
  hb x

theorem IsWeightedColimit.unique {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X]
    {f : NonExpansiveMap K X} {φ : Weight K} {b₁ b₂ : X}
    (h₁ : IsWeightedColimit f φ b₁) (h₂ : IsWeightedColimit f φ b₂) : b₁ = b₂ := by
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [h₁.qdist_eq b₂, ← h₂.qdist_eq b₂, qdist_self]
  · rw [h₂.qdist_eq b₁, ← h₁.qdist_eq b₁, qdist_self]

/-- Colimit of the identity map `1_X` weighted by `φ : Weight X`, abbreviated `colim φ`
(main.tex, line 250). -/
def IsWeightColimit {X : Type u} [QuasiMetricSpace X] (φ : Weight X) (b : X) : Prop :=
  ∀ x : X, qdist b x = qdist φ (Weight.rep x)

@[simp, grind =]
theorem isWeightColimit_iff {X : Type u} [QuasiMetricSpace X] {φ : Weight X} {b : X} :
    IsWeightColimit φ b ↔ ∀ x : X, qdist b x = qdist φ (Weight.rep x) := Iff.rfl

theorem isWeightColimit_iff_weightedColimit {X : Type u} [QuasiMetricSpace X]
    (φ : Weight X) (b : X) :
    IsWeightColimit φ b ↔ IsWeightedColimit (NonExpansiveMap.id X) φ b := by
  simp [IsWeightColimit, IsWeightedColimit, Weight.pushforward_id]

theorem IsWeightColimit.unique {X : Type u} [QuasiMetricSpace X] {φ : Weight X} {b₁ b₂ : X}
    (h₁ : IsWeightColimit φ b₁) (h₂ : IsWeightColimit φ b₂) : b₁ = b₂ := by
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [h₁ b₂, ← h₂ b₂, qdist_self]
  · rw [h₂ b₁, ← h₁ b₁, qdist_self]

/-- Every representable weight `Weight.rep a` has colimit `a`. -/
theorem isWeightColimit_rep {X : Type u} [QuasiMetricSpace X] (a : X) :
    IsWeightColimit (Weight.rep a) a := by
  intro x
  rw [yonedaLemma, Weight.rep_apply]

/-- A quasi-metric space `(X, d)` is *cocomplete* if all weighted colimits of non-expansive maps
to `X` exist (here quantified over diagrams in universe `u`; main.tex, line 252). -/
def IsCocomplete (X : Type u) [QuasiMetricSpace X] : Prop :=
  ∀ ⦃K : Type u⦄ [QuasiMetricSpace K] (f : NonExpansiveMap K X) (φ : Weight K),
    ∃ b : X, IsWeightedColimit f φ b

/-- If every weight on `X` admits a colimit, the chosen colimit map `L : Weight X → X` is
non-expansive and left adjoint to `yonedaEmb X` (main.tex, line 253). -/
theorem isLeftAdjoint_of_forall_weight_colimit {X : Type u} [QuasiMetricSpace X]
    (h : ∀ φ : Weight X, ∃ b : X, IsWeightColimit φ b) :
    ∃ L : NonExpansiveMap (Weight X) X, IsLeftAdjointMap L (yonedaEmb X) := by
  choose L hL using h
  have hne : IsNonExpansive L := by
    intro φ ψ
    rw [hL φ (L ψ)]
    have htri := qdist_triangle φ ψ (Weight.rep (L ψ))
    have hzero : qdist ψ (Weight.rep (L ψ)) = 0 := by
      rw [← hL ψ (L ψ), qdist_self]
    rw [hzero, add_zero] at htri
    exact htri
  refine ⟨⟨L, hne⟩, fun φ x ↦ ?_⟩
  exact hL φ x

/-- Three-way characterization of cocompleteness (main.tex, lines 252–253):
`(1)` `X` is cocomplete, `(2)` every weight `φ : Weight X` has a colimit, and
`(3)` `yonedaEmb X : X → Weight X` has a left adjoint are pairwise equivalent. -/
theorem isCocomplete_iff_forall_weight {X : Type u} [QuasiMetricSpace X] :
    IsCocomplete X ↔ ∀ φ : Weight X, ∃ b : X, IsWeightColimit φ b := by
  constructor
  · intro hcc φ
    obtain ⟨b, hb⟩ := hcc (NonExpansiveMap.id X) φ
    exact ⟨b, (isWeightColimit_iff_weightedColimit φ b).mpr hb⟩
  · intro hw K _ f φ
    obtain ⟨b, hb⟩ := hw (Weight.pushforward f φ)
    exact ⟨b, hb⟩

theorem isCocomplete_iff_exists_leftAdjoint {X : Type u} [QuasiMetricSpace X] :
    IsCocomplete X ↔ ∃ L : NonExpansiveMap (Weight X) X, IsLeftAdjointMap L (yonedaEmb X) := by
  rw [isCocomplete_iff_forall_weight]
  constructor
  · exact isLeftAdjoint_of_forall_weight_colimit
  · rintro ⟨L, hL⟩ φ
    exact ⟨L φ, fun x ↦ hL φ x⟩

/-- Arbitrary-universe existence of weighted colimits in a cocomplete quasi-metric space. -/
theorem IsCocomplete.exists_weightedColimit {X : Type u} [QuasiMetricSpace X]
    (hcc : IsCocomplete X) {K : Type v} [QuasiMetricSpace K]
    (f : NonExpansiveMap K X) (φ : Weight K) :
    ∃ b : X, IsWeightedColimit f φ b := by
  rw [isCocomplete_iff_forall_weight] at hcc
  obtain ⟨b, hb⟩ := hcc (Weight.pushforward f φ)
  exact ⟨b, hb⟩

/-! ### Coweights, Weighted Limits, Completeness, and Equivalence with Cocompleteness -/

/-- A function `ψ : X → ℝ≥0∞` is a *coweight* of `(X, d)` if `ψ y ≤ ψ x + qdist x y` for all
`x, y : X`, equivalently a distributor `⋆ ⇸ (X, d)` or a non-expansive map
`X → ([0, ∞], d_L)` (main.tex, line 255). -/
def IsCoweight {X : Type u} [QuasiMetricSpace X] (ψ : X → ℝ≥0∞) : Prop :=
  ∀ x y : X, ψ y ≤ ψ x + qdist x y

@[simp, grind =]
theorem isCoweight_iff {X : Type u} [QuasiMetricSpace X] {ψ : X → ℝ≥0∞} :
    IsCoweight ψ ↔ ∀ x y : X, ψ y ≤ ψ x + qdist x y := Iff.rfl

theorem isCoweight_iff_isNonExpansive_ennrealL {X : Type u} [QuasiMetricSpace X]
    (ψ : X → ℝ≥0∞) :
    IsCoweight ψ ↔ IsNonExpansive (X := X) (Y := ENNRealL) (fun x ↦ ⟨ψ x⟩) := by
  simp [isCoweight_iff, isNonExpansive_iff, add_comm]

/-- Characterization of coweights as distributors `⋆ ⇸ (X, d)` (main.tex, line 255). -/
theorem isCoweight_iff_isDistributor_punit {X : Type u} [QuasiMetricSpace X] (ψ : X → ℝ≥0∞) :
    IsCoweight ψ ↔ IsDistributor (X := PUnit) (Y := X) (fun _ x ↦ ψ x) := by
  constructor
  · intro h _ _ y y'
    simp only [qdist_punit, add_zero]
    exact (h y y').trans_eq (add_comm _ _)
  · intro h x y
    have hxy := h PUnit.unit PUnit.unit x y
    simpa [qdist_punit, add_comm] using hxy

/-- Bundled coweight `ψ : ⋆ ⇸ (X, d)` (main.tex, line 255). -/
@[ext]
structure Coweight (X : Type u) [QuasiMetricSpace X] where
  /-- Underlying function `X → ℝ≥0∞`. -/
  toFun : X → ℝ≥0∞
  /-- Coweight non-expansiveness `ψ y ≤ ψ x + qdist x y`. -/
  isCoweight' : IsCoweight toFun

instance instFunLikeCoweight (X : Type u) [QuasiMetricSpace X] : FunLike (Coweight X) X ℝ≥0∞ where
  coe ψ := ψ.toFun
  coe_injective ψ₁ ψ₂ h := by cases ψ₁; cases ψ₂; congr

@[ext]
theorem Coweight.ext' {X : Type u} [QuasiMetricSpace X] {ψ₁ ψ₂ : Coweight X}
    (h : ∀ x : X, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h

theorem Coweight.le_add_qdist {X : Type u} [QuasiMetricSpace X] (ψ : Coweight X) (x y : X) :
    ψ y ≤ ψ x + qdist x y :=
  ψ.isCoweight' x y

/-- Representable coweight `d(x, -)` for `x : X`. -/
def Coweight.rep {X : Type u} [QuasiMetricSpace X] (x : X) : Coweight X where
  toFun y := qdist x y
  isCoweight' y z := qdist_triangle x y z

@[simp]
theorem Coweight.rep_apply {X : Type u} [QuasiMetricSpace X] (x y : X) :
    Coweight.rep x y = qdist x y := by rfl

/-- `a : X` is a *limit of `f : K → X` weighted by `ψ : Coweight K`* (`lim_ψ f`) if
`qdist x a = ⨆ k, (qdist x (f k) - ψ k)` for all `x : X` (main.tex, line 257). -/
def IsWeightedLimit {K : Type u} {X : Type v} [QuasiMetricSpace K] [QuasiMetricSpace X]
    (f : NonExpansiveMap K X) (ψ : Coweight K) (a : X) : Prop :=
  ∀ x : X, qdist x a = ⨆ k : K, (qdist x (f k) - ψ k)

@[simp, grind =]
theorem isWeightedLimit_iff {K : Type u} {X : Type v} [QuasiMetricSpace K] [QuasiMetricSpace X]
    {f : NonExpansiveMap K X} {ψ : Coweight K} {a : X} :
    IsWeightedLimit f ψ a ↔ ∀ x : X, qdist x a = ⨆ k : K, (qdist x (f k) - ψ k) := Iff.rfl

/-- Explicit `powerDist` (`ρ_K`) formulation of `IsWeightedLimit`:
`qdist x a = ρ_K(ψ, d_X(x, f(-)))` (main.tex, line 257). -/
theorem isWeightedLimit_iff_powerDist {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X]
    (f : NonExpansiveMap K X) (ψ : Coweight K) (a : X) :
    IsWeightedLimit f ψ a ↔ ∀ x : X, qdist x a = powerDist ψ (fun k ↦ qdist x (f k)) :=
  Iff.rfl

theorem IsWeightedLimit.qdist_eq {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X]
    {f : NonExpansiveMap K X} {ψ : Coweight K} {a : X}
    (ha : IsWeightedLimit f ψ a) (x : X) :
    qdist x a = ⨆ k : K, (qdist x (f k) - ψ k) := ha x

theorem IsWeightedLimit.unique {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X]
    {f : NonExpansiveMap K X} {ψ : Coweight K} {a₁ a₂ : X}
    (h₁ : IsWeightedLimit f ψ a₁) (h₂ : IsWeightedLimit f ψ a₂) : a₁ = a₂ := by
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [h₂.qdist_eq a₁, ← h₁.qdist_eq a₁, qdist_self]
  · rw [h₁.qdist_eq a₂, ← h₂.qdist_eq a₂, qdist_self]

/-- Limit of the identity map `1_X` weighted by `ψ : Coweight X` (`lim ψ`, main.tex line 265). -/
def IsCoweightLimit {X : Type u} [QuasiMetricSpace X] (ψ : Coweight X) (a : X) : Prop :=
  ∀ x : X, qdist x a = ⨆ y : X, (qdist x y - ψ y)

@[simp, grind =]
theorem isCoweightLimit_iff {X : Type u} [QuasiMetricSpace X] {ψ : Coweight X} {a : X} :
    IsCoweightLimit ψ a ↔ ∀ x : X, qdist x a = ⨆ y : X, (qdist x y - ψ y) := Iff.rfl

theorem isCoweightLimit_iff_weightedLimit {X : Type u} [QuasiMetricSpace X]
    (ψ : Coweight X) (a : X) :
    IsCoweightLimit ψ a ↔ IsWeightedLimit (NonExpansiveMap.id X) ψ a := Iff.rfl

/-- A quasi-metric space `(X, d)` is *complete* if all weighted limits of non-expansive maps to
`X` exist (main.tex, line 259). -/
def IsComplete (X : Type u) [QuasiMetricSpace X] : Prop :=
  ∀ ⦃K : Type u⦄ [QuasiMetricSpace K] (f : NonExpansiveMap K X) (ψ : Coweight K),
    ∃ a : X, IsWeightedLimit f ψ a

theorem isComplete_iff_forall_coweight {X : Type u} [QuasiMetricSpace X] :
    IsComplete X ↔ ∀ ψ : Coweight X, ∃ a : X, IsCoweightLimit ψ a := by
  constructor
  · intro hc ψ
    exact hc (NonExpansiveMap.id X) ψ
  · intro hcw K _ f ψ
    let ψ_X : Coweight X :=
      { toFun := fun x ↦ ⨅ k : K, (ψ k + qdist (f k) x)
        isCoweight' := fun x₁ x₂ ↦ by
          have hle : (⨅ k : K, (ψ k + qdist (f k) x₂)) ≤
              ⨅ k : K, ((ψ k + qdist (f k) x₁) + qdist x₁ x₂) := by
            refine iInf_mono fun k ↦ ?_
            calc
              ψ k + qdist (f k) x₂ ≤ ψ k + (qdist (f k) x₁ + qdist x₁ x₂) :=
                add_le_add le_rfl (qdist_triangle _ _ _)
              _ = (ψ k + qdist (f k) x₁) + qdist x₁ x₂ := (add_assoc _ _ _).symm
          simpa [ENNReal.iInf_add] using hle }
    obtain ⟨a, ha⟩ := hcw ψ_X
    refine ⟨a, fun x ↦ ?_⟩
    rw [ha x]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun y ↦ tsub_le_iff_left.mpr ?_
      have hgoal : qdist x y ≤ (⨆ k : K, (qdist x (f k) - ψ k)) +
          ⨅ k : K, (ψ k + qdist (f k) y) := by
        rw [ENNReal.add_iInf]
        refine le_iInf fun k ↦ ?_
        have hfk : qdist x (f k) ≤ (⨆ k' : K, (qdist x (f k') - ψ k')) + ψ k :=
          le_tsub_add.trans (add_le_add (le_iSup (fun k' ↦ qdist x (f k') - ψ k') k) le_rfl)
        calc
          qdist x y ≤ qdist x (f k) + qdist (f k) y := qdist_triangle _ _ _
          _ ≤ ((⨆ k' : K, (qdist x (f k') - ψ k')) + ψ k) + qdist (f k) y :=
            add_le_add hfk le_rfl
          _ = (⨆ k' : K, (qdist x (f k') - ψ k')) + (ψ k + qdist (f k) y) := by ac_rfl
      have hψy : ψ_X y = ⨅ k : K, (ψ k + qdist (f k) y) := rfl
      rw [hψy]
      exact hgoal.trans_eq (add_comm _ _)
    · refine iSup_le fun k ↦ ?_
      refine le_trans ?_ (le_iSup (fun y ↦ qdist x y - ψ_X y) (f k))
      refine tsub_le_tsub le_rfl ?_
      exact (iInf_le _ k).trans_eq (by simp)

/-- A quasi-metric space is cocomplete if and only if it is complete (Stubbe 2005;
main.tex, line 259). -/
theorem isCocomplete_iff_isComplete {X : Type u} [QuasiMetricSpace X] :
    IsCocomplete X ↔ IsComplete X := by
  rw [isCocomplete_iff_forall_weight, isComplete_iff_forall_coweight]
  constructor
  · intro hcc ψ
    let φ : Weight X :=
      { toFun := fun y ↦ ⨆ x : X, (qdist y x - ψ x)
        isWeight' := fun y₁ y₂ ↦ iSup_le fun x ↦ tsub_le_iff_left.mpr <| by
          have h1 : qdist y₁ x ≤ qdist y₂ x + qdist y₁ y₂ :=
            (qdist_triangle y₁ y₂ x).trans_eq (add_comm _ _)
          have h2 : qdist y₂ x ≤ (⨆ x' : X, (qdist y₂ x' - ψ x')) + ψ x :=
            le_tsub_add.trans (add_le_add (le_iSup (fun x' ↦ qdist y₂ x' - ψ x') x) le_rfl)
          calc
            qdist y₁ x ≤ ((⨆ x' : X, (qdist y₂ x' - ψ x')) + ψ x) + qdist y₁ y₂ :=
              h1.trans (add_le_add h2 le_rfl)
            _ = ψ x + ((⨆ x' : X, (qdist y₂ x' - ψ x')) + qdist y₁ y₂) := by ac_rfl }
    obtain ⟨a, ha⟩ := hcc φ
    refine ⟨a, fun x ↦ ?_⟩
    refine le_antisymm ?_ ?_
    · have hzero : qdist φ (Weight.rep a) = 0 := by
        rw [← ha a, qdist_self]
      rw [qdist_weight, ← nonpos_iff_eq_zero, iSup_le_iff] at hzero
      exact tsub_eq_zero_iff_le.mp (nonpos_iff_eq_zero.mp (hzero x))
    · refine iSup_le fun y ↦ tsub_le_iff_left.mpr ?_
      have h_ay : qdist a y ≤ ψ y := by
        rw [ha y, qdist_weight]
        refine iSup_le fun w ↦ tsub_le_iff_left.mpr ?_
        exact le_tsub_add.trans (add_le_add (le_iSup (fun u ↦ qdist w u - ψ u) y) le_rfl)
      exact (qdist_triangle x a y).trans
        ((add_le_add le_rfl h_ay).trans_eq (add_comm (qdist x a) (ψ y)))
  · intro hc φ
    let ψ : Coweight X :=
      { toFun := fun y ↦ ⨆ x : X, (qdist x y - φ x)
        isCoweight' := fun y₁ y₂ ↦ iSup_le fun x ↦ tsub_le_iff_left.mpr <| by
          have h1 : qdist x y₂ ≤ qdist x y₁ + qdist y₁ y₂ := qdist_triangle x y₁ y₂
          have h2 : qdist x y₁ ≤ (⨆ x' : X, (qdist x' y₁ - φ x')) + φ x :=
            le_tsub_add.trans (add_le_add (le_iSup (fun x' ↦ qdist x' y₁ - φ x') x) le_rfl)
          calc
            qdist x y₂ ≤ ((⨆ x' : X, (qdist x' y₁ - φ x')) + φ x) + qdist y₁ y₂ :=
              h1.trans (add_le_add h2 le_rfl)
            _ = φ x + ((⨆ x' : X, (qdist x' y₁ - φ x')) + qdist y₁ y₂) := by ac_rfl }
    obtain ⟨b, hb⟩ := hc ψ
    refine ⟨b, fun x ↦ ?_⟩
    rw [qdist_weight]
    refine le_antisymm ?_ ?_
    · have hzero : qdist b b = ⨆ y : X, (qdist b y - ψ y) := hb b
      rw [qdist_self, eq_comm, ← nonpos_iff_eq_zero, iSup_le_iff] at hzero
      exact tsub_eq_zero_iff_le.mp (nonpos_iff_eq_zero.mp (hzero x))
    · refine iSup_le fun y ↦ tsub_le_iff_left.mpr ?_
      have h_yb : qdist y b ≤ φ y := by
        rw [hb y]
        refine iSup_le fun w ↦ tsub_le_iff_left.mpr ?_
        exact le_tsub_add.trans (add_le_add (le_iSup (fun u ↦ qdist u w - φ u) y) le_rfl)
      exact (qdist_triangle y b x).trans (add_le_add h_yb le_rfl)

/-! ### Example 3.2: Cocompleteness and Completeness of `(𝒫 X, ρ_X)`, and the Presheaf Monad -/

/-- Explicit colimit formula in `Weight X` (`colim Φ = ⨅ φ, Φ φ + φ`; Example 3.2,
main.tex line 263). -/
noncomputable def Weight.colimWeight {X : Type u} [QuasiMetricSpace X] (Φ : Weight (Weight X)) :
    Weight X where
  toFun x := ⨅ φ : Weight X, (Φ φ + φ x)
  isWeight' x y := by
    have hle : (⨅ φ : Weight X, (Φ φ + φ x)) ≤
        ⨅ φ : Weight X, ((Φ φ + φ y) + qdist x y) := by
      refine iInf_mono fun φ ↦ ?_
      exact (add_le_add le_rfl (φ.le_add_qdist x y)).trans_eq (add_assoc _ _ _).symm
    simpa [ENNReal.iInf_add] using hle

@[simp]
theorem Weight.colimWeight_apply {X : Type u} [QuasiMetricSpace X] (Φ : Weight (Weight X))
    (x : X) : Weight.colimWeight Φ x = ⨅ φ : Weight X, (Φ φ + φ x) := by rfl

/-- **Example 3.2(1)** (main.tex, line 263): `Weight.colimWeight Φ` is the colimit of `Φ` in
`Weight X`. -/
theorem Weight.isWeightColimit_colimWeight {X : Type u} [QuasiMetricSpace X]
    (Φ : Weight (Weight X)) :
    IsWeightColimit Φ (Weight.colimWeight Φ) := by
  intro ψ
  rw [qdist_weight, qdist_weight]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ tsub_le_iff_left.mpr ?_
    rw [Weight.colimWeight_apply]
    refine le_trans ?_ (add_comm (⨆ φ : Weight X, (Weight.rep (X := Weight X) ψ φ - Φ φ))
      (⨅ φ : Weight X, (Φ φ + φ x))).le
    rw [ENNReal.add_iInf]
    refine le_iInf fun φ ↦ ?_
    have hψ_le : ψ x ≤ qdist φ ψ + φ x := by
      rw [qdist_weight]
      exact le_tsub_add.trans (add_le_add (le_iSup (fun y ↦ ψ y - φ y) x) le_rfl)
    have hq_le : qdist φ ψ ≤
        (⨆ φ' : Weight X, (Weight.rep (X := Weight X) ψ φ' - Φ φ')) + Φ φ := by
      have hsub : qdist φ ψ - Φ φ ≤
          ⨆ φ' : Weight X, (Weight.rep (X := Weight X) ψ φ' - Φ φ') :=
        le_iSup (fun φ' ↦ Weight.rep (X := Weight X) ψ φ' - Φ φ') φ
      exact le_tsub_add.trans (add_le_add hsub le_rfl)
    calc
      ψ x ≤ qdist φ ψ + φ x := hψ_le
      _ ≤ ((⨆ φ' : Weight X, (Weight.rep (X := Weight X) ψ φ' - Φ φ')) + Φ φ) + φ x :=
        add_le_add hq_le le_rfl
      _ = (⨆ φ' : Weight X, (Weight.rep (X := Weight X) ψ φ' - Φ φ')) + (Φ φ + φ x) :=
        add_assoc _ _ _
  · refine iSup_le fun φ ↦ tsub_le_iff_left.mpr ?_
    refine le_trans ?_ (add_comm (⨆ x : X, (ψ x - Weight.colimWeight Φ x)) (Φ φ)).le
    change Weight.rep (X := Weight X) ψ φ ≤ (⨆ x : X, (ψ x - Weight.colimWeight Φ x)) + Φ φ
    rw [Weight.rep_apply, qdist_weight]
    refine iSup_le fun x ↦ tsub_le_iff_left.mpr ?_
    have hcolim_le : Weight.colimWeight Φ x ≤ Φ φ + φ x := iInf_le _ φ
    have hψx : ψ x ≤ (⨆ y : X, (ψ y - Weight.colimWeight Φ y)) + Weight.colimWeight Φ x :=
      le_tsub_add.trans
        (add_le_add (le_iSup (fun y ↦ ψ y - Weight.colimWeight Φ y) x) le_rfl)
    calc
      ψ x ≤ (⨆ y : X, (ψ y - Weight.colimWeight Φ y)) + (Φ φ + φ x) :=
        hψx.trans (add_le_add le_rfl hcolim_le)
      _ = φ x + ((⨆ y : X, (ψ y - Weight.colimWeight Φ y)) + Φ φ) := by ac_rfl

/-- Explicit limit formula in `Weight X` (`lim Ψ = ⨆ φ, φ - Ψ φ`; Example 3.2,
main.tex line 265). -/
noncomputable def Weight.limCoweight {X : Type u} [QuasiMetricSpace X] (Ψ : Coweight (Weight X)) :
    Weight X where
  toFun x := ⨆ φ : Weight X, (φ x - Ψ φ)
  isWeight' x y := iSup_le fun φ ↦ tsub_le_iff_left.mpr <| by
    have h1 : φ x ≤ φ y + qdist x y := φ.le_add_qdist x y
    have h2 : φ y ≤ (⨆ φ' : Weight X, (φ' y - Ψ φ')) + Ψ φ :=
      le_tsub_add.trans (add_le_add (le_iSup (fun φ' ↦ φ' y - Ψ φ') φ) le_rfl)
    calc
      φ x ≤ ((⨆ φ' : Weight X, (φ' y - Ψ φ')) + Ψ φ) + qdist x y :=
        h1.trans (add_le_add h2 le_rfl)
      _ = Ψ φ + ((⨆ φ' : Weight X, (φ' y - Ψ φ')) + qdist x y) := by ac_rfl

@[simp]
theorem Weight.limCoweight_apply {X : Type u} [QuasiMetricSpace X] (Ψ : Coweight (Weight X))
    (x : X) : Weight.limCoweight Ψ x = ⨆ φ : Weight X, (φ x - Ψ φ) := by rfl

/-- **Example 3.2(2)** (main.tex, line 265): `Weight.limCoweight Ψ` is the limit of `Ψ` in
`Weight X`. -/
theorem Weight.isCoweightLimit_limCoweight {X : Type u} [QuasiMetricSpace X]
    (Ψ : Coweight (Weight X)) :
    IsCoweightLimit Ψ (Weight.limCoweight Ψ) := by
  intro χ
  rw [qdist_weight]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ tsub_le_iff_left.mpr ?_
    refine le_trans ?_ (add_comm (⨆ φ : Weight X, (qdist χ φ - Ψ φ)) (χ x)).le
    refine iSup_le fun φ ↦ tsub_le_iff_left.mpr ?_
    have hφx : φ x ≤ qdist χ φ + χ x := by
      rw [qdist_weight]
      exact le_tsub_add.trans (add_le_add (le_iSup (fun y ↦ φ y - χ y) x) le_rfl)
    have hq_le : qdist χ φ ≤ (⨆ φ' : Weight X, (qdist χ φ' - Ψ φ')) + Ψ φ :=
      le_tsub_add.trans (add_le_add (le_iSup (fun φ' ↦ qdist χ φ' - Ψ φ') φ) le_rfl)
    calc
      φ x ≤ ((⨆ φ' : Weight X, (qdist χ φ' - Ψ φ')) + Ψ φ) + χ x :=
        hφx.trans (add_le_add hq_le le_rfl)
      _ = Ψ φ + ((⨆ φ' : Weight X, (qdist χ φ' - Ψ φ')) + χ x) := by ac_rfl
  · refine iSup_le fun φ ↦ tsub_le_iff_left.mpr ?_
    rw [qdist_weight]
    refine iSup_le fun x ↦ tsub_le_iff_left.mpr ?_
    have h1 : φ x ≤ Weight.limCoweight Ψ x + Ψ φ :=
      le_tsub_add.trans (add_le_add (le_iSup (fun φ' ↦ φ' x - Ψ φ') φ) le_rfl)
    have h2 : Weight.limCoweight Ψ x ≤ (⨆ y : X, (Weight.limCoweight Ψ y - χ y)) + χ x :=
      le_tsub_add.trans
        (add_le_add (le_iSup (fun y ↦ Weight.limCoweight Ψ y - χ y) x) le_rfl)
    calc
      φ x ≤ ((⨆ y : X, (Weight.limCoweight Ψ y - χ y)) + χ x) + Ψ φ :=
        h1.trans (add_le_add h2 le_rfl)
      _ = χ x + (Ψ φ + ⨆ y : X, (Weight.limCoweight Ψ y - χ y)) := by ac_rfl

/-- `(𝒫 X, ρ_X)` is cocomplete (Example 3.2, main.tex line 261). -/
theorem isCocomplete_weight (X : Type u) [QuasiMetricSpace X] : IsCocomplete (Weight X) := by
  rw [isCocomplete_iff_forall_weight]
  intro Φ
  exact ⟨Weight.colimWeight Φ, Weight.isWeightColimit_colimWeight Φ⟩

/-- `(𝒫 X, ρ_X)` is complete (Example 3.2, main.tex line 265). -/
theorem isComplete_weight (X : Type u) [QuasiMetricSpace X] : IsComplete (Weight X) := by
  rw [isComplete_iff_forall_coweight]
  intro Ψ
  exact ⟨Weight.limCoweight Ψ, Weight.isCoweightLimit_limCoweight Ψ⟩

/-- Left adjoint multiplication map `m_X : 𝒫² X → 𝒫 X` given by
`Φ ↦ ⨅ φ, Φ φ + φ` (main.tex, line 269). -/
noncomputable def presheafMulMap (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap (Weight (Weight X)) (Weight X) where
  toFun := Weight.colimWeight
  nonExpansive' Φ₁ Φ₂ := by
    rw [Weight.isWeightColimit_colimWeight Φ₁ (Weight.colimWeight Φ₂)]
    have htri := qdist_triangle Φ₁ Φ₂ (Weight.rep (Weight.colimWeight Φ₂))
    have hzero : qdist Φ₂ (Weight.rep (Weight.colimWeight Φ₂)) = 0 := by
      rw [← Weight.isWeightColimit_colimWeight Φ₂ (Weight.colimWeight Φ₂), qdist_self]
    rw [hzero, add_zero] at htri
    exact htri

@[simp]
theorem presheafMulMap_apply {X : Type u} [QuasiMetricSpace X] (Φ : Weight (Weight X)) :
    presheafMulMap X Φ = Weight.colimWeight Φ := by rfl

theorem presheafMulMap_isLeftAdjoint (X : Type u) [QuasiMetricSpace X] :
    IsLeftAdjointMap (presheafMulMap X) (yonedaEmb (Weight X)) :=
  fun Φ ψ ↦ Weight.isWeightColimit_colimWeight Φ ψ

/-- Naturality equation for `presheafMulMap` (`f^→ (colim Φ) = colim ((f^→)^→ Φ)`). -/
theorem presheafMulMap_naturality {X Y : Type u} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) (Φ : Weight (Weight X)) :
    Weight.pushforward f (presheafMulMap X Φ) =
      presheafMulMap Y (Weight.pushforward (Weight.pushforward f) Φ) := by
  ext y
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ψ ↦ ?_
    rw [presheafMulMap_apply, Weight.pushforward_apply, Weight.pushforward_apply, ENNReal.iInf_add]
    refine le_iInf fun φ ↦ ?_
    have hinf_le : (⨅ x : X, (qdist y (f x) + Weight.colimWeight Φ x)) ≤
        (⨅ x : X, (qdist y (f x) + φ x)) + Φ φ := by
      rw [ENNReal.iInf_add]
      refine iInf_mono fun x ↦ ?_
      have hcol := iInf_le (fun φ' : Weight X ↦ Φ φ' + φ' x) φ
      calc
        qdist y (f x) + Weight.colimWeight Φ x
            ≤ qdist y (f x) + (Φ φ + φ x) := add_le_add le_rfl hcol
        _ = (qdist y (f x) + φ x) + Φ φ := by ac_rfl
    have hq : (⨅ x : X, (qdist y (f x) + φ x)) ≤ qdist ψ (Weight.pushforward f φ) + ψ y := by
      change Weight.pushforward f φ y ≤ qdist ψ (Weight.pushforward f φ) + ψ y
      rw [qdist_weight]
      exact le_tsub_add.trans
        (add_le_add (le_iSup (fun y' ↦ Weight.pushforward f φ y' - ψ y') y) le_rfl)
    calc
      ⨅ x : X, (qdist y (f x) + Weight.colimWeight Φ x)
          ≤ (⨅ x : X, (qdist y (f x) + φ x)) + Φ φ := hinf_le
      _ ≤ (qdist ψ (Weight.pushforward f φ) + ψ y) + Φ φ := add_le_add hq le_rfl
      _ = (qdist ψ (Weight.pushforward f φ) + Φ φ) + ψ y := by ac_rfl
  · refine le_iInf fun x ↦ ?_
    rw [presheafMulMap_apply, Weight.colimWeight_apply]
    change ⨅ φ : Weight Y, (Weight.pushforward (Weight.pushforward f) Φ φ + φ y) ≤
      qdist y (f x) + ⨅ φ : Weight X, (Φ φ + φ x)
    rw [ENNReal.add_iInf]
    refine le_iInf fun φ ↦ ?_
    refine (iInf_le _ (Weight.pushforward f φ)).trans ?_
    have h1 : Weight.pushforward (Weight.pushforward f) Φ (Weight.pushforward f φ) ≤ Φ φ :=
      (iInf_le _ φ).trans_eq (by simp)
    have h2 : Weight.pushforward f φ y ≤ qdist y (f x) + φ x := iInf_le _ x
    exact (add_le_add h1 h2).trans_eq (by ac_rfl)

/-- Associativity equation for `presheafMulMap` (`colim (colim Ξ) = colim ((m_X)^→ Ξ)`). -/
theorem presheafMulMap_assoc {X : Type u} [QuasiMetricSpace X]
    (Ξ : Weight (Weight (Weight X))) :
    presheafMulMap X (presheafMulMap (Weight X) Ξ) =
      presheafMulMap X (Weight.pushforward (presheafMulMap X) Ξ) := by
  ext x
  refine le_antisymm ?_ ?_
  · refine le_iInf fun φ ↦ ?_
    rw [presheafMulMap_apply, Weight.pushforward_apply, ENNReal.iInf_add]
    refine le_iInf fun Φ ↦ ?_
    have hstep1 : Weight.colimWeight (Weight.colimWeight Ξ) x ≤
        Ξ Φ + Weight.colimWeight Φ x := by
      change (⨅ ψ : Weight X, (Weight.colimWeight Ξ ψ + ψ x)) ≤
        Ξ Φ + ⨅ ψ : Weight X, (Φ ψ + ψ x)
      rw [ENNReal.add_iInf]
      refine iInf_mono fun ψ ↦ ?_
      have hΞ : Weight.colimWeight Ξ ψ ≤ Ξ Φ + Φ ψ := iInf_le _ Φ
      exact (add_le_add hΞ le_rfl).trans_eq (add_assoc _ _ _)
    have hstep2 : Weight.colimWeight Φ x ≤ qdist φ (Weight.colimWeight Φ) + φ x := by
      rw [qdist_weight]
      exact le_tsub_add.trans
        (add_le_add (le_iSup (fun y ↦ Weight.colimWeight Φ y - φ y) x) le_rfl)
    calc
      Weight.colimWeight (Weight.colimWeight Ξ) x
          ≤ Ξ Φ + Weight.colimWeight Φ x := hstep1
      _ ≤ Ξ Φ + (qdist φ (Weight.colimWeight Φ) + φ x) := add_le_add le_rfl hstep2
      _ = (qdist φ (presheafMulMap X Φ) + Ξ Φ) + φ x := by
        simp only [presheafMulMap_apply]
        ac_rfl
  · refine le_iInf fun ψ ↦ ?_
    rw [presheafMulMap_apply, Weight.colimWeight_apply, presheafMulMap_apply,
      Weight.colimWeight_apply, ENNReal.iInf_add]
    refine le_iInf fun Φ ↦ ?_
    refine (iInf_le _ (Weight.colimWeight Φ)).trans ?_
    have h1 : Weight.pushforward (presheafMulMap X) Ξ (Weight.colimWeight Φ) ≤ Ξ Φ :=
      (iInf_le _ Φ).trans_eq (by simp [presheafMulMap_apply])
    have h2 : Weight.colimWeight Φ x ≤ Φ ψ + ψ x := iInf_le _ ψ
    exact (add_le_add h1 h2).trans_eq (add_assoc _ _ _).symm

/-- Left unit law `(m_X ∘ y_{𝒫 X}) = id_{𝒫 X}`: `colim (y_{𝒫 X} φ) = φ`. -/
theorem Weight.colimWeight_rep {X : Type u} [QuasiMetricSpace X] (φ : Weight X) :
    Weight.colimWeight (Weight.rep φ) = φ := by
  ext x
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ φ).trans_eq ?_
    simp
  · refine le_iInf fun ψ ↦ ?_
    rw [Weight.rep_apply, qdist_weight]
    exact le_tsub_add.trans (add_le_add (le_iSup (fun y ↦ φ y - ψ y) x) le_rfl)

/-- Right unit law `(m_X ∘ 𝒫 y_X) = id_{𝒫 X}`: `colim (y_X^→ φ) = φ`. -/
theorem Weight.colimWeight_pushforward_yoneda {X : Type u} [QuasiMetricSpace X] (φ : Weight X) :
    Weight.colimWeight (Weight.pushforward (yonedaEmb X) φ) = φ := by
  ext x
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ (Weight.rep x)).trans ?_
    have hy : Weight.pushforward (yonedaEmb X) φ (Weight.rep x) ≤ φ x :=
      (iInf_le _ x).trans_eq (by simp [yonedaEmb_apply])
    have hy' : Weight.pushforward (yonedaEmb X) φ (Weight.rep x) + 0 ≤ φ x := by
      simpa using hy
    simpa [Weight.rep_apply] using hy'
  · refine le_iInf fun ψ ↦ ?_
    rw [Weight.pushforward_apply, ENNReal.iInf_add]
    refine le_iInf fun y ↦ ?_
    have h1 : φ x ≤ φ y + qdist x y := φ.le_add_qdist x y
    have h2 : qdist x y ≤ ψ x + qdist ψ (Weight.rep y) := by
      rw [qdist_weight]
      have hyx : qdist x y - ψ x ≤ ⨆ z : X, (Weight.rep y z - ψ z) := by
        simpa [Weight.rep_apply] using le_iSup (fun z ↦ qdist z y - ψ z) x
      exact (le_tsub_add.trans (add_le_add hyx le_rfl)).trans_eq (add_comm _ _)
    calc
      φ x ≤ φ y + (ψ x + qdist ψ (Weight.rep y)) := h1.trans (add_le_add le_rfl h2)
      _ = (qdist ψ (yonedaEmb X y) + φ y) + ψ x := by
        simp only [yonedaEmb_apply]
        ac_rfl

/-- Presheaf functor `𝒫 : QMet ⥤ QMet` (main.tex, line 247). -/
@[expose] noncomputable def presheafFunctor : QMet.{u} ⥤ QMet.{u} where
  obj X := QMet.of (Weight X)
  map f := QMet.ofHom (Weight.pushforward (QMet.homToMap f))
  map_id X := QMet.hom_ext fun φ ↦
    congrArg (fun m ↦ m φ) (Weight.pushforward_id X.carrier)
  map_comp f g := QMet.hom_ext fun φ ↦
    congrArg (fun m ↦ m φ) (Weight.pushforward_comp (QMet.homToMap g) (QMet.homToMap f))

@[simp]
theorem presheafFunctor_obj_coe (X : QMet.{u}) :
    (presheafFunctor.obj X : Type u) = Weight X := by rfl

@[simp]
theorem presheafFunctor_map_apply {X Y : QMet.{u}} (f : X ⟶ Y) (φ : Weight X) :
    QMet.homToMap (presheafFunctor.map f) φ = Weight.pushforward (QMet.homToMap f) φ := by rfl

/-- Natural transformation `y : Id ⟶ 𝒫` given by the Yoneda embedding (main.tex, line 268). -/
@[expose] noncomputable def yonedaNatTrans : 𝟭 QMet.{u} ⟶ presheafFunctor.{u} where
  app X := QMet.ofHom (yonedaEmb X)
  naturality {_ _} f := QMet.hom_ext fun x ↦ by
    change Weight.rep (QMet.homToMap f x) = Weight.pushforward (QMet.homToMap f) (Weight.rep x)
    exact (Weight.pushforward_rep (QMet.homToMap f) x).symm

theorem yonedaNatTrans_app_apply (X : QMet.{u}) (x : X) :
    QMet.homToMap (yonedaNatTrans.app X) x = Weight.rep x := by
  change Weight.rep x = Weight.rep x
  rfl

/-- Natural transformation `m : 𝒫² ⟶ 𝒫` (monad multiplication; main.tex, line 269). -/
@[expose] noncomputable def presheafMul :
    presheafFunctor.{u} ⋙ presheafFunctor.{u} ⟶ presheafFunctor.{u} where
  app X := QMet.ofHom (presheafMulMap X)
  naturality {_ _} f := QMet.hom_ext fun Φ ↦ by
    change presheafMulMap _ (Weight.pushforward (Weight.pushforward (QMet.homToMap f)) Φ) =
      Weight.pushforward (QMet.homToMap f) (presheafMulMap _ Φ)
    exact (presheafMulMap_naturality (QMet.homToMap f) Φ).symm

theorem presheafMul_app_apply (X : QMet.{u}) (Φ : Weight (Weight X)) :
    QMet.homToMap (presheafMul.app X) Φ = Weight.colimWeight Φ := by
  change Weight.colimWeight Φ = Weight.colimWeight Φ
  rfl

/-- **The presheaf monad** `ℙ = (𝒫, m, y)` on `QMet` (main.tex, line 270). -/
@[expose] noncomputable def presheafMonad : CategoryTheory.Monad QMet.{u} where
  toFunctor := presheafFunctor.{u}
  η := yonedaNatTrans.{u}
  μ := presheafMul.{u}
  assoc X := QMet.hom_ext fun Ξ ↦ by
    change presheafMulMap X (Weight.pushforward (presheafMulMap X) Ξ) =
      presheafMulMap X (presheafMulMap (Weight X) Ξ)
    exact (presheafMulMap_assoc (X := X) Ξ).symm
  left_unit X := QMet.hom_ext fun φ ↦ by
    change Weight.colimWeight (Weight.rep φ) = φ
    exact Weight.colimWeight_rep φ
  right_unit X := QMet.hom_ext fun φ ↦ by
    change Weight.colimWeight (Weight.pushforward (yonedaEmb X) φ) = φ
    exact Weight.colimWeight_pushforward_yoneda φ

@[simp]
theorem presheafMonad_obj_coe (X : QMet.{u}) :
    ((presheafMonad : QMet.{u} ⥤ QMet.{u}).obj X : Type u) = Weight X := by rfl

@[simp]
theorem presheafMonad_map_apply {X Y : QMet.{u}} (f : X ⟶ Y) (φ : Weight X) :
    QMet.homToMap ((presheafMonad : QMet.{u} ⥤ QMet.{u}).map f) φ =
      Weight.pushforward (QMet.homToMap f) φ := by rfl

theorem presheafMonad_eta_app_apply (X : QMet.{u}) (x : X) :
    QMet.homToMap (presheafMonad.η.app X) x = Weight.rep x := by
  change Weight.rep x = Weight.rep x
  rfl

theorem presheafMonad_mu_app_apply (X : QMet.{u}) (Φ : Weight (Weight X)) :
    QMet.homToMap (presheafMonad.μ.app X) Φ = Weight.colimWeight Φ := by
  change Weight.colimWeight Φ = Weight.colimWeight Φ
  rfl

/-- `ENNRealR` (`([0, ∞], d_R)`, Example 2.1) is cocomplete, with `colim φ = ⨆ x, (x - φ x)`. -/
theorem isCocomplete_ennrealR : IsCocomplete ENNRealR := by
  rw [isCocomplete_iff_forall_weight]
  intro φ
  refine ⟨⟨⨆ x : ENNRealR, (x.val - φ x)⟩, fun y ↦ ?_⟩
  rw [qdist_ennrealR, qdist_weight]
  refine le_antisymm ?_ ?_
  · rw [tsub_le_iff_right, iSup_le_iff]
    intro x
    rw [tsub_le_iff_right]
    have hsub : (x.val - y.val) - φ x ≤ ⨆ z : ENNRealR, (Weight.rep y z - φ z) :=
      le_iSup (fun z : ENNRealR ↦ Weight.rep y z - φ z) x
    have h1 : x.val - y.val ≤ (⨆ z : ENNRealR, (Weight.rep y z - φ z)) + φ x :=
      le_tsub_add.trans (add_le_add hsub le_rfl)
    calc
      x.val ≤ (x.val - y.val) + y.val := le_tsub_add
      _ ≤ ((⨆ z : ENNRealR, (Weight.rep y z - φ z)) + φ x) + y.val := add_le_add h1 le_rfl
      _ = ((⨆ z : ENNRealR, (Weight.rep y z - φ z)) + y.val) + φ x := by ac_rfl
  · refine iSup_le fun x ↦ ?_
    rw [Weight.rep_apply, qdist_ennrealR]
    refine tsub_le_iff_right.mpr ?_
    rw [tsub_le_iff_right]
    have h1 : x.val ≤ (x.val - φ x) + φ x := le_tsub_add
    have h2 : x.val - φ x ≤ ⨆ z : ENNRealR, (z.val - φ z) :=
      le_iSup (fun z : ENNRealR ↦ z.val - φ z) x
    have h3 : ⨆ z : ENNRealR, (z.val - φ z) ≤
        ((⨆ z : ENNRealR, (z.val - φ z)) - y.val) + y.val := le_tsub_add
    calc
      x.val ≤ (((⨆ z : ENNRealR, (z.val - φ z)) - y.val) + y.val) + φ x :=
        h1.trans (add_le_add (h2.trans h3) le_rfl)
      _ = (((⨆ z : ENNRealR, (z.val - φ z)) - y.val) + φ x) + y.val := by ac_rfl

/-- `ENNRealR` (`([0, ∞], d_R)`) is complete. -/
theorem isComplete_ennrealR : IsComplete ENNRealR :=
  isCocomplete_iff_isComplete.mp isCocomplete_ennrealR

/-- Non-vacuity witness for Section 3: `ENNRealR` is nontrivial, asymmetric, cocomplete, and
complete. -/
theorem nonvacuity_cocomplete_ennrealR :
    (qdist (⟨1⟩ : ENNRealR) ⟨0⟩ = 1 ∧ qdist (⟨0⟩ : ENNRealR) ⟨1⟩ = 0) ∧
      IsCocomplete ENNRealR ∧ IsComplete ENNRealR :=
  ⟨⟨by simp, by simp⟩, isCocomplete_ennrealR, isComplete_ennrealR⟩

end Papers.arxiv_2410_04674
