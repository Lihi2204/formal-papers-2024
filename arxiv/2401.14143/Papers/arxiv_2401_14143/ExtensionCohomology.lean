module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2401_14143.Extensions

import Mathlib.Tactic.Abel

/-!
# Extension Cohomology and Classification of Abelian Extensions

Second half of Section 5 of
Karmakar--Saraf--Singh (`arXiv:2401.14143v1`): equivalence of model extensions, split extensions,
coboundaries, `ExtCohomology₂ M` and `QuandleExtCohomology₂ M`, classification bijections,
unsectioned counterexamples on `Unit`, and `[Nontrivial]` non-vacuity benchmarks.

## Main declarations

* `IsFactorSet.{add, neg, sub}`, `IsQuandleFactorSet.{add, neg, sub}`, `extCoboundaryOf`,
  `IsExtCoboundary`, `IsExtCoboundary.{isFactorSet, isQuandleFactorSet}`.
* `modelExtension_isEquivalent_iff`, `modelExtension_isEquivalent_iff_same_extension`,
  `modelQuandleExtension_isEquivalent_iff`, `modelQuandleExtension_isEquivalent_iff_same_extension`.
* `SymRackExtension.IsSplit`, `SymRackExtension.isSplit_iff_exists_section_factorSet_zero`,
  `SymRackExtension.isSplit_iff_forall_section_coboundary`, `SymQuandleExtension.IsSplit`,
  `unsectionedIntExt`, `not_split_of_vacuous_section_counterexample`.
* `FactorSetSubgroup`, `ExtCoboundarySubgroup`, `ExtCohomology₂`, `QuandleFactorSetSubgroup`,
  `QuandleExtCoboundarySubgroup`, `QuandleExtCohomology₂`, `extCohomology₂EquivSectionedClasses`,
  `extCohomology₂EquivClassesOfSymmNe`, `quandleExtCohomology₂EquivSectionedClasses`,
  `quandleExtCohomology₂EquivClassesOfSymmNe`,
  `nonEquivalent_unsectioned_extensions_counterexample`,
  `nontrivial_extCohomology₂_trivialSwapBool`,
  `nontrivial_quandleExtCohomology₂_prodTrivialSwapBool`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 5 (`lines 691–721`): `modelExtension_isEquivalent_iff`,
    `modelExtension_isEquivalent_iff_same_extension`, `modelQuandleExtension_isEquivalent_iff`,
    `modelQuandleExtension_isEquivalent_iff_same_extension`.
  - Section 5 (`lines 723–735`): `SymRackExtension.IsSplit`,
    `SymRackExtension.isSplit_iff_exists_section_factorSet_zero`,
    `SymRackExtension.isSplit_iff_forall_section_coboundary`, `SymQuandleExtension.IsSplit`.
  - Section 5 (`lines 736–758`):
    `IsExtCoboundary`, `ExtCohomology₂`, `QuandleExtCohomology₂`,
    `extCohomology₂EquivSectionedClasses`, `extCohomology₂EquivClassesOfSymmNe`,
    `quandleExtCohomology₂EquivSectionedClasses`, `quandleExtCohomology₂EquivClassesOfSymmNe`.

## Formalization Notes

* Section 5, `\label{split}` (`lines 723–733`) and `\label{theorem ext cohom}` /
  `\label{theorem ext cohom quandle}` (`lines 742–758` of `arXiv:2401.14143v1`): over a base whose
  good involution has fixed points, an extension need not admit an involution-equivariant section.
  On `Unit` with `SymQuandleModule.trivial Unit ℤ`, `unsectionedIntExt` (`ρ_E(n) = 1 - n`) satisfies
  (E1)--(E3) and (F4) with no equivariant section: condition (3) of `\label{split}` holds vacuously
  while `(1)` and `(2)` fail (`not_split_of_vacuous_section_counterexample`), and both cohomology
  groups are subsingletons while `unsectionedIntExt` is not equivalent to the zero model extension
  (`nonEquivalent_unsectioned_extensions_counterexample`). Repaired via `HasEquivariantSection`.
-/

public section

namespace Papers.arxiv_2401_14143

open Quandle
open scoped Quandles

universe u v w

/-! ### Group Closure of Factor Sets, Coboundaries, and Section Differences -/

namespace IsFactorSet
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X} {σ τ : FactorSet M}
/-- Pointwise sum of factor sets satisfies `IsFactorSet M`. -/
theorem add (hσ : IsFactorSet M σ) (hτ : IsFactorSet M τ) : IsFactorSet M (σ + τ) := by
  refine isFactorSet_iff.mpr ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [Pi.add_apply, map_add]
    have h1 := congrArg₂ (· + ·) (hσ.f1 x y z) (hτ.f1 x y z); simp only [map_add] at h1
    calc σ (y ◃ x) z + τ (y ◃ x) z + (M.phi (y ◃ x) z (σ x y) + M.phi (y ◃ x) z (τ x y))
        = (σ (y ◃ x) z + M.phi (y ◃ x) z (σ x y)) + (τ (y ◃ x) z + M.phi (y ◃ x) z (τ x y)) := by
          abel
      _ = _ := h1
      _ = _ := by abel
  · simp only [Pi.add_apply, map_add, hσ.f2 x y, hτ.f2 x y]
  · simp only [Pi.add_apply, map_add, hσ.f3 x y, hτ.f3 x y, neg_add_rev]; abel
/-- Pointwise negation of a factor set satisfies `IsFactorSet M`. -/
theorem neg (hσ : IsFactorSet M σ) : IsFactorSet M (-σ) := by
  refine isFactorSet_iff.mpr ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [Pi.neg_apply, map_neg, map_add]
    have h1 := congrArg Neg.neg (hσ.f1 x y z); simp only [map_add, neg_add_rev] at h1
    exact (add_comm _ _).trans (h1.trans (by abel))
  · simp only [Pi.neg_apply, map_neg, hσ.f2 x y]
  · simp only [Pi.neg_apply, map_neg, hσ.f3 x y, neg_neg]
/-- Pointwise difference of factor sets satisfies `IsFactorSet M`. -/
theorem sub (hσ : IsFactorSet M σ) (hτ : IsFactorSet M τ) : IsFactorSet M (σ - τ) :=
  sub_eq_add_neg σ τ ▸ hσ.add hτ.neg
end IsFactorSet

namespace IsQuandleFactorSet
variable {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}
  {σ τ : FactorSet M.toSymRackModule}
/-- Pointwise sum preserves `IsQuandleFactorSet M`. -/
theorem add (hσ : IsQuandleFactorSet M σ) (hτ : IsQuandleFactorSet M τ) :
    IsQuandleFactorSet M (σ + τ) :=
  isQuandleFactorSet_iff.mpr
    ⟨hσ.isFactorSet.add hτ.isFactorSet, fun x ↦ by simp [hσ.diag_zero x, hτ.diag_zero x]⟩
/-- Pointwise negation preserves `IsQuandleFactorSet M`. -/
theorem neg (hσ : IsQuandleFactorSet M σ) : IsQuandleFactorSet M (-σ) :=
  isQuandleFactorSet_iff.mpr ⟨hσ.isFactorSet.neg, fun x ↦ by simp [hσ.diag_zero x]⟩
/-- Pointwise difference preserves `IsQuandleFactorSet M`. -/
theorem sub (hσ : IsQuandleFactorSet M σ) (hτ : IsQuandleFactorSet M τ) :
    IsQuandleFactorSet M (σ - τ) := sub_eq_add_neg σ τ ▸ hσ.add hτ.neg
end IsQuandleFactorSet

/-- Coboundary operator `(x, y) ↦ ϕ_{x,y}(v_x) + ψ_{x,y}(v_y) - v_{y ◃ x}`. -/
def extCoboundaryOf {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (v : ∀ x : X, M.fiber x) : FactorSet M :=
  fun x y ↦ M.phi x y (v x) + M.psi x y (v y) - v (y ◃ x)
theorem extCoboundaryOf_def {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (v : ∀ x : X, M.fiber x) :
    extCoboundaryOf M v = fun x y ↦ M.phi x y (v x) + M.psi x y (v y) - v (y ◃ x) := by rfl
@[simp, grind =] theorem extCoboundaryOf_apply {X : Type u} [SymmetricRack X]
    (M : SymRackModule.{u, v} X) (v : ∀ x : X, M.fiber x) (x y : X) :
    extCoboundaryOf M v x y = M.phi x y (v x) + M.psi x y (v y) - v (y ◃ x) := by rfl
@[simp] theorem extCoboundaryOf_zero {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X) :
    extCoboundaryOf M 0 = 0 := by funext x y; simp
theorem extCoboundaryOf_add {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (u v : ∀ x : X, M.fiber x) :
    extCoboundaryOf M (u + v) = extCoboundaryOf M u + extCoboundaryOf M v := by
  funext x y; simp only [extCoboundaryOf_apply, Pi.add_apply, map_add]; abel
theorem extCoboundaryOf_neg {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (v : ∀ x : X, M.fiber x) : extCoboundaryOf M (-v) = -extCoboundaryOf M v := by
  funext x y; simp only [extCoboundaryOf_apply, Pi.neg_apply, map_neg]; abel

/-- Coboundary predicate: `σ = extCoboundaryOf M v` for some `η`-equivariant `v`. -/
def IsExtCoboundary {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (σ : FactorSet M) : Prop :=
  ∃ v : ∀ x : X, M.fiber x,
    (∀ x y : X, σ x y = M.phi x y (v x) + M.psi x y (v y) - v (y ◃ x)) ∧
    (∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x))
theorem isExtCoboundary_def {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (σ : FactorSet M) : IsExtCoboundary M σ =
      ∃ v : ∀ x : X, M.fiber x,
        (∀ x y : X, σ x y = M.phi x y (v x) + M.psi x y (v y) - v (y ◃ x)) ∧
        (∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x)) := by rfl
theorem isExtCoboundary_iff {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
    {σ : FactorSet M} : IsExtCoboundary M σ ↔
      ∃ v : ∀ x : X, M.fiber x,
        (∀ x y : X, σ x y = M.phi x y (v x) + M.psi x y (v y) - v (y ◃ x)) ∧
        (∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x)) := by exact Iff.rfl
/-- Reformulation of `IsExtCoboundary` via `extCoboundaryOf`. -/
theorem isExtCoboundary_iff_extCoboundaryOf {X : Type u} [SymmetricRack X]
    {M : SymRackModule.{u, v} X} {σ : FactorSet M} :
    IsExtCoboundary M σ ↔ ∃ v : ∀ x : X, M.fiber x,
      σ = extCoboundaryOf M v ∧ ∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x) :=
  ⟨fun ⟨v, hv, heta⟩ ↦ ⟨v, funext fun x ↦ funext (hv x), heta⟩,
    fun ⟨v, hv, heta⟩ ↦ by subst hv; exact ⟨v, fun _ _ ↦ rfl, heta⟩⟩

namespace ExtensionSection
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
  {E : SymRackExtension.{u, v, w} M}
/-- Fiberwise difference `s.fiberPt x -ᵥ t.fiberPt x` between two sections is `η`-equivariant. -/
theorem eta_vsub_fiberPt (s t : ExtensionSection E) (x : X) :
    M.eta x (s.fiberPt x -ᵥ t.fiberPt x) =
      s.fiberPt (SymmetricRack.symm x) -ᵥ t.fiberPt (SymmetricRack.symm x) := by
  apply vadd_right_cancel (t.fiberPt (SymmetricRack.symm x))
  rw [vsub_vadd, ← s.fiberSymm_fiberPt, ← t.fiberSymm_fiberPt, ← E.fiberSymm_vadd, vsub_vadd]
/-- Changing section from `s` to `t` shifts the factor set by `extCoboundaryOf M (t -ᵥ s)`. -/
theorem factorSet_eq_add_extCoboundaryOf (s t : ExtensionSection E) :
    t.factorSet = s.factorSet + extCoboundaryOf M (fun x ↦ t.fiberPt x -ᵥ s.fiberPt x) := by
  funext x y; set v : ∀ z : X, M.fiber z := fun z ↦ t.fiberPt z -ᵥ s.fiberPt z
  have hact : E.fiberAct (t.fiberPt x) (t.fiberPt y) =
      (M.phi x y (v x) + M.psi x y (v y) + s.factorSet x y) +ᵥ s.fiberPt (y ◃ x) := by
    rw [← vsub_vadd (t.fiberPt x) (s.fiberPt x), ← vsub_vadd (t.fiberPt y) (s.fiberPt y),
      E.fiberAct_vadd_vadd, s.fiberAct_fiberPt, vadd_vadd, add_assoc]
  have hact2 : E.fiberAct (t.fiberPt x) (t.fiberPt y) =
      (t.factorSet x y + v (y ◃ x)) +ᵥ s.fiberPt (y ◃ x) := by
    rw [t.fiberAct_fiberPt, ← vsub_vadd (t.fiberPt (y ◃ x)) (s.fiberPt (y ◃ x)), vadd_vadd]
  have heq := vadd_right_cancel (s.fiberPt (y ◃ x)) (hact2.symm.trans hact)
  have hsum : t.factorSet x y + v (y ◃ x) =
      s.factorSet x y + (M.phi x y (v x) + M.psi x y (v y)) := heq.trans (by abel)
  simp only [Pi.add_apply, extCoboundaryOf_apply]
  exact (eq_sub_of_add_eq hsum).trans (by abel)
end ExtensionSection

/-- Twist the canonical section of `modelExtension M σ hσ` by an `η`-equivariant `v`. -/
def modelTwistedSection {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
    (σ : FactorSet M) (hσ : IsFactorSet M σ) (v : ∀ x : X, M.fiber x)
    (heta : ∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x)) :
    ExtensionSection (modelExtension M σ hσ) :=
  ⟨fun x ↦ ⟨x, v x⟩, fun _ ↦ rfl, fun x ↦ ModelExtCarrier.mk_eq_mk_iff.mpr (heta x).symm⟩
@[simp, grind =] theorem modelTwistedSection_apply {X : Type u} [SymmetricRack X]
    {M : SymRackModule.{u, v} X} {σ : FactorSet M} {hσ : IsFactorSet M σ}
    {v : ∀ x : X, M.fiber x} {heta : ∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x)} (x : X) :
    modelTwistedSection M σ hσ v heta x = (⟨x, v x⟩ : ModelExtCarrier M σ) := by rfl
@[simp] theorem modelTwistedSection_factorSet {X : Type u} [SymmetricRack X]
    {M : SymRackModule.{u, v} X} {σ : FactorSet M} {hσ : IsFactorSet M σ}
    {v : ∀ x : X, M.fiber x} {heta : ∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x)} :
    (modelTwistedSection M σ hσ v heta).factorSet = σ + extCoboundaryOf M v := by
  let s := modelSection M σ hσ; let t := modelTwistedSection M σ hσ v heta
  have hts : (fun x ↦ t.fiberPt x -ᵥ s.fiberPt x) = v := funext fun x ↦ by
    have ht : t.fiberPt x = ⟨⟨x, v x⟩, rfl⟩ := Subtype.ext (t.val_fiberPt x)
    have hs : s.fiberPt x = ⟨⟨x, 0⟩, rfl⟩ :=
      Subtype.ext ((s.val_fiberPt x).trans (modelSection_apply x))
    rw [ht, hs]; exact sub_zero (v x)
  rw [ExtensionSection.factorSet_eq_add_extCoboundaryOf s t, modelSection_factorSet, hts]

namespace IsExtCoboundary
section Rack
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X} {σ τ : FactorSet M}
/-- Zero is an extension coboundary (`v = 0`). -/
theorem zero : IsExtCoboundary M 0 :=
  isExtCoboundary_iff_extCoboundaryOf.mpr ⟨0, (extCoboundaryOf_zero M).symm, fun _ ↦ map_zero _⟩
/-- Pointwise sum of coboundaries is a coboundary. -/
theorem add (hσ : IsExtCoboundary M σ) (hτ : IsExtCoboundary M τ) : IsExtCoboundary M (σ + τ) := by
  obtain ⟨u, rfl, hu⟩ := isExtCoboundary_iff_extCoboundaryOf.mp hσ
  obtain ⟨v, rfl, hv⟩ := isExtCoboundary_iff_extCoboundaryOf.mp hτ
  exact isExtCoboundary_iff_extCoboundaryOf.mpr ⟨u + v, (extCoboundaryOf_add M u v).symm,
    fun x ↦ by simp [hu x, hv x]⟩
/-- Pointwise negation of a coboundary is a coboundary. -/
theorem neg (hσ : IsExtCoboundary M σ) : IsExtCoboundary M (-σ) := by
  obtain ⟨v, rfl, hv⟩ := isExtCoboundary_iff_extCoboundaryOf.mp hσ
  exact isExtCoboundary_iff_extCoboundaryOf.mpr ⟨-v, (extCoboundaryOf_neg M v).symm,
    fun x ↦ by simp [hv x]⟩
/-- Pointwise difference of coboundaries is a coboundary. -/
theorem sub (hσ : IsExtCoboundary M σ) (hτ : IsExtCoboundary M τ) : IsExtCoboundary M (σ - τ) :=
  sub_eq_add_neg σ τ ▸ hσ.add hτ.neg
/-- Every extension coboundary satisfies the factor set identities (F1)--(F3). -/
theorem isFactorSet (hσ : IsExtCoboundary M σ) : IsFactorSet M σ := by
  obtain ⟨v, rfl, heta⟩ := isExtCoboundary_iff_extCoboundaryOf.mp hσ
  have hf : (modelTwistedSection M 0 IsFactorSet.zero v heta).factorSet = extCoboundaryOf M v := by
    rw [modelTwistedSection_factorSet, zero_add]
  exact hf ▸ (modelTwistedSection M 0 IsFactorSet.zero v heta).isFactorSet_factorSet
end Rack

/-- Over a symmetric quandle module `M`, every coboundary satisfies `IsQuandleFactorSet M`. -/
theorem isQuandleFactorSet {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}
    {σ : FactorSet M.toSymRackModule} (hσ : IsExtCoboundary M.toSymRackModule σ) :
    IsQuandleFactorSet M σ := by
  obtain ⟨v, rfl, heta⟩ := isExtCoboundary_iff_extCoboundaryOf.mp hσ
  let E₀ := modelQuandleExtension M 0 IsQuandleFactorSet.zero
  let t : ExtensionSection E₀.toSymRackExtension :=
    modelTwistedSection M.toSymRackModule 0 IsQuandleFactorSet.zero.isFactorSet v heta
  have hf : t.factorSet = extCoboundaryOf M.toSymRackModule v := by
    change (modelTwistedSection M.toSymRackModule 0 _ v heta).factorSet = _
    rw [modelTwistedSection_factorSet, zero_add]
  exact hf ▸ E₀.isQuandleFactorSet_factorSet t
end IsExtCoboundary

/-! ### Characterization of Equivalent Model Extensions -/

section ModelEquivalence
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}

private theorem modelExtension_congr {σ τ : FactorSet M} {hσ : IsFactorSet M σ}
    {hτ : IsFactorSet M τ} (h : σ = τ) :
    (modelExtension M σ hσ).IsEquivalent (modelExtension M τ hτ) := by subst h; exact .refl _

/-- Two model extensions `E(M, σ)` and `E(M, τ)` are equivalent iff `τ - σ` is a coboundary. -/
theorem modelExtension_isEquivalent_iff_sub_coboundary {σ τ : FactorSet M}
    (hσ : IsFactorSet M σ) (hτ : IsFactorSet M τ) :
    (modelExtension M σ hσ).IsEquivalent (modelExtension M τ hτ) ↔ IsExtCoboundary M (τ - σ) := by
  constructor
  · intro heqv; obtain ⟨Φ⟩ := SymRackExtension.isEquivalent_iff.mp heqv
    let s := Φ.mapSection (modelSection M σ hσ); let t := modelSection M τ hτ
    have hdiff := ExtensionSection.factorSet_eq_add_extCoboundaryOf s t
    simp only [s, t, SymRackExtensionEquiv.factorSet_mapSection, modelSection_factorSet] at hdiff
    refine isExtCoboundary_iff_extCoboundaryOf.mpr ⟨fun x ↦ t.fiberPt x -ᵥ s.fiberPt x, ?_,
      fun x ↦ ExtensionSection.eta_vsub_fiberPt t s x⟩
    funext x y; have hd := congrFun (congrFun hdiff x) y
    simp only [Pi.sub_apply, Pi.add_apply] at hd ⊢; exact sub_eq_of_eq_add' hd
  · intro hcob; obtain ⟨v, hv, heta⟩ := isExtCoboundary_iff_extCoboundaryOf.mp hcob
    let t := modelTwistedSection M σ hσ v heta
    have ht : t.factorSet = τ := by
      change (modelTwistedSection M σ hσ v heta).factorSet = τ
      rw [modelTwistedSection_factorSet, ← hv, add_sub_cancel]
    exact t.modelExtension_isEquivalent.symm.trans (modelExtension_congr ht)

/-- Equivalence of model extensions `E(M, σ)` and `E(M, τ)` via an `η`-equivariant family `v`
(`(1) ↔ (2)`). -/
theorem modelExtension_isEquivalent_iff {σ τ : FactorSet M}
    (hσ : IsFactorSet M σ) (hτ : IsFactorSet M τ) :
    (modelExtension M σ hσ).IsEquivalent (modelExtension M τ hτ) ↔
      ∃ v : ∀ x : X, M.fiber x,
        (∀ x y : X, τ x y = σ x y + M.phi x y (v x) + M.psi x y (v y) - v (y ◃ x)) ∧
        (∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x)) := by
  rw [modelExtension_isEquivalent_iff_sub_coboundary, isExtCoboundary_iff]
  refine ⟨fun ⟨v, hv, heta⟩ ↦ ⟨v, fun x y ↦ ?_, heta⟩, fun ⟨v, hv, heta⟩ ↦ ⟨v, fun x y ↦ ?_, heta⟩⟩
  · have h := hv x y; simp only [Pi.sub_apply] at h; exact (eq_add_of_sub_eq h).trans (by abel)
  · simp only [Pi.sub_apply, hv x y]; abel

/-- Equivalence of model extensions `E(M, σ)` and `E(M, τ)` iff `σ` and `τ` arise as factor sets of
two sections of one common extension (`(1) ↔ (3)`). -/
theorem modelExtension_isEquivalent_iff_same_extension {σ τ : FactorSet M}
    (hσ : IsFactorSet M σ) (hτ : IsFactorSet M τ) :
    (modelExtension M σ hσ).IsEquivalent (modelExtension M τ hτ) ↔
      ∃ (E : SymRackExtension.{u, v, max u v} M) (s t : ExtensionSection E),
        s.factorSet = σ ∧ t.factorSet = τ := by
  constructor
  · intro heqv; obtain ⟨Φ⟩ := SymRackExtension.isEquivalent_iff.mp heqv
    exact ⟨modelExtension M τ hτ, Φ.mapSection (modelSection M σ hσ), modelSection M τ hτ,
      by simp, by simp⟩
  · rintro ⟨E, s, t, rfl, rfl⟩
    exact s.modelExtension_isEquivalent.trans t.modelExtension_isEquivalent.symm
end ModelEquivalence

section ModelQuandleEquivalence
variable {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}

/-- Equivalence of symmetric quandle model extensions via an `η`-equivariant family `v`. -/
theorem modelQuandleExtension_isEquivalent_iff {σ τ : FactorSet M.toSymRackModule}
    (hσ : IsQuandleFactorSet M σ) (hτ : IsQuandleFactorSet M τ) :
    (modelQuandleExtension M σ hσ).IsEquivalent (modelQuandleExtension M τ hτ) ↔
      ∃ v : ∀ x : X, M.fiber x,
        (∀ x y : X, τ x y = σ x y + M.phi x y (v x) + M.psi x y (v y) - v (y ◃ x)) ∧
        (∀ x : X, M.eta x (v x) = v (SymmetricRack.symm x)) :=
  modelExtension_isEquivalent_iff hσ.isFactorSet hτ.isFactorSet

/-- Equivalence of symmetric quandle model extensions iff `σ` and `τ` arise from two sections of a
single symmetric quandle extension. -/
theorem modelQuandleExtension_isEquivalent_iff_same_extension {σ τ : FactorSet M.toSymRackModule}
    (hσ : IsQuandleFactorSet M σ) (hτ : IsQuandleFactorSet M τ) :
    (modelQuandleExtension M σ hσ).IsEquivalent (modelQuandleExtension M τ hτ) ↔
      ∃ (E : SymQuandleExtension.{u, v, max u v} M)
        (s t : ExtensionSection E.toSymRackExtension), s.factorSet = σ ∧ t.factorSet = τ := by
  constructor
  · intro heqv; obtain ⟨Φ⟩ := SymQuandleExtension.isEquivalent_iff.mp heqv
    exact ⟨modelQuandleExtension M τ hτ, Φ.mapSection (modelQuandleSection M σ hσ),
      modelQuandleSection M τ hτ,
      (SymRackExtensionEquiv.factorSet_mapSection Φ _).trans
        (modelQuandleSection_factorSet (M := M) (hσ := hσ)),
      modelQuandleSection_factorSet (M := M) (hσ := hτ)⟩
  · rintro ⟨E, s, t, rfl, rfl⟩
    exact (E.modelQuandleExtension_isEquivalent s).trans
      (E.modelQuandleExtension_isEquivalent t).symm
end ModelQuandleEquivalence

/-! ### Split Extensions and Unsectioned Counterexample -/

namespace SymRackExtension
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
  (E : SymRackExtension.{u, v, w} M)

/-- An extension `E` is split if `E.proj` admits a `SymRackHom` right inverse. -/
def IsSplit : Prop := ∃ s : SymRackHom X E.Carrier, ∀ x : X, E.proj (s x) = x
theorem isSplit_def : E.IsSplit = ∃ s : SymRackHom X E.Carrier, ∀ x : X, E.proj (s x) = x := by rfl
@[simp, grind =] theorem isSplit_iff :
    E.IsSplit ↔ ∃ s : SymRackHom X E.Carrier, ∀ x : X, E.proj (s x) = x := by exact Iff.rfl

/-- Unconditional `(1) ↔ (2)`: `E.IsSplit` iff `E` admits a section with `s.factorSet = 0`. -/
theorem isSplit_iff_exists_section_factorSet_zero :
    E.IsSplit ↔ ∃ s : ExtensionSection E, s.factorSet = 0 := by
  rw [isSplit_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f, hf, f.map_symm⟩, ?_⟩, fun ⟨s, hs0⟩ ↦ ?_⟩
  · funext x y; symm
    rw [ExtensionSection.eq_factorSet_iff, Pi.zero_apply, Pi.zero_apply, zero_vadd,
      ExtensionSection.val_fiberPt]
    exact (f.map_act y x).symm
  · refine ⟨{ toFun := s, map_act' := fun {y x} ↦ ?_, map_symm' := s.map_symm }, s.proj_apply⟩
    have h := s.act_apply x y
    rw [hs0, Pi.zero_apply, Pi.zero_apply, zero_vadd, ExtensionSection.val_fiberPt] at h
    exact h.symm

/-- Unconditional `(1) → (3)`: if `E` is split, every section's factor set is a coboundary. -/
theorem isExtCoboundary_factorSet_of_isSplit {E : SymRackExtension.{u, v, w} M} (h : E.IsSplit)
    (s : ExtensionSection E) : IsExtCoboundary M s.factorSet := by
  obtain ⟨t, ht0⟩ := E.isSplit_iff_exists_section_factorSet_zero.mp h
  have hdiff := ExtensionSection.factorSet_eq_add_extCoboundaryOf t s
  rw [ht0, zero_add] at hdiff
  exact isExtCoboundary_iff_extCoboundaryOf.mpr ⟨fun x ↦ s.fiberPt x -ᵥ t.fiberPt x, hdiff,
    fun x ↦ ExtensionSection.eta_vsub_fiberPt s t x⟩

/-- Repaired `(1) ↔ (3)` under `hsec : E.HasEquivariantSection`. -/
theorem isSplit_iff_forall_section_coboundary {E : SymRackExtension.{u, v, w} M}
    (hsec : E.HasEquivariantSection) :
    E.IsSplit ↔ ∀ s : ExtensionSection E, IsExtCoboundary M s.factorSet := by
  refine ⟨isExtCoboundary_factorSet_of_isSplit, fun hall ↦ ?_⟩
  obtain ⟨s⟩ := E.hasEquivariantSection_iff.mp hsec
  obtain ⟨v, hv, heta⟩ := isExtCoboundary_iff_extCoboundaryOf.mp (hall s)
  let t : ExtensionSection E :=
    { toFun := fun x ↦ ((-v x) +ᵥ s.fiberPt x).val
      proj_apply' := fun x ↦ ((-v x) +ᵥ s.fiberPt x).2
      map_symm' := fun x ↦ by
        have h := congrArg Subtype.val (E.fiberSymm_vadd (-v x) (s.fiberPt x))
        rw [SymRackExtension.val_fiberSymm, map_neg, heta x, s.fiberSymm_fiberPt x] at h
        exact h.symm }
  refine E.isSplit_iff_exists_section_factorSet_zero.mpr ⟨t, ?_⟩
  have hts : (fun x ↦ t.fiberPt x -ᵥ s.fiberPt x) = -v := funext fun x ↦ by
    have hpt : t.fiberPt x = (-v x) +ᵥ s.fiberPt x := Subtype.ext (t.val_fiberPt x)
    rw [hpt, vadd_vsub, Pi.neg_apply]
  rw [ExtensionSection.factorSet_eq_add_extCoboundaryOf s t, hts, extCoboundaryOf_neg, hv,
    add_neg_cancel]

/-- Over a fixed-point-free base, `E` is split iff every section's factor set is a coboundary. -/
theorem isSplit_iff_forall_section_coboundary_of_symm_ne
    (hfree : ∀ x : X, SymmetricRack.symm x ≠ x) :
    E.IsSplit ↔ ∀ s : ExtensionSection E, IsExtCoboundary M s.factorSet :=
  isSplit_iff_forall_section_coboundary (hasEquivariantSection_of_symm_ne hfree E)
end SymRackExtension

namespace SymQuandleExtension
variable {X : Type u} [SymmetricQuandle X] {M : SymQuandleModule.{u, v} X}
  (E : SymQuandleExtension.{u, v, w} M)
/-- A symmetric quandle extension is split if its underlying symmetric rack extension is split. -/
@[expose] def IsSplit : Prop := E.toSymRackExtension.IsSplit
theorem isSplit_def : E.IsSplit = E.toSymRackExtension.IsSplit := by rfl
@[simp, grind =] theorem isSplit_iff :
    E.IsSplit ↔ ∃ s : SymRackHom X E.Carrier, ∀ x : X, E.proj (s x) = x :=
  E.toSymRackExtension.isSplit_iff
/-- Unconditional `(1) ↔ (2)` for symmetric quandle extensions. -/
theorem isSplit_iff_exists_section_factorSet_zero :
    E.IsSplit ↔ ∃ s : ExtensionSection E.toSymRackExtension, s.factorSet = 0 :=
  E.toSymRackExtension.isSplit_iff_exists_section_factorSet_zero
/-- Repaired `(1) ↔ (3)` for sectioned symmetric quandle extensions. -/
theorem isSplit_iff_forall_section_coboundary {E : SymQuandleExtension.{u, v, w} M}
    (hsec : E.HasEquivariantSection) :
    E.IsSplit ↔ ∀ s : ExtensionSection E.toSymRackExtension,
      IsExtCoboundary M.toSymRackModule s.factorSet :=
  SymRackExtension.isSplit_iff_forall_section_coboundary hsec
/-- Unconditional `(1) ↔ (3)` for symmetric quandle extensions over a fixed-point-free base. -/
theorem isSplit_iff_forall_section_coboundary_of_symm_ne
    (hfree : ∀ x : X, SymmetricRack.symm x ≠ x) :
    E.IsSplit ↔ ∀ s : ExtensionSection E.toSymRackExtension,
      IsExtCoboundary M.toSymRackModule s.factorSet :=
  E.toSymRackExtension.isSplit_iff_forall_section_coboundary_of_symm_ne hfree
end SymQuandleExtension

section UnsectionedCounterexample
/-- Trivial symmetric quandle on `ℤ` with fixed-point-free good involution `n ↦ 1 - n`. -/
abbrev IntFlipQuandle : Type :=
  SymQuandle.TrivialWith (fun n : ℤ ↦ 1 - n) (fun n ↦ by dsimp; omega)

/-- Fiberwise `ℤ`-torsor structure on `IntFlipQuandle` over `Unit`. -/
@[expose, instance_reducible]
def intFlipFiberTorsor (x : Unit) :
    AddTorsor ((SymQuandleModule.trivial Unit ℤ).fiber x) {_e : IntFlipQuandle // () = x} where
  vadd a s := let a' : ℤ := a; ⟨.ofVal (a' + s.1.val), Subsingleton.elim _ _⟩
  zero_vadd s := Subtype.ext (SymQuandle.TrivialWith.ext (zero_add s.1.val))
  add_vadd a b s :=
    let a' : ℤ := a; let b' : ℤ := b
    Subtype.ext (SymQuandle.TrivialWith.ext (add_assoc a' b' s.1.val))
  vsub s₁ s₂ := (s₁.1.val - s₂.1.val : ℤ)
  nonempty := ⟨⟨.ofVal 0, Subsingleton.elim _ _⟩⟩
  vsub_vadd' s₁ s₂ := Subtype.ext (SymQuandle.TrivialWith.ext (sub_add_cancel s₁.1.val s₂.1.val))
  vadd_vsub' a s := let a' : ℤ := a; add_sub_cancel_right a' s.1.val

/-- Symmetric quandle extension of `Unit` by `SymQuandleModule.trivial Unit ℤ` with total space
`ℤ` and involution `n ↦ 1 - n`, admitting no involution-equivariant section. -/
@[expose] def unsectionedIntExt :
    SymQuandleExtension.{0, 0, 0} (SymQuandleModule.trivial Unit ℤ) :=
  let instSQ : SymmetricQuandle IntFlipQuandle := SymQuandle.TrivialWith.instSymmetricQuandle
  let projHom : @SymRackHom IntFlipQuandle Unit instSQ.toSymmetricRack _ :=
    { toFun := fun _ ↦ (), map_act' := rfl, map_symm' := fun _ ↦ rfl }
  { Carrier := IntFlipQuandle, instSymmetricRack := instSQ.toSymmetricRack, proj := projHom,
    proj_surjective := fun ⟨⟩ ↦ ⟨.ofVal 0, rfl⟩, instAddTorsor := intFlipFiberTorsor,
    act_vadd_right := fun _ _ _ _ _ ↦ rfl,
    vadd_act_left := fun _ _ _ s _ ↦ SymQuandle.TrivialWith.ext (zero_add s.1.val).symm,
    symm_vadd := fun _ a s ↦ by
      let a' : ℤ := a
      exact SymQuandle.TrivialWith.ext (by change 1 - (a' + s.1.val) = -a' + (1 - s.1.val); omega),
    fix_act := fun _ ↦ rfl }

/-- `unsectionedIntExt` admits no equivariant section (`1 - n = n` has no root in `ℤ`). -/
theorem isEmpty_extensionSection_unsectionedIntExt :
    IsEmpty (ExtensionSection unsectionedIntExt.toSymRackExtension) :=
  ⟨fun s ↦ by
    have hv := congrArg SymQuandle.TrivialWith.val (s.map_symm ())
    change (s ()).val = 1 - (s ()).val at hv; omega⟩

/-- Counterexample showing that without `HasEquivariantSection`, condition (3) of the split
extension characterization holds vacuously on `unsectionedIntExt` while `(1)` and `(2)` fail. -/
theorem not_split_of_vacuous_section_counterexample :
    (∀ s : ExtensionSection unsectionedIntExt.toSymRackExtension,
      IsExtCoboundary (SymQuandleModule.trivial Unit ℤ).toSymRackModule s.factorSet) ∧
    ¬ unsectionedIntExt.IsSplit ∧
    ¬ ∃ s : ExtensionSection unsectionedIntExt.toSymRackExtension, s.factorSet = 0 := by
  have hempty := isEmpty_extensionSection_unsectionedIntExt
  refine ⟨fun s ↦ hempty.elim s, ?_, fun ⟨s, _⟩ ↦ hempty.false s⟩
  rw [unsectionedIntExt.isSplit_iff_exists_section_factorSet_zero]
  exact fun ⟨s, _⟩ ↦ hempty.false s
end UnsectionedCounterexample

/-! ### Second Extension Cohomology Groups and Classification Bijections -/

/-- Subgroup `Z^2(X, M)` of symmetric rack factor sets inside `FactorSet M`. -/
def FactorSetSubgroup {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X) :
    AddSubgroup (FactorSet M) where
  carrier := {σ | IsFactorSet M σ}
  add_mem' hσ hτ := hσ.add hτ
  zero_mem' := IsFactorSet.zero
  neg_mem' hσ := hσ.neg
@[simp, grind =] theorem mem_factorSetSubgroup_iff {X : Type u} [SymmetricRack X]
    {M : SymRackModule.{u, v} X} {σ : FactorSet M} :
    σ ∈ FactorSetSubgroup M ↔ IsFactorSet M σ := by exact Iff.rfl

/-- Subgroup `B^2(X, M)` of extension coboundaries inside `FactorSetSubgroup M`. -/
def ExtCoboundarySubgroup {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X) :
    AddSubgroup (FactorSetSubgroup M) where
  carrier := {σ | IsExtCoboundary M σ.val}
  add_mem' hσ hτ := hσ.add hτ
  zero_mem' := IsExtCoboundary.zero
  neg_mem' hσ := hσ.neg
@[simp, grind =] theorem mem_extCoboundarySubgroup_iff {X : Type u} [SymmetricRack X]
    {M : SymRackModule.{u, v} X} {σ : FactorSetSubgroup M} :
    σ ∈ ExtCoboundarySubgroup M ↔ IsExtCoboundary M σ.val := by exact Iff.rfl

/-- Second extension cohomology group `\mathcal{H}^2_{\mathrm{SR}}(X, M)`. -/
abbrev ExtCohomology₂ {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X) :
    Type (max u v) := FactorSetSubgroup M ⧸ ExtCoboundarySubgroup M

/-- Subgroup `Z^2_{\mathrm{SQ}}(X, M)` of symmetric quandle factor sets. -/
def QuandleFactorSetSubgroup {X : Type u} [SymmetricQuandle X] (M : SymQuandleModule.{u, v} X) :
    AddSubgroup (FactorSet M.toSymRackModule) where
  carrier := {σ | IsQuandleFactorSet M σ}
  add_mem' hσ hτ := hσ.add hτ
  zero_mem' := IsQuandleFactorSet.zero
  neg_mem' hσ := hσ.neg
@[simp, grind =] theorem mem_quandleFactorSetSubgroup_iff {X : Type u} [SymmetricQuandle X]
    {M : SymQuandleModule.{u, v} X} {σ : FactorSet M.toSymRackModule} :
    σ ∈ QuandleFactorSetSubgroup M ↔ IsQuandleFactorSet M σ := by exact Iff.rfl

/-- Subgroup `B^2_{\mathrm{SQ}}(X, M)` of coboundaries inside `QuandleFactorSetSubgroup M`. -/
def QuandleExtCoboundarySubgroup {X : Type u} [SymmetricQuandle X]
    (M : SymQuandleModule.{u, v} X) : AddSubgroup (QuandleFactorSetSubgroup M) where
  carrier := {σ | IsExtCoboundary M.toSymRackModule σ.val}
  add_mem' hσ hτ := hσ.add hτ
  zero_mem' := IsExtCoboundary.zero
  neg_mem' hσ := hσ.neg
@[simp, grind =] theorem mem_quandleExtCoboundarySubgroup_iff {X : Type u} [SymmetricQuandle X]
    {M : SymQuandleModule.{u, v} X} {σ : QuandleFactorSetSubgroup M} :
    σ ∈ QuandleExtCoboundarySubgroup M ↔ IsExtCoboundary M.toSymRackModule σ.val := by exact Iff.rfl

/-- Second extension cohomology group `\mathcal{H}^2_{\mathrm{SQ}}(X, M)`. -/
abbrev QuandleExtCohomology₂ {X : Type u} [SymmetricQuandle X] (M : SymQuandleModule.{u, v} X) :
    Type (max u v) := QuandleFactorSetSubgroup M ⧸ QuandleExtCoboundarySubgroup M

/-- Subtype of symmetric rack extensions admitting an involution-equivariant section. -/
abbrev SectionedSymRackExtension {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X) :
    Type (max u v + 1) := {E : SymRackExtension.{u, v, max u v} M // E.HasEquivariantSection}
/-- `Setoid` on `SectionedSymRackExtension M` induced by `SymRackExtension.IsEquivalent`. -/
@[expose] def SectionedSymRackExtension.instSetoid {X : Type u} [SymmetricRack X]
    (M : SymRackModule.{u, v} X) : Setoid (SectionedSymRackExtension M) :=
  ⟨fun E₁ E₂ ↦ E₁.1.IsEquivalent E₂.1, fun E ↦ .refl E.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Set of equivalence classes of sectioned symmetric rack extensions of `X` by `M`. -/
abbrev SectionedExtClass {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X) :
    Type (max u v + 1) := Quotient (SectionedSymRackExtension.instSetoid M)

section RackClassification
variable {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)

/-- Explicit bijection between `ExtCohomology₂ M` and equivalence classes of sectioned symmetric
rack extensions of `X` by `M`. -/
noncomputable def extCohomology₂EquivSectionedClasses :
    ExtCohomology₂ M ≃ SectionedExtClass M := by
  let f : FactorSetSubgroup M → SectionedExtClass M := fun σ ↦
    Quotient.mk (SectionedSymRackExtension.instSetoid M)
      ⟨modelExtension M σ.1 (mem_factorSetSubgroup_iff.mp σ.2),
        modelExtension_hasEquivariantSection M σ.1 (mem_factorSetSubgroup_iff.mp σ.2)⟩
  have hf_eq : ∀ σ τ : FactorSetSubgroup M, f σ = f τ ↔ (σ : ExtCohomology₂ M) = τ := by
    intro σ τ
    rw [Quotient.eq (r := SectionedSymRackExtension.instSetoid M), QuotientAddGroup.eq]
    change (modelExtension M σ.1 _).IsEquivalent (modelExtension M τ.1 _) ↔
      -σ + τ ∈ ExtCoboundarySubgroup M
    rw [modelExtension_isEquivalent_iff_sub_coboundary, mem_extCoboundarySubgroup_iff,
      AddSubgroup.coe_add, AddSubgroup.coe_neg, sub_eq_neg_add]
  refine Equiv.ofBijective (Quotient.lift f fun σ τ h ↦ (hf_eq σ τ).mpr (Quotient.sound h)) ⟨?_, ?_⟩
  · intro c₁ c₂; exact Quotient.inductionOn₂ c₁ c₂ fun σ τ h ↦ (hf_eq σ τ).mp h
  · intro c; refine Quotient.inductionOn c fun ⟨E, hE⟩ ↦ ?_
    obtain ⟨s⟩ := E.hasEquivariantSection_iff.mp hE
    refine ⟨(⟨s.factorSet, mem_factorSetSubgroup_iff.mpr s.isFactorSet_factorSet⟩ :
      FactorSetSubgroup M), ?_⟩
    exact Quotient.sound (s := SectionedSymRackExtension.instSetoid M) s.modelExtension_isEquivalent

/-- Over a fixed-point-free base, `ExtCohomology₂ M` classifies all symmetric rack extensions. -/
noncomputable def extCohomology₂EquivClassesOfSymmNe (hfree : ∀ x : X, SymmetricRack.symm x ≠ x) :
    ExtCohomology₂ M ≃ Quotient (SymRackExtension.instSetoid.{u, v, max u v} M) :=
  (extCohomology₂EquivSectionedClasses M).trans
    { toFun := Quotient.lift (fun E ↦ Quotient.mk (SymRackExtension.instSetoid M) E.1)
        fun _ _ h ↦ Quotient.sound h
      invFun := Quotient.lift (fun E ↦ Quotient.mk (SectionedSymRackExtension.instSetoid M)
        ⟨E, SymRackExtension.hasEquivariantSection_of_symm_ne hfree E⟩) fun _ _ h ↦ Quotient.sound h
      left_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl
      right_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl }
end RackClassification

/-- Subtype of symmetric quandle extensions admitting an involution-equivariant section. -/
abbrev SectionedSymQuandleExtension {X : Type u} [SymmetricQuandle X]
    (M : SymQuandleModule.{u, v} X) : Type (max u v + 1) :=
  {E : SymQuandleExtension.{u, v, max u v} M // E.HasEquivariantSection}

/-- `Setoid` on `SectionedSymQuandleExtension M` induced by `SymQuandleExtension.IsEquivalent`. -/
@[expose] def SectionedSymQuandleExtension.instSetoid {X : Type u} [SymmetricQuandle X]
    (M : SymQuandleModule.{u, v} X) : Setoid (SectionedSymQuandleExtension M) :=
  ⟨fun E₁ E₂ ↦ E₁.1.IsEquivalent E₂.1, fun E ↦ .refl E.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Set of equivalence classes of sectioned symmetric quandle extensions of `X` by `M`. -/
abbrev SectionedQuandleExtClass {X : Type u} [SymmetricQuandle X]
    (M : SymQuandleModule.{u, v} X) : Type (max u v + 1) :=
  Quotient (SectionedSymQuandleExtension.instSetoid M)

section QuandleClassification
variable {X : Type u} [SymmetricQuandle X] (M : SymQuandleModule.{u, v} X)

/-- Explicit bijection between `QuandleExtCohomology₂ M` and equivalence classes of sectioned
symmetric quandle extensions of `X` by `M`. -/
noncomputable def quandleExtCohomology₂EquivSectionedClasses :
    QuandleExtCohomology₂ M ≃ SectionedQuandleExtClass M := by
  let f : QuandleFactorSetSubgroup M → SectionedQuandleExtClass M := fun σ ↦
    Quotient.mk (SectionedSymQuandleExtension.instSetoid M)
      ⟨modelQuandleExtension M σ.1 (mem_quandleFactorSetSubgroup_iff.mp σ.2),
        modelQuandleExtension_hasEquivariantSection M σ.1 (mem_quandleFactorSetSubgroup_iff.mp σ.2)⟩
  have hf_eq : ∀ σ τ : QuandleFactorSetSubgroup M,
      f σ = f τ ↔ (σ : QuandleExtCohomology₂ M) = τ := by
    intro σ τ
    rw [Quotient.eq (r := SectionedSymQuandleExtension.instSetoid M), QuotientAddGroup.eq]
    change (modelExtension M.toSymRackModule σ.1 _).IsEquivalent
      (modelExtension M.toSymRackModule τ.1 _) ↔ -σ + τ ∈ QuandleExtCoboundarySubgroup M
    rw [modelExtension_isEquivalent_iff_sub_coboundary, mem_quandleExtCoboundarySubgroup_iff,
      AddSubgroup.coe_add, AddSubgroup.coe_neg, sub_eq_neg_add]
  refine Equiv.ofBijective (Quotient.lift f fun σ τ h ↦ (hf_eq σ τ).mpr (Quotient.sound h)) ⟨?_, ?_⟩
  · intro c₁ c₂; exact Quotient.inductionOn₂ c₁ c₂ fun σ τ h ↦ (hf_eq σ τ).mp h
  · intro c; refine Quotient.inductionOn c fun ⟨E, hE⟩ ↦ ?_
    obtain ⟨s⟩ := E.hasEquivariantSection_iff.mp hE
    refine ⟨(⟨s.factorSet, mem_quandleFactorSetSubgroup_iff.mpr
      (E.isQuandleFactorSet_factorSet s)⟩ : QuandleFactorSetSubgroup M), ?_⟩
    exact Quotient.sound (s := SectionedSymQuandleExtension.instSetoid M)
      (E.modelQuandleExtension_isEquivalent s)

/-- Over a fixed-point-free base, `QuandleExtCohomology₂ M` classifies all symmetric quandle
extensions. -/
noncomputable def quandleExtCohomology₂EquivClassesOfSymmNe
    (hfree : ∀ x : X, SymmetricRack.symm x ≠ x) :
    QuandleExtCohomology₂ M ≃ Quotient (SymQuandleExtension.instSetoid.{u, v, max u v} M) :=
  (quandleExtCohomology₂EquivSectionedClasses M).trans
    { toFun := Quotient.lift (fun E ↦ Quotient.mk (SymQuandleExtension.instSetoid M) E.1)
        fun _ _ h ↦ Quotient.sound h
      invFun := Quotient.lift (fun E ↦ Quotient.mk (SectionedSymQuandleExtension.instSetoid M)
        ⟨E, SymQuandleExtension.hasEquivariantSection_of_symm_ne hfree E⟩)
        fun _ _ h ↦ Quotient.sound h
      left_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl
      right_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl }
end QuandleClassification

/-! ### Unsectioned Classification Counterexample and `[Nontrivial]` Benchmarks -/

/-- Counterexample on `Unit` and `SymQuandleModule.trivial Unit ℤ`: both second extension
cohomology groups are subsingletons, whereas the zero model extension and `unsectionedIntExt` are
non-equivalent, refuting an unconditional bijection without `HasEquivariantSection`. -/
theorem nonEquivalent_unsectioned_extensions_counterexample :
    Subsingleton (ExtCohomology₂ (SymQuandleModule.trivial Unit ℤ).toSymRackModule) ∧
    Subsingleton (QuandleExtCohomology₂ (SymQuandleModule.trivial Unit ℤ)) ∧
    ¬ (modelQuandleExtension (SymQuandleModule.trivial Unit ℤ) 0
        IsQuandleFactorSet.zero).IsEquivalent unsectionedIntExt ∧
    IsEmpty (ExtCohomology₂ (SymQuandleModule.trivial Unit ℤ).toSymRackModule ≃
      Quotient (SymRackExtension.instSetoid.{0, 0, 0}
        (SymQuandleModule.trivial Unit ℤ).toSymRackModule)) ∧
    IsEmpty (QuandleExtCohomology₂ (SymQuandleModule.trivial Unit ℤ) ≃
      Quotient (SymQuandleExtension.instSetoid.{0, 0, 0}
        (SymQuandleModule.trivial Unit ℤ))) := by
  let M := SymQuandleModule.trivial Unit ℤ
  have hzero : ∀ {σ : FactorSet M.toSymRackModule}, IsFactorSet M.toSymRackModule σ → σ = 0 := by
    intro σ hσ; funext ⟨⟩ ⟨⟩
    let a : ℤ := σ () ()
    have hf2 : a = -a := hσ.f2 () ()
    exact (by omega : a = 0)
  have hsubR : Subsingleton (ExtCohomology₂ M.toSymRackModule) :=
    ⟨Quotient.ind₂ fun σ τ ↦ congrArg QuotientAddGroup.mk (Subtype.ext
      ((hzero (mem_factorSetSubgroup_iff.mp σ.2)).trans
        (hzero (mem_factorSetSubgroup_iff.mp τ.2)).symm))⟩
  have hsubQ : Subsingleton (QuandleExtCohomology₂ M) :=
    ⟨Quotient.ind₂ fun σ τ ↦ congrArg QuotientAddGroup.mk (Subtype.ext
      ((hzero (mem_quandleFactorSetSubgroup_iff.mp σ.2).isFactorSet).trans
        (hzero (mem_quandleFactorSetSubgroup_iff.mp τ.2).isFactorSet).symm))⟩
  let E₀ := modelQuandleExtension M 0 IsQuandleFactorSet.zero
  have hne : ¬ E₀.IsEquivalent unsectionedIntExt := fun heq ↦ by
    have hsec := (SymRackExtension.HasEquivariantSection.congr heq).mp
      (modelQuandleExtension_hasEquivariantSection M 0 IsQuandleFactorSet.zero)
    obtain ⟨s⟩ := unsectionedIntExt.hasEquivariantSection_iff.mp hsec
    exact isEmpty_extensionSection_unsectionedIntExt.false s
  refine ⟨hsubR, hsubQ, hne, ⟨fun eqv ↦ hne ?_⟩, ⟨fun eqv ↦ hne ?_⟩⟩
  · let q₁ : Quotient (SymRackExtension.instSetoid.{0, 0, 0} M.toSymRackModule) :=
      Quotient.mk _ E₀.toSymRackExtension
    let q₂ : Quotient (SymRackExtension.instSetoid.{0, 0, 0} M.toSymRackModule) :=
      Quotient.mk _ unsectionedIntExt.toSymRackExtension
    exact Quotient.exact (eqv.symm.injective (hsubR.elim (eqv.symm q₁) (eqv.symm q₂)))
  · let q₁ : Quotient (SymQuandleExtension.instSetoid.{0, 0, 0} M) := Quotient.mk _ E₀
    let q₂ : Quotient (SymQuandleExtension.instSetoid.{0, 0, 0} M) :=
      Quotient.mk _ unsectionedIntExt
    exact Quotient.exact (eqv.symm.injective (hsubQ.elim (eqv.symm q₁) (eqv.symm q₂)))

section Benchmarks
private def signSwap (x : SymQuandle.TrivialSwapBool) : ℤ := if x.val then 1 else -1
private theorem signSwap_symm (x : SymQuandle.TrivialSwapBool) :
    signSwap (SymmetricRack.symm x) = -signSwap x := by
  cases hx : x.val <;> simp [signSwap, hx]

/-- Non-vacuity benchmark on `SymQuandle.TrivialSwapBool` with `ℤ` coefficients: `ExtCohomology₂` is
nontrivial and witnesses a non-split symmetric rack extension. -/
theorem nontrivial_extCohomology₂_trivialSwapBool :
    Nontrivial (ExtCohomology₂ (SymRackModule.trivial SymQuandle.TrivialSwapBool ℤ)) ∧
    ∃ E : SymRackExtension.{0, 0, 0} (SymRackModule.trivial SymQuandle.TrivialSwapBool ℤ),
      E.HasEquivariantSection ∧ ¬ E.IsSplit := by
  let M := SymRackModule.trivial SymQuandle.TrivialSwapBool ℤ
  let σ : FactorSet M := fun x y ↦ signSwap x * signSwap y
  have hσ : IsFactorSet M σ := isFactorSet_iff.mpr
    ⟨fun x y z ↦ by change σ x z + σ x y = σ x z + σ x y + 0; abel,
     fun x y ↦ by
       change signSwap (SymmetricRack.symm x) * signSwap y = -(signSwap x * signSwap y)
       rw [signSwap_symm, neg_mul],
     fun x y ↦ by
       change signSwap x * signSwap (SymmetricRack.symm y) = -(signSwap x * signSwap y)
       rw [signSwap_symm, mul_neg]⟩
  have hnotcob : ¬ IsExtCoboundary M σ := by
    rintro ⟨v, hv, _⟩; have h1 := hv (.ofVal true) (.ofVal true)
    let a : ℤ := v (.ofVal true); change (1 : ℤ) = a + 0 - a at h1; omega
  let σSub : FactorSetSubgroup M := ⟨σ, mem_factorSetSubgroup_iff.mpr hσ⟩
  have hnz : (QuotientAddGroup.mk σSub : ExtCohomology₂ M) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff, mem_extCoboundarySubgroup_iff]; exact hnotcob
  refine ⟨⟨QuotientAddGroup.mk σSub, 0, hnz⟩, modelExtension M σ hσ,
    modelExtension_hasEquivariantSection M σ hσ, fun hsplit ↦ hnotcob ?_⟩
  have hcob := SymRackExtension.isExtCoboundary_factorSet_of_isSplit hsplit (modelSection M σ hσ)
  rwa [modelSection_factorSet] at hcob

/-- Non-vacuity benchmark on `SymQuandle.TrivialSwapBool × SymQuandle.TrivialSwapBool` with `ℤ`
coefficients: `QuandleExtCohomology₂` is nontrivial and witnesses a non-split quandle extension. -/
theorem nontrivial_quandleExtCohomology₂_prodTrivialSwapBool :
    Nontrivial (QuandleExtCohomology₂
      (SymQuandleModule.trivial (SymQuandle.TrivialSwapBool × SymQuandle.TrivialSwapBool) ℤ)) ∧
    ∃ E : SymQuandleExtension.{0, 0, 0}
      (SymQuandleModule.trivial (SymQuandle.TrivialSwapBool × SymQuandle.TrivialSwapBool) ℤ),
      E.HasEquivariantSection ∧ ¬ E.IsSplit := by
  let Q := SymQuandle.TrivialSwapBool × SymQuandle.TrivialSwapBool
  let M := SymQuandleModule.trivial Q ℤ
  let σ : FactorSet M.toSymRackModule :=
    fun p q ↦ signSwap p.1 * signSwap q.2 - signSwap q.1 * signSwap p.2
  have hσR : IsFactorSet M.toSymRackModule σ := isFactorSet_iff.mpr
    ⟨fun p q r ↦ by change σ p r + σ p q = σ p r + σ p q + 0; abel,
     fun p q ↦ by
       change signSwap (SymmetricRack.symm p.1) * signSwap q.2 -
           signSwap q.1 * signSwap (SymmetricRack.symm p.2) = -(σ p q)
       simp only [σ, signSwap_symm, neg_mul, mul_neg]; abel,
     fun p q ↦ by
       change signSwap p.1 * signSwap (SymmetricRack.symm q.2) -
           signSwap (SymmetricRack.symm q.1) * signSwap p.2 = -(σ p q)
       simp only [σ, signSwap_symm, neg_mul, mul_neg]; abel⟩
  have hσ : IsQuandleFactorSet M σ :=
    isQuandleFactorSet_iff.mpr ⟨hσR, fun p ↦ sub_self (signSwap p.1 * signSwap p.2)⟩
  have hnotcob : ¬ IsExtCoboundary M.toSymRackModule σ := by
    rintro ⟨v, hv, _⟩; have h1 := hv (.ofVal true, .ofVal true) (.ofVal true, .ofVal false)
    let a : ℤ := v (.ofVal true, .ofVal true); change (-2 : ℤ) = a + 0 - a at h1; omega
  let σSub : QuandleFactorSetSubgroup M := ⟨σ, mem_quandleFactorSetSubgroup_iff.mpr hσ⟩
  have hnz : (QuotientAddGroup.mk σSub : QuandleExtCohomology₂ M) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff, mem_quandleExtCoboundarySubgroup_iff]; exact hnotcob
  refine ⟨⟨QuotientAddGroup.mk σSub, 0, hnz⟩, modelQuandleExtension M σ hσ,
    modelQuandleExtension_hasEquivariantSection M σ hσ, fun hsplit ↦ hnotcob ?_⟩
  have hcob := SymRackExtension.isExtCoboundary_factorSet_of_isSplit hsplit
    (modelQuandleSection M σ hσ)
  rwa [modelQuandleSection_factorSet] at hcob
end Benchmarks

end Papers.arxiv_2401_14143

end
