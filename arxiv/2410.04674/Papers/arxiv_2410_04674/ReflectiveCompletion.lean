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

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Papers.arxiv_2410_04674.TClosedWeights

/-!
# Reflective Completion `κ X` and Idempotent `T`-Cocompletion

This module formalizes the second half of Section 4 of Kai Wang and Dexue Zhang,
*"The bounded ideal monad on the category of quasi-metric spaces and its algebras"*
(`arXiv:2410.04674`), constructing the idempotent `T`-cocompletion `κ X` of a quasi-metric space
and proving the reflective subcategory theorem for `𝕋`-algebras inside `qMet^t`:

- Subsets of `SigmaSpace T X` closed under `T`-colimits (`IsClosedUnderTColimits`),
  `T`-cocompleteness of closed subsets, and `T`-colimit preservation of the subset inclusion.
- The `T`-colimit completion `KappaSpace T X` (`κ X`), defined via the smallest subset
  `KappaSet T X` of `SigmaSpace T X` containing all representables and closed under `T`-colimits,
  together with its isometric `T`-colimit-preserving inclusion `kappaIncl` and `T`-cocompleteness
  of `KappaSpace T X`.
- The canonical isometric embedding `tMap : X → KappaSpace T X` and its `T`-colimit preservation.
- The universal extension property (`existsUnique_extension_kappaSpace`), the full and faithful
  inclusion functor `tAlgebraToQMetT : (T.toMonad hT).Algebra ⥤ QMetT T`, its reflector
  `kappaReflector` (`instReflectiveTAlgebraToQMetT`), and
  idempotency on `𝕋`-algebras (`reflectorObjAlgebraIso`, `reflector_obj_tAlgebra`).
- The isometric isomorphism `kappaSigmaIso` between `SigmaSpace T X` and
  `SigmaSpace T (KappaSpace T X)` induced by `tHat ⊣ tInv`.

## Main declarations

* `Papers.arxiv_2410_04674.IsClosedUnderTColimits`, `Papers.arxiv_2410_04674.KappaSet`,
  `Papers.arxiv_2410_04674.KappaSpace`, `Papers.arxiv_2410_04674.kappaIncl`
* `Papers.arxiv_2410_04674.tMap`, `Papers.arxiv_2410_04674.tMap_preservesTColimits`
* `Papers.arxiv_2410_04674.kappaEquivOfIsTCocomplete`,
  `Papers.arxiv_2410_04674.existsUnique_extension_kappaSpace`
* `Papers.arxiv_2410_04674.tAlgebraToQMetT`, `Papers.arxiv_2410_04674.kappaReflector`,
  `Papers.arxiv_2410_04674.instReflectiveTAlgebraToQMetT`,
  `Papers.arxiv_2410_04674.reflectorObjAlgebraIso`
* `Papers.arxiv_2410_04674.kappaSigmaIso`

## Source correspondence

* `main.tex`, Section 4 (lines 427–456):
  - Construction of `κ X` as intersection of `T`-colimit-closed subsets (line 427)
  - Preservation of `T`-colimits by `t : X → κ X` (`\label{t is T-cocontinuous}`, lines 429–434)
  - Reflective full subcategory `𝕋-Alg ⥤ qMet^t` (`\label{idempotent completion}`,
    lines 436–443) and idempotency on `𝕋`-algebras (line 448)
  - Isometry between `σ X` and `σ (κ X)` (lines 452–455)

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory Set

namespace Papers.arxiv_2410_04674

universe u v w

private lemma isWeightedColimit_iff_qdist {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X] (f : NonExpansiveMap K X) (φ : Weight K) (b : X) :
    IsWeightedColimit f φ b ↔
      ∀ x : X, qdist b x = qdist (Weight.pushforward f φ) (Weight.rep x) := by
  rw [isWeightedColimit_iff_pullback]
  refine forall_congr' fun x ↦ ?_
  rw [isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint f) φ (Weight.rep x)]

private lemma isWeightedColimit_of_comp_eq {K₁ K₂ : Type u} {X : Type v}
    [QuasiMetricSpace K₁] [QuasiMetricSpace K₂] [QuasiMetricSpace X]
    {f₁ : NonExpansiveMap K₁ X} {f₂ : NonExpansiveMap K₂ X}
    {incl : NonExpansiveMap K₁ K₂} (hcomp : f₂.comp incl = f₁)
    {φ : Weight K₁} {b : X} (hb : IsWeightedColimit f₁ φ b) :
    IsWeightedColimit f₂ (Weight.pushforward incl φ) b := by
  rw [isWeightedColimit_iff_qdist] at hb ⊢
  intro x
  rw [hb x, ← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp, hcomp]

private lemma isWeightedColimit_comp_of_pushforward {K₁ K₂ : Type u} {X : Type v}
    [QuasiMetricSpace K₁] [QuasiMetricSpace K₂] [QuasiMetricSpace X]
    {f₁ : NonExpansiveMap K₁ X} {f₂ : NonExpansiveMap K₂ X}
    {incl : NonExpansiveMap K₁ K₂} (hcomp : f₂.comp incl = f₁)
    {φ : Weight K₁} {b : X} (hb : IsWeightedColimit f₂ (Weight.pushforward incl φ) b) :
    IsWeightedColimit f₁ φ b := by
  rw [isWeightedColimit_iff_qdist] at hb ⊢
  intro x
  rw [hb x, ← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp, hcomp]

/-! ### Enriched Adjunctions, Isometries, and Weighted Colimits -/

/-- Left adjoint non-expansive maps preserve all weighted colimits. -/
theorem isWeightedColimit_comp_of_isLeftAdjointMap {A : Type v} {B : Type w} {K : Type u}
    [QuasiMetricSpace A] [QuasiMetricSpace B] [QuasiMetricSpace K]
    {L : NonExpansiveMap A B} {R : NonExpansiveMap B A} (hLR : IsLeftAdjointMap L R)
    {g : NonExpansiveMap K A} {ξ : Weight K} {a : A} (ha : IsWeightedColimit g ξ a) :
    IsWeightedColimit (L.comp g) ξ (L a) := by
  rw [isWeightedColimit_iff_pullback] at ha ⊢
  intro b
  rw [isLeftAdjointMap_iff.mp hLR a b, ha (R b)]
  congr 1
  ext k
  rw [Weight.pullback_apply, Weight.rep_apply, Weight.pullback_apply, Weight.rep_apply,
    NonExpansiveMap.comp_apply, isLeftAdjointMap_iff.mp hLR (g k) b]

/-- Any non-expansive map admitting a right adjoint preserves `T`-colimits. -/
theorem IsLeftAdjointMap.preservesTColimits (T : WeightClass.{u}) {A : Type u} {B : Type v}
    [QuasiMetricSpace A] [QuasiMetricSpace B]
    {L : NonExpansiveMap A B} {R : NonExpansiveMap B A} (hLR : IsLeftAdjointMap L R) :
    PreservesTColimits T L := by
  rw [preservesTColimits_iff_forall_weight]
  intro φ b hb
  have hcol : IsWeightedColimit (NonExpansiveMap.id A) φ.toWeight b :=
    (isWeightColimit_iff_weightedColimit φ.toWeight b).mp hb
  have hLcol := isWeightedColimit_comp_of_isLeftAdjointMap hLR hcol
  have hcomp : L.comp (NonExpansiveMap.id A) = L := by ext1 x; rfl
  rwa [hcomp] at hLcol

/-- Isometric non-expansive maps reflect weighted colimits of compositions whose colimit lies
in their image. -/
theorem isWeightedColimit_of_comp_isIsometric {K : Type u} {A : Type v} {B : Type w}
    [QuasiMetricSpace K] [QuasiMetricSpace A] [QuasiMetricSpace B]
    {ι : NonExpansiveMap A B} (hι : IsIsometric ι)
    {f : NonExpansiveMap K A} {ξ : Weight K} {a : A}
    (ha : IsWeightedColimit (ι.comp f) ξ (ι a)) :
    IsWeightedColimit f ξ a := by
  rw [isWeightedColimit_iff_pullback] at ha ⊢
  intro a'
  rw [← hι a a', ha (ι a')]
  congr 1
  ext k
  rw [Weight.pullback_apply, Weight.rep_apply, NonExpansiveMap.comp_apply,
    Weight.pullback_apply, Weight.rep_apply, hι (f k) a']

/-- Underlying non-expansive map of a `QuasiMetricIso`. -/
def QuasiMetricIso.toNonExpansiveMap {X : Type v} {Y : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (e : QuasiMetricIso X Y) :
    NonExpansiveMap X Y where
  toFun := e
  nonExpansive' := e.isIsometric.isNonExpansive

@[simp]
theorem QuasiMetricIso.toNonExpansiveMap_apply {X : Type v} {Y : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (e : QuasiMetricIso X Y) (x : X) :
    e.toNonExpansiveMap x = e x := by rfl

/-- Every `QuasiMetricIso` yields an enriched adjunction `e ⊣ e.symm`. -/
theorem QuasiMetricIso.isLeftAdjointMap {X : Type v} {Y : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (e : QuasiMetricIso X Y) :
    IsLeftAdjointMap e.toNonExpansiveMap e.symm.toNonExpansiveMap := by
  rw [isLeftAdjointMap_iff]
  intro x y
  have hy : e (e.symm y) = y := e.toEquiv.apply_symm_apply y
  rw [QuasiMetricIso.toNonExpansiveMap_apply, QuasiMetricIso.toNonExpansiveMap_apply,
    ← e.map_qdist x (e.symm y), hy]

/-- Every `QuasiMetricIso` preserves `T`-colimits. -/
theorem QuasiMetricIso.preservesTColimits (T : WeightClass.{u}) {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (e : QuasiMetricIso X Y) :
    PreservesTColimits T e.toNonExpansiveMap :=
  e.isLeftAdjointMap.preservesTColimits T

/-! ### Subsets Closed Under `T`-Colimits and the Completion `KappaSpace` -/

/-- Canonical subtype inclusion `S → SigmaSpace T X` for a subset `S : Set (SigmaSpace T X)`
(main.tex, line 427). -/
def sigmaSubIncl {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (S : Set (SigmaSpace T X)) : NonExpansiveMap S (SigmaSpace T X) where
  toFun := Subtype.val
  nonExpansive' _ _ := le_rfl

@[simp]
theorem sigmaSubIncl_apply {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (S : Set (SigmaSpace T X)) (φ : S) :
    sigmaSubIncl S φ = (φ : SigmaSpace T X) := by rfl

/-- The subset inclusion `sigmaSubIncl S` is isometric. -/
theorem sigmaSubIncl_isIsometric {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (S : Set (SigmaSpace T X)) : IsIsometric (sigmaSubIncl S) :=
  isIsometric_iff.mpr fun _ _ ↦ rfl

/-- A subset `S ⊆ SigmaSpace T X` is *closed under `T`-colimits* if every `Φ ∈ T.Space S` whose
weighted colimit along `sigmaSubIncl S` in `SigmaSpace T X` is `b` satisfies `b ∈ S`
(main.tex, line 427). -/
def IsClosedUnderTColimits (T : WeightClass.{u}) {X : Type u} [QuasiMetricSpace X]
    (S : Set (SigmaSpace T X)) : Prop :=
  ∀ (Φ : T.Space S) (b : SigmaSpace T X), IsWeightedColimit (sigmaSubIncl S) Φ.toWeight b → b ∈ S

@[simp, grind =]
theorem isClosedUnderTColimits_iff (T : WeightClass.{u}) {X : Type u} [QuasiMetricSpace X]
    {S : Set (SigmaSpace T X)} :
    IsClosedUnderTColimits T S ↔
      ∀ (Φ : T.Space S) (b : SigmaSpace T X),
        IsWeightedColimit (sigmaSubIncl S) Φ.toWeight b → b ∈ S :=
  Iff.rfl

private lemma isWeightColimit_subtype_of_isWeightedColimit {T : WeightClass.{u}} {X : Type u}
    [QuasiMetricSpace X] {S : Set (SigmaSpace T X)} {Φ : Weight S} {b : SigmaSpace T X}
    (hb : IsWeightedColimit (sigmaSubIncl S) Φ b) (hbS : b ∈ S) :
    IsWeightColimit Φ (⟨b, hbS⟩ : S) := by
  rw [isWeightColimit_iff]
  intro χ
  rw [qdist_subtype, (isWeightedColimit_iff_pullback (sigmaSubIncl S) Φ b).mp hb χ.1]
  congr 1
  ext ψ
  rw [Weight.pullback_apply, Weight.rep_apply, Weight.rep_apply, sigmaSubIncl_apply, qdist_subtype]

/-- Any subset `S ⊆ SigmaSpace T X` closed under `T`-colimits is `T`-cocomplete (main.tex,
line 427). -/
theorem isTCocomplete_of_isClosedUnderTColimits {T : WeightClass.{u}} {X : Type u}
    [QuasiMetricSpace X] {S : Set (SigmaSpace T X)} (hS : IsClosedUnderTColimits T S) :
    IsTCocomplete T S := by
  rw [isTCocomplete_iff_forall_weight]
  intro Φ
  obtain ⟨b, hb⟩ :=
    (isCocomplete_sigmaSpace T X).exists_weightedColimit (sigmaSubIncl S) Φ.toWeight
  have hbS : b ∈ S := hS Φ b hb
  exact ⟨⟨b, hbS⟩, isWeightColimit_subtype_of_isWeightedColimit hb hbS⟩

/-- For any subset `S ⊆ SigmaSpace T X` closed under `T`-colimits, the inclusion `sigmaSubIncl S`
preserves `T`-colimits. -/
theorem preservesTColimits_sigmaSubIncl_of_isClosed {T : WeightClass.{u}} {X : Type u}
    [QuasiMetricSpace X] {S : Set (SigmaSpace T X)} (hS : IsClosedUnderTColimits T S) :
    PreservesTColimits T (sigmaSubIncl S) := by
  rw [preservesTColimits_iff_forall_weight]
  intro Φ b' hb'
  obtain ⟨b, hb⟩ :=
    (isCocomplete_sigmaSpace T X).exists_weightedColimit (sigmaSubIncl S) Φ.toWeight
  have hbS : b ∈ S := hS Φ b hb
  have heq : b' = ⟨b, hbS⟩ :=
    IsWeightColimit.unique hb' (isWeightColimit_subtype_of_isWeightedColimit hb hbS)
  subst heq
  exact hb

/-- The subset `κ X ⊆ SigmaSpace T X`, defined as the intersection of all subsets of
`SigmaSpace T X` containing all representable weights `sMap T X x` and closed under `T`-colimits
(main.tex, line 427). -/
def KappaSet (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] : Set (SigmaSpace T X) :=
  ⋂₀ { S : Set (SigmaSpace T X) | (∀ x : X, sMap T X x ∈ S) ∧ IsClosedUnderTColimits T S }

/-- Every representable `T`-closed weight `sMap T X x` belongs to `KappaSet T X`
(main.tex, line 427). -/
theorem sMap_mem_kappaSet (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] (x : X) :
    sMap T X x ∈ KappaSet T X :=
  Set.mem_sInter.mpr fun _ hS ↦ hS.1 x

/-- `KappaSet T X` is closed under `T`-colimits in `SigmaSpace T X` (main.tex, line 427). -/
theorem kappaSet_isClosedUnderTColimits (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsClosedUnderTColimits T (KappaSet T X) := by
  intro Φ b hb S hS
  let incl : NonExpansiveMap (KappaSet T X) S :=
    { toFun := fun φ ↦ ⟨φ.1, Set.mem_sInter.mp φ.2 S hS⟩
      nonExpansive' := fun _ _ ↦ le_rfl }
  have hcomp : (sigmaSubIncl S).comp incl = sigmaSubIncl (KappaSet T X) := by ext1 φ; rfl
  exact hS.2 ⟨Weight.pushforward incl Φ.toWeight, T.pushforward_mem incl Φ.mem⟩ b
    (isWeightedColimit_of_comp_eq hcomp hb)

/-- Any subset of `SigmaSpace T X` containing all representable weights `sMap T X x` and closed
under `T`-colimits contains `KappaSet T X` (main.tex, line 427). -/
theorem kappaSet_subset_of_closed {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    {S : Set (SigmaSpace T X)} (hrep : ∀ x : X, sMap T X x ∈ S)
    (hclosed : IsClosedUnderTColimits T S) :
    KappaSet T X ⊆ S :=
  fun _ hφ ↦ Set.mem_sInter.mp hφ S ⟨hrep, hclosed⟩

/-- The `T`-colimit completion `κ X` of `(X, d)`, bundling elements of `SigmaSpace T X` belonging
to `KappaSet T X` (main.tex, line 427). -/
@[ext]
structure KappaSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] : Type u where
  /-- Underlying `T`-closed weight in `SigmaSpace T X`. -/
  toSigma : SigmaSpace T X
  /-- Proof that `toSigma` lies in `KappaSet T X`. -/
  mem' : toSigma ∈ KappaSet T X

instance instFunLikeKappaSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    FunLike (KappaSpace T X) X ℝ≥0∞ where
  coe φ := φ.toSigma
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

/-- Function extensionality for `KappaSpace T X`. -/
theorem KappaSpace.ext_apply {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    {φ ψ : KappaSpace T X} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  KappaSpace.ext (SigmaSpace.ext_apply h)

/-- Every element of `KappaSpace T X` lies in `KappaSet T X`. -/
theorem KappaSpace.mem {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (φ : KappaSpace T X) : φ.toSigma ∈ KappaSet T X :=
  φ.mem'

/-- `KappaSpace.toSigma` is injective. -/
theorem KappaSpace.toSigma_injective {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X] :
    Function.Injective (KappaSpace.toSigma : KappaSpace T X → SigmaSpace T X) :=
  fun _ _ h ↦ KappaSpace.ext h

/-- Inherited quasi-metric space structure on `KappaSpace T X` (main.tex, line 427). -/
noncomputable instance instQuasiMetricSpaceKappaSpace (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] : QuasiMetricSpace (KappaSpace T X) where
  qdist φ ψ := qdist φ.toSigma ψ.toSigma
  qdist_self φ := qdist_self φ.toSigma
  qdist_triangle φ ψ χ := qdist_triangle φ.toSigma ψ.toSigma χ.toSigma
  eq_of_qdist_eq_zero h₁ h₂ := KappaSpace.ext (eq_of_qdist_eq_zero h₁ h₂)

@[simp, grind =]
theorem qdist_kappaSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (φ ψ : KappaSpace T X) : qdist φ ψ = qdist φ.toSigma ψ.toSigma := by rfl

/-- Canonical inclusion `KappaSpace T X → SigmaSpace T X` (main.tex, line 427). -/
def kappaIncl (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap (KappaSpace T X) (SigmaSpace T X) where
  toFun := KappaSpace.toSigma
  nonExpansive' _ _ := le_rfl

@[simp]
theorem kappaIncl_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (φ : KappaSpace T X) : kappaIncl T X φ = φ.toSigma := by rfl

/-- The inclusion `kappaIncl T X : KappaSpace T X → SigmaSpace T X` is isometric. -/
theorem kappaIncl_isIsometric (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsIsometric (kappaIncl T X) :=
  isIsometric_iff.mpr fun _ _ ↦ rfl

private lemma isWeightColimit_kappaSpace_of_isWeightedColimit {T : WeightClass.{u}} {X : Type u}
    [QuasiMetricSpace X] {Φ : Weight (KappaSpace T X)} {b : SigmaSpace T X}
    (hb : IsWeightedColimit (kappaIncl T X) Φ b) (hbK : b ∈ KappaSet T X) :
    IsWeightColimit Φ (⟨b, hbK⟩ : KappaSpace T X) := by
  rw [isWeightColimit_iff]
  intro χ
  rw [qdist_kappaSpace, (isWeightedColimit_iff_pullback (kappaIncl T X) Φ b).mp hb χ.toSigma]
  congr 1
  ext ψ
  rw [Weight.pullback_apply, Weight.rep_apply, Weight.rep_apply, kappaIncl_apply, qdist_kappaSpace]

private lemma exists_colimit_kappaIncl {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (Φ : T.Space (KappaSpace T X)) :
    ∃ bK : KappaSpace T X,
      IsWeightedColimit (kappaIncl T X) Φ.toWeight bK.toSigma ∧ IsWeightColimit Φ.toWeight bK := by
  let toSub : NonExpansiveMap (KappaSpace T X) (KappaSet T X) :=
    { toFun := fun φ ↦ ⟨φ.toSigma, φ.mem⟩
      nonExpansive' := fun _ _ ↦ le_rfl }
  have hcomp : (sigmaSubIncl (KappaSet T X)).comp toSub = kappaIncl T X := by ext1 φ; rfl
  let Φ' : T.Space (KappaSet T X) :=
    ⟨Weight.pushforward toSub Φ.toWeight, T.pushforward_mem toSub Φ.mem⟩
  obtain ⟨b, hb⟩ :=
    (isCocomplete_sigmaSpace T X).exists_weightedColimit (kappaIncl T X) Φ.toWeight
  have hbK : b ∈ KappaSet T X :=
    kappaSet_isClosedUnderTColimits T X Φ' b (isWeightedColimit_of_comp_eq hcomp hb)
  exact ⟨⟨b, hbK⟩, hb, isWeightColimit_kappaSpace_of_isWeightedColimit hb hbK⟩

/-- `KappaSpace T X` is `T`-cocomplete (main.tex, line 427). -/
theorem isTCocomplete_kappaSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsTCocomplete T (KappaSpace T X) := by
  rw [isTCocomplete_iff_forall_weight]
  intro Φ
  obtain ⟨bK, _, hbK⟩ := exists_colimit_kappaIncl Φ
  exact ⟨bK, hbK⟩

/-- The inclusion `kappaIncl T X : KappaSpace T X → SigmaSpace T X` preserves `T`-colimits
(main.tex, lines 427 and 434). -/
theorem kappaIncl_preservesTColimits (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    PreservesTColimits T (kappaIncl T X) := by
  rw [preservesTColimits_iff_forall_weight]
  intro Φ b₀ hb₀
  obtain ⟨bK, hb_sigma, hbK⟩ := exists_colimit_kappaIncl Φ
  have heq : b₀ = bK := IsWeightColimit.unique hb₀ hbK
  subst heq
  exact hb_sigma

private lemma exists_colimit_of_subset_kappaSet {T : WeightClass.{u}} {X : Type u}
    [QuasiMetricSpace X] {S : Set (SigmaSpace T X)} (incl : NonExpansiveMap S (KappaSpace T X))
    (hcomp : (kappaIncl T X).comp incl = sigmaSubIncl S) (Φ : T.Space S)
    {b : SigmaSpace T X} (hb : IsWeightedColimit (sigmaSubIncl S) Φ.toWeight b) :
    ∃ bK : KappaSpace T X,
      b = bK.toSigma ∧ IsWeightColimit (Weight.pushforward incl Φ.toWeight) bK := by
  let ΦK : T.Space (KappaSpace T X) :=
    ⟨Weight.pushforward incl Φ.toWeight, T.pushforward_mem incl Φ.mem⟩
  obtain ⟨bK, hbK⟩ := (isTCocomplete_iff_forall_weight T (KappaSpace T X)).mp
    (isTCocomplete_kappaSpace T X) ΦK
  have hbK_sigma : IsWeightedColimit (kappaIncl T X) ΦK.toWeight (kappaIncl T X bK) :=
    (preservesTColimits_iff_forall_weight T (kappaIncl T X)).mp
      (kappaIncl_preservesTColimits T X) ΦK bK hbK
  exact ⟨bK,
    IsWeightedColimit.unique hb (isWeightedColimit_comp_of_pushforward hcomp hbK_sigma), hbK⟩

/-! ### Canonical Embedding `t : X → κ X` and `T`-Cocontinuity -/

/-- Canonical embedding `t : X → KappaSpace T X` sending `x` to `sMap T X x` (main.tex,
line 430). -/
noncomputable def tMap (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap X (KappaSpace T X) where
  toFun x := ⟨sMap T X x, sMap_mem_kappaSet T X x⟩
  nonExpansive' x₁ x₂ := (sMap T X).qdist_le x₁ x₂

@[simp]
theorem tMap_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] (x : X) :
    (tMap T X x).toSigma = sMap T X x := by rfl

/-- The canonical embedding `tMap T X` followed by `kappaIncl T X` equals `sMap T X`. -/
theorem kappaIncl_comp_tMap (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    (kappaIncl T X).comp (tMap T X) = sMap T X := by
  ext1 x
  rfl

/-- The canonical embedding `tMap T X : X → KappaSpace T X` is isometric. -/
theorem tMap_isIsometric (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsIsometric (tMap T X) := by
  rw [isIsometric_iff]
  intro x₁ x₂
  rw [qdist_kappaSpace, tMap_apply, tMap_apply]
  exact sMap_isIsometric T X x₁ x₂

/-- The canonical embedding `t : X → KappaSpace T X` preserves `T`-colimits
(`\label{t is T-cocontinuous}`, main.tex lines 429–434). -/
theorem tMap_preservesTColimits (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    PreservesTColimits T (tMap T X) := by
  rw [preservesTColimits_iff_forall_weight]
  intro φ b hb
  let φK : T.Space (KappaSpace T X) :=
    ⟨Weight.pushforward (tMap T X) φ.toWeight, T.pushforward_mem (tMap T X) φ.mem⟩
  obtain ⟨χ, hχ⟩ := (isTCocomplete_iff_forall_weight T (KappaSpace T X)).mp
    (isTCocomplete_kappaSpace T X) φK
  have hχ_w : IsWeightedColimit (tMap T X) φ.toWeight χ :=
    (isWeightedColimit_iff_pullback (tMap T X) φ.toWeight χ).mpr fun ψ ↦ by
      rw [isWeightColimit_iff.mp hχ ψ,
        isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint (tMap T X))
          φ.toWeight (Weight.rep ψ)]
  have hχ_sigma : IsWeightedColimit (sMap T X) φ.toWeight (kappaIncl T X χ) :=
    isWeightedColimit_comp_of_pushforward (kappaIncl_comp_tMap T X)
      ((preservesTColimits_iff_forall_weight T (kappaIncl T X)).mp
        (kappaIncl_preservesTColimits T X) φK χ hχ)
  have hb_sigma : IsWeightedColimit (sMap T X) φ.toWeight (sMap T X b) :=
    (preservesTColimits_iff_forall_weight T (sMap T X)).mp (sMap_preservesTColimits T X) φ b hb
  have heq : kappaIncl T X χ = kappaIncl T X (tMap T X b) := by
    simp only [kappaIncl_apply, tMap_apply]
    exact IsWeightedColimit.unique hχ_sigma hb_sigma
  have hχ_eq : χ = tMap T X b := (kappaIncl_isIsometric T X).injective heq
  subst hχ_eq
  exact hχ_w

/-! ### Universal Extension Property and Reflective Inclusion `𝕋-Alg ⥤ qMet^t` -/

/-- In a `T`-cocomplete space `Y`, every element of `KappaSpace T Y` is representable by an
element of `Y` (main.tex, line 441). -/
theorem exists_sMap_eq_of_isTCocomplete {T : WeightClass.{u}} {Y : Type u} [QuasiMetricSpace Y]
    (hY : IsTCocomplete T Y) (φ : KappaSpace T Y) :
    ∃ y : Y, φ.toSigma = sMap T Y y := by
  let S : Set (SigmaSpace T Y) := { ψ : SigmaSpace T Y | ∃ y : Y, ψ = sMap T Y y }
  have hrep : ∀ y : Y, sMap T Y y ∈ S := fun y ↦ ⟨y, rfl⟩
  have hclosed : IsClosedUnderTColimits T S := by
    intro Φ b hb
    choose r hr using fun ψ : S ↦ ψ.2
    let rMap : NonExpansiveMap S Y :=
      { toFun := r
        nonExpansive' := fun ψ₁ ψ₂ ↦ by
          rw [← sMap_isIsometric T Y (r ψ₁) (r ψ₂), ← hr ψ₁, ← hr ψ₂, qdist_subtype] }
    have hcomp : (sMap T Y).comp rMap = sigmaSubIncl S := by ext1 ψ; exact (hr ψ).symm
    let ψY : T.Space Y := ⟨Weight.pushforward rMap Φ.toWeight, T.pushforward_mem rMap Φ.mem⟩
    obtain ⟨y, hy⟩ := (isTCocomplete_iff_forall_weight T Y).mp hY ψY
    have hy_sigma : IsWeightedColimit (sMap T Y) ψY.toWeight (sMap T Y y) :=
      (preservesTColimits_iff_forall_weight T (sMap T Y)).mp (sMap_preservesTColimits T Y) ψY y hy
    exact ⟨y, IsWeightedColimit.unique (isWeightedColimit_of_comp_eq hcomp hb) hy_sigma⟩
  exact kappaSet_subset_of_closed hrep hclosed φ.mem

/-- For any `T`-cocomplete quasi-metric space `Y`, `tMap T Y : Y → KappaSpace T Y` is an
isometric isomorphism `Y ≃ᵢ KappaSpace T Y` (main.tex, line 441). -/
noncomputable def kappaEquivOfIsTCocomplete {T : WeightClass.{u}} {Y : Type u}
    [QuasiMetricSpace Y] (hY : IsTCocomplete T Y) :
    QuasiMetricIso Y (KappaSpace T Y) where
  toFun := tMap T Y
  invFun φ := Classical.choose (exists_sMap_eq_of_isTCocomplete hY φ)
  left_inv y := (sMap_isIsometric T Y).injective
    (Classical.choose_spec (exists_sMap_eq_of_isTCocomplete hY (tMap T Y y))).symm
  right_inv φ := by
    apply KappaSpace.ext
    rw [tMap_apply]
    exact (Classical.choose_spec (exists_sMap_eq_of_isTCocomplete hY φ)).symm
  map_qdist' := tMap_isIsometric T Y

@[simp]
theorem kappaEquivOfIsTCocomplete_apply {T : WeightClass.{u}} {Y : Type u}
    [QuasiMetricSpace Y] (hY : IsTCocomplete T Y) (y : Y) :
    kappaEquivOfIsTCocomplete hY y = tMap T Y y := by rfl

@[simp]
theorem kappaEquivOfIsTCocomplete_symm_tMap {T : WeightClass.{u}} {Y : Type u}
    [QuasiMetricSpace Y] (hY : IsTCocomplete T Y) (y : Y) :
    (kappaEquivOfIsTCocomplete hY).symm (tMap T Y y) = y :=
  (kappaEquivOfIsTCocomplete hY).left_inv y

@[simp]
theorem tMap_kappaEquivOfIsTCocomplete_symm {T : WeightClass.{u}} {Y : Type u}
    [QuasiMetricSpace Y] (hY : IsTCocomplete T Y) (φ : KappaSpace T Y) :
    tMap T Y ((kappaEquivOfIsTCocomplete hY).symm φ) = φ :=
  (kappaEquivOfIsTCocomplete hY).right_inv φ

/-- Every element `φ : KappaSpace T X` maps under `tPushforward T f` (for `T`-cocontinuous
`f : X → Y` into a `T`-cocomplete `Y`) to a representable weight `sMap T Y y`
(main.tex, line 441). -/
theorem exists_sMap_eq_tPushforward {T : WeightClass.{u}} {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (hY : IsTCocomplete T Y)
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) (φ : KappaSpace T X) :
    ∃ y : Y, tPushforward T f φ.toSigma = sMap T Y y := by
  let S : Set (SigmaSpace T X) :=
    { ψ : SigmaSpace T X | ∃ y : Y, tPushforward T f ψ = sMap T Y y }
  have hrep : ∀ x : X, sMap T X x ∈ S := fun x ↦ ⟨f x, tPushforward_sMap T f x⟩
  have hclosed : IsClosedUnderTColimits T S := by
    intro Φ b hb
    have hb_push :
        IsWeightedColimit ((tPushforward T f).comp (sigmaSubIncl S)) Φ.toWeight
          (tPushforward T f b) :=
      isWeightedColimit_comp_of_isLeftAdjointMap (tPushforward_isLeftAdjoint T f hf) hb
    choose r hr using fun ψ : S ↦ ψ.2
    let rMap : NonExpansiveMap S Y :=
      { toFun := r
        nonExpansive' := fun ψ₁ ψ₂ ↦ by
          rw [← sMap_isIsometric T Y (r ψ₁) (r ψ₂), ← hr ψ₁, ← hr ψ₂]
          exact (tPushforward T f).qdist_le ψ₁.1 ψ₂.1 }
    have hcomp : (sMap T Y).comp rMap = (tPushforward T f).comp (sigmaSubIncl S) := by
      ext1 ψ; exact (hr ψ).symm
    let ψY : T.Space Y := ⟨Weight.pushforward rMap Φ.toWeight, T.pushforward_mem rMap Φ.mem⟩
    obtain ⟨y, hy⟩ := (isTCocomplete_iff_forall_weight T Y).mp hY ψY
    have hy_sigma : IsWeightedColimit (sMap T Y) ψY.toWeight (sMap T Y y) :=
      (preservesTColimits_iff_forall_weight T (sMap T Y)).mp (sMap_preservesTColimits T Y) ψY y hy
    exact ⟨y,
      IsWeightedColimit.unique hb_push (isWeightedColimit_comp_of_pushforward hcomp hy_sigma)⟩
  exact kappaSet_subset_of_closed hrep hclosed φ.mem

/-- Canonical extension `κ X → Y` of a `T`-colimit-preserving map `f : X → Y` into a
`T`-cocomplete space `Y` (main.tex, line 441). -/
noncomputable def kappaLift (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (hY : IsTCocomplete T Y)
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) :
    NonExpansiveMap (KappaSpace T X) Y where
  toFun φ := Classical.choose (exists_sMap_eq_tPushforward hY f hf φ)
  nonExpansive' φ₁ φ₂ := by
    rw [← sMap_isIsometric T Y _ _,
      ← Classical.choose_spec (exists_sMap_eq_tPushforward hY f hf φ₁),
      ← Classical.choose_spec (exists_sMap_eq_tPushforward hY f hf φ₂)]
    exact (tPushforward T f).qdist_le φ₁.toSigma φ₂.toSigma

/-- Pointwise relation `sMap T Y (kappaLift T hY f hf φ) = tPushforward T f φ.toSigma`. -/
theorem sMap_kappaLift {T : WeightClass.{u}} {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (hY : IsTCocomplete T Y)
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) (φ : KappaSpace T X) :
    sMap T Y (kappaLift T hY f hf φ) = tPushforward T f φ.toSigma :=
  (Classical.choose_spec (exists_sMap_eq_tPushforward hY f hf φ)).symm

/-- Composition relation `(sMap T Y).comp (kappaLift T hY f hf) = ...`. -/
theorem sMap_comp_kappaLift {T : WeightClass.{u}} {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (hY : IsTCocomplete T Y)
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) :
    (sMap T Y).comp (kappaLift T hY f hf) = (tPushforward T f).comp (kappaIncl T X) := by
  ext1 φ
  exact sMap_kappaLift hY f hf φ

/-- `kappaLift T hY f hf` extends `f` along `tMap T X`. -/
theorem kappaLift_comp_tMap (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (hY : IsTCocomplete T Y)
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) :
    (kappaLift T hY f hf).comp (tMap T X) = f := by
  ext1 x
  apply (sMap_isIsometric T Y).injective
  rw [NonExpansiveMap.comp_apply, sMap_kappaLift, tMap_apply, tPushforward_sMap]

@[simp]
theorem kappaLift_tMap (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (hY : IsTCocomplete T Y)
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) (x : X) :
    kappaLift T hY f hf (tMap T X x) = f x :=
  congrArg (fun m ↦ m x) (kappaLift_comp_tMap T hY f hf)

/-- The canonical extension `kappaLift T hY f hf` preserves `T`-colimits (main.tex, line 441). -/
theorem kappaLift_preservesTColimits (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (hY : IsTCocomplete T Y)
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) :
    PreservesTColimits T (kappaLift T hY f hf) := by
  rw [preservesTColimits_iff_forall_weight]
  intro Φ b hb
  have hb_sigma : IsWeightedColimit (kappaIncl T X) Φ.toWeight (kappaIncl T X b) :=
    (preservesTColimits_iff_forall_weight T (kappaIncl T X)).mp
      (kappaIncl_preservesTColimits T X) Φ b hb
  have hb_push :=
    isWeightedColimit_comp_of_isLeftAdjointMap (tPushforward_isLeftAdjoint T f hf) hb_sigma
  rw [← sMap_comp_kappaLift hY f hf] at hb_push
  change IsWeightedColimit ((sMap T Y).comp (kappaLift T hY f hf)) Φ.toWeight
      (tPushforward T f b.toSigma) at hb_push
  rw [← sMap_kappaLift hY f hf b] at hb_push
  exact isWeightedColimit_of_comp_isIsometric (sMap_isIsometric T Y) hb_push

/-- Uniqueness of `T`-colimit-preserving extensions along `tMap T X` (main.tex, line 443). -/
theorem kappaLift_unique {T : WeightClass.{u}} {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {g₁ g₂ : NonExpansiveMap (KappaSpace T X) Y}
    (hg₁ : PreservesTColimits T g₁) (hg₂ : PreservesTColimits T g₂)
    (heq : g₁.comp (tMap T X) = g₂.comp (tMap T X)) :
    g₁ = g₂ := by
  let S : Set (SigmaSpace T X) :=
    { φ : SigmaSpace T X | ∃ hφ : φ ∈ KappaSet T X, g₁ ⟨φ, hφ⟩ = g₂ ⟨φ, hφ⟩ }
  have hrep : ∀ x : X, sMap T X x ∈ S := fun x ↦
    ⟨sMap_mem_kappaSet T X x, congrArg (fun m ↦ m x) heq⟩
  have hclosed : IsClosedUnderTColimits T S := by
    intro Φ b hb
    let incl : NonExpansiveMap S (KappaSpace T X) :=
      { toFun := fun ψ ↦ ⟨ψ.1, ψ.2.1⟩
        nonExpansive' := fun _ _ ↦ le_rfl }
    have hcomp_incl : (kappaIncl T X).comp incl = sigmaSubIncl S := by ext1 ψ; rfl
    obtain ⟨bK, hbeq, hbK⟩ := exists_colimit_of_subset_kappaSet incl hcomp_incl Φ hb
    have hb_mem : b ∈ KappaSet T X := hbeq ▸ bK.mem
    have hbK_eq : bK = ⟨b, hb_mem⟩ := KappaSpace.ext hbeq.symm
    let ΦK : T.Space (KappaSpace T X) :=
      ⟨Weight.pushforward incl Φ.toWeight, T.pushforward_mem incl Φ.mem⟩
    have hcol₁ : IsWeightedColimit g₁ ΦK.toWeight (g₁ bK) :=
      (preservesTColimits_iff_forall_weight T g₁).mp hg₁ ΦK bK hbK
    have hcol₂ : IsWeightedColimit g₂ ΦK.toWeight (g₂ bK) :=
      (preservesTColimits_iff_forall_weight T g₂).mp hg₂ ΦK bK hbK
    have hg_comp : g₁.comp incl = g₂.comp incl := by ext1 ψ; exact ψ.2.2
    have hcol₁' : IsWeightedColimit g₂ ΦK.toWeight (g₁ bK) := by
      rw [isWeightedColimit_iff_qdist] at hcol₁ ⊢
      intro y
      rw [hcol₁ y]
      dsimp only [ΦK]
      rw [← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp, hg_comp,
        Weight.pushforward_comp, NonExpansiveMap.comp_apply]
    refine ⟨hb_mem, ?_⟩
    rw [← hbK_eq]
    exact IsWeightedColimit.unique hcol₁' hcol₂
  ext1 φ
  obtain ⟨_, hφ⟩ := kappaSet_subset_of_closed hrep hclosed φ.mem
  exact hφ

/-- **Universal property of `KappaSpace T X`** (`\label{idempotent completion}`, main.tex
lines 436–443): any `T`-colimit-preserving non-expansive map `f : X → Y` into a `T`-cocomplete
space `Y` factors uniquely through `tMap T X : X → KappaSpace T X` via a `T`-colimit-preserving
non-expansive map `g : KappaSpace T X → Y`. -/
theorem existsUnique_extension_kappaSpace {T : WeightClass.{u}} {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (hY : IsTCocomplete T Y)
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) :
    ∃! g : NonExpansiveMap (KappaSpace T X) Y, PreservesTColimits T g ∧ g.comp (tMap T X) = f :=
  ⟨kappaLift T hY f hf, ⟨kappaLift_preservesTColimits T hY f hf, kappaLift_comp_tMap T hY f hf⟩,
    fun _ ⟨hg_pres, hg_comp⟩ ↦
      kappaLift_unique hg_pres (kappaLift_preservesTColimits T hY f hf)
        (hg_comp.trans (kappaLift_comp_tMap T hY f hf).symm)⟩

/-- Inclusion functor `(T.toMonad hT).Algebra ⥤ QMetT T` viewing each `𝕋`-algebra as a
quasi-metric space and each `𝕋`-algebra homomorphism as a `T`-colimit-preserving non-expansive
map (main.tex, line 436). -/
@[expose] noncomputable def tAlgebraToQMetT (T : WeightClass.{u}) (hT : T.IsSaturated) :
    (T.toMonad hT).Algebra ⥤ QMetT T where
  obj A := QMetT.of T A.A
  map {A B} h := QMetT.ofHom (QMet.homToMap h.f)
    ((T.exists_algebraHom_iff_preservesTColimits hT A B h.f).mp ⟨h, rfl⟩)
  map_id _ := QMetT.hom_ext fun _ ↦ rfl
  map_comp _ _ := QMetT.hom_ext fun _ ↦ rfl

@[simp]
theorem tAlgebraToQMetT_obj_coe (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) :
    ((tAlgebraToQMetT T hT).obj A : Type u) = A.A := by rfl

@[simp]
theorem tAlgebraToQMetT_map (T : WeightClass.{u}) (hT : T.IsSaturated)
    {A B : (T.toMonad hT).Algebra} (f : A ⟶ B) :
    QMetT.homToMap ((tAlgebraToQMetT T hT).map f) = QMet.homToMap f.f := by rfl

/-- The inclusion `tAlgebraToQMetT T hT` is faithful (main.tex, line 436). -/
instance instFaithfulTAlgebraToQMetT (T : WeightClass.{u}) (hT : T.IsSaturated) :
    (tAlgebraToQMetT T hT).Faithful where
  map_injective {_ _} _ _ heq := by
    ext1
    exact congrArg (fun m ↦ QMet.ofHom (QMetT.homToMap m)) heq

/-- The inclusion `tAlgebraToQMetT T hT` is full (main.tex, line 436). -/
instance instFullTAlgebraToQMetT (T : WeightClass.{u}) (hT : T.IsSaturated) :
    (tAlgebraToQMetT T hT).Full where
  map_surjective {A B} g := by
    let g' : NonExpansiveMap A.A B.A := QMetT.homToMap g
    obtain ⟨h, hh⟩ :=
      (T.exists_algebraHom_iff_preservesTColimits hT A B (QMet.ofHom g')).mpr g.preserves'
    refine ⟨h, QMetT.hom_ext fun x ↦ ?_⟩
    change QMet.homToMap h.f x = g' x
    rw [hh, QMet.homToMap_ofHom]

/-- Chosen left adjoint `T.Space (KappaSpace T X) → KappaSpace T X` to `T.yonedaEmb`. -/
noncomputable def kappaLeftAdjoint (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap (T.Space (KappaSpace T X)) (KappaSpace T X) :=
  Classical.choose ((T.isTCocomplete_iff_exists_leftAdjoint (KappaSpace T X)).mp
    (isTCocomplete_kappaSpace T X))

/-- `kappaLeftAdjoint T X` is left adjoint to `T.yonedaEmb (KappaSpace T X)`. -/
theorem kappaLeftAdjoint_isLeftAdjoint (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsLeftAdjointMap (kappaLeftAdjoint T X) (T.yonedaEmb (KappaSpace T X)) :=
  Classical.choose_spec ((T.isTCocomplete_iff_exists_leftAdjoint (KappaSpace T X)).mp
    (isTCocomplete_kappaSpace T X))

/-- `𝕋`-algebra structure on `KappaSpace T X` with explicit carrier `QMet.of (KappaSpace T X)`. -/
@[expose] noncomputable def kappaAlgebra (T : WeightClass.{u}) (hT : T.IsSaturated)
    (X : Type u) [QuasiMetricSpace X] : (T.toMonad hT).Algebra where
  A := QMet.of (KappaSpace T X)
  a := QMet.ofHom (kappaLeftAdjoint T X)
  unit := QMet.hom_ext fun x ↦ by
    change kappaLeftAdjoint T X (T.yonedaEmb (KappaSpace T X) x) = x
    have hL := isLeftAdjointMap_iff.mp (kappaLeftAdjoint_isLeftAdjoint T X)
    refine eq_of_qdist_eq_zero ?_ ?_
    · rw [hL (T.yonedaEmb (KappaSpace T X) x) x, qdist_self]
    · have h := hL (T.yonedaEmb (KappaSpace T X) x)
        (kappaLeftAdjoint T X (T.yonedaEmb (KappaSpace T X) x))
      rw [qdist_self, isIsometric_iff.mp (T.yonedaEmb_isIsometric (KappaSpace T X)) x
        (kappaLeftAdjoint T X (T.yonedaEmb (KappaSpace T X) x))] at h
      exact h.symm
  assoc := QMet.hom_ext fun Φ ↦ by
    let K := KappaSpace T X
    suffices h : ∀ Φ' : T.Space (T.Space K),
        kappaLeftAdjoint T X (T.mulMap hT K Φ') =
          kappaLeftAdjoint T X (T.map (kappaLeftAdjoint T X) Φ') from h Φ
    intro Φ'
    have hL' := isLeftAdjointMap_iff.mp (kappaLeftAdjoint_isLeftAdjoint T X)
    have hm' := isLeftAdjointMap_iff.mp (T.mulMap_isLeftAdjoint hT K)
    have hpb : ∀ y : K,
        qdist Φ' (T.yonedaEmb (T.Space K) (T.yonedaEmb K y)) =
          qdist (T.map (kappaLeftAdjoint T X) Φ') (T.yonedaEmb K y) := fun y ↦ by
      rw [WeightClass.qdist_space, WeightClass.qdist_space, WeightClass.map_apply,
        WeightClass.yonedaEmb_apply, WeightClass.yonedaEmb_apply,
        isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint (kappaLeftAdjoint T X))
          Φ'.toWeight (Weight.rep y)]
      congr 1
      ext φ
      rw [Weight.pullback_apply, Weight.rep_apply, Weight.rep_apply, hL' φ y]
    refine eq_of_qdist_eq_zero ?_ ?_
    · rw [hL' (T.mulMap hT K Φ') _, hm' Φ' _, hpb _, ← hL' (T.map (kappaLeftAdjoint T X) Φ') _,
        qdist_self]
    · rw [hL' (T.map (kappaLeftAdjoint T X) Φ') _, ← hpb _, ← hm' Φ' _,
        ← hL' (T.mulMap hT K Φ') _, qdist_self]

@[simp]
theorem kappaAlgebra_A (T : WeightClass.{u}) (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] :
    (kappaAlgebra T hT X).A = QMet.of (KappaSpace T X) := by rfl

/-- Package a `T`-colimit-preserving non-expansive map `A.A → B.A` as a `𝕋`-algebra
homomorphism. -/
@[expose] def mkAlgebraHomOfPreserves {T : WeightClass.{u}} {hT : T.IsSaturated}
    {A B : (T.toMonad hT).Algebra} (f : NonExpansiveMap A.A B.A)
    (hf : PreservesTColimits T f) : A ⟶ B where
  f := QMet.ofHom f
  h := by
    obtain ⟨h, hh⟩ :=
      (T.exists_algebraHom_iff_preservesTColimits hT A B (QMet.ofHom f)).mpr hf
    rw [← hh]
    exact h.h

@[simp]
theorem mkAlgebraHomOfPreserves_f {T : WeightClass.{u}} {hT : T.IsSaturated}
    {A B : (T.toMonad hT).Algebra} (f : NonExpansiveMap A.A B.A)
    (hf : PreservesTColimits T f) :
    (mkAlgebraHomOfPreserves f hf).f = QMet.ofHom f := by rfl

/-- Induced functorial action `KappaSpace T X → KappaSpace T Y` of a `T`-colimit-preserving map
`f : X → Y`. -/
noncomputable def kappaFunctorMap (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    (hf : PreservesTColimits T f) : NonExpansiveMap (KappaSpace T X) (KappaSpace T Y) :=
  kappaLift T (isTCocomplete_kappaSpace T Y) ((tMap T Y).comp f)
    (preservesTColimits_comp T hf (tMap_preservesTColimits T Y))

/-- Naturality of `tMap` with respect to `kappaFunctorMap`. -/
theorem kappaFunctorMap_comp_tMap (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    (hf : PreservesTColimits T f) :
    (kappaFunctorMap T f hf).comp (tMap T X) = (tMap T Y).comp f :=
  kappaLift_comp_tMap T (isTCocomplete_kappaSpace T Y) ((tMap T Y).comp f)
    (preservesTColimits_comp T hf (tMap_preservesTColimits T Y))

/-- `kappaFunctorMap` preserves `T`-colimits. -/
theorem kappaFunctorMap_preservesTColimits (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    (hf : PreservesTColimits T f) :
    PreservesTColimits T (kappaFunctorMap T f hf) :=
  kappaLift_preservesTColimits T (isTCocomplete_kappaSpace T Y) ((tMap T Y).comp f)
    (preservesTColimits_comp T hf (tMap_preservesTColimits T Y))

/-- Functorial identity law for `kappaFunctorMap`. -/
theorem kappaFunctorMap_id (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    kappaFunctorMap T (NonExpansiveMap.id X) (preservesTColimits_id T X) =
      NonExpansiveMap.id (KappaSpace T X) := by
  refine kappaLift_unique (kappaFunctorMap_preservesTColimits T _ _) (preservesTColimits_id T _) ?_
  rw [kappaFunctorMap_comp_tMap]
  ext1 x
  rfl

/-- Functorial composition law for `kappaFunctorMap`. -/
theorem kappaFunctorMap_comp (T : WeightClass.{u}) {X Y Z : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] [QuasiMetricSpace Z]
    {f : NonExpansiveMap X Y} {g : NonExpansiveMap Y Z}
    (hf : PreservesTColimits T f) (hg : PreservesTColimits T g) :
    kappaFunctorMap T (g.comp f) (preservesTColimits_comp T hf hg) =
      (kappaFunctorMap T g hg).comp (kappaFunctorMap T f hf) := by
  refine kappaLift_unique (kappaFunctorMap_preservesTColimits T _ _)
    (preservesTColimits_comp T (kappaFunctorMap_preservesTColimits T f hf)
      (kappaFunctorMap_preservesTColimits T g hg)) ?_
  rw [kappaFunctorMap_comp_tMap]
  ext1 x
  have h1 := congrArg (fun m ↦ m x) (kappaFunctorMap_comp_tMap T f hf)
  have h2 := congrArg (fun m ↦ m (f x)) (kappaFunctorMap_comp_tMap T g hg)
  rw [NonExpansiveMap.comp_apply, NonExpansiveMap.comp_apply] at h1 h2
  change tMap T Z (g (f x)) = kappaFunctorMap T g hg (kappaFunctorMap T f hf (tMap T X x))
  rw [h1, h2]

/-- Reflector functor `QMetT T ⥤ (T.toMonad hT).Algebra` sending each space `X` to
`KappaSpace T X` (main.tex, line 436). -/
@[expose] noncomputable def kappaReflector (T : WeightClass.{u}) (hT : T.IsSaturated) :
    QMetT T ⥤ (T.toMonad hT).Algebra where
  obj X := kappaAlgebra T hT X
  map f := mkAlgebraHomOfPreserves
    (kappaFunctorMap T (QMetT.homToMap f) (QMetT.preservesTColimits f))
    (kappaFunctorMap_preservesTColimits T (QMetT.homToMap f) (QMetT.preservesTColimits f))
  map_id X := by
    ext1
    apply QMet.hom_ext
    intro x
    change kappaFunctorMap T (QMetT.homToMap (𝟙 X)) (QMetT.preservesTColimits (𝟙 X)) x = x
    have heq : kappaFunctorMap T (QMetT.homToMap (𝟙 X)) (QMetT.preservesTColimits (𝟙 X)) =
        NonExpansiveMap.id (KappaSpace T X) := by
      refine kappaLift_unique (kappaFunctorMap_preservesTColimits T _ _)
        (preservesTColimits_id T _) ?_
      rw [kappaFunctorMap_comp_tMap, QMetT.homToMap_id]
      ext1 y
      rfl
    exact congrArg (fun m ↦ m x) heq
  map_comp f g := by
    ext1
    apply QMet.hom_ext
    intro x
    change kappaFunctorMap T (QMetT.homToMap (f ≫ g)) (QMetT.preservesTColimits (f ≫ g)) x =
      kappaFunctorMap T (QMetT.homToMap g) (QMetT.preservesTColimits g)
        (kappaFunctorMap T (QMetT.homToMap f) (QMetT.preservesTColimits f) x)
    have hcomp :
        kappaFunctorMap T (QMetT.homToMap (f ≫ g)) (QMetT.preservesTColimits (f ≫ g)) =
        (kappaFunctorMap T (QMetT.homToMap g) (QMetT.preservesTColimits g)).comp
          (kappaFunctorMap T (QMetT.homToMap f) (QMetT.preservesTColimits f)) := by
      refine kappaLift_unique (kappaFunctorMap_preservesTColimits T _ _)
        (preservesTColimits_comp T (kappaFunctorMap_preservesTColimits T _ _)
          (kappaFunctorMap_preservesTColimits T _ _)) ?_
      rw [kappaFunctorMap_comp_tMap, QMetT.homToMap_comp]
      ext1 y
      have h1 := congrArg (fun m ↦ m y)
        (kappaFunctorMap_comp_tMap T (QMetT.homToMap f) (QMetT.preservesTColimits f))
      have h2 := congrArg (fun m ↦ m (QMetT.homToMap f y))
        (kappaFunctorMap_comp_tMap T (QMetT.homToMap g) (QMetT.preservesTColimits g))
      rw [NonExpansiveMap.comp_apply, NonExpansiveMap.comp_apply] at h1 h2
      change _ = kappaFunctorMap T (QMetT.homToMap g) (QMetT.preservesTColimits g)
        (kappaFunctorMap T (QMetT.homToMap f) (QMetT.preservesTColimits f) (tMap T _ y))
      rw [h1, h2]
      rfl
    exact congrArg (fun m ↦ m x) hcomp

@[simp]
theorem kappaReflector_obj_A (T : WeightClass.{u}) (hT : T.IsSaturated) (X : QMetT T) :
    ((kappaReflector T hT).obj X).A = QMet.of (KappaSpace T X) := by rfl

@[simp]
theorem kappaReflector_map_f (T : WeightClass.{u}) (hT : T.IsSaturated) {X Y : QMetT T}
    (f : X ⟶ Y) :
    ((kappaReflector T hT).map f).f =
      QMet.ofHom (kappaFunctorMap T (QMetT.homToMap f) (QMetT.preservesTColimits f)) := by rfl

/-- Adjunction `kappaReflector T hT ⊣ tAlgebraToQMetT T hT` witnessing that `𝕋`-algebras form a
reflective full subcategory of `QMetT T` (`\label{idempotent completion}`, main.tex
lines 436–443). -/
@[expose] noncomputable def kappaAdjunction (T : WeightClass.{u}) (hT : T.IsSaturated) :
    kappaReflector T hT ⊣ tAlgebraToQMetT T hT :=
  Adjunction.mkOfHomEquiv
    { homEquiv X B :=
        { toFun g := QMetT.ofHom ((QMet.homToMap g.f).comp (tMap T X))
            (preservesTColimits_comp T (tMap_preservesTColimits T X)
              ((T.exists_algebraHom_iff_preservesTColimits hT _ B g.f).mp ⟨g, rfl⟩))
          invFun f := mkAlgebraHomOfPreserves
            (kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap f)
              (QMetT.preservesTColimits f))
            (kappaLift_preservesTColimits T (T.algebra_isTCocomplete hT B)
              (QMetT.homToMap f) (QMetT.preservesTColimits f))
          left_inv g := by
            ext1
            apply QMet.hom_ext
            intro x
            let toG := QMetT.ofHom (X := X) (Y := (tAlgebraToQMetT T hT).obj B)
              ((QMet.homToMap g.f).comp (tMap T X))
              (preservesTColimits_comp T (tMap_preservesTColimits T X)
                ((T.exists_algebraHom_iff_preservesTColimits hT _ B g.f).mp ⟨g, rfl⟩))
            change kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap toG)
              (QMetT.preservesTColimits toG) x = QMet.homToMap g.f x
            have heq : kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap toG)
                  (QMetT.preservesTColimits toG) = QMet.homToMap g.f := by
              refine kappaLift_unique (kappaLift_preservesTColimits T _ _ _)
                ((T.exists_algebraHom_iff_preservesTColimits hT _ B g.f).mp ⟨g, rfl⟩) ?_
              ext1 y
              change kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap toG)
                (QMetT.preservesTColimits toG) (tMap T X y) = QMet.homToMap g.f (tMap T X y)
              exact kappaLift_tMap T (T.algebra_isTCocomplete hT B) (QMetT.homToMap toG)
                (QMetT.preservesTColimits toG) y
            exact congrArg (fun m ↦ m x) heq
          right_inv f := by
            apply QMetT.hom_ext
            intro x
            change kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap f)
              (QMetT.preservesTColimits f) (tMap T X x) = QMetT.homToMap f x
            exact kappaLift_tMap T (T.algebra_isTCocomplete hT B) (QMetT.homToMap f)
              (QMetT.preservesTColimits f) x }
      homEquiv_naturality_left_symm {X' X B} f g := by
        ext1
        apply QMet.hom_ext
        intro x
        change kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap (f ≫ g))
              (QMetT.preservesTColimits (f ≫ g)) x =
          kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap g)
            (QMetT.preservesTColimits g)
            (kappaFunctorMap T (QMetT.homToMap f) (QMetT.preservesTColimits f) x)
        have heq : kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap (f ≫ g))
              (QMetT.preservesTColimits (f ≫ g)) =
            (kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap g)
              (QMetT.preservesTColimits g)).comp
              (kappaFunctorMap T (QMetT.homToMap f) (QMetT.preservesTColimits f)) := by
          refine kappaLift_unique (kappaLift_preservesTColimits T _ _ _)
            (preservesTColimits_comp T (kappaFunctorMap_preservesTColimits T _ _)
              (kappaLift_preservesTColimits T _ _ _)) ?_
          ext1 y
          have h0 := kappaLift_tMap T (T.algebra_isTCocomplete hT B) (QMetT.homToMap (f ≫ g))
            (QMetT.preservesTColimits (f ≫ g)) y
          have h1 := congrArg (fun m ↦ m y)
            (kappaFunctorMap_comp_tMap T (QMetT.homToMap f) (QMetT.preservesTColimits f))
          have h2 := congrArg (fun m ↦ m (QMetT.homToMap f y))
            (kappaLift_comp_tMap T (T.algebra_isTCocomplete hT B) (QMetT.homToMap g)
              (QMetT.preservesTColimits g))
          rw [NonExpansiveMap.comp_apply, NonExpansiveMap.comp_apply] at h1
          rw [NonExpansiveMap.comp_apply] at h2
          change kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap (f ≫ g))
                (QMetT.preservesTColimits (f ≫ g)) (tMap T X' y) =
            kappaLift T (T.algebra_isTCocomplete hT B) (QMetT.homToMap g)
              (QMetT.preservesTColimits g)
              (kappaFunctorMap T (QMetT.homToMap f) (QMetT.preservesTColimits f) (tMap T X' y))
          rw [h0, QMetT.homToMap_comp, h1, h2]
          rfl
        exact congrArg (fun m ↦ m x) heq
      homEquiv_naturality_right {_ _ _} _ _ := QMetT.hom_ext fun _ ↦ rfl }

@[simp]
theorem kappaAdjunction_unit_app (T : WeightClass.{u}) (hT : T.IsSaturated) (X : QMetT T) :
    (kappaAdjunction T hT).unit.app X =
      QMetT.ofHom (tMap T X) (tMap_preservesTColimits T X) :=
  QMetT.hom_ext fun _ ↦ rfl

/-- **Idempotent completion theorem** (`\label{idempotent completion}`, main.tex lines 436–443):
for every saturated weight class `T`, the category `(T.toMonad hT).Algebra` of `𝕋`-algebras is a
reflective full subcategory of `QMetT T`. -/
noncomputable instance instReflectiveTAlgebraToQMetT (T : WeightClass.{u})
    (hT : T.IsSaturated) : CategoryTheory.Reflective (tAlgebraToQMetT T hT) where
  L := kappaReflector T hT
  adj := kappaAdjunction T hT

/-- The reflector of `tAlgebraToQMetT T hT` equals `kappaReflector T hT`. -/
theorem reflector_eq_kappaReflector (T : WeightClass.{u}) (hT : T.IsSaturated) :
    reflector (tAlgebraToQMetT T hT) = kappaReflector T hT := by rfl

/-- Explicit isomorphism `A ≅ (reflector (tAlgebraToQMetT T hT)).obj ((tAlgebraToQMetT T hT).obj A)`
for every `𝕋`-algebra `A` (main.tex, line 448). -/
noncomputable def reflectorObjAlgebraIso (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) :
    A ≅ (reflector (tAlgebraToQMetT T hT)).obj ((tAlgebraToQMetT T hT).obj A) where
  hom := mkAlgebraHomOfPreserves (tMap T A.A) (tMap_preservesTColimits T A.A)
  inv := mkAlgebraHomOfPreserves
    (kappaEquivOfIsTCocomplete (T.algebra_isTCocomplete hT A)).symm.toNonExpansiveMap
    ((kappaEquivOfIsTCocomplete (T.algebra_isTCocomplete hT A)).symm.preservesTColimits T)
  hom_inv_id := by
    ext1
    apply QMet.hom_ext
    intro y
    exact kappaEquivOfIsTCocomplete_symm_tMap (T.algebra_isTCocomplete hT A) y
  inv_hom_id := by
    ext1
    apply QMet.hom_ext
    intro φ
    exact tMap_kappaEquivOfIsTCocomplete_symm (T.algebra_isTCocomplete hT A) φ

@[simp]
theorem reflectorObjAlgebraIso_hom_f (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) :
    (reflectorObjAlgebraIso T hT A).hom.f = QMet.ofHom (tMap T A.A) := by rfl

/-- **Idempotency on `𝕋`-algebras** (main.tex, line 448): the reflection unit at a `𝕋`-algebra
`A` is the `QMetT T`-image of the algebra isomorphism `reflectorObjAlgebraIso T hT A`. -/
theorem reflector_obj_tAlgebra (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) :
    (tAlgebraToQMetT T hT).map (reflectorObjAlgebraIso T hT A).hom =
      (reflectorAdjunction (tAlgebraToQMetT T hT)).unit.app ((tAlgebraToQMetT T hT).obj A) :=
  QMetT.hom_ext fun _ ↦ rfl

/-- **Idempotency of the reflector** (main.tex, line 448): reflecting `KappaSpace T X` again
produces an algebra isomorphic to `(reflector (tAlgebraToQMetT T hT)).obj X`. -/
noncomputable def reflectorIdemIso (T : WeightClass.{u}) (hT : T.IsSaturated) (X : QMetT T) :
    (reflector (tAlgebraToQMetT T hT)).obj X ≅
      (reflector (tAlgebraToQMetT T hT)).obj
        ((tAlgebraToQMetT T hT).obj ((reflector (tAlgebraToQMetT T hT)).obj X)) :=
  reflectorObjAlgebraIso T hT ((reflector (tAlgebraToQMetT T hT)).obj X)

/-! ### Isometry Between `SigmaSpace T X` and `SigmaSpace T (KappaSpace T X)` -/

/-- Right inverse identity `t⁻¹ (t̂ φ) = φ` for the induced adjunction `t̂ ⊣ t⁻¹` along
`tMap T X` (main.tex, lines 454–455). -/
theorem tPullback_tPushforward_tMap (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (φ : SigmaSpace T X) :
    tPullback T (tMap T X) (tMap_preservesTColimits T X) (tPushforward T (tMap T X) φ) = φ := by
  let tHat := tPushforward T (tMap T X)
  let tInv := tPullback T (tMap T X) (tMap_preservesTColimits T X)
  have hle_right : ∀ x : X, tInv (tHat φ) x ≤ φ x := by
    have hzero : qdist φ (tInv (tHat φ)) = 0 := by
      rw [← isLeftAdjointMap_iff.mp
        (tPushforward_isLeftAdjoint T (tMap T X) (tMap_preservesTColimits T X)) φ (tHat φ),
        qdist_self]
    rw [qdist_sigmaSpace, qdist_weight, ← nonpos_iff_eq_zero, iSup_le_iff] at hzero
    intro x
    exact tsub_eq_zero_iff_le.mp (nonpos_iff_eq_zero.mp (hzero x))
  let ψ : SigmaSpace T (KappaSpace T X) :=
    ⟨Weight.pullback (kappaIncl T X) (Weight.rep φ),
      isTClosedWeight_pullback (kappaIncl_preservesTColimits T X) (isTClosedWeight_rep T φ)⟩
  have hψ_le : ∀ χ : KappaSpace T X,
      ψ χ ≤ Weight.pushforward (tMap T X) φ.toWeight χ := by
    intro χ
    rw [Weight.pushforward_apply]
    have hψ_eval : ψ χ = qdist χ.toSigma φ := by
      change Weight.pullback (kappaIncl T X) (Weight.rep φ) χ = qdist χ.toSigma φ
      rw [Weight.pullback_apply, Weight.rep_apply, kappaIncl_apply]
    rw [hψ_eval]
    refine le_iInf fun x ↦ ?_
    have hyon : φ.toWeight x = qdist (sMap T X x) φ := by
      rw [← yonedaLemma x φ.toWeight, qdist_sigmaSpace, sMap_apply]
    rw [hyon, qdist_kappaSpace, tMap_apply]
    exact qdist_triangle χ.toSigma (sMap T X x) φ
  have hle_left : ∀ x : X, φ x ≤ tInv (tHat φ) x := by
    intro x
    have h1 : ψ (tMap T X x) ≤ tHat φ (tMap T X x) := by
      dsimp only [tHat]
      rw [tPushforward_apply]
      exact le_tClosure hψ_le (tMap T X x)
    have h2 : ψ (tMap T X x) = φ x := by
      change Weight.pullback (kappaIncl T X) (Weight.rep φ) (tMap T X x) = φ x
      rw [Weight.pullback_apply, Weight.rep_apply, kappaIncl_apply, tMap_apply,
        qdist_sigmaSpace, sMap_apply, yonedaLemma]
      rfl
    rw [h2] at h1
    dsimp only [tInv]
    rw [tPullback_apply]
    exact h1
  exact SigmaSpace.ext_apply fun x ↦ le_antisymm (hle_right x) (hle_left x)

/-- Left inverse identity `t̂ (t⁻¹ ψ) = ψ` for the induced adjunction `t̂ ⊣ t⁻¹` along
`tMap T X` (main.tex, lines 454–455). -/
theorem tPushforward_tPullback_tMap (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (ψ : SigmaSpace T (KappaSpace T X)) :
    tPushforward T (tMap T X) (tPullback T (tMap T X) (tMap_preservesTColimits T X) ψ) = ψ := by
  let tHat := tPushforward T (tMap T X)
  let tInv := tPullback T (tMap T X) (tMap_preservesTColimits T X)
  have hle_left : ∀ χ : KappaSpace T X, ψ χ ≤ tHat (tInv ψ) χ := by
    have hzero : qdist (tHat (tInv ψ)) ψ = 0 := by
      rw [isLeftAdjointMap_iff.mp
        (tPushforward_isLeftAdjoint T (tMap T X) (tMap_preservesTColimits T X)) (tInv ψ) ψ,
        qdist_self]
    rw [qdist_sigmaSpace, qdist_weight, ← nonpos_iff_eq_zero, iSup_le_iff] at hzero
    intro χ
    exact tsub_eq_zero_iff_le.mp (nonpos_iff_eq_zero.mp (hzero χ))
  let S : Set (SigmaSpace T X) :=
    { φ : SigmaSpace T X | ∃ hφ : φ ∈ KappaSet T X, tHat (tInv ψ) ⟨φ, hφ⟩ ≤ ψ ⟨φ, hφ⟩ }
  have hrep : ∀ x : X, sMap T X x ∈ S := by
    intro x
    refine ⟨sMap_mem_kappaSet T X x, ?_⟩
    have hpt : tHat (tInv ψ) (tMap T X x) ≤ ψ (tMap T X x) := by
      dsimp only [tHat]
      rw [tPushforward_apply]
      refine (tClosure_le_self T _ (tMap T X x)).trans ?_
      rw [Weight.pushforward_apply]
      refine (iInf_le _ x).trans_eq ?_
      rw [qdist_self, zero_add]
      exact tPullback_apply T (tMap T X) (tMap_preservesTColimits T X) ψ x
    exact hpt
  have hclosed : IsClosedUnderTColimits T S := by
    intro Φ b hb
    let incl : NonExpansiveMap S (KappaSpace T X) :=
      { toFun := fun φ ↦ ⟨φ.1, φ.2.1⟩
        nonExpansive' := fun _ _ ↦ le_rfl }
    have hcomp : (kappaIncl T X).comp incl = sigmaSubIncl S := by ext1 φ; rfl
    obtain ⟨bK, hbeq, hbK⟩ := exists_colimit_of_subset_kappaSet incl hcomp Φ hb
    have hb_mem : b ∈ KappaSet T X := hbeq ▸ bK.mem
    have hbK_eq : bK = ⟨b, hb_mem⟩ := KappaSpace.ext hbeq.symm
    let ΦK : T.Space (KappaSpace T X) :=
      ⟨Weight.pushforward incl Φ.toWeight, T.pushforward_mem incl Φ.mem⟩
    refine ⟨hb_mem, ?_⟩
    rw [← hbK_eq]
    have h1 : tHat (tInv ψ) bK ≤ qdist ΦK.toWeight (tHat (tInv ψ)).toWeight :=
      (isTClosedWeight_iff T).mp (tHat (tInv ψ)).closed ΦK bK hbK
    have h2 : qdist ΦK.toWeight (tHat (tInv ψ)).toWeight =
        qdist Φ.toWeight (Weight.pullback incl (tHat (tInv ψ)).toWeight) :=
      isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint incl) Φ.toWeight
        (tHat (tInv ψ)).toWeight
    have h3 : qdist Φ.toWeight (Weight.pullback incl (tHat (tInv ψ)).toWeight) ≤
        qdist Φ.toWeight (Weight.pullback incl ψ.toWeight) := by
      rw [qdist_weight, qdist_weight]
      refine iSup_mono fun φ ↦ tsub_le_tsub ?_ le_rfl
      rw [Weight.pullback_apply, Weight.pullback_apply]
      exact φ.2.2
    have h4 : qdist Φ.toWeight (Weight.pullback incl ψ.toWeight) =
        qdist ΦK.toWeight ψ.toWeight :=
      (isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint incl) Φ.toWeight ψ.toWeight).symm
    have h5 : qdist ΦK.toWeight ψ.toWeight ≤ ψ bK :=
      qdist_le_of_isWeightColimit hbK
    exact h1.trans ((h2.trans_le h3).trans_eq h4 |>.trans h5)
  exact SigmaSpace.ext_apply fun χ ↦
    le_antisymm (kappaSet_subset_of_closed hrep hclosed χ.mem).2 (hle_left χ)

/-- **Isometry of `T`-closed weight spaces** (main.tex, lines 452–455): for every weight class
`T` and quasi-metric space `X`, `SigmaSpace T X` is isometric to `SigmaSpace T (KappaSpace T X)`
via `tPushforward T (tMap T X)` and `tPullback T (tMap T X) (tMap_preservesTColimits T X)`. -/
noncomputable def kappaSigmaIso (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    QuasiMetricIso (SigmaSpace T X) (SigmaSpace T (KappaSpace T X)) where
  toFun := tPushforward T (tMap T X)
  invFun := tPullback T (tMap T X) (tMap_preservesTColimits T X)
  left_inv := tPullback_tPushforward_tMap T X
  right_inv := tPushforward_tPullback_tMap T X
  map_qdist' φ₁ φ₂ := by
    rw [isLeftAdjointMap_iff.mp
      (tPushforward_isLeftAdjoint T (tMap T X) (tMap_preservesTColimits T X))
      φ₁ (tPushforward T (tMap T X) φ₂), tPullback_tPushforward_tMap T X]

@[simp]
theorem kappaSigmaIso_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (φ : SigmaSpace T X) :
    kappaSigmaIso T X φ = tPushforward T (tMap T X) φ := by rfl

@[simp]
theorem kappaSigmaIso_symm_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (ψ : SigmaSpace T (KappaSpace T X)) :
    (kappaSigmaIso T X).symm ψ =
      tPullback T (tMap T X) (tMap_preservesTColimits T X) ψ := by rfl

/-- Remark 4.12(iii) (`main.tex`, line 448): whereas `KappaSpace T` is idempotent on `T`-cocomplete
spaces (`kappaEquivOfIsTCocomplete`), the free `T`-cocompletion `T.Space` is not idempotent in
general: `PUnit.{1}` is already `presheafWeightClass`-cocomplete, yet
`presheafWeightClass.Space PUnit.{1}` is not isometric (or even bijective) to `PUnit.{1}`. -/
theorem freeCocompletion_not_idempotent_punit :
    IsTCocomplete presheafWeightClass.{0} PUnit.{1} ∧
      Nonempty (QuasiMetricIso PUnit.{1} (KappaSpace presheafWeightClass.{0} PUnit.{1})) ∧
      ¬ Nonempty (QuasiMetricIso PUnit.{1} (presheafWeightClass.{0}.Space PUnit.{1})) := by
  have hpunit_cc : IsTCocomplete presheafWeightClass.{0} PUnit.{1} := by
    rw [isTCocomplete_iff_forall_weight]
    intro φ
    refine ⟨(), (isWeightColimit_iff).mpr fun x ↦ ?_⟩
    rw [qdist_punit, qdist_weight]
    symm
    rw [← nonpos_iff_eq_zero]
    refine iSup_le fun y ↦ ?_
    rw [Weight.rep_apply, qdist_punit, zero_tsub]
  refine ⟨hpunit_cc, ⟨kappaEquivOfIsTCocomplete hpunit_cc⟩, ?_⟩
  rintro ⟨e⟩
  let isoP := weightEquivPresheafSpace PUnit.{1}
  let w0 : presheafWeightClass.{0}.Space PUnit.{1} := isoP (Weight.const 0)
  let w1 : presheafWeightClass.{0}.Space PUnit.{1} := isoP (Weight.const 1)
  have heq_unit : e.symm w0 = e.symm w1 := Subsingleton.elim _ _
  have hw_eq : w0 = w1 := e.symm.isIsometric.injective heq_unit
  have hc_eq : Weight.const (X := PUnit.{1}) 0 = Weight.const 1 :=
    isoP.isIsometric.injective hw_eq
  have hval := congrArg (fun w : Weight PUnit.{1} ↦ w ()) hc_eq
  simp only [Weight.const_apply] at hval
  exact zero_ne_one hval

end Papers.arxiv_2410_04674
