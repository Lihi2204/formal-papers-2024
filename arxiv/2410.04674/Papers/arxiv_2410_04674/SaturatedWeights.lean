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

public import Mathlib.CategoryTheory.Monad.Algebra
public import Papers.arxiv_2410_04674.PresheafMonad

/-!
# Saturated Classes of Weights and Kock–Zöberlein Submonads

This module formalizes the general theory of saturated classes of weights in Section 3 of
Kai Wang and Dexue Zhang, *"The bounded ideal monad on the category of quasi-metric spaces and
its algebras"* (`arXiv:2410.04674`):

- **Definition 3.3**: Classes of weights (`WeightClass`) as subfunctors of `presheafFunctor`
  containing all representable weights, and saturated classes of weights (`WeightClass.IsSaturated`)
  via closure under `T`-weighted colimits of the inclusion `T X → 𝒫 X`.
- `T`-cocompleteness (`IsTCocomplete`) and preservation of `T`-colimits (`PreservesTColimits`), with
  their identity-weight characterizations.
- Factorization of `presheafMul ∘ (𝔦 ◫ 𝔦)` through `𝔦` and construction of the submonad
  `WeightClass.toMonad` (`𝕋 = (𝒯, m, y)`), plus closure of saturation under intersection
  (`WeightClass.IsSaturated.inter`).
- Kock–Zöberlein properties (i)–(iii) (`main.tex`, lines 291–292): characterization of `𝕋`-algebras
  via `T`-cocompleteness and left adjoints to `y_X`, characterization of `𝕋`-homomorphisms via
  `PreservesTColimits`, and the adjunction string `𝒯 y_X ⊣ m_X ⊣ y_{𝒯 X}`.
- Instantiation to the full presheaf class (`presheafWeightClass`), showing `ℙ`-algebras are
  precisely cocomplete quasi-metric spaces (`main.tex`, line 270).

## Main declarations

* `Papers.arxiv_2410_04674.WeightClass`, `Papers.arxiv_2410_04674.WeightClass.Space`,
  `Papers.arxiv_2410_04674.WeightClass.IsSaturated`
* `Papers.arxiv_2410_04674.IsTCocomplete`, `Papers.arxiv_2410_04674.PreservesTColimits`
* `Papers.arxiv_2410_04674.WeightClass.toMonad`
* `Papers.arxiv_2410_04674.presheafWeightClass`

## Source correspondence

* `main.tex`, Section 3 (lines 270–293):
  - `ℙ`-algebras as cocomplete spaces (line 270)
  - Subfunctors of `𝒫` and Definition 3.3 (lines 273–279)
  - `T`-cocompleteness and preservation of `T`-colimits (lines 281–283)
  - Submonads via `m ∘ (𝔦 * 𝔦)` and diagram (lines 286–290)
  - Kock–Zöberlein properties (i)–(iii) (lines 291–292)

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory Set

namespace Papers.arxiv_2410_04674

universe u v w

private lemma isWeightedColimit_iff_isWeightColimit_pushforward {K : Type u} {X : Type v}
    [QuasiMetricSpace K] [QuasiMetricSpace X] (f : NonExpansiveMap K X) (φ : Weight K) (b : X) :
    IsWeightedColimit f φ b ↔ IsWeightColimit (Weight.pushforward f φ) b := by
  rw [isWeightedColimit_iff_pullback, isWeightColimit_iff]
  constructor
  · intro h x
    rw [isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint f) φ (Weight.rep x)]
    exact h x
  · intro h x
    rw [← isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint f) φ (Weight.rep x)]
    exact h x

/-! ### Definition 3.3: Classes of Weights and Subfunctors of `𝒫` -/

/-- **Definition 3.3(i)**: A *class of weights* on `QMet` is a subfunctor of `presheafFunctor`
containing all representable weights `Weight.rep x` (main.tex, lines 273–276). -/
structure WeightClass : Type (u + 1) where
  /-- Subset `𝒯 X ⊆ Weight X` of weights selected at each quasi-metric space `X`. -/
  mem : ∀ (X : Type u) [QuasiMetricSpace X], Set (Weight X)
  /-- Every representable weight belongs to `𝒯 X`. -/
  rep_mem : ∀ (X : Type u) [QuasiMetricSpace X] (x : X), Weight.rep x ∈ mem X
  /-- Pushforward along any non-expansive map preserves membership in `𝒯`. -/
  pushforward_mem : ∀ {X Y : Type u} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) {φ : Weight X}, φ ∈ mem X → Weight.pushforward f φ ∈ mem Y

namespace WeightClass

/-- The subspace `(𝒯 X, ρ_X)` of `(Weight X, ρ_X)` consisting of weights in `T.mem X`. -/
@[ext]
structure Space (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] : Type u where
  /-- Underlying weight in `Weight X`. -/
  toWeight : Weight X
  /-- Membership proof `toWeight ∈ T.mem X`. -/
  mem' : toWeight ∈ T.mem X

instance instFunLikeSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    FunLike (T.Space X) X ℝ≥0∞ where
  coe φ := φ.toWeight
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

theorem Space.ext_apply {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    {φ ψ : T.Space X} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  Space.ext (Weight.ext' h)

theorem Space.mem {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X] (φ : T.Space X) :
    φ.toWeight ∈ T.mem X :=
  φ.mem'

theorem Space.toWeight_injective {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X] :
    Function.Injective (Space.toWeight : T.Space X → Weight X) :=
  fun _ _ h ↦ Space.ext h

/-- Inherited quasi-metric space structure on `(𝒯 X, ρ_X)` (main.tex, line 273). -/
noncomputable instance instQuasiMetricSpaceSpace (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] : QuasiMetricSpace (T.Space X) where
  qdist φ ψ := qdist φ.toWeight ψ.toWeight
  qdist_self φ := qdist_self φ.toWeight
  qdist_triangle φ ψ χ := qdist_triangle φ.toWeight ψ.toWeight χ.toWeight
  eq_of_qdist_eq_zero h₁ h₂ := Space.ext (eq_of_qdist_eq_zero h₁ h₂)

@[simp, grind =]
theorem qdist_space {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (φ ψ : T.Space X) : qdist φ ψ = qdist φ.toWeight ψ.toWeight := by rfl

/-- Inclusion map `𝔦_X : 𝒯 X → 𝒫 X` (main.tex, line 276). -/
def inclMap (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap (T.Space X) (Weight X) where
  toFun := Space.toWeight
  nonExpansive' _ _ := le_rfl

@[simp]
theorem inclMap_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (φ : T.Space X) : T.inclMap X φ = φ.toWeight := by rfl

theorem inclMap_isIsometric (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsIsometric (T.inclMap X) :=
  isIsometric_iff.mpr fun _ _ ↦ rfl

/-- Restricted Yoneda embedding `y_X : X → 𝒯 X` sending `x ↦ d(-, x)` (main.tex, line 276). -/
noncomputable def yonedaEmb (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap X (T.Space X) where
  toFun x := ⟨Weight.rep x, T.rep_mem X x⟩
  nonExpansive' x₁ x₂ := by
    rw [qdist_space]
    have hiso := isIsometric_iff.mp (Papers.arxiv_2410_04674.yonedaEmb_isIsometric X) x₁ x₂
    rw [yonedaEmb_apply, yonedaEmb_apply] at hiso
    exact hiso.le

@[simp]
theorem yonedaEmb_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] (x : X) :
    (T.yonedaEmb X x).toWeight = Weight.rep x := by rfl

theorem yonedaEmb_isIsometric (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsIsometric (T.yonedaEmb X) := by
  rw [isIsometric_iff]
  intro x₁ x₂
  rw [qdist_space, yonedaEmb_apply, yonedaEmb_apply]
  have hiso := isIsometric_iff.mp (Papers.arxiv_2410_04674.yonedaEmb_isIsometric X) x₁ x₂
  rw [Papers.arxiv_2410_04674.yonedaEmb_apply,
    Papers.arxiv_2410_04674.yonedaEmb_apply] at hiso
  exact hiso

/-- Action of `𝒯` on non-expansive maps `f : X → Y`, restricting `f^→` (main.tex, line 273). -/
noncomputable def map (T : WeightClass.{u}) {X Y : Type u} [QuasiMetricSpace X]
    [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) :
    NonExpansiveMap (T.Space X) (T.Space Y) where
  toFun φ := ⟨Weight.pushforward f φ.toWeight, T.pushforward_mem f φ.mem⟩
  nonExpansive' φ ψ := (Weight.pushforward f).qdist_le φ.toWeight ψ.toWeight

@[simp]
theorem map_apply (T : WeightClass.{u}) {X Y : Type u} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : NonExpansiveMap X Y) (φ : T.Space X) :
    (T.map f φ).toWeight = Weight.pushforward f φ.toWeight := by rfl

@[simp]
theorem map_id (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    T.map (NonExpansiveMap.id X) = NonExpansiveMap.id (T.Space X) := by
  ext1 φ
  apply Space.ext
  rw [map_apply, Weight.pushforward_id, NonExpansiveMap.id_apply, NonExpansiveMap.id_apply]

theorem map_comp (T : WeightClass.{u}) {X Y Z : Type u} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    [QuasiMetricSpace Z] (g : NonExpansiveMap Y Z) (f : NonExpansiveMap X Y) :
    T.map (g.comp f) = (T.map g).comp (T.map f) := by
  ext1 φ
  apply Space.ext
  rw [map_apply, Weight.pushforward_comp, NonExpansiveMap.comp_apply, NonExpansiveMap.comp_apply,
    map_apply, map_apply]

/-- Functor `𝒯 : QMet ⥤ QMet` associated to a weight class `T` (main.tex, line 273). -/
@[expose] noncomputable def functor (T : WeightClass.{u}) : QMet.{u} ⥤ QMet.{u} where
  obj X := QMet.of (T.Space X)
  map f := QMet.ofHom (T.map (QMet.homToMap f))
  map_id X := QMet.hom_ext fun φ ↦
    congrArg (fun m ↦ m φ) (T.map_id X.carrier)
  map_comp f g := QMet.hom_ext fun φ ↦
    congrArg (fun m ↦ m φ) (T.map_comp (QMet.homToMap g) (QMet.homToMap f))

@[simp]
theorem functor_obj_coe (T : WeightClass.{u}) (X : QMet.{u}) :
    (T.functor.obj X : Type u) = T.Space X := by rfl

@[simp]
theorem functor_map_apply (T : WeightClass.{u}) {X Y : QMet.{u}} (f : X ⟶ Y) (φ : T.Space X) :
    QMet.homToMap (T.functor.map f) φ = T.map (QMet.homToMap f) φ := by rfl

/-- Inclusion natural transformation `𝔦 : 𝒯 ⟶ 𝒫` (main.tex, line 276). -/
noncomputable def inclNatTrans (T : WeightClass.{u}) :
    T.functor ⟶ presheafFunctor.{u} where
  app X := QMet.ofHom (T.inclMap X)
  naturality {_ _} _ := QMet.hom_ext fun _ ↦ rfl

theorem inclNatTrans_app_apply (T : WeightClass.{u}) (X : QMet.{u}) (φ : T.Space X) :
    QMet.homToMap (T.inclNatTrans.app X) φ = φ.toWeight := by rfl

/-- Unit natural transformation `y : Id ⟶ 𝒯` factoring `yonedaNatTrans` through `inclNatTrans`
(main.tex, line 276). -/
@[expose] noncomputable def yonedaNatTrans (T : WeightClass.{u}) : 𝟭 QMet.{u} ⟶ T.functor where
  app X := QMet.ofHom (T.yonedaEmb X)
  naturality {_ _} f := QMet.hom_ext fun x ↦ Space.ext <| by
    change (T.yonedaEmb _ (QMet.homToMap f x)).toWeight =
      (T.map (QMet.homToMap f) (T.yonedaEmb _ x)).toWeight
    rw [yonedaEmb_apply, map_apply, yonedaEmb_apply, Weight.pushforward_rep]

theorem yonedaNatTrans_app_apply (T : WeightClass.{u}) (X : QMet.{u}) (x : X) :
    QMet.homToMap (T.yonedaNatTrans.app X) x = T.yonedaEmb X x := by
  change T.yonedaEmb X x = T.yonedaEmb X x
  rfl

theorem yonedaNatTrans_comp_inclNatTrans (T : WeightClass.{u}) :
    T.yonedaNatTrans ≫ T.inclNatTrans = Papers.arxiv_2410_04674.yonedaNatTrans.{u} := by
  ext X
  refine QMet.hom_ext fun x ↦ ?_
  change T.inclMap X (T.yonedaEmb X x) =
    QMet.homToMap (Papers.arxiv_2410_04674.yonedaNatTrans.app X) x
  rw [inclMap_apply, yonedaEmb_apply, Papers.arxiv_2410_04674.yonedaNatTrans_app_apply]

/-- Explicit pointwise formula for `colim_Φ 𝔦_X = ⨅ φ : T.Space X, (Φ φ + φ x)`
(main.tex, lines 278 and 287). -/
theorem colimWeight_pushforward_incl_apply (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] (Φ : Weight (T.Space X)) (x : X) :
    Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ) x =
      ⨅ φ : T.Space X, (Φ φ + φ x) := by
  rw [Weight.colimWeight_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun φ ↦ ?_
    refine (iInf_le (fun ψ : Weight X ↦ Weight.pushforward (T.inclMap X) Φ ψ + ψ x)
      φ.toWeight).trans ?_
    have hle : Weight.pushforward (T.inclMap X) Φ φ.toWeight ≤ Φ φ := by
      rw [Weight.pushforward_apply]
      refine (iInf_le (fun ψ : T.Space X ↦
        qdist φ.toWeight (T.inclMap X ψ) + Φ ψ) φ).trans_eq ?_
      simp
    exact add_le_add hle le_rfl
  · refine le_iInf fun ψ ↦ ?_
    rw [Weight.pushforward_apply, ENNReal.iInf_add]
    refine le_iInf fun φ ↦ ?_
    have hψ : φ x ≤ qdist ψ φ.toWeight + ψ x := by
      rw [qdist_weight]
      exact le_tsub_add.trans (add_le_add (le_iSup (fun y ↦ φ.toWeight y - ψ y) x) le_rfl)
    calc
      ⨅ φ' : T.Space X, (Φ φ' + φ' x) ≤ Φ φ + φ x := iInf_le _ φ
      _ ≤ Φ φ + (qdist ψ φ.toWeight + ψ x) := add_le_add le_rfl hψ
      _ = (qdist ψ (T.inclMap X φ) + Φ φ) + ψ x := by
        simp only [inclMap_apply]
        ac_rfl

/-- **Definition 3.3(ii)**: A class of weights `T` is *saturated* if for every `(X, d)` and
every `Φ ∈ 𝒯 (𝒯 X)`, the colimit `colim_Φ 𝔦_X` belongs to `𝒯 X` (main.tex, lines 278–279). -/
def IsSaturated (T : WeightClass.{u}) : Prop :=
  ∀ (X : Type u) [QuasiMetricSpace X] (Φ : T.Space (T.Space X)),
    Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight) ∈ T.mem X

@[simp, grind =]
theorem isSaturated_iff (T : WeightClass.{u}) :
    T.IsSaturated ↔
      ∀ (X : Type u) [QuasiMetricSpace X] (Φ : T.Space (T.Space X)),
        Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight) ∈ T.mem X :=
  Iff.rfl

theorem IsSaturated.colim_mem {T : WeightClass.{u}} (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] (Φ : T.Space (T.Space X)) :
    Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight) ∈ T.mem X :=
  (isSaturated_iff T).mp hT X Φ

/-- `Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight)` is the weighted colimit of
`T.inclMap X` weighted by `Φ` in `Weight X`. -/
theorem isWeightedColimit_colimWeight_inclMap (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] (Φ : Weight (T.Space X)) :
    IsWeightedColimit (T.inclMap X) Φ
      (Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ)) := by
  rw [isWeightedColimit_iff_isWeightColimit_pushforward]
  exact Weight.isWeightColimit_colimWeight (Weight.pushforward (T.inclMap X) Φ)

/-- When `T` is saturated, `colim_Φ 𝔦_X` is a colimit of `Φ` in `(𝒯 X, ρ_X)` (main.tex,
line 278). -/
theorem isWeightColimit_space_of_isSaturated {T : WeightClass.{u}} (hT : T.IsSaturated)
    (X : Type u) [QuasiMetricSpace X] (Φ : T.Space (T.Space X)) :
    IsWeightColimit Φ.toWeight
      (⟨Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight), hT.colim_mem X Φ⟩ :
        T.Space X) := by
  rw [isWeightColimit_iff]
  intro ψ
  rw [qdist_space]
  have hcol := (isWeightedColimit_colimWeight_inclMap T X Φ.toWeight).qdist_eq ψ.toWeight
  rw [hcol, isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint (T.inclMap X))
    Φ.toWeight (Weight.rep ψ.toWeight)]
  congr 1
  ext χ
  rw [Weight.pullback_apply, Weight.rep_apply, Weight.rep_apply, inclMap_apply, qdist_space]

/-- Intersection of two saturated classes of weights is saturated. -/
theorem IsSaturated.inter {T₁ T₂ : WeightClass.{u}}
    (h₁ : T₁.IsSaturated) (h₂ : T₂.IsSaturated) :
    WeightClass.IsSaturated
      { mem := fun X _ ↦ T₁.mem X ∩ T₂.mem X
        rep_mem := fun X _ x ↦ ⟨T₁.rep_mem X x, T₂.rep_mem X x⟩
        pushforward_mem := fun f _ hφ ↦
          ⟨T₁.pushforward_mem f hφ.1, T₂.pushforward_mem f hφ.2⟩ } := by
  let T : WeightClass.{u} :=
    { mem := fun X _ ↦ T₁.mem X ∩ T₂.mem X
      rep_mem := fun X _ x ↦ ⟨T₁.rep_mem X x, T₂.rep_mem X x⟩
      pushforward_mem := fun f _ hφ ↦
        ⟨T₁.pushforward_mem f hφ.1, T₂.pushforward_mem f hφ.2⟩ }
  rw [isSaturated_iff]
  intro X _ Φ
  let k₁ : NonExpansiveMap (T.Space X) (T₁.Space X) :=
    { toFun := fun φ ↦ ⟨φ.toWeight, φ.mem.1⟩
      nonExpansive' := fun _ _ ↦ le_rfl }
  let k₂ : NonExpansiveMap (T.Space X) (T₂.Space X) :=
    { toFun := fun φ ↦ ⟨φ.toWeight, φ.mem.2⟩
      nonExpansive' := fun _ _ ↦ le_rfl }
  let Φ₁ : T₁.Space (T₁.Space X) :=
    ⟨Weight.pushforward k₁ Φ.toWeight, T₁.pushforward_mem k₁ Φ.mem.1⟩
  let Φ₂ : T₂.Space (T₂.Space X) :=
    ⟨Weight.pushforward k₂ Φ.toWeight, T₂.pushforward_mem k₂ Φ.mem.2⟩
  have hcomp₁ : (T₁.inclMap X).comp k₁ = T.inclMap X := by ext φ x; rfl
  have hcomp₂ : (T₂.inclMap X).comp k₂ = T.inclMap X := by ext φ x; rfl
  have heq₁ : Weight.pushforward (T₁.inclMap X) Φ₁.toWeight =
      Weight.pushforward (T.inclMap X) Φ.toWeight := by
    change Weight.pushforward (T₁.inclMap X) (Weight.pushforward k₁ Φ.toWeight) = _
    rw [← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp, hcomp₁]
  have heq₂ : Weight.pushforward (T₂.inclMap X) Φ₂.toWeight =
      Weight.pushforward (T.inclMap X) Φ.toWeight := by
    change Weight.pushforward (T₂.inclMap X) (Weight.pushforward k₂ Φ.toWeight) = _
    rw [← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp, hcomp₂]
  exact ⟨heq₁ ▸ h₁.colim_mem X Φ₁, heq₂ ▸ h₂.colim_mem X Φ₂⟩

end WeightClass

/-! ### `T`-Cocompleteness and Preservation of `T`-Colimits -/

/-- A quasi-metric space `X` is *`T`-cocomplete* if every `T`-weighted diagram `g : Z → X` admits
a weighted colimit in `X` (main.tex, line 281). -/
def IsTCocomplete (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] : Prop :=
  ∀ ⦃Z : Type u⦄ [QuasiMetricSpace Z] (g : NonExpansiveMap Z X) (ξ : T.Space Z),
    ∃ b : X, IsWeightedColimit g ξ.toWeight b

/-- `X` is `T`-cocomplete iff every weight `φ ∈ 𝒯 X` has a colimit in `X` (main.tex, line 281). -/
theorem isTCocomplete_iff_forall_weight (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] :
    IsTCocomplete T X ↔ ∀ φ : T.Space X, ∃ b : X, IsWeightColimit φ.toWeight b := by
  constructor
  · intro h φ
    obtain ⟨b, hb⟩ := h (NonExpansiveMap.id X) φ
    exact ⟨b, (isWeightColimit_iff_weightedColimit φ.toWeight b).mpr hb⟩
  · intro h Z _ g ξ
    obtain ⟨b, hb⟩ := h ⟨Weight.pushforward g ξ.toWeight, T.pushforward_mem g ξ.mem⟩
    exact ⟨b, (isWeightedColimit_iff_isWeightColimit_pushforward g ξ.toWeight b).mpr hb⟩

/-- A non-expansive map `f : X → Y` *preserves `T`-colimits* if `f (colim_ξ g) = colim_ξ (f ∘ g)`
whenever `colim_ξ g` exists (main.tex, line 282). -/
def PreservesTColimits (T : WeightClass.{u}) {X : Type v} {Y : Type w} [QuasiMetricSpace X]
    [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) : Prop :=
  ∀ ⦃Z : Type u⦄ [QuasiMetricSpace Z] (g : NonExpansiveMap Z X) (ξ : T.Space Z) (b : X),
    IsWeightedColimit g ξ.toWeight b → IsWeightedColimit (f.comp g) ξ.toWeight (f b)

/-- `f : X → Y` preserves `T`-colimits iff for every `φ ∈ 𝒯 X` with colimit `b`, `f b` is a
colimit of `f` weighted by `φ` (main.tex, lines 282–283). -/
theorem preservesTColimits_iff_forall_weight (T : WeightClass.{u}) {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) :
    PreservesTColimits T f ↔
      ∀ (φ : T.Space X) (b : X), IsWeightColimit φ.toWeight b →
        IsWeightedColimit f φ.toWeight (f b) := by
  constructor
  · intro h φ b hb
    have hcomp : f.comp (NonExpansiveMap.id X) = f := by ext x; rfl
    rw [← hcomp]
    exact h (NonExpansiveMap.id X) φ b
      ((isWeightColimit_iff_weightedColimit φ.toWeight b).mp hb)
  · intro h Z _ g ξ b hb
    let φ : T.Space X := ⟨Weight.pushforward g ξ.toWeight, T.pushforward_mem g ξ.mem⟩
    have hcol : IsWeightColimit φ.toWeight b :=
      (isWeightedColimit_iff_isWeightColimit_pushforward g ξ.toWeight b).mp hb
    have hfb := h φ b hcol
    rw [isWeightedColimit_iff_isWeightColimit_pushforward] at hfb ⊢
    simpa [φ, Weight.pushforward_comp, NonExpansiveMap.comp_apply] using hfb

theorem preservesTColimits_iff_forall_weight_colim (T : WeightClass.{u}) {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) :
    PreservesTColimits T f ↔
      ∀ (φ : T.Space X) (b : X), IsWeightColimit φ.toWeight b →
        IsWeightColimit (Weight.pushforward f φ.toWeight) (f b) := by
  rw [preservesTColimits_iff_forall_weight]
  simp only [isWeightedColimit_iff_isWeightColimit_pushforward]

theorem preservesTColimits_id (T : WeightClass.{u}) (X : Type v) [QuasiMetricSpace X] :
    PreservesTColimits T (NonExpansiveMap.id X) := by
  intro Z _ g ξ b hb
  have hcomp : (NonExpansiveMap.id X).comp g = g := by ext x; rfl
  rw [hcomp]
  exact hb

theorem preservesTColimits_comp (T : WeightClass.{u}) {X : Type v} {Y : Type w} {Z : Type*}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] [QuasiMetricSpace Z] {f : NonExpansiveMap X Y}
    {g : NonExpansiveMap Y Z} (hf : PreservesTColimits T f) (hg : PreservesTColimits T g) :
    PreservesTColimits T (g.comp f) := by
  intro W _ k ξ b hb
  have hcomp : (g.comp f).comp k = g.comp (f.comp k) := by ext w; rfl
  rw [hcomp]
  exact hg (f.comp k) ξ (f b) (hf k ξ b hb)

/-! ### Submonad `𝕋 = (𝒯, m, y)` and Kock–Zöberlein Properties -/

namespace WeightClass

/-- Horizontal composite identity `(𝔦 ◫ 𝔦)_X (Φ) = Weight.pushforward (T.inclMap X) Φ.toWeight`
(main.tex, line 287). -/
theorem hcomp_inclNatTrans_app_apply (T : WeightClass.{u}) (X : QMet.{u})
    (Φ : T.Space (T.Space X)) :
    QMet.homToMap ((T.inclNatTrans ◫ T.inclNatTrans).app X) Φ =
      Weight.pushforward (T.inclMap X) Φ.toWeight := by
  have h1 : QMet.homToMap ((T.inclNatTrans ◫ T.inclNatTrans).app X) Φ =
      QMet.homToMap (T.inclNatTrans.app (T.functor.obj X) ≫
        presheafFunctor.map (T.inclNatTrans.app X)) Φ :=
    congrArg (fun m ↦ QMet.homToMap m Φ) (NatTrans.hcomp_app T.inclNatTrans T.inclNatTrans X)
  have h2 : QMet.homToMap (T.inclNatTrans.app (T.functor.obj X) ≫
        presheafFunctor.map (T.inclNatTrans.app X)) Φ =
      QMet.homToMap (presheafFunctor.map (T.inclNatTrans.app X)) Φ.toWeight :=
    rfl
  have h3 : QMet.homToMap (presheafFunctor.map (T.inclNatTrans.app X)) Φ.toWeight =
      Weight.pushforward (T.inclMap X) Φ.toWeight :=
    presheafFunctor_map_apply (T.inclNatTrans.app X) Φ.toWeight
  exact h1.trans (h2.trans h3)

/-- Multiplication map `m_X : 𝒯² X → 𝒯 X` for a saturated weight class `T`. -/
noncomputable def mulMap (T : WeightClass.{u}) (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] : NonExpansiveMap (T.Space (T.Space X)) (T.Space X) where
  toFun Φ := ⟨Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight), hT.colim_mem X Φ⟩
  nonExpansive' Φ₁ Φ₂ := by
    rw [qdist_space]
    calc
      qdist (Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ₁.toWeight))
          (Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ₂.toWeight))
          = qdist (presheafMulMap X (Weight.pushforward (T.inclMap X) Φ₁.toWeight))
            (presheafMulMap X (Weight.pushforward (T.inclMap X) Φ₂.toWeight)) := by
        rw [presheafMulMap_apply, presheafMulMap_apply]
      _ ≤ qdist (Weight.pushforward (T.inclMap X) Φ₁.toWeight)
            (Weight.pushforward (T.inclMap X) Φ₂.toWeight) := (presheafMulMap X).qdist_le _ _
      _ ≤ qdist Φ₁.toWeight Φ₂.toWeight := (Weight.pushforward (T.inclMap X)).qdist_le _ _

@[simp]
theorem mulMap_apply (T : WeightClass.{u}) (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] (Φ : T.Space (T.Space X)) :
    (T.mulMap hT X Φ).toWeight =
      Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight) := by rfl

theorem mulMap_naturality (T : WeightClass.{u}) (hT : T.IsSaturated) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    (Φ : T.Space (T.Space X)) :
    T.mulMap hT Y (T.map (T.map f) Φ) = T.map f (T.mulMap hT X Φ) := by
  apply Space.ext
  rw [mulMap_apply, map_apply, map_apply, mulMap_apply]
  have hcomm : (T.inclMap Y).comp (T.map f) =
      (Weight.pushforward f).comp (T.inclMap X) := by
    ext φ y; rfl
  rw [← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp, hcomm,
    Weight.pushforward_comp, NonExpansiveMap.comp_apply,
    ← presheafMulMap_apply, ← presheafMulMap_apply]
  exact (presheafMulMap_naturality f (Weight.pushforward (T.inclMap X) Φ.toWeight)).symm

theorem mulMap_assoc (T : WeightClass.{u}) (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] (Ξ : T.Space (T.Space (T.Space X))) :
    T.mulMap hT X (T.map (T.mulMap hT X) Ξ) = T.mulMap hT X (T.mulMap hT (T.Space X) Ξ) := by
  apply Space.ext
  rw [mulMap_apply, map_apply, mulMap_apply, mulMap_apply]
  have hcomm : (T.inclMap X).comp (T.mulMap hT X) =
      (presheafMulMap X).comp
        ((Weight.pushforward (T.inclMap X)).comp (T.inclMap (T.Space X))) := by
    ext Φ x
    change (T.mulMap hT X Φ).toWeight x =
      presheafMulMap X (Weight.pushforward (T.inclMap X) Φ.toWeight) x
    rw [mulMap_apply, presheafMulMap_apply]
  rw [← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp, hcomm,
    Weight.pushforward_comp, Weight.pushforward_comp, NonExpansiveMap.comp_apply,
    NonExpansiveMap.comp_apply, ← presheafMulMap_apply, ← presheafMulMap_apply,
    ← presheafMulMap_apply]
  have hnat := presheafMulMap_naturality (T.inclMap X)
    (Weight.pushforward (T.inclMap (T.Space X)) Ξ.toWeight)
  rw [hnat]
  exact (presheafMulMap_assoc (X := X)
    (Weight.pushforward (Weight.pushforward (T.inclMap X))
      (Weight.pushforward (T.inclMap (T.Space X)) Ξ.toWeight))).symm

theorem mulMap_left_unit (T : WeightClass.{u}) (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] (φ : T.Space X) :
    T.mulMap hT X (T.yonedaEmb (T.Space X) φ) = φ := by
  apply Space.ext
  rw [mulMap_apply, yonedaEmb_apply, Weight.pushforward_rep]
  exact Weight.colimWeight_rep φ.toWeight

theorem mulMap_right_unit (T : WeightClass.{u}) (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] (φ : T.Space X) :
    T.mulMap hT X (T.map (T.yonedaEmb X) φ) = φ := by
  apply Space.ext
  rw [mulMap_apply, map_apply, ← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp]
  have hcomp : (T.inclMap X).comp (T.yonedaEmb X) = Papers.arxiv_2410_04674.yonedaEmb X := by
    ext x y
    change (T.yonedaEmb X x).toWeight y = (Papers.arxiv_2410_04674.yonedaEmb X x) y
    rw [yonedaEmb_apply, Papers.arxiv_2410_04674.yonedaEmb_apply]
  rw [hcomp]
  exact Weight.colimWeight_pushforward_yoneda φ.toWeight

/-- `T` is saturated iff `presheafMul ∘ (𝔦 ◫ 𝔦)` factors (uniquely) through `𝔦` (main.tex,
lines 286–289). -/
theorem isSaturated_iff_factor_mul (T : WeightClass.{u}) :
    T.IsSaturated ↔
      ∃ mT : T.functor ⋙ T.functor ⟶ T.functor,
        mT ≫ T.inclNatTrans = (T.inclNatTrans ◫ T.inclNatTrans) ≫ presheafMul.{u} := by
  constructor
  · intro hT
    refine ⟨{ app := fun X ↦ QMet.ofHom (T.mulMap hT X)
              naturality := fun {_ _} f ↦ QMet.hom_ext fun Φ ↦ ?_ }, ?_⟩
    · exact T.mulMap_naturality hT (QMet.homToMap f) Φ
    · ext X
      refine QMet.hom_ext fun Φ ↦ ?_
      suffices h : ∀ Φ' : T.Space (T.Space X.carrier),
          T.inclMap X (T.mulMap hT X Φ') =
            QMet.homToMap (presheafMul.app X)
              (QMet.homToMap ((T.inclNatTrans ◫ T.inclNatTrans).app X) Φ') from h Φ
      intro Φ'
      rw [inclMap_apply, mulMap_apply, hcomp_inclNatTrans_app_apply, presheafMul_app_apply]
  · rintro ⟨mT, hmT⟩
    rw [isSaturated_iff]
    intro X _ Φ
    let Φ' : ((T.functor ⋙ T.functor).obj (QMet.of X)).carrier := Φ
    have hcomp := congrArg (fun η ↦ QMet.homToMap (η.app (QMet.of X)) Φ') hmT
    have hlhs : QMet.homToMap ((mT ≫ T.inclNatTrans).app (QMet.of X)) Φ' =
        (QMet.homToMap (mT.app (QMet.of X)) Φ').toWeight := rfl
    have hsub : QMet.homToMap ((T.inclNatTrans ◫ T.inclNatTrans).app (QMet.of X)) Φ' =
        Weight.pushforward (T.inclMap X) Φ.toWeight :=
      hcomp_inclNatTrans_app_apply T (QMet.of X) Φ
    have hrhs : QMet.homToMap
          (((T.inclNatTrans ◫ T.inclNatTrans) ≫ presheafMul.{u}).app (QMet.of X)) Φ' =
        Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight) := by
      have hstep1 : QMet.homToMap
            (((T.inclNatTrans ◫ T.inclNatTrans) ≫ presheafMul.{u}).app (QMet.of X)) Φ' =
          QMet.homToMap (presheafMul.app (QMet.of X))
            (QMet.homToMap ((T.inclNatTrans ◫ T.inclNatTrans).app (QMet.of X)) Φ') := rfl
      have hstep2 : QMet.homToMap (presheafMul.app (QMet.of X))
            (QMet.homToMap ((T.inclNatTrans ◫ T.inclNatTrans).app (QMet.of X)) Φ') =
          QMet.homToMap (presheafMul.app (QMet.of X))
            (Weight.pushforward (T.inclMap X) Φ.toWeight) :=
        congrArg (fun ψ ↦ QMet.homToMap (presheafMul.app (QMet.of X)) ψ) hsub
      have hstep3 : QMet.homToMap (presheafMul.app (QMet.of X))
            (Weight.pushforward (T.inclMap X) Φ.toWeight) =
          Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight) :=
        presheafMul_app_apply (QMet.of X) (Weight.pushforward (T.inclMap X) Φ.toWeight)
      exact hstep1.trans (hstep2.trans hstep3)
    have heq : (QMet.homToMap (mT.app (QMet.of X)) Φ').toWeight =
        Weight.colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight) :=
      hlhs.symm.trans (hcomp.trans hrhs)
    rw [← heq]
    exact (QMet.homToMap (mT.app (QMet.of X)) Φ').mem

/-- Uniqueness of the factorization `m_𝒯 : 𝒯² ⟶ 𝒯` through `𝔦` (main.tex, line 286). -/
theorem factor_mul_unique (T : WeightClass.{u})
    {m₁ m₂ : T.functor ⋙ T.functor ⟶ T.functor}
    (h₁ : m₁ ≫ T.inclNatTrans = (T.inclNatTrans ◫ T.inclNatTrans) ≫ presheafMul.{u})
    (h₂ : m₂ ≫ T.inclNatTrans = (T.inclNatTrans ◫ T.inclNatTrans) ≫ presheafMul.{u}) :
    m₁ = m₂ := by
  ext X
  refine QMet.hom_ext fun Φ ↦ Space.ext ?_
  exact congrArg (fun η ↦ QMet.homToMap (η.app X) Φ) (h₁.trans h₂.symm)

/-- `T` is saturated iff `presheafMul ∘ (𝔦 ◫ 𝔦)` factors uniquely (`∃!`) through `𝔦`
(main.tex, line 286). -/
theorem isSaturated_iff_existsUnique_factor_mul (T : WeightClass.{u}) :
    T.IsSaturated ↔
      ∃! mT : T.functor ⋙ T.functor ⟶ T.functor,
        mT ≫ T.inclNatTrans = (T.inclNatTrans ◫ T.inclNatTrans) ≫ presheafMul.{u} := by
  rw [T.isSaturated_iff_factor_mul]
  exact ⟨fun ⟨mT, hmT⟩ ↦ ⟨mT, hmT, fun _ hm' ↦ T.factor_mul_unique hm' hmT⟩,
    fun ⟨mT, hmT, _⟩ ↦ ⟨mT, hmT⟩⟩

/-- Multiplication natural transformation `m : 𝒯² ⟶ 𝒯` for a saturated weight class `T`. -/
@[expose] noncomputable def mulNatTrans (T : WeightClass.{u}) (hT : T.IsSaturated) :
    T.functor ⋙ T.functor ⟶ T.functor where
  app X := QMet.ofHom (T.mulMap hT X)
  naturality {_ _} f := QMet.hom_ext fun Φ ↦ T.mulMap_naturality hT (QMet.homToMap f) Φ

theorem mulNatTrans_app_apply (T : WeightClass.{u}) (hT : T.IsSaturated) (X : QMet.{u})
    (Φ : T.Space (T.Space X)) :
    QMet.homToMap ((T.mulNatTrans hT).app X) Φ = T.mulMap hT X Φ := by rfl

theorem mulNatTrans_comp_inclNatTrans (T : WeightClass.{u}) (hT : T.IsSaturated) :
    T.mulNatTrans hT ≫ T.inclNatTrans = (T.inclNatTrans ◫ T.inclNatTrans) ≫ presheafMul.{u} := by
  ext X
  refine QMet.hom_ext fun Φ ↦ ?_
  suffices h : ∀ Φ' : T.Space (T.Space X.carrier),
      T.inclMap X (T.mulMap hT X Φ') =
        QMet.homToMap (presheafMul.app X)
          (QMet.homToMap ((T.inclNatTrans ◫ T.inclNatTrans).app X) Φ') from h Φ
  intro Φ'
  rw [inclMap_apply, mulMap_apply, hcomp_inclNatTrans_app_apply, presheafMul_app_apply]

/-- **Submonad `𝕋 = (𝒯, m, y)`** on `QMet` associated to a saturated class of weights `T`
(main.tex, line 289). -/
@[expose] noncomputable def toMonad (T : WeightClass.{u}) (hT : T.IsSaturated) :
    CategoryTheory.Monad QMet.{u} where
  toFunctor := T.functor
  η := T.yonedaNatTrans
  μ := T.mulNatTrans hT
  assoc X := QMet.hom_ext fun Ξ ↦ by
    change T.mulMap hT X (T.map (T.mulMap hT X) Ξ) =
      T.mulMap hT X (T.mulMap hT (T.Space X) Ξ)
    exact T.mulMap_assoc hT X Ξ
  left_unit X := QMet.hom_ext fun φ ↦ by
    change T.mulMap hT X (T.yonedaEmb (T.Space X) φ) = φ
    exact T.mulMap_left_unit hT X φ
  right_unit X := QMet.hom_ext fun φ ↦ by
    change T.mulMap hT X (T.map (T.yonedaEmb X) φ) = φ
    exact T.mulMap_right_unit hT X φ

@[simp]
theorem toMonad_obj_coe (T : WeightClass.{u}) (hT : T.IsSaturated) (X : QMet.{u}) :
    ((T.toMonad hT : QMet.{u} ⥤ QMet.{u}).obj X : Type u) = T.Space X := by rfl

@[simp]
theorem toMonad_map_apply (T : WeightClass.{u}) (hT : T.IsSaturated) {X Y : QMet.{u}}
    (f : X ⟶ Y) (φ : T.Space X) :
    QMet.homToMap ((T.toMonad hT : QMet.{u} ⥤ QMet.{u}).map f) φ = T.map (QMet.homToMap f) φ := by
  rfl

theorem toMonad_eta_app_apply (T : WeightClass.{u}) (hT : T.IsSaturated) (X : QMet.{u})
    (x : X) :
    QMet.homToMap ((T.toMonad hT).η.app X) x = T.yonedaEmb X x := by
  change T.yonedaEmb X x = T.yonedaEmb X x
  rfl

theorem toMonad_mu_app_apply (T : WeightClass.{u}) (hT : T.IsSaturated) (X : QMet.{u})
    (Φ : T.Space (T.Space X)) :
    QMet.homToMap ((T.toMonad hT).μ.app X) Φ = T.mulMap hT X Φ := by
  change T.mulMap hT X Φ = T.mulMap hT X Φ
  rfl

/-- **Kock–Zöberlein (iii), right half**: `m_X ⊣ y_{𝒯 X}` (main.tex, line 292). -/
theorem mulMap_isLeftAdjoint (T : WeightClass.{u}) (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] :
    IsLeftAdjointMap (T.mulMap hT X) (T.yonedaEmb (T.Space X)) := by
  rw [isLeftAdjointMap_iff]
  intro Φ ψ
  rw [qdist_space, mulMap_apply, qdist_space, yonedaEmb_apply]
  have hcol := isWeightColimit_iff.mp
    (Weight.isWeightColimit_colimWeight (Weight.pushforward (T.inclMap X) Φ.toWeight)) ψ.toWeight
  rw [hcol, isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint (T.inclMap X))
    Φ.toWeight (Weight.rep ψ.toWeight)]
  congr 1
  ext χ
  rw [Weight.pullback_apply, Weight.rep_apply, Weight.rep_apply, inclMap_apply, qdist_space]

/-- **Kock–Zöberlein (iii), left half**: `𝒯 y_X ⊣ m_X` (main.tex, line 292). -/
theorem map_yonedaEmb_isLeftAdjoint (T : WeightClass.{u}) (hT : T.IsSaturated) (X : Type u)
    [QuasiMetricSpace X] :
    IsLeftAdjointMap (T.map (T.yonedaEmb X)) (T.mulMap hT X) := by
  rw [isLeftAdjointMap_iff]
  intro φ Ψ
  rw [qdist_space, map_apply, qdist_space,
    isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint (T.yonedaEmb X))
      φ.toWeight Ψ.toWeight]
  congr 1
  ext x
  rw [Weight.pullback_apply, mulMap_apply, colimWeight_pushforward_incl_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun χ ↦ ?_
    have hq : qdist (T.yonedaEmb X x) χ = χ x := by
      rw [qdist_space, yonedaEmb_apply]
      exact yonedaLemma x χ.toWeight
    rw [← hq]
    exact Ψ.toWeight.le_add_qdist (T.yonedaEmb X x) χ
  · refine (iInf_le _ (T.yonedaEmb X x)).trans_eq ?_
    change Ψ.toWeight (T.yonedaEmb X x) + (T.yonedaEmb X x).toWeight x =
      Ψ.toWeight (T.yonedaEmb X x)
    rw [yonedaEmb_apply, Weight.rep_apply, qdist_self, add_zero]

/-- Underlying structure map `𝒯 X → X` of a `(T.toMonad hT)`-algebra, typed directly on
`T.Space A.A`. -/
noncomputable def algebraStructMap (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) : NonExpansiveMap (T.Space A.A) A.A where
  toFun φ := QMet.homToMap A.a φ
  nonExpansive' φ₁ φ₂ := (QMet.homToMap A.a).qdist_le φ₁ φ₂

@[simp]
theorem algebraStructMap_apply (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) (φ : T.Space A.A) :
    T.algebraStructMap hT A φ = QMet.homToMap A.a φ := by rfl

/-- **Kock–Zöberlein (i)**: any `(T.toMonad hT)`-algebra structure map `a : 𝒯 X → X` is left
adjoint to `y_X` (main.tex, line 291). -/
theorem algebra_isLeftAdjoint (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) :
    IsLeftAdjointMap (T.algebraStructMap hT A) (T.yonedaEmb A.A) := by
  let a : NonExpansiveMap (T.Space A.A) A.A := T.algebraStructMap hT A
  have hunit : ∀ x : A.A, a (T.yonedaEmb A.A x) = x := fun x ↦
    congrArg (fun f ↦ QMet.homToMap f x) A.unit
  have h_le : ∀ φ : T.Space A.A,
      qdist (T.map (T.yonedaEmb A.A) φ) (T.yonedaEmb (T.Space A.A) φ) = 0 := by
    intro φ
    rw [isLeftAdjointMap_iff.mp (map_yonedaEmb_isLeftAdjoint T hT A.A) φ
      (T.yonedaEmb (T.Space A.A) φ)]
    have h1 : T.mulMap hT A.A (T.yonedaEmb (T.Space A.A) φ) = φ :=
      T.mulMap_left_unit hT A.A φ
    rw [h1, qdist_self]
  rw [isLeftAdjointMap_iff]
  intro φ x
  refine le_antisymm ?_ ?_
  · calc
      qdist (a φ) x = qdist (a φ) (a (T.yonedaEmb A.A x)) := by rw [hunit x]
      _ ≤ qdist φ (T.yonedaEmb A.A x) := a.qdist_le _ _
  · have hstep : qdist φ (T.yonedaEmb A.A (a φ)) = 0 := by
      have hmap := (T.map a).qdist_le (T.map (T.yonedaEmb A.A) φ) (T.yonedaEmb (T.Space A.A) φ)
      have hleft : T.map a (T.map (T.yonedaEmb A.A) φ) = φ := by
        rw [← NonExpansiveMap.comp_apply, ← map_comp]
        have ha_y : a.comp (T.yonedaEmb A.A) = NonExpansiveMap.id A.A :=
          NonExpansiveMap.ext hunit
        rw [ha_y, map_id, NonExpansiveMap.id_apply]
      have hright : T.map a (T.yonedaEmb (T.Space A.A) φ) = T.yonedaEmb A.A (a φ) := by
        apply Space.ext
        rw [map_apply, yonedaEmb_apply, yonedaEmb_apply, Weight.pushforward_rep]
      rw [hleft, hright, h_le φ] at hmap
      exact nonpos_iff_eq_zero.mp hmap
    have hiso := isIsometric_iff.mp (yonedaEmb_isIsometric T A.A) (a φ) x
    calc
      qdist φ (T.yonedaEmb A.A x)
          ≤ qdist φ (T.yonedaEmb A.A (a φ)) + qdist (T.yonedaEmb A.A (a φ)) (T.yonedaEmb A.A x) :=
        qdist_triangle _ _ _
      _ = qdist (T.yonedaEmb A.A (a φ)) (T.yonedaEmb A.A x) := by rw [hstep, zero_add]
      _ = qdist (a φ) x := hiso

theorem algebra_a_qdist_eq (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) (φ : T.Space A.A) (x : A.A) :
    qdist (QMet.homToMap A.a φ) x = qdist φ (T.yonedaEmb A.A x) :=
  isLeftAdjointMap_iff.mp (T.algebra_isLeftAdjoint hT A) φ x

/-- Every `(T.toMonad hT)`-algebra is `T`-cocomplete (main.tex, line 291). -/
theorem algebra_isTCocomplete (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A : (T.toMonad hT).Algebra) : IsTCocomplete T A.A := by
  rw [isTCocomplete_iff_forall_weight]
  intro φ
  refine ⟨T.algebraStructMap hT A φ, (isWeightColimit_iff).mpr fun x ↦ ?_⟩
  rw [isLeftAdjointMap_iff.mp (algebra_isLeftAdjoint T hT A) φ x, qdist_space, yonedaEmb_apply]

/-- Left adjoint `L ⊣ T.yonedaEmb X` yields a `(T.toMonad hT)`-algebra on `X` (main.tex,
line 291). -/
noncomputable def mkAlgebraOfLeftAdjoint (T : WeightClass.{u}) (hT : T.IsSaturated)
    (X : Type u) [QuasiMetricSpace X] (L : NonExpansiveMap (T.Space X) X)
    (hL : IsLeftAdjointMap L (T.yonedaEmb X)) : (T.toMonad hT).Algebra where
  A := QMet.of X
  a := QMet.ofHom L
  unit := QMet.hom_ext fun x ↦ by
    change L (T.yonedaEmb X x) = x
    refine eq_of_qdist_eq_zero ?_ ?_
    · rw [isLeftAdjointMap_iff.mp hL (T.yonedaEmb X x) x, qdist_self]
    · have h := isLeftAdjointMap_iff.mp hL (T.yonedaEmb X x) (L (T.yonedaEmb X x))
      rw [qdist_self, isIsometric_iff.mp (yonedaEmb_isIsometric T X) x (L (T.yonedaEmb X x))] at h
      exact h.symm
  assoc := QMet.hom_ext fun Φ ↦ by
    suffices h : ∀ Φ' : T.Space (T.Space X),
        L (T.mulMap hT X Φ') = L (T.map L Φ') from h Φ
    intro Φ'
    have hL' : ∀ (φ : T.Space X) (y : X), qdist (L φ) y = qdist φ (T.yonedaEmb X y) :=
      isLeftAdjointMap_iff.mp hL
    have hm' := isLeftAdjointMap_iff.mp (mulMap_isLeftAdjoint T hT X)
    have hpb : ∀ y : X,
        qdist Φ' (T.yonedaEmb (T.Space X) (T.yonedaEmb X y)) =
          qdist (T.map L Φ') (T.yonedaEmb X y) := fun y ↦ by
      rw [qdist_space, qdist_space, map_apply, yonedaEmb_apply, yonedaEmb_apply,
        isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint L)
          Φ'.toWeight (Weight.rep y)]
      congr 1
      ext φ
      rw [Weight.pullback_apply, Weight.rep_apply, Weight.rep_apply, hL' φ y]
    refine eq_of_qdist_eq_zero ?_ ?_
    · rw [hL' (T.mulMap hT X Φ') _, hm' Φ' _, hpb (L (T.map L Φ')), ← hL' (T.map L Φ') _,
        qdist_self]
    · rw [hL' (T.map L Φ') _, ← hpb (L (T.mulMap hT X Φ')), ← hm' Φ' _,
        ← hL' (T.mulMap hT X Φ') _, qdist_self]

/-- **Kock–Zöberlein (i)**: `X` carries a `𝕋`-algebra structure iff `X` is `T`-cocomplete iff
`T.yonedaEmb X` has a left adjoint (main.tex, line 291). -/
theorem isTCocomplete_iff_exists_leftAdjoint (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] :
    IsTCocomplete T X ↔
      ∃ L : NonExpansiveMap (T.Space X) X, IsLeftAdjointMap L (T.yonedaEmb X) := by
  rw [isTCocomplete_iff_forall_weight]
  constructor
  · intro h
    choose L hL using h
    have hL' : ∀ φ x, qdist (L φ) x = qdist φ.toWeight (Weight.rep x) := fun φ x ↦
      (isWeightColimit_iff.mp (hL φ)) x
    have hne : IsNonExpansive L := by
      intro φ ψ
      rw [hL' φ (L ψ)]
      have htri := qdist_triangle φ.toWeight ψ.toWeight (Weight.rep (L ψ))
      have hzero : qdist ψ.toWeight (Weight.rep (L ψ)) = 0 := by
        rw [← hL' ψ (L ψ), qdist_self]
      rw [hzero, add_zero] at htri
      exact htri
    exact ⟨⟨L, hne⟩, (isLeftAdjointMap_iff).mpr fun φ x ↦ hL' φ x⟩
  · rintro ⟨L, hL⟩ φ
    exact ⟨L φ, (isWeightColimit_iff).mpr fun x ↦ isLeftAdjointMap_iff.mp hL φ x⟩

/-- Uniqueness of `𝕋`-algebra structure on a given quasi-metric space `X` (property-like
structure of Kock–Zöberlein monads). -/
theorem algebra_unique (T : WeightClass.{u}) (hT : T.IsSaturated)
    {A B : (T.toMonad hT).Algebra} (hcarrier : A.A = B.A) :
    HEq A B := by
  cases A with
  | mk AA Aa Aunit Aassoc =>
    cases B with
    | mk BA Ba Bunit Bassoc =>
      dsimp only at hcarrier
      subst hcarrier
      have ha : Aa = Ba := by
        refine QMet.hom_ext fun φ ↦ ?_
        suffices h : ∀ φ' : T.Space AA,
            T.algebraStructMap hT ⟨AA, Aa, Aunit, Aassoc⟩ φ' =
              T.algebraStructMap hT ⟨AA, Ba, Bunit, Bassoc⟩ φ' from h φ
        intro φ'
        have hA : IsWeightColimit φ'.toWeight
            (T.algebraStructMap hT ⟨AA, Aa, Aunit, Aassoc⟩ φ') :=
          (isWeightColimit_iff).mpr fun x ↦ by
            rw [isLeftAdjointMap_iff.mp
              (algebra_isLeftAdjoint T hT ⟨AA, Aa, Aunit, Aassoc⟩) φ' x,
              qdist_space, yonedaEmb_apply]
        have hB : IsWeightColimit φ'.toWeight
            (T.algebraStructMap hT ⟨AA, Ba, Bunit, Bassoc⟩ φ') :=
          (isWeightColimit_iff).mpr fun x ↦ by
            rw [isLeftAdjointMap_iff.mp
              (algebra_isLeftAdjoint T hT ⟨AA, Ba, Bunit, Bassoc⟩) φ' x,
              qdist_space, yonedaEmb_apply]
        exact IsWeightColimit.unique hA hB
      subst ha
      rfl

theorem nonempty_algebra_on_iff_isTCocomplete (T : WeightClass.{u}) (hT : T.IsSaturated)
    (X : Type u) [QuasiMetricSpace X] :
    (∃ A : (T.toMonad hT).Algebra, A.A = QMet.of X) ↔ IsTCocomplete T X := by
  constructor
  · rintro ⟨A, hA⟩
    have hcc := algebra_isTCocomplete T hT A
    rw [hA] at hcc
    exact hcc
  · intro hcc
    obtain ⟨L, hL⟩ := (isTCocomplete_iff_exists_leftAdjoint T X).mp hcc
    exact ⟨mkAlgebraOfLeftAdjoint T hT X L hL, rfl⟩

/-- **Kock–Zöberlein (ii)**: a non-expansive map `f : A.A ⟶ B.A` between `𝕋`-algebras is a
`𝕋`-algebra homomorphism iff it preserves `T`-colimits (main.tex, line 292). -/
theorem exists_algebraHom_iff_preservesTColimits (T : WeightClass.{u}) (hT : T.IsSaturated)
    (A B : (T.toMonad hT).Algebra) (f : A.A ⟶ B.A) :
    (∃ h : A ⟶ B, h.f = f) ↔ PreservesTColimits T (QMet.homToMap f) := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [preservesTColimits_iff_forall_weight_colim]
    intro φ b hb
    have hcolA : IsWeightColimit φ.toWeight (T.algebraStructMap hT A φ) :=
      (isWeightColimit_iff).mpr fun x ↦ by
        rw [isLeftAdjointMap_iff.mp (algebra_isLeftAdjoint T hT A) φ x, qdist_space,
          yonedaEmb_apply]
    have hbeq : b = T.algebraStructMap hT A φ := IsWeightColimit.unique hb hcolA
    subst hbeq
    have hcomm := congrArg (fun m ↦ QMet.homToMap m φ) h.h
    change T.algebraStructMap hT B (T.map (QMet.homToMap h.f) φ) =
      QMet.homToMap h.f (T.algebraStructMap hT A φ) at hcomm
    rw [← hcomm]
    refine (isWeightColimit_iff).mpr fun y ↦ ?_
    rw [isLeftAdjointMap_iff.mp (algebra_isLeftAdjoint T hT B) (T.map (QMet.homToMap h.f) φ) y,
      qdist_space, map_apply, yonedaEmb_apply]
  · intro hpres
    rw [preservesTColimits_iff_forall_weight_colim] at hpres
    refine ⟨{ f := f, h := QMet.hom_ext fun φ ↦ ?_ }, rfl⟩
    suffices h : ∀ φ' : T.Space A.A,
        QMet.homToMap f (T.algebraStructMap hT A φ') =
          T.algebraStructMap hT B (T.map (QMet.homToMap f) φ') from (h φ).symm
    intro φ'
    have hcolA : IsWeightColimit φ'.toWeight (T.algebraStructMap hT A φ') :=
      (isWeightColimit_iff).mpr fun x ↦ by
        rw [isLeftAdjointMap_iff.mp (algebra_isLeftAdjoint T hT A) φ' x, qdist_space,
          yonedaEmb_apply]
    have hcol1 := hpres φ' (T.algebraStructMap hT A φ') hcolA
    have hcol2 : IsWeightColimit (Weight.pushforward (QMet.homToMap f) φ'.toWeight)
        (T.algebraStructMap hT B (T.map (QMet.homToMap f) φ')) :=
      (isWeightColimit_iff).mpr fun y ↦ by
        rw [isLeftAdjointMap_iff.mp (algebra_isLeftAdjoint T hT B)
          (T.map (QMet.homToMap f) φ') y, qdist_space, map_apply, yonedaEmb_apply]
    exact IsWeightColimit.unique hcol1 hcol2

end WeightClass

/-! ### The Full Presheaf Class `𝒫` (`ℙ`-Algebras = Cocomplete Spaces) -/

/-- The full presheaf weight class `𝒫` (`WeightClass.mem X = univ`; main.tex, line 270). -/
noncomputable def presheafWeightClass : WeightClass.{u} where
  mem _ _ := Set.univ
  rep_mem _ _ _ := Set.mem_univ _
  pushforward_mem _ _ _ := Set.mem_univ _

theorem presheafWeightClass_isSaturated : presheafWeightClass.{u}.IsSaturated :=
  (WeightClass.isSaturated_iff _).mpr fun _ _ _ ↦ Set.mem_univ _

theorem isCocomplete_iff_isTCocomplete_presheaf (X : Type u) [QuasiMetricSpace X] :
    IsCocomplete X ↔ IsTCocomplete presheafWeightClass.{u} X := by
  rw [isCocomplete_iff_forall_weight, isTCocomplete_iff_forall_weight]
  exact ⟨fun h φ ↦ h φ.toWeight, fun h φ ↦ h ⟨φ, Set.mem_univ φ⟩⟩

/-- Isometric equivalence `Weight X ≃ᵢ presheafWeightClass.Space X`. -/
noncomputable def weightEquivPresheafSpace (X : Type u) [QuasiMetricSpace X] :
    QuasiMetricIso (Weight X) (presheafWeightClass.{u}.Space X) where
  toFun φ := ⟨φ, Set.mem_univ φ⟩
  invFun φ := φ.toWeight
  left_inv _ := rfl
  right_inv _ := rfl
  map_qdist' _ _ := rfl

/-- Underlying structure map `Weight A.A → A.A` of a `presheafMonad`-algebra. -/
noncomputable def presheafAlgebraStructMap (C : presheafMonad.{u}.Algebra) :
    NonExpansiveMap (Weight C.A) C.A where
  toFun φ := QMet.homToMap C.a φ
  nonExpansive' φ₁ φ₂ := (QMet.homToMap C.a).qdist_le φ₁ φ₂

private noncomputable def presheafAlgToWeightClassAlg (C : presheafMonad.{u}.Algebra) :
    (presheafWeightClass.{u}.toMonad presheafWeightClass_isSaturated).Algebra :=
  let a' : NonExpansiveMap (presheafWeightClass.Space C.A) C.A :=
    (presheafAlgebraStructMap C).comp (presheafWeightClass.inclMap C.A)
  { A := C.A
    a := QMet.ofHom a'
    unit := QMet.hom_ext fun x ↦ by
      suffices h : ∀ y : C.A,
          presheafAlgebraStructMap C (presheafWeightClass.yonedaEmb C.A y).toWeight = y from h x
      intro y
      have hu : presheafAlgebraStructMap C (yonedaEmb C.A y) = y :=
        congrArg (fun m ↦ QMet.homToMap m y) C.unit
      rw [yonedaEmb_apply] at hu
      rwa [WeightClass.yonedaEmb_apply]
    assoc := QMet.hom_ext fun Φ ↦ by
      suffices h : ∀ Φ' : presheafWeightClass.Space (presheafWeightClass.Space C.A),
          presheafAlgebraStructMap C
              (presheafWeightClass.mulMap presheafWeightClass_isSaturated C.A Φ').toWeight =
            presheafAlgebraStructMap C (presheafWeightClass.map a' Φ').toWeight from h Φ
      intro Φ'
      let ψ : Weight (Weight C.A) :=
        Weight.pushforward (presheafWeightClass.inclMap C.A) Φ'.toWeight
      have hassoc : presheafAlgebraStructMap C (presheafMulMap C.A ψ) =
          presheafAlgebraStructMap C (Weight.pushforward (presheafAlgebraStructMap C) ψ) :=
        congrArg (fun m ↦ QMet.homToMap m ψ) C.assoc
      rw [WeightClass.mulMap_apply, WeightClass.map_apply, ← presheafMulMap_apply]
      refine hassoc.trans ?_
      congr 1
      dsimp [ψ, a']
      rw [← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp] }

/-- Direct characterization of `presheafMonad`-algebras as cocomplete quasi-metric spaces
(`main.tex`, line 270). -/
theorem nonempty_presheafAlgebra_iff_isCocomplete (X : Type u) [QuasiMetricSpace X] :
    (∃ A : presheafMonad.{u}.Algebra, A.A = QMet.of X) ↔ IsCocomplete X := by
  constructor
  · rintro ⟨A, hA⟩
    have hcc := WeightClass.algebra_isTCocomplete presheafWeightClass
      presheafWeightClass_isSaturated (presheafAlgToWeightClassAlg A)
    change IsTCocomplete presheafWeightClass A.A at hcc
    rw [hA] at hcc
    exact (isCocomplete_iff_isTCocomplete_presheaf X).mpr hcc
  · intro hcc
    obtain ⟨L, hL⟩ := isCocomplete_iff_exists_leftAdjoint.mp hcc
    refine ⟨{ A := QMet.of X
              a := QMet.ofHom L
              unit := QMet.hom_ext fun x ↦ by
                suffices h : ∀ y : X, L (yonedaEmb X y) = y from h x
                intro y
                refine eq_of_qdist_eq_zero ?_ ?_
                · rw [isLeftAdjointMap_iff.mp hL (yonedaEmb X y) y, qdist_self]
                · have h := isLeftAdjointMap_iff.mp hL (yonedaEmb X y) (L (yonedaEmb X y))
                  rw [qdist_self, isIsometric_iff.mp (yonedaEmb_isIsometric X) y _] at h
                  exact h.symm
              assoc := QMet.hom_ext fun Φ ↦ by
                suffices h : ∀ Φ' : Weight (Weight X),
                    L (presheafMulMap X Φ') = L (Weight.pushforward L Φ') from h Φ
                intro Φ'
                have hL' := isLeftAdjointMap_iff.mp hL
                have hm' := isLeftAdjointMap_iff.mp (presheafMulMap_isLeftAdjoint X)
                have hpb : ∀ y : X, qdist Φ' (yonedaEmb (Weight X) (yonedaEmb X y)) =
                    qdist (Weight.pushforward L Φ') (yonedaEmb X y) := fun y ↦ by
                  rw [isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint L) Φ' _,
                    yonedaEmb_apply, yonedaEmb_apply]
                  congr 1
                  ext φ
                  rw [Weight.pullback_apply, Weight.rep_apply, Weight.rep_apply, ← yonedaEmb_apply,
                    hL' φ y]
                refine eq_of_qdist_eq_zero ?_ ?_
                · rw [hL' (presheafMulMap X Φ') _, hm' Φ' _, hpb _,
                    ← hL' (Weight.pushforward L Φ') _, qdist_self]
                · rw [hL' (Weight.pushforward L Φ') _, ← hpb _, ← hm' Φ' _,
                    ← hL' (presheafMulMap X Φ') _, qdist_self] }, rfl⟩

/-- Direct characterization of `presheafMonad`-algebra homomorphisms as colimit-preserving
non-expansive maps (`main.tex`, line 270). -/
theorem exists_presheafAlgebraHom_iff_preservesColimits (A B : presheafMonad.{u}.Algebra)
    (f : A.A ⟶ B.A) :
    (∃ h : A ⟶ B, h.f = f) ↔ PreservesTColimits presheafWeightClass.{u} (QMet.homToMap f) := by
  have heqv := WeightClass.exists_algebraHom_iff_preservesTColimits presheafWeightClass
    presheafWeightClass_isSaturated (presheafAlgToWeightClassAlg A)
      (presheafAlgToWeightClassAlg B) f
  refine Iff.trans ?_ heqv
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨{ f := h.f, h := QMet.hom_ext fun φ ↦ ?_ }, rfl⟩
    suffices hcomm : ∀ φ' : presheafWeightClass.Space A.A,
        presheafAlgebraStructMap B (Weight.pushforward (QMet.homToMap h.f) φ'.toWeight) =
          QMet.homToMap h.f (presheafAlgebraStructMap A φ'.toWeight) from hcomm φ
    intro φ'
    exact congrArg (fun m ↦ QMet.homToMap m φ'.toWeight) h.h
  · rintro ⟨h, rfl⟩
    refine ⟨{ f := h.f, h := QMet.hom_ext fun φ ↦ ?_ }, rfl⟩
    suffices hcomm : ∀ φ' : Weight A.A,
        presheafAlgebraStructMap B (Weight.pushforward (QMet.homToMap h.f) φ') =
          QMet.homToMap h.f (presheafAlgebraStructMap A φ') from hcomm φ
    intro φ'
    exact congrArg (fun m ↦ QMet.homToMap m (⟨φ', Set.mem_univ φ'⟩ :
      presheafWeightClass.Space A.A)) h.h

end Papers.arxiv_2410_04674
