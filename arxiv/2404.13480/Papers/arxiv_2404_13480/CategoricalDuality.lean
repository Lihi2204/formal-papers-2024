module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.StoneCategory
public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.Morphisms
public import Papers.arxiv_2404_13480.Witnesses
public import Papers.arxiv_2404_13480.UltrafilterFrame
public import Papers.arxiv_2404_13480.TFrameRepresentation
public import Papers.arxiv_2404_13480.TopologicalDuality

/-!
# Categorical Duality for Conditional Algebras

This module formalizes Section 6 of *Conditional algebras*
(Sergio Celani, Rafał Gruszczyński, and Paula Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **Morphism duality**: defines `IsConditionalHom`, proves the relational characterization
   `isConditionalHom_iff_ultrafilterRel` (Lemma 6.2), defines `ConditionalFunc` (`(CF)`), proves
   `isConditionalHom_clopensComap_iff` (Lemma 6.4), upgrades bijective conditional functions to
   isomorphisms (`ConditionalSpaceEquiv.ofBijective`), and constructs spectral pullbacks
   (`ConditionalHom.comap`).
2. **Categories and dual equivalence**: defines `CondAlgCat` ($\mathbf{CA}$) and `CondSpaceCat`
   ($\mathbf{CS}$), their contravariant duality functors `CondAlgCat.toCondSpaceCat` and
   `CondSpaceCat.toCondAlgCat`, unit and counit natural isomorphisms `dualityUnitIso` and
   `dualityCounitIso`, and Theorem 6.5
   `ConditionalAlgebra.dualityEquivalence : CondAlgCat.{u}ᵒᵖ ≌ CondSpaceCat.{u}`, together with a
   concrete four-element witness `ConditionalAlgebra.dualityEquivalence_boolProd_witness`.

## Main declarations

- `Papers.arxiv_2404_13480.IsConditionalHom`, `ConditionalHom.isConditionalHom`,
  `ConditionalAlgebra.ultrafilterRel_basicSet_subset_iff_condi_mem`,
  `isConditionalHom_iff_ultrafilterRel`, `conditionalHomOfRel`
- `ConditionalFunc`, `isConditionalHom_clopensComap_iff`, `ConditionalFunc.comapConditionalHom`,
  `ConditionalSpaceEquiv.toConditionalFunc`, `ConditionalSpaceEquiv.ofBijective`,
  `ConditionalHom.comap`
- `CondAlgCat`, `CondSpaceCat`, `CondAlgCat.toCondSpaceCat`, `CondSpaceCat.toCondAlgCat`,
  `ConditionalAlgebra.dualityUnitIso`, `ConditionalAlgebra.dualityCounitIso`,
  `ConditionalAlgebra.dualityEquivalence`, `ConditionalAlgebra.dualityEquivalence_boolProd_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 6 (`\label{sec:categorical-duality}`, lines 1093–1179):

- Lemma 6.2 (`\label{lem:c-homo-via-T}`, lines 1114–1133):
  `isConditionalHom_iff_ultrafilterRel`, `conditionalHomOfRel`.
- Definition 6.3 (`\label{CF}`, lines 1136–1141): `ConditionalFunc`.
- Lemma 6.4 (`\label{conhom}`, lines 1144–1157): `isConditionalHom_clopensComap_iff`,
  `ConditionalFunc.comapConditionalHom`.
- Theorem 6.5 (lines 1159–1178): `CondAlgCat`, `CondSpaceCat`, `CondAlgCat.toCondSpaceCat`,
  `CondSpaceCat.toCondAlgCat`, `ConditionalAlgebra.dualityEquivalence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra

/-! ### Dual characterization of conditional homomorphisms and conditional functions -/

/-- Predicate asserting that a `BoundedLatticeHom A B` preserves the conditional operator `▷`. -/
def IsConditionalHom {A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
    (h : BoundedLatticeHom A B) : Prop := ∀ a b : A, h (a ▷ b) = h a ▷ h b

lemma isConditionalHom_def {A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
    (h : BoundedLatticeHom A B) : IsConditionalHom h = ∀ a b : A, h (a ▷ b) = h a ▷ h b := rfl

@[simp, grind =] lemma isConditionalHom_iff {A B : Type*} [ConditionalAlgebra A]
    [ConditionalAlgebra B] {h : BoundedLatticeHom A B} :
    IsConditionalHom h ↔ ∀ a b : A, h (a ▷ b) = h a ▷ h b := Iff.rfl

/-- Every bundled `ConditionalHom` satisfies `IsConditionalHom`. -/
theorem ConditionalHom.isConditionalHom {A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
    (f : ConditionalHom A B) : IsConditionalHom f.toBoundedLatticeHom :=
  fun a b ↦ f.map_condi a b

/-- For an ultrafilter `w : StoneSpectrum C` and `x, y : C`,
`{v | ultrafilterRel C w (basicSet x) v} ⊆ basicSet y` holds if and only if `x ▷ y ∈ w`. -/
theorem ConditionalAlgebra.ultrafilterRel_basicSet_subset_iff_condi_mem {C : Type*}
    [ConditionalAlgebra C] (w : StoneSpectrum C) (x y : C) :
    {v : StoneSpectrum C | ultrafilterRel C w (StoneSpectrum.basicSet x) v} ⊆
        StoneSpectrum.basicSet y ↔ x ▷ y ∈ w := by
  refine ⟨fun hsub ↦ ?_, fun hxy v hv ↦ ?_⟩
  · by_contra hnot
    have hny : y ∉ conseqFilter w.toPFilter (Order.PFilter.principal x) := fun ⟨c, hc, hcy⟩ ↦
      hnot (w.mem_of_le (condi_anti_left (Order.PFilter.mem_principal.mp hc)) hcy)
    have hdisj : Disjoint (conseqFilter w.toPFilter (Order.PFilter.principal x) : Set C)
        (Order.Ideal.principal y : Set C) := Set.disjoint_left.mpr fun z hz hzI ↦
      hny ((conseqFilter w.toPFilter _).mem_of_le (Order.Ideal.mem_principal.mp hzI) hz)
    obtain ⟨P, hP, hle, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    exact Set.disjoint_right.mp hPI Order.Ideal.mem_principal_self
      (hsub (ultrafilterRel_basicSet_iff.mpr hle : ultrafilterRel C w _ ⟨P, hP⟩))
  · change ultrafilterRel C w (StoneSpectrum.basicSet x) v at hv
    rw [ultrafilterRel_basicSet_iff] at hv
    exact hv ⟨x, Order.PFilter.mem_principal.mpr le_rfl, hxy⟩

section BoundedLatticeHomRel

variable {A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]

/-- Relational characterization of conditional homomorphisms:
`h : BoundedLatticeHom A B` preserves `▷` iff `StoneSpectrum.comap h` satisfies the
ultrafilter-relation transfer condition. -/
theorem isConditionalHom_iff_ultrafilterRel (h : BoundedLatticeHom A B) :
    IsConditionalHom h ↔ ∀ (u : StoneSpectrum B) (a b : A),
      ({v : StoneSpectrum B |
          ConditionalAlgebra.ultrafilterRel B u
            (StoneSpectrum.comap h ⁻¹' StoneSpectrum.basicSet a) v} ⊆
          StoneSpectrum.comap h ⁻¹' StoneSpectrum.basicSet b ↔
        {v : StoneSpectrum A |
          ConditionalAlgebra.ultrafilterRel A (StoneSpectrum.comap h u)
            (StoneSpectrum.basicSet a) v} ⊆
          StoneSpectrum.basicSet b) := by
  simp only [StoneSpectrum.preimage_basicSet_comap,
    ConditionalAlgebra.ultrafilterRel_basicSet_subset_iff_condi_mem, StoneSpectrum.mem_comap]
  refine ⟨fun hh u a b ↦ by rw [hh a b], fun hrel a b ↦ ?_⟩
  apply StoneSpectrum.basicSet_injective
  ext u
  exact (hrel u a b).symm

/-- Bundle a `BoundedLatticeHom A B` satisfying the ultrafilter-relation condition as a
`ConditionalHom A B`. -/
def conditionalHomOfRel (h : BoundedLatticeHom A B)
    (hr : ∀ (u : StoneSpectrum B) (a b : A),
      ({v : StoneSpectrum B |
          ConditionalAlgebra.ultrafilterRel B u
            (StoneSpectrum.comap h ⁻¹' StoneSpectrum.basicSet a) v} ⊆
          StoneSpectrum.comap h ⁻¹' StoneSpectrum.basicSet b ↔
        {v : StoneSpectrum A |
          ConditionalAlgebra.ultrafilterRel A (StoneSpectrum.comap h u)
            (StoneSpectrum.basicSet a) v} ⊆
          StoneSpectrum.basicSet b)) :
    ConditionalHom A B where
  toBoundedLatticeHom := h
  map_condi' := (isConditionalHom_iff_ultrafilterRel h).mpr hr

@[simp, grind =] lemma coe_conditionalHomOfRel (h : BoundedLatticeHom A B) (hr) :
    ⇑(conditionalHomOfRel h hr) = h := rfl

@[simp, grind =] lemma toBoundedLatticeHom_conditionalHomOfRel
    (h : BoundedLatticeHom A B) (hr) : (conditionalHomOfRel h hr).toBoundedLatticeHom = h := rfl

end BoundedLatticeHomRel

/-- A conditional function `f : ConditionalFunc X Y` between conditional spaces `X` and `Y` is a
continuous map satisfying condition `(CF)`: for all `x : X` and `U, V : Clopens Y`,
`T₁(x, f⁻¹[U]) ⊆ f⁻¹[V] ↔ T₂(f x, U) ⊆ V`. -/
structure ConditionalFunc (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ConditionalSpace Y]
    extends C(X, Y) where
  /-- Condition `(CF)`: compatibility of relational sections under clopen preimages. -/
  map_rel_subset_iff' : ∀ (x : X) (U V : TopologicalSpace.Clopens Y),
    ({y : X | ConditionalSpace.rel x (toFun ⁻¹' U) y} ⊆ toFun ⁻¹' V ↔
      {y : Y | ConditionalSpace.rel (toFun x) U y} ⊆ V)

namespace ConditionalFunc

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ConditionalSpace Y]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [ConditionalSpace Z]

lemma toContinuousMap_injective :
    Function.Injective (toContinuousMap : ConditionalFunc X Y → C(X, Y))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for conditional functions. -/
instance instFunLike : FunLike (ConditionalFunc X Y) X Y where
  coe f := f.toFun
  coe_injective _ _ h := toContinuousMap_injective (DFunLike.coe_injective h)

/-- `ContinuousMapClass` instance for conditional functions. -/
instance instContinuousMapClass : ContinuousMapClass (ConditionalFunc X Y) X Y where
  map_continuous f := f.continuous_toFun

@[ext] theorem ext {f g : ConditionalFunc X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] lemma coe_toContinuousMap (f : ConditionalFunc X Y) : ⇑f.toContinuousMap = f := rfl

lemma map_rel_subset_iff (f : ConditionalFunc X Y) (x : X) (U V : TopologicalSpace.Clopens Y) :
    {y : X | ConditionalSpace.rel x (f ⁻¹' U) y} ⊆ f ⁻¹' V ↔
      {y : Y | ConditionalSpace.rel (f x) U y} ⊆ V := f.map_rel_subset_iff' x U V

variable (X) in
/-- The identity conditional function on a conditional space `X`. -/
protected def id : ConditionalFunc X X where
  toContinuousMap := ContinuousMap.id X
  map_rel_subset_iff' _ _ _ := Iff.rfl

/-- Default inhabited witness `ConditionalFunc.id X` for `ConditionalFunc X X`. -/
instance instInhabited : Inhabited (ConditionalFunc X X) := ⟨ConditionalFunc.id X⟩

@[simp, grind =] lemma coe_id : ⇑(ConditionalFunc.id X) = _root_.id := rfl
@[simp, grind =] lemma id_apply (x : X) : ConditionalFunc.id X x = x := rfl

/-- Composition of conditional functions. -/
def comp (g : ConditionalFunc Y Z) (f : ConditionalFunc X Y) : ConditionalFunc X Z where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  map_rel_subset_iff' x U V := by
    let U' : TopologicalSpace.Clopens Y := TopologicalSpace.Clopens.comap g.toContinuousMap U
    let V' : TopologicalSpace.Clopens Y := TopologicalSpace.Clopens.comap g.toContinuousMap V
    change {y : X | ConditionalSpace.rel x (f ⁻¹' U') y} ⊆ f ⁻¹' V' ↔
      {z : Z | ConditionalSpace.rel (g (f x)) U z} ⊆ V
    exact (f.map_rel_subset_iff' x U' V').trans (g.map_rel_subset_iff' (f x) U V)

@[simp, grind =] lemma coe_comp (g : ConditionalFunc Y Z) (f : ConditionalFunc X Y) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] lemma comp_apply (g : ConditionalFunc Y Z) (f : ConditionalFunc X Y) (x : X) :
    g.comp f x = g (f x) := rfl

end ConditionalFunc

section ClopensComapDuality

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ConditionalSpace Y]

/-- A continuous map `f : C(X, Y)` between conditional spaces satisfies `(CF)` if
and only if `TopologicalSpace.Clopens.comap f` is a conditional homomorphism. -/
theorem isConditionalHom_clopensComap_iff (f : C(X, Y)) :
    IsConditionalHom (TopologicalSpace.Clopens.comap f) ↔
      ∀ (x : X) (U V : TopologicalSpace.Clopens Y),
        ({y : X | ConditionalSpace.rel x (f ⁻¹' U) y} ⊆ f ⁻¹' V ↔
          {y : Y | ConditionalSpace.rel (f x) U y} ⊆ V) := by
  rw [isConditionalHom_iff]
  refine ⟨fun hf x U V ↦ ?_, fun hcf U V ↦ ?_⟩
  · have hmem := SetLike.ext_iff.mp (hf U V) x
    simp only [TopologicalSpace.Clopens.mem_comap,
      ConditionalSpace.mem_clopens_condi_iff_rel_subset,
      TopologicalSpace.Clopens.coe_comap] at hmem
    exact hmem.symm
  · apply TopologicalSpace.Clopens.ext
    ext x
    change x ∈ TopologicalSpace.Clopens.comap f (U ▷ V) ↔
      x ∈ TopologicalSpace.Clopens.comap f U ▷ TopologicalSpace.Clopens.comap f V
    simp only [TopologicalSpace.Clopens.mem_comap,
      ConditionalSpace.mem_clopens_condi_iff_rel_subset,
      TopologicalSpace.Clopens.coe_comap]
    exact (hcf x U V).symm

/-- Contravariant clopen conditional homomorphism `ConditionalHom (Clopens Y) (Clopens X)` induced
by a conditional function `f : ConditionalFunc X Y`. -/
def ConditionalFunc.comapConditionalHom (f : ConditionalFunc X Y) :
    ConditionalHom (TopologicalSpace.Clopens Y) (TopologicalSpace.Clopens X) where
  toBoundedLatticeHom := TopologicalSpace.Clopens.comap f.toContinuousMap
  map_condi' := (isConditionalHom_clopensComap_iff f.toContinuousMap).mpr f.map_rel_subset_iff'

@[simp, grind =] lemma ConditionalFunc.comapConditionalHom_apply (f : ConditionalFunc X Y)
    (U : TopologicalSpace.Clopens Y) :
    f.comapConditionalHom U = TopologicalSpace.Clopens.comap f.toContinuousMap U := rfl

@[simp, grind =] lemma ConditionalFunc.comapConditionalHom_id :
    (ConditionalFunc.id X).comapConditionalHom =
      ConditionalHom.id (TopologicalSpace.Clopens X) := by
  ext U x
  rfl

@[simp, grind =] lemma ConditionalFunc.comapConditionalHom_comp {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [ConditionalSpace Z]
    (g : ConditionalFunc Y Z) (f : ConditionalFunc X Y) :
    (g.comp f).comapConditionalHom = f.comapConditionalHom.comp g.comapConditionalHom := by
  ext U x
  rfl

end ClopensComapDuality

namespace ConditionalSpaceEquiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ConditionalSpace Y]

/-- Reinterpret a conditional space isomorphism as a bundled `ConditionalFunc`. -/
def toConditionalFunc (e : ConditionalSpaceEquiv X Y) : ConditionalFunc X Y where
  toFun := e
  continuous_toFun := e.continuous_toFun
  map_rel_subset_iff' x U V := by
    have himg : e.toFun '' (e.toFun ⁻¹' (U : Set Y)) = (U : Set Y) :=
      e.toHomeomorph.toEquiv.image_preimage U
    refine ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
    · have heqv := e.map_rel_iff' x (e.toFun ⁻¹' (U : Set Y)) (e.symm y)
      rw [himg, show e.toFun (e.symm y) = y from e.apply_symm_apply y,
        show e.toFun x = e x from rfl] at heqv
      exact (e.apply_symm_apply y) ▸ (h (heqv.mpr hy) : e.symm y ∈ e.toFun ⁻¹' (V : Set Y))
    · have hrel : ConditionalSpace.rel (e x) (U : Set Y) (e z) := by
        rw [← himg]
        exact (e.map_rel_iff' x (e.toFun ⁻¹' (U : Set Y)) z).mp hz
      exact h hrel

@[simp, grind =] lemma coe_toConditionalFunc (e : ConditionalSpaceEquiv X Y) :
    ⇑e.toConditionalFunc = e := rfl

@[simp, grind =] lemma toConditionalFunc_apply (e : ConditionalSpaceEquiv X Y) (x : X) :
    e.toConditionalFunc x = e x := rfl

/-- Every bijective conditional function between conditional spaces upgrades to a
`ConditionalSpaceEquiv` via compact–Hausdorff auto-inversion, `(T3)`, and `(CF)`. -/
noncomputable def ofBijective (f : ConditionalFunc X Y) (hf : Function.Bijective f) :
    ConditionalSpaceEquiv X Y :=
  let h : X ≃ₜ Y :=
    { toEquiv := Equiv.ofBijective f hf
      continuous_toFun := f.continuous_toFun
      continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
        (f := Equiv.ofBijective f hf) f.continuous_toFun }
  { toHomeomorph := h
    map_rel_iff' := fun x Z y ↦ by
      have hh : (h : X → Y) = f := rfl
      by_cases hZ : IsClosed Z
      · have hfZ : IsClosed (f '' Z) := hh ▸ h.isClosed_image.mpr hZ
        refine ⟨fun hrel ↦ (ConditionalSpace.t3_clopen_approx (f x) (f y) hfZ).mpr
            fun U hfZU ↦ ?_, fun hrel ↦ (ConditionalSpace.t3_clopen_approx x y hZ).mpr
            fun W hZW ↦ ?_⟩
        · by_contra hnot
          obtain ⟨V, hsec, hyV⟩ := ConditionalSpace.exists_clopen_superset_notMem_of_isClosed
            (ConditionalSpace.t1_closed_section (f x) U.isClosed) hnot
          exact hyV ((f.map_rel_subset_iff x U V).mpr hsec
            (ConditionalSpace.rel_isUpwardClosedIn_clopen hrel (fun z hz ↦ hfZU ⟨z, hz, rfl⟩)
              (TopologicalSpace.Clopens.comap f.toContinuousMap U).isClopen))
        · by_contra hnot
          obtain ⟨V₀, hsec, hyV₀⟩ := ConditionalSpace.exists_clopen_superset_notMem_of_isClosed
            (ConditionalSpace.t1_closed_section x W.isClosed) hnot
          let U : TopologicalSpace.Clopens Y :=
            ⟨h.symm ⁻¹' W, W.isClopen.preimage h.symm.continuous⟩
          let V : TopologicalSpace.Clopens Y :=
            ⟨h.symm ⁻¹' V₀, V₀.isClopen.preimage h.symm.continuous⟩
          have hpreU : f ⁻¹' (U : Set Y) = (W : Set X) := by
            ext z
            change h.symm (h z) ∈ W ↔ z ∈ W
            rw [h.symm_apply_apply]
          have hpreV : f ⁻¹' (V : Set Y) = (V₀ : Set X) := by
            ext z
            change h.symm (h z) ∈ V₀ ↔ z ∈ V₀
            rw [h.symm_apply_apply]
          have hfZU : f '' Z ⊆ (U : Set Y) := by
            rintro _ ⟨z, hz, rfl⟩
            change h.symm (h z) ∈ W
            rw [h.symm_apply_apply]
            exact hZW hz
          have hyV' : y ∈ f ⁻¹' (V : Set Y) :=
            (f.map_rel_subset_iff x U V).mp (by rw [hpreU, hpreV]; exact hsec)
              (ConditionalSpace.rel_isUpwardClosedIn_clopen hrel hfZU U.isClopen)
          rw [hpreV] at hyV'
          exact hyV₀ hyV'
      · have hfZ : ¬ IsClosed (f '' Z) := by rw [← hh, h.isClosed_image]; exact hZ
        exact ⟨fun h1 ↦ absurd (ConditionalSpace.mid_isClosed h1) hZ,
          fun h2 ↦ absurd (ConditionalSpace.mid_isClosed h2) hfZ⟩ }

@[simp, grind =] lemma ofBijective_apply (f : ConditionalFunc X Y) (hf : Function.Bijective f)
    (x : X) : ofBijective f hf x = f x := rfl

@[simp, grind =] lemma toConditionalFunc_ofBijective (f : ConditionalFunc X Y)
    (hf : Function.Bijective f) : (ofBijective f hf).toConditionalFunc = f :=
  ConditionalFunc.ext fun _ ↦ rfl

end ConditionalSpaceEquiv

namespace ConditionalHom

/-- Contravariant spectral pullback `StoneSpectrum B → StoneSpectrum A` induced by a conditional
homomorphism `f : ConditionalHom A B`, bundled as a `ConditionalFunc`. -/
def comap {A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B] (f : ConditionalHom A B) :
    ConditionalFunc (StoneSpectrum B) (StoneSpectrum A) where
  toContinuousMap := StoneSpectrum.comap f.toBoundedLatticeHom
  map_rel_subset_iff' u U V := by
    obtain ⟨a, rfl⟩ := StoneSpectrum.basicClopen_surjective U
    obtain ⟨b, rfl⟩ := StoneSpectrum.basicClopen_surjective V
    simp only [StoneSpectrum.coe_basicClopen, ConditionalAlgebra.stoneSpace_rel_iff]
    exact (isConditionalHom_iff_ultrafilterRel f.toBoundedLatticeHom).mp f.isConditionalHom u a b

lemma comap_def {A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
    (f : ConditionalHom A B) :
    (comap f).toContinuousMap = StoneSpectrum.comap f.toBoundedLatticeHom := rfl

@[simp, grind =] lemma coe_comap {A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
    (f : ConditionalHom A B) : ⇑(comap f) = StoneSpectrum.comap f.toBoundedLatticeHom := rfl

@[simp, grind =] lemma comap_apply {A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
    (f : ConditionalHom A B) (u : StoneSpectrum B) :
    comap f u = StoneSpectrum.comap f.toBoundedLatticeHom u := rfl

@[simp, grind =] lemma comap_id (A : Type*) [ConditionalAlgebra A] :
    comap (ConditionalHom.id A) = ConditionalFunc.id (StoneSpectrum A) :=
  ConditionalFunc.ext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma comap_comp {A B C : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
    [ConditionalAlgebra C] (g : ConditionalHom B C) (f : ConditionalHom A B) :
    comap (g.comp f) = (comap f).comp (comap g) :=
  ConditionalFunc.ext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl

end ConditionalHom

/-! ### Categories `CondAlgCat`, `CondSpaceCat`, and categorical duality -/

section CategoricalDuality

open CategoryTheory Opposite

universe u

/-- The concrete category $\mathbf{CA}$ of conditional algebras and conditional homomorphisms. -/
structure CondAlgCat where
  /-- The underlying conditional algebra. -/
  carrier : Type u
  [str : ConditionalAlgebra carrier]

attribute [instance] CondAlgCat.str

namespace CondAlgCat

/-- Coercion from an object of `CondAlgCat.{u}` to its underlying carrier `Type u`. -/
instance instCoeSort : CoeSort CondAlgCat.{u} (Type u) := ⟨CondAlgCat.carrier⟩
attribute [coe] CondAlgCat.carrier

/-- Bundle a `ConditionalAlgebra` as an object of `CondAlgCat.{u}`. -/
abbrev of (A : Type u) [ConditionalAlgebra A] : CondAlgCat.{u} := ⟨A⟩

theorem coe_of (A : Type u) [ConditionalAlgebra A] : (of A : Type u) = A := rfl

/-- Bundled morphisms in `CondAlgCat.{u}`. -/
@[ext] structure Hom (A B : CondAlgCat.{u}) where
  /-- The underlying `ConditionalHom`. -/
  hom' : ConditionalHom A B

/-- Category structure on `CondAlgCat.{u}` with `ConditionalHom` morphisms. -/
instance instCategory : Category CondAlgCat.{u} where
  Hom A B := Hom A B
  id A := ⟨ConditionalHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `CondAlgCat.{u}` over `ConditionalHom`. -/
instance instConcreteCategory : ConcreteCategory CondAlgCat.{u} (ConditionalHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Underlying `ConditionalHom` of a morphism in `CondAlgCat.{u}`. -/
abbrev Hom.hom {A B : CondAlgCat.{u}} (f : Hom A B) : ConditionalHom A B :=
  ConcreteCategory.hom (C := CondAlgCat.{u}) f

/-- Bundle a `ConditionalHom` as a morphism in `CondAlgCat.{u}`. -/
abbrev ofHom {A B : Type u} [ConditionalAlgebra A] [ConditionalAlgebra B]
    (f : ConditionalHom A B) : of A ⟶ of B := ConcreteCategory.ofHom (C := CondAlgCat.{u}) f

@[ext] lemma ext {A B : CondAlgCat.{u}} {f g : A ⟶ B} (w : ∀ a : A, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {A B : CondAlgCat.{u}} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- Default inhabited witness in `CondAlgCat.{u}` given by `TrivialCondAlgebra (Set PUnit)`. -/
instance instInhabited : Inhabited CondAlgCat.{u} :=
  ⟨of (TrivialCondAlgebra (Set PUnit.{u + 1}))⟩

/-- Construct a categorical isomorphism in `CondAlgCat.{u}` from a `ConditionalEquiv`. -/
def Iso.mk {A B : CondAlgCat.{u}} (e : ConditionalEquiv A B) : A ≅ B where
  hom := ofHom e.toConditionalHom
  inv := ofHom e.symm.toConditionalHom
  hom_inv_id := ext fun a ↦ e.symm_apply_apply a
  inv_hom_id := ext fun b ↦ e.apply_symm_apply b

@[simp] lemma Iso.mk_hom {A B : CondAlgCat.{u}} (e : ConditionalEquiv A B) :
    (Iso.mk e).hom = ofHom e.toConditionalHom := rfl

@[simp] lemma Iso.mk_inv {A B : CondAlgCat.{u}} (e : ConditionalEquiv A B) :
    (Iso.mk e).inv = ofHom e.symm.toConditionalHom := rfl

/-- Extract a `ConditionalEquiv` from a categorical isomorphism in `CondAlgCat.{u}`. -/
noncomputable def Iso.toConditionalEquiv {A B : CondAlgCat.{u}} (e : A ≅ B) :
    ConditionalEquiv A B :=
  ConditionalEquiv.ofBijective e.hom.hom
    ⟨fun _ _ h ↦ by simpa using congrArg (fun b ↦ e.inv b) h, fun b ↦ ⟨e.inv b, by simp⟩⟩

@[simp, grind =] lemma Iso.toConditionalEquiv_apply {A B : CondAlgCat.{u}} (e : A ≅ B) (a : A) :
    Iso.toConditionalEquiv e a = e.hom a := rfl

end CondAlgCat

/-- The concrete category $\mathbf{CS}$ of conditional spaces and conditional functions. -/
structure CondSpaceCat where
  /-- The underlying conditional space. -/
  carrier : Type u
  [topSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  [totallyDisconnectedSpace : TotallyDisconnectedSpace carrier]
  [conditionalSpace : ConditionalSpace carrier]

attribute [instance] CondSpaceCat.topSpace CondSpaceCat.compactSpace CondSpaceCat.t2Space
  CondSpaceCat.totallyDisconnectedSpace CondSpaceCat.conditionalSpace

namespace CondSpaceCat

/-- Coercion from an object of `CondSpaceCat.{u}` to its underlying carrier `Type u`. -/
instance instCoeSort : CoeSort CondSpaceCat.{u} (Type u) := ⟨CondSpaceCat.carrier⟩
attribute [coe] CondSpaceCat.carrier

/-- Bundle a `ConditionalSpace` as an object of `CondSpaceCat.{u}`. -/
abbrev of (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [ConditionalSpace X] : CondSpaceCat.{u} := ⟨X⟩

theorem coe_of (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [ConditionalSpace X] : (of X : Type u) = X := rfl

/-- Bundled morphisms in `CondSpaceCat.{u}`. -/
@[ext] structure Hom (X Y : CondSpaceCat.{u}) where
  /-- The underlying `ConditionalFunc`. -/
  hom' : ConditionalFunc X Y

/-- Category structure on `CondSpaceCat.{u}` with `ConditionalFunc` morphisms. -/
instance instCategory : Category CondSpaceCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨ConditionalFunc.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `CondSpaceCat.{u}` over `ConditionalFunc`. -/
instance instConcreteCategory : ConcreteCategory CondSpaceCat.{u} (ConditionalFunc · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Underlying `ConditionalFunc` of a morphism in `CondSpaceCat.{u}`. -/
abbrev Hom.hom {X Y : CondSpaceCat.{u}} (f : Hom X Y) : ConditionalFunc X Y :=
  ConcreteCategory.hom (C := CondSpaceCat.{u}) f

/-- Bundle a `ConditionalFunc` as a morphism in `CondSpaceCat.{u}`. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [ConditionalSpace X] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [ConditionalSpace Y] (f : ConditionalFunc X Y) :
    of X ⟶ of Y := ConcreteCategory.ofHom (C := CondSpaceCat.{u}) f

@[ext] lemma ext {X Y : CondSpaceCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {X Y : CondSpaceCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- Default inhabited witness in `CondSpaceCat.{u}` given by the expanded Stone space of
`TrivialCondAlgebra (Set PUnit)`. -/
instance instInhabited : Inhabited CondSpaceCat.{u} :=
  ⟨of (StoneSpectrum (TrivialCondAlgebra (Set PUnit.{u + 1})))⟩

/-- Construct a categorical isomorphism in `CondSpaceCat.{u}` from a `ConditionalSpaceEquiv`. -/
def Iso.mk {X Y : CondSpaceCat.{u}} (e : ConditionalSpaceEquiv X Y) : X ≅ Y where
  hom := ofHom e.toConditionalFunc
  inv := ofHom e.symm.toConditionalFunc
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

@[simp] lemma Iso.mk_hom {X Y : CondSpaceCat.{u}} (e : ConditionalSpaceEquiv X Y) :
    (Iso.mk e).hom = ofHom e.toConditionalFunc := rfl

@[simp] lemma Iso.mk_inv {X Y : CondSpaceCat.{u}} (e : ConditionalSpaceEquiv X Y) :
    (Iso.mk e).inv = ofHom e.symm.toConditionalFunc := rfl

/-- Extract a `ConditionalSpaceEquiv` from a categorical isomorphism in `CondSpaceCat.{u}`. -/
noncomputable def Iso.toConditionalSpaceEquiv {X Y : CondSpaceCat.{u}} (e : X ≅ Y) :
    ConditionalSpaceEquiv X Y :=
  ConditionalSpaceEquiv.ofBijective e.hom.hom
    ⟨fun _ _ h ↦ by simpa using congrArg (fun y ↦ e.inv y) h, fun y ↦ ⟨e.inv y, by simp⟩⟩

@[simp, grind =] lemma Iso.toConditionalSpaceEquiv_apply {X Y : CondSpaceCat.{u}} (e : X ≅ Y)
    (x : X) : Iso.toConditionalSpaceEquiv e x = e.hom x := rfl

end CondSpaceCat

/-- Contravariant expanded-Stone-space functor `CondAlgCat.{u}ᵒᵖ ⥤ CondSpaceCat.{u}`. -/
def CondAlgCat.toCondSpaceCat : CondAlgCat.{u}ᵒᵖ ⥤ CondSpaceCat.{u} where
  obj A := CondSpaceCat.of (StoneSpectrum A.unop)
  map f := CondSpaceCat.ofHom (ConditionalHom.comap f.unop.hom)
  map_id _ := CondSpaceCat.hom_ext (ConditionalHom.comap_id _)
  map_comp _ _ := CondSpaceCat.hom_ext (ConditionalHom.comap_comp _ _)

@[simp] lemma CondAlgCat.toCondSpaceCat_obj (A : CondAlgCat.{u}ᵒᵖ) :
    CondAlgCat.toCondSpaceCat.obj A = CondSpaceCat.of (StoneSpectrum A.unop) := rfl

@[simp] lemma CondAlgCat.toCondSpaceCat_map {A B : CondAlgCat.{u}ᵒᵖ} (f : A ⟶ B) :
    CondAlgCat.toCondSpaceCat.map f = CondSpaceCat.ofHom (ConditionalHom.comap f.unop.hom) := rfl

/-- Contravariant clopen-algebra functor `CondSpaceCat.{u} ⥤ CondAlgCat.{u}ᵒᵖ`. -/
def CondSpaceCat.toCondAlgCat : CondSpaceCat.{u} ⥤ CondAlgCat.{u}ᵒᵖ where
  obj X := Opposite.op (CondAlgCat.of (TopologicalSpace.Clopens X))
  map f := (CondAlgCat.ofHom f.hom.comapConditionalHom).op
  map_id _ := Quiver.Hom.unop_inj (CondAlgCat.hom_ext ConditionalFunc.comapConditionalHom_id)
  map_comp _ _ :=
    Quiver.Hom.unop_inj (CondAlgCat.hom_ext (ConditionalFunc.comapConditionalHom_comp _ _))

@[simp] lemma CondSpaceCat.toCondAlgCat_obj (X : CondSpaceCat.{u}) :
    CondSpaceCat.toCondAlgCat.obj X =
      Opposite.op (CondAlgCat.of (TopologicalSpace.Clopens X)) := rfl

@[simp] lemma CondSpaceCat.toCondAlgCat_map {X Y : CondSpaceCat.{u}} (f : X ⟶ Y) :
    CondSpaceCat.toCondAlgCat.map f = (CondAlgCat.ofHom f.hom.comapConditionalHom).op := rfl

namespace ConditionalAlgebra

/-- Unit natural isomorphism
`𝟭 CondAlgCat.{u}ᵒᵖ ≅ CondAlgCat.toCondSpaceCat.{u} ⋙ CondSpaceCat.toCondAlgCat.{u}`
induced pointwise by `ConditionalAlgebra.stoneClopensEquiv`. -/
noncomputable def dualityUnitIso :
    𝟭 CondAlgCat.{u}ᵒᵖ ≅ CondAlgCat.toCondSpaceCat.{u} ⋙ CondSpaceCat.toCondAlgCat.{u} :=
  NatIso.ofComponents (fun A ↦ (CondAlgCat.Iso.mk (stoneClopensEquiv A.unop)).symm.op)
    (fun {A B} f ↦ by
      apply Quiver.Hom.unop_inj
      ext K
      let K' : TopologicalSpace.Clopens (StoneSpectrum B.unop) := K
      apply (stoneClopensEquiv A.unop).injective
      change stoneClopensEquiv A.unop (f.unop.hom ((stoneClopensEquiv B.unop).symm K')) =
        stoneClopensEquiv A.unop ((stoneClopensEquiv A.unop).symm
          (TopologicalSpace.Clopens.comap
            (StoneSpectrum.comap f.unop.hom.toBoundedLatticeHom) K'))
      rw [ConditionalEquiv.apply_symm_apply]
      conv_rhs => rw [← (stoneClopensEquiv B.unop).apply_symm_apply K']
      rw [stoneClopensEquiv_apply, stoneClopensEquiv_apply]
      exact (StoneSpectrum.clopens_comap_comap_basicClopen
        f.unop.hom.toBoundedLatticeHom _).symm)

@[simp, grind =] lemma dualityUnitIso_hom_app (A : CondAlgCat.{u}ᵒᵖ) :
    dualityUnitIso.hom.app A =
      (CondAlgCat.ofHom (stoneClopensEquiv A.unop).symm.toConditionalHom).op := rfl

@[simp, grind =] lemma dualityUnitIso_inv_app (A : CondAlgCat.{u}ᵒᵖ) :
    dualityUnitIso.inv.app A =
      (CondAlgCat.ofHom (stoneClopensEquiv A.unop).toConditionalHom).op := rfl

/-- Counit natural isomorphism
`CondSpaceCat.toCondAlgCat.{u} ⋙ CondAlgCat.toCondSpaceCat.{u} ≅ 𝟭 CondSpaceCat.{u}`
induced pointwise by `ConditionalSpace.evalEquiv`. -/
noncomputable def dualityCounitIso :
    CondSpaceCat.toCondAlgCat.{u} ⋙ CondAlgCat.toCondSpaceCat.{u} ≅ 𝟭 CondSpaceCat.{u} :=
  NatIso.ofComponents (fun X ↦ (CondSpaceCat.Iso.mk (ConditionalSpace.evalEquiv X)).symm)
    (fun {X Y} g ↦ by
      ext U
      let U' : StoneSpectrum (TopologicalSpace.Clopens X) := U
      apply (ConditionalSpace.evalEquiv Y).injective
      change ConditionalSpace.evalEquiv Y
          ((ConditionalSpace.evalEquiv Y).symm
            (StoneSpectrum.comap (TopologicalSpace.Clopens.comap g.hom.toContinuousMap) U')) =
        ConditionalSpace.evalEquiv Y (g ((ConditionalSpace.evalEquiv X).symm U'))
      rw [ConditionalSpaceEquiv.apply_symm_apply]
      apply SetLike.ext
      intro V
      change TopologicalSpace.Clopens.comap g.hom.toContinuousMap V ∈ U' ↔
        g ((ConditionalSpace.evalEquiv X).symm U') ∈ V
      have hmem : TopologicalSpace.Clopens.comap g.hom.toContinuousMap V ∈
          StoneSpectrum.evalPoint X ((ConditionalSpace.evalEquiv X).symm U') ↔
        g ((ConditionalSpace.evalEquiv X).symm U') ∈ V := Iff.rfl
      rw [ConditionalSpace.evalEquiv_symm_apply,
        StoneSpectrum.evalPoint_evalHomeomorph_symm] at hmem
      exact hmem)

@[simp, grind =] lemma dualityCounitIso_hom_app (X : CondSpaceCat.{u}) :
    dualityCounitIso.hom.app X =
      (CondSpaceCat.Iso.mk (ConditionalSpace.evalEquiv X)).inv := rfl

@[simp, grind =] lemma dualityCounitIso_inv_app (X : CondSpaceCat.{u}) :
    dualityCounitIso.inv.app X =
      (CondSpaceCat.Iso.mk (ConditionalSpace.evalEquiv X)).hom := rfl

/-- Categorical duality for conditional algebras: `CondAlgCat.{u}ᵒᵖ` is
equivalent to `CondSpaceCat.{u}` via `CondAlgCat.toCondSpaceCat` and
`CondSpaceCat.toCondAlgCat`. -/
noncomputable def dualityEquivalence : CondAlgCat.{u}ᵒᵖ ≌ CondSpaceCat.{u} where
  functor := CondAlgCat.toCondSpaceCat.{u}
  inverse := CondSpaceCat.toCondAlgCat.{u}
  unitIso := dualityUnitIso.{u}
  counitIso := dualityCounitIso.{u}
  functor_unitIso_comp A := by
    ext U
    let U' : StoneSpectrum A.unop := U
    apply (StoneSpectrum.evalHomeomorph (StoneSpectrum A.unop)).injective
    change StoneSpectrum.evalHomeomorph (StoneSpectrum A.unop)
        ((StoneSpectrum.evalHomeomorph (StoneSpectrum A.unop)).symm
          (StoneSpectrum.comap
            ((stoneClopensEquiv A.unop).symm.toConditionalHom.toBoundedLatticeHom) U')) =
      StoneSpectrum.evalHomeomorph (StoneSpectrum A.unop) U'
    rw [Homeomorph.apply_symm_apply]
    apply SetLike.ext
    intro K
    exact StoneSpectrum.mem_clopensOrderIso_symm_iff

/-- `CondAlgCat.toCondSpaceCat` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceToCondSpaceCat :
    CondAlgCat.toCondSpaceCat.{u}.IsEquivalence := dualityEquivalence.{u}.isEquivalence_functor

/-- `CondSpaceCat.toCondAlgCat` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceToCondAlgCat :
    CondSpaceCat.toCondAlgCat.{u}.IsEquivalence := dualityEquivalence.{u}.isEquivalence_inverse

/-- Concrete nontrivial object witness for `ConditionalAlgebra.dualityEquivalence` on the
four-element conditional algebra `CondAlgCat.of (TrivialCondAlgebra (Bool × Bool))`. -/
theorem dualityEquivalence_boolProd_witness :
    let B : CondAlgCat.{0} := CondAlgCat.of (TrivialCondAlgebra (Bool × Bool))
    Nontrivial B ∧
      (dualityUnitIso.{0}.inv.app (Opposite.op B)).unop (TrivialCondAlgebra.of (true, false)) ≠
        (dualityUnitIso.{0}.inv.app (Opposite.op B)).unop (TrivialCondAlgebra.of (false, true)) ∧
      (∀ a : B,
        (dualityUnitIso.{0}.hom.app (Opposite.op B)).unop
          ((dualityUnitIso.{0}.inv.app (Opposite.op B)).unop a) = a) ∧
      (dualityCounitIso.{0}.inv.app (CondAlgCat.toCondSpaceCat.{0}.obj (Opposite.op B))
          TrivialCondAlgebra.trivialBoolProdFst ≠
        dualityCounitIso.{0}.inv.app (CondAlgCat.toCondSpaceCat.{0}.obj (Opposite.op B))
          TrivialCondAlgebra.trivialBoolProdSnd) ∧
      (∀ u : CondAlgCat.toCondSpaceCat.{0}.obj (Opposite.op B),
        dualityCounitIso.{0}.hom.app (CondAlgCat.toCondSpaceCat.{0}.obj (Opposite.op B))
          (dualityCounitIso.{0}.inv.app (CondAlgCat.toCondSpaceCat.{0}.obj (Opposite.op B)) u) =
            u) := by
  intro B
  refine ⟨inferInstance, ?_, fun a ↦ (stoneClopensEquiv B).symm_apply_apply a, ?_,
    fun u ↦ StoneSpectrum.evalHomeomorph_symm_evalPoint u⟩
  · intro h
    have h' : StoneSpectrum.basicClopen (TrivialCondAlgebra.of (true, false)) =
        StoneSpectrum.basicClopen (TrivialCondAlgebra.of (false, true)) := h
    exact Bool.false_ne_true (congrArg (fun x ↦ (TrivialCondAlgebra.of.symm x).1)
      (StoneSpectrum.basicClopen_injective h')).symm
  · intro h
    exact TrivialCondAlgebra.boolProd_ultrafilterFrame_witness.1
      (StoneSpectrum.evalPoint_injective
        (X := CondAlgCat.toCondSpaceCat.{0}.obj (Opposite.op B)) h)

end ConditionalAlgebra

end CategoricalDuality

end Papers.arxiv_2404_13480
