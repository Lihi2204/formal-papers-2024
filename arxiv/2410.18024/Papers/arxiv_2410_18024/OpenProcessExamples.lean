module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adittya Chaudhuri, Ralf Köhl, Olaf
   Wolkenhauer, "A mathematical framework to study organising principles in graphical
   representations of biochemical processes", arXiv:2410.18024 (v1),
   https://arxiv.org/abs/2410.18024v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18024.OpenProcessNetwork
public import Papers.arxiv_2410_18024.ProcessNetworkExamples

/-!
# Compositional Open Process Network Examples

This module formalizes the concrete open process network examples from Subsection 4.2
(Examples 4.10 and 4.15–4.19, Figures 13–19) and Section 2 (MAPK cascade composition and the IGF
signaling pathway, Figures 2, 3, and 6) of Chaudhuri, Köhl, and Wolkenhauer (`arXiv:2410.18024v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_18024.ex410OpenNetwork`: 3-legged open process network (Example 4.10 /
  Figure 13).
* `Papers.arxiv_2410_18024.ex415CompositeOpenNetwork`,
  `Papers.arxiv_2410_18024.ex415CompositeApexIsoConcrete`: Horizontal composition of open process
  networks (Example 4.15 / Figure 14).
* `Papers.arxiv_2410_18024.ex416TensorOpenNetwork`: Monoidal product of open process networks
  (Example 4.16 / Figure 15).
* `Papers.arxiv_2410_18024.ex417TwoMorphism`: Zooming-out 2-morphism (Example 4.17 / Figure 16).
* `Papers.arxiv_2410_18024.ex418HorizCompTwoMorphism`,
  `Papers.arxiv_2410_18024.ex418ExplicitHorizCompTwoMorphism`: Horizontal composition of
  2-morphisms and compatibility with zooming-out (Examples 4.18–4.19 / Figures 17–19 and Figure 6).
* `Papers.arxiv_2410_18024.mapkCascade3WayIso2Way`,
  `Papers.arxiv_2410_18024.mapkCascade_isoClass_eq`,
  `Papers.arxiv_2410_18024.igfPathwayOpenNetwork`: Compositional MAPK cascade and IGF signaling
  pathway (Section 2, Figures 2 and 3).

## Source correspondence

* Example 4.10 (`\label{Example:open-proces-network}`, `main.tex:1493`, Figure 13) ↔
  `ex410Network`, `ex410OpenNetwork`
* Example 4.15 (`main.tex:1819`, Figure 14) ↔ `ex415CompositeOpenNetwork`,
  `ex415CompositeApexIsoConcrete`, `ex415HCompApexIsoConcrete`
* Example 4.16 (`main.tex:1979`, Figure 15) ↔ `ex416TensorOpenNetwork`
* Example 4.17 (`\label{Example:2-morphism-between two-open-process networks}`, `main.tex:2162`,
  Figure 16) ↔ `ex417TwoMorphism`
* Examples 4.18–4.19 (`\label{Example:horizontal-composition-of-2-morphisms}`, `main.tex:2265`,
  `main.tex:2629`, Figures 17–19 & Figure 6) ↔ `ex418HorizCompTwoMorphism`,
  `ex418ExplicitHorizCompTwoMorphism`
* Subsection 2.1 (Figures 2 and 3) ↔ `mapkCascade3WayIso2Way`, `mapkCascade_isoClass_eq`,
  `igfUpstreamNetwork`, `igfDownstreamNetwork`, `igfPathwayOpenNetwork`
-/

@[expose] public section

namespace Papers.arxiv_2410_18024

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! #### Example 4.10 (Figure 13): A 3-Legged Open Process Network -/

/-- The singleton left interface set `{1}` in Figure 13. -/
inductive Ex410Left : Type | i1 deriving DecidableEq

/-- The two-element right interface set `{2, 3}` in Figure 13. -/
inductive Ex410Right : Type | i2 | i3 deriving DecidableEq

/-- The five entities `{e^b_{11}, e^b_{12}, e^b_{21}, e^b_{31}, e^b_{32}}` of the 3-legged process
network `ℬ` in Figure 13. -/
inductive Ex410Entity : Type | eb11 | eb12 | eb21 | eb31 | eb32 deriving DecidableEq

/-- The 3-legged process network `ℬ = ({e^b_{11}, e^b_{12}, e^b_{21}, e^b_{31}, e^b_{32}}, {b},
{l_1, l_2, l_3})` in Figure 13. -/
noncomputable abbrev ex410Network : ProcessNetwork 3 where
  E := Ex410Entity
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .eb11 + BoolFreeMonoid.of .eb12
    | ⟨1, _⟩, () => BoolFreeMonoid.of .eb21
    | ⟨2, _⟩, () => BoolFreeMonoid.of .eb31 + BoolFreeMonoid.of .eb32

/-- The left interface map `ℐ : {1} → E` selecting `e^b_{11}` in Figure 13. -/
def ex410LeftMap : Ex410Left → Ex410Entity := fun _ ↦ .eb11

/-- The right interface map `𝒪 : {2, 3} → E` selecting `e^b_{21}` and `e^b_{32}` in Figure 13. -/
def ex410RightMap : Ex410Right → Ex410Entity
  | .i2 => .eb21
  | .i3 => .eb32

/-- The open process network `(ℬ, {1}, {2, 3}, ℐ, 𝒪)` illustrated in Figure 13. -/
noncomputable abbrev ex410OpenNetwork : OpenProcessNetwork 3 Ex410Left Ex410Right :=
  OpenProcessNetwork.ofMaps ex410Network ex410LeftMap ex410RightMap

theorem ex410OpenNetwork_leftEntityMap :
    ex410OpenNetwork.leftEntityMap .i1 = Ex410Entity.eb11 := rfl
theorem ex410OpenNetwork_rightEntityMap_i2 :
    ex410OpenNetwork.rightEntityMap .i2 = Ex410Entity.eb21 := rfl
theorem ex410OpenNetwork_rightEntityMap_i3 :
    ex410OpenNetwork.rightEntityMap .i3 = Ex410Entity.eb32 := rfl


/-! ### 6. Examples 4.15–4.19 (Figures 14–19) and Section 2 MAPK/IGF Compositional Examples -/

/-! #### Example 4.15 (Figure 14): Horizontal Composition of Open Process Networks -/

/-- The singleton right interface set `{4}` in Figures 14, 15, 17, and 18. -/
inductive Ex415Right : Type | i4 deriving DecidableEq

/-- The four entities `{e^{b'}_{11}, e^{b'}_{12}, e^{b'}_{31}, e^{b'}_{32}}` of the 3-legged process
network `ℬ'` in Figures 14 and 15. -/
inductive Ex415EntityB' : Type | eb'11 | eb'12 | eb'31 | eb'32 deriving DecidableEq

/-- The 3-legged process network `ℬ' = ({e^{b'}_{11}, e^{b'}_{12}, e^{b'}_{31}, e^{b'}_{32}}, {b'},
{l'_1, l'_2, l'_3})` in Figures 14 and 15 (with missing modulator leg `l'_2(b') = 0`). -/
noncomputable abbrev ex415NetworkB' : ProcessNetwork 3 where
  E := Ex415EntityB'
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .eb'11 + BoolFreeMonoid.of .eb'12
    | ⟨1, _⟩, () => 0
    | ⟨2, _⟩, () => BoolFreeMonoid.of .eb'31 + BoolFreeMonoid.of .eb'32

/-- The left interface map `ℐ' : {2, 3} → E'` of `ℬ'` in Figure 14 sending `2 ↦ e^{b'}_{12}` and
`3 ↦ e^{b'}_{11}`. -/
def ex415LeftMap' : Ex410Right → Ex415EntityB'
  | .i2 => .eb'12
  | .i3 => .eb'11

/-- The right interface map `𝒪' : {4} → E'` of `ℬ'` in Figure 14 sending `4 ↦ e^{b'}_{32}`. -/
def ex415RightMap' : Ex415Right → Ex415EntityB' := fun _ ↦ .eb'32

/-- The open process network `(ℬ', {2, 3}, {4}, ℐ', 𝒪')` in Figure 14 (top right). -/
noncomputable abbrev ex415OpenNetworkB' : OpenProcessNetwork 3 Ex410Right Ex415Right :=
  OpenProcessNetwork.ofMaps ex415NetworkB' ex415LeftMap' ex415RightMap'

/-- The explicit horizontal composite `(ℬ +_{𝒪, L({2, 3}), ℐ'} ℬ', {1}, {4}, ℐ, 𝒪')` in Figure 14
(bottom). -/
noncomputable abbrev ex415CompositeOpenNetwork : OpenProcessNetwork 3 Ex410Left Ex415Right :=
  ex410OpenNetwork.explicitComp ex415OpenNetworkB'

/-- In the horizontal composite of Figure 14, the interface glue identifies `e^b_{21}` and
`e^{b'}_{12}` into a single shared entity `e`. -/
theorem ex415_glue_e :
    InterfaceEntityPushout.j₁ (O₁ := ex410OpenNetwork.inr.entityMap)
      (I₂ := ex415OpenNetworkB'.inl.entityMap) Ex410Entity.eb21 =
      InterfaceEntityPushout.j₂ Ex415EntityB'.eb'12 :=
  InterfaceEntityPushout.j₁_eq_j₂ (O₁ := ex410OpenNetwork.inr.entityMap)
    (I₂ := ex415OpenNetworkB'.inl.entityMap) Ex410Right.i2

/-- In the horizontal composite of Figure 14, the interface glue identifies `e^b_{32}` and
`e^{b'}_{11}` into a single shared entity `d`. -/
theorem ex415_glue_d :
    InterfaceEntityPushout.j₁ (O₁ := ex410OpenNetwork.inr.entityMap)
      (I₂ := ex415OpenNetworkB'.inl.entityMap) Ex410Entity.eb32 =
      InterfaceEntityPushout.j₂ Ex415EntityB'.eb'11 :=
  InterfaceEntityPushout.j₁_eq_j₂ (O₁ := ex410OpenNetwork.inr.entityMap)
    (I₂ := ex415OpenNetworkB'.inl.entityMap) Ex410Right.i3

/-- The seven entities `{e^b_{11}, e^b_{12}, e, e^b_{31}, d, e^{b'}_{31}, e^{b'}_{32}}` of the
explicit composite process network `ℬ +_{𝒪, L({2, 3}), ℐ'} ℬ'` in Figure 14. -/
inductive Ex415CompositeEntity : Type
  | eb11 | eb12 | e | eb31 | d | eb'31 | eb'32
  deriving DecidableEq

/-- The concrete 7-entity process network
`({e^b_{11}, e^b_{12}, e, e^b_{31}, d, e^{b'}_{31}, e^{b'}_{32}}, {b, b'}, {l̄_1, l̄_2, l̄_3})` in
Figure 14 (bottom). -/
noncomputable abbrev ex415ConcreteNetwork : ProcessNetwork 3 where
  E := Ex415CompositeEntity
  B := Unit ⊕ Unit
  leg
    | ⟨0, _⟩, Sum.inl () => BoolFreeMonoid.of .eb11 + BoolFreeMonoid.of .eb12
    | ⟨1, _⟩, Sum.inl () => BoolFreeMonoid.of .e
    | ⟨2, _⟩, Sum.inl () => BoolFreeMonoid.of .eb31 + BoolFreeMonoid.of .d
    | ⟨0, _⟩, Sum.inr () => BoolFreeMonoid.of .d + BoolFreeMonoid.of .e
    | ⟨1, _⟩, Sum.inr () => 0
    | ⟨2, _⟩, Sum.inr () => BoolFreeMonoid.of .eb'31 + BoolFreeMonoid.of .eb'32

/-- The concrete 7-entity open process network in Figure 14 (bottom). -/
noncomputable abbrev ex415ConcreteOpenNetwork : OpenProcessNetwork 3 Ex410Left Ex415Right :=
  OpenProcessNetwork.ofMaps ex415ConcreteNetwork (fun _ ↦ .eb11) (fun _ ↦ .eb'32)

/-- Map from `Ex410Entity` into the 7-entity composite carrier `Ex415CompositeEntity`. -/
def ex415ToConcreteInl : Ex410Entity → Ex415CompositeEntity
  | .eb11 => .eb11 | .eb12 => .eb12 | .eb21 => .e | .eb31 => .eb31 | .eb32 => .d

/-- Map from `Ex415EntityB'` into the 7-entity composite carrier `Ex415CompositeEntity`. -/
def ex415ToConcreteInr : Ex415EntityB' → Ex415CompositeEntity
  | .eb'11 => .d | .eb'12 => .e | .eb'31 => .eb'31 | .eb'32 => .eb'32

/-- Inverse map from `Ex415CompositeEntity` to the quotient pushout carrier
`ex415CompositeOpenNetwork.apex.E`. -/
noncomputable def ex415FromConcrete : Ex415CompositeEntity → ex415CompositeOpenNetwork.apex.E
  | .eb11 => InterfaceEntityPushout.j₁ .eb11
  | .eb12 => InterfaceEntityPushout.j₁ .eb12
  | .e => InterfaceEntityPushout.j₁ .eb21
  | .eb31 => InterfaceEntityPushout.j₁ .eb31
  | .d => InterfaceEntityPushout.j₁ .eb32
  | .eb'31 => InterfaceEntityPushout.j₂ .eb'31
  | .eb'32 => InterfaceEntityPushout.j₂ .eb'32

/-- Equivalence between the pushout entity carrier of `ex415CompositeOpenNetwork` and the concrete
7-element entity type `Ex415CompositeEntity`. -/
noncomputable def ex415EntityEquiv : ex415CompositeOpenNetwork.apex.E ≃ Ex415CompositeEntity where
  toFun := InterfaceEntityPushout.desc ex415ToConcreteInl ex415ToConcreteInr
    (by intro y; change Ex410Right at y; cases y <;> rfl)
  invFun := ex415FromConcrete
  left_inv x := by
    refine Quot.inductionOn x ?_
    rintro (e₁ | e₂)
    · change Ex410Entity at e₁; cases e₁ <;> rfl
    · change Ex415EntityB' at e₂; cases e₂
      · exact ex415_glue_d
      · exact ex415_glue_e
      · rfl
      · rfl
  right_inv y := by cases y <;> rfl

/-- Forward process network morphism from `ex415CompositeOpenNetwork.apex` to
`ex415ConcreteNetwork`. -/
noncomputable abbrev ex415CompositeToConcreteHom :
    ex415CompositeOpenNetwork.apex ⟶ ex415ConcreteNetwork where
  entityMap := ex415EntityEquiv.toFun
  speciesMap := _root_.id
  comm i b := by
    fin_cases i <;> rcases b with ⟨⟩ | ⟨⟩ <;>
      simp [ex415CompositeOpenNetwork, ex410OpenNetwork, ex415OpenNetworkB',
        ex410Network, ex415NetworkB', ex415ConcreteNetwork, ex415EntityEquiv,
        ex415ToConcreteInl, ex415ToConcreteInr]

/-- Inverse process network morphism from `ex415ConcreteNetwork` to
`ex415CompositeOpenNetwork.apex`. -/
noncomputable abbrev ex415ConcreteToCompositeHom :
    ex415ConcreteNetwork ⟶ ex415CompositeOpenNetwork.apex where
  entityMap := ex415EntityEquiv.invFun
  speciesMap := _root_.id
  comm i b := by
    fin_cases i <;> rcases b with ⟨⟩ | ⟨⟩
    · simp [ex415CompositeOpenNetwork, ex410OpenNetwork, ex415OpenNetworkB',
        ex410Network, ex415NetworkB', ex415ConcreteNetwork, ex415EntityEquiv, ex415FromConcrete]
    · simp only [ex415CompositeOpenNetwork, ex410OpenNetwork, ex415OpenNetworkB',
        ex410Network, ex415NetworkB', ex415ConcreteNetwork, ex415EntityEquiv, ex415FromConcrete,
        OpenProcessNetwork.ofMaps_network, OpenProcessNetwork.ofMaps_rightInterface,
        OpenProcessNetwork.ofMaps_leftInterface, interfaceFunctor_obj, emptySpeciesProcessNetwork_E,
        OpenProcessNetwork.homFromInterface_entityMap, map_add, BoolFreeMonoid.map_of, id_eq,
        Sum.elim_inr]
      erw [ex415_glue_d, ex415_glue_e]
    · simp [ex415CompositeOpenNetwork, ex410OpenNetwork, ex415OpenNetworkB',
        ex410Network, ex415NetworkB', ex415ConcreteNetwork, ex415EntityEquiv, ex415FromConcrete]
    · simp [ex415CompositeOpenNetwork, ex410OpenNetwork, ex415OpenNetworkB',
        ex410Network, ex415NetworkB', ex415ConcreteNetwork]
    · simp [ex415CompositeOpenNetwork, ex410OpenNetwork, ex415OpenNetworkB',
        ex410Network, ex415NetworkB', ex415ConcreteNetwork, ex415EntityEquiv, ex415FromConcrete]
    · simp [ex415CompositeOpenNetwork, ex410OpenNetwork, ex415OpenNetworkB',
        ex410Network, ex415NetworkB', ex415ConcreteNetwork, ex415EntityEquiv, ex415FromConcrete]

/-- Apex isomorphism between `ex415CompositeOpenNetwork` and the concrete 7-entity open process
network `ex415ConcreteOpenNetwork` of Figure 14. -/
noncomputable def ex415CompositeApexIsoConcrete :
    StructuredCospan.ApexIso ex415CompositeOpenNetwork ex415ConcreteOpenNetwork where
  iso :=
    { hom := ex415CompositeToConcreteHom
      inv := ex415ConcreteToCompositeHom
      hom_inv_id := by
        refine ProcessNetwork.hom_ext ?_ rfl
        funext x; exact ex415EntityEquiv.left_inv x
      inv_hom_id := by
        refine ProcessNetwork.hom_ext ?_ rfl
        funext y; exact ex415EntityEquiv.right_inv y }
  w_inl := by
    ext x
    · rfl
    · change PEmpty at x; exact PEmpty.elim x
  w_inr := by
    ext y
    · rfl
    · change PEmpty at y; exact PEmpty.elim y

/-- Apex isomorphism linking the categorical horizontal composite
`ex410OpenNetwork.hComp ex415OpenNetworkB'` in `Open_Double(Process_3)` directly to the concrete
7-entity open process network `ex415ConcreteOpenNetwork` of Figure 14. -/
noncomputable def ex415HCompApexIsoConcrete :
    StructuredCospan.ApexIso (ex410OpenNetwork.hComp ex415OpenNetworkB')
      ex415ConcreteOpenNetwork :=
  (OpenProcessNetwork.hCompApexIsoExplicitComp ex410OpenNetwork ex415OpenNetworkB').trans
    ex415CompositeApexIsoConcrete

/-! #### Example 4.16 (Figure 15): Monoidal Product of Open Process Networks -/

/-- The singleton right interface set `{5}` of the second open process network in Figure 15. -/
inductive Ex416Right5 : Type | i5 deriving DecidableEq

/-- The top open process network `(ℬ, {1}, {4}, ℐ, 𝒪)` in Figure 15, with `ℐ(1) = e^b_{21}` and
`𝒪(4) = e^b_{31}`. -/
noncomputable abbrev ex416OpenNetworkB : OpenProcessNetwork 3 Ex410Left Ex415Right :=
  OpenProcessNetwork.ofMaps ex410Network (fun _ ↦ .eb21) (fun _ ↦ .eb31)

/-- The middle open process network `(ℬ', {2, 3}, {5}, ℐ', 𝒪')` in Figure 15, with
`ℐ'(2) = e^{b'}_{12}`, `ℐ'(3) = e^{b'}_{11}`, and `𝒪'(5) = e^{b'}_{32}`. -/
noncomputable abbrev ex416OpenNetworkB' : OpenProcessNetwork 3 Ex410Right Ex416Right5 :=
  OpenProcessNetwork.ofMaps ex415NetworkB' ex415LeftMap' (fun _ ↦ .eb'32)

/-- The monoidal product `(ℬ + ℬ', {1} ⊔ {2, 3}, {4} ⊔ {5}, ℐ + ℐ', 𝒪 + 𝒪')` in Figure 15
(bottom). -/
noncomputable abbrev ex416TensorOpenNetwork :
    OpenProcessNetwork 3 (Ex410Left ⊕ Ex410Right) (Ex415Right ⊕ Ex416Right5) :=
  ex416OpenNetworkB.explicitTensor ex416OpenNetworkB'

/-- Explicit bijection between the entity set of `ℬ + ℬ'` in Figure 15 and `Fin 9` (the 9 disjoint
entities `{e^b_{11}, e^b_{12}, e^b_{21}, e^b_{31}, e^b_{32}, e^{b'}_{11}, e^{b'}_{12}, e^{b'}_{31},
e^{b'}_{32}}`). -/
def ex416TensorEntityEquivFin9 : ex416TensorOpenNetwork.network.E ≃ Fin 9 where
  toFun
    | Sum.inl .eb11 => 0 | Sum.inl .eb12 => 1 | Sum.inl .eb21 => 2
    | Sum.inl .eb31 => 3 | Sum.inl .eb32 => 4 | Sum.inr .eb'11 => 5
    | Sum.inr .eb'12 => 6 | Sum.inr .eb'31 => 7 | Sum.inr .eb'32 => 8
  invFun
    | ⟨0, _⟩ => Sum.inl .eb11 | ⟨1, _⟩ => Sum.inl .eb12 | ⟨2, _⟩ => Sum.inl .eb21
    | ⟨3, _⟩ => Sum.inl .eb31 | ⟨4, _⟩ => Sum.inl .eb32 | ⟨5, _⟩ => Sum.inr .eb'11
    | ⟨6, _⟩ => Sum.inr .eb'12 | ⟨7, _⟩ => Sum.inr .eb'31 | ⟨8, _⟩ => Sum.inr .eb'32
  left_inv x := by rcases x with (x | x) <;> cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit bijection between the process species set `{b, b'}` of `ℬ + ℬ'` in Figure 15 and
`Fin 2`. -/
def ex416TensorSpeciesEquivFin2 : ex416TensorOpenNetwork.network.B ≃ Fin 2 where
  toFun | Sum.inl () => 0 | Sum.inr () => 1
  invFun | ⟨0, _⟩ => Sum.inl () | ⟨1, _⟩ => Sum.inr ()
  left_inv x := by rcases x with (⟨⟩ | ⟨⟩) <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem ex416TensorOpenNetwork_left_inl :
    ex416TensorOpenNetwork.leftEntityMap (Sum.inl .i1) = Sum.inl Ex410Entity.eb21 := rfl
theorem ex416TensorOpenNetwork_left_inr_i2 :
    ex416TensorOpenNetwork.leftEntityMap (Sum.inr .i2) = Sum.inr Ex415EntityB'.eb'12 := rfl
theorem ex416TensorOpenNetwork_left_inr_i3 :
    ex416TensorOpenNetwork.leftEntityMap (Sum.inr .i3) = Sum.inr Ex415EntityB'.eb'11 := rfl
theorem ex416TensorOpenNetwork_right_inl :
    ex416TensorOpenNetwork.rightEntityMap (Sum.inl .i4) = Sum.inl Ex410Entity.eb31 := rfl
theorem ex416TensorOpenNetwork_right_inr :
    ex416TensorOpenNetwork.rightEntityMap (Sum.inr .i5) = Sum.inr Ex415EntityB'.eb'32 := rfl

/-! #### Example 4.17 (Figure 16): A 2-Morphism Between Two Open Process Networks -/

/-- The three entities `E' = {e^b_{11}, e^b_{21}, e^b_{32}}` of the zoomed-out process network
`ℬ'` in Figure 16 (bottom). -/
inductive Ex417EntityB' : Type | eb11 | eb21 | eb32 deriving DecidableEq

/-- The zoomed-out 3-legged process network `ℬ' = ({e^b_{11}, e^b_{21}, e^b_{32}}, {b},
{l'_1, l'_2, l'_3})` in Figure 16 (bottom). -/
noncomputable abbrev ex417NetworkB' : ProcessNetwork 3 where
  E := Ex417EntityB'
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .eb11
    | ⟨1, _⟩, () => BoolFreeMonoid.of .eb21
    | ⟨2, _⟩, () => BoolFreeMonoid.of .eb32

/-- Right interface map `{2, 3} → E'` of the zoomed-out network `ℬ'` in Figure 16. -/
def ex417RightMap' : Ex410Right → Ex417EntityB' | .i2 => .eb21 | .i3 => .eb32

/-- The zoomed-out open process network `(ℬ', {1}, {2, 3}, ℐ', 𝒪')` in Figure 16 (bottom). -/
noncomputable abbrev ex417OpenNetworkB' : OpenProcessNetwork 3 Ex410Left Ex410Right :=
  OpenProcessNetwork.ofMaps ex417NetworkB' (fun _ ↦ .eb11) ex417RightMap'

/-- The entity map `α : E → E'` of the zooming-out morphism `η : ℬ → ℬ'` in Example 4.17:
`e^b_{11} ↦ e^b_{11}, e^b_{12} ↦ e^b_{11}, e^b_{21} ↦ e^b_{21}, e^b_{31} ↦ e^b_{32},
e^b_{32} ↦ e^b_{32}`. -/
def ex417Alpha : Ex410Entity → Ex417EntityB'
  | .eb11 => .eb11 | .eb12 => .eb11 | .eb21 => .eb21 | .eb31 => .eb32 | .eb32 => .eb32

/-- The zooming-out process network morphism `η = (α, id_{b}) : ℬ ⟶ ℬ'` in Figure 16. -/
noncomputable abbrev ex417Eta : ex410Network ⟶ ex417NetworkB' where
  entityMap := ex417Alpha
  speciesMap := _root_.id
  comm i b := by
    fin_cases i <;> cases b <;>
      simp [ex410Network, ex417NetworkB', ex417Alpha, BoolFreeMonoid.add_self]

/-- The 2-morphism `(id_{{1}}, η, id_{{2, 3}})` from `(ℬ, {1}, {2, 3}, ℐ, 𝒪)` to
`(ℬ', {1}, {2, 3}, ℐ', 𝒪')` in Figure 16. -/
noncomputable abbrev ex417TwoMorphism :
    OpenProcessNetwork.TwoMorphism ex410OpenNetwork (𝟙 Ex410Left) (𝟙 Ex410Right)
      ex417OpenNetworkB' :=
  OpenProcessNetwork.TwoMorphism.ofMaps _root_.id _root_.id ex417Eta
    (fun | .i1 => rfl) (fun | .i2 => rfl | .i3 => rfl)

/-- Commutativity of the left interface square `ℐ ≫ η = L(id_{{1}}) ≫ ℐ'` in Example 4.17. -/
theorem ex417TwoMorphism_w_inl :
    ex410OpenNetwork.leftInterface ≫ ex417Eta =
      (interfaceFunctor 3).map (𝟙 Ex410Left) ≫ ex417OpenNetworkB'.leftInterface :=
  ex417TwoMorphism.w_inl

/-- Commutativity of the right interface square `𝒪 ≫ η = L(id_{{2, 3}}) ≫ 𝒪'` in Example 4.17. -/
theorem ex417TwoMorphism_w_inr :
    ex410OpenNetwork.rightInterface ≫ ex417Eta =
      (interfaceFunctor 3).map (𝟙 Ex410Right) ≫ ex417OpenNetworkB'.rightInterface :=
  ex417TwoMorphism.w_inr

/-! #### Examples 4.18 & 4.19 (Figures 17, 18, 19): Horizontal Composition of 2-Morphisms -/

/-- The right interface map `𝒪₁ : {2, 3} → E₁` of reaction (1) (`ℬ₁`) in Figures 17 and 19,
selecting the catalyst `e^{b₁}_{21}` (MEK-2P) and intermediate product `e^{b₁}_{31}` (ERK-P). -/
def ex418RightMap1 : Ex410Right → Ex410Entity | .i2 => .eb21 | .i3 => .eb31

/-- The left interface map `ℐ₂ : {2, 3} → E₂` of reaction (2) (`ℬ₂`) in Figures 17 and 19,
selecting the catalyst `e^{b₂}_{21}` (MEK-2P) and substrate `e^{b₂}_{11}` (ERK-P). -/
def ex418LeftMap2 : Ex410Right → Ex410Entity | .i2 => .eb21 | .i3 => .eb11

/-- The right interface map `𝒪₂ : {4} → E₂` of reaction (2) (`ℬ₂`) in Figures 17 and 19,
selecting the final product `e^{b₂}_{31}` (ERK-2P). -/
def ex418RightMap2 : Ex415Right → Ex410Entity := fun _ ↦ .eb31

/-- The open process network `(ℬ₁, {1}, {2, 3}, ℐ₁, 𝒪₁)` representing reaction (1) of Figure 19
(first ERK phosphorylation step with ATP and ADP). -/
noncomputable abbrev ex418OpenB1 : OpenProcessNetwork 3 Ex410Left Ex410Right :=
  OpenProcessNetwork.ofMaps ex410Network ex410LeftMap ex418RightMap1

/-- The open process network `(ℬ₂, {2, 3}, {4}, ℐ₂, 𝒪₂)` representing reaction (2) of Figure 19
(second ERK phosphorylation step with ATP and ADP). -/
noncomputable abbrev ex418OpenB2 : OpenProcessNetwork 3 Ex410Right Ex415Right :=
  OpenProcessNetwork.ofMaps ex410Network ex418LeftMap2 ex418RightMap2

/-- The three entities `{e^{b_i}_{11}, e^{b_i}_{21}, e^{b_i}_{31}}` of each zoomed-out single-step
reaction (`ℬ'_1` and `ℬ'_2`) in Figures 17 and 19 (3) and (4), where ATP (`e^{b_i}_{12}`) and ADP
(`e^{b_i}_{32}`) have been forgotten. -/
inductive Ex418ZoomedEntity : Type | eb11 | eb21 | eb31 deriving DecidableEq

/-- The zoomed-out 3-legged process network `ℬ'_i = ({e^{b_i}_{11}, e^{b_i}_{21}, e^{b_i}_{31}},
{b_i}, {l'_1, l'_2, l'_3})` in Figures 17 and 19 (3) and (4). -/
noncomputable abbrev ex418ZoomedNetwork : ProcessNetwork 3 where
  E := Ex418ZoomedEntity
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .eb11
    | ⟨1, _⟩, () => BoolFreeMonoid.of .eb21
    | ⟨2, _⟩, () => BoolFreeMonoid.of .eb31

/-- Right interface map `{2, 3} → E'_1` of reaction (3) (`ℬ'_1`) in Figures 17 and 19. -/
def ex418ZoomedRightMap1 : Ex410Right → Ex418ZoomedEntity | .i2 => .eb21 | .i3 => .eb31

/-- Left interface map `{2, 3} → E'_2` of reaction (4) (`ℬ'_2`) in Figures 17 and 19. -/
def ex418ZoomedLeftMap2 : Ex410Right → Ex418ZoomedEntity | .i2 => .eb21 | .i3 => .eb11

/-- The zoomed-out open process network `(ℬ'_1, {1}, {2, 3}, ℐ'_1, 𝒪'_1)` representing reaction (3)
of Figure 19 (first ERK phosphorylation step without ATP/ADP). -/
noncomputable abbrev ex418OpenB'1 : OpenProcessNetwork 3 Ex410Left Ex410Right :=
  OpenProcessNetwork.ofMaps ex418ZoomedNetwork (fun _ ↦ .eb11) ex418ZoomedRightMap1

/-- The zoomed-out open process network `(ℬ'_2, {2, 3}, {4}, ℐ'_2, 𝒪'_2)` representing reaction (4)
of Figure 19 (second ERK phosphorylation step without ATP/ADP). -/
noncomputable abbrev ex418OpenB'2 : OpenProcessNetwork 3 Ex410Right Ex415Right :=
  OpenProcessNetwork.ofMaps ex418ZoomedNetwork ex418ZoomedLeftMap2 (fun _ ↦ .eb31)

/-- The entity map `E_i → E'_i` forgetting ATP (`eb12 ↦ eb11`) and ADP (`eb32 ↦ eb31`) in
Figures 17 and 19. -/
def ex418ForgetAtpAdp : Ex410Entity → Ex418ZoomedEntity
  | .eb11 => .eb11 | .eb12 => .eb11 | .eb21 => .eb21 | .eb31 => .eb31 | .eb32 => .eb31

/-- The zooming-out process network morphism `η_i : ℬ_i ⟶ ℬ'_i` in Figures 17 and 19. -/
noncomputable abbrev ex418Eta : ex410Network ⟶ ex418ZoomedNetwork where
  entityMap := ex418ForgetAtpAdp
  speciesMap := _root_.id
  comm i b := by
    fin_cases i <;> cases b <;>
      simp [ex410Network, ex418ZoomedNetwork, ex418ForgetAtpAdp, BoolFreeMonoid.add_self]

/-- The zooming-out 2-morphism `(id_{{1}}, η₁, id_{{2, 3}})` from reaction (1) (`ex418OpenB1`) to
reaction (3) (`ex418OpenB'1`) in Figures 17 and 19. -/
noncomputable abbrev ex418TwoMorphism1 :
    OpenProcessNetwork.TwoMorphism ex418OpenB1 (𝟙 Ex410Left) (𝟙 Ex410Right) ex418OpenB'1 :=
  OpenProcessNetwork.TwoMorphism.ofMaps _root_.id _root_.id ex418Eta
    (fun | .i1 => rfl) (fun | .i2 => rfl | .i3 => rfl)

/-- The zooming-out 2-morphism `(id_{{2, 3}}, η₂, id_{{4}})` from reaction (2) (`ex418OpenB2`) to
reaction (4) (`ex418OpenB'2`) in Figures 17 and 19. -/
noncomputable abbrev ex418TwoMorphism2 :
    OpenProcessNetwork.TwoMorphism ex418OpenB2 (𝟙 Ex410Right) (𝟙 Ex415Right) ex418OpenB'2 :=
  OpenProcessNetwork.TwoMorphism.ofMaps _root_.id _root_.id ex418Eta
    (fun | .i2 => rfl | .i3 => rfl) (fun | .i4 => rfl)

/-- The categorical horizontal composite 2-morphism `η₁ +_{L(id_{{2, 3}})} η₂` from
`ex418OpenB1.hComp ex418OpenB2` (reaction network (5)) to `ex418OpenB'1.hComp ex418OpenB'2`
(reaction network (6)) in Figures 18 and 19. -/
noncomputable def ex418HorizCompTwoMorphism :
    OpenProcessNetwork.TwoMorphism (ex418OpenB1.hComp ex418OpenB2)
      (𝟙 Ex410Left) (𝟙 Ex415Right) (ex418OpenB'1.hComp ex418OpenB'2) :=
  ex418TwoMorphism1.hComp ex418TwoMorphism2

/-- The explicit composite open process network representing reaction network (5) in Figure 19
(full two-step ERK phosphorylation with ATP and ADP). -/
noncomputable abbrev ex418Reaction5 : OpenProcessNetwork 3 Ex410Left Ex415Right :=
  ex418OpenB1.explicitComp ex418OpenB2

/-- The explicit composite open process network representing reaction network (6) in Figure 19
(zoomed-out two-step ERK phosphorylation without ATP and ADP). -/
noncomputable abbrev ex418Reaction6 : OpenProcessNetwork 3 Ex410Left Ex415Right :=
  ex418OpenB'1.explicitComp ex418OpenB'2

/-- The explicit horizontal composite 2-morphism `η₁ +_{L(id_{{2, 3}})} η₂` taking reaction
network (5) (`ex418Reaction5`) directly to reaction network (6) (`ex418Reaction6`) in Figures 18
and 19. -/
noncomputable abbrev ex418ExplicitHorizCompTwoMorphism :
    OpenProcessNetwork.TwoMorphism ex418Reaction5 (𝟙 Ex410Left) (𝟙 Ex415Right) ex418Reaction6 :=
  ex418TwoMorphism1.explicitHComp ex418TwoMorphism2

/-- In reaction network (5) (`ex418Reaction5`, Figures 18 and 19), the modulator entities
`e^{b₁}_{21}` and `e^{b₂}_{21}` (MEK-2P) are identified as a single shared modulator entity `e`. -/
theorem ex418_glue_modulator_e :
    InterfaceEntityPushout.j₁ (O₁ := ex418OpenB1.inr.entityMap)
      (I₂ := ex418OpenB2.inl.entityMap) Ex410Entity.eb21 =
      InterfaceEntityPushout.j₂ Ex410Entity.eb21 :=
  InterfaceEntityPushout.j₁_eq_j₂ (O₁ := ex418OpenB1.inr.entityMap)
    (I₂ := ex418OpenB2.inl.entityMap) Ex410Right.i2

/-- In reaction network (5) (`ex418Reaction5`, Figures 18 and 19), the product entity `e^{b₁}_{31}`
of `b₁` and the substrate entity `e^{b₂}_{11}` of `b₂` (ERK-P) are identified as a single shared
intermediate entity `d`. -/
theorem ex418_glue_intermediate_d :
    InterfaceEntityPushout.j₁ (O₁ := ex418OpenB1.inr.entityMap)
      (I₂ := ex418OpenB2.inl.entityMap) Ex410Entity.eb31 =
      InterfaceEntityPushout.j₂ Ex410Entity.eb11 :=
  InterfaceEntityPushout.j₁_eq_j₂ (O₁ := ex418OpenB1.inr.entityMap)
    (I₂ := ex418OpenB2.inl.entityMap) Ex410Right.i3

theorem ex418ExplicitHorizCompTwoMorphism_inl_hom :
    explicitInterfacePushoutInl ex418OpenB1.inr ex418OpenB2.inl ≫
      ex418ExplicitHorizCompTwoMorphism.hom =
      ex418Eta ≫ explicitInterfacePushoutInl ex418OpenB'1.inr ex418OpenB'2.inl := by
  ext x <;> rfl

theorem ex418ExplicitHorizCompTwoMorphism_inr_hom :
    explicitInterfacePushoutInr ex418OpenB1.inr ex418OpenB2.inl ≫
      ex418ExplicitHorizCompTwoMorphism.hom =
      ex418Eta ≫ explicitInterfacePushoutInr ex418OpenB'1.inr ex418OpenB'2.inl := by
  ext x <;> rfl

/-! #### Section 2 (Figures 2 and 3): Compositional Construction of the MAPK Cascade and IGF
Pathway -/

/-- The singleton interface set `{RAF-P}` connecting the RAF phosphorylation module (a) to the MEK
double-phosphorylation module (b) in Figure 2. -/
inductive MapkRafPInterface : Type | rafP deriving DecidableEq

/-- The singleton interface set `{MEK-2P}` connecting the MEK module (b) (or (d)) to the ERK
double-phosphorylation module (c) (or (e)) in Figure 2. -/
inductive MapkMek2PInterface : Type | mek2P deriving DecidableEq

/-- Open process network `(a)` in Figure 2: RAS-catalyzed phosphorylation of RAF into RAF-P
(with left interface `{RAS}` and right interface `{RAF-P}`). -/
noncomputable abbrev mapkOpenA : OpenProcessNetwork 3 Ex410Left MapkRafPInterface :=
  OpenProcessNetwork.ofMaps ex410Network (fun _ ↦ .eb21) (fun _ ↦ .eb31)

/-- Open process network `(b)` in Figure 2: RAF-P-catalyzed double phosphorylation of MEK into
MEK-P and MEK-2P (modeled on `fig9ProcessNetwork` with left interface `{RAF-P}` selecting the
shared catalyst `.eb21` and right interface `{MEK-2P}` selecting the doubly-phosphorylated product
`.eb'31`). -/
noncomputable abbrev mapkOpenB : OpenProcessNetwork 3 MapkRafPInterface MapkMek2PInterface :=
  OpenProcessNetwork.ofMaps fig9ProcessNetwork (fun _ ↦ .eb21) (fun _ ↦ .eb'31)

/-- Open process network `(c)` in Figure 2: MEK-2P-catalyzed double phosphorylation of ERK into
ERK-P and ERK-2P (modeled on `fig9ProcessNetwork` with left interface `{MEK-2P}` selecting the
shared catalyst `.eb21` and right interface `{ERK-2P}` selecting the doubly-phosphorylated product
`.eb'31`). -/
noncomputable abbrev mapkOpenC : OpenProcessNetwork 3 MapkMek2PInterface Ex415Right :=
  OpenProcessNetwork.ofMaps fig9ProcessNetwork (fun _ ↦ .eb21) (fun _ ↦ .eb'31)

/-- Open process network `(d) = (a) ⊙ (b)` in Figure 2: the combined RAF and MEK phosphorylation
tiers with left interface `{RAS}` and right interface `{MEK-2P}`. -/
noncomputable abbrev mapkOpenD : OpenProcessNetwork 3 Ex410Left MapkMek2PInterface :=
  mapkOpenA.hComp mapkOpenB

/-- Open process network `(e) = (c)` in Figure 2: the ERK double-phosphorylation tier. -/
noncomputable abbrev mapkOpenE : OpenProcessNetwork 3 MapkMek2PInterface Ex415Right :=
  mapkOpenC

/-- Figure 2 equivalence: building the 3-tier MAPK cascade by composing the two reaction networks
`(d) = (a) ⊙ (b)` and `(e) = (c)` is canonically isomorphic via the horizontal associator of
`Open_Double(Process_3)` to composing the three reaction networks `(a)`, `(b)`, and `(c)`. -/
noncomputable def mapkCascade3WayIso2Way :
    PseudoDoubleCategory.GlobularHorIso (D := OpenProcessDouble 3)
      (a := .mk Ex410Left) (b := .mk Ex415Right)
      (mapkOpenD.hComp mapkOpenE) (mapkOpenA.hComp (mapkOpenB.hComp mapkOpenC)) :=
  PseudoDoubleCategory.hAssoc (D := OpenProcessDouble 3)
    (a := .mk Ex410Left) (b := .mk MapkRafPInterface)
    (c := .mk MapkMek2PInterface) (d := .mk Ex415Right)
    mapkOpenA mapkOpenB mapkOpenC

/-- In the strict isomorphism-class double category `Open_IsoDouble(Process_3)`, the two
decompositions `((a) ⊙ (b)) ⊙ (c)` and `(a) ⊙ ((b) ⊙ (c))` of the MAPK cascade in Figure 2 are
strictly equal. -/
theorem mapkCascade_isoClass_eq :
    IsoStructuredCospan.mk (mapkOpenD.hComp mapkOpenE) =
      IsoStructuredCospan.mk (mapkOpenA.hComp (mapkOpenB.hComp mapkOpenC)) :=
  IsoStructuredCospan.hComp_assoc
    (IsoStructuredCospan.mk mapkOpenA)
    (IsoStructuredCospan.mk mapkOpenB)
    (IsoStructuredCospan.mk mapkOpenC)

/-- Entities of the upstream IGF receptor and RAS activation subnetwork (marked in blue in
Figure 3). -/
inductive IgfUpstreamEntity : Type
  | igf | igfr | igfIgfrComplex | irs | irsP | atp | adp | grb2Inactive | grb2Active
  | sos | sosGrb2Complex | rasInactive | rasActive | gtp | gdp
  deriving DecidableEq

/-- The five process species of the upstream IGF signaling module (marked in blue in Figure 3):
(1) IGF + IGFR association, (2) IRS1-4 phosphorylation, (3) Grb2 stimulation, (4) SOS + Grb2
association, and (5) RAS activation. -/
inductive IgfUpstreamSpecies : Type
  | assocIgfIgfr | phosIrs | stimGrb2 | assocSosGrb2 | actRas
  deriving DecidableEq

/-- The 3-legged process network of the upstream IGF signaling module (marked in blue in
Figure 3). -/
noncomputable abbrev igfUpstreamNetwork : ProcessNetwork 3 where
  E := IgfUpstreamEntity
  B := IgfUpstreamSpecies
  leg
    | ⟨0, _⟩, .assocIgfIgfr => BoolFreeMonoid.of .igf + BoolFreeMonoid.of .igfr
    | ⟨1, _⟩, .assocIgfIgfr => 0
    | ⟨2, _⟩, .assocIgfIgfr => BoolFreeMonoid.of .igfIgfrComplex
    | ⟨0, _⟩, .phosIrs => BoolFreeMonoid.of .irs + BoolFreeMonoid.of .atp
    | ⟨1, _⟩, .phosIrs => BoolFreeMonoid.of .igfIgfrComplex
    | ⟨2, _⟩, .phosIrs => BoolFreeMonoid.of .irsP + BoolFreeMonoid.of .adp
    | ⟨0, _⟩, .stimGrb2 => BoolFreeMonoid.of .grb2Inactive
    | ⟨1, _⟩, .stimGrb2 => BoolFreeMonoid.of .irsP
    | ⟨2, _⟩, .stimGrb2 => BoolFreeMonoid.of .grb2Active
    | ⟨0, _⟩, .assocSosGrb2 => BoolFreeMonoid.of .sos + BoolFreeMonoid.of .grb2Active
    | ⟨1, _⟩, .assocSosGrb2 => 0
    | ⟨2, _⟩, .assocSosGrb2 => BoolFreeMonoid.of .sosGrb2Complex
    | ⟨0, _⟩, .actRas => BoolFreeMonoid.of .rasInactive + BoolFreeMonoid.of .gtp
    | ⟨1, _⟩, .actRas => BoolFreeMonoid.of .sosGrb2Complex
    | ⟨2, _⟩, .actRas => BoolFreeMonoid.of .rasActive + BoolFreeMonoid.of .gdp

/-- The upstream IGF open process network (blue region in Figure 3) with external input `{IGF}` and
right interface tag `{RAS}` selecting activated RAS. -/
noncomputable abbrev igfUpstreamOpen : OpenProcessNetwork 3 Ex410Left Ex410Left :=
  OpenProcessNetwork.ofMaps igfUpstreamNetwork (fun _ ↦ .igf) (fun _ ↦ .rasActive)

/-- Entities of the downstream RSK/c-Fos/gene-expression module (marked in grey in Figure 3). -/
inductive IgfDownstreamEntity : Type
  | erk2P | rsk | rskP | cFos | cFosP | atp | adp
  deriving DecidableEq

/-- Process species of the downstream IGF module (marked in grey in Figure 3): RSK phosphorylation
catalyzed by ERK-2P, c-Fos phosphorylation catalyzed by RSK-P, and the gene expression phenotype
process node stimulated by c-Fos-P. -/
inductive IgfDownstreamSpecies : Type | phosRsk | phosCFos | geneExpression deriving DecidableEq

/-- The 3-legged process network of the downstream IGF signaling module (marked in grey in
Figure 3, `insertingMAPKndetails.png`). -/
noncomputable abbrev igfDownstreamNetwork : ProcessNetwork 3 where
  E := IgfDownstreamEntity
  B := IgfDownstreamSpecies
  leg
    | ⟨0, _⟩, .phosRsk => BoolFreeMonoid.of .rsk + BoolFreeMonoid.of .atp
    | ⟨1, _⟩, .phosRsk => BoolFreeMonoid.of .erk2P
    | ⟨2, _⟩, .phosRsk => BoolFreeMonoid.of .rskP + BoolFreeMonoid.of .adp
    | ⟨0, _⟩, .phosCFos => BoolFreeMonoid.of .cFos + BoolFreeMonoid.of .atp
    | ⟨1, _⟩, .phosCFos => BoolFreeMonoid.of .rskP
    | ⟨2, _⟩, .phosCFos => BoolFreeMonoid.of .cFosP + BoolFreeMonoid.of .adp
    | ⟨0, _⟩, .geneExpression => 0
    | ⟨1, _⟩, .geneExpression => BoolFreeMonoid.of .cFosP
    | ⟨2, _⟩, .geneExpression => 0

/-- The downstream IGF open process network (grey region in Figure 3) with left interface tag
`{ERK-2P}` and closed right interface `PEmpty`. -/
noncomputable abbrev igfDownstreamOpen : OpenProcessNetwork 3 Ex415Right PEmpty :=
  OpenProcessNetwork.ofMaps igfDownstreamNetwork (fun _ ↦ .erk2P) PEmpty.elim

/-- The complete Insulin-like Growth Factor (IGF) signaling open process network in Figure 3,
obtained by horizontally composing the blue upstream receptor/RAS module `igfUpstreamOpen`, the
MAPK cascade submap `mapkOpenD.hComp mapkOpenE` (connected via the `RAS` and `ERK` equivalence
tags), and the grey downstream RSK/c-Fos/gene-expression module `igfDownstreamOpen`. -/
noncomputable abbrev igfPathwayOpenNetwork : OpenProcessNetwork 3 Ex410Left PEmpty :=
  (igfUpstreamOpen.hComp (mapkOpenD.hComp mapkOpenE)).hComp igfDownstreamOpen

end Papers.arxiv_2410_18024
