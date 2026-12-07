module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Abbott, Gioele Zardini, "Functor
   String Diagrams: A Novel Approach to Flexible Diagrams for Applied Category Theory",
   arXiv:2404.00249, https://arxiv.org/abs/2404.00249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00249.YonedaDiagram
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Neural Circuit Diagrams: Tensors, Indexes, and Broadcasting

This module formalizes under standard Lean axioms the categorical foundation of neural circuit
diagrams introduced by Vincent Abbott and Gioele Zardini (`arXiv:2404.00249`).

In `Type u`, data types of tensors with axis shape `A` and entry type `X` are modeled by the
covariant hom-functor `(coyoneda.obj (Opposite.op A)).obj X`, written `TensorHom A X`, and real
tensors of shape `A` by `RealTensor A := TensorHom A ℝ`. Ordinary scalar maps `f : X ⟶ Y` embed
into shape-`PUnit` tensors via `unsqueezeIso` and `unsqueezeLift`, satisfying a roundtrip inverse
law (`unsqueeze_squeeze_roundtrip`).

Every index `i : A` corresponds via the Yoneda bijection (`indexNatEquiv`, `yonedaJumpEquiv`) to
an evaluation natural transformation `indexNat i : coyoneda.obj (Opposite.op A) ⟶ 𝟭 (Type u)` and
equivalently via `Coyoneda.punitIso` to `indexHomNat i`. These projections jointly separate and
uniquely construct morphisms into `A ⟶ X` (`homToTensor_ext`, `homToTensorEquiv`), dual to the
element coprojections into `A` (`hom_ext_index_coproj`, `homFromIndexEquiv`).

Broadcasting along an axis `A` is the functorial map `(coyoneda.obj (Opposite.op A)).map f`
(`broadcast`). Inner broadcasting within Cartesian tuple segments (`innerBroadcast`) applies a
broadcasted morphism `broadcast B f` to an inner segment of a Cartesian product
`L × (B ⟶ X) × R` via `tupleSegmentMap`, coinciding under `prodHomEquiv` with `tupleBroadcast`
on `B ⟶ (L × X × R)`. Segment-wise action on Cartesian axis tuples `L × A × R`
(`axisSegmentBroadcast`) and nested unary hom-functors (`nestedBroadcast`) are linked via
`tupleAxisEquiv` and `curryTensorEquiv`. Continuous-wire index naturality uniquely characterizes
broadcasting (`broadcast_unique_of_index_naturality`, `innerBroadcast_unique_of_index_naturality`,
`tupleBroadcast_unique_of_index_naturality`) and forces tuple-broadcasted morphisms to commute
with reindexing transformations `reindexNat r` (`continuousWire_naturality`,
`continuousWire_innerSegment_naturality`, `continuousWire_axisSegment_naturality`) as well as
arbitrary natural transformations `α : F ⟶ G` (`continuousWire_natTrans_naturality`).

## Main declarations

* `Papers.arxiv_2404_00249.TensorHom`, `Papers.arxiv_2404_00249.RealTensor`: tensor shapes as
  covariant hom-functor objects in `Type u` and real-valued tensors.
* `Papers.arxiv_2404_00249.unsqueezeIso`, `Papers.arxiv_2404_00249.unsqueezeLift`,
  `Papers.arxiv_2404_00249.unsqueeze_squeeze_roundtrip`: inserting and removing singleton axes via
  `Coyoneda.punitIso`.
* `Papers.arxiv_2404_00249.indexNat`, `Papers.arxiv_2404_00249.indexHomNat`,
  `Papers.arxiv_2404_00249.indexNatEquiv`: index projections as natural transformations and their
  Yoneda correspondence with elements of the index type.
* `Papers.arxiv_2404_00249.homToTensor_ext`, `Papers.arxiv_2404_00249.homToTensorEquiv`:
  projection universal property constructing and separating morphisms into `A ⟶ X`.
* `Papers.arxiv_2404_00249.broadcast`, `Papers.arxiv_2404_00249.tupleSegmentMap`,
  `Papers.arxiv_2404_00249.innerBroadcast`, `Papers.arxiv_2404_00249.tupleBroadcast`,
  `Papers.arxiv_2404_00249.axisSegmentBroadcast`, `Papers.arxiv_2404_00249.nestedBroadcast`:
  axis broadcasting, Cartesian tuple-segment inner broadcasting, and nested hom broadcasting.
* `Papers.arxiv_2404_00249.broadcast_comp_index`,
  `Papers.arxiv_2404_00249.innerBroadcast_comp_index`,
  `Papers.arxiv_2404_00249.tupleBroadcast_comp_index`,
  `Papers.arxiv_2404_00249.broadcast_unique_of_index_naturality`: index naturality along
  continuous wires and uniqueness of broadcasted maps.
* `Papers.arxiv_2404_00249.reindexNat`, `Papers.arxiv_2404_00249.reindexNatEquiv`,
  `Papers.arxiv_2404_00249.tensorReindex`, `Papers.arxiv_2404_00249.tensorReindex_comp_index`:
  tensor axis reindexing via Yoneda duality.
* `Papers.arxiv_2404_00249.continuousWire_naturality`,
  `Papers.arxiv_2404_00249.continuousWire_innerSegment_naturality`,
  `Papers.arxiv_2404_00249.continuousWire_axisSegment_naturality`,
  `Papers.arxiv_2404_00249.continuousWire_natTrans_naturality`: continuous-wire naturality
  theorems showing index naturality forces commutation with `reindexNat r` and arbitrary `α`.
* `Papers.arxiv_2404_00249.transposeMap`, `Papers.arxiv_2404_00249.affineStep`,
  `Papers.arxiv_2404_00249.sampleMatrix`, `Papers.arxiv_2404_00249.sampleBatch`: concrete
  non-degenerate matrix transposition and batched affine broadcasting instantiation.

## Source correspondence

* Section 5.1 ("The Form of Deep Learning Models", `fig:DL-form`): `TensorHom`, `RealTensor`,
  `unsqueezeIso`, `unsqueezeLift`, `unsqueeze_squeeze_roundtrip`.
* Section 5.2 ("Understanding Expressions with Indexes") and Appendix D (`fig:indexes1` and
  `fig:indexes2`): `hom_ext_index_coproj`, `homFromIndexEquiv`, `indexNat`, `indexHomNat`,
  `indexHomNat_comp_punitIso`, `indexNatEquiv`, `homToTensor_ext`, `homToTensorEquiv`.
* Section 5.3 ("Broadcasting", `fig:DL-broadcast`): `broadcast`, `tupleSegmentMap`,
  `innerBroadcast`, `prodHomEquiv`, `tupleBroadcast`, `tupleAxisEquiv`, `axisSegmentBroadcast`,
  `nestedBroadcast`, `curryTensorEquiv`, `broadcast_prod_comm`, `broadcast_comp_index`,
  `innerBroadcast_comp_index`, `tupleBroadcast_comp_index`,
  `broadcast_unique_of_index_naturality`.
* Section 5.4 ("Natural Transformations", `fig:DL-nat` and `fig:DL-cont`): `reindexNat`,
  `reindexNatEquiv`, `tensorReindex`, `tensorReindex_comp_index`, `continuousWire_naturality`,
  `continuousWire_innerSegment_naturality`, `continuousWire_axisSegment_naturality`,
  `continuousWire_natTrans_naturality`, `broadcast_reindexNat_naturality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00249

open CategoryTheory Opposite MonoidalCategory

universe u

/-! ### 1. The Form of Deep Learning Models (`TensorHom`, `RealTensor`, Unsqueezing) -/

section DeepLearningForm

/-- A tensor with index shape `A : Type u` and entry type `X : Type u`, represented as the
covariant hom-functor `coyoneda.obj (Opposite.op A)` evaluated at `X`. -/
abbrev TensorHom (A X : Type u) : Type u :=
  (coyoneda.obj (Opposite.op A)).obj X

/-- A real-valued tensor with index shape `A : Type`, represented as `TensorHom A ℝ`. -/
abbrev RealTensor (A : Type) : Type :=
  TensorHom A ℝ

/-- `TensorHom A X` is definitionally the morphism type `A ⟶ X` in `Type u`. -/
theorem tensorHom_eq (A X : Type u) :
    TensorHom A X = (A ⟶ X) := by
  rfl

/-- `RealTensor A` is definitionally the morphism type `A ⟶ ℝ` in `Type`. -/
theorem realTensor_eq (A : Type) :
    RealTensor A = (A ⟶ ℝ) := by
  rfl

/-- Unsqueeze isomorphism introducing a singleton axis `PUnit.{u + 1}` on any type `X : Type u`,
defined as the inverse of `CategoryTheory.Coyoneda.punitIso.app X`. -/
def unsqueezeIso (X : Type u) : X ≅ (PUnit.{u + 1} ⟶ X) :=
  (Coyoneda.punitIso.app X).symm

/-- Unfolds `unsqueezeIso X` to `(Coyoneda.punitIso.app X).symm`. -/
theorem unsqueezeIso_def (X : Type u) :
    unsqueezeIso X = (Coyoneda.punitIso.app X).symm := by
  rfl

@[simp, grind =]
theorem unsqueezeIso_hom_apply {X : Type u} (x : X) :
    (unsqueezeIso X).hom x = elementMor x := by
  apply ConcreteCategory.hom_ext
  intro u
  exact (elementMor_apply x u).symm

@[simp, grind =]
theorem unsqueezeIso_inv_apply {X : Type u} (φ : PUnit.{u + 1} ⟶ X) :
    (unsqueezeIso X).inv φ = evalElement φ := by
  rw [evalElement_def]
  rfl

/-- Unsqueezing followed by squeezing recovers the identity on `X`. -/
theorem unsqueezeIso_hom_comp_inv (X : Type u) :
    (unsqueezeIso X).hom ≫ (unsqueezeIso X).inv = 𝟙 X :=
  (unsqueezeIso X).hom_inv_id

/-- Squeezing followed by unsqueezing recovers the identity on `PUnit.{u + 1} ⟶ X`. -/
theorem unsqueezeIso_inv_comp_hom (X : Type u) :
    (unsqueezeIso X).inv ≫ (unsqueezeIso X).hom = 𝟙 (PUnit.{u + 1} ⟶ X) :=
  (unsqueezeIso X).inv_hom_id

/-- Lifts a morphism `f : X ⟶ Y` in `Type u` to act on singleton-axis tensors
`(PUnit.{u + 1} ⟶ X) ⟶ (PUnit.{u + 1} ⟶ Y)` via `(coyoneda.obj (Opposite.op PUnit.{u + 1})).map f`.
-/
def unsqueezeLift {X Y : Type u} (f : X ⟶ Y) :
    (PUnit.{u + 1} ⟶ X) ⟶ (PUnit.{u + 1} ⟶ Y) :=
  (coyoneda.obj (Opposite.op PUnit.{u + 1})).map f

/-- Unfolds `unsqueezeLift f` to the covariant hom-functor action on `f`. -/
theorem unsqueezeLift_def {X Y : Type u} (f : X ⟶ Y) :
    unsqueezeLift f = (coyoneda.obj (Opposite.op PUnit.{u + 1})).map f := by
  rfl

@[simp, grind =]
theorem unsqueezeLift_apply {X Y : Type u} (f : X ⟶ Y) (φ : PUnit.{u + 1} ⟶ X) :
    unsqueezeLift f φ = φ ≫ f := by
  rfl

@[simp, grind =]
theorem unsqueezeLift_id (X : Type u) :
    unsqueezeLift (𝟙 X) = 𝟙 (PUnit.{u + 1} ⟶ X) := by
  ext φ ⟨⟩
  rfl

@[simp, grind =]
theorem unsqueezeLift_comp {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    unsqueezeLift (f ≫ g) = unsqueezeLift f ≫ unsqueezeLift g := by
  ext φ ⟨⟩
  rfl

/-- `unsqueezeLift f` equals conjugating `f` by squeezing on the input and unsqueezing on the
output. -/
theorem unsqueezeLift_eq_conj {X Y : Type u} (f : X ⟶ Y) :
    unsqueezeLift f = (unsqueezeIso X).inv ≫ f ≫ (unsqueezeIso Y).hom := by
  ext φ ⟨⟩
  rfl

/-- Unsqueezing, applying `unsqueezeLift f`, and squeezing back recovers `f`. -/
theorem unsqueeze_squeeze_roundtrip {X Y : Type u} (f : X ⟶ Y) :
    (unsqueezeIso X).hom ≫ unsqueezeLift f ≫ (unsqueezeIso Y).inv = f := by
  ext x
  rfl

/-- Conjugating any morphism `g : (PUnit.{u + 1} ⟶ X) ⟶ (PUnit.{u + 1} ⟶ Y)` to `X ⟶ Y` and
lifting back via `unsqueezeLift` recovers `g`. -/
theorem squeeze_unsqueeze_roundtrip {X Y : Type u}
    (g : (PUnit.{u + 1} ⟶ X) ⟶ (PUnit.{u + 1} ⟶ Y)) :
    unsqueezeLift (((unsqueezeIso X).hom : X ⟶ (PUnit.{u + 1} ⟶ X)) ≫
      g ≫ ((unsqueezeIso Y).inv : (PUnit.{u + 1} ⟶ Y) ⟶ Y)) = g := by
  ext φ ⟨⟩
  have hφ : (↾fun (_ : PUnit.{u + 1}) ↦ φ PUnit.unit) = φ := by
    ext ⟨⟩
    rfl
  change g (↾fun (_ : PUnit.{u + 1}) ↦ φ PUnit.unit) PUnit.unit = g φ PUnit.unit
  rw [hφ]

end DeepLearningForm

/-! ### 2. Indexes as Natural Transformations and Projections -/

section Indexes

/-- Coprojection extensionality in `Type u`: two morphisms `f g : A ⟶ X` are equal if and only if
they agree after pre-composing with every index element `elementMor i : PUnit.{u + 1} ⟶ A`. -/
theorem hom_ext_index_coproj {A X : Type u} {f g : A ⟶ X} :
    f = g ↔ ∀ i : A, elementMor i ≫ f = elementMor i ≫ g := by
  rw [hom_ext_elements]
  constructor
  · intro h i
    exact h (elementMor i)
  · intro h φ
    rw [← elementMor_evalElement φ]
    exact h (evalElement φ)

/-- Coprojection universal property in `Type u`: morphisms `A ⟶ X` stand in bijection with
families of output element morphisms `A → (PUnit.{u + 1} ⟶ X)`, built from `homEquivElementMap`
and `elementEquiv`. -/
def homFromIndexEquiv (A X : Type u) : (A ⟶ X) ≃ (A → (PUnit.{u + 1} ⟶ X)) :=
  (homEquivElementMap A X).trans (Equiv.piCongrLeft' (fun _ ↦ PUnit.{u + 1} ⟶ X) (elementEquiv A))

@[simp, grind =]
theorem homFromIndexEquiv_apply (A X : Type u) (f : A ⟶ X) (i : A) :
    homFromIndexEquiv A X f i = elementMor (f i) := by
  change homEquivElementMap A X f ((elementEquiv A).symm i) = elementMor (f i)
  simp

/-- Composition characterization of `homFromIndexEquiv`. -/
theorem homFromIndexEquiv_apply_eq_comp (A X : Type u) (f : A ⟶ X) (i : A) :
    homFromIndexEquiv A X f i = elementMor i ≫ f := by
  simp

/-- Inverse property of `homFromIndexEquiv`: pre-composing `(homFromIndexEquiv A X).symm F`
with `elementMor i` recovers `F i`. -/
theorem homFromIndexEquiv_symm_comp (A X : Type u) (F : A → (PUnit.{u + 1} ⟶ X)) (i : A) :
    elementMor i ≫ (homFromIndexEquiv A X).symm F = F i := by
  have h := congr_fun ((homFromIndexEquiv A X).apply_symm_apply F) i
  simpa using h

/-- An index `i : A` viewed as a natural transformation `coyoneda.obj (Opposite.op A) ⟶ 𝟭 (Type u)`
evaluating each tensor `t : A ⟶ X` at `i`. -/
def indexNat {A : Type u} (i : A) : coyoneda.obj (Opposite.op A) ⟶ 𝟭 (Type u) where
  app X := ↾fun (t : A ⟶ X) ↦ t i
  naturality {X Y} f := by
    ext t
    rfl

/-- Component of `indexNat i` at an object `X : Type u`. -/
theorem indexNat_app {A : Type u} (i : A) (X : Type u) :
    (indexNat i).app X = ↾fun (t : A ⟶ X) ↦ t i := by
  rfl

@[simp, grind =]
theorem indexNat_app_apply {A X : Type u} (i : A) (t : A ⟶ X) :
    dsimp% (indexNat i).app X t = t i := by
  rfl

/-- `indexNat i` coincides with `yonedaStar A (𝟭 (Type u)) i`. -/
theorem indexNat_eq_yonedaStar {A : Type u} (i : A) :
    indexNat i = yonedaStar A (𝟭 (Type u)) i := by
  refine NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun (t : A ⟶ X) ↦ ?_)
  change t i = (yonedaStar A (𝟭 (Type u)) i).app X t
  rw [yonedaStar_app_apply]
  rfl

/-- An index `i : A` represented as a natural transformation into the singleton hom-functor
`coyoneda.obj (Opposite.op PUnit.{u + 1})` via `coyoneda.map (elementMor i).op`. -/
def indexHomNat {A : Type u} (i : A) :
    coyoneda.obj (Opposite.op A) ⟶ coyoneda.obj (Opposite.op PUnit.{u + 1}) :=
  coyoneda.map (elementMor i).op

/-- Unfolds `indexHomNat i` to `coyoneda.map (elementMor i).op`. -/
theorem indexHomNat_def {A : Type u} (i : A) :
    indexHomNat i = coyoneda.map (elementMor i).op := by
  rfl

@[simp, grind =]
theorem indexHomNat_app_apply {A X : Type u} (i : A) (t : A ⟶ X) :
    dsimp% (indexHomNat i).app X t = elementMor (t i) := by
  ext ⟨⟩
  simp [indexHomNat_def]

/-- Post-composing `indexHomNat i` with `CategoryTheory.Coyoneda.punitIso.hom` recovers
`indexNat i`. -/
theorem indexHomNat_comp_punitIso {A : Type u} (i : A) :
    indexHomNat i ≫ Coyoneda.punitIso.hom = indexNat i := by
  refine NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun (t : A ⟶ X) ↦ ?_)
  change Coyoneda.punitIso.hom.app X ((indexHomNat i).app X t) = t i
  rw [indexHomNat_app_apply]
  exact elementMor_apply (t i) PUnit.unit

/-- Post-composing `indexNat i` with `CategoryTheory.Coyoneda.punitIso.inv` recovers
`indexHomNat i`. -/
theorem indexNat_comp_punitIso_inv {A : Type u} (i : A) :
    indexNat i ≫ Coyoneda.punitIso.inv = indexHomNat i := by
  rw [← indexHomNat_comp_punitIso, Category.assoc, Coyoneda.punitIso.hom_inv_id, Category.comp_id]

/-- Component compatibility at `X : Type u` between `(indexHomNat i).app X` and `(indexNat i).app X`
via `(unsqueezeIso X).inv`. -/
theorem indexHomNat_app_comp_squeeze {A X : Type u} (i : A) :
    (indexHomNat i).app X ≫ (unsqueezeIso X).inv = (indexNat i).app X := by
  ext t
  simp

/-- Bijection between elements `i : A` and natural transformations
`coyoneda.obj (Opposite.op A) ⟶ 𝟭 (Type u)`, defined from `yonedaBijection`. -/
def indexNatEquiv (A : Type u) :
    A ≃ (coyoneda.obj (Opposite.op A) ⟶ 𝟭 (Type u)) :=
  (yonedaBijection A (𝟭 (Type u))).symm

@[simp, grind =]
theorem indexNatEquiv_apply (A : Type u) (i : A) :
    indexNatEquiv A i = indexNat i := by
  rw [indexNatEquiv, yonedaBijection_symm_apply, ← indexNat_eq_yonedaStar]

@[simp, grind =]
theorem indexNatEquiv_symm_apply (A : Type u)
    (η : coyoneda.obj (Opposite.op A) ⟶ 𝟭 (Type u)) :
    (indexNatEquiv A).symm η = η.app A (𝟙 A) := by
  change yonedaBijection A (𝟭 (Type u)) η = η.app A (𝟙 A)
  rw [yonedaBijection_apply, yonedaDagger_def]

/-- Applying the diagrammatic Yoneda jumping equivalence `yonedaJumpEquiv` to `indexNat i`
recovers the element morphism `elementMor i : PUnit.{u + 1} ⟶ A`. -/
theorem yonedaJumpEquiv_indexNat {A : Type u} (i : A) :
    yonedaJumpEquiv A (𝟭 (Type u)) (indexNat i) = elementMor i := by
  rw [indexNat_eq_yonedaStar, yonedaJumpEquiv_apply, yonedaDagger_yonedaStar]

/-- Promoting `elementMor i : PUnit.{u + 1} ⟶ A` along `(yonedaJumpEquiv A (𝟭 (Type u))).symm`
yields `indexNat i`. -/
theorem yonedaJumpEquiv_symm_elementMor {A : Type u} (i : A) :
    (yonedaJumpEquiv A (𝟭 (Type u))).symm (elementMor i) = indexNat i := by
  rw [yonedaJumpEquiv_symm_apply, evalElement_elementMor, ← indexNat_eq_yonedaStar]

/-- Projection extensionality for morphisms into tensor spaces `A ⟶ X`: two morphisms
`f g : B ⟶ (A ⟶ X)` are equal if and only if they agree after post-composing with every index
projection `(indexNat i).app X`. -/
theorem homToTensor_ext {B A X : Type u} {f g : B ⟶ (A ⟶ X)} :
    f = g ↔ ∀ i : A, f ≫ (indexNat i).app X = g ≫ (indexNat i).app X := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    ext b i
    exact ConcreteCategory.congr_hom (h i) b

/-- Variant of `homToTensor_ext` stated using the singleton-hom index projections `indexHomNat i`.
-/
theorem homToTensor_ext_indexHomNat {B A X : Type u} {f g : B ⟶ (A ⟶ X)} :
    f = g ↔ ∀ i : A, f ≫ (indexHomNat i).app X = g ≫ (indexHomNat i).app X := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    rw [homToTensor_ext]
    intro i
    rw [← indexHomNat_app_comp_squeeze, ← Category.assoc, ← Category.assoc, h i]

/-- Projection universal property for tensor spaces: morphisms `B ⟶ (A ⟶ X)` stand in bijection
with `A`-indexed families of morphisms `B ⟶ X`, obtained by post-composition with
`(indexNat i).app X`. -/
def homToTensorEquiv (B A X : Type u) : (B ⟶ (A ⟶ X)) ≃ (A → (B ⟶ X)) where
  toFun f i := f ≫ (indexNat i).app X
  invFun F := ↾fun b ↦ ↾fun i ↦ F i b
  left_inv f := by
    ext b i
    rfl
  right_inv F := by
    funext i
    ext b
    rfl

@[simp, grind =]
theorem homToTensorEquiv_apply {B A X : Type u} (f : B ⟶ (A ⟶ X)) (i : A) :
    homToTensorEquiv B A X f i = f ≫ (indexNat i).app X := by
  rfl

@[simp, grind =]
theorem homToTensorEquiv_symm_apply_apply {B A X : Type u} (F : A → (B ⟶ X)) (b : B) (i : A) :
    ((homToTensorEquiv B A X).symm F b) i = F i b := by
  rfl

@[simp, grind =]
theorem homToTensorEquiv_symm_comp_index {B A X : Type u} (F : A → (B ⟶ X)) (i : A) :
    (homToTensorEquiv B A X).symm F ≫ (indexNat i).app X = F i := by
  ext b
  rfl

/-- Any morphism `f : B ⟶ (A ⟶ X)` whose post-compositions with `(indexNat i).app X` match a
given family `F : A → (B ⟶ X)` equals `(homToTensorEquiv B A X).symm F`. -/
theorem homToTensor_unique {B A X : Type u} (F : A → (B ⟶ X)) (f : B ⟶ (A ⟶ X))
    (hf : ∀ i : A, f ≫ (indexNat i).app X = F i) :
    f = (homToTensorEquiv B A X).symm F := by
  rw [homToTensor_ext]
  intro i
  rw [hf i, homToTensorEquiv_symm_comp_index]

end Indexes

/-! ### 3. Broadcasting, Inner Broadcasting, and Continuous-Wire Index Naturality -/

section Broadcasting

/-- Broadcasting a morphism `f : X ⟶ Y` along an axis `A : Type u` via the covariant hom-functor
`(coyoneda.obj (Opposite.op A)).map f`. -/
def broadcast (A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    (A ⟶ X) ⟶ (A ⟶ Y) :=
  (coyoneda.obj (Opposite.op A)).map f

/-- Unfolds `broadcast A f` to `(coyoneda.obj (Opposite.op A)).map f`. -/
theorem broadcast_def (A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    broadcast A f = (coyoneda.obj (Opposite.op A)).map f := by
  rfl

@[simp, grind =]
theorem broadcast_apply (A : Type u) {X Y : Type u} (f : X ⟶ Y) (t : A ⟶ X) :
    broadcast A f t = t ≫ f := by
  rfl

/-- Coordinatewise evaluation of `broadcast A f` on a tensor `t : A ⟶ X`. -/
theorem broadcast_eval (A : Type u) {X Y : Type u} (f : X ⟶ Y) (t : A ⟶ X) (i : A) :
    broadcast A f t i = f (t i) := by
  rfl

/-- Broadcasting the identity morphism along `A` yields the identity on `A ⟶ X`. -/
@[simp, grind =]
theorem broadcast_id (A X : Type u) :
    broadcast A (𝟙 X) = 𝟙 (A ⟶ X) := by
  ext t i
  rfl

/-- Broadcasting distributes functorially over morphism composition in `Type u`. -/
@[simp, grind =]
theorem broadcast_comp (A : Type u) {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    broadcast A (f ≫ g) = broadcast A f ≫ broadcast A g := by
  ext t i
  rfl

/-- Applies a morphism `f : X ⟶ Y` within the middle segment of a Cartesian tuple `L × X × R`,
holding the outer tuple wires `L` and `R` at the identity. -/
def tupleSegmentMap (L R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    (L × X × R) ⟶ (L × Y × R) :=
  ↾fun p ↦ (p.1, f p.2.1, p.2.2)

/-- Unfolds `tupleSegmentMap L R f` to coordinatewise action on the middle tuple segment. -/
theorem tupleSegmentMap_def (L R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    tupleSegmentMap L R f = ↾fun p : L × X × R ↦ (p.1, f p.2.1, p.2.2) := by
  rfl

@[simp, grind =]
theorem tupleSegmentMap_apply (L R : Type u) {X Y : Type u} (f : X ⟶ Y) (l : L) (x : X) (r : R) :
    tupleSegmentMap L R f (l, x, r) = (l, f x, r) := by
  rfl

/-- `tupleSegmentMap` agrees with the Cartesian monoidal tensor `𝟙 L ⊗ₘ f ⊗ₘ 𝟙 R` in `Type u`. -/
theorem tupleSegmentMap_eq_tensorHom (L R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    tupleSegmentMap L R f = 𝟙 L ⊗ₘ (f ⊗ₘ 𝟙 R) := by
  rfl

@[simp, grind =]
theorem tupleSegmentMap_id (L R X : Type u) :
    tupleSegmentMap L R (𝟙 X) = 𝟙 (L × X × R) := by
  ext ⟨l, x, r⟩
  · rfl
  · rfl
  · rfl

@[simp, grind =]
theorem tupleSegmentMap_comp (L R : Type u) {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    tupleSegmentMap L R (f ≫ g) = tupleSegmentMap L R f ≫ tupleSegmentMap L R g := by
  ext ⟨l, x, r⟩
  · rfl
  · rfl
  · rfl

/-- Inner broadcasting of `f : X ⟶ Y` along an axis `B : Type u` within the middle segment of a
Cartesian tuple `L × (B ⟶ X) × R`. -/
def innerBroadcast (L B R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    (L × (B ⟶ X) × R) ⟶ (L × (B ⟶ Y) × R) :=
  tupleSegmentMap L R (broadcast B f)

/-- Unfolds `innerBroadcast L B R f` to `tupleSegmentMap L R (broadcast B f)`. -/
theorem innerBroadcast_def (L B R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    innerBroadcast L B R f = tupleSegmentMap L R (broadcast B f) := by
  rfl

@[simp, grind =]
theorem innerBroadcast_apply (L B R : Type u) {X Y : Type u} (f : X ⟶ Y)
    (l : L) (t : B ⟶ X) (r : R) :
    innerBroadcast L B R f (l, t, r) = (l, broadcast B f t, r) := by
  rfl

/-- Coordinatewise evaluation of `innerBroadcast L B R f` on the middle broadcasted segment at
`k : B`. -/
theorem innerBroadcast_eval (L B R : Type u) {X Y : Type u} (f : X ⟶ Y)
    (l : L) (t : B ⟶ X) (r : R) (k : B) :
    (innerBroadcast L B R f (l, t, r)).2.1 k = f (t k) := by
  rfl

/-- `innerBroadcast` agrees with the Cartesian monoidal tensor `𝟙 L ⊗ₘ (broadcast B f ⊗ₘ 𝟙 R)` in
`Type u`. -/
theorem innerBroadcast_eq_tensorHom (L B R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    innerBroadcast L B R f = 𝟙 L ⊗ₘ (broadcast B f ⊗ₘ 𝟙 R) := by
  rfl

/-- Inner broadcasting of the identity morphism yields the identity on `L × (B ⟶ X) × R`. -/
@[simp, grind =]
theorem innerBroadcast_id (L B R X : Type u) :
    innerBroadcast L B R (𝟙 X) = 𝟙 (L × (B ⟶ X) × R) := by
  ext ⟨l, t, r⟩
  · rfl
  · rfl
  · rfl

/-- Inner broadcasting within a Cartesian tuple segment preserves composition of morphisms in
`Type u`. -/
@[simp, grind =]
theorem innerBroadcast_comp (L B R : Type u) {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    innerBroadcast L B R (f ≫ g) = innerBroadcast L B R f ≫ innerBroadcast L B R g := by
  ext ⟨l, t, r⟩
  · rfl
  · rfl
  · rfl

/-- Product-hom equivalence splitting a `B`-indexed tuple tensor `B ⟶ (L × X × R)` into a
Cartesian tuple of tensors `(B ⟶ L) × (B ⟶ X) × (B ⟶ R)`. -/
def prodHomEquiv (B L X R : Type u) :
    (B ⟶ (L × X × R)) ≃ ((B ⟶ L) × (B ⟶ X) × (B ⟶ R)) where
  toFun t := (↾fun b ↦ (t b).1, ↾fun b ↦ (t b).2.1, ↾fun b ↦ (t b).2.2)
  invFun p := ↾fun b ↦ (p.1 b, p.2.1 b, p.2.2 b)
  left_inv t := by
    ext b
    · rfl
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨tL, tX, tR⟩
    rfl

@[simp, grind =]
theorem prodHomEquiv_apply (B L X R : Type u) (t : B ⟶ (L × X × R)) :
    prodHomEquiv B L X R t = (↾fun b ↦ (t b).1, ↾fun b ↦ (t b).2.1, ↾fun b ↦ (t b).2.2) := by
  rfl

@[simp, grind =]
theorem prodHomEquiv_symm_apply (B L X R : Type u) (p : (B ⟶ L) × (B ⟶ X) × (B ⟶ R)) (b : B) :
    (prodHomEquiv B L X R).symm p b = (p.1 b, p.2.1 b, p.2.2 b) := by
  rfl

/-- Broadcasting a tuple-segment morphism `tupleSegmentMap L R f` across an axis `B : Type u`. -/
def tupleBroadcast (B L R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    (B ⟶ (L × X × R)) ⟶ (B ⟶ (L × Y × R)) :=
  broadcast B (tupleSegmentMap L R f)

/-- Unfolds `tupleBroadcast B L R f` to `broadcast B (tupleSegmentMap L R f)`. -/
theorem tupleBroadcast_def (B L R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    tupleBroadcast B L R f = broadcast B (tupleSegmentMap L R f) := by
  rfl

@[simp, grind =]
theorem tupleBroadcast_apply (B L R : Type u) {X Y : Type u} (f : X ⟶ Y)
    (t : B ⟶ (L × X × R)) (b : B) :
    tupleBroadcast B L R f t b = ((t b).1, f (t b).2.1, (t b).2.2) := by
  rfl

@[simp, grind =]
theorem tupleBroadcast_id (B L R X : Type u) :
    tupleBroadcast B L R (𝟙 X) = 𝟙 (B ⟶ (L × X × R)) := by
  ext t b
  · rfl
  · rfl
  · rfl

@[simp, grind =]
theorem tupleBroadcast_comp (B L R : Type u) {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    tupleBroadcast B L R (f ≫ g) = tupleBroadcast B L R f ≫ tupleBroadcast B L R g := by
  ext t b
  · rfl
  · rfl
  · rfl

/-- Splitting a `B`-indexed tuple via `prodHomEquiv` intertwines `tupleBroadcast B L R f` with
`innerBroadcast (B ⟶ L) B (B ⟶ R) f`. -/
theorem tupleBroadcast_comm_innerBroadcast (B L R : Type u) {X Y : Type u} (f : X ⟶ Y)
    (t : B ⟶ (L × X × R)) :
    prodHomEquiv B L Y R (tupleBroadcast B L R f t) =
      innerBroadcast (B ⟶ L) B (B ⟶ R) f (prodHomEquiv B L X R t) := by
  rfl

/-- Splitting equivalence identifying tensors indexed by a Cartesian axis tuple `L × A × R` with
outer-indexed families `(L × R) ⟶ (A ⟶ X)` over the inner axis segment `A`. -/
def tupleAxisEquiv (L A R X : Type u) :
    ((L × A × R) ⟶ X) ≃ ((L × R) ⟶ (A ⟶ X)) where
  toFun t := ↾fun lr ↦ ↾fun a ↦ t (lr.1, a, lr.2)
  invFun t := ↾fun lar ↦ t (lar.1, lar.2.2) lar.2.1
  left_inv t := by
    ext ⟨l, a, r⟩
    rfl
  right_inv t := by
    ext ⟨l, r⟩ a
    rfl

@[simp, grind =]
theorem tupleAxisEquiv_apply (L A R X : Type u) (t : (L × A × R) ⟶ X) (l : L) (a : A) (r : R) :
    tupleAxisEquiv L A R X t (l, r) a = t (l, a, r) := by
  rfl

@[simp, grind =]
theorem tupleAxisEquiv_symm_apply (L A R X : Type u) (t : (L × R) ⟶ (A ⟶ X))
    (l : L) (a : A) (r : R) :
    (tupleAxisEquiv L A R X).symm t (l, a, r) = t (l, r) a := by
  rfl

/-- Applying a morphism `g : (A₁ ⟶ X) ⟶ (A₂ ⟶ Y)` within the inner axis segment `A₁` of a
Cartesian axis tuple `L × A₁ × R`. -/
def axisSegmentBroadcast (L : Type u) {A₁ A₂ : Type u} (R : Type u) {X Y : Type u}
    (g : (A₁ ⟶ X) ⟶ (A₂ ⟶ Y)) :
    ((L × A₁ × R) ⟶ X) ⟶ ((L × A₂ × R) ⟶ Y) :=
  ↾(tupleAxisEquiv L A₁ R X) ≫ broadcast (L × R) g ≫ ↾(tupleAxisEquiv L A₂ R Y).symm

/-- Coordinatewise evaluation of `axisSegmentBroadcast L R g` on a Cartesian axis tuple. -/
@[simp, grind =]
theorem axisSegmentBroadcast_apply (L : Type u) {A₁ A₂ : Type u} (R : Type u) {X Y : Type u}
    (g : (A₁ ⟶ X) ⟶ (A₂ ⟶ Y)) (t : (L × A₁ × R) ⟶ X) (l : L) (a : A₂) (r : R) :
    axisSegmentBroadcast L R g t (l, a, r) = g (↾fun a' ↦ t (l, a', r)) a := by
  rfl

/-- Applying `broadcast A f` inside the `A`-segment of `L × A × R` coincides with broadcasting `f`
over the full Cartesian tuple `L × A × R`. -/
theorem axisSegmentBroadcast_broadcast (L A R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    axisSegmentBroadcast L R (broadcast A f) = broadcast (L × A × R) f := by
  ext t ⟨l, a, r⟩
  rfl

/-- Nested unary hom-functor broadcasting of `f : X ⟶ Y` across an outer axis `B` and an inner
axis `A`, defined as `broadcast B (broadcast A f)`. -/
def nestedBroadcast (B A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    (B ⟶ (A ⟶ X)) ⟶ (B ⟶ (A ⟶ Y)) :=
  broadcast B (broadcast A f)

/-- Unfolds `nestedBroadcast B A f` to `broadcast B (broadcast A f)`. -/
theorem nestedBroadcast_def (B A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    nestedBroadcast B A f = broadcast B (broadcast A f) := by
  rfl

@[simp, grind =]
theorem nestedBroadcast_apply (B A : Type u) {X Y : Type u} (f : X ⟶ Y)
    (t : B ⟶ (A ⟶ X)) :
    nestedBroadcast B A f t = t ≫ broadcast A f := by
  rfl

/-- Coordinatewise evaluation of `nestedBroadcast B A f` at `(j, i)`. -/
theorem nestedBroadcast_eval (B A : Type u) {X Y : Type u} (f : X ⟶ Y)
    (t : B ⟶ (A ⟶ X)) (j : B) (i : A) :
    nestedBroadcast B A f t j i = f (t j i) := by
  rfl

@[simp, grind =]
theorem nestedBroadcast_id (B A X : Type u) :
    nestedBroadcast B A (𝟙 X) = 𝟙 (B ⟶ (A ⟶ X)) := by
  ext t j i
  rfl

@[simp, grind =]
theorem nestedBroadcast_comp (B A : Type u) {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    nestedBroadcast B A (f ≫ g) = nestedBroadcast B A f ≫ nestedBroadcast B A g := by
  ext t j i
  rfl

/-- Currying equivalence identifying tensors indexed by a product axis `B × A` with nested
tensors `B ⟶ (A ⟶ X)`. -/
def curryTensorEquiv (B A X : Type u) : ((B × A) ⟶ X) ≃ (B ⟶ (A ⟶ X)) where
  toFun t := ↾fun b ↦ ↾fun a ↦ t (b, a)
  invFun t := ↾fun p ↦ t p.1 p.2
  left_inv t := by
    ext ⟨b, a⟩
    rfl
  right_inv t := by
    ext b a
    rfl

@[simp, grind =]
theorem curryTensorEquiv_apply (B A X : Type u) (t : (B × A) ⟶ X) (b : B) (a : A) :
    curryTensorEquiv B A X t b a = t (b, a) := by
  rfl

@[simp, grind =]
theorem curryTensorEquiv_symm_apply (B A X : Type u) (t : B ⟶ (A ⟶ X)) (p : B × A) :
    (curryTensorEquiv B A X).symm t p = t p.1 p.2 := by
  rfl

/-- Currying intertwines product-axis broadcasting `broadcast (B × A) f` with
`nestedBroadcast B A f`. -/
theorem broadcast_prod_comm (B A : Type u) {X Y : Type u} (f : X ⟶ Y) (t : (B × A) ⟶ X) :
    curryTensorEquiv B A Y (broadcast (B × A) f t) =
      nestedBroadcast B A f (curryTensorEquiv B A X t) := by
  ext b a
  rfl

/-- Morphism-level intertwining between `broadcast (B × A) f` and `nestedBroadcast B A f` via
`curryTensorEquiv`. -/
theorem broadcast_prod_comm_hom (B A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    broadcast (B × A) f ≫ ↾(curryTensorEquiv B A Y) =
      ↾(curryTensorEquiv B A X) ≫ nestedBroadcast B A f := by
  ext t b a
  rfl

/-- Uncurrying variant of `broadcast_prod_comm` intertwining `nestedBroadcast B A f` with
`broadcast (B × A) f`. -/
theorem broadcast_prod_comm_symm (B A : Type u) {X Y : Type u} (f : X ⟶ Y) (t : B ⟶ (A ⟶ X)) :
    (curryTensorEquiv B A Y).symm (nestedBroadcast B A f t) =
      broadcast (B × A) f ((curryTensorEquiv B A X).symm t) := by
  ext ⟨b, a⟩
  rfl

/-- Compatibility of `broadcast_prod_comm` with the Cartesian monoidal tensor `B ⊗ A` in `Type u`.
-/
theorem broadcast_tensorObj_comm (B A : Type u) {X Y : Type u} (f : X ⟶ Y) (t : (B ⊗ A) ⟶ X) :
    curryTensorEquiv B A Y (broadcast (B ⊗ A) f t) =
      nestedBroadcast B A f (curryTensorEquiv B A X t) :=
  broadcast_prod_comm B A f t

/-- Continuous-wire index naturality for `broadcast`: evaluating after broadcasting along `A` equals
evaluating first and then applying `f`. -/
theorem broadcast_comp_index (A : Type u) {X Y : Type u} (f : X ⟶ Y) (i : A) :
    broadcast A f ≫ (indexNat i).app Y = (indexNat i).app X ≫ f :=
  (indexNat i).naturality f

/-- Singleton-hom variant of `broadcast_comp_index` using `indexHomNat` and `unsqueezeLift`. -/
theorem broadcast_comp_indexHom (A : Type u) {X Y : Type u} (f : X ⟶ Y) (i : A) :
    broadcast A f ≫ (indexHomNat i).app Y = (indexHomNat i).app X ≫ unsqueezeLift f :=
  (indexHomNat i).naturality f

/-- Segment index projection testing the middle `B`-indexed wire of a Cartesian tuple
`L × (B ⟶ X) × R` at `k : B`. -/
def innerIndexProj (L R : Type u) {B : Type u} (k : B) (X : Type u) :
    (L × (B ⟶ X) × R) ⟶ (L × X × R) :=
  tupleSegmentMap L R ((indexNat k).app X)

@[simp, grind =]
theorem innerIndexProj_apply (L R : Type u) {B : Type u} (k : B) (X : Type u)
    (l : L) (t : B ⟶ X) (r : R) :
    innerIndexProj L R k X (l, t, r) = (l, t k, r) := by
  rfl

/-- Continuous-wire index naturality for `innerBroadcast`: testing the middle tuple segment at
`k : B` after `innerBroadcast L B R f` equals testing first and applying `tupleSegmentMap L R f`. -/
theorem innerBroadcast_comp_index (L B R : Type u) {X Y : Type u} (f : X ⟶ Y) (k : B) :
    innerBroadcast L B R f ≫ innerIndexProj L R k Y =
      innerIndexProj L R k X ≫ tupleSegmentMap L R f := by
  ext ⟨l, t, r⟩
  · rfl
  · rfl
  · rfl

/-- Continuous-wire index naturality for `tupleBroadcast`: testing at `k : B` after
`tupleBroadcast B L R f` equals testing first and applying `tupleSegmentMap L R f`. -/
theorem tupleBroadcast_comp_index (B L R : Type u) {X Y : Type u} (f : X ⟶ Y) (k : B) :
    tupleBroadcast B L R f ≫ (indexNat k).app (L × Y × R) =
      (indexNat k).app (L × X × R) ≫ tupleSegmentMap L R f :=
  broadcast_comp_index B (tupleSegmentMap L R f) k

/-- Continuous-wire index naturality for `nestedBroadcast`: sliding outer index `j : B` and inner
index `i : A` past `nestedBroadcast B A f` recovers post-composition with `f`. -/
theorem nestedBroadcast_comp_index (B A : Type u) {X Y : Type u} (f : X ⟶ Y) (j : B) (i : A) :
    nestedBroadcast B A f ≫ (indexNat j).app (A ⟶ Y) ≫ (indexNat i).app Y =
      (indexNat j).app (A ⟶ X) ≫ (indexNat i).app X ≫ f := by
  calc nestedBroadcast B A f ≫ (indexNat j).app (A ⟶ Y) ≫ (indexNat i).app Y
      = (broadcast B (broadcast A f) ≫ (indexNat j).app (A ⟶ Y)) ≫ (indexNat i).app Y := by
          rw [nestedBroadcast_def, Category.assoc]
    _ = ((indexNat j).app (A ⟶ X) ≫ broadcast A f) ≫ (indexNat i).app Y := by
          rw [broadcast_comp_index]
    _ = (indexNat j).app (A ⟶ X) ≫ (broadcast A f ≫ (indexNat i).app Y) := by
          rw [Category.assoc]
    _ = (indexNat j).app (A ⟶ X) ≫ (indexNat i).app X ≫ f := by
          rw [broadcast_comp_index]

/-- Uniqueness of `broadcast A f`: it is the sole morphism `(A ⟶ X) ⟶ (A ⟶ Y)` commuting with
all index projections `(indexNat i).app`. -/
theorem broadcast_unique_of_index_naturality (A : Type u) {X Y : Type u} (f : X ⟶ Y)
    (m : (A ⟶ X) ⟶ (A ⟶ Y))
    (hm : ∀ i : A, m ≫ (indexNat i).app Y = (indexNat i).app X ≫ f) :
    m = broadcast A f := by
  rw [homToTensor_ext]
  intro i
  rw [hm i, broadcast_comp_index]

/-- Uniqueness of `tupleBroadcast B L R f`: it is the sole morphism
`(B ⟶ (L × X × R)) ⟶ (B ⟶ (L × Y × R))` commuting with all index projections `(indexNat k).app`.
-/
theorem tupleBroadcast_unique_of_index_naturality (B L R : Type u) {X Y : Type u} (f : X ⟶ Y)
    (m : (B ⟶ (L × X × R)) ⟶ (B ⟶ (L × Y × R)))
    (hm : ∀ k : B,
      m ≫ (indexNat k).app (L × Y × R) =
        (indexNat k).app (L × X × R) ≫ tupleSegmentMap L R f) :
    m = tupleBroadcast B L R f :=
  broadcast_unique_of_index_naturality B (tupleSegmentMap L R f) m hm

/-- Uniqueness of `innerBroadcast L B R f` when `B` is nonempty: commuting with all segment index
projections `innerIndexProj L R k` uniquely determines `m` (including the flanking `L` and `R`
tuple wires). -/
theorem innerBroadcast_unique_of_index_naturality (L B R : Type u) [Nonempty B]
    {X Y : Type u} (f : X ⟶ Y)
    (m : (L × (B ⟶ X) × R) ⟶ (L × (B ⟶ Y) × R))
    (hm : ∀ k : B,
      m ≫ innerIndexProj L R k Y = innerIndexProj L R k X ≫ tupleSegmentMap L R f) :
    m = innerBroadcast L B R f := by
  refine ConcreteCategory.hom_ext _ _ fun ⟨l, t, r⟩ ↦
    Prod.ext ?_ (Prod.ext (ConcreteCategory.hom_ext _ _ fun k ↦ ?_) ?_)
  · exact Nonempty.elim ‹Nonempty B› fun k₀ ↦
      congr_arg (fun p : L × Y × R ↦ p.1) (congr_arg (fun φ ↦ φ (l, t, r)) (hm k₀))
  · exact congr_arg (fun p : L × Y × R ↦ p.2.1) (congr_arg (fun φ ↦ φ (l, t, r)) (hm k))
  · exact Nonempty.elim ‹Nonempty B› fun k₀ ↦
      congr_arg (fun p : L × Y × R ↦ p.2.2) (congr_arg (fun φ ↦ φ (l, t, r)) (hm k₀))

/-- Uniqueness of `innerBroadcast L B R f` for arbitrary (possibly empty) `B` when `m` preserves
the outer tuple wires `L` and `R` and satisfies segment index naturality. -/
theorem innerBroadcast_unique_of_index_naturality_pres (L B R : Type u)
    {X Y : Type u} (f : X ⟶ Y)
    (m : (L × (B ⟶ X) × R) ⟶ (L × (B ⟶ Y) × R))
    (hmL : ∀ l t r, (m (l, t, r)).1 = l)
    (hmR : ∀ l t r, (m (l, t, r)).2.2 = r)
    (hm : ∀ k : B,
      m ≫ innerIndexProj L R k Y = innerIndexProj L R k X ≫ tupleSegmentMap L R f) :
    m = innerBroadcast L B R f := by
  refine ConcreteCategory.hom_ext _ _ fun ⟨l, t, r⟩ ↦
    Prod.ext (hmL l t r) (Prod.ext (ConcreteCategory.hom_ext _ _ fun k ↦ ?_) (hmR l t r))
  exact congr_arg (fun p : L × Y × R ↦ p.2.1) (congr_arg (fun φ ↦ φ (l, t, r)) (hm k))

/-- Uniqueness of `nestedBroadcast B A f` as the sole morphism commuting with all pairs of outer
and inner index projections `indexNat j` and `indexNat i`. -/
theorem nestedBroadcast_unique_of_index_naturality (B A : Type u) {X Y : Type u} (f : X ⟶ Y)
    (m : (B ⟶ (A ⟶ X)) ⟶ (B ⟶ (A ⟶ Y)))
    (hm : ∀ (j : B) (i : A),
      m ≫ (indexNat j).app (A ⟶ Y) ≫ (indexNat i).app Y =
        (indexNat j).app (A ⟶ X) ≫ (indexNat i).app X ≫ f) :
    m = nestedBroadcast B A f := by
  rw [homToTensor_ext]
  intro j
  rw [homToTensor_ext]
  intro i
  rw [Category.assoc, hm j i]
  have h := nestedBroadcast_comp_index B A f j i
  rwa [← Category.assoc] at h

end Broadcasting

/-! ### 4. Natural Transformations, Tensor Reindexing, and Continuous-Wire Naturality -/

section ContinuousWireNaturality

/-- Reindexing natural transformation `coyoneda.obj (Opposite.op B) ⟶ coyoneda.obj (Opposite.op A)`
induced contravariantly by an index-space morphism `r : A ⟶ B`. -/
def reindexNat {A B : Type u} (r : A ⟶ B) :
    coyoneda.obj (Opposite.op B) ⟶ coyoneda.obj (Opposite.op A) :=
  coyoneda.map r.op

/-- Unfolds `reindexNat r` to `coyoneda.map r.op`. -/
theorem reindexNat_def {A B : Type u} (r : A ⟶ B) :
    reindexNat r = coyoneda.map r.op := by
  rfl

@[simp, grind =]
theorem reindexNat_app_apply {A B X : Type u} (r : A ⟶ B) (t : B ⟶ X) :
    dsimp% (reindexNat r).app X t = r ≫ t := by
  rfl

/-- `indexHomNat i` is `reindexNat (elementMor i)`. -/
theorem indexHomNat_eq_reindexNat {A : Type u} (i : A) :
    indexHomNat i = reindexNat (elementMor i) := by
  rfl

@[simp, grind =]
theorem reindexNat_id (A : Type u) :
    reindexNat (𝟙 A) = 𝟙 (coyoneda.obj (Opposite.op A)) := by
  refine NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun (t : A ⟶ X) ↦ ?_)
  exact Category.id_comp t

@[simp, grind =]
theorem reindexNat_comp {A B C : Type u} (r : A ⟶ B) (s : B ⟶ C) :
    reindexNat (r ≫ s) = reindexNat s ≫ reindexNat r := by
  refine NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun (t : C ⟶ X) ↦ ?_)
  exact (Category.assoc r s t).symm

/-- Pulling back an index `i : A` along `reindexNat r` produces the index `r i : B`. -/
theorem reindexNat_comp_indexNat {A B : Type u} (r : A ⟶ B) (i : A) :
    reindexNat r ≫ indexNat i = indexNat (r i) := by
  ext X t
  rfl

/-- Componentwise index pullback identity for `(reindexNat r).app X`. -/
theorem reindexNat_comp_index {A B X : Type u} (r : A ⟶ B) (i : A) :
    (reindexNat r).app X ≫ (indexNat i).app X = (indexNat (r i)).app X := by
  ext t
  rfl

/-- Equivalence `(A ⟶ B) ≃ (coyoneda.obj (Opposite.op B) ⟶ coyoneda.obj (Opposite.op A))`
obtained from `yonedaBijection`. -/
def reindexNatEquiv (A B : Type u) :
    (A ⟶ B) ≃ (coyoneda.obj (Opposite.op B) ⟶ coyoneda.obj (Opposite.op A)) :=
  (yonedaBijection B (coyoneda.obj (Opposite.op A))).symm

@[simp, grind =]
theorem reindexNatEquiv_apply (A B : Type u) (r : A ⟶ B) :
    reindexNatEquiv A B r = reindexNat r := by
  rw [reindexNatEquiv, yonedaBijection_symm_apply]
  refine NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun (t : B ⟶ X) ↦ ?_)
  change (yonedaStar B (coyoneda.obj (Opposite.op A)) r).app X t = r ≫ t
  rw [yonedaStar_app_apply]
  rfl

@[simp, grind =]
theorem reindexNatEquiv_symm_apply (A B : Type u)
    (η : coyoneda.obj (Opposite.op B) ⟶ coyoneda.obj (Opposite.op A)) :
    (reindexNatEquiv A B).symm η = η.app B (𝟙 B) := by
  change yonedaBijection B (coyoneda.obj (Opposite.op A)) η = η.app B (𝟙 B)
  rw [yonedaBijection_apply, yonedaDagger_def]

/-- Naturality of `reindexNat r` with respect to broadcasting `f : X ⟶ Y`. -/
theorem reindexNat_naturality {A₁ A₂ : Type u} (r : A₁ ⟶ A₂) {X Y : Type u} (f : X ⟶ Y) :
    (reindexNat r).app X ≫ broadcast A₁ f = broadcast A₂ f ≫ (reindexNat r).app Y :=
  (reindexNat r).naturality f

/-- Reindexing map `RealTensor B ⟶ RealTensor A` on real tensors induced contravariantly by an
index map `r : A ⟶ B`. -/
def tensorReindex {A B : Type} (r : A ⟶ B) : RealTensor B ⟶ RealTensor A :=
  (reindexNat r).app ℝ

/-- Unfolds `tensorReindex r` to `(reindexNat r).app ℝ`. -/
theorem tensorReindex_def {A B : Type} (r : A ⟶ B) :
    tensorReindex r = (reindexNat r).app ℝ := by
  rfl

@[simp, grind =]
theorem tensorReindex_apply {A B : Type} (r : A ⟶ B) (t : RealTensor B) :
    tensorReindex r t = r ≫ t := by
  rfl

/-- Coordinatewise evaluation of `tensorReindex r` at an index `i : A`. -/
theorem tensorReindex_eval {A B : Type} (r : A ⟶ B) (t : RealTensor B) (i : A) :
    (indexNat i).app ℝ (tensorReindex r t) = (indexNat (r i)).app ℝ t := by
  rfl

@[simp, grind =]
theorem tensorReindex_id (A : Type) :
    tensorReindex (𝟙 A) = 𝟙 (RealTensor A) := by
  rw [tensorReindex_def, reindexNat_id]
  rfl

@[simp, grind =]
theorem tensorReindex_comp {A B C : Type} (r : A ⟶ B) (s : B ⟶ C) :
    tensorReindex (r ≫ s) = tensorReindex s ≫ tensorReindex r := by
  rw [tensorReindex_def, reindexNat_comp]
  rfl

/-- Evaluating a reindexed real tensor at index `i : A` equals evaluating the original tensor at
`r i : B`. -/
theorem tensorReindex_comp_index {A B : Type} (r : A ⟶ B) (i : A) :
    tensorReindex r ≫ (indexNat i).app ℝ = (indexNat (r i)).app ℝ := by
  ext t
  rfl

/-- Reindexing commutes with axis broadcasting on real tensors. -/
theorem tensorReindex_comm_broadcast {A₁ A₂ : Type} (r : A₁ ⟶ A₂) (f : ℝ ⟶ ℝ) :
    tensorReindex r ≫ broadcast A₁ f = broadcast A₂ f ≫ tensorReindex r :=
  reindexNat_naturality r f

/-- Continuous-wire naturality theorem: index naturality along `B₁` and `B₂` forces any two
tuple-broadcasted morphisms `m₁` and `m₂` for `tupleSegmentMap L R f` to commute with the
reindexing transformation `(reindexNat r).app` induced by `r : B₂ ⟶ B₁`. -/
theorem continuousWire_naturality {B₁ B₂ : Type u} (r : B₂ ⟶ B₁)
    (L R : Type u) {X Y : Type u} (f : X ⟶ Y)
    (m₁ : (B₁ ⟶ (L × X × R)) ⟶ (B₁ ⟶ (L × Y × R)))
    (m₂ : (B₂ ⟶ (L × X × R)) ⟶ (B₂ ⟶ (L × Y × R)))
    (hm₁ : ∀ k₁ : B₁,
      m₁ ≫ (indexNat k₁).app (L × Y × R) =
        (indexNat k₁).app (L × X × R) ≫ tupleSegmentMap L R f)
    (hm₂ : ∀ k₂ : B₂,
      m₂ ≫ (indexNat k₂).app (L × Y × R) =
        (indexNat k₂).app (L × X × R) ≫ tupleSegmentMap L R f) :
    (reindexNat r).app (L × X × R) ≫ m₂ =
      m₁ ≫ (reindexNat r).app (L × Y × R) := by
  rw [homToTensor_ext]
  intro k₂
  calc ((reindexNat r).app (L × X × R) ≫ m₂) ≫ (indexNat k₂).app (L × Y × R)
      = (reindexNat r).app (L × X × R) ≫ (m₂ ≫ (indexNat k₂).app (L × Y × R)) := by
          rw [Category.assoc]
    _ = (reindexNat r).app (L × X × R) ≫
          ((indexNat k₂).app (L × X × R) ≫ tupleSegmentMap L R f) := by
          rw [hm₂ k₂]
    _ = ((reindexNat r).app (L × X × R) ≫ (indexNat k₂).app (L × X × R)) ≫
          tupleSegmentMap L R f := by
          rw [← Category.assoc]
    _ = (indexNat (r k₂)).app (L × X × R) ≫ tupleSegmentMap L R f := by
          rw [reindexNat_comp_index]
    _ = m₁ ≫ (indexNat (r k₂)).app (L × Y × R) := (hm₁ (r k₂)).symm
    _ = m₁ ≫ ((reindexNat r).app (L × Y × R) ≫ (indexNat k₂).app (L × Y × R)) := by
          rw [reindexNat_comp_index]
    _ = (m₁ ≫ (reindexNat r).app (L × Y × R)) ≫ (indexNat k₂).app (L × Y × R) := by
          rw [← Category.assoc]

/-- Inner-segment continuous-wire naturality: segment index naturality (`innerIndexProj`) forces
commutation of Cartesian-tuple inner-broadcasted morphisms `m₁` and `m₂` with reindexing
`tupleSegmentMap L R ((reindexNat r).app _)` when `B₂` is nonempty. -/
theorem continuousWire_innerSegment_naturality {B₁ B₂ : Type u} [Nonempty B₂] (r : B₂ ⟶ B₁)
    (L R : Type u) {X Y : Type u} (f : X ⟶ Y)
    (m₁ : (L × (B₁ ⟶ X) × R) ⟶ (L × (B₁ ⟶ Y) × R))
    (m₂ : (L × (B₂ ⟶ X) × R) ⟶ (L × (B₂ ⟶ Y) × R))
    (hm₁ : ∀ k₁ : B₁,
      m₁ ≫ innerIndexProj L R k₁ Y = innerIndexProj L R k₁ X ≫ tupleSegmentMap L R f)
    (hm₂ : ∀ k₂ : B₂,
      m₂ ≫ innerIndexProj L R k₂ Y = innerIndexProj L R k₂ X ≫ tupleSegmentMap L R f) :
    tupleSegmentMap L R ((reindexNat r).app X) ≫ m₂ =
      m₁ ≫ tupleSegmentMap L R ((reindexNat r).app Y) := by
  refine ConcreteCategory.hom_ext _ _ fun ⟨l, t, r₀⟩ ↦
    Prod.ext ?_ (Prod.ext (ConcreteCategory.hom_ext _ _ fun k₂ ↦ ?_) ?_)
  · exact Nonempty.elim ‹Nonempty B₂› fun k₀ ↦ by
      have h₂ := congr_arg (fun p : L × Y × R ↦ p.1)
        (congr_arg (fun φ ↦ φ (l, (reindexNat r).app X t, r₀)) (hm₂ k₀))
      have h₁ := congr_arg (fun p : L × Y × R ↦ p.1)
        (congr_arg (fun φ ↦ φ (l, t, r₀)) (hm₁ (r k₀)))
      exact h₂.trans h₁.symm
  · have h₂ := congr_arg (fun p : L × Y × R ↦ p.2.1)
      (congr_arg (fun φ ↦ φ (l, (reindexNat r).app X t, r₀)) (hm₂ k₂))
    have h₁ := congr_arg (fun p : L × Y × R ↦ p.2.1)
      (congr_arg (fun φ ↦ φ (l, t, r₀)) (hm₁ (r k₂)))
    exact h₂.trans h₁.symm
  · exact Nonempty.elim ‹Nonempty B₂› fun k₀ ↦ by
      have h₂ := congr_arg (fun p : L × Y × R ↦ p.2.2)
        (congr_arg (fun φ ↦ φ (l, (reindexNat r).app X t, r₀)) (hm₂ k₀))
      have h₁ := congr_arg (fun p : L × Y × R ↦ p.2.2)
        (congr_arg (fun φ ↦ φ (l, t, r₀)) (hm₁ (r k₀)))
      exact h₂.trans h₁.symm

/-- Axis-tuple continuous-wire naturality: index naturality on Cartesian axis tuples `L × A₁ × R`
and `L × A₂ × R` forces tuple-broadcasted morphisms `m₁` and `m₂` to commute with segment
reindexing `reindexNat (tupleSegmentMap L R r)` for any `r : A₂ ⟶ A₁`. -/
theorem continuousWire_axisSegment_naturality (L R : Type u) {A₁ A₂ : Type u} (r : A₂ ⟶ A₁)
    {X Y : Type u} (f : X ⟶ Y)
    (m₁ : ((L × A₁ × R) ⟶ X) ⟶ ((L × A₁ × R) ⟶ Y))
    (m₂ : ((L × A₂ × R) ⟶ X) ⟶ ((L × A₂ × R) ⟶ Y))
    (hm₁ : ∀ p₁ : L × A₁ × R, m₁ ≫ (indexNat p₁).app Y = (indexNat p₁).app X ≫ f)
    (hm₂ : ∀ p₂ : L × A₂ × R, m₂ ≫ (indexNat p₂).app Y = (indexNat p₂).app X ≫ f) :
    (reindexNat (tupleSegmentMap L R r)).app X ≫ m₂ =
      m₁ ≫ (reindexNat (tupleSegmentMap L R r)).app Y := by
  rw [homToTensor_ext]
  intro p₂
  calc ((reindexNat (tupleSegmentMap L R r)).app X ≫ m₂) ≫ (indexNat p₂).app Y
      = (reindexNat (tupleSegmentMap L R r)).app X ≫ (m₂ ≫ (indexNat p₂).app Y) := by
          rw [Category.assoc]
    _ = (reindexNat (tupleSegmentMap L R r)).app X ≫ ((indexNat p₂).app X ≫ f) := by
          rw [hm₂ p₂]
    _ = ((reindexNat (tupleSegmentMap L R r)).app X ≫ (indexNat p₂).app X) ≫ f := by
          rw [← Category.assoc]
    _ = (indexNat (tupleSegmentMap L R r p₂)).app X ≫ f := by
          rw [reindexNat_comp_index]
    _ = m₁ ≫ (indexNat (tupleSegmentMap L R r p₂)).app Y := (hm₁ _).symm
    _ = m₁ ≫ ((reindexNat (tupleSegmentMap L R r)).app Y ≫ (indexNat p₂).app Y) := by
          rw [reindexNat_comp_index]
    _ = (m₁ ≫ (reindexNat (tupleSegmentMap L R r)).app Y) ≫ (indexNat p₂).app Y := by
          rw [← Category.assoc]

/-- General natural-transformation continuous-wire naturality: any morphisms `mF`, `mG`, `tX`, `tY`
satisfying index naturality along `B : Type u` with `F.map f`, `G.map f`, `α.app X`, `α.app Y`
are forced to commute (`tX ≫ mG = mF ≫ tY`). -/
theorem continuousWire_natTrans_naturality {F G : Type u ⥤ Type u} (α : F ⟶ G) (B : Type u)
    {X Y : Type u} (f : X ⟶ Y)
    (mF : (B ⟶ F.obj X) ⟶ (B ⟶ F.obj Y))
    (mG : (B ⟶ G.obj X) ⟶ (B ⟶ G.obj Y))
    (tX : (B ⟶ F.obj X) ⟶ (B ⟶ G.obj X))
    (tY : (B ⟶ F.obj Y) ⟶ (B ⟶ G.obj Y))
    (hmF : ∀ k : B, mF ≫ (indexNat k).app (F.obj Y) = (indexNat k).app (F.obj X) ≫ F.map f)
    (hmG : ∀ k : B, mG ≫ (indexNat k).app (G.obj Y) = (indexNat k).app (G.obj X) ≫ G.map f)
    (htX : ∀ k : B, tX ≫ (indexNat k).app (G.obj X) = (indexNat k).app (F.obj X) ≫ α.app X)
    (htY : ∀ k : B, tY ≫ (indexNat k).app (G.obj Y) = (indexNat k).app (F.obj Y) ≫ α.app Y) :
    tX ≫ mG = mF ≫ tY := by
  rw [homToTensor_ext]
  intro k
  calc (tX ≫ mG) ≫ (indexNat k).app (G.obj Y)
      = tX ≫ (mG ≫ (indexNat k).app (G.obj Y)) := by rw [Category.assoc]
    _ = tX ≫ ((indexNat k).app (G.obj X) ≫ G.map f) := by rw [hmG k]
    _ = (tX ≫ (indexNat k).app (G.obj X)) ≫ G.map f := by rw [← Category.assoc]
    _ = ((indexNat k).app (F.obj X) ≫ α.app X) ≫ G.map f := by rw [htX k]
    _ = (indexNat k).app (F.obj X) ≫ (α.app X ≫ G.map f) := by rw [Category.assoc]
    _ = (indexNat k).app (F.obj X) ≫ (F.map f ≫ α.app Y) := by rw [α.naturality f]
    _ = ((indexNat k).app (F.obj X) ≫ F.map f) ≫ α.app Y := by rw [← Category.assoc]
    _ = (mF ≫ (indexNat k).app (F.obj Y)) ≫ α.app Y := by rw [← hmF k]
    _ = mF ≫ ((indexNat k).app (F.obj Y) ≫ α.app Y) := by rw [Category.assoc]
    _ = mF ≫ (tY ≫ (indexNat k).app (G.obj Y)) := by rw [← htY k]
    _ = (mF ≫ tY) ≫ (indexNat k).app (G.obj Y) := by rw [← Category.assoc]

/-- Specialization of `continuousWire_naturality` to `tupleBroadcast`. -/
theorem tupleBroadcast_reindexNat_naturality {B₁ B₂ : Type u} (r : B₂ ⟶ B₁)
    (L R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    (reindexNat r).app (L × X × R) ≫ tupleBroadcast B₂ L R f =
      tupleBroadcast B₁ L R f ≫ (reindexNat r).app (L × Y × R) :=
  continuousWire_naturality r L R f (tupleBroadcast B₁ L R f) (tupleBroadcast B₂ L R f)
    (tupleBroadcast_comp_index B₁ L R f) (tupleBroadcast_comp_index B₂ L R f)

/-- Specialization of `continuousWire_innerSegment_naturality` to `innerBroadcast`. -/
theorem innerBroadcast_reindexNat_naturality {B₁ B₂ : Type u} [Nonempty B₂] (r : B₂ ⟶ B₁)
    (L R : Type u) {X Y : Type u} (f : X ⟶ Y) :
    tupleSegmentMap L R ((reindexNat r).app X) ≫ innerBroadcast L B₂ R f =
      innerBroadcast L B₁ R f ≫ tupleSegmentMap L R ((reindexNat r).app Y) :=
  continuousWire_innerSegment_naturality r L R f
    (innerBroadcast L B₁ R f) (innerBroadcast L B₂ R f)
    (innerBroadcast_comp_index L B₁ R f) (innerBroadcast_comp_index L B₂ R f)

/-- Reindexing an inner axis segment `A₁` along `r : A₂ ⟶ A₁` within a Cartesian axis tuple
`L × A₁ × R` equals `reindexNat (tupleSegmentMap L R r)`. -/
theorem axisSegmentBroadcast_reindexNat (L : Type u) {A₁ A₂ : Type u} (R : Type u)
    (r : A₂ ⟶ A₁) (X : Type u) :
    axisSegmentBroadcast L R ((reindexNat r).app X) =
      (reindexNat (tupleSegmentMap L R r)).app X := by
  ext t ⟨l, a, r'⟩
  rfl

/-- Specialization of `continuousWire_axisSegment_naturality` to `axisSegmentBroadcast` and
`broadcast`. -/
theorem axisSegmentBroadcast_reindexNat_naturality (L R : Type u) {A₁ A₂ : Type u} (r : A₂ ⟶ A₁)
    {X Y : Type u} (f : X ⟶ Y) :
    axisSegmentBroadcast L R ((reindexNat r).app X) ≫
        axisSegmentBroadcast L R (broadcast A₂ f) =
      axisSegmentBroadcast L R (broadcast A₁ f) ≫
        axisSegmentBroadcast L R ((reindexNat r).app Y) := by
  rw [axisSegmentBroadcast_reindexNat, axisSegmentBroadcast_reindexNat,
    axisSegmentBroadcast_broadcast, axisSegmentBroadcast_broadcast]
  exact continuousWire_axisSegment_naturality L R r f
    (broadcast (L × A₁ × R) f) (broadcast (L × A₂ × R) f)
    (broadcast_comp_index (L × A₁ × R) f) (broadcast_comp_index (L × A₂ × R) f)

/-- Specialization of `continuousWire_natTrans_naturality` to `broadcast B`. -/
theorem broadcast_natTrans_naturality {F G : Type u ⥤ Type u} (α : F ⟶ G) (B : Type u)
    {X Y : Type u} (f : X ⟶ Y) :
    broadcast B (α.app X) ≫ broadcast B (G.map f) =
      broadcast B (F.map f) ≫ broadcast B (α.app Y) :=
  continuousWire_natTrans_naturality α B f
    (broadcast B (F.map f)) (broadcast B (G.map f))
    (broadcast B (α.app X)) (broadcast B (α.app Y))
    (broadcast_comp_index B (F.map f)) (broadcast_comp_index B (G.map f))
    (broadcast_comp_index B (α.app X)) (broadcast_comp_index B (α.app Y))

/-- Specialized continuous-wire naturality for `reindexNat r` under nested unary broadcasting
along an outer axis `B : Type u`. -/
theorem broadcast_reindexNat_naturality {A₁ A₂ : Type u} (r : A₁ ⟶ A₂) (B : Type u)
    {X Y : Type u} (f : X ⟶ Y) :
    broadcast B ((reindexNat r).app X) ≫ nestedBroadcast B A₁ f =
      nestedBroadcast B A₂ f ≫ broadcast B ((reindexNat r).app Y) :=
  broadcast_natTrans_naturality (reindexNat r) B f

/-- Real-tensor specialization of `broadcast_reindexNat_naturality`: batched reindexing commutes
with nested-broadcasted scalar maps `f : ℝ ⟶ ℝ`. -/
theorem broadcast_tensorReindex_naturality {A₁ A₂ : Type} (r : A₁ ⟶ A₂) (B : Type)
    (f : ℝ ⟶ ℝ) :
    broadcast B (tensorReindex r) ≫ nestedBroadcast B A₁ f =
      nestedBroadcast B A₂ f ≫ broadcast B (tensorReindex r) :=
  broadcast_reindexNat_naturality r B f

end ContinuousWireNaturality

/-! ### 5. Concrete Non-Degenerate Instantiation: Matrix Transposition and Batched Affine Map -/

section ConcreteInstantiation

/-- Index-swapping map `Fin 2 × Fin 3 ⟶ Fin 3 × Fin 2` implementing matrix transposition under
`tensorReindex`. -/
def transposeMap : Fin 2 × Fin 3 ⟶ Fin 3 × Fin 2 :=
  ↾fun p ↦ (p.2, p.1)

@[simp, grind =]
theorem transposeMap_apply (i : Fin 2) (j : Fin 3) :
    transposeMap (i, j) = (j, i) := by
  rfl

/-- `transposeMap` coincides with the Cartesian braiding `(β_ (Fin 2) (Fin 3)).hom` in `Type`. -/
theorem transposeMap_eq_braiding :
    transposeMap = (β_ (Fin 2) (Fin 3)).hom := by
  rfl

/-- Concrete non-identity affine activation map `x ↦ 2 * x + 1` on `ℝ`. -/
def affineStep : ℝ ⟶ ℝ :=
  ↾fun x : ℝ ↦ 2 * x + 1

@[simp, grind =]
theorem affineStep_apply (x : ℝ) :
    affineStep x = 2 * x + 1 := by
  rfl

/-- A concrete `3 × 2` real matrix with distinct positive entries `(i, j) ↦ 10 * i + j + 1`. -/
def sampleMatrix : RealTensor (Fin 3 × Fin 2) :=
  ↾fun p ↦ (p.1 : ℝ) * 10 + (p.2 : ℝ) + 1

/-- A concrete `4 × (3 × 2)` batched real tensor `(b, (i, j)) ↦ b + 10 * i + j`. -/
def sampleBatch : Fin 4 ⟶ RealTensor (Fin 3 × Fin 2) :=
  ↾fun b ↦ ↾fun p ↦ (b : ℝ) + (p.1 : ℝ) * 10 + (p.2 : ℝ)

/-- Concrete Cartesian tuple `(l, t, r)` in `Fin 2 × (Fin 4 ⟶ ℝ) × Fin 3` for `innerBroadcast`.
-/
def sampleTuple : Fin 2 × (Fin 4 ⟶ ℝ) × Fin 3 :=
  (1, ↾fun k : Fin 4 ↦ (k : ℝ) + 5, 2)

/-- Concrete `(3 × 2)`-indexed Cartesian tuple `(Fin 3 × Fin 2) ⟶ (Fin 2 × ℝ × Fin 3)`. -/
def sampleTupleTensor : (Fin 3 × Fin 2) ⟶ (Fin 2 × ℝ × Fin 3) :=
  ↾fun p ↦ (1, (p.1 : ℝ) * 10 + (p.2 : ℝ) + 1, 2)

/-- Index-pullback law `tensorReindex_comp_index` instantiated on `transposeMap`. -/
theorem tensorReindex_transposeMap_comp_index (i : Fin 2) (j : Fin 3) :
    tensorReindex transposeMap ≫ (indexNat (i, j)).app ℝ = (indexNat (j, i)).app ℝ :=
  tensorReindex_comp_index transposeMap (i, j)

/-- `tensorReindex transposeMap` non-trivially transposes `sampleMatrix`: entry `(1, 2)` of the
transposed `2 × 3` matrix is `22`, whereas `sampleMatrix (1, 1)` is `12`. -/
theorem tensorReindex_transposeMap_sampleMatrix :
    (indexNat (1, 2)).app ℝ (tensorReindex transposeMap sampleMatrix) = (22 : ℝ) ∧
      (indexNat (1, 1)).app ℝ sampleMatrix = (12 : ℝ) := by
  constructor
  · change ((2 : ℕ) : ℝ) * 10 + ((1 : ℕ) : ℝ) + 1 = (22 : ℝ)
    norm_cast
  · change ((1 : ℕ) : ℝ) * 10 + ((1 : ℕ) : ℝ) + 1 = (12 : ℝ)
    norm_cast

/-- `broadcast_comp_index` instantiated on `affineStep` and shape `Fin 2 × Fin 3`. -/
theorem broadcast_affineStep_comp_index (i : Fin 2) (j : Fin 3) :
    broadcast (Fin 2 × Fin 3) affineStep ≫ (indexNat (i, j)).app ℝ =
      (indexNat (i, j)).app ℝ ≫ affineStep :=
  broadcast_comp_index (Fin 2 × Fin 3) affineStep (i, j)

/-- Concrete evaluation of broadcasting `affineStep` after transposing `sampleMatrix` at `(1, 2)`.
-/
theorem broadcast_affineStep_transpose_sampleMatrix :
    broadcast (Fin 2 × Fin 3) affineStep (tensorReindex transposeMap sampleMatrix) (1, 2) = 45 := by
  change 2 * (((2 : ℕ) : ℝ) * 10 + ((1 : ℕ) : ℝ) + 1) + 1 = 45
  norm_cast

/-- Concrete evaluation of Cartesian tuple-segment `innerBroadcast` on `sampleTuple` at `k = 3`,
showing the outer tuple wires `(1, 2)` are preserved while the broadcasted middle segment evaluates
to `17`. -/
theorem innerBroadcast_affineStep_sampleTuple :
    (innerBroadcast (Fin 2) (Fin 4) (Fin 3) affineStep sampleTuple).1 = 1 ∧
      (innerBroadcast (Fin 2) (Fin 4) (Fin 3) affineStep sampleTuple).2.1 3 = (17 : ℝ) ∧
      (innerBroadcast (Fin 2) (Fin 4) (Fin 3) affineStep sampleTuple).2.2 = 2 := by
  refine ⟨rfl, ?_, rfl⟩
  change 2 * (((3 : ℕ) : ℝ) + 5) + 1 = (17 : ℝ)
  norm_cast

/-- `continuousWire_naturality` instantiated on `reindexNat transposeMap`, Cartesian tuple context
`Fin 2 × _ × Fin 3`, and `tupleBroadcast` of `affineStep`. -/
theorem continuousWire_naturality_transposeMap :
    (reindexNat transposeMap).app (Fin 2 × ℝ × Fin 3) ≫
        tupleBroadcast (Fin 2 × Fin 3) (Fin 2) (Fin 3) affineStep =
      tupleBroadcast (Fin 3 × Fin 2) (Fin 2) (Fin 3) affineStep ≫
        (reindexNat transposeMap).app (Fin 2 × ℝ × Fin 3) :=
  continuousWire_naturality transposeMap (Fin 2) (Fin 3) affineStep
    (tupleBroadcast (Fin 3 × Fin 2) (Fin 2) (Fin 3) affineStep)
    (tupleBroadcast (Fin 2 × Fin 3) (Fin 2) (Fin 3) affineStep)
    (tupleBroadcast_comp_index (Fin 3 × Fin 2) (Fin 2) (Fin 3) affineStep)
    (tupleBroadcast_comp_index (Fin 2 × Fin 3) (Fin 2) (Fin 3) affineStep)

/-- Both sides of `continuousWire_naturality_transposeMap` agree on `sampleTupleTensor` at
coordinate `(1, 2)`, preserving outer tuple coordinates `(1, 2)` and evaluating the middle entry to
`45`. -/
theorem continuousWire_naturality_sampleTuple_eval :
    (indexNat (1, 2)).app (Fin 2 × ℝ × Fin 3)
        (((reindexNat transposeMap).app (Fin 2 × ℝ × Fin 3) ≫
          tupleBroadcast (Fin 2 × Fin 3) (Fin 2) (Fin 3) affineStep) sampleTupleTensor) =
      (indexNat (1, 2)).app (Fin 2 × ℝ × Fin 3)
        ((tupleBroadcast (Fin 3 × Fin 2) (Fin 2) (Fin 3) affineStep ≫
          (reindexNat transposeMap).app (Fin 2 × ℝ × Fin 3)) sampleTupleTensor) ∧
    (indexNat (1, 2)).app (Fin 2 × ℝ × Fin 3)
        (((reindexNat transposeMap).app (Fin 2 × ℝ × Fin 3) ≫
          tupleBroadcast (Fin 2 × Fin 3) (Fin 2) (Fin 3) affineStep) sampleTupleTensor) =
      ((1 : Fin 2), (45 : ℝ), (2 : Fin 3)) := by
  constructor
  · have h := congr_arg (fun φ ↦ φ sampleTupleTensor) continuousWire_naturality_transposeMap
    exact congr_arg ((indexNat (1, 2)).app (Fin 2 × ℝ × Fin 3)) h
  · change ((1 : Fin 2), 2 * (((2 : ℕ) : ℝ) * 10 + ((1 : ℕ) : ℝ) + 1) + 1, (2 : Fin 3)) =
      ((1 : Fin 2), (45 : ℝ), (2 : Fin 3))
    norm_cast

/-- `broadcast_reindexNat_naturality` instantiated on `transposeMap`, batch axis `Fin 4`, and
`affineStep`. -/
theorem broadcast_reindexNat_transposeMap :
    broadcast (Fin 4) (tensorReindex transposeMap) ≫
        nestedBroadcast (Fin 4) (Fin 2 × Fin 3) affineStep =
      nestedBroadcast (Fin 4) (Fin 3 × Fin 2) affineStep ≫
        broadcast (Fin 4) (tensorReindex transposeMap) :=
  broadcast_reindexNat_naturality transposeMap (Fin 4) affineStep

/-- Both sides of `broadcast_reindexNat_transposeMap` agree on `sampleBatch` at batch `3` and
coordinate `(1, 2)`, evaluating to `49`. -/
theorem continuousWire_naturality_sampleBatch_eval :
    (indexNat (1, 2)).app ℝ ((broadcast (Fin 4) (tensorReindex transposeMap) ≫
        nestedBroadcast (Fin 4) (Fin 2 × Fin 3) affineStep) sampleBatch 3) =
      (indexNat (1, 2)).app ℝ ((nestedBroadcast (Fin 4) (Fin 3 × Fin 2) affineStep ≫
        broadcast (Fin 4) (tensorReindex transposeMap)) sampleBatch 3) ∧
    (indexNat (1, 2)).app ℝ ((broadcast (Fin 4) (tensorReindex transposeMap) ≫
        nestedBroadcast (Fin 4) (Fin 2 × Fin 3) affineStep) sampleBatch 3) = (49 : ℝ) := by
  constructor
  · have h := ConcreteCategory.congr_hom broadcast_reindexNat_transposeMap sampleBatch
    exact congr_arg ((indexNat (1, 2)).app ℝ) (ConcreteCategory.congr_hom h 3)
  · change 2 * (((3 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * 10 + ((1 : ℕ) : ℝ)) + 1 = (49 : ℝ)
    norm_cast

/-- `broadcast_prod_comm` instantiated on `sampleMatrix` and `affineStep`. -/
theorem broadcast_prod_comm_sampleMatrix :
    curryTensorEquiv (Fin 3) (Fin 2) ℝ (broadcast (Fin 3 × Fin 2) affineStep sampleMatrix) =
      nestedBroadcast (Fin 3) (Fin 2) affineStep
        (curryTensorEquiv (Fin 3) (Fin 2) ℝ sampleMatrix) :=
  broadcast_prod_comm (Fin 3) (Fin 2) affineStep sampleMatrix

/-- `unsqueeze_squeeze_roundtrip` instantiated on `affineStep : ℝ ⟶ ℝ`. -/
theorem unsqueeze_squeeze_affineStep :
    (unsqueezeIso ℝ).hom ≫ unsqueezeLift affineStep ≫ (unsqueezeIso ℝ).inv = affineStep :=
  unsqueeze_squeeze_roundtrip affineStep

end ConcreteInstantiation

end Papers.arxiv_2404_00249
