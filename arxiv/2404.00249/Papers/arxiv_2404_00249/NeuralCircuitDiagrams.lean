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
(`broadcast`), iterated as `innerBroadcast` along nested axes and intertwined with product-shape
broadcasting via currying (`curryTensorEquiv`, `broadcast_prod_comm`). Continuous-wire naturality
of indexes (`broadcast_comp_index`, `innerBroadcast_comp_index`) uniquely characterizes
broadcasting (`broadcast_unique_of_index_naturality`) and implies that arbitrary natural
transformations `α : F ⟶ G` commute with outer broadcasting (`continuousWire_naturality`). In
particular, tensor axis reindexing morphisms `r : A ⟶ B` correspond via `reindexNatEquiv` to
`reindexNat r` (`tensorReindex` on `RealTensor`) and satisfy continuous-wire naturality under
inner broadcasting (`broadcast_reindexNat_naturality`).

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
* `Papers.arxiv_2404_00249.broadcast`, `Papers.arxiv_2404_00249.innerBroadcast`,
  `Papers.arxiv_2404_00249.curryTensorEquiv`, `Papers.arxiv_2404_00249.broadcast_prod_comm`:
  axis broadcasting, nested inner broadcasting, and product currying.
* `Papers.arxiv_2404_00249.broadcast_comp_index`,
  `Papers.arxiv_2404_00249.innerBroadcast_comp_index`,
  `Papers.arxiv_2404_00249.broadcast_unique_of_index_naturality`: index naturality along
  continuous wires and uniqueness of broadcasted maps.
* `Papers.arxiv_2404_00249.reindexNat`, `Papers.arxiv_2404_00249.reindexNatEquiv`,
  `Papers.arxiv_2404_00249.tensorReindex`, `Papers.arxiv_2404_00249.tensorReindex_comp_index`:
  tensor axis reindexing via Yoneda duality.
* `Papers.arxiv_2404_00249.continuousWire_naturality`,
  `Papers.arxiv_2404_00249.broadcast_reindexNat_naturality`: continuous-wire naturality theorem
  for natural transformations and its specialization to tensor reindexing.
* `Papers.arxiv_2404_00249.transposeMap`, `Papers.arxiv_2404_00249.affineStep`,
  `Papers.arxiv_2404_00249.sampleMatrix`, `Papers.arxiv_2404_00249.sampleBatch`: concrete
  non-degenerate matrix transposition and batched affine broadcasting instantiation.

## Source correspondence

* Section 5.1 ("The Form of Deep Learning Models", Figure `\ref{fig:DL-form}`): `TensorHom`,
  `RealTensor`, `unsqueezeIso`, `unsqueezeLift`, `unsqueeze_squeeze_roundtrip`.
* Section 5.2 ("Understanding Expressions with Indexes") and Appendix D
  (Figures `\ref{fig:indexes1}` and `\ref{fig:indexes2}`): `hom_ext_index_coproj`,
  `homFromIndexEquiv`, `indexNat`, `indexHomNat`, `indexHomNat_comp_punitIso`, `indexNatEquiv`,
  `homToTensor_ext`, `homToTensorEquiv`.
* Section 5.3 ("Broadcasting", Figure `\ref{fig:DL-broadcast}`): `broadcast`, `innerBroadcast`,
  `curryTensorEquiv`, `broadcast_prod_comm`, `broadcast_comp_index`, `innerBroadcast_comp_index`,
  `broadcast_unique_of_index_naturality`.
* Section 5.4 ("Natural Transformations", Figures `\ref{fig:DL-nat}` and `\ref{fig:DL-cont}`):
  `reindexNat`, `reindexNatEquiv`, `tensorReindex`, `tensorReindex_comp_index`,
  `continuousWire_naturality`, `broadcast_reindexNat_naturality`.

## Formalization Notes

None.
-/

@[expose] public section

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

/-- Inner broadcasting of `f : X ⟶ Y` across an outer axis `B` and an inner axis `A`, defined as
`broadcast B (broadcast A f)`. -/
def innerBroadcast (B A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    (B ⟶ (A ⟶ X)) ⟶ (B ⟶ (A ⟶ Y)) :=
  broadcast B (broadcast A f)

/-- Unfolds `innerBroadcast B A f` to `broadcast B (broadcast A f)`. -/
theorem innerBroadcast_def (B A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    innerBroadcast B A f = broadcast B (broadcast A f) := by
  rfl

@[simp, grind =]
theorem innerBroadcast_apply (B A : Type u) {X Y : Type u} (f : X ⟶ Y)
    (t : B ⟶ (A ⟶ X)) :
    innerBroadcast B A f t = t ≫ broadcast A f := by
  rfl

/-- Coordinatewise evaluation of `innerBroadcast B A f` at `(j, i)`. -/
theorem innerBroadcast_eval (B A : Type u) {X Y : Type u} (f : X ⟶ Y)
    (t : B ⟶ (A ⟶ X)) (j : B) (i : A) :
    innerBroadcast B A f t j i = f (t j i) := by
  rfl

/-- Inner broadcasting of the identity morphism yields the identity on `B ⟶ (A ⟶ X)`. -/
@[simp, grind =]
theorem innerBroadcast_id (B A X : Type u) :
    innerBroadcast B A (𝟙 X) = 𝟙 (B ⟶ (A ⟶ X)) := by
  ext t j i
  rfl

/-- Inner broadcasting preserves composition of morphisms in `Type u`. -/
@[simp, grind =]
theorem innerBroadcast_comp (B A : Type u) {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    innerBroadcast B A (f ≫ g) = innerBroadcast B A f ≫ innerBroadcast B A g := by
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
`innerBroadcast B A f`. -/
theorem broadcast_prod_comm (B A : Type u) {X Y : Type u} (f : X ⟶ Y) (t : (B × A) ⟶ X) :
    curryTensorEquiv B A Y (broadcast (B × A) f t) =
      innerBroadcast B A f (curryTensorEquiv B A X t) := by
  ext b a
  rfl

/-- Morphism-level intertwining between `broadcast (B × A) f` and `innerBroadcast B A f` via
`curryTensorEquiv`. -/
theorem broadcast_prod_comm_hom (B A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    broadcast (B × A) f ≫ ↾(curryTensorEquiv B A Y) =
      ↾(curryTensorEquiv B A X) ≫ innerBroadcast B A f := by
  ext t b a
  rfl

/-- Uncurrying variant of `broadcast_prod_comm` intertwining `innerBroadcast B A f` with
`broadcast (B × A) f`. -/
theorem broadcast_prod_comm_symm (B A : Type u) {X Y : Type u} (f : X ⟶ Y) (t : B ⟶ (A ⟶ X)) :
    (curryTensorEquiv B A Y).symm (innerBroadcast B A f t) =
      broadcast (B × A) f ((curryTensorEquiv B A X).symm t) := by
  ext ⟨b, a⟩
  rfl

/-- Compatibility of `broadcast_prod_comm` with the Cartesian monoidal tensor `B ⊗ A` in `Type u`.
-/
theorem broadcast_tensorObj_comm (B A : Type u) {X Y : Type u} (f : X ⟶ Y) (t : (B ⊗ A) ⟶ X) :
    curryTensorEquiv B A Y (broadcast (B ⊗ A) f t) =
      innerBroadcast B A f (curryTensorEquiv B A X t) :=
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

/-- Continuous-wire index naturality for `innerBroadcast`: sliding outer index `j : B` and inner
index `i : A` past `innerBroadcast B A f` recovers post-composition with `f`. -/
theorem innerBroadcast_comp_index (B A : Type u) {X Y : Type u} (f : X ⟶ Y) (j : B) (i : A) :
    innerBroadcast B A f ≫ (indexNat j).app (A ⟶ Y) ≫ (indexNat i).app Y =
      (indexNat j).app (A ⟶ X) ≫ (indexNat i).app X ≫ f := by
  calc innerBroadcast B A f ≫ (indexNat j).app (A ⟶ Y) ≫ (indexNat i).app Y
      = (broadcast B (broadcast A f) ≫ (indexNat j).app (A ⟶ Y)) ≫ (indexNat i).app Y := by
          rw [innerBroadcast_def, Category.assoc]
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

/-- Uniqueness of `innerBroadcast B A f` as the sole morphism commuting with all pairs of outer
and inner index projections `indexNat j` and `indexNat i`. -/
theorem innerBroadcast_unique_of_index_naturality (B A : Type u) {X Y : Type u} (f : X ⟶ Y)
    (m : (B ⟶ (A ⟶ X)) ⟶ (B ⟶ (A ⟶ Y)))
    (hm : ∀ (j : B) (i : A),
      m ≫ (indexNat j).app (A ⟶ Y) ≫ (indexNat i).app Y =
        (indexNat j).app (A ⟶ X) ≫ (indexNat i).app X ≫ f) :
    m = innerBroadcast B A f := by
  rw [homToTensor_ext]
  intro j
  rw [homToTensor_ext]
  intro i
  rw [Category.assoc, hm j i]
  have h := innerBroadcast_comp_index B A f j i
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

/-- Continuous-wire naturality theorem: for any functors `F G : Type u ⥤ Type u`, natural
transformation `α : F ⟶ G`, outer axis `B : Type u`, and morphism `f : X ⟶ Y`, testing against
every index `indexNat k` (`k : B`) shows that broadcasting `α` commutes with broadcasting `F`/`G`
images of `f`. -/
theorem continuousWire_naturality {F G : Type u ⥤ Type u} (α : F ⟶ G) (B : Type u)
    {X Y : Type u} (f : X ⟶ Y) :
    broadcast B (α.app X) ≫ broadcast B (G.map f) =
      broadcast B (F.map f) ≫ broadcast B (α.app Y) := by
  rw [homToTensor_ext]
  intro k
  calc (broadcast B (α.app X) ≫ broadcast B (G.map f)) ≫ (indexNat k).app (G.obj Y)
      = broadcast B (α.app X) ≫ (broadcast B (G.map f) ≫ (indexNat k).app (G.obj Y)) := by
          rw [Category.assoc]
    _ = broadcast B (α.app X) ≫ ((indexNat k).app (G.obj X) ≫ G.map f) := by
          rw [broadcast_comp_index]
    _ = (broadcast B (α.app X) ≫ (indexNat k).app (G.obj X)) ≫ G.map f := by
          rw [← Category.assoc]
    _ = ((indexNat k).app (F.obj X) ≫ α.app X) ≫ G.map f := by
          rw [broadcast_comp_index]
    _ = (indexNat k).app (F.obj X) ≫ (α.app X ≫ G.map f) := by
          rw [Category.assoc]
    _ = (indexNat k).app (F.obj X) ≫ (F.map f ≫ α.app Y) := by
          rw [α.naturality f]
    _ = ((indexNat k).app (F.obj X) ≫ F.map f) ≫ α.app Y := by
          rw [← Category.assoc]
    _ = (broadcast B (F.map f) ≫ (indexNat k).app (F.obj Y)) ≫ α.app Y := by
          rw [← broadcast_comp_index]
    _ = broadcast B (F.map f) ≫ ((indexNat k).app (F.obj Y) ≫ α.app Y) := by
          rw [Category.assoc]
    _ = broadcast B (F.map f) ≫ (broadcast B (α.app Y) ≫ (indexNat k).app (G.obj Y)) := by
          rw [← broadcast_comp_index]
    _ = (broadcast B (F.map f) ≫ broadcast B (α.app Y)) ≫ (indexNat k).app (G.obj Y) := by
          rw [← Category.assoc]

/-- Specialized continuous-wire naturality for `reindexNat r` under inner broadcasting along an
outer axis `B : Type u`. -/
theorem broadcast_reindexNat_naturality {A₁ A₂ : Type u} (r : A₁ ⟶ A₂) (B : Type u)
    {X Y : Type u} (f : X ⟶ Y) :
    broadcast B ((reindexNat r).app X) ≫ innerBroadcast B A₁ f =
      innerBroadcast B A₂ f ≫ broadcast B ((reindexNat r).app Y) :=
  continuousWire_naturality (reindexNat r) B f

/-- Real-tensor specialization of `broadcast_reindexNat_naturality`: batched reindexing commutes
with inner-broadcasted scalar maps `f : ℝ ⟶ ℝ`. -/
theorem broadcast_tensorReindex_naturality {A₁ A₂ : Type} (r : A₁ ⟶ A₂) (B : Type)
    (f : ℝ ⟶ ℝ) :
    broadcast B (tensorReindex r) ≫ innerBroadcast B A₁ f =
      innerBroadcast B A₂ f ≫ broadcast B (tensorReindex r) :=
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

/-- `continuousWire_naturality` instantiated on `reindexNat transposeMap`, batch axis `Fin 4`, and
`affineStep`. -/
theorem continuousWire_naturality_transposeMap :
    broadcast (Fin 4) (tensorReindex transposeMap) ≫
        innerBroadcast (Fin 4) (Fin 2 × Fin 3) affineStep =
      innerBroadcast (Fin 4) (Fin 3 × Fin 2) affineStep ≫
        broadcast (Fin 4) (tensorReindex transposeMap) :=
  continuousWire_naturality (reindexNat transposeMap) (Fin 4) affineStep

/-- Both sides of `continuousWire_naturality_transposeMap` agree on `sampleBatch` at batch `3` and
coordinate `(1, 2)`, evaluating to `49`. -/
theorem continuousWire_naturality_sampleBatch_eval :
    (indexNat (1, 2)).app ℝ ((broadcast (Fin 4) (tensorReindex transposeMap) ≫
        innerBroadcast (Fin 4) (Fin 2 × Fin 3) affineStep) sampleBatch 3) =
      (indexNat (1, 2)).app ℝ ((innerBroadcast (Fin 4) (Fin 3 × Fin 2) affineStep ≫
        broadcast (Fin 4) (tensorReindex transposeMap)) sampleBatch 3) ∧
    (indexNat (1, 2)).app ℝ ((broadcast (Fin 4) (tensorReindex transposeMap) ≫
        innerBroadcast (Fin 4) (Fin 2 × Fin 3) affineStep) sampleBatch 3) = (49 : ℝ) := by
  constructor
  · have h := ConcreteCategory.congr_hom continuousWire_naturality_transposeMap sampleBatch
    exact congr_arg ((indexNat (1, 2)).app ℝ) (ConcreteCategory.congr_hom h 3)
  · change 2 * (((3 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * 10 + ((1 : ℕ) : ℝ)) + 1 = (49 : ℝ)
    norm_cast

/-- `broadcast_prod_comm` instantiated on `sampleMatrix` and `affineStep`. -/
theorem broadcast_prod_comm_sampleMatrix :
    curryTensorEquiv (Fin 3) (Fin 2) ℝ (broadcast (Fin 3 × Fin 2) affineStep sampleMatrix) =
      innerBroadcast (Fin 3) (Fin 2) affineStep
        (curryTensorEquiv (Fin 3) (Fin 2) ℝ sampleMatrix) :=
  broadcast_prod_comm (Fin 3) (Fin 2) affineStep sampleMatrix

/-- `unsqueeze_squeeze_roundtrip` instantiated on `affineStep : ℝ ⟶ ℝ`. -/
theorem unsqueeze_squeeze_affineStep :
    (unsqueezeIso ℝ).hom ≫ unsqueezeLift affineStep ≫ (unsqueezeIso ℝ).inv = affineStep :=
  unsqueeze_squeeze_roundtrip affineStep

end ConcreteInstantiation

end Papers.arxiv_2404_00249
