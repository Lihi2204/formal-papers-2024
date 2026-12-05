module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Hypercubes,
   $n$-groupoids, and mixtures", arXiv:2409.10730, https://arxiv.org/abs/2409.10730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10730.OrientedSkeleton
public import Mathlib.CategoryTheory.Groupoid
public import PaperLib.CategoryTheory.Groupoid.Basic
import TauCeti.CategoryTheory.EqToHom

/-!
# Coarse $n$-Groupoids, Directional Compositions, and the Interchange Law

This module formalizes objective $n$-skeletons $\mathcal{T}_n$, directional groupoid structures
via $\odot_I$, and the middle-four interchange law over a family of $n$ groupoids on a common base
object set $\mathcal{B}$ from Marcelo Epstein, *Hypercubes, $n$-groupoids, and mixtures*
(`arXiv:2409.10730`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_10730.ObjectiveSkeleton`,
  `Papers.arxiv_2409_10730.ObjectiveSkeleton.tuple`,
  `Papers.arxiv_2409_10730.ObjectiveSkeleton.ofTuple`,
  `Papers.arxiv_2409_10730.ObjectiveSkeleton.edgeMap`,
  `Papers.arxiv_2409_10730.ObjectiveSkeleton.edgeMap_injective`,
  `Papers.arxiv_2409_10730.exists_objectiveSkeleton_of_isPreconnected`,
  `Papers.arxiv_2409_10730.exists_tuple_not_objectiveSkeleton_of_not_isPreconnected`:
  objective $n$-skeletons $\mathcal{T}_n$, injective weighted-digraph embedding, and existence
  under transitivity together with the non-transitive failure witness.
- `Papers.arxiv_2409_10730.tildeAlpha`, `Papers.arxiv_2409_10730.tildeBeta`,
  `Papers.arxiv_2409_10730.compAlong`, `Papers.arxiv_2409_10730.idAlong`,
  `Papers.arxiv_2409_10730.invAlong`, `Papers.arxiv_2409_10730.DirSkeletonObj`:
  directional source/target projections, composition $\odot_I$, identities, inverses, and the $n$
  directional `CategoryTheory.Groupoid` structures.
- `Papers.arxiv_2409_10730.compAlong_interchange`: full middle-four interchange law for
  distinct directions $I \neq J$, proving both outer composability conditions and equality.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.10730`):
`\label{sec:objective}` and `\label{sec:composition}`. Errata: none.
-/

public section

open CategoryTheory

namespace Papers.arxiv_2409_10730

universe v u

section GroupoidFamilyHelpers

/-- Hom-type from `x` to `y` in the `I`-th groupoid `Z I` of a family `Z`. -/
abbrev zHom {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) (x y : B) :
    Type v :=
  @Quiver.Hom B (Z I).toQuiver x y

/-- Identity morphism at `x` in the `I`-th groupoid `Z I`. -/
def zId {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) (x : B) :
    zHom Z I x x :=
  @CategoryStruct.id B (Z I).toCategoryStruct x

/-- Definitional expansion of `zId`. -/
theorem zId_def {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) (x : B) :
    zId Z I x = @CategoryStruct.id B (Z I).toCategoryStruct x := by rfl

/-- Diagrammatic composition of arrows in the `I`-th groupoid `Z I`. -/
def zComp {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) {x y z : B}
    (f : zHom Z I x y) (g : zHom Z I y z) : zHom Z I x z :=
  @CategoryStruct.comp B (Z I).toCategoryStruct x y z f g

/-- Definitional expansion of `zComp`. -/
theorem zComp_def {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) {x y z : B}
    (f : zHom Z I x y) (g : zHom Z I y z) :
    zComp Z I f g = @CategoryStruct.comp B (Z I).toCategoryStruct x y z f g := by rfl

/-- Groupoid inverse of an arrow in the `I`-th groupoid `Z I`. -/
def zInv {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) {x y : B}
    (f : zHom Z I x y) : zHom Z I y x :=
  @Groupoid.inv B (Z I) x y f

/-- Definitional expansion of `zInv`. -/
theorem zInv_def {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) {x y : B}
    (f : zHom Z I x y) : zInv Z I f = @Groupoid.inv B (Z I) x y f := by rfl

/-- Transport morphism along an object equality `h : x = y` in `Z I`. -/
def zEqToHom {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) {x y : B}
    (h : x = y) : zHom Z I x y :=
  @eqToHom B (Z I).toCategoryStruct x y h

/-- Definitional expansion of `zEqToHom`. -/
theorem zEqToHom_def {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n) {x y : B}
    (h : x = y) : zEqToHom Z I h = @eqToHom B (Z I).toCategoryStruct x y h := by rfl

@[simp]
theorem zId_comp {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x y : B} (f : zHom Z I x y) : zComp Z I (zId Z I x) f = f :=
  (Z I).id_comp f

@[simp]
theorem zComp_id {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x y : B} (f : zHom Z I x y) : zComp Z I f (zId Z I y) = f :=
  (Z I).comp_id f

/-- Associativity of morphism composition `zComp` in the constituent groupoid `Z I`. -/
theorem zComp_assoc {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {w x y z : B} (f : zHom Z I w x) (g : zHom Z I x y) (h : zHom Z I y z) :
    zComp Z I (zComp Z I f g) h = zComp Z I f (zComp Z I g h) :=
  (Z I).assoc f g h

@[simp]
theorem zInv_comp {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x y : B} (f : zHom Z I x y) : zComp Z I (zInv Z I f) f = zId Z I y :=
  (Z I).inv_comp f

@[simp]
theorem zComp_inv {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x y : B} (f : zHom Z I x y) : zComp Z I f (zInv Z I f) = zId Z I x :=
  (Z I).comp_inv f

@[simp]
theorem zEqToHom_refl {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x : B} (h : x = x) : zEqToHom Z I h = zId Z I x := by
  cases h; rfl

@[simp]
theorem zEqToHom_trans {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x y z : B} (h₁ : x = y) (h₂ : y = z) :
    zComp Z I (zEqToHom Z I h₁) (zEqToHom Z I h₂) = zEqToHom Z I (h₁.trans h₂) := by
  subst h₁ h₂; simp

@[simp]
theorem zInv_zId {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    (x : B) : zInv Z I (zId Z I x) = zId Z I x := by
  have h := zComp_inv Z I (zId Z I x)
  rwa [zId_comp] at h

@[simp]
theorem zInv_zInv {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x y : B} (f : zHom Z I x y) : zInv Z I (zInv Z I f) = f := by
  have h : zComp Z I (zInv Z I (zInv Z I f)) (zComp Z I (zInv Z I f) f) = f := by
    rw [← zComp_assoc, zInv_comp, zId_comp]
  rwa [zInv_comp, zComp_id] at h

@[simp]
theorem zInv_zEqToHom {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x y : B} (h : x = y) : zInv Z I (zEqToHom Z I h) = zEqToHom Z I h.symm := by
  subst h; simp

private def zCast {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    {K K' : Fin n} (hK : K' = K) {x y : B} (f : zHom Z K' x y) : zHom Z K x y :=
  hK ▸ f

private lemma zCast_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    {K K' : Fin n} (hK : K' = K) {x y : B} (f : zHom Z K' x y) :
    HEq (zCast Z hK f) f := by
  cases hK; rfl

/-- Conjugating a morphism in `Z I` by `zEqToHom` on both sides is heterogeneously equal to the
original morphism. -/
theorem zEqToHom_sandwich_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x₁ x₂ y₁ y₂ : B} (hx : x₁ = x₂) (hy : y₂ = y₁) (g : zHom Z I x₂ y₂) :
    HEq (zComp Z I (zEqToHom Z I hx) (zComp Z I g (zEqToHom Z I hy))) g := by
  subst hx hy; simp

private lemma zComp_right_eqToHom_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x y₁ y₂ : B} (hy : y₁ = y₂) (f : zHom Z I x y₁) :
    HEq (zComp Z I f (zEqToHom Z I hy)) f := by
  subst hy; simp

private lemma zId_zComp_eqToHom_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x₁ x₂ y₁ y₂ : B} (hx : x₁ = x₂) (h : x₂ = y₁)
    {f : zHom Z I x₁ x₂} (hf : HEq f (zId Z I x₁)) (g : zHom Z I y₁ y₂) :
    HEq (zComp Z I f (zComp Z I (zEqToHom Z I h) g)) g := by
  subst hx h; cases hf; simp

private lemma zComp_zId_eqToHom_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x₁ x₂ y₁ y₂ : B} (hy : y₁ = y₂) (h : x₂ = y₁)
    (f : zHom Z I x₁ x₂) {g : zHom Z I y₁ y₂} (hg : HEq g (zId Z I y₁)) :
    HEq (zComp Z I f (zComp Z I (zEqToHom Z I h) g)) f := by
  subst hy h; cases hg; simp

private lemma zEqToHom_heq_zId {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x y : B} (h : x = y) : HEq (zEqToHom Z I h) (zId Z I x) := by
  subst h; simp

/-- Composition in `Z I` inserted with a middle `zEqToHom` is heterogeneously equal to direct
composition of heterogeneously equal factors. -/
theorem zComp_eqToHom_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x₁ x₂ y₁ y₁' y₂ z₁ z₂ : B}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) (hmid : y₁ = y₁')
    {f₁ : zHom Z I x₁ y₁} {f₂ : zHom Z I x₂ y₂}
    {g₁ : zHom Z I y₁' z₁} {g₂ : zHom Z I y₂ z₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (zComp Z I f₁ (zComp Z I (zEqToHom Z I hmid) g₁)) (zComp Z I f₂ g₂) := by
  subst hx hy hz hmid; cases hf; cases hg; simp

/-- Two compositions in `Z I` inserted with middle `zEqToHom` transports are heterogeneously equal
when their endpoints and factors are heterogeneously equal. -/
theorem zComp_eqToHom_heq_both {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x₁ x₂ y₁ y₁' y₂ y₂' z₁ z₂ : B}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) (h₁ : y₁ = y₁') (h₂ : y₂ = y₂')
    {f₁ : zHom Z I x₁ y₁} {f₂ : zHom Z I x₂ y₂}
    {g₁ : zHom Z I y₁' z₁} {g₂ : zHom Z I y₂' z₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (zComp Z I f₁ (zComp Z I (zEqToHom Z I h₁) g₁))
      (zComp Z I f₂ (zComp Z I (zEqToHom Z I h₂) g₂)) := by
  subst hx hy hz h₁ h₂; cases hf; cases hg; rfl

private lemma zComp_eqToHom_assoc_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {w₁ w₂ x₁ x₁' x₂ x₂' y₁ y₁' y₂ y₂' z₁ z₂ : B}
    (hw : w₁ = w₂) (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (h₁ : x₁ = x₁') (h₂ : y₁ = y₁') (h₃ : x₂ = x₂') (h₄ : y₂ = y₂')
    {f₁ : zHom Z I w₁ x₁} {f₂ : zHom Z I w₂ x₂}
    {g₁ : zHom Z I x₁' y₁} {g₂ : zHom Z I x₂' y₂}
    {k₁ : zHom Z I y₁' z₁} {k₂ : zHom Z I y₂' z₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hk : HEq k₁ k₂) :
    HEq (zComp Z I (zComp Z I f₁ (zComp Z I (zEqToHom Z I h₁) g₁))
          (zComp Z I (zEqToHom Z I h₂) k₁))
      (zComp Z I f₂ (zComp Z I (zEqToHom Z I h₃)
          (zComp Z I g₂ (zComp Z I (zEqToHom Z I h₄) k₂)))) := by
  subst hw hx hy hz h₁ h₂ h₃ h₄; cases hf; cases hg; cases hk; simp [zComp_assoc]

private lemma zInv_zComp_eqToHom_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x₁ x₂ y₁ y₂ z : B} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : y₁ = z)
    {f₁ : zHom Z I x₁ y₁} {f₂ : zHom Z I x₂ y₂} (hf : HEq f₁ f₂) :
    HEq (zComp Z I (zInv Z I f₁) (zComp Z I (zEqToHom Z I hx) f₂)) (zId Z I z) := by
  subst hx hy hz; cases hf; simp

private lemma zComp_zInv_eqToHom_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x₁ x₂ y₁ y₂ z : B} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : x₁ = z)
    {f₁ : zHom Z I x₁ y₁} {f₂ : zHom Z I x₂ y₂} (hf : HEq f₁ f₂) :
    HEq (zComp Z I f₁ (zComp Z I (zEqToHom Z I hy) (zInv Z I f₂))) (zId Z I z) := by
  subst hx hy hz; cases hf; simp

end GroupoidFamilyHelpers

section ObjectiveSkeletons

/-- An objective $n$-skeleton $\mathcal{T}_n$ over a family `Z : Fin n → Groupoid B`, assigning a
base object in `B` to each vertex of $S_n$ and an arrow of `Z I` to each oriented $X_I$-edge. -/
structure ObjectiveSkeleton {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) :
    Type max u v where
  /-- Base object assigned to each vertex `u : Fin n → Bool` of $S_n$. -/
  vertex : (Fin n → Bool) → B
  /-- Arrow in `Z I` assigned to the oriented $X_I$-edge from `u` (`u I = false`) to
  `Function.update u I true`. -/
  edge : ∀ (I : Fin n) (u : Fin n → Bool), u I = false →
    zHom Z I (vertex u) (vertex (Function.update u I true))

namespace ObjectiveSkeleton

/-- Heterogeneous extensionality for `ObjectiveSkeleton`. -/
theorem ext_heq {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {s t : ObjectiveSkeleton Z} (hv : ∀ u, s.vertex u = t.vertex u)
    (he : ∀ (I : Fin n) (u : Fin n → Bool) (hu : u I = false),
      HEq (s.edge I u hu) (t.edge I u hu)) : s = t := by
  have hv' : s.vertex = t.vertex := funext hv
  rcases s with ⟨vs, es⟩
  rcases t with ⟨vt, et⟩
  dsimp only at hv' he
  subst hv'
  congr
  funext I u hu
  exact eq_of_heq (he I u hu)

/-- Extensionality for `ObjectiveSkeleton` modulo `zEqToHom` conjugation on edges. -/
theorem ext_eqToHom {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {s t : ObjectiveSkeleton Z} (hv : ∀ u, s.vertex u = t.vertex u)
    (he : ∀ (I : Fin n) (u : Fin n → Bool) (hu : u I = false),
      s.edge I u hu = zComp Z I (zEqToHom Z I (hv u))
        (zComp Z I (t.edge I u hu) (zEqToHom Z I (hv (Function.update u I true)).symm))) :
    s = t := by
  refine ext_heq hv fun I u hu ↦ ?_
  rw [he I u hu]
  exact zEqToHom_sandwich_heq Z I (hv u) (hv (Function.update u I true)).symm (t.edge I u hu)

/-- Heterogeneous congruence of `ObjectiveSkeleton.edge` along equal indices and vertices. -/
theorem edge_congr_heq {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) {I I' : Fin n} (hI : I = I')
    {u u' : Fin n → Bool} (hu : u = u') (h1 : u I = false) (h2 : u' I' = false) :
    HEq (s.edge I u h1) (s.edge I' u' h2) := by
  subst hI hu; rfl

/-- The $2^n$-tuple $\mathcal{W} : \mathrm{Fin}(2^n) \to \mathcal{B}$ of vertex objects induced by
the big-endian binary ordering `binaryOrderEquiv n`. -/
def tuple {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) : Fin (2 ^ n) → B :=
  fun k ↦ s.vertex (binaryOrderEquiv n k)

/-- Definitional expansion of `ObjectiveSkeleton.tuple`. -/
theorem tuple_def {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) : s.tuple = fun k ↦ s.vertex (binaryOrderEquiv n k) := by rfl

@[simp]
theorem tuple_apply {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) (k : Fin (2 ^ n)) :
    s.tuple k = s.vertex (binaryOrderEquiv n k) := by rfl

/-- Expresses `ObjectiveSkeleton.vertex` in terms of `ObjectiveSkeleton.tuple` via
`(binaryOrderEquiv n).symm`. -/
theorem vertex_eq_tuple_symm {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) (u : Fin n → Bool) :
    s.vertex u = s.tuple ((binaryOrderEquiv n).symm u) := by
  rw [tuple_apply, Equiv.apply_symm_apply]

/-- Construct an `ObjectiveSkeleton` from a $2^n$-tuple `W : Fin (2 ^ n) → B` and a choice of
arrows along every directed `AdjFromAt` edge. -/
def ofTuple {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (W : Fin (2 ^ n) → B)
    (arr : ∀ (a b : Fin (2 ^ n)) (I : Fin n),
      AdjFromAt I (binaryOrderEquiv n a) (binaryOrderEquiv n b) → zHom Z I (W a) (W b)) :
    ObjectiveSkeleton Z where
  vertex u := W ((binaryOrderEquiv n).symm u)
  edge I u hu :=
    arr ((binaryOrderEquiv n).symm u) ((binaryOrderEquiv n).symm (Function.update u I true)) I
      (by simpa only [Equiv.apply_symm_apply] using adjFromAt_update hu)

/-- Definitional expansion of `ObjectiveSkeleton.ofTuple`. -/
theorem ofTuple_def {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (W : Fin (2 ^ n) → B)
    (arr : ∀ (a b : Fin (2 ^ n)) (I : Fin n),
      AdjFromAt I (binaryOrderEquiv n a) (binaryOrderEquiv n b) → zHom Z I (W a) (W b)) :
    ofTuple Z W arr =
      { vertex := fun u ↦ W ((binaryOrderEquiv n).symm u)
        edge := fun I u hu ↦
          arr ((binaryOrderEquiv n).symm u) ((binaryOrderEquiv n).symm (Function.update u I true))
            I (by simpa only [Equiv.apply_symm_apply] using adjFromAt_update hu) } := by rfl

@[simp]
theorem ofTuple_vertex {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (W : Fin (2 ^ n) → B)
    (arr : ∀ (a b : Fin (2 ^ n)) (I : Fin n),
      AdjFromAt I (binaryOrderEquiv n a) (binaryOrderEquiv n b) → zHom Z I (W a) (W b))
    (u : Fin n → Bool) :
    (ofTuple Z W arr).vertex u = W ((binaryOrderEquiv n).symm u) := by rfl

@[simp]
theorem ofTuple_tuple {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (W : Fin (2 ^ n) → B)
    (arr : ∀ (a b : Fin (2 ^ n)) (I : Fin n),
      AdjFromAt I (binaryOrderEquiv n a) (binaryOrderEquiv n b) → zHom Z I (W a) (W b)) :
    (ofTuple Z W arr).tuple = W := by
  ext k; rw [tuple_apply, ofTuple_vertex, Equiv.symm_apply_apply]

/-- Weighted-digraph edge embedding $g : S_n \to \mathcal{W} \times \mathcal{P}_{\mathcal{W}
\times \mathcal{W}}$ sending each oriented edge of $S_n$ to its indexed source entry, endpoint
entry pair, coordinate class, and chosen groupoid arrow. -/
noncomputable def edgeMap {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) (e : orientedSkeletonEdges n) :
    Fin (2 ^ n) × Σ p : Fin (2 ^ n) × Fin (2 ^ n),
      Σ I : Fin n, zHom Z I (s.tuple p.1) (s.tuple p.2) :=
  let I : Fin n := Classical.choose (adjFrom_iff.mp (mem_orientedSkeletonEdges_iff.mp e.2))
  let hI : AdjFromAt I e.1.1 e.1.2 :=
    Classical.choose_spec (adjFrom_iff.mp (mem_orientedSkeletonEdges_iff.mp e.2))
  let huv := adjFromAt_iff_eq_update.mp hI
  let a : Fin (2 ^ n) := (binaryOrderEquiv n).symm e.1.1
  let b : Fin (2 ^ n) := (binaryOrderEquiv n).symm e.1.2
  let arr : zHom Z I (s.tuple a) (s.tuple b) :=
    zComp Z I (zEqToHom Z I (s.vertex_eq_tuple_symm e.1.1).symm)
      (zComp Z I (s.edge I e.1.1 huv.1)
        (zEqToHom Z I ((congrArg s.vertex huv.2.symm).trans (s.vertex_eq_tuple_symm e.1.2))))
  (a, ⟨(a, b), ⟨I, arr⟩⟩)

/-- The weighted-digraph edge embedding `ObjectiveSkeleton.edgeMap` is injective even when distinct
entries of `s.tuple` take the same value in `B`. -/
theorem edgeMap_injective {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) : Function.Injective s.edgeMap := by
  intro e₁ e₂ h
  have hp : ((s.edgeMap e₁).2.1 : Fin (2 ^ n) × Fin (2 ^ n)) = (s.edgeMap e₂).2.1 :=
    congrArg (fun x ↦ x.2.1) h
  change ((binaryOrderEquiv n).symm e₁.1.1, (binaryOrderEquiv n).symm e₁.1.2) =
    ((binaryOrderEquiv n).symm e₂.1.1, (binaryOrderEquiv n).symm e₂.1.2) at hp
  have ha : e₁.1.1 = e₂.1.1 :=
    (binaryOrderEquiv n).symm.injective (congrArg Prod.fst hp)
  have hb : e₁.1.2 = e₂.1.2 :=
    (binaryOrderEquiv n).symm.injective (congrArg Prod.snd hp)
  exact Subtype.ext (Prod.ext ha hb)

private lemma edgeMap_val_heq {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {W₁ W₂ : Fin (2 ^ n) → B} (hW : W₁ = W₂)
    {x₁ : Fin (2 ^ n) × Σ p : Fin (2 ^ n) × Fin (2 ^ n),
      Σ I : Fin n, zHom Z I (W₁ p.1) (W₁ p.2)}
    {x₂ : Fin (2 ^ n) × Σ p : Fin (2 ^ n) × Fin (2 ^ n),
      Σ I : Fin n, zHom Z I (W₂ p.1) (W₂ p.2)}
    (hx : HEq x₁ x₂) : HEq x₁.2.2.2 x₂.2.2.2 := by
  subst hW
  cases eq_of_heq hx
  rfl

/-- An `ObjectiveSkeleton` is uniquely determined by its vertex tuple and its `edgeMap` values. -/
theorem eq_of_tuple_eq_of_edgeMap_heq {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {s t : ObjectiveSkeleton Z} (htuple : s.tuple = t.tuple)
    (hedge : ∀ e : orientedSkeletonEdges n, HEq (s.edgeMap e) (t.edgeMap e)) : s = t := by
  refine ext_heq (fun u ↦ ?_) (fun I u hu ↦ ?_)
  · rw [vertex_eq_tuple_symm, vertex_eq_tuple_symm, htuple]
  · let e : orientedSkeletonEdges n :=
      ⟨(u, Function.update u I true), mem_orientedSkeletonEdges_iff.mpr
        (adjFrom_iff.mpr ⟨I, adjFromAt_update hu⟩)⟩
    let I' : Fin n := Classical.choose (adjFrom_iff.mp (mem_orientedSkeletonEdges_iff.mp e.2))
    have hspec : AdjFromAt I' e.1.1 e.1.2 :=
      Classical.choose_spec (adjFrom_iff.mp (mem_orientedSkeletonEdges_iff.mp e.2))
    have hI : I' = I := adjFromAt_unique hspec (adjFromAt_update hu)
    have hu' : u I' = false := (adjFromAt_iff_eq_update.mp hspec).1
    have he1 : HEq (s.edgeMap e).2.2.2 (s.edge I u hu) :=
      (zEqToHom_sandwich_heq Z I' _ _ (s.edge I' u hu')).trans
        (ObjectiveSkeleton.edge_congr_heq s hI rfl hu' hu)
    have he2 : HEq (t.edgeMap e).2.2.2 (t.edge I u hu) :=
      (zEqToHom_sandwich_heq Z I' _ _ (t.edge I' u hu')).trans
        (ObjectiveSkeleton.edge_congr_heq t hI rfl hu' hu)
    have hmid : HEq (s.edgeMap e).2.2.2 (t.edgeMap e).2.2.2 :=
      edgeMap_val_heq htuple (hedge e)
    exact he1.symm.trans (hmid.trans he2)

end ObjectiveSkeleton

private lemma zNonempty_hom_of_isPreconnected {B : Type u} {n : ℕ}
    (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    (h : @IsPreconnected B (Z I).toCategory) (x y : B) : Nonempty (zHom Z I x y) := by
  let instC : Category.{v} B := (Z I).toCategory
  let instG : IsGroupoid B :=
    ⟨fun {a b} f ↦ ⟨⟨(Z I).inv f, (Z I).comp_inv f, (Z I).inv_comp f⟩⟩⟩
  exact (@Groupoid.isPreconnected_iff_forall_nonempty_hom B instC instG).mp h x y

/-- If each groupoid `Z I` is preconnected (transitive on `B`), every $2^n$-tuple
`W : Fin (2 ^ n) → B` admits an `ObjectiveSkeleton` with `s.tuple = W`. -/
theorem exists_objectiveSkeleton_of_isPreconnected {B : Type u} {n : ℕ}
    (Z : Fin n → Groupoid.{v, u} B)
    (hconn : ∀ I : Fin n, @IsPreconnected B (Z I).toCategory) (W : Fin (2 ^ n) → B) :
    ∃ s : ObjectiveSkeleton Z, s.tuple = W := by
  classical
  let arr : ∀ (a b : Fin (2 ^ n)) (I : Fin n),
      AdjFromAt I (binaryOrderEquiv n a) (binaryOrderEquiv n b) → zHom Z I (W a) (W b) :=
    fun a b I _ ↦ Classical.choice (zNonempty_hom_of_isPreconnected Z I (hconn I) (W a) (W b))
  exact ⟨ObjectiveSkeleton.ofTuple Z W arr, ObjectiveSkeleton.ofTuple_tuple Z W arr⟩

/-- If at least one groupoid `Z I` fails to be preconnected, there exists a $2^n$-tuple
`W : Fin (2 ^ n) → B` admitting no `ObjectiveSkeleton` with `s.tuple = W`. -/
theorem exists_tuple_not_objectiveSkeleton_of_not_isPreconnected {B : Type u} {n : ℕ}
    (Z : Fin n → Groupoid.{v, u} B)
    (hnot : ∃ I : Fin n, ¬ @IsPreconnected B (Z I).toCategory) :
    ∃ W : Fin (2 ^ n) → B, ∀ s : ObjectiveSkeleton Z, s.tuple ≠ W := by
  obtain ⟨I, hI⟩ := hnot
  let instC : Category.{v} B := (Z I).toCategory
  let instG : IsGroupoid B :=
    ⟨fun {a b} f ↦ ⟨⟨(Z I).inv f, (Z I).comp_inv f, (Z I).inv_comp f⟩⟩⟩
  have hnot_all : ¬ ∀ x y : B, Nonempty (zHom Z I x y) := fun h ↦
    hI ((@Groupoid.isPreconnected_iff_forall_nonempty_hom B instC instG).mpr h)
  push Not at hnot_all
  obtain ⟨x, y, hxy⟩ := hnot_all
  let W : Fin (2 ^ n) → B := fun k ↦ if binaryOrderEquiv n k I then y else x
  refine ⟨W, fun s hs ↦ ?_⟩
  have hx : s.vertex (originVertex n) = x := by
    rw [ObjectiveSkeleton.vertex_eq_tuple_symm, hs]
    dsimp only [W]
    rw [Equiv.apply_symm_apply, originVertex_apply]
    rfl
  have hy : s.vertex (Function.update (originVertex n) I true) = y := by
    rw [ObjectiveSkeleton.vertex_eq_tuple_symm, hs]
    dsimp only [W]
    rw [Equiv.apply_symm_apply, Function.update_self]
    rfl
  exact hxy.false ((hx ▸ hy ▸ s.edge I (originVertex n) (originVertex_apply n I) : zHom Z I x y))

end ObjectiveSkeletons

section DirectionalGroupoids

private lemma insertCoord_update_succAbove {n : ℕ} (I : Fin (n + 1)) (b : Bool)
    (u : Fin n → Bool) (k : Fin n) (c : Bool) :
    Function.update (insertCoord I b u) (I.succAbove k) c =
      insertCoord I b (Function.update u k c) := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove I j with rfl | ⟨m, rfl⟩
  · simp
  · by_cases hm : m = k
    · subst hm; simp
    · simp [Fin.succAbove_right_injective.ne hm, hm]

private lemma update_insertCoord_self {n : ℕ} (I : Fin (n + 1)) (b c : Bool)
    (u : Fin n → Bool) :
    Function.update (insertCoord I b u) I c = insertCoord I c u := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove I j with rfl | ⟨m, rfl⟩
  · simp
  · simp

private def facetProj {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (b : Bool) (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) :
    ObjectiveSkeleton (Z ∘ I.succAbove) where
  vertex u := s.vertex (insertCoord I b u)
  edge k u hu :=
    zComp Z (I.succAbove k)
      (s.edge (I.succAbove k) (insertCoord I b u) (by simpa using hu))
      (zEqToHom Z (I.succAbove k) (congrArg s.vertex (insertCoord_update_succAbove I b u k true)))

/-- The $I$-th source facet projection $\tilde{\alpha}_I(\mathcal{T}_{n+1}) =
\mathcal{T}_n^{I, 0}$ of an objective $(n + 1)$-skeleton. -/
def tildeAlpha {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) : ObjectiveSkeleton (Z ∘ I.succAbove) :=
  facetProj false I s

/-- The $I$-th target facet projection $\tilde{\beta}_I(\mathcal{T}_{n+1}) =
\mathcal{T}_n^{I, 1}$ of an objective $(n + 1)$-skeleton. -/
def tildeBeta {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) : ObjectiveSkeleton (Z ∘ I.succAbove) :=
  facetProj true I s

@[simp]
theorem tildeAlpha_vertex {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) (u : Fin n → Bool) :
    (tildeAlpha I s).vertex u = s.vertex (insertCoord I false u) := by rfl

@[simp]
theorem tildeBeta_vertex {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) (u : Fin n → Bool) :
    (tildeBeta I s).vertex u = s.vertex (insertCoord I true u) := by rfl

/-- Heterogeneous characterization of edges in `tildeAlpha I s`. -/
theorem tildeAlpha_edge_heq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) (k : Fin n) (u : Fin n → Bool) (hu : u k = false) :
    HEq ((tildeAlpha I s).edge k u hu)
      (s.edge (I.succAbove k) (insertCoord I false u) (by simpa using hu)) :=
  zComp_right_eqToHom_heq Z (I.succAbove k) _ _

/-- Heterogeneous characterization of edges in `tildeBeta I s`. -/
theorem tildeBeta_edge_heq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) (k : Fin n) (u : Fin n → Bool) (hu : u k = false) :
    HEq ((tildeBeta I s).edge k u hu)
      (s.edge (I.succAbove k) (insertCoord I true u) (by simpa using hu)) :=
  zComp_right_eqToHom_heq Z (I.succAbove k) _ _

/-- Vertex matching at the middle facet induced by `tildeBeta I t = tildeAlpha I s`. -/
theorem tildeBeta_eq_tildeAlpha_vertex_update {B : Type u} {n : ℕ}
    {Z : Fin (n + 1) → Groupoid.{v, u} B} {I : Fin (n + 1)} {s t : ObjectiveSkeleton Z}
    (h : tildeBeta I t = tildeAlpha I s) {x : Fin (n + 1) → Bool} (hx : x I = false) :
    t.vertex (Function.update x I true) = s.vertex x := by
  let u : Fin n → Bool := fun j ↦ x (I.succAbove j)
  have hx0 : insertCoord I false u = x := by rw [← hx, eq_insertCoord_self]
  have hx1 : insertCoord I true u = Function.update x I true := by
    rw [← update_insertCoord_self I false true u, hx0]
  have hv := congrArg (fun a ↦ a.vertex u) h
  simpa only [tildeBeta_vertex, tildeAlpha_vertex, hx0, hx1] using hv

private lemma update_eq_self_false {n : ℕ} {I K : Fin n} {x : Fin n → Bool}
    (hKI : K ≠ I) (hxI : x I = false) : (Function.update x K true) I = false := by
  rw [Function.update_of_ne hKI.symm, hxI]

private lemma update_ne_false {n : ℕ} {I K : Fin n} {x : Fin n → Bool}
    (hKI : K ≠ I) (hxI : x I ≠ false) : (Function.update x K true) I ≠ false := by
  rw [Function.update_of_ne hKI.symm]; exact hxI

/-- Composition `compAlong I s t h` ($\mathcal{T}_n \odot_I \mathcal{T}'_n$) of objective
$(n + 1)$-skeletons along coordinate class `I` when `tildeBeta I t = tildeAlpha I s`. -/
def compAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s t : ObjectiveSkeleton Z) (h : tildeBeta I t = tildeAlpha I s) :
    ObjectiveSkeleton Z where
  vertex x := if x I = false then t.vertex x else s.vertex x
  edge K x hx :=
    if hKI : K = I then
      have hxI : x I = false := hKI ▸ hx
      have hsrc : (if x I = false then t.vertex x else s.vertex x) = t.vertex x := ite_eq_left hxI
      have htgt : (if (Function.update x K true) I = false then
          t.vertex (Function.update x K true) else s.vertex (Function.update x K true)) =
          s.vertex (Function.update x K true) :=
        ite_eq_right (by simp [hKI])
      have hmid : t.vertex (Function.update x K true) = s.vertex x := by
        simpa [hKI] using tildeBeta_eq_tildeAlpha_vertex_update h hxI
      zComp Z K (zEqToHom Z K hsrc)
        (zComp Z K
          (zComp Z K (t.edge K x hx) (zComp Z K (zEqToHom Z K hmid) (s.edge K x hx)))
          (zEqToHom Z K htgt.symm))
    else
      if hxI : x I = false then
        zComp Z K (zEqToHom Z K (ite_eq_left hxI))
          (zComp Z K (t.edge K x hx)
            (zEqToHom Z K (ite_eq_left (update_eq_self_false hKI hxI)).symm))
      else
        zComp Z K (zEqToHom Z K (ite_eq_right hxI))
          (zComp Z K (s.edge K x hx)
            (zEqToHom Z K (ite_eq_right (update_ne_false hKI hxI)).symm))

@[simp]
theorem compAlong_vertex {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s t : ObjectiveSkeleton Z) (h : tildeBeta I t = tildeAlpha I s)
    (x : Fin (n + 1) → Bool) :
    (compAlong I s t h).vertex x = if x I = false then t.vertex x else s.vertex x := by rfl

/-- Heterogeneous characterization of `I`-edges in `compAlong I s t h`. -/
theorem compAlong_edge_eq_heq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s t : ObjectiveSkeleton Z) (h : tildeBeta I t = tildeAlpha I s)
    {K : Fin (n + 1)} (hKI : K = I) (x : Fin (n + 1) → Bool) (hx : x K = false) :
    HEq ((compAlong I s t h).edge K x hx)
      (zComp Z K (t.edge K x hx)
        (zComp Z K (zEqToHom Z K (by simpa [hKI] using
          tildeBeta_eq_tildeAlpha_vertex_update h (hKI ▸ hx))) (s.edge K x hx))) := by
  dsimp only [compAlong]
  rw [dite_eq_left hKI]
  exact zEqToHom_sandwich_heq Z K _ _ _

/-- Heterogeneous characterization of `K ≠ I` edges on the `false` `I`-facet of `compAlong`. -/
theorem compAlong_edge_ne_false_heq {B : Type u} {n : ℕ}
    {Z : Fin (n + 1) → Groupoid.{v, u} B} (I : Fin (n + 1)) (s t : ObjectiveSkeleton Z)
    (h : tildeBeta I t = tildeAlpha I s) {K : Fin (n + 1)} (hKI : K ≠ I)
    {x : Fin (n + 1) → Bool} (hx : x K = false) (hxI : x I = false) :
    HEq ((compAlong I s t h).edge K x hx) (t.edge K x hx) := by
  dsimp only [compAlong]
  rw [dite_eq_right hKI, dite_eq_left hxI]
  exact zEqToHom_sandwich_heq Z K _ _ _

/-- Heterogeneous characterization of `K ≠ I` edges on the `true` `I`-facet of `compAlong`. -/
theorem compAlong_edge_ne_true_heq {B : Type u} {n : ℕ}
    {Z : Fin (n + 1) → Groupoid.{v, u} B} (I : Fin (n + 1)) (s t : ObjectiveSkeleton Z)
    (h : tildeBeta I t = tildeAlpha I s) {K : Fin (n + 1)} (hKI : K ≠ I)
    {x : Fin (n + 1) → Bool} (hx : x K = false) (hxI : x I ≠ false) :
    HEq ((compAlong I s t h).edge K x hx) (s.edge K x hx) := by
  dsimp only [compAlong]
  rw [dite_eq_right hKI, dite_eq_right hxI]
  exact zEqToHom_sandwich_heq Z K _ _ _

/-- The $I$-th source facet of `compAlong I s t h` is `tildeAlpha I t`. -/
@[simp]
theorem tildeAlpha_compAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s t : ObjectiveSkeleton Z) (h : tildeBeta I t = tildeAlpha I s) :
    tildeAlpha I (compAlong I s t h) = tildeAlpha I t := by
  refine ObjectiveSkeleton.ext_heq (fun u ↦ by simp) (fun k u hu ↦ ?_)
  have h1 := tildeAlpha_edge_heq I (compAlong I s t h) k u hu
  have h2 := compAlong_edge_ne_false_heq I s t h (Fin.succAbove_ne I k)
    (by simpa using hu) (insertCoord_apply_self I false u)
  have h3 := tildeAlpha_edge_heq I t k u hu
  exact h1.trans (h2.trans h3.symm)

/-- The $I$-th target facet of `compAlong I s t h` is `tildeBeta I s`. -/
@[simp]
theorem tildeBeta_compAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s t : ObjectiveSkeleton Z) (h : tildeBeta I t = tildeAlpha I s) :
    tildeBeta I (compAlong I s t h) = tildeBeta I s := by
  refine ObjectiveSkeleton.ext_heq (fun u ↦ by simp) (fun k u hu ↦ ?_)
  have h1 := tildeBeta_edge_heq I (compAlong I s t h) k u hu
  have hux : (insertCoord I true u) (I.succAbove k) = false := by simpa using hu
  have huI : (insertCoord I true u) I ≠ false := by simp [insertCoord_apply_self]
  have h2 := compAlong_edge_ne_true_heq I s t h (Fin.succAbove_ne I k) hux huI
  have h3 := tildeBeta_edge_heq I s k u hu
  exact h1.trans (h2.trans h3.symm)

private lemma idAlong_update_succAbove {n : ℕ} (I K : Fin (n + 1))
    (hKI : K ≠ I) (x : Fin (n + 1) → Bool) :
    (fun j : Fin n ↦ (Function.update x K true) (I.succAbove j)) =
      Function.update (fun j : Fin n ↦ x (I.succAbove j))
        ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) true := by
  ext j
  let k : Fin n := (finSuccAboveEquiv I).symm ⟨K, hKI⟩
  change (Function.update x K true) (I.succAbove j) =
    Function.update (fun j ↦ x (I.succAbove j)) k true j
  have hk : I.succAbove k = K :=
    congrArg Subtype.val ((finSuccAboveEquiv I).apply_symm_apply ⟨K, hKI⟩)
  by_cases hjk : j = k
  · rw [hjk, hk, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hjk, Function.update_of_ne]
    intro heq
    exact hjk (Fin.succAbove_right_injective (heq.trans hk.symm))

/-- The identity $(n + 1)$-skeleton along direction `I` on an $n$-skeleton `A`. -/
def idAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (A : ObjectiveSkeleton (Z ∘ I.succAbove)) : ObjectiveSkeleton Z where
  vertex x := A.vertex (fun j ↦ x (I.succAbove j))
  edge K x hx :=
    if hKI : K = I then
      zEqToHom Z K (congrArg A.vertex (funext fun j ↦
        (Function.update_of_ne (hKI ▸ Fin.succAbove_ne I j) true x).symm))
    else
      let k : Fin n := (finSuccAboveEquiv I).symm ⟨K, hKI⟩
      have hk : I.succAbove k = K :=
        congrArg Subtype.val ((finSuccAboveEquiv I).apply_symm_apply ⟨K, hKI⟩)
      have huk : (fun j ↦ x (I.succAbove j)) k = false := by simpa only [hk] using hx
      zComp Z K (zCast Z hk (A.edge k (fun j ↦ x (I.succAbove j)) huk))
        (zEqToHom Z K (congrArg A.vertex (idAlong_update_succAbove I K hKI x).symm))

@[simp]
theorem idAlong_vertex {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (A : ObjectiveSkeleton (Z ∘ I.succAbove)) (x : Fin (n + 1) → Bool) :
    (idAlong I A).vertex x = A.vertex (fun j ↦ x (I.succAbove j)) := by rfl

private lemma idAlong_edge_eq_heq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (A : ObjectiveSkeleton (Z ∘ I.succAbove))
    {K : Fin (n + 1)} (hKI : K = I) (x : Fin (n + 1) → Bool) (hx : x K = false) :
    HEq ((idAlong I A).edge K x hx) (zId Z K ((idAlong I A).vertex x)) := by
  dsimp only [idAlong]
  rw [dite_eq_left hKI]
  exact zEqToHom_heq_zId Z K _

private lemma idAlong_edge_ne_heq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (A : ObjectiveSkeleton (Z ∘ I.succAbove))
    {K : Fin (n + 1)} (hKI : K ≠ I) (x : Fin (n + 1) → Bool) (hx : x K = false)
    (hk : I.succAbove ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) = K :=
      congrArg Subtype.val ((finSuccAboveEquiv I).apply_symm_apply ⟨K, hKI⟩)) :
    HEq ((idAlong I A).edge K x hx)
      (A.edge ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) (fun j ↦ x (I.succAbove j))
        (by simpa only [hk] using hx)) := by
  dsimp only [idAlong]
  rw [dite_eq_right hKI]
  let k : Fin n := (finSuccAboveEquiv I).symm ⟨K, hKI⟩
  have huk : (fun j ↦ x (I.succAbove j)) k = false := by dsimp only [k]; rw [hk]; exact hx
  exact (zComp_right_eqToHom_heq Z K _ _).trans (zCast_heq Z hk (A.edge k _ huk))

private lemma idAlong_edge_succAbove_heq {B : Type u} {n : ℕ}
    {Z : Fin (n + 1) → Groupoid.{v, u} B} (I : Fin (n + 1))
    (A : ObjectiveSkeleton (Z ∘ I.succAbove)) (m : Fin n) (x : Fin (n + 1) → Bool)
    (hx : x (I.succAbove m) = false) :
    HEq ((idAlong I A).edge (I.succAbove m) x hx)
      (A.edge m (fun j ↦ x (I.succAbove j)) hx) := by
  have h1 := idAlong_edge_ne_heq I A (Fin.succAbove_ne I m) x hx
  have hm : (finSuccAboveEquiv I).symm ⟨I.succAbove m, Fin.succAbove_ne I m⟩ = m :=
    (finSuccAboveEquiv I).symm_apply_apply m
  have huk : (fun j ↦ x (I.succAbove j))
      ((finSuccAboveEquiv I).symm ⟨I.succAbove m, Fin.succAbove_ne I m⟩) = false := by
    rw [hm]; exact hx
  exact h1.trans (ObjectiveSkeleton.edge_congr_heq A hm rfl huk hx)

@[simp]
theorem tildeAlpha_idAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (A : ObjectiveSkeleton (Z ∘ I.succAbove)) :
    tildeAlpha I (idAlong I A) = A := by
  refine ObjectiveSkeleton.ext_heq (fun u ↦ by simp) (fun k u hu ↦ ?_)
  have h1 := tildeAlpha_edge_heq I (idAlong I A) k u hu
  have hu' : (insertCoord I false u) (I.succAbove k) = false := by simpa using hu
  have h2 := idAlong_edge_succAbove_heq I A k (insertCoord I false u) hu'
  have hs : (fun j ↦ (insertCoord I false u) (I.succAbove j)) = u := by
    ext j; exact insertCoord_apply_succAbove I false u j
  exact h1.trans (h2.trans (ObjectiveSkeleton.edge_congr_heq A rfl hs hu' hu))

@[simp]
theorem tildeBeta_idAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (A : ObjectiveSkeleton (Z ∘ I.succAbove)) :
    tildeBeta I (idAlong I A) = A := by
  refine ObjectiveSkeleton.ext_heq (fun u ↦ by simp) (fun k u hu ↦ ?_)
  have h1 := tildeBeta_edge_heq I (idAlong I A) k u hu
  have hu' : (insertCoord I true u) (I.succAbove k) = false := by simpa using hu
  have h2 := idAlong_edge_succAbove_heq I A k (insertCoord I true u) hu'
  have hs : (fun j ↦ (insertCoord I true u) (I.succAbove j)) = u := by
    ext j; exact insertCoord_apply_succAbove I true u j
  exact h1.trans (h2.trans (ObjectiveSkeleton.edge_congr_heq A rfl hs hu' hu))

private def flipCoord {n : ℕ} (I : Fin (n + 1)) (x : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Function.update x I (!x I)

private lemma flipCoord_update_eq {n : ℕ} {I K : Fin (n + 1)} (hKI : K = I)
    {x : Fin (n + 1) → Bool} (hx : x K = false) :
    flipCoord I x = Function.update x K true ∧ flipCoord I (Function.update x K true) = x := by
  subst hKI
  refine ⟨by simp [flipCoord, hx], ?_⟩
  ext j
  by_cases hj : j = K
  · subst hj; simp [flipCoord, hx]
  · simp [flipCoord, hj]

private lemma flipCoord_update_ne {n : ℕ} {I K : Fin (n + 1)} (hKI : K ≠ I)
    (x : Fin (n + 1) → Bool) :
    flipCoord I (Function.update x K true) = Function.update (flipCoord I x) K true := by
  ext j
  by_cases hjI : j = I
  · subst hjI; simp [flipCoord, Function.update_of_ne hKI.symm]
  · by_cases hjK : j = K
    · subst hjK; simp [flipCoord, hjI]
    · simp [flipCoord, hjI, hjK]

/-- The groupoid inverse `invAlong I s` of an objective $(n + 1)$-skeleton `s` along `I`. -/
def invAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) : ObjectiveSkeleton Z where
  vertex x := s.vertex (flipCoord I x)
  edge K x hx :=
    if hKI : K = I then
      have hfl := flipCoord_update_eq hKI hx
      zComp Z K (zEqToHom Z K (congrArg s.vertex hfl.1))
        (zComp Z K (zInv Z K (s.edge K x hx)) (zEqToHom Z K (congrArg s.vertex hfl.2.symm)))
    else
      have hx' : flipCoord I x K = false := by
        simpa only [flipCoord, Function.update_of_ne hKI] using hx
      zComp Z K (s.edge K (flipCoord I x) hx')
        (zEqToHom Z K (congrArg s.vertex (flipCoord_update_ne hKI x).symm))

@[simp]
theorem invAlong_vertex {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) (x : Fin (n + 1) → Bool) :
    (invAlong I s).vertex x = s.vertex (Function.update x I (!x I)) := by rfl

/-- Heterogeneous characterization of `I`-edges in `invAlong I s`. -/
theorem invAlong_edge_eq_heq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) {K : Fin (n + 1)} (hKI : K = I)
    (x : Fin (n + 1) → Bool) (hx : x K = false) :
    HEq ((invAlong I s).edge K x hx) (zInv Z K (s.edge K x hx)) := by
  dsimp only [invAlong]
  rw [dite_eq_left hKI]
  exact zEqToHom_sandwich_heq Z K _ _ _

/-- Heterogeneous characterization of `K ≠ I` edges in `invAlong I s`. -/
theorem invAlong_edge_ne_heq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) {K : Fin (n + 1)} (hKI : K ≠ I)
    (x : Fin (n + 1) → Bool) (hx : x K = false) :
    HEq ((invAlong I s).edge K x hx)
      (s.edge K (Function.update x I (!x I))
        (by simpa only [Function.update_of_ne hKI] using hx)) := by
  dsimp only [invAlong]
  rw [dite_eq_right hKI]
  exact zComp_right_eqToHom_heq Z K _ _

@[simp]
theorem tildeAlpha_invAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) :
    tildeAlpha I (invAlong I s) = tildeBeta I s := by
  refine ObjectiveSkeleton.ext_heq (fun u ↦ ?_) (fun k u hu ↦ ?_)
  · simp [update_insertCoord_self]
  · have h1 := tildeAlpha_edge_heq I (invAlong I s) k u hu
    have hu1 : (insertCoord I false u) (I.succAbove k) = false := by simpa using hu
    have hu2 : (insertCoord I true u) (I.succAbove k) = false := by simpa using hu
    have h2 := invAlong_edge_ne_heq I s (Fin.succAbove_ne I k) (insertCoord I false u) hu1
    have hfl : Function.update (insertCoord I false u) I (!(insertCoord I false u) I) =
        insertCoord I true u := by
      simp [update_insertCoord_self]
    have h3 := ObjectiveSkeleton.edge_congr_heq s rfl hfl
      (by simpa only [Function.update_of_ne (Fin.succAbove_ne I k)] using hu1) hu2
    exact h1.trans (h2.trans (h3.trans (tildeBeta_edge_heq I s k u hu).symm))

@[simp]
theorem tildeBeta_invAlong {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) :
    tildeBeta I (invAlong I s) = tildeAlpha I s := by
  refine ObjectiveSkeleton.ext_heq (fun u ↦ ?_) (fun k u hu ↦ ?_)
  · simp [update_insertCoord_self]
  · have h1 := tildeBeta_edge_heq I (invAlong I s) k u hu
    have hu1 : (insertCoord I true u) (I.succAbove k) = false := by simpa using hu
    have hu2 : (insertCoord I false u) (I.succAbove k) = false := by simpa using hu
    have h2 := invAlong_edge_ne_heq I s (Fin.succAbove_ne I k) (insertCoord I true u) hu1
    have hfl : Function.update (insertCoord I true u) I (!(insertCoord I true u) I) =
        insertCoord I false u := by
      simp [update_insertCoord_self]
    have h3 := ObjectiveSkeleton.edge_congr_heq s rfl hfl
      (by simpa only [Function.update_of_ne (Fin.succAbove_ne I k)] using hu1) hu2
    exact h1.trans (h2.trans (h3.trans (tildeAlpha_edge_heq I s k u hu).symm))

/-- Left unit law for `compAlong` along direction `I`. -/
theorem compAlong_id_left {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) :
    compAlong I s (idAlong I (tildeAlpha I s)) (tildeBeta_idAlong I (tildeAlpha I s)) = s := by
  refine ObjectiveSkeleton.ext_heq (fun x ↦ ?_) (fun K x hx ↦ ?_)
  · by_cases hxI : x I = false
    · rw [compAlong_vertex, ite_eq_left hxI, idAlong_vertex, tildeAlpha_vertex, ← hxI,
        eq_insertCoord_self]
    · rw [compAlong_vertex, ite_eq_right hxI]
  · by_cases hKI : K = I
    · have h1 := compAlong_edge_eq_heq I s (idAlong I (tildeAlpha I s))
        (tildeBeta_idAlong I (tildeAlpha I s)) hKI x hx
      have h2 := idAlong_edge_eq_heq I (tildeAlpha I s) hKI x hx
      have hx_id : (idAlong I (tildeAlpha I s)).vertex x =
          (idAlong I (tildeAlpha I s)).vertex (Function.update x K true) := by
        refine congrArg (tildeAlpha I s).vertex (funext fun j ↦ ?_)
        exact (Function.update_of_ne (fun h ↦ Fin.succAbove_ne I j (h.trans hKI)) true x).symm
      exact h1.trans (zId_zComp_eqToHom_heq Z K hx_id _ h2 (s.edge K x hx))
    · by_cases hxI : x I = false
      · have h1 := compAlong_edge_ne_false_heq I s (idAlong I (tildeAlpha I s))
          (tildeBeta_idAlong I (tildeAlpha I s)) hKI hx hxI
        have h2 := idAlong_edge_ne_heq I (tildeAlpha I s) hKI x hx
        have hm : I.succAbove ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) = K :=
          congrArg Subtype.val ((finSuccAboveEquiv I).apply_symm_apply ⟨K, hKI⟩)
        have hx_sub : (fun j ↦ x (I.succAbove j)) ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) =
            false := by
          simpa only [hm] using hx
        have h3 := tildeAlpha_edge_heq I s ((finSuccAboveEquiv I).symm ⟨K, hKI⟩)
          (fun j ↦ x (I.succAbove j)) hx_sub
        have hu_eq : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
          rw [← hxI, eq_insertCoord_self]
        have h4 := ObjectiveSkeleton.edge_congr_heq s hm hu_eq (by simpa using hx_sub) hx
        exact h1.trans (h2.trans (h3.trans h4))
      · exact compAlong_edge_ne_true_heq I s (idAlong I (tildeAlpha I s))
          (tildeBeta_idAlong I (tildeAlpha I s)) hKI hx hxI

/-- Right unit law for `compAlong` along direction `I`. -/
theorem compAlong_id_right {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) :
    compAlong I (idAlong I (tildeBeta I s)) s (tildeAlpha_idAlong I (tildeBeta I s)).symm =
      s := by
  refine ObjectiveSkeleton.ext_heq (fun x ↦ ?_) (fun K x hx ↦ ?_)
  · by_cases hxI : x I = false
    · rw [compAlong_vertex, ite_eq_left hxI]
    · have hxI' : x I = true := Bool.eq_true_of_not_eq_false hxI
      rw [compAlong_vertex, ite_eq_right hxI, idAlong_vertex, tildeBeta_vertex, ← hxI',
        eq_insertCoord_self]
  · by_cases hKI : K = I
    · have h1 := compAlong_edge_eq_heq I (idAlong I (tildeBeta I s)) s
        (tildeAlpha_idAlong I (tildeBeta I s)).symm hKI x hx
      have h2 := idAlong_edge_eq_heq I (tildeBeta I s) hKI x hx
      have hy_id : (idAlong I (tildeBeta I s)).vertex x =
          (idAlong I (tildeBeta I s)).vertex (Function.update x K true) := by
        refine congrArg (tildeBeta I s).vertex (funext fun j ↦ ?_)
        exact (Function.update_of_ne (fun h ↦ Fin.succAbove_ne I j (h.trans hKI)) true x).symm
      exact h1.trans (zComp_zId_eqToHom_heq Z K hy_id _ (s.edge K x hx) h2)
    · by_cases hxI : x I = false
      · exact compAlong_edge_ne_false_heq I (idAlong I (tildeBeta I s)) s
          (tildeAlpha_idAlong I (tildeBeta I s)).symm hKI hx hxI
      · have hxI' : x I = true := Bool.eq_true_of_not_eq_false hxI
        have h1 := compAlong_edge_ne_true_heq I (idAlong I (tildeBeta I s)) s
          (tildeAlpha_idAlong I (tildeBeta I s)).symm hKI hx hxI
        have h2 := idAlong_edge_ne_heq I (tildeBeta I s) hKI x hx
        have hm : I.succAbove ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) = K :=
          congrArg Subtype.val ((finSuccAboveEquiv I).apply_symm_apply ⟨K, hKI⟩)
        have hx_sub : (fun j ↦ x (I.succAbove j)) ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) =
            false := by
          simpa only [hm] using hx
        have h3 := tildeBeta_edge_heq I s ((finSuccAboveEquiv I).symm ⟨K, hKI⟩)
          (fun j ↦ x (I.succAbove j)) hx_sub
        have hu_eq : insertCoord I true (fun j ↦ x (I.succAbove j)) = x := by
          have h := eq_insertCoord_self I x; rwa [hxI'] at h
        have h4 := ObjectiveSkeleton.edge_congr_heq s hm hu_eq (by simpa using hx_sub) hx
        exact h1.trans (h2.trans (h3.trans h4))

/-- Associativity law for `compAlong` along direction `I`. -/
theorem compAlong_assoc {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s₁ s₂ s₃ : ObjectiveSkeleton Z)
    (h₁₂ : tildeBeta I s₁ = tildeAlpha I s₂) (h₂₃ : tildeBeta I s₂ = tildeAlpha I s₃)
    (h₁₂₃ : tildeBeta I (compAlong I s₂ s₁ h₁₂) = tildeAlpha I s₃)
    (h₁₂₃' : tildeBeta I s₁ = tildeAlpha I (compAlong I s₃ s₂ h₂₃)) :
    compAlong I s₃ (compAlong I s₂ s₁ h₁₂) h₁₂₃ =
      compAlong I (compAlong I s₃ s₂ h₂₃) s₁ h₁₂₃' := by
  refine ObjectiveSkeleton.ext_heq (fun x ↦ by cases hxI : x I <;> simp [hxI]) (fun K x hx ↦ ?_)
  by_cases hKI : K = I
  · have hL := compAlong_edge_eq_heq I s₃ (compAlong I s₂ s₁ h₁₂) h₁₂₃ hKI x hx
    have hL1 := compAlong_edge_eq_heq I s₂ s₁ h₁₂ hKI x hx
    have hR := compAlong_edge_eq_heq I (compAlong I s₃ s₂ h₂₃) s₁ h₁₂₃' hKI x hx
    have hR2 := compAlong_edge_eq_heq I s₃ s₂ h₂₃ hKI x hx
    have hxI : x I = false := hKI ▸ hx
    have huxI : (Function.update x K true) I = true := by simp [hKI]
    have h₁₂_v : s₁.vertex (Function.update x K true) = s₂.vertex x := by
      simpa [hKI] using tildeBeta_eq_tildeAlpha_vertex_update h₁₂ hxI
    have h₂₃_v : s₂.vertex (Function.update x K true) = s₃.vertex x := by
      simpa [hKI] using tildeBeta_eq_tildeAlpha_vertex_update h₂₃ hxI
    have hx12 : (compAlong I s₂ s₁ h₁₂).vertex x = s₁.vertex x := by
      rw [compAlong_vertex, ite_eq_left hxI]
    have hy12 : (compAlong I s₂ s₁ h₁₂).vertex (Function.update x K true) =
        s₂.vertex (Function.update x K true) := by
      rw [compAlong_vertex, ite_eq_right (by simp [huxI])]
    have hx23 : (compAlong I s₃ s₂ h₂₃).vertex x = s₂.vertex x := by
      rw [compAlong_vertex, ite_eq_left hxI]
    have hy23 : (compAlong I s₃ s₂ h₂₃).vertex (Function.update x K true) =
        s₃.vertex (Function.update x K true) := by
      rw [compAlong_vertex, ite_eq_right (by simp [huxI])]
    have hL' : HEq ((compAlong I s₃ (compAlong I s₂ s₁ h₁₂) h₁₂₃).edge K x hx)
        (zComp Z K (zComp Z K (s₁.edge K x hx)
          (zComp Z K (zEqToHom Z K h₁₂_v) (s₂.edge K x hx)))
          (zComp Z K (zEqToHom Z K h₂₃_v) (s₃.edge K x hx))) :=
      hL.trans (zComp_eqToHom_heq_both Z K hx12 hy12 rfl _ h₂₃_v hL1 HEq.rfl)
    have hR' : HEq ((compAlong I (compAlong I s₃ s₂ h₂₃) s₁ h₁₂₃').edge K x hx)
        (zComp Z K (s₁.edge K x hx) (zComp Z K (zEqToHom Z K h₁₂_v)
          (zComp Z K (s₂.edge K x hx) (zComp Z K (zEqToHom Z K h₂₃_v) (s₃.edge K x hx))))) :=
      hR.trans (zComp_eqToHom_heq_both Z K rfl rfl hy23 _ h₁₂_v HEq.rfl hR2)
    exact hL'.trans ((zComp_eqToHom_assoc_heq Z K rfl rfl rfl rfl h₁₂_v h₂₃_v h₁₂_v h₂₃_v
      HEq.rfl HEq.rfl HEq.rfl).trans hR'.symm)
  · by_cases hxI : x I = false
    · exact (compAlong_edge_ne_false_heq I s₃ (compAlong I s₂ s₁ h₁₂) h₁₂₃ hKI hx hxI).trans
        ((compAlong_edge_ne_false_heq I s₂ s₁ h₁₂ hKI hx hxI).trans
          (compAlong_edge_ne_false_heq I (compAlong I s₃ s₂ h₂₃) s₁ h₁₂₃' hKI hx hxI).symm)
    · exact (compAlong_edge_ne_true_heq I s₃ (compAlong I s₂ s₁ h₁₂) h₁₂₃ hKI hx hxI).trans
        ((compAlong_edge_ne_true_heq I (compAlong I s₃ s₂ h₂₃) s₁ h₁₂₃' hKI hx hxI).trans
          (compAlong_edge_ne_true_heq I s₃ s₂ h₂₃ hKI hx hxI)).symm

/-- Left inverse law for `compAlong` and `invAlong` along direction `I`. -/
theorem compAlong_inv_left {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) :
    compAlong I s (invAlong I s) (tildeBeta_invAlong I s) = idAlong I (tildeBeta I s) := by
  refine ObjectiveSkeleton.ext_heq (fun x ↦ ?_) (fun K x hx ↦ ?_)
  · by_cases hxI : x I = false
    · have heq_x : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
        have h := eq_insertCoord_self I x; rwa [hxI] at h
      have hfl : Function.update x I (!x I) =
          insertCoord I true (fun j ↦ x (I.succAbove j)) := by
        rw [hxI, Bool.not_false, ← update_insertCoord_self I false true, heq_x]
      rw [compAlong_vertex, ite_eq_left hxI, invAlong_vertex, idAlong_vertex, tildeBeta_vertex,
        hfl]
    · have hxI' : x I = true := Bool.eq_true_of_not_eq_false hxI
      have heq_x : insertCoord I true (fun j ↦ x (I.succAbove j)) = x := by
        have h := eq_insertCoord_self I x; rwa [hxI'] at h
      rw [compAlong_vertex, ite_eq_right hxI, idAlong_vertex, tildeBeta_vertex, heq_x]
  · by_cases hKI : K = I
    · have h1 := compAlong_edge_eq_heq I s (invAlong I s) (tildeBeta_invAlong I s) hKI x hx
      have h2 := invAlong_edge_eq_heq I s hKI x hx
      have h3 := idAlong_edge_eq_heq I (tildeBeta I s) hKI x hx
      have hxI : x I = false := hKI ▸ hx
      have heq_x : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
        have h := eq_insertCoord_self I x; rwa [hxI] at h
      have hup_id : Function.update x K true =
          insertCoord I true (fun j ↦ x (I.succAbove j)) := by
        rw [hKI, ← update_insertCoord_self I false true, heq_x]
      have hv1 : (invAlong I s).vertex x = s.vertex (Function.update x K true) := by
        rw [invAlong_vertex, hKI, hxI, Bool.not_false]
      have hv2 : (invAlong I s).vertex (Function.update x K true) = s.vertex x := by
        rw [invAlong_vertex, hKI, Function.update_self, Bool.not_true]
        exact congrArg s.vertex (by ext j; by_cases hj : j = I <;>
          simp [hj, hxI, Function.update_of_ne])
      have hfl : (invAlong I s).vertex x = (idAlong I (tildeBeta I s)).vertex x := by
        rw [hv1, idAlong_vertex, tildeBeta_vertex, hup_id]
      have hmid := zComp_eqToHom_heq_both Z K hv1 hv2 rfl hv2 rfl h2
        (HEq.rfl : HEq (s.edge K x hx) (s.edge K x hx))
      have hinv := zInv_zComp_eqToHom_heq Z K rfl rfl (hv1.symm.trans hfl)
        (f₁ := s.edge K x hx) HEq.rfl
      exact h1.trans (hmid.trans (hinv.trans h3.symm))
    · have h2 := idAlong_edge_ne_heq I (tildeBeta I s) hKI x hx
      have hm : I.succAbove ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) = K :=
        congrArg Subtype.val ((finSuccAboveEquiv I).apply_symm_apply ⟨K, hKI⟩)
      have hx_sub : (fun j ↦ x (I.succAbove j)) ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) =
          false := by
        simpa only [hm] using hx
      have h3 := tildeBeta_edge_heq I s ((finSuccAboveEquiv I).symm ⟨K, hKI⟩)
        (fun j ↦ x (I.succAbove j)) hx_sub
      by_cases hxI : x I = false
      · have h1 := compAlong_edge_ne_false_heq I s (invAlong I s) (tildeBeta_invAlong I s) hKI
          hx hxI
        have h1' := invAlong_edge_ne_heq I s hKI x hx
        have heq_x : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
          have h := eq_insertCoord_self I x; rwa [hxI] at h
        have hfl : Function.update x I (!x I) =
            insertCoord I true (fun j ↦ x (I.succAbove j)) := by
          rw [hxI, Bool.not_false, ← update_insertCoord_self I false true, heq_x]
        have h4 := ObjectiveSkeleton.edge_congr_heq s hm.symm hfl
          (by simpa only [Function.update_of_ne hKI] using hx) (by simpa using hx_sub)
        exact h1.trans (h1'.trans (h4.trans (h2.trans h3).symm))
      · have hxI' : x I = true := Bool.eq_true_of_not_eq_false hxI
        have h1 := compAlong_edge_ne_true_heq I s (invAlong I s) (tildeBeta_invAlong I s) hKI
          hx hxI
        have hu_eq : x = insertCoord I true (fun j ↦ x (I.succAbove j)) := by
          have h := eq_insertCoord_self I x; rw [hxI'] at h; exact h.symm
        have h4 := ObjectiveSkeleton.edge_congr_heq s hm.symm hu_eq hx (by simpa using hx_sub)
        exact h1.trans (h4.trans (h2.trans h3).symm)

/-- Right inverse law for `compAlong` and `invAlong` along direction `I`. -/
theorem compAlong_inv_right {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton Z) :
    compAlong I (invAlong I s) s (tildeAlpha_invAlong I s).symm = idAlong I (tildeAlpha I s) := by
  refine ObjectiveSkeleton.ext_heq (fun x ↦ ?_) (fun K x hx ↦ ?_)
  · by_cases hxI : x I = false
    · have heq_x : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
        have h := eq_insertCoord_self I x; rwa [hxI] at h
      rw [compAlong_vertex, ite_eq_left hxI, idAlong_vertex, tildeAlpha_vertex, heq_x]
    · have hxI' : x I = true := Bool.eq_true_of_not_eq_false hxI
      have heq_x : insertCoord I true (fun j ↦ x (I.succAbove j)) = x := by
        have h := eq_insertCoord_self I x; rwa [hxI'] at h
      have hfl : Function.update x I (!x I) =
          insertCoord I false (fun j ↦ x (I.succAbove j)) := by
        rw [hxI', Bool.not_true, ← update_insertCoord_self I true false, heq_x]
      rw [compAlong_vertex, ite_eq_right hxI, invAlong_vertex, idAlong_vertex, tildeAlpha_vertex,
        hfl]
  · by_cases hKI : K = I
    · have h1 := compAlong_edge_eq_heq I (invAlong I s) s
        (tildeAlpha_invAlong I s).symm hKI x hx
      have h2 := invAlong_edge_eq_heq I s hKI x hx
      have h3 := idAlong_edge_eq_heq I (tildeAlpha I s) hKI x hx
      have hxI : x I = false := hKI ▸ hx
      have heq_x : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
        have h := eq_insertCoord_self I x; rwa [hxI] at h
      have hvx : s.vertex x = (idAlong I (tildeAlpha I s)).vertex x := by
        rw [idAlong_vertex, tildeAlpha_vertex, heq_x]
      have hv1 : (invAlong I s).vertex x = s.vertex (Function.update x K true) := by
        rw [invAlong_vertex, hKI, hxI, Bool.not_false]
      have hv2 : (invAlong I s).vertex (Function.update x K true) = s.vertex x := by
        rw [invAlong_vertex, hKI, Function.update_self, Bool.not_true]
        exact congrArg s.vertex (by ext j; by_cases hj : j = I <;>
          simp [hj, hxI, Function.update_of_ne])
      have hmid := zComp_eqToHom_heq_both Z K rfl rfl hv2 hv1.symm rfl
        (HEq.rfl : HEq (s.edge K x hx) (s.edge K x hx)) h2
      have hinv := zComp_zInv_eqToHom_heq Z K rfl rfl hvx (f₁ := s.edge K x hx) HEq.rfl
      exact h1.trans (hmid.trans (hinv.trans h3.symm))
    · have h2 := idAlong_edge_ne_heq I (tildeAlpha I s) hKI x hx
      have hm : I.succAbove ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) = K :=
        congrArg Subtype.val ((finSuccAboveEquiv I).apply_symm_apply ⟨K, hKI⟩)
      have hx_sub : (fun j ↦ x (I.succAbove j)) ((finSuccAboveEquiv I).symm ⟨K, hKI⟩) =
          false := by
        simpa only [hm] using hx
      have h3 := tildeAlpha_edge_heq I s ((finSuccAboveEquiv I).symm ⟨K, hKI⟩)
        (fun j ↦ x (I.succAbove j)) hx_sub
      by_cases hxI : x I = false
      · have h1 := compAlong_edge_ne_false_heq I (invAlong I s) s
          (tildeAlpha_invAlong I s).symm hKI hx hxI
        have hu_eq : x = insertCoord I false (fun j ↦ x (I.succAbove j)) := by
          have h := eq_insertCoord_self I x; rw [hxI] at h; exact h.symm
        have h4 := ObjectiveSkeleton.edge_congr_heq s hm.symm hu_eq hx (by simpa using hx_sub)
        exact h1.trans (h4.trans (h2.trans h3).symm)
      · have hxI' : x I = true := Bool.eq_true_of_not_eq_false hxI
        have h1 := compAlong_edge_ne_true_heq I (invAlong I s) s
          (tildeAlpha_invAlong I s).symm hKI hx hxI
        have h1' := invAlong_edge_ne_heq I s hKI x hx
        have heq_x : insertCoord I true (fun j ↦ x (I.succAbove j)) = x := by
          have h := eq_insertCoord_self I x; rwa [hxI'] at h
        have hfl : Function.update x I (!x I) =
            insertCoord I false (fun j ↦ x (I.succAbove j)) := by
          rw [hxI', Bool.not_true, ← update_insertCoord_self I true false, heq_x]
        have h4 := ObjectiveSkeleton.edge_congr_heq s hm.symm hfl
          (by simpa only [Function.update_of_ne hKI] using hx) (by simpa using hx_sub)
        exact h1.trans (h1'.trans (h4.trans (h2.trans h3).symm))

/-- Right congruence for `compAlong` under equality of the right-hand skeleton factor. -/
theorem compAlong_congr_right {B : Type u} {n : ℕ}
    {Z : Fin (n + 1) → Groupoid.{v, u} B} (I : Fin (n + 1)) (s : ObjectiveSkeleton Z)
    {t₁ t₂ : ObjectiveSkeleton Z} (ht : t₁ = t₂)
    (h₁ : tildeBeta I t₁ = tildeAlpha I s) (h₂ : tildeBeta I t₂ = tildeAlpha I s) :
    compAlong I s t₁ h₁ = compAlong I s t₂ h₂ := by
  subst ht; rfl

/-- Left congruence for `compAlong` under equality of the left-hand skeleton factor. -/
theorem compAlong_congr_left {B : Type u} {n : ℕ}
    {Z : Fin (n + 1) → Groupoid.{v, u} B} (I : Fin (n + 1)) {s₁ s₂ : ObjectiveSkeleton Z}
    (t : ObjectiveSkeleton Z) (hs : s₁ = s₂)
    (h₁ : tildeBeta I t = tildeAlpha I s₁) (h₂ : tildeBeta I t = tildeAlpha I s₂) :
    compAlong I s₁ t h₁ = compAlong I s₂ t h₂ := by
  subst hs; rfl

/-- Object wrapper for the `I`-th directional groupoid structure on $(n + 1)$-skeletons over
`tildeAlpha I` and `tildeBeta I`. -/
@[ext]
structure DirSkeletonObj {B : Type u} {n : ℕ} (Z : Fin (n + 1) → Groupoid.{v, u} B)
    (I : Fin (n + 1)) : Type max u v where
  /-- Underlying $n$-skeleton serving as source/target facet. -/
  as : ObjectiveSkeleton (Z ∘ I.succAbove)

namespace DirSkeletonObj

/-- The `I`-th directional `CategoryTheory.Groupoid` structure with morphisms
`{s : ObjectiveSkeleton Z // tildeAlpha I s = A.as ∧ tildeBeta I s = B.as}` and composition
given by `compAlong I`. -/
instance instGroupoid {B : Type u} {n : ℕ} (Z : Fin (n + 1) → Groupoid.{v, u} B)
    (I : Fin (n + 1)) : Groupoid.{max u v, max u v} (DirSkeletonObj Z I) where
  Hom A C := {s : ObjectiveSkeleton Z // tildeAlpha I s = A.as ∧ tildeBeta I s = C.as}
  id A := ⟨idAlong I A.as, tildeAlpha_idAlong I A.as, tildeBeta_idAlong I A.as⟩
  comp f g := ⟨compAlong I g.1 f.1 (f.2.2.trans g.2.1.symm),
    (tildeAlpha_compAlong I g.1 f.1 _).trans f.2.1,
    (tildeBeta_compAlong I g.1 f.1 _).trans g.2.2⟩
  inv f := ⟨invAlong I f.1,
    (tildeAlpha_invAlong I f.1).trans f.2.2,
    (tildeBeta_invAlong I f.1).trans f.2.1⟩
  id_comp f := Subtype.ext <|
    (compAlong_congr_right I f.1 (congrArg (idAlong I) f.2.1.symm) _ _).trans
      (compAlong_id_left I f.1)
  comp_id f := Subtype.ext <|
    (compAlong_congr_left I f.1 (congrArg (idAlong I) f.2.2.symm) _ _).trans
      (compAlong_id_right I f.1)
  assoc f g h := Subtype.ext (compAlong_assoc I f.1 g.1 h.1 _ _ _ _)
  inv_comp f := Subtype.ext <|
    (compAlong_inv_left I f.1).trans (congrArg (idAlong I) f.2.2)
  comp_inv f := Subtype.ext <|
    (compAlong_inv_right I f.1).trans (congrArg (idAlong I) f.2.1)

end DirSkeletonObj

end DirectionalGroupoids

section InterchangeLaw

private lemma edge_insertCoord_heq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    {J : Fin (n + 1)} {a b : ObjectiveSkeleton Z} (h : tildeBeta J a = tildeAlpha J b)
    (m : Fin n) (u : Fin n → Bool) (hm : u m = false) :
    HEq (a.edge (J.succAbove m) (insertCoord J true u) (by simpa using hm))
      (b.edge (J.succAbove m) (insertCoord J false u) (by simpa using hm)) := by
  have he : HEq ((tildeBeta J a).edge m u hm) ((tildeAlpha J b).edge m u hm) := by rw [h]
  exact (tildeBeta_edge_heq J a m u hm).symm.trans (he.trans (tildeAlpha_edge_heq J b m u hm))

private lemma edge_insertCoord_heq_of_ne {B : Type u} {n : ℕ}
    {Z : Fin (n + 1) → Groupoid.{v, u} B} {J K : Fin (n + 1)} (hKJ : K ≠ J)
    {a b : ObjectiveSkeleton Z} (h : tildeBeta J a = tildeAlpha J b)
    (u : Fin n → Bool) (h1 : (insertCoord J true u) K = false)
    (h2 : (insertCoord J false u) K = false) :
    HEq (a.edge K (insertCoord J true u) h1) (b.edge K (insertCoord J false u) h2) := by
  let m : Fin n := (finSuccAboveEquiv J).symm ⟨K, hKJ⟩
  have hm : J.succAbove m = K :=
    congrArg Subtype.val ((finSuccAboveEquiv J).apply_symm_apply ⟨K, hKJ⟩)
  have hum : u m = false := by simpa only [← hm, insertCoord_apply_succAbove] using h1
  have h1' : (insertCoord J true u) (J.succAbove m) = false := by
    simpa only [insertCoord_apply_succAbove] using hum
  have h2' : (insertCoord J false u) (J.succAbove m) = false := by
    simpa only [insertCoord_apply_succAbove] using hum
  exact (ObjectiveSkeleton.edge_congr_heq a hm.symm rfl h1 h1').trans
    ((edge_insertCoord_heq h m u hum).trans
      (ObjectiveSkeleton.edge_congr_heq b hm rfl h2' h2))

/-- Outer `J`-composability condition for the interchange law when `I ≠ J`. -/
theorem compAlong_interchange_left {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    {I J : Fin (n + 1)} (hIJ : I ≠ J) (s s' s'' s''' : ObjectiveSkeleton Z)
    (hI₁ : tildeBeta I s' = tildeAlpha I s) (hI₂ : tildeBeta I s''' = tildeAlpha I s'')
    (hJ₁ : tildeBeta J s'' = tildeAlpha J s) (hJ₂ : tildeBeta J s''' = tildeAlpha J s') :
    tildeBeta J (compAlong I s'' s''' hI₂) = tildeAlpha J (compAlong I s s' hI₁) := by
  refine ObjectiveSkeleton.ext_heq (fun u ↦ ?_) (fun m u hm ↦ ?_)
  · let k : Fin n := (finSuccAboveEquiv J).symm ⟨I, hIJ⟩
    have hk : J.succAbove k = I :=
      congrArg Subtype.val ((finSuccAboveEquiv J).apply_symm_apply ⟨I, hIJ⟩)
    simp only [tildeBeta_vertex, tildeAlpha_vertex, compAlong_vertex, ← hk,
      insertCoord_apply_succAbove]
    by_cases huk : u k = false
    · simpa [huk] using congrArg (fun x ↦ x.vertex u) hJ₂
    · simpa [huk] using congrArg (fun x ↦ x.vertex u) hJ₁
  · let K := J.succAbove m
    have hKJ : K ≠ J := Fin.succAbove_ne J m
    have hL := tildeBeta_edge_heq J (compAlong I s'' s''' hI₂) m u hm
    have hR := tildeAlpha_edge_heq J (compAlong I s s' hI₁) m u hm
    by_cases hKI : K = I
    · have hm1 : (insertCoord J true u) K = false := by simpa [K] using hm
      have hm2 : (insertCoord J false u) K = false := by simpa [K] using hm
      have hL1 := compAlong_edge_eq_heq I s'' s''' hI₂ hKI (insertCoord J true u) hm1
      have hR1 := compAlong_edge_eq_heq I s s' hI₁ hKI (insertCoord J false u) hm2
      have he1 := edge_insertCoord_heq_of_ne hKJ hJ₂ u hm1 hm2
      have he2 := edge_insertCoord_heq_of_ne hKJ hJ₁ u hm1 hm2
      have hvJ₂ : s'''.vertex (insertCoord J true u) = s'.vertex (insertCoord J false u) := by
        simpa only [tildeBeta_vertex, tildeAlpha_vertex] using congrArg (fun x ↦ x.vertex u) hJ₂
      have hvJ₂_up : s'''.vertex (Function.update (insertCoord J true u) K true) =
          s'.vertex (Function.update (insertCoord J false u) K true) := by
        have hv := congrArg (fun x ↦ x.vertex (Function.update u m true)) hJ₂
        simpa only [tildeBeta_vertex, tildeAlpha_vertex, ← insertCoord_update_succAbove] using hv
      have hvJ₁_up : s''.vertex (Function.update (insertCoord J true u) K true) =
          s.vertex (Function.update (insertCoord J false u) K true) := by
        have hv := congrArg (fun x ↦ x.vertex (Function.update u m true)) hJ₁
        simpa only [tildeBeta_vertex, tildeAlpha_vertex, ← insertCoord_update_succAbove] using hv
      exact hL.trans (hL1.trans ((zComp_eqToHom_heq_both Z K hvJ₂ hvJ₂_up hvJ₁_up _ _
        he1 he2).trans (hR1.symm.trans hR.symm)))
    · by_cases huI : (insertCoord J true u) I = false
      · have huI' : (insertCoord J false u) I = false := by
          let k : Fin n := (finSuccAboveEquiv J).symm ⟨I, hIJ⟩
          have hk : J.succAbove k = I :=
            congrArg Subtype.val ((finSuccAboveEquiv J).apply_symm_apply ⟨I, hIJ⟩)
          simpa [← hk] using huI
        have hL1 := compAlong_edge_ne_false_heq I s'' s''' hI₂ hKI
          (by simpa [K] using hm) huI
        have hR1 := compAlong_edge_ne_false_heq I s s' hI₁ hKI
          (by simpa [K] using hm) huI'
        exact hL.trans (hL1.trans ((edge_insertCoord_heq_of_ne hKJ hJ₂ u
          (by simpa [K] using hm) (by simpa [K] using hm)).trans (hR1.symm.trans hR.symm)))
      · have huI' : (insertCoord J false u) I ≠ false := by
          let k : Fin n := (finSuccAboveEquiv J).symm ⟨I, hIJ⟩
          have hk : J.succAbove k = I :=
            congrArg Subtype.val ((finSuccAboveEquiv J).apply_symm_apply ⟨I, hIJ⟩)
          simpa [← hk] using huI
        have hL1 := compAlong_edge_ne_true_heq I s'' s''' hI₂ hKI
          (by simpa [K] using hm) huI
        have hR1 := compAlong_edge_ne_true_heq I s s' hI₁ hKI
          (by simpa [K] using hm) huI'
        exact hL.trans (hL1.trans ((edge_insertCoord_heq_of_ne hKJ hJ₁ u
          (by simpa [K] using hm) (by simpa [K] using hm)).trans (hR1.symm.trans hR.symm)))

/-- Outer `I`-composability condition for the interchange law when `I ≠ J`. -/
theorem compAlong_interchange_right {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    {I J : Fin (n + 1)} (hIJ : I ≠ J) (s s' s'' s''' : ObjectiveSkeleton Z)
    (hI₁ : tildeBeta I s' = tildeAlpha I s) (hI₂ : tildeBeta I s''' = tildeAlpha I s'')
    (hJ₁ : tildeBeta J s'' = tildeAlpha J s) (hJ₂ : tildeBeta J s''' = tildeAlpha J s') :
    tildeBeta I (compAlong J s' s''' hJ₂) = tildeAlpha I (compAlong J s s'' hJ₁) :=
  compAlong_interchange_left hIJ.symm s s'' s' s''' hJ₁ hJ₂ hI₁ hI₂

/-- Middle-four interchange equality for `compAlong` given explicit outer composability proofs. -/
theorem compAlong_interchange_eq {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    {I J : Fin (n + 1)} (hIJ : I ≠ J) (s s' s'' s''' : ObjectiveSkeleton Z)
    (hI₁ : tildeBeta I s' = tildeAlpha I s) (hI₂ : tildeBeta I s''' = tildeAlpha I s'')
    (hJ₁ : tildeBeta J s'' = tildeAlpha J s) (hJ₂ : tildeBeta J s''' = tildeAlpha J s')
    (hL : tildeBeta J (compAlong I s'' s''' hI₂) = tildeAlpha J (compAlong I s s' hI₁))
    (hR : tildeBeta I (compAlong J s' s''' hJ₂) = tildeAlpha I (compAlong J s s'' hJ₁)) :
    compAlong J (compAlong I s s' hI₁) (compAlong I s'' s''' hI₂) hL =
      compAlong I (compAlong J s s'' hJ₁) (compAlong J s' s''' hJ₂) hR := by
  refine ObjectiveSkeleton.ext_heq (fun x ↦ by cases hxI : x I <;> cases hxJ : x J <;>
    simp [hxI, hxJ]) (fun K x hx ↦ ?_)
  by_cases hKI : K = I
  · have hKJ : K ≠ J := fun h ↦ hIJ (hKI.symm.trans h)
    have hR0 := compAlong_edge_eq_heq I (compAlong J s s'' hJ₁)
      (compAlong J s' s''' hJ₂) hR hKI x hx
    by_cases hxJ : x J = false
    · have hL0 := compAlong_edge_ne_false_heq J (compAlong I s s' hI₁)
        (compAlong I s'' s''' hI₂) hL hKJ hx hxJ
      have hL1 := compAlong_edge_eq_heq I s'' s''' hI₂ hKI x hx
      have hR1 := compAlong_edge_ne_false_heq J s' s''' hJ₂ hKJ hx hxJ
      have hR2 := compAlong_edge_ne_false_heq J s s'' hJ₁ hKJ hx hxJ
      have hx' : s'''.vertex x = (compAlong J s' s''' hJ₂).vertex x := by
        rw [compAlong_vertex, ite_eq_left hxJ]
      have hy' : s'''.vertex (Function.update x K true) =
          (compAlong J s' s''' hJ₂).vertex (Function.update x K true) := by
        rw [compAlong_vertex, ite_eq_left (update_eq_self_false hKJ hxJ)]
      have hz' : s''.vertex (Function.update x K true) =
          (compAlong J s s'' hJ₁).vertex (Function.update x K true) := by
        rw [compAlong_vertex, ite_eq_left (update_eq_self_false hKJ hxJ)]
      exact hL0.trans (hL1.trans ((zComp_eqToHom_heq_both Z K hx' hy' hz' _ _ hR1.symm
        hR2.symm).trans hR0.symm))
    · have hL0 := compAlong_edge_ne_true_heq J (compAlong I s s' hI₁)
        (compAlong I s'' s''' hI₂) hL hKJ hx hxJ
      have hL1 := compAlong_edge_eq_heq I s s' hI₁ hKI x hx
      have hR1 := compAlong_edge_ne_true_heq J s' s''' hJ₂ hKJ hx hxJ
      have hR2 := compAlong_edge_ne_true_heq J s s'' hJ₁ hKJ hx hxJ
      have hx' : s'.vertex x = (compAlong J s' s''' hJ₂).vertex x := by
        rw [compAlong_vertex, ite_eq_right hxJ]
      have hy' : s'.vertex (Function.update x K true) =
          (compAlong J s' s''' hJ₂).vertex (Function.update x K true) := by
        rw [compAlong_vertex, ite_eq_right (update_ne_false hKJ hxJ)]
      have hz' : s.vertex (Function.update x K true) =
          (compAlong J s s'' hJ₁).vertex (Function.update x K true) := by
        rw [compAlong_vertex, ite_eq_right (update_ne_false hKJ hxJ)]
      exact hL0.trans (hL1.trans ((zComp_eqToHom_heq_both Z K hx' hy' hz' _ _ hR1.symm
        hR2.symm).trans hR0.symm))
  · by_cases hKJ : K = J
    · have hL0 := compAlong_edge_eq_heq J (compAlong I s s' hI₁) (compAlong I s'' s''' hI₂)
        hL hKJ x hx
      by_cases hxI : x I = false
      · have hL1 := compAlong_edge_ne_false_heq I s'' s''' hI₂ hKI hx hxI
        have hL2 := compAlong_edge_ne_false_heq I s s' hI₁ hKI hx hxI
        have hR0 := compAlong_edge_ne_false_heq I (compAlong J s s'' hJ₁)
          (compAlong J s' s''' hJ₂) hR hKI hx hxI
        have hR1 := compAlong_edge_eq_heq J s' s''' hJ₂ hKJ x hx
        have hx' : (compAlong I s'' s''' hI₂).vertex x = s'''.vertex x := by
          rw [compAlong_vertex, ite_eq_left hxI]
        have hy' : (compAlong I s'' s''' hI₂).vertex (Function.update x K true) =
            s'''.vertex (Function.update x K true) := by
          rw [compAlong_vertex, ite_eq_left (update_eq_self_false hKI hxI)]
        have hz' : (compAlong I s s' hI₁).vertex (Function.update x K true) =
            s'.vertex (Function.update x K true) := by
          rw [compAlong_vertex, ite_eq_left (update_eq_self_false hKI hxI)]
        exact hL0.trans ((zComp_eqToHom_heq_both Z K hx' hy' hz' _ _ hL1 hL2).trans
          (hR1.symm.trans hR0.symm))
      · have hL1 := compAlong_edge_ne_true_heq I s'' s''' hI₂ hKI hx hxI
        have hL2 := compAlong_edge_ne_true_heq I s s' hI₁ hKI hx hxI
        have hR0 := compAlong_edge_ne_true_heq I (compAlong J s s'' hJ₁)
          (compAlong J s' s''' hJ₂) hR hKI hx hxI
        have hR1 := compAlong_edge_eq_heq J s s'' hJ₁ hKJ x hx
        have hx' : (compAlong I s'' s''' hI₂).vertex x = s''.vertex x := by
          rw [compAlong_vertex, ite_eq_right hxI]
        have hy' : (compAlong I s'' s''' hI₂).vertex (Function.update x K true) =
            s''.vertex (Function.update x K true) := by
          rw [compAlong_vertex, ite_eq_right (update_ne_false hKI hxI)]
        have hz' : (compAlong I s s' hI₁).vertex (Function.update x K true) =
            s.vertex (Function.update x K true) := by
          rw [compAlong_vertex, ite_eq_right (update_ne_false hKI hxI)]
        exact hL0.trans ((zComp_eqToHom_heq_both Z K hx' hy' hz' _ _ hL1 hL2).trans
          (hR1.symm.trans hR0.symm))
    · by_cases hxI : x I = false <;> by_cases hxJ : x J = false
      · exact (compAlong_edge_ne_false_heq J _ _ hL hKJ hx hxJ).trans
          ((compAlong_edge_ne_false_heq I _ _ hI₂ hKI hx hxI).trans
            ((compAlong_edge_ne_false_heq I _ _ hR hKI hx hxI).trans
              (compAlong_edge_ne_false_heq J _ _ hJ₂ hKJ hx hxJ)).symm)
      · exact (compAlong_edge_ne_true_heq J _ _ hL hKJ hx hxJ).trans
          ((compAlong_edge_ne_false_heq I _ _ hI₁ hKI hx hxI).trans
            ((compAlong_edge_ne_false_heq I _ _ hR hKI hx hxI).trans
              (compAlong_edge_ne_true_heq J _ _ hJ₂ hKJ hx hxJ)).symm)
      · exact (compAlong_edge_ne_false_heq J _ _ hL hKJ hx hxJ).trans
          ((compAlong_edge_ne_true_heq I _ _ hI₂ hKI hx hxI).trans
            ((compAlong_edge_ne_true_heq I _ _ hR hKI hx hxI).trans
              (compAlong_edge_ne_false_heq J _ _ hJ₁ hKJ hx hxJ)).symm)
      · exact (compAlong_edge_ne_true_heq J _ _ hL hKJ hx hxJ).trans
          ((compAlong_edge_ne_true_heq I _ _ hI₁ hKI hx hxI).trans
            ((compAlong_edge_ne_true_heq I _ _ hR hKI hx hxI).trans
              (compAlong_edge_ne_true_heq J _ _ hJ₁ hKJ hx hxJ)).symm)

/-- Full middle-four interchange law for `compAlong` along distinct directions `I ≠ J`, proving
both outer composability conditions and the interchange equality. -/
theorem compAlong_interchange {B : Type u} {n : ℕ} {Z : Fin (n + 1) → Groupoid.{v, u} B}
    {I J : Fin (n + 1)} (hIJ : I ≠ J) (s s' s'' s''' : ObjectiveSkeleton Z)
    (hI₁ : tildeBeta I s' = tildeAlpha I s) (hI₂ : tildeBeta I s''' = tildeAlpha I s'')
    (hJ₁ : tildeBeta J s'' = tildeAlpha J s) (hJ₂ : tildeBeta J s''' = tildeAlpha J s') :
    ∃ (hL : tildeBeta J (compAlong I s'' s''' hI₂) = tildeAlpha J (compAlong I s s' hI₁))
      (hR : tildeBeta I (compAlong J s' s''' hJ₂) = tildeAlpha I (compAlong J s s'' hJ₁)),
      compAlong J (compAlong I s s' hI₁) (compAlong I s'' s''' hI₂) hL =
        compAlong I (compAlong J s s'' hJ₁) (compAlong J s' s''' hJ₂) hR :=
  ⟨compAlong_interchange_left hIJ s s' s'' s''' hI₁ hI₂ hJ₁ hJ₂,
   compAlong_interchange_right hIJ s s' s'' s''' hI₁ hI₂ hJ₁ hJ₂,
   compAlong_interchange_eq hIJ s s' s'' s''' hI₁ hI₂ hJ₁ hJ₂ _ _⟩

end InterchangeLaw

end Papers.arxiv_2409_10730
