module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, David I. Spivak, "Polynomial
   Universes in Homotopy Type Theory", arXiv:2409.19176, https://arxiv.org/abs/2409.19176, DOI:
   https://doi.org/10.46298/entics.16885. Original paper copyright © C. Aberlé, D. Spivak (2025),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.PFun
public import Mathlib.Data.Part
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2409_19176.CompositionMonoidal

/-!
# Terminal Type-Universe Families, Partiality Monads, Rezk Completion, and Bishop Finite Sets

This module formalizes the ambient terminal family of univalent type universes `setUniverse`, the
proof-relevant partiality monad `propUniverse` on propositions, the Rezk completion `rezk p` of an
arbitrary polynomial functor `p` via image factorization in `CartPoly`, and the list polynomial
monad `listPoly` together with its Rezk completion `bishopFinUniverse` classifying Bishop finite
sets, following Aberlé and Spivak, *Polynomial Universes in Homotopy Type Theory*
(`arXiv:2409.19176`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.setUniverse`, `Papers.arxiv_2409_19176.isUnivalent_setUniverse`,
  `Papers.arxiv_2409_19176.Poly.toSetUniverse`,
  `Papers.arxiv_2409_19176.Poly.isCartesian_toSetUniverse`,
  `Papers.arxiv_2409_19176.Poly.classifies_setUniverse`,
  `Papers.arxiv_2409_19176.Poly.uniqueCartesianToSetUniverse`: the univalent universe of `Type κ`
  fibers and its universal Cartesian classification property making `{setUniverse.{κ}}` a terminal
  family in `CartPoly`.
* `Papers.arxiv_2409_19176.propUniverse`, `Papers.arxiv_2409_19176.isUnivalent_propUniverse`,
  `Papers.arxiv_2409_19176.propUniverseEvalEquivPart`,
  `Papers.arxiv_2409_19176.propUniverseKleisliEquivPFun`,
  `Papers.arxiv_2409_19176.propUnit`, `Papers.arxiv_2409_19176.propSigma`,
  `Papers.arxiv_2409_19176.propUniversePolyMonad`: the univalent universe of propositions,
  identification of its evaluation endofunctor with `Part` and its Kleisli morphisms with partial
  functions `A →. B`, closure under `⊤` and `Σ`, and induced polynomial monad structure.
* `Papers.arxiv_2409_19176.RezkCarrier`, `Papers.arxiv_2409_19176.rezk`,
  `Papers.arxiv_2409_19176.rezkProj`, `Papers.arxiv_2409_19176.rezkProj_essSurj`,
  `Papers.arxiv_2409_19176.rezkIncl`, `Papers.arxiv_2409_19176.rezkIncl_cancel_lensHomotopy`,
  `Papers.arxiv_2409_19176.rezkProj_comp_rezkIncl`,
  `Papers.arxiv_2409_19176.isUnivalent_of_cartesian_mono`,
  `Papers.arxiv_2409_19176.isUnivalent_rezk`: the Rezk completion of any polynomial functor, its
  image factorization `p ↠ rezk p ↣ setUniverse` in `CartPoly`, and univalence of subobjects of
  univalent universes.
* `Papers.arxiv_2409_19176.listPoly`, `Papers.arxiv_2409_19176.listPolyEvalEquivList`,
  `Papers.arxiv_2409_19176.not_isUnivalent_listPoly`, `Papers.arxiv_2409_19176.listUnit`,
  `Papers.arxiv_2409_19176.listMul`, `Papers.arxiv_2409_19176.listPolyMonad`: the discrete list
  polynomial functor, its evaluation equivalence with `List`, non-univalence, and Cartesian
  singleton/flattening monad structure.
* `Papers.arxiv_2409_19176.bishopFinUniverse`,
  `Papers.arxiv_2409_19176.isUnivalent_bishopFinUniverse`,
  `Papers.arxiv_2409_19176.mem_rezkCarrier_listPoly_iff`,
  `Papers.arxiv_2409_19176.exists_nontrivial_aut_bishopFinUniverse`,
  `Papers.arxiv_2409_19176.bishopFinUnit`, `Papers.arxiv_2409_19176.bishopFinSigma`,
  `Papers.arxiv_2409_19176.bishopFinPolyMonad`: the Rezk completion of `listPoly`, its
  characterization as the polynomial universe of Bishop finite sets (`Finite`), non-trivial
  permutation automorphisms, closure under `⊤` and `Σ`, and induced polynomial monad structure.

## Source correspondence

* Section 4 (`main.tex`, lines 758–771) & Section 5.2 footnote 5 (`main.tex`, line 981):
  `setUniverse`, `isUnivalent_setUniverse`, `Poly.toSetUniverse`, `Poly.isCartesian_toSetUniverse`,
  `Poly.classifies_setUniverse`, `Poly.uniqueCartesianToSetUniverse`.
* Section 5.1 (`main.tex`, lines 966–975): `propUniverse`, `isUnivalent_propUniverse`,
  `propUniverseEvalEquivPart`, `propUniverseKleisliEquivPFun`, `propUnit`, `propSigma`,
  `propUniversePolyMonad`.
* Section 5.2 (`main.tex`, lines 976–984): `RezkCarrier`, `rezk`, `rezkProj`, `rezkProj_essSurj`,
  `rezkIncl`, `rezkIncl_obj_injective`, `rezkIncl_map_bijective`, `rezkIncl_cancel_lensHomotopy`,
  `rezkProj_comp_rezkIncl`, `isUnivalent_of_cartesian_mono`, `isUnivalent_rezk`.
* Section 5.2, Example 5.1 (`main.tex`, lines 987–999): `listPoly`, `listPolyEvalEquivList`,
  `not_isUnivalent_listPoly`, `listUnit`, `listMul`, `listPolyMonad`, `bishopFinUniverse`,
  `isUnivalent_bishopFinUniverse`, `mem_rezkCarrier_listPoly_iff`,
  `exists_nontrivial_aut_bishopFinUniverse`, `bishopFinUnit`, `bishopFinSigma`,
  `bishopFinPolyMonad`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

/-! ### Terminal Family of Type Universes (`setUniverse`) -/

/-- The univalent polynomial universe `\sum_{X : \mathrm{Type}\ \kappa} y^X` of `κ`-small types and
type equivalences. -/
@[implicit_reducible]
def setUniverse.{κ} : Poly.{κ + 1, κ, κ} :=
  Poly.ofEquivFamily (Type κ) id

/-- Base groupoid of `setUniverse.{κ}`. -/
@[simp, grind =]
theorem setUniverse_A.{κ} :
    (setUniverse.{κ}).A = EquivFamilyCode (id : Type κ → Type κ) := rfl

/-- Fiber of `setUniverse.{κ}` at a code `X`. -/
@[grind =]
theorem setUniverse_B_obj.{κ} (X : EquivFamilyCode (id : Type κ → Type κ)) :
    (setUniverse.{κ}).B.obj X = X.code := rfl

/-- Fiber transport map of `setUniverse.{κ}` along an equivalence `e : X₁ ⟶ X₂`. -/
@[simp, grind =]
theorem setUniverse_B_map_apply.{κ} {X₁ X₂ : EquivFamilyCode (id : Type κ → Type κ)}
    (e : X₁ ⟶ X₂) (x : X₁.code) :
    (setUniverse.{κ}).B.map e x =
      DFunLike.coe (F := X₁.code ≃ X₂.code) e x := rfl

/-- Fiber transport equivalence of `setUniverse.{κ}` along `e : X₁ ⟶ X₂` is `e` itself. -/
@[simp, grind =]
theorem setUniverse_fiberEquiv.{κ} {X₁ X₂ : EquivFamilyCode (id : Type κ → Type κ)}
    (e : X₁ ⟶ X₂) :
    (setUniverse.{κ}).fiberEquiv e = e := rfl

/-- `setUniverse.{κ}` is a univalent polynomial universe. -/
theorem isUnivalent_setUniverse.{κ} : (setUniverse.{κ}).IsUnivalent :=
  Poly.isUnivalent_ofEquivFamily (Type κ) id

/-- Canonical classifying lens `p ⇆ setUniverse.{κ}` sending each position `a : p.A` to its fiber
`p.B.obj a`, each morphism `u : a₁ ⟶ a₂` to `p.fiberEquiv u`, and acting as the identity on fiber
directions. -/
def Poly.toSetUniverse.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : p ⇆ setUniverse.{κ} where
  onPos :=
    { obj a := ⟨p.B.obj a⟩
      map u := p.fiberEquiv u
      map_id a := p.fiberEquiv_id a
      map_comp u v := p.fiberEquiv_comp u v }
  onDir _ b := b
  onDir_natural _ _ := rfl

/-- Forward position of `Poly.toSetUniverse`. -/
@[simp, grind =]
theorem Poly.toSetUniverse_onPos_obj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) :
    p.toSetUniverse.onPos.obj a = ⟨p.B.obj a⟩ := rfl

/-- Morphism action of `Poly.toSetUniverse` on base positions. -/
@[simp, grind =]
theorem Poly.toSetUniverse_onPos_map.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A}
    (u : a₁ ⟶ a₂) :
    p.toSetUniverse.onPos.map u = p.fiberEquiv u := rfl

/-- Backward direction map of `Poly.toSetUniverse`. -/
@[simp, grind =]
theorem Poly.toSetUniverse_onDir.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) (b : p.B.obj a) :
    p.toSetUniverse.onDir a b = b := rfl

/-- The canonical classifying lens `p.toSetUniverse` is Cartesian. -/
theorem Poly.isCartesian_toSetUniverse.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    p.toSetUniverse.IsCartesian :=
  fun _ ↦ Function.bijective_id

/-- Every polynomial functor `p : Poly.{ℓ, m, κ}` is classified by `setUniverse.{κ}`. -/
theorem Poly.classifies_setUniverse.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    setUniverse.{κ}.Classifies p :=
  ⟨p.toSetUniverse, p.isCartesian_toSetUniverse⟩

/-- Every Cartesian lens `f : p ⇆ setUniverse.{κ}` admits a unique `LensHomotopy` to
`p.toSetUniverse`, witnessing that `{setUniverse.{κ}}` forms a terminal family of subterminal
objects in `CartPoly`. -/
@[implicit_reducible]
noncomputable def Poly.uniqueCartesianToSetUniverse.{ℓ, m, κ}
    {p : Poly.{ℓ, m, κ}} (f : p ⇆ setUniverse.{κ}) (hf : f.IsCartesian) :
    Unique (LensHomotopy f p.toSetUniverse) :=
  isUnivalent_setUniverse.uniqueLensHomotopy hf p.isCartesian_toSetUniverse

/-! ### Proof-Relevant Partiality Monad (`propUniverse`) -/

/-- The univalent polynomial universe of propositions `\sum_{\varphi : \mathrm{Prop}} y^\varphi`,
whose polynomial evaluation endofunctor is the partiality monad. -/
@[implicit_reducible]
def propUniverse : Poly.{0, 0, 0} :=
  Poly.ofEquivFamily Prop PLift

/-- Base groupoid of `propUniverse`. -/
@[simp, grind =]
theorem propUniverse_A : propUniverse.A = EquivFamilyCode (PLift : Prop → Type) := rfl

/-- Fiber of `propUniverse` at a proposition code `φ`. -/
@[grind =]
theorem propUniverse_B_obj (φ : EquivFamilyCode (PLift : Prop → Type)) :
    propUniverse.B.obj φ = PLift φ.code := rfl

/-- Fiber transport map of `propUniverse` along `e : φ₁ ⟶ φ₂`. -/
@[simp, grind =]
theorem propUniverse_B_map_apply {φ₁ φ₂ : EquivFamilyCode (PLift : Prop → Type)}
    (e : φ₁ ⟶ φ₂) (h : PLift φ₁.code) :
    propUniverse.B.map e h =
      DFunLike.coe (F := PLift φ₁.code ≃ PLift φ₂.code) e h := rfl

/-- Every hom-type in `propUniverse.A` is a subsingleton because `PLift` of a proposition has at
most one inhabitant. -/
instance instSubsingletonPropUniverseHom (φ₁ φ₂ : EquivFamilyCode (PLift : Prop → Type)) :
    Subsingleton (φ₁ ⟶ φ₂) where
  allEq e₁ e₂ :=
    let f₁ : PLift φ₁.code ≃ PLift φ₂.code := e₁
    let f₂ : PLift φ₁.code ≃ PLift φ₂.code := e₂
    Equiv.ext (f := f₁) (g := f₂) fun x ↦ by
      rcases f₁ x with ⟨_⟩
      rcases f₂ x with ⟨_⟩
      rfl

/-- `propUniverse` is a univalent polynomial universe. -/
theorem isUnivalent_propUniverse : propUniverse.IsUnivalent :=
  Poly.isUnivalent_ofEquivFamily Prop PLift

/-- Canonical equivalence identifying polynomial evaluation `propUniverse.eval X` with the
partiality monad `Part X`. -/
def propUniverseEvalEquivPart.{v} (X : Type v) : propUniverse.eval X ≃ Part X where
  toFun x := ⟨x.1.code, fun h ↦ x.2 ⟨h⟩⟩
  invFun o := ⟨⟨o.Dom⟩, fun h ↦ o.get h.down⟩
  left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Forward application of `propUniverseEvalEquivPart` on a pair `⟨φ, γ⟩`. -/
@[simp, grind =]
theorem propUniverseEvalEquivPart_apply.{v} (X : Type v)
    (φ : EquivFamilyCode (PLift : Prop → Type)) (γ : PLift φ.code → X) :
    propUniverseEvalEquivPart X ⟨φ, γ⟩ = ⟨φ.code, fun h ↦ γ ⟨h⟩⟩ := rfl

/-- Domain of `propUniverseEvalEquivPart X x`. -/
@[simp, grind =]
theorem propUniverseEvalEquivPart_dom.{v} (X : Type v) (x : propUniverse.eval X) :
    (propUniverseEvalEquivPart X x).Dom = x.1.code := rfl

/-- Value extraction on `propUniverseEvalEquivPart X x`. -/
@[simp, grind =]
theorem propUniverseEvalEquivPart_get.{v} (X : Type v) (x : propUniverse.eval X)
    (h : (propUniverseEvalEquivPart X x).Dom) :
    (propUniverseEvalEquivPart X x).get h = x.2 ⟨h⟩ := rfl

/-- Inverse application of `propUniverseEvalEquivPart` on `o : Part X`. -/
@[simp, grind =]
theorem propUniverseEvalEquivPart_symm_apply.{v} (X : Type v) (o : Part X) :
    (propUniverseEvalEquivPart X).symm o = ⟨⟨o.Dom⟩, fun h ↦ o.get h.down⟩ := rfl

/-- Naturality of `propUniverseEvalEquivPart` with respect to `Poly.evalMap` and `Part.map`. -/
@[simp, grind =]
theorem propUniverseEvalEquivPart_natural.{v₁, v₂} {X : Type v₁} {Y : Type v₂}
    (f : X → Y) (x : propUniverse.eval X) :
    propUniverseEvalEquivPart Y (propUniverse.evalMap f x) =
      Part.map f (propUniverseEvalEquivPart X x) := by
  rcases x with ⟨φ, γ⟩
  rfl

/-- Equivalence identifying Kleisli morphisms `A → propUniverse.eval B` of `propUniverse` with
partial functions `A →. B` (`PFun A B`). -/
def propUniverseKleisliEquivPFun.{u, v} (A : Type u) (B : Type v) :
    (A → propUniverse.eval B) ≃ (A →. B) :=
  Equiv.arrowCongr (Equiv.refl A) (propUniverseEvalEquivPart B)

/-- Forward evaluation of `propUniverseKleisliEquivPFun`. -/
@[simp, grind =]
theorem propUniverseKleisliEquivPFun_apply.{u, v} (A : Type u) (B : Type v)
    (f : A → propUniverse.eval B) (a : A) :
    propUniverseKleisliEquivPFun A B f a = propUniverseEvalEquivPart B (f a) := rfl

/-- Inverse evaluation of `propUniverseKleisliEquivPFun`. -/
@[simp, grind =]
theorem propUniverseKleisliEquivPFun_symm_apply.{u, v} (A : Type u) (B : Type v)
    (g : A →. B) (a : A) :
    (propUniverseKleisliEquivPFun A B).symm g a =
      (propUniverseEvalEquivPart B).symm (g a) := rfl

/-- Unit lens `unitPoly ⇆ propUniverse` classifying the true proposition `True`. -/
def propUnit : unitPoly ⇆ propUniverse where
  onPos :=
    { obj _ := ⟨True⟩
      map _ := Equiv.refl (PLift True)
      map_id _ := rfl
      map_comp _ _ := rfl }
  onDir _ _ := PUnit.unit
  onDir_natural _ _ := rfl

/-- Forward position of `propUnit`. -/
@[simp, grind =]
theorem propUnit_onPos_obj (a : UnitPos) : propUnit.onPos.obj a = ⟨True⟩ := rfl

/-- Morphism map of `propUnit`. -/
@[simp, grind =]
theorem propUnit_onPos_map {a₁ a₂ : UnitPos} (u : a₁ ⟶ a₂) :
    propUnit.onPos.map u = Equiv.refl (PLift True) := rfl

/-- Backward direction map of `propUnit`. -/
@[simp, grind =]
theorem propUnit_onDir (a : UnitPos) (h : PLift True) :
    propUnit.onDir a h = PUnit.unit := rfl

/-- `propUnit` is a Cartesian lens. -/
theorem isCartesian_propUnit : propUnit.IsCartesian := by
  intro _
  exact ⟨fun ⟨_⟩ ⟨_⟩ _ ↦ rfl, fun ⟨⟩ ↦ ⟨⟨trivial⟩, rfl⟩⟩

/-- Equivalence on `PLift`-ed existential propositions induced by a morphism in
`CompPos propUniverse propUniverse`. -/
def propSigmaMapEquiv {x y : CompPos propUniverse propUniverse} (u : x ⟶ y) :
    PLift (∃ h : x.fst.code, (x.snd ⟨h⟩).code) ≃
      PLift (∃ h' : y.fst.code, (y.snd ⟨h'⟩).code) where
  toFun z :=
    let uf : PLift x.fst.code ≃ PLift y.fst.code := u.fst
    let us : ∀ b : PLift x.fst.code,
        PLift (x.snd b).code ≃ PLift (y.snd (uf b)).code := u.snd
    ⟨let ⟨h, k⟩ := z.down
     ⟨(uf ⟨h⟩).down, (us ⟨h⟩ ⟨k⟩).down⟩⟩
  invFun z' :=
    let uf : PLift x.fst.code ≃ PLift y.fst.code := u.fst
    let us : ∀ b : PLift x.fst.code,
        PLift (x.snd b).code ≃ PLift (y.snd (uf b)).code := u.snd
    ⟨let ⟨h', k'⟩ := z'.down
     let h : PLift x.fst.code := uf.symm ⟨h'⟩
     have heq : uf ⟨h.down⟩ = ⟨h'⟩ := uf.apply_symm_apply ⟨h'⟩
     ⟨h.down, ((us ⟨h.down⟩).symm ⟨(congrArg (fun b ↦ (y.snd b).code) heq).mpr k'⟩).down⟩⟩
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun ⟨_⟩ ↦ rfl

/-- Dependent sum (`Σ` / existential) lens `(propUniverse ◃ propUniverse) ⇆ propUniverse` sending
`⟨⟨φ⟩, ψ⟩` to `⟨∃ h : φ, (ψ ⟨h⟩).code⟩`. -/
def propSigma : (propUniverse ◃ propUniverse) ⇆ propUniverse where
  onPos :=
    { obj x := ⟨∃ h : x.fst.code, (x.snd ⟨h⟩).code⟩
      map u := propSigmaMapEquiv u
      map_id _ := Equiv.ext fun ⟨_⟩ ↦ rfl
      map_comp _ _ := Equiv.ext fun ⟨_⟩ ↦ rfl }
  onDir x z :=
    let hp : x.fst.code := let ⟨h, _⟩ := z.down; h
    let hq : (x.snd ⟨hp⟩).code := let ⟨_, k⟩ := z.down; k
    ⟨⟨hp⟩, ⟨hq⟩⟩
  onDir_natural _ _ := rfl

/-- Forward position of `propSigma`. -/
@[simp, grind =]
theorem propSigma_onPos_obj (x : CompPos propUniverse propUniverse) :
    propSigma.onPos.obj x = ⟨∃ h : x.fst.code, (x.snd ⟨h⟩).code⟩ := rfl

/-- Backward first direction component of `propSigma`. -/
@[simp, grind =]
theorem propSigma_onDir_fst (x : CompPos propUniverse propUniverse)
    (z : PLift (∃ h : x.fst.code, (x.snd ⟨h⟩).code)) :
    (propSigma.onDir x z).1 = ⟨let ⟨h, _⟩ := z.down; h⟩ := rfl

/-- `propSigma` is a Cartesian lens. -/
theorem isCartesian_propSigma : propSigma.IsCartesian := by
  intro _
  exact ⟨fun ⟨_⟩ ⟨_⟩ _ ↦ rfl, fun ⟨⟨h⟩, ⟨k⟩⟩ ↦ ⟨⟨⟨h, k⟩⟩, rfl⟩⟩

/-- Polynomial monad structure on `propUniverse` with unit `propUnit` and multiplication
`propSigma`, together with uniqueness of its coherence 2-cells. -/
@[implicit_reducible]
noncomputable def propUniversePolyMonad :
    Unique (IsPolyMonad propUniverse propUnit propSigma) :=
  isPolyMonad_of_isUnivalent isUnivalent_propUniverse
    propUnit isCartesian_propUnit propSigma isCartesian_propSigma

/-! ### Rezk Completion (`rezk p`) -/

/-- Carrier of positions of the Rezk completion of `p : Poly.{ℓ, m, κ}`: types `X : Type κ` merely
equivalent to a fiber `p.B.obj a` for some position `a : p.A`. -/
def RezkCarrier.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : Type (κ + 1) :=
  { X : Type κ // ∃ a : p.A, Nonempty (X ≃ p.B.obj a) }

/-- Rezk completion `rezk p` of a polynomial functor `p : Poly.{ℓ, m, κ}`, realized as the full
equivalence-groupoid polynomial universe over `RezkCarrier p`. -/
@[implicit_reducible]
def rezk.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : Poly.{κ + 1, κ, κ} :=
  Poly.ofEquivFamily (RezkCarrier p) Subtype.val

/-- Base groupoid of `rezk p`. -/
@[simp, grind =]
theorem rezk_A.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (rezk p).A = EquivFamilyCode (Subtype.val : RezkCarrier p → Type κ) := rfl

/-- Fiber of `rezk p` at a position `c`. -/
@[grind =]
theorem rezk_B_obj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (c : (rezk p).A) :
    (rezk p).B.obj c = c.code.1 := rfl

/-- Fiber transport map of `rezk p` along an equivalence `e : c₁ ⟶ c₂`. -/
@[simp, grind =]
theorem rezk_B_map_apply.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {c₁ c₂ : (rezk p).A}
    (e : c₁ ⟶ c₂) (x : c₁.code.1) :
    (rezk p).B.map e x =
      DFunLike.coe (F := c₁.code.1 ≃ c₂.code.1) e x := rfl

/-- Fiber transport equivalence of `rezk p` along `e : c₁ ⟶ c₂` is `e` itself. -/
@[simp, grind =]
theorem rezk_fiberEquiv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {c₁ c₂ : (rezk p).A}
    (e : c₁ ⟶ c₂) :
    (rezk p).fiberEquiv e = e := rfl

/-- Quotient Cartesian lens `p ⇆ rezk p` sending each position `a : p.A` to its fiber `p.B.obj a`
in `RezkCarrier p`. -/
def rezkProj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : p ⇆ rezk p where
  onPos :=
    { obj a := ⟨⟨p.B.obj a, ⟨a, ⟨Equiv.refl (p.B.obj a)⟩⟩⟩⟩
      map u := p.fiberEquiv u
      map_id a := p.fiberEquiv_id a
      map_comp u v := p.fiberEquiv_comp u v }
  onDir _ b := b
  onDir_natural _ _ := rfl

/-- Forward position of `rezkProj p`. -/
@[simp, grind =]
theorem rezkProj_onPos_obj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) :
    (rezkProj p).onPos.obj a = ⟨⟨p.B.obj a, ⟨a, ⟨Equiv.refl (p.B.obj a)⟩⟩⟩⟩ := rfl

/-- Morphism map of `rezkProj p` on base positions. -/
@[simp, grind =]
theorem rezkProj_onPos_map.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) :
    (rezkProj p).onPos.map u = p.fiberEquiv u := rfl

/-- Backward direction map of `rezkProj p`. -/
@[simp, grind =]
theorem rezkProj_onDir.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) (b : p.B.obj a) :
    (rezkProj p).onDir a b = b := rfl

/-- `rezkProj p` is a Cartesian lens. -/
theorem isCartesian_rezkProj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : (rezkProj p).IsCartesian :=
  fun _ ↦ Function.bijective_id

/-- Essential surjectivity of `(rezkProj p).onPos`: every object `c : (rezk p).A` is isomorphic in
the position groupoid `(rezk p).A` to `(rezkProj p).onPos.obj a` for some `a : p.A`. -/
theorem rezkProj_essSurj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (c : (rezk p).A) :
    ∃ a : p.A, Nonempty (((rezkProj p).onPos.obj a) ≅ c) := by
  rcases c with ⟨⟨X, ⟨a, ⟨e⟩⟩⟩⟩
  refine ⟨a, ⟨{
    hom := e.symm
    inv := e
    hom_inv_id := e.symm_trans_self
    inv_hom_id := e.self_trans_symm }⟩⟩

/-- Subuniverse inclusion lens `rezk p ⇆ setUniverse.{κ}` forgetting the mere-equivalence witness on
positions and acting as the identity on equivalences and directions. -/
def rezkIncl.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : rezk p ⇆ setUniverse.{κ} where
  onPos :=
    { obj c := ⟨c.code.1⟩
      map e := e
      map_id _ := rfl
      map_comp _ _ := rfl }
  onDir _ x := x
  onDir_natural _ _ := rfl

/-- Forward position of `rezkIncl p`. -/
@[simp, grind =]
theorem rezkIncl_onPos_obj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (c : (rezk p).A) :
    (rezkIncl p).onPos.obj c = ⟨c.code.1⟩ := rfl

/-- Morphism map of `rezkIncl p` on base positions. -/
@[simp, grind =]
theorem rezkIncl_onPos_map.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {c₁ c₂ : (rezk p).A} (e : c₁ ⟶ c₂) :
    (rezkIncl p).onPos.map e = e := rfl

/-- Backward direction map of `rezkIncl p`. -/
@[simp, grind =]
theorem rezkIncl_onDir.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (c : (rezk p).A) (x : c.code.1) :
    (rezkIncl p).onDir c x = x := rfl

/-- `rezkIncl p` is a Cartesian lens. -/
theorem isCartesian_rezkIncl.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : (rezkIncl p).IsCartesian :=
  fun _ ↦ Function.bijective_id

/-- `(rezkIncl p).onPos` is injective on objects. -/
theorem rezkIncl_obj_injective.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    Function.Injective (rezkIncl p).onPos.obj := by
  rintro ⟨⟨X₁, h₁⟩⟩ ⟨⟨X₂, h₂⟩⟩ h
  have hX : X₁ = X₂ := congrArg EquivFamilyCode.code h
  subst hX
  rfl

/-- `(rezkIncl p).onPos` is bijective (full and faithful) on all hom-types. -/
theorem rezkIncl_map_bijective.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (c₁ c₂ : (rezk p).A) :
    Function.Bijective (fun e : c₁ ⟶ c₂ ↦ (rezkIncl p).onPos.map e) :=
  Function.bijective_id

/-- Monomorphism cancellation of `rezkIncl p` up to `LensHomotopy`: any 2-cell between postcomposed
lenses `f.comp (rezkIncl p)` and `g.comp (rezkIncl p)` descends to a `LensHomotopy f g`. -/
def rezkIncl_cancel_lensHomotopy.{ℓ, m, κ, ℓ', m', κ'}
    {p : Poly.{ℓ, m, κ}} {q : Poly.{ℓ', m', κ'}} {f g : q ⇆ rezk p}
    (h : LensHomotopy (f.comp (rezkIncl p)) (g.comp (rezkIncl p))) :
    LensHomotopy f g where
  onPosHom :=
    { app a := h.onPosHom.app a
      naturality {_ _} u := h.onPosHom.naturality u }
  onDir_eq a d := h.onDir_eq a d

/-- Component of `rezkIncl_cancel_lensHomotopy` at `a : q.A`. -/
@[simp, grind =]
theorem rezkIncl_cancel_lensHomotopy_onPosHom_app.{ℓ, m, κ, ℓ', m', κ'}
    {p : Poly.{ℓ, m, κ}} {q : Poly.{ℓ', m', κ'}} {f g : q ⇆ rezk p}
    (h : LensHomotopy (f.comp (rezkIncl p)) (g.comp (rezkIncl p))) (a : q.A) :
    (rezkIncl_cancel_lensHomotopy h).onPosHom.app a = h.onPosHom.app a := rfl

/-- Exact image factorization of `p.toSetUniverse` through `rezk p` in `CartPoly`. -/
@[simp, grind =]
theorem rezkProj_comp_rezkIncl.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (rezkProj p).comp (rezkIncl p) = p.toSetUniverse := rfl

/-- Any subobject of a subterminal object in `CartPoly` is subterminal: if `u` is univalent and
`i : v ⇆ u` is a Cartesian lens that cancels `LensHomotopy` on parallel Cartesian lenses into `v`,
then `v` is univalent. -/
theorem isUnivalent_of_cartesian_mono.{ℓ, m, κ, ℓ', m', κ'}
    {v : Poly.{ℓ, m, κ}} {u : Poly.{ℓ', m', κ'}}
    (hu : u.IsUnivalent) (i : v ⇆ u) (hi : i.IsCartesian)
    (hmono : ∀ ⦃q : Poly.{ℓ, m, κ}⦄ ⦃f g : q ⇆ v⦄,
      f.IsCartesian → g.IsCartesian →
      LensHomotopy (f.comp i) (g.comp i) → LensHomotopy f g) :
    v.IsUnivalent := by
  rw [Poly.isUnivalent_def]
  intro q f g hf hg
  exact ⟨hmono hf hg (hu.lensHomotopy (hf.comp hi) (hg.comp hi))⟩

/-- For every polynomial functor `p`, its Rezk completion `rezk p` is univalent. -/
theorem isUnivalent_rezk.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : (rezk p).IsUnivalent :=
  isUnivalent_of_cartesian_mono isUnivalent_setUniverse (rezkIncl p) (isCartesian_rezkIncl p)
    fun _ _ _ _ _ h ↦ rezkIncl_cancel_lensHomotopy h

/-! ### Lists (`listPoly`) and Bishop Finite Sets (`bishopFinUniverse`) -/

/-- The discrete polynomial functor `\sum_{n : \mathbb{N}} y^{\mathrm{Fin}\ n}` of finite lists. -/
@[implicit_reducible]
def listPoly : Poly.{0, 0, 0} :=
  Poly.ofFamily ℕ Fin

/-- Base groupoid of `listPoly`. -/
@[simp, grind =]
theorem listPoly_A : listPoly.A = Poly.DiscreteGroupoid0 ℕ := rfl

/-- Fiber of `listPoly` at length position `⟨n⟩`. -/
@[simp, grind =]
theorem listPoly_B_obj (n : ℕ) : listPoly.B.obj ⟨n⟩ = Fin n := rfl

/-- Canonical equivalence `listPoly.eval X ≃ List X` sending `⟨⟨n⟩, γ⟩` to `List.ofFn γ` and
`l : List X` to `⟨⟨l.length⟩, l.get⟩`. -/
def listPolyEvalEquivList.{v} (X : Type v) : listPoly.eval X ≃ List X where
  toFun x := List.ofFn x.2
  invFun l := ⟨⟨l.length⟩, l.get⟩
  left_inv x := by
    rcases x with ⟨⟨n⟩, γ⟩
    exact (Poly.evalOfFamilyEquiv ℕ Fin X).injective (List.equivSigmaTuple.right_inv ⟨n, γ⟩)
  right_inv l := List.ofFn_get l

/-- Forward evaluation of `listPolyEvalEquivList` on `⟨⟨n⟩, γ⟩`. -/
@[simp, grind =]
theorem listPolyEvalEquivList_apply.{v} (X : Type v) (n : ℕ) (γ : Fin n → X) :
    listPolyEvalEquivList X ⟨⟨n⟩, γ⟩ = List.ofFn γ := rfl

/-- Inverse evaluation of `listPolyEvalEquivList` on `l : List X`. -/
@[simp, grind =]
theorem listPolyEvalEquivList_symm_apply.{v} (X : Type v) (l : List X) :
    (listPolyEvalEquivList X).symm l = ⟨⟨l.length⟩, l.get⟩ := rfl

/-- Naturality of `listPolyEvalEquivList` with respect to `Poly.evalMap` and `List.map`. -/
@[simp, grind =]
theorem listPolyEvalEquivList_natural.{v₁, v₂} {X : Type v₁} {Y : Type v₂}
    (f : X → Y) (x : listPoly.eval X) :
    listPolyEvalEquivList Y (listPoly.evalMap f x) = (listPolyEvalEquivList X x).map f := by
  rcases x with ⟨⟨n⟩, γ⟩
  exact List.ofFn_comp' γ f

/-- `listPoly` is not univalent: `Fin 2` has a non-trivial transposition `Equiv.swap 0 1`, whereas
morphisms in the discrete groupoid on `ℕ` form a subsingleton. -/
theorem not_isUnivalent_listPoly : ¬ listPoly.IsUnivalent := by
  rw [Poly.isUnivalent_iff_bijective_fiberEquiv]
  intro hbij
  let twoPos : listPoly.A := Poly.DiscreteGroupoid0.mk 2
  let swapEquiv : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  obtain ⟨e, he⟩ := (hbij twoPos twoPos).surjective swapEquiv
  have he_id : e = 𝟙 twoPos := PLift.ext (Subsingleton.elim _ _)
  have hid := listPoly.fiberEquiv_id twoPos
  have heq : Equiv.refl (Fin 2) = swapEquiv := hid.symm.trans (he_id ▸ he)
  have h0 := congr_arg (fun φ : Fin 2 ≃ Fin 2 ↦ φ 0) heq
  simp [swapEquiv] at h0

/-- Singleton unit lens `unitPoly ⇆ listPoly` sending the unique position to length `1`. -/
def listUnit : unitPoly ⇆ listPoly where
  onPos :=
    { obj _ := Poly.DiscreteGroupoid0.mk 1
      map _ := 𝟙 (Poly.DiscreteGroupoid0.mk 1) }
  onDir _ _ := PUnit.unit
  onDir_natural _ _ := rfl

/-- Forward position of `listUnit`. -/
@[simp, grind =]
theorem listUnit_onPos_obj (a : UnitPos) :
    listUnit.onPos.obj a = Poly.DiscreteGroupoid0.mk 1 := rfl

/-- Morphism map of `listUnit`. -/
@[simp, grind =]
theorem listUnit_onPos_map {a₁ a₂ : UnitPos} (u : a₁ ⟶ a₂) :
    listUnit.onPos.map u = 𝟙 (Poly.DiscreteGroupoid0.mk 1) := rfl

/-- Backward direction map of `listUnit`. -/
@[simp, grind =]
theorem listUnit_onDir (a : UnitPos) (i : listPoly.B.obj (listUnit.onPos.obj a)) :
    listUnit.onDir a i = PUnit.unit := rfl

/-- `listUnit` is a Cartesian lens. -/
theorem isCartesian_listUnit : listUnit.IsCartesian := by
  intro _
  exact ⟨fun (i j : Fin 1) _ ↦ Subsingleton.elim i j, fun ⟨⟩ ↦ ⟨(0 : Fin 1), rfl⟩⟩

/-- Evaluating `listUnit` via `listPolyEvalEquivList` produces the singleton list `[x]`. -/
@[simp, grind =]
theorem listPolyEvalEquivList_listUnit.{v} (X : Type v) (x : unitPoly.eval X) :
    listPolyEvalEquivList X (listUnit.toEvalNat X x) = [unitPolyEvalEquiv X x] := by
  rcases x with ⟨⟨⟩, γ⟩
  rfl

/-- Total length `\sum_{i < n} k(i)` of a `Fin n`-indexed tuple of natural numbers, defined by
head-tail recursion matching `List.ofFn` and `List.flatten`. -/
def finTupleSum : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, k => k 0 + finTupleSum n (fun i ↦ k i.succ)

/-- Base case `finTupleSum 0 k = 0`. -/
@[simp, grind =]
theorem finTupleSum_zero (k : Fin 0 → ℕ) : finTupleSum 0 k = 0 := rfl

/-- Recursive step `finTupleSum (n + 1) k = k 0 + finTupleSum n (fun i ↦ k i.succ)`. -/
@[simp, grind =]
theorem finTupleSum_succ (n : ℕ) (k : Fin (n + 1) → ℕ) :
    finTupleSum (n + 1) k = k 0 + finTupleSum n (fun i ↦ k i.succ) := rfl

/-- Canonical lexicographic flattening equivalence
`(Σ i : Fin n, Fin (k i)) ≃ Fin (finTupleSum n k)` matching `List.flatten`. -/
def sigmaFinEquivFinTupleSum :
    (n : ℕ) → (k : Fin n → ℕ) → (Σ i : Fin n, Fin (k i)) ≃ Fin (finTupleSum n k)
  | 0, _ =>
    { toFun := fun x ↦ x.1.elim0
      invFun := fun j ↦ j.elim0
      left_inv := fun x ↦ x.1.elim0
      right_inv := fun j ↦ j.elim0 }
  | n + 1, k =>
    let step : (Σ i : Fin (n + 1), Fin (k i)) ≃
        Fin (k 0) ⊕ (Σ i : Fin n, Fin (k i.succ)) :=
      { toFun := fun ⟨i, j⟩ ↦
          Fin.cases (motive := fun i₀ ↦ Fin (k i₀) → Fin (k 0) ⊕ (Σ i' : Fin n, Fin (k i'.succ)))
            (fun j₀ ↦ Sum.inl j₀) (fun i' j' ↦ Sum.inr ⟨i', j'⟩) i j
        invFun := Sum.elim (fun j₀ ↦ ⟨0, j₀⟩) (fun ⟨i', j'⟩ ↦ ⟨i'.succ, j'⟩)
        left_inv := fun ⟨i, _⟩ ↦ by cases i using Fin.cases <;> rfl
        right_inv := fun s ↦ by rcases s with j₀ | ⟨i', j'⟩ <;> rfl }
    step.trans ((Equiv.sumCongr (Equiv.refl (Fin (k 0)))
      (sigmaFinEquivFinTupleSum n (fun i ↦ k i.succ))).trans finSumFinEquiv)

/-- Congruence of `finTupleSum` across equal lengths and pointwise equal tuples. -/
theorem finTupleSum_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {k₁ : Fin n₁ → ℕ} {k₂ : Fin n₂ → ℕ}
    (hk : ∀ i : Fin n₁, k₁ i = k₂ (hn ▸ i)) :
    finTupleSum n₁ k₁ = finTupleSum n₂ k₂ := by
  subst hn
  exact congrArg (finTupleSum n₁) (funext hk)

/-- Transport coherence for `(sigmaFinEquivFinTupleSum n k).symm` across equal lengths and
tuples. -/
theorem sigmaFinEquivFinTupleSum_symm_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {k₁ : Fin n₁ → ℕ} {k₂ : Fin n₂ → ℕ}
    (hk : ∀ i : Fin n₁, k₁ i = k₂ (hn ▸ i))
    (hsum : finTupleSum n₁ k₁ = finTupleSum n₂ k₂)
    (idx : Fin (finTupleSum n₁ k₁)) :
    (let p := (sigmaFinEquivFinTupleSum n₁ k₁).symm idx
     (⟨hn ▸ p.1, (hk p.1) ▸ p.2⟩ : Σ i : Fin n₂, Fin (k₂ i))) =
      (sigmaFinEquivFinTupleSum n₂ k₂).symm (hsum ▸ idx) := by
  subst hn
  have hk_eq : k₁ = k₂ := funext hk
  subst hk_eq
  rfl

/-- Flattening multiplication lens `(listPoly ◃ listPoly) ⇆ listPoly` summing inner list lengths via
`finTupleSum` and indexing inner elements lexicographically via `sigmaFinEquivFinTupleSum`. -/
def listMul : (listPoly ◃ listPoly) ⇆ listPoly where
  onPos :=
    { obj x := Poly.DiscreteGroupoid0.mk (finTupleSum x.fst.as (fun i ↦ (x.snd i).as))
      map {x y} u :=
        let hn : x.fst.as = y.fst.as :=
          PLift.down (u.fst : Poly.DiscreteGroupoid0.mk x.fst.as ⟶
            Poly.DiscreteGroupoid0.mk y.fst.as)
        (⟨finTupleSum_congr (k₁ := fun i ↦ (x.snd i).as) (k₂ := fun j ↦ (y.snd j).as) hn
            (fun i ↦ PLift.down (u.snd i :
              Poly.DiscreteGroupoid0.mk _ ⟶ Poly.DiscreteGroupoid0.mk _))⟩ :
          Poly.DiscreteGroupoid0.mk _ ⟶ Poly.DiscreteGroupoid0.mk _)
      map_id _ := PLift.ext (Subsingleton.elim _ _)
      map_comp _ _ := PLift.ext (Subsingleton.elim _ _) }
  onDir x idx := (sigmaFinEquivFinTupleSum x.fst.as (fun i ↦ (x.snd i).as)).symm idx
  onDir_natural {x y} u idx :=
    let hn : x.fst.as = y.fst.as :=
      PLift.down (u.fst : Poly.DiscreteGroupoid0.mk x.fst.as ⟶
        Poly.DiscreteGroupoid0.mk y.fst.as)
    sigmaFinEquivFinTupleSum_symm_congr
      (k₁ := fun i ↦ (x.snd i).as) (k₂ := fun j ↦ (y.snd j).as) hn
      (fun i ↦ PLift.down (u.snd i :
        Poly.DiscreteGroupoid0.mk _ ⟶ Poly.DiscreteGroupoid0.mk _))
      _ idx

/-- Forward position of `listMul`. -/
@[simp, grind =]
theorem listMul_onPos_obj (x : CompPos listPoly listPoly) :
    listMul.onPos.obj x =
      Poly.DiscreteGroupoid0.mk (finTupleSum x.fst.as (fun i ↦ (x.snd i).as)) := rfl

/-- Backward direction map of `listMul`. -/
@[simp, grind =]
theorem listMul_onDir (x : CompPos listPoly listPoly)
    (idx : listPoly.B.obj (listMul.onPos.obj x)) :
    listMul.onDir x idx =
      (sigmaFinEquivFinTupleSum x.fst.as (fun i ↦ (x.snd i).as)).symm idx := rfl

/-- `listMul` is a Cartesian lens. -/
theorem isCartesian_listMul : listMul.IsCartesian :=
  fun x ↦ (sigmaFinEquivFinTupleSum x.fst.as (fun i ↦ (x.snd i).as)).symm.bijective

/-- Evaluating `(sigmaFinEquivFinTupleSum (n + 1) k).symm` on `Fin.castAdd` selects the `0`-th
block. -/
@[grind =]
theorem sigmaFinEquivFinTupleSum_symm_castAdd (n : ℕ) (k : Fin (n + 1) → ℕ) (j : Fin (k 0)) :
    (sigmaFinEquivFinTupleSum (n + 1) k).symm
      (Fin.castAdd (finTupleSum n (fun i ↦ k i.succ)) j) = ⟨0, j⟩ :=
  congrArg
    (fun s ↦
      Sum.elim (fun j₀ ↦ (⟨0, j₀⟩ : Σ i : Fin (n + 1), Fin (k i)))
        (fun (p : Σ i : Fin n, Fin (k i.succ)) ↦ ⟨p.1.succ, p.2⟩)
        ((Equiv.sumCongr (Equiv.refl (Fin (k 0)))
          (sigmaFinEquivFinTupleSum n (fun i ↦ k i.succ))).symm s))
    (finSumFinEquiv_symm_apply_castAdd j)

/-- Evaluating `(sigmaFinEquivFinTupleSum (n + 1) k).symm` on `Fin.natAdd` shifts into the tail
blocks. -/
@[grind =]
theorem sigmaFinEquivFinTupleSum_symm_natAdd (n : ℕ) (k : Fin (n + 1) → ℕ)
    (r : Fin (finTupleSum n (fun i ↦ k i.succ))) :
    (sigmaFinEquivFinTupleSum (n + 1) k).symm (Fin.natAdd (k 0) r) =
      ⟨((sigmaFinEquivFinTupleSum n (fun i ↦ k i.succ)).symm r).1.succ,
        ((sigmaFinEquivFinTupleSum n (fun i ↦ k i.succ)).symm r).2⟩ :=
  congrArg
    (fun s ↦
      Sum.elim (fun j₀ ↦ (⟨0, j₀⟩ : Σ i : Fin (n + 1), Fin (k i)))
        (fun (p : Σ i : Fin n, Fin (k i.succ)) ↦ ⟨p.1.succ, p.2⟩)
        ((Equiv.sumCongr (Equiv.refl (Fin (k 0)))
          (sigmaFinEquivFinTupleSum n (fun i ↦ k i.succ))).symm s))
    (finSumFinEquiv_symm_apply_natAdd r)

/-- Tabulating `(sigmaFinEquivFinTupleSum n k).symm` via `List.ofFn` agrees with `List.flatten` of
the nested `List.ofFn` table. -/
theorem ofFn_sigmaFinEquivFinTupleSum_symm.{v} {X : Type v} (n : ℕ) (k : Fin n → ℕ)
    (γ : (Σ i : Fin n, Fin (k i)) → X) :
    List.ofFn (fun idx ↦ γ ((sigmaFinEquivFinTupleSum n k).symm idx)) =
      (List.ofFn fun i : Fin n ↦ List.ofFn fun j : Fin (k i) ↦ γ ⟨i, j⟩).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    change List.ofFn (n := k 0 + finTupleSum n (fun i ↦ k i.succ))
      (fun idx ↦ γ ((sigmaFinEquivFinTupleSum (n + 1) k).symm idx)) = _
    let a : Fin (k 0) → X := fun j ↦ γ ⟨0, j⟩
    let b : Fin (finTupleSum n (fun i ↦ k i.succ)) → X :=
      fun r ↦
        let p := (sigmaFinEquivFinTupleSum n (fun i ↦ k i.succ)).symm r
        γ ⟨p.1.succ, p.2⟩
    have happ :
        (fun idx : Fin (k 0 + finTupleSum n (fun i ↦ k i.succ)) ↦
          γ ((sigmaFinEquivFinTupleSum (n + 1) k).symm idx)) = Fin.append a b := by
      funext idx
      refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) idx
      · exact (congrArg γ (sigmaFinEquivFinTupleSum_symm_castAdd n k j)).trans
          (Fin.append_left a b j).symm
      · exact (congrArg γ (sigmaFinEquivFinTupleSum_symm_natAdd n k r)).trans
          (Fin.append_right a b r).symm
    rw [happ, List.ofFn_fin_append, List.ofFn_succ, List.flatten_cons]
    congr 1
    exact ih (fun i ↦ k i.succ) (fun p ↦ γ ⟨p.1.succ, p.2⟩)

/-- Evaluating `listMul` on a nested list `xss : listPoly.eval (listPoly.eval X)` via
`compPolyEvalEquiv` and `listPolyEvalEquivList` computes `List.flatten`. -/
@[simp, grind =]
theorem listPolyEvalEquivList_listMul.{v} (X : Type v) (xss : listPoly.eval (listPoly.eval X)) :
    listPolyEvalEquivList X (listMul.toEvalNat X (compPolyEvalEquiv listPoly listPoly X xss)) =
      ((listPolyEvalEquivList (listPoly.eval X) xss).map (listPolyEvalEquivList X)).flatten := by
  rcases xss with ⟨a, rows⟩
  have h := ofFn_sigmaFinEquivFinTupleSum_symm a.as (fun i ↦ (rows i).1.as)
    (fun ij ↦ (rows ij.1).2 ij.2)
  exact h.trans (congrArg List.flatten
    (List.ofFn_comp' (n := a.as) rows (listPolyEvalEquivList X)))

/-- Helper transferring `List.ofFn` equality across equal `Fin` lengths. -/
private theorem ofFn_eq_of_len_eq.{v} {Y : Type v} {n₁ n₂ : ℕ}
    (hn : n₁ = n₂) (φ₁ : Fin n₁ → Y) (φ₂ : Fin n₂ → Y)
    (hφ : ∀ d : Fin n₁, φ₁ d = φ₂ (hn ▸ d)) :
    List.ofFn φ₁ = List.ofFn φ₂ := by
  subst hn
  exact congrArg List.ofFn (funext hφ)

/-- Helper extracting pointwise fiber transport coherence from equality in `Σ n, Fin n → Y`. -/
theorem onDir_eq_of_sigma_eq.{v} {Y : Type v} {n₁ n₂ : ℕ}
    {φ₁ : Fin n₁ → Y} {φ₂ : Fin n₂ → Y}
    (hs : (⟨n₁, φ₁⟩ : Σ n : ℕ, Fin n → Y) = ⟨n₂, φ₂⟩)
    (hn : n₁ = n₂) (d : Fin n₁) :
    φ₁ d = φ₂ (hn ▸ d) := by
  cases hs
  rfl

/-- Construct a `LensHomotopy` between parallel lenses `f g : q ⇆ listPoly` from pointwise equality
`List.ofFn (f.onDir a) = List.ofFn (g.onDir a)`. -/
def lensHomotopyToListPolyOfOfFnEq.{ℓ, m, κ} {q : Poly.{ℓ, m, κ}} {f g : q ⇆ listPoly}
    (heval : ∀ a : q.A,
      List.ofFn (n := (f.onPos.obj a).as) (f.onDir a) =
        List.ofFn (n := (g.onPos.obj a).as) (g.onDir a)) :
    LensHomotopy f g where
  onPosHom :=
    { app a :=
        (⟨(List.length_ofFn (f := (f.onDir a : Fin (f.onPos.obj a).as → q.B.obj a))).symm.trans
            ((congrArg List.length (heval a)).trans
              (List.length_ofFn (f := (g.onDir a : Fin (g.onPos.obj a).as → q.B.obj a))))⟩ :
          Poly.DiscreteGroupoid0.mk (f.onPos.obj a).as ⟶
            Poly.DiscreteGroupoid0.mk (g.onPos.obj a).as)
      naturality {_ _} _ := PLift.ext (Subsingleton.elim _ _) }
  onDir_eq a d :=
    onDir_eq_of_sigma_eq (List.ofFn_inj'.mp (heval a))
      ((List.length_ofFn (f := (f.onDir a : Fin (f.onPos.obj a).as → q.B.obj a))).symm.trans
        ((congrArg List.length (heval a)).trans
          (List.length_ofFn (f := (g.onDir a : Fin (g.onPos.obj a).as → q.B.obj a)))))
      d

/-- Exact characterization of `LensHomotopy` into `listPoly` via `List.ofFn` of direction maps. -/
theorem nonempty_lensHomotopy_to_listPoly_iff.{ℓ, m, κ} {q : Poly.{ℓ, m, κ}}
    (f g : q ⇆ listPoly) :
    Nonempty (LensHomotopy f g) ↔
      ∀ a : q.A,
        List.ofFn (n := (f.onPos.obj a).as) (f.onDir a) =
          List.ofFn (n := (g.onPos.obj a).as) (g.onDir a) := by
  constructor
  · rintro ⟨e⟩ a
    let m : Poly.DiscreteGroupoid0.mk (f.onPos.obj a).as ⟶
        Poly.DiscreteGroupoid0.mk (g.onPos.obj a).as := e.onPosHom.app a
    exact ofFn_eq_of_len_eq m.down (f.onDir a) (g.onDir a) (e.onDir_eq a)
  · exact fun heval ↦ ⟨lensHomotopyToListPolyOfOfFnEq heval⟩

/-- Flattening a `List.ofFn` of singleton lists recovers `List.ofFn`. -/
private theorem flatten_ofFn_singleton.{v} {Y : Type v} :
    ∀ (n : ℕ) (g : Fin n → Y), (List.ofFn fun i : Fin n ↦ [g i]).flatten = List.ofFn g
  | 0, _ => rfl
  | n + 1, g => by
      rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.singleton_append]
      exact congrArg (g 0 :: ·) (flatten_ofFn_singleton n (fun i ↦ g i.succ))

/-- Constructive polynomial 1-monad structure (`M1`, `M2`) on `listPoly` with singleton unit
`listUnit` and flattening multiplication `listMul`. -/
def listPolyMonad : IsPolyMonad listPoly listUnit listMul where
  unitLeft :=
    lensHomotopyToListPolyOfOfFnEq fun x ↦ by
      let m : ℕ := (x.snd PUnit.unit).as
      have hR := ofFn_sigmaFinEquivFinTupleSum_symm 1 (fun _ : Fin 1 ↦ m)
        (fun ij ↦ (⟨PUnit.unit, ij.2⟩ : (unitPoly ◃ listPoly).B.obj x))
      rw [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
        at hR
      exact hR.symm
  unitRight :=
    lensHomotopyToListPolyOfOfFnEq fun x ↦ by
      let n : ℕ := x.fst.as
      have hR := ofFn_sigmaFinEquivFinTupleSum_symm n (fun _ : Fin n ↦ 1)
        (fun ij ↦ (⟨ij.1, PUnit.unit⟩ : (listPoly ◃ unitPoly).B.obj x))
      have h1 :
          (List.ofFn fun i : Fin n ↦
            List.ofFn fun _ : Fin 1 ↦ (⟨i, PUnit.unit⟩ : (listPoly ◃ unitPoly).B.obj x)) =
          List.ofFn (fun i : Fin n ↦ [(⟨i, PUnit.unit⟩ : (listPoly ◃ unitPoly).B.obj x)]) := rfl
      rw [h1, flatten_ofFn_singleton] at hR
      exact hR.symm
  assoc :=
    lensHomotopyToListPolyOfOfFnEq fun x ↦ by
      let n : ℕ := x.fst.fst.as
      let m : Fin n → ℕ := fun i ↦ (x.fst.snd i).as
      let k : ∀ i : Fin n, Fin (m i) → ℕ := fun i j ↦ (x.snd ⟨i, j⟩).as
      let wrap : ∀ (i : Fin n) (j : Fin (m i)), Fin (k i j) →
          ((listPoly ◃ listPoly) ◃ listPoly).B.obj x :=
        fun i j r ↦ ⟨⟨i, j⟩, r⟩
      let cube : List (List (List (((listPoly ◃ listPoly) ◃ listPoly).B.obj x))) :=
        List.ofFn fun i : Fin n ↦
          List.ofFn fun j : Fin (m i) ↦
            List.ofFn fun r : Fin (k i j) ↦ wrap i j r
      have hL :
          List.ofFn (n := finTupleSum n (fun i ↦ finTupleSum (m i) (k i)))
            (((compAssoc listPoly listPoly listPoly).comp
              ((compLens (Lens.id listPoly) listMul).comp listMul)).onDir x) =
          (cube.map List.flatten).flatten := by
        have h1 := ofFn_sigmaFinEquivFinTupleSum_symm n (fun i ↦ finTupleSum (m i) (k i))
          (fun ir ↦
            let jr := (sigmaFinEquivFinTupleSum (m ir.1) (k ir.1)).symm ir.2
            wrap ir.1 jr.1 jr.2)
        have h2 :
            (List.ofFn fun i : Fin n ↦
              List.ofFn fun r : Fin (finTupleSum (m i) (k i)) ↦
                let jr := (sigmaFinEquivFinTupleSum (m i) (k i)).symm r
                wrap i jr.1 jr.2) =
            cube.map List.flatten := by
          rw [← List.ofFn_comp']
          refine congrArg List.ofFn (funext fun i ↦ ?_)
          exact ofFn_sigmaFinEquivFinTupleSum_symm (m i) (k i) (fun jr ↦ wrap i jr.1 jr.2)
        exact h1.trans (congrArg List.flatten h2)
      have hR :
          List.ofFn (n := finTupleSum (finTupleSum n m)
              (fun idx ↦
                let ij := (sigmaFinEquivFinTupleSum n m).symm idx
                k ij.1 ij.2))
            (((compLens listMul (Lens.id listPoly)).comp listMul).onDir x) =
          cube.flatten.flatten := by
        have h1 := ofFn_sigmaFinEquivFinTupleSum_symm (finTupleSum n m)
          (fun idx ↦
            let ij := (sigmaFinEquivFinTupleSum n m).symm idx
            k ij.1 ij.2)
          (fun idxr ↦
            let ij := (sigmaFinEquivFinTupleSum n m).symm idxr.1
            wrap ij.1 ij.2 idxr.2)
        have h2 := ofFn_sigmaFinEquivFinTupleSum_symm n m
          (fun ij ↦ List.ofFn fun r : Fin (k ij.1 ij.2) ↦ wrap ij.1 ij.2 r)
        exact h1.trans (congrArg List.flatten h2)
      exact hL.trans (List.flatten_flatten.symm.trans hR.symm)

/-! ### Universe of Bishop Finite Sets (`bishopFinUniverse`) -/

/-- The univalent polynomial universe of Bishop finite sets, defined as the Rezk completion
`rezk listPoly` of the list polynomial functor. -/
@[implicit_reducible]
def bishopFinUniverse : Poly.{1, 0, 0} :=
  rezk listPoly

/-- Base groupoid of `bishopFinUniverse`. -/
@[simp, grind =]
theorem bishopFinUniverse_A :
    bishopFinUniverse.A = EquivFamilyCode (Subtype.val : RezkCarrier listPoly → Type) := rfl

/-- Fiber of `bishopFinUniverse` at a position `c`. -/
@[grind =]
theorem bishopFinUniverse_B_obj (c : bishopFinUniverse.A) :
    bishopFinUniverse.B.obj c = c.code.1 := rfl

/-- Fiber transport map of `bishopFinUniverse` along an equivalence `e : c₁ ⟶ c₂`. -/
@[simp, grind =]
theorem bishopFinUniverse_B_map_apply {c₁ c₂ : bishopFinUniverse.A}
    (e : c₁ ⟶ c₂) (x : c₁.code.1) :
    bishopFinUniverse.B.map e x =
      DFunLike.coe (F := c₁.code.1 ≃ c₂.code.1) e x := rfl

/-- `bishopFinUniverse` is a univalent polynomial universe. -/
theorem isUnivalent_bishopFinUniverse : bishopFinUniverse.IsUnivalent :=
  isUnivalent_rezk listPoly

/-- A type `X : Type` belongs to the Rezk completion carrier of `listPoly` if and only if `X` is a
Bishop finite set (`Finite X`, i.e., merely equivalent to `Fin n` for some `n : ℕ`). -/
theorem mem_rezkCarrier_listPoly_iff (X : Type) :
    (∃ a : listPoly.A, Nonempty (X ≃ listPoly.B.obj a)) ↔ Finite X := by
  constructor
  · rintro ⟨⟨n⟩, ⟨e⟩⟩
    exact Finite.intro e
  · intro hX
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
    exact ⟨⟨n⟩, ⟨e⟩⟩

/-- Every element `X : RezkCarrier listPoly` has a `Finite` underlying carrier type `X.1`. -/
instance instFiniteRezkCarrierListPoly (X : RezkCarrier listPoly) : Finite X.1 :=
  (mem_rezkCarrier_listPoly_iff X.1).mp X.2

/-- Construct a position in `bishopFinUniverse.A` from any `Finite` type `X : Type`. -/
def mkBishopFinCode (X : Type) [Finite X] : bishopFinUniverse.A :=
  ⟨⟨X, (mem_rezkCarrier_listPoly_iff X).mpr ‹Finite X›⟩⟩

/-- Underlying carrier type of `mkBishopFinCode X`. -/
@[simp, grind =]
theorem mkBishopFinCode_code_val (X : Type) [Finite X] :
    (mkBishopFinCode X).code.1 = X := rfl

/-- `bishopFinUniverse.A` possesses positions with non-trivial symmetric-group automorphisms,
witnessed by the transposition `Equiv.swap 0 1` on `Fin 2`. -/
theorem exists_nontrivial_aut_bishopFinUniverse :
    ∃ c : bishopFinUniverse.A, Nontrivial (c ⟶ c) := by
  let c : bishopFinUniverse.A := mkBishopFinCode (Fin 2)
  let idEquiv : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
  let swapEquiv : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  refine ⟨c, ⟨(idEquiv : c ⟶ c), (swapEquiv : c ⟶ c), ?_⟩⟩
  intro h
  have h0 := congr_arg (fun φ : Fin 2 ≃ Fin 2 ↦ φ 0) h
  simp [idEquiv, swapEquiv] at h0

/-- Unit lens `unitPoly ⇆ bishopFinUniverse` classifying the one-element finite type `PUnit`. -/
def bishopFinUnit : unitPoly ⇆ bishopFinUniverse where
  onPos :=
    { obj _ := mkBishopFinCode PUnit
      map _ := Equiv.refl PUnit
      map_id _ := rfl
      map_comp _ _ := rfl }
  onDir _ x := x
  onDir_natural _ _ := rfl

/-- Forward position of `bishopFinUnit`. -/
@[simp, grind =]
theorem bishopFinUnit_onPos_obj (a : UnitPos) :
    bishopFinUnit.onPos.obj a = mkBishopFinCode PUnit := rfl

/-- Morphism map of `bishopFinUnit`. -/
@[simp, grind =]
theorem bishopFinUnit_onPos_map {a₁ a₂ : UnitPos} (u : a₁ ⟶ a₂) :
    bishopFinUnit.onPos.map u = Equiv.refl PUnit := rfl

/-- Backward direction map of `bishopFinUnit`. -/
@[simp, grind =]
theorem bishopFinUnit_onDir (a : UnitPos) (x : PUnit) :
    bishopFinUnit.onDir a x = x := rfl

/-- `bishopFinUnit` is a Cartesian lens. -/
theorem isCartesian_bishopFinUnit : bishopFinUnit.IsCartesian :=
  fun _ ↦ ⟨fun _ _ h ↦ h, fun b ↦ ⟨b, rfl⟩⟩

/-- Dependent sum (`Σ`) lens `(bishopFinUniverse ◃ bishopFinUniverse) ⇆ bishopFinUniverse` sending
`⟨A, B⟩` to `Σ x : A.code.1, (B x).code.1` and acting on morphisms by `Equiv.sigmaCongr` (realized
via `(bishopFinUniverse ◃ bishopFinUniverse).fiberEquiv`). -/
def bishopFinSigma : (bishopFinUniverse ◃ bishopFinUniverse) ⇆ bishopFinUniverse where
  onPos :=
    { obj x := mkBishopFinCode (Σ a : x.fst.code.1, (x.snd a).code.1)
      map u := (bishopFinUniverse ◃ bishopFinUniverse).fiberEquiv u
      map_id x := (bishopFinUniverse ◃ bishopFinUniverse).fiberEquiv_id x
      map_comp u v := (bishopFinUniverse ◃ bishopFinUniverse).fiberEquiv_comp u v }
  onDir _ bd := bd
  onDir_natural _ _ := rfl

/-- Forward position of `bishopFinSigma`. -/
@[simp, grind =]
theorem bishopFinSigma_onPos_obj (x : CompPos bishopFinUniverse bishopFinUniverse) :
    bishopFinSigma.onPos.obj x =
      mkBishopFinCode (Σ a : x.fst.code.1, (x.snd a).code.1) := rfl

/-- Action of `bishopFinSigma.onPos.map` on a dependent pair `⟨a, b⟩`. -/
@[simp, grind =]
theorem bishopFinSigma_onPos_map_apply {x y : CompPos bishopFinUniverse bishopFinUniverse}
    (u : x ⟶ y) (a : x.fst.code.1) (b : (x.snd a).code.1) :
    DFunLike.coe
        (F := (Σ a₀ : x.fst.code.1, (x.snd a₀).code.1) ≃
          (Σ a₁ : y.fst.code.1, (y.snd a₁).code.1))
        (bishopFinSigma.onPos.map u) ⟨a, b⟩ =
      ⟨DFunLike.coe (F := x.fst.code.1 ≃ y.fst.code.1) u.fst a,
        DFunLike.coe (F := (x.snd a).code.1 ≃ _) (u.snd a) b⟩ := rfl

/-- Backward direction map of `bishopFinSigma`. -/
@[simp, grind =]
theorem bishopFinSigma_onDir (x : CompPos bishopFinUniverse bishopFinUniverse)
    (bd : bishopFinUniverse.B.obj (bishopFinSigma.onPos.obj x)) :
    bishopFinSigma.onDir x bd = bd := rfl

/-- `bishopFinSigma` is a Cartesian lens. -/
theorem isCartesian_bishopFinSigma : bishopFinSigma.IsCartesian :=
  fun _ ↦ ⟨fun _ _ h ↦ h, fun b ↦ ⟨b, rfl⟩⟩

/-- Polynomial monad structure on `bishopFinUniverse` with unit `bishopFinUnit` and multiplication
`bishopFinSigma`, together with uniqueness of its monad coherence 2-cells. -/
@[implicit_reducible]
noncomputable def bishopFinPolyMonad :
    Unique (IsPolyMonad bishopFinUniverse bishopFinUnit bishopFinSigma) :=
  isPolyMonad_of_isUnivalent isUnivalent_bishopFinUniverse
    bishopFinUnit isCartesian_bishopFinUnit bishopFinSigma isCartesian_bishopFinSigma

end Papers.arxiv_2409_19176
