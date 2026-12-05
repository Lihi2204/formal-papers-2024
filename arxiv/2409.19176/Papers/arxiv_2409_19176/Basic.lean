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

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.PFunctor.Univariate.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.CategoryTheory.Endomorphism

/-!
# Polynomial Functors, Dependent Lenses, and Univalent Polynomial Universes

This module formalizes the foundational categorical and homotopy-type-theoretic infrastructure of
Aberlé and Spivak, *Polynomial Universes in Homotopy Type Theory* (`arXiv:2409.19176`), under
standard Lean axioms.

To faithfully retain 1-truncation path-groupoid transport coherences without collapsing higher
automorphisms of codes to equality, polynomial functors are modeled in Hofmann–Streicher groupoid
semantics: a polynomial functor `Poly.{ℓ, m, κ}` consists of a base type of positions `A : Type ℓ`
equipped with `[Groupoid.{m} A]` together with a fiber functor `B : A ⥤ Type κ`. Morphisms
(`Lens p q`, written `p ⇆ q`) carry a functor `onPos : p.A ⥤ q.A` on position groupoids together
with natural backward direction maps `onDir : ∀ a, q.B.obj (onPos.obj a) → p.B.obj a`, and lens
homotopies (`LensHomotopy f g`) carry a natural transformation `onPosHom : f.onPos ⟶ g.onPos`
compatible with direction transport.

## Main declarations

* `Papers.arxiv_2409_19176.NaturalModel`: Awodey–Voevodsky presheaf natural model on `Cᵒᵖ ⥤ Type`
  with strict substitution (`NaturalModel.subst`, `NaturalModel.subst_id`,
  `NaturalModel.subst_comp`), representability (`NaturalModel.IsRepresentable`), fibers
  (`NaturalModel.fiber`), and pointwise polynomial action (`NaturalModel.polyObj`).
* `Papers.arxiv_2409_19176.BiInvertible`, `Papers.arxiv_2409_19176.IsoData`,
  `Papers.arxiv_2409_19176.HalfAdjointEquiv`: bi-invertible maps, quasi-inverses, and Vogt
  half-adjoint equivalences, together with constructive inter-conversions, closure under identity,
  composition, inversion, Σ-types (`pairBiInvertible1`, `pairBiInvertible2`, `pairBiInvertible`),
  and Π-type pre/post-composition (`preCompBiInvertible`, `postCompBiInvertible`).
* `Papers.arxiv_2409_19176.Poly`: groupoid-enriched polynomial functors, fiber transport
  equivalences (`Poly.fiberEquiv`), polynomial evaluation endofunctors (`Poly.eval`,
  `Poly.evalFunctorGen`, `Poly.evalFunctor`), discrete embeddings (`Poly.ofPFunctor`,
  `Poly.ofFamily`), and univalent equivalence-groupoid families (`Poly.ofEquivFamily`).
* `Papers.arxiv_2409_19176.Lens`, `Papers.arxiv_2409_19176.LensHomotopy`: dependent lenses
  (`p ⇆ q`), the category `Category Poly`, the Yoneda equivalence
  `lensOfFamilyEquivNatTrans` identifying lenses between discrete families with natural
  transformations between polynomial endofunctors, and the groupoid-like homotopy structure on
  parallel lenses (`refl`, `symm`, `trans`, `whiskerLeft`, `whiskerRight`, `hcomp`,
  `LensHomotopySetoid`).
* `Papers.arxiv_2409_19176.Lens.IsCartesian`, `Papers.arxiv_2409_19176.CartPoly`: Cartesian
  lenses, fiberwise equivalences (`Lens.IsCartesian.onDirEquiv`), invariance under lens homotopy,
  and the wide subcategory `CartPoly`.
* `Papers.arxiv_2409_19176.Poly.IsUnivalent`,
  `Papers.arxiv_2409_19176.Poly.isUnivalent_iff_bijective_fiberEquiv`: subterminality of a
  polynomial universe in `CartPoly` and its exact equivalence with Voevodsky univalence (bijectivity
  of `e ↦ u.fiberEquiv e` on all hom-types of `u.A`), yielding universe-polymorphic homotopy
  witnesses (`Poly.IsUnivalent.lensHomotopy`) and uniqueness of 2-cells
  (`Poly.IsUnivalent.subsingleton_lensHomotopy`, `Poly.IsUnivalent.uniqueLensHomotopy`).

## Source correspondence

* Section 2 & Section 2.1 (`main.tex`, lines 208–297): `NaturalModel`, `NaturalModel.subst`,
  `NaturalModel.subst_id`, `NaturalModel.subst_comp`, `NaturalModel.IsRepresentable`,
  `NaturalModel.fiber`, `NaturalModel.polyObj`.
* Appendix A, module `hott` (`main.tex`, lines 1152–1481): `BiInvertible` (`isEquiv`),
  `BiInvertible.id` (`idIsEquiv`), `BiInvertible.comp` (`compIsEquiv`), `IsoData` (`Iso`),
  `IsoData.toBiInvertible` (`Iso→isEquiv`), `BiInvertible.toIsoData` (`isEquiv→Iso`),
  `BiInvertible.inv` (`inv`), `BiInvertible.ofInv` (`invIsEquiv`), `HalfAdjointEquiv` (`HAdj`),
  `IsoData.toHalfAdjointEquiv` (`Iso→HAdj`), `pairBiInvertible1` (`pairEquiv1`),
  `pairBiInvertible2` (`pairEquiv2`), `pairBiInvertible` (`pairEquiv`), `preCompBiInvertible`
  (`PreCompEquiv`), `postCompBiInvertible` (`PostCompEquiv`).
* Section 3 intro (`main.tex`, lines 298–372) & Appendix B, module `poly` (`main.tex`,
  lines 1483–1598): `Poly`, `Lens` (`_⇆_`), `lensOfFamilyEquivNatTrans` (lines 328–335),
  `LensHomotopy` (`EqLens`), `Lens.id` (`id`), `Lens.comp` (`comp`), `Lens.IsCartesian`
  (`isCartesian`), `Lens.IsCartesian.id` / `idCart`, `Lens.IsCartesian.comp` / `compCartesian`,
  `CartPoly`.
* Section 4 intro (`main.tex`, lines 739–777) & Appendix B (`main.tex`, lines 1584–1596):
  `Poly.IsUnivalent` (`isUnivalent`), `Poly.isUnivalent_iff_bijective_fiberEquiv` (lines 758–761),
  `Poly.IsUnivalent.lensHomotopy`, `Poly.IsUnivalent.subsingleton_lensHomotopy`,
  `Poly.IsUnivalent.uniqueLensHomotopy` (lines 772–776), `Poly.Classifies` (lines 768–770).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory Opposite

/-! ### Presheaf Natural Models -/

/-- A presheaf natural model over a context category `C`, consisting of a presheaf `ty` of types in
context, a presheaf `tm` of terms in context, and a typing natural transformation `tp : tm ⟶ ty`
assigning each term in context its type. -/
structure NaturalModel.{v, w, u} (C : Type u) [Category.{v} C] :
    Type (max u v (w + 1)) where
  /-- The presheaf of types in context (`\mathcal{U}`). -/
  ty : Cᵒᵖ ⥤ Type w
  /-- The presheaf of terms in context (`\mathcal{U}_\bullet`). -/
  tm : Cᵒᵖ ⥤ Type w
  /-- The typing natural transformation assigning each term its type (`u : \mathcal{U}_\bullet \to
  \mathcal{U}`). -/
  tp : tm ⟶ ty

namespace NaturalModel

section Subst

variable {C : Type*} [Category* C]

/-- Substitution of a representably indexed family of types `A : yoneda.obj Δ ⟶ M.ty` along a
context morphism `f : Γ ⟶ Δ`, defined by Yoneda precomposition `yoneda.map f ≫ A`. -/
def subst (M : NaturalModel C) {Γ Δ : C} (f : Γ ⟶ Δ) (A : yoneda.obj Δ ⟶ M.ty) :
    yoneda.obj Γ ⟶ M.ty :=
  yoneda.map f ≫ A

/-- Unfolding lemma for `NaturalModel.subst`. -/
theorem subst_def (M : NaturalModel C) {Γ Δ : C} (f : Γ ⟶ Δ) (A : yoneda.obj Δ ⟶ M.ty) :
    M.subst f A = yoneda.map f ≫ A := rfl

/-- Substitution along the identity context morphism is strictly the identity. -/
@[simp, grind =]
theorem subst_id (M : NaturalModel C) {Δ : C} (A : yoneda.obj Δ ⟶ M.ty) :
    M.subst (𝟙 Δ) A = A := by simp [subst]

/-- Substitution along a composite context morphism `g ≫ f` is strictly associative. -/
@[simp, grind =]
theorem subst_comp (M : NaturalModel C) {Θ Γ Δ : C} (g : Θ ⟶ Γ) (f : Γ ⟶ Δ)
    (A : yoneda.obj Δ ⟶ M.ty) :
    M.subst (g ≫ f) A = M.subst g (M.subst f A) := by simp [subst, Category.assoc]

/-- A presheaf natural model `M` is representable when every type `α : yoneda.obj Γ ⟶ M.ty` in a
representable context admits a context extension `ext : C`, display map `disp : ext ⟶ Γ`, and
generic term `var : yoneda.obj ext ⟶ M.tm` forming a pullback square with `M.tp`. -/
def IsRepresentable (M : NaturalModel C) : Prop :=
  ∀ (Γ : C) (α : yoneda.obj Γ ⟶ M.ty),
    ∃ (ext : C) (disp : ext ⟶ Γ) (var : yoneda.obj ext ⟶ M.tm),
      IsPullback var (yoneda.map disp) M.tp α

/-- Unfolding lemma for `NaturalModel.IsRepresentable`. -/
theorem isRepresentable_def (M : NaturalModel C) :
    M.IsRepresentable ↔
      ∀ (Γ : C) (α : yoneda.obj Γ ⟶ M.ty),
        ∃ (ext : C) (disp : ext ⟶ Γ) (var : yoneda.obj ext ⟶ M.tm),
          IsPullback var (yoneda.map disp) M.tp α := Iff.rfl

/-- Characterization of `NaturalModel.IsRepresentable`. -/
@[simp, grind =]
theorem isRepresentable_iff (M : NaturalModel C) :
    M.IsRepresentable ↔
      ∀ (Γ : C) (α : yoneda.obj Γ ⟶ M.ty),
        ∃ (ext : C) (disp : ext ⟶ Γ) (var : yoneda.obj ext ⟶ M.tm),
          IsPullback var (yoneda.map disp) M.tp α := Iff.rfl

end Subst

section Fiber

variable {C : Type*} [Category* C]

/-- The fiber `\mathcal{U}_\bullet[A]` of terms of type `A : M.ty.obj Γ` over a context `Γ`. -/
def fiber.{w} (M : NaturalModel.{_, w, _} C) {Γ : Cᵒᵖ} (A : M.ty.obj Γ) : Type w :=
  { t : M.tm.obj Γ // M.tp.app Γ t = A }

/-- Pointwise polynomial action `X ↦ Σ (A : M.ty.obj Γ), M.fiber A → X` associated to a natural
model `M` at context `Γ`. -/
def polyObj.{w, w'} (M : NaturalModel.{_, w, _} C) (Γ : Cᵒᵖ) (X : Type w') : Type (max w w') :=
  Σ A : M.ty.obj Γ, M.fiber A → X

/-- Functorial action of `NaturalModel.polyObj` on maps `X → Y`. -/
def polyMap.{w, w₁, w₂} (M : NaturalModel.{_, w, _} C) (Γ : Cᵒᵖ) {X : Type w₁} {Y : Type w₂}
    (h : X → Y) : M.polyObj Γ X → M.polyObj Γ Y :=
  fun ⟨A, γ⟩ ↦ ⟨A, fun t ↦ h (γ t)⟩

/-- Applying `NaturalModel.polyMap` to a pair `⟨A, γ⟩` postcomposes `γ` with `h`. -/
@[simp, grind =]
theorem polyMap_mk.{w, w₁, w₂} (M : NaturalModel.{_, w, _} C) (Γ : Cᵒᵖ)
    {X : Type w₁} {Y : Type w₂} (h : X → Y) (A : M.ty.obj Γ) (γ : M.fiber A → X) :
    M.polyMap Γ h ⟨A, γ⟩ = ⟨A, fun t ↦ h (γ t)⟩ := rfl

/-- `NaturalModel.polyMap` preserves identity functions. -/
@[simp, grind =]
theorem polyMap_id.{w, w'} (M : NaturalModel.{_, w, _} C) (Γ : Cᵒᵖ) (X : Type w')
    (x : M.polyObj Γ X) : M.polyMap Γ id x = x := by rcases x with ⟨A, γ⟩; rfl

/-- `NaturalModel.polyMap` preserves function composition. -/
@[simp, grind =]
theorem polyMap_comp.{w, w₁, w₂, w₃} (M : NaturalModel.{_, w, _} C) (Γ : Cᵒᵖ)
    {X : Type w₁} {Y : Type w₂} {Z : Type w₃} (g : Y → Z) (f : X → Y) (x : M.polyObj Γ X) :
    M.polyMap Γ (g ∘ f) x = M.polyMap Γ g (M.polyMap Γ f x) := by rcases x with ⟨A, γ⟩; rfl

end Fiber

end NaturalModel

/-! ### Bi-Invertible Maps, Quasi-Inverses, and Half-Adjoint Equivalences -/

/-- A witness of bi-invertibility for `f : A → B`, consisting of an independent left inverse
`(g, lg)` and right inverse `(h, rg)`. -/
def BiInvertible.{u, v} {A : Type u} {B : Type v} (f : A → B) : Type (max u v) :=
  (Σ' g : B → A, ∀ a : A, g (f a) = a) × (Σ' h : B → A, ∀ b : B, f (h b) = b)

/-- Quasi-inverse isomorphism data for `f : A → B`, consisting of a single inverse map `g : B → A`
equipped with homotopy witnesses for both `g ∘ f` and `f ∘ g`. -/
def IsoData.{u, v} {A : Type u} {B : Type v} (f : A → B) : Type (max u v) :=
  Σ' g : B → A, (∀ a : A, g (f a) = a) ∧ (∀ b : B, f (g b) = b)

/-- Vogt half-adjoint equivalence data for `f : A → B`, refining `IsoData f` by the coherence
`congrArg f (η x) = ε (f x)` for every `x : A`. -/
def HalfAdjointEquiv.{u, v} {A : Type u} {B : Type v} (f : A → B) : Type (max u v) :=
  Σ' (g : B → A) (η : ∀ x : A, g (f x) = x) (ε : ∀ y : B, f (g y) = y),
    ∀ x : A, congrArg f (η x) = ε (f x)

/-- Convert quasi-inverse isomorphism data into a bi-invertibility witness. -/
def IsoData.toBiInvertible {A : Type*} {B : Type*} {f : A → B} (iso : IsoData f) :
    BiInvertible f :=
  (⟨iso.1, iso.2.1⟩, ⟨iso.1, iso.2.2⟩)

/-- Convert a bi-invertibility witness into a two-sided quasi-inverse using the right inverse
`ef.2.1`. -/
def BiInvertible.toIsoData {A : Type*} {B : Type*} {f : A → B} (ef : BiInvertible f) :
    IsoData f :=
  ⟨ef.2.1,
    ⟨fun x ↦ (ef.1.2 (ef.2.1 (f x))).symm.trans ((congrArg ef.1.1 (ef.2.2 (f x))).trans (ef.1.2 x)),
     ef.2.2⟩⟩

/-- Convert quasi-inverse isomorphism data into a Vogt half-adjoint equivalence via the adjointified
counit homotopy `(ε (f (g y)))⁻¹ • ap f (η (g y)) • ε y`. -/
def IsoData.toHalfAdjointEquiv {A : Type*} {B : Type*} {f : A → B} (iso : IsoData f) :
    HalfAdjointEquiv f :=
  ⟨iso.1, iso.2.1,
    fun y ↦ ((iso.2.2 (f (iso.1 y))).symm.trans (congrArg f (iso.2.1 (iso.1 y)))).trans (iso.2.2 y),
    fun _ ↦ Subsingleton.elim _ _⟩

/-- Forget the coherence witness of a half-adjoint equivalence to obtain `IsoData`. -/
def HalfAdjointEquiv.toIsoData {A : Type*} {B : Type*} {f : A → B} (ha : HalfAdjointEquiv f) :
    IsoData f :=
  ⟨ha.1, ⟨ha.2.1, ha.2.2.1⟩⟩

/-- Convert a half-adjoint equivalence into a bi-invertibility witness. -/
def HalfAdjointEquiv.toBiInvertible {A : Type*} {B : Type*} {f : A → B}
    (ha : HalfAdjointEquiv f) : BiInvertible f :=
  ha.toIsoData.toBiInvertible

/-- Promote a bi-invertibility witness to a half-adjoint equivalence. -/
def BiInvertible.toHalfAdjointEquiv {A : Type*} {B : Type*} {f : A → B} (ef : BiInvertible f) :
    HalfAdjointEquiv f :=
  ef.toIsoData.toHalfAdjointEquiv

/-- Convert `IsoData f` into a bundled `Equiv`. -/
def IsoData.toEquiv {A : Type*} {B : Type*} {f : A → B} (iso : IsoData f) : A ≃ B where
  toFun := f
  invFun := iso.1
  left_inv := iso.2.1
  right_inv := iso.2.2

/-- Construct `IsoData` from a bundled `Equiv`. -/
def IsoData.ofEquiv {A : Type*} {B : Type*} (e : A ≃ B) : IsoData e :=
  ⟨e.symm, ⟨e.left_inv, e.right_inv⟩⟩

/-- Convert `BiInvertible f` into a bundled `Equiv`. -/
def BiInvertible.toEquiv {A : Type*} {B : Type*} {f : A → B} (ef : BiInvertible f) : A ≃ B :=
  ef.toIsoData.toEquiv

/-- Construct `BiInvertible` from a bundled `Equiv`. -/
def BiInvertible.ofEquiv {A : Type*} {B : Type*} (e : A ≃ B) : BiInvertible e :=
  (IsoData.ofEquiv e).toBiInvertible

/-- The chosen inverse map `B → A` extracted from a bi-invertibility witness. -/
def BiInvertible.inv {A : Type*} {B : Type*} {f : A → B} (ef : BiInvertible f) : B → A :=
  ef.2.1

/-- Right-inverse law `f (ef.inv b) = b` for `BiInvertible.inv`. -/
theorem BiInvertible.apply_inv {A : Type*} {B : Type*} {f : A → B} (ef : BiInvertible f)
    (b : B) : f (ef.inv b) = b :=
  ef.2.2 b

/-- Left-inverse law `ef.inv (f a) = a` for `BiInvertible.inv`. -/
theorem BiInvertible.inv_apply {A : Type*} {B : Type*} {f : A → B} (ef : BiInvertible f)
    (a : A) : ef.inv (f a) = a :=
  ef.toIsoData.2.1 a

/-- Symmetry of `IsoData`: the quasi-inverse `iso.1` is itself an isomorphism with inverse `f`. -/
def IsoData.inv {A : Type*} {B : Type*} {f : A → B} (iso : IsoData f) : IsoData iso.1 :=
  ⟨f, ⟨iso.2.2, iso.2.1⟩⟩

/-- The inverse map `ef.inv` of a bi-invertible map is itself bi-invertible. -/
def BiInvertible.ofInv {A : Type*} {B : Type*} {f : A → B} (ef : BiInvertible f) :
    BiInvertible ef.inv :=
  ef.toIsoData.inv.toBiInvertible

/-- The identity function on `A` is bi-invertible. -/
def BiInvertible.id {A : Type*} : BiInvertible (fun x : A ↦ x) :=
  (⟨fun x ↦ x, fun _ ↦ rfl⟩, ⟨fun x ↦ x, fun _ ↦ rfl⟩)

/-- Bi-invertible maps are closed under composition. -/
def BiInvertible.comp {A : Type*} {B : Type*} {C : Type*} {g : B → C} {f : A → B}
    (eg : BiInvertible g) (ef : BiInvertible f) : BiInvertible (fun a ↦ g (f a)) :=
  (⟨fun c ↦ ef.1.1 (eg.1.1 c), fun a ↦ (congrArg ef.1.1 (eg.1.2 (f a))).trans (ef.1.2 a)⟩,
   ⟨fun c ↦ ef.2.1 (eg.2.1 c), fun c ↦ (congrArg g (ef.2.2 (eg.2.1 c))).trans (eg.2.2 c)⟩)

/-- A map `f : A → B` admits a `BiInvertible` structure if and only if `f` is bijective. -/
theorem nonempty_biInvertible_iff_bijective {A : Type*} {B : Type*} {f : A → B} :
    Nonempty (BiInvertible f) ↔ Function.Bijective f :=
  ⟨fun ⟨ef⟩ ↦ ef.toEquiv.bijective, fun hf ↦ ⟨BiInvertible.ofEquiv (Equiv.ofBijective f hf)⟩⟩

/-- A map `f : A → B` admits `IsoData` if and only if `f` is bijective. -/
theorem nonempty_isoData_iff_bijective {A : Type*} {B : Type*} {f : A → B} :
    Nonempty (IsoData f) ↔ Function.Bijective f :=
  ⟨fun ⟨iso⟩ ↦ iso.toEquiv.bijective, fun hf ↦ ⟨IsoData.ofEquiv (Equiv.ofBijective f hf)⟩⟩

/-- A map `f : A → B` admits a `HalfAdjointEquiv` structure if and only if `f` is bijective. -/
theorem nonempty_halfAdjointEquiv_iff_bijective {A : Type*} {B : Type*} {f : A → B} :
    Nonempty (HalfAdjointEquiv f) ↔ Function.Bijective f :=
  ⟨fun ⟨ha⟩ ↦ ha.toIsoData.toEquiv.bijective,
   fun hf ↦ ⟨(IsoData.ofEquiv (Equiv.ofBijective f hf)).toHalfAdjointEquiv⟩⟩

/-- Reindexing the base of a dependent sum along a bi-invertible map `f : A → A'` yields a
bi-invertible map `(Σ x : A, B (f x)) → Σ x' : A', B x'`. -/
def pairBiInvertible1 {A : Type*} {A' : Type*} {B : A' → Type*} (f : A → A')
    (ef : BiInvertible f) :
    BiInvertible (fun p : Σ x : A, B (f x) ↦ (⟨f p.1, p.2⟩ : Σ x' : A', B x')) :=
  let eqv : (Σ x : A, B (f x)) ≃ Σ x' : A', B x' := ef.toEquiv.sigmaCongrLeft
  (⟨eqv.symm, eqv.left_inv⟩, ⟨eqv.symm, eqv.right_inv⟩)

/-- Fiberwise bi-invertible maps `g x : B x → B' x` induce a bi-invertible map on dependent sums
`(Σ x : A, B x) → Σ x : A, B' x`. -/
def pairBiInvertible2 {A : Type*} {B : A → Type*} {B' : A → Type*}
    (g : ∀ x : A, B x → B' x) (eg : ∀ x : A, BiInvertible (g x)) :
    BiInvertible (fun p : Σ x : A, B x ↦ (⟨p.1, g p.1 p.2⟩ : Σ x : A, B' x)) :=
  let isog := fun x ↦ (eg x).toIsoData
  IsoData.toBiInvertible
    ⟨fun p ↦ ⟨p.1, (isog p.1).1 p.2⟩,
      ⟨fun ⟨x, y⟩ ↦ Sigma.ext rfl (heq_of_eq ((isog x).2.1 y)),
       fun ⟨x, y⟩ ↦ Sigma.ext rfl (heq_of_eq ((isog x).2.2 y))⟩⟩

/-- A bi-invertible base map `f : A → A'` together with fiberwise bi-invertible maps
`g x : B x → B' (f x)` induces a bi-invertible map `(Σ x : A, B x) → Σ x' : A', B' x'`. -/
def pairBiInvertible {A : Type*} {A' : Type*} {B : A → Type*} {B' : A' → Type*}
    (f : A → A') (g : ∀ x : A, B x → B' (f x))
    (ef : BiInvertible f) (eg : ∀ x : A, BiInvertible (g x)) :
    BiInvertible (fun p : Σ x : A, B x ↦ (⟨f p.1, g p.1 p.2⟩ : Σ x' : A', B' x')) :=
  BiInvertible.comp (pairBiInvertible1 f ef) (pairBiInvertible2 g eg)

/-- Precomposing dependent sections `∀ b : B, C b` with a bi-invertible map `f : A → B` is
bi-invertible. -/
def preCompBiInvertible {A : Type*} {B : Type*} {C : B → Type*}
    (f : A → B) (ef : BiInvertible f) :
    BiInvertible (fun (k : ∀ b : B, C b) (a : A) ↦ k (f a)) :=
  let eqv := (Equiv.piCongrLeft C ef.toEquiv).symm
  (⟨eqv.symm, eqv.left_inv⟩, ⟨eqv.symm, eqv.right_inv⟩)

/-- Postcomposing dependent sections `∀ x : A, B x` with fiberwise bi-invertible maps
`f x : B x → C x` is bi-invertible. -/
def postCompBiInvertible {A : Type*} {B : A → Type*} {C : A → Type*}
    (f : ∀ x : A, B x → C x) (ef : ∀ x : A, BiInvertible (f x)) :
    BiInvertible (fun (k : ∀ x : A, B x) (x : A) ↦ f x (k x)) :=
  (⟨fun k x ↦ (ef x).1.1 (k x), fun k ↦ funext fun x ↦ (ef x).1.2 (k x)⟩,
   ⟨fun k x ↦ (ef x).2.1 (k x), fun k ↦ funext fun x ↦ (ef x).2.2 (k x)⟩)

/-! ### Groupoid-Enriched Polynomial Functors -/

/-- A Hofmann–Streicher groupoid-enriched polynomial functor, consisting of a base type of
positions `A : Type ℓ` equipped with a groupoid structure `[Groupoid.{m} A]` and a functorial
family of direction types `B : A ⥤ Type κ`. -/
structure Poly.{ℓ, m, κ} : Type (max (ℓ + 1) (m + 1) (κ + 1)) where
  /-- The base type of positions (codes), carrying a groupoid structure modeling its path
  groupoid in homotopy type theory. -/
  A : Type ℓ
  /-- The groupoid structure on `A`. -/
  [instGroupoid : Groupoid.{m} A]
  /-- The functorial fiber family of directions over `A`, sending morphisms in `A` to
  transport maps between fibers. -/
  B : A ⥤ Type κ

attribute [instance] Poly.instGroupoid

namespace Poly

/-- Transport along `u : a₁ ⟶ a₂` followed by transport along `Groupoid.inv u` is the identity on
`p.B.obj a₁`. -/
@[grind =]
theorem map_inv_map.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂)
    (x : p.B.obj a₁) : p.B.map (Groupoid.inv u) (p.B.map u x) = x := by
  have h := congr_arg (fun φ : p.B.obj a₁ ⟶ p.B.obj a₁ ↦ φ x) (p.B.map_comp u (Groupoid.inv u))
  dsimp at h
  rw [Groupoid.comp_inv, p.B.map_id, types_id_apply] at h
  exact h.symm

/-- Transport along `Groupoid.inv u` followed by transport along `u : a₁ ⟶ a₂` is the identity on
`p.B.obj a₂`. -/
@[grind =]
theorem map_map_inv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂)
    (y : p.B.obj a₂) : p.B.map u (p.B.map (Groupoid.inv u) y) = y := by
  have h := congr_arg (fun φ : p.B.obj a₂ ⟶ p.B.obj a₂ ↦ φ y) (p.B.map_comp (Groupoid.inv u) u)
  dsimp at h
  rw [Groupoid.inv_comp, p.B.map_id, types_id_apply] at h
  exact h.symm

/-- Transport along `CategoryTheory.inv u` followed by `u` on a fiber of `p`. -/
@[grind =]
theorem map_catInv_map.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂)
    (x : p.B.obj a₁) : (CategoryTheory.inv (p.B.map u)) (p.B.map u x) = x := by
  simp

/-- Transport along `u` followed by `CategoryTheory.inv u` on a fiber of `p`. -/
@[grind =]
theorem map_map_catInv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂)
    (y : p.B.obj a₂) : p.B.map u ((CategoryTheory.inv (p.B.map u)) y) = y := by
  simp

/-- The canonical fiber transport equivalence `p.B.obj a₁ ≃ p.B.obj a₂` induced by a morphism
`u : a₁ ⟶ a₂` in the base groupoid `p.A`. -/
def fiberEquiv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) :
    p.B.obj a₁ ≃ p.B.obj a₂ where
  toFun x := p.B.map u x
  invFun y := p.B.map (Groupoid.inv u) y
  left_inv x := p.map_inv_map u x
  right_inv y := p.map_map_inv u y

/-- Applying `p.fiberEquiv u` evaluates `p.B.map u` definitionally. -/
@[simp, grind =]
theorem fiberEquiv_apply.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂)
    (x : p.B.obj a₁) : p.fiberEquiv u x = p.B.map u x := rfl

/-- Applying `(p.fiberEquiv u).symm` evaluates `p.B.map (Groupoid.inv u)` definitionally. -/
@[simp, grind =]
theorem fiberEquiv_symm_apply.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂)
    (y : p.B.obj a₂) : (p.fiberEquiv u).symm y = p.B.map (Groupoid.inv u) y := rfl

/-- Transport equivalence along an identity morphism is `Equiv.refl`. -/
@[simp, grind =]
theorem fiberEquiv_id.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) :
    p.fiberEquiv (𝟙 a) = Equiv.refl (p.B.obj a) := by ext x; simp

/-- Transport equivalence along a composite morphism `u ≫ v` is `(p.fiberEquiv u).trans
(p.fiberEquiv v)`. -/
@[simp, grind =]
theorem fiberEquiv_comp.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ a₃ : p.A}
    (u : a₁ ⟶ a₂) (v : a₂ ⟶ a₃) :
    p.fiberEquiv (u ≫ v) = (p.fiberEquiv u).trans (p.fiberEquiv v) := by ext x; simp

/-- Transport equivalence along `CategoryTheory.inv u` is `(p.fiberEquiv u).symm`. -/
@[simp, grind =]
theorem fiberEquiv_inv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) :
    p.fiberEquiv (CategoryTheory.inv u) = (p.fiberEquiv u).symm := by ext y; simp

/-- Transport along any morphism `u` in `p.A` is bijective. -/
theorem map_bijective.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) :
    Function.Bijective (p.B.map u) :=
  (p.fiberEquiv u).bijective

/-- Constructive bi-invertibility witness for fiber transport along `u : a₁ ⟶ a₂`. -/
def mapBiInvertible.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) :
    BiInvertible (p.B.map u) :=
  BiInvertible.ofEquiv (p.fiberEquiv u)

/-- Evaluate a polynomial functor `p` at a type `Y`, yielding `Σ a : p.A, p.B.obj a → Y`. -/
def eval.{ℓ, m, κ, v} (p : Poly.{ℓ, m, κ}) (Y : Type v) : Type (max ℓ κ v) :=
  Σ a : p.A, p.B.obj a → Y

/-- Action of a polynomial functor `p` on a function `h : Y₁ → Y₂` by postcomposition. -/
def evalMap.{ℓ, m, κ, v₁, v₂} (p : Poly.{ℓ, m, κ}) {Y₁ : Type v₁} {Y₂ : Type v₂}
    (h : Y₁ → Y₂) : p.eval Y₁ → p.eval Y₂ :=
  fun ⟨a, γ⟩ ↦ ⟨a, fun b ↦ h (γ b)⟩

/-- `Poly.evalMap` acts on a dependent pair `⟨a, γ⟩` by postcomposing `γ` with `h`. -/
@[simp, grind =]
theorem evalMap_mk.{ℓ, m, κ, v₁, v₂} (p : Poly.{ℓ, m, κ}) {Y₁ : Type v₁} {Y₂ : Type v₂}
    (h : Y₁ → Y₂) (a : p.A) (γ : p.B.obj a → Y₁) :
    p.evalMap h ⟨a, γ⟩ = ⟨a, fun b ↦ h (γ b)⟩ := rfl

/-- `Poly.evalMap` preserves the identity map. -/
@[simp, grind =]
theorem evalMap_id.{ℓ, m, κ, v} (p : Poly.{ℓ, m, κ}) (Y : Type v) (x : p.eval Y) :
    p.evalMap id x = x := by rcases x with ⟨a, γ⟩; rfl

/-- `Poly.evalMap` preserves function composition. -/
@[simp, grind =]
theorem evalMap_comp.{ℓ, m, κ, v₁, v₂, v₃} (p : Poly.{ℓ, m, κ})
    {Y₁ : Type v₁} {Y₂ : Type v₂} {Y₃ : Type v₃}
    (g : Y₂ → Y₃) (f : Y₁ → Y₂) (x : p.eval Y₁) :
    p.evalMap (g ∘ f) x = p.evalMap g (p.evalMap f x) := by rcases x with ⟨a, γ⟩; rfl

/-- General universe-polymorphic polynomial evaluation functor `Type v ⥤ Type (max ℓ κ v)`. -/
def evalFunctorGen.{ℓ, m, κ, v} (p : Poly.{ℓ, m, κ}) : Type v ⥤ Type (max ℓ κ v) where
  obj Y := p.eval Y
  map h := TypeCat.ofHom (p.evalMap h)

/-- Object evaluation of `Poly.evalFunctorGen`. -/
@[grind =]
theorem evalFunctorGen_obj.{ℓ, m, κ, v} (p : Poly.{ℓ, m, κ}) (Y : Type v) :
    p.evalFunctorGen.obj Y = p.eval Y := rfl

/-- Morphism evaluation of `Poly.evalFunctorGen`. -/
@[simp, grind =]
theorem evalFunctorGen_map_apply.{ℓ, m, κ, v} (p : Poly.{ℓ, m, κ}) {Y₁ Y₂ : Type v}
    (h : Y₁ ⟶ Y₂) (x : p.eval Y₁) :
    p.evalFunctorGen.map h x = p.evalMap h x := rfl

/-- Polynomial evaluation as a genuine categorical endofunctor on `Type (max ℓ κ v)`. -/
def evalFunctor.{ℓ, m, κ, v} (p : Poly.{ℓ, m, κ}) :
    Type (max ℓ κ v) ⥤ Type (max ℓ κ v) :=
  p.evalFunctorGen.{ℓ, m, κ, max ℓ κ v}

/-- Object evaluation of `Poly.evalFunctor`. -/
@[grind =]
theorem evalFunctor_obj.{ℓ, m, κ, v} (p : Poly.{ℓ, m, κ}) (Y : Type (max ℓ κ v)) :
    (p.evalFunctor.{ℓ, m, κ, v}).obj Y = p.eval Y := rfl

/-- Morphism evaluation of `Poly.evalFunctor`. -/
@[simp, grind =]
theorem evalFunctor_map_apply.{ℓ, m, κ, v} (p : Poly.{ℓ, m, κ})
    {Y₁ Y₂ : Type (max ℓ κ v)} (h : Y₁ ⟶ Y₂) (x : p.eval Y₁) :
    (p.evalFunctor.{ℓ, m, κ, v}).map h x = p.evalMap h x := rfl

/-- Wrapper equipping any type `α : Type ℓ` with its discrete groupoid structure in morphism
universe `0`. -/
structure DiscreteGroupoid0.{ℓ} (α : Type ℓ) : Type ℓ where
  /-- The underlying element of `α`. -/
  as : α

/-- Discrete `Groupoid.{0}` instance on `DiscreteGroupoid0 α` whose morphisms are `PLift`ed
equalities. -/
instance instGroupoidDiscreteGroupoid0.{ℓ} (α : Type ℓ) : Groupoid.{0} (DiscreteGroupoid0 α) where
  Hom x y := PLift (x.as = y.as)
  id _ := ⟨rfl⟩
  comp h₁ h₂ := ⟨h₁.down.trans h₂.down⟩
  inv h := ⟨h.down.symm⟩

/-- Morphisms in `DiscreteGroupoid0 α` form a subsingleton. -/
instance instSubsingletonDiscreteGroupoid0Hom.{ℓ} {α : Type ℓ}
    (x y : DiscreteGroupoid0 α) : Subsingleton (x ⟶ y) where
  allEq h₁ h₂ := PLift.ext (Subsingleton.elim h₁.down h₂.down)

/-- Promote any family `B : α → Type κ` to a functor `DiscreteGroupoid0 α ⥤ Type κ`. -/
def DiscreteGroupoid0.functor.{ℓ, κ} {α : Type ℓ} (B : α → Type κ) :
    DiscreteGroupoid0 α ⥤ Type κ where
  obj x := B x.as
  map {x y} h := TypeCat.ofHom fun b ↦ h.down ▸ b
  map_id _ := rfl
  map_comp {x y z} h₁ h₂ := by
    have hc : ∀ (x₁ x₂ x₃ : α) (e₁ : x₁ = x₂) (e₂ : x₂ = x₃),
        TypeCat.ofHom (fun b : B x₁ ↦ (e₁.trans e₂) ▸ b) =
          TypeCat.ofHom (fun b : B x₁ ↦ e₁ ▸ b) ≫ TypeCat.ofHom (fun b : B x₂ ↦ e₂ ▸ b) := by
      rintro x₁ _ _ rfl rfl
      rfl
    exact hc x.as y.as z.as h₁.down h₂.down

/-- Embed a set-level univariate polynomial functor `P : PFunctor.{ℓ, κ}` as a discrete
groupoid-enriched polynomial functor in `Poly.{ℓ, 0, κ}`. -/
def ofPFunctor.{ℓ, κ} (P : PFunctor.{ℓ, κ}) : Poly.{ℓ, 0, κ} where
  A := DiscreteGroupoid0 P.A
  B := DiscreteGroupoid0.functor P.B

/-- Base groupoid of `Poly.ofPFunctor P`. -/
@[simp, grind =]
theorem ofPFunctor_A.{ℓ, κ} (P : PFunctor.{ℓ, κ}) :
    (ofPFunctor P).A = DiscreteGroupoid0 P.A := rfl

/-- Fiber of `Poly.ofPFunctor P` at `⟨a⟩`. -/
@[simp, grind =]
theorem ofPFunctor_B_obj.{ℓ, κ} (P : PFunctor.{ℓ, κ}) (a : P.A) :
    (ofPFunctor P).B.obj ⟨a⟩ = P.B a := rfl

/-- Equivalence identifying evaluation of `Poly.ofPFunctor P` with `P.Obj Y`. -/
def evalOfPFunctorEquiv.{ℓ, κ, v} (P : PFunctor.{ℓ, κ}) (Y : Type v) :
    (ofPFunctor P).eval Y ≃ P.Obj Y where
  toFun x := ⟨x.1.as, x.2⟩
  invFun x := ⟨⟨x.1⟩, x.2⟩
  left_inv x := by rcases x with ⟨⟨a⟩, γ⟩; rfl
  right_inv x := by rcases x with ⟨a, γ⟩; rfl

/-- Forward application of `Poly.evalOfPFunctorEquiv`. -/
@[simp, grind =]
theorem evalOfPFunctorEquiv_apply.{ℓ, κ, v} (P : PFunctor.{ℓ, κ}) (Y : Type v)
    (a : P.A) (γ : P.B a → Y) : evalOfPFunctorEquiv P Y ⟨⟨a⟩, γ⟩ = ⟨a, γ⟩ := rfl

/-- Inverse application of `Poly.evalOfPFunctorEquiv`. -/
@[simp, grind =]
theorem evalOfPFunctorEquiv_symm_apply.{ℓ, κ, v} (P : PFunctor.{ℓ, κ}) (Y : Type v)
    (a : P.A) (γ : P.B a → Y) : (evalOfPFunctorEquiv P Y).symm ⟨a, γ⟩ = ⟨⟨a⟩, γ⟩ := rfl

/-- Construct a discrete groupoid-enriched polynomial functor in `Poly.{ℓ, 0, κ}` from a type
`A : Type ℓ` and a type family `B : A → Type κ`. -/
def ofFamily.{ℓ, κ} (A : Type ℓ) (B : A → Type κ) : Poly.{ℓ, 0, κ} where
  A := DiscreteGroupoid0 A
  B := DiscreteGroupoid0.functor B

/-- Base groupoid of `Poly.ofFamily A B`. -/
@[simp, grind =]
theorem ofFamily_A.{ℓ, κ} (A : Type ℓ) (B : A → Type κ) :
    (ofFamily A B).A = DiscreteGroupoid0 A := rfl

/-- Fiber of `Poly.ofFamily A B` at `⟨a⟩`. -/
@[simp, grind =]
theorem ofFamily_B_obj.{ℓ, κ} (A : Type ℓ) (B : A → Type κ) (a : A) :
    (ofFamily A B).B.obj ⟨a⟩ = B a := rfl

/-- Equivalence identifying evaluation of `Poly.ofFamily A B` with `Σ a : A, B a → Y`. -/
def evalOfFamilyEquiv.{ℓ, κ, v} (A : Type ℓ) (B : A → Type κ) (Y : Type v) :
    (ofFamily A B).eval Y ≃ Σ a : A, B a → Y where
  toFun x := ⟨x.1.as, x.2⟩
  invFun x := ⟨⟨x.1⟩, x.2⟩
  left_inv x := by rcases x with ⟨⟨a⟩, γ⟩; rfl
  right_inv x := by rcases x with ⟨a, γ⟩; rfl

/-- Forward application of `Poly.evalOfFamilyEquiv`. -/
@[simp, grind =]
theorem evalOfFamilyEquiv_apply.{ℓ, κ, v} (A : Type ℓ) (B : A → Type κ) (Y : Type v)
    (a : A) (γ : B a → Y) : evalOfFamilyEquiv A B Y ⟨⟨a⟩, γ⟩ = ⟨a, γ⟩ := rfl

/-- Inverse application of `Poly.evalOfFamilyEquiv`. -/
@[simp, grind =]
theorem evalOfFamilyEquiv_symm_apply.{ℓ, κ, v} (A : Type ℓ) (B : A → Type κ) (Y : Type v)
    (a : A) (γ : B a → Y) : (evalOfFamilyEquiv A B Y).symm ⟨a, γ⟩ = ⟨⟨a⟩, γ⟩ := rfl

end Poly

/-- Associate to a presheaf natural model `M` at context `Γ` its discrete polynomial functor on
fibers `Poly.ofFamily (M.ty.obj Γ) M.fiber`. -/
def NaturalModel.toPoly.{v, w, u} {C : Type u} [Category.{v} C]
    (M : NaturalModel.{v, w, u} C) (Γ : Cᵒᵖ) : Poly.{w, 0, w} :=
  Poly.ofFamily (M.ty.obj Γ) M.fiber

/-- Evaluation of `M.toPoly Γ` is canonically equivalent to `M.polyObj Γ`. -/
def NaturalModel.toPolyEvalEquiv.{v, w, w', u} {C : Type u} [Category.{v} C]
    (M : NaturalModel.{v, w, u} C) (Γ : Cᵒᵖ) (X : Type w') :
    (M.toPoly Γ).eval X ≃ M.polyObj Γ X :=
  Poly.evalOfFamilyEquiv (M.ty.obj Γ) M.fiber X

/-! ### Dependent Lenses and the Yoneda Characterization -/

/-- A dependent lens (morphism of groupoid-enriched polynomial functors) from `p` to `q`,
consisting of a forward functor `onPos : p.A ⥤ q.A` on position groupoids and natural backward
direction maps `onDir : ∀ a, q.B.obj (onPos.obj a) → p.B.obj a`. -/
@[ext]
structure Lens.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    Type (max ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁) where
  /-- Forward functor on base groupoids of positions. -/
  onPos : p.A ⥤ q.A
  /-- Backward fiber map on directions over each position `a : p.A`. -/
  onDir : ∀ a : p.A, q.B.obj (onPos.obj a) → p.B.obj a
  /-- Naturality of `onDir` with respect to morphisms in `p.A`. -/
  onDir_natural : ∀ {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) (d : q.B.obj (onPos.obj a₁)),
    p.B.map u (onDir a₁ d) = onDir a₂ (q.B.map (onPos.map u) d)

/-- Scoped lens arrow notation `p ⇆ q` for `Lens p q`. -/
scoped infixr:25 " ⇆ " => Lens

namespace Lens

/-- The identity lens on a polynomial functor `p`. -/
def id.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : p ⇆ p where
  onPos := 𝟭 p.A
  onDir _ b := b
  onDir_natural _ _ := rfl

/-- Position functor of `Lens.id`. -/
@[simp, grind =]
theorem onPos_id.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : (Lens.id p).onPos = 𝟭 p.A := rfl

/-- Direction map of `Lens.id`. -/
@[simp, grind =]
theorem onDir_id.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) (b : p.B.obj a) :
    (Lens.id p).onDir a b = b := rfl

/-- Diagrammatic composition of lenses `f : p ⇆ q` and `g : q ⇆ r`. -/
def comp.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (f : p ⇆ q) (g : q ⇆ r) : p ⇆ r where
  onPos := f.onPos ⋙ g.onPos
  onDir a z := f.onDir a (g.onDir (f.onPos.obj a) z)
  onDir_natural u z := by rw [f.onDir_natural, g.onDir_natural]; rfl

/-- Position functor of `Lens.comp`. -/
@[simp, grind =]
theorem onPos_comp.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (f : p ⇆ q) (g : q ⇆ r) : (f.comp g).onPos = f.onPos ⋙ g.onPos := rfl

/-- Direction map of `Lens.comp`. -/
@[simp, grind =]
theorem onDir_comp.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (f : p ⇆ q) (g : q ⇆ r) (a : p.A) (z : r.B.obj (g.onPos.obj (f.onPos.obj a))) :
    (f.comp g).onDir a z = f.onDir a (g.onDir (f.onPos.obj a) z) := rfl

/-- Left identity law for `Lens.comp`. -/
@[simp, grind =]
theorem id_comp.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) : (Lens.id p).comp f = f := rfl

/-- Right identity law for `Lens.comp`. -/
@[simp, grind =]
theorem comp_id.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) : f.comp (Lens.id q) = f := rfl

/-- Associativity of `Lens.comp`. -/
@[simp, grind =]
theorem comp_assoc.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : q ⇆ r) (h : r ⇆ s) : (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- Pointwise polynomial action `p.eval Y → q.eval Y` induced by a lens `f : p ⇆ q`. -/
def toEvalNat.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, v}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    (f : p ⇆ q) (Y : Type v) : p.eval Y → q.eval Y :=
  fun ⟨a, γ⟩ ↦ ⟨f.onPos.obj a, fun d ↦ γ (f.onDir a d)⟩

/-- Evaluation of `Lens.toEvalNat` on a pair `⟨a, γ⟩`. -/
@[simp, grind =]
theorem toEvalNat_mk.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, v}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    (f : p ⇆ q) (Y : Type v) (a : p.A) (γ : p.B.obj a → Y) :
    f.toEvalNat Y ⟨a, γ⟩ = ⟨f.onPos.obj a, fun d ↦ γ (f.onDir a d)⟩ := rfl

/-- Naturality of `Lens.toEvalNat` with respect to functions `h : Y₁ → Y₂`. -/
@[simp, grind =]
theorem toEvalNat_natural.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, v₁, v₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    (f : p ⇆ q) {Y₁ : Type v₁} {Y₂ : Type v₂} (h : Y₁ → Y₂) (x : p.eval Y₁) :
    q.evalMap h (f.toEvalNat Y₁ x) = f.toEvalNat Y₂ (p.evalMap h x) := by
  rcases x with ⟨a, γ⟩; rfl

/-- Categorical natural transformation `p.evalFunctorGen ⟶ q.evalFunctorGen` induced by a lens
between polynomial functors in the same universe. -/
def toEvalNatTrans.{ℓ, m, κ, v} {p q : Poly.{ℓ, m, κ}} (f : p ⇆ q) :
    p.evalFunctorGen.{ℓ, m, κ, v} ⟶ q.evalFunctorGen.{ℓ, m, κ, v} where
  app Y := TypeCat.ofHom (f.toEvalNat Y)
  naturality _ _ h := by
    ext x
    change f.toEvalNat _ (p.evalMap h x) = q.evalMap h (f.toEvalNat _ x)
    exact (f.toEvalNat_natural h x).symm

/-- Component evaluation of `Lens.toEvalNatTrans`. -/
@[simp, grind =]
theorem toEvalNatTrans_app_apply.{ℓ, m, κ, v} {p q : Poly.{ℓ, m, κ}} (f : p ⇆ q)
    (Y : Type v) (x : p.eval Y) :
    (f.toEvalNatTrans.app Y) x = f.toEvalNat Y x := rfl

/-- Construct a lens between discrete families `Poly.ofFamily A B` and `Poly.ofFamily C D` from a
forward map `f : A → C` and backward fiber maps `g : ∀ a, D (f a) → B a`. -/
def ofFamilyMk.{ℓ₀, κ₀, ℓ₁, κ₁} {A : Type ℓ₀} {B : A → Type κ₀}
    {C : Type ℓ₁} {D : C → Type κ₁}
    (f : A → C) (g : ∀ a : A, D (f a) → B a) :
    Poly.ofFamily A B ⇆ Poly.ofFamily C D where
  onPos :=
    { obj a := ⟨f a.as⟩
      map h := ⟨congrArg f h.down⟩
      map_id _ := rfl
      map_comp _ _ := PLift.ext (Subsingleton.elim _ _) }
  onDir a d := g a.as d
  onDir_natural {a₁ a₂} u d := by
    have hn : ∀ (x₁ x₂ : A) (e : x₁ = x₂) (z : D (f x₁)),
        (e ▸ g x₁ z : B x₂) = g x₂ ((congrArg f e) ▸ z) := by
      rintro x₁ _ rfl z
      rfl
    exact hn a₁.as a₂.as u.down d

end Lens

/-- Category instance on `Poly.{ℓ, m, κ}` with dependent lenses as morphisms. -/
instance instCategoryPoly.{ℓ, m, κ} : Category (Poly.{ℓ, m, κ}) where
  Hom p q := p ⇆ q
  id := Lens.id
  comp f g := f.comp g

namespace Lens

/-- Position functor of the categorical identity morphism in `Poly`. -/
@[simp, grind =]
theorem category_id_onPos.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : (𝟙 p : p ⇆ p).onPos = 𝟭 p.A := rfl

/-- Direction map of the categorical identity morphism in `Poly`. -/
@[simp, grind =]
theorem category_id_onDir.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) (b : p.B.obj a) :
    (𝟙 p : p ⇆ p).onDir a b = b := rfl

/-- Position functor of categorical morphism composition in `Poly`. -/
@[simp, grind =]
theorem category_comp_onPos.{ℓ, m, κ} {p q r : Poly.{ℓ, m, κ}} (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g : p ⇆ r).onPos = f.onPos ⋙ g.onPos := rfl

/-- Direction map of categorical morphism composition in `Poly`. -/
@[simp, grind =]
theorem category_comp_onDir.{ℓ, m, κ} {p q r : Poly.{ℓ, m, κ}} (f : p ⟶ q) (g : q ⟶ r)
    (a : p.A) (z : r.B.obj (g.onPos.obj (f.onPos.obj a))) :
    (f ≫ g : p ⇆ r).onDir a z = f.onDir a (g.onDir (f.onPos.obj a) z) := rfl

end Lens

/-- Equivalence between lenses `Poly.ofFamily A B ⇆ Poly.ofFamily C D` and concrete dependent lens
pairs `Σ f : A → C, ∀ a : A, D (f a) → B a`. -/
def lensOfFamilyEquivSigma.{ℓ₀, κ₀, ℓ₁, κ₁} {A : Type ℓ₀} {B : A → Type κ₀}
    {C : Type ℓ₁} {D : C → Type κ₁} :
    (Poly.ofFamily A B ⇆ Poly.ofFamily C D) ≃ (Σ f : A → C, ∀ a : A, D (f a) → B a) where
  toFun L := ⟨fun a ↦ (L.onPos.obj ⟨a⟩).as, fun a d ↦ L.onDir ⟨a⟩ d⟩
  invFun fg := Lens.ofFamilyMk fg.1 fg.2
  left_inv L := by
    cases L with
    | mk onPos onDir onDir_natural =>
      have hF : (Lens.ofFamilyMk (B := B) (D := D)
          (fun a ↦ (onPos.obj ⟨a⟩).as) (fun a d ↦ onDir ⟨a⟩ d)).onPos = onPos :=
        CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) fun _ _ _ ↦ PLift.ext (Subsingleton.elim _ _)
      refine Lens.ext hF ?_
      refine Function.hfunext rfl fun a₁ a₂ ha ↦ ?_
      cases ha
      rcases a₁ with ⟨a⟩
      have hD : D ((Lens.ofFamilyMk (B := B) (D := D)
            (fun x ↦ (onPos.obj ⟨x⟩).as) (fun x d ↦ onDir ⟨x⟩ d)).onPos.obj ⟨a⟩).as =
          D (onPos.obj ⟨a⟩).as :=
        congrArg (fun (F : Poly.DiscreteGroupoid0 A ⥤ Poly.DiscreteGroupoid0 C) ↦
          D (F.obj ⟨a⟩).as) hF
      exact Function.hfunext hD fun d₁ d₂ hd ↦ by cases hd; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Helper lemma unfolding evaluation of `Lens.ofFamilyMk` on a pair `⟨⟨a⟩, k⟩`. -/
private theorem toEvalNat_ofFamilyMk_eq.{u} {A : Type u} {B : A → Type u}
    {C : Type u} {D : C → Type u} {Y : Type u}
    (w : ∀ a : A, (Poly.ofFamily C D).eval (B a)) (a : A) (k : B a → Y) :
    ((Lens.ofFamilyMk (fun a' ↦ (w a').1.as) (fun a' ↦ (w a').2)).toEvalNatTrans.app Y)
      ⟨⟨a⟩, k⟩ =
      (Poly.ofFamily C D).evalMap k (w a) := by
  have h : ∀ z : (Poly.ofFamily C D).eval (B a),
      (⟨⟨z.1.as⟩, fun d ↦ k (z.2 d)⟩ : (Poly.ofFamily C D).eval Y) =
        (Poly.ofFamily C D).evalMap k z := by
    rintro ⟨⟨c⟩, γ⟩
    rfl
  exact h (w a)

/-- Yoneda characterization of dependent lenses: lenses between discrete polynomial functors
`Poly.ofFamily A B` and `Poly.ofFamily C D` are canonically equivalent to natural transformations
between their polynomial evaluation endofunctors on `Type u`. -/
def lensOfFamilyEquivNatTrans.{u} {A : Type u} {B : A → Type u}
    {C : Type u} {D : C → Type u} :
    (Poly.ofFamily A B ⇆ Poly.ofFamily C D) ≃
      ((Poly.ofFamily A B).evalFunctor.{u, 0, u, u} ⟶
        (Poly.ofFamily C D).evalFunctor.{u, 0, u, u}) where
  toFun f := f.toEvalNatTrans.{u, 0, u, u}
  invFun η :=
    Lens.ofFamilyMk
      (fun a ↦ (η.app (B a) ⟨⟨a⟩, id⟩).1.as)
      (fun a ↦ (η.app (B a) ⟨⟨a⟩, id⟩).2)
  left_inv L :=
    lensOfFamilyEquivSigma.injective (Sigma.ext (funext fun _ ↦ rfl)
      (heq_of_eq (funext fun _ ↦ funext fun _ ↦ rfl)))
  right_inv η := by
    ext Y x
    rcases x with ⟨⟨a⟩, k⟩
    have hnat :=
      congr_arg (fun φ : (Poly.ofFamily A B).eval (B a) ⟶ (Poly.ofFamily C D).eval Y ↦
          φ ⟨⟨a⟩, id⟩)
        (η.naturality (TypeCat.ofHom k))
    change (η.app Y) ⟨⟨a⟩, k⟩ =
      (Poly.ofFamily C D).evalMap k ((η.app (B a)) ⟨⟨a⟩, id⟩) at hnat
    exact (toEvalNat_ofFamilyMk_eq (fun a' ↦ (η.app (B a')) ⟨⟨a'⟩, id⟩) a k).trans
      hnat.symm

/-! ### Lens Homotopies (2-Cells in `Poly`) -/

/-- A homotopy (2-cell) between parallel lenses `f g : p ⇆ q`, consisting of a natural
transformation `onPosHom : f.onPos ⟶ g.onPos` between base groupoid functors together with
transport coherence `f.onDir a d = g.onDir a (q.B.map (onPosHom.app a) d)`. -/
@[ext]
structure LensHomotopy.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f g : p ⇆ q) :
    Type (max ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁) where
  /-- Natural transformation between the underlying position functors. -/
  onPosHom : f.onPos ⟶ g.onPos
  /-- Coherence between backward direction maps and fiber transport along `onPosHom`. -/
  onDir_eq : ∀ (a : p.A) (d : q.B.obj (f.onPos.obj a)),
    f.onDir a d = g.onDir a (q.B.map (onPosHom.app a) d)

namespace LensHomotopy

/-- Extensionality of `LensHomotopy` by pointwise equality of component morphisms in `q.A`. -/
theorem ext_app.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f g : p ⇆ q}
    {e₁ e₂ : LensHomotopy f g} (h : ∀ a : p.A, e₁.onPosHom.app a = e₂.onPosHom.app a) :
    e₁ = e₂ := by ext a; exact h a

/-- Reflexive homotopy on any lens `f : p ⇆ q`. -/
def refl.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    LensHomotopy f f where
  onPosHom := 𝟙 f.onPos
  onDir_eq _ _ := by simp

/-- Component of `LensHomotopy.refl` at `a`. -/
@[simp, grind =]
theorem refl_onPosHom_app.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) (a : p.A) :
    (refl f).onPosHom.app a = 𝟙 (f.onPos.obj a) := rfl

/-- Turn a strict equality `f = g` of lenses into a `LensHomotopy f g`. -/
def ofEq.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f g : p ⇆ q} (h : f = g) :
    LensHomotopy f g :=
  h ▸ refl f

/-- Symmetry of lens homotopies, inverting `onPosHom` pointwise in the groupoid `q.A`. -/
def symm.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f g : p ⇆ q}
    (e : LensHomotopy f g) : LensHomotopy g f where
  onPosHom :=
    { app a := Groupoid.inv (e.onPosHom.app a)
      naturality {a₁ a₂} u := by
        have hnat := e.onPosHom.naturality u
        calc
          g.onPos.map u ≫ Groupoid.inv (e.onPosHom.app a₂)
              = Groupoid.inv (e.onPosHom.app a₁) ≫
                  (e.onPosHom.app a₁ ≫ g.onPos.map u) ≫
                  Groupoid.inv (e.onPosHom.app a₂) := by simp [Category.assoc]
          _ = Groupoid.inv (e.onPosHom.app a₁) ≫
                (f.onPos.map u ≫ e.onPosHom.app a₂) ≫
                Groupoid.inv (e.onPosHom.app a₂) := by rw [← hnat]
          _ = Groupoid.inv (e.onPosHom.app a₁) ≫ f.onPos.map u := by simp [Category.assoc] }
  onDir_eq a d := by
    have h := e.onDir_eq a (q.B.map (Groupoid.inv (e.onPosHom.app a)) d)
    rw [q.map_map_inv] at h
    exact h.symm

/-- Component of `LensHomotopy.symm` at `a`. -/
@[simp, grind =]
theorem symm_onPosHom_app.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f g : p ⇆ q}
    (e : LensHomotopy f g) (a : p.A) :
    e.symm.onPosHom.app a = Groupoid.inv (e.onPosHom.app a) := rfl

/-- Vertical composition (transitivity) of lens homotopies. -/
def trans.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f g h : p ⇆ q}
    (e₁ : LensHomotopy f g) (e₂ : LensHomotopy g h) : LensHomotopy f h where
  onPosHom := e₁.onPosHom ≫ e₂.onPosHom
  onDir_eq a d := by
    rw [e₁.onDir_eq a d, e₂.onDir_eq a (q.B.map (e₁.onPosHom.app a) d)]
    simp

/-- Component of `LensHomotopy.trans` at `a`. -/
@[simp, grind =]
theorem trans_onPosHom_app.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f g h : p ⇆ q}
    (e₁ : LensHomotopy f g) (e₂ : LensHomotopy g h) (a : p.A) :
    (e₁.trans e₂).onPosHom.app a = e₁.onPosHom.app a ≫ e₂.onPosHom.app a := rfl

/-- Left whiskering of a lens homotopy `e : LensHomotopy g₁ g₂` by `f : p ⇆ q`. -/
def whiskerLeft.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (f : p ⇆ q) {g₁ g₂ : q ⇆ r} (e : LensHomotopy g₁ g₂) :
    LensHomotopy (f.comp g₁) (f.comp g₂) where
  onPosHom := Functor.whiskerLeft f.onPos e.onPosHom
  onDir_eq a d := congrArg (f.onDir a) (e.onDir_eq (f.onPos.obj a) d)

/-- Component of `LensHomotopy.whiskerLeft` at `a`. -/
@[simp, grind =]
theorem whiskerLeft_onPosHom_app.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (f : p ⇆ q) {g₁ g₂ : q ⇆ r} (e : LensHomotopy g₁ g₂) (a : p.A) :
    (whiskerLeft f e).onPosHom.app a = e.onPosHom.app (f.onPos.obj a) := rfl

/-- Right whiskering of a lens homotopy `e : LensHomotopy f₁ f₂` by `g : q ⇆ r`. -/
def whiskerRight.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {f₁ f₂ : p ⇆ q} (e : LensHomotopy f₁ f₂) (g : q ⇆ r) :
    LensHomotopy (f₁.comp g) (f₂.comp g) where
  onPosHom := Functor.whiskerRight e.onPosHom g.onPos
  onDir_eq a d := by
    dsimp [Lens.comp]
    rw [e.onDir_eq a (g.onDir (f₁.onPos.obj a) d), g.onDir_natural (e.onPosHom.app a) d]
    rfl

/-- Component of `LensHomotopy.whiskerRight` at `a`. -/
@[simp, grind =]
theorem whiskerRight_onPosHom_app.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {f₁ f₂ : p ⇆ q} (e : LensHomotopy f₁ f₂) (g : q ⇆ r) (a : p.A) :
    (whiskerRight e g).onPosHom.app a = g.onPos.map (e.onPosHom.app a) := rfl

/-- Horizontal composition of lens homotopies `e₁ : LensHomotopy f₁ f₂` and
`e₂ : LensHomotopy g₁ g₂`. -/
def hcomp.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {f₁ f₂ : p ⇆ q} {g₁ g₂ : q ⇆ r}
    (e₁ : LensHomotopy f₁ f₂) (e₂ : LensHomotopy g₁ g₂) :
    LensHomotopy (f₁.comp g₁) (f₂.comp g₂) :=
  (whiskerRight e₁ g₁).trans (whiskerLeft f₂ e₂)

/-- Component of `LensHomotopy.hcomp` at `a`. -/
@[simp, grind =]
theorem hcomp_onPosHom_app.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {f₁ f₂ : p ⇆ q} {g₁ g₂ : q ⇆ r}
    (e₁ : LensHomotopy f₁ f₂) (e₂ : LensHomotopy g₁ g₂) (a : p.A) :
    (hcomp e₁ e₂).onPosHom.app a =
      g₁.onPos.map (e₁.onPosHom.app a) ≫ e₂.onPosHom.app (f₂.onPos.obj a) := rfl

end LensHomotopy

/-- Setoid on `p ⇆ q` generated by mere inhabitation `Nonempty (LensHomotopy f g)`. -/
instance LensHomotopySetoid.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) : Setoid (p ⇆ q) where
  r f g := Nonempty (LensHomotopy f g)
  iseqv :=
    { refl f := ⟨LensHomotopy.refl f⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-! ### Cartesian Lenses and the Wide Subcategory `CartPoly` -/

/-- A lens `f : p ⇆ q` is Cartesian when every backward direction map `f.onDir a` is bijective. -/
def Lens.IsCartesian.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) : Prop :=
  ∀ a : p.A, Function.Bijective (f.onDir a)

/-- Unfolding lemma for `Lens.IsCartesian`. -/
theorem Lens.isCartesian_def.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    f.IsCartesian ↔ ∀ a : p.A, Function.Bijective (f.onDir a) := Iff.rfl

/-- Characterization of `Lens.IsCartesian` by fiberwise bijectivity. -/
@[simp, grind =]
theorem Lens.isCartesian_iff.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    f.IsCartesian ↔ ∀ a : p.A, Function.Bijective (f.onDir a) := Iff.rfl

/-- `f : p ⇆ q` is Cartesian if and only if each fiber map `f.onDir a` is bi-invertible. -/
theorem Lens.isCartesian_iff_biInvertible.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    f.IsCartesian ↔ ∀ a : p.A, Nonempty (BiInvertible (f.onDir a)) := by
  simp [Lens.IsCartesian, nonempty_biInvertible_iff_bijective]

/-- The fiberwise equivalence `q.B.obj (f.onPos.obj a) ≃ p.B.obj a` associated to a Cartesian lens
`f : p ⇆ q`. -/
noncomputable def Lens.IsCartesian.onDirEquiv.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f : p ⇆ q}
    (hf : f.IsCartesian) (a : p.A) : q.B.obj (f.onPos.obj a) ≃ p.B.obj a :=
  Equiv.ofBijective (f.onDir a) (hf a)

/-- Forward evaluation of `Lens.IsCartesian.onDirEquiv` agrees with `f.onDir a`. -/
@[simp, grind =]
theorem Lens.IsCartesian.onDirEquiv_apply.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f : p ⇆ q}
    (hf : f.IsCartesian) (a : p.A) (d : q.B.obj (f.onPos.obj a)) :
    hf.onDirEquiv a d = f.onDir a d := rfl

/-- Right-inverse cancellation `f.onDir a ((hf.onDirEquiv a).symm b) = b`. -/
@[simp, grind =]
theorem Lens.IsCartesian.onDir_onDirEquiv_symm.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f : p ⇆ q}
    (hf : f.IsCartesian) (a : p.A) (b : p.B.obj a) :
    f.onDir a ((hf.onDirEquiv a).symm b) = b :=
  (hf.onDirEquiv a).apply_symm_apply b

/-- Left-inverse cancellation `(hf.onDirEquiv a).symm (f.onDir a d) = d`. -/
@[simp, grind =]
theorem Lens.IsCartesian.onDirEquiv_symm_onDir.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f : p ⇆ q}
    (hf : f.IsCartesian) (a : p.A) (d : q.B.obj (f.onPos.obj a)) :
    (hf.onDirEquiv a).symm (f.onDir a d) = d :=
  (hf.onDirEquiv a).symm_apply_apply d

/-- Naturality of the inverse direction equivalence `(hf.onDirEquiv _).symm` along morphisms in
`p.A`. -/
theorem Lens.IsCartesian.onDirEquiv_symm_natural.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f : p ⇆ q}
    (hf : f.IsCartesian) {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) (b : p.B.obj a₁) :
    q.B.map (f.onPos.map u) ((hf.onDirEquiv a₁).symm b) =
      (hf.onDirEquiv a₂).symm (p.B.map u b) := by
  apply (hf a₂).injective
  rw [← f.onDir_natural u ((hf.onDirEquiv a₁).symm b),
    hf.onDir_onDirEquiv_symm, hf.onDir_onDirEquiv_symm]

/-- The identity lens on `p` is Cartesian. -/
theorem Lens.IsCartesian.id.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : (Lens.id p).IsCartesian :=
  fun _ ↦ Function.bijective_id

/-- Alias `idCart` for `Lens.IsCartesian.id`. -/
theorem idCart.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : (Lens.id p).IsCartesian :=
  Lens.IsCartesian.id p

/-- Cartesian lenses are closed under composition. -/
theorem Lens.IsCartesian.comp.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {f : p ⇆ q} {g : q ⇆ r} (hf : f.IsCartesian) (hg : g.IsCartesian) :
    (f.comp g).IsCartesian :=
  fun a ↦ (hf a).comp (hg (f.onPos.obj a))

/-- Alias `compCartesian` for `Lens.IsCartesian.comp`. -/
theorem compCartesian.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {f : p ⇆ q} {g : q ⇆ r} (hf : f.IsCartesian) (hg : g.IsCartesian) :
    (f.comp g).IsCartesian :=
  hf.comp hg

/-- Being Cartesian is invariant under `LensHomotopy`. -/
theorem LensHomotopy.isCartesian_iff.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {f g : p ⇆ q}
    (e : LensHomotopy f g) : f.IsCartesian ↔ g.IsCartesian := by
  refine forall_congr' fun a ↦ ?_
  have hcomp : f.onDir a = g.onDir a ∘ (q.fiberEquiv (e.onPosHom.app a)) :=
    funext (e.onDir_eq a)
  rw [hcomp]
  exact Function.Bijective.of_comp_iff (g.onDir a) (q.fiberEquiv (e.onPosHom.app a)).bijective

/-- Objects of the wide subcategory `\mathbf{Poly}^{\mathrm{Cart}}` of polynomial functors and
Cartesian lenses. -/
structure CartPoly.{ℓ, m, κ} : Type (max (ℓ + 1) (m + 1) (κ + 1)) where
  /-- The underlying polynomial functor. -/
  toPoly : Poly.{ℓ, m, κ}

/-- Category structure on `CartPoly.{ℓ, m, κ}` with Cartesian lenses as morphisms. -/
instance instCategoryCartPoly.{ℓ, m, κ} : Category (CartPoly.{ℓ, m, κ}) where
  Hom p q := { f : p.toPoly ⇆ q.toPoly // f.IsCartesian }
  id p := ⟨Lens.id p.toPoly, Lens.IsCartesian.id p.toPoly⟩
  comp f g := ⟨f.val.comp g.val, f.property.comp g.property⟩

/-- Forgetful inclusion functor `CartPoly.{ℓ, m, κ} ⥤ Poly.{ℓ, m, κ}`. -/
def CartPoly.forgetFunctor.{ℓ, m, κ} : CartPoly.{ℓ, m, κ} ⥤ Poly.{ℓ, m, κ} where
  obj p := p.toPoly
  map f := f.val

/-! ### Polynomial Universes and Voevodsky Univalence -/

/-- A polynomial functor `u` is univalent (a polynomial universe) when any two parallel Cartesian
lenses into `u` are related by a `LensHomotopy`. -/
def Poly.IsUnivalent.{ℓ, m, κ} (u : Poly.{ℓ, m, κ}) : Prop :=
  ∀ ⦃p : Poly.{ℓ, m, κ}⦄ (f g : p ⇆ u),
    f.IsCartesian → g.IsCartesian → Nonempty (LensHomotopy f g)

/-- Unfolding lemma for `Poly.IsUnivalent`. -/
theorem Poly.isUnivalent_def.{ℓ, m, κ} (u : Poly.{ℓ, m, κ}) :
    u.IsUnivalent ↔
      ∀ ⦃p : Poly.{ℓ, m, κ}⦄ (f g : p ⇆ u),
        f.IsCartesian → g.IsCartesian → Nonempty (LensHomotopy f g) := Iff.rfl

/-- Construct a `LensHomotopy f g` between arbitrary-universe Cartesian lenses `f g : p ⇆ u` from
bijectivity of `e ↦ u.fiberEquiv e`. -/
noncomputable def Poly.lensHomotopyOfBijectiveFiberEquiv.{ℓ, m, κ, ℓ', m', κ'}
    {u : Poly.{ℓ, m, κ}}
    (hbij : ∀ a₁ a₂ : u.A, Function.Bijective (fun e : a₁ ⟶ a₂ ↦ u.fiberEquiv e))
    {p : Poly.{ℓ', m', κ'}} {f g : p ⇆ u}
    (hf : f.IsCartesian) (hg : g.IsCartesian) : LensHomotopy f g := by
  let φ : ∀ a₁ a₂ : u.A, (a₁ ⟶ a₂) ≃ (u.B.obj a₁ ≃ u.B.obj a₂) :=
    fun a₁ a₂ ↦ Equiv.ofBijective (fun e ↦ u.fiberEquiv e) (hbij a₁ a₂)
  let α : ∀ a : p.A, u.B.obj (f.onPos.obj a) ≃ u.B.obj (g.onPos.obj a) :=
    fun a ↦ (hf.onDirEquiv a).trans (hg.onDirEquiv a).symm
  let app : ∀ a : p.A, f.onPos.obj a ⟶ g.onPos.obj a :=
    fun a ↦ (φ (f.onPos.obj a) (g.onPos.obj a)).symm (α a)
  have happ : ∀ (a : p.A) (d : u.B.obj (f.onPos.obj a)),
      u.B.map (app a) d = (hg.onDirEquiv a).symm (f.onDir a d) := by
    intro a d
    have hφ : u.fiberEquiv (app a) = α a :=
      (φ (f.onPos.obj a) (g.onPos.obj a)).apply_symm_apply (α a)
    exact congr_arg (fun eqv ↦ eqv d) hφ
  have hdir : ∀ (a : p.A) (d : u.B.obj (f.onPos.obj a)),
      f.onDir a d = g.onDir a (u.B.map (app a) d) := by
    intro a d
    rw [happ a d, hg.onDir_onDirEquiv_symm]
  refine
    { onPosHom :=
        { app := app
          naturality := fun {a₁ a₂} m ↦ ?_ }
      onDir_eq := hdir }
  apply (hbij (f.onPos.obj a₁) (g.onPos.obj a₂)).injective
  ext d
  apply (hg a₂).injective
  dsimp
  rw [u.B.map_comp, u.B.map_comp, types_comp_apply, types_comp_apply]
  calc
    g.onDir a₂ (u.B.map (app a₂) (u.B.map (f.onPos.map m) d))
        = f.onDir a₂ (u.B.map (f.onPos.map m) d) :=
          (hdir a₂ (u.B.map (f.onPos.map m) d)).symm
    _ = p.B.map m (f.onDir a₁ d) := (f.onDir_natural m d).symm
    _ = p.B.map m (g.onDir a₁ (u.B.map (app a₁) d)) := by rw [← hdir a₁ d]
    _ = g.onDir a₂ (u.B.map (g.onPos.map m) (u.B.map (app a₁) d)) :=
          g.onDir_natural m (u.B.map (app a₁) d)

/-- Auxiliary one-object discrete groupoid in arbitrary universes `ℓ` and `m`. -/
private inductive PointGrpd.{ℓ, m} (_ : Type m) : Type ℓ
  | pt : PointGrpd _

/-- Groupoid instance on `PointGrpd.{ℓ, m}` with morphism universe `m`. -/
private instance instGroupoidPointGrpd.{ℓ, m} : Groupoid.{m} (PointGrpd.{ℓ, m} PUnit.{m + 1}) where
  Hom _ _ := PUnit.{m + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit

/-- Morphisms of `LoopGrpd`, carrying an integer winding number lifted to universe `m`. -/
private inductive LoopHom.{m} : Type m
  | mk (val : ℤ) : LoopHom

/-- Extract the integer winding number of a `LoopHom`. -/
private def LoopHom.val.{m} : LoopHom.{m} → ℤ
  | .mk z => z

/-- Extensionality for `LoopHom`. -/
@[ext]
private theorem LoopHom.ext.{m} {x y : LoopHom.{m}} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Auxiliary one-object loop groupoid in universes `ℓ` and `m`. -/
private inductive LoopGrpd.{ℓ, m} (_ : Type m) : Type ℓ
  | pt : LoopGrpd _

/-- Groupoid instance on `LoopGrpd.{ℓ, m}` with `ℤ` endomorphisms in universe `m`. -/
private instance instGroupoidLoopGrpd.{ℓ, m} : Groupoid.{m} (LoopGrpd.{ℓ, m} LoopHom.{m}) where
  Hom _ _ := LoopHom.{m}
  id _ := .mk 0
  comp x y := .mk (x.val + y.val)
  id_comp x := LoopHom.ext (Int.zero_add x.val)
  comp_id x := LoopHom.ext (Int.add_zero x.val)
  assoc x y z := LoopHom.ext (Int.add_assoc x.val y.val z.val)
  inv x := .mk (-x.val)
  inv_comp x := LoopHom.ext (Int.add_left_neg x.val)
  comp_inv x := LoopHom.ext (Int.add_right_neg x.val)

/-- Natural-number power of an endomorphism acting trivially on a fiber also acts trivially. -/
private theorem map_pow_end_id.{ℓ, m, κ} (u : Poly.{ℓ, m, κ}) {a : u.A} (γ : a ⟶ a)
    (hγ : ∀ d : u.B.obj a, u.B.map γ d = d) :
    ∀ (k : ℕ) (d : u.B.obj a), u.B.map (((End.of γ) ^ k).asHom) d = d
  | 0, d => by
      change u.B.map (𝟙 a) d = d
      simp
  | k + 1, d => by
      rw [pow_succ]
      change u.B.map (γ ≫ ((End.of γ) ^ k).asHom) d = d
      rw [u.B.map_comp, types_comp_apply, hγ d]
      exact map_pow_end_id u γ hγ k d

/-- Integer power of an endomorphism acting trivially on a fiber also acts trivially. -/
private theorem map_zpow_end_id.{ℓ, m, κ} (u : Poly.{ℓ, m, κ}) {a : u.A} (γ : a ⟶ a)
    (hγ : ∀ d : u.B.obj a, u.B.map γ d = d) (z : ℤ) (d : u.B.obj a) :
    u.B.map (((End.of γ) ^ z).asHom) d = d := by
  have hγ_inv : ∀ x : u.B.obj a, u.B.map (Groupoid.inv γ) x = x := fun x ↦ by
    calc
      u.B.map (Groupoid.inv γ) x = u.B.map (Groupoid.inv γ) (u.B.map γ x) := by rw [hγ x]
      _ = x := u.map_inv_map γ x
  cases z with
  | ofNat k => exact map_pow_end_id u γ hγ k d
  | negSucc k =>
      change u.B.map ((((End.of γ) ^ (k + 1))⁻¹).asHom) d = d
      rw [← inv_pow]
      exact map_pow_end_id u (Groupoid.inv γ) hγ_inv (k + 1) d

/-- Fundamental Voevodsky univalence characterization of polynomial universes: a groupoid-enriched
polynomial functor `u` is univalent (subterminal in `\mathbf{Poly}^{\mathrm{Cart}}`) if and only if
for every pair of positions `a₁, a₂ : u.A`, the fiber transport map
`e ↦ u.fiberEquiv e : (a₁ ⟶ a₂) → (u.B.obj a₁ ≃ u.B.obj a₂)` is bijective. -/
theorem Poly.isUnivalent_iff_bijective_fiberEquiv.{ℓ, m, κ} (u : Poly.{ℓ, m, κ}) :
    u.IsUnivalent ↔ ∀ a₁ a₂ : u.A, Function.Bijective (fun e : a₁ ⟶ a₂ ↦ u.fiberEquiv e) := by
  constructor
  · intro hu a₁ a₂
    constructor
    · -- Injectivity via the `ℤ`-loop groupoid `LoopGrpd`
      intro e₁ e₂ he
      let γ : a₁ ⟶ a₁ := e₁ ≫ Groupoid.inv e₂
      have hγ : ∀ d : u.B.obj a₁, u.B.map γ d = d := by
        intro d
        have hd : u.fiberEquiv e₁ d = u.fiberEquiv e₂ d := congr_arg (fun φ ↦ φ d) he
        dsimp [γ]
        rw [u.B.map_comp, types_comp_apply]
        change (u.fiberEquiv e₂).symm (u.fiberEquiv e₁ d) = d
        rw [hd, Equiv.symm_apply_apply]
      let loopP : Poly.{ℓ, m, κ} :=
        { A := LoopGrpd.{ℓ, m} LoopHom.{m}
          B := { obj := fun _ ↦ u.B.obj a₁, map := fun _ ↦ 𝟙 (u.B.obj a₁) } }
      let fPos : loopP.A ⥤ u.A :=
        { obj := fun _ ↦ a₁
          map := fun (n : LoopHom.{m}) ↦ ((End.of γ) ^ n.val).asHom
          map_id := fun _ ↦ by
            change ((End.of γ) ^ (0 : ℤ)).asHom = 𝟙 a₁
            rw [zpow_zero]; rfl
          map_comp := fun (x y : LoopHom.{m}) ↦ by
            change ((End.of γ) ^ (x.val + y.val)).asHom =
              ((End.of γ) ^ x.val).asHom ≫ ((End.of γ) ^ y.val).asHom
            rw [Int.add_comm x.val y.val, zpow_add]; rfl }
      let f : loopP ⇆ u :=
        { onPos := fPos
          onDir := fun _ d ↦ d
          onDir_natural := fun (n : LoopHom.{m}) d ↦ by
            change d = u.B.map (((End.of γ) ^ n.val).asHom) d
            exact (map_zpow_end_id u γ hγ n.val d).symm }
      let g : loopP ⇆ u :=
        { onPos := { obj := fun _ ↦ a₁, map := fun _ ↦ 𝟙 a₁ }
          onDir := fun _ d ↦ d
          onDir_natural := fun _ d ↦ by
            change d = u.B.map (𝟙 a₁) d
            simp }
      have hf : f.IsCartesian := fun _ ↦ Function.bijective_id
      have hg : g.IsCartesian := fun _ ↦ Function.bijective_id
      obtain ⟨h⟩ := hu f g hf hg
      let basePt : loopP.A := .pt
      let one : basePt ⟶ basePt := LoopHom.mk 1
      have hnat := h.onPosHom.naturality one
      have hf1 : f.onPos.map one = γ := by
        change ((End.of γ) ^ (1 : ℤ)).asHom = γ
        rw [zpow_one]
      have hg1 : g.onPos.map one = 𝟙 a₁ := rfl
      rw [hf1, hg1, Category.comp_id] at hnat
      have hγ_id : γ = 𝟙 a₁ := by
        calc
          γ = (γ ≫ h.onPosHom.app basePt) ≫ Groupoid.inv (h.onPosHom.app basePt) := by
                simp [Category.assoc]
          _ = h.onPosHom.app basePt ≫ Groupoid.inv (h.onPosHom.app basePt) := by rw [hnat]
          _ = 𝟙 a₁ := Groupoid.comp_inv (h.onPosHom.app basePt)
      calc
        e₁ = (e₁ ≫ Groupoid.inv e₂) ≫ e₂ := by simp [Category.assoc]
        _ = γ ≫ e₂ := rfl
        _ = 𝟙 a₁ ≫ e₂ := by rw [hγ_id]
        _ = e₂ := Category.id_comp e₂
    · -- Surjectivity via the discrete point groupoid `PointGrpd`
      intro α
      let ptP : Poly.{ℓ, m, κ} :=
        { A := PointGrpd.{ℓ, m} PUnit.{m + 1}
          B := { obj := fun _ ↦ u.B.obj a₁, map := fun _ ↦ 𝟙 (u.B.obj a₁) } }
      let f : ptP ⇆ u :=
        { onPos := { obj := fun _ ↦ a₁, map := fun _ ↦ 𝟙 a₁ }
          onDir := fun _ d ↦ d
          onDir_natural := fun _ d ↦ by
            change d = u.B.map (𝟙 a₁) d
            simp }
      let g : ptP ⇆ u :=
        { onPos := { obj := fun _ ↦ a₂, map := fun _ ↦ 𝟙 a₂ }
          onDir := fun _ d ↦ α.symm d
          onDir_natural := fun _ d ↦ by
            change α.symm d = α.symm (u.B.map (𝟙 a₂) d)
            simp }
      have hf : f.IsCartesian := fun _ ↦ Function.bijective_id
      have hg : g.IsCartesian := fun _ ↦ α.symm.bijective
      obtain ⟨h⟩ := hu f g hf hg
      let basePt : ptP.A := .pt
      refine ⟨h.onPosHom.app basePt, ?_⟩
      ext d
      have hdir : d = α.symm (u.B.map (h.onPosHom.app basePt) d) := h.onDir_eq basePt d
      have hα := congrArg α hdir
      rw [Equiv.apply_symm_apply] at hα
      exact hα.symm
  · intro hbij p f g hf hg
    exact ⟨Poly.lensHomotopyOfBijectiveFiberEquiv hbij hf hg⟩

/-- Equivalence `(a₁ ⟶ a₂) ≃ (u.B.obj a₁ ≃ u.B.obj a₂)` induced by a univalent polynomial
universe `u`. -/
noncomputable def Poly.IsUnivalent.homEquivFiberEquiv.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}}
    (hu : u.IsUnivalent) (a₁ a₂ : u.A) :
    (a₁ ⟶ a₂) ≃ (u.B.obj a₁ ≃ u.B.obj a₂) :=
  Equiv.ofBijective (fun e ↦ u.fiberEquiv e)
    ((Poly.isUnivalent_iff_bijective_fiberEquiv u).mp hu a₁ a₂)

/-- Universe-polymorphic univalence elimination: any two Cartesian lenses `f g : p ⇆ u` from an
arbitrary-universe polynomial `p : Poly.{ℓ', m', κ'}` into a univalent polynomial `u` admit a
canonical `LensHomotopy f g`. -/
noncomputable def Poly.IsUnivalent.lensHomotopy.{ℓ, m, κ, ℓ', m', κ'}
    {u : Poly.{ℓ, m, κ}} (hu : u.IsUnivalent)
    {p : Poly.{ℓ', m', κ'}} {f g : p ⇆ u}
    (hf : f.IsCartesian) (hg : g.IsCartesian) : LensHomotopy f g :=
  Poly.lensHomotopyOfBijectiveFiberEquiv
    ((Poly.isUnivalent_iff_bijective_fiberEquiv u).mp hu) hf hg

/-- Uniqueness of 2-cells into a Cartesian lens over a univalent polynomial universe: for any
lens `f : p ⇆ u` and any Cartesian lens `g : p ⇆ u`, `LensHomotopy f g` is a subsingleton. -/
theorem Poly.IsUnivalent.subsingleton_lensHomotopy.{ℓ, m, κ, ℓ', m', κ'}
    {u : Poly.{ℓ, m, κ}} (hu : u.IsUnivalent)
    {p : Poly.{ℓ', m', κ'}} (f : p ⇆ u) {g : p ⇆ u} (hg : g.IsCartesian) :
    Subsingleton (LensHomotopy f g) := by
  have hbij := (Poly.isUnivalent_iff_bijective_fiberEquiv u).mp hu
  refine ⟨fun e₁ e₂ ↦ LensHomotopy.ext_app fun a ↦ ?_⟩
  apply (hbij (f.onPos.obj a) (g.onPos.obj a)).injective
  ext d
  apply (hg a).injective
  dsimp
  rw [← e₁.onDir_eq a d, ← e₂.onDir_eq a d]

/-- Contractibility of the space of 2-cells between parallel Cartesian lenses into a univalent
polynomial universe: there is a unique `LensHomotopy f g`. -/
@[implicit_reducible]
noncomputable def Poly.IsUnivalent.uniqueLensHomotopy.{ℓ, m, κ, ℓ', m', κ'}
    {u : Poly.{ℓ, m, κ}} (hu : u.IsUnivalent)
    {p : Poly.{ℓ', m', κ'}} {f g : p ⇆ u}
    (hf : f.IsCartesian) (hg : g.IsCartesian) : Unique (LensHomotopy f g) where
  default := hu.lensHomotopy hf hg
  uniq e := (hu.subsingleton_lensHomotopy f hg).elim e (hu.lensHomotopy hf hg)

/-- A polynomial functor `u` classifies a polynomial functor `p` when there exists a Cartesian lens
`p ⇆ u`. -/
def Poly.Classifies.{ℓ, m, κ, ℓ', m', κ'}
    (u : Poly.{ℓ, m, κ}) (p : Poly.{ℓ', m', κ'}) : Prop :=
  ∃ f : p ⇆ u, f.IsCartesian

/-- Unfolding lemma for `Poly.Classifies`. -/
theorem Poly.classifies_def.{ℓ, m, κ, ℓ', m', κ'}
    (u : Poly.{ℓ, m, κ}) (p : Poly.{ℓ', m', κ'}) :
    u.Classifies p ↔ ∃ f : p ⇆ u, f.IsCartesian := Iff.rfl

/-- Characterization of `Poly.Classifies`. -/
@[simp, grind =]
theorem Poly.classifies_iff.{ℓ, m, κ, ℓ', m', κ'}
    (u : Poly.{ℓ, m, κ}) (p : Poly.{ℓ', m', κ'}) :
    u.Classifies p ↔ ∃ f : p ⇆ u, f.IsCartesian := Iff.rfl

/-- Every polynomial functor classifies itself via `Lens.id`. -/
theorem Poly.classifies_self.{ℓ, m, κ} (u : Poly.{ℓ, m, κ}) : u.Classifies u :=
  ⟨Lens.id u, Lens.IsCartesian.id u⟩

/-- Classification is transitive along Cartesian lenses. -/
theorem Poly.Classifies.trans.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    {u : Poly.{ℓ₀, m₀, κ₀}} {v : Poly.{ℓ₁, m₁, κ₁}} {p : Poly.{ℓ₂, m₂, κ₂}}
    (huv : u.Classifies v) (hvp : v.Classifies p) : u.Classifies p := by
  rcases huv with ⟨g, hg⟩
  rcases hvp with ⟨f, hf⟩
  exact ⟨f.comp g, hf.comp hg⟩

/-! ### Univalent Equivalence-Groupoid Universes and Benchmark Sanity Checks -/

/-- Carrier of codes for the univalent equivalence-groupoid family generated by `B : A → Type κ`. -/
structure EquivFamilyCode.{ℓ, κ} {A : Type ℓ} (B : A → Type κ) : Type ℓ where
  /-- Underlying index in `A`. -/
  code : A

/-- Groupoid instance on `EquivFamilyCode B` whose morphisms are fiber equivalences
`B a₁.code ≃ B a₂.code`. -/
instance instGroupoidEquivFamilyCode.{ℓ, κ} {A : Type ℓ} (B : A → Type κ) :
    Groupoid.{κ} (EquivFamilyCode B) where
  Hom a₁ a₂ := B a₁.code ≃ B a₂.code
  id a := Equiv.refl (B a.code)
  comp e₁ e₂ := e₁.trans e₂
  id_comp _ := Equiv.refl_trans _
  comp_id _ := Equiv.trans_refl _
  assoc _ _ _ := (Equiv.trans_assoc _ _ _).symm
  inv e := e.symm
  inv_comp e := Equiv.symm_trans_self e
  comp_inv e := Equiv.self_trans_symm e

/-- Construct the univalent polynomial universe generated by any family `B : A → Type κ`, with
morphisms between codes given by fiber equivalences `B a₁ ≃ B a₂`. -/
def Poly.ofEquivFamily.{ℓ, κ} (A : Type ℓ) (B : A → Type κ) : Poly.{ℓ, κ, κ} where
  A := EquivFamilyCode B
  B :=
    { obj := fun a ↦ B a.code
      map := fun (e : _ ≃ _) ↦ TypeCat.ofHom e }

/-- Every full equivalence-groupoid family `Poly.ofEquivFamily A B` is univalent. -/
theorem Poly.isUnivalent_ofEquivFamily.{ℓ, κ} (A : Type ℓ) (B : A → Type κ) :
    (Poly.ofEquivFamily A B).IsUnivalent := by
  rw [Poly.isUnivalent_iff_bijective_fiberEquiv]
  intro a₁ a₂
  have hid : (fun e : a₁ ⟶ a₂ ↦ (Poly.ofEquivFamily A B).fiberEquiv e) =
      fun e : B a₁.code ≃ B a₂.code ↦ e := by
    funext e
    ext x
    rfl
  exact hid.symm ▸ Function.bijective_id

/-- Non-vacuity sanity check: there exists a univalent polynomial universe in `Poly.{0, 0, 0}`
possessing positions with non-trivial automorphism group (`Bool ≃ Bool`). -/
private theorem exists_univalent_poly_with_nontrivial_aut :
    ∃ u : Poly.{0, 0, 0}, u.IsUnivalent ∧ ∃ a : u.A, Nontrivial (a ⟶ a) := by
  let B : Bool → Type := fun b ↦ cond b Bool PUnit
  let negEquiv : B true ≃ B true :=
    { toFun := not, invFun := not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  refine ⟨Poly.ofEquivFamily Bool B, Poly.isUnivalent_ofEquivFamily Bool B,
    ⟨true⟩, ⟨Equiv.refl Bool, negEquiv, ?_⟩⟩
  intro h
  have htrue := congr_arg (fun e : Bool ≃ Bool ↦ e true) h
  simp [negEquiv] at htrue

end Papers.arxiv_2409_19176
