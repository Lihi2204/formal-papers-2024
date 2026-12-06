module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.Data.Sym.Basic
public import Papers.arxiv_2407_21129.TautFunctors
public import Papers.arxiv_2407_21129.TautColimits
public import TauCeti.Data.Sym.Basic

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.Sym.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial and Divided Power Functors

Formalization of Sections 2.1 and 2.2 of Robert Paré, *Taut functors and the difference operator*
(`arXiv:2407.21129`, `Section2.tex`, lines 1–418): taut building
blocks (`isTaut_const`, `isTaut_prod`, `isTaut_pi`, `sigmaIsoCoprod`, `powerFunctor`,
`actionQuotientFunctor`), polynomial functors via `CategoryTheory.PolynomialFunctor` and their
tautness morphism criterion, divided power functors
and series, pullback and product counterexamples (note
`X^{[n]} × X^{[n]}` at lines 315/324/331 stands for `X^{[n]} × X^{[m]}`, `t : P → G` at line 155
for `t : P → Q`, and `(i, α)` at line 159 for `(i, φ)`), extended divided power series, and
generalized divided power series.
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits
open PaperLib.CategoryTheory

section TautBuildingBlocks
universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

/-- Every constant functor is taut. -/
theorem isTaut_const {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (Z : D) :
    IsTaut ((Functor.const C).obj Z) where
  map_isPullback _ := by dsimp; exact IsPullback.of_vert_isIso ⟨rfl⟩
/-- The binary product of two taut functors into a category with binary products is taut. -/
theorem isTaut_prod {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasBinaryProducts D] (F G : C ⥤ D) [IsTaut F] [IsTaut G] : IsTaut (F ⨯ G) :=
  isTaut_limit (pair F G) fun ⟨j⟩ ↦ WalkingPair.casesOn j ‹IsTaut F› ‹IsTaut G›
/-- An indexed product of taut functors into a category with products of that shape is taut. -/
theorem isTaut_pi {ι : Type w} {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasLimitsOfShape (Discrete ι) D] (F : ι → C ⥤ D) [∀ i, IsTaut (F i)] : IsTaut (∏ᶜ F) :=
  isTaut_limit (Discrete.functor F) fun ⟨i⟩ ↦ ‹∀ i, IsTaut (F i)› i
private theorem isTaut_const_prod (C : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    IsTaut (FunctorToTypes.prod ((Functor.const (Type u)).obj C) F) :=
  have : IsTaut ((Functor.const (Type u)).obj C) := isTaut_const C
  (isTaut_iff_of_iso (FunctorToTypes.binaryProductIso _ _).symm).2 (isTaut_prod _ _)

/-- Build `G ≅ ∐ F` from natural pointwise equivalences `(Σ i, (F i).obj X) ≃ G.obj X`. -/
noncomputable def sigmaIsoCoprod {ι : Type w} [HasColimitsOfShape (Discrete ι) (Type u)]
    (F : ι → Type u ⥤ Type u) (G : Type u ⥤ Type u) (e : ∀ X, (Σ i : ι, (F i).obj X) ≃ G.obj X)
    (hnat : ∀ {X Y : Type u} (f : X ⟶ Y) (i : ι) (x : (F i).obj X),
      G.map f (e X ⟨i, x⟩) = e Y ⟨i, (F i).map f x⟩) : G ≅ ∐ F :=
  let mkC (Z : Type u) : Cocone (Discrete.functor F ⋙ (evaluation (Type u) (Type u)).obj Z) :=
    { pt := G.obj Z
      ι := { app := fun ⟨i⟩ ↦ ↾fun x ↦ e Z ⟨i, x⟩
             naturality := fun ⟨i⟩ ⟨j⟩ h ↦ by
               obtain rfl := Discrete.eq_of_hom h; simp [Subsingleton.elim h (𝟙 _)] } }
  let mkIso (Z : Type u) : IsColimit (mkC Z) :=
    { desc := fun s ↦ ↾fun z ↦ s.ι.app ⟨((e Z).symm z).1⟩ ((e Z).symm z).2
      fac := fun s ⟨i⟩ ↦ by
        ext x; have h := (e Z).symm_apply_apply ⟨i, x⟩
        change s.ι.app ⟨((e Z).symm (e Z ⟨i, x⟩)).1⟩ ((e Z).symm (e Z ⟨i, x⟩)).2 = _
        generalize (e Z).symm (e Z ⟨i, x⟩) = p at h ⊢; subst h; rfl
      uniq := fun s m hm ↦ by
        ext z; obtain ⟨⟨i, x⟩, rfl⟩ := (e Z).surjective z; dsimp
        rw [(e Z).symm_apply_apply ⟨i, x⟩]
        simpa [mkC] using ConcreteCategory.congr_hom (hm ⟨i⟩) x }
  let ev (Z : Type u) := isColimitOfPreserves ((evaluation (Type u) (Type u)).obj Z)
    (colimit.isColimit (Discrete.functor F))
  NatIso.ofComponents (fun X ↦ (mkIso X).coconePointUniqueUpToIso (ev X)) fun {X Y} f ↦ by
    ext z; obtain ⟨⟨i, x⟩, rfl⟩ := (e X).surjective z
    have hL := ConcreteCategory.congr_hom
      ((mkIso X).comp_coconePointUniqueUpToIso_hom (ev X) ⟨i⟩) x
    have hR := ConcreteCategory.congr_hom
      ((mkIso Y).comp_coconePointUniqueUpToIso_hom (ev Y) ⟨i⟩) ((F i).map f x)
    dsimp [mkC] at hL hR ⊢; rw [hnat f i x, hR, hL]; simp

/-- A functor `G : Type u ⥤ Type u` naturally equivalent to `X ↦ Σ i, (F i).obj X` with each
`F i` taut is taut. -/
theorem isTaut_sigma_equiv {ι : Type w} [HasColimitsOfShape (Discrete ι) (Type u)]
    (F : ι → Type u ⥤ Type u) (G : Type u ⥤ Type u) (hF : ∀ i, IsTaut (F i))
    (e : ∀ X, (Σ i : ι, (F i).obj X) ≃ G.obj X)
    (hnat : ∀ {X Y : Type u} (f : X ⟶ Y) (i : ι) (x : (F i).obj X),
      G.map f (e X ⟨i, x⟩) = e Y ⟨i, (F i).map f x⟩) : IsTaut G :=
  (isTaut_iff_of_iso (sigmaIsoCoprod F G e hnat)).2 ((isTaut_sigma_iff F).2 hF)

/-- The power functor `X ↦ (A → X)` on `Type u` (landing in `Type (max u v)`). -/
def powerFunctor (A : Type v) : Type u ⥤ Type (max u v) where
  obj X := A → X; map f := ↾fun φ ↦ f ∘ φ; map_id _ := rfl; map_comp _ _ := rfl
/-- Object action of `powerFunctor`. -/
@[simp, grind =] lemma powerFunctor_obj (A : Type v) (X : Type u) :
    (powerFunctor.{v, u} A).obj X = (A → X) := rfl
/-- Morphism action of `powerFunctor`. -/
@[grind =] lemma powerFunctor_map_apply (A : Type v) {X Y : Type u} (f : X ⟶ Y)
    (φ : A → X) (a : A) : (powerFunctor.{v, u} A).map f φ a = f (φ a) := rfl

/-- Every power functor `X ↦ (A → X)` is taut. -/
theorem isTaut_powerFunctor (A : Type v) : IsTaut (powerFunctor.{v, u} A) := by
  refine (isTaut_types_iff (powerFunctor.{v, u} A)).2 ⟨fun _ _ _ hf _ _ h ↦
    funext fun a ↦ hf (congrFun h a), fun X Z f s ↦ ?_⟩
  ext ψ; exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨fun a ↦ ⟨f (φ a).1, (φ a).2⟩, by subst hφ; rfl⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨fun a ↦ ⟨ψ a, Set.mem_preimage.2
      (by have ha : (φ a).1 = f (ψ a) := congrFun hφ a; rw [← ha]; exact (φ a).2)⟩, rfl⟩⟩

/-- Typeclass instance witnessing that every `powerFunctor` is taut. -/
instance instIsTautPowerFunctor (A : Type v) : IsTaut (powerFunctor.{v, u} A) :=
  isTaut_powerFunctor A

/-- On `Type u`, `powerFunctor A` is isomorphic to `coyoneda.obj (Opposite.op A)`. -/
def powerFunctorIsoCoyoneda (A : Type u) : powerFunctor.{u, u} A ≅ coyoneda.obj (Opposite.op A) :=
  NatIso.ofComponents (fun _ ↦ TypeCat.homEquiv.symm.toIso) fun _ ↦ rfl

/-- Left `G`-action on `A → X` induced by a left `G`-action on `A`: `(g • φ) a = φ (g⁻¹ • a)`. -/
@[instance_reducible]
def powerActionMulAction (G : Type w) [Group G] (A : Type v) [MulAction G A] (X : Type u) :
    MulAction G (A → X) where
  smul g φ a := φ (g⁻¹ • a)
  one_smul φ := funext fun a ↦ congrArg φ (by rw [inv_one, one_smul])
  mul_smul g h φ := funext fun a ↦ congrArg φ (by simp [mul_smul])
/-- Evaluation of `powerActionMulAction` scalar multiplication. -/
@[simp] lemma powerActionMulAction_smul {G : Type w} [Group G] {A : Type v} [MulAction G A]
    {X : Type u} (g : G) (φ : A → X) (a : A) :
    @SMul.smul G (A → X) (powerActionMulAction G A X).toSMul g φ a = φ (g⁻¹ • a) := rfl

/-- Orbit equivalence relation on `A → X` under `powerActionMulAction G A X`. -/
def powerOrbitSetoid (G : Type w) [Group G] (A : Type v) [MulAction G A] (X : Type u) :
    Setoid (A → X) := @MulAction.orbitRel G (A → X) _ (powerActionMulAction G A X)
/-- Characterization of equivalence in `powerOrbitSetoid`. -/
theorem powerOrbitSetoid_iff {G : Type w} [Group G] {A : Type v} [MulAction G A] {X : Type u}
    (φ₁ φ₂ : A → X) : (powerOrbitSetoid G A X).r φ₁ φ₂ ↔ ∃ g : G, (fun a ↦ φ₂ (g⁻¹ • a)) = φ₁ :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg⟩⟩
/-- Inverse-free characterization of equivalence in `powerOrbitSetoid`. -/
theorem powerOrbitSetoid_iff' {G : Type w} [Group G] {A : Type v} [MulAction G A] {X : Type u}
    (φ₁ φ₂ : A → X) : (powerOrbitSetoid G A X).r φ₁ φ₂ ↔ ∃ g : G, (fun a ↦ φ₁ (g • a)) = φ₂ :=
  (powerOrbitSetoid_iff φ₁ φ₂).trans ⟨fun ⟨g, h⟩ ↦ ⟨g, funext fun a ↦ by rw [← h]; simp⟩,
    fun ⟨g, h⟩ ↦ ⟨g, funext fun a ↦ by rw [← h]; simp⟩⟩

/-- Natural `G`-action on `powerFunctor A` as a group homomorphism `G →* Aut (powerFunctor A)`. -/
def actionQuotientAutHom (G : Type w) [Group G] (A : Type v) [MulAction G A] :
    G →* Aut (powerFunctor.{v, u} A) :=
  @autHomOfMulAction G _ (Type u) _ (powerFunctor.{v, u} A) (powerActionMulAction G A)
    fun _ _ _ _ _ ↦ rfl
/-- Component action of `actionQuotientAutHom`. -/
@[grind =] lemma actionQuotientAutHom_apply_hom_app (G : Type w) [Group G] (A : Type v)
    [MulAction G A] (g : G) (X : Type u) (φ : A → X) (a : A) :
    (actionQuotientAutHom.{w, v, u} G A g).asIso.hom.app X φ a = φ (g⁻¹ • a) := rfl

/-- Quotient functor `X ↦ X^A / G` associated to a group `G` acting on the left on `A`. -/
def actionQuotientFunctor (G : Type w) [Group G] (A : Type v) [MulAction G A] :
    Type u ⥤ Type (max u v) where
  obj X := Quotient (powerOrbitSetoid G A X)
  map f := ↾Quotient.map (fun φ a ↦ f (φ a)) fun φ₁ φ₂ h ↦ (powerOrbitSetoid_iff _ _).2 <|
    let ⟨g, hg⟩ := (powerOrbitSetoid_iff φ₁ φ₂).1 h
    ⟨g, funext fun a ↦ congrArg f (congrFun hg a)⟩
  map_id _ := by ext q; induction q using Quotient.inductionOn'; rfl
  map_comp _ _ := by ext q; induction q using Quotient.inductionOn'; rfl
/-- Object action of `actionQuotientFunctor`. -/
@[simp, grind =] lemma actionQuotientFunctor_obj (G : Type w) [Group G] (A : Type v)
    [MulAction G A] (X : Type u) :
    (actionQuotientFunctor.{w, v, u} G A).obj X = Quotient (powerOrbitSetoid G A X) := rfl
/-- Morphism action of `actionQuotientFunctor` on quotient representatives. -/
@[grind =] lemma actionQuotientFunctor_map_mk (G : Type w) [Group G] (A : Type v)
    [MulAction G A] {X Y : Type u} (f : X ⟶ Y) (φ : A → X) :
    (actionQuotientFunctor.{w, v, u} G A).map f (Quotient.mk (powerOrbitSetoid G A X) φ) =
      Quotient.mk (powerOrbitSetoid G A Y) (f ∘ φ) := rfl
/-- Equality criterion in `(actionQuotientFunctor G A).obj X`. -/
theorem actionQuotientFunctor_mk_eq_iff {G : Type w} [Group G] {A : Type v} [MulAction G A]
    {X : Type u} (φ₁ φ₂ : A → X) :
    Quotient.mk (powerOrbitSetoid G A X) φ₁ = Quotient.mk (powerOrbitSetoid G A X) φ₂ ↔
      ∃ g : G, (fun a ↦ φ₁ (g • a)) = φ₂ := Quotient.eq''.trans (powerOrbitSetoid_iff' φ₁ φ₂)
/-- Canonical quotient natural transformation `powerFunctor A ⟶ actionQuotientFunctor G A`. -/
def actionQuotientProj (G : Type w) [Group G] (A : Type v) [MulAction G A] :
    powerFunctor.{v, u} A ⟶ actionQuotientFunctor.{w, v, u} G A where
  app X := ↾Quotient.mk (powerOrbitSetoid G A X); naturality _ _ _ := rfl

/-- Natural isomorphism between `actionQuotientFunctor G A` and `groupQuotientFunctor`. -/
noncomputable def actionQuotientFunctorIsoGroupQuotient (G : Type w) [Group G] (A : Type v)
    [MulAction G A] :
    actionQuotientFunctor.{w, v, u} G A ≅
      groupQuotientFunctor (powerFunctor.{v, u} A) (actionQuotientAutHom.{w, v, u} G A) :=
  NatIso.ofComponents (fun X ↦ (@groupQuotientEquiv G _ (Type u) _ (powerFunctor.{v, u} A)
    (actionQuotientAutHom.{w, v, u} G A) X (powerActionMulAction G A X) fun _ _ ↦ rfl).toIso)
    fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun (q : Quotient (powerOrbitSetoid G A X)) ↦ by
      induction q using Quotient.inductionOn' with
      | h φ => exact (@groupQuotientEquiv_naturality G _ (Type u) _ (powerFunctor.{v, u} A)
          (actionQuotientAutHom.{w, v, u} G A) X Y f (powerActionMulAction G A X)
          (powerActionMulAction G A Y) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ).symm

/-- Every quotient of a power functor `X ↦ X^A / G` by a group action is taut. -/
theorem isTaut_actionQuotientFunctor (G : Type w) [Group G] (A : Type v) [MulAction G A] :
    IsTaut (actionQuotientFunctor.{w, v, u} G A) := by
  refine (isTaut_types_iff (actionQuotientFunctor.{w, v, u} G A)).2 ⟨?_, fun X Z f s ↦ ?_⟩
  · intro X Y f hf q₁ q₂ h; refine Quotient.inductionOn₂' q₁ q₂ (fun φ₁ φ₂ h ↦ ?_) h
    obtain ⟨g, hg⟩ := (actionQuotientFunctor_mk_eq_iff (f ∘ φ₁) (f ∘ φ₂)).1 h
    exact (actionQuotientFunctor_mk_eq_iff φ₁ φ₂).2 ⟨g, funext fun a ↦ hf (congrFun hg a)⟩
  · ext q; refine Quotient.inductionOn' q fun φ ↦ ⟨fun ⟨q₀, h⟩ ↦ Quotient.inductionOn' q₀
      (fun ψ h ↦ let ⟨g, hg⟩ := (actionQuotientFunctor_mk_eq_iff (Subtype.val ∘ ψ) φ).1 h
        ⟨Quotient.mk _ (fun a ↦ ⟨f (ψ a).1, (ψ a).2⟩), (actionQuotientFunctor_mk_eq_iff _ _).2
          ⟨g, funext fun a ↦ congrArg f (congrFun hg a)⟩⟩) h,
      fun ⟨q₀, h⟩ ↦ Quotient.inductionOn' q₀ (fun ψ h ↦ ?_) h⟩
    obtain ⟨g, hg⟩ := (actionQuotientFunctor_mk_eq_iff (Subtype.val ∘ ψ) (f ∘ φ)).1 h
    have ha : ∀ a, (ψ (g • a)).1 = f (φ a) := fun a ↦ congrFun hg a
    exact ⟨Quotient.mk _ (fun a ↦ ⟨φ a, Set.mem_preimage.2 (ha a ▸ (ψ (g • a)).2)⟩), rfl⟩

/-- The projection `powerFunctor A ⟶ actionQuotientFunctor G A` is taut. -/
theorem isTaut_actionQuotientProj (G : Type w) [Group G] (A : Type v) [MulAction G A] :
    IsTautNatTrans (actionQuotientProj.{w, v, u} G A) := by
  have : IsTaut (powerFunctor.{v, u} A) := isTaut_powerFunctor A
  refine IsTautNatTrans.of_iso (Iso.refl _)
    (actionQuotientFunctorIsoGroupQuotient.{w, v, u} G A).symm ?_
    (isTaut_groupQuotientProj (powerFunctor.{v, u} A) (actionQuotientAutHom.{w, v, u} G A))
  ext X φ; exact @groupQuotientEquiv_symm_proj G _ (Type u) _ (powerFunctor.{v, u} A)
    (actionQuotientAutHom.{w, v, u} G A) X (powerActionMulAction G A X) (fun _ _ ↦ rfl) φ

/-- For a subsingleton group `G`, `(actionQuotientFunctor G A).obj X ≃ (A → X)`. -/
def actionQuotientEquivOfSubsingleton (G : Type w) [Group G] [Subsingleton G]
    (A : Type v) [MulAction G A] (X : Type u) :
    (actionQuotientFunctor.{w, v, u} G A).obj X ≃ (A → X) where
  toFun := Quotient.lift id fun φ₁ φ₂ h ↦ by
    obtain ⟨g, hg⟩ := (powerOrbitSetoid_iff' φ₁ φ₂).1 h
    rw [Subsingleton.elim g 1] at hg; exact funext fun a ↦ by simpa using congrFun hg a
  invFun := Quotient.mk _; left_inv := Quotient.ind fun _ ↦ rfl; right_inv _ := rfl
/-- Evaluation of `actionQuotientEquivOfSubsingleton` on quotient representatives. -/
lemma actionQuotientEquivOfSubsingleton_mk (G : Type w) [Group G] [Subsingleton G]
    (A : Type v) [MulAction G A] (X : Type u) (φ : A → X) :
    actionQuotientEquivOfSubsingleton G A X (Quotient.mk (powerOrbitSetoid G A X) φ) = φ := rfl
/-- Inverse of `actionQuotientEquivOfSubsingleton`. -/
lemma actionQuotientEquivOfSubsingleton_symm (G : Type w) [Group G] [Subsingleton G]
    (A : Type v) [MulAction G A] (X : Type u) (φ : A → X) :
    (actionQuotientEquivOfSubsingleton G A X).symm φ = Quotient.mk _ φ := rfl

section EquivTransport
variable {G₁ : Type w₁} {G₂ : Type w₂} [Group G₁] [Group G₂]
  {A₁ : Type v₁} {A₂ : Type v₂} [MulAction G₁ A₁] [MulAction G₂ A₂]
/-- Transport `(actionQuotientFunctor G₁ A₁).obj X ≃ (actionQuotientFunctor G₂ A₂).obj X`
along an equivariant pair `(eG : G₁ ≃* G₂, eA : A₁ ≃ A₂)`. -/
def actionQuotientEquivOfEquiv (eG : G₁ ≃* G₂) (eA : A₁ ≃ A₂)
    (he : ∀ g a, eA (g • a) = eG g • eA a) (X : Type u) :
    (actionQuotientFunctor.{w₁, v₁, u} G₁ A₁).obj X ≃
      (actionQuotientFunctor.{w₂, v₂, u} G₂ A₂).obj X where
  toFun := Quotient.lift (fun φ ↦ Quotient.mk _ (fun a₂ ↦ φ (eA.symm a₂))) fun φ₁ φ₂ h ↦
    let ⟨g, hg⟩ := (powerOrbitSetoid_iff' φ₁ φ₂).1 h
    Quotient.sound ((powerOrbitSetoid_iff' _ _).2 ⟨eG g, funext fun a₂ ↦ by
      rw [show eA.symm (eG g • a₂) = g • eA.symm a₂ from
        eA.injective (by rw [eA.apply_symm_apply, he, eA.apply_symm_apply])]
      exact congrFun hg _⟩)
  invFun := Quotient.lift (fun φ ↦ Quotient.mk _ (fun a₁ ↦ φ (eA a₁))) fun φ₁ φ₂ h ↦
    let ⟨g, hg⟩ := (powerOrbitSetoid_iff' φ₁ φ₂).1 h
    Quotient.sound ((powerOrbitSetoid_iff' _ _).2 ⟨eG.symm g, funext fun a₁ ↦ by
      rw [show eA (eG.symm g • a₁) = g • eA a₁ by rw [he, eG.apply_symm_apply]]
      exact congrFun hg _⟩)
  left_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (funext fun _ ↦ by simp)
  right_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (funext fun _ ↦ by simp)
/-- Forward evaluation of `actionQuotientEquivOfEquiv` on quotient representatives. -/
lemma actionQuotientEquivOfEquiv_mk (eG : G₁ ≃* G₂) (eA : A₁ ≃ A₂)
    (he : ∀ g a, eA (g • a) = eG g • eA a) (X : Type u) (φ : A₁ → X) :
    actionQuotientEquivOfEquiv eG eA he X (Quotient.mk (powerOrbitSetoid G₁ A₁ X) φ) =
      Quotient.mk (powerOrbitSetoid G₂ A₂ X) (fun a₂ ↦ φ (eA.symm a₂)) := rfl
/-- Inverse evaluation of `actionQuotientEquivOfEquiv` on quotient representatives. -/
lemma actionQuotientEquivOfEquiv_symm_mk (eG : G₁ ≃* G₂) (eA : A₁ ≃ A₂)
    (he : ∀ g a, eA (g • a) = eG g • eA a) (X : Type u) (φ : A₂ → X) :
    (actionQuotientEquivOfEquiv eG eA he X).symm (Quotient.mk (powerOrbitSetoid G₂ A₂ X) φ) =
      Quotient.mk (powerOrbitSetoid G₁ A₁ X) (fun a₁ ↦ φ (eA a₁)) := rfl
end EquivTransport

end TautBuildingBlocks

section PolynomialFunctors
universe uA uB v u

/-- Finitary polynomial functor `X ↦ ∑_{n ≤ d} C_n × X^n` on `Type u`. -/
def finitaryPolynomialFunctor (d : ℕ) (C : Fin (d + 1) → Type u) : Type u ⥤ Type u where
  obj X := Σ n : Fin (d + 1), C n × (Fin n → X)
  map f := ↾fun p ↦ ⟨p.1, p.2.1, f ∘ p.2.2⟩; map_id _ := rfl; map_comp _ _ := rfl
/-- Object action of `finitaryPolynomialFunctor`. -/
@[simp, grind =] lemma finitaryPolynomialFunctor_obj (d : ℕ) (C : Fin (d + 1) → Type u)
    (X : Type u) : (finitaryPolynomialFunctor d C).obj X = Σ n : Fin (d + 1), C n × (Fin n → X) :=
  rfl
/-- Morphism action of `finitaryPolynomialFunctor`. -/
@[grind =] lemma finitaryPolynomialFunctor_map_mk (d : ℕ) (C : Fin (d + 1) → Type u)
    {X Y : Type u} (f : X ⟶ Y) (n : Fin (d + 1)) (c : C n) (φ : Fin n → X) :
    (finitaryPolynomialFunctor d C).map f ⟨n, c, φ⟩ = ⟨n, c, f ∘ φ⟩ := rfl

/-- Every finitary polynomial functor is taut. -/
theorem isTaut_finitaryPolynomialFunctor (d : ℕ) (C : Fin (d + 1) → Type u) :
    IsTaut (finitaryPolynomialFunctor d C) :=
  isTaut_sigma_equiv (fun n ↦ FunctorToTypes.prod ((Functor.const (Type u)).obj (C n))
    (powerFunctor.{0, u} (Fin n))) (finitaryPolynomialFunctor d C)
    (fun n ↦ have := isTaut_powerFunctor.{0, u} (Fin n); isTaut_const_prod (C n) _)
    (fun _ ↦ Equiv.refl _) fun _ _ _ ↦ rfl

/-- Power series functor `X ↦ ∑_{n=0}^∞ C_n × X^n` on `Type u`. -/
def powerSeriesFunctor (C : ℕ → Type u) : Type u ⥤ Type u where
  obj X := Σ n : ℕ, C n × (Fin n → X)
  map f := ↾fun p ↦ ⟨p.1, p.2.1, f ∘ p.2.2⟩; map_id _ := rfl; map_comp _ _ := rfl
/-- Object action of `powerSeriesFunctor`. -/
@[simp, grind =] lemma powerSeriesFunctor_obj (C : ℕ → Type u) (X : Type u) :
    (powerSeriesFunctor C).obj X = Σ n : ℕ, C n × (Fin n → X) := rfl
/-- Morphism action of `powerSeriesFunctor`. -/
@[grind =] lemma powerSeriesFunctor_map_mk (C : ℕ → Type u) {X Y : Type u}
    (f : X ⟶ Y) (n : ℕ) (c : C n) (φ : Fin n → X) :
    (powerSeriesFunctor C).map f ⟨n, c, φ⟩ = ⟨n, c, f ∘ φ⟩ := rfl

/-- Every `CategoryTheory.PolynomialFunctor` evaluates to a taut functor. -/
theorem isTaut_polynomialFunctor (P : PolynomialFunctor.{uA, uB}) :
    IsTaut (P.eval.{uA, uB, v}) := by
  refine (isTaut_types_iff (P.eval.{uA, uB, v})).2 ⟨?_, fun X Z f s ↦ ?_⟩
  · rintro X Y f hf ⟨a₁, φ₁⟩ ⟨a₂, φ₂⟩ h
    obtain rfl : a₁ = a₂ := congrArg Sigma.fst (h : (⟨a₁, fun d ↦ f (φ₁ d)⟩ : P.evalObj Y) = _)
    exact congrArg (Sigma.mk a₁)
      (funext fun d ↦ hf (congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) d))
  · ext ⟨a, ψ⟩
    refine ⟨fun ⟨⟨a', φ⟩, h⟩ ↦ ?_, fun ⟨⟨a', φ⟩, h⟩ ↦ ?_⟩
    · obtain rfl : a = a' :=
        (congrArg Sigma.fst (h : (⟨a', fun d ↦ (φ d).1⟩ : P.evalObj X) = ⟨a, ψ⟩)).symm
      exact ⟨⟨a, fun d ↦ ⟨f (φ d).1, (φ d).2⟩⟩,
        by rw [← (eq_of_heq (Sigma.ext_iff.mp h).2 : (fun d ↦ (φ d).1) = ψ)]; rfl⟩
    · obtain rfl : a = a' :=
        (congrArg Sigma.fst (h : (⟨a', fun d ↦ (φ d).1⟩ : P.evalObj Z) = ⟨a, f ∘ ψ⟩)).symm
      exact ⟨⟨a, fun d ↦ ⟨ψ d, Set.mem_preimage.2 (by
        have hd : (φ d).1 = f (ψ d) := congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) d
        rw [← hd]; exact (φ d).2)⟩⟩, rfl⟩

/-- Every power series functor is naturally isomorphic to a `PolynomialFunctor` evaluation. -/
def powerSeriesFunctorIsoPolynomial (C : ℕ → Type u) :
    powerSeriesFunctor C ≅
      ({ pos := Σ n : ℕ, C n, dir := fun p ↦ ULift.{u} (Fin p.1) } :
        PolynomialFunctor.{u, u}).eval :=
  NatIso.ofComponents (fun _ ↦
    ({ toFun := fun ⟨n, c, φ⟩ ↦ ⟨⟨n, c⟩, fun i ↦ φ i.down⟩
       invFun := fun ⟨⟨n, c⟩, φ⟩ ↦ ⟨n, c, fun i ↦ φ (ULift.up i)⟩
       left_inv := fun ⟨_, _, _⟩ ↦ rfl
       right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl } : Equiv _ _).toIso)
    fun _ ↦ rfl

/-- Every power series functor is taut. -/
theorem isTaut_powerSeriesFunctor (C : ℕ → Type u) : IsTaut (powerSeriesFunctor C) :=
  (isTaut_iff_of_iso (powerSeriesFunctorIsoPolynomial C)).2 (isTaut_polynomialFunctor _)

/-- A morphism `φ : P ⟶ Q` of polynomial functors induces a taut natural transformation iff each
direction map `φ.onDir i : Q.dir (φ.onPos i) → P.dir i` is surjective
(`\label{Prop-MorPolyTaut}`, `Section2.tex:167–215`). -/
theorem isTautNatTrans_evalFunctor_map_iff {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q) :
    IsTautNatTrans (PolynomialFunctor.evalFunctor.{u, u, u}.map φ) ↔
      ∀ i : P.pos, Function.Surjective (φ.onDir i) := by
  classical constructor
  · intro ht i a
    have := (ofHom_mono_iff_injective (Subtype.val : Set.range (φ.onDir i) → P.dir i)).2
      Subtype.val_injective
    obtain ⟨⟨i', χ⟩, _, h₂⟩ := Types.exists_of_isPullback
      (ht.isPullback (↾(Subtype.val : Set.range (φ.onDir i) → P.dir i)))
      ⟨φ.onPos i, fun b ↦ ⟨φ.onDir i b, b, rfl⟩⟩ ⟨i, id⟩ rfl
    obtain rfl : i' = i :=
      congrArg Sigma.fst (h₂ : (⟨i', fun d ↦ (χ d).1⟩ : P.evalObj (P.dir i)) = ⟨i, id⟩)
    exact ⟨(χ a).2.choose, (χ a).2.choose_spec.trans
      (congrFun (eq_of_heq (Sigma.ext_iff.mp h₂).2 : (fun d ↦ (χ d).1) = id) a)⟩
  · intro hf; rw [isTautNatTrans_types_iff_of_injective]; intro X₀ X m hm; refine ⟨?_, ?_⟩
    · rintro ⟨i₁, ψ₁⟩ ⟨i₂, ψ₂⟩ _ h₂
      obtain rfl : i₁ = i₂ :=
        congrArg Sigma.fst (h₂ : (⟨i₁, fun d ↦ m (ψ₁ d)⟩ : P.evalObj X) = _)
      exact congrArg (Sigma.mk i₁)
        (funext fun a ↦ hm (congrFun (eq_of_heq (Sigma.ext_iff.mp h₂).2) a))
    · rintro ⟨j, ψ⟩ ⟨i, f⟩ hEq
      obtain rfl : j = φ.onPos i :=
        congrArg Sigma.fst (hEq : (⟨j, fun d ↦ m (ψ d)⟩ : Q.evalObj X) = _)
      have hc : (fun d ↦ m (ψ d)) = fun d ↦ f (φ.onDir i d) := eq_of_heq (Sigma.ext_iff.mp hEq).2
      refine ⟨⟨i, fun a ↦ ψ (hf i a).choose⟩,
        congrArg (Sigma.mk (φ.onPos i)) (funext fun b ↦ hm
          ((congrFun hc _).trans ((congrArg f (hf i (φ.onDir i b)).choose_spec).trans
            (congrFun hc b).symm))),
        congrArg (Sigma.mk i) (funext fun a ↦
          (congrFun hc (hf i a).choose).trans (congrArg f (hf i a).choose_spec))⟩

/-- Yoneda form of `\label{Prop-MorPolyTaut}` for arbitrary natural transformations between
evaluations of `PolynomialFunctor.{u, u}`. -/
theorem isTautNatTrans_polynomial_iff {P Q : PolynomialFunctor.{u, u}}
    (t : P.eval.{u, u, u} ⟶ Q.eval.{u, u, u}) :
    IsTautNatTrans t ↔
      ∀ i : P.pos, Function.Surjective ((PolynomialFunctor.evalFunctorPreimage t).onDir i) := by
  have ht : t = PolynomialFunctor.evalFunctor.{u, u, u}.map
      (PolynomialFunctor.evalFunctorPreimage t) :=
    (PolynomialFunctor.map_evalFunctorPreimage t).symm
  (conv_lhs => rw [ht]); exact isTautNatTrans_evalFunctor_map_iff _
end PolynomialFunctors

section DividedPowerFunctors
universe w v u

/-- Divided power functor `X ↦ X^n / S_n` on `Type u`. -/
def dividedPowerFunctor (n : ℕ) : Type u ⥤ Type u :=
  actionQuotientFunctor.{0, 0, u} (Equiv.Perm (Fin n)) (Fin n)
/-- Definitional unfolding of `dividedPowerFunctor`. -/
theorem dividedPowerFunctor_def (n : ℕ) : dividedPowerFunctor.{u} n =
    actionQuotientFunctor.{0, 0, u} (Equiv.Perm (Fin n)) (Fin n) := rfl
/-- Object action of `dividedPowerFunctor`. -/
@[simp, grind =] lemma dividedPowerFunctor_obj (n : ℕ) (X : Type u) :
    (dividedPowerFunctor.{u} n).obj X =
      Quotient (powerOrbitSetoid (Equiv.Perm (Fin n)) (Fin n) X) := rfl
/-- Morphism action of `dividedPowerFunctor` on tuple representatives. -/
@[grind =] lemma dividedPowerFunctor_map_mk (n : ℕ) {X Y : Type u} (f : X ⟶ Y)
    (φ : Fin n → X) : (dividedPowerFunctor.{u} n).map f
        (Quotient.mk (powerOrbitSetoid (Equiv.Perm (Fin n)) (Fin n) X) φ) =
      Quotient.mk (powerOrbitSetoid (Equiv.Perm (Fin n)) (Fin n) Y) (f ∘ φ) := rfl
/-- Equality criterion in `(dividedPowerFunctor n).obj X`. -/
theorem dividedPowerFunctor_mk_eq_iff {n : ℕ} {X : Type u} (φ₁ φ₂ : Fin n → X) :
    Quotient.mk (powerOrbitSetoid (Equiv.Perm (Fin n)) (Fin n) X) φ₁ =
        Quotient.mk (powerOrbitSetoid (Equiv.Perm (Fin n)) (Fin n) X) φ₂ ↔
      ∃ σ : Equiv.Perm (Fin n), (fun i ↦ φ₁ (σ i)) = φ₂ := actionQuotientFunctor_mk_eq_iff φ₁ φ₂
/-- Quotient projection `X^n ⟶ X^{[n]}`. -/
def dividedPowerProj (n : ℕ) : powerFunctor.{0, u} (Fin n) ⟶ dividedPowerFunctor.{u} n :=
  actionQuotientProj.{0, 0, u} (Equiv.Perm (Fin n)) (Fin n)

/-- Every divided power functor `X ↦ X^{[n]}` is taut. -/
theorem isTaut_dividedPowerFunctor (n : ℕ) : IsTaut (dividedPowerFunctor.{u} n) :=
  isTaut_actionQuotientFunctor (Equiv.Perm (Fin n)) (Fin n)

/-- Typeclass instance witnessing that every `dividedPowerFunctor` is taut. -/
instance instIsTautDividedPowerFunctor (n : ℕ) : IsTaut (dividedPowerFunctor.{u} n) :=
  isTaut_dividedPowerFunctor n

/-- The quotient projection `X^n ⟶ X^{[n]}` is taut. -/
theorem isTaut_dividedPowerProj (n : ℕ) : IsTautNatTrans (dividedPowerProj.{u} n) :=
  isTaut_actionQuotientProj.{0, 0, u} (Equiv.Perm (Fin n)) (Fin n)

/-- Divided power series functor `X ↦ ∑_{n=0}^∞ C_n × X^{[n]}` on `Type u`. -/
def dividedPowerSeriesFunctor (C : ℕ → Type u) : Type u ⥤ Type u where
  obj X := Σ n : ℕ, C n × (dividedPowerFunctor.{u} n).obj X
  map f := ↾fun p ↦ ⟨p.1, p.2.1, (dividedPowerFunctor.{u} p.1).map f p.2.2⟩
  map_id X := by ext p : 3; exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl
    (ConcreteCategory.congr_hom ((dividedPowerFunctor.{u} p.1).map_id X) p.2.2)))
  map_comp f g := by ext p : 3; exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl
    (ConcreteCategory.congr_hom ((dividedPowerFunctor.{u} p.1).map_comp f g) p.2.2)))
/-- Object action of `dividedPowerSeriesFunctor`. -/
@[simp, grind =] lemma dividedPowerSeriesFunctor_obj (C : ℕ → Type u) (X : Type u) :
    (dividedPowerSeriesFunctor C).obj X = Σ n : ℕ, C n × (dividedPowerFunctor.{u} n).obj X := rfl
/-- Morphism action of `dividedPowerSeriesFunctor`. -/
@[grind =] lemma dividedPowerSeriesFunctor_map_mk (C : ℕ → Type u) {X Y : Type u}
    (f : X ⟶ Y) (n : ℕ) (c : C n) (q : (dividedPowerFunctor.{u} n).obj X) :
    (dividedPowerSeriesFunctor C).map f ⟨n, c, q⟩ =
      ⟨n, c, (dividedPowerFunctor.{u} n).map f q⟩ := rfl

/-- Every divided power series functor is taut. -/
theorem isTaut_dividedPowerSeriesFunctor (C : ℕ → Type u) :
    IsTaut (dividedPowerSeriesFunctor C) :=
  isTaut_sigma_equiv (fun n ↦ FunctorToTypes.prod ((Functor.const (Type u)).obj (C n))
    (dividedPowerFunctor.{u} n)) (dividedPowerSeriesFunctor C)
    (fun n ↦ have := isTaut_dividedPowerFunctor.{u} n; isTaut_const_prod (C n) _)
    (fun _ ↦ Equiv.refl _) fun _ _ _ ↦ rfl

/-- Pointwise equivalence between `(dividedPowerFunctor n).obj X` and Mathlib's `Sym X n`. -/
noncomputable def dividedPowerEquivSym (n : ℕ) (X : Type u) :
    (dividedPowerFunctor.{u} n).obj X ≃ Sym X n :=
  Equiv.ofBijective
    (Quotient.lift (Sym.ofFn : (Fin n → X) → Sym X n) fun φ₁ φ₂ h ↦
      Sym.ofFn_eq_ofFn_iff.2 ((powerOrbitSetoid_iff' φ₁ φ₂).1 h))
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun φ₁ φ₂ h ↦
      (dividedPowerFunctor_mk_eq_iff φ₁ φ₂).2 (Sym.ofFn_eq_ofFn_iff.1 h),
      fun s ↦ let ⟨φ, hφ⟩ := Sym.ofFn_surjective s; ⟨Quotient.mk _ φ, hφ⟩⟩

/-- Cardinality of `(dividedPowerFunctor n).obj X` in terms of `Nat.card X`. -/
theorem natCard_dividedPowerFunctor (n : ℕ) (X : Type u) :
    Nat.card ((dividedPowerFunctor.{u} n).obj X) = Nat.multichoose (Nat.card X) n :=
  (Nat.card_congr (dividedPowerEquivSym n X)).trans (Sym.natCard_sym_eq_multichoose X n)
/-- Cardinality of `(dividedPowerFunctor.{0} n).obj (Fin k)` is `Nat.multichoose k n`. -/
theorem natCard_dividedPowerFunctor_fin (n k : ℕ) :
    Nat.card ((dividedPowerFunctor.{0} n).obj (Fin k)) = Nat.multichoose k n := by
  rw [natCard_dividedPowerFunctor, Nat.card_fin]

/-- The divided power functor `X ↦ X^{[2]}` fails to preserve the pullback square of
`Fin 2 ⟶ Fin 1 ⟵ Fin 2`. -/
theorem not_isPullback_dividedPowerFunctor_two :
    let fst : ULift.{u} (Fin 2 × Fin 2) ⟶ ULift.{u} (Fin 2) := ↾fun p ↦ ULift.up p.down.1
    let snd : ULift.{u} (Fin 2 × Fin 2) ⟶ ULift.{u} (Fin 2) := ↾fun p ↦ ULift.up p.down.2
    let toOne : ULift.{u} (Fin 2) ⟶ ULift.{u} (Fin 1) := ↾fun _ ↦ ULift.up 0
    IsPullback fst snd toOne toOne ∧
      ¬ IsPullback ((dividedPowerFunctor.{u} 2).map fst) ((dividedPowerFunctor.{u} 2).map snd)
          ((dividedPowerFunctor.{u} 2).map toOne) ((dividedPowerFunctor.{u} 2).map toOne) := by
  intro fst snd toOne
  refine ⟨(Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun {x y} h ↦ congrArg ULift.up
    (Prod.ext (congrArg ULift.down h.1) (congrArg ULift.down h.2)),
    fun ⟨x⟩ ⟨y⟩ _ ↦ ⟨ULift.up (x, y), rfl, rfl⟩⟩, fun hpb ↦ ?_⟩
  let φ₁ : Fin 2 → ULift.{u} (Fin 2 × Fin 2) := ![ULift.up (0, 0), ULift.up (1, 1)]
  let φ₂ : Fin 2 → ULift.{u} (Fin 2 × Fin 2) := ![ULift.up (0, 1), ULift.up (1, 0)]
  have hfst : (dividedPowerFunctor.{u} 2).map fst (Quotient.mk _ φ₁) =
      (dividedPowerFunctor.{u} 2).map fst (Quotient.mk _ φ₂) :=
    (dividedPowerFunctor_mk_eq_iff _ _).2 ⟨1, funext fun | 0 => rfl | 1 => rfl⟩
  have hsnd : (dividedPowerFunctor.{u} 2).map snd (Quotient.mk _ φ₁) =
      (dividedPowerFunctor.{u} 2).map snd (Quotient.mk _ φ₂) :=
    (dividedPowerFunctor_mk_eq_iff _ _).2 ⟨Equiv.swap 0 1, funext fun | 0 => rfl | 1 => rfl⟩
  obtain ⟨σ, hσ⟩ :=
    (dividedPowerFunctor_mk_eq_iff φ₁ φ₂).1 (Types.ext_of_isPullback hpb hfst hsnd)
  have h0 : φ₁ (σ 0) = φ₂ 0 := congrFun hσ 0
  match hσ0 : σ 0 with | ⟨0, _⟩ => rw [hσ0] at h0; cases h0 | ⟨1, _⟩ => rw [hσ0] at h0; cases h0
/-- Consequently, `dividedPowerFunctor 2` does not preserve pullbacks. -/
theorem not_preservesLimitsOfShape_walkingCospan_dividedPowerFunctor_two :
    ¬ PreservesLimitsOfShape WalkingCospan (dividedPowerFunctor.{u} 2) := fun _ ↦
  not_isPullback_dividedPowerFunctor_two.{u}.2
    (not_isPullback_dividedPowerFunctor_two.{u}.1.map (dividedPowerFunctor.{u} 2))

private lemma natCard_ulift_fin (k : ℕ) : Nat.card (ULift.{u} (Fin k)) = k :=
  (Nat.card_congr Equiv.ulift).trans (Nat.card_fin k)
private lemma two_mul_choose_add_two (r : ℕ) :
    2 * Nat.choose (3 + r - 1) r = (r + 2) * (r + 1) := by
  rw [show 3 + r - 1 = 2 + r from by omega, ← Nat.choose_symm_add, Nat.choose_two_right,
    show 2 + r - 1 = r + 1 from by omega]
  exact (Nat.mul_div_cancel' ((Nat.even_or_odd r).elim
    (fun ⟨k, hk⟩ ↦ ⟨(k + 1) * (2 * k + 1), by rw [hk]; ring⟩)
    (fun ⟨k, hk⟩ ↦ ⟨(2 * k + 3) * (k + 1), by rw [hk]; ring⟩))).trans (by ring)

/-- For all `n ≥ 1` and `m ≥ 1`, `X^{[n]} × X^{[m]}` is not naturally isomorphic to any
divided power series functor `∑_{l=0}^∞ C_l × X^{[l]}`. -/
theorem not_isIso_dividedPower_prod_dividedPowerSeries {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (C : ℕ → Type u) :
    IsEmpty (dividedPowerFunctor.{u} n ⨯ dividedPowerFunctor.{u} m ≅
      dividedPowerSeriesFunctor C) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard (k : ℕ) : Nat.multichoose k n * Nat.multichoose k m =
      Nat.card (Σ l : ℕ, C l × (dividedPowerFunctor.{u} l).obj (ULift.{u} (Fin k))) := by
    have hk := Nat.card_congr ((FunctorToTypes.binaryProductEquiv _ _
      (ULift.{u} (Fin k))).symm.trans (e.app (ULift.{u} (Fin k))).toEquiv)
    rwa [Nat.card_prod, natCard_dividedPowerFunctor, natCard_dividedPowerFunctor,
      natCard_ulift_fin, dividedPowerSeriesFunctor_obj] at hk
  obtain ⟨hsub1, ⟨u0⟩⟩ := Nat.card_eq_one_iff_unique.mp (by simpa [Nat.multichoose_one] using
    (hcard 1).symm : Nat.card (Σ l, C l × (dividedPowerFunctor.{u} l).obj _) = 1)
  let l₀ : ℕ := u0.1
  have hC_empty : ∀ l ≠ l₀, IsEmpty (C l) := fun l hl ↦ ⟨fun c ↦
    hl (congrArg Sigma.fst (hsub1.elim ⟨l, c, Quotient.mk _ fun _ ↦ ULift.up 0⟩ u0))⟩
  have hCl0 : Nat.card (C l₀) = 1 := by
    obtain ⟨_, ⟨q0⟩⟩ := Nat.card_eq_one_iff_unique.mp (by rw [natCard_dividedPowerFunctor,
      natCard_ulift_fin, Nat.multichoose_one] : Nat.card ((dividedPowerFunctor.{u} l₀).obj _) = 1)
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun c₁ c₂ ↦ congrArg Prod.fst
      (eq_of_heq (Sigma.ext_iff.mp (hsub1.elim ⟨l₀, c₁, q0⟩ ⟨l₀, c₂, q0⟩)).2)⟩, ⟨u0.2.1⟩⟩
  have hmul (k : ℕ) : Nat.multichoose k n * Nat.multichoose k m = Nat.multichoose k l₀ := by
    let heq : (Σ l : ℕ, C l × (dividedPowerFunctor.{u} l).obj (ULift.{u} (Fin k))) ≃
        C l₀ × (dividedPowerFunctor.{u} l₀).obj (ULift.{u} (Fin k)) :=
      ⟨fun ⟨l, c, q⟩ ↦ if hl : l = l₀ then hl ▸ (c, q) else (hC_empty l hl).elim c,
        fun p ↦ ⟨l₀, p⟩, fun ⟨l, c, q⟩ ↦ if hl : l = l₀ then by subst hl; simp
          else (hC_empty l hl).elim c, fun ⟨_, _⟩ ↦ by simp⟩
    have hk := hcard k; rwa [Nat.card_congr heq, Nat.card_prod, hCl0, one_mul,
      natCard_dividedPowerFunctor, natCard_ulift_fin] at hk
  have h2 := hmul 2; have h3 := hmul 3
  rw [Nat.multichoose_two, Nat.multichoose_two, Nat.multichoose_two] at h2
  rw [Nat.multichoose_eq, Nat.multichoose_eq, Nat.multichoose_eq] at h3
  have hmul3 : (n + 2) * (n + 1) * ((m + 2) * (m + 1)) = 2 * ((l₀ + 2) * (l₀ + 1)) := by
    have := two_mul_choose_add_two n; have := two_mul_choose_add_two m
    have := two_mul_choose_add_two l₀; nlinarith [h3]
  have hcancel : (n + 2) * (m + 2) = 2 * (l₀ + 2) :=
    Nat.eq_of_mul_eq_mul_right (Nat.mul_pos n.succ_pos m.succ_pos) (by nlinarith)
  nlinarith

/-- Extended divided power series functor `X ↦ ∑_{n=0}^∞ ∑_{i ∈ I n} X^n / G n i`. -/
def extendedDividedPowerFunctor (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) : Type u ⥤ Type u where
  obj X := Σ n : ℕ, Σ i : I n, (actionQuotientFunctor.{0, 0, u} (G n i) (Fin n)).obj X
  map f := ↾fun p ↦ ⟨p.1, p.2.1, (actionQuotientFunctor (G p.1 p.2.1) (Fin p.1)).map f p.2.2⟩
  map_id X := by ext p : 3; exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
    (ConcreteCategory.congr_hom ((actionQuotientFunctor _ _).map_id X) p.2.2))))
  map_comp f g := by ext p : 3; exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
    (ConcreteCategory.congr_hom ((actionQuotientFunctor _ _).map_comp f g) p.2.2))))

/-- Object action of `extendedDividedPowerFunctor`. -/
@[simp, grind =] lemma extendedDividedPowerFunctor_obj (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) (X : Type u) :
    (extendedDividedPowerFunctor I G).obj X =
      Σ n : ℕ, Σ i : I n, (actionQuotientFunctor.{0, 0, u} (G n i) (Fin n)).obj X := rfl

/-- Morphism action of `extendedDividedPowerFunctor`. -/
@[grind =] lemma extendedDividedPowerFunctor_map_mk (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) {X Y : Type u} (f : X ⟶ Y) (n : ℕ) (i : I n)
    (q : (actionQuotientFunctor.{0, 0, u} (G n i) (Fin n)).obj X) :
    (extendedDividedPowerFunctor I G).map f ⟨n, i, q⟩ =
      ⟨n, i, (actionQuotientFunctor.{0, 0, u} (G n i) (Fin n)).map f q⟩ := rfl

/-- Every extended divided power series functor is taut. -/
theorem isTaut_extendedDividedPowerFunctor (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) :
    IsTaut (extendedDividedPowerFunctor I G) :=
  isTaut_sigma_equiv (fun p : Σ n, I n ↦ actionQuotientFunctor (G p.1 p.2) (Fin p.1))
    (extendedDividedPowerFunctor I G) (fun p ↦ isTaut_actionQuotientFunctor (G p.1 p.2) (Fin p.1))
    (fun X ↦ Equiv.sigmaAssoc (α := ℕ) (β := I) fun n i ↦
      (actionQuotientFunctor.{0, 0, u} (G n i) (Fin n)).obj X) fun _ ⟨_, _⟩ _ ↦ rfl

/-- An extended divided power functor with trivial subgroups `⊥` is isomorphic to
`powerSeriesFunctor C`. -/
def extendedDividedPowerFunctor_ofPowerSeries_iso (C : ℕ → Type u) :
    extendedDividedPowerFunctor C (fun _ _ ↦ ⊥) ≅ powerSeriesFunctor C :=
  NatIso.ofComponents (fun X ↦ (Equiv.sigmaCongrRight fun n ↦ (Equiv.sigmaCongrRight fun _ ↦
    have : Subsingleton ↥(⊥ : Subgroup (Equiv.Perm (Fin n))) := inferInstance
    actionQuotientEquivOfSubsingleton _ (Fin n) X).trans (Equiv.sigmaEquivProd _ _)).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, _, q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl

/-- An extended divided power functor with full symmetric subgroups `⊤` is isomorphic to
`dividedPowerSeriesFunctor C`. -/
def extendedDividedPowerFunctor_ofDividedPowerSeries_iso (C : ℕ → Type u) :
    extendedDividedPowerFunctor C (fun _ _ ↦ ⊤) ≅ dividedPowerSeriesFunctor C :=
  NatIso.ofComponents (fun X ↦ (Equiv.sigmaCongrRight fun n ↦ (Equiv.sigmaCongrRight fun _ ↦
    actionQuotientEquivOfEquiv (G₁ := ↥(⊤ : Subgroup (Equiv.Perm (Fin n))))
      (Subgroup.topEquiv : ↥(⊤ : Subgroup (Equiv.Perm (Fin n))) ≃* _) (Equiv.refl (Fin n))
      (fun _ _ ↦ rfl) X).trans (Equiv.sigmaEquivProd _ _)).toIso) fun _ ↦
    ConcreteCategory.hom_ext _ _ fun ⟨_, _, q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl

end DividedPowerFunctors

section GeneralizedDividedPowerFunctors
universe w v₁ v₂ u

/-- Generalized divided power series functor `X ↦ ∑_{i ∈ I} (A i → X) / G i`. -/
def generalizedDividedPowerFunctor (I : Type v₁) (G : I → Type w)
    [∀ i, Group (G i)] (A : I → Type v₂) [∀ i, MulAction (G i) (A i)] :
    Type u ⥤ Type (max v₁ u v₂) where
  obj X := Σ i : I, (actionQuotientFunctor.{w, v₂, u} (G i) (A i)).obj X
  map f := ↾fun p ↦ ⟨p.1, (actionQuotientFunctor (G p.1) (A p.1)).map f p.2⟩
  map_id X := by ext p : 3; exact Sigma.ext rfl (heq_of_eq
    (ConcreteCategory.congr_hom ((actionQuotientFunctor _ _).map_id X) p.2))
  map_comp f g := by ext p : 3; exact Sigma.ext rfl (heq_of_eq
    (ConcreteCategory.congr_hom ((actionQuotientFunctor _ _).map_comp f g) p.2))

/-- Object action of `generalizedDividedPowerFunctor`. -/
@[simp, grind =] lemma generalizedDividedPowerFunctor_obj (I : Type v₁) (G : I → Type w)
    [∀ i, Group (G i)] (A : I → Type v₂) [∀ i, MulAction (G i) (A i)] (X : Type u) :
    (generalizedDividedPowerFunctor.{w, v₁, v₂, u} I G A).obj X =
      Σ i : I, (actionQuotientFunctor.{w, v₂, u} (G i) (A i)).obj X := rfl

/-- Morphism action of `generalizedDividedPowerFunctor`. -/
@[grind =] lemma generalizedDividedPowerFunctor_map_mk (I : Type v₁) (G : I → Type w)
    [∀ i, Group (G i)] (A : I → Type v₂) [∀ i, MulAction (G i) (A i)]
    {X Y : Type u} (f : X ⟶ Y) (i : I)
    (q : (actionQuotientFunctor.{w, v₂, u} (G i) (A i)).obj X) :
    (generalizedDividedPowerFunctor.{w, v₁, v₂, u} I G A).map f ⟨i, q⟩ =
      ⟨i, (actionQuotientFunctor.{w, v₂, u} (G i) (A i)).map f q⟩ := rfl

/-- Every generalized divided power series functor is taut. -/
theorem isTaut_generalizedDividedPowerFunctor (I : Type v₁) (G : I → Type w)
    [∀ i, Group (G i)] (A : I → Type v₂) [∀ i, MulAction (G i) (A i)] :
    IsTaut (generalizedDividedPowerFunctor.{w, v₁, v₂, u} I G A) := by
  refine (isTaut_types_iff (generalizedDividedPowerFunctor.{w, v₁, v₂, u} I G A)).2 ⟨?_, ?_⟩
  · rintro X Y f hf ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
    obtain rfl : i₁ = i₂ := congrArg Sigma.fst h
    exact congrArg (Sigma.mk i₁) (((isTaut_types_iff (actionQuotientFunctor.{w, v₂, u}
      (G i₁) (A i₁))).1 (isTaut_actionQuotientFunctor (G i₁) (A i₁))).1 f hf
      (eq_of_heq (Sigma.ext_iff.mp h).2))
  · intro X Z f s; ext ⟨i, q⟩
    have hr := Set.ext_iff.mp (((isTaut_types_iff (actionQuotientFunctor.{w, v₂, u}
      (G i) (A i))).1 (isTaut_actionQuotientFunctor (G i) (A i))).2 f s) q
    refine ⟨fun ⟨⟨j, q₀⟩, h⟩ ↦ ?_, fun ⟨⟨j, q₀⟩, h⟩ ↦ ?_⟩
    · cases congrArg Sigma.fst h
      obtain ⟨w₀, hw⟩ := hr.1 ⟨q₀, eq_of_heq (Sigma.ext_iff.mp h).2⟩
      exact ⟨⟨i, w₀⟩, congrArg (Sigma.mk i) hw⟩
    · cases congrArg Sigma.fst h
      obtain ⟨w₀, hw⟩ := hr.2 ⟨q₀, eq_of_heq (Sigma.ext_iff.mp h).2⟩
      exact ⟨⟨i, w₀⟩, congrArg (Sigma.mk i) hw⟩

/-- Every polynomial functor `P : PolynomialFunctor.{u, u}` is isomorphic to a generalized
divided power series functor using trivial permutation subgroups `⊥`. -/
def generalizedDividedPowerFunctor_ofPolynomial_iso (P : PolynomialFunctor.{u, u}) :
    generalizedDividedPowerFunctor.{u, u, u, u} P.pos
      (fun i ↦ ↥(⊥ : Subgroup (Equiv.Perm (P.dir i)))) P.dir ≅ P.eval.{u, u, u} :=
  NatIso.ofComponents (fun X ↦ (Equiv.sigmaCongrRight fun i ↦
    have : Subsingleton ↥(⊥ : Subgroup (Equiv.Perm (P.dir i))) := inferInstance
    actionQuotientEquivOfSubsingleton _ (P.dir i) X).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl

/-- Every extended divided power series functor is isomorphic to a generalized divided power series
functor. -/
def generalizedDividedPowerFunctor_ofExtended_iso (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) :
    generalizedDividedPowerFunctor.{0, u, 0, u} (Σ n : ℕ, I n)
      (fun p ↦ ↥(G p.1 p.2)) (fun p ↦ Fin p.1) ≅ extendedDividedPowerFunctor I G :=
  NatIso.ofComponents (fun X ↦ (Equiv.sigmaAssoc (α := ℕ) (β := I) fun n i ↦
    (actionQuotientFunctor.{0, 0, u} (G n i) (Fin n)).obj X).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl

end GeneralizedDividedPowerFunctors

end Papers.arxiv_2407_21129
