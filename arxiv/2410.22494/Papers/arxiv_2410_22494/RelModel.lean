module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Barbarossa, "An excursion into
   Dialectica and Differentiation", arXiv:2410.22494, https://arxiv.org/abs/2410.22494. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.RelCat
public import PaperLib.CategoryTheory.Monoidal.Semiadditive
public import PaperLib.CategoryTheory.Monoidal.GradedDifferentialModality
public import Papers.arxiv_2410_22494.DiffLinearCat
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

/-!
# The Relational Model of Classical DiLL and Powell's Counterexample

This module provides two results supporting Section 2 of Barbarossa (`arXiv:2410.22494`):
1. The relational model on Mathlib's `CategoryTheory.RelCat.{u}` of `ClassicalDiLLCategory`,
   reusing `CategoryTheory.RelCat.instSemiadditiveCategory` and
   `CategoryTheory.RelCat.RelCatProdMonoidal` (`PaperLib.CategoryTheory.Monoidal.Semiadditive`),
   `CategoryTheory.RelCat.unopFunctor` (`Mathlib.CategoryTheory.Category.RelCat`), and
   `CategoryTheory.RelCat.multisetDifferentialModality`
   (`PaperLib.CategoryTheory.Monoidal.GradedDifferentialModality`), together with non-degeneracy
   witnesses `0 ≠ 𝟙 (Bool : RelCat.{0})` and `derivingTrans (Bool : RelCat.{0}) ≠ 0`.
   We intentionally do not import `PaperLib.CategoryTheory.Monoidal.RelCat` because its monoidal
   unit `PUnit.{u + 1}` conflicts with `RelCatProdMonoidal`'s `ULift.{u, 0} PUnit` required by
   `RelCat.multisetDifferentialModality`. Basic relational membership and internal-hom helpers
   include `relHom_zero_rel`, `relHom_add_rel`, and `relIhom_obj_eq`. All added instances on
   `CategoryTheory.RelCat` are scoped to `Papers.arxiv_2410_22494`.
2. Thomas Powell's `x ↦ x ^ 3` counterexample (Section 2, Figure `fig:tom`): `powellCube`,
   `realCbrt`, `powellFigDerivation`, `powellDialecticaWitness`, `powellRevDiff`, `powellDialBwd`,
   and `powellDialBwd ≠ powellRevDiff`.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.SymmetricCategory
open scoped ZeroObject RelCatProdMonoidal

universe u

/-! ### 1. Extensionality helpers and `CMonEnriched RelCat` -/

/-- Extensionality for morphisms in `CategoryTheory.RelCat` by pair membership. -/
@[scoped ext] theorem relHom_ext {A B : RelCat.{u}} {f g : A ⟶ B}
    (h : ∀ a b, (a, b) ∈ f.rel ↔ (a, b) ∈ g.rel) : f = g :=
  RelCat.Hom.ext f g (Set.ext fun ⟨a, b⟩ => h a b)

/-- Membership characterization for identity morphisms in `CategoryTheory.RelCat`. -/
theorem relHom_id_rel {A : RelCat.{u}} (a b : @id (Type u) A) :
    (a, b) ∈ (𝟙 A : A ⟶ A).rel ↔ a = b :=
  RelCat.Hom.rel_id_apply₂ a b

/-- Membership characterization for composition in `CategoryTheory.RelCat`. -/
theorem relHom_comp_rel {A B C : RelCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (a : @id (Type u) A) (c : @id (Type u) C) :
    (a, c) ∈ (f ≫ g).rel ↔ ∃ b, (a, b) ∈ f.rel ∧ (b, c) ∈ g.rel :=
  RelCat.Hom.rel_comp_apply₂ f g a c

/-- Membership characterization for zero morphisms in `CategoryTheory.RelCat`. -/
theorem relHom_zero_rel {A B : RelCat.{u}} (a : @id (Type u) A) (b : @id (Type u) B) :
    (a, b) ∈ (0 : A ⟶ B).rel ↔ False := by
  simp

/-- Membership characterization for sums of morphisms in `CategoryTheory.RelCat`. -/
theorem relHom_add_rel {A B : RelCat.{u}} (f g : A ⟶ B)
    (a : @id (Type u) A) (b : @id (Type u) B) :
    (a, b) ∈ (f + g).rel ↔ (a, b) ∈ f.rel ∨ (a, b) ∈ g.rel := by
  simp

/-- Commutative-monoid enrichment of `CategoryTheory.RelCat`, reusing
`CategoryTheory.RelCat.instSemiadditiveCategory` so `AddCommMonoid` matches definitionally. -/
scoped instance instCMonEnrichedRelCat : CMonEnriched RelCat.{u} where
  homAdd X Y := SemiadditiveCategory.homAddCommMonoid X Y
  add_comp := SemiadditiveCategory.add_comp
  comp_add := SemiadditiveCategory.comp_add
  zero_comp := SemiadditiveCategory.zero_comp
  comp_zero := SemiadditiveCategory.comp_zero

/-! ### 2. Monoidal closed structure on `CategoryTheory.RelCat` -/

/-- Internal hom functor `A ⟶[RelCat] -` on `CategoryTheory.RelCat`, given by Cartesian product. -/
@[reducible, expose] def relIhomFunctor (A : RelCat.{u}) : RelCat.{u} ⥤ RelCat.{u} where
  obj B := @id (Type u) A × @id (Type u) B
  map f := .ofRel { pq | pq.1.1 = pq.2.1 ∧ (pq.1.2, pq.2.2) ∈ f.rel }
  map_id _ := RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ => by
    change (x₁ = x₂ ∧ (y₁, y₂) ∈ SetRel.id) ↔ (x₁, y₁) = (x₂, y₂)
    simp [Prod.ext_iff]
  map_comp f g := RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ => by
    change (x₁ = x₂ ∧ ∃ y', (y₁, y') ∈ f.rel ∧ (y', y₂) ∈ g.rel) ↔
      ∃ p : @id (Type u) A × _,
        (x₁ = p.1 ∧ (y₁, p.2) ∈ f.rel) ∧ (p.1 = x₂ ∧ (p.2, y₂) ∈ g.rel)
    exact ⟨fun ⟨hx, y', h1, h2⟩ => ⟨(x₁, y'), ⟨rfl, h1⟩, ⟨hx, h2⟩⟩,
      fun ⟨⟨_, _⟩, ⟨h1, hf⟩, ⟨h2, hg⟩⟩ => ⟨h1.trans h2, _, hf, hg⟩⟩

/-- Adjunction `tensorLeft A ⊣ relIhomFunctor A` witnessing `Closed A` in `RelCat`. -/
@[expose] def relClosedAdj (A : RelCat.{u}) : tensorLeft A ⊣ relIhomFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => .ofRel { p | ((p.2.1, p.1), p.2.2) ∈ f.rel }
          invFun := fun g => .ofRel { p | (p.1.2, (p.1.1, p.2)) ∈ g.rel }
          left_inv := fun _ => RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨_, _⟩, _⟩ => Iff.rfl
          right_inv := fun _ => RelCat.Hom.ext _ _ <|
            Set.ext fun ⟨_, ⟨(_ : @id (Type u) A), _⟩⟩ => Iff.rfl }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => RelCat.Hom.ext _ _ <|
        Set.ext fun ⟨⟨a, x'⟩, y⟩ => by
          change (∃ x : @id (Type u) X, (x', x) ∈ f.rel ∧ (x, (a, y)) ∈ g.rel) ↔
            ∃ p : @id (Type u) A × @id (Type u) X,
              (a = p.1 ∧ (x', p.2) ∈ f.rel) ∧ (p.2, (p.1, y)) ∈ g.rel
          exact ⟨fun ⟨x, hx, hg⟩ => ⟨(a, x), ⟨rfl, hx⟩, hg⟩,
            fun ⟨⟨a', x⟩, ⟨ha, hx⟩, hg⟩ => ⟨x, hx, ha ▸ hg⟩⟩
      homEquiv_naturality_right := fun {X Y Y'} f g => RelCat.Hom.ext _ _ <|
        Set.ext fun ⟨x, ⟨a, y'⟩⟩ => by
          change (∃ y : @id (Type u) Y, ((a, x), y) ∈ f.rel ∧ (y, y') ∈ g.rel) ↔
            ∃ p : @id (Type u) A × @id (Type u) Y,
              ((p.1, x), p.2) ∈ f.rel ∧ (p.1 = a ∧ (p.2, y') ∈ g.rel)
          exact ⟨fun ⟨y, hf, hg⟩ => ⟨(a, y), hf, rfl, hg⟩,
            fun ⟨⟨a', y⟩, hf, ha, hg⟩ => ⟨y, ha ▸ hf, hg⟩⟩ }

/-- Scoped `Closed A` instance on `CategoryTheory.RelCat` via `relIhomFunctor`. -/
@[instance_reducible]
scoped instance instClosedRelCat (A : RelCat.{u}) : Closed A :=
  ⟨relIhomFunctor A, relClosedAdj A⟩

/-- Scoped `MonoidalClosed` instance on `CategoryTheory.RelCat`. -/
@[instance_reducible]
scoped instance instMonoidalClosedRelCat : MonoidalClosed RelCat.{u} :=
  ⟨instClosedRelCat⟩

/-- Object formula for the internal hom in `RelCat`: `(A ⟶[RelCat] B) = A × B`. -/
theorem relIhom_obj_eq (A B : RelCat.{u}) :
    (A ⟶[RelCat.{u}] B) = ((@id (Type u) A × @id (Type u) B) : RelCat.{u}) := rfl

/-- Membership characterization for `(ihom A).map f` in `RelCat`. -/
@[scoped simp] theorem relIhom_map_rel {A B₁ B₂ : RelCat.{u}} (f : B₁ ⟶ B₂)
    (p : @id (Type u) A × @id (Type u) B₁) (q : @id (Type u) A × @id (Type u) B₂) :
    ((p : @id (Type u) (A ⟶[RelCat.{u}] B₁)), (q : @id (Type u) (A ⟶[RelCat.{u}] B₂))) ∈
        ((ihom A).map f).rel ↔
      p.1 = q.1 ∧ (p.2, q.2) ∈ f.rel := Iff.rfl

/-- Membership characterization for `MonoidalClosed.curry` in `RelCat`. -/
@[scoped simp] theorem relCat_curry_rel {A Y X : RelCat.{u}} (f : A ⊗ Y ⟶ X)
    (y : @id (Type u) Y) (ax : @id (Type u) A × @id (Type u) X) :
    (y, (ax : @id (Type u) (A ⟶[RelCat.{u}] X))) ∈ (MonoidalClosed.curry f).rel ↔
      ((ax.1, y), ax.2) ∈ f.rel := by
  have heq : MonoidalClosed.curry f = (relClosedAdj A).homEquiv Y X f := rfl
  have hmk : (relClosedAdj A).homEquiv Y X f =
      RelCat.Hom.ofRel { p : @id (Type u) Y × (@id (Type u) A × @id (Type u) X) |
        ((p.2.1, p.1), p.2.2) ∈ f.rel } := by
    unfold relClosedAdj
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [heq, hmk]
  rfl

/-- Membership characterization for `MonoidalClosed.uncurry` in `RelCat`. -/
@[scoped simp] theorem relCat_uncurry_rel {A Y X : RelCat.{u}} (g : Y ⟶ (A ⟶[RelCat.{u}] X))
    (ay : @id (Type u) A × @id (Type u) Y) (x : @id (Type u) X) :
    ((ay : @id (Type u) ((A ⊗ Y : RelCat.{u}))), x) ∈ (MonoidalClosed.uncurry g).rel ↔
      (ay.2, (ay.1, x)) ∈ g.rel := by
  have hsymm : ∀ h : Y ⟶ (relIhomFunctor A).obj X,
      ((relClosedAdj A).homEquiv Y X).symm h =
        RelCat.Hom.ofRel { p : (@id (Type u) A × @id (Type u) Y) × @id (Type u) X |
          (p.1.2, (p.1.1, p.2)) ∈ h.rel } := by
    intro h
    apply ((relClosedAdj A).homEquiv Y X).injective
    rw [Equiv.apply_symm_apply]
    have hmk : ∀ k : A ⊗ Y ⟶ X,
        (relClosedAdj A).homEquiv Y X k =
          RelCat.Hom.ofRel { p : @id (Type u) Y × (@id (Type u) A × @id (Type u) X) |
            ((p.2.1, p.1), p.2.2) ∈ k.rel } := by
      intro k
      unfold relClosedAdj
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    rw [hmk]
    exact RelCat.Hom.ext _ _ <| Set.ext fun ⟨_, ⟨(_ : @id (Type u) A), _⟩⟩ => Iff.rfl
  have huncurry : MonoidalClosed.uncurry g =
      ((relClosedAdj A).homEquiv Y X).symm (g : Y ⟶ (relIhomFunctor A).obj X) := rfl
  rw [huncurry, hsymm (g : Y ⟶ (relIhomFunctor A).obj X)]
  rfl

/-- Membership characterization for `(MonoidalClosed.pre v).app B` in `RelCat`. -/
@[scoped simp] theorem relCat_pre_app_rel {A' A B : RelCat.{u}} (v : A' ⟶ A)
    (p : @id (Type u) A × @id (Type u) B) (q : @id (Type u) A' × @id (Type u) B) :
    ((p : @id (Type u) (A ⟶[RelCat.{u}] B)), (q : @id (Type u) (A' ⟶[RelCat.{u}] B))) ∈
        ((MonoidalClosed.pre v).app B).rel ↔
      (q.1, p.1) ∈ v.rel ∧ p.2 = q.2 := by
  have h1 : ((p : @id (Type u) (A ⟶[RelCat.{u}] B)),
        (q : @id (Type u) (A' ⟶[RelCat.{u}] B))) ∈ ((MonoidalClosed.pre v).app B).rel ↔
      ((q.1, (p : @id (Type u) (A ⟶[RelCat.{u}] B))), q.2) ∈
        (MonoidalClosed.uncurry ((MonoidalClosed.pre v).app B)).rel :=
    (relCat_uncurry_rel ((MonoidalClosed.pre v).app B) (q.1, p) q.2).symm
  rw [h1, MonoidalClosed.uncurry_pre]
  have hev : ∀ (a : @id (Type u) A) (r : @id (Type u) A × @id (Type u) B) (b : @id (Type u) B),
      ((a, (r : @id (Type u) (A ⟶[RelCat.{u}] B))), b) ∈ ((ihom.ev A).app B).rel ↔
        r.1 = a ∧ r.2 = b := fun a r b => by
    have h := relCat_uncurry_rel (𝟙 (A ⟶[RelCat.{u}] B)) (a, r) b
    rw [MonoidalClosed.uncurry_id_eq_ev] at h
    change ((a, (r : @id (Type u) (A ⟶[RelCat.{u}] B))), b) ∈ ((ihom.ev A).app B).rel ↔
      (r, (a, b)) ∈ SetRel.id at h
    rw [h, SetRel.mem_id]
    exact Prod.ext_iff
  change (∃ m : @id (Type u) A × (@id (Type u) A × @id (Type u) B),
      ((q.1, m.1) ∈ v.rel ∧ p = m.2) ∧
        ((m.1, (m.2 : @id (Type u) (A ⟶[RelCat.{u}] B))), q.2) ∈ ((ihom.ev A).app B).rel) ↔
    (q.1, p.1) ∈ v.rel ∧ p.2 = q.2
  exact ⟨by rintro ⟨⟨a, r⟩, ⟨hv, hrp⟩, hevr⟩; subst hrp
            rw [hev] at hevr; exact ⟨hevr.1 ▸ hv, hevr.2⟩,
    fun ⟨hv, hb⟩ => ⟨(p.1, p), ⟨hv, rfl⟩, (hev p.1 p q.2).mpr ⟨rfl, hb⟩⟩⟩

/-! ### 3. Zero object, binary biproducts, and finite biproducts in `RelCat` -/

scoped instance instHasZeroObjectRelCat : HasZeroObject RelCat.{u} :=
  let Z : RelCat.{u} := PEmpty.{u + 1}
  ⟨Z,
    { unique_to := fun _ => ⟨⟨0⟩, fun _ => relHom_ext fun a _ => PEmpty.elim a⟩
      unique_from := fun _ => ⟨⟨0⟩, fun _ => relHom_ext fun _ b => PEmpty.elim b⟩ }⟩

/-- Any chosen zero object of `CategoryTheory.RelCat` has an empty carrier. -/
theorem isEmpty_zero_relCat : IsEmpty (@id (Type u) (0 : RelCat.{u})) :=
  ⟨fun x =>
    have h : (𝟙 (0 : RelCat.{u}) : (0 : RelCat.{u}) ⟶ 0) = 0 :=
      (Limits.isZero_zero RelCat.{u}).eq_of_src _ _
    (relHom_zero_rel x x).mp ((congrArg (fun f : (0 : RelCat.{u}) ⟶ 0 => (x, x) ∈ f.rel) h) ▸ rfl)⟩

/-- Concrete binary biproduct carrier `@id (Type u) A ⊕ @id (Type u) B` in `RelCat`. -/
@[reducible, expose] def relSum (A B : RelCat.{u}) : RelCat.{u} :=
  @id (Type u) A ⊕ @id (Type u) B

/-- Concrete first projection `relSum A B ⟶ A`. -/
@[expose] def relFst (A B : RelCat.{u}) : relSum A B ⟶ A :=
  .ofRel { pa | pa.1 = Sum.inl pa.2 }

/-- Concrete second projection `relSum A B ⟶ B`. -/
@[expose] def relSnd (A B : RelCat.{u}) : relSum A B ⟶ B :=
  .ofRel { pb | pb.1 = Sum.inr pb.2 }

/-- Concrete first inclusion `A ⟶ relSum A B`. -/
@[expose] def relInl (A B : RelCat.{u}) : A ⟶ relSum A B :=
  .ofRel { ap | ap.2 = Sum.inl ap.1 }

/-- Concrete second inclusion `B ⟶ relSum A B`. -/
@[expose] def relInr (A B : RelCat.{u}) : B ⟶ relSum A B :=
  .ofRel { bp | bp.2 = Sum.inr bp.1 }

/-- Concrete biproduct map `relSum A B ⟶ relSum A' B'`. -/
@[expose] def relSumMap {A A' B B' : RelCat.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    relSum A B ⟶ relSum A' B' :=
  .ofRel { pq | match pq.1, pq.2 with
    | Sum.inl a, Sum.inl a' => (a, a') ∈ f.rel
    | Sum.inr b, Sum.inr b' => (b, b') ∈ g.rel
    | _, _ => False }

/-- Concrete pairing `X ⟶ relSum A B` of `f : X ⟶ A` and `g : X ⟶ B`. -/
@[expose] def relSumLift {X A B : RelCat.{u}} (f : X ⟶ A) (g : X ⟶ B) : X ⟶ relSum A B :=
  .ofRel { xp | Sum.elim (fun a => (xp.1, a) ∈ f.rel) (fun b => (xp.1, b) ∈ g.rel) xp.2 }

private lemma mem_relFst {A B : RelCat.{u}} (p : @id (Type u) (relSum A B)) (a : @id (Type u) A) :
    (p, a) ∈ (relFst A B).rel ↔ p = Sum.inl a := Iff.rfl

private lemma mem_relSnd {A B : RelCat.{u}} (p : @id (Type u) (relSum A B)) (b : @id (Type u) B) :
    (p, b) ∈ (relSnd A B).rel ↔ p = Sum.inr b := Iff.rfl

private lemma mem_relInl {A B : RelCat.{u}} (a : @id (Type u) A) (p : @id (Type u) (relSum A B)) :
    (a, p) ∈ (relInl A B).rel ↔ p = Sum.inl a := Iff.rfl

private lemma mem_relInr {A B : RelCat.{u}} (b : @id (Type u) B) (p : @id (Type u) (relSum A B)) :
    (b, p) ∈ (relInr A B).rel ↔ p = Sum.inr b := Iff.rfl

private theorem relInl_comp_relFst (A B : RelCat.{u}) : relInl A B ≫ relFst A B = 𝟙 A :=
  relHom_ext fun a _ =>
    ⟨fun ⟨_, h1, h2⟩ => Sum.inl.inj (((mem_relInl _ _).mp h1).symm.trans ((mem_relFst _ _).mp h2)),
     fun h => ⟨Sum.inl a, rfl, congrArg _ h⟩⟩

private theorem relInl_comp_relSnd (A B : RelCat.{u}) : relInl A B ≫ relSnd A B = 0 :=
  relHom_ext fun _ _ =>
    ⟨fun ⟨_, h1, h2⟩ => (nomatch ((mem_relInl _ _).mp h1).symm.trans ((mem_relSnd _ _).mp h2)),
     False.elim⟩

private theorem relInr_comp_relFst (A B : RelCat.{u}) : relInr A B ≫ relFst A B = 0 :=
  relHom_ext fun _ _ =>
    ⟨fun ⟨_, h1, h2⟩ => (nomatch ((mem_relInr _ _).mp h1).symm.trans ((mem_relFst _ _).mp h2)),
     False.elim⟩

private theorem relInr_comp_relSnd (A B : RelCat.{u}) : relInr A B ≫ relSnd A B = 𝟙 B :=
  relHom_ext fun b _ =>
    ⟨fun ⟨_, h1, h2⟩ => Sum.inr.inj (((mem_relInr _ _).mp h1).symm.trans ((mem_relSnd _ _).mp h2)),
     fun h => ⟨Sum.inr b, rfl, congrArg _ h⟩⟩

private def relBinaryBicone (A B : RelCat.{u}) : BinaryBicone A B :=
  { pt := relSum A B, fst := relFst A B, snd := relSnd A B, inl := relInl A B, inr := relInr A B
    inl_fst := relInl_comp_relFst A B, inl_snd := relInl_comp_relSnd A B
    inr_fst := relInr_comp_relFst A B, inr_snd := relInr_comp_relSnd A B }

private def relBinaryBiconeIsBilimit (A B : RelCat.{u}) : (relBinaryBicone A B).IsBilimit where
  isLimit := BinaryFan.IsLimit.mk _ (fun f g => relSumLift f g)
    (fun _ _ => relHom_ext fun _ a =>
      ⟨by rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relFst _ _).mp h2; exact h1,
       fun h => ⟨Sum.inl a, h, (mem_relFst _ _).mpr rfl⟩⟩)
    (fun _ _ => relHom_ext fun _ b =>
      ⟨by rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relSnd _ _).mp h2; exact h1,
       fun h => ⟨Sum.inr b, h, (mem_relSnd _ _).mpr rfl⟩⟩)
    (fun _ _ _ hm₁ hm₂ => relHom_ext fun x p => by
      cases p with
      | inl a =>
        have h := iff_of_eq (congrArg (fun k : _ ⟶ A => (x, a) ∈ k.rel) hm₁)
        exact ⟨fun hm => h.mp ⟨Sum.inl a, hm, (mem_relFst _ _).mpr rfl⟩,
          fun hf => by
            rcases h.mpr hf with ⟨_, hq, hfst⟩
            obtain rfl := (mem_relFst _ _).mp hfst; exact hq⟩
      | inr b =>
        have h := iff_of_eq (congrArg (fun k : _ ⟶ B => (x, b) ∈ k.rel) hm₂)
        exact ⟨fun hm => h.mp ⟨Sum.inr b, hm, (mem_relSnd _ _).mpr rfl⟩,
          fun hg => by
            rcases h.mpr hg with ⟨_, hq, hsnd⟩
            obtain rfl := (mem_relSnd _ _).mp hsnd; exact hq⟩)
  isColimit := BinaryCofan.IsColimit.mk _
    (fun f g => .ofRel { py |
      Sum.elim (fun a => (a, py.2) ∈ f.rel) (fun b => (b, py.2) ∈ g.rel) py.1 })
    (fun _ _ => relHom_ext fun a _ =>
      ⟨by rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relInl _ _).mp h1; exact h2,
       fun h => ⟨Sum.inl a, (mem_relInl _ _).mpr rfl, h⟩⟩)
    (fun _ _ => relHom_ext fun b _ =>
      ⟨by rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relInr _ _).mp h1; exact h2,
       fun h => ⟨Sum.inr b, (mem_relInr _ _).mpr rfl, h⟩⟩)
    (fun _ _ _ hm₁ hm₂ => relHom_ext fun p y => by
      cases p with
      | inl a =>
        have h := iff_of_eq (congrArg (fun k : A ⟶ _ => (a, y) ∈ k.rel) hm₁)
        exact ⟨fun hm => h.mp ⟨Sum.inl a, (mem_relInl _ _).mpr rfl, hm⟩,
          fun hf => by
            rcases h.mpr hf with ⟨_, hinl, hq⟩
            obtain rfl := (mem_relInl _ _).mp hinl; exact hq⟩
      | inr b =>
        have h := iff_of_eq (congrArg (fun k : B ⟶ _ => (b, y) ∈ k.rel) hm₂)
        exact ⟨fun hm => h.mp ⟨Sum.inr b, (mem_relInr _ _).mpr rfl, hm⟩,
          fun hg => by
            rcases h.mpr hg with ⟨_, hinr, hq⟩
            obtain rfl := (mem_relInr _ _).mp hinr; exact hq⟩)

scoped instance instHasBinaryBiproductsRelCat : HasBinaryBiproducts RelCat.{u} where
  has_binary_biproduct A B := ⟨⟨relBinaryBicone A B, relBinaryBiconeIsBilimit A B⟩⟩

/-- Canonical isomorphism `A ⊞ B ≅ relSum A B` in `RelCat`. -/
def relBiprodIso (A B : RelCat.{u}) : A ⊞ B ≅ relSum A B :=
  (BinaryBiproduct.isBilimit A B).isLimit.conePointUniqueUpToIso
    (relBinaryBiconeIsBilimit A B).isLimit

private theorem relBiprodIso_inv_fst (A B : RelCat.{u}) :
    (relBiprodIso A B).inv ≫ biprod.fst = relFst A B :=
  (BinaryBiproduct.isBilimit A B).isLimit.conePointUniqueUpToIso_inv_comp
    (relBinaryBiconeIsBilimit A B).isLimit ⟨WalkingPair.left⟩

private theorem relBiprodIso_inv_snd (A B : RelCat.{u}) :
    (relBiprodIso A B).inv ≫ biprod.snd = relSnd A B :=
  (BinaryBiproduct.isBilimit A B).isLimit.conePointUniqueUpToIso_inv_comp
    (relBinaryBiconeIsBilimit A B).isLimit ⟨WalkingPair.right⟩

private theorem relInl_comp_relBiprodIso_inv (A B : RelCat.{u}) :
    relInl A B ≫ (relBiprodIso A B).inv = biprod.inl := by
  apply biprod.hom_ext
  · rw [Category.assoc, relBiprodIso_inv_fst, biprod.inl_fst, relInl_comp_relFst]
  · rw [Category.assoc, relBiprodIso_inv_snd, biprod.inl_snd, relInl_comp_relSnd]

private theorem relInr_comp_relBiprodIso_inv (A B : RelCat.{u}) :
    relInr A B ≫ (relBiprodIso A B).inv = biprod.inr := by
  apply biprod.hom_ext
  · rw [Category.assoc, relBiprodIso_inv_fst, biprod.inr_fst, relInr_comp_relFst]
  · rw [Category.assoc, relBiprodIso_inv_snd, biprod.inr_snd, relInr_comp_relSnd]

private theorem relSumMap_comp_relBiprodIso_inv {A A' B B' : RelCat.{u}}
    (f : A ⟶ A') (g : B ⟶ B') :
    relSumMap f g ≫ (relBiprodIso A' B').inv = (relBiprodIso A B).inv ≫ biprod.map f g := by
  apply biprod.hom_ext
  · rw [Category.assoc, relBiprodIso_inv_fst, Category.assoc, biprod.map_fst,
      ← Category.assoc, relBiprodIso_inv_fst]
    refine relHom_ext fun p a' => ?_
    cases p with
    | inl a =>
      refine ⟨?_, ?_⟩
      · rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relFst _ _).mp h2; exact ⟨a, rfl, h1⟩
      · rintro ⟨_, h1, h2⟩; obtain rfl := Sum.inl.inj ((mem_relFst _ _).mp h1)
        exact ⟨Sum.inl a', h2, (mem_relFst _ _).mpr rfl⟩
    | inr _ =>
      refine ⟨?_, ?_⟩
      · rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relFst _ _).mp h2; exact False.elim h1
      · rintro ⟨_, h1, _⟩; exact nomatch (mem_relFst _ _).mp h1
  · rw [Category.assoc, relBiprodIso_inv_snd, Category.assoc, biprod.map_snd,
      ← Category.assoc, relBiprodIso_inv_snd]
    refine relHom_ext fun p b' => ?_
    cases p with
    | inl _ =>
      refine ⟨?_, ?_⟩
      · rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relSnd _ _).mp h2; exact False.elim h1
      · rintro ⟨_, h1, _⟩; exact nomatch (mem_relSnd _ _).mp h1
    | inr b =>
      refine ⟨?_, ?_⟩
      · rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relSnd _ _).mp h2; exact ⟨b, rfl, h1⟩
      · rintro ⟨_, h1, h2⟩; obtain rfl := Sum.inr.inj ((mem_relSnd _ _).mp h1)
        exact ⟨Sum.inr b', h2, (mem_relSnd _ _).mpr rfl⟩

private theorem relSumLift_comp_relBiprodIso_inv {X A B : RelCat.{u}}
    (f : X ⟶ A) (g : X ⟶ B) :
    relSumLift f g ≫ (relBiprodIso A B).inv = biprod.lift f g := by
  apply biprod.hom_ext
  · rw [Category.assoc, relBiprodIso_inv_fst, biprod.lift_fst]
    exact relHom_ext fun _ a =>
      ⟨by rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relFst _ _).mp h2; exact h1,
       fun h => ⟨Sum.inl a, h, (mem_relFst _ _).mpr rfl⟩⟩
  · rw [Category.assoc, relBiprodIso_inv_snd, biprod.lift_snd]
    exact relHom_ext fun _ b =>
      ⟨by rintro ⟨_, h1, h2⟩; obtain rfl := (mem_relSnd _ _).mp h2; exact h1,
       fun h => ⟨Sum.inr b, h, (mem_relSnd _ _).mpr rfl⟩⟩

private def relBicone {J : Type} (f : J → RelCat.{u}) : Bicone f where
  pt := Σ j : J, @id (Type u) (f j)
  π j := .ofRel { pa | pa.1 = ⟨j, pa.2⟩ }
  ι j := .ofRel { ap | ap.2 = ⟨j, ap.1⟩ }
  ι_π j k := by
    classical
    split_ifs with h
    · subst h; refine relHom_ext fun a b => ?_; rw [eqToHom_refl]
      refine ⟨fun ⟨p, h1, h2⟩ => ?_, fun h => ?_⟩
      · change p = ⟨j, a⟩ at h1; change p = ⟨j, b⟩ at h2
        have heq := (Sigma.mk.inj_iff.mp (h1.symm.trans h2)).2
        exact (relHom_id_rel a b).mpr (eq_of_heq heq)
      · rw [relHom_id_rel] at h; subst h
        exact ⟨(Sigma.mk j a : Σ i : J, @id (Type u) (f i)), rfl, rfl⟩
    · exact relHom_ext fun _ _ =>
        ⟨fun ⟨p, h1, h2⟩ => by
           change p = ⟨j, _⟩ at h1; change p = ⟨k, _⟩ at h2
           exact h (congrArg Sigma.fst (h1.symm.trans h2)),
         False.elim⟩

private def relBiconeIsBilimit {J : Type} (f : J → RelCat.{u}) : (relBicone f).IsBilimit where
  isLimit :=
    { lift := fun s => .ofRel { xp | (xp.1, xp.2.2) ∈ (s.π.app ⟨xp.2.1⟩).rel }
      fac := fun s ⟨j⟩ => relHom_ext fun _ a =>
        ⟨by rintro ⟨p, h1, h2⟩
            change p = ⟨j, a⟩ at h2; subst h2; exact h1,
         fun h => ⟨(Sigma.mk j a : Σ i : J, @id (Type u) (f i)), h, rfl⟩⟩
      uniq := fun s _ hm => relHom_ext fun x ⟨j, a⟩ => by
        have h := iff_of_eq (congrArg (fun k : s.pt ⟶ f j => (x, a) ∈ k.rel) (hm ⟨j⟩))
        exact ⟨fun h1 => h.mp ⟨(Sigma.mk j a : Σ i : J, @id (Type u) (f i)), h1, rfl⟩,
          fun h2 => by
            rcases h.mpr h2 with ⟨p, hp, hpi⟩
            change p = ⟨j, a⟩ at hpi; subst hpi; exact hp⟩ }
  isColimit :=
    { desc := fun s => .ofRel { py | (py.1.2, py.2) ∈ (s.ι.app ⟨py.1.1⟩).rel }
      fac := fun s ⟨j⟩ => relHom_ext fun a _ =>
        ⟨by rintro ⟨p, h1, h2⟩
            change p = ⟨j, a⟩ at h1; subst h1; exact h2,
         fun h => ⟨(Sigma.mk j a : Σ i : J, @id (Type u) (f i)), rfl, h⟩⟩
      uniq := fun s _ hm => relHom_ext fun ⟨j, a⟩ y => by
        have h := iff_of_eq (congrArg (fun k : f j ⟶ s.pt => (a, y) ∈ k.rel) (hm ⟨j⟩))
        exact ⟨fun h1 => h.mp ⟨(Sigma.mk j a : Σ i : J, @id (Type u) (f i)), rfl, h1⟩,
          fun h2 => by
            rcases h.mpr h2 with ⟨p, hiota, hp⟩
            change p = ⟨j, a⟩ at hiota; subst hiota; exact hp⟩ }

scoped instance instHasFiniteBiproductsRelCat : HasFiniteBiproducts RelCat.{u} where
  out _ := { has_biproduct := fun f => ⟨⟨relBicone f, relBiconeIsBilimit f⟩⟩ }

/-! ### 4. Multiset sum helpers, Seely isomorphisms, and co-operations on `RelCat` -/

private theorem multiset_bind_singleton_eq {α : Type u} (m : Multiset α) :
    (m.bind fun a => ({a} : Multiset α)) = m := by
  induction m using Multiset.induction_on <;> simp [*]

private def relSumLeft {α β : Type u} (m : Multiset (α ⊕ β)) : Multiset α :=
  m.bind (Sum.elim (fun a => {a}) (fun _ => 0))

private def relSumRight {α β : Type u} (m : Multiset (α ⊕ β)) : Multiset β :=
  m.bind (Sum.elim (fun _ => 0) (fun b => {b}))

private theorem relSumLeft_map_inl_add_inr {α β : Type u} (m₁ : Multiset α) (m₂ : Multiset β) :
    relSumLeft (m₁.map Sum.inl + m₂.map Sum.inr) = m₁ := by
  simp [relSumLeft, Multiset.bind_map, multiset_bind_singleton_eq]

private theorem relSumRight_map_inl_add_inr {α β : Type u} (m₁ : Multiset α) (m₂ : Multiset β) :
    relSumRight (m₁.map Sum.inl + m₂.map Sum.inr) = m₂ := by
  simp [relSumRight, Multiset.bind_map, multiset_bind_singleton_eq]

private theorem relSum_decomp {α β : Type u} (m : Multiset (α ⊕ β)) :
    (relSumLeft m).map Sum.inl + (relSumRight m).map Sum.inr = m := by
  induction m using Multiset.induction_on with
  | empty => simp [relSumLeft, relSumRight]
  | @cons x m' ih =>
    cases x with
    | inl a =>
      simp only [relSumLeft, relSumRight, Multiset.cons_bind, Sum.elim_inl,
        Multiset.singleton_add, Multiset.zero_add, Multiset.map_cons, Multiset.cons_add]
      exact congrArg (Sum.inl a ::ₘ ·) ih
    | inr b =>
      simp only [relSumLeft, relSumRight, Multiset.cons_bind, Sum.elim_inr,
        Multiset.zero_add, Multiset.singleton_add, Multiset.map_cons, Multiset.add_cons]
      exact congrArg (Sum.inr b ::ₘ ·) ih

private theorem relSum_decomp_inj {α β : Type u} {m₁ m₁' : Multiset α} {m₂ m₂' : Multiset β}
    (h : m₁.map Sum.inl + m₂.map Sum.inr = m₁'.map Sum.inl + m₂'.map Sum.inr) :
    m₁ = m₁' ∧ m₂ = m₂' :=
  ⟨by simpa [relSumLeft_map_inl_add_inr] using congrArg relSumLeft h,
   by simpa [relSumRight_map_inl_add_inr] using congrArg relSumRight h⟩

private theorem multiset_rel_sum_inl_left {α α' β' : Type u} {r : α → α' → Prop} :
    ∀ {m : Multiset α} {n : Multiset (α' ⊕ β')},
      Multiset.Rel (fun a x => match x with | Sum.inl a' => r a a' | Sum.inr _ => False) m n ↔
        ∃ m' : Multiset α', n = m'.map Sum.inl ∧ Multiset.Rel r m m'
  | m, n => by
    induction m using Multiset.induction_on generalizing n with
    | empty =>
      rw [Multiset.rel_zero_left]
      exact ⟨fun h => ⟨0, by simp [h], Multiset.Rel.zero⟩,
        by rintro ⟨m', rfl, hm'⟩; rw [Multiset.rel_zero_left.mp hm']; simp⟩
    | @cons a m ih =>
      rw [Multiset.rel_cons_left]
      constructor
      · rintro ⟨x, n', hx, hn', rfl⟩
        cases x with
        | inl a' =>
          rcases (ih (n := n')).mp hn' with ⟨m', rfl, hm'⟩
          exact ⟨a' ::ₘ m', by simp, .cons hx hm'⟩
        | inr _ => exact False.elim hx
      · rintro ⟨m', rfl, hrel⟩
        rcases Multiset.rel_cons_left.mp hrel with ⟨a', m'', ha, hm'', rfl⟩
        exact ⟨Sum.inl a', m''.map Sum.inl, ha, (ih (n := m''.map Sum.inl)).mpr ⟨m'', rfl, hm''⟩,
          by simp⟩

private theorem multiset_rel_sum_inr_left {β α' β' : Type u} {s : β → β' → Prop} :
    ∀ {m : Multiset β} {n : Multiset (α' ⊕ β')},
      Multiset.Rel (fun b x => match x with | Sum.inl _ => False | Sum.inr b' => s b b') m n ↔
        ∃ m' : Multiset β', n = m'.map Sum.inr ∧ Multiset.Rel s m m'
  | m, n => by
    induction m using Multiset.induction_on generalizing n with
    | empty =>
      rw [Multiset.rel_zero_left]
      exact ⟨fun h => ⟨0, by simp [h], Multiset.Rel.zero⟩,
        by rintro ⟨m', rfl, hm'⟩; rw [Multiset.rel_zero_left.mp hm']; simp⟩
    | @cons b m ih =>
      rw [Multiset.rel_cons_left]
      constructor
      · rintro ⟨x, n', hx, hn', rfl⟩
        cases x with
        | inl _ => exact False.elim hx
        | inr b' =>
          rcases (ih (n := n')).mp hn' with ⟨m', rfl, hm'⟩
          exact ⟨b' ::ₘ m', by simp, .cons hx hm'⟩
      · rintro ⟨m', rfl, hrel⟩
        rcases Multiset.rel_cons_left.mp hrel with ⟨b', m'', hb, hm'', rfl⟩
        exact ⟨Sum.inr b', m''.map Sum.inr, hb, (ih (n := m''.map Sum.inr)).mpr ⟨m'', rfl, hm''⟩,
          by simp⟩

/-- Concrete binary Seely isomorphism `!A ⊗ !B ≅ !(relSum A B)` on `RelCat`. -/
@[expose] def relSeelySumIso (A B : RelCat.{u}) :
    RelCat.multisetDifferentialModality.{u}.F.obj A ⊗
        RelCat.multisetDifferentialModality.{u}.F.obj B ≅
      RelCat.multisetDifferentialModality.{u}.F.obj (relSum A B) where
  hom := .ofRel { pm |
    (show Multiset (@id (Type u) A ⊕ @id (Type u) B) from pm.2) =
      (show Multiset (@id (Type u) A) from pm.1.1).map Sum.inl +
        (show Multiset (@id (Type u) B) from pm.1.2).map Sum.inr }
  inv := .ofRel { mp |
    (show Multiset (@id (Type u) A ⊕ @id (Type u) B) from mp.1) =
      (show Multiset (@id (Type u) A) from mp.2.1).map Sum.inl +
        (show Multiset (@id (Type u) B) from mp.2.2).map Sum.inr }
  hom_inv_id := RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(m₁ : Multiset (@id (Type u) A)), (m₂ : Multiset (@id (Type u) B))⟩,
       ⟨(q₁ : Multiset (@id (Type u) A)), (q₂ : Multiset (@id (Type u) B))⟩⟩ => by
    change (∃ n : Multiset (@id (Type u) A ⊕ @id (Type u) B),
        n = m₁.map Sum.inl + m₂.map Sum.inr ∧ n = q₁.map Sum.inl + q₂.map Sum.inr) ↔
      (m₁, m₂) = (q₁, q₂)
    exact ⟨fun ⟨_, h1, h2⟩ => by
        rcases relSum_decomp_inj (h1.symm.trans h2) with ⟨rfl, rfl⟩; rfl,
      fun h => by cases h; exact ⟨m₁.map Sum.inl + m₂.map Sum.inr, rfl, rfl⟩⟩
  inv_hom_id := RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨(m : Multiset (@id (Type u) A ⊕ @id (Type u) B)),
       (n : Multiset (@id (Type u) A ⊕ @id (Type u) B))⟩ => by
    change (∃ p : Multiset (@id (Type u) A) × Multiset (@id (Type u) B),
        m = p.1.map Sum.inl + p.2.map Sum.inr ∧ n = p.1.map Sum.inl + p.2.map Sum.inr) ↔
      m = n
    exact ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm,
      fun h => by subst h; exact ⟨(relSumLeft m, relSumRight m),
        (relSum_decomp m).symm, (relSum_decomp m).symm⟩⟩

/-- Binary Seely isomorphism `!A ⊗ !B ≅ !(A ⊞ B)` on `RelCat`. -/
def relSeelyIso (A B : RelCat.{u}) :
    RelCat.multisetDifferentialModality.{u}.F.obj A ⊗
        RelCat.multisetDifferentialModality.{u}.F.obj B ≅
      RelCat.multisetDifferentialModality.{u}.F.obj (A ⊞ B) :=
  relSeelySumIso A B ≪≫
    RelCat.multisetDifferentialModality.{u}.F.mapIso (relBiprodIso A B).symm

private lemma relSeelyIso_hom (A B : RelCat.{u}) :
    (relSeelyIso A B).hom =
      (relSeelySumIso A B).hom ≫
        RelCat.multisetDifferentialModality.{u}.F.map (relBiprodIso A B).inv :=
  rfl

/-- Nullary Seely isomorphism `𝟙_ RelCat ≅ !0` on `RelCat`. -/
@[expose] def relSeelyUnit :
    𝟙_ RelCat.{u} ≅ RelCat.multisetDifferentialModality.{u}.F.obj (0 : RelCat.{u}) where
  hom := .ofRel { pm | (show Multiset (@id (Type u) (0 : RelCat.{u})) from pm.2) = 0 }
  inv := .ofRel { mp | (show Multiset (@id (Type u) (0 : RelCat.{u})) from mp.1) = 0 }
  hom_inv_id := RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ =>
    ⟨fun _ => rfl, fun _ => ⟨(0 : Multiset (@id (Type u) (0 : RelCat.{u}))), rfl, rfl⟩⟩
  inv_hom_id := RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨(m : Multiset (@id (Type u) (0 : RelCat.{u}))),
       (n : Multiset (@id (Type u) (0 : RelCat.{u})))⟩ => by
    have hm : m = 0 := Multiset.eq_zero_of_forall_notMem fun x _ => isEmpty_zero_relCat.false x
    have hn : n = 0 := Multiset.eq_zero_of_forall_notMem fun x _ => isEmpty_zero_relCat.false x
    change (∃ u : ULift.{u, 0} PUnit, m = 0 ∧ n = 0) ↔ (m, n) ∈ SetRel.id
    rw [hm, hn, SetRel.mem_id]
    exact ⟨fun _ => rfl, fun _ => ⟨ULift.up PUnit.unit, rfl, rfl⟩⟩

/-- Cocontraction `!A ⊗ !A ⟶ !A` in `RelCat`. -/
@[expose] def relCoctr (A : RelCat.{u}) :
    RelCat.multisetDifferentialModality.{u}.F.obj A ⊗
        RelCat.multisetDifferentialModality.{u}.F.obj A ⟶
      RelCat.multisetDifferentialModality.{u}.F.obj A :=
  .ofRel { pm |
    (show Multiset (@id (Type u) A) from pm.2) =
      (show Multiset (@id (Type u) A) from pm.1.1) +
        (show Multiset (@id (Type u) A) from pm.1.2) }

/-- Coweakening `𝟙_ RelCat ⟶ !A` in `RelCat`. -/
@[expose] def relCowkn (A : RelCat.{u}) :
    𝟙_ RelCat.{u} ⟶ RelCat.multisetDifferentialModality.{u}.F.obj A :=
  .ofRel { pm | (show Multiset (@id (Type u) A) from pm.2) = 0 }

/-- Codereliction `A ⟶ !A` in `RelCat`. -/
@[expose] def relCoder (A : RelCat.{u}) :
    A ⟶ RelCat.multisetDifferentialModality.{u}.F.obj A :=
  .ofRel { am | (show Multiset (@id (Type u) A) from am.2) = {(show @id (Type u) A from am.1)} }

/-- The $\star$-autonomous transpose bijection `χ : (D ⊗ E ⟶ F) ≃ (D ⟶ (F⊥ ⟶[RelCat] E⊥))`. -/
@[expose] def relChi {D E F : RelCat.{u}} :
    (D ⊗ E ⟶ F) ≃
      (D ⟶ (RelCat.unopFunctor.obj (.op F) ⟶[RelCat.{u}] RelCat.unopFunctor.obj (.op E))) where
  toFun f := .ofRel { p |
    ((p.1, (show @id (Type u) F × @id (Type u) E from p.2).2),
     (show @id (Type u) F × @id (Type u) E from p.2).1) ∈ f.rel }
  invFun g := .ofRel { p |
    (p.1.1, (show @id (Type u) (RelCat.unopFunctor.obj (.op F) ⟶[RelCat.{u}]
      RelCat.unopFunctor.obj (.op E)) from (p.2, p.1.2))) ∈ g.rel }
  left_inv _ := RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨_, _⟩, _⟩ => Iff.rfl
  right_inv _ := RelCat.Hom.ext _ _ <|
    Set.ext fun ⟨_, ⟨(_ : @id (Type u) F), (_ : @id (Type u) E)⟩⟩ => Iff.rfl

private lemma relDeriving_eq (A : RelCat.{u}) :
    (relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫ relCoctr A =
      .ofRel { p |
        (show Multiset (@id (Type u) A) from p.2) =
          (show @id (Type u) A from p.1.1) ::ₘ (show Multiset (@id (Type u) A) from p.1.2) } := by
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(a : @id (Type u) A), (m : Multiset (@id (Type u) A))⟩,
       (m' : Multiset (@id (Type u) A))⟩ => ?_
  change (∃ q : Multiset (@id (Type u) A) × Multiset (@id (Type u) A),
      (q.1 = ({a} : Multiset (@id (Type u) A)) ∧ m = q.2) ∧ m' = q.1 + q.2) ↔
    m' = a ::ₘ m
  exact ⟨fun ⟨⟨_, _⟩, ⟨h1, h2⟩, hm'⟩ => by subst h1 h2 hm'; simp,
    fun hm' => ⟨({a}, m), ⟨rfl, rfl⟩, by subst hm'; simp⟩⟩

private theorem relDeriving_natural {A B : RelCat.{u}} (f : A ⟶ B) :
    (f ⊗ₘ RelCat.multisetDifferentialModality.{u}.F.map f) ≫
        (relCoder B ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj B)) ≫ relCoctr B =
      ((relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫ relCoctr A) ≫
        RelCat.multisetDifferentialModality.{u}.F.map f := by
  rw [relDeriving_eq B, relDeriving_eq A]
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(a : @id (Type u) A), (m : Multiset (@id (Type u) A))⟩,
       (n : Multiset (@id (Type u) B))⟩ => ?_
  change (∃ p : @id (Type u) B × Multiset (@id (Type u) B),
      ((a, p.1) ∈ f.rel ∧ Multiset.Rel (fun x y => (x, y) ∈ f.rel) m p.2) ∧ n = p.1 ::ₘ p.2) ↔
    ∃ m' : Multiset (@id (Type u) A),
      m' = a ::ₘ m ∧ Multiset.Rel (fun x y => (x, y) ∈ f.rel) m' n
  constructor
  · rintro ⟨⟨b, n'⟩, ⟨hab, hm⟩, rfl⟩
    exact ⟨a ::ₘ m, rfl, .cons hab hm⟩
  · rintro ⟨_, rfl, hrel⟩
    rcases Multiset.rel_cons_left.mp hrel with ⟨b, n', hab, hm, rfl⟩
    exact ⟨(b, n'), ⟨hab, hm⟩, rfl⟩

private lemma mem_relSumMap_inl {A A' B B' : RelCat.{u}} (f : A ⟶ A') (g : B ⟶ B')
    (a : @id (Type u) A) (x : @id (Type u) A' ⊕ @id (Type u) B') :
    ((Sum.inl a, x) ∈ (relSumMap f g).rel) ↔
      match x with | Sum.inl a' => (a, a') ∈ f.rel | Sum.inr _ => False := by
  cases x <;> rfl

private lemma mem_relSumMap_inr {A A' B B' : RelCat.{u}} (f : A ⟶ A') (g : B ⟶ B')
    (b : @id (Type u) B) (x : @id (Type u) A' ⊕ @id (Type u) B') :
    ((Sum.inr b, x) ∈ (relSumMap f g).rel) ↔
      match x with | Sum.inl _ => False | Sum.inr b' => (b, b') ∈ g.rel := by
  cases x <;> rfl

private theorem relSeelySumIso_natural {A A' B B' : RelCat.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    (RelCat.multisetDifferentialModality.{u}.F.map f ⊗ₘ
        RelCat.multisetDifferentialModality.{u}.F.map g) ≫ (relSeelySumIso A' B').hom =
      (relSeelySumIso A B).hom ≫
        RelCat.multisetDifferentialModality.{u}.F.map (relSumMap f g) := by
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(m₁ : Multiset (@id (Type u) A)), (m₂ : Multiset (@id (Type u) B))⟩,
       (n : Multiset (@id (Type u) A' ⊕ @id (Type u) B'))⟩ => ?_
  change (∃ q : Multiset (@id (Type u) A') × Multiset (@id (Type u) B'),
      (Multiset.Rel (fun x y => (x, y) ∈ f.rel) m₁ q.1 ∧
        Multiset.Rel (fun x y => (x, y) ∈ g.rel) m₂ q.2) ∧
        n = q.1.map Sum.inl + q.2.map Sum.inr) ↔
    ∃ k : Multiset (@id (Type u) A ⊕ @id (Type u) B),
      k = m₁.map Sum.inl + m₂.map Sum.inr ∧
        Multiset.Rel (fun x y => (x, y) ∈ (relSumMap f g).rel) k n
  constructor
  · rintro ⟨⟨n₁, n₂⟩, ⟨h₁, h₂⟩, rfl⟩
    refine ⟨m₁.map Sum.inl + m₂.map Sum.inr, rfl, Multiset.rel_add_left.mpr ?_⟩
    exact ⟨n₁.map Sum.inl, n₂.map Sum.inr,
      Multiset.rel_map.mpr h₁, Multiset.rel_map.mpr h₂, rfl⟩
  · rintro ⟨_, rfl, hrel⟩
    rcases Multiset.rel_add_left.mp hrel with ⟨k₁, k₂, hk₁, hk₂, rfl⟩
    have hk₁'' := (Multiset.rel_map_left.mp hk₁).mono fun _ _ _ _ h =>
      (mem_relSumMap_inl f g _ _).mp h
    have hk₂'' := (Multiset.rel_map_left.mp hk₂).mono fun _ _ _ _ h =>
      (mem_relSumMap_inr f g _ _).mp h
    rcases multiset_rel_sum_inl_left.mp hk₁'' with ⟨n₁, rfl, hn₁⟩
    rcases multiset_rel_sum_inr_left.mp hk₂'' with ⟨n₂, rfl, hn₂⟩
    exact ⟨(n₁, n₂), ⟨hn₁, hn₂⟩, rfl⟩

private theorem relSeelySumIso_hom_bang_fst (A B : RelCat.{u}) :
    (relSeelySumIso A B).hom ≫ RelCat.multisetDifferentialModality.{u}.F.map (relFst A B) =
      (𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A) ⊗ₘ
        RelCat.multisetDifferentialModality.{u}.counit.app B) ≫
        (ρ_ (RelCat.multisetDifferentialModality.{u}.F.obj A)).hom := by
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(m₁ : Multiset (@id (Type u) A)), (m₂ : Multiset (@id (Type u) B))⟩,
       (n : Multiset (@id (Type u) A))⟩ => ?_
  change (∃ k : Multiset (@id (Type u) A ⊕ @id (Type u) B),
      k = m₁.map Sum.inl + m₂.map Sum.inr ∧
        Multiset.Rel (fun p a => p = Sum.inl a) k n) ↔
    ∃ q : Multiset (@id (Type u) A) × ULift.{u, 0} PUnit, (m₁ = q.1 ∧ m₂ = 0) ∧ q.1 = n
  constructor
  · rintro ⟨_, rfl, hrel⟩
    rcases Multiset.rel_add_left.mp hrel with ⟨n₁, n₂, hn₁, hn₂, rfl⟩
    rw [Multiset.rel_map_left] at hn₁ hn₂
    have hm₁ : m₁ = n₁ := Multiset.rel_eq.mp (hn₁.mono fun _ _ _ _ h => Sum.inl.inj h)
    have hm₂ : m₂ = 0 ∧ n₂ = 0 := by
      cases m₂ using Multiset.induction_on with
      | empty => exact ⟨rfl, Multiset.rel_zero_left.mp hn₂⟩
      | cons b _ =>
        rcases Multiset.rel_cons_left.mp hn₂ with ⟨_, _, hfalse, _⟩
        exact nomatch hfalse
    exact ⟨(m₁, ULift.up PUnit.unit), ⟨rfl, hm₂.1⟩, by rw [hm₁, hm₂.2, add_zero]⟩
  · rintro ⟨⟨_, ⟨⟨⟩⟩⟩, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨m₁.map Sum.inl, by simp, Multiset.rel_map_left.mpr ?_⟩
    exact (Multiset.rel_eq.mpr (rfl : m₁ = m₁)).mono fun _ _ _ _ h => congrArg Sum.inl h

private theorem relSeelySumIso_hom_bang_snd (A B : RelCat.{u}) :
    (relSeelySumIso A B).hom ≫ RelCat.multisetDifferentialModality.{u}.F.map (relSnd A B) =
      (RelCat.multisetDifferentialModality.{u}.counit.app A ⊗ₘ
        𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj B)) ≫
        (λ_ (RelCat.multisetDifferentialModality.{u}.F.obj B)).hom := by
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(m₁ : Multiset (@id (Type u) A)), (m₂ : Multiset (@id (Type u) B))⟩,
       (n : Multiset (@id (Type u) B))⟩ => ?_
  change (∃ k : Multiset (@id (Type u) A ⊕ @id (Type u) B),
      k = m₁.map Sum.inl + m₂.map Sum.inr ∧
        Multiset.Rel (fun p b => p = Sum.inr b) k n) ↔
    ∃ q : ULift.{u, 0} PUnit × Multiset (@id (Type u) B), (m₁ = 0 ∧ m₂ = q.2) ∧ q.2 = n
  constructor
  · rintro ⟨_, rfl, hrel⟩
    rcases Multiset.rel_add_left.mp hrel with ⟨n₁, n₂, hn₁, hn₂, rfl⟩
    rw [Multiset.rel_map_left] at hn₁ hn₂
    have hm₂ : m₂ = n₂ := Multiset.rel_eq.mp (hn₂.mono fun _ _ _ _ h => Sum.inr.inj h)
    have hm₁ : m₁ = 0 ∧ n₁ = 0 := by
      cases m₁ using Multiset.induction_on with
      | empty => exact ⟨rfl, Multiset.rel_zero_left.mp hn₁⟩
      | cons a _ =>
        rcases Multiset.rel_cons_left.mp hn₁ with ⟨_, _, hfalse, _⟩
        exact nomatch hfalse
    exact ⟨(ULift.up PUnit.unit, m₂), ⟨hm₁.1, rfl⟩, by rw [hm₁.2, hm₂, zero_add]⟩
  · rintro ⟨⟨⟨⟨⟩⟩, _⟩, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨m₂.map Sum.inr, by simp, Multiset.rel_map_left.mpr ?_⟩
    exact (Multiset.rel_eq.mpr (rfl : m₂ = m₂)).mono fun _ _ _ _ h => congrArg Sum.inr h

private theorem relSeelySumIso_ctr (A B : RelCat.{u}) :
    (relSeelySumIso A B).hom ≫
        RelCat.multisetDifferentialModality.{u}.comul.app (relSum A B) =
      (RelCat.multisetDifferentialModality.{u}.comul.app A ⊗ₘ
        RelCat.multisetDifferentialModality.{u}.comul.app B) ≫
        (α_ (RelCat.multisetDifferentialModality.{u}.F.obj A)
          (RelCat.multisetDifferentialModality.{u}.F.obj A)
          (RelCat.multisetDifferentialModality.{u}.F.obj B ⊗
            RelCat.multisetDifferentialModality.{u}.F.obj B)).hom ≫
        (𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A) ⊗ₘ
          ((α_ (RelCat.multisetDifferentialModality.{u}.F.obj A)
              (RelCat.multisetDifferentialModality.{u}.F.obj B)
              (RelCat.multisetDifferentialModality.{u}.F.obj B)).inv ≫
            ((β_ (RelCat.multisetDifferentialModality.{u}.F.obj A)
              (RelCat.multisetDifferentialModality.{u}.F.obj B)).hom ⊗ₘ
              𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj B)) ≫
            (α_ (RelCat.multisetDifferentialModality.{u}.F.obj B)
              (RelCat.multisetDifferentialModality.{u}.F.obj A)
              (RelCat.multisetDifferentialModality.{u}.F.obj B)).hom)) ≫
        (α_ (RelCat.multisetDifferentialModality.{u}.F.obj A)
          (RelCat.multisetDifferentialModality.{u}.F.obj B)
          (RelCat.multisetDifferentialModality.{u}.F.obj A ⊗
            RelCat.multisetDifferentialModality.{u}.F.obj B)).inv ≫
        ((relSeelySumIso A B).hom ⊗ₘ (relSeelySumIso A B).hom) := by
  let MA := Multiset (@id (Type u) A)
  let MB := Multiset (@id (Type u) B)
  let MS := Multiset (@id (Type u) A ⊕ @id (Type u) B)
  refine RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨(m₁ : MA), (m₂ : MB)⟩, ⟨(n₁ : MS), (n₂ : MS)⟩⟩ => ?_
  change (∃ k : MS, k = m₁.map Sum.inl + m₂.map Sum.inr ∧ k = n₁ + n₂) ↔
    ∃ p : (MA × MA) × (MB × MB), (m₁ = p.1.1 + p.1.2 ∧ m₂ = p.2.1 + p.2.2) ∧
      ∃ q : MA × (MA × (MB × MB)), (p.1.1, (p.1.2, p.2)) = q ∧
        ∃ r : MA × (MB × (MA × MB)),
          (q.1 = r.1 ∧
            ∃ s : (MA × MB) × MB, q.2 = (s.1.1, (s.1.2, s.2)) ∧
              ∃ t : (MB × MA) × MB, ((s.1.2, s.1.1) = t.1 ∧ s.2 = t.2) ∧
                (t.1.1, (t.1.2, t.2)) = r.2) ∧
          ∃ u : (MA × MB) × (MA × MB), r = (u.1.1, (u.1.2, (u.2.1, u.2.2))) ∧
            (n₁ = u.1.1.map Sum.inl + u.1.2.map Sum.inr ∧
              n₂ = u.2.1.map Sum.inl + u.2.2.map Sum.inr)
  constructor
  · rintro ⟨_, rfl, h⟩
    have h1 : m₁ = relSumLeft n₁ + relSumLeft n₂ := by
      rw [← relSumLeft_map_inl_add_inr m₁ m₂, h]
      exact Multiset.add_bind n₁ n₂ _
    have h2 : m₂ = relSumRight n₁ + relSumRight n₂ := by
      rw [← relSumRight_map_inl_add_inr m₁ m₂, h]
      exact Multiset.add_bind n₁ n₂ _
    let a₁ := relSumLeft n₁; let a₂ := relSumLeft n₂
    let b₁ := relSumRight n₁; let b₂ := relSumRight n₂
    refine ⟨((a₁, a₂), (b₁, b₂)), ⟨h1, h2⟩, (a₁, (a₂, (b₁, b₂))), rfl,
      (a₁, (b₁, (a₂, b₂))), ⟨rfl, ((a₂, b₁), b₂), rfl, ((b₁, a₂), b₂), ⟨rfl, rfl⟩, rfl⟩,
      ((a₁, b₁), (a₂, b₂)), rfl, (relSum_decomp n₁).symm, (relSum_decomp n₂).symm⟩
  · rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, ⟨hm₁, hm₂⟩, q, hq, r,
      ⟨hr1, ⟨⟨s₁₁, s₁₂⟩, s₂⟩, hs, ⟨⟨t₁₁, t₁₂⟩, t₂⟩, ⟨ht1, ht2⟩, htr⟩,
      ⟨⟨u₁₁, u₁₂⟩, ⟨u₂₁, u₂₂⟩⟩, hu, hn₁, hn₂⟩
    subst hq hu ht2
    simp only [Prod.mk.injEq] at hr1 hs ht1 htr
    rcases hs with ⟨rfl, rfl, rfl⟩
    rcases ht1 with ⟨rfl, rfl⟩
    rcases htr with ⟨rfl, rfl, rfl⟩
    subst hr1 hm₁ hm₂ hn₁ hn₂
    dsimp only
    refine ⟨(a₁ + a₂).map Sum.inl + (b₁ + b₂).map Sum.inr, rfl, ?_⟩
    rw [Multiset.map_add, Multiset.map_add]; exact add_add_add_comm _ _ _ _

private theorem relProm_relSumLift {X A B : RelCat.{u}}
    (f : RelCat.multisetDifferentialModality.{u}.F.obj X ⟶ A)
    (g : RelCat.multisetDifferentialModality.{u}.F.obj X ⟶ B) :
    RelCat.multisetDifferentialModality.{u}.comul.app X ≫
        ((RelCat.multisetDifferentialModality.{u}.m.app X ≫
            RelCat.multisetDifferentialModality.{u}.F.map f) ⊗ₘ
          (RelCat.multisetDifferentialModality.{u}.m.app X ≫
            RelCat.multisetDifferentialModality.{u}.F.map g)) ≫
        (relSeelySumIso A B).hom =
      RelCat.multisetDifferentialModality.{u}.m.app X ≫
        RelCat.multisetDifferentialModality.{u}.F.map (relSumLift f g) := by
  let MX := Multiset (@id (Type u) X)
  let MS := Multiset (@id (Type u) A ⊕ @id (Type u) B)
  refine RelCat.Hom.ext _ _ <| Set.ext fun ⟨(m : MX), (n : MS)⟩ => ?_
  change (∃ p : MX × MX, m = p.1 + p.2 ∧
      ∃ q : Multiset (@id (Type u) A) × Multiset (@id (Type u) B),
        ((∃ M₁ : Multiset MX, p.1 = M₁.join ∧ Multiset.Rel (fun k a => (k, a) ∈ f.rel) M₁ q.1) ∧
         (∃ M₂ : Multiset MX, p.2 = M₂.join ∧ Multiset.Rel (fun k b => (k, b) ∈ g.rel) M₂ q.2)) ∧
        n = q.1.map Sum.inl + q.2.map Sum.inr) ↔
    ∃ M : Multiset MX, m = M.join ∧
      Multiset.Rel (fun k x => (k, x) ∈ (relSumLift f g).rel) M n
  constructor
  · rintro ⟨⟨m₁, m₂⟩, rfl, ⟨n₁, n₂⟩, ⟨⟨M₁, rfl, h₁⟩, ⟨M₂, rfl, h₂⟩⟩, rfl⟩
    refine ⟨M₁ + M₂, (Multiset.join_add M₁ M₂).symm, Multiset.rel_add_right.mpr ?_⟩
    exact ⟨M₁, M₂, Multiset.rel_map_right.mpr h₁, Multiset.rel_map_right.mpr h₂, rfl⟩
  · rintro ⟨M, rfl, hrel⟩
    rcases relSum_decomp n with hn_decomp
    rw [← hn_decomp] at hrel
    rcases Multiset.rel_add_right.mp hrel with ⟨M₁, M₂, h₁, h₂, rfl⟩
    exact ⟨(M₁.join, M₂.join), Multiset.join_add M₁ M₂, (relSumLeft n, relSumRight n),
      ⟨⟨M₁, rfl, (Multiset.rel_map_right.mp h₁).mono fun _ _ _ _ h => h⟩,
       ⟨M₂, rfl, (Multiset.rel_map_right.mp h₂).mono fun _ _ _ _ h => h⟩⟩,
      hn_decomp.symm⟩

private theorem relDeriving_seelySum_inl (A B : RelCat.{u}) :
    (relInl A B ⊗ₘ (relSeelySumIso A B).hom) ≫
        (relCoder (relSum A B) ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj (relSum A B))) ≫
          relCoctr (relSum A B) =
      (α_ A (RelCat.multisetDifferentialModality.{u}.F.obj A)
        (RelCat.multisetDifferentialModality.{u}.F.obj B)).inv ≫
        (((relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫ relCoctr A) ⊗ₘ
          𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj B)) ≫ (relSeelySumIso A B).hom := by
  rw [relDeriving_eq (relSum A B), relDeriving_eq A]
  let MA := Multiset (@id (Type u) A)
  let MB := Multiset (@id (Type u) B)
  let MS := Multiset (@id (Type u) A ⊕ @id (Type u) B)
  refine RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨(a : @id (Type u) A), (m₁ : MA), (m₂ : MB)⟩,
      (n : MS)⟩ => ?_
  change (∃ p : (@id (Type u) A ⊕ @id (Type u) B) × MS,
      (p.1 = Sum.inl a ∧ p.2 = m₁.map Sum.inl + m₂.map Sum.inr) ∧ n = p.1 ::ₘ p.2) ↔
    ∃ q : (@id (Type u) A × MA) × MB, (a, (m₁, m₂)) = (q.1.1, (q.1.2, q.2)) ∧
      ∃ r : MA × MB, (r.1 = q.1.1 ::ₘ q.1.2 ∧ q.2 = r.2) ∧
        n = r.1.map Sum.inl + r.2.map Sum.inr
  constructor
  · rintro ⟨⟨_, _⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨((a, m₁), m₂), rfl, (a ::ₘ m₁, m₂), ⟨rfl, rfl⟩,
      (Multiset.cons_add _ _ _).symm.trans
        (congrArg (· + m₂.map Sum.inr) (Multiset.map_cons Sum.inl a m₁).symm)⟩
  · rintro ⟨⟨⟨_, _⟩, _⟩, hq, ⟨_, _⟩, ⟨rfl, rfl⟩, rfl⟩
    simp only [Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl, rfl⟩
    exact ⟨(Sum.inl a, m₁.map Sum.inl + m₂.map Sum.inr), ⟨rfl, rfl⟩,
      (congrArg (· + m₂.map Sum.inr) (Multiset.map_cons Sum.inl a m₁)).trans
        (Multiset.cons_add _ _ _)⟩

private theorem relDeriving_seelySum_inr (A B : RelCat.{u}) :
    (relInr A B ⊗ₘ (relSeelySumIso A B).hom) ≫
        (relCoder (relSum A B) ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj (relSum A B))) ≫
          relCoctr (relSum A B) =
      (α_ B (RelCat.multisetDifferentialModality.{u}.F.obj A)
        (RelCat.multisetDifferentialModality.{u}.F.obj B)).inv ≫
        ((β_ B (RelCat.multisetDifferentialModality.{u}.F.obj A)).hom ⊗ₘ
          𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj B)) ≫
        (α_ (RelCat.multisetDifferentialModality.{u}.F.obj A) B
          (RelCat.multisetDifferentialModality.{u}.F.obj B)).hom ≫
        (𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A) ⊗ₘ
          ((relCoder B ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj B)) ≫ relCoctr B)) ≫
        (relSeelySumIso A B).hom := by
  rw [relDeriving_eq (relSum A B), relDeriving_eq B]
  let MA := Multiset (@id (Type u) A)
  let MB := Multiset (@id (Type u) B)
  let MS := Multiset (@id (Type u) A ⊕ @id (Type u) B)
  refine RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨(b : @id (Type u) B), (m₁ : MA), (m₂ : MB)⟩,
      (n : MS)⟩ => ?_
  change (∃ p : (@id (Type u) A ⊕ @id (Type u) B) × MS,
      (p.1 = Sum.inr b ∧ p.2 = m₁.map Sum.inl + m₂.map Sum.inr) ∧ n = p.1 ::ₘ p.2) ↔
    ∃ q : (@id (Type u) B × MA) × MB, (b, (m₁, m₂)) = (q.1.1, (q.1.2, q.2)) ∧
      ∃ r : (MA × @id (Type u) B) × MB, ((q.1.2, q.1.1) = r.1 ∧ q.2 = r.2) ∧
        ∃ s : MA × (@id (Type u) B × MB), (r.1.1, (r.1.2, r.2)) = s ∧
          ∃ t : MA × MB, (s.1 = t.1 ∧ t.2 = s.2.1 ::ₘ s.2.2) ∧
            n = t.1.map Sum.inl + t.2.map Sum.inr
  constructor
  · rintro ⟨⟨_, _⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨((b, m₁), m₂), rfl, ((m₁, b), m₂), ⟨rfl, rfl⟩, (m₁, (b, m₂)), rfl,
      (m₁, b ::ₘ m₂), ⟨rfl, rfl⟩,
      (Multiset.add_cons _ _ _).symm.trans
        (congrArg (m₁.map Sum.inl + ·) (Multiset.map_cons Sum.inr b m₂).symm)⟩
  · rintro ⟨⟨⟨_, _⟩, _⟩, hq, ⟨⟨_, _⟩, _⟩, ⟨hr1, hr2⟩, ⟨_, _, _⟩, hs, ⟨_, _⟩, ⟨rfl, rfl⟩, rfl⟩
    simp only [Prod.mk.injEq] at hq hr1 hs
    rcases hq with ⟨rfl, rfl, rfl⟩
    rcases hr1 with ⟨rfl, rfl⟩; subst hr2
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact ⟨(Sum.inr b, m₁.map Sum.inl + m₂.map Sum.inr), ⟨rfl, rfl⟩,
      (congrArg (m₁.map Sum.inl + ·) (Multiset.map_cons Sum.inr b m₂)).trans
        (Multiset.add_cons _ _ _)⟩

private theorem relSeelyUnit_ctr :
    relSeelyUnit.{u}.hom ≫ RelCat.multisetDifferentialModality.{u}.comul.app (0 : RelCat.{u}) =
      (λ_ (𝟙_ RelCat.{u})).inv ≫ (relSeelyUnit.{u}.hom ⊗ₘ relSeelyUnit.{u}.hom) := by
  refine RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨⟨⟩⟩,
      ⟨(m₁ : Multiset (@id (Type u) (0 : RelCat.{u}))),
       (m₂ : Multiset (@id (Type u) (0 : RelCat.{u})))⟩⟩ => ?_
  have hm₁ : m₁ = 0 := Multiset.eq_zero_of_forall_notMem fun x _ => isEmpty_zero_relCat.false x
  have hm₂ : m₂ = 0 := Multiset.eq_zero_of_forall_notMem fun x _ => isEmpty_zero_relCat.false x
  subst hm₁ hm₂
  change (∃ m : Multiset (@id (Type u) (0 : RelCat.{u})), m = 0 ∧ m = 0 + 0) ↔
    ∃ p : ULift.{u, 0} PUnit × ULift.{u, 0} PUnit,
      (ULift.up PUnit.unit, ULift.up PUnit.unit) = p ∧
        (0 : Multiset _) = 0 ∧ (0 : Multiset _) = 0
  exact ⟨fun _ => ⟨(ULift.up PUnit.unit, ULift.up PUnit.unit), rfl, rfl, rfl⟩,
    fun _ => ⟨0, rfl, (add_zero _).symm⟩⟩

private theorem relDeriving_d (A : RelCat.{u}) :
    (relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫ relCoctr A ≫
        RelCat.multisetDifferentialModality.{u}.u.app A =
      (𝟙 A ⊗ₘ RelCat.multisetDifferentialModality.{u}.counit.app A) ≫ (ρ_ A).hom := by
  rw [← Category.assoc, relDeriving_eq]
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(a : @id (Type u) A), (m : Multiset (@id (Type u) A))⟩, (a' : @id (Type u) A)⟩ => ?_
  change (∃ m' : Multiset (@id (Type u) A), m' = a ::ₘ m ∧ m' = a' ::ₘ 0) ↔
    ∃ q : @id (Type u) A × ULift.{u, 0} PUnit, (a = q.1 ∧ m = 0) ∧ q.1 = a'
  constructor
  · rintro ⟨_, rfl, h⟩
    have hmem : a ∈ a' ::ₘ (0 : Multiset (@id (Type u) A)) := h ▸ Multiset.mem_cons_self a m
    have ha : a = a' := by simpa using hmem
    subst ha
    have hm : m = 0 := (Multiset.cons_inj_right a).mp (by simpa using h)
    subst hm
    exact ⟨(a, ULift.up PUnit.unit), ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨_, ⟨⟨⟩⟩⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨{a}, rfl, rfl⟩

private theorem relDeriving_wkn (A : RelCat.{u}) :
    (relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫ relCoctr A ≫
        RelCat.multisetDifferentialModality.{u}.counit.app A = 0 := by
  rw [← Category.assoc, relDeriving_eq]
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(a : @id (Type u) A), (m : Multiset (@id (Type u) A))⟩, ⟨⟨⟩⟩⟩ => ?_
  change (∃ m' : Multiset (@id (Type u) A), m' = a ::ₘ m ∧ m' = 0) ↔ False
  exact ⟨by rintro ⟨_, rfl, h⟩; exact Multiset.cons_ne_zero h, False.elim⟩

private theorem relDeriving_ctr (A : RelCat.{u}) :
    (relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫ relCoctr A ≫
        RelCat.multisetDifferentialModality.{u}.comul.app A =
      (𝟙 A ⊗ₘ RelCat.multisetDifferentialModality.{u}.comul.app A) ≫
          (α_ A (RelCat.multisetDifferentialModality.{u}.F.obj A)
            (RelCat.multisetDifferentialModality.{u}.F.obj A)).inv ≫
          (((relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫
            relCoctr A) ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) +
        (𝟙 A ⊗ₘ RelCat.multisetDifferentialModality.{u}.comul.app A) ≫
          (α_ A (RelCat.multisetDifferentialModality.{u}.F.obj A)
            (RelCat.multisetDifferentialModality.{u}.F.obj A)).inv ≫
          ((β_ A (RelCat.multisetDifferentialModality.{u}.F.obj A)).hom ⊗ₘ
            𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫
          (α_ (RelCat.multisetDifferentialModality.{u}.F.obj A) A
            (RelCat.multisetDifferentialModality.{u}.F.obj A)).hom ≫
          (𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A) ⊗ₘ
            ((relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫
              relCoctr A)) := by
  rw [← Category.assoc, relDeriving_eq]
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(a : @id (Type u) A), (m : Multiset (@id (Type u) A))⟩,
       ⟨(m₁ : Multiset (@id (Type u) A)), (m₂ : Multiset (@id (Type u) A))⟩⟩ => ?_
  classical
  let MA := Multiset (@id (Type u) A)
  change (∃ m' : MA, m' = a ::ₘ m ∧ m' = m₁ + m₂) ↔
    (∃ q : (@id (Type u) A) × (MA × MA), (a = q.1 ∧ m = q.2.1 + q.2.2) ∧
        ∃ r : (@id (Type u) A × MA) × MA, q = (r.1.1, (r.1.2, r.2)) ∧
          (m₁ = r.1.1 ::ₘ r.1.2 ∧ r.2 = m₂)) ∨
      (∃ q : (@id (Type u) A) × (MA × MA), (a = q.1 ∧ m = q.2.1 + q.2.2) ∧
        ∃ r : (@id (Type u) A × MA) × MA, q = (r.1.1, (r.1.2, r.2)) ∧
          ∃ s : (MA × @id (Type u) A) × MA, ((r.1.2, r.1.1) = s.1 ∧ r.2 = s.2) ∧
            ∃ t : MA × (@id (Type u) A × MA), (s.1.1, (s.1.2, s.2)) = t ∧
              (t.1 = m₁ ∧ m₂ = t.2.1 ::ₘ t.2.2))
  constructor
  · rintro ⟨_, rfl, h⟩
    rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self a m) with ha₁ | ha₂
    · left
      have hm₁ : a ::ₘ m₁.erase a = m₁ := Multiset.cons_erase ha₁
      have hm : m = m₁.erase a + m₂ := (Multiset.cons_inj_right a).mp
        (h.trans ((congrArg (· + m₂) hm₁.symm).trans (Multiset.cons_add _ _ _)))
      exact ⟨(a, (m₁.erase a, m₂)), ⟨rfl, hm⟩, ((a, m₁.erase a), m₂), rfl, hm₁.symm, rfl⟩
    · right
      have hm₂ : a ::ₘ m₂.erase a = m₂ := Multiset.cons_erase ha₂
      have hm : m = m₁ + m₂.erase a := (Multiset.cons_inj_right a).mp
        (h.trans ((congrArg (m₁ + ·) hm₂.symm).trans (Multiset.add_cons _ _ _)))
      exact ⟨(a, (m₁, m₂.erase a)), ⟨rfl, hm⟩, ((a, m₁), m₂.erase a), rfl,
        ((m₁, a), m₂.erase a), ⟨rfl, rfl⟩, (m₁, (a, m₂.erase a)), rfl, rfl, hm₂.symm⟩
  · rintro (⟨⟨_, m₁', m₂'⟩, ⟨rfl, hm⟩, ⟨⟨_, _⟩, _⟩, h1, rfl, rfl⟩ |
      ⟨⟨_, m₁', m₂'⟩, ⟨rfl, hm⟩, ⟨⟨_, _⟩, _⟩, h1, ⟨⟨_, _⟩, _⟩, ⟨hs1, hs2⟩,
        ⟨_, _, _⟩, h2, rfl, rfl⟩)
    · dsimp only at h1; simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩; subst hm
      exact ⟨_, rfl, by simp [Multiset.cons_add]⟩
    · dsimp only at h1 hs1 h2; simp only [Prod.mk.injEq] at h1 hs1 h2
      rcases h1 with ⟨rfl, rfl, rfl⟩
      rcases hs1 with ⟨rfl, rfl⟩; subst hs2
      rcases h2 with ⟨rfl, rfl, rfl⟩; subst hm
      exact ⟨_, rfl, by simp [Multiset.add_cons]⟩

private theorem relDeriving_prom {A B : RelCat.{u}}
    (f : RelCat.multisetDifferentialModality.{u}.F.obj A ⟶ B) :
    (relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫ relCoctr A ≫
        RelCat.multisetDifferentialModality.{u}.m.app A ≫
          RelCat.multisetDifferentialModality.{u}.F.map f =
      (𝟙 A ⊗ₘ RelCat.multisetDifferentialModality.{u}.comul.app A) ≫
        (α_ A (RelCat.multisetDifferentialModality.{u}.F.obj A)
          (RelCat.multisetDifferentialModality.{u}.F.obj A)).inv ≫
        ((relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) ≫
            relCoctr A ≫ f ⊗ₘ
          (RelCat.multisetDifferentialModality.{u}.m.app A ≫
            RelCat.multisetDifferentialModality.{u}.F.map f)) ≫
        (relCoder B ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj B)) ≫ relCoctr B := by
  rw [← Category.assoc,
    ← Category.assoc ((relCoder A ⊗ₘ 𝟙 (RelCat.multisetDifferentialModality.{u}.F.obj A)) :
      _ ⟶ _) (relCoctr A) f,
    relDeriving_eq A, relDeriving_eq B]
  refine RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(a : @id (Type u) A), (m : Multiset (@id (Type u) A))⟩,
       (n : Multiset (@id (Type u) B))⟩ => ?_
  classical
  let MA := Multiset (@id (Type u) A)
  let MB := Multiset (@id (Type u) B)
  change (∃ m' : MA, m' = a ::ₘ m ∧
      ∃ M : Multiset MA, m' = M.join ∧ Multiset.Rel (fun k b => (k, b) ∈ f.rel) M n) ↔
    ∃ q : @id (Type u) A × (MA × MA), (a = q.1 ∧ m = q.2.1 + q.2.2) ∧
      ∃ r : (@id (Type u) A × MA) × MA, q = (r.1.1, (r.1.2, r.2)) ∧
        ∃ s : @id (Type u) B × MB,
          ((∃ m₀ : MA, m₀ = r.1.1 ::ₘ r.1.2 ∧ (m₀, s.1) ∈ f.rel) ∧
            ∃ M' : Multiset MA, r.2 = M'.join ∧
              Multiset.Rel (fun k b => (k, b) ∈ f.rel) M' s.2) ∧
          n = s.1 ::ₘ s.2
  constructor
  · rintro ⟨_, rfl, M, hM, hrel⟩
    rcases Multiset.mem_join.mp (hM ▸ Multiset.mem_cons_self a m) with ⟨m₀, hm₀M, ham₀⟩
    rcases Multiset.exists_cons_of_mem hm₀M with ⟨M', rfl⟩
    rcases Multiset.exists_cons_of_mem ham₀ with ⟨m₁, rfl⟩
    rw [Multiset.join_cons, Multiset.cons_add, Multiset.cons_inj_right] at hM
    rcases Multiset.rel_cons_left.mp hrel with ⟨b, n', hf, hM'rel, rfl⟩
    exact ⟨(a, (m₁, M'.join)), ⟨rfl, hM⟩, ((a, m₁), M'.join), rfl, (b, n'),
      ⟨⟨a ::ₘ m₁, rfl, hf⟩, ⟨M', rfl, hM'rel⟩⟩, rfl⟩
  · rintro ⟨⟨_, m₁, m₂⟩, ⟨rfl, hm⟩, ⟨⟨_, _⟩, _⟩, h1, ⟨b, n'⟩,
      ⟨⟨_, rfl, hf⟩, ⟨M', hm₂, hM'⟩⟩, rfl⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    subst hm hm₂
    refine ⟨_, rfl, (a ::ₘ m₁) ::ₘ M', ?_, .cons hf hM'⟩
    rw [Multiset.join_cons, Multiset.cons_add]

/-! ### 5. The `ClassicalDiLLCategory RelCat` instance and non-degeneracy -/

/-- Scoped `ClassicalDiLLCategory` instance on `CategoryTheory.RelCat` reusing
`RelCat.multisetDifferentialModality` and `RelCat.unopFunctor`. -/
scoped instance instClassicalDiLLCategoryRelCat : ClassicalDiLLCategory RelCat.{u} where
  zero_tensorHom := MonoidalSemiadditive.zero_tensor
  tensorHom_zero := MonoidalSemiadditive.tensor_zero
  add_tensorHom := MonoidalSemiadditive.add_tensor
  tensorHom_add := MonoidalSemiadditive.tensor_add
  bang :=
    { toFunctor := RelCat.multisetDifferentialModality.{u}.F
      ε := RelCat.multisetDifferentialModality.{u}.u
      δ := RelCat.multisetDifferentialModality.{u}.m
      left_counit := RelCat.multisetDifferentialModality.{u}.m_u_left
      right_counit := RelCat.multisetDifferentialModality.{u}.m_u_right
      coassoc := fun A => (RelCat.multisetDifferentialModality.{u}.m_assoc A).symm }
  seelyIso := relSeelyIso
  seelyIso_natural f g := by
    rw [relSeelyIso_hom, relSeelyIso_hom, ← Category.assoc, relSeelySumIso_natural,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      relSumMap_comp_relBiprodIso_inv]
  seelyUnit := relSeelyUnit
  ctr := RelCat.multisetDifferentialModality.{u}.comul.app
  wkn := RelCat.multisetDifferentialModality.{u}.counit.app
  ctr_natural f := RelCat.multisetDifferentialModality.{u}.comul.naturality f
  wkn_natural f := (RelCat.multisetDifferentialModality.{u}.counit.naturality f).trans
    (Category.comp_id _)
  p_ctr := RelCat.multisetDifferentialModality.{u}.m_comul
  p_wkn := RelCat.multisetDifferentialModality.{u}.m_counit
  ctr_wkn_left A := by
    rw [tensorHom_id]
    exact DifferentialModality.counit_left RelCat.multisetDifferentialModality.{u} A
  ctr_wkn_right A := by
    rw [id_tensorHom]
    exact RelCat.multisetDifferentialModality.{u}.comul_counit_right A
  ctr_assoc A := by
    rw [tensorHom_id, id_tensorHom]
    exact RelCat.multisetDifferentialModality.{u}.comul_coassoc A
  ctr_symm := RelCat.multisetDifferentialModality.{u}.comul_cocomm
  seelyIso_hom_bang_fst A B := by
    rw [relSeelyIso_hom, Category.assoc, ← Functor.map_comp, relBiprodIso_inv_fst,
      relSeelySumIso_hom_bang_fst]
  seelyIso_hom_bang_snd A B := by
    rw [relSeelyIso_hom, Category.assoc, ← Functor.map_comp, relBiprodIso_inv_snd,
      relSeelySumIso_hom_bang_snd]
  seelyIso_ctr A B := by
    rw [relSeelyIso_hom, Category.assoc,
      RelCat.multisetDifferentialModality.{u}.comul.naturality (relBiprodIso A B).inv,
      ← Category.assoc, relSeelySumIso_ctr]
    simp only [Category.assoc, tensorHom_comp_tensorHom]
  seelyUnit_ctr := by exact relSeelyUnit_ctr
  seelyUnit_wkn := RelCat.Hom.ext _ _ <| Set.ext fun ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ =>
    ⟨fun _ => rfl, fun _ => ⟨(0 : Multiset (@id (Type u) (0 : RelCat.{u}))), rfl, rfl⟩⟩
  prom_biprod_lift f g := by
    dsimp only
    rw [relSeelyIso_hom]
    conv_lhs => rhs; rw [← Category.assoc]
    rw [← Category.assoc, relProm_relSumLift, Category.assoc, ← Functor.map_comp,
      relSumLift_comp_relBiprodIso_inv]
  prom_zero_obj {X} := RelCat.Hom.ext _ _ <| Set.ext fun ⟨(m : Multiset (@id (Type u) X)),
      (n : Multiset (@id (Type u) (0 : RelCat.{u})))⟩ => by
    have hn : n = 0 := Multiset.eq_zero_of_forall_notMem fun x _ => isEmpty_zero_relCat.false x
    subst hn
    change (∃ u : ULift.{u, 0} PUnit, m = 0 ∧ (0 : Multiset (@id (Type u) (0 : RelCat.{u}))) = 0) ↔
      ∃ M : Multiset (Multiset (@id (Type u) X)),
        m = M.join ∧ Multiset.Rel (fun _ _ => False) M 0
    exact ⟨by rintro ⟨_, rfl, _⟩; exact ⟨0, rfl, .zero⟩,
      by rintro ⟨M, rfl, hrel⟩
         obtain rfl := Multiset.rel_zero_right.mp hrel
         exact ⟨ULift.up PUnit.unit, rfl, rfl⟩⟩
  coctr := relCoctr
  cowkn := relCowkn
  coder := relCoder
  coctr_natural {A B} f := RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨(m₁ : Multiset (@id (Type u) A)), (m₂ : Multiset (@id (Type u) A))⟩,
       (n : Multiset (@id (Type u) B))⟩ => by
    change (∃ p : Multiset (@id (Type u) B) × Multiset (@id (Type u) B),
        (Multiset.Rel (fun x y => (x, y) ∈ f.rel) m₁ p.1 ∧
          Multiset.Rel (fun x y => (x, y) ∈ f.rel) m₂ p.2) ∧ n = p.1 + p.2) ↔
      ∃ m : Multiset (@id (Type u) A),
        m = m₁ + m₂ ∧ Multiset.Rel (fun x y => (x, y) ∈ f.rel) m n
    constructor
    · rintro ⟨⟨n₁, n₂⟩, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨m₁ + m₂, rfl, Multiset.Rel.add h₁ h₂⟩
    · rintro ⟨_, rfl, hrel⟩
      rcases Multiset.rel_add_left.mp hrel with ⟨n₁, n₂, h₁, h₂, rfl⟩
      exact ⟨(n₁, n₂), ⟨h₁, h₂⟩, rfl⟩
  cowkn_natural {A B} f := RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨⟨⟨⟩⟩, (n : Multiset (@id (Type u) B))⟩ => by
    change (∃ m : Multiset (@id (Type u) A),
        m = 0 ∧ Multiset.Rel (fun x y => (x, y) ∈ f.rel) m n) ↔ n = 0
    exact ⟨fun ⟨_, hm, hrel⟩ => Multiset.rel_zero_left.mp (hm ▸ hrel),
      fun hn => ⟨0, rfl, hn ▸ .zero⟩⟩
  coder_natural {A B} f := RelCat.Hom.ext _ _ <| Set.ext fun
      ⟨(a : @id (Type u) A), (n : Multiset (@id (Type u) B))⟩ => by
    change (∃ b : @id (Type u) B, (a, b) ∈ f.rel ∧ n = {b}) ↔
      ∃ m : Multiset (@id (Type u) A),
        m = {a} ∧ Multiset.Rel (fun x y => (x, y) ∈ f.rel) m n
    exact ⟨fun ⟨b, hab, hn⟩ => ⟨{a}, rfl, hn ▸ .cons hab .zero⟩,
      fun ⟨_, hm, hrel⟩ => by
        rcases Multiset.rel_cons_left.mp (hm ▸ hrel) with ⟨b, n', hab, hn', rfl⟩
        rw [Multiset.rel_zero_left.mp hn']
        exact ⟨b, hab, rfl⟩⟩
  deriving_d A := by exact relDeriving_d A
  deriving_wkn A := by exact relDeriving_wkn A
  deriving_ctr A := by exact relDeriving_ctr A
  deriving_prom f := by exact relDeriving_prom f
  deriving_seely_inl A B := by
    rw [relSeelyIso_hom, ← relInl_comp_relBiprodIso_inv, ← tensorHom_comp_tensorHom,
      Category.assoc, relDeriving_natural, ← Category.assoc, ← Category.assoc,
      Category.assoc (relInl A B ⊗ₘ (relSeelySumIso A B).hom), relDeriving_seelySum_inl,
      Category.assoc, Category.assoc]
  deriving_seely_inr A B := by
    rw [relSeelyIso_hom, ← relInr_comp_relBiprodIso_inv, ← tensorHom_comp_tensorHom,
      Category.assoc, relDeriving_natural, ← Category.assoc, ← Category.assoc,
      Category.assoc (relInr A B ⊗ₘ (relSeelySumIso A B).hom), relDeriving_seelySum_inr,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  dual := RelCat.unopFunctor
  dual_zero := RelCat.Hom.ext _ _ <| Set.ext fun ⟨_, _⟩ => Iff.rfl
  dual_add _ _ := RelCat.Hom.ext _ _ <| Set.ext fun ⟨_, _⟩ => Iff.rfl
  dualDual := Iso.refl _
  dual_dualDual _ := RelCat.Hom.ext _ _ <| Set.ext fun ⟨_, _⟩ => eq_comm
  chi := relChi
  chi_zero {D E F} := RelCat.Hom.ext _ _ <|
    Set.ext fun ⟨(_ : @id (Type u) D), (_ : @id (Type u) F × @id (Type u) E)⟩ => Iff.rfl
  chi_add {D E F} f g := RelCat.Hom.ext _ _ <|
    Set.ext fun ⟨(_ : @id (Type u) D), (_ : @id (Type u) F × @id (Type u) E)⟩ => Iff.rfl
  chi_natural_left {D' D E F} u f := RelCat.Hom.ext _ _ <|
    Set.ext fun ⟨(d' : @id (Type u) D'), (fe : @id (Type u) F × @id (Type u) E)⟩ => by
      change (∃ p : @id (Type u) D × @id (Type u) E,
          ((d', p.1) ∈ u.rel ∧ fe.2 = p.2) ∧ (p, fe.1) ∈ f.rel) ↔
        ∃ d : @id (Type u) D, (d', d) ∈ u.rel ∧ ((d, fe.2), fe.1) ∈ f.rel
      exact ⟨fun ⟨⟨d, _⟩, ⟨hu, heq⟩, hf⟩ => ⟨d, hu, heq ▸ hf⟩,
        fun ⟨d, hu, hf⟩ => ⟨(d, fe.2), ⟨hu, rfl⟩, hf⟩⟩
  chi_natural_mid {D E' E F} u f := RelCat.Hom.ext _ _ <|
    Set.ext fun ⟨(d : @id (Type u) D), (fe : @id (Type u) F × @id (Type u) E')⟩ => by
      change (∃ p : @id (Type u) D × @id (Type u) E,
          (d = p.1 ∧ (fe.2, p.2) ∈ u.rel) ∧ (p, fe.1) ∈ f.rel) ↔
        ∃ q : @id (Type u) F × @id (Type u) E,
          ((d, q.2), q.1) ∈ f.rel ∧ (q.1 = fe.1 ∧ (fe.2, q.2) ∈ u.rel)
      exact ⟨fun ⟨⟨_, e⟩, ⟨heq, hu⟩, hf⟩ => ⟨(fe.1, e), heq ▸ hf, rfl, hu⟩,
        fun ⟨⟨_, e⟩, hf, heq, hu⟩ => ⟨(d, e), ⟨rfl, hu⟩, heq ▸ hf⟩⟩
  chi_natural_right {D E F F'} f v := RelCat.Hom.ext _ _ <|
    Set.ext fun ⟨(d : @id (Type u) D), (fe : @id (Type u) F' × @id (Type u) E)⟩ => by
      change (∃ f₀ : @id (Type u) F, ((d, fe.2), f₀) ∈ f.rel ∧ (f₀, fe.1) ∈ v.rel) ↔
        ∃ p : @id (Type u) F × @id (Type u) E,
          ((d, p.2), p.1) ∈ f.rel ∧
            ((p : @id (Type u) (RelCat.unopFunctor.obj (.op F) ⟶[RelCat.{u}]
                RelCat.unopFunctor.obj (.op E))),
              (fe : @id (Type u) (RelCat.unopFunctor.obj (.op F') ⟶[RelCat.{u}]
                RelCat.unopFunctor.obj (.op E)))) ∈
              ((MonoidalClosed.pre (RelCat.unopFunctor.map (.op v))).app
                (RelCat.unopFunctor.obj (.op E))).rel
      exact ⟨fun ⟨f₀, hf, hv⟩ =>
          ⟨(f₀, fe.2), hf,
            (relCat_pre_app_rel (RelCat.unopFunctor.map (.op v)) (f₀, fe.2) fe).mpr ⟨hv, rfl⟩⟩,
        fun ⟨p, hf, hp⟩ => by
          rcases (relCat_pre_app_rel (RelCat.unopFunctor.map (.op v)) p fe).mp hp with ⟨hv, he⟩
          exact ⟨p.1, he ▸ hf, hv⟩⟩
  chi_leftUnitor E := RelCat.Hom.ext _ _ <|
    Set.ext fun ⟨⟨⟨⟩⟩, (ee : @id (Type u) E × @id (Type u) E)⟩ => by
      change ((ULift.up PUnit.unit, ee.2), ee.1) ∈ (λ_ E).hom.rel ↔
        (ULift.up PUnit.unit,
          (ee : @id (Type u) (RelCat.unopFunctor.obj (.op E) ⟶[RelCat.{u}]
            RelCat.unopFunctor.obj (.op E)))) ∈
          (MonoidalClosed.curry (ρ_ (RelCat.unopFunctor.obj (.op E))).hom).rel
      have hc := relCat_curry_rel (ρ_ (RelCat.unopFunctor.obj (.op E))).hom
        (ULift.up PUnit.unit) ee
      exact (eq_comm : ee.2 = ee.1 ↔ ee.1 = ee.2).trans hc.symm
  chi_comp {D₁ D₂ E F G} f₁ f₂ := RelCat.Hom.ext _ _ <|
    Set.ext fun ⟨⟨⟨(d₁ : @id (Type u) D₁), (d₂ : @id (Type u) D₂)⟩,
        (g : @id (Type u) (RelCat.unopFunctor.obj (.op G)))⟩,
        (e : @id (Type u) (RelCat.unopFunctor.obj (.op E)))⟩ => by
      have htr : ∀ {X Y Z : RelCat.{u}} (h : X ⊗ Y ⟶ Z)
          (p : @id (Type u) X × @id (Type u) (RelCat.unopFunctor.obj (.op Z)))
          (y : @id (Type u) (RelCat.unopFunctor.obj (.op Y))),
          (p, y) ∈ ((β_ X (RelCat.unopFunctor.obj (.op Z))).hom ≫
              MonoidalClosed.uncurry (relChi h)).rel ↔
            ((p.1, (y : @id (Type u) Y)), (p.2 : @id (Type u) Z)) ∈ h.rel := by
        intro X Y Z h ⟨x, z⟩ y
        have hcomp := RelCat.Hom.rel_comp_apply₂
          (β_ X (RelCat.unopFunctor.obj (.op Z))).hom (MonoidalClosed.uncurry (relChi h)) (x, z) y
        rw [hcomp]
        constructor
        · rintro ⟨⟨z', x'⟩, heq, hu⟩
          change (z, x) = (z', x') at heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact (relCat_uncurry_rel (relChi h) (z, x) y).mp hu
        · intro hh
          exact ⟨(z, x), rfl, (relCat_uncurry_rel (relChi h) (z, x) y).mpr hh⟩
      have hL := htr (((β_ D₁ D₂).hom ⊗ₘ 𝟙 E) ≫ (α_ D₂ D₁ E).hom ≫ (𝟙 D₂ ⊗ₘ f₁) ≫ f₂)
        ((d₁, d₂), g) e
      rw [hL]
      change (∃ p : (@id (Type u) D₂ × @id (Type u) D₁) × @id (Type u) E,
          ((d₂, d₁) = p.1 ∧ e = p.2) ∧
            ∃ q : @id (Type u) D₂ × (@id (Type u) D₁ × @id (Type u) E),
              (p.1.1, (p.1.2, p.2)) = q ∧
                ∃ r : @id (Type u) D₂ × @id (Type u) F,
                  (q.1 = r.1 ∧ (q.2, r.2) ∈ f₁.rel) ∧ (r, g) ∈ f₂.rel) ↔
        ∃ u : @id (Type u) D₁ × (@id (Type u) D₂ × @id (Type u) (RelCat.unopFunctor.obj (.op G))),
          (d₁, (d₂, g)) = u ∧
            ∃ v : @id (Type u) D₁ × @id (Type u) (RelCat.unopFunctor.obj (.op F)),
              (u.1 = v.1 ∧
                (u.2, v.2) ∈
                  ((β_ D₂ (RelCat.unopFunctor.obj (.op G))).hom ≫
                    MonoidalClosed.uncurry (relChi f₂)).rel) ∧
              (v, e) ∈
                ((β_ D₁ (RelCat.unopFunctor.obj (.op F))).hom ≫
                  MonoidalClosed.uncurry (relChi f₁)).rel
      constructor
      · rintro ⟨⟨_, _⟩, ⟨hp1, rfl⟩, ⟨_, _, _⟩, hq, ⟨_, f⟩, ⟨rfl, hf₁⟩, hf₂⟩
        simp only [Prod.mk.injEq] at hp1 hq
        rcases hp1 with ⟨rfl, rfl⟩; rcases hq with ⟨rfl, rfl, rfl⟩
        exact ⟨(d₁, (d₂, g)), rfl, (d₁, f), ⟨rfl, (htr f₂ (d₂, g) f).mpr hf₂⟩,
          (htr f₁ (d₁, f) e).mpr hf₁⟩
      · rintro ⟨⟨_, _, _⟩, hu, ⟨_, f⟩, ⟨rfl, hf₂⟩, hf₁⟩
        simp only [Prod.mk.injEq] at hu
        rcases hu with ⟨rfl, rfl, rfl⟩
        exact ⟨((d₂, d₁), e), ⟨rfl, rfl⟩, (d₂, (d₁, e)), rfl, (d₂, f),
          ⟨rfl, (htr f₁ (d₁, f) e).mp hf₁⟩, (htr f₂ (d₂, g) f).mp hf₂⟩

/-- Non-degeneracy witness 1: in `CategoryTheory.RelCat`, `0 ≠ 𝟙 (@id RelCat.{0} Bool)`. -/
theorem relCat_zero_ne_id_bool :
    (0 : (@id RelCat.{0} Bool) ⟶ (@id RelCat.{0} Bool)) ≠ 𝟙 (@id RelCat.{0} Bool) := by
  intro h
  have htrue := congrArg (fun f : (@id RelCat.{0} Bool) ⟶ (@id RelCat.{0} Bool) =>
    (true, true) ∈ f.rel) h
  exact (relHom_zero_rel.{0} (A := (@id RelCat.{0} Bool)) (B := (@id RelCat.{0} Bool))
    true true).mp (htrue.mpr rfl)

/-- Non-degeneracy witness 2: the deriving transformation on `@id RelCat.{0} Bool` in `RelCat`
is nonzero. -/
theorem relCat_derivingTrans_bool_ne_zero :
    derivingTrans (C := RelCat.{0}) (@id RelCat.{0} Bool) ≠ 0 := by
  intro h
  have hd := deriving_d_eq (C := RelCat.{0}) (@id RelCat.{0} Bool)
  rw [h, CMonEnriched.zero_comp] at hd
  let B : RelCat.{0} := Bool
  let p0 : @id (Type 0) ((B ⊗ (ClassicalDiLLCategory.bang (C := RelCat.{0})).obj B : RelCat.{0})) :=
    (true, (0 : Multiset Bool))
  have htrue := congrArg
    (fun f : B ⊗ (ClassicalDiLLCategory.bang (C := RelCat.{0})).obj B ⟶ B =>
      (p0, true) ∈ f.rel) hd
  have hrhs :
      (p0, true) ∈
        ((𝟙 B ⊗ₘ ClassicalDiLLCategory.wkn (C := RelCat.{0}) B) ≫ (ρ_ B).hom).rel := by
    change ∃ q : Bool × ULift.{0, 0} PUnit, (true = q.1 ∧ (0 : Multiset Bool) = 0) ∧ q.1 = true
    exact ⟨(true, ULift.up PUnit.unit), ⟨rfl, rfl⟩, rfl⟩
  exact (relHom_zero_rel p0 true).mp (htrue.mpr hrhs)

/-! ### 6. Thomas Powell's `x ↦ x ^ 3` counterexample (Section 2, Figure `fig:tom`) -/

/-- The cubic map `x ↦ x ^ 3` on `ℝ` from Section 2 (Figure `fig:tom`). -/
def powellCube (x : ℝ) : ℝ := x ^ 3

/-- The global real cube root `u ↦ sign(u) · |u|^(1/3)` on `ℝ`. -/
def realCbrt (u : ℝ) : ℝ := Real.sign u * |u| ^ ((1 : ℝ) / 3)

@[simp] theorem powellCube_apply (x : ℝ) : powellCube x = x ^ 3 := by rw [powellCube]

@[simp] theorem realCbrt_apply (u : ℝ) : realCbrt u = Real.sign u * |u| ^ ((1 : ℝ) / 3) := by
  rw [realCbrt]

/-- Arithmetic axiom from Section 2: `(x ^ 3) ^ (1 / 3) = x` for every real number `x`. -/
theorem realCbrt_powellCube (x : ℝ) : realCbrt (powellCube x) = x := by
  unfold realCbrt powellCube
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hsq : 0 < x ^ 2 := sq_pos_of_neg hx
    have hneg : x ^ 3 < 0 := by nlinarith [show x ^ 3 = x * x ^ 2 by ring]
    have hpos : 0 ≤ -x := by linarith
    have habs : |x ^ 3| = (-x) ^ 3 := by rw [abs_of_neg hneg]; ring
    rw [Real.sign_of_neg hneg, habs, ← Real.rpow_natCast_mul hpos]; norm_num
  · simp
  · have hpos3 : 0 < x ^ 3 := by positivity
    rw [Real.sign_of_pos hpos3, abs_of_pos hpos3, ← Real.rpow_natCast_mul hx.le]; norm_num

/-- Right inverse property: `(u ^ (1 / 3)) ^ 3 = u` for every real number `u`. -/
theorem powellCube_realCbrt (u : ℝ) : powellCube (realCbrt u) = u := by
  unfold powellCube realCbrt
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpos : 0 ≤ -u := by linarith
    rw [Real.sign_of_neg hu, abs_of_neg hu, mul_pow]
    have hr : ((-u) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = -u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]; norm_num
    rw [hr]; ring
  · simp
  · rw [Real.sign_of_pos hu, abs_of_pos hu, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num

/-- First-order derivation from Figure `fig:tom`: from `∃ x, ∀ y, x = y` deduce
`∃ u, ∀ y, u^{1/3} = y` using equality substitution and `x = (x ^ 3)^{1/3}`. -/
theorem powellFigDerivation :
    (∃ x : ℝ, ∀ y : ℝ, x = y) → (∃ u : ℝ, ∀ y : ℝ, realCbrt u = y) := by
  rintro ⟨x, hx⟩
  refine ⟨powellCube x, fun y => ?_⟩
  rw [realCbrt_powellCube]; exact hx y

/-- The Dialectica realizer `⟨λ x. x ^ 3, λ x π. π⟩` validates the Dialectica matrix of
Figure `fig:tom`. -/
theorem powellDialecticaWitness :
    ∀ x y : ℝ, x = (fun (_ : ℝ) (π : ℝ) => π) x y → realCbrt (powellCube x) = y := by
  intro x y hxy; rw [realCbrt_powellCube]; exact hxy

/-- Derivative of `powellCube` at every `x : ℝ`: `d/dx (x ^ 3) = 3 x ^ 2`. -/
theorem hasDerivAt_powellCube (x : ℝ) : HasDerivAt powellCube (3 * x ^ 2) x := by
  have heq : powellCube = fun t : ℝ => t ^ 3 := funext powellCube_apply
  rw [heq]; convert hasDerivAt_pow 3 x using 1

/-- Value of `deriv powellCube` at `x : ℝ`. -/
@[simp] theorem deriv_powellCube (x : ℝ) : deriv powellCube x = 3 * x ^ 2 :=
  (hasDerivAt_powellCube x).deriv

/-- Pushforward `(powellCube)_* (x) (v) = 3 x ^ 2 v`. -/
def powellPushforward (x v : ℝ) : ℝ := 3 * x ^ 2 * v

@[simp] theorem powellPushforward_apply (x v : ℝ) : powellPushforward x v = 3 * x ^ 2 * v := by
  rw [powellPushforward]

/-- True reverse differential `R(powellCube)(x, π)(v) = π(3 x ^ 2 v)` on linear functionals
`π : ℝ →ₗ[ℝ] ℝ`. -/
def powellRevDiff (x : ℝ) (π : ℝ →ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ :=
  π.comp (LinearMap.smulRight LinearMap.id (3 * x ^ 2))

@[simp] theorem powellRevDiff_apply (x : ℝ) (π : ℝ →ₗ[ℝ] ℝ) (v : ℝ) :
    powellRevDiff x π v = π (3 * x ^ 2 * v) := by simp [powellRevDiff, mul_comm]

/-- Dialectica-extracted backward map `g(x, π) = π` from Figure `fig:tom`. -/
def powellDialBwd (_x : ℝ) (π : ℝ →ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ := π

@[simp] theorem powellDialBwd_apply (x : ℝ) (π : ℝ →ₗ[ℝ] ℝ) (v : ℝ) :
    powellDialBwd x π v = π v := by rw [powellDialBwd]

/-- Concrete evaluation separating `powellDialBwd` and `powellRevDiff` at `x = 1`,
`π = LinearMap.id`, `v = 1`: `1 ≠ 3`. -/
theorem powellDialBwd_ne_powellRevDiff_at_one :
    powellDialBwd 1 LinearMap.id 1 ≠ powellRevDiff 1 LinearMap.id 1 := by norm_num

/-- **Section 2 counterexample (Thomas Powell, Figure `fig:tom`)**: the Dialectica-extracted
backward map `g(x, π) = π` of the equality-substitution derivation of `x ↦ x ^ 3` is not equal
to the true reverse differential `R(x ↦ x ^ 3)(x, π)(v) = π(3 x ^ 2 v)`. -/
theorem powellDialBwd_ne_powellRevDiff : powellDialBwd ≠ powellRevDiff := by
  intro h
  exact powellDialBwd_ne_powellRevDiff_at_one
    (DFunLike.congr_fun (congrFun (congrFun h 1) LinearMap.id) 1)

end Papers.arxiv_2410_22494
