module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Menni, Walter Tholen, "Revisiting
   Hugo Volger's paper Uber die Existenz der freien Algebren", arXiv:2412.20286 (v2),
   https://arxiv.org/abs/2412.20286v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20286.SmallSets
public import Papers.arxiv_2412_20286.WeakPullbacks

import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Volger's Free-Algebra Construction and Comparison with Lawvere

Formalizes Section 3 (`\label{VolgerTheorem}`, `Volger_March_2026.tex:476-488, 612-648`) and
Section 4.1 (`Volger_March_2026.tex:661-684`) of Matías Menni and Walter Tholen, *Revisiting Hugo
Volger's paper Über die Existenz der freien Algebren* (`arXiv:2412.20286v2`), using standard Lean
axioms: `VolgerRel`, `volgerQuot`, `volgerQuotIsoLanObj`, `volgerLan_preservesCardProducts`,
`volgerFreeAdjunction`, `lawvereFreeOne`, `lawvereFreeOneHomEquiv`, `lawvereFreeOne_operation`,
`volgerFreeOneIsoEnd`, `volgerFreeAlg_operation`, and `volgerFreeAlg_algOperation_eq`.
-/

public section

namespace Papers.arxiv_2412_20286

open CategoryTheory Category Limits Opposite ConcreteCategory Functor

universe w

section VolgerTheorem

/-- Volger's relation `R_m` on triples `(n, ω, x)` (`Volger_March_2026.tex:615-626`). -/
def VolgerRel {r : Cardinal.{w}} (A : AlgebraicTheory r) (X : Type w) (m : SmallSetsSkeleton r)
    (p p' : Σ n : SmallSetsSkeleton r,
      (A.functor.obj (op n) ⟶ A.functor.obj (op m)) × ((smallSetsIncl r).obj n → X)) : Prop :=
  ∃ (n₀ : SmallSetsSkeleton r) (φ : p.1 ⟶ n₀) (ψ : p'.1 ⟶ n₀)
    (x₀ : (smallSetsIncl r).obj n₀ → X),
    (fun a ↦ x₀ ((smallSetsIncl r).map φ a)) = p.2.2 ∧
    (fun a ↦ x₀ ((smallSetsIncl r).map ψ a)) = p'.2.2 ∧
    A.functor.map φ.op ≫ p.2.1 = A.functor.map ψ.op ≫ p'.2.1

/-- Definitional unfolding of `VolgerRel`. -/
theorem volgerRel_def {r : Cardinal.{w}} (A : AlgebraicTheory r) (X : Type w)
    (m : SmallSetsSkeleton r) : VolgerRel A X m = fun p p' ↦
      ∃ (n₀ : SmallSetsSkeleton r) (φ : p.1 ⟶ n₀) (ψ : p'.1 ⟶ n₀)
        (x₀ : (smallSetsIncl r).obj n₀ → X),
        (fun a ↦ x₀ ((smallSetsIncl r).map φ a)) = p.2.2 ∧
        (fun a ↦ x₀ ((smallSetsIncl r).map ψ a)) = p'.2.2 ∧
        A.functor.map φ.op ≫ p.2.1 = A.functor.map ψ.op ≫ p'.2.1 := by exact rfl

/-- Elementwise characterization of `VolgerRel`. -/
@[simp]
theorem volgerRel_iff {r : Cardinal.{w}} (A : AlgebraicTheory r) (X : Type w)
    (m : SmallSetsSkeleton r) (p p' : Σ n : SmallSetsSkeleton r,
      (A.functor.obj (op n) ⟶ A.functor.obj (op m)) × ((smallSetsIncl r).obj n → X)) :
    VolgerRel A X m p p' ↔
      ∃ (n₀ : SmallSetsSkeleton r) (φ : p.1 ⟶ n₀) (ψ : p'.1 ⟶ n₀)
        (x₀ : (smallSetsIncl r).obj n₀ → X),
        (fun a ↦ x₀ ((smallSetsIncl r).map φ a)) = p.2.2 ∧
        (fun a ↦ x₀ ((smallSetsIncl r).map ψ a)) = p'.2.2 ∧
        A.functor.map φ.op ≫ p.2.1 = A.functor.map ψ.op ≫ p'.2.1 := Iff.rfl

private noncomputable def volgerTripleEquivComma {r : Cardinal.{w}} (A : AlgebraicTheory r)
    (X : Type w) (m : SmallSetsSkeleton r) :
    (Σ n : SmallSetsSkeleton r,
      (A.functor.obj (op n) ⟶ A.functor.obj (op m)) × ((smallSetsIncl r).obj n → X)) ≃
      Σ q : CostructuredArrow A.functor (A.functor.obj (op m)),
        (commaProjHomFunctor A.functor (smallSetsIncl r).op
          (A.functor.obj (op m)) (op X)).obj q where
  toFun p := ⟨CostructuredArrow.mk (Y := op p.1) p.2.1, (↾p.2.2).op⟩
  invFun q := ⟨q.1.left.unop, q.1.hom, fun a ↦ q.2.unop a⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨q, _⟩ ↦ by
    cases q with | mk _ r _ => obtain rfl : r = ⟨PUnit.unit⟩ := Subsingleton.elim _ _; rfl

/-- Identification of `VolgerRel A X m` with `ElementSpanRel` on `commaProjHomFunctor`. -/
theorem volgerRel_iff_elementSpanRel {r : Cardinal.{w}} (A : AlgebraicTheory r) (X : Type w)
    (m : SmallSetsSkeleton r) (p p' : Σ n : SmallSetsSkeleton r,
      (A.functor.obj (op n) ⟶ A.functor.obj (op m)) × ((smallSetsIncl r).obj n → X)) :
    VolgerRel A X m p p' ↔
      ElementSpanRel
        (commaProjHomFunctor A.functor (smallSetsIncl r).op (A.functor.obj (op m)) (op X))
        ⟨CostructuredArrow.mk (Y := op p.1) p.2.1, (↾p.2.2).op⟩
        ⟨CostructuredArrow.mk (Y := op p'.1) p'.2.1, (↾p'.2.2).op⟩ := by
  rw [elementSpanRel_commaProjHomFunctor_iff_exists, volgerRel_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n₀, φ, ψ, x₀, hx, hx', hω⟩
    refine ⟨op n₀, φ.op, ψ.op, (↾x₀).op, hω, Quiver.Hom.unop_inj ?_, Quiver.Hom.unop_inj ?_⟩
    · apply ConcreteCategory.hom_ext; intro a; exact congrFun hx a
    · apply ConcreteCategory.hom_ext; intro a; exact congrFun hx' a
  · rintro ⟨b₁, f, g, x₁, hω, hf, hg⟩
    refine ⟨b₁.unop, f.unop, g.unop, fun a ↦ x₁.unop a, ?_, ?_, hω⟩
    · funext a; simpa using congrArg (fun k ↦ k.unop a) hf
    · funext a; simpa using congrArg (fun k ↦ k.unop a) hg

/-- **Volger's relation is an equivalence relation** for regular `r`
(`Volger_March_2026.tex:632-635`). -/
theorem volgerRel_equivalence {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (X : Type w) (m : SmallSetsSkeleton r) : Equivalence (VolgerRel A X m) := by
  have _ := hasPullbacks_smallSetsSkeletonOp r hr
  have _ := preservesLimitsOfShape_walkingCospan_smallSetsInclOp r hr
  have heqv := elementSpanRel_equivalence
    (isSpanTransitive_commaProjHomFunctor_of_preservesPullbacks A.functor
      (smallSetsIncl r).op (A.functor.obj (op m)) (op X))
  refine ⟨fun p ↦ ?_, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
  · rw [volgerRel_iff_elementSpanRel]; exact heqv.refl _
  · rw [volgerRel_iff_elementSpanRel] at h ⊢; exact heqv.symm h
  · rw [volgerRel_iff_elementSpanRel] at h₁ h₂ ⊢; exact heqv.trans h₁ h₂

/-- The Volger quotient `(∐_{n < r} A(A^n, A^m) × X^n) / R_m`
(`Volger_March_2026.tex:614`). -/
abbrev volgerQuot {r : Cardinal.{w}} (A : AlgebraicTheory r) (X : Type w)
    (m : SmallSetsSkeleton r) : Type w := Quot (VolgerRel A X m)

/-- Natural extension of `volgerQuot A X` along `θ : A^m ⟶ A^{m'}`
(`Volger_March_2026.tex:615`). -/
def volgerQuotMap {r : Cardinal.{w}} (A : AlgebraicTheory r) (X : Type w)
    {m m' : SmallSetsSkeleton r} (θ : A.functor.obj (op m) ⟶ A.functor.obj (op m')) :
    volgerQuot A X m → volgerQuot A X m' :=
  Quot.lift (fun p ↦ Quot.mk (VolgerRel A X m') ⟨p.1, p.2.1 ≫ θ, p.2.2⟩) (fun _ _ h ↦ by
    apply Quot.sound; rw [volgerRel_iff] at h ⊢
    obtain ⟨n₀, φ, ψ, x₀, hx, hx', hω⟩ := h
    exact ⟨n₀, φ, ψ, x₀, hx, hx', by rw [← Category.assoc, hω, Category.assoc]⟩)

@[simp]
theorem volgerQuotMap_mk {r : Cardinal.{w}} (A : AlgebraicTheory r) (X : Type w)
    {m m' : SmallSetsSkeleton r} (θ : A.functor.obj (op m) ⟶ A.functor.obj (op m'))
    (n : SmallSetsSkeleton r) (ω : A.functor.obj (op n) ⟶ A.functor.obj (op m))
    (x : (smallSetsIncl r).obj n → X) :
    volgerQuotMap A X θ (Quot.mk (VolgerRel A X m) ⟨n, ω, x⟩) =
      Quot.mk (VolgerRel A X m') ⟨n, ω ≫ θ, x⟩ := by exact rfl

private noncomputable def volgerQuotIsoElementSpanQuot {r : Cardinal.{w}}
    (A : AlgebraicTheory r) (X : Type w) (m : SmallSetsSkeleton r) :
    Quot (ElementSpanRel (commaProjHomFunctor A.functor (smallSetsIncl r).op
      (A.functor.obj (op m)) (op X))) ≅ volgerQuot A X m where
  hom := ↾Quot.lift (fun q ↦ Quot.mk _ ((volgerTripleEquivComma A X m).symm q))
    (fun _ _ h ↦ Quot.sound (by
      rw [volgerRel_iff_elementSpanRel]
      change ElementSpanRel _ (volgerTripleEquivComma A X m _) (volgerTripleEquivComma A X m _)
      simpa only [Equiv.apply_symm_apply] using h))
  inv := ↾Quot.lift (fun p ↦ Quot.mk _ (volgerTripleEquivComma A X m p))
    (fun p p' h ↦ Quot.sound ((volgerRel_iff_elementSpanRel A X m p p').mp h))
  hom_inv_id := by
    apply ConcreteCategory.hom_ext; intro q; induction q using Quot.ind with
    | _ q => exact congrArg (Quot.mk _) ((volgerTripleEquivComma A X m).apply_symm_apply q)
  inv_hom_id := by
    apply ConcreteCategory.hom_ext; intro q; induction q using Quot.ind with
    | _ p => exact congrArg (Quot.mk _) ((volgerTripleEquivComma A X m).symm_apply_apply p)

/-- **Volger's quotient formula** (`Volger_March_2026.tex:613-637`):
`(A.functor.lan.obj (restrictedHom r X)).obj (A.functor.obj (op m)) ≅ volgerQuot A X m`. -/
noncomputable def volgerQuotIsoLanObj {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (X : Type w) (m : SmallSetsSkeleton r) :
    ((A.functor.lan.obj (restrictedHom r X)).obj (A.functor.obj (op m))) ≅
      volgerQuot A X m :=
  have _ := hasPullbacks_smallSetsSkeletonOp r hr
  have _ := preservesLimitsOfShape_walkingCospan_smallSetsInclOp r hr
  let P := commaProjHomFunctor A.functor (smallSetsIncl r).op (A.functor.obj (op m)) (op X)
  have htr := isSpanTransitive_commaProjHomFunctor_of_preservesPullbacks A.functor
    (smallSetsIncl r).op (A.functor.obj (op m)) (op X)
  (A.functor.leftKanExtensionObjIsoColimit (restrictedHom r X) (A.functor.obj (op m)) :
      (A.functor.lan.obj (restrictedHom r X)).obj (A.functor.obj (op m)) ≅ _) ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (CostructuredArrow.proj A.functor _)
      (Functor.isoWhiskerLeft (smallSetsIncl r).op (Coyoneda.objOpOp X).symm)) ≪≫
    (colimitEquivQuotOfTransitive P htr).toIso ≪≫ volgerQuotIsoElementSpanQuot A X m

@[simp]
theorem volgerQuotIsoLanObj_inv_mk {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (X : Type w) (m n : SmallSetsSkeleton r)
    (ω : A.functor.obj (op n) ⟶ A.functor.obj (op m)) (x : (smallSetsIncl r).obj n → X) :
    (volgerQuotIsoLanObj hr A X m).inv (Quot.mk (VolgerRel A X m) ⟨n, ω, x⟩) =
      (A.functor.lan.obj (restrictedHom r X)).map ω
        ((A.functor.leftKanExtensionUnit (restrictedHom r X)).app (op n)
          (↾x : (restrictedHom r X).obj (op n))) := by
  have _ := hasPullbacks_smallSetsSkeletonOp r hr
  have _ := preservesLimitsOfShape_walkingCospan_smallSetsInclOp r hr
  let c := A.functor.obj (op m)
  let P := commaProjHomFunctor A.functor (smallSetsIncl r).op c (op X)
  have htr := isSpanTransitive_commaProjHomFunctor_of_preservesPullbacks A.functor
    (smallSetsIncl r).op c (op X)
  let q : CostructuredArrow A.functor c := CostructuredArrow.mk (Y := op n) ω
  let hx : (restrictedHom r X).obj (op n) := ↾x
  let α := Functor.isoWhiskerLeft (CostructuredArrow.proj A.functor c)
    (Functor.isoWhiskerLeft (smallSetsIncl r).op (Coyoneda.objOpOp X).symm)
  have h1 : (volgerQuotIsoElementSpanQuot A X m).inv (Quot.mk _ ⟨n, ω, x⟩) =
      Quot.mk (ElementSpanRel P) ⟨q, hx.op⟩ := rfl
  have h2 : (colimitEquivQuotOfTransitive P htr).toIso.inv (Quot.mk _ ⟨q, hx.op⟩) =
      colimit.ι P q hx.op := colimitEquivQuotOfTransitive_symm_apply P htr ⟨q, hx.op⟩
  have h3 : (HasColimit.isoOfNatIso α).inv (colimit.ι P q hx.op) =
      colimit.ι (CostructuredArrow.proj A.functor c ⋙ restrictedHom r X) q hx := by
    have hcomp := ConcreteCategory.congr_hom (HasColimit.ι_isoOfNatIso_inv α q) hx.op
    change (colimit.ι P q ≫ (HasColimit.isoOfNatIso α).inv) hx.op = _
    dsimp only [P] at hcomp ⊢; simp only [commaProjHomFunctor_def] at hcomp ⊢; exact hcomp
  have h4 : (A.functor.leftKanExtensionObjIsoColimit (restrictedHom r X) c :
      (A.functor.lan.obj (restrictedHom r X)).obj c ≅ _).inv
      (colimit.ι (CostructuredArrow.proj A.functor c ⋙ restrictedHom r X) q hx) =
      (A.functor.lan.obj (restrictedHom r X)).map ω
        ((A.functor.leftKanExtensionUnit (restrictedHom r X)).app (op n) hx) :=
    ConcreteCategory.congr_hom
      (A.functor.ι_leftKanExtensionObjIsoColimit_inv (restrictedHom r X) c q) hx
  have h0 : (volgerQuotIsoLanObj hr A X m).inv (Quot.mk (VolgerRel A X m) ⟨n, ω, x⟩) =
      (A.functor.leftKanExtensionObjIsoColimit (restrictedHom r X) c).inv
        ((HasColimit.isoOfNatIso α).inv ((colimitEquivQuotOfTransitive P htr).toIso.inv
          ((volgerQuotIsoElementSpanQuot A X m).inv (Quot.mk _ ⟨n, ω, x⟩)))) := rfl
  rw [h0, h1, h2, h3, h4]

theorem volgerQuotIsoLanObj_hom_map_unit {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (X : Type w) (m n : SmallSetsSkeleton r)
    (ω : A.functor.obj (op n) ⟶ A.functor.obj (op m)) (x : (smallSetsIncl r).obj n → X) :
    (volgerQuotIsoLanObj hr A X m).hom
      ((A.functor.lan.obj (restrictedHom r X)).map ω
        ((A.functor.leftKanExtensionUnit (restrictedHom r X)).app (op n)
          (↾x : (restrictedHom r X).obj (op n)))) = Quot.mk (VolgerRel A X m) ⟨n, ω, x⟩ := by
  rw [← volgerQuotIsoLanObj_inv_mk hr A X m n ω x]
  exact ConcreteCategory.congr_hom (volgerQuotIsoLanObj hr A X m).inv_hom_id _

/-- Naturality of `volgerQuotIsoLanObj` with respect to `volgerQuotMap`
(`Volger_March_2026.tex:615`). -/
theorem volgerQuotIsoLanObj_naturality {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (X : Type w) {m m' : SmallSetsSkeleton r}
    (θ : A.functor.obj (op m) ⟶ A.functor.obj (op m')) :
    (A.functor.lan.obj (restrictedHom r X)).map θ ≫ (volgerQuotIsoLanObj hr A X m').hom =
      (volgerQuotIsoLanObj hr A X m).hom ≫ ↾(volgerQuotMap A X θ) := by
  rw [eq_comm, ← Iso.eq_inv_comp]
  apply ConcreteCategory.hom_ext; intro q; induction q using Quot.ind with
  | _ p =>
    rcases p with ⟨n, ω, x⟩
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [volgerQuotIsoLanObj_inv_mk]
    change _ = (volgerQuotIsoLanObj hr A X m').hom
      (((A.functor.lan.obj (restrictedHom r X)).map ω ≫
        (A.functor.lan.obj (restrictedHom r X)).map θ)
        ((A.functor.leftKanExtensionUnit (restrictedHom r X)).app (op n)
          (↾x : (restrictedHom r X).obj (op n))))
    rw [← Functor.map_comp, volgerQuotIsoLanObj_hom_map_unit, volgerQuotMap_mk]

/-- **Product preservation in Volger's theorem** (`Volger_March_2026.tex:639-648`). -/
theorem volgerLan_preservesCardProducts {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (X : Type w) :
    PreservesCardProducts (A.functor.lan.obj (restrictedHom r X)) r := by
  rw [preservesCardProducts_iff]; intro I hI
  have _ := hasPullbacks_smallSetsSkeletonOp r hr
  have _ := preservesWeakPullbacks_smallSetsInclOp r hr
  have hWPC := hasWeakPullbackCondition_of_preservesWeakPullbacks (smallSetsIncl r).op
  have _ := hasProductsOfShape_smallSetsSkeletonOp r hr I hI
  have _ := preservesLimitsOfShape_discrete_smallSetsInclOp r hr I hI
  have _ := volgerPlus_preservesProductsOfShape A.functor (smallSetsIncl r).op hWPC I (op X)
  exact Limits.preservesLimitsOfShape_of_natIso
    (A.functor.lan.mapIso (restrictedHomIsoCoyoneda r X).symm)

/-- The free `A`-algebra on `X : Type w` (`Volger_March_2026.tex:482-488, 613`). -/
@[expose]
noncomputable def volgerFreeAlg {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (X : Type w) : Alg A :=
  ⟨A.functor.lan.obj (restrictedHom r X), volgerLan_preservesCardProducts hr A X⟩

@[simp]
theorem volgerFreeAlg_obj {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (X : Type w) : (volgerFreeAlg hr A X).obj = A.functor.lan.obj (restrictedHom r X) := rfl

/-- Volger's free `A`-algebra functor `Type w ⥤ Alg A` (`Volger_March_2026.tex:482-488`). -/
@[implicit_reducible, expose]
noncomputable def volgerFreeAlgFunctor {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) : Type w ⥤ Alg A where
  obj X := volgerFreeAlg hr A X
  map f := ObjectProperty.homMk
    (A.functor.lan.map (Functor.whiskerLeft (smallSetsIncl r).op (yoneda.map f)))
  map_id _ := by apply ObjectProperty.hom_ext; simp [restrictedHom_def]; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; simp; rfl

@[simp]
theorem volgerFreeAlgFunctor_obj {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (X : Type w) : (volgerFreeAlgFunctor hr A).obj X = volgerFreeAlg hr A X := rfl

@[simp]
theorem volgerFreeAlgFunctor_map_hom {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) {X Y : Type w} (f : X ⟶ Y) :
    ((volgerFreeAlgFunctor hr A).map f).hom =
      A.functor.lan.map (Functor.whiskerLeft (smallSetsIncl r).op (yoneda.map f)) := rfl

/-- **Volger's free-algebra adjunction** `volgerFreeAlgFunctor hr A ⊣ forgetfulAlgFunctor hr A`
(`Volger_March_2026.tex:476, 482-487, 612`). -/
noncomputable def volgerFreeAdjunction {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) : volgerFreeAlgFunctor hr A ⊣ forgetfulAlgFunctor hr A :=
  let PAlg : ObjectProperty (A.Cat ⥤ Type w) := fun X ↦ PreservesCardProducts X r
  let PTriv : ObjectProperty ((SmallSetsSkeleton r)ᵒᵖ ⥤ Type w) :=
    fun X ↦ PreservesCardProducts X r
  let iD : Alg A ⥤ (A.Cat ⥤ Type w) := ObjectProperty.ι PAlg
  let iC : Type w ⥤ ((SmallSetsSkeleton r)ᵒᵖ ⥤ Type w) :=
    restrictedHomAlgFunctor r hr ⋙ ObjectProperty.ι PTriv
  let eInv : (trivialTheoryAlgEquiv r hr).inverse ≅ restrictedHomAlgFunctor r hr :=
    eqToIso (trivialTheoryAlgEquiv_inverse r hr)
  let eFun : (trivialTheoryAlgEquiv r hr).functor ≅
      forgetfulAlgFunctor hr (trivialAlgebraicTheory r hr) :=
    eqToIso (trivialTheoryAlgEquiv_functor r hr)
  let hiC := ((trivialTheoryAlgEquiv r hr).fullyFaithfulInverse.ofIso eInv).comp
    (ObjectProperty.fullyFaithfulι PTriv)
  let hiD := ObjectProperty.fullyFaithfulι PAlg
  let comm1 : iC ⋙ A.functor.lan ≅ volgerFreeAlgFunctor hr A ⋙ iD :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by dsimp [iC, iD]; simp; rfl)
  let trivObj (Y : Alg A) : Alg (trivialAlgebraicTheory r hr) :=
    ⟨A.functor ⋙ Y.obj, (preservesCardProducts_iff _ _).mpr fun I hI ↦
      have _ := (preservesCardProducts_iff _ _).mp A.preserves_products I hI
      have _ := (preservesCardProducts_iff _ _).mp Y.property I hI
      Limits.comp_preservesLimitsOfShape A.functor Y.obj⟩
  let unit' := (trivialTheoryAlgEquiv r hr).unitIso ≪≫
    Functor.isoWhiskerLeft (trivialTheoryAlgEquiv r hr).functor eInv ≪≫
    Functor.isoWhiskerRight eFun (restrictedHomAlgFunctor r hr)
  let comm2 : iD ⋙ (whiskeringLeft _ _ _).obj A.functor ≅ forgetfulAlgFunctor hr A ⋙ iC :=
    NatIso.ofComponents (fun Y ↦ (ObjectProperty.ι PTriv).mapIso (unit'.app (trivObj Y)))
      (fun {Y₁ Y₂} f ↦ by
        let fTriv : trivObj Y₁ ⟶ trivObj Y₂ :=
          ObjectProperty.homMk (Functor.whiskerLeft A.functor f.hom)
        simpa [iD, iC, fTriv, trivObj] using
          congrArg (ObjectProperty.ι PTriv).map (unit'.hom.naturality fTriv))
  (A.functor.lanAdjunction (Type w)).restrictFullyFaithful hiC hiD comm1 comm2

end VolgerTheorem

section LawvereComparison

/-- Lawvere's representable free algebra on one generator `A.Cat(A^1, -)`
(`Volger_March_2026.tex:662`). -/
@[implicit_reducible, expose]
noncomputable def lawvereFreeOneFunctor {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) : A.Cat ⥤ Type w :=
  coyoneda.obj (op (A.functor.obj (op (smallSetsOne r hr))))

theorem lawvereFreeOneFunctor_obj {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (c : A.Cat) :
    (lawvereFreeOneFunctor hr A).obj c = (A.functor.obj (op (smallSetsOne r hr)) ⟶ c) := rfl

@[simp]
theorem lawvereFreeOneFunctor_map_apply {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) {c₁ c₂ : A.Cat} (f : c₁ ⟶ c₂)
    (θ : A.functor.obj (op (smallSetsOne r hr)) ⟶ c₁) :
    (lawvereFreeOneFunctor hr A).map f θ = θ ≫ f := rfl

/-- `lawvereFreeOneFunctor hr A` preserves all `< r`-ary products. -/
theorem lawvereFreeOne_preservesCardProducts {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) : PreservesCardProducts (lawvereFreeOneFunctor hr A) r := by
  rw [preservesCardProducts_iff]; intro I _
  change PreservesLimitsOfShape (Discrete I)
    (coyoneda.obj (op (A.functor.obj (op (smallSetsOne r hr)))))
  infer_instance

/-- Lawvere's free `A`-algebra on one generator `Fr(1)` (`Volger_March_2026.tex:662`). -/
@[expose]
noncomputable def lawvereFreeOne {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) : Alg A :=
  ⟨lawvereFreeOneFunctor hr A, lawvereFreeOne_preservesCardProducts hr A⟩

@[simp]
theorem lawvereFreeOne_obj {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r) :
    (lawvereFreeOne hr A).obj = lawvereFreeOneFunctor hr A := rfl

/-- Yoneda universal property `(lawvereFreeOne hr A ⟶ Y) ≃ (forgetfulAlgFunctor hr A).obj Y`
(`Volger_March_2026.tex:663`). -/
noncomputable def lawvereFreeOneHomEquiv {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (Y : Alg A) :
    (lawvereFreeOne hr A ⟶ Y) ≃ (forgetfulAlgFunctor hr A).obj Y where
  toFun f := coyonedaEquiv (X := A.functor.obj (op (smallSetsOne r hr))) (F := Y.obj) f.hom
  invFun y := ObjectProperty.homMk
    (coyonedaEquiv (X := A.functor.obj (op (smallSetsOne r hr))) (F := Y.obj) |>.symm y)
  left_inv f := by
    apply ObjectProperty.hom_ext
    exact (coyonedaEquiv (X := A.functor.obj (op (smallSetsOne r hr))) (F := Y.obj)).left_inv
      f.hom
  right_inv y :=
    (coyonedaEquiv (X := A.functor.obj (op (smallSetsOne r hr))) (F := Y.obj)).right_inv y

theorem lawvereFreeOneHomEquiv_apply {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (Y : Alg A) (f : lawvereFreeOne hr A ⟶ Y) :
    lawvereFreeOneHomEquiv hr A Y f =
      f.hom.app (A.functor.obj (op (smallSetsOne r hr)))
        (𝟙 (A.functor.obj (op (smallSetsOne r hr)))) :=
  coyonedaEquiv_apply (X := A.functor.obj (op (smallSetsOne r hr))) (F := Y.obj) f.hom

theorem lawvereFreeOneHomEquiv_symm_apply {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (Y : Alg A) (y : (forgetfulAlgFunctor hr A).obj Y)
    (c : A.Cat) (θ : A.functor.obj (op (smallSetsOne r hr)) ⟶ c) :
    ((lawvereFreeOneHomEquiv hr A Y).symm y).hom.app c θ = Y.obj.map θ y :=
  coyonedaEquiv_symm_app_apply (X := A.functor.obj (op (smallSetsOne r hr))) (F := Y.obj) y c θ

private noncomputable def smallSetsPt (r : Cardinal.{w}) (hr : r.IsRegular)
    (s : SmallSetsSkeleton r) (i : (smallSetsIncl r).obj s) : smallSetsOne r hr ⟶ s :=
  (smallSetsIncl r).preimage (↾fun _ ↦ i)

private noncomputable def smallSetsCofanIsColimit (r : Cardinal.{w}) (hr : r.IsRegular)
    (s : SmallSetsSkeleton r) : IsColimit (Cofan.mk s (smallSetsPt r hr s)) := by
  apply isColimitOfReflects (smallSetsIncl r)
  refine (isColimitMapCoconeCofanMkEquiv (smallSetsIncl r) _ _).symm ?_
  refine Cofan.IsColimit.mk _ (fun t ↦ ↾fun i ↦ t.inj i default) ?_ ?_
  · intro t i; apply ConcreteCategory.hom_ext; intro u; simp [smallSetsPt, Unique.eq_default u]
  · intro t m hm; apply ConcreteCategory.hom_ext; intro i
    simpa [smallSetsPt] using ConcreteCategory.congr_hom (hm i) default

private noncomputable def theoryFanIsLimit {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (n : SmallSetsSkeleton r) :
    IsLimit (Fan.mk (A.functor.obj (op n))
      (fun i : (smallSetsIncl r).obj n ↦ A.functor.map (smallSetsPt r hr n i).op) :
      Fan fun _ : (smallSetsIncl r).obj n ↦ A.functor.obj (op (smallSetsOne r hr))) :=
  have _ := (preservesCardProducts_iff _ _).mp A.preserves_products ((smallSetsIncl r).obj n)
    (card_smallSetsIncl_obj_lt r n)
  isLimitFanMkObjOfIsLimit A.functor _ _ (Cofan.IsColimit.op (smallSetsCofanIsColimit r hr n))

private noncomputable def algObjFanIsLimit {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (Y : Alg A) (n : SmallSetsSkeleton r) :
    IsLimit (Fan.mk (Y.obj.obj (A.functor.obj (op n)))
      (fun i : (smallSetsIncl r).obj n ↦ Y.obj.map (A.functor.map (smallSetsPt r hr n i).op)) :
      Fan fun _ : (smallSetsIncl r).obj n ↦ (forgetfulAlgFunctor hr A).obj Y) :=
  have _ := (preservesCardProducts_iff _ _).mp Y.property ((smallSetsIncl r).obj n)
    (card_smallSetsIncl_obj_lt r n)
  isLimitFanMkObjOfIsLimit Y.obj _ _ (theoryFanIsLimit hr A n)

/-- Canonical bijection `Y(A^n) ≃ (n → Y(A^1))` for an `A`-algebra `Y`
(`Volger_March_2026.tex:664-666`). -/
noncomputable def algObjEquivFun {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (Y : Alg A) (n : SmallSetsSkeleton r) :
    Y.obj.obj (A.functor.obj (op n)) ≃
      ((smallSetsIncl r).obj n → (forgetfulAlgFunctor hr A).obj Y) :=
  ((algObjFanIsLimit hr A Y n).conePointUniqueUpToIso
    (Types.productLimitCone _).isLimit).toEquiv

@[simp]
theorem algObjEquivFun_apply {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (Y : Alg A) (n : SmallSetsSkeleton r) (y : Y.obj.obj (A.functor.obj (op n)))
    (i : (smallSetsIncl r).obj n) :
    algObjEquivFun hr A Y n y i =
      Y.obj.map (A.functor.map ((smallSetsIncl r).preimage (↾fun _ ↦ i)).op) y :=
  ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (algObjFanIsLimit hr A Y n) (Types.productLimitCone _).isLimit ⟨i⟩) y

/-- Operation on `(forgetfulAlgFunctor hr A).obj Y` induced by `ω : A^n ⟶ A^1`
(`Volger_March_2026.tex:664-666, 679`). -/
noncomputable def algOperation {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (Y : Alg A) (n : SmallSetsSkeleton r)
    (ω : A.functor.obj (op n) ⟶ A.functor.obj (op (smallSetsOne r hr))) :
    ((smallSetsIncl r).obj n → (forgetfulAlgFunctor hr A).obj Y) →
      (forgetfulAlgFunctor hr A).obj Y :=
  fun f ↦ Y.obj.map ω ((algObjEquivFun hr A Y n).symm f)

theorem algOperation_def {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (Y : Alg A) (n : SmallSetsSkeleton r)
    (ω : A.functor.obj (op n) ⟶ A.functor.obj (op (smallSetsOne r hr))) :
    algOperation hr A Y n ω =
      fun f ↦ Y.obj.map ω ((algObjEquivFun hr A Y n).symm f) := by exact rfl

@[simp]
theorem algOperation_apply {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (Y : Alg A) (n : SmallSetsSkeleton r)
    (ω : A.functor.obj (op n) ⟶ A.functor.obj (op (smallSetsOne r hr)))
    (y : Y.obj.obj (A.functor.obj (op n))) :
    algOperation hr A Y n ω (algObjEquivFun hr A Y n y) = Y.obj.map ω y := by simp [algOperation]

/-- Explicit action of `ω : A^n ⟶ A^1` on `lawvereFreeOne hr A`
(`Volger_March_2026.tex:664-666`). -/
theorem lawvereFreeOne_operation {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (n : SmallSetsSkeleton r)
    (ω : A.functor.obj (op n) ⟶ A.functor.obj (op (smallSetsOne r hr)))
    (f : (smallSetsIncl r).obj n →
      (A.functor.obj (op (smallSetsOne r hr)) ⟶ A.functor.obj (op (smallSetsOne r hr)))) :
    algOperation hr A (lawvereFreeOne hr A) n ω f =
      (algObjEquivFun hr A (lawvereFreeOne hr A) n).symm f ≫ ω := by exact rfl

/-- The canonical diagonal `Δ_n : A^1 ⟶ A^n` (`Volger_March_2026.tex:677`). -/
noncomputable def volgerDiagonal {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (n : SmallSetsSkeleton r) :
    A.functor.obj (op (smallSetsOne r hr)) ⟶ A.functor.obj (op n) :=
  A.functor.map ((smallSetsIncl r).preimage (↾fun _ ↦ default)).op

theorem volgerDiagonal_def {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (n : SmallSetsSkeleton r) :
    volgerDiagonal hr A n =
      A.functor.map ((smallSetsIncl r).preimage (↾fun _ ↦ default)).op := by exact rfl

@[simp]
theorem volgerDiagonal_one {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r) :
    volgerDiagonal hr A (smallSetsOne r hr) = 𝟙 (A.functor.obj (op (smallSetsOne r hr))) := by
  have h : (smallSetsIncl r).preimage
      (↾fun _ : (smallSetsIncl r).obj (smallSetsOne r hr) ↦ default) = 𝟙 (smallSetsOne r hr) := by
    apply (smallSetsIncl r).map_injective
    apply ConcreteCategory.hom_ext; intro u; simp [Unique.eq_default u]
  simp [volgerDiagonal, h]

@[reassoc]
theorem volgerDiagonal_comp_map {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    {n n₀ : SmallSetsSkeleton r} (φ : n ⟶ n₀) :
    volgerDiagonal hr A n₀ ≫ A.functor.map φ.op = volgerDiagonal hr A n := by
  have h : φ ≫ (smallSetsIncl r).preimage (↾fun _ ↦ default) =
      (smallSetsIncl r).preimage (↾fun _ : (smallSetsIncl r).obj n ↦
        (default : (smallSetsIncl r).obj (smallSetsOne r hr))) := by
    apply (smallSetsIncl r).map_injective; apply ConcreteCategory.hom_ext; intro u
    simp only [Functor.map_comp, smallSetsIncl_map_preimage, ConcreteCategory.comp_apply,
      ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
  dsimp [volgerDiagonal]; rw [← A.functor.map_comp, ← op_comp, h]

/-- **Comparison for `X = PUnit`** (`Volger_March_2026.tex:669-677`): equivalence between Volger's
presentation `Quot (VolgerRel A PUnit.{w + 1} (smallSetsOne r hr))` and `A^1 ⟶ A^1`. -/
noncomputable def volgerFreeOneIsoEnd {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) :
    Quot (VolgerRel A PUnit.{w + 1} (smallSetsOne r hr)) ≃
      (A.functor.obj (op (smallSetsOne r hr)) ⟶ A.functor.obj (op (smallSetsOne r hr))) where
  toFun := Quot.lift (fun p ↦ volgerDiagonal hr A p.1 ≫ p.2.1) (fun p p' h ↦ by
    rw [volgerRel_iff] at h; obtain ⟨n₀, φ, ψ, _, _, _, hω⟩ := h
    rw [← volgerDiagonal_comp_map hr A φ, ← volgerDiagonal_comp_map hr A ψ,
      Category.assoc, Category.assoc, hω])
  invFun θ := Quot.mk _ ⟨smallSetsOne r hr, θ, fun _ ↦ PUnit.unit⟩
  left_inv q := by
    induction q using Quot.ind with | _ p =>
      rcases p with ⟨n, ω, x⟩
      apply Quot.sound; rw [volgerRel_iff]
      refine ⟨smallSetsOne r hr, 𝟙 _, (smallSetsIncl r).preimage (↾fun _ ↦ default),
        fun _ ↦ PUnit.unit, funext fun _ ↦ Subsingleton.elim _ _,
        funext fun _ ↦ Subsingleton.elim _ _, by simp [volgerDiagonal]⟩
  right_inv θ := by change volgerDiagonal hr A (smallSetsOne r hr) ≫ θ = θ; simp

@[simp]
theorem volgerFreeOneIsoEnd_apply_mk {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (n : SmallSetsSkeleton r)
    (ω : A.functor.obj (op n) ⟶ A.functor.obj (op (smallSetsOne r hr)))
    (x : (smallSetsIncl r).obj n → PUnit.{w + 1}) :
    volgerFreeOneIsoEnd hr A (Quot.mk (VolgerRel A PUnit.{w + 1} (smallSetsOne r hr)) ⟨n, ω, x⟩) =
      volgerDiagonal hr A n ≫ ω := by exact rfl

@[simp]
theorem volgerFreeOneIsoEnd_symm_apply {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r)
    (θ : A.functor.obj (op (smallSetsOne r hr)) ⟶ A.functor.obj (op (smallSetsOne r hr))) :
    (volgerFreeOneIsoEnd hr A).symm θ = Quot.mk (VolgerRel A PUnit.{w + 1} (smallSetsOne r hr))
      ⟨smallSetsOne r hr, θ, fun _ ↦ PUnit.unit⟩ := by exact rfl

/-- Product-preservation bijection `(m → volgerQuot A X 1) ≃ volgerQuot A X m`. -/
noncomputable def volgerQuotProdEquiv {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (X : Type w) (m : SmallSetsSkeleton r) :
    ((smallSetsIncl r).obj m → volgerQuot A X (smallSetsOne r hr)) ≃ volgerQuot A X m :=
  (Equiv.piCongrRight fun _ ↦ (volgerQuotIsoLanObj hr A X (smallSetsOne r hr)).symm.toEquiv).trans
    ((algObjEquivFun hr A (volgerFreeAlg hr A X) m).symm.trans
      (volgerQuotIsoLanObj hr A X m).toEquiv)

@[simp]
theorem volgerQuotProdEquiv_symm_apply {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (X : Type w) (m : SmallSetsSkeleton r) (qm : volgerQuot A X m)
    (i : (smallSetsIncl r).obj m) :
    (volgerQuotProdEquiv hr A X m).symm qm i =
      volgerQuotMap A X (A.functor.map ((smallSetsIncl r).preimage (↾fun _ ↦ i)).op) qm := by
  change (volgerQuotIsoLanObj hr A X (smallSetsOne r hr)).hom
    (algObjEquivFun hr A (volgerFreeAlg hr A X) m ((volgerQuotIsoLanObj hr A X m).inv qm) i) = _
  erw [algObjEquivFun_apply]
  change (volgerQuotIsoLanObj hr A X (smallSetsOne r hr)).hom
    ((A.functor.lan.obj (restrictedHom r X)).map (A.functor.map ((smallSetsIncl r).preimage
      (↾fun _ : (smallSetsIncl r).obj (smallSetsOne r hr) ↦ i)).op)
      ((volgerQuotIsoLanObj hr A X m).inv qm)) = _
  rw [← ConcreteCategory.comp_apply, volgerQuotIsoLanObj_naturality]; simp

/-- Product operation `∏_{i} ωᵢ : A^{∐ n} ⟶ A^m` (`Volger_March_2026.tex:680`). -/
noncomputable def volgerProdOp {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (m : SmallSetsSkeleton r) (n : (smallSetsIncl r).obj m → SmallSetsSkeleton r)
    [HasCoproduct n]
    (ωᵢ : ∀ i, A.functor.obj (op (n i)) ⟶ A.functor.obj (op (smallSetsOne r hr))) :
    A.functor.obj (op (∐ n)) ⟶ A.functor.obj (op m) :=
  (theoryFanIsLimit hr A m).lift (Fan.mk (A.functor.obj (op (∐ n)))
    fun i ↦ A.functor.map (Limits.Sigma.ι n i).op ≫ ωᵢ i)

@[reassoc (attr := simp)]
theorem volgerProdOp_comp_proj {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (m : SmallSetsSkeleton r) (n : (smallSetsIncl r).obj m → SmallSetsSkeleton r)
    [HasCoproduct n]
    (ωᵢ : ∀ i, A.functor.obj (op (n i)) ⟶ A.functor.obj (op (smallSetsOne r hr)))
    (i : (smallSetsIncl r).obj m) :
    volgerProdOp hr A m n ωᵢ ≫
        A.functor.map ((smallSetsIncl r).preimage (↾fun _ ↦ i)).op =
      A.functor.map (Limits.Sigma.ι n i).op ≫ ωᵢ i :=
  (theoryFanIsLimit hr A m).fac (Fan.mk (A.functor.obj (op (∐ n)))
    fun j ↦ A.functor.map (Limits.Sigma.ι n j).op ≫ ωᵢ j) ⟨i⟩

/-- Concatenation map `μ_X((xᵢ)) : (∐ n) → X` (`Volger_March_2026.tex:680-681`). -/
noncomputable def volgerConcatMap {r : Cardinal.{w}} (hr : r.IsRegular) (X : Type w)
    (m : SmallSetsSkeleton r) (n : (smallSetsIncl r).obj m → SmallSetsSkeleton r)
    [HasCoproduct n] (xᵢ : ∀ i, (smallSetsIncl r).obj (n i) → X) :
    (smallSetsIncl r).obj (∐ n) → X :=
  have _ := preservesColimitsOfShape_discrete_smallSetsIncl r hr ((smallSetsIncl r).obj m)
    (card_smallSetsIncl_obj_lt r m)
  (isColimitOfHasCoproductOfPreservesColimit (smallSetsIncl r) n).desc (Cofan.mk X fun i ↦ ↾xᵢ i)

@[simp]
theorem volgerConcatMap_ι {r : Cardinal.{w}} (hr : r.IsRegular) (X : Type w)
    (m : SmallSetsSkeleton r) (n : (smallSetsIncl r).obj m → SmallSetsSkeleton r)
    [HasCoproduct n] (xᵢ : ∀ i, (smallSetsIncl r).obj (n i) → X)
    (i : (smallSetsIncl r).obj m) (a : (smallSetsIncl r).obj (n i)) :
    volgerConcatMap hr X m n xᵢ ((smallSetsIncl r).map (Limits.Sigma.ι n i) a) = xᵢ i a :=
  have _ := preservesColimitsOfShape_discrete_smallSetsIncl r hr ((smallSetsIncl r).obj m)
    (card_smallSetsIncl_obj_lt r m)
  ConcreteCategory.congr_hom
    ((isColimitOfHasCoproductOfPreservesColimit (smallSetsIncl r) n).fac
      (Cofan.mk X fun j ↦ ↾xᵢ j) ⟨i⟩) a

/-- **Volger's operation formula on free `A`-algebras** (`Volger_March_2026.tex:679-681`). -/
theorem volgerFreeAlg_operation {r : Cardinal.{w}} (hr : r.IsRegular) (A : AlgebraicTheory r)
    (X : Type w) (m : SmallSetsSkeleton r)
    (ω : A.functor.obj (op m) ⟶ A.functor.obj (op (smallSetsOne r hr)))
    (n : (smallSetsIncl r).obj m → SmallSetsSkeleton r) [HasCoproduct n]
    (ωᵢ : ∀ i, A.functor.obj (op (n i)) ⟶ A.functor.obj (op (smallSetsOne r hr)))
    (xᵢ : ∀ i, (smallSetsIncl r).obj (n i) → X) :
    volgerQuotMap A X ω (volgerQuotProdEquiv hr A X m
        (fun i ↦ Quot.mk (VolgerRel A X (smallSetsOne r hr)) ⟨n i, ωᵢ i, xᵢ i⟩)) =
      Quot.mk (VolgerRel A X (smallSetsOne r hr))
        ⟨∐ n, volgerProdOp hr A m n ωᵢ ≫ ω, volgerConcatMap hr X m n xᵢ⟩ := by
  let qm : volgerQuot A X m :=
    Quot.mk (VolgerRel A X m) ⟨∐ n, volgerProdOp hr A m n ωᵢ, volgerConcatMap hr X m n xᵢ⟩
  have hsymm : (volgerQuotProdEquiv hr A X m).symm qm =
      fun i ↦ Quot.mk (VolgerRel A X (smallSetsOne r hr)) ⟨n i, ωᵢ i, xᵢ i⟩ := by
    funext i
    rw [volgerQuotProdEquiv_symm_apply]; dsimp [qm]; rw [volgerQuotMap_mk, volgerProdOp_comp_proj]
    apply Quot.sound; rw [volgerRel_iff]
    exact ⟨∐ n, 𝟙 _, Limits.Sigma.ι n i, volgerConcatMap hr X m n xᵢ,
      funext fun _ ↦ by simp, funext fun _ ↦ by simp, by simp⟩
  rw [show volgerQuotProdEquiv hr A X m _ = qm from by rw [← hsymm, Equiv.apply_symm_apply]]
  dsimp [qm]; rw [volgerQuotMap_mk]

/-- Conjugating `algOperation` on `volgerFreeAlg` along `volgerQuotIsoLanObj` yields Volger's
explicit quotient operation formula (`Volger_March_2026.tex:679-681`). -/
theorem volgerFreeAlg_algOperation_eq {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (X : Type w) (m : SmallSetsSkeleton r)
    (ω : A.functor.obj (op m) ⟶ A.functor.obj (op (smallSetsOne r hr)))
    (n : (smallSetsIncl r).obj m → SmallSetsSkeleton r) [HasCoproduct n]
    (ωᵢ : ∀ i, A.functor.obj (op (n i)) ⟶ A.functor.obj (op (smallSetsOne r hr)))
    (xᵢ : ∀ i, (smallSetsIncl r).obj (n i) → X) :
    (volgerQuotIsoLanObj hr A X (smallSetsOne r hr)).hom
        (algOperation hr A (volgerFreeAlg hr A X) m ω
          (fun i ↦ (volgerQuotIsoLanObj hr A X (smallSetsOne r hr)).inv
            (Quot.mk (VolgerRel A X (smallSetsOne r hr)) ⟨n i, ωᵢ i, xᵢ i⟩))) =
      Quot.mk (VolgerRel A X (smallSetsOne r hr))
        ⟨∐ n, volgerProdOp hr A m n ωᵢ ≫ ω, volgerConcatMap hr X m n xᵢ⟩ := by
  have hnat := ConcreteCategory.congr_hom (volgerQuotIsoLanObj_naturality hr A X ω)
    ((algObjEquivFun hr A (volgerFreeAlg hr A X) m).symm
      (fun i ↦ (volgerQuotIsoLanObj hr A X (smallSetsOne r hr)).inv
        (Quot.mk (VolgerRel A X (smallSetsOne r hr)) ⟨n i, ωᵢ i, xᵢ i⟩)))
  exact hnat.trans (volgerFreeAlg_operation hr A X m ω n ωᵢ xᵢ)

end LawvereComparison

end Papers.arxiv_2412_20286
