module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang,
   Jiaqun Wei, "Quotients of extriangulated categories induced by selforthogonal subcategories",
   arXiv:2408.14098, https://arxiv.org/abs/2408.14098. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14098/README.md.
-/

public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Papers.arxiv_2408_14098.Defs

import PaperLib.CategoryTheory.FinitelyPresentedFunctor.Basic
import PaperLib.CategoryTheory.FinitelyPresentedFunctor.RightFreyd
import Mathlib.Algebra.Group.Shrink
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Left Quotients of Extriangulated Categories: Weak Kernels and Presentations

This module formalizes the first half of Section 3 of Peiyu Zhang, Yiwen Shi, Dajun Liu,
Li Wang, and Jiaqun Wei, *Quotients of extriangulated categories induced by selforthogonal
subcategories* (`arXiv:2408.14098`), on top of `ExtriangulatedStructure`
(`PaperLib.CategoryTheory.Extriangulated.Basic`) and `Papers.arxiv_2408_14098.Defs`, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_14098.instHasWeakKernelsStableQuotient`,
  `Papers.arxiv_2408_14098.abelianModStableQuotient`:
  Proposition 3.1: when `U ≤ X` is strongly contravariantly finite in `X` and
  `X` is strongly contravariantly finite in `C`, the stable quotient `X / [U]` has weak kernels
  and `mod (X / [U])` is an abelian category.
- `Papers.arxiv_2408_14098.leftAdmissibleSubcat`,
  `Papers.arxiv_2408_14098.mem_leftAdmissibleSubcat_iff`,
  `Papers.arxiv_2408_14098.le_leftAdmissibleSubcat`,
  `Papers.arxiv_2408_14098.ext_eq_zero_of_mem_leftAdmissibleSubcat`:
  the subcategory `X^U_L` of objects admitting a `U`-coexact `𝔼`-triangle `A ⟶ X₀ ⟶ X₁` with
  `X₀, X₁ ∈ X`, containing `X` and satisfying `𝔼(U, X^U_L) = 0` when `X` is selforthogonal.
- `Papers.arxiv_2408_14098.small_eObj_of_mem_leftAdmissibleSubcat`,
  `Papers.arxiv_2408_14098.leftExtFunctorHObj`,
  `Papers.arxiv_2408_14098.leftExtFunctorH`,
  `Papers.arxiv_2408_14098.leftExtObjEquiv`,
  `Papers.arxiv_2408_14098.isZero_leftExtFunctorH_of_mem`,
  `Papers.arxiv_2408_14098.factorIdeal_le_kerIdeal_leftExtFunctorH`,
  `Papers.arxiv_2408_14098.leftExtFunctorF_Mod`:
  the restricted extension functor `ℍ : X^U_L ⥤ Mod (X / [U])` and its descent
  `𝔽 : X^U_L / [X] ⥤ Mod (X / [U])`.
- `Papers.arxiv_2408_14098.leftExtPresentationPi`,
  `Papers.arxiv_2408_14098.leftExtFunctorH_exact_isColimit`,
  `Papers.arxiv_2408_14098.leftExtFunctorH_exact`,
  `Papers.arxiv_2408_14098.isFinitelyPresented_leftExtFunctorH_obj`:
  Lemma 3.2: the cokernel presentation of `ℍ(A)` in `Mod (X / [U])` and finite
  presentation of `ℍ(A)`.

## Source correspondence

Corresponds to Section 3 (`Quotients of extriangulated categories I`, lines 428--542) of
`main.tex` (`arXiv:2408.14098`):

- `\label{prop1}` (Proposition 3.1): `instHasWeakKernelsStableQuotient`,
  `abelianModStableQuotient`.
- Lines 494--509: `leftAdmissibleSubcat`, `le_leftAdmissibleSubcat`,
  `ext_eq_zero_of_mem_leftAdmissibleSubcat`, `leftExtFunctorH`,
  `isZero_leftExtFunctorH_of_mem`, `leftExtFunctorF_Mod`.
- `\label{lemma1}` (Lemma 3.2): `leftExtFunctorH_exact`,
  `isFinitelyPresented_leftExtFunctorH_obj`.

## Formalization Notes

In `main.tex` (line 496), the subcategory `X^U_L` is written with
"`U`-exact", whereas well-definedness of `ℍ(A) = 𝔼(-, A)|_X` on `X / [U]` and the paper's own
proofs of Lemma 3.2 (line 526) and Theorem 3.3(2) (line 591) use `U`-coexactness
(`IsCoexactOn S U`, i.e., surjectivity of `Hom(U₀, X₀) → Hom(U₀, X₁)` for `U₀ ∈ U`). We define
`leftAdmissibleSubcat` using `IsCoexactOn S U`.
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Preadditive Opposite
  TauCeti ZeroObject

universe w v u

public section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-! ### Proposition 3.1: Weak kernels in `X / [U]` and abelianity of `mod (X / [U])` -/

/-- **Proposition 3.1 (`\label{prop1}`, weak kernels)**: when `U ≤ X` is strongly
contravariantly finite in `X` and `X` is strongly contravariantly finite in `C`, the stable
quotient category `X / [U]` has weak kernels. -/
theorem instHasWeakKernelsStableQuotient {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (hU : IsStronglyContravariantlyFiniteIn S U X)
    (hX : IsStronglyContravariantlyFinite S X) :
    HasWeakKernels (stableQuotient U X) where
  hasWeakLimit {A B} fbar := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    obtain ⟨f₀, rfl⟩ := (stableQuotientFunctor U X).map_surjective fbar
    obtain ⟨B₁, U₀, a₁, u, δ₁, htri₁, hu⟩ := hU b.property
    obtain ⟨B₂, gh, δ₂, htri₂⟩ :=
      isDeflation_biprod_desc f₀.hom (isDeflation_of_isETriangle htri₁)
    let g : B₂ ⟶ a.obj := gh ≫ biprod.fst
    let h : B₂ ⟶ U₀ := gh ≫ biprod.snd
    have hcomp0 : g ≫ f₀.hom + h ≫ u = 0 := by
      have h0 : gh ≫ biprod.desc f₀.hom u = 0 := htri₂.comp_eq_zero
      have hgh : biprod.lift g h = gh := biprod.hom_ext _ _ (by simp [g]) (by simp [h])
      rw [← hgh, biprod.lift_desc] at h0
      exact h0
    have htop : (⊤ : ObjectProperty C) B₂ := trivial
    obtain ⟨B₃, X₀, a₃, x, δ₃, htri₃, hx⟩ := hX htop
    let x₀ : X.FullSubcategory := ⟨X₀, hx.prop⟩
    let w : x₀ ⟶ a := ObjectProperty.homMk (x ≫ g)
    have hwf : (stableQuotientFunctor U X).map w ≫ (stableQuotientFunctor U X).map f₀ = 0 := by
      rw [← Functor.map_comp, (subcatProp U X).factorIdeal.quotientFunctor_map_eq_zero_iff]
      have hfac : (w ≫ f₀).hom = (x ≫ (-h)) ≫ u := by
        change (x ≫ g) ≫ f₀.hom = (x ≫ (-h)) ≫ u
        rw [Category.assoc, eq_neg_of_add_eq_zero_left hcomp0, ← neg_comp, Category.assoc]
      have hcomp_eq : w ≫ f₀ =
          (ObjectProperty.homMk ((x ≫ (-h)) ≫ u) : x₀ ⟶ b) := by
        ext
        exact hfac
      rw [hcomp_eq]
      exact mem_subcatFactorIdeal_of_comp hUX hu.prop (x := x₀) (y := b) (x ≫ (-h)) u
    refine HasWeakLimit.mk ⟨KernelFork.ofι ((stableQuotientFunctor U X).map w) hwf,
      Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    have hex : ∃ l : s.pt ⟶ (stableQuotientFunctor U X).obj x₀,
        l ≫ Fork.ι (KernelFork.ofι ((stableQuotientFunctor U X).map w) hwf) = s.ι := by
      let x' : X.FullSubcategory := s.pt.as
      obtain ⟨k, hk⟩ := (stableQuotientFunctor U X).map_surjective
        (s.ι : (stableQuotientFunctor U X).obj x' ⟶ (stableQuotientFunctor U X).obj a)
      have hk0 : k ≫ f₀ ∈ (subcatProp U X).factorIdeal.hom x' b := by
        rw [← (subcatProp U X).factorIdeal.quotientFunctor_map_eq_zero_iff, Functor.map_comp, hk]
        exact s.condition.trans Limits.comp_zero
      obtain ⟨U₁, hU₁, d, c, hdc⟩ := (mem_subcatFactorIdeal_iff hUX).mp hk0
      obtain ⟨e, he⟩ := hu.exists_comp_eq hU₁ c
      have hm0 : biprod.lift k.hom (-(d ≫ e)) ≫ biprod.desc f₀.hom u = 0 := by
        have hdc' : k.hom ≫ f₀.hom = d ≫ c := hdc
        rw [biprod.lift_desc, neg_comp, Category.assoc, he, hdc', add_neg_cancel]
      obtain ⟨y, hy⟩ := (htri₂.exists_comp_x_eq_iff _).mp hm0
      have hyk : y ≫ g = k.hom := by
        have hfst := congrArg (· ≫ biprod.fst) hy
        simpa [g, Category.assoc] using hfst
      obtain ⟨z, hz⟩ := hx.exists_comp_eq x'.property y
      let zbar : s.pt ⟶ (stableQuotientFunctor U X).obj x₀ :=
        (stableQuotientFunctor U X).map (ObjectProperty.homMk z : x' ⟶ x₀)
      refine ⟨zbar, ?_⟩
      rw [Fork.ι_ofι, ← Functor.map_comp, ← hk]
      congr 1
      ext
      change z ≫ (x ≫ g) = k.hom
      rw [← Category.assoc, hz, hyk]
    exact ⟨hex.choose, hex.choose_spec⟩

/-- **Proposition 3.1 (`\label{prop1}`, abelianity)**: when `U ≤ X` is strongly contravariantly
finite in `X` and `X` is strongly contravariantly finite in `C`, the category `mod (X / [U])` of
finitely presented contravariant functors on `X / [U]` is abelian. -/
@[instance_reducible]
noncomputable def abelianModStableQuotient {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    [X.IsClosedUnderBinaryProducts]
    (hU : IsStronglyContravariantlyFiniteIn S U X)
    (hX : IsStronglyContravariantlyFinite S X) :
    Abelian (modCat (stableQuotient U X)) := by
  have : Nonempty (stableQuotient U X) := by
    obtain ⟨u, hu⟩ := ‹U.Nonempty›
    exact ⟨(stableQuotientFunctor U X).obj ⟨u, hUX u hu⟩⟩
  have : HasWeakKernels (stableQuotient U X) := instHasWeakKernelsStableQuotient hUX hU hX
  have : Abelian (RightFreyd (stableQuotient U X)) :=
    CategoryTheory.Preadditive.RightFreyd.abelian
  exact abelianOfEquivalence
    (CategoryTheory.Preadditive.RightFreyd.equivalenceMod (stableQuotient U X)).inverse

/-! ### Left admissible subcategory `X^U_L` -/

/-- The left admissible subcategory `X^U_L` of objects `A : C` admitting a `U`-coexact
`𝔼`-triangle `A ⟶ X₀ ⟶ X₁` with `X₀, X₁ ∈ X`.

*Source discrepancy note*: `main.tex` (line 496) states this condition
with `U`-exactness, whereas well-definedness of `ℍ(A) = 𝔼(-, A)|_X` on `X / [U]` and the
paper's own proofs of Lemma 3.2 (line 526) and Theorem 3.3(2) (line 591) use `U`-coexactness
(`IsCoexactOn S U`). -/
@[expose]
def leftAdmissibleSubcat (S : ExtriangulatedStructure.{w} C) (U X : ObjectProperty C) :
    ObjectProperty C :=
  fun A ↦ ∃ (X₀ X₁ : C) (x : A ⟶ X₀) (y : X₀ ⟶ X₁) (δ : S.EObj X₁ A),
    X X₀ ∧ X X₁ ∧ IsCoexactOn S U x y δ

/-- Unfolding lemma for `leftAdmissibleSubcat`. -/
lemma leftAdmissibleSubcat_def (S : ExtriangulatedStructure.{w} C) (U X : ObjectProperty C)
    (A : C) :
    leftAdmissibleSubcat S U X A =
      ∃ (X₀ X₁ : C) (x : A ⟶ X₀) (y : X₀ ⟶ X₁) (δ : S.EObj X₁ A),
        X X₀ ∧ X X₁ ∧ IsCoexactOn S U x y δ :=
  rfl

/-- Membership characterization for `leftAdmissibleSubcat`. -/
@[simp]
lemma mem_leftAdmissibleSubcat_iff (S : ExtriangulatedStructure.{w} C) (U X : ObjectProperty C)
    (A : C) :
    leftAdmissibleSubcat S U X A ↔
      ∃ (X₀ X₁ : C) (x : A ⟶ X₀) (y : X₀ ⟶ X₁) (δ : S.EObj X₁ A),
        X X₀ ∧ X X₁ ∧ IsCoexactOn S U x y δ :=
  Iff.rfl

/-- Every object of `X` belongs to `X^U_L` via the split `𝔼`-triangle `A ⟶ A ⟶ Z` with `Z` a
zero object in `X`. -/
theorem le_leftAdmissibleSubcat (S : ExtriangulatedStructure.{w} C) (U X : ObjectProperty C)
    [X.ContainsZero] : X ≤ leftAdmissibleSubcat S U X := by
  intro A hA
  obtain ⟨Z, hZ, hXZ⟩ := X.exists_prop_of_containsZero
  let b : A ⊞ Z ≅ A :=
    { hom := biprod.fst
      inv := biprod.inl
      hom_inv_id := by
        apply biprod.hom_ext'
        · simp
        · exact hZ.eq_of_src _ _
      inv_hom_id := by simp }
  have htri : S.IsETriangle (𝟙 A) (0 : A ⟶ Z) 0 := by
    refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero A Z)
    · simp [b]
    · rw [comp_zero]
      exact hZ.eq_of_tgt _ _
  refine ⟨A, Z, 𝟙 A, 0, 0, hA, hXZ, htri, fun {W₀} _ f ↦ ⟨0, ?_⟩⟩
  rw [zero_comp]
  exact (hZ.eq_of_tgt f 0).symm

/-- When `X` is selforthogonal and `U ≤ X`, every extension in `𝔼(U₀, A)` vanishes for `U₀ ∈ U`
and `A ∈ X^U_L`. -/
theorem ext_eq_zero_of_mem_leftAdmissibleSubcat {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X) {A U₀ : C}
    (hA : leftAdmissibleSubcat S U X A) (hU₀ : U U₀) (δ : S.EObj U₀ A) : δ = 0 := by
  obtain ⟨X₀, X₁, x, y, δ₀, hX₀, _, hcoex⟩ := hA
  have hpush0 : S.pushout x δ = 0 := hX.ext_eq_zero (hUX U₀ hU₀) hX₀ (S.pushout x δ)
  obtain ⟨f, rfl⟩ := (hcoex.isETriangle.pushout_x_eq_zero_iff δ).mp hpush0
  obtain ⟨g, rfl⟩ := hcoex.exists_lift hU₀ f
  rw [S.pullback_comp, (hcoex.isETriangle.exists_comp_y_eq_iff y).mpr ⟨𝟙 _, Category.id_comp _⟩,
    map_zero]

/-- Because `A ∈ X^U_L` sits in a triangle `A ⟶ X₀ ⟶ X₁` with `X₀, X₁ ∈ X` and `X` is
selforthogonal, `S.pullback · δ` surjects `(z ⟶ X₁ : Type v)` onto `S.EObj z A`, so
`S.EObj z A` is `v`-small. -/
lemma small_eObj_of_mem_leftAdmissibleSubcat {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) {A z : C}
    (hA : leftAdmissibleSubcat S U X A) (hz : X z) : Small.{v} (S.EObj z A) := by
  obtain ⟨X₀, X₁, x, y, δ, hX₀, _, hcoex⟩ := hA
  refine small_of_surjective.{v} (f := fun f : (z ⟶ X₁) ↦ S.pullback f δ) fun η ↦ ?_
  exact (hcoex.isETriangle.pushout_x_eq_zero_iff η).mp (hX.ext_eq_zero hz hX₀ (S.pushout x η))

/-! ### The restricted extension functor `ℍ` and descent `𝔽 : X^U_L / [X] ⥤ Mod (X / [U])` -/

private noncomputable def leftExtObjCarrier {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X)
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) (x : X.FullSubcategory) :
    AddCommGrpCat.{v} :=
  have : Small.{v} (S.EObj x.obj A.obj) :=
    small_eObj_of_mem_leftAdmissibleSubcat hX A.property x.property
  AddCommGrpCat.of (Shrink.{v} (S.EObj x.obj A.obj))

private noncomputable def leftExtObjCarrierEquiv {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X)
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) (x : X.FullSubcategory) :
    leftExtObjCarrier hX A x ≃+ S.EObj x.obj A.obj :=
  have : Small.{v} (S.EObj x.obj A.obj) :=
    small_eObj_of_mem_leftAdmissibleSubcat hX A.property x.property
  Shrink.addEquiv

private noncomputable def leftExtCarrierHom {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X)
    {A B : (leftAdmissibleSubcat S U X).FullSubcategory} {x y : X.FullSubcategory}
    (φ : S.EObj x.obj A.obj →+ S.EObj y.obj B.obj) :
    leftExtObjCarrier hX A x ⟶ leftExtObjCarrier hX B y :=
  AddCommGrpCat.ofHom
    ((leftExtObjCarrierEquiv hX B y).symm.toAddMonoidHom.comp
      (φ.comp (leftExtObjCarrierEquiv hX A x).toAddMonoidHom))

private lemma leftExtObjCarrierEquiv_carrierHom {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X)
    {A B : (leftAdmissibleSubcat S U X).FullSubcategory} {x y : X.FullSubcategory}
    (φ : S.EObj x.obj A.obj →+ S.EObj y.obj B.obj) (η : leftExtObjCarrier hX A x) :
    leftExtObjCarrierEquiv hX B y (leftExtCarrierHom hX φ η) =
      φ (leftExtObjCarrierEquiv hX A x η) :=
  AddEquiv.apply_symm_apply (leftExtObjCarrierEquiv hX B y) _

private noncomputable def leftExtPullbackHom {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X)
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) {y x : X.FullSubcategory} :
    (y ⟶ x) →+ (leftExtObjCarrier hX A x →+ leftExtObjCarrier hX A y) where
  toFun g := (leftExtCarrierHom hX (S.pullback g.hom)).hom
  map_zero' := by
    refine AddMonoidHom.ext fun δ ↦ (leftExtObjCarrierEquiv hX A y).injective ?_
    change leftExtObjCarrierEquiv hX A y (leftExtCarrierHom hX (S.pullback (0 : y ⟶ x).hom) δ) =
      leftExtObjCarrierEquiv hX A y 0
    rw [leftExtObjCarrierEquiv_carrierHom, map_zero]
    exact S.pullback_zero_mor _
  map_add' g₁ g₂ := by
    refine AddMonoidHom.ext fun δ ↦ (leftExtObjCarrierEquiv hX A y).injective ?_
    change leftExtObjCarrierEquiv hX A y (leftExtCarrierHom hX (S.pullback (g₁ + g₂).hom) δ) =
      leftExtObjCarrierEquiv hX A y
        (leftExtCarrierHom hX (S.pullback g₁.hom) δ +
          leftExtCarrierHom hX (S.pullback g₂.hom) δ)
    rw [leftExtObjCarrierEquiv_carrierHom, map_add, leftExtObjCarrierEquiv_carrierHom,
      leftExtObjCarrierEquiv_carrierHom]
    exact S.pullback_add g₁.hom g₂.hom _

private lemma leftExtPullbackHom_ker {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) {y x : X.FullSubcategory} :
    (subcatProp U X).factorIdeal.hom y x ≤ (leftExtPullbackHom hX A (y := y) (x := x)).ker := by
  intro g hg
  obtain ⟨U₀, hU₀, i, p, hip⟩ := (mem_subcatFactorIdeal_iff hUX).mp hg
  refine AddMonoidHom.ext fun δ ↦ (leftExtObjCarrierEquiv hX A y).injective ?_
  change leftExtObjCarrierEquiv hX A y (leftExtCarrierHom hX (S.pullback g.hom) δ) =
    leftExtObjCarrierEquiv hX A y 0
  rw [leftExtObjCarrierEquiv_carrierHom, map_zero, hip, S.pullback_comp,
    ext_eq_zero_of_mem_leftAdmissibleSubcat hX hUX A.property hU₀
      (S.pullback p (leftExtObjCarrierEquiv hX A x δ)),
    map_zero]

private noncomputable def leftExtPullbackLift {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) {y x : X.FullSubcategory}
    (f : (stableQuotientFunctor U X).obj y ⟶ (stableQuotientFunctor U X).obj x) :
    leftExtObjCarrier hX A x ⟶ leftExtObjCarrier hX A y :=
  AddCommGrpCat.ofHom <|
    (QuotientAddGroup.lift ((subcatProp U X).factorIdeal.hom y x)
      (leftExtPullbackHom hX A) (leftExtPullbackHom_ker hX hUX A))
      (((subcatProp U X).factorIdeal.homAddEquiv y x).symm f)

private lemma leftExtPullbackLift_quotientFunctor_map {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) {y x : X.FullSubcategory} (g : y ⟶ x) :
    leftExtPullbackLift hX hUX A ((stableQuotientFunctor U X).map g) =
      leftExtCarrierHom hX (S.pullback g.hom) := by
  have hsymm : ((subcatProp U X).factorIdeal.homAddEquiv y x).symm
      ((stableQuotientFunctor U X).map g) =
      (g : (y ⟶ x) ⧸ (subcatProp U X).factorIdeal.hom y x) := by
    apply ((subcatProp U X).factorIdeal.homAddEquiv y x).injective
    simp
  refine ConcreteCategory.hom_ext _ _ fun δ ↦ ?_
  change (QuotientAddGroup.lift ((subcatProp U X).factorIdeal.hom y x)
      (leftExtPullbackHom hX A) (leftExtPullbackHom_ker hX hUX A))
      (((subcatProp U X).factorIdeal.homAddEquiv y x).symm
        ((stableQuotientFunctor U X).map g)) δ =
    leftExtCarrierHom hX (S.pullback g.hom) δ
  rw [hsymm, QuotientAddGroup.lift_mk]
  rfl

/-- The image object `ℍ(A) = 𝔼(-, A)|_X` in `Mod (X / [U])`. -/
noncomputable def leftExtFunctorHObj {S : ExtriangulatedStructure.{w} C} {U X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) : ModCat (stableQuotient U X) where
  obj x := leftExtObjCarrier hX A x.unop.as
  map {x y} f := leftExtPullbackLift hX hUX A f.unop
  map_id x := by
    obtain ⟨⟨x₁⟩⟩ := x
    have hid : (𝟙 (op ((stableQuotientFunctor U X).obj x₁))).unop =
        (stableQuotientFunctor U X).map (𝟙 x₁) :=
      unop_id.trans ((stableQuotientFunctor U X).map_id x₁).symm
    change leftExtPullbackLift hX hUX A (𝟙 (op ((stableQuotientFunctor U X).obj x₁))).unop =
      𝟙 (leftExtObjCarrier hX A x₁)
    rw [hid, leftExtPullbackLift_quotientFunctor_map]
    refine ConcreteCategory.hom_ext _ _ fun δ ↦ (leftExtObjCarrierEquiv hX A x₁).injective ?_
    exact (leftExtObjCarrierEquiv_carrierHom hX (S.pullback (𝟙 x₁ : x₁ ⟶ x₁).hom) δ).trans
      (S.pullback_id _)
  map_comp {x y z} f g := by
    obtain ⟨⟨x₁⟩⟩ := x
    obtain ⟨⟨y₁⟩⟩ := y
    obtain ⟨⟨z₁⟩⟩ := z
    obtain ⟨f₀, hf₀⟩ := (stableQuotientFunctor U X).map_surjective f.unop
    obtain ⟨g₀, hg₀⟩ := (stableQuotientFunctor U X).map_surjective g.unop
    have hfg : (f ≫ g).unop = (stableQuotientFunctor U X).map (g₀ ≫ f₀) := by
      rw [unop_comp, ← hf₀, ← hg₀, Functor.map_comp]
    change leftExtPullbackLift hX hUX A (f ≫ g).unop =
      leftExtPullbackLift hX hUX A f.unop ≫ leftExtPullbackLift hX hUX A g.unop
    rw [hfg, ← hf₀, ← hg₀, leftExtPullbackLift_quotientFunctor_map,
      leftExtPullbackLift_quotientFunctor_map, leftExtPullbackLift_quotientFunctor_map]
    refine ConcreteCategory.hom_ext _ _ fun δ ↦ (leftExtObjCarrierEquiv hX A z₁).injective ?_
    rw [ConcreteCategory.comp_apply, leftExtObjCarrierEquiv_carrierHom,
      leftExtObjCarrierEquiv_carrierHom, leftExtObjCarrierEquiv_carrierHom]
    exact S.pullback_comp g₀.hom f₀.hom _

/-- The functor `ℍ : X^U_L ⥤ Mod (X / [U])` sending `A` to `𝔼(-, A)|_X` (line 497). -/
noncomputable def leftExtFunctorH (S : ExtriangulatedStructure.{w} C) {U X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    (leftAdmissibleSubcat S U X).FullSubcategory ⥤ ModCat (stableQuotient U X) where
  obj A := leftExtFunctorHObj hX hUX A
  map {A B} h :=
    { app := fun _ ↦ leftExtCarrierHom hX (S.pushout h.hom)
      naturality := fun {x y} f ↦ by
        obtain ⟨⟨x₁⟩⟩ := x
        obtain ⟨⟨y₁⟩⟩ := y
        obtain ⟨f₀, hf₀⟩ := (stableQuotientFunctor U X).map_surjective f.unop
        change leftExtPullbackLift hX hUX A f.unop ≫ leftExtCarrierHom hX (S.pushout h.hom) =
          leftExtCarrierHom hX (S.pushout h.hom) ≫ leftExtPullbackLift hX hUX B f.unop
        rw [← hf₀, leftExtPullbackLift_quotientFunctor_map, leftExtPullbackLift_quotientFunctor_map]
        refine ConcreteCategory.hom_ext _ _ fun δ ↦ (leftExtObjCarrierEquiv hX B y₁).injective ?_
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          leftExtObjCarrierEquiv_carrierHom, leftExtObjCarrierEquiv_carrierHom,
          leftExtObjCarrierEquiv_carrierHom, leftExtObjCarrierEquiv_carrierHom]
        exact S.pushout_pullback h.hom f₀.hom _ }
  map_id A := by
    refine NatTrans.ext (funext fun x ↦ ConcreteCategory.hom_ext _ _ fun δ ↦ ?_)
    apply (leftExtObjCarrierEquiv hX A x.unop.as).injective
    change leftExtObjCarrierEquiv hX A x.unop.as
        (leftExtCarrierHom hX (S.pushout (𝟙 A.obj)) δ) =
      leftExtObjCarrierEquiv hX A x.unop.as δ
    exact (leftExtObjCarrierEquiv_carrierHom hX (S.pushout (𝟙 A.obj)) δ).trans
      (S.pushout_id _)
  map_comp {A B D} f g := by
    refine NatTrans.ext (funext fun x ↦ ConcreteCategory.hom_ext _ _ fun δ ↦ ?_)
    apply (leftExtObjCarrierEquiv hX D x.unop.as).injective
    change leftExtObjCarrierEquiv hX D x.unop.as
        (leftExtCarrierHom hX (S.pushout (f ≫ g).hom) δ) =
      leftExtObjCarrierEquiv hX D x.unop.as
        (leftExtCarrierHom hX (S.pushout g.hom)
          (leftExtCarrierHom hX (S.pushout f.hom) δ))
    refine (leftExtObjCarrierEquiv_carrierHom hX (S.pushout (f ≫ g).hom) δ).trans ?_
    refine (S.pushout_comp f.hom g.hom _).trans ?_
    have h1 : S.pushout f.hom (leftExtObjCarrierEquiv hX A x.unop.as δ) =
        leftExtObjCarrierEquiv hX B x.unop.as (leftExtCarrierHom hX (S.pushout f.hom) δ) :=
      (leftExtObjCarrierEquiv_carrierHom hX (S.pushout f.hom) δ).symm
    rw [h1]
    exact (leftExtObjCarrierEquiv_carrierHom hX (S.pushout g.hom) _).symm

/-- Canonical additive equivalence identifying `ℍ(A)(x)` with `𝔼(x, A)`. -/
noncomputable def leftExtObjEquiv {S : ExtriangulatedStructure.{w} C} {U X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) (x : stableQuotient U X) :
    ((leftExtFunctorH S hX hUX).obj A).obj (op x) ≃+ S.EObj x.as.obj A.obj :=
  leftExtObjCarrierEquiv hX A x.as

/-- Morphism action of `ℍ(A)` on a quotient morphism `(stableQuotientFunctor U X).map g`
under `leftExtObjEquiv`. -/
lemma leftExtObjEquiv_map_quotientFunctor_map (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) {y x : X.FullSubcategory} (g : y ⟶ x)
    (η : ((leftExtFunctorH S hX hUX).obj A).obj (op ((stableQuotientFunctor U X).obj x))) :
    leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj y)
        (((leftExtFunctorH S hX hUX).obj A).map ((stableQuotientFunctor U X).map g).op η) =
      S.pullback g.hom (leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj x) η) := by
  have h1 := congrArg (fun φ ↦ leftExtObjCarrierEquiv hX A y (φ η))
    (leftExtPullbackLift_quotientFunctor_map hX hUX A g)
  exact h1.trans (leftExtObjCarrierEquiv_carrierHom hX (S.pullback g.hom) η)

/-- Component formula for `ℍ.map h` at `x : stableQuotient U X` under `leftExtObjEquiv`. -/
lemma leftExtObjEquiv_map_app (S : ExtriangulatedStructure.{w} C) {U X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A B : (leftAdmissibleSubcat S U X).FullSubcategory} (h : A ⟶ B)
    (x : stableQuotient U X) (η : ((leftExtFunctorH S hX hUX).obj A).obj (op x)) :
    leftExtObjEquiv hX hUX B x (((leftExtFunctorH S hX hUX).map h).app (op x) η) =
      S.pushout h.hom (leftExtObjEquiv hX hUX A x η) :=
  leftExtObjCarrierEquiv_carrierHom hX (S.pushout h.hom) η

instance instAdditiveLeftExtFunctorH (S : ExtriangulatedStructure.{w} C) {U X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    (leftExtFunctorH S hX hUX).Additive where
  map_add {A B f g} := by
    refine NatTrans.ext (funext fun x ↦ ConcreteCategory.hom_ext _ _ fun δ ↦ ?_)
    obtain ⟨x⟩ := x
    apply (leftExtObjEquiv hX hUX B x).injective
    have hl := leftExtObjEquiv_map_app S hX hUX (f + g) x δ
    have hf := leftExtObjEquiv_map_app S hX hUX f x δ
    have hg := leftExtObjEquiv_map_app S hX hUX g x δ
    have hadd : (((leftExtFunctorH S hX hUX).map f + (leftExtFunctorH S hX hUX).map g).app
        (op x)) δ =
        ((leftExtFunctorH S hX hUX).map f).app (op x) δ +
          ((leftExtFunctorH S hX hUX).map g).app (op x) δ := rfl
    rw [hadd, map_add, hl, hf, hg]
    exact S.pushout_add f.hom g.hom (leftExtObjEquiv hX hUX A x δ)

/-- For any object `M ∈ X`, `ℍ(M) = 0` in `Mod (X / [U])` by selforthogonality of `X`. -/
theorem isZero_leftExtFunctorH_of_mem (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (M : (leftAdmissibleSubcat S U X).FullSubcategory) (hM : X M.obj) :
    IsZero ((leftExtFunctorH S hX hUX).obj M) := by
  rw [Functor.isZero_iff]
  intro x
  refine (IsZero.iff_id_eq_zero _).mpr (ConcreteCategory.hom_ext _ _ fun δ ↦ ?_)
  apply (leftExtObjEquiv hX hUX M x.unop).injective
  simp only [AddCommGrpCat.hom_id, AddMonoidHom.coe_id, id_eq, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply, map_zero]
  exact hX.ext_eq_zero x.unop.as.property hM _

/-- The morphism ideal factoring through `X` lies in the kernel ideal of `ℍ`. -/
lemma factorIdeal_le_kerIdeal_leftExtFunctorH (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    (subcatProp X (leftAdmissibleSubcat S U X)).factorIdeal ≤
      (leftExtFunctorH S hX hUX).kerIdeal := by
  rw [(subcatProp X (leftAdmissibleSubcat S U X)).factorIdeal_le_iff]
  intro A B M hM i p
  rw [Functor.mem_kerIdeal_hom, Functor.map_comp,
    (isZero_leftExtFunctorH_of_mem S hX hUX M hM).eq_of_src ((leftExtFunctorH S hX hUX).map p) 0,
    comp_zero]

/-- The induced functor `𝔽 : X^U_L / [X] ⥤ Mod (X / [U])` obtained by quotienting out `[X]`
(lines 502--508). -/
noncomputable def leftExtFunctorF_Mod (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    quotientCat (subcatProp X (leftAdmissibleSubcat S U X)) ⥤ ModCat (stableQuotient U X) :=
  (subcatProp X (leftAdmissibleSubcat S U X)).factorIdeal.lift
    (leftExtFunctorH S hX hUX) (factorIdeal_le_kerIdeal_leftExtFunctorH S hX hUX)

/-! ### Lemma 3.2: Coherent presentation of `ℍ(A)` -/

private noncomputable def leftExtPresentationPsi {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} {A : (leftAdmissibleSubcat S U X).FullSubcategory}
    {X₁ : C} (hX₁ : X X₁) (δ : S.EObj X₁ A.obj) (z : (stableQuotient U X)ᵒᵖ) :
    (z.unop.as ⟶ ⟨X₁, hX₁⟩) →+ S.EObj z.unop.as.obj A.obj where
  toFun f := S.pullback f.hom δ
  map_zero' := by
    change S.pullback (0 : z.unop.as.obj ⟶ X₁) δ = 0
    exact S.pullback_zero_mor δ
  map_add' f₁ f₂ := by
    change S.pullback (f₁.hom + f₂.hom) δ = S.pullback f₁.hom δ + S.pullback f₂.hom δ
    exact S.pullback_add f₁.hom f₂.hom δ

private lemma leftExtPresentationPsi_ker {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A : (leftAdmissibleSubcat S U X).FullSubcategory} {X₀ X₁ : C} (hX₁ : X X₁)
    {x : A.obj ⟶ X₀} {y : X₀ ⟶ X₁} {δ : S.EObj X₁ A.obj}
    (hcoex : IsCoexactOn S U x y δ) (z : (stableQuotient U X)ᵒᵖ) :
    (subcatProp U X).factorIdeal.hom z.unop.as ⟨X₁, hX₁⟩ ≤
      (leftExtPresentationPsi hX₁ δ z).ker := by
  intro f hf
  obtain ⟨U₀, hU₀, i, p, hip⟩ := (mem_subcatFactorIdeal_iff hUX).mp hf
  obtain ⟨g, rfl⟩ := hcoex.exists_lift hU₀ p
  change S.pullback f.hom δ = 0
  rw [hip, ← Category.assoc, S.pullback_comp,
    (hcoex.isETriangle.exists_comp_y_eq_iff y).mpr ⟨𝟙 _, Category.id_comp _⟩, map_zero]

private noncomputable def leftExtPresentationApp {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A : (leftAdmissibleSubcat S U X).FullSubcategory} {X₀ X₁ : C} (hX₁ : X X₁)
    {x : A.obj ⟶ X₀} {y : X₀ ⟶ X₁} {δ : S.EObj X₁ A.obj}
    (hcoex : IsCoexactOn S U x y δ) (z : (stableQuotient U X)ᵒᵖ) :
    (preadditiveYoneda.obj ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)).obj z ⟶
      ((leftExtFunctorH S hX hUX).obj A).obj z :=
  AddCommGrpCat.ofHom
    ((leftExtObjCarrierEquiv hX A z.unop.as).symm.toAddMonoidHom.comp
      ((QuotientAddGroup.lift ((subcatProp U X).factorIdeal.hom z.unop.as ⟨X₁, hX₁⟩)
        (leftExtPresentationPsi hX₁ δ z) (leftExtPresentationPsi_ker hUX hX₁ hcoex z)).comp
        ((subcatProp U X).factorIdeal.homAddEquiv z.unop.as ⟨X₁, hX₁⟩).symm.toAddMonoidHom))

private lemma leftExtPresentationApp_map {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A : (leftAdmissibleSubcat S U X).FullSubcategory} {X₀ X₁ : C} (hX₁ : X X₁)
    {x : A.obj ⟶ X₀} {y : X₀ ⟶ X₁} {δ : S.EObj X₁ A.obj}
    (hcoex : IsCoexactOn S U x y δ) {z : X.FullSubcategory} (f : z ⟶ ⟨X₁, hX₁⟩) :
    leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj z)
        (leftExtPresentationApp hX hUX hX₁ hcoex (op ((stableQuotientFunctor U X).obj z))
          ((stableQuotientFunctor U X).map f)) =
      S.pullback f.hom δ := by
  have hsymm : ((subcatProp U X).factorIdeal.homAddEquiv z ⟨X₁, hX₁⟩).symm
      ((stableQuotientFunctor U X).map f) =
      (f : (z ⟶ ⟨X₁, hX₁⟩) ⧸ (subcatProp U X).factorIdeal.hom z ⟨X₁, hX₁⟩) := by
    apply ((subcatProp U X).factorIdeal.homAddEquiv z ⟨X₁, hX₁⟩).injective
    simp
  have hdef : leftExtPresentationApp hX hUX hX₁ hcoex
        (op ((stableQuotientFunctor U X).obj z)) ((stableQuotientFunctor U X).map f) =
      (leftExtObjCarrierEquiv hX A z).symm
        ((QuotientAddGroup.lift ((subcatProp U X).factorIdeal.hom z ⟨X₁, hX₁⟩)
          (leftExtPresentationPsi hX₁ δ (op ((stableQuotientFunctor U X).obj z)))
          (leftExtPresentationPsi_ker hUX hX₁ hcoex (op ((stableQuotientFunctor U X).obj z))))
          (((subcatProp U X).factorIdeal.homAddEquiv z ⟨X₁, hX₁⟩).symm
            ((stableQuotientFunctor U X).map f))) :=
    rfl
  change leftExtObjCarrierEquiv hX A z (leftExtPresentationApp hX hUX hX₁ hcoex
    (op ((stableQuotientFunctor U X).obj z)) ((stableQuotientFunctor U X).map f)) = _
  rw [hdef, hsymm, QuotientAddGroup.lift_mk, AddEquiv.apply_symm_apply]
  rfl

/-- Canonical epimorphism `Hom_{X/[U]}(-, X₁) ⟶ ℍ(A)` induced by a `U`-coexact `𝔼`-triangle
`A ⟶ X₀ ⟶ X₁` realizing `δ`. -/
noncomputable def leftExtPresentationPi {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A : (leftAdmissibleSubcat S U X).FullSubcategory} {X₀ X₁ : C} (hX₁ : X X₁)
    {x : A.obj ⟶ X₀} {y : X₀ ⟶ X₁} {δ : S.EObj X₁ A.obj}
    (hcoex : IsCoexactOn S U x y δ) :
    preadditiveYoneda.obj ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩) ⟶
      (leftExtFunctorH S hX hUX).obj A where
  app z := leftExtPresentationApp hX hUX hX₁ hcoex z
  naturality {z w} u := by
    obtain ⟨z₀⟩ := z
    obtain ⟨w₀⟩ := w
    obtain ⟨z₁⟩ := z₀
    obtain ⟨w₁⟩ := w₀
    obtain ⟨u₀, hu₀⟩ := (stableQuotientFunctor U X).map_surjective u.unop
    have huop : u = ((stableQuotientFunctor U X).map u₀).op := Quiver.Hom.unop_inj hu₀.symm
    rw [huop]
    refine ConcreteCategory.hom_ext _ _ fun fbar ↦ ?_
    obtain ⟨f, rfl⟩ := (stableQuotientFunctor U X).map_surjective fbar
    apply (leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj w₁)).injective
    have hlhs :
        leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj w₁)
          (((preadditiveYoneda.obj ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)).map
              ((stableQuotientFunctor U X).map u₀).op ≫
            leftExtPresentationApp hX hUX hX₁ hcoex (op ((stableQuotientFunctor U X).obj w₁)))
            ((stableQuotientFunctor U X).map f)) =
        S.pullback (u₀.hom ≫ f.hom) δ := by
      have h1 :
          ((preadditiveYoneda.obj ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)).map
              ((stableQuotientFunctor U X).map u₀).op ≫
            leftExtPresentationApp hX hUX hX₁ hcoex (op ((stableQuotientFunctor U X).obj w₁)))
            ((stableQuotientFunctor U X).map f) =
          leftExtPresentationApp hX hUX hX₁ hcoex (op ((stableQuotientFunctor U X).obj w₁))
            ((stableQuotientFunctor U X).map (u₀ ≫ f)) := by
        refine (ConcreteCategory.comp_apply _ _ _).trans ?_
        rw [preadditiveYoneda_obj_map_apply, Quiver.Hom.unop_op, ← Functor.map_comp]
      exact (congrArg (leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj w₁)) h1).trans
        (leftExtPresentationApp_map hX hUX hX₁ hcoex (u₀ ≫ f))
    have hrhs :
        leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj w₁)
          ((leftExtPresentationApp hX hUX hX₁ hcoex (op ((stableQuotientFunctor U X).obj z₁)) ≫
            ((leftExtFunctorH S hX hUX).obj A).map ((stableQuotientFunctor U X).map u₀).op)
            ((stableQuotientFunctor U X).map f)) =
        S.pullback u₀.hom (S.pullback f.hom δ) := by
      have h1 :
          (leftExtPresentationApp hX hUX hX₁ hcoex (op ((stableQuotientFunctor U X).obj z₁)) ≫
            ((leftExtFunctorH S hX hUX).obj A).map ((stableQuotientFunctor U X).map u₀).op)
            ((stableQuotientFunctor U X).map f) =
          ((leftExtFunctorH S hX hUX).obj A).map ((stableQuotientFunctor U X).map u₀).op
            (leftExtPresentationApp hX hUX hX₁ hcoex (op ((stableQuotientFunctor U X).obj z₁))
              ((stableQuotientFunctor U X).map f)) :=
        ConcreteCategory.comp_apply _ _ _
      exact (congrArg (leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj w₁)) h1).trans
        ((leftExtObjEquiv_map_quotientFunctor_map S hX hUX A u₀ _).trans
          (congrArg (S.pullback u₀.hom) (leftExtPresentationApp_map hX hUX hX₁ hcoex f)))
    exact (hlhs.trans (S.pullback_comp u₀.hom f.hom δ)).trans hrhs.symm

/-- Evaluation of `leftExtPresentationPi` on a quotient morphism
`(stableQuotientFunctor U X).map f` under `leftExtObjEquiv`. -/
lemma leftExtPresentationPi_app_map {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A : (leftAdmissibleSubcat S U X).FullSubcategory} {X₀ X₁ : C} (hX₁ : X X₁)
    {x : A.obj ⟶ X₀} {y : X₀ ⟶ X₁} {δ : S.EObj X₁ A.obj}
    (hcoex : IsCoexactOn S U x y δ) {z : X.FullSubcategory} (f : z ⟶ ⟨X₁, hX₁⟩) :
    leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj z)
        ((leftExtPresentationPi hX hUX hX₁ hcoex).app (op ((stableQuotientFunctor U X).obj z))
          ((stableQuotientFunctor U X).map f)) =
      S.pullback f.hom δ :=
  leftExtPresentationApp_map hX hUX hX₁ hcoex f

/-- Composition `Hom_{X/[U]}(-, y) ≫ leftExtPresentationPi` vanishes. -/
lemma leftExtPresentationPi_comp_zero {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A : (leftAdmissibleSubcat S U X).FullSubcategory} {X₀ X₁ : C} (hX₀ : X X₀) (hX₁ : X X₁)
    {x : A.obj ⟶ X₀} {y : X₀ ⟶ X₁} {δ : S.EObj X₁ A.obj}
    (hcoex : IsCoexactOn S U x y δ) :
    preadditiveYoneda.map ((stableQuotientFunctor U X).map
      (ObjectProperty.homMk y : (⟨X₀, hX₀⟩ : X.FullSubcategory) ⟶ ⟨X₁, hX₁⟩)) ≫
      leftExtPresentationPi hX hUX hX₁ hcoex = 0 := by
  rw [TauCeti.preadditiveYoneda_map_comp_eq_zero_iff]
  apply (leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj ⟨X₀, hX₀⟩)).injective
  rw [leftExtPresentationPi_app_map, map_zero]
  exact (hcoex.isETriangle.exists_comp_y_eq_iff y).mpr ⟨𝟙 _, Category.id_comp _⟩

private noncomputable def isColimitCokernelCoforkOfPointwiseExact
    {D : Type u} [Category.{v} D] [Preadditive D]
    {X₁ X₀ : D} {f : X₁ ⟶ X₀} {F : Dᵒᵖ ⥤ AddCommGrpCat.{v}}
    (p : preadditiveYoneda.obj X₀ ⟶ F) (w : preadditiveYoneda.map f ≫ p = 0)
    (hsurj : ∀ (z : D) (y : F.obj (op z)), ∃ u : z ⟶ X₀, p.app (op z) u = y)
    (hexact : ∀ (z : D) (u : z ⟶ X₀), p.app (op z) u = 0 → ∃ v : z ⟶ X₁, v ≫ f = u) :
    IsColimit (CokernelCofork.ofπ p w) := by
  have hwd : ∀ {Z : ModCat D} (s : preadditiveYoneda.obj X₀ ⟶ Z)
      (_ : preadditiveYoneda.map f ≫ s = 0) (z : Dᵒᵖ) {u₁ u₂ : z.unop ⟶ X₀},
      p.app z u₁ = p.app z u₂ → s.app z u₁ = s.app z u₂ := by
    intro Z s hs z u₁ u₂ hu
    let u₁' : (preadditiveYoneda.obj X₀).obj z := u₁
    let u₂' : (preadditiveYoneda.obj X₀).obj z := u₂
    have h0 : p.app z (u₁' - u₂') = 0 := by
      change (p.app z).hom (u₁' - u₂') = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hu
    obtain ⟨v, hv⟩ := hexact z.unop (u₁ - u₂) h0
    have hcomp : s.app z (v ≫ f : z.unop ⟶ X₀) = 0 := by
      have hnat := congrArg (fun α ↦ α.app z (v : (preadditiveYoneda.obj X₁).obj z)) hs
      have hcomp' : (preadditiveYoneda.map f ≫ s).app z v =
          s.app z (v ≫ f : z.unop ⟶ X₀) := rfl
      rw [hcomp'] at hnat
      exact hnat
    have hv' : (v ≫ f : z.unop ⟶ X₀) = u₁' - u₂' := hv
    rw [hv'] at hcomp
    have hsub : (s.app z).hom (u₁' - u₂') = s.app z u₁' - s.app z u₂' := map_sub _ _ _
    exact sub_eq_zero.mp (hsub.symm.trans hcomp)
  refine CokernelCofork.IsColimit.ofπ p w
    (fun {Z} s hs ↦
      { app := fun z ↦
          let choosePre (y : F.obj z) : z.unop ⟶ X₀ := (hsurj z.unop y).choose
          have hchoose (y : F.obj z) : p.app z (choosePre y) = y :=
            (hsurj z.unop y).choose_spec
          AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun y ↦ s.app z (choosePre y))
            (fun y₁ y₂ ↦ by
              let c₁ : (preadditiveYoneda.obj X₀).obj z := choosePre y₁
              let c₂ : (preadditiveYoneda.obj X₀).obj z := choosePre y₂
              have hp : p.app z (choosePre (y₁ + y₂)) = p.app z (c₁ + c₂) := by
                change (p.app z).hom (choosePre (y₁ + y₂)) = (p.app z).hom (c₁ + c₂)
                rw [map_add]
                dsimp [c₁, c₂]
                rw [hchoose, hchoose, hchoose]
              have heq := hwd s hs z hp
              have hadd : (s.app z).hom (c₁ + c₂) = s.app z c₁ + s.app z c₂ := map_add _ _ _
              exact heq.trans hadd))
        naturality := fun {z w'} g ↦ by
          ext y
          obtain ⟨u, rfl⟩ := hsurj z.unop y
          let choosePreZ (a : F.obj z) : z.unop ⟶ X₀ := (hsurj z.unop a).choose
          let choosePreW (a : F.obj w') : w'.unop ⟶ X₀ := (hsurj w'.unop a).choose
          have hchooseZ (a : F.obj z) : p.app z (choosePreZ a) = a :=
            (hsurj z.unop a).choose_spec
          have hchooseW (a : F.obj w') : p.app w' (choosePreW a) = a :=
            (hsurj w'.unop a).choose_spec
          have hnat_p := congrArg (fun α ↦ α u) (p.naturality g)
          change ((preadditiveYoneda.obj X₀).map g ≫ p.app w') u =
            (p.app z ≫ F.map g) u at hnat_p
          have hp1 : ((preadditiveYoneda.obj X₀).map g ≫ p.app w') u =
              p.app w' (g.unop ≫ u) := rfl
          have hp2 : (p.app z ≫ F.map g) u = F.map g (p.app z u) := rfl
          rw [hp1, hp2] at hnat_p
          have hpW : p.app w' (choosePreW (F.map g (p.app z u))) =
              p.app w' (g.unop ≫ u) := (hchooseW _).trans hnat_p.symm
          have hnat_s := congrArg (fun α ↦ α u) (s.naturality g)
          change ((preadditiveYoneda.obj X₀).map g ≫ s.app w') u =
            (s.app z ≫ Z.map g) u at hnat_s
          have hs1 : ((preadditiveYoneda.obj X₀).map g ≫ s.app w') u =
              s.app w' (g.unop ≫ u) := rfl
          have hs2 : (s.app z ≫ Z.map g) u = Z.map g (s.app z u) := rfl
          rw [hs1, hs2] at hnat_s
          change s.app w' (choosePreW (F.map g (p.app z u))) =
            Z.map g (s.app z (choosePreZ (p.app z u)))
          rw [hwd s hs w' hpW, hwd s hs z (hchooseZ _)]
          exact hnat_s })
    (fun {Z} s hs ↦ by
      ext z (u : z.unop ⟶ X₀)
      exact hwd s hs z ((hsurj z.unop (p.app z u)).choose_spec))
    (fun {Z} s hs m hm ↦ by
      ext z y
      obtain ⟨u, rfl⟩ := hsurj z.unop y
      have h1 := congrArg (fun α ↦ α.app z u) hm
      have h2 : (p ≫ m).app z u = m.app z (p.app z u) := rfl
      rw [h2] at h1
      rw [h1]
      exact (hwd s hs z ((hsurj z.unop (p.app z u)).choose_spec)).symm)

/-- The cokernel cofork witnessing `leftExtPresentationPi` as a cokernel of
`preadditiveYoneda.map (stableQuotientFunctor.map y)`. -/
noncomputable def leftExtFunctorH_exact_isColimit {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A : (leftAdmissibleSubcat S U X).FullSubcategory} {X₀ X₁ : C} (hX₀ : X X₀) (hX₁ : X X₁)
    {x : A.obj ⟶ X₀} {y : X₀ ⟶ X₁} {δ : S.EObj X₁ A.obj}
    (hcoex : IsCoexactOn S U x y δ) :
    IsColimit (CokernelCofork.ofπ (leftExtPresentationPi hX hUX hX₁ hcoex)
      (leftExtPresentationPi_comp_zero hX hUX hX₀ hX₁ hcoex)) := by
  refine isColimitCokernelCoforkOfPointwiseExact
    (leftExtPresentationPi hX hUX hX₁ hcoex)
    (leftExtPresentationPi_comp_zero hX hUX hX₀ hX₁ hcoex)
    (fun z η ↦ ?_) (fun z u hu ↦ ?_)
  · obtain ⟨z₀⟩ := z
    have hpush0 : S.pushout x
        (leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj z₀) η) = 0 :=
      hX.ext_eq_zero z₀.property hX₀ _
    obtain ⟨f, hf⟩ := (hcoex.isETriangle.pushout_x_eq_zero_iff _).mp hpush0
    refine ⟨(stableQuotientFunctor U X).map (ObjectProperty.homMk f : z₀ ⟶ ⟨X₁, hX₁⟩), ?_⟩
    apply (leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj z₀)).injective
    exact (leftExtPresentationPi_app_map hX hUX hX₁ hcoex _).trans hf
  · obtain ⟨z₀⟩ := z
    obtain ⟨f, rfl⟩ := (stableQuotientFunctor U X).map_surjective u
    have hpull0 : S.pullback f.hom δ = 0 :=
      (leftExtPresentationPi_app_map hX hUX hX₁ hcoex f).symm.trans
        ((congrArg (leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj z₀)) hu).trans
          (map_zero _))
    obtain ⟨g, hg⟩ := (hcoex.isETriangle.exists_comp_y_eq_iff f.hom).mp hpull0
    refine ⟨(stableQuotientFunctor U X).map (ObjectProperty.homMk g : z₀ ⟶ ⟨X₀, hX₀⟩), ?_⟩
    rw [← Functor.map_comp]
    congr 1
    ext
    exact hg

/-- **Lemma 3.2 (`\label{lemma1}`, cokernel presentation)**: for every `U`-coexact `𝔼`-triangle
`A ⟶ X₀ ⟶ X₁` with `X₀, X₁ ∈ X`, the sequence
`Hom_{X/[U]}(-, X₀) ⟶ Hom_{X/[U]}(-, X₁) ⟶ ℍ(A) ⟶ 0` is exact in `Mod (X / [U])`. -/
theorem leftExtFunctorH_exact {S : ExtriangulatedStructure.{w} C} {U X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A : (leftAdmissibleSubcat S U X).FullSubcategory} {X₀ X₁ : C} (hX₀ : X X₀) (hX₁ : X X₁)
    {x : A.obj ⟶ X₀} {y : X₀ ⟶ X₁} {δ : S.EObj X₁ A.obj}
    (hcoex : IsCoexactOn S U x y δ) :
    ∃ (p : preadditiveYoneda.obj ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩) ⟶
          (leftExtFunctorH S hX hUX).obj A)
      (hp : preadditiveYoneda.map ((stableQuotientFunctor U X).map
        (ObjectProperty.homMk y : (⟨X₀, hX₀⟩ : X.FullSubcategory) ⟶ ⟨X₁, hX₁⟩)) ≫ p = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ p hp)) :=
  ⟨leftExtPresentationPi hX hUX hX₁ hcoex,
    leftExtPresentationPi_comp_zero hX hUX hX₀ hX₁ hcoex,
    ⟨leftExtFunctorH_exact_isColimit hX hUX hX₀ hX₁ hcoex⟩⟩

/-- **Lemma 3.2 (`\label{lemma1}`, finite presentation)**: for every `A ∈ X^U_L`, `ℍ(A)` is
finitely presented as a contravariant functor on `X / [U]`. -/
theorem isFinitelyPresented_leftExtFunctorH_obj (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) :
    TauCeti.isFinitelyPresentedFunctor (stableQuotient U X)
      ((leftExtFunctorH S hX hUX).obj A) := by
  obtain ⟨X₀, X₁, x, y, δ, hX₀, hX₁, hcoex⟩ := A.property
  obtain ⟨p, hp, hcolim⟩ := leftExtFunctorH_exact hX hUX hX₀ hX₁ hcoex
  exact TauCeti.isFinitelyPresentedFunctor_iff_exists_isColimit.mpr ⟨_, _, _, p, hp, hcolim⟩

end

end Papers.arxiv_2408_14098
