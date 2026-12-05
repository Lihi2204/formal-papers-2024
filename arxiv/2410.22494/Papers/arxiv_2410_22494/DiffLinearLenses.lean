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

public import Papers.arxiv_2410_22494.Lenses
public import Papers.arxiv_2410_22494.DiffLinearCat

/-!
# Pushforward Chain Rule, Reverse Differential Lenses, and Kerjean--Pédrot Factorization

This module develops the differential calculus and lens/Dialectica constructions on a classical
Differential Linear Logic (DiLL) category `C` (Barbarossa, `arXiv:2410.22494`, Sections 2.2,
3, and 4):

* Restriction (`restr`, `coKlRestr`), coKleisli points (`bangPt`), uncurried elements
  (`uncurryElem`), pushforward at a point (`pushforwardAt`), and iterated evaluation (`evalVec`),
  together with the algebraic identities needed for Lemma 2.4 (`lm:lift`) and Theorem 2.6
  (`th:main`).
* Multi-variable coKleisli contexts (`ctxObj`, `ctxBang`, `ctxSeelyIso`, `CtxVar`, `ElemTuple`,
  `ctxTuple`, `evalAt`, `fixOthers`, `ctxLam`, `evalApp`) and **Lemma 2.5** (`lm:chain_rule`,
  `pushforwardAt_fixOthers_evalApp`).
* **Proposition 3.5** (`prop:difcat_to_lenses`, `dillToELens`): the reverse-differential functor
  $D : \mathcal{C}_! \to \mathcal{E}\mathrm{Lens}(\mathcal{C}_!)$.
* **Corollary 4.5(1)** (`cor:no_subsets`, `dillToDial` and `dillToDial_eq_comp`): strict
  factorization of the Kerjean--Pédrot functor $\mathcal{C}_! \to \mathrm{Dial}(\mathcal{C}_!)$
  through $\mathcal{E}\mathrm{Lens}(\mathcal{C}_!) \xrightarrow{G}
  \mathcal{E}\mathrm{Dial}(\mathcal{C}_!) \hookrightarrow \mathrm{Dial}(\mathcal{C}_!)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.SymmetricCategory
open scoped ZeroObject

universe v u

section RestrictionAndPushforward

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

open ClassicalDiLLCategory

/-! ### 1. Restriction, coKleisli points, pushforward at a point, and `evalVec` -/

/-- Restriction $f|_e : A \to F$ of a curried arrow $f : A \to (E \multimap F)$ along a global
element $e : 1 \to E$ (Section 2.2, Note 2). -/
def restr {A E F : C} (f : A ⟶ (E ⟶[C] F)) (e : 𝟙_ C ⟶ E) : A ⟶ F :=
  (λ_ A).inv ≫ (e ⊗ₘ 𝟙 A) ≫ MonoidalClosed.uncurry f

omit [SymmetricCategory C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] in
theorem restr_def {A E F : C} (f : A ⟶ (E ⟶[C] F)) (e : 𝟙_ C ⟶ E) :
    restr f e = (λ_ A).inv ≫ (e ⊗ₘ 𝟙 A) ≫ MonoidalClosed.uncurry f := by unfold restr; rfl

@[simp]
theorem restr_zero {A E F : C} (e : 𝟙_ C ⟶ E) : restr (0 : A ⟶ (E ⟶[C] F)) e = 0 := by
  rw [restr_def, uncurry_zero, Limits.comp_zero, Limits.comp_zero]

@[simp]
theorem restr_add {A E F : C} (f g : A ⟶ (E ⟶[C] F)) (e : 𝟙_ C ⟶ E) :
    restr (f + g) e = restr f e + restr g e := by
  rw [restr_def, uncurry_add, CMonEnriched.comp_add, CMonEnriched.comp_add, restr_def, restr_def]

omit [SymmetricCategory C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] in
@[simp]
theorem comp_restr {A' A E F : C} (u : A' ⟶ A) (f : A ⟶ (E ⟶[C] F)) (e : 𝟙_ C ⟶ E) :
    restr (u ≫ f) e = u ≫ restr f e := by
  rw [restr_def, restr_def, MonoidalClosed.uncurry_natural_left, ← id_tensorHom]
  have h1 : (e ⊗ₘ 𝟙 A') ≫ (𝟙 E ⊗ₘ u) = (𝟙 (𝟙_ C) ⊗ₘ u) ≫ (e ⊗ₘ 𝟙 A) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (e ⊗ₘ 𝟙 A'), h1, Category.assoc, leftUnitor_inv_naturality_assoc]
  simp only [id_tensorHom]

omit [SymmetricCategory C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] in
@[simp]
theorem restr_curry {A E F : C} (h : E ⊗ A ⟶ F) (e : 𝟙_ C ⟶ E) :
    restr (MonoidalClosed.curry h) e = (λ_ A).inv ≫ (e ⊗ₘ 𝟙 A) ≫ h := by
  rw [restr_def, MonoidalClosed.uncurry_curry]

/-- Key duality-restriction commutation used in Lemma 2.4 (`lm:lift`, rule `bind`) and
Theorem 2.6: $\left((s \gg g)^\perp|_e\right)^\perp = \left(s^\perp|_e\right)^\perp \gg g$. -/
theorem dualMap_restr_dualHom {A D E F : C}
    (s : (dual (C := C)).obj (.op (E ⟶[C] F)) ⟶ (dual (C := C)).obj (.op D))
    (g : (dual (C := C)).obj (.op D) ⟶ (dual (C := C)).obj (.op A))
    (e : 𝟙_ C ⟶ E) :
    dualMap (restr (dualHom (s ≫ g)) e) = dualMap (restr (dualHom s) e) ≫ g := by
  rw [dualHom_comp, comp_restr, dualMap_comp, dualMap_dualHom]

/-- Global banged point `bangPt a : 𝟙_ C ⟶ !A` associated to a coKleisli element
`a : !0 ⟶ A`. -/
def bangPt {A : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) : 𝟙_ C ⟶ (bang (C := C)).obj A :=
  (seelyUnit (C := C)).hom ≫ prom a

theorem bangPt_def {A : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    bangPt a = (seelyUnit (C := C)).hom ≫ prom a := by unfold bangPt; rfl

@[reassoc (attr := simp)]
theorem wkn_zero_comp_seelyUnit_hom :
    wkn (0 : C) ≫ (seelyUnit (C := C)).hom = 𝟙 ((bang (C := C)).obj (0 : C)) := by
  have hw : wkn (0 : C) = (seelyUnit (C := C)).inv := by
    rw [← Category.id_comp (wkn (0 : C)), ← Iso.inv_hom_id (seelyUnit (C := C)),
      Category.assoc, seelyUnit_wkn, Category.comp_id]
  rw [hw, Iso.inv_hom_id]

@[reassoc (attr := simp)]
theorem bangPt_wkn {A : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    bangPt a ≫ wkn A = 𝟙 (𝟙_ C) := by
  rw [bangPt_def, Category.assoc, prom_wkn, seelyUnit_wkn]

@[reassoc]
theorem bangPt_ctr {A : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    bangPt a ≫ ctr A = (λ_ (𝟙_ C)).inv ≫ (bangPt a ⊗ₘ bangPt a) := by
  rw [bangPt_def, Category.assoc, prom_ctr, ← Category.assoc (seelyUnit (C := C)).hom,
    seelyUnit_ctr, Category.assoc, tensorHom_comp_tensorHom]

@[reassoc (attr := simp)]
theorem bangPt_prom {A B : C} (a : (bang (C := C)).obj (0 : C) ⟶ A)
    (f : (bang (C := C)).obj A ⟶ B) : bangPt a ≫ prom f = bangPt (prom a ≫ f) := by
  rw [bangPt_def, bangPt_def, Category.assoc, prom_comp_prom]

@[reassoc (attr := simp)]
theorem bangPt_d {A : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    bangPt a ≫ d A = (seelyUnit (C := C)).hom ≫ a := by
  rw [bangPt_def, Category.assoc, prom_comp_d]

/-- CoKleisli restriction $f|_e : !A \to F$ of $f : !A \to (!E \multimap F)$ along
$e : !0 \to E$. -/
def coKlRestr {A E F : C}
    (f : (bang (C := C)).obj A ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (e : (bang (C := C)).obj (0 : C) ⟶ E) : (bang (C := C)).obj A ⟶ F :=
  restr f (bangPt e)

theorem coKlRestr_def {A E F : C}
    (f : (bang (C := C)).obj A ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    coKlRestr f e = restr f (bangPt e) := by unfold coKlRestr; rfl

@[simp]
theorem coKlRestr_zero {A E F : C} (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    coKlRestr (0 : (bang (C := C)).obj A ⟶ ((bang (C := C)).obj E ⟶[C] F)) e = 0 := by
  rw [coKlRestr_def, restr_zero]

@[simp]
theorem coKlRestr_add {A E F : C}
    (f g : (bang (C := C)).obj A ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    coKlRestr (f + g) e = coKlRestr f e + coKlRestr g e := by
  rw [coKlRestr_def, coKlRestr_def, coKlRestr_def, restr_add]

@[simp]
theorem prom_comp_coKlRestr {A' A E F : C}
    (h : (bang (C := C)).obj A' ⟶ A)
    (f : (bang (C := C)).obj A ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    coKlRestr (prom h ≫ f) e = prom h ≫ coKlRestr f e := by
  rw [coKlRestr_def, coKlRestr_def, comp_restr]

/-- Uncurrying a coKleisli function element `f : !0 ⟶ (!E ⟶[C] F)` to a coKleisli arrow
`!E ⟶ F`. -/
def uncurryElem {E F : C}
    (f : (bang (C := C)).obj (0 : C) ⟶ ((bang (C := C)).obj E ⟶[C] F)) :
    (bang (C := C)).obj E ⟶ F :=
  (ρ_ ((bang (C := C)).obj E)).inv ≫ MonoidalClosed.uncurry ((seelyUnit (C := C)).hom ≫ f)

theorem uncurryElem_def {E F : C}
    (f : (bang (C := C)).obj (0 : C) ⟶ ((bang (C := C)).obj E ⟶[C] F)) :
    uncurryElem f =
      (ρ_ ((bang (C := C)).obj E)).inv ≫ MonoidalClosed.uncurry ((seelyUnit (C := C)).hom ≫ f) := by
  unfold uncurryElem; rfl

@[reassoc]
theorem bangPt_comp_uncurryElem {E F : C}
    (f : (bang (C := C)).obj (0 : C) ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    bangPt e ≫ uncurryElem f = (seelyUnit (C := C)).hom ≫ coKlRestr f e := by
  rw [uncurryElem_def, coKlRestr_def, restr_def, MonoidalClosed.uncurry_natural_left,
    ← id_tensorHom]
  have h1 : bangPt e ≫ (ρ_ ((bang (C := C)).obj E)).inv ≫
      (𝟙 ((bang (C := C)).obj E) ⊗ₘ (seelyUnit (C := C)).hom) =
      (seelyUnit (C := C)).hom ≫ (λ_ ((bang (C := C)).obj (0 : C))).inv ≫
        (bangPt e ⊗ₘ 𝟙 ((bang (C := C)).obj (0 : C))) := by
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, leftUnitor_inv_naturality_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      unitors_inv_equal]
  simpa only [Category.assoc] using congrArg (· ≫ MonoidalClosed.uncurry f) h1

@[reassoc (attr := simp)]
theorem prom_comp_uncurryElem {E F : C}
    (f : (bang (C := C)).obj (0 : C) ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    prom e ≫ uncurryElem f = coKlRestr f e := by
  have h := congrArg ((seelyUnit (C := C)).inv ≫ ·) (bangPt_comp_uncurryElem f e)
  simpa [bangPt_def, Category.assoc] using h

/-- Pushforward of `f : !A ⟶ B` at a coKleisli point `a : !0 ⟶ A`, yielding a linear arrow
$f_* a : A \to B$ (Section 2.2, Note 2). -/
def pushforwardAt {A B : C} (f : (bang (C := C)).obj A ⟶ B)
    (a : (bang (C := C)).obj (0 : C) ⟶ A) : A ⟶ B :=
  (ρ_ A).inv ≫ (𝟙 A ⊗ₘ bangPt a) ≫ partialDeriv f

theorem pushforwardAt_def {A B : C} (f : (bang (C := C)).obj A ⟶ B)
    (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt f a = (ρ_ A).inv ≫ (𝟙 A ⊗ₘ bangPt a) ≫ partialDeriv f := by
  unfold pushforwardAt; rfl

/-- Compatibility of `pushforwardAt` with the curried `pushforward` from Note 2:
$f_* a = \rho_A^{-1} \gg \mathrm{uncurry}(\mathrm{bangPt}(a) \gg f_*)$. -/
theorem pushforwardAt_eq_uncurry_pushforward {A B : C} (f : (bang (C := C)).obj A ⟶ B)
    (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt f a = (ρ_ A).inv ≫ MonoidalClosed.uncurry (bangPt a ≫ pushforward f) := by
  rw [pushforwardAt_def, pushforward_def, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, ← id_tensorHom]

@[simp]
theorem pushforwardAt_zero {A B : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt (0 : (bang (C := C)).obj A ⟶ B) a = 0 := by
  rw [pushforwardAt_def, partialDeriv_def, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]

@[simp]
theorem pushforwardAt_add {A B : C} (f g : (bang (C := C)).obj A ⟶ B)
    (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt (f + g) a = pushforwardAt f a + pushforwardAt g a := by
  rw [pushforwardAt_def, partialDeriv_def, CMonEnriched.comp_add, CMonEnriched.comp_add,
    CMonEnriched.comp_add, pushforwardAt_def, pushforwardAt_def, partialDeriv_def, partialDeriv_def]

@[simp]
theorem pushforwardAt_comp_linear {A B D : C} (f : (bang (C := C)).obj A ⟶ B) (u : B ⟶ D)
    (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt (f ≫ u) a = pushforwardAt f a ≫ u := by
  simp only [pushforwardAt_def, partialDeriv_def, Category.assoc]

@[simp]
theorem pushforwardAt_d {A : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt (d A) a = 𝟙 A := by
  rw [pushforwardAt_def, partialDeriv_def, deriving_d_eq, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, bangPt_wkn, tensorHom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

@[simp]
theorem pushforwardAt_wkn {A : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt (wkn A) a = 0 := by
  rw [pushforwardAt_def, partialDeriv_def, deriving_wkn_eq, Limits.comp_zero, Limits.comp_zero]

theorem pushforwardAt_const {A B : C} (u : 𝟙_ C ⟶ B) (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt (wkn A ≫ u) a = 0 := by
  rw [pushforwardAt_comp_linear, pushforwardAt_wkn, Limits.zero_comp]

/-- Commutation of pushforward at a point with restriction (used in Theorem 2.6, `lam` case). -/
theorem pushforwardAt_restr {A E F : C} (f : (bang (C := C)).obj A ⟶ (E ⟶[C] F))
    (a : (bang (C := C)).obj (0 : C) ⟶ A) (e : 𝟙_ C ⟶ E) :
    restr (pushforwardAt f a) e = pushforwardAt (restr f e) a := by
  rw [pushforwardAt_def, pushforwardAt_def, partialDeriv_def, partialDeriv_def,
    comp_restr, comp_restr, comp_restr]

/-- Commutation of pushforward at a point with coKleisli restriction. -/
theorem pushforwardAt_coKlRestr {A E F : C}
    (f : (bang (C := C)).obj A ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (a : (bang (C := C)).obj (0 : C) ⟶ A) (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    restr (pushforwardAt f a) (bangPt e) = pushforwardAt (coKlRestr f e) a :=
  pushforwardAt_restr f a (bangPt e)

/-- Shared coherence helper for `(ρ_ A).inv ≫ (𝟙 A ⊗ₘ bangPt a) ≫ (𝟙 A ⊗ₘ ctr A) ≫ α⁻¹`. -/
@[reassoc]
private theorem rightUnitor_bangPt_ctr {A : C} (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    (ρ_ A).inv ≫ (𝟙 A ⊗ₘ bangPt a) ≫ (𝟙 A ⊗ₘ ctr A) ≫
      (α_ A ((bang (C := C)).obj A) ((bang (C := C)).obj A)).inv =
    (ρ_ A).inv ≫ ((ρ_ A).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((𝟙 A ⊗ₘ bangPt a) ⊗ₘ bangPt a) := by
  have hctr : (𝟙 A ⊗ₘ bangPt a) ≫ (𝟙 A ⊗ₘ ctr A) =
      (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (𝟙 A ⊗ₘ (bangPt a ⊗ₘ bangPt a)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, bangPt_ctr]
  have htriInv : (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv =
      (ρ_ A).inv ⊗ₘ 𝟙 (𝟙_ C) := by
    rw [← cancel_mono ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).hom))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have htri : (α_ A (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).hom) =
        (ρ_ A).hom ⊗ₘ 𝟙 (𝟙_ C) := by simp [id_tensorHom, tensorHom_id]
    rw [htri, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id,
      tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id, tensorHom_id, id_whiskerRight]
  have hnat : (𝟙 A ⊗ₘ (bangPt a ⊗ₘ bangPt a)) ≫
      (α_ A ((bang (C := C)).obj A) ((bang (C := C)).obj A)).inv =
      (α_ A (𝟙_ C) (𝟙_ C)).inv ≫ ((𝟙 A ⊗ₘ bangPt a) ⊗ₘ bangPt a) := by
    simpa [id_tensorHom] using associator_inv_naturality (𝟙 A) (bangPt a) (bangPt a)
  rw [← Category.assoc (𝟙 A ⊗ₘ bangPt a), hctr, Category.assoc, hnat,
    ← Category.assoc (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).inv), htriInv]

omit [SymmetricCategory C] [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C]
  [HasBinaryBiproducts C] [ClassicalDiLLCategory C] in
/-- Shared right-unitor factoring helper. -/
@[reassoc]
private theorem rightUnitor_tensor_split {A B D : C} (u : A ⊗ 𝟙_ C ⟶ B) (v : 𝟙_ C ⟶ D) :
    (ρ_ A).inv ≫ ((ρ_ A).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ (u ⊗ₘ v) =
      ((ρ_ A).inv ≫ u) ≫ (ρ_ B).inv ≫ (𝟙 B ⊗ₘ v) := by
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- Helper: applying `derivingTrans A ≫ prom g` at a global point `bangPt a`. -/
@[reassoc]
private theorem bangPt_deriving_prom {A B : C} (g : (bang (C := C)).obj A ⟶ B)
    (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    (ρ_ A).inv ≫ (𝟙 A ⊗ₘ bangPt a) ≫ derivingTrans A ≫ prom g =
      pushforwardAt g a ≫ (ρ_ B).inv ≫ (𝟙 B ⊗ₘ bangPt (prom a ≫ g)) ≫ derivingTrans B := by
  rw [deriving_prom_eq, pushforwardAt_def, partialDeriv_def]
  simp only [Category.assoc]
  rw [rightUnitor_bangPt_ctr_assoc, tensorHom_comp_tensorHom_assoc (𝟙 A ⊗ₘ bangPt a),
    bangPt_prom, rightUnitor_tensor_split_assoc]
  simp only [Category.assoc]

/-- Chain rule for pushforward at a point along coKleisli composition:
$(\mathrm{prom}\,g \gg f)_* a = g_* a \gg f_* (\mathrm{prom}\,a \gg g)$. -/
theorem pushforwardAt_comp {A B D : C} (g : (bang (C := C)).obj A ⟶ B)
    (f : (bang (C := C)).obj B ⟶ D) (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt (prom g ≫ f) a = pushforwardAt g a ≫ pushforwardAt f (prom a ≫ g) := by
  rw [pushforwardAt_def, pushforwardAt_def f, partialDeriv_def, partialDeriv_def f,
    ← Category.assoc (derivingTrans A), ← Category.assoc (𝟙 A ⊗ₘ bangPt a),
    ← Category.assoc (ρ_ A).inv, bangPt_deriving_prom, pushforwardAt_def, partialDeriv_def]
  simp only [Category.assoc]

/-! ### 2. Tuples of coKleisli elements and `evalVec` (Figure `fig:rules`, Lemma 2.4) -/

/-- Right-nested coKleisli exponential object `[A₁ → [A₂ → ... → [Aₙ → B]]]` in `C`. -/
abbrev iterIHom : List C → C → C
  | [], B => B
  | A :: As, B => (bang (C := C)).obj A ⟶[C] iterIHom As B

theorem iterIHom_nil (B : C) : iterIHom ([] : List C) B = B := rfl
theorem iterIHom_cons (A : C) (As : List C) (B : C) :
    iterIHom (A :: As) B = ((bang (C := C)).obj A ⟶[C] iterIHom As B) := rfl

theorem iterIHom_append (As Bs : List C) (F : C) :
    iterIHom (As ++ Bs) F = iterIHom As (iterIHom Bs F) := by
  induction As with
  | nil => rfl
  | cons A As ih => exact congrArg ((ihom ((bang (C := C)).obj A)).obj) ih

/-- Heterogeneous list of coKleisli elements `aᵢ : !0 ⟶ Aᵢ` for a list of objects `Γ`. -/
inductive ElemTuple : List C → Type (max u v)
  | nil : ElemTuple []
  | cons {A : C} {Γ : List C} (a : (bang (C := C)).obj (0 : C) ⟶ A) (as : ElemTuple Γ) :
      ElemTuple (A :: Γ)

/-- Append a single coKleisli element at the end of an `ElemTuple`. -/
def ElemTuple.snoc {E : C} : {As : List C} → ElemTuple As →
    ((bang (C := C)).obj (0 : C) ⟶ E) → ElemTuple (As ++ [E])
  | [], .nil, e => .cons e .nil
  | _ :: _, .cons a as, e => .cons a (as.snoc e)

@[simp] theorem ElemTuple.snoc_nil {E : C} (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    (ElemTuple.nil (C := C)).snoc e = .cons e .nil := by rfl

@[simp] theorem ElemTuple.snoc_cons {A E : C} {As : List C} (a : (bang (C := C)).obj (0 : C) ⟶ A)
    (as : ElemTuple As) (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    (ElemTuple.cons a as).snoc e = .cons a (as.snoc e) := by rfl

/-- Linear evaluation chain `iterIHom As B ⟶ B` used to define `evalVec` (Figure `fig:rules`). -/
def evalVecLin : {As : List C} → {B : C} → ElemTuple As → (iterIHom As B ⟶ B)
  | [], B, .nil => 𝟙 B
  | _ :: _, _, .cons a as => restr (𝟙 _) (bangPt a) ≫ evalVecLin as

@[simp] theorem evalVecLin_nil {B : C} : evalVecLin (B := B) .nil = 𝟙 B := by rfl

@[simp] theorem evalVecLin_cons {A : C} {As : List C} {B : C}
    (a : (bang (C := C)).obj (0 : C) ⟶ A) (as : ElemTuple As) :
    evalVecLin (B := B) (.cons a as) = restr (𝟙 _) (bangPt a) ≫ evalVecLin as := by rfl

/-- Iterated coKleisli evaluation `evalVec as : !(iterIHom As B) ⟶ B` from Figure `fig:rules`
and Lemma 2.4 (`lm:lift`). -/
def evalVec {As : List C} {B : C} (as : ElemTuple As) :
    (bang (C := C)).obj (iterIHom As B) ⟶ B :=
  d (iterIHom As B) ≫ evalVecLin as

theorem evalVec_def {As : List C} {B : C} (as : ElemTuple As) :
    evalVec (B := B) as = d (iterIHom As B) ≫ evalVecLin as := by unfold evalVec; rfl

/-- Single-argument evaluation equals restriction of dereliction: $\mathrm{eval}_e = d|_e$
(used in Lemma 2.4, rule `(d)`). -/
theorem evalVec_singleton {E F : C} (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    evalVec (B := F) (.cons e .nil) = coKlRestr (d ((bang (C := C)).obj E ⟶[C] F)) e := by
  rw [evalVec_def, evalVecLin_cons, evalVecLin_nil, Category.comp_id, ← comp_restr,
    Category.comp_id, coKlRestr_def]

/-- Pushforward of `evalVec as` at any point `a` equals the linear evaluation chain `evalVecLin`. -/
@[simp]
theorem pushforwardAt_evalVec {As : List C} {B : C} (as : ElemTuple As)
    (a : (bang (C := C)).obj (0 : C) ⟶ iterIHom As B) :
    pushforwardAt (evalVec (B := B) as) a = evalVecLin as := by
  rw [evalVec_def, pushforwardAt_comp_linear, pushforwardAt_d, Category.id_comp]

omit [SymmetricCategory C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] in
private theorem restr_eqToHom {A X Y : C} (h : X = Y) (e : 𝟙_ C ⟶ A) :
    restr (𝟙 (A ⟶[C] X)) e ≫ eqToHom h =
      eqToHom (congrArg ((ihom A).obj) h) ≫ restr (𝟙 (A ⟶[C] Y)) e := by
  subst h; simp

private theorem restr_evalVecLin {As : List C} {E F : C} (as : ElemTuple As)
    (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    restr (evalVecLin (B := (bang (C := C)).obj E ⟶[C] F) as) (bangPt e) =
      eqToHom (iterIHom_append As [E] F).symm ≫ evalVecLin (B := F) (as.snoc e) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [ElemTuple.snoc_cons, evalVecLin_cons]
    rw [comp_restr, ih, ← Category.assoc, restr_eqToHom, Category.assoc]
    rfl

private theorem d_eqToHom {X Y : C} (h : X = Y) :
    d X ≫ eqToHom h = eqToHom (congrArg (bang (C := C)).obj h) ≫ d Y := by
  subst h; simp

/-- Restricting `evalVec as` along `e` appends `e` to the argument vector:
$\mathrm{eval}_{\vec a}|_e = \mathrm{eval}_{\vec a, e}$ (used in Lemma 2.4, rule `(eval)`). -/
theorem coKlRestr_evalVec {As : List C} {E F : C} (as : ElemTuple As)
    (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    coKlRestr (evalVec (B := (bang (C := C)).obj E ⟶[C] F) as) e =
      eqToHom (congrArg (bang (C := C)).obj (iterIHom_append As [E] F).symm) ≫
        evalVec (B := F) (as.snoc e) := by
  rw [coKlRestr_def, evalVec_def, evalVec_def, comp_restr, restr_evalVecLin, ← Category.assoc,
    d_eqToHom, Category.assoc]

/-! ### 3. Multi-variable contexts, `fixOthers`, `evalApp`, and Lemma 2.5 (`lm:chain_rule`) -/

/-- Context biproduct object `ctxObj [A₁, ..., Aₙ] = A₁ ⊞ (... ⊞ (Aₙ ⊞ 0))`. -/
abbrev ctxObj : List C → C
  | [] => (0 : C)
  | A :: Γ => A ⊞ ctxObj Γ

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] [ClassicalDiLLCategory C] in
theorem ctxObj_nil : ctxObj ([] : List C) = (0 : C) := rfl

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] [ClassicalDiLLCategory C] in
theorem ctxObj_cons (A : C) (Γ : List C) : ctxObj (A :: Γ) = (A ⊞ ctxObj Γ) := rfl

/-- Tensor of banged context objects `ctxBang [A₁, ..., Aₙ] = !A₁ ⊗ (... ⊗ (!Aₙ ⊗ 𝟙_ C))`. -/
abbrev ctxBang : List C → C
  | [] => 𝟙_ C
  | A :: Γ => (bang (C := C)).obj A ⊗ ctxBang Γ

theorem ctxBang_nil : ctxBang ([] : List C) = 𝟙_ C := rfl
theorem ctxBang_cons (A : C) (Γ : List C) :
    ctxBang (A :: Γ) = ((bang (C := C)).obj A ⊗ ctxBang Γ) := rfl

/-- Canonical Seely isomorphism `ctxBang Γ ≅ !(ctxObj Γ)` for a context `Γ`. -/
def ctxSeelyIso : (Γ : List C) → ctxBang Γ ≅ (bang (C := C)).obj (ctxObj Γ)
  | [] => seelyUnit (C := C)
  | A :: Γ => (Iso.refl ((bang (C := C)).obj A) ⊗ᵢ ctxSeelyIso Γ) ≪≫ seelyIso A (ctxObj Γ)

/-- De Bruijn index selecting an object `A` in a context `Γ : List C`. -/
inductive CtxVar : List C → C → Type u
  | here {A : C} {Γ : List C} : CtxVar (A :: Γ) A
  | there {A B : C} {Γ : List C} : CtxVar Γ A → CtxVar (B :: Γ) A

/-- Natural-number position of a context variable. -/
def CtxVar.index : {Γ : List C} → {A : C} → CtxVar Γ A → ℕ
  | _, _, .here => 0
  | _, _, .there j => j.index + 1

omit [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C] [ClassicalDiLLCategory C] in
@[simp] theorem CtxVar.index_here {A : C} {Γ : List C} :
    (CtxVar.here (A := A) (Γ := Γ)).index = 0 := by rfl

omit [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C] [ClassicalDiLLCategory C] in
@[simp] theorem CtxVar.index_there {A B : C} {Γ : List C} (j : CtxVar Γ A) :
    (CtxVar.there (B := B) j).index = j.index + 1 := by rfl

/-- Lookup the `j`-th element of a context tuple `as : ElemTuple Γ`. -/
def ElemTuple.get : {Γ : List C} → {A : C} → ElemTuple Γ → CtxVar Γ A →
    ((bang (C := C)).obj (0 : C) ⟶ A)
  | _ :: _, _, .cons a _, .here => a
  | _ :: _, _, .cons _ as, .there j => as.get j

@[simp] theorem ElemTuple.get_here {A : C} {Γ : List C} (a : (bang (C := C)).obj (0 : C) ⟶ A)
    (as : ElemTuple Γ) : (ElemTuple.cons a as).get .here = a := by rfl

@[simp] theorem ElemTuple.get_there {A B : C} {Γ : List C} (b : (bang (C := C)).obj (0 : C) ⟶ B)
    (as : ElemTuple Γ) (j : CtxVar Γ A) :
    (ElemTuple.cons b as).get (.there j) = as.get j := by rfl

/-- Linear context projection `ctxObj Γ ⟶ A` for variable `j : CtxVar Γ A`. -/
def ctxProjLin : {Γ : List C} → {A : C} → CtxVar Γ A → (ctxObj Γ ⟶ A)
  | _ :: _, _, .here => biprod.fst
  | _ :: _, _, .there j => biprod.snd ≫ ctxProjLin j

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] [ClassicalDiLLCategory C] in
@[simp] theorem ctxProjLin_here {A : C} {Γ : List C} :
    ctxProjLin (CtxVar.here (A := A) (Γ := Γ)) = biprod.fst := by rfl

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] [ClassicalDiLLCategory C] in
@[simp] theorem ctxProjLin_there {A B : C} {Γ : List C} (j : CtxVar Γ A) :
    ctxProjLin (CtxVar.there (B := B) j) = biprod.snd ≫ ctxProjLin j := by rfl

/-- CoKleisli context projection `!(ctxObj Γ) ⟶ A` for variable `j : CtxVar Γ A`. -/
def ctxProj {Γ : List C} {A : C} (j : CtxVar Γ A) : (bang (C := C)).obj (ctxObj Γ) ⟶ A :=
  d (ctxObj Γ) ≫ ctxProjLin j

theorem ctxProj_def {Γ : List C} {A : C} (j : CtxVar Γ A) :
    ctxProj j = d (ctxObj Γ) ≫ ctxProjLin j := by unfold ctxProj; rfl

/-- CoKleisli tuple arrow `!0 ⟶ ctxObj Γ` assembling an `ElemTuple Γ`. -/
def ctxTupleMap : {Γ : List C} → ElemTuple Γ → ((bang (C := C)).obj (0 : C) ⟶ ctxObj Γ)
  | [], .nil => 0
  | _ :: _, .cons a as => biprod.lift a (ctxTupleMap as)

@[simp] theorem ctxTupleMap_nil : ctxTupleMap (C := C) .nil = 0 := by rfl
@[simp] theorem ctxTupleMap_cons {A : C} {Γ : List C} (a : (bang (C := C)).obj (0 : C) ⟶ A)
    (as : ElemTuple Γ) : ctxTupleMap (.cons a as) = biprod.lift a (ctxTupleMap as) := by rfl

/-- Global banged context tuple `𝟙_ C ⟶ !(ctxObj Γ)` corresponding to `⨂ᵢ prom aᵢ`. -/
def ctxTuple {Γ : List C} (as : ElemTuple Γ) : 𝟙_ C ⟶ (bang (C := C)).obj (ctxObj Γ) :=
  bangPt (ctxTupleMap as)

theorem ctxTuple_def {Γ : List C} (as : ElemTuple Γ) :
    ctxTuple as = bangPt (ctxTupleMap as) := by unfold ctxTuple; rfl

@[simp]
theorem ctxTuple_nil : ctxTuple (C := C) .nil = (seelyUnit (C := C)).hom := by
  rw [ctxTuple_def, ctxTupleMap_nil, bangPt_def, ← prom_zero_obj_eq,
    ← Category.assoc, seelyUnit_wkn, Category.id_comp]

theorem ctxTuple_cons {A : C} {Γ : List C} (a : (bang (C := C)).obj (0 : C) ⟶ A)
    (as : ElemTuple Γ) :
    ctxTuple (.cons a as) =
      (λ_ (𝟙_ C)).inv ≫ (bangPt a ⊗ₘ ctxTuple as) ≫ (seelyIso A (ctxObj Γ)).hom := by
  rw [ctxTuple_def, ctxTupleMap_cons, bangPt_def, ← prom_biprod_lift_eq,
    ← Category.assoc (seelyUnit (C := C)).hom, seelyUnit_ctr, Category.assoc,
    tensorHom_comp_tensorHom_assoc]
  rfl

/-- Evaluation of a multi-variable coKleisli arrow `f : !(ctxObj Γ) ⟶ B` at a tuple `as`:
$f(\vec a) : !0 \to B$ (Section 2.2, Note 2). -/
def evalAt {Γ : List C} {B : C} (f : (bang (C := C)).obj (ctxObj Γ) ⟶ B) (as : ElemTuple Γ) :
    (bang (C := C)).obj (0 : C) ⟶ B :=
  prom (ctxTupleMap as) ≫ f

theorem evalAt_def {Γ : List C} {B : C} (f : (bang (C := C)).obj (ctxObj Γ) ⟶ B)
    (as : ElemTuple Γ) : evalAt f as = prom (ctxTupleMap as) ≫ f := by unfold evalAt; rfl

@[reassoc]
theorem seelyUnit_comp_evalAt {Γ : List C} {B : C} (f : (bang (C := C)).obj (ctxObj Γ) ⟶ B)
    (as : ElemTuple Γ) : (seelyUnit (C := C)).hom ≫ evalAt f as = ctxTuple as ≫ f := by
  rw [evalAt_def, ctxTuple_def, bangPt_def, Category.assoc]

private theorem ctxTupleMap_comp_ctxProjLin {Γ : List C} {A : C}
    (as : ElemTuple Γ) (j : CtxVar Γ A) : ctxTupleMap as ≫ ctxProjLin j = as.get j := by
  induction j with
  | here => cases as with | cons _ _ => simp
  | there j ih =>
    cases as with
    | cons _ as => simp only [ctxTupleMap_cons, ctxProjLin_there, ElemTuple.get_there]
                   rw [biprod.lift_snd_assoc, ih]

/-- Evaluating the `j`-th projection at `as` recovers `as.get j`. -/
@[simp]
theorem evalAt_ctxProj {Γ : List C} {A : C} (j : CtxVar Γ A) (as : ElemTuple Γ) :
    evalAt (ctxProj j) as = as.get j := by
  rw [evalAt_def, ctxProj_def, prom_comp_d_assoc, ctxTupleMap_comp_ctxProjLin]

private theorem prom_wkn_seelyUnit {A B : C} (c : (bang (C := C)).obj (0 : C) ⟶ B) :
    prom (wkn A ≫ (seelyUnit (C := C)).hom ≫ c) = wkn A ≫ bangPt c := by
  rw [← Category.assoc, prom_zero_obj_eq, ← prom_comp_prom, ← prom_zero_obj_eq,
    Category.assoc, bangPt_def]

/-- CoKleisli insertion map `!A ⟶ ctxObj Γ` fixing every position other than `j` to `as`. -/
def insCtxMap {Γ : List C} {A : C} :
    ElemTuple Γ → CtxVar Γ A → ((bang (C := C)).obj A ⟶ ctxObj Γ)
  | .cons _ as', .here =>
      biprod.lift (d A) (wkn A ≫ (seelyUnit (C := C)).hom ≫ ctxTupleMap as')
  | .cons b as', .there j' =>
      biprod.lift (wkn A ≫ (seelyUnit (C := C)).hom ≫ b) (insCtxMap as' j')

@[simp] theorem insCtxMap_here {A : C} {Γ : List C} (a : (bang (C := C)).obj (0 : C) ⟶ A)
    (as' : ElemTuple Γ) :
    insCtxMap (.cons a as') .here =
      biprod.lift (d A) (wkn A ≫ (seelyUnit (C := C)).hom ≫ ctxTupleMap as') := by rfl

@[simp] theorem insCtxMap_there {A B : C} {Γ : List C} (b : (bang (C := C)).obj (0 : C) ⟶ B)
    (as' : ElemTuple Γ) (j' : CtxVar Γ A) :
    insCtxMap (.cons b as') (.there j') =
      biprod.lift (wkn A ≫ (seelyUnit (C := C)).hom ≫ b) (insCtxMap as' j') := by rfl

/-- Promoted insertion map `!A ⟶ !(ctxObj Γ)` fixing all context inputs except position `j`. -/
def insCtx {Γ : List C} {A : C} (as : ElemTuple Γ) (j : CtxVar Γ A) :
    (bang (C := C)).obj A ⟶ (bang (C := C)).obj (ctxObj Γ) :=
  prom (insCtxMap as j)

theorem insCtx_def {Γ : List C} {A : C} (as : ElemTuple Γ) (j : CtxVar Γ A) :
    insCtx as j = prom (insCtxMap as j) := by unfold insCtx; rfl

theorem insCtx_here {A : C} {Γ : List C} (a : (bang (C := C)).obj (0 : C) ⟶ A)
    (as : ElemTuple Γ) :
    insCtx (.cons a as) .here =
      (ρ_ ((bang (C := C)).obj A)).inv ≫
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ ctxTuple as) ≫ (seelyIso A (ctxObj Γ)).hom := by
  rw [insCtx_def, insCtxMap_here, ← prom_biprod_lift_eq, prom_d, prom_wkn_seelyUnit]
  have h1 : (𝟙 ((bang (C := C)).obj A) ⊗ₘ (wkn A ≫ ctxTuple as)) =
      (𝟙 ((bang (C := C)).obj A) ⊗ₘ wkn A) ≫ (𝟙 ((bang (C := C)).obj A) ⊗ₘ ctxTuple as) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : ctr A ≫ (𝟙 ((bang (C := C)).obj A) ⊗ₘ wkn A) = (ρ_ ((bang (C := C)).obj A)).inv := by
    rw [← cancel_mono (ρ_ ((bang (C := C)).obj A)).hom, Category.assoc, ctr_wkn_right,
      Iso.inv_hom_id]
  rw [← ctxTuple_def, h1, Category.assoc, ← Category.assoc (ctr A), h2]

theorem insCtx_there {A B : C} {Γ : List C} (b : (bang (C := C)).obj (0 : C) ⟶ B)
    (as : ElemTuple Γ) (j : CtxVar Γ A) :
    insCtx (.cons b as) (.there j) =
      (λ_ ((bang (C := C)).obj A)).inv ≫
        (bangPt b ⊗ₘ insCtx as j) ≫ (seelyIso B (ctxObj Γ)).hom := by
  rw [insCtx_def, insCtxMap_there, ← prom_biprod_lift_eq, prom_wkn_seelyUnit, ← insCtx_def]
  have h1 : ((wkn A ≫ bangPt b) ⊗ₘ insCtx as j) =
      (wkn A ⊗ₘ 𝟙 ((bang (C := C)).obj A)) ≫ (bangPt b ⊗ₘ insCtx as j) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : ctr A ≫ (wkn A ⊗ₘ 𝟙 ((bang (C := C)).obj A)) = (λ_ ((bang (C := C)).obj A)).inv := by
    rw [← cancel_mono (λ_ ((bang (C := C)).obj A)).hom, Category.assoc, ctr_wkn_left,
      Iso.inv_hom_id]
  rw [h1, Category.assoc, ← Category.assoc (ctr A), h2]

private theorem prom_get_comp_insCtxMap {Γ : List C} {A : C}
    (as : ElemTuple Γ) (j : CtxVar Γ A) : prom (as.get j) ≫ insCtxMap as j = ctxTupleMap as := by
  induction j with
  | here =>
    cases as with
    | cons a as' =>
      simp only [ElemTuple.get_here, insCtxMap_here, ctxTupleMap_cons]
      apply biprod.hom_ext
      · simp
      · simp only [Category.assoc, biprod.lift_snd, prom_wkn_assoc,
          wkn_zero_comp_seelyUnit_hom_assoc]
  | there j ih =>
    cases as with
    | cons b as' =>
      simp only [ElemTuple.get_there, insCtxMap_there, ctxTupleMap_cons]
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, prom_wkn_assoc,
          wkn_zero_comp_seelyUnit_hom_assoc]
      · simp only [Category.assoc, biprod.lift_snd, ih]

@[reassoc (attr := simp)]
theorem prom_get_comp_insCtx {Γ : List C} {A : C} (as : ElemTuple Γ) (j : CtxVar Γ A) :
    prom (as.get j) ≫ insCtx as j = prom (ctxTupleMap as) := by
  rw [insCtx_def, prom_comp_prom, prom_get_comp_insCtxMap]

@[reassoc (attr := simp)]
theorem bangPt_get_comp_insCtx {Γ : List C} {A : C} (as : ElemTuple Γ) (j : CtxVar Γ A) :
    bangPt (as.get j) ≫ insCtx as j = ctxTuple as := by
  rw [bangPt_def, Category.assoc, prom_get_comp_insCtx, ctxTuple_def, bangPt_def]

/-- Fixing all inputs of `f : !(ctxObj Γ) ⟶ B` to `as` except the `j`-th variable:
$f_{\vec a^j}^j : !A \to B$ (Section 2.2, before Lemma 2.5). -/
def fixOthers {Γ : List C} {A B : C} (f : (bang (C := C)).obj (ctxObj Γ) ⟶ B)
    (as : ElemTuple Γ) (j : CtxVar Γ A) : (bang (C := C)).obj A ⟶ B :=
  insCtx as j ≫ f

theorem fixOthers_def {Γ : List C} {A B : C} (f : (bang (C := C)).obj (ctxObj Γ) ⟶ B)
    (as : ElemTuple Γ) (j : CtxVar Γ A) :
    fixOthers f as j = insCtx as j ≫ f := by unfold fixOthers; rfl

@[reassoc (attr := simp)]
theorem prom_get_comp_fixOthers {Γ : List C} {A B : C}
    (f : (bang (C := C)).obj (ctxObj Γ) ⟶ B) (as : ElemTuple Γ) (j : CtxVar Γ A) :
    prom (as.get j) ≫ fixOthers f as j = evalAt f as := by
  rw [fixOthers_def, prom_get_comp_insCtx_assoc, evalAt_def]

@[reassoc (attr := simp)]
theorem bangPt_get_comp_fixOthers {Γ : List C} {A B : C}
    (f : (bang (C := C)).obj (ctxObj Γ) ⟶ B) (as : ElemTuple Γ) (j : CtxVar Γ A) :
    bangPt (as.get j) ≫ fixOthers f as j = (seelyUnit (C := C)).hom ≫ evalAt f as := by
  rw [fixOthers_def, bangPt_get_comp_insCtx_assoc, seelyUnit_comp_evalAt]

/-- Fixing all inputs of `ctxProj j` except `j` gives dereliction `d A` (Theorem 2.6, var case). -/
@[simp]
theorem fixOthers_ctxProj_self {Γ : List C} {A : C} (as : ElemTuple Γ) (j : CtxVar Γ A) :
    fixOthers (ctxProj j) as j = d A := by
  rw [fixOthers_def, insCtx_def, ctxProj_def, prom_comp_d_assoc]
  induction j with
  | here => cases as with | cons _ _ => simp
  | there j ih =>
    cases as with
    | cons _ as' => simp only [insCtxMap_there, ctxProjLin_there]; rw [biprod.lift_snd_assoc, ih]

/-- Fixing all inputs of `ctxProj i` except a distinct variable `j` gives the constant arrow
`wkn A ≫ seelyUnit.hom ≫ as.get i` (Theorem 2.6, var case `i ≠ j`). -/
theorem fixOthers_ctxProj_ne {Γ : List C} {A B : C} (as : ElemTuple Γ)
    (i : CtxVar Γ B) (j : CtxVar Γ A) (hne : i.index ≠ j.index) :
    fixOthers (ctxProj i) as j = wkn A ≫ (seelyUnit (C := C)).hom ≫ as.get i := by
  rw [fixOthers_def, insCtx_def, ctxProj_def, prom_comp_d_assoc]
  induction i with
  | here =>
    cases j with
    | here => exact absurd rfl hne
    | there j' => cases as with | cons _ _ => simp
  | there i' ih =>
    cases j with
    | here =>
      cases as with
      | cons _ as' =>
        simp only [insCtxMap_here, ctxProjLin_there, ElemTuple.get_there]
        rw [biprod.lift_snd_assoc, Category.assoc, Category.assoc, ctxTupleMap_comp_ctxProjLin]
    | there j' =>
      cases as with
      | cons _ as' =>
        simp only [insCtxMap_there, ctxProjLin_there, ElemTuple.get_there]
        rw [biprod.lift_snd_assoc]
        exact ih as' j' (fun h => hne (congrArg (· + 1) h))

/-- Pushforward of `fixOthers (ctxProj i) as j` vanishes when `i.index ≠ j.index`. -/
theorem pushforwardAt_fixOthers_ctxProj_ne {Γ : List C} {A B : C} (as : ElemTuple Γ)
    (i : CtxVar Γ B) (j : CtxVar Γ A) (hne : i.index ≠ j.index) :
    pushforwardAt (fixOthers (ctxProj i) as j) (as.get j) = 0 := by
  rw [fixOthers_ctxProj_ne as i j hne, pushforwardAt_const]

/-- Lambda abstraction (currying in `CoKl C`) turning `g : !(ctxObj (E :: Γ)) ⟶ F` into
`!(ctxObj Γ) ⟶ (!E ⟶[C] F)`. -/
def ctxLam {Γ : List C} {E F : C} (g : (bang (C := C)).obj (ctxObj (E :: Γ)) ⟶ F) :
    (bang (C := C)).obj (ctxObj Γ) ⟶ ((bang (C := C)).obj E ⟶[C] F) :=
  MonoidalClosed.curry ((seelyIso E (ctxObj Γ)).hom ≫ g)

theorem ctxLam_def {Γ : List C} {E F : C} (g : (bang (C := C)).obj (ctxObj (E :: Γ)) ⟶ F) :
    ctxLam g = MonoidalClosed.curry ((seelyIso E (ctxObj Γ)).hom ≫ g) := by unfold ctxLam; rfl

/-- Evaluating a lambda abstraction at `as` and restricting at `e` equals evaluating the body
at `e :: as` (Theorem 2.6, `lam` case part 1). -/
theorem coKlRestr_evalAt_ctxLam {Γ : List C} {E F : C}
    (g : (bang (C := C)).obj (ctxObj (E :: Γ)) ⟶ F)
    (as : ElemTuple Γ) (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    coKlRestr (evalAt (ctxLam g) as) e = evalAt g (.cons e as) := by
  rw [coKlRestr_def, evalAt_def, evalAt_def, ctxLam_def, comp_restr, restr_curry]
  apply (cancel_epi (seelyUnit (C := C)).hom).1
  have h1 : (seelyUnit (C := C)).hom ≫ prom (ctxTupleMap as) ≫
      (λ_ ((bang (C := C)).obj (ctxObj Γ))).inv ≫
      (bangPt e ⊗ₘ 𝟙 ((bang (C := C)).obj (ctxObj Γ))) =
      (λ_ (𝟙_ C)).inv ≫ (bangPt e ⊗ₘ ctxTuple as) := by
    rw [leftUnitor_inv_naturality_assoc, ← id_tensorHom, leftUnitor_inv_naturality_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.id_comp]
    simp only [ctxTuple_def, bangPt_def]
  have h2 := congrArg (· ≫ (seelyIso E (ctxObj Γ)).hom ≫ g) h1
  simp only [Category.assoc] at h2 ⊢
  rw [h2, ← Category.assoc (bangPt e ⊗ₘ _), ← Category.assoc (λ_ (𝟙_ C)).inv,
    ← ctxTuple_cons, ctxTuple_def, bangPt_def, Category.assoc]

/-- Uncurrying `evalAt (ctxLam g) as` equals fixing all context variables except the newly bound
head variable `here` (Theorem 2.6, `lam` case part 1). -/
theorem uncurryElem_evalAt_ctxLam {Γ : List C} {E F : C}
    (g : (bang (C := C)).obj (ctxObj (E :: Γ)) ⟶ F)
    (as : ElemTuple Γ) (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    uncurryElem (evalAt (ctxLam g) as) = fixOthers g (.cons e as) .here := by
  rw [uncurryElem_def, seelyUnit_comp_evalAt, ctxLam_def, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, ← id_tensorHom, fixOthers_def, insCtx_here,
    Category.assoc, Category.assoc]

/-- Restricting `fixOthers (ctxLam g) as j` at `e` equals fixing all variables of `g` except
`.there j` to `e :: as` (Theorem 2.6, `lam` case part 2). -/
theorem coKlRestr_fixOthers_ctxLam {Γ : List C} {A E F : C}
    (g : (bang (C := C)).obj (ctxObj (E :: Γ)) ⟶ F)
    (as : ElemTuple Γ) (j : CtxVar Γ A) (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    coKlRestr (fixOthers (ctxLam g) as j) e = fixOthers g (.cons e as) (.there j) := by
  rw [coKlRestr_def, fixOthers_def, fixOthers_def, ctxLam_def, comp_restr, restr_curry,
    insCtx_there, leftUnitor_inv_naturality_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
    Category.assoc, Category.assoc]

/-- Pushforward commutation for lambda abstractions (Theorem 2.6, `lam` case part 2). -/
theorem restr_pushforwardAt_fixOthers_ctxLam {Γ : List C} {A E F : C}
    (g : (bang (C := C)).obj (ctxObj (E :: Γ)) ⟶ F)
    (as : ElemTuple Γ) (j : CtxVar Γ A) (e : (bang (C := C)).obj (0 : C) ⟶ E) :
    restr (pushforwardAt (fixOthers (ctxLam g) as j) (as.get j)) (bangPt e) =
      pushforwardAt (fixOthers g (.cons e as) (.there j)) (as.get j) := by
  rw [pushforwardAt_coKlRestr, coKlRestr_fixOthers_ctxLam]

/-- CoKleisli application $q \,;_! p := \mathrm{ctr} \gg (\mathrm{prom}\,q \otimes p) \gg
\mathrm{ev}$ (Lemma 2.5, `lm:chain_rule`). -/
def evalApp {Γ : List C} {E F : C}
    (p : (bang (C := C)).obj (ctxObj Γ) ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (q : (bang (C := C)).obj (ctxObj Γ) ⟶ E) :
    (bang (C := C)).obj (ctxObj Γ) ⟶ F :=
  ctr (ctxObj Γ) ≫ (prom q ⊗ₘ p) ≫ (ihom.ev ((bang (C := C)).obj E)).app F

theorem evalApp_def {Γ : List C} {E F : C}
    (p : (bang (C := C)).obj (ctxObj Γ) ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (q : (bang (C := C)).obj (ctxObj Γ) ⟶ E) :
    evalApp p q = ctr (ctxObj Γ) ≫ (prom q ⊗ₘ p) ≫ (ihom.ev ((bang (C := C)).obj E)).app F := by
  unfold evalApp; rfl

/-- Evaluating an application `evalApp p q` at `as` equals restricting `evalAt p as` at
`evalAt q as` (Theorem 2.6, `app` case part 1). -/
theorem evalAt_evalApp {Γ : List C} {E F : C}
    (p : (bang (C := C)).obj (ctxObj Γ) ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (q : (bang (C := C)).obj (ctxObj Γ) ⟶ E)
    (as : ElemTuple Γ) :
    evalAt (evalApp p q) as = coKlRestr (evalAt p as) (evalAt q as) := by
  rw [evalAt_def, evalApp_def, prom_ctr_assoc, tensorHom_comp_tensorHom_assoc,
    prom_comp_prom, ← evalAt_def, ← evalAt_def, coKlRestr_def, restr_def,
    MonoidalClosed.uncurry_eq, ← id_tensorHom]
  apply (cancel_epi (seelyUnit (C := C)).hom).1
  rw [← Category.assoc, seelyUnit_ctr, Category.assoc, tensorHom_comp_tensorHom_assoc, ← bangPt_def]
  have h1 : (seelyUnit (C := C)).hom ≫ (λ_ ((bang (C := C)).obj (0 : C))).inv ≫
      (bangPt (evalAt q as) ⊗ₘ 𝟙 ((bang (C := C)).obj (0 : C))) ≫
      (𝟙 ((bang (C := C)).obj E) ⊗ₘ evalAt p as) =
      (λ_ (𝟙_ C)).inv ≫ (bangPt (evalAt q as) ⊗ₘ ((seelyUnit (C := C)).hom ≫ evalAt p as)) := by
    rw [leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom, Category.id_comp]
  simpa only [Category.assoc] using (congrArg (· ≫ (ihom.ev ((bang (C := C)).obj E)).app F) h1).symm

/-- Fixing all variables except `j` commutes with `evalApp`. -/
theorem fixOthers_evalApp {Γ : List C} {A E F : C}
    (p : (bang (C := C)).obj (ctxObj Γ) ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (q : (bang (C := C)).obj (ctxObj Γ) ⟶ E)
    (as : ElemTuple Γ) (j : CtxVar Γ A) :
    fixOthers (evalApp p q) as j =
      ctr A ≫ (prom (fixOthers q as j) ⊗ₘ fixOthers p as j) ≫
        (ihom.ev ((bang (C := C)).obj E)).app F := by
  rw [fixOthers_def, fixOthers_def, fixOthers_def, evalApp_def, insCtx_def, prom_ctr_assoc,
    tensorHom_comp_tensorHom_assoc, prom_comp_prom]

/-- Single-variable pushforward Leibniz/chain rule for application `ctr ≫ (prom q ⊗ p) ≫ ev`. -/
private theorem pushforwardAt_app_single {A E F : C}
    (p : (bang (C := C)).obj A ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (q : (bang (C := C)).obj A ⟶ E)
    (a : (bang (C := C)).obj (0 : C) ⟶ A) :
    pushforwardAt (ctr A ≫ (prom q ⊗ₘ p) ≫ (ihom.ev ((bang (C := C)).obj E)).app F) a =
      restr (pushforwardAt p a) (bangPt (prom a ≫ q)) +
      pushforwardAt q a ≫ pushforwardAt (uncurryElem (prom a ≫ p)) (prom a ≫ q) := by
  rw [pushforwardAt_def, partialDeriv_def, deriving_ctr_eq_assoc,
    CMonEnriched.add_comp, CMonEnriched.comp_add, CMonEnriched.comp_add, add_comm]
  congr 1
  · rw [restr_def, pushforwardAt_def, partialDeriv_def, MonoidalClosed.uncurry_eq, ← id_tensorHom]
    have hctr : (𝟙 A ⊗ₘ bangPt a) ≫ (𝟙 A ⊗ₘ ctr A) =
        (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (𝟙 A ⊗ₘ (bangPt a ⊗ₘ bangPt a)) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, bangPt_ctr]
    simp only [Category.assoc]
    rw [← Category.assoc (𝟙 A ⊗ₘ bangPt a) (𝟙 A ⊗ₘ ctr A), hctr]
    simp only [Category.assoc]
    have hnat1 : ∀ {Z : C} (k : (bang (C := C)).obj A ⊗ (A ⊗ (bang (C := C)).obj A) ⟶ Z),
        (𝟙 A ⊗ₘ (bangPt a ⊗ₘ bangPt a)) ≫
        (α_ A ((bang (C := C)).obj A) ((bang (C := C)).obj A)).inv ≫
        ((β_ A ((bang (C := C)).obj A)).hom ⊗ₘ 𝟙 ((bang (C := C)).obj A)) ≫
        (α_ ((bang (C := C)).obj A) A ((bang (C := C)).obj A)).hom ≫ k =
        (α_ A (𝟙_ C) (𝟙_ C)).inv ≫ ((β_ A (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫
          (α_ (𝟙_ C) A (𝟙_ C)).hom ≫ (bangPt a ⊗ₘ (𝟙 A ⊗ₘ bangPt a)) ≫ k := by
      intro Z k
      have h1 : (𝟙 A ⊗ₘ (bangPt a ⊗ₘ bangPt a)) ≫
          (α_ A ((bang (C := C)).obj A) ((bang (C := C)).obj A)).inv =
          (α_ A (𝟙_ C) (𝟙_ C)).inv ≫ ((𝟙 A ⊗ₘ bangPt a) ⊗ₘ bangPt a) := by
        simpa [id_tensorHom] using associator_inv_naturality (𝟙 A) (bangPt a) (bangPt a)
      have h2 : ((𝟙 A ⊗ₘ bangPt a) ⊗ₘ bangPt a) ≫
          ((β_ A ((bang (C := C)).obj A)).hom ⊗ₘ 𝟙 ((bang (C := C)).obj A)) =
          ((β_ A (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((bangPt a ⊗ₘ 𝟙 A) ⊗ₘ bangPt a) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
          Category.id_comp, braiding_naturality]
      rw [← Category.assoc (𝟙 A ⊗ₘ (bangPt a ⊗ₘ bangPt a)), h1, Category.assoc,
        ← Category.assoc ((𝟙 A ⊗ₘ bangPt a) ⊗ₘ bangPt a), h2, Category.assoc,
        ← Category.assoc ((bangPt a ⊗ₘ 𝟙 A) ⊗ₘ bangPt a), associator_naturality, Category.assoc]
    rw [hnat1]
    have hcoh : ∀ {Z : C} (k : 𝟙_ C ⊗ (A ⊗ 𝟙_ C) ⟶ Z),
        (ρ_ A).inv ≫ (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv ≫
          ((β_ A (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ (𝟙_ C) A (𝟙_ C)).hom ≫ k =
        (λ_ A).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (ρ_ A).inv) ≫ k := by
      intro Z k
      suffices h0 : (ρ_ A).inv ≫ (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv ≫
          ((β_ A (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ (𝟙_ C) A (𝟙_ C)).hom =
          (λ_ A).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (ρ_ A).inv) by
        simpa only [Category.assoc] using congrArg (· ≫ k) h0
      rw [← cancel_mono (α_ (𝟙_ C) A (𝟙_ C)).inv, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← cancel_mono ((β_ (𝟙_ C) A).hom ⊗ₘ 𝟙 (𝟙_ C)), Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
        symmetry, tensorHom_id, id_whiskerRight, Category.comp_id]
      rw [← cancel_mono (α_ A (𝟙_ C) (𝟙_ C)).hom, Category.assoc, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rw [← cancel_mono (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).hom), Category.assoc, Category.assoc,
        tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id, tensorHom_id,
        id_whiskerRight, Category.comp_id]
      rw [← cancel_mono (ρ_ A).hom, Category.assoc, Iso.inv_hom_id]
      have htri : (α_ A (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).hom) =
          (ρ_ A).hom ⊗ₘ 𝟙 (𝟙_ C) := by simp [id_tensorHom, tensorHom_id]
      simp only [Category.assoc]
      rw [← Category.assoc (α_ A (𝟙_ C) (𝟙_ C)).hom, htri, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, braiding_rightUnitor]
      have htri2 : (α_ (𝟙_ C) A (𝟙_ C)).inv ≫ ((λ_ A).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ A).hom =
          (𝟙 (𝟙_ C) ⊗ₘ (ρ_ A).hom) ≫ (λ_ A).hom := by
        rw [← cancel_epi (α_ (𝟙_ C) A (𝟙_ C)).hom, Iso.hom_inv_id_assoc]
        have hsq : (α_ (𝟙_ C) A (𝟙_ C)).hom ≫ (𝟙 (𝟙_ C) ⊗ₘ (ρ_ A).hom) =
            (ρ_ (𝟙_ C ⊗ A)).hom := by simp [id_tensorHom]
        rw [← Category.assoc, hsq, tensorHom_id, rightUnitor_naturality]
      rw [htri2, tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id,
        tensorHom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    rw [hcoh, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]
    have hsplit : (bangPt (prom a ≫ q) ⊗ₘ ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ bangPt a) ≫ derivingTrans A ≫ p)) =
        (bangPt (prom a ≫ q) ⊗ₘ 𝟙 A) ≫
          (𝟙 ((bang (C := C)).obj E) ⊗ₘ
            ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ bangPt a) ≫ derivingTrans A ≫ p)) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    rw [tensorHom_comp_tensorHom_assoc, bangPt_prom, Category.assoc, Category.assoc,
      hsplit, Category.assoc]
  · rw [pushforwardAt_def (uncurryElem (prom a ≫ p)), partialDeriv_def, uncurryElem_def,
      MonoidalClosed.uncurry_eq, ← id_tensorHom]
    simp only [Category.assoc]
    rw [rightUnitor_bangPt_ctr_assoc]
    have hmerge : ∀ {Z : C} (k : (bang (C := C)).obj E ⊗ ((bang (C := C)).obj E ⟶[C] F) ⟶ Z),
        ((𝟙 A ⊗ₘ bangPt a) ⊗ₘ bangPt a) ≫ (derivingTrans A ⊗ₘ 𝟙 ((bang (C := C)).obj A)) ≫
        (prom q ⊗ₘ p) ≫ k =
        (((𝟙 A ⊗ₘ bangPt a) ≫ derivingTrans A ≫ prom q) ⊗ₘ (bangPt a ≫ p)) ≫ k := by
      intro Z k
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, Category.assoc]
    rw [hmerge, rightUnitor_tensor_split_assoc]
    simp only [Category.assoc]
    rw [bangPt_deriving_prom_assoc, bangPt_def, bangPt_def, Category.assoc]

/-- **Lemma 2.5** (`lm:chain_rule`): Pushforward chain rule for application in `CoKl C`.
For $p : \prod_i A_i \to [E \to F]$, $q : \prod_i A_i \to E$, context elements $\vec a$, and
variable index $j$:
$$((q\,;_! p)_{\vec a^j}^j)_* a_j = (p_{\vec a^j}^j)_* a_j \big|_{q(\vec a)} +
  (q_{\vec a^j}^j)_* a_j \gg (\mathrm{uncurry}(p(\vec a)))_* (q(\vec a)).$$ -/
theorem pushforwardAt_fixOthers_evalApp {Γ : List C} {A E F : C}
    (p : (bang (C := C)).obj (ctxObj Γ) ⟶ ((bang (C := C)).obj E ⟶[C] F))
    (q : (bang (C := C)).obj (ctxObj Γ) ⟶ E)
    (as : ElemTuple Γ) (j : CtxVar Γ A) :
    pushforwardAt (fixOthers (evalApp p q) as j) (as.get j) =
      restr (pushforwardAt (fixOthers p as j) (as.get j)) (bangPt (evalAt q as)) +
      pushforwardAt (fixOthers q as j) (as.get j) ≫
        pushforwardAt (uncurryElem (evalAt p as)) (evalAt q as) := by
  rw [fixOthers_evalApp, pushforwardAt_app_single, prom_get_comp_fixOthers,
    prom_get_comp_fixOthers]

end RestrictionAndPushforward

/-! ### 4. Reverse differential lenses and Proposition 3.5 (`prop:difcat_to_lenses`) -/

section ReverseDifferentialLenses

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

open ClassicalDiLLCategory

/-- Reverse differential $\rho f : !A \otimes B^\perp \to A^\perp$ of $f : !A \to B$ in `C`
(Proposition 3.5). -/
def revPartialDeriv {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    (bang (C := C)).obj A ⊗ (dual (C := C)).obj (.op B) ⟶ (dual (C := C)).obj (.op A) :=
  transpose ((β_ ((bang (C := C)).obj A) A).hom ≫ partialDeriv f)

theorem revPartialDeriv_def {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    revPartialDeriv f = transpose ((β_ ((bang (C := C)).obj A) A).hom ≫ partialDeriv f) := by
  unfold revPartialDeriv; rfl

/-- Reverse differential of dereliction `d A` in `C`:
$\rho(d_A) = (\mathrm{wkn}_A \otimes 1_{A^\perp}) \gg \lambda_{A^\perp}$. -/
theorem revPartialDeriv_d (A : C) :
    revPartialDeriv (d A) =
      (wkn A ⊗ₘ 𝟙 ((dual (C := C)).obj (.op A))) ≫ (λ_ ((dual (C := C)).obj (.op A))).hom := by
  rw [revPartialDeriv_def, partialDeriv_def, deriving_d_eq]
  have h1 : (β_ ((bang (C := C)).obj A) A).hom ≫ (𝟙 A ⊗ₘ wkn A) ≫ (ρ_ A).hom =
      (wkn A ⊗ₘ 𝟙 A) ≫ (λ_ A).hom := by
    rw [← braiding_naturality_assoc, braiding_rightUnitor]
  rw [h1, transpose_natural_left, transpose_leftUnitor]

omit [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] in
/-- Pure symmetric-monoidal braiding-associator coherence identity for the reverse chain rule. -/
@[reassoc]
private theorem symm_braiding_tensor_assoc (X Y A : C) :
    (β_ (X ⊗ Y) A).hom ≫ (α_ A X Y).inv =
      ((β_ X Y).hom ⊗ₘ 𝟙 A) ≫ (α_ Y X A).hom ≫
        (β_ Y (X ⊗ A)).hom ≫ ((β_ X A).hom ⊗ₘ 𝟙 Y) := by
  have hfwd : (α_ Y X A).hom ≫ (β_ Y (X ⊗ A)).hom ≫ (α_ X A Y).hom =
      ((β_ Y X).hom ⊗ₘ 𝟙 A) ≫ (α_ X Y A).hom ≫ (𝟙 X ⊗ₘ (β_ Y A).hom) := by
    simp [id_tensorHom, tensorHom_id]
  have hrev : (α_ X Y A).inv ≫ (β_ (X ⊗ Y) A).hom ≫ (α_ A X Y).inv =
      (𝟙 X ⊗ₘ (β_ Y A).hom) ≫ (α_ X A Y).inv ≫ ((β_ X A).hom ⊗ₘ 𝟙 Y) := by
    simp [id_tensorHom, tensorHom_id]
  have h1 : (α_ Y X A).hom ≫ (β_ Y (X ⊗ A)).hom =
      ((β_ Y X).hom ⊗ₘ 𝟙 A) ≫ (α_ X Y A).hom ≫ (𝟙 X ⊗ₘ (β_ Y A).hom) ≫ (α_ X A Y).inv := by
    rw [← cancel_mono (α_ X A Y).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; exact hfwd
  rw [← Category.assoc (α_ Y X A).hom, h1, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((β_ X Y).hom ⊗ₘ 𝟙 A), tensorHom_comp_tensorHom, Category.id_comp,
    symmetry, tensorHom_id, id_whiskerRight, Category.id_comp, ← hrev, Iso.hom_inv_id_assoc]

/-- Reverse chain rule in `C` for `revPartialDeriv (prom f ≫ g)`. -/
theorem revPartialDeriv_prom_comp {A B D : C}
    (f : (bang (C := C)).obj A ⟶ B) (g : (bang (C := C)).obj B ⟶ D) :
    revPartialDeriv (prom f ≫ g) =
      (ctr A ⊗ₘ 𝟙 ((dual (C := C)).obj (.op D))) ≫
        (α_ ((bang (C := C)).obj A) ((bang (C := C)).obj A) ((dual (C := C)).obj (.op D))).hom ≫
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ
          ((prom f ⊗ₘ 𝟙 ((dual (C := C)).obj (.op D))) ≫ revPartialDeriv g)) ≫
        revPartialDeriv f := by
  let f₁ : (bang (C := C)).obj A ⊗ A ⟶ B :=
    (β_ ((bang (C := C)).obj A) A).hom ≫ partialDeriv f
  let f₂ : (bang (C := C)).obj A ⊗ B ⟶ D :=
    (prom f ⊗ₘ 𝟙 B) ≫ (β_ ((bang (C := C)).obj B) B).hom ≫ partialDeriv g
  have hf : (β_ ((bang (C := C)).obj A) A).hom ≫ partialDeriv (prom f ≫ g) =
      (ctr A ⊗ₘ 𝟙 A) ≫
        ((β_ ((bang (C := C)).obj A) ((bang (C := C)).obj A)).hom ⊗ₘ 𝟙 A) ≫
        (α_ ((bang (C := C)).obj A) ((bang (C := C)).obj A) A).hom ≫
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ f₁) ≫ f₂ := by
    rw [partialDeriv_def, deriving_prom_eq_assoc]
    have h1 : (β_ ((bang (C := C)).obj A) A).hom ≫ (𝟙 A ⊗ₘ ctr A) =
        (ctr A ⊗ₘ 𝟙 A) ≫ (β_ ((bang (C := C)).obj A ⊗ (bang (C := C)).obj A) A).hom := by
      rw [braiding_naturality]
    rw [← Category.assoc (β_ ((bang (C := C)).obj A) A).hom, h1, Category.assoc]
    congr 1; dsimp only [f₁, f₂]; rw [partialDeriv_def, partialDeriv_def]
    have h2 : ∀ {Z : C} (k : B ⊗ (bang (C := C)).obj B ⟶ Z),
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ ((β_ ((bang (C := C)).obj A) A).hom ≫
          derivingTrans A ≫ f)) ≫
        (prom f ⊗ₘ 𝟙 B) ≫ (β_ ((bang (C := C)).obj B) B).hom ≫ k =
        (β_ ((bang (C := C)).obj A) ((bang (C := C)).obj A ⊗ A)).hom ≫
          ((β_ ((bang (C := C)).obj A) A).hom ⊗ₘ 𝟙 ((bang (C := C)).obj A)) ≫
          ((derivingTrans A ≫ f) ⊗ₘ prom f) ≫ k := by
      intro Z k
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
        braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [h2, symm_braiding_tensor_assoc_assoc]
  rw [revPartialDeriv_def, hf, transpose_natural_left, transpose_comp]
  have hf₂ : transpose f₂ = (prom f ⊗ₘ 𝟙 ((dual (C := C)).obj (.op D))) ≫ revPartialDeriv g := by
    dsimp only [f₂]; rw [transpose_natural_left, revPartialDeriv_def]
  rw [hf₂]; rfl

/-- Reverse differential $Rf \in \mathcal{C}_!(A \times B^\perp, A^\perp)$ in `CoKl C`
(Proposition 3.5). -/
def coKlRevDeriv {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    (bang (C := C)).obj (A ⊞ (dual (C := C)).obj (.op B)) ⟶ (dual (C := C)).obj (.op A) :=
  (seelyIso A ((dual (C := C)).obj (.op B))).inv ≫
    (𝟙 ((bang (C := C)).obj A) ⊗ₘ d ((dual (C := C)).obj (.op B))) ≫ revPartialDeriv f

theorem coKlRevDeriv_def {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    coKlRevDeriv f =
      (seelyIso A ((dual (C := C)).obj (.op B))).inv ≫
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ d ((dual (C := C)).obj (.op B))) ≫ revPartialDeriv f := by
  unfold coKlRevDeriv; rfl

/-- Reverse differential of the identity `d A` in `CoKl C` is the second projection
`d (A ⊞ A⊥) ≫ biprod.snd`. -/
theorem coKlRevDeriv_d (A : C) :
    coKlRevDeriv (d A) = d (A ⊞ (dual (C := C)).obj (.op A)) ≫ biprod.snd := by
  rw [coKlRevDeriv_def, revPartialDeriv_d]
  have h1 : (𝟙 ((bang (C := C)).obj A) ⊗ₘ d ((dual (C := C)).obj (.op A))) ≫
      (wkn A ⊗ₘ 𝟙 ((dual (C := C)).obj (.op A))) ≫ (λ_ ((dual (C := C)).obj (.op A))).hom =
      ((wkn A ⊗ₘ 𝟙 ((bang (C := C)).obj ((dual (C := C)).obj (.op A)))) ≫
        (λ_ ((bang (C := C)).obj ((dual (C := C)).obj (.op A)))).hom) ≫
        d ((dual (C := C)).obj (.op A)) := by
    rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc,
      ← leftUnitor_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.id_comp]
  rw [h1, ← Category.assoc, ← seelyIso_hom_bang_snd, Iso.inv_hom_id_assoc]
  exact (bang (C := C)).ε.naturality biprod.snd

omit [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] in
private theorem braiding_unit_unit : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [← cancel_mono (ρ_ (𝟙_ C)).hom, braiding_rightUnitor, Category.id_comp,
    unitors_equal]

/-- Middle-two swap `(X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)`. -/
private abbrev midSwap (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) :=
  (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫
    (𝟙 X₁ ⊗ₘ ((α_ X₂ Y₁ Y₂).inv ≫ ((β_ X₂ Y₁).hom ⊗ₘ 𝟙 Y₂) ≫ (α_ Y₁ X₂ Y₂).hom)) ≫
    (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv

omit [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] in
@[reassoc]
private theorem midSwap_naturality {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' : C}
    (f₁ : X₁ ⟶ X₁') (f₂ : X₂ ⟶ X₂') (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂') :
    midSwap X₁ X₂ Y₁ Y₂ ≫ ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) =
      ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫ midSwap X₁' X₂' Y₁' Y₂' := by
  dsimp only [midSwap]
  have h1 : (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv ≫ ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) =
      (f₁ ⊗ₘ (g₁ ⊗ₘ (f₂ ⊗ₘ g₂))) ≫ (α_ X₁' Y₁' (X₂' ⊗ Y₂')).inv :=
    (associator_inv_naturality f₁ g₁ (f₂ ⊗ₘ g₂)).symm
  rw [Category.assoc, Category.assoc, h1]
  have hmid :
      (𝟙 X₁ ⊗ₘ ((α_ X₂ Y₁ Y₂).inv ≫ ((β_ X₂ Y₁).hom ⊗ₘ 𝟙 Y₂) ≫ (α_ Y₁ X₂ Y₂).hom)) ≫
      (f₁ ⊗ₘ (g₁ ⊗ₘ (f₂ ⊗ₘ g₂))) =
      (f₁ ⊗ₘ (f₂ ⊗ₘ (g₁ ⊗ₘ g₂))) ≫
      (𝟙 X₁' ⊗ₘ ((α_ X₂' Y₁' Y₂').inv ≫ ((β_ X₂' Y₁').hom ⊗ₘ 𝟙 Y₂') ≫ (α_ Y₁' X₂' Y₂').hom)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    congr 1
    have hstep : ((β_ X₂ Y₁).hom ⊗ₘ 𝟙 Y₂) ≫ ((g₁ ⊗ₘ f₂) ⊗ₘ g₂) ≫ (α_ Y₁' X₂' Y₂').hom =
        ((f₂ ⊗ₘ g₁) ⊗ₘ g₂) ≫ ((β_ X₂' Y₁').hom ⊗ₘ 𝟙 Y₂') ≫ (α_ Y₁' X₂' Y₂').hom := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, ← braiding_naturality,
        ← Category.assoc ((f₂ ⊗ₘ g₁) ⊗ₘ g₂), tensorHom_comp_tensorHom, Category.comp_id]
    rw [Category.assoc, Category.assoc, ← associator_naturality, hstep,
      ← associator_inv_naturality_assoc]
  rw [← Category.assoc (𝟙 X₁ ⊗ₘ _), hmid, Category.assoc, ← associator_naturality_assoc]

/-- Contraction of a biproduct projected onto its two factors cancels `seelyIso`. -/
private theorem seelyIso_hom_ctr_fst_snd (A B : C) :
    (seelyIso A B).hom ≫ ctr (A ⊞ B) ≫
      ((bang (C := C)).map biprod.fst ⊗ₘ (bang (C := C)).map biprod.snd) =
    𝟙 ((bang (C := C)).obj A ⊗ (bang (C := C)).obj B) := by
  rw [← Category.assoc, seelyIso_ctr, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, tensorHom_comp_tensorHom, seelyIso_hom_bang_fst, seelyIso_hom_bang_snd]
  have hsplit : (((𝟙 ((bang (C := C)).obj A) ⊗ₘ wkn B) ≫ (ρ_ ((bang (C := C)).obj A)).hom) ⊗ₘ
      ((wkn A ⊗ₘ 𝟙 ((bang (C := C)).obj B)) ≫ (λ_ ((bang (C := C)).obj B)).hom)) =
      ((𝟙 ((bang (C := C)).obj A) ⊗ₘ wkn B) ⊗ₘ (wkn A ⊗ₘ 𝟙 ((bang (C := C)).obj B))) ≫
      ((ρ_ ((bang (C := C)).obj A)).hom ⊗ₘ (λ_ ((bang (C := C)).obj B)).hom) := by
    rw [tensorHom_comp_tensorHom]
  have hnat := midSwap_naturality_assoc
    (𝟙 ((bang (C := C)).obj A)) (wkn A) (wkn B) (𝟙 ((bang (C := C)).obj B))
    ((ρ_ ((bang (C := C)).obj A)).hom ⊗ₘ (λ_ ((bang (C := C)).obj B)).hom)
  rw [hsplit, hnat]
  rw [braiding_unit_unit, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
    Category.assoc, Category.assoc, ctr_wkn_right, ctr_wkn_left, id_tensorHom_id]

omit [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] in
/-- Pure monoidal coherence for erasing a single unit in `seelyIso_hom_ctr_fst_id`. -/
private theorem midSwap_unit_right (X₁ X₂ Y : C) :
    midSwap X₁ X₂ (𝟙_ C) Y ≫ ((ρ_ X₁).hom ⊗ₘ 𝟙 (X₂ ⊗ Y)) =
      (𝟙 (X₁ ⊗ X₂) ⊗ₘ (λ_ Y).hom) ≫ (α_ X₁ X₂ Y).hom := by
  dsimp only [midSwap]
  have htri : (α_ X₁ (𝟙_ C) (X₂ ⊗ Y)).inv ≫ ((ρ_ X₁).hom ⊗ₘ 𝟙 (X₂ ⊗ Y)) =
      (𝟙 X₁ ⊗ₘ (λ_ (X₂ ⊗ Y)).hom) := by
    rw [← cancel_epi (α_ X₁ (𝟙_ C) (X₂ ⊗ Y)).hom, Iso.hom_inv_id_assoc]
    simp [id_tensorHom, tensorHom_id]
  rw [Category.assoc, Category.assoc, htri, tensorHom_comp_tensorHom, Category.id_comp]
  have hinner : ((α_ X₂ (𝟙_ C) Y).inv ≫ ((β_ X₂ (𝟙_ C)).hom ⊗ₘ 𝟙 Y) ≫ (α_ (𝟙_ C) X₂ Y).hom) ≫
      (λ_ (X₂ ⊗ Y)).hom = 𝟙 X₂ ⊗ₘ (λ_ Y).hom := by
    have h1 : (α_ (𝟙_ C) X₂ Y).hom ≫ (λ_ (X₂ ⊗ Y)).hom = (λ_ X₂).hom ⊗ₘ 𝟙 Y := by
      rw [← cancel_epi (α_ (𝟙_ C) X₂ Y).inv, Iso.inv_hom_id_assoc]
      simp [tensorHom_id]
    rw [Category.assoc, Category.assoc, h1, tensorHom_comp_tensorHom, Category.id_comp,
      braiding_leftUnitor, ← cancel_epi (α_ X₂ (𝟙_ C) Y).hom, Iso.hom_inv_id_assoc]
    simp [id_tensorHom, tensorHom_id]
  rw [hinner, ← associator_naturality, tensorHom_id, id_whiskerRight]

/-- Contraction of a biproduct projected on the left factor and inverted on the right factor. -/
@[reassoc]
private theorem seelyIso_hom_ctr_fst_id (A B : C) :
    (seelyIso A B).hom ≫ ctr (A ⊞ B) ≫
      ((bang (C := C)).map biprod.fst ⊗ₘ (seelyIso A B).inv) =
    (ctr A ⊗ₘ 𝟙 ((bang (C := C)).obj B)) ≫
      (α_ ((bang (C := C)).obj A) ((bang (C := C)).obj A) ((bang (C := C)).obj B)).hom := by
  rw [← Category.assoc, seelyIso_ctr, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, tensorHom_comp_tensorHom, seelyIso_hom_bang_fst, Iso.hom_inv_id]
  have hsplit : (((𝟙 ((bang (C := C)).obj A) ⊗ₘ wkn B) ≫ (ρ_ ((bang (C := C)).obj A)).hom) ⊗ₘ
      𝟙 ((bang (C := C)).obj A ⊗ (bang (C := C)).obj B)) =
      ((𝟙 ((bang (C := C)).obj A) ⊗ₘ wkn B) ⊗ₘ
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ 𝟙 ((bang (C := C)).obj B))) ≫
      ((ρ_ ((bang (C := C)).obj A)).hom ⊗ₘ
        𝟙 ((bang (C := C)).obj A ⊗ (bang (C := C)).obj B)) := by
    have hid : 𝟙 ((bang (C := C)).obj A) ⊗ₘ 𝟙 ((bang (C := C)).obj B) =
        𝟙 ((bang (C := C)).obj A ⊗ (bang (C := C)).obj B) := by simp [tensorHom_id]
    rw [tensorHom_comp_tensorHom, hid, Category.id_comp]
  have hnat := midSwap_naturality_assoc
    (𝟙 ((bang (C := C)).obj A)) (𝟙 ((bang (C := C)).obj A)) (wkn B) (𝟙 ((bang (C := C)).obj B))
    ((ρ_ ((bang (C := C)).obj A)).hom ⊗ₘ 𝟙 ((bang (C := C)).obj A ⊗ (bang (C := C)).obj B))
  have hur := midSwap_unit_right ((bang (C := C)).obj A) ((bang (C := C)).obj A)
    ((bang (C := C)).obj B)
  simp only [Category.assoc] at hnat hur
  rw [hsplit, hnat, hur, tensorHom_id, id_whiskerRight, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id,
    Category.assoc, ctr_wkn_left]

/-- Reverse chain rule in `CoKl C` expressed on biproducts. -/
theorem coKlRevDeriv_comp {A B D : C}
    (f : (bang (C := C)).obj A ⟶ B) (g : (bang (C := C)).obj B ⟶ D) :
    coKlRevDeriv (prom f ≫ g) =
      prom (biprod.lift
        (d (A ⊞ (dual (C := C)).obj (.op D)) ≫ biprod.fst)
        (prom (biprod.lift
            ((bang (C := C)).map biprod.fst ≫ f)
            (d (A ⊞ (dual (C := C)).obj (.op D)) ≫ biprod.snd)) ≫
          coKlRevDeriv g)) ≫
      coKlRevDeriv f := by
  let X := A ⊞ (dual (C := C)).obj (.op D)
  let m : (bang (C := C)).obj X ⟶ B ⊞ (dual (C := C)).obj (.op D) :=
    biprod.lift ((bang (C := C)).map biprod.fst ≫ f) (d X ≫ biprod.snd)
  have hm : (seelyIso A ((dual (C := C)).obj (.op D))).hom ≫ prom m ≫
      (seelyIso B ((dual (C := C)).obj (.op D))).inv =
      prom f ⊗ₘ 𝟙 ((bang (C := C)).obj ((dual (C := C)).obj (.op D))) := by
    dsimp only [m]
    rw [← prom_biprod_lift_eq, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h1 : prom ((bang (C := C)).map (biprod.fst : X ⟶ A) ≫ f) =
        (bang (C := C)).map (biprod.fst : X ⟶ A) ≫ prom f := by
      rw [← prom_d_comp (biprod.fst : X ⟶ A), prom_comp_prom]
    rw [h1, prom_d_comp]
    have hsplit : ((bang (C := C)).map (biprod.fst : X ⟶ A) ≫ prom f ⊗ₘ
        (bang (C := C)).map (biprod.snd : X ⟶ (dual (C := C)).obj (.op D))) =
        ((bang (C := C)).map (biprod.fst : X ⟶ A) ⊗ₘ
          (bang (C := C)).map (biprod.snd : X ⟶ (dual (C := C)).obj (.op D))) ≫
        (prom f ⊗ₘ 𝟙 ((bang (C := C)).obj ((dual (C := C)).obj (.op D)))) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    rw [hsplit, ← Category.assoc (ctr X), ← Category.assoc (seelyIso _ _).hom,
      seelyIso_hom_ctr_fst_snd, Category.id_comp]
  have hmg : prom m ≫ coKlRevDeriv g =
      (seelyIso A ((dual (C := C)).obj (.op D))).inv ≫
        (prom f ⊗ₘ d ((dual (C := C)).obj (.op D))) ≫ revPartialDeriv g := by
    rw [coKlRevDeriv_def, ← Category.assoc (prom m)]
    have hm' : prom m ≫ (seelyIso B ((dual (C := C)).obj (.op D))).inv =
        (seelyIso A ((dual (C := C)).obj (.op D))).inv ≫
          (prom f ⊗ₘ 𝟙 ((bang (C := C)).obj ((dual (C := C)).obj (.op D)))) := by
      rw [← hm, Iso.inv_hom_id_assoc]
    rw [hm', Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  apply (cancel_epi (seelyIso A ((dual (C := C)).obj (.op D))).hom).1
  rw [coKlRevDeriv_def, Iso.hom_inv_id_assoc, revPartialDeriv_prom_comp,
    coKlRevDeriv_def f, ← prom_biprod_lift_eq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [prom_d_comp]
  have hrhs : ((bang (C := C)).map (biprod.fst : X ⟶ A) ⊗ₘ
        prom (prom m ≫ coKlRevDeriv g)) ≫
      (𝟙 ((bang (C := C)).obj A) ⊗ₘ d ((dual (C := C)).obj (.op B))) =
      ((bang (C := C)).map (biprod.fst : X ⟶ A) ⊗ₘ (prom m ≫ coKlRevDeriv g)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, prom_comp_d]
  change (𝟙 ((bang (C := C)).obj A) ⊗ₘ d ((dual (C := C)).obj (.op D))) ≫
      (ctr A ⊗ₘ 𝟙 ((dual (C := C)).obj (.op D))) ≫
      (α_ ((bang (C := C)).obj A) ((bang (C := C)).obj A) ((dual (C := C)).obj (.op D))).hom ≫
      (𝟙 ((bang (C := C)).obj A) ⊗ₘ
        ((prom f ⊗ₘ 𝟙 ((dual (C := C)).obj (.op D))) ≫ revPartialDeriv g)) ≫
      revPartialDeriv f =
    (seelyIso A ((dual (C := C)).obj (.op D))).hom ≫ ctr X ≫
      ((bang (C := C)).map (biprod.fst : X ⟶ A) ⊗ₘ prom (prom m ≫ coKlRevDeriv g)) ≫
      (𝟙 ((bang (C := C)).obj A) ⊗ₘ d ((dual (C := C)).obj (.op B))) ≫ revPartialDeriv f
  rw [← Category.assoc ((bang (C := C)).map (biprod.fst : X ⟶ A) ⊗ₘ _), hrhs, hmg]
  have hsplit2 : ((bang (C := C)).map (biprod.fst : X ⟶ A) ⊗ₘ
      ((seelyIso A ((dual (C := C)).obj (.op D))).inv ≫
        (prom f ⊗ₘ d ((dual (C := C)).obj (.op D))) ≫ revPartialDeriv g)) =
      ((bang (C := C)).map (biprod.fst : X ⟶ A) ⊗ₘ
        (seelyIso A ((dual (C := C)).obj (.op D))).inv) ≫
      (𝟙 ((bang (C := C)).obj A) ⊗ₘ
        ((prom f ⊗ₘ d ((dual (C := C)).obj (.op D))) ≫ revPartialDeriv g)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [hsplit2, Category.assoc ((bang (C := C)).map (biprod.fst : X ⟶ A) ⊗ₘ _),
    seelyIso_hom_ctr_fst_id_assoc]
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  have hpushd : (ctr A ⊗ₘ d ((dual (C := C)).obj (.op D))) ≫
      (α_ ((bang (C := C)).obj A) ((bang (C := C)).obj A) ((dual (C := C)).obj (.op D))).hom =
      (ctr A ⊗ₘ 𝟙 ((bang (C := C)).obj ((dual (C := C)).obj (.op D)))) ≫
        (α_ ((bang (C := C)).obj A) ((bang (C := C)).obj A)
          ((bang (C := C)).obj ((dual (C := C)).obj (.op D)))).hom ≫
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ
          (𝟙 ((bang (C := C)).obj A) ⊗ₘ d ((dual (C := C)).obj (.op D)))) := by
    have hnat := associator_naturality (𝟙 ((bang (C := C)).obj A)) (𝟙 ((bang (C := C)).obj A))
      (d ((dual (C := C)).obj (.op D)))
    rw [tensorHom_id, id_whiskerRight] at hnat
    rw [← hnat, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [← Category.assoc (ctr A ⊗ₘ _), hpushd, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

/-- Dual object `X⊥` in `CoKl C`. -/
abbrev coKlDual (X : CoKl C) : CoKl C :=
  Cokleisli.mk (bang (C := C)) ((dual (C := C)).obj (.op X.of))

/-- Reverse differential morphism `X ⨯ Y⊥ ⟶ X⊥` in `CoKl C` (Proposition 3.5). -/
def coKlRevDerivHom {X Y : CoKl C} (f : X ⟶ Y) : X ⨯ coKlDual Y ⟶ coKlDual X :=
  (coKlProdIso X (coKlDual Y)).hom ≫ Cokleisli.Hom.mk (coKlRevDeriv f.of)

theorem coKlRevDerivHom_def {X Y : CoKl C} (f : X ⟶ Y) :
    coKlRevDerivHom f =
      (coKlProdIso X (coKlDual Y)).hom ≫ Cokleisli.Hom.mk (coKlRevDeriv f.of) := by
  unfold coKlRevDerivHom; rfl

/-- Reverse differential of the identity morphism in `CoKl C` is the second projection. -/
theorem coKlRevDerivHom_id (X : CoKl C) : coKlRevDerivHom (𝟙 X) = prod.snd := by
  rw [coKlRevDerivHom_def, coKl_id_of, coKlRevDeriv_d]
  exact coKlProdIso_hom_snd X (coKlDual X)

/-- Reverse differential chain rule in `CoKl C`. -/
theorem coKlRevDerivHom_comp {X Y Z : CoKl C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coKlRevDerivHom (f ≫ g) =
      prod.lift prod.fst (prod.map f (𝟙 (coKlDual Z)) ≫ coKlRevDerivHom g) ≫
        coKlRevDerivHom f := by
  apply (cancel_epi (coKlProdIso X (coKlDual Z)).inv).1
  rw [coKlRevDerivHom_def, Iso.inv_hom_id_assoc]
  have hmap : (coKlProdIso X (coKlDual Z)).inv ≫ prod.map f (𝟙 (coKlDual Z)) ≫
      (coKlProdIso Y (coKlDual Z)).hom =
      Cokleisli.Hom.mk (biprod.lift
        ((bang (C := C)).map biprod.fst ≫ f.of)
        (d (X.of ⊞ (dual (C := C)).obj (.op Z.of)) ≫ biprod.snd)) := by
    rw [← cancel_mono (coKlProdIso Y (coKlDual Z)).inv, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.map_fst, ← Category.assoc, coKlProdIso_inv_fst,
        coKlProdIso_inv_fst]
      apply Cokleisli.hom_ext
      simp only [coKl_comp_of, prom_d_comp, prom_comp_d_assoc, biprod.lift_fst]
    · rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, coKlProdIso_inv_snd,
        coKlProdIso_inv_snd]
      apply Cokleisli.hom_ext
      simp only [coKl_comp_of, prom_comp_d_assoc, biprod.lift_snd]
  have hlift : (coKlProdIso X (coKlDual Z)).inv ≫
      prod.lift prod.fst (prod.map f (𝟙 (coKlDual Z)) ≫ coKlRevDerivHom g) ≫
        (coKlProdIso X (coKlDual Y)).hom =
      Cokleisli.Hom.mk (biprod.lift
        (d (X.of ⊞ (dual (C := C)).obj (.op Z.of)) ≫ biprod.fst)
        (prom (biprod.lift
            ((bang (C := C)).map biprod.fst ≫ f.of)
            (d (X.of ⊞ (dual (C := C)).obj (.op Z.of)) ≫ biprod.snd)) ≫
          coKlRevDeriv g.of)) := by
    rw [← cancel_mono (coKlProdIso X (coKlDual Y)).inv, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, coKlProdIso_inv_fst, Category.assoc, coKlProdIso_inv_fst]
      apply Cokleisli.hom_ext
      simp only [coKl_comp_of, prom_comp_d_assoc, biprod.lift_fst]
    · rw [Category.assoc, prod.lift_snd, coKlRevDerivHom_def, Category.assoc, coKlProdIso_inv_snd,
        ← Category.assoc (prod.map f (𝟙 (coKlDual Z))),
        ← Category.assoc (coKlProdIso X (coKlDual Z)).inv, hmap]
      apply Cokleisli.hom_ext
      simp only [coKl_comp_of, prom_comp_d_assoc, biprod.lift_snd]
  rw [coKlRevDerivHom_def f, ← Category.assoc (prod.lift _ _),
    ← Category.assoc (coKlProdIso X (coKlDual Z)).inv, hlift]
  apply Cokleisli.hom_ext
  simp only [coKl_comp_of]
  exact coKlRevDeriv_comp f.of g.of

/-- **Proposition 3.5** (`prop:difcat_to_lenses`): the reverse-differential functor
$D : \mathcal{C}_! \to \mathcal{E}\mathrm{Lens}(\mathcal{C}_!)$ sending $A$ to $(A, A^\perp)$
and $f : A \to B$ to $(f, \langle \pi_1, Rf \rangle)$. -/
@[expose] def dillToELens : CoKl C ⥤ ELens (CoKl C) where
  obj X := ⟨X, coKlDual X⟩
  map f :=
    { fwd := f
      bwd := prod.lift prod.fst (coKlRevDerivHom f)
      bwd_fst := prod.lift_fst _ _ }
  map_id X := by
    apply ELens.Hom.ext
    · rfl
    · apply prod.hom_ext
      · simp
      · simp [coKlRevDerivHom_id]
  map_comp f g := by
    apply ELens.Hom.ext
    · rfl
    · apply prod.hom_ext
      · simp
      · simp [coKlRevDerivHom_comp]

@[simp]
theorem dillToELens_obj (X : CoKl C) : (dillToELens (C := C)).obj X = ⟨X, coKlDual X⟩ := rfl

@[simp]
theorem dillToELens_map_fwd {X Y : CoKl C} (f : X ⟶ Y) :
    ((dillToELens (C := C)).map f).fwd = f := rfl

@[simp]
theorem dillToELens_map_bwd {X Y : CoKl C} (f : X ⟶ Y) :
    ((dillToELens (C := C)).map f).bwd = prod.lift prod.fst (coKlRevDerivHom f) := rfl

end ReverseDifferentialLenses

/-! ### 5. Kerjean--Pédrot functor and Corollary 4.5(1) (`cor:no_subsets`) -/

section KerjeanPedrotFactorization

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C] [HasPullbacks (CoKl C)]

/-- Direct definition of the Kerjean--Pédrot functor $\mathcal{C}_! \to
\mathrm{Dial}(\mathcal{C}_!)$ from Proposition 5.7 of Kerjean--Pédrot (cited in
Corollary 4.5(1)), sending $A$ to $(A, A^\perp, 1_{A \times A^\perp})$ and $f$ to $(f, Rf)$. -/
@[expose] def dillToDial : CoKl C ⥤ Dial (CoKl C) where
  obj X := ⟨X, coKlDual X, ⊤⟩
  map f := ⟨f, coKlRevDerivHom f, by rw [Subobject.pullback_top, Subobject.pullback_top]⟩
  map_id X := by
    apply Dial.hom_ext
    · rfl
    · exact coKlRevDerivHom_id X
  map_comp f g := by
    apply Dial.hom_ext
    · rfl
    · exact coKlRevDerivHom_comp f g

@[simp]
theorem dillToDial_obj (X : CoKl C) : (dillToDial C).obj X = ⟨X, coKlDual X, ⊤⟩ := rfl

@[simp]
theorem dillToDial_map_f {X Y : CoKl C} (f : X ⟶ Y) :
    ((dillToDial C).map f).f = f := rfl

@[simp]
theorem dillToDial_map_F {X Y : CoKl C} (f : X ⟶ Y) :
    ((dillToDial C).map f).F = coKlRevDerivHom f := rfl

/-- Equivalent form of **Corollary 4.5(1)** factoring through `ELens.toDial`. -/
theorem dillToDial_eq_comp_toDial : dillToDial C = dillToELens ⋙ ELens.toDial := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => ?_)
  change (dillToDial C).map f =
    eqToHom rfl ≫ (dillToELens ⋙ ELens.toDial).map f ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Dial.hom_ext
  · rfl
  · rw [Functor.comp_map, ELens.toDial_map_F, dillToELens_map_bwd, dillToDial_map_F]
    exact (prod.lift_snd prod.fst (coKlRevDerivHom f)).symm

/-- **Corollary 4.5(1)** (`cor:no_subsets`): the Kerjean--Pédrot functor
$\mathcal{C}_! \to \mathrm{Dial}(\mathcal{C}_!)$ is strictly equal to the composition
$\mathcal{C}_! \xrightarrow{D} \mathcal{E}\mathrm{Lens}(\mathcal{C}_!) \xrightarrow{G}
\mathcal{E}\mathrm{Dial}(\mathcal{C}_!) \hookrightarrow \mathrm{Dial}(\mathcal{C}_!)$. -/
theorem dillToDial_eq_comp :
    dillToDial C = dillToELens ⋙ ELens.toEDial ⋙ EDial.toDial := by
  rw [dillToDial_eq_comp_toDial, ELens.toDial_def]

end KerjeanPedrotFactorization

end Papers.arxiv_2410_22494
