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
public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Basic
public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Euclidean
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.HilbertReverseTangent
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Reverse Differential Lenses, Reverse Tangent Categories, and Dialectica Factorization

This module formalizes Propositions 3.7 and 3.8 and Corollary 4.5(2) of Barbarossa
(`arXiv:2410.22494`), connecting Cartesian reverse derivative categories (CRDCs) and reverse
tangent categories to Euclidean lenses (`ELens`), dependent lenses (`Lens`), and de Paiva's
Dialectica category (`CategoryTheory.Dial`).

## Main declarations

* `Papers.«arxiv-2410.22494».tensorIsoProd`, `Papers.«arxiv-2410.22494».revDerivProd`,
  `Papers.«arxiv-2410.22494».cartDerivProd`: canonical bridge between the monoidal product
  `A ⊗ B` of a `CartesianMonoidalCategory` and the categorical binary product `A ⨯ B`, together
  with reverse and forward derivatives transported along it.
* `Papers.«arxiv-2410.22494».revDiffToELens`: **Proposition 3.7** (`prop:revdifcat_to_lenses`),
  the reverse-tangent Euclidean lens functor $\mathcal{T}^* : \mathcal{L} \to
  \mathcal{E}\mathrm{Lens}(\mathcal{L})$ for any Cartesian reverse derivative category.
* `Papers.«arxiv-2410.22494».revDiffToDial`, `Papers.«arxiv-2410.22494».revDiffToDial_eq_comp`:
  **Corollary 4.5(2)** (`cor:no_subsets`), showing that the Kerjean–Pédrot reverse-differential
  Dialectica functor $\mathcal{L} \to \mathrm{Dial}(\mathcal{L})$ factors strictly as
  $\mathcal{L} \xrightarrow{\mathcal{T}^*} \mathcal{E}\mathrm{Lens}(\mathcal{L})
  \xrightarrow{G} \mathcal{E}\mathrm{Dial}(\mathcal{L}) \hookrightarrow \mathrm{Dial}(\mathcal{L})$.
* `Papers.«arxiv-2410.22494».DualDiffBun.toLens`, `Papers.«arxiv-2410.22494».revTangBundle`,
  `Papers.«arxiv-2410.22494».revTangToLens`: **Proposition 3.8** (`prop:revtangcat_to_lenses`),
  the reverse-tangent lens functor $\mathcal{T}^* : \mathcal{L} \to \mathrm{Lens}(\mathcal{L})$
  for any `PaperLib.CategoryTheory.TangentCategory.ReverseTangentCategory`.
* `Papers.«arxiv-2410.22494».revDiffToELens_sqMap_bwd_apply`: concrete non-vacuity witness on
  `CategoryTheory.EuclideanCat` evaluating `(revDiffToELens.map EuclideanCat.sqMap).bwd` on
  `(x, dy)` to `(x, 2 * x * dy)`.
* `Papers.«arxiv-2410.22494».discrete_revTangToLens_proj_isIso`,
  `Papers.«arxiv-2410.22494».finHilb_revTangToLens_not_isIso_proj`,
  `Papers.«arxiv-2410.22494».finHilb_revTangToLens_not_isIso_backMap_zero`,
  `Papers.«arxiv-2410.22494».finHilb_revTangToLens_iso_revDiffToELens`: non-vacuity and
  coherence witnesses for Proposition 3.8 on `ReverseTangentCategory.discrete` and
  `PaperLib.CategoryTheory.FinHilbCat`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open PaperLib PaperLib.CategoryTheory PaperLib.CategoryTheory.TangentCategory
open scoped InnerProductSpace CategoryTheory.DaggerCategory

universe v u

/-! ### 1. Cartesian-monoidal ↔ `Limits.HasBinaryProducts` bridge -/

section CartesianProductBridge

variable {L : Type u} [Category.{v} L] [CartesianMonoidalCategory L]

/-- Canonical isomorphism `A ⊗ B ≅ A ⨯ B` bridging the chosen monoidal product of a
`CartesianMonoidalCategory` with `CategoryTheory.Limits.prod`. -/
@[expose]
def tensorIsoProd (A B : L) : A ⊗ B ≅ A ⨯ B where
  hom := prod.lift (fst A B) (snd A B)
  inv := lift prod.fst prod.snd
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  inv_hom_id := by
    apply prod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem tensorIsoProd_hom_fst (A B : L) :
    (tensorIsoProd A B).hom ≫ prod.fst = fst A B := by
  simp [tensorIsoProd]

@[reassoc (attr := simp)]
theorem tensorIsoProd_hom_snd (A B : L) :
    (tensorIsoProd A B).hom ≫ prod.snd = snd A B := by
  simp [tensorIsoProd]

@[reassoc (attr := simp)]
theorem tensorIsoProd_inv_fst (A B : L) :
    (tensorIsoProd A B).inv ≫ fst A B = prod.fst := by
  simp [tensorIsoProd]

@[reassoc (attr := simp)]
theorem tensorIsoProd_inv_snd (A B : L) :
    (tensorIsoProd A B).inv ≫ snd A B = prod.snd := by
  simp [tensorIsoProd]

@[reassoc (attr := simp)]
theorem lift_comp_tensorIsoProd_hom {X A B : L} (f : X ⟶ A) (g : X ⟶ B) :
    lift f g ≫ (tensorIsoProd A B).hom = prod.lift f g := by
  apply prod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem prod_lift_comp_tensorIsoProd_inv {X A B : L} (f : X ⟶ A) (g : X ⟶ B) :
    prod.lift f g ≫ (tensorIsoProd A B).inv = lift f g := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem tensorHom_comp_tensorIsoProd_hom {A₁ B₁ A₂ B₂ : L} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (f ⊗ₘ g) ≫ (tensorIsoProd B₁ B₂).hom = (tensorIsoProd A₁ A₂).hom ≫ prod.map f g := by
  apply prod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem prod_map_comp_tensorIsoProd_inv {A₁ B₁ A₂ B₂ : L} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    prod.map f g ≫ (tensorIsoProd B₁ B₂).inv = (tensorIsoProd A₁ A₂).inv ≫ (f ⊗ₘ g) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

section DerivativesOnProd

variable [CartesianLeftAdditiveCategory L] [CartesianReverseDerivativeCategory L]

/-- The reverse derivative of `f : A ⟶ B` transported along `tensorIsoProd` to the categorical
binary product `A ⨯ B ⟶ A`. -/
@[expose]
def revDerivProd {A B : L} (f : A ⟶ B) : A ⨯ B ⟶ A :=
  (tensorIsoProd A B).inv ≫ revDeriv f

/-- Definitional unfolding of `revDerivProd`. -/
theorem revDerivProd_def {A B : L} (f : A ⟶ B) :
    revDerivProd f = (tensorIsoProd A B).inv ≫ revDeriv f := rfl

/-- The induced forward derivative of `f : A ⟶ B` transported along `tensorIsoProd` to the
categorical binary product `A ⨯ A ⟶ B`. -/
@[expose]
def cartDerivProd {A B : L} (f : A ⟶ B) : A ⨯ A ⟶ B :=
  (tensorIsoProd A A).inv ≫ cartDeriv f

/-- Definitional unfolding of `cartDerivProd`. -/
theorem cartDerivProd_def {A B : L} (f : A ⟶ B) :
    cartDerivProd f = (tensorIsoProd A A).inv ≫ cartDeriv f := rfl

/-- Reverse derivative of the identity on `A ⨯ A` is the second projection (**RD.3a**). -/
@[simp]
theorem revDerivProd_id (A : L) : revDerivProd (𝟙 A) = prod.snd := by
  rw [revDerivProd_def, revDeriv_id, tensorIsoProd_inv_snd]

/-- Reverse-mode chain rule on binary products (**RD.5**, Figure `fig:revdifcat_to_lenses`). -/
theorem revDerivProd_comp {A B C : L} (f : A ⟶ B) (g : B ⟶ C) :
    revDerivProd (f ≫ g) =
      prod.lift prod.fst (prod.map f (𝟙 C) ≫ revDerivProd g) ≫ revDerivProd f := by
  rw [revDerivProd_def, revDerivProd_def, revDerivProd_def, revDeriv_comp]
  have harg :
      (tensorIsoProd A C).inv ≫
        lift (fst A C) (lift (fst A C ≫ f) (snd A C)) ≫ (𝟙 A ⊗ₘ revDeriv g) =
      prod.lift prod.fst (prod.map f (𝟙 C) ≫ (tensorIsoProd B C).inv ≫ revDeriv g) ≫
        (tensorIsoProd A B).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, tensorIsoProd_inv_snd,
        prod.lift_snd]
      rw [← Category.assoc _ (lift (fst A C ≫ f) (snd A C)), comp_lift]
      have hpair :
          lift ((tensorIsoProd A C).inv ≫ fst A C ≫ f) ((tensorIsoProd A C).inv ≫ snd A C) =
            prod.map f (𝟙 C) ≫ (tensorIsoProd B C).inv := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hpair, Category.assoc]
  calc
    (tensorIsoProd A C).inv ≫
        lift (fst A C) (lift (fst A C ≫ f) (snd A C)) ≫ (𝟙 A ⊗ₘ revDeriv g) ≫ revDeriv f
      = ((tensorIsoProd A C).inv ≫
          lift (fst A C) (lift (fst A C ≫ f) (snd A C)) ≫ (𝟙 A ⊗ₘ revDeriv g)) ≫ revDeriv f := by
          simp only [Category.assoc]
    _ = (prod.lift prod.fst (prod.map f (𝟙 C) ≫ (tensorIsoProd B C).inv ≫ revDeriv g) ≫
          (tensorIsoProd A B).inv) ≫ revDeriv f := by rw [harg]
    _ = prod.lift prod.fst (prod.map f (𝟙 C) ≫ (tensorIsoProd B C).inv ≫ revDeriv g) ≫
          (tensorIsoProd A B).inv ≫ revDeriv f := Category.assoc _ _ _

/-- Forward derivative of the identity on `A ⨯ A` is the second projection (**CDC.3a**). -/
@[simp]
theorem cartDerivProd_id (A : L) : cartDerivProd (𝟙 A) = prod.snd := by
  rw [cartDerivProd_def, cartDeriv_id, tensorIsoProd_inv_snd]

/-- Forward-mode chain rule on binary products (**CDC.5**). -/
theorem cartDerivProd_comp {A B C : L} (f : A ⟶ B) (g : B ⟶ C) :
    cartDerivProd (f ≫ g) =
      prod.lift (prod.fst ≫ f) (cartDerivProd f) ≫ cartDerivProd g := by
  rw [cartDerivProd_def, cartDerivProd_def, cartDerivProd_def, cartDeriv_comp]
  rw [← Category.assoc, comp_lift, tensorIsoProd_inv_fst_assoc, ← Category.assoc,
    prod_lift_comp_tensorIsoProd_inv]

end DerivativesOnProd

end CartesianProductBridge

/-! ### 2. Proposition 3.7 (`prop:revdifcat_to_lenses`): CRDC to Euclidean Lenses -/

section Prop3_7

variable {L : Type u} [Category.{v} L] [CartesianMonoidalCategory L]
  [CartesianLeftAdditiveCategory L] [CartesianReverseDerivativeCategory L]

/-- **Proposition 3.7** (`prop:revdifcat_to_lenses`): For any Cartesian reverse derivative category
$\mathcal{L}$, the reverse-tangent functor $\mathcal{T}^* : \mathcal{L} \to
\mathcal{E}\mathrm{Lens}(\mathcal{L})$ sends an object $A$ to the trivial bundle $(A, A)$ and a
morphism $f : A \to B$ to $(f, \langle \pi_1, Rf \rangle)$. -/
@[expose]
def revDiffToELens : L ⥤ ELens L where
  obj A := ⟨A, A⟩
  map {A B} f :=
    { fwd := f
      bwd := prod.lift prod.fst (revDerivProd f)
      bwd_fst := prod.lift_fst _ _ }
  map_id A := by
    apply ELens.Hom.ext
    · rfl
    · apply prod.hom_ext <;> simp
  map_comp {A B C} f g := by
    apply ELens.Hom.ext
    · rfl
    · apply prod.hom_ext <;> simp [revDerivProd_comp]

@[simp]
theorem revDiffToELens_obj (A : L) :
    (revDiffToELens (L := L)).obj A = ⟨A, A⟩ := rfl

@[simp]
theorem revDiffToELens_map_fwd {A B : L} (f : A ⟶ B) :
    ((revDiffToELens (L := L)).map f).fwd = f := rfl

@[simp]
theorem revDiffToELens_map_bwd {A B : L} (f : A ⟶ B) :
    ((revDiffToELens (L := L)).map f).bwd = prod.lift prod.fst (revDerivProd f) := rfl

end Prop3_7

/-! ### 3. Corollary 4.5(2) (`cor:no_subsets`): Factorization of CRDC → Dialectica -/

section Cor4_5

variable {L : Type u} [Category.{v} L] [CartesianMonoidalCategory L]
  [CartesianLeftAdditiveCategory L] [CartesianReverseDerivativeCategory L] [HasPullbacks L]

/-- The Kerjean–Pédrot reverse-differential Dialectica functor $\mathcal{L} \to
\mathrm{Dial}(\mathcal{L})$ sending $A \mapsto (A, A, 1_{A \times A})$ and
$f \mapsto (f, Rf)$ (Corollary 4.5(2), `cor:no_subsets`). -/
@[expose]
def revDiffToDial : L ⥤ Dial L where
  obj A := ⟨A, A, ⊤⟩
  map {A B} f :=
    { f := f
      F := revDerivProd f
      le := by rw [Subobject.pullback_top, Subobject.pullback_top] }
  map_id A := by
    apply Dial.hom_ext
    · rfl
    · simp
  map_comp {A B C} f g := by
    apply Dial.hom_ext
    · rfl
    · simp [revDerivProd_comp]

@[simp]
theorem revDiffToDial_obj (A : L) :
    (revDiffToDial (L := L)).obj A = ⟨A, A, ⊤⟩ := rfl

@[simp]
theorem revDiffToDial_map_f {A B : L} (f : A ⟶ B) :
    ((revDiffToDial (L := L)).map f).f = f := rfl

@[simp]
theorem revDiffToDial_map_F {A B : L} (f : A ⟶ B) :
    ((revDiffToDial (L := L)).map f).F = revDerivProd f := rfl

/-- **Corollary 4.5(2)** (`cor:no_subsets`): The Kerjean–Pédrot functor
$\mathcal{L} \to \mathrm{Dial}(\mathcal{L})$ on a Cartesian reverse derivative category factors
strictly as
$\mathcal{L} \xrightarrow{\mathcal{T}^*} \mathcal{E}\mathrm{Lens}(\mathcal{L})
\xrightarrow{G} \mathcal{E}\mathrm{Dial}(\mathcal{L}) \hookrightarrow \mathrm{Dial}(\mathcal{L})$.
-/
theorem revDiffToDial_eq_comp :
    revDiffToDial (L := L) = revDiffToELens ⋙ ELens.toEDial ⋙ EDial.toDial := by
  rw [← ELens.toDial_def]
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun A B f => ?_)
  change (revDiffToDial (L := L)).map f =
    eqToHom rfl ≫ (revDiffToELens ⋙ ELens.toDial).map f ≫ eqToHom rfl
  simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Dial.hom_ext
  · change f = ((ELens.toDial (L := L)).map (revDiffToELens.map f)).f
    rw [ELens.toDial_map_f, revDiffToELens_map_fwd]
  · change revDerivProd f = ((ELens.toDial (L := L)).map (revDiffToELens.map f)).F
    rw [ELens.toDial_map_F, revDiffToELens_map_bwd]
    exact (prod.lift_snd _ _).symm

end Cor4_5

/-! ### 4. Proposition 3.8 (`prop:revtangcat_to_lenses`): Reverse Tangent Categories to Lenses -/

section Prop3_8

open CategoryTheory.TangentCategory

private theorem lens_hom_backMap_eq {L : Type u} [Category.{v} L] [HasPullbacks L]
    {p q : Lens L} {x y : Lens.Hom p q} (h : x = y) (hbase : x.baseMap = y.baseMap) :
    eqToHom (Lens.pullback_eq (q := q.proj) hbase.symm) ≫ x.backMap = y.backMap := by
  subst h
  simp

private theorem ofIsPullback_back_eq {L : Type u} [Category.{v} L] [HasPullbacks L]
    {p q : Lens L} {P : L} {f : p.base ⟶ q.base}
    {pbFst : P ⟶ p.base} {pbSnd : P ⟶ q.total}
    {hpb : IsPullback pbFst pbSnd f q.proj}
    {F₁ F₂ : P ⟶ p.total} {hF₁ : F₁ ≫ p.proj = pbFst} {hF₂ : F₂ ≫ p.proj = pbFst}
    (h : Lens.Hom.ofIsPullback f pbFst pbSnd hpb F₁ hF₁ =
      Lens.Hom.ofIsPullback f pbFst pbSnd hpb F₂ hF₂) :
    F₁ = F₂ := by
  have h1 := lens_hom_backMap_eq h rfl
  rw [Lens.Hom.ofIsPullback_backMap, Lens.Hom.ofIsPullback_backMap] at h1
  have h1' :
      eqToHom (Lens.pullback_eq (q := q.proj) (rfl : f = f)) ≫
        (hpb.isoPullback.inv ≫ F₁) =
        hpb.isoPullback.inv ≫ F₂ := h1
  rw [eqToHom_refl, Category.id_comp] at h1'
  exact (cancel_epi hpb.isoPullback.inv).mp h1'

section DualDiffBunToLens

variable {L : Type u} [Category.{v} L] [HasPullbacks L] [TangentCategory L]
  (D : MorphismProperty L) [IsTangentDisplayClass D]

/-- Forgetful functor $\mathrm{DBun}_D^\circ(\mathcal{L}) \to \mathrm{Lens}(\mathcal{L})$
forgetting the differential structure and retaining the underlying pullback-span lens
(**Proposition 3.8** proof, `main.tex` lines 863–866). -/
@[expose]
def DualDiffBun.toLens : DualDifferentialBundle L D ⥤ Lens L where
  obj E := ⟨E.base, E.total, E.proj⟩
  map {E F} φ :=
    Lens.Hom.ofIsPullback φ.baseMap (F.toBundle.pbFst φ.baseMap) (F.toBundle.pbSnd φ.baseMap)
      (F.toBundle.isPullback_pb φ.baseMap) φ.back.f φ.back_proj
  map_id E := by
    refine Lens.Hom.ext rfl ?_
    dsimp only [Lens.Hom.ofIsPullback_backMap, Lens.id_backMap]
    refine (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans ?_
    refine (Category.id_comp _).trans ?_
    refine (congrArg ((E.toBundle.isPullback_pb (𝟙 E.base)).isoPullback.inv ≫ ·)
      (DisplayDifferentialBundle.pullbackMap_f E.toBundle (𝟙 E.base))).trans ?_
    exact (E.toBundle.isPullback_pb (𝟙 E.base)).isoPullback_inv_snd
  map_comp {E F G} φ ψ := by
    refine Lens.Hom.ext rfl ?_
    let hpbφ := F.toBundle.isPullback_pb φ.baseMap
    let hpbψ := G.toBundle.isPullback_pb ψ.baseMap
    let hpbComp := G.toBundle.isPullback_pb (φ.baseMap ≫ ψ.baseMap)
    have hψcomm :
        (hpbψ.isoPullback.inv ≫ ψ.back.f) ≫ F.proj = pullback.fst ψ.baseMap G.proj :=
      (Category.assoc _ _ _).trans
        ((congrArg (hpbψ.isoPullback.inv ≫ ·) ψ.back_proj).trans hpbψ.isoPullback_inv_fst)
    have hpb_lift :
        (hpbComp.isoPullback.inv ≫
            (DualDifferentialBundle.liftPullback φ.baseMap ψ.baseMap).f :
            pullback (φ.baseMap ≫ ψ.baseMap) G.proj ⟶ G.toBundle.pbObj ψ.baseMap) =
          pullback.lift
            (pullback.fst (φ.baseMap ≫ ψ.baseMap) G.proj ≫ φ.baseMap)
            (pullback.snd (φ.baseMap ≫ ψ.baseMap) G.proj)
            (by simp [pullback.condition]) ≫ hpbψ.isoPullback.inv := by
      apply G.toBundle.pbHom_ext ψ.baseMap
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (hpbComp.isoPullback.inv ≫ ·)
          (DualDifferentialBundle.liftPullback_f_fst φ.baseMap ψ.baseMap)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ φ.baseMap) hpbComp.isoPullback_inv_fst).trans ?_
        symm
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) hpbψ.isoPullback_inv_fst).trans ?_
        exact pullback.lift_fst _ _ _
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (hpbComp.isoPullback.inv ≫ ·)
          (DualDifferentialBundle.liftPullback_f_snd φ.baseMap ψ.baseMap)).trans ?_
        refine hpbComp.isoPullback_inv_snd.trans ?_
        symm
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) hpbψ.isoPullback_inv_snd).trans ?_
        exact pullback.lift_snd _ _ _
    have hcomp_eq :
        (hpbComp.isoPullback.inv ≫
            (DualDifferentialBundle.compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom).f :
            pullback (φ.baseMap ≫ ψ.baseMap) G.proj ⟶ F.toBundle.pbObj φ.baseMap) =
          Lens.compLift φ.baseMap ψ.baseMap (hpbψ.isoPullback.inv ≫ ψ.back.f) hψcomm ≫
            hpbφ.isoPullback.inv := by
      apply F.toBundle.pbHom_ext φ.baseMap
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (hpbComp.isoPullback.inv ≫ ·)
          (DualDifferentialBundle.compLift_f_fst φ.baseMap ψ.baseMap ψ.back
            ψ.back_baseHom)).trans ?_
        refine hpbComp.isoPullback_inv_fst.trans ?_
        symm
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) hpbφ.isoPullback_inv_fst).trans ?_
        exact Lens.compLift_fst _ _ _ _
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (hpbComp.isoPullback.inv ≫ ·)
          (DualDifferentialBundle.compLift_f_snd φ.baseMap ψ.baseMap ψ.back
            ψ.back_baseHom)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ ψ.back.f) hpb_lift).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        symm
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) hpbφ.isoPullback_inv_snd).trans ?_
        exact Lens.compLift_snd _ _ _ _
    change eqToHom rfl ≫ hpbComp.isoPullback.inv ≫
        ((DualDifferentialBundle.compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom).f ≫
          φ.back.f) =
      Lens.compLift φ.baseMap ψ.baseMap (hpbψ.isoPullback.inv ≫ ψ.back.f) hψcomm ≫
        hpbφ.isoPullback.inv ≫ φ.back.f
    rw [eqToHom_refl, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ.back.f) hcomp_eq).trans (Category.assoc _ _ _))

/-- `DualDiffBun.toLens` is faithful, exhibiting $\mathrm{DBun}_D^\circ(\mathcal{L})$ as a
subcategory of $\mathrm{Lens}(\mathcal{L})$ (**Proposition 3.8** proof). -/
instance DualDiffBun.toLens_faithful : (DualDiffBun.toLens (L := L) D).Faithful where
  map_injective {E F} φ ψ h := by
    have hbase : φ.baseMap = ψ.baseMap := congrArg Lens.Hom.baseMap h
    cases φ with | mk f b₁ hb₁ =>
    cases ψ with | mk g b₂ hb₂ =>
    dsimp at hbase
    subst hbase
    refine DualDifferentialBundle.Hom.ext rfl ?_
    rw [eqToHom_refl, Category.id_comp]
    dsimp [DualDiffBun.toLens] at h
    exact DisplayDifferentialBundle.hom_ext (ofIsPullback_back_eq h)

end DualDiffBunToLens

variable {L : Type u} [Category.{v} L] [HasPullbacks L] [TangentCategory L]
  (D : MorphismProperty L) [IsTangentDisplayClass D] [IsTangentDisplayClass.IsProper D]

/-- The reverse tangent bundle functor $\mathcal{T}^* : \mathcal{L} \to
\mathrm{DBun}_D^\circ(\mathcal{L})$ ([ReverseTC24, Definition 25]). -/
@[expose]
def revTangBundle [ReverseTangentCategory L D] : L ⥤ DualDifferentialBundle L D :=
  reverseTangentBundleFunctor L D

/-- **Proposition 3.8** (`prop:revtangcat_to_lenses`): Every reverse tangent category $\mathcal{L}$
induces a reverse-tangent lens functor $\mathcal{T}^* : \mathcal{L} \to \mathrm{Lens}(\mathcal{L})$
obtained by composing $\mathcal{T}^* : \mathcal{L} \to \mathrm{DBun}_D^\circ(\mathcal{L})$ with
the forgetful functor `DualDiffBun.toLens`. -/
@[expose]
def revTangToLens [ReverseTangentCategory L D] : L ⥤ Lens L :=
  revTangBundle D ⋙ DualDiffBun.toLens D

@[simp]
theorem revTangToLens_obj [ReverseTangentCategory L D] (A : L) :
    (revTangToLens (L := L) D).obj A =
      ⟨((revTangBundle (L := L) D).obj A).base,
        ((revTangBundle (L := L) D).obj A).total,
        ((revTangBundle (L := L) D).obj A).proj⟩ := rfl

/-- The base object of `(revTangToLens D).obj A` is `A`. -/
theorem revTangToLens_obj_base [ReverseTangentCategory L D] (A : L) :
    ((revTangToLens (L := L) D).obj A).base = A :=
  Functor.congr_obj (reverseTangentBundleFunctor_comp_baseFunctor L D) A

/-- The forward base morphism of `(revTangToLens D).map f` agrees with `f` (up to the base
identification `revTangToLens_obj_base`). -/
theorem revTangToLens_map_baseMap [ReverseTangentCategory L D] {A B : L} (f : A ⟶ B) :
    ((revTangToLens (L := L) D).map f).baseMap =
      eqToHom (revTangToLens_obj_base D A) ≫ f ≫ eqToHom (revTangToLens_obj_base D B).symm := by
  have h := Functor.congr_hom (reverseTangentBundleFunctor_comp_baseFunctor L D) f
  rw [Functor.comp_map, DualDifferentialBundle.baseFunctor_map] at h
  exact h

/-- The backward morphism of `(revTangToLens D).map f` is the dual differential bundle backward
map transported along the pullback isomorphism. -/
@[simp]
theorem revTangToLens_map_backMap [ReverseTangentCategory L D] {A B : L} (f : A ⟶ B) :
    ((revTangToLens (L := L) D).map f).backMap =
      (((revTangBundle (L := L) D).obj B).toBundle.isPullback_pb
          ((revTangBundle (L := L) D).map f).baseMap).isoPullback.inv ≫
        ((revTangBundle (L := L) D).map f).back.f := rfl

end Prop3_8

/-! ### 5. Non-Vacuity Witness 1: `revDiffToELens` on `EuclideanCat.sqMap` -/

section EuclideanWitness

/-- Jacobian entry of `EuclideanCat.sqMap` ($x \mapsto x^2$) at `x` is `2 * x 0`. -/
private theorem jacobianMatrix_sqMap (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanCat.jacobianMatrix EuclideanCat.sqMap x 0 0 = 2 * x 0 := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (EuclideanCat.sqMap z) 0) =
      ⇑π₀ * ⇑π₀ := by
    ext z
    simp [EuclideanCat.sqMap_apply, EuclideanSpace.single, π₀, sq]
  have hderiv := HasFDerivAt.mul (π₀.hasFDerivAt (x := x)) (π₀.hasFDerivAt (x := x))
  rw [EuclideanCat.jacobianMatrix_apply, hfun, hderiv.fderiv]
  simp [π₀, EuclideanSpace.single]
  ring

/-- Explicit formula for `revDeriv EuclideanCat.sqMap` on `(x, dy)`. -/
theorem revDeriv_sqMap_apply (x dy : EuclideanSpace ℝ (Fin 1)) :
    (revDeriv EuclideanCat.sqMap) (WithLp.toLp 2 (x, dy)) =
      EuclideanSpace.single 0 (2 * x 0 * dy 0) := by
  have h := EuclideanCat.ofLp_revDeriv_toLp EuclideanCat.sqMap x dy
  ext i
  fin_cases i
  have h0 := congrArg (fun v : Fin 1 → ℝ ↦ v 0) h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
    jacobianMatrix_sqMap] at h0
  simpa [EuclideanSpace.single] using h0

/-- **Non-vacuity witness 1**: Evaluating `(revDiffToELens.map EuclideanCat.sqMap).bwd` on
`(x, dy)` (transported via `tensorIsoProd`) yields `(x, 2 * x * dy)`. -/
theorem revDiffToELens_sqMap_bwd_apply (x dy : EuclideanSpace ℝ (Fin 1)) :
    WithLp.ofLp
      (((tensorIsoProd (EuclideanCat.space 1) (EuclideanCat.space 1)).hom ≫
          (revDiffToELens.map EuclideanCat.sqMap).bwd ≫
          (tensorIsoProd (EuclideanCat.space 1) (EuclideanCat.space 1)).inv)
        (WithLp.toLp 2 (x, dy))) =
      (x, EuclideanSpace.single 0 (2 * x 0 * dy 0)) := by
  have hcomp :
      (tensorIsoProd (EuclideanCat.space 1) (EuclideanCat.space 1)).hom ≫
        (revDiffToELens.map EuclideanCat.sqMap).bwd ≫
        (tensorIsoProd (EuclideanCat.space 1) (EuclideanCat.space 1)).inv =
      lift (fst (EuclideanCat.space 1) (EuclideanCat.space 1))
        (revDeriv EuclideanCat.sqMap) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [revDiffToELens_map_bwd]
    · simp [revDiffToELens_map_bwd, revDerivProd_def]
  rw [hcomp, EuclideanCat.ofLp_lift_apply, EuclideanCat.fst_apply, revDeriv_sqMap_apply]

end EuclideanWitness

/-! ### 6. Non-Vacuity & Coherence Witnesses for Proposition 3.8 -/

section DiscreteWitness

open CategoryTheory.TangentCategory

/-- Discrete tangent category structure on `L` for the discrete witness section. -/
local instance instTangentCategoryDiscrete (L : Type u) [Category.{v} L] :
    TangentCategory L :=
  TangentCategory.discrete L

local instance instIsTangentDisplayClassDiscrete (L : Type u) [Category.{v} L] [HasPullbacks L] :
    IsTangentDisplayClass (IsTangentSubmersion.morphismProperty L) :=
  IsTangentDisplayClass.ofDiscrete L

local instance instIsProperDiscrete (L : Type u) [Category.{v} L] :
    IsTangentDisplayClass.IsProper (IsTangentSubmersion.morphismProperty L) :=
  IsTangentDisplayClass.isProper_ofDiscrete L

/-- Discrete reverse tangent category structure on `L` for the discrete witness section. -/
local instance instReverseTangentCategoryDiscrete (L : Type u) [Category.{v} L]
    [HasPullbacks L] :
    ReverseTangentCategory L (IsTangentSubmersion.morphismProperty L) :=
  ReverseTangentCategory.discrete L

/-- In any discrete reverse tangent category `ReverseTangentCategory.discrete L`, the bundle
projection of `(revTangToLens (IsTangentSubmersion.morphismProperty L)).obj A` is an
isomorphism. -/
theorem discrete_revTangToLens_proj_isIso {L : Type u} [Category.{v} L] [HasPullbacks L]
    (A : L) :
    IsIso ((revTangToLens (IsTangentSubmersion.morphismProperty L)).obj A).proj := by
  change IsIso ((reverseTangentBundleFunctor L _).obj A).proj
  exact isIso_proj_of_discrete _

end DiscreteWitness

section FinHilbWitness

open CategoryTheory.TangentCategory

/-- Canonical tangent submersion display class on `PaperLib.CategoryTheory.FinHilbCat`. -/
abbrev FinHilbD : MorphismProperty FinHilbCat :=
  IsTangentSubmersion.morphismProperty FinHilbCat

private theorem lens_eqToHom_pullback_fst {L : Type u} [Category.{v} L] {A B C : L}
    {f g : A ⟶ B} {q : C ⟶ B} [HasPullback f q] [HasPullback g q] (h : f = g) :
    eqToHom (Lens.pullback_eq (q := q) h) ≫ pullback.fst g q = pullback.fst f q := by
  subst h
  simp

private theorem lens_eqToHom_pullback_snd {L : Type u} [Category.{v} L] {A B C : L}
    {f g : A ⟶ B} {q : C ⟶ B} [HasPullback f q] [HasPullback g q] (h : f = g) :
    eqToHom (Lens.pullback_eq (q := q) h) ≫ pullback.snd g q = pullback.snd f q := by
  subst h
  simp

private theorem finHilb_dagger_zero_app (A : FinHilbCat) :
    (zero.app A)† = fst A A := by
  have hzero : (zero.app A : A ⟶ A ⊗ A) = inlCart A A :=
    (TangentCategory.ofPreadditiveCartesian_zero_app FinHilbCat A).trans (inlCart_def A A).symm
  have hdag : (zero.app A : A ⟶ A ⊗ A)† = (inlCart A A)† :=
    congrArg (·†) hzero
  refine hdag.trans ?_
  rw [← FinHilbCat.linearDagger_eq_dagger, linearDagger_def, revDeriv_inlCart,
    ← Category.assoc, inrCart_snd, Category.id_comp]

private theorem finHilb_dagger_p_app (A : FinHilbCat) :
    (p.app A)† = inlCart A A := by
  have h0 : ((zero.app A)†)† = (fst A A)† :=
    congrArg (·†) (finHilb_dagger_zero_app A)
  rw [DaggerCategory.dagger_dagger] at h0
  have hzero : (zero.app A : A ⟶ A ⊗ A) = inlCart A A :=
    (TangentCategory.ofPreadditiveCartesian_zero_app FinHilbCat A).trans (inlCart_def A A).symm
  have hp : (p.app A : A ⊗ A ⟶ A) = fst A A :=
    TangentCategory.ofPreadditiveCartesian_p_app FinHilbCat A
  exact (congrArg (·†) hp).trans (h0.symm.trans hzero)

private theorem finHilb_revTangToLens_obj_proj (A : FinHilbCat) :
    ((revTangToLens (L := FinHilbCat) FinHilbD).obj A).proj = fst A A := by
  change (FinHilbCat.dualBundle
    (tangentDisplayDifferentialBundle FinHilbCat FinHilbD A)).proj = fst A A
  rw [FinHilbCat.dualBundle_proj, tangentDisplayDifferentialBundle_zero]
  exact finHilb_dagger_zero_app A

/-- In `FinHilbCat`, the reverse-tangent lens projection at `FinHilbCat.space 1` is not an
isomorphism (non-discreteness witness). -/
theorem finHilb_revTangToLens_not_isIso_proj :
    ¬ IsIso ((revTangToLens (L := FinHilbCat) FinHilbD).obj (FinHilbCat.space 1)).proj := by
  intro h
  rw [finHilb_revTangToLens_obj_proj] at h
  have _ : IsIso (fst (FinHilbCat.space 1) (FinHilbCat.space 1)) := h
  have h_inr : inrCart (FinHilbCat.space 1) (FinHilbCat.space 1) = 0 := by
    rw [← cancel_mono (fst (FinHilbCat.space 1) (FinHilbCat.space 1)), inrCart_fst,
      Limits.zero_comp]
  have h_id : (𝟙 (FinHilbCat.space 1) : FinHilbCat.space 1 ⟶ FinHilbCat.space 1) = 0 := by
    rw [← inrCart_snd (FinHilbCat.space 1) (FinHilbCat.space 1), h_inr, Limits.zero_comp]
  have h_pt := congrArg (fun f : FinHilbCat.space 1 ⟶ FinHilbCat.space 1 ↦
    (f.hom (EuclideanSpace.single 0 (1 : ℝ))) 0) h_id
  rw [FinHilbCat.id_hom, FinHilbCat.zero_hom] at h_pt
  change ((ContinuousLinearMap.id ℝ (FinHilbCat.space 1)) (EuclideanSpace.single 0 (1 : ℝ))) 0 =
    ((0 : (FinHilbCat.space 1) →L[ℝ] (FinHilbCat.space 1)) (EuclideanSpace.single 0 (1 : ℝ))) 0
    at h_pt
  simp [EuclideanSpace.single] at h_pt

private theorem finHilb_isPullback_id_proj {B T : FinHilbCat} (p : T ⟶ B) :
    IsPullback p (𝟙 T) (𝟙 B) p := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk p (𝟙 T) (by simp)) ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
    (fun s ↦ Eq.symm (by simpa using s.condition))
    (fun s ↦ Category.comp_id s.snd)
    (fun s m _ hm₂ ↦ by simpa using hm₂)

private theorem isPullback_prod_fst_id_inv_snd (A : FinHilbCat) :
    (isPullback_prod_fst (Y := A) (𝟙 A)).isoPullback.inv ≫ prod.snd =
      pullback.snd (𝟙 A) (prod.fst : A ⨯ A ⟶ A) ≫ prod.snd := by
  have h := congrArg (· ≫ prod.snd) (isPullback_prod_fst (Y := A) (𝟙 A)).isoPullback_inv_snd
  rw [Category.assoc, prod.map_snd, Category.comp_id] at h
  exact h

private theorem isPullback_prod_fst_inv_snd {A B : FinHilbCat} (f : A ⟶ B) :
    (isPullback_prod_fst (Y := B) f).isoPullback.inv ≫ prod.snd =
      pullback.snd f (prod.fst : B ⨯ B ⟶ B) ≫ prod.snd := by
  have h := congrArg (· ≫ prod.snd) (isPullback_prod_fst (Y := B) f).isoPullback_inv_snd
  rw [Category.assoc, prod.map_snd, Category.comp_id] at h
  exact h

private def finHilb_revTangToLens_iso_hom (A : FinHilbCat) :
    (revTangToLens (L := FinHilbCat) FinHilbD).obj A ⟶
      (revDiffToELens ⋙ ELens.toLens).obj A :=
  Lens.Hom.ofIsPullback
    (p := (revTangToLens (L := FinHilbCat) FinHilbD).obj A)
    (q := (revDiffToELens ⋙ ELens.toLens).obj A)
    (𝟙 A) prod.fst (prod.map (𝟙 A) (𝟙 A)) (isPullback_prod_fst (𝟙 A))
    (tensorIsoProd A A).inv
    ((congrArg ((tensorIsoProd A A).inv ≫ ·) (finHilb_revTangToLens_obj_proj A)).trans
      (tensorIsoProd_inv_fst A A))

private def finHilb_revTangToLens_iso_inv (A : FinHilbCat) :
    (revDiffToELens ⋙ ELens.toLens).obj A ⟶
      (revTangToLens (L := FinHilbCat) FinHilbD).obj A :=
  Lens.Hom.ofIsPullback
    (p := (revDiffToELens ⋙ ELens.toLens).obj A)
    (q := (revTangToLens (L := FinHilbCat) FinHilbD).obj A)
    (𝟙 A) ((revTangToLens (L := FinHilbCat) FinHilbD).obj A).proj (𝟙 (A ⊗ A))
    (finHilb_isPullback_id_proj ((revTangToLens (L := FinHilbCat) FinHilbD).obj A).proj)
    (tensorIsoProd A A).hom
    ((tensorIsoProd_hom_fst A A).trans (finHilb_revTangToLens_obj_proj A).symm)

private theorem finHilb_revTangToLens_iso_hom_inv_id (A : FinHilbCat) :
    finHilb_revTangToLens_iso_hom A ≫ finHilb_revTangToLens_iso_inv A =
      𝟙 ((revTangToLens (L := FinHilbCat) FinHilbD).obj A) := by
  refine Lens.Hom.ext (Category.id_comp (𝟙 A)) ?_
  let p₁ : A ⊗ A ⟶ A := ((revTangToLens (L := FinHilbCat) FinHilbD).obj A).proj
  let hpb₁ : IsPullback p₁ (𝟙 (A ⊗ A)) (𝟙 A) p₁ := finHilb_isPullback_id_proj p₁
  let hpb₂ := isPullback_prod_fst (Y := A) (𝟙 A)
  have hsnd₁ : hpb₁.isoPullback.inv ≫ snd A A = pullback.snd (𝟙 A) p₁ ≫ snd A A :=
    (congrArg (· ≫ snd A A) (Category.comp_id hpb₁.isoPullback.inv).symm).trans
      (congrArg (· ≫ snd A A) hpb₁.isoPullback_inv_snd)
  apply CartesianMonoidalCategory.hom_ext
  · have hcommL :
        (eqToHom (Lens.pullback_eq (q := p₁) (Category.id_comp (𝟙 A)).symm) ≫
            (finHilb_revTangToLens_iso_hom A ≫ finHilb_revTangToLens_iso_inv A).backMap) ≫
          fst A A =
        pullback.fst (𝟙 A) p₁ := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg
        (fun x ↦ eqToHom (Lens.pullback_eq (q := p₁) (Category.id_comp (𝟙 A)).symm) ≫ x)
        ((congrArg (_ ≫ ·) (finHilb_revTangToLens_obj_proj A).symm).trans
          (Lens.Hom.comm _))).trans ?_
      exact lens_eqToHom_pullback_fst (Category.id_comp (𝟙 A)).symm
    have hcommR :
        (𝟙 ((revTangToLens (L := FinHilbCat) FinHilbD).obj A) :
            (revTangToLens (L := FinHilbCat) FinHilbD).obj A ⟶
              (revTangToLens (L := FinHilbCat) FinHilbD).obj A).backMap ≫ fst A A =
          pullback.fst (𝟙 A) p₁ :=
      (congrArg ((𝟙 ((revTangToLens (L := FinHilbCat) FinHilbD).obj A) :
          (revTangToLens (L := FinHilbCat) FinHilbD).obj A ⟶
            (revTangToLens (L := FinHilbCat) FinHilbD).obj A).backMap ≫ ·)
        (finHilb_revTangToLens_obj_proj A).symm).trans (Lens.Hom.comm _)
    exact hcommL.trans hcommR.symm
  · have hinv_comm :
        (hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom) ≫ (prod.fst : A ⨯ A ⟶ A) =
          pullback.fst (𝟙 A) p₁ := by
      calc
        (hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom) ≫ prod.fst
          = hpb₁.isoPullback.inv ≫ ((tensorIsoProd A A).hom ≫ prod.fst) := Category.assoc _ _ _
        _ = hpb₁.isoPullback.inv ≫ p₁ := by
            rw [tensorIsoProd_hom_fst]
            exact congrArg (hpb₁.isoPullback.inv ≫ ·) (finHilb_revTangToLens_obj_proj A).symm
        _ = pullback.fst (𝟙 A) p₁ := hpb₁.isoPullback_inv_fst
    dsimp only [finHilb_revTangToLens_iso_hom, finHilb_revTangToLens_iso_inv,
      Lens.comp_backMap, Lens.id_backMap, Lens.Hom.ofIsPullback_backMap]
    change (eqToHom (Lens.pullback_eq (q := p₁) (Category.id_comp (𝟙 A)).symm) ≫
        Lens.compLift (B := A) (C := A) (q := (prod.fst : A ⨯ A ⟶ A)) (r := p₁)
            (𝟙 A) (𝟙 A) (hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom) hinv_comm ≫
          (hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv)) ≫ snd A A =
      pullback.snd (𝟙 A) p₁ ≫ snd A A
    calc
      (eqToHom (Lens.pullback_eq (q := p₁) (Category.id_comp (𝟙 A)).symm) ≫
          Lens.compLift (B := A) (C := A) (q := (prod.fst : A ⨯ A ⟶ A)) (r := p₁)
              (𝟙 A) (𝟙 A) (hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom) hinv_comm ≫
            (hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv)) ≫ snd A A
        = eqToHom (Lens.pullback_eq (q := p₁) (Category.id_comp (𝟙 A)).symm) ≫
            Lens.compLift (B := A) (C := A) (q := (prod.fst : A ⨯ A ⟶ A)) (r := p₁)
                (𝟙 A) (𝟙 A) (hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom) hinv_comm ≫
              ((hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv) ≫ snd A A) := by
            simp only [Category.assoc]
      _ = eqToHom (Lens.pullback_eq (q := p₁) (Category.id_comp (𝟙 A)).symm) ≫
            (Lens.compLift (B := A) (C := A) (q := (prod.fst : A ⨯ A ⟶ A)) (r := p₁)
                (𝟙 A) (𝟙 A) (hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom) hinv_comm ≫
              pullback.snd (𝟙 A) prod.fst) ≫ prod.snd := by
            rw [Category.assoc hpb₂.isoPullback.inv, tensorIsoProd_inv_snd,
              isPullback_prod_fst_id_inv_snd A, Category.assoc (Lens.compLift _ _ _ _)]
      _ = eqToHom (Lens.pullback_eq (q := p₁) (Category.id_comp (𝟙 A)).symm) ≫
            pullback.lift (pullback.fst (𝟙 A ≫ 𝟙 A) p₁ ≫ 𝟙 A)
              (pullback.snd (𝟙 A ≫ 𝟙 A) p₁) (by rw [Category.assoc, pullback.condition]) ≫
            ((hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom) ≫ prod.snd) := by
            rw [Lens.compLift_snd, Category.assoc (pullback.lift _ _ _)]
      _ = (eqToHom (Lens.pullback_eq (q := p₁) (Category.id_comp (𝟙 A)).symm) ≫
            pullback.snd (𝟙 A ≫ 𝟙 A) p₁) ≫ snd A A := by
            rw [Category.assoc hpb₁.isoPullback.inv, tensorIsoProd_hom_snd, hsnd₁,
              pullback.lift_snd_assoc, Category.assoc]
      _ = pullback.snd (𝟙 A) p₁ ≫ snd A A := by
            rw [lens_eqToHom_pullback_snd (Category.id_comp (𝟙 A)).symm]

private theorem finHilb_revTangToLens_iso_inv_hom_id (A : FinHilbCat) :
    finHilb_revTangToLens_iso_inv A ≫ finHilb_revTangToLens_iso_hom A =
      𝟙 ((revDiffToELens ⋙ ELens.toLens).obj A) := by
  refine Lens.Hom.ext (Category.id_comp (𝟙 A)) ?_
  let p₁ : A ⊗ A ⟶ A := ((revTangToLens (L := FinHilbCat) FinHilbD).obj A).proj
  let hpb₁ : IsPullback p₁ (𝟙 (A ⊗ A)) (𝟙 A) p₁ := finHilb_isPullback_id_proj p₁
  let hpb₂ := isPullback_prod_fst (Y := A) (𝟙 A)
  have hsnd₁ : hpb₁.isoPullback.inv ≫ snd A A = pullback.snd (𝟙 A) p₁ ≫ snd A A :=
    (congrArg (· ≫ snd A A) (Category.comp_id hpb₁.isoPullback.inv).symm).trans
      (congrArg (· ≫ snd A A) hpb₁.isoPullback_inv_snd)
  apply prod.hom_ext
  · have hcommL :
        (eqToHom (Lens.pullback_eq (q := (prod.fst : A ⨯ A ⟶ A))
              (Category.id_comp (𝟙 A)).symm) ≫
            (finHilb_revTangToLens_iso_inv A ≫ finHilb_revTangToLens_iso_hom A).backMap) ≫
          prod.fst =
        pullback.fst (𝟙 A) prod.fst := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg
        (fun x ↦ eqToHom (Lens.pullback_eq (q := (prod.fst : A ⨯ A ⟶ A))
          (Category.id_comp (𝟙 A)).symm) ≫ x)
        (Lens.Hom.comm _)).trans ?_
      exact lens_eqToHom_pullback_fst (Category.id_comp (𝟙 A)).symm
    have hcommR :
        (𝟙 ((revDiffToELens ⋙ ELens.toLens).obj A) :
            (revDiffToELens ⋙ ELens.toLens).obj A ⟶
              (revDiffToELens ⋙ ELens.toLens).obj A).backMap ≫ prod.fst =
          pullback.fst (𝟙 A) prod.fst :=
      Lens.Hom.comm _
    exact hcommL.trans hcommR.symm
  · have hhom_comm :
        (hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv) ≫ p₁ =
          pullback.fst (𝟙 A) (prod.fst : A ⨯ A ⟶ A) := by
      calc
        (hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv) ≫ p₁
          = hpb₂.isoPullback.inv ≫ ((tensorIsoProd A A).inv ≫ p₁) := Category.assoc _ _ _
        _ = hpb₂.isoPullback.inv ≫ prod.fst := by
            have hp : ((tensorIsoProd A A).inv ≫ p₁) = prod.fst :=
              (congrArg ((tensorIsoProd A A).inv ≫ ·)
                (finHilb_revTangToLens_obj_proj A)).trans (tensorIsoProd_inv_fst A A)
            exact congrArg (hpb₂.isoPullback.inv ≫ ·) hp
        _ = pullback.fst (𝟙 A) prod.fst := hpb₂.isoPullback_inv_fst
    dsimp only [finHilb_revTangToLens_iso_hom, finHilb_revTangToLens_iso_inv,
      Lens.comp_backMap, Lens.id_backMap, Lens.Hom.ofIsPullback_backMap]
    change (eqToHom (Lens.pullback_eq (q := (prod.fst : A ⨯ A ⟶ A))
            (Category.id_comp (𝟙 A)).symm) ≫
        Lens.compLift (B := A) (C := A) (q := p₁) (r := (prod.fst : A ⨯ A ⟶ A))
            (𝟙 A) (𝟙 A) (hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv) hhom_comm ≫
          (hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom)) ≫ prod.snd =
      pullback.snd (𝟙 A) prod.fst ≫ prod.snd
    calc
      (eqToHom (Lens.pullback_eq (q := (prod.fst : A ⨯ A ⟶ A))
            (Category.id_comp (𝟙 A)).symm) ≫
          Lens.compLift (B := A) (C := A) (q := p₁) (r := (prod.fst : A ⨯ A ⟶ A))
              (𝟙 A) (𝟙 A) (hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv) hhom_comm ≫
            (hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom)) ≫ prod.snd
        = eqToHom (Lens.pullback_eq (q := (prod.fst : A ⨯ A ⟶ A))
              (Category.id_comp (𝟙 A)).symm) ≫
            Lens.compLift (B := A) (C := A) (q := p₁) (r := (prod.fst : A ⨯ A ⟶ A))
                (𝟙 A) (𝟙 A) (hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv) hhom_comm ≫
              ((hpb₁.isoPullback.inv ≫ (tensorIsoProd A A).hom) ≫ prod.snd) := by
            simp only [Category.assoc]
      _ = eqToHom (Lens.pullback_eq (q := (prod.fst : A ⨯ A ⟶ A))
              (Category.id_comp (𝟙 A)).symm) ≫
            (Lens.compLift (B := A) (C := A) (q := p₁) (r := (prod.fst : A ⨯ A ⟶ A))
                (𝟙 A) (𝟙 A) (hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv) hhom_comm ≫
              pullback.snd (𝟙 A) p₁) ≫ snd A A := by
            rw [Category.assoc hpb₁.isoPullback.inv, tensorIsoProd_hom_snd, hsnd₁,
              Category.assoc (Lens.compLift _ _ _ _)]
      _ = eqToHom (Lens.pullback_eq (q := (prod.fst : A ⨯ A ⟶ A))
              (Category.id_comp (𝟙 A)).symm) ≫
            pullback.lift (pullback.fst (𝟙 A ≫ 𝟙 A) prod.fst ≫ 𝟙 A)
              (pullback.snd (𝟙 A ≫ 𝟙 A) prod.fst) (by rw [Category.assoc, pullback.condition]) ≫
            ((hpb₂.isoPullback.inv ≫ (tensorIsoProd A A).inv) ≫ snd A A) := by
            rw [Lens.compLift_snd, Category.assoc (pullback.lift _ _ _)]
      _ = (eqToHom (Lens.pullback_eq (q := (prod.fst : A ⨯ A ⟶ A))
              (Category.id_comp (𝟙 A)).symm) ≫
            pullback.snd (𝟙 A ≫ 𝟙 A) prod.fst) ≫ prod.snd := by
            rw [Category.assoc hpb₂.isoPullback.inv, tensorIsoProd_inv_snd,
              isPullback_prod_fst_id_inv_snd A, pullback.lift_snd_assoc, Category.assoc]
      _ = pullback.snd (𝟙 A) prod.fst ≫ prod.snd := by
            rw [lens_eqToHom_pullback_snd (Category.id_comp (𝟙 A)).symm]

private def finHilb_revTangToLens_iso_app (A : FinHilbCat) :
    (revTangToLens (L := FinHilbCat) FinHilbD).obj A ≅
      (revDiffToELens ⋙ ELens.toLens).obj A where
  hom := finHilb_revTangToLens_iso_hom A
  inv := finHilb_revTangToLens_iso_inv A
  hom_inv_id := finHilb_revTangToLens_iso_hom_inv_id A
  inv_hom_id := finHilb_revTangToLens_iso_inv_hom_id A

private theorem finHilb_revTangBundle_map_back_snd {A B : FinHilbCat} (f : A ⟶ B) :
    ((revTangBundle (L := FinHilbCat) FinHilbD).map f).back.f ≫ snd A A =
      (FinHilbCat.dualBundle
        (tangentDisplayDifferentialBundle FinHilbCat FinHilbD B)).pbSnd
          ((tangentDisplayDifferentialBundleFunctor FinHilbCat FinHilbD).map f).baseHom ≫
        snd B B ≫ f† := by
  let E_A := tangentDisplayDifferentialBundle FinHilbCat FinHilbD A
  let E_B := tangentDisplayDifferentialBundle FinHilbCat FinHilbD B
  let φ : E_A ⟶ E_B := (tangentDisplayDifferentialBundleFunctor FinHilbCat FinHilbD).map f
  have hbf := FinHilbCat.hilbDualFun_map_back_f φ
  have h1 : (E_A.proj† ≫ snd A A : A ⟶ A) = 0 :=
    (congrArg (· ≫ snd A A) (finHilb_dagger_p_app A)).trans (inlCart_snd A A)
  have hzero_left :
      ((FinHilbCat.dualBundle E_B).pbFst φ.baseHom ≫ E_A.proj†) ≫ snd A A = 0 :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans Limits.comp_zero)
  have hproj_snd :
      (𝟙 (A ⊗ A) - (E_A.zero† : A ⊗ A ⟶ A) ≫ (E_A.proj† : A ⟶ A ⊗ A)) ≫ snd A A =
        snd A A := by
    have hsub := Preadditive.sub_comp (𝟙 (A ⊗ A))
      ((E_A.zero† : A ⊗ A ⟶ A) ≫ (E_A.proj† : A ⟶ A ⊗ A)) (snd A A)
    have h2 : ((E_A.zero† : A ⊗ A ⟶ A) ≫ (E_A.proj† : A ⟶ A ⊗ A)) ≫ snd A A = 0 :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans Limits.comp_zero)
    exact hsub.trans (by rw [Category.id_comp, h2, sub_zero])
  have hT : ((φ.f : A ⊗ A ⟶ B ⊗ B)† ≫ snd A A) = snd B B ≫ f† := by
    change (f ⊗ₘ f)† ≫ snd A A = snd B B ≫ f†
    rw [← FinHilbCat.linearDagger_eq_dagger, linearDagger_tensorHom,
      FinHilbCat.linearDagger_eq_dagger, tensorHom_snd]
  have hsum :
      ((revTangBundle (L := FinHilbCat) FinHilbD).map f).back.f ≫ snd A A =
        ((FinHilbCat.dualBundle E_B).pbFst φ.baseHom ≫ E_A.proj†) ≫ snd A A +
        (((FinHilbCat.dualBundle E_B).pbSnd φ.baseHom ≫ φ.f†) ≫
          (𝟙 (A ⊗ A) - (E_A.zero† : A ⊗ A ⟶ A) ≫ (E_A.proj† : A ⟶ A ⊗ A))) ≫ snd A A :=
    (congrArg (· ≫ snd A A) hbf).trans (Preadditive.add_comp _ _ _ _ _ _)
  refine hsum.trans ((congrArg (· + _) hzero_left).trans ((zero_add _).trans ?_))
  refine (Category.assoc _ _ _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg ((FinHilbCat.dualBundle E_B).pbSnd φ.baseHom ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hproj_snd).trans hT))

/-- In `FinHilbCat`, the backward map of `revTangToLens` on `0 : space 1 ⟶ space 1` is not an
isomorphism. -/
theorem finHilb_revTangToLens_not_isIso_backMap_zero :
    ¬ IsIso ((revTangToLens (L := FinHilbCat) FinHilbD).map
      (0 : FinHilbCat.space 1 ⟶ FinHilbCat.space 1)).backMap := by
  intro h
  rw [revTangToLens_map_backMap] at h
  let A := FinHilbCat.space 1
  let φ0 := (revTangBundle (L := FinHilbCat) FinHilbD).map (0 : A ⟶ A)
  let hpb := ((revTangBundle (L := FinHilbCat) FinHilbD).obj A).toBundle.isPullback_pb φ0.baseMap
  have _ : IsIso (hpb.isoPullback.inv ≫ φ0.back.f) := h
  have _ : IsIso φ0.back.f := IsIso.of_isIso_comp_left hpb.isoPullback.inv φ0.back.f
  have hdag : (snd A A ≫ (0 : A ⟶ A)† : A ⊗ A ⟶ A) = 0 := by
    rw [FinHilbCat.dagger_zero, Limits.comp_zero]
  have hsnd0 : φ0.back.f ≫ snd A A = 0 :=
    (finHilb_revTangBundle_map_back_snd (0 : A ⟶ A)).trans
      ((congrArg (_ ≫ ·) hdag).trans Limits.comp_zero)
  have hsnd : snd A A = 0 := (cancel_epi φ0.back.f).mp (hsnd0.trans Limits.comp_zero.symm)
  have h_id : (𝟙 A : A ⟶ A) = 0 := by
    rw [← inrCart_snd A A, hsnd, Limits.comp_zero]
  have h_pt := congrArg (fun f : A ⟶ A ↦
    (f.hom (EuclideanSpace.single 0 (1 : ℝ))) 0) h_id
  rw [FinHilbCat.id_hom, FinHilbCat.zero_hom] at h_pt
  change ((ContinuousLinearMap.id ℝ A) (EuclideanSpace.single 0 (1 : ℝ))) 0 =
    ((0 : A →L[ℝ] A) (EuclideanSpace.single 0 (1 : ℝ))) 0 at h_pt
  simp [EuclideanSpace.single] at h_pt

private theorem finHilb_revTangToLens_nat_hbase {A B : FinHilbCat} (f : A ⟶ B) :
    ((revTangToLens (L := FinHilbCat) FinHilbD).map f ≫
      (finHilb_revTangToLens_iso_app B).hom).baseMap =
    ((finHilb_revTangToLens_iso_app A).hom ≫
      (revDiffToELens ⋙ ELens.toLens).map f).baseMap := by
  rw [Lens.comp_baseMap, Lens.comp_baseMap]
  change (FinHilbCat.hilbDualFun.map
      ((tangentDisplayDifferentialBundleFunctor FinHilbCat FinHilbD).map f)).baseMap ≫ 𝟙 B =
    𝟙 A ≫ f
  exact (congrArg (· ≫ 𝟙 B) ((FinHilbCat.hilbDualFun_map_baseMap _).trans
    (tangentDisplayDifferentialBundleFunctor_map_baseHom FinHilbCat FinHilbD f))).trans
      ((Category.comp_id f).trans (Category.id_comp f).symm)

private theorem finHilb_revTangToLens_nat_hL {A B : FinHilbCat} (f : A ⟶ B) :
    (eqToHom (Lens.pullback_eq (q := (revDiffToELens ⋙ ELens.toLens).obj B |>.proj)
        (finHilb_revTangToLens_nat_hbase f).symm) ≫
      ((revTangToLens (L := FinHilbCat) FinHilbD).map f ≫
        (finHilb_revTangToLens_iso_app B).hom).backMap) ≫ snd A A =
    pullback.snd ((finHilb_revTangToLens_iso_app A).hom ≫
        (revDiffToELens ⋙ ELens.toLens).map f).baseMap prod.fst ≫
      prod.snd ≫ f† := by
  let p₁B : B ⊗ B ⟶ B := ((revTangToLens (L := FinHilbCat) FinHilbD).obj B).proj
  let fB : A ⟶ B := ((revTangBundle (L := FinHilbCat) FinHilbD).map f).baseMap
  let hpbB := isPullback_prod_fst (Y := B) (𝟙 B)
  let E_A := tangentDisplayDifferentialBundle FinHilbCat FinHilbD A
  let E_B := tangentDisplayDifferentialBundle FinHilbCat FinHilbD B
  let φ : E_A ⟶ E_B := (tangentDisplayDifferentialBundleFunctor FinHilbCat FinHilbD).map f
  let hpbEB := ((revTangBundle (L := FinHilbCat) FinHilbD).obj B).toBundle.isPullback_pb
    ((revTangBundle (L := FinHilbCat) FinHilbD).map f).baseMap
  let leg : pullback fB p₁B ⟶ A ⊗ A :=
    hpbEB.isoPullback.inv ≫ ((revTangBundle (L := FinHilbCat) FinHilbD).map f).back.f
  have hback_snd :
      leg ≫ snd A A = pullback.snd fB p₁B ≫ snd B B ≫ f† :=
    (Category.assoc _ _ _).trans
      ((congrArg (hpbEB.isoPullback.inv ≫ ·) (finHilb_revTangBundle_map_back_snd f)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ snd B B ≫ f†) hpbEB.isoPullback_inv_snd)))
  have hbase_fin : fB ≫ 𝟙 B = 𝟙 A ≫ f := finHilb_revTangToLens_nat_hbase f
  have hBcomm :
      (hpbB.isoPullback.inv ≫ (tensorIsoProd B B).inv) ≫ p₁B =
        pullback.fst (𝟙 B) (prod.fst : B ⨯ B ⟶ B) :=
    (Category.assoc _ _ _).trans
      ((congrArg (hpbB.isoPullback.inv ≫ ·)
        ((congrArg ((tensorIsoProd B B).inv ≫ ·) (finHilb_revTangToLens_obj_proj B)).trans
          (tensorIsoProd_inv_fst B B))).trans
        hpbB.isoPullback_inv_fst)
  dsimp only [finHilb_revTangToLens_iso_app, finHilb_revTangToLens_iso_hom,
    Lens.comp_backMap, Lens.Hom.ofIsPullback_backMap]
  rw [revTangToLens_map_backMap]
  change (eqToHom (Lens.pullback_eq (q := (prod.fst : B ⨯ B ⟶ B)) hbase_fin.symm) ≫
        Lens.compLift (B := B) (C := B) (q := p₁B) (r := (prod.fst : B ⨯ B ⟶ B))
            fB (𝟙 B) (hpbB.isoPullback.inv ≫ (tensorIsoProd B B).inv) hBcomm ≫ leg) ≫
        snd A A =
      pullback.snd (𝟙 A ≫ f) prod.fst ≫ prod.snd ≫ f†
  simp only [Category.assoc]
  rw [hback_snd, ← Category.assoc (Lens.compLift _ _ _ _),
    Lens.compLift_snd, Category.assoc (pullback.lift _ _ _),
    Category.assoc hpbB.isoPullback.inv,
    ← Category.assoc (tensorIsoProd B B).inv (snd B B),
    tensorIsoProd_inv_snd, ← Category.assoc hpbB.isoPullback.inv prod.snd,
    isPullback_prod_fst_id_inv_snd B,
    Category.assoc (pullback.snd (𝟙 B) prod.fst),
    ← Category.assoc (pullback.lift _ _ _), pullback.lift_snd,
    ← Category.assoc (eqToHom _) (pullback.snd (fB ≫ 𝟙 B) prod.fst),
    lens_eqToHom_pullback_snd hbase_fin.symm]

private theorem finHilb_revTangToLens_nat_hR {A B : FinHilbCat} (f : A ⟶ B) :
    ((finHilb_revTangToLens_iso_app A).hom ≫
      (revDiffToELens ⋙ ELens.toLens).map f).backMap ≫ snd A A =
    pullback.snd ((finHilb_revTangToLens_iso_app A).hom ≫
        (revDiffToELens ⋙ ELens.toLens).map f).baseMap prod.fst ≫
      prod.snd ≫ f† := by
  let hpbA := isPullback_prod_fst (Y := A) (𝟙 A)
  let hpbF := isPullback_prod_fst (Y := B) f
  have hFcomm :
      (hpbF.isoPullback.inv ≫ prod.lift prod.fst (revDerivProd f)) ≫ prod.fst =
        pullback.fst f (prod.fst : B ⨯ B ⟶ B) :=
    (Category.assoc _ _ _).trans
      ((congrArg (hpbF.isoPullback.inv ≫ ·) (prod.lift_fst _ _)).trans
        hpbF.isoPullback_inv_fst)
  dsimp only [finHilb_revTangToLens_iso_app, finHilb_revTangToLens_iso_hom,
    Lens.comp_backMap, Lens.Hom.ofIsPullback_backMap]
  change (Lens.compLift (B := A) (C := B) (q := (prod.fst : A ⨯ A ⟶ A))
          (r := (prod.fst : B ⨯ B ⟶ B)) (𝟙 A) f
          (hpbF.isoPullback.inv ≫ prod.lift prod.fst (revDerivProd f)) hFcomm ≫
        hpbA.isoPullback.inv ≫ (tensorIsoProd A A).inv) ≫ snd A A =
      pullback.snd (𝟙 A ≫ f) prod.fst ≫ prod.snd ≫ f†
  rw [Category.assoc (Lens.compLift _ _ _ _), Category.assoc hpbA.isoPullback.inv,
    tensorIsoProd_inv_snd, isPullback_prod_fst_id_inv_snd A,
    ← Category.assoc (Lens.compLift _ _ _ _), Lens.compLift_snd, Category.assoc,
    Category.assoc hpbF.isoPullback.inv, prod.lift_snd, revDerivProd_def,
    FinHilbCat.revDeriv_eq_linRevDeriv, FinHilbCat.linRevDeriv_def,
    ← Category.assoc (tensorIsoProd A B).inv, tensorIsoProd_inv_snd,
    ← Category.assoc hpbF.isoPullback.inv, isPullback_prod_fst_inv_snd f,
    Category.assoc, pullback.lift_snd_assoc]

/-- **Coherence witness for Proposition 3.8**: On `CategoryTheory.FinHilbCat` (which is both a
reverse tangent category and a Cartesian reverse derivative category), the reverse-tangent lens
functor `revTangToLens FinHilbD` is naturally isomorphic to `revDiffToELens ⋙ ELens.toLens`. -/
def finHilb_revTangToLens_iso_revDiffToELens :
    revTangToLens (L := FinHilbCat) FinHilbD ≅ revDiffToELens ⋙ ELens.toLens :=
  NatIso.ofComponents finHilb_revTangToLens_iso_app fun {A B} f => by
    refine Lens.Hom.ext (finHilb_revTangToLens_nat_hbase f) ?_
    apply CartesianMonoidalCategory.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg
        (fun x ↦ eqToHom (Lens.pullback_eq (q := (revDiffToELens ⋙ ELens.toLens).obj B |>.proj)
          (finHilb_revTangToLens_nat_hbase f).symm) ≫ x)
        ((congrArg (_ ≫ ·) (finHilb_revTangToLens_obj_proj A).symm).trans
          (Lens.Hom.comm _))).trans ?_
      refine (lens_eqToHom_pullback_fst (finHilb_revTangToLens_nat_hbase f).symm).trans ?_
      symm
      refine (congrArg (_ ≫ ·) (finHilb_revTangToLens_obj_proj A).symm).trans ?_
      exact Lens.Hom.comm _
    · exact (finHilb_revTangToLens_nat_hL f).trans (finHilb_revTangToLens_nat_hR f).symm

end FinHilbWitness

end Papers.arxiv_2410_22494

end
