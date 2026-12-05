module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zeuner, Matthias Hutzler, "The Functor
   of Points Approach to Schemes in Cubical Agda", arXiv:2403.13088 (v1),
   https://arxiv.org/abs/2403.13088v1, DOI: https://doi.org/10.4230/LIPIcs.ITP.2024.38. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2403_13088.ZFunctors
import Mathlib.RingTheory.Ideal.Maps

/-!
# The Zariski Coverage and Local $\mathbb{Z}$-Functors

This module formalizes Section 4 of Max Zeuner and Matthias Hutzler,
*The Functor of Points Approach to Schemes in Cubical Agda* (`arXiv:2403.13088v1`),
proved under standard Lean axioms:

1. **Coverages, compatible families, sheaves, and subcanonicity**:
   Built directly on Mathlib's canonical `CategoryTheory.Coverage`,
   `Presieve.Arrows.Compatible`, `Presieve.Arrows.toCompatible`, `Presieve.IsSheaf`, and
   `GrothendieckTopology.Subcanonical`, bridged to `ZFunctor.{u}` via `toOpPresheaf`.
2. **Unimodular vectors and the Zariski coverage**:
   `IsUnimodular`, `locAwayCat`, `locAwayHom`, `zariskiCoverPresieve`, pullback stability
   (`isUnimodular_map`, `zariskiCoverPresieve_pullback_stability`), and
   `zariskiCoverage : Coverage (CommRingCat.{u})ᵒᵖ`.
3. **Local and Zariski-separated $\mathbb{Z}$-functors**:
   `IsLocalZFunctor`, `IsZariskiSeparated`, `IsZariskiCompatible`, `zariskiRestrictMap`,
   and the concrete bijection characterization `isLocalZFunctor_iff_bijective_restrict`.
4. **Subcanonicity of the Zariski coverage**:
   The localization gluing isomorphism `zariskiRingGluingEquiv`, the two-step isomorphism chain
   for `spObj A`, `isLocalZFunctor_spObj`, `isLocalZFunctor_of_isAffine`, and
   `zariskiCoverage_subcanonical`.

## Main declarations

* `IsUnimodular`, `isUnimodular_map`, `locAwayCat`, `locAwayHom`, `locAwayToMulLeft`,
  `locAwayToMulRight`.
* `zariskiCoverPresieve`, `zariskiCoverPresieve_pullback_stability`, `zariskiCoverage`.
* `toOpPresheaf`, `toOpPresheafSpObjIsoYoneda`, `IsLocalZFunctor`, `IsZariskiSeparated`,
  `IsZariskiCompatible`, `zariskiRestrictMap`, `isLocalZFunctor_iff_bijective_restrict`.
* `zariskiRingGluingEquiv`, `spObjHomOverlapEquiv`, `spObjOverlapCompatibleEquiv`,
  `isLocalZFunctor_spObj`, `isLocalZFunctor_of_isAffine`, `zariskiCoverage_subcanonical`.

## Source correspondence

* `\label{def: Coverage}`: `CategoryTheory.Coverage`, `zariskiCoverage`.
* `\label{def: compFam}`: `Presieve.Arrows.Compatible`, `IsZariskiCompatible`,
  `zariskiRestrictMap`.
* `\label{def: isSheaf}`: `Presieve.IsSheaf`, `Presieve.isSheaf_coverage`,
  `Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible`, `IsLocalZFunctor`.
* `\label{def: subcanonical}`: `GrothendieckTopology.Subcanonical`.
* `\label{def: ZariskiCoverage}`: `IsUnimodular`, `zariskiCoverPresieve`, `zariskiCoverage`,
  `IsLocalZFunctor`.
* `\label{lem: pullbackStability}`: `isUnimodular_map`, `zariskiCoverPresieve_pullback_stability`.
* `\label{thm: subcanonicalZariskiCoverage}`: `zariskiRingGluingEquiv`, `isLocalZFunctor_spObj`,
  `zariskiCoverage_subcanonical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13088

open CategoryTheory Opposite

universe u

/-! ## 1. Unimodular Vectors and Localization-Away Morphisms -/

/-- A finite tuple `f : Fin n → R` is *unimodular* if its entries generate the unit ideal of `R`. -/
def IsUnimodular {R : Type u} [CommSemiring R] {n : ℕ} (f : Fin n → R) : Prop :=
  (1 : R) ∈ Ideal.span (Set.range f)

theorem isUnimodular_iff {R : Type u} [CommSemiring R] {n : ℕ} (f : Fin n → R) :
    IsUnimodular f ↔ (1 : R) ∈ Ideal.span (Set.range f) := Iff.rfl

theorem isUnimodular_iff_span_eq_top {R : Type u} [CommSemiring R] {n : ℕ} (f : Fin n → R) :
    IsUnimodular f ↔ Ideal.span (Set.range f) = ⊤ :=
  (Ideal.eq_top_iff_one _).symm

/-- Unimodularity is preserved under ring homomorphisms. -/
theorem isUnimodular_map {R A : Type u} [CommSemiring R] [CommSemiring A] (φ : R →+* A)
    {n : ℕ} {f : Fin n → R} (hf : IsUnimodular f) : IsUnimodular (φ ∘ f) := by
  rw [isUnimodular_iff_span_eq_top] at hf ⊢
  have hmap : Ideal.map φ (Ideal.span (Set.range f)) = ⊤ := by rw [hf, Ideal.map_top]
  rw [Ideal.map_span, ← Set.range_comp] at hmap
  exact hmap

/-- The localization `Localization.Away f` viewed as an object of `CommRingCat.{u}`. -/
abbrev locAwayCat (R : CommRingCat.{u}) (f : R) : CommRingCat.{u} :=
  CommRingCat.of (Localization.Away f)

/-- The canonical localization morphism `R ⟶ locAwayCat R f` induced by `algebraMap`. -/
def locAwayHom (R : CommRingCat.{u}) (f : R) : R ⟶ locAwayCat R f :=
  CommRingCat.ofHom (algebraMap R (Localization.Away f))

@[simp]
theorem locAwayHom_hom (R : CommRingCat.{u}) (f : R) :
    (locAwayHom R f).hom = algebraMap R (Localization.Away f) := by rfl

/-- The canonical morphism `locAwayCat R f ⟶ locAwayCat R (f * g)` inverting `g`. -/
noncomputable def locAwayToMulLeft (R : CommRingCat.{u}) (f g : R) :
    locAwayCat R f ⟶ locAwayCat R (f * g) :=
  CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight (P := Localization.Away (f * g)) f g)

/-- The canonical morphism `locAwayCat R g ⟶ locAwayCat R (f * g)` inverting `f`. -/
noncomputable def locAwayToMulRight (R : CommRingCat.{u}) (f g : R) :
    locAwayCat R g ⟶ locAwayCat R (f * g) :=
  CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft (P := Localization.Away (f * g)) g f)

@[simp]
theorem locAwayToMulLeft_hom (R : CommRingCat.{u}) (f g : R) :
    (locAwayToMulLeft R f g).hom =
      IsLocalization.Away.awayToAwayRight (P := Localization.Away (f * g)) f g := by rfl

@[simp]
theorem locAwayToMulRight_hom (R : CommRingCat.{u}) (f g : R) :
    (locAwayToMulRight R f g).hom =
      IsLocalization.Away.awayToAwayLeft (P := Localization.Away (f * g)) g f := by rfl

@[simp]
theorem locAwayHom_comp_locAwayToMulLeft (R : CommRingCat.{u}) (f g : R) :
    locAwayHom R f ≫ locAwayToMulLeft R f g = locAwayHom R (f * g) := by
  apply CommRingCat.hom_ext
  refine RingHom.ext fun r ↦ ?_
  simp only [locAwayHom, locAwayToMulLeft, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply]
  exact IsLocalization.Away.awayToAwayRight_eq (P := Localization.Away (f * g)) f g r

@[simp]
theorem locAwayHom_comp_locAwayToMulRight (R : CommRingCat.{u}) (f g : R) :
    locAwayHom R g ≫ locAwayToMulRight R f g = locAwayHom R (f * g) := by
  apply CommRingCat.hom_ext
  refine RingHom.ext fun r ↦ ?_
  simp only [locAwayHom, locAwayToMulRight, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply]
  exact IsLocalization.Away.awayToAwayLeft_eq (P := Localization.Away (f * g)) g f r

/-- The morphism `locAwayCat R f ⟶ locAwayCat A (φ.hom f)` induced by a ring morphism `φ`. -/
noncomputable def locAwayMap {R A : CommRingCat.{u}} (φ : R ⟶ A) (f : R) :
    locAwayCat R f ⟶ locAwayCat A (φ.hom f) :=
  CommRingCat.ofHom (Localization.awayMap φ.hom f)

@[simp]
theorem locAwayHom_comp_locAwayMap {R A : CommRingCat.{u}} (φ : R ⟶ A) (f : R) :
    locAwayHom R f ≫ locAwayMap φ f = φ ≫ locAwayHom A (φ.hom f) := by
  apply CommRingCat.hom_ext
  refine RingHom.ext fun r ↦ ?_
  simp only [locAwayHom, locAwayMap, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply]
  exact IsLocalization.map_eq (M := Submonoid.powers f) (T := Submonoid.powers (φ.hom f)) _ r

/-! ## 2. The Zariski Coverage on `(CommRingCat.{u})ᵒᵖ` -/

/-- The presieve on `op R` in `(CommRingCat.{u})ᵒᵖ` generated by the reversed localization
morphisms `(locAwayHom R (f i)).op` for `i : Fin n`. -/
def zariskiCoverPresieve (R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R) : Presieve (op R) :=
  Presieve.ofArrows (fun i ↦ op (locAwayCat R (f i))) (fun i ↦ (locAwayHom R (f i)).op)

/-- Pullback stability of Zariski covering presieves: pulling back the cover associated to
`f : Fin n → R` along `φ : R ⟶ A` factors through the cover associated to `φ.hom ∘ f`. -/
theorem zariskiCoverPresieve_pullback_stability {R A : CommRingCat.{u}} (φ : R ⟶ A) {n : ℕ}
    (f : Fin n → R) :
    (zariskiCoverPresieve A (φ.hom ∘ f)).FactorsThruAlong (zariskiCoverPresieve R f) φ.op := by
  intro Z g hg
  rcases hg with ⟨i⟩
  refine ⟨op (locAwayCat R (f i)), (locAwayMap φ (f i)).op, (locAwayHom R (f i)).op,
    Presieve.ofArrows.mk i, ?_⟩
  rw [← op_comp, ← op_comp, locAwayHom_comp_locAwayMap]
  rfl

/-- The Zariski coverage on `(CommRingCat.{u})ᵒᵖ`, whose covering presieves on `op R` are the
families `zariskiCoverPresieve R f` indexed by unimodular vectors `f : Fin n → R`. -/
def zariskiCoverage : Coverage (CommRingCat.{u})ᵒᵖ where
  coverings R :=
    { S | ∃ (n : ℕ) (f : Fin n → R.unop), IsUnimodular f ∧ S = zariskiCoverPresieve R.unop f }
  pullback := by
    intro R A φ S hS
    rcases hS with ⟨n, f, hf, rfl⟩
    refine ⟨zariskiCoverPresieve A.unop (φ.unop.hom ∘ f),
      ⟨n, φ.unop.hom ∘ f, isUnimodular_map φ.unop.hom hf, rfl⟩, ?_⟩
    simpa using zariskiCoverPresieve_pullback_stability φ.unop f

theorem mem_zariskiCoverage_iff (R : CommRingCat.{u}) (S : Presieve (op R)) :
    S ∈ zariskiCoverage (op R) ↔
      ∃ (n : ℕ) (f : Fin n → R), IsUnimodular f ∧ S = zariskiCoverPresieve R f := Iff.rfl

theorem zariskiCoverPresieve_mem_zariskiCoverage (R : CommRingCat.{u}) {n : ℕ} {f : Fin n → R}
    (hf : IsUnimodular f) : zariskiCoverPresieve R f ∈ zariskiCoverage (op R) :=
  ⟨n, f, hf, rfl⟩

/-! ## 3. Local and Zariski-Separated $\mathbb{Z}$-Functors -/

/-- View a $\mathbb{Z}$-functor `X : CommRingCat.{u} ⥤ Type u` as a presheaf on
`(CommRingCat.{u})ᵒᵖ` via `opOpEquivalence`. -/
@[expose]
def toOpPresheaf (X : ZFunctor.{u}) : ((CommRingCat.{u})ᵒᵖ)ᵒᵖ ⥤ Type u :=
  (opOpEquivalence CommRingCat.{u}).functor ⋙ X

theorem toOpPresheaf_obj (X : ZFunctor.{u}) (R : CommRingCat.{u}) :
    (toOpPresheaf X).obj (op (op R)) = X.obj R := rfl

@[simp]
theorem toOpPresheaf_map (X : ZFunctor.{u}) {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : X.obj R) :
    (toOpPresheaf X).map φ.op.op x = X.map φ x := rfl

/-- Natural isomorphism identifying `toOpPresheaf (spObj A)` with the Yoneda presheaf
`yoneda.obj (op A)` on `(CommRingCat.{u})ᵒᵖ`. -/
def toOpPresheafSpObjIsoYoneda (A : CommRingCat.{u}) :
    toOpPresheaf (spObj A) ≅ yoneda.obj (op A) where
  hom :=
    { app R := ↾fun (f : A ⟶ R.unop.unop) ↦ f.op
      naturality _ _ _ := by apply TypeCat.Hom.ext; ext _; rfl }
  inv :=
    { app R := ↾fun (f : R.unop ⟶ op A) ↦ f.unop
      naturality _ _ _ := by apply TypeCat.Hom.ext; ext _; rfl }
  hom_inv_id := by ext _ _; rfl
  inv_hom_id := by ext _ _; rfl

/-- A $\mathbb{Z}$-functor `X` is *local* if `toOpPresheaf X` is a sheaf with respect to the
Zariski coverage. -/
def IsLocalZFunctor (X : ZFunctor.{u}) : Prop :=
  Presieve.IsSheaf zariskiCoverage.toGrothendieck (toOpPresheaf X)

theorem isLocalZFunctor_def (X : ZFunctor.{u}) :
    IsLocalZFunctor X ↔ Presieve.IsSheaf zariskiCoverage.toGrothendieck (toOpPresheaf X) :=
  Iff.rfl

/-- Concrete compatibility condition for a family `x : (i : Fin n) → X.obj (locAwayCat R (f i))`
over a cover `f : Fin n → R` of `R`. -/
def IsZariskiCompatible (X : ZFunctor.{u}) (R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (x : (i : Fin n) → X.obj (locAwayCat R (f i))) : Prop :=
  ∀ (i j : Fin n) (A : CommRingCat.{u}) (gi : locAwayCat R (f i) ⟶ A)
    (gj : locAwayCat R (f j) ⟶ A),
    locAwayHom R (f i) ≫ gi = locAwayHom R (f j) ≫ gj →
      X.map gi (x i) = X.map gj (x j)

theorem isZariskiCompatible_def (X : ZFunctor.{u}) (R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (x : (i : Fin n) → X.obj (locAwayCat R (f i))) :
    IsZariskiCompatible X R f x ↔
      ∀ (i j : Fin n) (A : CommRingCat.{u}) (gi : locAwayCat R (f i) ⟶ A)
        (gj : locAwayCat R (f j) ⟶ A),
        locAwayHom R (f i) ≫ gi = locAwayHom R (f j) ≫ gj →
          X.map gi (x i) = X.map gj (x j) := Iff.rfl

theorem isZariskiCompatible_iff_arrows (X : ZFunctor.{u}) (R : CommRingCat.{u}) {n : ℕ}
    (f : Fin n → R) (x : (i : Fin n) → X.obj (locAwayCat R (f i))) :
    IsZariskiCompatible X R f x ↔
      Presieve.Arrows.Compatible (toOpPresheaf X) (fun i ↦ (locAwayHom R (f i)).op) x := by
  constructor
  · intro hx i j Z gi gj h
    have h' : locAwayHom R (f i) ≫ gi.unop = locAwayHom R (f j) ≫ gj.unop := by
      apply Quiver.Hom.op_inj
      simpa [op_comp] using h
    exact hx i j Z.unop gi.unop gj.unop h'
  · intro hx i j A gi gj h
    exact hx i j (op A) gi.op gj.op (by rw [← op_comp, ← op_comp, h])

/-- The canonical restriction map $\sigma_X : X(R) \to \mathrm{CompatibleFam}^X(\{f_i\})$ sending
a section $s \in X(R)$ to its restrictions $X(R \to R[1/f_i])(s)$. -/
def zariskiRestrictMap (X : ZFunctor.{u}) (R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (s : X.obj R) : { x // IsZariskiCompatible X R f x } :=
  ⟨fun i ↦ X.map (locAwayHom R (f i)) s, fun i j A gi gj h ↦ by
    change (X.map (locAwayHom R (f i)) ≫ X.map gi) s = (X.map (locAwayHom R (f j)) ≫ X.map gj) s
    rw [← Functor.map_comp, ← Functor.map_comp, h]⟩

@[simp]
theorem zariskiRestrictMap_coe (X : ZFunctor.{u}) (R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (s : X.obj R) (i : Fin n) :
    (zariskiRestrictMap X R f s).1 i = X.map (locAwayHom R (f i)) s := by rfl

/-- A $\mathbb{Z}$-functor `X` is local if and only if the canonical restriction map
`zariskiRestrictMap X R f` is bijective for every ring `R` and unimodular vector `f`. -/
theorem isLocalZFunctor_iff_bijective_restrict (X : ZFunctor.{u}) :
    IsLocalZFunctor X ↔
      ∀ (R : CommRingCat.{u}) (n : ℕ) (f : Fin n → R),
        IsUnimodular f → Function.Bijective (zariskiRestrictMap X R f) := by
  rw [isLocalZFunctor_def, Presieve.isSheaf_coverage]
  constructor
  · intro hX R n f hf
    have hSh := hX (zariskiCoverPresieve R f) (zariskiCoverPresieve_mem_zariskiCoverage R hf)
    rw [zariskiCoverPresieve, Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible] at hSh
    let e : { x // IsZariskiCompatible X R f x } ≃
        Subtype (Presieve.Arrows.Compatible (toOpPresheaf X)
          (fun i ↦ (locAwayHom R (f i)).op)) :=
      Equiv.subtypeEquivRight (isZariskiCompatible_iff_arrows X R f)
    have hcomp : e ∘ zariskiRestrictMap X R f =
        Presieve.Arrows.toCompatible (toOpPresheaf X) (fun i ↦ (locAwayHom R (f i)).op) := by
      ext s i; rfl
    exact (e.bijective.of_comp_iff' _).mp (hcomp.symm ▸ hSh)
  · intro hX Rop S hS
    rcases hS with ⟨n, f, hf, rfl⟩
    rw [zariskiCoverPresieve, Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible]
    let e : { x // IsZariskiCompatible X Rop.unop f x } ≃
        Subtype (Presieve.Arrows.Compatible (toOpPresheaf X)
          (fun i ↦ (locAwayHom Rop.unop (f i)).op)) :=
      Equiv.subtypeEquivRight (isZariskiCompatible_iff_arrows X Rop.unop f)
    have hcomp : e ∘ zariskiRestrictMap X Rop.unop f =
        Presieve.Arrows.toCompatible (toOpPresheaf X) (fun i ↦ (locAwayHom Rop.unop (f i)).op) := by
      ext s i; rfl
    exact hcomp ▸ e.bijective.comp (hX Rop.unop n f hf)

theorem IsLocalZFunctor.of_iso {X Y : ZFunctor.{u}} (hX : IsLocalZFunctor X) (e : X ≅ Y) :
    IsLocalZFunctor Y := by
  rw [isLocalZFunctor_def, Presieve.isSheaf_coverage] at hX ⊢
  intro R S hS
  let eOp : toOpPresheaf X ≅ toOpPresheaf Y :=
    NatIso.ofComponents (fun A ↦ e.app A.unop.unop) fun φ ↦ e.hom.naturality φ.unop.unop
  exact Presieve.isSheafFor_iso eOp (hX S hS)

theorem isLocalZFunctor_iff_of_iso {X Y : ZFunctor.{u}} (e : X ≅ Y) :
    IsLocalZFunctor X ↔ IsLocalZFunctor Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- A $\mathbb{Z}$-functor `X` is *Zariski-separated* if sections over `R` are uniquely determined
by their restrictions along every unimodular localization cover `f : Fin n → R`. -/
def IsZariskiSeparated (X : ZFunctor.{u}) : Prop :=
  ∀ (R : CommRingCat.{u}) (n : ℕ) (f : Fin n → R), IsUnimodular f →
    ∀ u v : X.obj R, (∀ i : Fin n, X.map (locAwayHom R (f i)) u = X.map (locAwayHom R (f i)) v) →
      u = v

theorem isZariskiSeparated_def (X : ZFunctor.{u}) :
    IsZariskiSeparated X ↔
      ∀ (R : CommRingCat.{u}) (n : ℕ) (f : Fin n → R), IsUnimodular f →
        ∀ u v : X.obj R,
          (∀ i : Fin n, X.map (locAwayHom R (f i)) u = X.map (locAwayHom R (f i)) v) →
            u = v := Iff.rfl

theorem isZariskiSeparated_iff_presieve (X : ZFunctor.{u}) :
    IsZariskiSeparated X ↔
      ∀ (R : (CommRingCat.{u})ᵒᵖ) (S : Presieve R), S ∈ zariskiCoverage R →
        Presieve.IsSeparatedFor (toOpPresheaf X) S := by
  constructor
  · intro hX Rop S hS
    rcases hS with ⟨n, f, hf, rfl⟩
    intro x t₁ t₂ h₁ h₂
    refine hX Rop.unop n f hf t₁ t₂ fun i ↦ ?_
    exact (h₁ _ (Presieve.ofArrows.mk i)).trans (h₂ _ (Presieve.ofArrows.mk i)).symm
  · intro hX R n f hf u v huv
    refine (hX (op R) (zariskiCoverPresieve R f)
      (zariskiCoverPresieve_mem_zariskiCoverage R hf)).ext fun Y g hg ↦ ?_
    rcases hg with ⟨i⟩
    exact huv i

theorem IsLocalZFunctor.isZariskiSeparated {X : ZFunctor.{u}} (hX : IsLocalZFunctor X) :
    IsZariskiSeparated X := by
  rw [isLocalZFunctor_iff_bijective_restrict] at hX
  intro R n f hf u v huv
  exact (hX R n f hf).1 (Subtype.ext (funext huv))

/-! ## 4. Algebraic Gluing and Subcanonicity of the Zariski Coverage -/

private lemma away_eq_of_awayToAway_eq {R : Type u} [CommRing R] (a : R)
    {x y : Localization.Away a}
    (h : IsLocalization.Away.awayToAwayRight (P := Localization.Away (a * a)) a a x =
      IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a * a)) a a y) : x = y := by
  have hUnit : IsUnit (algebraMap R (Localization.Away a) (a * a)) := by
    rw [map_mul]
    exact (IsLocalization.Away.algebraMap_isUnit a).mul (IsLocalization.Away.algebraMap_isUnit a)
  let invHom : Localization.Away (a * a) →+* Localization.Away a :=
    IsLocalization.Away.lift (a * a) hUnit
  have hL : invHom.comp
      (IsLocalization.Away.awayToAwayRight (P := Localization.Away (a * a)) a a) =
      RingHom.id (Localization.Away a) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun r ↦ ?_)
    simp [invHom, IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.lift_eq]
  have hR : invHom.comp
      (IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a * a)) a a) =
      RingHom.id (Localization.Away a) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun r ↦ ?_)
    simp [invHom, IsLocalization.Away.awayToAwayLeft_eq, IsLocalization.Away.lift_eq]
  have hApp := congrArg invHom h
  simpa [RingHom.comp_apply] using
    (RingHom.congr_fun hL x).symm.trans (hApp.trans (RingHom.congr_fun hR y))

private lemma away_cast_eq_of_awayToAway_eq {R : Type u} [CommRing R] {a b : R} (hab : a = b)
    (x : Localization.Away a) (y : Localization.Away b)
    (h : IsLocalization.Away.awayToAwayRight (P := Localization.Away (a * b)) a b x =
      IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a * b)) b a y) :
    cast (congrArg (fun c : R ↦ Localization.Away c) hab) x = y := by
  subst hab
  exact away_eq_of_awayToAway_eq a h

/-- Algebraic gluing theorem for a unimodular vector `f : Fin n → R`: the canonical localization
map induces a bijection between `R` and families `(x_i) ∈ Π_i R[1/f_i]` agreeing on all pairwise
overlaps `R[1/(f_i f_j)]`. -/
noncomputable def zariskiRingGluingEquiv (R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (hf : IsUnimodular f) :
    (R : Type u) ≃
      { x : (i : Fin n) → Localization.Away (f i) //
        ∀ i j : Fin n, (locAwayToMulLeft R (f i) (f j)).hom (x i) =
          (locAwayToMulRight R (f i) (f j)).hom (x j) } := by
  refine Equiv.ofBijective
    (fun r ↦ ⟨fun i ↦ algebraMap R (Localization.Away (f i)) r, fun i j ↦ by
      have hL := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (locAwayHom_comp_locAwayToMulLeft R (f i) (f j))) r
      have hR := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (locAwayHom_comp_locAwayToMulRight R (f i) (f j))) r
      exact hL.trans hR.symm⟩)
    ⟨?_, ?_⟩
  · intro r₁ r₂ h
    apply Localization.algebraMap_injective_of_span_eq_top (Set.range f)
      ((isUnimodular_iff_span_eq_top f).mp hf)
    funext ⟨a, i, hi⟩
    subst hi
    exact congrFun (congrArg Subtype.val h) i
  · rintro ⟨x, hx⟩
    let y : (a : Set.range f) → Localization.Away a.1 := fun a ↦
      cast (congrArg (fun b : R ↦ Localization.Away b) a.2.choose_spec) (x a.2.choose)
    have hy : ∀ i : Fin n, y ⟨f i, ⟨i, rfl⟩⟩ = x i := fun i ↦
      away_cast_eq_of_awayToAway_eq
        (Exists.choose_spec (⟨i, rfl⟩ : f i ∈ Set.range f)) _ _ (hx _ i)
    have hyCompat : ∀ a b : Set.range f,
        IsLocalization.Away.awayToAwayRight (P := Localization.Away (a.1 * b.1)) a.1 b.1 (y a) =
          IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a.1 * b.1)) b.1 a.1
            (y b) := by
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      rw [hy i, hy j]
      exact hx i j
    obtain ⟨r, hr, _⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top (Set.range f)
      ((isUnimodular_iff_span_eq_top f).mp hf) y hyCompat
    refine ⟨r, Subtype.ext (funext fun i ↦ ?_)⟩
    simpa [hy i] using hr ⟨f i, ⟨i, rfl⟩⟩

@[simp]
theorem zariskiRingGluingEquiv_apply_coe (R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (hf : IsUnimodular f) (r : R) (i : Fin n) :
    (zariskiRingGluingEquiv R f hf r).1 i = algebraMap R (Localization.Away (f i)) r := by rfl

/-- First isomorphism in the subcanonicity proof: ring homomorphisms `A ⟶ R` correspond to
families of ring homomorphisms `φ_i : A ⟶ R[1/f_i]` agreeing on pairwise overlaps
`R[1/(f_i f_j)]`. -/
noncomputable def spObjHomOverlapEquiv (A R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (hf : IsUnimodular f) :
    (A ⟶ R) ≃
      { φ : (i : Fin n) → (A ⟶ locAwayCat R (f i)) //
        ∀ i j : Fin n, φ i ≫ locAwayToMulLeft R (f i) (f j) =
          φ j ≫ locAwayToMulRight R (f i) (f j) } where
  toFun ψ :=
    ⟨fun i ↦ ψ ≫ locAwayHom R (f i), fun i j ↦ by
      rw [Category.assoc, locAwayHom_comp_locAwayToMulLeft,
        Category.assoc, locAwayHom_comp_locAwayToMulRight]⟩
  invFun φ :=
    let e := zariskiRingGluingEquiv R f hf
    let g : A → R := fun a ↦ e.symm ⟨fun i ↦ (φ.1 i).hom a, fun i j ↦ by
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (φ.2 i j)) a⟩
    have hg : ∀ (a : A) (i : Fin n),
        algebraMap R (Localization.Away (f i)) (g a) = (φ.1 i).hom a := fun a i ↦ by
      have hSpec := e.apply_symm_apply ⟨fun j ↦ (φ.1 j).hom a, fun j k ↦
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom (φ.2 j k)) a⟩
      exact congrFun (congrArg Subtype.val hSpec) i
    CommRingCat.ofHom
      { toFun := g
        map_one' := e.injective <| Subtype.ext <| funext fun i ↦ by
          simp [e, hg 1 i]
        map_mul' := fun a b ↦ e.injective <| Subtype.ext <| funext fun i ↦ by
          simp [e, hg (a * b) i, hg a i, hg b i]
        map_zero' := e.injective <| Subtype.ext <| funext fun i ↦ by
          simp [e, hg 0 i]
        map_add' := fun a b ↦ e.injective <| Subtype.ext <| funext fun i ↦ by
          simp [e, hg (a + b) i, hg a i, hg b i] }
  left_inv ψ := by
    apply CommRingCat.hom_ext
    ext a
    apply (zariskiRingGluingEquiv R f hf).injective
    apply Subtype.ext
    funext i
    have hSpec := (zariskiRingGluingEquiv R f hf).apply_symm_apply
      ⟨fun j ↦ (ψ ≫ locAwayHom R (f j)).hom a, fun j k ↦ by
        have h := congrArg CommRingCat.Hom.hom
          (show (ψ ≫ locAwayHom R (f j)) ≫ locAwayToMulLeft R (f j) (f k) =
            (ψ ≫ locAwayHom R (f k)) ≫ locAwayToMulRight R (f j) (f k) by
            rw [Category.assoc, locAwayHom_comp_locAwayToMulLeft,
              Category.assoc, locAwayHom_comp_locAwayToMulRight])
        exact RingHom.congr_fun h a⟩
    exact congrFun (congrArg Subtype.val hSpec) i
  right_inv φ := by
    apply Subtype.ext
    funext i
    apply CommRingCat.hom_ext
    ext a
    have hSpec := (zariskiRingGluingEquiv R f hf).apply_symm_apply
      ⟨fun j ↦ (φ.1 j).hom a, fun j k ↦
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom (φ.2 j k)) a⟩
    exact congrFun (congrArg Subtype.val hSpec) i

@[simp]
theorem spObjHomOverlapEquiv_apply_coe (A R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (hf : IsUnimodular f) (ψ : A ⟶ R) (i : Fin n) :
    (spObjHomOverlapEquiv A R f hf ψ).1 i = ψ ≫ locAwayHom R (f i) := by rfl

/-- Second isomorphism in the subcanonicity proof: for `spObj A`, overlap agreement on the
canonical double localizations `R[1/(f_i f_j)]` is equivalent to full Zariski compatibility. -/
noncomputable def spObjOverlapCompatibleEquiv (A R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R) :
    { φ : (i : Fin n) → (A ⟶ locAwayCat R (f i)) //
        ∀ i j : Fin n, φ i ≫ locAwayToMulLeft R (f i) (f j) =
          φ j ≫ locAwayToMulRight R (f i) (f j) } ≃
      { φ : (i : Fin n) → (spObj A).obj (locAwayCat R (f i)) //
        IsZariskiCompatible (spObj A) R f φ } :=
  Equiv.subtypeEquivRight fun φ ↦ by
    constructor
    · intro hφ i j B gi gj hComm
      let ψ : R ⟶ B := locAwayHom R (f i) ≫ gi
      have hUnitI : IsUnit (ψ.hom (f i)) := by
        change IsUnit (gi.hom (algebraMap R (Localization.Away (f i)) (f i)))
        exact (IsLocalization.Away.algebraMap_isUnit (f i)).map gi.hom
      have hUnitJ : IsUnit (ψ.hom (f j)) := by
        have hEq : ψ.hom (f j) = gj.hom (algebraMap R (Localization.Away (f j)) (f j)) :=
          RingHom.congr_fun (congrArg CommRingCat.Hom.hom hComm) (f j)
        rw [hEq]
        exact (IsLocalization.Away.algebraMap_isUnit (f j)).map gj.hom
      have hUnitIJ : IsUnit (ψ.hom (f i * f j)) := by
        rw [map_mul]
        exact hUnitI.mul hUnitJ
      let liftIJ : locAwayCat R (f i * f j) ⟶ B :=
        CommRingCat.ofHom (IsLocalization.Away.lift (f i * f j) hUnitIJ)
      have hLiftI : locAwayToMulLeft R (f i) (f j) ≫ liftIJ = gi := by
        apply CommRingCat.hom_ext
        refine IsLocalization.ringHom_ext (Submonoid.powers (f i)) (RingHom.ext fun r ↦ ?_)
        have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (locAwayHom_comp_locAwayToMulLeft R (f i) (f j))) r
        change liftIJ.hom ((locAwayToMulLeft R (f i) (f j)).hom
          (algebraMap R (Localization.Away (f i)) r)) = gi.hom (algebraMap R _ r)
        rw [show (locAwayToMulLeft R (f i) (f j)).hom (algebraMap R (Localization.Away (f i)) r) =
            algebraMap R (Localization.Away (f i * f j)) r from h1]
        exact IsLocalization.Away.lift_eq (f i * f j) hUnitIJ r
      have hLiftJ : locAwayToMulRight R (f i) (f j) ≫ liftIJ = gj := by
        apply CommRingCat.hom_ext
        refine IsLocalization.ringHom_ext (Submonoid.powers (f j)) (RingHom.ext fun r ↦ ?_)
        have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (locAwayHom_comp_locAwayToMulRight R (f i) (f j))) r
        change liftIJ.hom ((locAwayToMulRight R (f i) (f j)).hom
          (algebraMap R (Localization.Away (f j)) r)) = gj.hom (algebraMap R _ r)
        rw [show (locAwayToMulRight R (f i) (f j)).hom (algebraMap R (Localization.Away (f j)) r) =
            algebraMap R (Localization.Away (f i * f j)) r from h1]
        exact (IsLocalization.Away.lift_eq (f i * f j) hUnitIJ r).trans
          (RingHom.congr_fun (congrArg CommRingCat.Hom.hom hComm) r)
      change φ i ≫ gi = φ j ≫ gj
      rw [← hLiftI, ← hLiftJ, ← Category.assoc, ← Category.assoc, hφ i j]
    · intro hφ i j
      exact hφ i j (locAwayCat R (f i * f j))
        (locAwayToMulLeft R (f i) (f j)) (locAwayToMulRight R (f i) (f j))
        (by rw [locAwayHom_comp_locAwayToMulLeft, locAwayHom_comp_locAwayToMulRight])

@[simp]
theorem spObjOverlapCompatibleEquiv_apply_coe (A R : CommRingCat.{u}) {n : ℕ} (f : Fin n → R)
    (φ : { φ : (i : Fin n) → (A ⟶ locAwayCat R (f i)) //
      ∀ i j : Fin n, φ i ≫ locAwayToMulLeft R (f i) (f j) =
        φ j ≫ locAwayToMulRight R (f i) (f j) }) (i : Fin n) :
    (spObjOverlapCompatibleEquiv A R f φ).1 i = φ.1 i := by rfl

/-- Every representable $\mathbb{Z}$-functor $\mathsf{Sp}(A)$ is local (a Zariski sheaf). -/
theorem isLocalZFunctor_spObj (A : CommRingCat.{u}) : IsLocalZFunctor (spObj A) := by
  rw [isLocalZFunctor_iff_bijective_restrict]
  intro R n f hf
  have hEq : zariskiRestrictMap (spObj A) R f =
      (spObjHomOverlapEquiv A R f hf).trans (spObjOverlapCompatibleEquiv A R f) := by
    ext ψ i
    simp [zariskiRestrictMap_coe, spObjHomOverlapEquiv_apply_coe,
      spObjOverlapCompatibleEquiv_apply_coe]
  rw [hEq]
  exact ((spObjHomOverlapEquiv A R f hf).trans (spObjOverlapCompatibleEquiv A R f)).bijective

/-- Every affine $\mathbb{Z}$-functor is local. -/
theorem isLocalZFunctor_of_isAffine {X : ZFunctor.{u}} (hX : IsAffineZFunctor X) :
    IsLocalZFunctor X := by
  rw [isAffineZFunctor_def] at hX
  rcases hX with ⟨A, ⟨e⟩⟩
  exact (isLocalZFunctor_spObj A).of_iso e.symm

/-- The Zariski coverage on `(CommRingCat.{u})ᵒᵖ` is subcanonical: every representable presheaf
`yoneda.obj (op A)` is a Zariski sheaf. -/
theorem zariskiCoverage_subcanonical :
    zariskiCoverage.{u}.toGrothendieck.Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun Aop ↦ ?_
  rw [Presieve.isSheaf_coverage]
  intro R S hS
  have hSp : Presieve.IsSheaf zariskiCoverage.toGrothendieck (toOpPresheaf (spObj Aop.unop)) :=
    isLocalZFunctor_spObj Aop.unop
  rw [Presieve.isSheaf_coverage] at hSp
  exact Presieve.isSheafFor_iso (toOpPresheafSpObjIsoYoneda Aop.unop) (hSp S hS)

end Papers.arxiv_2403_13088
