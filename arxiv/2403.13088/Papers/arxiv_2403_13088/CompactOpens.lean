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

public import PaperLib.RingTheory.Spectrum.ZariskiLattice
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.Category.BddDistLat
public import Papers.arxiv_2403_13088.ZariskiCoverage
import Mathlib.RingTheory.Localization.Ideal

/-!
# Compact Opens, the Internal Zariski Lattice, and qcqs-Schemes

This module formalizes Section 5 of Max Zeuner and Matthias Hutzler,
*The Functor of Points Approach to Schemes in Cubical Agda* (`arXiv:2403.13088v1`),
proved under standard Lean axioms:

1. **Affine compact open subfunctors**:
   `affineCompactOpenSubfunctor A I`, radical invariance (`ideal_map_eq_top_iff_of_radical_eq`,
   `affineCompactOpenIsoOfRadicalEq`), the converse radical-equality characterization
   (`radical_eq_of_ideal_map_eq_top_iff`), and equivalence with the Zariski lattice criterion
   `Ring.ZariskiLattice.map φ.hom (ofFin f) = ⊤`.
2. **Internal Zariski lattice functor $\mathcal{L}$ and compact opens**:
   `zarLatFunctor : ZFunctor.{u}`, `CompactOpen X`, `CompactOpen.realization`
   ($\llbracket U \rrbracket^{\mathrm{co}}$), `CompactOpen.incl`, `CompactOpen.IsAffine`, and the
   classifying pullback squares (`isPullback_realization`, `isPullback_affineCompactOpen`).
3. **Distributive lattice of compact opens**:
   Pointwise `DistribLattice` and `BoundedOrder` on `CompactOpen X`, precomposition
   `CompactOpen.precomp`, and the contravariant functor
   `compactOpenFunctor : ZFunctor.{u} ⥤ (BddDistLat.{u + 1})ᵒᵖ`.
4. **Affine covers and qcqs-schemes**:
   `AffineCover X`, `HasAffineCover X`, `IsQcqsScheme X`, the full subcategory
   `QcqsScheme.{u}` of `ZFunctor.{u}`, and `isQcqsScheme_spObj` / `isQcqsScheme_of_isAffine`.

## Main declarations

* `affineCompactOpenSubfunctor`, `affineCompactOpenIncl`, `ideal_map_eq_top_iff_of_radical_eq`,
  `radical_eq_of_ideal_map_eq_top_iff`, `ideal_map_span_range_eq_top_iff_zarLat`.
* `zarLatFunctor`, `terminalZFunctor`, `toTerminalZFunctor`, `topSectionZarLat`.
* `CompactOpen`, `CompactOpen.app`, `CompactOpen.realization`, `CompactOpen.incl`,
  `CompactOpen.IsAffine`, `CompactOpen.isPullback_realization`,
  `CompactOpen.isPullback_affineCompactOpen`.
* `CompactOpen.instDistribLattice`, `CompactOpen.instBoundedOrder`, `CompactOpen.precomp`,
  `compactOpenFunctor`.
* `AffineCover`, `HasAffineCover`, `IsQcqsScheme`, `QcqsScheme`, `isQcqsScheme_spObj`,
  `isQcqsScheme_of_isAffine`.

## Source correspondence

* `\label{def: ZarLatFun}`: `zarLatFunctor`.
* `\label{def: CompOpens}`: `CompactOpen`, `CompactOpen.realization`, `CompactOpen.IsAffine`.
* `\label{def: compOpenDistLat}`: `CompactOpen.instDistribLattice`, `CompactOpen.instBoundedOrder`,
  `CompactOpen.precomp`, `compactOpenFunctor`.
* `\label{def: qcqsScheme}`: `IsQcqsScheme`, `QcqsScheme`.
* `\label{prop: affineIsQcqsScheme}`: `isQcqsScheme_spObj`, `isQcqsScheme_of_isAffine`.
* `\label{rem: affineCover}`: `AffineCover`, `HasAffineCover`, `hasAffineCover_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13088

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-! ## 1. Affine Compact Open Subfunctors and Radical Invariance -/

/-- The affine open subfunctor $\mathsf{Sp}(A)_I \hookrightarrow \mathsf{Sp}(A)$ associated to an
ideal $I \subseteq A$, whose $B$-valued points are ring homomorphisms $\varphi : A \to B$ such
that $\varphi(I) B = B$. -/
@[expose]
def affineCompactOpenSubfunctor (A : CommRingCat.{u}) (I : Ideal A) : ZFunctor.{u} where
  obj B := { φ : A ⟶ B // I.map φ.hom = ⊤ }
  map {B C} ψ := ↾fun φ ↦
    ⟨φ.1 ≫ ψ, by
      change Ideal.map (ψ.hom.comp φ.1.hom) I = ⊤
      rw [← Ideal.map_map, φ.2, Ideal.map_top]⟩

theorem affineCompactOpenSubfunctor_obj (A : CommRingCat.{u}) (I : Ideal A)
    (B : CommRingCat.{u}) :
    (affineCompactOpenSubfunctor A I).obj B = { φ : A ⟶ B // I.map φ.hom = ⊤ } := rfl

@[simp]
theorem affineCompactOpenSubfunctor_map_coe (A : CommRingCat.{u}) (I : Ideal A)
    {B C : CommRingCat.{u}} (ψ : B ⟶ C) (φ : (affineCompactOpenSubfunctor A I).obj B) :
    ((affineCompactOpenSubfunctor A I).map ψ φ).1 = φ.1 ≫ ψ := rfl

/-- Canonical inclusion monomorphism $\mathsf{Sp}(A)_I \hookrightarrow \mathsf{Sp}(A)$. -/
def affineCompactOpenIncl (A : CommRingCat.{u}) (I : Ideal A) :
    affineCompactOpenSubfunctor A I ⟶ spObj A where
  app _ := ↾Subtype.val

theorem affineCompactOpenIncl_app (A : CommRingCat.{u}) (I : Ideal A) (B : CommRingCat.{u})
    (φ : (affineCompactOpenSubfunctor A I).obj B) :
    (affineCompactOpenIncl A I).app B φ = φ.1 := by rfl

/-- If two ideals $I, J \subseteq A$ have the same radical, then for every ring homomorphism
$\varphi : A \to B$ one has $\varphi^* I = B \iff \varphi^* J = B$. -/
theorem ideal_map_eq_top_iff_of_radical_eq {A B : CommRingCat.{u}} {I J : Ideal A}
    (h : I.radical = J.radical) (φ : A ⟶ B) : I.map φ.hom = ⊤ ↔ J.map φ.hom = ⊤ := by
  have hle : ∀ {K L : Ideal A}, K.radical ≤ L.radical → K.map φ.hom = ⊤ → L.map φ.hom = ⊤ := by
    intro K L hKL hK
    have hrad : (K.map φ.hom).radical ≤ (L.map φ.hom).radical := by
      have hsub : K ≤ (L.map φ.hom).radical.comap φ.hom := by
        intro a ha
        have haL : a ∈ L.radical := hKL (Ideal.le_radical ha)
        obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp haL
        exact Ideal.mem_radical_iff.mpr ⟨k, by
          rw [← map_pow]
          exact Ideal.mem_map_of_mem φ.hom hk⟩
      have hmap : K.map φ.hom ≤ (L.map φ.hom).radical := Ideal.map_le_iff_le_comap.mpr hsub
      exact (Ideal.radical_mono hmap).trans_eq (Ideal.radical_idem _)
    rw [hK, Ideal.radical_top] at hrad
    have h1 : (1 : B) ∈ (L.map φ.hom).radical := hrad Submodule.mem_top
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp h1
    rw [one_pow] at hk
    exact (Ideal.eq_top_iff_one _).mpr hk
  exact ⟨hle h.le, hle h.ge⟩

/-- Converse radical invariance: if $\varphi^* I = B \iff \varphi^* J = B$ for every ring
homomorphism $\varphi : A \to B$, then $\sqrt{I} = \sqrt{J}$. -/
theorem radical_eq_of_ideal_map_eq_top_iff {A : CommRingCat.{u}} {I J : Ideal A}
    (h : ∀ (B : CommRingCat.{u}) (φ : A ⟶ B), I.map φ.hom = ⊤ ↔ J.map φ.hom = ⊤) :
    I.radical = J.radical := by
  have hle : ∀ {K L : Ideal A},
      (∀ (B : CommRingCat.{u}) (φ : A ⟶ B), K.map φ.hom = ⊤ → L.map φ.hom = ⊤) →
        K.radical ≤ L.radical := by
    intro K L hKL
    refine (Ideal.radical_mono fun a ha ↦ ?_).trans_eq (Ideal.radical_idem _)
    have hKtop : K.map (locAwayHom A a).hom = ⊤ := by
      rw [Ideal.eq_top_iff_one, locAwayHom_hom]
      have haMem : algebraMap A (Localization.Away a) a ∈
          Ideal.map (algebraMap A (Localization.Away a)) K :=
        Ideal.mem_map_of_mem (algebraMap A (Localization.Away a)) ha
      exact Ideal.eq_top_of_isUnit_mem _ haMem (IsLocalization.Away.algebraMap_isUnit a) ▸
        Submodule.mem_top
    have hLtop : L.map (locAwayHom A a).hom = ⊤ := hKL (locAwayCat A a) (locAwayHom A a) hKtop
    have h1 : (1 : Localization.Away a) ∈ Ideal.map (algebraMap A (Localization.Away a)) L := by
      rw [← locAwayHom_hom, hLtop]; exact Submodule.mem_top
    obtain ⟨⟨⟨l, hl⟩, ⟨s, m, hm⟩⟩, hEq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers a) (Localization.Away a)).mp h1
    dsimp only at hEq hm
    rw [one_mul] at hEq
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq a hEq
    refine Ideal.mem_radical_iff.mpr ⟨k + m, ?_⟩
    rw [pow_add, hm, hk]
    exact L.mul_mem_left (a ^ k) hl
  exact le_antisymm (hle fun B φ ↦ (h B φ).mp) (hle fun B φ ↦ (h B φ).mpr)

/-- Ideals with equal radicals define naturally isomorphic affine compact open subfunctors. -/
def affineCompactOpenIsoOfRadicalEq {A : CommRingCat.{u}} {I J : Ideal A}
    (h : I.radical = J.radical) :
    affineCompactOpenSubfunctor A I ≅ affineCompactOpenSubfunctor A J where
  hom := { app B := ↾fun φ ↦ ⟨φ.1, (ideal_map_eq_top_iff_of_radical_eq h φ.1).mp φ.2⟩ }
  inv := { app B := ↾fun φ ↦ ⟨φ.1, (ideal_map_eq_top_iff_of_radical_eq h φ.1).mpr φ.2⟩ }

/-- For a finitely generated ideal $I = \langle f_1, \dots, f_n \rangle \subseteq A$,
$\varphi^* I = B$ holds if and only if $\mathcal{L}(\varphi)(D(f_1, \dots, f_n)) = \top$ in
$\mathcal{L}(B)$. -/
theorem ideal_map_span_range_eq_top_iff_zarLat {A B : CommRingCat.{u}} {n : ℕ}
    (f : Fin n → A) (φ : A ⟶ B) :
    (Ideal.span (Set.range f)).map φ.hom = ⊤ ↔
      Ring.ZariskiLattice.map φ.hom (Ring.ZariskiLattice.ofFin f) = ⊤ := by
  rw [Ideal.map_span, ← Set.range_comp, Ideal.eq_top_iff_one,
    Ring.ZariskiLattice.map_ofFin, Ring.ZariskiLattice.ofFin_eq_finset_sup_basic,
    Ring.ZariskiLattice.univ_sup_basic_eq_top_iff]

/-! ## 2. The Internal Zariski Lattice $\mathcal{L}$ and Compact Opens -/

/-- The internal Zariski lattice $\mathbb{Z}$-functor $\mathcal{L} : \mathbb{Z}\mathsf{Functor}_u$
sending a commutative ring $R$ to the underlying set of `Ring.ZariskiLattice R` and a ring
morphism $\varphi : A \to B$ to the induced map `Ring.ZariskiLattice.map φ.hom`. -/
@[expose]
def zarLatFunctor : ZFunctor.{u} where
  obj R := Ring.ZariskiLattice R
  map φ := ↾(Ring.ZariskiLattice.map φ.hom)
  map_id R := by
    apply TypeCat.Hom.ext; ext u
    exact DFunLike.congr_fun Ring.ZariskiLattice.map_id u
  map_comp φ ψ := by
    apply TypeCat.Hom.ext; ext u
    exact (Ring.ZariskiLattice.map_comp_apply ψ.hom φ.hom u).symm

theorem zarLatFunctor_obj (R : CommRingCat.{u}) :
    zarLatFunctor.obj R = Ring.ZariskiLattice R := rfl

@[simp]
theorem zarLatFunctor_map_apply {R S : CommRingCat.{u}} (φ : R ⟶ S) (u : Ring.ZariskiLattice R) :
    zarLatFunctor.map φ u = Ring.ZariskiLattice.map φ.hom u := rfl

/-- The terminal $\mathbb{Z}$-functor $\mathbf{1}$, mapping every ring to `PUnit.{u + 1}`. -/
@[expose]
def terminalZFunctor : ZFunctor.{u} where
  obj _ := PUnit.{u + 1}
  map _ := ↾id

/-- The unique morphism $X \to \mathbf{1}$ into the terminal $\mathbb{Z}$-functor. -/
def toTerminalZFunctor (X : ZFunctor.{u}) : X ⟶ terminalZFunctor.{u} where
  app _ := ↾fun _ ↦ PUnit.unit

/-- The constant natural transformation $D(1) : \mathbf{1} \Rightarrow \mathcal{L}$ selecting
the top element $\top = D(1)$ in every Zariski lattice. -/
def topSectionZarLat : terminalZFunctor.{u} ⟶ zarLatFunctor.{u} where
  app _ := ↾fun _ ↦ (⊤ : Ring.ZariskiLattice _)
  naturality _ _ φ := by
    apply TypeCat.Hom.ext; ext _
    exact (map_top (Ring.ZariskiLattice.map φ.hom)).symm

@[simp]
theorem topSectionZarLat_app (R : CommRingCat.{u}) (p : PUnit.{u + 1}) :
    topSectionZarLat.app R p = (⊤ : Ring.ZariskiLattice R) := by rfl

/-- A *compact open* of a $\mathbb{Z}$-functor $X$ is a natural transformation
$U : X \Rightarrow \mathcal{L}$ into the internal Zariski lattice. -/
structure CompactOpen (X : ZFunctor.{u}) : Type (u + 1) where
  /-- The underlying natural transformation $X \Rightarrow \mathcal{L}$. -/
  toNatTrans : X ⟶ zarLatFunctor.{u}

namespace CompactOpen

/-- Evaluate a compact open $U$ of $X$ at a ring `R` and point `x : X.obj R`. -/
@[expose]
def app {X : ZFunctor.{u}} (U : CompactOpen X) (R : CommRingCat.{u}) (x : X.obj R) :
    Ring.ZariskiLattice R :=
  U.toNatTrans.app R x

@[simp]
theorem mk_app {X : ZFunctor.{u}} (η : X ⟶ zarLatFunctor.{u}) (R : CommRingCat.{u})
    (x : X.obj R) : (CompactOpen.mk η).app R x = η.app R x := rfl

@[ext]
theorem ext {X : ZFunctor.{u}} {U V : CompactOpen X}
    (h : ∀ (R : CommRingCat.{u}) (x : X.obj R), U.app R x = V.app R x) : U = V := by
  cases U; cases V; congr 1; ext R x; exact h R x

/-- Type equivalence between `CompactOpen X` and natural transformations `X ⟶ zarLatFunctor`. -/
def equivNatTrans (X : ZFunctor.{u}) : CompactOpen X ≃ (X ⟶ zarLatFunctor.{u}) where
  toFun := toNatTrans
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivNatTrans_apply {X : ZFunctor.{u}} (U : CompactOpen X) :
    equivNatTrans X U = U.toNatTrans := by rfl

@[simp]
theorem equivNatTrans_symm_apply {X : ZFunctor.{u}} (η : X ⟶ zarLatFunctor.{u}) :
    (equivNatTrans X).symm η = ⟨η⟩ := by rfl

@[simp]
theorem app_naturality {X : ZFunctor.{u}} (U : CompactOpen X) {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (x : X.obj R) :
    U.app S (X.map φ x) = Ring.ZariskiLattice.map φ.hom (U.app R x) :=
  U.toNatTrans.naturality_apply φ x

/-- The realization $\llbracket U \rrbracket^{\mathrm{co}} : \mathbb{Z}\mathsf{Functor}_u$ of a
compact open $U$ of $X$, given on a ring $R$ by $\{x \in X(R) \mid U_R(x) = D(1)\}$. -/
@[expose]
def realization {X : ZFunctor.{u}} (U : CompactOpen X) : ZFunctor.{u} where
  obj R := { x : X.obj R // U.app R x = ⊤ }
  map {R S} φ := ↾fun x ↦
    ⟨X.map φ x.1, by rw [U.app_naturality φ x.1, x.2, map_top]⟩

theorem realization_obj {X : ZFunctor.{u}} (U : CompactOpen X) (R : CommRingCat.{u}) :
    U.realization.obj R = { x : X.obj R // U.app R x = ⊤ } := rfl

@[simp]
theorem realization_map_coe {X : ZFunctor.{u}} (U : CompactOpen X) {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (x : U.realization.obj R) :
    (U.realization.map φ x).1 = X.map φ x.1 := rfl

/-- Canonical inclusion morphism $\llbracket U \rrbracket^{\mathrm{co}} \hookrightarrow X$. -/
def incl {X : ZFunctor.{u}} (U : CompactOpen X) : U.realization ⟶ X where
  app _ := ↾Subtype.val

@[simp]
theorem incl_app {X : ZFunctor.{u}} (U : CompactOpen X) (R : CommRingCat.{u})
    (x : U.realization.obj R) : U.incl.app R x = x.1 := by rfl

/-- The canonical inclusion $\llbracket U \rrbracket^{\mathrm{co}} \hookrightarrow X$ is a
monomorphism of $\mathbb{Z}$-functors. -/
instance instMonoIncl {X : ZFunctor.{u}} (U : CompactOpen X) : Mono U.incl where
  right_cancellation {Z} f g h := by
    ext R z
    apply Subtype.ext
    have hApp := congrFun (congrArg (fun η : Z ⟶ X ↦ ⇑(η.app R)) h) z
    exact hApp

/-- A compact open $U$ of $X$ is *affine* if its realization $\llbracket U \rrbracket^{\mathrm{co}}$
is an affine $\mathbb{Z}$-functor. -/
def IsAffine {X : ZFunctor.{u}} (U : CompactOpen X) : Prop :=
  IsAffineZFunctor U.realization

theorem isAffine_def {X : ZFunctor.{u}} (U : CompactOpen X) :
    U.IsAffine ↔ IsAffineZFunctor U.realization := Iff.rfl

/-- Classifying pullback square: the realization $\llbracket U \rrbracket^{\mathrm{co}}$ is the
categorical pullback of $D(1) : \mathbf{1} \to \mathcal{L}$ along $U : X \to \mathcal{L}$. -/
theorem isPullback_realization {X : ZFunctor.{u}} (U : CompactOpen X) :
    IsPullback U.incl (toTerminalZFunctor U.realization) U.toNatTrans topSectionZarLat := by
  have hw : U.incl ≫ U.toNatTrans = toTerminalZFunctor U.realization ≫ topSectionZarLat := by
    ext R x
    exact x.2
  refine IsPullback.of_isLimit (c := PullbackCone.mk U.incl (toTerminalZFunctor U.realization) hw)
    (PullbackCone.IsLimit.mk hw
      (fun s ↦
        { app R := ↾fun y ↦
            ⟨s.fst.app R y, by
              have hEq := congrFun (congrArg (fun η : s.pt ⟶ zarLatFunctor ↦ ⇑(η.app R))
                s.condition) y
              exact hEq⟩
          naturality R S φ := by
            apply TypeCat.Hom.ext; ext y; apply Subtype.ext
            exact s.fst.naturality_apply φ y })
      (fun s ↦ by ext R y; rfl)
      (fun s ↦ by ext R y; rfl)
      (fun s m hm _ ↦ by
        ext R y; apply Subtype.ext
        exact congrFun (congrArg (fun η : s.pt ⟶ X ↦ ⇑(η.app R)) hm) y))

/-- Pullback of a compact open along an $R$-valued point: if $U_R(x) = D(f_1, \dots, f_n)$, then
the affine compact open subfunctor $\mathsf{Sp}(R)_{\langle f_1, \dots, f_n \rangle}$ fits into a
pullback square against $U.\mathrm{incl}$ along the Yoneda morphism
$\phi_x : \mathsf{Sp}(R) \to X$. -/
theorem isPullback_affineCompactOpen {X : ZFunctor.{u}} (U : CompactOpen X)
    (R : CommRingCat.{u}) (x : X.obj R) {n : ℕ} (f : Fin n → R)
    (hf : U.app R x = Ring.ZariskiLattice.ofFin f) :
    let I : Ideal R := Ideal.span (Set.range f)
    let topMap : affineCompactOpenSubfunctor R I ⟶ U.realization :=
      { app A := ↾fun φ ↦
          ⟨X.map φ.1 x, by
            rw [U.app_naturality φ.1 x, hf, ← ideal_map_span_range_eq_top_iff_zarLat f φ.1]
            exact φ.2⟩
        naturality A B ψ := by
          apply TypeCat.Hom.ext; ext φ; apply Subtype.ext
          exact (Functor.map_comp X φ.1 ψ ▸ rfl :
            X.map (φ.1 ≫ ψ) x = X.map ψ (X.map φ.1 x)) }
    IsPullback (affineCompactOpenIncl R I) topMap ((spYonedaEquiv R X).symm x) U.incl := by
  intro I topMap
  have hw : affineCompactOpenIncl R I ≫ (spYonedaEquiv R X).symm x = topMap ≫ U.incl := by
    ext A φ
    change ((spYonedaEquiv R X).symm x).app A ((affineCompactOpenIncl R I).app A φ) =
      U.incl.app A (topMap.app A φ)
    rw [affineCompactOpenIncl_app, spYonedaEquiv_symm_apply_app, CompactOpen.incl_app]
    rfl
  refine IsPullback.of_isLimit (c := PullbackCone.mk (affineCompactOpenIncl R I) topMap hw)
    (PullbackCone.IsLimit.mk hw
      (fun s ↦
        { app A := ↾fun y ↦
            ⟨s.fst.app A y, by
              rw [ideal_map_span_range_eq_top_iff_zarLat f (s.fst.app A y), ← hf,
                ← U.app_naturality (s.fst.app A y) x]
              have hEq := congrFun (congrArg (fun η : s.pt ⟶ X ↦ ⇑(η.app A)) s.condition) y
              change ((spYonedaEquiv R X).symm x).app A (s.fst.app A y) =
                U.incl.app A (s.snd.app A y) at hEq
              rw [spYonedaEquiv_symm_apply_app, CompactOpen.incl_app] at hEq
              rw [hEq]
              exact (s.snd.app A y).2⟩
          naturality A B ψ := by
            apply TypeCat.Hom.ext; ext y; apply Subtype.ext
            exact s.fst.naturality_apply ψ y })
      (fun s ↦ by ext A y; rfl)
      (fun s ↦ by
        ext A y; apply Subtype.ext
        have hEq := congrFun (congrArg (fun η : s.pt ⟶ X ↦ ⇑(η.app A)) s.condition) y
        change ((spYonedaEquiv R X).symm x).app A (s.fst.app A y) =
          U.incl.app A (s.snd.app A y) at hEq
        rw [spYonedaEquiv_symm_apply_app, CompactOpen.incl_app] at hEq
        exact hEq)
      (fun s m hm _ ↦ by
        ext A y; apply Subtype.ext
        exact congrFun (congrArg (fun η : s.pt ⟶ spObj R ↦ ⇑(η.app A)) hm) y))

/-! ## 3. Distributive Lattice Structure on `CompactOpen X` and `compactOpenFunctor` -/

/-- Pointwise distributive lattice structure on `CompactOpen X`, induced by
`Ring.ZariskiLattice`. -/
instance instDistribLattice (X : ZFunctor.{u}) : DistribLattice (CompactOpen X) where
  le U V := ∀ (R : CommRingCat.{u}) (x : X.obj R), U.app R x ≤ V.app R x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ R x := (h₁ R x).trans (h₂ R x)
  le_antisymm _ _ h₁ h₂ := ext fun R x ↦ le_antisymm (h₁ R x) (h₂ R x)
  sup U V :=
    ⟨{ app R := ↾fun x ↦ (U.app R x ⊔ V.app R x : Ring.ZariskiLattice R)
       naturality _ _ φ := by
         apply TypeCat.Hom.ext; ext x
         change U.app _ (X.map φ x) ⊔ V.app _ (X.map φ x) =
           Ring.ZariskiLattice.map φ.hom (U.app _ x ⊔ V.app _ x)
         rw [U.app_naturality, V.app_naturality, map_sup] }⟩
  inf U V :=
    ⟨{ app R := ↾fun x ↦ (U.app R x ⊓ V.app R x : Ring.ZariskiLattice R)
       naturality _ _ φ := by
         apply TypeCat.Hom.ext; ext x
         change U.app _ (X.map φ x) ⊓ V.app _ (X.map φ x) =
           Ring.ZariskiLattice.map φ.hom (U.app _ x ⊓ V.app _ x)
         rw [U.app_naturality, V.app_naturality, map_inf] }⟩
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ R x := sup_le (h₁ R x) (h₂ R x)
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ R x := le_inf (h₁ R x) (h₂ R x)
  le_sup_inf _ _ _ _ _ := le_sup_inf

/-- Pointwise bounded order on `CompactOpen X` with constant $\top = D(1)$ and $\bot = D(0)$. -/
instance instBoundedOrder (X : ZFunctor.{u}) : BoundedOrder (CompactOpen X) where
  top :=
    ⟨{ app R := ↾fun _ ↦ (⊤ : Ring.ZariskiLattice R)
       naturality _ _ φ := by
         apply TypeCat.Hom.ext; ext _
         exact (map_top (Ring.ZariskiLattice.map φ.hom)).symm }⟩
  bot :=
    ⟨{ app R := ↾fun _ ↦ (⊥ : Ring.ZariskiLattice R)
       naturality _ _ φ := by
         apply TypeCat.Hom.ext; ext _
         exact (map_bot (Ring.ZariskiLattice.map φ.hom)).symm }⟩
  le_top _ _ _ := le_top
  bot_le _ _ _ := bot_le

theorem le_iff {X : ZFunctor.{u}} {U V : CompactOpen X} :
    U ≤ V ↔ ∀ (R : CommRingCat.{u}) (x : X.obj R), U.app R x ≤ V.app R x := Iff.rfl

@[simp]
theorem top_app {X : ZFunctor.{u}} (R : CommRingCat.{u}) (x : X.obj R) :
    (⊤ : CompactOpen X).app R x = ⊤ := rfl

@[simp]
theorem bot_app {X : ZFunctor.{u}} (R : CommRingCat.{u}) (x : X.obj R) :
    (⊥ : CompactOpen X).app R x = ⊥ := rfl

@[simp]
theorem sup_app {X : ZFunctor.{u}} (U V : CompactOpen X) (R : CommRingCat.{u}) (x : X.obj R) :
    (U ⊔ V).app R x = U.app R x ⊔ V.app R x := rfl

@[simp]
theorem inf_app {X : ZFunctor.{u}} (U V : CompactOpen X) (R : CommRingCat.{u}) (x : X.obj R) :
    (U ⊓ V).app R x = U.app R x ⊓ V.app R x := rfl

@[simp]
theorem finset_sup_app {X : ZFunctor.{u}} {ι : Type*} (s : Finset ι) (U : ι → CompactOpen X)
    (R : CommRingCat.{u}) (x : X.obj R) :
    (s.sup U).app R x = s.sup (fun i ↦ (U i).app R x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [Finset.sup_insert, ih]

/-- Precomposition of compact opens along a morphism $f : X \to Y$ of $\mathbb{Z}$-functors,
yielding a bounded lattice homomorphism $\mathsf{CompOpen}(Y) \to \mathsf{CompOpen}(X)$. -/
def precomp {X Y : ZFunctor.{u}} (f : X ⟶ Y) :
    BoundedLatticeHom (CompactOpen Y) (CompactOpen X) where
  toFun U := ⟨f ≫ U.toNatTrans⟩
  map_sup' _ _ := ext fun _ _ ↦ rfl
  map_inf' _ _ := ext fun _ _ ↦ rfl
  map_top' := ext fun _ _ ↦ rfl
  map_bot' := ext fun _ _ ↦ rfl

@[simp]
theorem precomp_app {X Y : ZFunctor.{u}} (f : X ⟶ Y) (U : CompactOpen Y) (R : CommRingCat.{u})
    (x : X.obj R) : (precomp f U).app R x = U.app R (f.app R x) := by rfl

@[simp]
theorem precomp_id (X : ZFunctor.{u}) :
    precomp (𝟙 X) = BoundedLatticeHom.id (CompactOpen X) := by ext U R x; rfl

@[simp]
theorem precomp_comp {X Y Z : ZFunctor.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    precomp (f ≫ g) = (precomp f).comp (precomp g) := by ext U R x; rfl

/-- The realization of the top compact open $\top : \mathsf{CompOpen}(X)$ is canonically naturally
isomorphic to $X$. -/
def realizationTopIso (X : ZFunctor.{u}) : (⊤ : CompactOpen X).realization ≅ X where
  hom := (⊤ : CompactOpen X).incl
  inv := { app _ := ↾fun x ↦ ⟨x, rfl⟩ }
  hom_inv_id := by ext _ _; apply Subtype.ext; rfl
  inv_hom_id := by ext _ _; rfl

/-- If `e : X ≅ Y`, then pulling back a compact open `U : CompactOpen Y` along `e.hom` yields a
naturally isomorphic realization. -/
def realizationPrecompIso {X Y : ZFunctor.{u}} (e : X ≅ Y) (U : CompactOpen Y) :
    (precomp e.hom U).realization ≅ U.realization where
  hom :=
    { app R := ↾fun x ↦ ⟨e.hom.app R x.1, x.2⟩
      naturality R S φ := by
        apply TypeCat.Hom.ext; ext x; apply Subtype.ext
        exact e.hom.naturality_apply φ x.1 }
  inv :=
    { app R := ↾fun y ↦
        ⟨e.inv.app R y.1, by
          change U.app R ((e.inv ≫ e.hom).app R y.1) = ⊤
          rw [e.inv_hom_id]; exact y.2⟩
      naturality R S φ := by
        apply TypeCat.Hom.ext; ext y; apply Subtype.ext
        exact e.inv.naturality_apply φ y.1 }
  hom_inv_id := by
    ext R x; apply Subtype.ext
    exact congrFun (congrArg (fun η : X ⟶ X ↦ ⇑(η.app R)) e.hom_inv_id) x.1
  inv_hom_id := by
    ext R y; apply Subtype.ext
    exact congrFun (congrArg (fun η : Y ⟶ Y ↦ ⇑(η.app R)) e.inv_hom_id) y.1

end CompactOpen

/-- The contravariant compact-opens functor from `ZFunctor.{u}` to `(BddDistLat.{u + 1})ᵒᵖ`,
sending $X$ to $\mathsf{CompOpen}(X)^{\mathrm{op}}$ and morphisms to precomposition. -/
@[expose]
def compactOpenFunctor : ZFunctor.{u} ⥤ (BddDistLat.{u + 1})ᵒᵖ where
  obj X := op (BddDistLat.of (CompactOpen X))
  map f := (BddDistLat.ofHom (CompactOpen.precomp f)).op
  map_id _ := by simp [BddDistLat.ofHom_id]
  map_comp _ _ := by simp [BddDistLat.ofHom_comp]

@[simp]
theorem compactOpenFunctor_obj (X : ZFunctor.{u}) :
    compactOpenFunctor.obj X = op (BddDistLat.of (CompactOpen X)) := rfl

@[simp]
theorem compactOpenFunctor_map {X Y : ZFunctor.{u}} (f : X ⟶ Y) :
    compactOpenFunctor.map f = (BddDistLat.ofHom (CompactOpen.precomp f)).op := rfl

/-! ## 4. Affine Covers and qcqs-Schemes -/

/-- A witness of an *affine cover* of a $\mathbb{Z}$-functor $X$: a finite family
`opens : Fin n → CompactOpen X` of affine compact opens whose supremum in `CompactOpen X` is
$\top$. -/
structure AffineCover (X : ZFunctor.{u}) : Type (u + 1) where
  /-- Number of affine compact opens in the cover. -/
  n : ℕ
  /-- The finite family of compact opens covering `X`. -/
  opens : Fin n → CompactOpen X
  /-- Covering condition $\bigvee_{i = 1}^n U_i = \top$ in `CompactOpen X`. -/
  covers : Finset.univ.sup opens = ⊤
  /-- Each compact open in the cover has affine realization. -/
  isAffine : ∀ i : Fin n, (opens i).IsAffine

/-- A $\mathbb{Z}$-functor $X$ *merely has an affine cover* if `AffineCover X` is nonempty
(propositional truncation `∥ AffineCover X ∥`). -/
def HasAffineCover (X : ZFunctor.{u}) : Prop :=
  Nonempty (AffineCover X)

/-- Unfolding `HasAffineCover X` as the mere existence of a finite family of affine compact opens
whose supremum in `CompactOpen X` is $\top$. -/
theorem hasAffineCover_iff (X : ZFunctor.{u}) :
    HasAffineCover X ↔
      ∃ (n : ℕ) (U : Fin n → CompactOpen X), (∀ i : Fin n, (U i).IsAffine) ∧
        Finset.univ.sup U = ⊤ :=
  ⟨fun ⟨⟨n, U, hCov, hAff⟩⟩ ↦ ⟨n, U, hAff, hCov⟩, fun ⟨n, U, hAff, hCov⟩ ↦ ⟨⟨n, U, hCov, hAff⟩⟩⟩

theorem HasAffineCover.of_iso {X Y : ZFunctor.{u}} (hX : HasAffineCover X) (e : X ≅ Y) :
    HasAffineCover Y := by
  rcases hX with ⟨⟨n, U, hCov, hAff⟩⟩
  refine ⟨⟨n, fun i ↦ CompactOpen.precomp e.inv (U i), ?_, fun i ↦ ?_⟩⟩
  · change Finset.univ.sup (⇑(CompactOpen.precomp e.inv) ∘ U) = ⊤
    rw [← map_finset_sup (CompactOpen.precomp e.inv), hCov, map_top]
  · exact (hAff i).of_iso (CompactOpen.realizationPrecompIso e.symm (U i)).symm

/-- A $\mathbb{Z}$-functor $X$ is a *qcqs-scheme* if it is local (a Zariski sheaf) and merely has
a finite affine cover by compact opens. -/
def IsQcqsScheme (X : ZFunctor.{u}) : Prop :=
  IsLocalZFunctor X ∧ HasAffineCover X

theorem isQcqsScheme_def (X : ZFunctor.{u}) :
    IsQcqsScheme X ↔ IsLocalZFunctor X ∧ HasAffineCover X := Iff.rfl

theorem IsQcqsScheme.of_iso {X Y : ZFunctor.{u}} (hX : IsQcqsScheme X) (e : X ≅ Y) :
    IsQcqsScheme Y :=
  ⟨hX.1.of_iso e, hX.2.of_iso e⟩

theorem isQcqsScheme_iff_of_iso {X Y : ZFunctor.{u}} (e : X ≅ Y) :
    IsQcqsScheme X ↔ IsQcqsScheme Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The full subcategory of qcqs-schemes inside `ZFunctor.{u}`. -/
abbrev QcqsScheme : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsQcqsScheme.{u} : ObjectProperty ZFunctor.{u})

/-- Every representable $\mathbb{Z}$-functor $\mathsf{Sp}(R)$ is a qcqs-scheme, covered by the
single top compact open $\top$ with $\llbracket \top \rrbracket^{\mathrm{co}} \cong
\mathsf{Sp}(R)$. -/
theorem isQcqsScheme_spObj (R : CommRingCat.{u}) : IsQcqsScheme (spObj R) := by
  refine ⟨isLocalZFunctor_spObj R, ⟨⟨1, fun _ ↦ (⊤ : CompactOpen (spObj R)), ?_, fun _ ↦ ?_⟩⟩⟩
  · apply le_antisymm le_top
    exact Finset.le_sup (f := fun _ : Fin 1 ↦ (⊤ : CompactOpen (spObj R))) (Finset.mem_univ 0)
  · exact (isAffineZFunctor_spObj R).of_iso (CompactOpen.realizationTopIso (spObj R)).symm

/-- Every affine $\mathbb{Z}$-functor is a qcqs-scheme. -/
theorem isQcqsScheme_of_isAffine {X : ZFunctor.{u}} (hX : IsAffineZFunctor X) :
    IsQcqsScheme X := by
  rw [isAffineZFunctor_def] at hX
  rcases hX with ⟨R, ⟨e⟩⟩
  exact (isQcqsScheme_spObj R).of_iso e.symm

end Papers.arxiv_2403_13088
