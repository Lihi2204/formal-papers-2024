module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wee Liang Gan, Khoa Ta, "Bounding
   regularity of $FI^m$-modules", arXiv:2407.20428, https://arxiv.org/abs/2407.20428. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Papers.arxiv_2407_20428.AcyclicResolutions
public import Papers.arxiv_2407_20428.CartanEilenberg

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Homology.ComplexShape.Signs
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.SpectralObject.Abutment
import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SpectralObject
import TauCeti.Algebra.Homology.SpectralSequence.Reindex
import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Grothendieck spectral sequence and two-row long exact sequence

This module constructs the homological Grothendieck spectral sequence for a composition `G ⋙ F`
of additive functors where `F` is right-exact and `G` sends projectives to `F`-acyclic objects,
proves Serre-class and exact-functor vanishing transfer, constructs the degree-1 edge epimorphism,
and establishes the two-row spectral sequence long exact sequence (Weibel, Exercise 5.2.2) used in
Gan–Ta's Theorem 3.6 and Section 4 bounds.
-/

public section

namespace Papers.arxiv_2407_20428

open CategoryTheory Limits HomologicalComplex ZeroObject

section GrothendieckSpectralSequence

/-! ### The homological Grothendieck spectral sequence -/

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [EnoughProjectives A] [Abelian B] [EnoughProjectives B] [Abelian D]

/-- Bidegree equivalence `(p, q) ↦ (-(q + 2p), p)` aligning TauCeti's row-filtration spectral
sequence (page `r + 1`, differential `(r + 1, -r)`) with the standard homological `E²` spectral
sequence (page `r`, differential `(-r, r - 1)`). -/
private def grothendieckBidegreeEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun pq := (-(pq.2 + 2 * pq.1), pq.1)
  invFun ab := (ab.2, -ab.1 - 2 * ab.2)
  left_inv pq := by
    apply Prod.ext
    · rfl
    · dsimp; omega
  right_inv ab := by
    apply Prod.ext
    · dsimp; omega
    · rfl

private lemma grothendieckBidegreeEquiv_rel (r : ℤ) (i j : ℤ × ℤ) :
    (ComplexShape.up' (-r, r - 1)).Rel i j ↔
      (ComplexShape.up' (r + 1, 1 - (r + 1))).Rel
        (grothendieckBidegreeEquiv i) (grothendieckBidegreeEquiv j) := by
  rcases i with ⟨p₁, q₁⟩; rcases j with ⟨p₂, q₂⟩
  simp only [ComplexShape.up'_Rel, grothendieckBidegreeEquiv, Equiv.coe_fn_mk,
    Prod.mk_add_mk, Prod.mk.injEq]
  omega

/-- The Cartan–Eilenberg resolution of `G(Q)` for `Q = projectiveResolution X`. -/
private noncomputable abbrev grothendieckCE (G : A ⥤ B) [G.Additive] (X : A) :
    CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj (projectiveResolution X).complex) :=
  cartanEilenbergResolution
    ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj (projectiveResolution X).complex)

/-- The bicomplex `F(P)` obtained by applying `F` to the Cartan–Eilenberg resolution of `G(Q)`. -/
private noncomputable abbrev grothendieckBicomplex (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) :
    HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  mapBicomplex F (grothendieckCE G X).complex

/-- The spectral object underlying the row filtration of `grothendieckBicomplex G F X`. -/
private noncomputable abbrev grothendieckSpectralObject (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) :=
  CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor
      (grothendieckBicomplex G F X).rowFiltration
      (grothendieckBicomplex G F X).monotone_rowFiltration)

/-- **Homological Grothendieck spectral sequence.** For additive functors `G : A ⥤ B` and
`F : B ⥤ D` between abelian categories with enough projectives in `A` and `B`, produces the
first-quadrant homological spectral sequence `E^r_{p, q}` starting at page `2` with differential
`d^r : E^r_{p, q} ⟶ E^r_{p - r, q + r - 1}` and `E²_{p, q} ≅ (L_p F)((L_q G)(X))`; when `F` is
right-exact and `G` sends projectives to `F`-acyclic objects, it converges to
`L_{p + q}(G ⋙ F)(X)` via `grothendieckFiltrationι` and `grothendieckFiltrationTopIso`. -/
noncomputable def grothendieckSpectralSequence (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) :
    SpectralSequence D (fun r ↦ ComplexShape.up' (-r, r - 1)) 2 :=
  (grothendieckBicomplex G F X).rowFiltrationSpectralSequence.reindex
    1 grothendieckBidegreeEquiv grothendieckBidegreeEquiv_rel (by omega)

/-- The `E²`-page of the Grothendieck spectral sequence vanishes outside the first quadrant. -/
lemma isZero_grothendieckPageTwo_of_neg (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (p q : ℤ) (h : p < 0 ∨ q < 0) :
    IsZero (((grothendieckSpectralSequence G F X).page 2 le_rfl).X (p, q)) := by
  let M := grothendieckBicomplex G F X
  change IsZero ((M.rowFiltrationSpectralSequence.page (2 + 1) (by omega)).X (-(q + 2 * p), p))
  apply M.rowFiltrationSpectralSequence.isZero_page_X_of_le (r := 2) le_rfl _ (2 + 1) (by omega)
  rcases h with hp | hq
  · exact M.isZero_rowFiltrationSpectralSequence_page_two_X_of_neg _ p hp
  · by_cases hp : p < 0
    · exact M.isZero_rowFiltrationSpectralSequence_page_two_X_of_neg _ p hp
    · obtain ⟨p', rfl⟩ : ∃ p' : ℕ, p = p' := ⟨p.toNat, by omega⟩
      exact M.isZero_rowFiltrationSpectralSequence_page_two_X_of_pos _ p' (by omega)

/-- Identification of the `E²`-page `((grothendieckSpectralSequence G F X).page 2).X (p, q)`
with `(F.leftDerived p).obj ((G.leftDerived q).obj X)` for all `p, q : ℕ`. -/
noncomputable def grothendieckPageTwoIso (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) (p q : ℕ) :
    ((grothendieckSpectralSequence G F X).page 2 le_rfl).X (p, q) ≅
      (F.leftDerived p).obj ((G.leftDerived q).obj X) := by
  let K := (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj (projectiveResolution X).complex
  let CE := cartanEilenbergResolution K
  let M := grothendieckBicomplex G F X
  let E₁ := M.rowFiltrationSpectralSequence.page 2 le_rfl
  let Cq := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (CE.homologyRes q).complex
  let ε : ℤˣ := (-1 : ℤˣ) ^ q
  let e_row : (s : ℕ) → E₁.X (-(q : ℤ) - 2 * (s : ℤ), (s : ℤ)) ≅ Cq.X s := fun s ↦
    rowFiltrationFirstPageIso M (-(q : ℤ) - 2 * (s : ℤ)) s q (by omega) ≪≫
      cartanEilenbergRowHomologyIso F K s q
  have he_row_d : ∀ s : ℕ,
      E₁.d (-(q : ℤ) - 2 * ((s + 1 : ℕ) : ℤ), ((s + 1 : ℕ) : ℤ))
        (-(q : ℤ) - 2 * (s : ℤ), (s : ℤ)) ≫ (e_row s).hom =
      (e_row (s + 1)).hom ≫ (ε • Cq.d (s + 1) s) := fun s ↦ by
    dsimp only [e_row, Iso.trans_hom, E₁]
    rw [rowFiltrationSpectralSequence_page_two_d M q s]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change (rowFiltrationFirstPageIso M _ (s + 1) q _).hom ≫
        ((ε • HomologicalComplex.homologyMap (verticalRowMap M s) q) ≫
          (cartanEilenbergRowHomologyIso F K s q).hom) = _
    rw [Linear.units_smul_comp, cartanEilenbergRowHomologyIso_vertical_naturality F K s q,
      Linear.comp_units_smul, ← Linear.comp_units_smul, ← Linear.comp_units_smul]
    rfl
  have hε_sq : ε * ε = 1 := by
    dsimp [ε]
    rw [← mul_pow]
    simp
  let e_page3 : ((grothendieckSpectralSequence G F X).page 2 le_rfl).X (p, q) ≅
      E₁.homology (-(q : ℤ) - 2 * (p : ℤ), (p : ℤ)) :=
    (M.rowFiltrationSpectralSequence.reindexPageXIso 1 grothendieckBidegreeEquiv
      grothendieckBidegreeEquiv_rel (by omega) 2 3 le_rfl (by omega)
      ((p : ℤ), (q : ℤ)) (-(q : ℤ) - 2 * (p : ℤ), (p : ℤ))
      (Prod.ext (by dsimp [grothendieckBidegreeEquiv]; omega) rfl)) ≪≫
      (M.rowFiltrationSpectralSequence.iso 2 3 (-(q : ℤ) - 2 * (p : ℤ), (p : ℤ))
        (by omega) le_rfl).symm
  have hprev : (ComplexShape.up' ((2 : ℤ), (1 - 2 : ℤ))).prev
      (-(q : ℤ) - 2 * (p : ℤ), (p : ℤ)) =
      (-(q : ℤ) - 2 * ((p + 1 : ℕ) : ℤ), ((p + 1 : ℕ) : ℤ)) := by
    apply (ComplexShape.up' ((2 : ℤ), (1 - 2 : ℤ))).prev_eq'
    simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  have hnext : (ComplexShape.up' ((2 : ℤ), (1 - 2 : ℤ))).next
      (-(q : ℤ) - 2 * (p : ℤ), (p : ℤ)) =
      (-(q : ℤ) - 2 * ((p : ℤ) - 1), (p : ℤ) - 1) := by
    apply (ComplexShape.up' ((2 : ℤ), (1 - 2 : ℤ))).next_eq'
    simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  let e_hom : E₁.homology (-(q : ℤ) - 2 * (p : ℤ), (p : ℤ)) ≅ Cq.homology p := by
    rcases p with _ | p'
    · let S₁ := E₁.sc' (-(q : ℤ) - 2 * ((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ))
        (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) (-(q : ℤ) - 2 * ((0 : ℤ) - 1), (0 : ℤ) - 1)
      let S₂ := Cq.sc' 1 0 0
      have hz₃ : IsZero S₁.X₃ :=
        M.isZero_rowFiltrationSpectralSequence_page_two_X_of_neg _ _ (by omega)
      let φ : S₁ ⟶ S₂ :=
        { τ₁ := (e_row 1).hom
          τ₂ := ε • (e_row 0).hom
          τ₃ := 0
          comm₁₂ := by
            change (e_row 1).hom ≫ Cq.d 1 0 =
              E₁.d (-(q : ℤ) - 2 * ((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ))
                (-(q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ≫ (ε • (e_row 0).hom)
            rw [Linear.comp_units_smul, he_row_d 0, Linear.comp_units_smul, smul_smul, hε_sq,
              one_smul]
          comm₂₃ := by
            dsimp [S₁, S₂]
            rw [Cq.shape 0 0 (by simp), comp_zero, comp_zero] }
      have hmono₃ : Mono φ.τ₃ := by
        dsimp [φ]
        exact { right_cancellation := fun g h _ ↦ hz₃.eq_of_tgt g h }
      have hiso₂ : IsIso φ.τ₂ := by
        dsimp [φ]
        exact ⟨ε⁻¹ • (e_row 0).inv,
          by rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_inv_cancel,
            one_smul, Iso.hom_inv_id],
          by rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, inv_mul_cancel,
            one_smul, Iso.inv_hom_id]⟩
      have hepi₁ : Epi φ.τ₁ := inferInstanceAs (Epi (e_row 1).hom)
      have : IsIso (ShortComplex.homologyMap φ) :=
        ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono φ
      exact E₁.homologyIsoSc' _ _ _ hprev hnext ≪≫
        asIso (ShortComplex.homologyMap φ) ≪≫ (Cq.homologyIsoSc' 1 0 0 (by simp) (by simp)).symm
    · have hsub : ((p' + 1 : ℕ) : ℤ) - 1 = (p' : ℤ) := by omega
      let S₁ := E₁.sc' (-(q : ℤ) - 2 * ((p' + 2 : ℕ) : ℤ), ((p' + 2 : ℕ) : ℤ))
        (-(q : ℤ) - 2 * ((p' + 1 : ℕ) : ℤ), ((p' + 1 : ℕ) : ℤ))
        (-(q : ℤ) - 2 * (p' : ℤ), (p' : ℤ))
      let S₂ := Cq.sc' (p' + 2) (p' + 1) p'
      let e_sc : S₁ ≅ S₂ := ShortComplex.isoMk (e_row (p' + 2))
        { hom := ε • (e_row (p' + 1)).hom
          inv := ε • (e_row (p' + 1)).inv
          hom_inv_id := by
            rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, hε_sq, one_smul,
              Iso.hom_inv_id]
          inv_hom_id := by
            rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, hε_sq, one_smul,
              Iso.inv_hom_id] }
        (e_row p')
        (by
          change (e_row (p' + 2)).hom ≫ Cq.d (p' + 2) (p' + 1) =
            E₁.d (-(q : ℤ) - 2 * ((p' + 2 : ℕ) : ℤ), ((p' + 2 : ℕ) : ℤ))
              (-(q : ℤ) - 2 * ((p' + 1 : ℕ) : ℤ), ((p' + 1 : ℕ) : ℤ)) ≫
              (ε • (e_row (p' + 1)).hom)
          rw [Linear.comp_units_smul, he_row_d (p' + 1), Linear.comp_units_smul, smul_smul,
            hε_sq, one_smul])
        (by
          change (ε • (e_row (p' + 1)).hom) ≫ Cq.d (p' + 1) p' =
            E₁.d (-(q : ℤ) - 2 * ((p' + 1 : ℕ) : ℤ), ((p' + 1 : ℕ) : ℤ))
              (-(q : ℤ) - 2 * (p' : ℤ), (p' : ℤ)) ≫ (e_row p').hom
          rw [he_row_d p', Linear.comp_units_smul, Linear.units_smul_comp])
      exact E₁.homologyIsoSc' _ _ _ hprev (by rw [hnext, hsub]) ≪≫
        ShortComplex.homologyMapIso e_sc ≪≫
        (Cq.homologyIsoSc' (p' + 2) (p' + 1) p' (by simp) (by simp)).symm
  exact e_page3 ≪≫ e_hom ≪≫ ((CE.homologyRes q).isoLeftDerivedObj F p).symm ≪≫
    (F.leftDerived p).mapIso ((projectiveResolution X).isoLeftDerivedObj G q).symm

/-- For an `F`-acyclic object `Y`, the augmentation `F(P) ⟶ single₀(F(Y))` of any projective
resolution `P` of `Y` is a quasi-isomorphism when `F` is right-exact. -/
private lemma quasiIso_map_π_of_isFAcyclic (F : B ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    {Y : B} (hY : IsFAcyclic F Y) (P : ProjectiveResolution Y) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app Y) := by
  have hK : ∀ p, IsFAcyclic F (((ChainComplex.single₀ B).obj Y).X p) := fun p ↦ by
    rcases p with _ | p
    · exact isFAcyclic_of_iso F
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Y).symm hY
    · have hz : IsZero (((ChainComplex.single₀ B).obj Y).X (p + 1)) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Y (p + 1)
          (Nat.succ_ne_zero p)
      exact isFAcyclic_of_iso F hz.isoZero.symm (isFAcyclic_of_projective F 0)
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) :=
    quasiIso_map_of_acyclic_resolution F (𝟙 ((ChainComplex.single₀ B).obj Y)) hK P P.π
      (Category.comp_id _)
  infer_instance

/-- Identification of the homology of the total complex of `grothendieckBicomplex G F X` with
`((G ⋙ F).leftDerived n).obj X`. -/
private noncomputable def grothendieckTotalHomologyIso (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) :
    ((grothendieckBicomplex G F X).total (ComplexShape.down ℕ)).homology n ≅
      ((G ⋙ F).leftDerived n).obj X := by
  let Q := projectiveResolution X
  let CE := grothendieckCE G X
  let M := grothendieckBicomplex G F X
  let FGQ : ChainComplex D ℕ :=
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex)
  let eCol : ∀ q, CE.complex.X q ≅ (CE.colRes q).complex := fun q ↦
    eqToIso (CE.colRes_complex q).symm
  let πCol : ∀ q, CE.complex.X q ⟶ (ChainComplex.single₀ B).obj (G.obj (Q.complex.X q)) :=
    fun q ↦ (eCol q).hom ≫ (CE.colRes q).π
  let φ₀ : M.flip.X 0 ⟶ FGQ :=
    { f := fun q ↦ F.map ((πCol q).f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (G.obj (Q.complex.X q))).hom)
      comm' := by
        rintro _ q rfl
        have h0 := HomologicalComplex.congr_hom (CE.d_comp_π q) 0
        simp only [HomologicalComplex.comp_f] at h0
        change F.map ((πCol (q + 1)).f 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
              (G.obj (Q.complex.X (q + 1)))).hom) ≫
            F.map (G.map (Q.complex.d (q + 1) q)) =
          F.map ((CE.complex.d (q + 1) q).f 0) ≫
            F.map ((πCol q).f 0 ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
                (G.obj (Q.complex.X q))).hom)
        rw [← F.map_comp, ← F.map_comp]
        congr 1
        dsimp only [πCol, eCol, eqToIso.hom, HomologicalComplex.comp_f]
        simp only [Category.assoc]
        rw [reassoc_of% h0]
        simp [Q, Category.comp_id] }
  let φ : M.flip ⟶ (HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj FGQ :=
    { f := fun p ↦ match p with
        | 0 => φ₀ ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 FGQ).inv
        | _ + 1 => 0
      comm' := by
        rintro p' p (rfl : p + 1 = p')
        rcases p with _ | p
        · ext q
          simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, zero_comp]
          symm
          change F.map ((CE.complex.X q).d 1 0) ≫
            F.map ((πCol q).f 0 ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
                (G.obj (Q.complex.X q))).hom) ≫
            ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 FGQ).inv).f q = 0
          rw [← F.map_comp_assoc, ← Category.assoc]
          have hd : (CE.complex.X q).d 1 0 ≫ (πCol q).f 0 = 0 := by
            rw [← (πCol q).comm 1 0,
              (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 _ 1
                (by simp)).eq_of_tgt ((πCol q).f 1) 0, zero_comp]
          rw [hd, zero_comp, F.map_zero, zero_comp]
        · simp }
  have hφ : ∀ q, QuasiIso
      (((HomologicalComplex.eval D (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).map φ) := fun q ↦ by
    let α := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (πCol q) ≫
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app
        (G.obj (Q.complex.X q))
    have hα : QuasiIso α := by
      have h1 : QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (CE.colRes q).π ≫
          (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app
            (G.obj (Q.complex.X q))) :=
        quasiIso_map_π_of_isFAcyclic F (hG _ (Q.projective q)) (CE.colRes q)
      have hα_eq : α = ((F.mapHomologicalComplex (ComplexShape.down ℕ)).mapIso (eCol q)).hom ≫
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (CE.colRes q).π ≫
            (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app
              (G.obj (Q.complex.X q))) := by
        dsimp only [α, πCol, Functor.mapIso_hom]
        rw [Functor.map_comp, Category.assoc]
      rw [hα_eq]
      infer_instance
    let e_tgt : ((HomologicalComplex.eval D (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj
        ((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj FGQ) ≅
        (ChainComplex.single₀ D).obj (F.obj (G.obj (Q.complex.X q))) :=
      HomologicalComplex.Hom.isoOfComponents (fun p ↦ match p with
        | 0 => ((HomologicalComplex.eval D (ComplexShape.down ℕ) q).mapIso
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 FGQ)) ≪≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
              (F.obj (G.obj (Q.complex.X q)))).symm
        | p + 1 =>
          have hz₁ : IsZero ((((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj FGQ).X
              (p + 1)).X q) :=
            (HomologicalComplex.eval D (ComplexShape.down ℕ) q).map_isZero
              (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 FGQ (p + 1)
                (Nat.succ_ne_zero p))
          have hz₂ : IsZero (((ChainComplex.single₀ D).obj
              (F.obj (G.obj (Q.complex.X q)))).X (p + 1)) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 _ (p + 1)
              (Nat.succ_ne_zero p)
          hz₁.iso hz₂) (by
        rintro _ p rfl
        have hz : IsZero ((((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj FGQ).X
            (p + 1)).X q) :=
          (HomologicalComplex.eval D (ComplexShape.down ℕ) q).map_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 FGQ (p + 1)
              (Nat.succ_ne_zero p))
        exact hz.eq_of_src _ _)
    have hcomp : ((HomologicalComplex.eval D (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).map φ ≫ e_tgt.hom = α := by
      refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
      rcases p with _ | p
      · have hcancel :
            ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 FGQ).inv).f q ≫
              ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 FGQ).hom).f q =
            𝟙 (FGQ.X q) := by
          rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
        simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
          HomologicalComplex.eval_map, e_tgt, HomologicalComplex.Hom.isoOfComponents_hom_f,
          Iso.trans_hom, Functor.mapIso_hom, φ, α, Category.assoc]
        rw [reassoc_of% hcancel]
        change F.map ((πCol q).f 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
              (G.obj (Q.complex.X q))).hom) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
              (F.obj (G.obj (Q.complex.X q)))).inv =
          F.map ((πCol q).f 0) ≫
            ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app
              (G.obj (Q.complex.X q))).f 0
        rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, ← F.map_comp_assoc]
      · have hz : IsZero (((ChainComplex.single₀ D).obj
            (F.obj (G.obj (Q.complex.X q)))).X (p + 1)) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 _ (p + 1)
            (Nat.succ_ne_zero p)
        exact hz.eq_of_tgt _ _
    have hqi : QuasiIso (((HomologicalComplex.eval D (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).map φ ≫ e_tgt.hom) := by
      rw [hcomp]
      exact hα
    exact quasiIso_of_comp_right _ e_tgt.hom
  have haug : QuasiIso (M.flip.totalAugmentation
      (φ.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 FGQ).hom)
      (M.flip.d_comp_f_zero_singleObjXSelf_hom φ)) :=
    HomologicalComplex₂.quasiIso_totalAugmentation_of_rows φ hφ
  let e_comp : FGQ ≅ ((G ⋙ F).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by
      dsimp only [Iso.refl_hom]
      rw [Category.id_comp, Category.comp_id]
      rfl)
  exact (HomologicalComplex.homologyMapIso (M.totalFlipIso (ComplexShape.down ℕ)) n).symm ≪≫
    isoOfQuasiIsoAt (M.flip.totalAugmentation
      (φ.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 FGQ).hom)
      (M.flip.d_comp_f_zero_singleObjXSelf_hom φ)) n ≪≫
    HomologicalComplex.homologyMapIso e_comp n ≪≫
    (Q.isoLeftDerivedObj (G ⋙ F) n).symm

/-- The abutment isomorphism `abutment (-n) ≅ ((G ⋙ F).leftDerived n).obj X`. -/
private noncomputable def grothendieckAbutmentIso (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) :
    (grothendieckSpectralObject G F X).abutment (-(n : ℤ)) ≅
      ((G ⋙ F).leftDerived n).obj X :=
  (grothendieckBicomplex G F X).rowFiltrationAbutmentIso n ≪≫
    grothendieckTotalHomologyIso G F hG X n

/-- The `s`-th filtration step `F_s` on `((G ⋙ F).leftDerived n).obj X` arising from the
Grothendieck spectral sequence (`F_0 = 0`, `F_{n + 1} ≅ ((G ⋙ F).leftDerived n).obj X`,
`F_{s + 1} / F_s ≅ E^∞_{s, n - s}`). -/
noncomputable def grothendieckFiltration (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) (n : ℕ) (s : ℤ) : D :=
  (grothendieckSpectralObject G F X).abutmentFiltration s (-(n : ℤ))

/-- Inclusion `F_s ⟶ F_{s + 1}` between consecutive steps of the Grothendieck filtration. -/
noncomputable def grothendieckFiltrationMap (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) (n : ℕ) (s : ℤ) :
    grothendieckFiltration G F X n s ⟶ grothendieckFiltration G F X n (s + 1) :=
  (grothendieckSpectralObject G F X).abutmentFiltrationMap s (-(n : ℤ))

/-- Inclusion `F_s ⟶ ((G ⋙ F).leftDerived n).obj X` of the `s`-th filtration step. -/
noncomputable def grothendieckFiltrationι (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) (s : ℤ) :
    grothendieckFiltration G F X n s ⟶ ((G ⋙ F).leftDerived n).obj X :=
  (grothendieckSpectralObject G F X).abutmentFiltrationι s (-(n : ℤ)) ≫
    (grothendieckAbutmentIso G F hG X n).hom

@[reassoc (attr := simp)]
lemma grothendieckFiltrationMap_comp_ι (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) (s : ℤ) :
    grothendieckFiltrationMap G F X n s ≫ grothendieckFiltrationι G F hG X n (s + 1) =
      grothendieckFiltrationι G F hG X n s :=
  Abelian.SpectralObject.abutmentFiltrationMap_ι_assoc (grothendieckSpectralObject G F X) s
    (-(n : ℤ)) (grothendieckAbutmentIso G F hG X n).hom

instance mono_grothendieckFiltrationι (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) (s : ℤ) :
    Mono (grothendieckFiltrationι G F hG X n s) :=
  inferInstanceAs (Mono ((grothendieckSpectralObject G F X).abutmentFiltrationι s (-(n : ℤ)) ≫
    (grothendieckAbutmentIso G F hG X n).hom))

instance mono_grothendieckFiltrationMap (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) (n : ℕ) (s : ℤ) :
    Mono (grothendieckFiltrationMap G F X n s) := by
  change Mono ((grothendieckSpectralObject G F X).abutmentFiltrationMap s (-(n : ℤ)))
  exact mono_of_mono_fac
    (Abelian.SpectralObject.abutmentFiltrationMap_ι (grothendieckSpectralObject G F X) s (-(n : ℤ)))

/-- The `0`-th filtration step `F_0` on `((G ⋙ F).leftDerived n).obj X` vanishes. -/
lemma isZero_grothendieckFiltration_zero (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) (n : ℕ) :
    IsZero (grothendieckFiltration G F X n 0) :=
  (grothendieckBicomplex G F X).isZero_rowFiltration_abutmentFiltration (-(n : ℤ))

/-- Every filtration step `F_b` with `b > n` exhausts `((G ⋙ F).leftDerived n).obj X`. -/
lemma isIso_grothendieckFiltrationι_of_gt (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) (b : ℤ)
    (hb : (n : ℤ) < b) :
    IsIso (grothendieckFiltrationι G F hG X n b) := by
  have : IsIso ((grothendieckSpectralObject G F X).abutmentFiltrationι b (-(n : ℤ))) :=
    (grothendieckBicomplex G F X).isIso_rowFiltration_abutmentFiltrationι b (-(n : ℤ)) (by omega)
  exact inferInstanceAs (IsIso ((grothendieckSpectralObject G F X).abutmentFiltrationι b
    (-(n : ℤ)) ≫ (grothendieckAbutmentIso G F hG X n).hom))

/-- The `(n + 1)`-st filtration step exhausts `((G ⋙ F).leftDerived n).obj X`. -/
instance isIso_grothendieckFiltrationι_top (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) :
    IsIso (grothendieckFiltrationι G F hG X n ((n : ℤ) + 1)) :=
  isIso_grothendieckFiltrationι_of_gt G F hG X n ((n : ℤ) + 1) (by omega)

/-- The canonical exhaustion isomorphism `F_{n + 1} ≅ ((G ⋙ F).leftDerived n).obj X`. -/
noncomputable def grothendieckFiltrationTopIso (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) :
    grothendieckFiltration G F X n ((n : ℤ) + 1) ≅ ((G ⋙ F).leftDerived n).obj X :=
  asIso (grothendieckFiltrationι G F hG X n ((n : ℤ) + 1))

@[simp]
lemma grothendieckFiltrationTopIso_hom (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ) :
    (grothendieckFiltrationTopIso G F hG X n).hom =
      grothendieckFiltrationι G F hG X n ((n : ℤ) + 1) := by
  unfold grothendieckFiltrationTopIso
  exact asIso_hom _

/-- **Convergence / graded pieces of the Grothendieck filtration.** For `s ≤ n` and any page
`r ≥ max 2 (max (s + 1) (n - s + 2))`, the stabilized `(s, n - s)` entry on page `r` is
isomorphic to the `s`-th graded piece `F_{s + 1} / F_s` of `((G ⋙ F).leftDerived n).obj X`. -/
noncomputable def grothendieckFiltrationGradedIso (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (n s : ℕ) (hs : s ≤ n) (r : ℤ) (hr : 2 ≤ r)
    (hr₁ : (s : ℤ) + 1 ≤ r) (hr₂ : ((n - s : ℕ) : ℤ) + 2 ≤ r) :
    ((grothendieckSpectralSequence G F X).page r hr).X (s, ((n - s : ℕ) : ℤ)) ≅
      cokernel (grothendieckFiltrationMap G F X n s) := by
  let M := grothendieckBicomplex G F X
  let pq : ℤ × ℤ := grothendieckBidegreeEquiv ((s : ℤ), ((n - s : ℕ) : ℤ))
  have hpq_sum : pq.1 + pq.2 = -(n : ℤ) := by
    dsimp [pq, grothendieckBidegreeEquiv]
    omega
  have hpq₂ : pq.2 = (s : ℤ) := rfl
  refine (M.rowFiltrationSpectralSequencePageXIsoEInfty (r + 1) (by omega) pq
    (by dsimp [pq, grothendieckBidegreeEquiv]; omega)
    (by dsimp [pq, grothendieckBidegreeEquiv]; omega)) ≪≫
    eqToIso (by rw [hpq_sum, hpq₂]) ≪≫
    (grothendieckSpectralObject G F X).EInftyIsoCokernel s (-(n : ℤ))

end GrothendieckSpectralSequence

section SerreClassAndEdge

/-! ### Serre-class vanishing, exact-functor vanishing, and degree-1 edge epimorphism -/

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [EnoughProjectives A] [Abelian B] [EnoughProjectives B] [Abelian D]

/-- **Serre-class vanishing transfer for the Grothendieck spectral sequence.** If `P` is a Serre
class in `D` and `P ((F.leftDerived p).obj ((G.leftDerived q).obj X))` holds for all `p + q = n`,
then `P (((G ⋙ F).leftDerived n).obj X)`. -/
theorem prop_leftDerived_comp_of_serreClass (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (P : ObjectProperty D) [P.IsSerreClass] (n : ℕ)
    (hP : ∀ p q : ℕ, p + q = n → P ((F.leftDerived p).obj ((G.leftDerived q).obj X))) :
    P (((G ⋙ F).leftDerived n).obj X) := by
  have hstep : ∀ k : ℕ, k ≤ n + 1 → P (grothendieckFiltration G F X n k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact P.prop_of_isZero (isZero_grothendieckFiltration_zero G F X n)
    | succ k ih =>
      intro hk
      have hkn : k ≤ n := by omega
      have hfk : P (grothendieckFiltration G F X n k) := ih (by omega)
      have hE2 : P (((grothendieckSpectralSequence G F X).page 2 le_rfl).X
          (k, ((n - k : ℕ) : ℤ))) :=
        P.prop_of_iso (grothendieckPageTwoIso G F X k (n - k)).symm
          (hP k (n - k) (by omega))
      have hEr : P (((grothendieckSpectralSequence G F X).page ((n : ℤ) + 2) (by omega)).X
          (k, ((n - k : ℕ) : ℤ))) :=
        (grothendieckSpectralSequence G F X).prop_page_X_of_le (P := P) le_rfl hE2
          ((n : ℤ) + 2) (by omega)
      have hcok : P (cokernel (grothendieckFiltrationMap G F X n k)) :=
        P.prop_of_iso (grothendieckFiltrationGradedIso G F X n k hkn ((n : ℤ) + 2)
          (by omega) (by omega) (by omega)) hEr
      have hS := TauCeti.cokernelSequence_shortExact (grothendieckFiltrationMap G F X n k)
      exact (P.prop_iff_of_shortExact hS).2 ⟨hfk, hcok⟩
  have htop : P (grothendieckFiltration G F X n ((n + 1 : ℕ) : ℤ)) := hstep (n + 1) le_rfl
  exact P.prop_of_iso
    (eqToIso (show grothendieckFiltration G F X n ((n + 1 : ℕ) : ℤ) =
        grothendieckFiltration G F X n ((n : ℤ) + 1) by push_cast; rfl) ≪≫
      grothendieckFiltrationTopIso G F hG X n)
    htop

/-- **Exact-functor vanishing transfer for the Grothendieck spectral sequence.** If `E : D ⥤ C'`
is an exact functor and `E` annihilates `(F.leftDerived p).obj ((G.leftDerived q).obj X)` for all
`p + q = n`, then `E` annihilates `((G ⋙ F).leftDerived n).obj X`. -/
theorem isZero_map_leftDerived_comp_of_exact {C' : Type*} [Category* C'] [Abelian C']
    (G : A ⥤ B) (F : B ⥤ D) (E : D ⥤ C')
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) (n : ℕ)
    (hE : ∀ p q : ℕ, p + q = n →
      IsZero (E.obj ((F.leftDerived p).obj ((G.leftDerived q).obj X)))) :
    IsZero (E.obj (((G ⋙ F).leftDerived n).obj X)) :=
  prop_leftDerived_comp_of_serreClass G F hG X
    (ObjectProperty.inverseImage (IsZero (C := C')) E) n hE

/-- **Degree-1 edge epimorphism** `L₁(G ⋙ F)(X) ↠ (L₁ F)(G X)` of the Grothendieck spectral
sequence when `G` is right-exact. -/
noncomputable def grothendieckEdgeEpi₁ (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) :
    ((G ⋙ F).leftDerived 1).obj X ⟶ (F.leftDerived 1).obj (G.obj X) :=
  let E := grothendieckSpectralSequence G F X
  have h10 : ∀ s : ℤ, 2 ≤ s → ∀ pq' : ℤ × ℤ,
      (ComplexShape.up' (-s, s - 1)).Rel (1, 0) pq' ∨
      (ComplexShape.up' (-s, s - 1)).Rel pq' (1, 0) →
      IsZero ((E.page 2 le_rfl).X pq') := fun s hs ⟨p', q'⟩ hrel ↦ by
    apply isZero_grothendieckPageTwo_of_neg G F X p' q'
    simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq] at hrel
    omega
  (grothendieckFiltrationTopIso G F hG X 1).inv ≫
    cokernel.π (grothendieckFiltrationMap G F X 1 1) ≫
    (grothendieckFiltrationGradedIso G F X 1 1 le_rfl 3 (by omega) (by omega) (by omega)).inv ≫
    (E.pageXIsoOfLEOfIsZero le_rfl h10 3 (by omega)).hom ≫
    (grothendieckPageTwoIso G F X 1 0).hom ≫
    ((F.leftDerived 1).mapIso ((Functor.leftDerivedZeroIsoSelf G).app X)).hom

instance epi_grothendieckEdgeEpi₁ (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A) :
    Epi (grothendieckEdgeEpi₁ G F hG X) := by
  dsimp only [grothendieckEdgeEpi₁]
  infer_instance

end SerreClassAndEdge

section TwoRowLongExact

/-! ### Two-row Grothendieck spectral sequence long exact sequence (Weibel, Exercise 5.2.2) -/

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [EnoughProjectives A] [Abelian B] [EnoughProjectives B] [Abelian D]

private lemma isZero_leftDerived_of_isZero (F : B ⥤ D) [F.Additive] (n : ℕ) {Y : B}
    (hY : IsZero Y) : IsZero ((F.leftDerived n).obj Y) := by
  let zeroC : ChainComplex B ℕ :=
    { X := fun _ ↦ 0
      d := fun _ _ ↦ 0
      shape := fun _ _ _ ↦ rfl
      d_comp_d' := fun _ _ _ _ _ ↦ zero_comp }
  let P0 : ProjectiveResolution Y :=
    { complex := zeroC
      projective := fun _ ↦ inferInstanceAs (Projective (0 : B))
      π := 0
      quasiIso := ⟨fun k ↦ by
        rw [quasiIsoAt_iff_isIso_homologyMap]
        have h1 : IsZero (zeroC.homology k) :=
          ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_zero B)
        have h2 : IsZero (((ChainComplex.single₀ B).obj Y).homology k) := by
          rcases k with _ | k
          · exact ShortComplex.isZero_homology_of_isZero_X₂ _
              (hY.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Y))
          · exact (ChainComplex.exactAt_succ_single_obj Y k).isZero_homology
        exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩ }
  have hz : IsZero (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P0.complex).homology n) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ (F.map_isZero (isZero_zero B))
  exact hz.of_iso (P0.isoLeftDerivedObj F n)

/-- Under `hG2`, the `E²`-page vanishes whenever `p < 0`, `q < 0`, or `q ≥ 2`. -/
private lemma twoRow_isZero_pageTwo (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X))
    (p q : ℤ) (h : p < 0 ∨ q < 0 ∨ 2 ≤ q) :
    IsZero (((grothendieckSpectralSequence G F X).page 2 le_rfl).X (p, q)) := by
  rcases h with hp | hq | hq2
  · exact isZero_grothendieckPageTwo_of_neg G F X p q (Or.inl hp)
  · exact isZero_grothendieckPageTwo_of_neg G F X p q (Or.inr hq)
  · by_cases hp : p < 0
    · exact isZero_grothendieckPageTwo_of_neg G F X p q (Or.inl hp)
    · obtain ⟨p', rfl⟩ : ∃ p' : ℕ, p = p' := ⟨p.toNat, by omega⟩
      obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' := ⟨q.toNat, by omega⟩
      exact (isZero_leftDerived_of_isZero F p' (hG2 q' (by omega))).of_iso
        (grothendieckPageTwoIso G F X p' q')

/-- For every page `r ≥ 3`, all incoming and outgoing differentials at `(p, q)` with
`q ∈ {0, 1}` vanish because `d^r` shifts `q` by `r - 1 ≥ 2`. -/
private lemma twoRow_isZero_pageThree_neighbors (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X))
    (p q : ℤ) (hq : q = 0 ∨ q = 1) :
    ∀ s : ℤ, 3 ≤ s → ∀ pq' : ℤ × ℤ,
      (ComplexShape.up' (-s, s - 1)).Rel (p, q) pq' ∨
      (ComplexShape.up' (-s, s - 1)).Rel pq' (p, q) →
      IsZero (((grothendieckSpectralSequence G F X).page 3 (by omega)).X pq') := by
  intro s hs ⟨p', q'⟩ hrel
  apply (grothendieckSpectralSequence G F X).isZero_page_X_of_le (r := 2) le_rfl _ 3 (by omega)
  apply twoRow_isZero_pageTwo G F X hG2 p' q'
  simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq] at hrel
  omega

/-- Stabilization `E^r_{p, q} ≅ E^3_{p, q}` for `r ≥ 3` and `q ∈ {0, 1}`. -/
private noncomputable def twoRowPageRIsoPageThree (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X))
    (p q : ℤ) (hq : q = 0 ∨ q = 1) (r : ℤ) (hr : 3 ≤ r) :
    ((grothendieckSpectralSequence G F X).page r (by omega)).X (p, q) ≅
      ((grothendieckSpectralSequence G F X).page 3 (by omega)).X (p, q) :=
  (grothendieckSpectralSequence G F X).pageXIsoOfLEOfIsZero (r := 3) (by omega)
    (twoRow_isZero_pageThree_neighbors G F X hG2 p q hq) r hr

/-- At `(p, 0)`, `E^3_{p, 0}` is identified with the kernel of `d^2 : E^2_{p, 0} ⟶ E^2_{p - 2, 1}`
(which equals `E^2_{p, 0}` when `p < 2`). -/
private noncomputable def twoRowPageThreeZeroIsoCycles (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    ((grothendieckSpectralSequence G F X).page 3 (by omega)).X (p, 0) ≅
      (((grothendieckSpectralSequence G F X).page 2 le_rfl).sc'
        ((p : ℤ) + 2, -1) (p, 0) ((p : ℤ) - 2, 1)).cycles := by
  let E := grothendieckSpectralSequence G F X
  have hprev : (ComplexShape.up' (-(2 : ℤ), (2 : ℤ) - 1)).prev ((p : ℤ), (0 : ℤ)) =
      ((p : ℤ) + 2, -1) := by
    apply (ComplexShape.up' (-(2 : ℤ), (2 : ℤ) - 1)).prev_eq'
    simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  have hnext : (ComplexShape.up' (-(2 : ℤ), (2 : ℤ) - 1)).next ((p : ℤ), (0 : ℤ)) =
      ((p : ℤ) - 2, 1) := by
    apply (ComplexShape.up' (-(2 : ℤ), (2 : ℤ) - 1)).next_eq'
    simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  let S := (E.page 2 le_rfl).sc' ((p : ℤ) + 2, -1) (p, 0) ((p : ℤ) - 2, 1)
  have hf0 : S.f = 0 :=
    (twoRow_isZero_pageTwo G F X hG2 ((p : ℤ) + 2) (-1) (Or.inr (Or.inl (by omega)))).eq_of_src
      _ _
  exact (E.iso 2 3 (p, 0) (by omega) le_rfl).symm ≪≫
    (E.page 2 le_rfl).homologyIsoSc' _ _ _ hprev hnext ≪≫
    (S.asIsoHomologyπ hf0).symm

/-- At `(p, 1)`, `E^3_{p, 1}` is identified with the opcycles (cokernel) of
`d^2 : E^2_{p + 2, 0} ⟶ E^2_{p, 1}`. -/
private noncomputable def twoRowPageThreeOneIsoOpcycles (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    ((grothendieckSpectralSequence G F X).page 3 (by omega)).X (p, 1) ≅
      (((grothendieckSpectralSequence G F X).page 2 le_rfl).sc'
        ((p : ℤ) + 2, 0) (p, 1) ((p : ℤ) - 2, 2)).opcycles := by
  let E := grothendieckSpectralSequence G F X
  have hprev : (ComplexShape.up' (-(2 : ℤ), (2 : ℤ) - 1)).prev ((p : ℤ), (1 : ℤ)) =
      ((p : ℤ) + 2, 0) := by
    apply (ComplexShape.up' (-(2 : ℤ), (2 : ℤ) - 1)).prev_eq'
    simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  have hnext : (ComplexShape.up' (-(2 : ℤ), (2 : ℤ) - 1)).next ((p : ℤ), (1 : ℤ)) =
      ((p : ℤ) - 2, 2) := by
    apply (ComplexShape.up' (-(2 : ℤ), (2 : ℤ) - 1)).next_eq'
    simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  let S := (E.page 2 le_rfl).sc' ((p : ℤ) + 2, 0) (p, 1) ((p : ℤ) - 2, 2)
  have hg0 : S.g = 0 :=
    (twoRow_isZero_pageTwo G F X hG2 ((p : ℤ) - 2) 2 (Or.inr (Or.inr le_rfl))).eq_of_tgt _ _
  exact (E.iso 2 3 (p, 1) (by omega) le_rfl).symm ≪≫
    (E.page 2 le_rfl).homologyIsoSc' _ _ _ hprev hnext ≪≫
    S.asIsoHomologyι hg0

/-- In total degree `p + 1`, the filtration steps `F_k` vanish for all `k ≤ p` because all
graded pieces `E^∞_{j, p + 1 - j}` with `j < p` lie in row `q ≥ 2`. -/
private lemma twoRow_isZero_filtration (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    ∀ k : ℕ, k ≤ p → IsZero (grothendieckFiltration G F X (p + 1) k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact isZero_grothendieckFiltration_zero G F X (p + 1)
  | succ k ih =>
    intro hk
    have hfk : IsZero (grothendieckFiltration G F X (p + 1) k) := ih (by omega)
    have hE2 : IsZero (((grothendieckSpectralSequence G F X).page 2 le_rfl).X
        (k, (((p + 1) - k : ℕ) : ℤ))) :=
      twoRow_isZero_pageTwo G F X hG2 k (((p + 1) - k : ℕ) : ℤ) (Or.inr (Or.inr (by omega)))
    have hEr : IsZero (((grothendieckSpectralSequence G F X).page (((p + 1 : ℕ) : ℤ) + 2)
        (by omega)).X (k, (((p + 1) - k : ℕ) : ℤ))) :=
      (grothendieckSpectralSequence G F X).isZero_page_X_of_le (r := 2) le_rfl hE2
        (((p + 1 : ℕ) : ℤ) + 2) (by omega)
    have hcok : IsZero (cokernel (grothendieckFiltrationMap G F X (p + 1) k)) :=
      hEr.of_iso (grothendieckFiltrationGradedIso G F X (p + 1) k (by omega)
        (((p + 1 : ℕ) : ℤ) + 2) (by omega) (by omega) (by omega)).symm
    have hS := TauCeti.cokernelSequence_shortExact (grothendieckFiltrationMap G F X (p + 1) k)
    exact hS.exact.isZero_of_both_isZero hfk hcok

/-- Since `F_p = 0` in total degree `p + 1`, the quotient projection `F_{p + 1} ⟶ F_{p + 1} / F_p`
is an isomorphism. -/
private lemma twoRow_isIso_cokernel_π_p (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    IsIso (cokernel.π (grothendieckFiltrationMap G F X (p + 1) p)) := by
  have hS := TauCeti.cokernelSequence_shortExact (grothendieckFiltrationMap G F X (p + 1) p)
  exact hS.isIso_g_iff.2 (twoRow_isZero_filtration G F X hG2 p p le_rfl)

/-- Identification `E^3_{p, 1} ≅ F_{p + 1}` in total degree `p + 1`. -/
private noncomputable def twoRowPageThreeOneIsoFiltration (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    ((grothendieckSpectralSequence G F X).page 3 (by omega)).X (p, 1) ≅
      grothendieckFiltration G F X (p + 1) ((p : ℤ) + 1) := by
  have : IsIso (cokernel.π (grothendieckFiltrationMap G F X (p + 1) p)) :=
    twoRow_isIso_cokernel_π_p G F X hG2 p
  exact (twoRowPageRIsoPageThree G F X hG2 p 1 (Or.inr rfl) (((p + 1 : ℕ) : ℤ) + 2)
      (by omega)).symm ≪≫
    eqToIso (by congr 1; exact Prod.ext rfl (by simp)) ≪≫
    grothendieckFiltrationGradedIso G F X (p + 1) p (by omega)
      (((p + 1 : ℕ) : ℤ) + 2) (by omega) (by omega) (by omega) ≪≫
    (asIso (cokernel.π (grothendieckFiltrationMap G F X (p + 1) p))).symm

/-- Identification `cokernel (F_{p + 1} ⟶ F_{p + 2}) ≅ E^3_{p + 1, 0}` in total degree `p + 1`. -/
private noncomputable def twoRowCokernelIsoPageThreeZero (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    cokernel (grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ)) ≅
      ((grothendieckSpectralSequence G F X).page 3 (by omega)).X (((p + 1 : ℕ) : ℤ), 0) :=
  (grothendieckFiltrationGradedIso G F X (p + 1) (p + 1) le_rfl
    (((p + 1 : ℕ) : ℤ) + 2) (by omega) (by omega) (by omega)).symm ≪≫
    eqToIso (by congr 1; exact Prod.ext rfl (by simp)) ≪≫
    twoRowPageRIsoPageThree G F X hG2 ((p + 1 : ℕ) : ℤ) 0 (Or.inl rfl)
      (((p + 1 : ℕ) : ℤ) + 2) (by omega)

/-- The `E²`-page isomorphism `(L_p F)(G X) ≅ E^2_{p, 0}`. -/
private noncomputable def twoRowRowZeroIso (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] (X : A) (p : ℕ) :
    (F.leftDerived p).obj (G.obj X) ≅
      ((grothendieckSpectralSequence G F X).page 2 le_rfl).X (p, 0) :=
  ((F.leftDerived p).mapIso ((Functor.leftDerivedZeroIsoSelf G).app X)).symm ≪≫
    (grothendieckPageTwoIso G F X p 0).symm

/-- The `E²`-page isomorphism `(L_p F)((L₁ G)(X)) ≅ E^2_{p, 1}`. -/
private noncomputable def twoRowRowOneIso (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) (p : ℕ) :
    (F.leftDerived p).obj ((G.leftDerived 1).obj X) ≅
      ((grothendieckSpectralSequence G F X).page 2 le_rfl).X (p, 1) :=
  (grothendieckPageTwoIso G F X p 1).symm

/-- Cast isomorphism `F_{(p : ℤ) + 1} ≅ F_{((p + 1 : ℕ) : ℤ)}`. -/
private noncomputable def twoRowFiltrationCastIso (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] (X : A) (p : ℕ) :
    grothendieckFiltration G F X (p + 1) ((p : ℤ) + 1) ≅
      grothendieckFiltration G F X (p + 1) ((p + 1 : ℕ) : ℤ) :=
  eqToIso (show grothendieckFiltration G F X (p + 1) ((p : ℤ) + 1) =
    grothendieckFiltration G F X (p + 1) ((p + 1 : ℕ) : ℤ) by push_cast; rfl)

/-- The incoming map `(L_p F)((L₁ G)(X)) ⟶ L_{p + 1}(G ⋙ F)(X)` in the two-row Grothendieck
long exact sequence. -/
noncomputable def twoRowIn (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    (F.leftDerived p).obj ((G.leftDerived 1).obj X) ⟶
      ((G ⋙ F).leftDerived (p + 1)).obj X :=
  (twoRowRowOneIso G F X p).hom ≫
    (((grothendieckSpectralSequence G F X).page 2 le_rfl).sc'
      ((p : ℤ) + 2, 0) (p, 1) ((p : ℤ) - 2, 2)).pOpcycles ≫
    (twoRowPageThreeOneIsoOpcycles G F X hG2 p).inv ≫
    (twoRowPageThreeOneIsoFiltration G F X hG2 p).hom ≫
    (twoRowFiltrationCastIso G F X p).hom ≫
    grothendieckFiltrationι G F hG X (p + 1) ((p + 1 : ℕ) : ℤ)

/-- The outgoing edge map `L_{p + 1}(G ⋙ F)(X) ⟶ (L_{p + 1} F)(G X)` in the two-row Grothendieck
long exact sequence. -/
noncomputable def twoRowOut (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    ((G ⋙ F).leftDerived (p + 1)).obj X ⟶ (F.leftDerived (p + 1)).obj (G.obj X) :=
  (grothendieckFiltrationTopIso G F hG X (p + 1)).inv ≫
    cokernel.π (grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ)) ≫
    (twoRowCokernelIsoPageThreeZero G F X hG2 p).hom ≫
    (twoRowPageThreeZeroIsoCycles G F X hG2 (p + 1)).hom ≫
    (((grothendieckSpectralSequence G F X).page 2 le_rfl).sc'
      (((p + 1 : ℕ) : ℤ) + 2, -1) (((p + 1 : ℕ) : ℤ), 0)
      (((p + 1 : ℕ) : ℤ) - 2, 1)).iCycles ≫
    (twoRowRowZeroIso G F X (p + 1)).inv

/-- The connecting `d²`-differential `(L_{p + 2} F)(G X) ⟶ (L_p F)((L₁ G)(X))` in the two-row
Grothendieck long exact sequence. -/
noncomputable def twoRowDiff (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] (X : A) (p : ℕ) :
    (F.leftDerived (p + 2)).obj (G.obj X) ⟶ (F.leftDerived p).obj ((G.leftDerived 1).obj X) :=
  (twoRowRowZeroIso G F X (p + 2)).hom ≫
    ((grothendieckSpectralSequence G F X).page 2 le_rfl).d (((p + 2 : ℕ) : ℤ), 0) (p, 1) ≫
    (twoRowRowOneIso G F X p).inv

private lemma twoRow_mid_zero (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    ((twoRowPageThreeOneIsoFiltration G F X hG2 p).hom ≫
      (twoRowFiltrationCastIso G F X p).hom ≫
      grothendieckFiltrationι G F hG X (p + 1) ((p + 1 : ℕ) : ℤ)) ≫
      ((grothendieckFiltrationTopIso G F hG X (p + 1)).inv ≫
        cokernel.π (grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ)) ≫
        (twoRowCokernelIsoPageThreeZero G F X hG2 p).hom) = 0 := by
  have hcomp : grothendieckFiltrationι G F hG X (p + 1) ((p + 1 : ℕ) : ℤ) ≫
      (grothendieckFiltrationTopIso G F hG X (p + 1)).inv =
    grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ) := by
    rw [← cancel_mono (grothendieckFiltrationTopIso G F hG X (p + 1)).hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, grothendieckFiltrationTopIso_hom,
      grothendieckFiltrationMap_comp_ι]
  simp only [Category.assoc]
  rw [reassoc_of% hcomp, cokernel.condition_assoc, zero_comp, comp_zero, comp_zero]

/-- The canonical short exact sequence
`0 ⟶ E^3_{p, 1} ⟶ L_{p + 1}(G ⋙ F)(X) ⟶ E^3_{p + 1, 0} ⟶ 0`. -/
private lemma twoRow_mid_shortExact (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    (ShortComplex.mk
      ((twoRowPageThreeOneIsoFiltration G F X hG2 p).hom ≫
        (twoRowFiltrationCastIso G F X p).hom ≫
        grothendieckFiltrationι G F hG X (p + 1) ((p + 1 : ℕ) : ℤ))
      ((grothendieckFiltrationTopIso G F hG X (p + 1)).inv ≫
        cokernel.π (grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ)) ≫
        (twoRowCokernelIsoPageThreeZero G F X hG2 p).hom)
      (twoRow_mid_zero G F hG X hG2 p)).ShortExact := by
  have hS := TauCeti.cokernelSequence_shortExact
    (grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ))
  let e₁ : grothendieckFiltration G F X (p + 1) ((p + 1 : ℕ) : ℤ) ≅
      ((grothendieckSpectralSequence G F X).page 3 (by omega)).X (p, 1) :=
    (twoRowFiltrationCastIso G F X p).symm ≪≫
      (twoRowPageThreeOneIsoFiltration G F X hG2 p).symm
  let e : ShortComplex.cokernelSequence
        (grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ)) ≅
      ShortComplex.mk
        ((twoRowPageThreeOneIsoFiltration G F X hG2 p).hom ≫
          (twoRowFiltrationCastIso G F X p).hom ≫
          grothendieckFiltrationι G F hG X (p + 1) ((p + 1 : ℕ) : ℤ))
        ((grothendieckFiltrationTopIso G F hG X (p + 1)).inv ≫
          cokernel.π (grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ)) ≫
          (twoRowCokernelIsoPageThreeZero G F X hG2 p).hom)
        (twoRow_mid_zero G F hG X hG2 p) :=
    ShortComplex.isoMk e₁
      (grothendieckFiltrationTopIso G F hG X (p + 1))
      (twoRowCokernelIsoPageThreeZero G F X hG2 p)
      (by
        dsimp only [ShortComplex.cokernelSequence, e₁, Iso.symm_hom, Iso.trans_hom]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [grothendieckFiltrationTopIso_hom, grothendieckFiltrationMap_comp_ι])
      (by
        dsimp [ShortComplex.cokernelSequence]
        simp only [Iso.hom_inv_id_assoc])
  exact ShortComplex.shortExact_of_iso e hS

@[simp]
lemma twoRowIn_comp_twoRowOut (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    twoRowIn G F hG X hG2 p ≫ twoRowOut G F hG X hG2 p = 0 := by
  have hzero := twoRow_mid_zero G F hG X hG2 p
  dsimp only [twoRowIn, twoRowOut]
  simp only [Category.assoc]
  rw [reassoc_of% hzero, zero_comp, comp_zero, comp_zero, comp_zero]

@[simp]
lemma twoRowOut_comp_twoRowDiff (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    twoRowOut G F hG X hG2 (p + 1) ≫ twoRowDiff G F X p = 0 := by
  dsimp only [twoRowOut, twoRowDiff]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  let E₂ := (grothendieckSpectralSequence G F X).page 2 le_rfl
  have hsub : (((p + 2 : ℕ) : ℤ) - 2) = (p : ℤ) := by omega
  have haux : ∀ (a : ℤ), a = (p : ℤ) →
      (E₂.sc' (((p + 2 : ℕ) : ℤ) + 2, -1) (((p + 2 : ℕ) : ℤ), 0) (a, 1)).iCycles ≫
        E₂.d (((p + 2 : ℕ) : ℤ), 0) ((p : ℤ), 1) = 0 := by
    rintro _ rfl
    exact ShortComplex.iCycles_g _
  have h0 := haux (((p + 2 : ℕ) : ℤ) - 2) hsub
  change _ ≫ _ ≫ _ ≫ _ ≫
    (E₂.sc' (((p + 2 : ℕ) : ℤ) + 2, -1) (((p + 2 : ℕ) : ℤ), 0)
      (((p + 2 : ℕ) : ℤ) - 2, 1)).iCycles ≫
    E₂.d (((p + 2 : ℕ) : ℤ), 0) ((p : ℤ), 1) ≫ _ = 0
  rw [reassoc_of% h0, zero_comp, comp_zero, comp_zero, comp_zero, comp_zero]

@[simp]
lemma twoRowDiff_comp_twoRowIn (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    twoRowDiff G F X p ≫ twoRowIn G F hG X hG2 p = 0 := by
  dsimp only [twoRowDiff, twoRowIn]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  let E₂ := (grothendieckSpectralSequence G F X).page 2 le_rfl
  have hadd : ((p + 2 : ℕ) : ℤ) = (p : ℤ) + 2 := by push_cast; rfl
  have haux : ∀ (a : ℤ), a = (p : ℤ) + 2 →
      E₂.d (a, 0) ((p : ℤ), 1) ≫
        (E₂.sc' ((p : ℤ) + 2, 0) ((p : ℤ), 1) ((p : ℤ) - 2, 2)).pOpcycles = 0 := by
    rintro _ rfl
    exact (E₂.sc' ((p : ℤ) + 2, 0) ((p : ℤ), 1) ((p : ℤ) - 2, 2)).f_pOpcycles
  have h0 := haux ((p + 2 : ℕ) : ℤ) hadd
  change _ ≫ E₂.d (((p + 2 : ℕ) : ℤ), 0) ((p : ℤ), 1) ≫
    (E₂.sc' ((p : ℤ) + 2, 0) (p, 1) ((p : ℤ) - 2, 2)).pOpcycles ≫ _ = 0
  rw [reassoc_of% h0, zero_comp, comp_zero]

/-- Exactness at `L_{p + 1}(G ⋙ F)(X)` in the two-row Grothendieck long exact sequence:
`(L_p F)((L₁ G)(X)) ⟶ L_{p + 1}(G ⋙ F)(X) ⟶ (L_{p + 1} F)(G X)`. -/
theorem twoRow_exact_mid (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    (ShortComplex.mk (twoRowIn G F hG X hG2 p) (twoRowOut G F hG X hG2 p)
      (twoRowIn_comp_twoRowOut G F hG X hG2 p)).Exact := by
  have hmid := (twoRow_mid_shortExact G F hG X hG2 p).exact
  let Smid := ShortComplex.mk
    ((twoRowPageThreeOneIsoFiltration G F X hG2 p).hom ≫
      (twoRowFiltrationCastIso G F X p).hom ≫
      grothendieckFiltrationι G F hG X (p + 1) ((p + 1 : ℕ) : ℤ))
    ((grothendieckFiltrationTopIso G F hG X (p + 1)).inv ≫
      cokernel.π (grothendieckFiltrationMap G F X (p + 1) ((p + 1 : ℕ) : ℤ)) ≫
      (twoRowCokernelIsoPageThreeZero G F X hG2 p).hom)
    (twoRow_mid_zero G F hG X hG2 p)
  let S₁ := ShortComplex.mk (twoRowIn G F hG X hG2 p) (twoRowOut G F hG X hG2 p)
    (twoRowIn_comp_twoRowOut G F hG X hG2 p)
  let S_mid' := ShortComplex.mk (twoRowIn G F hG X hG2 p) Smid.g
    (by
      dsimp only [twoRowIn, Smid]
      have hz := twoRow_mid_zero G F hG X hG2 p
      simp only [Category.assoc] at hz ⊢
      rw [hz, comp_zero, comp_zero, comp_zero])
  let φ₁ : S_mid' ⟶ Smid :=
    { τ₁ := (twoRowRowOneIso G F X p).hom ≫
        (((grothendieckSpectralSequence G F X).page 2 le_rfl).sc'
          ((p : ℤ) + 2, 0) (p, 1) ((p : ℤ) - 2, 2)).pOpcycles ≫
        (twoRowPageThreeOneIsoOpcycles G F X hG2 p).inv
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by dsimp [S_mid', Smid, twoRowIn]; simp only [Category.comp_id, Category.assoc]
      comm₂₃ := by dsimp [S_mid', Smid]; simp only [Category.id_comp, Category.comp_id] }
  let φ₂ : S_mid' ⟶ S₁ :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := (twoRowPageThreeZeroIsoCycles G F X hG2 (p + 1)).hom ≫
        (((grothendieckSpectralSequence G F X).page 2 le_rfl).sc'
          (((p + 1 : ℕ) : ℤ) + 2, -1) (((p + 1 : ℕ) : ℤ), 0)
          (((p + 1 : ℕ) : ℤ) - 2, 1)).iCycles ≫
        (twoRowRowZeroIso G F X (p + 1)).inv
      comm₁₂ := by dsimp [S_mid', S₁]; simp only [Category.id_comp, Category.comp_id]
      comm₂₃ := by
        dsimp [S_mid', S₁, Smid, twoRowOut]
        simp only [Category.id_comp, Category.assoc] }
  have : Epi φ₁.τ₁ := by dsimp [φ₁]; infer_instance
  have : IsIso φ₁.τ₂ := by dsimp [φ₁]; infer_instance
  have : Mono φ₁.τ₃ := by dsimp [φ₁]; infer_instance
  have hmid' : S_mid'.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).2 hmid
  have : Epi φ₂.τ₁ := by dsimp [φ₂]; infer_instance
  have : IsIso φ₂.τ₂ := by dsimp [φ₂]; infer_instance
  have : Mono φ₂.τ₃ := by dsimp [φ₂]; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).1 hmid'

/-- Exactness at `(L_{p + 2} F)(G X)` in the two-row Grothendieck long exact sequence:
`L_{p + 2}(G ⋙ F)(X) ⟶ (L_{p + 2} F)(G X) ⟶ (L_p F)((L₁ G)(X))`. -/
theorem twoRow_exact_out (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    (ShortComplex.mk (twoRowOut G F hG X hG2 (p + 1)) (twoRowDiff G F X p)
      (twoRowOut_comp_twoRowDiff G F hG X hG2 p)).Exact := by
  let E₂ := (grothendieckSpectralSequence G F X).page 2 le_rfl
  let S_ker := E₂.sc' (((p + 2 : ℕ) : ℤ) + 2, -1) (((p + 2 : ℕ) : ℤ), 0)
    (((p + 2 : ℕ) : ℤ) - 2, 1)
  have hker_ex : (ShortComplex.mk S_ker.iCycles S_ker.g S_ker.iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ S_ker.cyclesIsKernel
  have hepi_mid : Epi ((grothendieckFiltrationTopIso G F hG X (p + 2)).inv ≫
      cokernel.π (grothendieckFiltrationMap G F X (p + 2) ((p + 2 : ℕ) : ℤ)) ≫
      (twoRowCokernelIsoPageThreeZero G F X hG2 (p + 1)).hom) :=
    (twoRow_mid_shortExact G F hG X hG2 (p + 1)).epi_g
  have hsub : (((p + 2 : ℕ) : ℤ) - 2) = (p : ℤ) := by omega
  let e_sub : E₂.X (((p + 2 : ℕ) : ℤ) - 2, 1) ≅ E₂.X ((p : ℤ), 1) :=
    eqToIso (congrArg (fun a : ℤ ↦ E₂.X (a, 1)) hsub)
  have hd_sub : E₂.d (((p + 2 : ℕ) : ℤ), 0) (((p + 2 : ℕ) : ℤ) - 2, 1) ≫ e_sub.hom =
      E₂.d (((p + 2 : ℕ) : ℤ), 0) ((p : ℤ), 1) := by
    have haux : ∀ (a : ℤ) (ha : a = (p : ℤ)),
        E₂.d (((p + 2 : ℕ) : ℤ), 0) (a, 1) ≫
          (eqToIso (congrArg (fun b : ℤ ↦ E₂.X (b, 1)) ha)).hom =
        E₂.d (((p + 2 : ℕ) : ℤ), 0) ((p : ℤ), 1) := by
      rintro _ rfl; exact Category.comp_id _
    exact haux (((p + 2 : ℕ) : ℤ) - 2) hsub
  let e₃ : S_ker.X₃ ≅ (F.leftDerived p).obj ((G.leftDerived 1).obj X) :=
    e_sub ≪≫ (twoRowRowOneIso G F X p).symm
  let φ : ShortComplex.mk (twoRowOut G F hG X hG2 (p + 1)) (twoRowDiff G F X p)
        (twoRowOut_comp_twoRowDiff G F hG X hG2 p) ⟶
      ShortComplex.mk S_ker.iCycles S_ker.g S_ker.iCycles_g :=
    { τ₁ := ((grothendieckFiltrationTopIso G F hG X (p + 2)).inv ≫
        cokernel.π (grothendieckFiltrationMap G F X (p + 2) ((p + 2 : ℕ) : ℤ)) ≫
        (twoRowCokernelIsoPageThreeZero G F X hG2 (p + 1)).hom) ≫
        (twoRowPageThreeZeroIsoCycles G F X hG2 (p + 2)).hom
      τ₂ := (twoRowRowZeroIso G F X (p + 2)).hom
      τ₃ := e₃.inv
      comm₁₂ := by
        dsimp only [twoRowOut, S_ker]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl
      comm₂₃ := by
        dsimp only [twoRowDiff, S_ker, e₃, Iso.symm_inv, Iso.trans_inv]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← hd_sub, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rfl }
  have : Epi φ.τ₁ := by dsimp only [φ]; exact epi_comp _ _
  have : IsIso φ.τ₂ := by dsimp only [φ]; infer_instance
  have : Mono φ.τ₃ := by dsimp only [φ]; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hker_ex

/-- Exactness at `(L_p F)((L₁ G)(X))` in the two-row Grothendieck long exact sequence:
`(L_{p + 2} F)(G X) ⟶ (L_p F)((L₁ G)(X)) ⟶ L_{p + 1}(G ⋙ F)(X)`. -/
theorem twoRow_exact_in (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) (p : ℕ) :
    (ShortComplex.mk (twoRowDiff G F X p) (twoRowIn G F hG X hG2 p)
      (twoRowDiff_comp_twoRowIn G F hG X hG2 p)).Exact := by
  let E₂ := (grothendieckSpectralSequence G F X).page 2 le_rfl
  let S_cok := E₂.sc' ((p : ℤ) + 2, 0) (p, 1) ((p : ℤ) - 2, 2)
  have hcok_ex : (ShortComplex.mk S_cok.f S_cok.pOpcycles S_cok.f_pOpcycles).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ S_cok.opcyclesIsCokernel
  have hmono_mid : Mono ((twoRowPageThreeOneIsoFiltration G F X hG2 p).hom ≫
      (twoRowFiltrationCastIso G F X p).hom ≫
      grothendieckFiltrationι G F hG X (p + 1) ((p + 1 : ℕ) : ℤ)) :=
    (twoRow_mid_shortExact G F hG X hG2 p).mono_f
  have hadd : ((p + 2 : ℕ) : ℤ) = (p : ℤ) + 2 := by push_cast; rfl
  let e_add : E₂.X (((p + 2 : ℕ) : ℤ), 0) ≅ E₂.X ((p : ℤ) + 2, 0) :=
    eqToIso (congrArg (fun a : ℤ ↦ E₂.X (a, 0)) hadd)
  have hd_add : e_add.inv ≫ E₂.d (((p + 2 : ℕ) : ℤ), 0) ((p : ℤ), 1) =
      E₂.d ((p : ℤ) + 2, 0) ((p : ℤ), 1) := by
    have haux : ∀ (a : ℤ) (ha : a = (p : ℤ) + 2),
        (eqToIso (congrArg (fun b : ℤ ↦ E₂.X (b, 0)) ha)).inv ≫
          E₂.d (a, 0) ((p : ℤ), 1) =
        E₂.d ((p : ℤ) + 2, 0) ((p : ℤ), 1) := by
      rintro _ rfl; exact Category.id_comp _
    exact haux ((p + 2 : ℕ) : ℤ) hadd
  let e₁ : (F.leftDerived (p + 2)).obj (G.obj X) ≅ S_cok.X₁ :=
    twoRowRowZeroIso G F X (p + 2) ≪≫ e_add
  let φ : ShortComplex.mk S_cok.f S_cok.pOpcycles S_cok.f_pOpcycles ⟶
      ShortComplex.mk (twoRowDiff G F X p) (twoRowIn G F hG X hG2 p)
        (twoRowDiff_comp_twoRowIn G F hG X hG2 p) :=
    { τ₁ := e₁.inv
      τ₂ := (twoRowRowOneIso G F X p).inv
      τ₃ := (twoRowPageThreeOneIsoOpcycles G F X hG2 p).inv ≫
        ((twoRowPageThreeOneIsoFiltration G F X hG2 p).hom ≫
          (twoRowFiltrationCastIso G F X p).hom ≫
          grothendieckFiltrationι G F hG X (p + 1) ((p + 1 : ℕ) : ℤ))
      comm₁₂ := by
        dsimp only [twoRowDiff, S_cok, e₁, Iso.trans_inv]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, hd_add]
        rfl
      comm₂₃ := by
        dsimp only [twoRowIn, S_cok]
        simp only [Iso.inv_hom_id_assoc]
        rfl }
  have : Epi φ.τ₁ := by dsimp only [φ]; infer_instance
  have : IsIso φ.τ₂ := by dsimp only [φ]; infer_instance
  have : Mono φ.τ₃ := by dsimp only [φ]; exact mono_comp _ _
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hcok_ex

/-- At `p = 0`, the outgoing edge map `L₁(G ⋙ F)(X) ⟶ (L₁ F)(G X)` is an epimorphism,
terminating the two-row long exact sequence `⋯ ⟶ L₁(G ⋙ F)(X) ⟶ (L₁ F)(G X) ⟶ 0`. -/
instance epi_twoRowOut_zero (G : A ⥤ B) (F : B ⥤ D)
    [G.Additive] [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteColimits F]
    (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P)) (X : A)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) :
    Epi (twoRowOut G F hG X hG2 0) := by
  let S₀ := ((grothendieckSpectralSequence G F X).page 2 le_rfl).sc'
    (((1 : ℕ) : ℤ) + 2, -1) (((1 : ℕ) : ℤ), 0) (((1 : ℕ) : ℤ) - 2, 1)
  have hz : IsZero S₀.X₃ :=
    twoRow_isZero_pageTwo G F X hG2 (((1 : ℕ) : ℤ) - 2) 1 (Or.inl (by omega))
  have hg0 : S₀.g = 0 := hz.eq_of_tgt _ _
  have : IsIso S₀.iCycles := S₀.isIso_iCycles hg0
  dsimp only [twoRowOut]
  infer_instance

end TwoRowLongExact

end Papers.arxiv_2407_20428
