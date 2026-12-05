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

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape
public import Mathlib.Algebra.Homology.TotalComplex
public import Papers.arxiv_2407_20428.AcyclicResolutions
public import TauCeti.Algebra.Homology.ComplexShape.Signs
public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex

import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Images
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.Biproduct
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.FirstPage
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SpectralObject
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Cartan–Eilenberg resolutions and the first-page bicomplex differential

This module constructs the Cartan–Eilenberg resolution of a non-negatively graded chain complex
in an abelian category with enough projectives, computes the row homology of its image under an
additive functor, and identifies the `d¹`-differential on page 2 of the row-filtration spectral
sequence of a first-quadrant bicomplex with the signed vertical homology map.
-/

public section

namespace Papers.arxiv_2407_20428

open CategoryTheory Limits HomologicalComplex ZeroObject

section CartanEilenberg

/-! ### Cartan–Eilenberg resolutions -/

variable {B : Type*} [Category* B] [Abelian B]

private noncomputable abbrev zeroChainComplex : ChainComplex B ℕ where
  X _ := 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

private noncomputable def zeroProjectiveResolution : ProjectiveResolution (0 : B) where
  complex := zeroChainComplex
  projective _ := inferInstanceAs (Projective (0 : B))
  π := 0
  quasiIso := ⟨fun n ↦ by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h₁ : IsZero ((zeroChainComplex (B := B)).homology n) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_zero B)
    have h₂ : IsZero (((ChainComplex.single₀ B).obj (0 : B)).homology n) := by
      rcases n with _ | n
      · exact ShortComplex.isZero_homology_of_isZero_X₂ _
          ((isZero_zero B).of_iso
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (0 : B)))
      · exact (ChainComplex.exactAt_succ_single_obj (0 : B) n).isZero_homology
    exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩

private noncomputable abbrev ceBoundary (K : ChainComplex B ℕ) (q : ℕ) : B :=
  kernel (K.homologyπ q)

private noncomputable abbrev ceBoundaryPrev (K : ChainComplex B ℕ) : ℕ → B
  | 0 => 0
  | q + 1 => ceBoundary K q

private noncomputable abbrev ceToBoundaryPrev (K : ChainComplex B ℕ) : (q : ℕ) →
    K.X q ⟶ ceBoundaryPrev K q
  | 0 => 0
  | q + 1 => kernel.lift (K.homologyπ q) (K.toCycles (q + 1) q) (by simp)

private noncomputable abbrev ceShortComplexZ (K : ChainComplex B ℕ) (q : ℕ) : ShortComplex B :=
  ShortComplex.mk (kernel.ι (K.homologyπ q)) (K.homologyπ q) (kernel.condition _)

private lemma ceShortComplexZ_shortExact (K : ChainComplex B ℕ) (q : ℕ) :
    (ceShortComplexZ K q).ShortExact :=
  TauCeti.kernelSequence_shortExact (K.homologyπ q)

private lemma iCycles_comp_ceToBoundaryPrev (K : ChainComplex B ℕ) (q : ℕ) :
    K.iCycles q ≫ ceToBoundaryPrev K q = 0 := by
  rcases q with _ | q
  · simp [ceToBoundaryPrev]
  · rw [← cancel_mono (kernel.ι (K.homologyπ q)), Category.assoc, zero_comp, kernel.lift_ι,
      iCycles_toCycles]

private noncomputable abbrev ceShortComplexX (K : ChainComplex B ℕ) (q : ℕ) : ShortComplex B :=
  ShortComplex.mk (K.iCycles q) (ceToBoundaryPrev K q) (iCycles_comp_ceToBoundaryPrev K q)

private lemma ceShortComplexX_shortExact (K : ChainComplex B ℕ) (q : ℕ) :
    (ceShortComplexX K q).ShortExact := by
  rcases q with _ | q
  · have hiso : IsIso (K.iCycles 0) := inferInstanceAs (IsIso K.cycles₀Iso.hom)
    have hzero : IsZero (ceBoundaryPrev K 0) := isZero_zero B
    have hmono : Mono (ceShortComplexX K 0).f := inferInstanceAs (Mono (K.iCycles 0))
    have hepi_f : Epi (ceShortComplexX K 0).f := inferInstanceAs (Epi (K.iCycles 0))
    refine ShortComplex.ShortExact.mk' ?_ hmono (hzero.epi _)
    exact (ShortComplex.exact_iff_epi _ (hzero.eq_of_tgt _ _)).2 hepi_f
  · have hmono : Mono (ceShortComplexX K (q + 1)).f :=
      inferInstanceAs (Mono (K.iCycles (q + 1)))
    have hepi : Epi (ceShortComplexX K (q + 1)).g := by
      have hex : (ShortComplex.mk (K.toCycles (q + 1) q) (K.homologyπ q) (by simp)).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (q + 1) q (by simp))
      exact (ShortComplex.exact_iff_epi_kernel_lift _).1 hex
    have hker : IsLimit (KernelFork.ofι (K.iCycles (q + 1))
        (iCycles_comp_ceToBoundaryPrev K (q + 1))) := by
      have hk := K.cyclesIsKernel (q + 1) q (by simp)
      refine KernelFork.IsLimit.ofι _ _ (fun x hx ↦ hk.lift (KernelFork.ofι x (by
          have hfac : ceToBoundaryPrev K (q + 1) ≫ kernel.ι (K.homologyπ q) ≫ K.iCycles q =
              K.d (q + 1) q := by
            rw [kernel.lift_ι_assoc, toCycles_i]
          rw [← hfac, reassoc_of% hx, zero_comp])))
        (fun _ _ ↦ hk.fac _ WalkingParallelPair.zero)
        (fun x hx m hm ↦ by
          have hfac := hk.fac (KernelFork.ofι x (by
            have hfac' : ceToBoundaryPrev K (q + 1) ≫ kernel.ι (K.homologyπ q) ≫ K.iCycles q =
                K.d (q + 1) q := by
              rw [kernel.lift_ι_assoc, toCycles_i]
            rw [← hfac', reassoc_of% hx, zero_comp])) WalkingParallelPair.zero
          dsimp at hfac
          exact Fork.IsLimit.hom_ext hk (hm.trans hfac.symm))
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hker) hmono hepi

/-- Internal Cartan–Eilenberg resolution data for a chain complex `K : ChainComplex B ℕ`. -/
private structure CEData (K : ChainComplex B ℕ) where
  boundariesRes (q : ℕ) : ProjectiveResolution (ceBoundary K q)
  homologyRes (q : ℕ) : ProjectiveResolution (K.homology q)
  horseshoeZ (q : ℕ) :
    ProjectiveHorseshoe (ceShortComplexZ K q) (boundariesRes q) (homologyRes q)
  horseshoeX (q : ℕ) :
    ProjectiveHorseshoe (ceShortComplexX K q) (horseshoeZ q).res
      (match q with
       | 0 => zeroProjectiveResolution
       | q' + 1 => boundariesRes q')

private noncomputable def ceData [EnoughProjectives B] (K : ChainComplex B ℕ) : CEData K :=
  let PB : (q : ℕ) → ProjectiveResolution (ceBoundary K q) := fun q ↦
    projectiveResolution (ceBoundary K q)
  let PH : (q : ℕ) → ProjectiveResolution (K.homology q) := fun q ↦
    projectiveResolution (K.homology q)
  let HZ : (q : ℕ) → ProjectiveHorseshoe (ceShortComplexZ K q) (PB q) (PH q) := fun q ↦
    projectiveHorseshoe (ceShortComplexZ_shortExact K q) (PB q) (PH q)
  { boundariesRes := PB
    homologyRes := PH
    horseshoeZ := HZ
    horseshoeX := fun q ↦
      projectiveHorseshoe (ceShortComplexX_shortExact K q) (HZ q).res
        (match q with
         | 0 => zeroProjectiveResolution
         | q' + 1 => PB q') }

private noncomputable def CEData.dHor {K : ChainComplex B ℕ} (CE : CEData K) (q : ℕ) :
    (CE.horseshoeX (q + 1)).res.complex ⟶ (CE.horseshoeX q).res.complex :=
  (CE.horseshoeX (q + 1)).snd ≫ (CE.horseshoeZ q).inl ≫ (CE.horseshoeX q).inl

private lemma CEData.dHor_comp {K : ChainComplex B ℕ} (CE : CEData K) (q : ℕ) :
    CE.dHor (q + 1) ≫ CE.dHor q = 0 := by
  dsimp [CEData.dHor]
  simp only [Category.assoc]
  rw [← Category.assoc ((CE.horseshoeX (q + 1)).inl), (CE.horseshoeX (q + 1)).inl_snd,
    zero_comp, comp_zero, comp_zero]

private noncomputable abbrev CEData.complex {K : ChainComplex B ℕ} (CE : CEData K) :
    HomologicalComplex₂ B (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (fun q ↦ (CE.horseshoeX q).res.complex) CE.dHor CE.dHor_comp

private lemma CEData.complex_d {K : ChainComplex B ℕ} (CE : CEData K) (q : ℕ) :
    CE.complex.d (q + 1) q =
      (CE.horseshoeX (q + 1)).snd ≫ (CE.horseshoeZ q).inl ≫ (CE.horseshoeX q).inl :=
  ChainComplex.of_d (fun q ↦ (CE.horseshoeX q).res.complex) CE.dHor q

private lemma CEData.d_comp_π {K : ChainComplex B ℕ} (CE : CEData K) (q : ℕ) :
    CE.complex.d (q + 1) q ≫ (CE.horseshoeX q).res.π =
      (CE.horseshoeX (q + 1)).res.π ≫ (ChainComplex.single₀ B).map (K.d (q + 1) q) := by
  have hπ :
      (CE.horseshoeX (q + 1)).res.π ≫ (ChainComplex.single₀ B).map (ceToBoundaryPrev K (q + 1)) =
        (CE.horseshoeX (q + 1)).snd ≫ (CE.boundariesRes q).π :=
    (CE.horseshoeX (q + 1)).π_g
  rw [CE.complex_d q, Category.assoc, Category.assoc, (CE.horseshoeX q).inl_π,
    ← Category.assoc ((CE.horseshoeZ q).inl), (CE.horseshoeZ q).inl_π]
  simp only [Category.assoc]
  rw [← reassoc_of% hπ]
  simp only [← Functor.map_comp]
  congr 2
  rw [kernel.lift_ι_assoc, toCycles_i]

/-- A Cartan–Eilenberg resolution of a chain complex `K : ChainComplex B ℕ`: a first-quadrant
bicomplex `complex` whose `q`-th column is a projective resolution `colRes q` of `K.X q`,
compatible with the horizontal differentials and resolving the homology `K.homology q` by
`homologyRes q`. -/
structure CartanEilenbergResolution (K : ChainComplex B ℕ) where
  /-- The underlying first-quadrant bicomplex `(complex.X q).X p`. -/
  complex : HomologicalComplex₂ B (ComplexShape.down ℕ) (ComplexShape.down ℕ)
  /-- Projective resolution of `K.X q` equal to column `q` of `complex`. -/
  colRes (q : ℕ) : ProjectiveResolution (K.X q)
  colRes_complex (q : ℕ) : (colRes q).complex = complex.X q
  /-- Projective resolution of `K.homology q`. -/
  homologyRes (q : ℕ) : ProjectiveResolution (K.homology q)
  /-- Horizontal differentials lift the differentials of `K` along the augmentations. -/
  d_comp_π (q : ℕ) :
    complex.d (q + 1) q ≫ eqToHom (colRes_complex q).symm ≫ (colRes q).π =
      eqToHom (colRes_complex (q + 1)).symm ≫ (colRes (q + 1)).π ≫
        (ChainComplex.single₀ B).map (K.d (q + 1) q)

/-- Construction of a Cartan–Eilenberg resolution for any chain complex `K : ChainComplex B ℕ`
in an abelian category with enough projectives. -/
noncomputable def cartanEilenbergResolution [EnoughProjectives B] (K : ChainComplex B ℕ) :
    CartanEilenbergResolution K :=
  let CE := ceData K
  { complex := CE.complex
    colRes := fun q ↦ (CE.horseshoeX q).res
    colRes_complex := fun _ ↦ rfl
    homologyRes := CE.homologyRes
    d_comp_π := fun q ↦ by
      change CE.complex.d (q + 1) q ≫ 𝟙 _ ≫ (CE.horseshoeX q).res.π =
        𝟙 _ ≫ (CE.horseshoeX (q + 1)).res.π ≫ (ChainComplex.single₀ B).map (K.d (q + 1) q)
      simpa only [Category.id_comp] using CE.d_comp_π q }

/-! ### Row homology of `F(P)` for a Cartan–Eilenberg resolution -/

section RowHomology

variable {D : Type*} [Category* D] [Abelian D] (F : B ⥤ D) [F.Additive]

/-- Applying an additive functor `F : B ⥤ D` to a first-quadrant bicomplex. -/
noncomputable abbrev mapBicomplex
    (P : HomologicalComplex₂ B (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :
    HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ((F.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj P

/-- The `p`-th row of a bicomplex `M`. -/
noncomputable abbrev bicomplexRow
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (p : ℕ) :
    ChainComplex D ℕ :=
  ((HomologicalComplex.eval D (ComplexShape.down ℕ) p).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj M

/-- The vertical differential as a chain map from row `p + 1` to row `p`. -/
noncomputable def verticalRowMap
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (p : ℕ) :
    bicomplexRow M (p + 1) ⟶ bicomplexRow M p where
  f q := (M.X q).d (p + 1) p
  comm' := by
    rintro _ q rfl
    exact ((M.d (q + 1) q).comm (p + 1) p).symm

private lemma ce_map_inlX_mono {K : ChainComplex B ℕ} (CE : CEData K) (q p : ℕ) :
    Mono (F.map ((CE.horseshoeX q).inl.f p)) :=
  (((CE.horseshoeX q).degreewiseSplitting p).map F).shortExact.mono_f

private lemma ce_map_sndX_epi {K : ChainComplex B ℕ} (CE : CEData K) (q p : ℕ) :
    Epi (F.map ((CE.horseshoeX q).snd.f p)) :=
  (((CE.horseshoeX q).degreewiseSplitting p).map F).shortExact.epi_g

private lemma ce_map_inlZ_mono {K : ChainComplex B ℕ} (CE : CEData K) (q p : ℕ) :
    Mono (F.map ((CE.horseshoeZ q).inl.f p)) :=
  (((CE.horseshoeZ q).degreewiseSplitting p).map F).shortExact.mono_f

private lemma ce_map_sndZ_epi {K : ChainComplex B ℕ} (CE : CEData K) (q p : ℕ) :
    Epi (F.map ((CE.horseshoeZ q).snd.f p)) :=
  (((CE.horseshoeZ q).degreewiseSplitting p).map F).shortExact.epi_g

private lemma ceRow_d_eq {K : ChainComplex B ℕ} (CE : CEData K) (q p : ℕ) :
    (bicomplexRow (mapBicomplex F CE.complex) p).d (q + 1) q =
      F.map ((CE.horseshoeX (q + 1)).snd.f p) ≫ F.map ((CE.horseshoeZ q).inl.f p) ≫
        F.map ((CE.horseshoeX q).inl.f p) := by
  change F.map ((CE.complex.d (q + 1) q).f p) = _
  rw [CE.complex_d q]
  simp only [HomologicalComplex.comp_f, F.map_comp]

private lemma ceInlX_comp_d_zero {K : ChainComplex B ℕ} (CE : CEData K) (p : ℕ) :
    F.map ((CE.horseshoeX 0).inl.f p) ≫
      (bicomplexRow (mapBicomplex F CE.complex) p).d 0 0 = 0 := by
  rw [(bicomplexRow (mapBicomplex F CE.complex) p).shape 0 0 (by simp), comp_zero]

private lemma ceInlX_comp_d_succ {K : ChainComplex B ℕ} (CE : CEData K) (q p : ℕ) :
    F.map ((CE.horseshoeX (q + 1)).inl.f p) ≫
      (bicomplexRow (mapBicomplex F CE.complex) p).d (q + 1) q = 0 := by
  rw [ceRow_d_eq F CE q p, ← F.map_comp_assoc]
  have h0 : (CE.horseshoeX (q + 1)).inl.f p ≫ (CE.horseshoeX (q + 1)).snd.f p = 0 := by
    rw [← HomologicalComplex.comp_f, (CE.horseshoeX (q + 1)).inl_snd, HomologicalComplex.zero_f]
  rw [h0, F.map_zero, zero_comp]

private noncomputable def ceRowCyclesIso {K : ChainComplex B ℕ} (CE : CEData K) (p q : ℕ) :
    F.obj ((CE.horseshoeZ q).res.complex.X p) ≅
      (bicomplexRow (mapBicomplex F CE.complex) p).cycles q := by
  let R := bicomplexRow (mapBicomplex F CE.complex) p
  rcases q with _ | q
  · have hS0 := (((CE.horseshoeX 0).degreewiseSplitting p).map F).shortExact
    have hzero : IsZero (F.obj (zeroChainComplex.X p)) := F.map_isZero (isZero_zero B)
    have hiso : IsIso (F.map ((CE.horseshoeX 0).inl.f p)) := hS0.isIso_f_iff.2 hzero
    have hker : IsLimit (KernelFork.ofι (F.map ((CE.horseshoeX 0).inl.f p))
        (ceInlX_comp_d_zero F CE p)) :=
      KernelFork.IsLimit.ofι _ _ (fun x _ ↦ x ≫ inv (F.map ((CE.horseshoeX 0).inl.f p)))
        (fun x _ ↦ by simp) (fun x _ m hm ↦ by
          rw [← cancel_mono (F.map ((CE.horseshoeX 0).inl.f p)), hm, Category.assoc,
            IsIso.inv_hom_id, Category.comp_id])
    exact hker.conePointUniqueUpToIso (R.cyclesIsKernel 0 0 (by simp))
  · have hS := (((CE.horseshoeX (q + 1)).degreewiseSplitting p).map F).shortExact
    have : Mono _ := hS.mono_f
    have hmono₁ : Mono (F.map ((CE.horseshoeZ q).inl.f p)) := ce_map_inlZ_mono F CE q p
    have hmono₂ : Mono (F.map ((CE.horseshoeX q).inl.f p)) := ce_map_inlX_mono F CE q p
    have hmono₃ : Mono (F.map ((CE.horseshoeX (q + 1)).inl.f p)) :=
      ce_map_inlX_mono F CE (q + 1) p
    have hker : IsLimit (KernelFork.ofι (F.map ((CE.horseshoeX (q + 1)).inl.f p))
        (ceInlX_comp_d_succ F CE q p)) := by
      have hzero_g : ∀ {W : D} (x : W ⟶ F.obj ((CE.horseshoeX (q + 1)).res.complex.X p)),
          x ≫ R.d (q + 1) q = 0 →
          x ≫ (ShortComplex.mk ((CE.horseshoeX (q + 1)).inl.f p)
            ((CE.horseshoeX (q + 1)).snd.f p)
            (by rw [← HomologicalComplex.comp_f, (CE.horseshoeX (q + 1)).inl_snd,
              HomologicalComplex.zero_f]) |>.map F).g = 0 := fun x hx ↦ by
        rw [ceRow_d_eq F CE q p] at hx
        change x ≫ F.map ((CE.horseshoeX (q + 1)).snd.f p) = 0
        rw [← cancel_mono (F.map ((CE.horseshoeZ q).inl.f p)), zero_comp,
          ← cancel_mono (F.map ((CE.horseshoeX q).inl.f p)), zero_comp]
        simpa [Category.assoc] using hx
      exact KernelFork.IsLimit.ofι _ _
        (fun x hx ↦ hS.exact.lift x (hzero_g x hx))
        (fun x hx ↦ hS.exact.lift_f x (hzero_g x hx))
        (fun x hx m hm ↦ by
          have hlf : hS.exact.lift x (hzero_g x hx) ≫ F.map ((CE.horseshoeX (q + 1)).inl.f p) = x :=
            hS.exact.lift_f x (hzero_g x hx)
          rw [← cancel_mono (F.map ((CE.horseshoeX (q + 1)).inl.f p)), hm, hlf])
    exact hker.conePointUniqueUpToIso (R.cyclesIsKernel (q + 1) q (by simp))

@[reassoc (attr := simp)]
private lemma ceRowCyclesIso_hom_iCycles {K : ChainComplex B ℕ} (CE : CEData K) (p q : ℕ) :
    (ceRowCyclesIso F CE p q).hom ≫ (bicomplexRow (mapBicomplex F CE.complex) p).iCycles q =
      F.map ((CE.horseshoeX q).inl.f p) := by
  rcases q with _ | q <;>
    exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

private lemma ceRow_toCycles_eq {K : ChainComplex B ℕ} (CE : CEData K) (p q : ℕ) :
    (bicomplexRow (mapBicomplex F CE.complex) p).toCycles (q + 1) q =
      F.map ((CE.horseshoeX (q + 1)).snd.f p) ≫ F.map ((CE.horseshoeZ q).inl.f p) ≫
        (ceRowCyclesIso F CE p q).hom := by
  rw [← cancel_mono ((bicomplexRow (mapBicomplex F CE.complex) p).iCycles q)]
  simp only [Category.assoc, toCycles_i, ceRowCyclesIso_hom_iCycles]
  exact ceRow_d_eq F CE q p

private lemma ceRow_toCycles_comp_piZ {K : ChainComplex B ℕ} (CE : CEData K) (p q : ℕ) :
    (bicomplexRow (mapBicomplex F CE.complex) p).toCycles (q + 1) q ≫
      ((ceRowCyclesIso F CE p q).inv ≫ F.map ((CE.horseshoeZ q).snd.f p)) = 0 := by
  rw [ceRow_toCycles_eq F CE p q, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← F.map_comp, ← HomologicalComplex.comp_f, (CE.horseshoeZ q).inl_snd,
    HomologicalComplex.zero_f, F.map_zero, comp_zero]

private noncomputable def ceRowHomologyIsCokernel {K : ChainComplex B ℕ} (CE : CEData K)
    (p q : ℕ) :
    IsColimit (CokernelCofork.ofπ
      ((ceRowCyclesIso F CE p q).inv ≫ F.map ((CE.horseshoeZ q).snd.f p))
      (ceRow_toCycles_comp_piZ F CE p q)) := by
  have hSZ := (((CE.horseshoeZ q).degreewiseSplitting p).map F).shortExact
  have : Epi _ := hSZ.epi_g
  have hepi_sndX : Epi (F.map ((CE.horseshoeX (q + 1)).snd.f p)) :=
    ce_map_sndX_epi F CE (q + 1) p
  have hepi_sndZ : Epi (F.map ((CE.horseshoeZ q).snd.f p)) :=
    ce_map_sndZ_epi F CE q p
  have hzero_f : ∀ {Z : D}
      (g : (bicomplexRow (mapBicomplex F CE.complex) p).cycles q ⟶ Z),
      (bicomplexRow (mapBicomplex F CE.complex) p).toCycles (q + 1) q ≫ g = 0 →
      (ShortComplex.mk ((CE.horseshoeZ q).inl.f p) ((CE.horseshoeZ q).snd.f p)
        (by rw [← HomologicalComplex.comp_f, (CE.horseshoeZ q).inl_snd,
          HomologicalComplex.zero_f]) |>.map F).f ≫
        ((ceRowCyclesIso F CE p q).hom ≫ g) = 0 := fun g hg ↦ by
    rw [ceRow_toCycles_eq F CE p q] at hg
    exact (cancel_epi (F.map ((CE.horseshoeX (q + 1)).snd.f p))).1
      (by simpa [Category.assoc] using hg)
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun g hg ↦ hSZ.exact.desc ((ceRowCyclesIso F CE p q).hom ≫ g) (hzero_f g hg))
    (fun g hg ↦ by
      have hgd : F.map ((CE.horseshoeZ q).snd.f p) ≫
          hSZ.exact.desc ((ceRowCyclesIso F CE p q).hom ≫ g) (hzero_f g hg) =
          (ceRowCyclesIso F CE p q).hom ≫ g := hSZ.exact.g_desc _ _
      rw [Category.assoc, hgd, Iso.inv_hom_id_assoc])
    (fun g hg m hm ↦ by
      have : Epi ((ceRowCyclesIso F CE p q).inv ≫ F.map ((CE.horseshoeZ q).snd.f p)) :=
        inferInstance
      have hgd : F.map ((CE.horseshoeZ q).snd.f p) ≫
          hSZ.exact.desc ((ceRowCyclesIso F CE p q).hom ≫ g) (hzero_f g hg) =
          (ceRowCyclesIso F CE p q).hom ≫ g := hSZ.exact.g_desc _ _
      refine (cancel_epi ((ceRowCyclesIso F CE p q).inv ≫ F.map ((CE.horseshoeZ q).snd.f p))).1 ?_
      rw [hm, Category.assoc, hgd, Iso.inv_hom_id_assoc])

/-- Canonical identification of the `q`-th homology of row `p` of `F(P)` with
`F.obj ((CE.homologyRes q).complex.X p)`. -/
private noncomputable def ceRowHomologyIso {K : ChainComplex B ℕ} (CE : CEData K) (p q : ℕ) :
    (bicomplexRow (mapBicomplex F CE.complex) p).homology q ≅
      F.obj ((CE.homologyRes q).complex.X p) :=
  ((bicomplexRow (mapBicomplex F CE.complex) p).homologyIsCokernel (q + 1) q (by simp))
    |>.coconePointUniqueUpToIso (ceRowHomologyIsCokernel F CE p q)

@[reassoc (attr := simp)]
private lemma ceRowCyclesIso_hom_homologyπ_ceRowHomologyIso_hom {K : ChainComplex B ℕ}
    (CE : CEData K) (p q : ℕ) :
    (ceRowCyclesIso F CE p q).hom ≫
      (bicomplexRow (mapBicomplex F CE.complex) p).homologyπ q ≫
      (ceRowHomologyIso F CE p q).hom = F.map ((CE.horseshoeZ q).snd.f p) := by
  have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((bicomplexRow (mapBicomplex F CE.complex) p).homologyIsCokernel (q + 1) q (by simp))
    (ceRowHomologyIsCokernel F CE p q) WalkingParallelPair.one
  dsimp [ceRowHomologyIso] at hfac ⊢
  rw [hfac, Iso.hom_inv_id_assoc]

private lemma ceRowCyclesIso_vertical_naturality {K : ChainComplex B ℕ} (CE : CEData K) (p q : ℕ) :
    (ceRowCyclesIso F CE (p + 1) q).hom ≫
      HomologicalComplex.cyclesMap (verticalRowMap (mapBicomplex F CE.complex) p) q =
      F.map ((CE.horseshoeZ q).res.complex.d (p + 1) p) ≫ (ceRowCyclesIso F CE p q).hom := by
  rw [← cancel_mono ((bicomplexRow (mapBicomplex F CE.complex) p).iCycles q)]
  simp only [Category.assoc, cyclesMap_i, ceRowCyclesIso_hom_iCycles_assoc,
    ceRowCyclesIso_hom_iCycles]
  dsimp [verticalRowMap]
  rw [← F.map_comp, ← F.map_comp, (CE.horseshoeX q).inl.comm (p + 1) p]

private lemma ceRowHomologyIso_vertical_naturality {K : ChainComplex B ℕ} (CE : CEData K)
    (p q : ℕ) :
    HomologicalComplex.homologyMap (verticalRowMap (mapBicomplex F CE.complex) p) q ≫
      (ceRowHomologyIso F CE p q).hom =
      (ceRowHomologyIso F CE (p + 1) q).hom ≫ F.map ((CE.homologyRes q).complex.d (p + 1) p) := by
  rw [← cancel_epi ((bicomplexRow (mapBicomplex F CE.complex) (p + 1)).homologyπ q),
    ← cancel_epi (ceRowCyclesIso F CE (p + 1) q).hom,
    HomologicalComplex.homologyπ_naturality_assoc,
    reassoc_of% (ceRowCyclesIso_vertical_naturality F CE p q),
    ceRowCyclesIso_hom_homologyπ_ceRowHomologyIso_hom,
    ceRowCyclesIso_hom_homologyπ_ceRowHomologyIso_hom_assoc,
    ← F.map_comp, ← F.map_comp, (CE.horseshoeZ q).snd.comm (p + 1) p]

/-- Canonical identification of the `q`-th homology of row `p` of `F(P)` for the constructed
Cartan–Eilenberg resolution `P = cartanEilenbergResolution K` with
`F.obj (((cartanEilenbergResolution K).homologyRes q).complex.X p)`. -/
noncomputable def cartanEilenbergRowHomologyIso [EnoughProjectives B]
    (K : ChainComplex B ℕ) (p q : ℕ) :
    (bicomplexRow (mapBicomplex F (cartanEilenbergResolution K).complex) p).homology q ≅
      F.obj (((cartanEilenbergResolution K).homologyRes q).complex.X p) :=
  ceRowHomologyIso F (ceData K) p q

/-- Naturality of `cartanEilenbergRowHomologyIso` with respect to the vertical differential. -/
lemma cartanEilenbergRowHomologyIso_vertical_naturality [EnoughProjectives B]
    (K : ChainComplex B ℕ) (p q : ℕ) :
    HomologicalComplex.homologyMap
        (verticalRowMap (mapBicomplex F (cartanEilenbergResolution K).complex) p) q ≫
        (cartanEilenbergRowHomologyIso F K p q).hom =
      (cartanEilenbergRowHomologyIso F K (p + 1) q).hom ≫
        F.map (((cartanEilenbergResolution K).homologyRes q).complex.d (p + 1) p) :=
  ceRowHomologyIso_vertical_naturality F (ceData K) p q

end RowHomology

end CartanEilenberg

section BicomplexFirstPageDiff

/-! ### First-page differential of the row-filtration spectral sequence of a bicomplex -/

variable {D : Type*} [Category* D] [Abelian D]

private lemma isZero_totalRow_X
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (s n : ℕ) (hn : n < s) : IsZero ((M.totalRow s).X n) := by
  induction s generalizing M n with
  | zero => omega
  | succ s ih =>
    rcases n with _ | n
    · exact (M.rowsSucc.totalRow s).isZero_extend_X (ComplexShape.embeddingDownNatAdd 1) 0
        (fun _ ↦ by simp)
    · exact (ih M.rowsSucc n (by omega)).of_iso
        ((M.rowsSucc.totalRow s).extendXIso (ComplexShape.embeddingDownNatAdd 1)
          (ComplexShape.embeddingDownNatAdd_f 1 n))

private lemma totalRowXIso_inv_d
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (s q : ℕ) :
    (M.totalRowXIso s (q + 1)).inv ≫ (M.totalRow s).d ((q + 1) + s) (q + s) =
      (bicomplexRow M s).d (q + 1) q ≫ (M.totalRowXIso s q).inv := by
  have hmono_ι : Mono (M.totalRowι s) := (M.totalRowShortComplex_shortExact s).mono_f
  have hmono_f : Mono ((M.totalRowι s).f (q + s)) :=
    (HomologicalComplex.eval D (ComplexShape.down ℕ) (q + s)).map_mono (M.totalRowι s)
  rw [← cancel_mono ((M.totalRowι s).f (q + s)), Category.assoc, Category.assoc,
    HomologicalComplex₂.totalRowXIso_inv_totalRowι_f, ← (M.totalRowι s).comm,
    HomologicalComplex₂.totalRowXIso_inv_totalRowι_f_assoc,
    ← HomologicalComplex₂.ιTotal_toTotalRowsGE_f M s (q + 1) s ((q + 1) + s) le_rfl rfl,
    Category.assoc, (M.toTotalRowsGE s).comm, HomologicalComplex₂.total_d,
    Preadditive.comp_add_assoc, Preadditive.add_comp,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  have hd2_zero :
      M.d₂ (ComplexShape.down ℕ) (q + 1) s (q + s) ≫ (M.toTotalRowsGE s).f (q + s) = 0 := by
    rcases s with _ | s'
    · rw [M.d₂_eq_zero _ _ _ _ (by simp), zero_comp]
    · rw [M.d₂_eq _ (q + 1) (ComplexShape.down_mk (s' + 1) s' rfl) (q + (s' + 1)) (by simp; omega),
        Linear.units_smul_comp, Category.assoc,
        M.ιTotal_toTotalRowsGE_f_of_lt (s' + 1) (q + 1) s' (q + (s' + 1)) (by omega) (by omega),
        comp_zero, smul_zero]
  rw [hd2_zero, add_zero,
    M.d₁_eq _ (ComplexShape.down_mk (q + 1) q rfl) s (q + s) (by simp)]
  change (ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (q + 1, s) • ((bicomplexRow M s).d (q + 1) q ≫
        M.ιTotal (ComplexShape.down ℕ) q s (q + s) rfl)) ≫ (M.toTotalRowsGE s).f (q + s) = _
  simp [Category.assoc]

private lemma rowExtendIsoTotalRow_d_aux
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (s n m m' : ℕ) (hm : m + s = n) (hm' : m' + s = n + 1) :
    (M.totalRowXIso s m').inv ≫ ((M.totalRow s).XIsoOfEq hm').hom ≫ (M.totalRow s).d (n + 1) n =
      (bicomplexRow M s).d m' m ≫ (M.totalRowXIso s m).inv ≫
        ((M.totalRow s).XIsoOfEq hm).hom := by
  have hm_eq : m' = m + 1 := by omega
  subst hm_eq hm
  have hd : ∀ (k : ℕ) (hk : (m + 1) + s = k),
      ((M.totalRow s).XIsoOfEq hk).hom ≫ (M.totalRow s).d k (m + s) =
        (M.totalRow s).d ((m + 1) + s) (m + s) := by
    rintro _ rfl; simp
  rw [hd (m + s + 1) hm', HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.comp_id]
  exact totalRowXIso_inv_d M s m

/-- Chain isomorphism identifying the `s`-shifted row `s` with `M.totalRow s`, whose component at
`q + s` is `(M.totalRowXIso s q).inv`. -/
private noncomputable def rowExtendIsoTotalRow
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (s : ℕ) :
    (bicomplexRow M s).extend (ComplexShape.embeddingDownNatAdd s) ≅ M.totalRow s :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      if h : s ≤ n then
        ((bicomplexRow M s).extendXIso (ComplexShape.embeddingDownNatAdd s)
          ((ComplexShape.embeddingDownNatAdd_f s (n - s)).trans (by omega))) ≪≫
        (M.totalRowXIso s (n - s)).symm ≪≫
        (M.totalRow s).XIsoOfEq (by omega)
      else
        ((bicomplexRow M s).isZero_extend_X (ComplexShape.embeddingDownNatAdd s) n
          (fun k hk ↦ by simp at hk; omega)).iso (isZero_totalRow_X M s n (by omega)))
    (by
      rintro _ n rfl
      by_cases h : s ≤ n
      · have h' : s ≤ n + 1 := by omega
        simp only [h, h', dite_true, Iso.trans_hom, Iso.symm_hom]
        rw [HomologicalComplex.extend_d_eq (bicomplexRow M s) (ComplexShape.embeddingDownNatAdd s)
          (i := n + 1 - s) (j := n - s)
          ((ComplexShape.embeddingDownNatAdd_f s (n + 1 - s)).trans (by omega))
          ((ComplexShape.embeddingDownNatAdd_f s (n - s)).trans (by omega))]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        congr 1
        exact rowExtendIsoTotalRow_d_aux M s n (n - s) (n + 1 - s) (by omega) (by omega)
      · exact (isZero_totalRow_X M s n (by omega)).eq_of_tgt _ _)

private lemma rowExtendIsoTotalRow_hom_f_aux
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (s q m : ℕ) (hm : m = q) (hf : (ComplexShape.embeddingDownNatAdd s).f m = q + s)
    (he : m + s = q + s) :
    ((bicomplexRow M s).extendXIso (ComplexShape.embeddingDownNatAdd s) hf ≪≫
        (M.totalRowXIso s m).symm ≪≫ (M.totalRow s).XIsoOfEq he).hom =
      ((bicomplexRow M s).extendXIso (ComplexShape.embeddingDownNatAdd s)
        (ComplexShape.embeddingDownNatAdd_f s q)).hom ≫ (M.totalRowXIso s q).inv := by
  subst hm
  simp

private lemma rowExtendIsoTotalRow_hom_f
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (s q : ℕ) :
    (rowExtendIsoTotalRow M s).hom.f (q + s) =
      ((bicomplexRow M s).extendXIso (ComplexShape.embeddingDownNatAdd s)
        (ComplexShape.embeddingDownNatAdd_f s q)).hom ≫ (M.totalRowXIso s q).inv := by
  dsimp [rowExtendIsoTotalRow]
  simp only [Nat.le_add_left, dite_true]
  exact rowExtendIsoTotalRow_hom_f_aux M s q (q + s - s) (Nat.add_sub_cancel q s) _ _

/-- Transparent identification of `(M.totalRow s).homology (q + s)` with
`(bicomplexRow M s).homology q` built from `rowExtendIsoTotalRow`. -/
private noncomputable def totalRowToRowHomologyIso
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (s q : ℕ) :
    (M.totalRow s).homology (q + s) ≅ (bicomplexRow M s).homology q :=
  HomologicalComplex.homologyMapIso (rowExtendIsoTotalRow M s).symm (q + s) ≪≫
    (bicomplexRow M s).extendHomologyIso (ComplexShape.embeddingDownNatAdd s)
      (ComplexShape.embeddingDownNatAdd_f s q)

/-- Transparent identification of the first page of `M.rowFiltrationSpectralSequence` with
the row homology of `M`. -/
noncomputable def rowFiltrationFirstPageIso
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (p : ℤ) (s k : ℕ) (hp : p + 2 * s + k = 0) :
    (M.rowFiltrationSpectralSequence.page 2 le_rfl).X (p, s) ≅ (bicomplexRow M s).homology k :=
  CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, s) s (s + 1) rfl rfl (p + s) rfl ≪≫
    HomologicalComplex.homologyMapIso (M.rowFiltrationGradedIso s) (p + s) ≪≫
    (M.totalRow s).extendHomologyIso ComplexShape.embeddingDownNat (j := k + s)
      (by simp; omega) ≪≫
    totalRowToRowHomologyIso M s k

private lemma extend_liftCycles_homologyπ {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} (K : HomologicalComplex D c) (e : c.Embedding c')
    {j k : ι} {j' k' : ι'} (hj : e.f j = j') (hk : c.next j = k) (hk' : c'.next j' = k')
    {A : D} (w : A ⟶ K.X j) (hw : w ≫ K.d j k = 0)
    (hw' : (w ≫ (K.extendXIso e hj).inv) ≫ (K.extend e).d j' k' = 0) :
    (K.extend e).liftCycles (w ≫ (K.extendXIso e hj).inv) k' hk' hw' ≫
        (K.extend e).homologyπ j' ≫ (K.extendHomologyIso e hj).hom =
      K.liftCycles w k hk hw ≫ K.homologyπ j := by
  rw [HomologicalComplex.homologyπ_extendHomologyIso_hom, ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.iCycles j), Category.assoc, HomologicalComplex.extendCyclesIso_hom_iCycles,
    HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private lemma totalRow_liftCycles_homologyπ
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (s q : ℕ) {A : D} (w : A ⟶ (M.X q).X s)
    (hw : w ≫ (bicomplexRow M s).d q ((ComplexShape.down ℕ).next q) = 0)
    (hw' : (w ≫ (M.totalRowXIso s q).inv) ≫
      (M.totalRow s).d (q + s) ((ComplexShape.down ℕ).next (q + s)) = 0) :
    (M.totalRow s).liftCycles (w ≫ (M.totalRowXIso s q).inv) _ rfl hw' ≫
        (M.totalRow s).homologyπ (q + s) ≫ (totalRowToRowHomologyIso M s q).hom =
      (bicomplexRow M s).liftCycles w _ rfl hw ≫ (bicomplexRow M s).homologyπ q := by
  dsimp only [totalRowToRowHomologyIso, Iso.trans_hom]
  rw [HomologicalComplex.homologyMapIso_hom, Iso.symm_hom,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  have hinv_f : (w ≫ (M.totalRowXIso s q).inv) ≫ (rowExtendIsoTotalRow M s).inv.f (q + s) =
      w ≫ ((bicomplexRow M s).extendXIso (ComplexShape.embeddingDownNatAdd s)
        (ComplexShape.embeddingDownNatAdd_f s q)).inv := by
    rw [← cancel_mono ((rowExtendIsoTotalRow M s).hom.f (q + s)), Category.assoc,
      ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id,
      Category.assoc, rowExtendIsoTotalRow_hom_f, Iso.inv_hom_id_assoc]
  have hw_d : (w ≫ (M.totalRowXIso s q).inv) ≫
      (M.totalRow s).d (q + s) ((ComplexShape.down ℕ).next (q + s)) ≫
        (rowExtendIsoTotalRow M s).inv.f ((ComplexShape.down ℕ).next (q + s)) = 0 := by
    rw [← Category.assoc, hw', zero_comp]
  have hw_ext : (w ≫ ((bicomplexRow M s).extendXIso (ComplexShape.embeddingDownNatAdd s)
      (ComplexShape.embeddingDownNatAdd_f s q)).inv) ≫
      ((bicomplexRow M s).extend (ComplexShape.embeddingDownNatAdd s)).d (q + s)
        ((ComplexShape.down ℕ).next (q + s)) = 0 := by
    rw [← hinv_f, Category.assoc, (rowExtendIsoTotalRow M s).inv.comm]; exact hw_d
  have hl_eq : ((bicomplexRow M s).extend (ComplexShape.embeddingDownNatAdd s)).liftCycles
      ((w ≫ (M.totalRowXIso s q).inv) ≫ (rowExtendIsoTotalRow M s).inv.f (q + s)) _ rfl
      (by rw [Category.assoc, (rowExtendIsoTotalRow M s).inv.comm]; exact hw_d) =
    ((bicomplexRow M s).extend (ComplexShape.embeddingDownNatAdd s)).liftCycles
      (w ≫ ((bicomplexRow M s).extendXIso (ComplexShape.embeddingDownNatAdd s)
        (ComplexShape.embeddingDownNatAdd_f s q)).inv) _ rfl hw_ext := by
    rw [← cancel_mono (((bicomplexRow M s).extend (ComplexShape.embeddingDownNatAdd s)).iCycles
      (q + s)), HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hinv_f]
  rw [hl_eq]
  exact extend_liftCycles_homologyπ (bicomplexRow M s) (ComplexShape.embeddingDownNatAdd s)
    (ComplexShape.embeddingDownNatAdd_f s q) rfl rfl w hw hw_ext

/-- Cast from `M.rowFiltration b` to `CochainComplex.filtrationEInt M.rowFiltration (b : EInt)`
followed by `(filtrationFunctorObjIso ...).inv`. -/
private noncomputable def rowFiltrationToObj
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (b : ℤ) :
    (M.rowFiltration b : CochainComplex D ℤ) ⟶
      (CochainComplex.filtrationFunctor M.rowFiltration M.monotone_rowFiltration).obj (b : EInt) :=
  (Subobject.isoOfEq _ _ (CochainComplex.filtrationEInt_coe M.rowFiltration b).symm).hom ≫
    (CochainComplex.filtrationFunctorObjIso M.rowFiltration M.monotone_rowFiltration (b : EInt)).inv

@[reassoc (attr := simp)]
private lemma rowFiltrationToObj_comp_arrow
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (b : ℤ) :
    rowFiltrationToObj M b ≫
      CochainComplex.filtrationFunctorArrow M.rowFiltration M.monotone_rowFiltration (b : EInt) =
      (M.rowFiltration b).arrow := by
  change ((Subobject.isoOfEq _ _ (CochainComplex.filtrationEInt_coe M.rowFiltration b).symm).hom ≫
      (CochainComplex.filtrationFunctorObjIso M.rowFiltration M.monotone_rowFiltration
        (b : EInt)).inv) ≫
      (CochainComplex.filtrationFunctorObjIso M.rowFiltration M.monotone_rowFiltration
        (b : EInt)).hom ≫
      (CochainComplex.filtrationEInt M.rowFiltration (b : EInt)).arrow =
    (M.rowFiltration b).arrow
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact Subobject.ofLE_arrow _

private lemma lift_rowFiltration_graded_eq
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (s q : ℕ) {A : D} (w : A ⟶ (M.X q).X s)
    (g : (M.X q).X s ⟶ (M.rowFiltration ((s : ℤ) + 1) : CochainComplex D ℤ).X (-((q + s : ℕ) : ℤ)))
    (hg : g ≫ (M.rowFiltration ((s : ℤ) + 1)).arrow.f (-((q + s : ℕ) : ℤ)) =
      M.ιTotal (ComplexShape.down ℕ) q s (q + s) rfl ≫
        ((M.total (ComplexShape.down ℕ)).extendXIso ComplexShape.embeddingDownNat (by simp)).inv) :
    (w ≫ g ≫ (rowFiltrationToObj M ((s : ℤ) + 1)).f (-((q + s : ℕ) : ℤ)) ≫
      (cokernel.π ((CochainComplex.filtrationFunctor M.rowFiltration M.monotone_rowFiltration).map
        (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : (s : ℤ) = s) rfl)))).f
        (-((q + s : ℕ) : ℤ))) ≫
      (M.rowFiltrationGradedIso s).hom.f (-((q + s : ℕ) : ℤ)) =
    w ≫ (M.totalRowXIso s q).inv ≫
      ((M.totalRow s).extendXIso ComplexShape.embeddingDownNat (by simp)).inv := by
  let n : ℤ := -((q + s : ℕ) : ℤ)
  have hmono_ι : Mono (HomologicalComplex.extendMap (M.totalRowι s)
      ComplexShape.embeddingDownNat) :=
    ((M.totalRowShortComplex_shortExact s).extend ComplexShape.embeddingDownNat).mono_f
  have hmono_f : Mono ((HomologicalComplex.extendMap (M.totalRowι s)
      ComplexShape.embeddingDownNat).f n) :=
    (HomologicalComplex.eval D (ComplexShape.up ℤ) n).map_mono
      (HomologicalComplex.extendMap (M.totalRowι s) ComplexShape.embeddingDownNat)
  change _ ≫ (M.rowFiltrationGradedIso s).hom.f n =
    w ≫ (M.totalRowXIso s q).inv ≫
      ((M.totalRow s).extendXIso ComplexShape.embeddingDownNat (by simp [n])).inv
  rw [← cancel_mono ((HomologicalComplex.extendMap (M.totalRowι s)
    ComplexShape.embeddingDownNat).f n)]
  have hπ := HomologicalComplex.congr_hom (M.π_rowFiltrationGradedIso_hom_totalRowι s) n
  have harr := HomologicalComplex.congr_hom (rowFiltrationToObj_comp_arrow M ((s : ℤ) + 1)) n
  change ((rowFiltrationToObj M ((s : ℤ) + 1)).f n ≫
      ((CochainComplex.filtrationFunctorObjIso M.rowFiltration M.monotone_rowFiltration
        (((s : ℤ) + 1 : ℤ) : EInt)).hom ≫
      (CochainComplex.filtrationEInt M.rowFiltration (((s : ℤ) + 1 : ℤ) : EInt)).arrow).f n) =
    (M.rowFiltration ((s : ℤ) + 1)).arrow.f n at harr
  simp only [HomologicalComplex.comp_f, Category.assoc] at hπ harr ⊢
  rw [hπ, reassoc_of% harr, reassoc_of% hg,
    HomologicalComplex.extendMap_f (M.toTotalRowsGE s) ComplexShape.embeddingDownNat
      (i := q + s) (i' := n) (by simp [n]),
    HomologicalComplex.extendMap_f (M.totalRowι s) ComplexShape.embeddingDownNat
      (i := q + s) (i' := n) (by simp [n]),
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
    HomologicalComplex₂.ιTotal_toTotalRowsGE_f_assoc M s q s (q + s) le_rfl rfl,
    HomologicalComplex₂.totalRowXIso_inv_totalRowι_f_assoc]

private lemma graded_liftCycles_homologyπ
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (s q : ℕ) {A : D} (w : A ⟶ (M.X q).X s)
    (hw : w ≫ (bicomplexRow M s).d q ((ComplexShape.down ℕ).next q) = 0)
    (n' : ℤ) (hn' : -((q + s : ℕ) : ℤ) + 1 = n')
    (x : A ⟶ (cokernel ((CochainComplex.filtrationFunctor M.rowFiltration
      M.monotone_rowFiltration).map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
        (rfl : (s : ℤ) = s) rfl)))).X (-((q + s : ℕ) : ℤ)))
    (hx : x ≫ (cokernel ((CochainComplex.filtrationFunctor M.rowFiltration
      M.monotone_rowFiltration).map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
        (rfl : (s : ℤ) = s) rfl)))).d (-((q + s : ℕ) : ℤ)) n' = 0)
    (hxe : x ≫ (M.rowFiltrationGradedIso s).hom.f (-((q + s : ℕ) : ℤ)) =
      w ≫ (M.totalRowXIso s q).inv ≫
        ((M.totalRow s).extendXIso ComplexShape.embeddingDownNat (by simp)).inv) :
    (cokernel ((CochainComplex.filtrationFunctor M.rowFiltration M.monotone_rowFiltration).map
        (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : (s : ℤ) = s) rfl)))).liftCycles
        x n' (by simpa using hn') hx ≫
        (cokernel ((CochainComplex.filtrationFunctor M.rowFiltration M.monotone_rowFiltration).map
          (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : (s : ℤ) = s) rfl)))).homologyπ
          (-((q + s : ℕ) : ℤ)) ≫
        HomologicalComplex.homologyMap (M.rowFiltrationGradedIso s).hom (-((q + s : ℕ) : ℤ)) ≫
        ((M.totalRow s).extendHomologyIso ComplexShape.embeddingDownNat (j := q + s)
          (by simp)).hom ≫
        (totalRowToRowHomologyIso M s q).hom =
      (bicomplexRow M s).liftCycles w _ rfl hw ≫ (bicomplexRow M s).homologyπ q := by
  subst hn'
  have hw'_cyc : (w ≫ (M.totalRowXIso s q).inv) ≫
      (M.totalRow s).d (q + s) ((ComplexShape.down ℕ).next (q + s)) = 0 := by
    by_cases hqs : q + s = 0
    · have hrel : ¬ (ComplexShape.down ℕ).Rel (q + s) ((ComplexShape.down ℕ).next (q + s)) := by
        rw [hqs]; simp
      rw [(M.totalRow s).shape _ _ hrel, comp_zero]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hqs
      have hnext : (ComplexShape.down ℕ).next (q + s) = m := by rw [hm]; simp
      have hext := HomologicalComplex.extend_d_eq (M.totalRow s) ComplexShape.embeddingDownNat
        (i := q + s) (j := m) (i' := -((q + s : ℕ) : ℤ)) (j' := -((q + s : ℕ) : ℤ) + 1)
        (by simp) (by simp; omega)
      have hmono_k : Mono (((M.totalRow s).extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f m = -((q + s : ℕ) : ℤ) + 1 by
            simp; omega)).inv) := inferInstance
      have h1 : (w ≫ (M.totalRowXIso s q).inv) ≫ (M.totalRow s).d (q + s) m ≫
          ((M.totalRow s).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f m = -((q + s : ℕ) : ℤ) + 1 by
              simp; omega)).inv =
          (w ≫ (M.totalRowXIso s q).inv ≫
            ((M.totalRow s).extendXIso ComplexShape.embeddingDownNat (by simp)).inv) ≫
            ((M.totalRow s).extend ComplexShape.embeddingDownNat).d
              (-((q + s : ℕ) : ℤ)) (-((q + s : ℕ) : ℤ) + 1) := by
        rw [hext, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      rw [hnext, ← cancel_mono (((M.totalRow s).extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f m = -((q + s : ℕ) : ℤ) + 1 by
            simp; omega)).inv),
        zero_comp, Category.assoc, h1, ← hxe, Category.assoc,
        (M.rowFiltrationGradedIso s).hom.comm, reassoc_of% hx, zero_comp]
  have hxd : (x ≫ (M.rowFiltrationGradedIso s).hom.f (-((q + s : ℕ) : ℤ))) ≫
      ((M.totalRow s).extend ComplexShape.embeddingDownNat).d
        (-((q + s : ℕ) : ℤ)) (-((q + s : ℕ) : ℤ) + 1) = 0 := by
    rw [Category.assoc, (M.rowFiltrationGradedIso s).hom.comm, reassoc_of% hx, zero_comp]
  have hw_ext : ((w ≫ (M.totalRowXIso s q).inv) ≫
      ((M.totalRow s).extendXIso ComplexShape.embeddingDownNat (by simp)).inv) ≫
      ((M.totalRow s).extend ComplexShape.embeddingDownNat).d
        (-((q + s : ℕ) : ℤ)) (-((q + s : ℕ) : ℤ) + 1) = 0 := by
    rw [Category.assoc w, ← hxe]; exact hxd
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  have h1 := extend_liftCycles_homologyπ (M.totalRow s) ComplexShape.embeddingDownNat
    (j := q + s) (k := (ComplexShape.down ℕ).next (q + s))
    (j' := -((q + s : ℕ) : ℤ)) (k' := -((q + s : ℕ) : ℤ) + 1) (by simp) rfl (by simp)
    (w ≫ (M.totalRowXIso s q).inv) hw'_cyc hw_ext
  have hl_eq : ((M.totalRow s).extend ComplexShape.embeddingDownNat).liftCycles
      (x ≫ (M.rowFiltrationGradedIso s).hom.f (-((q + s : ℕ) : ℤ))) (-((q + s : ℕ) : ℤ) + 1)
      (by simp) hxd =
    ((M.totalRow s).extend ComplexShape.embeddingDownNat).liftCycles
      ((w ≫ (M.totalRowXIso s q).inv) ≫
        ((M.totalRow s).extendXIso ComplexShape.embeddingDownNat (by simp)).inv)
      (-((q + s : ℕ) : ℤ) + 1) (by simp) hw_ext := by
    rw [← cancel_mono (((M.totalRow s).extend ComplexShape.embeddingDownNat).iCycles
      (-((q + s : ℕ) : ℤ))), HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i,
      hxe, Category.assoc]
  rw [hl_eq, ← Category.assoc, ← Category.assoc, Category.assoc _
      (((M.totalRow s).extend ComplexShape.embeddingDownNat).homologyπ _), h1,
    Category.assoc, totalRow_liftCycles_homologyπ M s q w hw hw'_cyc]

private lemma rowFiltrationFirstPageIso_eq
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (p : ℤ) (s k : ℕ) (hp : p + 2 * s + k = 0) (n : ℤ) (hn : n = p + s) :
    rowFiltrationFirstPageIso M p s k hp =
      CochainComplex.spectralSequenceFirstPageXIsoCokernel
        (CochainComplex.filtrationFunctor M.rowFiltration M.monotone_rowFiltration)
        (p, s) s ((s : ℤ) + 1) rfl rfl n hn ≪≫
      HomologicalComplex.homologyMapIso (M.rowFiltrationGradedIso s) n ≪≫
      (M.totalRow s).extendHomologyIso ComplexShape.embeddingDownNat (j := k + s)
        (by simp [hn]; omega) ≪≫
      totalRowToRowHomologyIso M s k := by
  subst hn
  rfl

private lemma cokernelSequence_δ_comp_π {K₁ K₂ K₃ : CochainComplex D ℤ}
    (a : K₁ ⟶ K₂) (b : K₂ ⟶ K₃) [Mono b] (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (TauCeti.cokernelSequence_shortExact b).δ n₀ n₁ (by simpa using h) ≫
        HomologicalComplex.homologyMap (cokernel.π a) n₁ =
      (TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact a b).δ n₀ n₁
        (by simpa using h) := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (TauCeti.cokernelSequenceToSnakeInputL₃ a b)
    (TauCeti.cokernelSequence_shortExact b)
    (TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact a b)
    n₀ n₁ (by simpa using h)
  rw [TauCeti.cokernelSequenceToSnakeInputL₃_τ₁,
    TauCeti.cokernelSequenceToSnakeInputL₃_τ₃] at hnat
  have hid : HomologicalComplex.homologyMap (𝟙 (ShortComplex.cokernelSequence b).X₃) n₀ = 𝟙 _ :=
    HomologicalComplex.homologyMap_id _ _
  exact hnat.trans ((congrArg (· ≫ _) hid).trans (Category.id_comp _))

/-- Identification of the `d¹`-differential on page 2 of `M.rowFiltrationSpectralSequence` with
the signed vertical homology map under `rowFiltrationFirstPageIso`. -/
lemma rowFiltrationSpectralSequence_page_two_d
    (M : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (q s : ℕ) :
    (M.rowFiltrationSpectralSequence.page 2 le_rfl).d
        (-(q : ℤ) - 2 * ((s + 1 : ℕ) : ℤ), ((s + 1 : ℕ) : ℤ))
        (-(q : ℤ) - 2 * (s : ℤ), (s : ℤ)) =
      (rowFiltrationFirstPageIso M (-(q : ℤ) - 2 * ((s + 1 : ℕ) : ℤ)) (s + 1) q
          (by omega)).hom ≫
        (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (q, s + 1) • HomologicalComplex.homologyMap (verticalRowMap M s) q) ≫
        (rowFiltrationFirstPageIso M (-(q : ℤ) - 2 * (s : ℤ)) s q
          (by omega)).inv := by
  let Φ := CochainComplex.filtrationFunctor M.rowFiltration M.monotone_rowFiltration
  let a₁ : ℤ := -(q : ℤ) - 2 * ((s + 1 : ℕ) : ℤ)
  let a₀ : ℤ := -(q : ℤ) - 2 * (s : ℤ)
  let n₀ : ℤ := -((q + (s + 1) : ℕ) : ℤ)
  let n₁ : ℤ := -((q + s : ℕ) : ℤ)
  have hs1 : ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 := by push_cast; rfl
  let f : ((s : ℤ) : EInt) ⟶ (((s : ℤ) + 1 : ℤ) : EInt) :=
    homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : (s : ℤ) = s) rfl)
  let g : (((s : ℤ) + 1 : ℤ) : EInt) ⟶ ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt) :=
    homOfLE (by rw [← hs1]; exact CochainComplex.coe_le_coe_of_eq_add_one rfl rfl)
  let g' : (((s + 1 : ℕ) : ℤ) : EInt) ⟶ ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt) :=
    homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : ((s + 1 : ℕ) : ℤ) = (s + 1 : ℕ)) rfl)
  have hrel : (ComplexShape.up' ((2 : ℤ), (1 - 2 : ℤ))).Rel
      (a₁, ((s + 1 : ℕ) : ℤ)) (a₀, (s : ℤ)) := by
    simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq, a₁, a₀]
    omega
  have hn₀_deg : n₀ = a₁ + ((s + 1 : ℕ) : ℤ) := by simp only [n₀, a₁]; omega
  have hn₁_deg : n₁ = a₀ + (s : ℤ) := by simp only [n₁, a₀]; omega
  have hn₀₁ : n₀ + 1 = n₁ := by simp only [n₀, n₁]; omega
  let iso_n₀ := CochainComplex.spectralSequenceFirstPageXIsoCokernel Φ (a₁, ((s + 1 : ℕ) : ℤ))
    ((s + 1 : ℕ) : ℤ) (((s + 1 : ℕ) : ℤ) + 1) rfl rfl n₀ hn₀_deg
  let iso_n₁ := CochainComplex.spectralSequenceFirstPageXIsoCokernel Φ (a₀, (s : ℤ))
    (s : ℤ) ((s : ℤ) + 1) rfl rfl n₁ hn₁_deg
  let e_s1 : (((s : ℤ) + 1 : ℤ) : EInt) ≅ (((s + 1 : ℕ) : ℤ) : EInt) :=
    eqToIso (congrArg WithBotTop.coe hs1.symm)
  let hS_b := TauCeti.cokernelSequence_shortExact (Φ.map g)
  let hL₃ := TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact (Φ.map f) (Φ.map g)
  let δ_b : (cokernel (Φ.map g)).homology n₀ ⟶ (Φ.obj (((s : ℤ) + 1 : ℤ) : EInt)).homology n₁ :=
    hS_b.δ n₀ n₁ (by simpa using hn₀₁)
  let δ_L₃ : (cokernel (Φ.map g)).homology n₀ ⟶ (cokernel (Φ.map f)).homology n₁ :=
    hL₃.δ n₀ n₁ (by simpa using hn₀₁)
  let e_cok : cokernel (Φ.map g') ≅ cokernel (Φ.map g) :=
    cokernel.mapIso (Φ.map g') (Φ.map g) (Φ.mapIso e_s1).symm (Iso.refl _)
      (by simp only [Iso.symm_hom, Functor.mapIso_inv, Iso.refl_hom, Category.comp_id,
        ← Functor.map_comp]; rfl)
  have hd_spec :
      (M.rowFiltrationSpectralSequence.page 2 le_rfl).d (a₁, ((s + 1 : ℕ) : ℤ)) (a₀, (s : ℤ)) =
        iso_n₀.hom ≫ HomologicalComplex.homologyMap e_cok.hom n₀ ≫ δ_L₃ ≫ iso_n₁.inv := by
    have hkey := (Iso.eq_comp_inv _).2
      (CochainComplex.spectralObject_δ_comp_spectralObjectHIsoCokernel_hom Φ f g n₀ n₁ hn₀₁)
    have h1 := Abelian.SpectralObject.spectralSequence_first_page_d_eq
      (CochainComplex.spectralObject Φ) Abelian.SpectralObject.coreE₂Cohomological
      (a₁, ((s + 1 : ℕ) : ℤ)) (a₀, (s : ℤ)) hrel
      ((s : ℤ) : EInt) (((s : ℤ) + 1 : ℤ) : EInt) ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp)
      n₀ n₁ (by simpa using hn₀_deg) hn₀₁
    have hiso₀ : iso_n₀.hom ≫ HomologicalComplex.homologyMap e_cok.hom n₀ =
        ((CochainComplex.spectralObject Φ).spectralSequenceFirstPageXIso
          Abelian.SpectralObject.coreE₂Cohomological (a₁, ((s + 1 : ℕ) : ℤ))
          (((s : ℤ) + 1 : ℤ) : EInt) ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)
          (by simp) (by simp) n₀ (by simpa using hn₀_deg)).hom ≫
        (CochainComplex.spectralObjectHIsoCokernel Φ g n₀).hom := by
      have h_eq : ∀ (b : ℤ) (hb : b = ((s + 1 : ℕ) : ℤ)),
          let g₁ : (b : EInt) ⟶ ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt) :=
            homOfLE (by rw [hb]; exact CochainComplex.coe_le_coe_of_eq_add_one rfl rfl)
          let e₁ : (b : EInt) ≅ (((s + 1 : ℕ) : ℤ) : EInt) := eqToIso (congrArg WithBotTop.coe hb)
          let ec : cokernel (Φ.map g') ≅ cokernel (Φ.map g₁) :=
            cokernel.mapIso (Φ.map g') (Φ.map g₁) (Φ.mapIso e₁).symm (Iso.refl _)
              (by simp only [Iso.symm_hom, Functor.mapIso_inv, Iso.refl_hom, Category.comp_id,
                ← Functor.map_comp]; rfl)
          iso_n₀.hom ≫ HomologicalComplex.homologyMap ec.hom n₀ =
          ((CochainComplex.spectralObject Φ).spectralSequenceFirstPageXIso
            Abelian.SpectralObject.coreE₂Cohomological (a₁, ((s + 1 : ℕ) : ℤ))
            (b : EInt) ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)
            (by simp [hb]) (by simp) n₀ (by simpa using hn₀_deg)).hom ≫
          (CochainComplex.spectralObjectHIsoCokernel Φ g₁ n₀).hom := by
        rintro _ rfl
        dsimp only
        have hec : (cokernel.mapIso (Φ.map g') (Φ.map g') (Φ.mapIso (eqToIso rfl)).symm
            (Iso.refl _) (by simp)).hom = 𝟙 (cokernel (Φ.map g')) := by
          apply coequalizer.hom_ext
          simp
        rw [hec, HomologicalComplex.homologyMap_id, Category.comp_id]
        exact congrArg Iso.hom (CochainComplex.spectralSequenceFirstPageXIsoCokernel_eq Φ
          (a₁, ((s + 1 : ℕ) : ℤ)) ((s + 1 : ℕ) : ℤ) (((s + 1 : ℕ) : ℤ) + 1) rfl rfl n₀ hn₀_deg)
      exact h_eq ((s : ℤ) + 1) hs1.symm
    have hiso₁ : iso_n₁.inv =
        (CochainComplex.spectralObjectHIsoCokernel Φ f n₁).inv ≫
        ((CochainComplex.spectralObject Φ).spectralSequenceFirstPageXIso
          Abelian.SpectralObject.coreE₂Cohomological (a₀, (s : ℤ))
          ((s : ℤ) : EInt) (((s : ℤ) + 1 : ℤ) : EInt)
          (by simp) (by simp) n₁ (by simpa using hn₁_deg)).inv :=
      congrArg Iso.inv (CochainComplex.spectralSequenceFirstPageXIsoCokernel_eq Φ
        (a₀, (s : ℤ)) (s : ℤ) ((s : ℤ) + 1) rfl rfl n₁ hn₁_deg)
    rw [← Category.assoc, hiso₀, hiso₁, h1, hkey]
    simp only [Category.assoc]
    congr 1
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have hnat' : δ_b ≫ HomologicalComplex.homologyMap (cokernel.π (Φ.map f)) n₁ = δ_L₃ :=
    cokernelSequence_δ_comp_π (Φ.map f) (Φ.map g) n₀ n₁ hn₀₁
  have hd_reduce :
      iso_n₀.inv ≫ (M.rowFiltrationSpectralSequence.page 2 le_rfl).d
          (a₁, ((s + 1 : ℕ) : ℤ)) (a₀, (s : ℤ)) ≫ iso_n₁.hom =
        HomologicalComplex.homologyMap e_cok.hom n₀ ≫ δ_b ≫
          HomologicalComplex.homologyMap (cokernel.π (Φ.map f)) n₁ := by
    rw [hd_spec, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hnat']
  let e_src : (cokernel (Φ.map g')).homology n₀ ≅ (bicomplexRow M (s + 1)).homology q :=
    HomologicalComplex.homologyMapIso (M.rowFiltrationGradedIso (s + 1)) n₀ ≪≫
      (M.totalRow (s + 1)).extendHomologyIso ComplexShape.embeddingDownNat (j := q + (s + 1))
        (by simp [n₀]) ≪≫
      totalRowToRowHomologyIso M (s + 1) q
  let e_tgt : (cokernel (Φ.map f)).homology n₁ ≅ (bicomplexRow M s).homology q :=
    HomologicalComplex.homologyMapIso (M.rowFiltrationGradedIso s) n₁ ≪≫
      (M.totalRow s).extendHomologyIso ComplexShape.embeddingDownNat (j := q + s)
        (by simp [n₁]) ≪≫
      totalRowToRowHomologyIso M s q
  have hmain_raw :
      HomologicalComplex.homologyMap e_cok.hom n₀ ≫ δ_b ≫
          HomologicalComplex.homologyMap (cokernel.π (Φ.map f)) n₁ ≫ e_tgt.hom =
        e_src.hom ≫
          (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
            (q, s + 1) • HomologicalComplex.homologyMap (verticalRowMap M s) q) := by
    rw [← cancel_epi e_src.inv, ← cancel_epi ((bicomplexRow M (s + 1)).homologyπ q),
      Iso.inv_hom_id_assoc]
    let A := (bicomplexRow M (s + 1)).cycles q
    let z : A ⟶ (M.X q).X (s + 1) := (bicomplexRow M (s + 1)).iCycles q
    let ε := ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (q, s + 1)
    obtain ⟨l₁, hl₁⟩ := M.exists_lift_ιTotal_rowFiltration (((s + 1 : ℕ) : ℤ) + 1) q (s + 1)
      (q + (s + 1)) (by omega) rfl
    obtain ⟨l₀, hl₀⟩ := M.exists_lift_ιTotal_rowFiltration ((s : ℤ) + 1) q s (q + s)
      (by omega) rfl
    let x₂ : A ⟶ (Φ.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).X n₀ :=
      z ≫ l₁ ≫ (rowFiltrationToObj M (((s + 1 : ℕ) : ℤ) + 1)).f n₀
    let x₃' : A ⟶ (cokernel (Φ.map g')).X n₀ := x₂ ≫ (cokernel.π (Φ.map g')).f n₀
    let x₃ : A ⟶ (cokernel (Φ.map g)).X n₀ := x₂ ≫ (cokernel.π (Φ.map g)).f n₀
    let x₁ : A ⟶ (Φ.obj (((s : ℤ) + 1 : ℤ) : EInt)).X n₁ :=
      (ε • (z ≫ (M.X q).d (s + 1) s)) ≫ l₀ ≫ (rowFiltrationToObj M ((s : ℤ) + 1)).f n₁
    have hx₃_eq : x₃' ≫ e_cok.hom.f n₀ = x₃ := by
      dsimp only [x₃', x₃, e_cok]
      rw [Category.assoc, ← HomologicalComplex.comp_f]
      congr 1
      have hπ : cokernel.π (Φ.map g') ≫
          (cokernel.mapIso (Φ.map g') (Φ.map g) (Φ.mapIso e_s1).symm (Iso.refl _)
            (by simp only [Iso.symm_hom, Functor.mapIso_inv, Iso.refl_hom, Category.comp_id,
              ← Functor.map_comp]; rfl)).hom = cokernel.π (Φ.map g) := by
        simp [cokernel.mapIso]
      exact HomologicalComplex.congr_hom hπ n₀
    have hx₁ : x₁ ≫ (Φ.map g).f n₁ =
        x₂ ≫ (Φ.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).d n₀ n₁ := by
      have hmono_arr : Mono ((CochainComplex.filtrationFunctorArrow M.rowFiltration
          M.monotone_rowFiltration ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).f n₁) := by
        have : Mono ((CochainComplex.filtrationEInt M.rowFiltration
            ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).arrow.f n₁) :=
          (HomologicalComplex.eval D (ComplexShape.up ℤ) n₁).map_mono _
        have : Mono (((CochainComplex.filtrationFunctorObjIso M.rowFiltration
            M.monotone_rowFiltration ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).hom).f n₁) :=
          inferInstance
        change Mono (((CochainComplex.filtrationFunctorObjIso M.rowFiltration
            M.monotone_rowFiltration ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).hom).f n₁ ≫
          (CochainComplex.filtrationEInt M.rowFiltration
            ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).arrow.f n₁)
        infer_instance
      rw [← cancel_mono ((CochainComplex.filtrationFunctorArrow M.rowFiltration
          M.monotone_rowFiltration ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).f n₁)]
      have hcomm_arr : (Φ.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).d n₀ n₁ ≫
            (CochainComplex.filtrationFunctorArrow M.rowFiltration M.monotone_rowFiltration
              ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).f n₁ =
          (CochainComplex.filtrationFunctorArrow M.rowFiltration M.monotone_rowFiltration
            ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).f n₀ ≫
            ((M.total (ComplexShape.down ℕ)).extend ComplexShape.embeddingDownNat).d n₀ n₁ :=
        ((CochainComplex.filtrationFunctorArrow M.rowFiltration M.monotone_rowFiltration
          ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).comm n₀ n₁).symm
      rw [Category.assoc, ← HomologicalComplex.comp_f,
        CochainComplex.filtrationFunctor_map_comp_arrow, Category.assoc x₂, hcomm_arr]
      have harr₀ := HomologicalComplex.congr_hom (rowFiltrationToObj_comp_arrow M ((s : ℤ) + 1)) n₁
      have harr₁ := HomologicalComplex.congr_hom
        (rowFiltrationToObj_comp_arrow M (((s + 1 : ℕ) : ℤ) + 1)) n₀
      rw [HomologicalComplex.comp_f] at harr₀ harr₁
      dsimp only [x₁, x₂]
      rw [Category.assoc, Category.assoc, harr₀, hl₀, Category.assoc, Category.assoc,
        reassoc_of% harr₁, reassoc_of% hl₁,
        HomologicalComplex.extend_d_eq (M.total (ComplexShape.down ℕ))
        ComplexShape.embeddingDownNat (i := q + (s + 1)) (j := q + s) (by simp [n₀]) (by simp [n₁])]
      simp only [Iso.inv_hom_id_assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
        Preadditive.add_comp, HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
      have hd1_zero : z ≫ M.d₁ (ComplexShape.down ℕ) q (s + 1) (q + s) = 0 := by
        rcases q with _ | q'
        · rw [M.d₁_eq_zero _ _ _ _ (by simp), comp_zero]
        · have hz : z ≫ (M.d (q' + 1) q').f (s + 1) = 0 :=
            (bicomplexRow M (s + 1)).iCycles_d (q' + 1) q'
          rw [M.d₁_eq _ (ComplexShape.down_mk (q' + 1) q' rfl) (s + 1) ((q' + 1) + s)
              (by simp; omega),
            Linear.comp_units_smul, ← Category.assoc, hz, zero_comp, smul_zero]
      rw [reassoc_of% hd1_zero, zero_comp, zero_add,
        M.d₂_eq _ q (ComplexShape.down_mk (s + 1) s rfl) (q + s) (by simp),
        Linear.units_smul_comp, Linear.units_smul_comp, Linear.comp_units_smul,
        Category.assoc, Category.assoc]
    have hx₃ : x₃ ≫ (cokernel (Φ.map g)).d n₀ n₁ = 0 := by
      dsimp only [x₃]
      rw [Category.assoc, (cokernel.π (Φ.map g)).comm n₀ n₁, ← Category.assoc, ← hx₁,
        Category.assoc, ← HomologicalComplex.comp_f, cokernel.condition,
        HomologicalComplex.zero_f, comp_zero]
    have hx₃' : x₃' ≫ (cokernel (Φ.map g')).d n₀ n₁ = 0 := by
      have hm : Mono (e_cok.hom.f n₁) := inferInstance
      rw [← cancel_mono (e_cok.hom.f n₁), zero_comp, Category.assoc, ← e_cok.hom.comm,
        reassoc_of% hx₃_eq, hx₃]
    have hx₁_d : x₁ ≫ (Φ.obj (((s : ℤ) + 1 : ℤ) : EInt)).d n₁ (n₁ + 1) = 0 := by
      have hm : Mono ((Φ.map g).f (n₁ + 1)) :=
        (HomologicalComplex.eval D (ComplexShape.up ℤ) (n₁ + 1)).map_mono (Φ.map g)
      rw [← cancel_mono ((Φ.map g).f (n₁ + 1)), Category.assoc, ← (Φ.map g).comm,
        reassoc_of% hx₁, HomologicalComplex.d_comp_d, comp_zero, zero_comp]
    have hx₁_π_d : (x₁ ≫ (cokernel.π (Φ.map f)).f n₁) ≫ (cokernel (Φ.map f)).d n₁ (n₁ + 1) = 0 := by
      rw [Category.assoc, (cokernel.π (Φ.map f)).comm, reassoc_of% hx₁_d, zero_comp]
    have hδ : (cokernel (Φ.map g)).liftCycles x₃ n₁ (by simpa using hn₀₁) hx₃ ≫
        (cokernel (Φ.map g)).homologyπ n₀ ≫ δ_b =
      (Φ.obj (((s : ℤ) + 1 : ℤ) : EInt)).liftCycles x₁ (n₁ + 1) (by simp) hx₁_d ≫
        (Φ.obj (((s : ℤ) + 1 : ℤ) : EInt)).homologyπ n₁ :=
      hS_b.δ_eq n₀ n₁ (by simpa using hn₀₁) x₃ hx₃ x₂ rfl x₁ hx₁ (n₁ + 1) (by simp)
    have hδ' : (cokernel (Φ.map g')).liftCycles x₃' n₁ (by simpa using hn₀₁) hx₃' ≫
        (cokernel (Φ.map g')).homologyπ n₀ ≫ HomologicalComplex.homologyMap e_cok.hom n₀ ≫
        δ_b ≫ HomologicalComplex.homologyMap (cokernel.π (Φ.map f)) n₁ =
      (cokernel (Φ.map f)).liftCycles (x₁ ≫ (cokernel.π (Φ.map f)).f n₁) (n₁ + 1) (by simp)
        hx₁_π_d ≫ (cokernel (Φ.map f)).homologyπ n₁ := by
      have hc : (cokernel (Φ.map g')).liftCycles x₃' n₁ (by simpa using hn₀₁) hx₃' ≫
          HomologicalComplex.cyclesMap e_cok.hom n₀ =
        (cokernel (Φ.map g)).liftCycles x₃ n₁ (by simpa using hn₀₁) hx₃ := by
        rw [← cancel_mono ((cokernel (Φ.map g)).iCycles n₀), Category.assoc,
          HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
          HomologicalComplex.liftCycles_i, hx₃_eq]
      rw [HomologicalComplex.homologyπ_naturality_assoc, reassoc_of% hc,
        reassoc_of% hδ, HomologicalComplex.homologyπ_naturality,
        HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
    have hlhs_cyc : (cokernel (Φ.map g')).liftCycles x₃' n₁ (by simpa using hn₀₁) hx₃' ≫
        (cokernel (Φ.map g')).homologyπ n₀ ≫ e_src.hom = (bicomplexRow M (s + 1)).homologyπ q := by
      have hxe₁ : x₃' ≫ (M.rowFiltrationGradedIso (s + 1)).hom.f n₀ =
          z ≫ (M.totalRowXIso (s + 1) q).inv ≫
            ((M.totalRow (s + 1)).extendXIso ComplexShape.embeddingDownNat (by simp [n₀])).inv := by
        simpa only [x₃', x₂, Category.assoc] using
          lift_rowFiltration_graded_eq M (s + 1) q z l₁ hl₁
      have h := graded_liftCycles_homologyπ M (s + 1) q z ((bicomplexRow M (s + 1)).iCycles_d q _)
        n₁ hn₀₁ x₃' hx₃' hxe₁
      have hid_z : (bicomplexRow M (s + 1)).liftCycles z _ rfl
          ((bicomplexRow M (s + 1)).iCycles_d q _) = 𝟙 A := by
        rw [← cancel_mono ((bicomplexRow M (s + 1)).iCycles q),
          HomologicalComplex.liftCycles_i, Category.id_comp]
      rw [hid_z, Category.id_comp] at h
      simpa only [e_src, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, Category.assoc]
        using h
    have hpre : (bicomplexRow M (s + 1)).homologyπ q ≫ e_src.inv =
        (cokernel (Φ.map g')).liftCycles x₃' n₁ (by simpa using hn₀₁) hx₃' ≫
          (cokernel (Φ.map g')).homologyπ n₀ := by
      rw [← hlhs_cyc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hw_cyc : (ε • (z ≫ (M.X q).d (s + 1) s)) ≫
        (bicomplexRow M s).d q ((ComplexShape.down ℕ).next q) = 0 := by
      rw [Linear.units_smul_comp, Category.assoc]
      have hcomm : (M.X q).d (s + 1) s ≫ (bicomplexRow M s).d q ((ComplexShape.down ℕ).next q) =
          (bicomplexRow M (s + 1)).d q ((ComplexShape.down ℕ).next q) ≫
            (verticalRowMap M s).f ((ComplexShape.down ℕ).next q) :=
        (verticalRowMap M s).comm q ((ComplexShape.down ℕ).next q)
      rw [hcomm, ← Category.assoc, (bicomplexRow M (s + 1)).iCycles_d q _, zero_comp, smul_zero]
    have hrhs_cyc := graded_liftCycles_homologyπ M s q (ε • (z ≫ (M.X q).d (s + 1) s)) hw_cyc
      (n₁ + 1) rfl (x₁ ≫ (cokernel.π (Φ.map f)).f n₁) hx₁_π_d (by
        simpa only [x₁, Category.assoc] using
          lift_rowFiltration_graded_eq M s q (ε • (z ≫ (M.X q).d (s + 1) s)) l₀ hl₀)
    rw [reassoc_of% hpre, reassoc_of% hδ']
    have hrhs_cyc' : (cokernel (Φ.map f)).liftCycles (x₁ ≫ (cokernel.π (Φ.map f)).f n₁)
          (n₁ + 1) (by simp) hx₁_π_d ≫ (cokernel (Φ.map f)).homologyπ n₁ ≫ e_tgt.hom =
        (bicomplexRow M s).liftCycles (ε • (z ≫ (M.X q).d (s + 1) s)) _ rfl hw_cyc ≫
          (bicomplexRow M s).homologyπ q := by
      simpa only [e_tgt, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, Category.assoc]
        using hrhs_cyc
    rw [hrhs_cyc', Linear.comp_units_smul, HomologicalComplex.homologyπ_naturality]
    refine (congrArg (· ≫ (bicomplexRow M s).homologyπ q) ?_).trans (Linear.units_smul_comp _ _ _)
    rw [← cancel_mono ((bicomplexRow M s).iCycles q), HomologicalComplex.liftCycles_i,
      Linear.units_smul_comp, HomologicalComplex.cyclesMap_i]
    rfl
  have hfp₁ : (rowFiltrationFirstPageIso M a₁ (s + 1) q (by dsimp [a₁]; omega)).hom =
      iso_n₀.hom ≫ e_src.hom := by
    rw [rowFiltrationFirstPageIso_eq M a₁ (s + 1) q (by dsimp [a₁]; omega) n₀ hn₀_deg]
    rfl
  have hfp₀ : (rowFiltrationFirstPageIso M a₀ s q (by dsimp [a₀]; omega)).inv =
      e_tgt.inv ≫ iso_n₁.inv := by
    rw [rowFiltrationFirstPageIso_eq M a₀ s q (by dsimp [a₀]; omega) n₁ hn₁_deg]
    rfl
  change (M.rowFiltrationSpectralSequence.page 2 le_rfl).d (a₁, ((s + 1 : ℕ) : ℤ)) (a₀, (s : ℤ)) =
    (rowFiltrationFirstPageIso M a₁ (s + 1) q (by dsimp [a₁]; omega)).hom ≫
      (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (q, s + 1) • HomologicalComplex.homologyMap (verticalRowMap M s) q) ≫
      (rowFiltrationFirstPageIso M a₀ s q (by dsimp [a₀]; omega)).inv
  rw [hfp₁, hfp₀]
  calc (M.rowFiltrationSpectralSequence.page 2 le_rfl).d (a₁, ((s + 1 : ℕ) : ℤ)) (a₀, (s : ℤ))
      = iso_n₀.hom ≫ (iso_n₀.inv ≫
          (M.rowFiltrationSpectralSequence.page 2 le_rfl).d (a₁, ((s + 1 : ℕ) : ℤ)) (a₀, (s : ℤ)) ≫
          iso_n₁.hom) ≫ iso_n₁.inv := by simp only [Category.assoc, Iso.hom_inv_id_assoc,
            Iso.hom_inv_id, Category.comp_id]
    _ = iso_n₀.hom ≫ (HomologicalComplex.homologyMap e_cok.hom n₀ ≫ δ_b ≫
          HomologicalComplex.homologyMap (cokernel.π (Φ.map f)) n₁) ≫
          iso_n₁.inv := by rw [hd_reduce]
    _ = iso_n₀.hom ≫ (HomologicalComplex.homologyMap e_cok.hom n₀ ≫ δ_b ≫
          HomologicalComplex.homologyMap (cokernel.π (Φ.map f)) n₁ ≫
          e_tgt.hom) ≫ e_tgt.inv ≫ iso_n₁.inv := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (iso_n₀.hom ≫ e_src.hom) ≫
          (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
            (q, s + 1) • HomologicalComplex.homologyMap (verticalRowMap M s) q) ≫
          (e_tgt.inv ≫ iso_n₁.inv) := by rw [hmain_raw]; simp only [Category.assoc]

end BicomplexFirstPageDiff

end Papers.arxiv_2407_20428
