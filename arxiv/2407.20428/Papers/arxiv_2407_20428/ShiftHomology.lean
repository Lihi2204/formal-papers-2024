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

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Papers.arxiv_2407_20428.CategoryModules
public import Papers.arxiv_2407_20428.FIMModules
public import Papers.arxiv_2407_20428.RhoBounds

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.LinearAlgebra.Isomorphisms
import Papers.arxiv_2407_20428.AcyclicResolutions
import Papers.arxiv_2407_20428.GrothendieckSpectral
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Shift Homology, Church's Long Exact Sequence, and Base Regularity Bounds

Formalizes Sections 3.2 and 3.3 of Gan and Ta (`gt-v2_4.tex`), together with the two base
vanishing/regularity theorems over $\mathrm{FI}$ and $\mathrm{FI}^m$ used in the main proof:
* Left derived functors of `cokerShift i` (Lemma 3.4):
  `leftDerivedCokerShiftOneIso` and `isZero_leftDerivedCokerShift_of_ge_two`.
* Commutation of `cHomologyZero` with `cokerShift i` (Lemma 3.5):
  `shift_tildeSubmodule_eq` and `cHomologyZeroCompCokerShiftIso`.
* Church's long exact sequence for `kerShift`, `shiftFunctor`, `cokerShift` and their direct sums
  `totalKer`, `totalShift`, `totalCoker` (Theorem 3.6), together with the
  resulting homological degree bounds.
* Finite-degree regularity bound $\mathrm{reg}(V) \le \deg(V)$ (Corollary 3.7):
  `fimReg_le_fimDeg_of_lt_top`.
* Higher homology vanishing from $H_1(Q) = 0$ and $t_0(Q) < \infty$ (Li–Yu Theorem 1.3):
  `isZero_cHomology_succ_of_isZero_one`.
* Base case $m = 1$ of the regularity bound (Church–Ellenberg Theorem A): `fimReg_le_rho_one`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace Papers.arxiv_2407_20428

universe u

variable {k : Type u} [CommRing k] {m : ℕ}

/-! ### Section 1: Left derived functors of `cokerShift i` (Lemma 3.4) -/

section LeftDerivedCokerShift

/-- For a right-exact additive functor `F` and a short exact sequence `0 ⟶ U ⟶ P ⟶ V ⟶ 0`
with `P` projective, `(F.leftDerived 1).obj V ≅ kernel (F.map S.f)`. -/
private def leftDerivedOneIsoKernelOfProj {B D : Type*} [Category* B] [Category* D]
    [Abelian B] [HasProjectiveResolutions B] [Abelian D]
    (F : B ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    {S : ShortComplex B} (hS : S.ShortExact) [Projective S.X₂] :
    (F.leftDerived 1).obj S.X₃ ≅ kernel (F.map S.f) := by
  let P₁ := projectiveResolution S.X₁
  let P₃ := projectiveResolution S.X₃
  let H := projectiveHorseshoe hS P₁ P₃
  let FS := (ShortComplex.mk H.inl H.snd H.inl_snd).map
    (F.mapHomologicalComplex (ComplexShape.down ℕ))
  have hFS : FS.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
      ((H.degreewiseSplitting p).map F).shortExact
  have hP1 : IsZero (FS.X₂.homology 1) :=
    (Functor.isZero_leftDerived_obj_projective_succ F 0 S.X₂).of_iso
      (H.res.isoLeftDerivedObj F 1).symm
  have hex₃ := hFS.homology_exact₃ 1 0 (by simp)
  have hex₁ := hFS.homology_exact₁ 1 0 (by simp)
  let δ := hFS.δ 1 0 (by simp)
  have : Mono δ := hex₃.mono_g (hP1.eq_of_src _ _)
  let eKerH : FS.X₃.homology 1 ≅ kernel (HomologicalComplex.homologyMap FS.f 0) :=
    IsLimit.conePointUniqueUpToIso hex₁.fIsKernel (limit.isLimit _)
  have h0 : H.inl.f 0 ≫ H.res.π.f 0 = P₁.π.f 0 ≫ S.f := by
    have := congrArg (fun φ ↦ φ.f 0) H.inl_π
    simpa using this
  have hnat_f := ProjectiveResolution.isoLeftDerivedObj_hom_naturality S.f P₁ H.res H.inl h0 F 0
  let p₁0 : (F.leftDerived 0).obj S.X₁ ≅ FS.X₁.homology 0 := P₁.isoLeftDerivedObj F 0
  let p₂0 : (F.leftDerived 0).obj S.X₂ ≅ FS.X₂.homology 0 := H.res.isoLeftDerivedObj F 0
  have hnat' : HomologicalComplex.homologyMap FS.f 0 ≫ p₂0.inv =
      p₁0.inv ≫ (F.leftDerived 0).map S.f := by
    rw [← cancel_epi p₁0.hom, Iso.hom_inv_id_assoc]
    have hnat_eq : (F.leftDerived 0).map S.f ≫ p₂0.hom =
        p₁0.hom ≫ HomologicalComplex.homologyMap FS.f 0 := hnat_f
    rw [← Category.assoc, ← hnat_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let e₁ : FS.X₁.homology 0 ≅ F.obj S.X₁ := p₁0.symm ≪≫ F.leftDerivedZeroIsoSelf.app S.X₁
  let e₂ : FS.X₂.homology 0 ≅ F.obj S.X₂ := p₂0.symm ≪≫ F.leftDerivedZeroIsoSelf.app S.X₂
  have hsq : HomologicalComplex.homologyMap FS.f 0 ≫ e₂.hom = e₁.hom ≫ F.map S.f := by
    dsimp only [e₁, e₂, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, hnat', Category.assoc, Category.assoc]
    exact congrArg (p₁0.inv ≫ ·) (F.leftDerivedZeroIsoSelf.hom.naturality S.f)
  exact P₃.isoLeftDerivedObj F 1 ≪≫ eKerH ≪≫
    kernel.mapIso (HomologicalComplex.homologyMap FS.f 0) (F.map S.f) e₁ e₂ hsq

/-- Dimension shifting for `p + 2` along a short exact sequence `0 ⟶ U ⟶ P ⟶ V ⟶ 0`
with `P` projective. -/
private def leftDerivedAddTwoIsoOfProj {B D : Type*} [Category* B] [Category* D]
    [Abelian B] [HasProjectiveResolutions B] [Abelian D]
    (F : B ⥤ D) [F.Additive]
    {S : ShortComplex B} (hS : S.ShortExact) [Projective S.X₂] (p : ℕ) :
    (F.leftDerived (p + 2)).obj S.X₃ ≅ (F.leftDerived (p + 1)).obj S.X₁ := by
  let P₁ := projectiveResolution S.X₁
  let P₃ := projectiveResolution S.X₃
  let H := projectiveHorseshoe hS P₁ P₃
  let FS := (ShortComplex.mk H.inl H.snd H.inl_snd).map
    (F.mapHomologicalComplex (ComplexShape.down ℕ))
  have hFS : FS.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun q ↦
      ((H.degreewiseSplitting q).map F).shortExact
  have hP2 : IsZero (FS.X₂.homology (p + 2)) :=
    (Functor.isZero_leftDerived_obj_projective_succ F (p + 1) S.X₂).of_iso
      (H.res.isoLeftDerivedObj F (p + 2)).symm
  have hP1 : IsZero (FS.X₂.homology (p + 1)) :=
    (Functor.isZero_leftDerived_obj_projective_succ F p S.X₂).of_iso
      (H.res.isoLeftDerivedObj F (p + 1)).symm
  have hex₃ := hFS.homology_exact₃ (p + 2) (p + 1) (by simp)
  have hex₁ := hFS.homology_exact₁ (p + 2) (p + 1) (by simp)
  let δ := hFS.δ (p + 2) (p + 1) (by simp)
  have hmono : Mono δ := hex₃.mono_g (hP2.eq_of_src _ _)
  have hepi : Epi δ := hex₁.epi_f (hP1.eq_of_tgt _ _)
  have hIso : IsIso δ := isIso_of_mono_of_epi δ
  exact P₃.isoLeftDerivedObj F (p + 2) ≪≫ @asIso _ _ _ _ δ hIso ≪≫
    (P₁.isoLeftDerivedObj F (p + 1)).symm

/-- Snake lemma applied to `0 ⟶ U ⟶ P ⟶ V ⟶ 0` and its shift by `Σ_i` when `P` is projective:
`K_i(V) ≅ kernel (D_i(U) ⟶ D_i(P))`. -/
private def kerShiftIsoKernelCokerShiftOfProj (i : Fin m)
    {S : ShortComplex (CMod k (FIM m))} (hS : S.ShortExact) [Projective S.X₂] :
    (kerShift (k := k) i).obj S.X₃ ≅ kernel ((cokerShift (k := k) i).map S.f) := by
  let L₁ := S
  let L₂ := S.map (shiftFunctor (k := k) i)
  have hL₂ : L₂.ShortExact := hS.map_of_exact (shiftFunctor (k := k) i)
  let v₁₂ : L₁ ⟶ L₂ :=
    { τ₁ := (shiftNat (k := k) i).app S.X₁
      τ₂ := (shiftNat (k := k) i).app S.X₂
      τ₃ := (shiftNat (k := k) i).app S.X₃
      comm₁₂ := (shiftNat_naturality i S.f).symm
      comm₂₃ := (shiftNat_naturality i S.g).symm }
  let L₀ : ShortComplex (CMod k (FIM m)) :=
    ShortComplex.mk ((kerShift (k := k) i).map S.f) ((kerShift (k := k) i).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])
  let L₃ : ShortComplex (CMod k (FIM m)) :=
    ShortComplex.mk ((cokerShift (k := k) i).map S.f) ((cokerShift (k := k) i).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])
  let v₀₁ : L₀ ⟶ L₁ :=
    { τ₁ := kerShiftι i S.X₁
      τ₂ := kerShiftι i S.X₂
      τ₃ := kerShiftι i S.X₃
      comm₁₂ := (kerShiftι_naturality i S.f).symm
      comm₂₃ := (kerShiftι_naturality i S.g).symm }
  let v₂₃ : L₂ ⟶ L₃ :=
    { τ₁ := cokerShiftπ i S.X₁
      τ₂ := cokerShiftπ i S.X₂
      τ₃ := cokerShiftπ i S.X₃
      comm₁₂ := (cokerShiftπ_naturality i S.f).symm
      comm₂₃ := (cokerShiftπ_naturality i S.g).symm }
  have hw₀₂ : v₀₁ ≫ v₁₂ = 0 :=
    ShortComplex.hom_ext _ _ (kernel.condition _) (kernel.condition _) (kernel.condition _)
  have hw₁₃ : v₁₂ ≫ v₂₃ = 0 :=
    ShortComplex.hom_ext _ _ (cokernel.condition _) (cokernel.condition _) (cokernel.condition _)
  have h₀ : IsLimit (KernelFork.ofι v₀₁ hw₀₂) :=
    KernelFork.IsLimit.ofι _ _
      (fun {A} s hs ↦
        have hs₁ : s.τ₁ ≫ (shiftNat (k := k) i).app S.X₁ = 0 := by
          simpa using congrArg ShortComplex.Hom.τ₁ hs
        have hs₂ : s.τ₂ ≫ (shiftNat (k := k) i).app S.X₂ = 0 := by
          simpa using congrArg ShortComplex.Hom.τ₂ hs
        have hs₃ : s.τ₃ ≫ (shiftNat (k := k) i).app S.X₃ = 0 := by
          simpa using congrArg ShortComplex.Hom.τ₃ hs
        let l₁ : A.X₁ ⟶ (kerShift (k := k) i).obj S.X₁ := kernel.lift _ s.τ₁ hs₁
        let l₂ : A.X₂ ⟶ (kerShift (k := k) i).obj S.X₂ := kernel.lift _ s.τ₂ hs₂
        let l₃ : A.X₃ ⟶ (kerShift (k := k) i).obj S.X₃ := kernel.lift _ s.τ₃ hs₃
        have hl₁ : l₁ ≫ kerShiftι i S.X₁ = s.τ₁ := kernel.lift_ι _ _ _
        have hl₂ : l₂ ≫ kerShiftι i S.X₂ = s.τ₂ := kernel.lift_ι _ _ _
        have hl₃ : l₃ ≫ kerShiftι i S.X₃ = s.τ₃ := kernel.lift_ι _ _ _
        { τ₁ := l₁
          τ₂ := l₂
          τ₃ := l₃
          comm₁₂ := by
            rw [← cancel_mono (kerShiftι i S.X₂)]
            change (l₁ ≫ (kerShift i).map S.f) ≫ kerShiftι i S.X₂ =
              (A.f ≫ l₂) ≫ kerShiftι i S.X₂
            rw [Category.assoc, Category.assoc, kerShiftι_naturality i S.f,
              reassoc_of% hl₁, hl₂, s.comm₁₂]
          comm₂₃ := by
            rw [← cancel_mono (kerShiftι i S.X₃)]
            change (l₂ ≫ (kerShift i).map S.g) ≫ kerShiftι i S.X₃ =
              (A.g ≫ l₃) ≫ kerShiftι i S.X₃
            rw [Category.assoc, Category.assoc, kerShiftι_naturality i S.g,
              reassoc_of% hl₂, hl₃, s.comm₂₃] })
      (fun s hs ↦ ShortComplex.hom_ext _ _ (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _)
        (kernel.lift_ι _ _ _))
      (fun s hs m hm ↦ ShortComplex.hom_ext _ _
        (by
          rw [← cancel_mono (kerShiftι i S.X₁)]
          exact (congrArg ShortComplex.Hom.τ₁ hm).trans (kernel.lift_ι _ _ _).symm)
        (by
          rw [← cancel_mono (kerShiftι i S.X₂)]
          exact (congrArg ShortComplex.Hom.τ₂ hm).trans (kernel.lift_ι _ _ _).symm)
        (by
          rw [← cancel_mono (kerShiftι i S.X₃)]
          exact (congrArg ShortComplex.Hom.τ₃ hm).trans (kernel.lift_ι _ _ _).symm))
  have h₃ : IsColimit (CokernelCofork.ofπ v₂₃ hw₁₃) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {A} s hs ↦
        have hs₁ : (shiftNat (k := k) i).app S.X₁ ≫ s.τ₁ = 0 := by
          simpa using congrArg ShortComplex.Hom.τ₁ hs
        have hs₂ : (shiftNat (k := k) i).app S.X₂ ≫ s.τ₂ = 0 := by
          simpa using congrArg ShortComplex.Hom.τ₂ hs
        have hs₃ : (shiftNat (k := k) i).app S.X₃ ≫ s.τ₃ = 0 := by
          simpa using congrArg ShortComplex.Hom.τ₃ hs
        let d₁ : (cokerShift (k := k) i).obj S.X₁ ⟶ A.X₁ := cokernel.desc _ s.τ₁ hs₁
        let d₂ : (cokerShift (k := k) i).obj S.X₂ ⟶ A.X₂ := cokernel.desc _ s.τ₂ hs₂
        let d₃ : (cokerShift (k := k) i).obj S.X₃ ⟶ A.X₃ := cokernel.desc _ s.τ₃ hs₃
        have hd₁ : cokerShiftπ i S.X₁ ≫ d₁ = s.τ₁ := cokernel.π_desc _ _ _
        have hd₂ : cokerShiftπ i S.X₂ ≫ d₂ = s.τ₂ := cokernel.π_desc _ _ _
        have hd₃ : cokerShiftπ i S.X₃ ≫ d₃ = s.τ₃ := cokernel.π_desc _ _ _
        { τ₁ := d₁
          τ₂ := d₂
          τ₃ := d₃
          comm₁₂ := by
            rw [← cancel_epi (cokerShiftπ i S.X₁)]
            change cokerShiftπ i S.X₁ ≫ d₁ ≫ A.f =
              cokerShiftπ i S.X₁ ≫ (cokerShift i).map S.f ≫ d₂
            rw [← Category.assoc, hd₁, ← cokerShiftπ_naturality_assoc i S.f, hd₂, s.comm₁₂]
            rfl
          comm₂₃ := by
            rw [← cancel_epi (cokerShiftπ i S.X₂)]
            change cokerShiftπ i S.X₂ ≫ d₂ ≫ A.g =
              cokerShiftπ i S.X₂ ≫ (cokerShift i).map S.g ≫ d₃
            rw [← Category.assoc, hd₂, ← cokerShiftπ_naturality_assoc i S.g, hd₃, s.comm₂₃]
            rfl })
      (fun s hs ↦ ShortComplex.hom_ext _ _ (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)
        (cokernel.π_desc _ _ _))
      (fun s hs m hm ↦ ShortComplex.hom_ext _ _
        (by
          rw [← cancel_epi (cokerShiftπ i S.X₁)]
          exact (congrArg ShortComplex.Hom.τ₁ hm).trans (cokernel.π_desc _ _ _).symm)
        (by
          rw [← cancel_epi (cokerShiftπ i S.X₂)]
          exact (congrArg ShortComplex.Hom.τ₂ hm).trans (cokernel.π_desc _ _ _).symm)
        (by
          rw [← cancel_epi (cokerShiftπ i S.X₃)]
          exact (congrArg ShortComplex.Hom.τ₃ hm).trans (cokernel.π_desc _ _ _).symm))
  let sn : ShortComplex.SnakeInput (CMod k (FIM m)) :=
    { L₀ := L₀
      L₁ := L₁
      L₂ := L₂
      L₃ := L₃
      v₀₁ := v₀₁
      v₁₂ := v₁₂
      v₂₃ := v₂₃
      w₀₂ := hw₀₂
      w₁₃ := hw₁₃
      h₀ := h₀
      h₃ := h₃
      L₁_exact := hS.exact
      epi_L₁_g := hS.epi_g
      L₂_exact := hL₂.exact
      mono_L₂_f := hL₂.mono_f }
  have : Mono sn.L₂'.f := sn.mono_δ (isZero_kerShift_of_projective i S.X₂)
  exact IsLimit.conePointUniqueUpToIso sn.L₂'_exact.fIsKernel (limit.isLimit _)

/-- For any `i : Fin m` and `V : CMod k (FIM m)`, `L_1 D_i(V) ≅ K_i(V)`. -/
def leftDerivedCokerShiftOneIso (i : Fin m) (V : CMod k (FIM m)) :
    ((cokerShift (k := k) i).leftDerived 1).obj V ≅ (kerShift (k := k) i).obj V := by
  let π := freeCoverπ V
  let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact := TauCeti.kernelSequence_shortExact π
  have : Projective S.X₂ := (isFreeCMod_freeCover V).projective
  exact leftDerivedOneIsoKernelOfProj (cokerShift (k := k) i) hS ≪≫
    (kerShiftIsoKernelCokerShiftOfProj i hS).symm

/-- For any `i : Fin m`, `V : CMod k (FIM m)`, and `p ≥ 2`, `L_p D_i(V) = 0`. -/
theorem isZero_leftDerivedCokerShift_of_ge_two (i : Fin m) (V : CMod k (FIM m))
    (p : ℕ) (hp : 2 ≤ p) :
    IsZero (((cokerShift (k := k) i).leftDerived p).obj V) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  clear hp
  induction q generalizing V with
  | zero =>
    let π := freeCoverπ V
    let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := TauCeti.kernelSequence_shortExact π
    have : Projective S.X₂ := (isFreeCMod_freeCover V).projective
    have hK_U : IsZero ((kerShift (k := k) i).obj S.X₁) := by
      have hcomp : Mono ((kerShift (k := k) i).map S.f ≫ kerShiftι i S.X₂) := by
        rw [kerShiftι_naturality i S.f]
        have : Mono S.f := hS.mono_f
        exact mono_comp _ _
      have : Mono ((kerShift (k := k) i).map S.f) :=
        mono_of_mono ((kerShift (k := k) i).map S.f) (kerShiftι i S.X₂)
      exact IsZero.of_mono ((kerShift (k := k) i).map S.f) (isZero_kerShift_of_projective i S.X₂)
    have hL1_U : IsZero (((cokerShift (k := k) i).leftDerived 1).obj S.X₁) :=
      hK_U.of_iso (leftDerivedCokerShiftOneIso i S.X₁)
    exact hL1_U.of_iso (leftDerivedAddTwoIsoOfProj (cokerShift (k := k) i) hS 0)
  | succ q ih =>
    let π := freeCoverπ V
    let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := TauCeti.kernelSequence_shortExact π
    have : Projective S.X₂ := (isFreeCMod_freeCover V).projective
    exact (ih S.X₁).of_iso (leftDerivedAddTwoIsoOfProj (cokerShift (k := k) i) hS (q + 1))

end LeftDerivedCokerShift

/-! ### Section 2: Commutation of `H_0` and `D_i` (Lemma 3.5) -/

section ChurchLemma

/-- As submodules of `V_{n + e_i} = (Σ_i V)_n`,
`\widetilde{V}_{n + e_i} = \widetilde{Σ_i V}_n + \mathrm{im}(\varepsilon_i(V)_n)`. -/
theorem shift_tildeSubmodule_eq (i : Fin m) (V : CMod k (FIM m)) (n : FIM m) :
    (tildeSubmodule V ((iota i).obj n) :
        Submodule k (((shiftFunctor (k := k) i).obj V).obj n)) =
      tildeSubmodule ((shiftFunctor (k := k) i).obj V) n ⊔
        LinearMap.range (((shiftNat (k := k) i).app V).app n).hom := by
  let S_rhs : Submodule k (((shiftFunctor (k := k) i).obj V).obj n) :=
    tildeSubmodule ((shiftFunctor (k := k) i).obj V) n ⊔
      LinearMap.range (((shiftNat (k := k) i).app V).app n).hom
  refine le_antisymm ((tildeSubmodule_le_iff (V := V) (X := (iota i).obj n) S_rhs).2
    fun r hr f v ↦ ?_) (sup_le ?_ ?_)
  · let zero_i : Fin (((iota i).obj n).val i) := Fin.cast (fimAddBasis_val_self i n).symm 0
    by_cases h0 : ∃ p : Fin (r.val i), f.coord i p = zero_i
    · obtain ⟨p, hp⟩ := h0
      have hr_pos : 1 ≤ r.val i := Nat.pos_of_ne_zero (fun h ↦ by have := p.isLt; omega)
      let r' : FIM m := fimSubBasis i r
      have hr'_eq : r'.val i + 1 = r.val i := by
        simp only [r', fimSubBasis_val_self]; omega
      let p' : Fin (r'.val i + 1) := Fin.cast hr'_eq.symm p
      let sw : Equiv.Perm (Fin (r'.val i + 1)) := Equiv.swap 0 p'
      let τ : r ⟶ (iota i).obj r' :=
        ⟨fun j ↦
          if hj : j = i then
            fimEmbCast (by rw [hj]; exact hr'_eq.symm)
              (by rw [hj]; exact (fimAddBasis_val_self i r').symm) sw.toEmbedding
          else
            fimEmbCast rfl (by rw [iota_obj, fimAddBasis_val_ne hj, fimSubBasis_val_ne hj])
              (Function.Embedding.refl (Fin (r.val j)))⟩
      have hne0 : ∀ t : Fin (r'.val i),
          Fin.cast (fimAddBasis_val_self i n)
            (f.coord i (Fin.cast hr'_eq (sw t.succ))) ≠ 0 := by
        intro t ht
        have h1 : f.coord i (Fin.cast hr'_eq (sw t.succ)) = zero_i := by
          apply Fin.ext
          simpa [zero_i] using congrArg Fin.val ht
        have h2 : Fin.cast hr'_eq (sw t.succ) = p := (f.coord i).injective (h1.trans hp.symm)
        have h3 : sw t.succ = p' := by
          apply Fin.ext
          simpa [p'] using congrArg Fin.val h2
        have h4 : sw (sw t.succ) = sw p' := congrArg sw h3
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h4
        exact Fin.succ_ne_zero t h4
      let f'_i : Fin (r'.val i) ↪ Fin (n.val i) :=
        ⟨fun t ↦ (Fin.cast (fimAddBasis_val_self i n)
            (f.coord i (Fin.cast hr'_eq (sw t.succ)))).pred (hne0 t),
          fun t₁ t₂ ht ↦ by
            have h1 := congrArg Fin.succ ht
            rw [Fin.succ_pred, Fin.succ_pred] at h1
            have h2 : f.coord i (Fin.cast hr'_eq (sw t₁.succ)) =
                f.coord i (Fin.cast hr'_eq (sw t₂.succ)) :=
              Fin.ext (by simpa using congrArg Fin.val h1)
            have h3 : sw t₁.succ = sw t₂.succ :=
              Fin.ext (by simpa using congrArg Fin.val ((f.coord i).injective h2))
            exact Fin.succ_injective _ (sw.injective h3)⟩
      let f' : r' ⟶ n :=
        ⟨fun j ↦
          if hj : j = i then
            fimEmbCast (congrArg r'.val hj) (congrArg n.val hj.symm) f'_i
          else
            fimEmbCast (fimSubBasis_val_ne hj r) (fimAddBasis_val_ne hj n) (f.coord j)⟩
      have hfac : τ ≫ (iota i).map f' = f := FIM.hom_ext fun j x ↦ Fin.ext <| by
        by_cases hj : j = i
        · subst hj
          simp only [FIM.comp_coord, Function.Embedding.trans_apply]
          rw [iota_map_coord_self_val]
          set y : Fin (r'.val j + 1) := sw (Fin.cast hr'_eq.symm x)
          have hcast : Fin.cast (fimAddBasis_val_self j r') (τ.coord j x) = y :=
            Fin.ext (by simp only [τ, dite_true, y]; rfl)
          rw [hcast]
          rcases Fin.eq_zero_or_eq_succ y with hy0 | ⟨t, hyt⟩
          · rw [hy0, embLiftZero_zero]
            have hxp : x = p := by
              have hsw : sw (Fin.cast hr'_eq.symm x) = sw p' := by
                rw [Equiv.swap_apply_right]; exact hy0
              exact Fin.ext (by simpa [p'] using congrArg Fin.val (sw.injective hsw))
            rw [hxp, hp]; rfl
          · rw [hyt, embLiftZero_succ, Fin.val_succ]
            have hfx : (f'.coord j t).val = (f'_i t).val := by simp [f']
            rw [hfx]
            have hpred := congrArg Fin.val (Fin.succ_pred
              (Fin.cast (fimAddBasis_val_self j n)
                (f.coord j (Fin.cast hr'_eq (sw t.succ)))) (hne0 t))
            have hsw2 : Fin.cast hr'_eq (sw t.succ) = x := by
              have hsy : sw t.succ = sw y := congrArg sw hyt.symm
              rw [show sw y = Fin.cast hr'_eq.symm x from Equiv.swap_apply_self _ _ _] at hsy
              exact Fin.ext (by simpa using congrArg Fin.val hsy)
            exact hpred.trans (congrArg (fun u ↦ (f.coord j u).val) hsw2)
        · simp only [FIM.comp_coord, Function.Embedding.trans_apply]
          rw [iota_map_coord_ne_val hj]
          simp only [τ, f', hj, dite_false]
          exact congrArg (fun u ↦ (f.coord j u).val) (Fin.ext rfl)
      have hr'n : homStrictRel r' n := homStrictRel_of_hom_ne f' fun heq ↦ by
        have hlt := fimWeight_lt_of_homStrictRel hr
        rw [iota_obj, fimWeight_fimAddBasis, ← fimWeight_fimSubBasis hr_pos] at hlt
        dsimp only [r'] at heq
        rw [heq] at hlt; omega
      rw [← hfac, V.map_comp]
      have hv : (((shiftFunctor (k := k) i).obj V).map f').hom ((V.map τ).hom v) ∈
          tildeSubmodule ((shiftFunctor (k := k) i).obj V) n :=
        map_mem_tildeSubmodule ((shiftFunctor (k := k) i).obj V) hr'n f' ((V.map τ).hom v)
      exact Submodule.mem_sup_left (S := tildeSubmodule ((shiftFunctor (k := k) i).obj V) n)
        (T := LinearMap.range (((shiftNat (k := k) i).app V).app n).hom) hv
    · have hne0 : ∀ x : Fin (r.val i),
          Fin.cast (fimAddBasis_val_self i n) (f.coord i x) ≠ 0 := by
        intro x hx
        exact h0 ⟨x, Fin.ext (by simpa [zero_i] using congrArg Fin.val hx)⟩
      let g_i : Fin (r.val i) ↪ Fin (n.val i) :=
        ⟨fun x ↦ (Fin.cast (fimAddBasis_val_self i n) (f.coord i x)).pred (hne0 x),
          fun x₁ x₂ hx ↦ by
            have h1 := congrArg Fin.succ hx
            rw [Fin.succ_pred, Fin.succ_pred] at h1
            exact (f.coord i).injective (Fin.ext (by simpa using congrArg Fin.val h1))⟩
      let g : r ⟶ n :=
        ⟨fun j ↦
          if hj : j = i then
            fimEmbCast (congrArg r.val hj) (congrArg n.val hj.symm) g_i
          else
            fimEmbCast rfl (fimAddBasis_val_ne hj n) (f.coord j)⟩
      have hfac : g ≫ varpi i n = f := FIM.hom_ext fun j x ↦ Fin.ext <| by
        by_cases hj : j = i
        · subst hj
          simp only [FIM.comp_coord, Function.Embedding.trans_apply]
          rw [varpi_coord_self_val]
          have hgx : (g.coord j x).val = (g_i x).val := by simp [g]
          rw [hgx]
          exact congrArg Fin.val
            (Fin.succ_pred (Fin.cast (fimAddBasis_val_self j n) (f.coord j x)) (hne0 x))
        · simp only [FIM.comp_coord, Function.Embedding.trans_apply]
          rw [varpi_coord_ne_val hj]
          simp only [g, hj, dite_false]
          rfl
      rw [← hfac, V.map_comp]
      have hv : (((shiftNat (k := k) i).app V).app n).hom ((V.map g).hom v) ∈
          LinearMap.range (((shiftNat (k := k) i).app V).app n).hom :=
        ⟨(V.map g).hom v, rfl⟩
      exact Submodule.mem_sup_right (S := tildeSubmodule ((shiftFunctor (k := k) i).obj V) n)
        (T := LinearMap.range (((shiftNat (k := k) i).app V).app n).hom) hv
  · exact (tildeSubmodule_le_iff (V := (shiftFunctor (k := k) i).obj V) (X := n) _).2
      fun r' hr' f' v ↦ by
        have hlt : homStrictRel ((iota i).obj r') ((iota i).obj n) :=
          homStrictRel_of_hom_ne ((iota i).map f') fun heq ↦ by
            have hw := congrArg fimWeight heq
            rw [iota_obj, iota_obj, fimWeight_fimAddBasis, fimWeight_fimAddBasis] at hw
            have := fimWeight_lt_of_homStrictRel hr'
            omega
        exact map_mem_tildeSubmodule V hlt ((iota i).map f') v
  · rintro _ ⟨v, rfl⟩
    have hlt : homStrictRel n ((iota i).obj n) :=
      homStrictRel_of_hom_ne (varpi i n) fun heq ↦ by
        have hw := congrArg fimWeight heq
        rw [iota_obj, fimWeight_fimAddBasis] at hw
        omega
    exact map_mem_tildeSubmodule V hlt (varpi i n) v

private theorem ker_cokerShiftπ_app (i : Fin m) (V : CMod k (FIM m)) (n : FIM m) :
    LinearMap.ker ((cokerShiftπ (k := k) i V).app n).hom =
      LinearMap.range (((shiftNat (k := k) i).app V).app n).hom := by
  let S := ShortComplex.mk ((shiftNat (k := k) i).app V) (cokerShiftπ i V)
    (shiftNat_comp_cokerShiftπ i V)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel _)
  have hex := hS.map ((evaluation (FIM m) (ModuleCat.{u} k)).obj n)
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    exact (ShortComplex.moduleCat_exact_iff _).1 hex x hx
  · rintro ⟨y, rfl⟩
    have := DFunLike.congr_fun
      (congrArg (fun η : V ⟶ (cokerShift i).obj V ↦ (η.app n).hom)
        (shiftNat_comp_cokerShiftπ i V)) y
    simpa using this

private theorem tildeSubmodule_cokerShift_eq_map (i : Fin m) (V : CMod k (FIM m)) (n : FIM m) :
    tildeSubmodule ((cokerShift (k := k) i).obj V) n =
      (tildeSubmodule ((shiftFunctor (k := k) i).obj V) n).map
        ((cokerShiftπ (k := k) i V).app n).hom := by
  refine le_antisymm ((tildeSubmodule_le_iff _).2 fun r' hr' f' w ↦ ?_) ?_
  · have hsurj : Function.Surjective ((cokerShiftπ (k := k) i V).app r').hom :=
      (ModuleCat.epi_iff_surjective _).1
        ((NatTrans.epi_iff_epi_app (cokerShiftπ i V)).1 inferInstance r')
    obtain ⟨v, rfl⟩ := hsurj w
    have hnat := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom ((cokerShiftπ i V).naturality f')) v
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [← hnat]
    exact Submodule.mem_map_of_mem
      (map_mem_tildeSubmodule ((shiftFunctor i).obj V) hr' f' v)
  · rintro _ ⟨x, hx, rfl⟩
    exact app_mem_tildeSubmodule (cokerShiftπ i V) hx

/-- Natural isomorphism of functors
`\mathrm{H}_0^{\mathrm{FI}^m} \circ D_i \cong \Sigma_i \circ \mathrm{H}_0^{\mathrm{FI}^m}`. -/
def cHomologyZeroCompCokerShiftIso (i : Fin m) :
    cokerShift (k := k) i ⋙ cHomologyZero (k := k) (C := FIM m) ≅
      cHomologyZero (k := k) (C := FIM m) ⋙ shiftFunctor (k := k) i := by
  let q₁Lin (V : CMod k (FIM m)) (n : FIM m) :
      ((shiftFunctor (k := k) i).obj V).obj n →ₗ[k]
        (((cokerShift (k := k) i).obj V).obj n ⧸
          tildeSubmodule ((cokerShift (k := k) i).obj V) n) :=
    (tildeSubmodule ((cokerShift (k := k) i).obj V) n).mkQ.comp ((cokerShiftπ i V).app n).hom
  let q₂Lin (V : CMod k (FIM m)) (n : FIM m) :
      ((shiftFunctor (k := k) i).obj V).obj n →ₗ[k]
        ((((shiftFunctor (k := k) i).obj V).obj n) ⧸
          (tildeSubmodule V ((iota i).obj n) :
            Submodule k (((shiftFunctor (k := k) i).obj V).obj n))) :=
    (tildeSubmodule V ((iota i).obj n) :
      Submodule k (((shiftFunctor (k := k) i).obj V).obj n)).mkQ
  have hker (V : CMod k (FIM m)) (n : FIM m) :
      LinearMap.ker (q₁Lin V n) = LinearMap.ker (q₂Lin V n) := by
    have h1 : LinearMap.ker (q₁Lin V n) =
        tildeSubmodule ((shiftFunctor i).obj V) n ⊔
          LinearMap.range (((shiftNat i).app V).app n).hom := by
      dsimp only [q₁Lin]
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, tildeSubmodule_cokerShift_eq_map,
        Submodule.comap_map_eq, ker_cokerShiftπ_app]
    have h2 : LinearMap.ker (q₂Lin V n) =
        (tildeSubmodule V ((iota i).obj n) :
          Submodule k (((shiftFunctor (k := k) i).obj V).obj n)) :=
      Submodule.ker_mkQ _
    rw [h1, h2]
    exact (shift_tildeSubmodule_eq i V n).symm
  have hsurj₁ (V : CMod k (FIM m)) (n : FIM m) : Function.Surjective (q₁Lin V n) :=
    (Submodule.Quotient.mk_surjective _).comp <|
      (ModuleCat.epi_iff_surjective _).1
        ((NatTrans.epi_iff_epi_app (cokerShiftπ i V)).1 inferInstance n)
  have hsurj₂ (V : CMod k (FIM m)) (n : FIM m) : Function.Surjective (q₂Lin V n) :=
    Submodule.Quotient.mk_surjective (tildeSubmodule V ((iota i).obj n))
  let ptIso (V : CMod k (FIM m)) (n : FIM m) :
      ((cHomologyZero (k := k) (C := FIM m)).obj ((cokerShift (k := k) i).obj V)).obj n ≅
        ((shiftFunctor (k := k) i).obj ((cHomologyZero (k := k) (C := FIM m)).obj V)).obj n :=
    (((q₁Lin V n).quotKerEquivOfSurjective (hsurj₁ V n)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hker V n)).trans
        ((q₂Lin V n).quotKerEquivOfSurjective (hsurj₂ V n)))).toModuleIso
  have hpt_apply (V : CMod k (FIM m)) (n : FIM m)
      (x : ((shiftFunctor (k := k) i).obj V).obj n) :
      (ptIso V n).hom.hom (q₁Lin V n x) = q₂Lin V n x := by
    change ((q₂Lin V n).quotKerEquivOfSurjective (hsurj₂ V n))
      ((Submodule.quotEquivOfEq _ _ (hker V n))
        (((q₁Lin V n).quotKerEquivOfSurjective (hsurj₁ V n)).symm (q₁Lin V n x))) = q₂Lin V n x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    exact LinearMap.quotKerEquivOfSurjective_apply_mk (q₂Lin V n) (hsurj₂ V n) x
  let objIso (V : CMod k (FIM m)) :
      (cHomologyZero (k := k) (C := FIM m)).obj ((cokerShift (k := k) i).obj V) ≅
        (shiftFunctor (k := k) i).obj ((cHomologyZero (k := k) (C := FIM m)).obj V) :=
    NatIso.ofComponents (ptIso V) fun {n₁ n₂} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj₁ V n₁ y
      have hnat_coker := DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom ((cokerShiftπ i V).naturality g)) x
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_coker
      change (ptIso V n₂).hom.hom
          (((((cHomologyZero (k := k) (C := FIM m)).obj ((cokerShift i).obj V)).map g).hom)
            (q₁Lin V n₁ x)) =
        ((((shiftFunctor i).obj ((cHomologyZero (k := k) (C := FIM m)).obj V)).map g).hom)
          ((ptIso V n₁).hom.hom (q₁Lin V n₁ x))
      rw [hpt_apply V n₁ x]
      have hLHS : (((((cHomologyZero (k := k) (C := FIM m)).obj ((cokerShift i).obj V)).map g).hom)
          (q₁Lin V n₁ x)) = q₁Lin V n₂ ((((shiftFunctor i).obj V).map g).hom x) := by
        dsimp only [q₁Lin, LinearMap.comp_apply]
        change Submodule.Quotient.mk ((((cokerShift i).obj V).map g).hom
          (((cokerShiftπ i V).app n₁).hom x)) =
          Submodule.Quotient.mk (((cokerShiftπ i V).app n₂).hom
            ((((shiftFunctor i).obj V).map g).hom x))
        exact congrArg Submodule.Quotient.mk hnat_coker.symm
      rw [hLHS, hpt_apply V n₂]
      rfl
  refine NatIso.ofComponents objIso fun {U V} α ↦ NatTrans.ext <| funext fun n ↦
    ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj₁ U n y
  have hnat_coker := DFunLike.congr_fun
    (congrArg (fun η : (shiftFunctor i).obj U ⟶ (cokerShift i).obj V ↦ (η.app n).hom)
      (cokerShiftπ_naturality i α)) x
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_coker
  change (ptIso V n).hom.hom
      (((((cHomologyZero (k := k) (C := FIM m)).map ((cokerShift i).map α)).app n).hom)
        (q₁Lin U n x)) =
    ((((shiftFunctor i).map ((cHomologyZero (k := k) (C := FIM m)).map α)).app n).hom)
      ((ptIso U n).hom.hom (q₁Lin U n x))
  rw [hpt_apply U n x]
  have hLHS : (((((cHomologyZero (k := k) (C := FIM m)).map ((cokerShift i).map α)).app n).hom)
      (q₁Lin U n x)) = q₁Lin V n ((((shiftFunctor i).map α).app n).hom x) := by
    dsimp only [q₁Lin, LinearMap.comp_apply]
    change Submodule.Quotient.mk ((((cokerShift i).map α).app n).hom
      (((cokerShiftπ i U).app n).hom x)) =
      Submodule.Quotient.mk (((cokerShiftπ i V).app n).hom
        ((((shiftFunctor i).map α).app n).hom x))
    exact congrArg Submodule.Quotient.mk hnat_coker.symm
  rw [hLHS, hpt_apply V n]
  rfl

end ChurchLemma

/-! ### Section 3: Church's Long Exact Sequence (Theorem 3.6) -/

section TwoRowTransport

/-- Bundled data of the two-row Grothendieck spectral sequence long exact sequence after
transporting along `G ⋙ F ≅ F ⋙ E` and `(G.leftDerived 1).obj X ≅ K.obj X`, parameterized by
an abstract homology family `H : ℕ → A ⥤ A` so downstream projections match syntactically. -/
private structure TwoRowChurchData {A : Type*} [Category* A] [HasZeroMorphisms A]
    (H : ℕ → A ⥤ A) (G E K : A ⥤ A) (X : A) where
  inMap (p : ℕ) :
    (H p).obj (K.obj X) ⟶ E.obj ((H (p + 1)).obj X)
  outMap (p : ℕ) :
    E.obj ((H (p + 1)).obj X) ⟶ (H (p + 1)).obj (G.obj X)
  diffMap (p : ℕ) :
    (H (p + 2)).obj (G.obj X) ⟶ (H p).obj (K.obj X)
  in_comp_out (p : ℕ) : inMap p ≫ outMap p = 0
  out_comp_diff (p : ℕ) : outMap (p + 1) ≫ diffMap p = 0
  diff_comp_in (p : ℕ) : diffMap p ≫ inMap p = 0
  exact_mid (p : ℕ) : (ShortComplex.mk (inMap p) (outMap p) (in_comp_out p)).Exact
  exact_out (p : ℕ) : (ShortComplex.mk (outMap (p + 1)) (diffMap p) (out_comp_diff p)).Exact
  exact_in (p : ℕ) : (ShortComplex.mk (diffMap p) (inMap p) (diff_comp_in p)).Exact
  epi_out_zero : Epi (outMap 0)

variable {A : Type*} [Category* A] [Abelian A] [EnoughProjectives A]
variable (G F E K : A ⥤ A) [G.Additive] [PreservesFiniteColimits G]
  [F.Additive] [PreservesFiniteColimits F] [E.Additive] [E.PreservesHomology]

private def twoRowTransportCompIso (α : G ⋙ F ≅ F ⋙ E) (X : A) (p : ℕ) :
    ((G ⋙ F).leftDerived (p + 1)).obj X ≅ E.obj ((F.leftDerived (p + 1)).obj X) :=
  (natIsoLeftDerived α (p + 1)).app X ≪≫ (leftDerivedCompExactIso F E (p + 1)).app X

private def mkTwoRowChurchData (hG : ∀ P : A, Projective P → IsFAcyclic F (G.obj P))
    (α : G ⋙ F ≅ F ⋙ E) (X : A) (e₁ : (G.leftDerived 1).obj X ≅ K.obj X)
    (hG2 : ∀ q : ℕ, 2 ≤ q → IsZero ((G.leftDerived q).obj X)) :
    TwoRowChurchData (fun p ↦ F.leftDerived p) G E K X where
  inMap p := ((F.leftDerived p).mapIso e₁).inv ≫
    twoRowIn G F hG X hG2 p ≫ (twoRowTransportCompIso G F E α X p).hom
  outMap p := (twoRowTransportCompIso G F E α X p).inv ≫ twoRowOut G F hG X hG2 p
  diffMap p := twoRowDiff G F X p ≫ ((F.leftDerived p).mapIso e₁).hom
  in_comp_out p := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [twoRowIn_comp_twoRowOut, comp_zero]
  out_comp_diff p := by
    simp only [Category.assoc]
    rw [reassoc_of% twoRowOut_comp_twoRowDiff, zero_comp, comp_zero]
  diff_comp_in p := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% twoRowDiff_comp_twoRowIn, zero_comp]
  exact_mid p := by
    refine ShortComplex.exact_of_iso ?_ (twoRow_exact_mid G F hG X hG2 p)
    exact ShortComplex.isoMk ((F.leftDerived p).mapIso e₁)
      (twoRowTransportCompIso G F E α X p) (Iso.refl _)
      (by simp only [Iso.hom_inv_id_assoc])
      (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
  exact_out p := by
    refine ShortComplex.exact_of_iso ?_ (twoRow_exact_out G F hG X hG2 p)
    exact ShortComplex.isoMk (twoRowTransportCompIso G F E α X (p + 1)) (Iso.refl _)
      ((F.leftDerived p).mapIso e₁)
      (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
      (by simp only [Iso.refl_hom, Category.id_comp])
  exact_in p := by
    refine ShortComplex.exact_of_iso ?_ (twoRow_exact_in G F hG X hG2 p)
    exact ShortComplex.isoMk (Iso.refl _) ((F.leftDerived p).mapIso e₁)
      (twoRowTransportCompIso G F E α X p)
      (by simp only [Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.hom_inv_id_assoc])
  epi_out_zero := epi_comp _ _

end TwoRowTransport

section ChurchLES

/-- Acyclicity of `D_i(P)` for `cHomologyZero` when `P` is projective. -/
private theorem isFAcyclic_cokerShift_of_projective (i : Fin m)
    (P : CMod k (FIM m)) [Projective P] :
    IsFAcyclic (cHomologyZero (k := k) (C := FIM m)) ((cokerShift (k := k) i).obj P) :=
  isFAcyclic_of_projective (cHomologyZero (k := k) (C := FIM m)) ((cokerShift (k := k) i).obj P)

/-- Single instantiation of the two-row spectral sequence long exact sequence for `D_i` and
`cHomologyZero` on `CMod k (FIM m)`. -/
private def churchLESData (i : Fin m) (V : CMod k (FIM m)) :
    TwoRowChurchData (cHomology (k := k) (C := FIM m)) (cokerShift (k := k) i)
      (shiftFunctor (k := k) i) (kerShift (k := k) i) V :=
  mkTwoRowChurchData (cokerShift (k := k) i) (cHomologyZero (k := k) (C := FIM m))
    (shiftFunctor (k := k) i) (kerShift (k := k) i)
    (fun P _ ↦ isFAcyclic_cokerShift_of_projective i P)
    (cHomologyZeroCompCokerShiftIso (k := k) i) V (leftDerivedCokerShiftOneIso i V)
    (isZero_leftDerivedCokerShift_of_ge_two i V)

/-- Incoming map `H_p(K_i V) ⟶ Σ_i H_{p + 1}(V)` in the coordinatewise shift homology long exact
sequence. -/
def churchIn (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    (cHomology (k := k) (C := FIM m) p).obj ((kerShift (k := k) i).obj V) ⟶
      (shiftFunctor (k := k) i).obj ((cHomology (k := k) (C := FIM m) (p + 1)).obj V) :=
  (churchLESData i V).inMap p

/-- Outgoing map `Σ_i H_{p + 1}(V) ⟶ H_{p + 1}(D_i V)` in the coordinatewise shift homology long
exact sequence. -/
def churchOut (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    (shiftFunctor (k := k) i).obj ((cHomology (k := k) (C := FIM m) (p + 1)).obj V) ⟶
      (cHomology (k := k) (C := FIM m) (p + 1)).obj ((cokerShift (k := k) i).obj V) :=
  (churchLESData i V).outMap p

/-- Connecting differential `H_{p + 2}(D_i V) ⟶ H_p(K_i V)` in the coordinatewise shift homology
long exact sequence. -/
def churchDiff (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    (cHomology (k := k) (C := FIM m) (p + 2)).obj ((cokerShift (k := k) i).obj V) ⟶
      (cHomology (k := k) (C := FIM m) p).obj ((kerShift (k := k) i).obj V) :=
  (churchLESData i V).diffMap p

@[simp]
theorem churchIn_comp_churchOut (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    churchIn i V p ≫ churchOut i V p = 0 :=
  (churchLESData i V).in_comp_out p

@[simp]
theorem churchOut_comp_churchDiff (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    churchOut i V (p + 1) ≫ churchDiff i V p = 0 :=
  (churchLESData i V).out_comp_diff p

@[simp]
theorem churchDiff_comp_churchIn (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    churchDiff i V p ≫ churchIn i V p = 0 :=
  (churchLESData i V).diff_comp_in p

/-- Exactness at `Σ_i H_{p + 1}(V)` in the coordinatewise shift homology long exact sequence. -/
theorem church_exact_mid (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    (ShortComplex.mk (churchIn i V p) (churchOut i V p)
      (churchIn_comp_churchOut i V p)).Exact :=
  (churchLESData i V).exact_mid p

/-- Exactness at `H_{p + 2}(D_i V)` in the coordinatewise shift homology long exact sequence. -/
theorem church_exact_out (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    (ShortComplex.mk (churchOut i V (p + 1)) (churchDiff i V p)
      (churchOut_comp_churchDiff i V p)).Exact :=
  (churchLESData i V).exact_out p

/-- Exactness at `H_p(K_i V)` in the coordinatewise shift homology long exact sequence. -/
theorem church_exact_in (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    (ShortComplex.mk (churchDiff i V p) (churchIn i V p)
      (churchDiff_comp_churchIn i V p)).Exact :=
  (churchLESData i V).exact_in p

/-- Surjectivity of `Σ_i H_1(V) ⟶ H_1(D_i V)` in the coordinatewise shift homology sequence. -/
instance epi_churchOut_zero (i : Fin m) (V : CMod k (FIM m)) :
    Epi (churchOut i V 0) :=
  (churchLESData i V).epi_out_zero

/-- Left derived functors of an additive functor are additive. -/
private theorem leftDerived_additive {A : Type*} [Category* A] [Abelian A] [EnoughProjectives A]
    (F : A ⥤ A) [F.Additive] (n : ℕ) : (F.leftDerived n).Additive where
  map_add {X Y} f g := by
    let P := ProjectiveResolution.of X
    let Q := ProjectiveResolution.of Y
    let φ : P.complex ⟶ Q.complex := ProjectiveResolution.lift f P Q
    let ψ : P.complex ⟶ Q.complex := ProjectiveResolution.lift g P Q
    have hφ : φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ A).map f :=
      ProjectiveResolution.lift_commutes f P Q
    have hψ : ψ ≫ Q.π = P.π ≫ (ChainComplex.single₀ A).map g :=
      ProjectiveResolution.lift_commutes g P Q
    have hsum : (φ + ψ) ≫ Q.π = P.π ≫ (ChainComplex.single₀ A).map (f + g) := by
      rw [Preadditive.add_comp, hφ, hψ, ← Preadditive.comp_add, Functor.map_add]
    rw [F.leftDerived_map_eq n (f + g) (φ + ψ) hsum,
      F.leftDerived_map_eq n f φ hφ, F.leftDerived_map_eq n g ψ hψ]
    simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- `cHomology p` is additive (as the `p`-th left derived functor of `cHomologyZero`). -/
private instance instAdditiveCHomology (p : ℕ) :
    (cHomology (k := k) (C := FIM m) p).Additive :=
  leftDerived_additive (cHomologyZero (k := k) (C := FIM m)) p

/-- Any additive functor preserves finite biproducts explicitly via `biproduct.lift` and
`biproduct.desc`. -/
private def additiveMapBiproductIso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {ι : Type*} [Fintype ι] (X : ι → C) [HasBiproduct X] [HasBiproduct fun i ↦ F.obj (X i)] :
    F.obj (⨁ X) ≅ ⨁ fun i ↦ F.obj (X i) where
  hom := biproduct.lift fun i ↦ F.map (biproduct.π X i)
  inv := biproduct.desc fun i ↦ F.map (biproduct.ι X i)
  hom_inv_id := by
    classical
    rw [biproduct.lift_desc]
    simp only [← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]
  inv_hom_id := by
    classical
    refine biproduct.hom_ext _ _ fun i ↦ biproduct.hom_ext' _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp,
      ← F.map_comp, biproduct.ι_π]
    split_ifs with h
    · subst h; simp only [eqToHom_refl, F.map_id]
    · simp only [F.map_zero]

/-- Finite biproducts of exact short complexes in `CMod k (FIM m)` are exact. -/
private theorem biproduct_shortComplex_exact (S : Fin m → ShortComplex (CMod k (FIM m)))
    (hEx : ∀ i, (S i).Exact)
    (hz : (biproduct.map fun i ↦ (S i).f) ≫ (biproduct.map fun i ↦ (S i).g) = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, biproduct.map_π, zero_comp]
        rw [← Category.assoc, biproduct.map_π, Category.assoc, (S i).zero, comp_zero]) :
    (ShortComplex.mk (biproduct.map fun i ↦ (S i).f)
      (biproduct.map fun i ↦ (S i).g) hz).Exact := by
  let S' := ShortComplex.mk (biproduct.map fun i ↦ (S i).f)
    (biproduct.map fun i ↦ (S i).g) hz
  rw [ShortComplex.exact_iff_isZero_homology]
  refine isZero_cMod_of_forall fun n ↦ ?_
  let ev := (evaluation (FIM m) (ModuleCat.{u} k)).obj n
  suffices hpt : (S'.map ev).Exact from
    ((ShortComplex.exact_iff_isZero_homology _).1 hpt).of_iso (S'.mapHomologyIso ev).symm
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (S'.g.app n).hom x = 0 at hx
  have hx_i : ∀ i : Fin m,
      ((S i).g.app n).hom (((biproduct.π (fun j ↦ (S j).X₂) i).app n).hom x) = 0 :=
    fun i ↦ by
      have hc := DFunLike.congr_fun
        (congrArg (fun η : _ ⟶ _ ↦ (η.app n).hom) (biproduct.map_π (fun j ↦ (S j).g) i)) x
      change ((biproduct.π (fun j ↦ (S j).X₃) i).app n).hom ((S'.g.app n).hom x) = _ at hc
      rw [hx, map_zero] at hc
      exact hc.symm
  classical
  choose u hu using fun i ↦ (ShortComplex.moduleCat_exact_iff _).1 ((hEx i).map ev) _ (hx_i i)
  refine ⟨∑ i : Fin m, ((biproduct.ι (fun j ↦ (S j).X₁) i).app n).hom (u i), ?_⟩
  have hsum_id : ∑ i : Fin m, ((biproduct.ι (fun j ↦ (S j).X₂) i).app n).hom
      (((biproduct.π (fun j ↦ (S j).X₂) i).app n).hom x) = x := by
    have hid := congrArg (fun η : _ ⟶ _ ↦ (η.app n).hom x)
      (biproduct.total (f := fun j ↦ (S j).X₂))
    simp only [NatTrans.app_sum, NatTrans.comp_app, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id,
      LinearMap.id_apply] at hid
    exact hid
  change ((biproduct.map fun i ↦ (S i).f).app n).hom _ = x
  rw [map_sum]
  conv_rhs => rw [← hsum_id]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := DFunLike.congr_fun
    (congrArg (fun η : _ ⟶ _ ↦ (η.app n).hom) (biproduct.ι_map (fun j ↦ (S j).f) i)) (u i)
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  exact hc.trans (congrArg ((biproduct.ι (fun j ↦ (S j).X₂) i).app n).hom (hu i))

/-- Polymorphic biproduct assembly of `TwoRowChurchData` for the total shift functors. -/
private def mkTotalChurchData {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A]
    (H : ℕ → A ⥤ A) (D_tot S_tot K_tot : A ⥤ A)
    (D_i S_i K_i : Fin m → A ⥤ A) (X : A)
    (data : ∀ i : Fin m, TwoRowChurchData H (D_i i) (S_i i) (K_i i) X)
    (eK : ∀ p, (H p).obj (K_tot.obj X) ≅ ⨁ fun i : Fin m ↦ (H p).obj ((K_i i).obj X))
    (eD : ∀ p, (H p).obj (D_tot.obj X) ≅ ⨁ fun i : Fin m ↦ (H p).obj ((D_i i).obj X))
    (eS : ∀ p, S_tot.obj ((H p).obj X) ≅ ⨁ fun i : Fin m ↦ (S_i i).obj ((H p).obj X))
    (hBiExact : ∀ (S : Fin m → ShortComplex A), (∀ i, (S i).Exact) →
      ∀ hz : (biproduct.map fun i ↦ (S i).f) ≫ (biproduct.map fun i ↦ (S i).g) = 0,
        (ShortComplex.mk (biproduct.map fun i ↦ (S i).f)
          (biproduct.map fun i ↦ (S i).g) hz).Exact) :
    TwoRowChurchData H D_tot S_tot K_tot X where
  inMap p := (eK p).hom ≫ (biproduct.map fun i ↦ (data i).inMap p) ≫ (eS (p + 1)).inv
  outMap p := (eS (p + 1)).hom ≫ (biproduct.map fun i ↦ (data i).outMap p) ≫ (eD (p + 1)).inv
  diffMap p := (eD (p + 2)).hom ≫ (biproduct.map fun i ↦ (data i).diffMap p) ≫ (eK p).inv
  in_comp_out p := by
    have hmid : (biproduct.map fun i ↦ (data i).inMap p) ≫
        (biproduct.map fun i ↦ (data i).outMap p) = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, biproduct.map_π, zero_comp]
        rw [← Category.assoc, biproduct.map_π, Category.assoc, (data i).in_comp_out p, comp_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hmid, zero_comp, comp_zero]
  out_comp_diff p := by
    have hmid : (biproduct.map fun i ↦ (data i).outMap (p + 1)) ≫
        (biproduct.map fun i ↦ (data i).diffMap p) = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, biproduct.map_π, zero_comp]
        rw [← Category.assoc, biproduct.map_π, Category.assoc, (data i).out_comp_diff p, comp_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hmid, zero_comp, comp_zero]
  diff_comp_in p := by
    have hmid : (biproduct.map fun i ↦ (data i).diffMap p) ≫
        (biproduct.map fun i ↦ (data i).inMap p) = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, biproduct.map_π, zero_comp]
        rw [← Category.assoc, biproduct.map_π, Category.assoc, (data i).diff_comp_in p, comp_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hmid, zero_comp, comp_zero]
  exact_mid p := by
    let S : Fin m → ShortComplex A := fun i ↦
      ShortComplex.mk ((data i).inMap p) ((data i).outMap p) ((data i).in_comp_out p)
    have hz : (biproduct.map fun i ↦ (S i).f) ≫ (biproduct.map fun i ↦ (S i).g) = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, biproduct.map_π, zero_comp]
        rw [← Category.assoc, biproduct.map_π, Category.assoc, (S i).zero, comp_zero]
    refine ShortComplex.exact_of_iso ?_ (hBiExact S (fun i ↦ (data i).exact_mid p) hz)
    exact ShortComplex.isoMk (eK p).symm (eS (p + 1)).symm (eD (p + 1)).symm
      (by dsimp only [S]; simp only [Iso.symm_hom, Iso.inv_hom_id_assoc])
      (by dsimp only [S]; simp only [Iso.symm_hom, Iso.inv_hom_id_assoc])
  exact_out p := by
    let S : Fin m → ShortComplex A := fun i ↦
      ShortComplex.mk ((data i).outMap (p + 1)) ((data i).diffMap p) ((data i).out_comp_diff p)
    have hz : (biproduct.map fun i ↦ (S i).f) ≫ (biproduct.map fun i ↦ (S i).g) = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, biproduct.map_π, zero_comp]
        rw [← Category.assoc, biproduct.map_π, Category.assoc, (S i).zero, comp_zero]
    refine ShortComplex.exact_of_iso ?_ (hBiExact S (fun i ↦ (data i).exact_out p) hz)
    exact ShortComplex.isoMk (eS (p + 2)).symm (eD (p + 2)).symm (eK p).symm
      (by dsimp only [S]; simp only [Iso.symm_hom, Iso.inv_hom_id_assoc])
      (by dsimp only [S]; simp only [Iso.symm_hom, Iso.inv_hom_id_assoc])
  exact_in p := by
    let S : Fin m → ShortComplex A := fun i ↦
      ShortComplex.mk ((data i).diffMap p) ((data i).inMap p) ((data i).diff_comp_in p)
    have hz : (biproduct.map fun i ↦ (S i).f) ≫ (biproduct.map fun i ↦ (S i).g) = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, biproduct.map_π, zero_comp]
        rw [← Category.assoc, biproduct.map_π, Category.assoc, (S i).zero, comp_zero]
    refine ShortComplex.exact_of_iso ?_ (hBiExact S (fun i ↦ (data i).exact_in p) hz)
    exact ShortComplex.isoMk (eD (p + 2)).symm (eK p).symm (eS (p + 1)).symm
      (by dsimp only [S]; simp only [Iso.symm_hom, Iso.inv_hom_id_assoc])
      (by dsimp only [S]; simp only [Iso.symm_hom, Iso.inv_hom_id_assoc])
  epi_out_zero := by
    have : Epi (biproduct.map fun i : Fin m ↦ (data i).outMap 0) :=
      ⟨fun {Z} g h hgh ↦ biproduct.hom_ext' _ _ fun i ↦ by
        have : Epi ((data i).outMap 0) := (data i).epi_out_zero
        exact (cancel_epi ((data i).outMap 0)).1 <| by
          simpa only [biproduct.ι_map_assoc] using congrArg (biproduct.ι _ i ≫ ·) hgh⟩
    exact epi_comp _ _

private def totalShiftObjIso (V : CMod k (FIM m)) :
    totalShift.obj V ≅ ⨁ fun i : Fin m ↦ (shiftFunctor (k := k) i).obj V :=
  Iso.refl _

private def totalKerObjIso (V : CMod k (FIM m)) :
    totalKer.obj V ≅ ⨁ fun i : Fin m ↦ (kerShift (k := k) i).obj V :=
  Iso.refl _

private def totalCokerObjIso (V : CMod k (FIM m)) :
    totalCoker.obj V ≅ ⨁ fun i : Fin m ↦ (cokerShift (k := k) i).obj V :=
  Iso.refl _

/-- Identification `H_p(\mathbf{K} V) ≅ \bigoplus_i H_p(K_i V)`. -/
private def cHomologyTotalKerIso (V : CMod k (FIM m)) (p : ℕ) :
    (cHomology (k := k) (C := FIM m) p).obj (totalKer.obj V) ≅
      ⨁ fun i : Fin m ↦ (cHomology (k := k) (C := FIM m) p).obj ((kerShift i).obj V) :=
  (cHomology (k := k) (C := FIM m) p).mapIso (totalKerObjIso V) ≪≫
    additiveMapBiproductIso (cHomology (k := k) (C := FIM m) p) (fun i : Fin m ↦ (kerShift i).obj V)

/-- Identification `H_p(\mathbf{D} V) ≅ \bigoplus_i H_p(D_i V)`. -/
private def cHomologyTotalCokerIso (V : CMod k (FIM m)) (p : ℕ) :
    (cHomology (k := k) (C := FIM m) p).obj (totalCoker.obj V) ≅
      ⨁ fun i : Fin m ↦ (cHomology (k := k) (C := FIM m) p).obj ((cokerShift i).obj V) :=
  (cHomology (k := k) (C := FIM m) p).mapIso (totalCokerObjIso V) ≪≫
    additiveMapBiproductIso (cHomology (k := k) (C := FIM m) p)
      (fun i : Fin m ↦ (cokerShift i).obj V)

/-- Single instantiation of the total shift homology long exact sequence. -/
private def totalChurchLESData (V : CMod k (FIM m)) :
    TwoRowChurchData (cHomology (k := k) (C := FIM m))
      (totalCoker (k := k) (m := m)) (totalShift (k := k) (m := m))
      (totalKer (k := k) (m := m)) V :=
  mkTotalChurchData (cHomology (k := k) (C := FIM m))
    totalCoker totalShift totalKer
    (fun i ↦ cokerShift (k := k) i) (fun i ↦ shiftFunctor (k := k) i)
    (fun i ↦ kerShift (k := k) i) V
    (fun i ↦ churchLESData i V)
    (cHomologyTotalKerIso V) (cHomologyTotalCokerIso V)
    (fun p ↦ totalShiftObjIso ((cHomology (k := k) (C := FIM m) p).obj V))
    (fun S hEx hz ↦ biproduct_shortComplex_exact S hEx hz)

/-- Incoming map `H_p(\mathbf{K} V) ⟶ \mathbf{\Sigma} H_{p + 1}(V)` in the total shift homology
long exact sequence. -/
def totalChurchIn (V : CMod k (FIM m)) (p : ℕ) :
    (cHomology (k := k) (C := FIM m) p).obj (totalKer.obj V) ⟶
      totalShift.obj ((cHomology (k := k) (C := FIM m) (p + 1)).obj V) :=
  (totalChurchLESData V).inMap p

/-- Outgoing map `\mathbf{\Sigma} H_{p + 1}(V) ⟶ H_{p + 1}(\mathbf{D} V)` in the total shift
homology long exact sequence. -/
def totalChurchOut (V : CMod k (FIM m)) (p : ℕ) :
    totalShift.obj ((cHomology (k := k) (C := FIM m) (p + 1)).obj V) ⟶
      (cHomology (k := k) (C := FIM m) (p + 1)).obj (totalCoker.obj V) :=
  (totalChurchLESData V).outMap p

/-- Connecting differential `H_{p + 2}(\mathbf{D} V) ⟶ H_p(\mathbf{K} V)` in the total shift
homology long exact sequence. -/
def totalChurchDiff (V : CMod k (FIM m)) (p : ℕ) :
    (cHomology (k := k) (C := FIM m) (p + 2)).obj (totalCoker.obj V) ⟶
      (cHomology (k := k) (C := FIM m) p).obj (totalKer.obj V) :=
  (totalChurchLESData V).diffMap p

@[simp]
theorem totalChurchIn_comp_totalChurchOut (V : CMod k (FIM m)) (p : ℕ) :
    totalChurchIn V p ≫ totalChurchOut V p = 0 :=
  (totalChurchLESData V).in_comp_out p

@[simp]
theorem totalChurchOut_comp_totalChurchDiff (V : CMod k (FIM m)) (p : ℕ) :
    totalChurchOut V (p + 1) ≫ totalChurchDiff V p = 0 :=
  (totalChurchLESData V).out_comp_diff p

@[simp]
theorem totalChurchDiff_comp_totalChurchIn (V : CMod k (FIM m)) (p : ℕ) :
    totalChurchDiff V p ≫ totalChurchIn V p = 0 :=
  (totalChurchLESData V).diff_comp_in p

/-- Exactness at `\mathbf{\Sigma} H_{p + 1}(V)` in the total shift homology long exact sequence. -/
theorem totalChurch_exact_mid (V : CMod k (FIM m)) (p : ℕ) :
    (ShortComplex.mk (totalChurchIn V p) (totalChurchOut V p)
      (totalChurchIn_comp_totalChurchOut V p)).Exact :=
  (totalChurchLESData V).exact_mid p

/-- Exactness at `H_{p + 2}(\mathbf{D} V)` in the total shift homology long exact sequence. -/
theorem totalChurch_exact_out (V : CMod k (FIM m)) (p : ℕ) :
    (ShortComplex.mk (totalChurchOut V (p + 1)) (totalChurchDiff V p)
      (totalChurchOut_comp_totalChurchDiff V p)).Exact :=
  (totalChurchLESData V).exact_out p

/-- Exactness at `H_p(\mathbf{K} V)` in the total shift homology long exact sequence. -/
theorem totalChurch_exact_in (V : CMod k (FIM m)) (p : ℕ) :
    (ShortComplex.mk (totalChurchDiff V p) (totalChurchIn V p)
      (totalChurchDiff_comp_totalChurchIn V p)).Exact :=
  (totalChurchLESData V).exact_in p

/-- Surjectivity of `\mathbf{\Sigma} H_1(V) ⟶ H_1(\mathbf{D} V)` in the total shift sequence. -/
instance epi_totalChurchOut_zero (V : CMod k (FIM m)) :
    Epi (totalChurchOut V 0) :=
  (totalChurchLESData V).epi_out_zero

/-! #### Degree-bound consequences of Theorem 3.6 -/

/-- Individual shift degree bound:
`\deg(\Sigma_i H_{p + 1}(V)) \le \max\{t_p(K_i V), t_{p + 1}(D_i V)\}`. -/
theorem fimDeg_shiftFunctor_cHomology_le (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    fimDeg ((shiftFunctor (k := k) i).obj ((cHomology (k := k) (C := FIM m) (p + 1)).obj V)) ≤
      max (homDeg ((kerShift (k := k) i).obj V) p)
        (homDeg ((cokerShift (k := k) i).obj V) (p + 1)) :=
  fimDeg_le_of_exact (church_exact_mid i V p)

/-- Individual kernel homological degree bound:
`t_p(K_i V) \le \max\{t_{p + 2}(D_i V), \deg(\Sigma_i H_{p + 1}(V))\}`. -/
theorem homDeg_kerShift_le (i : Fin m) (V : CMod k (FIM m)) (p : ℕ) :
    homDeg ((kerShift (k := k) i).obj V) p ≤
      max (homDeg ((cokerShift (k := k) i).obj V) (p + 2))
        (fimDeg ((shiftFunctor (k := k) i).obj
          ((cHomology (k := k) (C := FIM m) (p + 1)).obj V))) :=
  fimDeg_le_of_exact (church_exact_in i V p)

/-- Total shift degree bound:
`\deg(\mathbf{\Sigma} H_{p + 1}(V)) \le \max\{t_p(\mathbf{K} V), t_{p + 1}(\mathbf{D} V)\}`. -/
theorem fimDeg_totalShift_cHomology_le (V : CMod k (FIM m)) (p : ℕ) :
    fimDeg (totalShift.obj ((cHomology (k := k) (C := FIM m) (p + 1)).obj V)) ≤
      max (homDeg (totalKer.obj V) p) (homDeg (totalCoker.obj V) (p + 1)) :=
  fimDeg_le_of_exact (totalChurch_exact_mid V p)

/-- Homological degree bound via total shift kernel and cokernel:
`t_{p + 1}(V) \le \max\{1 + t_p(\mathbf{K} V), 1 + t_{p + 1}(\mathbf{D} V)\}`. -/
theorem homDeg_succ_le_totalKer_totalCoker (V : CMod k (FIM m)) (p : ℕ) :
    homDeg V (p + 1) ≤
      max ((1 : WithTop ℤ) + homDeg (totalKer.obj V) p)
        ((1 : WithTop ℤ) + homDeg (totalCoker.obj V) (p + 1)) := by
  refine le_trans (fimDeg_le_one_add_totalShift ((cHomology (k := k) (C := FIM m) (p + 1)).obj V))
    (le_trans (add_le_add le_rfl (fimDeg_totalShift_cHomology_le V p)) ?_)
  rcases le_total (homDeg (totalKer.obj V) p) (homDeg (totalCoker.obj V) (p + 1)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h]; exact le_max_left _ _

/-- Total kernel homological degree bound:
`t_p(\mathbf{K} V) \le \max\{t_{p + 2}(\mathbf{D} V), \deg(\mathbf{\Sigma} H_{p + 1}(V))\}`. -/
theorem homDeg_totalKer_le (V : CMod k (FIM m)) (p : ℕ) :
    homDeg (totalKer.obj V) p ≤
      max (homDeg (totalCoker.obj V) (p + 2))
        (fimDeg (totalShift.obj ((cHomology (k := k) (C := FIM m) (p + 1)).obj V))) :=
  fimDeg_le_of_exact (totalChurch_exact_in V p)

end ChurchLES

/-! ### Section 4: Regularity of finite-degree modules (Corollary 3.7) -/

section FiniteDegreeRegularity

private theorem homDeg_le_add_of_fimDeg_le :
    ∀ (n : ℕ) (i : ℕ) (V : CMod k (FIM m)),
      fimDeg V ≤ (((n : ℤ) - 1 : ℤ) : WithTop ℤ) →
        homDeg V i ≤ (((i : ℤ) + ((n : ℤ) - 1) : ℤ) : WithTop ℤ)
  | 0, i, V, hV => by
    have hZ : IsZero V :=
      (fimDeg_eq_neg_one_iff V).1 (le_antisymm (by simpa using hV) (neg_one_le_fimDeg V))
    have hHi : IsZero ((cHomology (k := k) (C := FIM m) i).obj V) :=
      (cHomology (k := k) (C := FIM m) i).map_isZero hZ
    have hdeg : homDeg V i = ((-1 : ℤ) : WithTop ℤ) := (fimDeg_eq_neg_one_iff _).2 hHi
    rw [hdeg]
    exact WithTop.coe_le_coe.2 (by omega)
  | n + 1, 0, V, hV => by
    rw [homDeg_zero_eq]
    refine le_trans (fimDeg_le_of_epi (cHomologyZeroπ V)) (le_trans hV ?_)
    exact WithTop.coe_le_coe.2 (by omega)
  | n + 1, i + 1, V, hV => by
    have hd : fimDeg V ≤ ((n : ℤ) : WithTop ℤ) := by
      simpa [Nat.cast_add] using hV
    have hK_deg : fimDeg (totalKer.obj V) ≤ ((n : ℤ) : WithTop ℤ) :=
      fimDeg_biproduct_le _ (WithTop.coe_le_coe.2 (by omega)) fun j ↦
        le_trans (fimDeg_le_of_mono (kerShiftι j V)) hd
    have hD_deg : fimDeg (totalCoker.obj V) ≤ (((n : ℤ) - 1 : ℤ) : WithTop ℤ) :=
      fimDeg_biproduct_le _ (WithTop.coe_le_coe.2 (by omega)) fun j ↦
        le_trans (fimDeg_le_of_epi (cokerShiftπ j V)) (fimDeg_shiftFunctor_le j V (by omega) hd)
    have hK_hom : homDeg (totalKer.obj V) i ≤ (((i : ℤ) + (n : ℤ) : ℤ) : WithTop ℤ) := by
      have := homDeg_le_add_of_fimDeg_le (n + 1) i (totalKer.obj V)
        (by simpa [Nat.cast_add] using hK_deg)
      simpa [Nat.cast_add] using this
    have hD_hom : homDeg (totalCoker.obj V) (i + 1) ≤
        ((((i + 1 : ℕ) : ℤ) + ((n : ℤ) - 1) : ℤ) : WithTop ℤ) :=
      homDeg_le_add_of_fimDeg_le n (i + 1) (totalCoker.obj V) hD_deg
    refine le_trans (homDeg_succ_le_totalKer_totalCoker V i) (max_le ?_ ?_)
    · refine le_trans (add_le_add le_rfl hK_hom) ?_
      change (((1 : ℤ) + ((i : ℤ) + (n : ℤ)) : ℤ) : WithTop ℤ) ≤ _
      exact WithTop.coe_le_coe.2 (by omega)
    · refine le_trans (add_le_add le_rfl hD_hom) ?_
      change (((1 : ℤ) + (((i + 1 : ℕ) : ℤ) + ((n : ℤ) - 1)) : ℤ) : WithTop ℤ) ≤ _
      exact WithTop.coe_le_coe.2 (by omega)

/-- If an `FI^m`-module `V` has finite degree `\deg(V) < \infty`, then
`\mathrm{reg}(V) \le \deg(V)`. -/
theorem fimReg_le_fimDeg_of_lt_top (V : CMod k (FIM m)) (h : fimDeg V < ⊤) :
    fimReg V ≤ fimDeg V := by
  cases hd : fimDeg V with
  | top => exact (lt_irrefl ⊤ (hd ▸ h)).elim
  | coe d =>
    have hd_ge : -1 ≤ d := WithTop.coe_le_coe.1 (hd ▸ neg_one_le_fimDeg V)
    rw [fimReg_le_coe_iff V hd_ge]
    intro i
    have hle : fimDeg V ≤ ((((d + 1).toNat : ℤ) - 1 : ℤ) : WithTop ℤ) := by
      rw [hd]; exact WithTop.coe_le_coe.2 (by omega)
    have hres := homDeg_le_add_of_fimDeg_le (d + 1).toNat i V hle
    exact le_trans hres (WithTop.coe_le_coe.2 (by omega))

end FiniteDegreeRegularity

/-! ### Section 5: Li–Yu Theorem 1.3 (vanishing of higher homology from `H_1 = 0`) -/

section LiYuVanishing

private theorem homDeg_totalCoker_zero_le (Q : CMod k (FIM m)) {d : ℤ} (hd : 0 ≤ d)
    (hQ : homDeg Q 0 ≤ (d : WithTop ℤ)) :
    homDeg (totalCoker.obj Q) 0 ≤ ((d - 1 : ℤ) : WithTop ℤ) := by
  rw [homDeg_zero_eq,
    fimDeg_of_iso ((cHomologyZero (k := k) (C := FIM m)).mapIso (totalCokerObjIso Q) ≪≫
      additiveMapBiproductIso (cHomologyZero (k := k) (C := FIM m))
        (fun i : Fin m ↦ (cokerShift i).obj Q))]
  refine fimDeg_biproduct_le _ (WithTop.coe_le_coe.2 (by omega)) fun i ↦ ?_
  have he : fimDeg ((cHomologyZero (k := k) (C := FIM m)).obj ((cokerShift i).obj Q)) =
      fimDeg ((shiftFunctor i).obj ((cHomologyZero (k := k) (C := FIM m)).obj Q)) :=
    fimDeg_of_iso ((cHomologyZeroCompCokerShiftIso (k := k) i).app Q)
  rw [he]
  exact fimDeg_shiftFunctor_le i ((cHomologyZero (k := k) (C := FIM m)).obj Q) hd
    (homDeg_zero_eq Q ▸ hQ)

private theorem isZero_cHomology_succ_of_homDeg_le_zero (Q : CMod k (FIM m)) (p : ℕ)
    (h : homDeg Q (p + 1) ≤ ((0 : ℤ) : WithTop ℤ)) :
    IsZero ((cHomology (k := k) (C := FIM m) (p + 1)).obj Q) := by
  have h' : ∀ n : FIM m, (0 : ℤ) < (fimWeight n : ℤ) →
      IsZero (((cHomology (k := k) (C := FIM m) (p + 1)).obj Q).obj n) :=
    (fimDeg_le_coe_iff _ (by omega)).1 h
  refine isZero_cMod_of_forall fun x ↦ ?_
  by_cases hx : fimWeight x = 0
  · rw [fimWeight_eq_zero_iff.1 hx]
    exact isZero_cHomology_succ_obj_zero Q p
  · exact h' x (by omega)

private theorem isZero_cHomology_succ_of_isZero_one_aux :
    ∀ (n : ℕ) (Q : CMod k (FIM m)),
      homDeg Q 0 ≤ (((n : ℤ) - 1 : ℤ) : WithTop ℤ) →
      IsZero ((cHomology (k := k) (C := FIM m) 1).obj Q) →
      ∀ i : ℕ, IsZero ((cHomology (k := k) (C := FIM m) (i + 1)).obj Q)
  | 0, Q, h0, _, i => by
    have hZ : IsZero Q := (homDeg_zero_le_neg_one_iff Q).1 (by simpa using h0)
    exact (cHomology (k := k) (C := FIM m) (i + 1)).map_isZero hZ
  | n + 1, Q, h0, h1, i => by
    have h0' : homDeg Q 0 ≤ ((n : ℤ) : WithTop ℤ) := by simpa [Nat.cast_add] using h0
    have hD1 : IsZero ((cHomology (k := k) (C := FIM m) 1).obj (totalCoker.obj Q)) :=
      IsZero.of_epi (totalChurchOut Q 0) (totalShift.map_isZero h1)
    have hD0 : homDeg (totalCoker.obj Q) 0 ≤ (((n : ℤ) - 1 : ℤ) : WithTop ℤ) :=
      homDeg_totalCoker_zero_le Q (by omega) h0'
    have hD : ∀ j : ℕ,
        IsZero ((cHomology (k := k) (C := FIM m) (j + 1)).obj (totalCoker.obj Q)) :=
      isZero_cHomology_succ_of_isZero_one_aux n (totalCoker.obj Q) hD0 hD1
    have hK0 : IsZero ((cHomology (k := k) (C := FIM m) 0).obj (totalKer.obj Q)) :=
      (totalChurch_exact_in Q 0).isZero_of_both_isZero (hD 1) (totalShift.map_isZero h1)
    have hK : IsZero (totalKer.obj Q) :=
      isZero_of_isZero_cHomologyZero (totalKer.obj Q)
        (hK0.of_iso (cHomologyZeroIso.app (totalKer.obj Q)).symm)
    have hShift : IsZero (totalShift.obj ((cHomology (k := k) (C := FIM m) (i + 1)).obj Q)) :=
      (totalChurch_exact_mid Q i).isZero_of_both_isZero
        ((cHomology (k := k) (C := FIM m) i).map_isZero hK) (hD i)
    have hdeg_le : homDeg Q (i + 1) ≤ ((0 : ℤ) : WithTop ℤ) := by
      have h1_le := fimDeg_le_one_add_totalShift ((cHomology (k := k) (C := FIM m) (i + 1)).obj Q)
      rw [(fimDeg_eq_neg_one_iff _).2 hShift] at h1_le
      exact le_trans h1_le (by change (((1 : ℤ) + (-1 : ℤ) : ℤ) : WithTop ℤ) ≤ _; simp)
    exact isZero_cHomology_succ_of_homDeg_le_zero Q i hdeg_le

/-- If an `FI^m`-module `Q` satisfies `t_0(Q) < \infty` and `H_1(Q) = 0`, then
`H_{i + 1}(Q) = 0` for all `i : ℕ`. -/
theorem isZero_cHomology_succ_of_isZero_one {Q : CMod k (FIM m)}
    (h0 : homDeg Q 0 < ⊤) (h1 : IsZero ((cHomology (k := k) (C := FIM m) 1).obj Q)) (i : ℕ) :
    IsZero ((cHomology (k := k) (C := FIM m) (i + 1)).obj Q) := by
  cases hd : homDeg Q 0 with
  | top => exact (lt_irrefl ⊤ (hd ▸ h0)).elim
  | coe d =>
    have hd_ge : -1 ≤ d := WithTop.coe_le_coe.1 (hd ▸ neg_one_le_homDeg Q 0)
    exact isZero_cHomology_succ_of_isZero_one_aux (d + 1).toNat Q
      (by rw [hd]; exact WithTop.coe_le_coe.2 (by omega)) h1 i

end LiYuVanishing

/-! ### Section 6: Church–Ellenberg Theorem A (`m = 1`) -/

section ChurchEllenberg

private def biproductFinOneIso {C : Type*} [Category* C] [Preadditive C]
    (X : Fin 1 → C) [HasBiproduct X] : (⨁ X) ≅ X 0 where
  hom := biproduct.π X 0
  inv := biproduct.ι X 0
  hom_inv_id := biproduct.hom_ext _ _ fun i ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    simp
  inv_hom_id := biproduct.ι_π_self X 0

private theorem tildeSubmodule_kerShift_one_eq_bot (V : CMod k (FIM 1)) (n : FIM 1) :
    tildeSubmodule ((kerShift (k := k) (0 : Fin 1)).obj V) n = ⊥ := by
  rw [eq_bot_iff, tildeSubmodule_le_iff]
  intro W hWn f v
  have hlt : W.val 0 < n.val 0 := by
    have hle := FIM.val_le_of_hom f 0
    have hne : W ≠ n := ne_of_homStrictRel hWn
    by_contra hge
    apply hne
    ext j
    obtain rfl : j = 0 := Fin.eq_zero j
    omega
  rw [kerShift_map_eq_zero_of_lt (0 : Fin 1) V f hlt v]
  exact Submodule.zero_mem _

private theorem fimDeg_kerShift_one_eq_homDeg_zero (V : CMod k (FIM 1)) :
    fimDeg ((kerShift (k := k) (0 : Fin 1)).obj V) =
      homDeg ((kerShift (k := k) (0 : Fin 1)).obj V) 0 := by
  rw [homDeg_zero_eq]
  refine fimDeg_of_iso (NatIso.ofComponents (fun n ↦
      (Submodule.quotEquivOfEqBot _ (tildeSubmodule_kerShift_one_eq_bot V n)).symm.toModuleIso)
    fun {n₁ n₂} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl)

private theorem homDeg_succ_le_kerShift_cokerShift_one (V : CMod k (FIM 1)) (p : ℕ) :
    homDeg V (p + 1) ≤
      max ((1 : WithTop ℤ) + homDeg ((kerShift (k := k) (0 : Fin 1)).obj V) p)
        ((1 : WithTop ℤ) + homDeg ((cokerShift (k := k) (0 : Fin 1)).obj V) (p + 1)) := by
  let eK : totalKer.obj V ≅ (kerShift (k := k) (0 : Fin 1)).obj V :=
    biproductFinOneIso fun i : Fin 1 ↦ (kerShift (k := k) i).obj V
  let eD : totalCoker.obj V ≅ (cokerShift (k := k) (0 : Fin 1)).obj V :=
    biproductFinOneIso fun i : Fin 1 ↦ (cokerShift (k := k) i).obj V
  simpa only [homDeg_of_iso eK p, homDeg_of_iso eD (p + 1)] using
    homDeg_succ_le_totalKer_totalCoker V p

private theorem homDeg_succ_le_churchEllenberg_aux :
    ∀ (n : ℕ) {r : ℤ}, 0 ≤ r → ∀ {V : CMod k (FIM 1)},
      IsPresentedInDegLE V (n : ℤ) r →
      ∀ p : ℕ, homDeg V (p + 1) ≤ ((((p + 1 : ℕ) : ℤ) + ((n : ℤ) + r - 1) : ℤ) : WithTop ℤ)
  | n, r, hr, V, hV, p => by
    by_cases hr0 : r = 0
    · subst hr0
      have h1 : IsZero ((cHomology (k := k) (C := FIM 1) 1).obj V) :=
        isZero_cHomology_succ_of_homDeg_le_zero V 0 hV.homDeg_one_le
      have h0 : homDeg V 0 < ⊤ :=
        lt_of_le_of_lt hV.homDeg_zero_le (WithTop.coe_lt_top _)
      have hp := isZero_cHomology_succ_of_isZero_one h0 h1 p
      have hdeg : homDeg V (p + 1) = ((-1 : ℤ) : WithTop ℤ) := (fimDeg_eq_neg_one_iff _).2 hp
      rw [hdeg]
      exact WithTop.coe_le_coe.2 (by omega)
    · have hr1 : 1 ≤ r := by omega
      let K := (kerShift (k := k) (0 : Fin 1)).obj V
      let D := (cokerShift (k := k) (0 : Fin 1)).obj V
      have hD_pres : IsPresentedInDegLE D ((n : ℤ) - 1) (r - 1) :=
        isPresentedInDegLE_cokerShift_sharp (0 : Fin 1) (by omega) hr hV
      have hShift1 : fimDeg ((shiftFunctor (k := k) (0 : Fin 1)).obj
          ((cHomology (k := k) (C := FIM 1) 1).obj V)) ≤ ((r - 1 : ℤ) : WithTop ℤ) :=
        fimDeg_shiftFunctor_le (0 : Fin 1) _ hr hV.homDeg_one_le
      cases n with
      | zero =>
        have hD_zero : IsZero D := (homDeg_zero_le_neg_one_iff D).1 (by
          simpa using hD_pres.homDeg_zero_le)
        have hD_hom : ∀ q : ℕ, homDeg D q = ((-1 : ℤ) : WithTop ℤ) := fun q ↦
          (fimDeg_eq_neg_one_iff _).2 ((cHomology (k := k) (C := FIM 1) q).map_isZero hD_zero)
        have hK_deg : fimDeg K ≤ ((r - 1 : ℤ) : WithTop ℤ) := by
          rw [fimDeg_kerShift_one_eq_homDeg_zero V]
          refine le_trans (homDeg_kerShift_le (0 : Fin 1) V 0) (max_le ?_ hShift1)
          rw [hD_hom 2]; exact WithTop.coe_le_coe.2 (by omega)
        have hK_reg : fimReg K ≤ ((r - 1 : ℤ) : WithTop ℤ) :=
          le_trans (fimReg_le_fimDeg_of_lt_top K (lt_of_le_of_lt hK_deg (WithTop.coe_lt_top _)))
            hK_deg
        have hK_p : homDeg K p ≤ (((p : ℤ) + (r - 1) : ℤ) : WithTop ℤ) :=
          (fimReg_le_coe_iff K (by omega)).1 hK_reg p
        refine le_trans (homDeg_succ_le_kerShift_cokerShift_one V p) (max_le ?_ ?_)
        · refine le_trans (add_le_add le_rfl hK_p) ?_
          change (((1 : ℤ) + ((p : ℤ) + (r - 1)) : ℤ) : WithTop ℤ) ≤ _
          exact WithTop.coe_le_coe.2 (by omega)
        · rw [hD_hom (p + 1)]
          change (((1 : ℤ) + (-1 : ℤ) : ℤ) : WithTop ℤ) ≤ _
          exact WithTop.coe_le_coe.2 (by omega)
      | succ n' =>
        have hD_pres' : IsPresentedInDegLE D (n' : ℤ) (r - 1) := by
          simpa [Nat.cast_add] using hD_pres
        have hD_hom : ∀ q : ℕ, homDeg D (q + 1) ≤
            ((((q + 1 : ℕ) : ℤ) + ((n' : ℤ) + (r - 1) - 1) : ℤ) : WithTop ℤ) :=
          homDeg_succ_le_churchEllenberg_aux n' (by omega) hD_pres'
        have hK_deg : fimDeg K ≤ ((((n' + 1 : ℕ) : ℤ) + r - 1 : ℤ) : WithTop ℤ) := by
          rw [fimDeg_kerShift_one_eq_homDeg_zero V]
          refine le_trans (homDeg_kerShift_le (0 : Fin 1) V 0) (max_le ?_ ?_)
          · exact le_trans (hD_hom 1) (WithTop.coe_le_coe.2 (by omega))
          · exact le_trans hShift1 (WithTop.coe_le_coe.2 (by omega))
        have hK_reg : fimReg K ≤ ((((n' + 1 : ℕ) : ℤ) + r - 1 : ℤ) : WithTop ℤ) :=
          le_trans (fimReg_le_fimDeg_of_lt_top K (lt_of_le_of_lt hK_deg (WithTop.coe_lt_top _)))
            hK_deg
        have hK_p : homDeg K p ≤
            (((p : ℤ) + (((n' + 1 : ℕ) : ℤ) + r - 1) : ℤ) : WithTop ℤ) :=
          (fimReg_le_coe_iff K (by omega)).1 hK_reg p
        refine le_trans (homDeg_succ_le_kerShift_cokerShift_one V p) (max_le ?_ ?_)
        · refine le_trans (add_le_add le_rfl hK_p) ?_
          change (((1 : ℤ) + ((p : ℤ) + (((n' + 1 : ℕ) : ℤ) + r - 1)) : ℤ) : WithTop ℤ) ≤ _
          exact WithTop.coe_le_coe.2 (by omega)
        · refine le_trans (add_le_add le_rfl (hD_hom p)) ?_
          change (((1 : ℤ) + (((p + 1 : ℕ) : ℤ) + ((n' : ℤ) + (r - 1) - 1)) : ℤ) : WithTop ℤ) ≤ _
          exact WithTop.coe_le_coe.2 (by omega)

/-- If an `FIM 1`-module `V` is generated in degree `≤ d` and related in degree `≤ r` (with
`d, r ≥ -1`), then `\mathrm{reg}(V) \le \rho_1(d, r)`. -/
theorem fimReg_le_rho_one {V : CMod k (FIM 1)} {d r : ℤ} (hd : -1 ≤ d) (hr : -1 ≤ r)
    (hV : IsPresentedInDegLE V d r) :
    fimReg V ≤ (rho 1 d r : WithTop ℤ) := by
  have hrho_ge : -1 ≤ rho 1 d r := neg_one_le_rho (by omega) hd
  rw [fimReg_le_coe_iff V hrho_ge]
  intro i
  rw [rho_one]
  by_cases hd0 : d = -1
  · subst hd0
    have hZ : IsZero V := (homDeg_zero_le_neg_one_iff V).1 hV.homDeg_zero_le
    have hdeg : homDeg V i = ((-1 : ℤ) : WithTop ℤ) :=
      (fimDeg_eq_neg_one_iff _).2 ((cHomology (k := k) (C := FIM 1) i).map_isZero hZ)
    rw [hdeg]
    exact WithTop.coe_le_coe.2 (by omega)
  · by_cases hr0 : r = -1
    · subst hr0
      cases i with
      | zero => exact le_trans hV.homDeg_zero_le (WithTop.coe_le_coe.2 (by omega))
      | succ p =>
        obtain ⟨S, rfl, hS, hP, hU⟩ := hV
        have hU0 : IsZero S.X₁ := (homDeg_zero_le_neg_one_iff S.X₁).1 hU
        have : IsIso S.g := (ShortComplex.ShortExact.isIso_g_iff hS).2 hU0
        have : Projective S.X₂ := hP.projective
        have : Projective S.X₃ := Projective.of_iso (asIso S.g) inferInstance
        rw [homDeg_succ_of_projective S.X₃ p]
        exact WithTop.coe_le_coe.2 (by omega)
    · cases i with
      | zero => exact le_trans hV.homDeg_zero_le (WithTop.coe_le_coe.2 (by omega))
      | succ p =>
        have hpres : IsPresentedInDegLE V (d.toNat : ℤ) r := by
          have : (d.toNat : ℤ) = d := by omega
          rwa [this]
        have h := homDeg_succ_le_churchEllenberg_aux d.toNat (by omega) hpres p
        exact le_trans h (WithTop.coe_le_coe.2 (by omega))

end ChurchEllenberg

end Papers.arxiv_2407_20428

end
