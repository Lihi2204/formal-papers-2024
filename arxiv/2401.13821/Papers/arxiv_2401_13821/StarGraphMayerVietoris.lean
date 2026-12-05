module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Wawrykow, "Homology generators and
   relations for the ordered configuration space of a star graph", arXiv:2401.13821,
   https://arxiv.org/abs/2401.13821, DOI: https://doi.org/10.1090/btran/241. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SpectralSequence.MayerVietoris
public import Papers.arxiv_2401_13821.StarGraphCover

import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.DirectSum.Finsupp
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Čech–Mayer–Vietoris ↔ $\mathrm{FI}_{k,o}$ Two-Step Presentation Bridge

This module connects the Čech–Mayer–Vietoris five-term exact sequence of the good open cover
$\mathcal{U}_{n+1, k} = \{U'_{i, j}\}$ of $F_{n+1}(\Gamma_k)$ constructed in
`Papers.arxiv_2401_13821.StarGraphCover` with the $\mathrm{FI}_{k,o}$ insertion maps
`stepInsertMap`, `twoStepRelMap`, and `stepInsertQuotMap` on `starConfigHomologyModule k R 1`:

1. `stepInsertMap` agrees with `AlgebraicTopology.cechCoverH1Map` under `starCoverDomEquiv`, so
   surjectivity of `stepInsertMap` in degree $n \ge 1$ ($k \ge 3$) is equivalent to
   $H_1(\lvert\Delta_{n+1, k}\rvert; R) = 0$.
2. Under `starCoverDomEquiv`, the image of `AlgebraicTopology.cechPairDiff` equals the image of
   `FIOrderedModule.twoStepRelMap`, inducing a canonical $R$-linear isomorphism
   $\ker(\mathrm{stepInsertQuotMap}_n) \cong H_2(\lvert\Delta_{n+2, k}\rvert; R)$.

## Main declarations

- `StarGraphConfig.starCoverDomEquiv`: canonical $R$-linear equivalence
  $\bigoplus_{p} H_1(U'_p; R) \simeq_R$
  $(\mathrm{Fin}(n+1) \times \mathrm{Fin}\,k \to_0 H_1(F_n(\Gamma_k); R))$.
- `StarGraphConfig.stepInsertMap_comp_starCoverDomEquiv`: compatibility of `stepInsertMap` with
  `AlgebraicTopology.cechCoverH1Map`.
- `StarGraphConfig.surjective_stepInsertMap_iff_isZero_chessboard_H1`: surjectivity of
  `stepInsertMap` iff $H_1(\lvert\Delta_{n+1, k}\rvert; R) = 0$.
- `StarGraphConfig.map_range_cechPairDiff_eq_range_twoStepRelMap`: identification of pairwise Čech
  relations with two-step $\mathrm{FI}_{k,o}$ commutation relations.
- `StarGraphConfig.kerStepInsertQuotMapLinearEquiv`,
  `StarGraphConfig.ker_stepInsertQuotMap_eq_bot_iff_isZero_chessboard_H2`:
  $\ker(\mathrm{stepInsertQuotMap}_n) \simeq_R H_2(\lvert\Delta_{n+2, k}\rvert; R)$ and its
  vanishing equivalence.
- `StarGraphConfig.starComplexOutermostDeformation`,
  `StarGraphConfig.starComplexOutermostHomotopyEquiv`,
  `StarGraphConfig.starCoverLeafDeformHomotopy`,
  `StarGraphConfig.starCoverLeafHomotopyEquiv`:
  strong deformation retractions for $U_{i, j} \subseteq U'_{i, j}$ in both $|K_{n+1}(\Gamma_k)|$
  and $F_{n+1}(\Gamma_k)$.
- `StarGraphConfig.starConfigNerveHomologyIsoChessboard`,
  `StarGraphConfig.starConfigCechRowZeroHomologyIsoNerve`,
  `StarGraphConfig.starConfigCechRowZeroHomologyIsoChessboard`:
  identifications $E^2_{p, 0} \cong H_p(|N(\mathcal{U}_{n+1, k})|; R) \cong
  H_p(|\Delta_{n+1, k}|; R)$.

## Source correspondence

References are to `RepStabStarGraphspostsubmissionfixes.tex`:

- `\label{E2 of mayer--vietoris}`, `\label{E210 is 0}`:
  `StarGraphConfig.starConfigNerveHomologyIsoChessboard`,
  `StarGraphConfig.starConfigCechRowZeroHomologyIsoNerve`,
  `StarGraphConfig.starConfigCechRowZeroHomologyIsoChessboard`,
  `StarGraphConfig.stepInsertMap_comp_starCoverDomEquiv`,
  `StarGraphConfig.surjective_stepInsertMap_iff_isZero_chessboard_H1`,
  `StarGraphConfig.map_range_cechPairDiff_eq_range_twoStepRelMap`,
  `StarGraphConfig.kerStepInsertQuotMapLinearEquiv`,
  `StarGraphConfig.ker_stepInsertQuotMap_eq_bot_iff_isZero_chessboard_H2`
- `\label{retract to get good cover}`:
  `StarGraphConfig.starComplexOutermostDeformation`,
  `StarGraphConfig.starComplexOutermostHomotopyEquiv`,
  `StarGraphConfig.starCoverLeafDeformHomotopy`,
  `StarGraphConfig.starCoverLeafHomotopyEquiv`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13821

open AbstractSimplicialComplex CategoryTheory Limits Topology TopologicalSpace AlgebraicTopology
open RepresentationStability
open PaperLib.Topology
open scoped ContinuousMap DirectSum

namespace StarGraphConfig

/-- Definitional `R`-linear equivalence identifying `H₁(starConfigTop k n; R)` with
`(starConfigHomologyModule k R 1).obj n`. -/
def starConfigHomologyObjEquiv (k n : ℕ) (R : Type) [CommRing R] :
    ↥(((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
        (starConfigTop k n)) ≃ₗ[R]
      (starConfigHomologyModule k R 1).obj n :=
  LinearEquiv.refl R _

/-- `R`-linear equivalence `H₁(U'_p; R) ≃ₗ[R] (starConfigHomologyModule k R 1).obj n`. -/
def starCoverMemberHomologyEquiv (k n : ℕ) (R : Type) [CommRing R]
    (p : Lex (Fin (n + 1) × Fin k)) :
    ↥(((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat (starConfigTop k (n + 1))).obj (starConfigOpenCover k n p))) ≃ₗ[R]
      (starConfigHomologyModule k R 1).obj n :=
  (((starCoverMemberHomotopyEquiv k n p).singularHomologyIso
    (ModuleCat.of R R) 1).toLinearEquiv).trans (starConfigHomologyObjEquiv k n R)

/-- `R`-linear equivalence
`H₁(U'_{p₁} ⊓ U'_{p₂}; R) ≃ₗ[R] (starConfigHomologyModule k R 1).obj n`. -/
def starCoverPairHomologyEquiv (k n : ℕ) (R : Type) [CommRing R]
    {p₁ p₂ : Lex (Fin (n + 2) × Fin k)} (hp : p₁ < p₂) (hi : (ofLex p₁).1 ≠ (ofLex p₂).1)
    (hj : (ofLex p₁).2 ≠ (ofLex p₂).2) :
    ↥(((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat (starConfigTop k (n + 2))).obj
          (starConfigOpenCover k (n + 1) p₁ ⊓ starConfigOpenCover k (n + 1) p₂))) ≃ₗ[R]
      (starConfigHomologyModule k R 1).obj n :=
  (((starCoverPairHomotopyEquiv k n hp hi hj).singularHomologyIso
    (ModuleCat.of R R) 1).toLinearEquiv).trans (starConfigHomologyObjEquiv k n R)

/-- Canonical `R`-linear equivalence identifying the direct sum
`⨁ p : Lex (Fin (n + 1) × Fin k), H₁(U'_p; R)` with
`(Fin (n + 1) × Fin k) →₀ (starConfigHomologyModule k R 1).obj n`. -/
def starCoverDomEquiv (k n : ℕ) (R : Type) [CommRing R] :
    (⨁ p : Lex (Fin (n + 1) × Fin k),
        ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat (starConfigTop k (n + 1))).obj (starConfigOpenCover k n p))) ≃ₗ[R]
      (Fin (n + 1) × Fin k →₀ (starConfigHomologyModule k R 1).obj n) :=
  let eSum := DirectSum.congrLinearEquiv (starCoverMemberHomologyEquiv k n R)
  (eSum.trans (finsuppLEquivDirectSum R ((starConfigHomologyModule k R 1).obj n)
    (Lex (Fin (n + 1) × Fin k))).symm).trans (Finsupp.domLCongr toLex.symm)

private lemma starCoverDomEquiv_lof (k n : ℕ) (R : Type) [CommRing R]
    (p : Lex (Fin (n + 1) × Fin k))
    (y : ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat (starConfigTop k (n + 1))).obj (starConfigOpenCover k n p))) :
    starCoverDomEquiv k n R (DirectSum.lof R _ _ p y) =
      Finsupp.single (ofLex p) (starCoverMemberHomologyEquiv k n R p y) := by
  dsimp only [starCoverDomEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  change (Finsupp.domLCongr toLex.symm)
    ((finsuppLEquivDirectSum R ((starConfigHomologyModule k R 1).obj n)
      (Lex (Fin (n + 1) × Fin k))).symm
      (DirectSum.lmap (fun q ↦ (starCoverMemberHomologyEquiv k n R q).toLinearMap)
        (DirectSum.lof R _ _ p y))) = _
  rw [DirectSum.lmap_lof, finsuppLEquivDirectSum_symm_lof, Finsupp.domLCongr_single]; rfl

/-- Under `starCoverDomEquiv`, `stepInsertMap` agrees with `AlgebraicTopology.cechCoverH1Map`. -/
theorem stepInsertMap_comp_starCoverDomEquiv (k n : ℕ) (R : Type) [CommRing R] :
    (FIOrderedModule.stepInsertMap (starConfigHomologyModule k R 1) n).comp
        (starCoverDomEquiv k n R).toLinearMap =
      (AlgebraicTopology.cechCoverH1Map (starConfigOpenCover k n) R).hom := by
  refine DirectSum.linearMap_ext _ fun p ↦ LinearMap.ext fun y ↦ ?_
  change FIOrderedModule.stepInsertMap (starConfigHomologyModule k R 1) n
      (starCoverDomEquiv k n R (DirectSum.lof R _ _ p y)) =
    AlgebraicTopology.cechCoverH1Map (starConfigOpenCover k n) R (DirectSum.lof R _ _ p y)
  rw [starCoverDomEquiv_lof]
  change FIOrderedModule.stepInsertMap (starConfigHomologyModule k R 1) n
      (Finsupp.single ((ofLex p).1, (ofLex p).2) (starCoverMemberHomologyEquiv k n R p y)) = _
  rw [FIOrderedModule.stepInsertMap_single, AlgebraicTopology.cechCoverH1Map_lof,
    AlgebraicTopology.cechOpenHInclusion_def, starConfigHomologyModule_map]
  let invM : starConfigTop k n ⟶
      (Opens.toTopCat (starConfigTop k (n + 1))).obj (starConfigOpenCover k n p) :=
    TopCat.ofHom (starCoverMemberHomotopyEquiv k n p).invFun
  let fTop : starConfigTop k n ⟶ starConfigTop k (n + 1) :=
    TopCat.ofHom ((starConfigFIOrderedSpace k).map
      (FIOrderedHom.insertAt n (ofLex p).1 (ofLex p).2))
  have hcomp : fTop = invM ≫ Opens.inclusion' (starConfigOpenCover k n p) := by
    refine TopCat.ext fun z ↦ OrderedConfigurationSpace.ext fun a ↦ ?_
    exact congrArg (fun c : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)) ↦ c a)
      (congrFun (congrArg DFunLike.coe
        (starCoverMemberHomotopyEquiv_inv_comp_incl k n p)) z).symm
  change (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map fTop)
      (starCoverMemberHomologyEquiv k n R p y) = _
  let isoM := (starCoverMemberHomotopyEquiv k n p).singularHomologyIso (ModuleCat.of R R) 1
  have hinvM : ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map
      invM = isoM.inv :=
    (ContinuousMap.HomotopyEquiv.singularHomologyIso_inv _ (ModuleCat.of R R) 1).symm
  rw [hcomp, Functor.map_comp, hinvM]
  change (isoM.hom ≫ isoM.inv ≫
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map
        (Opens.inclusion' (starConfigOpenCover k n p))) y = _
  rw [isoM.hom_inv_id_assoc]; rfl

/-- Surjectivity of `stepInsertMap (starConfigHomologyModule k R 1) n` (`k ≥ 3`, `n ≥ 1`) is
equivalent to vanishing of `H₁(|chessboardComplex (n + 1) k|; R)`. -/
theorem surjective_stepInsertMap_iff_isZero_chessboard_H1 {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (R : Type) [CommRing R] :
    Function.Surjective (FIOrderedModule.stepInsertMap (starConfigHomologyModule k R 1) n) ↔
      IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex (n + 1) k)))) := by
  let U := starConfigOpenCover k n
  have hcover := iUnion_starConfigOpenCover_eq_univ k hn
  have hU := nonempty_starConfigOpenCover k n
  have hconn := fun s hs hne ↦ pathConnectedSpace_finset_inf_starConfigOpenCover hk n s hs hne
  have heq : (FIOrderedModule.stepInsertMap (starConfigHomologyModule k R 1) n) ∘
      ⇑(starCoverDomEquiv k n R) = ⇑(AlgebraicTopology.cechCoverH1Map U R).hom := by
    ext x; exact congrArg (fun f : _ →ₗ[R] _ ↦ f x) (stepInsertMap_comp_starCoverDomEquiv k n R)
  have hsurj_iff : Function.Surjective
        (FIOrderedModule.stepInsertMap (starConfigHomologyModule k R 1) n) ↔
      Function.Surjective (AlgebraicTopology.cechCoverH1Map U R) := by
    rw [← heq]
    refine ⟨fun h y ↦ let ⟨a, ha⟩ := h y; ⟨(starCoverDomEquiv k n R).symm a, ?_⟩,
      fun h y ↦ let ⟨a, ha⟩ := h y; ⟨starCoverDomEquiv k n R a, ha⟩⟩
    change ((FIOrderedModule.stepInsertMap (starConfigHomologyModule k R 1) n) ∘
      ⇑(starCoverDomEquiv k n R)) ((starCoverDomEquiv k n R).symm a) = y
    rw [Function.comp_apply, (starCoverDomEquiv k n R).apply_symm_apply, ha]
  have hnerve_iso :
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve U hU))) ≅
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex (n + 1) k))) :=
    eqToIso (congrArg (fun K ↦ ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj
        (ModuleCat.of R R)).obj (TopCat.of (Realization K)))
      (openCoverNerve_starConfigOpenCover_eq k n)) ≪≫
    (chessboardComplexLexHomeomorph (n + 1) k).symm.toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of R R) 1
  rw [hsurj_iff]
  refine ⟨fun hsurj ↦ ?_, fun hzero ↦
    AlgebraicTopology.cech_surjective_sum_H1_of_nerve_H1_zero U R hU hcover hconn
      (hzero.of_iso hnerve_iso)⟩
  have : Epi (AlgebraicTopology.cechCoverH1Map U R) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  have : Epi (AlgebraicTopology.cechFiveTermH1XToH1Nerve U R hU hcover hconn) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (AlgebraicTopology.cech_fiveTerm_surjective_H1X U R hU hcover hconn)
  have hz_map : AlgebraicTopology.cechFiveTermH1XToH1Nerve U R hU hcover hconn = 0 := by
    rw [← cancel_epi (AlgebraicTopology.cechCoverH1Map U R), comp_zero,
      ← AlgebraicTopology.cokernel_π_cechCokerToH1_assoc,
      AlgebraicTopology.cechCokerToH1_comp_H1XToH1Nerve, comp_zero]
  have hzero : IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization (openCoverNerve U hU)))) := by
    rw [IsZero.iff_id_eq_zero,
      ← cancel_epi (AlgebraicTopology.cechFiveTermH1XToH1Nerve U R hU hcover hconn),
      Category.comp_id, comp_zero, hz_map]
  exact hzero.of_iso hnerve_iso.symm

private lemma starCoverPair_homology_transfer {k n : ℕ} (R : Type) [CommRing R]
    {p₁ p₂ pₐ : Lex (Fin (n + 2) × Fin k)} (hp : p₁ < p₂)
    (hi : (ofLex p₁).1 ≠ (ofLex p₂).1) (hj : (ofLex p₁).2 ≠ (ofLex p₂).2)
    (incl : (Opens.toTopCat (starConfigTop k (n + 2))).obj
        (starConfigOpenCover k (n + 1) p₁ ⊓ starConfigOpenCover k (n + 1) p₂) ⟶
      (Opens.toTopCat (starConfigTop k (n + 2))).obj (starConfigOpenCover k (n + 1) pₐ))
    (fHom : FIOrderedHom k n (n + 1))
    (hht : ContinuousMap.Homotopic
      ((starCoverMemberHomotopyEquiv k (n + 1) pₐ).toFun.comp
        (incl.hom.comp (starCoverPairHomotopyEquiv k n hp hi hj).invFun))
      ((starConfigFIOrderedSpace k).map fHom))
    (z : (starConfigHomologyModule k R 1).obj n) :
    starCoverMemberHomologyEquiv k (n + 1) R pₐ
        (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map incl
          ((starCoverPairHomologyEquiv k n R hp hi hj).symm z)) =
      (starConfigHomologyModule k R 1).map fHom z := by
  let invP : starConfigTop k n ⟶
      (Opens.toTopCat (starConfigTop k (n + 2))).obj
        (starConfigOpenCover k (n + 1) p₁ ⊓ starConfigOpenCover k (n + 1) p₂) :=
    TopCat.ofHom (starCoverPairHomotopyEquiv k n hp hi hj).invFun
  let toM : (Opens.toTopCat (starConfigTop k (n + 2))).obj
      (starConfigOpenCover k (n + 1) pₐ) ⟶ starConfigTop k (n + 1) :=
    TopCat.ofHom (starCoverMemberHomotopyEquiv k (n + 1) pₐ).toFun
  let gTop : starConfigTop k n ⟶ starConfigTop k (n + 1) :=
    TopCat.ofHom ((starConfigFIOrderedSpace k).map fHom)
  have hmap : ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map
        (invP ≫ incl ≫ toM) =
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map gTop :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := invP ≫ incl ≫ toM) (g := gTop) hht.some (ModuleCat.of R R) 1
  rw [Functor.map_comp, Functor.map_comp] at hmap
  let isoP := (starCoverPairHomotopyEquiv k n hp hi hj).singularHomologyIso (ModuleCat.of R R) 1
  let isoM := (starCoverMemberHomotopyEquiv k (n + 1) pₐ).singularHomologyIso (ModuleCat.of R R) 1
  have hinvP : ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map
      invP = isoP.inv :=
    (ContinuousMap.HomotopyEquiv.singularHomologyIso_inv _ (ModuleCat.of R R) 1).symm
  have htoM : ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map
      toM = isoM.hom :=
    (ContinuousMap.HomotopyEquiv.singularHomologyIso_hom _ (ModuleCat.of R R) 1).symm
  rw [hinvP, htoM] at hmap
  exact ConcreteCategory.congr_hom hmap z

/-- Under `starCoverDomEquiv`, the image of `AlgebraicTopology.cechPairDiff` equals the image of
`FIOrderedModule.twoStepRelMap`. -/
theorem map_range_cechPairDiff_eq_range_twoStepRelMap (k n : ℕ) (R : Type) [CommRing R] :
    Submodule.map (starCoverDomEquiv k (n + 1) R).toLinearMap
        (LinearMap.range (AlgebraicTopology.cechPairDiff (starConfigOpenCover k (n + 1)) R).hom) =
      LinearMap.range (FIOrderedModule.twoStepRelMap (starConfigHomologyModule k R 1) n) := by
  let U := starConfigOpenCover k (n + 1)
  have hpair_eval : ∀ (p₁ p₂ : Lex (Fin (n + 2) × Fin k)) (hp : p₁ < p₂)
      (hi : (ofLex p₁).1 ≠ (ofLex p₂).1) (hj : (ofLex p₁).2 ≠ (ofLex p₂).2)
      (z : (starConfigHomologyModule k R 1).obj n),
      starCoverDomEquiv k (n + 1) R ((AlgebraicTopology.cechPairDiff U R).hom
        (DirectSum.lof R _ _ ⟨(p₁, p₂), hp⟩
          ((starCoverPairHomologyEquiv k n R hp hi hj).symm z))) =
      FIOrderedModule.twoStepRelMap (starConfigHomologyModule k R 1) n
        (Finsupp.single ⟨(((ofLex p₁).1, (ofLex p₂).1), ((ofLex p₁).2, (ofLex p₂).2)),
          ⟨hi, hj⟩⟩ z) := by
    intro p₁ p₂ hp hi hj z
    rw [AlgebraicTopology.cechPairDiff_lof, map_sub, starCoverDomEquiv_lof, starCoverDomEquiv_lof,
      FIOrderedModule.twoStepRelMap_single]
    change Finsupp.single (ofLex p₂)
        (starCoverMemberHomologyEquiv k (n + 1) R p₂
          (AlgebraicTopology.cechPairHInclusionRight U R 1 p₁ p₂ _)) -
      Finsupp.single (ofLex p₁)
        (starCoverMemberHomologyEquiv k (n + 1) R p₁
          (AlgebraicTopology.cechPairHInclusionLeft U R 1 p₁ p₂ _)) = _
    rw [AlgebraicTopology.cechPairHInclusionRight_def, AlgebraicTopology.cechPairHInclusionLeft_def]
    rw [starCoverPair_homology_transfer R hp hi hj
        ((Opens.toTopCat (starConfigTop k (n + 2))).map (homOfLE inf_le_right))
        (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre hi) (ofLex p₁).2)
        (starCoverPair_right_homotopic k n hp hi hj) z,
      starCoverPair_homology_transfer R hp hi hj
        ((Opens.toTopCat (starConfigTop k (n + 2))).map (homOfLE inf_le_left))
        (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre hi.symm) (ofLex p₂).2)
        (starCoverPair_left_homotopic k n hp hi hj) z]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, LinearMap.range_le_iff_comap,
      ← Submodule.ker_mkQ (LinearMap.range (FIOrderedModule.twoStepRelMap
        (starConfigHomologyModule k R 1) n)), ← LinearMap.ker_comp, eq_top_iff]
    intro x _; rw [Submodule.mem_comap, LinearMap.mem_ker]
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb =>
      rw [map_add, map_add, ha (Submodule.mem_top), hb (Submodule.mem_top), add_zero]
    | of q y =>
      rcases q with ⟨⟨p₁, p₂⟩, hp⟩
      by_cases hij : (ofLex p₁).1 ≠ (ofLex p₂).1 ∧ (ofLex p₁).2 ≠ (ofLex p₂).2
      · obtain ⟨z, rfl⟩ := (starCoverPairHomologyEquiv k n R hp hij.1 hij.2).symm.surjective y
        change (LinearMap.range (FIOrderedModule.twoStepRelMap
          (starConfigHomologyModule k R 1) n)).mkQ
          (starCoverDomEquiv k (n + 1) R ((AlgebraicTopology.cechPairDiff U R).hom
            (DirectSum.lof R _ _ ⟨(p₁, p₂), hp⟩ _))) = 0
        rw [hpair_eval p₁ p₂ hp hij.1 hij.2 z, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨_, rfl⟩
      · have : IsEmpty ((Opens.toTopCat (starConfigTop k (n + 2))).obj (U p₁ ⊓ U p₂)) :=
          ⟨fun w ↦ by
            have hpair : ({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))).inf U = U p₁ ⊓ U p₂ := by
              rw [Finset.inf_insert, Finset.inf_singleton]
            have hmem := (mem_finset_inf_starConfigOpenCover_nonempty_iff k (n + 1)
              (Finset.insert_nonempty _ _)).mp ⟨w.1, by rw [hpair]; exact ⟨w.2.1, w.2.2⟩⟩
            rw [chessboardComplexLex_def, mem_relabelEquiv_iff] at hmem
            have himg : ({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))).map
                toLex.symm.toEmbedding = {ofLex p₁, ofLex p₂} := by ext z; simp
            rw [himg, pair_mem_chessboardComplex_iff] at hmem
            exact hmem.elim (fun heq ↦ hp.ne (ofLex.injective heq)) hij⟩
        have hsub : Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj
            (ModuleCat.of R R)).obj ((Opens.toTopCat (starConfigTop k (n + 2))).obj
              (U p₁ ⊓ U p₂))) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
              (ModuleCat.{0} R) 1 (ModuleCat.of R R) _ (by decide))
        rw [Subsingleton.elim y 0, map_zero, map_zero, map_zero]
  · rw [LinearMap.range_le_iff_comap, eq_top_iff]; intro t _
    induction t using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add _ _ ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | single idx z =>
      rcases idx with ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, ⟨hi, hj⟩⟩
      let p₁ : Lex (Fin (n + 2) × Fin k) := toLex (i₁, j₁)
      let p₂ : Lex (Fin (n + 2) × Fin k) := toLex (i₂, j₂)
      have hi12 : (ofLex p₁).1 ≠ (ofLex p₂).1 := hi
      have hj12 : (ofLex p₁).2 ≠ (ofLex p₂).2 := hj
      have hi21 : (ofLex p₂).1 ≠ (ofLex p₁).1 := hi.symm
      have hj21 : (ofLex p₂).2 ≠ (ofLex p₁).2 := hj.symm
      have hpne : p₁ ≠ p₂ := fun h ↦ hi12 (congrArg (fun x ↦ (ofLex x).1) h)
      rcases lt_or_gt_of_ne hpne with hlt | hgt
      · exact ⟨(AlgebraicTopology.cechPairDiff U R).hom (DirectSum.lof R _ _ ⟨(p₁, p₂), hlt⟩
            ((starCoverPairHomologyEquiv k n R hlt hi12 hj12).symm z)), ⟨_, rfl⟩,
          hpair_eval p₁ p₂ hlt hi12 hj12 z⟩
      · refine ⟨-(AlgebraicTopology.cechPairDiff U R).hom (DirectSum.lof R _ _ ⟨(p₂, p₁), hgt⟩
            ((starCoverPairHomologyEquiv k n R hgt hi21 hj21).symm z)),
          Submodule.neg_mem _ ⟨_, rfl⟩, ?_⟩
        rw [map_neg]
        refine (congrArg Neg.neg (hpair_eval p₂ p₁ hgt hi21 hj21 z)).trans ?_
        simp only [FIOrderedModule.twoStepRelMap_single, neg_sub]; rfl

/-- **Kernel of `stepInsertQuotMap` is isomorphic to `H₂(|Δ_{n+2, k}|; R)`**: for every `k ≥ 3`,
every `n : ℕ`, and every commutative ring `R : Type`,
`LinearMap.ker (stepInsertQuotMap (starConfigHomologyModule k R 1) n) ≃ₗ[R]
  H₂(|chessboardComplex (n + 2) k|; R)`. -/
def kerStepInsertQuotMapLinearEquiv {k : ℕ} (hk : 3 ≤ k) (n : ℕ) (R : Type) [CommRing R] :
    LinearMap.ker (FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n) ≃ₗ[R]
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex (n + 2) k))) := by
  let U := starConfigOpenCover k (n + 1)
  have hcover := iUnion_starConfigOpenCover_eq_univ k (n := n + 1) (by omega)
  have hU := nonempty_starConfigOpenCover k (n + 1)
  have hconn := fun s hs hne ↦
    pathConnectedSpace_finset_inf_starConfigOpenCover hk (n + 1) s hs hne
  have hH2X : IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
      (starConfigTop k (n + 2))) :=
    starConfig_singularHomology_isZero_of_two_le k (n + 2) le_rfl (ModuleCat.of R R)
  let eDom := starCoverDomEquiv k (n + 1) R
  let eQuot := Submodule.Quotient.equiv _ _ eDom
    (map_range_cechPairDiff_eq_range_twoStepRelMap k n R)
  let eCoker : (cokernel (AlgebraicTopology.cechPairDiff U R) : ModuleCat.{0} R) ≃ₗ[R]
      ((Fin (n + 2) × Fin k →₀ (starConfigHomologyModule k R 1).obj (n + 1)) ⧸
        LinearMap.range (FIOrderedModule.twoStepRelMap (starConfigHomologyModule k R 1) n)) :=
    (ModuleCat.cokernelIsoRangeQuotient
      (AlgebraicTopology.cechPairDiff U R)).toLinearEquiv.trans eQuot
  let eOut := starConfigHomologyObjEquiv k (n + 2) R
  have hcomm : ∀ x : (cokernel (AlgebraicTopology.cechPairDiff U R) : ModuleCat.{0} R),
      FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n (eCoker x) =
        eOut ((AlgebraicTopology.cechCokerToH1 U R).hom x) := by
    intro x
    obtain ⟨y, rfl⟩ :=
      (ModuleCat.epi_iff_surjective (cokernel.π (AlgebraicTopology.cechPairDiff U R))).mp
        inferInstance x
    have hc_pi : (ModuleCat.cokernelIsoRangeQuotient (AlgebraicTopology.cechPairDiff U R)).hom
        (cokernel.π (AlgebraicTopology.cechPairDiff U R) y) = Submodule.Quotient.mk y :=
      ConcreteCategory.congr_hom
        (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom
          (AlgebraicTopology.cechPairDiff U R)) y
    change FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n
      (eQuot ((ModuleCat.cokernelIsoRangeQuotient
        (AlgebraicTopology.cechPairDiff U R)).toLinearEquiv
          (cokernel.π (AlgebraicTopology.cechPairDiff U R) y))) =
      eOut ((cokernel.π (AlgebraicTopology.cechPairDiff U R) ≫
        AlgebraicTopology.cechCokerToH1 U R) y)
    rw [show (ModuleCat.cokernelIsoRangeQuotient
        (AlgebraicTopology.cechPairDiff U R)).toLinearEquiv
      (cokernel.π (AlgebraicTopology.cechPairDiff U R) y) = Submodule.Quotient.mk y from hc_pi]
    change FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n
      (Submodule.Quotient.mk (eDom y)) = _
    rw [FIOrderedModule.stepInsertQuotMap_mk, AlgebraicTopology.cokernel_π_cechCokerToH1]
    exact congrArg (fun f : _ →ₗ[R] _ ↦ f y) (stepInsertMap_comp_starCoverDomEquiv k (n + 1) R)
  let eKerQuot : LinearMap.ker
      (FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n) ≃ₗ[R]
      LinearMap.ker (AlgebraicTopology.cechCokerToH1 U R).hom :=
    { toFun := fun x ↦ ⟨eCoker.symm x.1, by
        rw [LinearMap.mem_ker]; apply eOut.injective
        rw [map_zero, ← hcomm, eCoker.apply_symm_apply]; exact LinearMap.mem_ker.mp x.2⟩
      invFun := fun y ↦ ⟨eCoker y.1, by
        rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp y.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (eCoker.apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eCoker.symm_apply_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eCoker.symm _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eCoker.symm _ _) }
  let eKerCat : LinearMap.ker (AlgebraicTopology.cechCokerToH1 U R).hom ≃ₗ[R]
      (kernel (AlgebraicTopology.cechCokerToH1 U R) : ModuleCat.{0} R) :=
    (ModuleCat.kernelIsoKer (AlgebraicTopology.cechCokerToH1 U R)).symm.toLinearEquiv
  let eNerve : (kernel (AlgebraicTopology.cechCokerToH1 U R) : ModuleCat.{0} R) ≃ₗ[R]
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex (n + 2) k))) :=
    ((AlgebraicTopology.cechKerCokerIsoNerveH2 U R hU hcover hconn hH2X) ≪≫
      eqToIso (congrArg (fun K ↦ ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj
        (ModuleCat.of R R)).obj (TopCat.of (Realization K)))
        (openCoverNerve_starConfigOpenCover_eq k (n + 1))) ≪≫
      (chessboardComplexLexHomeomorph (n + 2) k).symm.toHomotopyEquiv.singularHomologyIso
        (ModuleCat.of R R) 2).toLinearEquiv
  exact eKerQuot.trans (eKerCat.trans eNerve)

/-- **Relation vanishing equivalence**: for `3 ≤ k`, every `n : ℕ`, and any `[CommRing R]`,
`ker (stepInsertQuotMap (starConfigHomologyModule k R 1) n) = ⊥` iff
`H₂(|chessboardComplex (n + 2) k|; R) = 0`. -/
theorem ker_stepInsertQuotMap_eq_bot_iff_isZero_chessboard_H2 {k : ℕ} (hk : 3 ≤ k) (n : ℕ)
    (R : Type) [CommRing R] :
    LinearMap.ker (FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n) = ⊥ ↔
      IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex (n + 2) k)))) := by
  let e := kerStepInsertQuotMapLinearEquiv hk n R
  rw [Submodule.eq_bot_iff]
  refine ⟨fun hbot ↦ ModuleCat.isZero_iff_subsingleton.mpr ?_, fun hz x hx ↦ ?_⟩
  · have : Subsingleton
        (LinearMap.ker (FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n)) :=
      ⟨fun a b ↦ Subtype.ext ((hbot a.1 a.2).trans (hbot b.1 b.2).symm)⟩
    exact e.symm.toEquiv.subsingleton
  · have : Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj
        (ModuleCat.of R R)).obj (TopCat.of (Realization (chessboardComplex (n + 2) k)))) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    have hsub : Subsingleton
        (LinearMap.ker (FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n)) :=
      e.toEquiv.subsingleton
    exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨x, hx⟩ 0)

/-! ### Good-cover deformation retractions and Čech $E^2_{p, 0}$ nerve identifications -/

section CoverDeformationsAndNerve

/-- Vertices of Lütgehetmann's `1`-dimensional cube complex `starConfigGraph k (n + 1)` in which
particle `(ofLex p).1` is the outermost particle on ray `(ofLex p).2`. -/
def starComplexOutermostVerts (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    Set (StarConfigVertex k (n + 1)) :=
  { v | ∃ h : v.rays (ofLex p).2 ≠ [], (v.rays (ofLex p).2).getLast h = (ofLex p).1 }

lemma starComplexOutermostVerts_def (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    starComplexOutermostVerts k n p =
      { v | ∃ h : v.rays (ofLex p).2 ≠ [], (v.rays (ofLex p).2).getLast h = (ofLex p).1 } := by
  rfl

/-- For every `0 < ε < 1 / 2`, the open `ε`-neighborhood `epsOpenNhds ε` around the
outermost-particle subcomplex `U_{i, j}` in `|K_{n+1}(Γ_k)|` strongly deformation retracts onto
`U_{i, j}`. -/
def starComplexOutermostDeformation (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (ContinuousMap.id (((starConfigGraph k (n + 1)).toSimplicialComplex).epsOpenNhds ε
        (starComplexOutermostVerts k n p))).HomotopyRel
      ((ContinuousMap.inclusion (((starConfigGraph k (n + 1)).toSimplicialComplex)
          |>.restrict_subset_epsOpenNhds (starComplexOutermostVerts k n p) hε₀)).comp
        (((starConfigGraph k (n + 1)).toSimplicialComplex).epsOpenNhdsRetraction
          (starComplexOutermostVerts k n p) (by linarith)))
      { x | ((x : StarConfigComplexSpace k (n + 1)).1.support :
          Set (StarConfigVertex k (n + 1))) ⊆ starComplexOutermostVerts k n p } :=
  ((starConfigGraph k (n + 1)).toSimplicialComplex).epsOpenNhdsDeformation
    (starComplexOutermostVerts k n p) hε₀ (by linarith)

/-- Canonical homotopy equivalence between the open `ε`-neighborhood `U'_{i, j}` (`0 < ε < 1 / 2`)
and the outermost-particle subcomplex `U_{i, j}` in `|K_{n+1}(Γ_k)|`. -/
def starComplexOutermostHomotopyEquiv (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ContinuousMap.HomotopyEquiv
      (((starConfigGraph k (n + 1)).toSimplicialComplex).epsOpenNhds ε
        (starComplexOutermostVerts k n p))
      (Realization (((starConfigGraph k (n + 1)).toSimplicialComplex).restrict
        (starComplexOutermostVerts k n p))) :=
  ((starConfigGraph k (n + 1)).toSimplicialComplex).epsOpenNhdsHomotopyEquiv
    (starComplexOutermostVerts k n p) hε₀ (by linarith)

/-- Closed subspace inside `starConfigOpenCover k n p` (`U'_{i, j} ⊆ F_{n+1}(Γ_k)`) where the
outermost particle `(ofLex p).1` sits at the leaf `starLeaf k (ofLex p).2`. -/
def starCoverLeafSubspace (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    Set ↥(starConfigOpenCover k n p) :=
  { x | x.1 (ofLex p).1 = starLeaf k (ofLex p).2 }

lemma starCoverLeafSubspace_def (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    starCoverLeafSubspace k n p = { x | x.1 (ofLex p).1 = starLeaf k (ofLex p).2 } := by rfl

/-- Continuous inclusion of `starCoverLeafSubspace k n p` into `starConfigOpenCover k n p`. -/
def starCoverLeafIncl (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    C(↥(starCoverLeafSubspace k n p), ↥(starConfigOpenCover k n p)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def starCoverSlidePt {k n : ℕ} (p : Lex (Fin (n + 1) × Fin k)) (t : unitInterval)
    (x : ↥(starConfigOpenCover k n p)) (a : Fin (n + 1)) : StarGraphSpace k :=
  if a = (ofLex p).1 then
    let spec := convex_starLeaf_coord_mem (mem_starCoverSet_iff.mp x.2).1 t
    mkStarGraphPoint _ spec.1 spec.2.1 spec.2.2
  else x.1 a

private lemma starCoverSlidePt_self_val {k n : ℕ} (p : Lex (Fin (n + 1) × Fin k))
    (t : unitInterval) (x : ↥(starConfigOpenCover k n p)) (u : Option (Fin k)) :
    (starCoverSlidePt p t x (ofLex p).1).1 u =
      (1 - (t : ℝ)) * (x.1 (ofLex p).1).1 u + (t : ℝ) * (starLeaf k (ofLex p).2).1 u := by
  simp only [starCoverSlidePt, ↓reduceIte, mkStarGraphPoint_val]

private lemma starCoverSlidePt_lt {k n : ℕ} (p : Lex (Fin (n + 1) × Fin k)) (t : unitInterval)
    (x : ↥(starConfigOpenCover k n p)) {a : Fin (n + 1)} (ha : a ≠ (ofLex p).1) :
    (x.1 a).1 (some (ofLex p).2) <
      (starCoverSlidePt p t x (ofLex p).1).1 (some (ofLex p).2) := by
  have hlt := (mem_starCoverSet_iff.mp x.2).2 a ha
  have hle1 := starGraph_coord_le_one (x.1 (ofLex p).1) (some (ofLex p).2)
  rw [starCoverSlidePt_self_val, starLeaf_val_some, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  linarith [mul_nonneg t.2.1 (sub_nonneg.mpr hle1)]

private lemma starCoverSlidePt_inj {k n : ℕ} (p : Lex (Fin (n + 1) × Fin k)) (t : unitInterval)
    (x : ↥(starConfigOpenCover k n p)) : Function.Injective (starCoverSlidePt p t x) := by
  have hne : ∀ {a : Fin (n + 1)}, a ≠ (ofLex p).1 →
      starCoverSlidePt p t x a ≠ starCoverSlidePt p t x (ofLex p).1 := fun {a} ha hab ↦ by
    have hlt := starCoverSlidePt_lt p t x ha
    have heq := congrArg (fun z : StarGraphSpace k ↦ z.1 (some (ofLex p).2)) hab
    have ha_eq : (starCoverSlidePt p t x a).1 (some (ofLex p).2) =
        (x.1 a).1 (some (ofLex p).2) := by simp only [starCoverSlidePt, ha, ↓reduceIte]
    linarith
  intro a b hab
  by_cases ha : a = (ofLex p).1 <;> by_cases hb : b = (ofLex p).1
  · exact ha.trans hb.symm
  · exact (hne hb (hab.symm.trans (congrArg _ ha))).elim
  · exact (hne ha (hab.trans (congrArg _ hb))).elim
  · simp only [starCoverSlidePt, ha, hb, ↓reduceIte] at hab; exact x.1.injective hab

private lemma starCoverSlidePt_mem {k n : ℕ} (p : Lex (Fin (n + 1) × Fin k)) (t : unitInterval)
    (x : ↥(starConfigOpenCover k n p)) :
    (⟨starCoverSlidePt p t x, starCoverSlidePt_inj p t x⟩ :
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))) ∈
      starConfigOpenCover k n p := by
  change _ ∈ starCoverSet k n p; rw [mem_starCoverSet_iff]
  refine ⟨?_, fun i' hi' ↦ ?_⟩
  · have hpos := (mem_starCoverSet_iff.mp x.2).1
    change 0 < (starCoverSlidePt p t x (ofLex p).1).1 (some (ofLex p).2)
    rw [starCoverSlidePt_self_val, starLeaf_val_some, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    by_cases ht : (t : ℝ) = 0
    · simpa [ht] using hpos
    · linarith [mul_nonneg (sub_nonneg.mpr t.2.2) hpos.le, lt_of_le_of_ne t.2.1 (Ne.symm ht)]
  · change (starCoverSlidePt p t x i').1 (some (ofLex p).2) <
      (starCoverSlidePt p t x (ofLex p).1).1 (some (ofLex p).2)
    simpa only [starCoverSlidePt, hi', ↓reduceIte] using starCoverSlidePt_lt p t x hi'

private lemma continuous_starCoverSlide {k n : ℕ} (p : Lex (Fin (n + 1) × Fin k)) :
    Continuous (fun tx : unitInterval × ↥(starConfigOpenCover k n p) ↦
      (⟨⟨starCoverSlidePt p tx.1 tx.2, starCoverSlidePt_inj p tx.1 tx.2⟩,
        starCoverSlidePt_mem p tx.1 tx.2⟩ : ↥(starConfigOpenCover k n p))) :=
  Continuous.subtype_mk (OrderedConfigurationSpace.continuous_iff.mpr fun a ↦ by
    change Continuous fun tx : unitInterval × ↥(starConfigOpenCover k n p) ↦
      starCoverSlidePt p tx.1 tx.2 a
    by_cases ha : a = (ofLex p).1
    · subst ha; rw [continuous_realization_iff]; intro u
      rw [show (fun tx : unitInterval × ↥(starConfigOpenCover k n p) ↦
          (starCoverSlidePt p tx.1 tx.2 (ofLex p).1).1 u) =
          fun tx ↦ (1 - (tx.1 : ℝ)) * (tx.2.1 (ofLex p).1).1 u +
            (tx.1 : ℝ) * (starLeaf k (ofLex p).2).1 u from
        funext fun tx ↦ starCoverSlidePt_self_val p tx.1 tx.2 u]
      have hc_t : Continuous (fun tx : unitInterval × ↥(starConfigOpenCover k n p) ↦ (tx.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hc_x : Continuous (fun tx : unitInterval × ↥(starConfigOpenCover k n p) ↦
          (tx.2.1 (ofLex p).1).1 u) :=
        ((continuous_apply u).comp
          (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
          ((OrderedConfigurationSpace.continuous_eval (ofLex p).1).comp
            (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub hc_t).mul hc_x).add (hc_t.mul continuous_const)
    · simp only [starCoverSlidePt, ha, ↓reduceIte]
      exact (OrderedConfigurationSpace.continuous_eval a).comp
        (continuous_subtype_val.comp continuous_snd)) _

/-- Continuous retraction of `starConfigOpenCover k n p` onto `starCoverLeafSubspace k n p`
sliding particle `(ofLex p).1` radially outward to `starLeaf k (ofLex p).2`. -/
def starCoverLeafRetract (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    C(↥(starConfigOpenCover k n p), ↥(starCoverLeafSubspace k n p)) where
  toFun x := ⟨⟨⟨starCoverSlidePt p 1 x, starCoverSlidePt_inj p 1 x⟩, starCoverSlidePt_mem p 1 x⟩,
    Subtype.ext <| Finsupp.ext fun u ↦ by
      change (starCoverSlidePt p 1 x (ofLex p).1).1 u = (starLeaf k (ofLex p).2).1 u
      rw [starCoverSlidePt_self_val, show ((1 : unitInterval) : ℝ) = 1 from rfl]; ring⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_starCoverSlide p).comp (Continuous.prodMk_right (1 : unitInterval))) _

/-- Strong deformation retraction (`HomotopyRel`) of `starConfigOpenCover k n p` (`U'_{i, j}`) onto
its leaf-pinned subspace `starCoverLeafSubspace k n p`. -/
def starCoverLeafDeformHomotopy (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    (ContinuousMap.id ↥(starConfigOpenCover k n p)).HomotopyRel
      ((starCoverLeafIncl k n p).comp (starCoverLeafRetract k n p))
      (starCoverLeafSubspace k n p) where
  toFun tx := ⟨⟨starCoverSlidePt p tx.1 tx.2, starCoverSlidePt_inj p tx.1 tx.2⟩,
    starCoverSlidePt_mem p tx.1 tx.2⟩
  continuous_toFun := continuous_starCoverSlide p
  map_zero_left x := Subtype.ext <| OrderedConfigurationSpace.ext fun a ↦ by
    change starCoverSlidePt p 0 x a = x.1 a
    by_cases ha : a = (ofLex p).1
    · subst ha; apply Subtype.ext; ext u
      rw [starCoverSlidePt_self_val, show ((0 : unitInterval) : ℝ) = 0 from rfl]; ring
    · simp only [starCoverSlidePt, ha, ↓reduceIte]
  map_one_left _ := rfl
  prop' t x hx := Subtype.ext <| OrderedConfigurationSpace.ext fun a ↦ by
    change starCoverSlidePt p t x a = x.1 a
    by_cases ha : a = (ofLex p).1
    · subst ha; apply Subtype.ext; ext u
      have hleaf : x.1 (ofLex p).1 = starLeaf k (ofLex p).2 := hx
      rw [starCoverSlidePt_self_val, hleaf]; ring
    · simp only [starCoverSlidePt, ha, ↓reduceIte]

/-- Homotopy equivalence between the leaf-pinned subspace `starCoverLeafSubspace k n p` and
`F_n(Γ_k)`. -/
def starCoverLeafHomotopyEquiv (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    ContinuousMap.HomotopyEquiv ↥(starCoverLeafSubspace k n p)
      (OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :=
  ({ toFun := starCoverLeafIncl k n p
     invFun := starCoverLeafRetract k n p
     left_inv := ⟨ContinuousMap.Homotopy.refl _ |> fun h ↦ h.cast
       (ContinuousMap.ext fun x ↦ Subtype.ext <|
         ((starCoverLeafDeformHomotopy k n p).eq_fst 1 x.2).symm) rfl⟩
     right_inv := ⟨(starCoverLeafDeformHomotopy k n p).toHomotopy.symm⟩ } :
    ContinuousMap.HomotopyEquiv ↥(starCoverLeafSubspace k n p)
      ↥(starConfigOpenCover k n p)).trans (starCoverMemberHomotopyEquiv k n p)

/-- Canonical singular homology isomorphism between `|openCoverNerve (starConfigOpenCover k n)|`
and `|chessboardComplex (n + 1) k|`. -/
def starConfigNerveHomologyIsoChessboard (k n : ℕ) (R : Type) [Ring R] (p : ℕ) :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve (starConfigOpenCover k n)
          (nonempty_starConfigOpenCover k n)))) ≅
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex (n + 1) k))) :=
  eqToIso (congrArg (fun K ↦ ((singularHomologyFunctor.{0} (ModuleCat.{0} R) p).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization K)))
    (openCoverNerve_starConfigOpenCover_eq k n)) ≪≫
    (chessboardComplexLexHomeomorph (n + 1) k).symm.toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of R R) p

/-- For `3 ≤ k`, the Čech bottom-row homology `E²_{p, 0}` of `starConfigOpenCover k n` is
canonically isomorphic to `H_p(|openCoverNerve (starConfigOpenCover k n)|; R)`. -/
def starConfigCechRowZeroHomologyIsoNerve {k : ℕ} (hk : 3 ≤ k) (n : ℕ) (R : Type) [Ring R]
    (p : ℕ) :
    (AlgebraicTopology.cechRowComplex (starConfigOpenCover k n) R 0).homology p ≅
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve (starConfigOpenCover k n)
          (nonempty_starConfigOpenCover k n)))) :=
  AlgebraicTopology.cechRowZeroHomologyIsoNerveSingular (starConfigOpenCover k n) R
    (nonempty_starConfigOpenCover k n)
    (fun s hs hne ↦ pathConnectedSpace_finset_inf_starConfigOpenCover hk n s hs hne) p

/-- For `3 ≤ k`, the Čech bottom-row homology `E²_{p, 0}` of `starConfigOpenCover k n` is
canonically isomorphic to `H_p(|chessboardComplex (n + 1) k|; R)`. -/
def starConfigCechRowZeroHomologyIsoChessboard {k : ℕ} (hk : 3 ≤ k) (n : ℕ) (R : Type) [Ring R]
    (p : ℕ) :
    (AlgebraicTopology.cechRowComplex (starConfigOpenCover k n) R 0).homology p ≅
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex (n + 1) k))) :=
  starConfigCechRowZeroHomologyIsoNerve hk n R p ≪≫ starConfigNerveHomologyIsoChessboard k n R p

end CoverDeformationsAndNerve

end StarGraphConfig

end Papers.arxiv_2401_13821
