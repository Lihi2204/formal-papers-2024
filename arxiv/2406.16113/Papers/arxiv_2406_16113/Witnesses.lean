module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uday Chand De, Krishnendu De, "Pseudo
   generalized Ricci-recurrent spacetimes with certain applications to modified gravity",
   arXiv:2406.16113 (v1), https://arxiv.org/abs/2406.16113, DOI:
   https://doi.org/10.1016/j.cjph.2024.05.025. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_16113.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import all Papers.arxiv_2406_16113.Defs

import Mathlib.Tactic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Joint Non-Vacuity Witnesses and Counterexamples (`arXiv:2406.16113v1`)

This module provides explicit joint non-vacuity witnesses and domain-authentic counterexamples for
U. C. De and K. De, "Pseudo generalized Ricci-recurrent spacetimes with certain applications to
modified gravity" (`arXiv:2406.16113v1`), proved under standard Lean axioms.

## Main declarations

- `deSitterMetric`, `deSitter_joint_witness`: 4-dimensional de Sitter GRW spacetime
  `ℝ ×_{e^t} ℝ³` simultaneously satisfying `IsLorentzianMetric 3`,
  `IsPseudoGenRicciRecurrent` (`D = 0`, `v = -3 u^\flat`), `IsGRWTorseFormingData`
  (`\varphi = 1`, `\theta = 3`), `SatisfiesEinsteinFieldEqs` (`\kappa = 1`, `\sigma = 3`,
  `p = -3`, `IsDarkEnergyEpoch`), and `SatisfiesFOfRGravity` (`F = id`).
- `sec2BilinCLM`, `sec2Domain`, `sec2Metric`, `sec2Metric_isLorentzianMetric`: explicit 4D
  Lorentzian metric for Section 2 eq. (2.1) on `{y | 0 < y 0 ∧ 0 < y 1}`, together with
  degeneracy on `y₁ = 0` and `y₂ = 0`, asymmetry of `D` in eq. (2.10), exact Ricci and covariant
  Ricci derivative computations, and refutations of eqs. (2.6), (1.7), and
  `IsPseudoGenRicciRecurrent`.
- Section 5 counterexamples: explicit refutations of eq. (21z), Remark 1 (radiation era),
  eq. (d7) sign, and both directions (false negative and false positive) of Table 1 energy
  condition equivalences (NEC, TEC, WEC, DEC, SEC).
-/

public section

namespace Papers.arxiv_2406_16113

open Bundle CovariantDerivative FiberBundle Module Set TauCeti TauCeti.Manifold
  TopologicalSpace VectorField
open TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

/-! ### 1. De Sitter 4D GRW Joint Non-Vacuity Witness -/

section DeSitterWitness

/-- Model space `ℝ × ℝ³` for the 4D de Sitter spacetime tangent fibers. -/
abbrev DeSitterModel := ℝ × EuclideanSpace ℝ (Fin 3)

/-- Manifold model with corners on `ℝ × ℝ³`. -/
abbrev DeSitterI := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- Underlying 4-manifold `(⊤ : Opens ℝ) × ℝ³` of the de Sitter GRW spacetime. -/
abbrev DeSitterM := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)

/-- Exponential scale factor `f(t) = e^t` on `(⊤ : Opens ℝ)`. -/
def deSitterScale (t : (⊤ : Opens ℝ)) : ℝ := Real.exp t.1

theorem deSitterScale_def (t : (⊤ : Opens ℝ)) : deSitterScale t = Real.exp t.1 := by rfl

theorem contMDiff_deSitterScale : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ deSitterScale :=
  Real.contDiff_exp.contMDiff.comp contMDiff_subtype_val

theorem deSitterScale_pos (t : (⊤ : Opens ℝ)) : 0 < deSitterScale t :=
  Real.exp_pos t.1

private lemma timeDeriv_deSitterScale (t : (⊤ : Opens ℝ)) :
    timeDeriv ⊤ deSitterScale t = Real.exp t.1 := by
  have hfun : deSitterScale = Real.exp ∘ Subtype.val := by rfl
  rw [hfun, timeDeriv_comp_subtypeVal ⊤ (Real.differentiableAt_exp), Real.deriv_exp]

private lemma timeDeriv_deSitterScale_div (t : (⊤ : Opens ℝ)) :
    timeDeriv ⊤ deSitterScale t / deSitterScale t = 1 := by
  rw [timeDeriv_deSitterScale, deSitterScale_def, div_self (Real.exp_ne_zero t.1)]

/-- Standard smooth Euclidean Riemannian metric on `ℝ³`. -/
def deSitterSpaceMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

/-- 4D de Sitter warped-product metric `-dt² + e^{2t} g_{ℝ³}` on `(⊤ : Opens ℝ) × ℝ³`. -/
def deSitterMetric : ContMDiffNondegenerateMetric (I := DeSitterI) (M := DeSitterM) :=
  grwWarpedMetric (⊤ : Opens ℝ) deSitterScale contMDiff_deSitterScale deSitterScale_pos
    deSitterSpaceMetric

theorem deSitterMetric_def :
    deSitterMetric =
      grwWarpedMetric (⊤ : Opens ℝ) deSitterScale contMDiff_deSitterScale deSitterScale_pos
        deSitterSpaceMetric := by rfl

private lemma deSitterMetric_apply_eq (p : DeSitterM)
    (v w : TangentSpace DeSitterI p) :
    deSitterMetric p v w =
      -(NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        Real.exp (2 * p.1.1) *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [deSitterMetric_def, grwWarpedMetric_apply]
  have hinner : deSitterSpaceMetric.inner p.2 (tangentSpaceProdEquiv p v).2
      (tangentSpaceProdEquiv p w).2 =
      inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
    simp only [deSitterSpaceMetric,
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    rfl
  rw [hinner, deSitterScale_def, ← Real.exp_nat_mul]
  norm_num

private def dsH : Π p : DeSitterM, TangentSpace DeSitterI p :=
  grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))

private def dsV (a : EuclideanSpace ℝ (Fin 3)) : Π p : DeSitterM, TangentSpace DeSitterI p :=
  prodVectorField (fun _ : (⊤ : Opens ℝ) ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) _))
    (TauCeti.constVectorField a)

private lemma contMDiff_dsH :
    ContMDiff DeSitterI DeSitterI.tangent ∞
      (fun p : DeSitterM ↦ (⟨p, dsH p⟩ : TangentBundle DeSitterI DeSitterM)) :=
  contMDiff_grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (⊤ : Opens ℝ)

private lemma contMDiff_dsV (a : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff DeSitterI DeSitterI.tangent ∞
      (fun p : DeSitterM ↦ (⟨p, dsV a p⟩ : TangentBundle DeSitterI DeSitterM)) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)))
    (TauCeti.contMDiff_constVectorField a (n := ∞))

private lemma deSitterMetric_dsH_apply (p : DeSitterM) (u : TangentSpace DeSitterI p) :
    deSitterMetric p (dsH p) u =
      -(NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1)) := by
  rw [deSitterMetric_apply_eq, dsH, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField]
  simp

private lemma dsH_mdiff (p : DeSitterM) :
    MDifferentiableAt DeSitterI DeSitterI.tangent
      (fun q : DeSitterM ↦ (⟨q, dsH q⟩ : TangentBundle DeSitterI DeSitterM)) p :=
  (contMDiff_dsH p).mdifferentiableAt (by simp)

private lemma dsV_mdiff (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    MDifferentiableAt DeSitterI DeSitterI.tangent
      (fun q : DeSitterM ↦ (⟨q, dsV a q⟩ : TangentBundle DeSitterI DeSitterM)) p :=
  (contMDiff_dsV a p).mdifferentiableAt (by simp)

private lemma zeroSec0_mdiff (t : (⊤ : Opens ℝ)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
      (fun x : (⊤ : Opens ℝ) ↦ (⟨x, (0 : TangentSpace 𝓘(ℝ, ℝ) x)⟩ :
        TangentBundle 𝓘(ℝ, ℝ) (⊤ : Opens ℝ))) t :=
  ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) (n := ∞)) t).mdifferentiableAt (by simp)

private lemma const3_mdiff (a y : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ (⟨z, TauCeti.constVectorField a z⟩ :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) y :=
  (TauCeti.contMDiff_constVectorField a (n := ∞) y).mdifferentiableAt (by simp)

private lemma contMDiff_exp_two_mul (c : ℝ) :
    ContMDiff DeSitterI 𝓘(ℝ) ∞ (fun q : DeSitterM ↦ Real.exp (2 * q.1.1) * c) :=
  ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
    (contMDiff_subtype_val.comp contMDiff_fst)).mul contMDiff_const

private lemma tangentSpaceProdEquiv_dsV_fst (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    (tangentSpaceProdEquiv p (dsV a p)).1 = 0 := by
  rw [dsV, tangentSpaceProdEquiv_prodVectorField]

private lemma fromTangentSpace_dsV_snd (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (dsV a p)).2 = a := by
  rw [dsV, tangentSpaceProdEquiv_prodVectorField]; exact TauCeti.constVectorField_apply a p.2

private lemma dsV_snd_eq (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    (tangentSpaceProdEquiv p (dsV a p)).2 = (NormedSpace.fromTangentSpace p.2).symm a := by
  apply (NormedSpace.fromTangentSpace p.2).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]; exact fromTangentSpace_dsV_snd a p

private lemma deSitterMetric_dsH_dsH (p : DeSitterM) :
    deSitterMetric p (dsH p) (dsH p) = -1 :=
  grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) deSitterScale contMDiff_deSitterScale
    deSitterScale_pos deSitterSpaceMetric p

private lemma deSitterMetric_dsH_dsV (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    deSitterMetric p (dsH p) (dsV a p) = 0 := by
  rw [deSitterMetric_dsH_apply, tangentSpaceProdEquiv_dsV_fst, map_zero, map_zero, neg_zero]

private lemma deSitterMetric_dsV_dsV (a b : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    deSitterMetric p (dsV a p) (dsV b p) = Real.exp (2 * p.1.1) * inner ℝ a b := by
  rw [deSitterMetric_apply_eq, tangentSpaceProdEquiv_dsV_fst, tangentSpaceProdEquiv_dsV_fst,
    dsV_snd_eq, dsV_snd_eq]
  simp only [map_zero, mul_zero, neg_zero, zero_add]
  congr 1

private lemma deSitter_tangent_decomp (p : DeSitterM) (u : TangentSpace DeSitterI p) :
    u = (-deSitterMetric p (dsH p) u) • dsH p +
      dsV (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [map_add, map_smul]
  refine Prod.ext ?_ ?_
  · have hdsH1 : (tangentSpaceProdEquiv p (dsH p)).1 = openRealUnitField (⊤ : Opens ℝ) p.1 := by
      rw [dsH, tangentSpaceProdEquiv_grwUnitTimeField]
    simp only [Prod.fst_add, Prod.smul_fst, tangentSpaceProdEquiv_dsV_fst, add_zero, hdsH1,
      deSitterMetric_dsH_apply, neg_neg]
    exact eq_smul_openRealUnitField (⊤ : Opens ℝ) p.1 (tangentSpaceProdEquiv p u).1
  · have hdsH2 : (tangentSpaceProdEquiv p (dsH p)).2 = 0 := by
      rw [dsH, tangentSpaceProdEquiv_grwUnitTimeField]
    simp only [Prod.snd_add, Prod.smul_snd, hdsH2, smul_zero, zero_add, dsV_snd_eq,
      ContinuousLinearEquiv.symm_apply_apply]

private lemma deSitter_cov_dsH (p : DeSitterM) (u : TangentSpace DeSitterI p) :
    deSitterMetric.leviCivitaConnection dsH p u = u + deSitterMetric p (dsH p) u • dsH p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [map_add, map_smul, deSitterMetric_dsH_apply]
  have hcov : tangentSpaceProdEquiv p (deSitterMetric.leviCivitaConnection dsH p u) =
      (0, (tangentSpaceProdEquiv p u).2) := by
    rw [deSitterMetric_def, dsH, leviCivitaConnection_grwUnitTimeField,
      timeDeriv_deSitterScale_div, one_smul]
  have hdsH : tangentSpaceProdEquiv p (dsH p) = (openRealUnitField (⊤ : Opens ℝ) p.1, 0) := by
    rw [dsH, tangentSpaceProdEquiv_grwUnitTimeField]
  rw [hcov, hdsH]
  refine Prod.ext ?_ (by simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero])
  simp only [Prod.fst_add, Prod.smul_fst]
  have h1 := eq_smul_openRealUnitField (⊤ : Opens ℝ) p.1 (tangentSpaceProdEquiv p u).1
  conv_rhs => lhs; rw [h1]
  rw [neg_smul, add_neg_cancel]

private lemma deSitter_cov_dsH_dsH (p : DeSitterM) :
    deSitterMetric.leviCivitaConnection dsH p (dsH p) = 0 := by
  rw [deSitter_cov_dsH, deSitterMetric_dsH_dsH]; simp

private lemma deSitter_cov_dsH_dsV (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    deSitterMetric.leviCivitaConnection dsH p (dsV a p) = dsV a p := by
  rw [deSitter_cov_dsH, deSitterMetric_dsH_dsV]; simp

private lemma constVectorField_apply_eq (a z : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.constVectorField a z = a := by
  rw [TauCeti.constVectorField_apply]; rfl

private lemma constVectorField_eq (a : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.constVectorField a = fun _ ↦ a :=
  funext (constVectorField_apply_eq a)

private lemma dsManifold_top : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) (⊤ : Opens ℝ) := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)

private lemma dsManifold_euc :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (minSmoothness ℝ 2) (EuclideanSpace ℝ (Fin 3)) := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)

private lemma deSitter_mlieBracket_dsH_dsV (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    mlieBracket DeSitterI dsH (dsV a) p = 0 := by
  have := dsManifold_top; have := dsManifold_euc
  rw [dsH, dsV, grwUnitTimeField_def]
  exact mlieBracket_prodVectorField_horizontal_vertical
    ((contMDiff_openRealUnitField (⊤ : Opens ℝ) p.1).mdifferentiableAt (by simp))
    (const3_mdiff a p.2)

private lemma deSitter_mlieBracket_dsV_dsV (a b : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    mlieBracket DeSitterI (dsV a) (dsV b) p = 0 := by
  have := dsManifold_top; have := dsManifold_euc
  rw [dsV, dsV, mlieBracket_prodVectorField (zeroSec0_mdiff p.1) (zeroSec0_mdiff p.1)
      (const3_mdiff a p.2) (const3_mdiff b p.2), constVectorField_eq a, constVectorField_eq b]
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_prodVectorField, mlieBracket_const_model_space, map_zero]
  refine Prod.ext ?_ rfl
  change mlieBracket 𝓘(ℝ, ℝ) (0 : Π _ : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _) 0 p.1 = 0
  rw [mlieBracket_zero_left]; rfl

private lemma deSitter_cov_dsV_dsH (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    deSitterMetric.leviCivitaConnection (dsV a) p (dsH p) = dsV a p := by
  have : IsManifold DeSitterI 2 DeSitterM := IsManifold.of_le (n := ∞) (by simp)
  have htf := (deSitterMetric.leviCivitaConnection.torsion_eq_zero_iff.mp
    deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.torsion)
    (dsH_mdiff p) (dsV_mdiff a p)
  rw [deSitter_mlieBracket_dsH_dsV, sub_eq_zero] at htf
  exact htf.trans (deSitter_cov_dsH_dsV a p)

private lemma deSitter_cov_dsV_dsV (a b : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    deSitterMetric.leviCivitaConnection (dsV a) p (dsV b p) =
      (Real.exp (2 * p.1.1) * inner ℝ a b) • dsH p := by
  set cov := deSitterMetric.leviCivitaConnection
  have hLC := deSitterMetric.isLeviCivitaConnection_leviCivitaConnection
  have hH_val : deSitterMetric p (cov (dsV a) p (dsV b p)) (dsH p) =
      -(Real.exp (2 * p.1.1) * inner ℝ a b) := by
    have hmc := (deSitterMetric.isMetricCompatible_def.mp hLC.isMetricCompatible)
      (dsV_mdiff a p) (dsH_mdiff p) (dsV b p)
    have h0 : (fun y ↦ deSitterMetric y (dsV a y) (dsH y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [deSitterMetric.apply_comm, deSitterMetric_dsH_dsV]
    rw [h0, mvfderiv_const, zero_apply, deSitter_cov_dsH_dsV, deSitterMetric_dsV_dsV] at hmc
    linarith
  have hV_val (c : EuclideanSpace ℝ (Fin 3)) :
      deSitterMetric p (cov (dsV a) p (dsV b p)) (dsV c p) = 0 := by
    have hkos := deSitterMetric.two_apply_leviCivitaConnection_eq_koszul
      (dsV_mdiff b p) (dsV_mdiff a p) (dsV_mdiff c p)
    have hkw := koszul_warpedNondegenerateMetric_prodVectorField (negTimeMetric ⊤)
      contMDiff_deSitterScale (fun t ↦ (deSitterScale_pos t).ne')
      deSitterSpaceMetric.toNondegenerateMetric (zeroSec0_mdiff p.1) (zeroSec0_mdiff p.1)
      (zeroSec0_mdiff p.1) (const3_mdiff b p.2) (const3_mdiff a p.2) (const3_mdiff c p.2)
      (p := p)
    have h1 : (negTimeMetric ⊤).koszul (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) p.1 = 0 := by
      rw [ContMDiffNondegenerateMetric.koszul_apply]; simp [mvfderiv_const]
    have h2 : deSitterSpaceMetric.toNondegenerateMetric.koszul (TauCeti.constVectorField b)
        (TauCeti.constVectorField a) (TauCeti.constVectorField c) p.2 = 0 := by
      rw [ContMDiffNondegenerateMetric.koszul_apply]
      have hcst (x y : EuclideanSpace ℝ (Fin 3)) :
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ deSitterSpaceMetric.toNondegenerateMetric z
            (TauCeti.constVectorField x z) (TauCeti.constVectorField y z)) =
            fun _ ↦ inner ℝ x y := funext fun z ↦ by
        simp only [deSitterSpaceMetric,
          Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
          Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
        change inner ℝ (TauCeti.constVectorField x z) (TauCeti.constVectorField y z) =
          inner ℝ x y
        rw [constVectorField_apply_eq x z, constVectorField_apply_eq y z]; rfl
      have hbr (x y : EuclideanSpace ℝ (Fin 3)) :
          mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (TauCeti.constVectorField x) (TauCeti.constVectorField y) p.2 = 0 := by
        rw [constVectorField_eq x, constVectorField_eq y, mlieBracket_const_model_space]
      rw [hcst a c, hcst c b, hcst b a, hbr b a, hbr b c, hbr a c]
      simp [mvfderiv_const]
    have h2_eq : 2 * deSitterMetric p (cov (dsV a) p (dsV b p)) (dsV c p) = 0 := by
      change 2 * deSitterMetric p (cov (dsV a) p (dsV b p)) (dsV c p) =
        deSitterMetric.koszul (dsV b) (dsV a) (dsV c) p at hkos
      rw [deSitterMetric_def, grwWarpedMetric_def] at hkos ⊢
      rw [hkos, dsV, dsV, dsV, hkw, h1, h2]; simp [map_zero]
    linarith
  rw [← sub_eq_zero]
  refine (deSitterMetric.nondegenerate p).1 _ fun u ↦ ?_
  change deSitterMetric p (cov (dsV a) p (dsV b p) -
    (Real.exp (2 * p.1.1) * inner ℝ a b) • dsH p) u = 0
  rw [deSitter_tangent_decomp p u]
  simp only [map_sub, sub_apply, map_add, map_smul, smul_apply, smul_eq_mul, hH_val, hV_val,
    deSitterMetric_dsH_dsH, deSitterMetric_dsH_dsV]
  ring

private lemma mvfderiv_exp_two_dsH (c : ℝ) (p : DeSitterM) :
    mvfderiv DeSitterI (fun q : DeSitterM ↦ Real.exp (2 * q.1.1) * c) p (dsH p) =
      2 * Real.exp (2 * p.1.1) * c := by
  let f₁ : (⊤ : Opens ℝ) → ℝ := fun t ↦ Real.exp (2 * t.1) * c
  have hcomp : (fun q : DeSitterM ↦ Real.exp (2 * q.1.1) * c) = f₁ ∘ Prod.fst := by rfl
  have hdsH : dsH p = prodVectorField (openRealUnitField (⊤ : Opens ℝ))
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) _))
      p := by rw [dsH, grwUnitTimeField_def]
  rw [hcomp, hdsH, TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, ← timeDeriv_def]
  have hf₁ : f₁ = (fun x : ℝ ↦ Real.exp (2 * x) * c) ∘ Subtype.val := by rfl
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x) * c) (2 * Real.exp (2 * p.1.1) * c)
      p.1.1 := by
    simpa [mul_comm] using ((hasDerivAt_id p.1.1).const_mul 2).exp.mul_const c
  rw [hf₁, timeDeriv_comp_subtypeVal ⊤ hd.differentiableAt, hd.deriv]

private lemma mvfderiv_exp_two_dsV (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    mvfderiv DeSitterI (fun q : DeSitterM ↦ Real.exp (2 * q.1.1) * c) p (dsV a p) = 0 := by
  let f₁ : (⊤ : Opens ℝ) → ℝ := fun t ↦ Real.exp (2 * t.1) * c
  have hcomp : (fun q : DeSitterM ↦ Real.exp (2 * q.1.1) * c) = f₁ ∘ Prod.fst := by rfl
  have hdsV : dsV a p =
      prodVectorField (fun _ : (⊤ : Opens ℝ) ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) _))
        (TauCeti.constVectorField a) p := by rfl
  rw [hcomp, hdsV, TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, map_zero]

private lemma deSitter_curvature_dsH_dsV_dsH (a : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    let _ : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞ :=
      deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    deSitterMetric.leviCivitaConnection.curvatureTensor p (dsH p) (dsV a p) (dsH p) =
      dsV a p := by
  intro _; set cov := deSitterMetric.leviCivitaConnection
  rw [cov.curvatureTensor_apply p contMDiff_dsH (contMDiff_dsV a) contMDiff_dsH,
    CovariantDerivative.curvatureOperator_apply, deSitter_mlieBracket_dsH_dsV, map_zero, sub_zero]
  have h1 : (fun q ↦ cov dsH q (dsV a q)) = dsV a := funext (deSitter_cov_dsH_dsV a)
  have h2 : (fun q ↦ cov dsH q (dsH q)) = 0 := funext deSitter_cov_dsH_dsH
  rw [h1, h2, cov.isCovariantDerivativeOnUniv.zero, zero_apply, sub_zero, deSitter_cov_dsV_dsH]

private lemma deSitter_curvature_dsH_dsV_dsV (a b : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    let _ : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞ :=
      deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    deSitterMetric.leviCivitaConnection.curvatureTensor p (dsH p) (dsV a p) (dsV b p) =
      deSitterMetric p (dsV a p) (dsV b p) • dsH p := by
  intro _; set cov := deSitterMetric.leviCivitaConnection
  rw [cov.curvatureTensor_apply p contMDiff_dsH (contMDiff_dsV a) (contMDiff_dsV b),
    CovariantDerivative.curvatureOperator_apply, deSitter_mlieBracket_dsH_dsV, map_zero, sub_zero]
  have h1 : (fun q ↦ cov (dsV b) q (dsV a q)) =
      (fun q : DeSitterM ↦ Real.exp (2 * q.1.1) * inner ℝ b a) • dsH :=
    funext (deSitter_cov_dsV_dsV b a)
  have h2 : (fun q ↦ cov (dsV b) q (dsH q)) = dsV b := funext (deSitter_cov_dsV_dsH b)
  rw [h1, h2, cov.isCovariantDerivativeOnUniv.leibniz (dsH_mdiff p)
      ((contMDiff_exp_two_mul (inner ℝ b a) p).mdifferentiableAt (by simp)) trivial,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, deSitter_cov_dsH_dsH, smul_zero,
    zero_add, mvfderiv_exp_two_dsH, deSitter_cov_dsV_dsV, deSitterMetric_dsV_dsV,
    real_inner_comm b a, ← sub_smul]
  congr 1; ring

private lemma deSitter_curvature_dsV_dsV_dsH (a c : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    let _ : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞ :=
      deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    deSitterMetric.leviCivitaConnection.curvatureTensor p (dsV a p) (dsV c p) (dsH p) = 0 := by
  intro _; set cov := deSitterMetric.leviCivitaConnection
  rw [cov.curvatureTensor_apply p (contMDiff_dsV a) (contMDiff_dsV c) contMDiff_dsH,
    CovariantDerivative.curvatureOperator_apply, deSitter_mlieBracket_dsV_dsV, map_zero, sub_zero]
  have h1 : (fun q ↦ cov dsH q (dsV c q)) = dsV c := funext (deSitter_cov_dsH_dsV c)
  have h2 : (fun q ↦ cov dsH q (dsV a q)) = dsV a := funext (deSitter_cov_dsH_dsV a)
  rw [h1, h2, deSitter_cov_dsV_dsV, deSitter_cov_dsV_dsV, real_inner_comm c a, sub_self]

private lemma deSitter_curvature_dsV_dsV_dsV (a c b : EuclideanSpace ℝ (Fin 3)) (p : DeSitterM) :
    let _ : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞ :=
      deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    deSitterMetric.leviCivitaConnection.curvatureTensor p (dsV a p) (dsV c p) (dsV b p) =
      deSitterMetric p (dsV c p) (dsV b p) • dsV a p -
        deSitterMetric p (dsV a p) (dsV b p) • dsV c p := by
  intro _; set cov := deSitterMetric.leviCivitaConnection
  rw [cov.curvatureTensor_apply p (contMDiff_dsV a) (contMDiff_dsV c) (contMDiff_dsV b),
    CovariantDerivative.curvatureOperator_apply, deSitter_mlieBracket_dsV_dsV, map_zero, sub_zero]
  have hc_fun : (fun q ↦ cov (dsV b) q (dsV c q)) =
      (fun q : DeSitterM ↦ Real.exp (2 * q.1.1) * inner ℝ b c) • dsH :=
    funext (deSitter_cov_dsV_dsV b c)
  have ha_fun : (fun q ↦ cov (dsV b) q (dsV a q)) =
      (fun q : DeSitterM ↦ Real.exp (2 * q.1.1) * inner ℝ b a) • dsH :=
    funext (deSitter_cov_dsV_dsV b a)
  rw [hc_fun, ha_fun,
    cov.isCovariantDerivativeOnUniv.leibniz (dsH_mdiff p)
      ((contMDiff_exp_two_mul (inner ℝ b c) p).mdifferentiableAt (by simp)) trivial,
    cov.isCovariantDerivativeOnUniv.leibniz (dsH_mdiff p)
      ((contMDiff_exp_two_mul (inner ℝ b a) p).mdifferentiableAt (by simp)) trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_exp_two_dsV,
    zero_smul, add_zero]
  rw [show cov dsH p (dsV a p) = dsV a p from deSitter_cov_dsH_dsV a p,
    show cov dsH p (dsV c p) = dsV c p from deSitter_cov_dsH_dsV c p,
    deSitterMetric_dsV_dsV, deSitterMetric_dsV_dsV, real_inner_comm b c, real_inner_comm b a]

private def dsCurvDiff (p : DeSitterM)
    (hcov : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞)
    (w u v : TangentSpace DeSitterI p) : TangentSpace DeSitterI p :=
  deSitterMetric.leviCivitaConnection.curvatureTensor p w u v -
    (deSitterMetric p u v • w - deSitterMetric p w v • u)

private lemma dsCurvDiff_add_left (p : DeSitterM)
    (hc : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞)
    (w₁ w₂ u v : TangentSpace DeSitterI p) :
    dsCurvDiff p hc (w₁ + w₂) u v = dsCurvDiff p hc w₁ u v + dsCurvDiff p hc w₂ u v := by
  simp only [dsCurvDiff, map_add, LinearMap.add_apply, add_apply, smul_add]; module

private lemma dsCurvDiff_smul_left (p : DeSitterM)
    (hc : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞)
    (c : ℝ) (w u v : TangentSpace DeSitterI p) :
    dsCurvDiff p hc (c • w) u v = c • dsCurvDiff p hc w u v := by
  simp only [dsCurvDiff, map_smul, LinearMap.smul_apply, smul_apply, smul_smul]; module

private lemma dsCurvDiff_add_mid (p : DeSitterM)
    (hc : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞)
    (w u₁ u₂ v : TangentSpace DeSitterI p) :
    dsCurvDiff p hc w (u₁ + u₂) v = dsCurvDiff p hc w u₁ v + dsCurvDiff p hc w u₂ v := by
  simp only [dsCurvDiff, map_add, LinearMap.add_apply, add_apply]; module

private lemma dsCurvDiff_smul_mid (p : DeSitterM)
    (hc : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞)
    (c : ℝ) (w u v : TangentSpace DeSitterI p) :
    dsCurvDiff p hc w (c • u) v = c • dsCurvDiff p hc w u v := by
  simp only [dsCurvDiff, map_smul, LinearMap.smul_apply, smul_apply, smul_smul]; module

private lemma dsCurvDiff_add_right (p : DeSitterM)
    (hc : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞)
    (w u v₁ v₂ : TangentSpace DeSitterI p) :
    dsCurvDiff p hc w u (v₁ + v₂) = dsCurvDiff p hc w u v₁ + dsCurvDiff p hc w u v₂ := by
  simp only [dsCurvDiff, map_add, add_smul]; module

private lemma dsCurvDiff_smul_right (p : DeSitterM)
    (hc : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞)
    (c : ℝ) (w u v : TangentSpace DeSitterI p) :
    dsCurvDiff p hc w u (c • v) = c • dsCurvDiff p hc w u v := by
  simp only [dsCurvDiff, map_smul, smul_eq_mul]; module

private lemma dsCurvDiff_basis (p : DeSitterM)
    (hcov : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞) :
    (∀ v, dsCurvDiff p hcov (dsH p) (dsH p) v = 0) ∧
      (∀ x v, dsCurvDiff p hcov (dsH p) (dsV x p) v = 0) ∧
      (∀ x v, dsCurvDiff p hcov (dsV x p) (dsH p) v = 0) ∧
      (∀ x y v, dsCurvDiff p hcov (dsV x p) (dsV y p) v = 0) := by
  have hHV (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace DeSitterI p) :
      dsCurvDiff p hcov (dsH p) (dsV x p) v = 0 := by
    rw [deSitter_tangent_decomp p v, dsCurvDiff_add_right, dsCurvDiff_smul_right]
    have h1 : dsCurvDiff p hcov (dsH p) (dsV x p) (dsH p) = 0 := by
      simp only [dsCurvDiff, deSitter_curvature_dsH_dsV_dsH, deSitterMetric_dsH_dsH,
        deSitterMetric_dsH_dsV, deSitterMetric.apply_comm p (dsV x p) (dsH p)]; module
    have h2 (z : EuclideanSpace ℝ (Fin 3)) :
        dsCurvDiff p hcov (dsH p) (dsV x p) (dsV z p) = 0 := by
      simp only [dsCurvDiff, deSitter_curvature_dsH_dsV_dsV, deSitterMetric_dsH_dsV]; module
    rw [h1, h2, smul_zero, add_zero]
  refine ⟨fun v ↦ ?_, hHV, fun x v ↦ ?_, fun x y v ↦ ?_⟩
  · simp [dsCurvDiff, deSitterMetric.leviCivitaConnection.curvatureTensor_self]
  · have hanti : deSitterMetric.leviCivitaConnection.curvatureTensor p (dsV x p) (dsH p) v =
        -deSitterMetric.leviCivitaConnection.curvatureTensor p (dsH p) (dsV x p) v := by
      rw [deSitterMetric.leviCivitaConnection.curvatureTensor_antisymm p (dsV x p) (dsH p),
        LinearMap.neg_apply]
    have h0 := hHV x v; simp only [dsCurvDiff] at h0 ⊢; rw [hanti, ← neg_zero, ← h0]; module
  · rw [deSitter_tangent_decomp p v, dsCurvDiff_add_right, dsCurvDiff_smul_right]
    have h1 : dsCurvDiff p hcov (dsV x p) (dsV y p) (dsH p) = 0 := by
      simp only [dsCurvDiff, deSitter_curvature_dsV_dsV_dsH, deSitterMetric_dsH_dsV,
        deSitterMetric.apply_comm p _ (dsH p)]; module
    have h2 (z : EuclideanSpace ℝ (Fin 3)) :
        dsCurvDiff p hcov (dsV x p) (dsV y p) (dsV z p) = 0 := by
      simp only [dsCurvDiff, deSitter_curvature_dsV_dsV_dsV]; module
    rw [h1, h2, smul_zero, add_zero]

private lemma deSitter_curvatureTensor (p : DeSitterM) (w u v : TangentSpace DeSitterI p) :
    let _ : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞ :=
      deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    deSitterMetric.leviCivitaConnection.curvatureTensor p w u v =
      deSitterMetric p u v • w - deSitterMetric p w v • u := by
  intro hcov; obtain ⟨hHH, hHV, hVH, hVV⟩ := dsCurvDiff_basis p hcov
  have hsub : dsCurvDiff p hcov w u v = 0 := by
    rw [deSitter_tangent_decomp p w, deSitter_tangent_decomp p u]
    simp only [dsCurvDiff_add_left, dsCurvDiff_smul_left, dsCurvDiff_add_mid, dsCurvDiff_smul_mid,
      hHH, hHV, hVH, hVV, smul_zero, add_zero]
  exact sub_eq_zero.mp hsub

/-- Exact Ricci tensor `\mathrm{Ric} = 3 g` on the 4-dimensional de Sitter GRW spacetime. -/
theorem deSitterMetric_ricciTensor (p : DeSitterM) :
    let _ : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞ :=
      deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    deSitterMetric.leviCivitaConnection.ricciTensor p =
      (3 : ℝ) • (deSitterMetric p).toBilinForm := by
  intro _
  have hric := deSitterMetric.leviCivitaConnection.ricciTensor_eq_of_curvatureTensor_eq_smul_sub
    p (deSitterMetric p).toBilinForm (deSitter_curvatureTensor p)
  have hfin : Module.finrank ℝ (TangentSpace DeSitterI p) = 4 := by
    change Module.finrank ℝ DeSitterModel = 4
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  rw [hric, hfin]; norm_num

/-- Exact scalar curvature `\mathcal{R} = 12` on the 4-dimensional de Sitter GRW spacetime. -/
theorem deSitterMetric_scalarCurvature (p : DeSitterM) :
    let _ : ContMDiffCovariantDerivative deSitterMetric.leviCivitaConnection ∞ :=
      deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    deSitterMetric.scalarCurvature deSitterMetric.leviCivitaConnection p = 12 := by
  intro _
  have hpe : deSitterMetric.IsPseudoEinsteinAt deSitterMetric.leviCivitaConnection 3 p := by
    rw [isPseudoEinsteinAt_iff]; intro u v
    simpa [LinearMap.smul_apply, smul_eq_mul] using congrArg
      (fun B : LinearMap.BilinForm ℝ (TangentSpace DeSitterI p) ↦ B u v)
      (deSitterMetric_ricciTensor p)
  rw [deSitterMetric.scalarCurvature_eq_of_isPseudoEinsteinAt hpe, Module.finrank_prod,
    Module.finrank_self, finrank_euclideanSpace_fin]; norm_num

section FOfRHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma covHessian_const_one
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (p : M) :
    covHessian cov (fun _ : M ↦ (1 : ℝ)) p = 0 := by
  ext a b; obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  rw [covHessian_apply_section cov (contMDiff_const (c := (1 : ℝ))) p hY a]
  have h0 : mvfderiv I (fun _ : M ↦ (1 : ℝ)) = 0 := funext fun y ↦ by rw [mvfderiv_const]; rfl
  rw [h0]; simp [mvfderiv_const]

private lemma dAlembertian_const_one (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (p : M) :
    dAlembertian g cov (fun _ : M ↦ (1 : ℝ)) p = 0 := by
  rw [dAlembertian_def, covHessian_const_one cov p, LinearMap.BilinForm.metricTrace_zero]

private lemma satisfiesFOfRGravity_id_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (coeff : ℝ) :
    SatisfiesFOfRGravity g cov id T coeff ↔
      ∀ (x : M) (l k : TangentSpace I x),
        cov.ricciTensor x l k - (g.scalarCurvature cov x / 2) * g x l k = coeff * T x l k := by
  refine forall₃_congr fun x l k ↦ ?_
  have h1 : (fun y : M ↦ deriv id (g.scalarCurvature cov y)) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ by simp
  have hhess : covHessian cov (fun y : M ↦ deriv id (g.scalarCurvature cov y)) x l k = 0 := by
    rw [h1, covHessian_const_one cov x]; rfl
  have hdal : dAlembertian g cov (fun y : M ↦ deriv id (g.scalarCurvature cov y)) x = 0 := by
    rw [h1]; exact dAlembertian_const_one g cov x
  have hdid : deriv id (g.scalarCurvature cov x) = 1 := by simp
  change (deriv id (g.scalarCurvature cov x) * cov.ricciTensor x l k -
      (id (g.scalarCurvature cov x) / 2) * g x l k +
      dAlembertian g cov (fun y ↦ deriv id (g.scalarCurvature cov y)) x * g x l k -
      covHessian cov (fun y ↦ deriv id (g.scalarCurvature cov y)) x l k = coeff * T x l k) ↔ _
  rw [hdid, hhess, hdal, id_eq]; simp only [one_mul, zero_mul, add_zero, sub_zero]

end FOfRHelpers

/-- **Joint non-vacuity witness**: the 4D de Sitter GRW spacetime `(⊤ : Opens ℝ) × ℝ³` with
`f(t) = e^t` simultaneously satisfies `IsLorentzianMetric 3`, `IsPseudoGenRicciRecurrent`,
`IsGRWTorseFormingData`, `SatisfiesEinsteinFieldEqs` (`\kappa = 1, \sigma = 3, p = -3`),
`IsDarkEnergyEpoch`, and `SatisfiesFOfRGravity` (`F = id`). Note that `(σ, p) = (3, -3)` is the
unique dark-energy solution to eq. (1.3) for `\kappa = 1, \theta = 3`. -/
theorem deSitter_joint_witness :
    let cov := deSitterMetric.leviCivitaConnection
    let _ : ContMDiffCovariantDerivative cov ∞ :=
      deSitterMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    let u := grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))
    let v : (p : DeSitterM) → TangentSpace DeSitterI p →L[ℝ] ℝ :=
      fun p ↦ (-3 : ℝ) • deSitterMetric p (u p)
    let w : (p : DeSitterM) → TangentSpace DeSitterI p →L[ℝ] ℝ :=
      fun p ↦ deSitterMetric p (u p)
    let D : (p : DeSitterM) → LinearMap.BilinForm ℝ (TangentSpace DeSitterI p) := fun _ ↦ 0
    IsLorentzianMetric 3 deSitterMetric ∧
      IsPseudoGenRicciRecurrent deSitterMetric cov u v w D ∧
      IsGRWTorseFormingData deSitterMetric cov u (fun _ ↦ 1) (fun _ ↦ 3) ∧
      SatisfiesEinsteinFieldEqs deSitterMetric cov
        (perfectFluidEMT deSitterMetric u (fun _ ↦ 3) (fun _ ↦ -3)) 1 ∧
      IsDarkEnergyEpoch (fun _ : DeSitterM ↦ (3 : ℝ)) (fun _ : DeSitterM ↦ (-3 : ℝ)) ∧
      SatisfiesFOfRGravity deSitterMetric cov id
        (perfectFluidEMT deSitterMetric u (fun _ ↦ 3) (fun _ ↦ -3)) 1 := by
  intro cov _ u v w D
  have hLC := deSitterMetric.isLeviCivitaConnection_leviCivitaConnection
  have hdim4 : Module.finrank ℝ DeSitterModel = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hu_sm : ContMDiff DeSitterI DeSitterI.tangent ∞
      (fun p : DeSitterM ↦ (⟨p, u p⟩ : TangentBundle DeSitterI DeSitterM)) := contMDiff_dsH
  have hu_tl : ∀ p : DeSitterM, deSitterMetric p (u p) (u p) = -1 := deSitterMetric_dsH_dsH
  have hric_eq (p : DeSitterM) (l k : TangentSpace DeSitterI p) :
      cov.ricciTensor p l k = 3 * deSitterMetric p l k := by
    have h := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace DeSitterI p) ↦ B l k)
      (deSitterMetric_ricciTensor p)
    simpa [LinearMap.smul_apply, smul_eq_mul] using h
  have hric_prop : deSitterMetric.IsRicciProportional cov (fun _ ↦ 3) := by
    rw [isRicciProportional_iff]; intro p; rw [isPseudoEinsteinAt_iff]; exact hric_eq p
  have hnab : ∀ p : DeSitterM, cov.derivRicciTensor p = 0 := fun p ↦
    hLC.isMetricCompatible.derivRicciTensor_eq_zero_of_isRicciProportional hLC.torsion
      (by rw [show Module.finrank ℝ DeSitterModel = 4 from hdim4]; norm_num) hric_prop p
  let p₀ : DeSitterM := (⟨0, trivial⟩, 0)
  have hlor : IsLorentzianMetric 3 deSitterMetric := by
    rw [deSitterMetric_def]
    have h := isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ) deSitterScale
      contMDiff_deSitterScale deSitterScale_pos deSitterSpaceMetric
    rwa [finrank_euclideanSpace_fin] at h
  have hP : IsPseudoGenRicciRecurrent deSitterMetric cov u v w D :=
    { u_smooth := hu_sm, u_unit_timelike := hu_tl
      v_ne_zero := ⟨p₀, fun hv0 ↦ by
        have h := congrArg (fun L : TangentSpace DeSitterI p₀ →L[ℝ] ℝ ↦ L (u p₀)) hv0
        simp [v, hu_tl p₀] at h⟩
      w_ne_zero := ⟨p₀, fun hw0 ↦ by
        have h := congrArg (fun L : TangentSpace DeSitterI p₀ →L[ℝ] ℝ ↦ L (u p₀)) hw0
        simp [w, hu_tl p₀] at h⟩
      D_symm := fun _ ↦ ⟨fun _ _ ↦ rfl⟩, D_trace_zero := fun _ ↦ by simp [D]
      D_ortho := fun _ _ ↦ rfl
      ricci_recurrence := fun p l k i ↦ by
        rw [hnab p]
        simp only [zero_apply, LinearMap.zero_apply, smul_apply, smul_eq_mul,
          hric_eq p l k, D, v, w]; ring }
  have hG : IsGRWTorseFormingData deSitterMetric cov u (fun _ ↦ 1) (fun _ ↦ 3) :=
    { u_smooth := hu_sm, u_unit_timelike := hu_tl
      φ_ne_zero := fun _ ↦ one_ne_zero, θ_ne_zero := fun _ ↦ by norm_num
      torse_forming := fun p k i ↦ by
        change deSitterMetric p (cov dsH p k) i = _
        rw [deSitter_cov_dsH, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          deSitterMetric.apply_comm p (dsH p) i, deSitterMetric.apply_comm p i (dsH p)]
        change deSitterMetric p k i + deSitterMetric p (u p) k * deSitterMetric p (u p) i = _
        ring
      ricci_eigen := fun p a ↦ by rw [hric_eq p a (u p), deSitterMetric.apply_comm p a (u p)] }
  have hEFE : SatisfiesEinsteinFieldEqs deSitterMetric cov
      (perfectFluidEMT deSitterMetric u (fun _ ↦ 3) (fun _ ↦ -3)) 1 := by
    rw [perfectFluid_efe_iff deSitterMetric cov hdim4 hu_tl _ _ 1, isPerfectFluidRicci_iff]
    intro p l k; rw [hric_eq p l k]; ring
  have hDE : IsDarkEnergyEpoch (fun _ : DeSitterM ↦ (3 : ℝ)) (fun _ : DeSitterM ↦ (-3 : ℝ)) :=
    fun _ ↦ by norm_num
  have hFofR : SatisfiesFOfRGravity deSitterMetric cov id
      (perfectFluidEMT deSitterMetric u (fun _ ↦ 3) (fun _ ↦ -3)) 1 := by
    rw [satisfiesFOfRGravity_id_iff]
    intro p l k; rw [deSitterMetric_scalarCurvature p, hric_eq p l k, perfectFluidEMT_apply]; ring
  exact ⟨hlor, hP, hG, hEFE, hDE, hFofR⟩

end DeSitterWitness

/-! ### 2. Section 2 Metric, Degeneracy, Asymmetry, and Recurrence Counterexamples -/

section Section2Counterexamples

/-- Ambient model space `ℝ⁴` for the Section 2 counterexamples. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev e4 (i : Fin 4) : E4 := EuclideanSpace.basisFun (Fin 4) ℝ i

private lemma e4_apply (i j : Fin 4) : e4 i j = if i = j then 1 else 0 := by
  simp [e4, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private lemma e4_ne_zero (i : Fin 4) : e4 i ≠ 0 := by
  intro h; have h1 := congrArg (fun x : E4 ↦ x i) h; simp at h1

private def p4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Coordinate bilinear form for Section 2 eq. (2.1) on `ℝ⁴` (0-indexed):
`ds² = (dy⁰)² + (y⁰)² (dy¹)² + (y¹)² (dy²)² - (dy³)²`. -/
def sec2BilinCLM (y : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (p4 0).smulRight (p4 0) + (y 0 ^ 2) • (p4 1).smulRight (p4 1) +
    (y 1 ^ 2) • (p4 2).smulRight (p4 2) - (p4 3).smulRight (p4 3)

@[simp, grind =]
theorem sec2BilinCLM_apply (y u v : E4) :
    sec2BilinCLM y u v =
      u 0 * v 0 + y 0 ^ 2 * (u 1 * v 1) + y 1 ^ 2 * (u 2 * v 2) - u 3 * v 3 := by
  simp only [sec2BilinCLM, sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, p4, EuclideanSpace.coe_proj]

/-- Degeneracy on the hyperplane `y⁰ = 0` (paper `y¹ = 0`), refuting the global Lorentzian claim
in Section 2 (eq. 2.1). -/
theorem sec2BilinCLM_degenerate_y0 {y : E4} (hy : y 0 = 0) :
    ¬ (sec2BilinCLM y).toBilinForm.Nondegenerate := by
  intro hnd
  exact e4_ne_zero 1 (hnd.1 (e4 1) fun v ↦ by
    simp [ContinuousLinearMap.toBilinForm_apply, sec2BilinCLM_apply, hy])

/-- Degeneracy on the hyperplane `y¹ = 0` (paper `y² = 0`), refuting the global Lorentzian claim
in Section 2 (eq. 2.1). -/
theorem sec2BilinCLM_degenerate_y1 {y : E4} (hy : y 1 = 0) :
    ¬ (sec2BilinCLM y).toBilinForm.Nondegenerate := by
  intro hnd
  exact e4_ne_zero 2 (hnd.1 (e4 2) fun v ↦ by
    simp [ContinuousLinearMap.toBilinForm_apply, sec2BilinCLM_apply, hy])

/-- Explicit base point `(1, 1, 1, 0) ∈ ℝ⁴` used for Section 2 counterexamples. -/
def sec2BasePoint : E4 := WithLp.toLp 2 ![1, 1, 1, 0]

private lemma sec2BasePoint_apply :
    sec2BasePoint 0 = 1 ∧ sec2BasePoint 1 = 1 ∧ sec2BasePoint 2 = 1 ∧ sec2BasePoint 3 = 0 := by
  simp [sec2BasePoint]

/-- Coordinate matrix `D_{ij}(y)` from paper eq. (2.10) (`D₀₁ = (y₀² y₁²)⁻¹`, else `0`). -/
def sec2DMatrix (y : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ if i = 0 ∧ j = 1 then (y 0 ^ 2 * y 1 ^ 2)⁻¹ else 0

/-- Paper eq. (2.10) violates the symmetry requirement `D_{lk} = D_{kl}` of eq. (1.8). -/
theorem sec2DMatrix_not_isSymm : ¬ (sec2DMatrix sec2BasePoint).IsSymm := by
  intro hsymm
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 1 0) hsymm
  simp only [Matrix.transpose_apply, sec2DMatrix, sec2BasePoint_apply] at h01
  norm_num at h01

/-- Open domain `{y ∈ ℝ⁴ | 0 < y⁰ ∧ 0 < y¹}` where eq. (2.1) is smooth and nondegenerate. -/
def sec2Domain : Opens E4 :=
  ⟨{y : E4 | 0 < y 0 ∧ 0 < y 1},
    (isOpen_lt continuous_const (p4 0).continuous).inter
      (isOpen_lt continuous_const (p4 1).continuous)⟩

private lemma sec2Domain_convex : Convex ℝ (sec2Domain : Set E4) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy1⟩
  rcases eq_or_lt_of_le ha with rfl | _
  · have hb1 : b = 1 := by linarith
    subst hb1; exact ⟨by simpa using hy0, by simpa using hy1⟩
  · refine ⟨?_, ?_⟩ <;> dsimp <;> nlinarith

private lemma contMDiff_sec2BilinCLM_fn :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞ sec2BilinCLM := by
  have h0 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
      (fun _ : E4 ↦ (p4 0).smulRight (p4 0)) := contMDiff_const
  have h1 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
      (fun y : E4 ↦ (p4 0 y ^ 2) • (p4 1).smulRight (p4 1)) :=
    ((p4 0).contDiff.pow 2).contMDiff.smul contMDiff_const
  have h2 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
      (fun y : E4 ↦ (p4 1 y ^ 2) • (p4 2).smulRight (p4 2)) :=
    ((p4 1).contDiff.pow 2).contMDiff.smul contMDiff_const
  have h3 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
      (fun _ : E4 ↦ (p4 3).smulRight (p4 3)) := contMDiff_const
  exact ((h0.add h1).add h2).sub h3

private def sec2BilinTS (y : E4) :
    TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ :=
  sec2BilinCLM y

private lemma contMDiff_sec2BilinCLM :
    ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun y : E4 ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
        (E := fun z : E4 ↦ TangentSpace 𝓘(ℝ, E4) z →L[ℝ] TangentSpace 𝓘(ℝ, E4) z →L[ℝ] ℝ)
        y (sec2BilinTS y)) := by
  intro a
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, (contMDiff_sec2BilinCLM_fn a).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt (E4 →L[ℝ] ℝ)
    (fun z : E4 ↦ TangentSpace 𝓘(ℝ, E4) z →L[ℝ] ℝ) a).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ a)] with x hx₂
  ext u v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ := sec2BilinTS x u
  change ((trivializationAt (E4 →L[ℝ] ℝ)
    (fun z : E4 ↦ TangentSpace 𝓘(ℝ, E4) z →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

private lemma sec2BilinCLM_symm (y : E4) : (sec2BilinCLM y).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, sec2BilinCLM_apply]; ring⟩

private lemma sec2BilinCLM_nondegenerate {y : E4} (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    (sec2BilinCLM y).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : E4, (∀ v, (sec2BilinCLM y).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    have hu0 : u 0 = 0 := by simpa [sec2BilinCLM_apply, e4_apply] using hu (e4 0)
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.mp (by simpa [sec2BilinCLM_apply, e4_apply] using hu (e4 1))).resolve_left
        (pow_ne_zero 2 hy0)
    have hu2 : u 2 = 0 :=
      (mul_eq_zero.mp (by simpa [sec2BilinCLM_apply, e4_apply] using hu (e4 2))).resolve_left
        (pow_ne_zero 2 hy1)
    have hu3 : u 3 = 0 := by
      have h3 : -u 3 = 0 := by simpa [sec2BilinCLM_apply, e4_apply] using hu (e4 3)
      linarith
    ext i; fin_cases i <;> assumption
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(sec2BilinCLM_symm y).eq]; exact hv u⟩

/-- Canonical identification of `TangentSpace 𝓘(ℝ, E4) x` with `E4` on `sec2Domain`. -/
def sec2Coord (x : sec2Domain) : TangentSpace 𝓘(ℝ, E4) x ≃L[ℝ] E4 :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).trans (NormedSpace.fromTangentSpace x.1)

theorem sec2Coord_def (x : sec2Domain) :
    sec2Coord x = (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).trans
      (NormedSpace.fromTangentSpace x.1) := by rfl

/-- Genuine 4D smooth nondegenerate metric for eq. (2.1) on the open locus `sec2Domain`. -/
def sec2Metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := sec2Domain) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear sec2BilinTS sec2Domain,
      fun x ↦ contMDiffAt_restrictOpenTangentSpaceBilinear (contMDiff_sec2BilinCLM x.1)⟩
  symm x := ⟨fun v w ↦ by
    change restrictOpenTangentSpaceBilinear sec2BilinTS sec2Domain x v w =
      restrictOpenTangentSpaceBilinear sec2BilinTS sec2Domain x w v
    rw [restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply]
    exact (sec2BilinCLM_symm x.1).eq _ _⟩
  nondegenerate x := by
    have hnd := sec2BilinCLM_nondegenerate x.2.1.ne' x.2.2.ne'
    let e : E4 ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E4) x := (sec2Coord x).symm.toLinearEquiv
    have heq : (restrictOpenTangentSpaceBilinear sec2BilinTS sec2Domain x).toBilinForm =
        (sec2BilinCLM x.1).toBilinForm.congr e := by
      ext v w
      rw [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
        LinearMap.BilinForm.congr_apply, ContinuousLinearMap.toBilinForm_apply]
      rfl
    change (restrictOpenTangentSpaceBilinear sec2BilinTS sec2Domain x).toBilinForm.Nondegenerate
    rw [heq]
    exact hnd.congr e

@[simp, grind =]
theorem sec2Metric_apply (x : sec2Domain) (u v : TangentSpace 𝓘(ℝ, E4) x) :
    sec2Metric x u v =
      sec2Coord x u 0 * sec2Coord x v 0 +
        x.1 0 ^ 2 * (sec2Coord x u 1 * sec2Coord x v 1) +
        x.1 1 ^ 2 * (sec2Coord x u 2 * sec2Coord x v 2) -
        sec2Coord x u 3 * sec2Coord x v 3 := by
  change restrictOpenTangentSpaceBilinear sec2BilinTS sec2Domain x u v = _
  rw [restrictOpenTangentSpaceBilinear_apply]
  exact sec2BilinCLM_apply x.1 (sec2Coord x u) (sec2Coord x v)

/-- Base point `(1, 1, 1, 0)` inside `sec2Domain`. -/
def sec2P0 : sec2Domain :=
  ⟨sec2BasePoint,
    by change 0 < sec2BasePoint 0 ∧ 0 < sec2BasePoint 1; simp [sec2BasePoint_apply]⟩

/-- Coordinate vector field `\partial_i` on `sec2Domain`. -/
def sec2Partial (i : Fin 4) : Π x : sec2Domain, TangentSpace 𝓘(ℝ, E4) x :=
  VectorField.mpullback 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : sec2Domain → E4)
    (TauCeti.constVectorField (EuclideanSpace.basisFun (Fin 4) ℝ i))

theorem sec2Partial_apply (i : Fin 4) (x : sec2Domain) :
    sec2Partial i x = (sec2Coord x).symm (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  rw [sec2Partial, VectorField.mpullback_apply, mfderiv_subtype_val,
    ContinuousLinearMap.inverse_equiv, TauCeti.constVectorField_apply, sec2Coord_def]
  rfl

private lemma sec2Coord_sec2Partial (i : Fin 4) (x : sec2Domain) :
    sec2Coord x (sec2Partial i x) = e4 i := by
  rw [sec2Partial_apply, ContinuousLinearEquiv.apply_symm_apply]

private lemma sec2Metric_partial_partial (a b : Fin 4) (y : sec2Domain) :
    sec2Metric y (sec2Partial a y) (sec2Partial b y) =
      if a = b then
        (if a = 0 then 1 else if a = 1 then y.1 0 ^ 2 else if a = 2 then y.1 1 ^ 2 else -1)
      else 0 := by
  fin_cases a <;> fin_cases b <;> simp [sec2Metric_apply, sec2Coord_sec2Partial]

/-- `sec2Metric` is a genuine 4D Lorentzian metric of signature `(3, 1)` on `sec2Domain`. -/
theorem sec2Metric_isLorentzianMetric : IsLorentzianMetric 3 sec2Metric := by
  have : PreconnectedSpace sec2Domain :=
    Subtype.preconnectedSpace sec2Domain_convex.isPreconnected
  refine isLorentzianMetric_of_signature_eq (x₀ := sec2P0) ?_
  let B := (sec2Metric sec2P0).toBilinForm
  have hB (a b : Fin 4) : B (sec2Partial a sec2P0) (sec2Partial b sec2P0) =
      if a = b then (if a = 3 then -1 else 1) else 0 := by
    trans sec2Metric sec2P0 (sec2Partial a sec2P0) (sec2Partial b sec2P0)
    · rfl
    · rw [sec2Metric_partial_partial]
      fin_cases a <;> fin_cases b <;> simp [sec2P0, sec2BasePoint_apply]
  let v3 : Fin 3 → TangentSpace 𝓘(ℝ, E4) sec2P0 := fun i ↦ sec2Partial i.castSucc sec2P0
  have hv3_orth : B.iIsOrtho v3 := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [v3]
  have hv3_pos : ∀ i : Fin 3, 0 < B (v3 i) (v3 i) := fun i ↦ by fin_cases i <;> simp [v3, hB]
  have hpos_ge := B.card_le_sigPos_toQuadraticMap_of_iIsOrtho hv3_orth hv3_pos
  let v1 : Fin 1 → TangentSpace 𝓘(ℝ, E4) sec2P0 := fun _ ↦ sec2Partial 3 sec2P0
  have hv1_orth : B.iIsOrtho v1 := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij; exact False.elim (hij (Subsingleton.elim i j))
  have hv1_neg : ∀ i : Fin 1, B (v1 i) (v1 i) < 0 := fun _ ↦ by simp [v1, hB]
  have hneg_ge := B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hv1_orth hv1_neg
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
    ((sec2Metric.nondegenerate sec2P0).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (sec2Metric.symm sec2P0)))
  have hfin4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E4) sec2P0) = 4 := by
    rw [LinearEquiv.finrank_eq (sec2Coord sec2P0).toLinearEquiv, finrank_euclideanSpace_fin]
  simp only [Fintype.card_fin] at hpos_ge hneg_ge; rw [hfin4] at hsum
  have hpos3 : _root_.sigPos B.toQuadraticMap = 3 := by omega
  have hneg1 : _root_.sigNeg B.toQuadraticMap = 1 := by omega
  rw [Prod.ext_iff, sec2Metric.signature_fst, sec2Metric.signature_snd]
  exact ⟨hpos3, hneg1⟩

private lemma contMDiff_sec2Partial (i : Fin 4) :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent ∞
      (fun x : sec2Domain ↦ (⟨x, sec2Partial i x⟩ : TangentBundle 𝓘(ℝ, E4) sec2Domain)) :=
  (TauCeti.contMDiff_constVectorField (e4 i)).mpullback_vectorField contMDiff_subtype_val
    (fun x ↦ by rw [mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv) le_rfl

private lemma sec2Partial_mdiff (i : Fin 4) (x : sec2Domain) :
    MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent
      (fun y : sec2Domain ↦ (⟨y, sec2Partial i y⟩ : TangentBundle 𝓘(ℝ, E4) sec2Domain)) x :=
  (contMDiff_sec2Partial i x).mdifferentiableAt (by simp)

private lemma const4_mdiff (i : Fin 4) (z : E4) :
    MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent
      (fun y : E4 ↦ (⟨y, TauCeti.constVectorField (e4 i) y⟩ :
        TangentBundle 𝓘(ℝ, E4) E4)) z :=
  (TauCeti.contMDiff_constVectorField (e4 i) (n := ∞) z).mdifferentiableAt (by simp)

private lemma mlieBracket_sec2Partial (i j : Fin 4) (x : sec2Domain) :
    mlieBracket 𝓘(ℝ, E4) (sec2Partial i) (sec2Partial j) x = 0 := by
  have : IsManifold 𝓘(ℝ, E4) (minSmoothness ℝ 2) sec2Domain :=
    by rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E4) (minSmoothness ℝ 2) E4 :=
    by rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hsub : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (minSmoothness ℝ 2)
      (Subtype.val : sec2Domain → E4) x :=
    (contMDiff_subtype_val x).of_le (by rw [minSmoothness_of_isRCLikeNormedField])
  change mlieBracket 𝓘(ℝ, E4)
    (VectorField.mpullback 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : sec2Domain → E4)
      (TauCeti.constVectorField (e4 i)))
    (VectorField.mpullback 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : sec2Domain → E4)
      (TauCeti.constVectorField (e4 j))) x = 0
  rw [← VectorField.mpullback_mlieBracket (const4_mdiff i x.1) (const4_mdiff j x.1) hsub le_rfl]
  have hc (k : Fin 4) : TauCeti.constVectorField (e4 k) = fun _ : E4 ↦ e4 k :=
    funext fun z ↦ by rw [TauCeti.constVectorField_apply, NormedSpace.fromTangentSpace_symm_apply]
  rw [hc i, hc j, VectorField.mpullback_apply, mlieBracket_const_model_space, map_zero]

private lemma contMDiff_sec2CoordFun (k : Fin 4) :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : sec2Domain ↦ y.1 k) :=
  (p4 k).contDiff.contMDiff.comp contMDiff_subtype_val

private lemma mvfderiv_sec2CoordFun (k s : Fin 4) (x : sec2Domain) :
    mvfderiv 𝓘(ℝ, E4) (fun y : sec2Domain ↦ y.1 k) x (sec2Partial s x) =
      if k = s then 1 else 0 := by
  have hk : (fun y : sec2Domain ↦ y.1 k) = p4 k ∘ Subtype.val := by rfl
  have hsub : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : sec2Domain → E4) x :=
    (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
  rw [hk, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp x (p4 k).differentiableAt.mdifferentiableAt hsub,
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    (p4 k).fderiv]
  have hsp : NormedSpace.fromTangentSpace x.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x (sec2Partial s x)) = e4 s := by
    rw [← sec2Coord_sec2Partial s x, sec2Coord_def]; rfl
  change (p4 k) (NormedSpace.fromTangentSpace x.1
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x (sec2Partial s x))) = _
  rw [hsp, p4, EuclideanSpace.coe_proj]; dsimp only; rw [e4_apply]
  by_cases h : k = s <;> simp [h, Ne.symm]

private lemma mvfderiv_sec2Pow2 (k s : Fin 4) (x : sec2Domain) :
    mvfderiv 𝓘(ℝ, E4) (fun y : sec2Domain ↦ y.1 k ^ 2) x (sec2Partial s x) =
      if k = s then 2 * x.1 k else 0 := by
  have hmul : (fun y : sec2Domain ↦ y.1 k ^ 2) = fun y ↦ y.1 k * y.1 k := funext fun y ↦ sq _
  have hd : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y : sec2Domain ↦ y.1 k) x :=
    (contMDiff_sec2CoordFun k x).mdifferentiableAt (by simp)
  rw [hmul, mvfderiv_fun_mul hd hd, add_apply, smul_apply, smul_eq_mul, mvfderiv_sec2CoordFun]
  split_ifs <;> simp; ring

private lemma mvfderiv_sec2Metric_partial (a b m : Fin 4) (x : sec2Domain) :
    mvfderiv 𝓘(ℝ, E4) (fun y : sec2Domain ↦ sec2Metric y (sec2Partial a y) (sec2Partial b y))
        x (sec2Partial m x) =
      if a = 1 ∧ b = 1 ∧ m = 0 then 2 * x.1 0
      else if a = 2 ∧ b = 2 ∧ m = 1 then 2 * x.1 1 else 0 := by
  by_cases h1 : a = 1 ∧ b = 1
  · rcases h1 with ⟨rfl, rfl⟩
    rw [show (fun y : sec2Domain ↦ sec2Metric y (sec2Partial 1 y) (sec2Partial 1 y)) =
        fun y ↦ y.1 0 ^ 2 from funext fun y ↦ by rw [sec2Metric_partial_partial]; simp]
    exact (mvfderiv_sec2Pow2 0 m x).trans (by fin_cases m <;> simp)
  by_cases h2 : a = 2 ∧ b = 2
  · rcases h2 with ⟨rfl, rfl⟩
    rw [show (fun y : sec2Domain ↦ sec2Metric y (sec2Partial 2 y) (sec2Partial 2 y)) =
        fun y ↦ y.1 1 ^ 2 from funext fun y ↦ by rw [sec2Metric_partial_partial]; simp]
    exact (mvfderiv_sec2Pow2 1 m x).trans (by fin_cases m <;> simp)
  have hc : (fun y : sec2Domain ↦ sec2Metric y (sec2Partial a y) (sec2Partial b y)) =
      fun _ ↦ if a = b then (if a = 0 then 1 else if a = 3 then -1 else 0) else 0 := by
    funext y; rw [sec2Metric_partial_partial]; fin_cases a <;> fin_cases b <;> simp_all
  rw [hc, mvfderiv_const, zero_apply]
  split_ifs with ha hb
  · exact absurd ⟨ha.1, ha.2.1⟩ h1
  · exact absurd ⟨hb.1, hb.2.1⟩ h2
  · rfl

private def sec2Christoffel (i j : Fin 4) (x : sec2Domain) : TangentSpace 𝓘(ℝ, E4) x :=
  match i, j with
  | 0, 1 => (x.1 0)⁻¹ • sec2Partial 1 x
  | 1, 0 => (x.1 0)⁻¹ • sec2Partial 1 x
  | 1, 1 => (-x.1 0) • sec2Partial 0 x
  | 1, 2 => (x.1 1)⁻¹ • sec2Partial 2 x
  | 2, 1 => (x.1 1)⁻¹ • sec2Partial 2 x
  | 2, 2 => (-x.1 1 / x.1 0 ^ 2) • sec2Partial 1 x
  | _, _ => 0

private lemma sec2_cov_partial (i j : Fin 4) (x : sec2Domain) :
    sec2Metric.leviCivitaConnection (sec2Partial i) x (sec2Partial j x) =
      sec2Christoffel i j x := by
  rw [← sub_eq_zero]
  refine (sec2Metric.nondegenerate x).1 _ fun u ↦ ?_
  have hu : u = ∑ k : Fin 4, sec2Coord x u k • sec2Partial k x := by
    have hs := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (sec2Coord x u)
    simpa only [map_sum, map_smul, sec2Partial_apply, ContinuousLinearEquiv.symm_apply_apply,
      EuclideanSpace.basisFun_repr] using (congrArg (sec2Coord x).symm hs).symm
  have hk (k : Fin 4) : sec2Metric x (sec2Metric.leviCivitaConnection (sec2Partial i) x
      (sec2Partial j x) - sec2Christoffel i j x) (sec2Partial k x) = 0 := by
    have h2 : 2 * sec2Metric x (sec2Metric.leviCivitaConnection (sec2Partial i) x
          (sec2Partial j x)) (sec2Partial k x) =
        2 * sec2Metric x (sec2Christoffel i j x) (sec2Partial k x) := by
      rw [sec2Metric.two_apply_leviCivitaConnection_eq_koszul
          (sec2Partial_mdiff j x) (sec2Partial_mdiff i x) (sec2Partial_mdiff k x),
        ContMDiffNondegenerateMetric.koszul_apply]
      simp only [mlieBracket_sec2Partial, map_zero, zero_apply, sub_zero,
        mvfderiv_sec2Metric_partial]
      have hx0 : x.1 0 ≠ 0 := x.2.1.ne'
      have hx1 : x.1 1 ≠ 0 := x.2.2.ne'
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [-sec2Metric_apply, sec2Christoffel, sec2Metric_partial_partial] <;>
        field_simp [hx0, hx1]
    rw [map_sub, sub_apply]; linarith
  rw [hu, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]; exact mul_eq_zero_of_right _ (hk k)

private lemma sec2_cov_smul_partial {f : sec2Domain → ℝ} {x : sec2Domain}
    (hf : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ) ∞ f x) (r s : Fin 4) :
    sec2Metric.leviCivitaConnection (fun y : sec2Domain ↦ f y • sec2Partial r y) x
        (sec2Partial s x) =
      mvfderiv 𝓘(ℝ, E4) f x (sec2Partial s x) • sec2Partial r x +
        f x • sec2Christoffel r s x := by
  let cov := sec2Metric.leviCivitaConnection
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz (sec2Partial_mdiff r x)
    (hf.mdifferentiableAt (by simp)) (trivial : x ∈ Set.univ)
  have hfun : (fun y : sec2Domain ↦ f y • sec2Partial r y) = f • sec2Partial r := by rfl
  rw [hfun, hleib, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    sec2_cov_partial r s x, add_comm]

private lemma mvfderiv_sec2Inv (k s : Fin 4) {x : sec2Domain} (hx : x.1 k ≠ 0) :
    mvfderiv 𝓘(ℝ, E4) (fun y : sec2Domain ↦ (y.1 k)⁻¹) x (sec2Partial s x) =
      if k = s then -(x.1 k ^ 2)⁻¹ else 0 := by
  have hcomp : (fun y : sec2Domain ↦ (y.1 k)⁻¹) =
      (fun t : ℝ ↦ t⁻¹) ∘ (fun y : sec2Domain ↦ y.1 k) := by rfl
  rw [hcomp, TauCeti.mvfderiv_scalar_comp
      ((contMDiff_sec2CoordFun k x).mdifferentiableAt (by simp)) (differentiableAt_inv hx),
    smul_apply, smul_eq_mul, deriv_inv, mvfderiv_sec2CoordFun]
  split_ifs <;> simp

private lemma mvfderiv_sec2Neg (k s : Fin 4) (x : sec2Domain) :
    mvfderiv 𝓘(ℝ, E4) (fun y : sec2Domain ↦ -y.1 k) x (sec2Partial s x) =
      if k = s then -1 else 0 := by
  rw [mvfderiv_fun_neg (g := fun y : sec2Domain ↦ y.1 k), neg_apply, mvfderiv_sec2CoordFun]
  split_ifs <;> simp

private lemma mvfderiv_sec2M10 (s : Fin 4) (x : sec2Domain) :
    mvfderiv 𝓘(ℝ, E4) (fun y : sec2Domain ↦ -y.1 1 / y.1 0 ^ 2) x (sec2Partial s x) =
      if s = 0 then 2 * x.1 1 / x.1 0 ^ 3 else if s = 1 then -(x.1 0 ^ 2)⁻¹ else 0 := by
  have hfun : (fun y : sec2Domain ↦ -y.1 1 / y.1 0 ^ 2) =
      fun y : sec2Domain ↦ (-y.1 1) * (y.1 0 ^ 2)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  have hdi : mvfderiv 𝓘(ℝ, E4) (fun y : sec2Domain ↦ (y.1 0 ^ 2)⁻¹) x (sec2Partial s x) =
      if 0 = s then -(2 * x.1 0) / x.1 0 ^ 4 else 0 := by
    have hp := ((contMDiff_sec2CoordFun 0).pow 2 x).mdifferentiableAt (by simp)
    rw [show (fun y : sec2Domain ↦ (y.1 0 ^ 2)⁻¹) = (fun t : ℝ ↦ t⁻¹) ∘ _ from rfl,
      TauCeti.mvfderiv_scalar_comp hp (differentiableAt_inv (pow_ne_zero 2 x.2.1.ne')),
      smul_apply, smul_eq_mul, deriv_inv, mvfderiv_sec2Pow2]
    split_ifs <;> simp [div_eq_mul_inv]; ring
  rw [hfun, mvfderiv_fun_mul (((contMDiff_sec2CoordFun 1).neg x).mdifferentiableAt (by simp))
      ((((contMDiff_sec2CoordFun 0).pow 2 x).inv₀
        (pow_ne_zero 2 x.2.1.ne')).mdifferentiableAt (by simp)),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mvfderiv_sec2Neg, hdi]
  fin_cases s <;> simp; field_simp [x.2.1.ne']

private lemma sec2_ricci_eq_sum (i j : Fin 4) (x : sec2Domain) :
    let _ : ContMDiffCovariantDerivative sec2Metric.leviCivitaConnection ∞ :=
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    sec2Metric.leviCivitaConnection.ricciTensor x (sec2Partial i x) (sec2Partial j x) =
      ∑ m : Fin 4,
        sec2Coord x (sec2Metric.leviCivitaConnection (fun y ↦
            sec2Metric.leviCivitaConnection (sec2Partial j) y (sec2Partial i y)) x
            (sec2Partial m x) -
          sec2Metric.leviCivitaConnection (fun y ↦
            sec2Metric.leviCivitaConnection (sec2Partial j) y (sec2Partial m y)) x
            (sec2Partial i x)) m := by
  intro _; let cov := sec2Metric.leviCivitaConnection
  let b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (sec2Coord x).symm.toLinearEquiv
  have hb (m : Fin 4) : b m = sec2Partial m x := by simp [b, sec2Partial_apply]
  have hrepr (z : TangentSpace 𝓘(ℝ, E4) x) (m : Fin 4) : b.repr z m = sec2Coord x z m := by
    simp [b, EuclideanSpace.basisFun_repr]
  rw [cov.ricciTensor_eq_sum x b]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hb, hrepr, cov.curvatureTensor_apply x (contMDiff_sec2Partial m) (contMDiff_sec2Partial i)
      (contMDiff_sec2Partial j),
    CovariantDerivative.curvatureOperator_apply, mlieBracket_sec2Partial, map_zero, sub_zero]

private lemma sec2_cov1_funs :
    (fun y ↦ sec2Metric.leviCivitaConnection (sec2Partial 1) y (sec2Partial 0 y)) =
        (fun y ↦ (y.1 0)⁻¹ • sec2Partial 1 y) ∧
      (fun y ↦ sec2Metric.leviCivitaConnection (sec2Partial 1) y (sec2Partial 1 y)) =
        (fun y ↦ (-y.1 0) • sec2Partial 0 y) ∧
      (fun y ↦ sec2Metric.leviCivitaConnection (sec2Partial 1) y (sec2Partial 2 y)) =
        (fun y ↦ (y.1 1)⁻¹ • sec2Partial 2 y) ∧
      (fun y ↦ sec2Metric.leviCivitaConnection (sec2Partial 1) y (sec2Partial 3 y)) = 0 :=
  ⟨funext fun y ↦ by rw [sec2_cov_partial]; rfl, funext fun y ↦ by rw [sec2_cov_partial]; rfl,
   funext fun y ↦ by rw [sec2_cov_partial]; rfl, funext fun y ↦ by rw [sec2_cov_partial]; rfl⟩

private lemma sec2_ricci_01 (x : sec2Domain) :
    let _ : ContMDiffCovariantDerivative sec2Metric.leviCivitaConnection ∞ :=
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    sec2Metric.leviCivitaConnection.ricciTensor x (sec2Partial 0 x) (sec2Partial 1 x) =
      (x.1 0 * x.1 1)⁻¹ := by
  intro _; let cov := sec2Metric.leviCivitaConnection
  obtain ⟨h10, h11, h12, h13⟩ := sec2_cov1_funs
  have h0i := (contMDiff_sec2CoordFun 0 x).inv₀ x.2.1.ne'
  rw [sec2_ricci_eq_sum, Fin.sum_univ_four, h10, h11, h12, h13,
    cov.isCovariantDerivativeOnUniv.zero, zero_apply, sub_zero,
    sec2_cov_smul_partial h0i 1 0, sec2_cov_smul_partial h0i 1 1,
    sec2_cov_smul_partial h0i 1 2, sec2_cov_smul_partial h0i 1 3,
    sec2_cov_smul_partial ((contMDiff_sec2CoordFun 0).neg x) 0 0,
    sec2_cov_smul_partial ((contMDiff_sec2CoordFun 1 x).inv₀ x.2.2.ne') 2 0,
    mvfderiv_sec2Inv 0 0 x.2.1.ne', mvfderiv_sec2Inv 0 1 x.2.1.ne',
    mvfderiv_sec2Inv 0 2 x.2.1.ne', mvfderiv_sec2Inv 0 3 x.2.1.ne',
    mvfderiv_sec2Neg 0 0 x, mvfderiv_sec2Inv 1 0 x.2.2.ne']
  simp only [sub_self, map_sub, map_add, map_smul, smul_eq_mul, sec2Christoffel,
    sec2Coord_sec2Partial, e4_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  norm_num; field_simp [x.2.1.ne', x.2.2.ne']

private lemma sec2_ricci_11 (x : sec2Domain) :
    let _ : ContMDiffCovariantDerivative sec2Metric.leviCivitaConnection ∞ :=
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    sec2Metric.leviCivitaConnection.ricciTensor x (sec2Partial 1 x) (sec2Partial 1 x) = 0 := by
  intro _; let cov := sec2Metric.leviCivitaConnection
  obtain ⟨h10, h11, h12, h13⟩ := sec2_cov1_funs
  have h0n := (contMDiff_sec2CoordFun 0).neg x
  rw [sec2_ricci_eq_sum, Fin.sum_univ_four, h10, h11, h12, h13,
    cov.isCovariantDerivativeOnUniv.zero, zero_apply, sub_zero, sub_self, map_zero,
    PiLp.zero_apply, sec2_cov_smul_partial h0n 0 0,
    sec2_cov_smul_partial ((contMDiff_sec2CoordFun 0 x).inv₀ x.2.1.ne') 1 1,
    sec2_cov_smul_partial h0n 0 2,
    sec2_cov_smul_partial ((contMDiff_sec2CoordFun 1 x).inv₀ x.2.2.ne') 2 1,
    sec2_cov_smul_partial h0n 0 3, mvfderiv_sec2Neg 0 0 x, mvfderiv_sec2Inv 0 1 x.2.1.ne',
    mvfderiv_sec2Neg 0 2 x, mvfderiv_sec2Inv 1 1 x.2.2.ne', mvfderiv_sec2Neg 0 3 x]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, sec2Christoffel, sec2Coord_sec2Partial,
    e4_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  norm_num; field_simp [x.2.1.ne', x.2.2.ne']; ring

private lemma sec2_ricci_22 (x : sec2Domain) :
    let _ : ContMDiffCovariantDerivative sec2Metric.leviCivitaConnection ∞ :=
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    sec2Metric.leviCivitaConnection.ricciTensor x (sec2Partial 2 x) (sec2Partial 2 x) = 0 := by
  intro _; let cov := sec2Metric.leviCivitaConnection
  have h20 : (fun y ↦ cov (sec2Partial 2) y (sec2Partial 0 y)) = 0 :=
    funext fun y ↦ by rw [sec2_cov_partial]; rfl
  have h21 : (fun y ↦ cov (sec2Partial 2) y (sec2Partial 1 y)) =
      fun y ↦ (y.1 1)⁻¹ • sec2Partial 2 y := funext fun y ↦ by rw [sec2_cov_partial]; rfl
  have h22 : (fun y ↦ cov (sec2Partial 2) y (sec2Partial 2 y)) =
      fun y ↦ (-y.1 1 / y.1 0 ^ 2) • sec2Partial 1 y :=
    funext fun y ↦ by rw [sec2_cov_partial]; rfl
  have h23 : (fun y ↦ cov (sec2Partial 2) y (sec2Partial 3 y)) = 0 :=
    funext fun y ↦ by rw [sec2_cov_partial]; rfl
  have hm10 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : sec2Domain ↦ -y.1 1 / y.1 0 ^ 2) x :=
    ((contMDiff_sec2CoordFun 1).neg x).div₀ ((contMDiff_sec2CoordFun 0).pow 2 x)
      (pow_ne_zero 2 x.2.1.ne')
  rw [sec2_ricci_eq_sum, Fin.sum_univ_four, h20, h21, h22, h23,
    cov.isCovariantDerivativeOnUniv.zero, zero_apply, sub_zero, sub_self, map_zero,
    PiLp.zero_apply, sec2_cov_smul_partial hm10 1 0, sec2_cov_smul_partial hm10 1 1,
    sec2_cov_smul_partial ((contMDiff_sec2CoordFun 1 x).inv₀ x.2.2.ne') 2 2,
    sec2_cov_smul_partial hm10 1 3, mvfderiv_sec2M10 0 x, mvfderiv_sec2M10 1 x,
    mvfderiv_sec2Inv 1 2 x.2.2.ne', mvfderiv_sec2M10 3 x]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, sec2Christoffel, sec2Coord_sec2Partial,
    e4_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  norm_num; field_simp [x.2.1.ne', x.2.2.ne']; ring

/-- Exact covariant derivative `(\nabla_0 \mathrm{Ric})_{01} = -2` at `(1, 1, 1, 0)` (paper eq.
2.6 claims `+1` with opposite Ricci sign `-1/(y¹ y²)`; under either sign `±(-2) ≠ 1`). -/
theorem sec2_derivRicci_010 :
    let cov := sec2Metric.leviCivitaConnection
    let _ : ContMDiffCovariantDerivative cov ∞ :=
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    cov.derivRicciTensor sec2P0 (sec2Partial 0 sec2P0) (sec2Partial 1 sec2P0)
        (sec2Partial 0 sec2P0) = -2 := by
  intro cov _
  rw [cov.derivRicciTensor_apply (sec2Partial_mdiff 0 sec2P0) (sec2Partial_mdiff 1 sec2P0)
    (sec2Partial 0 sec2P0)]
  have hinv_eq : (fun y : sec2Domain ↦ cov.ricciTensor y (sec2Partial 0 y) (sec2Partial 1 y)) =
      (fun t : ℝ ↦ t⁻¹) ∘ (fun y : sec2Domain ↦ y.1 0 * y.1 1) :=
    funext fun y ↦ sec2_ricci_01 y
  have hmul_d : mvfderiv 𝓘(ℝ, E4) (fun y : sec2Domain ↦ y.1 0 * y.1 1) sec2P0
      (sec2Partial 0 sec2P0) = 1 := by
    rw [mvfderiv_fun_mul ((contMDiff_sec2CoordFun 0 sec2P0).mdifferentiableAt (by simp))
        ((contMDiff_sec2CoordFun 1 sec2P0).mdifferentiableAt (by simp)),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      mvfderiv_sec2CoordFun, mvfderiv_sec2CoordFun]
    simp [sec2P0, sec2BasePoint_apply]
  have hm : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y : sec2Domain ↦ y.1 0 * y.1 1) sec2P0 :=
    (((contMDiff_sec2CoordFun 0).mul (contMDiff_sec2CoordFun 1)) sec2P0).mdifferentiableAt
      (by simp)
  rw [hinv_eq, TauCeti.mvfderiv_scalar_comp hm
      (differentiableAt_inv (by simp [sec2P0, sec2BasePoint_apply] :
        sec2P0.1 0 * sec2P0.1 1 ≠ 0)),
    smul_apply, smul_eq_mul, deriv_inv, hmul_d, sec2_cov_partial, sec2_cov_partial]
  change -((sec2P0.1 0 * sec2P0.1 1) ^ 2)⁻¹ * 1 -
      cov.ricciTensor sec2P0 0 (sec2Partial 1 sec2P0) -
    cov.ricciTensor sec2P0 (sec2Partial 0 sec2P0) ((sec2P0.1 0)⁻¹ • sec2Partial 1 sec2P0) = -2
  simp only [map_zero, LinearMap.zero_apply, map_smul, smul_eq_mul]
  rw [sec2_ricci_01 sec2P0]; simp only [sec2P0, sec2BasePoint_apply]; norm_num

/-- Exact covariant derivative `(\nabla_1 \mathrm{Ric})_{11} = 2` at `(1, 1, 1, 0)`, refuting both
the Section 2 prose claim ("other cases hold trivially") and eq. (1.7) component `(2, 2, 2)`. -/
theorem sec2_derivRicci_111 :
    let cov := sec2Metric.leviCivitaConnection
    let _ : ContMDiffCovariantDerivative cov ∞ :=
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    cov.derivRicciTensor sec2P0 (sec2Partial 1 sec2P0) (sec2Partial 1 sec2P0)
        (sec2Partial 1 sec2P0) = 2 := by
  intro cov _
  rw [cov.derivRicciTensor_apply (sec2Partial_mdiff 1 sec2P0) (sec2Partial_mdiff 1 sec2P0)
    (sec2Partial 1 sec2P0)]
  have hfun : (fun y : sec2Domain ↦ cov.ricciTensor y (sec2Partial 1 y) (sec2Partial 1 y)) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ sec2_ricci_11 y
  rw [hfun, mvfderiv_const, zero_apply, sec2_cov_partial]
  change 0 - cov.ricciTensor sec2P0 ((-sec2P0.1 0) • sec2Partial 0 sec2P0)
      (sec2Partial 1 sec2P0) -
    cov.ricciTensor sec2P0 (sec2Partial 1 sec2P0) ((-sec2P0.1 0) • sec2Partial 0 sec2P0) = 2
  have hsym : cov.ricciTensor sec2P0 (sec2Partial 1 sec2P0) (sec2Partial 0 sec2P0) =
      cov.ricciTensor sec2P0 (sec2Partial 0 sec2P0) (sec2Partial 1 sec2P0) :=
    sec2Metric.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.ricciTensor_comm
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.torsion sec2P0 _ _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym, sec2_ricci_01 sec2P0]; simp only [sec2P0, sec2BasePoint_apply]; norm_num

/-- Exact covariant derivative `(\nabla_1 \mathrm{Ric})_{22} = 0` at `(1, 1, 1, 0)`, refuting
paper eq. (1.7) component `(2, 3, 3)` (whose RHS equals `1`). -/
theorem sec2_derivRicci_221 :
    let cov := sec2Metric.leviCivitaConnection
    let _ : ContMDiffCovariantDerivative cov ∞ :=
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    cov.derivRicciTensor sec2P0 (sec2Partial 2 sec2P0) (sec2Partial 2 sec2P0)
        (sec2Partial 1 sec2P0) = 0 := by
  intro cov _
  rw [cov.derivRicciTensor_apply (sec2Partial_mdiff 2 sec2P0) (sec2Partial_mdiff 2 sec2P0)
    (sec2Partial 1 sec2P0)]
  have hfun : (fun y : sec2Domain ↦ cov.ricciTensor y (sec2Partial 2 y) (sec2Partial 2 y)) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ sec2_ricci_22 y
  rw [hfun, mvfderiv_const, zero_apply, sec2_cov_partial]
  change 0 - cov.ricciTensor sec2P0 ((sec2P0.1 1)⁻¹ • sec2Partial 2 sec2P0)
      (sec2Partial 2 sec2P0) -
    cov.ricciTensor sec2P0 (sec2Partial 2 sec2P0) ((sec2P0.1 1)⁻¹ • sec2Partial 2 sec2P0) = 0
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [sec2_ricci_22 sec2P0]; ring

/-- Paper eqs. (2.7)–(2.10) vector/1-form/bilinear fields on `sec2Domain` fail
`IsPseudoGenRicciRecurrent` (both via asymmetry of `D` and via components `(0,1,0)`, `(1,1,1)`,
and `(2,2,1)`). -/
theorem sec2_not_isPseudoGenRicciRecurrent :
    let cov := sec2Metric.leviCivitaConnection
    let _ : ContMDiffCovariantDerivative cov ∞ :=
      sec2Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    let u : Π y : sec2Domain, TangentSpace 𝓘(ℝ, E4) y := fun y ↦ -sec2Partial 3 y
    let v : (y : sec2Domain) → TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ :=
      fun y ↦ y.1 0 • (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).comp
          (sec2Coord y).toContinuousLinearMap +
        y.1 1 • (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).comp
          (sec2Coord y).toContinuousLinearMap
    let w : (y : sec2Domain) → TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ :=
      fun y ↦ y.1 1 • (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).comp
          (sec2Coord y).toContinuousLinearMap +
        y.1 0 • (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).comp
          (sec2Coord y).toContinuousLinearMap
    let D : (y : sec2Domain) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E4) y) :=
      fun y ↦ LinearMap.mk₂ ℝ
        (fun a b ↦ (y.1 0 ^ 2 * y.1 1 ^ 2)⁻¹ * (sec2Coord y a 0 * sec2Coord y b 1))
        (fun a₁ a₂ b ↦ by simp only [map_add, PiLp.add_apply]; ring)
        (fun c a b ↦ by simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring)
        (fun a b₁ b₂ ↦ by simp only [map_add, PiLp.add_apply]; ring)
        (fun c a b ↦ by simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring)
    ¬ IsPseudoGenRicciRecurrent sec2Metric cov u v w D := by
  intro cov _ u v w D hP
  have h111 := hP.ricci_recurrence sec2P0 (sec2Partial 1 sec2P0) (sec2Partial 1 sec2P0)
    (sec2Partial 1 sec2P0)
  have hd : cov.derivRicciTensor sec2P0 (sec2Partial 1 sec2P0) (sec2Partial 1 sec2P0)
      (sec2Partial 1 sec2P0) = 2 := sec2_derivRicci_111
  have hr : cov.ricciTensor sec2P0 (sec2Partial 1 sec2P0) (sec2Partial 1 sec2P0) = 0 :=
    sec2_ricci_11 sec2P0
  have hg11 : sec2Metric sec2P0 (sec2Partial 1 sec2P0) (sec2Partial 1 sec2P0) = 1 := by
    rw [sec2Metric_partial_partial]; simp [sec2P0, sec2BasePoint_apply]
  have hv1 : v sec2P0 (sec2Partial 1 sec2P0) = 1 := by
    simp only [v, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, EuclideanSpace.coe_proj, sec2Coord_sec2Partial, e4_apply,
      smul_eq_mul]
    simp [sec2P0, sec2BasePoint_apply]
  have hw1 : w sec2P0 (sec2Partial 1 sec2P0) = 1 := by
    simp only [w, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, EuclideanSpace.coe_proj, sec2Coord_sec2Partial, e4_apply,
      smul_eq_mul]
    simp [sec2P0, sec2BasePoint_apply]
  have hD11 : D sec2P0 (sec2Partial 1 sec2P0) (sec2Partial 1 sec2P0) = 0 := by
    simp [D, sec2Coord_sec2Partial]
  rw [hd, hr, hg11, hv1, hw1, hD11] at h111
  norm_num at h111

end Section2Counterexamples

/-! ### 3. Section 5 Algebraic and Table 1 Energy-Condition Counterexamples -/

section Section5Counterexamples

/-- Counterexample refuting paper eq. (21z): for `R = 2, \theta = 1, \kappa = 1`, the true
Einstein energy density `(6\theta - R)/(2\kappa²) = 2`, whereas eq. (21z) gives `-2`. -/
theorem eq_21z_refutation :
    let R : ℝ := 2; let θ : ℝ := 1; let κ : ℝ := 1
    let σTrue := (6 * θ - R) / (2 * κ ^ 2)
    let pTrue := (2 * θ - R) / (2 * κ ^ 2)
    let σClaimed := (3 * R - 10 * θ) / (2 * κ ^ 2)
    σTrue = 2 ∧ pTrue = 0 ∧ σClaimed = -2 ∧ σTrue ≠ σClaimed := by
  norm_num

/-- Counterexample refuting Remark 1 item 3 (radiation era): at `\theta = 1, \kappa = 1`,
`R = 8/3` yields `\sigma = 5/3 \ne 3 p = -1`; conversely at `R = 0`, the true formulas satisfy
`\sigma = 3 p` (`IsRadiationEra`), while eq. (21z) gives `-5 \ne 3`. -/
theorem remark1_radiation_era_counterexample :
    let θ : ℝ := 1; let κ : ℝ := 1
    let σTrue := fun R : ℝ ↦ (6 * θ - R) / (2 * κ ^ 2)
    let pTrue := fun R : ℝ ↦ (2 * θ - R) / (2 * κ ^ 2)
    let σClaimed := fun R : ℝ ↦ (3 * R - 10 * θ) / (2 * κ ^ 2)
    (σTrue (8 / 3) ≠ 3 * pTrue (8 / 3)) ∧
      (σTrue 0 = 3 * pTrue 0) ∧
      (σClaimed 0 ≠ 3 * pTrue 0) := by
  norm_num

/-- Counterexample refuting the sign of eq. (d7): at `f' = 1, \kappa = 1, \varphi = 1, \theta = 1,
f = 1, f_1 - f_3 - \theta = 2`, `p = 1/2` and the true energy density `\sigma = 3/2` satisfies eq.
(d4), whereas eq. (d7) produces `-1/2 \ne 3/2` and violates eq. (d4). -/
theorem eq_d7_counterexample :
    let df : ℝ := 1; let κ : ℝ := 1; let φ : ℝ := 1
    let f1 : ℝ := 4; let f3 : ℝ := 1; let θ : ℝ := 1; let f : ℝ := 1
    let p := df * θ / κ - f / (2 * κ)
    let σTrue := df * (f1 - f3 - θ - θ * φ) / (κ * φ) + f / (2 * κ)
    let σClaimed := -(df * (f1 - f3 - θ - θ * φ) / (κ * φ)) + f / (2 * κ)
    p = 1 / 2 ∧ σTrue = 3 / 2 ∧ σClaimed = -1 / 2 ∧
      (κ / df) * (σTrue + p) = (f1 - f3 - θ) / φ ∧
      (κ / df) * (σClaimed + p) ≠ (f1 - f3 - θ) / φ ∧ σTrue ≠ σClaimed := by
  norm_num

/-- Effective isotropic pressure `p^{(eff)}` in the Table 1 energy-condition parameterization. -/
def pEffVal (df κ θ R : ℝ) : ℝ := df * θ / κ - R * df / (2 * κ)

/-- Effective energy density `\sigma^{(eff)}` in the Table 1 energy-condition parameterization. -/
def σEffVal (df κ φ f1 f3 θ R : ℝ) : ℝ :=
  df * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * df / (2 * κ)

/-- Table 1 NEC row counterexamples (both false negative and false positive) at
`f' = 1, \kappa = 1, \varphi = 1, f_3 = 0`. -/
theorem table1_nec_counterexamples :
    (SatisfiesNECScalar (σEffVal 1 1 1 2 0 1 2) (pEffVal 1 1 1 2) ∧
      ¬ ((2 : ℝ) ≤ 2 - 0 - 1)) ∧
    (¬ SatisfiesNECScalar (σEffVal 1 1 1 0 0 1 (-2)) (pEffVal 1 1 1 (-2)) ∧
      ((-2 : ℝ) ≤ 0 - 0 - 1)) := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · change 0 ≤ σEffVal 1 1 1 2 0 1 2 + pEffVal 1 1 1 2; simp only [σEffVal, pEffVal]; norm_num
  · change ¬ (0 ≤ σEffVal 1 1 1 0 0 1 (-2) + pEffVal 1 1 1 (-2))
    simp only [σEffVal, pEffVal]; norm_num

/-- Table 1 TEC row counterexamples (both false negative and false positive) at
`f' = 1, \kappa = 1, \varphi = 1, f_3 = 0`. -/
theorem table1_tec_counterexamples :
    (SatisfiesTECScalar (σEffVal 1 1 1 1 0 1 5) (pEffVal 1 1 1 5) ∧
      ¬ ((5 : ℝ) ≤ (1 - 0 - 1 - 4 * 1 * 1) / 1)) ∧
    (¬ SatisfiesTECScalar (σEffVal 1 1 1 1 0 1 (-10)) (pEffVal 1 1 1 (-10)) ∧
      ((-10 : ℝ) ≤ (1 - 0 - 1 - 4 * 1 * 1) / 1)) := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · change 0 ≤ σEffVal 1 1 1 1 0 1 5 - 3 * pEffVal 1 1 1 5; simp only [σEffVal, pEffVal]; norm_num
  · change ¬ (0 ≤ σEffVal 1 1 1 1 0 1 (-10) - 3 * pEffVal 1 1 1 (-10))
    simp only [σEffVal, pEffVal]; norm_num

/-- Table 1 WEC row counterexamples (both false negative and false positive) at
`f' = 1, \kappa = 1, \varphi = 1, f_3 = 0`. -/
theorem table1_wec_counterexamples :
    (SatisfiesWECScalar (σEffVal 1 1 1 2 0 1 2) (pEffVal 1 1 1 2) ∧
      ¬ ((2 : ℝ) ≤ (2 - 0 - 1 - 1 * 1) / 1 ∧ (2 : ℝ) ≤ 2 - 0 - 1)) ∧
    (¬ SatisfiesWECScalar (σEffVal 1 1 1 0 0 1 (-10)) (pEffVal 1 1 1 (-10)) ∧
      ((-10 : ℝ) ≤ (0 - 0 - 1 - 1 * 1) / 1 ∧ (-10 : ℝ) ≤ 0 - 0 - 1)) := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · change 0 ≤ σEffVal 1 1 1 2 0 1 2 + pEffVal 1 1 1 2 ∧ 0 ≤ σEffVal 1 1 1 2 0 1 2
    simp only [σEffVal, pEffVal]; norm_num
  · change ¬ (0 ≤ σEffVal 1 1 1 0 0 1 (-10) + pEffVal 1 1 1 (-10) ∧
      0 ≤ σEffVal 1 1 1 0 0 1 (-10))
    simp only [σEffVal, pEffVal]; norm_num

/-- Table 1 DEC row counterexamples (both false negative and false positive) at
`f' = 1, \kappa = 1, \varphi = 1, f_3 = 0`. -/
theorem table1_dec_counterexamples :
    (SatisfiesDECScalar (σEffVal 1 1 1 2 0 1 2) (pEffVal 1 1 1 2) ∧
      ¬ ((2 - 0 : ℝ) / (1 * (1 + 2 * 1)) ≥ 0 ∧ (2 : ℝ) ≤ (2 - 0 - 1 - 1 * 1) / 1 ∧
        (2 : ℝ) ≤ 2 - 0 - 1)) ∧
    (¬ SatisfiesDECScalar (σEffVal 1 1 1 0 0 1 (-10)) (pEffVal 1 1 1 (-10)) ∧
      ((0 - 0 : ℝ) / (1 * (1 + 2 * 1)) ≥ 0 ∧ (-10 : ℝ) ≤ (0 - 0 - 1 - 1 * 1) / 1 ∧
        (-10 : ℝ) ≤ 0 - 0 - 1)) := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · change 0 ≤ σEffVal 1 1 1 2 0 1 2 - pEffVal 1 1 1 2 ∧
      0 ≤ σEffVal 1 1 1 2 0 1 2 + pEffVal 1 1 1 2 ∧ 0 ≤ σEffVal 1 1 1 2 0 1 2
    simp only [σEffVal, pEffVal]; norm_num
  · change ¬ (0 ≤ σEffVal 1 1 1 0 0 1 (-10) - pEffVal 1 1 1 (-10) ∧
      0 ≤ σEffVal 1 1 1 0 0 1 (-10) + pEffVal 1 1 1 (-10) ∧ 0 ≤ σEffVal 1 1 1 0 0 1 (-10))
    simp only [σEffVal, pEffVal]; norm_num

/-- Table 1 SEC row counterexamples (both false negative and false positive, for both
`SatisfiesSECScalar` and Table 1's `0 ≤ σ_eff ∧ 0 ≤ σ_eff + 3 p_eff`) at
`f' = 1, \kappa = 1, \varphi = 1, f_3 = 0`. -/
theorem table1_sec_counterexamples :
    (SatisfiesSECScalar (σEffVal 1 1 1 2 0 1 2) (pEffVal 1 1 1 2) ∧
      (0 ≤ σEffVal 1 1 1 2 0 1 2 ∧ 0 ≤ σEffVal 1 1 1 2 0 1 2 + 3 * pEffVal 1 1 1 2) ∧
      ¬ ((2 : ℝ) ≤ (2 - 0 - 1 - 1 * 1) / 1 ∧ (2 - 0 - 1 - 4 * 1 * 1 + 1 * 2 : ℝ) ≥ 0)) ∧
    (¬ SatisfiesSECScalar (σEffVal 1 1 1 (-2) 0 (-1) (-2)) (pEffVal 1 1 (-1) (-2)) ∧
      ¬ (0 ≤ σEffVal 1 1 1 (-2) 0 (-1) (-2) ∧
        0 ≤ σEffVal 1 1 1 (-2) 0 (-1) (-2) + 3 * pEffVal 1 1 (-1) (-2)) ∧
      ((-2 : ℝ) ≤ (-2 - 0 - (-1) - (-1) * 1) / 1 ∧
        (-2 - 0 - (-1) - 4 * (-1) * 1 + 1 * (-2) : ℝ) ≥ 0)) := by
  refine ⟨⟨?_, ?_, by norm_num⟩, ⟨?_, ?_, by norm_num⟩⟩
  · change 0 ≤ σEffVal 1 1 1 2 0 1 2 + pEffVal 1 1 1 2 ∧
      0 ≤ σEffVal 1 1 1 2 0 1 2 + 3 * pEffVal 1 1 1 2
    simp only [σEffVal, pEffVal]; norm_num
  · simp only [σEffVal, pEffVal]; norm_num
  · change ¬ (0 ≤ σEffVal 1 1 1 (-2) 0 (-1) (-2) + pEffVal 1 1 (-1) (-2) ∧
      0 ≤ σEffVal 1 1 1 (-2) 0 (-1) (-2) + 3 * pEffVal 1 1 (-1) (-2))
    simp only [σEffVal, pEffVal]; norm_num
  · simp only [σEffVal, pEffVal]; norm_num

end Section5Counterexamples

end

end Papers.arxiv_2406_16113
