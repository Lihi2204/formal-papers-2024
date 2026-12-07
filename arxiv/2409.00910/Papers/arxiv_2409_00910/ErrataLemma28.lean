module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v2), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Papers.arxiv_2409_00910.SU2Berger

import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
import Papers.arxiv_2409_00910.SU2KillingRigidity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Erratum 1: Disconnected Counterexample to Lemma 2.8

This module formalizes a concrete counterexample to Lemma 2.8 (`\label{lemma2.8}`, line 338)
of `main.tex` (`arXiv:2409.00910v2`), showing that Lemma 2.8 is
false without the omitted assumption that the Lie group $G$ is connected.

On the compact Hausdorff 3-dimensional disconnected Lie group
`G := TauCeti.SU2 × TopologicalGroup.circleOrderTwoSubgroup`, equipped with the left-invariant
product metric $\gamma$ of the unit round 3-sphere and the canonical $0$-dimensional metric on
$\{1, -1\}$, the piecewise-sign vector field $X(g, z) = \mathrm{sgn}(z)\,\sigma_3(g)$ is smooth
and Killing, hence satisfies
$q = \frac{1}{2}\mathcal{L}_X\gamma - \frac{1}{m}X^\flat\otimes X^\flat$ left-invariant for
every $m \ne 0$, yet $X$ is not left-invariant.

## Main declarations

* `Papers.arxiv_2409_00910.erratum_lemma2_8_disconnected_counterexample`: counterexample
  satisfying every hypothesis of Lemma 2.8 except connectedness, where $q$ is left-invariant for
  every $m \ne 0$ while $X$ is not left-invariant.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v2`):
* `\label{lemma2.8}` (line 338): `erratum_lemma2_8_disconnected_counterexample`.

## Formalization Notes

* `\label{lemma2.8}` omits `[ConnectedSpace G]` (and tacitly `m ≠ 0`); formalized in
  `README.md#formalization-notes`.
-/

public section

open Bundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_00910

section Erratum1Lemma28

private theorem err1_su2_compactSpace_aux :
    @CompactSpace TauCeti.SU2 inferInstance := inferInstance

private abbrev DiscH : Type := TopologicalGroup.circleOrderTwoSubgroup

private abbrev errDiscCS : ChartedSpace (EuclideanSpace ℝ (Fin 0)) DiscH :=
  TopologicalGroup.discreteChartedSpace DiscH

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup errDiscCS

private theorem errDiscLG : LieGroup (𝓡 0) ∞ DiscH :=
  (TopologicalGroup.hasSmoothRealLieStructure_iff 0 DiscH errDiscCS).mp
    (TopologicalGroup.hasSmoothRealLieStructure_discrete DiscH)

attribute [local instance] errDiscLG

private theorem err1_su2_compactSpace : CompactSpace TauCeti.SU2 := by
  have heq := Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℂ
  change @CompactSpace TauCeti.SU2
    (@instTopologicalSpaceSubtype (Matrix (Fin 2) (Fin 2) ℂ)
      (· ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℂ))
  rw [heq]
  exact err1_su2_compactSpace_aux

private theorem err1_su2_t2Space_aux :
    @T2Space TauCeti.SU2 inferInstance := inferInstance

private theorem err1_su2_t2Space : T2Space TauCeti.SU2 := by
  have heq := Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℂ
  change @T2Space TauCeti.SU2
    (@instTopologicalSpaceSubtype (Matrix (Fin 2) (Fin 2) ℂ)
      (· ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℂ))
  rw [heq]
  exact err1_su2_t2Space_aux

private theorem err1_su2_firstCountable_aux :
    @FirstCountableTopology TauCeti.SU2 inferInstance := inferInstance

private theorem err1_su2_firstCountable : FirstCountableTopology TauCeti.SU2 := by
  have heq := Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℂ
  change @FirstCountableTopology TauCeti.SU2
    (@instTopologicalSpaceSubtype (Matrix (Fin 2) (Fin 2) ℂ)
      (· ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℂ))
  rw [heq]
  exact err1_su2_firstCountable_aux

private abbrev ProdG : Type := TauCeti.SU2 × DiscH

private abbrev I_su2 : ModelWithCorners ℝ su2ModelSpace su2ModelSpace := 𝓘(ℝ, su2ModelSpace)

private abbrev I_H : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) :=
  𝓡 0

private abbrev I_G : ModelWithCorners ℝ (su2ModelSpace × EuclideanSpace ℝ (Fin 0))
    (ModelProd su2ModelSpace (EuclideanSpace ℝ (Fin 0))) :=
  I_su2.prod I_H

private theorem discZeroMetric_hmn : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp

private noncomputable def discZeroMetric :
    ContMDiffRiemannianMetric I_H ∞ (EuclideanSpace ℝ (Fin 0))
      (fun y : DiscH ↦ TangentSpace I_H y) :=
  TauCeti.leftInvariantMetric (I := I_H) (G := DiscH) (n := ∞) (m := ∞) discZeroMetric_hmn
    (0 : TangentSpace I_H (1 : DiscH) →L[ℝ] TangentSpace I_H (1 : DiscH) →L[ℝ] ℝ)
    (fun _ _ ↦ rfl)
    (fun v hv ↦ absurd (PiLp.ext (x := v) (y := 0) fun i ↦ Fin.elim0 i) hv)

private theorem discZeroMetric_inner (y : DiscH) (u v : TangentSpace I_H y) :
    discZeroMetric.inner y u v = 0 := by
  change (TauCeti.leftInvariantMetric (I := I_H) (G := DiscH) (n := ∞) (m := ∞)
    discZeroMetric_hmn (0 : TangentSpace I_H (1 : DiscH) →L[ℝ] TangentSpace I_H (1 : DiscH) →L[ℝ] ℝ)
    (fun _ _ ↦ rfl)
    (fun v hv ↦ absurd (PiLp.ext (x := v) (y := 0) fun i ↦ Fin.elim0 i) hv)).inner y u v = 0
  rw [TauCeti.leftInvariantMetric_inner]
  rfl

private noncomputable def prodRoundMetric :
    ContMDiffRiemannianMetric I_G ∞ (su2ModelSpace × EuclideanSpace ℝ (Fin 0))
      (fun p : ProdG ↦ TangentSpace I_G p) :=
  (su2ParamMetric one_ne_zero one_ne_zero).prodTangentSpace discZeroMetric

private theorem prodRoundMetric_inner (p : ProdG) (v w : TangentSpace I_G p) :
    prodRoundMetric.inner p v w =
      (su2ParamMetric one_ne_zero one_ne_zero).inner p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) p w).1 +
        discZeroMetric.inner p.2
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) p w).2 :=
  Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner
    (su2ParamMetric one_ne_zero one_ne_zero) discZeroMetric p v w

private def prodFstVec (a : TangentSpace I_G (1 : ProdG)) :
    TangentSpace I_su2 (1 : TauCeti.SU2) :=
  (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) (1 : ProdG) a).1

private theorem prod_mulInvariantVectorField_eq (a : TangentSpace I_G (1 : ProdG)) (p : ProdG) :
    mulInvariantVectorField (I := I_G) a p =
      TauCeti.Manifold.prodVectorField
        (mulInvariantVectorField (I := I_su2) (prodFstVec a))
        (0 : Π _ : DiscH, TangentSpace I_H _) p := by
  have hmul_eq : (fun q : ProdG ↦ p * q) =
      Prod.map (fun x : TauCeti.SU2 ↦ p.1 * x) (fun y : DiscH ↦ p.2 * y) := by
    ext q <;> rfl
  have hmd1 : MDifferentiableAt I_su2 I_su2 (fun x : TauCeti.SU2 ↦ p.1 * x) (1 : ProdG).1 :=
    (contMDiffAt_mul_left (n := (∞ : ℕ∞ω))).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt I_H I_H (fun y : DiscH ↦ p.2 * y) (1 : ProdG).2 :=
    (contMDiffAt_mul_left (n := (∞ : ℕ∞ω))).mdifferentiableAt (by simp)
  have hmf := TauCeti.Manifold.mfderiv_prodMap_apply hmd1 hmd2
    (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) (1 : ProdG) a)
  rw [GroupLieAlgebra.mulInvariantVectorField_apply, hmul_eq]
  have ha_id : a =
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) (1 : ProdG)).symm
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) (1 : ProdG) a) :=
    ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) (1 : ProdG)).symm_apply_apply
      a).symm
  conv_lhs => rw [ha_id]
  rw [hmf]
  refine Prod.ext ?_ (PiLp.ext fun i ↦ Fin.elim0 i)
  rw [TauCeti.Manifold.prodVectorField_fst, GroupLieAlgebra.mulInvariantVectorField_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply]
  rfl

private theorem prodRoundMetric_inner_mulInvariant (p : ProdG)
    (a b : TangentSpace I_G (1 : ProdG)) :
    prodRoundMetric.inner p (mulInvariantVectorField a p) (mulInvariantVectorField b p) =
      prodRoundMetric.inner 1 a b := by
  rw [prodRoundMetric_inner p, prodRoundMetric_inner 1]
  have hf (z : ProdG) (u : TangentSpace I_G (1 : ProdG)) :
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) z
        (mulInvariantVectorField u z)).1 =
        mulInvariantVectorField (I := I_su2) (prodFstVec u) z.1 := by
    rw [prod_mulInvariantVectorField_eq u z, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  have ha1 : (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) (1 : ProdG) a).1 =
      mulInvariantVectorField (I := I_su2) (prodFstVec a) 1 :=
    (mulInvariantVectorField_one (I := I_su2) (prodFstVec a)).symm
  have hb1 : (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) (1 : ProdG) b).1 =
      mulInvariantVectorField (I := I_su2) (prodFstVec b) 1 :=
    (mulInvariantVectorField_one (I := I_su2) (prodFstVec b)).symm
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (congrArg₂ (fun x y ↦ (su2ParamMetric one_ne_zero one_ne_zero).inner p.1 x y)
      (hf p a) (hf p b)).trans ?_
    refine (su2ParamMetric_inner_mulInvariant one_ne_zero one_ne_zero p.1 _ _).trans ?_
    refine (su2ParamMetric_inner_mulInvariant one_ne_zero one_ne_zero
      (1 : TauCeti.SU2) _ _).symm.trans ?_
    exact congrArg₂ (fun x y ↦ (su2ParamMetric one_ne_zero one_ne_zero).inner (1 : ProdG).1 x y)
      ha1.symm hb1.symm
  · exact (discZeroMetric_inner p.2 _ _).trans (discZeroMetric_inner (1 : ProdG).2 _ _).symm

private noncomputable def prodSgn : ProdG → ℝ :=
  fun p ↦ @ite _ (p.2 = 1) (Classical.propDecidable _) 1 (-1)

private noncomputable def prodXi : TangentSpace I_G (1 : ProdG) :=
  (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H) (1 : ProdG)).symm
    (su2PauliBasis 2, 0)

private noncomputable def prodCounterexampleVec : Π p : ProdG, TangentSpace I_G p :=
  fun p ↦ prodSgn p • mulInvariantVectorField prodXi p

private theorem prodFstVec_prodXi : prodFstVec prodXi = su2PauliBasis 2 := by
  dsimp only [prodFstVec, prodXi]
  rw [ContinuousLinearEquiv.apply_symm_apply]

private theorem prod_fst_smul (q : ProdG) (c : ℝ) (v : TangentSpace I_G q) :
    (c • v).1 = c • v.1 :=
  rfl

private theorem prod_constSmul_mulInvariant_eq (c : ℝ) :
    (fun q : ProdG ↦ c • mulInvariantVectorField prodXi q) =
      TauCeti.Manifold.prodVectorField
        (c • mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))
        (0 : Π _ : DiscH, TangentSpace I_H _) := by
  ext1 q
  rw [prod_mulInvariantVectorField_eq prodXi q, prodFstVec_prodXi]
  refine Prod.ext ?_ (PiLp.ext fun i ↦ Fin.elim0 i)
  rw [prod_fst_smul, TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_fst,
    Pi.smul_apply]
  rfl

private theorem prodCounterexampleVec_eqOn_fiber (p : ProdG) :
    Set.EqOn prodCounterexampleVec
      (TauCeti.Manifold.prodVectorField
        (prodSgn p • mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))
        (0 : Π _ : DiscH, TangentSpace I_H _))
      ((Prod.snd : ProdG → DiscH) ⁻¹' {p.2}) := by
  intro q hq
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hq
  have h1 : prodCounterexampleVec q = prodSgn p • mulInvariantVectorField prodXi q := by
    dsimp only [prodCounterexampleVec, prodSgn]
    rw [hq]
  exact h1.trans (congrFun (prod_constSmul_mulInvariant_eq (prodSgn p)) q)

private theorem prodCounterexampleVec_contMDiff :
    ContMDiff I_G I_G.tangent ∞ (T% prodCounterexampleVec) := by
  rw [← contMDiffOn_univ]
  intro p _
  have hzero_smooth : ContMDiff I_H I_H.tangent ∞
      (T% (0 : Π y : DiscH, TangentSpace I_H y)) :=
    Bundle.contMDiff_zeroSection (IB := I_H) (F := EuclideanSpace ℝ (Fin 0)) ℝ
      (fun y : DiscH ↦ TangentSpace I_H y)
  have hsu2_smooth : ContMDiff I_su2 I_su2.tangent ∞
      (T% (prodSgn p • mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))) :=
    (contMDiff_mulInvariantVectorField_infty (su2PauliBasis 2)).const_smul_section
  have hconst :
      ContMDiff I_G I_G.tangent ∞
        (T% (TauCeti.Manifold.prodVectorField
          (prodSgn p • mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))
          (0 : Π _ : DiscH, TangentSpace I_H _))) :=
    TauCeti.Manifold.contMDiff_prodVectorField hsu2_smooth hzero_smooth
  have hopen : IsOpen ((Prod.snd : ProdG → DiscH) ⁻¹' {p.2}) :=
    (isOpen_discrete {p.2}).preimage continuous_snd
  have hev :
      T% prodCounterexampleVec =ᶠ[𝓝 p]
        T% (TauCeti.Manifold.prodVectorField
          (prodSgn p • mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))
          (0 : Π _ : DiscH, TangentSpace I_H _)) :=
    Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q hq ↦ by
      have hq' := prodCounterexampleVec_eqOn_fiber p hq
      dsimp only [TotalSpace.mk']
      rw [hq']
  exact (hconst.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt

private theorem mlieBracket_prodCounterexampleVec (p : ProdG)
    (a : TangentSpace I_G (1 : ProdG)) :
    mlieBracket I_G prodCounterexampleVec (mulInvariantVectorField a) p =
      prodSgn p •
        mlieBracket I_G (mulInvariantVectorField prodXi) (mulInvariantVectorField a) p := by
  let U : Set ProdG := (Prod.snd : ProdG → DiscH) ⁻¹' {p.2}
  have hU_open : IsOpen U := (isOpen_discrete {p.2}).preimage continuous_snd
  have hU_nhds : U ∈ 𝓝 p := hU_open.mem_nhds rfl
  have hset : (Set.univ : Set ProdG) =ᶠ[𝓝 p] U := (Filter.eventuallyEqSet_univ.mpr hU_nhds).symm
  let V_c : Π q : ProdG, TangentSpace I_G q :=
    TauCeti.Manifold.prodVectorField
      (prodSgn p • mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))
      (0 : Π _ : DiscH, TangentSpace I_H _)
  have h1 : mlieBracket I_G prodCounterexampleVec (mulInvariantVectorField a) p =
      mlieBracketWithin I_G prodCounterexampleVec (mulInvariantVectorField a) U p := by
    rw [← mlieBracketWithin_univ]
    exact mlieBracketWithin_congr_set hset
  have h2 : mlieBracketWithin I_G prodCounterexampleVec (mulInvariantVectorField a) U p =
      mlieBracketWithin I_G V_c (mulInvariantVectorField a) U p :=
    mlieBracketWithin_congr' (prodCounterexampleVec_eqOn_fiber p) (Set.eqOn_refl _ _) rfl
  have h3 : mlieBracketWithin I_G V_c (mulInvariantVectorField a) U p =
      mlieBracket I_G V_c (mulInvariantVectorField a) p := by
    rw [← mlieBracketWithin_univ]
    exact mlieBracketWithin_congr_set hset.symm
  have hzero_smooth : ContMDiff I_H I_H.tangent ∞
      (T% (0 : Π y : DiscH, TangentSpace I_H y)) :=
    Bundle.contMDiff_zeroSection (IB := I_H) (F := EuclideanSpace ℝ (Fin 0)) ℝ
      (fun y : DiscH ↦ TangentSpace I_H y)
  have hA_eq : mulInvariantVectorField a =
      TauCeti.Manifold.prodVectorField
        (mulInvariantVectorField (I := I_su2) (prodFstVec a))
        (0 : Π _ : DiscH, TangentSpace I_H _) := funext (prod_mulInvariantVectorField_eq a)
  have hY₀_eq : mulInvariantVectorField prodXi =
      TauCeti.Manifold.prodVectorField
        (mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))
        (0 : Π _ : DiscH, TangentSpace I_H _) := by
    ext1 q; rw [prod_mulInvariantVectorField_eq prodXi q, prodFstVec_prodXi]
  have hsu2_cont : ContMDiff I_su2 I_su2.tangent ∞
      (T% (prodSgn p • mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))) :=
    (contMDiff_mulInvariantVectorField_infty (su2PauliBasis 2)).const_smul_section
  have hsu2_md : MDifferentiableAt I_su2 I_su2.tangent
      (T% (prodSgn p • mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))) p.1 :=
    hsu2_cont.mdifferentiableAt (by simp)
  have h4 : mlieBracket I_G V_c (mulInvariantVectorField a) p =
      prodSgn p •
        mlieBracket I_G (mulInvariantVectorField prodXi) (mulInvariantVectorField a) p := by
    dsimp only [V_c]
    rw [hA_eq, hY₀_eq,
      TauCeti.Manifold.mlieBracket_prodVectorField
        hsu2_md
        ((contMDiff_mulInvariantVectorField_infty (prodFstVec a)).mdifferentiableAt (by simp))
        (hzero_smooth.mdifferentiableAt (by simp))
        (hzero_smooth.mdifferentiableAt (by simp)),
      TauCeti.Manifold.mlieBracket_prodVectorField
        ((contMDiff_mulInvariantVectorField_infty (su2PauliBasis 2)).mdifferentiableAt (by simp))
        ((contMDiff_mulInvariantVectorField_infty (prodFstVec a)).mdifferentiableAt (by simp))
        (hzero_smooth.mdifferentiableAt (by simp))
        (hzero_smooth.mdifferentiableAt (by simp))]
    refine Prod.ext ?_ (PiLp.ext fun i ↦ Fin.elim0 i)
    rw [prod_fst_smul, TauCeti.Manifold.prodVectorField_fst,
      TauCeti.Manifold.prodVectorField_fst, VectorField.mlieBracket_const_smul_left
        ((contMDiff_mulInvariantVectorField_infty (su2PauliBasis 2)).mdifferentiableAt (by simp))]
    rfl
  exact h1.trans (h2.trans (h3.trans h4))

private theorem clm_inner_smul_left {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ) (v w : V) :
    B (r • v) w = r * B v w := by
  rw [map_smul]
  rfl

private theorem clm_inner_smul_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) (r : ℝ) (w : V) :
    B v (r • w) = r * B v w := by
  rw [map_smul]
  rfl

private theorem poly_lieDerivMetric_eq_neg_inner_mlieBracket
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {V Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    {c : ℝ} (hconst : ∀ z : M, g.inner z (Y z) (Z z) = c) (x : M) :
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g
     TauCeti.Manifold.lieDerivMetric I V x (Y x) (Z x)) =
    0 - (g.inner x (mlieBracket I V Y x) (Z x) +
      g.inner x (Y x) (mlieBracket I V Z x)) := by
  let instRB : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ := instRB
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  rw [TauCeti.Manifold.lieDerivMetric_eq_mvfderiv_inner hV hY hZ x]
  have hfn : (fun z : M ↦ inner ℝ (Y z) (Z z)) = fun _ ↦ c := by
    ext z
    exact (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g z (Y z) (Z z)).trans
      (hconst z)
  have hmvf : mvfderiv I (fun z : M ↦ inner ℝ (Y z) (Z z)) x (V x) = 0 := by
    rw [hfn]
    exact congrArg (fun f ↦ f (V x)) (mvfderiv_const (I := I) (x := x) (c := c))
  have hi1 := Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g x
    (mlieBracket I V Y x) (Z x)
  have hi2 := Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g x
    (Y x) (mlieBracket I V Z x)
  rw [hmvf, hi1, hi2]
  ring

private theorem poly_killing_const_inner_mlieBracket
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {V Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hkill :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField I V)
    {c : ℝ} (hconst : ∀ z : M, g.inner z (Y z) (Z z) = c) (x : M) :
    0 - (g.inner x (mlieBracket I V Y x) (Z x) +
      g.inner x (Y x) (mlieBracket I V Z x)) = 0 := by
  let instRB : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ := instRB
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  have hlie : TauCeti.Manifold.lieDerivMetric I V x (Y x) (Z x) = 0 := by
    have h0 := (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hkill).2 x
    rw [h0]; rfl
  exact (poly_lieDerivMetric_eq_neg_inner_mlieBracket g hV hY hZ hconst x).symm.trans hlie

private theorem su2_round_mvfderiv_mlieBracket_pauli2 (x : TauCeti.SU2)
    (u v : TangentSpace I_su2 (1 : TauCeti.SU2)) :
    0 - ((su2ParamMetric one_ne_zero one_ne_zero).inner x
        (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
          (mulInvariantVectorField u) x) (mulInvariantVectorField v x) +
      (su2ParamMetric one_ne_zero one_ne_zero).inner x
        (mulInvariantVectorField u x) (mlieBracket I_su2
          (mulInvariantVectorField (su2PauliBasis 2)) (mulInvariantVectorField v) x)) = 0 := by
  have hξ₀_kill :
      let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace I_su2 z) :=
        ⟨(su2ParamMetric one_ne_zero one_ne_zero).toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField I_su2 (mulInvariantVectorField (su2PauliBasis 2)) := by
    have hk_iff := su2ParamMetric_isKillingField_mulInvariant_iff
      zero_lt_one zero_lt_one (su2PauliBasis 2)
    dsimp only at hk_iff
    rw [hk_iff]
    norm_num
  have hconst (z : TauCeti.SU2) :
      (su2ParamMetric one_ne_zero one_ne_zero).inner z
        (mulInvariantVectorField u z) (mulInvariantVectorField v z) =
      (su2ParamMetric one_ne_zero one_ne_zero).inner 1 u v := by
    rw [su2ParamMetric_inner_mulInvariant, su2ParamMetric_inner_one]
  exact poly_killing_const_inner_mlieBracket (su2ParamMetric one_ne_zero one_ne_zero)
    (contMDiff_mulInvariantVectorField_infty (su2PauliBasis 2))
    (contMDiff_mulInvariantVectorField_infty u)
    (contMDiff_mulInvariantVectorField_infty v) hξ₀_kill hconst x

private theorem prodRoundMetric_inner_prodVectorField_zero (p : ProdG)
    (V₁ W₁ : Π x : TauCeti.SU2, TangentSpace I_su2 x) :
    prodRoundMetric.inner p
      (TauCeti.Manifold.prodVectorField V₁ (0 : Π _ : DiscH, TangentSpace I_H _) p)
      (TauCeti.Manifold.prodVectorField W₁ (0 : Π _ : DiscH, TangentSpace I_H _) p) =
    (su2ParamMetric one_ne_zero one_ne_zero).inner p.1 (V₁ p.1) (W₁ p.1) := by
  have h1 := congrArg Prod.fst (TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField
    V₁ (0 : Π _ : DiscH, TangentSpace I_H _) p)
  have h2 := congrArg Prod.fst (TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField
    W₁ (0 : Π _ : DiscH, TangentSpace I_H _) p)
  refine (prodRoundMetric_inner p _ _).trans ?_
  exact (congrArg₂ (· + ·)
    (congrArg₂ (fun x y ↦ (su2ParamMetric one_ne_zero one_ne_zero).inner p.1 x y) h1 h2)
    (discZeroMetric_inner p.2 _ _)).trans (add_zero _)

private theorem prodCounterexampleVec_lieDeriv_zero (p : ProdG)
    (a b : TangentSpace I_G (1 : ProdG)) :
    let _ : RiemannianBundle (fun q : ProdG ↦ TangentSpace I_G q) :=
      ⟨prodRoundMetric.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle prodRoundMetric
    TauCeti.Manifold.lieDerivMetric I_G prodCounterexampleVec p
      (mulInvariantVectorField a p) (mulInvariantVectorField b p) = 0 := by
  intro _ _
  let Y₀ : Π q : ProdG, TangentSpace I_G q := mulInvariantVectorField prodXi
  let A : Π q : ProdG, TangentSpace I_G q := mulInvariantVectorField a
  let B : Π q : ProdG, TangentSpace I_G q := mulInvariantVectorField b
  have hA_smooth : ContMDiff I_G I_G.tangent ∞ (T% A) := contMDiff_mulInvariantVectorField_infty a
  have hB_smooth : ContMDiff I_G I_G.tangent ∞ (T% B) := contMDiff_mulInvariantVectorField_infty b
  have hX_smooth : ContMDiff I_G I_G.tangent ∞ (T% prodCounterexampleVec) :=
    prodCounterexampleVec_contMDiff
  have hXA : mlieBracket I_G prodCounterexampleVec A p =
      prodSgn p • mlieBracket I_G Y₀ A p := mlieBracket_prodCounterexampleVec p a
  have hXB : mlieBracket I_G prodCounterexampleVec B p =
      prodSgn p • mlieBracket I_G Y₀ B p := mlieBracket_prodCounterexampleVec p b
  have hY₀_eq : Y₀ = TauCeti.Manifold.prodVectorField
      (mulInvariantVectorField (I := I_su2) (su2PauliBasis 2))
      (0 : Π _ : DiscH, TangentSpace I_H _) := by
    ext1 q
    have h := prod_mulInvariantVectorField_eq prodXi q
    have hfst : prodFstVec prodXi = su2PauliBasis 2 := by
      dsimp only [prodFstVec, prodXi]
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hfst] at h
    exact h
  have hA_eq : A = TauCeti.Manifold.prodVectorField
      (mulInvariantVectorField (I := I_su2) (prodFstVec a))
      (0 : Π _ : DiscH, TangentSpace I_H _) := funext (prod_mulInvariantVectorField_eq a)
  have hB_eq : B = TauCeti.Manifold.prodVectorField
      (mulInvariantVectorField (I := I_su2) (prodFstVec b))
      (0 : Π _ : DiscH, TangentSpace I_H _) := funext (prod_mulInvariantVectorField_eq b)
  have hzero_smooth : ContMDiff I_H I_H.tangent ∞
      (T% (0 : Π y : DiscH, TangentSpace I_H y)) :=
    Bundle.contMDiff_zeroSection (IB := I_H) (F := EuclideanSpace ℝ (Fin 0)) ℝ
      (fun y : DiscH ↦ TangentSpace I_H y)
  have hYA : mlieBracket I_G Y₀ A p = TauCeti.Manifold.prodVectorField
      (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
        (mulInvariantVectorField (prodFstVec a)))
      (0 : Π _ : DiscH, TangentSpace I_H _) p := by
    rw [hY₀_eq, hA_eq, TauCeti.Manifold.mlieBracket_prodVectorField
      ((contMDiff_mulInvariantVectorField_infty (su2PauliBasis 2)).mdifferentiableAt (by simp))
      ((contMDiff_mulInvariantVectorField_infty (prodFstVec a)).mdifferentiableAt (by simp))
      (hzero_smooth.mdifferentiableAt (by simp))
      (hzero_smooth.mdifferentiableAt (by simp))]
    refine Prod.ext ?_ (PiLp.ext fun i ↦ Fin.elim0 i)
    rw [TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_fst]
  have hYB : mlieBracket I_G Y₀ B p = TauCeti.Manifold.prodVectorField
      (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
        (mulInvariantVectorField (prodFstVec b)))
      (0 : Π _ : DiscH, TangentSpace I_H _) p := by
    rw [hY₀_eq, hB_eq, TauCeti.Manifold.mlieBracket_prodVectorField
      ((contMDiff_mulInvariantVectorField_infty (su2PauliBasis 2)).mdifferentiableAt (by simp))
      ((contMDiff_mulInvariantVectorField_infty (prodFstVec b)).mdifferentiableAt (by simp))
      (hzero_smooth.mdifferentiableAt (by simp))
      (hzero_smooth.mdifferentiableAt (by simp))]
    refine Prod.ext ?_ (PiLp.ext fun i ↦ Fin.elim0 i)
    rw [TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_fst]
  have hconst_in (q : ProdG) : prodRoundMetric.inner q (A q) (B q) = prodRoundMetric.inner 1 a b :=
    prodRoundMetric_inner_mulInvariant q a b
  have hsu2 := su2_round_mvfderiv_mlieBracket_pauli2 p.1 (prodFstVec a) (prodFstVec b)
  have h_in1 := prodRoundMetric_inner_prodVectorField_zero p
    (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
      (mulInvariantVectorField (prodFstVec a)))
    (mulInvariantVectorField (prodFstVec b))
  have h_in2 := prodRoundMetric_inner_prodVectorField_zero p
    (mulInvariantVectorField (prodFstVec a))
    (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
      (mulInvariantVectorField (prodFstVec b)))
  have h_t1 :
      prodRoundMetric.inner p (mlieBracket I_G prodCounterexampleVec A p) (B p) =
        prodSgn p * (su2ParamMetric one_ne_zero one_ne_zero).inner p.1
          (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
            (mulInvariantVectorField (prodFstVec a)) p.1)
          (mulInvariantVectorField (prodFstVec b) p.1) := by
    have h2 : prodRoundMetric.inner p (mlieBracket I_G prodCounterexampleVec A p) (B p) =
        prodSgn p * prodRoundMetric.inner p (mlieBracket I_G Y₀ A p) (B p) :=
      (congrArg (fun x ↦ prodRoundMetric.inner p x (B p)) hXA).trans
        (clm_inner_smul_left (prodRoundMetric.inner p) (prodSgn p) _ (B p))
    have h3 : prodRoundMetric.inner p (mlieBracket I_G Y₀ A p) (B p) =
        prodRoundMetric.inner p
          (TauCeti.Manifold.prodVectorField
            (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
              (mulInvariantVectorField (prodFstVec a)))
            (0 : Π _ : DiscH, TangentSpace I_H _) p)
          (TauCeti.Manifold.prodVectorField
            (mulInvariantVectorField (I := I_su2) (prodFstVec b))
            (0 : Π _ : DiscH, TangentSpace I_H _) p) :=
      congrArg₂ (prodRoundMetric.inner p · ·) hYA (congrFun hB_eq p)
    exact h2.trans (congrArg (prodSgn p * ·) (h3.trans h_in1))
  have h_t2 :
      prodRoundMetric.inner p (A p) (mlieBracket I_G prodCounterexampleVec B p) =
        prodSgn p * (su2ParamMetric one_ne_zero one_ne_zero).inner p.1
          (mulInvariantVectorField (prodFstVec a) p.1)
          (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
            (mulInvariantVectorField (prodFstVec b)) p.1) := by
    have h2 : prodRoundMetric.inner p (A p) (mlieBracket I_G prodCounterexampleVec B p) =
        prodSgn p * prodRoundMetric.inner p (A p) (mlieBracket I_G Y₀ B p) :=
      (congrArg (fun y ↦ prodRoundMetric.inner p (A p) y) hXB).trans
        (clm_inner_smul_right (prodRoundMetric.inner p) (A p) (prodSgn p) _)
    have h3 : prodRoundMetric.inner p (A p) (mlieBracket I_G Y₀ B p) =
        prodRoundMetric.inner p
          (TauCeti.Manifold.prodVectorField
            (mulInvariantVectorField (I := I_su2) (prodFstVec a))
            (0 : Π _ : DiscH, TangentSpace I_H _) p)
          (TauCeti.Manifold.prodVectorField
            (mlieBracket I_su2 (mulInvariantVectorField (su2PauliBasis 2))
              (mulInvariantVectorField (prodFstVec b)))
            (0 : Π _ : DiscH, TangentSpace I_H _) p) :=
      congrArg₂ (prodRoundMetric.inner p · ·) (congrFun hA_eq p) hYB
    exact h2.trans (congrArg (prodSgn p * ·) (h3.trans h_in2))
  have hpoly := poly_lieDerivMetric_eq_neg_inner_mlieBracket prodRoundMetric
    hX_smooth hA_smooth hB_smooth hconst_in p
  rw [hpoly, h_t1, h_t2]
  linear_combination prodSgn p * hsu2

private theorem prodRoundMetric_inner_mulInvariant_bundle (p : ProdG)
    (a b : TangentSpace I_G (1 : ProdG)) :
    let _ : RiemannianBundle (fun q : ProdG ↦ TangentSpace I_G q) :=
      ⟨prodRoundMetric.toRiemannianMetric⟩
    ⟪mulInvariantVectorField a p, mulInvariantVectorField b p⟫ = ⟪a, b⟫ := by
  intro _
  rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle prodRoundMetric,
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle prodRoundMetric]
  exact prodRoundMetric_inner_mulInvariant p a b

private theorem prodRoundMetric_leftInv (L p : ProdG) (v w : TangentSpace I_G p) :
    prodRoundMetric.inner (L * p) (mfderiv I_G I_G (L * ·) p v)
      (mfderiv I_G I_G (L * ·) p w) = prodRoundMetric.inner p v w := by
  let _ : RiemannianBundle (fun q : ProdG ↦ TangentSpace I_G q) :=
    ⟨prodRoundMetric.toRiemannianMetric⟩
  have h1 := TauCeti.inner_mfderiv_mul_left_of_inner_mulInvariantVectorField
    prodRoundMetric_inner_mulInvariant_bundle L p v w
  rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle prodRoundMetric,
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle prodRoundMetric] at h1
  exact h1

private theorem prodCounterexampleVec_isKilling :
    let _ : RiemannianBundle (fun q : ProdG ↦ TangentSpace I_G q) :=
      ⟨prodRoundMetric.toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField I_G prodCounterexampleVec := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle prodRoundMetric
  rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero]
  refine ⟨prodCounterexampleVec_contMDiff, fun p ↦ ?_⟩
  ext u v
  obtain ⟨a, ha⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨b, hb⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  rw [← ha, ← hb]
  exact prodCounterexampleVec_lieDeriv_zero p a b

private theorem poly_q_leftInv_of_lieDeriv_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (X : Π x : M, TangentSpace I x) (m : ℝ)
    {p q₁ : M} {v₁ v₂ : TangentSpace I p} {a b : TangentSpace I q₁}
    (hlp :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       have _ := Bundle.instIsContMDiffRiemannianBundle g
       TauCeti.Manifold.lieDerivMetric I X p v₁ v₂) = 0)
    (hl1 :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       have _ := Bundle.instIsContMDiffRiemannianBundle g
       TauCeti.Manifold.lieDerivMetric I X q₁ a b) = 0)
    {s c₁ c₂ : ℝ} (hs : s * s = 1)
    (hp1 : g.inner p (X p) v₁ = s * c₁) (hp2 : g.inner p (X p) v₂ = s * c₂)
    (hq1 : g.inner q₁ (X q₁) a = c₁) (hq2 : g.inner q₁ (X q₁) b = c₂) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g
     (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I X p v₁ v₂ -
       (1 / m : ℝ) * (⟪X p, v₁⟫ * ⟪X p, v₂⟫) =
     (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I X q₁ a b -
       (1 / m : ℝ) * (⟪X q₁, a⟫ * ⟪X q₁, b⟫)) := by
  intro _ _
  dsimp only at hlp hl1
  have hi_p1 := (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g p (X p) v₁).trans hp1
  have hi_p2 := (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g p (X p) v₂).trans hp2
  have hi_q1 := (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g q₁ (X q₁) a).trans hq1
  have hi_q2 := (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g q₁ (X q₁) b).trans hq2
  rw [hlp, hl1, hi_p1, hi_p2, hi_q1, hi_q2]
  linear_combination -(1 / m) * (c₁ * c₂) * hs

private theorem prodCounterexampleVec_one :
    prodCounterexampleVec (1 : ProdG) = prodXi := by
  have hsgn1 : prodSgn 1 = 1 := by simp [prodSgn]
  change prodSgn 1 • mulInvariantVectorField prodXi 1 = prodXi
  rw [hsgn1, one_smul]
  exact mulInvariantVectorField_one prodXi

private theorem prodCounterexampleVec_q_leftInv (m : ℝ) (_hm : m ≠ 0) (p : ProdG)
    (a b : TangentSpace I_G (1 : ProdG)) :
    let _ : RiemannianBundle (fun q : ProdG ↦ TangentSpace I_G q) :=
      ⟨prodRoundMetric.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle prodRoundMetric
    (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I_G prodCounterexampleVec p
        (mulInvariantVectorField a p) (mulInvariantVectorField b p) -
      (1 / m : ℝ) * (⟪prodCounterexampleVec p, mulInvariantVectorField a p⟫ *
        ⟪prodCounterexampleVec p, mulInvariantVectorField b p⟫) =
    (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I_G prodCounterexampleVec 1 a b -
      (1 / m : ℝ) * (⟪prodCounterexampleVec 1, a⟫ * ⟪prodCounterexampleVec 1, b⟫) := by
  have hlie_p := prodCounterexampleVec_lieDeriv_zero p a b
  have hlie_1 :
      (let _ : RiemannianBundle (fun q : ProdG ↦ TangentSpace I_G q) :=
         ⟨prodRoundMetric.toRiemannianMetric⟩
       have _ := Bundle.instIsContMDiffRiemannianBundle prodRoundMetric
       TauCeti.Manifold.lieDerivMetric I_G prodCounterexampleVec 1 a b) = 0 := by
    let _ : RiemannianBundle (fun q : ProdG ↦ TangentSpace I_G q) :=
      ⟨prodRoundMetric.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle prodRoundMetric
    have h0 := prodCounterexampleVec_lieDeriv_zero 1 a b
    have hcongr := congrArg₂
      (fun u v ↦ TauCeti.Manifold.lieDerivMetric I_G prodCounterexampleVec 1 u v)
      (mulInvariantVectorField_one (I := I_G) a) (mulInvariantVectorField_one (I := I_G) b)
    exact hcongr.symm.trans h0
  have hsgn_sq : prodSgn p * prodSgn p = 1 := by
    dsimp only [prodSgn]; split_ifs <;> norm_num
  have hin_p (c : TangentSpace I_G (1 : ProdG)) :
      prodRoundMetric.inner p (prodCounterexampleVec p) (mulInvariantVectorField c p) =
        prodSgn p * prodRoundMetric.inner 1 prodXi c :=
    (clm_inner_smul_left (prodRoundMetric.inner p) (prodSgn p)
      (mulInvariantVectorField prodXi p) (mulInvariantVectorField c p)).trans
      (congrArg (prodSgn p * ·) (prodRoundMetric_inner_mulInvariant p prodXi c))
  have hin_1 (c : TangentSpace I_G (1 : ProdG)) :
      prodRoundMetric.inner 1 (prodCounterexampleVec 1) c = prodRoundMetric.inner 1 prodXi c :=
    congrArg (fun x ↦ prodRoundMetric.inner 1 x c) prodCounterexampleVec_one
  exact poly_q_leftInv_of_lieDeriv_zero prodRoundMetric prodCounterexampleVec m hlie_p hlie_1
    hsgn_sq (hin_p a) (hin_p b) (hin_1 a) (hin_1 b)

private theorem prodCounterexampleVec_not_leftInv :
    ¬∀ p : ProdG,
      prodCounterexampleVec p = mulInvariantVectorField (prodCounterexampleVec 1) p := by
  intro hlinv
  let z₀ : DiscH := ⟨-1, Or.inr rfl⟩
  have hz₀_ne : z₀ ≠ (1 : DiscH) := by
    intro h
    have hval : (-1 : Circle) = 1 := congrArg Subtype.val h
    have hℂ : (-1 : ℂ) = 1 := congrArg Subtype.val hval
    norm_num at hℂ
  have hsgn1 : prodSgn 1 = 1 := by simp [prodSgn]
  have hsgnz : prodSgn ((1 : TauCeti.SU2), z₀) = -1 := by simp [prodSgn, hz₀_ne]
  have hpt := hlinv ((1 : TauCeti.SU2), z₀)
  change prodSgn ((1 : TauCeti.SU2), z₀) •
      mulInvariantVectorField prodXi ((1 : TauCeti.SU2), z₀) =
    mulInvariantVectorField (prodSgn 1 • mulInvariantVectorField prodXi 1)
      ((1 : TauCeti.SU2), z₀) at hpt
  rw [hsgnz, hsgn1, one_smul, mulInvariantVectorField_one] at hpt
  have hneg : -(mulInvariantVectorField prodXi ((1 : TauCeti.SU2), z₀)) =
      mulInvariantVectorField prodXi ((1 : TauCeti.SU2), z₀) := by
    simpa only [neg_one_smul] using hpt
  have h2 : (2 : ℝ) • mulInvariantVectorField prodXi ((1 : TauCeti.SU2), z₀) = 0 := by
    have hadd := congrArg (· + mulInvariantVectorField prodXi ((1 : TauCeti.SU2), z₀)) hneg
    rw [neg_add_cancel, ← two_smul ℝ] at hadd
    exact hadd.symm
  have h0 : mulInvariantVectorField prodXi ((1 : TauCeti.SU2), z₀) = 0 :=
    (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h_eq := prod_mulInvariantVectorField_eq prodXi ((1 : TauCeti.SU2), z₀)
  rw [h0] at h_eq
  have hfst : prodFstVec prodXi = su2PauliBasis 2 := by
    dsimp only [prodFstVec, prodXi]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hfst] at h_eq
  have h1 : (0 : TangentSpace I_su2 (1 : TauCeti.SU2)) =
      mulInvariantVectorField (I := I_su2) (su2PauliBasis 2) (1 : TauCeti.SU2) := by
    have h := congrArg (fun v ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (I := I_su2) (J := I_H)
      ((1 : TauCeti.SU2), z₀) v).1) h_eq
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField] at h
    exact h
  rw [mulInvariantVectorField_one] at h1
  exact (su2PauliBasis.ne_zero 2) h1.symm

/-- **Erratum 1 (`\label{lemma2.8}`, line 338)**: Lemma 2.8 omits connectedness of $G$. On the
compact 3-dimensional disconnected Lie group `G = TauCeti.SU2 × circleOrderTwoSubgroup`, equipping
$G$ with the product left-invariant metric of the round unit 3-sphere and the canonical discrete
metric, the piecewise-sign vector field $X(g, \epsilon) = \epsilon\,\sigma_3(g)$ is smooth and
Killing, hence satisfies $q = \frac{1}{2}\mathcal{L}_X\gamma - \frac{1}{m}X^\flat \otimes X^\flat$
left-invariant for every $m \ne 0$, yet $X$ is not left-invariant. -/
theorem erratum_lemma2_8_disconnected_counterexample :
    let H := TopologicalGroup.circleOrderTwoSubgroup
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) H :=
      TopologicalGroup.discreteChartedSpace H
    let _ : LieGroup (𝓡 0) ∞ H := TopologicalGroup.hasSmoothRealLieStructure_discrete H
    let G := TauCeti.SU2 × H
    let I_G := 𝓘(ℝ, su2ModelSpace).prod (𝓡 0)
    ∃ (g : ContMDiffRiemannianMetric I_G ∞ (su2ModelSpace × EuclideanSpace ℝ (Fin 0))
          (fun p : G ↦ TangentSpace I_G p))
        (X : Π p : G, TangentSpace I_G p),
      let _ : RiemannianBundle (fun p : G ↦ TangentSpace I_G p) := ⟨g.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g
      CompactSpace G ∧ T2Space G ∧ FirstCountableTopology G ∧ LieGroup I_G ∞ G ∧
        BoundarylessManifold I_G G ∧
        ¬ConnectedSpace G ∧
        Module.finrank ℝ (TangentSpace I_G (1 : G)) = 3 ∧
        (∀ (L p : G) (v w : TangentSpace I_G p),
          g.inner (L * p) (mfderiv I_G I_G (L * ·) p v) (mfderiv I_G I_G (L * ·) p w) =
            g.inner p v w) ∧
        (∀ (p : G) (a b : TangentSpace I_G (1 : G)),
          ⟪mulInvariantVectorField a p, mulInvariantVectorField b p⟫ = ⟪a, b⟫) ∧
        ContMDiff I_G I_G.tangent ∞ (T% X) ∧
        TauCeti.Manifold.IsKillingField I_G X ∧
        (∀ (m : ℝ) (_hm : m ≠ 0) (p : G) (a b : TangentSpace I_G (1 : G)),
          (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I_G X p
              (mulInvariantVectorField a p) (mulInvariantVectorField b p) -
            (1 / m : ℝ) * (⟪X p, mulInvariantVectorField a p⟫ *
              ⟪X p, mulInvariantVectorField b p⟫) =
          (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I_G X 1 a b -
            (1 / m : ℝ) * (⟪X 1, a⟫ * ⟪X 1, b⟫)) ∧
        (¬∀ p : G, X p = mulInvariantVectorField (X 1) p) := by
  dsimp only
  have _ : CompactSpace TauCeti.SU2 := err1_su2_compactSpace
  have _ : T2Space TauCeti.SU2 := err1_su2_t2Space
  have _ : FirstCountableTopology TauCeti.SU2 := err1_su2_firstCountable
  let z₀ : DiscH := ⟨-1, Or.inr rfl⟩
  have hz₀_ne : z₀ ≠ (1 : DiscH) := by
    intro h
    have hval : (-1 : Circle) = 1 := congrArg Subtype.val h
    have hℂ : (-1 : ℂ) = 1 := congrArg Subtype.val hval
    norm_num at hℂ
  refine ⟨prodRoundMetric, prodCounterexampleVec, ?_⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, prodRoundMetric_leftInv, prodRoundMetric_inner_mulInvariant_bundle,
    prodCounterexampleVec_contMDiff, prodCounterexampleVec_isKilling,
    prodCounterexampleVec_q_leftInv, prodCounterexampleVec_not_leftInv⟩
  · intro hconn
    let S : Set ProdG := (Prod.snd : ProdG → DiscH) ⁻¹' {1}
    have hS_clopen : IsClopen S :=
      ⟨(isClosed_discrete {1}).preimage continuous_snd,
        (isOpen_discrete {1}).preimage continuous_snd⟩
    have hS_univ : S = Set.univ := IsClopen.eq_univ hS_clopen ⟨1, rfl⟩
    have hmem : ((1 : TauCeti.SU2), z₀) ∈ S := hS_univ ▸ Set.mem_univ _
    exact hz₀_ne hmem
  · have heq : (su2ModelSpace × EuclideanSpace ℝ (Fin 0)) ≃ₗ[ℝ] su2ModelSpace :=
      { toFun := Prod.fst
        invFun := fun x ↦ (x, 0)
        left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (PiLp.ext fun j ↦ Fin.elim0 j)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact heq.finrank_eq.trans su2_finrank

end Erratum1Lemma28

end Papers.arxiv_2409_00910
