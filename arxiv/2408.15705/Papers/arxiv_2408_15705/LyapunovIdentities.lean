module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.LyapunovFunctional

import all Papers.arxiv_2408_15705.InhomogeneousKato
import all Papers.arxiv_2408_15705.InhomogeneousLinear
import all Papers.arxiv_2408_15705.InhomogeneousWellPosedness
import all Papers.arxiv_2408_15705.LinearEstimates
import all Papers.arxiv_2408_15705.LinearOperator
import all Papers.arxiv_2408_15705.LinearSemigroup
import all Papers.arxiv_2408_15705.LyapunovFunctional
import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Classical and Inhomogeneous Lyapunov Energy Identities

This module establishes the time-derivative identities for `lyapunovV1`, `lyapunovV2`, and
`exp (lam * t) * lyapunovFunctional` along classical inhomogeneous solutions of the delayed
Hirota–Satsuma system (`arXiv:2408.15705v1`, Section 3.1, `main.tex:550–582`), and extends both the
`V₁` Morawetz identity and the exponentially weighted Lyapunov inequality to all mild data
`(U₀, f) ∈ H × L¹(0, T; X₀)` by dense-range continuity:

1. **Inhomogeneous `V₁` Morawetz identity**: `lyapunovV1_inhomStateTraj_sub_eq` on `[0, T]`.
2. **Exponentially weighted inhomogeneous Lyapunov inequality**:
   `exp_mul_lyapunovFunctional_inhomStateTraj_sub_le` on `[s, t] ⊆ [0, T]`.

## Main declarations

* `Papers.«arxiv-2408.15705».lyapunovV1_inhomStateTraj_sub_eq`: inhomogeneous Morawetz identity
  for `lyapunovV1`.
* `Papers.«arxiv-2408.15705».exp_mul_lyapunovFunctional_inhomStateTraj_sub_le`: exponentially
  weighted inhomogeneous Lyapunov inequality on `[s, t] ⊆ [0, T]`.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v1`):
  * Section 3.1, Lyapunov derivative calculations (`main.tex:550–582`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti TauCeti.Semigroups TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2408_15705

section InhomogeneousLyapunov

variable {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

private lemma two_mul_setIntegral_one_sub_mul_value_mul_gradient
    (z : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    2 * ∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * W1p.value z ρ * W1p.gradient z ρ =
      ‖W1p.value z‖ ^ 2 -
        (W1p.intervalRepresentativeL zero_lt_one z ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2 := by
  let w : ℝ → ℝ := fun ρ ↦
    W1p.intervalRepresentativeL zero_lt_one z (Set.projIcc 0 1 zero_le_one ρ)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 1 :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one z
  have hw_der : ∀ᵐ ρ, ρ ∈ uIoc (0 : ℝ) 1 → HasDerivAt w (W1p.gradient z ρ) ρ :=
    W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one z
  let φ : ℝ → ℝ := fun ρ ↦ (1 - ρ) * w ρ ^ 2
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 := by
    let ψ : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * p.2 ^ 2
    have hψ : ContDiff ℝ 1 ψ := by dsimp only [ψ]; fun_prop
    have hid_ac : AbsolutelyContinuousOnInterval (fun ρ : ℝ ↦ ρ) 0 1 :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    exact (AbsolutelyContinuousOnInterval.comp_of_contDiffAt (hid_ac.prodMk hw_ac)
      fun _ _ ↦ hψ.contDiffAt)
  have hφ_der : ∀ᵐ ρ, ρ ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt φ (-(w ρ ^ 2) + (1 - ρ) * (2 * w ρ * W1p.gradient z ρ)) ρ := by
    filter_upwards [hw_der] with ρ hρ hmem
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s ↦ w s ^ 2) (2 * w ρ * W1p.gradient z ρ) ρ := by
      convert (hρ hmem).pow 2 using 1; simp
    convert h1.mul h2 using 1; ring
  have hftc := hφ_ac.integral_eq_sub_of_ae_hasDerivAt hφ_der
  have hw0 : w 0 = W1p.intervalRepresentativeL zero_lt_one z ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
    dsimp only [w]; rw [Set.projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
  have hφ_bd : φ 1 - φ 0 =
      -(W1p.intervalRepresentativeL zero_lt_one z ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2 := by
    dsimp only [φ]; rw [hw0]; ring
  rw [hφ_bd] at hftc
  have hw_cont : Continuous w :=
    (W1p.intervalRepresentativeL zero_lt_one z).continuous.comp continuous_projIcc
  have hint1 : IntervalIntegrable (fun ρ ↦ -(w ρ ^ 2)) volume 0 1 :=
    (hw_cont.pow 2).neg.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun ρ ↦ (1 - ρ) * (2 * w ρ * W1p.gradient z ρ)) volume 0 1 := by
    have : IsFiniteMeasure (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      ⟨by simp⟩
    have hg : IntervalIntegrable (W1p.gradient z) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        ((Lp.memLp (W1p.gradient z)).integrable (by simp))
    have hc : Continuous (fun ρ ↦ (1 - ρ) * (2 * w ρ)) := by fun_prop
    exact (hg.continuousOn_mul hc.continuousOn).congr fun ρ _ ↦ by ring
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hL : 2 * ∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * W1p.value z ρ * W1p.gradient z ρ =
      ∫ ρ in (0 : ℝ)..1, (1 - ρ) * (2 * w ρ * W1p.gradient z ρ) := by
    rw [← MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one z] with ρ hρ
    rw [hρ]; dsimp only [w]; ring
  have hR : ∫ ρ in (0 : ℝ)..1, -(w ρ ^ 2) = -‖W1p.value z‖ ^ 2 := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← setIntegral_sq_eq_norm_sq]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one z] with ρ hρ
    rw [hρ]
  rw [← hL, hR] at hftc
  linarith

private lemma hasDerivAt_lyapunovV1_classicalInhomCurve
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 < t) :
    let U := classicalInhomCurve hcond U₀ f
    HasDerivAt (fun s ↦ lyapunovV1 L (U s))
      (-(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U₀ f t‖ ^ 2 -
          (3 / 2 : ℝ) * ‖classicalInhomGradV hcond U₀ f t‖ ^ 2 +
        (L / 2 : ℝ) *
          (α * classicalInhomUxL hcond U₀ f t + β * classicalInhomZ1 hcond U₀ f t) ^ 2 +
        (affineWeightBilinear L L (-1) (U t).u (SpatialPairL2.fst (f.toFun t)) +
          affineWeightBilinear L 0 1 (U t).v (SpatialPairL2.snd (f.toFun t)))) t := by
  have hL : 0 < L := Fact.out
  let U := classicalInhomCurve hcond U₀ f
  let Bu := affineWeightBilinear L L (-1)
  let Bv := affineWeightBilinear L 0 1
  have hUt := classicalInhomCurve_mem_domain hcond U₀ f ht.le
  have hderU := hasDerivAt_classicalInhomCurve hcond U₀ f ht
  have hBu_symm : ∀ g₁ g₂ : SpatialL2 L, Bu g₁ g₂ = Bu g₂ g₁ :=
    affineWeightBilinear_symm L L (-1)
  have hBv_symm : ∀ g₁ g₂ : SpatialL2 L, Bv g₁ g₂ = Bv g₂ g₁ :=
    affineWeightBilinear_symm L 0 1
  have hdu := hasDerivAt_half_weighted_sq Bu hBu_symm
    (HirotaSatsumaState.uCLM.hasFDerivAt.comp_hasDerivAt t hderU)
  have hdv := hasDerivAt_half_weighted_sq Bv hBv_symm
    (HirotaSatsumaState.vCLM.hasFDerivAt.comp_hasDerivAt t hderU)
  have hsum := hdu.add hdv
  convert hsum using 1
  · funext s
    have hV1 : lyapunovV1 L (U s) =
        (1 / 2 : ℝ) * (affineWeightBilinear L L (-1) (U s).u (U s).u +
          affineWeightBilinear L 0 1 (U s).v (U s).v) := rfl
    rw [hV1]
    simp only [Pi.add_apply, Function.comp_def, HirotaSatsumaState.uCLM_apply,
      HirotaSatsumaState.vCLM_apply]
    dsimp only [Bu, Bv]; ring
  dsimp only [Function.comp_def]
  rw [map_add HirotaSatsumaState.uCLM, map_add HirotaSatsumaState.vCLM,
    HirotaSatsumaState.uCLM_apply, HirotaSatsumaState.uCLM_apply,
    HirotaSatsumaState.uCLM_apply, HirotaSatsumaState.vCLM_apply,
    HirotaSatsumaState.vCLM_apply, HirotaSatsumaState.vCLM_apply,
    hsGenerator_u, hsGenerator_v, HirotaSatsumaState.u_ofSpatialPairCLM,
    HirotaSatsumaState.v_ofSpatialPairCLM]
  have hbu_lin : Bu (U t).u ((1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU hUt)) =
      -(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U₀ f t‖ ^ 2 := by
    rw [show Bu = affineWeightBilinear L L (-1) from rfl, affineWeightBilinear_apply]
    have hcongr : ∫ x in Ioo 0 L, (L + -1 * x) * (U t).u x *
        ((1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU hUt)) x =
        (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          (L + -1 * x) * Wkp.value 3 (hsLiftU hUt) x * thirdDerivLpL 0 L (hsLiftU hUt) x := by
      rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (thirdDerivLpL 0 L (hsLiftU hUt))] with x hx
      rw [← value_hsLiftU hUt, hx, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0 hL L (-1)
      (firstOrder_hsLiftU_mem_w1p0 hUt), derivRep_hsLiftU_left hUt, setIntegral_sq_eq_norm_sq]
    dsimp only [classicalInhomGradU]
    rw [classicalInhomLiftU_of_nonneg hcond U₀ f ht.le]; ring
  have hbv_lin : Bv (U t).v (-(thirdDerivLpL 0 L (hsLiftV hUt))) =
      -(3 / 2 : ℝ) * ‖classicalInhomGradV hcond U₀ f t‖ ^ 2 +
        (L / 2 : ℝ) *
          (α * classicalInhomUxL hcond U₀ f t + β * classicalInhomZ1 hcond U₀ f t) ^ 2 := by
    rw [show Bv = affineWeightBilinear L 0 1 from rfl, affineWeightBilinear_apply]
    have hcongr : ∫ x in Ioo 0 L, (0 + 1 * x) * (U t).v x *
        (-(thirdDerivLpL 0 L (hsLiftV hUt))) x =
        -∫ x in Ioo 0 L,
          (0 + 1 * x) * Wkp.value 3 (hsLiftV hUt) x * thirdDerivLpL 0 L (hsLiftV hUt) x := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (thirdDerivLpL 0 L (hsLiftV hUt))] with x hx
      rw [← value_hsLiftV hUt, hx, Pi.neg_apply]; ring
    rw [hcongr, setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0 hL 0 1
      (firstOrder_hsLiftV_mem_w1p0 hUt), derivRep_hsLiftV_right hUt, setIntegral_sq_eq_norm_sq]
    dsimp only [classicalInhomGradV]
    rw [classicalInhomUxL_def, classicalInhomZ1_def,
      classicalInhomLiftU_of_nonneg hcond U₀ f ht.le,
      classicalInhomLiftV_of_nonneg hcond U₀ f ht.le,
      classicalInhomLiftZ_of_nonneg hcond U₀ f ht.le]; ring
  rw [map_add (Bu (U t).u), map_add (Bv (U t).v), hbu_lin, hbv_lin]; ring

private lemma hasDerivAt_lyapunovV2_classicalInhomCurve
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 < t) :
    let U := classicalInhomCurve hcond U₀ f
    HasDerivAt (fun s ↦ lyapunovV2 β h (U s))
      (-(β / 2 : ℝ) * ‖(U t).z‖ ^ 2 + (β / 2 : ℝ) * (classicalInhomUxL hcond U₀ f t) ^ 2) t := by
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  let U := classicalInhomCurve hcond U₀ f
  have hUt := classicalInhomCurve_mem_domain hcond U₀ f ht.le
  have hderZ := HirotaSatsumaState.zCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_classicalInhomCurve hcond U₀ f ht)
  have hbase :=
    (hasDerivAt_half_weighted_sq delayWeightBilinear delayWeightBilinear_symm hderZ).const_mul
      (β * h)
  convert hbase using 1
  · funext s
    have hV2 : lyapunovV2 β h (U s) = (β * h / 2 : ℝ) * delayWeightBilinear (U s).z (U s).z :=
      rfl
    rw [hV2]
    simp only [Function.comp_def, HirotaSatsumaState.zCLM_apply]; ring
  dsimp only [Function.comp_def]
  rw [map_add HirotaSatsumaState.zCLM, HirotaSatsumaState.zCLM_apply,
    HirotaSatsumaState.zCLM_apply, HirotaSatsumaState.zCLM_apply, hsGenerator_z,
    HirotaSatsumaState.z_ofSpatialPairCLM, add_zero, delayWeightBilinear_apply]
  have hcongr : ∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * (U t).z ρ *
      ((-(1 / h)) • W1p.gradient (hsLiftZ hUt)) ρ =
      -(1 / h) * ∫ ρ in Ioo (0 : ℝ) 1,
        (1 - ρ) * W1p.value (hsLiftZ hUt) ρ * W1p.gradient (hsLiftZ hUt) ρ := by
    rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (-(1 / h)) (W1p.gradient (hsLiftZ hUt))] with ρ hρ
    rw [← value_hsLiftZ hUt, hρ, Pi.smul_apply, smul_eq_mul]; ring
  have hibp := two_mul_setIntegral_one_sub_mul_value_mul_gradient (hsLiftZ hUt)
  rw [intervalRepresentativeL_hsLiftZ_left hUt, value_hsLiftZ hUt] at hibp
  have hhalf : ∫ ρ in Ioo (0 : ℝ) 1,
      (1 - ρ) * W1p.value (hsLiftZ hUt) ρ * W1p.gradient (hsLiftZ hUt) ρ =
      (1 / 2 : ℝ) * (‖(U t).z‖ ^ 2 -
        (derivRepH3L (Fact.out : 0 < L) (hsLiftU hUt)
          ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2) := by
    rw [value_hsLiftZ hUt]; linarith
  rw [hcongr, hhalf, classicalInhomUxL_def, classicalInhomLiftU_of_nonneg hcond U₀ f ht.le]
  field_simp [hh0]; ring

private lemma fst_classicalInhomKato_spatialDeriv_ae (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (cf : ClassicalForcing L α β h) :
    ((SpatialPairL2.fstCLM L).compLpL 2 (volume.restrict (Ioo 0 T))
        (classicalInhomKato hcond T U₀ cf).spatialDeriv : ℝ → SpatialL2 L) =ᵐ[
      volume.restrict (Ioo 0 T)]
      fun r ↦ classicalInhomGradU hcond U₀ cf r := by
  let sob := (memLp_classicalInhomSobolevFun hcond T U₀ cf).toLp _
  have hsd : (classicalInhomKato hcond T U₀ cf).spatialDeriv =
      bochnerSpatialGradCLM L T sob := KatoSpace.spatialDeriv_mkOfAeEq _ _ _
  have hsf : ∀ r, classicalInhomSobolevFun hcond U₀ cf r =
      SpatialH1Pair.mkPair (Wkp.firstOrder 2 (classicalInhomLiftU hcond U₀ cf r))
        (Wkp.firstOrder 2 (classicalInhomLiftV hcond U₀ cf r)) := fun _ ↦ rfl
  filter_upwards [(SpatialPairL2.fstCLM L).coeFn_compLpL
      (classicalInhomKato hcond T U₀ cf).spatialDeriv,
    bochnerSpatialGradCLM_apply_ae L T sob,
    (memLp_classicalInhomSobolevFun hcond T U₀ cf).coeFn_toLp] with r h1 h2 h3
  rw [h1, hsd, h2, h3, hsf, spatialH1PairGradCLM_apply, SpatialPairL2.fstCLM_apply,
    SpatialPairL2.fst_mkPair, SpatialH1Pair.fst_mkPair]
  rfl

private lemma snd_classicalInhomKato_spatialDeriv_ae (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (cf : ClassicalForcing L α β h) :
    ((SpatialPairL2.sndCLM L).compLpL 2 (volume.restrict (Ioo 0 T))
        (classicalInhomKato hcond T U₀ cf).spatialDeriv : ℝ → SpatialL2 L) =ᵐ[
      volume.restrict (Ioo 0 T)]
      fun r ↦ classicalInhomGradV hcond U₀ cf r := by
  let sob := (memLp_classicalInhomSobolevFun hcond T U₀ cf).toLp _
  have hsd : (classicalInhomKato hcond T U₀ cf).spatialDeriv =
      bochnerSpatialGradCLM L T sob := KatoSpace.spatialDeriv_mkOfAeEq _ _ _
  have hsf : ∀ r, classicalInhomSobolevFun hcond U₀ cf r =
      SpatialH1Pair.mkPair (Wkp.firstOrder 2 (classicalInhomLiftU hcond U₀ cf r))
        (Wkp.firstOrder 2 (classicalInhomLiftV hcond U₀ cf r)) := fun _ ↦ rfl
  filter_upwards [(SpatialPairL2.sndCLM L).coeFn_compLpL
      (classicalInhomKato hcond T U₀ cf).spatialDeriv,
    bochnerSpatialGradCLM_apply_ae L T sob,
    (memLp_classicalInhomSobolevFun hcond T U₀ cf).coeFn_toLp] with r h1 h2 h3
  rw [h1, hsd, h2, h3, hsf, spatialH1PairGradCLM_apply, SpatialPairL2.sndCLM_apply,
    SpatialPairL2.snd_mkPair, SpatialH1Pair.snd_mkPair]
  rfl

private lemma continuousOn_lyapunovForcing_terms (U₀ : hsGeneratorDomain L α β h)
    (cf : ClassicalForcing L α β h) :
    ContinuousOn (fun r ↦
        affineWeightBilinear L L (-1) (classicalInhomCurve hcond U₀ cf r).u
            (SpatialPairL2.fst (cf.toFun r)) +
          affineWeightBilinear L 0 1 (classicalInhomCurve hcond U₀ cf r).v
            (SpatialPairL2.snd (cf.toFun r))) (Ici 0) := by
  have hU := continuousOn_classicalInhomCurve hcond U₀ cf
  have hu := HirotaSatsumaState.uCLM.continuous.comp_continuousOn hU
  have hv := HirotaSatsumaState.vCLM.continuous.comp_continuousOn hU
  have hf1 := (SpatialPairL2.fstCLM L).continuous.comp_continuousOn
    (cf.continuous_toFun.continuousOn (s := Ici 0))
  have hf2 := (SpatialPairL2.sndCLM L).continuous.comp_continuousOn
    (cf.continuous_toFun.continuousOn (s := Ici 0))
  have hu' : ContinuousOn
      (fun r ↦ affineWeightBilinear L L (-1) (classicalInhomCurve hcond U₀ cf r).u
        (SpatialPairL2.fst (cf.toFun r))) (Ici 0) :=
    ((affineWeightBilinear L L (-1)).isBoundedBilinearMap.continuous.comp_continuousOn
      (hu.prodMk hf1)).congr fun _ _ ↦ by
        simp only [Function.comp_apply, HirotaSatsumaState.uCLM_apply, SpatialPairL2.fstCLM_apply]
  have hv' : ContinuousOn
      (fun r ↦ affineWeightBilinear L 0 1 (classicalInhomCurve hcond U₀ cf r).v
        (SpatialPairL2.snd (cf.toFun r))) (Ici 0) :=
    ((affineWeightBilinear L 0 1).isBoundedBilinearMap.continuous.comp_continuousOn
      (hv.prodMk hf2)).congr fun _ _ ↦ by
        simp only [Function.comp_apply, HirotaSatsumaState.vCLM_apply, SpatialPairL2.sndCLM_apply]
  exact hu'.add hv'

/-- Inhomogeneous `V₁` Morawetz identity on `[0, T]` for all `(U₀, f) ∈ H × L¹(0, T; X₀)`:
`V₁(U(T)) - V₁(U₀) + (3/4) ‖u_x‖_{L²}² + (3/2) ‖v_x‖_{L²}² = (L/2) ∫₀ᵀ (α u_x(r,L) + β z(r,1))² dr`
`+ ∫₀ᵀ (Bu(u(r), f₁(r)) + Bv(v(r), f₂(r))) dr`. -/
theorem lyapunovV1_inhomStateTraj_sub_eq
    (T : ℝ) [Fact (0 < T)] (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :
    let U := inhomStateTrajCLM L α β h hcond T (U₀, f)
    let w := inhomKatoCLM L α β h hcond T (U₀, f)
    lyapunovV1 L (U ⟨T, right_mem_Icc.2 (Fact.out : 0 < T).le⟩) - lyapunovV1 L U₀ +
        (3 / 4 : ℝ) * ‖(SpatialPairL2.fstCLM L).compLpL 2 (volume.restrict (Ioo 0 T))
          w.spatialDeriv‖ ^ 2 +
        (3 / 2 : ℝ) * ‖(SpatialPairL2.sndCLM L).compLpL 2 (volume.restrict (Ioo 0 T))
          w.spatialDeriv‖ ^ 2 =
      (L / 2 : ℝ) * (∫ r in Ioo 0 T,
          (α * inhomTraceUxRCLM L α β h hcond T (U₀, f) r +
            β * inhomTraceZ1RCLM L α β h hcond T (U₀, f) r) ^ 2) +
        ∫ r in Ioo 0 T,
          (affineWeightBilinear L L (-1)
              (U (Set.projIcc 0 T (Fact.out : 0 < T).le r)).u (SpatialPairL2.fst (f r)) +
            affineWeightBilinear L 0 1
              (U (Set.projIcc 0 T (Fact.out : 0 < T).le r)).v (SpatialPairL2.snd (f r))) := by
  let hT : 0 < T := Fact.out
  let μ := volume.restrict (Ioo 0 T)
  let fstLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.fstCLM L).compLpL 2 μ
  let sndLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.sndCLM L).compLpL 2 μ
  refine denseRange_inhomDom_induction L α β h T U₀ f (P := fun q ↦
      lyapunovV1 L (inhomStateTrajCLM L α β h hcond T q ⟨T, right_mem_Icc.2 hT.le⟩) -
          lyapunovV1 L q.1 +
        (3 / 4 : ℝ) * ‖fstLp (inhomKatoCLM L α β h hcond T q).spatialDeriv‖ ^ 2 +
        (3 / 2 : ℝ) * ‖sndLp (inhomKatoCLM L α β h hcond T q).spatialDeriv‖ ^ 2 =
      (L / 2 : ℝ) * (∫ r in Ioo 0 T,
          (α * inhomTraceUxRCLM L α β h hcond T q r +
            β * inhomTraceZ1RCLM L α β h hcond T q r) ^ 2) +
        ∫ r in Ioo 0 T,
          (affineWeightBilinear L L (-1) (inhomStateTrajCLM L α β h hcond T q
              (Set.projIcc 0 T hT.le r)).u (SpatialPairL2.fst (q.2 r)) +
            affineWeightBilinear L 0 1 (inhomStateTrajCLM L α β h hcond T q
              (Set.projIcc 0 T hT.le r)).v (SpatialPairL2.snd (q.2 r))))
    (isClosed_eq ?_ ?_) fun U cf ↦ ?_
  · have hV := (continuous_lyapunovV1 L β h).comp
        (continuous_inhomStateTraj_eval L α β h hcond T ⟨T, right_mem_Icc.2 hT.le⟩)
    have hV0 := (continuous_lyapunovV1 L β h).comp
        (continuous_fst :
          Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦ q.1)
    have hgu : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ‖fstLp (inhomKatoCLM L α β h hcond T q).spatialDeriv‖ ^ 2 :=
      (((fstLp.comp KatoSpace.spatialDerivCLM).comp
        (inhomKatoCLM L α β h hcond T)).continuous.norm.pow 2).congr fun q ↦ by
        simp only [Pi.pow_apply, ContinuousLinearMap.comp_apply]
        rw [KatoSpace.spatialDerivCLM_apply]
    have hgv : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ‖sndLp (inhomKatoCLM L α β h hcond T q).spatialDeriv‖ ^ 2 :=
      (((sndLp.comp KatoSpace.spatialDerivCLM).comp
        (inhomKatoCLM L α β h hcond T)).continuous.norm.pow 2).congr fun q ↦ by
        simp only [Pi.pow_apply, ContinuousLinearMap.comp_apply]
        rw [KatoSpace.spatialDerivCLM_apply]
    exact (((hV.fun_sub hV0).fun_add (hgu.const_mul (3 / 4 : ℝ))).fun_add
      (hgv.const_mul (3 / 2 : ℝ)))
  · have htr : Continuous fun q : HirotaSatsumaState L β h ×
        Lp (SpatialPairL2 L) 1 μ ↦
        (α • inhomTraceUxRCLM L α β h hcond T q + β • inhomTraceZ1RCLM L α β h hcond T q) :=
      ((α • inhomTraceUxRCLM L α β h hcond T) +
        (β • inhomTraceZ1RCLM L α β h hcond T)).continuous
    have htr_int : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ∫ r in Ioo 0 T, (α * inhomTraceUxRCLM L α β h hcond T q r +
          β * inhomTraceZ1RCLM L α β h hcond T q r) ^ 2 := by
      refine ((continuous_setIntegral_sq T le_rfl le_rfl).comp htr).congr fun q ↦ ?_
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
          (Lp.coeFn_add (α • inhomTraceUxRCLM L α β h hcond T q)
            (β • inhomTraceZ1RCLM L α β h hcond T q)),
        (ae_restrict_iff' measurableSet_Ioo).mp
          (Lp.coeFn_smul α (inhomTraceUxRCLM L α β h hcond T q)),
        (ae_restrict_iff' measurableSet_Ioo).mp
          (Lp.coeFn_smul β (inhomTraceZ1RCLM L α β h hcond T q))] with r hadd hsm1 hsm2 hrI
      rw [hadd hrI, Pi.add_apply, hsm1 hrI, hsm2 hrI, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    have hpair : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ∫ r in Ioo 0 T,
          (affineWeightBilinear L L (-1) (inhomStateTrajCLM L α β h hcond T q
              (Set.projIcc 0 T hT.le r)).u (SpatialPairL2.fst (q.2 r)) +
            affineWeightBilinear L 0 1 (inhomStateTrajCLM L α β h hcond T q
              (Set.projIcc 0 T hT.le r)).v (SpatialPairL2.snd (q.2 r))) := by
      have hraw := (isBoundedBilinearMap_lyapunovForcingPairing (L := L) (β := β) (h := h)
        0 0 1 le_rfl le_rfl).continuous.comp
        (continuous_snd.prodMk (inhomStateTrajCLM L α β h hcond T).continuous)
      refine hraw.congr fun q ↦ setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall
        fun _ _ ↦ by simp only [zero_mul, Real.exp_zero, one_mul, zero_add])
    exact (htr_int.const_mul (L / 2 : ℝ)).fun_add hpair
  · rw [inhomStateTrajCLM_apply_coe, inhomKatoCLM_apply_coe, inhomTraceUxRCLM_apply_coe,
      inhomTraceZ1RCLM_apply_coe]
    simp only [classicalInhomTraj_apply]
    let uc := classicalInhomCurve hcond U cf
    let F : ℝ → ℝ := fun r ↦ lyapunovV1 L (uc r)
    let F' : ℝ → ℝ := fun r ↦
      -(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U cf r‖ ^ 2 -
        (3 / 2 : ℝ) * ‖classicalInhomGradV hcond U cf r‖ ^ 2 +
        (L / 2 : ℝ) * (α * classicalInhomUxL hcond U cf r + β * classicalInhomZ1 hcond U cf r) ^ 2 +
        (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
          affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r)))
    have hF_cont : ContinuousOn F (Icc 0 T) :=
      (continuous_lyapunovV1 L β h).continuousOn.comp
        ((continuousOn_classicalInhomCurve hcond U cf).mono Icc_subset_Ici_self)
        (mapsTo_univ _ _)
    have hgu_cont : ContinuousOn (fun r ↦ ‖classicalInhomGradU hcond U cf r‖ ^ 2) (Icc 0 T) :=
      ((continuousOn_classicalInhomGradU hcond U cf).mono Icc_subset_Ici_self).norm.pow 2
    have hgv_cont : ContinuousOn (fun r ↦ ‖classicalInhomGradV hcond U cf r‖ ^ 2) (Icc 0 T) :=
      ((continuousOn_classicalInhomGradV hcond U cf).mono Icc_subset_Ici_self).norm.pow 2
    have htr_cont : ContinuousOn (fun r ↦
        (α * classicalInhomUxL hcond U cf r + β * classicalInhomZ1 hcond U cf r) ^ 2) (Icc 0 T) :=
      ((continuous_const.continuousOn.mul
          ((continuousOn_classicalInhomUxL hcond U cf).mono Icc_subset_Ici_self)).add
        (continuous_const.continuousOn.mul
          ((continuousOn_classicalInhomZ1 hcond U cf).mono Icc_subset_Ici_self))).pow 2
    have hsrc_cont : ContinuousOn (fun r ↦
        affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
          affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r))) (Icc 0 T) :=
      (continuousOn_lyapunovForcing_terms hcond U cf).mono Icc_subset_Ici_self
    have hF'_cont : ContinuousOn F' (Icc 0 T) :=
      (((continuous_const.continuousOn.mul hgu_cont).sub
        (continuous_const.continuousOn.mul hgv_cont)).add
        (continuous_const.continuousOn.mul htr_cont)).add hsrc_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont
      (fun r hr ↦ hasDerivAt_lyapunovV1_classicalInhomCurve hcond U cf hr.1)
      (hF'_cont.intervalIntegrable_of_Icc hT.le)
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hftc
    have higu := ((hgu_cont.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul (-(3 / 4 : ℝ))
    have higv := ((hgv_cont.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul (3 / 2 : ℝ)
    have hitr := ((htr_cont.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul (L / 2 : ℝ)
    have hisrc := (hsrc_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
    have hs1 := integral_sub higu higv
    have hs2 := integral_add (higu.sub higv) hitr
    have hs3 := integral_add ((higu.sub higv).add hitr) hisrc
    simp only [Pi.sub_apply, Pi.add_apply, MeasureTheory.integral_const_mul] at hs1 hs2 hs3
    have hgrad_u : ‖fstLp (classicalInhomKato hcond T U cf).spatialDeriv‖ ^ 2 =
        ∫ r in Ioo 0 T, ‖classicalInhomGradU hcond U cf r‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ((fst_classicalInhomKato_spatialDeriv_ae hcond T U cf).mono
        fun r hr ↦ ?_)
      dsimp only [fstLp]; rw [hr]
    have hgrad_v : ‖sndLp (classicalInhomKato hcond T U cf).spatialDeriv‖ ^ 2 =
        ∫ r in Ioo 0 T, ‖classicalInhomGradV hcond U cf r‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ((snd_classicalInhomKato_spatialDeriv_ae hcond T U cf).mono
        fun r hr ↦ ?_)
      dsimp only [sndLp]; rw [hr]
    have htr_eq : ∫ r in Ioo 0 T,
        (α * ((memLp_classicalInhomTraceUx hcond T U cf).toLp _ r) +
          β * ((memLp_classicalInhomTraceZ1 hcond T U cf).toLp _ r)) ^ 2 =
        ∫ r in Ioo 0 T,
          (α * classicalInhomUxL hcond U cf r + β * classicalInhomZ1 hcond U cf r) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_classicalInhomTraceUx hcond T U cf).coeFn_toLp,
        (memLp_classicalInhomTraceZ1 hcond T U cf).coeFn_toLp] with r h1 h2
      rw [h1, h2]
    have hpair_eq : ∫ r in Ioo 0 T,
        (affineWeightBilinear L L (-1) (uc (Set.projIcc 0 T hT.le r)).u
            (SpatialPairL2.fst (classicalForcingToLp L α β h T cf r)) +
          affineWeightBilinear L 0 1 (uc (Set.projIcc 0 T hT.le r)).v
            (SpatialPairL2.snd (classicalForcingToLp L α β h T cf r))) =
        ∫ r in Ioo 0 T,
          (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
            affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r))) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (memLp_classicalForcing L α β h T cf).coeFn_toLp] with r hr hrI
      have hcf : classicalForcingToLp L α β h T cf r = cf.toFun r := hr hrI
      rw [hcf, Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self hrI)]
    have hF_eq : ∫ r in Ioo 0 T, F' r =
        (-(3 / 4 : ℝ) * (∫ r in Ioo 0 T, ‖classicalInhomGradU hcond U cf r‖ ^ 2)) -
          (3 / 2 : ℝ) * (∫ r in Ioo 0 T, ‖classicalInhomGradV hcond U cf r‖ ^ 2) +
          (L / 2 : ℝ) * (∫ r in Ioo 0 T,
            (α * classicalInhomUxL hcond U cf r + β * classicalInhomZ1 hcond U cf r) ^ 2) +
          ∫ r in Ioo 0 T,
            (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
              affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r))) := by
      change ∫ r in Ioo 0 T, ((-(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U cf r‖ ^ 2 -
        (3 / 2 : ℝ) * ‖classicalInhomGradV hcond U cf r‖ ^ 2) +
        (L / 2 : ℝ) * (α * classicalInhomUxL hcond U cf r +
          β * classicalInhomZ1 hcond U cf r) ^ 2) +
        (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
          affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r))) = _
      linarith
    dsimp only [F] at hftc
    rw [hgrad_u, hgrad_v, htr_eq, hpair_eq]
    dsimp only [uc] at hftc hF_eq ⊢
    rw [classicalInhomCurve_zero] at hftc
    linarith

private lemma hasDerivAt_totalEnergy_classicalInhomCurve
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 < t) :
    let U := classicalInhomCurve hcond U₀ f
    let hUt := classicalInhomCurve_mem_domain hcond U₀ f ht.le
    HasDerivAt (fun s ↦ HirotaSatsumaState.totalEnergy (U s))
      (⟪hsGenerator L α β h ⟨U t, hUt⟩, U t⟫_ℝ +
        ⟪f.toFun t, HirotaSatsumaState.spatialPairCLM (U t)⟫_ℝ) t := by
  let U := classicalInhomCurve hcond U₀ f
  have hd := ((hasDerivAt_classicalInhomCurve hcond U₀ f ht).inner ℝ
    (hasDerivAt_classicalInhomCurve hcond U₀ f ht)).const_mul (1 / 2 : ℝ)
  convert hd using 1
  · funext s; rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq, real_inner_self_eq_norm_sq]
  · have hsym : ⟪classicalInhomCurve hcond U₀ f t,
        (hsGenerator L α β h) ⟨classicalInhomCurve hcond U₀ f t,
          classicalInhomCurve_mem_domain hcond U₀ f ht.le⟩ +
        HirotaSatsumaState.ofSpatialPairCLM (f.toFun t)⟫_ℝ =
        ⟪(hsGenerator L α β h) ⟨classicalInhomCurve hcond U₀ f t,
          classicalInhomCurve_mem_domain hcond U₀ f ht.le⟩ +
        HirotaSatsumaState.ofSpatialPairCLM (f.toFun t),
        classicalInhomCurve hcond U₀ f t⟫_ℝ := real_inner_comm _ _
    rw [hsym, ← two_mul, ← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul,
      inner_add_left]
    congr 1
    simp only [HirotaSatsumaState.inner_def, HirotaSatsumaState.spatialPairCLM_apply,
      SpatialPairL2.inner_eq, SpatialPairL2.fst_mkPair, SpatialPairL2.snd_mkPair,
      HirotaSatsumaState.u_ofSpatialPairCLM, HirotaSatsumaState.v_ofSpatialPairCLM,
      HirotaSatsumaState.z_ofSpatialPairCLM, inner_zero_left, mul_zero, add_zero]

private lemma hasDerivAt_exp_lyapunovFunctional_classicalInhomCurve
    (lam μ₁ μ₂ : ℝ) (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h)
    {t : ℝ} (ht : 0 < t) :
    let U := classicalInhomCurve hcond U₀ f
    let hUt := classicalInhomCurve_mem_domain hcond U₀ f ht.le
    HasDerivAt (fun s ↦ Real.exp (lam * s) * lyapunovFunctional L β h μ₁ μ₂ (U s))
      (Real.exp (lam * t) * (lam * lyapunovFunctional L β h μ₁ μ₂ (U t) +
        (⟪hsGenerator L α β h ⟨U t, hUt⟩, U t⟫_ℝ +
          ⟪f.toFun t, HirotaSatsumaState.spatialPairCLM (U t)⟫_ℝ +
        μ₁ * (-(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U₀ f t‖ ^ 2 -
            (3 / 2 : ℝ) * ‖classicalInhomGradV hcond U₀ f t‖ ^ 2 +
          (L / 2 : ℝ) *
            (α * classicalInhomUxL hcond U₀ f t + β * classicalInhomZ1 hcond U₀ f t) ^ 2 +
          (affineWeightBilinear L L (-1) (U t).u (SpatialPairL2.fst (f.toFun t)) +
            affineWeightBilinear L 0 1 (U t).v (SpatialPairL2.snd (f.toFun t)))) +
        μ₂ * (-(β / 2 : ℝ) * ‖(U t).z‖ ^ 2 +
          (β / 2 : ℝ) * (classicalInhomUxL hcond U₀ f t) ^ 2)))) t := by
  let U := classicalInhomCurve hcond U₀ f
  have hV : HasDerivAt (fun s ↦ lyapunovFunctional L β h μ₁ μ₂ (U s)) _ t :=
    ((hasDerivAt_totalEnergy_classicalInhomCurve hcond U₀ f ht).add
      ((hasDerivAt_lyapunovV1_classicalInhomCurve hcond U₀ f ht).const_mul μ₁)).add
      ((hasDerivAt_lyapunovV2_classicalInhomCurve hcond U₀ f ht).const_mul μ₂)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
    simpa [Function.comp_def] using ((hasDerivAt_id t).const_mul lam).exp
  convert hexp.mul hV using 1
  ring

/-- Exponentially weighted inhomogeneous Lyapunov estimate on `[s, t] ⊆ [0, T]` for all
`(U₀, f) ∈ H × L¹(0, T; X₀)` whenever `lam, μ₁, μ₂ ≥ 0` and
`lyapunovMatrix L α β μ₁ μ₂` is negative semi-definite. -/
theorem exp_mul_lyapunovFunctional_inhomStateTraj_sub_le
    (T : ℝ) [Fact (0 < T)] (lam μ₁ μ₂ : ℝ)
    (hlam : 0 ≤ lam) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hPsi : ∀ x y : ℝ, quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y ≤ 0)
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    let U := inhomStateTrajCLM L α β h hcond T (U₀, f)
    let w := inhomKatoCLM L α β h hcond T (U₀, f)
    let μ := volume.restrict (Ioo 0 T)
    let fstLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
      (SpatialPairL2.fstCLM L).compLpL 2 μ
    let sndLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
      (SpatialPairL2.sndCLM L).compLpL 2 μ
    Real.exp (lam * t) * lyapunovFunctional L β h μ₁ μ₂ (U ⟨t, hs.trans hst, ht⟩) -
        Real.exp (lam * s) * lyapunovFunctional L β h μ₁ μ₂ (U ⟨s, hs, hst.trans ht⟩) +
      (3 / 4 : ℝ) * μ₁ * (∫ r in Ioo s t, Real.exp (lam * r) * ‖fstLp w.spatialDeriv r‖ ^ 2) +
      (3 / 2 : ℝ) * μ₁ * (∫ r in Ioo s t, Real.exp (lam * r) * ‖sndLp w.spatialDeriv r‖ ^ 2) ≤
      (lam / 2 : ℝ) * (1 + L * μ₁) * (∫ r in Ioo s t,
        Real.exp (lam * r) *
          ‖HirotaSatsumaState.spatialPairCLM (U (Set.projIcc 0 T (Fact.out : 0 < T).le r))‖ ^ 2) +
      (β / 2 : ℝ) * (lam * h * (1 + μ₂) - μ₂) * (∫ r in Ioo s t,
        Real.exp (lam * r) * ‖(U (Set.projIcc 0 T (Fact.out : 0 < T).le r)).z‖ ^ 2) +
      ∫ r in Ioo s t, Real.exp (lam * r) *
        (⟪f r, HirotaSatsumaState.spatialPairCLM
            (U (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ +
          μ₁ * (affineWeightBilinear L L (-1)
              (U (Set.projIcc 0 T (Fact.out : 0 < T).le r)).u (SpatialPairL2.fst (f r)) +
            affineWeightBilinear L 0 1
              (U (Set.projIcc 0 T (Fact.out : 0 < T).le r)).v (SpatialPairL2.snd (f r)))) := by
  let hT : 0 < T := Fact.out
  let μ := volume.restrict (Ioo 0 T)
  let fstLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.fstCLM L).compLpL 2 μ
  let sndLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.sndCLM L).compLpL 2 μ
  refine denseRange_inhomDom_induction L α β h T U₀ f (P := fun q ↦
      Real.exp (lam * t) * lyapunovFunctional L β h μ₁ μ₂
          (inhomStateTrajCLM L α β h hcond T q ⟨t, hs.trans hst, ht⟩) -
        Real.exp (lam * s) * lyapunovFunctional L β h μ₁ μ₂
          (inhomStateTrajCLM L α β h hcond T q ⟨s, hs, hst.trans ht⟩) +
      (3 / 4 : ℝ) * μ₁ * (∫ r in Ioo s t, Real.exp (lam * r) *
          ‖fstLp (inhomKatoCLM L α β h hcond T q).spatialDeriv r‖ ^ 2) +
      (3 / 2 : ℝ) * μ₁ * (∫ r in Ioo s t, Real.exp (lam * r) *
          ‖sndLp (inhomKatoCLM L α β h hcond T q).spatialDeriv r‖ ^ 2) ≤
      (lam / 2 : ℝ) * (1 + L * μ₁) * (∫ r in Ioo s t, Real.exp (lam * r) *
          ‖HirotaSatsumaState.spatialPairCLM
            (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r))‖ ^ 2) +
      (β / 2 : ℝ) * (lam * h * (1 + μ₂) - μ₂) * (∫ r in Ioo s t, Real.exp (lam * r) *
          ‖(inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r)).z‖ ^ 2) +
      ∫ r in Ioo s t, Real.exp (lam * r) *
        (⟪q.2 r, HirotaSatsumaState.spatialPairCLM
            (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r))⟫_ℝ +
          μ₁ * (affineWeightBilinear L L (-1)
              (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r)).u
              (SpatialPairL2.fst (q.2 r)) +
            affineWeightBilinear L 0 1
              (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r)).v
              (SpatialPairL2.snd (q.2 r)))))
    (isClosed_le ?_ ?_) fun U cf ↦ ?_
  · have hV_cont : ∀ τ : Icc 0 T, Continuous fun q : HirotaSatsumaState L β h ×
        Lp (SpatialPairL2 L) 1 μ ↦
        lyapunovFunctional L β h μ₁ μ₂ (inhomStateTrajCLM L α β h hcond T q τ) := fun τ ↦
      (continuous_lyapunovFunctional L β h μ₁ μ₂).comp
        (continuous_inhomStateTraj_eval L α β h hcond T τ)
    have hgu_cont : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ∫ r in Ioo s t, Real.exp (lam * r) *
          ‖fstLp (inhomKatoCLM L α β h hcond T q).spatialDeriv r‖ ^ 2 :=
      ((continuous_setIntegral_exp_norm_sq (E := SpatialL2 L) lam T hs ht).comp
        ((fstLp.comp KatoSpace.spatialDerivCLM).comp
          (inhomKatoCLM L α β h hcond T)).continuous).congr fun q ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
        rw [KatoSpace.spatialDerivCLM_apply]
    have hgv_cont : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ∫ r in Ioo s t, Real.exp (lam * r) *
          ‖sndLp (inhomKatoCLM L α β h hcond T q).spatialDeriv r‖ ^ 2 :=
      ((continuous_setIntegral_exp_norm_sq (E := SpatialL2 L) lam T hs ht).comp
        ((sndLp.comp KatoSpace.spatialDerivCLM).comp
          (inhomKatoCLM L α β h hcond T)).continuous).congr fun q ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
        rw [KatoSpace.spatialDerivCLM_apply]
    exact ((((hV_cont ⟨t, hs.trans hst, ht⟩).const_mul (Real.exp (lam * t))).fun_sub
      ((hV_cont ⟨s, hs, hst.trans ht⟩).const_mul (Real.exp (lam * s)))).fun_add
      (hgu_cont.const_mul ((3 / 4 : ℝ) * μ₁))).fun_add (hgv_cont.const_mul ((3 / 2 : ℝ) * μ₁))
  · have hsp_cont : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ∫ r in Ioo s t, Real.exp (lam * r) *
          ‖HirotaSatsumaState.spatialPairCLM
            (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r))‖ ^ 2 := by
      refine ((continuous_setIntegral_exp_state_quad (L := L) (β := β) (h := h)
        lam 1 0 hs ht).comp (inhomStateTrajCLM L α β h hcond T).continuous).congr fun q ↦ ?_
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun _ _ ↦ ?_)
      simp only [one_mul, zero_mul, add_zero]
    have hz_cont : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ∫ r in Ioo s t, Real.exp (lam * r) *
          ‖(inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r)).z‖ ^ 2 := by
      refine ((continuous_setIntegral_exp_state_quad (L := L) (β := β) (h := h)
        lam 0 1 hs ht).comp (inhomStateTrajCLM L α β h hcond T).continuous).congr fun q ↦ ?_
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun _ _ ↦ ?_)
      simp only [zero_mul, one_mul, zero_add]
    have hpair : Continuous fun q : HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 μ ↦
        ∫ r in Ioo s t, Real.exp (lam * r) *
          (⟪q.2 r, HirotaSatsumaState.spatialPairCLM
              (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r))⟫_ℝ +
            μ₁ * (affineWeightBilinear L L (-1)
                (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r)).u
                (SpatialPairL2.fst (q.2 r)) +
              affineWeightBilinear L 0 1
                (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r)).v
                (SpatialPairL2.snd (q.2 r)))) := by
      have hraw := (isBoundedBilinearMap_lyapunovForcingPairing (L := L) (β := β) (h := h)
        1 lam μ₁ hs ht).continuous.comp
        (continuous_snd.prodMk (inhomStateTrajCLM L α β h hcond T).continuous)
      refine hraw.congr fun q ↦ setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall
        fun _ _ ↦ by simp only [one_mul])
    exact ((hsp_cont.const_mul ((lam / 2 : ℝ) * (1 + L * μ₁))).fun_add
      (hz_cont.const_mul ((β / 2 : ℝ) * (lam * h * (1 + μ₂) - μ₂)))).fun_add hpair
  · rw [inhomStateTrajCLM_apply_coe, inhomKatoCLM_apply_coe]
    simp only [classicalInhomTraj_apply]
    let uc := classicalInhomCurve hcond U cf
    let G : ℝ → ℝ := fun r ↦ Real.exp (lam * r) * lyapunovFunctional L β h μ₁ μ₂ (uc r)
    let G' : ℝ → ℝ := fun r ↦ Real.exp (lam * r) * (lam * lyapunovFunctional L β h μ₁ μ₂ (uc r) +
      ⟪classicalInhomGenVal hcond U cf r, uc r⟫_ℝ +
      ⟪cf.toFun r, HirotaSatsumaState.spatialPairCLM (uc r)⟫_ℝ +
      μ₁ * (-(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U cf r‖ ^ 2 -
          (3 / 2 : ℝ) * ‖classicalInhomGradV hcond U cf r‖ ^ 2 +
        (L / 2 : ℝ) * (α * classicalInhomUxL hcond U cf r + β * classicalInhomZ1 hcond U cf r) ^ 2 +
        (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
          affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r)))) +
      μ₂ * (-(β / 2 : ℝ) * ‖(uc r).z‖ ^ 2 + (β / 2 : ℝ) * (classicalInhomUxL hcond U cf r) ^ 2))
    have hsub : Icc s t ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hs)
    have hU_cont : ContinuousOn uc (Icc s t) :=
      (continuousOn_classicalInhomCurve hcond U cf).mono hsub
    have hG_cont : ContinuousOn G (Icc s t) :=
      (Continuous.continuousOn (by fun_prop)).mul
        ((continuous_lyapunovFunctional L β h μ₁ μ₂).continuousOn.comp hU_cont (mapsTo_univ _ _))
    have hgen_cont : ContinuousOn (fun r ↦ ⟪classicalInhomGenVal hcond U cf r, uc r⟫_ℝ) (Icc s t) :=
      ((continuousOn_classicalInhomGenVal hcond U cf).mono hsub).inner hU_cont
    have hgu_cont : ContinuousOn (fun r ↦ ‖classicalInhomGradU hcond U cf r‖ ^ 2) (Icc s t) :=
      ((continuousOn_classicalInhomGradU hcond U cf).mono hsub).norm.pow 2
    have hgv_cont : ContinuousOn (fun r ↦ ‖classicalInhomGradV hcond U cf r‖ ^ 2) (Icc s t) :=
      ((continuousOn_classicalInhomGradV hcond U cf).mono hsub).norm.pow 2
    have hux_cont : ContinuousOn (classicalInhomUxL hcond U cf) (Icc s t) :=
      (continuousOn_classicalInhomUxL hcond U cf).mono hsub
    have hz1_cont : ContinuousOn (classicalInhomZ1 hcond U cf) (Icc s t) :=
      (continuousOn_classicalInhomZ1 hcond U cf).mono hsub
    have hz_cont : ContinuousOn (fun r ↦ ‖(uc r).z‖ ^ 2) (Icc s t) := by
      have hz1 : ContinuousOn (fun r ↦ ‖(uc r).z‖) (Icc s t) :=
        ((HirotaSatsumaState.zCLM.continuous.comp_continuousOn hU_cont).congr fun r _ ↦
          (HirotaSatsumaState.zCLM_apply (uc r)).symm).norm
      exact (hz1.mul hz1).congr fun _ _ ↦ sq _
    have hsp_cont : ContinuousOn (fun r ↦ ‖HirotaSatsumaState.spatialPairCLM (uc r)‖ ^ 2)
        (Icc s t) := by
      have hsp1 : ContinuousOn (fun r ↦ ‖HirotaSatsumaState.spatialPairCLM (uc r)‖) (Icc s t) :=
        (HirotaSatsumaState.spatialPairCLM.continuous.comp_continuousOn hU_cont).norm
      exact (hsp1.mul hsp1).congr fun _ _ ↦ sq _
    have hsrc1_cont : ContinuousOn
        (fun r ↦ ⟪cf.toFun r, HirotaSatsumaState.spatialPairCLM (uc r)⟫_ℝ) (Icc s t) :=
      cf.continuous_toFun.continuousOn.inner
        (HirotaSatsumaState.spatialPairCLM.continuous.comp_continuousOn hU_cont)
    have hsrc2_cont : ContinuousOn (fun r ↦
        affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
          affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r))) (Icc s t) :=
      (continuousOn_lyapunovForcing_terms hcond U cf).mono hsub
    have hV_cont : ContinuousOn (fun r ↦ lyapunovFunctional L β h μ₁ μ₂ (uc r)) (Icc s t) :=
      (continuous_lyapunovFunctional L β h μ₁ μ₂).continuousOn.comp hU_cont (mapsTo_univ _ _)
    have hG'_cont : ContinuousOn G' (Icc s t) := by
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      have h1 : ContinuousOn (fun r ↦ lam * lyapunovFunctional L β h μ₁ μ₂ (uc r) +
          ⟪classicalInhomGenVal hcond U cf r, uc r⟫_ℝ) (Icc s t) :=
        (continuous_const.continuousOn.mul hV_cont).add hgen_cont
      have h2 : ContinuousOn (fun r ↦ μ₁ *
          (-(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U cf r‖ ^ 2 -
            (3 / 2 : ℝ) * ‖classicalInhomGradV hcond U cf r‖ ^ 2 +
            (L / 2 : ℝ) * (α * classicalInhomUxL hcond U cf r +
              β * classicalInhomZ1 hcond U cf r) ^ 2 +
            (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
              affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r)))))
          (Icc s t) :=
        continuous_const.continuousOn.mul
          ((((continuous_const.continuousOn.mul hgu_cont).sub
            (continuous_const.continuousOn.mul hgv_cont)).add
            (continuous_const.continuousOn.mul
              (((continuous_const.continuousOn.mul hux_cont).add
                (continuous_const.continuousOn.mul hz1_cont)).pow 2))).add hsrc2_cont)
      have h3 : ContinuousOn (fun r ↦ μ₂ *
          (-(β / 2 : ℝ) * ‖(uc r).z‖ ^ 2 + (β / 2 : ℝ) * (classicalInhomUxL hcond U cf r) ^ 2))
          (Icc s t) :=
        continuous_const.continuousOn.mul
          ((continuous_const.continuousOn.mul hz_cont).add
            (continuous_const.continuousOn.mul (hux_cont.pow 2)))
      exact ((h1.add hsrc1_cont).add h2).add h3
    have hG_der : ∀ r ∈ Ioo s t, HasDerivAt G (G' r) r := fun r hr ↦ by
      have hr0 : 0 < r := lt_of_le_of_lt hs hr.1
      convert hasDerivAt_exp_lyapunovFunctional_classicalInhomCurve hcond lam μ₁ μ₂ U cf hr0
        using 1
      dsimp only [G']
      rw [classicalInhomGenVal_of_nonneg hcond U cf hr0.le]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hG_cont hG_der
      (hG'_cont.intervalIntegrable_of_Icc hst)
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo] at hftc
    let Rfun : ℝ → ℝ := fun r ↦ Real.exp (lam * r) * (
      -(3 / 4 : ℝ) * μ₁ * ‖classicalInhomGradU hcond U cf r‖ ^ 2 -
      (3 / 2 : ℝ) * μ₁ * ‖classicalInhomGradV hcond U cf r‖ ^ 2 +
      (lam / 2 : ℝ) * (1 + L * μ₁) * ‖HirotaSatsumaState.spatialPairCLM (uc r)‖ ^ 2 +
      (β / 2 : ℝ) * (lam * h * (1 + μ₂) - μ₂) * ‖(uc r).z‖ ^ 2 +
      (⟪cf.toFun r, HirotaSatsumaState.spatialPairCLM (uc r)⟫_ℝ +
        μ₁ * (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
          affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r)))))
    have hev_cont : ContinuousOn (fun r : ℝ ↦ Real.exp (lam * r)) (Icc s t) :=
      Continuous.continuousOn (by fun_prop)
    have hiu := (((hev_cont.mul hgu_cont).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul ((3 / 4 : ℝ) * μ₁)
    have hiv := (((hev_cont.mul hgv_cont).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul ((3 / 2 : ℝ) * μ₁)
    have hisp := (((hev_cont.mul hsp_cont).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul ((lam / 2 : ℝ) * (1 + L * μ₁))
    have hiz := (((hev_cont.mul hz_cont).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul ((β / 2 : ℝ) * (lam * h * (1 + μ₂) - μ₂))
    have hisrc := ((hev_cont.mul (hsrc1_cont.add
      (hsrc2_cont.const_mul μ₁))).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self
    have hR_int : IntegrableOn Rfun (Ioo s t) volume := by
      have hc : IntegrableOn _ (Ioo s t) volume :=
        ((((hiu.neg.sub hiv).add hisp).add hiz).add hisrc)
      refine hc.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
      dsimp only [Rfun]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; ring
    have hmono : ∫ r in Ioo s t, G' r ≤ ∫ r in Ioo s t, Rfun r := by
      refine setIntegral_mono_on (hG'_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        hR_int measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 ≤ r := le_trans hs hr.1.le
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      have hgen_eq : ⟪classicalInhomGenVal hcond U cf r, uc r⟫_ℝ =
          (1 / 2 : ℝ) * quadForm2 (boundaryMatrix α β)
            (classicalInhomUxL hcond U cf r) (classicalInhomZ1 hcond U cf r) -
          (1 / 2 : ℝ) * (classicalInhomVx0 hcond U cf r) ^ 2 := by
        rw [classicalInhomGenVal_of_nonneg hcond U cf hr0,
          inner_hsGenerator_self_eq L α β h
            (⟨uc r, classicalInhomCurve_mem_domain hcond U cf hr0⟩ : (hsGenerator L α β h).domain),
          classicalInhomUxL_def, classicalInhomZ1_def, classicalInhomVx0_def,
          classicalInhomLiftU_of_nonneg hcond U cf hr0,
          classicalInhomLiftV_of_nonneg hcond U cf hr0,
          classicalInhomLiftZ_of_nonneg hcond U cf hr0]
      have hV_bd : lam * lyapunovFunctional L β h μ₁ μ₂ (uc r) ≤
          (lam / 2 : ℝ) * (1 + L * μ₁) * ‖HirotaSatsumaState.spatialPairCLM (uc r)‖ ^ 2 +
          (β * h / 2 : ℝ) * lam * (1 + μ₂) * ‖(uc r).z‖ ^ 2 := by
        have hcomp := mul_le_mul_of_nonneg_left
          (lyapunovFunctional_le_weighted_components (Fact.out : 0 < β).le
            (Fact.out : 0 < h).le hμ₁ hμ₂ (uc r)) hlam
        rw [HirotaSatsumaState.spatialPairCLM_apply, SpatialPairL2.norm_sq_mkPair]
        linarith
      have hpsi_bd : (1 / 2 : ℝ) * quadForm2 (boundaryMatrix α β)
            (classicalInhomUxL hcond U cf r) (classicalInhomZ1 hcond U cf r) +
          μ₁ * ((L / 2 : ℝ) *
            (α * classicalInhomUxL hcond U cf r + β * classicalInhomZ1 hcond U cf r) ^ 2) +
          μ₂ * ((β / 2 : ℝ) * (classicalInhomUxL hcond U cf r) ^ 2) ≤ 0 := by
        have hq := hPsi (classicalInhomUxL hcond U cf r) (classicalInhomZ1 hcond U cf r)
        rw [quadForm2_lyapunovMatrix_eq] at hq
        linarith
      have hvx0_nn : 0 ≤ (1 / 2 : ℝ) * (classicalInhomVx0 hcond U cf r) ^ 2 := by positivity
      rw [hgen_eq]
      linarith
    have hR_split : ∫ r in Ioo s t, Rfun r =
        -(3 / 4 : ℝ) * μ₁ *
          (∫ r in Ioo s t, Real.exp (lam * r) * ‖classicalInhomGradU hcond U cf r‖ ^ 2) -
        (3 / 2 : ℝ) * μ₁ *
          (∫ r in Ioo s t, Real.exp (lam * r) * ‖classicalInhomGradV hcond U cf r‖ ^ 2) +
        (lam / 2 : ℝ) * (1 + L * μ₁) *
          (∫ r in Ioo s t, Real.exp (lam * r) * ‖HirotaSatsumaState.spatialPairCLM (uc r)‖ ^ 2) +
        (β / 2 : ℝ) * (lam * h * (1 + μ₂) - μ₂) *
          (∫ r in Ioo s t, Real.exp (lam * r) * ‖(uc r).z‖ ^ 2) +
        ∫ r in Ioo s t, Real.exp (lam * r) *
          (⟪cf.toFun r, HirotaSatsumaState.spatialPairCLM (uc r)⟫_ℝ +
            μ₁ * (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
              affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r)))) := by
      have hs1 := integral_sub hiu.neg hiv
      have hs2 := integral_add (hiu.neg.sub hiv) hisp
      have hs3 := integral_add ((hiu.neg.sub hiv).add hisp) hiz
      have hs4 := integral_add (((hiu.neg.sub hiv).add hisp).add hiz) hisrc
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, integral_neg,
        MeasureTheory.integral_const_mul] at hs1 hs2 hs3 hs4
      have heq : ∫ r in Ioo s t, Rfun r = ∫ r in Ioo s t,
          (((((-(3 / 4 * μ₁ * (Real.exp (lam * r) * ‖classicalInhomGradU hcond U cf r‖ ^ 2))) -
            (3 / 2 * μ₁ * (Real.exp (lam * r) * ‖classicalInhomGradV hcond U cf r‖ ^ 2))) +
            (lam / 2 * (1 + L * μ₁)) * (Real.exp (lam * r) *
              ‖HirotaSatsumaState.spatialPairCLM (uc r)‖ ^ 2)) +
            (β / 2 * (lam * h * (1 + μ₂) - μ₂)) * (Real.exp (lam * r) * ‖(uc r).z‖ ^ 2)) +
            Real.exp (lam * r) *
              (⟪cf.toFun r, HirotaSatsumaState.spatialPairCLM (uc r)⟫_ℝ +
                μ₁ * (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
                  affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r))))) :=
        integral_congr_ae (ae_of_all _ fun r ↦ by dsimp only [Rfun]; ring)
      rw [heq, hs4, hs3, hs2, hs1]
      ring
    have hgu_eq : ∫ r in Ioo s t, Real.exp (lam * r) *
        ‖fstLp (classicalInhomKato hcond T U cf).spatialDeriv r‖ ^ 2 =
        ∫ r in Ioo s t, Real.exp (lam * r) * ‖classicalInhomGradU hcond U cf r‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht)
          (fst_classicalInhomKato_spatialDeriv_ae hcond T U cf))] with r hr hrI
      rw [hr hrI]
    have hgv_eq : ∫ r in Ioo s t, Real.exp (lam * r) *
        ‖sndLp (classicalInhomKato hcond T U cf).spatialDeriv r‖ ^ 2 =
        ∫ r in Ioo s t, Real.exp (lam * r) * ‖classicalInhomGradV hcond U cf r‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht)
          (snd_classicalInhomKato_spatialDeriv_ae hcond T U cf))] with r hr hrI
      rw [hr hrI]
    have hsp_eq : ∫ r in Ioo s t, Real.exp (lam * r) *
        ‖HirotaSatsumaState.spatialPairCLM (uc (Set.projIcc 0 T hT.le r))‖ ^ 2 =
        ∫ r in Ioo s t, Real.exp (lam * r) * ‖HirotaSatsumaState.spatialPairCLM (uc r)‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun r hrI ↦ ?_)
      rw [Set.projIcc_of_mem hT.le (Ioo_subset_Ioo hs ht hrI |>.imp (fun h ↦ h.le) (fun h ↦ h.le))]
    have hz_eq : ∫ r in Ioo s t, Real.exp (lam * r) *
        ‖(uc (Set.projIcc 0 T hT.le r)).z‖ ^ 2 =
        ∫ r in Ioo s t, Real.exp (lam * r) * ‖(uc r).z‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun r hrI ↦ ?_)
      rw [Set.projIcc_of_mem hT.le (Ioo_subset_Ioo hs ht hrI |>.imp (fun h ↦ h.le) (fun h ↦ h.le))]
    have hpair_eq : ∫ r in Ioo s t, Real.exp (lam * r) *
        (⟪classicalForcingToLp L α β h T cf r, HirotaSatsumaState.spatialPairCLM
            (uc (Set.projIcc 0 T hT.le r))⟫_ℝ +
          μ₁ * (affineWeightBilinear L L (-1) (uc (Set.projIcc 0 T hT.le r)).u
              (SpatialPairL2.fst (classicalForcingToLp L α β h T cf r)) +
            affineWeightBilinear L 0 1 (uc (Set.projIcc 0 T hT.le r)).v
              (SpatialPairL2.snd (classicalForcingToLp L α β h T cf r)))) =
        ∫ r in Ioo s t, Real.exp (lam * r) *
          (⟪cf.toFun r, HirotaSatsumaState.spatialPairCLM (uc r)⟫_ℝ +
            μ₁ * (affineWeightBilinear L L (-1) (uc r).u (SpatialPairL2.fst (cf.toFun r)) +
              affineWeightBilinear L 0 1 (uc r).v (SpatialPairL2.snd (cf.toFun r)))) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht)
          (memLp_classicalForcing L α β h T cf).coeFn_toLp)] with r hr hrI
      have hrT : r ∈ Icc 0 T := ⟨hs.trans hrI.1.le, hrI.2.le.trans ht⟩
      have hcf : classicalForcingToLp L α β h T cf r = cf.toFun r := hr hrI
      rw [hcf, Set.projIcc_of_mem hT.le hrT]
    dsimp only [G] at hftc
    rw [hgu_eq, hgv_eq, hsp_eq, hz_eq, hpair_eq]
    dsimp only [uc] at hftc hmono hR_split ⊢
    linarith

end InhomogeneousLyapunov

end Papers.arxiv_2408_15705

end
