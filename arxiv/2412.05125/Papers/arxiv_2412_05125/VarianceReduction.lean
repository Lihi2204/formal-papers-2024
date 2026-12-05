module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Henrion, Georg Stadler, Florian
   Wechsung, "Optimal control under uncertainty with joint chance state constraints:
   almost-everywhere bounds, variance reduction, and application to (bi-)linear elliptic PDEs",
   arXiv:2412.05125, https://arxiv.org/abs/2412.05125. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EllipticalSRD.Basic
public import PaperLib.Probability.Distributions.EllipticalSRD.Variance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Spherical-Radial Decomposition and Variance Reduction for Chance Constraints

This module formalizes Section 3.1 and Section 3.2 of R. Henrion, G. Stadler, and F. Wechsung,
*Optimal control under uncertainty with joint chance state constraints: almost-everywhere bounds,
variance reduction, and application to (bi-)linear elliptic PDEs* (`arXiv:2412.05125`).

## Main declarations

* `Papers.arxiv_2412_05125.srdChanceProb`,
  `Papers.arxiv_2412_05125.srdChanceProb_eq_integral_extendedCdf`,
  `Papers.arxiv_2412_05125.srdSampleEstimator`: chance constraint probability function, spherical
  integral representation under strict Slater feasibility at the mean, and finite-sample SRD
  estimator (`\eqref{abstractcc}`, `\eqref{spherint}`, `\eqref{srdestimator}`).
* `Papers.arxiv_2412_05125.mcElemVar`, `Papers.arxiv_2412_05125.srdElemVar`,
  `Papers.arxiv_2412_05125.mcElemVar_eq_mul_one_sub`: elementary Monte Carlo and SRD estimator
  variances (`\eqref{SRD-MC}`, `\eqref{pdef}`).
* `Papers.arxiv_2412_05125.varredcounterex`: half-space example `g(u, z) = z_1` under `N(0, I)`
  where `p = 1/2` and `V_SRD = V_MC = 1/4` (`Example \ref{varredcounterex}`).
* `Papers.arxiv_2412_05125.lem_varred1`,
  `Papers.arxiv_2412_05125.tendsto_srdElemVar_div_mcElemVar_top`,
  `Papers.arxiv_2412_05125.tendsto_srdElemVar_div_mcElemVar_zero`: SRD variance upper bound in
  terms of `ρ^inf` and `ρ^sup` and vanishing variance ratio `V_SRD / V_MC → 0` for large and small
  sets (`Lemma \ref{lem:varred1}`, `\eqref{eq:SRD/MC}`).
* `Papers.arxiv_2412_05125.lem_varred2`,
  `Papers.arxiv_2412_05125.srdElemVar_centeredBall_eq_zero`: radial-asymmetry variance bound
  `V_SRD ≤ L^2 ρ_δ^2` and exact zero variance for centered balls (`Lemma \ref{lem:varred2}`).

## Source correspondence

* `chance-notes.tex`, Section 3.1 (`genset`, `ellipt`–`srdestimator`)
  and Section 3.2 (`varreduc`, `varredcounterex`, `lem:varred1`, `eq:SRD/MC`, `lem:varred2`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2412_05125

/-! ### Section 3.1: General Setting and Spherical Integral Representation -/

section GeneralSetting

variable {U : Type*} {n : ℕ}

/-- Chance constraint probability function `φ(u) = P(g(u, ζ) ≤ 0)` for a multivariate Gaussian
vector `ζ ~ N(m, L Lᵀ)` in `EuclideanSpace ℝ (Fin n)`. -/
def srdChanceProb (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U) : ℝ :=
  (multivariateGaussian m (L * Matrix.transpose L)).real
    {z : EuclideanSpace ℝ (Fin n) | g u z ≤ 0}

/-- Definitional expansion of `srdChanceProb`. -/
theorem srdChanceProb_def (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U) :
    srdChanceProb g m L u =
      (multivariateGaussian m (L * Matrix.transpose L)).real
        {z : EuclideanSpace ℝ (Fin n) | g u z ≤ 0} :=
  rfl

/-- Evaluation formula for `srdChanceProb`. -/
@[simp, grind =]
theorem srdChanceProb_apply (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U) :
    srdChanceProb g m L u =
      (multivariateGaussian m (L * Matrix.transpose L)).real
        {z : EuclideanSpace ℝ (Fin n) | g u z ≤ 0} :=
  rfl

/-- **Spherical integral representation (`\eqref{spherint}`)**: when `g(u, ·)` is convex and
measurable and the mean `m` is feasible (`g(u, m) ≤ 0`, in particular under strict Slater
feasibility `g(u, m) < 0`), `φ(u)` equals the spherical integral of `F_χ(ρ(u, v))` with respect
to the uniform probability measure on `𝕊^{n-1}`. -/
theorem srdChanceProb_eq_integral_extendedCdf [NeZero n]
    {g : U → EuclideanSpace ℝ (Fin n) → ℝ}
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) {u : U}
    (hg_conv : ConvexOn ℝ univ (g u)) (hg_meas : Measurable (g u)) (hm : g u m ≤ 0) :
    srdChanceProb g m L u =
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
          (rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [srdChanceProb_apply, multivariateGaussian_mul_transpose_eq_ellipticalRadialLaw]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (n : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hn.le one_pos
  have hpos : ∀ᵐ r ∂TauCeti.Probability.chiMeasure (n : ℝ) 1, 0 ≤ r :=
    (TauCeti.Probability.ae_pos_chiMeasure hn).mono fun _ hr ↦ hr.le
  have hres := ellipticalRadialLaw_sublevel_eq_integral_extendedCdf m
    (Matrix.toEuclideanCLM (𝕜 := ℝ) L) hpos hg_conv hg_meas hm
  convert hres using 2
  simp only [Fintype.card_fin]
  congr 1

/-- Finite-sample SRD estimator `\tilde{φ}(u) = N⁻¹ ∑_{i=1}^N F_χ(ρ(u, v_i))`
(`\eqref{srdestimator}`). -/
def srdSampleEstimator {N : ℕ} (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (u : U) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
      (rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v i : EuclideanSpace ℝ (Fin n))))

/-- Definitional expansion of `srdSampleEstimator`. -/
theorem srdSampleEstimator_def {N : ℕ} (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (u : U) :
    srdSampleEstimator g m L v u =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
          (rayRadius (g u) m
            (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v i : EuclideanSpace ℝ (Fin n)))) :=
  rfl

/-- Evaluation formula for `srdSampleEstimator`. -/
@[simp, grind =]
theorem srdSampleEstimator_apply {N : ℕ} (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (u : U) :
    srdSampleEstimator g m L v u =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
          (rayRadius (g u) m
            (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v i : EuclideanSpace ℝ (Fin n)))) :=
  rfl

end GeneralSetting

/-! ### Section 3.2: Variance Reduction by Spherical-Radial Decomposition -/

section VarianceReduction

variable {U : Type*} {n : ℕ}

/-- Variance `V_MC := Var(1_{g(u, ζ) ≤ 0})` of the elementary standard Monte Carlo indicator
estimator (`\eqref{SRD-MC}`). -/
def mcElemVar (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U) : ℝ :=
  Var[{z : EuclideanSpace ℝ (Fin n) | g u z ≤ 0}.indicator (fun _ ↦ (1 : ℝ));
    multivariateGaussian m (L * Matrix.transpose L)]

/-- Variance `V_SRD := Var(F_χ(ρ(u, θ)))` of the elementary spherical-radial decomposition
estimator (`\eqref{SRD-MC}`). -/
def srdElemVar (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U) : ℝ :=
  Var[fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
        (rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))));
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]

/-- Definitional expansion of `mcElemVar`. -/
theorem mcElemVar_def (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U) :
    mcElemVar g m L u =
      Var[{z : EuclideanSpace ℝ (Fin n) | g u z ≤ 0}.indicator (fun _ ↦ (1 : ℝ));
        multivariateGaussian m (L * Matrix.transpose L)] :=
  rfl

/-- Definitional expansion of `srdElemVar`. -/
theorem srdElemVar_def (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U) :
    srdElemVar g m L u =
      Var[fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
            (rayRadius (g u) m
              (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))));
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))] :=
  rfl

/-- Bernoulli variance identity `V_MC = p (1 - p)` where `p = φ(u)` (`\eqref{pdef}`). -/
theorem mcElemVar_eq_mul_one_sub {g : U → EuclideanSpace ℝ (Fin n) → ℝ}
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) {u : U}
    (hg_meas : Measurable (g u)) :
    mcElemVar g m L u = srdChanceProb g m L u * (1 - srdChanceProb g m L u) := by
  rw [mcElemVar_def, srdChanceProb_apply]
  exact variance_indicator_eq_mul_one_sub _ (measurableSet_Iic.preimage hg_meas)

/-- **Example `varredcounterex`**: for the closed half-space `g(u, z) = z_0` (`z_1 ≤ 0` in 1-based
indexing) under the standard Gaussian `N(0, I_n)` (`n ≥ 1`), we have:
1. `p = φ(u) = 1 / 2` and `V_MC = 1 / 4`,
2. `ρ(u, v) = 0` when `0 < v_0` and `ρ(u, v) = ⊤` when `v_0 ≤ 0`,
3. `V_SRD = 1 / 4 = V_MC`, showing that `V_SRD ≤ V_MC` is sharp in general. -/
theorem varredcounterex [NeZero n] (u : U) :
    let g : U → EuclideanSpace ℝ (Fin n) → ℝ := fun _ z ↦ z ⟨0, NeZero.pos n⟩
    let m : EuclideanSpace ℝ (Fin n) := 0
    let L : Matrix (Fin n) (Fin n) ℝ := 1
    srdChanceProb g m L u = 1 / 2 ∧
      mcElemVar g m L u = 1 / 4 ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))) =
          if 0 < (v : EuclideanSpace ℝ (Fin n)) ⟨0, NeZero.pos n⟩ then 0 else ⊤) ∧
      srdElemVar g m L u = 1 / 4 := by
  intro g m L
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hchi_prob : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (n : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hn.le one_pos
  have hsph_prob : IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hgauss_eq : multivariateGaussian m (L * Matrix.transpose L) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp [m, L, Matrix.transpose_one, mul_one, multivariateGaussian_zero_one]
  let idx0 : Fin n := ⟨0, NeZero.pos n⟩
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) idx0).toContinuousLinearMap
  have hℓ : ℓ ≠ 0 := by
    intro h0
    have h := DFunLike.congr_fun h0 (EuclideanSpace.single idx0 (1 : ℝ))
    simp [ℓ] at h
  have hp : srdChanceProb g m L u = 1 / 2 := by
    rw [srdChanceProb_apply, hgauss_eq]
    let A : Set (EuclideanSpace ℝ (Fin n)) := {z | z idx0 ≤ 0}
    let B : Set (EuclideanSpace ℝ (Fin n)) := Neg.neg ⁻¹' A
    have hA_meas : MeasurableSet A :=
      (isClosed_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) idx0).continuous).measurableSet
    have hB_meas : MeasurableSet B := hA_meas.preimage measurable_neg
    have hsym : (stdGaussian (EuclideanSpace ℝ (Fin n))).map Neg.neg =
        stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      (isSphericallySymmetric_stdGaussian).map_neg_eq_self
    have hB_eq : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
      rw [measureReal_def]
      change ((stdGaussian (EuclideanSpace ℝ (Fin n))) (Neg.neg ⁻¹' A)).toReal = _
      rw [← Measure.map_apply measurable_neg hA_meas, hsym, ← measureReal_def]
    have hAB_univ : A ∪ B = Set.univ := by
      ext z
      simp only [A, B, mem_union, mem_preimage, mem_ofPred_eq, PiLp.neg_apply, neg_nonpos,
        mem_univ, iff_true]
      exact le_total (z idx0) 0
    have hAB_inter : A ∩ B = {z : EuclideanSpace ℝ (Fin n) | ℓ (z - 0) = 0} := by
      ext z
      simp only [A, B, ℓ, mem_inter_iff, mem_preimage, mem_ofPred_eq, PiLp.neg_apply, neg_nonpos,
        sub_zero, LinearMap.coe_toContinuousLinearMap']
      exact le_antisymm_iff.symm
    have hhyper : (stdGaussian (EuclideanSpace ℝ (Fin n))) {z | ℓ (z - 0) = 0} = 0 := by
      have hpos : ∀ᵐ r ∂TauCeti.Probability.chiMeasure (n : ℝ) 1, 0 ≤ r :=
        (TauCeti.Probability.ae_pos_chiMeasure hn).mono fun _ hr ↦ hr.le
      have hrad : stdGaussian (EuclideanSpace ℝ (Fin n)) =
          ellipticalRadialLaw (0 : EuclideanSpace ℝ (Fin n))
            (ContinuousLinearMap.id ℝ _) (TauCeti.Probability.chiMeasure (n : ℝ) 1) := by
        rw [stdGaussian_eq_sphericalRadialLaw, ellipticalRadialLaw_def]
        simp
      rw [hrad]
      exact ellipticalRadialLaw_hyperplane_eq_zero 0 (ContinuousLinearMap.id ℝ _)
        Function.surjective_id hpos
        (by rw [TauCeti.Probability.chiMeasure_eq_withDensity hn]; simp) hℓ
    have hinter : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ B) = 0 := by
      rw [hAB_inter, measureReal_def, hhyper, ENNReal.toReal_zero]
    have hadd := measureReal_union_add_inter (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
      (s := A) (t := B) hB_meas
    rw [hAB_univ, hB_eq, hinter, add_zero, measureReal_def, measure_univ,
      ENNReal.toReal_one] at hadd
    change (stdGaussian (EuclideanSpace ℝ (Fin n))).real A = 1 / 2
    linarith
  have hmc : mcElemVar g m L u = 1 / 4 := by
    rw [mcElemVar_eq_mul_one_sub m L (by dsimp [g]; fun_prop), hp]
    norm_num
  have hray : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))) =
        if 0 < (v : EuclideanSpace ℝ (Fin n)) idx0 then 0 else ⊤ := by
    intro v
    have hL : Matrix.toEuclideanCLM (𝕜 := ℝ) L = ContinuousLinearMap.id ℝ _ := by
      ext z i; simp [L]
    rw [hL, ContinuousLinearMap.id_apply]
    split_ifs with hv_pos
    · refine le_antisymm (rayRadius_le_iff.mpr fun r hr hle ↦ ?_) bot_le
      simp only [g, m, zero_add, PiLp.smul_apply, smul_eq_mul] at hle
      have hr0 : r ≤ 0 := nonpos_of_mul_nonpos_left hle hv_pos
      exact (ENNReal.ofReal_of_nonpos hr0).le
    · push Not at hv_pos
      refine le_antisymm le_top (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).ge
      refine ENNReal.ofReal_coe_nnreal.symm.trans_le (le_rayRadius r.coe_nonneg ?_)
      simp only [g, m, zero_add, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg hv_pos
  let F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun v ↦
    extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
      (rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))))
  have hF_eq : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      F v = if 0 < (v : EuclideanSpace ℝ (Fin n)) idx0 then 0 else 1 := by
    intro v
    dsimp [F]
    rw [hray v]
    split_ifs
    · exact extendedCdf_chiMeasure_zero hn
    · exact extendedCdf_top _
  have hF_sq : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, F v ^ 2 = F v := by
    intro v
    rw [hF_eq v]
    split_ifs <;> norm_num
  have hF_meas : Measurable F := by
    have heq : F = {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        (v : EuclideanSpace ℝ (Fin n)) idx0 ≤ 0}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext v
      rw [hF_eq v, Set.indicator_apply]
      simp only [mem_ofPred_eq]
      split_ifs with h1 h2
      · exfalso; linarith
      · rfl
      · rfl
      · exfalso; linarith
    rw [heq]
    exact measurable_const.indicator
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) idx0).continuous.comp continuous_subtype_val)
        continuous_const).measurableSet
  have hF_int : ∫ v, F v ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      1 / 2 := by
    let p0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) idx0
    have hprob_eq := srdChanceProb_eq_integral_extendedCdf m L (u := u)
      (g := fun (_ : U) (z : EuclideanSpace ℝ (Fin n)) ↦ p0 z)
      (LinearMap.convexOn p0 convex_univ)
      (EuclideanSpace.proj (𝕜 := ℝ) idx0).continuous.measurable (by simp [m])
    have hp' : srdChanceProb
        (fun (_ : U) (z : EuclideanSpace ℝ (Fin n)) ↦ p0 z)
        m L u = 1 / 2 := hp
    rw [hp'] at hprob_eq
    exact hprob_eq.symm
  have hsrd : srdElemVar g m L u = 1 / 4 := by
    change Var[F; TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))] = 1 / 4
    rw [variance_eq_sub (MemLp.of_bound hF_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun v ↦ by rw [hF_eq v]; split_ifs <;> norm_num))]
    simp_rw [Pi.pow_apply, hF_sq]
    rw [hF_int]
    norm_num
  exact ⟨hp, hmc, hray, hsrd⟩

/-- **Lemma `lem:varred1`**: with `r_inf := ⨅ v, ρ(u, v)` and `r_sup := ⨆ v, ρ(u, v)` over
`v ∈ 𝕊^{n-1}`, the SRD estimator variance satisfies
`V_SRD ≤ min ((1 - p)(p - F_χ(r_inf))) (p(F_χ(r_sup) - p))` and `V_SRD ≤ V_MC`. -/
theorem lem_varred1 [NeZero n] {g : U → EuclideanSpace ℝ (Fin n) → ℝ}
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) {u : U}
    (hg_conv : ConvexOn ℝ univ (g u)) (hg_meas : Measurable (g u)) (hm : g u m ≤ 0) :
    let p := srdChanceProb g m L u
    let Fχ := extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
    let r_inf := ⨅ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n)))
    let r_sup := ⨆ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n)))
    srdElemVar g m L u ≤ min ((1 - p) * (p - Fχ r_inf)) (p * (Fχ r_sup - p)) ∧
      srdElemVar g m L u ≤ mcElemVar g m L u := by
  intro p Fχ r_inf r_sup
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hchi_prob : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (n : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hn.le one_pos
  have hray_meas : Measurable (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n)))) :=
    measurable_rayRadius hg_conv hg_meas hm
      (continuous_const.add (continuous_fst.smul ((Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.comp
        continuous_subtype_val.snd'))).measurable
  have hp_eq : ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Fχ (rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = p :=
    (srdChanceProb_eq_integral_extendedCdf m L hg_conv hg_meas hm).symm
  have hmin := variance_srd_extendedCdf_le_min (ρ := TauCeti.Probability.chiMeasure (n : ℝ) 1)
    hray_meas
  dsimp only at hmin
  rw [hp_eq] at hmin
  refine ⟨hmin, ?_⟩
  have hle_right : min ((1 - p) * (p - Fχ r_inf)) (p * (Fχ r_sup - p)) ≤ p * (1 - p) := by
    refine (min_le_right _ _).trans ?_
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hF1 : Fχ r_sup ≤ 1 := extendedCdf_le_one _ r_sup
    nlinarith
  rw [mcElemVar_eq_mul_one_sub m L hg_meas]
  exact hmin.trans hle_right

/-- **Asymptotic variance ratio decay for large sets (`\eqref{eq:SRD/MC}`, `r_inf → ⊤`)**: as the
spherical infimum radius `⨅ v, ρ(u, v)` tends to `⊤`, `V_SRD / V_MC → 0`. -/
theorem tendsto_srdElemVar_div_mcElemVar_top [NeZero n] {ι : Type*}
    {g : ι → U → EuclideanSpace ℝ (Fin n) → ℝ}
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U)
    {l : Filter ι}
    (hg_conv : ∀ i, ConvexOn ℝ univ (g i u))
    (hg_meas : ∀ i, Measurable (g i u))
    (hm : ∀ i, g i u m ≤ 0)
    (hp1 : ∀ᶠ i in l, srdChanceProb (g i) m L u < 1)
    (h_inf_top : Tendsto (fun i ↦
      ⨅ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        rayRadius (g i u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))))
      l (𝓝 ⊤)) :
    Tendsto (fun i ↦ srdElemVar (g i) m L u / mcElemVar (g i) m L u) l (𝓝 0) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hchi_prob : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (n : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hn.le one_pos
  have hbase := tendsto_variance_srd_div_mc_of_tendsto_iInf_top
    (F := EuclideanSpace ℝ (Fin n)) (ρ := TauCeti.Probability.chiMeasure (n : ℝ) 1)
    (r := fun i (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
      rayRadius (g i u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))))
    (fun i ↦ measurable_rayRadius (hg_conv i) (hg_meas i) (hm i)
      (continuous_const.add (continuous_fst.smul ((Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.comp
        continuous_subtype_val.snd'))).measurable)
    h_inf_top
    (by
      filter_upwards [hp1] with i hi
      rwa [srdChanceProb_eq_integral_extendedCdf m L (hg_conv i) (hg_meas i) (hm i)] at hi)
  refine hbase.congr fun i ↦ ?_
  rw [mcElemVar_eq_mul_one_sub m L (hg_meas i),
    srdChanceProb_eq_integral_extendedCdf m L (hg_conv i) (hg_meas i) (hm i)]
  rfl

/-- **Asymptotic variance ratio decay for small sets (`r_sup → 0`)**: as the spherical supremum
radius `⨆ v, ρ(u, v)` tends to `0`, `V_SRD / V_MC → 0`. -/
theorem tendsto_srdElemVar_div_mcElemVar_zero [NeZero n] {ι : Type*}
    {g : ι → U → EuclideanSpace ℝ (Fin n) → ℝ}
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (u : U)
    {l : Filter ι}
    (hg_conv : ∀ i, ConvexOn ℝ univ (g i u))
    (hg_meas : ∀ i, Measurable (g i u))
    (hm : ∀ i, g i u m ≤ 0)
    (hp0 : ∀ᶠ i in l, 0 < srdChanceProb (g i) m L u)
    (h_sup_zero : Tendsto (fun i ↦
      ⨆ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        rayRadius (g i u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))))
      l (𝓝 0)) :
    Tendsto (fun i ↦ srdElemVar (g i) m L u / mcElemVar (g i) m L u) l (𝓝 0) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hchi_prob : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (n : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hn.le one_pos
  have hchi_zero : TauCeti.Probability.chiMeasure (n : ℝ) 1 (Iic 0) = 0 := by
    rw [TauCeti.Probability.chiMeasure_eq_withDensity hn, withDensity_apply _ measurableSet_Iic]
    have heq : ∫⁻ x in Iic (0 : ℝ), TauCeti.Probability.chiPDF (n : ℝ) 1 x ∂volume =
        ∫⁻ _ in Iic (0 : ℝ), (0 : ℝ≥0∞) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
      exact TauCeti.Probability.chiPDF_of_nonpos hx
    rw [heq, lintegral_zero]
  have hbase := tendsto_variance_srd_div_mc_of_tendsto_iSup_zero
    (F := EuclideanSpace ℝ (Fin n)) (ρ := TauCeti.Probability.chiMeasure (n : ℝ) 1) hchi_zero
    (r := fun i (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
      rayRadius (g i u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n))))
    (fun i ↦ measurable_rayRadius (hg_conv i) (hg_meas i) (hm i)
      (continuous_const.add (continuous_fst.smul ((Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.comp
        continuous_subtype_val.snd'))).measurable)
    h_sup_zero
    (by
      filter_upwards [hp0] with i hi
      rwa [srdChanceProb_eq_integral_extendedCdf m L (hg_conv i) (hg_meas i) (hm i)] at hi)
  refine hbase.congr fun i ↦ ?_
  rw [mcElemVar_eq_mul_one_sub m L (hg_meas i),
    srdChanceProb_eq_integral_extendedCdf m L (hg_conv i) (hg_meas i) (hm i)]
  rfl

/-- **Lemma `lem:varred2`**: for `n ≥ 1` and finite spherical supremum radius `r_sup < ⊤`,
letting `ρ_δ := (r_sup - r_inf).toReal` where `r_inf = ⨅ v, ρ(u, v)` and `r_sup = ⨆ v, ρ(u, v)`,
and `L_χ := chiMaxPDF n` (the global maximum of the `n`-dimensional chi density), we have
`V_SRD ≤ L_χ^2 * ρ_δ^2`. -/
theorem lem_varred2 [NeZero n] {g : U → EuclideanSpace ℝ (Fin n) → ℝ}
    (m : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) {u : U}
    (hg_conv : ConvexOn ℝ univ (g u)) (hg_meas : Measurable (g u)) (hm : g u m ≤ 0)
    (hfin : (⨆ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n)))) ≠ ⊤) :
    let r_inf := ⨅ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n)))
    let r_sup := ⨆ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rayRadius (g u) m (Matrix.toEuclideanCLM (𝕜 := ℝ) L (v : EuclideanSpace ℝ (Fin n)))
    srdElemVar g m L u ≤ chiMaxPDF (n : ℝ) ^ 2 * (r_sup - r_inf).toReal ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
  exact variance_srd_chiMeasure_le_sq hn1
    (measurable_rayRadius hg_conv hg_meas hm
      (continuous_const.add (continuous_fst.smul ((Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.comp
        continuous_subtype_val.snd'))).measurable)
    hfin

/-- **Exact zero variance on centered balls**: for `g(u, z) = ‖z‖ - R` (`0 ≤ R`) under `N(0, I_n)`
(`n ≥ 1`), `V_SRD = 0`. -/
theorem srdElemVar_centeredBall_eq_zero (u : U) {R : ℝ} (hR : 0 ≤ R) :
    srdElemVar (fun (_ : U) (z : EuclideanSpace ℝ (Fin n)) ↦ ‖z‖ - R)
      (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) u = 0 := by
  rw [srdElemVar_def]
  have hL : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ _ := by
    ext z i; simp
  have hrad : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rayRadius (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ - R) 0
        (v : EuclideanSpace ℝ (Fin n)) = ENNReal.ofReal R := by
    intro v
    have hv : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    refine le_antisymm ?_ ?_
    · refine rayRadius_le_iff.2 fun r hr hle ↦ ENNReal.ofReal_le_ofReal ?_
      simp only [zero_add, norm_smul, Real.norm_of_nonneg hr, hv, mul_one] at hle
      linarith
    · refine le_rayRadius hR ?_
      rw [zero_add, norm_smul, Real.norm_of_nonneg hR, hv, mul_one, sub_self]
  have hfun : (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1)
        (rayRadius (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ - R) 0
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
            (v : EuclideanSpace ℝ (Fin n))))) =
      fun _ ↦ extendedCdf (TauCeti.Probability.chiMeasure (n : ℝ) 1) (ENNReal.ofReal R) := by
    ext v
    rw [hL, ContinuousLinearMap.id_apply, hrad v]
  rw [hfun, variance_srd_const_radius_eq_zero]

end VarianceReduction

end Papers.arxiv_2412_05125

end
