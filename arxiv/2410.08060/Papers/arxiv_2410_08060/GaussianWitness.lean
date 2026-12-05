module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Sadr, Peyman Mohajerin Esfahani,
   Hossein Gorji, "Optimal Transportation by Orthogonal Coupling Dynamics", arXiv:2410.08060,
   https://arxiv.org/abs/2410.08060, DOI: https://doi.org/10.1137/25m1734555. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08060.CondExp
public import Papers.arxiv_2410_08060.Defs
public import Papers.arxiv_2410_08060.GaussianCondExp
public import Papers.arxiv_2410_08060.MeasureTest

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Standard Gaussian `L²`-OCD Witness and Weak-Form Vlasov Sign Counterexample

This module provides two key results supporting Sections 2–3 of Mohsen Sadr, Peyman Mohajerin
Esfahani, and Hossein Gorji, *Optimal Transportation by Orthogonal Coupling Dynamics*
(`arXiv:2410.08060`), using only standard Lean axioms:

* `stdGauss_IsL2OCDSolution`: non-vacuity of `IsL2OCDSolution` (and hence of `IsOCDSolution`,
  `IsGenODESolution`, and `ODERegularity`) via the explicit standard Gaussian flow between
  `N(0, I_n)` and `N(0, I_n)` in every dimension `n : ℕ`.
* `vlasov_literal_sign_false`: a smooth compactly supported test function `g ∈ C_c^∞(ℝ × ℝ)`
  refuting the literal positive sign in the printed weak-form Vlasov equation `eq:vlasov`
  (Erratum 1 in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2410_08060

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder

private lemma neg_one_lt_tanh_aux (x : ℝ) : -1 < Real.tanh x := by
  have h := Real.tanh_lt_one (-x)
  rw [Real.tanh_neg] at h
  linarith

private lemma stdGaussAlpha_sq_add_beta_sq (t : ℝ) :
    stdGaussAlpha t ^ 2 + stdGaussBeta t ^ 2 = 1 := by
  have h1 := Real.sq_sqrt (show 0 ≤ 1 + Real.tanh (2 * t) by linarith [neg_one_lt_tanh_aux (2 * t)])
  have h2 := Real.sq_sqrt (show 0 ≤ 1 - Real.tanh (2 * t) by linarith [Real.tanh_lt_one (2 * t)])
  rw [stdGaussAlpha_def, stdGaussBeta_def]; nlinarith

private lemma two_mul_stdGaussAlpha_mul_beta (t : ℝ) :
    2 * (stdGaussAlpha t * stdGaussBeta t) = Real.tanh (2 * t) := by
  have h1 := Real.sq_sqrt (show 0 ≤ 1 + Real.tanh (2 * t) by linarith [neg_one_lt_tanh_aux (2 * t)])
  have h2 := Real.sq_sqrt (show 0 ≤ 1 - Real.tanh (2 * t) by linarith [Real.tanh_lt_one (2 * t)])
  rw [stdGaussAlpha_def, stdGaussBeta_def]; nlinarith

private lemma stdGauss_isJointCenteredGaussian (n : ℕ) (t : ℝ) :
    let θ := Real.tanh (2 * t)
    IsJointCenteredGaussian (stdGaussProd n) (stdGaussX t) (stdGaussY t) 1 1
      (θ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ)
        (θ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (θ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ 1).PosSemidef := by
  intro θ
  have hI : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 1) =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := Matrix.fromBlocks_one
  have hprod_map : (stdGaussProd n).map (prodEquivSum n) =
      multivariateGaussian 0 (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    rw [stdGaussProd_def, map_prodEquivSum_prod_multivariateGaussian
      (Matrix.PosDef.one (n := Fin n)).posSemidef (Matrix.PosDef.one (n := Fin n)).posSemidef, hI]
  let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (stdGaussAlpha t • Iₙ) (stdGaussBeta t • Iₙ)
      (stdGaussBeta t • Iₙ) (stdGaussAlpha t • Iₙ)
  have hM_meas : Measurable (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) =>
      M.toEuclideanLin v + 0) :=
    M.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  have hM_apply : (fun ω : E n × E n => prodEquivSum n (stdGaussX t ω, stdGaussY t ω)) =
      (fun v => M.toEuclideanLin v + 0) ∘ (prodEquivSum n) := by
    funext ω
    simp only [Function.comp_apply, add_zero, M]
    rw [fromBlocks_toEuclideanLin_prodEquivSum]
    congr 1; ext i <;> simp [stdGaussX_apply, stdGaussY_apply, Iₙ]
  have hblock : M * 1 * Mᵀ = Matrix.fromBlocks Iₙ (θ • Iₙ) (θ • Iₙ)ᵀ Iₙ := by
    simp only [M, Matrix.mul_one, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.fromBlocks_multiply, Matrix.mul_smul, ← add_smul, smul_smul, Iₙ]
    have h1 : stdGaussAlpha t * stdGaussAlpha t + stdGaussBeta t * stdGaussBeta t = 1 := by
      simpa [sq] using stdGaussAlpha_sq_add_beta_sq t
    have h2 : stdGaussAlpha t * stdGaussBeta t + stdGaussBeta t * stdGaussAlpha t = θ := by
      linarith [two_mul_stdGaussAlpha_mul_beta t]
    have h3 : stdGaussBeta t * stdGaussAlpha t + stdGaussAlpha t * stdGaussBeta t = θ := by
      linarith [two_mul_stdGaussAlpha_mul_beta t]
    have h4 : stdGaussBeta t * stdGaussBeta t + stdGaussAlpha t * stdGaussAlpha t = 1 := by
      linarith [h1]
    rw [h1, h2, h3, h4, one_smul]
  have h1psd : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).PosSemidef :=
    Matrix.PosDef.one.posSemidef
  have hΓ : (Matrix.fromBlocks Iₙ (θ • Iₙ) (θ • Iₙ)ᵀ Iₙ).PosSemidef := by
    rw [← hblock]
    have hMT : Mᴴ = Mᵀ := Matrix.conjTranspose_eq_transpose_of_trivial M
    rw [← hMT]
    exact h1psd.mul_mul_conjTranspose_same M
  refine ⟨?_, hΓ⟩
  rw [isJointCenteredGaussian_iff, hM_apply, ← Measure.map_map hM_meas
    (prodEquivSum n).continuous.measurable, hprod_map,
    TauCeti.Probability.map_affine_multivariateGaussian 0 h1psd M 0, hblock]
  simp [Iₙ]

/-- Non-vacuity of `IsL2OCDSolution`: the explicit standard Gaussian flow is a regular `L²`-OCD
solution between `N(0, I_n)` and `N(0, I_n)` for every dimension `n : ℕ`. -/
theorem stdGauss_IsL2OCDSolution (n : ℕ) :
    have : IsProbabilityMeasure (stdGaussProd n) := isProbabilityMeasure_stdGaussProd n
    IsL2OCDSolution (stdGaussProd n)
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
      stdGaussX stdGaussY stdGaussV₁ stdGaussV₂ := by
  have : IsProbabilityMeasure (stdGaussProd n) := isProbabilityMeasure_stdGaussProd n
  have hreg := stdGauss_ODERegularity n
  refine ⟨hreg, ?_, ?_, ?_⟩
  · have h0 : (fun ω : E n × E n => (stdGaussX 0 ω, stdGaussY 0 ω)) = id := by
      funext ω
      have ha : stdGaussAlpha 0 = 1 := by rw [stdGaussAlpha_def]; norm_num
      have hb : stdGaussBeta 0 = 0 := by rw [stdGaussBeta_def]; norm_num
      ext i <;> simp [stdGaussX_apply, stdGaussY_apply, ha, hb]
    rw [jointLaw_def, h0, Measure.map_id, stdGaussProd_def]
    exact TauCeti.isCoupling_prod _ _
  · intro t ht
    rw [jointLaw_def]
    set p := (stdGaussProd n).map fun ω => (stdGaussX t ω, stdGaussY t ω)
    have hX := hreg.measurable_X t ht
    have hY := hreg.measurable_Y t ht
    have hZ : Measurable fun ω => (stdGaussX t ω, stdGaussY t ω) := hX.prodMk hY
    have : IsProbabilityMeasure p :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    have hfst_lp : MemLp (Prod.fst : E n × E n → E n) 2 p :=
      (memLp_map_measure_iff continuous_fst.aestronglyMeasurable hZ.aemeasurable).mpr
        (hreg.memLp_X t ht)
    have hsnd_lp : MemLp (Prod.snd : E n × E n → E n) 2 p :=
      (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hZ.aemeasurable).mpr
        (hreg.memLp_Y t ht)
    have hproj_ae := condExp_comp_prodMk_ae_eq_projX hX hY (hsnd_lp.integrable one_le_two)
    obtain ⟨hG, hΓ⟩ := stdGauss_isJointCenteredGaussian n t
    have hcond := gaussian_condExp_Y_given_X hX hY hG hΓ Matrix.PosDef.one
    have hmeas_set : MeasurableSet {z : E n × E n | stdGaussV₁ t z = orthX p Prod.snd z} := by
      have hv1m : Measurable (stdGaussV₁ (n := n) t) := by
        have heq : (stdGaussV₁ (n := n) t : E n × E n → E n) =
            fun z => z.2 - Real.tanh (2 * t) • z.1 := by
          funext z; exact stdGaussV₁_apply t z
        rw [heq]
        exact continuous_snd.measurable.sub
          ((continuous_const (y := Real.tanh (2 * t))).smul continuous_fst).measurable
      have hpm : Measurable (projX p Prod.snd) := by
        rw [projX_def]; exact stronglyMeasurable_condExp.measurable.mono (mFst_le n) le_rfl
      have horthm : Measurable (orthX p Prod.snd) := by
        have heq : orthX p Prod.snd = fun z => z.2 - projX p Prod.snd z :=
          funext fun z => orthX_apply p Prod.snd z
        rw [heq]; exact continuous_snd.measurable.sub hpm
      exact measurableSet_eq_fun hv1m horthm
    have hv1_orth : stdGaussV₁ t =ᵐ[p] orthX p Prod.snd := by
      change ∀ᵐ z ∂((stdGaussProd n).map fun ω => (stdGaussX t ω, stdGaussY t ω)),
        stdGaussV₁ t z = orthX p Prod.snd z
      rw [ae_map_iff hZ.aemeasurable hmeas_set]
      filter_upwards [hproj_ae, hcond] with ω h1 h2
      have h1' : projX p Prod.snd (stdGaussX t ω, stdGaussY t ω) =
          (stdGaussProd n)[stdGaussY t | sigmaGen (stdGaussX t)] ω := h1
      rw [orthX_apply, stdGaussV₁_apply, h1', h2]
      congr 1
      ext i
      simp
    exact hv1_orth.trans (l2Cost_ocd_vel₁_ae_eq hfst_lp hsnd_lp).symm
  · intro t ht
    rw [jointLaw_def]
    set p := (stdGaussProd n).map fun ω => (stdGaussX t ω, stdGaussY t ω)
    have hX := hreg.measurable_X t ht
    have hY := hreg.measurable_Y t ht
    have hZ : Measurable fun ω => (stdGaussX t ω, stdGaussY t ω) := hX.prodMk hY
    have : IsProbabilityMeasure p :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    have hfst_lp : MemLp (Prod.fst : E n × E n → E n) 2 p :=
      (memLp_map_measure_iff continuous_fst.aestronglyMeasurable hZ.aemeasurable).mpr
        (hreg.memLp_X t ht)
    have hsnd_lp : MemLp (Prod.snd : E n × E n → E n) 2 p :=
      (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hZ.aemeasurable).mpr
        (hreg.memLp_Y t ht)
    have hproj_ae := condExp_comp_prodMk_ae_eq_projY hX hY (hfst_lp.integrable one_le_two)
    obtain ⟨hG, hΓ⟩ := stdGauss_isJointCenteredGaussian n t
    have hcond := gaussian_condExp_X_given_Y hX hY hG hΓ Matrix.PosDef.one
    have hmeas_set : MeasurableSet {z : E n × E n | stdGaussV₂ t z = orthY p Prod.fst z} := by
      have hv2m : Measurable (stdGaussV₂ (n := n) t) := by
        have heq : (stdGaussV₂ (n := n) t : E n × E n → E n) =
            fun z => z.1 - Real.tanh (2 * t) • z.2 := by
          funext z; exact stdGaussV₂_apply t z
        rw [heq]
        exact continuous_fst.measurable.sub
          ((continuous_const (y := Real.tanh (2 * t))).smul continuous_snd).measurable
      have hpm : Measurable (projY p Prod.fst) := by
        rw [projY_def]; exact stronglyMeasurable_condExp.measurable.mono (mSnd_le n) le_rfl
      have horthm : Measurable (orthY p Prod.fst) := by
        have heq : orthY p Prod.fst = fun z => z.1 - projY p Prod.fst z :=
          funext fun z => orthY_apply p Prod.fst z
        rw [heq]; exact continuous_fst.measurable.sub hpm
      exact measurableSet_eq_fun hv2m horthm
    have hv2_orth : stdGaussV₂ t =ᵐ[p] orthY p Prod.fst := by
      change ∀ᵐ z ∂((stdGaussProd n).map fun ω => (stdGaussX t ω, stdGaussY t ω)),
        stdGaussV₂ t z = orthY p Prod.fst z
      rw [ae_map_iff hZ.aemeasurable hmeas_set]
      filter_upwards [hproj_ae, hcond] with ω h1 h2
      have h1' : projY p Prod.fst (stdGaussX t ω, stdGaussY t ω) =
          (stdGaussProd n)[stdGaussX t | sigmaGen (stdGaussY t)] ω := h1
      rw [orthY_apply, stdGaussV₂_apply, h1', h2]
      congr 1
      ext i
      simp
    exact hv2_orth.trans (l2Cost_ocd_vel₂_ae_eq hfst_lp hsnd_lp).symm

/-- Counterexample refuting the literal positive sign in the weak-form Vlasov equation: there
exists a smooth compactly supported test function `g ∈ C_c^∞(ℝ × ℝ)` for which the positive-sign
weak-form identity fails along the 1D standard Gaussian `L²`-OCD flow at `t = 1`. -/
theorem vlasov_literal_sign_false :
    ∃ g : E 1 × E 1 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      deriv (fun s => ∫ z, g z ∂jointLaw (stdGaussProd 1) stdGaussX stdGaussY s) 1 ≠
        ∫ z, (⟪gradX g z,
            orthX (jointLaw (stdGaussProd 1) stdGaussX stdGaussY 1) (gradX l2Cost) z⟫_ℝ +
          ⟪gradY g z,
            orthY (jointLaw (stdGaussProd 1) stdGaussX stdGaussY 1) (gradY l2Cost) z⟫_ℝ)
          ∂jointLaw (stdGaussProd 1) stdGaussX stdGaussY 1 := by
  have : IsProbabilityMeasure (stdGaussProd 1) := isProbabilityMeasure_stdGaussProd 1
  have hsol := stdGauss_IsL2OCDSolution 1
  let P := stdGaussProd 1
  let p₁ := jointLaw P stdGaussX stdGaussY 1
  let θ : ℝ := Real.tanh 2
  have hZ1 : Measurable fun ω => (stdGaussX (n := 1) 1 ω, stdGaussY (n := 1) 1 ω) :=
    (hsol.reg.measurable_X 1 zero_le_one).prodMk (hsol.reg.measurable_Y 1 zero_le_one)
  have : IsProbabilityMeasure p₁ := by
    dsimp only [p₁]; rw [jointLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hZ1.aemeasurable).mpr inferInstance
  have hpair_cont : Continuous fun z : E 1 × E 1 => (stdGaussV₁ 1 z, stdGaussV₂ 1 z) := by
    have heq : (fun z : E 1 × E 1 => (stdGaussV₁ 1 z, stdGaussV₂ 1 z)) =
        fun z => (z.2 - Real.tanh (2 * 1) • z.1, z.1 - Real.tanh (2 * 1) • z.2) := by
      funext z; simp [stdGaussV₁_apply, stdGaussV₂_apply]
    rw [heq]
    have hc1 : Continuous (Prod.fst : E 1 × E 1 → E 1) := continuous_fst
    have hc2 : Continuous (Prod.snd : E 1 × E 1 → E 1) := continuous_snd
    have hcθ : Continuous fun _ : E 1 × E 1 => Real.tanh (2 * 1) := continuous_const
    exact (hc2.sub (hcθ.smul hc1)).prodMk (hc1.sub (hcθ.smul hc2))
  have hderiv_eq : ∀ g : E 1 × E 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      deriv (fun s => ∫ z, g z ∂jointLaw P stdGaussX stdGaussY s) 1 =
        ∫ z, (⟪gradX g z, stdGaussV₁ 1 z⟫_ℝ + ⟪gradY g z, stdGaussV₂ 1 z⟫_ℝ) ∂p₁ ∧
      (∫ z, (⟪gradX g z, orthX p₁ (gradX l2Cost) z⟫_ℝ +
          ⟪gradY g z, orthY p₁ (gradY l2Cost) z⟫_ℝ) ∂p₁) =
        -(∫ z, (⟪gradX g z, stdGaussV₁ 1 z⟫_ℝ + ⟪gradY g z, stdGaussV₂ 1 z⟫_ℝ) ∂p₁) := by
    intro g hg hgc
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hd := hasDerivAt_integral_comp_prod hsol.reg hg1 hgc zero_lt_one
    have hfun_eq : (fun s => ∫ z, g z ∂jointLaw P stdGaussX stdGaussY s) =ᶠ[𝓝 (1 : ℝ)]
        fun s => ∫ ω, g (stdGaussX s ω, stdGaussY s ω) ∂P := by
      filter_upwards [Ici_mem_nhds zero_lt_one] with s hs
      have hZs := (hsol.reg.measurable_X s hs).prodMk (hsol.reg.measurable_Y s hs)
      rw [jointLaw_def]
      exact integral_map hZs.aemeasurable hg1.continuous.aestronglyMeasurable
    have hcont_v : Continuous fun z : E 1 × E 1 =>
        ⟪gradX g z, stdGaussV₁ 1 z⟫_ℝ + ⟪gradY g z, stdGaussV₂ 1 z⟫_ℝ := by
      have heq : (fun z : E 1 × E 1 =>
          ⟪gradX g z, stdGaussV₁ 1 z⟫_ℝ + ⟪gradY g z, stdGaussV₂ 1 z⟫_ℝ) =
          fun z => fderiv ℝ g z (stdGaussV₁ 1 z, stdGaussV₂ 1 z) := funext fun z =>
        (fderiv_prod_eq_inner_gradX_add_gradY (hg1.differentiable one_ne_zero z) _ _).symm
      rw [heq]; exact (hg1.continuous_fderiv one_ne_zero).clm_apply hpair_cont
    have hmap_int : ∫ z, (⟪gradX g z, stdGaussV₁ 1 z⟫_ℝ + ⟪gradY g z, stdGaussV₂ 1 z⟫_ℝ) ∂p₁ =
        ∫ ω, (⟪gradX g (stdGaussX 1 ω, stdGaussY 1 ω),
            stdGaussV₁ 1 (stdGaussX 1 ω, stdGaussY 1 ω)⟫_ℝ +
          ⟪gradY g (stdGaussX 1 ω, stdGaussY 1 ω),
            stdGaussV₂ 1 (stdGaussX 1 ω, stdGaussY 1 ω)⟫_ℝ) ∂P := by
      dsimp only [p₁]; rw [jointLaw_def]
      exact integral_map hZ1.aemeasurable hcont_v.aestronglyMeasurable
    refine ⟨(hd.congr_of_eventuallyEq hfun_eq).deriv.trans hmap_int.symm, ?_⟩
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hsol.vel₁_eq 1 zero_le_one, hsol.vel₂_eq 1 zero_le_one] with z hz1 hz2
    have h1 : orthX p₁ (gradX l2Cost) z = -stdGaussV₁ 1 z := by rw [hz1, neg_neg]
    have h2 : orthY p₁ (gradY l2Cost) z = -stdGaussV₂ 1 z := by rw [hz2, neg_neg]
    rw [h1, h2, inner_neg_right, inner_neg_right]; ring
  let bump₀ : ContDiffBump (0 : E 1 × E 1) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hbump_cd : ContDiff ℝ (⊤ : ℕ∞) (bump₀ : E 1 × E 1 → ℝ) := bump₀.contDiff
  have hbump_cs : HasCompactSupport (bump₀ : E 1 × E 1 → ℝ) := bump₀.hasCompactSupport
  have hfderiv_cs :
      HasCompactSupport (fun z : E 1 × E 1 => ‖fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) z‖) := by
    refine (HasCompactSupport.of_support_subset_isCompact hbump_cs fun z hz => ?_).norm
    by_contra hnot
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    exact hz (by rw [hnot.fderiv_eq]; simp)
  obtain ⟨M₀, hM₀⟩ := ((hbump_cd.continuous_fderiv (by simp)).norm).bounded_above_of_compact_support
    hfderiv_cs
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ z : E 1 × E 1, ‖fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) z‖ ≤ M := fun z => by
    have := hM₀ z; rw [norm_norm] at this; exact this.trans (le_max_left _ _)
  let q : E 1 × E 1 → ℝ := fun z => z.1 0 * z.2 0
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)
  let gSeq : ℕ → E 1 × E 1 → ℝ := fun k z => q z * bump₀ ((((k : ℝ) + 1)⁻¹) • z)
  have hgSeq_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (gSeq k) := fun k =>
    hq_cd.mul (hbump_cd.comp (f := fun z : E 1 × E 1 => (((k : ℝ) + 1)⁻¹) • z)
      ((contDiff_const (c := ((k : ℝ) + 1)⁻¹)).smul contDiff_id))
  have hgSeq_cs : ∀ k, HasCompactSupport (gSeq k) := fun k => by
    have hR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact (hbump_cs.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero hR.ne'))).mul_left
  let F : ℕ → E 1 × E 1 → ℝ := fun k z =>
    ⟪gradX (gSeq k) z, stdGaussV₁ 1 z⟫_ℝ + ⟪gradY (gSeq k) z, stdGaussV₂ 1 z⟫_ℝ
  let F_lim : E 1 × E 1 → ℝ := fun z => z.1 0 ^ 2 + z.2 0 ^ 2 - 2 * θ * (z.1 0 * z.2 0)
  have hF_formula : ∀ k z,
      F k z = bump₀ ((((k : ℝ) + 1)⁻¹) • z) * F_lim z +
        q z * (((k : ℝ) + 1)⁻¹ *
          fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) ((((k : ℝ) + 1)⁻¹) • z)
            (stdGaussV₁ 1 z, stdGaussV₂ 1 z)) := by
    intro k z
    have hq_diff : HasFDerivAt q
        (z.2 0 • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
            (ContinuousLinearMap.fst ℝ (E 1) (E 1))) +
          z.1 0 • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
            (ContinuousLinearMap.snd ℝ (E 1) (E 1)))) z := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (E 1) (E 1))).hasFDerivAt (x := z)
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (E 1) (E 1))).hasFDerivAt (x := z)
      have hmul : HasFDerivAt (fun w : E 1 × E 1 => w.1 0 * w.2 0)
          (z.1 0 • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
              (ContinuousLinearMap.snd ℝ (E 1) (E 1))) +
            z.2 0 • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
              (ContinuousLinearMap.fst ℝ (E 1) (E 1)))) z :=
        h1.fun_mul h2
      simpa [q, add_comm] using hmul
    let Rinv : ℝ := ((k : ℝ) + 1)⁻¹
    have hχ_diff : HasFDerivAt (fun w : E 1 × E 1 => bump₀ (Rinv • w))
        ((fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (Rinv • z)).comp
          (Rinv • ContinuousLinearMap.id ℝ (E 1 × E 1))) z :=
      ((hbump_cd.differentiable (by simp) (Rinv • z)).hasFDerivAt).comp z
        (Rinv • ContinuousLinearMap.id ℝ (E 1 × E 1)).hasFDerivAt
    have hF_eq : F k z = fderiv ℝ (gSeq k) z (stdGaussV₁ 1 z, stdGaussV₂ 1 z) :=
      (fderiv_prod_eq_inner_gradX_add_gradY ((hgSeq_cd k).differentiable (by simp) z) _ _).symm
    have hg_diff : HasFDerivAt (gSeq k)
        (q z • ((fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (Rinv • z)).comp
            (Rinv • ContinuousLinearMap.id ℝ (E 1 × E 1))) +
          bump₀ (Rinv • z) •
            (z.2 0 • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
                (ContinuousLinearMap.fst ℝ (E 1) (E 1))) +
              z.1 0 • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
                (ContinuousLinearMap.snd ℝ (E 1) (E 1))))) z :=
      hq_diff.fun_mul hχ_diff
    rw [hF_eq, hg_diff.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul,
      stdGaussV₁_apply, stdGaussV₂_apply, map_smul, F_lim, θ, mul_one, Rinv]
    change q z * (((k : ℝ) + 1)⁻¹ *
        fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (((k : ℝ) + 1)⁻¹ • z)
          (z.2 - Real.tanh 2 • z.1, z.1 - Real.tanh 2 • z.2)) +
      bump₀ (((k : ℝ) + 1)⁻¹ • z) *
        (z.2 0 * (z.2 0 - Real.tanh 2 * z.1 0) + z.1 0 * (z.1 0 - Real.tanh 2 * z.2 0)) =
      bump₀ (((k : ℝ) + 1)⁻¹ • z) * (z.1 0 ^ 2 + z.2 0 ^ 2 - 2 * Real.tanh 2 * (z.1 0 * z.2 0)) +
      q z * (((k : ℝ) + 1)⁻¹ *
        fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (((k : ℝ) + 1)⁻¹ • z)
          (z.2 - Real.tanh 2 • z.1, z.1 - Real.tanh 2 • z.2))
    ring
  have hnorm_sq_int : Integrable (fun z : E 1 × E 1 => ‖z‖ ^ 2) p₁ := by
    have hfst : MemLp (Prod.fst : E 1 × E 1 → E 1) 2 p₁ := by
      dsimp only [p₁]; rw [jointLaw_def]
      exact (memLp_map_measure_iff continuous_fst.aestronglyMeasurable hZ1.aemeasurable).mpr
        (hsol.reg.memLp_X 1 zero_le_one)
    have hsnd : MemLp (Prod.snd : E 1 × E 1 → E 1) 2 p₁ := by
      dsimp only [p₁]; rw [jointLaw_def]
      exact (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hZ1.aemeasurable).mpr
        (hsol.reg.memLp_Y 1 zero_le_one)
    have hnorm_lp : MemLp (fun z : E 1 × E 1 => ‖z‖) 2 p₁ := by
      refine (hfst.norm.add hsnd.norm).mono' continuous_norm.aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (norm_nonneg z), Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hmul : Integrable (fun z : E 1 × E 1 => ‖z‖ * ‖z‖) p₁ :=
      hnorm_lp.integrable_mul hnorm_lp
    simpa [pow_two] using hmul
  let bound : E 1 × E 1 → ℝ := fun z => (4 + 6 * M) * ‖z‖ ^ 2
  have hθ_abs : |θ| ≤ 1 := abs_le.mpr ⟨(neg_one_lt_tanh_aux 2).le, (Real.tanh_lt_one 2).le⟩
  have hF_bound : ∀ k, ∀ᵐ z ∂p₁, ‖F k z‖ ≤ bound z := fun k => by
    filter_upwards with z
    rw [hF_formula k z]
    have hz1 : |z.1 0| ≤ ‖z‖ := by
      have h1 : |z.1 0| ≤ ‖z.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0
      exact h1.trans (norm_fst_le z)
    have hz2 : |z.2 0| ≤ ‖z‖ := by
      have h2 : |z.2 0| ≤ ‖z.2‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 0
      exact h2.trans (norm_snd_le z)
    have hq_le : |q z| ≤ ‖z‖ ^ 2 := by
      rw [show q z = z.1 0 * z.2 0 from rfl, abs_mul, sq]
      exact mul_le_mul hz1 hz2 (abs_nonneg _) (norm_nonneg z)
    have hFlim_le : |F_lim z| ≤ 4 * ‖z‖ ^ 2 := by
      have h1 : |z.1 0 ^ 2| ≤ ‖z‖ ^ 2 := by
        rw [abs_pow]; nlinarith [abs_nonneg (z.1 0), norm_nonneg z]
      have h2 : |z.2 0 ^ 2| ≤ ‖z‖ ^ 2 := by
        rw [abs_pow]; nlinarith [abs_nonneg (z.2 0), norm_nonneg z]
      have h3 : |2 * θ * (z.1 0 * z.2 0)| ≤ 2 * ‖z‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul (by linarith) hq_le (abs_nonneg _) (by norm_num)
      calc |F_lim z| ≤ |z.1 0 ^ 2 + z.2 0 ^ 2| + |2 * θ * (z.1 0 * z.2 0)| := abs_sub _ _
        _ ≤ |z.1 0 ^ 2| + |z.2 0 ^ 2| + |2 * θ * (z.1 0 * z.2 0)| := by
            linarith [abs_add_le (z.1 0 ^ 2) (z.2 0 ^ 2)]
        _ ≤ 4 * ‖z‖ ^ 2 := by linarith
    have hterm1 : |bump₀ ((((k : ℝ) + 1)⁻¹) • z) * F_lim z| ≤ 4 * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg bump₀.nonneg]
      calc bump₀ ((((k : ℝ) + 1)⁻¹) • z) * |F_lim z|
          ≤ 1 * (4 * ‖z‖ ^ 2) := mul_le_mul bump₀.le_one hFlim_le (abs_nonneg _) zero_le_one
        _ = 4 * ‖z‖ ^ 2 := one_mul _
    have hterm2 : |q z * (((k : ℝ) + 1)⁻¹ *
        fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) ((((k : ℝ) + 1)⁻¹) • z)
          (stdGaussV₁ 1 z, stdGaussV₂ 1 z))| ≤ 6 * M * ‖z‖ ^ 2 := by
      let R : ℝ := (k : ℝ) + 1
      have hR_pos : 0 < R := by positivity
      by_cases hdist : 3 ≤ ‖R⁻¹ • z‖
      · have hnot : R⁻¹ • z ∉ tsupport (bump₀ : E 1 × E 1 → ℝ) := by
          rw [bump₀.tsupport_eq, Metric.mem_closedBall, dist_zero_right]
          change ¬‖R⁻¹ • z‖ ≤ 2; linarith
        rw [notMem_tsupport_iff_eventuallyEq] at hnot
        have hf0 : fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (R⁻¹ • z) = 0 := by rw [hnot.fderiv_eq]; simp
        simp only [R] at hf0
        rw [hf0]
        simp only [zero_apply, mul_zero, abs_zero]
        positivity
      · have hdist' : ‖R⁻¹ • z‖ < 3 := lt_of_not_ge hdist
        have hRinv_z : R⁻¹ * ‖z‖ ≤ 3 := by
          have := hdist'.le
          rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)] at this
        have hv_norm : ‖(stdGaussV₁ 1 z, stdGaussV₂ 1 z)‖ ≤ 2 * ‖z‖ := by
          have hv1 : ‖stdGaussV₁ 1 z‖ ≤ 2 * ‖z‖ := by
            rw [stdGaussV₁_apply, mul_one]
            calc ‖z.2 - θ • z.1‖ ≤ ‖z.2‖ + |θ| * ‖z.1‖ := by
                  simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le z.2 (θ • z.1)
              _ ≤ ‖z‖ + 1 * ‖z‖ := add_le_add (norm_snd_le z)
                  (mul_le_mul hθ_abs (norm_fst_le z) (norm_nonneg _) zero_le_one)
              _ = 2 * ‖z‖ := by ring
          have hv2 : ‖stdGaussV₂ 1 z‖ ≤ 2 * ‖z‖ := by
            rw [stdGaussV₂_apply, mul_one]
            calc ‖z.1 - θ • z.2‖ ≤ ‖z.1‖ + |θ| * ‖z.2‖ := by
                  simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le z.1 (θ • z.2)
              _ ≤ ‖z‖ + 1 * ‖z‖ := add_le_add (norm_fst_le z)
                  (mul_le_mul hθ_abs (norm_snd_le z) (norm_nonneg _) zero_le_one)
              _ = 2 * ‖z‖ := by ring
          exact max_le hv1 hv2
        have hfd_le : |fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (R⁻¹ • z)
            (stdGaussV₁ 1 z, stdGaussV₂ 1 z)| ≤ M * (2 * ‖z‖) :=
          ((fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (R⁻¹ • z)).le_opNorm _).trans
            (mul_le_mul (hM_bound _) hv_norm (norm_nonneg _) hM_nn)
        change |q z * (R⁻¹ * fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (R⁻¹ • z)
          (stdGaussV₁ 1 z, stdGaussV₂ 1 z))| ≤ 6 * M * ‖z‖ ^ 2
        rw [abs_mul (q z), abs_mul R⁻¹, abs_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        calc |q z| * (R⁻¹ * |fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) (R⁻¹ • z)
              (stdGaussV₁ 1 z, stdGaussV₂ 1 z)|)
            ≤ ‖z‖ ^ 2 * (R⁻¹ * (M * (2 * ‖z‖))) :=
              mul_le_mul hq_le (mul_le_mul_of_nonneg_left hfd_le (inv_nonneg.mpr hR_pos.le))
                (mul_nonneg (inv_nonneg.mpr hR_pos.le) (abs_nonneg _)) (sq_nonneg _)
          _ = (R⁻¹ * ‖z‖) * (2 * M * ‖z‖ ^ 2) := by ring
          _ ≤ 3 * (2 * M * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hRinv_z (by positivity)
          _ = 6 * M * ‖z‖ ^ 2 := by ring
    rw [Real.norm_eq_abs]
    calc |bump₀ ((((k : ℝ) + 1)⁻¹) • z) * F_lim z +
          q z * (((k : ℝ) + 1)⁻¹ *
            fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) ((((k : ℝ) + 1)⁻¹) • z)
              (stdGaussV₁ 1 z, stdGaussV₂ 1 z))|
        ≤ 4 * ‖z‖ ^ 2 + 6 * M * ‖z‖ ^ 2 := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = bound z := by simp [bound]; ring
  have hF_lim : ∀ᵐ z ∂p₁, Filter.Tendsto (fun k => F k z) Filter.atTop (nhds (F_lim z)) := by
    filter_upwards with z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖z‖)] with k hk
    have hR : ‖z‖ < (k : ℝ) + 1 := by
      have h1 : (Nat.ceil ‖z‖ : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk
      linarith [Nat.le_ceil ‖z‖]
    have hR_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hball : (((k : ℝ) + 1)⁻¹) • z ∈ Metric.ball (0 : E 1 × E 1) bump₀.rIn := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      change ((k : ℝ) + 1)⁻¹ * ‖z‖ < 1
      rwa [inv_mul_lt_one₀ hR_pos]
    have hb1 := bump₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
    have hfd0 : fderiv ℝ (bump₀ : E 1 × E 1 → ℝ) ((((k : ℝ) + 1)⁻¹) • z) = 0 := by
      rw [(bump₀.eventuallyEq_one_of_mem_ball hball).fderiv_eq]
      exact fderiv_const_apply (1 : ℝ)
    rw [hF_formula k z, hb1, hfd0]; simp
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) p₁ := fun k => by
    have hgk1 : ContDiff ℝ 1 (gSeq k) := (hgSeq_cd k).of_le (by simp)
    have heq : F k = fun z => fderiv ℝ (gSeq k) z (stdGaussV₁ 1 z, stdGaussV₂ 1 z) :=
      funext fun z =>
        (fderiv_prod_eq_inner_gradX_add_gradY (hgk1.differentiable one_ne_zero z) _ _).symm
    rw [heq]
    exact ((hgk1.continuous_fderiv one_ne_zero).clm_apply hpair_cont).aestronglyMeasurable
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas
    (hnorm_sq_int.const_mul (4 + 6 * M)) hF_bound hF_lim
  have hlim_val : ∫ z, F_lim z ∂p₁ = 2 * (1 - θ ^ 2) := by
    have hcont_lim : Continuous F_lim := by
      have h1 : Continuous (fun z : E 1 × E 1 => z.1 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_fst
      have h2 : Continuous (fun z : E 1 × E 1 => z.2 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd
      exact ((h1.pow 2).add (h2.pow 2)).sub (continuous_const.mul (h1.mul h2))
    dsimp only [p₁]; rw [jointLaw_def, integral_map hZ1.aemeasurable hcont_lim.aestronglyMeasurable]
    obtain ⟨hG, hΓ⟩ := stdGauss_isJointCenteredGaussian 1 1
    obtain ⟨hXX, hYY, hXY⟩ := integral_coord_mul_of_isJointCenteredGaussian
      (hsol.reg.measurable_X 1 zero_le_one) (hsol.reg.measurable_Y 1 zero_le_one) hG hΓ 0 0
    have hlpX : MemLp (fun ω => stdGaussX (n := 1) 1 ω 0) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (hsol.reg.memLp_X 1 zero_le_one)
    have hlpY : MemLp (fun ω => stdGaussY (n := 1) 1 ω 0) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (hsol.reg.memLp_Y 1 zero_le_one)
    have hiX : Integrable (fun ω => stdGaussX (n := 1) 1 ω 0 ^ 2) P := by
      have h : Integrable (fun ω => stdGaussX (n := 1) 1 ω 0 * stdGaussX (n := 1) 1 ω 0) P :=
        hlpX.integrable_mul hlpX
      simpa [sq] using h
    have hiY : Integrable (fun ω => stdGaussY (n := 1) 1 ω 0 ^ 2) P := by
      have h : Integrable (fun ω => stdGaussY (n := 1) 1 ω 0 * stdGaussY (n := 1) 1 ω 0) P :=
        hlpY.integrable_mul hlpY
      simpa [sq] using h
    have hiXY : Integrable
        (fun ω => 2 * θ * (stdGaussX (n := 1) 1 ω 0 * stdGaussY (n := 1) 1 ω 0)) P :=
      (hlpX.integrable_mul hlpY).const_mul (2 * θ)
    have hiXY_add : Integrable
        (fun ω => stdGaussX (n := 1) 1 ω 0 ^ 2 + stdGaussY (n := 1) 1 ω 0 ^ 2) P :=
      hiX.add hiY
    simp only [F_lim]
    rw [integral_sub hiXY_add hiXY, integral_add hiX hiY, integral_const_mul]
    have hXX' : ∫ ω, stdGaussX (n := 1) 1 ω 0 ^ 2 ∂P = 1 := by simpa [sq] using hXX
    have hYY' : ∫ ω, stdGaussY (n := 1) 1 ω 0 ^ 2 ∂P = 1 := by simpa [sq] using hYY
    have hXY' : ∫ ω, stdGaussX (n := 1) 1 ω 0 * stdGaussY (n := 1) 1 ω 0 ∂P = θ := by
      simpa [θ] using hXY
    rw [hXX', hYY', hXY']; ring
  have hlim_pos : 0 < ∫ z, F_lim z ∂p₁ := by
    rw [hlim_val]; nlinarith [Real.tanh_lt_one 2, neg_one_lt_tanh_aux 2]
  obtain ⟨k, hk⟩ := (htend.eventually (Ioi_mem_nhds hlim_pos)).exists
  refine ⟨gSeq k, hgSeq_cd k, hgSeq_cs k, ?_⟩
  obtain ⟨hL, hR⟩ := hderiv_eq (gSeq k) (hgSeq_cd k) (hgSeq_cs k)
  rw [hL, hR]
  intro heq
  have : ∫ z, F k z ∂p₁ = -(∫ z, F k z ∂p₁) := heq
  linarith

end Papers.arxiv_2410_08060
