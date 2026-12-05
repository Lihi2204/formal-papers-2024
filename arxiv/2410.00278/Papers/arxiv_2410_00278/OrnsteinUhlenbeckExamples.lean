module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.ChangeOfVariables
public import Papers.arxiv_2410_00278.GeneralWeightsLemma
public import Papers.arxiv_2410_00278.GreenKubo
public import Papers.arxiv_2410_00278.HalfEinsteinBias
public import Papers.arxiv_2410_00278.HalfEinsteinVariance
public import Papers.arxiv_2410_00278.OrnsteinUhlenbeckDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exact 1D Ornstein–Uhlenbeck Calculations, Table C.1 Instantiations, and Discrepancy Witnesses

This module formalizes Appendix C.1 (`\label{appendix:weight_num_ill}` and
`\label{table:weights_num_illustration}`) of `arXiv:2410.00278v1` for the canonical stationary
one-dimensional Ornstein–Uhlenbeck diffusion `ouDiffusion` under standard Lean axioms, together
with explicit counterexample witnesses on `ouDiffusion` documenting the sharp boundary conditions
for Proposition 2.4 (`\eqref{eq:prop_HE_bias_statement}`) and Lemma A.1 (`\eqref{eq:statement}`):

1. **Exact 1D OU two-point and four-point (Isserlis) correlations**:
   `integral_ouTraj_one_mul` and `isserlis_ouTraj_one` for `ouTraj 1`.
2. **Exact Green–Kubo and half-Einstein bias and variance formulas**:
   `expect_gkEstimator_ou_sub`, `variance_gkEstimator_ou_eq`, `expect_heSingle_ou_sub_eq`, and
   `variance_heSingle_ou_eq` via `ouHeVarKernel`.
3. **Table C.1 lag-weight instantiations**:
   `ouDiffusion_heEstimator_table_props` and `ouDiffusion_table_weights_bias_and_variance`
   instantiating Propositions 2.4 and 2.6 for all seven weights in
   `\label{table:weights_num_illustration}`.
4. **Sharpness counterexamples on `ouDiffusion`**:
   `counterexample_prop_bias_gen_standard_HE`,
   `counterexample_regularity_asym_var_second_moment_of_K_gt_one`, and
   `counterexample_regularity_asym_var_prefactor`.

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Appendix C.1 (`\label{appendix:weight_num_ill}`,
  `\label{table:weights_num_illustration}`, lines 2354–2449), Section 2
  (`\eqref{eq:prop_HE_bias_statement}`, line 748), and Appendix A (`\eqref{eq:statement}`,
  line 1956).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set Polynomial TauCeti TauCeti.Probability
  TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Hermite $L^2$/$L^4$ identities and two-point OU correlations -/

section BasicOUIdentities

private lemma toLp_ouHermiteOne_eq :
    memLpZero_ouHermiteOne.to_two.memLp.toLp ouHermiteOne = gaussianHermiteHilbertBasis ℝ 1 :=
  Lp.ext_iff.mpr <| (memLpZero_ouHermiteOne.to_two.memLp.coeFn_toLp.and
    (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 1)).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2]

private lemma toLp_ouHermiteTwo_eq :
    memLpZero_ouHermiteTwo.to_two.memLp.toLp ouHermiteTwo = gaussianHermiteHilbertBasis ℝ 2 :=
  Lp.ext_iff.mpr <| (memLpZero_ouHermiteTwo.to_two.memLp.coeFn_toLp.and
    (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 2)).mono fun _ ⟨h1, h2⟩ ↦ by
      rw [h1, h2, hermite_add_two 0, hermite_one, hermite_zero]; simp [Nat.factorial_two]; ring

private lemma ouTraj_memLp_four (t : ℝ≥0) : MemLp (ouTraj 1 t) 4 ouSampleMeasure :=
  ((hasLaw_ouTraj one_pos t).memLp_comp memLpZero_ouHermiteOne.memLp).ae_eq
    (.of_forall fun ω ↦ ouHermiteOne_apply (ouTraj 1 t ω))

private lemma integral_pow_four_ouTraj (t : ℝ≥0) :
    ∫ ω, (ouTraj 1 t ω) ^ 4 ∂ouSampleMeasure = 3 := by
  have h1 := (hasLaw_ouTraj one_pos t).integral_comp
    ((continuous_pow 4).aestronglyMeasurable (μ := gaussianReal 0 1))
  have h4 := integral_sub_pow_four_gaussianReal 0 1
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
  exact h1.trans h4

private lemma abs_prod_four_le_avg_pow_four (a b c d : ℝ) :
    |a * b * c * d| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have h4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
  have h12 : 2 * (|a| * |b|) ^ 2 ≤ |a| ^ 4 + |b| ^ 4 := by
    nlinarith [sq_nonneg (|a| ^ 2 - |b| ^ 2)]
  have h34 : 2 * (|c| * |d|) ^ 2 ≤ |c| ^ 4 + |d| ^ 4 := by
    nlinarith [sq_nonneg (|c| ^ 2 - |d| ^ 2)]
  have hmid : 2 * (|a| * |b| * (|c| * |d|)) ≤ (|a| * |b|) ^ 2 + (|c| * |d|) ^ 2 := by
    nlinarith [sq_nonneg (|a| * |b| - |c| * |d|)]
  rw [abs_mul, abs_mul, abs_mul]
  have hrew : |a| * |b| * |c| * |d| = |a| * |b| * (|c| * |d|) := by ring
  rw [hrew, ← h4 a, ← h4 b, ← h4 c, ← h4 d]
  linarith

private lemma integrable_prod_four_ouTraj (t₁ t₂ t₃ t₄ : ℝ≥0) :
    Integrable (fun ω ↦ ouTraj 1 t₁ ω * ouTraj 1 t₂ ω * ouTraj 1 t₃ ω * ouTraj 1 t₄ ω)
      ouSampleMeasure := by
  have h4 (t : ℝ≥0) : Integrable (fun ω ↦ (ouTraj 1 t ω) ^ 4) ouSampleMeasure :=
    (integrable_pow_four_iff_memLp_four (ouTraj_memLp_four t).aestronglyMeasurable).mpr
      (ouTraj_memLp_four t)
  have hm (t : ℝ≥0) : Measurable (ouTraj 1 t) :=
    ((stronglyAdapted_ouTraj 1 t).mono (ouFiltration.le t)).measurable
  refine ((((h4 t₁).add (h4 t₂)).add (h4 t₃)).add (h4 t₄)).div_const 4 |>.mono'
    ((((hm t₁).mul (hm t₂)).mul (hm t₃)).mul (hm t₄)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_prod_four_le_avg_pow_four _ _ _ _

/-- Exact $L^4(\mathcal{N}(0, 1))$ squared norm of `ouHermiteOne`:
$\|\varphi_1\|_{L^4(\mathcal{N}(0, 1))}^2 = \sqrt{3}$. -/
theorem eLpNorm_ouHermiteOne_four_sq :
    (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 2 = Real.sqrt 3 := by
  have hint4 : Integrable (fun x : ℝ ↦ (ouHermiteOne x) ^ 4) (gaussianReal 0 1) :=
    (integrable_pow_four_iff_memLp_four memLpZero_ouHermiteOne.memLp.aestronglyMeasurable).mpr
      memLpZero_ouHermiteOne.memLp
  have h4 : (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 4 =
      ∫ x, (ouHermiteOne x) ^ 4 ∂gaussianReal 0 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)
      memLpZero_ouHermiteOne.memLp.aestronglyMeasurable, ENNReal.toReal_ofNat,
      ← ENNReal.toReal_rpow]
    have hpow : ((∫⁻ x, ‖ouHermiteOne x‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 1).toReal ^
        ((1 : ℝ) / 4)) ^ (4 : ℕ) =
        (∫⁻ x, ‖ouHermiteOne x‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 1).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
    have hl : ∫⁻ x, ‖ouHermiteOne x‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 1 =
        ∫⁻ x, ENNReal.ofReal ((ouHermiteOne x) ^ 4) ∂gaussianReal 0 1 := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        show |ouHermiteOne x| ^ (4 : ℝ) = (ouHermiteOne x) ^ 4 by
          rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
            show |ouHermiteOne x| ^ 4 = (|ouHermiteOne x| ^ 2) ^ 2 by ring, sq_abs]; ring]
    rw [hpow, hl, ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
      hint4.aestronglyMeasurable]
  have hv := integral_sub_pow_four_gaussianReal 0 1
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at hv
  rw [show (∫ x, (ouHermiteOne x) ^ 4 ∂gaussianReal 0 1) = 3 by
    simpa [ouHermiteOne_apply] using hv] at h4
  rw [← h4, show (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 4 =
      ((eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-- Fourth-moment integrability of the Poisson solution $G_1 = -\mathcal{L}^{-1}\varphi_1$ on
`ouDiffusion hγ`. -/
theorem memLp_four_poissonSol_ouHermiteOne {γ : ℝ} (hγ : 0 < γ) :
    MemLp (((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteOne.to_two : Lp ℝ 2 (gaussianReal 0 1)) : ℝ → ℝ) 4 (gaussianReal 0 1) := by
  have hae : (((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteOne.to_two : Lp ℝ 2 (gaussianReal 0 1)) : ℝ → ℝ) =ᵐ[gaussianReal 0 1]
      fun x ↦ γ⁻¹ * ouHermiteOne x := by
    rw [poissonSol_ouHermiteOne hγ]
    filter_upwards [Lp.coeFn_smul γ⁻¹ (gaussianHermiteHilbertBasis ℝ 1),
      coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 1] with x h1 h2
    simp [h1, h2]
  exact (memLpZero_ouHermiteOne.memLp.const_mul γ⁻¹).ae_eq hae.symm

/-- Exact two-point correlation $\mathbf{E}[X_s X_t] = e^{-|s - t|}$ of the unit-rate stationary
1D Ornstein–Uhlenbeck process. -/
theorem integral_ouTraj_one_mul_nnreal (s t : ℝ≥0) :
    ∫ ω, ouTraj 1 s ω * ouTraj 1 t ω ∂ouSampleMeasure = Real.exp (-|(s : ℝ) - (t : ℝ)|) := by
  have hle (a b : ℝ≥0) (hab : a ≤ b) :
      ∫ ω, ouTraj 1 a ω * ouTraj 1 b ω ∂ouSampleMeasure = Real.exp (-((b : ℝ) - (a : ℝ))) := by
    have h := (ouDiffusion one_pos).integral_traj_mul_eq_inner_semigroup hab
      memLpZero_ouHermiteOne.to_two.memLp memLpZero_ouHermiteOne.to_two.memLp
    simp only [ouDiffusion_traj, ouHermiteOne_apply, ouDiffusion_semigroup] at h
    rw [h, toLp_ouHermiteOne_eq, ouContractionSemigroup_gaussianHermiteHilbertBasis zero_le_one,
      inner_smul_right, (orthonormal_iff_ite.mp (gaussianHermiteHilbertBasis ℝ).orthonormal) 1 1]
    simp [NNReal.coe_sub hab]
  rcases le_total s t with hst | hts
  · rw [hle s t hst, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst)), neg_sub]
    congr 1; ring
  · rw [show (fun ω ↦ ouTraj 1 s ω * ouTraj 1 t ω) = fun ω ↦ ouTraj 1 t ω * ouTraj 1 s ω by
        funext ω; ring,
      hle t s hts, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]

/-- Real-time two-point correlation $\mathbf{E}[X_s X_t] = e^{-|s - t|}$ for $s, t \ge 0$. -/
theorem integral_ouTraj_one_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ ω, ouTraj 1 s.toNNReal ω * ouTraj 1 t.toNNReal ω ∂ouSampleMeasure =
      Real.exp (-|s - t|) := by
  rw [integral_ouTraj_one_mul_nnreal, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht]

/-- Exact bias of the $K = 1$ Green–Kubo estimator for the 1D OU process:
$\mathbf{E}[\widehat{\rho}^{\mathrm{GK}}_{1, T}] - 1 = -e^{-T}$. -/
theorem expect_gkEstimator_ou_sub {T : ℝ} (hT : 0 ≤ T) :
    (∫ ω, gkEstimator (fun (_ : Fin 1) ↦ ouTraj 1) ouHermiteOne ouHermiteOne T ω
        ∂ouSampleMeasure) - 1 = -Real.exp (-T) := by
  have hrep := (ouDiffusion one_pos).isIIDReplicas_one
  rw [show (fun (_ : Fin 1) ↦ ouTraj 1) = fun (_ : Fin 1) ↦ (ouDiffusion one_pos).traj by
      rw [ouDiffusion_traj one_pos],
    integral_gkEstimator_eq hrep memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two hT]
  have hcongr : (∫ t in (0 : ℝ)..T, ∫ ω, ouHermiteOne ((ouDiffusion one_pos).traj 0 ω) *
        ouHermiteOne ((ouDiffusion one_pos).traj t.toNNReal ω) ∂ouSampleMeasure) =
      ∫ t in (0 : ℝ)..T, Real.exp (-t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      have hcov := integral_ouTraj_one_mul le_rfl ht.1
      simp only [Real.toNNReal_zero] at hcov
      simp only [ouDiffusion_traj, ouHermiteOne_apply, hcov, zero_sub, abs_neg,
        abs_of_nonneg ht.1]
  rw [hcongr, show (∫ t in (0 : ℝ)..T, Real.exp (-t)) = 1 - Real.exp (-T) by
    have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-t)) t :=
      fun t _ ↦
        (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t)).neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable 0 T)]
    simp; ring]
  ring

end BasicOUIdentities

/-! ### 2. Isserlis four-point formula and exact Green–Kubo variance -/

section IsserlisAndGKVariance

private lemma isserlis_ouTraj_one_ordered {a b c d : ℝ≥0}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∫ ω, ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω * ouTraj 1 d ω ∂ouSampleMeasure =
      Real.exp (-|(a : ℝ) - b|) * Real.exp (-|(c : ℝ) - d|) +
        Real.exp (-|(a : ℝ) - c|) * Real.exp (-|(b : ℝ) - d|) +
        Real.exp (-|(a : ℝ) - d|) * Real.exp (-|(b : ℝ) - c|) := by
  have hm_f (t : ℝ≥0) : StronglyMeasurable[ouFiltration t] (ouTraj 1 t) :=
    stronglyAdapted_ouTraj 1 t
  have habc_sm : StronglyMeasurable[ouFiltration c]
      (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω) :=
    (((hm_f a).mono (ouFiltration.mono (hab.trans hbc))).mul
      ((hm_f b).mono (ouFiltration.mono hbc))).mul (hm_f c)
  have hab_sm : StronglyMeasurable[ouFiltration b] (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω) :=
    ((hm_f a).mono (ouFiltration.mono hab)).mul (hm_f b)
  -- Step 1: condition X_d on F_c
  have hcond_d : ouSampleMeasure[ouTraj 1 d | ouFiltration c] =ᵐ[ouSampleMeasure]
      fun ω ↦ Real.exp (-((d : ℝ) - (c : ℝ))) * ouTraj 1 c ω := by
    have hce := condExp_ouTraj one_pos hcd memLpZero_ouHermiteOne.to_two.memLp
    simp_rw [ouHermiteOne_apply] at hce
    refine hce.trans ?_
    rw [toLp_ouHermiteOne_eq, ouContractionSemigroup_gaussianHermiteHilbertBasis zero_le_one]
    have hae := (Lp.coeFn_smul (Real.exp (-1 * ((1 : ℕ) : ℝ) * ((d - c : ℝ≥0) : ℝ)))
      (gaussianHermiteHilbertBasis ℝ 1)).and (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 1)
    have hcomb : ((Real.exp (-1 * ((1 : ℕ) : ℝ) * ((d - c : ℝ≥0) : ℝ)) •
        gaussianHermiteHilbertBasis ℝ 1 : Lp ℝ 2 (gaussianReal 0 1)) : ℝ → ℝ) =ᵐ[gaussianReal 0 1]
        fun x ↦ Real.exp (-((d : ℝ) - (c : ℝ))) * x :=
      hae.mono fun x ⟨h1, h2⟩ ↦ by
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, hermite_one]
        dsimp only
        rw [aeval_X, Nat.factorial_one,
          Nat.cast_one, Real.sqrt_one, div_one, NNReal.coe_sub hcd, Algebra.algebraMap_self,
          RingHom.id_apply,
          show (-1 * (1 : ℝ) * ((d : ℝ) - c)) = -((d : ℝ) - c) by ring]
    exact ae_eq_comp_of_hasLaw (hasLaw_ouTraj one_pos c) hcomb
  have hstep1 : ∫ ω, ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω * ouTraj 1 d ω ∂ouSampleMeasure =
      Real.exp (-((d : ℝ) - (c : ℝ))) *
        ∫ ω, ouTraj 1 a ω * ouTraj 1 b ω * (ouTraj 1 c ω) ^ 2 ∂ouSampleMeasure := by
    have hmul : ouSampleMeasure[fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω * ouTraj 1 d ω |
        ouFiltration c] =ᵐ[ouSampleMeasure]
        fun ω ↦ (ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω) *
          ouSampleMeasure[ouTraj 1 d | ouFiltration c] ω := by
      have hpi : (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω * ouTraj 1 d ω) =
          (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω) * ouTraj 1 d := rfl
      rw [hpi]
      exact condExp_mul_of_stronglyMeasurable_left habc_sm
        (integrable_prod_four_ouTraj a b c d) ((ouTraj_memLp_four d).integrable (by norm_num))
    rw [← integral_condExp (ouFiltration.le c), integral_congr_ae hmul,
      integral_congr_ae (hcond_d.mono fun ω hω ↦
        congrArg (fun z ↦ (ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω) * z) hω),
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  -- Step 2: write X_c^2 = √2 φ_2(X_c) + 1 and condition φ_2(X_c) on F_b
  have hcond_c : ouSampleMeasure[fun ω ↦ ouHermiteTwo (ouTraj 1 c ω) | ouFiltration b]
      =ᵐ[ouSampleMeasure] fun ω ↦ Real.exp (-2 * ((c : ℝ) - (b : ℝ))) *
        ouHermiteTwo (ouTraj 1 b ω) := by
    refine (condExp_ouTraj one_pos hbc memLpZero_ouHermiteTwo.to_two.memLp).trans ?_
    rw [toLp_ouHermiteTwo_eq, ouContractionSemigroup_gaussianHermiteHilbertBasis zero_le_one]
    have hae := (Lp.coeFn_smul (Real.exp (-1 * ((2 : ℕ) : ℝ) * ((c - b : ℝ≥0) : ℝ)))
      (gaussianHermiteHilbertBasis ℝ 2)).and (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 2)
    have hcomb : ((Real.exp (-1 * ((2 : ℕ) : ℝ) * ((c - b : ℝ≥0) : ℝ)) •
        gaussianHermiteHilbertBasis ℝ 2 : Lp ℝ 2 (gaussianReal 0 1)) : ℝ → ℝ) =ᵐ[gaussianReal 0 1]
        fun x ↦ Real.exp (-2 * ((c : ℝ) - (b : ℝ))) * ouHermiteTwo x :=
      hae.mono fun x ⟨h1, h2⟩ ↦ by
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, hermite_add_two 0, hermite_one, hermite_zero]
        dsimp only
        rw [ouHermiteTwo_apply, NNReal.coe_sub hbc]
        simp [Nat.factorial_two]; ring
    exact ae_eq_comp_of_hasLaw (hasLaw_ouTraj one_pos b) hcomb
  have hint_ab : Integrable (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω) ouSampleMeasure :=
    ((ouTraj_memLp_four a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4) :
        MemLp _ 2 _).integrable_mul
      ((ouTraj_memLp_four b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4) : MemLp _ 2 _)
  have hint_abφ2 (r : ℝ≥0) :
      Integrable (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 r ω))
        ouSampleMeasure := by
    have heq : (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 r ω)) =
        fun ω ↦ (Real.sqrt 2)⁻¹ * (ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 r ω * ouTraj 1 r ω -
          ouTraj 1 a ω * ouTraj 1 b ω) := by
      funext ω; rw [ouHermiteTwo_apply]; ring
    rw [heq]; exact ((integrable_prod_four_ouTraj a b r r).sub hint_ab).const_mul _
  have hstep2 : ∫ ω, ouTraj 1 a ω * ouTraj 1 b ω * (ouTraj 1 c ω) ^ 2 ∂ouSampleMeasure =
      Real.sqrt 2 * Real.exp (-2 * ((c : ℝ) - (b : ℝ))) *
          (∫ ω, ouTraj 1 a ω * ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 b ω) ∂ouSampleMeasure) +
        Real.exp (-((b : ℝ) - (a : ℝ))) := by
    have hsplit : (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * (ouTraj 1 c ω) ^ 2) =
        fun ω ↦ Real.sqrt 2 * (ouTraj 1 a ω * ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 c ω)) +
          ouTraj 1 a ω * ouTraj 1 b ω := by
      funext ω; rw [ouHermiteTwo_apply]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hsplit, integral_add ((hint_abφ2 c).const_mul _) hint_ab, integral_const_mul,
      integral_ouTraj_one_mul_nnreal a b,
      abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hab)), neg_neg]
    have hmul : ouSampleMeasure[fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω *
        ouHermiteTwo (ouTraj 1 c ω) | ouFiltration b] =ᵐ[ouSampleMeasure]
        fun ω ↦ (ouTraj 1 a ω * ouTraj 1 b ω) *
          ouSampleMeasure[fun ω ↦ ouHermiteTwo (ouTraj 1 c ω) | ouFiltration b] ω := by
      have hpi : (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 c ω)) =
          (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω) * (fun ω ↦ ouHermiteTwo (ouTraj 1 c ω)) := rfl
      rw [hpi]
      exact condExp_mul_of_stronglyMeasurable_left hab_sm (hint_abφ2 c)
        ((hasLaw_ouTraj one_pos c).integrable_comp (memLpZero_ouHermiteTwo.memLp.integrable
          (by norm_num)))
    rw [← integral_condExp (ouFiltration.le b) (f := fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω *
        ouHermiteTwo (ouTraj 1 c ω)), integral_congr_ae hmul,
      integral_congr_ae (hcond_c.mono fun ω hω ↦
        congrArg (fun z ↦ (ouTraj 1 a ω * ouTraj 1 b ω) * z) hω)]
    have hf2 : (∫ ω, ouTraj 1 a ω * ouTraj 1 b ω *
        (Real.exp (-2 * ((c : ℝ) - (b : ℝ))) * ouHermiteTwo (ouTraj 1 b ω)) ∂ouSampleMeasure) =
        Real.exp (-2 * ((c : ℝ) - (b : ℝ))) *
          ∫ ω, ouTraj 1 a ω * ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 b ω) ∂ouSampleMeasure := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hf2, show (a : ℝ) - b = -((b : ℝ) - a) by ring]; ring
  -- Step 3: compute E[X_a * (X_b * φ_2(X_b))] via self-adjointness of ouContractionSemigroup
  let hfun : ℝ → ℝ := fun x ↦ x * ouHermiteTwo x
  have hh_mem : MemLp hfun 2 (gaussianReal 0 1) := by
    have h1 : MemLp (fun x : ℝ ↦ x ^ 3) 2 (gaussianReal 0 1) := by
      refine (memLp_two_iff_integrable_sq (continuous_pow 3).aestronglyMeasurable).mpr ?_
      simpa [← pow_mul] using integrable_pow_gaussianReal 0 1 6
    have heq : hfun = fun x : ℝ ↦ (Real.sqrt 2)⁻¹ * (x ^ 3 - x) := by
      funext x; dsimp only [hfun]; rw [ouHermiteTwo_apply]; ring
    rw [heq]
    exact ((h1.sub memLpZero_ouHermiteOne.to_two.memLp).const_mul (Real.sqrt 2)⁻¹).ae_eq
      (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; rw [ouHermiteOne_apply])
  have hstep3 : ∫ ω, ouTraj 1 a ω * ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 b ω) ∂ouSampleMeasure =
      Real.sqrt 2 * Real.exp (-((b : ℝ) - (a : ℝ))) := by
    have hcorr := (ouDiffusion one_pos).integral_traj_mul_eq_inner_semigroup hab
      memLpZero_ouHermiteOne.to_two.memLp hh_mem
    simp only [ouDiffusion_traj, ouHermiteOne_apply, ouDiffusion_semigroup, hfun] at hcorr
    rw [show (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 b ω)) =
        fun ω ↦ ouTraj 1 a ω * (ouTraj 1 b ω * ouHermiteTwo (ouTraj 1 b ω)) by funext _; ring,
      hcorr, ← ContinuousLinearMap.adjoint_inner_left, ← ContractionSemigroup.hilbertAdjoint_apply,
      hilbertAdjoint_ouContractionSemigroup, toLp_ouHermiteOne_eq,
      ouContractionSemigroup_gaussianHermiteHilbertBasis zero_le_one, real_inner_smul_left,
      L2.inner_def]
    have hint_ip : (∫ x, (hh_mem.toLp hfun x) * (gaussianHermiteHilbertBasis ℝ 1 x)
        ∂gaussianReal 0 1) = Real.sqrt 2 := by
      have hae := hh_mem.coeFn_toLp.and (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 1)
      rw [integral_congr_ae (hae.mono fun x ⟨hx1, hx2⟩ ↦ by
        dsimp only
        rw [hx1, hx2]
        dsimp only [hfun]
        rw [ouHermiteTwo_apply, hermite_one]
        rw [aeval_X, Nat.factorial_one,
          Nat.cast_one, Real.sqrt_one, div_one, Algebra.algebraMap_self, RingHom.id_apply]
        ring : (fun x ↦ hh_mem.toLp hfun x * gaussianHermiteHilbertBasis ℝ 1 x) =ᵐ[gaussianReal 0 1]
          fun x ↦ (Real.sqrt 2)⁻¹ * (x ^ 4 - x ^ 2)), integral_const_mul,
        integral_sub (integrable_pow_gaussianReal 0 1 4) (integrable_pow_gaussianReal 0 1 2)]
      have h4 := integral_sub_pow_four_gaussianReal 0 1
      have h2 := integral_sq_gaussianReal 0 1
      simp only [sub_zero, NNReal.coe_one, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0),
        add_zero] at h4 h2
      rw [h4, h2]
      have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [show (∫ x, inner ℝ (gaussianHermiteHilbertBasis ℝ 1 x) (hh_mem.toLp hfun x)
        ∂gaussianReal 0 1) =
        ∫ x, (hh_mem.toLp hfun x) * (gaussianHermiteHilbertBasis ℝ 1 x) ∂gaussianReal 0 1 from
      integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm]), hint_ip, NNReal.coe_sub hab]
    simp only [Nat.cast_one, neg_mul, one_mul, mul_comm (Real.sqrt 2)]
  -- Combine steps 1–3 and match the Isserlis sum
  rw [hstep1, hstep2, hstep3,
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hab)),
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hcd)),
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (hab.trans hbc))),
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (hbc.trans hcd))),
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (hab.trans (hbc.trans hcd)))),
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hbc))]
  simp only [neg_neg, ← Real.exp_add]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have he1 : -((d : ℝ) - c) + (-2 * ((c : ℝ) - b) + -((b : ℝ) - a)) =
      ((a : ℝ) - c) + ((b : ℝ) - d) := by ring
  have he2 : ((a : ℝ) - d) + ((b : ℝ) - c) = ((a : ℝ) - c) + ((b : ℝ) - d) := by ring
  have he3 : -((d : ℝ) - c) + -((b : ℝ) - a) = ((a : ℝ) - b) + ((c : ℝ) - d) := by ring
  have hterm1 : Real.exp (-((d : ℝ) - c)) *
      (Real.sqrt 2 * Real.exp (-2 * ((c : ℝ) - b)) * (Real.sqrt 2 * Real.exp (-((b : ℝ) - a)))) =
      2 * Real.exp (((a : ℝ) - c) + ((b : ℝ) - d)) := by
    rw [show Real.exp (-((d : ℝ) - c)) * (Real.sqrt 2 * Real.exp (-2 * ((c : ℝ) - b)) *
        (Real.sqrt 2 * Real.exp (-((b : ℝ) - a)))) =
      (Real.sqrt 2 * Real.sqrt 2) * (Real.exp (-((d : ℝ) - c)) *
        (Real.exp (-2 * ((c : ℝ) - b)) * Real.exp (-((b : ℝ) - a)))) by ring,
      hsq2, ← Real.exp_add, ← Real.exp_add, he1]
  have hterm2 : Real.exp (-((d : ℝ) - c)) * Real.exp (-((b : ℝ) - a)) =
      Real.exp (((a : ℝ) - b) + ((c : ℝ) - d)) := by
    rw [← Real.exp_add, he3]
  rw [mul_add, hterm1, hterm2, he2]
  ring

/-- **Isserlis four-point correlation theorem for `ouTraj 1`**: for any $t_1, t_2, t_3, t_4 \ge 0$,
$\mathbf{E}[X_{t_1} X_{t_2} X_{t_3} X_{t_4}] =
k(t_1 - t_2) k(t_3 - t_4) + k(t_1 - t_3) k(t_2 - t_4) + k(t_1 - t_4) k(t_2 - t_3)$
where $k(r) = e^{-|r|}$. -/
theorem isserlis_ouTraj_one (t₁ t₂ t₃ t₄ : ℝ≥0) :
    ∫ ω, ouTraj 1 t₁ ω * ouTraj 1 t₂ ω * ouTraj 1 t₃ ω * ouTraj 1 t₄ ω ∂ouSampleMeasure =
      Real.exp (-|(t₁ : ℝ) - t₂|) * Real.exp (-|(t₃ : ℝ) - t₄|) +
        Real.exp (-|(t₁ : ℝ) - t₃|) * Real.exp (-|(t₂ : ℝ) - t₄|) +
        Real.exp (-|(t₁ : ℝ) - t₄|) * Real.exp (-|(t₂ : ℝ) - t₃|) := by
  let P (a b c d : ℝ≥0) : Prop :=
    ∫ ω, ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω * ouTraj 1 d ω ∂ouSampleMeasure =
      Real.exp (-|(a : ℝ) - b|) * Real.exp (-|(c : ℝ) - d|) +
        Real.exp (-|(a : ℝ) - c|) * Real.exp (-|(b : ℝ) - d|) +
        Real.exp (-|(a : ℝ) - d|) * Real.exp (-|(b : ℝ) - c|)
  have h12 {a b c d} (h : P b a c d) : P a b c d := by
    dsimp only [P] at h ⊢
    rw [show (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω * ouTraj 1 d ω) =
        fun ω ↦ ouTraj 1 b ω * ouTraj 1 a ω * ouTraj 1 c ω * ouTraj 1 d ω by funext _; ring,
      h, abs_sub_comm (b : ℝ) a]; ring
  have h23 {a b c d} (h : P a c b d) : P a b c d := by
    dsimp only [P] at h ⊢
    rw [show (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω * ouTraj 1 d ω) =
        fun ω ↦ ouTraj 1 a ω * ouTraj 1 c ω * ouTraj 1 b ω * ouTraj 1 d ω by funext _; ring,
      h, abs_sub_comm (c : ℝ) b]; ring
  have h34 {a b c d} (h : P a b d c) : P a b c d := by
    dsimp only [P] at h ⊢
    rw [show (fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 c ω * ouTraj 1 d ω) =
        fun ω ↦ ouTraj 1 a ω * ouTraj 1 b ω * ouTraj 1 d ω * ouTraj 1 c ω by funext _; ring,
      h, abs_sub_comm (d : ℝ) c]; ring
  have hsort3 {a b c d} (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d) : P a b c d := by
    have h2 {x y z} (hax : a ≤ x) (hay : a ≤ y) (haz : a ≤ z) (hxy : x ≤ y) : P a x y z := by
      rcases le_total y z with hyz | hzy
      · exact isserlis_ouTraj_one_ordered hax hxy hyz
      · rcases le_total x z with hxz | hzx
        · exact h34 (isserlis_ouTraj_one_ordered hax hxz hzy)
        · exact h34 (h23 (isserlis_ouTraj_one_ordered haz hzx hxy))
    rcases le_total b c with hbc | hcb
    · exact h2 hab hac had hbc
    · exact h23 (h2 hac hab had hcb)
  change P t₁ t₂ t₃ t₄
  rcases le_total t₁ t₂ with h1 | h1
  · rcases le_total t₃ t₄ with h2 | h2
    · rcases le_total t₁ t₃ with h3 | h3
      · exact hsort3 h1 h3 (h3.trans h2)
      · exact h23 (h12 (h34 (h23 (hsort3 h2 h3 (h3.trans h1)))))
    · rcases le_total t₁ t₄ with h3 | h3
      · exact hsort3 h1 (h3.trans h2) h3
      · exact h34 (h23 (h12 (h34 (h23 (hsort3 h2 h3 (h3.trans h1))))))
  · rcases le_total t₃ t₄ with h2 | h2
    · rcases le_total t₂ t₃ with h3 | h3
      · exact h12 (hsort3 h1 h3 (h3.trans h2))
      · exact h12 (h23 (h12 (h34 (h23 (hsort3 h2 h3 (h3.trans h1))))))
    · rcases le_total t₂ t₄ with h3 | h3
      · exact h12 (hsort3 h1 (h3.trans h2) h3)
      · exact h12 (h34 (h23 (h12 (h34 (h23 (hsort3 h2 h3 (h3.trans h1)))))))

/-- Exact variance of the $K = 1$ Green–Kubo estimator for the 1D OU process:
$\mathrm{Var}(\widehat{\rho}^{\mathrm{GK}}_{1, T}) = 2T - 1 + e^{-2T}$. -/
theorem variance_gkEstimator_ou_eq {T : ℝ} (hT : 0 ≤ T) :
    variance (gkEstimator (fun (_ : Fin 1) ↦ ouTraj 1) ouHermiteOne ouHermiteOne T)
      ouSampleMeasure = 2 * T - 1 + Real.exp (-2 * T) := by
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have : Fact (volume (Ioc (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Ioc]⟩
  let ν : Measure (ℝ × ℝ) := μT.prod μT
  let F : (ℝ × ℝ) × OUSampleSpace → ℝ := fun x ↦
    ouTraj 1 0 x.2 * ouTraj 1 0 x.2 * ouTraj 1 x.1.1.toNNReal x.2 * ouTraj 1 x.1.2.toNNReal x.2
  have hm_tr : Measurable (fun p : ℝ × OUSampleSpace ↦ ouTraj 1 p.1.toNNReal p.2) :=
    ((isStronglyPredictable_ouTraj 1).measurable.mono ouFiltration.predictable_le_prod le_rfl).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hm0 : Measurable (fun ω : OUSampleSpace ↦ ouTraj 1 0 ω) :=
    ((stronglyAdapted_ouTraj 1 0).mono (ouFiltration.le 0)).measurable
  have hF_m : Measurable F :=
    (((hm0.comp measurable_snd).mul (hm0.comp measurable_snd)).mul
      (hm_tr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (hm_tr.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hF_int : Integrable F (ν.prod ouSampleMeasure) := by
    refine ⟨hF_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_m.eNorm.aemeasurable]
    have hslice (q : ℝ × ℝ) : ∫⁻ ω, ‖F (q, ω)‖ₑ ∂ouSampleMeasure ≤ ENNReal.ofReal 3 := by
      have h4 (t : ℝ≥0) : Integrable (fun ω ↦ (ouTraj 1 t ω) ^ 4) ouSampleMeasure :=
        (integrable_pow_four_iff_memLp_four (ouTraj_memLp_four t).aestronglyMeasurable).mpr
          (ouTraj_memLp_four t)
      have hdom : Integrable (fun ω ↦ ((ouTraj 1 0 ω) ^ 4 + (ouTraj 1 0 ω) ^ 4 +
          (ouTraj 1 q.1.toNNReal ω) ^ 4 + (ouTraj 1 q.2.toNNReal ω) ^ 4) / 4) ouSampleMeasure :=
        ((((h4 0).add (h4 0)).add (h4 q.1.toNNReal)).add (h4 q.2.toNNReal)).div_const 4
      calc ∫⁻ ω, ‖F (q, ω)‖ₑ ∂ouSampleMeasure
          ≤ ∫⁻ ω, ENNReal.ofReal (((ouTraj 1 0 ω) ^ 4 + (ouTraj 1 0 ω) ^ 4 +
              (ouTraj 1 q.1.toNNReal ω) ^ 4 + (ouTraj 1 q.2.toNNReal ω) ^ 4) / 4)
              ∂ouSampleMeasure :=
            lintegral_mono fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (abs_prod_four_le_avg_pow_four _ _ _ _)
        _ = ENNReal.ofReal 3 := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity)]
            congr 1
            have s1 := integral_add (((h4 0).add (h4 0)).add (h4 q.1.toNNReal)) (h4 q.2.toNNReal)
            have s2 := integral_add ((h4 0).add (h4 0)) (h4 q.1.toNNReal)
            have s3 := integral_add (h4 0) (h4 0)
            simp only [Pi.add_apply] at s1 s2 s3
            rw [integral_div, s1, s2, s3, integral_pow_four_ouTraj, integral_pow_four_ouTraj,
              integral_pow_four_ouTraj]
            norm_num
    exact (lintegral_mono hslice).trans_lt
      ((lintegral_const _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have hgk_sq (ω : OUSampleSpace) :
      (gkEstimator (fun (_ : Fin 1) ↦ ouTraj 1) ouHermiteOne ouHermiteOne T ω) ^ 2 =
        ∫ q, F (q, ω) ∂ν := by
    have hcont : Continuous fun t : ℝ ↦ ouTraj 1 t.toNNReal ω * ouTraj 1 0 ω :=
      ((continuous_ouTraj 1 ω).comp continuous_real_toNNReal).mul continuous_const
    have hint1 : Integrable (fun t : ℝ ↦ ouTraj 1 t.toNNReal ω * ouTraj 1 0 ω) μT :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hcont.intervalIntegrable 0 T)
    rw [gkEstimator_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [Nat.cast_one, inv_one, one_mul, ouHermiteOne_apply, sq,
      intervalIntegral.integral_of_le hT]
    have hprod := integral_prod (fun q : ℝ × ℝ ↦
      (ouTraj 1 q.1.toNNReal ω * ouTraj 1 0 ω) * (ouTraj 1 q.2.toNNReal ω * ouTraj 1 0 ω))
      (hint1.mul_prod hint1)
    simp_rw [integral_const_mul] at hprod
    rw [integral_mul_const] at hprod
    rw [← hprod]
    exact integral_congr_ae (.of_forall fun q ↦ by dsimp only [F]; ring)
  have hgk_mem : MemLp (gkEstimator (fun (_ : Fin 1) ↦ ouTraj 1) ouHermiteOne ouHermiteOne T) 2
      ouSampleMeasure := by
    have h1 : (fun (_ : Fin 1) ↦ ouTraj 1) = fun (_ : Fin 1) ↦ (ouDiffusion one_pos).traj := by
      rw [ouDiffusion_traj one_pos]
    have hsm : AEStronglyMeasurable
        (gkEstimator (fun (_ : Fin 1) ↦ ouTraj 1) ouHermiteOne ouHermiteOne T) ouSampleMeasure := by
      rw [h1]
      exact (integrable_gkEstimator (ouDiffusion one_pos).isIIDReplicas_one
        memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two hT).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hsm).mpr ?_
    rw [show (fun ω ↦
        (gkEstimator (fun (_ : Fin 1) ↦ ouTraj 1) ouHermiteOne ouHermiteOne T ω) ^ 2) =
        fun ω ↦ ∫ q, F (q, ω) ∂ν by funext ω; exact hgk_sq ω]
    exact hF_int.integral_prod_right
  rw [variance_eq_sub hgk_mem]
  have hmean : ∫ ω, gkEstimator (fun (_ : Fin 1) ↦ ouTraj 1) ouHermiteOne ouHermiteOne T ω
      ∂ouSampleMeasure = 1 - Real.exp (-T) := by linarith [expect_gkEstimator_ou_sub hT]
  rw [hmean]
  rw [show (∫ ω, (gkEstimator (fun (_ : Fin 1) ↦ ouTraj 1) ouHermiteOne ouHermiteOne T ^ 2) ω
        ∂ouSampleMeasure) = ∫ ω, ∫ q, F (q, ω) ∂ν ∂ouSampleMeasure by
      exact integral_congr_ae (.of_forall fun ω ↦ hgk_sq ω)]
  rw [(integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int),
    integral_prod _ hF_int.integral_prod_left]
  have hinner : (∫ s, ∫ t, ∫ ω, F ((s, t), ω) ∂ouSampleMeasure ∂μT ∂μT) =
      ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T,
        (Real.exp (-|s - t|) + 2 * Real.exp (-s) * Real.exp (-t)) := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [F]
    rw [isserlis_ouTraj_one, NNReal.coe_zero, Real.coe_toNNReal s hs.1.le,
      Real.coe_toNNReal t ht.1.le]
    simp only [sub_self, abs_zero, neg_zero, Real.exp_zero, one_mul, zero_sub, abs_neg,
      abs_of_nonneg hs.1.le, abs_of_nonneg ht.1.le]
    ring
  rw [hinner]
  have heval_s (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) T) :
      (∫ t in (0 : ℝ)..T, (Real.exp (-|s - t|) + 2 * Real.exp (-s) * Real.exp (-t))) =
        (2 - Real.exp (-s) - Real.exp (-(T - s))) +
          2 * Real.exp (-s) * (1 - Real.exp (-T)) := by
    rw [uIcc_of_le hT] at hs
    have hc1 : Continuous fun t : ℝ ↦ Real.exp (-|s - t|) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id).abs.neg
    have hc2 : Continuous fun t : ℝ ↦ 2 * Real.exp (-s) * Real.exp (-t) :=
      continuous_const.mul (Real.continuous_exp.comp continuous_neg)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T)]
    have hsplit : (∫ t in (0 : ℝ)..T, Real.exp (-|s - t|)) =
        (∫ t in (0 : ℝ)..s, Real.exp (t - s)) + ∫ t in s..T, Real.exp (s - t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable 0 s)
        (hc1.intervalIntegrable s T)]
      congr 1
      · refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hs.1] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2), neg_sub]
      · refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hs.2] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_neg]
    have hi1 : (∫ t in (0 : ℝ)..s, Real.exp (t - s)) = 1 - Real.exp (-s) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt (fun x ↦ Real.exp (x - s)) (Real.exp (t - s)) t :=
        fun t _ ↦ ((hasDerivAt_id t).sub_const s).exp.congr_deriv (by simp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x - s)).intervalIntegrable 0 s)]; simp
    have hi2 : (∫ t in s..T, Real.exp (s - t)) = 1 - Real.exp (-(T - s)) := by
      have hd : ∀ t ∈ uIcc s T, HasDerivAt (fun x ↦ -Real.exp (s - x)) (Real.exp (s - t)) t :=
        fun t _ ↦
          ((hasDerivAt_const t s).sub (hasDerivAt_id t)).exp.neg.congr_deriv
            (by simp only [Pi.sub_apply, id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (s - x)).intervalIntegrable s T)]
      simp [neg_sub]; ring
    have hi3 : (∫ t in (0 : ℝ)..T, 2 * Real.exp (-s) * Real.exp (-t)) =
        2 * Real.exp (-s) * (1 - Real.exp (-T)) := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-t)) t :=
        fun t _ ↦
          (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t)).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable 0 T)]
      simp; ring
    rw [hsplit, hi1, hi2, hi3]; ring
  rw [intervalIntegral.integral_congr heval_s]
  have hdF : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun x ↦ 2 * x + Real.exp (-x) - Real.exp (-(T - x)) -
          2 * (1 - Real.exp (-T)) * Real.exp (-x))
        ((2 - Real.exp (-s) - Real.exp (-(T - s))) +
          2 * Real.exp (-s) * (1 - Real.exp (-T))) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_id s).const_mul 2).add
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg)
    have h2 := h1.sub ((Real.hasDerivAt_exp (-(T - s))).comp s
      (((hasDerivAt_const s T).sub (hasDerivAt_id s)).neg))
    have h3 := h2.sub (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).const_mul
      (2 * (1 - Real.exp (-T))))
    exact h3.congr_deriv (by ring)
  have hcF : Continuous fun s : ℝ ↦ (2 - Real.exp (-s) - Real.exp (-(T - s))) +
      2 * Real.exp (-s) * (1 - Real.exp (-T)) :=
    ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).sub
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)).add
      ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hcF.intervalIntegrable 0 T)]
  simp only [mul_zero, neg_zero, Real.exp_zero, sub_self, sub_zero, zero_add]
  rw [show Real.exp (-2 * T) = Real.exp (-T) * Real.exp (-T) by rw [← Real.exp_add]; congr 1; ring]
  ring

end IsserlisAndGKVariance

/-! ### 3. Exact half-Einstein bias and variance formulas and Table C.1 instantiations -/

section HalfEinsteinOUAndTable

/-- Exact bias of the single-path generalized half-Einstein estimator for the 1D OU process:
$\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{1, T}] - 1 =
\int_0^T (1 - \theta / T) w(\theta / T) e^{-\theta}\,\mathrm{d}\theta - 1$. -/
theorem expect_heSingle_ou_sub_eq {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {T : ℝ} (hT : 0 < T) :
    (∫ ω, heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T ω ∂ouSampleMeasure) - 1 =
      (∫ θ in (0 : ℝ)..T, (1 - θ / T) * w (θ / T) * Real.exp (-θ)) - 1 := by
  have h1 : heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T =
      heEstimator (fun (_ : Fin 1) ↦ (ouDiffusion one_pos).traj) w ouHermiteOne ouHermiteOne T := by
    ext ω; rw [heSingle_apply, heEstimator_apply, Finset.univ_unique, Finset.sum_singleton]; simp
  rw [h1, integral_heEstimator_eq_corr (ouDiffusion one_pos).isIIDReplicas_one hw
    memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two hT,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hT.le] at hθ
  simp only [ouDiffusion_traj, ouHermiteOne_apply]
  have hcov := integral_ouTraj_one_mul le_rfl hθ.1
  simp only [Real.toNNReal_zero] at hcov
  rw [hcov, zero_sub, abs_neg, abs_of_nonneg hθ.1]
  have hTne := hT.ne'; field_simp [hTne]

/-- Inner double-integral kernel $I(u, v)$ in the exact 1D Ornstein–Uhlenbeck half-Einstein
variance representation. -/
def ouHeVarKernel (T u v : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(T - u), ∫ t in (0 : ℝ)..(T - v),
    (Real.exp (-|u|) * Real.exp (-|v|) +
      Real.exp (-|(t + v) - (s + u)|) * Real.exp (-|t - s|) +
      Real.exp (-|(t + v) - s|) * Real.exp (-|t - (s + u)|))

lemma ouHeVarKernel_def (T : ℝ) :
    ouHeVarKernel T = fun u v ↦ ∫ s in (0 : ℝ)..(T - u), ∫ t in (0 : ℝ)..(T - v),
      (Real.exp (-|u|) * Real.exp (-|v|) +
        Real.exp (-|(t + v) - (s + u)|) * Real.exp (-|t - s|) +
        Real.exp (-|(t + v) - s|) * Real.exp (-|t - (s + u)|)) := by
  rfl

@[simp, grind =]
lemma ouHeVarKernel_apply (T u v : ℝ) :
    ouHeVarKernel T u v = ∫ s in (0 : ℝ)..(T - u), ∫ t in (0 : ℝ)..(T - v),
      (Real.exp (-|u|) * Real.exp (-|v|) +
        Real.exp (-|(t + v) - (s + u)|) * Real.exp (-|t - s|) +
        Real.exp (-|(t + v) - s|) * Real.exp (-|t - (s + u)|)) := by
  rfl

/-- Exact double-integral representation of the single-path generalized half-Einstein variance
for the 1D OU process. -/
theorem variance_heSingle_ou_eq {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {T : ℝ} (hT : 0 < T) :
    variance (heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T) ouSampleMeasure =
      T⁻¹ ^ 2 * (∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T,
        w (u / T) * w (v / T) * ouHeVarKernel T u v) -
      (∫ ω,
        heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T ω ∂ouSampleMeasure) ^ 2 := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp : ∀ x : ℝ, clamp x ∈ Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  let w_ext : ℝ → ℝ := fun x ↦ w (clamp x)
  have hw_cont : Continuous w_ext :=
    hw.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp
  have hw_eq : ∀ x ∈ Icc (0 : ℝ) 1, w_ext x = w x := fun x hx ↦ by
    simp [w_ext, clamp, min_eq_right hx.2, max_eq_right hx.1]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let M : ℝ := max M₀ 0
  have hw_bdd : ∀ x : ℝ, |w_ext x| ≤ M := fun x ↦
    (Real.norm_eq_abs _ ▸ hM₀ (clamp x) (hclamp x)).trans (le_max_left M₀ 0)
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < T ∧ 0 < p.2 ∧ p.2 < T - p.1}
  have hΔ_m : MeasurableSet Δ :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))))
  let ν : Measure (ℝ × ℝ) := volume.restrict Δ
  have hΔ_sub : Δ ⊆ Ioo 0 T ×ˢ Ioo 0 T := fun p ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, by linarith⟩⟩
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    refine (measure_mono hΔ_sub).trans_lt ?_
    simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let F : (ℝ × ℝ) → OUSampleSpace → ℝ := fun p ω ↦
    w_ext (p.1 / T) * ouTraj 1 p.2.toNNReal ω * ouTraj 1 (p.2 + p.1).toNNReal ω
  have hF_cont_p (ω : OUSampleSpace) : Continuous (fun p : ℝ × ℝ ↦ F p ω) :=
    ((hw_cont.comp (continuous_fst.div_const T)).mul
      ((continuous_ouTraj 1 ω).comp (continuous_real_toNNReal.comp continuous_snd))).mul
      ((continuous_ouTraj 1 ω).comp
        (continuous_real_toNNReal.comp (continuous_snd.add continuous_fst)))
  have hhe_lag (ω : OUSampleSpace) :
      heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T ω =
        T⁻¹ * ∫ p, F p ω ∂ν := by
    rw [heSingle_apply]; congr 1
    let H : ℝ × ℝ → ℝ := fun p ↦
      w_ext ((p.1 - p.2) / T) * ouTraj 1 p.2.toNNReal ω * ouTraj 1 p.1.toNNReal ω
    have hH_cont : Continuous H :=
      ((hw_cont.comp ((continuous_fst.sub continuous_snd).div_const T)).mul
        ((continuous_ouTraj 1 ω).comp (continuous_real_toNNReal.comp continuous_snd))).mul
        ((continuous_ouTraj 1 ω).comp (continuous_real_toNNReal.comp continuous_fst))
    have hcomp_S : IsCompact {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        ((isClosed_le continuous_const continuous_snd).inter
          ((isClosed_le continuous_snd continuous_fst).inter
            (isClosed_le continuous_fst continuous_const)))
        (fun p ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩)
    have h1 : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * ouHermiteOne ((ouDiffusion one_pos).traj s.toNNReal ω) *
          ouHermiteOne ((ouDiffusion one_pos).traj t.toNNReal ω)) =
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, H (t, s) :=
      intervalIntegral.integral_congr fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at ht; rw [uIcc_of_le ht.1] at hs
        simp only [H, ouDiffusion_traj, ouHermiteOne_apply]
        rw [hw_eq _ ⟨div_nonneg (sub_nonneg.mpr hs.2) hT.le,
          (div_le_one hT).mpr (by linarith [hs.1, ht.2])⟩]
    rw [h1, integral_triangle_lag_eq hT.le (hH_cont.continuousOn.integrableOn_compact hcomp_S)]
    have hiter : (∫ p, F p ω ∂ν) =
        ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u), F (u, s) ω := by
      have hI : Integrable (Δ.indicator fun p : ℝ × ℝ ↦ F p ω) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (integrable_indicator_iff hΔ_m).mpr
          ((hF_cont_p ω).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
            |>.mono_set (hΔ_sub.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
      rw [← integral_indicator hΔ_m, Measure.volume_eq_prod, integral_prod _ hI,
        intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioo (0 : ℝ) T
      · rw [indicator_of_mem hu, intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2.le),
          integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo (0 : ℝ) (T - u)
        · simp [hs, show (u, s) ∈ Δ from ⟨hu.1, hu.2, hs.1, hs.2⟩]
        · simp [hs, show (u, s) ∉ Δ from fun ⟨_, _, h3, h4⟩ ↦ hs ⟨h3, h4⟩]
      · rw [indicator_of_notMem hu]
        have h0 : ∀ s : ℝ, (u, s) ∉ Δ := fun s ⟨h1, h2, _, _⟩ ↦ hu ⟨h1, h2⟩
        simp [h0]
    rw [hiter]
    refine intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [H, F]
  let K : ((ℝ × ℝ) × (ℝ × ℝ)) × OUSampleSpace → ℝ := fun x ↦ F x.1.1 x.2 * F x.1.2 x.2
  have hm_tr : Measurable (fun p : ℝ × OUSampleSpace ↦ ouTraj 1 p.1.toNNReal p.2) :=
    ((isStronglyPredictable_ouTraj 1).measurable.mono ouFiltration.predictable_le_prod le_rfl).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hmF : Measurable (fun x : (ℝ × ℝ) × OUSampleSpace ↦ F x.1 x.2) :=
    ((hw_cont.measurable.comp ((measurable_fst.comp measurable_fst).div_const T)).mul
      (hm_tr.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hm_tr.comp (((measurable_snd.comp measurable_fst).add
        (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  have hK_m : Measurable K :=
    (hmF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hmF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hK_int : Integrable K ((ν.prod ν).prod ouSampleMeasure) := by
    refine ⟨hK_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hK_m.eNorm.aemeasurable]
    have hslice (q : (ℝ × ℝ) × (ℝ × ℝ)) :
        ∫⁻ ω, ‖K (q, ω)‖ₑ ∂ouSampleMeasure ≤ ENNReal.ofReal (M ^ 2 * 3) := by
      have h4 (t : ℝ≥0) : Integrable (fun ω ↦ (ouTraj 1 t ω) ^ 4) ouSampleMeasure :=
        (integrable_pow_four_iff_memLp_four (ouTraj_memLp_four t).aestronglyMeasurable).mpr
          (ouTraj_memLp_four t)
      let t1 := q.1.2.toNNReal; let t2 := (q.1.2 + q.1.1).toNNReal
      let t3 := q.2.2.toNNReal; let t4 := (q.2.2 + q.2.1).toNNReal
      have hdom : Integrable (fun ω ↦ M ^ 2 * (((ouTraj 1 t1 ω) ^ 4 + (ouTraj 1 t2 ω) ^ 4 +
          (ouTraj 1 t3 ω) ^ 4 + (ouTraj 1 t4 ω) ^ 4) / 4)) ouSampleMeasure :=
        (((((h4 t1).add (h4 t2)).add (h4 t3)).add (h4 t4)).div_const 4).const_mul (M ^ 2)
      calc ∫⁻ ω, ‖K (q, ω)‖ₑ ∂ouSampleMeasure
          ≤ ∫⁻ ω, ENNReal.ofReal (M ^ 2 * (((ouTraj 1 t1 ω) ^ 4 + (ouTraj 1 t2 ω) ^ 4 +
              (ouTraj 1 t3 ω) ^ 4 + (ouTraj 1 t4 ω) ^ 4) / 4)) ∂ouSampleMeasure :=
            lintegral_mono fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              have hprod : |K (q, ω)| = |w_ext (q.1.1 / T)| * |w_ext (q.2.1 / T)| *
                  |ouTraj 1 t1 ω * ouTraj 1 t2 ω * ouTraj 1 t3 ω * ouTraj 1 t4 ω| := by
                dsimp only [K, F, t1, t2, t3, t4]; simp only [abs_mul]; ring
              rw [hprod]
              have hw2 : |w_ext (q.1.1 / T)| * |w_ext (q.2.1 / T)| ≤ M ^ 2 := by
                rw [sq]; exact mul_le_mul (hw_bdd _) (hw_bdd _) (abs_nonneg _) (le_max_right M₀ 0)
              exact (mul_le_mul_of_nonneg_right hw2 (abs_nonneg _)).trans
                (mul_le_mul_of_nonneg_left (abs_prod_four_le_avg_pow_four _ _ _ _) (sq_nonneg M))
        _ = ENNReal.ofReal (M ^ 2 * 3) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity)]
            congr 1; rw [integral_const_mul]; congr 1
            have s1 := integral_add (((h4 t1).add (h4 t2)).add (h4 t3)) (h4 t4)
            have s2 := integral_add ((h4 t1).add (h4 t2)) (h4 t3)
            have s3 := integral_add (h4 t1) (h4 t2)
            simp only [Pi.add_apply] at s1 s2 s3
            rw [integral_div, s1, s2, s3, integral_pow_four_ouTraj, integral_pow_four_ouTraj,
              integral_pow_four_ouTraj, integral_pow_four_ouTraj]; norm_num
    exact (lintegral_mono hslice).trans_lt
      ((lintegral_const _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have hsq_he (ω : OUSampleSpace) :
      (heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T ω) ^ 2 =
        T⁻¹ ^ 2 * ∫ q, K (q, ω) ∂(ν.prod ν) := by
    rw [hhe_lag ω, mul_pow]; congr 1
    have hintF : Integrable (fun p : ℝ × ℝ ↦ F p ω) ν :=
      ((hF_cont_p ω).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (hΔ_sub.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    have hprod := integral_prod (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ F q.1 ω * F q.2 ω)
      (hintF.mul_prod hintF)
    simp only [integral_const_mul, integral_mul_const] at hprod
    rw [sq, ← hprod]
  have hhe_mem : MemLp (heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T) 2
      ouSampleMeasure := by
    have hsm := (integrable_heEstimator (ouDiffusion one_pos).isIIDReplicas_one hw
      memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two hT).aestronglyMeasurable
    have h1 : heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T =
        heEstimator (fun (_ : Fin 1) ↦ (ouDiffusion one_pos).traj) w ouHermiteOne
          ouHermiteOne T := by
      ext ω; rw [heSingle_apply, heEstimator_apply, Finset.univ_unique, Finset.sum_singleton]; simp
    refine (memLp_two_iff_integrable_sq (h1 ▸ hsm)).mpr ?_
    rw [show (fun ω ↦ (heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T ω) ^ 2) =
        fun ω ↦ T⁻¹ ^ 2 * ∫ q, K (q, ω) ∂(ν.prod ν) by funext ω; exact hsq_he ω]
    exact hK_int.integral_prod_right.const_mul _
  rw [variance_eq_sub hhe_mem]; congr 1
  rw [show (∫ ω, (heSingle (ouDiffusion one_pos) w ouHermiteOne ouHermiteOne T ^ 2) ω
        ∂ouSampleMeasure) = T⁻¹ ^ 2 * ∫ ω, ∫ q, K (q, ω) ∂(ν.prod ν) ∂ouSampleMeasure by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ hsq_he ω)]; congr 1
  rw [(integral_prod_symm K hK_int).symm.trans (integral_prod K hK_int)]
  let J : ℝ → ℝ → ℝ → ℝ → ℝ := fun u v s t ↦
    Real.exp (-|u|) * Real.exp (-|v|) +
      Real.exp (-|(t + v) - (s + u)|) * Real.exp (-|t - s|) +
      Real.exp (-|(t + v) - s|) * Real.exp (-|t - (s + u)|)
  have hJ_cont : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      w_ext (x.1.1 / T) * w_ext (x.2.1 / T) * J x.1.1 x.2.1 x.1.2 x.2.2) := by
    dsimp only [J]; fun_prop
  have hcongr_K : (∫ q, ∫ ω, K (q, ω) ∂ouSampleMeasure ∂(ν.prod ν)) =
      ∫ q, w_ext (q.1.1 / T) * w_ext (q.2.1 / T) * J q.1.1 q.2.1 q.1.2 q.2.2 ∂(ν.prod ν) := by
    refine integral_congr_ae ?_
    have hae_Δ : ∀ᵐ q : (ℝ × ℝ) × (ℝ × ℝ) ∂(ν.prod ν), q.1 ∈ Δ ∧ q.2 ∈ Δ := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (hΔ_m.prod hΔ_m)
    filter_upwards [hae_Δ] with q ⟨hq1, hq2⟩
    have hK_eq : (fun ω ↦ K (q, ω)) = fun ω ↦
        (w_ext (q.1.1 / T) * w_ext (q.2.1 / T)) *
          (ouTraj 1 q.1.2.toNNReal ω * ouTraj 1 (q.1.2 + q.1.1).toNNReal ω *
            ouTraj 1 q.2.2.toNNReal ω * ouTraj 1 (q.2.2 + q.2.1).toNNReal ω) := by
      funext ω; dsimp only [K, F]; ring
    rw [hK_eq, integral_const_mul, isserlis_ouTraj_one, Real.coe_toNNReal _ hq1.2.2.1.le,
      Real.coe_toNNReal _ (add_nonneg hq1.2.2.1.le hq1.1.le),
      Real.coe_toNNReal _ hq2.2.2.1.le, Real.coe_toNNReal _ (add_nonneg hq2.2.2.1.le hq2.1.le)]
    congr 1; dsimp only [J]
    rw [show q.1.2 - (q.1.2 + q.1.1) = -q.1.1 by ring, abs_neg,
      show q.2.2 - (q.2.2 + q.2.1) = -q.2.1 by ring, abs_neg,
      abs_sub_comm q.1.2 q.2.2, abs_sub_comm (q.1.2 + q.1.1) (q.2.2 + q.2.1),
      abs_sub_comm q.1.2 (q.2.2 + q.2.1), abs_sub_comm (q.1.2 + q.1.1) q.2.2]
    ring
  rw [hcongr_K]
  have hiter_ν {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
      (∫ p, g p ∂ν) = ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u), g (u, s) := by
    have hI : Integrable (Δ.indicator g) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff hΔ_m).mpr
        (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (hΔ_sub.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
    rw [← integral_indicator hΔ_m, Measure.volume_eq_prod, integral_prod _ hI,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem hu, intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2.le),
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo (0 : ℝ) (T - u)
      · simp [hs, show (u, s) ∈ Δ from ⟨hu.1, hu.2, hs.1, hs.2⟩]
      · simp [hs, show (u, s) ∉ Δ from fun ⟨_, _, h3, h4⟩ ↦ hs ⟨h3, h4⟩]
    · rw [indicator_of_notMem hu]
      have h0 : ∀ s : ℝ, (u, s) ∉ Δ := fun s ⟨h1, h2, _, _⟩ ↦ hu ⟨h1, h2⟩
      simp [h0]
  have hint_prod : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      w_ext (x.1.1 / T) * w_ext (x.2.1 / T) * J x.1.1 x.2.1 x.1.2 x.2.2) (ν.prod ν) := by
    rw [Measure.prod_restrict]
    exact (hJ_cont.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (prod_mono (hΔ_sub.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
        (hΔ_sub.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
  rw [integral_prod _ hint_prod]
  have hcont_outer : Continuous (fun p₁ : ℝ × ℝ ↦
      ∫ p₂, w_ext (p₁.1 / T) * w_ext (p₂.1 / T) * J p₁.1 p₂.1 p₁.2 p₂.2 ∂ν) :=
    continuous_of_dominated (bound := fun _ ↦ M ^ 2 * 3)
      (fun p₁ ↦ (hJ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p₁ ↦ .of_forall fun p₂ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hJ_le : |J p₁.1 p₂.1 p₁.2 p₂.2| ≤ 3 := by
          dsimp only [J]
          have h1 (r : ℝ) : Real.exp (-|r|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
          have h0 (r : ℝ) : 0 ≤ Real.exp (-|r|) := Real.exp_nonneg _
          rw [abs_of_nonneg (by positivity)]
          nlinarith [h1 p₁.1, h1 p₂.1, h1 ((p₂.2 + p₂.1) - (p₁.2 + p₁.1)), h1 (p₂.2 - p₁.2),
            h1 ((p₂.2 + p₂.1) - p₁.2), h1 (p₂.2 - (p₁.2 + p₁.1)),
            h0 p₁.1, h0 p₂.1, h0 ((p₂.2 + p₂.1) - (p₁.2 + p₁.1)), h0 (p₂.2 - p₁.2),
            h0 ((p₂.2 + p₂.1) - p₁.2), h0 (p₂.2 - (p₁.2 + p₁.1))]
        have hw2 : |w_ext (p₁.1 / T)| * |w_ext (p₂.1 / T)| ≤ M ^ 2 := by
          rw [sq]; exact mul_le_mul (hw_bdd _) (hw_bdd _) (abs_nonneg _) (le_max_right M₀ 0)
        exact mul_le_mul hw2 hJ_le (abs_nonneg _) (sq_nonneg M))
      (integrable_const _) (.of_forall fun p₂ ↦ by
        have hc1 : Continuous (fun p₁ : ℝ × ℝ ↦
            w_ext (p₁.1 / T) * w_ext (p₂.1 / T) * J p₁.1 p₂.1 p₁.2 p₂.2) := by
          dsimp only [J]; fun_prop
        exact hc1)
  rw [hiter_ν hcont_outer]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hT.le] at hu
  have hinner_eq (s : ℝ) :
      (∫ p₂, w_ext (u / T) * w_ext (p₂.1 / T) * J u p₂.1 s p₂.2 ∂ν) =
        ∫ v in (0 : ℝ)..T, ∫ t in (0 : ℝ)..(T - v),
          w_ext (u / T) * w_ext (v / T) * J u v s t :=
    hiter_ν (by dsimp only [J]; fun_prop)
  simp_rw [hinner_eq]
  have hcont_sv : Continuous (fun p : ℝ × ℝ ↦
      ∫ t in (0 : ℝ)..(T - p.2), w_ext (u / T) * w_ext (p.2 / T) * J u p.2 p.1 t) := by
    have heq : (fun p : ℝ × ℝ ↦
        ∫ t in (0 : ℝ)..(T - p.2), w_ext (u / T) * w_ext (p.2 / T) * J u p.2 p.1 t) =
        fun p : ℝ × ℝ ↦ (T - p.2) * ∫ r in (0 : ℝ)..1,
          w_ext (u / T) * w_ext (p.2 / T) * J u p.2 p.1 (r * (T - p.2)) := by
      funext p
      by_cases hp : T - p.2 = 0
      · simp [hp]
      · have hmul := intervalIntegral.integral_comp_mul_right
          (fun t ↦ w_ext (u / T) * w_ext (p.2 / T) * J u p.2 p.1 t) hp (a := (0 : ℝ)) (b := 1)
        simp only [zero_mul, one_mul, smul_eq_mul] at hmul
        rw [hmul, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    rw [heq]
    refine (continuous_const.sub continuous_snd).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    dsimp only [J]; fun_prop
  have hswap : (∫ s in (0 : ℝ)..(T - u), ∫ v in (0 : ℝ)..T,
        ∫ t in (0 : ℝ)..(T - v), w_ext (u / T) * w_ext (v / T) * J u v s t) =
      ∫ v in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u),
        ∫ t in (0 : ℝ)..(T - v), w_ext (u / T) * w_ext (v / T) * J u v s t := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    rw [MeasureTheory.intervalIntegral_integral_swap]
    rw [Measure.prod_restrict, uIoc_of_le (sub_nonneg.mpr hu.2)]
    exact (hcont_sv.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [hswap]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le hT.le] at hv
  rw [hw_eq _ ⟨div_nonneg hu.1 hT.le, (div_le_one hT).mpr hu.2⟩,
    hw_eq _ ⟨div_nonneg hv.1 hT.le, (div_le_one hT).mpr hv.2⟩, ouHeVarKernel_apply]
  simp_rw [intervalIntegral.integral_const_mul]
  dsimp only [J]

/-- Unified specialization of the generalized half-Einstein bias and asymptotic variance theorems
on `ouDiffusion one_pos` with $f = g = \varphi_1$ for any $C^2([0, 1])$ lag weight satisfying
$w(0) = 1$ and $w(u)(1 - u) \le 1$. -/
theorem ouDiffusion_heEstimator_table_props {K : ℕ} [NeZero K]
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hw0 : w 0 = 1)
    (hw_le : ∀ u ∈ Icc (0 : ℝ) 1, w u * (1 - u) ≤ 1) :
    let D := ouDiffusion one_pos
    let X : Fin K → ℝ≥0 → (Fin K → OUSampleSpace) → ℝ := fun k t ω ↦ D.traj t (ω k)
    let P : Measure (Fin K → OUSampleSpace) := Measure.pi fun _ : Fin K ↦ ouSampleMeasure
    (∀ {T : ℝ}, 0 < T →
      |(∫ ω, heEstimator X w ouHermiteOne ouHermiteOne T ω ∂P) - 1| ≤
        T * |∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * Real.exp (-T * u)| + Real.exp (-T)) ∧
    Tendsto (fun T : ℝ ↦ ∫ ω, heEstimator X w ouHermiteOne ouHermiteOne T ω ∂P) atTop (𝓝 1) ∧
    (∃ V ≥ 0, ∀ T ≥ (1 : ℝ), variance (heEstimator X w ouHermiteOne ouHermiteOne T) P ≤ V) ∧
    Tendsto (fun T : ℝ ↦ variance (heEstimator X w ouHermiteOne ouHermiteOne T) P) atTop
      (𝓝 (4 * heWeightFactor w / (K : ℝ))) := by
  let D := ouDiffusion one_pos
  let hdec := semigroupDecayL2_ouDiffusion one_pos
  let hrep := isIIDReplicas_pi D K
  let X : Fin K → ℝ≥0 → (Fin K → OUSampleSpace) → ℝ := fun k t ω ↦ D.traj t (ω k)
  let P : Measure (Fin K → OUSampleSpace) := Measure.pi fun _ : Fin K ↦ ouSampleMeasure
  have hrho : D.transportCoeff hdec memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two =
      1 := by
    simpa only [inv_one] using transportCoeff_ouHermiteOne one_pos
  have hnorm : ‖memLpZero_ouHermiteOne.to_two.memLp.toLp ouHermiteOne‖ = 1 := by
    rw [toLp_ouHermiteOne_eq]; exact (gaussianHermiteHilbertBasis ℝ).orthonormal.1 1
  refine ⟨fun {T} hT ↦ ?_, ?_, ?_, ?_⟩
  · have hb := abs_expect_heEstimator_sub_transportCoeff_le_of_mul_one_sub_le_one hdec hrep
      hw.continuousOn hw_le memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two hT
    change |(∫ ω, heEstimator X w ouHermiteOne ouHermiteOne T ω ∂P) - 1| ≤
      T * |∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * Real.exp (-T * u)| + Real.exp (-T)
    rw [hrho, hnorm] at hb
    simp only [one_mul, mul_one, neg_one_mul, div_one] at hb
    exact hb
  · have ht := tendsto_expect_heEstimator hdec hrep hw.continuousOn hw0
      memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two
    change Tendsto (fun T : ℝ ↦ ∫ ω, heEstimator X w ouHermiteOne ouHermiteOne T ω ∂P)
      atTop (𝓝 1)
    rwa [hrho] at ht
  · exact exists_bound_variance_heEstimator hdec hrep hw memLpZero_ouHermiteOne
      memLpZero_ouHermiteOne (memLp_four_poissonSol_ouHermiteOne one_pos)
      (memLp_four_poissonSol_ouHermiteOne one_pos) (memLp_chi_poissonSol_ouHermiteOne one_pos)
      (memLp_chi_poissonSol_ouHermiteOne one_pos)
  · have hv := tendsto_variance_heEstimator hdec hrep hw memLpZero_ouHermiteOne
      memLpZero_ouHermiteOne (memLp_four_poissonSol_ouHermiteOne one_pos)
      (memLp_four_poissonSol_ouHermiteOne one_pos) (memLp_chi_poissonSol_ouHermiteOne one_pos)
      (memLp_chi_poissonSol_ouHermiteOne one_pos)
    change Tendsto (fun T : ℝ ↦ variance (heEstimator X w ouHermiteOne ouHermiteOne T) P) atTop
      (𝓝 (4 * heWeightFactor w / (K : ℝ)))
    rwa [hrho, mul_one, mul_one] at hv

/-- All seven classical lag weights (Constant, Bartlett, Parzen, Tukey–Hanning, Parzen–Riesz,
Parzen–Geometric, Parzen–Cauchy) satisfy both the bias consistency and asymptotic variance
theorems on `ouDiffusion one_pos` with $f = g = \varphi_1$. -/
theorem ouDiffusion_table_weights_bias_and_variance {K : ℕ} [NeZero K] :
    ∀ w ∈ ([constantWeight, bartlettWeight, parzenWeight, tukeyHanningWeight, parzenRieszWeight,
        parzenGeometricWeight, parzenCauchyWeight] : List (ℝ → ℝ)),
      let D := ouDiffusion one_pos
      let X : Fin K → ℝ≥0 → (Fin K → OUSampleSpace) → ℝ := fun k t ω ↦ D.traj t (ω k)
      let P : Measure (Fin K → OUSampleSpace) := Measure.pi fun _ : Fin K ↦ ouSampleMeasure
      Tendsto (fun T : ℝ ↦ ∫ ω, heEstimator X w ouHermiteOne ouHermiteOne T ω ∂P) atTop (𝓝 1) ∧
      Tendsto (fun T : ℝ ↦ variance (heEstimator X w ouHermiteOne ouHermiteOne T) P) atTop
        (𝓝 (4 * heWeightFactor w / (K : ℝ))) := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := ouDiffusion_heEstimator_table_props (K := K) contDiffOn_constantWeight
      constantWeight_zero (fun _ hu ↦ constantWeight_mul_one_sub_le_one hu)
    exact ⟨h.2.1, h.2.2.2⟩
  · have h := ouDiffusion_heEstimator_table_props (K := K) contDiffOn_bartlettWeight
      bartlettWeight_zero (fun _ hu ↦ bartlettWeight_mul_one_sub_le_one hu)
    exact ⟨h.2.1, h.2.2.2⟩
  · have h := ouDiffusion_heEstimator_table_props (K := K) contDiffOn_parzenWeight
      parzenWeight_zero (fun _ hu ↦ parzenWeight_mul_one_sub_le_one hu)
    exact ⟨h.2.1, h.2.2.2⟩
  · have h := ouDiffusion_heEstimator_table_props (K := K) contDiffOn_tukeyHanningWeight
      tukeyHanningWeight_zero (fun _ hu ↦ tukeyHanningWeight_mul_one_sub_le_one hu)
    exact ⟨h.2.1, h.2.2.2⟩
  · have h := ouDiffusion_heEstimator_table_props (K := K) contDiffOn_parzenRieszWeight
      parzenRieszWeight_zero (fun _ hu ↦ parzenRieszWeight_mul_one_sub_le_one hu)
    exact ⟨h.2.1, h.2.2.2⟩
  · have h := ouDiffusion_heEstimator_table_props (K := K) contDiffOn_parzenGeometricWeight
      parzenGeometricWeight_zero (fun _ hu ↦ parzenGeometricWeight_mul_one_sub_le_one hu)
    exact ⟨h.2.1, h.2.2.2⟩
  · have h := ouDiffusion_heEstimator_table_props (K := K) contDiffOn_parzenCauchyWeight
      parzenCauchyWeight_zero (fun _ hu ↦ parzenCauchyWeight_mul_one_sub_le_one hu)
    exact ⟨h.2.1, h.2.2.2⟩

end HalfEinsteinOUAndTable

/-! ### 4. Compiling counterexample witnesses on `ouDiffusion` for statement discrepancies -/

section StatementDiscrepancyCounterexamples

private lemma integral_poly_exp_neg_one :
    (∫ u in (0 : ℝ)..1, (1 - (1 + 900 * u - 2000 * u ^ 2) * (1 - u)) * Real.exp (-u)) =
      19298 * Real.exp (-1) - 7099 := by
  let F : ℝ → ℝ := fun u ↦ (2000 * u ^ 3 + 3100 * u ^ 2 + 7099 * u + 7099) * Real.exp (-u)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - (1 + 900 * u - 2000 * u ^ 2) * (1 - u)) * Real.exp (-u)) u := fun u _ ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ 2000 * x ^ 3 + 3100 * x ^ 2 + 7099 * x + 7099)
        (6000 * u ^ 2 + 6200 * u + 7099) u := by
      have h1 := ((hasDerivAt_pow 3 u).const_mul 2000).add ((hasDerivAt_pow 2 u).const_mul 3100)
      have h2 := (h1.add ((hasDerivAt_id u).const_mul 7099)).add (hasDerivAt_const u 7099)
      exact h2.congr_deriv (by ring)
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg' u)).congr_deriv (by ring)
    exact (hp.mul he).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun u : ℝ ↦
    (1 - (1 + 900 * u - 2000 * u ^ 2) * (1 - u)) * Real.exp (-u)).intervalIntegrable 0 1)]
  simp only [F, one_pow, mul_one, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_add, neg_zero, Real.exp_zero]
  ring

private lemma integral_poly_exp_neg_two :
    (∫ u in (0 : ℝ)..1, (1 - (1 + 900 * u - 2000 * u ^ 2) * (1 - u)) * Real.exp (-2 * u)) =
      (7197 / 4 : ℝ) * Real.exp (-2) - 999 / 4 := by
  let F : ℝ → ℝ := fun u ↦ (1000 * u ^ 3 + 50 * u ^ 2 + (999 / 2) * u + 999 / 4) * Real.exp (-2 * u)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - (1 + 900 * u - 2000 * u ^ 2) * (1 - u)) * Real.exp (-2 * u)) u :=
    fun u _ ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ 1000 * x ^ 3 + 50 * x ^ 2 + (999 / 2) * x + 999 / 4)
          (3000 * u ^ 2 + 100 * u + 999 / 2) u := by
        have h1 := ((hasDerivAt_pow 3 u).const_mul 1000).add ((hasDerivAt_pow 2 u).const_mul 50)
        have h2 := (h1.add ((hasDerivAt_id u).const_mul (999 / 2))).add
          (hasDerivAt_const u (999 / 4))
        exact h2.congr_deriv (by ring)
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (-2 * Real.exp (-2 * u)) u := by
        have h := (Real.hasDerivAt_exp (-2 * u)).comp u ((hasDerivAt_id u).const_mul (-2))
        exact h.congr_deriv (by ring)
      exact (hp.mul he).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun u : ℝ ↦
    (1 - (1 + 900 * u - 2000 * u ^ 2) * (1 - u)) * Real.exp (-2 * u)).intervalIntegrable 0 1)]
  simp only [F, one_pow, mul_one, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_add, Real.exp_zero]
  ring

/-- Counterexample witness for the outer-modulus bias bound:
on `ouDiffusion one_pos` ($L = 1, \lambda = 1$) with $T = 1$, $K = 1$,
$f = \varphi_1 + \varphi_2$, $g = \varphi_1 - \varphi_2$, and the smooth consistent weight
$w(u) = 1 + 900 u - 2000 u^2$ ($w(0) = 1$), the true bias exceeds the outer-modulus bound
($\approx 6.886 > 1.411$). -/
theorem counterexample_prop_bias_gen_standard_HE :
    let D := ouDiffusion one_pos
    let hdec := semigroupDecayL2_ouDiffusion one_pos
    let f : ℝ → ℝ := ouHermiteOne + ouHermiteTwo
    let g : ℝ → ℝ := ouHermiteOne - ouHermiteTwo
    let hf : MemLpZero f 2 (gaussianReal 0 1) :=
      memLpZero_ouHermiteOne.to_two.add one_le_two memLpZero_ouHermiteTwo.to_two
    let hg : MemLpZero g 2 (gaussianReal 0 1) :=
      memLpZero_ouHermiteOne.to_two.sub one_le_two memLpZero_ouHermiteTwo.to_two
    let w : ℝ → ℝ := fun u ↦ 1 + 900 * u - 2000 * u ^ 2
    ContinuousOn w (Icc 0 1) ∧ w 0 = 1 ∧
      (1 : ℝ) * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
        (1 * |∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * Real.exp (-1 * 1 * u)| +
          Real.exp (-1 * 1) / 1) <
        |(∫ ω, heEstimator (fun (_ : Fin 1) ↦ D.traj) w f g 1 ω ∂ouSampleMeasure) -
          D.transportCoeff hdec hf hg| := by
  let D := ouDiffusion one_pos
  let hdec := semigroupDecayL2_ouDiffusion one_pos
  let f : ℝ → ℝ := ouHermiteOne + ouHermiteTwo
  let g : ℝ → ℝ := ouHermiteOne - ouHermiteTwo
  let hf : MemLpZero f 2 (gaussianReal 0 1) :=
    memLpZero_ouHermiteOne.to_two.add one_le_two memLpZero_ouHermiteTwo.to_two
  let hg : MemLpZero g 2 (gaussianReal 0 1) :=
    memLpZero_ouHermiteOne.to_two.sub one_le_two memLpZero_ouHermiteTwo.to_two
  let w : ℝ → ℝ := fun u ↦ 1 + 900 * u - 2000 * u ^ 2
  have hw_cont : ContinuousOn w (Icc 0 1) := by dsimp only [w]; fun_prop
  have hw0 : w 0 = 1 := by simp [w]
  refine ⟨hw_cont, hw0, ?_⟩
  let b := gaussianHermiteHilbertBasis ℝ
  have hf_lp : hf.memLp.toLp f = b 1 + b 2 := by
    apply Lp.ext_iff.mpr
    filter_upwards [hf.memLp.coeFn_toLp, Lp.coeFn_add (b 1) (b 2),
      toLp_ouHermiteOne_eq ▸ memLpZero_ouHermiteOne.to_two.memLp.coeFn_toLp,
      toLp_ouHermiteTwo_eq ▸ memLpZero_ouHermiteTwo.to_two.memLp.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; simp [f]
  have hg_lp : hg.memLp.toLp g = b 1 - b 2 := by
    apply Lp.ext_iff.mpr
    filter_upwards [hg.memLp.coeFn_toLp, Lp.coeFn_sub (b 1) (b 2),
      toLp_ouHermiteOne_eq ▸ memLpZero_ouHermiteOne.to_two.memLp.coeFn_toLp,
      toLp_ouHermiteTwo_eq ▸ memLpZero_ouHermiteTwo.to_two.memLp.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]; simp [g]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hnf : ‖hf.memLp.toLp f‖ = Real.sqrt 2 := by
    rw [hf_lp, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, horth 1 1, horth 1 2, horth 2 1, horth 2 2]
    norm_num
  have hng : ‖hg.memLp.toLp g‖ = Real.sqrt 2 := by
    rw [hg_lp, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_sub_right, horth 1 1, horth 1 2, horth 2 1, horth 2 2]
    norm_num
  have hcorr {t : ℝ} (ht : 0 ≤ t) :
      ⟪hf.memLp.toLp f, D.semigroup t.toNNReal (hg.memLp.toLp g)⟫_ℝ =
        Real.exp (-t) - Real.exp (-2 * t) := by
    rw [hf_lp, hg_lp, ouDiffusion_semigroup, map_sub,
      ouContractionSemigroup_gaussianHermiteHilbertBasis zero_le_one,
      ouContractionSemigroup_gaussianHermiteHilbertBasis zero_le_one,
      inner_sub_right, inner_smul_right, inner_smul_right, inner_add_left, inner_add_left,
      horth 1 1, horth 2 1, horth 1 2, horth 2 2, Real.coe_toNNReal t ht]
    norm_num
  rw [expect_heEstimator_sub_transportCoeff_eq hdec D.isIIDReplicas_one hw_cont hf hg zero_lt_one,
    hnf, hng]
  have hI1 : (∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) *
        ⟪hf.memLp.toLp f, D.semigroup (u * 1).toNNReal (hg.memLp.toLp g)⟫_ℝ) =
      (19298 * Real.exp (-1) - 7099) - ((7197 / 4 : ℝ) * Real.exp (-2) - 999 / 4) := by
    have hcongr : (∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) *
          ⟪hf.memLp.toLp f, D.semigroup (u * 1).toNNReal (hg.memLp.toLp g)⟫_ℝ) =
        ∫ u in (0 : ℝ)..1, ((1 - w u * (1 - u)) * Real.exp (-u) -
          (1 - w u * (1 - u)) * Real.exp (-2 * u)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        rw [mul_one, hcorr hu.1]; ring
    rw [hcongr, intervalIntegral.integral_sub
      ((by dsimp only [w]; fun_prop : Continuous fun u : ℝ ↦
        (1 - w u * (1 - u)) * Real.exp (-u)).intervalIntegrable 0 1)
      ((by dsimp only [w]; fun_prop : Continuous fun u : ℝ ↦
        (1 - w u * (1 - u)) * Real.exp (-2 * u)).intervalIntegrable 0 1)]
    exact congrArg₂ (· - ·) integral_poly_exp_neg_one integral_poly_exp_neg_two
  have htail : (∫ t in Ioi (1 : ℝ),
        ⟪hf.memLp.toLp f, D.semigroup t.toNNReal (hg.memLp.toLp g)⟫_ℝ) =
      Real.exp (-1) - (1 / 2 : ℝ) * Real.exp (-2) := by
    have hcongr : (∫ t in Ioi (1 : ℝ),
          ⟪hf.memLp.toLp f, D.semigroup t.toNNReal (hg.memLp.toLp g)⟫_ℝ) =
        ∫ t in Ioi (1 : ℝ), (Real.exp (-1 * t) - Real.exp (-2 * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ by
        rw [hcorr (by linarith), neg_one_mul]
    rw [hcongr, integral_sub (integrableOn_exp_mul_Ioi (by norm_num) 1)
      (integrableOn_exp_mul_Ioi (by norm_num) 1),
      integral_exp_mul_Ioi (by norm_num) 1, integral_exp_mul_Ioi (by norm_num) 1]
    norm_num; ring
  have hrhs_int : (∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * Real.exp (-1 * 1 * u)) =
      19298 * Real.exp (-1) - 7099 := by
    simpa [w, neg_one_mul] using integral_poly_exp_neg_one
  rw [hI1, htail, hrhs_int]
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hinv_eq : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hinv2_eq : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  have he1_lo : (0.367879441 : ℝ) < Real.exp (-1) := by
    rw [hinv_eq, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]; nlinarith
  have he1_hi : Real.exp (-1) < (0.367879442 : ℝ) := by
    rw [hinv_eq, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; nlinarith
  have he2_lo : (0.135335 : ℝ) < Real.exp (-2) := by rw [hinv2_eq]; nlinarith
  have he2_hi : Real.exp (-2) < (0.135336 : ℝ) := by rw [hinv2_eq]; nlinarith
  have hsq2 : (1 : ℝ) * Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [hsq2, abs_of_pos (by linarith : 0 < 19298 * Real.exp (-1) - 7099)]
  have hneg_goal : -(1 * ((19298 * Real.exp (-1) - 7099) -
      ((7197 / 4 : ℝ) * Real.exp (-2) - 999 / 4))) -
      (Real.exp (-1) - (1 / 2 : ℝ) * Real.exp (-2)) < 0 := by linarith
  rw [abs_of_neg hneg_goal]
  linarith

private lemma integral_sq_heEstimator_pi_eq_variance_add_sq {K : ℕ}
    (D : StationaryItoDiffusion (gaussianReal 0 1) ouFiltration ouBrownian ouSampleMeasure)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_abs : IntegrableOn (fun u ↦ (1 - u) * |w u|) (Ico 0 1) volume)
    {f g : ℝ → ℝ} (hf : MemLp f 4 (gaussianReal 0 1)) (hg : MemLp g 4 (gaussianReal 0 1))
    {T : ℝ} (hT : 0 < T) :
    let X : Fin K → ℝ≥0 → (Fin K → OUSampleSpace) → ℝ := fun k t ω ↦ D.traj t (ω k)
    let P : Measure (Fin K → OUSampleSpace) := Measure.pi fun _ : Fin K ↦ ouSampleMeasure
    ∫ ω, (heEstimator X w f g T ω) ^ 2 ∂P =
      variance (heEstimator X w f g T) P + (∫ ω, heEstimator X w f g T ω ∂P) ^ 2 := by
  intro X P
  have h1 : MemLp (heSingle D w f g T) 2 ouSampleMeasure :=
    memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hw_m hw_abs hf hg hT
  have hmem : MemLp (heEstimator X w f g T) 2 P := by
    have heq : heEstimator X w f g T = fun ω ↦
        (K : ℝ)⁻¹ * ∑ k : Fin K, heSingle D w f g T (ω k) := by
      ext ω; rw [heEstimator_apply, Finset.mul_sum]; simp only [heSingle_apply, X]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    let Fk : Fin K → (Fin K → OUSampleSpace) → ℝ := fun k ω ↦ heSingle D w f g T (ω k)
    have hFk (k : Fin K) : MemLp (Fk k) 2 P := by
      have hlaw : HasLaw (fun ω : Fin K → OUSampleSpace ↦ ω k) ouSampleMeasure P :=
        ⟨(measurable_pi_apply k).aemeasurable,
          (measurePreserving_eval (fun _ : Fin K ↦ ouSampleMeasure) k).map_eq⟩
      exact hlaw.memLp_comp h1
    have hsum : MemLp (fun ω ↦ ∑ k : Fin K, Fk k ω) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ hFk k
    rw [heq]
    exact hsum.const_mul (K : ℝ)⁻¹
  have hv := variance_eq_sub hmem
  simp only [Pi.pow_apply] at hv
  linarith

/-- Counterexample witness for $K^{-1}$-scaled uncentered second moment when $K > 1$:
on `ouDiffusion one_pos` ($L_4 = \sqrt{3}, \lambda_4 = 1$) with $K = 30$,
$w \equiv 1$, and $f = g = \varphi_1$, the second moment satisfies
$\mathbf{E}[(\widehat{\rho}^{\mathrm{HE}}_{30, T})^2] \to 32 / 30$, strictly exceeding both the
$2 / \lambda_4$ RHS ($18 / 30$) and the repaired $4 / \lambda_4^2$ variance RHS ($27 / 30$). -/
theorem counterexample_regularity_asym_var_second_moment_of_K_gt_one :
    let D := ouDiffusion one_pos
    let L4 : ℝ := Real.sqrt 3
    let lam4 : ℝ := 1
    let w : ℝ → ℝ := fun _ ↦ 1
    let X : Fin 30 → ℝ≥0 → (Fin 30 → OUSampleSpace) → ℝ := fun k t ω ↦ D.traj t (ω k)
    let P : Measure (Fin 30 → OUSampleSpace) := Measure.pi fun _ : Fin 30 ↦ ouSampleMeasure
    SemigroupDecayL4 D L4 lam4 ∧ IsIIDReplicas D X P ∧
      Tendsto (fun T : ℝ ↦ ∫ ω, (heEstimator X w ouHermiteOne ouHermiteOne T ω) ^ 2 ∂P)
        atTop (𝓝 (32 / 30 : ℝ)) ∧
      (L4 ^ 2 * (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 2 *
          (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 2 / (30 : ℝ)) *
        (|w 0| ^ 2 / lam4 ^ 2 + (2 / lam4) * heWeightFactor w) < (32 / 30 : ℝ) ∧
      (L4 ^ 2 * (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 2 *
          (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 2 / (30 : ℝ)) *
        (|w 0| ^ 2 / lam4 ^ 2 + (4 / lam4 ^ 2) * heWeightFactor w) < (32 / 30 : ℝ) := by
  let D := ouDiffusion one_pos
  let hdec := semigroupDecayL2_ouDiffusion one_pos
  let hrep := isIIDReplicas_pi D 30
  let w : ℝ → ℝ := fun _ ↦ 1
  let X : Fin 30 → ℝ≥0 → (Fin 30 → OUSampleSpace) → ℝ := fun k t ω ↦ D.traj t (ω k)
  let P : Measure (Fin 30 → OUSampleSpace) := Measure.pi fun _ : Fin 30 ↦ ouSampleMeasure
  have hw_fac : heWeightFactor w = 1 / 2 := by
    rw [heWeightFactor_def]
    have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) ((1 - v) * w v ^ 2) v :=
      fun v _ ↦ by
        have h := (hasDerivAt_id v).sub (((hasDerivAt_pow 2 v).div_const 2))
        exact h.congr_deriv (by dsimp only [w]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by dsimp only [w]; fun_prop : Continuous fun v : ℝ ↦ (1 - v) * w v ^ 2).intervalIntegrable
        0 1)]; norm_num
  have hrho : D.transportCoeff hdec memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two =
      1 := by
    simpa only [inv_one] using transportCoeff_ouHermiteOne one_pos
  have hmean : Tendsto (fun T : ℝ ↦ ∫ ω, heEstimator X w ouHermiteOne ouHermiteOne T ω ∂P)
      atTop (𝓝 1) := by
    have hm := tendsto_expect_heEstimator hdec hrep continuousOn_const rfl
      memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two
    change Tendsto (fun T : ℝ ↦ ∫ ω, heEstimator X w ouHermiteOne ouHermiteOne T ω ∂P)
      atTop (𝓝 1)
    rwa [hrho] at hm
  have hvar : Tendsto (fun T : ℝ ↦ variance (heEstimator X w ouHermiteOne ouHermiteOne T) P)
      atTop (𝓝 (2 / 30 : ℝ)) := by
    have hv := tendsto_variance_heEstimator hdec hrep (w := w) contDiff_const.contDiffOn
      memLpZero_ouHermiteOne memLpZero_ouHermiteOne (memLp_four_poissonSol_ouHermiteOne one_pos)
      (memLp_four_poissonSol_ouHermiteOne one_pos) (memLp_chi_poissonSol_ouHermiteOne one_pos)
      (memLp_chi_poissonSol_ouHermiteOne one_pos)
    change Tendsto (fun T : ℝ ↦ variance (heEstimator X w ouHermiteOne ouHermiteOne T) P)
      atTop (𝓝 (2 / 30 : ℝ))
    rw [hrho, hw_fac, mul_one, mul_one,
      show 4 * (1 / 2 : ℝ) / ((30 : ℕ) : ℝ) = 2 / 30 by norm_num] at hv
    exact hv
  have hsq_lim : Tendsto
      (fun T : ℝ ↦ ∫ ω, (heEstimator X w ouHermiteOne ouHermiteOne T ω) ^ 2 ∂P)
      atTop (𝓝 (32 / 30 : ℝ)) := by
    have hsum : Tendsto (fun T : ℝ ↦ variance (heEstimator X w ouHermiteOne ouHermiteOne T) P +
        (∫ ω, heEstimator X w ouHermiteOne ouHermiteOne T ω ∂P) ^ 2) atTop (𝓝 (32 / 30 : ℝ)) := by
      rw [show (32 / 30 : ℝ) = (2 / 30 : ℝ) + 1 ^ 2 by norm_num]
      exact hvar.add (hmean.pow 2)
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    dsimp only
    exact (integral_sq_heEstimator_pi_eq_variance_add_sq D aestronglyMeasurable_const
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const |>.integrableOn_Icc
        |>.mono_set Ico_subset_Icc_self) memLpZero_ouHermiteOne.memLp
      memLpZero_ouHermiteOne.memLp hT).symm
  refine ⟨semigroupDecayL4_ouDiffusion one_pos, hrep, hsq_lim, ?_, ?_⟩
  · rw [eLpNorm_ouHermiteOne_four_sq, hw_fac, Real.sq_sqrt (by norm_num)]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [mul_assoc (3 : ℝ), h3]; dsimp only [w]; norm_num
  · rw [eLpNorm_ouHermiteOne_four_sq, hw_fac, Real.sq_sqrt (by norm_num)]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [mul_assoc (3 : ℝ), h3]; dsimp only [w]; norm_num

/-- Counterexample witness for the weight-factor prefactor $2 / \lambda_4$ vs. $4 / \lambda_4^2$:
on `ouDiffusion` with rate $\gamma = 1/10$ ($L_4 = \sqrt{3}, \lambda_4 = 1/10$), $K = 1$,
$w(u) = u$, and $f = g = \varphi_1$, $\mathbf{E}[(\widehat{\rho}^{\mathrm{HE}}_{1, T})^2]
\to 100 / 3$, strictly exceeding the $2 / \lambda_4$ bound ($15$). -/
theorem counterexample_regularity_asym_var_prefactor :
    let hγ : (0 : ℝ) < 1 / 10 := by norm_num
    let D := ouDiffusion hγ
    let L4 : ℝ := Real.sqrt 3
    let lam4 : ℝ := 1 / 10
    let w : ℝ → ℝ := fun u ↦ u
    SemigroupDecayL4 D L4 lam4 ∧
      Tendsto (fun T : ℝ ↦ ∫ ω, (heSingle D w ouHermiteOne ouHermiteOne T ω) ^ 2 ∂ouSampleMeasure)
        atTop (𝓝 (100 / 3 : ℝ)) ∧
      L4 ^ 2 * (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 2 *
          (eLpNorm ouHermiteOne 4 (gaussianReal 0 1)).toReal ^ 2 *
        (|w 0| ^ 2 / lam4 ^ 2 + (2 / lam4) * heWeightFactor w) < (100 / 3 : ℝ) := by
  let hγ : (0 : ℝ) < 1 / 10 := by norm_num
  let D := ouDiffusion hγ
  let hdec := semigroupDecayL2_ouDiffusion hγ
  let w : ℝ → ℝ := fun u ↦ u
  have hw_cont : ContinuousOn w (Icc 0 1) := continuousOn_id
  have hw_cd : ContDiffOn ℝ 2 w (Icc 0 1) := contDiff_id.contDiffOn
  have hw_fac : heWeightFactor w = 1 / 12 := by
    rw [heWeightFactor_def]
    have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 - x ^ 4 / 4)
        ((1 - v) * w v ^ 2) v := fun v _ ↦ by
      have h := ((hasDerivAt_pow 3 v).div_const 3).sub ((hasDerivAt_pow 4 v).div_const 4)
      exact h.congr_deriv (by dsimp only [w]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by dsimp only [w]; fun_prop : Continuous fun v : ℝ ↦ (1 - v) * w v ^ 2).intervalIntegrable
        0 1)]; norm_num
  have hrho : D.transportCoeff hdec memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two =
      10 := by rw [transportCoeff_ouHermiteOne hγ]; norm_num
  have hmean :
      Tendsto (fun T : ℝ ↦ ∫ ω, heSingle D w ouHermiteOne ouHermiteOne T ω ∂ouSampleMeasure)
      atTop (𝓝 0) := by
    let φ : ℝ → ℝ := fun u ↦ u * (1 - u)
    have hlim := tendsto_mul_integral_exp_atTop hγ
      (by dsimp only [φ]; fun_prop : Continuous φ).continuousOn.integrableOn_Icc
      (by dsimp only [φ]; fun_prop : Continuous φ).continuousWithinAt
    rw [show (1 / 10 : ℝ)⁻¹ * φ 0 = 0 by simp [φ]] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    dsimp only
    have h1 : heSingle D w ouHermiteOne ouHermiteOne T =
        heEstimator (fun (_ : Fin 1) ↦ D.traj) w ouHermiteOne ouHermiteOne T := by
      ext ω; rw [heSingle_apply, heEstimator_apply, Finset.univ_unique, Finset.sum_singleton]; simp
    rw [h1, integral_heEstimator_eq D.isIIDReplicas_one hw_cont
      memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two hT]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [ouDiffusion_semigroup, toLp_ouHermiteOne_eq,
      ouContractionSemigroup_gaussianHermiteHilbertBasis hγ.le, inner_smul_right,
      (orthonormal_iff_ite.mp (gaussianHermiteHilbertBasis ℝ).orthonormal) 1 1,
      Real.coe_toNNReal _ (mul_nonneg hu.1 hT.le)]
    simp only [↓reduceIte, mul_one, Nat.cast_one, φ, w]
    rw [show (-(1 / 10 : ℝ) * T * u) = -(1 / 10) * (u * T) by ring]
  have hvar : Tendsto (fun T : ℝ ↦ variance (heSingle D w ouHermiteOne ouHermiteOne T)
      ouSampleMeasure) atTop (𝓝 (100 / 3 : ℝ)) := by
    have hv := tendsto_variance_heSingle_of_contDiffOn (w := w) D hdec memLpZero_ouHermiteOne
      memLpZero_ouHermiteOne (memLp_four_poissonSol_ouHermiteOne hγ)
      (memLp_four_poissonSol_ouHermiteOne hγ)
      ((memLp_chi_poissonSol_ouHermiteOne hγ).mono_exponent (by norm_num))
      (memLp_chi_poissonSol_ouHermiteOne hγ) hw_cd
    change Tendsto (fun T : ℝ ↦ variance (heSingle D w ouHermiteOne ouHermiteOne T)
      ouSampleMeasure) atTop (𝓝 (100 / 3 : ℝ))
    rw [hw_fac, hrho, show (4 : ℝ) * (1 / 12) * 10 * 10 = 100 / 3 by norm_num] at hv
    exact hv
  have hsq_lim : Tendsto
      (fun T : ℝ ↦ ∫ ω, (heSingle D w ouHermiteOne ouHermiteOne T ω) ^ 2 ∂ouSampleMeasure)
      atTop (𝓝 (100 / 3 : ℝ)) := by
    have hsum : Tendsto (fun T : ℝ ↦ variance (heSingle D w ouHermiteOne ouHermiteOne T)
        ouSampleMeasure +
        (∫ ω, heSingle D w ouHermiteOne ouHermiteOne T ω ∂ouSampleMeasure) ^ 2)
        atTop (𝓝 (100 / 3 : ℝ)) := by
      rw [show (100 / 3 : ℝ) = (100 / 3 : ℝ) + 0 ^ 2 by norm_num]
      exact hvar.add (hmean.pow 2)
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    dsimp only
    have hmem : MemLp (heSingle D w ouHermiteOne ouHermiteOne T) 2 ouSampleMeasure :=
      memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D continuous_id.aestronglyMeasurable
        (((continuousOn_const.sub continuousOn_id).mul
          continuousOn_id.abs).integrableOn_Icc.mono_set Ico_subset_Icc_self)
        memLpZero_ouHermiteOne.memLp memLpZero_ouHermiteOne.memLp hT
    have hv := variance_eq_sub hmem
    simp only [Pi.pow_apply] at hv
    linarith
  refine ⟨semigroupDecayL4_ouDiffusion hγ, hsq_lim, ?_⟩
  rw [eLpNorm_ouHermiteOne_four_sq, hw_fac, Real.sq_sqrt (by norm_num)]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [mul_assoc (3 : ℝ), h3]; dsimp only [w]; norm_num

end StatementDiscrepancyCounterexamples

end Papers.arxiv_2410_00278
end
end
