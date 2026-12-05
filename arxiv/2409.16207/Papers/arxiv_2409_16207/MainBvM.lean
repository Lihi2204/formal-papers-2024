module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.Defs
public import Papers.arxiv_2409_16207.Examples
public import Papers.arxiv_2409_16207.AR1Counterexample
public import Papers.arxiv_2409_16207.LAN

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2409_16207.DesignSpectral
import Papers.arxiv_2409_16207.GeneralBvM
import Papers.arxiv_2409_16207.HellingerContraction
import Papers.arxiv_2409_16207.MarginalParametric
import Papers.arxiv_2409_16207.MarginalParametricFlat
import Papers.arxiv_2409_16207.PriorBernstein
import Papers.arxiv_2409_16207.SecondOrderCorrectness
import Papers.arxiv_2409_16207.SpectralSpace
import Papers.arxiv_2409_16207.ToeplitzWhittle
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Main Bernstein–von Mises Theorem and Joint Posterior Concentration

Formalizes the main results of Claudia Kirch, Alexander Meier, Renate Meyer, and Yifu Tang,
*"Asymptotic considerations in a Bayesian linear model with nonparametrically modelled time series
innovations"* (`arXiv:2409.16207v1`), proved under standard Lean axioms:

1. **Theorem 9 (`\label{th:jointContr}`)**: Joint posterior concentration on `Θ_n ×ˢ ℋ_n` in both
   `whittleLinearLaw`-probability (`P_{W;0}^n`) and `trueObsLaw`-probability (`P₀^n`).
2. **Theorem 1 (`\label{eq:bvmLinearModel}`)**: Semiparametric Bernstein–von Mises theorem for the
   marginal regression-coefficient Whittle pseudo-posterior `P_{W;τ₀,τ₁}^n(θ ∈ · | Z_n)` toward
   `N_r(V_{W;n} \tilde X_nᵀ D_{n,0}⁻¹ \tilde Z_n, V_{W;n})` in both `P_{W;0}^n`- and
   `P₀^n`-probability.
3. **Second-order correctness BvM corollaries (`\label{rem_whittle_ML}`,
   `\label{eq_second_order}`)**:
   replacement of `V_{W;n}` by the true frequentist covariance `V_{0;n}` under
   `\eqref{eq_second_order}` (including the concrete unknown-mean and linear-trend
   specializations, and failure of second-order correctness in the causal AR(1) boundary-spike
   counterexample).
4. **Joint non-vacuity**: explicit intended-domain instantiation of `HasBvMLinearModelSetup`
   combining the 2-parameter linear-trend design, causal AR(1) spectral density (`α₀ = 1/2`),
   standard `N_2(0, I_2)` prior on `θ`, homogeneous Gamma process `GP(1, 1)`, and geometric degree
   prior `p(j) = 2⁻ʲ`.

## Main declarations

- `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_thetaConcSet_nuisanceConcSet_whittleLaw`,
  `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_thetaConcSet_nuisanceConcSet_trueObsLaw`:
  Theorem 9 (`\label{th:jointContr}`).
- `Papers.«arxiv-2409.16207».tendsto_tvDistHalf_whittleMarginalPosterior_whittleLaw`,
  `Papers.«arxiv-2409.16207».tendsto_tvDistHalf_whittleMarginalPosterior_trueObsLaw`:
  Theorem 1 (`\label{eq:bvmLinearModel}`).
- `Papers.«arxiv-2409.16207».tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov`,
  `Papers.«arxiv-2409.16207».tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_meanDesign`,
  `Papers.«arxiv-2409.16207».tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_linearSlope`,
  `Papers.«arxiv-2409.16207».not_tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_spike_ar1`:
  second-order correctness BvM corollaries and counterexample.
- `Papers.«arxiv-2409.16207».geomDegreePrior`,
  `Papers.«arxiv-2409.16207».hasBvMLinearModelSetup_linearTrend_ar1`,
  `Papers.«arxiv-2409.16207».exists_hasBvMLinearModelSetup_linearTrend_ar1`:
  concrete intended-domain joint non-vacuity of all hypotheses of Theorem 1.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - `\label{eq:bvmLinearModel}` (L324–336, proof L687–709):
    `tendsto_tvDistHalf_whittleMarginalPosterior_trueObsLaw` and `_whittleLaw`.
  - `\label{rem_whittle_ML}`, `\label{eq_second_order}` (L340–360):
    `tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov` and example corollaries.
  - `\label{th:jointContr}` (L1157–1189):
    `tendsto_whittleJointPosterior_thetaConcSet_nuisanceConcSet_whittleLaw` and `_trueObsLaw`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Joint Conditional Nuisance Posterior Concentration (Theorem 9) -/

section JointConcentration

private lemma toEuclideanLin_mul_apply_local {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply_local {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inner_toEuclideanLin_left_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_toEuclideanLin_diagonal_self_local {n : ℕ} (d : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (Matrix.diagonal d).toEuclideanLin v⟫ = ∑ k : Fin n, d k * (v k) ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((Matrix.diagonal d).toEuclideanLin v) k = d k * v k := by
    change ((Matrix.diagonal d) *ᵥ v.ofLp) k = d k * v k
    rw [Matrix.mulVec_diagonal]
  simp only [RCLike.inner_apply, conj_trivial, hk]
  ring

private lemma whittlePrecision_quad_le_inv_two_pi_tau_zero {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) ℝ) {f₀ : SpecFun} {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hf₀ : ∀ ω : SpecDom, τ₀ < f₀ ω) (v : EuclideanSpace ℝ (Fin r)) :
    ⟪v, (whittlePrecision X f₀).toEuclideanLin v⟫ ≤
      (2 * Real.pi * τ₀)⁻¹ * ‖X.toEuclideanLin v‖ ^ 2 := by
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hτ₀.trans (hf₀ ω)
  set y : EuclideanSpace ℝ (Fin n) := (freqDesign X).toEuclideanLin v
  have hy_norm : ‖y‖ ^ 2 = ‖X.toEuclideanLin v‖ ^ 2 := by
    have hy_eq : y = freqObs (X.toEuclideanLin v) := by
      dsimp only [y]
      rw [freqDesign_def, toEuclideanLin_mul_apply_local, freqObs_apply]
    rw [hy_eq, norm_freqObs]
  have hquad : ⟪v, (whittlePrecision X f₀).toEuclideanLin v⟫ =
      ∑ k : Fin n, (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ * (y k) ^ 2 := by
    rw [whittlePrecision_def, whittleDiag_inv n hf₀_pos, Matrix.mul_assoc,
      toEuclideanLin_mul_apply_local, toEuclideanLin_mul_apply_local,
      ← inner_toEuclideanLin_left_local]
    exact inner_toEuclideanLin_diagonal_self_local _ y
  have hsum_y : ∑ k : Fin n, (y k) ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hquad, ← hy_norm, ← hsum_y, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle : (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ ≤ (2 * Real.pi * τ₀)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hf₀ (whittleFreq n k)).le (by positivity))
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma measurableSet_nuisanceConcSet_local (τ₀ τ₁ : ℝ) (f₀ : SpecFun) (n : ℕ) :
    MeasurableSet (nuisanceConcSet τ₀ τ₁ f₀ n) := by
  rw [show nuisanceConcSet τ₀ τ₁ f₀ n =
      specTruncSet τ₀ τ₁ ∩ {f : SpecFun | ‖f - f₀‖ ≤ 1 / Real.log (n : ℝ)} from
    Set.ext fun _ ↦ mem_nuisanceConcSet_iff]
  exact (measurableSet_specTruncSet τ₀ τ₁).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet

private lemma setup_tau_lt {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))} {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁) :
    τ₀ < τ₁ := by
  have h1 : τ₀ < f₀ zeroSpecDom := hSetup.tau_zero_lt_f zeroSpecDom
  have h2 : f₀ zeroSpecDom ≤ ‖f₀‖ :=
    (le_abs_self _).trans (Real.norm_eq_abs _ ▸ f₀.norm_coe_le_norm zeroSpecDom)
  have h3 : ‖f₀‖ ≤ specLipNorm f₀ := norm_le_specLipNorm f₀
  linarith [hSetup.lipNorm_lt_tau_one]

/-- **Theorem 9 (`\label{th:jointContr}`, `whittleLinearLaw`-probability)**:
Under the standing model assumptions `HasBvMLinearModelSetup`, the joint Whittle pseudo-posterior
concentrates on `Θ_n ×ˢ ℋ_n` in `P_{W;0}^n`-probability. -/
theorem tendsto_whittleJointPosterior_thetaConcSet_nuisanceConcSet_whittleLaw
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | δ ≤
        |(whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          (thetaConcSet Set.univ θ₀ (whittlePrecision (X n) f₀)
            (isHermitian_whittlePrecision (X n) f₀) ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) - 1|})
      atTop (𝓝 0) := by
  have hτ₀ : 0 < τ₀ := hSetup.tau_zero_pos
  have hτ₀₁ : τ₀ < τ₁ := setup_tau_lt hSetup
  have hθ_prob : IsProbabilityMeasure πθ := (isThetaPriorAssump_def πθ θ₀ ▸ hSetup.thetaPrior).1
  have ⟨hS_ev, hS_lim⟩ := tendsto_minEigenvalue_whittlePrecision hSetup.design hSetup.spectral
  let M : ℕ → ℝ := fun n ↦
    Real.sqrt (2 * Real.pi * τ₀) *
      Real.sqrt (Real.sqrt (max 0 (isHermitian_whittlePrecision (X n) f₀).minEigenvalue))
  have hM_lim : Tendsto M atTop atTop := by
    have hmax : Tendsto
        (fun n ↦ max (0 : ℝ) (isHermitian_whittlePrecision (X n) f₀).minEigenvalue)
        atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_max_right 0 _) hS_lim
    have hsqrt1 : Tendsto
        (fun n ↦ Real.sqrt (max (0 : ℝ) (isHermitian_whittlePrecision (X n) f₀).minEigenvalue))
        atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hmax.eventually_ge_atTop (max b 0 ^ 2))
      exact ⟨N, fun n hn ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
    have hsqrt2 : Tendsto
        (fun n ↦ Real.sqrt (Real.sqrt
          (max (0 : ℝ) (isHermitian_whittlePrecision (X n) f₀).minEigenvalue)))
        atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hsqrt1.eventually_ge_atTop (max b 0 ^ 2))
      exact ⟨N, fun n hn ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
    exact hsqrt2.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
  have h1 := tendsto_whittleJointPosterior_nuisanceConcSet_whittleLaw hSetup (half_pos hδ)
  have h2 := tendsto_whittleJointPosterior_marginalParametric_whittleLaw_of_setup hSetup hM_lim
    (half_pos hδ)
  have hsum : Tendsto (fun n : ℕ ↦
      (whittleLinearLaw (X n) θ₀ f₀).real
        {z | δ / 2 ≤ |(whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          (Set.univ ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) - 1|} +
      (whittleLinearLaw (X n) θ₀ f₀).real
        {z | δ / 2 ≤ (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hS_lim.eventually_ge_atTop 0] with n hlam_nn
  have : IsProbabilityMeasure (whittleLinearLaw (X n) θ₀ f₀) :=
    whittleLinearLaw_def (X n) θ₀ f₀ ▸ inferInstance
  have hsub : {z : EuclideanSpace ℝ (Fin n) | δ ≤
        |(whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          (thetaConcSet Set.univ θ₀ (whittlePrecision (X n) f₀)
            (isHermitian_whittlePrecision (X n) f₀) ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) - 1|} ⊆
      {z | δ / 2 ≤ |(whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          (Set.univ ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) - 1|} ∪
      {z | δ / 2 ≤ (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)} := by
    intro z hz
    change δ ≤ _ at hz
    let μ := whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z
    have hμ_prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_whittleJointPosterior (X n) πθ hSetup.gammaPrior hSetup.degreePrior
        hτ₀ hτ₀₁ z
    set Θn := thetaConcSet Set.univ θ₀ (whittlePrecision (X n) f₀)
      (isHermitian_whittlePrecision (X n) f₀)
    set Hn := nuisanceConcSet τ₀ τ₁ f₀ n
    set Γn := {θ : EuclideanSpace ℝ (Fin r) | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖}
    have hle1 : μ.real (Θn ×ˢ Hn) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hle2 : μ.real (Set.univ ×ˢ Hn) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hcov : Set.univ ×ˢ Hn ⊆ (Θn ×ˢ Hn) ∪ (Γn ×ˢ Hn) := by
      rintro ⟨θ, f⟩ ⟨_, hf⟩
      by_cases hθ : M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖
      · exact Or.inr ⟨hθ, hf⟩
      · refine Or.inl ⟨mem_thetaConcSet_iff.mpr ⟨Set.mem_univ _, ?_⟩, hf⟩
        have hlt : ‖(X n).toEuclideanLin (θ - θ₀)‖ < M n := lt_of_not_ge hθ
        have hsq : ‖(X n).toEuclideanLin (θ - θ₀)‖ ^ 2 ≤ (M n) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg ((X n).toEuclideanLin (θ - θ₀))]) hlt.le
        have hMsq : (M n) ^ 2 = (2 * Real.pi * τ₀) *
            Real.sqrt (isHermitian_whittlePrecision (X n) f₀).minEigenvalue := by
          dsimp only [M]
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Real.sqrt_nonneg _),
            max_eq_right hlam_nn]
        calc ⟪θ - θ₀, (whittlePrecision (X n) f₀).toEuclideanLin (θ - θ₀)⟫
            ≤ (2 * Real.pi * τ₀)⁻¹ * ‖(X n).toEuclideanLin (θ - θ₀)‖ ^ 2 :=
              whittlePrecision_quad_le_inv_two_pi_tau_zero (X n) hτ₀ hSetup.tau_zero_lt_f (θ - θ₀)
          _ ≤ (2 * Real.pi * τ₀)⁻¹ * (M n) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = Real.sqrt (isHermitian_whittlePrecision (X n) f₀).minEigenvalue := by
              rw [hMsq, inv_mul_cancel_left₀ (by positivity)]
    have hunion : μ.real (Set.univ ×ˢ Hn) ≤ μ.real (Θn ×ˢ Hn) + μ.real (Γn ×ˢ Hn) :=
      (measureReal_mono hcov).trans (measureReal_union_le _ _)
    have habs1 : |μ.real (Θn ×ˢ Hn) - 1| = 1 - μ.real (Θn ×ˢ Hn) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    have habs2 : |μ.real (Set.univ ×ˢ Hn) - 1| = 1 - μ.real (Set.univ ×ˢ Hn) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle2), neg_sub]
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [hz, habs1, habs2, hunion, hnot.1, hnot.2]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- **Theorem 9 (`\label{th:jointContr}`, `trueObsLaw`-probability)**:
Transfer of joint posterior concentration on `Θ_n ×ˢ ℋ_n` from `P_{W;0}^n` to the true stationary
Gaussian observation law `P₀^n` via mutual contiguity. -/
theorem tendsto_whittleJointPosterior_thetaConcSet_nuisanceConcSet_trueObsLaw
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | δ ≤
        |(whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          (thetaConcSet Set.univ θ₀ (whittlePrecision (X n) f₀)
            (isHermitian_whittlePrecision (X n) f₀) ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) - 1|})
      atTop (𝓝 0) :=
  tendsto_trueObsLaw_of_tendsto_whittleLinearLaw hSetup.spectral X θ₀ _
    (tendsto_whittleJointPosterior_thetaConcSet_nuisanceConcSet_whittleLaw hSetup hδ)

end JointConcentration

/-! ### 2. Semiparametric Bernstein–von Mises Theorem (Theorem 1) -/

section MainBvMTheorem

/-- **Theorem 1 (`\label{eq:bvmLinearModel}`, `whittleLinearLaw`-probability)**:
Under `HasBvMLinearModelSetup`, the marginal Whittle pseudo-posterior of the linear regression
coefficient `θ` converges in total variation to `N_r(\hat θ_n(f₀), V_{W;n})` in
`P_{W;0}^n`-probability. -/
theorem tendsto_tvDistHalf_whittleMarginalPosterior_whittleLaw
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | ε ≤ tvDistHalf
        (whittleMarginalPosterior (X n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z)
          (whittleAsympCov (X n) f₀))})
      atTop (𝓝 0) := by
  have hτ₀ : 0 < τ₀ := hSetup.tau_zero_pos
  have hτ₀₁ : τ₀ < τ₁ := setup_tau_lt hSetup
  have hf₀_spec : f₀ ∈ specTruncSet τ₀ τ₁ := mem_specTruncSet_iff.mpr
    ⟨hSetup.spectral.isSpecC1, fun ω ↦ (hSetup.tau_zero_lt_f ω).le,
      hSetup.lipNorm_lt_tau_one.le⟩
  have hθ_prob : IsProbabilityMeasure πθ := (isThetaPriorAssump_def πθ θ₀ ▸ hSetup.thetaPrior).1
  have hη_prob : IsProbabilityMeasure (truncBernsteinGammaPrior α β p τ₀ τ₁) :=
    isProbabilityMeasure_truncBernsteinGammaPrior hSetup.gammaPrior hSetup.degreePrior hτ₀ hτ₀₁
  obtain ⟨⟨N₀, hN₀_pd, hG_tight⟩, _, hR_conv⟩ := whittle_lan_theorem hSetup
  have hS_lim := (tendsto_minEigenvalue_whittlePrecision hSetup.design hSetup.spectral).2
  have hP₀_prob : ∀ n : ℕ, IsProbabilityMeasure (whittleLinearLaw (X (n + N₀)) θ₀ f₀) := fun n ↦ by
    rw [whittleLinearLaw_def]; infer_instance
  have hbvm := tendsto_tvDistHalf_marginalThetaPosterior_misspecified
    (P₀ := fun n : ℕ ↦ whittleLinearLaw (X (n + N₀)) θ₀ f₀)
    (Θ := Set.univ) MeasurableSet.univ
    (ℋ₀ := specTruncSet τ₀ τ₁) (measurableSet_specTruncSet τ₀ τ₁)
    θ₀ πθ (by simp)
    (truncBernsteinGammaPrior α β p τ₀ τ₁)
    (truncBernsteinGammaPrior_compl_specTruncSet α β p τ₀ τ₁)
    (lik := fun n θ f z ↦ whittleLinearPDFReal (X (n + N₀)) θ f z)
    (fun n z ↦ measurable_whittleLinearPDFReal_prod (X (n + N₀)) z)
    (fun n θ f z ↦ by
      rw [whittleLinearPDFReal_def]
      exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
    (fun n z θ _ f hf ↦ by
      rw [whittleLinearPDFReal_def]
      have hf_pos : ∀ ω : SpecDom, 0 < f ω := fun ω ↦
        hτ₀.trans_le ((mem_specTruncSet_iff.mp hf).2.1 ω)
      exact TauCeti.Probability.multivariateGaussianPDFReal_pos
        (whittleDiag_posDef (n + N₀) hf_pos).det_pos _ _)
    (H := fun n : ℕ ↦ nuisanceConcSet τ₀ τ₁ f₀ (n + N₀))
    (fun n ↦ measurableSet_nuisanceConcSet_local τ₀ τ₁ f₀ (n + N₀))
    (fun n _ hf ↦ (mem_nuisanceConcSet_iff.mp hf).1)
    (S := fun n : ℕ ↦ whittlePrecision (X (n + N₀)) f₀)
    (fun n ↦ hN₀_pd (n + N₀) (Nat.le_add_left N₀ n))
    (hS_lim.comp (tendsto_add_atTop_nat N₀))
    (G := fun n : ℕ ↦ whittleLANScore (X (n + N₀)) θ₀ f₀)
    (fun n ↦ measurable_whittleLANScore (X (n + N₀)) θ₀ f₀)
    hG_tight
    (R := fun n : ℕ ↦ whittleLANRem (X (n + N₀)) θ₀ f₀)
    hSetup.thetaPrior.exists_open_withDensity
    (fun n z θ _ f hf ↦ log_div_whittleLinearPDFReal_eq_lan (X (n + N₀)) θ₀ θ
      (fun ω ↦ hτ₀.trans_le ((mem_specTruncSet_iff.mp hf).2.1 ω))
      (hN₀_pd (n + N₀) (Nat.le_add_left N₀ n)) z)
    (fun n z ↦ bddAbove_whittleLANRem_ratio (X (n + N₀)) θ₀ hτ₀ hτ₀₁.le hf₀_spec
      (hN₀_pd (n + N₀) (Nat.le_add_left N₀ n)) z)
    (fun δ hδ ↦ (hR_conv δ hδ).comp (tendsto_add_atTop_nat N₀))
    (fun δ hδ ↦ by
      have hconc := (tendsto_whittleJointPosterior_thetaConcSet_nuisanceConcSet_whittleLaw
        hSetup hδ).comp (tendsto_add_atTop_nat N₀)
      exact hconc.congr fun n ↦ by
        simp only [Function.comp_apply, whittleJointPosterior_def, jointTruncPrior_def])
    ε hε
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine hbvm.congr fun n ↦ ?_
  congr 1
  ext z
  have hmean := (whittlePMLE_eq_add_sqrt_inv_whittleLANScore (X (n + N₀)) θ₀
    (hN₀_pd (n + N₀) (Nat.le_add_left N₀ n)) z).symm
  simp only [Set.mem_ofPred_eq, whittleMarginalPosterior_def, whittleJointPosterior_def,
    jointTruncPrior_def, marginalThetaPosterior_def, whittleAsympCov_def, hmean]

/-- **Theorem 1 (`\label{eq:bvmLinearModel}`, `trueObsLaw`-probability)**:
Under `HasBvMLinearModelSetup`, the marginal Whittle pseudo-posterior of the linear regression
coefficient `θ` converges in total variation to
`N_r(V_{W;n} \tilde X_nᵀ D_{n,0}⁻¹ \tilde Z_n, V_{W;n})` in true stationary Gaussian observation
probability `P₀^n`. -/
theorem tendsto_tvDistHalf_whittleMarginalPosterior_trueObsLaw
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | ε ≤ tvDistHalf
        (whittleMarginalPosterior (X n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z)
          (whittleAsympCov (X n) f₀))})
      atTop (𝓝 0) :=
  tendsto_trueObsLaw_of_tendsto_whittleLinearLaw hSetup.spectral X θ₀ _
    (tendsto_tvDistHalf_whittleMarginalPosterior_whittleLaw hSetup hε)

end MainBvMTheorem

/-! ### 3. Asymptotic Second-Order Correctness Corollaries (`rem_whittle_ML`) -/

section SecondOrderBvM

private lemma tvDistHalf_multivariateGaussian_shift {r : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin r)) {V₁ V₂ : Matrix (Fin r) (Fin r) ℝ}
    (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) :
    tvDistHalf (ProbabilityTheory.multivariateGaussian m₁ V₁)
      (ProbabilityTheory.multivariateGaussian m₁ V₂) =
    tvDistHalf (ProbabilityTheory.multivariateGaussian m₂ V₁)
      (ProbabilityTheory.multivariateGaussian m₂ V₂) := by
  have hshift : ∀ (a b : EuclideanSpace ℝ (Fin r)) {V : Matrix (Fin r) (Fin r) ℝ}, V.PosSemidef →
      (ProbabilityTheory.multivariateGaussian a V).map (fun x ↦ x + (b - a)) =
        ProbabilityTheory.multivariateGaussian b V := fun a b {V} hV ↦ by
    have h := TauCeti.Probability.map_affine_multivariateGaussian a hV 1 (b - a)
    simpa only [toEuclideanLin_one_apply_local, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one, add_sub_cancel] using h
  have hle : ∀ (a b : EuclideanSpace ℝ (Fin r)),
      tvDist (ProbabilityTheory.multivariateGaussian b V₁)
        (ProbabilityTheory.multivariateGaussian b V₂) ≤
      tvDist (ProbabilityTheory.multivariateGaussian a V₁)
        (ProbabilityTheory.multivariateGaussian a V₂) := fun a b ↦ by
    have hf : Measurable (fun x : EuclideanSpace ℝ (Fin r) ↦ x + (b - a)) :=
      (continuous_id.add continuous_const).measurable
    rw [← hshift a b hV₁, ← hshift a b hV₂, MeasureTheory.tvDist, MeasureTheory.tvDist]
    refine ENNReal.toReal_mono (MeasureTheory.etvDist_ne_top _ _) ?_
    rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub
        (by simp [Measure.map_apply hf MeasurableSet.univ]),
      MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp)]
    refine mul_le_mul_of_nonneg_left (iSup₂_le fun A hA ↦ ?_) zero_le
    rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact le_iSup₂_of_le ((fun x : EuclideanSpace ℝ (Fin r) ↦ x + (b - a)) ⁻¹' A) (hf hA) le_rfl
  simp only [tvDistHalf_apply]
  rw [le_antisymm (hle m₂ m₁) (hle m₁ m₂)]

private lemma tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_of_tvDist
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    (htv : Tendsto (fun n : ℕ ↦ tvDistHalf
      (ProbabilityTheory.multivariateGaussian θ₀ (whittleAsympCov (X n) f₀))
      (ProbabilityTheory.multivariateGaussian θ₀ (truePMLECov (X n) f₀))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | ε ≤ tvDistHalf
        (whittleMarginalPosterior (X n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z)
          (truePMLECov (X n) f₀))})
      atTop (𝓝 0) := by
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦
    hSetup.tau_zero_pos.trans (hSetup.tau_zero_lt_f ω)
  have hrank : ∀ᶠ n in atTop, (X n).rank = r := (isDesignMatrixAssump_def X ▸ hSetup.design).1
  have hVW : ∀ᶠ n in atTop, (whittleAsympCov (X n) f₀).PosDef :=
    hrank.mono fun _ hr ↦ posDef_whittleAsympCov hr hf₀_pos
  have hV0 : ∀ᶠ n in atTop, (truePMLECov (X n) f₀).PosDef :=
    hrank.mono fun _ hr ↦ posDef_truePMLECov hr hf₀_pos
  have htv_ev := htv.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_tvDistHalf_whittleMarginalPosterior_trueObsLaw hSetup (half_pos hε))
  filter_upwards [hVW, hV0, htv_ev] with n hVWn hV0n htvn
  have : IsProbabilityMeasure (trueObsLaw (X n) θ₀ f₀) :=
    trueObsLaw_def (X n) θ₀ f₀ ▸ inferInstance
  refine measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)
  change ε ≤ _ at hz
  have htri : tvDistHalf (whittleMarginalPosterior (X n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z) (truePMLECov (X n) f₀)) ≤
      tvDistHalf (whittleMarginalPosterior (X n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z)
          (whittleAsympCov (X n) f₀)) +
      tvDistHalf (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z)
          (whittleAsympCov (X n) f₀))
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z)
          (truePMLECov (X n) f₀)) := by
    simp only [tvDistHalf_apply]
    linarith [tvDist_triangle
      (whittleMarginalPosterior (X n) πθ α β p τ₀ τ₁ z)
      (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z) (whittleAsympCov (X n) f₀))
      (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z) (truePMLECov (X n) f₀))]
  have hshift := tvDistHalf_multivariateGaussian_shift (whittlePMLE (X n) f₀ z) θ₀
    hVWn.posSemidef hV0n.posSemidef
  have hsm : tvDistHalf (ProbabilityTheory.multivariateGaussian θ₀ (whittleAsympCov (X n) f₀))
      (ProbabilityTheory.multivariateGaussian θ₀ (truePMLECov (X n) f₀)) ≤ ε / 2 := by
    have hnn : 0 ≤ tvDistHalf (ProbabilityTheory.multivariateGaussian θ₀ (whittleAsympCov (X n) f₀))
        (ProbabilityTheory.multivariateGaussian θ₀ (truePMLECov (X n) f₀)) := by
      rw [tvDistHalf_apply]; exact mul_nonneg (by norm_num) tvDist_nonneg
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnn] using htvn.le
  change ε / 2 ≤ _
  linarith [htri, hshift, hsm]

/-- **Second-order correctness BvM corollary (`\label{rem_whittle_ML}`,
`\label{eq_second_order}`)**:
Under `HasBvMLinearModelSetup` and the Frobenius covariance equivalence condition
`‖V_{W;n}^{-1/2} V_{0;n} V_{W;n}^{-1/2} - I_r‖_F → 0`, the marginal Whittle pseudo-posterior
converges in total variation to `N_r(\hat θ_n(f₀), V_{0;n})` (with the true frequentist covariance
`truePMLECov`) in `P₀^n`-probability. -/
theorem tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    (hfrob : Tendsto (fun n : ℕ ↦ Real.sqrt (∑ i : Fin r, ∑ j : Fin r,
      (((CFC.sqrt (whittleAsympCov (X n) f₀))⁻¹ * truePMLECov (X n) f₀ *
        (CFC.sqrt (whittleAsympCov (X n) f₀))⁻¹ - 1) i j) ^ 2)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | ε ≤ tvDistHalf
        (whittleMarginalPosterior (X n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (X n) f₀ z)
          (truePMLECov (X n) f₀))})
      atTop (𝓝 0) := by
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦
    hSetup.tau_zero_pos.trans (hSetup.tau_zero_lt_f ω)
  have hrank : ∀ᶠ n in atTop, (X n).rank = r := (isDesignMatrixAssump_def X ▸ hSetup.design).1
  exact tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_of_tvDist hSetup
    (tendsto_tvDistHalf_multivariateGaussian_of_frobenius (fun _ ↦ θ₀)
      (fun n ↦ whittleAsympCov (X n) f₀) (fun n ↦ truePMLECov (X n) f₀)
      (hrank.mono fun _ hr ↦ posDef_whittleAsympCov hr hf₀_pos)
      (hrank.mono fun _ hr ↦ posDef_truePMLECov hr hf₀_pos) hfrob) hε

/-- **Example 1 (cont.) second-order BvM**: for the unknown-mean design `meanDesign`, the Whittle
marginal posterior is asymptotically second-order correct (`V_{W;n}` may be replaced by
`V_{0;n}`). -/
theorem tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_meanDesign
    {θ₀ : EuclideanSpace ℝ (Fin 1)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin 1))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup meanDesign θ₀ f₀ a πθ α β p τ₀ τ₁)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (meanDesign n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | ε ≤ tvDistHalf
        (whittleMarginalPosterior (meanDesign n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (meanDesign n) f₀ z)
          (truePMLECov (meanDesign n) f₀))})
      atTop (𝓝 0) :=
  tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_of_tvDist hSetup
    (tendsto_secondOrder_meanDesign hSetup.spectral θ₀) hε

/-- **Example 2 (cont.) second-order BvM**: for the one-parameter linear-slope design
`linearSlopeDesign`, the Whittle marginal posterior is asymptotically second-order correct. -/
theorem tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_linearSlope
    {θ₀ : EuclideanSpace ℝ (Fin 1)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin 1))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup linearSlopeDesign θ₀ f₀ a πθ α β p τ₀ τ₁)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (linearSlopeDesign n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | ε ≤ tvDistHalf
        (whittleMarginalPosterior (linearSlopeDesign n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian (whittlePMLE (linearSlopeDesign n) f₀ z)
          (truePMLECov (linearSlopeDesign n) f₀))})
      atTop (𝓝 0) :=
  tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_of_tvDist hSetup
    (tendsto_secondOrder_linearSlopeDesign hSetup.spectral θ₀) hε

/-- **Example 4 (`\label{counterexample_1}`) failure of second-order BvM**: for the boundary-spike
design `spikeBoundaryDesign` and causal AR(1) innovations (`0 < |α₀| < 1`), the marginal Whittle
posterior satisfies Theorem 1 with `V_{W;n}` yet fails to converge in total variation to
`N_1(\hat θ_n(f_AR), V_{0;n})` in `P₀^n`-probability. -/
theorem not_tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_spike_ar1
    {α₀ : ℝ} (hα0 : 0 < |α₀|) (hα1 : |α₀| < 1)
    {θ₀ : EuclideanSpace ℝ (Fin 1)}
    {πθ : Measure (EuclideanSpace ℝ (Fin 1))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup spikeBoundaryDesign θ₀ (ar1SpecDensity α₀) 2 πθ α β p τ₀ τ₁) :
    ∃ ε > 0, ¬ Tendsto (fun n : ℕ ↦ (trueObsLaw (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀)).real
      {z : EuclideanSpace ℝ (Fin n) | ε ≤ tvDistHalf
        (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))})
      atTop (𝓝 0) := by
  have hnot := not_tendsto_tvDistHalf_spikeBoundary_ar1 hα0 hα1 (0 : EuclideanSpace ℝ (Fin 1))
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨c, hc_pos, hfreq⟩ := hnot
  refine ⟨c / 2, half_pos hc_pos, fun hconv ↦ ?_⟩
  have hbvm := tendsto_tvDistHalf_whittleMarginalPosterior_trueObsLaw hSetup (half_pos hc_pos)
  have h_ev1 := hbvm.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  have h_ev2 := hconv.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  have h_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      (trueObsLaw (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀)).real
        {z | c / 2 ≤ tvDistHalf
          (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
          (ProbabilityTheory.multivariateGaussian
            (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
            (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))} < 1 / 2 ∧
      (trueObsLaw (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀)).real
        {z | c / 2 ≤ tvDistHalf
          (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
          (ProbabilityTheory.multivariateGaussian
            (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
            (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))} < 1 / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), h_ev1, h_ev2] with n hn1 h1 h2
    refine ⟨hn1, ?_, ?_⟩
    · simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg measureReal_nonneg] using h1
    · simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg measureReal_nonneg] using h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
  obtain ⟨n, hnN, hdist⟩ := hfreq N
  obtain ⟨hn1, hp1, hp2⟩ := hN n hnN
  have hnn : 0 ≤ tvDistHalf
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀))) := by
    rw [tvDistHalf_apply]; exact mul_nonneg (by norm_num) tvDist_nonneg
  have hge_c : c ≤ tvDistHalf
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀))) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hdist
  have hrank : (spikeBoundaryDesign n).rank = 1 := rank_spikeBoundaryDesign hn1
  have hVW := (posDef_whittleAsympCov hrank (ar1SpecDensity_pos hα1)).posSemidef
  have hV0 := (posDef_truePMLECov hrank (ar1SpecDensity_pos hα1)).posSemidef
  have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ⊆
      {z | c / 2 ≤ tvDistHalf
        (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))} ∪
      {z | c / 2 ≤ tvDistHalf
        (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))} := by
    intro z _
    have hsh := tvDistHalf_multivariateGaussian_shift
      (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z) 0 hVW hV0
    have htri : tvDistHalf
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀))) ≤
      tvDistHalf (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀))) +
      tvDistHalf (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀))) := by
      simp only [tvDistHalf_apply]
      have : IsProbabilityMeasure πθ := (isThetaPriorAssump_def πθ θ₀ ▸ hSetup.thetaPrior).1
      have : IsProbabilityMeasure
          (whittleJointPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z) :=
        isProbabilityMeasure_whittleJointPosterior (spikeBoundaryDesign n) πθ hSetup.gammaPrior
          hSetup.degreePrior hSetup.tau_zero_pos (setup_tau_lt hSetup) z
      have : IsProbabilityMeasure
          (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z) := by
        rw [whittleMarginalPosterior_def]; infer_instance
      have h1 := tvDist_triangle
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))
        (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
        (ProbabilityTheory.multivariateGaussian
          (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
          (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))
      rw [tvDist_comm (ProbabilityTheory.multivariateGaussian _ _)
        (whittleMarginalPosterior _ _ _ _ _ _ _ _)] at h1
      linarith
    by_contra hnot_mem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot_mem
    linarith [hge_c, hsh, htri, hnot_mem.1, hnot_mem.2]
  have : IsProbabilityMeasure (trueObsLaw (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀)) :=
    trueObsLaw_def (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀) ▸ inferInstance
  have h1 : (1 : ℝ) ≤ (trueObsLaw (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀)).real
      ({z | c / 2 ≤ tvDistHalf
          (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
          (ProbabilityTheory.multivariateGaussian
            (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
            (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))} ∪
        {z | c / 2 ≤ tvDistHalf
          (whittleMarginalPosterior (spikeBoundaryDesign n) πθ α β p τ₀ τ₁ z)
          (ProbabilityTheory.multivariateGaussian
            (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀) z)
            (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))}) := by
    rw [← probReal_univ (μ := trueObsLaw (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀))]
    exact measureReal_mono hcov (measure_ne_top _ _)
  have h2 := h1.trans (measureReal_union_le _ _)
  linarith

end SecondOrderBvM

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity of Theorem 1 -/

section NonVacuity

/-- Geometric degree prior mass function `p(j) = 2⁻ʲ` for `j ≥ 1` and `p(0) = 0`. -/
def geomDegreePrior (j : ℕ) : ℝ :=
  if j = 0 then 0 else (1 / 2 : ℝ) ^ j

/-- Unfolding equation for `geomDegreePrior`. -/
theorem geomDegreePrior_def :
    geomDegreePrior = fun j : ℕ ↦ if j = 0 then 0 else (1 / 2 : ℝ) ^ j := by rfl

/-- Pointwise evaluation of `geomDegreePrior`. -/
@[simp, grind =]
theorem geomDegreePrior_apply (j : ℕ) :
    geomDegreePrior j = if j = 0 then 0 else (1 / 2 : ℝ) ^ j := by rfl

private lemma isDegreePriorAssump_geomDegreePrior : IsDegreePriorAssump geomDegreePrior := by
  rw [isDegreePriorAssump_def]
  have hnonneg : ∀ j : ℕ, 0 ≤ geomDegreePrior j := fun j ↦ by
    rw [geomDegreePrior_apply]; split_ifs <;> positivity
  have hgeom_sum : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsumm : Summable geomDegreePrior := by
    refine hgeom_sum.of_nonneg_of_le hnonneg fun j ↦ ?_
    rw [geomDegreePrior_apply]; split_ifs <;> [exact pow_nonneg (by norm_num) j; exact le_rfl]
  have htsum : (∑' j : ℕ, geomDegreePrior j) = 1 := by
    have hsplit := hsumm.tsum_eq_zero_add
    have hshift : (∑' k : ℕ, geomDegreePrior (k + 1)) = 1 := by
      have hcongr : (fun k : ℕ ↦ geomDegreePrior (k + 1)) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        ext k; simp [geomDegreePrior_apply, pow_succ']
      rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hsplit, show geomDegreePrior 0 = 0 from by simp [geomDegreePrior_apply], zero_add, hshift]
  refine ⟨by simp [geomDegreePrior_apply], hnonneg, hsumm, htsum, 1 / 2, 1, 1, Real.log 2,
    by norm_num, by norm_num, by norm_num, Real.log_pos (by norm_num), fun j hj ↦ ?_⟩
  have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.mp hj
  rw [geomDegreePrior_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
  have hpow_exp : ((1 / 2 : ℝ) ^ j) = Real.exp (-Real.log 2 * (j : ℝ)) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], ← Real.exp_nat_mul]
    ring_nf
  refine ⟨?_, by rw [one_mul, hpow_exp]⟩
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp [Real.log_one]
  · have hlog_ge : Real.log 2 ≤ Real.log (j : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hj2)
    have hexp_le : Real.exp (-1 * (j : ℝ) * Real.log (j : ℝ)) ≤
        Real.exp (-Real.log 2 * (j : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    rw [hpow_exp]
    have hnn : 0 ≤ Real.exp (-1 * (j : ℝ) * Real.log (j : ℝ)) := (Real.exp_pos _).le
    linarith

private lemma isGammaProcessAssump_const_one :
    IsGammaProcessAssump (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isGammaProcessAssump_def]
  exact ⟨measurable_const, measurable_const, fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩,
    1, 1, zero_lt_one, le_rfl, Eventually.of_forall fun _ ↦ ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩

private lemma isThetaPriorAssump_stdGaussian {r : ℕ} (θ₀ : EuclideanSpace ℝ (Fin r)) :
    IsThetaPriorAssump (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin r))
      (1 : Matrix (Fin r) (Fin r) ℝ)) θ₀ := by
  rw [isThetaPriorAssump_def]
  set μ : Measure (EuclideanSpace ℝ (Fin r)) :=
    ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hint2 : Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦ ‖θ‖ ^ (2 : ℝ)) μ := by
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) 2 μ :=
      ProbabilityTheory.IsGaussian.memLp_id μ 2 (by norm_num)
    simpa only [Real.rpow_two, id_eq] using hmem.integrable_norm_pow (by norm_num)
  let g : EuclideanSpace ℝ (Fin r) → ℝ :=
    TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin r) (Fin r) ℝ)
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin r) : ℝ) / 2)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hg_cont : Continuous g := by
    dsimp only [g]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    refine continuous_const.mul (Real.continuous_exp.comp ?_)
    exact (((continuous_id.sub continuous_const).inner
      ((LinearMap.continuous_of_finiteDimensional _).comp
        (continuous_id.sub continuous_const))).neg).div_const 2
  have hg_bd : ∀ θ, 0 ≤ g θ ∧ g θ ≤ C := fun θ ↦ by
    refine ⟨TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 θ, ?_⟩
    dsimp only [g, C]
    have h1inv : (1 : Matrix (Fin r) (Fin r) ℝ)⁻¹ = 1 := by
      simpa only [Matrix.mul_one] using
        Matrix.nonsing_inv_mul (1 : Matrix (Fin r) (Fin r) ℝ) (by simp)
    rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 1) θ,
      Matrix.det_one, Real.one_rpow, mul_one, h1inv, sub_zero]
    have hinner : 0 ≤ ⟪θ, (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin θ⟫ := by
      rw [toEuclideanLin_one_apply_local]
      exact real_inner_self_nonneg
    have hexp_le : Real.exp (-⟪θ, (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin θ⟫ / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [hC_pos]
  have hμ_eq : μ = volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ)) := by
    simpa only [μ, g, TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity
        (Matrix.PosDef.one (n := Fin r)) (0 : EuclideanSpace ℝ (Fin r))
  refine ⟨hprob, ⟨2, by norm_num, hint2⟩, g, C, Set.univ, hg_cont.measurable, hC_pos, hg_bd,
    hμ_eq, isOpen_univ, Set.mem_univ θ₀, hg_cont.continuousOn, fun θ _ ↦ ?_⟩
  exact TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) 0 θ

private lemma specLipNorm_ar1SpecDensity_half_lt_four :
    specLipNorm (ar1SpecDensity (1 / 2)) < 4 := by
  have hα : |(1 / 2 : ℝ)| < 1 := by norm_num
  set f₀ := ar1SpecDensity (1 / 2)
  have hpoly_lo : ∀ x : ℝ, (1 / 4 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) * Real.cos x :=
    fun x ↦ by linarith [Real.cos_le_one x]
  let f₀' : SpecFun := ⟨fun ω : SpecDom ↦
      -(2 * Real.pi)⁻¹ * Real.sin (ω : ℝ) /
        (1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) * Real.cos (ω : ℝ)) ^ 2,
    Continuous.div (by fun_prop) (by fun_prop) fun ω ↦
      pow_ne_zero 2 (by linarith [hpoly_lo (ω : ℝ)])⟩
  have hderiv : ∀ ω : SpecDom, HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f₀)
      (f₀' ω) (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := fun ω ↦ by
    have hden_pos : 0 < 1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) * Real.cos (ω : ℝ) :=
      lt_of_lt_of_le (by norm_num) (hpoly_lo (ω : ℝ))
    have hden : HasDerivAt
        (fun x : ℝ ↦ 1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) * Real.cos x)
        (Real.sin (ω : ℝ)) (ω : ℝ) := by
      have h1 := ((Real.hasDerivAt_cos (ω : ℝ)).const_mul (2 * (1 / 2 : ℝ)))
      have h2 := (hasDerivAt_const (ω : ℝ) (1 + (1 / 2 : ℝ) ^ 2)).sub h1
      exact h2.congr_deriv (by ring)
    have hinv := (hden.inv hden_pos.ne').const_mul (2 * Real.pi)⁻¹
    have hF : HasDerivAt
        (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * (1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) * Real.cos x)⁻¹)
        (f₀' ω) (ω : ℝ) := hinv.congr_deriv (by dsimp only [f₀', ContinuousMap.coe_mk]; ring)
    refine hF.hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
    · rw [Set.IccExtend_of_mem _ _ hx]; exact ar1SpecDensity_apply hα ⟨x, hx⟩
    · rw [Set.IccExtend_of_mem _ _ ω.2]; exact ar1SpecDensity_apply hα ω
  have hslope_eq := IsSpecC1.specLipSlope_eq_norm_deriv hderiv
  have hnorm_f₀ : ‖f₀‖ ≤ 2 / Real.pi := by
    refine (ContinuousMap.norm_le f₀ (by positivity)).mpr fun ω ↦ ?_
    rw [Real.norm_of_nonneg (ar1SpecDensity_pos hα ω).le]
    have hbd := (ar1SpecDensity_bounds hα ω).2
    have hsimp : (2 * Real.pi * (1 - |(1 / 2 : ℝ)|) ^ 2)⁻¹ = 2 / Real.pi := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; field_simp [Real.pi_ne_zero]; ring
    linarith
  have hnorm_f₀' : ‖f₀'‖ ≤ 8 / Real.pi := by
    refine (ContinuousMap.norm_le f₀' (by positivity)).mpr fun ω ↦ ?_
    rw [Real.norm_eq_abs]; dsimp only [f₀', ContinuousMap.coe_mk]
    have hden_ge :
        (1 / 16 : ℝ) ≤ (1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) * Real.cos (ω : ℝ)) ^ 2 := by
      nlinarith [hpoly_lo (ω : ℝ)]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
      abs_of_pos (lt_of_lt_of_le (by norm_num) hden_ge)]
    calc (2 * Real.pi)⁻¹ * |Real.sin (ω : ℝ)| /
          (1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) * Real.cos (ω : ℝ)) ^ 2
        ≤ (2 * Real.pi)⁻¹ * 1 / (1 / 16 : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
            (by norm_num) hden_ge
      _ = 8 / Real.pi := by field_simp [Real.pi_ne_zero]; ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [specLipNorm_apply, hslope_eq]
  have h10 : 2 / Real.pi + 8 / Real.pi < 4 := by
    rw [← add_div, div_lt_iff₀ Real.pi_pos]; linarith
  linarith

/-- Concrete intended-domain instantiation of `HasBvMLinearModelSetup`:
2-parameter linear-trend design `linearTrendDesign`, non-zero true coefficient `θ₀ = (1, -2)`,
non-constant causal AR(1) spectral density `ar1SpecDensity (1/2)` (`a = 2`), standard `N_2(0, I_2)`
prior on `θ`, homogeneous Gamma process `GP(1, 1)`, geometric degree prior `p(j) = 2⁻ʲ` (`j ≥ 1`),
and truncation thresholds `τ₀ = 1/20`, `τ₁ = 4`. -/
theorem hasBvMLinearModelSetup_linearTrend_ar1 :
    HasBvMLinearModelSetup linearTrendDesign (WithLp.toLp 2 ![1, -2])
      (ar1SpecDensity (1 / 2)) 2
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ 1) (fun _ ↦ 1) geomDegreePrior (1 / 20) 4 where
  design := isDesignMatrixAssump_linearTrendDesign
  spectral := isSpectralModelAssump_ar1SpecDensity (by norm_num)
  tau_zero_pos := by norm_num
  tau_zero_lt_f := fun ω ↦ by
    have hα : |(1 / 2 : ℝ)| < 1 := by norm_num
    have hbd := (ar1SpecDensity_bounds hα ω).1
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hlt : (1 / 20 : ℝ) < (2 * Real.pi * (1 + |(1 / 2 : ℝ)|) ^ 2)⁻¹ := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div]
      exact inv_strictAnti₀ (by positivity) (by nlinarith)
    exact hlt.trans_le hbd
  lipNorm_lt_tau_one := specLipNorm_ar1SpecDensity_half_lt_four
  thetaPrior := isThetaPriorAssump_stdGaussian _
  gammaPrior := isGammaProcessAssump_const_one
  degreePrior := isDegreePriorAssump_geomDegreePrior

/-- Joint non-vacuity of Theorem 1: all hypotheses of `HasBvMLinearModelSetup` hold simultaneously
on a genuine non-degenerate 2-parameter linear-trend + causal AR(1) Bayesian model. -/
theorem exists_hasBvMLinearModelSetup_linearTrend_ar1 :
    ∃ (θ₀ : EuclideanSpace ℝ (Fin 2)) (f₀ : SpecFun) (a : ℝ)
      (πθ : Measure (EuclideanSpace ℝ (Fin 2))) (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ),
      HasBvMLinearModelSetup linearTrendDesign θ₀ f₀ a πθ α β p τ₀ τ₁ :=
  ⟨WithLp.toLp 2 ![1, -2], ar1SpecDensity (1 / 2), 2,
    ProbabilityTheory.multivariateGaussian 0 1, fun _ ↦ 1, fun _ ↦ 1, geomDegreePrior, 1 / 20, 4,
    hasBvMLinearModelSetup_linearTrend_ar1⟩

end NonVacuity

end Papers.arxiv_2409_16207
