module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianghao Cao, Thomas O'Leary-Roseberry,
   Omar Ghattas, "Derivative-informed neural operator acceleration of geometric MCMC for
   infinite-dimensional Bayesian inverse problems", arXiv:2403.08220v2,
   https://arxiv.org/abs/2403.08220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08220.GaussianPrior

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Stochastic Gâteaux Differentiability and Cameron–Martin Shift Dichotomy

Formalization of Section 2.3 and Appendix A (`lem:sder`) of Cao, O'Leary-Roseberry, and Ghattas
(`arXiv:2403.08220v2`):
1. `HasStochasticDeriv` and `HasGateauxDeriv`, together with `hasStochasticDeriv_of_hasGateauxDeriv`
   establishing that a.e. Gâteaux differentiability implies stochastic Gâteaux differentiability.
2. Explicit `ℓ²(ℕ, ℝ)` dyadic Cesàro counterexample (`dyadicCesaroAvg`, `sderCounterexampleMap`,
   `stochasticDeriv_not_implies_gateauxDeriv_witness`) proving that stochastic Gâteaux
   differentiability does not imply a.e. Gâteaux differentiability.
3. Full Cameron–Martin shift dichotomy for trace-class positive Gaussian measures on separable
   Hilbert spaces (`charFun_map_add_const`, `charFun_map_add_cmEmbedding`,
   `mutuallyAbsolutelyContinuous_map_add_cmEmbedding`,
   `mutuallySingular_map_add_of_notMem_range`, `cameronMartin_shift_dichotomy`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology lp

namespace Papers.arxiv_2403_08220

/-! ### Section 4: Stochastic Gâteaux Differentiability and Cameron–Martin Shift Dichotomy -/

section StochasticDifferentiability
variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- Stochastic Gâteaux differentiability of `G : M → EuclideanSpace ℝ (Fin d_y)` along
`CMParamSpace C_pr` with respect to `μ`. -/
def HasStochasticDeriv [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    (C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y))
    (G : M → EuclideanSpace ℝ (Fin d_y))
    (DG : M → CMParamSpace C_pr →L[ℝ] EuclideanSpace ℝ (Fin d_y)) : Prop :=
  ∀ δm : CMParamSpace C_pr, ∀ᵐ m ∂μ, Tendsto
    (fun t : ℝ ↦ obsWeightedNorm C_n_inv (t⁻¹ • (G (m + t • cmEmbedding C_pr δm) - G m) - DG m δm))
    (𝓝[≠] 0) (𝓝 0)

/-- `μ`-a.e. Gâteaux differentiability of `G : M → EuclideanSpace ℝ (Fin d_y)` along `M`. -/
def HasGateauxDeriv [MeasurableSpace M] (μ : Measure M) (G : M → EuclideanSpace ℝ (Fin d_y))
    (DG : M → M →L[ℝ] EuclideanSpace ℝ (Fin d_y)) : Prop :=
  ∀ δm : M, ∀ᵐ m ∂μ,
    Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (G (m + t • δm) - G m) - DG m δm‖) (𝓝[≠] 0) (𝓝 0)

/-- If `0 ≤ C_n_inv` and `G` is `μ`-a.e. Gâteaux differentiable with derivative `DG`, then `G` is
stochastically Gâteaux differentiable with derivative `fun m ↦ DG m ∘L cmEmbedding C_pr`. -/
theorem hasStochasticDeriv_of_hasGateauxDeriv [MeasurableSpace M] {μ : Measure M}
    {C_pr : M →L[ℝ] M} {C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hCn : 0 ≤ C_n_inv) {G : M → EuclideanSpace ℝ (Fin d_y)}
    {DG : M → M →L[ℝ] EuclideanSpace ℝ (Fin d_y)} (hGateaux : HasGateauxDeriv μ G DG) :
    HasStochasticDeriv μ C_pr C_n_inv G (fun m ↦ DG m ∘L cmEmbedding C_pr) := by
  intro δm; have hPos : C_n_inv.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hCn
  filter_upwards [hGateaux (cmEmbedding C_pr δm)] with m hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero, ContinuousLinearMap.comp_apply] using hm.const_mul ‖CFC.sqrt C_n_inv‖)
    (Eventually.of_forall fun t ↦ obsWeightedNorm_nonneg C_n_inv _)
    (Eventually.of_forall fun t ↦
      (obsWeightedNorm_eq_norm_sqrt hPos _).trans_le ((CFC.sqrt C_n_inv).le_opNorm _))

private lemma ae_tendsto_zero_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ} (hF_meas : ∀ k, Measurable (F k))
    (hF_int : ∀ k, Integrable (fun ω ↦ F k ω ^ 2) μ)
    (hF_le : ∀ k, ∫ ω, F k ω ^ 2 ∂μ ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ F k ω) atTop (𝓝 0) := by
  have hmeas_ofReal : ∀ k, Measurable (fun ω ↦ ENNReal.ofReal (F k ω ^ 2)) :=
    fun k ↦ ENNReal.measurable_ofReal.comp ((hF_meas k).pow_const 2)
  have hlint : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (F k ω ^ 2) ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hmeas_ofReal k).aemeasurable]
    have hterm (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (F k ω ^ 2) ∂μ ≤
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hF_int k) (ae_of_all μ fun ω ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hF_le k)
    refine (tsum_le_tsum hterm).trans_lt ?_
    have hsum : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]; exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hmeas_ofReal) hlint.ne] with ω hω
  have hsum_ω : Summable (fun k : ℕ ↦ F k ω ^ 2) := by
    refine summable_of_sum_range_le (fun k ↦ sq_nonneg _)
      (c := (∑' k : ℕ, ENNReal.ofReal (F k ω ^ 2)).toReal) fun N ↦ ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hω.ne,
      ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ sq_nonneg _)]
    exact sum_le_tsum (Finset.range N)
  have hsqrt : Tendsto (fun k : ℕ ↦ √(F k ω ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hsum_ω.tendsto_atTop_zero.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (hsqrt.congr fun k ↦ by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs])

private lemma sqrt_two_pow_eq (n : ℕ) : (√2) ^ (n + 1) = (√(((2 : ℝ)⁻¹) ^ (n + 1)))⁻¹ := by
  induction n with
  | zero => simp [Real.sqrt_inv]
  | succ n ih =>
      rw [pow_succ (√2), ih, pow_succ ((2 : ℝ)⁻¹) (n + 1),
        Real.sqrt_mul (by positivity), mul_inv, Real.sqrt_inv, inv_inv]

/-- Dyadic Cesàro average of normalized `ℓ²(ℕ, ℝ)` coordinates. -/
def dyadicCesaroAvg (k : ℕ) (m : ℓ^2(ℕ, ℝ)) : ℝ :=
  (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ n ∈ Finset.range ((k + 1) ^ 2), (√2) ^ (n + 1) * m n

private lemma dyadicCesaroAvg_add (k : ℕ) (m₁ m₂ : ℓ^2(ℕ, ℝ)) :
    dyadicCesaroAvg k (m₁ + m₂) = dyadicCesaroAvg k m₁ + dyadicCesaroAvg k m₂ := by
  simp only [dyadicCesaroAvg, lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dyadicCesaroAvg_smul (k : ℕ) (t : ℝ) (m : ℓ^2(ℕ, ℝ)) :
    dyadicCesaroAvg k (t • m) = t * dyadicCesaroAvg k m := by
  simp only [dyadicCesaroAvg, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by ring

private lemma tendsto_dyadicCesaroAvg_of_mem_range {h : ℓ^2(ℕ, ℝ)}
    (hh : h ∈ Set.range (cmEmbedding l2DiagCov)) :
    Tendsto (fun k : ℕ ↦ dyadicCesaroAvg k h) atTop (𝓝 0) := by
  rw [range_cmEmbedding_l2Diag_eq, Set.mem_ofPred_eq] at hh
  have hsq_lim : Tendsto (fun n : ℕ ↦ ((√2) ^ (n + 1) * h n) ^ 2) atTop (𝓝 0) :=
    hh.tendsto_atTop_zero.congr fun n ↦ by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hsqrt : Tendsto (fun n : ℕ ↦ √(((√2) ^ (n + 1) * h n) ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hsq_lim.sqrt
  have hlim : Tendsto (fun n : ℕ ↦ (√2) ^ (n + 1) * h n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (hsqrt.congr fun n ↦ by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs])
  have hcesaro : Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (√2) ^ (n + 1) * h n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hlim ⊢; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hlim (ε / 2) (by positivity)
    let C₀ : ℝ := ∑ n ∈ Finset.range N₀, |(√2) ^ (n + 1) * h n|
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C₀ / ε)
    refine ⟨max (N₀ + 1) N₁, fun N hN ↦ ?_⟩
    have hN_gt0 : 0 < N := lt_of_lt_of_le (Nat.succ_pos N₀) (le_trans (le_max_left _ _) hN)
    have hN_ge0 : N₀ ≤ N := le_trans (Nat.le_succ N₀) (le_trans (le_max_left _ _) hN)
    have hN_gt1 : 2 * C₀ / ε < (N : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hN_gt0)),
      ← Finset.sum_range_add_sum_Ico _ hN_ge0]
    have htri := (abs_add_le (∑ n ∈ Finset.range N₀, (√2) ^ (n + 1) * h n)
      (∑ n ∈ Finset.Ico N₀ N, (√2) ^ (n + 1) * h n)).trans
      (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
    have htail : ∑ n ∈ Finset.Ico N₀ N, |(√2) ^ (n + 1) * h n| ≤ (N : ℝ) * (ε / 2) :=
      (Finset.sum_le_sum fun n hn ↦ by
        simpa [Real.dist_eq] using (hN₀ n (Finset.mem_Ico.mp hn).1).le).trans <| by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          gcongr; exact Nat.cast_le.mpr (Nat.sub_le N N₀)
    have hhead : (N : ℝ)⁻¹ * C₀ < ε / 2 := by
      rw [inv_mul_lt_iff₀ (Nat.cast_pos.mpr hN_gt0)]
      have hmul := mul_lt_mul_of_pos_right hN_gt1 (half_pos hε)
      have hcalc : (2 * C₀ / ε) * (ε / 2) = C₀ := by field_simp [hε.ne']
      linarith
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_gt0).ne'
    calc (N : ℝ)⁻¹ * |∑ n ∈ Finset.range N₀, (√2) ^ (n + 1) * h n +
          ∑ n ∈ Finset.Ico N₀ N, (√2) ^ (n + 1) * h n|
        ≤ (N : ℝ)⁻¹ * (C₀ + (N : ℝ) * (ε / 2)) := by gcongr; linarith
      _ = (N : ℝ)⁻¹ * C₀ + ε / 2 := by field_simp [hN_ne]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  refine (hcesaro.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_add_atTop_nat 1))).congr fun k ↦ ?_
  simp [dyadicCesaroAvg]

/-- Explicit indicator map on `ℓ²(ℕ, ℝ)` into `EuclideanSpace ℝ (Fin 1)` of the `priorMeasure`-full
subspace where dyadic Cesàro averages of normalized coordinates converge to `0`. -/
def sderCounterexampleMap (m : ℓ^2(ℕ, ℝ)) : EuclideanSpace ℝ (Fin 1) :=
  @ite _ (Tendsto (fun k : ℕ ↦ dyadicCesaroAvg k m) atTop (𝓝 0)) (Classical.propDecidable _)
    (EuclideanSpace.equiv (Fin 1) ℝ |>.symm (fun _i ↦ 1)) 0

private lemma ae_tendsto_dyadicCesaroAvg_l2 :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    ∀ᵐ m ∂(priorMeasure l2DiagCov), Tendsto (fun k : ℕ ↦ dyadicCesaroAvg k m) atTop (𝓝 0) := by
  intro mL2 hBorel hSep
  let Z : ℕ → ℓ^2(ℕ, ℝ) → ℝ := fun n m ↦ (√2) ^ (n + 1) * m n
  have hcov : ProbabilityTheory.centeredCovarianceOperator (priorMeasure l2DiagCov) = l2DiagCov :=
    ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
      l2DiagCov_isPositive l2DiagCov_mem_traceClass
  have heig (n : ℕ) : ProbabilityTheory.centeredCovarianceOperator (priorMeasure l2DiagCov)
      (l2StdBasis n) = (((2 : ℝ)⁻¹) ^ (n + 1)) • l2StdBasis n := by
    rw [hcov]; exact ProbabilityTheory.hilbertBasisDiagCLM_apply_basis l2StdBasis l2DiagCov_memℓp n
  have hmean0 : (priorMeasure l2DiagCov)[id] = 0 :=
    ProbabilityTheory.integral_id_hilbertGaussian 0 l2DiagCov
  have hZ_eq (n : ℕ) (m : ℓ^2(ℕ, ℝ)) :
      Z n m = (√(((2 : ℝ)⁻¹) ^ (n + 1)))⁻¹ * ⟪m - 0, l2StdBasis n⟫_ℝ := by
    dsimp only [Z]; rw [sub_zero, real_inner_comm, l2StdBasis_inner m n, sqrt_two_pow_eq]
  have hZ_law (n : ℕ) : HasLaw (Z n) (gaussianReal 0 1) (priorMeasure l2DiagCov) := by
    have h := ProbabilityTheory.IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector
      (μ := priorMeasure l2DiagCov) (l2StdBasis.orthonormal.1 n) (by positivity) (heig n)
    rw [hmean0] at h; exact h.congr (ae_of_all _ fun m ↦ hZ_eq n m)
  have hZ_lp (n : ℕ) : MemLp (Z n) 2 (priorMeasure l2DiagCov) := by
    have h1 := memLp_id_gaussianReal (μ := 0) (v := 1) 2; rw [← (hZ_law n).map_eq] at h1
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hZ_law n).aemeasurable).mp h1
  have hZ_int (n : ℕ) : Integrable (Z n) (priorMeasure l2DiagCov) :=
    (hZ_lp n).integrable one_le_two
  have hZ_mean (n : ℕ) : ∫ m, Z n m ∂(priorMeasure l2DiagCov) = 0 := by
    rw [(hZ_law n).integral_eq, integral_id_gaussianReal]
  have hZ_sq (n : ℕ) : ∫ m, Z n m ^ 2 ∂(priorMeasure l2DiagCov) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    have hid0 : (∫ x : ℝ, id x ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
    rw [variance_eq_integral measurable_id.aemeasurable, hid0] at hv
    simp only [sub_zero, NNReal.coe_one, id_eq] at hv
    rw [← (hZ_law n).map_eq, integral_map (hZ_law n).aemeasurable (by fun_prop)] at hv; exact hv
  have hZ_indep : iIndepFun Z (priorMeasure l2DiagCov) := by
    have hi := ProbabilityTheory.IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho
      (μ := priorMeasure l2DiagCov) heig l2StdBasis.orthonormal.2
    rw [hmean0] at hi
    exact (hi.comp (fun n u ↦ (√(((2 : ℝ)⁻¹) ^ (n + 1)))⁻¹ * u) (fun n ↦ by fun_prop)).congr
      fun n ↦ ae_of_all _ fun m ↦ (hZ_eq n m).symm
  have hpt (k : ℕ) (m : ℓ^2(ℕ, ℝ)) :
      dyadicCesaroAvg k m ^ 2 = ((((k + 1 : ℕ) : ℝ) ^ 2) ^ 2)⁻¹ *
        ∑ i ∈ Finset.range ((k + 1) ^ 2), ∑ j ∈ Finset.range ((k + 1) ^ 2), Z i m * Z j m := by
    simp only [dyadicCesaroAvg, Z]
    rw [mul_pow, inv_pow, pow_two (∑ n ∈ Finset.range ((k + 1) ^ 2), _), Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ Finset.mul_sum _ _ _
  refine ae_tendsto_zero_of_integral_sq_le (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
  · refine Measurable.const_mul (Finset.measurable_sum _ fun n hn ↦ ?_) _
    have hcont : Continuous (fun m : ℓ^2(ℕ, ℝ) ↦ m n) := by
      have heq : (fun m : ℓ^2(ℕ, ℝ) ↦ m n) = fun m ↦ ⟪l2StdBasis n, m⟫_ℝ :=
        funext fun m ↦ (l2StdBasis_inner m n).symm
      rw [heq]; exact continuous_const.inner continuous_id
    exact Measurable.const_mul hcont.measurable _
  · simp_rw [hpt k]
    exact (integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      (hZ_lp i).integrable_mul (hZ_lp j)).const_mul _
  · simp_rw [hpt k, integral_const_mul]
    have hint_sum : ∀ i, Integrable
        (fun m ↦ ∑ j ∈ Finset.range ((k + 1) ^ 2), Z i m * Z j m) (priorMeasure l2DiagCov) :=
      fun i ↦ integrable_finsetSum _ fun j _ ↦ (hZ_lp i).integrable_mul (hZ_lp j)
    have hsum_int : ∫ m, (∑ i ∈ Finset.range ((k + 1) ^ 2),
        ∑ j ∈ Finset.range ((k + 1) ^ 2), Z i m * Z j m) ∂(priorMeasure l2DiagCov) =
        ∑ i ∈ Finset.range ((k + 1) ^ 2), ∑ j ∈ Finset.range ((k + 1) ^ 2),
          ∫ m, Z i m * Z j m ∂(priorMeasure l2DiagCov) := by
      rw [integral_finsetSum _ fun i _ ↦ hint_sum i]
      exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum _ fun j _ ↦ (hZ_lp i).integrable_mul (hZ_lp j)
    have hterm (i j : ℕ) :
        ∫ m, Z i m * Z j m ∂(priorMeasure l2DiagCov) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; simpa [sq] using hZ_sq i
      · simp only [hij, ↓reduceIte]
        rw [IndepFun.integral_fun_mul_eq_mul_integral (hZ_indep.indepFun hij)
          (hZ_int i).aestronglyMeasurable (hZ_int j).aestronglyMeasurable,
          hZ_mean i, hZ_mean j, mul_zero]
    rw [hsum_int]
    have hdiag : ∑ i ∈ Finset.range ((k + 1) ^ 2), ∑ j ∈ Finset.range ((k + 1) ^ 2),
        ∫ m, Z i m * Z j m ∂(priorMeasure l2DiagCov) = ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
      have hinner (i : ℕ) (hi : i ∈ Finset.range ((k + 1) ^ 2)) :
          (∑ j ∈ Finset.range ((k + 1) ^ 2), if i = j then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_eq]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hi)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_pow]
    rw [hdiag]
    exact le_of_eq <| by
      have hN_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      field_simp [hN_pos.ne']

/-- **Appendix A counterexample (`lem:sder`)**: on `ℓ²(ℕ, ℝ)` with diagonal covariance
`l2DiagCov`, `sderCounterexampleMap` has stochastic Gâteaux derivative `0` everywhere along
`CMParamSpace l2DiagCov`, yet admits no `priorMeasure l2DiagCov`-a.e. Gâteaux derivative along
`ℓ²(ℕ, ℝ)`. -/
theorem stochasticDeriv_not_implies_gateauxDeriv_witness :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    HasStochasticDeriv (priorMeasure l2DiagCov) l2DiagCov 1 sderCounterexampleMap (fun _m ↦ 0) ∧
      ¬ ∃ DG : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1),
        HasGateauxDeriv (priorMeasure l2DiagCov) sderCounterexampleMap DG := by
  intro mL2 hBorel hSep; refine ⟨?_, ?_⟩
  · intro δm; refine ae_of_all (priorMeasure l2DiagCov) fun m ↦ ?_
    have hcm := tendsto_dyadicCesaroAvg_of_mem_range ⟨δm, rfl⟩
    have hconst : ∀ t : ℝ,
        sderCounterexampleMap (m + t • cmEmbedding l2DiagCov δm) = sderCounterexampleMap m := by
      intro t
      have hiff :
          Tendsto (fun k : ℕ ↦ dyadicCesaroAvg k (m + t • cmEmbedding l2DiagCov δm)) atTop (𝓝 0) ↔
            Tendsto (fun k : ℕ ↦ dyadicCesaroAvg k m) atTop (𝓝 0) := by
        simp_rw [dyadicCesaroAvg_add, dyadicCesaroAvg_smul]
        have ht : Tendsto (fun k : ℕ ↦ t * dyadicCesaroAvg k (cmEmbedding l2DiagCov δm))
            atTop (𝓝 0) := by simpa only [mul_zero] using hcm.const_mul t
        exact ⟨fun h1 ↦ by simpa only [add_sub_cancel_right, sub_self] using h1.sub ht,
          fun h1 ↦ by simpa only [add_zero] using h1.add ht⟩
      dsimp only [sderCounterexampleMap]; split_ifs with h1 h2 <;> simp_all
    have hzero : (fun t : ℝ ↦
        obsWeightedNorm (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
          (t⁻¹ • (sderCounterexampleMap (m + t • cmEmbedding l2DiagCov δm) -
            sderCounterexampleMap m) - (0 : CMParamSpace l2DiagCov →L[ℝ]
            EuclideanSpace ℝ (Fin 1)) δm)) = fun _t ↦ 0 := by
      ext t; rw [hconst t, sub_self, smul_zero, zero_apply, sub_zero,
        obsWeightedNorm_def, obsWeightedNormSq_apply, map_zero, inner_zero_right, Real.sqrt_zero]
    rw [hzero]; exact tendsto_const_nhds
  · rintro ⟨DG, hDG⟩
    have hmHat_mem : Memℓp (fun n : ℕ ↦ (√(2 : ℝ)⁻¹) ^ (n + 1)) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      have hterm_sq (n : ℕ) :
          ‖(√(2 : ℝ)⁻¹) ^ (n + 1)‖ ^ (2 : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, mul_comm (n + 1) 2, pow_mul,
          Real.sq_sqrt (by positivity)]; ring
      exact ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
        (2 : ℝ)⁻¹).congr fun n ↦ (hterm_sq n).symm
    let mHat : ℓ^2(ℕ, ℝ) := ⟨fun n : ℕ ↦ (√(2 : ℝ)⁻¹) ^ (n + 1), hmHat_mem⟩
    have hmHat_avg : ∀ k : ℕ, dyadicCesaroAvg k mHat = 1 := fun k ↦ by
      simp only [dyadicCesaroAvg, mHat]
      have hterm (n : ℕ) : (√2) ^ (n + 1) * (√(2 : ℝ)⁻¹) ^ (n + 1) = 1 := by
        rw [← mul_pow, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),
          one_pow]
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow]
      exact inv_mul_cancel₀ (by positivity)
    obtain ⟨m, hmS, hmG⟩ := (ae_tendsto_dyadicCesaroAvg_l2.and (hDG mHat)).exists
    have hnotS : ∀ t : ℝ, t ≠ 0 →
        ¬ Tendsto (fun k : ℕ ↦ dyadicCesaroAvg k (m + t • mHat)) atTop (𝓝 0) := by
      intro t ht hlim
      simp_rw [dyadicCesaroAvg_add, dyadicCesaroAvg_smul, hmHat_avg, mul_one] at hlim
      have hsub := hlim.sub hmS; rw [sub_self] at hsub
      have hsimp : (fun k : ℕ ↦ dyadicCesaroAvg k m + t - dyadicCesaroAvg k m) = fun _ ↦ t :=
        funext fun k ↦ by ring
      rw [hsimp] at hsub; exact ht (tendsto_const_nhds_iff.mp hsub)
    let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.equiv (Fin 1) ℝ |>.symm (fun _i ↦ 1)
    have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁]
    have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t|⁻¹ - ‖DG m mHat‖ ≤
        ‖t⁻¹ • (sderCounterexampleMap (m + t • mHat) - sderCounterexampleMap m) -
          DG m mHat‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have h1 : sderCounterexampleMap m = e₁ := by
        dsimp only [sderCounterexampleMap]; split_ifs; rfl
      have h2 : sderCounterexampleMap (m + t • mHat) = 0 := by
        dsimp only [sderCounterexampleMap]; split_ifs with hc
        · exact absurd hc (hnotS t ht)
        · rfl
      rw [h2, h1, zero_sub, smul_neg, ← neg_add', norm_neg]
      calc |t|⁻¹ - ‖DG m mHat‖
          = ‖t⁻¹ • e₁‖ - ‖-DG m mHat‖ := by
              rw [norm_neg, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_inv]
        _ ≤ ‖t⁻¹ • e₁ - (-DG m mHat)‖ := norm_sub_norm_le _ _
        _ = ‖t⁻¹ • e₁ + DG m mHat‖ := by rw [sub_neg_eq_add]
    have hle_zero : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t|⁻¹ ≤ ‖DG m mHat‖ + 1 := by
      filter_upwards [hbound, hmG.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with t ht1 ht2; linarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hle_zero
    obtain ⟨δ, hδ_pos, hδ⟩ := hle_zero
    let t₀ : ℝ := min (δ / 2) ((‖DG m mHat‖ + 2)⁻¹)
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
    have ht₀_le := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt (by linarith)) ht₀_pos.ne'
    rw [abs_of_pos ht₀_pos] at ht₀_le
    have hinv_ge : ‖DG m mHat‖ + 2 ≤ t₀⁻¹ := by
      rw [le_inv_comm₀ (by positivity) ht₀_pos]; exact min_le_right _ _
    linarith

/-- Characteristic function of the shifted Gaussian prior `(priorMeasure C_pr).map (· + h)`. -/
theorem charFun_map_add_const [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (h t : M) :
    charFun ((priorMeasure C_pr).map (· + h)) t =
      Complex.exp (⟪t, h⟫_ℝ * Complex.I - ⟪C_pr t, t⟫_ℝ / 2) := by
  rw [charFun_apply, integral_map (measurable_add_const h).aemeasurable (by fun_prop)]
  have hpt (x : M) :
      Complex.exp (⟪x + h, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪t, h⟫_ℝ * Complex.I) * Complex.exp (⟪x, t⟫_ℝ * Complex.I) := by
    rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm, real_inner_comm h t]
  simp_rw [hpt]
  rw [integral_const_mul, ← charFun_apply, priorMeasure_def,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc t, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add, sub_eq_add_neg]

/-- Characteristic function of `(priorMeasure C_pr).map (· + cmEmbedding C_pr δm)` expressed via
the Cameron–Martin inner product `⟪C_pr.energyEmbedding t, δm⟫_ℝ`. -/
theorem charFun_map_add_cmEmbedding [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (δm : CMParamSpace C_pr) (t : M) :
    charFun ((priorMeasure C_pr).map (· + cmEmbedding C_pr δm)) t =
      Complex.exp (⟪C_pr.energyEmbedding t, δm⟫_ℝ * Complex.I - ⟪C_pr t, t⟫_ℝ / 2) := by
  have hinner : ⟪t, cmEmbedding C_pr δm⟫_ℝ = ⟪C_pr.energyEmbedding t, δm⟫_ℝ := by
    rw [real_inner_comm, inner_cmEmbedding_energyEmbedding C_pr δm t, real_inner_comm]
  rw [charFun_map_add_const hPos htc, hinner]

private lemma integral_inner_sq_priorMeasure [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (z : M) :
    ∫ x, ⟪z, x⟫_ℝ ^ 2 ∂(priorMeasure C_pr) = ‖C_pr.energyEmbedding z‖ ^ 2 := by
  let μ := priorMeasure C_pr
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  have hcov : ProbabilityTheory.centeredCovarianceOperator μ = C_pr :=
    ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0 hPos htc
  have hid : μ[id] = 0 := ProbabilityTheory.integral_id_hilbertGaussian 0 C_pr
  have hint := ProbabilityTheory.inner_centeredCovarianceOperator_eq_integral
    (IsGaussian.memLp_two_id (μ := μ)) z z
  rw [hcov, hid] at hint
  have hpt (x : M) : ⟪z, x⟫_ℝ ^ 2 = ⟪x - 0, z⟫_ℝ * ⟪x - 0, z⟫_ℝ := by
    rw [sub_zero, real_inner_comm, sq]
  simp_rw [hpt]
  rw [← hint, hPos.inner_left_eq_inner_right, ← C_pr.inner_energyEmbedding hC z z,
    real_inner_self_eq_norm_sq]

private lemma hasLaw_inner_priorMeasure [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (z : M) :
    HasLaw (fun x : M ↦ ⟪z, x⟫_ℝ) (gaussianReal 0 (‖C_pr.energyEmbedding z‖ ^ 2).toNNReal)
      (priorMeasure C_pr) := by
  let μ := priorMeasure C_pr; let L : M →L[ℝ] ℝ := innerSL ℝ z
  have hL : HasLaw L (gaussianReal (μ[L]) (Var[L; μ]).toNNReal) μ :=
    ⟨by fun_prop, IsGaussian.map_eq_gaussianReal L⟩
  have hm : μ[L] = 0 := by
    have hid : μ[id] = 0 := ProbabilityTheory.integral_id_hilbertGaussian 0 C_pr
    change ∫ x, L x ∂μ = 0
    rw [L.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ))]
    change L (μ[id]) = 0; rw [hid, map_zero]
  have hv : Var[L; μ] = ‖C_pr.energyEmbedding z‖ ^ 2 := by
    rw [variance_eq_integral (by fun_prop), hm]
    simpa [L, sub_zero] using integral_inner_sq_priorMeasure hPos htc z
  rw [hm, hv] at hL; exact hL

private lemma integral_cexp_inner_mul_I_add_inner [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (t v : M) :
    ∫ x, Complex.exp ((⟪t, x⟫_ℝ : ℂ) * Complex.I + (⟪v, x⟫_ℝ : ℂ)) ∂(priorMeasure C_pr) =
      Complex.exp ((‖C_pr.energyEmbedding v‖ ^ 2 / 2 : ℝ) +
        (⟪C_pr.energyEmbedding t, C_pr.energyEmbedding v⟫_ℝ : ℂ) * Complex.I -
        (⟪C_pr t, t⟫_ℝ : ℂ) / 2) := by
  let μ := priorMeasure C_pr
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  have hcov : ProbabilityTheory.centeredCovarianceOperator μ = C_pr :=
    ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0 hPos htc
  have hmean : ∫ x : M, x ∂μ = 0 := ProbabilityTheory.integral_id_hilbertGaussian 0 C_pr
  have hvar (z : M) : ⟪C_pr z, z⟫_ℝ = ‖C_pr.energyEmbedding z‖ ^ 2 := by
    rw [hPos.inner_left_eq_inner_right, ← C_pr.inner_energyEmbedding hC z z,
      real_inner_self_eq_norm_sq]
  let c : ℝ := ⟪C_pr.energyEmbedding t, C_pr.energyEmbedding v⟫_ℝ / ‖C_pr.energyEmbedding t‖ ^ 2
  let w : M := v - c • t
  have hc_mul :
      c * ‖C_pr.energyEmbedding t‖ ^ 2 = ⟪C_pr.energyEmbedding t, C_pr.energyEmbedding v⟫_ℝ := by
    by_cases ht0 : ‖C_pr.energyEmbedding t‖ = 0
    · simp [c, norm_eq_zero.mp ht0]
    · dsimp only [c]; exact div_mul_cancel₀ _ (pow_ne_zero 2 ht0)
  have horth : ⟪C_pr t, w⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, hPos.inner_left_eq_inner_right t v,
      ← C_pr.inner_energyEmbedding hC t v, hvar t, hc_mul, sub_self]
  have hind : IndepFun (fun x : M ↦ ⟪t, x⟫_ℝ) (fun x : M ↦ ⟪w, x⟫_ℝ) μ := by
    have hi := ProbabilityTheory.IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_cov_zero
      (μ := μ) (v := ![t, w]) (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd,
          Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hij ⊢
        · exact absurd rfl hij
        · rwa [hcov]
        · rw [hcov, hPos.inner_left_eq_inner_right, real_inner_comm]; exact horth
        · exact absurd rfl hij)
    exact (hi.indepFun (by decide : (0 : Fin 2) ≠ 1)).congr
      (ae_of_all μ fun x ↦ by simp [hmean, real_inner_comm])
      (ae_of_all μ fun x ↦ by simp [hmean, real_inner_comm])
  have hsplit (x : M) :
      Complex.exp ((⟪t, x⟫_ℝ : ℂ) * Complex.I + (⟪v, x⟫_ℝ : ℂ)) =
        Complex.exp ((Complex.I + (c : ℂ)) * (⟪t, x⟫_ℝ : ℂ)) *
          Complex.exp ((1 : ℂ) * (⟪w, x⟫_ℝ : ℂ)) := by
    nth_rw 1 [show v = c • t + w by simp [w]]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, Complex.ofReal_add,
      Complex.ofReal_mul, ← Complex.exp_add]
    congr 1; ring
  simp_rw [hsplit]
  have hint1 :
      Integrable (fun x : M ↦ Complex.exp ((Complex.I + (c : ℂ)) * (⟪t, x⟫_ℝ : ℂ))) μ := by
    refine ((hasLaw_inner_priorMeasure hPos htc t).integrable_comp
      (integrable_exp_mul_gaussianReal c)).norm.mono' (by fun_prop) (ae_of_all μ fun x ↦ ?_)
    rw [Complex.norm_exp]; simp [add_mul, mul_comm c]
  have hint2 : Integrable (fun x : M ↦ Complex.exp ((1 : ℂ) * (⟪w, x⟫_ℝ : ℂ))) μ := by
    refine ((hasLaw_inner_priorMeasure hPos htc w).integrable_comp
      (integrable_exp_mul_gaussianReal 1)).norm.mono' (by fun_prop) (ae_of_all μ fun x ↦ ?_)
    rw [Complex.norm_exp]; simp
  have hind_exp := hind.comp
    (φ := fun u : ℝ ↦ Complex.exp ((Complex.I + (c : ℂ)) * (u : ℂ)))
    (ψ := fun u : ℝ ↦ Complex.exp ((1 : ℂ) * (u : ℂ))) (by fun_prop) (by fun_prop)
  change ∫ x, ((fun u : ℝ ↦ Complex.exp ((Complex.I + (c : ℂ)) * (u : ℂ))) ∘
      (fun x : M ↦ ⟪t, x⟫_ℝ)) x *
    ((fun u : ℝ ↦ Complex.exp ((1 : ℂ) * (u : ℂ))) ∘ (fun x : M ↦ ⟪w, x⟫_ℝ)) x ∂μ = _
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_exp
    hint1.aestronglyMeasurable hint2.aestronglyMeasurable]
  have hm1 := ProbabilityTheory.complexMGF_gaussianReal
    (hasLaw_inner_priorMeasure hPos htc t) (Complex.I + c)
  have hm2 := ProbabilityTheory.complexMGF_gaussianReal
    (hasLaw_inner_priorMeasure hPos htc w) 1
  rw [ProbabilityTheory.complexMGF] at hm1 hm2
  change (∫ x, Complex.exp ((Complex.I + (c : ℂ)) * (⟪t, x⟫_ℝ : ℂ)) ∂μ) *
      (∫ x, Complex.exp ((1 : ℂ) * (⟪w, x⟫_ℝ : ℂ)) ∂μ) = _
  rw [hm1, hm2, ← Complex.exp_add]; congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_add, one_pow, mul_one,
    Real.coe_toNNReal _ (sq_nonneg _)]
  have hnorm_v : ‖C_pr.energyEmbedding v‖ ^ 2 =
      ‖C_pr.energyEmbedding w‖ ^ 2 + c ^ 2 * ‖C_pr.energyEmbedding t‖ ^ 2 := by
    have hinner_tw : ⟪C_pr.energyEmbedding t, C_pr.energyEmbedding w⟫_ℝ = 0 := by
      rw [C_pr.inner_energyEmbedding hC t w, ← hPos.inner_left_eq_inner_right]; exact horth
    rw [show v = c • t + w by simp [w], map_add, map_smul, @norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, RCLike.conj_to_real, hinner_tw,
      mul_zero, mul_zero, add_zero, add_comm]
  rw [hvar t, hnorm_v, ← hc_mul]; push_cast; rw [add_sq, Complex.I_sq]; ring

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have hle (x y : ℝ) (hxy : x ≤ y) :
      Real.exp y - Real.exp x ≤ (y - x) * (Real.exp x + Real.exp y) := by
    have h1 : (1 - (y - x)) * Real.exp (y - x) ≤ 1 := by
      have hexp : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(y - x))
      calc (1 - (y - x)) * Real.exp (y - x)
          ≤ Real.exp (-(y - x)) * Real.exp (y - x) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (y - x) - 1 ≤ (y - x) * Real.exp (y - x) := by linarith
    have h3 : Real.exp y - Real.exp x ≤ (y - x) * Real.exp y := by
      calc Real.exp y - Real.exp x
          = Real.exp x * (Real.exp (y - x) - 1) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        _ ≤ Real.exp x * ((y - x) * Real.exp (y - x)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = (y - x) * Real.exp y := by
            rw [← mul_assoc, mul_comm (Real.exp x), mul_assoc, ← Real.exp_add, add_sub_cancel]
    nlinarith [sub_nonneg.mpr hxy, Real.exp_pos x]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hle a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), add_comm (Real.exp a)]; exact hle b a hba

/-- **Cameron–Martin shift equivalence (`lem:sder` part (i))**: translating `priorMeasure C_pr`
by `cmEmbedding C_pr δm` yields a measure mutually absolutely continuous with
`priorMeasure C_pr`. -/
theorem mutuallyAbsolutelyContinuous_map_add_cmEmbedding
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (δm : CMParamSpace C_pr) :
    ((priorMeasure C_pr).map (· + cmEmbedding C_pr δm)) ≪ priorMeasure C_pr ∧
      priorMeasure C_pr ≪ ((priorMeasure C_pr).map (· + cmEmbedding C_pr δm)) := by
  let μ := priorMeasure C_pr; let h : M := cmEmbedding C_pr δm
  have hseq : ∀ k : ℕ, ∃ v : M, ‖C_pr.energyEmbedding v - δm‖ < ((2 : ℝ)⁻¹) ^ (k + 1) := by
    intro k
    obtain ⟨v, hv⟩ := C_pr.denseRange_energyEmbedding.exists_dist_lt δm
      (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (k + 1))
    exact ⟨v, by simpa [dist_eq_norm, norm_sub_rev] using hv⟩
  let v : ℕ → M := fun k ↦ (hseq k).choose
  have hv_bound (k : ℕ) : ‖C_pr.energyEmbedding (v k) - δm‖ < ((2 : ℝ)⁻¹) ^ (k + 1) :=
    (hseq k).choose_spec
  have hv_lim : Tendsto (fun k : ℕ ↦ C_pr.energyEmbedding (v k)) atTop (𝓝 δm) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun k ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ (hv_bound k).le)
  let X : ℕ → M → ℝ := fun k x ↦ ⟪v k, x⟫_ℝ
  let D : ℕ → M → ℝ := fun k x ↦ X (k + 1) x - X k x
  have hD_norm (k : ℕ) : ‖C_pr.energyEmbedding (v (k + 1) - v k)‖ ≤ ((2 : ℝ)⁻¹) ^ k := by
    rw [map_sub]
    calc ‖C_pr.energyEmbedding (v (k + 1)) - C_pr.energyEmbedding (v k)‖
        = ‖(C_pr.energyEmbedding (v (k + 1)) - δm) - (C_pr.energyEmbedding (v k) - δm)‖ := by
          abel_nf
      _ ≤ ‖C_pr.energyEmbedding (v (k + 1)) - δm‖ + ‖C_pr.energyEmbedding (v k) - δm‖ :=
          norm_sub_le _ _
      _ ≤ ((2 : ℝ)⁻¹) ^ (k + 2) + ((2 : ℝ)⁻¹) ^ (k + 1) :=
          add_le_add (hv_bound (k + 1)).le (hv_bound k).le
      _ ≤ ((2 : ℝ)⁻¹) ^ k := by
          rw [pow_succ, pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
  have hD_meas (k : ℕ) : Measurable (fun x : M ↦ |D k x|) :=
    (continuous_abs.comp
      ((continuous_const.inner continuous_id).sub
        (continuous_const.inner continuous_id))).measurable
  have hD_lint : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal |D k x| ∂μ < ⊤ := by
    rw [lintegral_tsum (f := fun k x ↦ ENNReal.ofReal |D k x|)
      fun k ↦ (ENNReal.measurable_ofReal.comp (hD_meas k)).aemeasurable]
    have hbound_k (k : ℕ) : ∫⁻ x, ENNReal.ofReal |D k x| ∂μ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) := by
      have hD_lp : MemLp (fun x : M ↦ |D k x|) 2 μ :=
        (((innerSL ℝ (v (k + 1))) - (innerSL ℝ (v k))).comp_memLp'
          (IsGaussian.memLp_two_id (μ := μ))).norm
      rw [← ofReal_integral_eq_lintegral_ofReal (hD_lp.integrable one_le_two)
        (ae_of_all μ fun x ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hD_lp (memLp_const (1 : ℝ))
      have hsq_le : (∫ x, |D k x| ∂μ) ^ 2 ≤ (((2 : ℝ)⁻¹) ^ k) ^ 2 := by
        have h1 : (∫ x, |D k x| ∂μ) ^ 2 ≤ ∫ x, ⟪v (k + 1) - v k, x⟫_ℝ ^ 2 ∂μ := by
          simpa [D, X, inner_sub_left, sq_abs] using hcs
        rw [integral_inner_sq_priorMeasure hPos htc] at h1
        exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (hD_norm k) 2)
      exact le_of_sq_le_sq hsq_le (by positivity)
    refine (tsum_le_tsum hbound_k).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  let W : M → ℝ := fun x ↦ X 0 x + ∑' k : ℕ, D k x
  have hW_meas : Measurable W := (continuous_const.inner continuous_id).measurable.add
    (Measurable.tsum fun k ↦ ((continuous_const.inner continuous_id).sub
      (continuous_const.inner continuous_id)).measurable)
  have hX_lim : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ X k x) atTop (𝓝 (W x)) := by
    have hmeas_ofReal : ∀ k, Measurable (fun x : M ↦ ENNReal.ofReal |D k x|) :=
      fun k ↦ ENNReal.measurable_ofReal.comp (hD_meas k)
    filter_upwards [ae_lt_top (Measurable.tsum hmeas_ofReal) hD_lint.ne] with x hx
    have hsum_x : Summable (fun k : ℕ ↦ |D k x|) := by
      refine summable_of_sum_range_le (fun k ↦ abs_nonneg _)
        (c := (∑' k : ℕ, ENNReal.ofReal |D k x|).toReal) fun N ↦ ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal hx.ne,
        ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ abs_nonneg _)]
      exact sum_le_tsum (Finset.range N)
    refine ((tendsto_const_nhds (x := X 0 x)).add hsum_x.of_abs.hasSum.tendsto_sum_nat).congr
      fun k ↦ ?_
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; dsimp only [D]; ring
  let g_k : ℕ → M → ℝ := fun k x ↦ Real.exp (X k x - ‖δm‖ ^ 2 / 2)
  let ρ : M → ℝ := fun x ↦ Real.exp (W x - ‖δm‖ ^ 2 / 2)
  have hρ_meas : Measurable ρ := Real.measurable_exp.comp (hW_meas.sub measurable_const)
  let B : ℝ := (‖δm‖ + 1) ^ 2
  have hB (k : ℕ) : ‖C_pr.energyEmbedding (v k)‖ ^ 2 ≤ B := by
    have h1 : ‖C_pr.energyEmbedding (v k)‖ ≤ ‖δm‖ + 1 := by
      calc ‖C_pr.energyEmbedding (v k)‖
          = ‖(C_pr.energyEmbedding (v k) - δm) + δm‖ := by rw [sub_add_cancel]
        _ ≤ ‖C_pr.energyEmbedding (v k) - δm‖ + ‖δm‖ := norm_add_le _ _
        _ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) + ‖δm‖ := add_le_add (hv_bound k).le le_rfl
        _ ≤ 1 + ‖δm‖ := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = ‖δm‖ + 1 := add_comm 1 ‖δm‖
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hgk_sq (k : ℕ) :
      Integrable (fun x : M ↦ g_k k x ^ 2) μ ∧ ∫ x, g_k k x ^ 2 ∂μ ≤ Real.exp (2 * B) := by
    have hpt (x : M) : g_k k x ^ 2 = Real.exp (-‖δm‖ ^ 2) * Real.exp (2 * X k x) := by
      simp only [g_k]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hint : Integrable (fun x : M ↦ g_k k x ^ 2) μ := by
      simp_rw [hpt]
      exact ((hasLaw_inner_priorMeasure hPos htc (v k)).integrable_comp
        (integrable_exp_mul_gaussianReal 2)).const_mul _
    refine ⟨hint, ?_⟩; simp_rw [hpt, integral_const_mul]
    have hmgf := ProbabilityTheory.mgf_gaussianReal (hasLaw_inner_priorMeasure hPos htc (v k)) 2
    rw [ProbabilityTheory.mgf] at hmgf
    simp only [zero_mul, zero_add, Real.coe_toNNReal _ (sq_nonneg _)] at hmgf
    ring_nf at hmgf ⊢; rw [hmgf]
    calc Real.exp (-(‖δm‖ ^ 2)) * Real.exp (‖C_pr.energyEmbedding (v k)‖ ^ 2 * 2)
        ≤ 1 * Real.exp (B * 2) :=
          mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
            (Real.exp_le_exp.mpr (by nlinarith [hB k])) (Real.exp_pos _).le zero_le_one
      _ = Real.exp (B * 2) := one_mul _
  have hL2_ρ : Integrable (fun x : M ↦ ρ x ^ 2) μ := by
    have hae_lim : ∀ᵐ x ∂μ,
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal (g_k k x ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (ρ x ^ 2))) := by
      filter_upwards [hX_lim] with x hx
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((by fun_prop : Continuous fun w : ℝ ↦ Real.exp (w - ‖δm‖ ^ 2 / 2) ^ 2).tendsto
          (W x)).comp hx)
    have hfatou : ∫⁻ x, ENNReal.ofReal (ρ x ^ 2) ∂μ ≤ ENNReal.ofReal (Real.exp (2 * B)) := by
      calc ∫⁻ x, ENNReal.ofReal (ρ x ^ 2) ∂μ
          = ∫⁻ x, liminf (fun k : ℕ ↦ ENNReal.ofReal (g_k k x ^ 2)) atTop ∂μ :=
            lintegral_congr_ae (hae_lim.mono fun x hx ↦ hx.liminf_eq.symm)
        _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x, ENNReal.ofReal (g_k k x ^ 2) ∂μ) atTop :=
            lintegral_liminf_le fun k ↦ by fun_prop
        _ ≤ ENNReal.ofReal (Real.exp (2 * B)) := by
            refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
            obtain ⟨k, hk⟩ := hb.exists; refine hk.trans ?_
            rw [← ofReal_integral_eq_lintegral_ofReal (hgk_sq k).1
              (ae_of_all μ fun x ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hgk_sq k).2
    refine ⟨by fun_prop, ?_⟩; rw [HasFiniteIntegral]
    have heq : (fun x : M ↦ ‖ρ x ^ 2‖ₑ) = fun x : M ↦ ENNReal.ofReal (ρ x ^ 2) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]; exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hint_ρ : Integrable ρ μ :=
    ((integrable_const (1 : ℝ)).add hL2_ρ).mono' hρ_meas.aestronglyMeasurable
      (ae_of_all μ fun x ↦ by
        rw [Pi.add_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
        nlinarith [sq_nonneg (ρ x - 1)])
  have hfin_wd : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_ρ (ae_of_all μ fun x ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hmap_eq : μ.map (· + h) = μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_map_add_const hPos htc h t, charFun_apply,
      integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
        (ae_of_all μ fun x ↦ ENNReal.ofReal_lt_top)]
    have hpt_eq : (fun x : M ↦ (ENNReal.ofReal (ρ x)).toReal •
        Complex.exp (⟪x, t⟫_ℝ * Complex.I)) =
        fun x : M ↦ Complex.exp (⟪t, x⟫_ℝ * Complex.I) * ((ρ x : ℝ) : ℂ) := by
      ext x
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, mul_comm,
        real_inner_comm x t]
    rw [hpt_eq]
    let f_k : ℕ → M → ℂ := fun k x ↦ Complex.exp (⟪t, x⟫_ℝ * Complex.I) * ((g_k k x : ℝ) : ℂ)
    let f_lim : M → ℂ := fun x ↦ Complex.exp (⟪t, x⟫_ℝ * Complex.I) * ((ρ x : ℝ) : ℂ)
    have hf_lim_val : Tendsto (fun k : ℕ ↦ ∫ x, f_k k x ∂μ) atTop
        (𝓝 (Complex.exp (⟪t, h⟫_ℝ * Complex.I - ⟪C_pr t, t⟫_ℝ / 2))) := by
      have hfk_eq (k : ℕ) : ∫ x, f_k k x ∂μ =
          Complex.exp ((‖C_pr.energyEmbedding (v k)‖ ^ 2 / 2 - ‖δm‖ ^ 2 / 2 : ℝ) +
            (⟪C_pr.energyEmbedding t, C_pr.energyEmbedding (v k)⟫_ℝ : ℂ) * Complex.I -
            (⟪C_pr t, t⟫_ℝ : ℂ) / 2) := by
        have hpt (x : M) : f_k k x =
            Complex.exp ((-(‖δm‖ ^ 2 / 2) : ℝ)) *
              Complex.exp ((⟪t, x⟫_ℝ : ℂ) * Complex.I + (⟪v k, x⟫_ℝ : ℂ)) := by
          simp only [f_k, g_k, X, Complex.ofReal_exp, sub_eq_add_neg,
            Complex.ofReal_add, Complex.ofReal_neg, Complex.exp_add]; ring
        rw [integral_congr_ae (ae_of_all μ hpt), integral_const_mul]
        dsimp only [μ]
        rw [integral_cexp_inner_mul_I_add_inner hPos htc t (v k), ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hfk_eq]
      have hlim_w := ((by fun_prop : Continuous fun w : CMParamSpace C_pr ↦
        Complex.exp ((‖w‖ ^ 2 / 2 - ‖δm‖ ^ 2 / 2 : ℝ) +
          (⟪C_pr.energyEmbedding t, w⟫_ℝ : ℂ) * Complex.I - (⟪C_pr t, t⟫_ℝ : ℂ) / 2)).tendsto
        δm).comp hv_lim
      have hinner_tu : ⟪C_pr.energyEmbedding t, δm⟫_ℝ = ⟪t, h⟫_ℝ := by
        rw [real_inner_comm, ← inner_cmEmbedding_energyEmbedding C_pr δm t, real_inner_comm]
      have h0 : (‖δm‖ ^ 2 / 2 - ‖δm‖ ^ 2 / 2 : ℝ) = 0 := sub_self _
      have hnhds :
          Complex.exp ((‖δm‖ ^ 2 / 2 - ‖δm‖ ^ 2 / 2 : ℝ) +
            (⟪C_pr.energyEmbedding t, δm⟫_ℝ : ℂ) * Complex.I - (⟪C_pr t, t⟫_ℝ : ℂ) / 2) =
          Complex.exp (⟪t, h⟫_ℝ * Complex.I - ⟪C_pr t, t⟫_ℝ / 2) := by
        rw [hinner_tu, h0, Complex.ofReal_zero, zero_add]
      exact hnhds ▸ hlim_w
    have hf_lim_int : Tendsto (fun k : ℕ ↦ ∫ x, f_k k x ∂μ) atTop (𝓝 (∫ x, f_lim x ∂μ)) := by
      have hint_fk (k : ℕ) : Integrable (f_k k) μ := by
        have h2 : Integrable (g_k k) μ := by
          have hpt (x : M) : g_k k x = Real.exp (-(‖δm‖ ^ 2 / 2)) * Real.exp (1 * X k x) := by
            simp only [g_k]; rw [← Real.exp_add]; congr 1; ring
          exact (((hasLaw_inner_priorMeasure hPos htc (v k)).integrable_comp
            (integrable_exp_mul_gaussianReal 1)).const_mul _).congr
            (ae_of_all μ fun x ↦ (hpt x).symm)
        refine h2.mono' (by fun_prop) (ae_of_all μ fun x ↦ ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      have hint_flim : Integrable f_lim μ := by
        refine hint_ρ.mono' (by fun_prop) (ae_of_all μ fun x ↦ ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      have hdiff_fatou (k : ℕ) : ∫⁻ x, ENNReal.ofReal ((X k x - W x) ^ 2) ∂μ ≤
          ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ k) ^ 2) := by
        have hae_sq : ∀ᵐ x ∂μ,
            Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((X k x - X (k + m) x) ^ 2)) atTop
              (𝓝 (ENNReal.ofReal ((X k x - W x) ^ 2))) := by
          filter_upwards [hX_lim] with x hx
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((continuous_const.sub continuous_id).pow 2).tendsto (W x) |>.comp
              ((hx.comp (tendsto_add_atTop_nat k)).congr fun m ↦ by
                dsimp only [Function.comp_apply]; rw [add_comm m k]))
        calc ∫⁻ x, ENNReal.ofReal ((X k x - W x) ^ 2) ∂μ
            = ∫⁻ x, liminf (fun m : ℕ ↦ ENNReal.ofReal ((X k x - X (k + m) x) ^ 2))
                atTop ∂μ := lintegral_congr_ae (hae_sq.mono fun x hx ↦ hx.liminf_eq.symm)
          _ ≤ liminf (fun m : ℕ ↦ ∫⁻ x, ENNReal.ofReal ((X k x - X (k + m) x) ^ 2) ∂μ)
                atTop := lintegral_liminf_le fun m ↦ by fun_prop
          _ ≤ ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ k) ^ 2) := by
              refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
              obtain ⟨m, hm⟩ := hb.exists; refine hm.trans ?_
              have hpt_m (x : M) : (X k x - X (k + m) x) ^ 2 = ⟪v k - v (k + m), x⟫_ℝ ^ 2 := by
                dsimp only [X]; rw [inner_sub_left]
              have hint_m : Integrable (fun x : M ↦ (X k x - X (k + m) x) ^ 2) μ :=
                (((innerSL ℝ (v k)).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))).sub
                  ((innerSL ℝ (v (k + m))).comp_memLp'
                    (IsGaussian.memLp_two_id (μ := μ)))).integrable_sq
              rw [← ofReal_integral_eq_lintegral_ofReal hint_m
                (ae_of_all μ fun x ↦ sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              simp_rw [hpt_m]
              rw [integral_inner_sq_priorMeasure hPos htc (v k - v (k + m)), map_sub]
              have hpow : ((2 : ℝ)⁻¹) ^ (k + m + 1) ≤ ((2 : ℝ)⁻¹) ^ (k + 1) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
              have hnorm_m : ‖C_pr.energyEmbedding (v k) - C_pr.energyEmbedding (v (k + m))‖ ≤
                  ((2 : ℝ)⁻¹) ^ k :=
                calc ‖C_pr.energyEmbedding (v k) - C_pr.energyEmbedding (v (k + m))‖
                    = ‖(C_pr.energyEmbedding (v k) - δm) -
                        (C_pr.energyEmbedding (v (k + m)) - δm)‖ := by abel_nf
                  _ ≤ ‖C_pr.energyEmbedding (v k) - δm‖ +
                        ‖C_pr.energyEmbedding (v (k + m)) - δm‖ := norm_sub_le _ _
                  _ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) + ((2 : ℝ)⁻¹) ^ (k + m + 1) :=
                      add_le_add (hv_bound k).le (hv_bound (k + m)).le
                  _ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) + ((2 : ℝ)⁻¹) ^ (k + 1) := by linarith
                  _ = ((2 : ℝ)⁻¹) ^ k := by rw [pow_succ]; ring
              exact pow_le_pow_left₀ (norm_nonneg _) hnorm_m 2
      have hW_memLp : MemLp W 2 μ := by
        have h0 : MemLp (X 0) 2 μ :=
          (innerSL ℝ (v 0)).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
        have h0W : MemLp (fun x : M ↦ X 0 x - W x) 2 μ := by
          refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ⟨by fun_prop, ?_⟩
          rw [HasFiniteIntegral]
          have heq : (fun x : M ↦ ‖(X 0 x - W x) ^ 2‖ₑ) =
              fun x : M ↦ ENNReal.ofReal ((X 0 x - W x) ^ 2) := by
            ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          rw [heq]; exact (hdiff_fatou 0).trans_lt ENNReal.ofReal_lt_top
        have hW_eq : (fun x : M ↦ X 0 x - (X 0 x - W x)) = W := by ext x; ring
        exact hW_eq ▸ (h0.sub h0W)
      let C_exp : ℝ := 2 * Real.exp (2 * B) + 2 * ∫ x, ρ x ^ 2 ∂μ
      have hC_exp_nn : 0 ≤ C_exp := by positivity
      have hbound_int (k : ℕ) :
          ‖∫ x, f_k k x ∂μ - ∫ x, f_lim x ∂μ‖ ≤ √C_exp * ((2 : ℝ)⁻¹) ^ k := by
        rw [← integral_sub (hint_fk k) hint_flim]
        have hint_XW : Integrable (fun x : M ↦ (X k x - W x) ^ 2) μ :=
          (((innerSL ℝ (v k)).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))).sub
            hW_memLp).integrable_sq
        have hdiff_L2 : ∫ x, (X k x - W x) ^ 2 ∂μ ≤ (((2 : ℝ)⁻¹) ^ k) ^ 2 := by
          rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
            ofReal_integral_eq_lintegral_ofReal hint_XW (ae_of_all μ fun x ↦ sq_nonneg _)]
          exact hdiff_fatou k
        have hint_sum2 : Integrable (fun x : M ↦ (g_k k x + ρ x) ^ 2) μ :=
          (((hgk_sq k).1.const_mul 2).add (hL2_ρ.const_mul 2)).mono' (by fun_prop)
            (ae_of_all μ fun x ↦ by
              rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
              nlinarith [sq_nonneg (g_k k x - ρ x)])
        have hlp_XW : MemLp (fun x : M ↦ |X k x - W x|) 2 μ :=
          (memLp_two_iff_integrable_sq (by fun_prop)).mpr
            (hint_XW.congr (ae_of_all μ fun x ↦ by simp [sq_abs]))
        have hlp_sum : MemLp (fun x : M ↦ g_k k x + ρ x) 2 μ :=
          (memLp_two_iff_integrable_sq (by fun_prop)).mpr hint_sum2
        have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hlp_XW hlp_sum
        have hsum_le : ∫ x, (g_k k x + ρ x) ^ 2 ∂μ ≤ C_exp := by
          calc ∫ x, (g_k k x + ρ x) ^ 2 ∂μ
              ≤ ∫ x, 2 * g_k k x ^ 2 + 2 * ρ x ^ 2 ∂μ :=
                integral_mono hint_sum2 (((hgk_sq k).1.const_mul 2).add (hL2_ρ.const_mul 2))
                  fun x ↦ by nlinarith [sq_nonneg (g_k k x - ρ x)]
            _ = 2 * ∫ x, g_k k x ^ 2 ∂μ + 2 * ∫ x, ρ x ^ 2 ∂μ := by
                rw [integral_add ((hgk_sq k).1.const_mul 2) (hL2_ρ.const_mul 2),
                  integral_const_mul, integral_const_mul]
            _ ≤ C_exp := by dsimp only [C_exp]; linarith [(hgk_sq k).2]
        have hpt_norm (x : M) : ‖f_k k x - f_lim x‖ ≤ |X k x - W x| * (g_k k x + ρ x) := by
          have hsub : f_k k x - f_lim x =
              Complex.exp (⟪t, x⟫_ℝ * Complex.I) * (((g_k k x - ρ x : ℝ) : ℂ)) := by
            simp only [f_k, f_lim, g_k, Complex.ofReal_sub]; ring
          rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          have habs := abs_exp_sub_exp_le (X k x - ‖δm‖ ^ 2 / 2) (W x - ‖δm‖ ^ 2 / 2)
          rw [sub_sub_sub_cancel_right] at habs; exact habs
        have hsq_final : (∫ x, ‖f_k k x - f_lim x‖ ∂μ) ^ 2 ≤ (√C_exp * ((2 : ℝ)⁻¹) ^ k) ^ 2 := by
          have h1 := integral_mono ((hint_fk k).sub hint_flim).norm
            (hlp_XW.integrable_mul hlp_sum) hpt_norm
          have h2 := pow_le_pow_left₀ (integral_nonneg fun x ↦ norm_nonneg _) h1 2
          simp only [sq_abs] at hcs
          calc (∫ x, ‖f_k k x - f_lim x‖ ∂μ) ^ 2
              ≤ (∫ x, (X k x - W x) ^ 2 ∂μ) * (∫ x, (g_k k x + ρ x) ^ 2 ∂μ) := h2.trans hcs
            _ ≤ (((2 : ℝ)⁻¹) ^ k) ^ 2 * C_exp :=
                mul_le_mul hdiff_L2 hsum_le (integral_nonneg fun x ↦ sq_nonneg _) (by positivity)
            _ = (√C_exp * ((2 : ℝ)⁻¹) ^ k) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hC_exp_nn, mul_comm]
        exact (norm_integral_le_integral_norm _).trans (le_of_sq_le_sq hsq_final (by positivity))
      have hnorm_lim :
          Tendsto (fun k : ℕ ↦ ‖∫ x, f_k k x ∂μ - ∫ x, f_lim x ∂μ‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [mul_zero] using
            (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
              (by norm_num)).tendsto_atTop_zero.const_mul √C_exp)
          (fun k ↦ norm_nonneg _) hbound_int
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
    have heq_lim :
        Complex.exp (⟪t, h⟫_ℝ * Complex.I - ⟪C_pr t, t⟫_ℝ / 2) = ∫ x, f_lim x ∂μ :=
      tendsto_nhds_unique hf_lim_val hf_lim_int
    exact heq_lim
  rw [hmap_eq]
  exact ⟨withDensity_absolutelyContinuous μ _,
    withDensity_absolutelyContinuous' hρ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all μ fun x ↦ ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))⟩

/-- **Cameron–Martin shift singularity (`lem:sder` part (ii))**: translating `priorMeasure C_pr`
by any vector `h ∉ Set.range (cmEmbedding C_pr)` outside the Cameron–Martin subspace yields a
measure mutually singular with `priorMeasure C_pr`. -/
theorem mutuallySingular_map_add_of_notMem_range
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {h : M} (hh : h ∉ Set.range (cmEmbedding C_pr)) :
    Measure.MutuallySingular ((priorMeasure C_pr).map (· + h)) (priorMeasure C_pr) := by
  let μ := priorMeasure C_pr
  let K := CMParamSpace C_pr
  have hunbdd :
      ¬ ∃ C_bd : ℝ, 0 ≤ C_bd ∧ ∀ v : M, |⟪v, h⟫_ℝ| ≤ C_bd * ‖C_pr.energyEmbedding v‖ := by
    rintro ⟨C_bd, _hC_nn, hbd⟩
    let e : M →ₗ[ℝ] K := C_pr.energyEmbedding.toLinearMap
    have hdense : DenseRange e := C_pr.denseRange_energyEmbedding
    let F : K →L[ℝ] ℝ := (innerSL ℝ h).toLinearMap.extendOfNorm e
    let u : K := (InnerProductSpace.toDual ℝ K).symm F
    refine hh ⟨u, ext_inner_right ℝ fun v ↦ ?_⟩
    rw [inner_cmEmbedding_energyEmbedding C_pr u v]
    have hF : F (e v) = ⟪h, v⟫_ℝ :=
      LinearMap.extendOfNorm_eq hdense
        ⟨C_bd, fun w ↦ by
          have hw1 : |((innerSL ℝ h).toLinearMap w)| = |⟪w, h⟫_ℝ| :=
            congrArg abs (real_inner_comm w h)
          rw [Real.norm_eq_abs, hw1]
          exact hbd w⟩ v
    have hdu : ⟪u, e v⟫_ℝ = F (e v) := by rw [InnerProductSpace.toDual_symm_apply]
    change ⟪u, e v⟫_ℝ = ⟪h, v⟫_ℝ
    exact hdu.trans hF
  have hseq_w : ∀ k : ℕ, ∃ w : M, ⟪w, h⟫_ℝ = (k + 1 : ℝ) ∧
      ‖C_pr.energyEmbedding w‖ ≤ ((k + 1 : ℝ))⁻¹ := fun k ↦ by
    by_contra hno; push Not at hno
    refine hunbdd ⟨(k + 1 : ℝ) ^ 2, by positivity, fun v ↦ ?_⟩
    by_cases hvh : ⟪v, h⟫_ℝ = 0
    · rw [hvh, abs_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
    · let w : M := ((k + 1 : ℝ) / ⟪v, h⟫_ℝ) • v
      have hwh : ⟪w, h⟫_ℝ = (k + 1 : ℝ) := by
        rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hvh]
      have hwnorm := hno w hwh
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity)] at hwnorm
      have hpos_k : (0 : ℝ) < k + 1 := by positivity
      have habs_pos : 0 < |⟪v, h⟫_ℝ| := abs_pos.mpr hvh
      rw [div_mul_eq_mul_div, lt_div_iff₀ habs_pos, inv_mul_eq_div, div_lt_iff₀ hpos_k] at hwnorm
      nlinarith
  let w : ℕ → M := fun k ↦ (hseq_w k).choose
  have hw_h (k : ℕ) : ⟪w k, h⟫_ℝ = (k + 1 : ℝ) := (hseq_w k).choose_spec.1
  have hw_norm (k : ℕ) : ‖C_pr.energyEmbedding (w k)‖ ≤ ((k + 1 : ℝ))⁻¹ :=
    (hseq_w k).choose_spec.2
  let Y : ℕ → M → ℝ := fun k x ↦ ⟪w k, x⟫_ℝ
  have hae_Y : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ Y k x) atTop (𝓝 0) :=
    ae_tendsto_zero_of_integral_sq_le
      (fun k ↦ (continuous_const.inner continuous_id).measurable)
      (fun k ↦ ((innerSL ℝ (w k)).comp_memLp'
        (IsGaussian.memLp_two_id (μ := μ))).integrable_sq)
      (fun k ↦ by
        rw [integral_inner_sq_priorMeasure hPos htc (w k)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hw_norm k) 2).trans_eq
          (by rw [inv_pow]; norm_cast))
  let E : Set M := ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k ≥ N, {x : M | |Y k x| ≤ ((m + 1 : ℝ))⁻¹}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun _hk ↦ measurableSet_le
        (continuous_abs.comp (continuous_const.inner continuous_id)).measurable measurable_const
  have hE_eq : E = {x : M | Tendsto (fun k : ℕ ↦ Y k x) atTop (𝓝 0)} := by
    ext x
    simp only [E, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Metric.tendsto_atTop,
      Real.dist_eq, sub_zero]
    exact ⟨fun hx ε hε ↦ let ⟨m, hm⟩ := exists_nat_one_div_lt hε; let ⟨N, hN⟩ := hx m
      ⟨N, fun k hk ↦ (hN k hk).trans_lt (by simpa [one_div] using hm)⟩,
      fun hx m ↦ let ⟨N, hN⟩ := hx ((m + 1 : ℝ))⁻¹ (by positivity)
      ⟨N, fun k hk ↦ (hN k hk).le⟩⟩
  have hμ_compl : μ Eᶜ = 0 := by
    have hEc : Eᶜ = {x : M | ¬ Tendsto (fun k : ℕ ↦ Y k x) atTop (𝓝 0)} := by rw [hE_eq]; rfl
    rw [ae_iff, ← hEc] at hae_Y; exact hae_Y
  have hmap_E : (μ.map (· + h)) E = 0 := by
    rw [Measure.map_apply (measurable_add_const h) hE_meas]
    refine measure_mono_null (fun x hx ↦ ?_) hμ_compl
    rw [Set.mem_preimage, hE_eq, Set.mem_ofPred_eq] at hx
    rw [Set.mem_compl_iff, hE_eq, Set.mem_ofPred_eq]
    intro hx0
    have hdiff := hx.sub hx0
    have hconst : (fun k : ℕ ↦ Y k (x + h) - Y k x) = fun k : ℕ ↦ (k + 1 : ℝ) := by
      ext k; simp only [Y, inner_add_right, hw_h k]; ring
    rw [hconst, sub_zero] at hdiff
    obtain ⟨k, hk⟩ := (hdiff.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
    linarith
  exact ⟨E, hE_meas, hmap_E, hμ_compl⟩

/-- **Cameron–Martin shift dichotomy (`lem:sder`)**: shifting `priorMeasure C_pr` by `h : M`
preserves null sets if `h ∈ Set.range (cmEmbedding C_pr)` and yields a mutually singular measure
if `h ∉ Set.range (cmEmbedding C_pr)`. -/
theorem cameronMartin_shift_dichotomy
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (h : M) :
    (h ∈ Set.range (cmEmbedding C_pr) →
      ((priorMeasure C_pr).map (· + h)) ≪ priorMeasure C_pr ∧
        priorMeasure C_pr ≪ ((priorMeasure C_pr).map (· + h))) ∧
    (h ∉ Set.range (cmEmbedding C_pr) →
      Measure.MutuallySingular ((priorMeasure C_pr).map (· + h)) (priorMeasure C_pr)) :=
  ⟨fun ⟨δm, hδm⟩ ↦ hδm ▸ mutuallyAbsolutelyContinuous_map_add_cmEmbedding hPos htc δm,
    fun hh ↦ mutuallySingular_map_add_of_notMem_range hPos htc hh⟩

end StochasticDifferentiability

end Papers.arxiv_2403_08220

end
