module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18528.MeanVariance

import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Mean-Variance Dynamic Programming Value Bounds

Establishes the unconditional upper bound $h_t(\Lambda, \bm{f}) \le \rho_t^2$ and strict bounds
$h_t(\Lambda, \bm{f}) < \rho_t^2$ for the dynamic mean-variance auxiliary problem
$(\mathcal{A}_\mu)$, both under pointwise conditional expected return non-degeneracy and under the
probabilistic assumption of Theorem 4.1 that $E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$ is not almost
everywhere zero along `P.dpOptAttnPolicy` (Section 4 of Cui, Gao, and Kong, `arXiv:2403.18528`).

## Main declarations

- `Papers.arxiv_2403_18528.AttentionLQProblem.dpValueCoeff_le_cumRiskFreeReturn_sq`:
  unconditional upper bound $h_t(\Lambda, \bm{f}) \le \rho_t^2$ when $q_t = 0$ and $q_T = 1$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.dpValueCoeff_lt_cumRiskFreeReturn_sq`:
  strict backward induction bound $h_t(\Lambda, \bm{f}) < \rho_t^2$ under pointwise
  non-degeneracy of conditional expected excess returns.
- `Papers.arxiv_2403_18528.GaussianShockSpace.terminalPostReturnMean`: period-$(T-1)+$
  conditional expected excess return vector $E_{(T-1)+}[\bm{b}_T]$ along `P.dpOptAttnPolicy`.
- `GaussianShockSpace.dpValueCoeff_zero_lt_of_terminalPostReturnMean_not_ae_zero`:
  Theorem 4.1 strict initial bound $h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$ when
  $E_{(T-1)+}[\bm{b}_T]$ is not almost everywhere zero.

## Source correspondence

- Section 4, proof of Theorem 4.1 (`MMV_learning_one_column.tex`, lines 334–335):
  $h_t(\Lambda_t, \bm{f}_t) < \rho_t^2$ under Assumption 3.1 and
  $E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$.

## Formalization Notes

- In line 335 of `MMV_learning_one_column.tex`, the base-case bound at period $T - 1$ is
  misprinted as $h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < a_{T-1}^2$ instead of $a_T^2$
  ($\rho_{T-1}^2 = a_T^2$). See `Witnesses.lean` and `README.md#formalization-notes`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section StrictValueBound

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

private lemma dpMoment_one_eq [HasPosDefPostReturnCov P] (lam f sNorm : Fin k → ℝ)
    (ΛNext : ℝ) :
    P.dpWeightExpectation (fun _ _ ↦ 1) lam f sNorm ΛNext = 1 ∧
      P.dpReturnFirstMoment (fun _ _ ↦ 1) lam f sNorm ΛNext = P.postReturnMean f sNorm lam ∧
      (P.dpReturnSecondMoment (fun _ _ ↦ 1) lam f sNorm ΛNext).PosDef := by
  let μ := P.postFactorLaw lam f sNorm
  have hGauss : IsGaussian μ := by
    dsimp only [μ]
    rw [postFactorLaw_def]
    infer_instance
  let _ : IsGaussian μ := hGauss
  have hw1 : P.dpWeightExpectation (fun _ _ ↦ 1) lam f sNorm ΛNext = 1 := by
    simp [dpWeightExpectation_def]
  have hm1 : P.dpReturnFirstMoment (fun _ _ ↦ 1) lam f sNorm ΛNext =
      P.postReturnMean f sNorm lam := by
    ext i
    rw [dpReturnFirstMoment_def, postReturnMean_def]
    simp only [one_mul, Pi.add_apply, Matrix.mulVec, dotProduct]
    have hint_l (l : Fin k) : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        P.D i l * fVec.ofLp l) μ :=
      ((IsGaussian.memLp_dual μ (EuclideanSpace.proj l) 1 (by simp)).integrable le_rfl).const_mul _
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun l _ ↦ hint_l l),
      integral_const, integral_finsetSum _ fun l _ ↦ hint_l l]
    have hμu : μ.real Set.univ = 1 := by simp
    rw [hμu, smul_eq_mul, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul]
    have hm := TauCeti.Probability.integral_eval_multivariateGaussian
      (WithLp.toLp 2 (P.postFactorMean f sNorm lam)) (P.postFactorCov lam) l
    change P.D i l * ∫ fVec : EuclideanSpace ℝ (Fin k), fVec.ofLp l ∂μ =
      P.D i l * P.postFactorMean f sNorm lam l
    dsimp only [μ]; rw [postFactorLaw_def, hm]
  have hM2_pd : (P.dpReturnSecondMoment (fun _ _ ↦ 1) lam f sNorm ΛNext).PosDef := by
    have hSymm : (P.dpReturnSecondMoment (fun _ _ ↦ 1) lam f sNorm ΛNext).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, dpReturnSecondMoment_def, Matrix.of_apply, one_mul]
      congr 1; funext fVec
      rw [P.sigmaEps_posSemidef.isHermitian.isSymm.apply i j]
      ring
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun u hu ↦ ?_
    have hint := P.dpMoment_integrable_of_bound zero_le_one continuous_const
      (fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) lam f sNorm (le_rfl : (0 : ℝ) ≤ 0)
    have hint_entry (i j : Fin n) : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) μ :=
      (hint.2.2 i j).congr (Filter.Eventually.of_forall fun _ ↦ one_mul _)
    have hquad_eps (w : Fin n → ℝ) : u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ w) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (P.sigmaEps i j + w i * w j) := by
      simp only [dotProduct, Matrix.mulVec, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have heq : star u ⬝ᵥ P.dpReturnSecondMoment (fun _ _ ↦ 1) lam f sNorm ΛNext *ᵥ u =
        ∫ fVec : EuclideanSpace ℝ (Fin k),
          (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2) ∂μ := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hinner (i : Fin n) :
          (∑ j : Fin n, u i *
            (P.dpReturnSecondMoment (fun _ _ ↦ 1) lam f sNorm ΛNext i j * u j)) =
          ∫ fVec : EuclideanSpace ℝ (Fin k),
            ∑ j : Fin n, (u i * u j) *
              (P.sigmaEps i j +
                (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) ∂μ := by
        have hstep (j : Fin n) :
            u i * (P.dpReturnSecondMoment (fun _ _ ↦ 1) lam f sNorm ΛNext i j * u j) =
            ∫ fVec : EuclideanSpace ℝ (Fin k), (u i * u j) *
              (P.sigmaEps i j +
                (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) ∂μ := by
          rw [dpReturnSecondMoment_def, Matrix.of_apply]
          simp only [one_mul]
          rw [← integral_mul_const, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ ?_)
          ring
        simp_rw [hstep]
        exact (integral_finsetSum _ fun j _ ↦ (hint_entry i j).const_mul (u i * u j)).symm
      simp_rw [hinner]
      rw [← integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hint_entry i j).const_mul (u i * u j)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ ?_)
      simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum] using
        (hquad_eps (P.c + P.D *ᵥ fVec.ofLp)).symm
    rw [heq]
    have hpd_ret := P.posDef_postReturnCov_all lam
    have hpos_ret : 0 < u ⬝ᵥ (P.postReturnCov lam *ᵥ u) := by
      simpa only [star_trivial] using hpd_ret.dotProduct_mulVec_pos hu
    have hcov_sub (i j : Fin n) :
        ∫ fVec : EuclideanSpace ℝ (Fin k),
          (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) ∂μ =
        P.postReturnCov lam i j +
          P.postReturnMean f sNorm lam i * P.postReturnMean f sNorm lam j := by
      have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin k) ↦ P.sigmaEps i j) μ :=
        integrable_const _
      have h2 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) μ :=
        ((hint_entry i j).sub h1).congr
          (Filter.Eventually.of_forall fun _ ↦ add_sub_cancel_left _ _)
      have hmi : MemLp (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          (P.c + P.D *ᵥ fVec.ofLp) i) 2 μ := by
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        exact (memLp_const _).add (memLp_finsetSum _ fun l _ ↦
          (IsGaussian.memLp_dual μ (EuclideanSpace.proj l) 2 (by simp)).const_mul _)
      have hmj : MemLp (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          (P.c + P.D *ᵥ fVec.ofLp) j) 2 μ := by
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        exact (memLp_const _).add (memLp_finsetSum _ fun l _ ↦
          (IsGaussian.memLp_dual μ (EuclideanSpace.proj l) 2 (by simp)).const_mul _)
      have hce := covariance_eq_sub hmi hmj
      have hei : ∫ fVec : EuclideanSpace ℝ (Fin k), (P.c + P.D *ᵥ fVec.ofLp) i ∂μ =
          P.postReturnMean f sNorm lam i := by
        have h := congrFun hm1 i
        simpa only [dpReturnFirstMoment_def, one_mul] using h
      have hej : ∫ fVec : EuclideanSpace ℝ (Fin k), (P.c + P.D *ᵥ fVec.ofLp) j ∂μ =
          P.postReturnMean f sNorm lam j := by
        have h := congrFun hm1 j
        simpa only [dpReturnFirstMoment_def, one_mul] using h
      have hcov_prod : cov[fun fVec : EuclideanSpace ℝ (Fin k) ↦ (P.c + P.D *ᵥ fVec.ofLp) i,
          fun fVec : EuclideanSpace ℝ (Fin k) ↦ (P.c + P.D *ᵥ fVec.ofLp) j; μ] =
          (P.D * P.postFactorCov lam * P.Dᵀ) i j := by
        have hc_i : (fun fVec : EuclideanSpace ℝ (Fin k) ↦ (P.c + P.D *ᵥ fVec.ofLp) i) =
            fun fVec ↦ P.c i + ∑ l : Fin k, P.D i l * fVec.ofLp l := by
          ext fVec; simp [Matrix.mulVec, dotProduct]
        have hc_j : (fun fVec : EuclideanSpace ℝ (Fin k) ↦ (P.c + P.D *ᵥ fVec.ofLp) j) =
            fun fVec ↦ P.c j + ∑ r : Fin k, P.D j r * fVec.ofLp r := by
          ext fVec; simp [Matrix.mulVec, dotProduct]
        have hm_l (l : Fin k) : MemLp (fun fVec : EuclideanSpace ℝ (Fin k) ↦ fVec.ofLp l) 2 μ := by
          simpa using IsGaussian.memLp_dual μ (EuclideanSpace.proj l) 2 (by simp)
        have hint_sum_i : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
            ∑ l : Fin k, P.D i l * fVec.ofLp l) μ :=
          integrable_finsetSum _ fun l _ ↦ ((hm_l l).integrable one_le_two).const_mul _
        have hint_sum_j : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
            ∑ r : Fin k, P.D j r * fVec.ofLp r) μ :=
          integrable_finsetSum _ fun r _ ↦ ((hm_l r).integrable one_le_two).const_mul _
        rw [hc_i, hc_j, covariance_const_add_left hint_sum_i,
          covariance_const_add_right hint_sum_j]
        rw [covariance_fun_sum_left (fun l ↦ (hm_l l).const_mul _)
          (memLp_finsetSum _ fun r _ ↦ (hm_l r).const_mul _)]
        simp_rw [covariance_fun_sum_right (fun r ↦ (hm_l r).const_mul _) ((hm_l _).const_mul _),
          covariance_const_mul_left, covariance_const_mul_right]
        have hce_lr (l r : Fin k) :=
          covariance_eval_multivariateGaussian
            (μ := WithLp.toLp 2 (P.postFactorMean f sNorm lam))
            (P.posSemidef_postFactorCov lam) l r
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hce_val : cov[fun fVec : EuclideanSpace ℝ (Fin k) ↦ fVec.ofLp l,
            fun fVec : EuclideanSpace ℝ (Fin k) ↦ fVec.ofLp r; μ] =
            P.postFactorCov lam l r := by
          dsimp only [μ]; rw [postFactorLaw_def]
          exact hce_lr l r
        rw [hce_val]; ring
      dsimp only [Pi.mul_apply] at hce
      rw [hcov_prod, hei, hej] at hce
      have hμu : μ.real Set.univ = 1 := by simp
      rw [integral_add h1 h2, integral_const, hμu, smul_eq_mul, one_mul,
        postReturnCov_def, Matrix.add_apply]
      linarith
    have hsplit : (∫ fVec : EuclideanSpace ℝ (Fin k),
        (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2) ∂μ) =
        u ⬝ᵥ (P.postReturnCov lam *ᵥ u) + (u ⬝ᵥ P.postReturnMean f sNorm lam) ^ 2 := by
      have h1 : (∫ fVec : EuclideanSpace ℝ (Fin k),
          (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2) ∂μ) =
          ∑ i : Fin n, ∑ j : Fin n, (u i * u j) *
            ∫ fVec : EuclideanSpace ℝ (Fin k),
              (P.sigmaEps i j +
                (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) ∂μ := by
        simp_rw [hquad_eps]
        rw [integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ (hint_entry i j).const_mul (u i * u j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ (hint_entry i j).const_mul (u i * u j)]
        refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      rw [h1]
      simp_rw [hcov_sub]
      simp only [dotProduct, Matrix.mulVec, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    linarith [sq_nonneg (u ⬝ᵥ P.postReturnMean f sNorm lam)]
  exact ⟨hw1, hm1, hM2_pd⟩

private lemma continuous_dpPostVal_sNorm [HasPosDefPostReturnCov P] (t : Fin T)
    (Λ : ℝ) (lam f : Fin k → ℝ) :
    Continuous (fun sNorm : Fin k → ℝ ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f sNorm) := by
  have hih := P.dpValueCoeff_properties (t.1 + 1)
  have hPostCont := P.continuous_dpPostVal t (P.dpUpperBound_pos (t.1 + 1)).le hih.1
    (fun Λ' f' _ ↦ ⟨(hih.2.1 Λ' f').le, hih.2.2 Λ' f'⟩) (fun Λ' f' _ ↦ hih.2.1 Λ' f')
  have hEq : (fun sNorm : Fin k → ℝ ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f sNorm) =
      (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) q.1.1.1 q.1.2 q.1.1.2 q.2) ∘
        (fun sNorm ↦ (((Λ, f), lam), sNorm)) := rfl
  rw [hEq]
  exact hPostCont.comp (continuous_const.prodMk continuous_id)

private lemma dpPostVal_bounds_opt [HasPosDefPostReturnCov P] (t : Fin T)
    (Λ : ℝ) (lam f sNorm : Fin k → ℝ) :
    0 < P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f sNorm ∧
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f sNorm ≤
        P.q t + P.a t ^ 2 * P.dpUpperBound (t.1 + 1) := by
  have hih := P.dpValueCoeff_properties (t.1 + 1)
  exact P.dpPostVal_bounds t (P.dpUpperBound_pos (t.1 + 1)).le hih.1
    (fun Λ' f' _ ↦ ⟨(hih.2.1 Λ' f').le, hih.2.2 Λ' f'⟩) (fun Λ' f' _ ↦ hih.2.1 Λ' f')
    Λ lam f sNorm

private lemma integrable_dpPostVal_signalLaw [HasPosDefPostReturnCov P] (t : Fin T)
    (Λ : ℝ) (lam f : Fin k → ℝ) :
    Integrable (fun sVec : EuclideanSpace ℝ (Fin k) ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f sVec.ofLp) (P.signalLaw lam f) := by
  refine (integrable_const (P.q t + P.a t ^ 2 * P.dpUpperBound (t.1 + 1))).mono'
    ((P.continuous_dpPostVal_sNorm t Λ lam f).comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun sVec ↦ ?_)
  have hb := P.dpPostVal_bounds_opt t Λ lam f sVec.ofLp
  rw [Real.norm_of_nonneg hb.1.le]; exact hb.2

private lemma dpPreVal_strict_lt_of_bound [HasPosDefPostReturnCov P] (t : Fin T)
    {B : ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (lam f : Fin k → ℝ)
    (hle : ∀ sNorm, P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f sNorm ≤ B)
    (hlt : ∃ z : EuclideanSpace ℝ (Fin k),
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f
        (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
          CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp) < B) :
    P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f lam < B := by
  have hg_cont := P.continuous_dpPostVal_sNorm t Λ lam f
  let Ψ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦
    B - P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f
      (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
        CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp)
  have hΨ_cont : Continuous Ψ := continuous_const.sub (hg_cont.comp
    (continuous_const.add ((continuous_const.matrix_mulVec continuous_id).comp (by fun_prop))))
  have hΨ_nn : ∀ z, 0 ≤ Ψ z := fun z ↦ sub_nonneg.mpr (hle _)
  have hΨ_int : Integrable Ψ (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    refine (integrable_const B).mono' hΨ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hpos_v := (P.dpPostVal_bounds_opt t Λ lam f
      (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
        CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp)).1
    rw [Real.norm_of_nonneg (hΨ_nn z)]
    dsimp only [Ψ]; linarith
  obtain ⟨z₀, hz₀⟩ := hlt
  have hΨ_nz : Ψ z₀ ≠ 0 := (sub_pos.mpr hz₀).ne'
  let : Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    stdGaussian_isOpenPosMeasure k
  have hpos_int := integral_pos_of_integrable_nonneg_ne_zero hΨ_cont hΨ_int hΨ_nn hΨ_nz
  rw [dpPreVal_def, max_eq_right hΛ, P.signalLaw_integral_eq_stdGaussian hg_cont lam f]
  have hint_g : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f
        (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
          CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp))
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    have h1 := (integrable_const B).sub hΨ_int
    exact h1.congr (Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.sub_apply, Ψ]; ring)
  have hsub_eq : ∫ z : EuclideanSpace ℝ (Fin k), Ψ z
      ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) =
      B - ∫ z : EuclideanSpace ℝ (Fin k),
        P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f
          (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
            CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    rw [show Ψ = fun z ↦ B - P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λ lam f
        (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
          CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp) from rfl,
      integral_sub (integrable_const B) hint_g, integral_const]
    have hμu : (stdGaussian (EuclideanSpace ℝ (Fin k))).real Set.univ = 1 := by simp
    rw [hμu, smul_eq_mul, one_mul]
  linarith

private lemma dpValueCoeff_le_cumRiskFreeReturn_sq_aux [HasPosDefPostReturnCov P]
    (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1) :
    ∀ k_rem : ℕ, ∀ t ≤ T, T - t = k_rem →
      ∀ Λ f, P.dpValueCoeff t Λ f ≤ P.cumRiskFreeReturn t ^ 2 := by
  intro k_rem
  induction k_rem with
  | zero =>
    intro t ht hsub Λ f
    have htT : t = T := by omega
    subst htT
    rw [P.dpValueCoeff_T, hqT, P.cumRiskFreeReturn_T, one_pow]
  | succ k_rem ih =>
    intro t ht hsub Λ f
    have hlt : t < T := by omega
    let tf : Fin T := ⟨t, hlt⟩
    have hΛ : 0 ≤ max 0 Λ := le_max_left 0 Λ
    have hpost_le (sNorm : Fin k → ℝ) :
        P.dpPostVal tf (P.dpValueCoeff (t + 1)) (max 0 Λ) 0 f sNorm ≤
          P.cumRiskFreeReturn t ^ 2 := by
      have hmax : max 0 (max 0 Λ - ∑ j : Fin k, (0 : Fin k → ℝ) j) = max 0 Λ := by simp [hΛ]
      have hGainPD := P.posDef_dpGainMatrix_val tf 0 f sNorm hΛ
      have hquad_nn : 0 ≤ P.dpCrossVec tf (P.dpValueCoeff (t + 1)) 0 f sNorm (max 0 Λ) ⬝ᵥ
          ((P.dpGainMatrix tf (P.dpValueCoeff (t + 1)) 0 f sNorm (max 0 Λ))⁻¹ *ᵥ
            P.dpCrossVec tf (P.dpValueCoeff (t + 1)) 0 f sNorm (max 0 Λ)) := by
        simpa only [star_trivial] using hGainPD.inv.posSemidef.dotProduct_mulVec_nonneg _
      have hint0 := (P.dpMoment_integrable_of_bound (P.dpUpperBound_pos (t + 1)).le
        (P.dpValueCoeff_properties (t + 1)).1
        (fun Λ' f' _ ↦ ⟨((P.dpValueCoeff_properties (t + 1)).2.1 Λ' f').le,
          (P.dpValueCoeff_properties (t + 1)).2.2 Λ' f'⟩)
        0 f sNorm hΛ).1
      have hm0_le : P.dpWeightExpectation (P.dpValueCoeff (t + 1)) 0 f sNorm (max 0 Λ) ≤
          P.cumRiskFreeReturn (t + 1) ^ 2 := by
        rw [dpWeightExpectation_def]
        calc ∫ fVec : EuclideanSpace ℝ (Fin k),
                P.dpValueCoeff (t + 1) (max 0 Λ) fVec.ofLp ∂(P.postFactorLaw 0 f sNorm)
            ≤ ∫ _ : EuclideanSpace ℝ (Fin k),
                P.cumRiskFreeReturn (t + 1) ^ 2 ∂(P.postFactorLaw 0 f sNorm) :=
              integral_mono hint0 (integrable_const _) fun fVec ↦
                ih (t + 1) hlt (by omega) (max 0 Λ) fVec.ofLp
          _ = P.cumRiskFreeReturn (t + 1) ^ 2 := by simp
      have hq0 : P.q tf = 0 := congrFun hq tf
      have ha_tf : P.a ⟨t, hlt⟩ = P.a tf := rfl
      rw [P.cumRiskFreeReturn_eq_mul_succ hlt, mul_pow, ha_tf]
      simp only [dpPostVal_def, dpStateCoeff_def, hq0, zero_add, hmax]
      nlinarith [sq_nonneg (P.a tf)]
    have hpre_le : P.dpPreVal tf (P.dpValueCoeff (t + 1)) (max 0 Λ) f 0 ≤
        P.cumRiskFreeReturn t ^ 2 := by
      have hint_sig := P.integrable_dpPostVal_signalLaw tf (max 0 Λ) 0 f
      rw [dpPreVal_def, max_eq_right hΛ]
      calc ∫ sVec : EuclideanSpace ℝ (Fin k),
              P.dpPostVal tf (P.dpValueCoeff (t + 1)) (max 0 Λ) 0 f sVec.ofLp
              ∂(P.signalLaw 0 f)
          ≤ ∫ _ : EuclideanSpace ℝ (Fin k),
              P.cumRiskFreeReturn t ^ 2 ∂(P.signalLaw 0 f) :=
            integral_mono hint_sig (integrable_const _) fun sVec ↦ hpost_le sVec.ofLp
        _ = P.cumRiskFreeReturn t ^ 2 := by simp
    have heq_opt : P.dpValueCoeff t Λ f =
        P.dpPreVal tf (P.dpValueCoeff (t + 1)) (max 0 Λ) f
          (P.dpOptAttnAlloc tf (max 0 Λ) f) := by
      rw [P.dpValueCoeff_succ hlt, dpStageVal_def]; rfl
    rw [heq_opt]
    exact le_trans (P.dpOptAttnAlloc_isMin tf hΛ f (zero_mem_attentionSimplex hΛ)) hpre_le

/-- Unconditional upper bound $h_t(\Lambda, \bm{f}) \le \rho_t^2$ for the mean-variance
auxiliary problem ($q_t = 0$, $q_T = 1$), valid for all `t : ℕ`, `Λ : ℝ`, and `f`. -/
theorem dpValueCoeff_le_cumRiskFreeReturn_sq [HasPosDefPostReturnCov P]
    (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1) (t : ℕ) (Λ : ℝ) (f : Fin k → ℝ) :
    P.dpValueCoeff t Λ f ≤ P.cumRiskFreeReturn t ^ 2 := by
  by_cases ht : t ≤ T
  · exact P.dpValueCoeff_le_cumRiskFreeReturn_sq_aux hq hqT (T - t) t ht rfl Λ f
  · have hge : T ≤ t := (not_le.mp ht).le
    rw [P.dpValueCoeff_of_ge hge, hqT, P.cumRiskFreeReturn_of_ge hge, one_pow]

/-- Under Assumption 3.1 and pointwise non-degeneracy of $E_{t+}[\bm{b}_{t+1}] \neq \bm{0}$,
the dynamic programming value coefficient satisfies $h_t(\Lambda, \bm{f}) < \rho_t^2$ for every
period `t < T` and every $\Lambda \ge 0$. -/
theorem dpValueCoeff_lt_cumRiskFreeReturn_sq [HasPosDefPostReturnCov P]
    (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNonzero : ∀ Λ f, 0 ≤ Λ →
      ∃ lam ∈ attentionSimplex k Λ, ∃ sNorm, P.postReturnMean f sNorm lam ≠ 0) :
    ∀ k_rem : ℕ, ∀ t < T, T - t = k_rem →
      ∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, P.dpValueCoeff t Λ f < P.cumRiskFreeReturn t ^ 2 := by
  intro k_rem
  induction k_rem with
  | zero => intro t ht hsub; omega
  | succ k_rem ih =>
    intro t ht hsub Λ hΛ f
    let tf : Fin T := ⟨t, ht⟩
    by_cases hlast : t + 1 = T
    · have hhT : P.dpValueCoeff (t + 1) = fun _ _ ↦ (1 : ℝ) := by
        ext Λ' f'; rw [hlast, P.dpValueCoeff_T, hqT]
      obtain ⟨lam0, hlam0, sNorm0, hs0_ne⟩ := hNonzero Λ f hΛ
      have hpost_le (sNorm : Fin k → ℝ) :
          P.dpPostVal tf (P.dpValueCoeff (t + 1)) Λ lam0 f sNorm ≤ P.a tf ^ 2 := by
        have hΛNext : 0 ≤ Λ - ∑ j, lam0 j := sub_nonneg.mpr hlam0.2
        have hGainPD := P.posDef_dpGainMatrix_val tf lam0 f sNorm hΛNext
        have hquad_nn : 0 ≤ P.dpCrossVec tf (P.dpValueCoeff (t + 1)) lam0 f sNorm
            (max 0 (Λ - ∑ j, lam0 j)) ⬝ᵥ
            ((P.dpGainMatrix tf (P.dpValueCoeff (t + 1)) lam0 f sNorm
              (max 0 (Λ - ∑ j, lam0 j)))⁻¹ *ᵥ
              P.dpCrossVec tf (P.dpValueCoeff (t + 1)) lam0 f sNorm
                (max 0 (Λ - ∑ j, lam0 j))) := by
          simpa only [star_trivial, max_eq_right hΛNext] using
            hGainPD.inv.posSemidef.dotProduct_mulVec_nonneg _
        have hm0 : P.dpWeightExpectation (P.dpValueCoeff (t + 1)) lam0 f sNorm
            (max 0 (Λ - ∑ j, lam0 j)) = 1 := by
          rw [hhT]; exact (P.dpMoment_one_eq lam0 f sNorm _).1
        have hq0 : P.q tf = 0 := congrFun hq tf
        simp only [dpPostVal_def, dpStateCoeff_def, hq0, zero_add, hm0, mul_one]
        linarith
      have hpost_lt :
          P.dpPostVal tf (P.dpValueCoeff (t + 1)) Λ lam0 f sNorm0 < P.a tf ^ 2 := by
        have hΛNext : 0 ≤ Λ - ∑ j, lam0 j := sub_nonneg.mpr hlam0.2
        have hGainPD := P.posDef_dpGainMatrix_val tf lam0 f sNorm0 hΛNext
        have hm0 : P.dpWeightExpectation (P.dpValueCoeff (t + 1)) lam0 f sNorm0
            (max 0 (Λ - ∑ j, lam0 j)) = 1 := by
          rw [hhT]; exact (P.dpMoment_one_eq lam0 f sNorm0 _).1
        have hm1 : P.dpCrossVec tf (P.dpValueCoeff (t + 1)) lam0 f sNorm0
            (max 0 (Λ - ∑ j, lam0 j)) = P.a tf • P.postReturnMean f sNorm0 lam0 := by
          have hp0 : P.p tf = 0 := congrFun hp tf
          simp only [dpCrossVec_def, hp0, zero_add, hhT, (P.dpMoment_one_eq lam0 f sNorm0 _).2.1]
        have hvec_ne : P.dpCrossVec tf (P.dpValueCoeff (t + 1)) lam0 f sNorm0
            (max 0 (Λ - ∑ j, lam0 j)) ≠ 0 := by
          rw [hm1]; exact smul_ne_zero (P.a_pos tf).ne' hs0_ne
        have hquad_pos : 0 < P.dpCrossVec tf (P.dpValueCoeff (t + 1)) lam0 f sNorm0
            (max 0 (Λ - ∑ j, lam0 j)) ⬝ᵥ
            ((P.dpGainMatrix tf (P.dpValueCoeff (t + 1)) lam0 f sNorm0
              (max 0 (Λ - ∑ j, lam0 j)))⁻¹ *ᵥ
              P.dpCrossVec tf (P.dpValueCoeff (t + 1)) lam0 f sNorm0
                (max 0 (Λ - ∑ j, lam0 j))) := by
          simpa only [star_trivial, max_eq_right hΛNext] using
            hGainPD.inv.dotProduct_mulVec_pos hvec_ne
        have hq0 : P.q tf = 0 := congrFun hq tf
        simp only [dpPostVal_def, dpStateCoeff_def, hq0, zero_add, hm0, mul_one]
        linarith
      have hdet_ne : (CFC.sqrt (P.signalInnovCov lam0)).det ≠ 0 := by
        have hsq : CFC.sqrt (P.signalInnovCov lam0) * CFC.sqrt (P.signalInnovCov lam0) =
            P.signalInnovCov lam0 :=
          CFC.sqrt_mul_sqrt_self (P.signalInnovCov lam0)
            (P.posDef_signalInnovCov lam0).posSemidef.nonneg
        have hdet_sq : (CFC.sqrt (P.signalInnovCov lam0)).det *
            (CFC.sqrt (P.signalInnovCov lam0)).det = (P.signalInnovCov lam0).det := by
          rw [← Matrix.det_mul, hsq]
        exact left_ne_zero_of_mul (hdet_sq.symm ▸ (P.posDef_signalInnovCov lam0).det_pos.ne')
      let z₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2
        ((CFC.sqrt (P.signalInnovCov lam0))⁻¹ *ᵥ
          (sNorm0 - signalObsMat P.theta lam0 *ᵥ P.priorFactorMean f))
      have hz₀_eq : signalObsMat P.theta lam0 *ᵥ P.priorFactorMean f +
          CFC.sqrt (P.signalInnovCov lam0) *ᵥ z₀.ofLp = sNorm0 := by
        change signalObsMat P.theta lam0 *ᵥ P.priorFactorMean f +
          CFC.sqrt (P.signalInnovCov lam0) *ᵥ
            ((CFC.sqrt (P.signalInnovCov lam0))⁻¹ *ᵥ
              (sNorm0 - signalObsMat P.theta lam0 *ᵥ P.priorFactorMean f)) = sNorm0
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne), one_mulVec]
        abel
      have hpre_lt := P.dpPreVal_strict_lt_of_bound tf hΛ lam0 f hpost_le ⟨z₀, by rwa [hz₀_eq]⟩
      have hrho : P.cumRiskFreeReturn t = P.a tf := by
        rw [P.cumRiskFreeReturn_eq_mul_succ ht, hlast, P.cumRiskFreeReturn_T, mul_one]
      rw [hrho, P.dpValueCoeff_eq_dpPreVal_opt tf hΛ f]
      exact lt_of_le_of_lt (P.dpOptAttnAlloc_isMin tf hΛ f hlam0) hpre_lt
    · have ht1 : t + 1 < T := by omega
      have hih_lt : ∀ Λ' f', 0 ≤ Λ' →
          P.dpValueCoeff (t + 1) Λ' f' < P.cumRiskFreeReturn (t + 1) ^ 2 :=
        fun Λ' f' hΛ' ↦ ih (t + 1) ht1 (by omega) hΛ' f'
      have hpost_lt (sNorm : Fin k → ℝ) :
          P.dpPostVal tf (P.dpValueCoeff (t + 1)) Λ 0 f sNorm < P.cumRiskFreeReturn t ^ 2 := by
        have hGainPD := P.posDef_dpGainMatrix_val tf 0 f sNorm hΛ
        have hmax : max 0 (Λ - ∑ j : Fin k, (0 : Fin k → ℝ) j) = Λ := by simp [max_eq_right hΛ]
        have hquad_nn : 0 ≤ P.dpCrossVec tf (P.dpValueCoeff (t + 1)) 0 f sNorm Λ ⬝ᵥ
            ((P.dpGainMatrix tf (P.dpValueCoeff (t + 1)) 0 f sNorm Λ)⁻¹ *ᵥ
              P.dpCrossVec tf (P.dpValueCoeff (t + 1)) 0 f sNorm Λ) := by
          simpa only [star_trivial] using hGainPD.inv.posSemidef.dotProduct_mulVec_nonneg _
        have hm0_lt : P.dpWeightExpectation (P.dpValueCoeff (t + 1)) 0 f sNorm Λ <
            P.cumRiskFreeReturn (t + 1) ^ 2 := by
          have hih := P.dpValueCoeff_properties (t + 1)
          let : Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
            stdGaussian_isOpenPosMeasure k
          let Ψ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦
            P.cumRiskFreeReturn (t + 1) ^ 2 -
              P.dpValueCoeff (t + 1) Λ
                (P.postFactorMean f sNorm 0 + CFC.sqrt (P.postFactorCov 0) *ᵥ z.ofLp)
          have hΨ_cont : Continuous Ψ := continuous_const.sub
            ((hih.1.comp (continuous_const.prodMk continuous_id)).comp
              (continuous_const.add ((continuous_const.matrix_mulVec continuous_id).comp
                (by fun_prop))))
          have hΨ_int : Integrable Ψ (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
            refine (integrable_const (P.cumRiskFreeReturn (t + 1) ^ 2)).mono'
              hΨ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
            have hp0 := hih_lt Λ (P.postFactorMean f sNorm 0 +
              CFC.sqrt (P.postFactorCov 0) *ᵥ z.ofLp) hΛ
            have hp1 := hih.2.1 Λ (P.postFactorMean f sNorm 0 +
              CFC.sqrt (P.postFactorCov 0) *ᵥ z.ofLp)
            rw [Real.norm_of_nonneg (by dsimp only [Ψ]; linarith)]
            dsimp only [Ψ]; linarith
          have hstd_pos := integral_pos_of_integrable_nonneg_ne_zero
            (x := (0 : EuclideanSpace ℝ (Fin k))) hΨ_cont hΨ_int
            (fun z ↦ (sub_pos.mpr (hih_lt Λ _ hΛ)).le)
            (sub_pos.mpr (hih_lt Λ _ hΛ)).ne'
          have hg_c : Continuous (fun v : Fin k → ℝ ↦ P.dpValueCoeff (t + 1) Λ v) :=
            hih.1.comp (continuous_const.prodMk continuous_id)
          have hint_g : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦
              P.dpValueCoeff (t + 1) Λ
                (P.postFactorMean f sNorm 0 + CFC.sqrt (P.postFactorCov 0) *ᵥ z.ofLp))
              (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
            refine (integrable_const (P.dpUpperBound (t + 1))).mono'
              (hg_c.comp (continuous_const.add
                ((continuous_const.matrix_mulVec continuous_id).comp
                  (by fun_prop)))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun z ↦ ?_)
            rw [Real.norm_of_nonneg (hih.2.1 Λ _).le]; exact hih.2.2 Λ _
          have hsub_eq : ∫ z : EuclideanSpace ℝ (Fin k), Ψ z
              ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) =
              P.cumRiskFreeReturn (t + 1) ^ 2 -
                P.dpWeightExpectation (P.dpValueCoeff (t + 1)) 0 f sNorm Λ := by
            rw [show Ψ = fun z ↦ P.cumRiskFreeReturn (t + 1) ^ 2 - P.dpValueCoeff (t + 1) Λ
                (P.postFactorMean f sNorm 0 + CFC.sqrt (P.postFactorCov 0) *ᵥ z.ofLp) from rfl,
              integral_sub (integrable_const _) hint_g, integral_const]
            have hμu : (stdGaussian (EuclideanSpace ℝ (Fin k))).real Set.univ = 1 := by simp
            rw [hμu, smul_eq_mul, one_mul, dpWeightExpectation_def,
              P.postFactorLaw_integral_eq_stdGaussian hg_c 0 f sNorm]
          linarith
        have hq0 : P.q tf = 0 := congrFun hq tf
        have ha_pos2 : 0 < P.a tf ^ 2 := sq_pos_iff.mpr (P.a_pos tf).ne'
        have ha_tf : P.a ⟨t, ht⟩ = P.a tf := rfl
        rw [P.cumRiskFreeReturn_eq_mul_succ ht, mul_pow, ha_tf]
        simp only [dpPostVal_def, dpStateCoeff_def, hq0, zero_add, hmax]
        nlinarith
      have hpre_lt := P.dpPreVal_strict_lt_of_bound tf hΛ 0 f
        (fun sNorm ↦ (hpost_lt sNorm).le) ⟨0, hpost_lt _⟩
      rw [P.dpValueCoeff_eq_dpPreVal_opt tf hΛ f]
      exact lt_of_le_of_lt (P.dpOptAttnAlloc_isMin tf hΛ f (zero_mem_attentionSimplex hΛ)) hpre_lt

end AttentionLQProblem

namespace GaussianShockSpace

open AttentionLQProblem

variable {n k T : ℕ} {P : AttentionLQProblem n k T} (S : GaussianShockSpace P)

/-- Period-$(T-1)+$ conditional expected excess return vector $E_{(T-1)+}[\bm{b}_T]$ along the
optimal attention policy `P.dpOptAttnPolicy` (Theorem 4.1). -/
noncomputable def terminalPostReturnMean [HasPosDefPostReturnCov P] (hT : 0 < T)
    (ω : S.Ω) : Fin n → ℝ :=
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩
  P.postReturnMean (S.factor ω (T - 1))
    (S.periodSignal P.dpOptAttnPolicy tLast ω)
    (S.chosenAttn P.dpOptAttnPolicy tLast ω)

/-- Definitional unfolding of `terminalPostReturnMean`. -/
lemma terminalPostReturnMean_def [HasPosDefPostReturnCov P] (hT : 0 < T) (ω : S.Ω) :
    S.terminalPostReturnMean hT ω =
      let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩
      P.postReturnMean (S.factor ω (T - 1))
        (S.periodSignal P.dpOptAttnPolicy tLast ω)
        (S.chosenAttn P.dpOptAttnPolicy tLast ω) := by
  rfl

private lemma measurable_dpPostVal_opt [HasPosDefPostReturnCov P] (t : Fin T) :
    Measurable (fun ω ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1))
        (S.remBudget P.dpOptAttnPolicy ω t.1)
        (S.chosenAttn P.dpOptAttnPolicy t ω)
        (S.factor ω t.1)
        (S.periodSignal P.dpOptAttnPolicy t ω)) := by
  have hCont := P.continuous_dpPostVal t (P.dpUpperBound_pos (t.1 + 1)).le
    (P.dpValueCoeff_properties (t.1 + 1)).1
    (fun Λ' f' _ ↦ ⟨((P.dpValueCoeff_properties (t.1 + 1)).2.1 Λ' f').le,
      (P.dpValueCoeff_properties (t.1 + 1)).2.2 Λ' f'⟩)
    (fun Λ' f' _ ↦ (P.dpValueCoeff_properties (t.1 + 1)).2.1 Λ' f')
  have hΛ : Measurable (fun ω ↦ S.remBudget P.dpOptAttnPolicy ω t.1) :=
    (S.measurable_remBudget P.dpOptAttnPolicy t.1).mono (S.shockSigmaBefore_le t.1) le_rfl
  let argMap : S.Ω → ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) := fun ω ↦
    (((S.remBudget P.dpOptAttnPolicy ω t.1, S.factor ω t.1),
      S.chosenAttn P.dpOptAttnPolicy t ω), S.periodSignal P.dpOptAttnPolicy t ω)
  have hArg : Measurable argMap :=
    ((hΛ.prodMk (S.measurable_factor_ambient t.1)).prodMk
      (S.measurable_chosenAttn_ambient P.dpOptAttnPolicy t)).prodMk
        (S.measurable_periodSignal P.dpOptAttnPolicy t)
  have hEq : (fun ω ↦ P.dpPostVal t (P.dpValueCoeff (t.1 + 1))
      (S.remBudget P.dpOptAttnPolicy ω t.1)
      (S.chosenAttn P.dpOptAttnPolicy t ω)
      (S.factor ω t.1)
      (S.periodSignal P.dpOptAttnPolicy t ω)) =
      (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) q.1.1.1 q.1.2 q.1.1.2 q.2) ∘ argMap := rfl
  rw [hEq]
  exact hCont.measurable.comp hArg

private lemma integrable_dpPostVal_opt [HasPosDefPostReturnCov P] (t : Fin T) :
    Integrable (fun ω ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1))
        (S.remBudget P.dpOptAttnPolicy ω t.1) (S.chosenAttn P.dpOptAttnPolicy t ω)
        (S.factor ω t.1) (S.periodSignal P.dpOptAttnPolicy t ω)) S.prob := by
  refine (integrable_const (P.q t + P.a t ^ 2 * P.dpUpperBound (t.1 + 1))).mono'
    (S.measurable_dpPostVal_opt t).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hb := P.dpPostVal_bounds_opt t (S.remBudget P.dpOptAttnPolicy ω t.1)
    (S.chosenAttn P.dpOptAttnPolicy t ω) (S.factor ω t.1)
    (S.periodSignal P.dpOptAttnPolicy t ω)
  rw [Real.norm_of_nonneg hb.1.le]; exact hb.2

private lemma integral_dpValueCoeff_eq_dpPostVal [HasPosDefPostReturnCov P] (t : Fin T) :
    (∫ ω : S.Ω,
        P.dpValueCoeff t.1 (S.remBudget P.dpOptAttnPolicy ω t.1) (S.factor ω t.1) ∂S.prob) =
      ∫ ω : S.Ω,
        P.dpPostVal t (P.dpValueCoeff (t.1 + 1))
          (S.remBudget P.dpOptAttnPolicy ω t.1)
          (S.chosenAttn P.dpOptAttnPolicy t ω)
          (S.factor ω t.1)
          (S.periodSignal P.dpOptAttnPolicy t ω) ∂S.prob := by
  let π := P.dpOptAttnPolicy
  have hΛ : Measurable (fun ω ↦ S.remBudget π ω t.1) :=
    (S.measurable_remBudget π t.1).mono (S.shockSigmaBefore_le t.1) le_rfl
  have hf : Measurable (fun ω ↦ S.factor ω t.1) := S.measurable_factor_ambient t.1
  have hLHS_int : Integrable (fun ω ↦ P.dpValueCoeff t.1 (S.remBudget π ω t.1) (S.factor ω t.1))
      S.prob := by
    refine (integrable_const (P.dpUpperBound t.1)).mono'
      ((P.continuous_dpValueCoeff t.1).measurable.comp (hΛ.prodMk hf)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (P.dpValueCoeff_pos t.1 _ _).le]
    exact P.dpValueCoeff_le t.1 _ _
  have hRHS_int := S.integrable_dpPostVal_opt t
  have hPostCont := P.continuous_dpPostVal t (P.dpUpperBound_pos (t.1 + 1)).le
    (P.dpValueCoeff_properties (t.1 + 1)).1
    (fun Λ' f' _ ↦ ⟨((P.dpValueCoeff_properties (t.1 + 1)).2.1 Λ' f').le,
      (P.dpValueCoeff_properties (t.1 + 1)).2.2 Λ' f'⟩)
    (fun Λ' f' _ ↦ (P.dpValueCoeff_properties (t.1 + 1)).2.1 Λ' f')
  let g : ℝ → ℝ → (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → (Fin n → ℝ) → ENNReal :=
    fun _ Λt ft sNorm _ _ ↦
      ENNReal.ofReal (P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt (P.dpOptAttnAlloc t Λt ft)
        ft sNorm)
  have hg_meas : Measurable (fun z : (((ℝ × ℝ) × (Fin k → ℝ)) ×
      ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) ↦
      g z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2.1 z.1.2.2 z.2) := by
    let pΛ : (((ℝ × ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) → ℝ :=
      fun z ↦ z.1.1.1.2
    let pf : (((ℝ × ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) →
        Fin k → ℝ := fun z ↦ z.1.1.2
    let ps : (((ℝ × ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) →
        Fin k → ℝ := fun z ↦ z.1.2.1
    have hpΛ : Measurable pΛ :=
      measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
    have hpf : Measurable pf := measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hps : Measurable ps := measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hlam : Measurable (fun z ↦ P.dpOptAttnAlloc t (pΛ z) (pf z)) :=
      (P.measurable_dpOptAttnAlloc t).comp (hpΛ.prodMk hpf)
    let argMap : (((ℝ × ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) →
        ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) := fun z ↦
      (((pΛ z, pf z), P.dpOptAttnAlloc t (pΛ z) (pf z)), ps z)
    have hArg : Measurable argMap := ((hpΛ.prodMk hpf).prodMk hlam).prodMk hps
    have hEq : (fun z : (((ℝ × ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) ↦
        g z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2.1 z.1.2.2 z.2) =
        (ENNReal.ofReal ∘ fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
          P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) q.1.1.1 q.1.2 q.1.1.2 q.2) ∘ argMap := rfl
    rw [hEq]
    exact (ENNReal.continuous_ofReal.measurable.comp hPostCont.measurable).comp hArg
  have hdis := S.lintegral_periodStep_disintegrate P.dpOptPolicy t hg_meas
  have hdp_attn : P.dpOptPolicy.attn = π := by rw [dpOptPolicy_def]
  have hπ_alloc : π.alloc t = P.dpOptAttnAlloc t := by
    dsimp only [π]; rw [dpOptAttnPolicy_def]
  have hRHS_l : (∫⁻ ω : S.Ω, ENNReal.ofReal
      (P.dpPostVal t (P.dpValueCoeff (t.1 + 1))
        (S.remBudget π ω t.1) (S.chosenAttn π t ω) (S.factor ω t.1)
        (S.periodSignal π t ω)) ∂S.prob) =
      ∫⁻ ω : S.Ω, ENNReal.ofReal
        (P.dpValueCoeff t.1 (S.remBudget π ω t.1) (S.factor ω t.1)) ∂S.prob := by
    have hmatch : (∫⁻ ω : S.Ω, ENNReal.ofReal
        (P.dpPostVal t (P.dpValueCoeff (t.1 + 1))
          (S.remBudget π ω t.1) (S.chosenAttn π t ω) (S.factor ω t.1)
          (S.periodSignal π t ω)) ∂S.prob) =
        ∫⁻ ω : S.Ω, g (S.statePath P.dpOptPolicy ω t.1)
          (S.remBudget P.dpOptPolicy.attn ω t.1) (S.factor ω t.1)
          (S.periodSignal P.dpOptPolicy.attn t ω) (S.factor ω (t.1 + 1))
          (S.returnVec t ω) ∂S.prob := by
      refine lintegral_congr fun ω ↦ ?_
      simp only [g, hdp_attn, S.chosenAttn_def, hπ_alloc]
    rw [hmatch, hdis]
    refine lintegral_congr fun ω ↦ ?_
    simp only [g, hdp_attn, hπ_alloc]
    have hΛt : 0 ≤ S.remBudget π ω t.1 := S.remBudget_nonneg π ω t.1
    let Λt := S.remBudget π ω t.1
    let ft := S.factor ω t.1
    let lam := P.dpOptAttnAlloc t Λt ft
    have hinner (sVec : EuclideanSpace ℝ (Fin k)) :
        (∫⁻ _ : EuclideanSpace ℝ (Fin k), ∫⁻ _ : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sVec.ofLp)
            ∂(multivariateGaussian 0 P.sigmaEps)
          ∂(P.postFactorLaw lam ft sVec.ofLp)) =
          ENNReal.ofReal (P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sVec.ofLp) := by
      have h1 : (P.postFactorLaw lam ft sVec.ofLp) Set.univ = 1 := by
        rw [postFactorLaw_def]; exact measure_univ
      have h2 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps) Set.univ = 1 :=
        measure_univ
      simp_rw [lintegral_const, h2, mul_one]
      rw [h1, mul_one]
    dsimp only [Λt, ft, lam] at hinner
    simp_rw [hinner]
    have hint_s := P.integrable_dpPostVal_signalLaw t Λt lam ft
    have hnn_s : 0 ≤ᵐ[P.signalLaw lam ft] fun sVec : EuclideanSpace ℝ (Fin k) ↦
        P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sVec.ofLp :=
      Filter.Eventually.of_forall fun sVec ↦ (P.dpPostVal_bounds_opt t Λt lam ft sVec.ofLp).1.le
    dsimp only [Λt, ft, lam] at hint_s hnn_s
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s hnn_s, ← max_eq_right hΛt,
      ← dpPreVal_def, max_eq_right hΛt, ← P.dpValueCoeff_eq_dpPreVal_opt t hΛt ft]
  have hLHS_nn : 0 ≤ᵐ[S.prob] fun ω ↦
      P.dpValueCoeff t.1 (S.remBudget π ω t.1) (S.factor ω t.1) :=
    Filter.Eventually.of_forall fun ω ↦ (P.dpValueCoeff_pos t.1 _ _).le
  have hRHS_nn : 0 ≤ᵐ[S.prob] fun ω ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1))
        (S.remBudget π ω t.1) (S.chosenAttn π t ω) (S.factor ω t.1)
        (S.periodSignal π t ω) :=
    Filter.Eventually.of_forall fun ω ↦ (P.dpPostVal_bounds_opt t _ _ _ _).1.le
  rw [integral_eq_lintegral_of_nonneg_ae hLHS_nn hLHS_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hRHS_nn hRHS_int.aestronglyMeasurable, hRHS_l]

private lemma integral_dpValueCoeff_le_mul_succ [HasPosDefPostReturnCov P]
    (hq : P.q = fun _ ↦ 0) (t : Fin T) :
    (∫ ω : S.Ω,
        P.dpValueCoeff t.1 (S.remBudget P.dpOptAttnPolicy ω t.1) (S.factor ω t.1) ∂S.prob) ≤
      P.a t ^ 2 *
        ∫ ω : S.Ω,
          P.dpValueCoeff (t.1 + 1) (S.remBudget P.dpOptAttnPolicy ω (t.1 + 1))
            (S.factor ω (t.1 + 1)) ∂S.prob := by
  let π := P.dpOptAttnPolicy
  have hΛ : Measurable (fun ω ↦ S.remBudget π ω t.1) :=
    (S.measurable_remBudget π t.1).mono (S.shockSigmaBefore_le t.1) le_rfl
  have hf : Measurable (fun ω ↦ S.factor ω t.1) := S.measurable_factor_ambient t.1
  have hLHS_int : Integrable (fun ω ↦ P.dpValueCoeff t.1 (S.remBudget π ω t.1) (S.factor ω t.1))
      S.prob := by
    refine (integrable_const (P.dpUpperBound t.1)).mono'
      ((P.continuous_dpValueCoeff t.1).measurable.comp (hΛ.prodMk hf)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (P.dpValueCoeff_pos t.1 _ _).le]
    exact P.dpValueCoeff_le t.1 _ _
  have hΛ1 : Measurable (fun ω ↦ S.remBudget π ω (t.1 + 1)) :=
    (S.measurable_remBudget π (t.1 + 1)).mono (S.shockSigmaBefore_le (t.1 + 1)) le_rfl
  have hf1 : Measurable (fun ω ↦ S.factor ω (t.1 + 1)) := S.measurable_factor_ambient (t.1 + 1)
  have hRHS_meas : Measurable (fun ω ↦
      P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1)) (S.factor ω (t.1 + 1))) :=
    (P.continuous_dpValueCoeff (t.1 + 1)).measurable.comp (hΛ1.prodMk hf1)
  have hRHS_int : Integrable (fun ω ↦
      P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1)) (S.factor ω (t.1 + 1))) S.prob := by
    refine (integrable_const (P.dpUpperBound (t.1 + 1))).mono'
      hRHS_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (P.dpValueCoeff_pos (t.1 + 1) _ _).le]
    exact P.dpValueCoeff_le (t.1 + 1) _ _
  have ih := P.dpValueCoeff_properties (t.1 + 1)
  let g : ℝ → ℝ → (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → (Fin n → ℝ) → ENNReal :=
    fun _ Λt ft _ fNext _ ↦
      ENNReal.ofReal (P.a t ^ 2 *
        P.dpValueCoeff (t.1 + 1) (max 0 (Λt - ∑ j, P.dpOptAttnAlloc t Λt ft j)) fNext)
  have hg_meas : Measurable (fun z : (((ℝ × ℝ) × (Fin k → ℝ)) ×
      ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) ↦
      g z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2.1 z.1.2.2 z.2) := by
    let pΛ : (((ℝ × ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) → ℝ :=
      fun z ↦ z.1.1.1.2
    let pf : (((ℝ × ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) →
        Fin k → ℝ := fun z ↦ z.1.1.2
    let pfN : (((ℝ × ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) →
        Fin k → ℝ := fun z ↦ z.1.2.2
    have hpΛ : Measurable pΛ :=
      measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
    have hpf : Measurable pf := measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hpfN : Measurable pfN := measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hlam : Measurable (fun z ↦ P.dpOptAttnAlloc t (pΛ z) (pf z)) :=
      (P.measurable_dpOptAttnAlloc t).comp (hpΛ.prodMk hpf)
    have hΛN : Measurable (fun z ↦
        max (0 : ℝ) (pΛ z - ∑ j, (P.dpOptAttnAlloc t (pΛ z) (pf z)) j)) :=
      measurable_const.max (hpΛ.sub
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp hlam))
    exact ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      ((P.continuous_dpValueCoeff (t.1 + 1)).measurable.comp (hΛN.prodMk hpfN)))
  have hdis := S.lintegral_periodStep_disintegrate P.dpOptPolicy t hg_meas
  have hdp_attn : P.dpOptPolicy.attn = π := by rw [dpOptPolicy_def]
  have hπ_alloc : π.alloc t = P.dpOptAttnAlloc t := by
    dsimp only [π]; rw [dpOptAttnPolicy_def]
  have hMeas_enn : Measurable (fun ω : S.Ω ↦ ENNReal.ofReal
      (P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1)) (S.factor ω (t.1 + 1)))) :=
    ENNReal.continuous_ofReal.measurable.comp hRHS_meas
  have hRHS_l :
      (ENNReal.ofReal (P.a t ^ 2) *
        ∫⁻ ω : S.Ω, ENNReal.ofReal
          (P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1)) (S.factor ω (t.1 + 1)))
          ∂S.prob) =
      ∫⁻ ω : S.Ω, g (S.statePath P.dpOptPolicy ω t.1)
        (S.remBudget P.dpOptPolicy.attn ω t.1) (S.factor ω t.1)
        (S.periodSignal P.dpOptPolicy.attn t ω) (S.factor ω (t.1 + 1))
        (S.returnVec t ω) ∂S.prob := by
    rw [← lintegral_const_mul _ hMeas_enn]
    refine lintegral_congr fun ω ↦ ?_
    have hrem : S.remBudget π ω (t.1 + 1) =
        S.remBudget π ω t.1 - ∑ j, P.dpOptAttnAlloc t (S.remBudget π ω t.1) (S.factor ω t.1) j :=
      S.remBudget_succ π ω t.isLt
    have hnn_rem : 0 ≤ S.remBudget π ω (t.1 + 1) := S.remBudget_nonneg π ω (t.1 + 1)
    simp only [g, hdp_attn, ← hrem, max_eq_right hnn_rem,
      ENNReal.ofReal_mul (sq_nonneg (P.a t))]
  have hle_enn :
      (∫⁻ ω : S.Ω, ENNReal.ofReal
        (P.dpValueCoeff t.1 (S.remBudget π ω t.1) (S.factor ω t.1)) ∂S.prob) ≤
      ENNReal.ofReal (P.a t ^ 2) *
        ∫⁻ ω : S.Ω, ENNReal.ofReal
          (P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1)) (S.factor ω (t.1 + 1)))
          ∂S.prob := by
    rw [hRHS_l, hdis]
    refine lintegral_mono fun ω ↦ ?_
    simp only [g, hdp_attn, hπ_alloc]
    have hΛt : 0 ≤ S.remBudget π ω t.1 := S.remBudget_nonneg π ω t.1
    let Λt := S.remBudget π ω t.1
    let ft := S.factor ω t.1
    let lam := P.dpOptAttnAlloc t Λt ft
    let ΛNext := max 0 (Λt - ∑ j, lam j)
    have hΛNext : 0 ≤ ΛNext := le_max_left 0 _
    have hint_s := P.integrable_dpPostVal_signalLaw t Λt lam ft
    have hnn_s : 0 ≤ᵐ[P.signalLaw lam ft] fun sVec : EuclideanSpace ℝ (Fin k) ↦
        P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sVec.ofLp :=
      Filter.Eventually.of_forall fun sVec ↦ (P.dpPostVal_bounds_opt t Λt lam ft sVec.ofLp).1.le
    rw [P.dpValueCoeff_eq_dpPreVal_opt t hΛt ft, dpPreVal_def, max_eq_right hΛt,
      ofReal_integral_eq_lintegral_ofReal hint_s hnn_s]
    refine lintegral_mono fun sVec ↦ ?_
    have hinner :
        (∫⁻ fVec : EuclideanSpace ℝ (Fin k), ∫⁻ _ : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (P.a t ^ 2 * P.dpValueCoeff (t.1 + 1) ΛNext fVec.ofLp)
            ∂(multivariateGaussian 0 P.sigmaEps)
          ∂(P.postFactorLaw lam ft sVec.ofLp)) =
        ENNReal.ofReal (P.a t ^ 2 *
          P.dpWeightExpectation (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext) := by
      have hint_f : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          P.a t ^ 2 * P.dpValueCoeff (t.1 + 1) ΛNext fVec.ofLp)
          (P.postFactorLaw lam ft sVec.ofLp) :=
        ((P.dpMoment_integrable_of_bound (P.dpUpperBound_pos (t.1 + 1)).le ih.1
          (fun Λ' f' _ ↦ ⟨(ih.2.1 Λ' f').le, ih.2.2 Λ' f'⟩) lam ft sVec.ofLp
          hΛNext).1).const_mul _
      have hnn_f : 0 ≤ᵐ[P.postFactorLaw lam ft sVec.ofLp]
          fun fVec : EuclideanSpace ℝ (Fin k) ↦
            P.a t ^ 2 * P.dpValueCoeff (t.1 + 1) ΛNext fVec.ofLp :=
        Filter.Eventually.of_forall fun fVec ↦
          mul_nonneg (sq_nonneg _) (ih.2.1 ΛNext fVec.ofLp).le
      have hprob2 : IsProbabilityMeasure
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps) := inferInstance
      simp_rw [lintegral_const, measure_univ, mul_one]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_f hnn_f, integral_const_mul,
        dpWeightExpectation_def]
    rw [hinner]
    refine ENNReal.ofReal_le_ofReal ?_
    have hGainPD := P.posDef_dpGainMatrix_val t lam ft sVec.ofLp hΛNext
    have hquad_nn : 0 ≤ P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext ⬝ᵥ
        ((P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext)⁻¹ *ᵥ
          P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext) := by
      simpa only [star_trivial] using hGainPD.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hq0 : P.q t = 0 := congrFun hq t
    simp only [dpPostVal_def, dpStateCoeff_def, hq0, zero_add]
    change P.a t ^ 2 * P.dpWeightExpectation (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext -
        P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext ⬝ᵥ
          ((P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext)⁻¹ *ᵥ
            P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext) ≤
      P.a t ^ 2 * P.dpWeightExpectation (P.dpValueCoeff (t.1 + 1)) lam ft sVec.ofLp ΛNext
    linarith
  have hLHS_nn : 0 ≤ᵐ[S.prob] fun ω ↦
      P.dpValueCoeff t.1 (S.remBudget π ω t.1) (S.factor ω t.1) :=
    Filter.Eventually.of_forall fun ω ↦ (P.dpValueCoeff_pos t.1 _ _).le
  have hRHS_nn : 0 ≤ᵐ[S.prob] fun ω ↦
      P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1)) (S.factor ω (t.1 + 1)) :=
    Filter.Eventually.of_forall fun ω ↦ (P.dpValueCoeff_pos (t.1 + 1) _ _).le
  rw [integral_eq_lintegral_of_nonneg_ae hLHS_nn hLHS_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hRHS_nn hRHS_int.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (sq_nonneg (P.a t)), ← ENNReal.toReal_mul]
  have hfin_rhs : (∫⁻ ω : S.Ω, ENNReal.ofReal
      (P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1)) (S.factor ω (t.1 + 1))) ∂S.prob) <
      ⊤ := by
    rw [show (fun ω : S.Ω ↦ ENNReal.ofReal
        (P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1)) (S.factor ω (t.1 + 1)))) =
        fun ω ↦ ‖P.dpValueCoeff (t.1 + 1) (S.remBudget π ω (t.1 + 1))
          (S.factor ω (t.1 + 1))‖ₑ from funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (P.dpValueCoeff_pos (t.1 + 1) _ _).le]]
    exact hRHS_int.2
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_rhs.ne) hle_enn

/-- Theorem 4.1 strict value bound: under Assumption 3.1, $\bm{p}_t = 0$, $q_t = 0$, $q_T = 1$,
`0 < T`, and $E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$ not almost everywhere zero along the optimal
attention policy, $h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$. -/
theorem dpValueCoeff_zero_lt_of_terminalPostReturnMean_not_ae_zero
    [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNe : ¬ (S.terminalPostReturnMean hT =ᵐ[S.prob] 0)) :
    P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2 := by
  let π := P.dpOptAttnPolicy
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩
  have hT_eq : tLast.1 + 1 = T := Nat.sub_add_cancel hT
  have hhT : P.dpValueCoeff (tLast.1 + 1) = fun _ _ ↦ (1 : ℝ) := by
    ext Λ' f'; rw [hT_eq, P.dpValueCoeff_T, hqT]
  let gap : S.Ω → ℝ := fun ω ↦
    P.a tLast ^ 2 - P.dpPostVal tLast (P.dpValueCoeff (tLast.1 + 1))
      (S.remBudget π ω tLast.1) (S.chosenAttn π tLast ω) (S.factor ω tLast.1)
      (S.periodSignal π tLast ω)
  have hgap_eq (ω : S.Ω) :
      let ΛNext := max 0 (S.remBudget π ω tLast.1 - ∑ j, S.chosenAttn π tLast ω j)
      let M22 := P.dpGainMatrix tLast (P.dpValueCoeff (tLast.1 + 1))
        (S.chosenAttn π tLast ω) (S.factor ω tLast.1) (S.periodSignal π tLast ω) ΛNext
      let m1 := P.a tLast • S.terminalPostReturnMean hT ω
      gap ω = m1 ⬝ᵥ (M22⁻¹ *ᵥ m1) := by
    intro ΛNext M22 m1
    have hm0 : P.dpWeightExpectation (P.dpValueCoeff (tLast.1 + 1))
        (S.chosenAttn π tLast ω) (S.factor ω tLast.1) (S.periodSignal π tLast ω) ΛNext = 1 := by
      rw [hhT]; exact (P.dpMoment_one_eq _ _ _ _).1
    have hm1 : P.dpCrossVec tLast (P.dpValueCoeff (tLast.1 + 1))
        (S.chosenAttn π tLast ω) (S.factor ω tLast.1) (S.periodSignal π tLast ω) ΛNext = m1 := by
      have hp0 : P.p tLast = 0 := congrFun hp tLast
      rw [dpCrossVec_def, hp0, zero_add, hhT, (P.dpMoment_one_eq _ _ _ _).2.1]
      rfl
    have hq0 : P.q tLast = 0 := congrFun hq tLast
    have hpost_val : P.dpPostVal tLast (P.dpValueCoeff (tLast.1 + 1))
        (S.remBudget π ω tLast.1) (S.chosenAttn π tLast ω)
        (S.factor ω tLast.1) (S.periodSignal π tLast ω) =
        P.dpStateCoeff tLast (P.dpValueCoeff (tLast.1 + 1))
          (S.chosenAttn π tLast ω) (S.factor ω tLast.1) (S.periodSignal π tLast ω) ΛNext -
          P.dpCrossVec tLast (P.dpValueCoeff (tLast.1 + 1))
            (S.chosenAttn π tLast ω) (S.factor ω tLast.1) (S.periodSignal π tLast ω) ΛNext ⬝ᵥ
            (M22⁻¹ *ᵥ P.dpCrossVec tLast (P.dpValueCoeff (tLast.1 + 1))
              (S.chosenAttn π tLast ω) (S.factor ω tLast.1)
              (S.periodSignal π tLast ω) ΛNext) := by
      rw [dpPostVal_def]
    dsimp only [gap]
    rw [hpost_val, dpStateCoeff_def, hq0, zero_add, hm0, mul_one, hm1]
    ring
  have hgap_nn (ω : S.Ω) : 0 ≤ gap ω := by
    rw [hgap_eq ω]
    have hGainPD := P.posDef_dpGainMatrix_val tLast (S.chosenAttn π tLast ω)
      (S.factor ω tLast.1) (S.periodSignal π tLast ω)
      (le_max_left 0 (S.remBudget π ω tLast.1 - ∑ j, S.chosenAttn π tLast ω j))
    simpa only [star_trivial] using hGainPD.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hgap_pos_of_ne {ω : S.Ω} (hne : S.terminalPostReturnMean hT ω ≠ 0) :
      0 < gap ω := by
    rw [hgap_eq ω]
    have hGainPD := P.posDef_dpGainMatrix_val tLast (S.chosenAttn π tLast ω)
      (S.factor ω tLast.1) (S.periodSignal π tLast ω)
      (le_max_left 0 (S.remBudget π ω tLast.1 - ∑ j, S.chosenAttn π tLast ω j))
    have hm1_ne : P.a tLast • S.terminalPostReturnMean hT ω ≠ 0 :=
      smul_ne_zero (P.a_pos tLast).ne' hne
    simpa only [star_trivial] using hGainPD.inv.dotProduct_mulVec_pos hm1_ne
  have hgap_int : Integrable gap S.prob := by
    refine (integrable_const (P.a tLast ^ 2)).mono'
      (measurable_const.sub (S.measurable_dpPostVal_opt tLast)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hb := P.dpPostVal_bounds_opt tLast (S.remBudget π ω tLast.1) (S.chosenAttn π tLast ω)
      (S.factor ω tLast.1) (S.periodSignal π tLast ω)
    rw [Real.norm_of_nonneg (hgap_nn ω)]
    dsimp only [gap]; linarith
  have hsupp_pos : 0 < S.prob (Function.support gap) := by
    by_contra h0
    have h0' : S.prob (Function.support gap) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hgap_ae : gap =ᵐ[S.prob] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simpa [Function.support] using h0'
    apply hNe
    filter_upwards [hgap_ae] with ω hω
    by_contra hne
    exact (hgap_pos_of_ne hne).ne' hω
  have hgap_pos : 0 < ∫ ω : S.Ω, gap ω ∂S.prob :=
    (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hgap_nn) hgap_int).mpr
      hsupp_pos
  have hpost_int := S.integrable_dpPostVal_opt tLast
  have hsub_eq : ∫ ω : S.Ω, gap ω ∂S.prob =
      P.a tLast ^ 2 - ∫ ω : S.Ω, P.dpPostVal tLast (P.dpValueCoeff (tLast.1 + 1))
        (S.remBudget π ω tLast.1) (S.chosenAttn π tLast ω) (S.factor ω tLast.1)
        (S.periodSignal π tLast ω) ∂S.prob := by
    dsimp only [gap]
    rw [integral_sub (integrable_const _) hpost_int, integral_const]
    have hμu : S.prob.real Set.univ = 1 := by simp
    rw [hμu, smul_eq_mul, one_mul]
  have hlast_lt :
      (∫ ω : S.Ω, P.dpValueCoeff tLast.1 (S.remBudget π ω tLast.1) (S.factor ω tLast.1)
        ∂S.prob) < P.cumRiskFreeReturn tLast.1 ^ 2 := by
    have ha_eq : (⟨tLast.1, tLast.isLt⟩ : Fin T) = tLast := Fin.eta tLast _
    rw [S.integral_dpValueCoeff_eq_dpPostVal tLast, P.cumRiskFreeReturn_eq_mul_succ tLast.isLt,
      ha_eq]
    conv_rhs => rw [hT_eq, P.cumRiskFreeReturn_T, mul_one]
    linarith [hsub_eq, hgap_pos]
  have hchain : ∀ k_rem : ℕ, ∀ t ≤ T - 1, T - 1 - t = k_rem →
      (∫ ω : S.Ω, P.dpValueCoeff t (S.remBudget π ω t) (S.factor ω t) ∂S.prob) <
        P.cumRiskFreeReturn t ^ 2 := by
    intro k_rem
    induction k_rem with
    | zero =>
      intro t ht hsub
      have ht_eq : t = T - 1 := by omega
      subst ht_eq; exact hlast_lt
    | succ k_rem ih =>
      intro t ht hsub
      have hlt_last : t < T - 1 := by omega
      have hlt : t < T := by omega
      have hih := ih (t + 1) (by omega) (by omega)
      have hstep := S.integral_dpValueCoeff_le_mul_succ hq ⟨t, hlt⟩
      have ha_pos : 0 < P.a ⟨t, hlt⟩ ^ 2 := sq_pos_iff.mpr (P.a_pos ⟨t, hlt⟩).ne'
      rw [P.cumRiskFreeReturn_eq_mul_succ hlt, mul_pow]
      exact lt_of_le_of_lt hstep (mul_lt_mul_of_pos_left hih ha_pos)
  have h0_lt := hchain (T - 1) 0 (Nat.zero_le _) (Nat.sub_zero _)
  have h0_eq : (∫ ω : S.Ω, P.dpValueCoeff 0 (S.remBudget π ω 0) (S.factor ω 0) ∂S.prob) =
      P.dpValueCoeff 0 P.lambda0 P.f0 := by
    simp_rw [S.remBudget_zero, S.factor_zero]
    rw [integral_const]
    have hμu : S.prob.real Set.univ = 1 := by simp
    rw [hμu, smul_eq_mul, one_mul]
  rwa [h0_eq] at h0_lt

end GaussianShockSpace

end StrictValueBound

end Papers.arxiv_2403_18528
