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

public import Papers.arxiv_2403_18528.DynamicProgramming
public import Papers.arxiv_2403_18528.Filtration

import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bellman Optimality Verification and Zero-Attention Benchmark

Proves the dynamic programming verification and global optimality theorem for problem $(P_{AC})$
(Theorem 3.1 of Cui, Gao, and Kong, `arXiv:2403.18528`), establishing under standard Lean axioms
that the backward value function $h_0(\Lambda_0, \bm{f}_0) x_0^2$ lower-bounds the expected
finite-horizon cost of every general $(\mathcal{F}_t, \mathcal{F}_{t+})$-adapted policy as well
as every Markovian admissible policy, is achieved by $(\bm{\lambda}^\star, \bm{u}^\star)$, and
specializes to the zero-attention benchmark $(P_C)$ at $\Lambda_0 = 0$.

## Main declarations

- `Papers.arxiv_2403_18528.GaussianShockSpace.lintegral_ofReal_dpValueCoeff_le_adaptedTotalCost`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.integral_totalCost_dpOptPolicy_le_adapted`:
  unconditional `ENNReal` lower bound and global Bochner Bellman optimality over all general
  $(\mathcal{F}_t, \mathcal{F}_{t+})$-adapted policies `AdaptedPolicy S`.
- `Papers.arxiv_2403_18528.GaussianShockSpace.dpOptPolicy_costToGo_eq`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.lintegral_ofReal_dpValueCoeff_le_totalCost`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.integrable_totalCost_dpOptPolicy`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.integral_totalCost_dpOptPolicy`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.integral_totalCost_dpOptPolicy_le`:
  cost-to-go identity, unconditional `ENNReal` lower bound, integrability, exact optimal value
  $h_0(\Lambda_0, \bm{f}_0) x_0^2$, and Markovian Bochner optimality for $(P_{AC})$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.noAttentionCtrl`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.noAttentionPolicy`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpOptCtrl_zero_eq_noAttentionCtrl`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.integral_totalCost_noAttention_adapted`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.integral_totalCost_noAttention`:
  specialization to the classical factor-driven LQ problem $(P_C)$ at $\Lambda_0 = 0$.

## Source correspondence

- Section 2 `(P_C)` and Section 3 remark on zero-attention reduction:
  `AttentionLQProblem.noAttentionCtrl`, `AttentionLQProblem.noAttentionPolicy`,
  `AttentionLQProblem.dpOptCtrl_zero_eq_noAttentionCtrl`,
  `GaussianShockSpace.integral_totalCost_noAttention_adapted`,
  `GaussianShockSpace.integral_totalCost_noAttention`.
- Section 2 `(P_{AC})` adapted policy class and Section 3, Theorem 3.1 (`thm:opt`) global Bellman
  optimality verification:
  `GaussianShockSpace.lintegral_ofReal_dpValueCoeff_le_adaptedTotalCost`,
  `GaussianShockSpace.integral_totalCost_dpOptPolicy_le_adapted`,
  `GaussianShockSpace.dpOptPolicy_costToGo_eq`,
  `GaussianShockSpace.lintegral_ofReal_dpValueCoeff_le_totalCost`,
  `GaussianShockSpace.integrable_totalCost_dpOptPolicy`,
  `GaussianShockSpace.integral_totalCost_dpOptPolicy`,
  `GaussianShockSpace.integral_totalCost_dpOptPolicy_le`.

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section BellmanVerification

namespace GaussianShockSpace

open AttentionLQProblem

private lemma costToGo_nonneg_of_le {n k T : ℕ} {P : AttentionLQProblem n k T}
    (S : GaussianShockSpace P) (pol : AdmissiblePolicy n k T) :
    ∀ k_rem : ℕ, ∀ {t : ℕ}, t ≤ T → T - t = k_rem → ∀ ω : S.Ω, 0 ≤ S.costToGo pol t ω
  | 0, t, _, hsub, ω => by
    have htT : t = T := by omega
    subst htT; rw [S.costToGo_T]; exact mul_nonneg P.qT_pos.le (sq_nonneg _)
  | k_rem + 1, t, _, hsub, ω => by
    have hlt : t < T := by omega
    rw [S.costToGo_eq_stageCost_add pol ⟨t, hlt⟩ ω]
    exact add_nonneg (P.stageCost_nonneg ⟨t, hlt⟩ _ _)
      (costToGo_nonneg_of_le S pol k_rem hlt (by omega) ω)

end GaussianShockSpace

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

private lemma memLp_dotProduct_sigmaEps (u : Fin n → ℝ) :
    MemLp (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp ⬝ᵥ u) 2
      (multivariateGaussian 0 P.sigmaEps) := by
  simp only [dotProduct]
  exact memLp_finsetSum _ fun i _ ↦ (IsGaussian.memLp_dual
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps)
    (EuclideanSpace.proj i) 2 (by simp)).mul_const (u i)

private lemma integrable_dotProduct_sigmaEps (u : Fin n → ℝ) :
    Integrable (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp ⬝ᵥ u)
      (multivariateGaussian 0 P.sigmaEps) :=
  (P.memLp_dotProduct_sigmaEps u).integrable one_le_two

private lemma integrable_dotProduct_sq_sigmaEps (u : Fin n → ℝ) :
    Integrable (fun e : EuclideanSpace ℝ (Fin n) ↦ (e.ofLp ⬝ᵥ u) ^ 2)
      (multivariateGaussian 0 P.sigmaEps) :=
  ((P.memLp_dotProduct_sigmaEps u).integrable_mul (P.memLp_dotProduct_sigmaEps u)).congr
    (Filter.Eventually.of_forall fun _ ↦ (pow_two _).symm)

private lemma integral_dotProduct_sigmaEps (u : Fin n → ℝ) :
    ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp ⬝ᵥ u ∂(multivariateGaussian 0 P.sigmaEps) = 0 := by
  simp only [dotProduct]
  have hint (i : Fin n) : Integrable (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i * u i)
      (multivariateGaussian 0 P.sigmaEps) :=
    ((IsGaussian.memLp_dual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps)
      (EuclideanSpace.proj i) 1 (by simp)).integrable le_rfl).mul_const (u i)
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_mul_const]
  have hmean := TauCeti.Probability.integral_eval_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps i
  change (∫ e : EuclideanSpace ℝ (Fin n), e.ofLp i ∂multivariateGaussian 0 P.sigmaEps) * u i = 0
  rw [hmean]; simp

private lemma integral_dotProduct_sq_sigmaEps (u : Fin n → ℝ) :
    ∫ e : EuclideanSpace ℝ (Fin n), (e.ofLp ⬝ᵥ u) ^ 2 ∂(multivariateGaussian 0 P.sigmaEps) =
      u ⬝ᵥ (P.sigmaEps *ᵥ u) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps
  have hmem (i : Fin n) : MemLp (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i) 2 μ := by
    simpa using IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hint (i j : Fin n) : Integrable (fun e : EuclideanSpace ℝ (Fin n) ↦
      (u i * u j) * (e.ofLp i * e.ofLp j)) μ :=
    ((hmem i).integrable_mul (hmem j)).const_mul _
  have hpt : (fun e : EuclideanSpace ℝ (Fin n) ↦ (e.ofLp ⬝ᵥ u) ^ 2) =
      fun e ↦ ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (e.ofLp i * e.ofLp j) := by
    ext e; simp only [dotProduct, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hij (i j : Fin n) :
      ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp i * e.ofLp j ∂μ = P.sigmaEps i j := by
    have hcov := covariance_eq_sub (hmem i) (hmem j)
    have hcov_eval := covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) P.sigmaEps_posSemidef i j
    have hi0 := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps i
    have hj0 := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps j
    change cov[fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i,
      fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp j; μ] = P.sigmaEps i j at hcov_eval
    change ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp i ∂μ = 0 at hi0
    change ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp j ∂μ = 0 at hj0
    dsimp only [Pi.mul_apply] at hcov; rw [hcov_eval, hi0, hj0] at hcov; linarith
  rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hij i j]; ring

private lemma lintegral_eps_stage_eq [HasPosDefPostReturnCov P] (t : Fin T)
    (u : Fin n → ℝ) (xt ΛNext : ℝ) (fNext : Fin k → ℝ) :
    (∫⁻ epsVec : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (P.stageCost t u xt +
          P.dpValueCoeff (t.1 + 1) ΛNext fNext *
            (P.a t * xt + (P.c + P.D *ᵥ fNext + epsVec.ofLp) ⬝ᵥ u) ^ 2)
        ∂(multivariateGaussian 0 P.sigmaEps)) =
      ENNReal.ofReal (P.stageCost t u xt +
        P.dpValueCoeff (t.1 + 1) ΛNext fNext *
          (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fNext) + P.a t * xt) ^ 2)) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps
  let c0 : ℝ := P.a t * xt + (P.c + P.D *ᵥ fNext) ⬝ᵥ u
  let a0 : ℝ := P.stageCost t u xt + P.dpValueCoeff (t.1 + 1) ΛNext fNext * c0 ^ 2
  let a1 : ℝ := 2 * P.dpValueCoeff (t.1 + 1) ΛNext fNext * c0
  let a2 : ℝ := P.dpValueCoeff (t.1 + 1) ΛNext fNext
  have hΦ_nn : 0 ≤ᵐ[μ] fun epsVec : EuclideanSpace ℝ (Fin n) ↦
      P.stageCost t u xt + P.dpValueCoeff (t.1 + 1) ΛNext fNext *
        (P.a t * xt + (P.c + P.D *ᵥ fNext + epsVec.ofLp) ⬝ᵥ u) ^ 2 :=
    Filter.Eventually.of_forall fun _ ↦ add_nonneg (P.stageCost_nonneg t u xt)
      (mul_nonneg (P.dpValueCoeff_pos (t.1 + 1) ΛNext fNext).le (sq_nonneg _))
  have hΦ_eq : (fun epsVec : EuclideanSpace ℝ (Fin n) ↦
        P.stageCost t u xt + P.dpValueCoeff (t.1 + 1) ΛNext fNext *
          (P.a t * xt + (P.c + P.D *ᵥ fNext + epsVec.ofLp) ⬝ᵥ u) ^ 2) =
      fun epsVec ↦ a0 + a1 * (epsVec.ofLp ⬝ᵥ u) + a2 * (epsVec.ofLp ⬝ᵥ u) ^ 2 := funext fun _ ↦ by
    simp only [a0, a1, a2, c0, add_dotProduct]; ring
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ a0) μ := integrable_const _
  have h2 : Integrable (fun epsVec : EuclideanSpace ℝ (Fin n) ↦ a1 * (epsVec.ofLp ⬝ᵥ u)) μ :=
    (P.integrable_dotProduct_sigmaEps u).const_mul _
  have h12 : Integrable (fun epsVec : EuclideanSpace ℝ (Fin n) ↦
      a0 + a1 * (epsVec.ofLp ⬝ᵥ u)) μ := h1.add h2
  have h3 : Integrable (fun epsVec : EuclideanSpace ℝ (Fin n) ↦
      a2 * (epsVec.ofLp ⬝ᵥ u) ^ 2) μ := (P.integrable_dotProduct_sq_sigmaEps u).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal (by rw [hΦ_eq]; exact h12.add h3) hΦ_nn]
  congr 1
  rw [hΦ_eq, integral_add h12 h3, integral_add h1 h2, integral_const, integral_const_mul,
    integral_const_mul, P.integral_dotProduct_sigmaEps u, P.integral_dotProduct_sq_sigmaEps u]
  have hμ : μ.real Set.univ = 1 := by simp [μ]
  have hc0 : c0 = u ⬝ᵥ (P.c + P.D *ᵥ fNext) + P.a t * xt := by
    simp only [c0, dotProduct_comm]; ring
  rw [hμ, smul_eq_mul, one_mul]; dsimp only [a0, a1, a2]; rw [hc0]; ring

private lemma dpPostStep_integral_eq [HasPosDefPostReturnCov P] (t : Fin T)
    (u : Fin n → ℝ) (xt : ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) (lam ft sNorm : Fin k → ℝ) :
    let hNext := P.dpValueCoeff (t.1 + 1)
    let μ := P.postFactorLaw lam ft sNorm
    Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        P.stageCost t u xt + hNext ΛNext fVec.ofLp *
          (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp) + P.a t * xt) ^ 2)) μ ∧
      (∫ fVec : EuclideanSpace ℝ (Fin k),
          (P.stageCost t u xt + hNext ΛNext fVec.ofLp *
            (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp) + P.a t * xt) ^ 2))
          ∂μ) =
        u ⬝ᵥ (P.dpGainMatrix t hNext lam ft sNorm ΛNext *ᵥ u) +
          2 * (u ⬝ᵥ P.dpCrossVec t hNext lam ft sNorm ΛNext) * xt +
          P.dpStateCoeff t hNext lam ft sNorm ΛNext * xt ^ 2 := by
  intro hNext μ
  have ih := P.dpValueCoeff_properties (t.1 + 1)
  have hint := P.dpMoment_integrable_of_bound (P.dpUpperBound_pos (t.1 + 1)).le ih.1
    (fun Λ f _ ↦ ⟨(ih.2.1 Λ f).le, ih.2.2 Λ f⟩) lam ft sNorm hΛNext
  have hquad_eps (w : Fin n → ℝ) : u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ w) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (P.sigmaEps i j + w i * w j) := by
    simp only [dotProduct, Matrix.mulVec, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let f1 : EuclideanSpace ℝ (Fin k) → ℝ := fun fVec ↦
    hNext ΛNext fVec.ofLp * (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2)
  let f2 : EuclideanSpace ℝ (Fin k) → ℝ := fun fVec ↦
    2 * P.a t * xt * (hNext ΛNext fVec.ofLp * (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)))
  let f3 : EuclideanSpace ℝ (Fin k) → ℝ := fun fVec ↦ (P.a t * xt) ^ 2 * hNext ΛNext fVec.ofLp
  have hInt1 : Integrable f1 μ := (integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint.2.2 i j).const_mul (u i * u j)).congr
      (Filter.Eventually.of_forall fun fVec ↦ by
        dsimp only [f1]; rw [hquad_eps (P.c + P.D *ᵥ fVec.ofLp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  have hInt2 : Integrable f2 μ :=
    (integrable_finsetSum _ fun i _ ↦ (hint.2.1 i).const_mul (2 * P.a t * xt * u i)).congr
      (Filter.Eventually.of_forall fun fVec ↦ by
        simp only [f2, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hInt3 : Integrable f3 μ := hint.1.const_mul _
  have hInt0 : Integrable (fun _ : EuclideanSpace ℝ (Fin k) ↦ P.stageCost t u xt) μ :=
    integrable_const _
  have hInt01 : Integrable (fun fVec ↦ P.stageCost t u xt + f1 fVec) μ := hInt0.add hInt1
  have hInt012 : Integrable (fun fVec ↦ P.stageCost t u xt + f1 fVec + f2 fVec) μ :=
    hInt01.add hInt2
  have hΦ_eq : (fun fVec : EuclideanSpace ℝ (Fin k) ↦ P.stageCost t u xt + hNext ΛNext fVec.ofLp *
      (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp) + P.a t * xt) ^ 2)) =
      fun fVec ↦ P.stageCost t u xt + f1 fVec + f2 fVec + f3 fVec :=
    funext fun fVec ↦ by dsimp only [f1, f2, f3]; ring
  refine ⟨by rw [hΦ_eq]; exact hInt012.add hInt3, ?_⟩
  have huM : u ⬝ᵥ (P.dpReturnSecondMoment hNext lam ft sNorm ΛNext *ᵥ u) = ∫ fVec, f1 fVec ∂μ := by
    have hstep1 : u ⬝ᵥ (P.dpReturnSecondMoment hNext lam ft sNorm ΛNext *ᵥ u) =
        ∑ i : Fin n, ∑ j : Fin n, ∫ fVec : EuclideanSpace ℝ (Fin k), (u i * u j) *
          (hNext ΛNext fVec.ofLp * (P.sigmaEps i j +
            (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)) ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dpReturnSecondMoment_def, Matrix.of_apply, integral_const_mul]; ring
    have hinner (i : Fin n) :
        (∑ j : Fin n, ∫ fVec : EuclideanSpace ℝ (Fin k), (u i * u j) * (hNext ΛNext fVec.ofLp *
          (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)) ∂μ) =
        ∫ fVec : EuclideanSpace ℝ (Fin k), ∑ j : Fin n, (u i * u j) * (hNext ΛNext fVec.ofLp *
          (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)) ∂μ :=
      (integral_finsetSum _ fun j _ ↦ (hint.2.2 i j).const_mul (u i * u j)).symm
    rw [hstep1]; simp_rw [hinner]
    rw [← integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint.2.2 i j).const_mul (u i * u j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ ?_)
    dsimp only [f1]; rw [hquad_eps (P.c + P.D *ᵥ fVec.ofLp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have huP : 2 * (u ⬝ᵥ (P.a t • P.dpReturnFirstMoment hNext lam ft sNorm ΛNext)) * xt =
      ∫ fVec, f2 fVec ∂μ := by
    have h1 : 2 * (u ⬝ᵥ (P.a t • P.dpReturnFirstMoment hNext lam ft sNorm ΛNext)) * xt =
        ∑ i : Fin n, ∫ fVec : EuclideanSpace ℝ (Fin k), (2 * P.a t * xt * u i) *
          (hNext ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i) ∂μ := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dpReturnFirstMoment_def, integral_const_mul]; ring
    rw [h1, ← integral_finsetSum _ fun i _ ↦ (hint.2.1 i).const_mul _]
    exact integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ by
      simp only [f2, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have huQ : P.a t ^ 2 * P.dpWeightExpectation hNext lam ft sNorm ΛNext * xt ^ 2 =
      ∫ fVec, f3 fVec ∂μ := by
    rw [dpWeightExpectation_def, mul_right_comm, ← integral_const_mul]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun fVec : EuclideanSpace ℝ (Fin k) ↦ by dsimp only [f3]; ring)
  rw [hΦ_eq, integral_add hInt012 hInt3, integral_add hInt01 hInt2, integral_add hInt0 hInt1,
    integral_const]
  have hμ : μ.real Set.univ = 1 := by simp [μ]
  rw [hμ, smul_eq_mul, one_mul, ← huM, ← huP, ← huQ, P.stageCost_def t u xt, dpGainMatrix_def,
    dpCrossVec_def, dpStateCoeff_def, Matrix.add_mulVec, dotProduct_add, dotProduct_add]; ring

private noncomputable def postStepLIntegral (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (u : Fin n → ℝ) (xt ΛNext : ℝ) (lam ft sNorm : Fin k → ℝ) : ENNReal :=
  ∫⁻ fVec : EuclideanSpace ℝ (Fin k), ∫⁻ epsVec : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (P.stageCost t u xt + hNext ΛNext fVec.ofLp *
        (P.a t * xt + (P.c + P.D *ᵥ fVec.ofLp + epsVec.ofLp) ⬝ᵥ u) ^ 2)
      ∂(multivariateGaussian 0 P.sigmaEps) ∂(P.postFactorLaw lam ft sNorm)

private lemma lintegral_postStep_eq_quad [HasPosDefPostReturnCov P] (t : Fin T)
    (u : Fin n → ℝ) (xt : ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) (lam ft sNorm : Fin k → ℝ) :
    let hNext := P.dpValueCoeff (t.1 + 1)
    P.postStepLIntegral t hNext u xt ΛNext lam ft sNorm =
      ENNReal.ofReal (u ⬝ᵥ (P.dpGainMatrix t hNext lam ft sNorm ΛNext *ᵥ u) +
        2 * (u ⬝ᵥ P.dpCrossVec t hNext lam ft sNorm ΛNext) * xt +
        P.dpStateCoeff t hNext lam ft sNorm ΛNext * xt ^ 2) := by
  intro hNext
  refine (lintegral_congr fun fVec : EuclideanSpace ℝ (Fin k) ↦
    P.lintegral_eps_stage_eq t u xt ΛNext fVec.ofLp).trans ?_
  have hint := P.dpPostStep_integral_eq t u xt hΛNext lam ft sNorm
  have hnn : 0 ≤ᵐ[P.postFactorLaw lam ft sNorm] fun fVec : EuclideanSpace ℝ (Fin k) ↦
      P.stageCost t u xt + hNext ΛNext fVec.ofLp *
        (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp) + P.a t * xt) ^ 2) := by
    refine Filter.Eventually.of_forall fun fVec ↦ add_nonneg (P.stageCost_nonneg t u xt)
      (mul_nonneg (P.dpValueCoeff_pos (t.1 + 1) ΛNext fVec.ofLp).le ?_)
    have heps : 0 ≤ u ⬝ᵥ (P.sigmaEps *ᵥ u) := by
      simpa only [star_trivial] using P.sigmaEps_posSemidef.dotProduct_mulVec_nonneg u
    exact add_nonneg heps (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, hint.2]

/-- Positive definiteness of the post-attention quadratic control gain matrix along the backward
value coefficient sequence `dpValueCoeff`. -/
lemma posDef_dpGainMatrix_val [HasPosDefPostReturnCov P] (t : Fin T)
    (lam ft sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    (P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) lam ft sNorm ΛNext).PosDef :=
  have ih := P.dpValueCoeff_properties (t.1 + 1)
  P.posDef_dpGainMatrix t (P.dpUpperBound_pos (t.1 + 1)).le ih.1
    (fun Λ f _ ↦ ⟨(ih.2.1 Λ f).le, ih.2.2 Λ f⟩) (fun Λ f _ ↦ ih.2.1 Λ f) lam ft sNorm hΛNext

private lemma lintegral_postStep_ge [HasPosDefPostReturnCov P] (t : Fin T)
    (u : Fin n → ℝ) (xt Λt : ℝ) (lam ft sNorm : Fin k → ℝ)
    (hlam : lam ∈ attentionSimplex k Λt) :
    let hNext := P.dpValueCoeff (t.1 + 1)
    let ΛNext := Λt - ∑ j, lam j
    ENNReal.ofReal (P.dpPostVal t hNext Λt lam ft sNorm * xt ^ 2) ≤
      P.postStepLIntegral t hNext u xt ΛNext lam ft sNorm := by
  intro hNext ΛNext
  have hΛNext : 0 ≤ ΛNext := sub_nonneg.mpr hlam.2
  have hmax : max 0 (Λt - ∑ j, lam j) = ΛNext := max_eq_right hΛNext
  rw [P.lintegral_postStep_eq_quad t u xt hΛNext lam ft sNorm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [dpPostVal_def, hmax] using
    min_quad_ge_schur (P.posDef_dpGainMatrix_val t lam ft sNorm hΛNext) xt u
      (p := P.dpCrossVec t hNext lam ft sNorm ΛNext)
      (q := P.dpStateCoeff t hNext lam ft sNorm ΛNext)

private lemma lintegral_postStep_eq_opt [HasPosDefPostReturnCov P] (t : Fin T)
    (xt Λt : ℝ) (hΛt : 0 ≤ Λt) (ft sNorm : Fin k → ℝ) :
    let hNext := P.dpValueCoeff (t.1 + 1)
    let lam := P.dpOptAttnAlloc t Λt ft
    let ΛNext := Λt - ∑ j, lam j
    let u := P.dpOptCtrl t xt Λt ft sNorm
    P.postStepLIntegral t hNext u xt ΛNext lam ft sNorm =
      ENNReal.ofReal (P.dpPostVal t hNext Λt lam ft sNorm * xt ^ 2) := by
  intro hNext lam ΛNext u
  have hlam : lam ∈ attentionSimplex k Λt := P.dpOptAttnAlloc_mem_simplex t hΛt ft
  have hΛNext : 0 ≤ ΛNext := sub_nonneg.mpr hlam.2
  have hmax : max 0 (Λt - ∑ j, lam j) = ΛNext := max_eq_right hΛNext
  rw [P.lintegral_postStep_eq_quad t u xt hΛNext lam ft sNorm]
  have hmin := min_quad_eq_schur (P.posDef_dpGainMatrix_val t lam ft sNorm hΛNext) xt u
    (p := P.dpCrossVec t hNext lam ft sNorm ΛNext)
    (q := P.dpStateCoeff t hNext lam ft sNorm ΛNext)
  have hu_eq : u = (-xt) • ((P.dpGainMatrix t hNext lam ft sNorm ΛNext)⁻¹ *ᵥ
      P.dpCrossVec t hNext lam ft sNorm ΛNext) := by
    simp only [u, dpOptCtrl_eq, hmax, lam, hNext, ΛNext]
  dsimp only [hNext] at hmin hu_eq ⊢
  rw [hu_eq, sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hmin
  rw [hu_eq, hmin]; simp only [dpPostVal_def, hmax]

private lemma lintegral_signal_postVal_eq [HasPosDefPostReturnCov P] (t : Fin T)
    (xt Λt : ℝ) (hΛt : 0 ≤ Λt) (lam ft : Fin k → ℝ) :
    (∫⁻ sVec : EuclideanSpace ℝ (Fin k),
        ENNReal.ofReal (P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sVec.ofLp * xt ^ 2)
        ∂(P.signalLaw lam ft)) =
      ENNReal.ofReal (P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λt ft lam * xt ^ 2) := by
  have ih := P.dpValueCoeff_properties (t.1 + 1)
  have hC := (P.dpUpperBound_pos (t.1 + 1)).le
  have hh_bd : ∀ Λ f, 0 ≤ Λ → 0 ≤ P.dpValueCoeff (t.1 + 1) Λ f ∧
      P.dpValueCoeff (t.1 + 1) Λ f ≤ P.dpUpperBound (t.1 + 1) :=
    fun Λ f _ ↦ ⟨(ih.2.1 Λ f).le, ih.2.2 Λ f⟩
  have hPostCont := P.continuous_dpPostVal t hC ih.1 hh_bd (fun Λ f _ ↦ ih.2.1 Λ f)
  have hPostBound := P.dpPostVal_bounds t hC ih.1 hh_bd (fun Λ f _ ↦ ih.2.1 Λ f)
  have hg_cont : Continuous (fun sNorm : Fin k → ℝ ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sNorm) := by
    have hEq : (fun sNorm : Fin k → ℝ ↦
        P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sNorm) =
        (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
          P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) q.1.1.1 q.1.2 q.1.1.2 q.2) ∘
          (fun sNorm ↦ (((Λt, ft), lam), sNorm)) := rfl
    rw [hEq]; exact hPostCont.comp (continuous_const.prodMk continuous_id)
  have hint : Integrable (fun sVec : EuclideanSpace ℝ (Fin k) ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sVec.ofLp * xt ^ 2)
      (P.signalLaw lam ft) := by
    refine (integrable_const ((P.q t + P.a t ^ 2 * P.dpUpperBound (t.1 + 1)) * xt ^ 2)).mono'
      ((hg_cont.comp (by fun_prop)).mul continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun sVec ↦ ?_)
    have hb := hPostBound Λt lam ft sVec.ofLp
    rw [Real.norm_of_nonneg (mul_nonneg hb.1.le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hb.2 (sq_nonneg _)
  have hnn : 0 ≤ᵐ[P.signalLaw lam ft] fun sVec : EuclideanSpace ℝ (Fin k) ↦
      P.dpPostVal t (P.dpValueCoeff (t.1 + 1)) Λt lam ft sVec.ofLp * xt ^ 2 :=
    Filter.Eventually.of_forall fun sVec ↦
      mul_nonneg (hPostBound Λt lam ft sVec.ofLp).1.le (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_mul_const, dpPreVal_def,
    max_eq_right hΛt]

private lemma measurable_bellmanFormula [HasPosDefPostReturnCov P]
    {α : Type*} [MeasurableSpace α] (t : Fin T)
    {xt Λt : α → ℝ} {lam fN : α → Fin k → ℝ} {bN u : α → Fin n → ℝ}
    (hxt : Measurable xt) (hΛt : Measurable Λt) (hlam : Measurable lam)
    (hfN : Measurable fN) (hbN : Measurable bN) (hu : Measurable u) :
    Measurable (fun z : α ↦
      ENNReal.ofReal (P.stageCost t (u z) (xt z) +
        P.dpValueCoeff (t.1 + 1) (Λt z - ∑ j, lam z j) (fN z) *
          (P.a t * xt z + bN z ⬝ᵥ u z) ^ 2)) := by
  have hΛN : Measurable (fun z ↦ Λt z - ∑ j, lam z j) :=
    hΛt.sub (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp hlam)
  have hh : Measurable (fun z ↦ P.dpValueCoeff (t.1 + 1) (Λt z - ∑ j, lam z j) (fN z)) :=
    (P.continuous_dpValueCoeff (t.1 + 1)).measurable.comp (hΛN.prodMk hfN)
  have hstage : Measurable (fun z ↦ P.stageCost t (u z) (xt z)) := by
    simp only [stageCost_def]
    have h1 : Measurable (fun z ↦ u z ⬝ᵥ (P.A t *ᵥ u z)) :=
      (continuous_fst.dotProduct continuous_snd).measurable.comp
        (hu.prodMk ((continuous_const.matrix_mulVec continuous_id).measurable.comp hu))
    have h2 : Measurable (fun z ↦ u z ⬝ᵥ P.p t) :=
      (continuous_id.dotProduct continuous_const).measurable.comp hu
    exact (h1.add ((measurable_const.mul h2).mul hxt)).add (measurable_const.mul (hxt.pow_const 2))
  have hxN : Measurable (fun z ↦ P.a t * xt z + bN z ⬝ᵥ u z) :=
    (measurable_const.mul hxt).add
      ((continuous_fst.dotProduct continuous_snd).measurable.comp (hbN.prodMk hu))
  exact ENNReal.continuous_ofReal.measurable.comp (hstage.add (hh.mul (hxN.pow_const 2)))

private noncomputable def adaptedBellmanIntegrand {HType : Type*} (t : Fin T)
    (U : HType × (Fin k → ℝ) → (Fin n → ℝ)) (hw : HType) (xt Λt : ℝ)
    (_ft lam sNorm fNext : Fin k → ℝ) (bNext : Fin n → ℝ) : ENNReal :=
  let u := U (hw, sNorm)
  let ΛNext := Λt - ∑ j, lam j
  let xNext := P.a t * xt + bNext ⬝ᵥ u
  ENNReal.ofReal (P.stageCost t u xt + P.dpValueCoeff (t.1 + 1) ΛNext fNext * xNext ^ 2)

private abbrev AdaptedBellmanDom (HType : Type*) (n k : ℕ) : Type _ :=
  ((((HType × ℝ) × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ)) ×
    (((Fin k → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ))

private lemma measurable_adaptedBellmanIntegrand [HasPosDefPostReturnCov P]
    {HType : Type*} [MeasurableSpace HType] (t : Fin T)
    {U : HType × (Fin k → ℝ) → (Fin n → ℝ)} (hU : Measurable U) :
    Measurable (fun z : AdaptedBellmanDom HType n k ↦
      P.adaptedBellmanIntegrand t U z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2
        z.2.1.1 z.2.1.2 z.2.2) := by
  have hhw : Measurable (fun z : AdaptedBellmanDom HType n k ↦ z.1.1.1.1.1) := by fun_prop
  have hsN : Measurable (fun z : AdaptedBellmanDom HType n k ↦ z.2.1.1) := by fun_prop
  exact P.measurable_bellmanFormula t (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (hU.comp (hhw.prodMk hsN))

end AttentionLQProblem

namespace GaussianShockSpace

open AttentionLQProblem

variable {n k T : ℕ} {P : AttentionLQProblem n k T} (S : GaussianShockSpace P)

private lemma lintegral_ofReal_add_eq {f g h : S.Ω → ℝ} (hf_meas : Measurable f)
    (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) (heq : ∀ ω, h ω = f ω + g ω) :
    (∫⁻ ω, ENNReal.ofReal (h ω) ∂S.prob) =
      (∫⁻ ω, ENNReal.ofReal (f ω) ∂S.prob) + (∫⁻ ω, ENNReal.ofReal (g ω) ∂S.prob) := by
  rw [show (fun ω ↦ ENNReal.ofReal (h ω)) =
      fun ω ↦ ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω) from
      funext fun ω ↦ by rw [heq ω, ENNReal.ofReal_add (hf ω) (hg ω)]]
  exact lintegral_add_left (ENNReal.continuous_ofReal.measurable.comp hf_meas) _

private lemma adapted_bellman_one_step_ge [HasPosDefPostReturnCov P]
    (apol : AdaptedPolicy S) (t : Fin T) :
    (∫⁻ ω : S.Ω,
        ENNReal.ofReal (P.dpValueCoeff t.1 (S.adaptedRemBudget apol.attn ω t.1)
          (S.factor ω t.1) * S.adaptedStatePath apol.attn apol.ctrl ω t.1 ^ 2) ∂S.prob) ≤
      ∫⁻ ω : S.Ω,
        ENNReal.ofReal (P.stageCost t (apol.ctrl t ω)
            (S.adaptedStatePath apol.attn apol.ctrl ω t.1) +
          P.dpValueCoeff (t.1 + 1) (S.adaptedRemBudget apol.attn ω (t.1 + 1))
            (S.factor ω (t.1 + 1)) *
            S.adaptedStatePath apol.attn apol.ctrl ω (t.1 + 1) ^ 2) ∂S.prob := by
  obtain ⟨U, hU_meas, hU_eq⟩ := S.exists_measurable_ctrl_factor apol t
  have hRHS : (∫⁻ ω : S.Ω,
        ENNReal.ofReal (P.stageCost t (apol.ctrl t ω)
            (S.adaptedStatePath apol.attn apol.ctrl ω t.1) +
          P.dpValueCoeff (t.1 + 1) (S.adaptedRemBudget apol.attn ω (t.1 + 1))
            (S.factor ω (t.1 + 1)) *
            S.adaptedStatePath apol.attn apol.ctrl ω (t.1 + 1) ^ 2) ∂S.prob) =
      ∫⁻ ω : S.Ω,
        P.adaptedBellmanIntegrand t U (S.historyTuple apol.attn t.1 ω)
          (S.adaptedStatePath apol.attn apol.ctrl ω t.1)
          (S.adaptedRemBudget apol.attn ω t.1) (S.factor ω t.1) (apol.attn t ω)
          (S.adaptedSignal apol.attn t ω) (S.factor ω (t.1 + 1))
          (S.returnVec t ω) ∂S.prob :=
    lintegral_congr fun ω ↦ by
      simp only [adaptedBellmanIntegrand, hU_eq ω,
        S.adaptedRemBudget_succ apol.attn ω t.isLt,
        S.adaptedStatePath_succ apol.attn apol.ctrl ω t.isLt]
  rw [hRHS, S.lintegral_adaptedPeriodStep_disintegrate apol t
    (S.measurable_historyTuple_shockSigmaBefore apol t.1)
    (P.measurable_adaptedBellmanIntegrand t hU_meas)]
  refine lintegral_mono fun ω ↦ ?_
  have hΛt : 0 ≤ S.adaptedRemBudget apol.attn ω t.1 := S.adaptedRemBudget_nonneg apol ω t.1
  have hlam : apol.attn t ω ∈ attentionSimplex k (S.adaptedRemBudget apol.attn ω t.1) :=
    apol.mem_simplex t ω
  have hstep2 := P.lintegral_signal_postVal_eq t
    (S.adaptedStatePath apol.attn apol.ctrl ω t.1)
    (S.adaptedRemBudget apol.attn ω t.1) hΛt (apol.attn t ω) (S.factor ω t.1)
  have hmin : P.dpValueCoeff t.1 (S.adaptedRemBudget apol.attn ω t.1) (S.factor ω t.1) *
        S.adaptedStatePath apol.attn apol.ctrl ω t.1 ^ 2 ≤
      P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) (S.adaptedRemBudget apol.attn ω t.1)
        (S.factor ω t.1) (apol.attn t ω) *
        S.adaptedStatePath apol.attn apol.ctrl ω t.1 ^ 2 := by
    rw [P.dpValueCoeff_eq_dpPreVal_opt t hΛt (S.factor ω t.1)]
    exact mul_le_mul_of_nonneg_right
      (P.dpOptAttnAlloc_isMin t hΛt (S.factor ω t.1) hlam) (sq_nonneg _)
  refine le_trans (le_trans (ENNReal.ofReal_le_ofReal hmin) hstep2.symm.le) ?_
  exact lintegral_mono fun sVec : EuclideanSpace ℝ (Fin k) ↦
    P.lintegral_postStep_ge t (U (S.historyTuple apol.attn t.1 ω, sVec.ofLp))
      (S.adaptedStatePath apol.attn apol.ctrl ω t.1)
      (S.adaptedRemBudget apol.attn ω t.1) (apol.attn t ω) (S.factor ω t.1) sVec.ofLp hlam

private lemma adaptedCostToGo_bellman_le [HasPosDefPostReturnCov P] (apol : AdaptedPolicy S) :
    ∀ k_rem : ℕ, ∀ t ≤ T, T - t = k_rem →
      (∫⁻ ω : S.Ω, ENNReal.ofReal
          (P.dpValueCoeff t (S.adaptedRemBudget apol.attn ω t) (S.factor ω t) *
            S.adaptedStatePath apol.attn apol.ctrl ω t ^ 2) ∂S.prob) ≤
        ∫⁻ ω : S.Ω, ENNReal.ofReal (S.adaptedCostToGo apol.attn apol.ctrl t ω) ∂S.prob := by
  intro k_rem; induction k_rem with
  | zero =>
    intro t _ hsub; have htT : t = T := by omega
    subst htT
    exact le_of_eq (lintegral_congr fun ω ↦ by simp [S.adaptedCostToGo_T apol.attn apol.ctrl ω])
  | succ k_rem ih =>
    intro t _ hsub; have hlt : t < T := by omega
    let tf : Fin T := ⟨t, hlt⟩
    calc (∫⁻ ω : S.Ω, ENNReal.ofReal (P.dpValueCoeff t (S.adaptedRemBudget apol.attn ω t)
          (S.factor ω t) * S.adaptedStatePath apol.attn apol.ctrl ω t ^ 2) ∂S.prob)
        ≤ _ := S.adapted_bellman_one_step_ge apol tf
      _ = (∫⁻ ω : S.Ω, ENNReal.ofReal (P.stageCost tf (apol.ctrl tf ω)
            (S.adaptedStatePath apol.attn apol.ctrl ω tf.1)) ∂S.prob) +
          (∫⁻ ω : S.Ω, ENNReal.ofReal (P.dpValueCoeff (tf.1 + 1)
            (S.adaptedRemBudget apol.attn ω (tf.1 + 1)) (S.factor ω (tf.1 + 1)) *
            S.adaptedStatePath apol.attn apol.ctrl ω (tf.1 + 1) ^ 2) ∂S.prob) :=
          S.lintegral_ofReal_add_eq (S.measurable_adaptedStageCost apol tf)
            (fun _ ↦ P.stageCost_nonneg tf _ _)
            (fun _ ↦ mul_nonneg (P.dpValueCoeff_pos _ _ _).le (sq_nonneg _)) (fun _ ↦ rfl)
      _ ≤ _ := add_le_add_right (ih (t + 1) hlt (by omega)) _
      _ = ∫⁻ ω : S.Ω, ENNReal.ofReal (S.adaptedCostToGo apol.attn apol.ctrl t ω) ∂S.prob :=
          (S.lintegral_ofReal_add_eq (S.measurable_adaptedStageCost apol tf)
            (fun _ ↦ P.stageCost_nonneg tf _ _)
            (fun ω ↦ S.adaptedCostToGo_nonneg apol.attn apol.ctrl _ ω)
            (S.adaptedCostToGo_eq_stageCost_add apol.attn apol.ctrl tf)).symm

private lemma bellman_one_step_eq_opt [HasPosDefPostReturnCov P] (t : Fin T) :
    (∫⁻ ω : S.Ω,
        ENNReal.ofReal (P.stageCost t (S.policyCtrl P.dpOptPolicy t ω)
            (S.statePath P.dpOptPolicy ω t.1) +
          P.dpValueCoeff (t.1 + 1) (S.remBudget P.dpOptPolicy.attn ω (t.1 + 1))
            (S.factor ω (t.1 + 1)) * S.statePath P.dpOptPolicy ω (t.1 + 1) ^ 2) ∂S.prob) =
      ∫⁻ ω : S.Ω,
        ENNReal.ofReal (P.dpValueCoeff t.1 (S.remBudget P.dpOptPolicy.attn ω t.1)
            (S.factor ω t.1) * S.statePath P.dpOptPolicy ω t.1 ^ 2) ∂S.prob := by
  let apol := S.toAdaptedPolicy P.dpOptPolicy
  let hist : S.Ω → (ℝ × ℝ) × (Fin k → ℝ) := fun ω ↦
    ((S.statePath P.dpOptPolicy ω t.1, S.remBudget P.dpOptPolicy.attn ω t.1), S.factor ω t.1)
  have hhist : Measurable[S.shockSigmaBefore t.1] hist :=
    ((S.measurable_statePath_before P.dpOptPolicy t.1).prodMk
      (S.measurable_remBudget P.dpOptPolicy.attn t.1)).prodMk (S.measurable_factor t.1)
  let U : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) → (Fin n → ℝ) :=
    fun q ↦ P.dpOptPolicy.ctrl t q.1.1.1 q.1.1.2 q.1.2 q.2
  have hLHS : (∫⁻ ω : S.Ω, ENNReal.ofReal
        (P.stageCost t (S.policyCtrl P.dpOptPolicy t ω) (S.statePath P.dpOptPolicy ω t.1) +
          P.dpValueCoeff (t.1 + 1) (S.remBudget P.dpOptPolicy.attn ω (t.1 + 1))
            (S.factor ω (t.1 + 1)) * S.statePath P.dpOptPolicy ω (t.1 + 1) ^ 2) ∂S.prob) =
      ∫⁻ ω : S.Ω, P.adaptedBellmanIntegrand t U (hist ω)
        (S.adaptedStatePath apol.attn apol.ctrl ω t.1)
        (S.adaptedRemBudget apol.attn ω t.1) (S.factor ω t.1) (apol.attn t ω)
        (S.adaptedSignal apol.attn t ω) (S.factor ω (t.1 + 1)) (S.returnVec t ω) ∂S.prob :=
    lintegral_congr fun ω ↦ by
      simp only [apol, hist, U, adaptedBellmanIntegrand, S.toAdaptedPolicy_attn,
        S.toAdaptedPolicy_ctrl, S.adaptedStatePath_toAdapted_eq, S.adaptedRemBudget_chosenAttn_eq,
        S.adaptedSignal_chosenAttn_eq, S.chosenAttn_def, S.policyCtrl_def,
        S.remBudget_succ P.dpOptPolicy.attn ω t.isLt, S.statePath_succ P.dpOptPolicy ω t.isLt]
  rw [hLHS, S.lintegral_adaptedPeriodStep_disintegrate apol t hhist
    (P.measurable_adaptedBellmanIntegrand t (P.dpOptPolicy.measurable_ctrl t))]
  refine lintegral_congr fun ω ↦ ?_
  have hΛt := S.remBudget_nonneg P.dpOptPolicy.attn ω t.1
  have hlam : apol.attn t ω =
      P.dpOptAttnAlloc t (S.remBudget P.dpOptPolicy.attn ω t.1) (S.factor ω t.1) := by
    simp only [apol, S.toAdaptedPolicy_attn, S.chosenAttn_def, dpOptPolicy_def, dpOptAttnPolicy_def]
  have hctrl : P.dpOptPolicy.ctrl = P.dpOptCtrl := by rw [dpOptPolicy_def]
  exact (lintegral_congr fun sVec : EuclideanSpace ℝ (Fin k) ↦ by
    simp only [adaptedBellmanIntegrand, hist, hctrl, hlam, apol, S.toAdaptedPolicy_attn,
      S.toAdaptedPolicy_ctrl, S.adaptedStatePath_toAdapted_eq, S.adaptedRemBudget_chosenAttn_eq]
    exact P.lintegral_postStep_eq_opt t _ _ hΛt _ sVec.ofLp).trans (by
    rw [hlam, P.lintegral_signal_postVal_eq t _ _ hΛt _ _,
      ← P.dpValueCoeff_eq_dpPreVal_opt t hΛt (S.factor ω t.1)])

private lemma measurable_stageCost_policy (pol : AdmissiblePolicy n k T) (t : Fin T) :
    Measurable (fun ω ↦ P.stageCost t (S.policyCtrl pol t ω) (S.statePath pol ω t.1)) := by
  simpa only [S.toAdaptedPolicy_attn, S.toAdaptedPolicy_ctrl, S.adaptedStatePath_toAdapted_eq]
    using S.measurable_adaptedStageCost (S.toAdaptedPolicy pol) t

private lemma dpOptPolicy_costToGo_induction [HasPosDefPostReturnCov P] :
    ∀ k_rem : ℕ, ∀ t ≤ T, T - t = k_rem →
      (∫⁻ ω : S.Ω, ENNReal.ofReal (S.costToGo P.dpOptPolicy t ω) ∂S.prob) =
        ∫⁻ ω : S.Ω, ENNReal.ofReal
          (P.dpValueCoeff t (S.remBudget P.dpOptPolicy.attn ω t) (S.factor ω t) *
            S.statePath P.dpOptPolicy ω t ^ 2) ∂S.prob := by
  intro k_rem; induction k_rem with
  | zero =>
    intro t _ hsub; have htT : t = T := by omega
    subst htT
    exact lintegral_congr fun ω ↦ by simp [S.costToGo_T P.dpOptPolicy ω]
  | succ k_rem ih =>
    intro t _ hsub; have hlt : t < T := by omega
    let tf : Fin T := ⟨t, hlt⟩
    rw [S.lintegral_ofReal_add_eq (S.measurable_stageCost_policy P.dpOptPolicy tf)
        (fun _ ↦ P.stageCost_nonneg tf _ _)
        (fun ω ↦ S.costToGo_nonneg_of_le P.dpOptPolicy (T - (tf.1 + 1)) tf.isLt rfl ω)
        (S.costToGo_eq_stageCost_add P.dpOptPolicy tf),
      ih (t + 1) hlt (by omega),
      ← S.lintegral_ofReal_add_eq (S.measurable_stageCost_policy P.dpOptPolicy tf)
        (fun _ ↦ P.stageCost_nonneg tf _ _)
        (fun _ ↦ mul_nonneg (P.dpValueCoeff_pos _ _ _).le (sq_nonneg _)) (fun _ ↦ rfl)]
    exact S.bellman_one_step_eq_opt tf

/-- Expected cost-to-go identity from period `t ≤ T` onward under `P.dpOptPolicy`. -/
theorem dpOptPolicy_costToGo_eq [HasPosDefPostReturnCov P] {t : ℕ} (ht : t ≤ T) :
    (∫⁻ ω : S.Ω, ENNReal.ofReal (S.costToGo P.dpOptPolicy t ω) ∂S.prob) =
      ∫⁻ ω : S.Ω, ENNReal.ofReal
        (P.dpValueCoeff t (S.remBudget P.dpOptPolicy.attn ω t) (S.factor ω t) *
          S.statePath P.dpOptPolicy ω t ^ 2) ∂S.prob :=
  S.dpOptPolicy_costToGo_induction (T - t) t ht rfl

/-- Unconditional `ENNReal` lower bound over general history-adapted policies: every
$(\mathcal{F}_t, \mathcal{F}_{t+})$-adapted policy `apol : AdaptedPolicy S` incurs expected cost
at least $h_0(\Lambda_0, \bm{f}_0) x_0^2$. -/
theorem lintegral_ofReal_dpValueCoeff_le_adaptedTotalCost [HasPosDefPostReturnCov P]
    (apol : AdaptedPolicy S) :
    ENNReal.ofReal (P.dpValueCoeff 0 P.lambda0 P.f0 * P.x0 ^ 2) ≤
      ∫⁻ ω : S.Ω, ENNReal.ofReal (S.adaptedTotalCost apol.attn apol.ctrl ω) ∂S.prob := by
  simpa [S.adaptedRemBudget_zero, S.factor_zero, S.adaptedStatePath_zero,
    S.adaptedCostToGo_zero] using
    S.adaptedCostToGo_bellman_le apol T 0 (Nat.zero_le T) (Nat.sub_zero T)

/-- Unconditional `ENNReal` lower bound: every admissible policy incurs expected cost at least
$h_0(\Lambda_0, \bm{f}_0) x_0^2$. -/
theorem lintegral_ofReal_dpValueCoeff_le_totalCost [HasPosDefPostReturnCov P]
    (pol : AdmissiblePolicy n k T) :
    ENNReal.ofReal (P.dpValueCoeff 0 P.lambda0 P.f0 * P.x0 ^ 2) ≤
      ∫⁻ ω : S.Ω, ENNReal.ofReal (S.totalCost pol ω) ∂S.prob := by
  simpa only [S.toAdaptedPolicy_attn, S.toAdaptedPolicy_ctrl,
    S.adaptedTotalCost_toAdapted_eq pol] using
    S.lintegral_ofReal_dpValueCoeff_le_adaptedTotalCost (S.toAdaptedPolicy pol)

/-- Exact `ENNReal` total cost identity for `P.dpOptPolicy`. -/
theorem lintegral_ofReal_totalCost_dpOptPolicy [HasPosDefPostReturnCov P] :
    (∫⁻ ω : S.Ω, ENNReal.ofReal (S.totalCost P.dpOptPolicy ω) ∂S.prob) =
      ENNReal.ofReal (P.dpValueCoeff 0 P.lambda0 P.f0 * P.x0 ^ 2) := by
  simpa [S.remBudget_zero, S.factor_zero, S.statePath_zero, S.costToGo_zero] using
    S.dpOptPolicy_costToGo_eq (Nat.zero_le T)

/-- Bochner integrability of the finite-horizon total cost under `P.dpOptPolicy`. -/
theorem integrable_totalCost_dpOptPolicy [HasPosDefPostReturnCov P] :
    Integrable (S.totalCost P.dpOptPolicy) S.prob := by
  refine ⟨(S.measurable_totalCost P.dpOptPolicy).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun ω : S.Ω ↦ ‖S.totalCost P.dpOptPolicy ω‖ₑ) =
      fun ω ↦ ENNReal.ofReal (S.totalCost P.dpOptPolicy ω) from funext fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (S.totalCost_nonneg P.dpOptPolicy ω)],
    S.lintegral_ofReal_totalCost_dpOptPolicy]
  exact ENNReal.ofReal_lt_top

/-- Exact optimal Bochner expected cost identity
$J_0(x_0, \Lambda_0, \bm{f}_0) = h_0(\Lambda_0, \bm{f}_0) x_0^2$. -/
theorem integral_totalCost_dpOptPolicy [HasPosDefPostReturnCov P] :
    ∫ ω : S.Ω, S.totalCost P.dpOptPolicy ω ∂S.prob =
      P.dpValueCoeff 0 P.lambda0 P.f0 * P.x0 ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (S.totalCost_nonneg P.dpOptPolicy))
      (S.measurable_totalCost P.dpOptPolicy).aestronglyMeasurable,
    S.lintegral_ofReal_totalCost_dpOptPolicy,
    ENNReal.toReal_ofReal (mul_nonneg (P.dpValueCoeff_pos 0 P.lambda0 P.f0).le (sq_nonneg _))]

/-- Global Bellman optimality among all integrable $(\mathcal{F}_t, \mathcal{F}_{t+})$-adapted
policies `apol : AdaptedPolicy S`. -/
theorem integral_totalCost_dpOptPolicy_le_adapted [HasPosDefPostReturnCov P]
    (apol : AdaptedPolicy S)
    (hInt : Integrable (S.adaptedTotalCost apol.attn apol.ctrl) S.prob) :
    ∫ ω : S.Ω, S.totalCost P.dpOptPolicy ω ∂S.prob ≤
      ∫ ω : S.Ω, S.adaptedTotalCost apol.attn apol.ctrl ω ∂S.prob := by
  have hfin : (∫⁻ ω : S.Ω, ENNReal.ofReal (S.adaptedTotalCost apol.attn apol.ctrl ω) ∂S.prob) <
      ⊤ := by
    rw [show (fun ω : S.Ω ↦ ENNReal.ofReal (S.adaptedTotalCost apol.attn apol.ctrl ω)) =
        fun ω ↦ ‖S.adaptedTotalCost apol.attn apol.ctrl ω‖ₑ from funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (S.adaptedTotalCost_nonneg apol.attn apol.ctrl ω)]]
    exact hInt.2
  rw [S.integral_totalCost_dpOptPolicy, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (S.adaptedTotalCost_nonneg apol.attn apol.ctrl))
      (S.measurable_adaptedTotalCost apol).aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (mul_nonneg (P.dpValueCoeff_pos 0 P.lambda0 P.f0).le (sq_nonneg _))]
  exact ENNReal.toReal_mono hfin.ne (S.lintegral_ofReal_dpValueCoeff_le_adaptedTotalCost apol)

/-- Global Bellman optimality among all integrable admissible policies:
$\mathbb{E}[J(P.\mathrm{dpOptPolicy})] \le \mathbb{E}[J(\mathrm{pol})]$. -/
theorem integral_totalCost_dpOptPolicy_le [HasPosDefPostReturnCov P]
    (pol : AdmissiblePolicy n k T) (hInt : Integrable (S.totalCost pol) S.prob) :
    ∫ ω : S.Ω, S.totalCost P.dpOptPolicy ω ∂S.prob ≤ ∫ ω : S.Ω, S.totalCost pol ω ∂S.prob := by
  have hEq : S.adaptedTotalCost (S.toAdaptedPolicy pol).attn (S.toAdaptedPolicy pol).ctrl =
      S.totalCost pol := funext (S.adaptedTotalCost_toAdapted_eq pol)
  simpa only [hEq] using
    S.integral_totalCost_dpOptPolicy_le_adapted (S.toAdaptedPolicy pol) (hEq.symm ▸ hInt)

end GaussianShockSpace

end BellmanVerification

section ZeroAttentionBenchmark

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Zero-attention feedback control policy $\bm{u}_{t+}^C(x_t, \bm{f}_t)$ when no attention
resources are allocated. -/
noncomputable def noAttentionCtrl (t : Fin T) (x : ℝ) (f : Fin k → ℝ) : Fin n → ℝ :=
  (-x) • ((P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) 0 f 0 0)⁻¹ *ᵥ
    P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) 0 f 0 0)

/-- Definitional unfolding of `noAttentionCtrl`. -/
lemma noAttentionCtrl_eq (t : Fin T) (x : ℝ) (f : Fin k → ℝ) :
    P.noAttentionCtrl t x f = (-x) • ((P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) 0 f 0 0)⁻¹ *ᵥ
      P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) 0 f 0 0) := by rfl

/-- Constant zero attention policy $\bm{\lambda}_t \equiv 0$. -/
def noAttentionAttnPolicy (k T : ℕ) : AttentionPolicy k T where
  alloc := fun _ _ _ ↦ 0
  measurable_alloc := fun _ ↦ measurable_const
  mem_simplex := fun _ _ hΛ _ ↦
    ⟨fun _ ↦ le_rfl, by simpa only [Pi.zero_apply, Finset.sum_const_zero] using hΛ⟩

/-- Stagewise allocation of `noAttentionAttnPolicy` is identically zero. -/
@[simp] lemma noAttentionAttnPolicy_alloc (k T : ℕ) (t : Fin T) (Λ : ℝ) (f : Fin k → ℝ) :
    (noAttentionAttnPolicy k T).alloc t Λ f = 0 := by rfl

/-- Borel measurability of `noAttentionCtrl` on the stage state-observation tuple. -/
lemma measurable_noAttentionCtrl [HasPosDefPostReturnCov P] (t : Fin T) :
    Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.noAttentionCtrl t z.1.1.1 z.1.2) := by
  let qMap : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) →
      ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) := fun z ↦ (((0, z.1.2), 0), 0)
  have hq : Measurable qMap :=
    ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
      measurable_const).prodMk measurable_const
  rw [show (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.noAttentionCtrl t z.1.1.1 z.1.2) = fun z ↦ (-z.1.1.1) •
      ((P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) (qMap z).1.2 (qMap z).1.1.2 (qMap z).2
          (max 0 ((qMap z).1.1.1 - ∑ j, (qMap z).1.2 j)))⁻¹ *ᵥ
        P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) (qMap z).1.2 (qMap z).1.1.2 (qMap z).2
          (max 0 ((qMap z).1.1.1 - ∑ j, (qMap z).1.2 j))) from
    funext fun z ↦ by simp [noAttentionCtrl_eq, qMap]]
  exact P.measurable_ctrlFormula t hq

/-- Admissible zero-attention policy pair with zero attention allocation and signal-independent
feedback control. -/
noncomputable def noAttentionPolicy [HasPosDefPostReturnCov P] : AdmissiblePolicy n k T where
  attn := noAttentionAttnPolicy k T
  ctrl := fun t x _ f _ ↦ P.noAttentionCtrl t x f
  measurable_ctrl := P.measurable_noAttentionCtrl

/-- Attention component of `noAttentionPolicy`. -/
@[simp] lemma noAttentionPolicy_attn [HasPosDefPostReturnCov P] :
    P.noAttentionPolicy.attn = noAttentionAttnPolicy k T := by rfl

/-- Control component of `noAttentionPolicy`. -/
@[simp] lemma noAttentionPolicy_ctrl [HasPosDefPostReturnCov P] (t : Fin T) (x Λ : ℝ)
    (f sNorm : Fin k → ℝ) :
    P.noAttentionPolicy.ctrl t x Λ f sNorm = P.noAttentionCtrl t x f := by rfl

/-- At zero attention allocation, the Kalman signal gain vanishes. -/
@[simp] lemma signalGain_zero : P.signalGain 0 = 0 := by
  have hH : signalObsMat P.theta 0 = 0 := by
    ext i j; by_cases hij : i = j <;> simp [signalObsMat_def, hij]
  simp [signalGain_def, kalmanFilterGain_def, hH]

/-- At zero attention allocation, the posterior factor law equals the prior Gaussian law. -/
@[simp] lemma postFactorLaw_zero (f sNorm : Fin k → ℝ) :
    P.postFactorLaw 0 f sNorm =
      multivariateGaussian (WithLp.toLp 2 (P.priorFactorMean f)) P.sigmaEta := by
  simp [postFactorLaw_def, postFactorMean_def, P.signalGain_zero]

/-- When the remaining attention budget is zero, the optimal stagewise allocation is zero. -/
@[simp] lemma dpOptAttnAlloc_zero [HasPosDefPostReturnCov P] (t : Fin T) (f : Fin k → ℝ) :
    P.dpOptAttnAlloc t 0 f = 0 := by
  have hmem := P.dpOptAttnAlloc_mem_simplex t le_rfl f
  have hsum : ∑ j : Fin k, P.dpOptAttnAlloc t 0 f j = 0 :=
    le_antisymm hmem.2 (Finset.sum_nonneg fun j _ ↦ hmem.1 j)
  ext j; exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hmem.1 i).mp hsum j (Finset.mem_univ j)

/-- Specialization of the optimal feedback control to zero remaining attention budget $\Lambda = 0$:
`dpOptCtrl` reduces to the signal-independent no-attention control `noAttentionCtrl`. -/
theorem dpOptCtrl_zero_eq_noAttentionCtrl [HasPosDefPostReturnCov P]
    (t : Fin T) (x : ℝ) (f sNorm : Fin k → ℝ) :
    P.dpOptCtrl t x 0 f sNorm = P.noAttentionCtrl t x f := by
  have hM22 : P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) 0 f sNorm 0 =
      P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) 0 f 0 0 := by
    simp only [dpGainMatrix_def, dpReturnSecondMoment_def, P.postFactorLaw_zero]
  have hm1 : P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) 0 f sNorm 0 =
      P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) 0 f 0 0 := by
    simp only [dpCrossVec_def, dpReturnFirstMoment_def, P.postFactorLaw_zero]
  have hsum0 : max (0 : ℝ) (0 - ∑ j : Fin k, (0 : Fin k → ℝ) j) = 0 := by simp
  rw [dpOptCtrl_eq, noAttentionCtrl_eq, P.dpOptAttnAlloc_zero t f]; dsimp only
  rw [hsum0, hM22, hm1]

end AttentionLQProblem

namespace GaussianShockSpace

open AttentionLQProblem

variable {n k T : ℕ} {P : AttentionLQProblem n k T} (S : GaussianShockSpace P)

/-- Under zero initial attention budget $\Lambda_0 = 0$, the remaining attention budget vanishes at
every period. -/
lemma remBudget_eq_zero_of_lambda0 (h0 : P.lambda0 = 0) (π : AttentionPolicy k T) (ω : S.Ω)
    (t : ℕ) : S.remBudget π ω t = 0 :=
  le_antisymm (by rw [← h0]; exact S.remBudget_le_lambda0 π ω t) (S.remBudget_nonneg π ω t)

private lemma totalCost_noAttentionPolicy_eq_dpOptPolicy [HasPosDefPostReturnCov P]
    (h0 : P.lambda0 = 0) :
    S.totalCost P.noAttentionPolicy = S.totalCost P.dpOptPolicy := by
  have hdp_ctrl : P.dpOptPolicy.ctrl = P.dpOptCtrl := by rw [P.dpOptPolicy_def]
  have hpath : ∀ (ω : S.Ω) {t : ℕ}, t ≤ T →
      S.statePath P.noAttentionPolicy ω t = S.statePath P.dpOptPolicy ω t := by
    intro ω t htT; induction t with
    | zero => rw [S.statePath_zero, S.statePath_zero]
    | succ t ih =>
      have ht : t < T := Nat.lt_of_succ_le htT
      rw [S.statePath_succ _ ω ht, S.statePath_succ _ ω ht, ih (Nat.le_of_lt ht),
        policyCtrl_def, policyCtrl_def, P.noAttentionPolicy_ctrl, hdp_ctrl,
        ih (Nat.le_of_lt ht), S.remBudget_eq_zero_of_lambda0 h0 P.dpOptPolicy.attn ω t]
      exact congrArg (fun u ↦ P.a ⟨t, ht⟩ * S.statePath P.dpOptPolicy ω t +
          S.returnVec ⟨t, ht⟩ ω ⬝ᵥ u)
        (P.dpOptCtrl_zero_eq_noAttentionCtrl ⟨t, ht⟩ _ _ _).symm
  ext ω; simp only [totalCost_def, hpath ω le_rfl]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [policyCtrl_def, policyCtrl_def, P.noAttentionPolicy_ctrl, hdp_ctrl,
    hpath ω (Nat.le_of_lt t.isLt), S.remBudget_eq_zero_of_lambda0 h0 P.dpOptPolicy.attn ω t.1]
  exact congrArg (P.stageCost t · (S.statePath P.dpOptPolicy ω t.1))
    (P.dpOptCtrl_zero_eq_noAttentionCtrl t _ _ _).symm

/-- Zero-attention Bellman optimality over general $(\mathcal{F}_t, \mathcal{F}_{t+})$-adapted
policies when $\Lambda_0 = 0$: the signal-independent policy `P.noAttentionPolicy` achieves the
exact optimal expected cost $h_0(0, \bm{f}_0) x_0^2$ and minimizes expected finite-horizon cost
over all integrable adapted policies `apol : AdaptedPolicy S`. -/
theorem integral_totalCost_noAttention_adapted [HasPosDefPostReturnCov P] (h0 : P.lambda0 = 0) :
    Integrable (S.totalCost P.noAttentionPolicy) S.prob ∧
      (∫ ω : S.Ω, S.totalCost P.noAttentionPolicy ω ∂S.prob =
        P.dpValueCoeff 0 0 P.f0 * P.x0 ^ 2) ∧
      (∀ apol : AdaptedPolicy S,
        Integrable (S.adaptedTotalCost apol.attn apol.ctrl) S.prob →
        ∫ ω : S.Ω, S.totalCost P.noAttentionPolicy ω ∂S.prob ≤
          ∫ ω : S.Ω, S.adaptedTotalCost apol.attn apol.ctrl ω ∂S.prob) := by
  rw [S.totalCost_noAttentionPolicy_eq_dpOptPolicy h0, ← h0]
  exact ⟨S.integrable_totalCost_dpOptPolicy, S.integral_totalCost_dpOptPolicy,
    fun apol hInt ↦ S.integral_totalCost_dpOptPolicy_le_adapted apol hInt⟩

/-- Zero-attention Bellman optimality when $\Lambda_0 = 0$: the signal-independent policy
`P.noAttentionPolicy` achieves the exact optimal expected cost $h_0(0, \bm{f}_0) x_0^2$ and
minimizes expected finite-horizon cost over all integrable admissible policies. -/
theorem integral_totalCost_noAttention [HasPosDefPostReturnCov P] (h0 : P.lambda0 = 0) :
    Integrable (S.totalCost P.noAttentionPolicy) S.prob ∧
      (∫ ω : S.Ω, S.totalCost P.noAttentionPolicy ω ∂S.prob =
        P.dpValueCoeff 0 0 P.f0 * P.x0 ^ 2) ∧
      (∀ pol : AdmissiblePolicy n k T, Integrable (S.totalCost pol) S.prob →
        ∫ ω : S.Ω, S.totalCost P.noAttentionPolicy ω ∂S.prob ≤
          ∫ ω : S.Ω, S.totalCost pol ω ∂S.prob) := by
  rw [S.totalCost_noAttentionPolicy_eq_dpOptPolicy h0, ← h0]
  exact ⟨S.integrable_totalCost_dpOptPolicy, S.integral_totalCost_dpOptPolicy,
    fun pol hInt ↦ S.integral_totalCost_dpOptPolicy_le pol hInt⟩

end GaussianShockSpace

end ZeroAttentionBenchmark

end Papers.arxiv_2403_18528
