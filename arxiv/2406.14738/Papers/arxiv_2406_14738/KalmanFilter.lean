module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v1),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14738.ErgodicAndSGD

/-!
# Unbiased Kalman Filter

This module formalizes the mathematical properties of the online unbiased Kalman filter in
Section 4 of Jan Albrecht and Sebastian Reich, *Parameter estimation for partially observed
second-order diffusion processes* (`arXiv:2406.14738v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_14738.unbiasedKalmanGain_eq`,
  `Papers.arxiv_2406_14738.unbiasedKalmanGain_mul_innovCov`,
  `Papers.arxiv_2406_14738.unbiasedKalmanCovStep_eq_sub`: explicit Kalman gain matrix formula,
  defining gain-innovation linear equation, and covariance subtraction step.
* `Papers.arxiv_2406_14738.unbiasedKalmanGain_eq_covStep_mul_transpose`,
  `Papers.arxiv_2406_14738.unbiasedKalmanMeanStep_eq_covStep_mul_transpose`: precision-scaled
  representations $K_n = \frac{\tau}{\sigma}\Sigma_{n+1} H_n^\top$ and
  $m_{n+1} = m_n + \frac{1}{\sigma}\Sigma_{n+1} H_n^\top \Delta I_{n+2}(m_n)$, showing how the
  posterior covariance implicitly replaces the SGD learning rate.
* `Papers.arxiv_2406_14738.posDef_unbiasedKalmanCovStep`,
  `Papers.arxiv_2406_14738.posDef_unbiasedKalmanRun_snd`: single-step and inductive preservation
  of positive definiteness along `unbiasedKalmanRun`.
* `Papers.arxiv_2406_14738.inv_unbiasedKalmanRun_snd_eq`,
  `Papers.arxiv_2406_14738.unbiasedKalmanRun_cov_quad_le_of_empFisher`,
  `Papers.arxiv_2406_14738.unbiasedKalmanRun_cov_unit_le_of_empFisher`,
  `Papers.arxiv_2406_14738.unbiasedKalmanRun_cov_eigenvalues_le_of_empFisher`,
  `Papers.arxiv_2406_14738.unbiasedKalmanRun_cov_decay_of_tendsto_fisherInfo`: closed-form
  posterior precision matrix $\Sigma_{1+k}^{-1} = \Sigma_{\mathrm{prior}}^{-1} +
  \frac{\tau}{\sigma}\sum_{j=0}^{k-1} H_{1+j}^\top H_{1+j}$, $1 / t_k$ covariance eigenvalue
  (singular value) decay under uniform positive lower bounds on the empirical Fisher information,
  and its derivation from nonsingular ergodic `fisherInfoMatrix` plus empirical convergence.
* `Papers.arxiv_2406_14738.unbiasedKalmanGain_smul_inv_one`,
  `Papers.arxiv_2406_14738.unbiasedKalmanMeanStep_smul_inv_one`,
  `Papers.arxiv_2406_14738.unbiasedKalmanCovStep_smul_inv_one`,
  `Papers.arxiv_2406_14738.unbiasedKalmanRun_smul_inv_one`: invariance of the mean trajectory
  and $\sigma^{-1}$-scaling of the covariance trajectory when absorbing unknown $\sigma$ into the
  prior covariance and setting $\sigma = 1$.
* `Papers.arxiv_2406_14738.exists_kalmanGain_transpose_typo_counterexample`: concrete
  $2 \times 2$ counterexample to the literal transpose order inside the innovation covariance
  written in the source paper.

## Source correspondence

* `draft_v1.tex`, Section 4 (`\label{sec:Kalman}`, lines 312–337): Eqs. (36)–(37) unbiased
  Kalman filter recursion, posterior precision summation, $1 / t_n$ covariance decay under
  ergodicity and non-singular Fisher information, and $\sigma$-absorption invariance.

## Formalization Notes

* In `draft_v1.tex` lines 328–331 (`\label{eq:gain}`, Eq. (37)), the gain formula writes
  $K_n := \Sigma_n F(X_{t_n}^\dagger, \tilde U_n)^{\mathrm{T}}
  (F(X_{t_n}^\dagger, \tilde U_n)^{\mathrm{T}} \Sigma_n F(X_{t_n}^\dagger, \tilde U_n) +
  \frac{\sigma}{\tau} I)^{-1}$.
  Since $H_n = F(X_{t_n}^\dagger, \tilde U_n) \in \mathbb{R}^{d \times d_\theta}$ and
  $\Sigma_n \in \mathbb{R}^{d_\theta \times d_\theta}$, the innovation covariance is
  $H_n \Sigma_n H_n^{\mathrm{T}} + \frac{\sigma}{\tau} I_d \in \mathbb{R}^{d \times d}$; the
  transposed order $H_n^{\mathrm{T}} \Sigma_n H_n$ is dimensionally incompatible when
  $d \ne d_\theta$ and violates the defining gain equation even when $d = d_\theta = 2$
  (`exists_kalmanGain_transpose_typo_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped BigOperators Real InnerProductSpace Topology

namespace Papers.arxiv_2406_14738

private lemma posDef_smul_one {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (r • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hr

private lemma inv_smul_one {d : ℕ} {r : ℝ} (hr : r ≠ 0) :
    (r • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = r⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hr, one_mul, one_smul]

private lemma isUnit_unbiasedKalmanInnovCov {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) {covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : covMat.PosSemidef) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    IsUnit (H * covMat * Hᵀ + (σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [← ProbabilityTheory.kalmanInnovCov_def]
  exact ProbabilityTheory.isUnit_kalmanInnovCov H hCov (posDef_smul_one (div_pos hσ hτ))

/-- Explicit matrix formula
$K_n = \Sigma_n H_n^\top (H_n \Sigma_n H_n^\top + \frac{\sigma}{\tau} I_d)^{-1}$ for
`unbiasedKalmanGain` with dimensionally consistent transpose order. -/
theorem unbiasedKalmanGain_eq {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    (σ τ : ℝ) :
    unbiasedKalmanGain H covMat σ τ =
      covMat * Hᵀ * (H * covMat * Hᵀ + (σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ := by
  rw [unbiasedKalmanGain_def, ProbabilityTheory.kalmanFilterGain_def]

/-- Defining linear equation
$K_n (H_n \Sigma_n H_n^\top + \frac{\sigma}{\tau} I_d) = \Sigma_n H_n^\top$ satisfied by
`unbiasedKalmanGain` whenever $\Sigma_n \succeq 0$, $\sigma > 0$, and $\tau > 0$. -/
theorem unbiasedKalmanGain_mul_innovCov {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) {covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : covMat.PosSemidef) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    unbiasedKalmanGain H covMat σ τ *
        (H * covMat * Hᵀ + (σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      covMat * Hᵀ := by
  rw [unbiasedKalmanGain_def, ← ProbabilityTheory.kalmanInnovCov_def]
  refine ProbabilityTheory.kalmanFilterGain_mul_kalmanInnovCov H ?_
  rw [ProbabilityTheory.kalmanInnovCov_def]
  exact isUnit_unbiasedKalmanInnovCov H hCov hσ hτ

/-- Expanded subtraction form $\Sigma_{n+1} = \Sigma_n - K_n H_n \Sigma_n$ of
`unbiasedKalmanCovStep`. -/
theorem unbiasedKalmanCovStep_eq_sub {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    (σ τ : ℝ) :
    unbiasedKalmanCovStep H covMat σ τ =
      covMat - unbiasedKalmanGain H covMat σ τ * H * covMat := by
  rw [unbiasedKalmanCovStep_def, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub,
    unbiasedKalmanGain_def]

/-- Posterior-covariance expression
$K_n = \frac{\tau}{\sigma} \Sigma_{n+1} H_n^\top$ for `unbiasedKalmanGain` when
$\Sigma_n \succeq 0$, $\sigma > 0$, and $\tau > 0$. -/
theorem unbiasedKalmanGain_eq_covStep_mul_transpose {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) {covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : covMat.PosSemidef) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    unbiasedKalmanGain H covMat σ τ =
      (τ / σ) • (unbiasedKalmanCovStep H covMat σ τ * Hᵀ) := by
  rw [unbiasedKalmanGain_def, unbiasedKalmanCovStep_def,
    ProbabilityTheory.kalmanFilterGain_eq_mul_inv H hCov (posDef_smul_one (div_pos hσ hτ)),
    inv_smul_one (div_ne_zero hσ.ne' hτ.ne'), inv_div, Matrix.mul_smul, Matrix.mul_one]

/-- Posterior-covariance learning-rate form
$m_{n+1} = m_n + \frac{1}{\sigma} \Sigma_{n+1} H_n^\top \Delta I_{n+2}(m_n)$ of
`unbiasedKalmanMeanStep`, showing that $\frac{1}{\sigma}\Sigma_{n+1}$ implicitly replaces the
scalar SGD learning rate $\alpha_{t_n}$. -/
theorem unbiasedKalmanMeanStep_eq_covStep_mul_transpose {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (n : ℤ)
    (m : EuclideanSpace ℝ (Fin d_θ)) {covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : covMat.PosSemidef) :
    let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
    unbiasedKalmanMeanStep f F X σ τ n m covMat =
      m + (1 / σ) • Matrix.toEuclideanLin (unbiasedKalmanCovStep H covMat σ τ * Hᵀ)
        (innovationDiscrete f F X τ (n + 2) m) := by
  intro H
  dsimp only [H]
  rw [unbiasedKalmanMeanStep_def, unbiasedKalmanGain_eq_covStep_mul_transpose _ hCov hσ hτ]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  congr 2
  field_simp

/-- Positive definiteness preservation for a single measurement update `unbiasedKalmanCovStep`
when $\Sigma \succ 0$, $\sigma > 0$, and $\tau > 0$. -/
theorem posDef_unbiasedKalmanCovStep {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) {covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : covMat.PosDef) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    (unbiasedKalmanCovStep H covMat σ τ).PosDef := by
  rw [unbiasedKalmanCovStep_def]
  exact ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef H hCov
    (posDef_smul_one (div_pos hσ hτ))

/-- Inductive positive definiteness preservation for the covariance sequence of `unbiasedKalmanRun`
when $\Sigma_{\mathrm{prior}} \succ 0$, $\sigma > 0$, and $\tau > 0$. -/
theorem posDef_unbiasedKalmanRun_snd {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) {cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : cov_prior.PosDef) (k : ℕ) :
    ((unbiasedKalmanRun f F X σ τ m_prior cov_prior k).2).PosDef := by
  induction k with
  | zero =>
    rw [unbiasedKalmanRun_zero]
    exact hCov
  | succ k ih =>
    rw [unbiasedKalmanRun_succ]
    exact posDef_unbiasedKalmanCovStep _ ih hσ hτ

/-- Closed-form posterior precision matrix after $k$ steps of `unbiasedKalmanRun`:
$\Sigma_{1+k}^{-1} = \Sigma_{\mathrm{prior}}^{-1} +
\frac{\tau}{\sigma} \sum_{j=0}^{k-1} H_{1+j}^\top H_{1+j}$. -/
theorem inv_unbiasedKalmanRun_snd_eq {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) {cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : cov_prior.PosDef) (k : ℕ) :
    ((unbiasedKalmanRun f F X σ τ m_prior cov_prior k).2)⁻¹ =
      cov_prior⁻¹ +
        (τ / σ) • ∑ j ∈ Finset.range k,
          let n : ℤ := (j : ℤ) + 1
          let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
          Hᵀ * H := by
  have hRpos : ((σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    posDef_smul_one (div_pos hσ hτ)
  have hRinv : ((σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (τ / σ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [inv_smul_one (div_ne_zero hσ.ne' hτ.ne'), inv_div]
  induction k with
  | zero =>
    rw [unbiasedKalmanRun_zero]
    simp
  | succ k ih =>
    have hPk : ((unbiasedKalmanRun f F X σ τ m_prior cov_prior k).2).PosDef :=
      posDef_unbiasedKalmanRun_snd f F X hσ hτ m_prior hCov k
    rw [unbiasedKalmanRun_succ]
    dsimp only
    rw [unbiasedKalmanCovStep_def,
      ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision _ hPk hRpos, ih, hRinv,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Finset.sum_range_succ, smul_add,
      add_assoc]

private lemma inv_le_scalar_of_posDef_sub_smul_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {r : ℝ} (hr : 0 < r)
    (hge : (B - r • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    (r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - B⁻¹).PosSemidef := by
  have hBinvB : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp hB.isUnit)
  have hBinvSymm : B⁻¹ᵀ = B⁻¹ := hB.inv.isHermitian.isSymm.eq
  let M : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) - r • B⁻¹
  have hident : r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - B⁻¹ =
      (B⁻¹)ᵀ * (B - r • (1 : Matrix (Fin n) (Fin n) ℝ)) * B⁻¹ + r⁻¹ • (Mᵀ * M) := by
    have h1 : (B⁻¹)ᵀ * (B - r • (1 : Matrix (Fin n) (Fin n) ℝ)) * B⁻¹ =
        B⁻¹ - r • (B⁻¹ * B⁻¹) := by
      rw [hBinvSymm, Matrix.mul_sub, Matrix.sub_mul, hBinvB, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hM : Mᵀ = M := by
      simp only [M, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hBinvSymm]
    have h2 : r⁻¹ • (Mᵀ * M) =
        r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - B⁻¹ - B⁻¹ + r • (B⁻¹ * B⁻¹) := by
      rw [hM]
      simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul,
        one_smul]
      abel
    rw [h1, h2]
    abel
  rw [hident]
  exact (hge.conjTranspose_mul_mul_same B⁻¹).add
    ((Matrix.posSemidef_conjTranspose_mul_self M).smul (inv_nonneg.mpr hr.le))

/-- Inverse-time $1 / t_k$ covariance decay rate: if the empirical Fisher information
matrix $\frac{1}{k}\sum_{j=0}^{k-1} H_{1+j}^\top H_{1+j}$ dominates $c I_{d_\theta}$ ($c > 0$)
in Loewner order, then $\langle v, \Sigma_{1+k} v \rangle \le \frac{\sigma}{c \cdot t_k} \|v\|^2$
for every $v \in \mathbb{R}^{d_\theta}$, where $t_k = k\tau$. -/
theorem unbiasedKalmanRun_cov_quad_le_of_empFisher {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ τ c : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hc : 0 < c)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) {cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : cov_prior.PosDef) {k : ℕ} (hk : 0 < k)
    (hemp :
      (((1 / (k : ℝ)) • ∑ j ∈ Finset.range k,
          let n : ℤ := (j : ℤ) + 1
          let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
          Hᵀ * H) - c • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)).PosSemidef)
    (v : EuclideanSpace ℝ (Fin d_θ)) :
    inner ℝ v
        (Matrix.toEuclideanLin (unbiasedKalmanRun f F X σ τ m_prior cov_prior k).2 v) ≤
      (σ / (c * sampleTime τ k)) * ‖v‖ ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let S : Matrix (Fin d_θ) (Fin d_θ) ℝ := ∑ j ∈ Finset.range k,
    let n : ℤ := (j : ℤ) + 1
    let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
    Hᵀ * H
  have hS : (S - (c * (k : ℝ)) • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)).PosSemidef := by
    have hsmul := hemp.smul hkpos.le
    have heq : (k : ℝ) • ((1 / (k : ℝ)) • S - c • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)) =
        S - (c * (k : ℝ)) • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) := by
      rw [smul_sub, smul_smul, mul_one_div_cancel hkpos.ne', one_smul, smul_smul,
        mul_comm (k : ℝ) c]
    rwa [heq] at hsmul
  let r : ℝ := (c * (k : ℝ) * τ) / σ
  have hr : 0 < r := div_pos (mul_pos (mul_pos hc hkpos) hτ) hσ
  let Pk : Matrix (Fin d_θ) (Fin d_θ) ℝ := (unbiasedKalmanRun f F X σ τ m_prior cov_prior k).2
  have hPk : Pk.PosDef := posDef_unbiasedKalmanRun_snd f F X hσ hτ m_prior hCov k
  have hPrec_ge : (Pk⁻¹ - r • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)).PosSemidef := by
    have hscaled := hS.smul (div_pos hτ hσ).le
    have hsplit : Pk⁻¹ - r • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) =
        cov_prior⁻¹ + (τ / σ) • (S - (c * (k : ℝ)) • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)) := by
      rw [inv_unbiasedKalmanRun_snd_eq f F X hσ hτ m_prior hCov k, smul_sub, smul_smul]
      have hcoeff : (τ / σ) * (c * (k : ℝ)) = r := by dsimp only [r]; ring
      rw [hcoeff]
      abel
    rw [hsplit]
    exact hCov.inv.posSemidef.add hscaled
  have hDiff : (r⁻¹ • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) - Pk).PosSemidef := by
    have hinv := inv_le_scalar_of_posDef_sub_smul_one hPk.inv hr hPrec_ge
    rwa [Matrix.nonsing_inv_nonsing_inv Pk (Pk.isUnit_iff_isUnit_det.mp hPk.isUnit)] at hinv
  have hquad := hDiff.dotProduct_mulVec_nonneg v.ofLp
  have hinner_diff : 0 ≤ inner ℝ v
      (Matrix.toEuclideanLin (r⁻¹ • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) - Pk) v) := by
    have heq : inner ℝ v
        (Matrix.toEuclideanLin (r⁻¹ • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) - Pk) v) =
        star v.ofLp ⬝ᵥ (r⁻¹ • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) - Pk) *ᵥ v.ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial, dotProduct,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
    rw [heq]
    exact hquad
  have hlin : inner ℝ v
      (Matrix.toEuclideanLin (r⁻¹ • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) - Pk) v) =
      r⁻¹ * ‖v‖ ^ 2 - inner ℝ v (Matrix.toEuclideanLin Pk v) := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_smul, LinearMap.smul_apply,
      inner_smul_right]
    have h1 : inner ℝ v (Matrix.toEuclideanLin (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) v) = ‖v‖ ^ 2 := by
      simp [Matrix.toEuclideanLin]
    rw [h1]
  dsimp only [Pk] at hinner_diff hlin
  have hrinv : r⁻¹ = σ / (c * sampleTime τ k) := by
    simp only [r, sampleTime_def, Int.cast_natCast]
    field_simp
  rw [hrinv] at hinner_diff hlin
  linarith

/-- Unit-vector specialization of `unbiasedKalmanRun_cov_quad_le_of_empFisher`: every Rayleigh
quotient of $\Sigma_{1+k}$ is bounded by $\sigma / (c t_k)$. -/
theorem unbiasedKalmanRun_cov_unit_le_of_empFisher {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ τ c : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hc : 0 < c)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) {cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : cov_prior.PosDef) {k : ℕ} (hk : 0 < k)
    (hemp :
      (((1 / (k : ℝ)) • ∑ j ∈ Finset.range k,
          let n : ℤ := (j : ℤ) + 1
          let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
          Hᵀ * H) - c • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)).PosSemidef)
    {v : EuclideanSpace ℝ (Fin d_θ)} (hv : ‖v‖ = 1) :
    inner ℝ v
        (Matrix.toEuclideanLin (unbiasedKalmanRun f F X σ τ m_prior cov_prior k).2 v) ≤
      σ / (c * sampleTime τ k) := by
  simpa [hv] using unbiasedKalmanRun_cov_quad_le_of_empFisher f F X hσ hτ hc m_prior hCov hk hemp v

/-- Positive definiteness and $1 / t_k$ upper bound for every eigenvalue (singular value) of the
posterior covariance matrix $\Sigma_{1+k}$ along `unbiasedKalmanRun` under uniform positive lower
bounds on the empirical Fisher information. -/
theorem unbiasedKalmanRun_cov_eigenvalues_le_of_empFisher {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ τ c : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hc : 0 < c)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) {cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : cov_prior.PosDef) {k : ℕ} (hk : 0 < k)
    (hemp :
      (((1 / (k : ℝ)) • ∑ j ∈ Finset.range k,
          let n : ℤ := (j : ℤ) + 1
          let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
          Hᵀ * H) - c • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)).PosSemidef)
    (i : Fin d_θ) :
    let hPk := posDef_unbiasedKalmanRun_snd f F X hσ hτ m_prior hCov k
    0 < hPk.isHermitian.eigenvalues i ∧
      hPk.isHermitian.eigenvalues i ≤ σ / (c * sampleTime τ k) := by
  intro hPk
  refine ⟨hPk.eigenvalues_pos i, ?_⟩
  let v := hPk.isHermitian.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hPk.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hq := unbiasedKalmanRun_cov_unit_le_of_empFisher f F X hσ hτ hc m_prior hCov hk hemp hv
  rw [hPk.isHermitian.eigenvalues_eq i]
  simpa [v, PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    mul_comm] using hq

private lemma exists_pos_sub_smul_one_posSemidef_of_posDef {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (G - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [S]⟩
  have hcont : Continuous
      (fun v : EuclideanSpace ℝ (Fin n) ↦ inner ℝ v (Matrix.toEuclideanLin G v)) :=
    continuous_id.inner (Matrix.toEuclideanLin G).continuous_of_finiteDimensional
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hne hcont.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀_mem
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  let c : ℝ := inner ℝ v₀ (Matrix.toEuclideanLin G v₀)
  have hc : 0 < c := by
    have hv₀' : v₀.ofLp ≠ 0 := fun h ↦ hv₀_ne (WithLp.ofLp_injective 2 (by simpa using h))
    simpa [c, PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      mul_comm] using hG.dotProduct_mulVec_pos hv₀'
  have hSymm : (G - c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      hG.isHermitian.isSymm.eq]
  refine ⟨c, hc, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hSymm, fun x ↦ ?_⟩⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  by_cases hv : v = 0
  · have hx : x = 0 := funext fun i ↦ congr_fun (congr_arg WithLp.ofLp hv) i
    simp [hx]
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hunit : ‖v‖⁻¹ • v ∈ S := by
      simp [S, norm_smul, inv_mul_cancel₀ hnv]
    have hmin : c ≤ inner ℝ (‖v‖⁻¹ • v) (Matrix.toEuclideanLin G (‖v‖⁻¹ • v)) :=
      hv₀_min hunit
    have hscale : inner ℝ (‖v‖⁻¹ • v) (Matrix.toEuclideanLin G (‖v‖⁻¹ • v)) =
        (‖v‖ ^ 2)⁻¹ * inner ℝ v (Matrix.toEuclideanLin G v) := by
      simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hscale] at hmin
    have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hnv
    have hmul := mul_le_mul_of_nonneg_left hmin hnv2.le
    rw [← mul_assoc, mul_inv_cancel₀ hnv2.ne', one_mul] at hmul
    have hinner : star x ⬝ᵥ (G - c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x =
        inner ℝ v (Matrix.toEuclideanLin G v) - c * ‖v‖ ^ 2 := by
      have h1 : inner ℝ v (Matrix.toEuclideanLin G v) = star x ⬝ᵥ G *ᵥ x := by
        simp [v, PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          mul_comm]
      have h2 : ‖v‖ ^ 2 = star x ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, dotProduct, Matrix.one_mulVec, Real.norm_eq_abs, sq]
      rw [h1, h2, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    linarith

private lemma tendsto_sum_zero_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Ergodic Fisher information $1 / t_k$ covariance decay along `unbiasedKalmanRun`: if the
population Fisher information matrix $\mathbb{E}_\mu[F^\top F]$ is $\mu$-integrable and
nonsingular (`IsUnit`), and the empirical averages
$\frac{1}{k}\sum_{j=0}^{k-1} H_{1+j}^\top H_{1+j}$ converge entrywise to
$\mathbb{E}_\mu[F^\top F]$ as $k \to \infty$, then there exists $c > 0$ such that eventually every
Rayleigh quotient and every eigenvalue (singular value) of $\Sigma_{1+k}$ is bounded by
$\sigma / (c \cdot t_k)$. -/
theorem unbiasedKalmanRun_cov_decay_of_tendsto_fisherInfo {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) {cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ}
    (hCov : cov_prior.PosDef)
    (hFF : ∀ i j, Integrable (fun z ↦ ((F z.1 z.2)ᵀ * F z.1 z.2) i j) μ)
    (hUnit : IsUnit (fisherInfoMatrix μ F))
    (htend : ∀ i j, Tendsto (fun k : ℕ ↦
      ((1 / (k : ℝ)) • ∑ j ∈ Finset.range k,
        let n : ℤ := (j : ℤ) + 1
        let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
        Hᵀ * H) i j) atTop (𝓝 (fisherInfoMatrix μ F i j))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, 0 < k ∧
      (∀ (v : EuclideanSpace ℝ (Fin d_θ)), ‖v‖ = 1 →
        inner ℝ v
            (Matrix.toEuclideanLin (unbiasedKalmanRun f F X σ τ m_prior cov_prior k).2 v) ≤
          σ / (c * sampleTime τ k)) ∧
      (∀ i : Fin d_θ,
        let hPk := posDef_unbiasedKalmanRun_snd f F X hσ hτ m_prior hCov k
        0 < hPk.isHermitian.eigenvalues i ∧
          hPk.isHermitian.eigenvalues i ≤ σ / (c * sampleTime τ k)) := by
  rcases Nat.eq_zero_or_pos d_θ with rfl | hd_θ
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine ⟨hk, fun v hv ↦ ?_, fun i ↦ Fin.elim0 i⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, norm_zero] at hv
    norm_num at hv
  · have hG : (fisherInfoMatrix μ F).PosDef := (posDef_fisherInfoMatrix_iff_isUnit hFF).mpr hUnit
    obtain ⟨c₀, hc₀, hGsub⟩ := exists_pos_sub_smul_one_posSemidef_of_posDef hd_θ hG
    let c : ℝ := c₀ / 2
    have hc : 0 < c := half_pos hc₀
    let Emp (k : ℕ) : Matrix (Fin d_θ) (Fin d_θ) ℝ :=
      (1 / (k : ℝ)) • ∑ j ∈ Finset.range k,
        let n : ℤ := (j : ℤ) + 1
        let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
        Hᵀ * H
    have hEmp_symm (k : ℕ) : (Emp k).IsSymm := by
      ext i j
      simp only [Emp, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.mul_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hErr_lim : Tendsto (fun k : ℕ ↦
        ∑ i : Fin d_θ, ∑ j : Fin d_θ, |Emp k i j - fisherInfoMatrix μ F i j|) atTop (𝓝 0) := by
      refine tendsto_sum_zero_atTop Finset.univ _ fun i _ ↦
        tendsto_sum_zero_atTop Finset.univ _ fun j _ ↦ ?_
      simpa only [sub_self, abs_zero] using
        ((htend i j).sub_const (fisherInfoMatrix μ F i j)).abs
    have hErr_ev : ∀ᶠ k : ℕ in atTop,
        ∑ i : Fin d_θ, ∑ j : Fin d_θ, |Emp k i j - fisherInfoMatrix μ F i j| ≤ c :=
      hErr_lim.eventually (Iic_mem_nhds hc)
    refine ⟨c, hc, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hErr_ev] with k hk hErr
    have hemp : (Emp k - c • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)).PosSemidef := by
      have hSymm : (Emp k - c • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_sub, (hEmp_symm k).eq]
        congr 1
        ext i j
        simp [Matrix.one_apply, eq_comm]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨Matrix.isHermitian_iff_isSymm.mpr hSymm, fun x ↦ ?_⟩
      let v : EuclideanSpace ℝ (Fin d_θ) := WithLp.toLp 2 x
      have hx_le (i : Fin d_θ) : |x i| ≤ ‖v‖ := by
        simpa [v, Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hdiff_le : |star x ⬝ᵥ (Emp k - fisherInfoMatrix μ F) *ᵥ x| ≤ c * ‖v‖ ^ 2 := by
        have hexp : star x ⬝ᵥ (Emp k - fisherInfoMatrix μ F) *ᵥ x =
            ∑ i : Fin d_θ, ∑ j : Fin d_θ,
              x i * (Emp k i j - fisherInfoMatrix μ F i j) * x j := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hexp]
        calc |∑ i : Fin d_θ, ∑ j : Fin d_θ, x i * (Emp k i j - fisherInfoMatrix μ F i j) * x j|
            ≤ ∑ i : Fin d_θ, |∑ j : Fin d_θ,
                x i * (Emp k i j - fisherInfoMatrix μ F i j) * x j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d_θ, ∑ j : Fin d_θ,
                |x i * (Emp k i j - fisherInfoMatrix μ F i j) * x j| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d_θ, ∑ j : Fin d_θ,
                |Emp k i j - fisherInfoMatrix μ F i j| * ‖v‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              calc |x i| * |Emp k i j - fisherInfoMatrix μ F i j| * |x j|
                  = |Emp k i j - fisherInfoMatrix μ F i j| * (|x i| * |x j|) := by ring
                _ ≤ |Emp k i j - fisherInfoMatrix μ F i j| * (‖v‖ * ‖v‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul (hx_le i) (hx_le j) (abs_nonneg _) (norm_nonneg _))
                      (abs_nonneg _)
                _ = |Emp k i j - fisherInfoMatrix μ F i j| * ‖v‖ ^ 2 := by rw [sq]
          _ = (∑ i : Fin d_θ, ∑ j : Fin d_θ, |Emp k i j - fisherInfoMatrix μ F i j|) * ‖v‖ ^ 2 := by
              simp_rw [← Finset.sum_mul]
          _ ≤ c * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hErr (sq_nonneg _)
      have hGquad := hGsub.dotProduct_mulVec_nonneg x
      have h1norm : star x ⬝ᵥ (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ) *ᵥ x = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, dotProduct, Matrix.one_mulVec, Real.norm_eq_abs, sq]
      have hsplit : star x ⬝ᵥ (Emp k - c • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)) *ᵥ x =
          star x ⬝ᵥ (fisherInfoMatrix μ F - c₀ • (1 : Matrix (Fin d_θ) (Fin d_θ) ℝ)) *ᵥ x +
            c * ‖v‖ ^ 2 + star x ⬝ᵥ (Emp k - fisherInfoMatrix μ F) *ᵥ x := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, h1norm, c]
        ring
      have hlb := (abs_le.mp hdiff_le).1
      linarith
    exact ⟨hk,
      fun _ hv ↦ unbiasedKalmanRun_cov_unit_le_of_empFisher f F X hσ hτ hc m_prior hCov hk hemp hv,
      fun i ↦ unbiasedKalmanRun_cov_eigenvalues_le_of_empFisher f F X hσ hτ hc m_prior hCov hk hemp
        i⟩

private lemma matrix_inv_smul {n : ℕ} {a : ℝ} (ha : a ≠ 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    (a • M)⁻¹ = a⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M
  · refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul,
      Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)]
  · have haM : ¬ IsUnit (a • M) := by
      intro hu
      apply hM
      rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff] at hu
      exact Ne.isUnit hu.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ ((a • M).isUnit_iff_isUnit_det.not.mp haM),
      Matrix.nonsing_inv_apply_not_isUnit _ (M.isUnit_iff_isUnit_det.not.mp hM), smul_zero]

/-- Invariance of `unbiasedKalmanGain` when absorbing $\sigma$ into $\sigma^{-1}\Sigma$ and
setting the filter noise scale to $1$. -/
theorem unbiasedKalmanGain_smul_inv_one {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) :
    unbiasedKalmanGain H (σ⁻¹ • covMat) 1 τ = unbiasedKalmanGain H covMat σ τ := by
  rw [unbiasedKalmanGain_eq, unbiasedKalmanGain_eq]
  have hS : H * (σ⁻¹ • covMat) * Hᵀ + (1 / τ) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      σ⁻¹ • (H * covMat * Hᵀ + (σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
    congr 2
    field_simp
  rw [hS, matrix_inv_smul (inv_ne_zero hσ), inv_inv, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσ, one_smul]

/-- Invariance of `unbiasedKalmanMeanStep` when absorbing $\sigma$ into $\sigma^{-1}\Sigma$ and
setting $\sigma = 1$. -/
theorem unbiasedKalmanMeanStep_smul_inv_one {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) (n : ℤ)
    (m : EuclideanSpace ℝ (Fin d_θ)) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ) :
    unbiasedKalmanMeanStep f F X 1 τ n m (σ⁻¹ • covMat) =
      unbiasedKalmanMeanStep f F X σ τ n m covMat := by
  rw [unbiasedKalmanMeanStep_def, unbiasedKalmanMeanStep_def,
    unbiasedKalmanGain_smul_inv_one _ _ hσ]

/-- Scaling $\tilde\Sigma_{n+1} = \sigma^{-1}\Sigma_{n+1}$ of `unbiasedKalmanCovStep` when absorbing
$\sigma$ into $\sigma^{-1}\Sigma$ and setting $\sigma = 1$. -/
theorem unbiasedKalmanCovStep_smul_inv_one {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) :
    unbiasedKalmanCovStep H (σ⁻¹ • covMat) 1 τ =
      σ⁻¹ • unbiasedKalmanCovStep H covMat σ τ := by
  rw [unbiasedKalmanCovStep_eq_sub, unbiasedKalmanCovStep_eq_sub,
    unbiasedKalmanGain_smul_inv_one _ _ hσ, Matrix.mul_smul, smul_sub]

/-- Unknown-$\sigma$ prior-absorption invariance across all steps of `unbiasedKalmanRun`:
initializing with $\tilde\Sigma_{\mathrm{prior}} = \sigma^{-1}\Sigma_{\mathrm{prior}}$ and setting
$\sigma = 1$ yields the exact same posterior mean sequence $m_{1+k}$ and scales the posterior
covariance sequence by $\tilde\Sigma_{1+k} = \sigma^{-1}\Sigma_{1+k}$. -/
theorem unbiasedKalmanRun_smul_inv_one {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) (cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    (k : ℕ) :
    (unbiasedKalmanRun f F X 1 τ m_prior (σ⁻¹ • cov_prior) k).1 =
        (unbiasedKalmanRun f F X σ τ m_prior cov_prior k).1 ∧
      (unbiasedKalmanRun f F X 1 τ m_prior (σ⁻¹ • cov_prior) k).2 =
        σ⁻¹ • (unbiasedKalmanRun f F X σ τ m_prior cov_prior k).2 := by
  induction k with
  | zero =>
    rw [unbiasedKalmanRun_zero, unbiasedKalmanRun_zero]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [unbiasedKalmanRun_succ, unbiasedKalmanRun_succ]
    dsimp only
    rw [ih.1, ih.2]
    exact ⟨unbiasedKalmanMeanStep_smul_inv_one f F X hσ τ _ _ _,
      unbiasedKalmanCovStep_smul_inv_one _ _ hσ τ⟩

/-- Counterexample showing that reversing the transpose order inside the innovation covariance of
the Kalman gain—forming $\Sigma H^\top (H^\top \Sigma H + \frac{\sigma}{\tau} I)^{-1}$ instead of
$\Sigma H^\top (H \Sigma H^\top + \frac{\sigma}{\tau} I)^{-1}$—differs from `unbiasedKalmanGain`
even when $d = d_\theta = 2$ with $\Sigma \succ 0$, $\sigma > 0$, and $\tau > 0$, and violates the
defining gain identity $K (H \Sigma H^\top + \frac{\sigma}{\tau} I) = \Sigma H^\top$. -/
theorem exists_kalmanGain_transpose_typo_counterexample :
    ∃ (covMat H : Matrix (Fin 2) (Fin 2) ℝ) (σ τ : ℝ),
      covMat.PosDef ∧ 0 < σ ∧ 0 < τ ∧
      let K_literal := covMat * Hᵀ * (Hᵀ * covMat * H + (σ / τ) • 1)⁻¹
      K_literal ≠ unbiasedKalmanGain H covMat σ τ ∧
      K_literal * (H * covMat * Hᵀ + (σ / τ) • 1) ≠ covMat * Hᵀ := by
  let covMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0
  have hCov : covMat.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [covMat], fun x hx ↦ ?_⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hquad : star x ⬝ᵥ covMat *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, covMat,
        Matrix.of_apply, Fin.isValue]
      norm_num; ring
    rw [hquad]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]
  let S_true : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 3 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  let S_true_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 / 3 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  let S_lit : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 3
  let S_lit_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 / 3
  have hS_true_eq : H * covMat * Hᵀ + ((1 : ℝ) / 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = S_true := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, covMat, S_true, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hS_lit_eq : Hᵀ * covMat * H + ((1 : ℝ) / 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = S_lit := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, covMat, S_lit, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hS_true_inv : S_true⁻¹ = S_true_inv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S_true, S_true_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_lit_inv : S_lit⁻¹ = S_lit_inv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S_lit, S_lit_inv, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨covMat, H, 1, 1, hCov, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · intro hEq
    rw [unbiasedKalmanGain_eq, hS_true_eq, hS_lit_eq, hS_true_inv, hS_lit_inv] at hEq
    have h00 := congr_fun (congr_fun hEq (0 : Fin 2)) (0 : Fin 2)
    simp [covMat, H, S_true_inv, S_lit_inv, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro hGainEq
    rw [hS_true_eq, hS_lit_eq, hS_lit_inv] at hGainEq
    have h00 := congr_fun (congr_fun hGainEq (0 : Fin 2)) (0 : Fin 2)
    simp [covMat, H, S_true, S_lit_inv, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Papers.arxiv_2406_14738
