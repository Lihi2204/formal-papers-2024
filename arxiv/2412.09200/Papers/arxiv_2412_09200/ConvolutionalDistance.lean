module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alexander Belyaev and Pierre-Alain Fayolle, "Accuracy Improvements for Convolutional and
   Differential Distance Function Approximations", arXiv:2412.09200 (v1),
   https://arxiv.org/abs/2412.09200. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Integral.LaplaceConcentration

/-!
# Convolutional Distance Function Estimation

Formalization of Section III (*Convolutional distance function estimation*) of Alexander Belyaev
and Pierre-Alain Fayolle, *Accuracy Improvements for Convolutional and Differential Distance
Function Approximations* (`arXiv:2412.09200v1`).

Given discrete samples $\{\varphi_k\}_{k \in S}$ or the boundary distance kernel
$p \mapsto \|x - p\|$ over the topological boundary $\partial\Omega = \mathrm{frontier}\,\Omega$ of
a nonempty bounded domain $\Omega$ in a proper nontrivial real normed space $E$, Section III studies
two exponential-convolution estimators of $\varphi^* = \min_{k \in S} \varphi_k$ and
$\mathrm{dist}(x, \partial\Omega)$:
- the logarithmic-convolution estimator (`Papers.arxiv_2412_09200.logConvApprox`,
`Papers.arxiv_2412_09200.boundaryLogConvDist`),
  which underestimates $\min_{k \in S} \varphi_k$ with an explicit $\log |S| / \lambda$ error bound
  in the discrete case and converges to $\mathrm{dist}(x, \partial\Omega)$ as $\lambda \to \infty$
  in the continuous boundary-integral case;
- the self-normalized soft-minimum estimator (`Papers.arxiv_2412_09200.softMinApprox`,
  `Papers.arxiv_2412_09200.boundarySoftMinDist`), which overestimates the minimum for all $\lambda
  \in
  \mathbb{R}$ (strictly whenever the distance kernel is non-constant), converges to the exact
  minimum as $\lambda \to \infty$ even when the closest boundary point is non-unique, and arises as
  minus the $\lambda$-derivative of the unnormalized log-partition function.

## Main declarations

- **Discrete convolutional minimum estimators (`Real`)**:
  - `Papers.arxiv_2412_09200.logConvApprox`, `Papers.arxiv_2412_09200.logConvApprox_def`,
  `Papers.arxiv_2412_09200.softMinApprox`, `Papers.arxiv_2412_09200.softMinApprox_def`:
    discrete LogConv and SoftMin estimators over any `Finset` together with empty, singleton, zero,
    constant, and shift-equivariance APIs.
  - `Papers.arxiv_2412_09200.logConvApprox_le_inf'`,
  `Papers.arxiv_2412_09200.inf'_sub_log_card_div_le_logConvApprox`,
    `Papers.arxiv_2412_09200.abs_logConvApprox_sub_inf'_le`,
    `Papers.arxiv_2412_09200.logConvApprox_lt_inf'`,
    `Papers.arxiv_2412_09200.isBigO_logConvApprox_sub_inf'_atTop`,
    `Papers.arxiv_2412_09200.tendsto_logConvApprox_atTop`:
    underestimation, $\log |S| / \lambda$ squeeze bounds, strict inequality for $|S| \ge 2$,
    $O(1 / \lambda)$ convergence rate, and $\lambda \to \infty$ limit.
  - `Papers.arxiv_2412_09200.inf'_le_softMinApprox`,
  `Papers.arxiv_2412_09200.softMinApprox_le_sup'`,
  `Papers.arxiv_2412_09200.inf'_lt_softMinApprox`,
    `Papers.arxiv_2412_09200.tendsto_softMinApprox_atTop`: overestimation, upper bound, strict
    overestimation for
    non-constant samples, and $\lambda \to \infty$ convergence of SoftMin.
  - `Papers.arxiv_2412_09200.logConvApprox_le_convex_comb_le_softMinApprox`,
    `Papers.arxiv_2412_09200.tendsto_convex_comb_softMinApprox_logConvApprox_atTop`:
    convex-combination sandwich and
    convergence for blended LogConv and SoftMin estimators.
  - `Papers.arxiv_2412_09200.hasDerivAt_neg_log_sum_exp`,
  `Papers.arxiv_2412_09200.deriv_neg_log_sum_exp`: logarithmic derivative
    identity relating SoftMin and the log-partition sum.
  - `Papers.arxiv_2412_09200.logConvApprox_univ_le_inf'`,
  `Papers.arxiv_2412_09200.inf'_sub_log_div_le_logConvApprox_univ`,
    `Papers.arxiv_2412_09200.logConvApprox_univ_lt_inf'`,
    `Papers.arxiv_2412_09200.tendsto_logConvApprox_univ_atTop`,
    `Papers.arxiv_2412_09200.inf'_le_softMinApprox_univ`,
    `Papers.arxiv_2412_09200.softMinApprox_univ_le_sup'`,
    `Papers.arxiv_2412_09200.inf'_lt_softMinApprox_univ`,
    `Papers.arxiv_2412_09200.tendsto_softMinApprox_univ_atTop`,
    `Papers.arxiv_2412_09200.hasDerivAt_neg_log_sum_exp_univ`,
    `Papers.arxiv_2412_09200.deriv_neg_log_sum_exp_univ`: direct
    `Fin (n + 1)` specializations.
- **Boundary distance geometry on real normed spaces (`EuclideanGeometry`)**:
  - `isCompact_frontier_of_isBounded`,
    `frontier_nonempty_of_nonempty_isBounded`,
    `exists_mem_frontier_norm_sub_eq_infDist`,
    `Papers.arxiv_2412_09200.infDist_frontier_eq_infDist_compl`,
    `Papers.arxiv_2412_09200.infDist_frontier_pos_of_isOpen`: boundary compactness, nonemptiness,
    nearest-point attainment, agreement with complement distance on $\Omega$, and strict interior
    positivity on bounded open domains.
- **Continuous boundary-integral convolutional estimators (`MeasureTheory`)**:
  - `Papers.arxiv_2412_09200.boundaryLogConvDist`,
  `Papers.arxiv_2412_09200.boundaryLogConvDist_def`,
    `Papers.arxiv_2412_09200.boundarySoftMinDist`,
    `Papers.arxiv_2412_09200.boundarySoftMinDist_def`: continuous
    boundary-integral LogConv and SoftMin distance estimators.
  - `Papers.arxiv_2412_09200.setIntegral_frontier_exp_neg_mul_norm_pos`,
    `Papers.arxiv_2412_09200.tendsto_boundaryLogConvDist_atTop`,
    `Papers.arxiv_2412_09200.infDist_le_boundarySoftMinDist`,
    `Papers.arxiv_2412_09200.infDist_lt_boundarySoftMinDist`,
    `Papers.arxiv_2412_09200.tendsto_boundarySoftMinDist_atTop`,
    `Papers.arxiv_2412_09200.tendsto_convex_comb_boundarySoftMinDist_boundaryLogConvDist_atTop`,
    `Papers.arxiv_2412_09200.hasDerivAt_neg_log_setIntegral_exp`,
    `Papers.arxiv_2412_09200.deriv_neg_log_setIntegral_exp`: partition-function positivity,
    $\lambda \to
    \infty$ convergence for arbitrary point $x$ (without uniqueness of nearest boundary points),
    overestimation and strict overestimation, blended convergence, and the continuous parametric
    logarithmic derivative identity.
- **Euclidean ball and sphere instantiation (`EuclideanGeometry`)**:
  - `Papers.arxiv_2412_09200.sphereSurfaceProbMeasure`,
    `Papers.arxiv_2412_09200.sphereSurfaceProbMeasure_def`,
    `Papers.arxiv_2412_09200.isProbabilityMeasure_sphereSurfaceProbMeasure`,
    `Papers.arxiv_2412_09200.sphereSurfaceProbMeasure_frontier_ball_lt_top`,
    `Papers.arxiv_2412_09200.hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball`,
    `Papers.arxiv_2412_09200.infDist_frontier_ball`,
    `Papers.arxiv_2412_09200.tendsto_boundaryLogConvDist_ball_atTop`,
    `Papers.arxiv_2412_09200.sub_norm_le_boundarySoftMinDist_ball`,
    `Papers.arxiv_2412_09200.sub_norm_lt_boundarySoftMinDist_ball_of_ne`,
    `Papers.arxiv_2412_09200.boundarySoftMinDist_ball_center`,
    `Papers.arxiv_2412_09200.tendsto_boundarySoftMinDist_ball_atTop`,
    `Papers.arxiv_2412_09200.deriv_neg_log_setIntegral_exp_ball`: concrete instantiation on
    `Metric.ball c R` ($R > 0$) in `EuclideanSpace ℝ (Fin (d + 2))`.

## Source correspondence

- `\label{eq:logConv}` (`distConv4arXiv.tex`, lines 148–156):
`Papers.arxiv_2412_09200.logConvApprox`,
  `Papers.arxiv_2412_09200.logConvApprox_le_inf'`,
  `Papers.arxiv_2412_09200.inf'_sub_log_card_div_le_logConvApprox`,
  `Papers.arxiv_2412_09200.abs_logConvApprox_sub_inf'_le`,
  `Papers.arxiv_2412_09200.logConvApprox_lt_inf'`,
  `Papers.arxiv_2412_09200.isBigO_logConvApprox_sub_inf'_atTop`,
  `Papers.arxiv_2412_09200.tendsto_logConvApprox_atTop`,
  `Papers.arxiv_2412_09200.logConvApprox_univ_le_inf'`,
  `Papers.arxiv_2412_09200.inf'_sub_log_div_le_logConvApprox_univ`,
  `Papers.arxiv_2412_09200.logConvApprox_univ_lt_inf'`,
  `Papers.arxiv_2412_09200.tendsto_logConvApprox_univ_atTop`.
- `\label{eq:softMin}` (`distConv4arXiv.tex`, lines 152–156):
`Papers.arxiv_2412_09200.softMinApprox`,
  `Papers.arxiv_2412_09200.inf'_le_softMinApprox`,
  `Papers.arxiv_2412_09200.softMinApprox_le_sup'`,
  `Papers.arxiv_2412_09200.inf'_lt_softMinApprox`,
  `Papers.arxiv_2412_09200.tendsto_softMinApprox_atTop`,
  `Papers.arxiv_2412_09200.inf'_le_softMinApprox_univ`,
  `Papers.arxiv_2412_09200.softMinApprox_univ_le_sup'`,
  `Papers.arxiv_2412_09200.inf'_lt_softMinApprox_univ`,
  `Papers.arxiv_2412_09200.tendsto_softMinApprox_univ_atTop`.
- Continuous boundary-integral convolutional transforms and blending (`distConv4arXiv.tex`,
  lines 158–166): `Papers.arxiv_2412_09200.logConvApprox_le_convex_comb_le_softMinApprox`,
  `Papers.arxiv_2412_09200.tendsto_convex_comb_softMinApprox_logConvApprox_atTop`,
  `isCompact_frontier_of_isBounded`,
  `frontier_nonempty_of_nonempty_isBounded`,
  `exists_mem_frontier_norm_sub_eq_infDist`,
  `Papers.arxiv_2412_09200.infDist_frontier_eq_infDist_compl`,
  `Papers.arxiv_2412_09200.infDist_frontier_pos_of_isOpen`,
  `Papers.arxiv_2412_09200.boundaryLogConvDist`,
  `Papers.arxiv_2412_09200.boundarySoftMinDist`,
  `Papers.arxiv_2412_09200.tendsto_boundaryLogConvDist_atTop`,
  `Papers.arxiv_2412_09200.infDist_le_boundarySoftMinDist`,
  `Papers.arxiv_2412_09200.infDist_lt_boundarySoftMinDist`,
  `Papers.arxiv_2412_09200.tendsto_boundarySoftMinDist_atTop`,
  `Papers.arxiv_2412_09200.tendsto_convex_comb_boundarySoftMinDist_boundaryLogConvDist_atTop`,
  `Papers.arxiv_2412_09200.hasDerivAt_neg_log_setIntegral_exp`,
  `Papers.arxiv_2412_09200.deriv_neg_log_setIntegral_exp`, and the concrete Euclidean ball/sphere
  theorems on
  `Metric.ball c R`.
- `\label{eq:dLogConv}` (`distConv4arXiv.tex`, lines 168–171):
`Papers.arxiv_2412_09200.hasDerivAt_neg_log_sum_exp`,
  `Papers.arxiv_2412_09200.deriv_neg_log_sum_exp`,
  `Papers.arxiv_2412_09200.hasDerivAt_neg_log_sum_exp_univ`,
  `Papers.arxiv_2412_09200.deriv_neg_log_sum_exp_univ`.

## Formalization Notes

None.
-/
@[expose] public section

open Asymptotics EuclideanGeometry Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

/-! ### Discrete LogConv and SoftMin Estimators -/

namespace Papers.arxiv_2412_09200

section DiscreteDefs

variable {ι : Type*}

/-- Discrete logarithmic-convolution minimum estimator
$-\frac{1}{\lambda} \log \sum_{k \in S} e^{-\lambda \varphi_k}$. -/
noncomputable def logConvApprox (S : Finset ι) (lam : ℝ) (φ : ι → ℝ) : ℝ :=
  -(1 / lam) * Real.log (∑ k ∈ S, Real.exp (-lam * φ k))

/-- Definitional unfolding of `Real.logConvApprox`. -/
theorem logConvApprox_def (S : Finset ι) (lam : ℝ) (φ : ι → ℝ) :
    logConvApprox S lam φ = -(1 / lam) * Real.log (∑ k ∈ S, Real.exp (-lam * φ k)) :=
  rfl

@[simp, grind =]
theorem logConvApprox_empty (lam : ℝ) (φ : ι → ℝ) : logConvApprox (∅ : Finset ι) lam φ = 0 := by
  simp [logConvApprox_def]

@[simp, grind =]
theorem logConvApprox_zero (S : Finset ι) (φ : ι → ℝ) : logConvApprox S 0 φ = 0 := by
  simp [logConvApprox_def]

/-- On a singleton `{i}` and for any nonzero parameter `lam`, `Real.logConvApprox` recovers `φ i`
exactly. -/
theorem logConvApprox_singleton (i : ι) {lam : ℝ} (hlam : lam ≠ 0) (φ : ι → ℝ) :
    logConvApprox {i} lam φ = φ i := by
  rw [logConvApprox_def, Finset.sum_singleton, Real.log_exp]
  field_simp [hlam]

/-- Shift equivariance of `Real.logConvApprox` for nonempty index sets and nonzero `lam`. -/
theorem logConvApprox_add_const {S : Finset ι} (hS : S.Nonempty) {lam : ℝ} (hlam : lam ≠ 0)
    (φ : ι → ℝ) (c : ℝ) :
    logConvApprox S lam (fun k ↦ φ k + c) = logConvApprox S lam φ + c := by
  have hsum_pos : 0 < ∑ k ∈ S, Real.exp (-lam * φ k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  have hfactor :
      ∑ k ∈ S, Real.exp (-lam * (φ k + c)) =
        (∑ k ∈ S, Real.exp (-lam * φ k)) * Real.exp (-lam * c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  rw [logConvApprox_def, logConvApprox_def, hfactor,
    Real.log_mul hsum_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hlam]
  ring

/-- Discrete self-normalized soft-minimum estimator
$\left(\sum_{k \in S} \varphi_k e^{-\lambda \varphi_k}\right) /
\left(\sum_{k \in S} e^{-\lambda \varphi_k}\right)$. -/
noncomputable def softMinApprox (S : Finset ι) (lam : ℝ) (φ : ι → ℝ) : ℝ :=
  (∑ k ∈ S, φ k * Real.exp (-lam * φ k)) / (∑ k ∈ S, Real.exp (-lam * φ k))

/-- Definitional unfolding of `Real.softMinApprox`. -/
theorem softMinApprox_def (S : Finset ι) (lam : ℝ) (φ : ι → ℝ) :
    softMinApprox S lam φ =
      (∑ k ∈ S, φ k * Real.exp (-lam * φ k)) / (∑ k ∈ S, Real.exp (-lam * φ k)) :=
  rfl

@[simp, grind =]
theorem softMinApprox_empty (lam : ℝ) (φ : ι → ℝ) : softMinApprox (∅ : Finset ι) lam φ = 0 := by
  simp [softMinApprox_def]

@[simp, grind =]
theorem softMinApprox_singleton (i : ι) (lam : ℝ) (φ : ι → ℝ) :
    softMinApprox {i} lam φ = φ i := by
  rw [softMinApprox_def, Finset.sum_singleton, Finset.sum_singleton,
    mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-- At `lam = 0`, `Real.softMinApprox` reduces to the unweighted arithmetic mean over `S`. -/
theorem softMinApprox_zero (S : Finset ι) (φ : ι → ℝ) :
    softMinApprox S 0 φ = (∑ k ∈ S, φ k) / S.card := by
  simp [softMinApprox_def]

/-- On a nonempty finite set, `Real.softMinApprox` reproduces any constant function. -/
theorem softMinApprox_const {S : Finset ι} (hS : S.Nonempty) (lam c : ℝ) :
    softMinApprox S lam (fun _ ↦ c) = c := by
  have hsum_pos : 0 < ∑ _k ∈ S, Real.exp (-lam * c) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  rw [softMinApprox_def, ← Finset.mul_sum, mul_div_cancel_right₀ _ hsum_pos.ne']

/-- Shift equivariance of `Real.softMinApprox` on any nonempty finite set and for all `lam : ℝ`. -/
theorem softMinApprox_add_const {S : Finset ι} (hS : S.Nonempty) (lam : ℝ) (φ : ι → ℝ) (c : ℝ) :
    softMinApprox S lam (fun k ↦ φ k + c) = softMinApprox S lam φ + c := by
  have hZ : 0 < ∑ k ∈ S, Real.exp (-lam * φ k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  have hden :
      ∑ k ∈ S, Real.exp (-lam * (φ k + c)) =
        (∑ k ∈ S, Real.exp (-lam * φ k)) * Real.exp (-lam * c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  have hnum :
      ∑ k ∈ S, (φ k + c) * Real.exp (-lam * (φ k + c)) =
        ((∑ k ∈ S, φ k * Real.exp (-lam * φ k)) + c * ∑ k ∈ S, Real.exp (-lam * φ k)) *
          Real.exp (-lam * c) := by
    rw [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (-lam * (φ k + c)) = Real.exp (-lam * φ k) * Real.exp (-lam * c) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    ring
  rw [softMinApprox_def, softMinApprox_def, hnum, hden,
    mul_div_mul_right _ _ (Real.exp_pos _).ne', add_div, mul_div_cancel_right₀ _ hZ.ne']

end DiscreteDefs

section DiscreteBoundsAndLimits

variable {ι : Type*}

/-- For any nonempty finite set `S` and `0 < lam`, `Real.logConvApprox S lam φ` underestimates the
minimum `S.inf' hS φ`. -/
theorem logConvApprox_le_inf' {S : Finset ι} (hS : S.Nonempty) {lam : ℝ} (hlam : 0 < lam)
    (φ : ι → ℝ) : logConvApprox S lam φ ≤ S.inf' hS φ := by
  obtain ⟨k₀, hk₀S, hk₀⟩ := S.exists_mem_eq_inf' hS φ
  have hle_sum : Real.exp (-lam * S.inf' hS φ) ≤ ∑ k ∈ S, Real.exp (-lam * φ k) := by
    rw [hk₀]
    exact Finset.single_le_sum (f := fun k ↦ Real.exp (-lam * φ k))
      (fun _ _ ↦ (Real.exp_pos _).le) hk₀S
  have hlog : -lam * S.inf' hS φ ≤ Real.log (∑ k ∈ S, Real.exp (-lam * φ k)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle_sum
  have hdiv : -(Real.log (∑ k ∈ S, Real.exp (-lam * φ k))) / lam ≤ S.inf' hS φ := by
    rw [div_le_iff₀ hlam]
    linarith
  rw [logConvApprox_def]
  linarith [show -(1 / lam) * Real.log (∑ k ∈ S, Real.exp (-lam * φ k)) =
    -(Real.log (∑ k ∈ S, Real.exp (-lam * φ k))) / lam by ring]

/-- Lower bound for `Real.logConvApprox`: for any nonempty finite set `S` and `0 < lam`,
`S.inf' hS φ - Real.log S.card / lam ≤ Real.logConvApprox S lam φ`. -/
theorem inf'_sub_log_card_div_le_logConvApprox {S : Finset ι} (hS : S.Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (φ : ι → ℝ) :
    S.inf' hS φ - Real.log S.card / lam ≤ logConvApprox S lam φ := by
  have hZ : 0 < ∑ k ∈ S, Real.exp (-lam * φ k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsum_le :
      ∑ k ∈ S, Real.exp (-lam * φ k) ≤ S.card * Real.exp (-lam * S.inf' hS φ) := by
    calc
      ∑ k ∈ S, Real.exp (-lam * φ k)
          ≤ ∑ _k ∈ S, Real.exp (-lam * S.inf' hS φ) := by
            refine Finset.sum_le_sum fun k hk ↦ Real.exp_le_exp.mpr ?_
            have hmin : S.inf' hS φ ≤ φ k := S.inf'_le φ hk
            nlinarith
      _ = S.card * Real.exp (-lam * S.inf' hS φ) := by simp
  have hlog :
      Real.log (∑ k ∈ S, Real.exp (-lam * φ k)) ≤
        Real.log S.card + (-lam * S.inf' hS φ) := by
    calc
      Real.log (∑ k ∈ S, Real.exp (-lam * φ k))
          ≤ Real.log (S.card * Real.exp (-lam * S.inf' hS φ)) := Real.log_le_log hZ hsum_le
      _ = Real.log S.card + (-lam * S.inf' hS φ) := by
            rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hdiv :
      (lam * S.inf' hS φ - Real.log S.card) / lam ≤
        -(Real.log (∑ k ∈ S, Real.exp (-lam * φ k))) / lam := by
    rw [div_le_div_iff_of_pos_right hlam]
    linarith
  have hlhs : (lam * S.inf' hS φ - Real.log S.card) / lam =
      S.inf' hS φ - Real.log S.card / lam := by
    rw [sub_div, mul_div_cancel_left₀ _ hlam.ne']
  rw [logConvApprox_def, ← hlhs]
  linarith [show -(1 / lam) * Real.log (∑ k ∈ S, Real.exp (-lam * φ k)) =
    -(Real.log (∑ k ∈ S, Real.exp (-lam * φ k))) / lam by ring]

/-- Quantitative uniform error bound for `Real.logConvApprox`: for any nonempty finite set `S` and
`0 < lam`, `|Real.logConvApprox S lam φ - S.inf' hS φ| ≤ Real.log S.card / lam`. -/
theorem abs_logConvApprox_sub_inf'_le {S : Finset ι} (hS : S.Nonempty) {lam : ℝ} (hlam : 0 < lam)
    (φ : ι → ℝ) : |logConvApprox S lam φ - S.inf' hS φ| ≤ Real.log S.card / lam := by
  have hup := logConvApprox_le_inf' hS hlam φ
  have hlow := inf'_sub_log_card_div_le_logConvApprox hS hlam φ
  rw [abs_le]
  constructor <;> linarith

/-- When `2 ≤ S.card` and `0 < lam`, `Real.logConvApprox S lam φ` strictly underestimates
`S.inf' hS φ`. -/
theorem logConvApprox_lt_inf' {S : Finset ι} (hS : S.Nonempty) (hcard : 2 ≤ S.card)
    {lam : ℝ} (hlam : 0 < lam) (φ : ι → ℝ) :
    logConvApprox S lam φ < S.inf' hS φ := by
  classical
  obtain ⟨k₀, hk₀S, hk₀⟩ := S.exists_mem_eq_inf' hS φ
  have herase_ne : (S.erase k₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hk₀S]
    omega
  have hrem_pos : 0 < ∑ k ∈ S.erase k₀, Real.exp (-lam * φ k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) herase_ne
  have hlt_sum : Real.exp (-lam * S.inf' hS φ) < ∑ k ∈ S, Real.exp (-lam * φ k) := by
    rw [← Finset.add_sum_erase S _ hk₀S, hk₀]
    linarith
  have hlog : -lam * S.inf' hS φ < Real.log (∑ k ∈ S, Real.exp (-lam * φ k)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt_sum
  have hdiv : -(Real.log (∑ k ∈ S, Real.exp (-lam * φ k))) / lam < S.inf' hS φ := by
    rw [div_lt_iff₀ hlam]
    linarith
  rw [logConvApprox_def]
  linarith [show -(1 / lam) * Real.log (∑ k ∈ S, Real.exp (-lam * φ k)) =
    -(Real.log (∑ k ∈ S, Real.exp (-lam * φ k))) / lam by ring]

/-- The discrete LogConv approximation error `Real.logConvApprox S lam φ - S.inf' hS φ` decays at
rate $O(1 / \lambda)$ as $\lambda \to \infty$. -/
theorem isBigO_logConvApprox_sub_inf'_atTop {S : Finset ι} (hS : S.Nonempty) (φ : ι → ℝ) :
    (fun lam : ℝ ↦ logConvApprox S lam φ - S.inf' hS φ) =O[atTop] (fun lam : ℝ ↦ 1 / lam) := by
  refine IsBigO.of_bound (Real.log S.card) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlam), ← div_eq_mul_one_div]
  exact abs_logConvApprox_sub_inf'_le hS hlam φ

/-- As $\lambda \to \infty$, `Real.logConvApprox S lam φ` converges to `S.inf' hS φ`. -/
theorem tendsto_logConvApprox_atTop {S : Finset ι} (hS : S.Nonempty) (φ : ι → ℝ) :
    Tendsto (fun lam : ℝ ↦ logConvApprox S lam φ) atTop (𝓝 (S.inf' hS φ)) := by
  have hlow_lim :
      Tendsto (fun lam : ℝ ↦ S.inf' hS φ - Real.log S.card / lam) atTop (𝓝 (S.inf' hS φ)) := by
    have hdiv0 : Tendsto (fun lam : ℝ ↦ Real.log S.card / lam) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.sub hdiv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact inf'_sub_log_card_div_le_logConvApprox hS hlam φ
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact logConvApprox_le_inf' hS hlam φ

/-- For any nonempty finite set `S` and EVERY `lam : ℝ`, `Real.softMinApprox S lam φ` overestimates
the minimum `S.inf' hS φ`. -/
theorem inf'_le_softMinApprox {S : Finset ι} (hS : S.Nonempty) (lam : ℝ) (φ : ι → ℝ) :
    S.inf' hS φ ≤ softMinApprox S lam φ := by
  have hZ : 0 < ∑ k ∈ S, Real.exp (-lam * φ k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  rw [softMinApprox_def, le_div_iff₀ hZ, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right (S.inf'_le φ hk) (Real.exp_pos _).le

/-- For any nonempty finite set `S` and EVERY `lam : ℝ`, `Real.softMinApprox S lam φ` is bounded
above by the maximum `S.sup' hS φ`. -/
theorem softMinApprox_le_sup' {S : Finset ι} (hS : S.Nonempty) (lam : ℝ) (φ : ι → ℝ) :
    softMinApprox S lam φ ≤ S.sup' hS φ := by
  have hZ : 0 < ∑ k ∈ S, Real.exp (-lam * φ k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  rw [softMinApprox_def, div_le_iff₀ hZ, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right (S.le_sup' φ hk) (Real.exp_pos _).le

/-- When `φ` is not constant on `S` (so some `k ∈ S` satisfies `S.inf' hS φ < φ k`),
`Real.softMinApprox S lam φ` strictly overestimates `S.inf' hS φ` for every `lam : ℝ`. -/
theorem inf'_lt_softMinApprox {S : Finset ι} (hS : S.Nonempty) (lam : ℝ) {φ : ι → ℝ}
    (hgt : ∃ k ∈ S, S.inf' hS φ < φ k) :
    S.inf' hS φ < softMinApprox S lam φ := by
  have hZ : 0 < ∑ k ∈ S, Real.exp (-lam * φ k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  rw [softMinApprox_def, lt_div_iff₀ hZ, Finset.mul_sum]
  obtain ⟨k₀, hk₀S, hk₀lt⟩ := hgt
  exact Finset.sum_lt_sum
    (fun k hk ↦ mul_le_mul_of_nonneg_right (S.inf'_le φ hk) (Real.exp_pos _).le)
    ⟨k₀, hk₀S, mul_lt_mul_of_pos_right hk₀lt (Real.exp_pos _)⟩

/-- As $\lambda \to \infty$, `Real.softMinApprox S lam φ` converges to `S.inf' hS φ`. -/
theorem tendsto_softMinApprox_atTop {S : Finset ι} (hS : S.Nonempty) (φ : ι → ℝ) :
    Tendsto (fun lam : ℝ ↦ softMinApprox S lam φ) atTop (𝓝 (S.inf' hS φ)) := by
  let m : ℝ := S.inf' hS φ
  obtain ⟨k₀, hk₀S, hk₀⟩ := S.exists_mem_eq_inf' hS φ
  have hterm_tendsto : ∀ k ∈ S,
      Tendsto (fun lam : ℝ ↦ (φ k - m) * Real.exp (-lam * (φ k - m))) atTop (𝓝 0) := by
    intro k hk
    rcases eq_or_lt_of_le (S.inf'_le φ hk) with heq | hlt
    · simp [m, ← heq]
    · have hpos : 0 < φ k - m := sub_pos.mpr hlt
      have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-lam * (φ k - m))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun lam : ℝ ↦ -lam * (φ k - m)) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.atTop_mul_const hpos tendsto_id)).congr fun lam ↦ by
              dsimp
              ring
        exact Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.const_mul (φ k - m)
  have hupper_tendsto :
      Tendsto (fun lam : ℝ ↦ ∑ k ∈ S, (φ k - m) * Real.exp (-lam * (φ k - m))) atTop (𝓝 0) := by
    classical
    have hrec : ∀ T : Finset ι, (∀ k ∈ T,
        Tendsto (fun lam : ℝ ↦ (φ k - m) * Real.exp (-lam * (φ k - m))) atTop (𝓝 0)) →
        Tendsto (fun lam : ℝ ↦ ∑ k ∈ T, (φ k - m) * Real.exp (-lam * (φ k - m))) atTop (𝓝 0) := by
      intro T
      induction T using Finset.induction with
      | empty =>
        intro _
        simp
      | insert a T' ha ih =>
        intro hT
        have ha0 := hT a (Finset.mem_insert_self a T')
        have hT'0 := ih fun k hk ↦ hT k (Finset.mem_insert_of_mem hk)
        simpa [Finset.sum_insert ha] using ha0.add hT'0
    exact hrec S hterm_tendsto
  have hdiff_tendsto :
      Tendsto (fun lam : ℝ ↦ softMinApprox S lam φ - m) atTop (𝓝 0) := by
    refine squeeze_zero (fun lam ↦ sub_nonneg.mpr (inf'_le_softMinApprox hS lam φ))
      (fun lam ↦ ?_) hupper_tendsto
    have hshift := softMinApprox_add_const hS lam (fun k ↦ φ k - m) m
    have hfn : (fun k ↦ φ k - m + m) = φ := funext fun k ↦ sub_add_cancel (φ k) m
    rw [hfn] at hshift
    have heq_diff :
        softMinApprox S lam φ - m =
          (∑ k ∈ S, (φ k - m) * Real.exp (-lam * (φ k - m))) /
            (∑ k ∈ S, Real.exp (-lam * (φ k - m))) := by
      rw [hshift, add_sub_cancel_right, softMinApprox_def]
    have hden_ge_one : 1 ≤ ∑ k ∈ S, Real.exp (-lam * (φ k - m)) := by
      calc
        (1 : ℝ) = Real.exp (-lam * (φ k₀ - m)) := by simp [m, hk₀]
        _ ≤ ∑ k ∈ S, Real.exp (-lam * (φ k - m)) :=
              Finset.single_le_sum (f := fun k ↦ Real.exp (-lam * (φ k - m)))
                (fun _ _ ↦ (Real.exp_pos _).le) hk₀S
    have hnum_nonneg : 0 ≤ ∑ k ∈ S, (φ k - m) * Real.exp (-lam * (φ k - m)) :=
      Finset.sum_nonneg fun k hk ↦
        mul_nonneg (sub_nonneg.mpr (S.inf'_le φ hk)) (Real.exp_pos _).le
    rw [heq_diff]
    exact div_le_self hnum_nonneg hden_ge_one
  simpa [m] using hdiff_tendsto.add_const m

/-- Any convex combination $\alpha\,\mathrm{SoftMin} + \beta\,\mathrm{LogConv}$ with
$\alpha, \beta \ge 0$, $\alpha + \beta = 1$, and $\lambda > 0$ lies between the LogConv
underestimate and the SoftMin overestimate. -/
theorem logConvApprox_le_convex_comb_le_softMinApprox {S : Finset ι} (hS : S.Nonempty)
    {lam α β : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) (φ : ι → ℝ) :
    logConvApprox S lam φ ≤ α * softMinApprox S lam φ + β * logConvApprox S lam φ ∧
      α * softMinApprox S lam φ + β * logConvApprox S lam φ ≤ softMinApprox S lam φ := by
  have hle : logConvApprox S lam φ ≤ softMinApprox S lam φ :=
    (logConvApprox_le_inf' hS hlam φ).trans (inf'_le_softMinApprox hS lam φ)
  constructor
  · have hβ_eq : β = 1 - α := by linarith
    rw [hβ_eq]
    nlinarith [mul_nonneg hα (sub_nonneg.mpr hle)]
  · have hα_eq : α = 1 - β := by linarith
    rw [hα_eq]
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hle)]

/-- Any eventually convex combination $\alpha(\lambda)\,\mathrm{SoftMin} +
\beta(\lambda)\,\mathrm{LogConv}$ converges to `S.inf' hS φ` as $\lambda \to \infty$. -/
theorem tendsto_convex_comb_softMinApprox_logConvApprox_atTop {S : Finset ι} (hS : S.Nonempty)
    {α β : ℝ → ℝ} (hα : ∀ᶠ lam in atTop, 0 ≤ α lam) (hβ : ∀ᶠ lam in atTop, 0 ≤ β lam)
    (hsum : ∀ᶠ lam in atTop, α lam + β lam = 1) (φ : ι → ℝ) :
    Tendsto (fun lam : ℝ ↦ α lam * softMinApprox S lam φ + β lam * logConvApprox S lam φ)
      atTop (𝓝 (S.inf' hS φ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_logConvApprox_atTop hS φ) (tendsto_softMinApprox_atTop hS φ) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hα, hβ, hsum] with lam hlam hα' hβ' hsum'
    exact (logConvApprox_le_convex_comb_le_softMinApprox hS hlam hα' hβ' hsum' φ).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hα, hβ, hsum] with lam hlam hα' hβ' hsum'
    exact (logConvApprox_le_convex_comb_le_softMinApprox hS hlam hα' hβ' hsum' φ).2

end DiscreteBoundsAndLimits

section DiscreteDeriv

variable {ι : Type*}

/-- Parametric logarithmic derivative of the discrete exponential partition sum:
`t ↦ -Real.log (∑ k ∈ S, Real.exp (-t * φ k))` has derivative `Real.softMinApprox S lam φ` at
every `lam : ℝ`. -/
theorem hasDerivAt_neg_log_sum_exp {S : Finset ι} (hS : S.Nonempty) (φ : ι → ℝ) (lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (∑ k ∈ S, Real.exp (-t * φ k)))
      (softMinApprox S lam φ) lam := by
  have hZ : 0 < ∑ k ∈ S, Real.exp (-lam * φ k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  have hsum :
      HasDerivAt (fun t : ℝ ↦ ∑ k ∈ S, Real.exp (-t * φ k))
        (∑ k ∈ S, -(φ k * Real.exp (-lam * φ k))) lam := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * φ k) (-φ k) lam := by
      simpa using (hasDerivAt_id lam).neg.mul_const (φ k)
    convert hlin.exp using 1
    ring
  have hlog := (hsum.log hZ.ne').neg
  convert hlog using 1
  rw [softMinApprox_def, Finset.sum_neg_distrib, neg_div, neg_neg]

/-- Logarithmic derivative identity relating `Real.softMinApprox` and the log-partition sum:
`-deriv (fun t ↦ Real.log (∑ k ∈ S, Real.exp (-t * φ k))) lam = Real.softMinApprox S lam φ`. -/
theorem deriv_neg_log_sum_exp {S : Finset ι} (hS : S.Nonempty) (φ : ι → ℝ) (lam : ℝ) :
    -deriv (fun t : ℝ ↦ Real.log (∑ k ∈ S, Real.exp (-t * φ k))) lam =
      softMinApprox S lam φ := by
  have hd := (hasDerivAt_neg_log_sum_exp hS φ lam).deriv
  rwa [deriv.fun_neg] at hd

end DiscreteDeriv

section FinSpecializations

/-- Direct `Fin (n + 1)` specialization of `Real.logConvApprox_le_inf'`. -/
theorem logConvApprox_univ_le_inf' {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (φ : Fin (n + 1) → ℝ) :
    logConvApprox Finset.univ lam φ ≤ Finset.univ.inf' Finset.univ_nonempty φ :=
  logConvApprox_le_inf' Finset.univ_nonempty hlam φ

/-- Direct `Fin (n + 1)` specialization of `Real.inf'_sub_log_card_div_le_logConvApprox`. -/
theorem inf'_sub_log_div_le_logConvApprox_univ {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (φ : Fin (n + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty φ - Real.log (n + 1 : ℝ) / lam ≤
      logConvApprox Finset.univ lam φ := by
  simpa using inf'_sub_log_card_div_le_logConvApprox Finset.univ_nonempty hlam φ

/-- Direct `Fin (n + 2)` specialization of `Real.logConvApprox_lt_inf'`. -/
theorem logConvApprox_univ_lt_inf' {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (φ : Fin (n + 2) → ℝ) :
    logConvApprox Finset.univ lam φ < Finset.univ.inf' Finset.univ_nonempty φ :=
  logConvApprox_lt_inf' Finset.univ_nonempty (by simp) hlam φ

/-- Direct `Fin (n + 1)` specialization of `Real.tendsto_logConvApprox_atTop`. -/
theorem tendsto_logConvApprox_univ_atTop {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    Tendsto (fun lam : ℝ ↦ logConvApprox Finset.univ lam φ) atTop
      (𝓝 (Finset.univ.inf' Finset.univ_nonempty φ)) :=
  tendsto_logConvApprox_atTop Finset.univ_nonempty φ

/-- Direct `Fin (n + 1)` specialization of `Real.inf'_le_softMinApprox`. -/
theorem inf'_le_softMinApprox_univ {n : ℕ} (lam : ℝ) (φ : Fin (n + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty φ ≤ softMinApprox Finset.univ lam φ :=
  inf'_le_softMinApprox Finset.univ_nonempty lam φ

/-- Direct `Fin (n + 1)` specialization of `Real.softMinApprox_le_sup'`. -/
theorem softMinApprox_univ_le_sup' {n : ℕ} (lam : ℝ) (φ : Fin (n + 1) → ℝ) :
    softMinApprox Finset.univ lam φ ≤ Finset.univ.sup' Finset.univ_nonempty φ :=
  softMinApprox_le_sup' Finset.univ_nonempty lam φ

/-- Direct `Fin (n + 1)` specialization of `Real.inf'_lt_softMinApprox`. -/
theorem inf'_lt_softMinApprox_univ {n : ℕ} (lam : ℝ) {φ : Fin (n + 1) → ℝ}
    (hgt : ∃ k : Fin (n + 1), Finset.univ.inf' Finset.univ_nonempty φ < φ k) :
    Finset.univ.inf' Finset.univ_nonempty φ < softMinApprox Finset.univ lam φ := by
  obtain ⟨k, hk⟩ := hgt
  exact inf'_lt_softMinApprox Finset.univ_nonempty lam ⟨k, Finset.mem_univ k, hk⟩

/-- Direct `Fin (n + 1)` specialization of `Real.tendsto_softMinApprox_atTop`. -/
theorem tendsto_softMinApprox_univ_atTop {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    Tendsto (fun lam : ℝ ↦ softMinApprox Finset.univ lam φ) atTop
      (𝓝 (Finset.univ.inf' Finset.univ_nonempty φ)) :=
  tendsto_softMinApprox_atTop Finset.univ_nonempty φ

/-- Direct `Fin (n + 1)` specialization of `Real.hasDerivAt_neg_log_sum_exp`. -/
theorem hasDerivAt_neg_log_sum_exp_univ {n : ℕ} (φ : Fin (n + 1) → ℝ) (lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (∑ k : Fin (n + 1), Real.exp (-t * φ k)))
      (softMinApprox Finset.univ lam φ) lam :=
  hasDerivAt_neg_log_sum_exp Finset.univ_nonempty φ lam

/-- Direct `Fin (n + 1)` specialization of `Real.deriv_neg_log_sum_exp`. -/
theorem deriv_neg_log_sum_exp_univ {n : ℕ} (φ : Fin (n + 1) → ℝ) (lam : ℝ) :
    -deriv (fun t : ℝ ↦ Real.log (∑ k : Fin (n + 1), Real.exp (-t * φ k))) lam =
      (∑ k : Fin (n + 1), φ k * Real.exp (-lam * φ k)) /
        (∑ k : Fin (n + 1), Real.exp (-lam * φ k)) :=
  deriv_neg_log_sum_exp Finset.univ_nonempty φ lam

end FinSpecializations

/-! ### Boundary Distance Geometry on Real Normed Spaces -/

section FrontierCompact

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- In a proper normed group, the boundary `frontier Ω` of any bounded set `Ω` is compact. -/
theorem isCompact_frontier_of_isBounded {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) :=
  isCompact_of_isClosed_isBounded isClosed_frontier (hΩ_bdd.closure.subset frontier_subset_closure)

end FrontierCompact

section FrontierDistanceNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_mem_frontier_segment_dist_le {Ω : Set E} {x y : E}
    (hx : x ∈ Ω) (hy : y ∈ Ωᶜ) :
    ∃ z ∈ frontier Ω, dist x z ≤ dist x y := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by
    change Continuous (fun t : ℝ ↦ (1 - t) • x + t • y)
    fun_prop
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ Ω}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hx⟩
  have hA_ne : A.Nonempty := ⟨0, h0A⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_nonneg : 0 ≤ t₀ := le_csSup hA_bdd h0A
  have ht₀_le_one : t₀ ≤ 1 := csSup_le hA_ne fun _ ht ↦ ht.1.2
  have hcl_mem : γ t₀ ∈ _root_.closure Ω := by
    have ht₀_cl : t₀ ∈ _root_.closure A := csSup_mem_closure hA_ne hA_bdd
    have himg : γ t₀ ∈ _root_.closure (γ '' A) :=
      image_closure_subset_closure_image hγ_cont (mem_image_of_mem γ ht₀_cl)
    exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) himg
  have hcl_compl : γ t₀ ∈ _root_.closure Ωᶜ := by
    have ht₀_cl : t₀ ∈ _root_.closure (γ ⁻¹' Ωᶜ) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases eq_or_lt_of_le ht₀_le_one with heq | hlt
      · refine ⟨(1 : ℝ), ?_, by simpa [heq] using hε⟩
        simpa [γ] using hy
      · let t' : ℝ := min 1 (t₀ + ε / 2)
        have ht₀_lt : t₀ < t' := lt_min hlt (by linarith)
        have ht'_le : t' ≤ 1 := min_le_left _ _
        have ht'_not_A : t' ∉ A := fun ht'A ↦ (le_csSup hA_bdd ht'A).not_gt ht₀_lt
        have ht'_compl : t' ∈ γ ⁻¹' Ωᶜ := by
          intro hmem
          exact ht'_not_A ⟨⟨by linarith, ht'_le⟩, hmem⟩
        refine ⟨t', ht'_compl, ?_⟩
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt)]
        linarith [min_le_right 1 (t₀ + ε / 2)]
    have himg : γ t₀ ∈ _root_.closure (γ '' (γ ⁻¹' Ωᶜ)) :=
      image_closure_subset_closure_image hγ_cont (mem_image_of_mem γ ht₀_cl)
    exact closure_mono (image_preimage_subset γ Ωᶜ) himg
  have hfr_mem : γ t₀ ∈ frontier Ω := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hcl_mem, hcl_compl⟩
  refine ⟨γ t₀, hfr_mem, ?_⟩
  have hsub : x - γ t₀ = t₀ • (x - y) := by
    dsimp only [γ]
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le_one

/-- For every point `x ∈ Ω` in a real normed space, the distance `Metric.infDist x (frontier Ω)` to
the boundary equals the distance `Metric.infDist x Ωᶜ` to the complement. -/
theorem infDist_frontier_eq_infDist_compl {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    Metric.infDist x (frontier Ω) = Metric.infDist x Ωᶜ := by
  rcases Ωᶜ.eq_empty_or_nonempty with hemp | hΩc_ne
  · have hΩ_univ : Ω = univ := compl_empty_iff.mp hemp
    simp [hΩ_univ]
  · have ⟨y₀, hy₀⟩ := hΩc_ne
    obtain ⟨z₀, hz₀_fr, _⟩ := exists_mem_frontier_segment_dist_le hx hy₀
    have hfr_ne : (frontier Ω).Nonempty := ⟨z₀, hz₀_fr⟩
    apply le_antisymm
    · refine (Metric.le_infDist hΩc_ne).mpr fun y hy ↦ ?_
      obtain ⟨z, hz_fr, hz_le⟩ := exists_mem_frontier_segment_dist_le hx hy
      exact (Metric.infDist_le_dist_of_mem hz_fr).trans hz_le
    · rw [← Metric.infDist_closure]
      refine Metric.infDist_le_infDist_of_subset ?_ hfr_ne
      rw [frontier_eq_closure_inter_closure]
      exact inter_subset_right

end FrontierDistanceNormed

section FrontierNonempty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

private theorem compl_nonempty_of_isBounded {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) :
    Ωᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
  obtain ⟨v, hv⟩ := exists_norm_eq E (c := max R 0 + 1) (by positivity)
  refine ⟨v, fun hvΩ ↦ ?_⟩
  have hle : ‖v‖ ≤ R := by simpa using hR hvΩ
  linarith [le_max_left R 0]

/-- In a nontrivial real normed space, any nonempty bounded set `Ω` has a nonempty boundary
`frontier Ω`. -/
theorem frontier_nonempty_of_nonempty_isBounded {Ω : Set E} (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) : (frontier Ω).Nonempty := by
  obtain ⟨x, hx⟩ := hΩ_ne
  obtain ⟨y, hy⟩ := compl_nonempty_of_isBounded hΩ_bdd
  obtain ⟨z, hz, _⟩ := exists_mem_frontier_segment_dist_le hx hy
  exact ⟨z, hz⟩

/-- For any bounded open set `Ω` in a nontrivial real normed space and any interior point `x ∈ Ω`,
the distance `Metric.infDist x (frontier Ω)` to the boundary is strictly positive. -/
theorem infDist_frontier_pos_of_isOpen {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω) :
    0 < Metric.infDist x (frontier Ω) := by
  rw [infDist_frontier_eq_infDist_compl hx]
  exact (hΩ_open.isClosed_compl.notMem_iff_infDist_pos
    (compl_nonempty_of_isBounded hΩ_bdd)).mp (notMem_compl_iff.mpr hx)

end FrontierNonempty

section FrontierAttainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]

/-- In a proper nontrivial real normed space, for every nonempty bounded set `Ω` and every point
`x : E`, there exists a boundary point `p ∈ frontier Ω` attaining `‖x - p‖ = Metric.infDist x
(frontier Ω)`. -/
theorem exists_mem_frontier_norm_sub_eq_infDist {Ω : Set E} (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (x : E) :
    ∃ p ∈ frontier Ω, ‖x - p‖ = Metric.infDist x (frontier Ω) := by
  have hfr_ne := frontier_nonempty_of_nonempty_isBounded hΩ_ne hΩ_bdd
  obtain ⟨p, hp_cl, hp_eq⟩ := Metric.exists_mem_closure_infDist_eq_dist hfr_ne x
  rw [isClosed_frontier.closure_eq] at hp_cl
  rw [dist_eq_norm] at hp_eq
  exact ⟨p, hp_cl, hp_eq.symm⟩

end FrontierAttainment

/-! ### Continuous Boundary-Integral Convolutional Distance Estimators -/

section ContinuousDefs

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Continuous boundary-integral logarithmic-convolution distance estimator
$-\frac{1}{\lambda} \log\left(\lambda^d \int_{\partial\Omega} e^{-\lambda \|x - p\|} \,
d\mu(p)\right)$. -/
noncomputable def boundaryLogConvDist (d : ℕ) (μ : Measure E) (Ω : Set E) (lam : ℝ) (x : E) : ℝ :=
  -(1 / lam) * Real.log (lam ^ d * ∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ)

/-- Definitional unfolding of `MeasureTheory.boundaryLogConvDist`. -/
theorem boundaryLogConvDist_def (d : ℕ) (μ : Measure E) (Ω : Set E) (lam : ℝ) (x : E) :
    boundaryLogConvDist d μ Ω lam x =
      -(1 / lam) * Real.log (lam ^ d * ∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ) :=
  rfl

@[simp, grind =]
theorem boundaryLogConvDist_zero_measure (d : ℕ) (Ω : Set E) (lam : ℝ) (x : E) :
    boundaryLogConvDist d (0 : Measure E) Ω lam x = 0 := by
  simp [boundaryLogConvDist_def]

@[simp, grind =]
theorem boundaryLogConvDist_empty (d : ℕ) (μ : Measure E) (lam : ℝ) (x : E) :
    boundaryLogConvDist d μ ∅ lam x = 0 := by
  simp [boundaryLogConvDist_def]

@[simp, grind =]
theorem boundaryLogConvDist_zero_lam (d : ℕ) (μ : Measure E) (Ω : Set E) (x : E) :
    boundaryLogConvDist d μ Ω 0 x = 0 := by
  simp [boundaryLogConvDist_def]

/-- Continuous boundary-integral self-normalized soft-minimum distance estimator
$\left(\int_{\partial\Omega} \|x - p\|\, e^{-\lambda \|x - p\|} \, d\mu(p)\right) /
\left(\int_{\partial\Omega} e^{-\lambda \|x - p\|} \, d\mu(p)\right)$. -/
noncomputable def boundarySoftMinDist (μ : Measure E) (Ω : Set E) (lam : ℝ) (x : E) : ℝ :=
  (∫ p in frontier Ω, ‖x - p‖ * Real.exp (-lam * ‖x - p‖) ∂μ) /
    (∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ)

/-- Definitional unfolding of `MeasureTheory.boundarySoftMinDist`. -/
theorem boundarySoftMinDist_def (μ : Measure E) (Ω : Set E) (lam : ℝ) (x : E) :
    boundarySoftMinDist μ Ω lam x =
      (∫ p in frontier Ω, ‖x - p‖ * Real.exp (-lam * ‖x - p‖) ∂μ) /
        (∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ) :=
  rfl

@[simp, grind =]
theorem boundarySoftMinDist_zero_measure (Ω : Set E) (lam : ℝ) (x : E) :
    boundarySoftMinDist (0 : Measure E) Ω lam x = 0 := by
  simp [boundarySoftMinDist_def]

@[simp, grind =]
theorem boundarySoftMinDist_empty (μ : Measure E) (lam : ℝ) (x : E) :
    boundarySoftMinDist μ ∅ lam x = 0 := by
  simp [boundarySoftMinDist_def]

/-- Scaling the boundary measure by any finite positive constant leaves
`MeasureTheory.boundarySoftMinDist` unchanged. -/
theorem boundarySoftMinDist_smul_measure {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (μ : Measure E) (Ω : Set E) (lam : ℝ) (x : E) :
    boundarySoftMinDist (c • μ) Ω lam x = boundarySoftMinDist μ Ω lam x := by
  have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  rw [boundarySoftMinDist_def, boundarySoftMinDist_def, Measure.restrict_smul,
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hpos.ne']

end ContinuousDefs

section FrontierIntegrable

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem integrableOn_frontier_of_continuousOn {μ : Measure E} {Ω : Set E}
    (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < ∞) {g : E → ℝ}
    (hg : ContinuousOn g (frontier Ω)) : IntegrableOn g (frontier Ω) μ := by
  have hM_comp : IsCompact (frontier Ω) :=
    isCompact_frontier_of_isBounded hΩ_bdd
  have hM_meas : MeasurableSet (frontier Ω) := isClosed_frontier.measurableSet
  have : IsFiniteMeasure (μ.restrict (frontier Ω)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hμ_fin⟩
  obtain ⟨C, hC⟩ := hM_comp.exists_bound_of_continuousOn hg
  refine Integrable.of_bound (hg.aestronglyMeasurable_of_isCompact hM_comp hM_meas) C ?_
  filter_upwards [ae_restrict_mem hM_meas] with p hp
  exact hC p hp

end FrontierIntegrable

section ContinuousConvergenceAndDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- For a nonempty bounded domain `Ω` whose boundary carries a finite measure `μ` with full
relative support, the boundary partition integral
`∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ` is strictly positive for all `lam : ℝ` and
`x : E`. -/
theorem setIntegral_frontier_exp_neg_mul_norm_pos {μ : Measure E} {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < ∞)
    (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω)) (lam : ℝ) (x : E) :
    0 < ∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ := by
  obtain ⟨p₀, hp₀⟩ := frontier_nonempty_of_nonempty_isBounded hΩ_ne hΩ_bdd
  have hcont : Continuous (fun p : E ↦ Real.exp (-lam * ‖x - p‖)) := by fun_prop
  exact hμ_pos.setIntegral_pos_of_nonneg_of_exists_pos isClosed_frontier.measurableSet
    (integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont.continuousOn) hcont.continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨p₀, hp₀, Real.exp_pos _⟩

/-- **Convergence of the continuous boundary-integral LogConv estimator.**
For any nonempty bounded domain `Ω` in a proper nontrivial real normed space `E`, any measure `μ`
with `μ (frontier Ω) < ⊤` and `HasRelOpenPosMeasure μ (frontier Ω)`, every dimension exponent
`d : ℕ`, and every point `x : E`, `boundaryLogConvDist d μ Ω lam x` converges as $\lambda \to
\infty$ to `Metric.infDist x (frontier Ω)`. -/
theorem tendsto_boundaryLogConvDist_atTop (d : ℕ) {μ : Measure E} {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < ∞)
    (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω)) (x : E) :
    Tendsto (fun lam : ℝ ↦ boundaryLogConvDist d μ Ω lam x) atTop
      (𝓝 (Metric.infDist x (frontier Ω))) := by
  have hM_comp : IsCompact (frontier Ω) :=
    isCompact_frontier_of_isBounded hΩ_bdd
  have hM_meas : MeasurableSet (frontier Ω) := isClosed_frontier.measurableSet
  have : IsFiniteMeasure (μ.restrict (frontier Ω)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hμ_fin⟩
  let f : E → ℝ := fun p ↦ Real.exp (-‖x - p‖)
  have hf_cont : Continuous f := by
    change Continuous (fun p : E ↦ Real.exp (-‖x - p‖))
    fun_prop
  have hf_pos : ∀ p ∈ frontier Ω, 0 < f p := fun p _ ↦ Real.exp_pos _
  have hrpow_eq : ∀ (lam : ℝ) (p : E), f p ^ lam = Real.exp (-lam * ‖x - p‖) := fun lam p ↦ by
    dsimp only [f]
    rw [← Real.exp_mul]
    ring_nf
  obtain ⟨p₀, hp₀_mem, hp₀_dist⟩ :=
    exists_mem_frontier_norm_sub_eq_infDist hΩ_ne hΩ_bdd x
  have hsSup : sSup (f '' frontier Ω) = Real.exp (-Metric.infDist x (frontier Ω)) := by
    apply le_antisymm
    · refine csSup_le ⟨f p₀, mem_image_of_mem f hp₀_mem⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      dsimp only [f]
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hp
    · have hbdd : BddAbove (f '' frontier Ω) :=
        (hM_comp.image_of_continuousOn hf_cont.continuousOn).bddAbove
      have heq : Real.exp (-Metric.infDist x (frontier Ω)) = f p₀ := by
        dsimp only [f]
        rw [hp₀_dist]
      rw [heq]
      exact le_csSup hbdd (mem_image_of_mem f hp₀_mem)
  have hLp := tendsto_setIntegral_rpow_inv_atTop hM_comp hM_meas hμ_pos hf_cont.continuousOn hf_pos
  rw [hsSup] at hLp
  have hlog_Lp :
      Tendsto (fun lam : ℝ ↦
        -Real.log ((∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ) ^ lam⁻¹))
        atTop (𝓝 (Metric.infDist x (frontier Ω))) := by
    have hlog := ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hLp).neg
    rw [Real.log_exp, neg_neg] at hlog
    refine hlog.congr fun lam ↦ ?_
    dsimp only [Function.comp_apply]
    simp_rw [hrpow_eq lam]
  have hlog_lam :
      Tendsto (fun lam : ℝ ↦ -(d : ℝ) * (Real.log lam / lam)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun lam : ℝ ↦ Real.log lam / lam) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using hdiv.const_mul (-(d : ℝ))
  have hsum := hlog_lam.add hlog_Lp
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hZ_pos : 0 < ∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ :=
    setIntegral_frontier_exp_neg_mul_norm_pos hΩ_ne hΩ_bdd hμ_fin hμ_pos lam x
  have hpow_pos : 0 < lam ^ d := pow_pos hlam d
  rw [boundaryLogConvDist_def, Real.log_mul hpow_pos.ne' hZ_pos.ne', Real.log_pow,
    Real.log_rpow hZ_pos]
  field_simp [hlam.ne']
  ring

/-- **Overestimation of the continuous boundary-integral SoftMin estimator.**
For every `lam : ℝ` and `x : E`, `boundarySoftMinDist μ Ω lam x` is at least
`Metric.infDist x (frontier Ω)`. -/
theorem infDist_le_boundarySoftMinDist {μ : Measure E} {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < ∞)
    (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω)) (lam : ℝ) (x : E) :
    Metric.infDist x (frontier Ω) ≤ boundarySoftMinDist μ Ω lam x := by
  have hZ_pos := setIntegral_frontier_exp_neg_mul_norm_pos hΩ_ne hΩ_bdd hμ_fin hμ_pos lam x
  have hcont_exp : Continuous (fun p : E ↦ Real.exp (-lam * ‖x - p‖)) := by fun_prop
  have hcont_num : Continuous (fun p : E ↦ ‖x - p‖ * Real.exp (-lam * ‖x - p‖)) := by fun_prop
  have hint_exp := integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont_exp.continuousOn
  have hint_num := integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont_num.continuousOn
  rw [boundarySoftMinDist_def, le_div_iff₀ hZ_pos, ← integral_const_mul]
  refine setIntegral_mono_on (hint_exp.const_mul _) hint_num isClosed_frontier.measurableSet
    fun p hp ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hp

/-- **Strict overestimation of the continuous boundary-integral SoftMin estimator.**
Whenever `frontier Ω` contains a point `p` with `Metric.infDist x (frontier Ω) < ‖x - p‖`,
`boundarySoftMinDist μ Ω lam x` strictly exceeds `Metric.infDist x (frontier Ω)` for all
`lam : ℝ`. -/
theorem infDist_lt_boundarySoftMinDist {μ : Measure E} {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < ∞)
    (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω)) (lam : ℝ) {x : E}
    (hgt : ∃ p ∈ frontier Ω, Metric.infDist x (frontier Ω) < ‖x - p‖) :
    Metric.infDist x (frontier Ω) < boundarySoftMinDist μ Ω lam x := by
  let d₀ : ℝ := Metric.infDist x (frontier Ω)
  have hZ_pos := setIntegral_frontier_exp_neg_mul_norm_pos hΩ_ne hΩ_bdd hμ_fin hμ_pos lam x
  have hcont_exp : Continuous (fun p : E ↦ Real.exp (-lam * ‖x - p‖)) := by fun_prop
  have hcont_num : Continuous (fun p : E ↦ ‖x - p‖ * Real.exp (-lam * ‖x - p‖)) := by fun_prop
  have hcont_diff : Continuous (fun p : E ↦ (‖x - p‖ - d₀) * Real.exp (-lam * ‖x - p‖)) := by
    fun_prop
  have hint_exp := integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont_exp.continuousOn
  have hint_num := integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont_num.continuousOn
  have hint_diff := integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont_diff.continuousOn
  obtain ⟨p₁, hp₁_mem, hp₁_lt⟩ := hgt
  have hdiff_pos : 0 < ∫ p in frontier Ω, (‖x - p‖ - d₀) * Real.exp (-lam * ‖x - p‖) ∂μ :=
    hμ_pos.setIntegral_pos_of_nonneg_of_exists_pos isClosed_frontier.measurableSet hint_diff
      hcont_diff.continuousOn
      (fun p hp ↦ mul_nonneg (sub_nonneg.mpr
        (by simpa [d₀, dist_eq_norm] using Metric.infDist_le_dist_of_mem hp)) (Real.exp_pos _).le)
      ⟨p₁, hp₁_mem, mul_pos (sub_pos.mpr hp₁_lt) (Real.exp_pos _)⟩
  have hsub_eq :
      (∫ p in frontier Ω, (‖x - p‖ - d₀) * Real.exp (-lam * ‖x - p‖) ∂μ) =
        (∫ p in frontier Ω, ‖x - p‖ * Real.exp (-lam * ‖x - p‖) ∂μ) -
          d₀ * ∫ p in frontier Ω, Real.exp (-lam * ‖x - p‖) ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub hint_num (hint_exp.const_mul d₀), integral_const_mul]
  rw [boundarySoftMinDist_def, lt_div_iff₀ hZ_pos]
  linarith

/-- **Convergence of the continuous boundary-integral SoftMin estimator.**
For any nonempty bounded domain `Ω` in a proper nontrivial real normed space `E`, any measure `μ`
with `μ (frontier Ω) < ⊤` and `HasRelOpenPosMeasure μ (frontier Ω)`, and EVERY `x : E` (without
requiring uniqueness of the nearest boundary point), `boundarySoftMinDist μ Ω lam x` converges as
$\lambda \to \infty$ to `Metric.infDist x (frontier Ω)`. -/
theorem tendsto_boundarySoftMinDist_atTop {μ : Measure E} {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < ∞)
    (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω)) (x : E) :
    Tendsto (fun lam : ℝ ↦ boundarySoftMinDist μ Ω lam x) atTop
      (𝓝 (Metric.infDist x (frontier Ω))) := by
  let M : Set E := frontier Ω
  let d₀ : ℝ := Metric.infDist x M
  have hM_comp : IsCompact M := isCompact_frontier_of_isBounded hΩ_bdd
  have hM_meas : MeasurableSet M := isClosed_frontier.measurableSet
  have : IsFiniteMeasure (μ.restrict M) := ⟨by simpa [M, Measure.restrict_apply_univ] using hμ_fin⟩
  obtain ⟨p₀, hp₀_mem, hp₀_dist⟩ :=
    exists_mem_frontier_norm_sub_eq_infDist hΩ_ne hΩ_bdd x
  let f : E → ℝ := fun p ↦ Real.exp (-‖x - p‖)
  have hf_cont : Continuous f := by
    change Continuous (fun p : E ↦ Real.exp (-‖x - p‖))
    fun_prop
  have hf_pos : ∀ p ∈ M, 0 < f p := fun _ _ ↦ Real.exp_pos _
  have hrpow_eq : ∀ (lam : ℝ) (p : E), f p ^ lam = Real.exp (-lam * ‖x - p‖) := fun lam p ↦ by
    dsimp only [f]
    rw [← Real.exp_mul]
    ring_nf
  have hcont_gap : Continuous (fun p : E ↦ ‖x - p‖ - d₀) := by fun_prop
  obtain ⟨C₀, hC₀⟩ := hM_comp.exists_bound_of_continuousOn hcont_gap.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC_bound : ∀ p ∈ M, ‖x - p‖ - d₀ ≤ C := fun p hp ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC₀ p hp).trans (le_max_left C₀ 0))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let εf : ℝ := f p₀ - Real.exp (-(d₀ + δ / 2))
  have hεf_pos : 0 < εf := by
    dsimp only [εf, f]
    rw [hp₀_dist]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  let A : Set E := {p ∈ M | f p < f p₀ - εf}
  have hA_sub : A ⊆ M := fun _ hp ↦ hp.1
  have hA_meas : MeasurableSet A := by
    have h_eq : A = {p : E | f p < f p₀ - εf} ∩ M := by ext p; simp [A, and_comm]
    rw [h_eq]
    exact (isOpen_lt hf_cont continuous_const).measurableSet.inter hM_meas
  have htail :
      Tendsto (fun lam : ℝ ↦
        C * ((∫ p in A, f p ^ lam ∂μ) / (∫ p in M, f p ^ lam ∂μ))) atTop (𝓝 0) := by
    simpa [A] using
      (tendsto_div_setIntegral_strictSublevel_atTop hM_comp hM_meas hμ_pos hf_cont.continuousOn
        hf_pos hp₀_mem hεf_pos).const_mul C
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hδ))] with lam htail_lt
  have hZ_pos : 0 < ∫ p in M, f p ^ lam ∂μ := by
    simp_rw [hrpow_eq lam]
    exact setIntegral_frontier_exp_neg_mul_norm_pos hΩ_ne hΩ_bdd hμ_fin hμ_pos lam x
  have hcont_f_lam : Continuous (fun p : E ↦ f p ^ lam) := by
    simp_rw [hrpow_eq lam]
    fun_prop
  have hcont_num : Continuous (fun p : E ↦ ‖x - p‖ * f p ^ lam) := by
    simp_rw [hrpow_eq lam]
    fun_prop
  have hcont_diff : Continuous (fun p : E ↦ (‖x - p‖ - d₀) * f p ^ lam) := by
    simp_rw [hrpow_eq lam]
    fun_prop
  have hint_f : IntegrableOn (fun p ↦ f p ^ lam) M μ :=
    integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont_f_lam.continuousOn
  have hint_num : IntegrableOn (fun p ↦ ‖x - p‖ * f p ^ lam) M μ :=
    integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont_num.continuousOn
  have hint_diff : IntegrableOn (fun p ↦ (‖x - p‖ - d₀) * f p ^ lam) M μ :=
    integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin hcont_diff.continuousOn
  have hint_ind : IntegrableOn (A.indicator fun p ↦ f p ^ lam) M μ :=
    hint_f.indicator hA_meas
  have hdiff_eq :
      boundarySoftMinDist μ Ω lam x - d₀ =
        (∫ p in M, (‖x - p‖ - d₀) * f p ^ lam ∂μ) / (∫ p in M, f p ^ lam ∂μ) := by
    have hsub :
        (∫ p in M, (‖x - p‖ - d₀) * f p ^ lam ∂μ) =
          (∫ p in M, ‖x - p‖ * f p ^ lam ∂μ) - d₀ * ∫ p in M, f p ^ lam ∂μ := by
      simp_rw [sub_mul]
      rw [integral_sub hint_num (hint_f.const_mul d₀), integral_const_mul]
    rw [hsub, sub_div, mul_div_cancel_right₀ _ hZ_pos.ne']
    simp_rw [hrpow_eq lam]
    rfl
  have hptwise : ∀ p ∈ M,
      (‖x - p‖ - d₀) * f p ^ lam ≤
        (δ / 2) * f p ^ lam + C * A.indicator (fun q ↦ f q ^ lam) p := by
    intro p hpM
    have hflam_nonneg : 0 ≤ f p ^ lam := by rw [hrpow_eq]; exact (Real.exp_pos _).le
    by_cases hpA : p ∈ A
    · rw [indicator_of_mem hpA]
      have h1 : (‖x - p‖ - d₀) * f p ^ lam ≤ C * f p ^ lam :=
        mul_le_mul_of_nonneg_right (hC_bound p hpM) hflam_nonneg
      have h2 : 0 ≤ (δ / 2) * f p ^ lam := mul_nonneg (half_pos hδ).le hflam_nonneg
      linarith
    · rw [indicator_of_notMem hpA, mul_zero, add_zero]
      have hge : f p₀ - εf ≤ f p := not_lt.mp fun hlt ↦ hpA ⟨hpM, hlt⟩
      have hexp_ge : Real.exp (-(d₀ + δ / 2)) ≤ Real.exp (-‖x - p‖) := by
        simpa [εf, f] using hge
      have hgap_le : ‖x - p‖ - d₀ ≤ δ / 2 := by
        linarith [Real.exp_le_exp.mp hexp_ge]
      exact mul_le_mul_of_nonneg_right hgap_le hflam_nonneg
  have hint_le :
      ∫ p in M, (‖x - p‖ - d₀) * f p ^ lam ∂μ ≤
        (δ / 2) * (∫ p in M, f p ^ lam ∂μ) + C * ∫ p in A, f p ^ lam ∂μ := by
    calc
      ∫ p in M, (‖x - p‖ - d₀) * f p ^ lam ∂μ
          ≤ ∫ p in M, ((δ / 2) * f p ^ lam + C * A.indicator (fun q ↦ f q ^ lam) p) ∂μ :=
            setIntegral_mono_on hint_diff
              ((hint_f.const_mul (δ / 2)).add (hint_ind.const_mul C)) hM_meas hptwise
      _ = (δ / 2) * (∫ p in M, f p ^ lam ∂μ) +
            C * ∫ p in M, A.indicator (fun q ↦ f q ^ lam) p ∂μ := by
            rw [integral_add (hint_f.const_mul (δ / 2)) (hint_ind.const_mul C),
              integral_const_mul, integral_const_mul]
      _ = (δ / 2) * (∫ p in M, f p ^ lam ∂μ) + C * ∫ p in A, f p ^ lam ∂μ := by
            congr 2
            rw [integral_indicator hA_meas, Measure.restrict_restrict hA_meas,
              inter_eq_left.mpr hA_sub]
  have hnonneg : 0 ≤ boundarySoftMinDist μ Ω lam x - d₀ :=
    sub_nonneg.mpr (infDist_le_boundarySoftMinDist hΩ_ne hΩ_bdd hμ_fin hμ_pos lam x)
  rw [Real.dist_eq, abs_of_nonneg hnonneg, hdiff_eq]
  have hdiv_le :
      (∫ p in M, (‖x - p‖ - d₀) * f p ^ lam ∂μ) / (∫ p in M, f p ^ lam ∂μ) ≤
        δ / 2 + C * ((∫ p in A, f p ^ lam ∂μ) / (∫ p in M, f p ^ lam ∂μ)) := by
    calc
      (∫ p in M, (‖x - p‖ - d₀) * f p ^ lam ∂μ) / (∫ p in M, f p ^ lam ∂μ)
          ≤ ((δ / 2) * (∫ p in M, f p ^ lam ∂μ) + C * ∫ p in A, f p ^ lam ∂μ) /
              (∫ p in M, f p ^ lam ∂μ) := div_le_div_of_nonneg_right hint_le hZ_pos.le
      _ = δ / 2 + C * ((∫ p in A, f p ^ lam ∂μ) / (∫ p in M, f p ^ lam ∂μ)) := by
            rw [add_div, mul_div_cancel_right₀ _ hZ_pos.ne', mul_div_assoc]
  linarith

/-- Any affine combination $\alpha(\lambda)\,\mathrm{SoftMin} + \beta(\lambda)\,\mathrm{LogConv}$
whose weights satisfy $\alpha(\lambda) + \beta(\lambda) = 1$ eventually and with bounded $\alpha$
converges to `Metric.infDist x (frontier Ω)` as $\lambda \to \infty$ (in particular for any
nonnegative blending weights summing to $1$). -/
theorem tendsto_convex_comb_boundarySoftMinDist_boundaryLogConvDist_atTop (d : ℕ)
    {μ : Measure E} {Ω : Set E} (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hμ_fin : μ (frontier Ω) < ∞) (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω))
    {α β : ℝ → ℝ} (hα : ∀ᶠ lam in atTop, 0 ≤ α lam) (hβ : ∀ᶠ lam in atTop, 0 ≤ β lam)
    (hsum : ∀ᶠ lam in atTop, α lam + β lam = 1) (x : E) :
    Tendsto (fun lam : ℝ ↦
      α lam * boundarySoftMinDist μ Ω lam x + β lam * boundaryLogConvDist d μ Ω lam x)
      atTop (𝓝 (Metric.infDist x (frontier Ω))) := by
  let d₀ : ℝ := Metric.infDist x (frontier Ω)
  have hsoft := tendsto_boundarySoftMinDist_atTop hΩ_ne hΩ_bdd hμ_fin hμ_pos x
  have hlog := tendsto_boundaryLogConvDist_atTop d hΩ_ne hΩ_bdd hμ_fin hμ_pos x
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsoft.eventually (Metric.ball_mem_nhds d₀ hε),
    hlog.eventually (Metric.ball_mem_nhds d₀ hε), hα, hβ, hsum] with
    lam hsoft_lt hlog_lt hα_nn hβ_nn hsum_eq
  rw [Real.dist_eq] at hsoft_lt hlog_lt ⊢
  have hα_le : α lam ≤ 1 := by linarith
  have hβ_le : β lam ≤ 1 := by linarith
  have h1 : α lam * boundarySoftMinDist μ Ω lam x + β lam * boundaryLogConvDist d μ Ω lam x - d₀ =
      α lam * (boundarySoftMinDist μ Ω lam x - d₀) +
        β lam * (boundaryLogConvDist d μ Ω lam x - d₀) := by
    calc
      α lam * boundarySoftMinDist μ Ω lam x + β lam * boundaryLogConvDist d μ Ω lam x - d₀
          = α lam * boundarySoftMinDist μ Ω lam x + β lam * boundaryLogConvDist d μ Ω lam x -
              (α lam + β lam) * d₀ := by rw [hsum_eq, one_mul]
      _ = α lam * (boundarySoftMinDist μ Ω lam x - d₀) +
            β lam * (boundaryLogConvDist d μ Ω lam x - d₀) := by ring
  rw [h1]
  calc
    |α lam * (boundarySoftMinDist μ Ω lam x - d₀) +
        β lam * (boundaryLogConvDist d μ Ω lam x - d₀)|
        ≤ |α lam * (boundarySoftMinDist μ Ω lam x - d₀)| +
            |β lam * (boundaryLogConvDist d μ Ω lam x - d₀)| := abs_add_le _ _
    _ = α lam * |boundarySoftMinDist μ Ω lam x - d₀| +
          β lam * |boundaryLogConvDist d μ Ω lam x - d₀| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα_nn, abs_of_nonneg hβ_nn]
    _ < α lam * ε + β lam * ε := by
          rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
          · have hβ1 : β lam = 1 := by linarith
            rw [← hα0, hβ1]
            linarith
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hsoft_lt hα_pos)
              (mul_le_mul_of_nonneg_left hlog_lt.le hβ_nn)
    _ = ε := by rw [← add_mul, hsum_eq, one_mul]

/-- **Continuous parametric logarithmic derivative (`HasDerivAt` form).**
For any nonempty bounded domain `Ω` whose boundary carries a finite measure `μ` with full relative
support, `t ↦ -Real.log (∫ p in frontier Ω, Real.exp (-t * ‖x - p‖) ∂μ)` has derivative
`boundarySoftMinDist μ Ω lam x` at every `lam : ℝ`. -/
theorem hasDerivAt_neg_log_setIntegral_exp {μ : Measure E} {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < ∞)
    (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω)) (x : E) (lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (∫ p in frontier Ω, Real.exp (-t * ‖x - p‖) ∂μ))
      (boundarySoftMinDist μ Ω lam x) lam := by
  let M : Set E := frontier Ω
  let ν : Measure E := μ.restrict M
  have hM_comp : IsCompact M := isCompact_frontier_of_isBounded hΩ_bdd
  have hM_meas : MeasurableSet M := isClosed_frontier.measurableSet
  have : IsFiniteMeasure ν := ⟨by simpa [ν, M, Measure.restrict_apply_univ] using hμ_fin⟩
  obtain ⟨R₀, hR₀⟩ := hM_comp.exists_bound_of_continuousOn
    (show Continuous (fun p : E ↦ ‖x - p‖) by fun_prop).continuousOn
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hR_bound : ∀ p ∈ M, ‖x - p‖ ≤ R := fun p hp ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hR₀ p hp).trans (le_max_left R₀ 0))
  let B : ℝ := R * Real.exp ((|lam| + 1) * R)
  have hF_deriv :
      HasDerivAt (fun t : ℝ ↦ ∫ p, Real.exp (-t * ‖x - p‖) ∂ν)
        (∫ p, -(‖x - p‖ * Real.exp (-lam * ‖x - p‖)) ∂ν) lam := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t p ↦ Real.exp (-t * ‖x - p‖))
      (F' := fun t p ↦ -(‖x - p‖ * Real.exp (-t * ‖x - p‖)))
      (bound := fun _ ↦ B)
      (Metric.ball_mem_nhds lam zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const B) ?_).2
    · exact Eventually.of_forall fun t ↦
        (show Continuous (fun p : E ↦ Real.exp (-t * ‖x - p‖)) by fun_prop).aestronglyMeasurable
    · exact integrableOn_frontier_of_continuousOn hΩ_bdd hμ_fin
        (show Continuous (fun p : E ↦ Real.exp (-lam * ‖x - p‖)) by fun_prop).continuousOn
    · exact (show Continuous (fun p : E ↦ -(‖x - p‖ * Real.exp (-lam * ‖x - p‖))) by
        fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hM_meas] with p hp t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hneg_t : -t ≤ |lam| + 1 := by
        have := neg_le_abs lam
        have := abs_sub_comm t lam ▸ le_abs_self (lam - t)
        linarith [abs_lt.mp ht]
      have hexp_le : Real.exp (-t * ‖x - p‖) ≤ Real.exp ((|lam| + 1) * R) := by
        refine Real.exp_le_exp.mpr ?_
        calc
          -t * ‖x - p‖ ≤ (|lam| + 1) * ‖x - p‖ :=
            mul_le_mul_of_nonneg_right hneg_t (norm_nonneg _)
          _ ≤ (|lam| + 1) * R :=
            mul_le_mul_of_nonneg_left (hR_bound p hp) (by positivity)
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul (hR_bound p hp) hexp_le (Real.exp_pos _).le hR_nonneg
    · refine Eventually.of_forall fun p t _ ↦ ?_
      have hlin : HasDerivAt (fun u : ℝ ↦ -u * ‖x - p‖) (-‖x - p‖) t := by
        simpa using (hasDerivAt_id t).neg.mul_const ‖x - p‖
      convert hlin.exp using 1
      ring
  have hZ_pos : 0 < ∫ p, Real.exp (-lam * ‖x - p‖) ∂ν :=
    setIntegral_frontier_exp_neg_mul_norm_pos hΩ_ne hΩ_bdd hμ_fin hμ_pos lam x
  have hlog := (hF_deriv.log hZ_pos.ne').neg
  convert hlog using 1
  rw [boundarySoftMinDist_def, integral_neg, neg_div, neg_neg]

/-- **Continuous parametric logarithmic derivative identity.**
Minus the derivative with respect to `lam` of `t ↦ Real.log (∫ p in frontier Ω, Real.exp (-t *
‖x - p‖) ∂μ)` equals `boundarySoftMinDist μ Ω lam x`. -/
theorem deriv_neg_log_setIntegral_exp {μ : Measure E} {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < ∞)
    (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω)) (x : E) (lam : ℝ) :
    -deriv (fun t : ℝ ↦ Real.log (∫ p in frontier Ω, Real.exp (-t * ‖x - p‖) ∂μ)) lam =
      boundarySoftMinDist μ Ω lam x := by
  have hd := (hasDerivAt_neg_log_setIntegral_exp hΩ_ne hΩ_bdd hμ_fin hμ_pos x lam).deriv
  rwa [deriv.fun_neg] at hd

end ContinuousConvergenceAndDeriv

/-! ### Concrete Non-Degenerate Instantiation on Euclidean Balls and Spheres -/

section BallSphereInstantiation

variable {d : ℕ}

/-- Normalized uniform surface probability measure on `Metric.sphere c R` in
`EuclideanSpace ℝ (Fin (d + 2))`, pushed forward to the ambient space from
`TauCeti.Probability.uniformSphereMeasure`. -/
noncomputable def sphereSurfaceProbMeasure (c : EuclideanSpace ℝ (Fin (d + 2))) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (d + 2))) :=
  ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map Subtype.val).map
    (fun u ↦ c + R • u)

/-- Definitional unfolding of `EuclideanGeometry.sphereSurfaceProbMeasure`. -/
theorem sphereSurfaceProbMeasure_def (c : EuclideanSpace ℝ (Fin (d + 2))) (R : ℝ) :
    sphereSurfaceProbMeasure c R =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map
        Subtype.val).map (fun u ↦ c + R • u) :=
  rfl

/-- `sphereSurfaceProbMeasure c R` is a probability measure on `EuclideanSpace ℝ (Fin (d + 2))`. -/
instance isProbabilityMeasure_sphereSurfaceProbMeasure
    (c : EuclideanSpace ℝ (Fin (d + 2))) (R : ℝ) :
    IsProbabilityMeasure (sphereSurfaceProbMeasure c R) := by
  rw [sphereSurfaceProbMeasure_def]
  infer_instance

/-- The boundary `frontier (Metric.ball c R)` has finite `sphereSurfaceProbMeasure c R` measure. -/
theorem sphereSurfaceProbMeasure_frontier_ball_lt_top
    (c : EuclideanSpace ℝ (Fin (d + 2))) (R : ℝ) :
    sphereSurfaceProbMeasure c R (frontier (Metric.ball c R)) < ∞ :=
  measure_lt_top _ _

/-- For `0 < R`, `sphereSurfaceProbMeasure c R` has full relative support
(`MeasureTheory.HasRelOpenPosMeasure`) on `frontier (Metric.ball c R) = Metric.sphere c R`. -/
theorem hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball
    (c : EuclideanSpace ℝ (Fin (d + 2))) {R : ℝ} (hR : 0 < R) :
    HasRelOpenPosMeasure (sphereSurfaceProbMeasure c R) (frontier (Metric.ball c R)) := by
  have hunit : HasRelOpenPosMeasure
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map Subtype.val)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
    HasRelOpenPosMeasure.uniformSphereMeasure_map_sphere
  have daff_cont : Continuous (fun u : EuclideanSpace ℝ (Fin (d + 2)) ↦ c + R • u) := by fun_prop
  have himg :
      (fun u : EuclideanSpace ℝ (Fin (d + 2)) ↦ c + R • u) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 =
        Metric.sphere c R := by
    ext p
    simp only [mem_image, Metric.mem_sphere, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one]
    · intro hp
      refine ⟨R⁻¹ • (p - c), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hp, inv_mul_cancel₀ hR.ne']
      · rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  rw [frontier_ball c hR.ne', ← himg, sphereSurfaceProbMeasure_def]
  exact hunit.map daff_cont daff_cont.measurable.aemeasurable

/-- Exact boundary distance formula on an open Euclidean ball: for every `x ∈ Metric.ball c R`,
`Metric.infDist x (frontier (Metric.ball c R)) = R - ‖x - c‖`. -/
theorem infDist_frontier_ball {c x : EuclideanSpace ℝ (Fin (d + 2))} {R : ℝ}
    (hx : x ∈ Metric.ball c R) :
    Metric.infDist x (frontier (Metric.ball c R)) = R - ‖x - c‖ := by
  have hx_lt : ‖x - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hR : 0 < R := (norm_nonneg _).trans_lt hx_lt
  rw [frontier_ball c hR.ne']
  have hsphere_ne : (Metric.sphere c R).Nonempty := NormedSpace.sphere_nonempty.mpr hR.le
  apply le_antisymm
  · rcases eq_or_ne x c with hxc | hne
    · subst hxc
      obtain ⟨u, hu⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (d + 2))) zero_le_one
      have hp_mem : x + R • u ∈ Metric.sphere x R := by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hR.le, hu, mul_one]
      calc
        Metric.infDist x (Metric.sphere x R) ≤ dist x (x + R • u) :=
          Metric.infDist_le_dist_of_mem hp_mem
        _ = R - ‖x - x‖ := by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hR.le, hu, mul_one, sub_self, norm_zero, sub_zero]
    · have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let u : EuclideanSpace ℝ (Fin (d + 2)) := ‖x - c‖⁻¹ • (x - c)
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hp_mem : c + R • u ∈ Metric.sphere c R := by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hR.le, hu_norm, mul_one]
      have hdist_p : dist x (c + R • u) = R - ‖x - c‖ := by
        have hsub : x - (c + R • u) = (1 - R * ‖x - c‖⁻¹) • (x - c) := by
          dsimp only [u]
          rw [sub_smul, one_smul, smul_smul]
          abel
        have hcoef_neg : 1 - R * ‖x - c‖⁻¹ < 0 := by
          have : 1 < R * ‖x - c‖⁻¹ := (lt_mul_inv_iff₀ hnorm_pos).mpr (by linarith)
          linarith
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_neg hcoef_neg]
        field_simp [hnorm_pos.ne']
        ring
      exact (Metric.infDist_le_dist_of_mem hp_mem).trans_eq hdist_p
  · refine (Metric.le_infDist hsphere_ne).mpr fun p hp ↦ ?_
    rw [Metric.mem_sphere, dist_eq_norm] at hp
    have htri : ‖p - c‖ ≤ ‖x - c‖ + ‖x - p‖ := by
      calc
        ‖p - c‖ = ‖(x - c) - (x - p)‖ := by congr 1; abel
        _ ≤ ‖x - c‖ + ‖x - p‖ := norm_sub_le _ _
    rw [dist_eq_norm]
    linarith

/-- Concrete instantiation of `MeasureTheory.tendsto_boundaryLogConvDist_atTop` on the Euclidean
ball `Metric.ball c R`: for every `x ∈ Metric.ball c R` and `k : ℕ`,
`boundaryLogConvDist k (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam x` converges to
`R - ‖x - c‖` as $\lambda \to \infty$. -/
theorem tendsto_boundaryLogConvDist_ball_atTop (k : ℕ)
    {c x : EuclideanSpace ℝ (Fin (d + 2))} {R : ℝ} (hx : x ∈ Metric.ball c R) :
    Tendsto (fun lam : ℝ ↦
      boundaryLogConvDist k (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam x)
      atTop (𝓝 (R - ‖x - c‖)) := by
  have hR : 0 < R :=
    (norm_nonneg (x - c)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  rw [← infDist_frontier_ball hx]
  exact tendsto_boundaryLogConvDist_atTop k (Metric.nonempty_ball.mpr hR) Metric.isBounded_ball
    (sphereSurfaceProbMeasure_frontier_ball_lt_top c R)
    (hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball c hR) x

/-- Concrete overestimation bound on `Metric.ball c R`: for every `x ∈ Metric.ball c R` and every
`lam : ℝ`, `R - ‖x - c‖ ≤ boundarySoftMinDist (sphereSurfaceProbMeasure c R) (Metric.ball c R)
lam x`. -/
theorem sub_norm_le_boundarySoftMinDist_ball {c x : EuclideanSpace ℝ (Fin (d + 2))} {R : ℝ}
    (hx : x ∈ Metric.ball c R) (lam : ℝ) :
    R - ‖x - c‖ ≤ boundarySoftMinDist (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam x := by
  have hR : 0 < R :=
    (norm_nonneg (x - c)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  rw [← infDist_frontier_ball hx]
  exact infDist_le_boundarySoftMinDist (Metric.nonempty_ball.mpr hR) Metric.isBounded_ball
    (sphereSurfaceProbMeasure_frontier_ball_lt_top c R)
    (hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball c hR) lam x

/-- Strict overestimation on `Metric.ball c R` off the center: for every `x ∈ Metric.ball c R`
with `x ≠ c` and every `lam : ℝ`,
`R - ‖x - c‖ < boundarySoftMinDist (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam x`. -/
theorem sub_norm_lt_boundarySoftMinDist_ball_of_ne {c x : EuclideanSpace ℝ (Fin (d + 2))} {R : ℝ}
    (hx : x ∈ Metric.ball c R) (hne : x ≠ c) (lam : ℝ) :
    R - ‖x - c‖ < boundarySoftMinDist (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam x := by
  have hx_lt : ‖x - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hR : 0 < R := (norm_nonneg _).trans_lt hx_lt
  have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u : EuclideanSpace ℝ (Fin (d + 2)) := ‖x - c‖⁻¹ • (x - c)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  let q : EuclideanSpace ℝ (Fin (d + 2)) := c - R • u
  have hq_mem : q ∈ frontier (Metric.ball c R) := by
    rw [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm]
    dsimp only [q]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hq_norm : ‖x - q‖ = R + ‖x - c‖ := by
    have hsub : x - q = (1 + R * ‖x - c‖⁻¹) • (x - c) := by
      dsimp only [q, u]
      rw [add_smul, one_smul, smul_smul]
      abel
    have hcoef_pos : 0 < 1 + R * ‖x - c‖⁻¹ := by positivity
    rw [hsub, norm_smul, Real.norm_of_nonneg hcoef_pos.le]
    field_simp [hnorm_pos.ne']
    ring
  rw [← infDist_frontier_ball hx]
  refine infDist_lt_boundarySoftMinDist (Metric.nonempty_ball.mpr hR) Metric.isBounded_ball
    (sphereSurfaceProbMeasure_frontier_ball_lt_top c R)
    (hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball c hR) lam ⟨q, hq_mem, ?_⟩
  rw [infDist_frontier_ball hx, hq_norm]
  linarith

/-- Sharpness of `x ≠ c` in `sub_norm_lt_boundarySoftMinDist_ball_of_ne`: at the center `x = c` of
`Metric.ball c R` (`0 < R`), every boundary point has distance `R`, so `boundarySoftMinDist`
equals `R` identically for all `lam : ℝ`. -/
theorem boundarySoftMinDist_ball_center (c : EuclideanSpace ℝ (Fin (d + 2))) {R : ℝ} (hR : 0 < R)
    (lam : ℝ) :
    boundarySoftMinDist (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam c = R := by
  have hZ_pos := setIntegral_frontier_exp_neg_mul_norm_pos (Metric.nonempty_ball.mpr hR)
    Metric.isBounded_ball (sphereSurfaceProbMeasure_frontier_ball_lt_top c R)
    (hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball c hR) lam c
  have hnum_eq :
      (∫ p in frontier (Metric.ball c R), ‖c - p‖ * Real.exp (-lam * ‖c - p‖)
        ∂sphereSurfaceProbMeasure c R) =
        R * ∫ p in frontier (Metric.ball c R), Real.exp (-lam * ‖c - p‖)
          ∂sphereSurfaceProbMeasure c R := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun p hp ↦ ?_
    rw [frontier_ball c hR.ne', Metric.mem_sphere, dist_comm, dist_eq_norm] at hp
    rw [hp]
  rw [boundarySoftMinDist_def, hnum_eq, mul_div_cancel_right₀ _ hZ_pos.ne']

/-- Concrete instantiation of `MeasureTheory.tendsto_boundarySoftMinDist_atTop` on
`Metric.ball c R`: for every `x ∈ Metric.ball c R` (including `x = c`, where the set of nearest
boundary points is the entire `(d + 1)`-sphere), `boundarySoftMinDist (sphereSurfaceProbMeasure c
R) (Metric.ball c R) lam x` converges to `R - ‖x - c‖` as $\lambda \to \infty$. -/
theorem tendsto_boundarySoftMinDist_ball_atTop {c x : EuclideanSpace ℝ (Fin (d + 2))} {R : ℝ}
    (hx : x ∈ Metric.ball c R) :
    Tendsto (fun lam : ℝ ↦
      boundarySoftMinDist (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam x)
      atTop (𝓝 (R - ‖x - c‖)) := by
  have hR : 0 < R :=
    (norm_nonneg (x - c)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  rw [← infDist_frontier_ball hx]
  exact tendsto_boundarySoftMinDist_atTop (Metric.nonempty_ball.mpr hR) Metric.isBounded_ball
    (sphereSurfaceProbMeasure_frontier_ball_lt_top c R)
    (hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball c hR) x

/-- Concrete continuous logarithmic derivative identity on `Metric.ball c R` (`0 < R`). -/
theorem deriv_neg_log_setIntegral_exp_ball (c : EuclideanSpace ℝ (Fin (d + 2))) {R : ℝ}
    (hR : 0 < R) (x : EuclideanSpace ℝ (Fin (d + 2))) (lam : ℝ) :
    -deriv (fun t : ℝ ↦
      Real.log (∫ p in frontier (Metric.ball c R), Real.exp (-t * ‖x - p‖)
        ∂sphereSurfaceProbMeasure c R)) lam =
      boundarySoftMinDist (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam x :=
  deriv_neg_log_setIntegral_exp (Metric.nonempty_ball.mpr hR) Metric.isBounded_ball
    (sphereSurfaceProbMeasure_frontier_ball_lt_top c R)
    (hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball c hR) x lam

end BallSphereInstantiation

end Papers.arxiv_2412_09200
