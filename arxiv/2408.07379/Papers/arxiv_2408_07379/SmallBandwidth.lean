module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Edmond Chow, Yuanzhe Xi,
   "Posterior Covariance Structures in Gaussian Processes", arXiv:2408.07379 (v1),
   https://arxiv.org/abs/2408.07379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07379.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Posterior Covariance Structures in Gaussian Processes: Small Bandwidth Case

Formalization of Section 3.1 of *Posterior Covariance Structures in
Gaussian Processes* (`arXiv:2408.07379v1`), proving upper bounds, asymptotic limits, lower bounds,
and posterior variance lower bounds in the small-bandwidth regime under standard Lean axioms.

## Main declarations

- **Kriging weight norms and $\Gamma_p$**:
  `Papers.arxiv_2408_07379.gammaConst`,
  `Papers.arxiv_2408_07379.norm_toLp_krigingWeights_node`,
  `Papers.arxiv_2408_07379.tendsto_norm_toLp_krigingWeights_cocompact`,
  `Papers.arxiv_2408_07379.exists_closedBall_norm_krigingWeights_lt_half`,
  `Papers.arxiv_2408_07379.bddAbove_range_norm_krigingWeights`,
  `Papers.arxiv_2408_07379.exists_isMaxOn_norm_krigingWeights`,
  `Papers.arxiv_2408_07379.one_le_gammaConst`,
  `Papers.arxiv_2408_07379.norm_krigingWeights_le_gammaConst`.
- **Small-bandwidth upper bounds**:
  `Papers.arxiv_2408_07379.abs_dotProduct_kernel_krigingWeights_le`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_of_dist_left`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_of_dist_right`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_max`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_gammaConst`.
- **Zero-bandwidth limits**:
  `Papers.arxiv_2408_07379.tendsto_gammaConst_one`,
  `Papers.arxiv_2408_07379.tendsto_posteriorCov_zero`.
- **Small-bandwidth lower bounds & variance**:
  `Papers.arxiv_2408_07379.lower_bound_abs_posteriorCov_of_dist_left`,
  `Papers.arxiv_2408_07379.lower_bound_abs_posteriorCov_of_dist_right`,
  `Papers.arxiv_2408_07379.lower_bound_abs_posteriorCov_max`,
  `Papers.arxiv_2408_07379.lower_bound_abs_posteriorCov_gammaConst`,
  `Papers.arxiv_2408_07379.posteriorVar_ge_of_dist`.
- **Intended-domain joint non-vacuity**:
  concrete 2-dimensional 2-node witness verifying joint satisfiability of the hypotheses of
  `abs_posteriorCov_le_gammaConst`, `lower_bound_abs_posteriorCov_gammaConst`, and
  `posteriorVar_ge_of_dist`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2408.07379v1`), Section 3.1:
- `\eqref{eq:Gamma}` and the compactness argument for $\Gamma_p$: `gammaConst`,
  `exists_closedBall_norm_krigingWeights_lt_half`, `exists_isMaxOn_norm_krigingWeights`.
- Theorem, `\eqref{eq:RxyCase1far}`, `\eqref{eq:RxyCase1Gamma}`:
  `abs_posteriorCov_le_of_dist_left`, `abs_posteriorCov_le_of_dist_right`,
  `abs_posteriorCov_le_max`, `abs_posteriorCov_le_gammaConst`.
- Proposition: `tendsto_gammaConst_one`, `tendsto_posteriorCov_zero`.
- Theorem, `\eqref{eq:RxyCase1near}`, `\eqref{eq:RxyLower}`:
  `lower_bound_abs_posteriorCov_of_dist_left`, `lower_bound_abs_posteriorCov_of_dist_right`,
  `lower_bound_abs_posteriorCov_max`, `lower_bound_abs_posteriorCov_gammaConst`.
- Corollary: `posteriorVar_ge_of_dist`.

## Formalization Notes

In `\eqref{eq:RxyCase1far}` and `\eqref{eq:RxyCase1near}`, the disjunctive condition
$\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
$\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ requires
$\max(\|K_{SS}^{-1} K_{Sy}\|_2, \|K_{SS}^{-1} K_{Sx}\|_2)$ in place of $\|K_{SS}^{-1} K_{Sy}\|_2$
when only $\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ holds; both asymmetric branches and
the repaired `max` form are proved below, while `\eqref{eq:RxyCase1Gamma}` and `\eqref{eq:RxyLower}`
hold as stated. See `Papers/arxiv_2408_07379/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Matrix Metric
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07379

/-! ### 1. Kriging Weight Norms and $\Gamma_p$ -/

section GammaConst

/-- The supremum $\ell_p$ norm of the Kriging weight vector over $\mathbb{R}^d$:
$\Gamma_p = \sup_{y \in \mathbb{R}^d} \|K_{SS}^{-1} K_{Sy}\|_p$. -/
noncomputable def gammaConst {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ≥0∞) (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  ⨆ y : EuclideanSpace ℝ (Fin d), ‖WithLp.toLp p (krigingWeights s ρ y)‖

/-- Definitional unfolding of `gammaConst`. -/
theorem gammaConst_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ≥0∞) (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    gammaConst p s ρ =
      ⨆ y : EuclideanSpace ℝ (Fin d), ‖WithLp.toLp p (krigingWeights s ρ y)‖ := by rfl

/-- At an observation node $s_i \in S$, the $\ell_p$ norm of the Kriging weight vector equals $1$:
$\|K_{SS}^{-1} K_{S s_i}\|_p = 1$. -/
theorem norm_toLp_krigingWeights_node {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ι) :
    ‖WithLp.toLp p (krigingWeights s ρ (s i))‖ = 1 := by
  rw [krigingWeights_node hρ hs i, PiLp.toLp_single, PiLp.norm_single, norm_one]

private lemma continuous_norm_toLp_krigingWeights {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖WithLp.toLp p (krigingWeights s ρ y)‖) := by
  have htoLp : Continuous (WithLp.toLp p : (ι → ℝ) → PiLp p (fun _ : ι ↦ ℝ)) :=
    (PiLp.continuousLinearEquiv p ℝ (fun _ : ι ↦ ℝ)).symm.continuous
  exact (htoLp.comp (continuous_krigingWeights s ρ)).norm

private lemma tendsto_gaussianCov_node_cocompact {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussianCov ρ u y)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    tendsto_norm_cocompact_atTop
  have hdiff : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖u - y‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
    refine tendsto_atTop_mono (fun y ↦ ?_) (tendsto_atTop_add_const_right _ (-‖u‖) hnorm)
    have hle := norm_sub_norm_le y u
    rw [norm_sub_rev] at hle
    linarith
  have hsq : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖u - y‖ ^ 2 / (2 * ρ ^ 2))
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
    have hpow := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiff
    exact hpow.atTop_div_const (by positivity)
  have hneg : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ -(‖u - y‖ ^ 2 / (2 * ρ ^ 2)))
      (cocompact (EuclideanSpace ℝ (Fin d))) atBot :=
    tendsto_neg_atTop_atBot.comp hsq
  have hexp : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(‖u - y‖ ^ 2 / (2 * ρ ^ 2))))
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa only [gaussianCov_eq_exp] using hexp

/-- As $y \to \infty$ (along the cocompact filter on $\mathbb{R}^d$), the $\ell_p$ norm of the
Kriging weights tends to $0$: $\|K_{SS}^{-1} K_{Sy}\|_p \to 0$. -/
theorem tendsto_norm_toLp_krigingWeights_cocompact {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖WithLp.toLp p (krigingWeights s ρ y)‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hvec : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ fun i : ι ↦ gaussianCov ρ (s i) y)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 (0 : ι → ℝ)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_gaussianCov_node_cocompact hρ (s i)
  have hlin : Continuous (fun v : ι → ℝ ↦
      ‖WithLp.toLp p ((kernelMatrix (gaussianCov ρ) s s)⁻¹ *ᵥ v)‖) := by
    have hmul : Continuous (fun v : ι → ℝ ↦ (kernelMatrix (gaussianCov ρ) s s)⁻¹ *ᵥ v) := by
      rw [continuous_pi_iff]
      intro i
      simp_rw [Matrix.mulVec, dotProduct]
      fun_prop
    exact ((PiLp.continuousLinearEquiv p ℝ (fun _ : ι ↦ ℝ)).symm.continuous.comp hmul).norm
  have h0 : ‖WithLp.toLp p ((kernelMatrix (gaussianCov ρ) s s)⁻¹ *ᵥ (0 : ι → ℝ))‖ = 0 := by
    simp
  have hcomp := (hlin.tendsto 0).comp hvec
  rw [h0] at hcomp
  simpa only [Function.comp_def, krigingWeights_def] using hcomp

/-- There exists a closed ball $B = \overline{B}(0, R)$ containing all nodes $S$ outside which the
$\ell_p$ norm of the Kriging weights is strictly less than $1 / 2$. -/
theorem exists_closedBall_norm_krigingWeights_lt_half {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ R > 0, (∀ i : ι, s i ∈ Metric.closedBall 0 R) ∧
      ∀ y : EuclideanSpace ℝ (Fin d), y ∉ Metric.closedBall 0 R →
        ‖WithLp.toLp p (krigingWeights s ρ y)‖ < 1 / 2 := by
  have hev : ∀ᶠ y in cocompact (EuclideanSpace ℝ (Fin d)),
      ‖WithLp.toLp p (krigingWeights s ρ y)‖ < 1 / 2 :=
    (tendsto_norm_toLp_krigingWeights_cocompact hρ s p).eventually (gt_mem_nhds (by norm_num))
  rw [← cobounded_eq_cocompact] at hev
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin d))).eventually_iff.mp
      hev
  let R : ℝ := max 1 (max R₀ (∑ i : ι, ‖s i‖))
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun i ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hsum : ‖s i‖ ≤ ∑ j : ι, ‖s j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (s j)) (Finset.mem_univ i)
    exact hsum.trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine hR₀.2 fun hy0 ↦ hy ?_
    exact Metric.closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_right _ _)) hy0

/-- Boundedness above of the range of $y \mapsto \|K_{SS}^{-1} K_{Sy}\|_p$ on $\mathbb{R}^d$. -/
theorem bddAbove_range_norm_krigingWeights {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖WithLp.toLp p (krigingWeights s ρ y)‖) := by
  obtain ⟨R, _, _, hlt⟩ := exists_closedBall_norm_krigingWeights_lt_half hρ s p
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  have himg : BddAbove ((fun y ↦ ‖WithLp.toLp p (krigingWeights s ρ y)‖) ''
      Metric.closedBall 0 R) :=
    (hcomp.image (continuous_norm_toLp_krigingWeights p s ρ)).bddAbove
  obtain ⟨M, hM⟩ := himg
  refine ⟨max M (1 / 2), ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · exact (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  · exact (hlt y hy).le.trans (le_max_right _ _)

/-- Existence of a global maximizer of $y \mapsto \|K_{SS}^{-1} K_{Sy}\|_p$ inside a closed ball
containing $S$, realizing $\Gamma_p$. -/
theorem exists_isMaxOn_norm_krigingWeights {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ R > 0, ∃ y₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      (∀ i : ι, s i ∈ Metric.closedBall 0 R) ∧
      (∀ y : EuclideanSpace ℝ (Fin d),
        ‖WithLp.toLp p (krigingWeights s ρ y)‖ ≤ ‖WithLp.toLp p (krigingWeights s ρ y₀)‖) ∧
      ‖WithLp.toLp p (krigingWeights s ρ y₀)‖ = gammaConst p s ρ := by
  obtain ⟨R, hR, hsB, hlt⟩ := exists_closedBall_norm_krigingWeights_lt_half hρ s p
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨y₀, hy₀B, hy₀max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMaxOn
      hne (continuous_norm_toLp_krigingWeights p s ρ).continuousOn
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hge1 : 1 ≤ ‖WithLp.toLp p (krigingWeights s ρ y₀)‖ := by
    calc (1 : ℝ) = ‖WithLp.toLp p (krigingWeights s ρ (s i₀))‖ :=
          (norm_toLp_krigingWeights_node hρ hs p i₀).symm
      _ ≤ ‖WithLp.toLp p (krigingWeights s ρ y₀)‖ := hy₀max (hsB i₀)
  have hglob : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖WithLp.toLp p (krigingWeights s ρ y)‖ ≤ ‖WithLp.toLp p (krigingWeights s ρ y₀)‖ := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hy₀max hy
    · exact (hlt y hy).le.trans (by linarith)
  refine ⟨R, hR, y₀, hy₀B, hsB, hglob, ?_⟩
  rw [gammaConst_def]
  exact le_antisymm (le_ciSup (bddAbove_range_norm_krigingWeights hρ s p) y₀) (ciSup_le hglob)

/-- For nonempty pairwise distinct nodes and $\rho > 0$, $\Gamma_p \ge 1$. -/
theorem one_le_gammaConst {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    1 ≤ gammaConst p s ρ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  calc (1 : ℝ) = ‖WithLp.toLp p (krigingWeights s ρ (s i₀))‖ :=
        (norm_toLp_krigingWeights_node hρ hs p i₀).symm
    _ ≤ gammaConst p s ρ := by
        rw [gammaConst_def]
        exact le_ciSup (bddAbove_range_norm_krigingWeights hρ s p) (s i₀)

/-- Pointwise bound on the $\ell_p$ norm of Kriging weights by $\Gamma_p$:
$\|K_{SS}^{-1} K_{Sy}\|_p \le \Gamma_p$. -/
theorem norm_krigingWeights_le_gammaConst {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp p (krigingWeights s ρ y)‖ ≤ gammaConst p s ρ := by
  rw [gammaConst_def]
  exact le_ciSup (bddAbove_range_norm_krigingWeights hρ s p) y

end GammaConst

/-! ### 2. Small-Bandwidth Upper Bounds -/

section UpperBound

private lemma gaussianCov_le_exp_neg_sq_of_dist {d : ℕ} {ι : Type*}
    {ρ ωhat : ℝ} (hρ : 0 < ρ) (hωhat : 0 ≤ ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x) (i : ι) :
    gaussianCov ρ x (s i) ≤ Real.exp (-ωhat ^ 2) := by
  rw [gaussianCov_eq_exp, Real.exp_le_exp]
  have hle : Real.sqrt 2 * ωhat * ρ ≤ ‖x - s i‖ :=
    hdist.trans (pointSetDist_le_dist s x i)
  have hsq : (Real.sqrt 2 * ωhat * ρ) ^ 2 ≤ ‖x - s i‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  have h2 : (Real.sqrt 2 * ωhat * ρ) ^ 2 = 2 * ρ ^ 2 * ωhat ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [h2] at hsq
  have hdiv : ωhat ^ 2 ≤ ‖x - s i‖ ^ 2 / (2 * ρ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- Bound on the cross term $|K_{xS} K_{SS}^{-1} K_{Sy}|$ when
$\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$:
$|K_{xS} (K_{SS}^{-1} K_{Sy})| \le e^{-\hat{\omega}^2} \sqrt{r} \|K_{SS}^{-1} K_{Sy}\|_2$. -/
theorem abs_dotProduct_kernel_krigingWeights_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ωhat : ℝ} (hρ : 0 < ρ) (hωhat : 0 ≤ ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x) :
    |dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y)| ≤
      Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) *
        ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ := by
  have hcs : |dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y)| ≤
      Real.sqrt (∑ i : ι, (gaussianCov ρ x (s i)) ^ 2) *
        Real.sqrt (∑ i : ι, (krigingWeights s ρ y i) ^ 2) := by
    have h1 : |dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y)| ≤
        ∑ i : ι, |gaussianCov ρ x (s i)| * |krigingWeights s ρ y i| := by
      simpa only [dotProduct, abs_mul] using
        Finset.abs_sum_le_sum_abs (fun i : ι ↦ gaussianCov ρ x (s i) * krigingWeights s ρ y i)
          Finset.univ
    have h2 : (∑ i : ι, |gaussianCov ρ x (s i)| * |krigingWeights s ρ y i|) ^ 2 ≤
        (∑ i : ι, (gaussianCov ρ x (s i)) ^ 2) *
          (∑ i : ι, (krigingWeights s ρ y i) ^ 2) := by
      simpa only [sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : ι ↦ |gaussianCov ρ x (s i)|) (fun i : ι ↦ |krigingWeights s ρ y i|)
    have hsqrt : ∑ i : ι, |gaussianCov ρ x (s i)| * |krigingWeights s ρ y i| ≤
        Real.sqrt (∑ i : ι, (gaussianCov ρ x (s i)) ^ 2) *
          Real.sqrt (∑ i : ι, (krigingWeights s ρ y i) ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le h2
    exact h1.trans hsqrt
  have hnorm2 : ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ =
      Real.sqrt (∑ i : ι, (krigingWeights s ρ y i) ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  have hk_sum : ∑ i : ι, (gaussianCov ρ x (s i)) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Real.exp (-ωhat ^ 2)) ^ 2 := by
    calc ∑ i : ι, (gaussianCov ρ x (s i)) ^ 2
        ≤ ∑ _i : ι, (Real.exp (-ωhat ^ 2)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (gaussianCov_pos ρ x (s i)).le
            (gaussianCov_le_exp_neg_sq_of_dist hρ hωhat hdist i) 2
      _ = (Fintype.card ι : ℝ) * (Real.exp (-ωhat ^ 2)) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hk_sqrt : Real.sqrt (∑ i : ι, (gaussianCov ρ x (s i)) ^ 2) ≤
      Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) := by
    calc Real.sqrt (∑ i : ι, (gaussianCov ρ x (s i)) ^ 2)
        ≤ Real.sqrt ((Fintype.card ι : ℝ) * (Real.exp (-ωhat ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hk_sum
      _ = Real.sqrt (Fintype.card ι) * Real.sqrt ((Real.exp (-ωhat ^ 2)) ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) := by
          rw [Real.sqrt_sq (Real.exp_pos _).le]
  rw [← hnorm2] at hcs
  calc |dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y)|
      ≤ Real.sqrt (∑ i : ι, (gaussianCov ρ x (s i)) ^ 2) *
          ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ := hcs
    _ ≤ (Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2)) *
          ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ :=
        mul_le_mul_of_nonneg_right hk_sqrt (norm_nonneg _)
    _ = Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) *
          ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ := by ring

private lemma gaussianCov_le_exp_neg_sq_pair {d : ℕ} {ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 ≤ ω)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : Real.sqrt 2 * ω * ρ ≤ ‖x - y‖) :
    gaussianCov ρ x y ≤ Real.exp (-ω ^ 2) := by
  rw [gaussianCov_eq_exp, Real.exp_le_exp]
  have hsq : (Real.sqrt 2 * ω * ρ) ^ 2 ≤ ‖x - y‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hxy 2
  have h2 : (Real.sqrt 2 * ω * ρ) ^ 2 = 2 * ρ ^ 2 * ω ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [h2] at hsq
  have hdiv : ω ^ 2 ≤ ‖x - y‖ ^ 2 / (2 * ρ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- Small-bandwidth posterior covariance upper bound (left-distance branch): for $\rho > 0$,
$\omega \ge 0$, and $\hat{\omega} \ge 0$, if $\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$
and $\|x - y\| \ge \sqrt{2}\omega\rho$, then
$|R_{S,\rho}(x, y)| \le e^{-\omega^2} + e^{-\hat{\omega}^2}\sqrt{r}\|K_{SS}^{-1} K_{Sy}\|_2$. -/
theorem abs_posteriorCov_le_of_dist_left {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ω ωhat : ℝ} (hρ : 0 < ρ) (hω : 0 ≤ ω) (hωhat : 0 ≤ ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x)
    (hxy : Real.sqrt 2 * ω * ρ ≤ ‖x - y‖) :
    |posteriorCov s ρ x y| ≤ Real.exp (-ω ^ 2) +
      Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) *
        ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ := by
  rw [posteriorCov_eq_sub_dotProduct_krigingWeights]
  have htri : |gaussianCov ρ x y -
      dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y)| ≤
      |gaussianCov ρ x y| +
        |dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y)| :=
    abs_sub _ _
  have hk : |gaussianCov ρ x y| ≤ Real.exp (-ω ^ 2) := by
    rw [abs_of_pos (gaussianCov_pos ρ x y)]
    exact gaussianCov_le_exp_neg_sq_pair hρ hω hxy
  exact htri.trans (add_le_add hk (abs_dotProduct_kernel_krigingWeights_le hρ hωhat hdist))

/-- Small-bandwidth posterior covariance upper bound (right-distance branch): for $\rho > 0$,
$\omega \ge 0$, and $\hat{\omega} \ge 0$, if $\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$
and $\|x - y\| \ge \sqrt{2}\omega\rho$, then
$|R_{S,\rho}(x, y)| \le e^{-\omega^2} + e^{-\hat{\omega}^2}\sqrt{r}\|K_{SS}^{-1} K_{Sx}\|_2$. -/
theorem abs_posteriorCov_le_of_dist_right {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ω ωhat : ℝ} (hρ : 0 < ρ) (hω : 0 ≤ ω) (hωhat : 0 ≤ ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y)
    (hxy : Real.sqrt 2 * ω * ρ ≤ ‖x - y‖) :
    |posteriorCov s ρ x y| ≤ Real.exp (-ω ^ 2) +
      Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) *
        ‖WithLp.toLp 2 (krigingWeights s ρ x)‖ := by
  rw [posteriorCov_symm]
  exact abs_posteriorCov_le_of_dist_left hρ hω hωhat hdist (by simpa [norm_sub_rev] using hxy)

/-- Symmetric disjunctive small-bandwidth posterior covariance upper bound: for $\rho > 0$,
$\omega \ge 0$, and $\hat{\omega} \ge 0$, if $\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$
or $\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$, and $\|x - y\| \ge \sqrt{2}\omega\rho$,
then $|R_{S,\rho}(x, y)| \le e^{-\omega^2}
+ e^{-\hat{\omega}^2}\sqrt{r}\max(\|K_{SS}^{-1} K_{Sy}\|_2, \|K_{SS}^{-1} K_{Sx}\|_2)$. -/
theorem abs_posteriorCov_le_max {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ω ωhat : ℝ} (hρ : 0 < ρ) (hω : 0 ≤ ω) (hωhat : 0 ≤ ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x ∨
      Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y)
    (hxy : Real.sqrt 2 * ω * ρ ≤ ‖x - y‖) :
    |posteriorCov s ρ x y| ≤ Real.exp (-ω ^ 2) +
      Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) *
        max ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ ‖WithLp.toLp 2 (krigingWeights s ρ x)‖ := by
  have hc : 0 ≤ Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) := by positivity
  rcases hdist with hx | hy
  · refine (abs_posteriorCov_le_of_dist_left hρ hω hωhat hx hxy).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hc) _
  · refine (abs_posteriorCov_le_of_dist_right hρ hω hωhat hy hxy).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hc) _

/-- Global small-bandwidth posterior covariance upper bound in terms of $\Gamma_2$: for a finite
nonempty node family $S$, bandwidth $\rho > 0$, $\omega > 0$, and $\hat{\omega} > 0$, if
$\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
$\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$, and $\|x - y\| \ge \sqrt{2}\omega\rho$,
then $|R_{S,\rho}(x, y)| \le e^{-\omega^2} + e^{-\hat{\omega}^2}\sqrt{r}\,\Gamma_2$. -/
theorem abs_posteriorCov_le_gammaConst {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ρ ω ωhat : ℝ} (hρ : 0 < ρ) (hω : 0 < ω) (hωhat : 0 < ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x ∨
      Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y)
    (hxy : Real.sqrt 2 * ω * ρ ≤ ‖x - y‖) :
    |posteriorCov s ρ x y| ≤ Real.exp (-ω ^ 2) +
      Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) * gammaConst 2 s ρ := by
  have hc : 0 ≤ Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) := by positivity
  have hmax : max ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ ‖WithLp.toLp 2 (krigingWeights s ρ x)‖ ≤
      gammaConst 2 s ρ :=
    max_le (norm_krigingWeights_le_gammaConst hρ s 2 y)
      (norm_krigingWeights_le_gammaConst hρ s 2 x)
  exact (abs_posteriorCov_le_max hρ hω.le hωhat.le hdist hxy).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hmax hc) _)

end UpperBound

/-! ### 3. Zero-Bandwidth Limits -/

section SmallBandwidthLimit

private lemma gammaConst_eq_one_of_card_eq_one {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hcard : Fintype.card ι = 1) {ρ : ℝ} (hρ : 0 < ρ)
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    gammaConst p s ρ = 1 := by
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmat : kernelMatrix (gaussianCov ρ) s s = (1 : Matrix ι ι ℝ) := by
    ext i j
    rw [Subsingleton.elim i j, kernelMatrix_apply, gaussianCov_self, Matrix.one_apply_eq]
  have hle : gammaConst p s ρ ≤ 1 := by
    rw [gammaConst_def]
    refine ciSup_le fun y ↦ ?_
    have hw : krigingWeights s ρ y = Pi.single i₀ (gaussianCov ρ (s i₀) y) := by
      ext i
      rw [Subsingleton.elim i i₀, krigingWeights_def, hmat, inv_one, Matrix.one_mulVec,
        Pi.single_eq_same]
    rw [hw, PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (gaussianCov_pos ρ (s i₀) y)]
    exact gaussianCov_le_one ρ (s i₀) y
  exact le_antisymm hle (one_le_gammaConst hρ hs p)

private lemma norm_toLp_krigingWeights_uniform_bound {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ i j : ι, i ≠ j → δ ≤ ‖s i - s j‖)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hη : (Fintype.card ι : ℝ) ^ 2 * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))) < 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp p (krigingWeights s ρ y)‖ ≤
      (1 + (Fintype.card ι : ℝ) * Real.exp (-(δ ^ 2 / (8 * ρ ^ 2)))) /
        (1 - (Fintype.card ι : ℝ) ^ 2 * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2)))) := by
  let r : ℝ := (Fintype.card ι : ℝ)
  let ky : ι → ℝ := fun i ↦ gaussianCov ρ (s i) y
  let w : ι → ℝ := krigingWeights s ρ y
  let E : Matrix ι ι ℝ := kernelMatrix (gaussianCov ρ) s s - 1
  let η : ℝ := r ^ 2 * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2)))
  have hsingle_norm : ∀ i : ι, ‖WithLp.toLp p (Pi.single i (1 : ℝ) : ι → ℝ)‖ = 1 :=
    fun i ↦ by
      rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hdecomp : ∀ (u : ι → ℝ),
      WithLp.toLp p u = ∑ i : ι, u i • WithLp.toLp p (Pi.single i (1 : ℝ) : ι → ℝ) := by
    intro u
    have hu : u = ∑ i : ι, u i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    change (WithLp.linearEquiv p ℝ (ι → ℝ)).symm u =
      ∑ i : ι, u i • (WithLp.linearEquiv p ℝ (ι → ℝ)).symm (Pi.single i (1 : ℝ) : ι → ℝ)
    nth_rw 1 [hu]
    rw [map_sum]
    simp only [map_smul]
  have hbound_vec : ∀ (u : ι → ℝ) {C : ℝ}, (∀ i, |u i| ≤ C) →
      ‖WithLp.toLp p u‖ ≤ r * C := by
    intro u C huC
    rw [hdecomp u]
    calc ‖∑ i : ι, u i • WithLp.toLp p (Pi.single i (1 : ℝ) : ι → ℝ)‖
        ≤ ∑ i : ι, ‖u i • WithLp.toLp p (Pi.single i (1 : ℝ) : ι → ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : ι, |u i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, hsingle_norm i, mul_one]
      _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ ↦ huC i
      _ = r * C := by simp [r, Finset.sum_const, nsmul_eq_mul]
  have hE_entry : ∀ i j : ι, |E i j| ≤ if i = j then 0 else Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [E, kernelMatrix_apply, gaussianCov_self]
    · simp only [E, Matrix.sub_apply, kernelMatrix_apply, Matrix.one_apply_ne hij, sub_zero,
        hij, ↓reduceIte, abs_of_pos (gaussianCov_pos ρ (s i) (s j))]
      rw [gaussianCov_eq_exp, Real.exp_le_exp]
      have hsq : δ ^ 2 ≤ ‖s i - s j‖ ^ 2 :=
        pow_le_pow_left₀ hδ.le (hsep i j hij) 2
      have hdiv : δ ^ 2 / (2 * ρ ^ 2) ≤ ‖s i - s j‖ ^ 2 / (2 * ρ ^ 2) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith
  have hEw_entry : ∀ i : ι, |(E *ᵥ w) i| ≤ r * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))) *
      ‖WithLp.toLp p w‖ := by
    intro i
    calc |(E *ᵥ w) i|
        = |∑ j : ι, E i j * w j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : ι, |E i j| * |w j| := by
          simpa only [abs_mul] using
            Finset.abs_sum_le_sum_abs (fun j : ι ↦ E i j * w j) Finset.univ
      _ ≤ ∑ j : ι, Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))) * ‖WithLp.toLp p w‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hEij : |E i j| ≤ Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))) := by
            refine (hE_entry i j).trans ?_
            split_ifs
            · exact (Real.exp_pos _).le
            · exact le_rfl
          have hwj : |w j| ≤ ‖WithLp.toLp p w‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p w) j
          exact mul_le_mul hEij hwj (abs_nonneg _) (Real.exp_pos _).le
      _ = r * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))) * ‖WithLp.toLp p w‖ := by
          simp [r, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hEw_norm : ‖WithLp.toLp p (E *ᵥ w)‖ ≤ η * ‖WithLp.toLp p w‖ := by
    calc ‖WithLp.toLp p (E *ᵥ w)‖
        ≤ r * (r * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))) * ‖WithLp.toLp p w‖) :=
          hbound_vec (E *ᵥ w) hEw_entry
      _ = η * ‖WithLp.toLp p w‖ := by simp only [η]; ring
  have hk_norm : ‖WithLp.toLp p ky‖ ≤
      1 + r * Real.exp (-(δ ^ 2 / (8 * ρ ^ 2))) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ∀ j : ι, j ≠ i₀ → δ / 2 ≤ ‖y - s j‖ := by
      by_cases hex : ∃ i : ι, ‖y - s i‖ < δ / 2
      · obtain ⟨i₀, hi₀⟩ := hex
        refine ⟨i₀, fun j hji₀ ↦ ?_⟩
        by_contra! hlt
        have htri : ‖s j - s i₀‖ ≤ ‖y - s j‖ + ‖y - s i₀‖ := by
          have heq : s j - s i₀ = (y - s i₀) - (y - s j) := by abel
          rw [heq]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hlt_δ : ‖s j - s i₀‖ < δ := by linarith
        exact (hsep j i₀ hji₀).not_gt hlt_δ
      · push Not at hex
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact ⟨i₀, fun j _ ↦ hex j⟩
    have hsplit : ky = ky i₀ • (Pi.single i₀ (1 : ℝ) : ι → ℝ) +
        ∑ j ∈ Finset.univ.erase i₀, ky j • (Pi.single j (1 : ℝ) : ι → ℝ) := by
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp [Finset.sum_apply, Pi.single_apply]
      · simp [Finset.sum_apply, Pi.single_apply, hj]
    have hsplit_lp : WithLp.toLp p ky =
        ky i₀ • WithLp.toLp p (Pi.single i₀ (1 : ℝ) : ι → ℝ) +
          ∑ j ∈ Finset.univ.erase i₀, ky j • WithLp.toLp p (Pi.single j (1 : ℝ) : ι → ℝ) := by
      change (WithLp.linearEquiv p ℝ (ι → ℝ)).symm ky =
        ky i₀ • (WithLp.linearEquiv p ℝ (ι → ℝ)).symm (Pi.single i₀ (1 : ℝ) : ι → ℝ) +
          ∑ j ∈ Finset.univ.erase i₀,
            ky j • (WithLp.linearEquiv p ℝ (ι → ℝ)).symm (Pi.single j (1 : ℝ) : ι → ℝ)
      nth_rw 1 [hsplit]
      rw [map_add, map_sum]
      simp only [map_smul]
    rw [hsplit_lp]
    have hsum_le : ‖∑ j ∈ Finset.univ.erase i₀,
          ky j • WithLp.toLp p (Pi.single j (1 : ℝ) : ι → ℝ)‖ ≤
        ∑ j ∈ Finset.univ.erase i₀, Real.exp (-(δ ^ 2 / (8 * ρ ^ 2))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      rw [norm_smul, Real.norm_eq_abs, hsingle_norm j, mul_one,
        abs_of_pos (gaussianCov_pos ρ (s j) y), gaussianCov_eq_exp, Real.exp_le_exp]
      have hdist_j : δ / 2 ≤ ‖s j - y‖ := by
        simpa only [norm_sub_rev] using hi₀ j hne
      have hsq_j : (δ / 2) ^ 2 ≤ ‖s j - y‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdist_j 2
      have hdiv_j : δ ^ 2 / (8 * ρ ^ 2) ≤ ‖s j - y‖ ^ 2 / (2 * ρ ^ 2) := by
        have h8 : δ ^ 2 / (8 * ρ ^ 2) = (δ / 2) ^ 2 / (2 * ρ ^ 2) := by ring
        rw [h8]
        exact div_le_div_of_nonneg_right hsq_j (by positivity)
      linarith
    have hcard_le : (Finset.univ.erase i₀).card ≤ Fintype.card ι := Finset.card_erase_le
    have hsum_card : ∑ _j ∈ Finset.univ.erase i₀, Real.exp (-(δ ^ 2 / (8 * ρ ^ 2))) ≤
        r * Real.exp (-(δ ^ 2 / (8 * ρ ^ 2))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Real.exp_pos _).le
    have hi₀_norm : ‖ky i₀ • WithLp.toLp p (Pi.single i₀ (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, hsingle_norm i₀, mul_one,
        abs_of_pos (gaussianCov_pos ρ (s i₀) y)]
      exact gaussianCov_le_one ρ (s i₀) y
    exact (norm_add_le _ _).trans (add_le_add hi₀_norm (hsum_le.trans hsum_card))
  have hsys : w = ky - E *ᵥ w := by
    have hmul := kernelMatrix_mulVec_krigingWeights hρ hs y
    have hdecomp_mat : kernelMatrix (gaussianCov ρ) s s = 1 + E := by
      simp [E]
    rw [hdecomp_mat, Matrix.add_mulVec, Matrix.one_mulVec] at hmul
    change w + E *ᵥ w = ky at hmul
    exact eq_sub_of_add_eq hmul
  have hw_le : ‖WithLp.toLp p w‖ ≤
      (1 + r * Real.exp (-(δ ^ 2 / (8 * ρ ^ 2)))) + η * ‖WithLp.toLp p w‖ := by
    calc ‖WithLp.toLp p w‖
        = ‖WithLp.toLp p ky - WithLp.toLp p (E *ᵥ w)‖ := by
          nth_rw 1 [hsys]
          rw [WithLp.toLp_sub]
      _ ≤ ‖WithLp.toLp p ky‖ + ‖WithLp.toLp p (E *ᵥ w)‖ := norm_sub_le _ _
      _ ≤ (1 + r * Real.exp (-(δ ^ 2 / (8 * ρ ^ 2)))) + η * ‖WithLp.toLp p w‖ :=
          add_le_add hk_norm hEw_norm
  have h1mη : 0 < 1 - η := sub_pos.mpr hη
  rw [le_div_iff₀ h1mη]
  linarith

private lemma tendsto_exp_neg_div_sq_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ Real.exp (-(c / ρ ^ 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsq : Tendsto (fun ρ : ℝ ↦ ρ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun ρ hρ ↦ sq_pos_of_pos hρ⟩
    have hcont : Continuous (fun ρ : ℝ ↦ ρ ^ 2) := continuous_pow 2
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun ρ : ℝ ↦ (ρ ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hmul : Tendsto (fun ρ : ℝ ↦ c * (ρ ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hinv.const_mul_atTop hc
  have hneg : Tendsto (fun ρ : ℝ ↦ -(c / ρ ^ 2)) (𝓝[>] (0 : ℝ)) atBot := by
    refine (tendsto_neg_atTop_atBot.comp hmul).congr fun ρ ↦ ?_
    simp [div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp hneg

/-- Zero-bandwidth limit of the Kriging-weight supremum norm: for any finite nonempty family
of pairwise distinct nodes $S$ and any exponent $1 \le p \le \infty$, $\Gamma_p \to 1$ as
$\rho \to 0^+$. -/
theorem tendsto_gammaConst_one {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Tendsto (fun ρ ↦ gammaConst p s ρ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  by_cases hcard : Fintype.card ι = 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (gammaConst_eq_one_of_card_eq_one hcard hρ hs p).symm
  · have h1lt : 1 < Fintype.card ι := by
      have hpos : 0 < Fintype.card ι := Fintype.card_pos
      omega
    have hoff_ne : (Finset.univ.offDiag : Finset (ι × ι)).Nonempty := by
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h1lt
      exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩⟩
    obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ i j : ι, i ≠ j → δ ≤ ‖s i - s j‖ := by
      obtain ⟨q₀, hq₀, hmin⟩ :=
        Finset.univ.offDiag.exists_min_image (fun q : ι × ι ↦ ‖s q.1 - s q.2‖) hoff_ne
      exact ⟨‖s q₀.1 - s q₀.2‖,
        norm_pos_iff.mpr (sub_ne_zero.mpr (hs.ne (Finset.mem_offDiag.mp hq₀).2.2)),
        fun i j hij ↦ hmin (i, j)
          (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩)⟩
    let r : ℝ := (Fintype.card ι : ℝ)
    let upper : ℝ → ℝ := fun ρ ↦
      (1 + r * Real.exp (-(δ ^ 2 / (8 * ρ ^ 2)))) /
        (1 - r ^ 2 * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))))
    have hexp8 : Tendsto (fun ρ : ℝ ↦ Real.exp (-(δ ^ 2 / (8 * ρ ^ 2)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := tendsto_exp_neg_div_sq_nhdsGT (by positivity : 0 < δ ^ 2 / 8)
      simpa only [div_div, mul_comm 8] using h
    have hexp2 : Tendsto (fun ρ : ℝ ↦ Real.exp (-(δ ^ 2 / (2 * ρ ^ 2)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := tendsto_exp_neg_div_sq_nhdsGT (by positivity : 0 < δ ^ 2 / 2)
      simpa only [div_div, mul_comm 2] using h
    have hη_tend : Tendsto (fun ρ : ℝ ↦ r ^ 2 * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hexp2.const_mul (r ^ 2)
    have hupper_tend : Tendsto upper (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hnum : Tendsto (fun ρ : ℝ ↦ 1 + r * Real.exp (-(δ ^ 2 / (8 * ρ ^ 2))))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hexp8.const_mul r)
      have hden : Tendsto (fun ρ : ℝ ↦ 1 - r ^ 2 * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hη_tend
      simpa [upper, Pi.div_def] using hnum.div hden one_ne_zero
    have hev_η : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        r ^ 2 * Real.exp (-(δ ^ 2 / (2 * ρ ^ 2))) < 1 :=
      hη_tend.eventually (gt_mem_nhds one_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact one_le_gammaConst hρ hs p
    · filter_upwards [self_mem_nhdsWithin, hev_η] with ρ hρ hη
      rw [gammaConst_def]
      exact ciSup_le fun y ↦ norm_toLp_krigingWeights_uniform_bound hs p hδ hsep hρ hη y

/-- Zero-bandwidth off-diagonal limit of posterior covariance: for any finite nonempty family of
pairwise distinct nodes $S$ and any distinct points $x \ne y$, $R_{S,\rho}(x, y) \to 0$ as
$\rho \to 0^+$. -/
theorem tendsto_posteriorCov_zero {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    Tendsto (fun ρ ↦ posteriorCov s ρ x y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  by_cases hx : x ∈ Set.range s
  · obtain ⟨i, rfl⟩ := hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (posteriorCov_eq_zero_left hρ hs i y).symm
  · have hdx : 0 < pointSetDist s x := pointSetDist_pos_of_notMem s hx
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let bound : ℝ → ℝ := fun ρ ↦
      Real.exp (-(‖x - y‖ ^ 2 / (2 * ρ ^ 2))) +
        Real.exp (-(pointSetDist s x ^ 2 / (2 * ρ ^ 2))) *
          Real.sqrt (Fintype.card ι) * gammaConst 2 s ρ
    have hexp_xy : Tendsto (fun ρ : ℝ ↦ Real.exp (-(‖x - y‖ ^ 2 / (2 * ρ ^ 2))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := tendsto_exp_neg_div_sq_nhdsGT (by positivity : 0 < ‖x - y‖ ^ 2 / 2)
      simpa only [div_div, mul_comm 2] using h
    have hexp_xS : Tendsto (fun ρ : ℝ ↦ Real.exp (-(pointSetDist s x ^ 2 / (2 * ρ ^ 2))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := tendsto_exp_neg_div_sq_nhdsGT (by positivity : 0 < pointSetDist s x ^ 2 / 2)
      simpa only [div_div, mul_comm 2] using h
    have hbound_tend : Tendsto bound (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hterm2 := (hexp_xS.mul_const (Real.sqrt (Fintype.card ι))).mul
        (tendsto_gammaConst_one hs 2)
      simpa [bound] using hexp_xy.add hterm2
    have hle : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ‖posteriorCov s ρ x y‖ ≤ bound ρ := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      let ω : ℝ := ‖x - y‖ / (Real.sqrt 2 * ρ)
      let ωhat : ℝ := pointSetDist s x / (Real.sqrt 2 * ρ)
      have hω : 0 < ω := div_pos hxy_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hρ)
      have hωhat : 0 < ωhat := div_pos hdx (mul_pos (Real.sqrt_pos.mpr two_pos) hρ)
      have h1 : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x := by
        have heq : Real.sqrt 2 * ωhat * ρ = pointSetDist s x := by
          dsimp [ωhat]
          field_simp [hρ.ne']
        exact heq.le
      have h2 : Real.sqrt 2 * ω * ρ ≤ ‖x - y‖ := by
        have heq : Real.sqrt 2 * ω * ρ = ‖x - y‖ := by
          dsimp [ω]
          field_simp [hρ.ne']
        exact heq.le
      have habs := abs_posteriorCov_le_gammaConst hρ hω hωhat (Or.inl h1) h2
      have hω_sq : ω ^ 2 = ‖x - y‖ ^ 2 / (2 * ρ ^ 2) := by
        dsimp [ω]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have hωhat_sq : ωhat ^ 2 = pointSetDist s x ^ 2 / (2 * ρ ^ 2) := by
        dsimp [ωhat]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      rw [Real.norm_eq_abs]
      simpa only [bound, hω_sq, hωhat_sq] using habs
    exact squeeze_zero_norm' hle hbound_tend

end SmallBandwidthLimit

/-! ### 4. Small-Bandwidth Lower Bounds & Variance -/

section LowerBoundAndVariance

/-- Small-bandwidth posterior covariance lower bound (left-distance branch): for $\rho > 0$ and
$\hat{\omega} > 0$, if $\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$, then
$|R_{S,\rho}(x, y)| \ge \kappa_\rho(x, y) - \sqrt{r}e^{-\hat{\omega}^2}\|K_{SS}^{-1} K_{Sy}\|_2$. -/
theorem lower_bound_abs_posteriorCov_of_dist_left {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ωhat : ℝ} (hρ : 0 < ρ) (hωhat : 0 < ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x) :
    gaussianCov ρ x y - Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) *
      ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ ≤ |posteriorCov s ρ x y| := by
  rw [posteriorCov_eq_sub_dotProduct_krigingWeights]
  have hdot := abs_dotProduct_kernel_krigingWeights_le (y := y) hρ hωhat.le hdist
  have h1 : dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y) ≤
      |dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y)| :=
    le_abs_self _
  have h2 : gaussianCov ρ x y -
      dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y) ≤
      |gaussianCov ρ x y -
        dotProduct (fun i ↦ gaussianCov ρ x (s i)) (krigingWeights s ρ y)| :=
    le_abs_self _
  linarith

/-- Small-bandwidth posterior covariance lower bound (right-distance branch): for $\rho > 0$ and
$\hat{\omega} > 0$, if $\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$, then
$|R_{S,\rho}(x, y)| \ge \kappa_\rho(x, y) - \sqrt{r}e^{-\hat{\omega}^2}\|K_{SS}^{-1} K_{Sx}\|_2$. -/
theorem lower_bound_abs_posteriorCov_of_dist_right {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ ωhat : ℝ} (hρ : 0 < ρ) (hωhat : 0 < ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y) :
    gaussianCov ρ x y - Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) *
      ‖WithLp.toLp 2 (krigingWeights s ρ x)‖ ≤ |posteriorCov s ρ x y| := by
  rw [posteriorCov_symm, gaussianCov_symm]
  exact lower_bound_abs_posteriorCov_of_dist_left hρ hωhat hdist

/-- Symmetric disjunctive small-bandwidth posterior covariance lower bound: for $\rho > 0$ and
$\hat{\omega} > 0$, if $\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
$\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$, then $|R_{S,\rho}(x, y)| \ge \kappa_\rho(x, y)
- \sqrt{r}e^{-\hat{\omega}^2}\max(\|K_{SS}^{-1} K_{Sy}\|_2, \|K_{SS}^{-1} K_{Sx}\|_2)$. -/
theorem lower_bound_abs_posteriorCov_max {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ωhat : ℝ} (hρ : 0 < ρ) (hωhat : 0 < ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x ∨
      Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y) :
    gaussianCov ρ x y - Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) *
      max ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ ‖WithLp.toLp 2 (krigingWeights s ρ x)‖ ≤
      |posteriorCov s ρ x y| := by
  have hc : 0 ≤ Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) := by positivity
  rcases hdist with hx | hy
  · refine le_trans ?_ (lower_bound_abs_posteriorCov_of_dist_left hρ hωhat hx)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hc) _
  · refine le_trans ?_ (lower_bound_abs_posteriorCov_of_dist_right hρ hωhat hy)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hc) _

/-- Global small-bandwidth posterior covariance lower bound in terms of $\Gamma_2$: for a finite
nonempty node family $S$, bandwidth $\rho > 0$, $\hat{\omega} > 0$, and $c \ge 0$, if
$\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
$\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$, and
$\|x - y\| \le \rho \sqrt{2\ln(1 + c)}$, then
$|R_{S,\rho}(x, y)| \ge \frac{1}{1 + c} - \sqrt{r}e^{-\hat{\omega}^2}\Gamma_2$. -/
theorem lower_bound_abs_posteriorCov_gammaConst {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ρ ωhat c : ℝ} (hρ : 0 < ρ) (hωhat : 0 < ωhat)
    {s : ι → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x ∨
      Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y)
    (hc : 0 ≤ c) (hxy : ‖x - y‖ ≤ ρ * Real.sqrt (2 * Real.log (1 + c))) :
    1 / (1 + c) - Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) * gammaConst 2 s ρ ≤
      |posteriorCov s ρ x y| := by
  have h1c : 0 < 1 + c := by linarith
  have hlog : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hsq : ‖x - y‖ ^ 2 ≤ ρ ^ 2 * (2 * Real.log (1 + c)) := by
    calc ‖x - y‖ ^ 2
        ≤ (ρ * Real.sqrt (2 * Real.log (1 + c))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hxy 2
      _ = ρ ^ 2 * (2 * Real.log (1 + c)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hdiv : ‖x - y‖ ^ 2 / (2 * ρ ^ 2) ≤ Real.log (1 + c) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hker : 1 / (1 + c) ≤ gaussianCov ρ x y := by
    rw [gaussianCov_eq_exp]
    have hlog_eq : 1 / (1 + c) = Real.exp (-Real.log (1 + c)) := by
      rw [Real.exp_neg, Real.exp_log h1c, one_div]
    rw [hlog_eq, Real.exp_le_exp]
    linarith
  have hc_nonneg : 0 ≤ Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) := by positivity
  have hmax : max ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ ‖WithLp.toLp 2 (krigingWeights s ρ x)‖ ≤
      gammaConst 2 s ρ :=
    max_le (norm_krigingWeights_le_gammaConst hρ s 2 y)
      (norm_krigingWeights_le_gammaConst hρ s 2 x)
  have hlow := lower_bound_abs_posteriorCov_max hρ hωhat hdist
  have hstep : 1 / (1 + c) - Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) *
      gammaConst 2 s ρ ≤
      gaussianCov ρ x y - Real.sqrt (Fintype.card ι) * Real.exp (-ωhat ^ 2) *
        max ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ ‖WithLp.toLp 2 (krigingWeights s ρ x)‖ :=
    sub_le_sub hker (mul_le_mul_of_nonneg_left hmax hc_nonneg)
  exact hstep.trans hlow

/-- Strictly positive lower bound on posterior variance away from observation nodes: for a finite
nonempty family of pairwise distinct nodes $S$ and bandwidth $\rho > 0$, if
$\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ with
$\hat{\omega} > \sqrt{\ln(\sqrt{r}\,\Gamma_2)}$, then
$\mathrm{Var}(x) \ge 1 - e^{-\hat{\omega}^2}\sqrt{r}\,\Gamma_2 > 0$. -/
theorem posteriorVar_ge_of_dist {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ ωhat : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    {x : EuclideanSpace ℝ (Fin d)}
    (hωhat : Real.sqrt (Real.log (Real.sqrt (Fintype.card ι) * gammaConst 2 s ρ)) < ωhat)
    (hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x) :
    0 < 1 - Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) * gammaConst 2 s ρ ∧
      1 - Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) * gammaConst 2 s ρ ≤
        posteriorVar s ρ x := by
  have hωhat_pos : 0 < ωhat := lt_of_le_of_lt (Real.sqrt_nonneg _) hωhat
  have hr_ge : 1 ≤ Real.sqrt (Fintype.card ι) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι)))
  have hgamma_ge : 1 ≤ gammaConst 2 s ρ := one_le_gammaConst hρ hs 2
  let A : ℝ := Real.sqrt (Fintype.card ι) * gammaConst 2 s ρ
  have hA_ge : 1 ≤ A := one_le_mul_of_one_le_of_one_le hr_ge hgamma_ge
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge
  have hlog_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA_ge
  have hlog_lt : Real.log A < ωhat ^ 2 := by
    have hsq := pow_lt_pow_left₀ hωhat (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hlog_nonneg] at hsq
  have hexp_lt : Real.exp (-ωhat ^ 2) < 1 / A := by
    have hneg : -ωhat ^ 2 < -Real.log A := by linarith
    have h1 := Real.exp_lt_exp.mpr hneg
    have h2 : Real.exp (-Real.log A) = 1 / A := by
      rw [Real.exp_neg, Real.exp_log hA_pos, one_div]
    linarith
  have hprod_lt : Real.exp (-ωhat ^ 2) * A < 1 :=
    (lt_div_iff₀ hA_pos).mp hexp_lt
  have hpos : 0 < 1 - Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card ι) * gammaConst 2 s ρ := by
    dsimp [A] at hprod_lt
    linarith
  have hlow := lower_bound_abs_posteriorCov_gammaConst hρ hωhat_pos (y := x) (Or.inl hdist)
    (c := 0) le_rfl (by simp)
  have hvar_nonneg : 0 ≤ posteriorVar s ρ x := posteriorVar_nonneg hρ hs x
  rw [posteriorVar_def] at hvar_nonneg
  rw [abs_of_nonneg hvar_nonneg, ← posteriorVar_def] at hlow
  refine ⟨hpos, ?_⟩
  linarith

end LowerBoundAndVariance

/-! ### 5. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitness

/-- Two-node observation set $S = \{(0, 0), (1, 0)\} \subset \mathbb{R}^2$ used to verify joint
satisfiability of the small-bandwidth bounds. -/
noncomputable def witnessNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, WithLp.toLp 2 ![1, 0]]

/-- Definitional unfolding of `witnessNodes`. -/
theorem witnessNodes_def :
    witnessNodes = ![0, WithLp.toLp 2 ![1, 0]] := by rfl

/-- Evaluation of `witnessNodes` at index `0`. -/
@[simp]
theorem witnessNodes_zero : witnessNodes 0 = 0 := by
  rw [witnessNodes_def]
  rfl

/-- Evaluation of `witnessNodes` at index `1`. -/
@[simp]
theorem witnessNodes_one : witnessNodes 1 = WithLp.toLp 2 ![1, 0] := by
  rw [witnessNodes_def]
  rfl

/-- Pairwise distinctness of `witnessNodes`. -/
theorem witnessNodes_injective : Function.Injective witnessNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 : witnessNodes 0 0 = witnessNodes 1 0 := congrArg (fun v ↦ v 0) hij
    simp at h0
  · exfalso
    have h0 : witnessNodes 1 0 = witnessNodes 0 0 := congrArg (fun v ↦ v 0) hij
    simp at h0
  · rfl

private lemma witnessNodes_sep :
    ∀ i j : Fin 2, i ≠ j → 1 ≤ ‖witnessNodes i - witnessNodes j‖ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
  · exact absurd rfl hij
  · have hnorm : ‖witnessNodes 0 - witnessNodes 1‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [Fin.sum_univ_two]
    linarith
  · have hnorm : ‖witnessNodes 1 - witnessNodes 0‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [Fin.sum_univ_two]
    linarith
  · exact absurd rfl hij

private lemma witness_gammaConst_le_three :
    gammaConst 2 witnessNodes (1 / 4 : ℝ) ≤ 3 := by
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
    linarith
  have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
    have h2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [h2]
    nlinarith [Real.exp_pos (-1)]
  have hexp_neg8 : Real.exp (-8) ≤ 1 / 256 := by
    have h8 : Real.exp (-8) = Real.exp (-2) ^ 4 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [h8]
    have hpos : 0 ≤ Real.exp (-2) := (Real.exp_pos _).le
    have hsq : Real.exp (-2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hpos hexp_neg2 2
    have h4 : (Real.exp (-2) ^ 2) ^ 2 ≤ ((1 / 4 : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hsq 2
    linarith [show Real.exp (-2) ^ 4 = (Real.exp (-2) ^ 2) ^ 2 by ring]
  have hη : (Fintype.card (Fin 2) : ℝ) ^ 2 *
      Real.exp (-((1 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2))) < 1 := by
    norm_num
    linarith
  rw [gammaConst_def]
  refine ciSup_le fun y ↦ ?_
  have hbound := norm_toLp_krigingWeights_uniform_bound witnessNodes_injective 2
    zero_lt_one witnessNodes_sep (by norm_num : (0 : ℝ) < 1 / 4) hη y
  have hnum : 1 + (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-((1 : ℝ) ^ 2 / (8 * (1 / 4 : ℝ) ^ 2))) ≤ 3 / 2 := by
    norm_num
    linarith
  have hden : 1 / 2 ≤ 1 - (Fintype.card (Fin 2) : ℝ) ^ 2 *
      Real.exp (-((1 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2))) := by
    norm_num
    linarith
  have hfrac : (1 + (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-((1 : ℝ) ^ 2 / (8 * (1 / 4 : ℝ) ^ 2)))) /
      (1 - (Fintype.card (Fin 2) : ℝ) ^ 2 *
        Real.exp (-((1 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2)))) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact hbound.trans hfrac

/-- Intended-domain joint non-vacuity witness on a non-degenerate 2D 2-node GP:
with $S = \{(0, 0), (1, 0)\} \subset \mathbb{R}^2$, $\rho = 1/4$, $x = (3, 0)$,
$y_{\mathrm{far}} = (4, 0)$, $y_{\mathrm{near}} = (3, 1/4)$, $\omega = 1$, $\hat{\omega} = 3$, and
$c = 1$, all hypotheses of `abs_posteriorCov_le_gammaConst`,
`lower_bound_abs_posteriorCov_gammaConst`, and `posteriorVar_ge_of_dist` are jointly satisfied
and yield non-trivial bounds. -/
theorem witness_joint_nonvacuity :
    let s := witnessNodes
    let ρ : ℝ := 1 / 4
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let yFar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
    let yNear : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1 / 4]
    let ω : ℝ := 1
    let ωhat : ℝ := 3
    let c : ℝ := 1
    Function.Injective s ∧ 0 < ρ ∧ 0 < ω ∧ 0 < ωhat ∧ 0 ≤ c ∧
      Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x ∧
      Real.sqrt 2 * ω * ρ ≤ ‖x - yFar‖ ∧
      ‖x - yNear‖ ≤ ρ * Real.sqrt (2 * Real.log (1 + c)) ∧
      Real.sqrt (Real.log (Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ)) < ωhat ∧
      |posteriorCov s ρ x yFar| ≤ Real.exp (-ω ^ 2) +
        Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ ∧
      1 / (1 + c) - Real.sqrt (Fintype.card (Fin 2)) * Real.exp (-ωhat ^ 2) *
        gammaConst 2 s ρ ≤ |posteriorCov s ρ x yNear| ∧
      (0 < 1 - Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ ∧
        1 - Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ ≤
          posteriorVar s ρ x) := by
  intro s ρ x yFar yNear ω ωhat c
  have hρ : 0 < ρ := by norm_num [ρ]
  have hω : 0 < ω := by norm_num [ω]
  have hωhat : 0 < ωhat := by norm_num [ωhat]
  have hc : 0 ≤ c := by norm_num [c]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdist_x : 2 ≤ pointSetDist s x := by
    obtain ⟨i, hi⟩ := exists_mem_pointSetDist s x
    rw [← hi]
    fin_cases i <;> dsimp at hi ⊢
    · have h0 : ‖x - s 0‖ = 3 := by
        rw [PiLp.norm_eq_of_L2]
        simp [x, s, Fin.sum_univ_two]
      linarith
    · have h1 : ‖x - s 1‖ = 2 := by
        rw [PiLp.norm_eq_of_L2]
        simp [x, s, Fin.sum_univ_two]
        norm_num
      linarith
  have hdist : Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x := by
    have hlt : Real.sqrt 2 * ωhat * ρ < 2 := by
      dsimp [ωhat, ρ]
      nlinarith
    linarith
  have hxyFar : Real.sqrt 2 * ω * ρ ≤ ‖x - yFar‖ := by
    have hnorm : ‖x - yFar‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [x, yFar, Fin.sum_univ_two]
      norm_num
    have hlt : Real.sqrt 2 * ω * ρ < 1 := by
      dsimp [ω, ρ]
      nlinarith
    linarith
  have hxyNear : ‖x - yNear‖ ≤ ρ * Real.sqrt (2 * Real.log (1 + c)) := by
    have hnorm : ‖x - yNear‖ = 1 / 4 := by
      rw [PiLp.norm_eq_of_L2]
      simp [x, yNear, Fin.sum_univ_two]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hneg : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at hneg
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at hneg
      linarith
    have hlog2 : 1 / 2 ≤ Real.log 2 := by
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp_half
    have h2log : 1 ≤ 2 * Real.log (1 + c) := by
      rw [show (1 + c : ℝ) = 2 by norm_num [c]]
      linarith
    have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.log (1 + c)) := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h2log
    calc ‖x - yNear‖ = 1 / 4 := hnorm
      _ = ρ * 1 := by norm_num [ρ]
      _ ≤ ρ * Real.sqrt (2 * Real.log (1 + c)) :=
          mul_le_mul_of_nonneg_left hsqrt_ge hρ.le
  have hωhat_cond :
      Real.sqrt (Real.log (Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ)) < ωhat := by
    have hprod_le : Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ ≤ 6 := by
      have h2 : Real.sqrt (Fintype.card (Fin 2)) < 2 := by
        rw [Fintype.card_fin]
        exact_mod_cast hsqrt2_lt
      have hg : gammaConst 2 s ρ ≤ 3 := witness_gammaConst_le_three
      have hgamma_pos : 0 ≤ gammaConst 2 s ρ :=
        le_trans zero_le_one (one_le_gammaConst hρ witnessNodes_injective 2)
      nlinarith
    have hlog_le : Real.log (Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ) ≤ 5 := by
      have hgamma_pos : 0 < gammaConst 2 s ρ :=
        lt_of_lt_of_le zero_lt_one (one_le_gammaConst hρ witnessNodes_injective 2)
      have hpos : 0 < Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ := by positivity
      have h1 : Real.log (Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ) ≤
          Real.log 6 := Real.log_le_log hpos hprod_le
      have h2 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hsqrt_lt : Real.sqrt (Real.log (Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ)) <
        3 := by
      have hle : Real.sqrt (Real.log (Real.sqrt (Fintype.card (Fin 2)) * gammaConst 2 s ρ)) ≤
          Real.sqrt 5 := Real.sqrt_le_sqrt hlog_le
      have h5 : Real.sqrt 5 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      exact hle.trans_lt h5
    exact hsqrt_lt
  exact ⟨witnessNodes_injective, hρ, hω, hωhat, hc, hdist, hxyFar, hxyNear, hωhat_cond,
    abs_posteriorCov_le_gammaConst hρ hω hωhat (Or.inl hdist) hxyFar,
    lower_bound_abs_posteriorCov_gammaConst hρ hωhat (Or.inl hdist) hc hxyNear,
    posteriorVar_ge_of_dist hρ witnessNodes_injective hωhat_cond hdist⟩

end NonVacuityWitness

end Papers.arxiv_2408_07379
