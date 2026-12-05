module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03395.APGAWLipschitz
public import Papers.arxiv_2404_03395.APGAXLipschitz
public import Papers.arxiv_2404_03395.ZeroForcingBenchmark

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Section IV-B APGA Convergence Analysis and Section V Repaired PGD Instantiation

This module formalizes finite backtracking termination and monotone convergence of Algorithm 2
(Alternating Projected Gradient Ascent, APGA) in Section IV-B, first-order stationarity of APGA
fixed points, and the finite-backtracking `boxProj`-projected instantiation of Algorithm 3 (repaired
PGD) on the regular locus `{x | IsUnit (zfGramMat lam theta x).det}` in Section V of
`arXiv:2404.03395v1` (*Movable Antennas-Assisted Secure Transmission Without Eavesdroppers'
Instantaneous CSI*).

## Main declarations

- `Papers.arxiv_2404_03395.apgaWMinStep`, `Papers.arxiv_2404_03395.apgaXMinStep`,
  `Papers.arxiv_2404_03395.exists_backtrack_w`, `Papers.arxiv_2404_03395.exists_backtrack_x`:
  uniform positive backtracking thresholds and finite backtracking termination for both APGA
  subproblems.
- `Papers.arxiv_2404_03395.apgaWStepDelta`, `Papers.arxiv_2404_03395.apgaXStepDelta`,
  `Papers.arxiv_2404_03395.apgaStep`, `Papers.arxiv_2404_03395.apgaSeq`: accepted step
  sizes, alternating APGA operator, and iterate sequence.
- `Papers.arxiv_2404_03395.apgaSeq_feasible`,
  `Papers.arxiv_2404_03395.monotone_feasibilityObj_apgaSeq`,
  `Papers.arxiv_2404_03395.tendsto_feasibilityObj_apgaSeq`,
  `Papers.arxiv_2404_03395.apgaStep_fixed_stationary`: feasibility invariance, monotone ascent,
  objective convergence, and first-order stationarity for Algorithm 2.
- `Papers.arxiv_2404_03395.pgdQuadModel_boxProj_le`,
  `Papers.arxiv_2404_03395.pgdQuadModel_zfLoss_boxProj_le`,
  `Papers.arxiv_2404_03395.exists_backtrack_pgd`,
  `Papers.arxiv_2404_03395.pgdBacktrackDelta`, `Papers.arxiv_2404_03395.pgdBacktrackStep`,
  `Papers.arxiv_2404_03395.pgdBacktrackSeq`,
  `Papers.arxiv_2404_03395.pgdBacktrackSeq_mem_movingRegion`,
  `Papers.arxiv_2404_03395.pgdBacktrackSeq_isUnit_det`,
  `Papers.arxiv_2404_03395.antitone_zfLoss_pgdBacktrackSeq`,
  `Papers.arxiv_2404_03395.tendsto_zfLoss_pgdBacktrackSeq`,
  `Papers.arxiv_2404_03395.pgdBoxStep_fixed_iff`,
  `Papers.arxiv_2404_03395.pgdBacktrackStep_fixed_stationary`: repaired Section V PGD `boxProj`
  instantiation with proved finite backtracking termination, nonsingularity preservation, monotone
  descent, objective convergence, and fixed-point stationarity.

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Section IV-B, Algorithm 2: `apgaWMinStep`, `apgaXMinStep`, `exists_backtrack_w`,
    `exists_backtrack_x`, `apgaStep`, `apgaSeq`, and convergence analysis.
  - Section V, Eq. (40) and Algorithm 3: `pgdQuadModel_zfLoss_boxProj_le`, `exists_backtrack_pgd`,
    `pgdBacktrackStep`, `pgdBacktrackSeq`, `antitone_zfLoss_pgdBacktrackSeq`,
    `tendsto_zfLoss_pgdBacktrackSeq`, and `pgdBacktrackStep_fixed_stationary`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_03395

open Filter InnerProductSpace Real Set
open scoped BigOperators NNReal Topology

/-! ### Finite backtracking termination and APGA monotone convergence (Algorithm 2) -/

/-- Uniform positive backtracking threshold for the `w`-update of Algorithm 2. -/
def apgaWMinStep (N : ℕ) {M : ℕ} (kappa rho Pa sigmaSq Rs beta0 : ℝ)
    (K beta : Fin M → ℝ) : ℝ :=
  min (1 / (2 * (gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta + 1)))
    (2 / ((gradWFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 K beta : ℝ) + 1))

/-- Positivity of `apgaWMinStep`. -/
theorem apgaWMinStep_pos (N : ℕ) {M : ℕ} (kappa rho Pa sigmaSq Rs beta0 : ℝ)
    (K beta : Fin M → ℝ) :
    0 < apgaWMinStep N kappa rho Pa sigmaSq Rs beta0 K beta := by
  rw [apgaWMinStep]
  have hb := gradWFeasibilityBound_nonneg N kappa rho Pa sigmaSq Rs beta0 K beta
  exact lt_min (by positivity) (by positivity)

/-- Uniform positive backtracking threshold for the `x`-update of Algorithm 2. -/
def apgaXMinStep (N : ℕ) {M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) : ℝ :=
  2 / ((gradXFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta : ℝ) + 1)

/-- Positivity of `apgaXMinStep`. -/
theorem apgaXMinStep_pos (N : ℕ) {M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) :
    0 < apgaXMinStep N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta := by
  rw [apgaXMinStep]
  positivity

private theorem w_step_accepted_of_le {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N))
    {delta : ℝ} (hdelta : 0 < delta)
    (hsmall : delta ≤ apgaWMinStep N kappa rho Pa sigmaSq Rs beta0 K beta) :
    let g := gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x
    w + delta • g ≠ 0 ∧
      apgaQuadModelW delta (fun w' ↦ feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam
          K beta theta w' x) g w (sphereNormalize (w + delta • g)) ≤
        feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta
          (sphereNormalize (w + delta • g)) x := by
  intro g
  have h1 : delta ≤ 1 / (2 * (gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta + 1)) :=
    hsmall.trans (min_le_left _ _)
  have h2 : delta ≤
      2 / ((gradWFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 K beta : ℝ) + 1) :=
    hsmall.trans (min_le_right _ _)
  have hb_nn := gradWFeasibilityBound_nonneg N kappa rho Pa sigmaSq Rs beta0 K beta
  have hg_bd : ‖g‖ ≤ gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta :=
    norm_gradWFeasibility_le hPa hsig kappa rho Rs beta0 theta0 lam K beta theta hw.le x
  have hprod : |delta| * ‖g‖ < 1 := by
    rw [abs_of_pos hdelta]
    have hmul : delta * ‖g‖ ≤
        (1 / (2 * (gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta + 1))) *
          gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta :=
      mul_le_mul h1 hg_bd (norm_nonneg _) (by positivity)
    have hlt : (1 / (2 * (gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta + 1))) *
        gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta < 1 := by
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith
    exact hmul.trans_lt hlt
  have hnz : w + delta • g ≠ 0 := norm_add_smul_pos_of_small hw hprod
  refine ⟨hnz, ?_⟩
  set w' := sphereNormalize (w + delta • g)
  have hw' : ‖w'‖ = 1 := norm_sphereNormalize hnz
  have hball_w : w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hw]
  have hball_w' : w' ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hw']
  have hsub := sub_linear_ge_neg_half_lipschitz
    (convex_closedBall (0 : EuclideanSpace ℂ (Fin N)) 1)
    (fun z _ ↦ hasFDerivAt_feasibilityObj_w hPa hsig kappa rho Rs beta0 theta0 lam
      K beta theta z x)
    (lipschitzOnWith_apgaInnerLM_gradWFeasibility hPa hsig kappa rho Rs beta0 theta0 lam
      K beta theta x)
    hball_w hball_w'
  have hL : ((gradWFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 K beta : ℝ≥0) : ℝ) / 2 ≤
      1 / delta := by
    rw [le_div_iff₀ hdelta]
    have hmul : ((gradWFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 K beta : ℝ) + 1) * delta ≤
        2 := by
      rwa [le_div_iff₀' (by positivity)] at h2
    linarith [mul_pos (show (0 : ℝ) < 1 from one_pos) hdelta]
  have hquad : -(1 / delta) * ‖w' - w‖ ^ 2 ≤
      -(((gradWFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 K beta : ℝ) / 2) *
        ‖w' - w‖ ^ 2) := by
    nlinarith [sq_nonneg ‖w' - w‖]
  rw [apgaInnerLM_apply] at hsub
  rw [apgaQuadModelW_def]
  linarith

private theorem x_step_accepted_of_le {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin) {delta : ℝ} (hdelta : 0 < delta)
    (hsmall : delta ≤ apgaXMinStep N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta) :
    let g := gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x
    apgaQuadModelX delta (feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w)
        g x (boxProj L dMin (x + delta • g)) ≤
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w
        (boxProj L dMin (x + delta • g)) := by
  intro g
  have hN : 0 < N := by
    by_contra hN0
    have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst h0
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, norm_zero] at hw
    norm_num at hw
  have hL : ((N : ℝ) - 1) * dMin ≤ L := le_of_mem_movingRegion hN hx
  set x' := boxProj L dMin (x + delta • g)
  have hx' : x' ∈ movingRegion L dMin := boxProj_mem_movingRegion hL (x + delta • g)
  have hlip : LipschitzOnWith (gradXFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 theta0 lam
      K beta theta) (fun z ↦ toDual ℝ (EuclideanSpace ℝ (Fin N))
        (gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w z))
      (movingRegion L dMin) := by
    have hbase := lipschitzOnWith_gradXFeasibility hPa hsig hb0 L dMin kappa rho Rs theta0 lam
      K beta theta hw.le
    rw [lipschitzOnWith_iff_norm_sub_le] at hbase ⊢
    intro u hu v hv
    rw [← map_sub, (toDual ℝ (EuclideanSpace ℝ (Fin N))).norm_map]
    exact hbase hu hv
  have hsub := sub_linear_ge_neg_half_lipschitz (convex_movingRegion L dMin)
    (fun z _ ↦ (hasGradientAt_feasibilityObj_x hPa hsig hb0 kappa rho Rs theta0 lam
      K beta theta w z).hasFDerivAt)
    hlip hx hx'
  rw [toDual_apply_apply] at hsub
  have hL2 : ((gradXFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 theta0 lam
        K beta theta : ℝ≥0) : ℝ) / 2 ≤ 1 / delta := by
    rw [apgaXMinStep, le_div_iff₀' (by positivity)] at hsmall
    rw [le_div_iff₀ hdelta]
    linarith
  have hquad : -(1 / delta) * ‖x' - x‖ ^ 2 ≤
      -(((gradXFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 theta0 lam
        K beta theta : ℝ) / 2) * ‖x' - x‖ ^ 2) := by
    nlinarith [sq_nonneg ‖x' - x‖]
  rw [apgaQuadModelX_def]
  linarith

/-- Finite backtracking termination for the `w`-update of Algorithm 2: for any `delta₀ > 0`,
`0 < chi < 1`, there exists `k : ℕ` such that `w + (delta₀ * chi ^ k) • g ≠ 0` and the
quadratic minorant acceptance condition holds. -/
theorem exists_backtrack_w {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ k : ℕ,
      let delta := delta₀ * chi ^ k
      let g := gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x
      w + delta • g ≠ 0 ∧
        apgaQuadModelW delta (fun w' ↦ feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam
            K beta theta w' x) g w (sphereNormalize (w + delta • g)) ≤
          feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta
            (sphereNormalize (w + delta • g)) x := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hchi0.le hchi1).const_mul delta₀
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually
    (eventually_le_nhds (apgaWMinStep_pos N kappa rho Pa sigmaSq Rs beta0 K beta))).exists
  exact ⟨k, w_step_accepted_of_le hPa hsig kappa rho Rs beta0 theta0 lam K beta theta hw x
    (mul_pos hdelta₀ (pow_pos hchi0 k)) hk⟩

/-- Finite backtracking termination for the `x`-update of Algorithm 2: for any `delta₀ > 0`,
`0 < chi < 1`, there exists `k : ℕ` such that the quadratic minorant acceptance condition holds
with `delta = delta₀ * chi ^ k`. -/
theorem exists_backtrack_x {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin) :
    ∃ k : ℕ,
      let delta := delta₀ * chi ^ k
      let g := gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x
      apgaQuadModelX delta (feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w)
          g x (boxProj L dMin (x + delta • g)) ≤
        feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w
          (boxProj L dMin (x + delta • g)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hchi0.le hchi1).const_mul delta₀
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (eventually_le_nhds
    (apgaXMinStep_pos N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta))).exists
  exact ⟨k, x_step_accepted_of_le hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
    hw hx (mul_pos hdelta₀ (pow_pos hchi0 k)) hk⟩

/-- Accepted backtracking step size for the `w`-update of Algorithm 2. -/
def apgaWStepDelta {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if hw : ‖w‖ = 1 then
    delta₀ * chi ^ Nat.find (exists_backtrack_w hPa hsig kappa rho Rs beta0 theta0 lam
      K beta theta hdelta₀ hchi0 hchi1 hw x)
  else delta₀

/-- Accepted backtracking step size for the `x`-update of Algorithm 2. -/
def apgaXStepDelta {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if hwx : ‖w‖ = 1 ∧ x ∈ movingRegion L dMin then
    delta₀ * chi ^ Nat.find (exists_backtrack_x hPa hsig hb0 L dMin kappa rho Rs theta0 lam
      K beta theta hdelta₀ hchi0 hchi1 hwx.1 hwx.2)
  else delta₀

/-- Uniform positive lower bound `min delta₀ (chi * apgaWMinStep)` on `apgaWStepDelta`. -/
theorem le_apgaWStepDelta {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    min delta₀ (chi * apgaWMinStep N kappa rho Pa sigmaSq Rs beta0 K beta) ≤
      apgaWStepDelta hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
        delta₀ chi hdelta₀ hchi0 hchi1 w x := by
  classical
  rw [apgaWStepDelta]
  split_ifs with hw
  · cases hk : Nat.find (exists_backtrack_w hPa hsig kappa rho Rs beta0 theta0 lam
        K beta theta hdelta₀ hchi0 hchi1 hw x) with
    | zero => simpa only [hk, pow_zero, mul_one] using min_le_left _ _
    | succ m =>
      have hfail := Nat.find_min (H := exists_backtrack_w hPa hsig kappa rho Rs beta0 theta0 lam
        K beta theta hdelta₀ hchi0 hchi1 hw x) ((Nat.lt_succ_self m).trans_eq hk.symm)
      have hgt : apgaWMinStep N kappa rho Pa sigmaSq Rs beta0 K beta < delta₀ * chi ^ m := by
        by_contra hle
        exact hfail (w_step_accepted_of_le hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
          hw x (mul_pos hdelta₀ (pow_pos hchi0 m)) (not_lt.mp hle))
      have hstep : chi * apgaWMinStep N kappa rho Pa sigmaSq Rs beta0 K beta ≤
          delta₀ * chi ^ (m + 1) := by
        rw [pow_succ']
        nlinarith [mul_le_mul_of_nonneg_left hgt.le hchi0.le]
      exact (min_le_right _ _).trans hstep
  · exact min_le_left _ _

/-- Uniform positive lower bound `min delta₀ (chi * apgaXMinStep)` on `apgaXStepDelta`. -/
theorem le_apgaXStepDelta {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    min delta₀ (chi * apgaXMinStep N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta) ≤
      apgaXStepDelta hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
        delta₀ chi hdelta₀ hchi0 hchi1 w x := by
  classical
  rw [apgaXStepDelta]
  split_ifs with hwx
  · cases hk : Nat.find (exists_backtrack_x hPa hsig hb0 L dMin kappa rho Rs theta0 lam
        K beta theta hdelta₀ hchi0 hchi1 hwx.1 hwx.2) with
    | zero => simpa only [hk, pow_zero, mul_one] using min_le_left _ _
    | succ m =>
      have hfail := Nat.find_min (H := exists_backtrack_x hPa hsig hb0 L dMin kappa rho Rs theta0
        lam K beta theta hdelta₀ hchi0 hchi1 hwx.1 hwx.2)
        ((Nat.lt_succ_self m).trans_eq hk.symm)
      have hgt : apgaXMinStep N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta <
          delta₀ * chi ^ m := by
        by_contra hle
        exact hfail (x_step_accepted_of_le hPa hsig hb0 L dMin kappa rho Rs theta0 lam
          K beta theta hwx.1 hwx.2 (mul_pos hdelta₀ (pow_pos hchi0 m)) (not_lt.mp hle))
      have hstep : chi * apgaXMinStep N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta ≤
          delta₀ * chi ^ (m + 1) := by
        rw [pow_succ']
        nlinarith [mul_le_mul_of_nonneg_left hgt.le hchi0.le]
      exact (min_le_right _ _).trans hstep
  · exact min_le_left _ _

/-- Positivity of `apgaWStepDelta`. -/
theorem apgaWStepDelta_pos {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < apgaWStepDelta hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
      delta₀ chi hdelta₀ hchi0 hchi1 w x :=
  (lt_min hdelta₀ (mul_pos hchi0
    (apgaWMinStep_pos N kappa rho Pa sigmaSq Rs beta0 K beta))).trans_le
    (le_apgaWStepDelta hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
      hdelta₀ hchi0 hchi1 w x)

/-- Positivity of `apgaXStepDelta`. -/
theorem apgaXStepDelta_pos {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < apgaXStepDelta hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
      delta₀ chi hdelta₀ hchi0 hchi1 w x :=
  (lt_min hdelta₀ (mul_pos hchi0
    (apgaXMinStep_pos N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta))).trans_le
    (le_apgaXStepDelta hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
      hdelta₀ hchi0 hchi1 w x)

/-- Backtracking `w`-update of Algorithm 2 (Steps 3–9). -/
def apgaWStep {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℂ (Fin N) := by
  classical
  exact if ‖w‖ = 1 then
    sphereNormalize (w + apgaWStepDelta hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
      delta₀ chi hdelta₀ hchi0 hchi1 w x •
      gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
  else w

/-- Backtracking `x`-update of Algorithm 2 (Steps 10–16). -/
def apgaXStep {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) := by
  classical
  exact if ‖w‖ = 1 ∧ x ∈ movingRegion L dMin then
    boxProj L dMin (x + apgaXStepDelta hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
      delta₀ chi hdelta₀ hchi0 hchi1 w x •
      gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
  else x

/-- One full alternating iteration of Algorithm 2 (APGA). -/
def apgaStep {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) :=
  let w' := apgaWStep hPa hsig kappa rho Rs beta0 theta0 lam K beta theta delta₀ chi
    hdelta₀ hchi0 hchi1 p.1 p.2
  (w', apgaXStep hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
    hdelta₀ hchi0 hchi1 w' p.2)

/-- Sequence of iterates `(w^(t), x^(t))` generated by Algorithm 2 (APGA). -/
@[expose] def apgaSeq {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w₀ : EuclideanSpace ℂ (Fin N)) (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) :=
  (apgaStep hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
    hdelta₀ hchi0 hchi1)^[t] (w₀, x₀)

@[simp]
theorem apgaSeq_zero {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w₀ : EuclideanSpace ℂ (Fin N)) (x₀ : EuclideanSpace ℝ (Fin N)) :
    apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
      hdelta₀ hchi0 hchi1 w₀ x₀ 0 = (w₀, x₀) := rfl

/-- Step recurrence for `apgaSeq`. -/
theorem apgaSeq_succ {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (w₀ : EuclideanSpace ℂ (Fin N)) (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
        hdelta₀ hchi0 hchi1 w₀ x₀ (t + 1) =
      apgaStep hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
        hdelta₀ hchi0 hchi1 (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam
          K beta theta delta₀ chi hdelta₀ hchi0 hchi1 w₀ x₀ t) :=
  Function.iterate_succ_apply' _ t (w₀, x₀)

private theorem apgaWStep_spec {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    let w' := apgaWStep hPa hsig kappa rho Rs beta0 theta0 lam K beta theta delta₀ chi
      hdelta₀ hchi0 hchi1 w x
    ‖w'‖ = 1 ∧
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x ≤
        feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x := by
  classical
  have hspec := Nat.find_spec (exists_backtrack_w hPa hsig kappa rho Rs beta0 theta0 lam
    K beta theta hdelta₀ hchi0 hchi1 hw x)
  have hdelta_eq : apgaWStepDelta hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
      delta₀ chi hdelta₀ hchi0 hchi1 w x =
      delta₀ * chi ^ Nat.find (exists_backtrack_w hPa hsig kappa rho Rs beta0 theta0 lam
        K beta theta hdelta₀ hchi0 hchi1 hw x) := by
    rw [apgaWStepDelta]
    split_ifs
    rfl
  have hw_eq : apgaWStep hPa hsig kappa rho Rs beta0 theta0 lam K beta theta delta₀ chi
      hdelta₀ hchi0 hchi1 w x =
      sphereNormalize (w + apgaWStepDelta hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
        delta₀ chi hdelta₀ hchi0 hchi1 w x •
        gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) := by
    rw [apgaWStep]
    split_ifs
    rfl
  rw [hdelta_eq] at hw_eq
  refine ⟨?_, ?_⟩
  · rw [hw_eq]
    exact norm_sphereNormalize hspec.1
  · rw [hw_eq]
    have hdom := apgaQuadModelW_ge_self (mul_pos hdelta₀ (pow_pos hchi0 _))
      (fun w' ↦ feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x)
      hw hspec.1
    exact hdom.trans hspec.2

private theorem apgaXStep_spec {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin) :
    let x' := apgaXStep hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
      hdelta₀ hchi0 hchi1 w x
    x' ∈ movingRegion L dMin ∧
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x ≤
        feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x' := by
  classical
  have hN : 0 < N := by
    by_contra hN0
    have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst h0
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, norm_zero] at hw
    norm_num at hw
  have hL : ((N : ℝ) - 1) * dMin ≤ L := le_of_mem_movingRegion hN hx
  have hspec := Nat.find_spec (exists_backtrack_x hPa hsig hb0 L dMin kappa rho Rs theta0 lam
    K beta theta hdelta₀ hchi0 hchi1 hw hx)
  have hdelta_eq : apgaXStepDelta hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
      delta₀ chi hdelta₀ hchi0 hchi1 w x =
      delta₀ * chi ^ Nat.find (exists_backtrack_x hPa hsig hb0 L dMin kappa rho Rs theta0 lam
        K beta theta hdelta₀ hchi0 hchi1 hw hx) := by
    rw [apgaXStepDelta]
    split_ifs with hwx
    · rfl
    · exact absurd ⟨hw, hx⟩ hwx
  have hx_eq : apgaXStep hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
      hdelta₀ hchi0 hchi1 w x =
      boxProj L dMin (x + apgaXStepDelta hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
        delta₀ chi hdelta₀ hchi0 hchi1 w x •
        gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) := by
    rw [apgaXStep]
    split_ifs with hwx
    · rfl
    · exact absurd ⟨hw, hx⟩ hwx
  rw [hdelta_eq] at hx_eq
  refine ⟨?_, ?_⟩
  · rw [hx_eq]
    exact boxProj_mem_movingRegion hL _
  · rw [hx_eq]
    have hdom := apgaQuadModelX_ge_self
      (mul_pos hdelta₀ (pow_pos hchi0 (Nat.find (exists_backtrack_x hPa hsig hb0 L dMin kappa rho
        Rs theta0 lam K beta theta hdelta₀ hchi0 hchi1 hw hx))))
      (feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w)
      (g := gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) hx
    exact hdom.trans hspec

/-- Every iterate of `apgaSeq` remains feasible on the unit sphere and `movingRegion L dMin`. -/
theorem apgaSeq_feasible {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    {w₀ : EuclideanSpace ℂ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hw₀ : ‖w₀‖ = 1) (hx₀ : x₀ ∈ movingRegion L dMin) (t : ℕ) :
    ‖(apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
        hdelta₀ hchi0 hchi1 w₀ x₀ t).1‖ = 1 ∧
      (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
        hdelta₀ hchi0 hchi1 w₀ x₀ t).2 ∈ movingRegion L dMin := by
  induction t with
  | zero => exact ⟨hw₀, hx₀⟩
  | succ t ih =>
    rw [apgaSeq_succ, apgaStep]
    have hw' := (apgaWStep_spec hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
      hdelta₀ hchi0 hchi1 ih.1 (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam
        K beta theta delta₀ chi hdelta₀ hchi0 hchi1 w₀ x₀ t).2).1
    have hx' := (apgaXStep_spec hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
      hdelta₀ hchi0 hchi1 hw' ih.2).1
    exact ⟨hw', hx'⟩

/-- Algorithm 2 (APGA) produces a monotonically nondecreasing sequence of `feasibilityObj` values.
-/
theorem monotone_feasibilityObj_apgaSeq {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {w₀ : EuclideanSpace ℂ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hw₀ : ‖w₀‖ = 1) (hx₀ : x₀ ∈ movingRegion L dMin) :
    Monotone (fun t ↦ feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta
      (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
        hdelta₀ hchi0 hchi1 w₀ x₀ t).1
      (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
        hdelta₀ hchi0 hchi1 w₀ x₀ t).2) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have hfeas := apgaSeq_feasible hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
    hdelta₀ hchi0 hchi1 hw₀ hx₀ t
  rw [apgaSeq_succ, apgaStep]
  have hw := apgaWStep_spec hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
    hdelta₀ hchi0 hchi1 hfeas.1 (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam
      K beta theta delta₀ chi hdelta₀ hchi0 hchi1 w₀ x₀ t).2
  have hx := apgaXStep_spec hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
    hdelta₀ hchi0 hchi1 hw.1 hfeas.2
  exact hw.2.trans hx.2

/-- `feasibilityObj` is bounded above on the compact feasible domain
`Metric.sphere 0 1 ×ˢ movingRegion L dMin`. -/
theorem bddAbove_feasibilityObj_on_feasible (N M : ℕ) (L dMin kappa rho Pa sigmaSq Rs beta0
    theta0 lam : ℝ) (K beta theta : Fin M → ℝ) :
    BddAbove ((fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ''
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ movingRegion (N := N) L dMin)) := by
  have : ProperSpace (EuclideanSpace ℂ (Fin N)) := FiniteDimensional.proper ℝ _
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
      movingRegion (N := N) L dMin) :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin N)) 1).prod
      (isCompact_movingRegion (N := N) L dMin)
  exact (hcomp.image (continuous_feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam
    K beta theta)).bddAbove

/-- Global convergence of Algorithm 2 (APGA): the objective values converge to their supremum. -/
theorem tendsto_feasibilityObj_apgaSeq {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {w₀ : EuclideanSpace ℂ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hw₀ : ‖w₀‖ = 1) (hx₀ : x₀ ∈ movingRegion L dMin) :
    Tendsto (fun t ↦ feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
          hdelta₀ hchi0 hchi1 w₀ x₀ t).1
        (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
          hdelta₀ hchi0 hchi1 w₀ x₀ t).2)
      atTop
      (𝓝 (⨆ t, feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
          hdelta₀ hchi0 hchi1 w₀ x₀ t).1
        (apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
          hdelta₀ hchi0 hchi1 w₀ x₀ t).2)) := by
  refine tendsto_atTop_ciSup
    (monotone_feasibilityObj_apgaSeq hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
      hdelta₀ hchi0 hchi1 hw₀ hx₀) ?_
  obtain ⟨B, hB⟩ := bddAbove_feasibilityObj_on_feasible N M L dMin kappa rho Pa sigmaSq Rs
    beta0 theta0 lam K beta theta
  refine ⟨B, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hfeas := apgaSeq_feasible hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta
    hdelta₀ hchi0 hchi1 hw₀ hx₀ t
  exact hB ⟨_, ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hfeas.1, hfeas.2⟩, rfl⟩

/-- Any feasible fixed point `(w, x)` of `apgaStep` satisfies both unit-sphere tangent
orthogonality for `gradWFeasibility` and the box variational inequality for `gradXFeasibility`. -/
theorem apgaStep_fixed_stationary {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {w : EuclideanSpace ℂ (Fin N)} {x : EuclideanSpace ℝ (Fin N)}
    (hw : ‖w‖ = 1) (hx : x ∈ movingRegion L dMin)
    (hfix : apgaStep hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
      hdelta₀ hchi0 hchi1 (w, x) = (w, x)) :
    (∀ v : EuclideanSpace ℂ (Fin N), (inner ℂ w v).re = 0 →
      apgaInner (gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) v =
        0) ∧
      (∀ y ∈ movingRegion L dMin,
        inner ℝ (gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
          (y - x) ≤ 0) := by
  classical
  have h1 : apgaWStep hPa hsig kappa rho Rs beta0 theta0 lam K beta theta delta₀ chi
      hdelta₀ hchi0 hchi1 w x = w := congrArg Prod.fst hfix
  have h2 : apgaXStep hPa hsig hb0 L dMin kappa rho Rs theta0 lam K beta theta delta₀ chi
      hdelta₀ hchi0 hchi1 w x = x := by
    have h2' := congrArg Prod.snd hfix
    dsimp only [apgaStep] at h2'
    rwa [h1] at h2'
  have hw_eq : sphereNormalize (w + apgaWStepDelta hPa hsig kappa rho Rs beta0 theta0 lam
      K beta theta delta₀ chi hdelta₀ hchi0 hchi1 w x •
      gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) = w := by
    rw [apgaWStep] at h1
    split_ifs at h1
    exact h1
  have hx_eq : boxProj L dMin (x + apgaXStepDelta hPa hsig hb0 L dMin kappa rho Rs theta0 lam
      K beta theta delta₀ chi hdelta₀ hchi0 hchi1 w x •
      gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) = x := by
    rw [apgaXStep] at h2
    split_ifs at h2 with hwx
    · exact h2
    · exact absurd ⟨hw, hx⟩ hwx
  refine ⟨apgaInner_eq_zero_of_sphereNormalize_fixed
      (apgaWStepDelta_pos hPa hsig kappa rho Rs beta0 theta0 lam K beta theta
        hdelta₀ hchi0 hchi1 w x) hw hw_eq,
    (boxProj_fixed_iff (apgaXStepDelta_pos hPa hsig hb0 L dMin kappa rho Rs theta0 lam
      K beta theta hdelta₀ hchi0 hchi1 w x) hx).1 hx_eq⟩

/-! ### Section V Algorithm 3 (repaired PGD) `boxProj` instantiation -/

/-- Direct instantiation of `ZeroForcingBenchmark`'s repaired `pgdQuadModel` descent lemma
with `boxProj L dMin (x - delta • g)`. -/
theorem pgdQuadModel_boxProj_le {N : ℕ} {L dMin delta : ℝ} (hdelta : 0 < delta)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) {g x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ movingRegion L dMin) :
    pgdQuadModel delta f g x (boxProj L dMin (x - delta • g)) ≤ f x :=
  pgdQuadModel_le_of_proj hdelta f hx fun _ hy ↦ inner_sub_boxProj_le_zero (x - delta • g) hy

/-- Specialization of `pgdQuadModel_boxProj_le` to `zfLoss` and `gradXZfLoss` on the nonsingular
locus `IsUnit (zfGramMat lam theta x).det`. -/
theorem pgdQuadModel_zfLoss_boxProj_le {N M : ℕ} {L dMin delta : ℝ} (hdelta : 0 < delta)
    (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ movingRegion L dMin) (hdet : IsUnit (zfGramMat lam theta x).det) :
    pgdQuadModel delta (zfLoss beta0 lam theta0 theta)
        (gradXZfLoss beta0 lam theta0 theta x) x
        (boxProj L dMin (x - delta • gradXZfLoss beta0 lam theta0 theta x)) ≤
      zfLoss beta0 lam theta0 theta x := by
  rw [← (hasGradientAt_zfLoss beta0 lam theta0 theta x hdet).gradient]
  exact pgdQuadModel_boxProj_le hdelta _ hx

/-- One projected gradient step of repaired Algorithm 3 (PGD) using `boxProj`. -/
@[expose] def pgdBoxStep {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ) (delta : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  boxProj L dMin (x - delta • gradXZfLoss beta0 lam theta0 theta x)

/-- Definitional unfolding of `pgdBoxStep`. -/
theorem pgdBoxStep_def {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ) (delta : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    pgdBoxStep L dMin beta0 lam theta0 theta delta x =
      boxProj L dMin (x - delta • gradXZfLoss beta0 lam theta0 theta x) := rfl

/-- Finite backtracking termination for Algorithm 3 (repaired PGD) at any feasible point
`x ∈ movingRegion L dMin` where `zfGramMat` is invertible: shrinking `delta₀ * chi ^ k`
preserves Gram invertibility and satisfies the repaired quadratic majorant acceptance test. -/
theorem exists_backtrack_pgd {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin)
    (hdet : IsUnit (zfGramMat lam theta x).det) :
    ∃ k : ℕ,
      let delta := delta₀ * chi ^ k
      let g := gradXZfLoss beta0 lam theta0 theta x
      let x' := boxProj L dMin (x - delta • g)
      IsUnit (zfGramMat lam theta x').det ∧
        zfLoss beta0 lam theta0 theta x' ≤
          pgdQuadModel delta (zfLoss beta0 lam theta0 theta) g x x' := by
  obtain ⟨K, t, ht_nhds, htlip⟩ :=
    (contDiffAt_gradXZfLoss beta0 lam theta0 theta hdet).exists_lipschitzOnWith
  have hu_nhds : {y : EuclideanSpace ℝ (Fin N) | IsUnit (zfGramMat lam theta y).det} ∈ 𝓝 x :=
    (isOpen_isUnit_det_zfGramMat lam theta).mem_nhds hdet
  obtain ⟨r, hr, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem ht_nhds hu_nhds)
  let g : EuclideanSpace ℝ (Fin N) := gradXZfLoss beta0 lam theta0 theta x
  let eta : ℝ := min (r / (‖g‖ + 1)) (2 / ((K : ℝ) + 1))
  have heta : 0 < eta := lt_min (div_pos hr (by positivity)) (by positivity)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hchi0.le hchi1).const_mul delta₀
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (eventually_le_nhds heta)).exists
  refine ⟨k, ?_⟩
  set delta : ℝ := delta₀ * chi ^ k
  set x' : EuclideanSpace ℝ (Fin N) := boxProj L dMin (x - delta • g)
  have hdelta : 0 < delta := mul_pos hdelta₀ (pow_pos hchi0 k)
  have hk1 : delta ≤ r / (‖g‖ + 1) := hk.trans (min_le_left _ _)
  have hk2 : delta ≤ 2 / ((K : ℝ) + 1) := hk.trans (min_le_right _ _)
  have hx'dist : ‖x' - x‖ ≤ delta * ‖g‖ := by
    calc ‖x' - x‖ = ‖boxProj L dMin (x - delta • g) - boxProj L dMin x‖ := by
          rw [boxProj_eq_self hx]
      _ ≤ ‖(x - delta • g) - x‖ := norm_boxProj_sub_le L dMin (x - delta • g) x
      _ = delta * ‖g‖ := by
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hdelta.le]
  have hx'_ball : x' ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmul : delta * ‖g‖ ≤ (r / (‖g‖ + 1)) * ‖g‖ :=
      mul_le_mul_of_nonneg_right hk1 (norm_nonneg g)
    have hlt : (r / (‖g‖ + 1)) * ‖g‖ ≤ r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le
    exact hx'dist.trans (hmul.trans hlt)
  have hx'_det : IsUnit (zfGramMat lam theta x').det := (hr_sub hx'_ball).2
  refine ⟨hx'_det, ?_⟩
  have hlip : LipschitzOnWith K (fun z ↦ toDual ℝ (EuclideanSpace ℝ (Fin N))
      (gradXZfLoss beta0 lam theta0 theta z)) (Metric.closedBall x r) := by
    have hbase := htlip.mono (fun z hz ↦ (hr_sub hz).1)
    rw [lipschitzOnWith_iff_norm_sub_le] at hbase ⊢
    intro u hu v hv
    rw [← map_sub, (toDual ℝ (EuclideanSpace ℝ (Fin N))).norm_map]
    exact hbase hu hv
  have hsub := sub_linear_le_half_lipschitz (convex_closedBall x r)
    (fun z hz ↦ (hasGradientAt_zfLoss beta0 lam theta0 theta z (hr_sub hz).2).hasFDerivAt)
    hlip (Metric.mem_closedBall_self hr.le) hx'_ball
  rw [toDual_apply_apply] at hsub
  have hK2 : (K : ℝ) / 2 ≤ 1 / delta := by
    rw [le_div_iff₀' (by positivity)] at hk2
    rw [le_div_iff₀ hdelta]
    linarith
  have hquad : ((K : ℝ) / 2) * ‖x' - x‖ ^ 2 ≤ (1 / delta) * ‖x' - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
  rw [pgdQuadModel_def]
  linarith

/-- Accepted backtracking step size for Algorithm 3 (repaired PGD). -/
def pgdBacktrackDelta {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if hx : x ∈ movingRegion L dMin ∧ IsUnit (zfGramMat lam theta x).det then
    delta₀ * chi ^ Nat.find (exists_backtrack_pgd L dMin beta0 lam theta0 theta
      hdelta₀ hchi0 hchi1 hx.1 hx.2)
  else delta₀

/-- Positivity of `pgdBacktrackDelta`. -/
theorem pgdBacktrackDelta_pos {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < pgdBacktrackDelta L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x := by
  classical
  rw [pgdBacktrackDelta]
  split_ifs
  · exact mul_pos hdelta₀ (pow_pos hchi0 _)
  · exact hdelta₀

/-- One backtracking step of Algorithm 3 (repaired PGD) on `movingRegion L dMin` and the
nonsingular Gram locus. -/
def pgdBacktrackStep {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) := by
  classical
  exact if x ∈ movingRegion L dMin ∧ IsUnit (zfGramMat lam theta x).det then
    pgdBoxStep L dMin beta0 lam theta0 theta
      (pgdBacktrackDelta L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x) x
  else x

/-- Sequence of iterates generated by Algorithm 3 (repaired PGD) with backtracking line search. -/
@[expose] def pgdBacktrackSeq {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (pgdBacktrackStep L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1)^[t] x₀

@[simp]
theorem pgdBacktrackSeq_zero {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x₀ 0 = x₀ :=
  rfl

/-- Step recurrence for `pgdBacktrackSeq`. -/
theorem pgdBacktrackSeq_succ {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (delta₀ chi : ℝ) (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x₀ (t + 1) =
      pgdBacktrackStep L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1
        (pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x₀ t) :=
  Function.iterate_succ_apply' _ t x₀

private theorem pgdBacktrackStep_spec {N M : ℕ} {L dMin : ℝ} (beta0 lam theta0 : ℝ)
    (theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin)
    (hdet : IsUnit (zfGramMat lam theta x).det) :
    let x' := pgdBacktrackStep L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x
    x' ∈ movingRegion L dMin ∧ IsUnit (zfGramMat lam theta x').det ∧
      zfLoss beta0 lam theta0 theta x' ≤ zfLoss beta0 lam theta0 theta x := by
  classical
  let k := Nat.find (exists_backtrack_pgd L dMin beta0 lam theta0 theta
    hdelta₀ hchi0 hchi1 hx hdet)
  have hspec := Nat.find_spec (exists_backtrack_pgd L dMin beta0 lam theta0 theta
    hdelta₀ hchi0 hchi1 hx hdet)
  have hdelta_eq : pgdBacktrackDelta L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1
      x = delta₀ * chi ^ k := by
    rw [pgdBacktrackDelta]
    split_ifs with h
    · rfl
    · exact absurd ⟨hx, hdet⟩ h
  have hx_eq : pgdBacktrackStep L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x =
      boxProj L dMin (x - (delta₀ * chi ^ k) • gradXZfLoss beta0 lam theta0 theta x) := by
    rw [pgdBacktrackStep]
    split_ifs with h
    · rw [pgdBoxStep_def, hdelta_eq]
    · exact absurd ⟨hx, hdet⟩ h
  rw [hx_eq]
  refine ⟨boxProj_mem_movingRegion_of_mem hx _, hspec.1, ?_⟩
  have hdom := pgdQuadModel_zfLoss_boxProj_le (mul_pos hdelta₀ (pow_pos hchi0 k))
    beta0 lam theta0 theta hx hdet
  exact hspec.2.trans hdom

/-- Every iterate of `pgdBacktrackSeq` remains in `movingRegion L dMin` and preserves Gram
invertibility `IsUnit (zfGramMat lam theta _).det`. -/
theorem pgdBacktrackSeq_feasible {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ movingRegion L dMin)
    (hx₀det : IsUnit (zfGramMat lam theta x₀).det) (t : ℕ) :
    pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x₀ t ∈
        movingRegion L dMin ∧
      IsUnit (zfGramMat lam theta (pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi
        hdelta₀ hchi0 hchi1 x₀ t)).det := by
  induction t with
  | zero => exact ⟨hx₀, hx₀det⟩
  | succ t ih =>
    rw [pgdBacktrackSeq_succ]
    have hsp := pgdBacktrackStep_spec beta0 lam theta0 theta hdelta₀ hchi0 hchi1 ih.1 ih.2
    exact ⟨hsp.1, hsp.2.1⟩

/-- Every iterate of `pgdBacktrackSeq` stays in `movingRegion L dMin`. -/
theorem pgdBacktrackSeq_mem_movingRegion {N M : ℕ} (L dMin beta0 lam theta0 : ℝ)
    (theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ movingRegion L dMin)
    (hx₀det : IsUnit (zfGramMat lam theta x₀).det) (t : ℕ) :
    pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x₀ t ∈
      movingRegion L dMin :=
  (pgdBacktrackSeq_feasible L dMin beta0 lam theta0 theta hdelta₀ hchi0 hchi1 hx₀ hx₀det t).1

/-- Every iterate of `pgdBacktrackSeq` stays inside the nonsingular locus
`IsUnit (zfGramMat lam theta _).det`. -/
theorem pgdBacktrackSeq_isUnit_det {N M : ℕ} (L dMin beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi) (hchi1 : chi < 1)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ movingRegion L dMin)
    (hx₀det : IsUnit (zfGramMat lam theta x₀).det) (t : ℕ) :
    IsUnit (zfGramMat lam theta (pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi
      hdelta₀ hchi0 hchi1 x₀ t)).det :=
  (pgdBacktrackSeq_feasible L dMin beta0 lam theta0 theta hdelta₀ hchi0 hchi1 hx₀ hx₀det t).2

/-- Monotone descent of `zfLoss` along the backtracking Algorithm 3 (PGD) sequence from any
feasible nonsingular starting point. -/
theorem antitone_zfLoss_pgdBacktrackSeq {N M : ℕ} (L dMin beta0 lam theta0 : ℝ)
    (theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ movingRegion L dMin)
    (hx₀det : IsUnit (zfGramMat lam theta x₀).det) :
    Antitone (fun t ↦ zfLoss beta0 lam theta0 theta
      (pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hfeas := pgdBacktrackSeq_feasible L dMin beta0 lam theta0 theta hdelta₀ hchi0 hchi1
    hx₀ hx₀det t
  rw [pgdBacktrackSeq_succ]
  exact (pgdBacktrackStep_spec beta0 lam theta0 theta hdelta₀ hchi0 hchi1 hfeas.1 hfeas.2).2.2

/-- Nonnegative convergence of `zfLoss` along the backtracking Algorithm 3 (PGD) sequence. -/
theorem tendsto_zfLoss_pgdBacktrackSeq {N M : ℕ} (L dMin beta0 lam theta0 : ℝ)
    (theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ movingRegion L dMin)
    (hx₀det : IsUnit (zfGramMat lam theta x₀).det) :
    0 ≤ (⨅ t, zfLoss beta0 lam theta0 theta (pgdBacktrackSeq L dMin beta0 lam theta0 theta
        delta₀ chi hdelta₀ hchi0 hchi1 x₀ t)) ∧
      Tendsto (fun t ↦ zfLoss beta0 lam theta0 theta
          (pgdBacktrackSeq L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x₀ t))
        atTop
        (𝓝 (⨅ t, zfLoss beta0 lam theta0 theta (pgdBacktrackSeq L dMin beta0 lam theta0 theta
          delta₀ chi hdelta₀ hchi0 hchi1 x₀ t))) :=
  ⟨le_ciInf fun _ ↦ zfLoss_nonneg _ _ _ _ _,
    tendsto_atTop_ciInf
      (antitone_zfLoss_pgdBacktrackSeq L dMin beta0 lam theta0 theta hdelta₀ hchi0 hchi1
        hx₀ hx₀det)
      ⟨0, by rintro _ ⟨_, rfl⟩; exact zfLoss_nonneg _ _ _ _ _⟩⟩

/-- First-order box stationarity equivalence for `pgdBoxStep` in terms of `gradient zfLoss` on
the nonsingular locus `IsUnit (zfGramMat lam theta x).det`. -/
theorem pgdBoxStep_fixed_iff_gradient {N M : ℕ} {L dMin delta : ℝ} (hdelta : 0 < delta)
    (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ movingRegion L dMin) (hdet : IsUnit (zfGramMat lam theta x).det) :
    pgdBoxStep L dMin beta0 lam theta0 theta delta x = x ↔
      ∀ y ∈ movingRegion L dMin, 0 ≤ inner ℝ (gradient (zfLoss beta0 lam theta0 theta) x)
        (y - x) := by
  have hgrad := (hasGradientAt_zfLoss beta0 lam theta0 theta x hdet).gradient
  have heq : x - delta • gradXZfLoss beta0 lam theta0 theta x =
      x + delta • (-gradient (zfLoss beta0 lam theta0 theta) x) := by
    rw [hgrad, sub_eq_add_neg, smul_neg]
  rw [pgdBoxStep_def, heq, boxProj_fixed_iff hdelta hx]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 := h y hy
    rwa [inner_neg_left, neg_nonpos] at h1
  · rw [inner_neg_left, neg_nonpos]
    exact h y hy

/-- First-order box stationarity equivalence for `pgdBoxStep` on the nonsingular locus
`IsUnit (zfGramMat lam theta x).det`. -/
theorem pgdBoxStep_fixed_iff {N M : ℕ} {L dMin delta : ℝ} (hdelta : 0 < delta)
    (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ movingRegion L dMin) (hdet : IsUnit (zfGramMat lam theta x).det) :
    pgdBoxStep L dMin beta0 lam theta0 theta delta x = x ↔
      ∀ y ∈ movingRegion L dMin,
        0 ≤ inner ℝ (gradXZfLoss beta0 lam theta0 theta x) (y - x) := by
  rw [pgdBoxStep_fixed_iff_gradient hdelta beta0 lam theta0 theta hx hdet,
    (hasGradientAt_zfLoss beta0 lam theta0 theta x hdet).gradient]

/-- Any feasible nonsingular fixed point of `pgdBacktrackStep` satisfies first-order box
stationarity for both `gradXZfLoss` and `gradient (zfLoss ...)`. -/
theorem pgdBacktrackStep_fixed_stationary {N M : ℕ} (L dMin beta0 lam theta0 : ℝ)
    (theta : Fin M → ℝ) {delta₀ chi : ℝ} (hdelta₀ : 0 < delta₀) (hchi0 : 0 < chi)
    (hchi1 : chi < 1) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin)
    (hdet : IsUnit (zfGramMat lam theta x).det)
    (hfix : pgdBacktrackStep L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x =
      x) :
    (∀ y ∈ movingRegion L dMin, 0 ≤ inner ℝ (gradXZfLoss beta0 lam theta0 theta x) (y - x)) ∧
      (∀ y ∈ movingRegion L dMin,
        0 ≤ inner ℝ (gradient (zfLoss beta0 lam theta0 theta) x) (y - x)) := by
  classical
  have hstep : pgdBoxStep L dMin beta0 lam theta0 theta
      (pgdBacktrackDelta L dMin beta0 lam theta0 theta delta₀ chi hdelta₀ hchi0 hchi1 x) x =
      x := by
    rw [pgdBacktrackStep] at hfix
    split_ifs at hfix with h
    · exact hfix
    · exact absurd ⟨hx, hdet⟩ h
  have hdelta := pgdBacktrackDelta_pos L dMin beta0 lam theta0 theta hdelta₀ hchi0 hchi1 x
  exact ⟨(pgdBoxStep_fixed_iff hdelta beta0 lam theta0 theta hx hdet).1 hstep,
    (pgdBoxStep_fixed_iff_gradient hdelta beta0 lam theta0 theta hx hdet).1 hstep⟩

end Papers.arxiv_2404_03395

end

end
