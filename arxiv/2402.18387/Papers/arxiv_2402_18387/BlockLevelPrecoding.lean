module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Babu, Christos Masouros,
   Constantinos B. Papadias, Yonina C. Eldar, "Precoding for Multi-Cell ISAC: from Coordinated
   Beamforming to Coordinated Multipoint and Bi-Static Sensing", arXiv:2402.18387 (v1),
   https://arxiv.org/abs/2402.18387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2402_18387.FisherInformation
public import Papers.arxiv_2402_18387.SystemModel

import Mathlib.Analysis.Complex.Norm

/-!
# Robust Block-Level Precoding for Multi-Cell CBF and CoMP ISAC

This module formalizes Section III of Nithin Babu, Christos Masouros, Constantinos B. Papadias,
and Yonina C. Eldar, *"Precoding for Multi-Cell ISAC: from Coordinated Beamforming to Coordinated
Multipoint and Bi-Static Sensing"* (`arXiv:2402.18387v1`).

## Main declarations

- **Worst-Case Spherical CSI Quadratic Extrema**:
  `Papers.arxiv_2402_18387.channelOuter`, `Papers.arxiv_2402_18387.worstCaseQuadSdr`,
  `Papers.arxiv_2402_18387.worstCaseQuad_le`, `Papers.arxiv_2402_18387.worstCaseQuad_isLeast`,
  `Papers.arxiv_2402_18387.worstCaseQuad_min_isGreatest`,
  `Papers.arxiv_2402_18387.worstCaseQuad_min_eq_zero_err`.
- **CBF-BLP Formulations `(P1)`, `(P1.A)`, `(P1.B)`**:
  `Papers.arxiv_2402_18387.cbfInterCellLeakage`,
  `Papers.arxiv_2402_18387.cbfWorstCaseIntraInterf`,
  `Papers.arxiv_2402_18387.cbfWorstCaseInterInterf`, `Papers.arxiv_2402_18387.cbfBlpObjective`,
  `Papers.arxiv_2402_18387.cbfP1BObjective`, `Papers.arxiv_2402_18387.CbfP1Feasible`,
  `Papers.arxiv_2402_18387.CbfP1ASdrFeasible`, `Papers.arxiv_2402_18387.CbfP1ARankOneFeasible`,
  `Papers.arxiv_2402_18387.CbfP1ARepairedRankOneFeasible`,
  `Papers.arxiv_2402_18387.CbfP1BSdrFeasible`, `Papers.arxiv_2402_18387.CbfP1BRankOneFeasible`,
  `Papers.arxiv_2402_18387.cbfDecoupled_implies_worstCaseSinr`,
  `Papers.arxiv_2402_18387.cbfDecoupled_repaired_implies_worstCaseSinr`,
  `Papers.arxiv_2402_18387.cbfP1ARepairedRankOneFeasible_zero_err_iff`,
  `Papers.arxiv_2402_18387.cbfP1A_rankOne_implies_P1_of_zero_err`,
  `Papers.arxiv_2402_18387.cbfP1A_repaired_rankOne_implies_P1`,
  `Papers.arxiv_2402_18387.cbfBlp_sdr_upper_bound`,
  `Papers.arxiv_2402_18387.cbfP1B_sdr_upper_bound`,
  `Papers.arxiv_2402_18387.cbfBlp_sdr_feasible_convex`,
  `Papers.arxiv_2402_18387.cbfP1B_sdr_feasible_convex`,
  `Papers.arxiv_2402_18387.cbfBlp_obj_concave`,
  `Papers.arxiv_2402_18387.convexOn_cbfP1BObjective`.
- **CoMP-BLP Formulations `(P2)`, `(P2.A)`, `(P2.B)`**:
  `Papers.arxiv_2402_18387.compWorstCaseInterf`, `Papers.arxiv_2402_18387.compPerBsPower`,
  `Papers.arxiv_2402_18387.compBlpObjective`, `Papers.arxiv_2402_18387.CompP2Feasible`,
  `Papers.arxiv_2402_18387.CompP2ASdrFeasible`,
  `Papers.arxiv_2402_18387.CompP2ARankOneFeasible`,
  `Papers.arxiv_2402_18387.CompP2ARepairedRankOneFeasible`,
  `Papers.arxiv_2402_18387.CompP2BSdrFeasible`,
  `Papers.arxiv_2402_18387.CompP2BRankOneFeasible`,
  `Papers.arxiv_2402_18387.compDecoupled_implies_worstCaseSinr`,
  `Papers.arxiv_2402_18387.compDecoupled_repaired_implies_worstCaseSinr`,
  `Papers.arxiv_2402_18387.compP2ARepairedRankOneFeasible_zero_err_iff`,
  `Papers.arxiv_2402_18387.compP2A_rankOne_implies_P2_of_zero_err`,
  `Papers.arxiv_2402_18387.compP2A_repaired_rankOne_implies_P2`,
  `Papers.arxiv_2402_18387.compBlp_sdr_upper_bound`,
  `Papers.arxiv_2402_18387.compP2B_sdr_upper_bound`,
  `Papers.arxiv_2402_18387.compBlp_sdr_feasible_convex`,
  `Papers.arxiv_2402_18387.compP2B_sdr_feasible_convex`,
  `Papers.arxiv_2402_18387.compBlp_obj_concave`.

## Source correspondence

- Equations (19a)–(19d), (20) (`\label{cbfschur}`–`\label{p1.pt}`): `CbfP1Feasible`,
  `cbfBlpObjective`.
- Equations (21)–(32): `worstCaseQuad_le`,
  `worstCaseQuad_isLeast`, `worstCaseQuad_min_isGreatest`, `worstCaseQuad_min_eq_zero_err`.
- Equations (33)–(37d) (`\label{p1.1.c2}`–`\label{p1.b.2}`): `CbfP1ASdrFeasible`,
  `CbfP1ARankOneFeasible`, `CbfP1ARepairedRankOneFeasible`, `CbfP1BSdrFeasible`,
  `CbfP1BRankOneFeasible`, `cbfDecoupled_implies_worstCaseSinr`,
  `cbfDecoupled_repaired_implies_worstCaseSinr`, `cbfP1A_rankOne_implies_P1_of_zero_err`,
  `cbfP1A_repaired_rankOne_implies_P1`, `cbfP1B_sdr_feasible_convex`, `convexOn_cbfP1BObjective`.
- Equations (38a)–(44d) (`\label{compschur1}`–`\label{p2.b.3}`): `CompP2Feasible`,
  `CompP2ASdrFeasible`, `CompP2ARankOneFeasible`, `CompP2ARepairedRankOneFeasible`,
  `CompP2BSdrFeasible`, `CompP2BRankOneFeasible`, `compWorstCaseInterf`, `compPerBsPower`,
  `compDecoupled_implies_worstCaseSinr`, `compDecoupled_repaired_implies_worstCaseSinr`,
  `compP2A_rankOne_implies_P2_of_zero_err`, `compP2A_repaired_rankOne_implies_P2`,
  `compP2B_sdr_upper_bound`, `compP2B_sdr_feasible_convex`.

## Formalization Notes

- **Worst-case desired-signal minimum (Eq. (22))**: For spherical uncertainty `‖e‖ ≤ r`, the exact
  minimum of `‖(h + e)ᵀ w‖²` is `(max 0 (‖hᵀ w‖ - r ‖w‖))²` rather than `tr(Q W)` (which holds
  only at `r = 0`). Accordingly, the decoupled SINR constraints guarantee worst-case SINR across
  `‖e‖ ≤ δ` either when `δ = 0` or when the desired-signal lower bound uses
  `(max 0 (‖hᵀ w‖ - r ‖w‖))²`.
- **CBF subproblem `(P1.B)` receiver noise variance (Eq. (37b))**: Eq. (37b) misprints `σ_R²`
  (sensing receiver noise variance) instead of `σ_C²` (communication receiver noise variance);
  repaired in `CbfP1BSdrFeasible` using `ch.sigmaCSq`.
- **CoMP channel outer product and per-BS power sum (Eqs. (38d), (40), (43a))**: In CoMP mode,
  the channel outer product matching `‖h_kᵀ w_l‖² = Re(tr(Q_k W_l))` is `Q_k = h_k* h_kᵀ` rather
  than `h_k h_kᴴ`, and the per-BS transmit power sums over all `k : Fin (J * K)` virtual users.
- **CoMP subproblem `(P2.B)` SINR threshold (Eq. (44c))**: Eq. (44c) misprints `γ` instead of
  the fixed `(P2.A)` threshold `γ*` on the right-hand side `γ* σ_C²`; repaired in
  `CompP2BSdrFeasible` using `γStar * ch.sigmaCSq`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2402_18387

/-! ### 1. Worst-Case Spherical CSI Quadratic Extrema -/

section WorstCaseQuadraticExtrema

/-- Conjugate-transpose channel outer product `Q = h* hᵀ` satisfying `‖hᵀ w‖² = Re(tr(Q W))`
for `W = w wᴴ`. -/
def channelOuter {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  vecMulVec (star h.ofLp) h.ofLp

theorem channelOuter_def {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) :
    channelOuter h = vecMulVec (star h.ofLp) h.ofLp := rfl

@[simp]
theorem channelOuter_apply {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    channelOuter h i j = star (h i) * h j := rfl

private lemma re_trace_rankOne_eq_normSq {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    Complex.re ((vecMulVec w.ofLp (star w.ofLp)).trace) = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Worst-case quadratic upper bound in SDR covariance form:
`Re(tr(Q W)) + r² Re(tr(W)) + r ‖Wᵀ h‖₂ + r ‖W h*‖₂` (Eqs. (23), (31), (40)). -/
noncomputable def worstCaseQuadSdr {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) (r : ℝ)
    (W : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Complex.re ((channelOuter h * W).trace) + r ^ 2 * Complex.re (W.trace) +
    r * ‖WithLp.toLp 2 (Wᵀ *ᵥ h.ofLp)‖ + r * ‖WithLp.toLp 2 (W *ᵥ star h.ofLp)‖

theorem worstCaseQuadSdr_def {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) (r : ℝ)
    (W : Matrix (Fin n) (Fin n) ℂ) :
    worstCaseQuadSdr h r W =
      Complex.re ((channelOuter h * W).trace) + r ^ 2 * Complex.re (W.trace) +
        r * ‖WithLp.toLp 2 (Wᵀ *ᵥ h.ofLp)‖ + r * ‖WithLp.toLp 2 (W *ᵥ star h.ofLp)‖ := rfl

private lemma norm_toLp2_star {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    ‖WithLp.toLp 2 (star w.ofLp)‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp

private lemma norm_rankOne_transpose_mulVec {n : ℕ} (h w : EuclideanSpace ℂ (Fin n)) :
    ‖WithLp.toLp 2 ((vecMulVec w.ofLp (star w.ofLp))ᵀ *ᵥ h.ofLp)‖ =
      ‖vecTransposeMul h w‖ * ‖w‖ := by
  have hvec : WithLp.toLp 2 ((vecMulVec w.ofLp (star w.ofLp))ᵀ *ᵥ h.ofLp) =
      vecTransposeMul h w • WithLp.toLp 2 (star w.ofLp) := by
    ext i
    simp [Matrix.mulVec, dotProduct, vecMulVec_apply, vecTransposeMul_def, Finset.mul_sum,
      mul_comm, mul_assoc]
  rw [hvec, norm_smul, norm_toLp2_star]

private lemma norm_rankOne_mulVec_star {n : ℕ} (h w : EuclideanSpace ℂ (Fin n)) :
    ‖WithLp.toLp 2 (vecMulVec w.ofLp (star w.ofLp) *ᵥ star h.ofLp)‖ =
      ‖vecTransposeMul h w‖ * ‖w‖ := by
  have hvec : WithLp.toLp 2 (vecMulVec w.ofLp (star w.ofLp) *ᵥ star h.ofLp) =
      star (vecTransposeMul h w) • w := by
    ext i
    simp [Matrix.mulVec, dotProduct, vecMulVec_apply, vecTransposeMul_def, star_sum, star_mul,
      Finset.mul_sum, mul_comm, mul_left_comm]
  rw [hvec, norm_smul, norm_star]

/-- Exact rank-one expansion of `worstCaseQuadSdr` when `W = w wᴴ`:
`worstCaseQuadSdr h r (w wᴴ) = (‖hᵀ w‖ + r ‖w‖)²` (Eqs. (23), (30), (40)). -/
theorem worstCaseQuadSdr_rankOne {n : ℕ} (h w : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    worstCaseQuadSdr h r (vecMulVec w.ofLp (star w.ofLp)) =
      (‖vecTransposeMul h w‖ + r * ‖w‖) ^ 2 := by
  rw [worstCaseQuadSdr_def, channelOuter_def, ← normSq_vecTransposeMul_eq_trace,
    re_trace_rankOne_eq_normSq, norm_rankOne_transpose_mulVec, norm_rankOne_mulVec_star]
  ring

private lemma norm_toLp2_mulVec_convex_comb {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖WithLp.toLp 2 ((a • M₁ + b • M₂) *ᵥ u)‖ ≤
      a * ‖WithLp.toLp 2 (M₁ *ᵥ u)‖ + b * ‖WithLp.toLp 2 (M₂ *ᵥ u)‖ := by
  have hsplit : WithLp.toLp 2 ((a • M₁ + b • M₂) *ᵥ u) =
      a • WithLp.toLp 2 (M₁ *ᵥ u) + b • WithLp.toLp 2 (M₂ *ᵥ u) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Complex.real_smul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  rw [hsplit]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb])

private lemma re_trace_mul_convex_comb {n : ℕ} (Q W₁ W₂ : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :
    Complex.re ((Q * (a • W₁ + b • W₂)).trace) =
      a * Complex.re ((Q * W₁).trace) + b * Complex.re ((Q * W₂).trace) := by
  simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]

/-- Convexity of `worstCaseQuadSdr h r` in the matrix variable `W` when `0 ≤ r`. -/
theorem convexOn_worstCaseQuadSdr {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    ConvexOn ℝ Set.univ (worstCaseQuadSdr h r) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb _ ↦ ?_⟩
  have h1 : Complex.re ((a • W₁ + b • W₂).trace) =
      a * Complex.re (W₁.trace) + b * Complex.re (W₂.trace) := by
    simp [Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]
  have hn1 : ‖WithLp.toLp 2 ((a • W₁ + b • W₂)ᵀ *ᵥ h.ofLp)‖ ≤
      a * ‖WithLp.toLp 2 (W₁ᵀ *ᵥ h.ofLp)‖ + b * ‖WithLp.toLp 2 (W₂ᵀ *ᵥ h.ofLp)‖ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul]
    exact norm_toLp2_mulVec_convex_comb W₁ᵀ W₂ᵀ h.ofLp ha hb
  have hn2 := norm_toLp2_mulVec_convex_comb W₁ W₂ (star h.ofLp) ha hb
  simp only [worstCaseQuadSdr_def, smul_eq_mul]
  rw [re_trace_mul_convex_comb (channelOuter h) W₁ W₂ a b, h1]
  nlinarith [hr, hn1, hn2]

/-- Worst-case spherical CSI quadratic upper bound: for `0 ≤ r` and `e ∈ csiBall n r`,
`‖(h + e)ᵀ w‖² ≤ (‖hᵀ w‖ + r ‖w‖)² = Re(tr(Q W)) + r² Re(tr(W)) + 2 r ‖hᵀ w‖ ‖w‖`
(Eqs. (23), (29)–(30)). -/
theorem worstCaseQuad_le {n : ℕ} (h w : EuclideanSpace ℂ (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    {e : EuclideanSpace ℂ (Fin n)} (he : e ∈ csiBall n r) :
    ‖vecTransposeMul (h + e) w‖ ^ 2 ≤ (‖vecTransposeMul h w‖ + r * ‖w‖) ^ 2 ∧
      (‖vecTransposeMul h w‖ + r * ‖w‖) ^ 2 =
        Complex.re ((channelOuter h * vecMulVec w.ofLp (star w.ofLp)).trace) +
          r ^ 2 * Complex.re ((vecMulVec w.ofLp (star w.ofLp)).trace) +
          2 * r * (‖vecTransposeMul h w‖ * ‖w‖) := by
  have he_norm : ‖e‖ ≤ r := (mem_csiBall_iff_norm_le hr).mp he
  have htri : ‖vecTransposeMul (h + e) w‖ ≤ ‖vecTransposeMul h w‖ + r * ‖w‖ := by
    rw [vecTransposeMul_add_left]
    have h1 := norm_add_le (vecTransposeMul h w) (vecTransposeMul e w)
    have h2 := (norm_vecTransposeMul_le e w).trans
      (mul_le_mul_of_nonneg_right he_norm (norm_nonneg w))
    linarith
  have hnonneg := add_nonneg (norm_nonneg (vecTransposeMul h w)) (mul_nonneg hr (norm_nonneg w))
  refine ⟨(sq_le_sq₀ (norm_nonneg _) hnonneg).mpr htri, ?_⟩
  rw [channelOuter_def, ← normSq_vecTransposeMul_eq_trace, re_trace_rankOne_eq_normSq]; ring

private lemma exists_aligned_unit_vec {n : ℕ} {w : EuclideanSpace ℂ (Fin n)} (hw : w ≠ 0) :
    ∃ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 ∧ vecTransposeMul u w = (‖w‖ : ℂ) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  let u : EuclideanSpace ℂ (Fin n) := ((1 : ℂ) / (‖w‖ : ℂ)) • WithLp.toLp 2 (star w.ofLp)
  refine ⟨u, ?_, ?_⟩
  · simp [u, norm_smul, norm_toLp2_star, inv_mul_cancel₀ hw_pos.ne']
  · have hsum : ∑ i : Fin n, star (w i) * w i = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.star_def, Complex.conj_mul']
    simp only [u, vecTransposeMul_def, PiLp.smul_apply, Pi.star_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, hsum]
    push_cast; field_simp [hw_ne]

private lemma exists_phase_unit (z : ℂ) : ∃ p : ℂ, ‖p‖ = 1 ∧ p * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    refine ⟨z / (‖z‖ : ℂ), ?_, div_mul_cancel₀ z hzn⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma normSq_vecTransposeMul_add_smul {n : ℕ} (h w u : EuclideanSpace ℂ (Fin n))
    (p : ℂ) (c : ℝ) (hu : vecTransposeMul u w = (‖w‖ : ℂ))
    (hp_norm : ‖p‖ = 1) (hp_mul : p * (‖vecTransposeMul h w‖ : ℂ) = vecTransposeMul h w) :
    ‖vecTransposeMul (h + ((c : ℂ) * p) • u) w‖ ^ 2 = (‖vecTransposeMul h w‖ + c * ‖w‖) ^ 2 := by
  have he_mul : vecTransposeMul (((c : ℂ) * p) • u) w = ((c : ℂ) * p) * vecTransposeMul u w := by
    simp [vecTransposeMul_def, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hlin : vecTransposeMul (h + ((c : ℂ) * p) • u) w =
      p * (((‖vecTransposeMul h w‖ + c * ‖w‖ : ℝ) : ℂ)) := by
    rw [vecTransposeMul_add_left, he_mul, hu]; nth_rw 1 [← hp_mul]; push_cast; ring
  rw [hlin, norm_mul, hp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma aligned_ball_mem {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (p : ℂ) {c r : ℝ}
    (hu : ‖u‖ = 1) (hp : ‖p‖ = 1) (hc : |c| ≤ r) : ((c : ℂ) * p) • u ∈ csiBall n r := by
  rw [mem_csiBall_iff_norm_le ((abs_nonneg c).trans hc)]
  simpa [norm_smul, Complex.norm_real, Real.norm_eq_abs, hp, hu] using hc

/-- Sharpness of the worst-case spherical CSI quadratic maximum: `((‖hᵀ w‖ + r ‖w‖)²)` is the
least upper bound of `‖(h + e)ᵀ w‖²` over `e ∈ csiBall n r` when `0 ≤ r` (Eq. (23)). -/
theorem worstCaseQuad_isLeast {n : ℕ} (h w : EuclideanSpace ℂ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    IsLeast {y : ℝ | ∀ e ∈ csiBall n r, ‖vecTransposeMul (h + e) w‖ ^ 2 ≤ y}
      ((‖vecTransposeMul h w‖ + r * ‖w‖) ^ 2) := by
  refine ⟨fun e he ↦ (worstCaseQuad_le h w hr he).1, fun y hy ↦ ?_⟩
  by_cases hw : w = 0
  · simpa [hw] using hy 0 (zero_mem_csiBall n r)
  · obtain ⟨u, hu, hu_mul⟩ := exists_aligned_unit_vec hw
    obtain ⟨p, hp, hp_mul⟩ := exists_phase_unit (vecTransposeMul h w)
    exact (normSq_vecTransposeMul_add_smul h w u p r hu_mul hp hp_mul) ▸
      hy _ (aligned_ball_mem u p hu hp (by rw [abs_of_nonneg hr]))

/-- Repaired worst-case spherical CSI quadratic minimum: `((max 0 (‖hᵀ w‖ - r ‖w‖))²)` is the
greatest lower bound of `‖(h + e)ᵀ w‖²` over `e ∈ csiBall n r` when `0 ≤ r` (cf. Eq. (22)). -/
theorem worstCaseQuad_min_isGreatest {n : ℕ} (h w : EuclideanSpace ℂ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest {y : ℝ | ∀ e ∈ csiBall n r, y ≤ ‖vecTransposeMul (h + e) w‖ ^ 2}
      ((max 0 (‖vecTransposeMul h w‖ - r * ‖w‖)) ^ 2) := by
  refine ⟨fun e he ↦ ?_, fun y hy ↦ ?_⟩
  · have he_norm : ‖e‖ ≤ r := (mem_csiBall_iff_norm_le hr).mp he
    have hlow : ‖vecTransposeMul h w‖ - r * ‖w‖ ≤ ‖vecTransposeMul (h + e) w‖ := by
      rw [vecTransposeMul_add_left]
      have htri := norm_add_le (vecTransposeMul h w + vecTransposeMul e w) (-vecTransposeMul e w)
      have hew := (norm_vecTransposeMul_le e w).trans
        (mul_le_mul_of_nonneg_right he_norm (norm_nonneg w))
      simp only [add_neg_cancel_right, norm_neg] at htri; linarith
    exact (sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr (max_le (norm_nonneg _) hlow)
  · by_cases hw : w = 0
    · simpa [hw] using hy 0 (zero_mem_csiBall n r)
    · obtain ⟨u, hu, hu_mul⟩ := exists_aligned_unit_vec hw
      obtain ⟨p, hp, hp_mul⟩ := exists_phase_unit (vecTransposeMul h w)
      by_cases hcase : r * ‖w‖ ≤ ‖vecTransposeMul h w‖
      · have he_val := normSq_vecTransposeMul_add_smul h w u p (-r) hu_mul hp hp_mul
        have hsub : ‖vecTransposeMul h w‖ + -r * ‖w‖ = ‖vecTransposeMul h w‖ - r * ‖w‖ := by ring
        rw [max_eq_right (sub_nonneg.mpr hcase), ← hsub]
        exact he_val ▸ hy _ (aligned_ball_mem u p hu hp (by rw [abs_neg, abs_of_nonneg hr]))
      · push Not at hcase
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let r₀ : ℝ := ‖vecTransposeMul h w‖ / ‖w‖
        have hr0_le : r₀ ≤ r := (div_le_iff₀ hw_pos).mpr hcase.le
        have he_val := normSq_vecTransposeMul_add_smul h w u p (-r₀) hu_mul hp hp_mul
        have hr0_eq : ‖vecTransposeMul h w‖ + -r₀ * ‖w‖ = 0 := by
          simp [r₀, div_mul_cancel₀ _ hw_pos.ne']
        rw [max_eq_left (sub_nonpos.mpr hcase.le), zero_pow two_ne_zero]
        rw [hr0_eq, zero_pow two_ne_zero] at he_val
        exact he_val ▸ hy _ (aligned_ball_mem u p hu hp
          (by rwa [abs_neg, abs_of_nonneg (div_nonneg (norm_nonneg _) hw_pos.le)]))

/-- Specialization of the worst-case lower bound to zero CSI uncertainty (`r = 0`), recovering
`tr(Q W) = ‖hᵀ w‖²` (Eq. (22)). -/
theorem worstCaseQuad_min_eq_zero_err {n : ℕ} (h w : EuclideanSpace ℂ (Fin n)) :
    (max 0 (‖vecTransposeMul h w‖ - 0 * ‖w‖)) ^ 2 =
      Complex.re ((channelOuter h * vecMulVec w.ofLp (star w.ofLp)).trace) := by
  rw [zero_mul, sub_zero, max_eq_right (norm_nonneg _),
    channelOuter_def, ← normSq_vecTransposeMul_eq_trace]

/-- CBF specialization (`r = δ`) of the worst-case quadratic upper bound (Eqs. (23), (31)–(32)). -/
theorem cbfWorstCaseQuad_le {Ntx : ℕ} (h w : EuclideanSpace ℂ (Fin Ntx)) {δ : ℝ} (hδ : 0 ≤ δ)
    {e : EuclideanSpace ℂ (Fin Ntx)} (he : e ∈ cbfCsiBall Ntx δ) :
    ‖vecTransposeMul (h + e) w‖ ^ 2 ≤
      worstCaseQuadSdr h δ (vecMulVec w.ofLp (star w.ofLp)) := by
  rw [worstCaseQuadSdr_rankOne]
  exact (worstCaseQuad_le h w hδ ((cbfCsiBall_def Ntx δ).symm ▸ he)).1

/-- CoMP specialization (`r = √J * δ`) of the worst-case quadratic upper bound (Eq. (40)). -/
theorem compWorstCaseQuad_le {J Ntx : ℕ} (h w : EuclideanSpace ℂ (Fin (J * Ntx)))
    {δ : ℝ} (hδ : 0 ≤ δ) {e : EuclideanSpace ℂ (Fin (J * Ntx))} (he : e ∈ compCsiBall J Ntx δ) :
    ‖vecTransposeMul (h + e) w‖ ^ 2 ≤
      worstCaseQuadSdr h (Real.sqrt J * δ) (vecMulVec w.ofLp (star w.ofLp)) := by
  rw [worstCaseQuadSdr_rankOne]
  exact (worstCaseQuad_le h w (mul_nonneg (Real.sqrt_nonneg J) hδ)
    ((mem_csiBall_iff_norm_le (mul_nonneg (Real.sqrt_nonneg J) hδ)).mpr
      ((mem_compCsiBall_iff_norm_le hδ).mp he))).1

end WorstCaseQuadraticExtrema

/-! ### 2. CBF-BLP Formulations `(P1)`, `(P1.A)`, and `(P1.B)` -/

section CbfBlpFormulations

/-- Inter-cell target power leakage `Re(vᵀ R v*)` radiated by a base station with transmit
covariance `R` along target direction `v` (Eqs. (19b), (36a)). -/
noncomputable def cbfInterCellLeakage {Ntx : ℕ} (v : Fin Ntx → ℂ)
    (R : Matrix (Fin Ntx) (Fin Ntx) ℂ) : ℝ := Complex.re (v ⬝ᵥ (R *ᵥ star v))
theorem cbfInterCellLeakage_def {Ntx : ℕ} (v : Fin Ntx → ℂ) (R : Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfInterCellLeakage v R = Complex.re (v ⬝ᵥ (R *ᵥ star v)) := rfl

theorem cbfInterCellLeakage_add {Ntx : ℕ} (v : Fin Ntx → ℂ)
    (R₁ R₂ : Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfInterCellLeakage v (R₁ + R₂) = cbfInterCellLeakage v R₁ + cbfInterCellLeakage v R₂ := by
  simp only [cbfInterCellLeakage_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

theorem cbfInterCellLeakage_smul {Ntx : ℕ} (v : Fin Ntx → ℂ) (c : ℝ)
    (R : Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfInterCellLeakage v (c • R) = c * cbfInterCellLeakage v R := by
  have hsmul : (c • R) *ᵥ star v = (c : ℂ) • (R *ᵥ star v) := by
    ext i; simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_assoc]
  rw [cbfInterCellLeakage_def, hsmul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    cbfInterCellLeakage_def]

/-- Worst-case intra-cell interference upper bound for user `k` in cell `m` under spherical
CSI radius `δ` and user transmit covariances `W` (Eqs. (31), (33)). -/
noncomputable def cbfWorstCaseIntraInterf {K Ntx : ℕ} (h : EuclideanSpace ℂ (Fin Ntx)) (δ : ℝ)
    (W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (k : Fin K) : ℝ :=
  ∑ l ∈ Finset.univ.erase k, worstCaseQuadSdr h δ (W l)
theorem cbfWorstCaseIntraInterf_def {K Ntx : ℕ} (h : EuclideanSpace ℂ (Fin Ntx)) (δ : ℝ)
    (W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (k : Fin K) :
    cbfWorstCaseIntraInterf h δ W k = ∑ l ∈ Finset.univ.erase k, worstCaseQuadSdr h δ (W l) := rfl

/-- Worst-case inter-cell interference upper bound from a neighboring BS with user
covariances `W` to a user with nominal channel `h` under CSI radius `δ` (Eqs. (32), (34)). -/
noncomputable def cbfWorstCaseInterInterf {K Ntx : ℕ} (h : EuclideanSpace ℂ (Fin Ntx)) (δ : ℝ)
    (W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) : ℝ :=
  ∑ l : Fin K, worstCaseQuadSdr h δ (W l)
theorem cbfWorstCaseInterInterf_def {K Ntx : ℕ} (h : EuclideanSpace ℂ (Fin Ntx)) (δ : ℝ)
    (W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfWorstCaseInterInterf h δ W = ∑ l : Fin K, worstCaseQuadSdr h δ (W l) := rfl

/-- Weighted CBF-BLP multi-objective combining CRB minimization and minimum SINR
maximization (Eqs. (19), (36)). -/
noncomputable def cbfBlpObjective (ρ nfR nfC t0 γ : ℝ) : ℝ :=
  (ρ / nfR) * (-t0) + ((1 - ρ) / nfC) * γ
theorem cbfBlpObjective_def (ρ nfR nfC t0 γ : ℝ) :
    cbfBlpObjective ρ nfR nfC t0 γ = (ρ / nfR) * (-t0) + ((1 - ρ) / nfC) * γ := rfl

/-- Weighted CBF-BLP subproblem `(P1.B)` leakage-and-interference objective (Eq. (37)). -/
noncomputable def cbfP1BObjective
    (P_leak Iintra Iinter_m P_leak_max Iintra_max Iinter_max : ℝ) (J : ℕ) : ℝ :=
  P_leak / P_leak_max + Iintra / Iintra_max + Iinter_m / (((J - 1 : ℕ) : ℝ) * Iinter_max)
theorem cbfP1BObjective_def (P_leak Iintra Iinter_m P_leak_max Iintra_max Iinter_max : ℝ) (J : ℕ) :
    cbfP1BObjective P_leak Iintra Iinter_m P_leak_max Iintra_max Iinter_max J =
      P_leak / P_leak_max + Iintra / Iintra_max +
        Iinter_m / (((J - 1 : ℕ) : ℝ) * Iinter_max) := rfl

/-- Cell-level `3 × 3` CBF Fisher Information Matrix for BS `m` given all-cell transmit
covariances `Rall` and cell-`m` transmit covariance `Rm`. -/
noncomputable def cbfCellFim (J Nrx Ntx L : ℕ) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Rall : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (Rm : Matrix (Fin Ntx) (Fin Ntx) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  cbfFimOfCov L
    (cbfNoiseCov L σRSq (fun n m' ↦ targetResponse (α n m') (a m') (v n m')) Rall m)⁻¹
    (α m m) (a m) (adot m) (v m m) (vdot m m) Rm

theorem cbfCellFim_def (J Nrx Ntx L : ℕ) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Rall : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (Rm : Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m Rall Rm =
      cbfFimOfCov L
        (cbfNoiseCov L σRSq (fun n m' ↦ targetResponse (α n m') (a m') (v n m')) Rall m)⁻¹
        (α m m) (a m) (adot m) (v m m) (vdot m m) Rm := rfl

/-- Feasibility predicate for the multi-cell CBF-BLP problem `(P1)` (Eqs. (19a)–(19d), (20)). -/
def CbfP1Feasible (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (δ P_leak P_t : ℝ) (bf : CbfBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (γ : ℝ) : Prop :=
  (∀ m l, (schurLmi4
    (cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ cbfTxCov bf n) (cbfTxCov bf m))
    l (t m l)).PosSemidef) ∧ (∀ m n, cbfInterCellLeakage (v m n) (cbfTxCov bf m) ≤ P_leak) ∧
  (∀ m k, ∀ e ∈ cbfCsiBall Ntx δ, γ ≤ cbfSinr ch bf m k e) ∧
  (∀ m, ∑ k, Complex.re ((cbfUserCov bf m k).trace) ≤ P_t)

/-- Feasibility predicate for the SDR subproblem `(P1.A)` at BS `m` with fixed interfering
covariances `Wother` and budgets `(P_leak, Iintra, Iinter)` (Eqs. (33)–(36d)). -/
def CbfP1ASdrFeasible (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_leak P_t Iintra Iinter : ℝ) (W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (t : Fin 3 → ℝ)
    (γ : ℝ) : Prop :=
  let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) (∑ k, W k)
  (∀ k, (W k).PosSemidef) ∧ (∀ l, (schurLmi4 Fm l (t l)).PosSemidef) ∧
  (∀ n, cbfInterCellLeakage (v m n) (∑ k, W k) ≤ P_leak) ∧ (∑ k, Complex.re ((W k).trace) ≤ P_t) ∧
  (∀ k, cbfWorstCaseIntraInterf (ch.h m m k) δ W k ≤ Iintra) ∧
  (∀ n ≠ m, ∀ k, cbfWorstCaseInterInterf (ch.h m n k) δ W ≤ Iinter / ((J : ℝ) - 1)) ∧
  (∀ k, Complex.re ((channelOuter (ch.h m m k) * W k).trace) - γ * (Iintra + Iinter) ≥
    γ * ch.sigmaCSq)

/-- Rank-one beamformer feasibility predicate for `(P1.A)` at BS `m` prior to semidefinite
relaxation. -/
def CbfP1ARankOneFeasible (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_leak P_t Iintra Iinter : ℝ) (w : Fin K → EuclideanSpace ℂ (Fin Ntx)) (t : Fin 3 → ℝ)
    (γ : ℝ) : Prop :=
  let R := ∑ k : Fin K, vecMulVec (w k).ofLp (star (w k).ofLp)
  let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) R
  (∀ l, (schurLmi4 Fm l (t l)).PosSemidef) ∧ (∀ n, cbfInterCellLeakage (v m n) R ≤ P_leak) ∧
  (∑ k, ‖w k‖ ^ 2 ≤ P_t) ∧
  (∀ k, ∑ l ∈ Finset.univ.erase k,
    (‖vecTransposeMul (ch.h m m k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iintra) ∧
  (∀ n ≠ m, ∀ k, ∑ l : Fin K,
    (‖vecTransposeMul (ch.h m n k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iinter / ((J : ℝ) - 1)) ∧
  (∀ k, ‖vecTransposeMul (ch.h m m k) (w k)‖ ^ 2 - γ * (Iintra + Iinter) ≥ γ * ch.sigmaCSq)

/-- Repaired rank-one beamformer feasibility predicate for `(P1.A)` at BS `m` using the exact
spherical CSI desired-signal lower bound `(max 0 (‖h_{m,mk}ᵀ w_k‖ - δ ‖w_k‖))²`. -/
def CbfP1ARepairedRankOneFeasible (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_leak P_t Iintra Iinter : ℝ) (w : Fin K → EuclideanSpace ℂ (Fin Ntx)) (t : Fin 3 → ℝ)
    (γ : ℝ) : Prop :=
  let R := ∑ k : Fin K, vecMulVec (w k).ofLp (star (w k).ofLp)
  let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) R
  (∀ l, (schurLmi4 Fm l (t l)).PosSemidef) ∧ (∀ n, cbfInterCellLeakage (v m n) R ≤ P_leak) ∧
  (∑ k, ‖w k‖ ^ 2 ≤ P_t) ∧
  (∀ k, ∑ l ∈ Finset.univ.erase k,
    (‖vecTransposeMul (ch.h m m k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iintra) ∧
  (∀ n ≠ m, ∀ k, ∑ l : Fin K,
    (‖vecTransposeMul (ch.h m n k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iinter / ((J : ℝ) - 1)) ∧
  (∀ k, (max 0 (‖vecTransposeMul (ch.h m m k) (w k)‖ - δ * ‖w k‖)) ^ 2 -
    γ * (Iintra + Iinter) ≥ γ * ch.sigmaCSq)

/-- Feasibility predicate for the SDR leakage-minimization subproblem `(P1.B)` at BS `m`
(Eqs. (37a)–(37d)). -/
def CbfP1BSdrFeasible (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_t IinterStar : ℝ) (tStar : Fin 3 → ℝ) (γStar : ℝ)
    (W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (P_leak Iintra Iinter_m : ℝ) : Prop :=
  let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) (∑ k, W k)
  (∀ k, (W k).PosSemidef) ∧ (∀ l, (schurLmi4 Fm l (tStar l)).PosSemidef) ∧
  (∀ k, Complex.re ((channelOuter (ch.h m m k) * W k).trace) -
    γStar * (Iintra + IinterStar) ≥ γStar * ch.sigmaCSq) ∧
  (∀ n ≠ m, ∀ k, cbfWorstCaseInterInterf (ch.h m n k) δ W ≤ Iinter_m / ((J : ℝ) - 1)) ∧
  Iinter_m ≤ IinterStar ∧ (∀ n, cbfInterCellLeakage (v m n) (∑ k, W k) ≤ P_leak) ∧
  (∑ k, Complex.re ((W k).trace) ≤ P_t) ∧ (∀ k, cbfWorstCaseIntraInterf (ch.h m m k) δ W k ≤ Iintra)

/-- Rank-one beamformer feasibility predicate for `(P1.B)` at BS `m`. -/
def CbfP1BRankOneFeasible (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (δ P_t IinterStar : ℝ)
    (tStar : Fin 3 → ℝ) (γStar : ℝ) (w : Fin K → EuclideanSpace ℂ (Fin Ntx))
    (P_leak Iintra Iinter_m : ℝ) : Prop :=
  let R := ∑ k : Fin K, vecMulVec (w k).ofLp (star (w k).ofLp)
  let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) R
  (∀ l, (schurLmi4 Fm l (tStar l)).PosSemidef) ∧
  (∀ k, ‖vecTransposeMul (ch.h m m k) (w k)‖ ^ 2 -
    γStar * (Iintra + IinterStar) ≥ γStar * ch.sigmaCSq) ∧
  (∀ n ≠ m, ∀ k, ∑ l : Fin K,
    (‖vecTransposeMul (ch.h m n k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iinter_m / ((J : ℝ) - 1)) ∧
  Iinter_m ≤ IinterStar ∧ (∀ n, cbfInterCellLeakage (v m n) R ≤ P_leak) ∧
  (∑ k, ‖w k‖ ^ 2 ≤ P_t) ∧ (∀ k, ∑ l ∈ Finset.univ.erase k,
    (‖vecTransposeMul (ch.h m m k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iintra)

theorem CbfP1Feasible_def (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (δ P_leak P_t : ℝ) (bf : CbfBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (γ : ℝ) :
    CbfP1Feasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_leak P_t bf t γ =
      ((∀ m l, (schurLmi4 (cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m
          (fun n ↦ cbfTxCov bf n) (cbfTxCov bf m)) l (t m l)).PosSemidef) ∧
        (∀ m n, cbfInterCellLeakage (v m n) (cbfTxCov bf m) ≤ P_leak) ∧
        (∀ m k, ∀ e ∈ cbfCsiBall Ntx δ, γ ≤ cbfSinr ch bf m k e) ∧
        (∀ m, ∑ k, Complex.re ((cbfUserCov bf m k).trace) ≤ P_t)) := rfl

theorem CbfP1ASdrFeasible_def (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_leak P_t Iintra Iinter : ℝ) (W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (t : Fin 3 → ℝ)
    (γ : ℝ) :
    CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
        δ P_leak P_t Iintra Iinter W t γ =
      let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) (∑ k, W k)
      ((∀ k, (W k).PosSemidef) ∧ (∀ l, (schurLmi4 Fm l (t l)).PosSemidef) ∧
        (∀ n, cbfInterCellLeakage (v m n) (∑ k, W k) ≤ P_leak) ∧
        (∑ k, Complex.re ((W k).trace) ≤ P_t) ∧
        (∀ k, cbfWorstCaseIntraInterf (ch.h m m k) δ W k ≤ Iintra) ∧
        (∀ n ≠ m, ∀ k, cbfWorstCaseInterInterf (ch.h m n k) δ W ≤ Iinter / ((J : ℝ) - 1)) ∧
        (∀ k, Complex.re ((channelOuter (ch.h m m k) * W k).trace) - γ * (Iintra + Iinter) ≥
          γ * ch.sigmaCSq)) := rfl

theorem CbfP1ARankOneFeasible_def (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_leak P_t Iintra Iinter : ℝ) (w : Fin K → EuclideanSpace ℂ (Fin Ntx)) (t : Fin 3 → ℝ)
    (γ : ℝ) :
    CbfP1ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
        δ P_leak P_t Iintra Iinter w t γ =
      let R := ∑ k : Fin K, vecMulVec (w k).ofLp (star (w k).ofLp)
      let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) R
      ((∀ l, (schurLmi4 Fm l (t l)).PosSemidef) ∧ (∀ n, cbfInterCellLeakage (v m n) R ≤ P_leak) ∧
        (∑ k, ‖w k‖ ^ 2 ≤ P_t) ∧
        (∀ k, ∑ l ∈ Finset.univ.erase k,
          (‖vecTransposeMul (ch.h m m k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iintra) ∧
        (∀ n ≠ m, ∀ k, ∑ l : Fin K,
          (‖vecTransposeMul (ch.h m n k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iinter / ((J : ℝ) - 1)) ∧
        (∀ k, ‖vecTransposeMul (ch.h m m k) (w k)‖ ^ 2 - γ * (Iintra + Iinter) ≥
          γ * ch.sigmaCSq)) := rfl

theorem CbfP1ARepairedRankOneFeasible_def (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx)
    (σRSq : ℝ) (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_leak P_t Iintra Iinter : ℝ) (w : Fin K → EuclideanSpace ℂ (Fin Ntx)) (t : Fin 3 → ℝ)
    (γ : ℝ) :
    CbfP1ARepairedRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
        δ P_leak P_t Iintra Iinter w t γ =
      let R := ∑ k : Fin K, vecMulVec (w k).ofLp (star (w k).ofLp)
      let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) R
      ((∀ l, (schurLmi4 Fm l (t l)).PosSemidef) ∧ (∀ n, cbfInterCellLeakage (v m n) R ≤ P_leak) ∧
        (∑ k, ‖w k‖ ^ 2 ≤ P_t) ∧
        (∀ k, ∑ l ∈ Finset.univ.erase k,
          (‖vecTransposeMul (ch.h m m k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iintra) ∧
        (∀ n ≠ m, ∀ k, ∑ l : Fin K,
          (‖vecTransposeMul (ch.h m n k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iinter / ((J : ℝ) - 1)) ∧
        (∀ k, (max 0 (‖vecTransposeMul (ch.h m m k) (w k)‖ - δ * ‖w k‖)) ^ 2 -
          γ * (Iintra + Iinter) ≥ γ * ch.sigmaCSq)) := rfl

theorem cbfP1ARepairedRankOneFeasible_zero_err_iff {J K Nrx Ntx L : ℕ}
    (ch : CbfChannel J K Ntx) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (P_leak P_t Iintra Iinter : ℝ) (w : Fin K → EuclideanSpace ℂ (Fin Ntx)) (t : Fin 3 → ℝ)
    (γ : ℝ) :
    CbfP1ARepairedRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
        0 P_leak P_t Iintra Iinter w t γ ↔
      CbfP1ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
        0 P_leak P_t Iintra Iinter w t γ := by
  have hmax (k : Fin K) :
      max 0 (‖vecTransposeMul (ch.h m m k) (w k)‖ - 0 * ‖w k‖) =
        ‖vecTransposeMul (ch.h m m k) (w k)‖ := by
    rw [zero_mul, sub_zero, max_eq_right (norm_nonneg _)]
  simp only [CbfP1ARepairedRankOneFeasible_def, CbfP1ARankOneFeasible_def, hmax]

theorem CbfP1BSdrFeasible_def (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_t IinterStar : ℝ) (tStar : Fin 3 → ℝ) (γStar : ℝ)
    (W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (P_leak Iintra Iinter_m : ℝ) :
    CbfP1BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
        δ P_t IinterStar tStar γStar W P_leak Iintra Iinter_m =
      let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) (∑ k, W k)
      ((∀ k, (W k).PosSemidef) ∧ (∀ l, (schurLmi4 Fm l (tStar l)).PosSemidef) ∧
        (∀ k, Complex.re ((channelOuter (ch.h m m k) * W k).trace) -
          γStar * (Iintra + IinterStar) ≥ γStar * ch.sigmaCSq) ∧
        (∀ n ≠ m, ∀ k, cbfWorstCaseInterInterf (ch.h m n k) δ W ≤ Iinter_m / ((J : ℝ) - 1)) ∧
        Iinter_m ≤ IinterStar ∧ (∀ n, cbfInterCellLeakage (v m n) (∑ k, W k) ≤ P_leak) ∧
        (∑ k, Complex.re ((W k).trace) ≤ P_t) ∧
        (∀ k, cbfWorstCaseIntraInterf (ch.h m m k) δ W k ≤ Iintra)) := rfl

theorem CbfP1BRankOneFeasible_def (J K Nrx Ntx L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v vdot : Fin J → Fin J → Fin Ntx → ℂ)
    (m : Fin J) (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (δ P_t IinterStar : ℝ)
    (tStar : Fin 3 → ℝ) (γStar : ℝ) (w : Fin K → EuclideanSpace ℂ (Fin Ntx))
    (P_leak Iintra Iinter_m : ℝ) :
    CbfP1BRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
        δ P_t IinterStar tStar γStar w P_leak Iintra Iinter_m =
      let R := ∑ k : Fin K, vecMulVec (w k).ofLp (star (w k).ofLp)
      let Fm := cbfCellFim J Nrx Ntx L σRSq α a adot v vdot m (fun n ↦ ∑ k, Wother n k) R
      ((∀ l, (schurLmi4 Fm l (tStar l)).PosSemidef) ∧
        (∀ k, ‖vecTransposeMul (ch.h m m k) (w k)‖ ^ 2 -
          γStar * (Iintra + IinterStar) ≥ γStar * ch.sigmaCSq) ∧
        (∀ n ≠ m, ∀ k, ∑ l : Fin K,
          (‖vecTransposeMul (ch.h m n k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iinter_m / ((J : ℝ) - 1)) ∧
        Iinter_m ≤ IinterStar ∧ (∀ n, cbfInterCellLeakage (v m n) R ≤ P_leak) ∧
        (∑ k, ‖w k‖ ^ 2 ≤ P_t) ∧ (∀ k, ∑ l ∈ Finset.univ.erase k,
          (‖vecTransposeMul (ch.h m m k) (w l)‖ + δ * ‖w l‖) ^ 2 ≤ Iintra)) := rfl

private lemma sinr_le_of_quad_bounds {num interf interfB sigB σ γ : ℝ}
    (hσ : 0 < σ) (hinterf_nonneg : 0 ≤ interf) (hγ : 0 ≤ γ)
    (hinterf_le : interf ≤ interfB) (hnum_low : sigB ≤ num)
    (hsig : sigB - γ * interfB ≥ γ * σ) : γ ≤ num / (interf + σ) := by
  rw [le_div_iff₀ (add_pos_of_nonneg_of_pos hinterf_nonneg hσ)]
  have h1 := mul_le_mul_of_nonneg_left (add_le_add_left hinterf_le σ) hγ; linarith

private lemma cbf_interf_le_of_decoupled {J K Ntx : ℕ} (ch : CbfChannel J K Ntx)
    (bf : CbfBeamformer J K Ntx) {δ : ℝ} (Iintra : Fin J → ℝ) {Iinter : ℝ}
    (hδ : 0 ≤ δ) (hIinter : 0 ≤ Iinter)
    (hIntra : ∀ m k, ∑ l ∈ Finset.univ.erase k,
      (‖vecTransposeMul (ch.h m m k) (bf.w m l)‖ + δ * ‖bf.w m l‖) ^ 2 ≤ Iintra m)
    (hInter : ∀ n m, m ≠ n → ∀ k, ∑ l : Fin K,
      (‖vecTransposeMul (ch.h n m k) (bf.w n l)‖ + δ * ‖bf.w n l‖) ^ 2 ≤ Iinter / ((J : ℝ) - 1))
    (m : Fin J) (k : Fin K) {e : EuclideanSpace ℂ (Fin Ntx)} (he : e ∈ cbfCsiBall Ntx δ) :
    cbfIntraInterf ch bf m k e ≤ Iintra m ∧ cbfInterInterf ch bf m k e ≤ Iinter := by
  have he' : e ∈ csiBall Ntx δ := (cbfCsiBall_def Ntx δ).symm ▸ he
  refine ⟨?_, ?_⟩
  · rw [cbfIntraInterf_def]
    exact (Finset.sum_le_sum fun l _ ↦ (worstCaseQuad_le (ch.h m m k) (bf.w m l) hδ he').1).trans
      (hIntra m k)
  · rw [cbfInterInterf_def]
    have hsum : ∑ n ∈ Finset.univ.erase m, cbfInterInterfFrom ch bf n m k e ≤
        ∑ _n ∈ Finset.univ.erase m, Iinter / ((J : ℝ) - 1) :=
      Finset.sum_le_sum fun n hn ↦ by
        rw [cbfInterInterfFrom_def]
        exact (Finset.sum_le_sum fun l _ ↦
          (worstCaseQuad_le (ch.h n m k) (bf.w n l) hδ he').1).trans
          (hInter n m (Finset.ne_of_mem_erase hn).symm k)
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin,
      nsmul_eq_mul]
    by_cases hJ : J = 1
    · subst hJ; simpa using hIinter
    · have hJpos : 1 ≤ J := Nat.succ_le_of_lt (Fin.pos m)
      have hne : (J : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hJ)
      rw [Nat.cast_pred hJpos, mul_div_cancel₀ _ hne]

/-- Decoupled interference and signal constraints `(33)–(35)` imply the worst-case SINR
guarantee `γ ≤ cbfSinr ch bf m k e` for all `e ∈ cbfCsiBall Ntx δ` when `δ = 0` (where
`tr(Q_{m,mk} W_{mk})` equals the worst-case desired-signal power). -/
theorem cbfDecoupled_implies_worstCaseSinr {J K Ntx : ℕ} (ch : CbfChannel J K Ntx)
    (bf : CbfBeamformer J K Ntx) {δ γ Iintra Iinter : ℝ}
    (hσ : 0 < ch.sigmaCSq) (hγ : 0 ≤ γ) (hIinter : 0 ≤ Iinter) (hδ : δ = 0)
    (hIntra : ∀ m k, ∑ l ∈ Finset.univ.erase k,
      (‖vecTransposeMul (ch.h m m k) (bf.w m l)‖ + δ * ‖bf.w m l‖) ^ 2 ≤ Iintra)
    (hInter : ∀ n m, m ≠ n → ∀ k, ∑ l : Fin K,
      (‖vecTransposeMul (ch.h n m k) (bf.w n l)‖ + δ * ‖bf.w n l‖) ^ 2 ≤ Iinter / ((J : ℝ) - 1))
    (hSig : ∀ m k,
      ‖vecTransposeMul (ch.h m m k) (bf.w m k)‖ ^ 2 - γ * (Iintra + Iinter) ≥ γ * ch.sigmaCSq)
    (m : Fin J) (k : Fin K) {e : EuclideanSpace ℂ (Fin Ntx)} (he : e ∈ cbfCsiBall Ntx δ) :
    γ ≤ cbfSinr ch bf m k e := by
  subst hδ
  obtain ⟨hIn, hIc⟩ :=
    cbf_interf_le_of_decoupled ch bf (fun _ ↦ Iintra) le_rfl hIinter hIntra hInter m k he
  obtain rfl : e = 0 := norm_le_zero_iff.mp
    ((mem_csiBall_iff_norm_le le_rfl).mp ((cbfCsiBall_def Ntx 0).symm ▸ he))
  rw [cbfSinr_def, add_zero]
  exact sinr_le_of_quad_bounds hσ
    (add_nonneg (cbfIntraInterf_nonneg ch bf m k 0) (cbfInterInterf_nonneg ch bf m k 0))
    hγ (add_le_add hIn hIc) le_rfl (hSig m k)

/-- Repaired decoupled SINR sufficiency for arbitrary `0 ≤ δ`: using the exact worst-case
desired-signal lower bound `(max 0 (‖hᵀ w‖ - δ ‖w‖))²` guarantees `γ ≤ cbfSinr ch bf m k e`
across the full spherical CSI ball `cbfCsiBall Ntx δ`. -/
theorem cbfDecoupled_repaired_implies_worstCaseSinr {J K Ntx : ℕ} (ch : CbfChannel J K Ntx)
    (bf : CbfBeamformer J K Ntx) {δ γ Iintra Iinter : ℝ}
    (hσ : 0 < ch.sigmaCSq) (hγ : 0 ≤ γ) (hIinter : 0 ≤ Iinter) (hδ : 0 ≤ δ)
    (hIntra : ∀ m k, ∑ l ∈ Finset.univ.erase k,
      (‖vecTransposeMul (ch.h m m k) (bf.w m l)‖ + δ * ‖bf.w m l‖) ^ 2 ≤ Iintra)
    (hInter : ∀ n m, m ≠ n → ∀ k, ∑ l : Fin K,
      (‖vecTransposeMul (ch.h n m k) (bf.w n l)‖ + δ * ‖bf.w n l‖) ^ 2 ≤ Iinter / ((J : ℝ) - 1))
    (hSig : ∀ m k, (max 0 (‖vecTransposeMul (ch.h m m k) (bf.w m k)‖ - δ * ‖bf.w m k‖)) ^ 2 -
      γ * (Iintra + Iinter) ≥ γ * ch.sigmaCSq)
    (m : Fin J) (k : Fin K) {e : EuclideanSpace ℂ (Fin Ntx)} (he : e ∈ cbfCsiBall Ntx δ) :
    γ ≤ cbfSinr ch bf m k e := by
  obtain ⟨hIn, hIc⟩ :=
    cbf_interf_le_of_decoupled ch bf (fun _ ↦ Iintra) hδ hIinter hIntra hInter m k he
  rw [cbfSinr_def]
  exact sinr_le_of_quad_bounds hσ
    (add_nonneg (cbfIntraInterf_nonneg ch bf m k e) (cbfInterInterf_nonneg ch bf m k e))
    hγ (add_le_add hIn hIc)
    ((worstCaseQuad_min_isGreatest (ch.h m m k) (bf.w m k) hδ).1 e
      ((cbfCsiBall_def Ntx δ).symm ▸ he)) (hSig m k)

/-- Bridge from decoupled rank-one `(P1.A)` feasibility across all BSs `m : Fin J` to joint
`(P1)` feasibility when CSI uncertainty is zero (`δ = 0`). -/
theorem cbfP1A_rankOne_implies_P1_of_zero_err {J K Nrx Ntx L : ℕ} (ch : CbfChannel J K Ntx)
    (σRSq : ℝ) (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (P_leak P_t : ℝ) (Iintra : Fin J → ℝ) (Iinter : ℝ)
    (bf : CbfBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (γ : ℝ)
    (hσ : 0 < ch.sigmaCSq) (hγ : 0 ≤ γ) (hIinter : 0 ≤ Iinter)
    (hfeas : ∀ m : Fin J, CbfP1ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m
      (cbfUserCov bf) 0 P_leak P_t (Iintra m) Iinter (bf.w m) (t m) γ) :
    CbfP1Feasible J K Nrx Ntx L ch σRSq α a adot v vdot 0 P_leak P_t bf t γ := by
  have hR_eq : ∀ m : Fin J,
      (∑ k : Fin K, vecMulVec (bf.w m k).ofLp (star (bf.w m k).ofLp)) = cbfTxCov bf m :=
    fun _ ↦ rfl
  have hWother_eq : (fun n : Fin J ↦ ∑ k : Fin K, cbfUserCov bf n k) = fun n ↦ cbfTxCov bf n :=
    rfl
  refine ⟨fun m l ↦ ?_, fun m n ↦ ?_, fun m k e he ↦ ?_, fun m ↦ ?_⟩
  · have h := (hfeas m).1 l
    dsimp only at h
    rwa [hR_eq, hWother_eq] at h
  · have h := (hfeas m).2.1 n
    dsimp only at h
    rwa [hR_eq] at h
  · obtain ⟨hIn, hIc⟩ := cbf_interf_le_of_decoupled ch bf Iintra le_rfl hIinter
      (fun m' k' ↦ (hfeas m').2.2.2.1 k')
      (fun n' m' hmn' k' ↦ (hfeas n').2.2.2.2.1 m' hmn' k') m k he
    obtain rfl : e = 0 := norm_le_zero_iff.mp
      ((mem_csiBall_iff_norm_le le_rfl).mp ((cbfCsiBall_def Ntx 0).symm ▸ he))
    rw [cbfSinr_def, add_zero]
    exact sinr_le_of_quad_bounds hσ
      (add_nonneg (cbfIntraInterf_nonneg ch bf m k 0) (cbfInterInterf_nonneg ch bf m k 0))
      hγ (add_le_add hIn hIc) le_rfl ((hfeas m).2.2.2.2.2 k)
  · simpa only [cbfUserCov_def, re_trace_rankOne_eq_normSq] using (hfeas m).2.2.1

/-- Bridge from repaired decoupled rank-one `(P1.A)` feasibility across all BSs `m : Fin J` to
joint `(P1)` feasibility for arbitrary spherical CSI uncertainty `0 ≤ δ`. -/
theorem cbfP1A_repaired_rankOne_implies_P1 {J K Nrx Ntx L : ℕ} (ch : CbfChannel J K Ntx)
    (σRSq : ℝ) (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (δ P_leak P_t : ℝ) (Iintra : Fin J → ℝ)
    (Iinter : ℝ) (bf : CbfBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (γ : ℝ)
    (hδ : 0 ≤ δ) (hσ : 0 < ch.sigmaCSq) (hγ : 0 ≤ γ) (hIinter : 0 ≤ Iinter)
    (hfeas : ∀ m : Fin J, CbfP1ARepairedRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m
      (cbfUserCov bf) δ P_leak P_t (Iintra m) Iinter (bf.w m) (t m) γ) :
    CbfP1Feasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_leak P_t bf t γ := by
  have hR_eq : ∀ m : Fin J,
      (∑ k : Fin K, vecMulVec (bf.w m k).ofLp (star (bf.w m k).ofLp)) = cbfTxCov bf m :=
    fun _ ↦ rfl
  have hWother_eq : (fun n : Fin J ↦ ∑ k : Fin K, cbfUserCov bf n k) = fun n ↦ cbfTxCov bf n :=
    rfl
  refine ⟨fun m l ↦ ?_, fun m n ↦ ?_, fun m k e he ↦ ?_, fun m ↦ ?_⟩
  · have h := (hfeas m).1 l
    dsimp only at h
    rwa [hR_eq, hWother_eq] at h
  · have h := (hfeas m).2.1 n
    dsimp only at h
    rwa [hR_eq] at h
  · obtain ⟨hIn, hIc⟩ := cbf_interf_le_of_decoupled ch bf Iintra hδ hIinter
      (fun m' k' ↦ (hfeas m').2.2.2.1 k')
      (fun n' m' hmn' k' ↦ (hfeas n').2.2.2.2.1 m' hmn' k') m k he
    rw [cbfSinr_def]
    exact sinr_le_of_quad_bounds hσ
      (add_nonneg (cbfIntraInterf_nonneg ch bf m k e) (cbfInterInterf_nonneg ch bf m k e))
      hγ (add_le_add hIn hIc)
      ((worstCaseQuad_min_isGreatest (ch.h m m k) (bf.w m k) hδ).1 e
        ((cbfCsiBall_def Ntx δ).symm ▸ he)) ((hfeas m).2.2.2.2.2 k)
  · simpa only [cbfUserCov_def, re_trace_rankOne_eq_normSq] using (hfeas m).2.2.1

/-- Embedding of rank-one CBF-BLP `(P1.A)` feasible points into the SDR feasible set
`CbfP1ASdrFeasible` with equal objective value. -/
theorem cbfBlp_rankOne_imp_sdr {J K Nrx Ntx L : ℕ} (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (m : Fin J)
    (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (δ P_leak P_t Iintra Iinter : ℝ)
    {w : Fin K → EuclideanSpace ℂ (Fin Ntx)} {t : Fin 3 → ℝ} {γ : ℝ}
    (hfeas : CbfP1ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_leak P_t Iintra Iinter w t γ) :
    let W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ :=
      fun k ↦ vecMulVec (w k).ofLp (star (w k).ofLp)
    CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_leak P_t Iintra Iinter W t γ := by
  intro W; rcases hfeas with ⟨hSchur, hLeak, hPow, hIntra, hInter, hSig⟩
  refine ⟨fun k ↦ Matrix.posSemidef_vecMulVec_self_star _, hSchur, hLeak, ?_, ?_, ?_, ?_⟩
  · simpa only [W, re_trace_rankOne_eq_normSq] using hPow
  · intro k; simpa only [cbfWorstCaseIntraInterf_def, W, worstCaseQuadSdr_rankOne] using hIntra k
  · intro n hnm k
    simpa only [cbfWorstCaseInterInterf_def, W, worstCaseQuadSdr_rankOne] using hInter n hnm k
  · intro k; simpa only [W, channelOuter_def, ← normSq_vecTransposeMul_eq_trace] using hSig k

/-- Semidefinite relaxation upper-bound property for CBF `(P1.A)`: every rank-one beamformer
solution `w` induces a feasible SDR covariance tuple `W_k = w_k w_kᴴ` with identical objective
value. -/
theorem cbfBlp_sdr_upper_bound {J K Nrx Ntx L : ℕ} (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (m : Fin J)
    (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (δ P_leak P_t Iintra Iinter : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin Ntx)) (t : Fin 3 → ℝ) (γ : ℝ)
    (hfeas : CbfP1ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_leak P_t Iintra Iinter w t γ) :
    let W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ :=
      fun k ↦ vecMulVec (w k).ofLp (star (w k).ofLp)
    CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_leak P_t Iintra Iinter W t γ :=
  cbfBlp_rankOne_imp_sdr ch σRSq α a adot v vdot m Wother δ P_leak P_t Iintra Iinter hfeas

/-- Semidefinite relaxation upper-bound property for CBF `(P1.B)`. -/
theorem cbfP1B_sdr_upper_bound {J K Nrx Ntx L : ℕ} (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (m : Fin J)
    (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ P_t IinterStar : ℝ) (tStar : Fin 3 → ℝ) (γStar : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin Ntx)) (P_leak Iintra Iinter_m : ℝ)
    (hfeas : CbfP1BRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_t IinterStar tStar γStar w P_leak Iintra Iinter_m) :
    let W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ :=
      fun k ↦ vecMulVec (w k).ofLp (star (w k).ofLp)
    CbfP1BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_t IinterStar tStar γStar W P_leak Iintra Iinter_m := by
  intro W; rcases hfeas with ⟨hSchur, hSig, hInter, hle, hLeak, hPow, hIntra⟩
  refine ⟨fun k ↦ Matrix.posSemidef_vecMulVec_self_star _, hSchur, ?_, ?_, hle, hLeak, ?_, ?_⟩
  · intro k; simpa only [W, channelOuter_def, ← normSq_vecTransposeMul_eq_trace] using hSig k
  · intro n hnm k
    simpa only [cbfWorstCaseInterInterf_def, W, worstCaseQuadSdr_rankOne] using hInter n hnm k
  · simpa only [W, re_trace_rankOne_eq_normSq] using hPow
  · intro k; simpa only [cbfWorstCaseIntraInterf_def, W, worstCaseQuadSdr_rankOne] using hIntra k

private lemma convex_comb_le {x₁ x₂ c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : x₁ ≤ c) (h2 : x₂ ≤ c) : a * x₁ + b * x₂ ≤ c := by
  calc a * x₁ + b * x₂ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = c := by rw [← add_mul, hab, one_mul]

private lemma sum_worstCaseQuadSdr_convex_comb {ι : Type*} {n : ℕ} (s : Finset ι)
    (h : EuclideanSpace ℂ (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (W₁ W₂ : ι → Matrix (Fin n) (Fin n) ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∑ l ∈ s, worstCaseQuadSdr h r (a • W₁ l + b • W₂ l) ≤
      a * (∑ l ∈ s, worstCaseQuadSdr h r (W₁ l)) +
        b * (∑ l ∈ s, worstCaseQuadSdr h r (W₂ l)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ ↦
    (convexOn_worstCaseQuadSdr h hr).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Convexity of the `(P1.A)` SDR feasible set in `(W, t, γ)` for fixed interfering covariances
`Wother` and interference budgets `(P_leak, Iintra, Iinter)` when `0 ≤ δ`. -/
theorem cbfBlp_sdr_feasible_convex {J K Nrx Ntx L : ℕ} (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (m : Fin J)
    (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (P_leak P_t Iintra Iinter : ℝ) :
    Convex ℝ
      {x : (Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) × (Fin 3 → ℝ) × ℝ |
        CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
          δ P_leak P_t Iintra Iinter x.1 x.2.1 x.2.2} := by
  rintro ⟨W₁, t₁, γ₁⟩ h1 ⟨W₂, t₂, γ₂⟩ h2 a' b' ha hb hab
  rcases h1 with ⟨hPsd1, hSchur1, hLeak1, hPow1, hIntra1, hInter1, hSig1⟩
  rcases h2 with ⟨hPsd2, hSchur2, hLeak2, hPow2, hIntra2, hInter2, hSig2⟩
  change CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
    δ P_leak P_t Iintra Iinter (a' • W₁ + b' • W₂) (a' • t₁ + b' • t₂) (a' * γ₁ + b' * γ₂)
  have hsumW : ∑ k : Fin K, (a' • W₁ + b' • W₂) k =
      a' • (∑ k : Fin K, W₁ k) + b' • (∑ k : Fin K, W₂ k) := by
    simp [Finset.smul_sum, Finset.sum_add_distrib]
  refine ⟨fun k ↦ (hPsd1 k).smul ha |>.add ((hPsd2 k).smul hb), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; rw [cbfCellFim_def]
    rw [hsumW, cbfFimOfCov_add, cbfFimOfCov_smul, cbfFimOfCov_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [schurLmi4_convex_comb _ _ l (t₁ l) (t₂ l) a' b' hab]
    exact (hSchur1 l).smul ha |>.add ((hSchur2 l).smul hb)
  · intro n; rw [hsumW, cbfInterCellLeakage_add, cbfInterCellLeakage_smul, cbfInterCellLeakage_smul]
    exact convex_comb_le ha hb hab (hLeak1 n) (hLeak2 n)
  · have htr : ∑ k : Fin K, Complex.re (((a' • W₁ + b' • W₂) k).trace) =
        a' * (∑ k : Fin K, Complex.re ((W₁ k).trace)) +
          b' * (∑ k : Fin K, Complex.re ((W₂ k).trace)) := by
      simp [Matrix.trace_add, Matrix.trace_smul, Complex.real_smul, Finset.mul_sum,
        Finset.sum_add_distrib]
    rw [htr]; exact convex_comb_le ha hb hab hPow1 hPow2
  · intro k
    have hquad := sum_worstCaseQuadSdr_convex_comb (Finset.univ.erase k) (ch.h m m k) hδ
      W₁ W₂ ha hb hab
    simp only [cbfWorstCaseIntraInterf_def, Pi.add_apply, Pi.smul_apply]
    exact hquad.trans (convex_comb_le ha hb hab (hIntra1 k) (hIntra2 k))
  · intro n hnm k
    have hquad := sum_worstCaseQuadSdr_convex_comb Finset.univ (ch.h m n k) hδ W₁ W₂ ha hb hab
    simp only [cbfWorstCaseInterInterf_def, Pi.add_apply, Pi.smul_apply]
    exact hquad.trans (convex_comb_le ha hb hab (hInter1 n hnm k) (hInter2 n hnm k))
  · intro k
    change (a' * γ₁ + b' * γ₂) * ch.sigmaCSq ≤
      Complex.re ((channelOuter (ch.h m m k) * (a' • W₁ + b' • W₂) k).trace) -
        (a' * γ₁ + b' * γ₂) * (Iintra + Iinter)
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, re_trace_mul_convex_comb]
    nlinarith [hSig1 k, hSig2 k]

/-- Concavity (affinity) of the CBF-BLP objective `cbfBlpObjective` on any convex domain. -/
theorem cbfBlp_obj_concave {K Ntx : ℕ} (ρ nfR nfC : ℝ)
    {s : Set ((Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) × (Fin 3 → ℝ) × ℝ)} (hs : Convex ℝ s) :
    ConcaveOn ℝ s
      (fun x : (Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) × (Fin 3 → ℝ) × ℝ ↦
        cbfBlpObjective ρ nfR nfC (x.2.1 0) x.2.2) := by
  refine ⟨hs, fun ⟨W₁, t₁, γ₁⟩ _ ⟨W₂, t₂, γ₂⟩ _ a b _ _ _ ↦ ?_⟩
  change a * cbfBlpObjective ρ nfR nfC (t₁ 0) γ₁ + b * cbfBlpObjective ρ nfR nfC (t₂ 0) γ₂ ≤
    cbfBlpObjective ρ nfR nfC (a * t₁ 0 + b * t₂ 0) (a * γ₁ + b * γ₂)
  simp only [cbfBlpObjective_def]; linarith

/-- Convexity of the `(P1.B)` SDR feasible set in `(W, P_leak, Iintra, Iinter_m)` for fixed
interfering covariances `Wother`, inter-cell bound `IinterStar`, and thresholds `(tStar, γStar)`
when `0 ≤ δ`. -/
theorem cbfP1B_sdr_feasible_convex {J K Nrx Ntx L : ℕ} (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (m : Fin J)
    (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (P_t IinterStar : ℝ) (tStar : Fin 3 → ℝ) (γStar : ℝ) :
    Convex ℝ
      {x : (Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) × ℝ × ℝ × ℝ |
        CbfP1BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
          δ P_t IinterStar tStar γStar x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  rintro ⟨W₁, pl₁, ia₁, ie₁⟩ h1 ⟨W₂, pl₂, ia₂, ie₂⟩ h2 a' b' ha hb hab
  rcases h1 with ⟨hPsd1, hSchur1, hSig1, hInter1, hle1, hLeak1, hPow1, hIntra1⟩
  rcases h2 with ⟨hPsd2, hSchur2, hSig2, hInter2, hle2, hLeak2, hPow2, hIntra2⟩
  change CbfP1BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
    δ P_t IinterStar tStar γStar (a' • W₁ + b' • W₂) (a' * pl₁ + b' * pl₂)
    (a' * ia₁ + b' * ia₂) (a' * ie₁ + b' * ie₂)
  have hsumW : ∑ k : Fin K, (a' • W₁ + b' • W₂) k =
      a' • (∑ k : Fin K, W₁ k) + b' • (∑ k : Fin K, W₂ k) := by
    simp [Finset.smul_sum, Finset.sum_add_distrib]
  refine ⟨fun k ↦ (hPsd1 k).smul ha |>.add ((hPsd2 k).smul hb), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; rw [cbfCellFim_def]
    rw [hsumW, cbfFimOfCov_add, cbfFimOfCov_smul, cbfFimOfCov_smul]
    have ht : a' * tStar l + b' * tStar l = tStar l := by rw [← add_mul, hab, one_mul]
    rw [← ht, schurLmi4_convex_comb _ _ l (tStar l) (tStar l) a' b' hab]
    exact (hSchur1 l).smul ha |>.add ((hSchur2 l).smul hb)
  · intro k
    have hs1 := mul_le_mul_of_nonneg_left (hSig1 k) ha
    have hs2 := mul_le_mul_of_nonneg_left (hSig2 k) hb
    dsimp only at hs1 hs2
    change γStar * ch.sigmaCSq ≤
      Complex.re ((channelOuter (ch.h m m k) * (a' • W₁ + b' • W₂) k).trace) -
        γStar * (a' * ia₁ + b' * ia₂ + IinterStar)
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, re_trace_mul_convex_comb]
    calc γStar * ch.sigmaCSq
        = a' * (γStar * ch.sigmaCSq) + b' * (γStar * ch.sigmaCSq) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a' * ((channelOuter (ch.h m m k) * W₁ k).trace.re - γStar * (ia₁ + IinterStar)) +
            b' * ((channelOuter (ch.h m m k) * W₂ k).trace.re - γStar * (ia₂ + IinterStar)) :=
          add_le_add hs1 hs2
      _ = a' * (channelOuter (ch.h m m k) * W₁ k).trace.re +
            b' * (channelOuter (ch.h m m k) * W₂ k).trace.re -
            γStar * (a' * ia₁ + b' * ia₂ + (a' + b') * IinterStar) := by ring
      _ = a' * (channelOuter (ch.h m m k) * W₁ k).trace.re +
            b' * (channelOuter (ch.h m m k) * W₂ k).trace.re -
            γStar * (a' * ia₁ + b' * ia₂ + IinterStar) := by rw [hab, one_mul]
  · intro n hnm k
    have hquad := sum_worstCaseQuadSdr_convex_comb Finset.univ (ch.h m n k) hδ W₁ W₂ ha hb hab
    simp only [cbfWorstCaseInterInterf_def, Pi.add_apply, Pi.smul_apply]
    have hle : a' * (∑ l : Fin K, worstCaseQuadSdr (ch.h m n k) δ (W₁ l)) +
        b' * (∑ l : Fin K, worstCaseQuadSdr (ch.h m n k) δ (W₂ l)) ≤
        a' * (ie₁ / ((J : ℝ) - 1)) + b' * (ie₂ / ((J : ℝ) - 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hInter1 n hnm k) ha)
        (mul_le_mul_of_nonneg_left (hInter2 n hnm k) hb)
    exact hquad.trans (hle.trans_eq (by ring))
  · exact convex_comb_le ha hb hab hle1 hle2
  · intro n; rw [hsumW, cbfInterCellLeakage_add, cbfInterCellLeakage_smul, cbfInterCellLeakage_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hLeak1 n) ha)
      (mul_le_mul_of_nonneg_left (hLeak2 n) hb)
  · have htr : ∑ k : Fin K, Complex.re (((a' • W₁ + b' • W₂) k).trace) =
        a' * (∑ k : Fin K, Complex.re ((W₁ k).trace)) +
          b' * (∑ k : Fin K, Complex.re ((W₂ k).trace)) := by
      simp [Matrix.trace_add, Matrix.trace_smul, Complex.real_smul, Finset.mul_sum,
        Finset.sum_add_distrib]
    rw [htr]; exact convex_comb_le ha hb hab hPow1 hPow2
  · intro k
    have hquad := sum_worstCaseQuadSdr_convex_comb (Finset.univ.erase k) (ch.h m m k) hδ
      W₁ W₂ ha hb hab
    simp only [cbfWorstCaseIntraInterf_def, Pi.add_apply, Pi.smul_apply]
    exact hquad.trans (add_le_add (mul_le_mul_of_nonneg_left (hIntra1 k) ha)
      (mul_le_mul_of_nonneg_left (hIntra2 k) hb))

/-- Convexity (affinity) of the `(P1.B)` objective `cbfP1BObjective` on any convex domain. -/
theorem convexOn_cbfP1BObjective (P_leak_max Iintra_max Iinter_max : ℝ) (J : ℕ)
    {s : Set (ℝ × ℝ × ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x : ℝ × ℝ × ℝ ↦
      cbfP1BObjective x.1 x.2.1 x.2.2 P_leak_max Iintra_max Iinter_max J) := by
  refine ⟨hs, fun ⟨p₁, ia₁, ie₁⟩ _ ⟨p₂, ia₂, ie₂⟩ _ a b _ _ _ ↦ ?_⟩
  change cbfP1BObjective (a * p₁ + b * p₂) (a * ia₁ + b * ia₂) (a * ie₁ + b * ie₂)
      P_leak_max Iintra_max Iinter_max J ≤
    a * cbfP1BObjective p₁ ia₁ ie₁ P_leak_max Iintra_max Iinter_max J +
      b * cbfP1BObjective p₂ ia₂ ie₂ P_leak_max Iintra_max Iinter_max J
  simp only [cbfP1BObjective_def]
  exact le_of_eq (by ring)

end CbfBlpFormulations

/-! ### 3. CoMP-BLP Formulations `(P2)`, `(P2.A)`, and `(P2.B)` -/

section CompBlpFormulations

/-- Worst-case CoMP multi-user interference upper bound at virtual user `k` using the repaired
outer product `Q_k = h_k* h_kᵀ` and spherical CSI radius `√J * δ` (Eqs. (40), (42)). -/
noncomputable def compWorstCaseInterf {J K Ntx : ℕ}
    (h : Fin (J * K) → EuclideanSpace ℂ (Fin (J * Ntx))) (δ : ℝ)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (k : Fin (J * K)) : ℝ :=
  ∑ l ∈ Finset.univ.erase k, worstCaseQuadSdr (h k) (Real.sqrt J * δ) (W l)

theorem compWorstCaseInterf_def {J K Ntx : ℕ}
    (h : Fin (J * K) → EuclideanSpace ℂ (Fin (J * Ntx))) (δ : ℝ)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (k : Fin (J * K)) :
    compWorstCaseInterf h δ W k =
      ∑ l ∈ Finset.univ.erase k, worstCaseQuadSdr (h k) (Real.sqrt J * δ) (W l) := rfl

/-- Per-BS transmit power at BS `m` in CoMP mode, summing `Re(tr(D_m W_k D_mᴴ))` across all
`k : Fin (J * K)` virtual users (repaired Eqs. (38d), (43a)). -/
noncomputable def compPerBsPower (J K Ntx : ℕ) (m : Fin J)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) : ℝ :=
  ∑ k : Fin (J * K), Complex.re ((blockSelect J Ntx m * W k * (blockSelect J Ntx m)ᴴ).trace)

theorem compPerBsPower_def (J K Ntx : ℕ) (m : Fin J)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) :
    compPerBsPower J K Ntx m W = ∑ k : Fin (J * K),
      Complex.re ((blockSelect J Ntx m * W k * (blockSelect J Ntx m)ᴴ).trace) := rfl

theorem compPerBsPower_add (J K Ntx : ℕ) (m : Fin J)
    (W₁ W₂ : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) :
    compPerBsPower J K Ntx m (W₁ + W₂) =
      compPerBsPower J K Ntx m W₁ + compPerBsPower J K Ntx m W₂ := by
  simp only [compPerBsPower_def, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib]

theorem compPerBsPower_smul (J K Ntx : ℕ) (m : Fin J) (c : ℝ)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) :
    compPerBsPower J K Ntx m (c • W) = c * compPerBsPower J K Ntx m W := by
  simp only [compPerBsPower_def, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, Finset.mul_sum]

/-- Weighted CoMP-BLP multi-objective combining worst-cell CRB minimization (`f`) and
minimum SINR maximization (`γ`) (Eqs. (38), (43)). -/
noncomputable def compBlpObjective (ρ nfR nfC f γ : ℝ) : ℝ := (-f * ρ) / nfR + ((1 - ρ) * γ) / nfC

theorem compBlpObjective_def (ρ nfR nfC f γ : ℝ) :
    compBlpObjective ρ nfR nfC f γ = (-f * ρ) / nfR + ((1 - ρ) * γ) / nfC := rfl

/-- Cell-level `3 × 3` CoMP Fisher Information Matrix for target `m` given joint covariance `R`. -/
noncomputable def compCellFim (J Nrx Ntx L : ℕ) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (m : Fin J) : Matrix (Fin 3) (Fin 3) ℝ :=
  compFimOfCov L m (compNoiseCov Nrx σRSq)⁻¹
    (fun n ↦ α n m) (a m) (adot m) (fun n ↦ v n m) (vdot m) R

theorem compCellFim_def (J Nrx Ntx L : ℕ) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (m : Fin J) :
    compCellFim J Nrx Ntx L σRSq α a adot v vdot R m =
      compFimOfCov L m (compNoiseCov Nrx σRSq)⁻¹
        (fun n ↦ α n m) (a m) (adot m) (fun n ↦ v n m) (vdot m) R := rfl

/-- Feasibility predicate for the multi-cell CoMP-BLP problem `(P2)` (Eqs. (38a)–(38d)). -/
def CompP2Feasible (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ P_t : ℝ) (bf : CompBeamformer J K Ntx)
    (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) : Prop :=
  (∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot (compTxCov bf) m) l
    (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ f) ∧
  (∀ k, ∀ e ∈ compCsiBall J Ntx δ, γ ≤ compSinr ch bf k e) ∧
  (∀ m, compPerBsPower J K Ntx m (compUserCov bf) ≤ P_t)

/-- Feasibility predicate for the CoMP SDR subproblem `(P2.A)` with fixed interference budget
`Icomp` (Eqs. (40)–(43c)). -/
def CompP2ASdrFeasible (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ P_t Icomp : ℝ)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) : Prop :=
  (∀ k, (W k).PosSemidef) ∧ (∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot
    (∑ k, W k) m) l (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ f) ∧
  (∀ k, Complex.re ((channelOuter (ch.h k) * W k).trace) - γ * Icomp ≥ γ * ch.sigmaCSq) ∧
  (∀ k, compWorstCaseInterf ch.h δ W k ≤ Icomp) ∧ (∀ m, compPerBsPower J K Ntx m W ≤ P_t)

/-- Rank-one beamformer feasibility predicate for CoMP `(P2.A)` prior to SDR lifting. -/
def CompP2ARankOneFeasible (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ P_t Icomp : ℝ) (bf : CompBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) : Prop :=
  (∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot (compTxCov bf) m) l
    (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ f) ∧
  (∀ k, ‖vecTransposeMul (ch.h k) (bf.w k)‖ ^ 2 - γ * Icomp ≥ γ * ch.sigmaCSq) ∧
  (∀ k, ∑ l ∈ Finset.univ.erase k,
    (‖vecTransposeMul (ch.h k) (bf.w l)‖ + (Real.sqrt J * δ) * ‖bf.w l‖) ^ 2 ≤ Icomp) ∧
  (∀ m, compPerBsPower J K Ntx m (compUserCov bf) ≤ P_t)

/-- Repaired rank-one beamformer feasibility predicate for CoMP `(P2.A)` using the exact
cluster spherical CSI desired-signal lower bound `(max 0 (‖h_kᵀ w_k‖ - √J δ ‖w_k‖))²`. -/
def CompP2ARepairedRankOneFeasible (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ P_t Icomp : ℝ) (bf : CompBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) :
    Prop :=
  (∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot (compTxCov bf) m) l
    (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ f) ∧
  (∀ k, (max 0 (‖vecTransposeMul (ch.h k) (bf.w k)‖ - (Real.sqrt J * δ) * ‖bf.w k‖)) ^ 2 -
    γ * Icomp ≥ γ * ch.sigmaCSq) ∧
  (∀ k, ∑ l ∈ Finset.univ.erase k,
    (‖vecTransposeMul (ch.h k) (bf.w l)‖ + (Real.sqrt J * δ) * ‖bf.w l‖) ^ 2 ≤ Icomp) ∧
  (∀ m, compPerBsPower J K Ntx m (compUserCov bf) ≤ P_t)

/-- Feasibility predicate for the CoMP SDR interference-minimization subproblem `(P2.B)`
for fixed thresholds `(fStar, γStar)` (Eqs. (44a)–(44d)). -/
def CompP2BSdrFeasible (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ P_t fStar γStar : ℝ)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t : Fin J → Fin 3 → ℝ) (Icomp : ℝ) : Prop :=
  (∀ k, (W k).PosSemidef) ∧ (∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot
    (∑ k, W k) m) l (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ fStar) ∧
  (∀ k, Complex.re ((channelOuter (ch.h k) * W k).trace) - γStar * Icomp ≥ γStar * ch.sigmaCSq) ∧
  (∀ k, compWorstCaseInterf ch.h δ W k ≤ Icomp) ∧ (∀ m, compPerBsPower J K Ntx m W ≤ P_t)

theorem CompP2Feasible_def (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ P_t : ℝ) (bf : CompBeamformer J K Ntx)
    (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) :
    CompP2Feasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t bf t f γ =
      ((∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot (compTxCov bf) m) l
          (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ f) ∧
        (∀ k, ∀ e ∈ compCsiBall J Ntx δ, γ ≤ compSinr ch bf k e) ∧
        (∀ m, compPerBsPower J K Ntx m (compUserCov bf) ≤ P_t)) := rfl

theorem CompP2ASdrFeasible_def (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ P_t Icomp : ℝ)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) :
    CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp W t f γ =
      ((∀ k, (W k).PosSemidef) ∧ (∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot
          (∑ k, W k) m) l (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ f) ∧
        (∀ k, Complex.re ((channelOuter (ch.h k) * W k).trace) - γ * Icomp ≥ γ * ch.sigmaCSq) ∧
        (∀ k, compWorstCaseInterf ch.h δ W k ≤ Icomp) ∧
        (∀ m, compPerBsPower J K Ntx m W ≤ P_t)) := rfl

theorem CompP2ARankOneFeasible_def (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ P_t Icomp : ℝ) (bf : CompBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) :
    CompP2ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp bf t f γ =
      ((∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot (compTxCov bf) m) l
          (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ f) ∧
        (∀ k, ‖vecTransposeMul (ch.h k) (bf.w k)‖ ^ 2 - γ * Icomp ≥ γ * ch.sigmaCSq) ∧
        (∀ k, ∑ l ∈ Finset.univ.erase k,
          (‖vecTransposeMul (ch.h k) (bf.w l)‖ + (Real.sqrt J * δ) * ‖bf.w l‖) ^ 2 ≤ Icomp) ∧
        (∀ m, compPerBsPower J K Ntx m (compUserCov bf) ≤ P_t)) := rfl

theorem CompP2ARepairedRankOneFeasible_def (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx)
    (σRSq : ℝ) (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ P_t Icomp : ℝ) (bf : CompBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) :
    CompP2ARepairedRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp bf t f γ =
      ((∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot (compTxCov bf) m) l
          (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ f) ∧
        (∀ k, (max 0 (‖vecTransposeMul (ch.h k) (bf.w k)‖ -
          (Real.sqrt J * δ) * ‖bf.w k‖)) ^ 2 - γ * Icomp ≥ γ * ch.sigmaCSq) ∧
        (∀ k, ∑ l ∈ Finset.univ.erase k,
          (‖vecTransposeMul (ch.h k) (bf.w l)‖ + (Real.sqrt J * δ) * ‖bf.w l‖) ^ 2 ≤ Icomp) ∧
        (∀ m, compPerBsPower J K Ntx m (compUserCov bf) ≤ P_t)) := rfl

theorem compP2ARepairedRankOneFeasible_zero_err_iff {J K Nrx Ntx L : ℕ}
    (ch : CompChannel J K Ntx) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (P_t Icomp : ℝ) (bf : CompBeamformer J K Ntx)
    (t : Fin J → Fin 3 → ℝ) (f γ : ℝ) :
    CompP2ARepairedRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot 0 P_t Icomp bf t f γ ↔
      CompP2ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot 0 P_t Icomp bf t f γ := by
  have hmax (k : Fin (J * K)) :
      max 0 (‖vecTransposeMul (ch.h k) (bf.w k)‖ - (Real.sqrt J * 0) * ‖bf.w k‖) =
        ‖vecTransposeMul (ch.h k) (bf.w k)‖ := by
    rw [mul_zero, zero_mul, sub_zero, max_eq_right (norm_nonneg _)]
  simp only [CompP2ARepairedRankOneFeasible_def, CompP2ARankOneFeasible_def, hmax]

theorem CompP2BSdrFeasible_def (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ P_t fStar γStar : ℝ)
    (W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t : Fin J → Fin 3 → ℝ) (Icomp : ℝ) :
    CompP2BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t fStar γStar W t Icomp =
      ((∀ k, (W k).PosSemidef) ∧ (∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot
          (∑ k, W k) m) l (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ fStar) ∧
        (∀ k, Complex.re ((channelOuter (ch.h k) * W k).trace) - γStar * Icomp ≥
          γStar * ch.sigmaCSq) ∧
        (∀ k, compWorstCaseInterf ch.h δ W k ≤ Icomp) ∧
        (∀ m, compPerBsPower J K Ntx m W ≤ P_t)) := rfl

/-- Decoupled CoMP interference and signal constraints imply `γ ≤ compSinr ch bf k e`
for all `e ∈ compCsiBall J Ntx δ` when `δ = 0`. -/
theorem compDecoupled_implies_worstCaseSinr {J K Ntx : ℕ} (ch : CompChannel J K Ntx)
    (bf : CompBeamformer J K Ntx) {δ γ Icomp : ℝ}
    (hσ : 0 < ch.sigmaCSq) (hγ : 0 ≤ γ) (hδ : δ = 0)
    (hInterf : ∀ k : Fin (J * K), ∑ l ∈ Finset.univ.erase k,
      (‖vecTransposeMul (ch.h k) (bf.w l)‖ + (Real.sqrt J * δ) * ‖bf.w l‖) ^ 2 ≤ Icomp)
    (hSig : ∀ k : Fin (J * K),
      ‖vecTransposeMul (ch.h k) (bf.w k)‖ ^ 2 - γ * Icomp ≥ γ * ch.sigmaCSq)
    (k : Fin (J * K)) {e : EuclideanSpace ℂ (Fin (J * Ntx))} (he : e ∈ compCsiBall J Ntx δ) :
    γ ≤ compSinr ch bf k e := by
  subst hδ
  obtain rfl : e = 0 :=
    norm_le_zero_iff.mp (by simpa using (mem_compCsiBall_iff_norm_le le_rfl).mp he)
  rw [compSinr_def, add_zero]
  exact sinr_le_of_quad_bounds hσ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hγ
    (by simpa using hInterf k) le_rfl (hSig k)

/-- Repaired decoupled CoMP SINR sufficiency for arbitrary `0 ≤ δ`: using the exact worst-case
desired-signal lower bound `(max 0 (‖h_kᵀ w_k‖ - √J δ ‖w_k‖))²` guarantees
`γ ≤ compSinr ch bf k e` across `compCsiBall J Ntx δ`. -/
theorem compDecoupled_repaired_implies_worstCaseSinr {J K Ntx : ℕ} (ch : CompChannel J K Ntx)
    (bf : CompBeamformer J K Ntx) {δ γ Icomp : ℝ}
    (hσ : 0 < ch.sigmaCSq) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hInterf : ∀ k : Fin (J * K), ∑ l ∈ Finset.univ.erase k,
      (‖vecTransposeMul (ch.h k) (bf.w l)‖ + (Real.sqrt J * δ) * ‖bf.w l‖) ^ 2 ≤ Icomp)
    (hSig : ∀ k : Fin (J * K),
      (max 0 (‖vecTransposeMul (ch.h k) (bf.w k)‖ - (Real.sqrt J * δ) * ‖bf.w k‖)) ^ 2 -
        γ * Icomp ≥ γ * ch.sigmaCSq)
    (k : Fin (J * K)) {e : EuclideanSpace ℂ (Fin (J * Ntx))} (he : e ∈ compCsiBall J Ntx δ) :
    γ ≤ compSinr ch bf k e := by
  have hr : 0 ≤ Real.sqrt J * δ := mul_nonneg (Real.sqrt_nonneg J) hδ
  have he_ball : e ∈ csiBall (J * Ntx) (Real.sqrt J * δ) :=
    (mem_csiBall_iff_norm_le hr).mpr ((mem_compCsiBall_iff_norm_le hδ).mp he)
  have hsum_le := (Finset.sum_le_sum fun l _ ↦
    (worstCaseQuad_le (ch.h k) (bf.w l) hr he_ball).1).trans (hInterf k)
  rw [compSinr_def]
  exact sinr_le_of_quad_bounds hσ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hγ hsum_le
    ((worstCaseQuad_min_isGreatest (ch.h k) (bf.w k) hr).1 e he_ball) (hSig k)

/-- Semidefinite relaxation upper-bound property for CoMP `(P2.A)`: every rank-one beamformer
`bf` maps to `compUserCov bf` in `CompP2ASdrFeasible` with equal objective value. -/
theorem compBlp_sdr_upper_bound {J K Nrx Ntx L : ℕ} (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ P_t Icomp : ℝ) (bf : CompBeamformer J K Ntx)
    (t : Fin J → Fin 3 → ℝ) (f γ : ℝ)
    (hfeas : CompP2ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp bf t f γ) :
    CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot
      δ P_t Icomp (compUserCov bf) t f γ := by
  rcases hfeas with ⟨hSchur, hCrbs, hSig, hInterf, hPow⟩
  refine ⟨fun k ↦ compUserCov_posSemidef bf k, ?_, hCrbs, ?_, ?_, hPow⟩
  · simpa only [compTxCov_def] using hSchur
  · intro k; simpa only [compUserCov_def, channelOuter_def, ← normSq_vecTransposeMul_eq_trace]
      using hSig k
  · intro k; simpa only [compWorstCaseInterf_def, compUserCov_def, worstCaseQuadSdr_rankOne]
      using hInterf k

/-- Convexity of the CoMP `(P2.A)` SDR feasible set in `(W, t, f, γ)` for fixed interference
budget `Icomp` when `0 ≤ δ`. -/
theorem compBlp_sdr_feasible_convex {J K Nrx Ntx L : ℕ} (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (P_t Icomp : ℝ) :
    Convex ℝ {x : (Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) ×
        (Fin J → Fin 3 → ℝ) × ℝ × ℝ | CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot
        δ P_t Icomp x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  rintro ⟨W₁, t₁, f₁, γ₁⟩ h1 ⟨W₂, t₂, f₂, γ₂⟩ h2 a' b' ha hb hab
  rcases h1 with ⟨hPsd1, hSchur1, hCrbs1, hSig1, hInterf1, hPow1⟩
  rcases h2 with ⟨hPsd2, hSchur2, hCrbs2, hSig2, hInterf2, hPow2⟩
  change CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp
    (a' • W₁ + b' • W₂) (a' • t₁ + b' • t₂) (a' * f₁ + b' * f₂) (a' * γ₁ + b' * γ₂)
  have hsumW : ∑ k : Fin (J * K), (a' • W₁ + b' • W₂) k =
      a' • (∑ k : Fin (J * K), W₁ k) + b' • (∑ k : Fin (J * K), W₂ k) := by
    simp [Finset.smul_sum, Finset.sum_add_distrib]
  refine ⟨fun k ↦ (hPsd1 k).smul ha |>.add ((hPsd2 k).smul hb), ?_, ?_, ?_, ?_, ?_⟩
  · intro m l; rw [compCellFim_def]
    rw [hsumW, compFimOfCov_add, compFimOfCov_smul, compFimOfCov_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [schurLmi4_convex_comb _ _ l (t₁ m l) (t₂ m l) a' b' hab]
    exact (hSchur1 m l).smul ha |>.add ((hSchur2 m l).smul hb)
  · intro m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hCrbs1 m) ha)
      (mul_le_mul_of_nonneg_left (hCrbs2 m) hb)
  · intro k
    change (a' * γ₁ + b' * γ₂) * ch.sigmaCSq ≤
      Complex.re ((channelOuter (ch.h k) * (a' • W₁ + b' • W₂) k).trace) -
        (a' * γ₁ + b' * γ₂) * Icomp
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, re_trace_mul_convex_comb]
    nlinarith [hSig1 k, hSig2 k]
  · intro k
    have hquad := sum_worstCaseQuadSdr_convex_comb (Finset.univ.erase k) (ch.h k)
      (mul_nonneg (Real.sqrt_nonneg J) hδ) W₁ W₂ ha hb hab
    simp only [compWorstCaseInterf_def, Pi.add_apply, Pi.smul_apply]
    exact hquad.trans (convex_comb_le ha hb hab (hInterf1 k) (hInterf2 k))
  · intro m; rw [compPerBsPower_add, compPerBsPower_smul, compPerBsPower_smul]
    exact convex_comb_le ha hb hab (hPow1 m) (hPow2 m)

/-- Concavity (affinity) of the CoMP-BLP objective `compBlpObjective` on any convex domain. -/
theorem compBlp_obj_concave {J K Ntx : ℕ} (ρ nfR nfC : ℝ)
    {s : Set ((Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) ×
        (Fin J → Fin 3 → ℝ) × ℝ × ℝ)} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun x : (Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) ×
        (Fin J → Fin 3 → ℝ) × ℝ × ℝ ↦ compBlpObjective ρ nfR nfC x.2.2.1 x.2.2.2) := by
  refine ⟨hs, fun ⟨W₁, t₁, f₁, γ₁⟩ _ ⟨W₂, t₂, f₂, γ₂⟩ _ a b _ _ _ ↦ ?_⟩
  change a * compBlpObjective ρ nfR nfC f₁ γ₁ + b * compBlpObjective ρ nfR nfC f₂ γ₂ ≤
    compBlpObjective ρ nfR nfC (a * f₁ + b * f₂) (a * γ₁ + b * γ₂)
  simp only [compBlpObjective_def]; ring_nf; rfl

/-- Rank-one beamformer feasibility predicate for CoMP `(P2.B)` prior to SDR lifting. -/
def CompP2BRankOneFeasible (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ P_t fStar γStar : ℝ) (bf : CompBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ)
    (Icomp : ℝ) : Prop :=
  (∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot (compTxCov bf) m) l
    (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ fStar) ∧
  (∀ k, ‖vecTransposeMul (ch.h k) (bf.w k)‖ ^ 2 - γStar * Icomp ≥ γStar * ch.sigmaCSq) ∧
  (∀ k, ∑ l ∈ Finset.univ.erase k,
    (‖vecTransposeMul (ch.h k) (bf.w l)‖ + (Real.sqrt J * δ) * ‖bf.w l‖) ^ 2 ≤ Icomp) ∧
  (∀ m, compPerBsPower J K Ntx m (compUserCov bf) ≤ P_t)

theorem CompP2BRankOneFeasible_def (J K Nrx Ntx L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ P_t fStar γStar : ℝ) (bf : CompBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ)
    (Icomp : ℝ) :
    CompP2BRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t fStar γStar bf t Icomp =
      ((∀ m l, (schurLmi4 (compCellFim J Nrx Ntx L σRSq α a adot v vdot (compTxCov bf) m) l
          (t m l)).PosSemidef) ∧ (∀ m, t m 0 ≤ fStar) ∧
        (∀ k, ‖vecTransposeMul (ch.h k) (bf.w k)‖ ^ 2 - γStar * Icomp ≥ γStar * ch.sigmaCSq) ∧
        (∀ k, ∑ l ∈ Finset.univ.erase k,
          (‖vecTransposeMul (ch.h k) (bf.w l)‖ + (Real.sqrt J * δ) * ‖bf.w l‖) ^ 2 ≤ Icomp) ∧
        (∀ m, compPerBsPower J K Ntx m (compUserCov bf) ≤ P_t)) := rfl

/-- Semidefinite relaxation upper-bound property for CoMP `(P2.B)`: every rank-one beamformer
`bf` maps to `compUserCov bf` in `CompP2BSdrFeasible` with equal interference bound `Icomp`. -/
theorem compP2B_sdr_upper_bound {J K Nrx Ntx L : ℕ} (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ P_t fStar γStar : ℝ) (bf : CompBeamformer J K Ntx)
    (t : Fin J → Fin 3 → ℝ) (Icomp : ℝ)
    (hfeas : CompP2BRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot
      δ P_t fStar γStar bf t Icomp) :
    CompP2BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot
      δ P_t fStar γStar (compUserCov bf) t Icomp := by
  rcases hfeas with ⟨hSchur, hCrbs, hSig, hInterf, hPow⟩
  refine ⟨fun k ↦ compUserCov_posSemidef bf k, ?_, hCrbs, ?_, ?_, hPow⟩
  · simpa only [compTxCov_def] using hSchur
  · intro k; simpa only [compUserCov_def, channelOuter_def, ← normSq_vecTransposeMul_eq_trace]
      using hSig k
  · intro k; simpa only [compWorstCaseInterf_def, compUserCov_def, worstCaseQuadSdr_rankOne]
      using hInterf k

/-- Convexity of the CoMP `(P2.B)` SDR feasible set in `(W, t, Icomp)` for fixed thresholds
`(fStar, γStar)` when `0 ≤ δ`. -/
theorem compP2B_sdr_feasible_convex {J K Nrx Ntx L : ℕ} (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (P_t fStar γStar : ℝ) :
    Convex ℝ {x : (Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) ×
        (Fin J → Fin 3 → ℝ) × ℝ | CompP2BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot
        δ P_t fStar γStar x.1 x.2.1 x.2.2} := by
  rintro ⟨W₁, t₁, I₁⟩ h1 ⟨W₂, t₂, I₂⟩ h2 a' b' ha hb hab
  rcases h1 with ⟨hPsd1, hSchur1, hCrbs1, hSig1, hInterf1, hPow1⟩
  rcases h2 with ⟨hPsd2, hSchur2, hCrbs2, hSig2, hInterf2, hPow2⟩
  change CompP2BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t fStar γStar
    (a' • W₁ + b' • W₂) (a' • t₁ + b' • t₂) (a' * I₁ + b' * I₂)
  have hsumW : ∑ k : Fin (J * K), (a' • W₁ + b' • W₂) k =
      a' • (∑ k : Fin (J * K), W₁ k) + b' • (∑ k : Fin (J * K), W₂ k) := by
    simp [Finset.smul_sum, Finset.sum_add_distrib]
  refine ⟨fun k ↦ (hPsd1 k).smul ha |>.add ((hPsd2 k).smul hb), ?_, ?_, ?_, ?_, ?_⟩
  · intro m l; rw [compCellFim_def]
    rw [hsumW, compFimOfCov_add, compFimOfCov_smul, compFimOfCov_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [schurLmi4_convex_comb _ _ l (t₁ m l) (t₂ m l) a' b' hab]
    exact (hSchur1 m l).smul ha |>.add ((hSchur2 m l).smul hb)
  · intro m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact convex_comb_le ha hb hab (hCrbs1 m) (hCrbs2 m)
  · intro k
    have hs1 := mul_le_mul_of_nonneg_left (hSig1 k) ha
    have hs2 := mul_le_mul_of_nonneg_left (hSig2 k) hb
    dsimp only at hs1 hs2
    change γStar * ch.sigmaCSq ≤
      Complex.re ((channelOuter (ch.h k) * (a' • W₁ + b' • W₂) k).trace) -
        γStar * (a' * I₁ + b' * I₂)
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, re_trace_mul_convex_comb]
    calc γStar * ch.sigmaCSq
        = a' * (γStar * ch.sigmaCSq) + b' * (γStar * ch.sigmaCSq) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a' * ((channelOuter (ch.h k) * W₁ k).trace.re - γStar * I₁) +
            b' * ((channelOuter (ch.h k) * W₂ k).trace.re - γStar * I₂) :=
          add_le_add hs1 hs2
      _ = a' * (channelOuter (ch.h k) * W₁ k).trace.re +
            b' * (channelOuter (ch.h k) * W₂ k).trace.re - γStar * (a' * I₁ + b' * I₂) := by ring
  · intro k
    have hquad := sum_worstCaseQuadSdr_convex_comb (Finset.univ.erase k) (ch.h k)
      (mul_nonneg (Real.sqrt_nonneg J) hδ) W₁ W₂ ha hb hab
    simp only [compWorstCaseInterf_def, Pi.add_apply, Pi.smul_apply]
    exact hquad.trans (add_le_add (mul_le_mul_of_nonneg_left (hInterf1 k) ha)
      (mul_le_mul_of_nonneg_left (hInterf2 k) hb))
  · intro m; rw [compPerBsPower_add, compPerBsPower_smul, compPerBsPower_smul]
    exact convex_comb_le ha hb hab (hPow1 m) (hPow2 m)

/-- Bridge from decoupled rank-one `(P2.A)` feasibility to `(P2)` feasibility when CSI uncertainty
is zero (`δ = 0`). -/
theorem compP2A_rankOne_implies_P2_of_zero_err {J K Nrx Ntx L : ℕ} (ch : CompChannel J K Ntx)
    (σRSq : ℝ) (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ) (P_t Icomp : ℝ)
    (bf : CompBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (f γ : ℝ)
    (hσ : 0 < ch.sigmaCSq) (hγ : 0 ≤ γ)
    (hfeas : CompP2ARankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot 0 P_t Icomp bf t f γ) :
    CompP2Feasible J K Nrx Ntx L ch σRSq α a adot v vdot 0 P_t bf t f γ := by
  rcases hfeas with ⟨hSchur, hCrbs, hSig, hInterf, hPow⟩
  exact ⟨hSchur, hCrbs,
    compDecoupled_implies_worstCaseSinr ch bf hσ hγ rfl hInterf hSig, hPow⟩

/-- Bridge from repaired decoupled rank-one `(P2.A)` feasibility to `(P2)` feasibility for
arbitrary spherical CSI uncertainty `0 ≤ δ`. -/
theorem compP2A_repaired_rankOne_implies_P2 {J K Nrx Ntx L : ℕ} (ch : CompChannel J K Ntx)
    (σRSq : ℝ) (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ) (δ P_t Icomp : ℝ)
    (bf : CompBeamformer J K Ntx) (t : Fin J → Fin 3 → ℝ) (f γ : ℝ)
    (hδ : 0 ≤ δ) (hσ : 0 < ch.sigmaCSq) (hγ : 0 ≤ γ)
    (hfeas : CompP2ARepairedRankOneFeasible J K Nrx Ntx L ch σRSq α a adot v vdot
      δ P_t Icomp bf t f γ) :
    CompP2Feasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t bf t f γ := by
  rcases hfeas with ⟨hSchur, hCrbs, hSig, hInterf, hPow⟩
  exact ⟨hSchur, hCrbs,
    compDecoupled_repaired_implies_worstCaseSinr ch bf hσ hγ hδ hInterf hSig, hPow⟩

end CompBlpFormulations

end Papers.arxiv_2402_18387
