module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Necoara, "Higher-order tensor methods
   for minimizing difference of convex functions", arXiv:2401.05063,
   https://arxiv.org/abs/2401.05063. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05063.ModelSubproblem
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Global Convergence and Sublinear Stationarity Rates of Algorithm HO-DC

Formalization of Section 4 (`\label{th:1}`,
`\eqref{eq:dec}`–`\eqref{eq:rate1}`) and the approximate-stationarity subproblem remark
(`lines 269–271`) of Ion Necoara, *"Higher-order tensor methods for minimizing difference of
convex functions"* (`arXiv:2401.05063v1`):

1. **Sufficient Descent and Summability of Steps** (`\label{th:1}`, `\eqref{eq:dec}`,
   `\eqref{ineq:ab}`): `theorem1_two_term_descent`, `theorem1_descent`,
   `theorem1_antitone_dcObj`, `theorem1_summable_and_tendsto`, and `theorem1_exists_step_bound`.
2. **Stationarity Residual and Gradient-Bound Constant** (`S_\phi(x)`, `C_p^q`):
   `stationarityResidual`, `stationarityResidual_nonneg`, `stationarityResidual_eq_zero_iff`,
   `stationarityResidual_le_norm`, `hoDcGradConst`, and `hoDcGradConst_pos`.
3. **Subgradient Bounds, Sublinear Complexity, and Subsequential Convergence** (`\label{th:2}`,
   `\eqref{eq:boundgrad}`, `\eqref{eq:rate1}`, and lines 269–271):
   `theorem2_subgradient_bound`, `theorem2_approx_stationary_subgradient_bound`,
   `theorem2_global_rate`, `theorem2_limit_point_stationary`,
   `theorem2_exists_subseq_converges_of_isBounded`, and
   `theorem2_exists_subseq_converges_of_coercive`.

## Main declarations

- `theorem1_two_term_descent`, `theorem1_descent`, `theorem1_antitone_dcObj`,
  `theorem1_summable_and_tendsto`, `theorem1_exists_step_bound`.
- `stationarityResidual`, `stationarityResidual_def`, `stationarityResidual_nonneg`,
  `stationarityResidual_eq_zero_iff`, `stationarityResidual_le_norm`.
- `hoDcGradConst`, `hoDcGradConst_def`, `hoDcGradConst_pos`.
- `theorem2_subgradient_bound`, `theorem2_approx_stationary_subgradient_bound`,
  `theorem2_global_rate`, `theorem2_limit_point_stationary`,
  `theorem2_exists_subseq_converges_of_isBounded`,
  `theorem2_exists_subseq_converges_of_coercive`.

## Source correspondence

`higherorderDC_0.tex` (`arXiv:2401.05063v1`):
- Section 3 (lines 269–271): `theorem2_approx_stationary_subgradient_bound`.
- Section 4 (`\label{th:1}`, `\eqref{eq:dec}`, `\eqref{ineq:ab}`):
  `theorem1_two_term_descent`, `theorem1_descent`, `theorem1_antitone_dcObj`,
  `theorem1_summable_and_tendsto`, `theorem1_exists_step_bound`.
- Section 4 (`\label{th:2}`, `C_p^q`, `\eqref{eq:boundgrad}`, `\eqref{eq:rate1}`):
  `stationarityResidual`, `hoDcGradConst`, `theorem2_subgradient_bound`, `theorem2_global_rate`,
  `theorem2_limit_point_stationary`, `theorem2_exists_subseq_converges_of_isBounded`,
  `theorem2_exists_subseq_converges_of_coercive`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_05063

/-! ### Sufficient Descent and Summability of Steps -/

section Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma two_mul_sqrt_mul_rpow_le {a b d : ℝ} {p q : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    2 * Real.sqrt (a * b) * d ^ (((p + q + 2 : ℕ) : ℝ) / 2) ≤
      a * d ^ (p + 1) + b * d ^ (q + 1) := by
  have h1 : 0 ≤ a * d ^ (p + 1) := mul_nonneg ha (pow_nonneg hd _)
  have h2 : 0 ≤ b * d ^ (q + 1) := mul_nonneg hb (pow_nonneg hd _)
  have hamgm :
      2 * Real.sqrt (a * d ^ (p + 1)) * Real.sqrt (b * d ^ (q + 1)) ≤
        a * d ^ (p + 1) + b * d ^ (q + 1) := by
    calc 2 * Real.sqrt (a * d ^ (p + 1)) * Real.sqrt (b * d ^ (q + 1))
        ≤ Real.sqrt (a * d ^ (p + 1)) ^ 2 + Real.sqrt (b * d ^ (q + 1)) ^ 2 :=
          two_mul_le_add_sq _ _
      _ = a * d ^ (p + 1) + b * d ^ (q + 1) := by
          rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hsqrt :
      Real.sqrt (a * d ^ (p + 1)) * Real.sqrt (b * d ^ (q + 1)) =
        Real.sqrt (a * b) * d ^ (((p + q + 2 : ℕ) : ℝ) / 2) := by
    rw [← Real.sqrt_mul h1,
      show (a * d ^ (p + 1)) * (b * d ^ (q + 1)) = (a * b) * d ^ (p + q + 2) from by
        rw [show p + q + 2 = (p + 1) + (q + 1) by omega, pow_add]; ring,
      Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_eq_rpow (d ^ (p + q + 2)),
      ← Real.rpow_natCast d (p + q + 2), ← Real.rpow_mul hd]
    congr 2
    ring
  linarith

/-- Two-term and geometric-mean sufficient descent inequality at step `k` of Algorithm HO-DC:
the geometric-mean step penalty is bounded above by the two-term regularized Taylor remainder,
which in turn is bounded above by the objective decrease `(F(x_k)).toReal - (F(x_{k+1})).toReal`.
-/
theorem theorem1_two_term_descent {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) (k : ℕ) :
    2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ))) *
        ‖x (k + 1) - x k‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) ≤
      ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) +
        ((M_q - L_q) / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) ∧
    ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) +
        ((M_q - L_q) / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) ≤
      (dcObj f ψ g (x k)).toReal - (dcObj f ψ g (x (k + 1))).toReal := by
  have ha : 0 ≤ (M_p - L_p) / ((p + 1).factorial : ℝ) :=
    div_nonneg (sub_nonneg.mpr hMp.le) (Nat.cast_nonneg _)
  have hb : 0 ≤ (M_q - L_q) / ((q + 1).factorial : ℝ) :=
    div_nonneg (sub_nonneg.mpr hMq.le) (Nat.cast_nonneg _)
  refine ⟨two_mul_sqrt_mul_rpow_le ha hb (norm_nonneg _), ?_⟩
  have hmaj := sub_add_dcObj_le_hoDcModel (ψ := ψ) (M_p := M_p) (M_q := M_q)
    h.hp h.hq h.hf_contDiff h.hg_contDiff h.hf_lip h.hg_lip (x k) (x (k + 1))
  have hdes := hmaj.trans (hx.2.2 k)
  have hbot0 : dcObj f ψ g (x k) ≠ ⊥ := dcObj_ne_bot (h.hψ_ne_bot (x k))
  have htop0 : dcObj f ψ g (x k) ≠ ⊤ := (dcObj_ne_top_iff f ψ g (x k)).mpr (hx.psi_ne_top k)
  have hbot1 : dcObj f ψ g (x (k + 1)) ≠ ⊥ := dcObj_ne_bot (h.hψ_ne_bot (x (k + 1)))
  have htop1 : dcObj f ψ g (x (k + 1)) ≠ ⊤ :=
    (dcObj_ne_top_iff f ψ g (x (k + 1))).mpr (hx.psi_ne_top (k + 1))
  conv_lhs at hdes => rw [← EReal.coe_toReal htop1 hbot1, ← EReal.coe_add]
  conv_rhs at hdes => rw [← EReal.coe_toReal htop0 hbot0]
  rw [EReal.coe_le_coe_iff] at hdes
  linarith

/-- One-step sufficient decrease inequality for `dcObj` along an HO-DC sequence:
`F(x_{k+1}) ≤ F(x_k) - 2 * sqrt(((M_p - L_p)/(p+1)!) * ((M_q - L_q)/(q+1)!)) *
‖x_{k+1} - x_k‖^{(p+q+2)/2}`. -/
theorem theorem1_descent {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) (k : ℕ) :
    (dcObj f ψ g (x (k + 1))).toReal ≤
      (dcObj f ψ g (x k)).toReal -
        2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
          ((M_q - L_q) / ((q + 1).factorial : ℝ))) *
          ‖x (k + 1) - x k‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) := by
  have ⟨h1, h2⟩ := theorem1_two_term_descent h hMp hMq hx k
  linarith

/-- The real objective values `(dcObj f ψ g (x k)).toReal` along an HO-DC sequence are
monotonically nonincreasing. -/
theorem theorem1_antitone_dcObj {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) :
    Antitone (fun k ↦ (dcObj f ψ g (x k)).toReal) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := theorem1_descent h hMp hMq hx k
  have hnonneg :
      0 ≤ 2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ))) *
        ‖x (k + 1) - x k‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) := by
    positivity
  linarith

/-- The `(p + q + 2) / 2`-th powers of step lengths `‖x (k + 1) - x k‖` are summable, and the
step lengths `‖x (k + 1) - x k‖` converge to `0` as `k → ∞`. -/
theorem theorem1_summable_and_tendsto {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2)) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  let c : ℝ := 2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
    ((M_q - L_q) / ((q + 1).factorial : ℝ)))
  have hc_pos : 0 < c := by
    dsimp [c]
    have h1 : 0 < (M_p - L_p) / ((p + 1).factorial : ℝ) :=
      div_pos (sub_pos.mpr hMp) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have h2 : 0 < (M_q - L_q) / ((q + 1).factorial : ℝ) :=
      div_pos (sub_pos.mpr hMq) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    positivity
  obtain ⟨F_star, hF_star⟩ := h.exists_lowerBound
  have htel : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, c * ‖x (i + 1) - x i‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) ≤
        (dcObj f ψ g (x 0)).toReal - (dcObj f ψ g (x n)).toReal := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep := theorem1_descent h hMp hMq hx n
      linarith
  have hbdd : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, c * ‖x (i + 1) - x i‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) ≤
        (dcObj f ψ g (x 0)).toReal - F_star := fun n ↦
    (htel n).trans (sub_le_sub_left (hF_star (x n) (hx.psi_ne_top n)) _)
  have hsum_c : Summable (fun k ↦ c * ‖x (k + 1) - x k‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2)) :=
    summable_of_sum_range_le (fun k ↦ by positivity) hbdd
  have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2)) := by
    simpa [hc_pos.ne'] using hsum_c.mul_left c⁻¹
  refine ⟨hsum, ?_⟩
  let α : ℝ := ((p + q + 2 : ℕ) : ℝ) / 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
  have hlim_pow : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ α) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ α⁻¹) 0 :=
    (Real.continuous_rpow_const hinv_pos.le).continuousAt
  have hcomp : Tendsto (fun k ↦ (‖x (k + 1) - x k‖ ^ α) ^ α⁻¹) atTop (𝓝 ((0 : ℝ) ^ α⁻¹)) :=
    hcont.tendsto.comp hlim_pow
  rw [Real.zero_rpow hinv_pos.ne'] at hcomp
  refine hcomp.congr fun k ↦ ?_
  rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hα_pos.ne', Real.rpow_one]

/-- Every HO-DC sequence has uniformly bounded step sizes `‖x (k + 1) - x k‖ ≤ C_x` for some
positive constant `C_x > 0`. -/
theorem theorem1_exists_step_bound {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) :
    ∃ C_x > 0, ∀ k, ‖x (k + 1) - x k‖ ≤ C_x := by
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (theorem1_summable_and_tendsto h hMp hMq hx).2 1 zero_lt_one
  let S : Finset ℕ := Finset.range (N + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨max 1 (S.sup' hS (fun k ↦ ‖x (k + 1) - x k‖)), lt_max_of_lt_left zero_lt_one, fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · exact le_max_of_le_right
      (Finset.le_sup' (fun j ↦ ‖x (j + 1) - x j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · have hlt : ‖x (k + 1) - x k‖ < 1 := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN k (by omega)
    exact le_max_of_le_left hlt.le

end Descent

/-! ### Stationarity Residual and Gradient-Bound Constant -/

section ResidualAndConst

/-- Stationarity residual `S_φ(x) = dist(0, ∂φ(x))` measuring the distance from `0` to the
Mordukhovich limiting subdifferential of `φ : E → EReal` at `x`. -/
noncomputable def stationarityResidual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (x : E) : ℝ :=
  Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff φ x)

/-- Definitional unfolding of `stationarityResidual`. -/
theorem stationarityResidual_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (x : E) :
    stationarityResidual φ x =
      Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff φ x) := rfl

/-- The stationarity residual is always nonnegative. -/
theorem stationarityResidual_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (x : E) :
    0 ≤ stationarityResidual φ x :=
  Metric.infDist_nonneg

/-- When `limitingSubdiff φ x` is nonempty, `stationarityResidual φ x = 0` holds if and only if
`x` is a stationary point of `φ`. -/
theorem stationarityResidual_eq_zero_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x : E} (hne : (VariationalAnalysis.limitingSubdiff φ x).Nonempty) :
    stationarityResidual φ x = 0 ↔ IsStationaryPoint φ x := by
  rw [stationarityResidual_def, isStationaryPoint_iff,
    (VariationalAnalysis.isClosed_limitingSubdiff φ x).mem_iff_infDist_zero hne]

/-- Every limiting subgradient `ξ ∈ limitingSubdiff φ x` upper-bounds `stationarityResidual φ x`
by its operator norm `‖ξ‖`. -/
theorem stationarityResidual_le_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff φ x) :
    stationarityResidual φ x ≤ ‖ξ‖ := by
  simpa [stationarityResidual_def, dist_zero_left] using
    Metric.infDist_le_dist_of_mem (x := (0 : E →L[ℝ] ℝ)) hξ

/-- Gradient-bound constant `C_p^q` governing the subgradient norm in terms of `‖x_{k+1} - x_k‖`
raised to the power `min(p, q)`. -/
noncomputable def hoDcGradConst (p q : ℕ) (L_p L_q M_p M_q C_x : ℝ) : ℝ :=
  max (((L_p + M_p) / (p.factorial : ℝ)) * C_x ^ ((p : ℝ) - (q : ℝ)) +
        (L_q + M_q) / (q.factorial : ℝ))
      ((L_p + M_p) / (p.factorial : ℝ) +
        ((L_q + M_q) / (q.factorial : ℝ)) * C_x ^ ((q : ℝ) - (p : ℝ)))

/-- Definitional unfolding of `hoDcGradConst`. -/
theorem hoDcGradConst_def (p q : ℕ) (L_p L_q M_p M_q C_x : ℝ) :
    hoDcGradConst p q L_p L_q M_p M_q C_x =
      max (((L_p + M_p) / (p.factorial : ℝ)) * C_x ^ ((p : ℝ) - (q : ℝ)) +
            (L_q + M_q) / (q.factorial : ℝ))
          ((L_p + M_p) / (p.factorial : ℝ) +
            ((L_q + M_q) / (q.factorial : ℝ)) * C_x ^ ((q : ℝ) - (p : ℝ))) := rfl

/-- Positivity of `hoDcGradConst p q L_p L_q M_p M_q C_x` when `0 ≤ L_p < M_p`, `0 ≤ L_q < M_q`,
and `0 < C_x`. -/
theorem hoDcGradConst_pos {p q : ℕ} {L_p L_q M_p M_q C_x : ℝ}
    (hLp : 0 ≤ L_p) (hLq : 0 ≤ L_q) (hMp : L_p < M_p) (hMq : L_q < M_q) (hCx : 0 < C_x) :
    0 < hoDcGradConst p q L_p L_q M_p M_q C_x := by
  rw [hoDcGradConst_def]
  have h1 : 0 < (L_p + M_p) / (p.factorial : ℝ) :=
    div_pos (by linarith) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have h2 : 0 ≤ ((L_q + M_q) / (q.factorial : ℝ)) * C_x ^ ((q : ℝ) - (p : ℝ)) :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _))
      (Real.rpow_nonneg hCx.le _)
  exact lt_max_of_lt_right (by linarith)

end ResidualAndConst

/-! ### Subgradient Bounds, Sublinear Rate, and Subsequential Convergence -/

section SubgradientBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_fderiv_sub_fderiv_hoDcSmoothModel_le
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q C_x : ℝ}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    {x y : E} (hstep : ‖y - x‖ ≤ C_x) :
    ‖fderiv ℝ f y - fderiv ℝ g y - fderiv ℝ (hoDcSmoothModel f g p q M_p M_q x) y‖ ≤
      hoDcGradConst p q L_p L_q M_p M_q C_x * ‖y - x‖ ^ (min p q) := by
  have hMp_nonneg : 0 ≤ M_p := (h.hf_lip.nonneg.trans hMp.le)
  have hMq_nonneg : 0 ≤ M_q := (h.hg_lip.nonneg.trans hMq.le)
  have hfd_eq :
      fderiv ℝ f y - fderiv ℝ g y - fderiv ℝ (hoDcSmoothModel f g p q M_p M_q x) y =
        (fderiv ℝ f y - fderiv ℝ (Optimization.highOrderTaylorPoly f p x) y) -
        (M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x) -
        (fderiv ℝ g y - fderiv ℝ (Optimization.highOrderTaylorPoly g q x) y) -
        (M_q / (q.factorial : ℝ) * ‖y - x‖ ^ (q - 1)) • innerSL ℝ (y - x) := by
    rw [(hasFDerivAt_hoDcSmoothModel h.hp h.hq M_p M_q
      h.hf_contDiff.contDiffAt h.hg_contDiff.contDiffAt y).fderiv]
    abel
  have htf_norm :
      ‖fderiv ℝ f y - fderiv ℝ (Optimization.highOrderTaylorPoly f p x) y‖ ≤
        (L_p / (p.factorial : ℝ)) * ‖y - x‖ ^ p :=
    (h.hf_lip.hasLipschitzIteratedFDeriv
      h.hf_contDiff).norm_fderiv_sub_fderiv_highOrderTaylorPoly_le h.hp h.hf_contDiff x y
  have htg_norm :
      ‖fderiv ℝ g y - fderiv ℝ (Optimization.highOrderTaylorPoly g q x) y‖ ≤
        (L_q / (q.factorial : ℝ)) * ‖y - x‖ ^ q :=
    (h.hg_lip.hasLipschitzIteratedFDeriv
      h.hg_contDiff).norm_fderiv_sub_fderiv_highOrderTaylorPoly_le h.hq h.hg_contDiff x y
  have hreg_p :
      ‖(M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x)‖ =
        (M_p / (p.factorial : ℝ)) * ‖y - x‖ ^ p := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), mul_assoc,
      ← pow_succ, Nat.sub_add_cancel h.hp]
  have hreg_q :
      ‖(M_q / (q.factorial : ℝ) * ‖y - x‖ ^ (q - 1)) • innerSL ℝ (y - x)‖ =
        (M_q / (q.factorial : ℝ)) * ‖y - x‖ ^ q := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), mul_assoc,
      ← pow_succ, Nat.sub_add_cancel h.hq]
  have hsum_norm :
      ‖fderiv ℝ f y - fderiv ℝ g y - fderiv ℝ (hoDcSmoothModel f g p q M_p M_q x) y‖ ≤
        ((L_p + M_p) / (p.factorial : ℝ)) * ‖y - x‖ ^ p +
        ((L_q + M_q) / (q.factorial : ℝ)) * ‖y - x‖ ^ q := by
    rw [hfd_eq]
    have htri :
        ‖(fderiv ℝ f y - fderiv ℝ (Optimization.highOrderTaylorPoly f p x) y) -
          (M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x) -
          (fderiv ℝ g y - fderiv ℝ (Optimization.highOrderTaylorPoly g q x) y) -
          (M_q / (q.factorial : ℝ) * ‖y - x‖ ^ (q - 1)) • innerSL ℝ (y - x)‖ ≤
          ‖fderiv ℝ f y - fderiv ℝ (Optimization.highOrderTaylorPoly f p x) y‖ +
          ‖(M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x)‖ +
          ‖fderiv ℝ g y - fderiv ℝ (Optimization.highOrderTaylorPoly g q x) y‖ +
          ‖(M_q / (q.factorial : ℝ) * ‖y - x‖ ^ (q - 1)) • innerSL ℝ (y - x)‖ := by
      have h1 := norm_sub_le
        (fderiv ℝ f y - fderiv ℝ (Optimization.highOrderTaylorPoly f p x) y -
          (M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x) -
          (fderiv ℝ g y - fderiv ℝ (Optimization.highOrderTaylorPoly g q x) y))
        ((M_q / (q.factorial : ℝ) * ‖y - x‖ ^ (q - 1)) • innerSL ℝ (y - x))
      have h2 := norm_sub_le
        (fderiv ℝ f y - fderiv ℝ (Optimization.highOrderTaylorPoly f p x) y -
          (M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x))
        (fderiv ℝ g y - fderiv ℝ (Optimization.highOrderTaylorPoly g q x) y)
      have h3 := norm_sub_le
        (fderiv ℝ f y - fderiv ℝ (Optimization.highOrderTaylorPoly f p x) y)
        ((M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x))
      linarith
    calc _ ≤ _ := htri
      _ ≤ (L_p / (p.factorial : ℝ)) * ‖y - x‖ ^ p + (M_p / (p.factorial : ℝ)) * ‖y - x‖ ^ p +
            (L_q / (q.factorial : ℝ)) * ‖y - x‖ ^ q + (M_q / (q.factorial : ℝ)) * ‖y - x‖ ^ q := by
          linarith [htf_norm, htg_norm, hreg_p, hreg_q]
      _ = ((L_p + M_p) / (p.factorial : ℝ)) * ‖y - x‖ ^ p +
            ((L_q + M_q) / (q.factorial : ℝ)) * ‖y - x‖ ^ q := by ring
  refine hsum_norm.trans ?_
  set d : ℝ := ‖y - x‖
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  have hcp_nonneg : 0 ≤ (L_p + M_p) / (p.factorial : ℝ) :=
    div_nonneg (by linarith [h.hf_lip.nonneg]) (Nat.cast_nonneg _)
  have hcq_nonneg : 0 ≤ (L_q + M_q) / (q.factorial : ℝ) :=
    div_nonneg (by linarith [h.hg_lip.nonneg]) (Nat.cast_nonneg _)
  rcases le_total q p with hqp | hpq
  · rw [min_eq_right hqp]
    have hpow : d ^ p = d ^ ((p : ℝ) - (q : ℝ)) * d ^ q := by
      rw [← Nat.cast_sub hqp, Real.rpow_natCast, ← pow_add, Nat.sub_add_cancel hqp]
    have hrpow_le : d ^ ((p : ℝ) - (q : ℝ)) ≤ C_x ^ ((p : ℝ) - (q : ℝ)) :=
      Real.rpow_le_rpow hd_nonneg hstep (sub_nonneg.mpr (Nat.cast_le.mpr hqp))
    have hbranch :
        ((L_p + M_p) / (p.factorial : ℝ)) * C_x ^ ((p : ℝ) - (q : ℝ)) +
          (L_q + M_q) / (q.factorial : ℝ) ≤
        hoDcGradConst p q L_p L_q M_p M_q C_x := le_max_left _ _
    calc ((L_p + M_p) / (p.factorial : ℝ)) * d ^ p + ((L_q + M_q) / (q.factorial : ℝ)) * d ^ q
        = (((L_p + M_p) / (p.factorial : ℝ)) * d ^ ((p : ℝ) - (q : ℝ)) +
            (L_q + M_q) / (q.factorial : ℝ)) * d ^ q := by rw [hpow]; ring
      _ ≤ (((L_p + M_p) / (p.factorial : ℝ)) * C_x ^ ((p : ℝ) - (q : ℝ)) +
            (L_q + M_q) / (q.factorial : ℝ)) * d ^ q := by
          gcongr
      _ ≤ hoDcGradConst p q L_p L_q M_p M_q C_x * d ^ q :=
          mul_le_mul_of_nonneg_right hbranch (pow_nonneg hd_nonneg _)
  · rw [min_eq_left hpq]
    have hpow : d ^ q = d ^ ((q : ℝ) - (p : ℝ)) * d ^ p := by
      rw [← Nat.cast_sub hpq, Real.rpow_natCast, ← pow_add, Nat.sub_add_cancel hpq]
    have hrpow_le : d ^ ((q : ℝ) - (p : ℝ)) ≤ C_x ^ ((q : ℝ) - (p : ℝ)) :=
      Real.rpow_le_rpow hd_nonneg hstep (sub_nonneg.mpr (Nat.cast_le.mpr hpq))
    have hbranch :
        (L_p + M_p) / (p.factorial : ℝ) +
          ((L_q + M_q) / (q.factorial : ℝ)) * C_x ^ ((q : ℝ) - (p : ℝ)) ≤
        hoDcGradConst p q L_p L_q M_p M_q C_x := le_max_right _ _
    calc ((L_p + M_p) / (p.factorial : ℝ)) * d ^ p + ((L_q + M_q) / (q.factorial : ℝ)) * d ^ q
        = ((L_p + M_p) / (p.factorial : ℝ) +
            ((L_q + M_q) / (q.factorial : ℝ)) * d ^ ((q : ℝ) - (p : ℝ))) * d ^ p := by
          rw [hpow]; ring
      _ ≤ ((L_p + M_p) / (p.factorial : ℝ) +
            ((L_q + M_q) / (q.factorial : ℝ)) * C_x ^ ((q : ℝ) - (p : ℝ))) * d ^ p := by
          gcongr
      _ ≤ hoDcGradConst p q L_p L_q M_p M_q C_x * d ^ p :=
          mul_le_mul_of_nonneg_right hbranch (pow_nonneg hd_nonneg _)

/-- Subgradient norm bound along an exact HO-DC sequence:
`S_F(x_{k+1}) ≤ C_p^q * ‖x_{k+1} - x_k‖^{min(p, q)}`. -/
theorem theorem2_subgradient_bound {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q C_x : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hCx : ∀ m, ‖x (m + 1) - x m‖ ≤ C_x) (k : ℕ) :
    stationarityResidual (dcObj f ψ g) (x (k + 1)) ≤
      hoDcGradConst p q L_p L_q M_p M_q C_x * ‖x (k + 1) - x k‖ ^ (min p q) := by
  have hmem := fderiv_sub_fderiv_hoDcSmoothModel_mem_limitingSubdiff_dcObj h.hp h.hq
    (h.hf_contDiff.contDiffAt.of_le (by exact_mod_cast h.hp))
    (h.hg_contDiff.contDiffAt.of_le (by exact_mod_cast h.hq)) (hx.2.1 k)
  exact (stationarityResidual_le_norm hmem).trans
    (norm_fderiv_sub_fderiv_hoDcSmoothModel_le h hMp hMq (hCx k))

/-- Approximate-stationarity subgradient bound (Section 3 remark): if `x_{k+1}` admits a
subgradient `η ∈ ∂m_p^q(x_{k+1}; x_k)` with `‖η‖ ≤ θ * ‖x_{k+1} - x_k‖^{min(p, q)}`, then
`S_F(x_{k+1}) ≤ (C_p^q + θ) * ‖x_{k+1} - x_k‖^{min(p, q)}`. -/
theorem theorem2_approx_stationary_subgradient_bound {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q C_x θ : ℝ} {x : ℕ → E} {k : ℕ}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hCx : ‖x (k + 1) - x k‖ ≤ C_x)
    (happrox : ∃ η ∈ VariationalAnalysis.limitingSubdiff (hoDcModel f ψ g p q M_p M_q (x k))
      (x (k + 1)), ‖η‖ ≤ θ * ‖x (k + 1) - x k‖ ^ (min p q)) :
    stationarityResidual (dcObj f ψ g) (x (k + 1)) ≤
      (hoDcGradConst p q L_p L_q M_p M_q C_x + θ) * ‖x (k + 1) - x k‖ ^ (min p q) := by
  obtain ⟨η, hη_mem, hη_norm⟩ := happrox
  let y := x (k + 1)
  let xk := x k
  have hm_fun : hoDcModel f ψ g p q M_p M_q xk =
      fun z ↦ ψ z + ((hoDcSmoothModel f g p q M_p M_q xk z : ℝ) : EReal) :=
    funext fun z ↦ by rw [hoDcModel_def, add_comm]
  have hF_fun : dcObj f ψ g = fun z ↦ ψ z + ((f z - g z : ℝ) : EReal) :=
    funext fun z ↦ by rw [dcObj_def, add_comm]
  have hm_cd : ContDiffAt ℝ 1 (hoDcSmoothModel f g p q M_p M_q xk) y :=
    (contDiff_hoDcSmoothModel f g h.hp h.hq M_p M_q xk).contDiffAt
  have hf1 : ContDiffAt ℝ 1 f y := h.hf_contDiff.contDiffAt.of_le (by exact_mod_cast h.hp)
  have hg1 : ContDiffAt ℝ 1 g y := h.hg_contDiff.contDiffAt.of_le (by exact_mod_cast h.hq)
  have hψ_mem : η - fderiv ℝ (hoDcSmoothModel f g p q M_p M_q xk) y ∈
      VariationalAnalysis.limitingSubdiff ψ y := by
    rw [hm_fun, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hm_cd] at hη_mem
    exact hη_mem
  have hfg_fd : fderiv ℝ (fun z ↦ f z - g z) y = fderiv ℝ f y - fderiv ℝ g y :=
    ((hf1.differentiableAt one_ne_zero).hasFDerivAt.sub
      (hg1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hF_mem :
      η + (fderiv ℝ f y - fderiv ℝ g y -
        fderiv ℝ (hoDcSmoothModel f g p q M_p M_q xk) y) ∈
          VariationalAnalysis.limitingSubdiff (dcObj f ψ g) y := by
    rw [hF_fun, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt (hf1.sub hg1),
      hfg_fd]
    convert hψ_mem using 1
    abel
  have hdiff_bound := norm_fderiv_sub_fderiv_hoDcSmoothModel_le h hMp hMq hCx
  calc stationarityResidual (dcObj f ψ g) y
      ≤ ‖η + (fderiv ℝ f y - fderiv ℝ g y -
          fderiv ℝ (hoDcSmoothModel f g p q M_p M_q xk) y)‖ :=
        stationarityResidual_le_norm hF_mem
    _ ≤ ‖η‖ + ‖fderiv ℝ f y - fderiv ℝ g y -
          fderiv ℝ (hoDcSmoothModel f g p q M_p M_q xk) y‖ := norm_add_le _ _
    _ ≤ θ * ‖y - xk‖ ^ (min p q) +
          hoDcGradConst p q L_p L_q M_p M_q C_x * ‖y - xk‖ ^ (min p q) :=
        add_le_add hη_norm hdiff_bound
    _ = (hoDcGradConst p q L_p L_q M_p M_q C_x + θ) * ‖y - xk‖ ^ (min p q) := by ring

end SubgradientBounds

section GlobalRateAndConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global sublinear convergence rate in minimum stationarity residual for Algorithm HO-DC:
after `k ≥ 1` iterations, `min_{1 ≤ i ≤ k} S_F(x_i) = O(k^{-(2 min(p, q)) / (p + q + 2)})`. -/
theorem theorem2_global_rate {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q C_x F_star : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hCx_pos : 0 < C_x) (hCx : ∀ m, ‖x (m + 1) - x m‖ ≤ C_x)
    (hF_star : ∀ y, ψ y ≠ ⊤ → F_star ≤ (dcObj f ψ g y).toReal)
    {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun i ↦ stationarityResidual (dcObj f ψ g) (x i))) ≤
      (hoDcGradConst p q L_p L_q M_p M_q C_x /
        ((4 * ((M_p - L_p) / ((p + 1).factorial : ℝ)) *
          ((M_q - L_q) / ((q + 1).factorial : ℝ))) ^
          (((min p q : ℕ) : ℝ) / ((p + q + 2 : ℕ) : ℝ)))) *
        (((dcObj f ψ g (x 0)).toReal - F_star) ^
          ((2 * (min p q : ℕ) : ℝ) / ((p + q + 2 : ℕ) : ℝ)) /
         (k : ℝ) ^ ((2 * (min p q : ℕ) : ℝ) / ((p + q + 2 : ℕ) : ℝ))) := by
  let A : ℝ := (M_p - L_p) / ((p + 1).factorial : ℝ)
  let B : ℝ := (M_q - L_q) / ((q + 1).factorial : ℝ)
  let c : ℝ := 2 * Real.sqrt (A * B)
  let C : ℝ := hoDcGradConst p q L_p L_q M_p M_q C_x
  have hA_pos : 0 < A := div_pos (sub_pos.mpr hMp) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hB_pos : 0 < B := div_pos (sub_pos.mpr hMq) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hC_pos : 0 < C := hoDcGradConst_pos h.hf_lip.nonneg h.hg_lip.nonneg hMp hMq hCx_pos
  have hm_pos : (0 : ℝ) < ((min p q : ℕ) : ℝ) := by
    exact_mod_cast lt_min (Nat.succ_le_iff.mp h.hp) (Nat.succ_le_iff.mp h.hq)
  have hN_pos : (0 : ℝ) < ((p + q + 2 : ℕ) : ℝ) := by positivity
  let β : ℝ := ((p + q + 2 : ℕ) : ℝ) / (2 * ((min p q : ℕ) : ℝ))
  let γ : ℝ := (2 * ((min p q : ℕ) : ℝ)) / ((p + q + 2 : ℕ) : ℝ)
  have hβ_pos : 0 < β := div_pos hN_pos (by positivity)
  have hγ_pos : 0 < γ := div_pos (by positivity) hN_pos
  have hβγ : β * γ = 1 := by
    dsimp [β, γ]
    field_simp [hm_pos.ne', hN_pos.ne']
  have hstep_rpow : ∀ i : ℕ,
      stationarityResidual (dcObj f ψ g) (x (i + 1)) ^ β ≤
        (C ^ β / c) * ((dcObj f ψ g (x i)).toReal - (dcObj f ψ g (x (i + 1))).toReal) := by
    intro i
    have hgrad := theorem2_subgradient_bound h hMp hMq hx hCx i
    have hdec := theorem1_descent h hMp hMq hx i
    have hpow1 :
        stationarityResidual (dcObj f ψ g) (x (i + 1)) ^ β ≤
          (C * ‖x (i + 1) - x i‖ ^ (min p q)) ^ β :=
      Real.rpow_le_rpow (stationarityResidual_nonneg _ _) hgrad hβ_pos.le
    have hpow2 :
        (C * ‖x (i + 1) - x i‖ ^ (min p q)) ^ β =
          C ^ β * ‖x (i + 1) - x i‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) := by
      rw [Real.mul_rpow hC_pos.le (pow_nonneg (norm_nonneg _) _), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2
      dsimp [β]
      field_simp [hm_pos.ne']
    have hpow3 :
        C ^ β * ‖x (i + 1) - x i‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) ≤
          (C ^ β / c) * ((dcObj f ψ g (x i)).toReal - (dcObj f ψ g (x (i + 1))).toReal) := by
      have hCβ_nonneg : 0 ≤ C ^ β := Real.rpow_nonneg hC_pos.le _
      calc C ^ β * ‖x (i + 1) - x i‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2)
          = (C ^ β / c) * (c * ‖x (i + 1) - x i‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2)) := by
            field_simp [hc_pos.ne']
        _ ≤ (C ^ β / c) * ((dcObj f ψ g (x i)).toReal - (dcObj f ψ g (x (i + 1))).toReal) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hCβ_nonneg hc_pos.le)
            dsimp [c, A, B]
            linarith
    exact hpow1.trans (hpow2.trans_le hpow3)
  let Smin : ℝ := (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
    (fun i ↦ stationarityResidual (dcObj f ψ g) (x i))
  have hSmin_nonneg : 0 ≤ Smin :=
    (Finset.le_inf'_iff (Finset.nonempty_Icc.mpr hk) _).mpr fun i _ ↦
      stationarityResidual_nonneg _ _
  have hsum_le : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, stationarityResidual (dcObj f ψ g) (x (i + 1)) ^ β ≤
        (C ^ β / c) * ((dcObj f ψ g (x 0)).toReal - (dcObj f ψ g (x n)).toReal) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep_rpow n]
  have hmin_sum :
      (k : ℝ) * Smin ^ β ≤
        (C ^ β / c) * ((dcObj f ψ g (x 0)).toReal - F_star) := by
    have h1 : (k : ℝ) * Smin ^ β = ∑ _i ∈ Finset.range k, Smin ^ β := by
      simp [nsmul_eq_mul]
    have h2 : ∑ _i ∈ Finset.range k, Smin ^ β ≤
        ∑ i ∈ Finset.range k, stationarityResidual (dcObj f ψ g) (x (i + 1)) ^ β := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_mem : i + 1 ∈ Finset.Icc 1 k :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩
      exact Real.rpow_le_rpow hSmin_nonneg (Finset.inf'_le _ hi_mem) hβ_pos.le
    have h3 : (C ^ β / c) * ((dcObj f ψ g (x 0)).toReal - (dcObj f ψ g (x k)).toReal) ≤
        (C ^ β / c) * ((dcObj f ψ g (x 0)).toReal - F_star) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hF_star (x k) (hx.psi_ne_top k)) _)
        (div_nonneg (Real.rpow_nonneg hC_pos.le _) hc_pos.le)
    linarith [hsum_le k]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have hΔ_nonneg : 0 ≤ (dcObj f ψ g (x 0)).toReal - F_star := by
    have hmul_nonneg : 0 ≤ (C ^ β / c) * ((dcObj f ψ g (x 0)).toReal - F_star) :=
      (mul_nonneg hk_pos.le (Real.rpow_nonneg hSmin_nonneg _)).trans hmin_sum
    exact nonneg_of_mul_nonneg_right hmul_nonneg
      (div_pos (Real.rpow_pos_of_pos hC_pos _) hc_pos)
  have hdiv :
      Smin ^ β ≤ (C ^ β / c) * (((dcObj f ψ g (x 0)).toReal - F_star) / (k : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hk_pos, mul_comm]
    exact hmin_sum
  have hrpow_final := Real.rpow_le_rpow (Real.rpow_nonneg hSmin_nonneg _) hdiv hγ_pos.le
  rw [← Real.rpow_mul hSmin_nonneg, hβγ, Real.rpow_one,
    Real.mul_rpow (div_nonneg (Real.rpow_nonneg hC_pos.le _) hc_pos.le)
      (div_nonneg hΔ_nonneg hk_pos.le),
    Real.div_rpow (Real.rpow_nonneg hC_pos.le _) hc_pos.le,
    Real.div_rpow hΔ_nonneg hk_pos.le,
    ← Real.rpow_mul hC_pos.le, hβγ, Real.rpow_one] at hrpow_final
  have hc_pow :
      c ^ γ = (4 * A * B) ^ (((min p q : ℕ) : ℝ) / ((p + q + 2 : ℕ) : ℝ)) := by
    have hcsq : c ^ (2 : ℝ) = 4 * A * B := by
      rw [Real.rpow_two]
      dsimp [c]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hA_pos.le hB_pos.le)]
      ring
    have hγ_eq : γ = 2 * (((min p q : ℕ) : ℝ) / ((p + q + 2 : ℕ) : ℝ)) := by
      dsimp [γ]; ring
    rw [hγ_eq, Real.rpow_mul hc_pos.le, hcsq]
  have hγ_cast : γ = ((2 * (min p q : ℕ) : ℝ) / ((p + q + 2 : ℕ) : ℝ)) := by
    dsimp [γ]
  rw [hc_pow, hγ_cast] at hrpow_final
  exact hrpow_final

omit [InnerProductSpace ℝ E] in
private lemma exists_strictMono_succ_tendsto_of_mapClusterPt
    {x : ℕ → E} {xbar : E} (hxbar : MapClusterPt xbar atTop x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝 xbar) := by
  rw [mapClusterPt_iff_frequently] at hxbar
  have hstep : ∀ (n : ℕ) (r : ℝ), 0 < r → ∃ m > n, dist (x (m + 1)) xbar < r := by
    intro n r hr
    obtain ⟨k, hk_gt, hk_ball⟩ :=
      Filter.frequently_atTop.mp (hxbar (Metric.ball xbar r) (Metric.ball_mem_nhds xbar hr)) (n + 2)
    refine ⟨k - 1, by omega, ?_⟩
    have hk_eq : (k - 1) + 1 = k := by omega
    rw [hk_eq]
    exact Metric.mem_ball.mp hk_ball
  choose next hnext_gt hnext_dist using fun p : ℕ × ℕ ↦
    hstep p.1 (1 / ((p.2 : ℝ) + 1)) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (next (0, 0)) (fun j prev ↦ next (prev, j + 1))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun j ↦ hnext_gt (φ j, j + 1)
  have hφ_dist : ∀ j : ℕ, dist (x (φ j + 1)) xbar < 1 / ((j : ℝ) + 1) := by
    intro j
    cases j with
    | zero => exact hnext_dist (0, 0)
    | succ j => exact hnext_dist (φ j, j + 1)
  refine ⟨φ, hφ_strict, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun j hj ↦ (hφ_dist j).trans_le (le_trans ?_ hN.le)⟩
  gcongr

/-- Every cluster point of an HO-DC sequence is a stationary point of `dcObj f ψ g`. -/
theorem theorem2_limit_point_stationary {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) {xbar : E}
    (hxbar : MapClusterPt xbar atTop x) :
    IsStationaryPoint (dcObj f ψ g) xbar := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_succ_tendsto_of_mapClusterPt hxbar
  have hstep_zero := (theorem1_summable_and_tendsto h hMp hMq hx).2
  have hφ_step_zero : Tendsto (fun j ↦ x (φ j + 1) - x (φ j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hstep_zero.comp hφ_mono.tendsto_atTop)
  have hφ_prev_lim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xbar) := by
    simpa using hφ_lim.sub hφ_step_zero
  have hψ_xbar_ne_top : ψ xbar ≠ ⊤ :=
    h.hψ_dom_closed.mem_of_tendsto hφ_lim (Eventually.of_forall fun j ↦ hx.psi_ne_top (φ j + 1))
  have hψ_xbar_ne_bot : ψ xbar ≠ ⊥ := h.hψ_ne_bot xbar
  let η : ℕ → E →L[ℝ] ℝ :=
    fun j ↦ -fderiv ℝ (hoDcSmoothModel f g p q M_p M_q (x (φ j))) (x (φ j + 1))
  let ξ : E →L[ℝ] ℝ := -(fderiv ℝ f xbar - fderiv ℝ g xbar)
  have hη_mem : ∀ j, η j ∈ VariationalAnalysis.limitingSubdiff ψ (x (φ j + 1)) := by
    intro j
    have hm_fun : hoDcModel f ψ g p q M_p M_q (x (φ j)) =
        fun z ↦ ψ z + ((hoDcSmoothModel f g p q M_p M_q (x (φ j)) z : ℝ) : EReal) :=
      funext fun z ↦ by rw [hoDcModel_def, add_comm]
    have hm_cd : ContDiffAt ℝ 1 (hoDcSmoothModel f g p q M_p M_q (x (φ j))) (x (φ j + 1)) :=
      (contDiff_hoDcSmoothModel f g h.hp h.hq M_p M_q (x (φ j))).contDiffAt
    have hstat := hx.2.1 (φ j)
    rw [isStationaryPoint_iff, hm_fun,
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hm_cd, zero_sub] at hstat
    exact hstat
  have hη_lim : Tendsto η atTop (𝓝 ξ) := by
    have hcont := continuous_fderiv_hoDcSmoothModel_uncurry
      h.hp h.hq M_p M_q h.hf_contDiff h.hg_contDiff
    have hpair : Tendsto (fun j ↦ (x (φ j + 1), x (φ j))) atTop (𝓝 (xbar, xbar)) :=
      hφ_lim.prodMk_nhds hφ_prev_lim
    have hfd_self := fderiv_hoDcSmoothModel_self h.hp h.hq M_p M_q
      h.hf_contDiff.contDiffAt h.hg_contDiff.contDiffAt (x := xbar)
    simpa [η, ξ, hfd_self] using ((hcont.tendsto (xbar, xbar)).comp hpair).neg
  have hsub_ineq : ∀ (j : ℕ) (y : E), ψ y ≠ ⊤ →
      (ψ (x (φ j + 1))).toReal + η j (y - x (φ j + 1)) ≤ (ψ y).toReal := by
    intro j y hy
    have hmem_sub : η j ∈
        TauCeti.subdifferential (VariationalAnalysis.evalPairing E) ψ (x (φ j + 1)) := by
      rw [← VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph h.hψ_convex]
      exact hη_mem j
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (VariationalAnalysis.evalPairing E) hmem_sub hy
    simpa [VariationalAnalysis.evalPairing_apply] using hineq
  have hψ_val_lim : Tendsto (fun j ↦ (ψ (x (φ j + 1))).toReal) atTop (𝓝 (ψ xbar).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_xbar : (((ψ xbar).toReal - ε / 2 : ℝ) : EReal) < ψ xbar := by
      conv_rhs => rw [← EReal.coe_toReal hψ_xbar_ne_top hψ_xbar_ne_bot]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hev_lsc : ∀ᶠ j in atTop,
        (ψ xbar).toReal - ε / 2 < (ψ (x (φ j + 1))).toReal := by
      filter_upwards [hφ_lim.eventually (h.hψ_lsc xbar _ hlt_xbar)] with j hj
      rw [← EReal.coe_toReal (hx.psi_ne_top (φ j + 1)) (h.hψ_ne_bot _)] at hj
      exact EReal.coe_lt_coe_iff.mp hj
    have hpair_zero : Tendsto (fun j ↦ η j (xbar - x (φ j + 1))) atTop (𝓝 0) := by
      have hsub_zero : Tendsto (fun j ↦ xbar - x (φ j + 1)) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := xbar)).sub hφ_lim
      have hev := (isBoundedBilinearMap_apply.continuous.tendsto (ξ, (0 : E))).comp
        (hη_lim.prodMk_nhds hsub_zero)
      simpa only [Function.comp_def, map_zero] using hev
    have hev_upper : ∀ᶠ j in atTop,
        (ψ (x (φ j + 1))).toReal < (ψ xbar).toReal + ε / 2 := by
      filter_upwards [eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hpair_zero (ε / 2) (half_pos hε))] with j hj
      rw [Real.dist_eq, sub_zero] at hj
      have h1 := (abs_lt.mp hj).1
      have h2 := hsub_ineq j xbar hψ_xbar_ne_top
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_lsc.and hev_upper)
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hN j hj).1], by linarith [(hN j hj).2]⟩
  have hξ_sub : ξ ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing E) ψ xbar := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (VariationalAnalysis.evalPairing E) h.hψ_ne_bot hψ_xbar_ne_top]
    intro y hy
    have hpair : Tendsto (fun j ↦ η j (y - x (φ j + 1))) atTop (𝓝 (ξ (y - xbar))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (ξ, y - xbar)).comp
        (hη_lim.prodMk_nhds (tendsto_const_nhds.sub hφ_lim))
    simpa [VariationalAnalysis.evalPairing_apply] using
      le_of_tendsto (hψ_val_lim.add hpair) (Eventually.of_forall fun j ↦ hsub_ineq j y hy)
  rw [isStationaryPoint_dcObj_iff
    (h.hf_contDiff.contDiffAt.of_le (by exact_mod_cast h.hp))
    (h.hg_contDiff.contDiffAt.of_le (by exact_mod_cast h.hq)),
    VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph h.hψ_convex]
  exact hξ_sub

/-- On a proper Hilbert space, any bounded HO-DC sequence admits a subsequence converging to a
stationary point of `dcObj f ψ g`. -/
theorem theorem2_exists_subseq_converges_of_isBounded [ProperSpace E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hbdd : Bornology.IsBounded (Set.range x)) :
    ∃ xbar : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xbar) ∧
      IsStationaryPoint (dcObj f ψ g) xbar := by
  obtain ⟨xbar, _, φ, hφ_mono, hφ_lim⟩ :=
    hbdd.isCompact_closure.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  have hclust : MapClusterPt xbar atTop x := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    refine Filter.frequently_atTop.mpr fun N ↦ ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ_lim.eventually hs)
    let j := max M N
    have hj_ge : N ≤ φ j := (le_max_right M N).trans (hφ_mono.id_le j)
    exact ⟨φ j, hj_ge, hM j (le_max_left M N)⟩
  exact ⟨xbar, φ, hφ_mono, hφ_lim, theorem2_limit_point_stationary h hMp hMq hx hclust⟩

/-- On a proper Hilbert space, if `dcObj f ψ g` is coercive on `dom ψ`, then any HO-DC sequence
is bounded and admits a subsequence converging to a stationary point of `dcObj f ψ g`. -/
theorem theorem2_exists_subseq_converges_of_coercive [ProperSpace E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hcoercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y : E, ψ y ≠ ⊤ → R < ‖y‖ → M < (dcObj f ψ g y).toReal) :
    Bornology.IsBounded (Set.range x) ∧
      ∃ xbar : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xbar) ∧
        IsStationaryPoint (dcObj f ψ g) xbar := by
  obtain ⟨R, hR⟩ := hcoercive ((dcObj f ψ g (x 0)).toReal)
  have hbdd : Bornology.IsBounded (Set.range x) := by
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := max R 0)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    have hlt1 : (dcObj f ψ g (x 0)).toReal < (dcObj f ψ g (x k)).toReal :=
      hR (x k) (hx.psi_ne_top k) ((le_max_left R 0).trans_lt hgt)
    have hle2 : (dcObj f ψ g (x k)).toReal ≤ (dcObj f ψ g (x 0)).toReal :=
      (theorem1_antitone_dcObj h hMp hMq hx) (Nat.zero_le k)
    linarith
  exact ⟨hbdd, theorem2_exists_subseq_converges_of_isBounded h hMp hMq hx hbdd⟩

end GlobalRateAndConvergence

end Papers.arxiv_2401_05063
