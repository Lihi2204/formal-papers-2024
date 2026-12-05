module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon vom Dahl, Christian Kanzow, "An
   Inexact Regularized Proximal Newton Method without Line Search", arXiv:2404.02635,
   https://arxiv.org/abs/2404.02635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02635.Algorithm

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Global Convergence of Algorithm 1

Section 4 global convergence analysis of the inexact regularized proximal Newton method without
line search (IRPNM), following vom Dahl–Kanzow (`arXiv:2404.02635`).

## Main declarations

- `CompositeProblem.eventually_nhdsWithin_inexactCriterion`,
  `AlgorithmRun.Follows.eventually_nhdsWithin_inexactCriterion`: feasibility of the inexactness
  criterion near the exact subproblem minimizer `\overline x^k` inside `dom φ`.
- `CompositeProblem.norm_proxRes_bounds_of_inexact`, `AlgorithmRun.Follows.norm_proxRes_bounds`:
  two-sided comparison between `‖r(x^k)‖` and `‖d^k‖`.
- `AlgorithmRun.Follows.exists_segment_ared_sub_mul_pred`: second-order Taylor estimate for
  `ared_k - c pred_k`.
- `AlgorithmRun.Follows.infinite_not_isUnsuccessful`: infinitely many successful or highly
  successful steps when no iterate is stationary.
- `AlgorithmRun.Follows.liminf_norm_proxRes_eq_zero`: `liminf_{k → ∞} ‖r(x^k)‖ = 0` (in `EReal`).
- `AlgorithmRun.Follows.tendsto_norm_proxRes_of_uniformContinuousOn`: full convergence
  `‖r(x^k)‖ → 0` and stationarity of every accumulation point under uniform continuity of `∇f`
  along `{x^k}`.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- `Lemma 7`:
  `CompositeProblem.eventually_nhdsWithin_inexactCriterion`,
  `AlgorithmRun.Follows.eventually_nhdsWithin_inexactCriterion`.
- `Lemma 8`: `CompositeProblem.norm_proxRes_bounds_of_inexact`,
  `AlgorithmRun.Follows.norm_proxRes_bounds`.
- `Lemma 9`:
  `AlgorithmRun.Follows.exists_segment_ared_sub_mul_pred`.
- `Theorem 10`:
  `AlgorithmRun.Follows.infinite_not_isUnsuccessful`.
- `Theorem 11`:
  `AlgorithmRun.Follows.liminf_norm_proxRes_eq_zero`.
- Section 4 unnumbered theorem (uniform continuity of `∇f`):
  `AlgorithmRun.Follows.tendsto_norm_proxRes_of_uniformContinuousOn`.

## Formalization Notes

Because Algorithm 1 includes no stopping check when `r(x^k) = 0`, `Lemma 7`, `Theorem 11`, and
the uniform-continuity global convergence theorem require non-stationarity along the trajectory
(`∀ j ≤ k, P.proxRes (run.x j) ≠ 0`, respectively `∀ k, P.proxRes (run.x k) ≠ 0`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02635

section SubproblemGlobalLemmas

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- If `x ∈ dom φ` is not stationary and `α < 1`, `0 < θ`, `1 ≤ a`, `0 < μ`, then the subproblem
inexactness criterion holds for all `y ∈ dom φ` sufficiently close to the exact subproblem
minimizer `exactSubproblemSol a μ x`. -/
theorem CompositeProblem.eventually_nhdsWithin_inexactCriterion
    (hAss : AssumptionGeneral P Ω) {α θ a τ μ : ℝ}
    (hα : α < 1) (hθ : 0 < θ) (ha : 1 ≤ a) (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.domPhi) (hnstat : ¬ P.IsStationary x) :
    ∀ᶠ y in 𝓝[P.domPhi] P.exactSubproblemSol a μ x,
      P.InexactCriterion α θ a τ μ x y := by
  have hxΩ : x ∈ Ω := hAss.domPhi_subset_omega hx
  set xBar : EuclideanSpace ℝ (Fin n) := P.exactSubproblemSol a μ x
  have hxBar_dom : xBar ∈ P.domPhi := P.exactSubproblemSol_mem_domPhi hAss ha hμ hxΩ
  have hr_ne : P.proxRes x ≠ 0 := (P.isStationary_iff_proxRes_eq_zero hAss).not.mp hnstat
  have hr_pos : 0 < ‖P.proxRes x‖ := norm_pos_iff.mpr hr_ne
  set rhs : ℝ := θ * min ‖P.proxRes x‖ (‖P.proxRes x‖ ^ (1 + τ))
  have hrhs_pos : 0 < rhs := mul_pos hθ (lt_min hr_pos (Real.rpow_pos_of_pos hr_pos _))
  have hR_cont : ContinuousAt (fun y ↦ ‖P.subproblemRes a μ x y‖) xBar :=
    (P.continuous_subproblemRes hAss a μ x).norm.continuousAt
  have hR_zero : ‖P.subproblemRes a μ x xBar‖ = 0 := by
    rw [P.subproblemRes_exactSubproblemSol_eq_zero hAss ha hμ hxΩ, norm_zero]
  have hev1 : ∀ᶠ y in 𝓝 xBar, ‖P.subproblemRes a μ x y‖ ≤ rhs := by
    have hlt : ‖P.subproblemRes a μ x xBar‖ < rhs := by rwa [hR_zero]
    exact (hR_cont.eventually_lt continuousAt_const hlt).mono fun y hy ↦ hy.le
  have hfermat := P.exactSubproblemSol_fermat hAss ha hμ hxΩ
  have hsub_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hfermat
    (P.mem_domPhi_iff_ne_top.mp hx)
  rw [innerₗ_apply_apply] at hsub_ineq
  have hinner_id : ⟪x - xBar, -P.gradF x - (P.regG a μ x).toEuclideanLin (xBar - x)⟫_ℝ =
      ⟪P.gradF x, xBar - x⟫_ℝ + ⟪xBar - x, (P.regG a μ x).toEuclideanLin (xBar - x)⟫_ℝ := by
    rw [show x - xBar = -(xBar - x) by abel, inner_neg_left, inner_sub_right, inner_neg_right,
      real_inner_comm (xBar - x) (P.gradF x)]
    ring
  rw [hinner_id] at hsub_ineq
  have hxBar_ne : xBar ≠ x := by
    intro heq
    apply hr_ne
    calc P.proxRes x = P.subproblemRes a μ x x := (P.subproblemRes_self a μ x).symm
      _ = P.subproblemRes a μ x xBar := by rw [heq]
      _ = 0 := P.subproblemRes_exactSubproblemSol_eq_zero hAss ha hμ hxΩ
  have hnorm_pos : 0 < ‖xBar - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxBar_ne))
  have hG_lb := P.mul_norm_sq_le_inner_toEuclideanLin_regG hAss ha μ hxΩ (xBar - x)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (P.obj x).toReal - (P.regSubproblemObj a μ x y).toReal - (α * μ / 2) * ‖y - x‖ ^ 2
  have hg_pos : 0 < g xBar := by
    dsimp only [g]
    rw [P.toReal_obj_of_mem_domPhi hAss hx, P.toReal_regSubproblemObj hAss a μ hxΩ hxBar_dom]
    have hgap : 0 < ((1 - α) * μ / 2) * ‖xBar - x‖ ^ 2 := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα
      positivity
    linarith [hsub_ineq, hG_lb, hgap]
  have hg_cont : ContinuousOn g P.domPhi := by
    refine (continuousOn_const.sub (P.continuousOn_regSubproblemObj_toReal hAss a μ x)).sub ?_
    exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  have hev2 : ∀ᶠ y in 𝓝[P.domPhi] xBar, 0 < g y :=
    continuousWithinAt_const.eventually_lt (hg_cont.continuousWithinAt hxBar_dom) hg_pos
  filter_upwards [nhdsWithin_le_nhds hev1, hev2, self_mem_nhdsWithin] with y hy1 hy2 hy_dom
  refine ⟨hy1, ?_⟩
  have hq_nt : P.regSubproblemObj a μ x y ≠ ⊤ :=
    (P.regSubproblemObj_ne_top_iff hAss a μ hxΩ).mpr hy_dom
  have hq_nb : P.regSubproblemObj a μ x y ≠ ⊥ := P.regSubproblemObj_ne_bot hAss a μ hxΩ y
  have ho_nt : P.obj x ≠ ⊤ := (P.obj_ne_top_iff_mem_domPhi hAss).mpr hx
  have ho_nb : P.obj x ≠ ⊥ := P.obj_ne_bot hAss x
  rw [← EReal.coe_toReal hq_nt hq_nb, ← EReal.coe_toReal ho_nt ho_nb, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  dsimp only [g] at hy2
  linarith

/-- Two-sided comparison between the proximal residual norm `‖r(x)‖` and the trial step norm
`‖xHat - x‖` for any candidate satisfying the subproblem inexactness criterion at `x ∈ Ω` with
`1 ≤ a`, `0 ≤ θ < 1`, and `0 ≤ μ`. -/
theorem CompositeProblem.norm_proxRes_bounds_of_inexact
    (hAss : AssumptionGeneral P Ω) {α θ a τ μ : ℝ}
    (ha : 1 ≤ a) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hμ : 0 ≤ μ)
    {x xHat : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω)
    (hin : P.InexactCriterion α θ a τ μ x xHat) :
    μ / ((1 + ‖P.regG a μ x‖) * (1 + θ)) * ‖xHat - x‖ ≤ ‖P.proxRes x‖ ∧
      ‖P.proxRes x‖ ≤ (1 + ‖P.regG a μ x‖) / (1 - θ) * ‖xHat - x‖ := by
  set r : EuclideanSpace ℝ (Fin n) := P.proxRes x
  set R : EuclideanSpace ℝ (Fin n) := P.subproblemRes a μ x xHat
  set G : Matrix (Fin n) (Fin n) ℝ := P.regG a μ x
  set dVec : EuclideanSpace ℝ (Fin n) := xHat - x
  have hp_r : x - r = P.prox (x - P.gradF x) := by
    dsimp only [r]; rw [P.proxRes_def]; abel
  have hsub_r : r - P.gradF x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ (x - r) := by
    have h := (P.eq_prox_iff_mem_subdifferential hAss).mp hp_r
    rwa [show (x - P.gradF x) - (x - r) = r - P.gradF x by abel] at h
  have hp_R : xHat - R = P.prox (xHat - P.gradF x - G.toEuclideanLin dVec) := by
    dsimp only [R, G, dVec]; rw [P.subproblemRes_def]; abel
  have hsub_R : R - P.gradF x - G.toEuclideanLin dVec ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ (xHat - R) := by
    have h := (P.eq_prox_iff_mem_subdifferential hAss).mp hp_R
    rwa [show (xHat - P.gradF x - G.toEuclideanLin dVec) - (xHat - R) =
      R - P.gradF x - G.toEuclideanLin dVec by abel] at h
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ _) hsub_r hsub_R
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hdiff_pts : (xHat - R) - (x - r) = dVec - (R - r) := by dsimp only [dVec]; abel
  have hdiff_grad : (R - P.gradF x - G.toEuclideanLin dVec) - (r - P.gradF x) =
      (R - r) - G.toEuclideanLin dVec := by abel
  have hinner_mono : 0 ≤ ⟪(R - r) - G.toEuclideanLin dVec, dVec - (R - r)⟫_ℝ := by
    have hsub := sub_nonneg.mpr hmono
    rw [hdiff_pts, ← inner_sub_right, hdiff_grad, real_inner_comm] at hsub
    exact hsub
  have hid : ⟪(R - r) - G.toEuclideanLin dVec, dVec - (R - r)⟫_ℝ =
      -(‖R - r‖ ^ 2) - ⟪dVec, G.toEuclideanLin dVec⟫_ℝ +
        ⟪R - r, dVec + G.toEuclideanLin dVec⟫_ℝ := by
    have h1 : ⟪(R - r) - G.toEuclideanLin dVec, dVec - (R - r)⟫_ℝ =
        ⟪R - r, dVec - (R - r)⟫_ℝ - ⟪G.toEuclideanLin dVec, dVec - (R - r)⟫_ℝ :=
      inner_sub_left _ _ _
    have h2 : ⟪R - r, dVec - (R - r)⟫_ℝ = ⟪R - r, dVec⟫_ℝ - ‖R - r‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have h3 : ⟪G.toEuclideanLin dVec, dVec - (R - r)⟫_ℝ =
        ⟪dVec, G.toEuclideanLin dVec⟫_ℝ - ⟪R - r, G.toEuclideanLin dVec⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm (G.toEuclideanLin dVec) dVec,
        real_inner_comm (G.toEuclideanLin dVec) (R - r)]
    have h4 : ⟪R - r, dVec + G.toEuclideanLin dVec⟫_ℝ =
        ⟪R - r, dVec⟫_ℝ + ⟪R - r, G.toEuclideanLin dVec⟫_ℝ := inner_add_right _ _ _
    linarith
  have hrel : ‖R - r‖ ^ 2 + ⟪dVec, G.toEuclideanLin dVec⟫_ℝ ≤
      ⟪R - r, dVec + G.toEuclideanLin dVec⟫_ℝ := by
    linarith [hinner_mono, hid]
  have hGd_norm : ‖dVec + G.toEuclideanLin dVec‖ ≤ (1 + ‖G‖) * ‖dVec‖ := by
    have hGop : ‖G.toEuclideanLin dVec‖ ≤ ‖G‖ * ‖dVec‖ := by
      rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM G]
      exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) G).le_opNorm dVec
    calc ‖dVec + G.toEuclideanLin dVec‖
        ≤ ‖dVec‖ + ‖G.toEuclideanLin dVec‖ := norm_add_le _ _
      _ ≤ ‖dVec‖ + ‖G‖ * ‖dVec‖ := by linarith
      _ = (1 + ‖G‖) * ‖dVec‖ := by ring
  have hcs : ⟪R - r, dVec + G.toEuclideanLin dVec⟫_ℝ ≤ ‖R - r‖ * ((1 + ‖G‖) * ‖dVec‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hGd_norm (norm_nonneg _))
  have hR_bd : ‖R‖ ≤ θ * ‖r‖ :=
    hin.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hθ0)
  have hG_lb : μ * ‖dVec‖ ^ 2 ≤ ⟪dVec, G.toEuclideanLin dVec⟫_ℝ :=
    P.mul_norm_sq_le_inner_toEuclideanLin_regG hAss ha μ hxΩ dVec
  have hG_nn : 0 ≤ ⟪dVec, G.toEuclideanLin dVec⟫_ℝ :=
    (mul_nonneg hμ (sq_nonneg _)).trans hG_lb
  have hRr_le : ‖R - r‖ ≤ (1 + ‖G‖) * ‖dVec‖ := by
    have hsq : ‖R - r‖ * ‖R - r‖ ≤ ‖R - r‖ * ((1 + ‖G‖) * ‖dVec‖) := by
      calc ‖R - r‖ * ‖R - r‖ = ‖R - r‖ ^ 2 := by ring
        _ ≤ ‖R - r‖ ^ 2 + ⟪dVec, G.toEuclideanLin dVec⟫_ℝ := le_add_of_nonneg_right hG_nn
        _ ≤ ⟪R - r, dVec + G.toEuclideanLin dVec⟫_ℝ := hrel
        _ ≤ ‖R - r‖ * ((1 + ‖G‖) * ‖dVec‖) := hcs
    rcases eq_or_lt_of_le (norm_nonneg (R - r)) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (by positivity) (norm_nonneg _)
    · exact le_of_mul_le_mul_left hsq hpos
  have hupper : ‖r‖ ≤ (1 + ‖G‖) / (1 - θ) * ‖dVec‖ := by
    have htri : ‖r‖ ≤ ‖R - r‖ + ‖R‖ := by
      calc ‖r‖ = ‖R - (R - r)‖ := by abel_nf
        _ ≤ ‖R‖ + ‖R - r‖ := norm_sub_le _ _
        _ = ‖R - r‖ + ‖R‖ := add_comm _ _
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    rw [div_mul_eq_mul_div, le_div_iff₀ h1θ]
    linarith [htri, hRr_le, hR_bd]
  have hlower : μ / ((1 + ‖G‖) * (1 + θ)) * ‖dVec‖ ≤ ‖r‖ := by
    have hRr_tri : ‖R - r‖ ≤ (1 + θ) * ‖r‖ := by
      calc ‖R - r‖ ≤ ‖R‖ + ‖r‖ := norm_sub_le _ _
        _ ≤ θ * ‖r‖ + ‖r‖ := by linarith [hR_bd]
        _ = (1 + θ) * ‖r‖ := by ring
    have hmul : μ * ‖dVec‖ * ‖dVec‖ ≤ ((1 + ‖G‖) * (1 + θ) * ‖r‖) * ‖dVec‖ := by
      calc μ * ‖dVec‖ * ‖dVec‖ = μ * ‖dVec‖ ^ 2 := by ring
        _ ≤ ⟪dVec, G.toEuclideanLin dVec⟫_ℝ := hG_lb
        _ ≤ ‖R - r‖ ^ 2 + ⟪dVec, G.toEuclideanLin dVec⟫_ℝ := le_add_of_nonneg_left (sq_nonneg _)
        _ ≤ ⟪R - r, dVec + G.toEuclideanLin dVec⟫_ℝ := hrel
        _ ≤ ‖R - r‖ * ((1 + ‖G‖) * ‖dVec‖) := hcs
        _ ≤ ((1 + θ) * ‖r‖) * ((1 + ‖G‖) * ‖dVec‖) :=
            mul_le_mul_of_nonneg_right hRr_tri (mul_nonneg (by positivity) (norm_nonneg _))
        _ = ((1 + ‖G‖) * (1 + θ) * ‖r‖) * ‖dVec‖ := by ring
    have hden : 0 < (1 + ‖G‖) * (1 + θ) := mul_pos (by positivity) (by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    rcases eq_or_lt_of_le (norm_nonneg dVec) with hd0 | hdpos
    · rw [← hd0, mul_zero]
      exact mul_nonneg (norm_nonneg _) hden.le
    · have hred := le_of_mul_le_mul_right hmul hdpos
      linarith [hred]
  exact ⟨hlower, hupper⟩

end SubproblemGlobalLemmas

section AlgorithmGlobalConvergence

namespace AlgorithmRun.Follows

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {p : AlgorithmParams} {run : AlgorithmRun m n}

/-- At iteration `k`, if `r(x^j) ≠ 0` for all `j ≤ k`, then the subproblem inexactness criterion
holds in a neighborhood of the exact subproblem minimizer `\overline x^k` relative to `dom φ`. -/
theorem eventually_nhdsWithin_inexactCriterion
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    (k : ℕ) (hne : ∀ j ≤ k, P.proxRes (run.x j) ≠ 0) :
    ∀ᶠ y in 𝓝[P.domPhi] P.exactSubproblemSol p.a (run.mu k) (run.x k),
      P.InexactCriterion p.alpha p.theta p.a p.tau (run.mu k) (run.x k) y :=
  P.eventually_nhdsWithin_inexactCriterion hAss hpar.alpha_lt_one hpar.theta_pos hpar.one_le_a
    (hrun.mu_pos_of_forall_ne_zero hpar k hne) (hrun.x_mem_domPhi hAss k)
    ((P.isStationary_iff_proxRes_eq_zero hAss).not.mpr (hne k le_rfl))

/-- Two-sided comparison between the proximal residual norm `‖r(x^k)‖` and the trial step norm
`‖d^k‖` at every iteration `k : ℕ`. -/
theorem norm_proxRes_bounds
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p) (k : ℕ) :
    run.mu k / ((1 + ‖P.regG p.a (run.mu k) (run.x k)‖) * (1 + p.theta)) * ‖run.d k‖ ≤
        ‖P.proxRes (run.x k)‖ ∧
      ‖P.proxRes (run.x k)‖ ≤
        (1 + ‖P.regG p.a (run.mu k) (run.x k)‖) / (1 - p.theta) * ‖run.d k‖ :=
  P.norm_proxRes_bounds_of_inexact hAss hpar.one_le_a hpar.theta_pos.le hpar.theta_lt_one
    (hrun.mu_nonneg hpar k) (hrun.x_mem_omega hAss k) (hrun.inexact_step k)

/-- For any `c ≤ 1` and iteration `k : ℕ`, there exists `ξ ∈ [x^k, \hat x^k] ∩ dom φ` such that
`ared_k - c pred_k` is bounded below by `(1/2) ((1 - c) μ_k - ‖∇²f(ξ) - ∇²f(x^k)‖) ‖d^k‖²`. -/
theorem exists_segment_ared_sub_mul_pred
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    {c : ℝ} (hc : c ≤ 1) (k : ℕ) :
    ∃ ξ ∈ segment ℝ (run.x k) (run.xHat k), ξ ∈ P.domPhi ∧
      (1 / 2 : ℝ) * ((1 - c) * run.mu k - ‖P.hessFMat ξ - P.hessFMat (run.x k)‖) *
          ‖run.d k‖ ^ 2 ≤
        P.ared (run.x k) (run.xHat k) - c * P.pred (run.x k) (run.xHat k) := by
  have hx_dom : run.x k ∈ P.domPhi := hrun.x_mem_domPhi hAss k
  have hxHat_dom : run.xHat k ∈ P.domPhi := hrun.xHat_mem_domPhi hAss k
  have hxΩ : run.x k ∈ Ω := hAss.domPhi_subset_omega hx_dom
  have hseg_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • run.x k + t • run.xHat k ∈ P.domPhi := fun t ht ↦
    P.convex_domPhi hAss hx_dom hxHat_dom (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hseg_omega : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • run.x k + t • run.xHat k ∈ Ω := fun t ht ↦
    hAss.domPhi_subset_omega (hseg_dom t ht)
  obtain ⟨t, ht, htay⟩ := P.exists_segment_taylor_second hAss hseg_omega
  set ξ : EuclideanSpace ℝ (Fin n) := (1 - t) • run.x k + t • run.xHat k
  refine ⟨ξ, ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩,
    hseg_dom t ht, ?_⟩
  have hpred_ared : P.pred (run.x k) (run.xHat k) - P.ared (run.x k) (run.xHat k) =
      (1 / 2 : ℝ) *
        ⟪run.d k, (P.hessFMat ξ - P.hessFMat (run.x k)).toEuclideanLin (run.d k)⟫_ℝ := by
    have hared_eq : P.ared (run.x k) (run.xHat k) =
        (P.obj (run.x k)).toReal - (P.obj (run.xHat k)).toReal := by
      rw [P.ared_def, P.toReal_obj_of_mem_domPhi hAss hx_dom,
        P.toReal_obj_of_mem_domPhi hAss hxHat_dom, P.obj_eq_coe_of_mem_domPhi hAss hx_dom,
        P.obj_eq_coe_of_mem_domPhi hAss hxHat_dom, ← EReal.coe_sub, EReal.toReal_coe]
    have hpred_eq : P.pred (run.x k) (run.xHat k) =
        (P.obj (run.x k)).toReal - (P.quadSubproblemObj (run.x k) (run.xHat k)).toReal := by
      conv_lhs =>
        rw [P.pred_def, P.obj_eq_coe_of_mem_domPhi hAss hx_dom,
          ← EReal.coe_toReal ((P.quadSubproblemObj_ne_top_iff hAss hxΩ).mpr hxHat_dom)
            (P.quadSubproblemObj_ne_bot hAss hxΩ _),
          ← EReal.coe_sub, EReal.toReal_coe]
      rw [P.toReal_obj_of_mem_domPhi hAss hx_dom]
    rw [hpred_eq, hared_eq, P.toReal_obj_of_mem_domPhi hAss hxHat_dom,
      P.toReal_quadSubproblemObj hAss hxΩ hxHat_dom]
    have hlin : ⟪run.d k, (P.hessFMat ξ - P.hessFMat (run.x k)).toEuclideanLin (run.d k)⟫_ℝ =
        ⟪run.d k, (P.hessFMat ξ).toEuclideanLin (run.d k)⟫_ℝ -
          ⟪run.d k, (P.hessFMat (run.x k)).toEuclideanLin (run.d k)⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, map_sub, sub_apply,
        Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, inner_sub_right]
    rw [hlin]
    simp only [AlgorithmRun.d_def]
    linarith [htay]
  have hquad_bd : ⟪run.d k, (P.hessFMat ξ - P.hessFMat (run.x k)).toEuclideanLin (run.d k)⟫_ℝ ≤
      ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ * ‖run.d k‖ ^ 2 := by
    have hop : ‖(P.hessFMat ξ - P.hessFMat (run.x k)).toEuclideanLin (run.d k)‖ ≤
        ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ * ‖run.d k‖ := by
      rw [← Matrix.toEuclideanCLM_apply,
        ← Matrix.l2_opNorm_toEuclideanCLM (P.hessFMat ξ - P.hessFMat (run.x k))]
      exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) _).le_opNorm (run.d k)
    calc ⟪run.d k, (P.hessFMat ξ - P.hessFMat (run.x k)).toEuclideanLin (run.d k)⟫_ℝ
        ≤ ‖run.d k‖ * ‖(P.hessFMat ξ - P.hessFMat (run.x k)).toEuclideanLin (run.d k)‖ :=
            real_inner_le_norm _ _
      _ ≤ ‖run.d k‖ * (‖P.hessFMat ξ - P.hessFMat (run.x k)‖ * ‖run.d k‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ * ‖run.d k‖ ^ 2 := by ring
  have hpred_lb : (run.mu k / 2) * ‖run.d k‖ ^ 2 ≤ P.pred (run.x k) (run.xHat k) :=
    P.le_pred_of_inexact hAss hpar.one_le_a hpar.alpha_pos.le (hrun.mu_nonneg hpar k)
      hx_dom (hrun.inexact_step k)
  have h1c_pred : (1 - c) * ((run.mu k / 2) * ‖run.d k‖ ^ 2) ≤
      (1 - c) * P.pred (run.x k) (run.xHat k) :=
    mul_le_mul_of_nonneg_left hpred_lb (sub_nonneg.mpr hc)
  have hdiff_le : P.pred (run.x k) (run.xHat k) - P.ared (run.x k) (run.xHat k) ≤
      (1 / 2 : ℝ) * ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ * ‖run.d k‖ ^ 2 := by
    linarith [hpred_ared, hquad_bd]
  linarith [h1c_pred, hdiff_le]

private lemma d_ne_zero_of_proxRes_ne_zero
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    {k : ℕ} (hk : P.proxRes (run.x k) ≠ 0) : run.d k ≠ 0 := by
  intro hd
  have hup := (hrun.norm_proxRes_bounds hAss hpar k).2
  rw [hd, norm_zero, mul_zero] at hup
  exact hk (norm_eq_zero.mp (le_antisymm hup (norm_nonneg _)))

private lemma not_isUnsuccessful_of_sufficient_mu
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    {k : ℕ} (hr_ne : P.proxRes (run.x k) ≠ 0)
    (hH_bd : p.pMin * (1 + ‖P.regH p.a (run.x k)‖) < (1 / 2 - p.pMin) * run.mu k)
    (hhess_bd : ∀ ξ ∈ segment ℝ (run.x k) (run.xHat k), ξ ∈ P.domPhi →
      ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ < (1 - p.c1) * run.mu k) :
    ¬ IsUnsuccessful P p run k := by
  have hd_ne : run.d k ≠ 0 := d_ne_zero_of_proxRes_ne_zero hAss hpar hrun hr_ne
  have hd_pos : 0 < ‖run.d k‖ := norm_pos_iff.mpr hd_ne
  have hmu_nn : 0 ≤ run.mu k := hrun.mu_nonneg hpar k
  have hpMin : 0 < p.pMin := hpar.pMin_pos
  have hmu_pos : 0 < run.mu k := by
    have hhalf : 0 < 1 / 2 - p.pMin := sub_pos.mpr hpar.pMin_lt_half
    have hpos_lhs : 0 < p.pMin * (1 + ‖P.regH p.a (run.x k)‖) := by positivity
    exact pos_of_mul_pos_right (hpos_lhs.trans hH_bd) hhalf.le
  have hpred_pos : 0 < P.pred (run.x k) (run.xHat k) :=
    P.pred_pos_of_not_isStationary hAss hpar.theta_lt_one hpar.one_le_a hpar.alpha_pos.le
      hmu_pos (hrun.x_mem_domPhi hAss k) (hrun.inexact_step k)
      ((P.isStationary_iff_proxRes_eq_zero hAss).not.mpr hr_ne)
  obtain ⟨ξ, hξ_seg, hξ_dom, hared_pred⟩ :=
    hrun.exists_segment_ared_sub_mul_pred hAss hpar hpar.c1_lt_one.le k
  have hdiff_pos : 0 < (1 - p.c1) * run.mu k - ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ :=
    sub_pos.mpr (hhess_bd ξ hξ_seg hξ_dom)
  have hared_gt : 0 < P.ared (run.x k) (run.xHat k) - p.c1 * P.pred (run.x k) (run.xHat k) := by
    have hsq : 0 < ‖run.d k‖ ^ 2 := sq_pos_of_pos hd_pos
    have hlhs : 0 < (1 / 2 : ℝ) * ((1 - p.c1) * run.mu k -
        ‖P.hessFMat ξ - P.hessFMat (run.x k)‖) * ‖run.d k‖ ^ 2 := by positivity
    exact hlhs.trans_le hared_pred
  have hrho_gt : p.c1 < P.rho (run.x k) (run.xHat k) := by
    rw [P.rho_def, lt_div_iff₀ hpred_pos]
    linarith [hared_gt]
  have hpred_gt : p.pMin * (1 - p.theta) * ‖run.d k‖ *
      min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) <
      P.pred (run.x k) (run.xHat k) := by
    have hup := (hrun.norm_proxRes_bounds hAss hpar k).2
    have h1θ : 0 < 1 - p.theta := sub_pos.mpr hpar.theta_lt_one
    have hG_le : ‖P.regG p.a (run.mu k) (run.x k)‖ ≤ ‖P.regH p.a (run.x k)‖ + run.mu k :=
      P.norm_regG_le p.a hmu_nn (run.x k)
    have hr_le : (1 - p.theta) * ‖P.proxRes (run.x k)‖ ≤
        (1 + ‖P.regH p.a (run.x k)‖ + run.mu k) * ‖run.d k‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1θ] at hup
      have h1 : (1 + ‖P.regG p.a (run.mu k) (run.x k)‖) * ‖run.d k‖ ≤
          (1 + ‖P.regH p.a (run.x k)‖ + run.mu k) * ‖run.d k‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hG_le]) hd_pos.le
      linarith [hup, h1]
    have hp_lt : p.pMin * (1 + ‖P.regH p.a (run.x k)‖ + run.mu k) < run.mu k / 2 := by
      linarith [hH_bd]
    have hmin_le : min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) ≤
        ‖P.proxRes (run.x k)‖ := min_le_left _ _
    have hpred_lb : (run.mu k / 2) * ‖run.d k‖ ^ 2 ≤ P.pred (run.x k) (run.xHat k) :=
      P.le_pred_of_inexact hAss hpar.one_le_a hpar.alpha_pos.le hmu_nn
        (hrun.x_mem_domPhi hAss k) (hrun.inexact_step k)
    calc p.pMin * (1 - p.theta) * ‖run.d k‖ *
          min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa)
        ≤ p.pMin * (1 - p.theta) * ‖run.d k‖ * ‖P.proxRes (run.x k)‖ :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
      _ = (p.pMin * ‖run.d k‖) * ((1 - p.theta) * ‖P.proxRes (run.x k)‖) := by ring
      _ ≤ (p.pMin * ‖run.d k‖) * ((1 + ‖P.regH p.a (run.x k)‖ + run.mu k) * ‖run.d k‖) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = (p.pMin * (1 + ‖P.regH p.a (run.x k)‖ + run.mu k)) * ‖run.d k‖ ^ 2 := by ring
      _ < (run.mu k / 2) * ‖run.d k‖ ^ 2 :=
          mul_lt_mul_of_pos_right hp_lt (sq_pos_of_pos hd_pos)
      _ ≤ P.pred (run.x k) (run.xHat k) := hpred_lb
  rw [isUnsuccessful_iff, not_or]
  exact ⟨not_le.mpr hpred_gt, not_le.mpr hrho_gt⟩

/-- If `r(x^k) ≠ 0` for all `k : ℕ`, then infinitely many iterations are successful or highly
successful. -/
theorem infinite_not_isUnsuccessful
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) :
    {k : ℕ | ¬ IsUnsuccessful P p run k}.Infinite := by
  by_contra hfin
  obtain ⟨K, hK⟩ := (Set.not_infinite.mp hfin).bddAbove
  set k₀ : ℕ := K + 1
  have huns : ∀ k, k₀ ≤ k → IsUnsuccessful P p run k := fun k hk ↦ by
    by_contra hnot
    have hle := hK hnot
    omega
  have hx_eq : ∀ k, k₀ ≤ k → run.x k = run.x k₀ := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, (hrun.unsuccessful_step_prop hpar (huns (k₀ + d) (Nat.le_add_right _ _))).1,
        ih (Nat.le_add_right _ _)]
  have hmu_eq : ∀ k, k₀ ≤ k → run.mu k = p.sigma2 ^ (k - k₀) * run.mu k₀ := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, (hrun.unsuccessful_step_prop hpar
        (huns (k₀ + d) (Nat.le_add_right _ _))).2.2.2, ih (Nat.le_add_right _ _), pow_succ']
      ring
  have hmu0_pos : 0 < run.mu k₀ :=
    hrun.mu_pos_of_forall_ne_zero hpar k₀ (fun j _ ↦ hnonstat j)
  have hmu_ge : ∀ k, k₀ ≤ k → run.mu k₀ ≤ run.mu k := by
    intro k hk
    rw [hmu_eq k hk]
    have hpow : 1 ≤ p.sigma2 ^ (k - k₀) := one_le_pow₀ hpar.one_lt_sigma2.le
    nlinarith [hmu0_pos]
  have hmu_tendsto : Tendsto run.mu atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ p.sigma2 ^ (k - k₀) * run.mu k₀) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt hpar.one_lt_sigma2).comp
        (tendsto_sub_atTop_nat k₀)).atTop_mul_const hmu0_pos
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (hmu_eq k hk).symm
  set H0 : ℝ := ‖P.regH p.a (run.x k₀)‖
  set r0 : ℝ := ‖P.proxRes (run.x k₀)‖
  set dBar : ℝ := ((1 + H0) / run.mu k₀ + 1) * (1 + p.theta) * r0
  have hdBar_nn : 0 ≤ dBar := by
    have h0 : 0 ≤ H0 := norm_nonneg _
    have hr0 : 0 ≤ r0 := norm_nonneg _
    have hθ : 0 < 1 + p.theta := by linarith [hpar.theta_pos]
    positivity
  have hd_bd : ∀ k, k₀ ≤ k → ‖run.d k‖ ≤ dBar := by
    intro k hk
    have hlow := (hrun.norm_proxRes_bounds hAss hpar k).1
    rw [hx_eq k hk] at hlow
    have hG_le : ‖P.regG p.a (run.mu k) (run.x k₀)‖ ≤ H0 + run.mu k :=
      P.norm_regG_le p.a (hrun.mu_nonneg hpar k) (run.x k₀)
    have hmu_k : 0 < run.mu k := hmu0_pos.trans_le (hmu_ge k hk)
    have hden_pos : 0 < (1 + ‖P.regG p.a (run.mu k) (run.x k₀)‖) * (1 + p.theta) := by
      have : 0 < 1 + p.theta := by linarith [hpar.theta_pos]
      positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos] at hlow
    have h1 : (1 + ‖P.regG p.a (run.mu k) (run.x k₀)‖) * (1 + p.theta) * r0 ≤
        (1 + H0 + run.mu k) * (1 + p.theta) * r0 := by
      have h0 : 0 ≤ (1 + p.theta) * r0 :=
        mul_nonneg (by linarith [hpar.theta_pos]) (norm_nonneg _)
      nlinarith [hG_le, h0]
    have h2 : run.mu k * ‖run.d k‖ ≤ (1 + H0 + run.mu k) * (1 + p.theta) * r0 := by
      have hcomm : r0 * ((1 + ‖P.regG p.a (run.mu k) (run.x k₀)‖) * (1 + p.theta)) =
          (1 + ‖P.regG p.a (run.mu k) (run.x k₀)‖) * (1 + p.theta) * r0 := by ring
      linarith [hlow, h1, hcomm]
    have hdiv : (1 + H0 + run.mu k) / run.mu k ≤ (1 + H0) / run.mu k₀ + 1 := by
      rw [add_div, div_self hmu_k.ne']
      have h10 : 0 ≤ 1 + H0 := by positivity
      exact add_le_add (div_le_div_of_nonneg_left h10 hmu0_pos (hmu_ge k hk)) le_rfl
    calc ‖run.d k‖ = (run.mu k * ‖run.d k‖) / run.mu k := by field_simp [hmu_k.ne']
      _ ≤ ((1 + H0 + run.mu k) * (1 + p.theta) * r0) / run.mu k :=
          div_le_div_of_nonneg_right h2 hmu_k.le
      _ = ((1 + H0 + run.mu k) / run.mu k) * (1 + p.theta) * r0 := by ring
      _ ≤ ((1 + H0) / run.mu k₀ + 1) * (1 + p.theta) * r0 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdiv (by linarith [hpar.theta_pos])) (by positivity)
  set Kset : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall (run.x k₀) dBar ∩ Ω
  have hKset_compact : IsCompact Kset :=
    (isCompact_closedBall (run.x k₀) dBar).inter_right hAss.omega_closed
  obtain ⟨MF, hMF⟩ := hKset_compact.exists_bound_of_continuousOn
    ((P.continuousOn_hessFMat_omega hAss).mono Set.inter_subset_right)
  have hMF_nn : 0 ≤ MF := by
    have hx0_mem : run.x k₀ ∈ Kset :=
      ⟨Metric.mem_closedBall_self hdBar_nn, hrun.x_mem_omega hAss k₀⟩
    exact (norm_nonneg _).trans (hMF (run.x k₀) hx0_mem)
  have hhalf_pos : 0 < 1 / 2 - p.pMin := sub_pos.mpr hpar.pMin_lt_half
  have h1c_pos : 0 < 1 - p.c1 := sub_pos.mpr hpar.c1_lt_one
  set M_req : ℝ :=
    max ((p.pMin * (1 + H0)) / (1 / 2 - p.pMin) + 1) ((2 * MF + 1) / (1 - p.c1))
  obtain ⟨N_mu, hN_mu⟩ :=
    eventually_atTop.mp ((eventually_ge_atTop k₀).and (hmu_tendsto.eventually_ge_atTop M_req))
  set k : ℕ := max k₀ N_mu
  obtain ⟨hk_ge, hmu_large⟩ := hN_mu k (le_max_right _ _)
  have hH_bd : p.pMin * (1 + ‖P.regH p.a (run.x k)‖) < (1 / 2 - p.pMin) * run.mu k := by
    rw [hx_eq k hk_ge]
    have h1_le : (p.pMin * (1 + H0)) / (1 / 2 - p.pMin) + 1 ≤ run.mu k :=
      (le_max_left _ _).trans hmu_large
    have h1 : (p.pMin * (1 + H0)) / (1 / 2 - p.pMin) < run.mu k := by linarith
    exact ((div_lt_iff₀ hhalf_pos).mp h1).trans_eq (mul_comm _ _)
  have hhess_bd : ∀ ξ ∈ segment ℝ (run.x k) (run.xHat k), ξ ∈ P.domPhi →
      ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ < (1 - p.c1) * run.mu k := by
    intro ξ hξ_seg hξ_dom
    have hξ_dist : ‖ξ - run.x k₀‖ ≤ dBar := by
      rw [← hx_eq k hk_ge]
      calc ‖ξ - run.x k‖ ≤ ‖run.xHat k - run.x k‖ := by
            rcases hξ_seg with ⟨a, b, ha, hb, hab, rfl⟩
            rw [show (a • run.x k + b • run.xHat k) - run.x k = b • (run.xHat k - run.x k) by
              calc (a • run.x k + b • run.xHat k) - run.x k
                  = (a • run.x k + b • run.xHat k) - (a + b) • run.x k := by rw [hab, one_smul]
                _ = b • (run.xHat k - run.x k) := by module,
              norm_smul, Real.norm_of_nonneg hb]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        _ = ‖run.d k‖ := rfl
        _ ≤ dBar := hd_bd k hk_ge
    have hξ_mem : ξ ∈ Kset := ⟨Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hξ_dist),
      hAss.domPhi_subset_omega hξ_dom⟩
    have hx_mem : run.x k ∈ Kset := by
      rw [hx_eq k hk_ge]
      exact ⟨Metric.mem_closedBall_self hdBar_nn, hrun.x_mem_omega hAss k₀⟩
    have h2 : ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ ≤ 2 * MF := by
      calc ‖P.hessFMat ξ - P.hessFMat (run.x k)‖
          ≤ ‖P.hessFMat ξ‖ + ‖P.hessFMat (run.x k)‖ := norm_sub_le _ _
        _ ≤ MF + MF := add_le_add (hMF ξ hξ_mem) (hMF (run.x k) hx_mem)
        _ = 2 * MF := by ring
    have h3 : (2 * MF + 1) / (1 - p.c1) ≤ run.mu k :=
      (le_max_right _ _).trans hmu_large
    have h4 : 2 * MF < (1 - p.c1) * run.mu k := by
      have := (div_le_iff₀ h1c_pos).mp h3
      linarith
    exact h2.trans_lt h4
  exact not_isUnsuccessful_of_sufficient_mu hAss hpar hrun (hnonstat k) hH_bd hhess_bd
    (huns k hk_ge)

private lemma step_decrease_bound
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    {ε : ℝ} (l : ℕ)
    (hmin : ε ≤ min ‖P.proxRes (run.x l)‖ (‖P.proxRes (run.x l)‖ ^ p.kappa)) :
    p.c1 * p.pMin * (1 - p.theta) * ε * ‖run.x (l + 1) - run.x l‖ ≤
      (P.obj (run.x l)).toReal - (P.obj (run.x (l + 1))).toReal := by
  by_cases hl : IsUnsuccessful P p run l
  · rw [hrun.x_succ_of_unsuccessful l hl, sub_self, norm_zero, mul_zero, sub_self]
  · have hx_succ := hrun.x_succ_of_not_unsuccessful l hl
    have hl' := hl
    rw [isUnsuccessful_iff, not_or] at hl'
    have hmin_nn : 0 ≤ p.pMin * (1 - p.theta) * ‖run.d l‖ *
        min ‖P.proxRes (run.x l)‖ (‖P.proxRes (run.x l)‖ ^ p.kappa) := by
      have h1 : 0 ≤ 1 - p.theta := sub_nonneg.mpr hpar.theta_lt_one.le
      have h2 : 0 ≤ min ‖P.proxRes (run.x l)‖ (‖P.proxRes (run.x l)‖ ^ p.kappa) :=
        le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      exact mul_nonneg (mul_nonneg (mul_nonneg hpar.pMin_pos.le h1) (norm_nonneg _)) h2
    have hpred_gt : p.pMin * (1 - p.theta) * ‖run.d l‖ *
        min ‖P.proxRes (run.x l)‖ (‖P.proxRes (run.x l)‖ ^ p.kappa) <
        P.pred (run.x l) (run.xHat l) := lt_of_not_ge hl'.1
    have hpred_pos : 0 < P.pred (run.x l) (run.xHat l) := lt_of_le_of_lt hmin_nn hpred_gt
    have hrho_gt : p.c1 < P.rho (run.x l) (run.xHat l) := lt_of_not_ge hl'.2
    rw [P.rho_def, lt_div_iff₀ hpred_pos] at hrho_gt
    have hx_dom := hrun.x_mem_domPhi hAss l
    have hxHat_dom := hrun.xHat_mem_domPhi hAss l
    have hared_eq : P.ared (run.x l) (run.xHat l) =
        (P.obj (run.x l)).toReal - (P.obj (run.xHat l)).toReal := by
      rw [P.ared_def, P.toReal_obj_of_mem_domPhi hAss hx_dom,
        P.toReal_obj_of_mem_domPhi hAss hxHat_dom, P.obj_eq_coe_of_mem_domPhi hAss hx_dom,
        P.obj_eq_coe_of_mem_domPhi hAss hxHat_dom, ← EReal.coe_sub, EReal.toReal_coe]
    have hc_prod : p.c1 * p.pMin * (1 - p.theta) * ‖run.d l‖ * ε ≤
        p.c1 * P.pred (run.x l) (run.xHat l) := by
      have h1 : p.pMin * (1 - p.theta) * ‖run.d l‖ * ε ≤
          p.pMin * (1 - p.theta) * ‖run.d l‖ *
            min ‖P.proxRes (run.x l)‖ (‖P.proxRes (run.x l)‖ ^ p.kappa) := by
        have hnn : 0 ≤ p.pMin * (1 - p.theta) * ‖run.d l‖ :=
          mul_nonneg (mul_nonneg hpar.pMin_pos.le (sub_nonneg.mpr hpar.theta_lt_one.le))
            (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hmin hnn
      calc p.c1 * p.pMin * (1 - p.theta) * ‖run.d l‖ * ε
          = p.c1 * (p.pMin * (1 - p.theta) * ‖run.d l‖ * ε) := by ring
        _ ≤ p.c1 * (p.pMin * (1 - p.theta) * ‖run.d l‖ *
              min ‖P.proxRes (run.x l)‖ (‖P.proxRes (run.x l)‖ ^ p.kappa)) :=
            mul_le_mul_of_nonneg_left h1 hpar.c1_pos.le
        _ ≤ p.c1 * P.pred (run.x l) (run.xHat l) :=
            mul_le_mul_of_nonneg_left hpred_gt.le hpar.c1_pos.le
    rw [hx_succ]
    change _ ≤ (P.obj (run.x l)).toReal - (P.obj (run.xHat l)).toReal
    rw [← hared_eq]
    rw [AlgorithmRun.d_def] at hc_prod
    linarith [hrho_gt, hc_prod]

/-- Global `liminf` stationarity: if `r(x^k) ≠ 0` for all `k : ℕ`, then
`liminf_{k → ∞} ‖r(x^k)‖ = 0` in `EReal`. -/
theorem liminf_norm_proxRes_eq_zero
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) :
    Filter.liminf (fun k ↦ (‖P.proxRes (run.x k)‖ : EReal)) atTop = 0 := by
  by_contra hlim
  have hK_fin : (KSet P p run).Finite := by
    by_contra hK_inf
    exact hlim (((hrun.tfae_KSet_infinite hpar hnonstat).out 1 3).mp hK_inf)
  obtain ⟨kBar, hkBar⟩ := hK_fin.bddAbove
  have hrBar_const : ∀ k, kBar ≤ k → run.rBar k = run.rBar kBar := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      have hk_not : kBar + d + 1 ∉ KSet P p run := fun hmem ↦ by
        have := hkBar hmem; omega
      rw [succ_mem_KSet_iff, not_le] at hk_not
      rw [← add_assoc, hrun.rBar_succ_of_gt (kBar + d) hk_not, ih (Nat.le_add_right _ _)]
  have hrBar_pos : 0 < run.rBar kBar :=
    hrun.rBar_pos_of_forall_ne_zero kBar (fun j _ ↦ hnonstat j)
  have hge_kBar : ∀ k, kBar ≤ k → p.eta * run.rBar kBar < ‖P.proxRes (run.x k)‖ := by
    intro k hk
    rw [← hrBar_const k hk]
    exact hrun.eta_mul_rBar_lt_norm_proxRes hpar k (fun j _ ↦ hnonstat j)
  let prefixMin : ℕ → ℝ := Nat.rec (p.eta * run.rBar kBar)
    fun n prev ↦ min prev ‖P.proxRes (run.x n)‖
  have hprefix_pos : ∀ N, 0 < prefixMin N := by
    intro N
    induction N with
    | zero => exact mul_pos hpar.eta_pos hrBar_pos
    | succ n ih => exact lt_min ih (norm_pos_iff.mpr (hnonstat n))
  have hprefix_le : ∀ N k, k < N → prefixMin N ≤ ‖P.proxRes (run.x k)‖ := by
    intro N
    induction N with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
      · exact (min_le_left _ _).trans (ih k hk_lt)
      · exact min_le_right _ _
  have hprefix_tail : ∀ N, prefixMin N ≤ p.eta * run.rBar kBar := by
    intro N
    induction N with
    | zero => exact le_rfl
    | succ n ih => exact (min_le_left _ _).trans ih
  set ε₀ : ℝ := prefixMin kBar
  have hε₀_pos : 0 < ε₀ := hprefix_pos kBar
  have hε₀_le : ∀ k : ℕ, ε₀ ≤ ‖P.proxRes (run.x k)‖ := by
    intro k
    rcases lt_or_ge k kBar with hlt | hge
    · exact hprefix_le kBar k hlt
    · exact (hprefix_tail kBar).trans (hge_kBar k hge).le
  set ε : ℝ := min ε₀ (ε₀ ^ p.kappa)
  have hε_pos : 0 < ε := lt_min hε₀_pos (Real.rpow_pos_of_pos hε₀_pos _)
  have hε_le : ∀ k : ℕ, ε ≤ min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) := by
    intro k
    exact le_min ((min_le_left _ _).trans (hε₀_le k))
      ((min_le_right _ _).trans (Real.rpow_le_rpow hε₀_pos.le (hε₀_le k)
        (by linarith [hpar.delta_pos, hpar.one_add_delta_lt_kappa])))
  set C : ℝ := p.c1 * p.pMin * (1 - p.theta) * ε
  have hC_pos : 0 < C := by
    have h1θ : 0 < 1 - p.theta := sub_pos.mpr hpar.theta_lt_one
    exact mul_pos (mul_pos (mul_pos hpar.c1_pos hpar.pMin_pos) h1θ) hε_pos
  obtain ⟨M_obj, hM_obj⟩ := hAss.bddBelow_obj
  have hsum_range : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ‖run.x (k + 1) - run.x k‖ ≤
        ((P.obj (run.x 0)).toReal - M_obj) / C := by
    intro N
    have h1 : C * ∑ k ∈ Finset.range N, ‖run.x (k + 1) - run.x k‖ ≤
        ∑ k ∈ Finset.range N, ((P.obj (run.x k)).toReal - (P.obj (run.x (k + 1))).toReal) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ step_decrease_bound hAss hpar hrun k (hε_le k)
    have htel : ∑ k ∈ Finset.range N,
        ((P.obj (run.x k)).toReal - (P.obj (run.x (k + 1))).toReal) =
        (P.obj (run.x 0)).toReal - (P.obj (run.x N)).toReal :=
      Finset.sum_range_sub' (fun k ↦ (P.obj (run.x k)).toReal) N
    have hMN : M_obj ≤ (P.obj (run.x N)).toReal := by
      have hnt := (P.obj_ne_top_iff_mem_domPhi hAss).mpr (hrun.x_mem_domPhi hAss N)
      have hnb := P.obj_ne_bot hAss (run.x N)
      have hle := hM_obj (run.x N)
      rwa [← EReal.coe_toReal hnt hnb, EReal.coe_le_coe_iff] at hle
    rw [htel] at h1
    rw [le_div_iff₀ hC_pos, mul_comm]
    linarith
  have hsummable : Summable (fun k ↦ dist (run.x k) (run.x (k + 1))) := by
    have hfun : (fun k ↦ dist (run.x k) (run.x (k + 1))) =
        fun k ↦ ‖run.x (k + 1) - run.x k‖ := by
      ext k; rw [dist_comm, dist_eq_norm]
    rw [hfun]
    exact summable_of_sum_range_le (fun k ↦ norm_nonneg _) hsum_range
  obtain ⟨xBar, hx_tendsto⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsummable)
  have hxBar_omega : xBar ∈ Ω :=
    hAss.omega_closed.mem_of_tendsto hx_tendsto
      (Eventually.of_forall fun k ↦ hrun.x_mem_omega hAss k)
  have hd_S : Tendsto (fun k ↦ ‖run.d k‖)
      (atTop ⊓ Filter.principal {k : ℕ | ¬ IsUnsuccessful P p run k}) (𝓝 0) := by
    have hstep0 : Tendsto (fun k ↦ ‖run.x (k + 1) - run.x k‖) atTop (𝓝 0) := by
      have h0 := hsummable.tendsto_atTop_zero
      refine h0.congr fun k ↦ ?_
      rw [dist_comm, dist_eq_norm]
    refine (hstep0.mono_left inf_le_left).congr' ?_
    change ∀ᶠ k in atTop ⊓ Filter.principal {k : ℕ | ¬ IsUnsuccessful P p run k},
      ‖run.x (k + 1) - run.x k‖ = ‖run.d k‖
    rw [Filter.eventually_inf_principal]
    exact Eventually.of_forall fun k hk ↦ by
      rw [hrun.x_succ_of_not_unsuccessful k hk, AlgorithmRun.d_def]
  have hH_tendsto : Tendsto (fun k ↦ P.regH p.a (run.x k)) atTop
      (𝓝 (P.regH p.a xBar)) := by
    have hhessF : Tendsto (fun k ↦ P.hessFMat (run.x k)) atTop (𝓝 (P.hessFMat xBar)) :=
      (P.continuousAt_hessFMat_of_mem_omega hAss hxBar_omega).tendsto.comp hx_tendsto
    have hhessPsi : Tendsto (fun k ↦ P.hessPsiMat (P.affineMap (run.x k))) atTop
        (𝓝 (P.hessPsiMat (P.affineMap xBar))) :=
      (P.continuousAt_hessPsiMat_of_mem_omega hAss hxBar_omega).tendsto.comp
        (P.continuous_affineMap.continuousAt.tendsto.comp hx_tendsto)
    have hlam : Tendsto (fun k ↦ P.regLambda p.a (run.x k)) atTop (𝓝 (P.regLambda p.a xBar)) := by
      by_cases hm : m = 0
      · subst hm
        have hconst : ∀ z, P.regLambda p.a z = 0 := fun z ↦ by
          rw [CompositeProblem.regLambda_def, Matrix.minEigenvalue_def]
          have he : IsEmpty {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} :=
            ⟨fun ⟨v, hv⟩ ↦ by simp at hv⟩
          have hr : Set.range (fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦
              v.1 ⬝ᵥ (P.hessPsiMat (P.affineMap z) *ᵥ v.1)) = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨v, _⟩ ↦ he.false v
          rw [hr, Real.sInf_empty]
          simp
        simp_rw [hconst]
        exact tendsto_const_nhds
      · have : NeZero m := ⟨hm⟩
        simp_rw [CompositeProblem.regLambda_def]
        exact tendsto_const_nhds.mul
          ((continuous_const.max (Matrix.continuous_minEigenvalue.neg)).continuousAt.tendsto.comp
            hhessPsi)
    simp_rw [CompositeProblem.regH_def]
    exact hhessF.add (hlam.smul tendsto_const_nhds)
  have hH_norm_tendsto : Tendsto (fun k ↦ ‖P.regH p.a (run.x k)‖) atTop
      (𝓝 ‖P.regH p.a xBar‖) := hH_tendsto.norm
  obtain ⟨N_H, hN_H⟩ :=
    (Metric.tendsto_nhds.mp hH_norm_tendsto 1 zero_lt_one).exists_forall_of_atTop
  have hH_bd_tail : ∀ k, N_H ≤ k → ‖P.regH p.a (run.x k)‖ ≤ ‖P.regH p.a xBar‖ + 1 := by
    intro k hk
    have hd := hN_H k hk
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  set MH_pref : ℝ := Finset.sup' (Finset.range (N_H + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N_H)⟩ (fun k ↦ ‖P.regH p.a (run.x k)‖)
  set MH : ℝ := max MH_pref (‖P.regH p.a xBar‖ + 1)
  have hMH_nn : 0 ≤ MH := le_trans (by positivity) (le_max_right _ _)
  have hMH_bd : ∀ k : ℕ, ‖P.regH p.a (run.x k)‖ ≤ MH := by
    intro k
    rcases le_or_gt N_H k with hge | hlt
    · exact (hH_bd_tail k hge).trans (le_max_right _ _)
    · exact (Finset.le_sup' (fun j ↦ ‖P.regH p.a (run.x j)‖)
        (Finset.mem_range.mpr (hlt.trans (Nat.lt_succ_self N_H)))).trans (le_max_left _ _)
  set S : Set ℕ := {k : ℕ | ¬ IsUnsuccessful P p run k}
  have hS_inf : S.Infinite := hrun.infinite_not_isUnsuccessful hAss hpar hnonstat
  have hmu_S : Tendsto run.mu (atTop ⊓ Filter.principal S) atTop := by
    rw [tendsto_atTop]
    intro B
    set Bpos : ℝ := max B 0
    have h1θ : 0 < 1 - p.theta := sub_pos.mpr hpar.theta_lt_one
    set δ : ℝ := ((1 - p.theta) * ε₀) / (2 * (1 + MH + Bpos + 1))
    have hδ_pos : 0 < δ := by positivity
    have hev_d := (Metric.tendsto_nhds.mp hd_S δ hδ_pos)
    filter_upwards [hev_d, Filter.mem_inf_of_right (Filter.mem_principal_self S)] with k hdk hkS
    have hdk' : ‖run.d k‖ < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hdk
    have hup := (hrun.norm_proxRes_bounds hAss hpar k).2
    have hG_le : ‖P.regG p.a (run.mu k) (run.x k)‖ ≤ MH + run.mu k :=
      (P.norm_regG_le p.a (hrun.mu_nonneg hpar k) (run.x k)).trans (add_le_add (hMH_bd k) le_rfl)
    rw [div_mul_eq_mul_div, le_div_iff₀ h1θ] at hup
    have hprod1 : (1 - p.theta) * ε₀ ≤ (1 + MH + run.mu k) * ‖run.d k‖ := by
      have ha : (1 - p.theta) * ε₀ ≤ (1 - p.theta) * ‖P.proxRes (run.x k)‖ :=
        mul_le_mul_of_nonneg_left (hε₀_le k) h1θ.le
      have hb : (1 + ‖P.regG p.a (run.mu k) (run.x k)‖) * ‖run.d k‖ ≤
          (1 + MH + run.mu k) * ‖run.d k‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hG_le]) (norm_nonneg _)
      linarith [ha, hup, hb]
    by_contra hltB
    have hleB : run.mu k ≤ Bpos := (lt_of_not_ge hltB).le.trans (le_max_left B 0)
    have h1 : 1 + MH + run.mu k ≤ 1 + MH + Bpos + 1 := by linarith
    have h2 : (1 + MH + run.mu k) * ‖run.d k‖ ≤ (1 + MH + Bpos + 1) * δ :=
      mul_le_mul h1 hdk'.le (norm_nonneg _) (by positivity)
    have h3 : (1 + MH + Bpos + 1) * δ = ((1 - p.theta) * ε₀) / 2 := by
      have hne : 1 + MH + Bpos + 1 ≠ 0 := by positivity
      dsimp only [δ]
      field_simp
    have h4 : (1 - p.theta) * ε₀ ≤ ((1 - p.theta) * ε₀) / 2 := by linarith [hprod1, h2, h3]
    have hpos_lhs : 0 < (1 - p.theta) * ε₀ := mul_pos h1θ hε₀_pos
    linarith
  set M_reset : ℝ := p.nuBar * run.rBar 0 ^ p.delta
  have hprev_uns : ∀ k, 1 ≤ k → M_reset < run.mu k → IsUnsuccessful P p run (k - 1) := by
    intro k hk1 hkmu
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
    simp only [Nat.succ_sub_one]
    by_contra hnot
    have hnu := hrun.nu_le_nuBar_of_not_unsuccessful hnot
    have hr := Real.rpow_le_rpow (hrun.rBar_nonneg (m + 1))
      (hrun.rBar_antitone hpar (Nat.zero_le _)) hpar.delta_pos.le
    have hmu_le : run.mu (m + 1) ≤ M_reset := by
      rw [hrun.mu_eq]
      exact mul_le_mul hnu hr (Real.rpow_nonneg (hrun.rBar_nonneg _) _)
        (hpar.nu0_le_nuBar.trans' (hpar.nuMin_pos.le.trans hpar.nuMin_le_nu0))
    linarith [hkmu, hmu_le]
  set T : Set ℕ := {m : ℕ | IsUnsuccessful P p run m ∧ m + 1 ∈ S ∧ M_reset < run.mu (m + 1)}
  have hT_inf : T.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    have hev : ∀ᶠ k in atTop, N + 1 ≤ k ∧ (k ∈ S → M_reset < run.mu k) :=
      (eventually_ge_atTop (N + 1)).and
        (Filter.eventually_inf_principal.mp (hmu_S.eventually_gt_atTop M_reset))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
    obtain ⟨k, hkS, hk_gt⟩ := hS_inf.exists_gt (max N₁ (N + 1))
    obtain ⟨hk_ge, hk_imp⟩ := hN₁ k ((le_max_left _ _).trans hk_gt.le)
    have hkmu : M_reset < run.mu k := hk_imp hkS
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ⟨m, ⟨hprev_uns (m + 1) (by omega) hkmu, hkS, hkmu⟩, by omega⟩
  have hmu_T : Tendsto run.mu (atTop ⊓ Filter.principal T) atTop := by
    rw [tendsto_atTop]
    intro B
    have hev_S := Filter.eventually_inf_principal.mp
      (hmu_S.eventually_gt_atTop (p.sigma2 * max B 0))
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev_S
    rw [Filter.eventually_inf_principal]
    refine eventually_atTop.mpr ⟨N0, fun m hm hmT ↦ ?_⟩
    have hgt := hN0 (m + 1) (Nat.le_succ_of_le hm) hmT.2.1
    rw [(hrun.unsuccessful_step_prop hpar hmT.1).2.2.2] at hgt
    have hlt_max := lt_of_mul_lt_mul_left hgt (zero_le_one.trans hpar.one_lt_sigma2.le)
    exact ((le_max_left B 0).trans hlt_max.le)
  have hr_tendsto : Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖) atTop (𝓝 ‖P.proxRes xBar‖) :=
    ((P.continuousAt_proxRes_of_mem_omega hAss hxBar_omega).norm.tendsto).comp hx_tendsto
  obtain ⟨N_r, hN_r⟩ := (Metric.tendsto_nhds.mp hr_tendsto 1 zero_lt_one).exists_forall_of_atTop
  set Rmax : ℝ := ‖P.proxRes xBar‖ + 1
  have hr_bd_tail : ∀ k, N_r ≤ k → ‖P.proxRes (run.x k)‖ ≤ Rmax := by
    intro k hk
    have hd := hN_r k hk
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  set dBar : ℝ := (2 + MH) * (1 + p.theta) * Rmax
  have hdBar_nn : 0 ≤ dBar := by
    have h0 : 0 ≤ Rmax := by positivity
    have h1 : 0 < 1 + p.theta := by linarith [hpar.theta_pos]
    positivity
  set Kset : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall xBar (dBar + 1) ∩ Ω
  have hKset_compact : IsCompact Kset :=
    (isCompact_closedBall xBar (dBar + 1)).inter_right hAss.omega_closed
  obtain ⟨MF, hMF⟩ := hKset_compact.exists_bound_of_continuousOn
    ((P.continuousOn_hessFMat_omega hAss).mono Set.inter_subset_right)
  have hMF_nn : 0 ≤ MF :=
    (norm_nonneg _).trans (hMF xBar ⟨Metric.mem_closedBall_self (by linarith), hxBar_omega⟩)
  have hhalf_pos : 0 < 1 / 2 - p.pMin := sub_pos.mpr hpar.pMin_lt_half
  have h1c_pos : 0 < 1 - p.c1 := sub_pos.mpr hpar.c1_lt_one
  set M_req : ℝ :=
    max 1 (max ((p.pMin * (1 + MH)) / (1 / 2 - p.pMin) + 1) ((2 * MF + 1) / (1 - p.c1)))
  have hx_ball : ∀ᶠ m in atTop, ‖run.x m - xBar‖ ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hx_tendsto 1 zero_lt_one] with m hm
    rw [dist_eq_norm] at hm
    exact hm.le
  have hev_all : ∀ᶠ m in atTop ⊓ Filter.principal T,
      N_r ≤ m ∧ ‖run.x m - xBar‖ ≤ 1 ∧ M_req ≤ run.mu m :=
    (eventually_ge_atTop N_r).filter_mono inf_le_left |>.and
      ((hx_ball.filter_mono inf_le_left).and (hmu_T.eventually_ge_atTop M_req))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Filter.eventually_inf_principal.mp hev_all)
  obtain ⟨m, hmT, hm_gt⟩ := hT_inf.exists_gt N₀
  obtain ⟨hm_Nr, hm_ball, hm_mu⟩ := hN₀ m hm_gt.le hmT
  have hm_mu1 : 1 ≤ run.mu m := (le_max_left _ _).trans hm_mu
  have hm_mu_pos : 0 < run.mu m := lt_of_lt_of_le zero_lt_one hm_mu1
  have hm_d_bd : ‖run.d m‖ ≤ dBar := by
    have hlow := (hrun.norm_proxRes_bounds hAss hpar m).1
    have hG_le : ‖P.regG p.a (run.mu m) (run.x m)‖ ≤ MH + run.mu m :=
      (P.norm_regG_le p.a hm_mu_pos.le (run.x m)).trans (add_le_add (hMH_bd m) le_rfl)
    have hden_pos : 0 < (1 + ‖P.regG p.a (run.mu m) (run.x m)‖) * (1 + p.theta) := by
      have : 0 < 1 + p.theta := by linarith [hpar.theta_pos]
      positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos] at hlow
    have h1 : ‖P.proxRes (run.x m)‖ *
        ((1 + ‖P.regG p.a (run.mu m) (run.x m)‖) * (1 + p.theta)) ≤
        Rmax * ((1 + MH + run.mu m) * (1 + p.theta)) :=
      mul_le_mul (hr_bd_tail m hm_Nr)
        (mul_le_mul_of_nonneg_right (by linarith [hG_le]) (by linarith [hpar.theta_pos]))
        hden_pos.le (by positivity)
    have h2 : run.mu m * ‖run.d m‖ ≤ Rmax * ((1 + MH + run.mu m) * (1 + p.theta)) :=
      hlow.trans h1
    have hdiv : (1 + MH + run.mu m) / run.mu m ≤ 2 + MH := by
      rw [add_div, div_self hm_mu_pos.ne']
      have hdiv1 : (1 + MH) / run.mu m ≤ 1 + MH :=
        div_le_self (by positivity) hm_mu1
      linarith
    calc ‖run.d m‖ = (run.mu m * ‖run.d m‖) / run.mu m := by field_simp [hm_mu_pos.ne']
      _ ≤ (Rmax * ((1 + MH + run.mu m) * (1 + p.theta))) / run.mu m :=
          div_le_div_of_nonneg_right h2 hm_mu_pos.le
      _ = ((1 + MH + run.mu m) / run.mu m) * (1 + p.theta) * Rmax := by ring
      _ ≤ (2 + MH) * (1 + p.theta) * Rmax :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdiv (by linarith [hpar.theta_pos])) (by positivity)
  have hH_bd : p.pMin * (1 + ‖P.regH p.a (run.x m)‖) < (1 / 2 - p.pMin) * run.mu m := by
    have h1_le : (p.pMin * (1 + MH)) / (1 / 2 - p.pMin) + 1 ≤ run.mu m :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hm_mu)
    have h1 : (p.pMin * (1 + MH)) / (1 / 2 - p.pMin) < run.mu m := by linarith
    have h2 : p.pMin * (1 + MH) < (1 / 2 - p.pMin) * run.mu m :=
      ((div_lt_iff₀ hhalf_pos).mp h1).trans_eq (mul_comm _ _)
    have h3 : p.pMin * (1 + ‖P.regH p.a (run.x m)‖) ≤ p.pMin * (1 + MH) :=
      mul_le_mul_of_nonneg_left (by linarith [hMH_bd m]) hpar.pMin_pos.le
    exact h3.trans_lt h2
  have hhess_bd : ∀ ξ ∈ segment ℝ (run.x m) (run.xHat m), ξ ∈ P.domPhi →
      ‖P.hessFMat ξ - P.hessFMat (run.x m)‖ < (1 - p.c1) * run.mu m := by
    intro ξ hξ_seg hξ_dom
    have hξ_m : ‖ξ - run.x m‖ ≤ dBar := by
      rcases hξ_seg with ⟨a, b, ha, hb, hab, rfl⟩
      rw [show (a • run.x m + b • run.xHat m) - run.x m = b • (run.xHat m - run.x m) by
        calc (a • run.x m + b • run.xHat m) - run.x m
            = (a • run.x m + b • run.xHat m) - (a + b) • run.x m := by rw [hab, one_smul]
          _ = b • (run.xHat m - run.x m) := by module,
        norm_smul, Real.norm_of_nonneg hb]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hm_d_bd
    have hξ_xBar : ‖ξ - xBar‖ ≤ dBar + 1 :=
      (norm_sub_le_norm_sub_add_norm_sub ξ (run.x m) xBar).trans (add_le_add hξ_m hm_ball)
    have hξ_mem : ξ ∈ Kset :=
      ⟨Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hξ_xBar),
        hAss.domPhi_subset_omega hξ_dom⟩
    have hx_mem : run.x m ∈ Kset :=
      ⟨Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hm_ball.trans (by linarith)),
        hrun.x_mem_omega hAss m⟩
    have h2 : ‖P.hessFMat ξ - P.hessFMat (run.x m)‖ ≤ 2 * MF := by
      calc ‖P.hessFMat ξ - P.hessFMat (run.x m)‖
          ≤ ‖P.hessFMat ξ‖ + ‖P.hessFMat (run.x m)‖ := norm_sub_le _ _
        _ ≤ MF + MF := add_le_add (hMF ξ hξ_mem) (hMF (run.x m) hx_mem)
        _ = 2 * MF := by ring
    have h3 : (2 * MF + 1) / (1 - p.c1) ≤ run.mu m :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hm_mu)
    have h4 : 2 * MF < (1 - p.c1) * run.mu m := by
      have := (div_le_iff₀ h1c_pos).mp h3
      linarith
    exact h2.trans_lt h4
  exact not_isUnsuccessful_of_sufficient_mu hAss hpar hrun (hnonstat m) hH_bd hhess_bd hmT.1

/-- If `r(x^k) ≠ 0` for all `k : ℕ` and `∇f` is uniformly continuous on a set `𝒳` containing all
iterates `{x^k}`, then `‖r(x^k)‖ → 0` and every accumulation point of `{x^k}` is stationary. -/
theorem tendsto_norm_proxRes_of_uniformContinuousOn
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0)
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hX : ∀ k : ℕ, run.x k ∈ 𝒳)
    (hunif : UniformContinuousOn P.gradF 𝒳) :
    Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖) atTop (𝓝 0) ∧
      ∀ xBar : EuclideanSpace ℝ (Fin n), MapClusterPt xBar atTop run.x → P.IsStationary xBar := by
  have htend : Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖) atTop (𝓝 0) := by
    by_contra hnot
    -- Extract a uniform positive threshold `2 * ε` visited frequently.
    have hnot_ball : ∃ ε : ℝ, 0 < ε ∧
        ∃ᶠ k in atTop, 2 * ε ≤ ‖P.proxRes (run.x k)‖ := by
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
      refine ⟨ε₀ / 2, half_pos hε₀, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
      obtain ⟨k, hkN, hk⟩ := hfreq N
      refine ⟨k, hkN, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
      linarith
    obtain ⟨ε, hε_pos, hfreq⟩ := hnot_ball
    have hK_props : (KSet P p run).Infinite ∧ Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖)
        (atTop ⊓ Filter.principal (KSet P p run)) (𝓝 0) :=
      ((hrun.tfae_KSet_infinite hpar hnonstat).out 3 2).mp
        (hrun.liminf_norm_proxRes_eq_zero hAss hpar hnonstat)
    have hex_next : ∀ k : ℕ, ∃ l : ℕ, k < l ∧ ‖P.proxRes (run.x l)‖ < ε := by
      intro k
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Filter.eventually_inf_principal.mp (Metric.tendsto_nhds.mp hK_props.2 ε hε_pos))
      obtain ⟨l, hlK, hgt⟩ := hK_props.1.exists_gt (max k N)
      refine ⟨l, lt_of_le_of_lt (le_max_left _ _) hgt, ?_⟩
      have hdist := hN l (le_trans (le_max_right _ _) hgt.le) hlK
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    let nextLt : ℕ → ℕ := fun k ↦ by
      classical
      exact Nat.find (hex_next k)
    have hnext_gt : ∀ k : ℕ, k < nextLt k := fun k ↦ by
      classical
      exact (Nat.find_spec (hex_next k)).1
    have hnext_lt_eps : ∀ k : ℕ, ‖P.proxRes (run.x (nextLt k))‖ < ε := fun k ↦ by
      classical
      exact (Nat.find_spec (hex_next k)).2
    have hnext_ge : ∀ k l : ℕ, 2 * ε ≤ ‖P.proxRes (run.x k)‖ → k ≤ l → l < nextLt k →
        ε ≤ ‖P.proxRes (run.x l)‖ := by
      intro k l hk_ge hkl hlt
      rcases hkl.eq_or_lt with rfl | hkl_lt
      · linarith
      · classical
        have hnot_find := Nat.find_min (hex_next k) hlt
        push Not at hnot_find
        exact hnot_find hkl_lt
    set εBar : ℝ := min ε (ε ^ p.kappa)
    have hεBar_pos : 0 < εBar := lt_min hε_pos (Real.rpow_pos_of_pos hε_pos _)
    set C : ℝ := p.c1 * p.pMin * (1 - p.theta) * εBar
    have hC_pos : 0 < C := by
      have h1θ : 0 < 1 - p.theta := sub_pos.mpr hpar.theta_lt_one
      exact mul_pos (mul_pos (mul_pos hpar.c1_pos hpar.pMin_pos) h1θ) hεBar_pos
    have hseg_bd : ∀ k : ℕ, 2 * ε ≤ ‖P.proxRes (run.x k)‖ →
        C * ‖run.x (nextLt k) - run.x k‖ ≤
          (P.obj (run.x k)).toReal - (P.obj (run.x (nextLt k))).toReal := by
      intro k hk_ge
      have hk_lt : k < nextLt k := hnext_gt k
      have htri : ‖run.x (nextLt k) - run.x k‖ ≤
          ∑ l ∈ Finset.Ico k (nextLt k), ‖run.x (l + 1) - run.x l‖ := by
        have htel : run.x (nextLt k) - run.x k =
            ∑ l ∈ Finset.Ico k (nextLt k), (run.x (l + 1) - run.x l) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hs := Finset.sum_range_sub (fun j ↦ run.x (k + j)) (nextLt k - k)
          have hsub : k + (nextLt k - k) = nextLt k := Nat.add_sub_of_le hk_lt.le
          rw [hsub, Nat.add_zero] at hs
          simpa only [add_assoc] using hs.symm
        rw [htel]
        exact norm_sum_le _ _
      have hsum_step : C * ∑ l ∈ Finset.Ico k (nextLt k), ‖run.x (l + 1) - run.x l‖ ≤
          ∑ l ∈ Finset.Ico k (nextLt k),
            ((P.obj (run.x l)).toReal - (P.obj (run.x (l + 1))).toReal) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl
        have hl_ge : ε ≤ ‖P.proxRes (run.x l)‖ := hnext_ge k l hk_ge hl.1 hl.2
        have hl_min : εBar ≤
            min ‖P.proxRes (run.x l)‖ (‖P.proxRes (run.x l)‖ ^ p.kappa) := by
          exact le_min ((min_le_left _ _).trans hl_ge)
            ((min_le_right _ _).trans (Real.rpow_le_rpow hε_pos.le hl_ge
              (by linarith [hpar.delta_pos, hpar.one_add_delta_lt_kappa])))
        exact step_decrease_bound hAss hpar hrun l hl_min
      have htel_obj : ∑ l ∈ Finset.Ico k (nextLt k),
          ((P.obj (run.x l)).toReal - (P.obj (run.x (l + 1))).toReal) =
          (P.obj (run.x k)).toReal - (P.obj (run.x (nextLt k))).toReal := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hs := Finset.sum_range_sub' (fun j ↦ (P.obj (run.x (k + j))).toReal) (nextLt k - k)
        have hsub : k + (nextLt k - k) = nextLt k := Nat.add_sub_of_le hk_lt.le
        rw [hsub, Nat.add_zero] at hs
        simpa only [add_assoc] using hs
      have h1 : C * ‖run.x (nextLt k) - run.x k‖ ≤
          C * ∑ l ∈ Finset.Ico k (nextLt k), ‖run.x (l + 1) - run.x l‖ :=
        mul_le_mul_of_nonneg_left htri hC_pos.le
      linarith [h1, hsum_step, htel_obj]
    obtain ⟨M_obj, hM_obj⟩ := hAss.bddBelow_obj
    have hobj_anti : Antitone (fun k ↦ (P.obj (run.x k)).toReal) :=
      hrun.obj_antitone hAss hpar
    have hobj_bdd : BddBelow (Set.range (fun k ↦ (P.obj (run.x k)).toReal)) := by
      refine ⟨M_obj, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hnt := (P.obj_ne_top_iff_mem_domPhi hAss).mpr (hrun.x_mem_domPhi hAss k)
      have hnb := P.obj_ne_bot hAss (run.x k)
      have hle := hM_obj (run.x k)
      rwa [← EReal.coe_toReal hnt hnb, EReal.coe_le_coe_iff] at hle
    have hobj_cauchy : CauchySeq (fun k ↦ (P.obj (run.x k)).toReal) :=
      (tendsto_atTop_ciInf hobj_anti hobj_bdd).cauchySeq
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε_pos)
    set δ : ℝ := min (ε / 4) δ₁
    have hδ_pos : 0 < δ := lt_min (by linarith) hδ₁_pos
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hobj_cauchy (C * δ) (mul_pos hC_pos hδ_pos)
    obtain ⟨k, hk_ge_N, hk_res⟩ := Filter.frequently_atTop.mp hfreq N
    have hdiff_obj : (P.obj (run.x k)).toReal - (P.obj (run.x (nextLt k))).toReal < C * δ := by
      have hdist := hN k hk_ge_N (nextLt k) (hk_ge_N.trans (hnext_gt k).le)
      rw [Real.dist_eq] at hdist
      exact (abs_lt.mp hdist).2
    have hdx_lt : ‖run.x (nextLt k) - run.x k‖ < δ := by
      have h1 := (hseg_bd k hk_res).trans_lt hdiff_obj
      exact lt_of_mul_lt_mul_left h1 hC_pos.le
    have hprox_lip : ‖P.proxRes (run.x k) - P.proxRes (run.x (nextLt k))‖ ≤
        2 * ‖run.x k - run.x (nextLt k)‖ + ‖P.gradF (run.x k) - P.gradF (run.x (nextLt k))‖ := by
      rw [P.proxRes_def, P.proxRes_def]
      have hrew : (run.x k - P.prox (run.x k - P.gradF (run.x k))) -
          (run.x (nextLt k) - P.prox (run.x (nextLt k) - P.gradF (run.x (nextLt k)))) =
          (run.x k - run.x (nextLt k)) -
            (P.prox (run.x k - P.gradF (run.x k)) -
              P.prox (run.x (nextLt k) - P.gradF (run.x (nextLt k)))) := by abel
      rw [hrew]
      have hp_lip : ‖P.prox (run.x k - P.gradF (run.x k)) -
          P.prox (run.x (nextLt k) - P.gradF (run.x (nextLt k)))‖ ≤
          ‖(run.x k - P.gradF (run.x k)) - (run.x (nextLt k) - P.gradF (run.x (nextLt k)))‖ := by
        simpa [dist_eq_norm] using
          (P.lipschitzWith_one_prox hAss).dist_le_mul (run.x k - P.gradF (run.x k))
            (run.x (nextLt k) - P.gradF (run.x (nextLt k)))
      have hgrad_tri :
          ‖(run.x k - P.gradF (run.x k)) - (run.x (nextLt k) - P.gradF (run.x (nextLt k)))‖ ≤
          ‖run.x k - run.x (nextLt k)‖ + ‖P.gradF (run.x k) - P.gradF (run.x (nextLt k))‖ := by
        rw [show (run.x k - P.gradF (run.x k)) - (run.x (nextLt k) - P.gradF (run.x (nextLt k))) =
          (run.x k - run.x (nextLt k)) - (P.gradF (run.x k) - P.gradF (run.x (nextLt k))) by abel]
        exact norm_sub_le _ _
      have hsub := norm_sub_le (run.x k - run.x (nextLt k))
        (P.prox (run.x k - P.gradF (run.x k)) -
          P.prox (run.x (nextLt k) - P.gradF (run.x (nextLt k))))
      linarith [hsub, hp_lip, hgrad_tri]
    have hgrad_lt : ‖P.gradF (run.x k) - P.gradF (run.x (nextLt k))‖ < ε / 2 := by
      have hd_lt : dist (run.x k) (run.x (nextLt k)) < δ₁ := by
        rw [dist_comm, dist_eq_norm]
        exact hdx_lt.trans_le (min_le_right _ _)
      simpa [dist_eq_norm] using hδ₁ (run.x k) (hX k) (run.x (nextLt k)) (hX (nextLt k)) hd_lt
    have hdx_eps4 : ‖run.x k - run.x (nextLt k)‖ < ε / 4 := by
      rw [norm_sub_rev]
      exact hdx_lt.trans_le (min_le_left _ _)
    have hupper : ‖P.proxRes (run.x k) - P.proxRes (run.x (nextLt k))‖ < ε := by
      linarith [hprox_lip, hdx_eps4, hgrad_lt]
    have hlower : ε ≤ ‖P.proxRes (run.x k) - P.proxRes (run.x (nextLt k))‖ := by
      have htri : ‖P.proxRes (run.x k)‖ - ‖P.proxRes (run.x (nextLt k))‖ ≤
          ‖P.proxRes (run.x k) - P.proxRes (run.x (nextLt k))‖ := norm_sub_norm_le _ _
      linarith [hk_res, hnext_lt_eps k, htri]
    linarith
  refine ⟨htend, fun xBar hclust ↦ ?_⟩
  have hxBar_cl : xBar ∈ closure (Set.range run.x) := by
    rw [mem_closure_iff_clusterPt]
    change ClusterPt xBar (Filter.map run.x atTop) at hclust
    exact hclust.mono (Filter.le_principal_iff.mpr
      (Filter.eventually_map.mpr (Eventually.of_forall fun k ↦ Set.mem_range_self k)))
  have hxBar_omega : xBar ∈ Ω :=
    hAss.omega_closed.closure_subset (closure_mono (Set.range_subset_iff.mpr fun k ↦
      hrun.x_mem_omega hAss k) hxBar_cl)
  have hcont : ContinuousAt (fun z ↦ ‖P.proxRes z‖) xBar :=
    (P.continuousAt_proxRes_of_mem_omega hAss hxBar_omega).norm
  have hne : (𝓝 xBar ⊓ Filter.map run.x atTop).NeBot := hclust.neBot
  have ht1 : Tendsto (fun z ↦ ‖P.proxRes z‖) (𝓝 xBar ⊓ Filter.map run.x atTop)
      (𝓝 ‖P.proxRes xBar‖) := hcont.tendsto.mono_left inf_le_left
  have ht2 : Tendsto (fun z ↦ ‖P.proxRes z‖) (𝓝 xBar ⊓ Filter.map run.x atTop) (𝓝 0) :=
    (Filter.tendsto_map'
      (show Tendsto ((fun z ↦ ‖P.proxRes z‖) ∘ run.x) atTop (𝓝 0) from htend)).mono_left
      inf_le_right
  have hnorm0 : ‖P.proxRes xBar‖ = 0 := tendsto_nhds_unique ht1 ht2
  exact (P.isStationary_iff_proxRes_eq_zero hAss).mpr (norm_eq_zero.mp hnorm0)

end AlgorithmRun.Follows

end AlgorithmGlobalConvergence

end Papers.arxiv_2404_02635

end
