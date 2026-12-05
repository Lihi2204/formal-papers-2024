module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "An augmented
   Lagrangian trust-region method with inexact gradient evaluations to accelerate constrained
   optimization problems using model hyperreduction", arXiv:2405.14827 (arXiv:2405.14827v1),
   https://arxiv.org/abs/2405.14827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Inexact Box-Constrained Trust-Region Method and Augmented Lagrangian Framework

Formalization of Section 4.1–4.2 and Appendix A of Wen & Zahr (`arXiv:2405.14827v1`):
box projection and projected-gradient criticality measures, trust-region curvature bounds,
asymptotic inexact gradient assumptions `(AT1)-(AT6)`, Algorithm 1 (`IsInexactTRSeq`),
Taylor remainder and one-step reduction-ratio estimates, global convergence (`thm_xi_m_zero`),
and Algorithm 2 (`augLagOuterStep`, `augLagOuterSeq`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Projection & criticality**: `Papers.arxiv_2405_14827.boxProj`,
  `boxProj_eq_extendedEuclideanBoxProj`, `boxProj_apply_eq_cases`, `lipschitzWith_one_boxProj`,
  `critMeasure`, `norm_critMeasure_sub_le`, `trustRegionSet`, `betaCurvature`,
  `one_le_betaCurvature`, `betaCurvature_le_of_hess_le`.
- **Assumptions & Algorithm 1**: `InexactTRBaseAssumptions`, `InexactTRRegularity`,
  `IsInexactTRSeq`, `IsInexactTRSeq.radius_pos_and_le_max`, `IsInexactTRSeq.obj_antitone`.
- **Convergence analysis**: `abs_sub_sub_inner_gradient_le_half_hess_mul_sq`,
  `abs_reduRatio_sub_one_le`, `not_infinite_successful_of_norm_critMeasure_ge`,
  `lemma_delta_zero`, `lemma_delta_zero_of_crit_ge`, `lemma_rho_one`, `thm_xi_m_zero`.
- **Augmented Lagrangian outer loop**: `augLagOuterStep`, `augLagOuterSeq`,
  `augLagOuter_pos_invariant`, `exists_inner_iter_linf_crit_le`.

## Source correspondence

From `trammo.tex` (Sections 4.1–4.2) and `appendix_A.tex`:
- `\label{eqn:proj}`: `boxProj`, `boxProj_apply_eq_cases`.
- `\label{eqn:chi_f}`, `\label{eqn:chi_m}`: `critMeasure`, `norm_critMeasure_sub_le`.
- `\label{eqn:tr_con}`, `\label{eqn:beta_k}`: `trustRegionSet`, `betaCurvature`.
- `\label{assum:at:tr_inexact}`: `InexactTRBaseAssumptions`, `InexactTRRegularity`.
- `\label{alg:tr_inexact}`: `IsInexactTRSeq`.
- `\label{lemma:delta-zero}`, `\label{thm:xi_m-zero}`:
  `lemma_delta_zero`, `lemma_delta_zero_of_crit_ge`, `lemma_rho_one`, `thm_xi_m_zero`.
- `\label{alg:auglag}`: `augLagOuterStep`, `augLagOuterSeq`, `augLagOuter_pos_invariant`,
  `exists_inner_iter_linf_crit_le`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Box projection, criticality measure, and curvature bound -/

/-- Euclidean projection onto the closed rectangular box `[μl, μu]` via
`Optimization.metricProj`. -/
def boxProj {d : ℕ} (μl μu : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Optimization.metricProj (Optimization.euclideanBox μl μu) x

/-- Definitional unfolding of `boxProj`. -/
lemma boxProj_def {d : ℕ} (μl μu : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    boxProj μl μu x = Optimization.metricProj (Optimization.euclideanBox μl μu) x := rfl

/-- When the box `[μl, μu]` is nonempty (`∀ i, μl i ≤ μu i`), `boxProj μl μu x` lies in
`Optimization.euclideanBox μl μu`. -/
theorem boxProj_mem {d : ℕ} {μl μu : Fin d → ℝ} (hlu : ∀ i, μl i ≤ μu i)
    (x : EuclideanSpace ℝ (Fin d)) :
    boxProj μl μu x ∈ Optimization.euclideanBox μl μu :=
  Optimization.metricProj_mem (Optimization.nonempty_euclideanBox_iff.mpr hlu)
    (Optimization.isClosed_euclideanBox μl μu) (Optimization.convex_euclideanBox μl μu) x

/-- Points already in `[μl, μu]` are fixed by `boxProj`. -/
@[simp, grind =] theorem boxProj_eq_self {d : ℕ} {μl μu : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Optimization.euclideanBox μl μu) :
    boxProj μl μu x = x :=
  Optimization.metricProj_eq_self hx

private lemma extendedBox_coe_eq_euclideanBox {d : ℕ} (μl μu : Fin d → ℝ) :
    BoxProjection.extendedBox (fun i ↦ (μl i : EReal)) (fun i ↦ (μu i : EReal)) =
      Optimization.euclideanBox μl μu := by
  ext x
  simp only [BoxProjection.mem_extendedBox_iff, BoxProjection.mem_extendedScalarInterval_iff,
    EReal.coe_le_coe_iff, Optimization.mem_euclideanBox_iff]

/-- On a nonempty box, `boxProj` coincides with `BoxProjection.extendedEuclideanBoxProj`. -/
theorem boxProj_eq_extendedEuclideanBoxProj {d : ℕ} {μl μu : Fin d → ℝ}
    (hlu : ∀ i, μl i ≤ μu i) (x : EuclideanSpace ℝ (Fin d)) :
    boxProj μl μu x =
      BoxProjection.extendedEuclideanBoxProj
        (fun i ↦ (μl i : EReal)) (fun i ↦ (μu i : EReal)) x := by
  have hExt : BoxProjection.IsExtendedBox
      (fun i ↦ (μl i : EReal)) (fun i ↦ (μu i : EReal)) := by
    rw [BoxProjection.isExtendedBox_iff]
    intro i
    exact ⟨EReal.coe_le_coe_iff.mpr (hlu i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  rw [boxProj_def, Optimization.metricProj_eq_hilbertProjection
    (Optimization.nonempty_euclideanBox_iff.mpr hlu)
    (Optimization.isClosed_euclideanBox μl μu) (Optimization.convex_euclideanBox μl μu)]
  rw [BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection hExt x]
  simp_rw [extendedBox_coe_eq_euclideanBox μl μu]

/-- Coordinatewise clamping formula for `boxProj` on a nonempty box. -/
theorem boxProj_apply_eq_max_min {d : ℕ} {μl μu : Fin d → ℝ}
    (hlu : ∀ i, μl i ≤ μu i) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    boxProj μl μu x i = max (min (x i) (μu i)) (μl i) := by
  rw [boxProj_eq_extendedEuclideanBoxProj hlu x, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]

/-- Three-branch coordinatewise characterization of `boxProj` on a nonempty box. -/
theorem boxProj_apply_eq_cases {d : ℕ} {μl μu : Fin d → ℝ}
    (hlu : ∀ i, μl i ≤ μu i) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (x i ≤ μl i → boxProj μl μu x i = μl i) ∧
      (μl i < x i → x i < μu i → boxProj μl μu x i = x i) ∧
      (μu i ≤ x i → boxProj μl μu x i = μu i) := by
  rw [boxProj_apply_eq_max_min hlu x i]
  refine ⟨fun hxl ↦ ?_, fun hxl hxu ↦ ?_, fun hxu ↦ ?_⟩
  · rw [min_eq_left (hxl.trans (hlu i)), max_eq_right hxl]
  · rw [min_eq_left hxu.le, max_eq_left hxl.le]
  · rw [min_eq_right hxu, max_eq_left (hlu i)]

/-- Global `1`-Lipschitz continuity (non-expansiveness) of `boxProj μl μu`. -/
theorem lipschitzWith_one_boxProj {d : ℕ} (μl μu : Fin d → ℝ) :
    LipschitzWith 1 (boxProj μl μu) :=
  Optimization.lipschitzWith_one_metricProj (Optimization.euclideanBox μl μu)

/-- Norm non-expansiveness of `boxProj μl μu`. -/
theorem norm_boxProj_sub_le {d : ℕ} (μl μu : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖boxProj μl μu x - boxProj μl μu y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_boxProj μl μu).dist_le_mul x y

/-- The `ℓ^∞` sup norm of a vector in `EuclideanSpace ℝ (Fin d)` is bounded by its `ℓ^2`
norm. -/
theorem norm_ofLp_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x.ofLp‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (PiLp.norm_apply_le x)

/-- Projected-gradient criticality vector `χ(μ) = P_C(μ - ∇F(μ), μl, μu) - μ`. -/
def critMeasure {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (μl μu : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  boxProj μl μu (μ - gradient F μ) - μ

/-- Definitional unfolding of `critMeasure`. -/
lemma critMeasure_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (μl μu : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    critMeasure F μl μu μ = boxProj μl μu (μ - gradient F μ) - μ := rfl

/-- Non-expansiveness of the projected-gradient criticality vector with respect to the
gradient: `‖χ_m(μ) - χ_F(μ)‖ ≤ ‖∇m(μ) - ∇F(μ)‖`. -/
theorem norm_critMeasure_sub_le {d : ℕ} (m F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μl μu : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    ‖critMeasure m μl μu μ - critMeasure F μl μu μ‖ ≤ ‖gradient m μ - gradient F μ‖ := by
  rw [critMeasure_def, critMeasure_def, sub_sub_sub_cancel_right]
  calc ‖boxProj μl μu (μ - gradient m μ) - boxProj μl μu (μ - gradient F μ)‖
      ≤ ‖(μ - gradient m μ) - (μ - gradient F μ)‖ := norm_boxProj_sub_le μl μu _ _
    _ = ‖gradient F μ - gradient m μ‖ := by congr 1; abel
    _ = ‖gradient m μ - gradient F μ‖ := norm_sub_rev _ _

/-- Trust-region constraint set `C ∩ closedBall μk Δk`. -/
def trustRegionSet {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (μk : EuclideanSpace ℝ (Fin d)) (Δk : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  C ∩ Metric.closedBall μk Δk

/-- Definitional unfolding of `trustRegionSet`. -/
lemma trustRegionSet_def {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (μk : EuclideanSpace ℝ (Fin d)) (Δk : ℝ) :
    trustRegionSet C μk Δk = C ∩ Metric.closedBall μk Δk := rfl

/-- Membership characterization for `trustRegionSet`. -/
@[simp, grind =] theorem mem_trustRegionSet_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {μk x : EuclideanSpace ℝ (Fin d)} {Δk : ℝ} :
    x ∈ trustRegionSet C μk Δk ↔ x ∈ C ∧ dist x μk ≤ Δk := Iff.rfl

/-- Curvature upper bound `β_k = 1 + sup_{x ∈ C_{Δ_k}} ‖∇² m_k(x)‖`. -/
def betaCurvature {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (mk : EuclideanSpace ℝ (Fin d) → ℝ) (μk : EuclideanSpace ℝ (Fin d)) (Δk : ℝ) : ℝ :=
  1 + sSup ((fun x ↦ ‖Optimization.gradHessian mk x‖) '' trustRegionSet C μk Δk)

/-- Definitional unfolding of `betaCurvature`. -/
lemma betaCurvature_def {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (mk : EuclideanSpace ℝ (Fin d) → ℝ) (μk : EuclideanSpace ℝ (Fin d)) (Δk : ℝ) :
    betaCurvature C mk μk Δk =
      1 + sSup ((fun x ↦ ‖Optimization.gradHessian mk x‖) '' trustRegionSet C μk Δk) := rfl

/-- `betaCurvature` is always bounded below by `1`. -/
theorem one_le_betaCurvature {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (mk : EuclideanSpace ℝ (Fin d) → ℝ) (μk : EuclideanSpace ℝ (Fin d)) (Δk : ℝ) :
    1 ≤ betaCurvature C mk μk Δk := by
  rw [betaCurvature_def]
  have hs : 0 ≤ sSup ((fun x ↦ ‖Optimization.gradHessian mk x‖) '' trustRegionSet C μk Δk) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  linarith

/-- Uniform Hessian bound `‖∇² m_k(x)‖ ≤ M` on `trustRegionSet C μk Δk` (with `0 ≤ M`) implies
`betaCurvature C mk μk Δk ≤ 1 + M`. -/
theorem betaCurvature_le_of_hess_le {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {mk : EuclideanSpace ℝ (Fin d) → ℝ} {μk : EuclideanSpace ℝ (Fin d)} {Δk M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x ∈ trustRegionSet C μk Δk, ‖Optimization.gradHessian mk x‖ ≤ M) :
    betaCurvature C mk μk Δk ≤ 1 + M := by
  rw [betaCurvature_def]
  have hs : sSup ((fun x ↦ ‖Optimization.gradHessian mk x‖) '' trustRegionSet C μk Δk) ≤ M :=
    Real.sSup_le (fun _ ⟨x, hx, hy⟩ ↦ hy ▸ h x hx) hM
  linarith

/-! ### Assumptions (AT1)-(AT6) and Algorithm 1 -/

/-- Base smoothness, lower boundedness, Hessian, and curvature assumptions `(AT1)-(AT3)` and
`(AT5)` for the inexact trust-region framework. -/
structure InexactTRBaseAssumptions {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (C Dcal : Set (EuclideanSpace ℝ (Fin d)))
    (μ : ℕ → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → ℝ) : Prop where
  /-- `F` is twice continuously differentiable on `Dcal`. -/
  F_contDiffOn : ContDiffOn ℝ 2 F Dcal
  /-- `F` is bounded below on `C`. -/
  F_bddBelow : BddBelow (F '' C)
  /-- Each model `m k` is twice continuously differentiable on `Dcal`. -/
  m_contDiffOn : ∀ k : ℕ, ContDiffOn ℝ 2 (m k) Dcal
  /-- Existence of uniform Hessian operator-norm bounds `ζ₁ > 0` and `ζ₂ > 1` on `Dcal`. -/
  exists_hessian_bounds : ∃ ζ₁ > 0, ∃ ζ₂ > 1,
    (∀ x ∈ Dcal, ‖Optimization.gradHessian F x‖ ≤ ζ₁) ∧
      (∀ k : ℕ, ∀ x ∈ Dcal, ‖Optimization.gradHessian (m k) x‖ ≤ ζ₂ - 1)
  /-- Existence of a uniform curvature bound `β > 0` with `β_k ≤ β` for all `k`. -/
  exists_beta_bound : ∃ β > 0, ∀ k : ℕ, betaCurvature C (m k) (μ k) (Δ k) ≤ β

/-- Full regularity assumptions `(AT1)-(AT6)` for the inexact box-constrained trust-region
method, extending `InexactTRBaseAssumptions` with the asymptotic gradient error bound `(AT4)` and
the fraction of Cauchy decrease condition `(AT6)`. -/
structure InexactTRRegularity {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μl μu : Fin d → ℝ)
    (Dcal : Set (EuclideanSpace ℝ (Fin d)))
    (μ checkμ : ℕ → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → ℝ) : Prop extends
    InexactTRBaseAssumptions F m (Optimization.euclideanBox μl μu) Dcal μ Δ where
  /-- Existence of `ξ > 0` satisfying the asymptotic gradient error bound `(AT4)`. -/
  exists_grad_err_bound : ∃ ξ > 0, ∀ k : ℕ,
    ‖gradient (m k) (μ k) - gradient F (μ k)‖ ≤
      ξ * min ‖critMeasure (m k) μl μu (μ k)‖ (Δ k)
  /-- Existence of `κ ∈ (0, 1)` satisfying the fraction of Cauchy decrease condition `(AT6)`. -/
  exists_cauchy_decrease : ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
    κ * ‖critMeasure (m k) μl μu (μ k)‖ *
        min (‖critMeasure (m k) μl μu (μ k)‖ /
          betaCurvature (Optimization.euclideanBox μl μu) (m k) (μ k) (Δ k)) (Δ k) ≤
      m k (μ k) - m k (checkμ k)

/-- Specification of a sequence `(μ, checkμ, Δ, ϱ)` generated by the inexact box-constrained
trust-region algorithm (Algorithm 1) with parameters `γ₁, γ₂, Δmax, η₁, η₂`. -/
structure IsInexactTRSeq {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μl μu : Fin d → ℝ)
    (Dcal : Set (EuclideanSpace ℝ (Fin d)))
    (γ₁ γ₂ Δmax η₁ η₂ : ℝ)
    (μ checkμ : ℕ → EuclideanSpace ℝ (Fin d))
    (Δ ϱ : ℕ → ℝ) : Prop where
  /-- Contraction parameters `0 < γ₁ ≤ γ₂ < 1`. -/
  γ₁_pos : 0 < γ₁
  γ₁_le_γ₂ : γ₁ ≤ γ₂
  γ₂_lt_one : γ₂ < 1
  /-- Maximum trust-region radius `Δmax > 0`. -/
  Δmax_pos : 0 < Δmax
  /-- Step-acceptance thresholds `0 < η₁ < η₂ < 1`. -/
  η₁_pos : 0 < η₁
  η₁_lt_η₂ : η₁ < η₂
  η₂_lt_one : η₂ < 1
  /-- Nonemptiness of the rectangular box `[μl, μu]`. -/
  bounds_le : ∀ i : Fin d, μl i ≤ μu i
  /-- Containment of `[μl, μu]` inside the open smooth domain `Dcal`. -/
  box_subset_Dcal : Optimization.euclideanBox μl μu ⊆ Dcal
  isOpen_Dcal : IsOpen Dcal
  /-- Feasibility of iterates `μ k ∈ [μl, μu]`. -/
  μ_mem : ∀ k : ℕ, μ k ∈ Optimization.euclideanBox μl μu
  /-- Feasibility of candidate steps `checkμ k ∈ C_{Δ_k}`. -/
  checkμ_mem : ∀ k : ℕ,
    checkμ k ∈ trustRegionSet (Optimization.euclideanBox μl μu) (μ k) (Δ k)
  /-- Initial radius bounds `0 < Δ_0 ≤ Δmax`. -/
  Δ_zero_pos : 0 < Δ 0
  Δ_zero_le : Δ 0 ≤ Δmax
  /-- Actual-to-predicted reduction ratio (guarded when predicted reduction is nonpositive). -/
  reduRatio_eq : ∀ k : ℕ, ϱ k =
    if 0 < m k (μ k) - m k (checkμ k) then
      (F (μ k) - F (checkμ k)) / (m k (μ k) - m k (checkμ k))
    else 0
  /-- Step acceptance when `η₁ ≤ ϱ k`. -/
  step_accept : ∀ k : ℕ, η₁ ≤ ϱ k → μ (k + 1) = checkμ k
  /-- Step rejection when `ϱ k < η₁`. -/
  step_reject : ∀ k : ℕ, ϱ k < η₁ → μ (k + 1) = μ k
  /-- Radius contraction on rejected steps `ϱ k < η₁`. -/
  radius_shrink : ∀ k : ℕ, ϱ k < η₁ → Δ (k + 1) ∈ Set.Icc (γ₁ * Δ k) (γ₂ * Δ k)
  /-- Radius update on acceptable steps `η₁ ≤ ϱ k < η₂`. -/
  radius_keep : ∀ k : ℕ, ϱ k ∈ Set.Ico η₁ η₂ → Δ (k + 1) ∈ Set.Icc (γ₂ * Δ k) (Δ k)
  /-- Radius expansion on very successful steps `η₂ ≤ ϱ k`. -/
  radius_expand : ∀ k : ℕ, η₂ ≤ ϱ k → Δ (k + 1) ∈ Set.Icc (Δ k) Δmax

/-- On positive predicted reduction, `ϱ k` equals the exact quotient
`(F (μ k) - F (checkμ k)) / (m k (μ k) - m k (checkμ k))`. -/
lemma IsInexactTRSeq.reduRatio_eq_div {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ) {k : ℕ}
    (hpos : 0 < m k (μ k) - m k (checkμ k)) :
    ϱ k = (F (μ k) - F (checkμ k)) / (m k (μ k) - m k (checkμ k)) := by
  rw [hseq.reduRatio_eq k, ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]

/-- Every trust-region radius along `IsInexactTRSeq` satisfies `0 < Δ k ≤ Δmax`. -/
theorem IsInexactTRSeq.radius_pos_and_le_max {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ) :
    ∀ k : ℕ, 0 < Δ k ∧ Δ k ≤ Δmax
  | 0 => ⟨hseq.Δ_zero_pos, hseq.Δ_zero_le⟩
  | k + 1 => by
    obtain ⟨hk_pos, hk_le⟩ := hseq.radius_pos_and_le_max k
    rcases lt_or_ge (ϱ k) η₁ with h1 | h1
    · obtain ⟨hlo, hhi⟩ := hseq.radius_shrink k h1
      exact ⟨lt_of_lt_of_le (mul_pos hseq.γ₁_pos hk_pos) hlo,
        hhi.trans ((mul_le_of_le_one_left hk_pos.le hseq.γ₂_lt_one.le).trans hk_le)⟩
    · rcases lt_or_ge (ϱ k) η₂ with h2 | h2
      · obtain ⟨hlo, hhi⟩ := hseq.radius_keep k ⟨h1, h2⟩
        have hγ₂_pos : 0 < γ₂ := lt_of_lt_of_le hseq.γ₁_pos hseq.γ₁_le_γ₂
        exact ⟨lt_of_lt_of_le (mul_pos hγ₂_pos hk_pos) hlo, hhi.trans hk_le⟩
      · obtain ⟨hlo, hhi⟩ := hseq.radius_expand k h2
        exact ⟨lt_of_lt_of_le hk_pos hlo, hhi⟩

/-- In all three radius-update branches, `γ₁ * Δ k ≤ Δ (k + 1)`. -/
lemma IsInexactTRSeq.radius_ge_gamma1_mul {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ) (k : ℕ) :
    γ₁ * Δ k ≤ Δ (k + 1) := by
  have hk_pos := (hseq.radius_pos_and_le_max k).1
  rcases lt_or_ge (ϱ k) η₁ with h1 | h1
  · exact (hseq.radius_shrink k h1).1
  · rcases lt_or_ge (ϱ k) η₂ with h2 | h2
    · exact (mul_le_mul_of_nonneg_right hseq.γ₁_le_γ₂ hk_pos.le).trans
        (hseq.radius_keep k ⟨h1, h2⟩).1
    · have hγ₁_le_one : γ₁ ≤ 1 := hseq.γ₁_le_γ₂.trans hseq.γ₂_lt_one.le
      exact (mul_le_of_le_one_left hk_pos.le hγ₁_le_one).trans
        (hseq.radius_expand k h2).1

/-- Objective values `F (μ k)` are nonincreasing along `IsInexactTRSeq`. -/
theorem IsInexactTRSeq.obj_antitone {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ) (k : ℕ) :
    F (μ (k + 1)) ≤ F (μ k) := by
  rcases lt_or_ge (ϱ k) η₁ with hlt | hge
  · rw [hseq.step_reject k hlt]
  · have hpos : 0 < m k (μ k) - m k (checkμ k) := by
      by_contra hnp
      rw [not_lt] at hnp
      have h0 : ϱ k = 0 := by
        rw [hseq.reduRatio_eq k, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hnp h).elim)]
      linarith [hseq.η₁_pos]
    rw [hseq.step_accept k hge]
    have hr := hseq.reduRatio_eq_div hpos
    rw [hr, le_div_iff₀ hpos] at hge
    have hmul : 0 < η₁ * (m k (μ k) - m k (checkμ k)) := mul_pos hseq.η₁_pos hpos
    linarith

/-- Monotonicity of `F (μ k)` across arbitrary index pairs `k₁ ≤ k₂`. -/
lemma IsInexactTRSeq.obj_antitone_le {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ) :
    Antitone (fun k ↦ F (μ k)) :=
  antitone_nat_of_succ_le hseq.obj_antitone

/-- Under `(AT4)`, the exact criticality measure is linearly controlled by the model
criticality measure: `‖χ(μ_k)‖ ≤ (1 + ξ) * ‖χ_m(μ_k)‖`. -/
theorem norm_critMeasure_F_le_of_AT4 {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ) :
    ∃ ξ > 0, ∀ k : ℕ,
      ‖critMeasure F μl μu (μ k)‖ ≤ (1 + ξ) * ‖critMeasure (m k) μl μu (μ k)‖ := by
  obtain ⟨ξ, hξ_pos, hgrad⟩ := hreg.exists_grad_err_bound
  refine ⟨ξ, hξ_pos, fun k ↦ ?_⟩
  have hdiff := norm_critMeasure_sub_le (m k) F μl μu (μ k)
  have herr := (hgrad k).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hξ_pos.le)
  have htri : ‖critMeasure F μl μu (μ k)‖ ≤
      ‖critMeasure (m k) μl μu (μ k)‖ + ‖critMeasure (m k) μl μu (μ k) -
        critMeasure F μl μu (μ k)‖ := by
    calc ‖critMeasure F μl μu (μ k)‖
        = ‖critMeasure (m k) μl μu (μ k) -
            (critMeasure (m k) μl μu (μ k) - critMeasure F μl μu (μ k))‖ := by
          congr 1; abel
      _ ≤ ‖critMeasure (m k) μl μu (μ k)‖ +
            ‖critMeasure (m k) μl μu (μ k) - critMeasure F μl μu (μ k)‖ := norm_sub_le _ _
  linarith

/-! ### Taylor remainder, one-step error-ratio bound, and global convergence -/

/-- Second-order Taylor remainder bound along a segment `[x, y] ⊆ Dcal` for a `C^2` function `F`
on an open set `Dcal` whose `Optimization.gradHessian F` satisfies `‖∇²F(z)‖ ≤ M`. -/
theorem abs_sub_sub_inner_gradient_le_half_hess_mul_sq {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen Dcal) (hF : ContDiffOn ℝ 2 F Dcal)
    {M : ℝ} (hM : ∀ z ∈ Dcal, ‖Optimization.gradHessian F z‖ ≤ M)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Dcal) :
    |F y - F x - ⟪gradient F x, y - x⟫_ℝ| ≤ (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 := by
  set p := y - x
  have hM_nonneg : 0 ≤ M := by
    have hx0 := hM x (by simpa using hseg 0 (Set.left_mem_Icc.mpr zero_le_one))
    exact (norm_nonneg _).trans hx0
  have hF_diff : ∀ z ∈ Dcal, DifferentiableAt ℝ F z := fun z hz ↦
    (hF.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)
  have hgrad_diff : ∀ z ∈ Dcal, DifferentiableAt ℝ (gradient F) z := fun z hz ↦ by
    rw [Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv]
    exact ((hF.contDiffAt (hD.mem_nhds hz)).fderiv_right (m := (1 : WithTop ℕ∞))
      one_add_one_eq_two.le).differentiableAt_one
  have hgrad_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient F (x + t • p) - gradient F x‖ ≤ M * ‖p‖ * t := by
    intro t ht
    let ψ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ gradient F (x + (s * t) • p)
    have hst_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, s * t ∈ Set.Icc (0 : ℝ) 1 := fun s hs ↦
      ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ (Optimization.gradHessian F (x + (s * t) • p) (t • p)) s := by
      intro s hs
      have hmem := hseg (s * t) (hst_mem s hs)
      have hline : HasDerivAt (fun τ : ℝ ↦ x + (τ * t) • p) (t • p) s := by
        simpa [one_smul] using (((hasDerivAt_id s).mul_const t).smul_const p).const_add x
      exact (Optimization.hasFDerivAt_gradHessian (hgrad_diff _ hmem)).comp_hasDerivAt s hline
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖Optimization.gradHessian F (x + (s * t) • p) (t • p)‖ ≤ M * ‖p‖ * t := by
      intro s hs
      have hmem := hseg (s * t) (hst_mem s (Set.Ico_subset_Icc_self hs))
      calc ‖Optimization.gradHessian F (x + (s * t) • p) (t • p)‖
          ≤ ‖Optimization.gradHessian F (x + (s * t) • p)‖ * ‖t • p‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (t * ‖p‖) := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
            exact mul_le_mul (hM _ hmem) le_rfl (mul_nonneg ht.1 (norm_nonneg p)) hM_nonneg
        _ = M * ‖p‖ * t := by ring
    simpa [ψ] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound
  let r : ℝ → ℝ := fun t ↦ F (x + t • p) - F x - t * ⟪gradient F x, p⟫_ℝ
  let r' : ℝ → ℝ := fun t ↦ ⟪gradient F (x + t • p) - gradient F x, p⟫_ℝ
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t ht
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • p) p t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add x
    have hF_d : HasDerivAt (fun τ ↦ F (x + τ • p)) ⟪gradient F (x + t • p), p⟫_ℝ t := by
      have hfd := (hF_diff _ (hseg t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient F x, p⟫_ℝ) ⟪gradient F x, p⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient F x, p⟫_ℝ
    refine ((hF_d.sub_const (F x)).sub hlin).congr_deriv ?_
    simp only [r', inner_sub_left]
  let B : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * M * ‖p‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ M * ‖p‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hsq.const_mul ((1 / 2 : ℝ) * M * ‖p‖ ^ 2) using 1
    simp only [B']
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := fun t ht ↦ by
    have hcs : ‖r' t‖ ≤ ‖gradient F (x + t • p) - gradient F x‖ * ‖p‖ := by
      simpa only [r', Real.norm_eq_abs] using
        abs_real_inner_le_norm (gradient F (x + t • p) - gradient F x) p
    calc ‖r' t‖ ≤ (M * ‖p‖ * t) * ‖p‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right
            (hgrad_bound t (Set.Ico_subset_Icc_self ht)) (norm_nonneg p))
      _ = B' t := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [r, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [r, B, one_smul, one_mul, one_pow, mul_one, Real.norm_eq_abs, p,
    add_sub_cancel] using hres

private lemma box_segment_subset_Dcal {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ) (k : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, μ k + t • (checkμ k - μ k) ∈ Dcal := fun _ ht ↦
  hseq.box_subset_Dcal <|
    (Optimization.convex_euclideanBox μl μu).add_smul_sub_mem (hseq.μ_mem k)
      (hseq.checkμ_mem k).1 ht

private lemma abs_actual_sub_predicted_le_with {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ζ₁ ζ₂ ξ : ℝ} (hζ₁ : 0 < ζ₁) (hζ₂ : 1 < ζ₂) (hξ : 0 < ξ)
    (hF_hess : ∀ x ∈ Dcal, ‖Optimization.gradHessian F x‖ ≤ ζ₁)
    (hm_hess : ∀ k : ℕ, ∀ x ∈ Dcal, ‖Optimization.gradHessian (m k) x‖ ≤ ζ₂ - 1)
    (hgrad_err : ∀ k : ℕ, ‖gradient (m k) (μ k) - gradient F (μ k)‖ ≤
      ξ * min ‖critMeasure (m k) μl μu (μ k)‖ (Δ k)) (k : ℕ) :
    |(F (μ k) - F (checkμ k)) - (m k (μ k) - m k (checkμ k))| ≤
      (ξ + (1 / 2 : ℝ) * (ζ₁ + ζ₂ - 1)) * (Δ k) ^ 2 := by
  have hseg := box_segment_subset_Dcal hseq k
  have hTF := abs_sub_sub_inner_gradient_le_half_hess_mul_sq hseq.isOpen_Dcal
    hreg.F_contDiffOn hF_hess hseg
  have hTm := abs_sub_sub_inner_gradient_le_half_hess_mul_sq hseq.isOpen_Dcal
    (hreg.m_contDiffOn k) (hm_hess k) hseg
  have hdist : ‖checkμ k - μ k‖ ≤ Δ k := by
    simpa [dist_eq_norm] using (hseq.checkμ_mem k).2
  have hdist_sq : ‖checkμ k - μ k‖ ^ 2 ≤ (Δ k) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hgrad : |⟪gradient (m k) (μ k) - gradient F (μ k), checkμ k - μ k⟫_ℝ| ≤
      ξ * (Δ k) ^ 2 := by
    have hcs := abs_real_inner_le_norm (gradient (m k) (μ k) - gradient F (μ k)) (checkμ k - μ k)
    have herr := (hgrad_err k).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hξ.le)
    calc |⟪gradient (m k) (μ k) - gradient F (μ k), checkμ k - μ k⟫_ℝ|
        ≤ ‖gradient (m k) (μ k) - gradient F (μ k)‖ * ‖checkμ k - μ k‖ := hcs
      _ ≤ (ξ * Δ k) * Δ k :=
          mul_le_mul herr hdist (norm_nonneg _)
            (mul_nonneg hξ.le (hseq.radius_pos_and_le_max k).1.le)
      _ = ξ * (Δ k) ^ 2 := by ring
  have hid : (F (μ k) - F (checkμ k)) - (m k (μ k) - m k (checkμ k)) =
      -(F (checkμ k) - F (μ k) - ⟪gradient F (μ k), checkμ k - μ k⟫_ℝ) +
        (m k (checkμ k) - m k (μ k) - ⟪gradient (m k) (μ k), checkμ k - μ k⟫_ℝ) +
        ⟪gradient (m k) (μ k) - gradient F (μ k), checkμ k - μ k⟫_ℝ := by
    rw [inner_sub_left]; ring
  rw [hid]
  have htri1 := abs_add_le
    (-(F (checkμ k) - F (μ k) - ⟪gradient F (μ k), checkμ k - μ k⟫_ℝ) +
      (m k (checkμ k) - m k (μ k) - ⟪gradient (m k) (μ k), checkμ k - μ k⟫_ℝ))
    ⟪gradient (m k) (μ k) - gradient F (μ k), checkμ k - μ k⟫_ℝ
  have htri2 := abs_add_le
    (-(F (checkμ k) - F (μ k) - ⟪gradient F (μ k), checkμ k - μ k⟫_ℝ))
    (m k (checkμ k) - m k (μ k) - ⟪gradient (m k) (μ k), checkμ k - μ k⟫_ℝ)
  rw [abs_neg] at htri2
  have hζ₁_nn : 0 ≤ ζ₁ := hζ₁.le
  have hζ₂_nn : 0 ≤ ζ₂ - 1 := sub_nonneg.mpr hζ₂.le
  nlinarith

private lemma pred_ge_kappa_eps_min {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ε β κ : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hκ : 0 < κ)
    (hβ_le : ∀ k : ℕ, betaCurvature (Optimization.euclideanBox μl μu) (m k) (μ k) (Δ k) ≤ β)
    (hcauchy : ∀ k : ℕ, κ * ‖critMeasure (m k) μl μu (μ k)‖ *
      min (‖critMeasure (m k) μl μu (μ k)‖ /
        betaCurvature (Optimization.euclideanBox μl μu) (m k) (μ k) (Δ k)) (Δ k) ≤
      m k (μ k) - m k (checkμ k))
    {k : ℕ} (hχ : ε ≤ ‖critMeasure (m k) μl μu (μ k)‖) :
    0 < m k (μ k) - m k (checkμ k) ∧
      κ * ε * min (ε / β) (Δ k) ≤ m k (μ k) - m k (checkμ k) := by
  have hΔ_pos := (hseq.radius_pos_and_le_max k).1
  have hβk_pos : 0 < betaCurvature (Optimization.euclideanBox μl μu) (m k) (μ k) (Δ k) :=
    lt_of_lt_of_le zero_lt_one (one_le_betaCurvature _ _ _ _)
  have hmin : min (ε / β) (Δ k) ≤ min (‖critMeasure (m k) μl μu (μ k)‖ /
      betaCurvature (Optimization.euclideanBox μl μu) (m k) (μ k) (Δ k)) (Δ k) :=
    min_le_min ((div_le_div_of_nonneg_left hε.le hβk_pos (hβ_le k)).trans
      (div_le_div_of_nonneg_right hχ hβk_pos.le)) le_rfl
  have hm_pos : 0 < min (ε / β) (Δ k) := lt_min (div_pos hε hβ) hΔ_pos
  have hpred : κ * ε * min (ε / β) (Δ k) ≤ m k (μ k) - m k (checkμ k) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hχ hκ.le) hmin hm_pos.le
      (mul_nonneg hκ.le (norm_nonneg _))).trans (hcauchy k)
  exact ⟨lt_of_lt_of_le (mul_pos (mul_pos hκ hε) hm_pos) hpred, hpred⟩

/-- One-step reduction-ratio bound: given `ε > 0`, there exist constants `C > 0` and `δ₀ > 0`
such that whenever `ε ≤ ‖χ_m(μ_k)‖` and `Δ_k ≤ δ₀`, the predicted reduction is positive and
`|ϱ_k - 1| ≤ C * Δ_k`. -/
theorem abs_reduRatio_sub_one_le {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ k : ℕ,
      ε ≤ ‖critMeasure (m k) μl μu (μ k)‖ → Δ k ≤ δ₀ →
        0 < m k (μ k) - m k (checkμ k) ∧ |ϱ k - 1| ≤ C * Δ k := by
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hF_hess, hm_hess⟩ := hreg.exists_hessian_bounds
  obtain ⟨β, hβ, hβ_le⟩ := hreg.exists_beta_bound
  obtain ⟨ξ, hξ, hgrad_err⟩ := hreg.exists_grad_err_bound
  obtain ⟨κ, hκ, hcauchy⟩ := hreg.exists_cauchy_decrease
  set C := (ξ + (1 / 2 : ℝ) * (ζ₁ + ζ₂ - 1)) / (κ * ε)
  have hnum_pos : 0 < ξ + (1 / 2 : ℝ) * (ζ₁ + ζ₂ - 1) := by linarith
  have hκε_pos : 0 < κ * ε := mul_pos hκ.1 hε
  refine ⟨C, div_pos hnum_pos hκε_pos, ε / β, div_pos hε hβ, fun k hχ hΔ ↦ ?_⟩
  have hΔ_pos := (hseq.radius_pos_and_le_max k).1
  obtain ⟨hpred_pos, hpred⟩ := pred_ge_kappa_eps_min hseq hε hβ hκ.1 hβ_le hcauchy hχ
  have hpred_ge : κ * ε * Δ k ≤ m k (μ k) - m k (checkμ k) := by
    rwa [min_eq_right hΔ] at hpred
  refine ⟨hpred_pos, ?_⟩
  rw [hseq.reduRatio_eq_div hpred_pos]
  set pred := m k (μ k) - m k (checkμ k)
  set ared := F (μ k) - F (checkμ k)
  have hquo : |ared / pred - 1| = |ared - pred| / pred := by
    rw [show ared / pred - 1 = (ared - pred) / pred by field_simp [hpred_pos.ne'],
      abs_div, abs_of_pos hpred_pos]
  rw [hquo]
  have herr := abs_actual_sub_predicted_le_with hreg hseq hζ₁ hζ₂ hξ hF_hess hm_hess hgrad_err k
  have hdiv : |ared - pred| / pred ≤
      ((ξ + (1 / 2 : ℝ) * (ζ₁ + ζ₂ - 1)) * (Δ k) ^ 2) / (κ * ε * Δ k) :=
    div_le_div₀ (mul_nonneg hnum_pos.le (sq_nonneg _)) herr (mul_pos hκε_pos hΔ_pos) hpred_ge
  refine hdiv.trans_eq ?_
  dsimp only [C]
  field_simp [hΔ_pos.ne', hκε_pos.ne']

/-- Threshold radius `δ_* > 0` guaranteeing `η₂ ≤ ϱ k` whenever `ε ≤ ‖χ_m(μ_k)‖` and
`Δ k ≤ δ_*`. -/
theorem exists_radius_threshold_very_successful {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δStar > 0, ∀ k : ℕ, ε ≤ ‖critMeasure (m k) μl μu (μ k)‖ → Δ k ≤ δStar → η₂ ≤ ϱ k := by
  obtain ⟨C, hC_pos, δ₀, hδ₀_pos, hbound⟩ := abs_reduRatio_sub_one_le hreg hseq hε
  have hgap : 0 < 1 - η₂ := sub_pos.mpr hseq.η₂_lt_one
  refine ⟨min δ₀ ((1 - η₂) / C), lt_min hδ₀_pos (div_pos hgap hC_pos), fun k hχ hΔ ↦ ?_⟩
  have hratio := (hbound k hχ (hΔ.trans (min_le_left _ _))).2
  have hCΔ : C * Δ k ≤ 1 - η₂ := by
    calc C * Δ k ≤ C * ((1 - η₂) / C) :=
          mul_le_mul_of_nonneg_left (hΔ.trans (min_le_right _ _)) hC_pos.le
      _ = 1 - η₂ := mul_div_cancel₀ _ hC_pos.ne'
  linarith [(abs_le.mp (hratio.trans hCΔ)).1]

/-- If `ε ≤ ‖χ_m(μ_k)‖` for all `k ≥ K`, there cannot be infinitely many successful
iterations `η₁ ≤ ϱ k`. -/
theorem not_infinite_successful_of_norm_critMeasure_ge {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hχ : ∀ k ≥ K, ε ≤ ‖critMeasure (m k) μl μu (μ k)‖) :
    ¬ ∀ N : ℕ, ∃ k ≥ N, η₁ ≤ ϱ k := by
  intro hinf
  obtain ⟨β, hβ, hβ_le⟩ := hreg.exists_beta_bound
  obtain ⟨κ, hκ, hcauchy⟩ := hreg.exists_cauchy_decrease
  obtain ⟨δStar, hδ_pos, hδ⟩ := exists_radius_threshold_very_successful hreg hseq hε
  set cStar := min (Δ K) (γ₁ * δStar)
  have hc_pos : 0 < cStar := lt_min (hseq.radius_pos_and_le_max K).1 (mul_pos hseq.γ₁_pos hδ_pos)
  have hΔ_ge : ∀ k ≥ K, cStar ≤ Δ k := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction n with
    | zero => exact min_le_left _ _
    | succ n ih =>
      have ihn : cStar ≤ Δ (K + n) := ih (Nat.le_add_right K n)
      by_cases hle : Δ (K + n) ≤ δStar
      · exact ihn.trans (hseq.radius_expand (K + n)
          (hδ (K + n) (hχ (K + n) (Nat.le_add_right K n)) hle)).1
      · rw [not_le] at hle
        exact ((min_le_right (Δ K) (γ₁ * δStar)).trans
          (mul_le_mul_of_nonneg_left hle.le hseq.γ₁_pos.le)).trans
          (hseq.radius_ge_gamma1_mul (K + n))
  choose nextSucc hnextSucc using fun n : ℕ ↦ hinf n
  let s : ℕ → ℕ := Nat.rec (nextSucc K) fun _ prev ↦ nextSucc (prev + 1)
  have hs_ge_K : ∀ i : ℕ, K ≤ s i := fun i ↦ by
    induction i with
    | zero => exact (hnextSucc K).1
    | succ i ih => exact ih.trans (Nat.le_of_lt (hnextSucc (s i + 1)).1)
  have hs_lt : ∀ i : ℕ, s i < s (i + 1) := fun i ↦ (hnextSucc (s i + 1)).1
  have hs_succ : ∀ i : ℕ, η₁ ≤ ϱ (s i) := fun i ↦ by
    cases i with
    | zero => exact (hnextSucc K).2
    | succ i => exact (hnextSucc (s i + 1)).2
  have hs_dec : ∀ i : ℕ,
      η₁ * κ * ε * min (ε / β) (Δ (s i)) ≤ F (μ (s i)) - F (μ (s (i + 1))) := by
    intro i
    obtain ⟨hpred_pos, hpred⟩ :=
      pred_ge_kappa_eps_min hseq hε hβ hκ.1 hβ_le hcauchy (hχ (s i) (hs_ge_K i))
    have hratio := hs_succ i
    rw [hseq.reduRatio_eq_div hpred_pos, le_div_iff₀ hpred_pos] at hratio
    have hF_step : η₁ * κ * ε * min (ε / β) (Δ (s i)) ≤ F (μ (s i)) - F (checkμ (s i)) :=
      (le_of_eq (by ring :
        η₁ * κ * ε * min (ε / β) (Δ (s i)) =
          η₁ * (κ * ε * min (ε / β) (Δ (s i))))).trans
        ((mul_le_mul_of_nonneg_left hpred hseq.η₁_pos.le).trans hratio)
    have hnext_eq : μ (s i + 1) = checkμ (s i) := hseq.step_accept (s i) (hs_succ i)
    have hanti : F (μ (s (i + 1))) ≤ F (μ (s i + 1)) := hseq.obj_antitone_le (hs_lt i)
    rw [hnext_eq] at hanti
    linarith
  obtain ⟨lb, hlb⟩ := hreg.F_bddBelow
  have hlb_seq : ∀ i : ℕ, lb ≤ F (μ (s i)) := fun i ↦ hlb ⟨μ (s i), hseq.μ_mem (s i), rfl⟩
  have hc0 : 0 < min (ε / β) cStar := lt_min (div_pos hε hβ) hc_pos
  have hcoef_pos : 0 < η₁ * κ * ε := mul_pos (mul_pos hseq.η₁_pos hκ.1) hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((F (μ (s 0)) - lb) / (η₁ * κ * ε * min (ε / β) cStar))
  have hsum_ub : (N : ℝ) * (η₁ * κ * ε * min (ε / β) cStar) ≤ F (μ (s 0)) - F (μ (s N)) := by
    have hterm : ∀ i : ℕ, η₁ * κ * ε * min (ε / β) cStar ≤
        F (μ (s i)) - F (μ (s (i + 1))) := fun i ↦
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl (hΔ_ge (s i) (hs_ge_K i)))
        hcoef_pos.le).trans (hs_dec i)
    calc (N : ℝ) * (η₁ * κ * ε * min (ε / β) cStar)
        = ∑ _i ∈ Finset.range N, (η₁ * κ * ε * min (ε / β) cStar) := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range N, (F (μ (s i)) - F (μ (s (i + 1)))) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = F (μ (s 0)) - F (μ (s N)) := Finset.sum_range_sub' (fun i ↦ F (μ (s i))) N
  have hN_lt : F (μ (s 0)) - lb < (N : ℝ) * (η₁ * κ * ε * min (ε / β) cStar) :=
    (div_lt_iff₀ (mul_pos hcoef_pos hc0)).mp hN
  linarith [hlb_seq N]

/-- **Lemma 1** (`χ_m` lower-bound version): if `‖χ_m(μ_k)‖ ≥ ε > 0` for all `k ≥ K`, then
`∑ Δ_k < ∞` and `Δ_k → 0`. -/
theorem lemma_delta_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hχ : ∀ k ≥ K, ε ≤ ‖critMeasure (m k) μl μu (μ k)‖) :
    Summable Δ ∧ Filter.Tendsto Δ Filter.atTop (𝓝 0) := by
  have hnot_inf := not_infinite_successful_of_norm_critMeasure_ge hreg hseq hε hχ
  push Not at hnot_inf
  obtain ⟨K', hK'⟩ := hnot_inf
  have hγ₂_nn : 0 ≤ γ₂ := (lt_of_lt_of_le hseq.γ₁_pos hseq.γ₁_le_γ₂).le
  have htail_le : ∀ n : ℕ, Δ (K' + n) ≤ γ₂ ^ n * Δ K' := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hshr := (hseq.radius_shrink (K' + n) (hK' (K' + n) (Nat.le_add_right K' n))).2
      calc Δ (K' + (n + 1)) = Δ (K' + n + 1) := by ring_nf
        _ ≤ γ₂ * Δ (K' + n) := hshr
        _ ≤ γ₂ * (γ₂ ^ n * Δ K') := mul_le_mul_of_nonneg_left ih hγ₂_nn
        _ = γ₂ ^ (n + 1) * Δ K' := by ring
  have hgeom : Summable (fun n : ℕ ↦ γ₂ ^ n * Δ K') :=
    (summable_geometric_of_lt_one hγ₂_nn hseq.γ₂_lt_one).mul_right (Δ K')
  have htail_sum : Summable (fun n : ℕ ↦ Δ (K' + n)) :=
    Summable.of_nonneg_of_le (fun n ↦ (hseq.radius_pos_and_le_max (K' + n)).1.le) htail_le hgeom
  have hsum : Summable Δ := (summable_nat_add_iff K').mp (by simpa [add_comm] using htail_sum)
  exact ⟨hsum, hsum.tendsto_atTop_zero⟩

/-- **Lemma 1** (`χ` lower-bound version): if `‖χ(μ_k)‖ ≥ ε > 0` for all `k ≥ K`, then
`∑ Δ_k < ∞` and `Δ_k → 0`. -/
theorem lemma_delta_zero_of_crit_ge {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hχ : ∀ k ≥ K, ε ≤ ‖critMeasure F μl μu (μ k)‖) :
    Summable Δ ∧ Filter.Tendsto Δ Filter.atTop (𝓝 0) := by
  obtain ⟨ξ, hξ_pos, hbound⟩ := norm_critMeasure_F_le_of_AT4 hreg
  have h1ξ : 0 < 1 + ξ := by linarith
  refine lemma_delta_zero hreg hseq (div_pos hε h1ξ) (K := K) fun k hk ↦ ?_
  rw [div_le_iff₀ h1ξ, mul_comm]
  exact (hχ k hk).trans (hbound k)

/-- **Lemma 2**: if `‖χ_m(μ_k)‖ ≥ ε > 0` for all `k ≥ K`, then `ϱ_k → 1`. -/
theorem lemma_rho_one {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hχ : ∀ k ≥ K, ε ≤ ‖critMeasure (m k) μl μu (μ k)‖) :
    Filter.Tendsto ϱ Filter.atTop (𝓝 1) := by
  have hΔ_zero : Filter.Tendsto Δ Filter.atTop (𝓝 0) :=
    (lemma_delta_zero hreg hseq hε hχ).2
  obtain ⟨C, _, δ₀, hδ₀_pos, hbound⟩ := abs_reduRatio_sub_one_le hreg hseq hε
  have hCΔ : Filter.Tendsto (fun k ↦ C * Δ k) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hΔ_zero.const_mul C
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hΔ_small : ∀ᶠ k in Filter.atTop, Δ k ≤ δ₀ :=
    (hΔ_zero.eventually (Iio_mem_nhds hδ₀_pos)).mono fun _ h ↦ h.le
  have hCΔ_small : ∀ᶠ k in Filter.atTop, C * Δ k < δ := hCΔ.eventually (Iio_mem_nhds hδ)
  filter_upwards [Filter.eventually_ge_atTop K, hΔ_small, hCΔ_small] with k hk hΔk hCk
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound k (hχ k hk) hΔk).2 hCk

private lemma liminf_eq_zero_of_nonneg_io {u : ℕ → ℝ} (hnn : ∀ k : ℕ, 0 ≤ u k)
    (hio : ∀ ε > 0, ∀ K : ℕ, ∃ k ≥ K, u k < ε) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u ∧
      Filter.liminf u Filter.atTop = 0 := by
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hnn)⟩
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u := by
    refine Filter.IsCoboundedUnder.of_frequently_le (a := 1) ?_
    rw [Filter.frequently_atTop]
    intro K
    obtain ⟨k, hk, huk⟩ := hio 1 one_pos K
    exact ⟨k, hk, huk.le⟩
  have hlim : Filter.liminf u Filter.atTop = 0 := by
    refine le_antisymm ?_ (Filter.le_liminf_of_le hcob (Filter.Eventually.of_forall hnn))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine Filter.liminf_le_of_frequently_le ?_ hbdd
    rw [Filter.frequently_atTop]
    intro K
    obtain ⟨k, hk, huk⟩ := hio ε hε K
    exact ⟨k, hk, huk.le⟩
  exact ⟨hbdd, hcob, hlim⟩

/-- **Theorem 2 (Global convergence of Algorithm 1)**: under `(AT1)-(AT6)`, both
`‖χ_m(μ_k)‖` and `‖χ(μ_k)‖` are nonnegative (hence bounded below and cobounded), satisfy
`liminf ‖χ_m(μ_k)‖ = 0` and `liminf ‖χ(μ_k)‖ = 0`, and are simultaneously arbitrarily small
infinitely often. -/
theorem thm_xi_m_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun k ↦ ‖critMeasure (m k) μl μu (μ k)‖) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun k ↦ ‖critMeasure (m k) μl μu (μ k)‖) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun k ↦ ‖critMeasure F μl μu (μ k)‖) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun k ↦ ‖critMeasure F μl μu (μ k)‖) ∧
      Filter.liminf (fun k ↦ ‖critMeasure (m k) μl μu (μ k)‖) Filter.atTop = 0 ∧
      Filter.liminf (fun k ↦ ‖critMeasure F μl μu (μ k)‖) Filter.atTop = 0 ∧
      (∀ ε > 0, ∀ K : ℕ, ∃ k ≥ K,
        ‖critMeasure (m k) μl μu (μ k)‖ < ε ∧ ‖critMeasure F μl μu (μ k)‖ < ε) := by
  have hm_io : ∀ ε > 0, ∀ K : ℕ, ∃ k ≥ K, ‖critMeasure (m k) μl μu (μ k)‖ < ε := by
    intro ε hε K
    by_contra hnone
    push Not at hnone
    have hΔ_zero := (lemma_delta_zero hreg hseq hε hnone).2
    have hϱ_one := lemma_rho_one hreg hseq hε hnone
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
      (hϱ_one.eventually (Ici_mem_nhds hseq.η₂_lt_one))
    have hΔ_mono : ∀ n : ℕ, Δ K₁ ≤ Δ (K₁ + n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hinc := (hseq.radius_expand (K₁ + n) (hK₁ (K₁ + n) (Nat.le_add_right K₁ n))).1
        exact ih.trans (by simpa only [Nat.add_assoc] using hinc)
    obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
      (hΔ_zero.eventually (Iio_mem_nhds (hseq.radius_pos_and_le_max K₁).1))
    linarith [hΔ_mono K₂, hK₂ (K₁ + K₂) (Nat.le_add_left K₂ K₁)]
  obtain ⟨ξ, hξ_pos, hbound⟩ := norm_critMeasure_F_le_of_AT4 hreg
  have hboth_io : ∀ ε > 0, ∀ K : ℕ, ∃ k ≥ K,
      ‖critMeasure (m k) μl μu (μ k)‖ < ε ∧ ‖critMeasure F μl μu (μ k)‖ < ε := by
    intro ε hε K
    have h1ξ : 0 < 1 + ξ := by linarith
    obtain ⟨k, hk, hmk⟩ := hm_io (ε / (1 + ξ)) (div_pos hε h1ξ) K
    have hmk_lt : ‖critMeasure (m k) μl μu (μ k)‖ < ε :=
      lt_of_lt_of_le hmk (div_le_self hε.le (by linarith))
    have hFk_lt : ‖critMeasure F μl μu (μ k)‖ < ε := by
      calc ‖critMeasure F μl μu (μ k)‖
          ≤ (1 + ξ) * ‖critMeasure (m k) μl μu (μ k)‖ := hbound k
        _ < (1 + ξ) * (ε / (1 + ξ)) := mul_lt_mul_of_pos_left hmk h1ξ
        _ = ε := mul_div_cancel₀ _ h1ξ.ne'
    exact ⟨k, hk, hmk_lt, hFk_lt⟩
  obtain ⟨hm_bdd, hm_cob, hm_liminf⟩ := liminf_eq_zero_of_nonneg_io
    (fun k ↦ norm_nonneg _)
    (fun ε hε K ↦ by obtain ⟨k, hk, hmk, _⟩ := hboth_io ε hε K; exact ⟨k, hk, hmk⟩)
  obtain ⟨hF_bdd, hF_cob, hF_liminf⟩ := liminf_eq_zero_of_nonneg_io
    (fun k ↦ norm_nonneg _)
    (fun ε hε K ↦ by obtain ⟨k, hk, _, hFk⟩ := hboth_io ε hε K; exact ⟨k, hk, hFk⟩)
  exact ⟨hm_bdd, hm_cob, hF_bdd, hF_cob, hm_liminf, hF_liminf, hboth_io⟩

/-! ### Augmented Lagrangian outer framework (Algorithm 2) -/

/-- One outer iteration step of the augmented Lagrangian framework (Algorithm 2), updating
`(θ_i, τ_i, π_i, ω_i)` based on whether `‖c(μ_i^*)‖ ≤ π_i`. -/
def augLagOuterStep {d Nc : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Nc))
    (a : ℝ) (μStar : EuclideanSpace ℝ (Fin d))
    (state : EuclideanSpace ℝ (Fin Nc) × ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin Nc) × ℝ × ℝ × ℝ :=
  if ‖c μStar‖ ≤ state.2.2.1 then
    (state.1 - state.2.1 • c μStar, state.2.1,
      state.2.2.1 / state.2.1 ^ (0.9 : ℝ), state.2.2.2 / state.2.1)
  else
    (state.1, a * state.2.1, 1 / (a * state.2.1) ^ (0.1 : ℝ), 1 / (a * state.2.1))

/-- Definitional unfolding of `augLagOuterStep`. -/
lemma augLagOuterStep_def {d Nc : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Nc))
    (a : ℝ) (μStar : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin Nc)) (τ πTol ω : ℝ) :
    augLagOuterStep c a μStar (θ, τ, πTol, ω) =
      if ‖c μStar‖ ≤ πTol then
        (θ - τ • c μStar, τ, πTol / τ ^ (0.9 : ℝ), ω / τ)
      else
        (θ, a * τ, 1 / (a * τ) ^ (0.1 : ℝ), 1 / (a * τ)) := rfl

/-- Outer augmented Lagrangian sequence `i ↦ (θ_i, τ_i, π_i, ω_i)` generated by iterating
`augLagOuterStep` along subproblem iterates `μStar : ℕ → EuclideanSpace ℝ (Fin d)`. -/
def augLagOuterSeq {d Nc : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Nc))
    (a : ℝ) (μStar : ℕ → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin Nc)) (τ₀ π₀ ω₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin Nc) × ℝ × ℝ × ℝ
  | 0 => (θ₀, τ₀, π₀, ω₀)
  | i + 1 => augLagOuterStep c a (μStar i) (augLagOuterSeq c a μStar θ₀ τ₀ π₀ ω₀ i)

/-- Positivity and monotonicity invariants for Algorithm 2: when `1 < a` and
`0 < τ₀, π₀, ω₀`, every outer iterate satisfies `0 < τ_i`, `0 < π_i`, `0 < ω_i`, and
`τ_i ≤ τ_{i+1}`. -/
theorem augLagOuter_pos_invariant {d Nc : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Nc))
    {a : ℝ} (ha : 1 < a) (μStar : ℕ → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin Nc)) {τ₀ π₀ ω₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hπ₀ : 0 < π₀) (hω₀ : 0 < ω₀) :
    ∀ i : ℕ,
      let s := augLagOuterSeq c a μStar θ₀ τ₀ π₀ ω₀ i
      let sNext := augLagOuterSeq c a μStar θ₀ τ₀ π₀ ω₀ (i + 1)
      0 < s.2.1 ∧ 0 < s.2.2.1 ∧ 0 < s.2.2.2 ∧ s.2.1 ≤ sNext.2.1 := by
  have hpos : ∀ i : ℕ,
      let s := augLagOuterSeq c a μStar θ₀ τ₀ π₀ ω₀ i
      0 < s.2.1 ∧ 0 < s.2.2.1 ∧ 0 < s.2.2.2 := fun i ↦ by
    induction i with
    | zero => exact ⟨hτ₀, hπ₀, hω₀⟩
    | succ i ih =>
      rcases ih with ⟨hτ, hπ, hω⟩
      dsimp only [augLagOuterSeq, augLagOuterStep]
      split_ifs
      · exact ⟨hτ, div_pos hπ (Real.rpow_pos_of_pos hτ _), div_pos hω hτ⟩
      · have hτn : 0 < a * (augLagOuterSeq c a μStar θ₀ τ₀ π₀ ω₀ i).2.1 :=
          mul_pos (by linarith) hτ
        exact ⟨hτn, one_div_pos.mpr (Real.rpow_pos_of_pos hτn _), one_div_pos.mpr hτn⟩
  intro i
  obtain ⟨hτ, hπ, hω⟩ := hpos i
  refine ⟨hτ, hπ, hω, ?_⟩
  dsimp only [augLagOuterSeq, augLagOuterStep]
  split_ifs
  · exact le_rfl
  · exact le_mul_of_one_le_left hτ.le ha.le

/-- Existence of an inner trust-region iterate satisfying the `ℓ^∞` optimality criterion for
Step 1 of Algorithm 2, derived from Theorem 2 via `‖x.ofLp‖ ≤ ‖x‖`. -/
theorem exists_inner_iter_linf_crit_le {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {μl μu : Fin d → ℝ} {Dcal : Set (EuclideanSpace ℝ (Fin d))}
    {γ₁ γ₂ Δmax η₁ η₂ : ℝ} {μ checkμ : ℕ → EuclideanSpace ℝ (Fin d)} {Δ ϱ : ℕ → ℝ}
    (hreg : InexactTRRegularity F m μl μu Dcal μ checkμ Δ)
    (hseq : IsInexactTRSeq F m μl μu Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ)
    {ω : ℝ} (hω : 0 < ω) (K : ℕ) :
    ∃ k ≥ K, μ k ∈ Optimization.euclideanBox μl μu ∧
      ‖(μ k - boxProj μl μu (μ k - gradient F (μ k))).ofLp‖ ≤ ω := by
  obtain ⟨_, _, _, _, _, _, hboth⟩ := thm_xi_m_zero hreg hseq
  obtain ⟨k, hk, _, hFk⟩ := hboth ω hω K
  refine ⟨k, hk, hseq.μ_mem k, ?_⟩
  have hneg : μ k - boxProj μl μu (μ k - gradient F (μ k)) = -critMeasure F μl μu (μ k) := by
    rw [critMeasure_def, neg_sub]
  rw [hneg]
  change ‖-(critMeasure F μl μu (μ k)).ofLp‖ ≤ ω
  rw [norm_neg]
  exact (norm_ofLp_le_norm (critMeasure F μl μu (μ k))).trans hFk.le

end

end Papers.arxiv_2405_14827
