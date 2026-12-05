/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v1), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15016.Recurrence

import Mathlib.Analysis.Convex.Jensen

/-!
# Weighted Ergodic Averages, Constants, and Integrability for SMBA

This module develops the weighted averaging operators `\hat{x}_k` and `\hat{w}_k`, convergence
constants `C_{β, c, \mathcal{B}_h}` and `\hat{C}_{β, B_f, \mathcal{B}_h}`, Jensen bounds on
squared feasibility distance and objective suboptimality, optimal-set convexity/closedness helpers,
and measurability and uniform `μ`-integrability APIs used throughout Section 4 of the paper.

## Main declarations

- `smbaConvConst`, `smbaHatConst`: convergence constants `C_{β, c, \mathcal{B}_h}` and
  `\hat{C}_{β, B_f, \mathcal{B}_h}`.
- `isClosed_optSet_feasible`, `convex_optSet_feasible`: closedness and convexity of
  `optSet X f` from `IsStrongSubgradOn Y μ_f f gf`.
- `smbaWeightSum`, `smbaWeightSqSum`: cumulative weight sums `S_k = ∑_{t < k} w_t` and
  squared weight sums `∑_{t < k} w_t ^ 2`.
- `smbaWeightedAvgX`, `smbaWeightedAvgProj`: weighted ergodic iterate `\hat{x}_k` and
  feasible weighted projection `\hat{w}_k`.
- `norm_smbaWeightedAvgX_sub_proj_sq_le`, `infDist_sq_smbaWeightedAvgX_le`,
  `f_smbaWeightedAvgX_sub_optVal_le`: Jensen bounds for squared distance and convex `f`.
- `integrable_infDist_sq_smbaWeightedAvgX`,
  `integrable_norm_smbaWeightedAvgX_sub_const_sq`,
  `integrable_norm_smbaWeightedAvgProj_sub_const_sq`,
  `integrable_norm_smbaWeightedAvgX_sub_proj_sq`,
  `integrable_f_smbaWeightedAvgX_sub_optVal`: measurability and `μ`-integrability under
  `IsBoundedSMBA`.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v1`),
Sections 4.1–4.2:

- Ergodic averages `\hat{x}_k` and `\hat{w}_k` (`Section 4.1` and `Section 4.2`):
  `smbaWeightSum`, `smbaWeightedAvgX`, `smbaWeightedAvgProj`.
- Convergence constants in `\label{lemma_vk_xkSMBA}` and `\label{lemma_main_recc_strconvSMBA}`:
  `smbaConvConst`, `smbaHatConst`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

/-! ### Convergence constants and optimal-set helpers -/

section Constants

/-- Convex convergence constant `C_{β, c, \mathcal{B}_h} = 1 + 2 β (1 - β) / (c \mathcal{B}_h^2)`
appearing in the convex SMBA recurrence. -/
def smbaConvConst (c B_h M_h L_max β : ℝ) : ℝ :=
  1 + 2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)

/-- Definitional equality for `smbaConvConst`. -/
theorem smbaConvConst_def (c B_h M_h L_max β : ℝ) :
    smbaConvConst c B_h M_h L_max β =
      1 + 2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max) :=
  rfl

/-- Strict positivity of `smbaConvConst` when `0 ≤ β ≤ 1` and `0 ≤ c`. -/
theorem smbaConvConst_pos {c B_h M_h L_max β : ℝ} (hc : 0 ≤ c) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 < smbaConvConst c B_h M_h L_max β := by
  rw [smbaConvConst_def]
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h2 : 0 ≤ smbaBhSq B_h M_h L_max := smbaBhSq_nonneg B_h M_h L_max
  have h3 : 0 ≤ 2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max) := by positivity
  linarith

/-- Nonnegativity of `smbaConvConst` when `0 ≤ β ≤ 1` and `0 ≤ c`. -/
theorem smbaConvConst_nonneg {c B_h M_h L_max β : ℝ} (hc : 0 ≤ c) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 ≤ smbaConvConst c B_h M_h L_max β :=
  (smbaConvConst_pos hc hβ0 hβ1).le

/-- Combined gradient-envelope constant `\hat{C}_{β, B_f, \mathcal{B}_h}`:
`(2 c \mathcal{B}_h^2 / (β (1 - β))) * \bar{B}_f^2 + C_{β, c, \mathcal{B}_h} * B_f^2`. -/
def smbaHatConst (c B_h M_h L_max B_f B_f_bar β : ℝ) : ℝ :=
  (2 * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) * B_f_bar ^ 2 +
    smbaConvConst c B_h M_h L_max β * B_f ^ 2

/-- Definitional equality for `smbaHatConst`. -/
theorem smbaHatConst_def (c B_h M_h L_max B_f B_f_bar β : ℝ) :
    smbaHatConst c B_h M_h L_max B_f B_f_bar β =
      (2 * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) * B_f_bar ^ 2 +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 :=
  rfl

/-- Nonnegativity of `smbaHatConst` when `0 ≤ β ≤ 1` and `0 ≤ c`. -/
theorem smbaHatConst_nonneg {c B_h M_h L_max B_f B_f_bar β : ℝ} (hc : 0 ≤ c)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 ≤ smbaHatConst c B_h M_h L_max B_f B_f_bar β := by
  rw [smbaHatConst_def]
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h2 : 0 ≤ smbaBhSq B_h M_h L_max := smbaBhSq_nonneg B_h M_h L_max
  have hconv := smbaConvConst_nonneg (B_h := B_h) (M_h := M_h) (L_max := L_max) hc hβ0 hβ1
  positivity

end Constants

section OptSetHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closedness of `optSet X f` from closedness of `X`, convexity and subgradient assumption on
`Y ⊇ X`, and nonemptiness of `optSet X f`. -/
theorem isClosed_optSet_feasible {Y X : Set E} (hclX : IsClosed X) (hXY : X ⊆ Y)
    {μ_f : ℝ} {f : E → ℝ} {gf : E → E} (hsF : IsStrongSubgradOn Y μ_f f gf)
    (hneXStar : (optSet X f).Nonempty) : IsClosed (optSet X f) :=
  hsF.isClosed_optSet hclX hXY (bddBelow_image_of_optSet_nonempty hneXStar)

/-- Convexity of `optSet X f` from convexity of `X ⊆ Y`, convexity of `Y`, and
`IsStrongSubgradOn Y μ_f f gf`. -/
theorem convex_optSet_feasible {Y X : Set E} (hconvY : Convex ℝ Y) (hconvX : Convex ℝ X)
    (hXY : X ⊆ Y) {μ_f : ℝ} {f : E → ℝ} {gf : E → E} (hsF : IsStrongSubgradOn Y μ_f f gf) :
    Convex ℝ (optSet X f) :=
  convex_optSet hconvX ((hsF.convexOn hconvY).subset hXY hconvX)

end OptSetHelpers

/-! ### Weighted averaging operators, Jensen inequalities, and integrability -/

section WeightedAveraging

/-- Weight sum `S_k = ∑ t ∈ Finset.range k, w t`. -/
def smbaWeightSum (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, w t

/-- Definitional equality for `smbaWeightSum`. -/
theorem smbaWeightSum_def (w : ℕ → ℝ) (k : ℕ) :
    smbaWeightSum w k = ∑ t ∈ Finset.range k, w t :=
  rfl

/-- At `k = 0`, `smbaWeightSum w 0 = 0`. -/
@[simp, grind =]
theorem smbaWeightSum_zero (w : ℕ → ℝ) : smbaWeightSum w 0 = 0 := by
  simp [smbaWeightSum_def]

/-- Recurrence for `smbaWeightSum w (k + 1)`. -/
@[simp, grind =]
theorem smbaWeightSum_succ (w : ℕ → ℝ) (k : ℕ) :
    smbaWeightSum w (k + 1) = smbaWeightSum w k + w k :=
  Finset.sum_range_succ w k

/-- Nonnegativity of `smbaWeightSum w k` when `0 ≤ w t` for `t < k`. -/
theorem smbaWeightSum_nonneg {w : ℕ → ℝ} {k : ℕ} (hw : ∀ t < k, 0 ≤ w t) :
    0 ≤ smbaWeightSum w k :=
  Finset.sum_nonneg fun t ht ↦ hw t (Finset.mem_range.mp ht)

/-- Strict positivity of `smbaWeightSum w k` when `0 < w t` for all `t` and `1 ≤ k`. -/
theorem smbaWeightSum_pos_of_pos {w : ℕ → ℝ} (hw : ∀ t, 0 < w t) {k : ℕ} (hk : 1 ≤ k) :
    0 < smbaWeightSum w k :=
  Finset.sum_pos (fun t _ ↦ hw t) ⟨0, Finset.mem_range.mpr hk⟩

/-- Sum of squared weights `∑ t ∈ Finset.range k, (w t) ^ 2`. -/
def smbaWeightSqSum (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, w t ^ 2

/-- Definitional equality for `smbaWeightSqSum`. -/
theorem smbaWeightSqSum_def (w : ℕ → ℝ) (k : ℕ) :
    smbaWeightSqSum w k = ∑ t ∈ Finset.range k, w t ^ 2 :=
  rfl

/-- At `k = 0`, `smbaWeightSqSum w 0 = 0`. -/
@[simp, grind =]
theorem smbaWeightSqSum_zero (w : ℕ → ℝ) : smbaWeightSqSum w 0 = 0 := by
  simp [smbaWeightSqSum_def]

/-- Recurrence for `smbaWeightSqSum w (k + 1)`. -/
@[simp, grind =]
theorem smbaWeightSqSum_succ (w : ℕ → ℝ) (k : ℕ) :
    smbaWeightSqSum w (k + 1) = smbaWeightSqSum w k + w k ^ 2 :=
  Finset.sum_range_succ (fun t ↦ w t ^ 2) k

/-- Nonnegativity of `smbaWeightSqSum w k`. -/
theorem smbaWeightSqSum_nonneg (w : ℕ → ℝ) (k : ℕ) : 0 ≤ smbaWeightSqSum w k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Any real normed space has a globally convex squared norm `z ↦ ‖z‖ ^ 2`. -/
theorem convexOn_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb' : b = 1 - a := by linarith
  have hdiff : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    rw [hb'] at hnn ⊢
    linarith
  exact hsq.trans hdiff

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Weighted ergodic average iterate `\hat{x}_k = (∑_{t < k} w_t x_t) / S_k`
for a weight sequence `w : ℕ → ℝ`. -/
def smbaWeightedAvgX (Y : Set E) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (w : ℕ → ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) : E :=
  (smbaWeightSum w k)⁻¹ •
    ∑ t ∈ Finset.range k, w t • smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t

/-- Definitional equality for `smbaWeightedAvgX`. -/
theorem smbaWeightedAvgX_def (Y : Set E) (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (w : ℕ → ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k =
      (smbaWeightSum w k)⁻¹ •
        ∑ t ∈ Finset.range k, w t • smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t :=
  rfl

/-- Weighted average of feasible projections
`\hat{w}_k = (∑_{t < k} w_t Π_X(x_t)) / S_k`. -/
def smbaWeightedAvgProj (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (w : ℕ → ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) : E :=
  (smbaWeightSum w k)⁻¹ •
    ∑ t ∈ Finset.range k, w t •
      hilbertProj X hneX hclX hconvX (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t)

/-- Definitional equality for `smbaWeightedAvgProj`. -/
theorem smbaWeightedAvgProj_def (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (w : ℕ → ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀ ξ k =
      (smbaWeightSum w k)⁻¹ •
        ∑ t ∈ Finset.range k, w t •
          hilbertProj X hneX hclX hconvX (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) :=
  rfl

omit [CompleteSpace E] in
private lemma inv_smul_sum_eq_sum_div {w : ℕ → ℝ} {k : ℕ} (z : ℕ → E) :
    (smbaWeightSum w k)⁻¹ • ∑ t ∈ Finset.range k, w t • z t =
      ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) • z t := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_smul, div_eq_inv_mul]

private lemma sum_div_weightSum_eq_one {w : ℕ → ℝ} {k : ℕ} (hw : smbaWeightSum w k ≠ 0) :
    ∑ t ∈ Finset.range k, w t / smbaWeightSum w k = 1 := by
  rw [← Finset.sum_div, ← smbaWeightSum_def, div_self hw]

/-- Whenever `x₀ ∈ Y`, `0 ≤ w t` (`t < k`), and `0 < smbaWeightSum w k`, the weighted average
`\hat{x}_k` belongs to `Y`. -/
theorem smbaWeightedAvgX_mem (Y : Set E) (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) {w : ℕ → ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) (ξ : ℕ → Ω) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k ∈ Y := by
  rw [smbaWeightedAvgX_def, inv_smul_sum_eq_sum_div]
  refine hconvY.sum_mem (fun t ht ↦ div_nonneg (hw_nn t (Finset.mem_range.mp ht)) hw_pos.le)
    (sum_div_weightSum_eq_one hw_pos.ne') fun t _ ↦ ?_
  exact smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ ξ t

/-- Whenever `0 ≤ w t` (`t < k`) and `0 < smbaWeightSum w k`, the weighted average of projections
`\hat{w}_k` belongs unconditionally to the feasible set `X`. -/
theorem smbaWeightedAvgProj_mem (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) {w : ℕ → ℝ} (x₀ : E) (ξ : ℕ → Ω) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀ ξ k ∈ X := by
  rw [smbaWeightedAvgProj_def, inv_smul_sum_eq_sum_div]
  refine hconvX.sum_mem (fun t ht ↦ div_nonneg (hw_nn t (Finset.mem_range.mp ht)) hw_pos.le)
    (sum_div_weightSum_eq_one hw_pos.ne') fun t _ ↦ ?_
  exact hilbertProj_mem X hneX hclX hconvX _

/-- Jensen's inequality on `‖·‖^2` for weighted averages:
`‖\hat{x}_k - \hat{w}_k‖^2 ≤ (S_k)⁻¹ * ∑_{t < k} w_t * dist^2(x_t, X)`. -/
theorem norm_smbaWeightedAvgX_sub_proj_sq_le (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) {w : ℕ → ℝ} (x₀ : E) (ξ : ℕ → Ω) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k -
        smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀ ξ k‖ ^ 2 ≤
      (smbaWeightSum w k)⁻¹ *
        ∑ t ∈ Finset.range k, w t *
          Metric.infDist (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) X ^ 2 := by
  have hdiff :
      smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k -
          smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀ ξ k =
        ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) •
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t -
            hilbertProj X hneX hclX hconvX
              (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t)) := by
    rw [smbaWeightedAvgX_def, smbaWeightedAvgProj_def, inv_smul_sum_eq_sum_div,
      inv_smul_sum_eq_sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← smul_sub]
  have hjensen := convexOn_norm_sq.map_sum_le
    (t := Finset.range k)
    (w := fun t ↦ w t / smbaWeightSum w k)
    (p := fun t ↦ smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t -
      hilbertProj X hneX hclX hconvX (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t))
    (fun t ht ↦ div_nonneg (hw_nn t (Finset.mem_range.mp ht)) hw_pos.le)
    (sum_div_weightSum_eq_one hw_pos.ne')
    (fun _ _ ↦ Set.mem_univ _)
  rw [hdiff]
  refine hjensen.trans_eq ?_
  simp only [smul_eq_mul, ← infDist_sq_eq_norm_sub_hilbertProj_sq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Squared distance of the weighted average `\hat{x}_k` to `X` is bounded above by
`‖\hat{x}_k - \hat{w}_k‖^2`. -/
theorem infDist_sq_smbaWeightedAvgX_le (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) {w : ℕ → ℝ} (x₀ : E) (ξ : ℕ → Ω) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    Metric.infDist (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k) X ^ 2 ≤
      ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k -
        smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀ ξ k‖ ^ 2 := by
  have hw_mem := smbaWeightedAvgProj_mem Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β
    x₀ ξ hw_nn hw_pos
  have hdist := Metric.infDist_le_dist_of_mem
    (x := smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k) hw_mem
  rw [dist_eq_norm] at hdist
  exact pow_le_pow_left₀ Metric.infDist_nonneg hdist 2

/-- Jensen's inequality on convex `f` for weighted averages:
`f(\hat{x}_k) - optVal X f ≤ (S_k)⁻¹ * ∑_{t < k} w_t * (f(x_t) - optVal X f)`. -/
theorem f_smbaWeightedAvgX_sub_optVal_le (Y X : Set E) (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {μ_f : ℝ} {f : E → ℝ} {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ_f f gf) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) {w : ℕ → ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) (ξ : ℕ → Ω) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k) - optVal X f ≤
      (smbaWeightSum w k)⁻¹ *
        ∑ t ∈ Finset.range k, w t *
          (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) - optVal X f) := by
  have hjensen := (hsF.convexOn hconvY).map_sum_le
    (t := Finset.range k)
    (w := fun t ↦ w t / smbaWeightSum w k)
    (p := fun t ↦ smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t)
    (fun t ht ↦ div_nonneg (hw_nn t (Finset.mem_range.mp ht)) hw_pos.le)
    (sum_div_weightSum_eq_one hw_pos.ne')
    (fun t _ ↦ smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ ξ t)
  rw [smbaWeightedAvgX_def, inv_smul_sum_eq_sum_div]
  simp only [smul_eq_mul] at hjensen
  have heq : ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) * optVal X f = optVal X f := by
    rw [← Finset.sum_mul, sum_div_weightSum_eq_one hw_pos.ne', one_mul]
  have hrhs : (smbaWeightSum w k)⁻¹ *
        ∑ t ∈ Finset.range k, w t *
          (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) - optVal X f) =
      ∑ t ∈ Finset.range k,
        (w t / smbaWeightSum w k) * f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) -
          optVal X f := by
    calc
      (smbaWeightSum w k)⁻¹ *
          ∑ t ∈ Finset.range k, w t *
            (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) - optVal X f)
        = ∑ t ∈ Finset.range k,
            ((w t / smbaWeightSum w k) * f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) -
              (w t / smbaWeightSum w k) * optVal X f) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            ring
      _ = ∑ t ∈ Finset.range k,
            (w t / smbaWeightSum w k) * f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) -
          ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) * optVal X f :=
          Finset.sum_sub_distrib _ _
      _ = _ := by rw [heq]
  linarith

omit [CompleteSpace E] in
private lemma norm_weightedAvg_sub_const_le {w : ℕ → ℝ} {k : ℕ} (hw_nn : ∀ t < k, 0 ≤ w t)
    (hw_pos : 0 < smbaWeightSum w k) (z : ℕ → E) (y : E) {C : ℝ}
    (hz : ∀ t < k, ‖z t - y‖ ≤ C) :
    ‖(smbaWeightSum w k)⁻¹ • ∑ t ∈ Finset.range k, w t • z t - y‖ ≤ C := by
  have hsum1 : ∑ t ∈ Finset.range k, w t / smbaWeightSum w k = 1 :=
    sum_div_weightSum_eq_one hw_pos.ne'
  have hsplit : (smbaWeightSum w k)⁻¹ • ∑ t ∈ Finset.range k, w t • z t - y =
      ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) • (z t - y) := by
    rw [inv_smul_sum_eq_sum_div]
    calc
      ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) • z t - y
        = ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) • z t -
            (∑ t ∈ Finset.range k, w t / smbaWeightSum w k) • y := by rw [hsum1, one_smul]
      _ = ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) • (z t - y) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [smul_sub]
  rw [hsplit]
  have hterm : ∀ t ∈ Finset.range k,
      ‖(w t / smbaWeightSum w k) • (z t - y)‖ ≤ (w t / smbaWeightSum w k) * C := fun t ht ↦ by
    have ht_lt : t < k := Finset.mem_range.mp ht
    have hwt : 0 ≤ w t / smbaWeightSum w k := div_nonneg (hw_nn t ht_lt) hw_pos.le
    rw [norm_smul, Real.norm_of_nonneg hwt]
    exact mul_le_mul_of_nonneg_left (hz t ht_lt) hwt
  calc
    ‖∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) • (z t - y)‖
      ≤ ∑ t ∈ Finset.range k, ‖(w t / smbaWeightSum w k) • (z t - y)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) * C := Finset.sum_le_sum hterm
    _ = C := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Uniform pathwise norm bound on `‖\hat{x}_k - y‖` for any `y ∈ X`. -/
theorem norm_smbaWeightedAvgX_sub_const_le {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {α : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {w : ℕ → ℝ} (x₀ : E) (ξ : ℕ → Ω)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h)
    {y : E} (hy : y ∈ X) {k : ℕ} (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ ξ k - y‖ ≤
      ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f := by
  have hyF : y ∈ feasibleSet Y h := hX ▸ hy
  rw [smbaWeightedAvgX_def]
  refine norm_weightedAvg_sub_const_le hw_nn hw_pos _ y fun t ht ↦ ?_
  have hbd := norm_smbaSeqX_sub_le hneY hclY hconvY hs hh hβ0 hβ1 x₀ ξ hb hyF t
  have hsum_le : ∑ j ∈ Finset.range t, |α j| ≤ ∑ j ∈ Finset.range k, |α j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht.le) fun _ _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B_f := hb.nonneg_B_f
  nlinarith

/-- Uniform pathwise norm bound on `‖\hat{w}_k - y‖` for any `y ∈ X`. -/
theorem norm_smbaWeightedAvgProj_sub_const_le {Y X : Set E} (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {α : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {w : ℕ → ℝ} (x₀ : E) (ξ : ℕ → Ω)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h)
    {y : E} (hy : y ∈ X) {k : ℕ} (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀ ξ k - y‖ ≤
      ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f := by
  have hyF : y ∈ feasibleSet Y h := hX ▸ hy
  rw [smbaWeightedAvgProj_def]
  refine norm_weightedAvg_sub_const_le hw_nn hw_pos _ y fun t ht ↦ ?_
  have hnonexp := norm_hilbertProj_sub_hilbertProj_le X hneX hclX hconvX
    (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) y
  rw [hilbertProj_eq_self hneX hclX hconvX hy] at hnonexp
  have hbd := norm_smbaSeqX_sub_le hneY hclY hconvY hs hh hβ0 hβ1 x₀ ξ hb hyF t
  have hsum_le : ∑ j ∈ Finset.range t, |α j| ≤ ∑ j ∈ Finset.range k, |α j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht.le) fun _ _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B_f := hb.nonneg_B_f
  nlinarith

section WeightedMeasurabilityAndIntegrability

variable {S : Type*} [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace S]

/-- Borel measurability of the weighted average iterate `s ↦ smbaWeightedAvgX ... s k`. -/
theorem measurable_smbaWeightedAvgX (Y : Set E) (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    (α : ℕ → ℝ) (β : ℝ) (w : ℕ → ℝ) (x₀ : E) {ξ : ℕ → S → Ω} (hm_ξ : ∀ n : ℕ, Measurable (ξ n))
    (k : ℕ) :
    Measurable (fun s ↦
      smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k) := by
  have hsum : Measurable (fun s ↦ ∑ t ∈ Finset.range k, w t •
      smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) := by
    refine Finset.measurable_sum (Finset.range k) fun t _ ↦ ?_
    exact (measurable_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hm_ξ t).const_smul
      (w t)
  exact hsum.const_smul (smbaWeightSum w k)⁻¹

/-- Borel measurability of `s ↦ smbaWeightedAvgProj ... s k`. -/
theorem measurable_smbaWeightedAvgProj (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    (α : ℕ → ℝ) (β : ℝ) (w : ℕ → ℝ) (x₀ : E) {ξ : ℕ → S → Ω} (hm_ξ : ∀ n : ℕ, Measurable (ξ n))
    (k : ℕ) :
    Measurable (fun s ↦
      smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀
        (fun t ↦ ξ t s) k) := by
  have hsum : Measurable (fun s ↦ ∑ t ∈ Finset.range k, w t • hilbertProj X hneX hclX hconvX
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t)) := by
    refine Finset.measurable_sum (Finset.range k) fun t _ ↦ ?_
    have hproj := (measurable_hilbertProj X hneX hclX hconvX).comp
      (measurable_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hm_ξ t)
    exact hproj.const_smul (w t)
  exact hsum.const_smul (smbaWeightSum w k)⁻¹

private lemma integrable_of_measurable_abs_le {μ : Measure S} [IsProbabilityMeasure μ]
    {g : S → ℝ} (hg : Measurable g) {C : ℝ} (hbd : ∀ s : S, |g s| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hbd s)

/-- Uniform sample-path bound and `μ`-integrability for `Metric.infDist (\hat{x}_k) X ^ 2`. -/
theorem integrable_infDist_sq_smbaWeightedAvgX {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {w : ℕ → ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    Integrable (fun s ↦ Metric.infDist
      (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k) X ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  obtain ⟨y, hy⟩ := hneX
  set C : ℝ := ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  have hm := (measurable_infDist_sq X).comp
    (measurable_smbaWeightedAvgX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β w x₀ hξ.measurable k)
  refine integrable_of_measurable_abs_le hm (C := C ^ 2) fun s ↦ ?_
  have hdist : Metric.infDist
      (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k) X ≤ C := by
    refine (Metric.infDist_le_dist_of_mem hy).trans ?_
    rw [dist_eq_norm]
    exact norm_smbaWeightedAvgX_sub_const_le hneY hclY hconvY hX hs hh hβ0 hβ1 x₀
      (fun t ↦ ξ t s) (hb s) hy hw_nn hw_pos
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ Metric.infDist_nonneg hdist 2

/-- Uniform sample-path bound and `μ`-integrability for `‖\hat{x}_k - y‖ ^ 2`
for any `y ∈ X`. -/
theorem integrable_norm_smbaWeightedAvgX_sub_const_sq {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {w : ℕ → ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {y : E} (hy : y ∈ X) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    Integrable (fun s ↦
      ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k - y‖ ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  set C : ℝ := ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  have hm := measurable_norm_sub_const_sq
    (measurable_smbaWeightedAvgX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β w x₀ hξ.measurable k)
    y
  refine integrable_of_measurable_abs_le hm (C := C ^ 2) fun s ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_smbaWeightedAvgX_sub_const_le hneY hclY hconvY hX hs hh hβ0 hβ1 x₀ (fun t ↦ ξ t s)
      (hb s) hy hw_nn hw_pos) 2

/-- Uniform sample-path bound and `μ`-integrability for `‖\hat{w}_k - y‖ ^ 2`
for any `y ∈ X`. -/
theorem integrable_norm_smbaWeightedAvgProj_sub_const_sq {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {w : ℕ → ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {y : E} (hy : y ∈ X) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    Integrable (fun s ↦
      ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀
        (fun t ↦ ξ t s) k - y‖ ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  set C : ℝ := ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  have hm := measurable_norm_sub_const_sq
    (measurable_smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY hm_gf hm_h hm_gh hm_L α
      β w x₀ hξ.measurable k) y
  refine integrable_of_measurable_abs_le hm (C := C ^ 2) fun s ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_smbaWeightedAvgProj_sub_const_le hneX hclX hconvX hneY hclY hconvY hX hs hh hβ0 hβ1 x₀
      (fun t ↦ ξ t s) (hb s) hy hw_nn hw_pos) 2

/-- Uniform sample-path bound and `μ`-integrability for `‖\hat{x}_k - \hat{w}_k‖ ^ 2`. -/
theorem integrable_norm_smbaWeightedAvgX_sub_proj_sq {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {w : ℕ → ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    Integrable (fun s ↦
      ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k -
        smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀
          (fun t ↦ ξ t s) k‖ ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have ⟨y, hy⟩ := hneX
  set C : ℝ := ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  have hm := ((measurable_smbaWeightedAvgX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β w x₀
      hξ.measurable k).sub
    (measurable_smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY hm_gf hm_h hm_gh hm_L α
      β w x₀ hξ.measurable k)).norm.pow_const 2
  refine integrable_of_measurable_abs_le hm (C := (2 * C) ^ 2) fun s ↦ ?_
  have hx := norm_smbaWeightedAvgX_sub_const_le hneY hclY hconvY hX hs hh hβ0 hβ1 x₀
    (fun t ↦ ξ t s) (hb s) hy hw_nn hw_pos
  have hw := norm_smbaWeightedAvgProj_sub_const_le hneX hclX hconvX hneY hclY hconvY hX hs hh hβ0
    hβ1 x₀ (fun t ↦ ξ t s) (hb s) hy hw_nn hw_pos
  have htri :
      ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k -
          smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀
            (fun t ↦ ξ t s) k‖ ≤
        2 * C := by
    calc
      ‖_ - _‖ ≤
          ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k - y‖ +
          ‖y - smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀
            (fun t ↦ ξ t s) k‖ := norm_sub_le_norm_sub_add_norm_sub _ y _
      _ ≤ C + C := by rw [norm_sub_rev y _]; exact add_le_add hx hw
      _ = 2 * C := by ring
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Uniform sample-path bound and `μ`-integrability for `f(\hat{x}_k) - optVal X f`. -/
theorem integrable_f_smbaWeightedAvgX_sub_optVal {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {f : E → ℝ} {gf : E → E} {μ_f : ℝ}
    (hsF : IsStrongSubgradOn Y μ_f f gf) (hneXStar : (optSet X f).Nonempty)
    {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ} {α : ℕ → ℝ} {β : ℝ} {w : ℕ → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) :
    Integrable (fun s ↦
      f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k) -
        optVal X f) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  obtain ⟨xStar, hxStar⟩ := hneXStar
  have hxStarX : xStar ∈ X := optSet_subset X f hxStar
  have hxStarY : xStar ∈ Y := (hX ▸ feasibleSet_subset_left Y h) hxStarX
  have hfStar : f xStar = optVal X f := f_eq_optVal_of_mem_optSet hxStar
  set C : ℝ := ‖x₀ - xStar‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  set M : ℝ := max B_f ‖gf xStar‖ * C
  have hm : Measurable (fun s ↦
      f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k) -
        optVal X f) :=
    (hm_f.comp (measurable_smbaWeightedAvgX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β w x₀
      hξ.measurable k)).sub measurable_const
  refine integrable_of_measurable_abs_le hm (C := M) fun s ↦ ?_
  set avg := smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β w x₀ (fun t ↦ ξ t s) k
  have havgY : avg ∈ Y := smbaWeightedAvgX_mem Y hneY hclY hconvY gf h gh L α β hx₀
    (fun t ↦ ξ t s) hw_nn hw_pos
  have hnorm_avg : ‖avg - xStar‖ ≤ C :=
    norm_smbaWeightedAvgX_sub_const_le hneY hclY hconvY hX hs hh hβ0 hβ1 x₀ (fun t ↦ ξ t s)
      (hb s) hxStarX hw_nn hw_pos
  have hC0 : 0 ≤ C := (norm_nonneg (avg - xStar)).trans hnorm_avg
  have hlo : -M ≤ f avg - optVal X f := by
    have htan := hsF.tangent_le hxStarY havgY
    have hmu : 0 ≤ μ_f / 2 * ‖avg - xStar‖ ^ 2 :=
      mul_nonneg (div_nonneg hsF.nonneg zero_le_two) (sq_nonneg _)
    have hcs : -⟪gf xStar, avg - xStar⟫ ≤ ‖gf xStar‖ * ‖avg - xStar‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-(gf xStar)) (avg - xStar)
    have hmul : ‖gf xStar‖ * ‖avg - xStar‖ ≤ ‖gf xStar‖ * C :=
      mul_le_mul_of_nonneg_left hnorm_avg (norm_nonneg _)
    have hmle : ‖gf xStar‖ * C ≤ M := mul_le_mul_of_nonneg_right (le_max_right _ _) hC0
    linarith
  have hup : f avg - optVal X f ≤ M := by
    have hj := f_smbaWeightedAvgX_sub_optVal_le Y X hneY hclY hconvY hsF h gh L α β hx₀
      (fun t ↦ ξ t s) hw_nn hw_pos
    have hterm : ∀ t ∈ Finset.range k,
        w t * (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
          optVal X f) ≤ w t * M := fun t ht ↦ by
      have hwt : 0 ≤ w t := hw_nn t (Finset.mem_range.mp ht)
      refine mul_le_mul_of_nonneg_left ?_ hwt
      set xt := smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t
      have hxtY : xt ∈ Y := smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ _ t
      have htan := hsF.tangent_le hxtY hxStarY
      have hmu : 0 ≤ μ_f / 2 * ‖xStar - xt‖ ^ 2 :=
        mul_nonneg (div_nonneg hsF.nonneg zero_le_two) (sq_nonneg _)
      have hcs : -⟪gf xt, xStar - xt⟫ ≤ ‖gf xt‖ * ‖xStar - xt‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-(gf xt)) (xStar - xt)
      have hgf : ‖gf xt‖ ≤ B_f := (hb s t).2.1
      have hx_norm : ‖xt - xStar‖ ≤ C := by
        have hbd := norm_smbaSeqX_sub_le hneY hclY hconvY hs hh hβ0 hβ1 x₀ (fun j ↦ ξ j s) (hb s)
          (hX ▸ hxStarX) t
        have hsum_le : ∑ j ∈ Finset.range t, |α j| ≤ ∑ j ∈ Finset.range k, |α j| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Finset.mem_range.mp ht).le) fun _ _ _ ↦ abs_nonneg _
        have hB : 0 ≤ B_f := (hb s).nonneg_B_f
        nlinarith
      rw [norm_sub_rev] at hcs
      have hmul : ‖gf xt‖ * ‖xt - xStar‖ ≤ B_f * C :=
        mul_le_mul hgf hx_norm (norm_nonneg _) ((norm_nonneg _).trans hgf)
      have hmle : B_f * C ≤ M := mul_le_mul_of_nonneg_right (le_max_left _ _) hC0
      linarith
    have hsum_le :
        ∑ t ∈ Finset.range k, w t *
            (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
              optVal X f) ≤
          smbaWeightSum w k * M := by
      calc
        ∑ t ∈ Finset.range k, _ ≤ ∑ t ∈ Finset.range k, w t * M := Finset.sum_le_sum hterm
        _ = smbaWeightSum w k * M := by rw [← Finset.sum_mul, smbaWeightSum_def]
    calc
      f avg - optVal X f
        ≤ (smbaWeightSum w k)⁻¹ *
            ∑ t ∈ Finset.range k, w t *
              (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
                optVal X f) := hj
      _ ≤ (smbaWeightSum w k)⁻¹ * (smbaWeightSum w k * M) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hw_pos.le)
      _ = M := by field_simp [hw_pos.ne']
  exact abs_le.mpr ⟨hlo, hup⟩

end WeightedMeasurabilityAndIntegrability

end WeightedAveraging

end Papers.arxiv_2402_15016

end
