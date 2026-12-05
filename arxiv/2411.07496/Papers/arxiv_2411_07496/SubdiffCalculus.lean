module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_07496.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Subdifferential Quotient Calculus, Smoothing Properties, and Power Bounds for `arXiv:2411.07496`

Subdifferential quotient rules, critical-point relations, Nesterov smoothing and proximal subproblem
identities, and step-schedule power bounds for Ganzhao Yuan, *ADMM for Structured Fractional
Minimization* (`arXiv:2411.07496`).

## Main declarations
* `IsCalmAt`, `isCalmAt_of_lipschitz`, `frechetSubdiff_extQuotient_eq`,
  `frechetSubdiff_extQuotient_of_hasGradientAt`, `frechetSubdiff_extQuotient_subset_of_convexOn`.
* `isCriticalPoint_of_zero_mem_innerFrechetSubdiff`, `exists_criticalPoint_not_frechetStationary`,
  `eq_and_isCriticalPoint_of_isEpsCriticalPoint_zero`,
  `isEpsCriticalPoint_zero_iff_isCriticalPoint`.
* `lemma_extended_moreau_decomposition`, `lemma_nesterov_smoothing`,
  `lemma_nesterov_smoothing_strict_pos_counterexample`, `lemma_y_subproblem`.
* `smoothSeq_ratio_sub_one_sq_le_of_two_le`, `lemma_bound_mumumu`, `lemma_lp_bounds`,
  `lemma_lp_bounds_2`.

## Source correspondence
* `main.tex` (`arXiv:2411.07496`): `main.tex:260-291`, `615`,
  `890-954`, `1011-1106`.

## Formalization notes
* `\label{lemma:nesterov:smoothing}`(b) (`main.tex:276`) states strict `0 < h(y) - h_μ(y)`, refuted
  at `y = 0` for `h(y) = ‖y‖` by `lemma_nesterov_smoothing_strict_pos_counterexample`; we prove
  `0 ≤ h(y) - h_μ(y) ≤ (μ / 2) C_h²`. See `Papers/arxiv_2411_07496/README.md`.
-/

public section
noncomputable section
namespace Papers.arxiv_2411_07496

open Filter Set Topology VariationalAnalysis Optimization
open scoped ENNReal NNReal Pointwise InnerProductSpace Gradient

section CalmnessDefs
variable {X : Type*} [SeminormedAddCommGroup X]

/-- Pointwise calmness of `g : X → ℝ` at `x : X`: local linear oscillation bound near `x`. -/
def IsCalmAt (g : X → ℝ) (x : X) : Prop :=
  ∃ ε > 0, ∃ κ > 0, ∀ x', ‖x' - x‖ < ε → |g x - g x'| ≤ κ * ‖x - x'‖

theorem isCalmAt_def (g : X → ℝ) (x : X) :
    IsCalmAt g x = (∃ ε > 0, ∃ κ > 0, ∀ x', ‖x' - x‖ < ε → |g x - g x'| ≤ κ * ‖x - x'‖) := by rfl

@[simp] theorem isCalmAt_iff {g : X → ℝ} {x : X} :
    IsCalmAt g x ↔ ∃ ε > 0, ∃ κ > 0, ∀ x', ‖x' - x‖ < ε → |g x - g x'| ≤ κ * ‖x - x'‖ := by rfl

/-- Every globally `C`-Lipschitz function (`0 ≤ C`) is calm at every point. -/
theorem isCalmAt_of_lipschitz {g : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hlip : ∀ x x', |g x - g x'| ≤ C * ‖x
    - x'‖) (x : X) : IsCalmAt g x :=
  ⟨1, zero_lt_one, C + 1, by positivity, fun x' _ ↦
    (hlip x x').trans (by nlinarith [norm_nonneg (x - x')])⟩
end CalmnessDefs

section SubdiffHelpers
private lemma ereal_mul_ne_bot {X : Type*} {φ : X → EReal} {c : ℝ} (hc : 0 < c) (hb : ∀ z, φ z ≠ ⊥)
    (z : X) : (c : EReal) * φ z ≠ ⊥ := by
  cases hz : φ z using EReal.rec with
  | bot => exact (hb z hz).elim
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma ereal_mul_sub_coe_ne_bot {X : Type*} {φ : X → EReal} {ψ : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ z, φ z ≠ ⊥) (z : X) : (c : EReal) * φ z - (ψ z : EReal) ≠ ⊥ := by
  cases hz : φ z using EReal.rec with
  | bot => exact (hb z hz).elim
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe _ => rw [← EReal.coe_mul, ← EReal.coe_sub]; exact EReal.coe_ne_bot _

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma mem_innerFrechetSubdiff_coe_of_quad {φ : X → ℝ} {x v : X} {K : ℝ} (hK : 0 ≤ K) (hle :
    ∀ z, φ x + ⟪v, z - x⟫_ℝ - K * ‖z - x‖ ^ 2 ≤ φ z) : v ∈ innerFrechetSubdiff (fun z ↦ (φ z :
    EReal)) x :=
  mem_innerFrechetSubdiff_iff_exists_pos.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦
    ⟨(ε / 2) / (K + 1), div_pos (half_pos hε) (by positivity), fun z hz ↦ by
      have hbd : (K + 1) * ‖z - x‖ ≤ ε / 2 := (mul_le_mul_of_nonneg_left hz.le
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
      nlinarith [hle z, norm_nonneg (z - x), sq_nonneg ‖z - x‖,
        mul_le_mul_of_nonneg_right hbd (norm_nonneg (z - x))]⟩⟩

private lemma add_mem_innerFrechetSubdiff {f g : X → EReal} {x v₁ v₂ : X} (hf : ∀ z, f z ≠ ⊥) (hg :
    ∀ z, g z ≠ ⊥) (h₁ : v₁ ∈ innerFrechetSubdiff f x) (h₂ : v₂ ∈ innerFrechetSubdiff g x) : v₁ + v₂
    ∈ innerFrechetSubdiff (fun z ↦ f z + g z) x := by
  rw [mem_innerFrechetSubdiff_iff, map_add]; exact add_mem_frechetSubdiff hf hg h₁ h₂
end SubdiffHelpers

section QuotientRules
open NonsmoothOptimization
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma isCalmAt_of_hasGradientAt [CompleteSpace X] {φ₂ : X → ℝ} {x g₂ : X} (hg :
    HasGradientAt φ₂ g₂ x) : IsCalmAt φ₂ x := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hg.hasFDerivAt.isLittleO.bound zero_lt_one)
  refine ⟨ε, hε, ‖g₂‖ + 1, by positivity, fun x' hx' ↦ ?_⟩
  have he := hb (Metric.mem_ball.2 (by rwa [dist_eq_norm])); dsimp only [mem_ofPred_eq] at he
  rw [Real.norm_eq_abs, one_mul, InnerProductSpace.toDual_apply_apply] at he
  rw [abs_sub_comm (φ₂ x), norm_sub_rev x x', abs_le]
  constructor <;> linarith [abs_le.1 he, abs_le.1 (abs_real_inner_le_norm g₂ (x' - x))]

private lemma smul_innerFrechetSubdiff_subset {φ : X → EReal} {x : X} {c : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hx : x ∈ effDom φ) (hc : 0 < c) : c • innerFrechetSubdiff φ x ⊆ innerFrechetSubdiff (fun z ↦ (c
    : EReal) * φ z) x := by
  have hcx : (c : EReal) * φ x = ((c * (φ x).toReal : ℝ) : EReal) := by
    rw [EReal.coe_mul, EReal.coe_toReal (ne_top_of_mem_effDom hx) (hbot x)]
  rintro _ ⟨v, hv, rfl⟩; rw [mem_innerFrechetSubdiff_iff_exists_pos] at hv ⊢
  refine ⟨hcx ▸ EReal.coe_ne_bot _, hcx ▸ EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hle⟩ := hv.2.2 (ε / c) (div_pos hε hc); refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  cases hyv : φ y using EReal.rec with
  | bot => exact (hbot y hyv).elim
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe _ =>
    have h1 := mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 (hyv ▸ hle y hy)) hc.le
    rw [hcx, EReal.toReal_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff, inner_smul_left,
      RCLike.conj_to_real]
    linarith [show c * ((φ x).toReal + ⟪v, y - x⟫_ℝ - ε / c * ‖y - x‖) =
      c * (φ x).toReal + c * ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ by field_simp [hc.ne']]

private lemma innerFrechetSubdiff_const_mul {φ₁ : X → EReal} {x : X} {c : ℝ} (hbot : ∀ z, φ₁ z ≠ ⊥)
    (hx : x ∈ effDom φ₁) (hc : 0 < c) : innerFrechetSubdiff (fun z ↦ (c : EReal) * φ₁ z) x = c •
    innerFrechetSubdiff φ₁ x := by
  refine Subset.antisymm (fun w hw ↦ ?_) (smul_innerFrechetSubdiff_subset hbot hx hc)
  have hx' : x ∈ effDom (fun z ↦ (c : EReal) * φ₁ z) := by
    rw [mem_effDom_iff_ne_top, ← EReal.coe_toReal (ne_top_of_mem_effDom hx) (hbot x),
      ← EReal.coe_mul]; exact EReal.coe_ne_top _
  have hfun : (fun z ↦ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * φ₁ z)) = φ₁ := funext fun z ↦ by
    cases hz : φ₁ z using EReal.rec with
    | bot => exact (hbot z hz).elim
    | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
    | coe _ => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
  exact ⟨c⁻¹ • w, hfun ▸ smul_innerFrechetSubdiff_subset (ereal_mul_ne_bot hc hbot) hx' (inv_pos.2
    hc) ⟨w, hw, rfl⟩, smul_inv_smul₀ hc.ne' w⟩

private lemma innerFrechetSubdiff_subset_of_calm_mul {F G : X → EReal} {x : X} {r₀ K : ℝ} {m : X →
    ℝ} (hr₀ : 0 < r₀) (hK : 0 < K) (hGb : G x ≠ ⊥) (hGt : G x ≠ ⊤) (hrel : ∀ z, ‖z - x‖ < r₀ → G z =
    ⊤ ∨ (0 ≤ m z ∧ m z ≤ 2 ∧ |m z - 1| ≤ K * ‖z - x‖ ∧ ∃ fz gz : ℝ, F z = fz ∧ G z = gz ∧ gz - (G
    x).toReal = m z * (fz - (F x).toReal))) : innerFrechetSubdiff F x ⊆ innerFrechetSubdiff G x :=
    fun v hv ↦ by
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hv ⊢; refine ⟨hGb, hGt, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hvb⟩ := hv.2.2 (ε / 4) (by positivity)
  refine ⟨min (min r₀ δ₁) ((ε / 2) / (K * (‖v‖ + 1))), lt_min (lt_min hr₀ hδ₁) (div_pos (half_pos
    hε) (by positivity)), fun z hz ↦ ?_⟩
  rcases hrel z (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))) with htop |
    ⟨hm0, hm2, hml, fz, gz, hFz, hGz, hdiff⟩
  · rw [htop]; exact le_top
  · have h1 := hvb z (hz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [hFz, EReal.coe_le_coe_iff] at h1; rw [hGz, EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : ⟪v, z - x⟫_ℝ - ε / 4 * ‖z - x‖ ≤ fz - (F x).toReal) hm0
    have hz3 : K * (‖v‖ + 1) * ‖z - x‖ ≤ ε / 2 := (mul_le_mul_of_nonneg_left (hz.le.trans
      (min_le_right _ _)) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    have hcs := (abs_real_inner_le_norm v (z - x)).trans
      (by nlinarith [norm_nonneg (z - x)] : ‖v‖ * ‖z - x‖ ≤ (‖v‖ + 1) * ‖z - x‖)
    have hq : |(m z - 1) * ⟪v, z - x⟫_ℝ| ≤ (ε / 2) * ‖z - x‖ := by
      rw [abs_mul]; exact (mul_le_mul hml hcs (abs_nonneg _) (by positivity)).trans
        ((by ring : (K * ‖z - x‖) * ((‖v‖ + 1) * ‖z - x‖) = (K * (‖v‖ + 1) * ‖z - x‖) * ‖z - x‖) ▸
          mul_le_mul_of_nonneg_right hz3 (norm_nonneg _))
    nlinarith [hmul, abs_le.1 hq, norm_nonneg (z - x)]

/-- Fréchet subdifferential quotient reduction (`\label{lemma:quotient}`(a)). -/
theorem frechetSubdiff_extQuotient_eq {φ₁ : X → EReal} {φ₂ : X → ℝ} {x : X} (hbot : ∀ z, φ₁ z ≠ ⊥)
    (hx : x ∈ effDom φ₁) (h₂ : 0 < φ₂ x) (hcalm : IsCalmAt φ₂ x) : innerFrechetSubdiff (extQuotient
    φ₁ φ₂) x = ((φ₂ x) ^ 2)⁻¹ • innerFrechetSubdiff (fun z ↦ (φ₂ x : EReal) * φ₁ z - (((φ₁ x).toReal
    * φ₂ z : ℝ) : EReal)) x := by
  set α₁ : ℝ := (φ₁ x).toReal; set α₂ : ℝ := φ₂ x
  set Ψ : X → EReal := fun z ↦ (α₂ : EReal) * φ₁ z - ((α₁ * φ₂ z : ℝ) : EReal)
  have hx_eq : φ₁ x = (α₁ : EReal) := (EReal.coe_toReal (ne_top_of_mem_effDom hx) (hbot x)).symm
  have hΨx : Ψ x = 0 := by
    dsimp only [Ψ]; rw [hx_eq, ← EReal.coe_mul, ← EReal.coe_sub]; simp [α₂, mul_comm]
  have hGx : (((α₂ ^ 2)⁻¹ : ℝ) : EReal) * Ψ x = 0 := by rw [hΨx, mul_zero]
  have hΨbot : ∀ z, Ψ z ≠ ⊥ := ereal_mul_sub_coe_ne_bot h₂ hbot
  have hG_mem {z : X} (hzd : z ∈ effDom φ₁) : (((α₂ ^ 2)⁻¹ : ℝ) : EReal) * Ψ z = (((α₂ ^ 2)⁻¹ * (α₂
    * (φ₁ z).toReal - α₁ * φ₂ z) : ℝ) : EReal) := by
    dsimp only [Ψ]; conv_lhs => rw [← EReal.coe_toReal (ne_top_of_mem_effDom hzd) (hbot z),
      ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_mul]
  have hφx : extQuotient φ₁ φ₂ x = ((α₁ / α₂ : ℝ) : EReal) := extQuotient_of_mem_of_ne_zero hx
    h₂.ne'
  rw [← innerFrechetSubdiff_const_mul hΨbot (mem_effDom_iff_ne_top.2 (hΨx ▸ EReal.zero_ne_top))
    (inv_pos.2 (sq_pos_of_pos h₂))]; obtain ⟨ε₀, hε₀, κ, hκ, hcb⟩ := hcalm
  let r₀ : ℝ := min ε₀ (α₂ / (2 * κ)); have hr₀ : 0 < r₀ := lt_min hε₀ (div_pos h₂ (by positivity))
  have hbd (z : X) (hz : ‖z - x‖ < r₀) : α₂ / 2 < φ₂ z ∧ φ₂ z < 2 * α₂ ∧ |φ₂ z - α₂| ≤ κ * ‖z - x‖
    := by
    have hc := hcb z (hz.trans_le (min_le_left _ _)); rw [abs_sub_comm, norm_sub_rev] at hc
    have hlt := (mul_lt_mul_of_pos_left (hz.trans_le (min_le_right _ _)) hκ).trans_eq
      (by field_simp [hκ.ne'] : κ * (α₂ / (2 * κ)) = α₂ / 2)
    exact ⟨by linarith [(abs_le.1 hc).1], by linarith [(abs_le.1 hc).2], hc⟩
  refine Subset.antisymm (innerFrechetSubdiff_subset_of_calm_mul (m := fun z ↦ φ₂ z / α₂) hr₀
    (div_pos hκ h₂) (hGx ▸ EReal.zero_ne_bot) (hGx ▸ EReal.zero_ne_top) fun z hz ↦ ?_)
    (innerFrechetSubdiff_subset_of_calm_mul (m := fun z ↦ α₂ / φ₂ z) hr₀ (div_pos (mul_pos two_pos
    hκ) h₂) (hφx ▸ EReal.coe_ne_bot _) (hφx ▸ EReal.coe_ne_top _) fun z hz ↦ ?_)
  · obtain ⟨hlo, hhi, hlip⟩ := hbd z hz; have hpos : 0 < φ₂ z := (half_pos h₂).trans hlo
    by_cases hzd : z ∈ effDom φ₁
    · right; refine ⟨by positivity, (div_le_iff₀ h₂).2 hhi.le, ?_, (φ₁ z).toReal / φ₂ z, _,
        extQuotient_of_mem_of_ne_zero hzd hpos.ne', hG_mem hzd, ?_⟩
      · rw [show φ₂ z / α₂ - 1 = (φ₂ z - α₂) / α₂ by field_simp [h₂.ne'], abs_div, abs_of_pos h₂,
          div_le_iff₀ h₂]; exact hlip.trans_eq (by field_simp [h₂.ne'])
      · rw [hGx, EReal.toReal_zero, sub_zero, hφx, EReal.toReal_coe]; field_simp [h₂.ne', hpos.ne']
    · left; dsimp only [Ψ]; rw [not_ne_iff.1 (mt mem_effDom_iff_ne_top.2 hzd),
        EReal.coe_mul_top_of_pos h₂, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos (inv_pos.2 (sq_pos_of_pos h₂))]
  · obtain ⟨hlo, _, hlip⟩ := hbd z hz; have hpos : 0 < φ₂ z := (half_pos h₂).trans hlo
    by_cases hzd : z ∈ effDom φ₁
    · right; refine ⟨by positivity, (div_le_iff₀ hpos).2 (by linarith), ?_, _,
        (φ₁ z).toReal / φ₂ z, hG_mem hzd, extQuotient_of_mem_of_ne_zero hzd hpos.ne', ?_⟩
      · rw [show α₂ / φ₂ z - 1 = (α₂ - φ₂ z) / φ₂ z by field_simp [hpos.ne'], abs_div,
          abs_of_pos hpos, abs_sub_comm, div_le_iff₀ hpos]
        exact hlip.trans ((by field_simp [h₂.ne'] : κ * ‖z - x‖ = 2 * κ / α₂ * ‖z - x‖ * (α₂ / 2)) ▸
          mul_le_mul_of_nonneg_left hlo.le (by positivity))
      · rw [hφx, EReal.toReal_coe, hGx, EReal.toReal_zero, sub_zero]; field_simp [h₂.ne', hpos.ne']
    · left; exact extQuotient_of_notMem hzd

/-- Exact Fréchet subdifferential quotient rule (`\label{lemma:quotient}`(b)) for differentiable
positive denominator `φ₂`. -/
theorem frechetSubdiff_extQuotient_of_hasGradientAt [CompleteSpace X] {φ₁ : X → EReal} {φ₂ : X → ℝ}
    {x g₂ : X} (hbot : ∀ z, φ₁ z ≠ ⊥) (hx : x ∈ effDom φ₁) (h₂ : 0 < φ₂ x) (hg : HasGradientAt φ₂ g₂
    x) : innerFrechetSubdiff (extQuotient φ₁ φ₂) x = ((φ₂ x) ^ 2)⁻¹ • (φ₂ x • innerFrechetSubdiff φ₁
    x - {(φ₁ x).toReal • g₂}) := by
  rw [frechetSubdiff_extQuotient_eq hbot hx h₂ (isCalmAt_of_hasGradientAt hg)]; congr 1
  have hfderiv : HasFDerivAt (fun y ↦ -((φ₁ x).toReal * φ₂ y)) (innerSL ℝ (-((φ₁ x).toReal • g₂))) x
    := (((hasGradientAt_iff_hasFDerivAt.1 hg).const_mul (φ₁ x).toReal).neg).congr_fderiv
    (by ext u; simp [InnerProductSpace.toDual_apply_apply])
  have hfun : (fun z ↦ (φ₂ x : EReal) * φ₁ z - (((φ₁ x).toReal * φ₂ z : ℝ) : EReal)) = fun z ↦ (φ₂ x
    : EReal) * φ₁ z + ((-((φ₁ x).toReal * φ₂ z) : ℝ) : EReal) := by
    ext z; rw [sub_eq_add_neg, EReal.coe_neg]
  ext w; rw [hfun, mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    hfderiv, sub_eq_add_neg, ← map_neg, neg_neg, ← map_add, ← mem_innerFrechetSubdiff_iff,
    innerFrechetSubdiff_const_mul hbot hx h₂]
  refine ⟨fun hw ↦ mem_sub.2 ⟨w + (φ₁ x).toReal • g₂, hw, (φ₁ x).toReal • g₂, mem_singleton _,
    add_sub_cancel_right _ _⟩, fun hw ↦ ?_⟩
  rcases mem_sub.1 hw with ⟨u, hu, _, hv, rfl⟩; rwa [mem_singleton_iff.1 hv, sub_add_cancel]

/-- Upper-inclusion chain (`\label{lemma:quotient}`(c)) for `∂̂(φ₁ / φ₂)(x)` when
`0 ≤ (φ₁ x).toReal` and `φ₂` is convex and calm at `x`. -/
theorem frechetSubdiff_extQuotient_subset_of_convexOn [CompleteSpace X] {φ₁ : X → EReal} {φ₂ : X →
    ℝ} {x : X} (hbot : ∀ z, φ₁ z ≠ ⊥) (hx : x ∈ effDom φ₁) (h₁ : 0 ≤ (φ₁ x).toReal) (h₂ : 0 < φ₂ x)
    (hconv : ConvexOn ℝ univ φ₂) (hcalm : IsCalmAt φ₂ x) : innerFrechetSubdiff (extQuotient φ₁ φ₂) x
    ⊆ ((φ₂ x) ^ 2)⁻¹ • (innerFrechetSubdiff (fun z ↦ (φ₂ x : EReal) * φ₁ z) x - (φ₁ x).toReal •
    innerFrechetSubdiff (fun z ↦ (φ₂ z : EReal)) x) ∧ ((φ₂ x) ^ 2)⁻¹ • (innerFrechetSubdiff (fun z ↦
    (φ₂ x : EReal) * φ₁ z) x - (φ₁ x).toReal • innerFrechetSubdiff (fun z ↦ (φ₂ z : EReal)) x) ⊆ (φ₂
    x)⁻¹ • (innerLimitingSubdiff φ₁ x - ((φ₁ x).toReal / φ₂ x) • realSubdiff φ₂ x) := by
  have hne : (realSubdiff φ₂ x).Nonempty := by
    obtain ⟨ε, hε, κ, hκ, hcb⟩ := hcalm
    have hcont : ContinuousAt φ₂ x := Metric.continuousAt_iff.2 fun δ hδ ↦
      ⟨min ε (δ / κ), lt_min hε (div_pos hδ hκ), fun z hz ↦ by
        have hc := hcb z (by rw [← dist_eq_norm]; exact hz.trans_le (min_le_left _ _))
        rw [Real.dist_eq, abs_sub_comm]; rw [norm_sub_rev, ← dist_eq_norm] at hc
        exact hc.trans_lt ((mul_lt_mul_of_pos_left (hz.trans_le (min_le_right _ _)) hκ).trans_eq
          (mul_div_cancel₀ δ hκ.ne'))⟩
    rw [realSubdiff_eq_subdifferential_of_convexOn hconv, ←
      clarkeGradSet_eq_subdifferential_of_convexOn hconv hcont]
    exact nonempty_clarkeGradSet_of_isLocallyLipschitzAt
      (isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont)
  constructor
  · rw [frechetSubdiff_extQuotient_eq hbot hx h₂ hcalm]; rintro _ ⟨w, hw, rfl⟩; refine ⟨w, ?_, rfl⟩
    obtain ⟨v₂, hv₂⟩ := hne; have hv₂s := (mem_realSubdiff_iff_forall_le_of_convexOn hconv).1 hv₂
    have hv₂f := mem_innerFrechetSubdiff_coe_of_quad le_rfl (φ := φ₂) (x := x) (v := v₂)
      fun y ↦ by linarith [hv₂s y]
    have hscf := mem_innerFrechetSubdiff_coe_of_quad le_rfl (φ := fun z ↦ (φ₁ x).toReal * φ₂ z) (x
      := x) (v := (φ₁ x).toReal • v₂) fun y ↦ by
        rw [inner_smul_left, RCLike.conj_to_real]; nlinarith [mul_le_mul_of_nonneg_left (hv₂s y) h₁]
    have hsum := add_mem_innerFrechetSubdiff (ereal_mul_sub_coe_ne_bot (ψ := fun z ↦ (φ₁ x).toReal *
      φ₂ z) h₂ hbot) (fun _ ↦ EReal.coe_ne_bot _) hw hscf
    have hfeq : (fun z ↦ (φ₂ x : EReal) * φ₁ z - (((φ₁ x).toReal * φ₂ z : ℝ) : EReal) + (((φ₁
      x).toReal * φ₂ z : ℝ) : EReal)) = fun z ↦ (φ₂ x : EReal) * φ₁ z := funext fun z ↦ by
      cases hz : φ₁ z using EReal.rec with
      | bot => exact (hbot z hz).elim
      | top => rw [EReal.coe_mul_top_of_pos h₂, EReal.top_sub_coe, EReal.top_add_coe]
      | coe _ => rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add, sub_add_cancel]
    exact mem_sub.2 ⟨w + (φ₁ x).toReal • v₂, hfeq ▸ hsum, (φ₁ x).toReal • v₂, smul_mem_smul_set
      hv₂f, add_sub_cancel_right _ _⟩
  · rw [innerFrechetSubdiff_const_mul hbot hx h₂]
    rintro _ ⟨_, ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩, rfl⟩
    refine ⟨v₁ - ((φ₁ x).toReal / φ₂ x) • v₂, sub_mem_sub
      (innerFrechetSubdiff_subset_innerLimitingSubdiff φ₁ x hv₁) (smul_mem_smul_set
      (mem_realSubdiff_iff.2 (innerFrechetSubdiff_subset_innerLimitingSubdiff _ x hv₂))), ?_⟩
    dsimp only; rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [h₂.ne']
end QuotientRules

section RemarkCriticalPoint
private lemma continuous_of_lipschitz_real {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hlip : ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ by
    rw [Real.coe_toNNReal C hC, Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous

private lemma exists_denom_quad_subgradient {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ
    X] [CompleteSpace X] {d : X → ℝ} {C_d W_d : ℝ} {x₀ : X} (hd_reg : IsDenomRegular d C_d W_d)
    (hd_nn : ∀ z, 0 ≤ d z) : ∃ ξ_d ∈ realSubdiff d x₀, ∃ K_d ≥ (0 : ℝ), ∀ z : X, d x₀ + ⟪ξ_d, z -
    x₀⟫_ℝ - (K_d / 2) * ‖z - x₀‖ ^ 2 ≤ d z := by
  rcases isDenomRegular_def d C_d W_d ▸ hd_reg with hdD | hdQ
  · rcases isDenomRegularD_def d C_d W_d ▸ hdD with ⟨hCd, hWd, hdl, hwc⟩
    obtain ⟨ξ_d, hξ_d⟩ := nonempty_realSubdiff_of_isWeaklyConvex hwc (continuous_of_lipschitz_real
      hCd hdl) x₀; exact ⟨ξ_d, hξ_d, W_d, hWd, (mem_realSubdiff_iff_of_isWeaklyConvex hwc).1 hξ_d⟩
  · rcases isDenomRegularQ_def d C_d W_d ▸ hdQ with ⟨hCd, hWd, hdl, hwc⟩
    let s (z : X) : ℝ := Real.sqrt (d z); have hsn : 0 ≤ s x₀ := Real.sqrt_nonneg _
    obtain ⟨ξ_s, hξ_s⟩ := nonempty_realSubdiff_of_isWeaklyConvex hwc (Real.continuous_sqrt.comp
      (continuous_of_lipschitz_real hCd hdl)) x₀
    have hquad (z : X) : d x₀ + ⟪(2 * s x₀) • ξ_s, z - x₀⟫_ℝ - ((2 * s x₀ * W_d) / 2) * ‖z - x₀‖ ^ 2
      ≤ d z := by
      have hdiff : d z - d x₀ = 2 * s x₀ * (s z - s x₀) + (s z - s x₀) ^ 2 := by
        rw [← Real.sq_sqrt (hd_nn z), ← Real.sq_sqrt (hd_nn x₀)]; ring
      have hmul := mul_le_mul_of_nonneg_left ((mem_realSubdiff_iff_of_isWeaklyConvex hwc).1 hξ_s z)
        (by positivity : 0 ≤ 2 * s x₀)
      rw [inner_smul_left, RCLike.conj_to_real]; nlinarith [sq_nonneg (s z - s x₀)]
    exact ⟨(2 * s x₀) • ξ_s, mem_realSubdiff_iff.2 (innerFrechetSubdiff_subset_innerLimitingSubdiff
      _ x₀ (mem_innerFrechetSubdiff_coe_of_quad (by positivity) hquad)),
      2 * s x₀ * W_d, by positivity, hquad⟩

private lemma nesterovSmooth_add_inner_grad_le {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace
    ℝ Y] [CompleteSpace Y] {h : Y → ℝ} (hhc : ConvexOn ℝ univ h) (hco : Continuous h) {μ : ℝ} (hμ :
    0 < μ) (y₀ y : Y) : nesterovSmooth h μ y₀ + ⟪∇ (nesterovSmooth h μ) y₀, y - y₀⟫_ℝ ≤ h y := by
  have hfd := (hasGradientAt_iff_hasFDerivAt.1 (differentiable_nesterovSmooth hhc hco hμ
    y₀).hasGradientAt).congr_fderiv (show _ = innerSL ℝ (∇ (nesterovSmooth h μ) y₀) by ext; simp)
  have hfr : ∇ (nesterovSmooth h μ) y₀ ∈ innerFrechetSubdiff (fun z ↦ (nesterovSmooth h μ z :
    EReal)) y₀ := by
    rw [mem_innerFrechetSubdiff_iff, show (fun z ↦ (nesterovSmooth h μ z : EReal)) =
      fun z ↦ (0 : EReal) + (nesterovSmooth h μ z : EReal) by ext; simp,
      mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfd, sub_self]
    exact zero_mem_frechetSubdiff_of_isLocalMin EReal.zero_ne_bot EReal.zero_ne_top
      (Eventually.of_forall fun _ ↦ le_rfl)
  exact ((mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_nesterovSmooth hhc hco hμ)).1
    (mem_realSubdiff_iff.2 (innerFrechetSubdiff_subset_innerLimitingSubdiff _ y₀ hfr)) y).trans
    (nesterovSmooth_le hhc hco hμ y)

section FiniteDimCritical
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma innerFrechetSubdiff_add_comp_lipschitz_convex {δ : X → EReal} {A : X →L[ℝ] Y} {h : Y →
    ℝ} {C_h : ℝ} {x₀ w : X} (hδb : ∀ z, δ z ≠ ⊥) (hδl : LowerSemicontinuous δ) (hx₀d : x₀ ∈ effDom
    δ) (hhc : ConvexOn ℝ univ h) (hCh : 0 ≤ C_h) (hhl : ∀ y₁ y₂, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hw : w ∈ innerFrechetSubdiff (fun z ↦ δ z + (h (A z) : EReal)) x₀) : w ∈ innerLimitingSubdiff δ
    x₀ + A.adjoint '' realSubdiff h (A x₀) := by
  have hco := continuous_of_lipschitz_real hCh hhl
  have hx₀e := (EReal.coe_toReal (ne_top_of_mem_effDom hx₀d) (hδb x₀)).symm
  have hs0 : δ x₀ + (h (A x₀) : EReal) = (((δ x₀).toReal + h (A x₀) : ℝ) : EReal) := by
    rw [EReal.coe_add, ← hx₀e]
  obtain ⟨U, ψ, hU, hψc, hψ0, hψg, hψle⟩ := (mem_innerFrechetSubdiff_iff_exists_contDiff (hs0 ▸
    EReal.coe_ne_bot _) (hs0 ▸ EReal.coe_ne_top _)).1 hw
  rw [hs0, EReal.toReal_coe] at hψ0; obtain ⟨R, hRp, hRs⟩ := Metric.mem_nhds_iff.1 hU
  let r : ℝ := R / 2; have hrp : 0 < r := half_pos hRp
  let μ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1); have hμp (k : ℕ) : 0 < μ k := by dsimp [μ]; positivity
  let Φ (k : ℕ) (z : X) : EReal := δ z + ((nesterovSmooth h (μ k) (A z) - ψ z + (1 / 2 : ℝ) * ‖z -
    x₀‖ ^ 2 : ℝ) : EReal)
  have hΦl (k : ℕ) : LowerSemicontinuous (Φ k) := hδl.add' (continuous_coe_real_ereal.comp
    ((((differentiable_nesterovSmooth hhc hco (hμp k)).continuous.comp A.continuous).sub
    hψc.continuous).add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    )).lowerSemicontinuous fun _ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr
    (EReal.coe_ne_top _))
  choose xk hxcb hxmin using fun k : ℕ ↦ ((hΦl k).lowerSemicontinuousOn (s := Metric.closedBall x₀
    r)).exists_isMinOn ⟨x₀, Metric.mem_closedBall_self hrp.le⟩ (isCompact_closedBall x₀ r)
  have hxtr (k : ℕ) : δ (xk k) ≠ ⊤ ∧ (δ (xk k)).toReal + (nesterovSmooth h (μ k) (A (xk k)) - ψ (xk
    k) + (1 / 2 : ℝ) * ‖xk k - x₀‖ ^ 2) ≤ 0 := by
    have hΦ0 : Φ k x₀ ≤ (0 : EReal) := by
      dsimp only [Φ]; rw [hx₀e, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_self,
        norm_zero]; linarith [nesterovSmooth_le hhc hco (hμp k) (A x₀)]
    have hle := (hxmin k (Metric.mem_closedBall_self hrp.le)).trans hΦ0; dsimp only [Φ] at hle
    have htop : δ (xk k) ≠ ⊤ := fun ht ↦ EReal.coe_ne_top 0 (top_le_iff.1
      (by rwa [ht, EReal.top_add_coe] at hle))
    exact ⟨htop, by rwa [← EReal.coe_toReal htop (hδb (xk k)), ← EReal.coe_add, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hle⟩
  have hxsq (k : ℕ) : ‖xk k - x₀‖ ^ 2 ≤ μ k * C_h ^ 2 := by
    have hlow := hψle (xk k) (hRs (Metric.mem_ball.2 ((Metric.mem_closedBall.1 (hxcb k)).trans_lt
      (half_lt_self hRp))))
    rw [← EReal.coe_toReal (hxtr k).1 (hδb (xk k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hlow
    linarith [(hxtr k).2, sub_nesterovSmooth_le hhc hCh hhl (hμp k) (A (xk k))]
  have hμlim : Tendsto μ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hxlim : Tendsto xk atTop (𝓝 x₀) := tendsto_iff_norm_sub_tendsto_zero.2 <| by
    simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _) hxsq
      (by simpa [zero_mul] using hμlim.mul_const (C_h ^ 2))).sqrt
  have hδlim : Tendsto (fun k ↦ (δ (xk k)).toReal) atTop (𝓝 (δ x₀).toReal) := by
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [hxlim.eventually ((hδl.lowerSemicontinuousAt x₀) (a : EReal)
        (show (a : EReal) < δ x₀ by rw [hx₀e, EReal.coe_lt_coe_iff]; exact ha))] with k hk
      change (a : EReal) < δ (xk k) at hk
      rwa [← EReal.coe_toReal (hxtr k).1 (hδb (xk k)), EReal.coe_lt_coe_iff] at hk
    · have hup : Tendsto (fun k ↦ ψ (xk k) - h (A (xk k)) + (μ k / 2) * C_h ^ 2) atTop (𝓝 ((δ
        x₀).toReal)) := by
        simpa [hψ0] using ((hψc.continuous.continuousAt.tendsto.comp hxlim).sub ((hco.comp
          A.continuous).continuousAt.tendsto.comp hxlim)).add ((hμlim.div_const 2).mul_const (C_h ^
          2))
      filter_upwards [hup.eventually (Iio_mem_nhds hb)] with k hk
      linarith [(hxtr k).2, show 0 ≤ (1 / 2 : ℝ) * ‖xk k - x₀‖ ^ 2 by positivity,
        sub_nesterovSmooth_le hhc hCh hhl (hμp k) (A (xk k))]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hxlim.eventually (Metric.ball_mem_nhds x₀ hrp))
  let zk (n : ℕ) : Y := ∇ (nesterovSmooth h (μ (n + N))) (A (xk (n + N)))
  obtain ⟨ξ_h, _, φ, hφ, hzlim⟩ := (isCompact_closedBall (0 : Y) C_h).tendsto_subseq fun n ↦ by
    simpa [dist_zero_right] using norm_gradient_nesterovSmooth_le hhc hCh hhl (hμp (n + N)) (A (xk
      (n + N)))
  have hidx := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hulim : Tendsto (fun m ↦ xk (φ m + N)) atTop (𝓝 x₀) := hxlim.comp hidx
  have hξh : ξ_h ∈ realSubdiff h (A x₀) := (mem_realSubdiff_iff_forall_le_of_convexOn hhc).2 fun y ↦
    by
      have hAx := A.continuous.continuousAt.tendsto.comp hulim
      have hlim := ((hco.continuousAt.tendsto.comp hAx).sub (((hμlim.comp hidx).div_const
        2).mul_const (C_h ^ 2))).add (hzlim.inner ((tendsto_const_nhds (x := y)).sub hAx))
      rw [zero_div, zero_mul, sub_zero] at hlim
      exact le_of_tendsto hlim <| Eventually.of_forall fun m ↦ by
        have h1 := nesterovSmooth_add_inner_grad_le hhc hco (hμp (φ m + N)) (A (xk (φ m + N))) y
        have h2 := sub_nesterovSmooth_le hhc hCh hhl (hμp (φ m + N)) (A (xk (φ m + N)))
        change h (A (xk (φ m + N))) - μ (φ m + N) / 2 * C_h ^ 2 +
          ⟪zk (φ m), y - A (xk (φ m + N))⟫_ℝ ≤ h y; linarith
  let vk (n : ℕ) : X := ∇ ψ (xk (n + N)) - (xk (n + N) - x₀) - A.adjoint (zk n)
  have hvfr (n : ℕ) : vk n ∈ innerFrechetSubdiff δ (xk (n + N)) := by
    let un := xk (n + N)
    have hΦe : Φ (n + N) un = (((δ un).toReal + (nesterovSmooth h (μ (n + N)) (A un) - ψ un + (1 / 2
      : ℝ) * ‖un - x₀‖ ^ 2) : ℝ) : EReal) := by
      dsimp only [Φ, un]; conv_lhs =>
        rw [← EReal.coe_toReal (hxtr (n + N)).1 (hδb (xk (n + N))), ← EReal.coe_add]
    have h0 := zero_mem_frechetSubdiff_of_isLocalMin (hΦe ▸ EReal.coe_ne_bot _) (hΦe ▸
      EReal.coe_ne_top _) ((hxmin (n + N)).isLocalMin (mem_of_superset (Metric.isOpen_ball.mem_nhds
      (hN _ (Nat.le_add_left N n))) Metric.ball_subset_closedBall))
    have hd_all := ((((hasGradientAt_iff_hasFDerivAt.1 ((differentiable_nesterovSmooth hhc hco
      (hμp (n + N))) (A un)).hasGradientAt).comp un A.hasFDerivAt).sub
      (hasGradientAt_iff_hasFDerivAt.1 (hψc.differentiable one_ne_zero un).hasGradientAt)).add
      (((hasStrictFDerivAt_norm_sq (un - x₀)).hasFDerivAt.comp un
        ((hasFDerivAt_id un).sub_const x₀)).const_mul (1 / 2))).congr_fderiv
      (show _ = innerSL ℝ (-vk n) by
        ext v; simp [vk, zk, un, ContinuousLinearMap.adjoint_inner_left]; ring)
    rw [mem_innerFrechetSubdiff_iff]
    simpa [map_neg] using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hd_all).1 h0
  have hvlim : Tendsto (fun m ↦ vk (φ m)) atTop (𝓝 (w - A.adjoint ξ_h)) := by
    have h1 : Tendsto (fun m ↦ ∇ ψ (xk (φ m + N))) atTop (𝓝 w) := hψg.gradient ▸
      ((InnerProductSpace.toDual ℝ X).symm.continuous.comp (hψc.continuous_fderiv
      one_ne_zero)).continuousAt.tendsto.comp hulim
    have h3 := (h1.sub (by simpa using hulim.sub_const x₀)).sub
      (A.adjoint.continuous.continuousAt.tendsto.comp hzlim); rwa [sub_zero] at h3
  exact ⟨w - A.adjoint ξ_h, mem_innerLimitingSubdiff_iff_exists_seq.2 ⟨hδb x₀, ne_top_of_mem_effDom
    hx₀d, fun m ↦ xk (φ m + N), fun m ↦ vk (φ m), fun m ↦ hvfr (φ m), hulim, hδlim.comp hidx,
    hvlim⟩, A.adjoint ξ_h, ⟨ξ_h, hξh, rfl⟩, sub_add_cancel _ _⟩

/-- Every Fréchet stationary point `0 ∈ ∂̂F(ẍ)` with nonnegative numerator and positive denominator
is a critical point. -/
theorem isCriticalPoint_of_zero_mem_innerFrechetSubdiff {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A :
    X →L[ℝ] Y} {h : Y → ℝ} {d : X → ℝ} {L_f C_h C_d W_d : ℝ} {x_ddot : X} (hδ_bot : ∀ z, δ z ≠ ⊥)
    (hδ_lsc : LowerSemicontinuous δ) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ univ g) (hh_conv :
    ConvexOn ℝ univ h) (hCh : 0 ≤ C_h) (hh_lip : ∀ y₁ y₂, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖) (hd_reg :
    IsDenomRegular d C_d W_d) (hd_nonneg : ∀ z, 0 ≤ d z) (hx_dom : x_ddot ∈ effDom (fractionalObj f
    δ g A h d)) (hu_nonneg : 0 ≤ (numerator f δ g A h x_ddot).toReal) (hd_pos : 0 < d x_ddot) (hstat
    : (0 : X) ∈ innerFrechetSubdiff (fractionalObj f δ g A h d) x_ddot) : IsCriticalPoint f δ g A h
    d x_ddot := by
  rw [isCriticalPoint_def]; refine ⟨hx_dom, ?_⟩
  have hx_δ : x_ddot ∈ effDom δ := (mem_effDom_fractionalObj_iff.1 hx_dom).1
  have hu_dom : x_ddot ∈ effDom (numerator f δ g A h) := mem_effDom_numerator_iff.2 hx_δ
  have hu_bot (z : X) : numerator f δ g A h z ≠ ⊥ := numerator_ne_bot (hδ_bot z)
  have hd_calm : IsCalmAt d x_ddot := by
    rcases isDenomRegular_def d C_d W_d ▸ hd_reg with hdD | hdQ
    · rcases isDenomRegularD_def d C_d W_d ▸ hdD with ⟨hCd, _, hlip, _⟩
      exact isCalmAt_of_lipschitz hCd hlip x_ddot
    · rcases isDenomRegularQ_def d C_d W_d ▸ hdQ with ⟨hCd, _, hlip, _⟩
      exact isCalmAt_of_lipschitz hCd hlip x_ddot
  rw [fractionalObj_def, frechetSubdiff_extQuotient_eq hu_bot hu_dom hd_pos hd_calm] at hstat
  rcases hstat with ⟨v₀, hv₀, hv₀_eq⟩
  rw [(smul_eq_zero.1 hv₀_eq).resolve_left (inv_ne_zero (pow_ne_zero 2 hd_pos.ne'))] at hv₀
  set F₀ : ℝ := (fractionalObj f δ g A h d x_ddot).toReal
  have hF₀_eq : F₀ = (numerator f δ g A h x_ddot).toReal / d x_ddot := by
    dsimp only [F₀]; rw [fractionalObj_def, toReal_extQuotient_of_mem hu_dom hd_pos.ne']
  have hF₀_nn : 0 ≤ F₀ := hF₀_eq ▸ div_nonneg hu_nonneg hd_pos.le
  have hux : (numerator f δ g A h x_ddot).toReal = F₀ * d x_ddot := by
    rw [hF₀_eq, div_mul_cancel₀ _ hd_pos.ne']
  obtain ⟨ξ_g, hξ_g⟩ := nonempty_realSubdiff_of_convexOn hg (continuousOn_univ.1 (hg.continuousOn
    isOpen_univ)) x_ddot
  obtain ⟨ξ_d, hξ_d, K_d, hKd_nn, hξd⟩ := exists_denom_quad_subgradient (x₀ := x_ddot) hd_reg
    hd_nonneg; let w : X := -∇ f x_ddot + ξ_g + F₀ • ξ_d
  have hw_fr : w ∈ innerFrechetSubdiff (fun z ↦ δ z + (h (A z) : EReal)) x_ddot := by
    let Ψ (z : X) : EReal := (d x_ddot : EReal) * numerator f δ g A h z - (((numerator f δ g A h
      x_ddot).toReal * d z : ℝ) : EReal)
    have hΨb : ∀ z, Ψ z ≠ ⊥ := ereal_mul_sub_coe_ne_bot hd_pos hu_bot
    have hΨ0 : Ψ x_ddot = 0 := by
      dsimp only [Ψ]; rw [← EReal.coe_toReal (ne_top_of_mem_effDom hu_dom) (hu_bot x_ddot),
        ← EReal.coe_mul, ← EReal.coe_sub]; simp [mul_comm]
    have h0_sc := smul_innerFrechetSubdiff_subset hΨb (mem_effDom_iff_ne_top.2 (hΨ0 ▸
      EReal.zero_ne_top)) (inv_pos.2 hd_pos) ⟨0, hv₀, smul_zero _⟩
    have hw_q := mem_innerFrechetSubdiff_coe_of_quad (φ := fun z ↦ -(f z - g z - F₀ * d z)) (x :=
      x_ddot) (v := w) (K := (L_f + F₀ * K_d) / 2) (by have := (isLSmooth_iff.1 hf).1; positivity)
      fun z ↦ by
        have hfu := (abs_le.1 (abs_sub_inner_grad_le_of_isLSmooth hf z x_ddot)).2
        have hdl := mul_le_mul_of_nonneg_left (hξd z) hF₀_nn
        rw [show ⟪w, z - x_ddot⟫_ℝ = -⟪∇ f x_ddot, z - x_ddot⟫_ℝ + ⟪ξ_g, z - x_ddot⟫_ℝ +
          F₀ * ⟪ξ_d, z - x_ddot⟫_ℝ by simp [w, inner_add_left, inner_neg_left, inner_smul_left]]
        linarith [(mem_realSubdiff_iff_forall_le_of_convexOn hg).1 hξ_g z]
    have hsum := zero_add w ▸ add_mem_innerFrechetSubdiff (ereal_mul_ne_bot (inv_pos.2 hd_pos) hΨb)
      (fun _ ↦ EReal.coe_ne_bot _) h0_sc hw_q
    have hfeq : (fun z ↦ (((d x_ddot)⁻¹ : ℝ) : EReal) * Ψ z + ((-(f z - g z - F₀ * d z) : ℝ) :
      EReal)) = fun z ↦ δ z + (h (A z) : EReal) := funext fun z ↦ by
        dsimp only [Ψ]; rw [numerator_def, hux]; cases hz : δ z using EReal.rec with
        | bot => exact (hδ_bot z hz).elim
        | top =>
          rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hd_pos, EReal.top_sub_coe,
            EReal.coe_mul_top_of_pos (inv_pos.2 hd_pos), EReal.top_add_coe, EReal.top_add_coe]
        | coe _ =>
          rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
            ← EReal.coe_add]; congr 1; field_simp [hd_pos.ne']; ring
    exact hfeq ▸ hsum
  obtain ⟨ξ_δ, hξ_δ, _, ⟨ξ_h, hξ_h, rfl⟩, hw_eq⟩ := innerFrechetSubdiff_add_comp_lipschitz_convex
    hδ_bot hδ_lsc hx_δ hh_conv hCh hh_lip hw_fr
  refine ⟨ξ_δ + ∇ f x_ddot - ξ_g + A.adjoint ξ_h, ⟨ξ_δ + ∇ f x_ddot - ξ_g, ⟨ξ_δ + ∇ f x_ddot, ⟨ξ_δ,
    hξ_δ, ∇ f x_ddot, rfl, rfl⟩, ξ_g, hξ_g, rfl⟩, A.adjoint ξ_h, ⟨ξ_h, hξ_h, rfl⟩, rfl⟩, F₀ • ξ_d,
    smul_mem_smul_set hξ_d, ?_⟩
  dsimp only [w] at hw_eq; dsimp only
  rw [show (ξ_δ + ∇ f x_ddot - ξ_g + A.adjoint ξ_h) - F₀ • ξ_d =
    (ξ_δ + A.adjoint ξ_h) - (-∇ f x_ddot + ξ_g + F₀ • ξ_d) by abel, hw_eq, sub_self]
end FiniteDimCritical

/-- Non-converse witness on `EuclideanSpace ℝ (Fin 1)`: `IsCriticalPoint`
holds at `0` while `0 ∉ innerFrechetSubdiff F 0`. -/
theorem exists_criticalPoint_not_frechetStationary : ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (δ :
    EuclideanSpace ℝ (Fin 1) → EReal) (g : EuclideanSpace ℝ (Fin 1) → ℝ) (A : EuclideanSpace ℝ (Fin
    1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (h d : EuclideanSpace ℝ (Fin 1) → ℝ) (x_dot : EuclideanSpace
    ℝ (Fin 1)), (∀ z, δ z ≠ ⊥) ∧ LowerSemicontinuous δ ∧ IsLSmooth f 0 ∧ ConvexOn ℝ univ g ∧
    ConvexOn ℝ univ h ∧ (∀ y₁ y₂, |h y₁ - h y₂| ≤ 0 * ‖y₁ - y₂‖) ∧ IsDenomRegular d 0 0 ∧ (∀ z, 0 <
    d z) ∧ 0 ≤ (numerator f δ g A h x_dot).toReal ∧ IsCriticalPoint f δ g A h d x_dot ∧ (0 :
    EuclideanSpace ℝ (Fin 1)) ∉ innerFrechetSubdiff (fractionalObj f δ g A h d) x_dot := by
  let E1 := EuclideanSpace ℝ (Fin 1); let A : E1 →L[ℝ] E1 := 0
  let f : E1 → ℝ := fun _ ↦ 2; let δ : E1 → EReal := fun _ ↦ 0; let g : E1 → ℝ := fun x ↦ ‖x‖
  let h : E1 → ℝ := fun _ ↦ 0; let d : E1 → ℝ := fun _ ↦ 1
  have hg0 : ∇ f = fun _ ↦ 0 := funext fun z ↦ (hasGradientAt_const z (2 : ℝ)).gradient
  refine ⟨f, δ, g, A, h, d, 0, fun _ ↦ EReal.zero_ne_bot, lowerSemicontinuous_const,
    isLSmooth_iff.2 ⟨le_rfl, differentiable_const 2, fun _ _ ↦ by simp [hg0]⟩, convexOn_univ_norm,
    convexOn_const 0 convex_univ, fun _ _ ↦ by simp [h], (isDenomRegular_def d 0 0).symm ▸ Or.inl
      ((isDenomRegularD_def d 0 0).symm ▸ ⟨le_rfl, le_rfl, fun _ _ ↦ by simp [d],
        (convexOn_const (1 : ℝ) convex_univ).isWeaklyConvexOn le_rfl⟩), fun _ ↦ zero_lt_one,
    ?_, ?_, ?_⟩
  · rw [toReal_numerator (f := f) (δ := δ) (g := g) (A := A) (h := h) (x := (0 : E1))
      EReal.zero_ne_bot EReal.zero_ne_top]; simp [f, δ, g, h]
  · rw [isCriticalPoint_def]
    refine ⟨by rw [mem_effDom_fractionalObj_iff, mem_effDom_iff]; simp [δ, d], ?_⟩
    have h0δ : (0 : E1) ∈ innerLimitingSubdiff δ 0 := mem_innerLimitingSubdiff_iff.2 <| map_zero
      (innerSL ℝ (E := E1)) ▸ zero_mem_limitingSubdiff_of_isLocalMin EReal.zero_ne_bot
      EReal.zero_ne_top (Eventually.of_forall fun _ ↦ le_rfl)
    exact ⟨0, ⟨0, ⟨0, ⟨0, h0δ, 0, by simp [hg0], add_zero 0⟩, 0,
      (mem_realSubdiff_iff_forall_le_of_convexOn convexOn_univ_norm).2 fun _ ↦ by simp, sub_zero 0⟩,
      0, ⟨0, (mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_const 0 convex_univ)).2
        fun _ ↦ by simp, map_zero _⟩, add_zero 0⟩, 0,
      ⟨0, (mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_const 1 convex_univ)).2
        fun _ ↦ by simp, smul_zero _⟩, sub_zero 0⟩
  · intro hfr; obtain ⟨_, _, hb⟩ := mem_innerFrechetSubdiff_iff_exists_pos.1 hfr
    obtain ⟨r, hr, hr_le⟩ := hb (1 / 2) (by norm_num)
    let y : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ r / 2)
    have hyn : ‖y‖ = r / 2 := by
      rw [EuclideanSpace.norm_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Real.norm_eq_abs, sq_abs, Finset.sum_singleton, y]; exact Real.sqrt_sq (half_pos hr).le
    have hFe (z : E1) : fractionalObj f δ g A h d z = ((2 - ‖z‖ : ℝ) : EReal) := by
      rw [fractionalObj_def, extQuotient_of_mem_of_ne_zero
        (by rw [mem_effDom_numerator_iff, mem_effDom_iff]; simp [δ])
        (show d z ≠ 0 from one_ne_zero),
        toReal_numerator (f := f) (δ := δ) (g := g) (A := A) (h := h) (x := z)
          EReal.zero_ne_bot EReal.zero_ne_top]; simp [f, δ, g, h, d]
    have hi := hr_le y (by rw [sub_zero, hyn]; exact half_lt_self hr)
    rw [hFe 0, norm_zero, sub_zero, EReal.toReal_coe, hFe y, sub_zero, inner_zero_left, hyn,
      EReal.coe_le_coe_iff] at hi; linarith
end RemarkCriticalPoint

section RemarkEpsCriticalZero
private lemma isClosed_add_of_isCompact {E : Type*} [NormedAddCommGroup E] {S K : Set E} (hS :
    IsClosed S) (hK : IsCompact K) : IsClosed (S + K) := by
  rw [← isSeqClosed_iff_isClosed]; intro u w hu hw
  choose s hs k hk hsk using fun n ↦ mem_add.1 (hu n)
  obtain ⟨k₀, hk₀, φ, hφ, hkl⟩ := hK.tendsto_subseq hk
  have hsl : Tendsto (fun m ↦ s (φ m)) atTop (𝓝 (w - k₀)) := ((hw.comp hφ.tendsto_atTop).sub
    hkl).congr fun m ↦ by dsimp only [Function.comp_apply]; rw [← hsk (φ m), add_sub_cancel_right]
  exact mem_add.2 ⟨w - k₀, hS.mem_of_tendsto hsl (Eventually.of_forall fun m ↦ hs (φ m)), k₀, hk₀,
    sub_add_cancel w k₀⟩

private lemma isClosed_sub_of_isCompact {E : Type*} [NormedAddCommGroup E] {S K : Set E} (hS :
    IsClosed S) (hK : IsCompact K) : IsClosed (S - K) :=
  sub_eq_add_neg S K ▸ isClosed_add_of_isCompact hS hK.neg

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma isCompact_realSubdiff_of_convexOn {g : X → ℝ} (hg : ConvexOn ℝ univ g) (x : X) :
    IsCompact (realSubdiff g x) := by
  have hco : ContinuousAt g x := (continuousOn_univ.1 (hg.continuousOn isOpen_univ)).continuousAt
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_of_convexOn_of_continuousAt hg hco
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : X) K) (realSubdiff_def g x ▸
    isClosed_innerLimitingSubdiff _ x) fun v hv ↦ ?_
  rw [realSubdiff_eq_subdifferential_of_convexOn hg, ←
    NonsmoothOptimization.clarkeGradSet_eq_subdifferential_of_convexOn hg hco,
    NonsmoothOptimization.mem_clarkeGradSet_iff] at hv
  rw [Metric.mem_closedBall, dist_zero_right, ← (InnerProductSpace.toDual ℝ X).norm_map v]
  exact hK.norm_le_of_mem_clarkeSubdiff hv

/-- Pointwise collapse (`\label{def:c:point:eps}` at `ε = 0`): `x⁺ = x`, `y⁺ = y = A x`,
`z⁺ = z ∈ ∂h(A x)`, and `IsCriticalPoint f δ g A h d x`. -/
theorem eq_and_isCriticalPoint_of_isEpsCriticalPoint_zero {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A
    : X →L[ℝ] Y} {h : Y → ℝ} {d : X → ℝ} {C_d : ℝ} {x_plus x : X} {y_plus y z_plus z : Y} (hδ_bot :
    ∀ w, δ w ≠ ⊥) (hg : ConvexOn ℝ univ g) (hCd : 0 ≤ C_d) (hd_lip : ∀ x₁ x₂, |d x₁ - d x₂| ≤ C_d *
    ‖x₁ - x₂‖) (heps : IsEpsCriticalPoint f δ g A h d 0 x_plus x y_plus y z_plus z) : x_plus = x ∧
    y_plus = A x ∧ y = A x ∧ z_plus = z ∧ z ∈ realSubdiff h (A x) ∧ IsCriticalPoint f δ g A h d x :=
    by
  rw [isEpsCriticalPoint_def] at heps; rcases heps with ⟨_, hx_dom, hh_ne, hst_ne, hres⟩
  rw [critResidual_def] at hres
  have hn1 := norm_nonneg (x_plus - x); have hn2 := norm_nonneg (y_plus - y)
  have hn3 := norm_nonneg (z_plus - z); have hn4 := norm_nonneg (A x_plus - y_plus)
  have hd1 : 0 ≤ Metric.infDist (0 : Y) (realSubdiff h y_plus - {z_plus}) := Metric.infDist_nonneg
  have hd2 : 0 ≤ Metric.infDist (0 : X) (critStationaritySet f δ g A h d x_plus x y z_plus) :=
    Metric.infDist_nonneg; have hxe : x_plus = x := sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
  have hye : y_plus = y := sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
  have hze : z_plus = z := sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
  have hyA : y_plus = A x := hxe ▸ (sub_eq_zero.1 (norm_eq_zero.1 (by linarith))).symm
  have hyA' : y = A x := hye.symm.trans hyA
  have hclh : IsClosed (realSubdiff h y_plus - {z_plus}) := realSubdiff_def h y_plus ▸
    isClosed_sub_of_isCompact (isClosed_innerLimitingSubdiff _ _) isCompact_singleton
  have h0h : (0 : Y) ∈ realSubdiff h y_plus - {z_plus} := (hclh.mem_iff_infDist_zero (let ⟨u, hu⟩ :=
    hh_ne; ⟨u - z_plus, sub_mem_sub hu (mem_singleton z_plus)⟩)).2 (by linarith)
  have hzA : z_plus ∈ realSubdiff h (A x) := by
    rcases mem_sub.1 h0h with ⟨u, hu, w₀, hw₀, hue⟩
    exact hyA ▸ (sub_eq_zero.1 (by rw [← mem_singleton_iff.1 hw₀, hue]) : u = z_plus) ▸ hu
  have hcd : IsCompact (realSubdiff d x) := IsCompact.of_isClosed_subset (isCompact_closedBall (0 :
    X) C_d) (realSubdiff_def d x ▸ isClosed_innerLimitingSubdiff _ x) fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_realSubdiff_of_lipschitz hCd hd_lip hv
  have hcls : IsClosed (critStationaritySet f δ g A h d x_plus x y z_plus) :=
    critStationaritySet_def f δ g A h d x_plus x y z_plus ▸ isClosed_sub_of_isCompact
    (isClosed_add_of_isCompact (isClosed_sub_of_isCompact (isClosed_add_of_isCompact
    (isClosed_innerLimitingSubdiff δ x_plus) isCompact_singleton) (isCompact_realSubdiff_of_convexOn
    hg x)) isCompact_singleton) (hcd.image (continuous_const.smul continuous_id))
  have h0s : (0 : X) ∈ critStationaritySet f δ g A h d x_plus x y z_plus :=
    (hcls.mem_iff_infDist_zero hst_ne).2 (by linarith)
  obtain ⟨hx_δ, hd_ne⟩ := mem_effDom_fractionalObj_iff.1 hx_dom
  rw [hxe, hyA', critStationaritySet_def, liftedQuotient_def, ← toReal_fractionalObj (hδ_bot x) hx_δ
    hd_ne] at h0s
  refine ⟨hxe, hyA, hyA', hze, hze ▸ hzA, ?_⟩; rw [isCriticalPoint_def]; refine ⟨hx_dom, ?_⟩
  rcases mem_sub.1 h0s with ⟨u₁, hu₁, u₂, hu₂, hse⟩
  rcases mem_add.1 hu₁ with ⟨w₁, hw₁, w₂, hw₂, rfl⟩; rw [mem_singleton_iff.1 hw₂] at hse
  exact mem_sub.2 ⟨w₁ + A.adjoint z_plus, mem_add.2 ⟨w₁, hw₁, A.adjoint z_plus, ⟨z_plus, hzA, rfl⟩,
    rfl⟩, u₂, hu₂, hse⟩

/-- Equivalence between `IsEpsCriticalPoint` at `ε = 0` and `IsCriticalPoint`. -/
theorem isEpsCriticalPoint_zero_iff_isCriticalPoint {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X
    →L[ℝ] Y} {h : Y → ℝ} {d : X → ℝ} {C_d : ℝ} {x_dot : X} (hδ_bot : ∀ w, δ w ≠ ⊥) (hg : ConvexOn ℝ
    univ g) (hCd : 0 ≤ C_d) (hd_lip : ∀ x₁ x₂, |d x₁ - d x₂| ≤ C_d * ‖x₁ - x₂‖) : (∃ y_plus y z_plus
    z, IsEpsCriticalPoint f δ g A h d 0 x_dot x_dot y_plus y z_plus z) ↔ IsCriticalPoint f δ g A h d
    x_dot := by
  refine ⟨fun ⟨_, _, _, _, heps⟩ ↦ (eq_and_isCriticalPoint_of_isEpsCriticalPoint_zero hδ_bot hg hCd
    hd_lip heps).2.2.2.2.2, ?_⟩
  intro hcrit; rw [isCriticalPoint_def] at hcrit; rcases hcrit with ⟨hx_dom, h0_mem⟩
  obtain ⟨hx_δ, hd_ne⟩ := mem_effDom_fractionalObj_iff.1 hx_dom
  rcases mem_sub.1 h0_mem with ⟨u₁, hu₁, u₂, hu₂, hse⟩
  rcases mem_add.1 hu₁ with ⟨w₁, hw₁, _, ⟨z₀, hz₀, rfl⟩, rfl⟩
  have h0s : (0 : X) ∈ critStationaritySet f δ g A h d x_dot x_dot (A x_dot) z₀ := by
    rw [critStationaritySet_def, liftedQuotient_def, ← toReal_fractionalObj (hδ_bot x_dot) hx_δ
      hd_ne]
    exact mem_sub.2 ⟨w₁ + A.adjoint z₀, mem_add.2 ⟨w₁, hw₁, A.adjoint z₀, mem_singleton _, rfl⟩, u₂,
      hu₂, hse⟩
  have h0h : (0 : Y) ∈ realSubdiff h (A x_dot) - {z₀} := mem_sub.2 ⟨z₀, hz₀, z₀, mem_singleton _,
    sub_self z₀⟩; refine ⟨A x_dot, A x_dot, z₀, z₀, ?_⟩; rw [isEpsCriticalPoint_def]
  refine ⟨hx_δ, hx_dom, ⟨z₀, hz₀⟩, ⟨0, h0s⟩, ?_⟩
  rw [critResidual_def, sub_self, norm_zero, sub_self, norm_zero,
    Metric.infDist_zero_of_mem h0h, Metric.infDist_zero_of_mem h0s]; norm_num
end RemarkEpsCriticalZero

section NesterovSmoothingWrappers
open TauCeti
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Extended Moreau decomposition for finite convex `h : Y → ℝ` and `μ > 0`.
-/
theorem lemma_extended_moreau_decomposition [FiniteDimensional ℝ Y] {h : Y → ℝ} (hconv : ConvexOn ℝ
    univ h) {μ : ℝ} (hμ : 0 < μ) (b : Y) : b = proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal b + μ
    • proximalMap (fenchelConjugate (innerₗ Y) (fun z ↦ (h z : EReal))) (μ⁻¹).toNNReal (μ⁻¹ • b) :=
  moreau_decomposition_real hconv (continuousOn_univ.1 (hconv.continuousOn isOpen_univ)) hμ b

/-- Canonical properties (a)–(f) of `Optimization.nesterovSmooth`, with sharp `0 ≤ h(y) - h_μ(y)
≤ (μ / 2) C_h²`. -/
theorem lemma_nesterov_smoothing [CompleteSpace Y] {h : Y → ℝ} (hconv : ConvexOn ℝ univ h) {C_h : ℝ}
    (hC : 0 ≤ C_h) (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖) {μ μ₁ μ₂ : ℝ} (hμ : 0 < μ)
    (hμ₂ : 0 < μ₂) (hμ₁₂ : μ₂ ≤ μ₁) : (IsLSmooth (nesterovSmooth h μ) (1 / μ) ∧ ConvexOn ℝ univ
    (nesterovSmooth h μ) ∧ (∀ y v : Y, IsMaxOn (fun u : Y ↦ (⟪y, u⟫_ℝ : EReal) - fenchelConjugate
    (innerₗ Y) (fun z ↦ (h z : EReal)) u - ((μ / 2 * ‖u‖ ^ 2 : ℝ) : EReal)) univ v ↔ v = ∇
    (nesterovSmooth h μ) y) ∧ (∀ y : Y, ∇ (nesterovSmooth h μ) y = (1 / μ) • (y - proximalMap (fun z
    ↦ (h z : EReal)) μ.toNNReal y))) ∧ (∀ y : Y, 0 ≤ h y - nesterovSmooth h μ y ∧ h y -
    nesterovSmooth h μ y ≤ (μ / 2) * C_h ^ 2) ∧ (∀ y₁ y₂ : Y, |nesterovSmooth h μ y₁ -
    nesterovSmooth h μ y₂| ≤ C_h * ‖y₁ - y₂‖) ∧
    (∀ y : Y,
      let y_dot := proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal y
      nesterovSmooth h μ y = (1 / (2 * μ)) * ‖y - y_dot‖ ^ 2 + h y_dot) ∧ (∀ y :
    Y, 0 ≤ nesterovSmooth h μ₂ y - nesterovSmooth h μ₁ y ∧ nesterovSmooth h μ₂ y - nesterovSmooth h
    μ₁ y ≤ ((μ₁ - μ₂) / 2) * C_h ^ 2) ∧ (∀ y : Y, ‖∇ (nesterovSmooth h μ₂) y - ∇ (nesterovSmooth h
    μ₁) y‖ ≤ (μ₁ / μ₂ - 1) * C_h) := by
  have hcont := continuous_of_lipschitz_real hC hlip
  refine ⟨⟨isLSmooth_iff.2 ⟨by positivity, differentiable_nesterovSmooth hconv hcont hμ,
      fun y₁ y₂ ↦ ?_⟩, convexOn_nesterovSmooth hconv hcont hμ,
    isMaxOn_nesterovSmooth_conj_iff_eq_gradient hconv hcont hμ,
    fun y ↦ by rw [one_div, gradient_nesterovSmooth hconv hcont hμ y]⟩,
    fun y ↦ ⟨sub_nesterovSmooth_nonneg hconv hcont hμ y,
      sub_nesterovSmooth_le hconv hC hlip hμ y⟩, abs_nesterovSmooth_sub_le hconv hC hlip hμ,
    fun y ↦ by rw [nesterovSmooth_eq_proximalMap hconv hcont hμ y, add_comm],
    fun y ↦ ⟨sub_nonneg.2 (nesterovSmooth_le_nesterovSmooth hconv hcont hμ₂ hμ₁₂ y),
      nesterovSmooth_sub_nesterovSmooth_le hconv hC hlip hμ₂ hμ₁₂ y⟩,
    norm_gradient_nesterovSmooth_sub_le hconv hC hlip hμ₂ hμ₁₂⟩
  have hgl := (lipschitzWith_gradient_nesterovSmooth hconv hcont hμ).dist_le_mul y₁ y₂
  rwa [Real.coe_toNNReal _ (inv_nonneg.2 hμ.le), dist_eq_norm, dist_eq_norm, ← one_div] at hgl

/-- Proximal `y`-subproblem identities. -/
theorem lemma_y_subproblem [CompleteSpace Y] {h : Y → ℝ} (hconv : ConvexOn ℝ univ h) {C_h : ℝ} (hC :
    0 ≤ C_h) (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖) (b : Y) {β μ : ℝ} (hβ : 0 < β)
    (hμ : 0 < μ) {y_bar : Y} (hy_bar : IsMinOn (fun y ↦ nesterovSmooth h μ y + (β / 2) * ‖y - b‖ ^
    2) univ y_bar) : y_bar = proximalMap (fun y ↦ (nesterovSmooth h μ y : EReal)) (β⁻¹).toNNReal b ∧
    y_bar = (1 + β * μ)⁻¹ • (yProxCheck h b β μ + (β * μ) • b) ∧ β • (b - y_bar) ∈ realSubdiff h
    (yProxCheck h b β μ) ∧ ‖y_bar - yProxCheck h b β μ‖ ≤ μ * C_h := by
  have hcont := continuous_of_lipschitz_real hC hlip
  let ψ : Y → EReal := fun y ↦ (nesterovSmooth h μ y : EReal)
  have hψc : Convex ℝ {p : Y × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    simpa [ψ] using convexOn_iff_convex_epigraph.1 (convexOn_nesterovSmooth hconv hcont hμ)
  have hψl : LowerSemicontinuous ψ := (continuous_coe_real_ereal.comp (differentiable_nesterovSmooth
    hconv hcont hμ).continuous).lowerSemicontinuous
  have hτ : 0 < (β⁻¹).toNNReal := Real.toNNReal_pos.2 (inv_pos.2 hβ)
  have hye : y_bar = proximalMap ψ (β⁻¹).toNNReal b := by
    rw [eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_coe _) hψc hψl hτ,
      mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro y; simp only [coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      Real.coe_toNNReal β⁻¹ (inv_pos.2 hβ).le, dist_eq_norm, norm_sub_rev b, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hid (u : ℝ) : u / (2 * β⁻¹) = (β / 2) * u := by field_simp [hβ.ne']
    rw [hid, hid]; exact isMinOn_univ_iff.1 hy_bar y
  exact ⟨hye, hye ▸ yProxCheck_def h b β μ ▸ proximalMap_nesterovSmooth_eq hconv hcont hβ hμ b, hye
    ▸ yProxCheck_def h b β μ ▸ (realSubdiff_eq_subdifferential_of_convexOn hconv _).symm ▸
    smul_sub_proximalMap_nesterovSmooth_mem_subdifferential hconv hcont hβ hμ b, hye ▸
    yProxCheck_def h b β μ ▸ norm_proximalMap_nesterovSmooth_sub_le hconv hC hlip hβ hμ b⟩
end NesterovSmoothingWrappers

/-- Counterexample to strict positivity in `\label{lemma:nesterov:smoothing}`(b) at `y = 0`. -/
theorem lemma_nesterov_smoothing_strict_pos_counterexample : ConvexOn ℝ univ (fun y : EuclideanSpace
    ℝ (Fin 1) ↦ ‖y‖) ∧ (0 : ℝ) ≤ 1 ∧ (∀ y₁ y₂ : EuclideanSpace ℝ (Fin 1), |‖y₁‖ - ‖y₂‖| ≤ 1 * ‖y₁ -
    y₂‖) ∧ (0 : ℝ) < 1 ∧ ‖(0 : EuclideanSpace ℝ (Fin 1))‖ - nesterovSmooth (fun y : EuclideanSpace ℝ
    (Fin 1) ↦ ‖y‖) 1 0 = 0 ∧ ¬ (0 < ‖(0 : EuclideanSpace ℝ (Fin 1))‖ - nesterovSmooth (fun y :
    EuclideanSpace ℝ (Fin 1) ↦ ‖y‖) 1 0) := by
  refine ⟨convexOn_univ_norm, zero_le_one, fun y₁ y₂ ↦ by simpa using abs_norm_sub_norm_le y₁ y₂,
    zero_lt_one, ?_⟩
  have hle := nesterovSmooth_le (H := EuclideanSpace ℝ (Fin 1)) convexOn_univ_norm continuous_norm
    zero_lt_one 0
  have hge : 0 ≤ nesterovSmooth (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖) 1 0 := by
    rw [nesterovSmooth_eq_proximalMap convexOn_univ_norm continuous_norm zero_lt_one 0]; positivity
  rw [norm_zero] at hle ⊢; rw [le_antisymm hle hge]; norm_num

section SchedulePowerBounds
private lemma rpow_add_one_sub_bounds {x p : ℝ} (hx : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1) : p * (x + 1)
    ^ (p - 1) ≤ (x + 1) ^ p - x ^ p ∧ (x + 1) ^ p - x ^ p ≤ p * x ^ (p - 1) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p) (Icc x (x + 1)) := fun u hu ↦
    (Real.continuousAt_rpow_const u p (Or.inl (hx.trans_le hu.1).ne')).continuousWithinAt
  obtain ⟨c, ⟨hxc, hc1⟩, hce⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ p) (fun u ↦ p * u ^ (p
    - 1)) (lt_add_one x) hcont (fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans hu.1).ne'))
  rw [add_sub_cancel_left, div_one] at hce; rw [← hce]
  have hexp : p - 1 ≤ 0 := by linarith [hp.2]
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hx.trans hxc) hc1.le hexp) hp.1.le,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxc.le hexp) hp.1.le⟩

/-- General-`ξ` schedule ratio bound (`\label{lemma:bound:mumumu}` for `t ≥ 2`). -/
theorem smoothSeq_ratio_sub_one_sq_le_of_two_le {β₀ ξ p χ : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ) (hp : p ∈
    Ioo (0 : ℝ) 1) (hχ : 0 < χ) {t : ℕ} (ht : 2 ≤ t) : (smoothSeq β₀ ξ p χ (t - 1) / smoothSeq β₀ ξ
    p χ t - 1) ^ 2 ≤ 6 / (t : ℝ) - 6 / ((t : ℝ) + 1) := by
  let s : ℝ := ((t - 1 : ℕ) : ℝ)
  have hs1 : 1 ≤ s := by dsimp [s]; exact_mod_cast Nat.le_sub_one_of_lt (one_lt_two.trans_le ht)
  have hsp : 0 < s := zero_lt_one.trans_le hs1; have hsr := Real.rpow_pos_of_pos hsp p
  have hte : (t : ℝ) = s + 1 := by
    dsimp [s]; rw [Nat.cast_sub (one_le_two.trans ht), Nat.cast_one, sub_add_cancel]
  have hreq : smoothSeq β₀ ξ p χ (t - 1) / smoothSeq β₀ ξ p χ t - 1 = ξ * ((s + 1) ^ p - s ^ p) / (1
    + ξ * s ^ p) := by
    rw [smoothSeq_def, smoothSeq_def, penaltySeq_def, penaltySeq_def, hte]
    change χ / (β₀ * (1 + ξ * s ^ p)) / (χ / (β₀ * (1 + ξ * (s + 1) ^ p))) - 1 = _
    have hd2 : 1 + ξ * (s + 1) ^ p ≠ 0 := by
      have := Real.rpow_nonneg (by positivity : 0 ≤ s + 1) p; positivity
    field_simp [hχ.ne', hβ₀.ne', show 1 + ξ * s ^ p ≠ 0 by positivity, hd2]; ring
  have hdnn := sub_nonneg.2 (Real.rpow_le_rpow hsp.le (le_add_of_nonneg_right zero_le_one) hp.1.le)
  have hrle : ξ * ((s + 1) ^ p - s ^ p) / (1 + ξ * s ^ p) ≤ 1 / s := by
    have hst := (div_le_div_of_nonneg_left (mul_nonneg hξ.le hdnn) (mul_pos hξ hsr)
      (by linarith : ξ * s ^ p ≤ 1 + ξ * s ^ p)).trans_eq (mul_div_mul_left _ _ hξ.ne')
    have hdv := div_le_div_of_nonneg_right (((rpow_add_one_sub_bounds hsp hp).2).trans
      (by simpa using mul_le_mul_of_nonneg_right hp.2.le (Real.rpow_nonneg hsp.le (p - 1)))) hsr.le
    rw [← Real.rpow_sub hsp, show p - 1 - p = -1 by ring, Real.rpow_neg_one, ← one_div] at hdv
    exact hst.trans hdv
  refine ((hreq ▸ pow_le_pow_left₀ (by positivity) hrle 2).trans_eq (one_div_pow s 2)).trans ?_
  rw [hte, show 6 / (s + 1) - 6 / (s + 1 + 1) = 6 / ((s + 1) * (s + 2)) by
    field_simp [show s + 1 ≠ 0 by positivity, show s + 1 + 1 ≠ 0 by positivity,
      show (s + 1) * (s + 2) ≠ 0 by positivity]; ring,
    div_le_div_iff₀ (sq_pos_of_pos hsp) (by positivity : 0 < (s + 1) * (s + 2))]; nlinarith

/-- Smoothing-schedule ratio bound for `ξ ∈ (0, 1)` and `t ≥ 1`. -/
theorem lemma_bound_mumumu {β₀ ξ p χ : ℝ} (hβ₀ : 0 < β₀) (hξ : ξ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 :
    ℝ) 1) (hχ : 0 < χ) {t : ℕ} (ht : 1 ≤ t) : (smoothSeq β₀ ξ p χ (t - 1) / smoothSeq β₀ ξ p χ t -
    1) ^ 2 ≤ 6 / (t : ℝ) - 6 / ((t : ℝ) + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [Nat.sub_self, smoothSeq_def, smoothSeq_def, penaltySeq_zero hp.1, penaltySeq_one,
      Nat.cast_one, show χ / β₀ / (χ / (β₀ * (1 + ξ))) - 1 = ξ by
        field_simp [hχ.ne', hβ₀.ne', show 1 + ξ ≠ 0 by linarith [hξ.1]]; ring]
    nlinarith [hξ.1, hξ.2]
  · exact smoothSeq_ratio_sub_one_sq_le_of_two_le hβ₀ hξ.1 hp hχ ht2

/-- Concave power difference bounds for `t ≥ 1` and `p ∈ (0, 1)`. -/
theorem lemma_lp_bounds {t p : ℝ} (ht : 1 ≤ t) (hp : p ∈ Ioo (0 : ℝ) 1) : -1 ≤ (t + 1) ^ p - t ^ p -
    2 * p * (t + 1) ^ (p - 1) ∧ (t + 1) ^ p - t ^ p - 2 * p * (t + 1) ^ (p - 1) ≤ 0 := by
  have htp : 0 < t := zero_lt_one.trans_le ht; have hexp : p - 1 ≤ 0 := by linarith [hp.2]
  obtain ⟨hlo, hhi⟩ := rpow_add_one_sub_bounds htp hp; refine ⟨?_, ?_⟩
  · have ht1 := (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : 1 ≤ t + 1) hexp).trans_eq
      (Real.one_rpow _); nlinarith [hp.1, hp.2]
  · have h2t := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < t + 1)
      (by linarith : t + 1 ≤ 2 * t) hexp
    have h2p : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hp.1])
    have hcb := (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg htp.le (p - 1))).trans
      ((Real.mul_rpow zero_le_two htp.le).symm ▸ h2t); nlinarith [hp.1]

/-- Partial-sum `ℓ_p` bounds for integers `T ≥ 1` and `p ∈ (0, 1)`. -/
theorem lemma_lp_bounds_2 {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : (1 - p) * (T : ℝ)
    ^ (1 - p) ≤ (∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ p) ∧ (∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ p) ≤
    (T : ℝ) ^ (1 - p) / (1 - p) := by
  let q : ℝ := 1 - p
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [q]; linarith [hp.2], by dsimp [q]; linarith [hp.1]⟩
  constructor
  · have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hcd : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by
      exact_mod_cast (show (Finset.Icc 1 T).card = T by rw [Nat.card_Icc]; omega)
    have hsge : (T : ℝ) * (1 / (T : ℝ) ^ p) ≤ ∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ p :=
      (by rw [Finset.sum_const, nsmul_eq_mul, hcd] :
        (T : ℝ) * (1 / (T : ℝ) ^ p) = ∑ _t ∈ Finset.Icc 1 T, 1 / (T : ℝ) ^ p).trans_le <|
        Finset.sum_le_sum fun t ht ↦ by
          have htp : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by have := (Finset.mem_Icc.1 ht).1; omega)
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos htp p) (Real.rpow_le_rpow htp.le
            (Nat.cast_le.2 (Finset.mem_Icc.1 ht).2) hp.1.le)
    have hpe : (T : ℝ) * (1 / (T : ℝ) ^ p) = (T : ℝ) ^ (1 - p) := by
      rw [mul_one_div, Real.rpow_sub hTp, Real.rpow_one]
    nlinarith [hq.2, Real.rpow_nonneg hTp.le (1 - p)]
  · induction T, hT using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, div_one]
      exact (le_div_iff₀ hq.1).2 (by linarith [hp.1])
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have htle : 1 / ((m + 1 : ℕ) : ℝ) ^ p ≤ (((m : ℝ) + 1) ^ q - (m : ℝ) ^ q) / q := by
        rw [Nat.cast_add, Nat.cast_one, show 1 / ((m : ℝ) + 1) ^ p = ((m : ℝ) + 1) ^ (q - 1) by
          rw [show q - 1 = -p by dsimp [q]; ring, Real.rpow_neg (by positivity), one_div],
          le_div_iff₀ hq.1, mul_comm]
        exact (rpow_add_one_sub_bounds (Nat.cast_pos.2 (by omega)) hq).1
      exact (add_le_add ih htle).trans_eq (by push_cast; ring)
end SchedulePowerBounds

end Papers.arxiv_2411_07496
