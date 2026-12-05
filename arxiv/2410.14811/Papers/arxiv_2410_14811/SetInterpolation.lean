module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.Preliminaries

import Mathlib.Analysis.Convex.Hull

/-!
# Set Interpolation Theory: Helpers and Necessity

Formalization of the indicator-function bridge, quadratic interpolation equivalences, Vial's
strongly convex ball-intersection lemma, convex-hull diameter bound, and Theorem 1
(`Thm:Interpolation_Necc`) from Section 3 of `arXiv:2410.14811`.

## Main declarations

- `Papers.arxiv_2410_14811.isSetInterpolable_iff_indicator`
- `Papers.arxiv_2410_14811.norm_sub_smul_le_iff_quad`,
  `Papers.arxiv_2410_14811.norm_sub_smul_le_sub_iff_quad`,
  `Papers.arxiv_2410_14811.closedBall_subset_closedBall_center_dist`
- `Papers.arxiv_2410_14811.interpConditions_mono_lam`
- `Papers.arxiv_2410_14811.isStronglyConvexSet_iInter_closedBall`,
  `Papers.arxiv_2410_14811.diam_convexHull_le`,
  `Papers.arxiv_2410_14811.mem_deltaInterior_sum_of_slack`
- `Papers.arxiv_2410_14811.interpConditions_of_isSetInterpolable` (`Thm:Interpolation_Necc`)

## Source correspondence

- `Interpolation.tex`:
  indicator-function remark and `\label{Thm:Interpolation_Necc}`.

## Formalization Notes

None in this module (see `Papers/arxiv_2410_14811/SetInterpolationSuff.lean` and
`README.md#formalization-notes` for sufficiency boundary cases).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2410_14811

section IndicatorBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Indicator-function reformulation remark** (`Interpolation.tex`, Section 3):
normal-cone membership `v ∈ N_C(z)` is equivalent to subgradient membership `v ∈ ∂ι_C(z)`, and
`x ∈ deltaInterior δ C` (`0 ≤ δ`) is equivalent to `ι_C(x + δ • ζ) = 0` for all `‖ζ‖ ≤ 1`. -/
theorem isSetInterpolable_iff_indicator {ι κ : Type*} {α β D : ℝ≥0∞}
    {z v : ι → E} {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    IsSetInterpolable α β D z v x δ ↔
      ∃ C : Set E, InSetClass α β D C ∧
        (∀ i : ι, z i ∈ C ∧
          v i ∈ Optimization.erealSubdifferential (Optimization.erealIndicator C) (z i)) ∧
        (∀ k : κ, ∀ ζ : E, ‖ζ‖ ≤ 1 →
          Optimization.erealIndicator C (x k + δ k • ζ) = 0) := by
  rw [isSetInterpolable_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun i ↦ and_congr_right fun _ ↦ ?_
    rw [Optimization.erealSubdifferential_erealIndicator_eq_normalCone]
  · refine forall_congr' fun k ↦ ?_
    rw [mem_deltaInterior_iff]
    constructor
    · intro hsub ζ hζ
      have hmem : x k + δ k • ζ ∈ C := hsub <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hδ k)]
        exact (mul_le_mul_of_nonneg_left hζ (hδ k)).trans_eq (mul_one _)
      exact Optimization.erealIndicator_of_mem hmem
    · intro hind y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      rcases (hδ k).eq_or_lt with h0 | hpos
      · have hyx : y = x k := sub_eq_zero.1 (norm_le_zero_iff.1 (hy.trans_eq h0.symm))
        have h0' := hind 0 (by simp)
        rw [smul_zero, add_zero] at h0'
        rw [hyx]
        exact Optimization.erealIndicator_eq_zero_iff.1 h0'
      · set ζ : E := (δ k)⁻¹ • (y - x k)
        have hζ : ‖ζ‖ ≤ 1 := by
          dsimp only [ζ]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
            inv_mul_le_iff₀ hpos, mul_one]
          exact hy
        have hEq : x k + δ k • ζ = y := by
          dsimp only [ζ]; rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]
        have h0' := hind ζ hζ
        rw [hEq] at h0'
        exact Optimization.erealIndicator_eq_zero_iff.1 h0'

end IndicatorBridge

section InterpHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic equivalence between `‖(a - γ⁻¹ n) - b‖ ≤ γ⁻¹` and
`⟪n, b - a⟫ + (γ / 2) ‖a - b‖ ^ 2 ≤ 0` when `‖n‖ = 1` and `γ > 0`. -/
theorem norm_sub_smul_le_iff_quad {γ : ℝ} (hγ : 0 < γ) {a b n : E} (hn : ‖n‖ = 1) :
    ‖(a - γ⁻¹ • n) - b‖ ≤ γ⁻¹ ↔ ⟪n, b - a⟫_ℝ + (γ / 2) * ‖a - b‖ ^ 2 ≤ 0 := by
  have hr : 0 < γ⁻¹ := inv_pos.2 hγ
  have hsq : ‖(a - γ⁻¹ • n) - b‖ ≤ γ⁻¹ ↔ ‖(a - γ⁻¹ • n) - b‖ ^ 2 ≤ (γ⁻¹) ^ 2 := by
    constructor
    · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · intro h; nlinarith [norm_nonneg ((a - γ⁻¹ • n) - b)]
  rw [hsq]
  have hexp : ‖(a - γ⁻¹ • n) - b‖ ^ 2 =
      ‖a - b‖ ^ 2 + 2 * γ⁻¹ * ⟪n, b - a⟫_ℝ + (γ⁻¹) ^ 2 := by
    have h1 : (a - γ⁻¹ • n) - b = (a - b) - γ⁻¹ • n := by abel
    rw [h1, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one,
      real_inner_smul_right, real_inner_comm n (a - b),
      show a - b = -(b - a) by abel, inner_neg_right]
    ring
  rw [hexp]
  have hmul : ‖a - b‖ ^ 2 + 2 * γ⁻¹ * ⟪n, b - a⟫_ℝ + (γ⁻¹) ^ 2 ≤ (γ⁻¹) ^ 2 ↔
      2 * γ⁻¹ * (⟪n, b - a⟫_ℝ + (γ / 2) * ‖a - b‖ ^ 2) ≤ 0 := by
    have hEq : 2 * γ⁻¹ * (⟪n, b - a⟫_ℝ + (γ / 2) * ‖a - b‖ ^ 2) =
        ‖a - b‖ ^ 2 + 2 * γ⁻¹ * ⟪n, b - a⟫_ℝ := by
      field_simp [hγ.ne']
      ring
    rw [hEq]
    constructor <;> intro h <;> linarith
  rw [hmul]
  constructor
  · intro h; exact nonpos_of_mul_nonpos_right h (by positivity)
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

/-- Algebraic equivalence for `(Interp2)` when `‖n‖ = 1`, `γ > 0`, and `s ≤ γ⁻¹`:
`‖(a - γ⁻¹ n) - w‖ ≤ γ⁻¹ - s` iff `⟪n, (w + s n) - a⟫ + (γ / 2) (‖w - a‖ ^ 2 - s ^ 2) ≤ 0`. -/
theorem norm_sub_smul_le_sub_iff_quad {γ s : ℝ} (hγ : 0 < γ) (hs : s ≤ γ⁻¹)
    {a w n : E} (hn : ‖n‖ = 1) :
    ‖(a - γ⁻¹ • n) - w‖ ≤ γ⁻¹ - s ↔
      ⟪n, (w + s • n) - a⟫_ℝ + (γ / 2) * (‖w - a‖ ^ 2 - s ^ 2) ≤ 0 := by
  have hr : 0 < γ⁻¹ := inv_pos.2 hγ
  have hrs : 0 ≤ γ⁻¹ - s := sub_nonneg.2 hs
  have hsq : ‖(a - γ⁻¹ • n) - w‖ ≤ γ⁻¹ - s ↔ ‖(a - γ⁻¹ • n) - w‖ ^ 2 ≤ (γ⁻¹ - s) ^ 2 := by
    constructor
    · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · intro h; nlinarith [norm_nonneg ((a - γ⁻¹ • n) - w)]
  rw [hsq]
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have h1 : (a - γ⁻¹ • n) - w = -(w - a) - γ⁻¹ • n := by abel
  have hexp : ‖(a - γ⁻¹ • n) - w‖ ^ 2 =
      ‖w - a‖ ^ 2 + 2 * γ⁻¹ * ⟪n, w - a⟫_ℝ + (γ⁻¹) ^ 2 := by
    rw [h1, norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one,
      inner_neg_left, real_inner_smul_right, real_inner_comm n (w - a)]
    ring
  have hin : ⟪n, (w + s • n) - a⟫_ℝ = ⟪n, w - a⟫_ℝ + s := by
    rw [show (w + s • n) - a = (w - a) + s • n by abel, inner_add_right, real_inner_smul_right,
      hnn, mul_one]
  rw [hexp, hin]
  have hmul : ‖w - a‖ ^ 2 + 2 * γ⁻¹ * ⟪n, w - a⟫_ℝ + (γ⁻¹) ^ 2 ≤ (γ⁻¹ - s) ^ 2 ↔
      2 * γ⁻¹ * (⟪n, w - a⟫_ℝ + s + (γ / 2) * (‖w - a‖ ^ 2 - s ^ 2)) ≤ 0 := by
    have hEq : 2 * γ⁻¹ * (⟪n, w - a⟫_ℝ + s + (γ / 2) * (‖w - a‖ ^ 2 - s ^ 2)) =
        (‖w - a‖ ^ 2 + 2 * γ⁻¹ * ⟪n, w - a⟫_ℝ + (γ⁻¹) ^ 2) - (γ⁻¹ - s) ^ 2 := by
      field_simp [hγ.ne']
      ring
    rw [hEq]
    constructor <;> intro h <;> linarith
  rw [hmul]
  constructor
  · intro h; exact nonpos_of_mul_nonpos_right h (by positivity)
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

/-- Ball containment implies center distance bound: if `closedBall w s ⊆ closedBall c r` with
`0 ≤ s` and `Nontrivial E`, then `s ≤ r` and `‖c - w‖ ≤ r - s`. -/
theorem closedBall_subset_closedBall_center_dist [Nontrivial E] {w c : E} {s r : ℝ}
    (hs : 0 ≤ s) (hsub : Metric.closedBall w s ⊆ Metric.closedBall c r) :
    s ≤ r ∧ ‖c - w‖ ≤ r - s := by
  by_cases hcw : w = c
  · subst hcw
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hmem : w + (s * ‖v‖⁻¹) • v ∈ Metric.closedBall w r := hsub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hs (inv_nonneg.2 hvn.le)), mul_assoc,
        inv_mul_cancel₀ hvn.ne', mul_one]
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hs (inv_nonneg.2 hvn.le)), mul_assoc,
      inv_mul_cancel₀ hvn.ne', mul_one] at hmem
    exact ⟨hmem, by rw [sub_self, norm_zero]; linarith⟩
  · have hpos : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hcw)
    set u : E := ‖w - c‖⁻¹ • (w - c)
    have hu1 : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have hmem : w + s • u ∈ Metric.closedBall c r := hsub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs, hu1, mul_one]
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hnorm : ‖w + s • u - c‖ = ‖w - c‖ + s := by
      have h1 : w + s • u - c = (1 + s * ‖w - c‖⁻¹) • (w - c) := by dsimp only [u]; module
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, mul_assoc,
        inv_mul_cancel₀ hpos.ne', mul_one]
    rw [hnorm] at hmem
    have hsym : ‖c - w‖ = ‖w - c‖ := norm_sub_rev c w
    exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `InterpConditions` in the diameter slack parameter `λ`:
if `lam₁ ≤ lam₂` and `D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal`, then `lam₁` implies `lam₂`. -/
theorem interpConditions_mono_lam {ι κ : Type*} {α β D : ℝ≥0∞}
    {z v : ι → E} {x : κ → E} {δ : κ → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hD : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal)
    (h : InterpConditions α β D z v x δ lam₁) :
    InterpConditions α β D z v x δ lam₂ := by
  rw [interpConditions_def] at h ⊢
  obtain ⟨w, hw⟩ := h
  rw [interpConditionsWith_def] at hw
  rcases hw with ⟨h1, h2, h3, h4⟩
  refine ⟨w, ?_⟩
  rw [interpConditionsWith_def]
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with rfl | ⟨h4a, h4b, h4c⟩
  · exact Or.inl rfl
  · rcases hD with rfl | hD'
    · exact Or.inl rfl
    · right
      have hnn : 0 ≤ D.toReal - 2 * β⁻¹.toReal := sub_nonneg.2 hD'
      have hmul : lam₁ * (D.toReal - 2 * β⁻¹.toReal) ≤ lam₂ * (D.toReal - 2 * β⁻¹.toReal) :=
        mul_le_mul_of_nonneg_right hlam hnn
      exact ⟨fun i j ↦ (h4a i j).trans hmul, fun i k ↦ (h4b i k).trans (by linarith),
        fun k l ↦ (h4c k l).trans (by linarith)⟩

/-- Any nonempty intersection of closed balls of a fixed radius `r = γ⁻¹` (`0 < γ < ⊤`) is
`γ`-strongly convex (Vial, Proposition 2). -/
theorem isStronglyConvexSet_iInter_closedBall {ι : Type*} {γ : ℝ≥0∞}
    (hγ₀ : γ ≠ 0) (hγt : γ ≠ ⊤) {c : ι → E}
    (hne : (⋂ y : ι, Metric.closedBall (c y) γ.toReal⁻¹).Nonempty) :
    IsStronglyConvexSet γ (⋂ y : ι, Metric.closedBall (c y) γ.toReal⁻¹) := by
  set r : ℝ := γ.toReal⁻¹
  have hγpos : 0 < γ.toReal := ENNReal.toReal_pos hγ₀ hγt
  have hr_pos : 0 < r := inv_pos.2 hγpos
  set C₀ : Set E := ⋂ y : ι, Metric.closedBall (c y) r
  have hcl : IsClosed C₀ := isClosed_iInter fun _ ↦ isClosed_closedBall
  have hcv : Convex ℝ C₀ := convex_iInter fun _ ↦ convex_closedBall _ _
  rw [isStronglyConvexSet_iff_of_pos_ne_top hγ₀ hγt]
  refine ⟨hne, hcl, hcv, fun z hz n hn hn1 ↦ ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev,
    norm_sub_smul_le_iff_quad hγpos hn1]
  by_cases hxz : x = z
  · subst hxz; simp
  · have hstep : ∀ t : ℝ, 0 < t → t < 1 →
        ⟪n, x - z⟫_ℝ + (1 - t) * ‖x - z‖ ^ 2 / (2 * r) ≤ 0 := fun t ht0 ht1 ↦ by
      set m : E := (1 - t) • z + t • x
      set δt : ℝ := t * (1 - t) * ‖x - z‖ ^ 2 / (2 * r)
      have hδt_nn : 0 ≤ δt := by positivity
      have hm_ball : Metric.closedBall m δt ⊆ C₀ := by
        intro w hw
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        simp only [C₀, mem_iInter, Metric.mem_closedBall, dist_eq_norm]
        intro y
        have hzy : ‖z - c y‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using mem_iInter.1 hn.1 y
        have hxy : ‖x - c y‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using mem_iInter.1 hx y
        have hpara : ‖m - c y‖ ^ 2 =
            (1 - t) * ‖z - c y‖ ^ 2 + t * ‖x - c y‖ ^ 2 - t * (1 - t) * ‖x - z‖ ^ 2 := by
          have h1 : m - c y = (1 - t) • (z - c y) + t • (x - c y) := by dsimp only [m]; module
          rw [h1, norm_add_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.2 ht1.le), Real.norm_of_nonneg ht0.le,
            real_inner_smul_left, real_inner_smul_right]
          have h3 : ‖x - z‖ ^ 2 = ‖z - c y‖ ^ 2 - 2 * ⟪z - c y, x - c y⟫_ℝ + ‖x - c y‖ ^ 2 := by
            rw [show x - z = (x - c y) - (z - c y) by abel, norm_sub_sq_real,
              real_inner_comm (z - c y) (x - c y)]
            ring
          rw [h3]; ring
        have hle_m : ‖m - c y‖ ^ 2 ≤ r ^ 2 - t * (1 - t) * ‖x - z‖ ^ 2 := by
          have hzy2 : ‖z - c y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzy 2
          have hxy2 : ‖x - c y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
          nlinarith
        have hle_r : ‖m - c y‖ ≤ r - δt := by
          have hsq_rhs : r ^ 2 - t * (1 - t) * ‖x - z‖ ^ 2 ≤ (r - δt) ^ 2 := by
            have hEq : (r - δt) ^ 2 - (r ^ 2 - t * (1 - t) * ‖x - z‖ ^ 2) = δt ^ 2 := by
              dsimp only [δt]; field_simp [hr_pos.ne']; ring
            nlinarith [sq_nonneg δt]
          have hrt : 0 ≤ r - δt := by
            have hle_0 : 0 ≤ r ^ 2 - t * (1 - t) * ‖x - z‖ ^ 2 :=
              le_trans (sq_nonneg _) hle_m
            have hδ_le : δt ≤ r / 2 := by
              dsimp only [δt]
              rw [div_le_div_iff₀ (by positivity) zero_lt_two]
              nlinarith
            linarith
          nlinarith [norm_nonneg (m - c y)]
        calc ‖w - c y‖ = ‖(w - m) + (m - c y)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖w - m‖ + ‖m - c y‖ := norm_add_le _ _
          _ ≤ δt + (r - δt) := add_le_add hw hle_r
          _ = r := by ring
      have hmem_n : m + δt • n ∈ C₀ := hm_ball <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδt_nn, hn1, mul_one]
      have hineq := hn.2 (m + δt • n) hmem_n
      have hdiff : m + δt • n - z = t • (x - z) + δt • n := by dsimp only [m]; module
      rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn1] at hineq
      have hfac : t * (⟪n, x - z⟫_ℝ + (1 - t) * ‖x - z‖ ^ 2 / (2 * r)) ≤ 0 := by
        have hEq : t * (⟪n, x - z⟫_ℝ + (1 - t) * ‖x - z‖ ^ 2 / (2 * r)) =
            t * ⟪n, x - z⟫_ℝ + δt * 1 ^ 2 := by
          dsimp only [δt]; ring
        linarith
      exact nonpos_of_mul_nonpos_right hfac ht0
    have hlim : Tendsto (fun m : ℕ ↦
        ⟪n, x - z⟫_ℝ + (1 - ((m : ℝ) + 2)⁻¹) * ‖x - z‖ ^ 2 / (2 * r)) atTop
        (𝓝 (⟪n, x - z⟫_ℝ + (1 - 0) * ‖x - z‖ ^ 2 / (2 * r))) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hshift := h1.comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using hshift
      exact tendsto_const_nhds.add
        (((tendsto_const_nhds.sub h0).mul_const _).div_const _)
    have hle := le_of_tendsto hlim (Eventually.of_forall fun m ↦ by
      have hm0 : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
      have hm1 : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact hstep _ hm0 hm1)
    have hEq : (1 - 0) * ‖x - z‖ ^ 2 / (2 * r) = (γ.toReal / 2) * ‖z - x‖ ^ 2 := by
      rw [norm_sub_rev]; dsimp only [r]; field_simp [hγpos.ne']; ring
    linarith

/-- Convex hull preserves boundedness and pairwise norm bounds (hence diameter). -/
theorem diam_convexHull_le {A : Set E} {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    Bornology.IsBounded (convexHull ℝ A) ∧ Metric.diam (convexHull ℝ A) ≤ D := by
  have hle_hull : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖x - y‖ ≤ D := by
    intro x hx
    have hxa : ∀ a ∈ A, ‖x - a‖ ≤ D := by
      intro a ha
      have hcv : Convex ℝ {u : E | ‖u - a‖ ≤ D} := by
        intro u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hsum
        change ‖(c₁ • u₁ + c₂ • u₂) - a‖ ≤ D
        have h1 : (c₁ • u₁ + c₂ • u₂) - a = c₁ • (u₁ - a) + c₂ • (u₂ - a) := by
          calc (c₁ • u₁ + c₂ • u₂) - a = (c₁ • u₁ + c₂ • u₂) - (c₁ + c₂) • a := by
                rw [hsum, one_smul]
            _ = c₁ • (u₁ - a) + c₂ • (u₂ - a) := by module
        rw [h1]
        calc ‖c₁ • (u₁ - a) + c₂ • (u₂ - a)‖
            ≤ ‖c₁ • (u₁ - a)‖ + ‖c₂ • (u₂ - a)‖ := norm_add_le _ _
          _ = c₁ * ‖u₁ - a‖ + c₂ * ‖u₂ - a‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
          _ ≤ c₁ * D + c₂ * D := add_le_add
                (mul_le_mul_of_nonneg_left hu₁ hc₁) (mul_le_mul_of_nonneg_left hu₂ hc₂)
          _ = D := by rw [← add_mul, hsum, one_mul]
      exact convexHull_min (fun b hb ↦ hA b hb a ha) hcv hx
    intro y hy
    have hcv : Convex ℝ {v : E | ‖x - v‖ ≤ D} := by
      intro v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ hsum
      change ‖x - (c₁ • v₁ + c₂ • v₂)‖ ≤ D
      have h1 : x - (c₁ • v₁ + c₂ • v₂) = c₁ • (x - v₁) + c₂ • (x - v₂) := by
        calc x - (c₁ • v₁ + c₂ • v₂) = (c₁ + c₂) • x - (c₁ • v₁ + c₂ • v₂) := by
              rw [hsum, one_smul]
          _ = c₁ • (x - v₁) + c₂ • (x - v₂) := by module
      rw [h1]
      calc ‖c₁ • (x - v₁) + c₂ • (x - v₂)‖
          ≤ ‖c₁ • (x - v₁)‖ + ‖c₂ • (x - v₂)‖ := norm_add_le _ _
        _ = c₁ * ‖x - v₁‖ + c₂ * ‖x - v₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
        _ ≤ c₁ * D + c₂ * D := add_le_add
              (mul_le_mul_of_nonneg_left hv₁ hc₁) (mul_le_mul_of_nonneg_left hv₂ hc₂)
        _ = D := by rw [← add_mul, hsum, one_mul]
    exact convexHull_min (fun a ha ↦ hxa a ha) hcv hy
  refine ⟨Metric.isBounded_iff.2 ⟨D, fun x hx y hy ↦ by
      simpa [dist_eq_norm] using hle_hull x hx y hy⟩,
    Metric.diam_le_of_forall_dist_le hD fun x hx y hy ↦ by
      simpa [dist_eq_norm] using hle_hull x hx y hy⟩

/-- Given `w_k ∈ deltaInterior (max 0 (δ - r)) C₀` and `‖x_k - w_k‖ ≤ r - δ + max 0 (δ - r)`,
the Minkowski sum `C₀ + closedBall 0 r` satisfies `x_k ∈ deltaInterior δ (C₀ + closedBall 0 r)`. -/
theorem mem_deltaInterior_sum_of_slack {C₀ : Set E} {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) {x_k w_k : E}
    (hs : w_k ∈ deltaInterior (max 0 (δ - r)) C₀)
    (hdist : ‖x_k - w_k‖ ≤ r - δ + max 0 (δ - r)) :
    x_k ∈ deltaInterior δ (C₀ + Metric.closedBall (0 : E) r) := by
  set s : ℝ := max 0 (δ - r)
  have hs_nn : 0 ≤ s := le_max_left 0 _
  rw [mem_deltaInterior_iff] at hs ⊢
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  by_cases hyx : y = x_k
  · subst hyx
    have hwC₀ : w_k ∈ C₀ := hs (Metric.mem_closedBall_self hs_nn)
    refine ⟨w_k, hwC₀, y - w_k, ?_, add_sub_cancel _ _⟩
    rw [mem_closedBall_zero_iff]
    have hmax : r - δ + s ≤ r := by
      dsimp only [s]; rcases le_total 0 (δ - r) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    exact hdist.trans hmax
  · have hpos : 0 < ‖y - x_k‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    set t : ℝ := ‖y - x_k‖
    set ζ : E := t⁻¹ • (y - x_k)
    have hζ1 : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have hy_eq : y = x_k + t • ζ := by
      dsimp only [ζ]; rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]
    set s' : ℝ := min s t
    have hs'_nn : 0 ≤ s' := le_min hs_nn hpos.le
    have hw'_mem : w_k + s' • ζ ∈ C₀ := hs <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs'_nn, hζ1, mul_one]
      exact min_le_left s t
    refine ⟨w_k + s' • ζ, hw'_mem, y - (w_k + s' • ζ), ?_, add_sub_cancel _ _⟩
    rw [mem_closedBall_zero_iff, hy_eq,
      show x_k + t • ζ - (w_k + s' • ζ) = (x_k - w_k) + (t - s') • ζ by module]
    have hts : 0 ≤ t - s' := sub_nonneg.2 (min_le_right s t)
    have hbound : ‖x_k - w_k‖ + (t - s') ≤ r := by
      rcases le_total s t with hst | hts'
      · have hs'_eq : s' = s := min_eq_left hst
        rw [hs'_eq]; linarith
      · have hs'_eq : s' = t := min_eq_right hts'
        rw [hs'_eq, sub_self, add_zero]
        have hmax : r - δ + s ≤ r := by
          dsimp only [s]; rcases le_total 0 (δ - r) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        exact hdist.trans hmax
    calc ‖(x_k - w_k) + (t - s') • ζ‖ ≤ ‖x_k - w_k‖ + ‖(t - s') • ζ‖ := norm_add_le _ _
      _ = ‖x_k - w_k‖ + (t - s') := by rw [norm_smul, Real.norm_of_nonneg hts, hζ1, mul_one]
      _ ≤ r := hbound

end InterpHelpers

section Necessity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 1 (`Thm:Interpolation_Necc`)**:
if observation data `({(z_i, v_i)}_{i ∈ ι}, {(x_k, δ_k)}_{k ∈ κ})` is `C_{α, β, D}`-interpolable
(with `0 ≤ α ≤ β ≤ ∞`, `β > 0`, `v_i ≠ 0`, `δ_k ≥ 0`), then `InterpConditions α β D z v x δ 1`
holds. -/
theorem interpConditions_of_isSetInterpolable [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β)
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hInt : IsSetInterpolable α β D z v x δ) :
    InterpConditions α β D z v x δ 1 := by
  rw [isSetInterpolable_iff] at hInt
  obtain ⟨C, hC_cls, hzv, hxδ⟩ := hInt
  rw [inSetClass_iff] at hC_cls
  rcases hC_cls with ⟨hC_sc, hC_sm, hC_diam⟩
  have hC_sm' := hC_sm
  rw [isSmoothSet_def] at hC_sm'
  rcases hC_sm' with ⟨hC_ne, hC_cl, hC_cv, _⟩
  set rSm : ℝ := β⁻¹.toReal
  have hrSm_nn : 0 ≤ rSm := ENNReal.toReal_nonneg
  set γ : ℝ≥0∞ := effGamma α β
  rw [interpConditions_def]
  by_cases hC_univ : C = Set.univ
  · have hι_empty : IsEmpty ι := ⟨fun i ↦ by
      have hv_cone := (hzv i).2
      rw [hC_univ] at hv_cone
      have h1 := hv_cone.2 (z i + v i) trivial
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
      exact hv i (norm_eq_zero.1 (by nlinarith [norm_nonneg (v i)]))⟩
    have hD_top : D = ⊤ := by
      rcases hC_diam with rfl | ⟨hbdd, -⟩
      · rfl
      · exfalso
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
        obtain ⟨u, hu⟩ := exists_ne (0 : E)
        have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
        have hmem : ((max R 0 + 1) / ‖u‖) • u ∈ Metric.closedBall (0 : E) R :=
          hR (hC_univ ▸ trivial)
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by positivity) hun.le),
          div_mul_cancel₀ _ hun.ne'] at hmem
        linarith [le_max_left R 0]
    refine ⟨x, ?_⟩
    rw [interpConditionsWith_def]
    refine ⟨fun i ↦ hι_empty.elim i, fun i ↦ hι_empty.elim i, fun k ↦ ?_, Or.inl hD_top⟩
    rw [sub_self, norm_zero, interpSlack_def]
    rcases le_total 0 (δ k - rSm) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · obtain ⟨C₀, hC₀_sc, hC₀_eq⟩ :
        ∃ C₀ : Set E, IsStronglyConvexSet γ C₀ ∧ C₀ + Metric.closedBall (0 : E) rSm = C := by
      by_cases hα₀ : α = 0
      · subst hα₀
        have hγ0 : γ = 0 := effGamma_zero hβ₀
        obtain ⟨C₀, hne₀, hcl₀, hcv₀, hEq⟩ :=
          ((isSmoothSet_tfae hβ₀ hC_ne hC_cl hC_cv).out 1 3).1 hC_sm
        exact ⟨C₀, by rw [hγ0, isStronglyConvexSet_zero_iff]; exact ⟨hne₀, hcl₀, hcv₀⟩, hEq⟩
      · exact (isStronglyConvexSet_and_isSmoothSet_iff hα₀ hαβ hC_ne hC_cl hC_cv hC_univ).1
          ⟨hC_sc, hC_sm⟩
    have hC₀_sc' := hC₀_sc
    rw [isStronglyConvexSet_def] at hC₀_sc'
    rcases hC₀_sc' with ⟨hC₀_ne, hC₀_cl, hC₀_cv, _⟩
    have hzi_norm : ∀ i : ι,
        z i - rSm • unitVec (v i) ∈ C₀ ∧
          unitVec (v i) ∈ Optimization.normalCone C₀ (z i - rSm • unitVec (v i)) := by
      intro i
      have hn1 : ‖unitVec (v i)‖ = 1 := norm_unitVec (hv i)
      have hn_C : unitVec (v i) ∈ Optimization.normalCone C (z i) := by
        refine ⟨(hzv i).1, fun y hy ↦ ?_⟩
        rw [unitVec_def, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) ((hzv i).2.2 y hy)
      rcases hrSm_nn.eq_or_lt with hr0 | hr_pos
      · have hC₀_C : C₀ = C := by rw [← hC₀_eq, ← hr0]; ext y; simp
        rw [← hr0, zero_smul, sub_zero, hC₀_C]
        exact ⟨(hzv i).1, hn_C⟩
      · have hz' : z i ∈ C₀ + Metric.closedBall (0 : E) rSm := hC₀_eq ▸ (hzv i).1
        have hn' :
            unitVec (v i) ∈ Optimization.normalCone (C₀ + Metric.closedBall (0 : E) rSm) (z i) :=
          hC₀_eq ▸ hn_C
        rcases Set.mem_add.1 hz' with ⟨c, hc, u, hu, hcu⟩
        rw [mem_closedBall_zero_iff] at hu
        have h1 : ⟪unitVec (v i), (c + rSm • unitVec (v i)) - z i⟫_ℝ ≤ 0 :=
          hn'.2 (c + rSm • unitVec (v i)) ⟨c, hc, rSm • unitVec (v i), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hn1, mul_one],
            rfl⟩
        have hsub : (c + rSm • unitVec (v i)) - z i = rSm • unitVec (v i) - u := by rw [← hcu]; abel
        rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1] at h1
        have hnu : rSm ≤ ⟪unitVec (v i), u⟫_ℝ := by linarith
        have hnsq : ‖u - rSm • unitVec (v i)‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (unitVec (v i)) u,
            norm_smul, Real.norm_of_nonneg hr_pos.le, hn1, mul_one]
          nlinarith [norm_nonneg u]
        have hur : u = rSm • unitVec (v i) :=
          sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (u - rSm • unitVec (v i))]))
        have hcz : z i - rSm • unitVec (v i) = c := by rw [← hcu, hur]; abel
        rw [hcz]
        refine ⟨hc, hc, fun y hy ↦ ?_⟩
        have h2 := hn'.2 (y + rSm • unitVec (v i)) ⟨y, hy, rSm • unitVec (v i), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hn1, mul_one],
          rfl⟩
        have hdiff : (y + rSm • unitVec (v i)) - z i = y - c := by rw [← hcu, hur]; abel
        rwa [hdiff] at h2
    have hzi_front : ∀ i : ι, z i - rSm • unitVec (v i) ∈ frontier C₀ := fun i ↦ by
      have hmem := (hzi_norm i).1
      have hn := (hzi_norm i).2
      have hn1 := norm_unitVec (hv i)
      refine ⟨hC₀_cl.closure_eq.symm ▸ hmem, fun hint ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
      have hp : z i - rSm • unitVec (v i) + (ε / 2) • unitVec (v i) ∈ C₀ := hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hε).le, hn1, mul_one]
        exact half_lt_self hε
      have hineq := hn.2 _ hp
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1] at hineq
      linarith
    have hex_w : ∀ k : κ, ∃ wk : E,
        wk ∈ deltaInterior (interpSlack β (δ k)) C₀ ∧
        ‖x k - wk‖ ≤ rSm - δ k + interpSlack β (δ k) := by
      intro k
      set sk : ℝ := interpSlack β (δ k)
      by_cases hxk : x k ∈ C₀
      · refine ⟨x k, ?_, ?_⟩
        · rw [mem_deltaInterior_iff]
          by_cases hδ_gt : rSm < δ k
          · have hsk : sk = δ k - rSm := by
              rw [show sk = max 0 (δ k - rSm) from interpSlack_def β (δ k)]
              exact max_eq_right (sub_pos.2 hδ_gt).le
            intro y hy
            rw [Metric.mem_closedBall, dist_eq_norm] at hy
            by_contra hy_not
            have hball_C : Metric.closedBall y rSm ⊆ C := fun q hq ↦ by
              refine (mem_deltaInterior_iff.1 (hxδ k)) ?_
              rw [Metric.mem_closedBall, dist_eq_norm] at hq ⊢
              calc ‖q - x k‖ = ‖(q - y) + (y - x k)‖ := by rw [sub_add_sub_cancel]
                _ ≤ ‖q - y‖ + ‖y - x k‖ := norm_add_le _ _
                _ ≤ rSm + sk := add_le_add hq hy
                _ = δ k := by rw [hsk]; ring
            set p : E := Optimization.metricProj C₀ y
            have hp : p ∈ C₀ := Optimization.metricProj_mem hC₀_ne hC₀_cl hC₀_cv y
            have hyp_ne : y - p ≠ 0 := fun h ↦ hy_not (sub_eq_zero.1 h ▸ hp)
            have hd_pos : 0 < ‖y - p‖ := norm_pos_iff.2 hyp_ne
            set ν : E := ‖y - p‖⁻¹ • (y - p)
            have hν1 : ‖ν‖ = 1 := by
              dsimp only [ν]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le),
                inv_mul_cancel₀ hd_pos.ne']
            have hq_C : y + rSm • ν ∈ C := hball_C <| by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hrSm_nn, hν1, mul_one]
            rcases Set.mem_add.1 (hC₀_eq.symm ▸ hq_C) with ⟨c, hc, u, hu, hcu⟩
            rw [mem_closedBall_zero_iff] at hu
            have hvi : ⟪ν, c - p⟫_ℝ ≤ 0 := by
              dsimp only [ν]
              rw [real_inner_smul_left]
              exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd_pos.le)
                (Optimization.inner_sub_metricProj_le_zero hC₀_ne hC₀_cl hC₀_cv y hc)
            have hcs : ⟪ν, u⟫_ℝ ≤ rSm := by
              calc ⟪ν, u⟫_ℝ ≤ ‖ν‖ * ‖u‖ := real_inner_le_norm ν u
                _ ≤ 1 * rSm := by rw [hν1]; exact mul_le_mul_of_nonneg_left hu zero_le_one
                _ = rSm := one_mul rSm
            have hident : ⟪ν, (c - p) + u⟫_ℝ = ‖y - p‖ + rSm := by
              have h1 : (c - p) + u = (y - p) + rSm • ν := by
                calc (c - p) + u = (c + u) - p := by abel
                  _ = (y + rSm • ν) - p := by rw [hcu]
                  _ = (y - p) + rSm • ν := by abel
              rw [h1, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1]
              have h2 : ⟪ν, y - p⟫_ℝ = ‖y - p‖ := by
                dsimp only [ν]
                rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
                field_simp [hd_pos.ne']
              rw [h2]; ring
            rw [inner_add_right] at hident
            linarith
          · push Not at hδ_gt
            have hsk : sk = 0 := by
              rw [show sk = max 0 (δ k - rSm) from interpSlack_def β (δ k)]
              exact max_eq_left (sub_nonpos.2 hδ_gt)
            intro y hy
            rw [hsk, Metric.mem_closedBall, dist_le_zero] at hy
            exact hy ▸ hxk
        · rw [sub_self, norm_zero, show sk = max 0 (δ k - rSm) from interpSlack_def β (δ k)]
          rcases le_total 0 (δ k - rSm) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
      · set wk : E := Optimization.metricProj C₀ (x k)
        have hwk : wk ∈ C₀ := Optimization.metricProj_mem hC₀_ne hC₀_cl hC₀_cv (x k)
        have hxw_ne : x k - wk ≠ 0 := fun h ↦ hxk (sub_eq_zero.1 h ▸ hwk)
        have hd_pos : 0 < ‖x k - wk‖ := norm_pos_iff.2 hxw_ne
        set ζ : E := ‖x k - wk‖⁻¹ • (x k - wk)
        have hζ1 : ‖ζ‖ = 1 := by
          dsimp only [ζ]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
        have hq_C : x k + δ k • ζ ∈ C := (mem_deltaInterior_iff.1 (hxδ k)) <| by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hδ k), hζ1, mul_one]
        rcases Set.mem_add.1 (hC₀_eq.symm ▸ hq_C) with ⟨c, hc, u, hu, hcu⟩
        rw [mem_closedBall_zero_iff] at hu
        have hvi : ⟪ζ, c - wk⟫_ℝ ≤ 0 := by
          dsimp only [ζ]
          rw [real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd_pos.le)
            (Optimization.inner_sub_metricProj_le_zero hC₀_ne hC₀_cl hC₀_cv (x k) hc)
        have hcs : ⟪ζ, u⟫_ℝ ≤ rSm := by
          calc ⟪ζ, u⟫_ℝ ≤ ‖ζ‖ * ‖u‖ := real_inner_le_norm ζ u
            _ ≤ 1 * rSm := by rw [hζ1]; exact mul_le_mul_of_nonneg_left hu zero_le_one
            _ = rSm := one_mul rSm
        have hident : ⟪ζ, (c - wk) + u⟫_ℝ = ‖x k - wk‖ + δ k := by
          have h1 : (c - wk) + u = (x k - wk) + δ k • ζ := by
            calc (c - wk) + u = (c + u) - wk := by abel
              _ = (x k + δ k • ζ) - wk := by rw [hcu]
              _ = (x k - wk) + δ k • ζ := by abel
          rw [h1, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hζ1]
          have h2 : ⟪ζ, x k - wk⟫_ℝ = ‖x k - wk‖ := by
            dsimp only [ζ]
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
            field_simp [hd_pos.ne']
          rw [h2]; ring
        rw [inner_add_right] at hident
        have hdist_le : ‖x k - wk‖ + δ k ≤ rSm := by linarith
        have hsk : sk = 0 := by
          rw [show sk = max 0 (δ k - rSm) from interpSlack_def β (δ k)]
          exact max_eq_left (by linarith)
        refine ⟨wk, ?_, by rw [hsk]; linarith⟩
        rw [mem_deltaInterior_iff, hsk]
        intro y hy
        rw [Metric.mem_closedBall, dist_le_zero] at hy
        exact hy ▸ hwk
    choose w hw_int hw_dist using hex_w
    refine ⟨w, ?_⟩
    rw [interpConditionsWith_def]
    dsimp only
    refine ⟨?_, ?_, hw_dist, ?_⟩
    · intro i j
      by_cases hγt : γ = ⊤
      · have hγt' : effGamma α β = ⊤ := hγt
        simp only [hγt', ↓reduceIte]
        rw [hγt, isStronglyConvexSet_top_iff] at hC₀_sc
        exact hC₀_sc.2.2.2 (hzi_norm i).1 (hzi_norm j).1
      · have hγt' : effGamma α β ≠ ⊤ := hγt
        simp only [hγt', ↓reduceIte]
        by_cases hγ0 : γ = 0
        · have hγ0' : effGamma α β = 0 := hγ0
          simp only [hγ0', ENNReal.toReal_zero, zero_div, zero_mul, add_zero]
          exact (hzi_norm i).2.2 (z j - rSm • unitVec (v j)) (hzi_norm j).1
        · have hγpos : 0 < γ.toReal := ENNReal.toReal_pos hγ0 hγt
          rw [isStronglyConvexSet_iff_of_pos_ne_top hγ0 hγt] at hC₀_sc
          have hmem := hC₀_sc.2.2.2 (z i - rSm • unitVec (v i)) (hzi_front i)
            (unitVec (v i)) (hzi_norm i).2 (norm_unitVec (hv i)) (hzi_norm j).1
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
          exact (norm_sub_smul_le_iff_quad hγpos (norm_unitVec (hv i))).1 hmem
    · intro i k
      set sk : ℝ := interpSlack β (δ k)
      have hsk_nn : 0 ≤ sk := by
        rw [show sk = max 0 (δ k - rSm) from interpSlack_def β (δ k)]; exact le_max_left 0 _
      by_cases hγt : γ = ⊤
      · have hγt' : effGamma α β = ⊤ := hγt
        simp only [hγt', ↓reduceIte]
        rw [hγt, isStronglyConvexSet_top_iff] at hC₀_sc
        have hwk_mem : w k ∈ C₀ := deltaInterior_subset hsk_nn C₀ (hw_int k)
        have hwk_eq : w k = z i - rSm • unitVec (v i) :=
          hC₀_sc.2.2.2 hwk_mem (hzi_norm i).1
        have hsk0 : sk = 0 := by
          obtain ⟨u, hu⟩ := exists_ne (0 : E)
          have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
          have hmem : w k + (sk * ‖u‖⁻¹) • u ∈ C₀ := (mem_deltaInterior_iff.1 (hw_int k)) <| by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (mul_nonneg hsk_nn (inv_nonneg.2 hun.le)), mul_assoc,
              inv_mul_cancel₀ hun.ne', mul_one]
          have hEq := hC₀_sc.2.2.2 hmem hwk_mem
          have h0 : (sk * ‖u‖⁻¹) • u = 0 := by simpa using hEq
          rcases smul_eq_zero.1 h0 with h | h
          · rcases mul_eq_zero.1 h with h1 | h2
            · exact h1
            · exact absurd h2 (inv_ne_zero hun.ne')
          · exact absurd h hu
        exact ⟨hsk0, hwk_eq⟩
      · have hγt' : effGamma α β ≠ ⊤ := hγt
        simp only [hγt', ↓reduceIte]
        by_cases hγ0 : γ = 0
        · have hγ0' : effGamma α β = 0 := hγ0
          refine ⟨Or.inl hγ0', ?_⟩
          simp only [hγ0', ENNReal.toReal_zero, zero_div, zero_mul, add_zero]
          have hmem : w k + sk • unitVec (v i) ∈ C₀ := (mem_deltaInterior_iff.1 (hw_int k)) <| by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hsk_nn, norm_unitVec (hv i), mul_one]
          exact (hzi_norm i).2.2 _ hmem
        · have hγpos : 0 < γ.toReal := ENNReal.toReal_pos hγ0 hγt
          rw [isStronglyConvexSet_iff_of_pos_ne_top hγ0 hγt] at hC₀_sc
          have hball_sub : Metric.closedBall (w k) sk ⊆
              Metric.closedBall (z i - rSm • unitVec (v i) - γ.toReal⁻¹ • unitVec (v i))
                γ.toReal⁻¹ :=
            (mem_deltaInterior_iff.1 (hw_int k)).trans
              (hC₀_sc.2.2.2 (z i - rSm • unitVec (v i)) (hzi_front i)
                (unitVec (v i)) (hzi_norm i).2 (norm_unitVec (hv i)))
          obtain ⟨hsk_le, hdist_le⟩ := closedBall_subset_closedBall_center_dist hsk_nn hball_sub
          refine ⟨Or.inr (by rwa [ENNReal.toReal_inv]), ?_⟩
          exact (norm_sub_smul_le_sub_iff_quad hγpos hsk_le (norm_unitVec (hv i))).1 hdist_le
    · rcases hC_diam with rfl | ⟨hC_bdd, hC_diam_le⟩
      · exact Or.inl rfl
      · right
        have hC₀_bdd : Bornology.IsBounded C₀ :=
          hC_bdd.subset fun p hp ↦
            hC₀_eq ▸ ⟨p, hp, 0, Metric.mem_closedBall_self hrSm_nn, add_zero p⟩
        have hdiam_C : Metric.diam C = Metric.diam C₀ + 2 * rSm := by
          rw [← hC₀_eq]; exact diam_add_closedBall_zero hC₀_ne hC₀_bdd hrSm_nn
        have hdiam_C₀ : Metric.diam C₀ ≤ D.toReal - 2 * rSm := by linarith
        refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun k l ↦ ?_⟩
        · rw [one_mul]
          have hd := Metric.dist_le_diam_of_mem hC₀_bdd (hzi_norm i).1 (hzi_norm j).1
          rw [dist_eq_norm] at hd
          exact hd.trans hdiam_C₀
        · rw [one_mul]
          set p : E := z i - rSm • unitVec (v i)
          set sk : ℝ := interpSlack β (δ k)
          have hsk_nn : 0 ≤ sk := by
            rw [show sk = max 0 (δ k - rSm) from interpSlack_def β (δ k)]; exact le_max_left 0 _
          by_cases hpw : p = w k
          · rw [hpw, sub_self, norm_zero]
            obtain ⟨u, hu⟩ := exists_ne (0 : E)
            have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
            have h1 : w k + (sk * ‖u‖⁻¹) • u ∈ C₀ := (mem_deltaInterior_iff.1 (hw_int k)) <| by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (mul_nonneg hsk_nn (inv_nonneg.2 hun.le)), mul_assoc,
                inv_mul_cancel₀ hun.ne', mul_one]
            have h2 := Metric.dist_le_diam_of_mem hC₀_bdd h1
              (deltaInterior_subset hsk_nn C₀ (hw_int k))
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (mul_nonneg hsk_nn (inv_nonneg.2 hun.le)), mul_assoc,
              inv_mul_cancel₀ hun.ne', mul_one] at h2
            linarith
          · have hpos : 0 < ‖w k - p‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hpw))
            set u : E := ‖w k - p‖⁻¹ • (w k - p)
            have hu1 : ‖u‖ = 1 := by
              dsimp only [u]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
            have hmem : w k + sk • u ∈ C₀ := (mem_deltaInterior_iff.1 (hw_int k)) <| by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hsk_nn, hu1, mul_one]
            have hd := Metric.dist_le_diam_of_mem hC₀_bdd hmem (hzi_norm i).1
            rw [dist_eq_norm] at hd
            have hnorm : ‖w k + sk • u - p‖ = ‖w k - p‖ + sk := by
              have h1 : w k + sk • u - p = (1 + sk * ‖w k - p‖⁻¹) • (w k - p) := by
                dsimp only [u]; module
              rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, mul_assoc,
                inv_mul_cancel₀ hpos.ne', mul_one]
            rw [hnorm, norm_sub_rev] at hd
            linarith
        · rw [one_mul]
          set sk : ℝ := interpSlack β (δ k)
          set sl : ℝ := interpSlack β (δ l)
          have hsk_nn : 0 ≤ sk := by
            rw [show sk = max 0 (δ k - rSm) from interpSlack_def β (δ k)]; exact le_max_left 0 _
          have hsl_nn : 0 ≤ sl := by
            rw [show sl = max 0 (δ l - rSm) from interpSlack_def β (δ l)]; exact le_max_left 0 _
          by_cases hkl : w k = w l
          · rw [hkl, sub_self, norm_zero]
            obtain ⟨u, hu⟩ := exists_ne (0 : E)
            have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
            set e : E := ‖u‖⁻¹ • u
            have he1 : ‖e‖ = 1 := by
              dsimp only [e]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hun.le), inv_mul_cancel₀ hun.ne']
            have h1 : w k + sk • e ∈ C₀ := (mem_deltaInterior_iff.1 (hw_int k)) <| by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hsk_nn, he1, mul_one]
            have h2 : w l + (-sl) • e ∈ C₀ := (mem_deltaInterior_iff.1 (hw_int l)) <| by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_neg, abs_of_nonneg hsl_nn, he1, mul_one]
            have hd := Metric.dist_le_diam_of_mem hC₀_bdd h1 h2
            rw [dist_eq_norm, hkl,
              show (w l + sk • e) - (w l + (-sl) • e) = (sk + sl) • e by module,
              norm_smul, Real.norm_of_nonneg (add_nonneg hsk_nn hsl_nn), he1, mul_one] at hd
            linarith
          · have hpos : 0 < ‖w k - w l‖ := norm_pos_iff.2 (sub_ne_zero.2 hkl)
            set e : E := ‖w k - w l‖⁻¹ • (w k - w l)
            have he1 : ‖e‖ = 1 := by
              dsimp only [e]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
            have h1 : w k + sk • e ∈ C₀ := (mem_deltaInterior_iff.1 (hw_int k)) <| by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hsk_nn, he1, mul_one]
            have h2 : w l + (-sl) • e ∈ C₀ := (mem_deltaInterior_iff.1 (hw_int l)) <| by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_neg, abs_of_nonneg hsl_nn, he1, mul_one]
            have hd := Metric.dist_le_diam_of_mem hC₀_bdd h1 h2
            rw [dist_eq_norm] at hd
            have hnorm : ‖(w k + sk • e) - (w l + (-sl) • e)‖ = ‖w k - w l‖ + sk + sl := by
              have h3 : (w k + sk • e) - (w l + (-sl) • e) =
                  (1 + (sk + sl) * ‖w k - w l‖⁻¹) • (w k - w l) := by dsimp only [e]; module
              rw [h3, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, mul_assoc,
                inv_mul_cancel₀ hpos.ne', mul_one]; ring
            rw [hnorm] at hd
            linarith

end Necessity

end Papers.arxiv_2410_14811
