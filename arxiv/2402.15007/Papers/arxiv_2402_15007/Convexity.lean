module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, "Explicit bounds for a
   Gaussian decomposition Lemma of Sellke", arXiv:2402.15007, https://arxiv.org/abs/2402.15007.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2402_15007.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convexity Estimates for the Radial Cutoff Distance Function (`arXiv:2402.15007`)

Convexity of the distance function `x ↦ Metric.infDist x K` to a nonempty convex set `K`,
second-derivative and convexity-defect estimates for the radial cutoff `w ↦ σ (√(a^2 + w^2))`,
and convexity of `x ↦ σ (Metric.infDist x K) + (n^2 - 1) / (2 * n^2) * ‖x‖^2` on
`EuclideanSpace ℝ (Fin d)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_15007.convexOn_infDist`: convexity of `x ↦ Metric.infDist x K` for a
  nonempty convex set `K`.
- `Papers.arxiv_2402_15007.radial_cutoff_second_deriv_bound`: `C^2` regularity and second
  derivative bound `|d^2/dw^2 σ(√(a^2 + w^2))| ≤ 2 / C` for `a > 0`.
- `Papers.arxiv_2402_15007.radial_cutoff_convexity_defect`: one-dimensional convexity defect
  bound for `w ↦ σ(√(a^2 + w^2))` for `a ≥ 0`.
- `Papers.arxiv_2402_15007.convexOn_sigma_infDist_add_sq`: convexity of
  `x ↦ σ (Metric.infDist x K) + (n^2 - 1) / (2 * n^2) * ‖x‖^2` on `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

- Convexity of `dist(·, K)` and quadratic compensation for `σ(dist(·, K))`:
  `main.tex` (L125–L165).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15007

open Filter Set Topology
open scoped Interval Nat

/-! ### Convexity of the distance to a convex set -/

/-- The distance `x ↦ Metric.infDist x K` to a nonempty convex set `K` in a real normed space is
convex on `Set.univ`. -/
lemma convexOn_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) :
    ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist x K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h_uv : ∀ u ∈ K, ∀ v ∈ K,
      Metric.infDist (a • x + b • y) K ≤ a * dist x u + b * dist y v := by
    intro u hu v hv
    have huv_mem : a • u + b • v ∈ K := hK_conv hu hv ha hb hab
    calc
      Metric.infDist (a • x + b • y) K
        ≤ dist (a • x + b • y) (a • u + b • v) := Metric.infDist_le_dist_of_mem huv_mem
      _ = ‖a • (x - u) + b • (y - v)‖ := by
        rw [dist_eq_norm, smul_sub, smul_sub]
        congr 1
        abel
      _ ≤ ‖a • (x - u)‖ + ‖b • (y - v)‖ := norm_add_le _ _
      _ = a * dist x u + b * dist y v := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          dist_eq_norm, dist_eq_norm]
  have h_v : ∀ v ∈ K,
      Metric.infDist (a • x + b • y) K ≤ a * Metric.infDist x K + b * dist y v := by
    intro v hv
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases hK_ne with ⟨u₀, hu₀⟩
      simpa using h_uv u₀ hu₀ v hv
    · have hle : (Metric.infDist (a • x + b • y) K - b * dist y v) / a ≤ Metric.infDist x K := by
        refine (Metric.le_infDist hK_ne).2 fun u hu ↦ ?_
        rw [div_le_iff₀ ha_pos]
        linarith [h_uv u hu v hv]
      rw [div_le_iff₀ ha_pos] at hle
      linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rcases hK_ne with ⟨v₀, hv₀⟩
    simpa using h_v v₀ hv₀
  · have hle :
        (Metric.infDist (a • x + b • y) K - a * Metric.infDist x K) / b ≤ Metric.infDist y K := by
      refine (Metric.le_infDist hK_ne).2 fun v hv ↦ ?_
      rw [div_le_iff₀ hb_pos]
      linarith [h_v v hv]
    rw [div_le_iff₀ hb_pos] at hle
    simpa [smul_eq_mul] using by linarith

/-! ### Second-derivative and convexity-defect estimates for the radial cutoff -/

private lemma hasDerivAt_radial_sqrt {a : ℝ} (ha : 0 < a) (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 + t ^ 2))
      (w / Real.sqrt (a ^ 2 + w ^ 2)) w := by
  have hpos : 0 < a ^ 2 + w ^ 2 := by positivity
  have hpoly : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) (2 * w) w := by
    simpa using ((hasDerivAt_pow 2 w).const_add (a ^ 2))
  convert hpoly.sqrt hpos.ne' using 1
  field_simp

private lemma deriv_radial_cutoff {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    {a : ℝ} (ha : 0 < a) (w : ℝ) :
    deriv (fun t : ℝ ↦ σ (Real.sqrt (a ^ 2 + t ^ 2))) w =
      (w / Real.sqrt (a ^ 2 + w ^ 2)) * deriv σ (Real.sqrt (a ^ 2 + w ^ 2)) := by
  have hσ_diff : DifferentiableAt ℝ σ (Real.sqrt (a ^ 2 + w ^ 2)) :=
    (hσ.contDiff.differentiable (by decide)).differentiableAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ σ (Real.sqrt (a ^ 2 + t ^ 2)))
      (deriv σ (Real.sqrt (a ^ 2 + w ^ 2)) * (w / Real.sqrt (a ^ 2 + w ^ 2))) w :=
    hσ_diff.hasDerivAt.comp w (hasDerivAt_radial_sqrt ha w)
  rw [hcomp.deriv, mul_comm]

private lemma iteratedDeriv_two_radial_cutoff {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    {a : ℝ} (ha : 0 < a) (w : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ σ (Real.sqrt (a ^ 2 + t ^ 2))) w =
      (w ^ 2 / (a ^ 2 + w ^ 2)) * iteratedDeriv 2 σ (Real.sqrt (a ^ 2 + w ^ 2)) +
        (a ^ 2 / (Real.sqrt (a ^ 2 + w ^ 2)) ^ 3) * deriv σ (Real.sqrt (a ^ 2 + w ^ 2)) := by
  set r : ℝ → ℝ := fun t ↦ Real.sqrt (a ^ 2 + t ^ 2)
  have hr_pos : 0 < r w := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r w ^ 2 = a ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hr_deriv : HasDerivAt r (w / r w) w := hasDerivAt_radial_sqrt ha w
  have hquot : HasDerivAt (fun t : ℝ ↦ t / r t) (a ^ 2 / r w ^ 3) w := by
    convert (hasDerivAt_id w).div hr_deriv hr_pos.ne' using 1
    · rfl
    · have hnum : 1 * r w - w * (w / r w) = a ^ 2 / r w := by
        field_simp [hr_pos.ne']
        linarith [hr_sq]
      simp only [id_eq]
      rw [hnum]
      ring
  have hσ2 : ContDiff ℝ (1 + 1) σ := by
    simpa only [one_add_one_eq_two] using hσ.contDiff
  have hdσ_cd : ContDiff ℝ 1 (deriv σ) :=
    (contDiff_succ_iff_deriv.1 hσ2).2.2
  have hdσ_diff : DifferentiableAt ℝ (deriv σ) (r w) :=
    (hdσ_cd.differentiable (by decide)).differentiableAt
  have hcomp2 : HasDerivAt (fun t : ℝ ↦ deriv σ (r t))
      (iteratedDeriv 2 σ (r w) * (w / r w)) w := by
    have h2 : deriv (deriv σ) (r w) = iteratedDeriv 2 σ (r w) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h2]
    exact hdσ_diff.hasDerivAt.comp w hr_deriv
  have hprod : HasDerivAt (fun t : ℝ ↦ (t / r t) * deriv σ (r t))
      ((a ^ 2 / r w ^ 3) * deriv σ (r w) +
        (w / r w) * (iteratedDeriv 2 σ (r w) * (w / r w))) w :=
    hquot.mul hcomp2
  have heq : deriv (fun t : ℝ ↦ σ (r t)) = fun t : ℝ ↦ (t / r t) * deriv σ (r t) :=
    funext (deriv_radial_cutoff hσ ha)
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq, hprod.deriv]
  have hterm1 : (w / r w) * (iteratedDeriv 2 σ (r w) * (w / r w)) =
      (w ^ 2 / (a ^ 2 + w ^ 2)) * iteratedDeriv 2 σ (r w) := by
    calc
      (w / r w) * (iteratedDeriv 2 σ (r w) * (w / r w))
        = ((w / r w) * (w / r w)) * iteratedDeriv 2 σ (r w) := by ring
      _ = (w ^ 2 / (a ^ 2 + w ^ 2)) * iteratedDeriv 2 σ (r w) := by
        rw [div_mul_div_comm, ← sq, ← sq, hr_sq]
  rw [hterm1, add_comm]

private lemma deriv_cutoff_eq_zero_of_le_one {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    {x : ℝ} (hx : x ≤ 1) : deriv σ x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · have hev : σ =ᶠ[𝓝 x] fun _ : ℝ ↦ R ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact hσ.eq_sq_of_le_one ht.le
    rw [hev.deriv_eq, deriv_const]
  · have h0 : |deriv σ 1| ≤ 0 := by simpa using hσ.abs_deriv_le le_rfl
    exact abs_nonpos_iff.1 h0

/-- For `a > 0`, the radial cutoff `w ↦ σ (√(a^2 + w^2))` is `C^2` on `ℝ` with second derivative
bounded in magnitude by `2 / C`. -/
lemma radial_cutoff_second_deriv_bound {R C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : IsSmoothCutoff R C σ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 2 (fun w : ℝ ↦ σ (Real.sqrt (a ^ 2 + w ^ 2))) ∧
      ∀ w : ℝ, |iteratedDeriv 2 (fun t : ℝ ↦ σ (Real.sqrt (a ^ 2 + t ^ 2))) w| ≤ 2 / C := by
  refine ⟨?_, fun w ↦ ?_⟩
  · have hr_cd : ContDiff ℝ 2 (fun w : ℝ ↦ Real.sqrt (a ^ 2 + w ^ 2)) := by
      refine ContDiff.sqrt ?_ fun w ↦ by positivity
      exact contDiff_const.add (contDiff_id.pow 2)
    exact hσ.contDiff.comp hr_cd
  · set r : ℝ := Real.sqrt (a ^ 2 + w ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr_sq : r ^ 2 = a ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
    rw [iteratedDeriv_two_radial_cutoff hσ ha w]
    have hterm1 : |(w ^ 2 / (a ^ 2 + w ^ 2)) * iteratedDeriv 2 σ r| ≤ 1 / C := by
      have hw_nonneg : 0 ≤ w ^ 2 / (a ^ 2 + w ^ 2) := by positivity
      have hw_le_one : w ^ 2 / (a ^ 2 + w ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [sq_nonneg a]
      rw [abs_mul, abs_of_nonneg hw_nonneg]
      calc
        (w ^ 2 / (a ^ 2 + w ^ 2)) * |iteratedDeriv 2 σ r|
          ≤ 1 * (1 / C) := mul_le_mul hw_le_one (hσ.abs_iteratedDeriv_two_le hr_pos.le)
              (abs_nonneg _) zero_le_one
        _ = 1 / C := one_mul _
    have hterm2 : |(a ^ 2 / r ^ 3) * deriv σ r| ≤ 1 / C := by
      have ha_nonneg : 0 ≤ a ^ 2 / r ^ 3 := by positivity
      rw [abs_mul, abs_of_nonneg ha_nonneg]
      rcases le_total r 1 with hr_le | hr_ge
      · rw [deriv_cutoff_eq_zero_of_le_one hσ hr_le, abs_zero, mul_zero]
        positivity
      · have hd_le : |deriv σ r| ≤ r / C := by
          have h1 := hσ.abs_deriv_le hr_ge
          have h2 : (r - 1) / C ≤ r / C := div_le_div_of_nonneg_right (by linarith) hC.le
          exact h1.trans h2
        have ha_le : a ^ 2 / r ^ 2 ≤ 1 := by
          rw [hr_sq, div_le_one (by positivity)]
          linarith [sq_nonneg w]
        calc
          (a ^ 2 / r ^ 3) * |deriv σ r|
            ≤ (a ^ 2 / r ^ 3) * (r / C) := mul_le_mul_of_nonneg_left hd_le ha_nonneg
          _ = (a ^ 2 / r ^ 2) * (1 / C) := by
            field_simp [hr_pos.ne', hC.ne']
          _ ≤ 1 * (1 / C) := mul_le_mul_of_nonneg_right ha_le (by positivity)
          _ = 1 / C := one_mul _
    calc
      |(w ^ 2 / (a ^ 2 + w ^ 2)) * iteratedDeriv 2 σ r + (a ^ 2 / r ^ 3) * deriv σ r|
        ≤ |(w ^ 2 / (a ^ 2 + w ^ 2)) * iteratedDeriv 2 σ r| +
            |(a ^ 2 / r ^ 3) * deriv σ r| := abs_add_le _ _
      _ ≤ 1 / C + 1 / C := add_le_add hterm1 hterm2
      _ = 2 / C := by ring

private lemma taylor_order_one_lagrange {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {w₀ w : ℝ}
    (hw : w₀ ≠ w) :
    ∃ ξ ∈ uIoo w₀ w,
      g w = g w₀ + (w - w₀) * deriv g w₀ + iteratedDeriv 2 g ξ * (w - w₀) ^ 2 / 2 := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hw hg.contDiffOn
  refine ⟨ξ, hξ_mem, ?_⟩
  have hu : UniqueDiffWithinAt ℝ (uIcc w₀ w) w₀ :=
    (uniqueDiffOn_uIcc hw).uniqueDiffWithinAt left_mem_uIcc
  have hg_diff : DifferentiableAt ℝ g w₀ :=
    (hg.differentiable (by decide)).differentiableAt
  have h1 : iteratedDerivWithin 1 g (uIcc w₀ w) w₀ = deriv g w₀ := by
    rw [iteratedDerivWithin_one, hg_diff.derivWithin hu]
  have ht : taylorWithinEval g 1 (uIcc w₀ w) w₀ w = g w₀ + (w - w₀) * deriv g w₀ := by
    simp [taylorWithinEval_succ, taylor_within_zero_eval, h1, mul_comm]
  rw [ht] at hξ_eq
  norm_num [Nat.factorial] at hξ_eq
  linarith

private lemma radial_cutoff_convexity_defect_pos {R C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : IsSmoothCutoff R C σ) {a p w_x w_z : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1) :
    -(4 * p * (1 - p) * (w_x - w_z) ^ 2 / C) ≤
      p * σ (Real.sqrt (a ^ 2 + w_x ^ 2)) + (1 - p) * σ (Real.sqrt (a ^ 2 + w_z ^ 2)) -
        σ (Real.sqrt (a ^ 2 + (p * w_x + (1 - p) * w_z) ^ 2)) := by
  set g : ℝ → ℝ := fun w ↦ σ (Real.sqrt (a ^ 2 + w ^ 2))
  obtain ⟨hg_cd, hg_d2⟩ := radial_cutoff_second_deriv_bound hC hσ ha
  set w₀ : ℝ := p * w_x + (1 - p) * w_z
  by_cases hxz : w_x = w_z
  · subst hxz
    dsimp [g, w₀]
    ring_nf
    exact le_rfl
  · have hdx : w_x - w₀ = (1 - p) * (w_x - w_z) := by
      dsimp [w₀]
      ring
    have hdz : w_z - w₀ = -p * (w_x - w_z) := by
      dsimp [w₀]
      ring
    have hw₀_x : w₀ ≠ w_x := by
      intro h
      have h0 : w_x - w₀ = 0 := sub_eq_zero.2 h.symm
      rw [hdx] at h0
      rcases mul_eq_zero.1 h0 with h1 | h2
      · linarith
      · exact hxz (sub_eq_zero.1 h2)
    have hw₀_z : w₀ ≠ w_z := by
      intro h
      have h0 : w_z - w₀ = 0 := sub_eq_zero.2 h.symm
      rw [hdz] at h0
      rcases mul_eq_zero.1 h0 with h1 | h2
      · linarith
      · exact hxz (sub_eq_zero.1 h2)
    obtain ⟨ξ₁, _, hξ₁⟩ := taylor_order_one_lagrange hg_cd hw₀_x
    obtain ⟨ξ₂, _, hξ₂⟩ := taylor_order_one_lagrange hg_cd hw₀_z
    have hrem₁ : -(1 / C * (w_x - w₀) ^ 2) ≤ iteratedDeriv 2 g ξ₁ * (w_x - w₀) ^ 2 / 2 := by
      have hb := (abs_le.1 (hg_d2 ξ₁)).1
      have hsq : 0 ≤ (w_x - w₀) ^ 2 / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hb hsq
      linarith [show -(2 / C) * ((w_x - w₀) ^ 2 / 2) = -(1 / C * (w_x - w₀) ^ 2) by ring]
    have hrem₂ : -(1 / C * (w_z - w₀) ^ 2) ≤ iteratedDeriv 2 g ξ₂ * (w_z - w₀) ^ 2 / 2 := by
      have hb := (abs_le.1 (hg_d2 ξ₂)).1
      have hsq : 0 ≤ (w_z - w₀) ^ 2 / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hb hsq
      linarith [show -(2 / C) * ((w_z - w₀) ^ 2 / 2) = -(1 / C * (w_z - w₀) ^ 2) by ring]
    have hp_rem₁ := mul_le_mul_of_nonneg_left hrem₁ hp0.le
    have hp_rem₂ := mul_le_mul_of_nonneg_left hrem₂ (sub_pos.2 hp1).le
    have hcomb : p * g w_x + (1 - p) * g w_z - g w₀ =
        p * (iteratedDeriv 2 g ξ₁ * (w_x - w₀) ^ 2 / 2) +
          (1 - p) * (iteratedDeriv 2 g ξ₂ * (w_z - w₀) ^ 2 / 2) := by
      have hξ₁' : g w_x = g w₀ + (w_x - w₀) * deriv g w₀ +
          iteratedDeriv 2 g ξ₁ * (w_x - w₀) ^ 2 / 2 := hξ₁
      have hξ₂' : g w_z = g w₀ + (w_z - w₀) * deriv g w₀ +
          iteratedDeriv 2 g ξ₂ * (w_z - w₀) ^ 2 / 2 := hξ₂
      rw [hξ₁', hξ₂']
      have hcancel : p * (w_x - w₀) + (1 - p) * (w_z - w₀) = 0 := by
        rw [hdx, hdz]
        ring
      linear_combination deriv g w₀ * hcancel
    have halg : p * -(1 / C * (w_x - w₀) ^ 2) + (1 - p) * -(1 / C * (w_z - w₀) ^ 2) =
        -(p * (1 - p) * (w_x - w_z) ^ 2 / C) := by
      rw [hdx, hdz]
      ring
    have hnonneg : 0 ≤ p * (1 - p) * (w_x - w_z) ^ 2 / C := by
      have : 0 < 1 - p := sub_pos.2 hp1
      positivity
    have h4 : 4 * p * (1 - p) * (w_x - w_z) ^ 2 / C =
        4 * (p * (1 - p) * (w_x - w_z) ^ 2 / C) := by ring
    change -(4 * p * (1 - p) * (w_x - w_z) ^ 2 / C) ≤ p * g w_x + (1 - p) * g w_z - g w₀
    linarith

/-- One-dimensional convexity defect estimate for `w ↦ σ (√(a^2 + w^2))` for all `a ≥ 0`. -/
lemma radial_cutoff_convexity_defect {R C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : IsSmoothCutoff R C σ) {a p w_x w_z : ℝ} (ha : 0 ≤ a) (hp0 : 0 < p) (hp1 : p < 1) :
    -(4 * p * (1 - p) * (w_x - w_z) ^ 2 / C) ≤
      p * σ (Real.sqrt (a ^ 2 + w_x ^ 2)) + (1 - p) * σ (Real.sqrt (a ^ 2 + w_z ^ 2)) -
        σ (Real.sqrt (a ^ 2 + (p * w_x + (1 - p) * w_z) ^ 2)) := by
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · exact radial_cutoff_convexity_defect_pos hC hσ ha_pos hp0 hp1
  · let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ Nat.one_div_pos_of_nat
    have hseq_tendsto : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let F : ℝ → ℝ := fun t ↦
      p * σ (Real.sqrt (t ^ 2 + w_x ^ 2)) + (1 - p) * σ (Real.sqrt (t ^ 2 + w_z ^ 2)) -
        σ (Real.sqrt (t ^ 2 + (p * w_x + (1 - p) * w_z) ^ 2))
    have hF_cont : Continuous F := by
      have hσ_cont : Continuous σ := hσ.contDiff.continuous
      fun_prop
    have hF_tendsto : Tendsto (fun k ↦ F (seq k)) atTop (𝓝 (F 0)) :=
      (hF_cont.tendsto 0).comp hseq_tendsto
    exact ge_of_tendsto' hF_tendsto fun k ↦
      radial_cutoff_convexity_defect_pos hC hσ (hseq_pos k) hp0 hp1

/-! ### Convexity of `σ(dist(x, K)) + (n^2 - 1)/(2n^2) ‖x‖^2` -/

private lemma norm_sub_eq_sqrt_pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o v q dir : E} (horth : inner ℝ (v - o) dir = 0) {s : ℝ} (hq : q - o = s • dir) :
    ‖q - v‖ = Real.sqrt (‖o - v‖ ^ 2 + (s * ‖dir‖) ^ 2) := by
  have hdecomp : q - v = (q - o) + (o - v) := by abel
  have hinner : inner ℝ (q - o) (o - v) = 0 := by
    have hov : o - v = -(v - o) := by abel
    rw [hq, hov, inner_smul_left, inner_neg_right, real_inner_comm]
    simp [horth]
  have hsq : ‖q - v‖ ^ 2 = ‖o - v‖ ^ 2 + (s * ‖dir‖) ^ 2 := by
    rw [hdecomp, norm_add_sq_real, hinner, hq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (q - v)), hsq]

private lemma convex_combo_norm_sq_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x z : E) (p : ℝ) :
    p * ‖x‖ ^ 2 + (1 - p) * ‖z‖ ^ 2 - ‖p • x + (1 - p) • z‖ ^ 2 =
      p * (1 - p) * ‖z - x‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, inner_smul_left, inner_smul_right, real_inner_comm z x]
  simp only [conj_trivial, mul_pow, sq_abs]
  ring

/-- For any nonempty closed convex set `K ⊆ EuclideanSpace ℝ (Fin d)` and `n > 1`, the function
`x ↦ σ (Metric.infDist x K) + (n^2 - 1) / (2 * n^2) * ‖x‖^2` is convex on `Set.univ`. -/
lemma convexOn_sigma_infDist_add_sq {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {R n : ℝ} (hn : 1 < n) {σ : ℝ → ℝ}
    (hσ : IsSmoothCutoff R (8 * n ^ 2 / (n ^ 2 - 1)) σ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦
      σ (Metric.infDist x K) + (n ^ 2 - 1) / (2 * n ^ 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ p q hp hq hpq ↦ ?_⟩
  have hq_eq : q = 1 - p := by linarith
  subst hq_eq
  set y : EuclideanSpace ℝ (Fin d) := p • x + (1 - p) • z
  rcases eq_or_lt_of_le hp with rfl | hp0
  · simp [y]
  rcases eq_or_lt_of_le (sub_nonneg.2 (by linarith : p ≤ 1)) with h1p | h1p_pos
  · have hp_one : p = 1 := by linarith
    subst hp_one
    simp [y]
  have hp1 : p < 1 := by linarith
  by_cases hxz : x = z
  · subst hxz
    have hy : y = x := by
      dsimp [y]
      rw [← add_smul]
      ring_nf
      simp
    simp [hy]
    ring_nf
    exact le_rfl
  · have hzx_ne : z - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxz)
    have hzx_norm_pos : 0 < ‖z - x‖ := norm_pos_iff.2 hzx_ne
    have hzx_sq_ne : ‖z - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hzx_norm_pos.ne'
    obtain ⟨v, hvK, hvy⟩ :=
      exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv y
    have hdist_y : Metric.infDist y K = ‖y - v‖ := by
      rw [Metric.infDist_eq_iInf]
      simp_rw [dist_eq_norm]
      exact hvy.symm
    have hdist_x : Metric.infDist x K ≤ ‖x - v‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hvK
    have hdist_z : Metric.infDist z K ≤ ‖z - v‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z) hvK
    have hσ_x : σ ‖x - v‖ ≤ σ (Metric.infDist x K) :=
      hσ.antitoneOn Metric.infDist_nonneg (norm_nonneg _) hdist_x
    have hσ_z : σ ‖z - v‖ ≤ σ (Metric.infDist z K) :=
      hσ.antitoneOn Metric.infDist_nonneg (norm_nonneg _) hdist_z
    set p' : ℝ := 1 - inner ℝ (v - x) (z - x) / ‖z - x‖ ^ 2
    set o : EuclideanSpace ℝ (Fin d) := p' • x + (1 - p') • z
    set w_x : ℝ := -(1 - p') * ‖z - x‖
    set w_z : ℝ := p' * ‖z - x‖
    set a : ℝ := ‖o - v‖
    have hxo : x - o = -(1 - p') • (z - x) := by
      dsimp [o]
      module
    have hzo : z - o = p' • (z - x) := by
      dsimp [o]
      module
    have hyo : y - o = (p * -(1 - p') + (1 - p) * p') • (z - x) := by
      dsimp [y, o]
      module
    have horth : inner ℝ (v - o) (z - x) = 0 := by
      have hvo : v - o = (v - x) - (1 - p') • (z - x) := by
        dsimp [o]
        module
      rw [hvo, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have h1p' : 1 - p' = inner ℝ (v - x) (z - x) / ‖z - x‖ ^ 2 := by
        dsimp [p']
        ring
      rw [h1p', div_mul_cancel₀ _ hzx_sq_ne, sub_self]
    have hnorm_x : ‖x - v‖ = Real.sqrt (a ^ 2 + w_x ^ 2) :=
      norm_sub_eq_sqrt_pythagoras horth hxo
    have hnorm_z : ‖z - v‖ = Real.sqrt (a ^ 2 + w_z ^ 2) :=
      norm_sub_eq_sqrt_pythagoras horth hzo
    have hnorm_y : ‖y - v‖ = Real.sqrt (a ^ 2 + (p * w_x + (1 - p) * w_z) ^ 2) := by
      have hw_comb : p * w_x + (1 - p) * w_z =
          (p * -(1 - p') + (1 - p) * p') * ‖z - x‖ := by
        dsimp [w_x, w_z]
        ring
      rw [hw_comb]
      exact norm_sub_eq_sqrt_pythagoras horth hyo
    have hw_diff : (w_x - w_z) ^ 2 = ‖z - x‖ ^ 2 := by
      dsimp [w_x, w_z]
      ring
    have hn_sub : 0 < n ^ 2 - 1 := by nlinarith
    have hn_sq : 0 < n ^ 2 := by positivity
    set C : ℝ := 8 * n ^ 2 / (n ^ 2 - 1)
    have hC : 0 < C := by positivity
    have hdef := radial_cutoff_convexity_defect (w_x := w_x) (w_z := w_z)
      hC hσ (norm_nonneg (o - v)) hp0 hp1
    rw [← hnorm_x, ← hnorm_z, ← hnorm_y, ← hdist_y, hw_diff] at hdef
    have hcoeff : 4 / C = (n ^ 2 - 1) / (2 * n ^ 2) := by
      dsimp [C]
      field_simp [hn_sub.ne', hn_sq.ne']
      norm_num
    have hdef' : -((n ^ 2 - 1) / (2 * n ^ 2) * (p * (1 - p) * ‖z - x‖ ^ 2)) ≤
        p * σ ‖x - v‖ + (1 - p) * σ ‖z - v‖ - σ (Metric.infDist y K) := by
      have heq : 4 * p * (1 - p) * ‖z - x‖ ^ 2 / C =
          (n ^ 2 - 1) / (2 * n ^ 2) * (p * (1 - p) * ‖z - x‖ ^ 2) := by
        calc
          4 * p * (1 - p) * ‖z - x‖ ^ 2 / C
            = (4 / C) * (p * (1 - p) * ‖z - x‖ ^ 2) := by ring
          _ = (n ^ 2 - 1) / (2 * n ^ 2) * (p * (1 - p) * ‖z - x‖ ^ 2) := by rw [hcoeff]
      linarith
    have hσ_comb : p * σ ‖x - v‖ + (1 - p) * σ ‖z - v‖ ≤
        p * σ (Metric.infDist x K) + (1 - p) * σ (Metric.infDist z K) :=
      add_le_add (mul_le_mul_of_nonneg_left hσ_x hp0.le)
        (mul_le_mul_of_nonneg_left hσ_z h1p_pos.le)
    have hquad := convex_combo_norm_sq_identity x z p
    change σ (Metric.infDist y K) + (n ^ 2 - 1) / (2 * n ^ 2) * ‖y‖ ^ 2 ≤
      p • (σ (Metric.infDist x K) + (n ^ 2 - 1) / (2 * n ^ 2) * ‖x‖ ^ 2) +
        (1 - p) • (σ (Metric.infDist z K) + (n ^ 2 - 1) / (2 * n ^ 2) * ‖z‖ ^ 2)
    simp only [smul_eq_mul]
    have hquad_scaled :
        (n ^ 2 - 1) / (2 * n ^ 2) * (p * (1 - p) * ‖z - x‖ ^ 2) =
          p * ((n ^ 2 - 1) / (2 * n ^ 2) * ‖x‖ ^ 2) +
            (1 - p) * ((n ^ 2 - 1) / (2 * n ^ 2) * ‖z‖ ^ 2) -
            (n ^ 2 - 1) / (2 * n ^ 2) * ‖y‖ ^ 2 := by
      rw [← hquad]
      dsimp [y]
      ring
    linarith

end Papers.arxiv_2402_15007
