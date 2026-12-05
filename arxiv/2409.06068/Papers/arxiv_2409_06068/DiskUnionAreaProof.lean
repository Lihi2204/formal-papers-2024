module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06068.DiskUnionArea

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of the Closed-Form Area Formula `W_n` and `n = 2` Benchmark

Acute triangle geometry, positive-cone ray dominance, the proof of `diskUnionUnitArea =
closedFormW` for all sniping configurations (`2 ≤ n`), verification that the explicit
change-of-variables parameter domain implies the pairwise sniping condition, the `2n`-parameter
formula `V_n(F(θ, θs, r, ts)) = r^2 * closedFormW n θs ts`, and the explicit `n = 2` benchmark
`V_2((1, 0), (0, 2)) = (π - arcsin(2 / √5)) + 4 * (π - arcsin(1 / √5)) + 2`.

## Main declarations

* `Papers.«arxiv-2409.06068».two_mul_inner_lt_norm_sq_of_dist_gt`,
  `Papers.«arxiv-2409.06068».cos_sub_lt_half_of_sniping`.
* `Papers.«arxiv-2409.06068».diskUnionUnitArea_eq_closedFormW`.
* `Papers.«arxiv-2409.06068».sniping_of_mem_domain`,
  `Papers.«arxiv-2409.06068».diskUnionUnitArea_eq_closedFormW_of_mem_domain`.
* `Papers.«arxiv-2409.06068».diskUnionVol_paramTuple_eq_closedFormW`.
* `Papers.«arxiv-2409.06068».diskUnionUnitArea_benchmark_two`.

## Source correspondence

* `main.tex`, Section 3 (`W_n` triangle-sector proof) and Section 4
  (`W_2(\pi/2, 2)` disk-union area verification).

-/

@[expose] public section

namespace Papers.arxiv_2409_06068

open EuclideanGeometry MeasureTheory Metric Set
open scoped Real InnerProductSpace

/-! ### Section 1: Sniping Inner-Product Bounds and Cone Dominance -/

section ConeGeometry

/-- If `‖q‖ < dist p q`, then `2 * ⟪p, q⟫_ℝ < ‖p‖ ^ 2`. -/
theorem two_mul_inner_lt_norm_sq_of_dist_gt {p q : EuclideanSpace ℝ (Fin 2)}
    (h : ‖q‖ < dist p q) : 2 * ⟪p, q⟫_ℝ < ‖p‖ ^ 2 := by
  have hsq : ‖q‖ ^ 2 < dist p q ^ 2 := sq_lt_sq' (by linarith [norm_nonneg q]) h
  rw [dist_eq_norm, norm_sub_sq_real] at hsq
  linarith

/-- Any two nonzero vectors satisfying the sniping separation `max ‖p‖ ‖q‖ < dist p q` have
angle cosine strictly less than `1 / 2` (angular separation strictly greater than `π / 3`). -/
theorem cos_sub_lt_half_of_sniping {p q : EuclideanSpace ℝ (Fin 2)}
    {ψ₁ ψ₂ : ℝ} (hp0 : 0 < ‖p‖) (hq0 : 0 < ‖q‖)
    (hp : p = ‖p‖ • unitDir ψ₁) (hq : q = ‖q‖ • unitDir ψ₂)
    (hsnipe : max ‖p‖ ‖q‖ < dist p q) :
    Real.cos (ψ₁ - ψ₂) < 1 / 2 := by
  have h1 : 2 * ⟪p, q⟫_ℝ < ‖p‖ ^ 2 :=
    two_mul_inner_lt_norm_sq_of_dist_gt ((le_max_right _ _).trans_lt hsnipe)
  have h2 : 2 * ⟪p, q⟫_ℝ < ‖q‖ ^ 2 := by
    rw [real_inner_comm]
    exact two_mul_inner_lt_norm_sq_of_dist_gt (by
      rw [dist_comm]
      exact (le_max_left _ _).trans_lt hsnipe)
  have hin : ⟪p, q⟫_ℝ = ‖p‖ * ‖q‖ * Real.cos (ψ₁ - ψ₂) := by
    conv_lhs => rw [hp, hq]
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, inner_unitDir_unitDir]
    ring
  rw [hin] at h1 h2
  by_cases hcos : Real.cos (ψ₁ - ψ₂) ≤ 0
  · linarith
  · push Not at hcos
    have ha : ‖q‖ * (2 * Real.cos (ψ₁ - ψ₂)) < ‖p‖ := by
      have h1' : ‖p‖ * (‖q‖ * (2 * Real.cos (ψ₁ - ψ₂))) < ‖p‖ * ‖p‖ := by linarith
      exact lt_of_mul_lt_mul_left h1' hp0.le
    have hb : ‖p‖ * (2 * Real.cos (ψ₁ - ψ₂)) < ‖q‖ := by
      have h2' : ‖q‖ * (‖p‖ * (2 * Real.cos (ψ₁ - ψ₂))) < ‖q‖ * ‖q‖ := by linarith
      exact lt_of_mul_lt_mul_left h2' hq0.le
    have hmul : (‖q‖ * (2 * Real.cos (ψ₁ - ψ₂))) * (‖p‖ * (2 * Real.cos (ψ₁ - ψ₂))) <
        ‖p‖ * ‖q‖ :=
      mul_lt_mul' ha.le hb (by positivity) hp0
    have hsq : (2 * Real.cos (ψ₁ - ψ₂)) ^ 2 < 1 := by
      have hpos : 0 < ‖p‖ * ‖q‖ := mul_pos hp0 hq0
      nlinarith
    nlinarith

private lemma two_lt_add_of_sniping_cone {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq0 : q ≠ 0) (hq : q = a • p₁ + b • p₂)
    (h1 : ‖p₁‖ < dist q p₁) (h2 : ‖p₂‖ < dist q p₂) :
    2 < a + b := by
  have hi1 : 2 * ⟪q, p₁⟫_ℝ < ‖q‖ ^ 2 := two_mul_inner_lt_norm_sq_of_dist_gt h1
  have hi2 : 2 * ⟪q, p₂⟫_ℝ < ‖q‖ ^ 2 := two_mul_inner_lt_norm_sq_of_dist_gt h2
  have hnorm_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq0)
  have hcomb : 2 * ‖q‖ ^ 2 < (a + b) * ‖q‖ ^ 2 := by
    calc
      2 * ‖q‖ ^ 2 = 2 * ⟪q, q⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
      _ = a * (2 * ⟪q, p₁⟫_ℝ) + b * (2 * ⟪q, p₂⟫_ℝ) := by
        conv_lhs => rhs; rhs; rw [hq]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        ring
      _ < a * ‖q‖ ^ 2 + b * ‖q‖ ^ 2 :=
        add_lt_add (mul_lt_mul_of_pos_left hi1 ha) (mul_lt_mul_of_pos_left hi2 hb)
      _ = (a + b) * ‖q‖ ^ 2 := by ring
  exact lt_of_mul_lt_mul_right hcomb hnorm_pos.le

private lemma inner_le_of_cone {u p₁ p₂ q : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 2 < a + b) (hq : q = a • p₁ + b • p₂)
    (hu1 : 0 ≤ ⟪u, p₁⟫_ℝ) (huq : ⟪u, q⟫_ℝ ≤ ⟪u, p₁⟫_ℝ) :
    ⟪u, p₂⟫_ℝ ≤ ⟪u, p₁⟫_ℝ := by
  have hlin : b * ⟪u, p₂⟫_ℝ ≤ (1 - a) * ⟪u, p₁⟫_ℝ := by
    have hq_in : ⟪u, q⟫_ℝ = a * ⟪u, p₁⟫_ℝ + b * ⟪u, p₂⟫_ℝ := by
      rw [hq, inner_add_right, inner_smul_right, inner_smul_right]
    linarith
  by_cases ha1 : 1 ≤ a
  · have hnonpos : b * ⟪u, p₂⟫_ℝ ≤ 0 :=
      hlin.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu1)
    have hp2 : ⟪u, p₂⟫_ℝ ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hb
    exact hp2.trans hu1
  · push Not at ha1
    have h1ab : 1 - a ≤ b := by linarith
    have hle : b * ⟪u, p₂⟫_ℝ ≤ b * ⟪u, p₁⟫_ℝ :=
      hlin.trans (mul_le_mul_of_nonneg_right h1ab hu1)
    exact le_of_mul_le_mul_left hle hb

private lemma exists_cone_of_angles {R₁ Rₘ R₂ ψ α β : ℝ}
    (hR₁ : 0 < R₁) (hRₘ : 0 < Rₘ) (hR₂ : 0 < R₂)
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Rₘ • unitDir (ψ + α) = a • (R₁ • unitDir ψ) + b • (R₂ • unitDir (ψ + β)) := by
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) hβ
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (hαβ.trans hβ)
  have hsinβα : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨Rₘ * Real.sin (β - α) / (R₁ * Real.sin β),
    Rₘ * Real.sin α / (R₂ * Real.sin β), div_pos (mul_pos hRₘ hsinβα) (mul_pos hR₁ hsinβ),
    div_pos (mul_pos hRₘ hsinα) (mul_pos hR₂ hsinβ), ?_⟩
  rw [← planarRot_unitDir ψ α, ← planarRot_unitDir ψ β,
    show unitDir ψ = planarRot ψ (unitDir 0) by rw [planarRot_unitDir, add_zero]]
  simp only [← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change Rₘ * unitDir α 0 =
      (Rₘ * Real.sin (β - α) / (R₁ * Real.sin β)) * (R₁ * unitDir 0 0) +
        (Rₘ * Real.sin α / (R₂ * Real.sin β)) * (R₂ * unitDir β 0)
    rw [unitDir_apply_zero, unitDir_apply_zero, unitDir_apply_zero, Real.cos_zero, mul_one]
    have htrig : Real.sin (β - α) + Real.sin α * Real.cos β = Real.cos α * Real.sin β := by
      rw [Real.sin_sub]
      ring
    field_simp [hR₁.ne', hR₂.ne', hsinβ.ne']
    linarith [congrArg (Rₘ * ·) htrig]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change Rₘ * unitDir α 1 =
      (Rₘ * Real.sin (β - α) / (R₁ * Real.sin β)) * (R₁ * unitDir 0 1) +
        (Rₘ * Real.sin α / (R₂ * Real.sin β)) * (R₂ * unitDir β 1)
    rw [unitDir_apply_one, unitDir_apply_one, unitDir_apply_one, Real.sin_zero, mul_zero]
    field_simp [hR₂.ne', hsinβ.ne']
    ring

private lemma exists_cone_of_neg_angles {R₁ Rₘ R₂ ψ α β : ℝ}
    (hR₁ : 0 < R₁) (hRₘ : 0 < Rₘ) (hR₂ : 0 < R₂)
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Rₘ • unitDir (ψ - α) = a • (R₁ • unitDir ψ) + b • (R₂ • unitDir (ψ - β)) := by
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) hβ
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (hαβ.trans hβ)
  have hsinβα : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨Rₘ * Real.sin (β - α) / (R₁ * Real.sin β),
    Rₘ * Real.sin α / (R₂ * Real.sin β), div_pos (mul_pos hRₘ hsinβα) (mul_pos hR₁ hsinβ),
    div_pos (mul_pos hRₘ hsinα) (mul_pos hR₂ hsinβ), ?_⟩
  rw [sub_eq_add_neg ψ α, sub_eq_add_neg ψ β, ← planarRot_unitDir ψ (-α),
    ← planarRot_unitDir ψ (-β),
    show unitDir ψ = planarRot ψ (unitDir 0) by rw [planarRot_unitDir, add_zero]]
  simp only [← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change Rₘ * unitDir (-α) 0 =
      (Rₘ * Real.sin (β - α) / (R₁ * Real.sin β)) * (R₁ * unitDir 0 0) +
        (Rₘ * Real.sin α / (R₂ * Real.sin β)) * (R₂ * unitDir (-β) 0)
    rw [unitDir_apply_zero, unitDir_apply_zero, unitDir_apply_zero, Real.cos_zero,
      Real.cos_neg, Real.cos_neg, mul_one]
    have htrig : Real.sin (β - α) + Real.sin α * Real.cos β = Real.cos α * Real.sin β := by
      rw [Real.sin_sub]
      ring
    field_simp [hR₁.ne', hR₂.ne', hsinβ.ne']
    linarith [congrArg (Rₘ * ·) htrig]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change Rₘ * unitDir (-α) 1 =
      (Rₘ * Real.sin (β - α) / (R₁ * Real.sin β)) * (R₁ * unitDir 0 1) +
        (Rₘ * Real.sin α / (R₂ * Real.sin β)) * (R₂ * unitDir (-β) 1)
    rw [unitDir_apply_one, unitDir_apply_one, unitDir_apply_one, Real.sin_zero,
      Real.sin_neg, Real.sin_neg, mul_zero]
    field_simp [hR₂.ne', hsinβ.ne']
    ring

private lemma pair_snipe_quad {θ t : ℝ} (ht : 0 < t)
    (h1 : 1 < 1 + t ^ 2 - 2 * t * Real.cos θ)
    (h2 : t ^ 2 < 1 + t ^ 2 - 2 * t * Real.cos θ) :
    2 * t * Real.cos θ < 1 ∧ 2 * Real.cos θ < t := by
  constructor
  · linarith
  · have h2' : 2 * t * Real.cos θ < t ^ 2 := by linarith
    have h2'' : t * (2 * Real.cos θ) < t * t := by linarith
    exact lt_of_mul_lt_mul_left h2'' ht.le

private lemma trig_alpha_beta_props {θ t : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (ht : 0 < t)
    (h1 : 2 * t * Real.cos θ < 1) (h2 : 2 * Real.cos θ < t) :
    let D := Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos θ)
    0 < D ∧
    alphaAngle θ t ∈ Set.Ioo 0 (Real.pi / 2) ∧
    betaAngle θ t ∈ Set.Ioo 0 (Real.pi / 2) ∧
    Real.sin (alphaAngle θ t) = t * Real.sin θ / D ∧
    Real.cos (alphaAngle θ t) = (1 - t * Real.cos θ) / D ∧
    Real.sin (betaAngle θ t) = Real.sin θ / D ∧
    Real.cos (betaAngle θ t) = (t - Real.cos θ) / D ∧
    alphaAngle θ t + betaAngle θ t + θ = Real.pi := by
  have hmin : min θ (2 * Real.pi - θ) = θ := min_eq_left (by linarith)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hc1 : 0 < 1 - t * Real.cos θ := by linarith
  have hc2 : 0 < t - Real.cos θ := by linarith
  have hDsq1 : 1 + t ^ 2 - 2 * t * Real.cos θ =
      (1 - t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hDsq2 : 1 + t ^ 2 - 2 * t * Real.cos θ =
      (t - Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hD2_pos : 0 < 1 + t ^ 2 - 2 * t * Real.cos θ := by
    rw [hDsq1]
    positivity
  set D := Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos θ)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2_pos
  have hD_sq : D ^ 2 = 1 + t ^ 2 - 2 * t * Real.cos θ := Real.sq_sqrt hD2_pos.le
  have hα_arg_pos : 0 < t * Real.sin θ / D := div_pos (mul_pos ht hsin_pos) hD_pos
  have hα_arg_lt : t * Real.sin θ / D < 1 := by
    rw [div_lt_one hD_pos, ← sq_lt_sq₀ (mul_pos ht hsin_pos).le hD_pos.le, hD_sq, hDsq1]
    nlinarith [sq_pos_of_pos hc1]
  have hβ_arg_pos : 0 < Real.sin θ / D := div_pos hsin_pos hD_pos
  have hβ_arg_lt : Real.sin θ / D < 1 := by
    rw [div_lt_one hD_pos, ← sq_lt_sq₀ hsin_pos.le hD_pos.le, hD_sq, hDsq2]
    nlinarith [sq_pos_of_pos hc2]
  have hsinα : Real.sin (alphaAngle θ t) = t * Real.sin θ / D := by
    rw [alphaAngle_def, hmin]
    exact Real.sin_arcsin (by linarith) hα_arg_lt.le
  have hsinβ : Real.sin (betaAngle θ t) = Real.sin θ / D := by
    rw [betaAngle_def, hmin]
    exact Real.sin_arcsin (by linarith) hβ_arg_lt.le
  have hcosα : Real.cos (alphaAngle θ t) = (1 - t * Real.cos θ) / D := by
    rw [alphaAngle_def, hmin, Real.cos_arcsin]
    have h1m : 1 - (t * Real.sin θ / D) ^ 2 = ((1 - t * Real.cos θ) / D) ^ 2 := by
      field_simp [hD_pos.ne']
      linarith [hD_sq, hDsq1]
    rw [h1m, Real.sqrt_sq (div_pos hc1 hD_pos).le]
  have hcosβ : Real.cos (betaAngle θ t) = (t - Real.cos θ) / D := by
    rw [betaAngle_def, hmin, Real.cos_arcsin]
    have h1m : 1 - (Real.sin θ / D) ^ 2 = ((t - Real.cos θ) / D) ^ 2 := by
      field_simp [hD_pos.ne']
      linarith [hD_sq, hDsq2]
    rw [h1m, Real.sqrt_sq (div_pos hc2 hD_pos).le]
  have hα_mem : alphaAngle θ t ∈ Set.Ioo 0 (Real.pi / 2) := by
    rw [alphaAngle_def, hmin]
    exact ⟨Real.arcsin_pos.mpr hα_arg_pos, Real.arcsin_lt_pi_div_two.mpr hα_arg_lt⟩
  have hβ_mem : betaAngle θ t ∈ Set.Ioo 0 (Real.pi / 2) := by
    rw [betaAngle_def, hmin]
    exact ⟨Real.arcsin_pos.mpr hβ_arg_pos, Real.arcsin_lt_pi_div_two.mpr hβ_arg_lt⟩
  have hsum : alphaAngle θ t + betaAngle θ t + θ = Real.pi := by
    have hcos_sum : Real.cos (alphaAngle θ t + betaAngle θ t) = Real.cos (Real.pi - θ) := by
      rw [Real.cos_add, Real.cos_pi_sub, hcosα, hcosβ, hsinα, hsinβ]
      have htrig := Real.cos_sq_add_sin_sq θ
      field_simp [hD_pos.ne']
      nlinarith [hD_sq]
    have h1I : alphaAngle θ t + betaAngle θ t ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hα_mem.1, hβ_mem.1], by linarith [hα_mem.2, hβ_mem.2]⟩
    have h2I : Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    linarith [Real.injOn_cos h1I h2I hcos_sum]
  exact ⟨hD_pos, hα_mem, hβ_mem, hsinα, hcosα, hsinβ, hcosβ, hsum⟩

end ConeGeometry

/-! ### Section 2: Cyclic Cumulative Angles/Radii and Sector Dominance -/

section CyclicSector

private lemma thetaFull_of_lt {n : ℕ} (θs : Fin (n - 1) → ℝ) {i : Fin n} (h : i.1 < n - 1) :
    thetaFull n θs i = θs ⟨i.1, h⟩ := by
  rw [thetaFull_def]
  split_ifs
  rfl

private lemma thetaFull_of_not_lt {n : ℕ} (θs : Fin (n - 1) → ℝ) {i : Fin n}
    (h : ¬ i.1 < n - 1) :
    thetaFull n θs i = 2 * Real.pi - ∑ k : Fin (n - 1), θs k := by
  rw [thetaFull_def]
  split_ifs
  rfl

private lemma tFull_of_lt {n : ℕ} (ts : Fin (n - 1) → ℝ) {i : Fin n} (h : i.1 < n - 1) :
    tFull n ts i = ts ⟨i.1, h⟩ := by
  rw [tFull_def]
  split_ifs
  rfl

private lemma tFull_of_not_lt {n : ℕ} (ts : Fin (n - 1) → ℝ) {i : Fin n}
    (h : ¬ i.1 < n - 1) :
    tFull n ts i = (∏ k : Fin (n - 1), ts k)⁻¹ := by
  rw [tFull_def]
  split_ifs
  rfl

private lemma cumAngle_nonneg {n : ℕ} {θs : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (i : Fin n) :
    0 ≤ cumAngle θs i := by
  rw [cumAngle_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hk := hθ ⟨k.1, by omega⟩
  rw [thetaFull_of_lt θs k.2] at hk
  exact hk.le

private lemma cumAngle_lt_two_pi {n : ℕ} (hn : 2 ≤ n) {θs : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (i : Fin n) :
    cumAngle θs i < 2 * Real.pi := by
  have hsum : ∑ k : Fin (n - 1), θs k < 2 * Real.pi := by
    have hlast := hθ ⟨n - 1, by omega⟩
    rw [thetaFull_of_not_lt θs (Nat.lt_irrefl _)] at hlast
    linarith
  have hle : cumAngle θs i ≤ ∑ k : Fin (n - 1), θs k := by
    rw [cumAngle_def]
    refine Finset.sum_le_univ_sum_of_nonneg fun k ↦ ?_
    have hk := hθ ⟨k.1, by omega⟩
    rw [thetaFull_of_lt θs k.2] at hk
    exact hk.le
  linarith

private lemma cumAngle_sub_cumAngle_eq {n : ℕ} {θs : Fin (n - 1) → ℝ}
    {i j : Fin n} (hij : i.1 ≤ j.1) :
    cumAngle θs j - cumAngle θs i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ i.1 ≤ k.1 ∧ k.1 < j.1), θs k := by
  rw [cumAngle_def, cumAngle_def]
  have hsub : Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1) ⊆
      Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < j.1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  congr 1
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private lemma cumAngle_cyclicNext {n : ℕ} (hn : 2 ≤ n) (θs : Fin (n - 1) → ℝ) (i : Fin n) :
    (i.1 + 1 < n → cumAngle θs (cyclicNext i) = cumAngle θs i + thetaFull n θs i) ∧
    (i.1 + 1 = n → cumAngle θs i + thetaFull n θs i = 2 * Real.pi) := by
  constructor
  · intro hi
    have hval : (cyclicNext i).1 = i.1 + 1 := by rw [cyclicNext_val]; simp [hi]
    have hj : i.1 ≤ (cyclicNext i).1 := by omega
    rw [← sub_eq_iff_eq_add', cumAngle_sub_cumAngle_eq hj, hval]
    have hfilt : Finset.univ.filter (fun k : Fin (n - 1) ↦ i.1 ≤ k.1 ∧ k.1 < i.1 + 1) =
        {⟨i.1, by omega⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, thetaFull_of_lt θs (by omega)]
  · intro hi
    have hfilt : Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ Nat.lt_of_lt_of_eq k.2 (by omega)
    rw [cumAngle_def, hfilt, thetaFull_of_not_lt θs (by omega)]
    ring

private lemma cumRad_cyclicNext {n : ℕ} (hn : 2 ≤ n) {ts : Fin (n - 1) → ℝ}
    (ht : ∀ k, 0 < ts k) (i : Fin n) :
    (i.1 + 1 < n → cumRad ts (cyclicNext i) = cumRad ts i * tFull n ts i) ∧
    (i.1 + 1 = n → cumRad ts i * tFull n ts i = cumRad ts ⟨0, by omega⟩) := by
  constructor
  · intro hi
    have hval : (cyclicNext i).1 = i.1 + 1 := by rw [cyclicNext_val]; simp [hi]
    have hfilt : Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < (cyclicNext i).1) =
        insert ⟨i.1, by omega⟩ (Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨i.1, by omega⟩ : Fin (n - 1)) ∉
        Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1) := by
      simp
    rw [cumRad_def, hfilt, Finset.prod_insert hnot, ← cumRad_def, tFull_of_lt ts (by omega),
      mul_comm]
  · intro hi
    have hfilt : Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ Nat.lt_of_lt_of_eq k.2 (by omega)
    have hne : ∏ k : Fin (n - 1), ts k ≠ 0 := (Finset.prod_pos fun k _ ↦ ht k).ne'
    rw [cumRad_def, hfilt, tFull_of_not_lt ts (by omega), mul_inv_cancel₀ hne, cumRad_mk_zero]

private lemma unitTuple_cyclicNext {n : ℕ} (hn : 2 ≤ n) (θs : Fin (n - 1) → ℝ)
    {ts : Fin (n - 1) → ℝ} (ht : ∀ k, 0 < ts k) (i : Fin n) :
    unitTuple θs ts (cyclicNext i) =
      (cumRad ts i * tFull n ts i) • unitDir (cumAngle θs i + thetaFull n θs i) := by
  rw [unitTuple_def]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hi | hi
  · rw [(cumRad_cyclicNext hn ht i).1 hi, (cumAngle_cyclicNext hn θs i).1 hi]
  · have hi1 : cyclicNext i = ⟨0, by omega⟩ := by
      ext; rw [cyclicNext_val]; simp [show ¬ i.1 + 1 < n by omega]
    rw [hi1, cumRad_mk_zero, cumAngle_mk_zero, (cumRad_cyclicNext hn ht i).2 hi,
      (cumAngle_cyclicNext hn θs i).2 hi, cumRad_mk_zero,
      show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, unitDir_add_two_pi]

private noncomputable def ccwAngle (n : ℕ) (θs : Fin (n - 1) → ℝ) (i k : Fin n) : ℝ :=
  if i.1 ≤ k.1 then cumAngle θs k - cumAngle θs i
  else cumAngle θs k + 2 * Real.pi - cumAngle θs i

private lemma unitDir_cumAngle_add_ccwAngle {n : ℕ} (θs : Fin (n - 1) → ℝ) (i k : Fin n) :
    unitDir (cumAngle θs i + ccwAngle n θs i k) = unitDir (cumAngle θs k) := by
  rw [ccwAngle]
  split_ifs
  · rw [add_sub_cancel]
  · rw [show cumAngle θs i + (cumAngle θs k + 2 * Real.pi - cumAngle θs i) =
        cumAngle θs k + 2 * Real.pi by ring, unitDir_add_two_pi]

private lemma unitDir_cumAngle_sub_two_pi_sub_ccwAngle {n : ℕ} (θs : Fin (n - 1) → ℝ)
    (i k : Fin n) :
    unitDir (cumAngle θs i - (2 * Real.pi - ccwAngle n θs i k)) = unitDir (cumAngle θs k) := by
  rw [show cumAngle θs i - (2 * Real.pi - ccwAngle n θs i k) =
      (cumAngle θs i + ccwAngle n θs i k) - 2 * Real.pi by ring,
    unitDir_sub_two_pi, unitDir_cumAngle_add_ccwAngle]

private lemma ccwAngle_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {θs : Fin (n - 1) → ℝ}
    (hθ : ∀ j : Fin n, 0 < thetaFull n θs j) {i k : Fin n} (hk : k ≠ i) :
    ccwAngle n θs i k ∈ Set.Ioo 0 (2 * Real.pi) := by
  rw [ccwAngle]
  split_ifs with hik
  · have hlt : i.1 < k.1 := lt_of_le_of_ne hik (fun h ↦ hk (Fin.ext h).symm)
    have hsub : 0 < cumAngle θs k - cumAngle θs i := by
      rw [cumAngle_sub_cumAngle_eq hik]
      refine Finset.sum_pos (fun m _ ↦ ?_) ⟨⟨i.1, by omega⟩, by simp [hlt]⟩
      have hm := hθ ⟨m.1, by omega⟩
      rwa [thetaFull_of_lt θs m.2] at hm
    exact ⟨hsub, by linarith [cumAngle_lt_two_pi hn hθ k, cumAngle_nonneg hθ i]⟩
  · push Not at hik
    have hsub : 0 < cumAngle θs i - cumAngle θs k := by
      rw [cumAngle_sub_cumAngle_eq hik.le]
      refine Finset.sum_pos (fun m _ ↦ ?_) ⟨⟨k.1, by omega⟩, by simp [hik]⟩
      have hm := hθ ⟨m.1, by omega⟩
      rwa [thetaFull_of_lt θs m.2] at hm
    exact ⟨by linarith [cumAngle_lt_two_pi hn hθ i, cumAngle_nonneg hθ k], by linarith⟩

private lemma ccwAngle_add_ccwAngle_symm {n : ℕ} (θs : Fin (n - 1) → ℝ) {i k : Fin n} (hk : k ≠ i) :
    ccwAngle n θs i k + ccwAngle n θs k i = 2 * Real.pi := by
  rw [ccwAngle, ccwAngle]
  split_ifs with hik hki
  · exact (hk (Fin.ext (le_antisymm hik hki).symm)).elim
  · ring
  · ring
  · omega

private lemma ccwAngle_cyclicNext_eq {n : ℕ} (hn : 2 ≤ n) (θs : Fin (n - 1) → ℝ) (i : Fin n) :
    ccwAngle n θs i (cyclicNext i) = thetaFull n θs i := by
  rw [ccwAngle]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hi | hi
  · have hval : (cyclicNext i).1 = i.1 + 1 := by rw [cyclicNext_val]; simp [hi]
    have hik : i.1 ≤ (cyclicNext i).1 := by omega
    simp only [hik, ↓reduceIte]
    rw [(cumAngle_cyclicNext hn θs i).1 hi, add_sub_cancel_left]
  · have hi1 : cyclicNext i = ⟨0, by omega⟩ := by
      ext; rw [cyclicNext_val]; simp [show ¬ i.1 + 1 < n by omega]
    have hnot : ¬ (i.1 ≤ (⟨0, by omega⟩ : Fin n).1) := by simp; omega
    rw [hi1]
    simp only [hnot, ↓reduceIte, cumAngle_mk_zero, zero_add]
    linarith [(cumAngle_cyclicNext hn θs i).2 hi]

private lemma ccwAngle_eq_thetaFull_add {n : ℕ} (hn : 2 ≤ n) (θs : Fin (n - 1) → ℝ)
    {i k : Fin n} (hk : k ≠ i) :
    ccwAngle n θs i k = thetaFull n θs i + ccwAngle n θs (cyclicNext i) k := by
  rw [ccwAngle, ccwAngle]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hi | hi
  · have hval : (cyclicNext i).1 = i.1 + 1 := by rw [cyclicNext_val]; simp [hi]
    have hca := (cumAngle_cyclicNext hn θs i).1 hi
    split_ifs with hik h1k
    · linarith
    · have : i.1 = k.1 := by omega
      exact (hk (Fin.ext this.symm)).elim
    · omega
    · linarith
  · have hi1 : cyclicNext i = ⟨0, by omega⟩ := by
      ext; rw [cyclicNext_val]; simp [show ¬ i.1 + 1 < n by omega]
    have hca := (cumAngle_cyclicNext hn θs i).2 hi
    have hnot : ¬ (i.1 ≤ k.1) := by
      have : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
      omega
    have h0k : (cyclicNext i).1 ≤ k.1 := by rw [hi1]; exact Nat.zero_le _
    simp only [hnot, h0k, ↓reduceIte]
    rw [hi1, cumAngle_mk_zero]
    linarith

private lemma ccwAngle_strict_bounds {n : ℕ} (hn : 2 ≤ n) {θs : Fin (n - 1) → ℝ}
    (hθ : ∀ j : Fin n, 0 < thetaFull n θs j) {i k : Fin n} (hk : k ≠ i) :
    (thetaFull n θs i ≤ ccwAngle n θs i k) ∧
    (k ≠ cyclicNext i → thetaFull n θs i < ccwAngle n θs i k) ∧
    (thetaFull n θs (cyclicPrev i) ≤ 2 * Real.pi - ccwAngle n θs i k) ∧
    (k ≠ cyclicPrev i → thetaFull n θs (cyclicPrev i) < 2 * Real.pi - ccwAngle n θs i k) := by
  have hright : ∀ a b : Fin n, b ≠ a →
      thetaFull n θs a ≤ ccwAngle n θs a b ∧
        (b ≠ cyclicNext a → thetaFull n θs a < ccwAngle n θs a b) := by
    intro a b hba
    by_cases hb1 : b = cyclicNext a
    · subst hb1
      rw [ccwAngle_cyclicNext_eq hn θs a]
      exact ⟨le_rfl, fun h ↦ (h rfl).elim⟩
    · have hpos := (ccwAngle_mem_Ioo hn hθ hb1).1
      rw [ccwAngle_eq_thetaFull_add hn θs hba]
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  obtain ⟨hr1, hr2⟩ := hright i k hk
  have hsymm : 2 * Real.pi - ccwAngle n θs i k = ccwAngle n θs k i := by
    linarith [ccwAngle_add_ccwAngle_symm θs hk]
  have hprev_eq : ccwAngle n θs k i =
      ccwAngle n θs k (cyclicPrev i) + thetaFull n θs (cyclicPrev i) := by
    by_cases hkp : k = cyclicPrev i
    · subst hkp
      rw [show ccwAngle n θs (cyclicPrev i) (cyclicPrev i) = 0 by simp [ccwAngle], zero_add,
        ← ccwAngle_cyclicNext_eq hn θs (cyclicPrev i), cyclicNext_cyclicPrev]
    · have h1 : ccwAngle n θs (cyclicPrev i) k =
          thetaFull n θs (cyclicPrev i) + ccwAngle n θs i k := by
        have := ccwAngle_eq_thetaFull_add hn θs (i := cyclicPrev i) (k := k) hkp
        rwa [cyclicNext_cyclicPrev] at this
      have h2 := ccwAngle_add_ccwAngle_symm θs hk
      have h3 := ccwAngle_add_ccwAngle_symm θs (Ne.symm hkp)
      linarith
  rw [hsymm, hprev_eq]
  refine ⟨hr1, hr2, ?_, ?_⟩
  · by_cases hkp : k = cyclicPrev i
    · subst hkp; simp [ccwAngle]
    · exact le_add_of_nonneg_left (ccwAngle_mem_Ioo hn hθ (Ne.symm hkp)).1.le
  · intro hkp
    linarith [(ccwAngle_mem_Ioo hn hθ (Ne.symm hkp)).1]

private lemma sniping_pair_params {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j))
    (i : Fin n) :
    2 * tFull n ts i * Real.cos (thetaFull n θs i) < 1 ∧
      2 * Real.cos (thetaFull n θs i) < tFull n ts i := by
  have hs := hsnipe i (cyclicNext i) (cyclicNext_ne hn i).symm
  have hRi : 0 < cumRad ts i := cumRad_pos ht i
  have hti : 0 < tFull n ts i := tFull_pos ht i
  have hnorm_i : ‖unitTuple θs ts i‖ = cumRad ts i := norm_unitTuple ht i
  have hnorm_next : ‖unitTuple θs ts (cyclicNext i)‖ = cumRad ts i * tFull n ts i := by
    rw [unitTuple_cyclicNext hn θs ht i, norm_smul, Real.norm_of_nonneg (mul_pos hRi hti).le,
      norm_unitDir, mul_one]
  have hdist_sq : dist (unitTuple θs ts i) (unitTuple θs ts (cyclicNext i)) ^ 2 =
      cumRad ts i ^ 2 *
        (1 + tFull n ts i ^ 2 - 2 * tFull n ts i * Real.cos (thetaFull n θs i)) := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm_i, hnorm_next, unitTuple_def,
      unitTuple_cyclicNext hn θs ht i, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, inner_unitDir_unitDir, show cumAngle θs i - (cumAngle θs i + thetaFull n θs i) =
      -thetaFull n θs i by ring, Real.cos_neg]
    ring
  have hmax_lt : max (cumRad ts i) (cumRad ts i * tFull n ts i) ^ 2 <
      dist (unitTuple θs ts i) (unitTuple θs ts (cyclicNext i)) ^ 2 :=
    (sq_lt_sq₀ (le_trans hRi.le (le_max_left _ _)) dist_nonneg).mpr
      (by simpa [hnorm_i, hnorm_next] using hs)
  have h1 : cumRad ts i ^ 2 * 1 < cumRad ts i ^ 2 *
      (1 + tFull n ts i ^ 2 - 2 * tFull n ts i * Real.cos (thetaFull n θs i)) := by
    calc cumRad ts i ^ 2 * 1 = cumRad ts i ^ 2 := mul_one _
      _ ≤ max (cumRad ts i) (cumRad ts i * tFull n ts i) ^ 2 :=
        (sq_le_sq₀ hRi.le (le_trans hRi.le (le_max_left _ _))).mpr (le_max_left _ _)
      _ < _ := hmax_lt
      _ = _ := hdist_sq
  have h2 : cumRad ts i ^ 2 * tFull n ts i ^ 2 < cumRad ts i ^ 2 *
      (1 + tFull n ts i ^ 2 - 2 * tFull n ts i * Real.cos (thetaFull n θs i)) := by
    calc cumRad ts i ^ 2 * tFull n ts i ^ 2 = (cumRad ts i * tFull n ts i) ^ 2 := by ring
      _ ≤ max (cumRad ts i) (cumRad ts i * tFull n ts i) ^ 2 :=
        (sq_le_sq₀ (mul_pos hRi hti).le
          (le_trans (mul_pos hRi hti).le (le_max_right _ _))).mpr (le_max_right _ _)
      _ < _ := hmax_lt
      _ = _ := hdist_sq
  exact pair_snipe_quad hti (lt_of_mul_lt_mul_left h1 (sq_nonneg _))
    (lt_of_mul_lt_mul_left h2 (sq_nonneg _))

private lemma sector_cutoffs_mem_Ico {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j))
    (i : Fin n) :
    sectorAlpha n θs ts i ∈ Set.Ico 0 (Real.pi / 2) ∧
      sectorBeta n θs ts i ∈ Set.Ico 0 (Real.pi / 2) := by
  constructor
  · rw [sectorAlpha_def]
    split_ifs with hlt
    · have hp := sniping_pair_params hn ht hsnipe i
      have hpr := trig_alpha_beta_props (hθ i) hlt (tFull_pos ht i) hp.1 hp.2
      exact ⟨hpr.2.1.1.le, hpr.2.1.2⟩
    · exact ⟨le_rfl, Real.pi_div_two_pos⟩
  · rw [sectorBeta_def]
    split_ifs with hlt
    · have hp := sniping_pair_params hn ht hsnipe (cyclicPrev i)
      have hpr := trig_alpha_beta_props (hθ (cyclicPrev i)) hlt
        (tFull_pos ht (cyclicPrev i)) hp.1 hp.2
      exact ⟨hpr.2.2.1.1.le, hpr.2.2.1.2⟩
    · exact ⟨le_rfl, Real.pi_div_two_pos⟩

private lemma inner_next_le_self_on_right {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j))
    (i : Fin n) (hlt : thetaFull n θs i < Real.pi)
    {δ : ℝ} (hδ0 : -Real.pi / 2 ≤ δ) (hδ1 : δ ≤ Real.pi / 2 - sectorAlpha n θs ts i) :
    ⟪unitDir (cumAngle θs i + δ), unitTuple θs ts (cyclicNext i)⟫_ℝ ≤
      ⟪unitDir (cumAngle θs i + δ), unitTuple θs ts i⟫_ℝ := by
  have hp := sniping_pair_params hn ht hsnipe i
  have hti := tFull_pos ht i
  have hRi := cumRad_pos ht i
  have hpr := trig_alpha_beta_props (hθ i) hlt hti hp.1 hp.2
  set D := Real.sqrt (1 + tFull n ts i ^ 2 - 2 * tFull n ts i * Real.cos (thetaFull n θs i))
  set α := alphaAngle (thetaFull n θs i) (tFull n ts i)
  have hα_eq : sectorAlpha n θs ts i = α := by
    rw [sectorAlpha_def]; simp only [hlt, ↓reduceIte]; rfl
  have hcos_nn : 0 ≤ Real.cos (δ + α) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hpr.2.1.1], by linarith [hδ1, hα_eq]⟩
  have hid : ⟪unitDir (cumAngle θs i + δ),
      unitTuple θs ts i - unitTuple θs ts (cyclicNext i)⟫_ℝ =
      cumRad ts i * D * Real.cos (δ + α) := by
    rw [inner_sub_right, unitTuple_def, unitTuple_cyclicNext hn θs ht i, inner_smul_right,
      inner_smul_right, inner_unitDir_unitDir, inner_unitDir_unitDir,
      show cumAngle θs i + δ - cumAngle θs i = δ by ring,
      show cumAngle θs i + δ - (cumAngle θs i + thetaFull n θs i) =
        δ - thetaFull n θs i by ring,
      Real.cos_sub, Real.cos_add]
    have hcos_α := hpr.2.2.2.2.1
    have hsin_α := hpr.2.2.2.1
    have hD_pos := hpr.1
    rw [hcos_α, hsin_α]
    field_simp [hD_pos.ne']
    ring
  rw [← sub_nonneg, ← inner_sub_right, hid]
  exact mul_nonneg (mul_nonneg hRi.le hpr.1.le) hcos_nn

private lemma unitTuple_cyclicPrev_eq {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), 0 < ts k) (i : Fin n) :
    cumRad ts i = cumRad ts (cyclicPrev i) * tFull n ts (cyclicPrev i) ∧
      unitTuple θs ts (cyclicPrev i) =
        cumRad ts (cyclicPrev i) • unitDir (cumAngle θs i - thetaFull n θs (cyclicPrev i)) := by
  have hi_add : cyclicNext (cyclicPrev i) = i := cyclicNext_cyclicPrev i
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (cyclicPrev i).2) with hlt | heq
  · have hr := (cumRad_cyclicNext hn ht (cyclicPrev i)).1 hlt
    have ha := (cumAngle_cyclicNext hn θs (cyclicPrev i)).1 hlt
    rw [hi_add] at hr ha
    refine ⟨hr, ?_⟩
    rw [unitTuple_def, ha, add_sub_cancel_right]
  · have hr := (cumRad_cyclicNext hn ht (cyclicPrev i)).2 heq
    have ha := (cumAngle_cyclicNext hn θs (cyclicPrev i)).2 heq
    have hi0 : i = ⟨0, by omega⟩ := by
      conv_lhs => rw [← hi_add]
      ext
      rw [cyclicNext_val]
      simp [show ¬ (cyclicPrev i).1 + 1 < n by omega]
    have hr' : cumRad ts i = cumRad ts (cyclicPrev i) * tFull n ts (cyclicPrev i) := by
      rw [hr, hi0, cumRad_mk_zero]
    refine ⟨hr', ?_⟩
    rw [unitTuple_def,
      show cumAngle θs i - thetaFull n θs (cyclicPrev i) =
        cumAngle θs (cyclicPrev i) - 2 * Real.pi by
        rw [hi0, cumAngle_mk_zero] at *; linarith,
      unitDir_sub_two_pi]

private lemma inner_prev_le_self_on_left {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j))
    (i : Fin n) (hlt : thetaFull n θs (cyclicPrev i) < Real.pi)
    {δ' : ℝ} (hδ0 : -Real.pi / 2 ≤ δ') (hδ1 : δ' ≤ Real.pi / 2 - sectorBeta n θs ts i) :
    ⟪unitDir (cumAngle θs i - δ'), unitTuple θs ts (cyclicPrev i)⟫_ℝ ≤
      ⟪unitDir (cumAngle θs i - δ'), unitTuple θs ts i⟫_ℝ := by
  have hp := sniping_pair_params hn ht hsnipe (cyclicPrev i)
  have hti := tFull_pos ht (cyclicPrev i)
  have hRi := cumRad_pos ht (cyclicPrev i)
  have hpr := trig_alpha_beta_props (hθ (cyclicPrev i)) hlt hti hp.1 hp.2
  set D := Real.sqrt (1 + tFull n ts (cyclicPrev i) ^ 2 -
    2 * tFull n ts (cyclicPrev i) * Real.cos (thetaFull n θs (cyclicPrev i)))
  set β := betaAngle (thetaFull n θs (cyclicPrev i)) (tFull n ts (cyclicPrev i))
  have hβ_eq : sectorBeta n θs ts i = β := by
    rw [sectorBeta_def]; simp only [hlt, ↓reduceIte]; rfl
  have hcos_nn : 0 ≤ Real.cos (δ' + β) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hpr.2.2.1.1], by linarith [hδ1, hβ_eq]⟩
  obtain ⟨hr_eq, hprev_eq⟩ := unitTuple_cyclicPrev_eq hn ht i
  have hid : ⟪unitDir (cumAngle θs i - δ'),
      unitTuple θs ts i - unitTuple θs ts (cyclicPrev i)⟫_ℝ =
      cumRad ts (cyclicPrev i) * D * Real.cos (δ' + β) := by
    rw [inner_sub_right, unitTuple_def, hr_eq, hprev_eq, inner_smul_right, inner_smul_right,
      inner_unitDir_unitDir, inner_unitDir_unitDir,
      show cumAngle θs i - δ' - cumAngle θs i = -δ' by ring,
      show cumAngle θs i - δ' - (cumAngle θs i - thetaFull n θs (cyclicPrev i)) =
        thetaFull n θs (cyclicPrev i) - δ' by ring,
      Real.cos_neg, Real.cos_sub, Real.cos_add]
    have hcos_β := hpr.2.2.2.2.2.2.1
    have hsin_β := hpr.2.2.2.2.2.1
    have hD_pos := hpr.1
    rw [hcos_β, hsin_β]
    field_simp [hD_pos.ne']
    ring
  rw [← sub_nonneg, ← inner_sub_right, hid]
  exact mul_nonneg (mul_nonneg hRi.le hpr.1.le) hcos_nn

private lemma inner_le_on_clockwise_side {n : ℕ} {θs ts : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j))
    {i k : Fin n} (hik : k ≠ i) {γ δ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi / 2)
    (hk_eq : unitTuple θs ts k = cumRad ts k • unitDir (cumAngle θs i - γ)) :
    ⟪unitDir (cumAngle θs i + δ), unitTuple θs ts k⟫_ℝ ≤
      ⟪unitDir (cumAngle θs i + δ), unitTuple θs ts i⟫_ℝ := by
  have h2in := two_mul_inner_lt_norm_sq_of_dist_gt
    ((le_max_right _ _).trans_lt (hsnipe i k hik.symm))
  have hRi := cumRad_pos ht i
  have hRk := cumRad_pos ht k
  have hnorm_i := norm_unitTuple (θs := θs) ht i
  have hin_ik : ⟪unitTuple θs ts i, unitTuple θs ts k⟫_ℝ =
      cumRad ts i * cumRad ts k * Real.cos γ := by
    rw [unitTuple_def, hk_eq, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, inner_unitDir_unitDir, show cumAngle θs i - (cumAngle θs i - γ) = γ by ring]
    ring
  have hcoeff1 : 0 ≤ cumRad ts i - cumRad ts k * Real.cos γ := by
    rw [hin_ik, hnorm_i] at h2in
    have hmul : cumRad ts i * (cumRad ts i - cumRad ts k * Real.cos γ) > 0 := by nlinarith
    exact (pos_of_mul_pos_right hmul hRi.le).le
  have hcoeff2 : 0 ≤ cumRad ts k * Real.sin γ :=
    mul_nonneg hRk.le (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ).le
  have hcosδ : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδπ⟩
  have hsinδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  rw [← sub_nonneg, ← inner_sub_right, unitTuple_def, hk_eq, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_unitDir_unitDir, inner_unitDir_unitDir,
    show cumAngle θs i + δ - cumAngle θs i = δ by ring,
    show cumAngle θs i + δ - (cumAngle θs i - γ) = δ + γ by ring, Real.cos_add]
  have hid : cumRad ts i * Real.cos δ - cumRad ts k * (Real.cos δ * Real.cos γ -
      Real.sin δ * Real.sin γ) =
      (cumRad ts i - cumRad ts k * Real.cos γ) * Real.cos δ +
        (cumRad ts k * Real.sin γ) * Real.sin δ := by ring
  rw [hid]
  exact add_nonneg (mul_nonneg hcoeff1 hcosδ) (mul_nonneg hcoeff2 hsinδ)

private lemma inner_le_on_ccw_side {n : ℕ} {θs ts : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j))
    {i k : Fin n} (hik : k ≠ i) {γ δ' : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hδ0 : 0 ≤ δ') (hδπ : δ' ≤ Real.pi / 2)
    (hk_eq : unitTuple θs ts k = cumRad ts k • unitDir (cumAngle θs i + γ)) :
    ⟪unitDir (cumAngle θs i - δ'), unitTuple θs ts k⟫_ℝ ≤
      ⟪unitDir (cumAngle θs i - δ'), unitTuple θs ts i⟫_ℝ := by
  have h2in := two_mul_inner_lt_norm_sq_of_dist_gt
    ((le_max_right _ _).trans_lt (hsnipe i k hik.symm))
  have hRi := cumRad_pos ht i
  have hRk := cumRad_pos ht k
  have hnorm_i := norm_unitTuple (θs := θs) ht i
  have hin_ik : ⟪unitTuple θs ts i, unitTuple θs ts k⟫_ℝ =
      cumRad ts i * cumRad ts k * Real.cos γ := by
    rw [unitTuple_def, hk_eq, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, inner_unitDir_unitDir,
      show cumAngle θs i - (cumAngle θs i + γ) = -γ by ring, Real.cos_neg]
    ring
  have hcoeff1 : 0 ≤ cumRad ts i - cumRad ts k * Real.cos γ := by
    rw [hin_ik, hnorm_i] at h2in
    have hmul : cumRad ts i * (cumRad ts i - cumRad ts k * Real.cos γ) > 0 := by nlinarith
    exact (pos_of_mul_pos_right hmul hRi.le).le
  have hcoeff2 : 0 ≤ cumRad ts k * Real.sin γ :=
    mul_nonneg hRk.le (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ).le
  have hcosδ : 0 ≤ Real.cos δ' := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδπ⟩
  have hsinδ : 0 ≤ Real.sin δ' := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  rw [← sub_nonneg, ← inner_sub_right, unitTuple_def, hk_eq, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_unitDir_unitDir, inner_unitDir_unitDir,
    show cumAngle θs i - δ' - cumAngle θs i = -δ' by ring,
    show cumAngle θs i - δ' - (cumAngle θs i + γ) = -(δ' + γ) by ring,
    Real.cos_neg, Real.cos_neg, Real.cos_add]
  have hid : cumRad ts i * Real.cos δ' - cumRad ts k * (Real.cos δ' * Real.cos γ -
      Real.sin δ' * Real.sin γ) =
      (cumRad ts i - cumRad ts k * Real.cos γ) * Real.cos δ' +
        (cumRad ts k * Real.sin γ) * Real.sin δ' := by ring
  rw [hid]
  exact add_nonneg (mul_nonneg hcoeff1 hcosδ) (mul_nonneg hcoeff2 hsinδ)

private lemma inner_le_on_sector {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j))
    (i : Fin n) {φ : ℝ}
    (hlo : cumAngle θs i - Real.pi / 2 + sectorBeta n θs ts i ≤ φ)
    (hhi : φ ≤ cumAngle θs i + Real.pi / 2 - sectorAlpha n θs ts i) (k : Fin n) :
    ⟪unitDir φ, unitTuple θs ts k⟫_ℝ ≤ ⟪unitDir φ, unitTuple θs ts i⟫_ℝ := by
  by_cases hki : k = i
  · subst hki; exact le_rfl
  have hcut := sector_cutoffs_mem_Ico hn hθ ht hsnipe i
  have hi_nn : 0 ≤ ⟪unitDir φ, unitTuple θs ts i⟫_ℝ := by
    rw [unitTuple_def, inner_smul_right, inner_unitDir_unitDir]
    refine mul_nonneg (cumRad_pos ht i).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [hcut.2.1]
    · linarith [hcut.1.1]
  have hccw := ccwAngle_mem_Ioo hn hθ hki
  have hsb := ccwAngle_strict_bounds hn hθ hki
  have hRi := cumRad_pos ht i
  have hRk := cumRad_pos ht k
  by_cases hside : cumAngle θs i ≤ φ
  · set δ := φ - cumAngle θs i
    have hφ_eq : φ = cumAngle θs i + δ := by ring
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hside
    have hδπ : δ ≤ Real.pi / 2 - sectorAlpha n θs ts i := by linarith
    have hδ_half : δ ≤ Real.pi / 2 := by linarith [hcut.1.1]
    rw [hφ_eq]
    rcases lt_trichotomy (ccwAngle n θs i k) Real.pi with hΔ_lt | hΔ_eq | hΔ_gt
    · have hθi_lt : thetaFull n θs i < Real.pi := lt_of_le_of_lt hsb.1 hΔ_lt
      have hadj := inner_next_le_self_on_right hn hθ ht hsnipe i hθi_lt
        (by linarith [Real.pi_pos]) hδπ
      by_cases hk1 : k = cyclicNext i
      · subst hk1; exact hadj
      · have hα_lt : thetaFull n θs i < ccwAngle n θs i k := hsb.2.1 hk1
        have hRk1 : 0 < cumRad ts i * tFull n ts i := mul_pos hRi (tFull_pos ht i)
        have hk_eq : unitTuple θs ts k =
            cumRad ts k • unitDir (cumAngle θs i + ccwAngle n θs i k) := by
          rw [unitTuple_def, unitDir_cumAngle_add_ccwAngle]
        obtain ⟨a, b, ha, hb, hcone⟩ := exists_cone_of_angles hRi hRk1 hRk (hθ i) hα_lt hΔ_lt
        rw [← unitTuple_def, ← unitTuple_cyclicNext hn θs ht i, ← hk_eq] at hcone
        have hne_next : unitTuple θs ts (cyclicNext i) ≠ 0 := by
          rw [unitTuple_cyclicNext hn θs ht i]
          exact smul_ne_zero hRk1.ne' (unitDir_ne_zero _)
        have hne_k1 : cyclicNext i ≠ k := fun h ↦ hk1 h.symm
        have h2ab := two_lt_add_of_sniping_cone ha hb hne_next hcone
          (by rw [dist_comm]
              exact (le_max_left _ _).trans_lt (hsnipe i (cyclicNext i) (cyclicNext_ne hn i).symm))
          ((le_max_right _ _).trans_lt (hsnipe (cyclicNext i) k hne_k1))
        exact inner_le_of_cone ha hb h2ab hcone (by simpa [hφ_eq] using hi_nn) hadj
    · have hk_eq : unitTuple θs ts k =
          cumRad ts k • unitDir (cumAngle θs i + Real.pi) := by
        rw [unitTuple_def, ← hΔ_eq, unitDir_cumAngle_add_ccwAngle]
      rw [hk_eq, inner_smul_right, inner_unitDir_unitDir,
        show cumAngle θs i + δ - (cumAngle θs i + Real.pi) = δ - Real.pi by ring,
        Real.cos_sub_pi]
      have hcos_nn : 0 ≤ Real.cos δ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_half⟩
      have hk_nonpos : cumRad ts k * (-Real.cos δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hRk.le (neg_nonpos.mpr hcos_nn)
      exact hk_nonpos.trans (by simpa [hφ_eq] using hi_nn)
    · have hγ0 : 0 < 2 * Real.pi - ccwAngle n θs i k := by linarith [hccw.2]
      have hγπ : 2 * Real.pi - ccwAngle n θs i k < Real.pi := by linarith
      have hk_eq : unitTuple θs ts k =
          cumRad ts k • unitDir (cumAngle θs i - (2 * Real.pi - ccwAngle n θs i k)) := by
        rw [unitTuple_def, unitDir_cumAngle_sub_two_pi_sub_ccwAngle]
      exact inner_le_on_clockwise_side ht hsnipe hki hγ0 hγπ hδ0 hδ_half hk_eq
  · push Not at hside
    set δ' := cumAngle θs i - φ
    have hφ_eq : φ = cumAngle θs i - δ' := by ring
    have hδ0 : 0 ≤ δ' := by linarith
    have hδπ : δ' ≤ Real.pi / 2 - sectorBeta n θs ts i := by linarith
    have hδ_half : δ' ≤ Real.pi / 2 := by linarith [hcut.2.1]
    rw [hφ_eq]
    set Γ := 2 * Real.pi - ccwAngle n θs i k
    rcases lt_trichotomy Γ Real.pi with hΓ_lt | hΓ_eq | hΓ_gt
    · have hθprev_lt : thetaFull n θs (cyclicPrev i) < Real.pi := lt_of_le_of_lt hsb.2.2.1 hΓ_lt
      have hadj := inner_prev_le_self_on_left hn hθ ht hsnipe i hθprev_lt
        (by linarith [Real.pi_pos]) hδπ
      by_cases hk1 : k = cyclicPrev i
      · subst hk1; exact hadj
      · have hβ_lt : thetaFull n θs (cyclicPrev i) < Γ := hsb.2.2.2 hk1
        have hRm := cumRad_pos ht (cyclicPrev i)
        have hk_eq : unitTuple θs ts k =
            cumRad ts k • unitDir (cumAngle θs i - Γ) := by
          rw [unitTuple_def, unitDir_cumAngle_sub_two_pi_sub_ccwAngle]
        obtain ⟨a, b, ha, hb, hcone⟩ :=
          exists_cone_of_neg_angles hRi hRm hRk (hθ (cyclicPrev i)) hβ_lt hΓ_lt
        have hprev := (unitTuple_cyclicPrev_eq hn (θs := θs) ht i).2
        rw [← unitTuple_def, ← hprev, ← hk_eq] at hcone
        have hne_prev : unitTuple θs ts (cyclicPrev i) ≠ 0 := by
          rw [unitTuple_def]
          exact smul_ne_zero hRm.ne' (unitDir_ne_zero _)
        have hne_k1 : cyclicPrev i ≠ k := fun h ↦ hk1 h.symm
        have h2ab := two_lt_add_of_sniping_cone ha hb hne_prev hcone
          (by rw [dist_comm]
              exact (le_max_left _ _).trans_lt (hsnipe i (cyclicPrev i) (cyclicPrev_ne hn i).symm))
          ((le_max_right _ _).trans_lt (hsnipe (cyclicPrev i) k hne_k1))
        exact inner_le_of_cone ha hb h2ab hcone (by simpa [hφ_eq] using hi_nn) hadj
    · have hk_eq : unitTuple θs ts k =
          cumRad ts k • unitDir (cumAngle θs i - Real.pi) := by
        rw [unitTuple_def, ← hΓ_eq, unitDir_cumAngle_sub_two_pi_sub_ccwAngle]
      rw [hk_eq, inner_smul_right, inner_unitDir_unitDir,
        show cumAngle θs i - δ' - (cumAngle θs i - Real.pi) = Real.pi - δ' by ring,
        Real.cos_pi_sub]
      have hcos_nn : 0 ≤ Real.cos δ' :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_half⟩
      have hk_nonpos : cumRad ts k * (-Real.cos δ') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hRk.le (neg_nonpos.mpr hcos_nn)
      exact hk_nonpos.trans (by simpa [hφ_eq] using hi_nn)
    · have hΔ0 : 0 < ccwAngle n θs i k := hccw.1
      have hΔπ : ccwAngle n θs i k < Real.pi := by linarith
      have hk_eq : unitTuple θs ts k =
          cumRad ts k • unitDir (cumAngle θs i + ccwAngle n θs i k) := by
        rw [unitTuple_def, unitDir_cumAngle_add_ccwAngle]
      exact inner_le_on_ccw_side ht hsnipe hki hΔ0 hΔπ hδ0 hδ_half hk_eq

private lemma maxRayBound_eq_on_sector {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j))
    (i : Fin n) {φ : ℝ}
    (hlo : cumAngle θs i - Real.pi / 2 + sectorBeta n θs ts i ≤ φ)
    (hhi : φ ≤ cumAngle θs i + Real.pi / 2 - sectorAlpha n θs ts i) :
    maxRayBound (unitTuple θs ts) φ =
      2 * cumRad ts i * Real.cos (φ - cumAngle θs i) := by
  have hcut := sector_cutoffs_mem_Ico hn hθ ht hsnipe i
  have hcos_nn : 0 ≤ Real.cos (φ - cumAngle θs i) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hcut.2.1], by linarith [hcut.1.1]⟩
  have hr_eq : 2 * ⟪unitDir φ, unitTuple θs ts i⟫_ℝ =
      2 * cumRad ts i * Real.cos (φ - cumAngle θs i) := by
    rw [unitTuple_def, inner_smul_right, inner_unitDir_unitDir]
    ring
  have hr_nn : 0 ≤ 2 * cumRad ts i * Real.cos (φ - cumAngle θs i) :=
    mul_nonneg (mul_nonneg zero_le_two (cumRad_pos ht i).le) hcos_nn
  refine le_antisymm ?_ ?_
  · refine maxRayBound_le (unitTuple θs ts) φ _ hr_nn fun k ↦ ?_
    rw [← hr_eq]
    exact mul_le_mul_of_nonneg_left (inner_le_on_sector hn hθ ht hsnipe i hlo hhi k) zero_le_two
  · rw [← hr_eq]
    exact two_mul_inner_le_maxRayBound (unitTuple θs ts) φ i

private lemma maxRayBound_eq_zero_on_gap {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (i : Fin n) (hge : Real.pi ≤ thetaFull n θs i) {φ : ℝ}
    (hlo : cumAngle θs i + Real.pi / 2 ≤ φ)
    (hhi : φ ≤ cumAngle θs i + thetaFull n θs i - Real.pi / 2) :
    maxRayBound (unitTuple θs ts) φ = 0 := by
  refine le_antisymm ?_ (maxRayBound_nonneg _ _)
  refine maxRayBound_le (unitTuple θs ts) φ 0 le_rfl fun k ↦ ?_
  have hθ_lt : thetaFull n θs i < 2 * Real.pi := by
    have hsum := sum_thetaFull (by omega : 0 < n) θs
    have hne := cyclicNext_ne hn i
    have hle : thetaFull n θs i + thetaFull n θs (cyclicNext i) ≤
        ∑ j : Fin n, thetaFull n θs j := by
      have hsub : ({i, cyclicNext i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ (hθ j).le)
      rwa [Finset.sum_pair hne.symm] at h
    linarith [hθ (cyclicNext i)]
  by_cases hki : k = i
  · rcases hki with rfl
    rw [unitTuple_def, inner_smul_right, inner_unitDir_unitDir]
    have hcos_le : Real.cos (φ - cumAngle θs k) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (mul_nonpos_of_nonneg_of_nonpos (cumRad_pos ht k).le hcos_le)
  · have hsb := ccwAngle_strict_bounds hn hθ hki
    have hccw := ccwAngle_mem_Ioo hn hθ hki
    have hk_eq : unitTuple θs ts k =
        cumRad ts k • unitDir (cumAngle θs i + ccwAngle n θs i k) := by
      rw [unitTuple_def, unitDir_cumAngle_add_ccwAngle]
    rw [hk_eq, inner_smul_right, inner_unitDir_unitDir,
      ← Real.cos_neg, show -(φ - (cumAngle θs i + ccwAngle n θs i k)) =
        cumAngle θs i + ccwAngle n θs i k - φ by ring]
    have hcos_le : Real.cos (cumAngle θs i + ccwAngle n θs i k - φ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hsb.1]) (by linarith [hccw.2])
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (mul_nonpos_of_nonneg_of_nonpos (cumRad_pos ht k).le hcos_le)

private lemma integral_cos_sq_sector (R α β : ℝ) :
    ∫ φ in (-Real.pi / 2 + β)..(Real.pi / 2 - α), (2 * R * Real.cos φ) ^ 2 / 2 =
      (Real.pi - α - β + Real.cos α * Real.sin α + Real.cos β * Real.sin β) * R ^ 2 := by
  have hfun : (fun φ : ℝ ↦ (2 * R * Real.cos φ) ^ 2 / 2) =
      fun φ ↦ R ^ 2 * (1 + Real.cos (2 * φ)) := by
    ext φ
    rw [Real.cos_two_mul]
    have h := Real.cos_sq_add_sin_sq φ
    nlinarith
  have hadd : ∫ φ in (-Real.pi / 2 + β)..(Real.pi / 2 - α), (1 + Real.cos (2 * φ)) =
      (∫ φ in (-Real.pi / 2 + β)..(Real.pi / 2 - α), (1 : ℝ)) +
        ∫ φ in (-Real.pi / 2 + β)..(Real.pi / 2 - α), Real.cos (2 * φ) :=
    intervalIntegral.integral_add intervalIntegrable_const
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  have hcomp : ∫ φ in (-Real.pi / 2 + β)..(Real.pi / 2 - α), Real.cos (2 * φ) =
      (Real.sin (2 * (Real.pi / 2 - α)) - Real.sin (2 * (-Real.pi / 2 + β))) / 2 := by
    have h := intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) two_ne_zero
      (a := -Real.pi / 2 + β) (b := Real.pi / 2 - α)
    rw [integral_cos, smul_eq_mul] at h
    linarith
  rw [hfun, intervalIntegral.integral_const_mul, hadd, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, hcomp, show 2 * (Real.pi / 2 - α) = Real.pi - 2 * α by ring,
    show 2 * (-Real.pi / 2 + β) = -(Real.pi - 2 * β) by ring,
    Real.sin_pi_sub, Real.sin_neg, Real.sin_pi_sub, Real.sin_two_mul, Real.sin_two_mul]
  ring

private lemma sum_range_eq_sum_fin (n : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, g m = ∑ i : Fin n, g i.1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Fin.sum_univ_castSucc, ih]
    rfl

end CyclicSector

/-! ### Section 3: Closed-Form `W_n`, Domain Condition, and `n = 2` Benchmark -/

section MainTheorems

/-- **Exact closed-form `W_n` theorem** in the pairwise sniping domain (valid for all `n ≥ 2` and
all angle/radius tuples satisfying `0 < thetaFull n θs i`, `0 < ts k`, and pairwise
`max ‖r_i‖ ‖r_j‖ < dist r_i r_j`). -/
theorem diskUnionUnitArea_eq_closedFormW {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j)) :
    diskUnionUnitArea θs ts = closedFormW n θs ts := by
  let r := unitTuple θs ts
  let f : ℝ → ℝ := fun φ ↦ (maxRayBound r φ) ^ 2 / 2
  have hf_cont : Continuous f := ((continuous_maxRayBound r).pow 2).div_const 2
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    hf_cont.intervalIntegrable a b
  let psiExt : ℕ → ℝ := fun m ↦ if h : m < n then cumAngle θs ⟨m, h⟩ else 2 * Real.pi
  let αExt : ℕ → ℝ := fun m ↦ if h : m < n then sectorAlpha n θs ts ⟨m, h⟩ else 0
  let βExt : ℕ → ℝ := fun m ↦
    if h : m < n then sectorBeta n θs ts ⟨m, h⟩ else sectorBeta n θs ts ⟨0, by omega⟩
  let lExt : ℕ → ℝ := fun m ↦ psiExt m - Real.pi / 2 + βExt m
  let uExt : ℕ → ℝ := fun m ↦ psiExt m + Real.pi / 2 - αExt m
  have hpsi_lt : ∀ m (hm : m < n), psiExt m = cumAngle θs ⟨m, hm⟩ := fun m hm ↦ by
    dsimp only [psiExt]; split_ifs; rfl
  have hpsi_ge : ∀ m, ¬ m < n → psiExt m = 2 * Real.pi := fun m hm ↦ by
    dsimp only [psiExt]; split_ifs; rfl
  have hα_lt : ∀ m (hm : m < n), αExt m = sectorAlpha n θs ts ⟨m, hm⟩ := fun m hm ↦ by
    dsimp only [αExt]; split_ifs; rfl
  have hβ_lt : ∀ m (hm : m < n), βExt m = sectorBeta n θs ts ⟨m, hm⟩ := fun m hm ↦ by
    dsimp only [βExt]; split_ifs; rfl
  have hβ_ge : ∀ m, ¬ m < n → βExt m = sectorBeta n θs ts ⟨0, by omega⟩ := fun m hm ↦ by
    dsimp only [βExt]; split_ifs; rfl
  have hpsi_step : ∀ m : ℕ, (hm : m < n) →
      psiExt (m + 1) = psiExt m + thetaFull n θs ⟨m, hm⟩ := by
    intro m hm
    rw [hpsi_lt m hm]
    by_cases hm1 : m + 1 < n
    · rw [hpsi_lt (m + 1) hm1]
      have hsucc : cyclicNext (⟨m, hm⟩ : Fin n) = ⟨m + 1, hm1⟩ := by
        ext; rw [cyclicNext_val]; simp [hm1]
      rw [← hsucc]
      exact (cumAngle_cyclicNext hn θs ⟨m, hm⟩).1 hm1
    · have hm_eq : m + 1 = n := by omega
      rw [hpsi_ge (m + 1) hm1]
      exact ((cumAngle_cyclicNext hn θs ⟨m, hm⟩).2 hm_eq).symm
  have hgap_zero : ∀ m : ℕ, (hm : m < n) →
      uExt m ≤ lExt (m + 1) ∧ ∫ φ in (uExt m)..(lExt (m + 1)), f φ = 0 := by
    intro m hm
    have hstep := hpsi_step m hm
    have hidx : cyclicPrev (cyclicNext (⟨m, hm⟩ : Fin n)) = ⟨m, hm⟩ := cyclicPrev_cyclicNext _
    have hβ_next : βExt (m + 1) =
        if thetaFull n θs ⟨m, hm⟩ < Real.pi then
          betaAngle (thetaFull n θs ⟨m, hm⟩) (tFull n ts ⟨m, hm⟩)
        else 0 := by
      by_cases hm1 : m + 1 < n
      · have hsucc : cyclicNext (⟨m, hm⟩ : Fin n) = ⟨m + 1, hm1⟩ := by
          ext; rw [cyclicNext_val]; simp [hm1]
        rw [hβ_lt (m + 1) hm1, sectorBeta_def, ← hsucc, hidx]
      · have hsucc0 : cyclicNext (⟨m, hm⟩ : Fin n) = ⟨0, by omega⟩ := by
          ext; rw [cyclicNext_val]; simp [hm1]
        rw [hβ_ge (m + 1) hm1, sectorBeta_def, ← hsucc0, hidx]
    by_cases hlt : thetaFull n θs ⟨m, hm⟩ < Real.pi
    · have hp := sniping_pair_params hn ht hsnipe ⟨m, hm⟩
      have hpr := trig_alpha_beta_props (hθ ⟨m, hm⟩) hlt (tFull_pos ht ⟨m, hm⟩) hp.1 hp.2
      have hu_eq : uExt m = lExt (m + 1) := by
        dsimp only [uExt, lExt]
        rw [hα_lt m hm, sectorAlpha_def, hβ_next, hstep]
        simp only [hlt, ↓reduceIte]
        linarith [hpr.2.2.2.2.2.2.2]
      rw [hu_eq, intervalIntegral.integral_same]
      exact ⟨le_rfl, rfl⟩
    · have hge : Real.pi ≤ thetaFull n θs ⟨m, hm⟩ := not_lt.mp hlt
      have hu_eq : uExt m = cumAngle θs ⟨m, hm⟩ + Real.pi / 2 := by
        dsimp only [uExt]
        rw [hpsi_lt m hm, hα_lt m hm, sectorAlpha_def]
        simp only [hlt, ↓reduceIte]
        ring
      have hl_eq : lExt (m + 1) = cumAngle θs ⟨m, hm⟩ + thetaFull n θs ⟨m, hm⟩ - Real.pi / 2 := by
        dsimp only [lExt]
        rw [hstep, hpsi_lt m hm, hβ_next]
        simp only [hlt, ↓reduceIte]
        ring
      have hle : uExt m ≤ lExt (m + 1) := by linarith
      refine ⟨hle, ?_⟩
      have hcongr : ∫ φ in (uExt m)..(lExt (m + 1)), f φ =
          ∫ φ in (uExt m)..(lExt (m + 1)), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
        rw [Set.uIcc_of_le hle, Set.mem_Icc] at hφ
        dsimp only [f]
        rw [maxRayBound_eq_zero_on_gap hn hθ ht ⟨m, hm⟩ hge (by linarith [hφ.1])
          (by linarith [hφ.2])]
        ring
      rw [hcongr, intervalIntegral.integral_zero]
  have hind : ∀ k : ℕ, k ≤ n →
      ∫ φ in (lExt 0)..(lExt k), f φ =
        ∑ m ∈ Finset.range k, ∫ φ in (lExt m)..(uExt m), f φ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := by omega
      have h1 : ∫ φ in (lExt 0)..(lExt (k + 1)), f φ =
          (∫ φ in (lExt 0)..(lExt k), f φ) + ∫ φ in (lExt k)..(lExt (k + 1)), f φ :=
        (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
      have h2 : ∫ φ in (lExt k)..(lExt (k + 1)), f φ =
          (∫ φ in (lExt k)..(uExt k), f φ) + ∫ φ in (uExt k)..(lExt (k + 1)), f φ :=
        (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
      rw [h1, h2, (hgap_zero k hk').2, add_zero, ih hk'.le, Finset.sum_range_succ]
  have hl_n : lExt n = lExt 0 + 2 * Real.pi := by
    dsimp only [lExt]
    rw [hpsi_ge n (lt_irrefl n), hpsi_lt 0 (by omega), cumAngle_mk_zero,
      hβ_ge n (lt_irrefl n), hβ_lt 0 (by omega)]
    ring
  rw [diskUnionUnitArea_def, diskUnionVol_eq_integral_shift r (lExt 0), ← hl_n, hind n le_rfl,
    sum_range_eq_sum_fin n (fun m ↦ ∫ φ in (lExt m)..(uExt m), f φ), closedFormW_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hl_eq : lExt i.1 = cumAngle θs i - Real.pi / 2 + sectorBeta n θs ts i := by
    dsimp only [lExt]
    rw [hpsi_lt i.1 i.2, hβ_lt i.1 i.2]
  have hu_eq : uExt i.1 = cumAngle θs i + Real.pi / 2 - sectorAlpha n θs ts i := by
    dsimp only [uExt]
    rw [hpsi_lt i.1 i.2, hα_lt i.1 i.2]
  have hcut := sector_cutoffs_mem_Ico hn hθ ht hsnipe i
  have hlu : lExt i.1 ≤ uExt i.1 := by linarith [hcut.1.2, hcut.2.2]
  have hcongr : ∫ φ in (lExt i.1)..(uExt i.1), f φ =
      ∫ φ in (lExt i.1)..(uExt i.1),
        (2 * cumRad ts i * Real.cos (φ - cumAngle θs i)) ^ 2 / 2 := by
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le hlu, Set.mem_Icc] at hφ
    dsimp only [f]
    rw [maxRayBound_eq_on_sector hn hθ ht hsnipe i (by linarith [hφ.1]) (by linarith [hφ.2])]
  rw [hcongr, hl_eq, hu_eq]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun φ ↦ (2 * cumRad ts i * Real.cos φ) ^ 2 / 2) (cumAngle θs i)
    (a := cumAngle θs i - Real.pi / 2 + sectorBeta n θs ts i)
    (b := cumAngle θs i + Real.pi / 2 - sectorAlpha n θs ts i)
  have ha_eq : (cumAngle θs i - Real.pi / 2 + sectorBeta n θs ts i) - cumAngle θs i =
      -Real.pi / 2 + sectorBeta n θs ts i := by ring
  have hb_eq : (cumAngle θs i + Real.pi / 2 - sectorAlpha n θs ts i) - cumAngle θs i =
      Real.pi / 2 - sectorAlpha n θs ts i := by ring
  rw [ha_eq, hb_eq] at hshift
  rw [hshift, integral_cos_sq_sector]

/-- Any tuple `(θs, ts)` satisfying the parameter-domain constraints of the change of variables
satisfies the pairwise sniping condition `max ‖r_i‖ ‖r_j‖ < dist (r_i) (r_j)`. -/
theorem sniping_of_mem_domain {n : ℕ} (hn : 2 ≤ n) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, thetaFull n θs i ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hs : ∀ i : Fin n,
      (thetaFull n θs i ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
        Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3)) →
      tFull n ts i ∈
        Set.Ioo (2 * Real.cos (thetaFull n θs i)) (1 / (2 * Real.cos (thetaFull n θs i)))) :
    ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j) := by
  have hθ_pos : ∀ m : Fin n, 0 < thetaFull n θs m := fun m ↦
    lt_trans (by positivity) (hθ m).1
  have hadj_snipe : ∀ m : Fin n,
      max ‖unitTuple θs ts m‖ ‖unitTuple θs ts (cyclicNext m)‖ <
        dist (unitTuple θs ts m) (unitTuple θs ts (cyclicNext m)) := by
    intro m
    have hRm := cumRad_pos ht m
    have htm := tFull_pos ht m
    have hnorm_m : ‖unitTuple θs ts m‖ = cumRad ts m := norm_unitTuple ht m
    have hnorm_n : ‖unitTuple θs ts (cyclicNext m)‖ = cumRad ts m * tFull n ts m := by
      rw [unitTuple_cyclicNext hn θs ht m, norm_smul, Real.norm_of_nonneg (mul_pos hRm htm).le,
        norm_unitDir, mul_one]
    have hdist_sq : dist (unitTuple θs ts m) (unitTuple θs ts (cyclicNext m)) ^ 2 =
        cumRad ts m ^ 2 *
          (1 + tFull n ts m ^ 2 - 2 * tFull n ts m * Real.cos (thetaFull n θs m)) := by
      rw [dist_eq_norm, norm_sub_sq_real, hnorm_m, hnorm_n, unitTuple_def,
        unitTuple_cyclicNext hn θs ht m, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, inner_unitDir_unitDir,
        show cumAngle θs m - (cumAngle θs m + thetaFull n θs m) = -thetaFull n θs m by ring,
        Real.cos_neg]
      ring
    have hq_gt : max 1 (tFull n ts m ^ 2) <
        1 + tFull n ts m ^ 2 - 2 * tFull n ts m * Real.cos (thetaFull n θs m) := by
      by_cases hcos : Real.cos (thetaFull n θs m) ≤ 0
      · have h2 : 0 ≤ -(2 * tFull n ts m * Real.cos (thetaFull n θs m)) :=
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two htm.le) hcos)
        refine max_lt (by linarith [sq_pos_of_pos htm]) (by linarith)
      · push Not at hcos
        have hm_mem : thetaFull n θs m ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
            Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3) := by
          rcases hθ m with ⟨hlo, hhi⟩
          by_cases hmid : thetaFull n θs m < Real.pi / 2
          · exact Or.inl ⟨hlo, hmid⟩
          · push Not at hmid
            by_cases hmid2 : thetaFull n θs m ≤ 3 * Real.pi / 2
            · exfalso
              have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le hmid (by linarith)
              linarith
            · push Not at hmid2
              exact Or.inr ⟨hmid2, hhi⟩
        have htm_mem := hs m hm_mem
        have hlt1 : 2 * tFull n ts m * Real.cos (thetaFull n θs m) < 1 := by
          have := (lt_div_iff₀ (mul_pos zero_lt_two hcos)).mp htm_mem.2
          linarith
        have hlt2 : 2 * tFull n ts m * Real.cos (thetaFull n θs m) < tFull n ts m ^ 2 := by
          have h1 := htm_mem.1
          nlinarith [htm]
        exact max_lt (by linarith) (by linarith)
    have hsq_lt : max ‖unitTuple θs ts m‖ ‖unitTuple θs ts (cyclicNext m)‖ ^ 2 <
        dist (unitTuple θs ts m) (unitTuple θs ts (cyclicNext m)) ^ 2 := by
      rw [hnorm_m, hnorm_n, hdist_sq]
      have hmax_sq : max (cumRad ts m) (cumRad ts m * tFull n ts m) ^ 2 =
          cumRad ts m ^ 2 * max 1 (tFull n ts m ^ 2) := by
        rcases le_total (cumRad ts m) (cumRad ts m * tFull n ts m) with h | h
        · rw [max_eq_right h, max_eq_right (by
            have : 1 ≤ tFull n ts m := le_of_mul_le_mul_left (by simpa using h) hRm
            nlinarith)]
          ring
        · rw [max_eq_left h, max_eq_left (by
            have : tFull n ts m ≤ 1 := le_of_mul_le_mul_left (by simpa using h) hRm
            nlinarith [htm])]
          ring
      rw [hmax_sq]
      exact mul_lt_mul_of_pos_left hq_gt (sq_pos_of_pos hRm)
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq_lt
  have hsum2 : ∀ a b : Fin n, b ≠ a → b ≠ cyclicNext a →
      thetaFull n θs a + thetaFull n θs (cyclicNext a) ≤ ccwAngle n θs a b := by
    intro a b hba hb1
    rw [ccwAngle_eq_thetaFull_add hn θs hba]
    linarith [(ccwAngle_strict_bounds hn hθ_pos hb1).1]
  intro i j hij
  by_cases hj1 : j = cyclicNext i
  · subst hj1; exact hadj_snipe i
  by_cases hi1 : i = cyclicNext j
  · subst hi1; rw [max_comm, dist_comm]; exact hadj_snipe j
  have hlo : 2 * Real.pi / 3 < ccwAngle n θs i j := by
    have := hsum2 i j hij.symm hj1
    linarith [(hθ i).1, (hθ (cyclicNext i)).1]
  have hhi : ccwAngle n θs i j < 4 * Real.pi / 3 := by
    have h2 := hsum2 j i hij hi1
    have hsym := ccwAngle_add_ccwAngle_symm θs hij.symm
    linarith [(hθ j).1, (hθ (cyclicNext j)).1]
  have hcos_neg : Real.cos (ccwAngle n θs i j) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hRi := cumRad_pos ht i
  have hRj := cumRad_pos ht j
  have hnorm_i := norm_unitTuple (θs := θs) ht i
  have hnorm_j := norm_unitTuple (θs := θs) ht j
  have hin : ⟪unitTuple θs ts i, unitTuple θs ts j⟫_ℝ =
      cumRad ts i * cumRad ts j * Real.cos (ccwAngle n θs i j) := by
    conv_rhs => rw [← Real.cos_neg]
    rw [unitTuple_def, show unitTuple θs ts j =
        cumRad ts j • unitDir (cumAngle θs i + ccwAngle n θs i j) from by
      rw [unitTuple_def, unitDir_cumAngle_add_ccwAngle]]
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      inner_unitDir_unitDir, show cumAngle θs i - (cumAngle θs i + ccwAngle n θs i j) =
        -ccwAngle n θs i j by ring]
    ring
  have hdist_sq : dist (unitTuple θs ts i) (unitTuple θs ts j) ^ 2 =
      cumRad ts i ^ 2 + cumRad ts j ^ 2 -
        2 * cumRad ts i * cumRad ts j * Real.cos (ccwAngle n θs i j) := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm_i, hnorm_j, hin]
    ring
  have hsq_lt : max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ ^ 2 <
      dist (unitTuple θs ts i) (unitTuple θs ts j) ^ 2 := by
    rw [hnorm_i, hnorm_j, hdist_sq]
    have h2pos : 0 < -(2 * cumRad ts i * cumRad ts j * Real.cos (ccwAngle n θs i j)) := by
      have : 2 * cumRad ts i * cumRad ts j * Real.cos (ccwAngle n θs i j) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (mul_pos zero_lt_two hRi) hRj) hcos_neg
      linarith
    rcases le_total (cumRad ts i) (cumRad ts j) with h | h
    · rw [max_eq_right h]; nlinarith [sq_pos_of_pos hRi]
    · rw [max_eq_left h]; nlinarith [sq_pos_of_pos hRj]
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq_lt

/-- Exact closed-form `W_n` theorem under the explicit parameter-domain constraints of the
change of variables (`2 ≤ n`). -/
theorem diskUnionUnitArea_eq_closedFormW_of_mem_domain {n : ℕ} (hn : 2 ≤ n)
    {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, thetaFull n θs i ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hs : ∀ i : Fin n,
      (thetaFull n θs i ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
        Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3)) →
      tFull n ts i ∈
        Set.Ioo (2 * Real.cos (thetaFull n θs i)) (1 / (2 * Real.cos (thetaFull n θs i)))) :
    diskUnionUnitArea θs ts = closedFormW n θs ts :=
  diskUnionUnitArea_eq_closedFormW hn (fun i ↦ lt_trans (by positivity) (hθ i).1) ht
    (sniping_of_mem_domain hn hθ ht hs)

/-- Full `2n`-parameter area formula `V_n(F(θ, θs, r, ts)) = r^2 * closedFormW n θs ts` for
`0 ≤ r`. -/
theorem diskUnionVol_paramTuple_eq_closedFormW {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, 0 < thetaFull n θs i) (ht : ∀ k : Fin (n - 1), 0 < ts k)
    (hsnipe : ∀ i j : Fin n, i ≠ j →
      max ‖unitTuple θs ts i‖ ‖unitTuple θs ts j‖ <
        dist (unitTuple θs ts i) (unitTuple θs ts j)) :
    diskUnionVol (paramTuple θ r θs ts) = r ^ 2 * closedFormW n θs ts := by
  rw [diskUnionVol_paramTuple θ hr θs ts, diskUnionUnitArea_eq_closedFormW hn hθ ht hsnipe]

/-- Benchmark from Section 4 of the paper: `V_2((1, 0), (0, 2)) = W_2(π / 2, 2)` and its exact
radical/arcsin evaluation `(π - arcsin(2 / √5)) + 4 * (π - arcsin(1 / √5)) + 2`. -/
theorem diskUnionUnitArea_benchmark_two :
    diskUnionVol ![planarPoint 1 0, planarPoint 0 2] = closedFormW 2 ![Real.pi / 2] ![2] ∧
      closedFormW 2 ![Real.pi / 2] ![2] =
        (Real.pi - Real.arcsin (2 / Real.sqrt 5)) +
          4 * (Real.pi - Real.arcsin (1 / Real.sqrt 5)) + 2 := by
  have ht : ∀ k : Fin 1, 0 < (![2] : Fin 1 → ℝ) k := fun k ↦ by fin_cases k; norm_num
  have hθ : ∀ i : Fin 2, thetaFull 2 ![Real.pi / 2] i ∈
      Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) := by
    intro i; fin_cases i <;> simp [thetaFull_def] <;> constructor <;> linarith [Real.pi_pos]
  have hs : ∀ i : Fin 2,
      (thetaFull 2 ![Real.pi / 2] i ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
        Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3)) →
      tFull 2 ![2] i ∈ Set.Ioo (2 * Real.cos (thetaFull 2 ![Real.pi / 2] i))
        (1 / (2 * Real.cos (thetaFull 2 ![Real.pi / 2] i))) := by
    intro i hi
    fin_cases i
    · simp only [thetaFull_def, Nat.add_one_sub_one, zero_lt_one, ↓reduceDIte,
        Matrix.cons_val_fin_one, Set.mem_union, Set.mem_Ioo] at hi
      rcases hi with ⟨_, hlt⟩ | ⟨hgt, _⟩
      · exact (lt_irrefl _ hlt).elim
      · linarith [Real.pi_pos]
    · simp only [thetaFull_def, Nat.add_one_sub_one, lt_self_iff_false, ↓reduceDIte,
        Fin.sum_univ_one, Matrix.cons_val_fin_one, Set.mem_union, Set.mem_Ioo] at hi
      rcases hi with ⟨_, hlt⟩ | ⟨hgt, _⟩
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
  have hunit_eq : unitTuple ![Real.pi / 2] ![2] = ![planarPoint 1 0, planarPoint 0 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unitTuple_def, cumRad_def, cumAngle_def, unitDir_zero, unitDir_pi_div_two]
  have h1 : diskUnionVol ![planarPoint 1 0, planarPoint 0 2] =
      closedFormW 2 ![Real.pi / 2] ![2] := by
    rw [← hunit_eq]
    exact diskUnionUnitArea_eq_closedFormW_of_mem_domain (le_refl 2) hθ ht hs
  have hW := closedFormW_two (t₁ := 2) (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
  have hmin : min (Real.pi / 2) (2 * Real.pi - Real.pi / 2) = Real.pi / 2 :=
    min_eq_left (by linarith [Real.pi_pos])
  have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα : alphaAngle (Real.pi / 2) 2 = Real.arcsin (2 / Real.sqrt 5) := by
    rw [alphaAngle_def, hmin, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have hβ : betaAngle (Real.pi / 2) 2 = Real.arcsin (1 / Real.sqrt 5) := by
    rw [betaAngle_def, hmin, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have hsinα : Real.sin (Real.arcsin (2 / Real.sqrt 5)) = 2 / Real.sqrt 5 :=
    Real.sin_arcsin (by linarith [div_pos zero_lt_two hsqrt5])
      ((div_le_one hsqrt5).mpr (by
        rw [← sq_le_sq₀ zero_le_two hsqrt5.le, hsq5]; norm_num))
  have hcosα : Real.cos (Real.arcsin (2 / Real.sqrt 5)) = 1 / Real.sqrt 5 := by
    rw [Real.cos_arcsin, show 1 - (2 / Real.sqrt 5) ^ 2 = (1 / Real.sqrt 5) ^ 2 by
        field_simp [hsqrt5.ne']; linarith [hsq5],
      Real.sqrt_sq (by positivity)]
  have hsinβ : Real.sin (Real.arcsin (1 / Real.sqrt 5)) = 1 / Real.sqrt 5 :=
    Real.sin_arcsin (by linarith [div_pos zero_lt_one hsqrt5])
      ((div_le_one hsqrt5).mpr (by
        rw [← sq_le_sq₀ zero_le_one hsqrt5.le, hsq5]; norm_num))
  have hcosβ : Real.cos (Real.arcsin (1 / Real.sqrt 5)) = 2 / Real.sqrt 5 := by
    rw [Real.cos_arcsin, show 1 - (1 / Real.sqrt 5) ^ 2 = (2 / Real.sqrt 5) ^ 2 by
        field_simp [hsqrt5.ne']; linarith [hsq5],
      Real.sqrt_sq (by positivity)]
  rw [hα, hβ, hsinα, hcosα, hsinβ, hcosβ] at hW
  have h2 : closedFormW 2 ![Real.pi / 2] ![2] =
      (Real.pi - Real.arcsin (2 / Real.sqrt 5)) +
        4 * (Real.pi - Real.arcsin (1 / Real.sqrt 5)) + 2 := by
    rw [hW]
    field_simp [hsqrt5.ne']
    linarith [hsq5]
  exact ⟨h1, h2⟩

end MainTheorems

end Papers.arxiv_2409_06068
