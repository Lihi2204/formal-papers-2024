module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.AiryLocalBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cleared Recurrence Residual Decomposition (`arXiv:2404.08415`)

Exact algebraic decomposition of the cleared Taylor-5 recurrence residual for `hatX` (and `tildeX`),
together with shared shift-parameter and coordinate helpers supporting both bounded-$z_0$ and
large-$z_0$ estimates in Section 3.3 of `arXiv:2404.08415v1`.

## Main declarations

- `airyShiftErr`: four-part Taylor-5 and prefactor shift error between `(x, t₁, z₀ + δ)` and
  `(x, t, z₀)` linearized around `(δ₀, δlin)`.
- `tildeS_eq_s0_sub`, `hatS_eq_s0_add`: exact $t$-expansions of `tildeS` and `hatS`.
- `hatX_cleared_residual_eq`: exact identity equating the cleared recurrence residual with the main
  $t^{7/2} \mathrm{Ai}(z_0)$ drift, `pureDiffAiPoly`/`pureDiffAipPoly` terms, and
  `airyShiftErr` remainders.
- `rpow_neg_one_third_powers`, `abs_airyShiftErr_le`, `shift_params_bounds`,
  `large_uNum_denom_le`: shared analytic bounds for bounded-$z_0$ and large-$z_0$ regimes.
-/

public section

namespace Papers.arxiv_2404_08415

/-! ### 1. Exact Cleared Residual Decomposition -/

/-- Four-part Taylor-5 and prefactor shift error replacing `polyP k η x t₁ * Ai(z₀ + δ)` with
`polyP k η x t * (cos5(z₀, δ₀) * Ai(z₀) + (sin5(z₀, δ₀) + (δlin - δ₀)) * Ai'(z₀))`. -/
noncomputable def airyShiftErr (k : ℕ) (η j t t₁ x δ δ₀ δlin : ℝ) : ℝ :=
  let z₀ := airyLargestRoot + airyScaleB k * (j + 1) * t
  (polyP k η x t₁ - polyP k η x t) * Real.airyAi (z₀ + δ) +
    polyP k η x t * (Real.airyAi (z₀ + δ) -
      (airyTaylorCos5 z₀ δ * Real.airyAi z₀ +
        airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)) +
    polyP k η x t * (airyTaylorCos5 z₀ δ - airyTaylorCos5 z₀ δ₀) * Real.airyAi z₀ +
    polyP k η x t * (airyTaylorSin5 z₀ δ - (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀))) *
      deriv Real.airyAi z₀

/-- Definitional unfolding of `airyShiftErr`. -/
theorem airyShiftErr_def (k : ℕ) (η j t t₁ x δ δ₀ δlin : ℝ) :
    airyShiftErr k η j t t₁ x δ δ₀ δlin =
      let z₀ := airyLargestRoot + airyScaleB k * (j + 1) * t
      (polyP k η x t₁ - polyP k η x t) * Real.airyAi (z₀ + δ) +
        polyP k η x t * (Real.airyAi (z₀ + δ) -
          (airyTaylorCos5 z₀ δ * Real.airyAi z₀ +
            airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)) +
        polyP k η x t * (airyTaylorCos5 z₀ δ - airyTaylorCos5 z₀ δ₀) * Real.airyAi z₀ +
        polyP k η x t * (airyTaylorSin5 z₀ δ - (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀))) *
          deriv Real.airyAi z₀ := by rfl

private lemma polyP_mul_airyAi_eq_taylor5_add_err (k : ℕ) (η j t t₁ x δ δ₀ δlin : ℝ) :
    let z₀ := airyLargestRoot + airyScaleB k * (j + 1) * t
    polyP k η x t₁ * Real.airyAi (z₀ + δ) =
      polyP k η x t *
        (airyTaylorCos5 z₀ δ₀ * Real.airyAi z₀ +
          (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀)) * deriv Real.airyAi z₀) +
        airyShiftErr k η j t t₁ x δ δ₀ δlin := by
  rw [airyShiftErr_def]
  ring

/-- Basic algebraic powers of `t = i^(-1/3)` for `2 ≤ i`. -/
theorem rpow_neg_one_third_powers {i : ℕ} (hi : 2 ≤ i) :
    let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
    0 < t ∧ t < 1 ∧ t ^ 2 = ((i : ℝ) ^ (2 / 3 : ℝ))⁻¹ ∧ t ^ 3 = (i : ℝ)⁻¹ ∧
      t ^ (7 / 2 : ℝ) = ((i : ℝ) ^ (7 / 6 : ℝ))⁻¹ := by
  intro t
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi1 : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 1 < i)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hi_pos _
  have ht1 : t < 1 := by
    dsimp [t]
    rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, Real.rpow_neg hi_pos.le, inv_lt_one_iff₀]
    right; exact Real.one_lt_rpow hi1 (by norm_num)
  have ht2 : t ^ 2 = ((i : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (2 : ℕ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hi_pos.le]
  have ht3 : t ^ 3 = (i : ℝ)⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have ht72 : t ^ (7 / 2 : ℝ) = ((i : ℝ) ^ (7 / 6 : ℝ))⁻¹ := by
    dsimp [t]; rw [← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (7 / 2 : ℝ) = -(7 / 6 : ℝ) by norm_num, Real.rpow_neg hi_pos.le]
  exact ⟨ht0, ht1, ht2, ht3, ht72⟩

/-- Expresses `tildeS k i` in terms of `t = i^(-1/3)` for `2 ≤ i`. -/
theorem tildeS_eq_s0_sub {k i : ℕ} (hi : 2 ≤ i) :
    let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
    let s₀ := (k : ℝ) * (1 + airyLargestRoot / airyScaleB k * t ^ 2 +
      (7 * (k : ℝ) - 6) / 6 * t ^ 3)
    tildeS k i = s₀ - (k : ℝ) * t ^ (7 / 2 : ℝ) := by
  intro t s₀
  obtain ⟨_, _, ht2, ht3, ht72⟩ := rpow_neg_one_third_powers hi
  rw [tildeS_def]; dsimp [s₀]
  rw [ht2, ht3, ht72]
  ring

/-- Expresses `hatS k i` in terms of `t = i^(-1/3)` for `2 ≤ i`. -/
theorem hatS_eq_s0_add {k i : ℕ} (hi : 2 ≤ i) :
    let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
    let s₀ := (k : ℝ) * (1 + airyLargestRoot / airyScaleB k * t ^ 2 +
      (7 * (k : ℝ) - 6) / 6 * t ^ 3)
    hatS k i = s₀ + (k : ℝ) * t ^ (7 / 2 : ℝ) := by
  intro t s₀
  obtain ⟨_, _, ht2, ht3, ht72⟩ := rpow_neg_one_third_powers hi
  rw [hatS_def]; dsimp [s₀]
  rw [ht2, ht3, ht72]
  ring

/-- Cleared product `denom * dyckWeightU k i j = uNum` in terms of `t = i^(-1/3)`. -/
theorem denom_mul_dyckWeightU_eq_uNum {k i j : ℕ} (hk : 2 ≤ k) (hi : 2 ≤ i) :
    let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
    (((k : ℝ) - 1) + (j : ℝ) * t ^ 3) * dyckWeightU k i j =
      ((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - (j : ℝ)) * t ^ 3) := by
  intro t
  obtain ⟨_, _, _, ht3, _⟩ := rpow_neg_one_third_powers hi
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hden_pos : 0 < ((k : ℝ) - 1) * (i : ℝ) + (j : ℝ) := by nlinarith
  rw [dyckWeightU_def, ht3]
  push_cast
  field_simp [hi_pos.ne', hden_pos.ne']
  ring

/-- Exact cleared Taylor-5 residual decomposition for `hatX k η i j` with step
`s₀ + σ * k * t^(7/2)` at any `k ≥ 2`, `i ≥ 2`, `j : ℕ`, `η σ : ℝ`. -/
theorem hatX_cleared_residual_eq {k : ℕ} (hk : 2 ≤ k) (η σ : ℝ) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
    let t₁ : ℝ := ((i - 1 : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
    let B := airyScaleB k
    let a₁ := airyLargestRoot
    let z₀ := a₁ + B * ((j : ℝ) + 1) * t
    let denom := ((k : ℝ) - 1) + (j : ℝ) * t ^ 3
    let uNum := ((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - (j : ℝ)) * t ^ 3)
    let s₀ := (k : ℝ) * (1 + a₁ / B * t ^ 2 + (7 * (k : ℝ) - 6) / 6 * t ^ 3)
    let δm := -B * t + B * (j : ℝ) * (t₁ - t)
    let δp := ((k : ℝ) - 1) * B * t + B * ((j : ℝ) + (k : ℝ)) * (t₁ - t)
    let δ₀m := -B * t
    let δ₀p := ((k : ℝ) - 1) * B * t
    let δlinm := δ₀m + B * (j : ℝ) * t ^ 4 / 3
    let δlinp := δ₀p + B * ((j : ℝ) + (k : ℝ)) * t ^ 4 / 3
    denom * (hatX k η i j * (s₀ + σ * (k : ℝ) * t ^ (7 / 2 : ℝ)) -
        (dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
          hatX k η (i - 1) ((j : ℤ) + k - 1))) =
      σ * (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ +
        evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
        evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀ -
        (uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
          denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) := by
  intro t t₁ B a₁ z₀ denom uNum s₀ δm δp δ₀m δ₀p δlinm δlinp
  have hi_pos : (0 : ℤ) < (i : ℤ) := by omega
  have him1_pos : (0 : ℤ) < ((i : ℤ) - 1) := by omega
  have hcast_im1 : (((i : ℤ) - 1 : ℤ) : ℝ) = ((i - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring
  have ht1_eq : (((i : ℤ) - 1 : ℤ) : ℝ) ^ (-1 / 3 : ℝ) = t₁ := by rw [hcast_im1]
  have hX0 : hatX k η i j = polyP k η (j : ℝ) t * Real.airyAi z₀ :=
    hatX_eq_polyP hk η hi_pos (j : ℤ)
  have hXm : hatX k η (i - 1) ((j : ℤ) - 1) =
      polyP k η ((j : ℝ) - 1) t₁ * Real.airyAi (z₀ + δm) := by
    have h := hatX_eq_polyP hk η him1_pos ((j : ℤ) - 1)
    dsimp only at h
    have hjm : (((j : ℤ) - 1 : ℤ) : ℝ) = (j : ℝ) - 1 := by push_cast; ring
    have harg : a₁ + B * ((j : ℝ) - 1 + 1) * t₁ = z₀ + δm := by dsimp [z₀, δm]; ring
    rw [h, ht1_eq, hjm, harg]
  have hXp : hatX k η (i - 1) ((j : ℤ) + k - 1) =
      polyP k η ((j : ℝ) + (k : ℝ) - 1) t₁ * Real.airyAi (z₀ + δp) := by
    have h := hatX_eq_polyP hk η him1_pos ((j : ℤ) + k - 1)
    dsimp only at h
    have hjp : (((j : ℤ) + k - 1 : ℤ) : ℝ) = (j : ℝ) + (k : ℝ) - 1 := by push_cast; ring
    have harg : a₁ + B * ((j : ℝ) + (k : ℝ) - 1 + 1) * t₁ = z₀ + δp := by dsimp [z₀, δp]; ring
    rw [h, ht1_eq, hjp, harg]
  have hEm := polyP_mul_airyAi_eq_taylor5_add_err k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm
  have hEp :=
    polyP_mul_airyAi_eq_taylor5_add_err k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp
  have hU := denom_mul_dyckWeightU_eq_uNum (j := j) hk hi
  obtain ⟨hpAi, hpAip⟩ := eval_pureDiff hk η (j : ℝ) t
  dsimp only [z₀] at hEm hEp
  rw [hX0, hXm, hXp, hEm, hEp]
  have hU' : denom * dyckWeightU k i j = uNum := hU
  calc denom * (polyP k η (j : ℝ) t * Real.airyAi z₀ * (s₀ + σ * (k : ℝ) * t ^ (7 / 2 : ℝ)) -
        (dyckWeightU k i j * (polyP k η ((j : ℝ) - 1) t *
          (airyTaylorCos5 z₀ δ₀m * Real.airyAi z₀ +
            (airyTaylorSin5 z₀ δ₀m + (δlinm - δ₀m)) * deriv Real.airyAi z₀) +
          airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm) +
        (polyP k η ((j : ℝ) + (k : ℝ) - 1) t *
          (airyTaylorCos5 z₀ δ₀p * Real.airyAi z₀ +
            (airyTaylorSin5 z₀ δ₀p + (δlinp - δ₀p)) * deriv Real.airyAi z₀) +
          airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp)))
      = σ * (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ +
        (denom * polyP k η (j : ℝ) t * s₀ -
          ((denom * dyckWeightU k i j) * polyP k η ((j : ℝ) - 1) t * airyTaylorCos5 z₀ δ₀m +
            denom * polyP k η ((j : ℝ) + (k : ℝ) - 1) t * airyTaylorCos5 z₀ δ₀p)) *
          Real.airyAi z₀ +
        (-((denom * dyckWeightU k i j) * polyP k η ((j : ℝ) - 1) t *
            (airyTaylorSin5 z₀ δ₀m + (δlinm - δ₀m)) +
            denom * polyP k η ((j : ℝ) + (k : ℝ) - 1) t *
              (airyTaylorSin5 z₀ δ₀p + (δlinp - δ₀p)))) *
          deriv Real.airyAi z₀ -
        ((denom * dyckWeightU k i j) *
            airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
          denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) := by
        ring
    _ = σ * (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ +
        evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
        evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀ -
        (uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
          denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) := by
        rw [hU', ← hpAi, ← hpAip]

/-! ### 2. Shared Error and Parameter Bounds -/

private lemma abs_add4_le' (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le _ d).trans (add_le_add ((abs_add_le _ c).trans (add_le_add (abs_add_le a b) le_rfl))
    le_rfl)

/-- Triangle inequality bound for `|airyShiftErr ...|` combining 5th-order cosine and sine Taylor
shift bounds. -/
theorem abs_airyShiftErr_le {k : ℕ} {η j t t₁ x δ δ₀ δlin D AiMax Ai0 Aip0 R_tay : ℝ}
    (hδ : |δ| ≤ D) (hδ₀ : |δ₀| ≤ D)
    (hAi_sh : |Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t + δ)| ≤ AiMax)
    (hAi0 : |Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t)| ≤ Ai0)
    (hAip0 : |deriv Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t)| ≤ Aip0)
    (htay : |Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t + δ) -
        (airyTaylorCos5 (airyLargestRoot + airyScaleB k * (j + 1) * t) δ *
          Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t) +
          airyTaylorSin5 (airyLargestRoot + airyScaleB k * (j + 1) * t) δ *
          deriv Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t))| ≤ R_tay) :
    let z₀ := airyLargestRoot + airyScaleB k * (j + 1) * t
    |airyShiftErr k η j t t₁ x δ δ₀ δlin| ≤
      |polyP k η x t₁ - polyP k η x t| * AiMax +
      |polyP k η x t| * (R_tay +
        |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) * Ai0 +
        (|δ - δlin| + |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)) *
          Aip0) := by
  intro z₀
  change |Real.airyAi (z₀ + δ) - (airyTaylorCos5 z₀ δ * Real.airyAi z₀ +
    airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)| ≤ R_tay at htay
  change |Real.airyAi (z₀ + δ)| ≤ AiMax at hAi_sh
  change |Real.airyAi z₀| ≤ Ai0 at hAi0
  change |deriv Real.airyAi z₀| ≤ Aip0 at hAip0
  have hD_nn : 0 ≤ D := (abs_nonneg δ).trans hδ
  have hcos := abs_airyTaylorCos5_sub_le (z₀ := z₀) hδ hδ₀
  have hsin := abs_airyTaylorSin5_sub_le (z₀ := z₀) (δlin := δlin) hδ hδ₀
  have htri : |airyShiftErr k η j t t₁ x δ δ₀ δlin| ≤
      |polyP k η x t₁ - polyP k η x t| * |Real.airyAi (z₀ + δ)| +
      |polyP k η x t| * (|Real.airyAi (z₀ + δ) -
          (airyTaylorCos5 z₀ δ * Real.airyAi z₀ + airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)| +
        |airyTaylorCos5 z₀ δ - airyTaylorCos5 z₀ δ₀| * |Real.airyAi z₀| +
        |airyTaylorSin5 z₀ δ - (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀))| * |deriv Real.airyAi z₀|) := by
    rw [airyShiftErr_def]
    dsimp only
    have h4 := abs_add4_le'
      ((polyP k η x t₁ - polyP k η x t) * Real.airyAi (z₀ + δ))
      (polyP k η x t * (Real.airyAi (z₀ + δ) -
        (airyTaylorCos5 z₀ δ * Real.airyAi z₀ + airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)))
      (polyP k η x t * (airyTaylorCos5 z₀ δ - airyTaylorCos5 z₀ δ₀) * Real.airyAi z₀)
      (polyP k η x t * (airyTaylorSin5 z₀ δ - (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀))) *
        deriv Real.airyAi z₀)
    simp only [abs_mul] at h4
    linarith only [h4]
  have m1 := mul_le_mul_of_nonneg_left hAi_sh (abs_nonneg (polyP k η x t₁ - polyP k η x t))
  have m2 := mul_le_mul hcos hAi0 (abs_nonneg _) (by positivity)
  have m3 := mul_le_mul hsin hAip0 (abs_nonneg _) (by positivity)
  have hinner : |Real.airyAi (z₀ + δ) -
        (airyTaylorCos5 z₀ δ * Real.airyAi z₀ + airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)| +
      |airyTaylorCos5 z₀ δ - airyTaylorCos5 z₀ δ₀| * |Real.airyAi z₀| +
      |airyTaylorSin5 z₀ δ - (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀))| * |deriv Real.airyAi z₀| ≤
      R_tay + |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) * Ai0 +
      (|δ - δlin| + |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)) * Aip0 :=
    add_le_add (add_le_add htay m2) m3
  have m4 := mul_le_mul_of_nonneg_left hinner (abs_nonneg (polyP k η x t))
  linarith only [htri, m1, m4]

/-- Uniform bounds on shift sizes `δm, δp, δ₀m, δ₀p, δlinm, δlinp` when `j * t ^ 3 ≤ 1`. -/
theorem shift_params_bounds {k : ℕ} (hk : 2 ≤ k) {j t t₁ : ℝ} (hj0 : 0 ≤ j) (ht0 : 0 < t)
    (ht1 : t < 1) (ht_le : t ≤ t₁) (hdiff : t₁ - t ≤ 2 * t ^ 4)
    (hdiff_lin : |t₁ - (t + t ^ 4 / 3)| ≤ t ^ 7) (hjt3 : j * t ^ 3 ≤ 1) :
    let B := airyScaleB k
    let D := (3 * (k : ℝ) + 1) * B * t
    let δm := -B * t + B * j * (t₁ - t)
    let δp := ((k : ℝ) - 1) * B * t + B * (j + (k : ℝ)) * (t₁ - t)
    let δ₀m := -B * t
    let δ₀p := ((k : ℝ) - 1) * B * t
    let δlinm := δ₀m + B * j * t ^ 4 / 3
    let δlinp := δ₀p + B * (j + (k : ℝ)) * t ^ 4 / 3
    |δm| ≤ D ∧ |δ₀m| ≤ D ∧ |δp| ≤ D ∧ |δ₀p| ≤ D ∧
      |δm - δ₀m| ≤ 2 * B * ((k : ℝ) + 1) * (j + 1) * t ^ 4 ∧
      |δp - δ₀p| ≤ 2 * B * ((k : ℝ) + 1) * (j + 1) * t ^ 4 ∧
      |δm - δlinm| ≤ B * ((k : ℝ) + 1) * (j + 1) * t ^ 7 ∧
      |δp - δlinp| ≤ B * ((k : ℝ) + 1) * (j + 1) * t ^ 7 := by
  intro B D δm δp δ₀m δ₀p δlinm δlinp
  have hB : 0 < B := airyScaleB_pos hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsub_nn : 0 ≤ t₁ - t := sub_nonneg.mpr ht_le
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1.le
  have hjk : j + (k : ℝ) ≤ ((k : ℝ) + 1) * (j + 1) := by
    have : (k : ℝ) ≤ (k : ℝ) * (j + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hm_d0 : |δm - δ₀m| ≤ 2 * B * j * t ^ 4 := by
    have heq : δm - δ₀m = B * j * (t₁ - t) := by dsimp [δm, δ₀m]; ring
    rw [heq, abs_of_nonneg (mul_nonneg (mul_nonneg hB.le hj0) hsub_nn)]
    calc B * j * (t₁ - t) ≤ B * j * (2 * t ^ 4) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 2 * B * j * t ^ 4 := by ring
  have hp_d0 : |δp - δ₀p| ≤ 2 * B * (j + (k : ℝ)) * t ^ 4 := by
    have heq : δp - δ₀p = B * (j + (k : ℝ)) * (t₁ - t) := by dsimp [δp, δ₀p]; ring
    rw [heq, abs_of_nonneg (mul_nonneg (mul_nonneg hB.le (by positivity)) hsub_nn)]
    calc B * (j + (k : ℝ)) * (t₁ - t) ≤ B * (j + (k : ℝ)) * (2 * t ^ 4) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 2 * B * (j + (k : ℝ)) * t ^ 4 := by ring
  have hm_dl : |δm - δlinm| ≤ B * j * t ^ 7 := by
    have heq : δm - δlinm = B * j * (t₁ - (t + t ^ 4 / 3)) := by dsimp [δm, δlinm, δ₀m]; ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hB.le hj0)]
    exact mul_le_mul_of_nonneg_left hdiff_lin (by positivity)
  have hp_dl : |δp - δlinp| ≤ B * (j + (k : ℝ)) * t ^ 7 := by
    have heq : δp - δlinp = B * (j + (k : ℝ)) * (t₁ - (t + t ^ 4 / 3)) := by
      dsimp [δp, δlinp, δ₀p]; ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hB.le (by positivity))]
    exact mul_le_mul_of_nonneg_left hdiff_lin (by positivity)
  have h0m : |δ₀m| = B * t := by
    dsimp [δ₀m]; rw [neg_mul, abs_neg, abs_of_pos (mul_pos hB ht0)]
  have h0p : |δ₀p| = ((k : ℝ) - 1) * B * t := by
    dsimp [δ₀p]; rw [abs_of_pos (mul_pos (mul_pos (by linarith) hB) ht0)]
  have hδ₀m : |δ₀m| ≤ D := by rw [h0m]; dsimp [D]; nlinarith [mul_pos hB ht0]
  have hδ₀p : |δ₀p| ≤ D := by rw [h0p]; dsimp [D]; nlinarith [mul_pos hB ht0]
  have hδm : |δm| ≤ D := by
    have htri : |δm| ≤ |δ₀m| + |δm - δ₀m| := by
      calc |δm| = |δ₀m + (δm - δ₀m)| := by ring_nf
        _ ≤ |δ₀m| + |δm - δ₀m| := abs_add_le _ _
    have hj_t : 2 * B * j * t ^ 4 ≤ 2 * B * t := by
      calc 2 * B * j * t ^ 4 = (2 * B * t) * (j * t ^ 3) := by ring
        _ ≤ (2 * B * t) * 1 := mul_le_mul_of_nonneg_left hjt3 (by positivity)
        _ = 2 * B * t := mul_one _
    dsimp [D]; nlinarith [mul_pos hB ht0]
  have hδp : |δp| ≤ D := by
    have htri : |δp| ≤ |δ₀p| + |δp - δ₀p| := by
      calc |δp| = |δ₀p + (δp - δ₀p)| := by ring_nf
        _ ≤ |δ₀p| + |δp - δ₀p| := abs_add_le _ _
    have hjk_t : 2 * B * (j + (k : ℝ)) * t ^ 4 ≤ 2 * (1 + (k : ℝ)) * B * t := by
      calc 2 * B * (j + (k : ℝ)) * t ^ 4 = 2 * B * t * (j * t ^ 3 + (k : ℝ) * t ^ 3) := by ring
        _ ≤ 2 * B * t * (1 + (k : ℝ) * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith
        _ = 2 * (1 + (k : ℝ)) * B * t := by ring
    dsimp [D]; nlinarith [mul_pos hB ht0]
  have hm_d0' : |δm - δ₀m| ≤ 2 * B * ((k : ℝ) + 1) * (j + 1) * t ^ 4 := by
    refine hm_d0.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  have hp_d0' : |δp - δ₀p| ≤ 2 * B * ((k : ℝ) + 1) * (j + 1) * t ^ 4 := by
    refine hp_d0.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc 2 * B * (j + (k : ℝ)) ≤ 2 * B * (((k : ℝ) + 1) * (j + 1)) :=
          mul_le_mul_of_nonneg_left hjk (by positivity)
      _ = 2 * B * ((k : ℝ) + 1) * (j + 1) := by ring
  have hm_dl' : |δm - δlinm| ≤ B * ((k : ℝ) + 1) * (j + 1) * t ^ 7 := by
    refine hm_dl.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  have hp_dl' : |δp - δlinp| ≤ B * ((k : ℝ) + 1) * (j + 1) * t ^ 7 := by
    refine hp_dl.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc B * (j + (k : ℝ)) ≤ B * (((k : ℝ) + 1) * (j + 1)) :=
          mul_le_mul_of_nonneg_left hjk hB.le
      _ = B * ((k : ℝ) + 1) * (j + 1) := by ring
  exact ⟨hδm, hδ₀m, hδp, hδ₀p, hm_d0', hp_d0', hm_dl', hp_dl'⟩

/-- Large-`z₀` uniform bounds on `|uNum|` and `|denom|` when `j * t ^ 3 ≤ 1` and `t ^ 3 ≤ 1`. -/
theorem large_uNum_denom_le {k : ℕ} (hk : 2 ≤ k) {j t : ℝ} (hj0 : 0 ≤ j) (ht0 : 0 < t)
    (hjt3 : j * t ^ 3 ≤ 1) (ht3 : t ^ 3 ≤ 1) :
    |((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - j) * t ^ 3)| ≤ ((k : ℝ) - 1) ^ 2 * (k + 2) ∧
      |((k : ℝ) - 1) + j * t ^ 3| ≤ (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu : |((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - j) * t ^ 3)| ≤
      ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hsp : 1 + ((k : ℝ) - j) * t ^ 3 = 1 + (k : ℝ) * t ^ 3 + -(j * t ^ 3) := by ring
    rw [hsp]
    have htri := (abs_add_le (1 + (k : ℝ) * t ^ 3) (-(j * t ^ 3))).trans
      (add_le_add (abs_add_le (1 : ℝ) ((k : ℝ) * t ^ 3)) le_rfl)
    rw [abs_one, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht0.le 3)),
      abs_of_nonneg (mul_nonneg hj0 (pow_nonneg ht0.le 3))] at htri
    nlinarith
  have hd : |((k : ℝ) - 1) + j * t ^ 3| ≤ (k : ℝ) := by
    rw [abs_of_nonneg (by nlinarith [pow_nonneg ht0.le 3])]
    linarith
  exact ⟨hu, hd⟩

end Papers.arxiv_2404_08415

end
