module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.ExplicitBoundsDiff

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-$z_0$ Airy Residual Bounds (`arXiv:2404.08415`)

Uniform bounded-$z_0$ ($z_0 = a_1 + B(j + 1)t \le 2$) domination bounds for the cleared Taylor-5
recurrence residual of `tildeX` ($\eta = 0$, $\sigma = -1$) and `hatX` ($\eta \ge 0$, $\sigma = 1$)
in Section 3.3 of `arXiv:2404.08415v1`.

Near $z_0 = a_1$, $\mathrm{Ai}(z_0) = \Theta((j + 1)t)$ while $\mathrm{Ai}'(z_0) = \Theta(1)$. The
main drift term has magnitude $\Theta((j + 1) t^{9/2})$, whereas every pure-difference term and
`airyShiftErr` remainder is bounded by $O((j + 1) t^5)$, giving the extra $t^{1/2}$ slack.

## Main declarations

- `rpow_neg_one_third_half_le_of_ge`: explicit cutoff $i_0 \ge 2$ ensuring both $t \le c$ and
  $t^{1/2} \le c$ for $t = i^{-1/3}$.
- `bounded_z0_residual_bound`: uniform domination of the cleared residual error by
  $k \cdot \mathrm{denom} \cdot P(k, \eta, j, t) \cdot t^{7/2} \cdot \mathrm{Ai}(z_0)$ when
  $z_0 \le 2$.
- `bounded_z0_tildeX_rec_le`, `bounded_z0_hatX_rec_ge`: bounded-$z_0$ recurrence inequalities
  for `tildeX` and `hatX`.
-/

public section

namespace Papers.arxiv_2404_08415

/-- For any `c > 0`, there is an explicit `i₀ ≥ 2` such that for all `i ≥ i₀`, `t = i^(-1/3)`
satisfies both `t ≤ c` and `t ^ (1 / 2 : ℝ) ≤ c`. -/
theorem rpow_neg_one_third_half_le_of_ge {c : ℝ} (hc : 0 < c) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i : ℕ}, i₀ ≤ i →
      (i : ℝ) ^ (-1 / 3 : ℝ) ≤ c ∧ ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ (1 / 2 : ℝ) ≤ c := by
  let c' : ℝ := min c 1
  have hc'_pos : 0 < c' := lt_min hc zero_lt_one
  have hc'_le1 : c' ≤ 1 := min_le_right _ _
  have hc'_lec : c' ≤ c := min_le_left _ _
  refine ⟨Nat.ceil (c'⁻¹ ^ 6) + 2, by omega, fun {i} hi ↦ ?_⟩
  have hi2 : 2 ≤ i := le_trans (by omega) hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : c'⁻¹ ^ 6 ≤ (i : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (c'⁻¹ ^ 6) ≤ i))
  have hinv : c'⁻¹ ≤ (i : ℝ) ^ (1 / 6 : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (c'⁻¹) 6, ← Real.rpow_mul (by positivity)] at hp
    norm_num at hp
    exact hp
  have ht_half : ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ (1 / 2 : ℝ) = ((i : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (1 / 2 : ℝ) = -(1 / 6 : ℝ) by norm_num,
      Real.rpow_neg hi_pos.le]
  have h_half_le : ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ (1 / 2 : ℝ) ≤ c' := by
    rw [ht_half]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hi_pos _) hc'_pos).mpr hinv
  have ht_sq : (i : ℝ) ^ (-1 / 3 : ℝ) = (((i : ℝ) ^ (-1 / 3 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (((i : ℝ) ^ (-1 / 3 : ℝ)) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (Real.rpow_nonneg hi_pos.le _)]
    norm_num
  have ht_le : (i : ℝ) ^ (-1 / 3 : ℝ) ≤ c' := by
    rw [ht_sq]
    have hsq : (((i : ℝ) ^ (-1 / 3 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤ c' ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Real.rpow_nonneg hi_pos.le _) _) h_half_le 2
    have hc2 : c' ^ 2 ≤ c' := by nlinarith
    exact hsq.trans hc2
  exact ⟨ht_le.trans hc'_lec, h_half_le.trans hc'_lec⟩

private lemma abs_add6_le' (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| :=
  (abs_add_le _ f).trans (add_le_add ((abs_add_le _ e).trans (add_le_add
    ((abs_add_le _ d).trans (add_le_add ((abs_add_le _ c).trans (add_le_add
      (abs_add_le a b) le_rfl)) le_rfl)) le_rfl)) le_rfl)

private lemma polyP_sub_one_abs_le_bounded (k : ℕ) {η R : ℝ} (hη : 0 ≤ η) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {j t : ℝ}, 0 ≤ j → 0 < t → t < 1 → (j + 1) * t ≤ R →
      |polyP k η j t - 1| ≤ C * t := by
  let c1 := |airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6|
  let c2 := |((k : ℝ) + 2) / (6 * ((k : ℝ) - 1))|
  let c3 := |(7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1))|
  let c4 := |airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72|
  let c5 := |airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72|
  let C := c1 * R + c2 * R ^ 2 + c3 * R + c4 * R ^ 2 + c5 * R ^ 3 + η * R ^ 4 + 1
  refine ⟨C, by dsimp [C]; positivity, fun {j t} hj0 ht0 ht1 hR_le ↦ ?_⟩
  have hjt : j * t ≤ R := by nlinarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hsplit : polyP k η j t - 1 =
      -(airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6 * j * t ^ 2) +
      -(((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * j ^ 2 * t ^ 3) +
      (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * j * t ^ 3 +
      airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 * j ^ 2 * t ^ 4 +
      airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 * j ^ 3 * t ^ 5 +
      η * j ^ 4 * t ^ 6 := by
    rw [polyP_def]; ring
  have htri : |polyP k η j t - 1| ≤
      c1 * (j * t ^ 2) + c2 * (j ^ 2 * t ^ 3) + c3 * (j * t ^ 3) +
      c4 * (j ^ 2 * t ^ 4) + c5 * (j ^ 3 * t ^ 5) + η * (j ^ 4 * t ^ 6) := by
    rw [hsplit]
    have h6 := abs_add6_le'
      (-(airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6 * j * t ^ 2))
      (-(((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * j ^ 2 * t ^ 3))
      ((7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * j * t ^ 3)
      (airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 * j ^ 2 * t ^ 4)
      (airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 * j ^ 3 * t ^ 5)
      (η * j ^ 4 * t ^ 6)
    simp only [abs_neg, abs_mul, abs_pow, abs_of_nonneg hj0, abs_of_nonneg ht0.le,
      abs_of_nonneg hη] at h6
    have heq1 : c1 * (j * t ^ 2) =
        |airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6| * j * t ^ 2 := by ring
    have heq2 : c2 * (j ^ 2 * t ^ 3) = |((k : ℝ) + 2) / (6 * ((k : ℝ) - 1))| * j ^ 2 * t ^ 3 := by
      ring
    have heq3 : c3 * (j * t ^ 3) = |(7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1))| * j * t ^ 3 := by
      ring
    have heq4 : c4 * (j ^ 2 * t ^ 4) =
        |airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72| * j ^ 2 * t ^ 4 := by
      ring
    have heq5 : c5 * (j ^ 3 * t ^ 5) =
        |airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72| * j ^ 3 * t ^ 5 := by
      ring
    have heq6 : η * (j ^ 4 * t ^ 6) = η * j ^ 4 * t ^ 6 := by ring
    linarith [h6, heq1, heq2, heq3, heq4, heq5, heq6]
  have m1 : j * t ^ 2 ≤ R * t := by
    calc j * t ^ 2 = (j * t) * t := by ring
      _ ≤ R * t := mul_le_mul_of_nonneg_right hjt ht0.le
  have m2 : j ^ 2 * t ^ 3 ≤ R ^ 2 * t := by
    calc j ^ 2 * t ^ 3 = (j * t) ^ 2 * t := by ring
      _ ≤ R ^ 2 * t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hjt 2) ht0.le
  have m3 : j * t ^ 3 ≤ R * t := by
    calc j * t ^ 3 = (j * t) * t ^ 2 := by ring
      _ ≤ R * t := mul_le_mul hjt ht2 (by positivity) (by positivity)
  have m4 : j ^ 2 * t ^ 4 ≤ R ^ 2 * t := by
    calc j ^ 2 * t ^ 4 = (j * t) ^ 2 * t ^ 2 := by ring
      _ ≤ R ^ 2 * t := mul_le_mul (pow_le_pow_left₀ (by positivity) hjt 2) ht2
          (by positivity) (by positivity)
  have m5 : j ^ 3 * t ^ 5 ≤ R ^ 3 * t := by
    calc j ^ 3 * t ^ 5 = (j * t) ^ 3 * t ^ 2 := by ring
      _ ≤ R ^ 3 * t := mul_le_mul (pow_le_pow_left₀ (by positivity) hjt 3) ht2
          (by positivity) (by positivity)
  have m6 : j ^ 4 * t ^ 6 ≤ R ^ 4 * t := by
    calc j ^ 4 * t ^ 6 = (j * t) ^ 4 * t ^ 2 := by ring
      _ ≤ R ^ 4 * t := mul_le_mul (pow_le_pow_left₀ (by positivity) hjt 4) ht2
          (by positivity) (by positivity)
  have hc1 := mul_le_mul_of_nonneg_left m1 (abs_nonneg _ : 0 ≤ c1)
  have hc2 := mul_le_mul_of_nonneg_left m2 (abs_nonneg _ : 0 ≤ c2)
  have hc3 := mul_le_mul_of_nonneg_left m3 (abs_nonneg _ : 0 ≤ c3)
  have hc4 := mul_le_mul_of_nonneg_left m4 (abs_nonneg _ : 0 ≤ c4)
  have hc5 := mul_le_mul_of_nonneg_left m5 (abs_nonneg _ : 0 ≤ c5)
  have hc6 := mul_le_mul_of_nonneg_left m6 hη
  have hCt : c1 * (R * t) + c2 * (R ^ 2 * t) + c3 * (R * t) +
      c4 * (R ^ 2 * t) + c5 * (R ^ 3 * t) + η * (R ^ 4 * t) ≤ C * t := by
    have : C * t = (c1 * (R * t) + c2 * (R ^ 2 * t) + c3 * (R * t) +
        c4 * (R ^ 2 * t) + c5 * (R ^ 3 * t) + η * (R ^ 4 * t)) + t := by
      dsimp [C]; ring
    linarith [ht0]
  linarith [htri, hc1, hc2, hc3, hc4, hc5, hc6, hCt]

private lemma airyShiftErr_bounded_single {k : ℕ} (hk : 2 ≤ k)
    {η j t t₁ x δ δ₀ δlin C_pdiff C_p AiMax Ai0 Aip0 C_tay : ℝ}
    (hC_p : 0 ≤ C_p) (hAi0 : 0 ≤ Ai0) (hAip0 : 0 ≤ Aip0) (hC_tay : 0 ≤ C_tay)
    (hj0 : 0 ≤ j) (ht0 : 0 < t) (ht1 : t < 1)
    (hD_le : (3 * (k : ℝ) + 1) * airyScaleB k * t ≤ 1)
    (hδ : |δ| ≤ (3 * (k : ℝ) + 1) * airyScaleB k * t)
    (hδ₀ : |δ₀| ≤ (3 * (k : ℝ) + 1) * airyScaleB k * t)
    (hd0 : |δ - δ₀| ≤ 2 * airyScaleB k * ((k : ℝ) + 1) * (j + 1) * t ^ 4)
    (hdl : |δ - δlin| ≤ airyScaleB k * ((k : ℝ) + 1) * (j + 1) * t ^ 7)
    (hpdiff : |polyP k η x t₁ - polyP k η x t| ≤ C_pdiff * ((j + 1) * t ^ 5))
    (hp : |polyP k η x t| ≤ C_p)
    (hAi_sh : |Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t + δ)| ≤ AiMax)
    (hAi0_pt : |Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t)| ≤ Ai0)
    (hAip0_pt : |deriv Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t)| ≤ Aip0)
    (hz₀_abs : |airyLargestRoot + airyScaleB k * (j + 1) * t| ≤ |airyLargestRoot| + 2)
    (htay : |Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t + δ) -
        (airyTaylorCos5 (airyLargestRoot + airyScaleB k * (j + 1) * t) δ *
          Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t) +
          airyTaylorSin5 (airyLargestRoot + airyScaleB k * (j + 1) * t) δ *
          deriv Real.airyAi (airyLargestRoot + airyScaleB k * (j + 1) * t))| ≤
        C_tay * |δ| ^ 6) :
    let B := airyScaleB k
    let M₀ := |airyLargestRoot| + 2
    let C_d := (3 * (k : ℝ) + 1) * B
    let C_err := C_pdiff * AiMax + C_p * (C_tay * C_d ^ 6 +
      2 * B * ((k : ℝ) + 1) * C_d * (M₀ + 1 / 2 + M₀ ^ 2 / 6 + M₀ / 6) * Ai0 +
      (B * ((k : ℝ) + 1) +
        2 * B * ((k : ℝ) + 1) * C_d * (M₀ / 2 + 1 / 3 + M₀ ^ 2 / 24)) * Aip0)
    |airyShiftErr k η j t t₁ x δ δ₀ δlin| ≤ C_err * ((j + 1) * t ^ 5) := by
  intro B M₀ C_d C_err
  let D : ℝ := C_d * t
  let z₀ : ℝ := airyLargestRoot + B * (j + 1) * t
  change |δ| ≤ D at hδ
  change |δ₀| ≤ D at hδ₀
  change D ≤ 1 at hD_le
  change |z₀| ≤ M₀ at hz₀_abs
  have hB_pos : 0 < B := airyScaleB_pos hk
  have hD_nn : 0 ≤ D := mul_nonneg (by dsimp [C_d]; positivity) ht0.le
  have hAiMax_nn : 0 ≤ AiMax := (abs_nonneg _).trans hAi_sh
  have ht6_le5 : t ^ 6 ≤ t ^ 5 := pow_le_pow_of_le_one ht0.le ht1.le (by decide)
  have ht7_le5 : t ^ 7 ≤ t ^ 5 := pow_le_pow_of_le_one ht0.le ht1.le (by decide)
  have hj1_ge1 : 1 ≤ j + 1 := by linarith
  have htay' : |Real.airyAi (z₀ + δ) -
      (airyTaylorCos5 z₀ δ * Real.airyAi z₀ +
        airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)| ≤ C_tay * D ^ 6 := by
    exact htay.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ 6) hC_tay)
  have hbase := abs_airyShiftErr_le (η := η) (t₁ := t₁) (x := x) (δlin := δlin)
    hδ hδ₀ hAi_sh hAi0_pt hAip0_pt htay'
  have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hz₀_sq : z₀ ^ 2 ≤ M₀ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hM₀_nn]; exact hz₀_abs)
  have hD2 : D ^ 2 ≤ D := by
    simpa only [pow_one] using pow_le_pow_of_le_one hD_nn hD_le (by decide : 1 ≤ 2)
  have hD3 : D ^ 3 ≤ D := by
    simpa only [pow_one] using pow_le_pow_of_le_one hD_nn hD_le (by decide : 1 ≤ 3)
  have hD4 : D ^ 4 ≤ D := by
    simpa only [pow_one] using pow_le_pow_of_le_one hD_nn hD_le (by decide : 1 ≤ 4)
  have hcos_fac : |z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6 ≤
      (M₀ + 1 / 2 + M₀ ^ 2 / 6 + M₀ / 6) * D := by
    have a1 : |z₀| * D ≤ M₀ * D := mul_le_mul_of_nonneg_right hz₀_abs hD_nn
    have a2 : D ^ 2 / 2 ≤ (1 / 2 : ℝ) * D := by linarith only [hD2]
    have a3 : z₀ ^ 2 * D ^ 3 / 6 ≤ M₀ ^ 2 / 6 * D := by
      have hmul := mul_le_mul hz₀_sq hD3 (pow_nonneg hD_nn 3) (by positivity)
      linarith only [hmul]
    have a4 : |z₀| * D ^ 4 / 6 ≤ M₀ / 6 * D := by
      have hmul := mul_le_mul hz₀_abs hD4 (pow_nonneg hD_nn 4) (by positivity)
      linarith only [hmul]
    linarith only [a1, a2, a3, a4]
  have hsin_fac : |z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24 ≤
      (M₀ / 2 + 1 / 3 + M₀ ^ 2 / 24) * D := by
    have a1 : |z₀| * D ^ 2 / 2 ≤ M₀ / 2 * D := by
      have hmul := mul_le_mul hz₀_abs hD2 (pow_nonneg hD_nn 2) (by positivity)
      linarith only [hmul]
    have a2 : D ^ 3 / 3 ≤ (1 / 3 : ℝ) * D := by linarith only [hD3]
    have a3 : z₀ ^ 2 * D ^ 4 / 24 ≤ M₀ ^ 2 / 24 * D := by
      have hmul := mul_le_mul hz₀_sq hD4 (pow_nonneg hD_nn 4) (by positivity)
      linarith only [hmul]
    linarith only [a1, a2, a3]
  have hterm1 : |polyP k η x t₁ - polyP k η x t| * AiMax ≤
      (C_pdiff * AiMax) * ((j + 1) * t ^ 5) := by
    calc |polyP k η x t₁ - polyP k η x t| * AiMax
        ≤ (C_pdiff * ((j + 1) * t ^ 5)) * AiMax := mul_le_mul_of_nonneg_right hpdiff hAiMax_nn
      _ = (C_pdiff * AiMax) * ((j + 1) * t ^ 5) := by ring
  have hR_tay_le : C_tay * D ^ 6 ≤ (C_tay * C_d ^ 6) * ((j + 1) * t ^ 5) := by
    have hD6 : D ^ 6 = C_d ^ 6 * t ^ 6 := by dsimp [D]; ring
    rw [hD6]
    calc C_tay * (C_d ^ 6 * t ^ 6) ≤ C_tay * (C_d ^ 6 * t ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht6_le5 (by positivity)) hC_tay
      _ = (C_tay * C_d ^ 6) * (1 * t ^ 5) := by ring
      _ ≤ (C_tay * C_d ^ 6) * ((j + 1) * t ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj1_ge1 (by positivity))
            (by positivity)
  have hcos_term : |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) *
        Ai0 ≤
      (2 * B * ((k : ℝ) + 1) * C_d * (M₀ + 1 / 2 + M₀ ^ 2 / 6 + M₀ / 6) * Ai0) *
        ((j + 1) * t ^ 5) := by
    have hmul := mul_le_mul hd0 hcos_fac (by positivity) (by positivity)
    have hmul' := mul_le_mul_of_nonneg_right hmul hAi0
    refine hmul'.trans_eq ?_
    dsimp [D]; ring
  have hsin_term : (|δ - δlin| +
        |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)) * Aip0 ≤
      ((B * ((k : ℝ) + 1) +
          2 * B * ((k : ℝ) + 1) * C_d * (M₀ / 2 + 1 / 3 + M₀ ^ 2 / 24)) * Aip0) *
        ((j + 1) * t ^ 5) := by
    have hdl' : |δ - δlin| ≤ (B * ((k : ℝ) + 1)) * ((j + 1) * t ^ 5) := by
      refine hdl.trans ?_
      calc B * ((k : ℝ) + 1) * (j + 1) * t ^ 7
          = (B * ((k : ℝ) + 1) * (j + 1)) * t ^ 7 := by ring
        _ ≤ (B * ((k : ℝ) + 1) * (j + 1)) * t ^ 5 :=
            mul_le_mul_of_nonneg_left ht7_le5 (by positivity)
        _ = (B * ((k : ℝ) + 1)) * ((j + 1) * t ^ 5) := by ring
    have hmul := mul_le_mul hd0 hsin_fac (by positivity) (by positivity)
    have hmul_eq : 2 * B * ((k : ℝ) + 1) * (j + 1) * t ^ 4 *
        ((M₀ / 2 + 1 / 3 + M₀ ^ 2 / 24) * D) =
        (2 * B * ((k : ℝ) + 1) * C_d * (M₀ / 2 + 1 / 3 + M₀ ^ 2 / 24)) * ((j + 1) * t ^ 5) := by
      dsimp [D]; ring
    have hsum := mul_le_mul_of_nonneg_right (add_le_add hdl' (hmul.trans_eq hmul_eq)) hAip0
    refine hsum.trans_eq ?_; ring
  have hinner := add_le_add (add_le_add hR_tay_le hcos_term) hsin_term
  have hterm2 : |polyP k η x t| * (C_tay * D ^ 6 +
        |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) * Ai0 +
        (|δ - δlin| +
          |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)) * Aip0) ≤
      C_p * ((C_tay * C_d ^ 6 +
        2 * B * ((k : ℝ) + 1) * C_d * (M₀ + 1 / 2 + M₀ ^ 2 / 6 + M₀ / 6) * Ai0 +
        (B * ((k : ℝ) + 1) +
          2 * B * ((k : ℝ) + 1) * C_d * (M₀ / 2 + 1 / 3 + M₀ ^ 2 / 24)) * Aip0) *
        ((j + 1) * t ^ 5)) := by
    refine mul_le_mul hp ?_ (by positivity) hC_p
    linarith [hinner]
  refine hbase.trans ?_
  calc |polyP k η x t₁ - polyP k η x t| * AiMax + |polyP k η x t| * _
      ≤ (C_pdiff * AiMax) * ((j + 1) * t ^ 5) +
          C_p * ((C_tay * C_d ^ 6 +
            2 * B * ((k : ℝ) + 1) * C_d * (M₀ + 1 / 2 + M₀ ^ 2 / 6 + M₀ / 6) * Ai0 +
            (B * ((k : ℝ) + 1) +
              2 * B * ((k : ℝ) + 1) * C_d * (M₀ / 2 + 1 / 3 + M₀ ^ 2 / 24)) * Aip0) *
            ((j + 1) * t ^ 5)) := add_le_add hterm1 hterm2
    _ = C_err * ((j + 1) * t ^ 5) := by dsimp [C_err]; ring

private lemma abs_z0_le_of_mem_Icc {z₀ : ℝ} (hlo : airyLargestRoot ≤ z₀) (hhi : z₀ ≤ 2) :
    |z₀| ≤ |airyLargestRoot| + 2 := by
  have ha := neg_le_abs airyLargestRoot
  exact abs_le.mpr
    ⟨by linarith [abs_nonneg airyLargestRoot], by linarith [abs_nonneg airyLargestRoot]⟩

private lemma bounded_z0_shift_coords {k : ℕ} (hk : 2 ≤ k) {j : ℝ} (hj0 : 0 ≤ j) :
    |j - 1| ≤ (k : ℝ) * (j + 1) ∧ |j + (k : ℝ) - 1| ≤ (k : ℝ) * (j + 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : |j - 1| ≤ (k : ℝ) * (j + 1) := by
    have hle : j + 1 ≤ (k : ℝ) * (j + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
    exact (abs_sub j 1).trans (by rw [abs_of_nonneg hj0, abs_one]; exact hle)
  have h2 : |j + (k : ℝ) - 1| ≤ (k : ℝ) * (j + 1) := by
    have hnn : 0 ≤ j + (k : ℝ) - 1 := by linarith
    rw [abs_of_nonneg hnn]
    have hkj : j ≤ (k : ℝ) * j := le_mul_of_one_le_left hj0 (by linarith)
    linarith
  exact ⟨h1, h2⟩

/-- Bounded-$z_0$ (`z₀ ≤ 2`) domination of the cleared Taylor-5 residual error for any `k ≥ 2` and
`η ≥ 0`. -/
theorem bounded_z0_residual_bound {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (hη : 0 ≤ η) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i →
      airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * (i : ℝ) ^ (-1 / 3 : ℝ) ≤ 2 →
      let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
      let t₁ : ℝ := ((i - 1 : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
      let B := airyScaleB k
      let a₁ := airyLargestRoot
      let z₀ := a₁ + B * ((j : ℝ) + 1) * t
      let denom := ((k : ℝ) - 1) + (j : ℝ) * t ^ 3
      let uNum := ((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - (j : ℝ)) * t ^ 3)
      let δm := -B * t + B * (j : ℝ) * (t₁ - t)
      let δp := ((k : ℝ) - 1) * B * t + B * ((j : ℝ) + (k : ℝ)) * (t₁ - t)
      let δ₀m := -B * t
      let δ₀p := ((k : ℝ) - 1) * B * t
      let δlinm := δ₀m + B * (j : ℝ) * t ^ 4 / 3
      let δlinp := δ₀p + B * ((j : ℝ) + (k : ℝ)) * t ^ 4 / 3
      0 < denom ∧ 0 < Real.airyAi z₀ ∧ (1 / 2 : ℝ) ≤ polyP k η (j : ℝ) t ∧
        |evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
          evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀ -
          (uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
            denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp)| ≤
          (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ := by
  let B := airyScaleB k
  let a₁ := airyLargestRoot
  have hB_pos : 0 < B := airyScaleB_pos hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  let R : ℝ := max 1 ((2 - a₁) / B)
  have hR1 : 1 ≤ R := le_max_left _ _
  obtain ⟨c_Ai, hc_Ai_pos, hAi_lo⟩ := exists_airyAi_ge_linear_Icc (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨C_Ai_lin, hC_Ai_lin_pos, hAi_lin⟩ :=
    exists_abs_airyAi_le_linear_Icc (a := a₁ - 1) (b := 3) (by linarith)
      (by linarith [airyLargestRoot_neg])
  obtain ⟨C_Aip0, hC_Aip0_pos, hAip0⟩ :=
    exists_bound_deriv_airyAi_Icc a₁ 2
  obtain ⟨C_tay, hC_tay_pos, hTay⟩ :=
    exists_abs_airyAi_sub_taylor5_le_of_abs_le (|a₁| + 2)
  obtain ⟨C_P1, hC_P1_pos, hP_sub1⟩ := polyP_sub_one_abs_le_bounded k hη hR1
  obtain ⟨C_pdiff, hC_pdiff_pos, hP_diff⟩ := abs_polyP_t1_sub_t_bounded k hη hR1
  obtain ⟨C_p, hC_p_pos, hP_bnd⟩ := abs_polyP_bounded k hη hR1
  let M₀ : ℝ := |a₁| + 2
  let AiMax : ℝ := C_Ai_lin * (4 - a₁)
  let Ai0 : ℝ := C_Ai_lin * (2 - a₁)
  let C_d : ℝ := (3 * (k : ℝ) + 1) * B
  let C_err1 : ℝ := C_pdiff * AiMax + C_p * (C_tay * C_d ^ 6 +
    2 * B * ((k : ℝ) + 1) * C_d * (M₀ + 1 / 2 + M₀ ^ 2 / 6 + M₀ / 6) * Ai0 +
    (B * ((k : ℝ) + 1) +
      2 * B * ((k : ℝ) + 1) * C_d * (M₀ / 2 + 1 / 3 + M₀ ^ 2 / 24)) * C_Aip0)
  obtain ⟨C_pureAi, hC_pureAi_nn, hC_pureAi_eq⟩ :
      ∃ C ≥ 0, poly5Const B a₁ η pureDiffAiPoly * R ^ poly5MaxJdeg pureDiffAiPoly = C :=
    ⟨_, mul_nonneg (poly5Const_nonneg (a₁ := a₁) hB_pos.le hη pureDiffAiPoly) (by positivity), rfl⟩
  obtain ⟨C_pureAip, hC_pureAip_nn, hC_pureAip_eq⟩ :
      ∃ C ≥ 0, poly5Const B a₁ η pureDiffAipPoly * R ^ poly5MaxJdeg pureDiffAipPoly = C :=
    ⟨_, mul_nonneg (poly5Const_nonneg (a₁ := a₁) hB_pos.le hη pureDiffAipPoly) (by positivity), rfl⟩
  let C_tot : ℝ := C_pureAi * C_Ai_lin * B + C_pureAip * C_Aip0 +
    (((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) + (k : ℝ)) * C_err1
  let c_main : ℝ := (k : ℝ) * (1 / 2) * c_Ai * B
  have ha1_neg : a₁ < 0 := airyLargestRoot_neg
  have hAiMax_pos : 0 < AiMax := mul_pos hC_Ai_lin_pos (by linarith)
  have hAi0_pos : 0 < Ai0 := mul_pos hC_Ai_lin_pos (by linarith)
  have hC_tot_pos : 0 < C_tot := by
    dsimp [C_tot, C_err1]
    positivity
  have hc_main_pos : 0 < c_main := by dsimp [c_main]; positivity
  let c_thr : ℝ := min (1 / 2) (min (1 / (2 * C_P1)) (min (1 / R) (min (1 / C_d)
    (c_main / C_tot))))
  have hc_thr_pos : 0 < c_thr := by
    dsimp [c_thr]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by dsimp [C_d]; positivity) (div_pos hc_main_pos hC_tot_pos))))
  obtain ⟨i₀, hi₀, hi₀_spec⟩ := rpow_neg_one_third_half_le_of_ge hc_thr_pos
  refine ⟨i₀, hi₀, fun {i j} hi hz₀_hi ↦ ?_⟩
  intro t t₁ B' a₁' z₀ denom uNum δm δp δ₀m δ₀p δlinm δlinp
  have hz₀_le2 : z₀ ≤ 2 := hz₀_hi
  have hi2 : 2 ≤ i := hi₀.trans hi
  obtain ⟨ht0, ht1, ht1_sub_nn, ht1_diff, ht1_lin_nn, ht1_lin_le⟩ :=
    rpow_sub_one_neg_one_third_bounds hi2
  obtain ⟨_, _, _, ht3_eq, _⟩ := rpow_neg_one_third_powers hi2
  have ⟨ht_le_thr, ht_half_le_thr⟩ := hi₀_spec hi
  change t ≤ c_thr at ht_le_thr
  change t ^ (1 / 2 : ℝ) ≤ c_thr at ht_half_le_thr
  have ht_half : t ≤ 1 / 2 := ht_le_thr.trans (min_le_left _ _)
  have ht_P1 : C_P1 * t ≤ 1 / 2 := by
    have h := ht_le_thr.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := mul_le_mul_of_nonneg_left h hC_P1_pos.le
    have h2 : C_P1 * (1 / (2 * C_P1)) = 1 / 2 := by field_simp [hC_P1_pos.ne']
    linarith only [hmul, h2]
  have ht_R : R * t ≤ 1 := by
    have h := ht_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    calc R * t ≤ R * (1 / R) := mul_le_mul_of_nonneg_left h hR_pos.le
      _ = 1 := mul_one_div_cancel hR_pos.ne'
  have ht_Cd : C_d * t ≤ 1 := by
    have h := ht_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hCd_pos : 0 < C_d := by dsimp [C_d]; positivity
    calc C_d * t ≤ C_d * (1 / C_d) := mul_le_mul_of_nonneg_left h hCd_pos.le
      _ = 1 := mul_one_div_cancel hCd_pos.ne'
  have ht_main : C_tot * t ^ (1 / 2 : ℝ) ≤ c_main := by
    have h := ht_half_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    calc C_tot * t ^ (1 / 2 : ℝ) ≤ C_tot * (c_main / C_tot) :=
          mul_le_mul_of_nonneg_left h hC_tot_pos.le
      _ = c_main := mul_div_cancel₀ c_main hC_tot_pos.ne'
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hdenom_ge1 : 1 ≤ denom := by
    have hnn : 0 ≤ (j : ℝ) * t ^ 3 := by positivity
    dsimp [denom]; linarith only [hk1_ge1, hnn]
  have hdenom_pos : 0 < denom := by linarith only [hdenom_ge1]
  have hR_le : ((j : ℝ) + 1) * t ≤ R := by
    have hBjt : B * (((j : ℝ) + 1) * t) ≤ 2 - a₁ := by
      have : z₀ = a₁ + B * (((j : ℝ) + 1) * t) := by dsimp [z₀]; ring
      linarith only [hz₀_le2, this]
    have hdiv : ((j : ℝ) + 1) * t ≤ (2 - a₁) / B := (le_div_iff₀' hB_pos).mpr hBjt
    exact hdiv.trans (le_max_right _ _)
  have hP_sub : |polyP k η (j : ℝ) t - 1| ≤ 1 / 2 := (hP_sub1 hj0 ht0 ht1 hR_le).trans ht_P1
  have hP_half : (1 / 2 : ℝ) ≤ polyP k η (j : ℝ) t := by
    linarith only [(abs_le.mp hP_sub).1]
  have hz₀_gt : a₁ < z₀ := by
    have hpos : 0 < B * ((j : ℝ) + 1) * t := by positivity
    have : z₀ = a₁ + B * ((j : ℝ) + 1) * t := rfl
    linarith only [this, hpos]
  have hAi_pos : 0 < Real.airyAi z₀ := airyAi_pos_of_gt_airyLargestRoot hz₀_gt
  refine ⟨hdenom_pos, hAi_pos, hP_half, ?_⟩
  have hAi_z0_lo : c_Ai * (B * ((j : ℝ) + 1) * t) ≤ Real.airyAi z₀ := by
    have hdiff : z₀ - a₁ = B * ((j : ℝ) + 1) * t := by dsimp [z₀]; ring
    rw [← hdiff]
    exact hAi_lo z₀ ⟨hz₀_gt.le, hz₀_le2⟩
  have hAi_z0_abs : |Real.airyAi z₀| ≤ C_Ai_lin * B * ((j : ℝ) + 1) * t := by
    have hmem : z₀ ∈ Set.Icc (a₁ - 1) 3 :=
      ⟨by linarith only [hz₀_gt], by linarith only [hz₀_le2]⟩
    have h1 := hAi_lin z₀ hmem
    have hdiff : |z₀ - a₁| = B * ((j : ℝ) + 1) * t := by
      rw [show z₀ - a₁ = B * ((j : ℝ) + 1) * t by dsimp [z₀]; ring, abs_of_pos (by positivity)]
    rw [hdiff] at h1
    linarith only [h1]
  have hAi0_pt : |Real.airyAi z₀| ≤ Ai0 := by
    have hmem : z₀ ∈ Set.Icc (a₁ - 1) 3 :=
      ⟨by linarith only [hz₀_gt], by linarith only [hz₀_le2]⟩
    have h1 := hAi_lin z₀ hmem
    have hdiff : |z₀ - a₁| ≤ 2 - a₁ := by
      rw [abs_of_nonneg (by linarith only [hz₀_gt])]; linarith only [hz₀_le2]
    calc |Real.airyAi z₀| ≤ C_Ai_lin * |z₀ - a₁| := h1
      _ ≤ C_Ai_lin * (2 - a₁) := mul_le_mul_of_nonneg_left hdiff hC_Ai_lin_pos.le
  have hAip0_pt : |deriv Real.airyAi z₀| ≤ C_Aip0 := hAip0 z₀ ⟨hz₀_gt.le, hz₀_le2⟩
  have hpureAi : |evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀| ≤
      (C_pureAi * C_Ai_lin * B) * ((j : ℝ) + 1) * t ^ 5 := by
    have hpoly := abs_evalPoly5_boundedAi (a₁ := a₁) hB_pos.le hη ht0 ht1 hj0 hR_le hR1
      pureDiffAiPoly_valid.1
    rw [hC_pureAi_eq] at hpoly
    rw [abs_mul]
    have hmul := mul_le_mul hpoly hAi_z0_abs (abs_nonneg _) (by positivity)
    exact hmul.trans_eq (by ring)
  have hpureAip : |evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀| ≤
      (C_pureAip * C_Aip0) * ((j : ℝ) + 1) * t ^ 5 := by
    have hpoly := abs_evalPoly5_boundedAip (a₁ := a₁) hB_pos.le hη ht0 ht1 hj0 hR_le hR1
      pureDiffAipPoly_bounded_valid
    rw [hC_pureAip_eq] at hpoly
    rw [abs_mul]
    have hmul := mul_le_mul hpoly hAip0_pt (abs_nonneg _) (by positivity)
    exact hmul.trans_eq (by ring)
  have hjt3 : (j : ℝ) * t ^ 3 ≤ 1 := by
    have ht2_le_t : t ^ 2 ≤ t := by
      simpa only [pow_one] using pow_le_pow_of_le_one ht0.le ht1.le (by decide : 1 ≤ 2)
    have hjt_le : (j : ℝ) * t ≤ ((j : ℝ) + 1) * t :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht0.le
    calc (j : ℝ) * t ^ 3 = ((j : ℝ) * t) * t ^ 2 := by ring
      _ ≤ (((j : ℝ) + 1) * t) * t :=
          mul_le_mul hjt_le ht2_le_t (by positivity) (by positivity)
      _ ≤ R * t := mul_le_mul_of_nonneg_right hR_le ht0.le
      _ ≤ 1 := ht_R
  have ht3_le1 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1.le
  obtain ⟨huNum_le, hdenom_le⟩ := large_uNum_denom_le hk hj0 ht0 hjt3 ht3_le1
  have ht1_le_2t : t₁ ≤ 2 * t := by
    have h2t3 : 2 * t ^ 3 ≤ 1 := by
      rw [ht3_eq, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast hi2
    have h2t4 : 2 * t ^ 4 ≤ t := by
      calc 2 * t ^ 4 = (2 * t ^ 3) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right h2t3 ht0.le
        _ = t := one_mul t
    have hdiff_t : t₁ - t ≤ 2 * t ^ 4 := ht1_diff
    linarith only [hdiff_t, h2t4]
  have hdiff_lin : |t₁ - (t + t ^ 4 / 3)| ≤ t ^ 7 := by
    rw [abs_of_nonneg ht1_lin_nn]; exact ht1_lin_le
  obtain ⟨hδm, hδ₀m, hδp, hδ₀p, hdm0, hdp0, hdml, hdpl⟩ :=
    shift_params_bounds hk hj0 ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_diff hdiff_lin hjt3
  have hz₀_abs : |z₀| ≤ M₀ := abs_z0_le_of_mem_Icc hz₀_gt.le hz₀_le2
  obtain ⟨hxm_le, hxp_le⟩ := bounded_z0_shift_coords hk hj0
  have hAi_sh_m : |Real.airyAi (z₀ + δm)| ≤ AiMax := by
    have hδm1 : |δm| ≤ 1 := hδm.trans ht_Cd
    have hmem : z₀ + δm ∈ Set.Icc (a₁ - 1) 3 :=
      ⟨by linarith only [hz₀_gt, (abs_le.mp hδm1).1],
       by linarith only [hz₀_le2, (abs_le.mp hδm1).2]⟩
    have h1 := hAi_lin (z₀ + δm) hmem
    have hdiff : |(z₀ + δm) - a₁| ≤ 4 - a₁ := by
      rw [abs_le]
      exact ⟨by linarith only [hmem.1, hmem.2, ha1_neg],
        by linarith only [hmem.1, hmem.2, ha1_neg]⟩
    exact h1.trans (mul_le_mul_of_nonneg_left hdiff hC_Ai_lin_pos.le)
  have hAi_sh_p : |Real.airyAi (z₀ + δp)| ≤ AiMax := by
    have hδp1 : |δp| ≤ 1 := hδp.trans ht_Cd
    have hmem : z₀ + δp ∈ Set.Icc (a₁ - 1) 3 :=
      ⟨by linarith only [hz₀_gt, (abs_le.mp hδp1).1],
       by linarith only [hz₀_le2, (abs_le.mp hδp1).2]⟩
    have h1 := hAi_lin (z₀ + δp) hmem
    have hdiff : |(z₀ + δp) - a₁| ≤ 4 - a₁ := by
      rw [abs_le]
      exact ⟨by linarith only [hmem.1, hmem.2, ha1_neg],
        by linarith only [hmem.1, hmem.2, ha1_neg]⟩
    exact h1.trans (mul_le_mul_of_nonneg_left hdiff hC_Ai_lin_pos.le)
  have hErrm := airyShiftErr_bounded_single hk hC_p_pos.le hAi0_pos.le hC_Aip0_pos.le
    hC_tay_pos.le hj0 ht0 ht1 ht_Cd hδm hδ₀m hdm0 hdml
    (hP_diff hj0 ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_le_2t ht1_diff hR_le hxm_le)
    (hP_bnd hj0 ht0 ht1 hR_le hxm_le) hAi_sh_m hAi0_pt hAip0_pt hz₀_abs
    (hTay hz₀_abs (hδm.trans ht_Cd))
  have hErrp := airyShiftErr_bounded_single hk hC_p_pos.le hAi0_pos.le hC_Aip0_pos.le
    hC_tay_pos.le hj0 ht0 ht1 ht_Cd hδp hδ₀p hdp0 hdpl
    (hP_diff hj0 ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_le_2t ht1_diff hR_le hxp_le)
    (hP_bnd hj0 ht0 ht1 hR_le hxp_le) hAi_sh_p hAi0_pt hAip0_pt hz₀_abs
    (hTay hz₀_abs (hδp.trans ht_Cd))
  have hErr_tot :
      |evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
        evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀ -
        (uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
          denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp)| ≤
        C_tot * (((j : ℝ) + 1) * t ^ 5) := by
    have htri :
        |evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
          evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀ -
          (uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
            denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp)| ≤
          |evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀| +
          |evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀| +
          |uNum| * |airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm| +
          |denom| * |airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp| := by
      have h1 := abs_sub
        (evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
          evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀)
        (uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
          denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp)
      have h2 := abs_add_le (evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀)
        (evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀)
      have h3 : |uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
            denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp| ≤
          |uNum| * |airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm| +
          |denom| * |airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp| := by
        calc |uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
              denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp|
            ≤ |uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm| +
              |denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp| :=
              abs_add_le _ _
          _ = |uNum| * |airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm| +
              |denom| * |airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp| := by
              rw [abs_mul uNum, abs_mul denom]
      linarith only [h1, h2, h3]
    have hu_err : |uNum| * |airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm| ≤
        ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) * (C_err1 * (((j : ℝ) + 1) * t ^ 5)) :=
      mul_le_mul huNum_le hErrm (abs_nonneg _) (by positivity)
    have hd_err : |denom| * |airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp| ≤
        (k : ℝ) * (C_err1 * (((j : ℝ) + 1) * t ^ 5)) :=
      mul_le_mul hdenom_le hErrp (abs_nonneg _) (by positivity)
    have htot_eq : (C_pureAi * C_Ai_lin * B) * ((j : ℝ) + 1) * t ^ 5 +
        (C_pureAip * C_Aip0) * ((j : ℝ) + 1) * t ^ 5 +
        ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) * (C_err1 * (((j : ℝ) + 1) * t ^ 5)) +
        (k : ℝ) * (C_err1 * (((j : ℝ) + 1) * t ^ 5)) =
        C_tot * (((j : ℝ) + 1) * t ^ 5) := by
      dsimp [C_tot]; ring
    linarith only [htri, hpureAi, hpureAip, hu_err, hd_err, htot_eq]
  have hmain_lo : c_main * (((j : ℝ) + 1) * t ^ (9 / 2 : ℝ)) ≤
      (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ := by
    have hmul1 : (k : ℝ) * 1 * (1 / 2) * t ^ (7 / 2 : ℝ) ≤
        (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have ht72_nn : 0 ≤ t ^ (7 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
      have h12 : 1 * (1 / 2 : ℝ) ≤ denom * polyP k η (j : ℝ) t :=
        mul_le_mul hdenom_ge1 hP_half (by norm_num) hdenom_pos.le
      have h123 := mul_le_mul_of_nonneg_left h12 hk_nn
      calc (k : ℝ) * 1 * (1 / 2) * t ^ (7 / 2 : ℝ)
          = (k : ℝ) * (1 * (1 / 2)) * t ^ (7 / 2 : ℝ) := by ring
        _ ≤ (k : ℝ) * (denom * polyP k η (j : ℝ) t) * t ^ (7 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h123 ht72_nn
        _ = (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) := by ring
    have hmul2 := mul_le_mul hmul1 hAi_z0_lo (by positivity) (by positivity)
    have ht92 : t ^ (7 / 2 : ℝ) * t = t ^ (9 / 2 : ℝ) := by
      calc t ^ (7 / 2 : ℝ) * t = t ^ (7 / 2 : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (7 / 2 + 1 : ℝ) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (9 / 2 : ℝ) := by norm_num
    refine (le_of_eq ?_).trans hmul2
    calc c_main * (((j : ℝ) + 1) * t ^ (9 / 2 : ℝ))
        = (k : ℝ) * 1 * (1 / 2) * c_Ai * B * ((j : ℝ) + 1) * (t ^ (7 / 2 : ℝ) * t) := by
          rw [ht92]; dsimp [c_main]; ring
      _ = (k : ℝ) * 1 * (1 / 2) * t ^ (7 / 2 : ℝ) * (c_Ai * (B * ((j : ℝ) + 1) * t)) := by ring
  have hpow5 : t ^ 5 = t ^ (1 / 2 : ℝ) * t ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast t 5, ← Real.rpow_add ht0]; congr 1; norm_num
  have hbridge : C_tot * (((j : ℝ) + 1) * t ^ 5) ≤ c_main * (((j : ℝ) + 1) * t ^ (9 / 2 : ℝ)) := by
    rw [hpow5]
    calc C_tot * (((j : ℝ) + 1) * (t ^ (1 / 2 : ℝ) * t ^ (9 / 2 : ℝ)))
        = (C_tot * t ^ (1 / 2 : ℝ)) * (((j : ℝ) + 1) * t ^ (9 / 2 : ℝ)) := by ring
      _ ≤ c_main * (((j : ℝ) + 1) * t ^ (9 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right ht_main (by positivity)
  exact hErr_tot.trans (hbridge.trans hmain_lo)

/-- Bounded-$z_0$ (`z₀ ≤ 2`) lower-bound recurrence inequality for `tildeX`. -/
theorem bounded_z0_tildeX_rec_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i →
      airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * (i : ℝ) ^ (-1 / 3 : ℝ) ≤ 2 →
      tildeX k i j * tildeS k i ≤
        dyckWeightU k i j * tildeX k (i - 1) ((j : ℤ) - 1) +
          tildeX k (i - 1) ((j : ℤ) + k - 1) := by
  obtain ⟨i₀, hi₀, hbnd⟩ := bounded_z0_residual_bound hk (η := 0) le_rfl
  refine ⟨i₀, hi₀, fun {i j} hi hz₀ ↦ ?_⟩
  have hi2 : 2 ≤ i := hi₀.trans hi
  obtain ⟨hdenom_pos, _, _, herr⟩ := hbnd hi hz₀
  have hres := hatX_cleared_residual_eq hk 0 (-1) hi2 j
  have hs : (k : ℝ) * (1 + airyLargestRoot / airyScaleB k * ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ 2 +
      (7 * (k : ℝ) - 6) / 6 * ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ 3) +
      (-1) * (k : ℝ) * ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ (7 / 2 : ℝ) = tildeS k i := by
    rw [tildeS_eq_s0_sub hi2]; ring
  have hcle : (((k : ℝ) - 1) + (j : ℝ) * ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ 3) *
      (tildeX k i j * tildeS k i -
        (dyckWeightU k i j * tildeX k (i - 1) ((j : ℤ) - 1) +
          tildeX k (i - 1) ((j : ℤ) + k - 1))) ≤ 0 := by
    simp only [tildeX_eq_hatX_zero]
    rw [← hs, hres]
    linarith [(abs_le.mp herr).2]
  have hsub_np : tildeX k i j * tildeS k i -
      (dyckWeightU k i j * tildeX k (i - 1) ((j : ℤ) - 1) +
        tildeX k (i - 1) ((j : ℤ) + k - 1)) ≤ 0 :=
    nonpos_of_mul_nonpos_right hcle hdenom_pos
  linarith

/-- Bounded-$z_0$ (`z₀ ≤ 2`) upper-bound recurrence inequality for `hatX`. -/
theorem bounded_z0_hatX_rec_ge {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (hη : 0 ≤ η) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i →
      airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * (i : ℝ) ^ (-1 / 3 : ℝ) ≤ 2 →
      hatX k η i j * hatS k i ≥
        dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
          hatX k η (i - 1) ((j : ℤ) + k - 1) := by
  obtain ⟨i₀, hi₀, hbnd⟩ := bounded_z0_residual_bound hk hη
  refine ⟨i₀, hi₀, fun {i j} hi hz₀ ↦ ?_⟩
  have hi2 : 2 ≤ i := hi₀.trans hi
  obtain ⟨hdenom_pos, _, _, herr⟩ := hbnd hi hz₀
  have hres := hatX_cleared_residual_eq hk η 1 hi2 j
  have hs : (k : ℝ) * (1 + airyLargestRoot / airyScaleB k * ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ 2 +
      (7 * (k : ℝ) - 6) / 6 * ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ 3) +
      (1 : ℝ) * (k : ℝ) * ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ (7 / 2 : ℝ) = hatS k i := by
    rw [hatS_eq_s0_add hi2]; ring
  have hcge : 0 ≤ (((k : ℝ) - 1) + (j : ℝ) * ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ 3) *
      (hatX k η i j * hatS k i -
        (dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
          hatX k η (i - 1) ((j : ℤ) + k - 1))) := by
    rw [← hs, hres]
    linarith [(abs_le.mp herr).1]
  have hsub_nn : 0 ≤ hatX k η i j * hatS k i -
      (dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
        hatX k η (i - 1) ((j : ℤ) + k - 1)) :=
    nonneg_of_mul_nonneg_right hcge hdenom_pos
  linarith

end Papers.arxiv_2404_08415

end
