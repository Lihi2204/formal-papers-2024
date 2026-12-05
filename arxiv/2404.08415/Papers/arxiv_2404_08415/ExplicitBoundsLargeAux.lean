module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.ExplicitBoundsBounded

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-$z_0$ Airy Shift and Monomial Domination Helpers (`arXiv:2404.08415`)

Shift-error bounds, half-integer monomial domination inequalities, and leading negative-slope
$\mathrm{Ai}'(z_0)$ bounds in the large-$z_0$ ($z_0 \ge 2$) regime supporting
`Papers.arxiv_2404_08415.ExplicitBoundsLarge` and Section 3.3 of `arXiv:2404.08415v1`.

## Main declarations

- `rpow_neg_one_third_rpow_le_of_ge`: explicit cutoff $i_0 \ge 2$ ensuring both $t \le c$ and
  $t^\delta \le c$ for $t = i^{-1/3}$ and any $\delta > 0$.
- `airyShiftErr_large_single`: uniform large-$z_0$ bound on `|airyShiftErr ...|`.
- `tilde_large_err_monomials`, `hat_large_err_monomials`: uniform large-$z_0$ half-integer monomial
  domination bounds for the `tilde` and `hat` regimes.
- `large_z0_shift_coords`, `tilde_neg_c37_le`, `hat_pos_c37_c510_ge`: shifted-coordinate bounds
  and leading negative-derivative Airy bounds for `c₃,₇` and `c₅,₁₀`.
-/

public section

namespace Papers.arxiv_2404_08415

/-- For any `δ > 0` and `c > 0`, there exists `i₀ ≥ 2` such that for all `i ≥ i₀`, `t = i^(-1/3)`
satisfies both `t ≤ c` and `t ^ δ ≤ c`. -/
theorem rpow_neg_one_third_rpow_le_of_ge {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i : ℕ}, i₀ ≤ i →
      (i : ℝ) ^ (-1 / 3 : ℝ) ≤ c ∧ ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ δ ≤ c := by
  let c' : ℝ := min c 1
  have hc'_pos : 0 < c' := lt_min hc zero_lt_one
  have hc'_le1 : c' ≤ 1 := min_le_right _ _
  have hc'_lec : c' ≤ c := min_le_left _ _
  have hc'_inv1 : 1 ≤ c'⁻¹ := (one_le_inv₀ hc'_pos).mpr hc'_le1
  let p : ℝ := max 3 (3 / δ)
  have hp3 : 3 ≤ p := le_max_left _ _
  have hpδ : 3 / δ ≤ p := le_max_right _ _
  refine ⟨Nat.ceil (c'⁻¹ ^ p) + 2, by omega, fun {i} hi ↦ ?_⟩
  have hi2 : 2 ≤ i := le_trans (by omega) hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : c'⁻¹ ^ p ≤ (i : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (c'⁻¹ ^ p) ≤ i))
  have h13 : c'⁻¹ ≤ (i : ℝ) ^ (1 / 3 : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hc'_inv1 hp3
    have hle : c'⁻¹ ^ (3 : ℝ) ≤ (i : ℝ) := hpow.trans hceil
    have hp := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hp
    exact hp
  have hδ3 : c'⁻¹ ≤ (i : ℝ) ^ (δ / 3 : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hc'_inv1 hpδ
    have hle : c'⁻¹ ^ (3 / δ) ≤ (i : ℝ) := hpow.trans hceil
    have hp := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ δ / 3)
    rw [← Real.rpow_mul (by positivity), show (3 / δ) * (δ / 3) = 1 by field_simp [hδ.ne'],
      Real.rpow_one] at hp
    exact hp
  have ht_le : (i : ℝ) ^ (-1 / 3 : ℝ) ≤ c' := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hi_pos.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hi_pos _) hc'_pos).mpr h13
  have htδ_le : ((i : ℝ) ^ (-1 / 3 : ℝ)) ^ δ ≤ c' := by
    rw [← Real.rpow_mul hi_pos.le, show (-1 / 3 : ℝ) * δ = -(δ / 3) by ring,
      Real.rpow_neg hi_pos.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hi_pos _) hc'_pos).mpr hδ3
  exact ⟨ht_le.trans hc'_lec, htδ_le.trans hc'_lec⟩

private lemma exp_two_le_sixteen : Real.exp 2 ≤ 16 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hpow4 : (1 / 16 : ℝ) ≤ Real.exp (-1 / 2) ^ 4 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 4
    linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
  have hprod_exp : Real.exp 2 * Real.exp (-1 / 2) ^ 4 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (2 : ℝ)]

private lemma airyAi_large_aux {z₀ δ D : ℝ} (hz₀ : 2 ≤ z₀) (hD1 : D ≤ 1) (hδ : |δ| ≤ D)
    (hzD : Real.sqrt (z₀ + 1) * D ≤ 1) :
    |Real.airyAi (z₀ + δ)| ≤ 16 * Real.airyAi z₀ ∧
      |deriv Real.airyAi z₀| ≤ 2 * Real.sqrt z₀ * Real.airyAi z₀ ∧
      |Real.airyAi (z₀ + δ) -
        (airyTaylorCos5 z₀ δ * Real.airyAi z₀ +
          airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)| ≤
        z₀ ^ 3 * D ^ 6 * Real.airyAi z₀ := by
  have hδ1 : |δ| ≤ 1 := hδ.trans hD1
  have hz_sh_nn : 0 ≤ z₀ + δ := by linarith [(abs_le.mp hδ1).1]
  have hAi_sh_pos : 0 < Real.airyAi (z₀ + δ) := Real.airyAi_pos_of_nonneg hz_sh_nn
  have hAi_z0_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg (by linarith)
  have hAi_sh_le : |Real.airyAi (z₀ + δ)| ≤ 16 * Real.airyAi z₀ := by
    rw [abs_of_pos hAi_sh_pos]
    have hrat := airyAi_add_le_exp_mul_airyAi (by linarith : 1 ≤ z₀) (by linarith : |δ| ≤ z₀ / 2)
    have hexp_arg : 2 * Real.sqrt (z₀ + |δ|) * |δ| ≤ 2 := by
      have hsq : Real.sqrt (z₀ + |δ|) ≤ Real.sqrt (z₀ + 1) := Real.sqrt_le_sqrt (by linarith)
      have hmul := mul_le_mul hsq hδ (abs_nonneg _) (Real.sqrt_nonneg _)
      linarith
    exact hrat.trans (mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr hexp_arg).trans exp_two_le_sixteen) hAi_z0_pos.le)
  have hAip := abs_deriv_airyAi_le_two_sqrt_mul hz₀
  have htay : |Real.airyAi (z₀ + δ) -
      (airyTaylorCos5 z₀ δ * Real.airyAi z₀ +
        airyTaylorSin5 z₀ δ * deriv Real.airyAi z₀)| ≤
      z₀ ^ 3 * D ^ 6 * Real.airyAi z₀ := by
    have hprod : Real.sqrt (z₀ + 1) * |δ| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _)).trans hzD
    have ht1 := abs_airyAi_sub_taylor5_le_of_two_le hz₀ hδ1 hprod
    have hpow6 : |δ| ^ 6 ≤ D ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hδ 6
    exact ht1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow6 (by positivity)) hAi_z0_pos.le)
  exact ⟨hAi_sh_le, hAip, htay⟩

private lemma sqrt_z0_le_large {B z₀ j t : ℝ} (hB : 0 ≤ B) (hj0 : 0 ≤ j)
    (hz₀_le : z₀ ≤ 2 * B * j * t) :
    Real.sqrt z₀ ≤ Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
  have heq : 2 * B * j * t = (2 * B) * (j * t) := by ring
  calc Real.sqrt z₀ ≤ Real.sqrt (2 * B * (j * t)) := Real.sqrt_le_sqrt (heq ▸ hz₀_le)
    _ = Real.sqrt (2 * B) * (Real.sqrt j * Real.sqrt t) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hj0]
    _ = Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow j, Real.sqrt_eq_rpow t]; ring

private lemma mul_rpow_nat_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℕ) {p q p' q' : ℝ}
    (hp : (a : ℝ) + p = p') (hq : (b : ℝ) + q = q') :
    x ^ a * y ^ b * (x ^ p * y ^ q) = x ^ p' * y ^ q' := by
  calc x ^ a * y ^ b * (x ^ p * y ^ q)
      = (x ^ (a : ℝ) * x ^ p) * (y ^ (b : ℝ) * y ^ q) := by simp only [Real.rpow_natCast]; ring
    _ = x ^ ((a : ℝ) + p) * y ^ ((b : ℝ) + q) := by rw [Real.rpow_add hx, Real.rpow_add hy]
    _ = x ^ p' * y ^ q' := by rw [hp, hq]

private lemma real_prod_mul_assoc_eq (a b c d e : ℝ) :
    (a * b) * (c * d * e) = (a * c * b * d) * e := by ring

private noncomputable def largeShiftD (k : ℕ) : ℝ :=
  (3 * (k : ℝ) + 1) * airyScaleB k

private noncomputable def largeShiftCos (k : ℕ) : ℝ :=
  let B := airyScaleB k
  let C_d := largeShiftD k
  2 * B * C_d + B * C_d ^ 2 / 2 + 4 * B ^ 2 * C_d ^ 3 / 6 + 2 * B ^ 2 * C_d ^ 4 / 6

private noncomputable def largeShiftSin (k : ℕ) : ℝ :=
  let B := airyScaleB k
  let C_d := largeShiftD k
  2 * B * C_d ^ 2 / 2 + B * C_d ^ 3 / 3 + 4 * B ^ 2 * C_d ^ 4 / 24

/-- Uniform large-$z_0$ Airy shift constant depending only on the arity `k`. -/
noncomputable def largeShiftConst (k : ℕ) : ℝ :=
  let B := airyScaleB k
  let C_d := largeShiftD k
  8 * B ^ 3 * C_d ^ 6 + 4 * B * ((k : ℝ) + 1) * largeShiftCos k +
    2 * Real.sqrt (2 * B) * (2 * B * ((k : ℝ) + 1) + 4 * B * ((k : ℝ) + 1) * largeShiftSin k)

/-- Definitional unfolding of `largeShiftConst`. -/
theorem largeShiftConst_def (k : ℕ) :
    largeShiftConst k =
      let B := airyScaleB k
      let C_d := (3 * (k : ℝ) + 1) * B
      let C_cos := 2 * B * C_d + B * C_d ^ 2 / 2 + 4 * B ^ 2 * C_d ^ 3 / 6 +
        2 * B ^ 2 * C_d ^ 4 / 6
      let C_sin := 2 * B * C_d ^ 2 / 2 + B * C_d ^ 3 / 3 + 4 * B ^ 2 * C_d ^ 4 / 24
      8 * B ^ 3 * C_d ^ 6 + 4 * B * ((k : ℝ) + 1) * C_cos +
        2 * Real.sqrt (2 * B) * (2 * B * ((k : ℝ) + 1) + 4 * B * ((k : ℝ) + 1) * C_sin) := by
  rfl

private lemma largeShiftD_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ largeShiftD k := by
  rw [largeShiftD]; exact mul_nonneg (by positivity) (airyScaleB_pos hk).le

private lemma largeShiftCos_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ largeShiftCos k := by
  rw [largeShiftCos]
  have hB : 0 ≤ airyScaleB k := (airyScaleB_pos hk).le
  have hCd := largeShiftD_nonneg hk
  positivity

private lemma largeShiftSin_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ largeShiftSin k := by
  rw [largeShiftSin]
  have hB : 0 ≤ airyScaleB k := (airyScaleB_pos hk).le
  have hCd := largeShiftD_nonneg hk
  positivity

/-- Strict positivity of `largeShiftConst k` for `k ≥ 2`. -/
theorem largeShiftConst_pos {k : ℕ} (hk : 2 ≤ k) : 0 < largeShiftConst k := by
  rw [largeShiftConst]
  have hB := airyScaleB_pos hk
  have hCd := largeShiftD_nonneg hk
  have hCos := largeShiftCos_nonneg hk
  have hSin := largeShiftSin_nonneg hk
  positivity

private lemma cos_fac_large {B C_d z₀ D j t : ℝ} (hB : 0 ≤ B) (hCd : 0 ≤ C_d)
    (hj0 : 0 ≤ j) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hD_eq : D = C_d * t)
    (hBjt1 : 1 ≤ B * j * t) (hz₀_nn : 0 ≤ z₀) (hz₀_le : z₀ ≤ 2 * B * j * t) :
    |z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6 ≤
      (2 * B * C_d + B * C_d ^ 2 / 2 + 4 * B ^ 2 * C_d ^ 3 / 6 +
        2 * B ^ 2 * C_d ^ 4 / 6) * (j * t ^ 2 + j ^ 2 * t ^ 5) := by
  have hCdt_nn : 0 ≤ C_d * t := mul_nonneg hCd ht0
  have ht3_le2 : t ^ 3 ≤ t ^ 2 := by
    calc t ^ 3 = t ^ 2 * t := by ring
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left ht1 (sq_nonneg _)
      _ = t ^ 2 := mul_one _
  have ht6_le5 : t ^ 6 ≤ t ^ 5 := by
    calc t ^ 6 = t ^ 5 * t := by ring
      _ ≤ t ^ 5 * 1 := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 5)
      _ = t ^ 5 := mul_one _
  rw [abs_of_nonneg hz₀_nn, hD_eq]
  have c1 : z₀ * (C_d * t) ≤ (2 * B * C_d) * (j * t ^ 2) := by
    calc z₀ * (C_d * t) ≤ (2 * B * j * t) * (C_d * t) :=
          mul_le_mul_of_nonneg_right hz₀_le hCdt_nn
      _ = (2 * B * C_d) * (j * t ^ 2) := by ring
  have c2 : (C_d * t) ^ 2 / 2 ≤ (B * C_d ^ 2 / 2) * (j * t ^ 2) := by
    calc (C_d * t) ^ 2 / 2 = 1 * (C_d ^ 2 * t ^ 2 / 2) := by ring
      _ ≤ (B * j * t) * (C_d ^ 2 * t ^ 2 / 2) := mul_le_mul_of_nonneg_right hBjt1 (by positivity)
      _ = (B * C_d ^ 2 / 2) * (j * t ^ 3) := by ring
      _ ≤ (B * C_d ^ 2 / 2) * (j * t ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht3_le2 hj0) (by positivity)
  have c3 : z₀ ^ 2 * (C_d * t) ^ 3 / 6 ≤ (4 * B ^ 2 * C_d ^ 3 / 6) * (j ^ 2 * t ^ 5) := by
    calc z₀ ^ 2 * (C_d * t) ^ 3 / 6
        ≤ (2 * B * j * t) ^ 2 * (C_d * t) ^ 3 / 6 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₀_nn hz₀_le 2)
              (pow_nonneg hCdt_nn 3))
            (by norm_num)
      _ = (4 * B ^ 2 * C_d ^ 3 / 6) * (j ^ 2 * t ^ 5) := by ring
  have c4 : z₀ * (C_d * t) ^ 4 / 6 ≤ (2 * B ^ 2 * C_d ^ 4 / 6) * (j ^ 2 * t ^ 5) := by
    calc z₀ * (C_d * t) ^ 4 / 6 = 1 * (z₀ * (C_d * t) ^ 4 / 6) := (one_mul _).symm
      _ ≤ (B * j * t) * ((2 * B * j * t) * (C_d * t) ^ 4 / 6) :=
          mul_le_mul hBjt1
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hz₀_le (pow_nonneg hCdt_nn 4)) (by norm_num))
            (by positivity) (by positivity)
      _ = (2 * B ^ 2 * C_d ^ 4 / 6) * (j ^ 2 * t ^ 6) := by ring
      _ ≤ (2 * B ^ 2 * C_d ^ 4 / 6) * (j ^ 2 * t ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht6_le5 (sq_nonneg _))
            (by positivity)
  have hjt2_nn : 0 ≤ j * t ^ 2 := mul_nonneg hj0 (sq_nonneg t)
  have hj2t5_nn : 0 ≤ j ^ 2 * t ^ 5 := mul_nonneg (sq_nonneg j) (pow_nonneg ht0 5)
  have c1' : (2 * B * C_d) * (j * t ^ 2) ≤ (2 * B * C_d) * (j * t ^ 2 + j ^ 2 * t ^ 5) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hj2t5_nn) (by positivity)
  have c2' : (B * C_d ^ 2 / 2) * (j * t ^ 2) ≤
      (B * C_d ^ 2 / 2) * (j * t ^ 2 + j ^ 2 * t ^ 5) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hj2t5_nn) (by positivity)
  have c3' : (4 * B ^ 2 * C_d ^ 3 / 6) * (j ^ 2 * t ^ 5) ≤
      (4 * B ^ 2 * C_d ^ 3 / 6) * (j * t ^ 2 + j ^ 2 * t ^ 5) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hjt2_nn) (by positivity)
  have c4' : (2 * B ^ 2 * C_d ^ 4 / 6) * (j ^ 2 * t ^ 5) ≤
      (2 * B ^ 2 * C_d ^ 4 / 6) * (j * t ^ 2 + j ^ 2 * t ^ 5) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hjt2_nn) (by positivity)
  linarith only [c1, c2, c3, c4, c1', c2', c3', c4']

private lemma sin_fac_large {B C_d z₀ D j t : ℝ} (hB : 0 ≤ B) (hCd : 0 ≤ C_d)
    (hj0 : 0 ≤ j) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hD_eq : D = C_d * t)
    (hBjt1 : 1 ≤ B * j * t) (hz₀_nn : 0 ≤ z₀) (hz₀_le : z₀ ≤ 2 * B * j * t) :
    |z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24 ≤
      (2 * B * C_d ^ 2 / 2 + B * C_d ^ 3 / 3 + 4 * B ^ 2 * C_d ^ 4 / 24) *
        (j * t ^ 3 + j ^ 2 * t ^ 6) := by
  have hCdt_nn : 0 ≤ C_d * t := mul_nonneg hCd ht0
  have ht4_le3 : t ^ 4 ≤ t ^ 3 := by
    calc t ^ 4 = t ^ 3 * t := by ring
      _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 3)
      _ = t ^ 3 := mul_one _
  rw [abs_of_nonneg hz₀_nn, hD_eq]
  have s1 : z₀ * (C_d * t) ^ 2 / 2 ≤ (2 * B * C_d ^ 2 / 2) * (j * t ^ 3) := by
    calc z₀ * (C_d * t) ^ 2 / 2
        ≤ (2 * B * j * t) * (C_d * t) ^ 2 / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hz₀_le (pow_nonneg hCdt_nn 2)) (by norm_num)
      _ = (2 * B * C_d ^ 2 / 2) * (j * t ^ 3) := by ring
  have s2 : (C_d * t) ^ 3 / 3 ≤ (B * C_d ^ 3 / 3) * (j * t ^ 3) := by
    calc (C_d * t) ^ 3 / 3 = 1 * (C_d ^ 3 * t ^ 3 / 3) := by ring
      _ ≤ (B * j * t) * (C_d ^ 3 * t ^ 3 / 3) := mul_le_mul_of_nonneg_right hBjt1 (by positivity)
      _ = (B * C_d ^ 3 / 3) * (j * t ^ 4) := by ring
      _ ≤ (B * C_d ^ 3 / 3) * (j * t ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht4_le3 hj0) (by positivity)
  have s3 : z₀ ^ 2 * (C_d * t) ^ 4 / 24 ≤ (4 * B ^ 2 * C_d ^ 4 / 24) * (j ^ 2 * t ^ 6) := by
    calc z₀ ^ 2 * (C_d * t) ^ 4 / 24
        ≤ (2 * B * j * t) ^ 2 * (C_d * t) ^ 4 / 24 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₀_nn hz₀_le 2)
              (pow_nonneg hCdt_nn 4))
            (by norm_num)
      _ = (4 * B ^ 2 * C_d ^ 4 / 24) * (j ^ 2 * t ^ 6) := by ring
  have hjt3_nn : 0 ≤ j * t ^ 3 := mul_nonneg hj0 (pow_nonneg ht0 3)
  have hj2t6_nn : 0 ≤ j ^ 2 * t ^ 6 := mul_nonneg (sq_nonneg j) (pow_nonneg ht0 6)
  have s1' : (2 * B * C_d ^ 2 / 2) * (j * t ^ 3) ≤
      (2 * B * C_d ^ 2 / 2) * (j * t ^ 3 + j ^ 2 * t ^ 6) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hj2t6_nn) (by positivity)
  have s2' : (B * C_d ^ 3 / 3) * (j * t ^ 3) ≤
      (B * C_d ^ 3 / 3) * (j * t ^ 3 + j ^ 2 * t ^ 6) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hj2t6_nn) (by positivity)
  have s3' : (4 * B ^ 2 * C_d ^ 4 / 24) * (j ^ 2 * t ^ 6) ≤
      (4 * B ^ 2 * C_d ^ 4 / 24) * (j * t ^ 3 + j ^ 2 * t ^ 6) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hjt3_nn) (by positivity)
  linarith only [s1, s2, s3, s1', s2', s3']

/-- Uniform large-$z_0$ bound on `|airyShiftErr k η j t t₁ x δ δ₀ δlin|` in terms of
`Ai(z₀)` and clean monomials in `(j, t)`. -/
theorem airyShiftErr_large_single {k : ℕ} (hk : 2 ≤ k)
    {η j t t₁ x δ δ₀ δlin C_pdiff C_p U_p : ℝ}
    (hC_p : 0 ≤ C_p) (hU_p : 0 ≤ U_p)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hBt : airyScaleB k * t ≤ 1 / 2)
    (hz₀_ge2 : 2 ≤ airyLargestRoot + airyScaleB k * (j + 1) * t)
    (hD_le : (3 * (k : ℝ) + 1) * airyScaleB k * t ≤ 1)
    (hzD_le : Real.sqrt (airyLargestRoot + airyScaleB k * (j + 1) * t + 1) *
      ((3 * (k : ℝ) + 1) * airyScaleB k * t) ≤ 1)
    (hδ : |δ| ≤ (3 * (k : ℝ) + 1) * airyScaleB k * t)
    (hδ₀ : |δ₀| ≤ (3 * (k : ℝ) + 1) * airyScaleB k * t)
    (hd0 : |δ - δ₀| ≤ 2 * airyScaleB k * ((k : ℝ) + 1) * (j + 1) * t ^ 4)
    (hdl : |δ - δlin| ≤ airyScaleB k * ((k : ℝ) + 1) * (j + 1) * t ^ 7)
    (hpdiff : |polyP k η x t₁ - polyP k η x t| ≤
      C_pdiff * (j * t ^ 5 + j ^ 2 * t ^ 6 + j ^ 3 * t ^ 8 + η * j ^ 4 * t ^ 9))
    (hp : |polyP k η x t| ≤ C_p * U_p) :
    let B := airyScaleB k
    let z₀ := airyLargestRoot + B * (j + 1) * t
    |airyShiftErr k η j t t₁ x δ δ₀ δlin| ≤
      (16 * C_pdiff * (j * t ^ 5 + j ^ 2 * t ^ 6 + j ^ 3 * t ^ 8 + η * j ^ 4 * t ^ 9) +
        C_p * largeShiftConst k * U_p *
          (j ^ 2 * t ^ 6 + j ^ 3 * t ^ 9 +
            j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ))) * Real.airyAi z₀ := by
  intro B z₀
  let C_d := largeShiftD k
  let C_cos := largeShiftCos k
  let C_sin := largeShiftSin k
  let D : ℝ := C_d * t
  have hB_pos : 0 < B := airyScaleB_pos hk
  have hC_d_nn : 0 ≤ C_d := largeShiftD_nonneg hk
  have hC_cos_nn : 0 ≤ C_cos := largeShiftCos_nonneg hk
  have hC_sin_nn : 0 ≤ C_sin := largeShiftSin_nonneg hk
  have hD_nn : 0 ≤ D := mul_nonneg hC_d_nn ht0.le
  obtain ⟨hj1, hBjt1, hz₀_le, _, _⟩ := z0_large_geom_bounds hk ht0 hBt hz₀_ge2
  change 1 ≤ j at hj1
  change 1 ≤ B * j * t at hBjt1
  change z₀ ≤ 2 * B * j * t at hz₀_le
  change D ≤ 1 at hD_le
  change |δ| ≤ D at hδ
  change |δ₀| ≤ D at hδ₀
  change Real.sqrt (z₀ + 1) * D ≤ 1 at hzD_le
  have hj0 : 0 ≤ j := by linarith
  have hj_pos : 0 < j := by linarith
  have hz₀_nn : 0 ≤ z₀ := by linarith
  have hAi_z0_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg hz₀_nn
  obtain ⟨hAi_sh, hAip0, htay⟩ := airyAi_large_aux hz₀_ge2 hD_le hδ hzD_le
  have hsqrt_z0 := sqrt_z0_le_large hB_pos.le hj0 hz₀_le
  have hAip0' : |deriv Real.airyAi z₀| ≤
      2 * Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * Real.airyAi z₀ := by
    refine hAip0.trans (mul_le_mul_of_nonneg_right ?_ hAi_z0_pos.le)
    calc 2 * Real.sqrt z₀
        ≤ 2 * (Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_z0 (by norm_num)
      _ = 2 * Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by ring
  have hbase := abs_airyShiftErr_le (η := η) (t₁ := t₁) (x := x) (δlin := δlin)
    hδ hδ₀ hAi_sh (by rw [abs_of_pos hAi_z0_pos]) hAip0' htay
  have hj1_le_2j : j + 1 ≤ 2 * j := by linarith
  have hd0' : |δ - δ₀| ≤ 4 * B * ((k : ℝ) + 1) * (j * t ^ 4) := by
    refine hd0.trans ?_
    calc 2 * B * ((k : ℝ) + 1) * (j + 1) * t ^ 4
        ≤ 2 * B * ((k : ℝ) + 1) * (2 * j) * t ^ 4 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hj1_le_2j (by positivity)) (by positivity)
      _ = 4 * B * ((k : ℝ) + 1) * (j * t ^ 4) := by ring
  have hdl' : |δ - δlin| ≤ 2 * B * ((k : ℝ) + 1) * (j * t ^ 7) := by
    refine hdl.trans ?_
    calc B * ((k : ℝ) + 1) * (j + 1) * t ^ 7
        ≤ B * ((k : ℝ) + 1) * (2 * j) * t ^ 7 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hj1_le_2j (by positivity)) (by positivity)
      _ = 2 * B * ((k : ℝ) + 1) * (j * t ^ 7) := by ring
  have hcos_fac : |z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6 ≤
      C_cos * (j * t ^ 2 + j ^ 2 * t ^ 5) :=
    cos_fac_large hB_pos.le hC_d_nn hj0 ht0.le ht1.le rfl hBjt1 hz₀_nn hz₀_le
  have hsin_fac : |z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24 ≤
      C_sin * (j * t ^ 3 + j ^ 2 * t ^ 6) :=
    sin_fac_large hB_pos.le hC_d_nn hj0 ht0.le ht1.le rfl hBjt1 hz₀_nn hz₀_le
  obtain ⟨M, hM_nn, hM_eq⟩ : ∃ M ≥ 0,
      j ^ 2 * t ^ 6 + j ^ 3 * t ^ 9 +
        j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
        j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
        j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) = M :=
    ⟨_, by positivity, rfl⟩
  have hj2t6_nn : 0 ≤ j ^ 2 * t ^ 6 := mul_nonneg (sq_nonneg j) (pow_nonneg ht0.le 6)
  have hj3t9_nn : 0 ≤ j ^ 3 * t ^ 9 := mul_nonneg (pow_nonneg hj0 3) (pow_nonneg ht0.le 9)
  have hj32_nn : 0 ≤ j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hj0 _) (Real.rpow_nonneg ht0.le _)
  have hj52_nn : 0 ≤ j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hj0 _) (Real.rpow_nonneg ht0.le _)
  have hj72_nn : 0 ≤ j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hj0 _) (Real.rpow_nonneg ht0.le _)
  have hterm_tay : z₀ ^ 3 * D ^ 6 ≤ (8 * B ^ 3 * C_d ^ 6) * M := by
    have h1 : z₀ ^ 3 * D ^ 6 ≤ (8 * B ^ 3 * C_d ^ 6) * (j ^ 3 * t ^ 9) := by
      calc z₀ ^ 3 * D ^ 6
          ≤ (2 * B * j * t) ^ 3 * (C_d * t) ^ 6 :=
            mul_le_mul (pow_le_pow_left₀ hz₀_nn hz₀_le 3) le_rfl (pow_nonneg hD_nn 6)
              (pow_nonneg (by positivity) 3)
        _ = (8 * B ^ 3 * C_d ^ 6) * (j ^ 3 * t ^ 9) := by ring
    have h2 : j ^ 3 * t ^ 9 ≤ M := by
      rw [← hM_eq]; linarith only [hj2t6_nn, hj32_nn, hj52_nn, hj72_nn]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hterm_cos : |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) ≤
      (4 * B * ((k : ℝ) + 1) * C_cos) * M := by
    have hcos_nn : 0 ≤ |z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6 := by
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> positivity
    have hmul := mul_le_mul hd0' hcos_fac hcos_nn (by positivity)
    have heq : 4 * B * ((k : ℝ) + 1) * (j * t ^ 4) * (C_cos * (j * t ^ 2 + j ^ 2 * t ^ 5)) =
        (4 * B * ((k : ℝ) + 1) * C_cos) * (j ^ 2 * t ^ 6 + j ^ 3 * t ^ 9) := by ring
    have h2 : j ^ 2 * t ^ 6 + j ^ 3 * t ^ 9 ≤ M := by
      rw [← hM_eq]; linarith only [hj32_nn, hj52_nn, hj72_nn]
    exact (hmul.trans_eq heq).trans (mul_le_mul_of_nonneg_left h2
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_pos.le) (by positivity)) hC_cos_nn))
  have hp32 : j ^ 1 * t ^ 7 * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) =
      j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) :=
    mul_rpow_nat_half hj_pos ht0 1 7 (by norm_num) (by norm_num)
  have hp52 : j ^ 2 * t ^ 7 * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) =
      j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) :=
    mul_rpow_nat_half hj_pos ht0 2 7 (by norm_num) (by norm_num)
  have hp72 : j ^ 3 * t ^ 10 * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) =
      j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) :=
    mul_rpow_nat_half hj_pos ht0 3 10 (by norm_num) (by norm_num)
  have hterm_sin : (|δ - δlin| +
        |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)) *
        (2 * Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * Real.airyAi z₀) ≤
      (2 * Real.sqrt (2 * B) * (2 * B * ((k : ℝ) + 1) + 4 * B * ((k : ℝ) + 1) * C_sin)) *
        M * Real.airyAi z₀ := by
    have hsin_nn : 0 ≤ |z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24 := by
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> positivity
    have hmul0 := mul_le_mul hd0' hsin_fac hsin_nn (by positivity)
    have hsin_eq : 4 * B * ((k : ℝ) + 1) * (j * t ^ 4) * (C_sin * (j * t ^ 3 + j ^ 2 * t ^ 6)) =
        4 * B * ((k : ℝ) + 1) * C_sin * (j ^ 2 * t ^ 7 + j ^ 3 * t ^ 10) := by ring
    have hsum_sin : |δ - δlin| +
        |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24) ≤
        2 * B * ((k : ℝ) + 1) * (j ^ 1 * t ^ 7) +
          4 * B * ((k : ℝ) + 1) * C_sin * (j ^ 2 * t ^ 7 + j ^ 3 * t ^ 10) := by
      rw [pow_one]; exact add_le_add hdl' (hmul0.trans_eq hsin_eq)
    have hmul1 := mul_le_mul_of_nonneg_right hsum_sin
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (2 * B)))
        (Real.rpow_nonneg hj0 (1 / 2 : ℝ))) (Real.rpow_nonneg ht0.le (1 / 2 : ℝ)))
        hAi_z0_pos.le)
    have h_expand : (2 * B * ((k : ℝ) + 1) * (j ^ 1 * t ^ 7) +
          4 * B * ((k : ℝ) + 1) * C_sin * (j ^ 2 * t ^ 7 + j ^ 3 * t ^ 10)) *
          (2 * Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * Real.airyAi z₀) =
        2 * Real.sqrt (2 * B) * (2 * B * ((k : ℝ) + 1) * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) +
          4 * B * ((k : ℝ) + 1) * C_sin *
            (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ))) *
          Real.airyAi z₀ := by
      rw [← hp32, ← hp52, ← hp72]; ring
    have hm32 : j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) ≤ M := by
      rw [← hM_eq]; linarith only [hj2t6_nn, hj3t9_nn, hj52_nn, hj72_nn]
    have hm5272 : j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) ≤ M := by
      rw [← hM_eq]; linarith only [hj2t6_nn, hj3t9_nn, hj32_nn]
    have hcomb : 2 * B * ((k : ℝ) + 1) * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) +
        4 * B * ((k : ℝ) + 1) * C_sin *
          (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤
        (2 * B * ((k : ℝ) + 1) + 4 * B * ((k : ℝ) + 1) * C_sin) * M := by
      have a1 := mul_le_mul_of_nonneg_left hm32 (by positivity : 0 ≤ 2 * B * ((k : ℝ) + 1))
      have hk1_nn : 0 ≤ (k : ℝ) + 1 := by positivity
      have a2 := mul_le_mul_of_nonneg_left hm5272
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB_pos.le) hk1_nn)
          hC_sin_nn)
      linarith only [a1, a2]
    have hcomb_mul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg zero_le_two (Real.sqrt_nonneg (2 * B)))
    have hcomb_ai := mul_le_mul_of_nonneg_right hcomb_mul hAi_z0_pos.le
    exact hmul1.trans ((h_expand ▸ hcomb_ai).trans_eq
      (congrArg (· * Real.airyAi z₀) (mul_assoc (2 * Real.sqrt (2 * B)) _ M).symm))
  have h1 : |polyP k η x t₁ - polyP k η x t| * (16 * Real.airyAi z₀) ≤
      (16 * C_pdiff * (j * t ^ 5 + j ^ 2 * t ^ 6 + j ^ 3 * t ^ 8 + η * j ^ 4 * t ^ 9)) *
        Real.airyAi z₀ := by
    have hmul := mul_le_mul_of_nonneg_right hpdiff
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hAi_z0_pos.le)
    exact hmul.trans_eq (by ring)
  have h2_inner : z₀ ^ 3 * D ^ 6 * Real.airyAi z₀ +
      |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) *
        Real.airyAi z₀ +
      (|δ - δlin| + |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)) *
        (2 * Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * Real.airyAi z₀) ≤
      largeShiftConst k * M * Real.airyAi z₀ := by
    have a1 := mul_le_mul_of_nonneg_right hterm_tay hAi_z0_pos.le
    have a2 := mul_le_mul_of_nonneg_right hterm_cos hAi_z0_pos.le
    have hCsh_eq : (8 * B ^ 3 * C_d ^ 6) * M * Real.airyAi z₀ +
        (4 * B * ((k : ℝ) + 1) * C_cos) * M * Real.airyAi z₀ +
        (2 * Real.sqrt (2 * B) * (2 * B * ((k : ℝ) + 1) + 4 * B * ((k : ℝ) + 1) * C_sin)) *
          M * Real.airyAi z₀ = largeShiftConst k * M * Real.airyAi z₀ := by
      rw [largeShiftConst]
      dsimp only [B, C_d, C_cos, C_sin]
      ring
    linarith only [a1, a2, hterm_sin, hCsh_eq]
  have h2_lhs_nn : 0 ≤ z₀ ^ 3 * D ^ 6 * Real.airyAi z₀ +
      |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) *
        Real.airyAi z₀ +
      (|δ - δlin| + |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)) *
        (2 * Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * Real.airyAi z₀) := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (mul_nonneg (pow_nonneg hz₀_nn 3) (pow_nonneg hD_nn 6)) hAi_z0_pos.le
    · refine mul_nonneg (mul_nonneg (abs_nonneg _) ?_) hAi_z0_pos.le
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> positivity
    · refine mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) ?_)) ?_
      · refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> positivity
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
          (Real.rpow_nonneg hj0 _)) (Real.rpow_nonneg ht0.le _)) hAi_z0_pos.le
  have h2 : |polyP k η x t| * (z₀ ^ 3 * D ^ 6 * Real.airyAi z₀ +
      |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) *
        Real.airyAi z₀ +
      (|δ - δlin| + |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)) *
        (2 * Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * Real.airyAi z₀)) ≤
      (C_p * largeShiftConst k * U_p * M) * Real.airyAi z₀ := by
    have hmul := mul_le_mul hp h2_inner h2_lhs_nn (mul_nonneg hC_p hU_p)
    exact hmul.trans_eq (real_prod_mul_assoc_eq C_p U_p (largeShiftConst k) M (Real.airyAi z₀))
  refine hbase.trans ?_
  have hsum := add_le_add h1 h2
  have hrhs : (16 * C_pdiff * (j * t ^ 5 + j ^ 2 * t ^ 6 + j ^ 3 * t ^ 8 + η * j ^ 4 * t ^ 9)) *
        Real.airyAi z₀ + (C_p * largeShiftConst k * U_p * M) * Real.airyAi z₀ =
      (16 * C_pdiff * (j * t ^ 5 + j ^ 2 * t ^ 6 + j ^ 3 * t ^ 8 + η * j ^ 4 * t ^ 9) +
        C_p * largeShiftConst k * U_p * M) * Real.airyAi z₀ := (add_mul _ _ _).symm
  exact (hsum.trans_eq hrhs).trans_eq (by rw [← hM_eq])

private lemma rpow_half_nat_eq {x : ℝ} (hx : 0 < x) (a : ℕ) :
    x ^ ((a : ℝ) / 2) = if a % 2 = 0 then x ^ (a / 2)
      else x ^ (a / 2) * x ^ (1 / 2 : ℝ) := by
  split_ifs with h
  · have ha : a = 2 * (a / 2) := by omega
    conv_lhs => rw [ha]
    push_cast
    rw [show (2 : ℝ) * ((a / 2 : ℕ) : ℝ) / 2 = ((a / 2 : ℕ) : ℝ) by ring, Real.rpow_natCast]
  · have ha : a = 2 * (a / 2) + 1 := by omega
    conv_lhs => rw [ha]
    push_cast
    rw [show (2 * ((a / 2 : ℕ) : ℝ) + 1) / 2 = ((a / 2 : ℕ) : ℝ) + 1 / 2 by ring,
      Real.rpow_add hx, Real.rpow_natCast]

private lemma tilde_mono_dom {j t ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (ht1 : t < 1)
    (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-2 + 3 * ε)) {ea eb : ℕ} (hok : okHalfTilde ea eb = true)
    {lhs : ℝ} (hlhs : lhs = j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2)) :
    lhs ≤ t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
      (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by
  rw [hlhs]
  exact halfMono_tilde_dom hε ht0 ht1 hj1 hj_ub hok

/-- Large-$z_0$ half-integer monomial domination for all `tilde`-regime shift and difference
monomials when `1 ≤ j ≤ t ^ (-2 + 3 * ε)`. -/
theorem tilde_large_err_monomials {j t ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (ht1 : t < 1)
    (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-2 + 3 * ε)) :
    let U := t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
      (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
    j * t ^ 5 ≤ U ∧
    j ^ 2 * t ^ 6 ≤ U ∧
    j ^ 3 * t ^ 8 ≤ U ∧
    (1 + j ^ 2 * t ^ 3) * (j ^ 2 * t ^ 6) ≤ 2 * U ∧
    (1 + j ^ 2 * t ^ 3) * (j ^ 3 * t ^ 9) ≤ 2 * U ∧
    (1 + j ^ 2 * t ^ 3) * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ≤ 2 * U ∧
    (1 + j ^ 2 * t ^ 3) * (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ≤ 2 * U ∧
    (1 + j ^ 2 * t ^ 3) * (j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤ 2 * U := by
  intro U
  have hj0 : 0 < j := by linarith
  have m10 : j * t ^ 5 ≤ U := tilde_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfTilde 2 10 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m26 : j ^ 2 * t ^ 6 ≤ U := tilde_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfTilde 4 12 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m38 : j ^ 3 * t ^ 8 ≤ U := tilde_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfTilde 6 16 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m49 : j ^ 4 * t ^ 9 ≤ U := tilde_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfTilde 8 18 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m39 : j ^ 3 * t ^ 9 ≤ U := tilde_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfTilde 6 18 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m512 : j ^ 5 * t ^ 12 ≤ U := tilde_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfTilde 10 24 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m315 : j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) ≤ U :=
    halfMono_tilde_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfTilde 3 15 = true)
  have m721 : j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) ≤ U :=
    halfMono_tilde_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfTilde 7 21 = true)
  have m515 : j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) ≤ U :=
    halfMono_tilde_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfTilde 5 15 = true)
  have m921 : j ^ (9 / 2 : ℝ) * t ^ (21 / 2 : ℝ) ≤ U :=
    halfMono_tilde_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfTilde 9 21 = true)
  have m1127 : j ^ (11 / 2 : ℝ) * t ^ (27 / 2 : ℝ) ≤ U :=
    halfMono_tilde_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfTilde 11 27 = true)
  have p32 : j ^ 2 * t ^ 3 * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) =
      j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 2 3 (by norm_num) (by norm_num)
  have p52 : j ^ 2 * t ^ 3 * (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) =
      j ^ (9 / 2 : ℝ) * t ^ (21 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 2 3 (by norm_num) (by norm_num)
  have p72 : j ^ 2 * t ^ 3 * (j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) =
      j ^ (11 / 2 : ℝ) * t ^ (27 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 2 3 (by norm_num) (by norm_num)
  refine ⟨m10, m26, m38, ?_, ?_, ?_, ?_, ?_⟩
  · calc (1 + j ^ 2 * t ^ 3) * (j ^ 2 * t ^ 6) = j ^ 2 * t ^ 6 + j ^ 4 * t ^ 9 := by ring
      _ ≤ U + U := add_le_add m26 m49
      _ = 2 * U := by ring
  · calc (1 + j ^ 2 * t ^ 3) * (j ^ 3 * t ^ 9) = j ^ 3 * t ^ 9 + j ^ 5 * t ^ 12 := by ring
      _ ≤ U + U := add_le_add m39 m512
      _ = 2 * U := by ring
  · calc (1 + j ^ 2 * t ^ 3) * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
        = j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            j ^ 2 * t ^ 3 * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by ring
      _ = j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) := by rw [p32]
      _ ≤ U + U := add_le_add m315 m721
      _ = 2 * U := by ring
  · calc (1 + j ^ 2 * t ^ 3) * (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
        = j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            j ^ 2 * t ^ 3 * (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by ring
      _ = j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) + j ^ (9 / 2 : ℝ) * t ^ (21 / 2 : ℝ) := by rw [p52]
      _ ≤ U + U := add_le_add m515 m921
      _ = 2 * U := by ring
  · calc (1 + j ^ 2 * t ^ 3) * (j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ))
        = j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) +
            j ^ 2 * t ^ 3 * (j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) := by ring
      _ = j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) + j ^ (11 / 2 : ℝ) * t ^ (27 / 2 : ℝ) := by rw [p72]
      _ ≤ U + U := add_le_add m721 m1127
      _ = 2 * U := by ring

private lemma hat_mono_dom {j t ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (ht1 : t < 1)
    (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-3 + 3 * ε)) {ea eb : ℕ} (hok : okHalfHat ea eb = true)
    {lhs : ℝ} (hlhs : lhs = j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2)) :
    lhs ≤ t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
      (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
        j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) := by
  rw [hlhs]
  exact halfMono_hat_dom hε ht0 ht1 hj1 hj_ub hok

/-- Large-$z_0$ half-integer monomial domination for all `hat`-regime shift and difference
monomials when `1 ≤ j ≤ t ^ (-3 + 3 * ε)`. -/
theorem hat_large_err_monomials {j t ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (ht1 : t < 1)
    (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-3 + 3 * ε)) :
    let U := t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
      (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
        j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ))
    j * t ^ 5 ≤ U ∧
    j ^ 2 * t ^ 6 ≤ U ∧
    j ^ 3 * t ^ 8 ≤ U ∧
    j ^ 4 * t ^ 9 ≤ U ∧
    (1 + j ^ 4 * t ^ 6) * (j ^ 2 * t ^ 6) ≤ 2 * U ∧
    (1 + j ^ 4 * t ^ 6) * (j ^ 3 * t ^ 9) ≤ 2 * U ∧
    (1 + j ^ 4 * t ^ 6) * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ≤ 2 * U ∧
    (1 + j ^ 4 * t ^ 6) * (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ≤ 2 * U ∧
    (1 + j ^ 4 * t ^ 6) * (j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤ 2 * U := by
  intro U
  have hj0 : 0 < j := by linarith
  have m10 : j * t ^ 5 ≤ U := hat_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfHat 2 10 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m26 : j ^ 2 * t ^ 6 ≤ U := hat_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfHat 4 12 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m38 : j ^ 3 * t ^ 8 ≤ U := hat_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfHat 6 16 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m49 : j ^ 4 * t ^ 9 ≤ U := hat_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfHat 8 18 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m612 : j ^ 6 * t ^ 12 ≤ U := hat_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfHat 12 24 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m39 : j ^ 3 * t ^ 9 ≤ U := hat_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfHat 6 18 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m715 : j ^ 7 * t ^ 15 ≤ U := hat_mono_dom hε ht0 ht1 hj1 hj_ub
    (by decide : okHalfHat 14 30 = true)
    (by simp only [rpow_half_nat_eq hj0, rpow_half_nat_eq ht0]; norm_num)
  have m315 : j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) ≤ U :=
    halfMono_hat_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfHat 3 15 = true)
  have m1127 : j ^ (11 / 2 : ℝ) * t ^ (27 / 2 : ℝ) ≤ U :=
    halfMono_hat_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfHat 11 27 = true)
  have m515 : j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) ≤ U :=
    halfMono_hat_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfHat 5 15 = true)
  have m1327 : j ^ (13 / 2 : ℝ) * t ^ (27 / 2 : ℝ) ≤ U :=
    halfMono_hat_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfHat 13 27 = true)
  have m721 : j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) ≤ U :=
    halfMono_hat_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfHat 7 21 = true)
  have m1533 : j ^ (15 / 2 : ℝ) * t ^ (33 / 2 : ℝ) ≤ U :=
    halfMono_hat_dom hε ht0 ht1 hj1 hj_ub (by decide : okHalfHat 15 33 = true)
  have p32 : j ^ 4 * t ^ 6 * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) =
      j ^ (11 / 2 : ℝ) * t ^ (27 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 4 6 (by norm_num) (by norm_num)
  have p52 : j ^ 4 * t ^ 6 * (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) =
      j ^ (13 / 2 : ℝ) * t ^ (27 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 4 6 (by norm_num) (by norm_num)
  have p72 : j ^ 4 * t ^ 6 * (j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) =
      j ^ (15 / 2 : ℝ) * t ^ (33 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 4 6 (by norm_num) (by norm_num)
  refine ⟨m10, m26, m38, m49, ?_, ?_, ?_, ?_, ?_⟩
  · calc (1 + j ^ 4 * t ^ 6) * (j ^ 2 * t ^ 6) = j ^ 2 * t ^ 6 + j ^ 6 * t ^ 12 := by ring
      _ ≤ U + U := add_le_add m26 m612
      _ = 2 * U := by ring
  · calc (1 + j ^ 4 * t ^ 6) * (j ^ 3 * t ^ 9) = j ^ 3 * t ^ 9 + j ^ 7 * t ^ 15 := by ring
      _ ≤ U + U := add_le_add m39 m715
      _ = 2 * U := by ring
  · calc (1 + j ^ 4 * t ^ 6) * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
        = j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            j ^ 4 * t ^ 6 * (j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by ring
      _ = j ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) + j ^ (11 / 2 : ℝ) * t ^ (27 / 2 : ℝ) := by rw [p32]
      _ ≤ U + U := add_le_add m315 m1127
      _ = 2 * U := by ring
  · calc (1 + j ^ 4 * t ^ 6) * (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
        = j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            j ^ 4 * t ^ 6 * (j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by ring
      _ = j ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) + j ^ (13 / 2 : ℝ) * t ^ (27 / 2 : ℝ) := by rw [p52]
      _ ≤ U + U := add_le_add m515 m1327
      _ = 2 * U := by ring
  · calc (1 + j ^ 4 * t ^ 6) * (j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ))
        = j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) +
            j ^ 4 * t ^ 6 * (j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) := by ring
      _ = j ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ) + j ^ (15 / 2 : ℝ) * t ^ (33 / 2 : ℝ) := by rw [p72]
      _ ≤ U + U := add_le_add m721 m1533
      _ = 2 * U := by ring

/-- Shifted-coordinate bounds `|j - 1| ≤ k * j` and `|j + k - 1| ≤ k * j` for `2 ≤ k` and
`1 ≤ j`. -/
theorem large_z0_shift_coords {k : ℕ} (hk : 2 ≤ k) {j : ℝ} (hj1 : 1 ≤ j) :
    |j - 1| ≤ (k : ℝ) * j ∧ |j + (k : ℝ) - 1| ≤ (k : ℝ) * j := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : |j - 1| ≤ (k : ℝ) * j := by
    rw [abs_of_nonneg (by linarith)]
    have hjk : j ≤ (k : ℝ) * j := le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  have h2 : |j + (k : ℝ) - 1| ≤ (k : ℝ) * j := by
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  exact ⟨h1, h2⟩

/-- Leading negative-derivative Airy bound for the `c₃,₇` term at `η = 0` when `z₀ ≥ 2`. -/
theorem tilde_neg_c37_le {k : ℕ} (hk : 2 ≤ k) {j t z₀ : ℝ}
    (hj0 : 0 < j) (ht0 : 0 < t) (hz₀_ge2 : 2 ≤ z₀)
    (hz₀_lo : 2 * airyScaleB k / (2 - airyLargestRoot) * (j * t) ≤ z₀) :
    let B := airyScaleB k
    let c37 := 4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
      (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - 0)
    c37 * j ^ 3 * t ^ 7 * deriv Real.airyAi z₀ ≤
      -(c37 * Real.sqrt (2 * B / (2 - airyLargestRoot))) *
        (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) * Real.airyAi z₀ := by
  intro B c37
  have hB_pos : 0 < B := airyScaleB_pos hk
  have ha1_neg : airyLargestRoot < 0 := airyLargestRoot_neg
  have hc37_pos : 0 < c37 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    dsimp [c37]; rw [sub_zero]; positivity
  have hAi_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg (by linarith)
  have hder := neg_deriv_airyAi_gt_sqrt_mul hz₀_ge2
  have hsqrt_lo : Real.sqrt (2 * B / (2 - airyLargestRoot)) *
      (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) ≤ Real.sqrt z₀ := by
    calc Real.sqrt (2 * B / (2 - airyLargestRoot)) * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))
        = Real.sqrt (2 * B / (2 - airyLargestRoot)) * Real.sqrt (j * t) := by
          rw [Real.sqrt_mul hj0.le, Real.sqrt_eq_rpow j, Real.sqrt_eq_rpow t]
      _ = Real.sqrt (2 * B / (2 - airyLargestRoot) * (j * t)) :=
          (Real.sqrt_mul (div_pos (mul_pos zero_lt_two hB_pos) (by linarith)).le (j * t)).symm
      _ ≤ Real.sqrt z₀ := Real.sqrt_le_sqrt hz₀_lo
  have hder_le : deriv Real.airyAi z₀ ≤
      -Real.sqrt (2 * B / (2 - airyLargestRoot)) *
        (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.airyAi z₀ := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt_lo hAi_pos.le
    linarith only [hder, hmul]
  have hp72 : j ^ 3 * t ^ 7 * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) =
      j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 3 7 (by norm_num) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hder_le (by positivity : 0 ≤ c37 * j ^ 3 * t ^ 7)
  refine hmul.trans_eq ?_
  calc c37 * j ^ 3 * t ^ 7 *
        (-Real.sqrt (2 * B / (2 - airyLargestRoot)) *
          (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.airyAi z₀)
      = -(c37 * Real.sqrt (2 * B / (2 - airyLargestRoot))) *
          (j ^ 3 * t ^ 7 * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) * Real.airyAi z₀ := by ring
    _ = _ := by rw [hp72]

/-- Leading positive `-deriv Ai(z₀)` bounds for the `c₃,₇` and `c₅,₁₀` terms when
`η > (k + 2)^2 / (72 * (k - 1)^2)` and `z₀ ≥ 2`. -/
theorem hat_pos_c37_c510_ge {k : ℕ} (hk : 2 ≤ k) {η : ℝ}
    (hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η)
    {j t z₀ : ℝ} (hj0 : 0 < j) (ht0 : 0 < t) (hz₀_ge2 : 2 ≤ z₀)
    (hz₀_lo : 2 * airyScaleB k / (2 - airyLargestRoot) * (j * t) ≤ z₀) :
    let B := airyScaleB k
    let c37 := 4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
      (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - η)
    let c510 := -(B * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * η
    ((-c37) * Real.sqrt (2 * B / (2 - airyLargestRoot))) *
        (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) * Real.airyAi z₀ ≤
      c37 * j ^ 3 * t ^ 7 * deriv Real.airyAi z₀ ∧
    ((-c510) * Real.sqrt (2 * B / (2 - airyLargestRoot))) *
        (j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) * Real.airyAi z₀ ≤
      c510 * j ^ 5 * t ^ 10 * deriv Real.airyAi z₀ := by
  intro B c37 c510
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have hB_pos : 0 < B := airyScaleB_pos hk
  have ha1_neg : airyLargestRoot < 0 := airyLargestRoot_neg
  have hη_pos : 0 < η := lt_trans (by positivity) hη
  have hc37_pos : 0 < -c37 := by
    dsimp [c37]
    have hneg : 0 < η - ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) := sub_pos.mpr hη
    have hmul : 0 < 4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (η - ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2)) := by positivity
    linarith only [hmul]
  have hc510_pos : 0 < -c510 := by
    dsimp [c510]
    have hmul : 0 < (B * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * η := by positivity
    linarith only [hmul]
  have hAi_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg (by linarith)
  have hder := neg_deriv_airyAi_gt_sqrt_mul hz₀_ge2
  have hsqrt_lo : Real.sqrt (2 * B / (2 - airyLargestRoot)) *
      (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) ≤ Real.sqrt z₀ := by
    calc Real.sqrt (2 * B / (2 - airyLargestRoot)) * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))
        = Real.sqrt (2 * B / (2 - airyLargestRoot)) * Real.sqrt (j * t) := by
          rw [Real.sqrt_mul hj0.le, Real.sqrt_eq_rpow j, Real.sqrt_eq_rpow t]
      _ = Real.sqrt (2 * B / (2 - airyLargestRoot) * (j * t)) :=
          (Real.sqrt_mul (div_pos (mul_pos zero_lt_two hB_pos) (by linarith)).le (j * t)).symm
      _ ≤ Real.sqrt z₀ := Real.sqrt_le_sqrt hz₀_lo
  have hder_lo : Real.sqrt (2 * B / (2 - airyLargestRoot)) *
      (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.airyAi z₀ ≤ -deriv Real.airyAi z₀ := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt_lo hAi_pos.le
    linarith only [hder, hmul]
  have hp72 : j ^ 3 * t ^ 7 * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) =
      j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 3 7 (by norm_num) (by norm_num)
  have hp112 : j ^ 5 * t ^ 10 * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) =
      j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ) :=
    mul_rpow_nat_half hj0 ht0 5 10 (by norm_num) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hder_lo (by positivity : 0 ≤ (-c37) * j ^ 3 * t ^ 7)
  have h2 := mul_le_mul_of_nonneg_left hder_lo (by positivity : 0 ≤ (-c510) * j ^ 5 * t ^ 10)
  refine ⟨?_, ?_⟩
  · have hlhs : (-c37 * Real.sqrt (2 * B / (2 - airyLargestRoot))) *
        (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) * Real.airyAi z₀ =
        (-c37) * j ^ 3 * t ^ 7 * (Real.sqrt (2 * B / (2 - airyLargestRoot)) *
          (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.airyAi z₀) := by
      rw [← hp72]; ring
    exact hlhs.trans_le (h1.trans_eq (by ring))
  · have hlhs : (-c510 * Real.sqrt (2 * B / (2 - airyLargestRoot))) *
        (j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) * Real.airyAi z₀ =
        (-c510) * j ^ 5 * t ^ 10 * (Real.sqrt (2 * B / (2 - airyLargestRoot)) *
          (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.airyAi z₀) := by
      rw [← hp112]; ring
    exact hlhs.trans_le (h2.trans_eq (by ring))

end Papers.arxiv_2404_08415

end
