module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.ExplicitBoundsPoly

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domination Algebra and Prefactor Positivity for Explicit Airy Bounds

Algebraic approximation bounds for $(i - 1)^{-1/3}$, uniform strict positivity of the upper
polynomial prefactor `polyP k η j t` for $\eta > \frac{(k+2)^2}{72(k-1)^2}$, and monomial
domination inequalities for sparse `Poly5` polynomials in both bounded-$z_0$ and large-$z_0$
regimes (`arXiv:2404.08415v1`, Section 3.3).

## Main declarations

- `rpow_sub_one_neg_one_third_bounds`: $(i - 1)^{-1/3}$ two-sided Taylor approximations.
- `polyP_hat_pos`: uniform positivity `polyP k η j t ≥ 1 / 4` for
  $\eta > \frac{(k+2)^2}{72(k-1)^2}$.
- `rpow_weighted_le_add`, `halfMono_tilde_dom`, `halfMono_hat_dom`: weighted GA and half-integer
  exponent domination bounds.
- `poly5Const`, `poly5MaxJdeg`, `abs_evalPoly5_boundedAi`, `abs_evalPoly5_boundedAip`,
  `abs_evalPoly5_tilde_dom`, `abs_evalPoly5_tildePrefRem_dom`, `abs_evalPoly5_hat_dom`:
  L1 bounds on `|evalPoly5 B a₁ η j t P|` across all regimes.
-/

public section

namespace Papers.arxiv_2404_08415

/-! ### 1. Algebraic Bounds for `(i - 1)^(-1/3)` and `polyP_hat_pos` -/

private lemma cube_approx_bounds {r u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 1 / 2)
    (hr_pos : 0 < r) (hr3_eq : r ^ 3 * (1 - u) = 1) :
    0 ≤ r - 1 ∧ r - 1 ≤ 2 * u ∧ 0 ≤ r - (1 + u / 3) ∧ r - (1 + u / 3) ≤ u ^ 2 := by
  have hr_ge1 : 1 ≤ r := by
    by_contra! hlt
    have hr3_lt1 : r ^ 3 < 1 := by nlinarith [sq_nonneg r]
    have h1mu_lt1 : 1 - u < 1 := by linarith
    have : r ^ 3 * (1 - u) < 1 := by nlinarith
    linarith
  have hr3_le2 : r ^ 3 ≤ 2 := by nlinarith
  have hr_lt2 : r ≤ 2 := by
    by_contra! hgt
    have hfac : r ^ 3 - 8 = (r - 2) * (r ^ 2 + 2 * r + 4) := by ring
    have hpos : 0 < (r - 2) * (r ^ 2 + 2 * r + 4) := mul_pos (by linarith) (by nlinarith)
    linarith
  have hpoly_diff : (r - (1 + u / 3)) * (r ^ 2 + r * (1 + u / 3) + (1 + u / 3) ^ 2) =
      r ^ 3 - (1 + u / 3) ^ 3 := by ring
  have h1mu : 1 - u ≠ 0 := by linarith
  have hr3_sub : r ^ 3 - (1 + u / 3) ^ 3 =
      u ^ 2 * (2 / 3 + 8 / 27 * u + 1 / 27 * u ^ 2) / (1 - u) := by
    have hr3 : r ^ 3 = 1 / (1 - u) := eq_div_of_mul_eq h1mu hr3_eq
    rw [hr3]; field_simp [h1mu]; ring
  have hden_ge3 : 3 ≤ r ^ 2 + r * (1 + u / 3) + (1 + u / 3) ^ 2 := by nlinarith
  have hdiff_nn : 0 ≤ r - (1 + u / 3) := by
    have hr3_ge : 0 ≤ r ^ 3 - (1 + u / 3) ^ 3 := by
      rw [hr3_sub]
      exact div_nonneg (mul_nonneg (sq_nonneg u) (by nlinarith [sq_nonneg u])) (by linarith)
    nlinarith
  have hdiff_le : r - (1 + u / 3) ≤ u ^ 2 := by
    have hquad : 2 / 3 + 8 / 27 * u + 1 / 27 * u ^ 2 ≤ 3 * (1 - u) := by
      nlinarith [sq_nonneg u]
    have hmul := mul_le_mul_of_nonneg_left hquad (sq_nonneg u)
    have hnum_le : r ^ 3 - (1 + u / 3) ^ 3 ≤ 3 * u ^ 2 := by
      rw [hr3_sub, div_le_iff₀ (by linarith)]
      linarith
    nlinarith
  have hrm1_le : r - 1 ≤ 2 * u := by nlinarith [sq_nonneg u]
  exact ⟨sub_nonneg.mpr hr_ge1, hrm1_le, hdiff_nn, hdiff_le⟩

/-- Exact two-sided algebraic approximation for $t_1 = (i - 1)^{-1/3}$ in terms of $t = i^{-1/3}$
when $i \ge 2$:
$0 \le t_1 - t \le 2 t^4$ and $0 \le t_1 - (t + \frac{1}{3} t^4) \le t^7$. -/
theorem rpow_sub_one_neg_one_third_bounds {i : ℕ} (hi : 2 ≤ i) :
    let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
    let t₁ : ℝ := ((i - 1 : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
    0 < t ∧ t < 1 ∧ 0 ≤ t₁ - t ∧ t₁ - t ≤ 2 * t ^ 4 ∧
      0 ≤ t₁ - (t + t ^ 4 / 3) ∧ t₁ - (t + t ^ 4 / 3) ≤ t ^ 7 := by
  intro t t₁
  have hi_ge2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
  have hi1_eq : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by rw [hi1_eq]; linarith
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hi_pos _
  have ht_lt1 : t < 1 := by
    dsimp [t]
    rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, Real.rpow_neg hi_pos.le, inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by linarith) (by norm_num)
  have ht1_pos : 0 < t₁ := Real.rpow_pos_of_pos hi1_pos _
  have ht3 : t ^ 3 = (i : ℝ)⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have ht1_3 : t₁ ^ 3 = ((i : ℝ) - 1)⁻¹ := by
    dsimp [t₁]; rw [hi1_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  let u : ℝ := t ^ 3
  have hu_pos : 0 < u := pow_pos ht_pos 3
  have hu_le : u ≤ 1 / 2 := by
    dsimp [u]; rw [ht3]; rw [one_div]; exact inv_anti₀ (by norm_num) hi_ge2
  let r : ℝ := t₁ / t
  have hr_pos : 0 < r := div_pos ht1_pos ht_pos
  have hr3_eq : r ^ 3 * (1 - u) = 1 := by
    dsimp [r, u]; rw [div_pow, ht1_3, ht3]
    field_simp [hi_pos.ne', (by linarith : (i : ℝ) - 1 ≠ 0)]
  obtain ⟨h1, h2, h3, h4⟩ := cube_approx_bounds hu_pos hu_le hr_pos hr3_eq
  have ht1_eq : t₁ = t * r := (mul_div_cancel₀ t₁ ht_pos.ne').symm
  have hsub1 : t₁ - t = t * (r - 1) := by rw [ht1_eq]; ring
  have hsub2 : t₁ - (t + t ^ 4 / 3) = t * (r - (1 + u / 3)) := by
    rw [ht1_eq]; dsimp [u]; ring
  refine ⟨ht_pos, ht_lt1, ?_, ?_, ?_, ?_⟩
  · rw [hsub1]; exact mul_nonneg ht_pos.le h1
  · rw [hsub1]; calc t * (r - 1) ≤ t * (2 * u) := mul_le_mul_of_nonneg_left h2 ht_pos.le
      _ = 2 * t ^ 4 := by dsimp [u]; ring
  · rw [hsub2]; exact mul_nonneg ht_pos.le h3
  · rw [hsub2]; calc t * (r - (1 + u / 3)) ≤ t * u ^ 2 := mul_le_mul_of_nonneg_left h4 ht_pos.le
      _ = t ^ 7 := by dsimp [u]; ring

private lemma polyP_hat_pos_alg {η b u t C : ℝ} (hη : 0 < η)
    (hb2 : b ^ 2 / (4 * (7 / 8 * η)) < 5 / 8) (ht0 : 0 < t) (hC : 0 ≤ C)
    (ht_half : t ^ (1 / 2 : ℝ) ≤ (8 * (C + 1) * (1 + 1 / η))⁻¹)
    {P : ℝ} (herr : |P - (1 - b * u + η * u ^ 2)| ≤ C * (1 + u ^ 2) * t ^ (1 / 2 : ℝ)) :
    (1 / 4 : ℝ) ≤ P := by
  have h1u2 : 1 + u ^ 2 ≤ (1 + 1 / η) * (1 + η * u ^ 2) := by
    have : (1 + 1 / η) * (1 + η * u ^ 2) - (1 + u ^ 2) = 1 / η + η * u ^ 2 := by
      field_simp [hη.ne']; ring
    have : 0 ≤ 1 / η + η * u ^ 2 := by positivity
    linarith
  have hC_bound : C * t ^ (1 / 2 : ℝ) * (1 + 1 / η) ≤ 1 / 8 := by
    have hpos : 0 ≤ C * (1 + 1 / η) := by positivity
    have hmul := mul_le_mul_of_nonneg_left ht_half hpos
    have hle_eighth : C * (1 + 1 / η) * (8 * (C + 1) * (1 + 1 / η))⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show 0 ≤ (1 / η : ℝ) by positivity]
    linarith
  have hsmall : C * (1 + u ^ 2) * t ^ (1 / 2 : ℝ) ≤ 1 / 8 * (1 + η * u ^ 2) := by
    calc C * (1 + u ^ 2) * t ^ (1 / 2 : ℝ)
        ≤ C * ((1 + 1 / η) * (1 + η * u ^ 2)) * t ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1u2 hC)
            (Real.rpow_nonneg ht0.le _)
      _ = (C * t ^ (1 / 2 : ℝ) * (1 + 1 / η)) * (1 + η * u ^ 2) := by ring
      _ ≤ (1 / 8) * (1 + η * u ^ 2) := mul_le_mul_of_nonneg_right hC_bound (by positivity)
  have hcomp : (1 - b * u + η * u ^ 2) - (1 / 4 + 1 / 8 * (1 + η * u ^ 2)) =
      (5 / 8 - b ^ 2 / (4 * (7 / 8 * η))) +
        (7 / 8 * η) * (u - b / (2 * (7 / 8 * η))) ^ 2 := by
    field_simp [hη.ne']; ring
  have hsq : 0 ≤ (7 / 8 * η) * (u - b / (2 * (7 / 8 * η))) ^ 2 := by positivity
  linarith [(abs_le.mp herr).1]

private lemma polyP_hat_monomial_bound (j t : ℝ) (hj : 0 ≤ j) (ht0 : 0 < t) (ht1 : t < 1) :
    let u := j ^ 2 * t ^ 3
    j * t ^ 2 ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) ∧
    j * t ^ 3 ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) ∧
    j ^ 2 * t ^ 4 ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) ∧
    j ^ 3 * t ^ 5 ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) := by
  intro u
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hsqrt_u : Real.sqrt u = j * t ^ (3 / 2 : ℝ) := by
    dsimp [u]
    rw [Real.sqrt_mul (sq_nonneg j), Real.sqrt_sq hj, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast t 3, ← Real.rpow_mul ht0.le]
    norm_num
  have hsq_1u2 : Real.sqrt u ≤ 1 + u ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (u - 1), sq_nonneg u]
  have hjt2 : j * t ^ 2 ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) := by
    have heq : j * t ^ 2 = Real.sqrt u * t ^ (1 / 2 : ℝ) := by
      rw [hsqrt_u, mul_assoc, ← Real.rpow_add ht0,
        show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hsq_1u2 (Real.rpow_nonneg ht0.le _)
  have hjt3 : j * t ^ 3 ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) := by
    calc j * t ^ 3 = (j * t ^ 2) * t := by ring
      _ ≤ (j * t ^ 2) * 1 := mul_le_mul_of_nonneg_left ht1.le (mul_nonneg hj (sq_nonneg t))
      _ = j * t ^ 2 := mul_one _
      _ ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) := hjt2
  have hj2t4 : j ^ 2 * t ^ 4 ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) := by
    have h1 : j ^ 2 * t ^ 4 = u * t := by dsimp [u]; ring
    have h2 : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    have h3 : t ≤ t ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      simpa using this
    rw [h1]
    exact mul_le_mul h2 h3 ht0.le (by positivity)
  have hj3t5 : j ^ 3 * t ^ 5 ≤ (1 + u ^ 2) * t ^ (1 / 2 : ℝ) := by
    have heq : j ^ 3 * t ^ 5 = (u * Real.sqrt u) * t ^ (1 / 2 : ℝ) := by
      rw [hsqrt_u]
      have hpow : t ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ 2 := by
        rw [← Real.rpow_add ht0]; norm_num
      calc j ^ 3 * t ^ 5 = (j ^ 2 * t ^ 3) * (j * (t ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) := by
            rw [hpow]; ring
        _ = (u * (j * t ^ (3 / 2 : ℝ))) * t ^ (1 / 2 : ℝ) := by dsimp [u]; ring
    have h2 : u * Real.sqrt u ≤ 1 + u ^ 2 := by
      rcases le_or_gt u 1 with hu1 | hu1
      · have hsq1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu1
        calc u * Real.sqrt u ≤ u * 1 := mul_le_mul_of_nonneg_left hsq1 hu_nn
          _ = u := mul_one u
          _ ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
      · have hsq_u : Real.sqrt u ≤ u := Real.sqrt_le_iff.mpr ⟨hu_nn, by nlinarith⟩
        calc u * Real.sqrt u ≤ u * u := mul_le_mul_of_nonneg_left hsq_u hu_nn
          _ = u ^ 2 := (sq u).symm
          _ ≤ 1 + u ^ 2 := by linarith
    rw [heq]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _)
  exact ⟨hjt2, hjt3, hj2t4, hj3t5⟩

private lemma polyP_hat_pos_with_bound {k : ℕ} (hk : 2 ≤ k) {η c1 c3 c4 c5 C K : ℝ}
    (hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η)
    (hc1 : c1 = airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6)
    (hc3 : c3 = (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)))
    (hc4 : c4 = airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72)
    (hc5 : c5 = airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72)
    (hC : C = |c1| + |c3| + |c4| + |c5|)
    (hK : K = 8 * (C + 1) * (1 + 1 / η) + 8) :
    ∃ i₀ ≥ (2 : ℕ), ∀ i ≥ i₀, ∀ j : ℝ, 0 ≤ j →
      (1 / 4 : ℝ) ≤ polyP k η j ((i : ℝ) ^ (-1 / 3 : ℝ)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have hη_pos : 0 < η := lt_trans (by positivity) hη
  have hC_nn : 0 ≤ C := by rw [hC]; positivity
  have hK_pos : 0 < K := by rw [hK]; positivity
  have hb2 : (((k : ℝ) + 2) / (6 * ((k : ℝ) - 1))) ^ 2 / (4 * (7 / 8 * η)) < 5 / 8 := by
    have heq : (((k : ℝ) + 2) / (6 * ((k : ℝ) - 1))) ^ 2 =
        2 * (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2)) := by
      field_simp [hk1.ne']; ring
    have hb2_lt : (((k : ℝ) + 2) / (6 * ((k : ℝ) - 1))) ^ 2 < 2 * η := by linarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨Nat.ceil (K ^ 6) + 2, (by omega : 2 ≤ Nat.ceil (K ^ 6) + 2), fun i hi j hj ↦ ?_⟩
  have hi1 : 1 < i := by omega
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hi_pos _
  have ht_lt : t < 1 := by
    rw [show t = ((i : ℝ) ^ (1 / 3 : ℝ))⁻¹ by
      dsimp [t]; rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, Real.rpow_neg hi_pos.le],
      inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by exact_mod_cast hi1) (by norm_num)
  have ht_half_le : t ^ (1 / 2 : ℝ) ≤ (8 * (C + 1) * (1 + 1 / η))⁻¹ := by
    have hi_ge_K6 : K ^ 6 ≤ (i : ℝ) := by
      have hle : K ^ 6 ≤ (Nat.ceil (K ^ 6) : ℝ) := Nat.le_ceil _
      have hi' : (Nat.ceil (K ^ 6) : ℝ) ≤ i := by exact_mod_cast (by omega : Nat.ceil (K ^ 6) ≤ i)
      linarith
    have h1 : (K ^ 6) ^ (1 / 6 : ℝ) ≤ (i : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hK_pos.le 6) hi_ge_K6 (by norm_num)
    have hK6 : (K ^ 6) ^ (1 / 6 : ℝ) = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
    have ht_pow : t ^ (1 / 2 : ℝ) = ((i : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
      dsimp [t]
      rw [← Real.rpow_mul hi_pos.le, show (-1 / 3 : ℝ) * (1 / 2 : ℝ) = -(1 / 6 : ℝ) by norm_num,
        Real.rpow_neg hi_pos.le]
    rw [ht_pow, inv_le_inv₀ (Real.rpow_pos_of_pos hi_pos _) (by positivity)]
    have hK_le : K ≤ (i : ℝ) ^ (1 / 6 : ℝ) := by linarith [hK6 ▸ h1]
    have h8_le : 8 * (C + 1) * (1 + 1 / η) ≤ K := by rw [hK]; linarith
    linarith
  obtain ⟨hjt2', hjt3', hj2t4, hj3t5⟩ := polyP_hat_monomial_bound j t hj ht_pos ht_lt
  let u : ℝ := j ^ 2 * t ^ 3
  let b : ℝ := ((k : ℝ) + 2) / (6 * ((k : ℝ) - 1))
  have herr : |polyP k η j t - (1 - b * u + η * u ^ 2)| ≤
      C * (1 + u ^ 2) * t ^ (1 / 2 : ℝ) := by
    have hsplit : polyP k η j t - (1 - b * u + η * u ^ 2) =
        -c1 * (j * t ^ 2) + c3 * (j * t ^ 3) + c4 * (j ^ 2 * t ^ 4) + c5 * (j ^ 3 * t ^ 5) := by
      rw [polyP_def, hc1, hc3, hc4, hc5]; dsimp [b, u]; ring
    rw [hsplit]
    have htri : |-c1 * (j * t ^ 2) + c3 * (j * t ^ 3) + c4 * (j ^ 2 * t ^ 4) +
          c5 * (j ^ 3 * t ^ 5)| ≤
        |-c1 * (j * t ^ 2)| + |c3 * (j * t ^ 3)| + |c4 * (j ^ 2 * t ^ 4)| +
          |c5 * (j ^ 3 * t ^ 5)| :=
      (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    simp only [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hj (sq_nonneg t)),
      abs_of_nonneg (mul_nonneg hj (pow_nonneg ht_pos.le 3)),
      abs_of_nonneg (mul_nonneg (sq_nonneg j) (pow_nonneg ht_pos.le 4)),
      abs_of_nonneg (mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht_pos.le 5))] at htri
    have m1 := mul_le_mul_of_nonneg_left hjt2' (abs_nonneg c1)
    have m2 := mul_le_mul_of_nonneg_left hjt3' (abs_nonneg c3)
    have m3 := mul_le_mul_of_nonneg_left hj2t4 (abs_nonneg c4)
    have m4 := mul_le_mul_of_nonneg_left hj3t5 (abs_nonneg c5)
    rw [hC]
    linarith only [htri, m1, m2, m3, m4]
  exact polyP_hat_pos_alg hη_pos hb2 ht_pos hC_nn ht_half_le herr

/-- Uniform positivity `polyP k η j t ≥ 1 / 4` for all $j \ge 0$,
$\eta > \frac{(k+2)^2}{72(k-1)^2}$, and sufficiently large $i$. -/
theorem polyP_hat_pos {k : ℕ} (hk : 2 ≤ k) {η : ℝ}
    (hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η) :
    ∃ i₀ ≥ (2 : ℕ), ∀ i ≥ i₀, ∀ j : ℝ, 0 ≤ j →
      (1 / 4 : ℝ) ≤ polyP k η j ((i : ℝ) ^ (-1 / 3 : ℝ)) :=
  polyP_hat_pos_with_bound hk hη rfl rfl rfl rfl rfl rfl

/-! ### 2. Half-Integer Monomial Domination and `Poly5` Evaluation Bounds -/

/-- Weighted geometric-arithmetic inequality $x^p y^{1-p} \le x + y$ for $x, y \ge 0$ and
$0 \le p \le 1$. -/
theorem rpow_weighted_le_add {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p * y ^ (1 - p) ≤ x + y := by
  rcases le_total x y with hxy | hyx
  · calc x ^ p * y ^ (1 - p)
        ≤ y ^ p * y ^ (1 - p) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxy hp0)
            (Real.rpow_nonneg hy _)
      _ = y := by
          rcases hy.eq_or_lt with rfl | hy_pos
          · by_cases hp : p = 0
            · subst hp; simp
            · simp [hp]
          · rw [← Real.rpow_add hy_pos, add_sub_cancel, Real.rpow_one]
      _ ≤ x + y := le_add_of_nonneg_left hx
  · calc x ^ p * y ^ (1 - p)
        ≤ x ^ p * x ^ (1 - p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy hyx (sub_nonneg.mpr hp1))
            (Real.rpow_nonneg hx _)
      _ = x := by
          rcases hx.eq_or_lt with rfl | hx_pos
          · by_cases hp : p = 0
            · subst hp; simp
            · simp [hp]
          · rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
      _ ≤ x + y := le_add_of_nonneg_right hy

private lemma halfMono_small_ea_dom {j t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hj0 : 0 < j)
    {ea eb : ℕ} (hea : ea ≤ 7) (h51 : 51 ≤ 7 * eb - 8 * ea) (hδ : δ ≤ 1 / 7) :
    j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2) ≤
      t ^ δ * (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by
  have hp0 : 0 ≤ (ea : ℝ) / 7 := by positivity
  have hp1 : (ea : ℝ) / 7 ≤ 1 := by
    have : (ea : ℝ) ≤ 7 := by exact_mod_cast hea
    linarith
  have hgeom := rpow_weighted_le_add (x := j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
    (y := t ^ (7 / 2 : ℝ)) (p := (ea : ℝ) / 7) (by positivity) (by positivity) hp0 hp1
  have hpow_eq : (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ^ ((ea : ℝ) / 7) *
      (t ^ (7 / 2 : ℝ)) ^ (1 - (ea : ℝ) / 7) =
      j ^ ((ea : ℝ) / 2) * t ^ ((49 + 8 * (ea : ℝ)) / 14) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hj0.le,
      ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le, mul_assoc, ← Real.rpow_add ht0]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hexp_ge : δ + (49 + 8 * (ea : ℝ)) / 14 ≤ (eb : ℝ) / 2 := by
    have h51' : (51 : ℝ) + 8 * (ea : ℝ) ≤ 7 * (eb : ℝ) := by
      exact_mod_cast (by omega : 51 + 8 * ea ≤ 7 * eb)
    linarith
  have ht_le : t ^ ((eb : ℝ) / 2) ≤ t ^ δ * t ^ ((49 + 8 * (ea : ℝ)) / 14) := by
    rw [← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hexp_ge
  calc j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2)
      ≤ j ^ ((ea : ℝ) / 2) * (t ^ δ * t ^ ((49 + 8 * (ea : ℝ)) / 14)) :=
        mul_le_mul_of_nonneg_left ht_le (by positivity)
    _ = t ^ δ * (j ^ ((ea : ℝ) / 2) * t ^ ((49 + 8 * (ea : ℝ)) / 14)) := by ring
    _ ≤ t ^ δ * (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) + t ^ (7 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpow_eq ▸ hgeom) (by positivity)
    _ = t ^ δ * (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by ring

/-- Half-integer monomial domination in the `tilde` large-`z₀` regime:
if `okHalfTilde ea eb = true` and `1 ≤ j ≤ t^(-2 + 3*ε)` with `0 < t < 1`, then
$j^{ea/2} t^{eb/2} \le t^\delta (t^{7/2} + j^{7/2} t^{15/2})$ where
$\delta = \min(1/7, 3\varepsilon/2)$. -/
theorem halfMono_tilde_dom {j t ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (ht1 : t < 1)
    (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-2 + 3 * ε)) {ea eb : ℕ}
    (hok : okHalfTilde ea eb = true) :
    j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2) ≤
      t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
        (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by
  let δ : ℝ := min (1 / 7 : ℝ) (3 * ε / 2)
  have hj0 : 0 < j := by linarith
  rw [okHalfTilde_eq_true_iff] at hok
  by_cases hea : ea ≤ 7
  · simp only [hea, ↓reduceIte] at hok
    exact halfMono_small_ea_dom ht0 ht1 hj0 hea hok (min_le_left _ _)
  · simp only [hea, ↓reduceIte] at hok
    have hea_ge : 8 ≤ ea := by omega
    have hea_sub : (ea : ℝ) - 7 ≥ 1 := by
      have : (8 : ℝ) ≤ ea := by exact_mod_cast hea_ge
      linarith
    have heb_ge : 2 * (ea : ℝ) + 1 ≤ eb := by exact_mod_cast hok
    have hsplit : j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2) =
        (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
          (j ^ (((ea : ℝ) - 7) / 2) * t ^ (((eb : ℝ) - 15) / 2)) := by
      rw [show j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) *
          (j ^ (((ea : ℝ) - 7) / 2) * t ^ (((eb : ℝ) - 15) / 2)) =
          (j ^ (7 / 2 : ℝ) * j ^ (((ea : ℝ) - 7) / 2)) *
            (t ^ (15 / 2 : ℝ) * t ^ (((eb : ℝ) - 15) / 2)) by ring,
        ← Real.rpow_add hj0, ← Real.rpow_add ht0]
      congr 2 <;> ring
    have hj_sub : j ^ (((ea : ℝ) - 7) / 2) ≤
        t ^ ((-2 + 3 * ε) * (((ea : ℝ) - 7) / 2)) := by
      calc j ^ (((ea : ℝ) - 7) / 2)
          ≤ (t ^ (-2 + 3 * ε)) ^ (((ea : ℝ) - 7) / 2) :=
            Real.rpow_le_rpow hj0.le hj_ub (by linarith)
        _ = t ^ ((-2 + 3 * ε) * (((ea : ℝ) - 7) / 2)) := (Real.rpow_mul ht0.le _ _).symm
    have hprod_rem : j ^ (((ea : ℝ) - 7) / 2) * t ^ (((eb : ℝ) - 15) / 2) ≤ t ^ δ := by
      calc j ^ (((ea : ℝ) - 7) / 2) * t ^ (((eb : ℝ) - 15) / 2)
          ≤ t ^ ((-2 + 3 * ε) * (((ea : ℝ) - 7) / 2)) * t ^ (((eb : ℝ) - 15) / 2) :=
            mul_le_mul_of_nonneg_right hj_sub (by positivity)
        _ = t ^ ((-2 + 3 * ε) * (((ea : ℝ) - 7) / 2) + ((eb : ℝ) - 15) / 2) :=
            (Real.rpow_add ht0 _ _).symm
        _ ≤ t ^ δ := by
            refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le ?_
            have hδ_le_eps : δ ≤ 3 * ε / 2 := min_le_right _ _
            have h1 : 3 * ε / 2 * 1 ≤ (3 * ε / 2) * ((ea : ℝ) - 7) := by nlinarith
            linarith
    have hterm_le : j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) ≤
        t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) :=
      le_add_of_nonneg_left (by positivity)
    rw [hsplit]
    calc (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
          (j ^ (((ea : ℝ) - 7) / 2) * t ^ (((eb : ℝ) - 15) / 2))
        ≤ (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) * t ^ δ :=
          mul_le_mul hterm_le hprod_rem (by positivity) (by positivity)
      _ = t ^ δ * (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by ring

/-- Half-integer monomial domination in the `hat` large-`z₀` regime:
if `okHalfHat ea eb = true` and `1 ≤ j ≤ t^(-3 + 3*ε)` with `0 < t < 1`, then
$j^{ea/2} t^{eb/2} \le t^\delta (t^{7/2} + j^{7/2} t^{15/2} + j^{11/2} t^{21/2})$ where
$\delta = \min(1/7, 3\varepsilon/2)$. -/
theorem halfMono_hat_dom {j t ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (ht1 : t < 1)
    (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-3 + 3 * ε)) {ea eb : ℕ}
    (hok : okHalfHat ea eb = true) :
    j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2) ≤
      t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
        (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
          j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) := by
  let δ : ℝ := min (1 / 7 : ℝ) (3 * ε / 2)
  have hj0 : 0 < j := by linarith
  rw [okHalfHat_eq_true_iff] at hok
  by_cases hea7 : ea ≤ 7
  · simp only [hea7, ↓reduceIte] at hok
    exact (halfMono_small_ea_dom ht0 ht1 hj0 hea7 hok (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  · by_cases hea11 : ea < 11
    · simp only [hea7, hea11, ↓reduceIte] at hok
      have hea_ge : 7 ≤ ea := by omega
      have hea_le : ea ≤ 11 := by omega
      have hp0 : 0 ≤ ((ea : ℝ) - 7) / 4 := by
        have : (7 : ℝ) ≤ ea := by exact_mod_cast hea_ge
        linarith
      have hp1 : ((ea : ℝ) - 7) / 4 ≤ 1 := by
        have : (ea : ℝ) ≤ 11 := by exact_mod_cast hea_le
        linarith
      have hgeom := rpow_weighted_le_add (x := j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ))
        (y := j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) (p := ((ea : ℝ) - 7) / 4)
        (by positivity) (by positivity) hp0 hp1
      have hpow_eq : (j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ^ (((ea : ℝ) - 7) / 4) *
          (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ^ (1 - ((ea : ℝ) - 7) / 4) =
          j ^ ((ea : ℝ) / 2) * t ^ ((3 * (ea : ℝ) + 9) / 4) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hj0.le, ← Real.rpow_mul ht0.le,
          ← Real.rpow_mul hj0.le, ← Real.rpow_mul ht0.le]
        have heqj : j ^ (11 / 2 * (((ea : ℝ) - 7) / 4)) *
            j ^ (7 / 2 * (1 - ((ea : ℝ) - 7) / 4)) = j ^ ((ea : ℝ) / 2) := by
          rw [← Real.rpow_add hj0]; congr 1; ring
        have heqt : t ^ (21 / 2 * (((ea : ℝ) - 7) / 4)) *
            t ^ (15 / 2 * (1 - ((ea : ℝ) - 7) / 4)) = t ^ ((3 * (ea : ℝ) + 9) / 4) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc (j ^ (11 / 2 * (((ea : ℝ) - 7) / 4)) * t ^ (21 / 2 * (((ea : ℝ) - 7) / 4))) *
              (j ^ (7 / 2 * (1 - ((ea : ℝ) - 7) / 4)) *
                t ^ (15 / 2 * (1 - ((ea : ℝ) - 7) / 4)))
            = (j ^ (11 / 2 * (((ea : ℝ) - 7) / 4)) *
                  j ^ (7 / 2 * (1 - ((ea : ℝ) - 7) / 4))) *
                (t ^ (21 / 2 * (((ea : ℝ) - 7) / 4)) *
                  t ^ (15 / 2 * (1 - ((ea : ℝ) - 7) / 4))) := by ring
          _ = j ^ ((ea : ℝ) / 2) * t ^ ((3 * (ea : ℝ) + 9) / 4) := by rw [heqj, heqt]
      have hexp_ge : δ + (3 * (ea : ℝ) + 9) / 4 ≤ (eb : ℝ) / 2 := by
        have h10 : 10 + 3 * (ea : ℝ) ≤ 2 * (eb : ℝ) := by
          exact_mod_cast (by omega : 10 + 3 * ea ≤ 2 * eb)
        have hδ_le_17 : δ ≤ 1 / 7 := min_le_left _ _
        linarith
      have ht_le : t ^ ((eb : ℝ) / 2) ≤ t ^ δ * t ^ ((3 * (ea : ℝ) + 9) / 4) := by
        rw [← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hexp_ge
      calc j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2)
          ≤ j ^ ((ea : ℝ) / 2) * (t ^ δ * t ^ ((3 * (ea : ℝ) + 9) / 4)) :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = t ^ δ * (j ^ ((ea : ℝ) / 2) * t ^ ((3 * (ea : ℝ) + 9) / 4)) := by ring
        _ ≤ t ^ δ * (j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
              j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hpow_eq ▸ hgeom]
        _ ≤ t ^ δ * (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
              j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [show 0 ≤ t ^ (7 / 2 : ℝ) by positivity]
    · simp only [hea7, hea11, ↓reduceIte] at hok
      have hea_ge : 11 ≤ ea := by omega
      have hea_sub : 0 ≤ (ea : ℝ) - 11 := by
        have : (11 : ℝ) ≤ ea := by exact_mod_cast hea_ge
        linarith
      have hsplit : j ^ ((ea : ℝ) / 2) * t ^ ((eb : ℝ) / 2) =
          (j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) *
            (j ^ (((ea : ℝ) - 11) / 2) * t ^ (((eb : ℝ) - 21) / 2)) := by
        rw [show (j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) *
            (j ^ (((ea : ℝ) - 11) / 2) * t ^ (((eb : ℝ) - 21) / 2)) =
            (j ^ (11 / 2 : ℝ) * j ^ (((ea : ℝ) - 11) / 2)) *
              (t ^ (21 / 2 : ℝ) * t ^ (((eb : ℝ) - 21) / 2)) by ring,
          ← Real.rpow_add hj0, ← Real.rpow_add ht0]
        congr 2 <;> ring
      have hj_sub : j ^ (((ea : ℝ) - 11) / 2) ≤
          t ^ ((-3 + 3 * ε) * (((ea : ℝ) - 11) / 2)) := by
        calc j ^ (((ea : ℝ) - 11) / 2)
            ≤ (t ^ (-3 + 3 * ε)) ^ (((ea : ℝ) - 11) / 2) :=
              Real.rpow_le_rpow hj0.le hj_ub (by linarith)
          _ = t ^ ((-3 + 3 * ε) * (((ea : ℝ) - 11) / 2)) := (Real.rpow_mul ht0.le _ _).symm
      have hexp_ge : δ ≤ (-3 + 3 * ε) * (((ea : ℝ) - 11) / 2) + ((eb : ℝ) - 21) / 2 := by
        have hlin : (21 : ℝ) + 3 * ((ea : ℝ) - 11) ≤ eb := by
          have : 21 + 3 * ea ≤ eb + 33 := by omega
          have hcast : (21 + 3 * ea : ℝ) ≤ (eb + 33 : ℝ) := by exact_mod_cast this
          linarith
        have hδ_le_17 : δ ≤ 1 / 7 := min_le_left _ _
        have hδ_le_eps : δ ≤ 3 * ε / 2 := min_le_right _ _
        rcases eq_or_lt_of_le hea_ge with rfl | hea_gt_nat
        · have heb21 : 21 < eb := by omega
          have heb_gt : (22 : ℝ) ≤ eb := by exact_mod_cast heb21
          norm_num at hlin ⊢
          linarith
        · have hea_gt : 1 ≤ (ea : ℝ) - 11 := by
            have : (12 : ℝ) ≤ ea := by exact_mod_cast hea_gt_nat
            linarith
          have hrem : 3 * ε / 2 ≤ 3 * ε / 2 * ((ea : ℝ) - 11) := by nlinarith
          linarith
      have hprod_rem : j ^ (((ea : ℝ) - 11) / 2) * t ^ (((eb : ℝ) - 21) / 2) ≤ t ^ δ := by
        calc j ^ (((ea : ℝ) - 11) / 2) * t ^ (((eb : ℝ) - 21) / 2)
            ≤ t ^ ((-3 + 3 * ε) * (((ea : ℝ) - 11) / 2)) * t ^ (((eb : ℝ) - 21) / 2) :=
              mul_le_mul_of_nonneg_right hj_sub (by positivity)
          _ = t ^ ((-3 + 3 * ε) * (((ea : ℝ) - 11) / 2) + ((eb : ℝ) - 21) / 2) :=
              (Real.rpow_add ht0 _ _).symm
          _ ≤ t ^ δ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hexp_ge
      have hterm_le : j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ) ≤
          t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ) :=
        le_add_of_nonneg_left (by positivity)
      rw [hsplit]
      calc (j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) *
            (j ^ (((ea : ℝ) - 11) / 2) * t ^ (((eb : ℝ) - 21) / 2))
          ≤ (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
              j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) * t ^ δ :=
            mul_le_mul hterm_le hprod_rem (by positivity) (by positivity)
        _ = t ^ δ * (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
              j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) := by ring

/-- Parameter-dependent L1 coefficient norm of a sparse polynomial `Poly5`. -/
noncomputable def poly5Const (B a₁ η : ℝ) : Poly5 → ℝ
  | [] => 0
  | (m, q) :: rest =>
      |(q : ℝ)| * B ^ m.1 * |a₁| ^ m.2.1 * η ^ m.2.2.1 + poly5Const B a₁ η rest

@[simp] theorem poly5Const_nil (B a₁ η : ℝ) : poly5Const B a₁ η [] = 0 := by rfl

@[simp] theorem poly5Const_cons (B a₁ η : ℝ) (m : Mono5) (q : ℚ) (rest : Poly5) :
    poly5Const B a₁ η ((m, q) :: rest) =
      |(q : ℝ)| * B ^ m.1 * |a₁| ^ m.2.1 * η ^ m.2.2.1 + poly5Const B a₁ η rest := by rfl

theorem poly5Const_nonneg {B a₁ η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (P : Poly5) :
    0 ≤ poly5Const B a₁ η P := by
  induction P with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨m, q⟩
    rw [poly5Const_cons]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
      (zpow_nonneg hB _)) (pow_nonneg (abs_nonneg _) _)) (pow_nonneg hη _)) ih

/-- Maximum `j`-degree appearing in a `Poly5` list. -/
def poly5MaxJdeg : Poly5 → ℕ
  | [] => 0
  | (m, _) :: rest => max m.2.2.2.1 (poly5MaxJdeg rest)

@[simp] theorem poly5MaxJdeg_nil : poly5MaxJdeg [] = 0 := by rfl

@[simp] theorem poly5MaxJdeg_cons (m : Mono5) (q : ℚ) (rest : Poly5) :
    poly5MaxJdeg ((m, q) :: rest) = max m.2.2.2.1 (poly5MaxJdeg rest) := by rfl

private theorem abs_evalPoly5_le_of_forall {B a₁ η j t U : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    {P : Poly5}
    (hmon : ∀ mc ∈ P, η ^ mc.1.2.2.1 * |j ^ mc.1.2.2.2.1 * t ^ mc.1.2.2.2.2| ≤
      η ^ mc.1.2.2.1 * U) :
    |evalPoly5 B a₁ η j t P| ≤ poly5Const B a₁ η P * U := by
  induction P with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨m, q⟩
    rw [evalPoly5_cons, poly5Const_cons, add_mul]
    have hrest := ih fun mc hm ↦ hmon mc (List.mem_cons_of_mem _ hm)
    have hhd := hmon (m, q) List.mem_cons_self
    have hm_abs : |(q : ℝ) * evalMono5 B a₁ η j t m| =
        |(q : ℝ)| * B ^ m.1 * |a₁| ^ m.2.1 *
          (η ^ m.2.2.1 * |j ^ m.2.2.2.1 * t ^ m.2.2.2.2|) := by
      rw [evalMono5_def, show (q : ℝ) * (B ^ m.1 * a₁ ^ m.2.1 * η ^ m.2.2.1 *
          j ^ m.2.2.2.1 * t ^ m.2.2.2.2) =
        (q : ℝ) * B ^ m.1 * a₁ ^ m.2.1 * (η ^ m.2.2.1 * (j ^ m.2.2.2.1 * t ^ m.2.2.2.2)) by ring]
      simp only [abs_mul, abs_pow, abs_of_nonneg (zpow_nonneg hB _),
        abs_of_nonneg (pow_nonneg hη _)]
    have hhd_le : |(q : ℝ) * evalMono5 B a₁ η j t m| ≤
        |(q : ℝ)| * B ^ m.1 * |a₁| ^ m.2.1 * η ^ m.2.2.1 * U := by
      rw [hm_abs]
      calc |(q : ℝ)| * B ^ m.1 * |a₁| ^ m.2.1 *
            (η ^ m.2.2.1 * |j ^ m.2.2.2.1 * t ^ m.2.2.2.2|)
          ≤ |(q : ℝ)| * B ^ m.1 * |a₁| ^ m.2.1 * (η ^ m.2.2.1 * U) :=
            mul_le_mul_of_nonneg_left hhd
              (mul_nonneg (mul_nonneg (abs_nonneg _) (zpow_nonneg hB _))
                (pow_nonneg (abs_nonneg _) _))
        _ = |(q : ℝ)| * B ^ m.1 * |a₁| ^ m.2.1 * η ^ m.2.2.1 * U := by ring
    exact (abs_add_le _ _).trans (add_le_add hhd_le hrest)

private lemma mem_jdeg_le_poly5MaxJdeg {P : Poly5} {mc : Mono5 × ℚ} (hmem : mc ∈ P) :
    mc.1.2.2.2.1 ≤ poly5MaxJdeg P := by
  induction P with
  | nil => nomatch hmem
  | cons hd rest ih =>
    rcases hd with ⟨m, q⟩
    rw [poly5MaxJdeg_cons]
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

/-- Bounded-$z_0$ bound on `|evalPoly5 B a₁ η j t P|` when all monomials satisfy `okBoundedAi`. -/
theorem abs_evalPoly5_boundedAi {B a₁ η j t R : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (ht0 : 0 < t)
    (ht1 : t < 1) (hj0 : 0 ≤ j) (hR : (j + 1) * t ≤ R) (hR1 : 1 ≤ R) {P : Poly5}
    (hAi : P.all (fun mc ↦ okBoundedAi mc.1) = true) :
    |evalPoly5 B a₁ η j t P| ≤ poly5Const B a₁ η P * R ^ poly5MaxJdeg P * t ^ 4 := by
  have hj_le : j * t ≤ R := by nlinarith
  rw [mul_assoc]
  refine abs_evalPoly5_le_of_forall hB hη fun mc hmem ↦ ?_
  have hmc := (okBoundedAi_eq_true_iff mc.1).mp (List.all_eq_true.mp hAi mc hmem)
  have hdeg := mem_jdeg_le_poly5MaxJdeg hmem
  have hab : j ^ mc.1.2.2.2.1 * t ^ mc.1.2.2.2.2 ≤ R ^ poly5MaxJdeg P * t ^ 4 := by
    have hsplit : j ^ mc.1.2.2.2.1 * t ^ mc.1.2.2.2.2 =
        (j * t) ^ mc.1.2.2.2.1 * t ^ (mc.1.2.2.2.2 - mc.1.2.2.2.1) := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hsplit]
    exact mul_le_mul
      ((pow_le_pow_left₀ (mul_nonneg hj0 ht0.le) hj_le _).trans (pow_le_pow_right₀ hR1 hdeg))
      (pow_le_pow_of_le_one ht0.le ht1.le (by omega)) (by positivity) (by positivity)
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hj0 _) (pow_nonneg ht0.le _))]
  exact mul_le_mul_of_nonneg_left hab (pow_nonneg hη _)

/-- Bounded-$z_0$ bound on `|evalPoly5 B a₁ η j t P|` when all monomials satisfy
`okBoundedAip`. -/
theorem abs_evalPoly5_boundedAip {B a₁ η j t R : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (ht0 : 0 < t)
    (ht1 : t < 1) (hj0 : 0 ≤ j) (hR : (j + 1) * t ≤ R) (hR1 : 1 ≤ R) {P : Poly5}
    (hAip : P.all (fun mc ↦ okBoundedAip mc.1) = true) :
    |evalPoly5 B a₁ η j t P| ≤ poly5Const B a₁ η P * R ^ poly5MaxJdeg P * ((j + 1) * t ^ 5) := by
  rw [mul_assoc]
  refine abs_evalPoly5_le_of_forall hB hη fun mc hmem ↦ ?_
  have hmc := (okBoundedAip_eq_true_iff mc.1).mp (List.all_eq_true.mp hAip mc hmem)
  have hdeg := mem_jdeg_le_poly5MaxJdeg hmem
  have hab : j ^ mc.1.2.2.2.1 * t ^ mc.1.2.2.2.2 ≤
      R ^ poly5MaxJdeg P * ((j + 1) * t ^ 5) := by
    rcases Nat.eq_zero_or_pos mc.1.2.2.2.1 with ha0 | ha1
    · have hb5 : 5 ≤ mc.1.2.2.2.2 := hmc.1 ha0
      rw [ha0, pow_zero, one_mul]
      calc t ^ mc.1.2.2.2.2 ≤ t ^ 5 := pow_le_pow_of_le_one ht0.le ht1.le hb5
        _ ≤ 1 * ((j + 1) * t ^ 5) := by nlinarith [pow_nonneg ht0.le 5]
        _ ≤ R ^ poly5MaxJdeg P * ((j + 1) * t ^ 5) :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ hR1) (by positivity)
    · have hjt_le : j * t ≤ (j + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
      have hsplit : j ^ mc.1.2.2.2.1 * t ^ mc.1.2.2.2.2 =
          (j * t) * (j * t) ^ (mc.1.2.2.2.1 - 1) * t ^ (mc.1.2.2.2.2 - mc.1.2.2.2.1) := by
        have hjpow : j ^ mc.1.2.2.2.1 = j * j ^ (mc.1.2.2.2.1 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ']
        have htpow : t ^ mc.1.2.2.2.2 =
            t * t ^ (mc.1.2.2.2.1 - 1) * t ^ (mc.1.2.2.2.2 - mc.1.2.2.2.1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha1, ← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hjpow, htpow, mul_pow]
        ring
      rw [hsplit]
      have hpow_le : (j * t) ^ (mc.1.2.2.2.1 - 1) ≤ R ^ poly5MaxJdeg P :=
        (pow_le_pow_left₀ (mul_nonneg hj0 ht0.le) (hjt_le.trans hR) _).trans
          (pow_le_pow_right₀ hR1 (by omega))
      have hb_sub : 4 ≤ mc.1.2.2.2.2 - mc.1.2.2.2.1 := by have := hmc.2.1; omega
      have ht4 : t ^ (mc.1.2.2.2.2 - mc.1.2.2.2.1) ≤ t ^ 4 :=
        pow_le_pow_of_le_one ht0.le ht1.le hb_sub
      calc (j * t) * (j * t) ^ (mc.1.2.2.2.1 - 1) * t ^ (mc.1.2.2.2.2 - mc.1.2.2.2.1)
          ≤ ((j + 1) * t) * R ^ poly5MaxJdeg P * t ^ 4 :=
            mul_le_mul (mul_le_mul hjt_le hpow_le (by positivity) (by positivity)) ht4
              (by positivity) (by positivity)
        _ = R ^ poly5MaxJdeg P * ((j + 1) * t ^ 5) := by ring
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hj0 _) (pow_nonneg ht0.le _))]
  exact mul_le_mul_of_nonneg_left hab (pow_nonneg hη _)

private lemma half_pow_mul_eq {j t : ℝ} (hj0 : 0 < j) (ht0 : 0 < t) (a b : ℕ) (isAip : Bool) :
    j ^ a * t ^ b * (if isAip then j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) else 1) =
      j ^ (((2 * a + if isAip then 1 else 0 : ℕ) : ℝ) / 2) *
        t ^ (((2 * b + if isAip then 1 else 0 : ℕ) : ℝ) / 2) := by
  cases isAip
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, add_zero]
    rw [← Real.rpow_natCast j, ← Real.rpow_natCast t]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  · simp only [↓reduceIte]
    rw [← Real.rpow_natCast j, ← Real.rpow_natCast t,
      show (((2 * a + 1 : ℕ) : ℝ) / 2) = (a : ℝ) + 1 / 2 by push_cast; ring,
      show (((2 * b + 1 : ℕ) : ℝ) / 2) = (b : ℝ) + 1 / 2 by push_cast; ring,
      Real.rpow_add hj0, Real.rpow_add ht0]
    ring

/-- Large-$z_0$ `tilde` domination for any `Poly5` passing `okTildeMono isAip` on
`η`-free monomials (`mc.1.2.2.1 == 0`). -/
theorem abs_evalPoly5_tilde_dom {B a₁ j t ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (ht0 : 0 < t)
    (ht1 : t < 1) (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-2 + 3 * ε)) (isAip : Bool) {P : Poly5}
    (hP : P.all (fun mc ↦ if mc.1.2.2.1 == 0 then okTildeMono isAip mc.1 else true) = true) :
    |evalPoly5 B a₁ 0 j t P| * (if isAip then j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) else 1) ≤
      poly5Const B a₁ 0 P *
        (t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
          (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ))) := by
  let U := t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
    (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
  let s : ℝ := if isAip then j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) else 1
  have hs_nn : 0 ≤ s := by dsimp [s]; split_ifs <;> positivity
  have hs_pos : 0 < s := by dsimp [s]; split_ifs <;> positivity
  calc |evalPoly5 B a₁ 0 j t P| * s
      ≤ (poly5Const B a₁ 0 P * (U / s)) * s := by
        refine mul_le_mul_of_nonneg_right ?_ hs_nn
        refine abs_evalPoly5_le_of_forall hB le_rfl fun mc hmem ↦ ?_
        rcases Nat.eq_zero_or_pos mc.1.2.2.1 with heη | heη
        · have hmc0 := List.all_eq_true.mp hP mc hmem
          simp only [heη, BEq.rfl, ↓reduceIte] at hmc0
          have hmc := (okTildeMono_eq_true_iff isAip mc.1).mp hmc0
          have hdom := halfMono_tilde_dom hε ht0 ht1 hj1 hj_ub hmc.2
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg ht0.le _))]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg le_rfl _)
          rw [le_div_iff₀ hs_pos]
          dsimp [s]
          rw [half_pow_mul_eq (by linarith) ht0]
          exact hdom
        · simp [Nat.ne_of_gt heη]
    _ = poly5Const B a₁ 0 P * U := by
        have hs_ne : s ≠ 0 := hs_pos.ne'
        field_simp [hs_ne]

/-- Large-$z_0$ `tildePrefRemPoly` domination in the `tilde` regime. -/
theorem abs_evalPoly5_tildePrefRem_dom {B a₁ j t ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (ht0 : 0 < t)
    (ht1 : t < 1) (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-2 + 3 * ε)) {P : Poly5}
    (hP : P.all (fun mc ↦ okTildePrefRemMono mc.1) = true) :
    |evalPoly5 B a₁ 0 j t P| * t ^ (7 / 2 : ℝ) ≤
      poly5Const B a₁ 0 P *
        (t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
          (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ))) := by
  let U := t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
    (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
  have hs_pos : 0 < t ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos ht0 _
  calc |evalPoly5 B a₁ 0 j t P| * t ^ (7 / 2 : ℝ)
      ≤ (poly5Const B a₁ 0 P * (U / t ^ (7 / 2 : ℝ))) * t ^ (7 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hs_pos.le
        refine abs_evalPoly5_le_of_forall hB le_rfl fun mc hmem ↦ ?_
        have hmc := (okTildePrefRemMono_eq_true_iff mc.1).mp (List.all_eq_true.mp hP mc hmem)
        have hdom := halfMono_tilde_dom hε ht0 ht1 hj1 hj_ub hmc.2
        have heq : j ^ mc.1.2.2.2.1 * t ^ mc.1.2.2.2.2 * t ^ (7 / 2 : ℝ) =
            j ^ (((2 * mc.1.2.2.2.1 : ℕ) : ℝ) / 2) *
              t ^ (((2 * mc.1.2.2.2.2 + 7 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast j, ← Real.rpow_natCast t,
            show ((2 * mc.1.2.2.2.1 : ℕ) : ℝ) / 2 = (mc.1.2.2.2.1 : ℝ) by push_cast; ring,
            show ((2 * mc.1.2.2.2.2 + 7 : ℕ) : ℝ) / 2 =
              (mc.1.2.2.2.2 : ℝ) + 7 / 2 by push_cast; ring,
            Real.rpow_add ht0, mul_assoc]
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg ht0.le _))]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg le_rfl _)
        rw [le_div_iff₀ hs_pos, heq]
        exact hdom
    _ = poly5Const B a₁ 0 P * U := by field_simp [hs_pos.ne']

/-- Large-$z_0$ `hat` domination for any `Poly5` passing `okHatMono isAip`. -/
theorem abs_evalPoly5_hat_dom {B a₁ η j t ε : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hε : 0 < ε)
    (ht0 : 0 < t) (ht1 : t < 1) (hj1 : 1 ≤ j) (hj_ub : j ≤ t ^ (-3 + 3 * ε)) (isAip : Bool)
    {P : Poly5} (hP : P.all (fun mc ↦ okHatMono isAip mc.1) = true) :
    |evalPoly5 B a₁ η j t P| * (if isAip then j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) else 1) ≤
      poly5Const B a₁ η P *
        (t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
          (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ))) := by
  let U := t ^ min (1 / 7 : ℝ) (3 * ε / 2) *
    (t ^ (7 / 2 : ℝ) + j ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
      j ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ))
  let s : ℝ := if isAip then j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) else 1
  have hs_nn : 0 ≤ s := by dsimp [s]; split_ifs <;> positivity
  have hs_pos : 0 < s := by dsimp [s]; split_ifs <;> positivity
  calc |evalPoly5 B a₁ η j t P| * s
      ≤ (poly5Const B a₁ η P * (U / s)) * s := by
        refine mul_le_mul_of_nonneg_right ?_ hs_nn
        refine abs_evalPoly5_le_of_forall hB hη fun mc hmem ↦ ?_
        have hmc := (okHatMono_eq_true_iff isAip mc.1).mp (List.all_eq_true.mp hP mc hmem)
        have hdom := halfMono_hat_dom hε ht0 ht1 hj1 hj_ub hmc.2
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg ht0.le _))]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hη _)
        rw [le_div_iff₀ hs_pos]
        dsimp [s]
        rw [half_pow_mul_eq (by linarith) ht0]
        exact hdom
    _ = poly5Const B a₁ η P * U := by
        have hs_ne : s ≠ 0 := hs_pos.ne'
        field_simp [hs_ne]

end Papers.arxiv_2404_08415
