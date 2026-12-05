module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Gong, "Minimizing Monochromatic
   Subgraphs of $K_{n,n}$", arXiv:2410.19076, https://arxiv.org/abs/2410.19076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target Value and Polynomial Inequalities for $(t^2 - 1)$-Colorings

Algebraic identities, elementary bounds, and strict area-contradiction inequalities for the
extremal value $k(t) = \frac{1}{t} - \frac{1}{t^2} + \frac{1}{t - 1}$ governing
$(t^2 - 1)$-edge colorings of $K_{n,n}$ when $t \ge 3$.

## Main declarations

- `Papers.arxiv_2410_19076.squareMinusOneTarget`: the target value
  $\frac{1}{t} - \frac{1}{t^2} + \frac{1}{t - 1}$.
- `Papers.arxiv_2410_19076.squareMinusOneTarget_def`,
  `Papers.arxiv_2410_19076.squareMinusOneTarget_three`,
  `Papers.arxiv_2410_19076.squareMinusOneTarget_pos`,
  `Papers.arxiv_2410_19076.squareMinusOneTarget_lt_one`,
  `Papers.arxiv_2410_19076.squareMinusOneTarget_le_one`,
  `Papers.arxiv_2410_19076.squareMinusOneTarget_lt_two_div_sub_one`,
  `Papers.arxiv_2410_19076.squareMinusOneTarget_lt_two_div_sub_two`,
  `Papers.arxiv_2410_19076.squareMinusOneTarget_le_two_div_sub_two`, and
  `Papers.arxiv_2410_19076.squareMinusOneTarget_mul_sq_sub_one`.
- `Papers.arxiv_2410_19076.squareMinusOneTarget_claim_one_lt`,
  `Papers.arxiv_2410_19076.squareMinusOneTarget_claim_two_lt`, and
  `Papers.arxiv_2410_19076.squareMinusOneTarget_claim_three_lt`: strict rational
  polynomial inequalities discharging Claims 1–3 of Theorem 6 for all $t \ge 3$.

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 6, Theorem 6 proof, Claims 1–3 (lines 1887–1983): `squareMinusOneTarget` and its
  positivity, upper-bound, identity, and strict contradiction inequalities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19076

/-- Extremal side-length sum `1 / t - 1 / t ^ 2 + 1 / (t - 1)` for `(t ^ 2 - 1)`-colorings of
bipartite squares when `3 ≤ t`. -/
noncomputable def squareMinusOneTarget (t : ℕ) : ℝ :=
  1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 + 1 / ((t : ℝ) - 1)

/-- Unfolding identity for `squareMinusOneTarget`. -/
theorem squareMinusOneTarget_def (t : ℕ) :
    squareMinusOneTarget t = 1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 + 1 / ((t : ℝ) - 1) := by
  unfold squareMinusOneTarget
  rfl

/-- At `t = 3`, `squareMinusOneTarget 3` evaluates to `13 / 18`. -/
@[simp, grind =]
theorem squareMinusOneTarget_three : squareMinusOneTarget 3 = 13 / 18 := by
  rw [squareMinusOneTarget_def]
  norm_num

private lemma squareMinusOneTarget_eq_div {t : ℕ} (ht : 3 ≤ t) :
    squareMinusOneTarget t =
      (2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 1) / ((t : ℝ) ^ 2 * ((t : ℝ) - 1)) := by
  have hx : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hx0 : (t : ℝ) ≠ 0 := by linarith
  have hx1 : (t : ℝ) - 1 ≠ 0 := by linarith
  rw [squareMinusOneTarget_def]
  field_simp [hx0, hx1]
  ring

/-- For `3 ≤ t`, `squareMinusOneTarget t` is strictly positive. -/
theorem squareMinusOneTarget_pos {t : ℕ} (ht : 3 ≤ t) : 0 < squareMinusOneTarget t := by
  have hx : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [squareMinusOneTarget_eq_div ht]
  refine div_pos ?_ (mul_pos (by positivity) (by linarith))
  nlinarith

/-- For `3 ≤ t`, `squareMinusOneTarget t < 1`. -/
theorem squareMinusOneTarget_lt_one {t : ℕ} (ht : 3 ≤ t) : squareMinusOneTarget t < 1 := by
  have hx : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set u : ℝ := (t : ℝ) - 3
  have hu : 0 ≤ u := by linarith
  have hden : 0 < (t : ℝ) ^ 2 * ((t : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  rw [squareMinusOneTarget_eq_div ht, div_lt_one hden]
  have hid : (t : ℝ) ^ 2 * ((t : ℝ) - 1) - (2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 1) =
      u ^ 3 + 6 * u ^ 2 + 11 * u + 5 := by
    dsimp only [u]
    ring
  have hpos : 0 < u ^ 3 + 6 * u ^ 2 + 11 * u + 5 := by positivity
  linarith

/-- For `3 ≤ t`, `squareMinusOneTarget t ≤ 1`. -/
theorem squareMinusOneTarget_le_one {t : ℕ} (ht : 3 ≤ t) : squareMinusOneTarget t ≤ 1 :=
  (squareMinusOneTarget_lt_one ht).le

/-- For `3 ≤ t`, `squareMinusOneTarget t < 2 / (t - 1)`. -/
theorem squareMinusOneTarget_lt_two_div_sub_one {t : ℕ} (ht : 3 ≤ t) :
    squareMinusOneTarget t < 2 / ((t - 1 : ℕ) : ℝ) := by
  have hx : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hx0 : 0 < (t : ℝ) ^ 2 := by positivity
  have hx1 : 0 < (t : ℝ) - 1 := by linarith
  rw [hcast, squareMinusOneTarget_eq_div ht, div_lt_div_iff₀ (mul_pos hx0 hx1) hx1]
  nlinarith

/-- For `3 ≤ t`, `squareMinusOneTarget t < 2 / (t - 2)`. -/
theorem squareMinusOneTarget_lt_two_div_sub_two {t : ℕ} (ht : 3 ≤ t) :
    squareMinusOneTarget t < 2 / ((t - 2 : ℕ) : ℝ) := by
  have hx : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set u : ℝ := (t : ℝ) - 3
  have hu : 0 ≤ u := by linarith
  have hcast : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat]
  have hden1 : 0 < (t : ℝ) ^ 2 * ((t : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hden2 : 0 < (t : ℝ) - 2 := by linarith
  rw [hcast, squareMinusOneTarget_eq_div ht, div_lt_div_iff₀ hden1 hden2]
  have hid : 2 * ((t : ℝ) ^ 2 * ((t : ℝ) - 1)) -
      (2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 1) * ((t : ℝ) - 2) =
      4 * u ^ 2 + 19 * u + 23 := by
    dsimp only [u]
    ring
  have hpos : 0 < 4 * u ^ 2 + 19 * u + 23 := by positivity
  linarith

/-- For `3 ≤ t`, `squareMinusOneTarget t ≤ 2 / (t - 2)`. -/
theorem squareMinusOneTarget_le_two_div_sub_two {t : ℕ} (ht : 3 ≤ t) :
    squareMinusOneTarget t ≤ 2 / ((t - 2 : ℕ) : ℝ) :=
  (squareMinusOneTarget_lt_two_div_sub_two ht).le

/-- Exact algebraic expansion of `(t ^ 2 - 1) * squareMinusOneTarget t` for `3 ≤ t`. -/
theorem squareMinusOneTarget_mul_sq_sub_one {t : ℕ} (ht : 3 ≤ t) :
    ((t ^ 2 - 1 : ℕ) : ℝ) * squareMinusOneTarget t =
      2 * (t : ℝ) - 1 / (t : ℝ) + 1 / (t : ℝ) ^ 2 := by
  have hx : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hx0 : (t : ℝ) ≠ 0 := by linarith
  have hx1 : (t : ℝ) - 1 ≠ 0 := by linarith
  have hcast : ((t ^ 2 - 1 : ℕ) : ℝ) = (t : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ t ^ 2), Nat.cast_pow, Nat.cast_one]
  rw [hcast, squareMinusOneTarget_def]
  field_simp [hx0, hx1]
  ring

/-- For `3 ≤ t` and `1 ≤ s ≤ t - 2`, the complementary AM-GM area bound
`(t ^ 2 - 1 - s) * k ^ 2 / 4` at `k = squareMinusOneTarget t` is strictly less than
`1 - k + 1 / s`. -/
theorem squareMinusOneTarget_claim_one_lt {t s : ℕ} (ht : 3 ≤ t)
    (hs_pos : 1 ≤ s) (hs_le : s ≤ t - 2) :
    ((t ^ 2 - 1 - s : ℕ) : ℝ) * (squareMinusOneTarget t ^ 2 / 4) <
      1 - squareMinusOneTarget t + 1 / (s : ℝ) := by
  set k : ℝ := squareMinusOneTarget t
  have hx : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hs_real_pos : 0 < (s : ℝ) := by exact_mod_cast hs_pos
  have hs_real_le : (s : ℝ) ≤ (t : ℝ) - 2 := by
    have h1 : (s : ℝ) ≤ ((t - 2 : ℕ) : ℝ) := by exact_mod_cast hs_le
    rwa [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat] at h1
  have ht2_pos : 0 < (t : ℝ) - 2 := by linarith
  have hcast_rem : ((t ^ 2 - 1 - s : ℕ) : ℝ) = (t : ℝ) ^ 2 - 1 - (s : ℝ) := by
    have hlt_sq : s + 1 ≤ t ^ 2 := by
      have hst : s + 2 ≤ t := by omega
      nlinarith
    have hsub1 : s ≤ t ^ 2 - 1 := by omega
    have hsub2 : 1 ≤ t ^ 2 := by omega
    rw [Nat.cast_sub hsub1, Nat.cast_sub hsub2, Nat.cast_pow, Nat.cast_one]
  rw [hcast_rem]
  have hk_pos : 0 < k := squareMinusOneTarget_pos ht
  have hk_lt : k < 2 / ((t : ℝ) - 2) := by
    have h := squareMinusOneTarget_lt_two_div_sub_two ht
    rwa [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat] at h
  have hk_sq_le : k ^ 2 / 4 ≤ 1 / ((s : ℝ) * ((t : ℝ) - 2)) := by
    have h2div : 2 / ((t : ℝ) - 2) = 2 * (1 / ((t : ℝ) - 2)) := by ring
    have hk_half : k / 2 ≤ 1 / ((t : ℝ) - 2) := by linarith
    have h1 : (k / 2) ^ 2 ≤ (1 / ((t : ℝ) - 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_half 2
    have h2 : (1 / ((t : ℝ) - 2)) ^ 2 ≤ 1 / ((s : ℝ) * ((t : ℝ) - 2)) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    linarith [show k ^ 2 / 4 = (k / 2) ^ 2 by ring]
  have hmono : 0 ≤ (((t : ℝ) - 2) - (s : ℝ)) *
      (1 / ((s : ℝ) * ((t : ℝ) - 2)) - k ^ 2 / 4) :=
    mul_nonneg (by linarith) (by linarith)
  have hstep1 : (1 - k + 1 / ((t : ℝ) - 2)) - ((t : ℝ) ^ 2 - (t : ℝ) + 1) * (k ^ 2 / 4) ≤
      (1 - k + 1 / (s : ℝ)) - ((t : ℝ) ^ 2 - 1 - (s : ℝ)) * (k ^ 2 / 4) := by
    have hid : ((1 - k + 1 / (s : ℝ)) - ((t : ℝ) ^ 2 - 1 - (s : ℝ)) * (k ^ 2 / 4)) -
        ((1 - k + 1 / ((t : ℝ) - 2)) - ((t : ℝ) ^ 2 - (t : ℝ) + 1) * (k ^ 2 / 4)) =
        (((t : ℝ) - 2) - (s : ℝ)) * (1 / ((s : ℝ) * ((t : ℝ) - 2)) - k ^ 2 / 4) := by
      field_simp [hs_real_pos.ne', ht2_pos.ne']
      ring
    linarith
  set u : ℝ := (t : ℝ) - 3
  have hu : 0 ≤ u := by linarith
  have hx0 : (t : ℝ) ≠ 0 := by linarith
  have hx1 : (t : ℝ) - 1 ≠ 0 := by linarith
  have hden : 0 < 4 * (t : ℝ) ^ 4 * ((t : ℝ) - 1) ^ 2 * ((t : ℝ) - 2) := by
    positivity
  have hstep2 : 0 <
      (1 - k + 1 / ((t : ℝ) - 2)) - ((t : ℝ) ^ 2 - (t : ℝ) + 1) * (k ^ 2 / 4) := by
    have hk_eq : k = (2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 1) / ((t : ℝ) ^ 2 * ((t : ℝ) - 1)) :=
      squareMinusOneTarget_eq_div ht
    have hid : (1 - k + 1 / ((t : ℝ) - 2)) - ((t : ℝ) ^ 2 - (t : ℝ) + 1) * (k ^ 2 / 4) =
        (12 * u ^ 4 + 119 * u ^ 3 + 446 * u ^ 2 + 748 * u + 473) /
          (4 * (t : ℝ) ^ 4 * ((t : ℝ) - 1) ^ 2 * ((t : ℝ) - 2)) := by
      rw [hk_eq]
      dsimp only [u]
      field_simp [hx0, hx1, ht2_pos.ne']
      ring
    rw [hid]
    exact div_pos (by positivity) hden
  linarith

private lemma squareMinusOneTarget_common_defect_lt_one {t : ℕ} (ht : 3 ≤ t) {m : ℝ}
    (hm_pos : 0 < m) (hm_le : m ≤ 2 * (t : ℝ) - 3) :
    let k := squareMinusOneTarget t
    ((t : ℝ) ^ 2 - 1) * (k ^ 2 / 4) - (2 - ((t : ℝ) - 1) * k) ^ 2 / (2 * m) < 1 := by
  intro k
  have hx : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hx0 : (t : ℝ) ≠ 0 := by linarith
  have hx1 : 0 < (t : ℝ) - 1 := by linarith
  set d : ℝ := 2 * (t : ℝ) - 3
  have hd_pos : 0 < d := by linarith
  have hmono : (2 - ((t : ℝ) - 1) * k) ^ 2 / (2 * d) ≤
      (2 - ((t : ℝ) - 1) * k) ^ 2 / (2 * m) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hworst :
      1 - (((t : ℝ) ^ 2 - 1) * (k ^ 2 / 4) -
        (2 - ((t : ℝ) - 1) * k) ^ 2 / (2 * d)) =
      (2 * (t : ℝ) ^ 2 - (t : ℝ) + 1) /
        (4 * (t : ℝ) ^ 4 * ((t : ℝ) - 1) * d) := by
    have hk_eq : k = (2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 1) / ((t : ℝ) ^ 2 * ((t : ℝ) - 1)) :=
      squareMinusOneTarget_eq_div ht
    rw [hk_eq]
    field_simp [hx0, hx1.ne', hd_pos.ne']
    dsimp only [d]
    ring
  have hnum_pos : 0 < 2 * (t : ℝ) ^ 2 - (t : ℝ) + 1 := by nlinarith
  have hden_pos : 0 < 4 * (t : ℝ) ^ 4 * ((t : ℝ) - 1) * d := by positivity
  have hquot_pos : 0 < (2 * (t : ℝ) ^ 2 - (t : ℝ) + 1) /
      (4 * (t : ℝ) ^ 4 * ((t : ℝ) - 1) * d) :=
    div_pos hnum_pos hden_pos
  linarith

private lemma cast_sq_sub_one_sub_p_two_q {t p : ℕ} (ht : 3 ≤ t) (hp_le : p ≤ t - 2) :
    let q := t - 1 - p
    1 ≤ q ∧
    (p : ℝ) + (q : ℝ) = (t : ℝ) - 1 ∧
    ((t ^ 2 - 1 - p - 2 * q : ℕ) : ℝ) = (t : ℝ) ^ 2 - 1 - (p : ℝ) - 2 * (q : ℝ) := by
  intro q
  have hq_pos_nat : 1 ≤ q := by omega
  have hpq : (p : ℝ) + (q : ℝ) = (t : ℝ) - 1 := by
    have hnat : p + q + 1 = t := by omega
    have hcast : ((p + q + 1 : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hrem_nat : p + 2 * q ≤ t ^ 2 - 1 := by
    have h1 : p + 2 * q + 2 ≤ 2 * t := by omega
    have h2 : p + 2 * q + 1 ≤ t ^ 2 := by nlinarith
    omega
  have hcast_rem : ((t ^ 2 - 1 - p - 2 * q : ℕ) : ℝ) =
      (t : ℝ) ^ 2 - 1 - (p : ℝ) - 2 * (q : ℝ) := by
    have hsub : t ^ 2 - 1 - p - 2 * q = t ^ 2 - 1 - (p + 2 * q) := by omega
    rw [hsub, Nat.cast_sub hrem_nat, Nat.cast_sub (by nlinarith : 1 ≤ t ^ 2),
      Nat.cast_pow, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  exact ⟨hq_pos_nat, hpq, hcast_rem⟩

/-- For `3 ≤ t`, `1 ≤ p ≤ t - 2`, `q = t - 1 - p`, `k = squareMinusOneTarget t`, and
`e = (2 - p * k) / (2 * q)`, the combined cross-projection area bound
`p * (k ^ 2 / 4) + 2 * q * (e * (k - e)) + (t ^ 2 - 1 - p - 2 * q) * (k ^ 2 / 4)` is strictly
less than `1`. -/
theorem squareMinusOneTarget_claim_two_lt {t p : ℕ} (ht : 3 ≤ t)
    (hp_pos : 1 ≤ p) (hp_le : p ≤ t - 2) :
    let k := squareMinusOneTarget t
    let q := t - 1 - p
    let e := (2 - (p : ℝ) * k) / (2 * (q : ℝ))
    (p : ℝ) * (k ^ 2 / 4) + 2 * (q : ℝ) * (e * (k - e)) +
        ((t ^ 2 - 1 - p - 2 * q : ℕ) : ℝ) * (k ^ 2 / 4) < 1 := by
  intro k q e
  obtain ⟨hq_pos_nat, hpq, hcast_rem⟩ := cast_sq_sub_one_sub_p_two_q ht hp_le
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_le : (q : ℝ) ≤ 2 * (t : ℝ) - 3 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
    have hx3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hid : (p : ℝ) * (k ^ 2 / 4) + 2 * (q : ℝ) * (e * (k - e)) +
      ((t ^ 2 - 1 - p - 2 * q : ℕ) : ℝ) * (k ^ 2 / 4) =
      ((t : ℝ) ^ 2 - 1) * (k ^ 2 / 4) - (2 - ((t : ℝ) - 1) * k) ^ 2 / (2 * (q : ℝ)) := by
    rw [hcast_rem, ← hpq]
    dsimp only [e]
    field_simp [hq_pos.ne']
    ring
  rw [hid]
  exact squareMinusOneTarget_common_defect_lt_one ht hq_pos hq_le

/-- For `3 ≤ t`, `p ≤ t - 2`, `q = t - 1 - p`, `k = squareMinusOneTarget t`,
`e₁ = (2 + p * k) / (2 * p + q) - k / 2`, and `e₂ = (1 + p * (k / 2)) / (2 * p + q)`, the
combined same-projection area bound
`p * (e₁ * (k - e₁)) + 2 * q * (e₂ * (k - e₂)) + (t ^ 2 - 1 - p - 2 * q) * (k ^ 2 / 4)` is
strictly less than `1`. -/
theorem squareMinusOneTarget_claim_three_lt {t p : ℕ} (ht : 3 ≤ t)
    (hp_le : p ≤ t - 2) :
    let k := squareMinusOneTarget t
    let q := t - 1 - p
    let e₁ := (2 + (p : ℝ) * k) / (2 * (p : ℝ) + (q : ℝ)) - k / 2
    let e₂ := (1 + (p : ℝ) * (k / 2)) / (2 * (p : ℝ) + (q : ℝ))
    (p : ℝ) * (e₁ * (k - e₁)) + 2 * (q : ℝ) * (e₂ * (k - e₂)) +
        ((t ^ 2 - 1 - p - 2 * q : ℕ) : ℝ) * (k ^ 2 / 4) < 1 := by
  intro k q e₁ e₂
  obtain ⟨hq_pos_nat, hpq, hcast_rem⟩ := cast_sq_sub_one_sub_p_two_q ht hp_le
  have hp_nonneg : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have h2pq_pos : 0 < 2 * (p : ℝ) + (q : ℝ) := by linarith
  have h2pq_le : 2 * (p : ℝ) + (q : ℝ) ≤ 2 * (t : ℝ) - 3 := by
    have hp_real : (p : ℝ) ≤ (t : ℝ) - 2 := by
      have h1 : (p : ℝ) ≤ ((t - 2 : ℕ) : ℝ) := by exact_mod_cast hp_le
      rwa [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat] at h1
    linarith
  have hid : (p : ℝ) * (e₁ * (k - e₁)) + 2 * (q : ℝ) * (e₂ * (k - e₂)) +
      ((t ^ 2 - 1 - p - 2 * q : ℕ) : ℝ) * (k ^ 2 / 4) =
      ((t : ℝ) ^ 2 - 1) * (k ^ 2 / 4) -
        (2 - ((t : ℝ) - 1) * k) ^ 2 / (2 * (2 * (p : ℝ) + (q : ℝ))) := by
    rw [hcast_rem, ← hpq]
    dsimp only [e₁, e₂]
    field_simp [h2pq_pos.ne']
    ring
  rw [hid]
  exact squareMinusOneTarget_common_defect_lt_one ht h2pq_pos h2pq_le

end Papers.arxiv_2410_19076

end
