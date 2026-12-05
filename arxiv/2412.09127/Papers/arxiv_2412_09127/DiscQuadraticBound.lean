module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Coefficient bounds for starlike functions associated with Gregory coefficients",
   arXiv:2412.09127v1, https://arxiv.org/abs/2412.09127. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum of `|A + B z + C z^2| + 1 - |z|^2` on the Closed Unit Disc

This module formalizes the closed-form maximum formula of Cho, Kim, and Sugawa
(*J. Math. Soc. Japan* **59** (2007), 707–727), quoted as Lemma 2.2 in Ahamed and Mandal
(`arXiv:2412.09127v1`), for the real-parameter quadratic functional
`z ↦ ‖A + B * z + C * z ^ 2‖ + 1 - ‖z‖ ^ 2` over the closed unit disc `Metric.closedBall (0 : ℂ) 1`.

## Main declarations

- `Papers.arxiv_2412_09127.choKimSugawaY`,
  `Papers.arxiv_2412_09127.choKimSugawaY_def`,
  `Papers.arxiv_2412_09127.norm_add_mul_add_mul_sq_add_one_sub_norm_sq_le_choKimSugawaY`:
  supremum functional `Y(A, B, C)` on `Metric.closedBall (0 : ℂ) 1`, its unfolding lemma, and
  pointwise upper bound.
- `Papers.arxiv_2412_09127.choKimSugawaR`, `Papers.arxiv_2412_09127.choKimSugawaR_def`:
  unit-circle boundary maximum functional `R(A, B, C)` in the opposite-sign regime `A * C < 0`.
- `Papers.arxiv_2412_09127.choKimSugawaY_of_mul_nonneg`: closed-form formula for `Y(A, B, C)` when
  `0 ≤ A * C`.
- `Papers.arxiv_2412_09127.choKimSugawaY_of_mul_neg`: closed-form formula for `Y(A, B, C)` when
  `A * C < 0`.

## Source correspondence

In `San-Aha-25-04-2024.tex` (`arXiv:2412.09127v1`):

- `\label{lem-2.2}` (Lemma 2.2, parts (i) and (ii)):
  `Papers.arxiv_2412_09127.choKimSugawaY`, `Papers.arxiv_2412_09127.choKimSugawaR`,
  `Papers.arxiv_2412_09127.choKimSugawaY_of_mul_nonneg`,
  `Papers.arxiv_2412_09127.choKimSugawaY_of_mul_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_09127

/-- The supremum of `‖A + B * z + C * z ^ 2‖ + 1 - ‖z‖ ^ 2` as `z` ranges over the closed unit
disc `Metric.closedBall (0 : ℂ) 1`, for real parameters `A, B, C`. -/
@[expose] noncomputable def choKimSugawaY (A B C : ℝ) : ℝ :=
  sSup {‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 |
    z ∈ Metric.closedBall (0 : ℂ) 1}

/-- Unfolding equation for `choKimSugawaY`. -/
theorem choKimSugawaY_def (A B C : ℝ) :
    choKimSugawaY A B C =
      sSup {‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 |
        z ∈ Metric.closedBall (0 : ℂ) 1} :=
  rfl

/-- Boundary auxiliary function `R(A, B, C)` of Cho, Kim, and Sugawa (2007), equal to the maximum
of `‖A + B * z + C * z ^ 2‖` on the unit circle `‖z‖ = 1` when `A * C < 0`. -/
@[expose] noncomputable def choKimSugawaR (A B C : ℝ) : ℝ :=
  if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
  else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
  else (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))

/-- Unfolding equation for `choKimSugawaR`. -/
theorem choKimSugawaR_def (A B C : ℝ) :
    choKimSugawaR A B C =
      if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
      else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
      else (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) :=
  rfl

private lemma continuous_discObj (A B C : ℝ) :
    Continuous (fun z : ℂ ↦
      ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) := by
  fun_prop

private lemma bddAbove_discObj (A B C : ℝ) :
    BddAbove {‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 |
      z ∈ Metric.closedBall (0 : ℂ) 1} := by
  have hImg :
      {‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 |
        z ∈ Metric.closedBall (0 : ℂ) 1} =
      (fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.closedBall (0 : ℂ) 1 := rfl
  rw [hImg]
  exact ((isCompact_closedBall (0 : ℂ) 1).image (continuous_discObj A B C)).bddAbove

/-- For any `z` in the closed unit disc, `‖A + B * z + C * z ^ 2‖ + 1 - ‖z‖ ^ 2` is bounded
above by `choKimSugawaY A B C`. -/
theorem norm_add_mul_add_mul_sq_add_one_sub_norm_sq_le_choKimSugawaY
    {A B C : ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choKimSugawaY A B C :=
  le_csSup (bddAbove_discObj A B C) ⟨z, hz, rfl⟩

private lemma choKimSugawaY_eq_of_bounds {A B C M : ℝ}
    (hub : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ M)
    (hatt : ∃ z ∈ Metric.closedBall (0 : ℂ) 1,
      M ≤ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) :
    choKimSugawaY A B C = M := by
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hub z hz
  · obtain ⟨z, hz, hM⟩ := hatt
    exact hM.trans (norm_add_mul_add_mul_sq_add_one_sub_norm_sq_le_choKimSugawaY hz)

private lemma abs_add_eq_add_of_mul_nonneg {u v : ℝ} (huv : 0 ≤ u * v) :
    |u + v| = |u| + |v| := by
  have hsq : |u + v| ^ 2 = (|u| + |v|) ^ 2 := by
    rw [sq_abs (u + v)]
    nlinarith [sq_abs u, sq_abs v, abs_mul u v, abs_of_nonneg huv]
  nlinarith [abs_nonneg (u + v), abs_nonneg u, abs_nonneg v]

private lemma abs_add_eq_sub_of_mul_nonpos {u v : ℝ} (huv : u * v ≤ 0) (hvu : |v| ≤ |u|) :
    |u + v| = |u| - |v| := by
  have hsq : |u + v| ^ 2 = (|u| - |v|) ^ 2 := by
    rw [sq_abs (u + v)]
    nlinarith [sq_abs u, sq_abs v, abs_mul u v, abs_of_nonpos huv]
  nlinarith [abs_nonneg (u + v)]

private lemma mul_threshold_eq {A C : ℝ} (hAC : A * C < 0) :
    (-4 * A * C * (C⁻¹ ^ 2 - 1)) * |C| = 4 * |A| * (1 - |C| ^ 2) := by
  have hC_ne : C ≠ 0 := right_ne_zero_of_mul (ne_of_lt hAC)
  have hAC_abs : -4 * A * C = 4 * |A| * |C| := by
    have h := abs_of_neg (by linarith : 4 * A * C < 0)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
    linarith
  rw [hAC_abs, inv_pow, sq_abs]
  field_simp [hC_ne]
  rw [sq_abs C]

private lemma norm_quad_sq_eq (A B C : ℝ) (z : ℂ) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ^ 2 =
      (A - C * ‖z‖ ^ 2) ^ 2 + B ^ 2 * ‖z‖ ^ 2 +
        2 * B * (A + C * ‖z‖ ^ 2) * z.re + 4 * A * C * z.re ^ 2 := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hz]
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma exists_disc_point_of_abs_le {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : |x| ≤ r) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1, z.re = x ∧ ‖z‖ = r := by
  have hx2 : x ^ 2 ≤ r ^ 2 := by
    have := abs_le.mp hx
    nlinarith
  let z : ℂ := ⟨x, Real.sqrt (r ^ 2 - x ^ 2)⟩
  have hnorm_sq : ‖z‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    rw [Real.mul_self_sqrt (by linarith)]
    ring
  have hnorm : ‖z‖ = r := by
    nlinarith [norm_nonneg z]
  refine ⟨z, ?_, rfl, hnorm⟩
  rw [Metric.mem_closedBall, dist_zero_right, hnorm]
  exact hr1

private lemma exists_disc_point_real_aligned (A B C r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖z‖ = r ∧ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ = |A + C * r ^ 2| + |B| * r := by
  let ε : ℝ := if 0 ≤ (A + C * r ^ 2) * (B * r) then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hε_abs : |ε| = 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have h_aligned : 0 ≤ (A + C * r ^ 2) * (B * r * ε) := by
    dsimp [ε]
    split_ifs with h
    · linarith
    · push Not at h
      nlinarith
  let z : ℂ := ((ε * r : ℝ) : ℂ)
  have hnorm_z : ‖z‖ = r := by
    dsimp [z]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hε_abs, abs_of_nonneg hr0, one_mul]
  have hε_sq_c : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε_sq
  have hval : (A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2 =
      (((A + C * r ^ 2) + B * r * ε : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    linear_combination (C * (r : ℂ) ^ 2) * hε_sq_c
  have hnorm_val : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ = |A + C * r ^ 2| + |B| * r := by
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_add_eq_add_of_mul_nonneg h_aligned,
      abs_mul, abs_mul, hε_abs, abs_of_nonneg hr0, mul_one]
  refine ⟨z, ?_, hnorm_z, hnorm_val⟩
  rw [Metric.mem_closedBall, dist_zero_right, hnorm_z]
  exact hr1

private lemma norm_quad_le_of_mul_neg_outer {A B C : ℝ} (hAC : A * C < 0) {z : ℂ}
    (houter : 4 * |A| * |C| * ‖z‖ ≤ |B| * |A + C * ‖z‖ ^ 2|) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ≤ |A + C * ‖z‖ ^ 2| + |B| * ‖z‖ := by
  have hAC_abs : |A| * |C| = -(A * C) := by
    rw [← abs_mul, abs_of_neg hAC]
  have hx_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hsq : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ^ 2 ≤
      (|A + C * ‖z‖ ^ 2| + |B| * ‖z‖) ^ 2 := by
    rw [norm_quad_sq_eq]
    have h2 : B * (A + C * ‖z‖ ^ 2) * z.re ≤ |B| * |A + C * ‖z‖ ^ 2| * |z.re| := by
      calc B * (A + C * ‖z‖ ^ 2) * z.re
          ≤ |B * (A + C * ‖z‖ ^ 2) * z.re| := le_abs_self _
        _ = |B| * |A + C * ‖z‖ ^ 2| * |z.re| := by rw [abs_mul, abs_mul]
    have hsq1 : (A + C * ‖z‖ ^ 2) ^ 2 = |A + C * ‖z‖ ^ 2| ^ 2 := (sq_abs _).symm
    have hsq2 : B ^ 2 = |B| ^ 2 := (sq_abs _).symm
    have hsq3 : z.re ^ 2 = |z.re| ^ 2 := (sq_abs _).symm
    have hfactor : 0 ≤ (‖z‖ - |z.re|) *
        (2 * |B| * |A + C * ‖z‖ ^ 2| - 4 * |A| * |C| * (‖z‖ + |z.re|)) := by
      refine mul_nonneg (by linarith) ?_
      have hAC_nn : 0 ≤ |A| * |C| := by positivity
      nlinarith
    have hid : (|A + C * ‖z‖ ^ 2| + |B| * ‖z‖) ^ 2 -
        ((A - C * ‖z‖ ^ 2) ^ 2 + B ^ 2 * ‖z‖ ^ 2 +
          2 * |B| * |A + C * ‖z‖ ^ 2| * |z.re| + 4 * A * C * z.re ^ 2) =
        (‖z‖ - |z.re|) * (2 * |B| * |A + C * ‖z‖ ^ 2| - 4 * |A| * |C| * (‖z‖ + |z.re|)) := by
      nlinarith [hsq1, hsq2, hsq3, hAC_abs]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_quad_le_interior {A B C : ℝ} (hAC : A * C < 0) (z : ℂ) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ≤
      (|A| + |C| * ‖z‖ ^ 2) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  have h4AC : 4 * A * C < 0 := by linarith
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul (ne_of_lt hAC)
  have hC_ne : C ≠ 0 := right_ne_zero_of_mul (ne_of_lt hAC)
  have hrad : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by
    have : B ^ 2 / (4 * A * C) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) (le_of_lt h4AC)
    linarith
  have hAC_abs : (|A| + |C| * ‖z‖ ^ 2) ^ 2 = (A - C * ‖z‖ ^ 2) ^ 2 := by
    have h1 : 0 ≤ (-A) * (C * ‖z‖ ^ 2) := by nlinarith [sq_nonneg ‖z‖]
    have h2 := abs_add_eq_add_of_mul_nonneg h1
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)] at h2
    rw [← h2, sq_abs]
    ring
  have hsq : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ^ 2 ≤
      ((|A| + |C| * ‖z‖ ^ 2) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 := by
    rw [norm_quad_sq_eq, mul_pow, hAC_abs, Real.sq_sqrt hrad]
    have hdiff : (A - C * ‖z‖ ^ 2) ^ 2 * (1 - B ^ 2 / (4 * A * C)) -
        ((A - C * ‖z‖ ^ 2) ^ 2 + B ^ 2 * ‖z‖ ^ 2 +
          2 * B * (A + C * ‖z‖ ^ 2) * z.re + 4 * A * C * z.re ^ 2) =
        (B * (A + C * ‖z‖ ^ 2) + 4 * A * C * z.re) ^ 2 / (-(4 * A * C)) := by
      field_simp [hA_ne, hC_ne]
      ring
    have hnonneg : 0 ≤ (B * (A + C * ‖z‖ ^ 2) + 4 * A * C * z.re) ^ 2 / (-(4 * A * C)) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).mp hsq

private lemma exists_disc_point_interior {A B C : ℝ} (hAC : A * C < 0)
    (hvert : |B| * |A + C| ≤ 4 * |A| * |C|) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 =
        (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  have h4AC : 4 * A * C < 0 := by linarith
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul (ne_of_lt hAC)
  have hC_ne : C ≠ 0 := right_ne_zero_of_mul (ne_of_lt hAC)
  have h4AC_abs : 4 * |A| * |C| = -(4 * A * C) := by
    have h := abs_of_neg h4AC
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
    exact h
  let x : ℝ := -(B * (A + C)) / (4 * A * C)
  have hx : |x| ≤ 1 := by
    dsimp [x]
    rw [abs_div, abs_neg, abs_mul, abs_of_neg h4AC, ← h4AC_abs]
    exact (div_le_one (by linarith)).mpr hvert
  obtain ⟨z, hz, hz_re, hz_norm⟩ := exists_disc_point_of_abs_le zero_le_one le_rfl hx
  refine ⟨z, hz, ?_⟩
  have hrad : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by
    have : B ^ 2 / (4 * A * C) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) (le_of_lt h4AC)
    linarith
  have hCA_abs : (|C| + |A|) ^ 2 = (A - C) ^ 2 := by
    have h1 : 0 ≤ (-A) * C := by linarith
    have h2 := abs_add_eq_add_of_mul_nonneg h1
    rw [abs_neg] at h2
    rw [add_comm |C| |A|, ← h2, sq_abs]
    ring
  have hsq : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ^ 2 =
      ((|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 := by
    rw [norm_quad_sq_eq, hz_norm, hz_re, mul_pow, hCA_abs, Real.sq_sqrt hrad]
    dsimp [x]
    field_simp [hA_ne, hC_ne]
    ring
  have hnorm_eq : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ =
      (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
    have hrhs_nonneg : 0 ≤ (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq
  rw [hnorm_eq, hz_norm]
  ring

private lemma quad_tri_le_of_mul_nonneg {A B C : ℝ} (z : ℂ) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤
      |A| + |B| * ‖z‖ + |C| * ‖z‖ ^ 2 + 1 - ‖z‖ ^ 2 := by
  have h1 := norm_add_le ((A : ℂ) + (B : ℂ) * z) ((C : ℂ) * z ^ 2)
  have h2 := norm_add_le (A : ℂ) ((B : ℂ) * z)
  have hA : ‖(A : ℂ)‖ = |A| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hB : ‖(B : ℂ) * z‖ = |B| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hC : ‖(C : ℂ) * z ^ 2‖ = |C| * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  linarith

/-- Cho–Kim–Sugawa closed-form formula for the supremum of
`‖A + B * z + C * z ^ 2‖ + 1 - ‖z‖ ^ 2` on `Metric.closedBall (0 : ℂ) 1` when `0 ≤ A * C`. -/
theorem choKimSugawaY_of_mul_nonneg {A B C : ℝ} (hAC : 0 ≤ A * C) :
    choKimSugawaY A B C =
      if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
      else 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  split_ifs with hB
  · apply choKimSugawaY_eq_of_bounds
    · intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have h0 : 0 ≤ ‖z‖ := norm_nonneg z
      have hdiff : (|A| + |B| + |C|) - (|A| + |B| * ‖z‖ + |C| * ‖z‖ ^ 2 + 1 - ‖z‖ ^ 2) =
          (1 - ‖z‖) * (|B| - (1 - |C|) * (1 + ‖z‖)) := by ring
      have hfactor : 0 ≤ |B| - (1 - |C|) * (1 + ‖z‖) := by
        by_cases hC1 : |C| ≤ 1
        · nlinarith
        · have hnp : (1 - |C|) * (1 + ‖z‖) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          linarith [abs_nonneg B]
      have hnonneg : 0 ≤ (1 - ‖z‖) * (|B| - (1 - |C|) * (1 + ‖z‖)) :=
        mul_nonneg (by linarith) hfactor
      linarith [quad_tri_le_of_mul_nonneg (A := A) (B := B) (C := C) z]
    · obtain ⟨z, hz, hnorm_z, hnorm_val⟩ :=
        exists_disc_point_real_aligned A B C 1 zero_le_one le_rfl
      refine ⟨z, hz, ?_⟩
      rw [hnorm_val, hnorm_z, one_pow, mul_one, mul_one,
        abs_add_eq_add_of_mul_nonneg hAC]
      linarith
  · push Not at hB
    have h1C : 0 < 1 - |C| := by linarith [abs_nonneg B]
    have h1C_ne : 1 - |C| ≠ 0 := ne_of_gt h1C
    apply choKimSugawaY_eq_of_bounds
    · intro z _
      have hsq : 0 ≤ (|B| - 2 * (1 - |C|) * ‖z‖) ^ 2 / (4 * (1 - |C|)) :=
        div_nonneg (sq_nonneg _) (by linarith)
      have hdiff : (1 + |A| + B ^ 2 / (4 * (1 - |C|))) -
          (|A| + |B| * ‖z‖ + |C| * ‖z‖ ^ 2 + 1 - ‖z‖ ^ 2) =
          (|B| - 2 * (1 - |C|) * ‖z‖) ^ 2 / (4 * (1 - |C|)) := by
        have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
        field_simp [h1C_ne]
        nlinarith
      linarith [quad_tri_le_of_mul_nonneg (A := A) (B := B) (C := C) z]
    · let r₀ : ℝ := |B| / (2 * (1 - |C|))
      have hr0 : 0 ≤ r₀ := div_nonneg (abs_nonneg B) (by linarith)
      have hr1 : r₀ ≤ 1 := (div_le_one (by linarith)).mpr (le_of_lt hB)
      obtain ⟨z, hz, hnorm_z, hnorm_val⟩ := exists_disc_point_real_aligned A B C r₀ hr0 hr1
      refine ⟨z, hz, ?_⟩
      have hACr : 0 ≤ A * (C * r₀ ^ 2) := by
        rw [← mul_assoc]
        exact mul_nonneg hAC (sq_nonneg r₀)
      rw [hnorm_val, hnorm_z, abs_add_eq_add_of_mul_nonneg hACr, abs_mul,
        abs_of_nonneg (sq_nonneg r₀)]
      have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
      dsimp [r₀]
      field_simp [h1C_ne]
      nlinarith

private lemma quad_vertex_right_eq {a b c α : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hα_sq : α ^ 2 = 1 + b ^ 2 / (4 * a * c)) :
    c * (2 * a * (α + 1) / b) ^ 2 - a = 4 * a * c * (2 * a * (α + 1) / b) / b := by
  have h1 : 4 * a * c * α ^ 2 = 4 * a * c + b ^ 2 := by
    rw [hα_sq]; field_simp [ha, hc]
  field_simp [hb]
  linear_combination h1

private lemma quad_vertex_left_eq {a b c α : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hα_sq : α ^ 2 = 1 + b ^ 2 / (4 * a * c)) :
    a - c * (2 * a * (α - 1) / b) ^ 2 = 4 * a * c * (2 * a * (α - 1) / b) / b := by
  have h1 : 4 * a * c * α ^ 2 = 4 * a * c + b ^ 2 := by
    rw [hα_sq]; field_simp [ha, hc]
  field_simp [hb]
  linear_combination -h1

private lemma quad_vertex_factor_right {a b c α r : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hα_sq : α ^ 2 = 1 + b ^ 2 / (4 * a * c)) :
    b * c * (r - 2 * a * (α + 1) / b) * (r + 2 * a * (α - 1) / b) =
      b * (c * r ^ 2 - a) - 4 * a * c * r := by
  have h1 : 4 * a * c * α ^ 2 = 4 * a * c + b ^ 2 := by
    rw [hα_sq]; field_simp [ha, hc]
  field_simp [hb]
  linear_combination -(a * h1)

private lemma quad_vertex_factor_left {a b c α r : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hα_sq : α ^ 2 = 1 + b ^ 2 / (4 * a * c)) :
    b * c * (r - 2 * a * (α - 1) / b) * (r + 2 * a * (α + 1) / b) =
      4 * a * c * r - b * (a - c * r ^ 2) := by
  have h1 : 4 * a * c * α ^ 2 = 4 * a * c + b ^ 2 := by
    rw [hα_sq]; field_simp [ha, hc]
  field_simp [hb]
  linear_combination -(a * h1)

private lemma discObj_le_of_real_bound_of_mul_neg {A B C M : ℝ} (hAC : A * C < 0)
    (hreal : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |A + C * r ^ 2| + |B| * r + 1 - r ^ 2 ≤ M)
    (hvert : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 →
      |B| * |A + C| ≤ 4 * |A| * |C| →
      (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ M := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  by_cases houter : 4 * |A| * |C| * ‖z‖ ≤ |B| * |A + C * ‖z‖ ^ 2|
  · exact (by linarith [norm_quad_le_of_mul_neg_outer hAC houter] :
      ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤
        |A + C * ‖z‖ ^ 2| + |B| * ‖z‖ + 1 - ‖z‖ ^ 2).trans (hreal ‖z‖ hr0 hz)
  · push Not at houter
    have hA_ne : A ≠ 0 := left_ne_zero_of_mul (ne_of_lt hAC)
    have hC_ne : C ≠ 0 := right_ne_zero_of_mul (ne_of_lt hAC)
    have hA_pos : 0 < |A| := abs_pos.mpr hA_ne
    have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
    have h4AC : 4 * A * C < 0 := by linarith
    have hAC_abs : |A| * |C| = -(A * C) := by rw [← abs_mul, abs_of_neg hAC]
    have hrad : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by
      have : B ^ 2 / (4 * A * C) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) (le_of_lt h4AC)
      linarith
    set α : ℝ := Real.sqrt (1 - B ^ 2 / (4 * A * C))
    have hα_ge1 : 1 ≤ α := by
      have h1 : 1 ≤ 1 - B ^ 2 / (4 * A * C) := by
        have : B ^ 2 / (4 * A * C) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) (le_of_lt h4AC)
        linarith
      exact Real.one_le_sqrt.mpr h1
    have hα_sq : α ^ 2 = 1 + |B| ^ 2 / (4 * |A| * |C|) := by
      dsimp [α]
      rw [Real.sq_sqrt hrad, sq_abs]
      have hden : 4 * A * C = -(4 * |A| * |C|) := by linarith
      rw [hden]
      ring
    have hα_ident : 4 * |A| * |C| * α ^ 2 = 4 * |A| * |C| + |B| ^ 2 := by
      rw [hα_sq]; field_simp [hA_pos.ne', hC_pos.ne']
    have hint : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤
        (|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2 := by
      linarith [norm_quad_le_interior (B := B) hAC z]
    refine hint.trans ?_
    have hz2_le_one : ‖z‖ ^ 2 ≤ 1 := by
      have := mul_nonneg (show 0 ≤ 1 - ‖z‖ by linarith) (show 0 ≤ 1 + ‖z‖ by linarith)
      linarith [show (1 - ‖z‖) * (1 + ‖z‖) = 1 - ‖z‖ ^ 2 by ring]
    by_cases hK : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2
    · have hCα : 1 ≤ |C| * α := by
        have h1 := mul_le_mul_of_nonneg_right hK (le_of_lt hC_pos)
        rw [mul_threshold_eq hAC] at h1
        have hsq : 1 ^ 2 ≤ (|C| * α) ^ 2 := by
          rw [one_pow, mul_pow, hα_sq, sq_abs B]
          have hmul : |C| ^ 2 * (1 + B ^ 2 / (4 * |A| * |C|)) =
              |C| ^ 2 + |C| * B ^ 2 / (4 * |A|) := by
            field_simp [hA_pos.ne', hC_pos.ne']
          rw [hmul]
          have hdiv : 1 - |C| ^ 2 ≤ |C| * B ^ 2 / (4 * |A|) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          linarith
        exact (sq_le_sq₀ zero_le_one (mul_nonneg hC_pos.le (by linarith))).mp hsq
      by_cases hB0 : B = 0
      · have hv1 : |B| * |A + C| ≤ 4 * |A| * |C| := by
          simp only [hB0, abs_zero, zero_mul]
          positivity
        have hstep : (|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2 ≤ (|A| + |C|) * α := by
          have hnn := mul_nonneg (show 0 ≤ |C| * α - 1 by linarith)
            (show 0 ≤ 1 - ‖z‖ ^ 2 by linarith)
          linarith [show (|A| + |C|) * α - ((|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2) =
            (|C| * α - 1) * (1 - ‖z‖ ^ 2) by ring]
        exact hstep.trans (hvert hK hv1)
      · have hB_pos : 0 < |B| := abs_pos.mpr hB0
        set rR : ℝ := 2 * |A| * (α + 1) / |B|
        have hrR_pos : 0 < rR := by positivity
        have hrR_eq : |C| * rR ^ 2 - |A| = 4 * |A| * |C| * rR / |B| :=
          quad_vertex_right_eq hA_pos.ne' hB_pos.ne' hC_pos.ne' hα_sq
        have hrR_val : (|A| + |C| * rR ^ 2) * α = |A + C * rR ^ 2| + |B| * rR := by
          have hge : |A| ≤ |C| * rR ^ 2 := by
            have : 0 ≤ 4 * |A| * |C| * rR / |B| := by positivity
            linarith
          have hmul_np : C * rR ^ 2 * A ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hAC) (sq_nonneg rR)
            linarith [show A * C * rR ^ 2 = C * rR ^ 2 * A by ring]
          have habs : |A + C * rR ^ 2| = |C| * rR ^ 2 - |A| := by
            rw [add_comm, abs_add_eq_sub_of_mul_nonpos hmul_np
              (by rw [abs_mul, abs_of_nonneg (sq_nonneg rR)]; exact hge),
              abs_mul, abs_of_nonneg (sq_nonneg rR)]
          have hadd : |A| + |C| * rR ^ 2 = 2 * |A| + 4 * |A| * |C| * rR / |B| := by linarith
          rw [habs, hrR_eq, hadd]
          dsimp [rR]
          field_simp [hB_pos.ne']
          linear_combination hα_ident
        by_cases hrR1 : rR ≤ 1
        · have hz_le_rR : ‖z‖ ≤ rR := by
            have hbound : |B| * (|C| * ‖z‖ ^ 2 - |A|) < 4 * |A| * |C| * ‖z‖ := by
              have h1 : |C| * ‖z‖ ^ 2 - |A| ≤ |A + C * ‖z‖ ^ 2| := by
                have := abs_sub_abs_le_abs_sub (C * ‖z‖ ^ 2) (-A)
                rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul,
                  abs_of_nonneg (sq_nonneg ‖z‖)] at this
                exact this
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hB_pos.le) houter
            have hquad : |B| * |C| * (‖z‖ - rR) * (‖z‖ + 2 * |A| * (α - 1) / |B|) < 0 := by
              rw [quad_vertex_factor_right hA_pos.ne' hB_pos.ne' hC_pos.ne' hα_sq]
              linarith
            by_contra hge
            push Not at hge
            have hnn1 : 0 ≤ 2 * |A| * (α - 1) / |B| :=
              div_nonneg (mul_nonneg (by positivity) (by linarith)) hB_pos.le
            have hnn : 0 ≤ |B| * |C| * (‖z‖ - rR) * (‖z‖ + 2 * |A| * (α - 1) / |B|) :=
              mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
            linarith
          have hstep : (|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2 ≤
              (|A| + |C| * rR ^ 2) * α + 1 - rR ^ 2 := by
            have hsq : ‖z‖ ^ 2 ≤ rR ^ 2 :=
              (sq_le_sq₀ hr0 hrR_pos.le).mpr hz_le_rR
            have hnn := mul_nonneg (show 0 ≤ |C| * α - 1 by linarith)
              (show 0 ≤ rR ^ 2 - ‖z‖ ^ 2 by linarith)
            linarith [show (|A| + |C| * rR ^ 2) * α + 1 - rR ^ 2 -
              ((|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2) =
              (|C| * α - 1) * (rR ^ 2 - ‖z‖ ^ 2) by ring]
          rw [hrR_val] at hstep
          exact hstep.trans (hreal rR hrR_pos.le hrR1)
        · push Not at hrR1
          have hv_right : |B| * (|C| - |A|) ≤ 4 * |A| * |C| := by
            have hnn1 : 0 ≤ 2 * |A| * (α - 1) / |B| :=
              div_nonneg (mul_nonneg (by positivity) (by linarith)) hB_pos.le
            have hneg : |B| * |C| * (1 - rR) * (1 + 2 * |A| * (α - 1) / |B|) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by linarith)
            rw [quad_vertex_factor_right hA_pos.ne' hB_pos.ne' hC_pos.ne' hα_sq, one_pow,
              mul_one, mul_one] at hneg
            linarith
          set rL : ℝ := 2 * |A| * (α - 1) / |B|
          have hrL_le_z : rL ≤ ‖z‖ := by
            have hbound : |B| * (|A| - |C| * ‖z‖ ^ 2) < 4 * |A| * |C| * ‖z‖ := by
              have h1 : |A| - |C| * ‖z‖ ^ 2 ≤ |A + C * ‖z‖ ^ 2| := by
                have := abs_sub_abs_le_abs_sub A (-(C * ‖z‖ ^ 2))
                rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)] at this
                exact this
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hB_pos.le) houter
            have hquad : 0 < |B| * |C| * (‖z‖ - rL) * (‖z‖ + rR) := by
              rw [quad_vertex_factor_left hA_pos.ne' hB_pos.ne' hC_pos.ne' hα_sq]
              linarith
            by_contra hlt
            push Not at hlt
            have hnp : |B| * |C| * (‖z‖ - rL) * (‖z‖ + rR) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by linarith)
            linarith
          have hrL1 : rL ≤ 1 := hrL_le_z.trans hz
          have hv_left : |B| * (|A| - |C|) ≤ 4 * |A| * |C| := by
            have hnn : 0 ≤ |B| * |C| * (1 - rL) * (1 + rR) :=
              mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
            rw [quad_vertex_factor_left hA_pos.ne' hB_pos.ne' hC_pos.ne' hα_sq, one_pow,
              mul_one, mul_one] at hnn
            linarith
          have hv1 : |B| * |A + C| ≤ 4 * |A| * |C| := by
            by_cases hCA : |C| ≤ |A|
            · rw [abs_add_eq_sub_of_mul_nonpos (le_of_lt hAC) hCA]
              exact hv_left
            · push Not at hCA
              rw [add_comm, abs_add_eq_sub_of_mul_nonpos (by linarith) (le_of_lt hCA)]
              exact hv_right
          have hstep : (|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2 ≤ (|A| + |C|) * α := by
            have hnn := mul_nonneg (show 0 ≤ |C| * α - 1 by linarith)
              (show 0 ≤ 1 - ‖z‖ ^ 2 by linarith)
            linarith [show (|A| + |C|) * α - ((|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2) =
              (|C| * α - 1) * (1 - ‖z‖ ^ 2) by ring]
          exact hstep.trans (hvert hK hv1)
    · push Not at hK
      have hCα : |C| * α < 1 := by
        have h1 := mul_lt_mul_of_pos_right hK hC_pos
        rw [mul_threshold_eq hAC] at h1
        have hsq : (|C| * α) ^ 2 < 1 ^ 2 := by
          rw [one_pow, mul_pow, hα_sq, sq_abs B]
          have hmul : |C| ^ 2 * (1 + B ^ 2 / (4 * |A| * |C|)) =
              |C| ^ 2 + |C| * B ^ 2 / (4 * |A|) := by
            field_simp [hA_pos.ne', hC_pos.ne']
          rw [hmul]
          have hdiv : |C| * B ^ 2 / (4 * |A|) < 1 - |C| ^ 2 := by
            rw [div_lt_iff₀ (by positivity)]
            linarith
          linarith
        by_contra hge
        push Not at hge
        have := (sq_le_sq₀ zero_le_one (mul_nonneg hC_pos.le (by linarith))).mpr hge
        linarith
      by_cases hB0 : B = 0
      · have hα1 : α = 1 := by dsimp [α]; simp [hB0]
        have hClt1 : |C| < 1 := by rw [hα1, mul_one] at hCα; exact hCα
        have hstep : (|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2 ≤ |A| + 1 := by
          rw [hα1, mul_one]
          have hnn := mul_nonneg (show 0 ≤ 1 - |C| by linarith) (sq_nonneg ‖z‖)
          linarith [show |A| + 1 - (|A| + |C| * ‖z‖ ^ 2 + 1 - ‖z‖ ^ 2) =
            (1 - |C|) * ‖z‖ ^ 2 by ring]
        have h0 := hreal 0 le_rfl zero_le_one
        simp only [sq, mul_zero, add_zero, hB0, abs_zero, sub_zero] at h0
        linarith
      · have hB_pos : 0 < |B| := abs_pos.mpr hB0
        set rL : ℝ := 2 * |A| * (α - 1) / |B|
        set rR : ℝ := 2 * |A| * (α + 1) / |B|
        have hrR_pos : 0 < rR := by positivity
        have hrL_nn : 0 ≤ rL :=
          div_nonneg (mul_nonneg (by positivity) (by linarith)) hB_pos.le
        have hrL_le_z : rL ≤ ‖z‖ := by
          have hbound : |B| * (|A| - |C| * ‖z‖ ^ 2) < 4 * |A| * |C| * ‖z‖ := by
            have h1 : |A| - |C| * ‖z‖ ^ 2 ≤ |A + C * ‖z‖ ^ 2| := by
              have := abs_sub_abs_le_abs_sub A (-(C * ‖z‖ ^ 2))
              rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)] at this
              exact this
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hB_pos.le) houter
          have hquad : 0 < |B| * |C| * (‖z‖ - rL) * (‖z‖ + rR) := by
            rw [quad_vertex_factor_left hA_pos.ne' hB_pos.ne' hC_pos.ne' hα_sq]
            linarith
          by_contra hlt
          push Not at hlt
          have hnp : |B| * |C| * (‖z‖ - rL) * (‖z‖ + rR) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by linarith)
          linarith
        have hrL_eq : |A| - |C| * rL ^ 2 = 4 * |A| * |C| * rL / |B| :=
          quad_vertex_left_eq hA_pos.ne' hB_pos.ne' hC_pos.ne' hα_sq
        have hrL_val : (|A| + |C| * rL ^ 2) * α = |A + C * rL ^ 2| + |B| * rL := by
          have hle : |C| * rL ^ 2 ≤ |A| := by
            have : 0 ≤ 4 * |A| * |C| * rL / |B| := by positivity
            linarith
          have hmul_np : A * (C * rL ^ 2) ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hAC) (sq_nonneg rL)
            linarith [show A * (C * rL ^ 2) = A * C * rL ^ 2 by ring]
          have habs : |A + C * rL ^ 2| = |A| - |C| * rL ^ 2 := by
            rw [abs_add_eq_sub_of_mul_nonpos hmul_np
              (by rw [abs_mul, abs_of_nonneg (sq_nonneg rL)]; exact hle),
              abs_mul, abs_of_nonneg (sq_nonneg rL)]
          have hadd : |A| + |C| * rL ^ 2 = 2 * |A| - 4 * |A| * |C| * rL / |B| := by linarith
          rw [habs, hrL_eq, hadd]
          dsimp [rL]
          field_simp [hB_pos.ne']
          linear_combination -hα_ident
        have hstep : (|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2 ≤
            (|A| + |C| * rL ^ 2) * α + 1 - rL ^ 2 := by
          have hsq : rL ^ 2 ≤ ‖z‖ ^ 2 := (sq_le_sq₀ hrL_nn hr0).mpr hrL_le_z
          have hnn := mul_nonneg (show 0 ≤ 1 - |C| * α by linarith)
            (show 0 ≤ ‖z‖ ^ 2 - rL ^ 2 by linarith)
          linarith [show (|A| + |C| * rL ^ 2) * α + 1 - rL ^ 2 -
            ((|A| + |C| * ‖z‖ ^ 2) * α + 1 - ‖z‖ ^ 2) =
            (1 - |C| * α) * (‖z‖ ^ 2 - rL ^ 2) by ring]
        rw [hrL_val] at hstep
        exact hstep.trans (hreal rL hrL_nn (hrL_le_z.trans hz))

private lemma choKimSugawaY_of_mul_neg_case1 {A B C : ℝ} (hAC : A * C < 0)
    (hK : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2) (hB : |B| < 2 * (1 - |C|)) :
    choKimSugawaY A B C = 1 - |A| + B ^ 2 / (4 * (1 - |C|)) := by
  have h1C : 0 < 1 - |C| := by linarith [abs_nonneg B]
  have h1C_ne : 1 - |C| ≠ 0 := ne_of_gt h1C
  have h1pC_ne : 1 + |C| ≠ 0 := by linarith [abs_nonneg C]
  have hA_pos : 0 < |A| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt hAC))
  have hC_pos : 0 < |C| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt hAC))
  have hKB : 4 * |A| * (1 - |C| ^ 2) ≤ |C| * B ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hK (le_of_lt hC_pos)
    rw [mul_threshold_eq hAC] at h1
    linarith
  apply choKimSugawaY_eq_of_bounds
  · intro z hz
    refine discObj_le_of_real_bound_of_mul_neg hAC ?_ ?_ hz
    · intro r hr0 _
      have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
      by_cases hCr : |A| ≤ |C| * r ^ 2
      · have habs : |A + C * r ^ 2| = |C| * r ^ 2 - |A| := by
          rw [add_comm, abs_add_eq_sub_of_mul_nonpos (by nlinarith [sq_nonneg r])
            (by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]; exact hCr),
            abs_mul, abs_of_nonneg (sq_nonneg r)]
        have hsq : 0 ≤ (|B| - 2 * (1 - |C|) * r) ^ 2 / (4 * (1 - |C|)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        have hdiff : (1 - |A| + B ^ 2 / (4 * (1 - |C|))) -
            (|C| * r ^ 2 - |A| + |B| * r + 1 - r ^ 2) =
            (|B| - 2 * (1 - |C|) * r) ^ 2 / (4 * (1 - |C|)) := by
          field_simp [h1C_ne]
          nlinarith
        linarith
      · push Not at hCr
        have habs : |A + C * r ^ 2| = |A| - |C| * r ^ 2 := by
          rw [abs_add_eq_sub_of_mul_nonpos (by nlinarith [sq_nonneg r])
            (by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]; exact le_of_lt hCr),
            abs_mul, abs_of_nonneg (sq_nonneg r)]
        have hsq : 0 ≤ (|B| - 2 * (1 + |C|) * r) ^ 2 / (4 * (1 + |C|)) :=
          div_nonneg (sq_nonneg _) (by linarith [abs_nonneg C])
        have hstep1 : |A| - |C| * r ^ 2 + |B| * r + 1 - r ^ 2 ≤
            1 + |A| + B ^ 2 / (4 * (1 + |C|)) := by
          have hdiff : (1 + |A| + B ^ 2 / (4 * (1 + |C|))) -
              (|A| - |C| * r ^ 2 + |B| * r + 1 - r ^ 2) =
              (|B| - 2 * (1 + |C|) * r) ^ 2 / (4 * (1 + |C|)) := by
            field_simp [h1pC_ne]
            nlinarith
          linarith
        have hstep2 : 1 + |A| + B ^ 2 / (4 * (1 + |C|)) ≤ 1 - |A| + B ^ 2 / (4 * (1 - |C|)) := by
          have hden_ne : 1 - |C| ^ 2 ≠ 0 := by nlinarith
          have hdiff : (1 - |A| + B ^ 2 / (4 * (1 - |C|))) - (1 + |A| + B ^ 2 / (4 * (1 + |C|))) =
              (|C| * B ^ 2 - 4 * |A| * (1 - |C| ^ 2)) / (2 * (1 - |C| ^ 2)) := by
            field_simp [h1C_ne, h1pC_ne, hden_ne]
            ring
          have hden : 0 < 2 * (1 - |C| ^ 2) := by nlinarith
          have hnonneg : 0 ≤ (|C| * B ^ 2 - 4 * |A| * (1 - |C| ^ 2)) / (2 * (1 - |C| ^ 2)) :=
            div_nonneg (by linarith) (le_of_lt hden)
          linarith
        linarith
    · intro _ hv1
      exfalso
      have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
      have hB_sq : B ^ 2 < 4 * (1 - |C|) ^ 2 := by nlinarith [abs_nonneg B]
      have ha_lt : |A| * (1 + |C|) < |C| * (1 - |C|) := by
        have h1 : 4 * |A| * (1 - |C| ^ 2) < 4 * |C| * (1 - |C|) ^ 2 := by nlinarith
        have hid : 4 * |A| * (1 - |C| ^ 2) - 4 * |C| * (1 - |C|) ^ 2 =
            4 * (1 - |C|) * (|A| * (1 + |C|) - |C| * (1 - |C|)) := by ring
        nlinarith
      have hAC_lt : |A| < |C| := by nlinarith
      have habs : |A + C| = |C| - |A| := by
        rw [add_comm, abs_add_eq_sub_of_mul_nonpos (by linarith) hAC_lt.le]
      rw [habs] at hv1
      have hsq1 : |C| * B ^ 2 * (|C| - |A|) ^ 2 ≤ 16 * |A| ^ 2 * |C| ^ 3 := by
        have h1 : (|B| * (|C| - |A|)) ^ 2 ≤ (4 * |A| * |C|) ^ 2 :=
          (sq_le_sq₀ (mul_nonneg (abs_nonneg B) (by linarith)) (by positivity)).mpr hv1
        have h2 : B ^ 2 * (|C| - |A|) ^ 2 ≤ 16 * |A| ^ 2 * |C| ^ 2 := by
          rw [← hB2]
          linarith [show (|B| * (|C| - |A|)) ^ 2 = |B| ^ 2 * (|C| - |A|) ^ 2 by ring,
            show (4 * |A| * |C|) ^ 2 = 16 * |A| ^ 2 * |C| ^ 2 by ring]
        have h3 := mul_le_mul_of_nonneg_left h2 hC_pos.le
        linarith [show |C| * (B ^ 2 * (|C| - |A|) ^ 2) = |C| * B ^ 2 * (|C| - |A|) ^ 2 by ring,
          show |C| * (16 * |A| ^ 2 * |C| ^ 2) = 16 * |A| ^ 2 * |C| ^ 3 by ring]
      have hsq2 : 4 * |A| * (1 - |C| ^ 2) * (|C| - |A|) ^ 2 ≤ |C| * B ^ 2 * (|C| - |A|) ^ 2 :=
        mul_le_mul_of_nonneg_right hKB (sq_nonneg _)
      have hstrict : 4 * |A| * |C| ^ 3 < (1 - |C| ^ 2) * (|C| - |A|) ^ 2 := by
        have hpos1 : 0 < |C| * (1 - |C|) - |A| * (1 + |C|) := by linarith
        have hid : (1 + |C|) ^ 2 * ((1 - |C| ^ 2) * (|C| - |A|) ^ 2 - 4 * |A| * |C| ^ 3) =
            (|C| * (1 - |C|) - |A| * (1 + |C|)) *
              ((1 - |C|) * (|C| - |A|) * (1 + |C|) ^ 2 +
                (1 - |C|) * (2 * |C| ^ 2) * (1 + |C|) + 4 * |C| ^ 3 * (1 + |C|)) := by ring
        have hpos_prod : 0 < (|C| * (1 - |C|) - |A| * (1 + |C|)) *
            ((1 - |C|) * (|C| - |A|) * (1 + |C|) ^ 2 +
              (1 - |C|) * (2 * |C| ^ 2) * (1 + |C|) + 4 * |C| ^ 3 * (1 + |C|)) := by
          refine mul_pos hpos1 ?_
          have h1 : 0 < (1 - |C|) * (|C| - |A|) * (1 + |C|) ^ 2 := by positivity
          have h2 : 0 < (1 - |C|) * (2 * |C| ^ 2) * (1 + |C|) := by positivity
          have h3 : 0 < 4 * |C| ^ 3 * (1 + |C|) := by positivity
          linarith
        have hpos_lhs : 0 < (1 + |C|) ^ 2 *
            ((1 - |C| ^ 2) * (|C| - |A|) ^ 2 - 4 * |A| * |C| ^ 3) := by linarith
        by_contra hle
        push Not at hle
        have : (1 + |C|) ^ 2 * ((1 - |C| ^ 2) * (|C| - |A|) ^ 2 - 4 * |A| * |C| ^ 3) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
        linarith
      have hstrict2 := mul_lt_mul_of_pos_left hstrict (show 0 < 4 * |A| by positivity)
      linarith [show 4 * |A| * (4 * |A| * |C| ^ 3) = 16 * |A| ^ 2 * |C| ^ 3 by ring,
        show 4 * |A| * ((1 - |C| ^ 2) * (|C| - |A|) ^ 2) =
          4 * |A| * (1 - |C| ^ 2) * (|C| - |A|) ^ 2 by ring]
  · let r₁ : ℝ := |B| / (2 * (1 - |C|))
    have hr0 : 0 ≤ r₁ := div_nonneg (abs_nonneg B) (by linarith)
    have hr1 : r₁ ≤ 1 := (div_le_one (by linarith)).mpr (le_of_lt hB)
    obtain ⟨z, hz, hnorm_z, hnorm_val⟩ := exists_disc_point_real_aligned A B C r₁ hr0 hr1
    refine ⟨z, hz, ?_⟩
    have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
    have hCr1 : |A| ≤ |C| * r₁ ^ 2 := by
      dsimp [r₁]
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have hrem : 0 ≤ 8 * |A| * |C| * (1 - |C|) := by positivity
      linarith [show 4 * |A| * (1 - |C| ^ 2) - |A| * (2 * (1 - |C|)) ^ 2 =
        8 * |A| * |C| * (1 - |C|) by ring, hKB, show |C| * |B| ^ 2 = |C| * B ^ 2 by rw [hB2]]
    have hmul_np : C * r₁ ^ 2 * A ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hAC) (sq_nonneg r₁)
      linarith [show A * C * r₁ ^ 2 = C * r₁ ^ 2 * A by ring]
    have habs_r1 : |A + C * r₁ ^ 2| = |C| * r₁ ^ 2 - |A| := by
      rw [add_comm A, abs_add_eq_sub_of_mul_nonpos hmul_np
        (by rw [abs_mul, abs_of_nonneg (sq_nonneg r₁)]; exact hCr1),
        abs_mul, abs_of_nonneg (sq_nonneg r₁)]
    rw [hnorm_val, hnorm_z, habs_r1]
    have hid : 1 - |A| + B ^ 2 / (4 * (1 - |C|)) =
        |C| * (|B| / (2 * (1 - |C|))) ^ 2 - |A| + |B| * (|B| / (2 * (1 - |C|))) +
          1 - (|B| / (2 * (1 - |C|))) ^ 2 := by
      field_simp [h1C_ne]
      rw [hB2]
      ring
    dsimp [r₁]
    linarith

private lemma choKimSugawaY_of_mul_neg_case2 {A B C : ℝ} (hAC : A * C < 0)
    (hB : B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))) :
    choKimSugawaY A B C = 1 + |A| + B ^ 2 / (4 * (1 + |C|)) := by
  have hB_bound1 : B ^ 2 < 4 * (1 + |C|) ^ 2 := lt_of_lt_of_le hB (min_le_left _ _)
  have hB_bound2 : B ^ 2 < -4 * A * C * (C⁻¹ ^ 2 - 1) := lt_of_lt_of_le hB (min_le_right _ _)
  have hC_pos : 0 < |C| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt hAC))
  have hKB : |C| * B ^ 2 < 4 * |A| * (1 - |C| ^ 2) := by
    have h1 := mul_lt_mul_of_pos_right hB_bound2 hC_pos
    rw [mul_threshold_eq hAC] at h1
    linarith
  have h1pC : 0 < 1 + |C| := by linarith
  have h1C : 0 < 1 - |C| := by
    have hpos : 0 < 4 * |A| * (1 - |C| ^ 2) := by linarith [mul_nonneg hC_pos.le (sq_nonneg B)]
    have hA_pos : 0 < |A| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt hAC))
    have hid : 1 - |C| ^ 2 = (1 - |C|) * (1 + |C|) := by ring
    rw [hid] at hpos
    by_contra hle
    push Not at hle
    have hnp : 4 * |A| * ((1 - |C|) * (1 + |C|)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt h1pC))
    linarith
  have h1C_ne : 1 - |C| ≠ 0 := ne_of_gt h1C
  have h1pC_ne : 1 + |C| ≠ 0 := by linarith [abs_nonneg C]
  apply choKimSugawaY_eq_of_bounds
  · intro z hz
    refine discObj_le_of_real_bound_of_mul_neg hAC ?_
      (fun hK _ ↦ absurd hK (not_le.mpr hB_bound2)) hz
    intro r _ _
    have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
    by_cases hCr : |A| ≤ |C| * r ^ 2
    · have habs : |A + C * r ^ 2| = |C| * r ^ 2 - |A| := by
        rw [add_comm, abs_add_eq_sub_of_mul_nonpos (by nlinarith [sq_nonneg r])
          (by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]; exact hCr),
          abs_mul, abs_of_nonneg (sq_nonneg r)]
      have hsq : 0 ≤ (|B| - 2 * (1 - |C|) * r) ^ 2 / (4 * (1 - |C|)) :=
        div_nonneg (sq_nonneg _) (by linarith)
      have hstep1 : |C| * r ^ 2 - |A| + |B| * r + 1 - r ^ 2 ≤
          1 - |A| + B ^ 2 / (4 * (1 - |C|)) := by
        have hdiff : (1 - |A| + B ^ 2 / (4 * (1 - |C|))) -
            (|C| * r ^ 2 - |A| + |B| * r + 1 - r ^ 2) =
            (|B| - 2 * (1 - |C|) * r) ^ 2 / (4 * (1 - |C|)) := by
          field_simp [h1C_ne]
          nlinarith
        linarith
      have hstep2 : 1 - |A| + B ^ 2 / (4 * (1 - |C|)) ≤ 1 + |A| + B ^ 2 / (4 * (1 + |C|)) := by
        have hden_ne : 1 - |C| ^ 2 ≠ 0 := by nlinarith
        have hdiff : (1 + |A| + B ^ 2 / (4 * (1 + |C|))) - (1 - |A| + B ^ 2 / (4 * (1 - |C|))) =
            (4 * |A| * (1 - |C| ^ 2) - |C| * B ^ 2) / (2 * (1 - |C| ^ 2)) := by
          field_simp [h1C_ne, h1pC_ne, hden_ne]
          ring
        have hden : 0 < 2 * (1 - |C| ^ 2) := by nlinarith
        have hnonneg : 0 ≤ (4 * |A| * (1 - |C| ^ 2) - |C| * B ^ 2) / (2 * (1 - |C| ^ 2)) :=
          div_nonneg (by linarith) (le_of_lt hden)
        linarith
      linarith
    · push Not at hCr
      have habs : |A + C * r ^ 2| = |A| - |C| * r ^ 2 := by
        rw [abs_add_eq_sub_of_mul_nonpos (by nlinarith [sq_nonneg r])
          (by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]; exact le_of_lt hCr),
          abs_mul, abs_of_nonneg (sq_nonneg r)]
      have hsq : 0 ≤ (|B| - 2 * (1 + |C|) * r) ^ 2 / (4 * (1 + |C|)) :=
        div_nonneg (sq_nonneg _) (by linarith [abs_nonneg C])
      have hdiff : (1 + |A| + B ^ 2 / (4 * (1 + |C|))) -
          (|A| - |C| * r ^ 2 + |B| * r + 1 - r ^ 2) =
          (|B| - 2 * (1 + |C|) * r) ^ 2 / (4 * (1 + |C|)) := by
        field_simp [h1pC_ne]
        nlinarith
      linarith
  · let r₂ : ℝ := |B| / (2 * (1 + |C|))
    have hr0 : 0 ≤ r₂ := div_nonneg (abs_nonneg B) (by linarith [abs_nonneg C])
    have hB_lt : |B| < 2 * (1 + |C|) := by
      have hB2 : |B| ^ 2 < (2 * (1 + |C|)) ^ 2 := by
        rw [sq_abs]
        linarith
      nlinarith [abs_nonneg B]
    have hr1 : r₂ ≤ 1 := (div_le_one (by linarith [abs_nonneg C])).mpr (le_of_lt hB_lt)
    obtain ⟨z, hz, hnorm_z, hnorm_val⟩ := exists_disc_point_real_aligned A B C r₂ hr0 hr1
    refine ⟨z, hz, ?_⟩
    have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
    have hCr2 : |C * r₂ ^ 2| ≤ |A| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r₂)]
      dsimp [r₂]
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hA_nonneg : 0 ≤ |A| := abs_nonneg A
      nlinarith [sq_nonneg |C|]
    rw [hnorm_val, hnorm_z, abs_add_eq_sub_of_mul_nonpos (by nlinarith [sq_nonneg r₂]) hCr2,
      abs_mul, abs_of_nonneg (sq_nonneg r₂)]
    dsimp [r₂]
    field_simp [h1pC_ne]
    nlinarith

private lemma choKimSugawaY_of_mul_neg_case3_R2_real_le {A B C : ℝ} (hAC : A * C < 0)
    (hB_ge_1C : 2 * (1 - |C|) ≤ |B|) (hR2 : |A * B| ≤ |C| * (|B| - 4 * |A|))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |A + C * r ^ 2| + |B| * r + 1 - r ^ 2 ≤ -|A| + |B| + |C| := by
  have hA_pos : 0 < |A| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt hAC))
  have hC_pos : 0 < |C| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt hAC))
  have hAB : |A * B| = |A| * |B| := abs_mul A B
  have hB_pos : 0 < |B| := by nlinarith [abs_nonneg B]
  have hAC_lt : |A| < |C| := by nlinarith
  by_cases hCr : |A| ≤ |C| * r ^ 2
  · have habs : |A + C * r ^ 2| = |C| * r ^ 2 - |A| := by
      rw [add_comm, abs_add_eq_sub_of_mul_nonpos (by nlinarith [sq_nonneg r])
        (by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]; exact hCr),
        abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hdiff : (-|A| + |B| + |C|) - (|C| * r ^ 2 - |A| + |B| * r + 1 - r ^ 2) =
        (1 - r) * (|B| - (1 - |C|) * (1 + r)) := by ring
    have hfactor : 0 ≤ |B| - (1 - |C|) * (1 + r) := by
      by_cases hC1 : |C| ≤ 1
      · nlinarith
      · have hnp : (1 - |C|) * (1 + r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith [abs_nonneg B]
    have hnonneg : 0 ≤ (1 - r) * (|B| - (1 - |C|) * (1 + r)) :=
      mul_nonneg (by linarith) hfactor
    linarith
  · push Not at hCr
    have habs : |A + C * r ^ 2| = |A| - |C| * r ^ 2 := by
      rw [abs_add_eq_sub_of_mul_nonpos (by nlinarith [sq_nonneg r])
        (by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]; exact le_of_lt hCr),
        abs_mul, abs_of_nonneg (sq_nonneg r)]
    let g : ℝ := (1 + |C|) * r ^ 2 - |B| * r + (|B| + |C| - 1 - 2 * |A|)
    have hdiff : (-|A| + |B| + |C|) - (|A| - |C| * r ^ 2 + |B| * r + 1 - r ^ 2) = g := by
      dsimp [g]; ring
    have hg_nonneg : 0 ≤ g := by
      by_cases hB2C : 2 * (1 + |C|) ≤ |B|
      · have hid : g = 2 * (|C| - |A|) + (1 - r) * (|B| - (1 + |C|) * (1 + r)) := by
          dsimp [g]; ring
        have hnonneg1 : 0 ≤ (1 - r) * (|B| - (1 + |C|) * (1 + r)) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      · push Not at hB2C
        have hAC_2 : 2 * |A| * |C| < (|C| - |A|) * (1 + |C|) := by nlinarith
        by_cases hsub : |A| * (1 + |C|) ≤ |C| * (1 - |C|)
        · have h1 : 0 ≤ (1 + |C|) * g := by
            have hlin : 0 ≤ (1 + |C|) * ((1 - r) * (|B| - 2 * (1 - |C|))) :=
              mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
            have hid : (1 + |C|) * g - (1 + |C|) * ((1 - r) * (|B| - 2 * (1 - |C|))) =
                ((1 + |C|) * r - (1 - |C|)) ^ 2 +
                  2 * (|C| * (1 - |C|) - |A| * (1 + |C|)) := by
              dsimp [g]; ring
            nlinarith [sq_nonneg ((1 + |C|) * r - (1 - |C|))]
          exact nonneg_of_mul_nonneg_right h1 (by linarith)
        · push Not at hsub
          have hlin : 0 ≤ (|C| - |A|) * (1 + |C|) *
              ((1 - r) * ((|C| - |A|) * |B| - 4 * |A| * |C|)) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith))
              (mul_nonneg (by linarith) (by nlinarith))
          have hrem : 0 ≤ (|A| * (1 + |C|) - |C| * (1 - |C|)) *
              ((|C| - |A|) * (1 + |C|) - 2 * |A| * |C| + 2 * |A| * (|C| - |A|)) :=
            mul_nonneg (by linarith) (by nlinarith)
          have hid : ((|C| - |A|) ^ 2 * (1 + |C|)) * g -
              (|C| - |A|) * (1 + |C|) * ((1 - r) * ((|C| - |A|) * |B| - 4 * |A| * |C|)) =
              ((|C| - |A|) * (1 + |C|) * r - 2 * |A| * |C|) ^ 2 +
                (|A| * (1 + |C|) - |C| * (1 - |C|)) *
                  ((|C| - |A|) * (1 + |C|) - 2 * |A| * |C| + 2 * |A| * (|C| - |A|)) := by
            dsimp [g]; ring
          have hprod : 0 ≤ ((|C| - |A|) ^ 2 * (1 + |C|)) * g := by
            nlinarith [sq_nonneg ((|C| - |A|) * (1 + |C|) * r - 2 * |A| * |C|)]
          exact nonneg_of_mul_nonneg_right hprod (by positivity)
    linarith

private lemma vertex_boundary_sq_eq {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (heq : b * (a - c) = 4 * a * c) :
    (a + c) ^ 2 * (1 + b ^ 2 / (4 * a * c)) = (a + b - c) ^ 2 := by
  field_simp [ha, hc]
  linear_combination (b * (a - c) - 4 * a * c) * heq

private lemma choKimSugawaY_of_mul_neg_case3_ub {A B C : ℝ} (hAC : A * C < 0)
    (hnot1 : ¬(-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)))
    (hnot2 : ¬B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choKimSugawaR A B C := by
  have hA_pos : 0 < |A| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt hAC))
  have hC_ne : C ≠ 0 := right_ne_zero_of_mul (ne_of_lt hAC)
  have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
  have hB_ge_1C : 2 * (1 - |C|) ≤ |B| := by
    by_cases hK : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2
    · exact not_lt.mp (fun hlt ↦ hnot1 ⟨hK, hlt⟩)
    · push Not at hK
      have h4 : (2 * (1 + |C|)) ^ 2 ≤ |B| ^ 2 := by
        rw [sq_abs]
        have : 4 * (1 + |C|) ^ 2 ≤ B ^ 2 := by
          by_contra hlt; exact hnot2 (lt_min (not_le.mp hlt) hK)
        linarith
      by_contra hlt
      push Not at hlt
      have : |B| < 2 * (1 + |C|) := by linarith
      have := (sq_lt_sq₀ (abs_nonneg B) (by positivity)).mpr this
      linarith
  rw [choKimSugawaR_def]
  split_ifs with hR1 hR2
  · have hAB : |A * B| = |A| * |B| := abs_mul A B
    have hCA : |C| < |A| := by
      by_contra hge; push Not at hge
      have h1 : |A| * |B| ≤ |C| * |B| := mul_le_mul_of_nonneg_right hge (abs_nonneg B)
      linarith [mul_pos hA_pos hC_pos]
    have hB_ge : 2 * (1 + |C|) ≤ |B| := by
      by_cases hK : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2
      · have hKB : 4 * |A| * (1 - |C| ^ 2) ≤ |C| * B ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hK (le_of_lt hC_pos)
          rw [mul_threshold_eq hAC] at h1
          linarith
        by_contra hlt
        push Not at hlt
        have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
        have h1 : |C| * (1 + |C|) < |A| * (1 - |C|) := by
          have hmul := mul_lt_mul_of_pos_left hlt (show 0 < |A| - |C| by linarith)
          linarith [show (|A| - |C|) * (2 * (1 + |C|)) =
            2 * (|A| * (1 - |C|) - |C| * (1 + |C|)) + 4 * |A| * |C| - 2 * |C| * (1 + |C|) +
              2 * |C| * (1 + |C|) by ring,
            show (|A| - |C|) * |B| = |A| * |B| - |C| * |B| by ring, hAB, hR1,
            mul_pos hC_pos (show 0 < |C| + 1 by positivity)]
        have hB_sq_lt : B ^ 2 < 4 * (1 + |C|) ^ 2 := by
          rw [← hB2]
          have := (sq_lt_sq₀ (abs_nonneg B) (by positivity)).mpr hlt
          linarith [show (2 * (1 + |C|)) ^ 2 = 4 * (1 + |C|) ^ 2 by ring]
        have h2 := mul_lt_mul_of_pos_left hB_sq_lt hC_pos
        have h3 := mul_lt_mul_of_pos_right h1 (show 0 < 4 * (1 + |C|) by positivity)
        linarith [show |C| * (1 + |C|) * (4 * (1 + |C|)) = |C| * (4 * (1 + |C|) ^ 2) by ring,
          show |A| * (1 - |C|) * (4 * (1 + |C|)) = 4 * |A| * (1 - |C| ^ 2) by ring]
      · push Not at hK
        have h4 : (2 * (1 + |C|)) ^ 2 ≤ |B| ^ 2 := by
          rw [sq_abs]
          have : 4 * (1 + |C|) ^ 2 ≤ B ^ 2 := by
            by_contra hlt; exact hnot2 (lt_min (not_le.mp hlt) hK)
          linarith
        by_contra hlt; push Not at hlt
        have := (sq_lt_sq₀ (abs_nonneg B) (by positivity)).mpr hlt
        linarith
    refine discObj_le_of_real_bound_of_mul_neg hAC ?_ ?_ hz
    · intro r hr0 hr1
      have hr2 : r ^ 2 ≤ 1 := by
        have := mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ 1 + r by linarith)
        linarith [show (1 - r) * (1 + r) = 1 - r ^ 2 by ring]
      have hCr : |C * r ^ 2| ≤ |A| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_of_le_one_right hC_pos.le hr2).trans hCA.le
      have habs : |A + C * r ^ 2| = |A| - |C| * r ^ 2 := by
        rw [abs_add_eq_sub_of_mul_nonpos
          (by linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt hAC) (sq_nonneg r)]) hCr,
          abs_mul, abs_of_nonneg (sq_nonneg r)]
      have h1r : (1 + |C|) * (1 + r) ≤ |B| := by
        have hm := mul_le_mul_of_nonneg_left (show 1 + r ≤ 2 by linarith)
          (show 0 ≤ 1 + |C| by positivity)
        linarith
      have hnonneg : 0 ≤ (1 - r) * (|B| - (1 + |C|) * (1 + r)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [show (|A| + |B| - |C|) - (|A| - |C| * r ^ 2 + |B| * r + 1 - r ^ 2) =
        (1 - r) * (|B| - (1 + |C|) * (1 + r)) by ring]
    · intro _ hv1
      have habs : |A + C| = |A| - |C| := abs_add_eq_sub_of_mul_nonpos (le_of_lt hAC) hCA.le
      rw [habs] at hv1
      have heq : |B| * (|A| - |C|) = 4 * |A| * |C| :=
        le_antisymm hv1 (by linarith [show |B| * (|A| - |C|) = |A| * |B| - |C| * |B| by ring])
      have h4AC : 4 * A * C < 0 := by linarith
      have hrad : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by
        have : B ^ 2 / (4 * A * C) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) (le_of_lt h4AC)
        linarith
      have hsq : ((|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 =
          (|A| + |B| - |C|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad]
        have hAC_abs : 4 * A * C = -(4 * |A| * |C|) := by
          have := abs_of_neg hAC; rw [abs_mul] at this; linarith
        have h1 : 1 - B ^ 2 / (4 * A * C) = 1 + |B| ^ 2 / (4 * |A| * |C|) := by
          rw [hAC_abs, sq_abs B]; ring
        rw [h1]
        exact vertex_boundary_sq_eq hA_pos.ne' hC_pos.ne' heq
      have hrhs_nn : 0 ≤ |A| + |B| - |C| := by linarith [abs_nonneg B]
      exact le_of_eq ((sq_eq_sq₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hrhs_nn).mp hsq)
  · refine discObj_le_of_real_bound_of_mul_neg hAC
      (fun r hr0 hr1 ↦ choKimSugawaY_of_mul_neg_case3_R2_real_le hAC hB_ge_1C hR2 hr0 hr1) ?_ hz
    intro _ hv1
    have hAB : |A * B| = |A| * |B| := abs_mul A B
    have hAC_lt : |A| < |C| := by
      by_contra hge; push Not at hge
      have h1 : |C| * |B| ≤ |A| * |B| := mul_le_mul_of_nonneg_right hge (abs_nonneg B)
      linarith [mul_pos hA_pos hC_pos]
    have habs : |A + C| = |C| - |A| := by
      rw [add_comm, abs_add_eq_sub_of_mul_nonpos (by linarith) hAC_lt.le]
    rw [habs] at hv1
    have heq : |B| * (|C| - |A|) = 4 * |A| * |C| :=
      le_antisymm hv1 (by linarith [show |B| * (|C| - |A|) = |C| * |B| - |A| * |B| by ring])
    have h4AC : 4 * A * C < 0 := by linarith
    have hrad : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by
      have : B ^ 2 / (4 * A * C) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) (le_of_lt h4AC)
      linarith
    have hsq : ((|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 =
        (-|A| + |B| + |C|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad]
      have hAC_abs : 4 * A * C = -(4 * |A| * |C|) := by
        have := abs_of_neg hAC; rw [abs_mul] at this; linarith
      have h1 : 1 - B ^ 2 / (4 * A * C) = 1 + |B| ^ 2 / (4 * |A| * |C|) := by
        rw [hAC_abs, sq_abs B]; ring
      rw [h1, add_comm |A| |C|]
      have hv := vertex_boundary_sq_eq hC_pos.ne' hA_pos.ne'
        (by linarith : |B| * (|C| - |A|) = 4 * |C| * |A|)
      have hmul_comm : 4 * |A| * |C| = 4 * |C| * |A| := by ring
      rw [hmul_comm, hv]
      ring
    have hrhs_nn : 0 ≤ -|A| + |B| + |C| := by linarith [abs_nonneg B]
    exact le_of_eq ((sq_eq_sq₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hrhs_nn).mp hsq)
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hK : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 := by
      by_contra hlt
      push Not at hlt
      have h4 : 4 * (1 + |C|) ^ 2 ≤ B ^ 2 := by
        by_contra h4lt
        exact hnot2 (lt_min (not_le.mp h4lt) hlt)
      have h1 := mul_lt_mul_of_pos_right hlt hC_pos
      rw [mul_threshold_eq hAC] at h1
      have hKB_lt : |C| * B ^ 2 < 4 * |A| * (1 - |C| ^ 2) := by linarith
      have hAB : |A * B| = |A| * |B| := abs_mul A B
      have hB_ge2 : 2 * (1 + |C|) ≤ |B| := by
        by_contra hb; push Not at hb
        have := (sq_lt_sq₀ (abs_nonneg B) (by positivity)).mpr hb
        linarith [sq_abs B, show (2 * (1 + |C|)) ^ 2 = 4 * (1 + |C|) ^ 2 by ring]
      have hCA_lt : |C| * (1 + |C|) < |A| * (1 - |C|) := by
        have hstep : |C| * (4 * (1 + |C|) ^ 2) < 4 * |A| * (1 - |C| ^ 2) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 hC_pos.le) hKB_lt
        by_contra hge; push Not at hge
        have hm := mul_le_mul_of_nonneg_right hge (show 0 ≤ 4 * (1 + |C|) by positivity)
        linarith [show |C| * (4 * (1 + |C|) ^ 2) = |C| * (1 + |C|) * (4 * (1 + |C|)) by ring,
          show 4 * |A| * (1 - |C| ^ 2) = |A| * (1 - |C|) * (4 * (1 + |C|)) by ring]
      have hCA : |C| < |A| := by linarith [mul_pos hC_pos hC_pos, mul_pos hA_pos hC_pos]
      have hm := mul_le_mul_of_nonneg_left hB_ge2 (show 0 ≤ |A| - |C| by linarith)
      exact hR1 (by linarith [show (|A| - |C|) * |B| = |A| * |B| - |C| * |B| by ring,
        show (|A| - |C|) * (2 * (1 + |C|)) =
          2 * (|A| * (1 - |C|) - |C| * (1 + |C|)) + 4 * |A| * |C| by ring])
    have hint := norm_quad_le_interior (B := B) hAC z
    have h4AC : 4 * A * C < 0 := by linarith
    have hrad : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by
      have : B ^ 2 / (4 * A * C) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) (le_of_lt h4AC)
      linarith
    have hC_alpha_sq : 1 ^ 2 ≤ (|C| * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 := by
      rw [one_pow, mul_pow, Real.sq_sqrt hrad]
      have h1 : (-4 * A * C) * (C⁻¹ ^ 2 - 1) / (-4 * A * C) ≤ B ^ 2 / (-4 * A * C) :=
        div_le_div_of_nonneg_right hK (by linarith)
      have h2 : (-4 * A * C) * (C⁻¹ ^ 2 - 1) / (-4 * A * C) = C⁻¹ ^ 2 - 1 :=
        mul_div_cancel_left₀ (C⁻¹ ^ 2 - 1) (by linarith : -4 * A * C ≠ 0)
      have h3 : B ^ 2 / (-4 * A * C) = -(B ^ 2 / (4 * A * C)) := by ring
      have h4 : |C| ^ 2 * C⁻¹ ^ 2 = 1 := by
        rw [sq_abs]
        field_simp [hC_ne]
      have h5 : C⁻¹ ^ 2 ≤ 1 - B ^ 2 / (4 * A * C) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg |C|)
      linarith
    have hC_alpha : 1 ≤ |C| * Real.sqrt (1 - B ^ 2 / (4 * A * C)) :=
      (sq_le_sq₀ zero_le_one (mul_nonneg hC_pos.le (Real.sqrt_nonneg _))).mp hC_alpha_sq
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by
      have h0 := norm_nonneg z
      have := mul_nonneg (show 0 ≤ 1 - ‖z‖ by linarith) (show 0 ≤ 1 + ‖z‖ by linarith)
      linarith [show (1 - ‖z‖) * (1 + ‖z‖) = 1 - ‖z‖ ^ 2 by ring]
    have hnonneg : 0 ≤ (|C| * Real.sqrt (1 - B ^ 2 / (4 * A * C)) - 1) * (1 - ‖z‖ ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) -
        ((|A| + |C| * ‖z‖ ^ 2) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) + 1 - ‖z‖ ^ 2) =
        (|C| * Real.sqrt (1 - B ^ 2 / (4 * A * C)) - 1) * (1 - ‖z‖ ^ 2) by ring]

private lemma choKimSugawaY_of_mul_neg_case3 {A B C : ℝ} (hAC : A * C < 0)
    (hnot1 : ¬(-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)))
    (hnot2 : ¬B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))) :
    choKimSugawaY A B C = choKimSugawaR A B C := by
  have hA_pos : 0 < |A| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt hAC))
  have hC_pos : 0 < |C| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt hAC))
  apply choKimSugawaY_eq_of_bounds
  · intro z hz
    exact choKimSugawaY_of_mul_neg_case3_ub hAC hnot1 hnot2 hz
  · rw [choKimSugawaR_def]
    split_ifs with hR1 hR2
    · obtain ⟨z, hz, hnorm_z, hnorm_val⟩ :=
        exists_disc_point_real_aligned A B C 1 zero_le_one le_rfl
      refine ⟨z, hz, ?_⟩
      have hAB : |A * B| = |A| * |B| := abs_mul A B
      have hCA : |C| ≤ |A| := by
        by_contra hlt; push Not at hlt
        have h1 : |A| * |B| ≤ |C| * |B| := mul_le_mul_of_nonneg_right hlt.le (abs_nonneg B)
        linarith [mul_pos hA_pos hC_pos]
      rw [hnorm_val, hnorm_z, one_pow, mul_one, mul_one,
        abs_add_eq_sub_of_mul_nonpos (le_of_lt hAC) hCA]
      linarith
    · obtain ⟨z, hz, hnorm_z, hnorm_val⟩ :=
        exists_disc_point_real_aligned A B C 1 zero_le_one le_rfl
      refine ⟨z, hz, ?_⟩
      have hAB : |A * B| = |A| * |B| := abs_mul A B
      have hAC_le : |A| ≤ |C| := by
        by_contra hlt; push Not at hlt
        have h1 : |C| * |B| ≤ |A| * |B| := mul_le_mul_of_nonneg_right hlt.le (abs_nonneg B)
        linarith [mul_pos hA_pos hC_pos]
      rw [hnorm_val, hnorm_z, one_pow, mul_one, mul_one, add_comm A C,
        abs_add_eq_sub_of_mul_nonpos (by linarith) hAC_le]
      linarith
    · push Not at hR1 hR2
      have hAB : |A * B| = |A| * |B| := abs_mul A B
      have hvert : |B| * |A + C| ≤ 4 * |A| * |C| := by
        by_cases hCA : |C| ≤ |A|
        · rw [abs_add_eq_sub_of_mul_nonpos (le_of_lt hAC) hCA]
          linarith [show |B| * (|A| - |C|) = |A| * |B| - |C| * |B| by ring,
            show |C| * (|B| + 4 * |A|) = |C| * |B| + 4 * |A| * |C| by ring]
        · push Not at hCA
          rw [add_comm A C, abs_add_eq_sub_of_mul_nonpos (by linarith) hCA.le]
          linarith [show |B| * (|C| - |A|) = |C| * |B| - |A| * |B| by ring,
            show |C| * (|B| - 4 * |A|) = |C| * |B| - 4 * |A| * |C| by ring]
      obtain ⟨z, hz, hval⟩ := exists_disc_point_interior hAC hvert
      exact ⟨z, hz, le_of_eq hval.symm⟩

/-- Cho–Kim–Sugawa closed-form formula for the supremum of
`‖A + B * z + C * z ^ 2‖ + 1 - ‖z‖ ^ 2` on `Metric.closedBall (0 : ℂ) 1` when `A * C < 0`. -/
theorem choKimSugawaY_of_mul_neg {A B C : ℝ} (hAC : A * C < 0) :
    choKimSugawaY A B C =
      if -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
        1 - |A| + B ^ 2 / (4 * (1 - |C|))
      else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)) then
        1 + |A| + B ^ 2 / (4 * (1 + |C|))
      else
        choKimSugawaR A B C := by
  split_ifs with h1 h2
  · exact choKimSugawaY_of_mul_neg_case1 hAC h1.1 h1.2
  · exact choKimSugawaY_of_mul_neg_case2 hAC h2
  · exact choKimSugawaY_of_mul_neg_case3 hAC h1 h2

end Papers.arxiv_2412_09127

end
