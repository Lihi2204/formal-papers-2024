module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.AiryWKB
public import Papers.arxiv_2404_08415.DyckRecurrence

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Airy-Root Bounds and Section 3.4 Errata Witnesses (`arXiv:2404.08415`)

Certified enclosure `-12 / 5 < airyLargestRoot < -7 / 4` via the Maclaurin series of `Real.airyAi`
and Gamma convexity/reflection bounds, together with Lean counterexamples documenting two minor
boundary/definition slips in Section 3.4 of `arXiv:2404.08415v1`:

1. `prod_tildeS_two_neg` (`main.tex:759, 765`): for $k = 2$, $\tilde{s}_{2, 1} < 0$ while
   $\tilde{s}_{2, i} > 0$ for all $i \ge 2$, so starting the lower product at $i = 1$ yields a
   negative product $\prod_{i = 1}^{2 n} \tilde{s}_{2, i} < 0$ for every $n \ge 1$ (instead of
   starting at $i = \tilde{i}_0$ as in `dyckRecurrenceD_ge_mul_max_tildeX`).
2. `literalPointwiseTruncD_not_rec_at_cutoff`, `literalPointwiseTruncD_two_not_rec`
   (`main.tex:775--780`): the literal pointwise cutoff formula `\eqref{eq:defddh}` vanishes
   identically on row $I$ while remaining positive at $(I + 1, j)$ (for instance at $I = k - 1$,
   $(k, 0)$, or for $k = 2$ at every $I \ge 1$), so it does not satisfy the step recurrence
   unlike the pathwise checkpoint definition `dyckTruncD`.

## Main declarations

- `airyLargestRoot_lt_neg_seven_fourths`, `neg_twelve_fifths_lt_airyLargestRoot`: certified
  enclosure `-12 / 5 < airyLargestRoot < -7 / 4`.
- `tildeS_two_one_neg`, `tildeS_two_pos_of_two_le`, `prod_tildeS_two_neg`: sign analysis of
  `tildeS 2 i` and its product from `i = 1`.
- `literalPointwiseTruncD`, `literalPointwiseTruncD_not_rec_at_cutoff`,
  `literalPointwiseTruncD_two_not_rec`: literal `\eqref{eq:defddh}` pointwise cutoff and
  counterexamples.
-/

public section

open Filter
open scoped Nat Topology

namespace Papers.arxiv_2404_08415

/-! ### 1. Maclaurin Series Enclosure `-12 / 5 < airyLargestRoot < -7 / 4` -/

private noncomputable def airyNegSeriesC (y : ℝ) (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (-2 / 3 : ℝ) * ((y ^ 3 / 9) ^ n / (n ! * Real.Gamma (2 / 3 + n)))

private noncomputable def airyNegSeriesD (y : ℝ) (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (-4 / 3 : ℝ) * y * ((y ^ 3 / 9) ^ n / (n ! * Real.Gamma (4 / 3 + n)))

private lemma airyNegSeriesC_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ airyNegSeriesC y n := by
  dsimp [airyNegSeriesC]
  have hG : 0 < Real.Gamma (2 / 3 + n) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma airyNegSeriesD_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ airyNegSeriesD y n := by
  dsimp [airyNegSeriesD]
  have hG : 0 < Real.Gamma (4 / 3 + n) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma airyNegSeriesC_succ (y : ℝ) (n : ℕ) :
    airyNegSeriesC y (n + 1) =
      (y ^ 3 / 9 / (((n : ℝ) + 1) * (2 / 3 + n))) * airyNegSeriesC y n := by
  dsimp [airyNegSeriesC]
  have hG_ne : Real.Gamma (2 / 3 + n) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_add : Real.Gamma (2 / 3 + ((n + 1 : ℕ) : ℝ)) =
      (2 / 3 + (n : ℝ)) * Real.Gamma (2 / 3 + (n : ℝ)) := by
    rw [show 2 / 3 + ((n + 1 : ℕ) : ℝ) = (2 / 3 + (n : ℝ)) + 1 by push_cast; ring]
    exact Real.Gamma_add_one (by positivity)
  rw [hG_add, Nat.factorial_succ, pow_succ']
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h23 : (2 / 3 + (n : ℝ)) ≠ 0 := by positivity
  field_simp [hG_ne, hn1, h23]

private lemma airyNegSeriesD_succ (y : ℝ) (n : ℕ) :
    airyNegSeriesD y (n + 1) =
      (y ^ 3 / 9 / (((n : ℝ) + 1) * (4 / 3 + n))) * airyNegSeriesD y n := by
  dsimp [airyNegSeriesD]
  have hG_ne : Real.Gamma (4 / 3 + n) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_add : Real.Gamma (4 / 3 + ((n + 1 : ℕ) : ℝ)) =
      (4 / 3 + (n : ℝ)) * Real.Gamma (4 / 3 + (n : ℝ)) := by
    rw [show 4 / 3 + ((n + 1 : ℕ) : ℝ) = (4 / 3 + (n : ℝ)) + 1 by push_cast; ring]
    exact Real.Gamma_add_one (by positivity)
  rw [hG_add, Nat.factorial_succ, pow_succ']
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h43 : (4 / 3 + (n : ℝ)) ≠ 0 := by positivity
  field_simp [hG_ne, hn1, h43]

private lemma hasSum_airyAi_neg (y : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (airyNegSeriesC y n + airyNegSeriesD y n))
      (Real.airyAi (-y)) := by
  refine (Real.hasSum_airyAi_gamma (-y)).congr_fun fun n ↦ ?_
  dsimp [airyNegSeriesC, airyNegSeriesD]
  rw [show (-y) ^ 3 / 9 = (-1 : ℝ) * (y ^ 3 / 9) by ring, mul_pow]
  ring

private lemma airyAi_pos_on_Icc_neg_seven_fourths :
    ∀ x ∈ Set.Icc (-7 / 4 : ℝ) 0,
      (41 / 384 : ℝ) * ((3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3)) ≤ Real.airyAi x := by
  intro x hx
  set y : ℝ := -x
  have hy_nn : 0 ≤ y := by linarith only [hx.2]
  have hy_le : y ≤ 7 / 4 := by linarith only [hx.1]
  have hr_le : y ^ 3 / 9 ≤ 343 / 576 := by
    have hp : y ^ 3 ≤ (7 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hy_nn hy_le 3
    linarith only [hp]
  have hC_anti : ∀ n : ℕ, airyNegSeriesC y (n + 1) ≤ airyNegSeriesC y n := fun n ↦ by
    rw [airyNegSeriesC_succ]
    have hden : (2 / 3 : ℝ) ≤ ((n : ℝ) + 1) * (2 / 3 + n) := by
      nlinarith only [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have hrat : y ^ 3 / 9 / (((n : ℝ) + 1) * (2 / 3 + n)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [hr_le, hden]
    calc (y ^ 3 / 9 / (((n : ℝ) + 1) * (2 / 3 + n))) * airyNegSeriesC y n
        ≤ 1 * airyNegSeriesC y n :=
          mul_le_mul_of_nonneg_right hrat (airyNegSeriesC_nonneg hy_nn n)
      _ = airyNegSeriesC y n := one_mul _
  have hD_anti : ∀ n : ℕ, airyNegSeriesD y (n + 1) ≤ airyNegSeriesD y n := fun n ↦ by
    rw [airyNegSeriesD_succ]
    have hden : (4 / 3 : ℝ) ≤ ((n : ℝ) + 1) * (4 / 3 + n) := by
      nlinarith only [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have hrat : y ^ 3 / 9 / (((n : ℝ) + 1) * (4 / 3 + n)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [hr_le, hden]
    calc (y ^ 3 / 9 / (((n : ℝ) + 1) * (4 / 3 + n))) * airyNegSeriesD y n
        ≤ 1 * airyNegSeriesD y n :=
          mul_le_mul_of_nonneg_right hrat (airyNegSeriesD_nonneg hy_nn n)
      _ = airyNegSeriesD y n := one_mul _
  have hC1_le : airyNegSeriesC y 1 ≤ (343 / 384 : ℝ) * airyNegSeriesC y 0 := by
    rw [airyNegSeriesC_succ]
    simp only [Nat.cast_zero, zero_add, one_mul, add_zero]
    have hrat : y ^ 3 / 9 / (2 / 3 : ℝ) ≤ 343 / 384 := by linarith only [hr_le]
    exact mul_le_mul_of_nonneg_right hrat (airyNegSeriesC_nonneg hy_nn 0)
  let t : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (airyNegSeriesC y n + airyNegSeriesD y n)
  have hpartial : ∀ M : ℕ, (41 / 384 : ℝ) * airyNegSeriesC y 0 ≤
      ∑ n ∈ Finset.range (2 * (M + 1)), t n := fun M ↦ by
    induction M with
    | zero =>
      simp only [mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp [t]
      have h0 : (-1 : ℝ) ^ 0 = 1 := by norm_num
      have h1 : (-1 : ℝ) ^ 1 = -1 := by norm_num
      rw [h0, h1]
      linarith only [hC1_le, hD_anti 0]
    | succ M ih =>
      have heq : 2 * (M + 1 + 1) = 2 * (M + 1) + 1 + 1 := by omega
      rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      have hpair : 0 ≤ t (2 * (M + 1)) + t (2 * (M + 1) + 1) := by
        dsimp [t]
        have heven : (-1 : ℝ) ^ (2 * (M + 1)) = 1 := by
          rw [pow_mul]; norm_num
        have hodd : (-1 : ℝ) ^ (2 * (M + 1) + 1) = -1 := by
          rw [pow_succ, heven]; norm_num
        rw [heven, hodd]
        linarith only [hC_anti (2 * (M + 1)), hD_anti (2 * (M + 1))]
      linarith only [ih, hpair]
  have htend : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (2 * (M + 1)), t n) atTop
      (𝓝 (Real.airyAi (-y))) :=
    (hasSum_airyAi_neg y).tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun M ↦ by omega : ∀ M, M ≤ 2 * (M + 1)) tendsto_id)
  have hlim : (41 / 384 : ℝ) * airyNegSeriesC y 0 ≤ Real.airyAi (-y) :=
    ge_of_tendsto htend (Eventually.of_forall hpartial)
  have hc0_eq : airyNegSeriesC y 0 = (3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3) := by
    simp [airyNegSeriesC, div_eq_mul_inv]
  rw [show -y = x by dsimp [y]; ring, hc0_eq] at hlim
  exact hlim

/-- Upper bound on the largest real Airy zero: $a_1 < -7 / 4$. -/
theorem airyLargestRoot_lt_neg_seven_fourths : airyLargestRoot < -7 / 4 := by
  by_contra! hle
  rcases le_or_gt airyLargestRoot 0 with hle0 | hgt0
  · have hpos_base : 0 < (41 / 384 : ℝ) * ((3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3)) := by
      have hG : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    have hAi := airyAi_pos_on_Icc_neg_seven_fourths airyLargestRoot ⟨hle, hle0⟩
    rw [airyAi_airyLargestRoot] at hAi
    linarith only [hpos_base, hAi]
  · have hAi := Real.airyAi_pos_of_nonneg hgt0.le
    rw [airyAi_airyLargestRoot] at hAi
    linarith only [hAi]

private def ratSeriesC : ℕ → ℚ
  | 0 => 1
  | n + 1 => ratSeriesC n * (192 / 125) / (((n : ℚ) + 1) * (2 / 3 + n))

private def ratSeriesD : ℕ → ℚ
  | 0 => 1
  | n + 1 => ratSeriesD n * (192 / 125) / (((n : ℚ) + 1) * (4 / 3 + n))

private lemma airyNegSeriesC_twelve_fifths (n : ℕ) :
    airyNegSeriesC (12 / 5) n =
      ((3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3)) * (ratSeriesC n : ℝ) := by
  induction n with
  | zero =>
    simp [airyNegSeriesC, ratSeriesC, div_eq_mul_inv, mul_comm]
  | succ n ih =>
    rw [airyNegSeriesC_succ, ih]
    have hr : ((12 / 5 : ℝ) ^ 3 / 9 : ℝ) = ((192 / 125 : ℚ) : ℝ) := by norm_num
    rw [hr, ratSeriesC]
    push_cast
    ring

private lemma airyNegSeriesD_twelve_fifths (n : ℕ) :
    airyNegSeriesD (12 / 5) n =
      ((3 : ℝ) ^ (-4 / 3 : ℝ) * (12 / 5) / Real.Gamma (4 / 3)) * (ratSeriesD n : ℝ) := by
  induction n with
  | zero =>
    simp [airyNegSeriesD, ratSeriesD, div_eq_mul_inv]
  | succ n ih =>
    rw [airyNegSeriesD_succ, ih]
    have hr : ((12 / 5 : ℝ) ^ 3 / 9 : ℝ) = ((192 / 125 : ℚ) : ℝ) := by norm_num
    rw [hr, ratSeriesD]
    push_cast
    ring

private lemma gamma_two_thirds_lt : Real.Gamma (2 / 3) < 139 / 100 := by
  have hconv := Real.convexOn_Gamma
  have hpt := hconv.2 (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have harg : (2 / 3 : ℝ) • (3 / 2 : ℝ) + (1 / 3 : ℝ) • (2 : ℝ) = 5 / 3 := by norm_num
  rw [harg, smul_eq_mul, smul_eq_mul] at hpt
  have hG53 : Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
    rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num]
    exact Real.Gamma_add_one (by norm_num)
  have hG32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one]
  have hsqrt_pi : Real.sqrt Real.pi < 89 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith only [Real.pi_lt_d2]
  rw [hG53, hG32, hG2] at hpt
  linarith only [hpt, hsqrt_pi]

private lemma airyNegSeriesD_div_C_lt :
    let A : ℝ := (3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3)
    let D₀ : ℝ := (3 : ℝ) ^ (-4 / 3 : ℝ) * (12 / 5) / Real.Gamma (4 / 3)
    D₀ < (185 / 100 : ℝ) * A := by
  intro A D₀
  have hG23_pos : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG43_eq : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num]
    exact Real.Gamma_add_one (by norm_num)
  have hrefl : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    have hr := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three] at hr
    rw [hr]
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hsq3]
  have hG13_pos : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG13_eq : Real.Gamma (1 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (2 / 3)) := by
    calc Real.Gamma (1 / 3) = Real.Gamma (1 / 3) * Real.Gamma (2 / 3) / Real.Gamma (2 / 3) := by
          field_simp [hG23_pos.ne']
      _ = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (2 / 3)) := by rw [hrefl, div_div]
  have hrpow3 : (3 : ℝ) ^ (1 - 2 / 3 + 1 / 2 : ℝ) = (3 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) *
      Real.sqrt 3 := by
    have hpos : (0 : ℝ) < 3 := by norm_num
    rw [show (1 - 2 / 3 + 1 / 2 : ℝ) = (1 + (-2 / 3 : ℝ)) + 1 / 2 by norm_num,
      Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
  have h56 : (3 : ℝ) ^ (5 / 6 : ℝ) < 5 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hD₀_eq : D₀ = ((6 / 5 : ℝ) * (3 : ℝ) ^ (5 / 6 : ℝ) *
      Real.Gamma (2 / 3) ^ 2 / Real.pi) * A := by
    dsimp [A, D₀]
    rw [hG43_eq, hG13_eq]
    have h3_neg43 : (3 : ℝ) ^ (-4 / 3 : ℝ) = (3 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have h3_56 : (3 : ℝ) ^ (5 / 6 : ℝ) =
        (3 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) * Real.sqrt 3 := by
      rw [show (5 / 6 : ℝ) = 1 - 2 / 3 + 1 / 2 by norm_num]; exact hrpow3
    have h3m_ne : (3 : ℝ) ^ (-2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
    rw [h3_neg43, h3_56]
    field_simp [hG23_pos.ne', Real.pi_ne_zero, h3m_ne, hsq3_ne]
    ring
  have hA_pos : 0 < A := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hG23_pos
  have hG23_lt : Real.Gamma (2 / 3) < 139 / 100 := gamma_two_thirds_lt
  have hsq_lt : Real.Gamma (2 / 3) ^ 2 < (139 / 100 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hG23_lt hG23_pos.le (by norm_num)
  have hnum_lt : (6 / 5 : ℝ) * (3 : ℝ) ^ (5 / 6 : ℝ) * Real.Gamma (2 / 3) ^ 2 <
      (6 / 5 : ℝ) * (5 / 2 : ℝ) * (139 / 100 : ℝ) ^ 2 := by
    have h1 : (6 / 5 : ℝ) * (3 : ℝ) ^ (5 / 6 : ℝ) < (6 / 5 : ℝ) * (5 / 2 : ℝ) := by
      linarith only [h56]
    have h2 : (0 : ℝ) ≤ (6 / 5 : ℝ) * (3 : ℝ) ^ (5 / 6 : ℝ) := by positivity
    exact mul_lt_mul' h1.le hsq_lt (sq_nonneg _) (by positivity)
  have hfrac_lt : (6 / 5 : ℝ) * (3 : ℝ) ^ (5 / 6 : ℝ) * Real.Gamma (2 / 3) ^ 2 / Real.pi <
      185 / 100 := by
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
    rw [div_lt_iff₀ (by linarith only [hpi])]
    nlinarith only [hnum_lt, hpi]
  rw [hD₀_eq]
  exact mul_lt_mul_of_pos_right hfrac_lt hA_pos

/-- Lower bound on the largest real Airy zero: $-12 / 5 < a_1$. -/
theorem neg_twelve_fifths_lt_airyLargestRoot : -12 / 5 < airyLargestRoot := by
  have hy_nn : (0 : ℝ) ≤ 12 / 5 := by norm_num
  have hr_eq : ((12 / 5 : ℝ) ^ 3 / 9 : ℝ) = 192 / 125 := by norm_num
  have hC_anti5 : ∀ n ≥ 5, airyNegSeriesC (12 / 5) (n + 1) ≤ airyNegSeriesC (12 / 5) n :=
    fun n hn ↦ by
      rw [airyNegSeriesC_succ, hr_eq]
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : (34 : ℝ) ≤ ((n : ℝ) + 1) * (2 / 3 + n) := by nlinarith only [hn5]
      have hrat : (192 / 125 : ℝ) / (((n : ℝ) + 1) * (2 / 3 + n)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hden]
      calc (192 / 125 : ℝ) / (((n : ℝ) + 1) * (2 / 3 + n)) * airyNegSeriesC (12 / 5) n
          ≤ 1 * airyNegSeriesC (12 / 5) n :=
            mul_le_mul_of_nonneg_right hrat (airyNegSeriesC_nonneg hy_nn n)
        _ = airyNegSeriesC (12 / 5) n := one_mul _
  have hD_anti5 : ∀ n ≥ 5, airyNegSeriesD (12 / 5) (n + 1) ≤ airyNegSeriesD (12 / 5) n :=
    fun n hn ↦ by
      rw [airyNegSeriesD_succ, hr_eq]
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : (38 : ℝ) ≤ ((n : ℝ) + 1) * (4 / 3 + n) := by nlinarith only [hn5]
      have hrat : (192 / 125 : ℝ) / (((n : ℝ) + 1) * (4 / 3 + n)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hden]
      calc (192 / 125 : ℝ) / (((n : ℝ) + 1) * (4 / 3 + n)) * airyNegSeriesD (12 / 5) n
          ≤ 1 * airyNegSeriesD (12 / 5) n :=
            mul_le_mul_of_nonneg_right hrat (airyNegSeriesD_nonneg hy_nn n)
        _ = airyNegSeriesD (12 / 5) n := one_mul _
  let t : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * (airyNegSeriesC (12 / 5) n + airyNegSeriesD (12 / 5) n)
  have hpartial : ∀ M : ℕ, ∑ n ∈ Finset.range (5 + 2 * M), t n ≤
      ∑ n ∈ Finset.range 5, t n := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      have heq : 5 + 2 * (M + 1) = (5 + 2 * M) + 1 + 1 := by omega
      rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      have hpair : t (5 + 2 * M) + t (5 + 2 * M + 1) ≤ 0 := by
        dsimp [t]
        have hodd : (-1 : ℝ) ^ (5 + 2 * M) = -1 := by
          rw [pow_add, pow_mul]; norm_num
        have heven : (-1 : ℝ) ^ (5 + 2 * M + 1) = 1 := by
          rw [pow_succ, hodd]; norm_num
        rw [hodd, heven]
        linarith only [hC_anti5 (5 + 2 * M) (by omega), hD_anti5 (5 + 2 * M) (by omega)]
      linarith only [ih, hpair]
  have htend : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (5 + 2 * M), t n) atTop
      (𝓝 (Real.airyAi (-12 / 5))) := by
    rw [show (-12 / 5 : ℝ) = -(12 / 5 : ℝ) by norm_num]
    exact (hasSum_airyAi_neg (12 / 5)).tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun M ↦ by omega : ∀ M, M ≤ 5 + 2 * M) tendsto_id)
  have hAi_le : Real.airyAi (-12 / 5) ≤ ∑ n ∈ Finset.range 5, t n :=
    le_of_tendsto htend (Eventually.of_forall hpartial)
  let A : ℝ := (3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3)
  let D₀ : ℝ := (3 : ℝ) ^ (-4 / 3 : ℝ) * (12 / 5) / Real.Gamma (4 / 3)
  have hsum5_eq : ∑ n ∈ Finset.range 5, t n =
      A * ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesC n : ℚ) : ℝ) +
      D₀ * ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesD n : ℚ) : ℝ) := by
    have hsplit : ∑ n ∈ Finset.range 5, t n =
        (∑ n ∈ Finset.range 5, (-1 : ℝ) ^ n * airyNegSeriesC (12 / 5) n) +
        (∑ n ∈ Finset.range 5, (-1 : ℝ) ^ n * airyNegSeriesD (12 / 5) n) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp [t]; ring
    rw [hsplit]
    have hSC : ∑ n ∈ Finset.range 5, (-1 : ℝ) ^ n * airyNegSeriesC (12 / 5) n =
        A * ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesC n : ℚ) : ℝ) := by
      rw [Rat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [airyNegSeriesC_twelve_fifths, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
        ring
    have hSD : ∑ n ∈ Finset.range 5, (-1 : ℝ) ^ n * airyNegSeriesD (12 / 5) n =
        D₀ * ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesD n : ℚ) : ℝ) := by
      rw [Rat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [airyNegSeriesD_twelve_fifths, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
        ring
    rw [hSC, hSD]
  have hSc_q : ∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesC n < -424 / 1000 := by
    norm_num [Finset.sum_range_succ, ratSeriesC]
  have hSd_pos : (0 : ℚ) < ∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesD n := by
    norm_num [Finset.sum_range_succ, ratSeriesD]
  have hSd_q : ∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesD n < 175 / 1000 := by
    norm_num [Finset.sum_range_succ, ratSeriesD]
  have hG23_pos : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hA_pos : 0 < A := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hG23_pos
  have hD_lt : D₀ < (185 / 100 : ℝ) * A := airyNegSeriesD_div_C_lt
  have hSc_r : ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesC n : ℚ) : ℝ) < -424 / 1000 := by
    exact_mod_cast hSc_q
  have hSd_pos_r : (0 : ℝ) < ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesD n : ℚ) : ℝ) := by
    exact_mod_cast hSd_pos
  have hSd_r : ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesD n : ℚ) : ℝ) < 175 / 1000 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hSd_q
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
    exact h
  have hAi_neg : Real.airyAi (-12 / 5) < 0 := by
    have h1 : A * ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesC n : ℚ) : ℝ) <
        A * (-424 / 1000 : ℝ) := mul_lt_mul_of_pos_left hSc_r hA_pos
    have h2 : D₀ * ((∑ n ∈ Finset.range 5, (-1 : ℚ) ^ n * ratSeriesD n : ℚ) : ℝ) <
        ((185 / 100 : ℝ) * A) * (175 / 1000 : ℝ) :=
      mul_lt_mul'' hD_lt hSd_r (by positivity) hSd_pos_r.le
    rw [hsum5_eq] at hAi_le
    linarith only [hAi_le, h1, h2, hA_pos]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (by norm_num : (-12 / 5 : ℝ) ≤ 0)
    Real.continuous_airyAi.continuousOn ⟨hAi_neg.le, (Real.airyAi_pos_of_nonneg le_rfl).le⟩
  have hne : z ≠ -12 / 5 := by
    intro hzeq; subst hzeq; linarith only [hAi_neg, hz0]
  have hz_gt : -12 / 5 < z := lt_of_le_of_ne hz.1 hne.symm
  exact hz_gt.trans_le (le_airyLargestRoot_of_airyAi_eq_zero hz0)

/-! ### 2. Binary Product Sign Erratum Witness (`main.tex:759, 765`) -/

/-- At $k = 2$ and $i = 1$, $\tilde{s}_{2, 1} < 0$. -/
theorem tildeS_two_one_neg : tildeS 2 1 < 0 := by
  rw [tildeS_def, airyScaleB_two]
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.one_rpow, mul_one, one_div]
  have ha1 : airyLargestRoot < -7 / 4 := airyLargestRoot_lt_neg_seven_fourths
  have h2_lt : (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) < 7 / 4 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hmul : (4 / 3 : ℝ) < -airyLargestRoot * ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
    rw [lt_mul_inv_iff₀ h2_pos]
    linarith only [ha1, h2_lt]
  have hneg : 1 + airyLargestRoot / (2 : ℝ) ^ (1 / 3 : ℝ) + (7 * 2 - 6) / 6 - 1⁻¹ < 0 := by
    rw [div_eq_mul_inv]
    linarith only [hmul]
  linarith only [hneg]

/-- At $k = 2$, $\tilde{s}_{2, i} > 0$ for every $i \ge 2$. -/
theorem tildeS_two_pos_of_two_le {i : ℕ} (hi : 2 ≤ i) : 0 < tildeS 2 i := by
  rw [tildeS_def, airyScaleB_two]
  have ha1 : -12 / 5 < airyLargestRoot := neg_twelve_fifths_lt_airyLargestRoot
  rcases eq_or_lt_of_le hi with rfl | hi3
  · simp only [Nat.cast_ofNat]
    have hB_eq : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have h76 : (2 : ℝ) ^ (-(7 / 6 : ℝ)) < 9 / 20 := by
      refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have heq : (2 : ℝ) ^ (-(7 / 6 : ℝ) * (6 : ℕ)) = (2 : ℝ) ^ (-7 : ℝ) := by
        congr 1; norm_num
      rw [heq, show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    have h76' : (1 : ℝ) / (2 : ℝ) ^ (7 / 6 : ℝ) < 9 / 20 := by
      rw [one_div, ← Real.rpow_neg (by norm_num)]
      exact h76
    rw [hB_eq]
    have hmain : (0 : ℝ) < 1 + airyLargestRoot / 2 + (7 * 2 - 6) / (6 * 2) -
        1 / (2 : ℝ) ^ (7 / 6 : ℝ) := by
      linarith only [ha1, h76']
    linarith only [hmain]
  · have hi3' : 3 ≤ i := hi3
    have hi_r : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi3'
    have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith only [hi_r]
    have hden3 : (12 / 5 : ℝ) ^ 3 < 2 * (i : ℝ) ^ 2 := by
      have hi_sq : (9 : ℝ) ≤ (i : ℝ) ^ 2 := by nlinarith only [hi_r]
      linarith only [hi_sq]
    have hden_lt : (12 / 5 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) * (i : ℝ) ^ (2 / 3 : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((i : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul hi_pos.le]
      norm_num
      linarith only [hden3]
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) * (i : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have h1 : 0 < 1 + airyLargestRoot / ((2 : ℝ) ^ (1 / 3 : ℝ) * (i : ℝ) ^ (2 / 3 : ℝ)) := by
      have hdiv : -(12 / 5 : ℝ) / ((2 : ℝ) ^ (1 / 3 : ℝ) * (i : ℝ) ^ (2 / 3 : ℝ)) > -1 := by
        rw [gt_iff_lt, neg_div, neg_lt_neg_iff, div_lt_one hden_pos]
        exact hden_lt
      have ha1' : -(12 / 5 : ℝ) < airyLargestRoot := by linarith only [ha1]
      have hdiv2 : -(12 / 5 : ℝ) / ((2 : ℝ) ^ (1 / 3 : ℝ) * (i : ℝ) ^ (2 / 3 : ℝ)) <
          airyLargestRoot / ((2 : ℝ) ^ (1 / 3 : ℝ) * (i : ℝ) ^ (2 / 3 : ℝ)) :=
        div_lt_div_of_pos_right ha1' hden_pos
      linarith only [hdiv, hdiv2]
    have h2 : 0 < (7 * (2 : ℝ) - 6) / (6 * (i : ℝ)) - 1 / (i : ℝ) ^ (7 / 6 : ℝ) := by
      have hir1 : (1 : ℝ) < (i : ℝ) ^ (1 / 6 : ℝ) :=
        Real.one_lt_rpow (by linarith only [hi_r]) (by norm_num)
      have h76_eq : (i : ℝ) ^ (7 / 6 : ℝ) = (i : ℝ) * (i : ℝ) ^ (1 / 6 : ℝ) := by
        conv_lhs =>
          rw [show (7 / 6 : ℝ) = 1 + 1 / 6 by norm_num, Real.rpow_add hi_pos, Real.rpow_one]
      rw [h76_eq]
      have hinv : 1 / ((i : ℝ) * (i : ℝ) ^ (1 / 6 : ℝ)) < 1 / (i : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hi_pos]
        nlinarith only [hir1, hi_pos]
      have h43 : (1 / (i : ℝ) : ℝ) < (7 * (2 : ℝ) - 6) / (6 * (i : ℝ)) := by
        have hpos : 0 < 1 / (i : ℝ) := one_div_pos.mpr hi_pos
        linarith only [hpos, show (7 * (2 : ℝ) - 6) / (6 * (i : ℝ)) = 4 / 3 * (1 / (i : ℝ)) by ring]
      linarith only [hinv, h43]
    have hsum : 0 < 1 + airyLargestRoot / ((2 : ℝ) ^ (1 / 3 : ℝ) * (i : ℝ) ^ (2 / 3 : ℝ)) +
        (7 * (2 : ℝ) - 6) / (6 * (i : ℝ)) - 1 / (i : ℝ) ^ (7 / 6 : ℝ) := by
      linarith only [h1, h2]
    linarith only [hsum]

/-- **Erratum witness (`main.tex:759, 765`)**: starting the binary lower-bound product at
$i = 1$ (instead of $i = \tilde{i}_0 + 1$) produces a strictly negative value
$\prod_{i = 1}^{2 n} \tilde{s}_{2, i} < 0$ for every $n \ge 1$. -/
theorem prod_tildeS_two_neg {n : ℕ} (hn : 1 ≤ n) :
    ∏ i ∈ Finset.Icc 1 (2 * n), tildeS 2 i < 0 := by
  have hunion : Finset.Icc 1 (2 * n) = insert 1 (Finset.Icc 2 (2 * n)) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (2 * n) := by
    simp only [Finset.mem_Icc]; omega
  rw [hunion, Finset.prod_insert hnot]
  have htail : 0 < ∏ i ∈ Finset.Icc 2 (2 * n), tildeS 2 i :=
    Finset.prod_pos fun i hi ↦ tildeS_two_pos_of_two_le (by rw [Finset.mem_Icc] at hi; omega)
  exact mul_neg_of_neg_of_pos tildeS_two_one_neg htail

/-! ### 3. Literal Pointwise Truncation Witness (`main.tex:775--780`) -/

/-- Literal pointwise indicator cutoff written in display `\eqref{eq:defddh}` (`main.tex:775--780`),
which truncates on the current coordinate `(i, j)` rather than tracking bad checkpoints along the
path as `dyckTruncD` does. -/
@[expose] noncomputable def literalPointwiseTruncD (k I i j : ℕ) : ℝ :=
  if (j : ℝ) ≤ (i : ℝ) ^ (3 / 4 : ℝ) ∧ I < i then dyckRecurrenceD k i j else 0

/-- Definitional unfolding of `literalPointwiseTruncD`. -/
theorem literalPointwiseTruncD_def (k I i j : ℕ) :
    literalPointwiseTruncD k I i j =
      if (j : ℝ) ≤ (i : ℝ) ^ (3 / 4 : ℝ) ∧ I < i then dyckRecurrenceD k i j else 0 := rfl

/-- **Erratum witness (`main.tex:775--780`)**: at cutoff $I = k - 1$ ($k \ge 2$), the literal
pointwise sequence `literalPointwiseTruncD k (k - 1)` vanishes identically on row $k - 1$ yet is
strictly positive at $(k, 0)$, so it does not satisfy the step recurrence. -/
theorem literalPointwiseTruncD_not_rec_at_cutoff {k : ℕ} (hk : 2 ≤ k) :
    (∀ j : ℕ, literalPointwiseTruncD k (k - 1) (k - 1) j = 0) ∧
    0 < literalPointwiseTruncD k (k - 1) k 0 ∧
    literalPointwiseTruncD k (k - 1) k 0 ≠
      (0 : ℝ) + literalPointwiseTruncD k (k - 1) (k - 1) (0 + k - 1) := by
  have hrow : ∀ j : ℕ, literalPointwiseTruncD k (k - 1) (k - 1) j = 0 := fun j ↦ by
    simp [literalPointwiseTruncD]
  have hk_lt : k - 1 < k := by omega
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hval : literalPointwiseTruncD k (k - 1) k 0 = dyckRecurrenceD k k 0 := by
    rw [literalPointwiseTruncD_def]
    simp only [Nat.cast_zero]
    rw [ite_eq_left]
    exact ⟨hk_nn, hk_lt⟩
  have hpos : 0 < dyckRecurrenceD k k 0 :=
    dyckRecurrenceD_pos_of_dvd hk (Nat.zero_le k) ⟨1, by ring⟩
  refine ⟨hrow, hval ▸ hpos, ?_⟩
  rw [hrow (0 + k - 1), add_zero]
  exact (hval ▸ hpos).ne'

/-- For $k = 2$ and every cutoff $I \ge 1$, the literal pointwise sequence `\eqref{eq:defddh}` fails
the recurrence at $(I + 1, (I + 1) \bmod 2)$ because row $I$ is zero while
$(I + 1, (I + 1) \bmod 2)$ is positive. -/
theorem literalPointwiseTruncD_two_not_rec {I : ℕ} (hI : 1 ≤ I) :
    let j := (I + 1) % 2
    0 < literalPointwiseTruncD 2 I (I + 1) j ∧
    literalPointwiseTruncD 2 I (I + 1) j ≠
      (if j = 0 then 0 else dyckWeightU 2 (I + 1) j * literalPointwiseTruncD 2 I I (j - 1)) +
        literalPointwiseTruncD 2 I I (j + 2 - 1) := by
  intro j
  have hj_le1 : j ≤ 1 := by omega
  have hj_le_succ : j ≤ I + 1 := by omega
  have hj_rpow : (j : ℝ) ≤ ((I + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    have hj_r : (j : ℝ) ≤ 1 := by exact_mod_cast hj_le1
    have h1 : (1 : ℝ) ≤ ((I + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ I + 1)
    exact hj_r.trans (Real.one_le_rpow h1 (by norm_num))
  have hval : literalPointwiseTruncD 2 I (I + 1) j = dyckRecurrenceD 2 (I + 1) j := by
    rw [literalPointwiseTruncD_def, ite_eq_left]
    exact ⟨hj_rpow, by omega⟩
  have hdvd : (2 : ℤ) ∣ (((I + 1 : ℕ) : ℤ) - (j : ℤ)) := by
    have hmod : (I + 1 - j) % 2 = 0 := by dsimp [j]; omega
    exact Int.dvd_of_emod_eq_zero (by push_cast; omega)
  have hpos : 0 < dyckRecurrenceD 2 (I + 1) j :=
    dyckRecurrenceD_pos_of_dvd (by omega) hj_le_succ hdvd
  have hrow1 : literalPointwiseTruncD 2 I I (j - 1) = 0 := by simp [literalPointwiseTruncD]
  have hrow2 : literalPointwiseTruncD 2 I I (j + 2 - 1) = 0 := by simp [literalPointwiseTruncD]
  refine ⟨hval ▸ hpos, ?_⟩
  rw [hrow1, hrow2, mul_zero, ite_self, zero_add]
  exact (hval ▸ hpos).ne'

end Papers.arxiv_2404_08415
