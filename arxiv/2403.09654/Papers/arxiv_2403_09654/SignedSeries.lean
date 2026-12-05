module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg S. Alferov, "A Rapidly Converging
   Machin-like Formula for $\pi$", arXiv:2403.09654 (v1), https://arxiv.org/abs/2403.09654v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09654.Preliminaries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# Ceiling-Greedy and Signed Nearest-Integer Machin-Like Series

This module formalizes the starting-term selection, the all-positive ceiling-greedy Machin-like
series, the signed nearest-integer reducing series, and the second-term and doubly-exponential
denominator growth bounds from Sections 3, 4.1, 4.2, 4.3.1, and 4.3.2 of Oleg S. Alferov,
*A Rapidly Converging Machin-like Formula for $\pi$* (`arXiv:2403.09654v1`), in Lean with standard
axioms.

Given any integer starting denominator `q₀ > 1`, repeated subtraction of `arctan (1 / q₀)` from
`π / 4 = arctan (1 / 1)` changes sign between `m_{(-)} = ⌊γ⌋` and `m_{(+)} = ⌈γ⌉` where
`γ = (π / 4) / arctan (1 / q₀)`, allowing both `m_{(-)}` and the optimal nearest-integer multiplier
`m = ⌊γ⌉` to be computed purely from the integer recurrence `(a_k, b_k)`. Continuing from `m_{(-)}`
with ceiling denominators `q_n = ⌈B_n / A_n⌉` yields a finite all-positive Machin-like identity
with strictly increasing denominators, whereas continuing from `m` with signed remainders and
nearest-integer denominators `q_n = ⌊B_n / A_n⌉` halves the numerator at every step
(`2 * A_{n+1} ≤ A_n`), satisfies `q_1 ≥ 2 * q₀` and `q_{n+1} > q_n^2`, and achieves doubly
exponential denominator growth `q_n > q_1^(2^(n - 1))` for all `2 ≤ n ≤ N`.

## Main declarations

* `Papers.arxiv_2403_09654.startRatio`, `Papers.arxiv_2403_09654.startMultMinus`,
  `Papers.arxiv_2403_09654.startMultPlus`, `Papers.arxiv_2403_09654.startMult`,
  `Papers.arxiv_2403_09654.startMultSelect`,
  `Papers.arxiv_2403_09654.pi_div_four_sub_mul_arctan_eq_firstStep`,
  `Papers.arxiv_2403_09654.abs_arctan_firstStep_startMult_bounds`,
  `Papers.arxiv_2403_09654.startMultMinus_eq_iff_cross_zero`,
  `Papers.arxiv_2403_09654.startMult_eq_startMultSelect`: starting-term ratio and multipliers,
  remainder bounds, sign-change characterization, and exact integer cross-sum selection rule.
* `Papers.arxiv_2403_09654.posGreedyPair`, `Papers.arxiv_2403_09654.posGreedyA`,
  `Papers.arxiv_2403_09654.posGreedyB`, `Papers.arxiv_2403_09654.posGreedyQ`,
  `Papers.arxiv_2403_09654.posGreedyLen`, `Papers.arxiv_2403_09654.posGreedyWeight`,
  `Papers.arxiv_2403_09654.posGreedyQ_strictMono`,
  `Papers.arxiv_2403_09654.isMachinFormula_posGreedy`: all-positive ceiling-greedy sequence,
  strict numerator decrease, strict denominator growth, finite termination, and Machin-like
  identity.
* `Papers.arxiv_2403_09654.remTriple`, `Papers.arxiv_2403_09654.remA`,
  `Papers.arxiv_2403_09654.remB`, `Papers.arxiv_2403_09654.remDelta`,
  `Papers.arxiv_2403_09654.remMu`, `Papers.arxiv_2403_09654.denomQ`,
  `Papers.arxiv_2403_09654.signedWeight`, `Papers.arxiv_2403_09654.seriesLen`,
  `Papers.arxiv_2403_09654.pi_div_four_eq_signed_machin`,
  `Papers.arxiv_2403_09654.isMachinFormula_signed`: signed nearest-integer reducing series,
  geometric numerator decay `A_{n+1} ≤ A_n / 2`, finite termination, and signed Machin-like
  formula.
* `Papers.arxiv_2403_09654.two_mul_arctan_remA_one_div_remB_one`,
  `Papers.arxiv_2403_09654.not_two_mul_arctan_remA_one_div_remB_two_eq`,
  `Papers.arxiv_2403_09654.two_mul_lt_remB_one_div_remA_one`,
  `Papers.arxiv_2403_09654.two_mul_le_denomQ_one`,
  `Papers.arxiv_2403_09654.denomQ_sq_lt_succ`,
  `Papers.arxiv_2403_09654.denomQ_one_pow_two_pow_lt_denomQ`: double-arctangent comparison,
  second-term bound `q_1 ≥ 2 * q₀`, quadratic step growth `q_{n+1} > q_n^2`, and doubly
  exponential growth `q_n > q_1^(2^(n - 1))`.

## Source correspondence

* `rapid.tex`, Section 4.1 (lines 291–371):
  - Eq. (11) (`\mlabel{evolve-first-atan}`) and Eq. (12) (`\mlabel{evolve-first-int}`):
    `firstStepA_pos_of_le_startMultMinus`, `firstStepB_pos_of_le_startMultPlus`,
    `pi_div_four_sub_mul_arctan_eq_firstStep`, `pi_div_four_sub_startMult_mul_arctan`.
  - Eq. (13) (`\mlabel{remainder-zero}`): `startRatio`, `startMultMinus`, `startMultPlus`,
    `startMult`, `two_le_startMult`, `abs_arctan_firstStep_startMult_bounds`.
  - Eq. (14) (`\mlabel{cross-zero}`): `firstStepA_startMultMinus_pos`,
    `firstStepA_startMultPlus_neg`, `startMultMinus_eq_iff_cross_zero`.
  - Eq. (15) (`\mlabel{m-zero}`): `startMultSelect`, `startMult_eq_startMultSelect`.
* `rapid.tex`, Section 3 (`\label{idea}`, lines 242–279):
  - Lines 249–274: `posGreedyPair`, `posGreedyA`, `posGreedyB`, `posGreedyQ`, `posGreedyLen`,
    `posGreedyWeight`, `posGreedy_first_div_bounds`,
    `pi_div_four_sub_startMultMinus_mul_arctan_eq_posGreedy`, `posGreedyA_succ_bounds`,
    `posGreedyB_lt_succ`, `posGreedyQ_strictMono`, `posGreedyQ_lt_of_lt`,
    `isMachinFormula_posGreedy`.
* `rapid.tex`, Section 4.2 (lines 372–448):
  - Eq. (10) (`\mlabel{machin-switch}`): `seriesLen`, `pi_div_four_eq_signed_machin`,
    `isMachinFormula_signed`, `isMachinRelation_signed`.
  - Eq. (5) (`\mlabel{remainder}`) and Eq. (16) (`\mlabel{remainder-delta}`):
    `pi_div_four_eq_signed_partial_rem`.
  - Eq. (17) (`\mlabel{remainder-first}`): `remTriple`, `remA`, `remB`, `remDelta`, `remA_one`,
    `remB_one`, `remDelta_one`.
  - Eq. (18) (`\mlabel{evolve-signed}`) and Eq. (19) (`\mlabel{q-next}`): `remMu`, `denomQ`,
    `signedWeight`, `remMu_mul_arctan_rem_succ`.
  - Eq. (20) (`\mlabel{decay-a}`): `two_mul_remA_succ_le`, `remA_succ_le_half`, `remA_succ_lt`,
    `remA_le_div_two_pow`.
* `rapid.tex`, Sections 4.3.1–4.3.2 (lines 449–519):
  - Eq. (21) (`\mlabel{compare-two-terms}`): `two_mul_arctan_remA_one_div_remB_one`,
    `two_mul_arctan_remA_one_div_remB_one_le`, `not_two_mul_arctan_remA_one_div_remB_two_eq`.
  - Eq. (22) (`\mlabel{first-remainder-frac}`): `two_mul_remA_one_div_remB_one_le`,
    `two_mul_lt_remB_one_div_remA_one`.
  - Eq. (23) (`\mlabel{second-term-double}`): `two_mul_le_denomQ_one`, `lt_denomQ_one`,
    `one_lt_denomQ_one`.
  - Lines 485–500 and Lemma Eq. (24) (`\mlabel{estimate-qn1}`): `denomQ_sq_lt_succ`,
    `one_lt_denomQ`, `denomQ_lt_of_lt`, `denomQ_one_pow_two_pow_lt_denomQ`.

## Formalization Notes

* In `arXiv:2403.09654v1`, Section 4.3.1, Eq. (21) (`\mlabel{compare-two-terms}`, `rapid.tex`
  line 457), the denominator on the left-hand side is printed with subscript `B_2` instead of
  `B_1`:
  $$2 \arctan \frac{A_1}{B_2}
    = \arctan \frac{2 A_1 / B_1}{1 - (A_1 / B_1)^2}
    \le \arctan \frac{1}{q_0},$$
  and the same subscript `B_2` is repeated in the unnumbered display on line 463
  (`arctan (A_1 / B_2) ≤ (1 / 2) * arctan (1 / q_0)`). Both the double-angle argument on the
  right-hand side of Eq. (21) and the subsequent algebraic deduction `A_1 / B_1 < 1 / q_0 < 1` on
  lines 465–470 use the intended denominator `B_1`. Because `0 < A_1` and `0 < B_1 < B_2` for
  every starting denominator `q_0 > 1`, the literal `B_2` equality in Eq. (21) fails (for instance
  at `q_0 = 5`, `not_two_mul_arctan_remA_one_div_remB_two_eq`), whereas the intended `B_1`
  identity and upper bound hold for all `q_0 > 1` (`two_mul_arctan_remA_one_div_remB_one`,
  `two_mul_arctan_remA_one_div_remB_one_le`).
-/

@[expose] public section

namespace Papers.arxiv_2403_09654

/-! ### Section 4.1: Starting term and integer cross-sum selection -/

/-- Ratio `γ = (π / 4) / arctan (1 / q₀)` measuring how many times `arctan (1 / q₀)` fits into
`π / 4`. -/
noncomputable def startRatio (q₀ : ℕ) : ℝ := (Real.pi / 4) / Real.arctan (1 / (q₀ : ℝ))

/-- Definitional unfolding of `startRatio`. -/
theorem startRatio_def (q₀ : ℕ) : startRatio q₀ = (Real.pi / 4) / Real.arctan (1 / (q₀ : ℝ)) := rfl

/-- Lower starting multiplier `m_{(-)} = ⌊γ⌋₊` obtained by taking the floor of `startRatio q₀`. -/
noncomputable def startMultMinus (q₀ : ℕ) : ℕ := ⌊startRatio q₀⌋.toNat

/-- Definitional unfolding of `startMultMinus`. -/
theorem startMultMinus_def (q₀ : ℕ) : startMultMinus q₀ = ⌊startRatio q₀⌋.toNat := rfl

/-- Upper starting multiplier `m_{(+)} = m_{(-)} + 1`. -/
noncomputable def startMultPlus (q₀ : ℕ) : ℕ := startMultMinus q₀ + 1

/-- Definitional unfolding of `startMultPlus`. -/
theorem startMultPlus_def (q₀ : ℕ) : startMultPlus q₀ = startMultMinus q₀ + 1 := rfl

/-- Nearest-integer starting multiplier `m = ⌊γ⌉` minimizing `|π / 4 - m * arctan (1 / q₀)|`. -/
noncomputable def startMult (q₀ : ℕ) : ℕ := (nearestInt (startRatio q₀)).toNat

/-- Definitional unfolding of `startMult`. -/
theorem startMult_def (q₀ : ℕ) : startMult q₀ = (nearestInt (startRatio q₀)).toNat := rfl

private lemma arctan_one_div_pos {q₀ : ℕ} (hq₀ : 0 < q₀) : 0 < Real.arctan (1 / (q₀ : ℝ)) :=
  Real.arctan_pos.mpr (one_div_pos.mpr (Nat.cast_pos.mpr hq₀))

private lemma three_div_two_lt_startRatio {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (3 : ℝ) / 2 < startRatio q₀ := by
  have hq2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hatan_le : Real.arctan (1 / (q₀ : ℝ)) ≤ Real.arctan (1 / 2) :=
    Real.arctan_mono (one_div_le_one_div_of_le (by norm_num) hq2)
  have hatan_lt : Real.arctan (1 / 2) < 1 / 2 := arctan_lt_self_of_mem_Ioo (by norm_num)
  have hatan_pos : 0 < Real.arctan (1 / (q₀ : ℝ)) := arctan_one_div_pos (by omega)
  rw [startRatio_def, lt_div_iff₀ hatan_pos]
  nlinarith [Real.pi_gt_three]

/-- For every denominator `q₀ > 1`, the starting ratio `startRatio q₀` is strictly positive. -/
theorem startRatio_pos {q₀ : ℕ} (hq₀ : 1 < q₀) : 0 < startRatio q₀ := by
  linarith [three_div_two_lt_startRatio hq₀]

/-- For `q₀ > 1`, the starting ratio `startRatio q₀` is never an integer. -/
theorem startRatio_not_mem_int {q₀ : ℕ} (hq₀ : 1 < q₀) : ¬ ∃ z : ℤ, startRatio q₀ = z := by
  rintro ⟨z, hz⟩
  rw [startRatio_def, div_eq_iff (arctan_one_div_pos (by omega)).ne'] at hz
  exact pi_div_four_ne_int_mul_arctan_one_div z hq₀ hz

/-- For `q₀ > 1`, `startMultMinus q₀` casts in `ℤ` to `⌊startRatio q₀⌋`. -/
theorem intCast_startMultMinus {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (startMultMinus q₀ : ℤ) = ⌊startRatio q₀⌋ :=
  Int.toNat_of_nonneg (Int.floor_nonneg.mpr (startRatio_pos hq₀).le)

/-- For `q₀ > 1`, `startMultPlus q₀` casts in `ℤ` to `⌈startRatio q₀⌉`. -/
theorem intCast_startMultPlus {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (startMultPlus q₀ : ℤ) = ⌈startRatio q₀⌉ := by
  obtain ⟨_, _, hceil⟩ := floor_lt_and_lt_ceil_of_not_mem_int (startRatio_not_mem_int hq₀)
  rw [startMultPlus_def, Nat.cast_add, Nat.cast_one, intCast_startMultMinus hq₀, hceil]

/-- For `q₀ > 1`, `startMult q₀` casts in `ℤ` to `nearestInt (startRatio q₀)`. -/
theorem intCast_startMult {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (startMult q₀ : ℤ) = nearestInt (startRatio q₀) := by
  have h1 : ((1 : ℤ) : ℝ) < (nearestInt (startRatio q₀) : ℝ) := by
    push_cast; linarith [sub_half_lt_nearestInt (startRatio q₀), three_div_two_lt_startRatio hq₀]
  have hlt : 1 < nearestInt (startRatio q₀) := Int.cast_lt.mp h1
  exact Int.toNat_of_nonneg (by omega)

/-- For `q₀ > 1`, the lower multiplier `startMultMinus q₀` is at least `1`. -/
theorem one_le_startMultMinus {q₀ : ℕ} (hq₀ : 1 < q₀) : 1 ≤ startMultMinus q₀ := by
  have hfl : (1 : ℤ) ≤ ⌊startRatio q₀⌋ :=
    Int.le_floor.mpr (by norm_num; linarith [three_div_two_lt_startRatio hq₀])
  rw [← intCast_startMultMinus hq₀] at hfl
  exact_mod_cast hfl

/-- For `q₀ > 1`, the nearest-integer starting multiplier `startMult q₀` is at least `2`. -/
theorem two_le_startMult {q₀ : ℕ} (hq₀ : 1 < q₀) : 2 ≤ startMult q₀ := by
  have hfl : (2 : ℤ) ≤ nearestInt (startRatio q₀) := by
    rw [nearestInt_eq_floor_add_half]
    exact Int.le_floor.mpr (by push_cast; linarith [three_div_two_lt_startRatio hq₀])
  rw [← intCast_startMult hq₀] at hfl
  exact_mod_cast hfl

/-- For `q₀ > 1`, `startMult q₀` equals either `startMultMinus q₀` or `startMultPlus q₀`. -/
theorem startMult_eq_startMultMinus_or_startMultPlus {q₀ : ℕ} (hq₀ : 1 < q₀) :
    startMult q₀ = startMultMinus q₀ ∨ startMult q₀ = startMultPlus q₀ := by
  have hcast := intCast_startMult hq₀
  rw [nearestInt_def] at hcast
  split_ifs at hcast
  · exact Or.inl (Int.ofNat.inj (hcast.trans (intCast_startMultMinus hq₀).symm))
  · exact Or.inr (Int.ofNat.inj (hcast.trans (intCast_startMultPlus hq₀).symm))

/-- For `q₀ > 1`, `startMult q₀ ≤ startMultPlus q₀`. -/
theorem startMult_le_startMultPlus {q₀ : ℕ} (hq₀ : 1 < q₀) :
    startMult q₀ ≤ startMultPlus q₀ := by
  rcases startMult_eq_startMultMinus_or_startMultPlus hq₀ with h | h <;>
    simp [h, startMultPlus_def]

private lemma rem_pos_of_le_startMultMinus {q₀ k : ℕ} (hq₀ : 1 < q₀)
    (hk : k ≤ startMultMinus q₀) :
    0 < Real.pi / 4 - (k : ℝ) * Real.arctan (1 / (q₀ : ℝ)) := by
  have hatan_pos : 0 < Real.arctan (1 / (q₀ : ℝ)) := arctan_one_div_pos (by omega)
  obtain ⟨hfl_lt, _, _⟩ := floor_lt_and_lt_ceil_of_not_mem_int (startRatio_not_mem_int hq₀)
  have hk_le : (k : ℝ) ≤ (⌊startRatio q₀⌋ : ℝ) := by
    rw [← intCast_startMultMinus hq₀]; exact_mod_cast hk
  have hk_lt := hk_le.trans_lt hfl_lt
  rw [startRatio_def, lt_div_iff₀ hatan_pos] at hk_lt
  linarith

private lemma firstStep_pos_and_arctan_eq {q₀ : ℕ} (hq₀ : 1 < q₀) :
    ∀ k ≤ startMultPlus q₀,
      0 < firstStepB q₀ k ∧
        Real.pi / 4 - (k : ℝ) * Real.arctan (1 / (q₀ : ℝ)) =
          Real.arctan ((firstStepA q₀ k : ℝ) / (firstStepB q₀ k : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0_int : (1 : ℤ) < (q₀ : ℤ) := by exact_mod_cast hq₀
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, ?_⟩
    rw [Nat.cast_zero, zero_mul, sub_zero, firstStepA_zero, firstStepB_zero, Int.cast_one,
      pi_div_four_eq_arctan_one_div_one]
  | succ k ih =>
    intro hk1
    have hk_le_minus : k ≤ startMultMinus q₀ := by rw [startMultPlus_def] at hk1; omega
    obtain ⟨hBk, hrem⟩ := ih (Nat.le_of_succ_le hk1)
    have hrem_pos := rem_pos_of_le_startMultMinus hq₀ hk_le_minus
    rw [hrem] at hrem_pos
    have hBk_real : 0 < (firstStepB q₀ k : ℝ) := Int.cast_pos.mpr hBk
    have hAk_real : 0 < (firstStepA q₀ k : ℝ) := by
      have hmul := mul_pos (Real.arctan_pos.mp hrem_pos) hBk_real
      rwa [div_mul_cancel₀ _ hBk_real.ne'] at hmul
    have hAk : 0 < firstStepA q₀ k := Int.cast_pos.mp hAk_real
    refine ⟨by rw [firstStepB_succ]; nlinarith, ?_⟩
    have hbranch : -((firstStepB q₀ k : ℝ) * (q₀ : ℝ)) < (firstStepA q₀ k : ℝ) := by
      nlinarith [mul_pos hBk_real hq_pos]
    calc
      Real.pi / 4 - ((k + 1 : ℕ) : ℝ) * Real.arctan (1 / (q₀ : ℝ))
          = (Real.pi / 4 - (k : ℝ) * Real.arctan (1 / (q₀ : ℝ))) -
              Real.arctan (1 / (q₀ : ℝ)) := by push_cast; ring
      _ = Real.arctan ((firstStepA q₀ (k + 1) : ℝ) / (firstStepB q₀ (k + 1) : ℝ)) := by
            rw [hrem, arctan_div_sub_arctan_one_div hBk_real hq_pos hbranch,
              firstStepA_succ, firstStepB_succ]
            push_cast; rfl

/-- Every denominator `firstStepB q₀ k` for `k ≤ startMultPlus q₀` (`q₀ > 1`) is strictly
positive. -/
theorem firstStepB_pos_of_le_startMultPlus {q₀ : ℕ} (hq₀ : 1 < q₀) {k : ℕ}
    (hk : k ≤ startMultPlus q₀) : 0 < firstStepB q₀ k :=
  (firstStep_pos_and_arctan_eq hq₀ k hk).1

/-- Exact arctangent evolution `π / 4 - k * arctan (1 / q₀) = arctan (a_k / b_k)` for all
`k ≤ startMultPlus q₀` and `q₀ > 1`. -/
theorem pi_div_four_sub_mul_arctan_eq_firstStep {q₀ : ℕ} (hq₀ : 1 < q₀) {k : ℕ}
    (hk : k ≤ startMultPlus q₀) :
    Real.pi / 4 - (k : ℝ) * Real.arctan (1 / (q₀ : ℝ)) =
      Real.arctan ((firstStepA q₀ k : ℝ) / (firstStepB q₀ k : ℝ)) :=
  (firstStep_pos_and_arctan_eq hq₀ k hk).2

/-- Every numerator `firstStepA q₀ k` for `k ≤ startMultMinus q₀` (`q₀ > 1`) is strictly
positive. -/
theorem firstStepA_pos_of_le_startMultMinus {q₀ : ℕ} (hq₀ : 1 < q₀) {k : ℕ}
    (hk : k ≤ startMultMinus q₀) : 0 < firstStepA q₀ k := by
  have hk_plus : k ≤ startMultPlus q₀ := hk.trans (Nat.le_succ _)
  have hrem_pos := rem_pos_of_le_startMultMinus hq₀ hk
  rw [pi_div_four_sub_mul_arctan_eq_firstStep hq₀ hk_plus] at hrem_pos
  have hBk : 0 < (firstStepB q₀ k : ℝ) :=
    Int.cast_pos.mpr (firstStepB_pos_of_le_startMultPlus hq₀ hk_plus)
  have hmul := mul_pos (Real.arctan_pos.mp hrem_pos) hBk
  rw [div_mul_cancel₀ _ hBk.ne'] at hmul
  exact Int.cast_pos.mp hmul

/-- Exact arctangent remainder identity `π / 4 - m * arctan (1 / q₀) = arctan (a_m / b_m)` at the
nearest-integer multiplier `m = startMult q₀` (`q₀ > 1`). -/
theorem pi_div_four_sub_startMult_mul_arctan {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.pi / 4 - (startMult q₀ : ℝ) * Real.arctan (1 / (q₀ : ℝ)) =
      Real.arctan ((firstStepA q₀ (startMult q₀) : ℝ) / (firstStepB q₀ (startMult q₀) : ℝ)) :=
  pi_div_four_sub_mul_arctan_eq_firstStep hq₀ (startMult_le_startMultPlus hq₀)

/-- Two-sided remainder bound `0 < |arctan (a_m / b_m)| ≤ (1 / 2) * arctan (1 / q₀)` at
`m = startMult q₀` for `q₀ > 1`. -/
theorem abs_arctan_firstStep_startMult_bounds {q₀ : ℕ} (hq₀ : 1 < q₀) :
    0 < |Real.arctan ((firstStepA q₀ (startMult q₀) : ℝ) /
          (firstStepB q₀ (startMult q₀) : ℝ))| ∧
      |Real.arctan ((firstStepA q₀ (startMult q₀) : ℝ) /
          (firstStepB q₀ (startMult q₀) : ℝ))| ≤
        (1 / 2) * Real.arctan (1 / (q₀ : ℝ)) := by
  rw [← pi_div_four_sub_startMult_mul_arctan hq₀]
  have hatan_pos : 0 < Real.arctan (1 / (q₀ : ℝ)) := arctan_one_div_pos (by omega)
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr (pi_div_four_ne_mul_arctan_one_div _ q₀ hq₀)), ?_⟩
  have hpi : Real.pi / 4 = startRatio q₀ * Real.arctan (1 / (q₀ : ℝ)) := by
    rw [startRatio_def, div_mul_cancel₀ _ hatan_pos.ne']
  have hm_cast : (startMult q₀ : ℝ) = (nearestInt (startRatio q₀) : ℝ) := by
    exact_mod_cast intCast_startMult hq₀
  have hfactor : Real.pi / 4 - (startMult q₀ : ℝ) * Real.arctan (1 / (q₀ : ℝ)) =
      (startRatio q₀ - (nearestInt (startRatio q₀) : ℝ)) * Real.arctan (1 / (q₀ : ℝ)) := by
    rw [hpi, hm_cast]; ring
  rw [hfactor, abs_mul, abs_of_pos hatan_pos, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (abs_nearestInt_sub_le_half (startRatio q₀)) hatan_pos.le

/-- At `m_{(-)} = startMultMinus q₀` (`q₀ > 1`), `firstStepA q₀ m_{(-)}` is strictly positive. -/
theorem firstStepA_startMultMinus_pos {q₀ : ℕ} (hq₀ : 1 < q₀) :
    0 < firstStepA q₀ (startMultMinus q₀) :=
  firstStepA_pos_of_le_startMultMinus hq₀ le_rfl

/-- At `m_{(+)} = startMultPlus q₀` (`q₀ > 1`), `firstStepA q₀ m_{(+)}` is strictly negative. -/
theorem firstStepA_startMultPlus_neg {q₀ : ℕ} (hq₀ : 1 < q₀) :
    firstStepA q₀ (startMultPlus q₀) < 0 := by
  have hatan_pos : 0 < Real.arctan (1 / (q₀ : ℝ)) := arctan_one_div_pos (by omega)
  obtain ⟨_, hlt_ceil, _⟩ := floor_lt_and_lt_ceil_of_not_mem_int (startRatio_not_mem_int hq₀)
  have hm_gt : startRatio q₀ < (startMultPlus q₀ : ℝ) := by
    have hcast : (startMultPlus q₀ : ℝ) = (⌈startRatio q₀⌉ : ℝ) := by
      exact_mod_cast intCast_startMultPlus hq₀
    rwa [hcast]
  have hrem_neg : Real.pi / 4 - (startMultPlus q₀ : ℝ) * Real.arctan (1 / (q₀ : ℝ)) < 0 := by
    rw [startRatio_def, div_lt_iff₀ hatan_pos] at hm_gt; linarith
  rw [pi_div_four_sub_mul_arctan_eq_firstStep hq₀ le_rfl, ← Real.arctan_zero] at hrem_neg
  have hB_pos : 0 < (firstStepB q₀ (startMultPlus q₀) : ℝ) :=
    Int.cast_pos.mpr (firstStepB_pos_of_le_startMultPlus hq₀ le_rfl)
  have hmul := mul_lt_mul_of_pos_right (Real.arctan_strictMono.lt_iff_lt.mp hrem_neg) hB_pos
  rw [div_mul_cancel₀ _ hB_pos.ne', zero_mul] at hmul
  exact Int.cast_lt_zero.mp hmul

/-- Purely algebraic characterization of `startMultMinus q₀` (`q₀ > 1`) as the unique index `k`
where `firstStepA q₀` stays positive through `k` and becomes negative at `k + 1`. -/
theorem startMultMinus_eq_iff_cross_zero {q₀ k : ℕ} (hq₀ : 1 < q₀) :
    startMultMinus q₀ = k ↔
      (∀ j ≤ k, 0 < firstStepA q₀ j) ∧ firstStepA q₀ (k + 1) < 0 := by
  refine ⟨?_, fun ⟨hpos, hneg⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun _ hj ↦ firstStepA_pos_of_le_startMultMinus hq₀ hj, firstStepA_startMultPlus_neg hq₀⟩
  · rcases lt_trichotomy (startMultMinus q₀) k with hlt | heq | hgt
    · exact absurd (hpos (startMultPlus q₀) hlt) (firstStepA_startMultPlus_neg hq₀).not_gt
    · exact heq
    · exact absurd (firstStepA_pos_of_le_startMultMinus hq₀ hgt) hneg.not_gt

/-- Integer cross-sum rule selecting `startMultPlus q₀` when
`a_{m_{(-)}} * b_{m_{(+)}} + a_{m_{(+)}} * b_{m_{(-)}} > 0` and `startMultMinus q₀` otherwise. -/
noncomputable def startMultSelect (q₀ : ℕ) : ℕ :=
  if 0 < firstStepA q₀ (startMultMinus q₀) * firstStepB q₀ (startMultPlus q₀) +
        firstStepA q₀ (startMultPlus q₀) * firstStepB q₀ (startMultMinus q₀) then
    startMultPlus q₀
  else
    startMultMinus q₀

/-- Definitional unfolding of `startMultSelect`. -/
theorem startMultSelect_def (q₀ : ℕ) :
    startMultSelect q₀ =
      if 0 < firstStepA q₀ (startMultMinus q₀) * firstStepB q₀ (startMultPlus q₀) +
            firstStepA q₀ (startMultPlus q₀) * firstStepB q₀ (startMultMinus q₀) then
        startMultPlus q₀
      else
        startMultMinus q₀ :=
  rfl

/-- For `q₀ > 1`, the nearest-integer multiplier `startMult q₀` agrees with the integer cross-sum
selection rule `startMultSelect q₀`. -/
theorem startMult_eq_startMultSelect {q₀ : ℕ} (hq₀ : 1 < q₀) :
    startMult q₀ = startMultSelect q₀ := by
  set γ := startRatio q₀
  set mMinus := startMultMinus q₀
  set mPlus := startMultPlus q₀
  set aMinus := firstStepA q₀ mMinus
  set bMinus := firstStepB q₀ mMinus
  set aPlus := firstStepA q₀ mPlus
  set bPlus := firstStepB q₀ mPlus
  set θ := Real.arctan (1 / (q₀ : ℝ))
  have hθ : 0 < θ := arctan_one_div_pos (by omega)
  obtain ⟨hfl_lt, hlt_cl, _⟩ := floor_lt_and_lt_ceil_of_not_mem_int (startRatio_not_mem_int hq₀)
  have hmMinus_real : (⌊γ⌋ : ℝ) = (mMinus : ℝ) := by
    exact_mod_cast (intCast_startMultMinus hq₀).symm
  have hmPlus_real : (⌈γ⌉ : ℝ) = (mPlus : ℝ) := by
    exact_mod_cast (intCast_startMultPlus hq₀).symm
  have hγ_mul : γ * θ = Real.pi / 4 := by
    change startRatio q₀ * θ = Real.pi / 4; rw [startRatio_def, div_mul_cancel₀ _ hθ.ne']
  have habs_fl : |(⌊γ⌋ : ℝ) - γ| * θ = Real.arctan ((aMinus : ℝ) / (bMinus : ℝ)) := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hfl_lt), hmMinus_real, sub_mul, hγ_mul]
    exact pi_div_four_sub_mul_arctan_eq_firstStep hq₀ (Nat.le_succ _)
  have habs_cl : |(⌈γ⌉ : ℝ) - γ| * θ = Real.arctan (-(aPlus : ℝ) / (bPlus : ℝ)) := by
    rw [abs_of_pos (sub_pos.mpr hlt_cl), hmPlus_real, sub_mul, hγ_mul]
    have hplus := pi_div_four_sub_mul_arctan_eq_firstStep hq₀ le_rfl
    have hneg_eq :
        (mPlus : ℝ) * θ - Real.pi / 4 = -Real.arctan ((aPlus : ℝ) / (bPlus : ℝ)) := by linarith
    rw [hneg_eq, ← Real.arctan_neg, neg_div]
  have hbMinus_pos : 0 < (bMinus : ℝ) :=
    Int.cast_pos.mpr (firstStepB_pos_of_le_startMultPlus hq₀ (Nat.le_succ _))
  have hbPlus_pos : 0 < (bPlus : ℝ) :=
    Int.cast_pos.mpr (firstStepB_pos_of_le_startMultPlus hq₀ le_rfl)
  have hlt_iff : |(⌊γ⌋ : ℝ) - γ| < |(⌈γ⌉ : ℝ) - γ| ↔ aMinus * bPlus + aPlus * bMinus < 0 := by
    rw [← mul_lt_mul_iff_left₀ hθ, habs_fl, habs_cl, Real.arctan_strictMono.lt_iff_lt,
      div_lt_div_iff₀ hbMinus_pos hbPlus_pos]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsum : ((aMinus * bPlus + aPlus * bMinus : ℤ) : ℝ) < 0 := by push_cast; linarith
      exact Int.cast_lt_zero.mp hsum
    · have hreal : (aMinus : ℝ) * (bPlus : ℝ) + (aPlus : ℝ) * (bMinus : ℝ) < 0 := by
        exact_mod_cast h
      linarith
  have hq0_int : (1 : ℤ) < (q₀ : ℤ) := by exact_mod_cast hq₀
  have hcross_ne : aMinus * bPlus + aPlus * bMinus ≠ 0 := firstStep_cross_ne_zero hq0_int mMinus
  have hcast := intCast_startMult hq₀
  change (startMult q₀ : ℤ) = nearestInt γ at hcast
  rw [nearestInt_def] at hcast
  rw [startMultSelect_def]
  change startMult q₀ = if 0 < aMinus * bPlus + aPlus * bMinus then mPlus else mMinus
  by_cases hpos : 0 < aMinus * bPlus + aPlus * bMinus
  · have hnot_lt : ¬ (|(⌊γ⌋ : ℝ) - γ| < |(⌈γ⌉ : ℝ) - γ|) := by rw [hlt_iff]; omega
    rw [ite_eq_left hpos]; rw [ite_eq_right hnot_lt] at hcast
    exact Int.ofNat.inj (hcast.trans (intCast_startMultPlus hq₀).symm)
  · have hlt : |(⌊γ⌋ : ℝ) - γ| < |(⌈γ⌉ : ℝ) - γ| := by rw [hlt_iff]; omega
    rw [ite_eq_right hpos]; rw [ite_eq_left hlt] at hcast
    exact Int.ofNat.inj (hcast.trans (intCast_startMultMinus hq₀).symm)

/-! ### Shared termination helper for nonnegative strictly decreasing sequences -/

private lemma exists_succ_eq_zero_of_strict_anti {f : ℕ → ℤ} (hnn : ∀ n, 0 ≤ f n)
    (hz : ∀ n, 1 ≤ n → f n ≤ 0 → f (n + 1) = 0)
    (hdec : ∀ n, 1 ≤ n → 0 < f n → f (n + 1) < f n) :
    ∃ N : ℕ, f (N + 1) = 0 := by
  have hdecay : ∀ k : ℕ, f (k + 1) = 0 ∨ f (k + 1) ≤ f 1 - (k : ℤ) := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      rcases le_or_gt (f (k + 1)) 0 with hle | hpos
      · exact Or.inl (hz (k + 1) (Nat.le_add_left 1 k) hle)
      · have hprev := ih.resolve_left hpos.ne'
        have hlt := hdec (k + 1) (Nat.le_add_left 1 k) hpos
        right; push_cast; omega
  let M : ℕ := (f 1).toNat
  have hM : (M : ℤ) = f 1 := Int.toNat_of_nonneg (hnn 1)
  refine ⟨M, ?_⟩
  rcases hdecay M with h0 | hle
  · exact h0
  · have := hnn (M + 1); rw [hM, sub_self] at hle; omega

/-! ### Section 3: All-positive ceiling-greedy Machin-like formula -/

/-- Remainder numerator-denominator pair `(A_n, B_n)` for the all-positive ceiling-greedy
Machin-like construction starting from `(a_{m_{(-)}}, b_{m_{(-)}})` at `n = 1`. -/
noncomputable def posGreedyPair (q₀ : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | 1 => (firstStepA q₀ (startMultMinus q₀), firstStepB q₀ (startMultMinus q₀))
  | n + 2 =>
    let p := posGreedyPair q₀ (n + 1)
    if p.1 ≤ 0 then (0, p.2)
    else
      let q := ⌈(p.2 : ℝ) / (p.1 : ℝ)⌉
      (q * p.1 - p.2, q * p.2 + p.1)

/-- Numerator sequence `A_n` of the ceiling-greedy Machin-like construction. -/
noncomputable def posGreedyA (q₀ n : ℕ) : ℤ := (posGreedyPair q₀ n).1

/-- Denominator sequence `B_n` of the ceiling-greedy Machin-like construction. -/
noncomputable def posGreedyB (q₀ n : ℕ) : ℤ := (posGreedyPair q₀ n).2

/-- Definitional unfolding of `posGreedyA`. -/
theorem posGreedyA_def (q₀ n : ℕ) : posGreedyA q₀ n = (posGreedyPair q₀ n).1 := rfl

/-- Definitional unfolding of `posGreedyB`. -/
theorem posGreedyB_def (q₀ n : ℕ) : posGreedyB q₀ n = (posGreedyPair q₀ n).2 := rfl

/-- Unit-fraction denominator sequence `q_n` for the ceiling-greedy Machin-like series, with
`q_0 = q₀` and `q_n = ⌈B_n / A_n⌉₊` while `A_n > 0`. -/
noncomputable def posGreedyQ (q₀ n : ℕ) : ℕ :=
  if n = 0 then q₀
  else if posGreedyA q₀ n ≤ 0 then 0
  else ⌈(posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ)⌉.toNat

/-- Definitional unfolding of `posGreedyQ`. -/
theorem posGreedyQ_def (q₀ n : ℕ) :
    posGreedyQ q₀ n =
      if n = 0 then q₀
      else if posGreedyA q₀ n ≤ 0 then 0
      else ⌈(posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ)⌉.toNat :=
  rfl

/-- Initial numerator `posGreedyA q₀ 0 = 1`. -/
@[simp, grind =] theorem posGreedyA_zero (q₀ : ℕ) : posGreedyA q₀ 0 = 1 := rfl

/-- Initial denominator `posGreedyB q₀ 0 = 1`. -/
@[simp, grind =] theorem posGreedyB_zero (q₀ : ℕ) : posGreedyB q₀ 0 = 1 := rfl

/-- First ceiling-greedy numerator `posGreedyA q₀ 1 = firstStepA q₀ (startMultMinus q₀)`. -/
@[simp, grind =]
theorem posGreedyA_one (q₀ : ℕ) : posGreedyA q₀ 1 = firstStepA q₀ (startMultMinus q₀) := rfl

/-- First ceiling-greedy denominator `posGreedyB q₀ 1 = firstStepB q₀ (startMultMinus q₀)`. -/
@[simp, grind =]
theorem posGreedyB_one (q₀ : ℕ) : posGreedyB q₀ 1 = firstStepB q₀ (startMultMinus q₀) := rfl

/-- Initial unit-fraction denominator `posGreedyQ q₀ 0 = q₀`. -/
@[simp, grind =] theorem posGreedyQ_zero (q₀ : ℕ) : posGreedyQ q₀ 0 = q₀ := rfl

private lemma posGreedyPair_succ_of_one_le (q₀ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    posGreedyPair q₀ (n + 1) =
      if posGreedyA q₀ n ≤ 0 then (0, posGreedyB q₀ n)
      else
        let q := ⌈(posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ)⌉
        (q * posGreedyA q₀ n - posGreedyB q₀ n, q * posGreedyB q₀ n + posGreedyA q₀ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + m + 1 = m + 2 := by omega
  have h2 : 1 + m = m + 1 := by omega
  rw [h1, h2]; rfl

private lemma one_le_ceil_div_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ ⌈(b : ℝ) / (a : ℝ)⌉ := by
  have hpos : ((0 : ℤ) : ℝ) < (b : ℝ) / (a : ℝ) := by
    rw [Int.cast_zero]; exact div_pos (Int.cast_pos.mpr hb) (Int.cast_pos.mpr ha)
  exact Int.add_one_le_iff.mpr (Int.lt_ceil.mpr hpos)

/-- First-step arctangent identity `π / 4 - m_{(-)} * arctan (1 / q₀) = arctan (A_1 / B_1)` for the
ceiling-greedy sequence (`q₀ > 1`). -/
theorem pi_div_four_sub_startMultMinus_mul_arctan_eq_posGreedy {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.pi / 4 - (startMultMinus q₀ : ℝ) * Real.arctan (1 / (q₀ : ℝ)) =
      Real.arctan ((posGreedyA q₀ 1 : ℝ) / (posGreedyB q₀ 1 : ℝ)) :=
  pi_div_four_sub_mul_arctan_eq_firstStep hq₀ (Nat.le_succ _)

/-- Two-sided bound `0 < A_1 / B_1 < 1 / q₀` on the first ceiling-greedy remainder fraction for
`q₀ > 1`. -/
theorem posGreedy_first_div_bounds {q₀ : ℕ} (hq₀ : 1 < q₀) :
    0 < (posGreedyA q₀ 1 : ℝ) / (posGreedyB q₀ 1 : ℝ) ∧
      (posGreedyA q₀ 1 : ℝ) / (posGreedyB q₀ 1 : ℝ) < 1 / (q₀ : ℝ) := by
  have hatan_pos : 0 < Real.arctan (1 / (q₀ : ℝ)) := arctan_one_div_pos (by omega)
  obtain ⟨hfl_lt, hlt_cl, hcl_eq⟩ :=
    floor_lt_and_lt_ceil_of_not_mem_int (startRatio_not_mem_int hq₀)
  have hm_eq : (startMultMinus q₀ : ℝ) = (⌊startRatio q₀⌋ : ℝ) := by
    exact_mod_cast intCast_startMultMinus hq₀
  have hcl_real : (⌈startRatio q₀⌉ : ℝ) = (⌊startRatio q₀⌋ : ℝ) + 1 := by exact_mod_cast hcl_eq
  have hpi : Real.pi / 4 = startRatio q₀ * Real.arctan (1 / (q₀ : ℝ)) := by
    rw [startRatio_def, div_mul_cancel₀ _ hatan_pos.ne']
  have hrem_eq := pi_div_four_sub_startMultMinus_mul_arctan_eq_posGreedy hq₀
  have hpos : 0 < Real.arctan ((posGreedyA q₀ 1 : ℝ) / (posGreedyB q₀ 1 : ℝ)) := by
    rw [← hrem_eq, hpi, hm_eq]; nlinarith
  have hlt : Real.arctan ((posGreedyA q₀ 1 : ℝ) / (posGreedyB q₀ 1 : ℝ)) <
      Real.arctan (1 / (q₀ : ℝ)) := by
    rw [← hrem_eq, hpi, hm_eq]; nlinarith
  exact ⟨Real.arctan_pos.mp hpos, Real.arctan_strictMono.lt_iff_lt.mp hlt⟩

private lemma posGreedyB_pos_all {q₀ : ℕ} (hq₀ : 1 < q₀) (n : ℕ) : 0 < posGreedyB q₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · exact firstStepB_pos_of_le_startMultPlus hq₀ (Nat.le_succ _)
    · rw [posGreedyB_def, posGreedyPair_succ_of_one_le q₀ hn_pos]
      split_ifs with hle
      · exact ih
      · push Not at hle; have := one_le_ceil_div_of_pos hle ih; dsimp; nlinarith

private lemma posGreedyA_nonneg_all {q₀ : ℕ} (hq₀ : 1 < q₀) (n : ℕ) : 0 ≤ posGreedyA q₀ n := by
  induction n with
  | zero => simp
  | succ n _ =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · exact (firstStepA_startMultMinus_pos hq₀).le
    · rw [posGreedyA_def, posGreedyPair_succ_of_one_le q₀ hn_pos]
      split_ifs with hle
      · simp
      · push Not at hle
        have hA_real : 0 < (posGreedyA q₀ n : ℝ) := Int.cast_pos.mpr hle
        have hmul := mul_le_mul_of_nonneg_right
          (Int.le_ceil ((posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ))) hA_real.le
        rw [div_mul_cancel₀ _ hA_real.ne'] at hmul
        have hint : posGreedyB q₀ n ≤
            ⌈(posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ)⌉ * posGreedyA q₀ n := by
          exact_mod_cast hmul
        dsimp; omega

private lemma intCast_posGreedyQ_of_pos {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n)
    (hA : 0 < posGreedyA q₀ n) :
    (posGreedyQ q₀ n : ℤ) = ⌈(posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ)⌉ := by
  have hn0 : n ≠ 0 := by omega
  have hnot_le : ¬ posGreedyA q₀ n ≤ 0 := by omega
  rw [posGreedyQ_def, ite_eq_right hn0, ite_eq_right hnot_le]
  have hge1 := one_le_ceil_div_of_pos hA (posGreedyB_pos_all hq₀ n)
  exact Int.toNat_of_nonneg (by omega)

/-- Whenever `n ≥ 1` and `posGreedyA q₀ n > 0` (`q₀ > 1`), the next ceiling-greedy numerator
satisfies `0 ≤ posGreedyA q₀ (n + 1) < posGreedyA q₀ n`. -/
theorem posGreedyA_succ_bounds {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n)
    (hA : 0 < posGreedyA q₀ n) :
    0 ≤ posGreedyA q₀ (n + 1) ∧ posGreedyA q₀ (n + 1) < posGreedyA q₀ n := by
  refine ⟨posGreedyA_nonneg_all hq₀ (n + 1), ?_⟩
  have hnot_le : ¬ posGreedyA q₀ n ≤ 0 := by omega
  have hA_eq : posGreedyA q₀ (n + 1) =
      ⌈(posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ)⌉ * posGreedyA q₀ n - posGreedyB q₀ n := by
    rw [posGreedyA_def, posGreedyPair_succ_of_one_le q₀ hn, ite_eq_right hnot_le]
  have hA_real : 0 < (posGreedyA q₀ n : ℝ) := Int.cast_pos.mpr hA
  have hmul := mul_lt_mul_of_pos_right
    (Int.ceil_lt_add_one ((posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ))) hA_real
  rw [add_mul, div_mul_cancel₀ _ hA_real.ne', one_mul] at hmul
  have hint : ⌈(posGreedyB q₀ n : ℝ) / (posGreedyA q₀ n : ℝ)⌉ * posGreedyA q₀ n <
      posGreedyB q₀ n + posGreedyA q₀ n := by exact_mod_cast hmul
  omega

/-- Whenever `n ≥ 1` and `posGreedyA q₀ n > 0` (`q₀ > 1`),
`posGreedyB q₀ n < posGreedyB q₀ (n + 1)`. -/
theorem posGreedyB_lt_succ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n) (hA : 0 < posGreedyA q₀ n) :
    posGreedyB q₀ n < posGreedyB q₀ (n + 1) := by
  have hnot_le : ¬ posGreedyA q₀ n ≤ 0 := by omega
  have hq_ge := one_le_ceil_div_of_pos hA (posGreedyB_pos_all hq₀ n)
  have hB := posGreedyB_pos_all hq₀ n
  rw [posGreedyB_def q₀ (n + 1), posGreedyPair_succ_of_one_le q₀ hn, ite_eq_right hnot_le]
  dsimp; nlinarith

private lemma posGreedyA_lt_posGreedyB {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n)
    (hA : 0 < posGreedyA q₀ n) : posGreedyA q₀ n < posGreedyB q₀ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · have hb := (posGreedy_first_div_bounds hq₀).2
      have hB1 : 0 < (posGreedyB q₀ 1 : ℝ) := Int.cast_pos.mpr (posGreedyB_pos_all hq₀ 1)
      have h1_lt : 1 / (q₀ : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hq₀)
      have hreal : (posGreedyA q₀ 1 : ℝ) < (posGreedyB q₀ 1 : ℝ) :=
        (div_lt_one hB1).mp (hb.trans h1_lt)
      exact_mod_cast hreal
    · have hAn_pos : 0 < posGreedyA q₀ n := by
        by_contra hle; push Not at hle
        rw [posGreedyA_def, posGreedyPair_succ_of_one_le q₀ hn_pos, ite_eq_left hle] at hA
        norm_num at hA
      have := (posGreedyA_succ_bounds hq₀ hn_pos hAn_pos).2
      have := posGreedyB_lt_succ hq₀ hn_pos hAn_pos
      have := ih hn_pos hAn_pos; omega

/-- Strict step growth `posGreedyQ q₀ n < posGreedyQ q₀ (n + 1)` when `posGreedyA q₀ (n + 1) > 0`.
-/
theorem posGreedyQ_strictMono {q₀ n : ℕ} (hq₀ : 1 < q₀) (hA : 0 < posGreedyA q₀ (n + 1)) :
    posGreedyQ q₀ n < posGreedyQ q₀ (n + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn_pos
  · rw [posGreedyQ_zero]
    have hb := (posGreedy_first_div_bounds hq₀).2
    have hA1 : 0 < (posGreedyA q₀ 1 : ℝ) := Int.cast_pos.mpr hA
    have hB1 : 0 < (posGreedyB q₀ 1 : ℝ) := Int.cast_pos.mpr (posGreedyB_pos_all hq₀ 1)
    rw [div_lt_div_iff₀ hB1 (by positivity)] at hb
    have hq_lt_div : (q₀ : ℝ) < (posGreedyB q₀ 1 : ℝ) / (posGreedyA q₀ 1 : ℝ) :=
      (lt_div_iff₀ hA1).mpr (by linarith)
    have hq1_cast : (posGreedyQ q₀ 1 : ℝ) =
        (⌈(posGreedyB q₀ 1 : ℝ) / (posGreedyA q₀ 1 : ℝ)⌉ : ℝ) := by
      rw [← Int.cast_natCast, intCast_posGreedyQ_of_pos hq₀ le_rfl hA]
    have hlt_real : (q₀ : ℝ) < (posGreedyQ q₀ 1 : ℝ) := by
      linarith [Int.le_ceil ((posGreedyB q₀ 1 : ℝ) / (posGreedyA q₀ 1 : ℝ)), hq1_cast]
    exact_mod_cast hlt_real
  · have hAn_pos : 0 < posGreedyA q₀ n := by
      by_contra hle; push Not at hle
      rw [posGreedyA_def, posGreedyPair_succ_of_one_le q₀ hn_pos, ite_eq_left hle] at hA
      norm_num at hA
    have hAB := posGreedyA_lt_posGreedyB hq₀ hn_pos hAn_pos
    have hA_lt := (posGreedyA_succ_bounds hq₀ hn_pos hAn_pos).2
    have hqn_cast := intCast_posGreedyQ_of_pos hq₀ hn_pos hAn_pos
    have hnot_le : ¬ posGreedyA q₀ n ≤ 0 := by omega
    have hB_succ : posGreedyB q₀ (n + 1) =
        (posGreedyQ q₀ n : ℤ) * posGreedyB q₀ n + posGreedyA q₀ n := by
      rw [posGreedyB_def q₀ (n + 1), posGreedyPair_succ_of_one_le q₀ hn_pos,
        ite_eq_right hnot_le, ← hqn_cast]
    have hqn_pos : 1 ≤ (posGreedyQ q₀ n : ℤ) := by
      rw [hqn_cast]; exact one_le_ceil_div_of_pos hAn_pos (posGreedyB_pos_all hq₀ n)
    have hmul_lt : (posGreedyQ q₀ n : ℤ) * posGreedyA q₀ (n + 1) < posGreedyB q₀ (n + 1) := by
      rw [hB_succ]; nlinarith
    have hlt_div :
        (posGreedyQ q₀ n : ℝ) < (posGreedyB q₀ (n + 1) : ℝ) / (posGreedyA q₀ (n + 1) : ℝ) := by
      rw [lt_div_iff₀ (Int.cast_pos.mpr hA)]; exact_mod_cast hmul_lt
    have hqn1_cast : (posGreedyQ q₀ (n + 1) : ℝ) =
        (⌈(posGreedyB q₀ (n + 1) : ℝ) / (posGreedyA q₀ (n + 1) : ℝ)⌉ : ℝ) := by
      rw [← Int.cast_natCast, intCast_posGreedyQ_of_pos hq₀ (by omega) hA]
    have hlt_real : (posGreedyQ q₀ n : ℝ) < (posGreedyQ q₀ (n + 1) : ℝ) := by
      linarith [Int.le_ceil ((posGreedyB q₀ (n + 1) : ℝ) / (posGreedyA q₀ (n + 1) : ℝ)), hqn1_cast]
    exact_mod_cast hlt_real

private lemma exists_posGreedyA_succ_zero {q₀ : ℕ} (hq₀ : 1 < q₀) :
    ∃ N : ℕ, posGreedyA q₀ (N + 1) = 0 :=
  exists_succ_eq_zero_of_strict_anti (posGreedyA_nonneg_all hq₀)
    (fun n hn hle ↦ by rw [posGreedyA_def, posGreedyPair_succ_of_one_le q₀ hn, ite_eq_left hle])
    (fun _ hn hpos ↦ (posGreedyA_succ_bounds hq₀ hn hpos).2)

/-- Length `N` of the ceiling-greedy Machin-like formula (`0` for `q₀ ≤ 1`). -/
noncomputable def posGreedyLen (q₀ : ℕ) : ℕ :=
  if q₀ ≤ 1 then 0 else sInf {N : ℕ | posGreedyA q₀ (N + 1) = 0}

/-- Definitional unfolding of `posGreedyLen`. -/
theorem posGreedyLen_def (q₀ : ℕ) :
    posGreedyLen q₀ = if q₀ ≤ 1 then 0 else sInf {N : ℕ | posGreedyA q₀ (N + 1) = 0} := rfl

/-- Weight sequence `m_0 = startMultMinus q₀` and `m_k = 1` (`k ≥ 1`) of the ceiling-greedy series.
-/
noncomputable def posGreedyWeight (q₀ k : ℕ) : ℤ :=
  if k = 0 then (startMultMinus q₀ : ℤ) else 1

/-- Definitional unfolding of `posGreedyWeight`. -/
theorem posGreedyWeight_def (q₀ k : ℕ) :
    posGreedyWeight q₀ k = if k = 0 then (startMultMinus q₀ : ℤ) else 1 := rfl

/-- Initial weight `posGreedyWeight q₀ 0 = startMultMinus q₀`. -/
@[simp, grind =]
theorem posGreedyWeight_zero (q₀ : ℕ) : posGreedyWeight q₀ 0 = startMultMinus q₀ := rfl

/-- Unit weight `posGreedyWeight q₀ (k + 1) = 1` for all `k`. -/
@[simp, grind =] theorem posGreedyWeight_succ (q₀ k : ℕ) : posGreedyWeight q₀ (k + 1) = 1 := rfl

/-- At `N = posGreedyLen q₀` (`q₀ > 1`), `posGreedyA q₀ (N + 1) = 0`. -/
theorem posGreedyA_posGreedyLen_succ {q₀ : ℕ} (hq₀ : 1 < q₀) :
    posGreedyA q₀ (posGreedyLen q₀ + 1) = 0 := by
  have hnot_le : ¬ q₀ ≤ 1 := by omega
  rw [posGreedyLen_def, ite_eq_right hnot_le]
  let s : Set ℕ := {N : ℕ | posGreedyA q₀ (N + 1) = 0}
  have hs : s.Nonempty := exists_posGreedyA_succ_zero hq₀
  exact Nat.sInf_mem hs

/-- For `q₀ > 1`, `1 ≤ posGreedyLen q₀`. -/
theorem one_le_posGreedyLen {q₀ : ℕ} (hq₀ : 1 < q₀) : 1 ≤ posGreedyLen q₀ := by
  by_contra hlt
  have hA1 := posGreedyA_posGreedyLen_succ hq₀
  rw [Nat.eq_zero_of_not_pos hlt, zero_add, posGreedyA_one] at hA1
  exact (firstStepA_startMultMinus_pos hq₀).ne' hA1

/-- Every active ceiling-greedy numerator `posGreedyA q₀ n` (`1 ≤ n ≤ posGreedyLen q₀`) is positive.
-/
theorem posGreedyA_pos_of_le_posGreedyLen {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ posGreedyLen q₀) : 0 < posGreedyA q₀ n := by
  set s : Set ℕ := {N : ℕ | posGreedyA q₀ (N + 1) = 0}
  have hnot_le : ¬ q₀ ≤ 1 := by omega
  have hlen : posGreedyLen q₀ = sInf s := by rw [posGreedyLen_def, ite_eq_right hnot_le]
  have hlt_inf : n - 1 < sInf s := by omega
  have hne : posGreedyA q₀ n ≠ 0 := fun hz ↦ hlt_inf.not_ge <| Nat.sInf_le <| by
    simpa [s, Set.mem_ofPred_eq, Nat.sub_add_cancel hn1] using hz
  exact lt_of_le_of_ne (posGreedyA_nonneg_all hq₀ n) hne.symm

/-- Strict monotonicity of `posGreedyQ q₀` across `0, …, posGreedyLen q₀` (`q₀ > 1`). -/
theorem posGreedyQ_lt_of_lt {q₀ j k : ℕ} (hq₀ : 1 < q₀) (hjk : j < k)
    (hk : k ≤ posGreedyLen q₀) : posGreedyQ q₀ j < posGreedyQ q₀ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hstep := posGreedyQ_strictMono hq₀ (posGreedyA_pos_of_le_posGreedyLen hq₀ (by omega) hk)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj_lt | rfl
    · exact (ih hj_lt (Nat.le_of_succ_le hk)).trans hstep
    · exact hstep

private lemma posGreedy_partial_sum {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n)
    (hpos : ∀ k, 1 ≤ k → k < n → 0 < posGreedyA q₀ k) :
    Real.pi / 4 =
      (startMultMinus q₀ : ℝ) * Real.arctan (1 / (q₀ : ℝ)) +
        (∑ k ∈ Finset.Ico 1 n, Real.arctan (1 / (posGreedyQ q₀ k : ℝ))) +
        Real.arctan ((posGreedyA q₀ n : ℝ) / (posGreedyB q₀ n : ℝ)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      linarith [pi_div_four_sub_startMultMinus_mul_arctan_eq_posGreedy hq₀]
    · have hprev := ih hn_pos (fun k hk1 hkn ↦ hpos k hk1 (Nat.lt_succ_of_lt hkn))
      have hAn : 0 < posGreedyA q₀ n := hpos n hn_pos (Nat.lt_succ_self n)
      have hBn_real : 0 < (posGreedyB q₀ n : ℝ) := Int.cast_pos.mpr (posGreedyB_pos_all hq₀ n)
      have hqn_cast := intCast_posGreedyQ_of_pos hq₀ hn_pos hAn
      have hqn_ge1 : (1 : ℤ) ≤ (posGreedyQ q₀ n : ℤ) := by
        rw [hqn_cast]; exact one_le_ceil_div_of_pos hAn (posGreedyB_pos_all hq₀ n)
      have hqn_pos : 0 < (posGreedyQ q₀ n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hAr : 0 < (posGreedyA q₀ n : ℝ) := Int.cast_pos.mpr hAn
      have hbranch : -((posGreedyB q₀ n : ℝ) * (posGreedyQ q₀ n : ℝ)) < (posGreedyA q₀ n : ℝ) := by
        nlinarith [mul_pos hBn_real hqn_pos]
      have hnot_le : ¬ posGreedyA q₀ n ≤ 0 := by omega
      have hA_succ : (posGreedyA q₀ (n + 1) : ℝ) =
          (posGreedyQ q₀ n : ℝ) * (posGreedyA q₀ n : ℝ) - (posGreedyB q₀ n : ℝ) := by
        have hint : posGreedyA q₀ (n + 1) =
            (posGreedyQ q₀ n : ℤ) * posGreedyA q₀ n - posGreedyB q₀ n := by
          rw [posGreedyA_def q₀ (n + 1), posGreedyPair_succ_of_one_le q₀ hn_pos,
            ite_eq_right hnot_le, ← hqn_cast]
        exact_mod_cast hint
      have hB_succ : (posGreedyB q₀ (n + 1) : ℝ) =
          (posGreedyQ q₀ n : ℝ) * (posGreedyB q₀ n : ℝ) + (posGreedyA q₀ n : ℝ) := by
        have hint : posGreedyB q₀ (n + 1) =
            (posGreedyQ q₀ n : ℤ) * posGreedyB q₀ n + posGreedyA q₀ n := by
          rw [posGreedyB_def q₀ (n + 1), posGreedyPair_succ_of_one_le q₀ hn_pos,
            ite_eq_right hnot_le, ← hqn_cast]
        exact_mod_cast hint
      have hev := arctan_div_sub_arctan_one_div hBn_real hqn_pos hbranch
      rw [← hA_succ, ← hB_succ] at hev
      rw [Finset.sum_Ico_succ_top hn_pos, hprev]; linarith

/-- Every `q₀ > 1` generates an all-positive ceiling-greedy Machin-like formula. -/
theorem isMachinFormula_posGreedy {q₀ : ℕ} (hq₀ : 1 < q₀) :
    IsMachinFormula (posGreedyLen q₀) (posGreedyWeight q₀) (posGreedyQ q₀) := by
  rw [isMachinFormula_iff]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rcases k.eq_zero_or_pos with rfl | hk_pos
    · rw [posGreedyQ_zero]; omega
    · have hlt := posGreedyQ_lt_of_lt hq₀ hk_pos hk; rw [posGreedyQ_zero] at hlt; omega
  · set N := posGreedyLen q₀
    have hpart := posGreedy_partial_sum hq₀ (Nat.le_add_left 1 N)
      (fun k hk1 hklt ↦ posGreedyA_pos_of_le_posGreedyLen hq₀ hk1 (Nat.lt_succ_iff.mp hklt))
    rw [posGreedyA_posGreedyLen_succ hq₀, Int.cast_zero, zero_div, Real.arctan_zero,
      add_zero] at hpart
    rw [hpart, Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ N)]
    simp only [posGreedyWeight_zero, Int.cast_natCast, posGreedyQ_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    rw [posGreedyWeight_def, ite_eq_right hk_ne, Int.cast_one, one_mul]

/-! ### Section 4.2: Signed nearest-integer reducing series -/

/-- Remainder triple `(A_n, B_n, δ_n)` of the signed nearest-integer reducing series for `q₀`. -/
noncomputable def remTriple (q₀ : ℕ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 1, 1)
  | 1 => (|firstStepA q₀ (startMult q₀)|, firstStepB q₀ (startMult q₀),
      Int.sign (firstStepA q₀ (startMult q₀)))
  | n + 2 =>
    let t := remTriple q₀ (n + 1)
    if t.1 = 0 then (0, t.2.1, t.2.2)
    else
      let q : ℤ := nearestInt ((t.2.1 : ℝ) / (t.1 : ℝ))
      let d := q * t.1 - t.2.1
      (|d|, q * t.2.1 + t.1, t.2.2 * Int.sign d)

/-- Nonnegative remainder numerator `A_n` of the signed reducing series. -/
noncomputable def remA (q₀ n : ℕ) : ℤ := (remTriple q₀ n).1
/-- Positive remainder denominator `B_n` of the signed reducing series. -/
noncomputable def remB (q₀ n : ℕ) : ℤ := (remTriple q₀ n).2.1
/-- Remainder sign `δ_n` of the signed reducing series. -/
noncomputable def remDelta (q₀ n : ℕ) : ℤ := (remTriple q₀ n).2.2

/-- Definitional unfolding of `remA`. -/
theorem remA_def (q₀ n : ℕ) : remA q₀ n = (remTriple q₀ n).1 := rfl
/-- Definitional unfolding of `remB`. -/
theorem remB_def (q₀ n : ℕ) : remB q₀ n = (remTriple q₀ n).2.1 := rfl
/-- Definitional unfolding of `remDelta`. -/
theorem remDelta_def (q₀ n : ℕ) : remDelta q₀ n = (remTriple q₀ n).2.2 := rfl

/-- Step sign `μ_{n+1} = sign (⌊B_n / A_n⌉ * A_n - B_n)` from step `n` to `n + 1`. -/
noncomputable def remMu (q₀ n : ℕ) : ℤ :=
  Int.sign (nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ)) * remA q₀ n - remB q₀ n)

/-- Definitional unfolding of `remMu`. -/
theorem remMu_def (q₀ n : ℕ) :
    remMu q₀ n =
      Int.sign (nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ)) * remA q₀ n - remB q₀ n) := rfl

/-- Unit-fraction denominator sequence `q_n` (`q_0 = q₀`, `q_n = ⌊B_n / A_n⌉₊` while `A_n ≠ 0`). -/
noncomputable def denomQ (q₀ n : ℕ) : ℕ :=
  if n = 0 then q₀ else if remA q₀ n = 0 then 0
  else (nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ))).toNat

/-- Definitional unfolding of `denomQ`. -/
theorem denomQ_def (q₀ n : ℕ) :
    denomQ q₀ n = if n = 0 then q₀ else if remA q₀ n = 0 then 0
      else (nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ))).toNat := rfl

/-- Multiplier sequence `m_0 = startMult q₀` and `m_k = δ_k` (`k ≥ 1`) of the signed series. -/
noncomputable def signedWeight (q₀ k : ℕ) : ℤ :=
  if k = 0 then (startMult q₀ : ℤ) else remDelta q₀ k

/-- Definitional unfolding of `signedWeight`. -/
theorem signedWeight_def (q₀ k : ℕ) :
    signedWeight q₀ k = if k = 0 then (startMult q₀ : ℤ) else remDelta q₀ k := rfl

/-- Initial denominator `denomQ q₀ 0 = q₀`. -/
@[simp, grind =] theorem denomQ_zero (q₀ : ℕ) : denomQ q₀ 0 = q₀ := rfl
/-- Initial signed weight `signedWeight q₀ 0 = startMult q₀`. -/
@[simp, grind =] theorem signedWeight_zero (q₀ : ℕ) : signedWeight q₀ 0 = startMult q₀ := rfl

/-- Signed weight at positive index `k > 0` equals `remDelta q₀ k`. -/
theorem signedWeight_of_pos (q₀ : ℕ) {k : ℕ} (hk : 0 < k) :
    signedWeight q₀ k = remDelta q₀ k := by rw [signedWeight_def, ite_eq_right hk.ne']

/-- Signed weight at `k + 1` equals `remDelta q₀ (k + 1)`. -/
@[simp, grind =]
theorem signedWeight_succ (q₀ k : ℕ) : signedWeight q₀ (k + 1) = remDelta q₀ (k + 1) := rfl
/-- Initial numerator `remA q₀ 0 = 1`. -/
@[simp, grind =] theorem remA_zero (q₀ : ℕ) : remA q₀ 0 = 1 := rfl
/-- Initial denominator `remB q₀ 0 = 1`. -/
@[simp, grind =] theorem remB_zero (q₀ : ℕ) : remB q₀ 0 = 1 := rfl
/-- Initial sign `remDelta q₀ 0 = 1`. -/
@[simp, grind =] theorem remDelta_zero (q₀ : ℕ) : remDelta q₀ 0 = 1 := rfl
/-- First remainder numerator `remA q₀ 1 = |firstStepA q₀ (startMult q₀)|`. -/
@[simp, grind =] theorem remA_one (q₀ : ℕ) : remA q₀ 1 = |firstStepA q₀ (startMult q₀)| := rfl
/-- First remainder denominator `remB q₀ 1 = firstStepB q₀ (startMult q₀)`. -/
@[simp, grind =] theorem remB_one (q₀ : ℕ) : remB q₀ 1 = firstStepB q₀ (startMult q₀) := rfl
/-- First remainder sign `remDelta q₀ 1 = Int.sign (firstStepA q₀ (startMult q₀))`. -/
@[simp, grind =]
theorem remDelta_one (q₀ : ℕ) : remDelta q₀ 1 = Int.sign (firstStepA q₀ (startMult q₀)) := rfl

private lemma remTriple_succ_of_one_le (q₀ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    remTriple q₀ (n + 1) =
      if remA q₀ n = 0 then (0, remB q₀ n, remDelta q₀ n)
      else
        let q : ℤ := nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ))
        let d := q * remA q₀ n - remB q₀ n
        (|d|, q * remB q₀ n + remA q₀ n, remDelta q₀ n * Int.sign d) := by
  cases n with | zero => omega | succ m => rfl

/-- Step recurrence `A_{n+1} = |⌊B_n / A_n⌉ * A_n - B_n|` when `n ≥ 1` and `A_n ≠ 0`. -/
theorem remA_succ_of_ne_zero {q₀ n : ℕ} (hn : 1 ≤ n) (hA : remA q₀ n ≠ 0) :
    remA q₀ (n + 1) = |nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ)) * remA q₀ n - remB q₀ n| := by
  rw [remA_def, remTriple_succ_of_one_le q₀ hn, ite_eq_right hA]

/-- Step recurrence `B_{n+1} = ⌊B_n / A_n⌉ * B_n + A_n` when `n ≥ 1` and `A_n ≠ 0`. -/
theorem remB_succ_of_ne_zero {q₀ n : ℕ} (hn : 1 ≤ n) (hA : remA q₀ n ≠ 0) :
    remB q₀ (n + 1) = nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ)) * remB q₀ n + remA q₀ n := by
  rw [remB_def, remTriple_succ_of_one_le q₀ hn, ite_eq_right hA]

/-- Step recurrence `δ_{n+1} = δ_n * μ_{n+1}` when `n ≥ 1` and `A_n ≠ 0`. -/
theorem remDelta_succ_of_ne_zero {q₀ n : ℕ} (hn : 1 ≤ n) (hA : remA q₀ n ≠ 0) :
    remDelta q₀ (n + 1) = remDelta q₀ n * remMu q₀ n := by
  rw [remDelta_def, remTriple_succ_of_one_le q₀ hn, ite_eq_right hA, remMu_def]

/-- Every remainder numerator `remA q₀ n` is nonnegative. -/
theorem remA_nonneg (q₀ n : ℕ) : 0 ≤ remA q₀ n := by
  cases n with
  | zero => simp
  | succ n =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · exact abs_nonneg _
    · rw [remA_def, remTriple_succ_of_one_le q₀ hn_pos]; split_ifs <;> simp

/-- For `q₀ > 1`, `0 < remA q₀ 1`. -/
theorem remA_one_pos {q₀ : ℕ} (hq₀ : 1 < q₀) : 0 < remA q₀ 1 := by
  have hq0_int : (1 : ℤ) < (q₀ : ℤ) := by exact_mod_cast hq₀
  rw [remA_one]; exact abs_pos.mpr (firstStepA_ne_zero hq0_int (startMult q₀))

/-- For `q₀ > 1`, `0 < remB q₀ 1`. -/
theorem remB_one_pos {q₀ : ℕ} (hq₀ : 1 < q₀) : 0 < remB q₀ 1 :=
  firstStepB_pos_of_le_startMultPlus hq₀ (startMult_le_startMultPlus hq₀)

/-- For `q₀ > 1`, `|remDelta q₀ 1| = 1`. -/
theorem abs_remDelta_one {q₀ : ℕ} (hq₀ : 1 < q₀) : |remDelta q₀ 1| = 1 := by
  have hq0_int : (1 : ℤ) < (q₀ : ℤ) := by exact_mod_cast hq₀
  rw [remDelta_one]
  rcases lt_or_gt_of_ne (firstStepA_ne_zero hq0_int (startMult q₀)) with hlt | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
  · rw [Int.sign_eq_one_of_pos hgt]; norm_num

private lemma sign_mul_cast_abs (z : ℤ) : (Int.sign z : ℝ) * ((|z| : ℤ) : ℝ) = (z : ℝ) := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt, abs_of_neg hlt]; push_cast; ring
  · simp
  · rw [Int.sign_eq_one_of_pos hgt, abs_of_pos hgt]; push_cast; ring

private lemma sign_mul_arctan_eq (z : ℤ) (x : ℝ) :
    (Int.sign z : ℝ) * Real.arctan x = Real.arctan ((Int.sign z : ℝ) * x) := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul,
      Real.arctan_neg]
  · simp
  · rw [Int.sign_eq_one_of_pos hgt, Int.cast_one, one_mul, one_mul]

/-- Real halving bound `A_{n+1} ≤ A_n / 2` for the signed reducing series whenever `n ≥ 1` and
`A_n > 0`. -/
theorem remA_succ_le_half {q₀ n : ℕ} (hn : 1 ≤ n) (hA : 0 < remA q₀ n) :
    (remA q₀ (n + 1) : ℝ) ≤ (remA q₀ n : ℝ) / 2 := by
  rw [remA_succ_of_ne_zero hn hA.ne', Int.cast_abs]
  have hA_real : 0 < (remA q₀ n : ℝ) := Int.cast_pos.mpr hA
  set q := nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ))
  have hcast :
      |((q * remA q₀ n - remB q₀ n : ℤ) : ℝ)| =
        (remA q₀ n : ℝ) * |(q : ℝ) - (remB q₀ n : ℝ) / (remA q₀ n : ℝ)| := by
    push_cast
    have heq : (q : ℝ) * (remA q₀ n : ℝ) - (remB q₀ n : ℝ) =
        (remA q₀ n : ℝ) * ((q : ℝ) - (remB q₀ n : ℝ) / (remA q₀ n : ℝ)) := by field_simp
    rw [heq, abs_mul, abs_of_pos hA_real]
  rw [hcast]
  have hmul := mul_le_mul_of_nonneg_left
    (abs_nearestInt_sub_le_half ((remB q₀ n : ℝ) / (remA q₀ n : ℝ))) hA_real.le
  linarith

/-- Integer halving bound `2 * A_{n+1} ≤ A_n` for the signed reducing series whenever `n ≥ 1` and
`A_n > 0`. -/
theorem two_mul_remA_succ_le {q₀ n : ℕ} (hn : 1 ≤ n) (hA : 0 < remA q₀ n) :
    2 * remA q₀ (n + 1) ≤ remA q₀ n := by
  have h2 : (2 : ℝ) * (remA q₀ (n + 1) : ℝ) ≤ (remA q₀ n : ℝ) := by
    linarith [remA_succ_le_half hn hA]
  exact_mod_cast h2

/-- Strict decrease `A_{n+1} < A_n` of positive numerators in the signed reducing series (`n ≥ 1`).
-/
theorem remA_succ_lt {q₀ n : ℕ} (hn : 1 ≤ n) (hA : 0 < remA q₀ n) :
    remA q₀ (n + 1) < remA q₀ n := by
  have := remA_nonneg q₀ (n + 1); have := two_mul_remA_succ_le hn hA; omega

/-- Upper bound `arctan (A_1 / B_1) ≤ (1 / 2) * arctan (1 / q₀)` on the first signed remainder for
`q₀ > 1`. -/
theorem arctan_remA_one_div_remB_one_le_half {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.arctan ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)) ≤
      (1 / 2) * Real.arctan (1 / (q₀ : ℝ)) := by
  have hB1 : 0 < (firstStepB q₀ (startMult q₀) : ℝ) := Int.cast_pos.mpr (remB_one_pos hq₀)
  set u := (firstStepA q₀ (startMult q₀) : ℝ) / (firstStepB q₀ (startMult q₀) : ℝ)
  have hdiv_eq : (remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ) = |u| := by
    rw [remA_one, remB_one, Int.cast_abs, abs_div, abs_of_pos hB1]
  have habs_atan : Real.arctan |u| = |Real.arctan u| := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_of_nonneg (Real.arctan_nonneg.mpr hu)]
    · have hatan_neg : Real.arctan u < 0 := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono hu
      rw [abs_of_neg hu, abs_of_neg hatan_neg, Real.arctan_neg]
  rw [hdiv_eq, habs_atan]
  exact (abs_arctan_firstStep_startMult_bounds hq₀).2

private lemma one_le_nearestInt_div_of_lt {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    1 ≤ nearestInt ((b : ℝ) / (a : ℝ)) := by
  have hdiv : 1 < (b : ℝ) / (a : ℝ) :=
    (one_lt_div (Int.cast_pos.mpr ha)).mpr (by exact_mod_cast hab)
  have hpos_real : ((0 : ℤ) : ℝ) < (nearestInt ((b : ℝ) / (a : ℝ)) : ℝ) := by
    rw [Int.cast_zero]; linarith [sub_half_lt_nearestInt ((b : ℝ) / (a : ℝ))]
  exact Int.add_one_le_iff.mpr (Int.cast_lt.mp hpos_real)

/-- For every `n ≥ 1` with `remA q₀ n > 0` (`q₀ > 1`), `remA q₀ n < remB q₀ n`. -/
theorem remA_lt_remB {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n) (hA : 0 < remA q₀ n) :
    remA q₀ n < remB q₀ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · have hle := arctan_remA_one_div_remB_one_le_half hq₀
      have hatan_pos : 0 < Real.arctan (1 / (q₀ : ℝ)) := arctan_one_div_pos (by omega)
      have h1_lt : 1 / (q₀ : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hq₀)
      have hatan_lt_one := Real.arctan_strictMono h1_lt
      have hdiv_lt : (remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ) < 1 :=
        Real.arctan_strictMono.lt_iff_lt.mp (by linarith)
      have hreal := (div_lt_one (Int.cast_pos.mpr (remB_one_pos hq₀))).mp hdiv_lt
      exact_mod_cast hreal
    · have hAn_ne : remA q₀ n ≠ 0 := fun hz ↦ by
        rw [remA_def, remTriple_succ_of_one_le q₀ hn_pos, ite_eq_left hz] at hA; norm_num at hA
      have hAn_pos : 0 < remA q₀ n := lt_of_le_of_ne (remA_nonneg q₀ n) hAn_ne.symm
      have hAB := ih hn_pos hAn_pos
      have hq_ge := one_le_nearestInt_div_of_lt hAn_pos hAB
      have hB_succ := remB_succ_of_ne_zero hn_pos hAn_ne
      have hA_lt := remA_succ_lt hn_pos hAn_pos; nlinarith

/-- For `q₀ > 1` and every `n`, `0 < remB q₀ n`. -/
theorem remB_pos {q₀ : ℕ} (hq₀ : 1 < q₀) (n : ℕ) : 0 < remB q₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · exact remB_one_pos hq₀
    · by_cases hAz : remA q₀ n = 0
      · rw [remB_def, remTriple_succ_of_one_le q₀ hn_pos, ite_eq_left hAz]; exact ih
      · have hAn_pos : 0 < remA q₀ n := lt_of_le_of_ne (remA_nonneg q₀ n) (Ne.symm hAz)
        have hq_ge := one_le_nearestInt_div_of_lt hAn_pos (remA_lt_remB hq₀ hn_pos hAn_pos)
        rw [remB_succ_of_ne_zero hn_pos hAz]; nlinarith

/-- For `q₀ > 1`, `n ≥ 1`, and `remA q₀ n > 0`, `(denomQ q₀ n : ℤ) = nearestInt (B_n / A_n)`. -/
theorem intCast_denomQ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n) (hA : 0 < remA q₀ n) :
    (denomQ q₀ n : ℤ) = nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  rw [denomQ_def, ite_eq_right hn0, ite_eq_right hA.ne']
  have hq_ge := one_le_nearestInt_div_of_lt hA (remA_lt_remB hq₀ hn hA)
  exact Int.toNat_of_nonneg (by omega)

/-- For `q₀ > 1`, `n ≥ 1`, and `remA q₀ n > 0`, `1 ≤ denomQ q₀ n`. -/
theorem one_le_denomQ_of_remA_pos {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n) (hA : 0 < remA q₀ n) :
    1 ≤ denomQ q₀ n := by
  have hq_ge := one_le_nearestInt_div_of_lt hA (remA_lt_remB hq₀ hn hA)
  rw [← intCast_denomQ hq₀ hn hA] at hq_ge; exact_mod_cast hq_ge

/-- Strict increase `remB q₀ n < remB q₀ (n + 1)` when `n ≥ 1` and `remA q₀ n > 0` (`q₀ > 1`). -/
theorem remB_lt_succ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n) (hA : 0 < remA q₀ n) :
    remB q₀ n < remB q₀ (n + 1) := by
  have hq_ge : (1 : ℤ) ≤ (denomQ q₀ n : ℤ) := by
    exact_mod_cast one_le_denomQ_of_remA_pos hq₀ hn hA
  have hB : 0 < remB q₀ n := remB_pos hq₀ n
  rw [remB_succ_of_ne_zero hn hA.ne', ← intCast_denomQ hq₀ hn hA]; nlinarith

/-- Stepwise signed arctangent evolution
`μ_{n+1} * arctan (A_{n+1} / B_{n+1}) = arctan (A_n / B_n) - arctan (1 / q_n)` (`n ≥ 1`, `A_n > 0`).
-/
theorem remMu_mul_arctan_rem_succ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n) (hA : 0 < remA q₀ n) :
    (remMu q₀ n : ℝ) * Real.arctan ((remA q₀ (n + 1) : ℝ) / (remB q₀ (n + 1) : ℝ)) =
      Real.arctan ((remA q₀ n : ℝ) / (remB q₀ n : ℝ)) -
        Real.arctan (1 / (denomQ q₀ n : ℝ)) := by
  have hBn : 0 < (remB q₀ n : ℝ) := Int.cast_pos.mpr (remB_pos hq₀ n)
  have hqn_ge : 1 ≤ denomQ q₀ n := one_le_denomQ_of_remA_pos hq₀ hn hA
  have hqn : 0 < (denomQ q₀ n : ℝ) := by positivity
  have hAr : 0 < (remA q₀ n : ℝ) := Int.cast_pos.mpr hA
  have hbranch : -((remB q₀ n : ℝ) * (denomQ q₀ n : ℝ)) < (remA q₀ n : ℝ) := by
    nlinarith [mul_pos hBn hqn]
  rw [arctan_div_sub_arctan_one_div hBn hqn hbranch]
  set q := nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ))
  set d := q * remA q₀ n - remB q₀ n
  have hq_cast : (denomQ q₀ n : ℝ) = (q : ℝ) := by
    rw [← Int.cast_natCast, intCast_denomQ hq₀ hn hA]
  have hA_succ : remA q₀ (n + 1) = |d| := remA_succ_of_ne_zero hn hA.ne'
  have hB_succ : (remB q₀ (n + 1) : ℝ) = (q : ℝ) * (remB q₀ n : ℝ) + (remA q₀ n : ℝ) := by
    simpa [q] using congrArg (Int.cast (R := ℝ)) (remB_succ_of_ne_zero hn hA.ne')
  have hd_eq : (d : ℝ) = (q : ℝ) * (remA q₀ n : ℝ) - (remB q₀ n : ℝ) := by push_cast [d]; rfl
  have hmu : remMu q₀ n = Int.sign d := rfl
  rw [hmu, hA_succ, sign_mul_arctan_eq, ← mul_div_assoc, sign_mul_cast_abs, hd_eq, hB_succ,
    hq_cast]

/-- Partial signed Machin-like remainder identity for `n ≥ 1` while `A_1, …, A_{n-1} > 0`. -/
theorem pi_div_four_eq_signed_partial_rem {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : 1 ≤ n)
    (hpos : ∀ k, 1 ≤ k → k < n → 0 < remA q₀ k) :
    Real.pi / 4 =
      (startMult q₀ : ℝ) * Real.arctan (1 / (q₀ : ℝ)) +
        (∑ k ∈ Finset.Ico 1 n, (remDelta q₀ k : ℝ) * Real.arctan (1 / (denomQ q₀ k : ℝ))) +
        (remDelta q₀ n : ℝ) * Real.arctan ((remA q₀ n : ℝ) / (remB q₀ n : ℝ)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      have hfirst := pi_div_four_sub_startMult_mul_arctan hq₀
      have hterm :
          (remDelta q₀ 1 : ℝ) * Real.arctan ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)) =
            Real.arctan ((firstStepA q₀ (startMult q₀) : ℝ) /
              (firstStepB q₀ (startMult q₀) : ℝ)) := by
        rw [remDelta_one, remA_one, remB_one, sign_mul_arctan_eq, ← mul_div_assoc,
          sign_mul_cast_abs]
      linarith
    · have hprev := ih hn_pos (fun k hk1 hkn ↦ hpos k hk1 (Nat.lt_succ_of_lt hkn))
      have hAn : 0 < remA q₀ n := hpos n hn_pos (Nat.lt_succ_self n)
      have hstep := remMu_mul_arctan_rem_succ hq₀ hn_pos hAn
      have hdelta : (remDelta q₀ (n + 1) : ℝ) = (remDelta q₀ n : ℝ) * (remMu q₀ n : ℝ) := by
        exact_mod_cast remDelta_succ_of_ne_zero hn_pos hAn.ne'
      rw [Finset.sum_Ico_succ_top hn_pos, hprev, hdelta, mul_assoc, hstep]; ring

private lemma exists_remA_succ_zero_aux (q₀ : ℕ) : ∃ N : ℕ, remA q₀ (N + 1) = 0 :=
  exists_succ_eq_zero_of_strict_anti (remA_nonneg q₀)
    (fun n hn hle ↦ by
      rw [remA_def, remTriple_succ_of_one_le q₀ hn,
        ite_eq_left (le_antisymm hle (remA_nonneg q₀ n))])
    (fun _ hn hpos ↦ remA_succ_lt hn hpos)

/-- Length `N` of the signed Machin-like series (`0` for `q₀ ≤ 1`). -/
noncomputable def seriesLen (q₀ : ℕ) : ℕ :=
  if q₀ ≤ 1 then 0 else sInf {N : ℕ | remA q₀ (N + 1) = 0}

/-- Definitional unfolding of `seriesLen`. -/
theorem seriesLen_def (q₀ : ℕ) :
    seriesLen q₀ = if q₀ ≤ 1 then 0 else sInf {N : ℕ | remA q₀ (N + 1) = 0} := rfl

/-- For degenerate denominators `q₀ ≤ 1`, `seriesLen q₀ = 0`. -/
theorem seriesLen_of_le_one {q₀ : ℕ} (hq₀ : q₀ ≤ 1) : seriesLen q₀ = 0 := by
  rw [seriesLen_def, ite_eq_left hq₀]

/-- At `N = seriesLen q₀` (`q₀ > 1`), `remA q₀ (N + 1) = 0`. -/
theorem remA_seriesLen_succ {q₀ : ℕ} (hq₀ : 1 < q₀) : remA q₀ (seriesLen q₀ + 1) = 0 := by
  have hnot_le : ¬ q₀ ≤ 1 := by omega
  rw [seriesLen_def, ite_eq_right hnot_le]
  let s : Set ℕ := {N : ℕ | remA q₀ (N + 1) = 0}
  have hs : s.Nonempty := exists_remA_succ_zero_aux q₀
  exact Nat.sInf_mem hs

/-- For `q₀ > 1`, `1 ≤ seriesLen q₀`. -/
theorem one_le_seriesLen {q₀ : ℕ} (hq₀ : 1 < q₀) : 1 ≤ seriesLen q₀ := by
  by_contra hlt
  have hA1 := remA_seriesLen_succ hq₀
  rw [Nat.eq_zero_of_not_pos hlt, zero_add] at hA1
  exact (remA_one_pos hq₀).ne' hA1

/-- Every active signed numerator `remA q₀ n` (`1 ≤ n ≤ seriesLen q₀`, `q₀ > 1`) is positive. -/
theorem remA_pos_of_le_seriesLen {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ seriesLen q₀) : 0 < remA q₀ n := by
  set s : Set ℕ := {N : ℕ | remA q₀ (N + 1) = 0}
  have hnot_le : ¬ q₀ ≤ 1 := by omega
  have hlen : seriesLen q₀ = sInf s := by rw [seriesLen_def, ite_eq_right hnot_le]
  have hlt_inf : n - 1 < sInf s := by omega
  have hne : remA q₀ n ≠ 0 := fun hz ↦ hlt_inf.not_ge <| Nat.sInf_le <| by
    simpa [s, Set.mem_ofPred_eq, Nat.sub_add_cancel hn1] using hz
  exact lt_of_le_of_ne (remA_nonneg q₀ n) hne.symm

/-- Existence of `N ≥ 1` with `remA q₀ (N + 1) = 0` and `0 < remA q₀ k` for `1 ≤ k ≤ N`. -/
theorem exists_remA_succ_eq_zero {q₀ : ℕ} (hq₀ : 1 < q₀) :
    ∃ N ≥ 1, remA q₀ (N + 1) = 0 ∧ ∀ k, 1 ≤ k → k ≤ N → 0 < remA q₀ k :=
  ⟨seriesLen q₀, one_le_seriesLen hq₀, remA_seriesLen_succ hq₀,
    fun _ hk1 hkN ↦ remA_pos_of_le_seriesLen hq₀ hk1 hkN⟩

/-- Uniqueness characterization of `seriesLen q₀` (`q₀ > 1`). -/
theorem seriesLen_eq_iff {q₀ N : ℕ} (hq₀ : 1 < q₀) :
    seriesLen q₀ = N ↔
      1 ≤ N ∧ remA q₀ (N + 1) = 0 ∧ ∀ k, 1 ≤ k → k ≤ N → 0 < remA q₀ k := by
  refine ⟨?_, fun ⟨_, hzero, hpos⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨one_le_seriesLen hq₀, remA_seriesLen_succ hq₀,
      fun _ hk1 hkN ↦ remA_pos_of_le_seriesLen hq₀ hk1 hkN⟩
  · rcases lt_trichotomy (seriesLen q₀) N with hlt | heq | hgt
    · have := hpos (seriesLen q₀ + 1) (by omega) hlt; have := remA_seriesLen_succ hq₀; omega
    · exact heq
    · have := remA_pos_of_le_seriesLen hq₀ (Nat.le_add_left 1 N) hgt; omega

/-- Every active sign `remDelta q₀ n` (`1 ≤ n ≤ seriesLen q₀`, `q₀ > 1`) satisfies `|δ_n| = 1`. -/
theorem abs_remDelta_eq_one {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ seriesLen q₀) : |remDelta q₀ n| = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · exact abs_remDelta_one hq₀
    · have hAn : 0 < remA q₀ n := remA_pos_of_le_seriesLen hq₀ hn_pos (Nat.le_of_succ_le hnN)
      have hAn1 : 0 < remA q₀ (n + 1) := remA_pos_of_le_seriesLen hq₀ hn1 hnN
      rw [remDelta_succ_of_ne_zero hn_pos hAn.ne', abs_mul,
        ih hn_pos (Nat.le_of_succ_le hnN), one_mul]
      set d := nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ)) * remA q₀ n - remB q₀ n
      have hd_ne : d ≠ 0 := by
        rw [remA_succ_of_ne_zero hn_pos hAn.ne'] at hAn1; exact abs_pos.mp hAn1
      change |Int.sign d| = 1
      rcases lt_or_gt_of_ne hd_ne with hlt | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
      · rw [Int.sign_eq_one_of_pos hgt]; norm_num

/-- Every active sign `remDelta q₀ n` (`1 ≤ n ≤ seriesLen q₀`, `q₀ > 1`) equals `1` or `-1`. -/
theorem remDelta_eq_one_or_neg_one {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ seriesLen q₀) : remDelta q₀ n = 1 ∨ remDelta q₀ n = -1 :=
  abs_eq (by norm_num) |>.mp (abs_remDelta_eq_one hq₀ hn1 hnN)

/-- Geometric numerator decay `A_n ≤ A_1 / 2^(n - 1)` across `1 ≤ n ≤ seriesLen q₀ + 1` (`q₀ > 1`).
-/
theorem remA_le_div_two_pow {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ seriesLen q₀ + 1) :
    (remA q₀ n : ℝ) ≤ (remA q₀ 1 : ℝ) / 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · simp
    · have hhalf := remA_succ_le_half hn_pos (remA_pos_of_le_seriesLen hq₀ hn_pos (by omega))
      have hprev := ih hn_pos (by omega)
      rw [Nat.succ_sub hn_pos, pow_succ, ← div_div]
      linarith [div_le_div_of_nonneg_right hprev (by norm_num : (0 : ℝ) ≤ 2)]

/-- Main signed Machin-like identity
`π / 4 = m * arctan (1 / q₀) + ∑ n ∈ Icc 1 (seriesLen q₀), δ_n * arctan (1 / q_n)` (`q₀ > 1`). -/
theorem pi_div_four_eq_signed_machin {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.pi / 4 =
      (startMult q₀ : ℝ) * Real.arctan (1 / (q₀ : ℝ)) +
        ∑ n ∈ Finset.Icc 1 (seriesLen q₀),
          (remDelta q₀ n : ℝ) * Real.arctan (1 / (denomQ q₀ n : ℝ)) := by
  set N := seriesLen q₀
  have hpart := pi_div_four_eq_signed_partial_rem hq₀ (Nat.le_add_left 1 N)
    (fun k hk1 hklt ↦ remA_pos_of_le_seriesLen hq₀ hk1 (Nat.lt_succ_iff.mp hklt))
  rw [remA_seriesLen_succ hq₀, Int.cast_zero, zero_div, Real.arctan_zero, mul_zero,
    add_zero] at hpart
  exact hpart

/-- Bridge showing that `(signedWeight q₀, denomQ q₀)` satisfies `IsMachinFormula` for `q₀ > 1`. -/
theorem isMachinFormula_signed {q₀ : ℕ} (hq₀ : 1 < q₀) :
    IsMachinFormula (seriesLen q₀) (signedWeight q₀) (denomQ q₀) := by
  rw [isMachinFormula_iff]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rcases k.eq_zero_or_pos with rfl | hk_pos
    · rw [denomQ_zero]; omega
    · exact one_le_denomQ_of_remA_pos hq₀ hk_pos (remA_pos_of_le_seriesLen hq₀ hk_pos hk)
  · rw [pi_div_four_eq_signed_machin hq₀,
      Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ (seriesLen q₀))]
    simp only [signedWeight_zero, Int.cast_natCast, denomQ_zero]
    congr 1
    change (∑ x ∈ Finset.Ico 1 (seriesLen q₀ + 1), _) = _
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [signedWeight_of_pos q₀ (by have := (Finset.mem_Ico.mp hk).1; omega)]

/-- Bridge to `Real.IsMachinRelation` on `Fin (seriesLen q₀ + 1)` for `q₀ > 1`. -/
theorem isMachinRelation_signed {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.IsMachinRelation (fun i : Fin (seriesLen q₀ + 1) ↦ signedWeight q₀ i)
      (fun i : Fin (seriesLen q₀ + 1) ↦ denomQ q₀ i) :=
  (isMachinFormula_iff_isMachinRelation _ _ _).mp (isMachinFormula_signed hq₀)

/-! ### Sections 4.3.1–4.3.2: Second-term lower bound and doubly exponential denominator growth -/

/-- Double-arctangent identity
`2 * arctan (A_1 / B_1) = arctan ((2 * (A_1 / B_1)) / (1 - (A_1 / B_1)^2))` (`q₀ > 1`). -/
theorem two_mul_arctan_remA_one_div_remB_one {q₀ : ℕ} (hq₀ : 1 < q₀) :
    2 * Real.arctan ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)) =
      Real.arctan ((2 * ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ))) /
        (1 - ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)) ^ 2)) := by
  set t := (remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)
  have ht_pos : 0 < t := div_pos (Int.cast_pos.mpr (remA_one_pos hq₀))
    (Int.cast_pos.mpr (remB_one_pos hq₀))
  have ht_lt_one : t < 1 := (div_lt_one (Int.cast_pos.mpr (remB_one_pos hq₀))).mpr
    (by exact_mod_cast remA_lt_remB hq₀ le_rfl (remA_one_pos hq₀))
  calc
    2 * Real.arctan t = Real.arctan t + Real.arctan t := two_mul _
    _ = Real.arctan ((t + t) / (1 - t * t)) := Real.arctan_add (by nlinarith)
    _ = Real.arctan ((2 * t) / (1 - t ^ 2)) := by congr 1; ring

/-- Upper bound `2 * arctan (A_1 / B_1) ≤ arctan (1 / q₀)` (`q₀ > 1`). -/
theorem two_mul_arctan_remA_one_div_remB_one_le {q₀ : ℕ} (hq₀ : 1 < q₀) :
    2 * Real.arctan ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)) ≤ Real.arctan (1 / (q₀ : ℝ)) := by
  linarith [arctan_remA_one_div_remB_one_le_half hq₀]

/-- Counterexample showing that the literal `B_2` denominator in
`2 * arctan (A_1 / B_2) = arctan ((2 * (A_1 / B_1)) / (1 - (A_1 / B_1)^2))` fails at `q₀ = 5 > 1`.
-/
theorem not_two_mul_arctan_remA_one_div_remB_two_eq :
    ¬ ∀ q₀ : ℕ, 1 < q₀ →
        2 * Real.arctan ((remA q₀ 1 : ℝ) / (remB q₀ 2 : ℝ)) =
          Real.arctan ((2 * ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ))) /
            (1 - ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)) ^ 2)) := by
  intro h
  have h5 : (1 : ℕ) < 5 := by norm_num
  have heq := h 5 h5
  rw [← two_mul_arctan_remA_one_div_remB_one h5] at heq
  have hdiv_lt : (remA 5 1 : ℝ) / (remB 5 2 : ℝ) < (remA 5 1 : ℝ) / (remB 5 1 : ℝ) :=
    div_lt_div_of_pos_left (Int.cast_pos.mpr (remA_one_pos h5))
      (Int.cast_pos.mpr (remB_one_pos h5))
      (by exact_mod_cast remB_lt_succ h5 le_rfl (remA_one_pos h5))
  linarith [Real.arctan_strictMono hdiv_lt]

/-- Rational inequality `2 * A_1 / B_1 ≤ (1 / q₀) * (1 - (A_1 / B_1)^2)` (`q₀ > 1`). -/
theorem two_mul_remA_one_div_remB_one_le {q₀ : ℕ} (hq₀ : 1 < q₀) :
    2 * (remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ) ≤
      (1 / (q₀ : ℝ)) * (1 - ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)) ^ 2) := by
  set t := (remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)
  have ht_pos : 0 < t := div_pos (Int.cast_pos.mpr (remA_one_pos hq₀))
    (Int.cast_pos.mpr (remB_one_pos hq₀))
  have ht_lt_one : t < 1 := (div_lt_one (Int.cast_pos.mpr (remB_one_pos hq₀))).mpr
    (by exact_mod_cast remA_lt_remB hq₀ le_rfl (remA_one_pos hq₀))
  have hatan_le : Real.arctan ((2 * t) / (1 - t ^ 2)) ≤ Real.arctan (1 / (q₀ : ℝ)) := by
    rw [← two_mul_arctan_remA_one_div_remB_one hq₀]
    exact two_mul_arctan_remA_one_div_remB_one_le hq₀
  have hmul := (div_le_iff₀ (by nlinarith : 0 < 1 - t ^ 2)).mp
    (Real.arctan_strictMono.le_iff_le.mp hatan_le)
  rwa [mul_div_assoc]

/-- Strict reciprocal lower bound `2 * q₀ < B_1 / A_1` (`q₀ > 1`). -/
theorem two_mul_lt_remB_one_div_remA_one {q₀ : ℕ} (hq₀ : 1 < q₀) :
    2 * (q₀ : ℝ) < (remB q₀ 1 : ℝ) / (remA q₀ 1 : ℝ) := by
  have hA1 : 0 < (remA q₀ 1 : ℝ) := Int.cast_pos.mpr (remA_one_pos hq₀)
  have hB1 : 0 < (remB q₀ 1 : ℝ) := Int.cast_pos.mpr (remB_one_pos hq₀)
  have hq_pos : 0 < (q₀ : ℝ) := by positivity
  have hsq_pos : 0 < ((remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ)) ^ 2 := sq_pos_of_pos (div_pos hA1 hB1)
  have hlt : 2 * (remA q₀ 1 : ℝ) / (remB q₀ 1 : ℝ) < 1 / (q₀ : ℝ) :=
    (two_mul_remA_one_div_remB_one_le hq₀).trans_lt
      (mul_lt_of_lt_one_right (one_div_pos.mpr hq_pos) (by linarith))
  rw [div_lt_div_iff₀ hB1 hq_pos] at hlt
  exact (lt_div_iff₀ hA1).mpr (by linarith)

/-- Second-term denominator doubling bound `2 * q₀ ≤ denomQ q₀ 1` for `q₀ > 1`. -/
theorem two_mul_le_denomQ_one {q₀ : ℕ} (hq₀ : 1 < q₀) : 2 * q₀ ≤ denomQ q₀ 1 := by
  have hq1_cast : (denomQ q₀ 1 : ℝ) =
      (nearestInt ((remB q₀ 1 : ℝ) / (remA q₀ 1 : ℝ)) : ℝ) := by
    rw [← Int.cast_natCast, intCast_denomQ hq₀ le_rfl (remA_one_pos hq₀)]
  have hgt : 2 * (q₀ : ℝ) - 1 / 2 < (denomQ q₀ 1 : ℝ) := by
    linarith [two_mul_lt_remB_one_div_remA_one hq₀,
      sub_half_lt_nearestInt ((remB q₀ 1 : ℝ) / (remA q₀ 1 : ℝ))]
  by_contra hnot_le
  have hreal_le : (denomQ q₀ 1 : ℝ) + 1 ≤ 2 * (q₀ : ℝ) := by
    exact_mod_cast (by omega : denomQ q₀ 1 + 1 ≤ 2 * q₀)
  linarith

/-- Strict inequality `q₀ < denomQ q₀ 1` between the first two denominators (`q₀ > 1`). -/
theorem lt_denomQ_one {q₀ : ℕ} (hq₀ : 1 < q₀) : q₀ < denomQ q₀ 1 := by
  have := two_mul_le_denomQ_one hq₀; omega

/-- For `q₀ > 1`, the second-term denominator satisfies `1 < denomQ q₀ 1`. -/
theorem one_lt_denomQ_one {q₀ : ℕ} (hq₀ : 1 < q₀) : 1 < denomQ q₀ 1 :=
  hq₀.trans (lt_denomQ_one hq₀)

/-- Strict quadratic step growth `q_n^2 < q_{n+1}` for all `1 ≤ n < seriesLen q₀` (`q₀ > 1`). -/
theorem denomQ_sq_lt_succ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n < seriesLen q₀) : denomQ q₀ n ^ 2 < denomQ q₀ (n + 1) := by
  have hAn : 0 < remA q₀ n := remA_pos_of_le_seriesLen hq₀ hn1 hnN.le
  have hAn1 : 0 < remA q₀ (n + 1) := remA_pos_of_le_seriesLen hq₀ (by omega) hnN
  set An := (remA q₀ n : ℝ)
  set Bn := (remB q₀ n : ℝ)
  set An1 := (remA q₀ (n + 1) : ℝ)
  set Bn1 := (remB q₀ (n + 1) : ℝ)
  set qn := (denomQ q₀ n : ℝ)
  set qn1 := (denomQ q₀ (n + 1) : ℝ)
  have hAn_pos : 0 < An := Int.cast_pos.mpr hAn
  have hAn1_pos : 0 < An1 := Int.cast_pos.mpr hAn1
  have hBn1_pos : 0 < Bn1 := Int.cast_pos.mpr (remB_pos hq₀ (n + 1))
  have hqn_nonneg : 0 ≤ qn := Nat.cast_nonneg _
  have hqn_cast : qn = (nearestInt (Bn / An) : ℝ) := by
    dsimp only [qn]; rw [← Int.cast_natCast, intCast_denomQ hq₀ hn1 hAn]
  have hqn1_cast : qn1 = (nearestInt (Bn1 / An1) : ℝ) := by
    dsimp only [qn1]; rw [← Int.cast_natCast, intCast_denomQ hq₀ (by omega) hAn1]
  have hB_succ : Bn1 = qn * Bn + An := by
    have hint := remB_succ_of_ne_zero hn1 hAn.ne'
    rw [← intCast_denomQ hq₀ hn1 hAn] at hint
    have hreal := congrArg (Int.cast (R := ℝ)) hint
    simpa [Bn1, qn, Bn, An] using hreal
  have hdiv_ge : 2 * qn * (Bn / An) + 2 ≤ Bn1 / An1 := by
    have hstep1 : Bn1 / (An / 2) ≤ Bn1 / An1 :=
      div_le_div_of_nonneg_left hBn1_pos.le hAn1_pos (remA_succ_le_half hn1 hAn)
    have hstep2 : Bn1 / (An / 2) = 2 * qn * (Bn / An) + 2 := by rw [hB_succ]; field_simp
    linarith
  have hqn_upper : qn - 1 / 2 ≤ Bn / An := by
    linarith [nearestInt_le_add_half (Bn / An), hqn_cast]
  have hmul_ge : 2 * qn * (qn - 1 / 2) ≤ 2 * qn * (Bn / An) :=
    mul_le_mul_of_nonneg_left hqn_upper (by positivity)
  have hqn1_lower : Bn1 / An1 - 1 / 2 < qn1 := by
    rw [hqn1_cast]; exact sub_half_lt_nearestInt (Bn1 / An1)
  have hsq_lt_real : ((denomQ q₀ n ^ 2 : ℕ) : ℝ) < (denomQ q₀ (n + 1) : ℝ) := by
    rw [Nat.cast_pow]; change qn ^ 2 < qn1
    nlinarith [sq_nonneg (qn - 1 / 2)]
  exact Nat.cast_lt.mp hsq_lt_real

/-- Every active denominator `denomQ q₀ n` (`0 ≤ n ≤ seriesLen q₀`, `q₀ > 1`) strictly exceeds `1`.
-/
theorem one_lt_denomQ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn : n ≤ seriesLen q₀) :
    1 < denomQ q₀ n := by
  induction n with
  | zero => rw [denomQ_zero]; exact hq₀
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · exact one_lt_denomQ_one hq₀
    · have hprev := ih (Nat.le_of_succ_le hn)
      have h1_lt_sq : 1 < denomQ q₀ n ^ 2 := by nlinarith
      exact h1_lt_sq.trans (denomQ_sq_lt_succ hq₀ hn_pos hn)

/-- Strict monotonicity `denomQ q₀ j < denomQ q₀ k` across `0 ≤ j < k ≤ seriesLen q₀` (`q₀ > 1`).
-/
theorem denomQ_lt_of_lt {q₀ j k : ℕ} (hq₀ : 1 < q₀) (hjk : j < k)
    (hk : k ≤ seriesLen q₀) : denomQ q₀ j < denomQ q₀ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hstep : denomQ q₀ k < denomQ q₀ (k + 1) := by
      rcases k.eq_zero_or_pos with rfl | hk_pos
      · rw [denomQ_zero]; exact lt_denomQ_one hq₀
      · have hgt1 := one_lt_denomQ hq₀ (Nat.le_of_succ_le hk)
        have hle_sq : denomQ q₀ k ≤ denomQ q₀ k ^ 2 := by nlinarith
        exact hle_sq.trans_lt (denomQ_sq_lt_succ hq₀ hk_pos hk)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj_lt | rfl
    · exact (ih hj_lt (Nat.le_of_succ_le hk)).trans hstep
    · exact hstep

/-- Doubly exponential denominator lower bound `q_1^(2^(n - 1)) < q_n` for all
`2 ≤ n ≤ seriesLen q₀` (`q₀ > 1`). -/
theorem denomQ_one_pow_two_pow_lt_denomQ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn2 : 2 ≤ n)
    (hnN : n ≤ seriesLen q₀) :
    denomQ q₀ 1 ^ (2 ^ (n - 1)) < denomQ q₀ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
  induction m with
  | zero => simpa using denomQ_sq_lt_succ hq₀ le_rfl hnN
  | succ m ih =>
    have hm_lt : 2 + m < seriesLen q₀ := by omega
    have hprev := ih (by omega) hm_lt.le
    have hsq_prev : (denomQ q₀ 1 ^ (2 ^ (2 + m - 1))) ^ 2 < denomQ q₀ (2 + m) ^ 2 :=
      Nat.pow_lt_pow_left hprev (by norm_num)
    have hsq_step := denomQ_sq_lt_succ hq₀ (by omega) hm_lt
    have hexp : 2 + (m + 1) - 1 = (2 + m - 1) + 1 := by omega
    have hidx : 2 + (m + 1) = 2 + m + 1 := by omega
    rw [hexp, pow_succ, pow_mul, hidx]
    exact hsq_prev.trans hsq_step

end Papers.arxiv_2403_09654
