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

public import Papers.arxiv_2403_09654.SignedSeries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# Partial Machin-Like Series, Precision Guarantees, and Executable Integer Algorithm

This module formalizes the truncated Machin-like series error analysis, Maclaurin polynomial
approximation guarantees, executable pure-integer recurrence algorithm, and validated concrete
Machin-like identities from Sections 5 and 6 of Oleg S. Alferov, *A Rapidly Converging Machin-like
Formula for $\pi$* (`arXiv:2403.09654v1`), together with the companion implementation
`machin-partial.py`, under standard Lean axioms.

Rewriting the signed Machin-like series in terms of signed unit-fraction arctangents `X_n`, any
truncation index `n ≥ 1` with `1 / q_n < ε₁ < 1` satisfies doubly exponential and geometric decay
`|X_{n+k}| < ε₁^(2^k) ≤ ε₁^(k + 1)` and tail bound `ε_{\mathrm{tail}} < ε₁ / (1 - ε₁)`.
Approximating each retained arctangent by a Maclaurin polynomial within
`ε₂ = ε₁ / ((1 - ε₁)(m + n - 1))` yields total error strictly below `2 * ε₁ / (1 - ε₁)`, which
equals the target precision `ε > 0` at `ε₁ = ε / (2 + ε)`. We then formalize the exact integer
division rounding and recurrence loops of `machin-partial.py`, prove their equivalence with the
analytical signed series for every `q₀ > 1`, and derive the complete Machin-like identities for
`q₀ = 5, 7, 8, 9, 10` as well as the verified initial prefix for `q₀ = 28`.

## Main declarations

* `Papers.arxiv_2403_09654.machinTermX`,
  `Papers.arxiv_2403_09654.pi_div_four_eq_sum_machinTermX`,
  `Papers.arxiv_2403_09654.abs_machinTermX_add_lt_pow_two_pow`,
  `Papers.arxiv_2403_09654.abs_machinTermX_add_lt_pow`: signed unit-fraction arctangent terms
  `X_n`, full sum identity for `π / 4`, and doubly-exponential / geometric termwise bounds.
* `Papers.arxiv_2403_09654.tailError`,
  `Papers.arxiv_2403_09654.tailError_eq_abs_pi_div_four_sub`,
  `Papers.arxiv_2403_09654.tailError_lt_div_one_sub`,
  `Papers.arxiv_2403_09654.tailError_lt_div_one_sub_of_lt`: truncation tail error and geometric
  upper bound `ε₁ / (1 - ε₁)`.
* `Papers.arxiv_2403_09654.partialPrecisionEps1`,
  `Papers.arxiv_2403_09654.maclaurinTermBudget`,
  `Papers.arxiv_2403_09654.partialPiDivFourApprox`,
  `Papers.arxiv_2403_09654.exists_maclaurin_order_lt`,
  `Papers.arxiv_2403_09654.abs_pi_div_four_sub_partialPiDivFourApprox_lt`,
  `Papers.arxiv_2403_09654.two_mul_partialPrecisionEps1_div_one_sub`,
  `Papers.arxiv_2403_09654.abs_pi_div_four_sub_partialPiDivFourApprox_lt_eps`,
  `Papers.arxiv_2403_09654.abs_pi_div_four_sub_partialPiDivFourApprox_le_eps`,
  `Papers.arxiv_2403_09654.exists_partialPiDivFourApprox_lt_eps`: Maclaurin truncation budget,
  concrete rational approximation to `π / 4`, and unconditional `ε`-precision theorems.
* `Papers.arxiv_2403_09654.pyRoundDiv`, `Papers.arxiv_2403_09654.pyRoundDiv_eq_nearestInt`,
  `Papers.arxiv_2403_09654.pyStartLoop`, `Papers.arxiv_2403_09654.pyStartSearch`,
  `Papers.arxiv_2403_09654.pyHigherTerms`, `Papers.arxiv_2403_09654.pyMachinSeries`,
  `Papers.arxiv_2403_09654.pyMachinSeries_fst`,
  `Papers.arxiv_2403_09654.pyMachinSeries_snd_length`,
  `Papers.arxiv_2403_09654.pyMachinSeries_snd_getElem?`,
  `Papers.arxiv_2403_09654.pi_div_four_eq_pyMachinSeries`: computable pure-integer rounding and
  Machin-series generation algorithm and its equivalence with the analytical specification.
* `Papers.arxiv_2403_09654.pyMachinSeries_five`,
  `Papers.arxiv_2403_09654.pyMachinSeries_seven`,
  `Papers.arxiv_2403_09654.pyMachinSeries_eight`,
  `Papers.arxiv_2403_09654.pyMachinSeries_nine`,
  `Papers.arxiv_2403_09654.pyMachinSeries_ten`,
  `Papers.arxiv_2403_09654.pi_div_four_eq_alferov_five`,
  `Papers.arxiv_2403_09654.pi_div_four_eq_alferov_seven`,
  `Papers.arxiv_2403_09654.pi_div_four_eq_alferov_eight`,
  `Papers.arxiv_2403_09654.pi_div_four_eq_alferov_nine`,
  `Papers.arxiv_2403_09654.pi_div_four_eq_alferov_ten`,
  `Papers.arxiv_2403_09654.startMult_twenty_eight`,
  `Papers.arxiv_2403_09654.pyHigherTerms_twenty_eight_five`: validated numerical outputs and
  exact Machin-like identities for `q₀ = 5, 7, 8, 9, 10` and `q₀ = 28`.

## Source correspondence

* `rapid.tex`, Section 5 (lines 606–676):
  - Eq. (28) (`\mlabel{machin-x}`, lines 618–621): `machinTermX`, `machinTermX_zero`,
    `machinTermX_of_pos`, `pi_div_four_eq_sum_machinTermX`.
  - Lines 623–634 (termwise decay bounds): `one_div_denomQ_add_lt_pow_two_pow`,
    `abs_machinTermX_add_lt_pow_two_pow`, `abs_machinTermX_add_lt_pow`.
  - Lines 636–641 (tail error bound): `tailError`, `tailError_eq_abs_pi_div_four_sub`,
    `tailError_lt_div_one_sub`, `tailError_lt_div_one_sub_of_lt`.
  - Lines 643–661 (Maclaurin term budget `ε₂` and total error `2 * ε₁ / (1 - ε₁)`):
    `maclaurinTermBudget`, `partialPiDivFourApprox`, `exists_maclaurin_order_lt`,
    `abs_pi_div_four_sub_partialPiDivFourApprox_lt`.
  - Eq. (29) (`\mlabel{partial-precision}`, lines 663–675): `partialPrecisionEps1`,
    `two_mul_partialPrecisionEps1_div_one_sub`,
    `abs_pi_div_four_sub_partialPiDivFourApprox_lt_eps`,
    `abs_pi_div_four_sub_partialPiDivFourApprox_le_eps`,
    `exists_partialPiDivFourApprox_lt_eps`, `exists_pi_sub_four_mul_partialApprox_lt_eps`.
* `rapid.tex`, Section 6 (lines 684–992) and
  `machin-partial.py`:
  - `machin-partial.py` lines 14–69 (`rapid.tex` lines 711–766): `pyRoundDiv`,
    `pyRoundDiv_eq_nearestInt`, `pyStartLoop`, `pyStartSearch`, `pyStartSearch_eq`,
    `pyHigherTerms`, `pyHigherTerms_prefix_eq`, `pyMachinSeries`, `pyMachinSeries_fst`,
    `pyMachinSeries_snd_length`, `pyMachinSeries_snd_getElem?`, `pi_div_four_eq_pyMachinSeries`,
    `tailError_succ_lt_of_lg_gt`.
  - `rapid.tex` lines 800–807 (`q₀ = 5`): `pyMachinSeries_five`, `pi_div_four_eq_alferov_five`.
  - `rapid.tex` lines 813–838 (`q₀ = 7`): `pyMachinSeries_seven`, `pi_div_four_eq_alferov_seven`.
  - `rapid.tex` lines 841–876 (`q₀ = 8`): `pyMachinSeries_eight`, `pi_div_four_eq_alferov_eight`.
  - `rapid.tex` lines 878–893 (`q₀ = 9`): `pyMachinSeries_nine`, `pi_div_four_eq_alferov_nine`.
  - `rapid.tex` lines 896–915 (`q₀ = 10`): `pyMachinSeries_ten`, `pi_div_four_eq_alferov_ten`.
  - `rapid.tex` lines 917–935 (`q₀ = 28`): `startMult_twenty_eight`,
    `pyHigherTerms_twenty_eight_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_09654

/-! ### Section 5: Signed unit-fraction terms, tail bounds, and Maclaurin precision -/

/-- Signed unit-fraction arctangent term `X_n` of the Machin-like series for `q₀`, equal to
`arctan (1 / q₀)` at `n = 0` and `δ_n * arctan (1 / q_n)` for `n ≥ 1`. -/
noncomputable def machinTermX (q₀ n : ℕ) : ℝ :=
  if n = 0 then Real.arctan (1 / (q₀ : ℝ))
  else (remDelta q₀ n : ℝ) * Real.arctan (1 / (denomQ q₀ n : ℝ))

/-- Definitional unfolding of `machinTermX`. -/
theorem machinTermX_def (q₀ n : ℕ) :
    machinTermX q₀ n =
      if n = 0 then Real.arctan (1 / (q₀ : ℝ))
      else (remDelta q₀ n : ℝ) * Real.arctan (1 / (denomQ q₀ n : ℝ)) :=
  rfl

/-- Initial term `machinTermX q₀ 0 = arctan (1 / q₀)`. -/
@[simp, grind =]
theorem machinTermX_zero (q₀ : ℕ) : machinTermX q₀ 0 = Real.arctan (1 / (q₀ : ℝ)) := rfl

/-- At positive indices `n > 0`, `machinTermX q₀ n = δ_n * arctan (1 / q_n)`. -/
@[simp]
theorem machinTermX_of_pos (q₀ : ℕ) {n : ℕ} (hn : 0 < n) :
    machinTermX q₀ n = (remDelta q₀ n : ℝ) * Real.arctan (1 / (denomQ q₀ n : ℝ)) := by
  rw [machinTermX_def, ite_eq_right hn.ne']

/-- Uniform expression `machinTermX q₀ n = δ_n * arctan (1 / q_n)` for all `n : ℕ`. -/
theorem machinTermX_eq_remDelta_mul_arctan (q₀ n : ℕ) :
    machinTermX q₀ n = (remDelta q₀ n : ℝ) * Real.arctan (1 / (denomQ q₀ n : ℝ)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact machinTermX_of_pos q₀ hn

/-- Signed Machin-like identity rewritten in terms of `machinTermX`:
`π / 4 = m * X_0 + ∑ n ∈ Icc 1 N, X_n` for `q₀ > 1`. -/
theorem pi_div_four_eq_sum_machinTermX {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.pi / 4 =
      (startMult q₀ : ℝ) * machinTermX q₀ 0 +
        ∑ n ∈ Finset.Icc 1 (seriesLen q₀), machinTermX q₀ n := by
  rw [pi_div_four_eq_signed_machin hq₀, machinTermX_zero]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  exact (machinTermX_of_pos q₀ hn_pos).symm

/-- Every active term `machinTermX q₀ n` (`n ≤ seriesLen q₀`, `q₀ > 1`) has magnitude
`arctan (1 / denomQ q₀ n)`. -/
theorem abs_machinTermX {q₀ n : ℕ} (hq₀ : 1 < q₀) (hnN : n ≤ seriesLen q₀) :
    |machinTermX q₀ n| = Real.arctan (1 / (denomQ q₀ n : ℝ)) := by
  have hqn_gt : 1 < denomQ q₀ n := one_lt_denomQ hq₀ hnN
  have hatan_pos : 0 < Real.arctan (1 / (denomQ q₀ n : ℝ)) :=
    Real.arctan_pos.mpr (one_div_pos.mpr (by positivity))
  rcases n.eq_zero_or_pos with rfl | hn_pos
  · rw [denomQ_zero] at hatan_pos ⊢
    rw [machinTermX_zero, abs_of_pos hatan_pos]
  · rw [machinTermX_of_pos q₀ hn_pos, abs_mul, ← Int.cast_abs,
      abs_remDelta_eq_one hq₀ hn_pos hnN, Int.cast_one, one_mul, abs_of_pos hatan_pos]

/-- Strict reciprocal upper bound `|X_n| < 1 / q_n` for every active term (`n ≤ seriesLen q₀`,
`q₀ > 1`). -/
theorem abs_machinTermX_lt_one_div {q₀ n : ℕ} (hq₀ : 1 < q₀) (hnN : n ≤ seriesLen q₀) :
    |machinTermX q₀ n| < 1 / (denomQ q₀ n : ℝ) := by
  rw [abs_machinTermX hq₀ hnN]
  have hqn_gt : (1 : ℝ) < (denomQ q₀ n : ℝ) := by exact_mod_cast one_lt_denomQ hq₀ hnN
  have hmem : 1 / (denomQ q₀ n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hqn_gt⟩
  exact arctan_lt_self_of_mem_Ioo hmem

/-- Doubly exponential reciprocal decay `1 / q_{n+k} < ε₁^(2^k)` whenever `1 ≤ n`,
`n + k ≤ seriesLen q₀`, and `1 / q_n < ε₁` (`q₀ > 1`). -/
theorem one_div_denomQ_add_lt_pow_two_pow {q₀ n k : ℕ} {ε₁ : ℝ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnk : n + k ≤ seriesLen q₀) (hqn : 1 / (denomQ q₀ n : ℝ) < ε₁) :
    1 / (denomQ q₀ (n + k) : ℝ) < ε₁ ^ (2 ^ k) := by
  induction k with
  | zero => simpa using hqn
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hnk)
    have hq_gt1 : 1 < denomQ q₀ (n + k) := one_lt_denomQ hq₀ (Nat.le_of_succ_le hnk)
    have hq_pos : (0 : ℝ) < (denomQ q₀ (n + k) : ℝ) := by positivity
    have hrec_pos : 0 < 1 / (denomQ q₀ (n + k) : ℝ) := one_div_pos.mpr hq_pos
    have hsq_lt : ((denomQ q₀ (n + k) : ℝ) ^ 2) < (denomQ q₀ (n + (k + 1)) : ℝ) := by
      have hnat := denomQ_sq_lt_succ hq₀ (by omega : 1 ≤ n + k) (by omega : n + k < seriesLen q₀)
      have hidx : n + k + 1 = n + (k + 1) := by omega
      rw [hidx] at hnat
      exact_mod_cast hnat
    have hstep1 : 1 / (denomQ q₀ (n + (k + 1)) : ℝ) < (1 / (denomQ q₀ (n + k) : ℝ)) ^ 2 := by
      rw [one_div_pow]
      exact one_div_lt_one_div_of_lt (sq_pos_of_pos hq_pos) hsq_lt
    have hstep2 : (1 / (denomQ q₀ (n + k) : ℝ)) ^ 2 < (ε₁ ^ (2 ^ k)) ^ 2 :=
      pow_lt_pow_left₀ hprev hrec_pos.le (by norm_num)
    have hexp : (ε₁ ^ (2 ^ k)) ^ 2 = ε₁ ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    exact hstep1.trans (hstep2.trans_eq hexp)

/-- Doubly exponential termwise bound `|X_{n+k}| < ε₁^(2^k)` for `1 ≤ n`,
`n + k ≤ seriesLen q₀`, and `1 / q_n < ε₁` (`q₀ > 1`). -/
theorem abs_machinTermX_add_lt_pow_two_pow {q₀ n k : ℕ} {ε₁ : ℝ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnk : n + k ≤ seriesLen q₀) (hqn : 1 / (denomQ q₀ n : ℝ) < ε₁) :
    |machinTermX q₀ (n + k)| < ε₁ ^ (2 ^ k) :=
  (abs_machinTermX_lt_one_div hq₀ hnk).trans (one_div_denomQ_add_lt_pow_two_pow hq₀ hn1 hnk hqn)

private lemma add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- Geometric termwise bound `|X_{n+k}| < ε₁^(k + 1)` whenever `1 ≤ n`, `n + k ≤ seriesLen q₀`,
`0 < ε₁ < 1`, and `1 / q_n < ε₁` (`q₀ > 1`). -/
theorem abs_machinTermX_add_lt_pow {q₀ n k : ℕ} {ε₁ : ℝ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnk : n + k ≤ seriesLen q₀) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hqn : 1 / (denomQ q₀ n : ℝ) < ε₁) :
    |machinTermX q₀ (n + k)| < ε₁ ^ (k + 1) := by
  refine (abs_machinTermX_add_lt_pow_two_pow hq₀ hn1 hnk hqn).trans_le ?_
  exact pow_le_pow_of_le_one hε₁.le hε₁_lt.le (add_one_le_two_pow k)

/-- Truncation tail error `ε_{\mathrm{tail}} = |∑ j ∈ Icc n (seriesLen q₀), X_j|` of omitting terms
from index `n` onward. -/
noncomputable def tailError (q₀ n : ℕ) : ℝ :=
  |∑ j ∈ Finset.Icc n (seriesLen q₀), machinTermX q₀ j|

/-- Definitional unfolding of `tailError`. -/
theorem tailError_def (q₀ n : ℕ) :
    tailError q₀ n = |∑ j ∈ Finset.Icc n (seriesLen q₀), machinTermX q₀ j| := rfl

/-- When `n > seriesLen q₀`, the tail sum is empty and `tailError q₀ n = 0`. -/
theorem tailError_of_gt {q₀ n : ℕ} (h : seriesLen q₀ < n) : tailError q₀ n = 0 := by
  rw [tailError_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]

private lemma finset_Icc_eq_Ico_succ (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- Representation of `tailError q₀ n` as the absolute difference between `π / 4` and the partial
Machin-like sum up to `X_{n-1}` for `1 ≤ n ≤ seriesLen q₀ + 1` (`q₀ > 1`). -/
theorem tailError_eq_abs_pi_div_four_sub {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ seriesLen q₀ + 1) :
    tailError q₀ n =
      |Real.pi / 4 -
        ((startMult q₀ : ℝ) * machinTermX q₀ 0 +
          ∑ j ∈ Finset.Ico 1 n, machinTermX q₀ j)| := by
  rw [tailError_def, pi_div_four_eq_sum_machinTermX hq₀, finset_Icc_eq_Ico_succ 1 (seriesLen q₀),
    ← Finset.sum_Ico_consecutive (machinTermX q₀) hn1 hnN,
    ← finset_Icc_eq_Ico_succ n (seriesLen q₀)]
  congr 1
  ring

private lemma sum_Icc_add_eq_sum_range (f : ℕ → ℝ) (n M : ℕ) :
    ∑ j ∈ Finset.Icc n (n + M), f j = ∑ k ∈ Finset.range (M + 1), f (n + k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [finset_Icc_eq_Ico_succ, ← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : n ≤ n + M + 1),
      ← finset_Icc_eq_Ico_succ, ih, Finset.sum_range_succ _ (M + 1), Nat.add_assoc]

private lemma one_sub_mul_sum_geom_succ (ε₁ : ℝ) (M : ℕ) :
    (1 - ε₁) * (∑ k ∈ Finset.range (M + 1), ε₁ ^ (k + 1)) = ε₁ - ε₁ ^ (M + 2) := by
  induction M with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
    ring
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hexp : M + 1 + 2 = (M + 1 + 1) + 1 := by omega
    rw [hexp, pow_succ]
    ring

/-- Geometric tail bound `tailError q₀ n < ε₁ / (1 - ε₁)` for `1 ≤ n`, `0 < ε₁ < 1`, and
`n ≤ seriesLen q₀ → 1 / q_n < ε₁` (`q₀ > 1`). -/
theorem tailError_lt_div_one_sub {q₀ n : ℕ} {ε₁ : ℝ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hqn : n ≤ seriesLen q₀ → 1 / (denomQ q₀ n : ℝ) < ε₁) :
    tailError q₀ n < ε₁ / (1 - ε₁) := by
  have h1_sub : 0 < 1 - ε₁ := sub_pos.mpr hε₁_lt
  rcases lt_or_ge (seriesLen q₀) n with hgt | hle
  · rw [tailError_of_gt hgt]
    exact div_pos hε₁ h1_sub
  · obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hle
    rw [tailError_def, hM]
    have htri : |∑ j ∈ Finset.Icc n (n + M), machinTermX q₀ j| ≤
        ∑ j ∈ Finset.Icc n (n + M), |machinTermX q₀ j| :=
      Finset.abs_sum_le_sum_abs _ _
    rw [sum_Icc_add_eq_sum_range (fun j ↦ |machinTermX q₀ j|)] at htri
    have hterm_lt : ∀ k ∈ Finset.range (M + 1),
        |machinTermX q₀ (n + k)| < ε₁ ^ (k + 1) := by
      intro k hk
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact abs_machinTermX_add_lt_pow hq₀ hn1 (by omega) hε₁ hε₁_lt (hqn hle)
    have hsum_lt : ∑ k ∈ Finset.range (M + 1), |machinTermX q₀ (n + k)| <
        ∑ k ∈ Finset.range (M + 1), ε₁ ^ (k + 1) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩ hterm_lt
    have hgeom_lt : ∑ k ∈ Finset.range (M + 1), ε₁ ^ (k + 1) < ε₁ / (1 - ε₁) := by
      rw [lt_div_iff₀ h1_sub, mul_comm, one_sub_mul_sum_geom_succ]
      linarith [pow_pos hε₁ (M + 2)]
    exact (htri.trans_lt hsum_lt).trans hgeom_lt

/-- Unconditional specialization `tailError q₀ n < ε₁ / (1 - ε₁)` when `1 ≤ n`, `0 < ε₁ < 1`, and
`1 / q_n < ε₁` (`q₀ > 1`). -/
theorem tailError_lt_div_one_sub_of_lt {q₀ n : ℕ} {ε₁ : ℝ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hqn : 1 / (denomQ q₀ n : ℝ) < ε₁) :
    tailError q₀ n < ε₁ / (1 - ε₁) :=
  tailError_lt_div_one_sub hq₀ hn1 hε₁ hε₁_lt (fun _ ↦ hqn)

/-- Auxiliary precision parameter `ε₁ = ε / (2 + ε)` chosen for a target total error `ε`. -/
noncomputable def partialPrecisionEps1 (ε : ℝ) : ℝ := ε / (2 + ε)

/-- Definitional unfolding of `partialPrecisionEps1`. -/
theorem partialPrecisionEps1_def (ε : ℝ) : partialPrecisionEps1 ε = ε / (2 + ε) := rfl

/-- Per-term Maclaurin error budget `ε₂ = ε₁ / ((1 - ε₁)(m + n - 1))`. -/
noncomputable def maclaurinTermBudget (ε₁ : ℝ) (m n : ℕ) : ℝ :=
  ε₁ / ((1 - ε₁) * ((m + n - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `maclaurinTermBudget`. -/
theorem maclaurinTermBudget_def (ε₁ : ℝ) (m n : ℕ) :
    maclaurinTermBudget ε₁ m n = ε₁ / ((1 - ε₁) * ((m + n - 1 : ℕ) : ℝ)) := rfl

/-- Positivity of `maclaurinTermBudget ε₁ m n` when `0 < ε₁ < 1` and `1 < m + n`. -/
theorem maclaurinTermBudget_pos {ε₁ : ℝ} {m n : ℕ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hmn : 1 < m + n) : 0 < maclaurinTermBudget ε₁ m n := by
  rw [maclaurinTermBudget_def]
  have hpos_nat : 0 < m + n - 1 := by omega
  have h1_sub : 0 < 1 - ε₁ := sub_pos.mpr hε₁_lt
  positivity

/-- Concrete rational approximation to `π / 4` obtained by evaluating degree-`(2 * K i + 1)`
Maclaurin polynomials on the first `n` unit-fraction arctangent terms of the signed Machin-like
series for `q₀`. -/
noncomputable def partialPiDivFourApprox (q₀ n : ℕ) (K : ℕ → ℕ) : ℝ :=
  (startMult q₀ : ℝ) * arctanMaclaurinPoly (K 0) (1 / (q₀ : ℝ)) +
    ∑ i ∈ Finset.Ico 1 n,
      (remDelta q₀ i : ℝ) * arctanMaclaurinPoly (K i) (1 / (denomQ q₀ i : ℝ))

/-- Definitional unfolding of `partialPiDivFourApprox`. -/
theorem partialPiDivFourApprox_def (q₀ n : ℕ) (K : ℕ → ℕ) :
    partialPiDivFourApprox q₀ n K =
      (startMult q₀ : ℝ) * arctanMaclaurinPoly (K 0) (1 / (q₀ : ℝ)) +
        ∑ i ∈ Finset.Ico 1 n,
          (remDelta q₀ i : ℝ) * arctanMaclaurinPoly (K i) (1 / (denomQ q₀ i : ℝ)) :=
  rfl

/-- For every denominator `q > 1` and error tolerance `ε₂ > 0`, there exists a Maclaurin order `K`
satisfying `1 / ((2 * K + 3) * q^(2 * K + 3)) < ε₂`. -/
theorem exists_maclaurin_order_lt {q : ℕ} {ε₂ : ℝ} (hq : 1 < q) (hε₂ : 0 < ε₂) :
    ∃ K : ℕ, 1 / ((2 * (K : ℝ) + 3) * (q : ℝ) ^ (2 * K + 3)) < ε₂ := by
  let K : ℕ := ⌈1 / ε₂⌉₊
  refine ⟨K, ?_⟩
  have hK_ge : 1 / ε₂ ≤ (K : ℝ) := Nat.le_ceil (1 / ε₂)
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpow_gt : (1 : ℝ) < (q : ℝ) ^ (2 * K + 3) := one_lt_pow₀ hq_gt (by omega)
  have hden_gt : 1 / ε₂ < (2 * (K : ℝ) + 3) * (q : ℝ) ^ (2 * K + 3) := by
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hlin : (K : ℝ) < 2 * (K : ℝ) + 3 := by linarith
    have hmul : 2 * (K : ℝ) + 3 < (2 * (K : ℝ) + 3) * (q : ℝ) ^ (2 * K + 3) :=
      lt_mul_of_one_lt_right (by positivity) hpow_gt
    linarith
  have hden_pos : 0 < (2 * (K : ℝ) + 3) * (q : ℝ) ^ (2 * K + 3) :=
    (one_div_pos.mpr hε₂).trans hden_gt
  exact (one_div_lt hden_pos hε₂).mpr hden_gt

/-- Total approximation error bound
`|π / 4 - partialPiDivFourApprox q₀ n K| < 2 * ε₁ / (1 - ε₁)` combining per-term Maclaurin bounds
below `maclaurinTermBudget ε₁ (startMult q₀) n` with the geometric tail bound. -/
theorem abs_pi_div_four_sub_partialPiDivFourApprox_lt {q₀ n : ℕ} {ε₁ : ℝ} {K : ℕ → ℕ}
    (hq₀ : 1 < q₀) (hn1 : 1 ≤ n) (hnN : n ≤ seriesLen q₀ + 1)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hqn : n ≤ seriesLen q₀ → 1 / (denomQ q₀ n : ℝ) < ε₁)
    (hK : ∀ i < n,
      1 / ((2 * (K i : ℝ) + 3) * (denomQ q₀ i : ℝ) ^ (2 * K i + 3)) <
        maclaurinTermBudget ε₁ (startMult q₀) n) :
    |Real.pi / 4 - partialPiDivFourApprox q₀ n K| < 2 * ε₁ / (1 - ε₁) := by
  set m := startMult q₀
  set ε₂ := maclaurinTermBudget ε₁ m n
  have hm2 : 2 ≤ m := two_le_startMult hq₀
  have hterm_err : ∀ i < n,
      |Real.arctan (1 / (denomQ q₀ i : ℝ)) -
          arctanMaclaurinPoly (K i) (1 / (denomQ q₀ i : ℝ))| < ε₂ := by
    intro i hi
    have hqi_pos : (0 : ℝ) < (denomQ q₀ i : ℝ) := by
      have := one_lt_denomQ hq₀ (by omega : i ≤ seriesLen q₀); positivity
    have hmac :=
      abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg (one_div_nonneg.mpr hqi_pos.le) (K i)
    have hrew : (1 / (denomQ q₀ i : ℝ)) ^ (2 * K i + 3) / (2 * (K i : ℝ) + 3) =
        1 / ((2 * (K i : ℝ) + 3) * (denomQ q₀ i : ℝ) ^ (2 * K i + 3)) := by
      rw [one_div_pow, div_div, mul_comm]
    exact (hmac.trans_eq hrew).trans_lt (hK i hi)
  set E₀ := (m : ℝ) * (Real.arctan (1 / (q₀ : ℝ)) - arctanMaclaurinPoly (K 0) (1 / (q₀ : ℝ)))
  set E₁ := ∑ i ∈ Finset.Ico 1 n,
    (remDelta q₀ i : ℝ) *
      (Real.arctan (1 / (denomQ q₀ i : ℝ)) - arctanMaclaurinPoly (K i) (1 / (denomQ q₀ i : ℝ)))
  have hpi_split :
      Real.pi / 4 - partialPiDivFourApprox q₀ n K =
        (E₀ + E₁) + ∑ j ∈ Finset.Icc n (seriesLen q₀), machinTermX q₀ j := by
    rw [pi_div_four_eq_sum_machinTermX hq₀, partialPiDivFourApprox_def, machinTermX_zero,
      finset_Icc_eq_Ico_succ 1 (seriesLen q₀),
      ← Finset.sum_Ico_consecutive (machinTermX q₀) hn1 hnN,
      ← finset_Icc_eq_Ico_succ n (seriesLen q₀)]
    have hIco :
        (∑ i ∈ Finset.Ico 1 n, machinTermX q₀ i) -
          (∑ i ∈ Finset.Ico 1 n,
            (remDelta q₀ i : ℝ) * arctanMaclaurinPoly (K i) (1 / (denomQ q₀ i : ℝ))) = E₁ := by
      dsimp only [E₁]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [machinTermX_of_pos q₀ (by have := (Finset.mem_Ico.mp hi).1; omega), mul_sub]
    dsimp only [E₀]; linarith [hIco]
  have hfirst_le : |E₀| ≤ (m : ℝ) * ε₂ := by
    dsimp only [E₀]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have h0 := hterm_err 0 hn1; rw [denomQ_zero] at h0
    exact mul_le_mul_of_nonneg_left h0.le (Nat.cast_nonneg m)
  have hmid_le : |E₁| ≤ ((n - 1 : ℕ) : ℝ) * ε₂ := by
    dsimp only [E₁]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hbound : ∀ i ∈ Finset.Ico 1 n,
        |(remDelta q₀ i : ℝ) *
            (Real.arctan (1 / (denomQ q₀ i : ℝ)) -
              arctanMaclaurinPoly (K i) (1 / (denomQ q₀ i : ℝ)))| ≤ ε₂ := by
      intro i hi
      obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
      rw [abs_mul, ← Int.cast_abs, abs_remDelta_eq_one hq₀ hi1 (by omega), Int.cast_one, one_mul]
      exact (hterm_err i hin).le
    refine (Finset.sum_le_sum hbound).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hbudget_eq : ((m : ℝ) + ((n - 1 : ℕ) : ℝ)) * ε₂ = ε₁ / (1 - ε₁) := by
    have hnat_eq : (m : ℝ) + ((n - 1 : ℕ) : ℝ) = ((m + n - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_add, (by omega : m + (n - 1) = m + n - 1)]
    have hmn_ne : ((m + n - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < m + n - 1 := (by omega); positivity
    have h1_sub : 1 - ε₁ ≠ 0 := (sub_pos.mpr hε₁_lt).ne'
    rw [hnat_eq]; dsimp only [ε₂]; rw [maclaurinTermBudget_def]; field_simp
  have htrunc_le : |E₀ + E₁| ≤ ε₁ / (1 - ε₁) :=
    (abs_add_le _ _).trans (by linarith [hfirst_le, hmid_le, hbudget_eq])
  have htail_lt : tailError q₀ n < ε₁ / (1 - ε₁) :=
    tailError_lt_div_one_sub hq₀ hn1 hε₁ hε₁_lt hqn
  rw [hpi_split]
  refine (abs_add_le _ _).trans_lt ?_
  rw [← tailError_def]
  exact (add_lt_add_of_le_of_lt htrunc_le htail_lt).trans_eq (by ring)

/-- For `ε > 0`, `partialPrecisionEps1 ε = ε / (2 + ε)` is strictly positive. -/
theorem partialPrecisionEps1_pos {ε : ℝ} (hε : 0 < ε) : 0 < partialPrecisionEps1 ε := by
  rw [partialPrecisionEps1_def]; positivity

/-- For `ε > 0`, `partialPrecisionEps1 ε = ε / (2 + ε)` is strictly less than `1`. -/
theorem partialPrecisionEps1_lt_one {ε : ℝ} (hε : 0 < ε) : partialPrecisionEps1 ε < 1 := by
  rw [partialPrecisionEps1_def, div_lt_one (by linarith)]; linarith

/-- Algebraic calibration identity `2 * ε₁ / (1 - ε₁) = ε` at `ε₁ = ε / (2 + ε)` (`ε > 0`). -/
theorem two_mul_partialPrecisionEps1_div_one_sub {ε : ℝ} (hε : 0 < ε) :
    2 * partialPrecisionEps1 ε / (1 - partialPrecisionEps1 ε) = ε := by
  rw [partialPrecisionEps1_def]
  have hden : 2 + ε ≠ 0 := by linarith
  have h1 : 1 - ε / (2 + ε) = 2 / (2 + ε) := by field_simp; ring
  rw [h1]; field_simp

/-- End-to-end strict precision guarantee `|π / 4 - partialPiDivFourApprox q₀ n K| < ε` when
`ε₁ = partialPrecisionEps1 ε` (`q₀ > 1`, `ε > 0`). -/
theorem abs_pi_div_four_sub_partialPiDivFourApprox_lt_eps {q₀ n : ℕ} {ε : ℝ} {K : ℕ → ℕ}
    (hq₀ : 1 < q₀) (hε : 0 < ε) (hn1 : 1 ≤ n) (hnN : n ≤ seriesLen q₀ + 1)
    (hqn : n ≤ seriesLen q₀ → 1 / (denomQ q₀ n : ℝ) < partialPrecisionEps1 ε)
    (hK : ∀ i < n,
      1 / ((2 * (K i : ℝ) + 3) * (denomQ q₀ i : ℝ) ^ (2 * K i + 3)) <
        maclaurinTermBudget (partialPrecisionEps1 ε) (startMult q₀) n) :
    |Real.pi / 4 - partialPiDivFourApprox q₀ n K| < ε := by
  have hlt := abs_pi_div_four_sub_partialPiDivFourApprox_lt hq₀ hn1 hnN
    (partialPrecisionEps1_pos hε) (partialPrecisionEps1_lt_one hε) hqn hK
  rwa [two_mul_partialPrecisionEps1_div_one_sub hε] at hlt

/-- Non-strict form `|π / 4 - partialPiDivFourApprox q₀ n K| ≤ ε` of the partial-series precision
guarantee (`q₀ > 1`, `ε > 0`). -/
theorem abs_pi_div_four_sub_partialPiDivFourApprox_le_eps {q₀ n : ℕ} {ε : ℝ} {K : ℕ → ℕ}
    (hq₀ : 1 < q₀) (hε : 0 < ε) (hn1 : 1 ≤ n) (hnN : n ≤ seriesLen q₀ + 1)
    (hqn : n ≤ seriesLen q₀ → 1 / (denomQ q₀ n : ℝ) < partialPrecisionEps1 ε)
    (hK : ∀ i < n,
      1 / ((2 * (K i : ℝ) + 3) * (denomQ q₀ i : ℝ) ^ (2 * K i + 3)) <
        maclaurinTermBudget (partialPrecisionEps1 ε) (startMult q₀) n) :
    |Real.pi / 4 - partialPiDivFourApprox q₀ n K| ≤ ε :=
  (abs_pi_div_four_sub_partialPiDivFourApprox_lt_eps hq₀ hε hn1 hnN hqn hK).le

/-- For every starting denominator `q₀ > 1` and target precision `ε > 0`, there exist a truncation
length `1 ≤ n ≤ seriesLen q₀ + 1` and Maclaurin orders `K : ℕ → ℕ` achieving
`|π / 4 - partialPiDivFourApprox q₀ n K| < ε`. -/
theorem exists_partialPiDivFourApprox_lt_eps {q₀ : ℕ} (hq₀ : 1 < q₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (K : ℕ → ℕ),
      1 ≤ n ∧ n ≤ seriesLen q₀ + 1 ∧ |Real.pi / 4 - partialPiDivFourApprox q₀ n K| < ε := by
  classical
  set ε₁ := partialPrecisionEps1 ε
  let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ seriesLen q₀ + 1 ∧
    (n ≤ seriesLen q₀ → 1 / (denomQ q₀ n : ℝ) < ε₁)}
  have hS_ne : S.Nonempty := ⟨seriesLen q₀ + 1, by omega, le_rfl, fun h ↦ by omega⟩
  let n : ℕ := sInf S
  obtain ⟨hn1, hnN, hqn⟩ := Nat.sInf_mem hS_ne
  have hm2 : 2 ≤ startMult q₀ := two_le_startMult hq₀
  have hε₂ : 0 < maclaurinTermBudget ε₁ (startMult q₀) n :=
    maclaurinTermBudget_pos (partialPrecisionEps1_pos hε) (partialPrecisionEps1_lt_one hε)
      (by omega)
  let K : ℕ → ℕ := fun i ↦
    if hi : i < n then
      (exists_maclaurin_order_lt (one_lt_denomQ hq₀ (by omega : i ≤ seriesLen q₀)) hε₂).choose
    else 0
  refine ⟨n, K, hn1, hnN, abs_pi_div_four_sub_partialPiDivFourApprox_lt_eps hq₀ hε hn1 hnN hqn ?_⟩
  intro i hi
  have hKi : K i =
      (exists_maclaurin_order_lt (one_lt_denomQ hq₀ (by omega : i ≤ seriesLen q₀)) hε₂).choose :=
    dite_eq_left hi
  rw [hKi]
  exact
    (exists_maclaurin_order_lt (one_lt_denomQ hq₀ (by omega : i ≤ seriesLen q₀)) hε₂).choose_spec

/-- Scaling `partialPiDivFourApprox` by `4` yields a rational approximation to `π` within any
prescribed tolerance `ε > 0` (`q₀ > 1`). -/
theorem exists_pi_sub_four_mul_partialApprox_lt_eps {q₀ : ℕ} (hq₀ : 1 < q₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (K : ℕ → ℕ),
      1 ≤ n ∧ n ≤ seriesLen q₀ + 1 ∧
        |Real.pi - 4 * partialPiDivFourApprox q₀ n K| < ε := by
  obtain ⟨n, K, hn1, hnN, hlt⟩ :=
    exists_partialPiDivFourApprox_lt_eps hq₀ (by positivity : 0 < ε / 4)
  refine ⟨n, K, hn1, hnN, ?_⟩
  have heq : Real.pi - 4 * partialPiDivFourApprox q₀ n K =
      4 * (Real.pi / 4 - partialPiDivFourApprox q₀ n K) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith

/-! ### Section 6 and `machin-partial.py`: Executable integer algorithm and equivalence -/

/-- Pure-integer nearest-integer division matching `machin-partial.py`: starting from the integer
ceiling `Q = (B + A - 1) / A`, compares `|A * Q - B|` against `|A * (Q - 1) - B|` and breaks exact
ties upward in favor of `Q`. -/
def pyRoundDiv (B A : ℤ) : ℤ :=
  let Q := (B + A - 1) / A
  let tmpA := A * Q - B
  let tmpA1 := tmpA - A
  if |tmpA1| < |tmpA| then Q - 1 else Q

/-- Definitional unfolding of `pyRoundDiv`. -/
theorem pyRoundDiv_def (B A : ℤ) :
    pyRoundDiv B A =
      let Q := (B + A - 1) / A
      let tmpA := A * Q - B
      let tmpA1 := tmpA - A
      if |tmpA1| < |tmpA| then Q - 1 else Q :=
  rfl

/-- Integer division `(B + A - 1) / A` computes `⌈(B : ℝ) / (A : ℝ)⌉` for every `A > 0`. -/
theorem ediv_add_sub_one_eq_ceil {B A : ℤ} (hA : 0 < A) :
    (B + A - 1) / A = ⌈(B : ℝ) / (A : ℝ)⌉ := by
  set Q := (B + A - 1) / A
  have hdiv := Int.mul_ediv_add_emod (B + A - 1) A
  have hrA := Int.emod_lt_of_pos (B + A - 1) hA
  have hr0 := Int.emod_nonneg (B + A - 1) hA.ne'
  have hA_real : 0 < (A : ℝ) := Int.cast_pos.mpr hA
  have hle : (B : ℝ) / (A : ℝ) ≤ (Q : ℝ) := by
    rw [div_le_iff₀ hA_real]
    have hint : B ≤ Q * A := by dsimp only [Q]; nlinarith
    exact_mod_cast hint
  have hgt : ((Q - 1 : ℤ) : ℝ) < (B : ℝ) / (A : ℝ) := by
    rw [lt_div_iff₀ hA_real]
    have hint : (Q - 1) * A < B := by dsimp only [Q]; nlinarith
    exact_mod_cast hint
  have hceil_le : ⌈(B : ℝ) / (A : ℝ)⌉ ≤ Q := Int.ceil_le.mpr hle
  have hlt_ceil : Q - 1 < ⌈(B : ℝ) / (A : ℝ)⌉ := Int.lt_ceil.mpr hgt
  omega

/-- Exact equivalence `pyRoundDiv B A = nearestInt (B / A)` for all integers `B` and `A > 0`,
including exact half-integer midpoints where `2 * B = (2 * k + 1) * A`. -/
theorem pyRoundDiv_eq_nearestInt {B A : ℤ} (hA : 0 < A) :
    pyRoundDiv B A = nearestInt ((B : ℝ) / (A : ℝ)) := by
  rw [pyRoundDiv_def]
  dsimp only
  set Q := (B + A - 1) / A
  have hQ_ceil : Q = ⌈(B : ℝ) / (A : ℝ)⌉ := ediv_add_sub_one_eq_ceil hA
  have hA_real : 0 < (A : ℝ) := Int.cast_pos.mpr hA
  set x := (B : ℝ) / (A : ℝ)
  by_cases hmem : ∃ z : ℤ, x = z
  · obtain ⟨z, hz⟩ := hmem
    have hQ_eq : Q = z := by rw [hQ_ceil, hz, Int.ceil_intCast]
    have hB_eq : B = A * Q := by
      have hreal : (B : ℝ) = (A : ℝ) * (Q : ℝ) := by
        dsimp only [x] at hz
        rw [div_eq_iff hA_real.ne'] at hz
        rw [hz, hQ_eq]
        ring
      exact_mod_cast hreal
    have hnot_lt : ¬ (|A * Q - B - A| < |A * Q - B|) := by
      rw [hB_eq, sub_self, zero_sub, abs_neg, abs_zero, abs_of_pos hA]
      omega
    rw [ite_eq_right hnot_lt, hz, nearestInt_intCast, hQ_eq]
  · obtain ⟨_, _, hceil_eq⟩ := floor_lt_and_lt_ceil_of_not_mem_int hmem
    have hfl_eq : ⌊x⌋ = Q - 1 := by omega
    rw [nearestInt_def, hfl_eq, ← hQ_ceil]
    have hscale_cl : (A : ℝ) * |(Q : ℝ) - x| = (|A * Q - B| : ℤ) := by
      rw [← abs_of_pos hA_real, ← abs_mul, Int.cast_abs]
      congr 1; dsimp only [x]; push_cast; field_simp
    have hscale_fl : (A : ℝ) * |((Q - 1 : ℤ) : ℝ) - x| = (|A * Q - B - A| : ℤ) := by
      rw [← abs_of_pos hA_real, ← abs_mul, Int.cast_abs]
      congr 1; dsimp only [x]; push_cast; field_simp; ring
    have hiff : (|A * Q - B - A| < |A * Q - B|) ↔
        (|((Q - 1 : ℤ) : ℝ) - x| < |(Q : ℝ) - x|) := by
      rw [← Int.cast_lt (R := ℝ), ← hscale_fl, ← hscale_cl]
      exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hA_real.le, fun h ↦ mul_lt_mul_of_pos_left h hA_real⟩
    by_cases hlt : |A * Q - B - A| < |A * Q - B|
    · rw [ite_eq_left hlt, ite_eq_left (hiff.mp hlt)]
    · rw [ite_eq_right hlt, ite_eq_right (mt hiff.mpr hlt)]

/-- Nonnegativity of `pyRoundDiv B A` for `A > 0` and `B ≥ 0`. -/
theorem pyRoundDiv_nonneg {B A : ℤ} (hA : 0 < A) (hB : 0 ≤ B) :
    0 ≤ pyRoundDiv B A := by
  rw [pyRoundDiv_eq_nearestInt hA, nearestInt_eq_floor_add_half]
  have hB_real : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hdiv_nonneg : 0 ≤ (B : ℝ) / (A : ℝ) := div_nonneg hB_real (Int.cast_pos.mpr hA).le
  exact Int.floor_nonneg.mpr (by linarith)

/-- Bounded integer loop implementing `while A * Q >= B` from `machin-partial.py`. -/
def pyStartLoop (q : ℤ) : ℕ → ℕ × ℤ × ℤ → ℕ × ℤ × ℤ
  | 0, s => s
  | fuel + 1, (M, A, B) =>
    if B ≤ A * q then
      pyStartLoop q fuel (M + 1, A * q - B, B * q + A)
    else
      (M, A, B)

/-- Computable pure-integer first-term selection from `machin-partial.py`, returning
`(M, A₁, B₁, QS)` where `M` is the starting multiplier, `A₁ / B₁` is the positive reduced remainder
ratio, and `QS = ±1` is its sign. -/
def pyStartSearch (q₀ : ℕ) : ℕ × ℤ × ℤ × ℤ :=
  let q : ℤ := q₀
  let (M, A, B) := pyStartLoop q q₀ (0, 1, 1)
  let tmpA := A * q - B
  let tmpB := B * q + A
  if 0 < A * tmpB + B * tmpA then
    (M + 1, -tmpA, tmpB, -1)
  else
    (M, A, B, 1)

/-- Definitional unfolding of `pyStartSearch`. -/
theorem pyStartSearch_def (q₀ : ℕ) :
    pyStartSearch q₀ =
      let q : ℤ := q₀
      let (M, A, B) := pyStartLoop q q₀ (0, 1, 1)
      let tmpA := A * q - B
      let tmpB := B * q + A
      if 0 < A * tmpB + B * tmpA then
        (M + 1, -tmpA, tmpB, -1)
      else
        (M, A, B, 1) :=
  rfl

/-- For every `q₀ > 1`, the starting ratio `startRatio q₀` is strictly less than `q₀`. -/
theorem startRatio_lt_self {q₀ : ℕ} (hq₀ : 1 < q₀) : startRatio q₀ < (q₀ : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by linarith
  set x := 1 / (q₀ : ℝ)
  have hx_pos : 0 < x := one_div_pos.mpr hq_pos
  have hx_le_half : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, by linarith⟩
  have hcubic := sub_cube_div_three_lt_arctan hx_mem
  have hx_sq : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hatan_gt : (11 / 12) * x < Real.arctan x := by
    have h1 : (11 / 12) * x ≤ x - x ^ 3 / 3 := by
      have : x - x ^ 3 / 3 - (11 / 12) * x = x * (1 / 4 - x ^ 2) / 3 := by ring
      nlinarith
    exact h1.trans_lt hcubic
  have hatan_pos : 0 < Real.arctan x := Real.arctan_pos.mpr hx_pos
  rw [startRatio_def, div_lt_iff₀ hatan_pos]
  have hqx : (q₀ : ℝ) * x = 1 := mul_one_div_cancel hq_pos.ne'
  have hpi_lt : Real.pi / 4 < 11 / 12 := by linarith [Real.pi_lt_d2]
  have hprod : 11 / 12 < (q₀ : ℝ) * Real.arctan x := by
    calc
      (11 : ℝ) / 12 = (q₀ : ℝ) * ((11 / 12) * x) := by
        linear_combination (11 / 12 : ℝ) * hqx.symm
      _ < (q₀ : ℝ) * Real.arctan x := mul_lt_mul_of_pos_left hatan_gt hq_pos
  exact hpi_lt.trans hprod

/-- For every `q₀ > 1`, `startMultMinus q₀ < q₀` (so `q₀` steps suffice for `pyStartLoop`). -/
theorem startMultMinus_lt_self {q₀ : ℕ} (hq₀ : 1 < q₀) : startMultMinus q₀ < q₀ := by
  have hle : (startMultMinus q₀ : ℝ) ≤ startRatio q₀ := by
    have hcast : (startMultMinus q₀ : ℝ) = (⌊startRatio q₀⌋ : ℝ) := by
      exact_mod_cast intCast_startMultMinus hq₀
    rw [hcast]
    exact Int.floor_le _
  exact_mod_cast hle.trans_lt (startRatio_lt_self hq₀)

/-- For every `q₀ > 1`, the nearest-integer starting multiplier satisfies `startMult q₀ ≤ q₀`. -/
theorem startMult_le_self {q₀ : ℕ} (hq₀ : 1 < q₀) : startMult q₀ ≤ q₀ := by
  have hlt := startMultMinus_lt_self hq₀
  have hle := startMult_le_startMultPlus hq₀
  rw [startMultPlus_def] at hle
  omega

private lemma pyStartLoop_eq_of_le {q₀ : ℕ} (hq₀ : 1 < q₀) :
    ∀ (fuel k : ℕ), k ≤ startMultMinus q₀ → startMultMinus q₀ - k ≤ fuel →
      pyStartLoop (q₀ : ℤ) fuel (k, firstStepA q₀ k, firstStepB q₀ k) =
        (startMultMinus q₀,
          firstStepA q₀ (startMultMinus q₀),
          firstStepB q₀ (startMultMinus q₀)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hsub
    have hkeq : k = startMultMinus q₀ := by omega
    subst hkeq
    rfl
  | succ fuel ih =>
    intro k hk hsub
    rcases hk.eq_or_lt with rfl | hlt
    · have hneg : firstStepA q₀ (startMultPlus q₀) < 0 := firstStepA_startMultPlus_neg hq₀
      rw [startMultPlus_def, firstStepA_succ] at hneg
      have hnot_le : ¬ (firstStepB q₀ (startMultMinus q₀) ≤
          firstStepA q₀ (startMultMinus q₀) * (q₀ : ℤ)) := by linarith
      simp only [pyStartLoop, ite_eq_right hnot_le]
    · have hk1 : k + 1 ≤ startMultMinus q₀ := hlt
      have hpos : 0 < firstStepA q₀ (k + 1) := firstStepA_pos_of_le_startMultMinus hq₀ hk1
      rw [firstStepA_succ] at hpos
      have hle_cond : firstStepB q₀ k ≤ firstStepA q₀ k * (q₀ : ℤ) := by linarith
      simp only [pyStartLoop, ite_eq_left hle_cond]
      have hA_eq : firstStepA q₀ k * (q₀ : ℤ) - firstStepB q₀ k = firstStepA q₀ (k + 1) := by
        rw [firstStepA_succ]; ring
      have hB_eq : firstStepB q₀ k * (q₀ : ℤ) + firstStepA q₀ k = firstStepB q₀ (k + 1) := by
        rw [firstStepB_succ]; ring
      rw [hA_eq, hB_eq]
      exact ih (k + 1) hk1 (by omega)

/-- For all `q₀ > 1`, `pyStartSearch q₀` computes
`(startMult q₀, remA q₀ 1, remB q₀ 1, remDelta q₀ 1)`. -/
theorem pyStartSearch_eq {q₀ : ℕ} (hq₀ : 1 < q₀) :
    pyStartSearch q₀ = (startMult q₀, remA q₀ 1, remB q₀ 1, remDelta q₀ 1) := by
  have hloop := pyStartLoop_eq_of_le hq₀ q₀ 0 (Nat.zero_le _)
    (by have := startMultMinus_lt_self hq₀; omega)
  simp only [firstStepA_zero, firstStepB_zero] at hloop
  rw [pyStartSearch_def]
  change (let (M, A, B) := pyStartLoop (q₀ : ℤ) q₀ (0, 1, 1);
      let tmpA := A * (q₀ : ℤ) - B;
      let tmpB := B * (q₀ : ℤ) + A;
      if 0 < A * tmpB + B * tmpA then (M + 1, -tmpA, tmpB, -1) else (M, A, B, 1)) = _
  rw [hloop]
  dsimp only
  have htmpA : firstStepA q₀ (startMultMinus q₀) * (q₀ : ℤ) - firstStepB q₀ (startMultMinus q₀) =
      firstStepA q₀ (startMultPlus q₀) := by
    rw [startMultPlus_def, firstStepA_succ]; ring
  have htmpB : firstStepB q₀ (startMultMinus q₀) * (q₀ : ℤ) + firstStepA q₀ (startMultMinus q₀) =
      firstStepB q₀ (startMultPlus q₀) := by
    rw [startMultPlus_def, firstStepB_succ]; ring
  rw [htmpA, htmpB]
  have hcomm :
      firstStepA q₀ (startMultMinus q₀) * firstStepB q₀ (startMultPlus q₀) +
        firstStepB q₀ (startMultMinus q₀) * firstStepA q₀ (startMultPlus q₀) =
      firstStepA q₀ (startMultMinus q₀) * firstStepB q₀ (startMultPlus q₀) +
        firstStepA q₀ (startMultPlus q₀) * firstStepB q₀ (startMultMinus q₀) := by ring
  rw [hcomm]
  by_cases hcross : 0 < firstStepA q₀ (startMultMinus q₀) * firstStepB q₀ (startMultPlus q₀) +
      firstStepA q₀ (startMultPlus q₀) * firstStepB q₀ (startMultMinus q₀)
  · rw [ite_eq_left hcross]
    have hm_eq : startMult q₀ = startMultPlus q₀ := by
      rw [startMult_eq_startMultSelect hq₀, startMultSelect_def, ite_eq_left hcross]
    have hneg : firstStepA q₀ (startMultPlus q₀) < 0 := firstStepA_startMultPlus_neg hq₀
    rw [remA_one, remB_one, remDelta_one, hm_eq, abs_of_neg hneg, Int.sign_eq_neg_one_of_neg hneg,
      startMultPlus_def]
  · rw [ite_eq_right hcross]
    have hm_eq : startMult q₀ = startMultMinus q₀ := by
      rw [startMult_eq_startMultSelect hq₀, startMultSelect_def, ite_eq_right hcross]
    have hpos : 0 < firstStepA q₀ (startMultMinus q₀) := firstStepA_startMultMinus_pos hq₀
    rw [remA_one, remB_one, remDelta_one, hm_eq, abs_of_pos hpos, Int.sign_eq_one_of_pos hpos]

/-- Computable pure-integer loop from `machin-partial.py` generating higher signed Machin-like
terms `(δ_k, q_k)` by repeated `pyRoundDiv` reduction while `A > 0`. -/
def pyHigherTerms (A B qs : ℤ) : ℕ → List (ℤ × ℕ)
  | 0 => []
  | fuel + 1 =>
    if A ≤ 0 then []
    else
      let Q := pyRoundDiv B A
      let tmpA := A * Q - B
      let B' := B * Q + A
      if tmpA < 0 then
        (qs, Q.toNat) :: pyHigherTerms (-tmpA) B' (-qs) fuel
      else
        (qs, Q.toNat) :: pyHigherTerms tmpA B' qs fuel

/-- Computable pure-integer implementation of the complete signed Machin-like algorithm from
`machin-partial.py`, returning `(m, [(δ_1, q_1), …, (δ_N, q_N)])`. -/
def pyMachinSeries (q₀ : ℕ) : ℕ × List (ℤ × ℕ) :=
  let (M, A, B, qs) := pyStartSearch q₀
  (M, pyHigherTerms A B qs A.natAbs)

/-- Definitional unfolding of `pyMachinSeries`. -/
theorem pyMachinSeries_def (q₀ : ℕ) :
    pyMachinSeries q₀ =
      let (M, A, B, qs) := pyStartSearch q₀
      (M, pyHigherTerms A B qs A.natAbs) :=
  rfl

/-- Fuel-stabilization lemma: once `pyHigherTerms A B qs k` terminates in fewer than `k` steps,
every larger fuel `fuel ≥ k` produces the exact same list. -/
theorem pyHigherTerms_eq_of_length_lt {A B qs : ℤ} :
    ∀ {k fuel : ℕ}, (pyHigherTerms A B qs k).length < k → k ≤ fuel →
      pyHigherTerms A B qs fuel = pyHigherTerms A B qs k
  | 0, _, hlen, _ => absurd hlen (Nat.not_lt_zero _)
  | k + 1, fuel, hlen, hk => by
    obtain ⟨fuel', rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    simp only [pyHigherTerms] at hlen ⊢
    split_ifs at hlen ⊢ with hA htmp
    · rfl
    · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlen
      rw [pyHigherTerms_eq_of_length_lt hlen (by omega)]
    · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlen
      rw [pyHigherTerms_eq_of_length_lt hlen (by omega)]

private lemma pyHigherTerms_of_nonpos {A : ℤ} (hA : A ≤ 0) (B qs : ℤ) (fuel : ℕ) :
    pyHigherTerms A B qs fuel = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [pyHigherTerms, ite_eq_left hA]

/-- Partial-run correspondence for `pyHigherTerms`: running `pyHigherTerms` from the initial
remainder state `(remA q₀ 1, remB q₀ 1, remDelta q₀ 1)` for `k` steps produces the first
`min k (seriesLen q₀)` analytical terms `(δ_{i+1}, q_{i+1})`. -/
theorem pyHigherTerms_prefix_eq {q₀ : ℕ} (hq₀ : 1 < q₀) (k : ℕ) :
    pyHigherTerms (remA q₀ 1) (remB q₀ 1) (remDelta q₀ 1) k =
      (List.range (min k (seriesLen q₀))).map
        (fun i ↦ (remDelta q₀ (i + 1), denomQ q₀ (i + 1))) := by
  have haux : ∀ (fuel n : ℕ), 1 ≤ n → n ≤ seriesLen q₀ + 1 →
      ∀ qs : ℤ, (n ≤ seriesLen q₀ → qs = remDelta q₀ n) →
        pyHigherTerms (remA q₀ n) (remB q₀ n) qs fuel =
          (List.range (min fuel (seriesLen q₀ + 1 - n))).map
            (fun i ↦ (remDelta q₀ (n + i), denomQ q₀ (n + i))) := by
    intro fuel
    induction fuel with
    | zero => intros; simp [pyHigherTerms]
    | succ fuel ih =>
      intro n hn1 hnN qs hqs
      rcases eq_or_lt_of_le hnN with rfl | hlt_succ
      · rw [remA_seriesLen_succ hq₀, pyHigherTerms_of_nonpos le_rfl]; simp
      · have hn_le : n ≤ seriesLen q₀ := Nat.lt_succ_iff.mp hlt_succ
        have hAn : 0 < remA q₀ n := remA_pos_of_le_seriesLen hq₀ hn1 hn_le
        have hnot_le : ¬ remA q₀ n ≤ 0 := by omega
        simp only [pyHigherTerms, ite_eq_right hnot_le]
        set Q := pyRoundDiv (remB q₀ n) (remA q₀ n)
        have hQ_eq : Q = (denomQ q₀ n : ℤ) := by
          dsimp only [Q]; rw [pyRoundDiv_eq_nearestInt hAn, ← intCast_denomQ hq₀ hn1 hAn]
        set tmpA := remA q₀ n * Q - remB q₀ n
        have htmpA_eq : tmpA =
            nearestInt ((remB q₀ n : ℝ) / (remA q₀ n : ℝ)) * remA q₀ n - remB q₀ n := by
          dsimp only [tmpA, Q]; rw [pyRoundDiv_eq_nearestInt hAn, mul_comm]
        have hB_next : remB q₀ n * Q + remA q₀ n = remB q₀ (n + 1) := by
          rw [remB_succ_of_ne_zero hn1 hAn.ne', hQ_eq, intCast_denomQ hq₀ hn1 hAn, mul_comm]
        have hA_next_abs : |tmpA| = remA q₀ (n + 1) := by
          rw [remA_succ_of_ne_zero hn1 hAn.ne', htmpA_eq]
        have hmin_split : min (fuel + 1) (seriesLen q₀ + 1 - n) =
            min fuel (seriesLen q₀ + 1 - (n + 1)) + 1 := by omega
        have hrange_split :
            (List.range (min (fuel + 1) (seriesLen q₀ + 1 - n))).map
                (fun i ↦ (remDelta q₀ (n + i), denomQ q₀ (n + i))) =
              (remDelta q₀ n, denomQ q₀ n) ::
                (List.range (min fuel (seriesLen q₀ + 1 - (n + 1)))).map
                  (fun i ↦ (remDelta q₀ (n + 1 + i), denomQ q₀ (n + 1 + i))) := by
          rw [hmin_split, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
          congr 1; refine List.map_congr_left fun i _ ↦ ?_
          simp only [Function.comp_apply, (by omega : n + (i + 1) = n + 1 + i)]
        rw [hrange_split, hB_next, hQ_eq, Int.toNat_natCast, hqs hn_le]
        by_cases hneg : tmpA < 0
        · rw [ite_eq_left hneg, ← abs_of_neg hneg, hA_next_abs]
          congr 1
          refine ih (n + 1) (by omega) (by omega) (-remDelta q₀ n) fun _ ↦ ?_
          rw [remDelta_succ_of_ne_zero hn1 hAn.ne', remMu_def, ← htmpA_eq,
            Int.sign_eq_neg_one_of_neg hneg]; ring
        · have hA_nonneg : tmpA = remA q₀ (n + 1) := by
            rw [← hA_next_abs, abs_of_nonneg (not_lt.mp hneg)]
          rw [ite_eq_right hneg, hA_nonneg]
          congr 1
          refine ih (n + 1) (by omega) (by omega) (remDelta q₀ n) fun hn1_le ↦ ?_
          have hAn1_pos : 0 < remA q₀ (n + 1) := remA_pos_of_le_seriesLen hq₀ (by omega) hn1_le
          rw [remDelta_succ_of_ne_zero hn1 hAn.ne', remMu_def, ← htmpA_eq,
            Int.sign_eq_one_of_pos (by omega : 0 < tmpA), mul_one]
  simpa [Nat.add_comm 1] using
    haux k 1 le_rfl (Nat.le_add_left 1 (seriesLen q₀)) (remDelta q₀ 1) (fun _ ↦ rfl)

/-- For every `q₀ > 1`, `seriesLen q₀ ≤ (remA q₀ 1).natAbs`. -/
theorem seriesLen_le_remA_one_natAbs {q₀ : ℕ} (hq₀ : 1 < q₀) :
    seriesLen q₀ ≤ (remA q₀ 1).natAbs := by
  have hstep : ∀ k ≤ seriesLen q₀, k ≤ (remA q₀ (seriesLen q₀ + 1 - k)).natAbs := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk1
      have hprev := ih (Nat.le_of_succ_le hk1)
      set n := seriesLen q₀ - k
      have hAn : 0 < remA q₀ n := remA_pos_of_le_seriesLen hq₀ (by omega) (by omega)
      have hlt := remA_succ_lt (by omega : 1 ≤ n) hAn
      have hnn0 := remA_nonneg q₀ n; have hnn1 := remA_nonneg q₀ (n + 1)
      rw [(by omega : seriesLen q₀ + 1 - k = n + 1)] at hprev
      rw [(by omega : seriesLen q₀ + 1 - (k + 1) = n)]; omega
  simpa using hstep (seriesLen q₀) le_rfl

/-- Full list characterization of `(pyMachinSeries q₀).2` across `1, …, seriesLen q₀` (`q₀ > 1`). -/
theorem pyMachinSeries_snd_eq_map_range {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (pyMachinSeries q₀).2 =
      (List.range (seriesLen q₀)).map (fun i ↦ (remDelta q₀ (i + 1), denomQ q₀ (i + 1))) := by
  rw [pyMachinSeries_def, pyStartSearch_eq hq₀]; dsimp only
  rw [pyHigherTerms_prefix_eq hq₀, Nat.min_eq_right (seriesLen_le_remA_one_natAbs hq₀)]

/-- For every `q₀ > 1`, `(pyMachinSeries q₀).1 = startMult q₀`. -/
theorem pyMachinSeries_fst {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (pyMachinSeries q₀).1 = startMult q₀ := by
  rw [pyMachinSeries_def, pyStartSearch_eq hq₀]

/-- For every `q₀ > 1`, `(pyMachinSeries q₀).2` has length `seriesLen q₀`. -/
theorem pyMachinSeries_snd_length {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (pyMachinSeries q₀).2.length = seriesLen q₀ := by
  rw [pyMachinSeries_snd_eq_map_range hq₀, List.length_map, List.length_range]

/-- For every `q₀ > 1` and `i < seriesLen q₀`, the `i`-th entry of `(pyMachinSeries q₀).2` is
`(remDelta q₀ (i + 1), denomQ q₀ (i + 1))`. -/
theorem pyMachinSeries_snd_getElem? {q₀ i : ℕ} (hq₀ : 1 < q₀) (hi : i < seriesLen q₀) :
    (pyMachinSeries q₀).2[i]? = some (remDelta q₀ (i + 1), denomQ q₀ (i + 1)) := by
  rw [pyMachinSeries_snd_eq_map_range hq₀, List.getElem?_map, List.getElem?_range hi]; rfl

private lemma list_sum_map_range_succ_eq_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map (fun i ↦ f (i + 1))).sum = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, finset_Icc_eq_Ico_succ 1 (N + 1),
      Finset.sum_Ico_succ_top (Nat.le_add_left 1 N), ← finset_Icc_eq_Ico_succ 1 N]

/-- For every `q₀ > 1`, the computable integer output `pyMachinSeries q₀` evaluates to `π / 4`. -/
theorem pi_div_four_eq_pyMachinSeries {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.pi / 4 =
      ((pyMachinSeries q₀).1 : ℝ) * Real.arctan (1 / (q₀ : ℝ)) +
        ((pyMachinSeries q₀).2.map
          (fun t ↦ (t.1 : ℝ) * Real.arctan (1 / (t.2 : ℝ)))).sum := by
  rw [pyMachinSeries_fst hq₀, pyMachinSeries_snd_eq_map_range hq₀, List.map_map,
    pi_div_four_eq_signed_machin hq₀]
  congr 1
  exact (list_sum_map_range_succ_eq_sum_Icc
    (fun n ↦ (remDelta q₀ n : ℝ) * Real.arctan (1 / (denomQ q₀ n : ℝ))) (seriesLen q₀)).symm

/-- When partial mode in `machin-partial.py` breaks after emitting a denominator `q_n` (`1 ≤ n`)
whose decimal logarithm exceeds a positive threshold `d ≥ 1` (for example `d = 1000000`), the
remaining tail error `tailError q₀ (n + 1)` is strictly less than
`(1 / 10^(2 * d)) / (1 - 1 / 10^(2 * d))`. -/
theorem tailError_succ_lt_of_lg_gt {q₀ n d : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ seriesLen q₀) (hd : 1 ≤ d) (hlg : (d : ℝ) < lg (denomQ q₀ n : ℝ)) :
    tailError q₀ (n + 1) <
      (1 / (10 : ℝ) ^ (2 * d)) / (1 - 1 / (10 : ℝ) ^ (2 * d)) := by
  set ε₁ : ℝ := 1 / (10 : ℝ) ^ (2 * d)
  have hpow_gt : (1 : ℝ) < (10 : ℝ) ^ (2 * d) := one_lt_pow₀ (by norm_num) (by omega)
  have hε₁_pos : 0 < ε₁ := one_div_pos.mpr (by linarith)
  have hε₁_lt : ε₁ < 1 := (div_lt_one (by linarith)).mpr hpow_gt
  have hqn_pos : 0 < (denomQ q₀ n : ℝ) := by have := one_lt_denomQ hq₀ hnN; positivity
  refine tailError_lt_div_one_sub hq₀ (by omega) hε₁_pos hε₁_lt fun hn1_le ↦ ?_
  have hqn_gt : (10 : ℝ) ^ d < (denomQ q₀ n : ℝ) := by
    by_contra hle; push Not at hle
    have hlg_le := lg_le_lg hqn_pos hle
    rw [lg_pow (by norm_num) d, lg_ten, mul_one] at hlg_le; linarith
  have hsq_lt : ((denomQ q₀ n : ℝ) ^ 2) < (denomQ q₀ (n + 1) : ℝ) := by
    exact_mod_cast denomQ_sq_lt_succ hq₀ hn1 hn1_le
  have hpow2_lt : (10 : ℝ) ^ (2 * d) < (denomQ q₀ (n + 1) : ℝ) := by
    have h1 : ((10 : ℝ) ^ d) ^ 2 < (denomQ q₀ n : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hqn_gt (by positivity) (by norm_num)
    rw [← pow_mul, mul_comm d 2] at h1
    exact h1.trans hsq_lt
  exact one_div_lt_one_div_of_lt (by positivity) hpow2_lt

/-! ### Section 6: Validated numerical outputs and exact Machin-like identities -/

private lemma pyMachinSeries_eq_of_fuel {q₀ k M : ℕ} {l : List (ℤ × ℕ)}
    (hstart : (pyStartSearch q₀).1 = M)
    (hrun : pyHigherTerms (pyStartSearch q₀).2.1 (pyStartSearch q₀).2.2.1
      (pyStartSearch q₀).2.2.2 k = l)
    (hlen : l.length < k) (hfuel : k ≤ (pyStartSearch q₀).2.1.natAbs) :
    pyMachinSeries q₀ = (M, l) := by
  rcases h : pyStartSearch q₀ with ⟨M₀, A, B, qs⟩
  simp only [h] at hstart hrun hfuel; subst hstart
  rw [pyMachinSeries_def, h]; dsimp only
  rw [pyHigherTerms_eq_of_length_lt (hrun ▸ hlen) hfuel, hrun]

/-- Exact output of `pyMachinSeries` at `q₀ = 5`, recovering Machin's classical parameters
`M = 4` and `[(-1, 239)]`. -/
theorem pyMachinSeries_five : pyMachinSeries 5 = (4, [(-1, 239)]) :=
  pyMachinSeries_eq_of_fuel (k := 2) rfl rfl (by decide) (by decide)

/-- Machin's identity at `q₀ = 5` obtained directly from `pyMachinSeries 5`. -/
theorem pi_div_four_eq_alferov_five :
    Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) := by
  have h := pi_div_four_eq_pyMachinSeries (q₀ := 5) (by norm_num)
  rw [pyMachinSeries_five] at h; norm_num [List.map, List.sum_cons, List.sum_nil] at h; linarith

/-- Exact output of `pyMachinSeries` at `q₀ = 7` (`M = 6` and four higher terms). -/
theorem pyMachinSeries_seven :
    pyMachinSeries 7 =
      (6, [(-1, 15), (1, 1712), (-1, 8886139), (1, 2526830931360443)]) :=
  pyMachinSeries_eq_of_fuel (k := 5) rfl rfl (by decide) (by decide)

/-- Five-term signed Machin-like identity at `q₀ = 7`:
`π / 4 = 6 * arctan (1 / 7) - arctan (1 / 15) + arctan (1 / 1712) - arctan (1 / 8886139) +
  arctan (1 / 2526830931360443)`. -/
theorem pi_div_four_eq_alferov_seven :
    Real.pi / 4 =
      6 * Real.arctan (1 / 7) - Real.arctan (1 / 15) + Real.arctan (1 / 1712) -
        Real.arctan (1 / 8886139) + Real.arctan (1 / 2526830931360443) := by
  have h := pi_div_four_eq_pyMachinSeries (q₀ := 7) (by norm_num)
  rw [pyMachinSeries_seven] at h; norm_num [List.map, List.sum_cons, List.sum_nil] at h; linarith

/-- Exact output of `pyMachinSeries` at `q₀ = 8` (`M = 6` and six higher terms). -/
theorem pyMachinSeries_eight :
    pyMachinSeries 8 =
      (6, [(1, 25), (-1, 1407), (1, 4150619), (1, 77950325308084),
        (1, 28355848339635153147414863515),
        (-1, 2412162405181169014685016537064715579879917878585649329193)]) :=
  pyMachinSeries_eq_of_fuel (k := 7) rfl rfl (by decide) (by decide)

/-- Seven-term signed Machin-like identity at `q₀ = 8`. -/
theorem pi_div_four_eq_alferov_eight :
    Real.pi / 4 =
      6 * Real.arctan (1 / 8) + Real.arctan (1 / 25) - Real.arctan (1 / 1407) +
        Real.arctan (1 / 4150619) + Real.arctan (1 / 77950325308084) +
        Real.arctan (1 / 28355848339635153147414863515) -
        Real.arctan (1 / 2412162405181169014685016537064715579879917878585649329193) := by
  have h := pi_div_four_eq_pyMachinSeries (q₀ := 8) (by norm_num)
  rw [pyMachinSeries_eight] at h; norm_num [List.map, List.sum_cons, List.sum_nil] at h; linarith

/-- Exact output of `pyMachinSeries` at `q₀ = 9` (`M = 7` and five all-positive higher terms). -/
theorem pyMachinSeries_nine :
    pyMachinSeries 9 =
      (7, [(1, 93), (1, 22055), (1, 5085558009), (1, 767266041127734416424),
        (1, 1766091533603478722982708121680411788426907)]) :=
  pyMachinSeries_eq_of_fuel (k := 6) rfl rfl (by decide) (by decide)

/-- Six-term Machin-like identity at `q₀ = 9`. -/
theorem pi_div_four_eq_alferov_nine :
    Real.pi / 4 =
      7 * Real.arctan (1 / 9) + Real.arctan (1 / 93) + Real.arctan (1 / 22055) +
        Real.arctan (1 / 5085558009) + Real.arctan (1 / 767266041127734416424) +
        Real.arctan (1 / 1766091533603478722982708121680411788426907) := by
  have h := pi_div_four_eq_pyMachinSeries (q₀ := 9) (by norm_num)
  rw [pyMachinSeries_nine] at h; norm_num [List.map, List.sum_cons, List.sum_nil] at h; linarith

/-- Exact output of `pyMachinSeries` at `q₀ = 10` (`M = 8` and six negative higher terms). -/
theorem pyMachinSeries_ten :
    pyMachinSeries 10 =
      (8, [(-1, 84), (-1, 21342), (-1, 991268848), (-1, 193018008592515208050),
        (-1, 197967899896401851763240424238758988350338),
        (-1,
      117573868168175352930277752844194126767991915008537018836932014293678271636885792397)]) :=
  pyMachinSeries_eq_of_fuel (k := 7) rfl rfl (by decide) (by decide)

/-- Seven-term signed Machin-like identity at `q₀ = 10`. -/
theorem pi_div_four_eq_alferov_ten :
    Real.pi / 4 =
      8 * Real.arctan (1 / 10) - Real.arctan (1 / 84) - Real.arctan (1 / 21342) -
        Real.arctan (1 / 991268848) - Real.arctan (1 / 193018008592515208050) -
        Real.arctan (1 / 197967899896401851763240424238758988350338) -
        Real.arctan (1 /
      117573868168175352930277752844194126767991915008537018836932014293678271636885792397) := by
  have h := pi_div_four_eq_pyMachinSeries (q₀ := 10) (by norm_num)
  rw [pyMachinSeries_ten] at h; norm_num [List.map, List.sum_cons, List.sum_nil] at h; linarith

/-- At `q₀ = 28` (corresponding to `22 / 7 ≈ π`), the optimal starting multiplier is `22`. -/
theorem startMult_twenty_eight : startMult 28 = 22 := by
  have h := (pyMachinSeries_fst (q₀ := 28) (by norm_num)).symm
  rw [pyMachinSeries_def] at h; exact h.trans rfl

/-- Exact evaluation of the first five higher signed Machin-like terms `(δ_k, q_k)` at `q₀ = 28`. -/
theorem pyHigherTerms_twenty_eight_five :
    (List.range (min 5 (seriesLen 28))).map
        (fun i ↦ (remDelta 28 (i + 1), denomQ 28 (i + 1))) =
      [(1, 56547), (1, 20747394343), (1, 1112172624652580034840),
        (-1, 16659543628852678157467292276729792021493732),
        (1,
      1935158791774157369273904865018225003578255428480122980428023197249578624178441690588894)]
    := by
  rw [← pyHigherTerms_prefix_eq (q₀ := 28) (by norm_num) 5]
  have hstart : pyStartSearch 28 = (startMult 28, remA 28 1, remB 28 1, remDelta 28 1) :=
    pyStartSearch_eq (by norm_num)
  have hA : remA 28 1 = (pyStartSearch 28).2.1 := by rw [hstart]
  have hB : remB 28 1 = (pyStartSearch 28).2.2.1 := by rw [hstart]
  have hD : remDelta 28 1 = (pyStartSearch 28).2.2.2 := by rw [hstart]
  rw [hA, hB, hD]; rfl

end Papers.arxiv_2403_09654
