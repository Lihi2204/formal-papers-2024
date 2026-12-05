module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Landau's converse to
   H\" older's inequality", arXiv:2404.00843, https://arxiv.org/abs/2404.00843. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.PNat.Interval

import PaperLib.Analysis.SpecificLimits.AbelDini

/-!
# Errata Counterexamples for Nathanson's *Landau's Converse to Hölder's Inequality*

This module formalizes compiling Lean 4 counterexamples on genuine carriers for the five
mathematical discrepancies in the compiled text of Melvyn B. Nathanson's
*Landau's converse to Hölder's inequality* (`arXiv:2404.00843`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_00843.erratum_sec1_young_normalization_display`: Counterexample at
  `n = 2`, `p = q = 2`, `x = ![1, 1]`, `y = ![1, 1]` showing that the spurious outer sum in the
  Section 1 Young-normalization display evaluates to `3 / 2 ≠ 1`.
* `Papers.arxiv_2404_00843.erratum_thm6_exponent_typo`: Counterexample at `n = 1`, `p = 3`,
  `q = 3 / 2`, `x = ![2]`, `C = 2` showing that the converse to the finite Hölder inequality yields
  `(∑ x_i ^ p) ^ (1 / p) ≤ C`, whereas the displayed `(∑ x_i ^ p) ^ (1 / q) ≤ C` equals `4 ≤ 2`
  and fails.
* `Papers.arxiv_2404_00843.erratum_appendixA_poly_strict_ineq`: Counterexample at `r = 1`,
  `x = 1 / 2` showing that `1 - x ^ r < r * (1 - x)` fails for `r = 1 ∈ ℕ+` (where both sides equal
  `1 / 2`), together with the repaired non-strict inequality `1 - x ^ r ≤ r * (1 - x)`.
* `Papers.arxiv_2404_00843.erratum_appendixA_telescoping_global_bound`: Counterexample derived
  from `Real.exists_abelDini_initial_sum_lt_one_witness` showing that the global Abel–Dini
  telescoping upper bound `(r + 1) / a_1 ^ (1 / r)` fails without first passing to a tail with
  `s_N ≥ 1`.
* `Papers.arxiv_2404_00843.erratum_appendixB_hardy_hilbert_strict_ineq_at_zero` and
  `Papers.arxiv_2404_00843.erratum_appendixB_hilbert_strict_ineq_at_zero`: Counterexamples at
  `a = 0`, `b = 0` showing that strict `<` in Hilbert's inequality (Theorem 8) and the
  Hardy–Hilbert inequality (Theorem 9) fails without excluding zero sequences.

## Source correspondence

* Section 1 of `arXiv:2404.00843` (`main.tex` lines 254–256):
  `erratum_sec1_young_normalization_display`.
* Section 3 of `arXiv:2404.00843` (`main.tex` line 492): `erratum_thm6_exponent_typo`.
* Appendix A of `arXiv:2404.00843` (`main.tex` lines 534–536, 551–557):
  `erratum_appendixA_poly_strict_ineq`, `erratum_appendixA_telescoping_global_bound`.
* Appendix B of `arXiv:2404.00843` (Theorems 8 and 9, `main.tex` lines 572–578, 588–598):
  `erratum_appendixB_hardy_hilbert_strict_ineq_at_zero`,
  `erratum_appendixB_hilbert_strict_ineq_at_zero`.
-/

public section

namespace Papers.arxiv_2404_00843

open scoped ENNReal

/-- Counterexample showing that the spurious outer sum in the Young-normalization display multiplies
the second term by `n`: at `n = 2`, `p = q = 2`, `x = ![1, 1]`, `y = ![1, 1]`, the displayed
expression evaluates to `3 / 2` and hence differs from `1`. -/
theorem erratum_sec1_young_normalization_display :
    let p : ℝ := 2
    let q : ℝ := 2
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, 1]
    p.HolderConjugate q ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      (1 / p) * ((∑ i, x i ^ p) / ((∑ i, x i ^ p) ^ (1 / p)) ^ p) +
        (1 / q) * ∑ _i : Fin 2, ((∑ j, y j ^ q) / ((∑ j, y j ^ q) ^ (1 / q)) ^ q) = 3 / 2 ∧
      (1 / p) * ((∑ i, x i ^ p) / ((∑ i, x i ^ p) ^ (1 / p)) ^ p) +
        (1 / q) * ∑ _i : Fin 2, ((∑ j, y j ^ q) / ((∑ j, y j ^ q) ^ (1 / q)) ^ q) ≠ 1 := by
  intro p q x y
  have hpq : p.HolderConjugate q := Real.HolderConjugate.two_two
  have hx : ∀ i, 0 < x i := Fin.forall_fin_two.mpr ⟨by norm_num [x], by norm_num [x]⟩
  have hy : ∀ i, 0 < y i := Fin.forall_fin_two.mpr ⟨by norm_num [y], by norm_num [y]⟩
  have hsum_x : ∑ i, x i ^ p = 2 := by
    simp [x, p, Fin.sum_univ_two]
    norm_num
  have hsum_y : ∑ j, y j ^ q = 2 := by
    simp [y, q, Fin.sum_univ_two]
    norm_num
  have hnorm_x : ((2 : ℝ) ^ (1 / p)) ^ p = 2 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num [p]
  have hnorm_y : ((2 : ℝ) ^ (1 / q)) ^ q = 2 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num [q]
  have heq :
      (1 / p) * ((∑ i, x i ^ p) / ((∑ i, x i ^ p) ^ (1 / p)) ^ p) +
        (1 / q) * ∑ _i : Fin 2, ((∑ j, y j ^ q) / ((∑ j, y j ^ q) ^ (1 / q)) ^ q) = 3 / 2 := by
    simp only [hsum_x, hsum_y, hnorm_x, hnorm_y, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num [p, q]
  refine ⟨hpq, hx, hy, heq, ?_⟩
  rw [heq]
  norm_num

/-- Counterexample showing that the swapped-exponent inequality `(∑ x_i ^ p) ^ (1 / q) ≤ C` in
the proof of the converse to the finite Hölder inequality is false: at `n = 1`, `p = 3`,
`q = 3 / 2`, `x = ![2]`, `C = 2`, all hypotheses and the true conclusion
`(∑ x_i ^ p) ^ (1 / p) ≤ C` hold, whereas `(∑ x_i ^ p) ^ (1 / q) = 4 > 2`. -/
theorem erratum_thm6_exponent_typo :
    let p : ℝ := 3
    let q : ℝ := 3 / 2
    let x : Fin 1 → ℝ := ![2]
    let C : ℝ := 2
    p.HolderConjugate q ∧
      (∀ i, 0 < x i) ∧
      0 < C ∧
      (∀ y : Fin 1 → ℝ, (∀ i, 0 < y i) → ∑ i, x i * y i ≤ C * (∑ i, y i ^ q) ^ (1 / q)) ∧
      (∑ i, x i ^ p) ^ (1 / p) ≤ C ∧
      (∑ i, x i ^ p) ^ (1 / q) = 4 ∧
      ¬ ((∑ i, x i ^ p) ^ (1 / q) ≤ C) := by
  intro p q x C
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨by norm_num [p], ?_⟩
    norm_num [p, q]
  have hx : ∀ i, 0 < x i := Fin.forall_fin_one.mpr (by norm_num [x])
  have hC : 0 < C := by norm_num [C]
  have hbound : ∀ y : Fin 1 → ℝ, (∀ i, 0 < y i) →
      ∑ i, x i * y i ≤ C * (∑ i, y i ^ q) ^ (1 / q) := by
    intro y hy
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, x, C]
    rw [← Real.rpow_mul (hy 0).le, show q * (1 / q) = 1 by norm_num [q], Real.rpow_one]
  have hxp_sum : ∑ i, x i ^ p = 8 := by
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, x, p]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have htrue : (∑ i, x i ^ p) ^ (1 / p) ≤ C := by
    rw [hxp_sum, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num [p, C]
  have hfalse_eq : (∑ i, x i ^ p) ^ (1 / q) = 4 := by
    rw [hxp_sum, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num [q]
  have hfalse : ¬ ((∑ i, x i ^ p) ^ (1 / q) ≤ C) := by
    rw [hfalse_eq]
    norm_num [C]
  exact ⟨hpq, hx, hC, hbound, htrue, hfalse_eq, hfalse⟩

/-- Counterexample showing that `1 - x ^ r < r * (1 - x)` fails at `r = 1 ∈ ℕ+` and `x = 1 / 2`
(where both sides equal `1 / 2`), together with the repaired non-strict inequality
`1 - x ^ r ≤ r * (1 - x)` for all `r : ℕ` and `x ∈ (0, 1)`. -/
theorem erratum_appendixA_poly_strict_ineq :
    (let r : ℕ := 1
     let x : ℝ := 1 / 2
     1 ≤ r ∧ 0 < x ∧ x < 1 ∧
       1 - x ^ r = 1 / 2 ∧ (r : ℝ) * (1 - x) = 1 / 2 ∧
       ¬ (1 - x ^ r < (r : ℝ) * (1 - x))) ∧
    (∀ (r : ℕ) (x : ℝ), 0 < x → x < 1 → 1 - x ^ r ≤ (r : ℝ) * (1 - x)) := by
  refine ⟨?_, ?_⟩
  · intro r x
    norm_num [r, x]
  · intro r x hx0 hx1
    induction r with
    | zero => simp
    | succ r ih =>
      have hxr : x ^ r ≤ 1 := pow_le_one₀ hx0.le hx1.le
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
      have hxr_mul : x ^ r * (1 - x) ≤ 1 * (1 - x) := mul_le_mul_of_nonneg_right hxr h1x
      have hid : 1 - x ^ (r + 1) = (1 - x ^ r) + x ^ r * (1 - x) := by
        rw [pow_succ]
        ring
      calc
        1 - x ^ (r + 1) = (1 - x ^ r) + x ^ r * (1 - x) := hid
        _ ≤ (r : ℝ) * (1 - x) + 1 * (1 - x) := add_le_add ih hxr_mul
        _ = ((r + 1 : ℕ) : ℝ) * (1 - x) := by push_cast; ring

/-- Counterexample derived from `Real.exists_abelDini_initial_sum_lt_one_witness` showing that
the global telescoping upper bound `(r + 1) / a_1 ^ (1 / r)` fails for the Abel–Dini convergent
series unless one restricts to a tail with partial sums `s_N ≥ 1`. -/
theorem erratum_appendixA_telescoping_global_bound :
    ∃ (a : ℕ+ → ℝ) (α : ℝ) (r : ℕ),
      (∀ n, 0 < a n) ∧ ¬ Summable a ∧ 1 < α ∧ 1 ≤ r ∧ 1 / (r : ℝ) < α - 1 ∧
      Summable (fun n : ℕ+ ↦ a n / (∑ i ∈ Finset.Iic n, a i) ^ α) ∧
      ((r : ℝ) + 1) / (a 1) ^ ((1 : ℝ) / r) <
        ∑' n : ℕ+, a n / (∑ i ∈ Finset.Iic n, a i) ^ α := by
  let a : ℕ+ → ℝ := fun _ ↦ 1 / 16
  let α : ℝ := 2
  let r : ℕ := 2
  have ha_pos : ∀ n : ℕ+, 0 < a n := fun _ ↦ by norm_num [a]
  have ha_div : ¬ Summable a := by
    intro ha_sum
    have hnat : Summable (fun _ : ℕ ↦ (1 / 16 : ℝ)) :=
      Equiv.pnatEquivNat.symm.summable_iff.mpr ha_sum
    have h0 : Filter.Tendsto (fun _ : ℕ ↦ (1 / 16 : ℝ)) Filter.atTop (nhds 0) :=
      hnat.tendsto_atTop_zero
    exact (by norm_num : (1 / 16 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds h0)
  have hα : 1 < α := by norm_num [α]
  have hr : 1 ≤ r := by norm_num [r]
  have hr_lt : 1 / (r : ℝ) < α - 1 := by norm_num [r, α]
  have hf_summ : Summable (fun n : ℕ+ ↦ a n / (∑ i ∈ Finset.Iic n, a i) ^ α) :=
    Real.summable_div_sum_pnat_rpow_of_one_lt (fun n ↦ (ha_pos n).le) ha_div hα
  have hIic1 : Finset.Iic (1 : ℕ+) = {1} := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_singleton]
    exact ⟨fun hi ↦ le_antisymm hi one_le, fun hi ↦ hi.le⟩
  have hs1 : ∑ i ∈ Finset.Iic (1 : ℕ+), a i = 1 / 16 := by
    rw [hIic1, Finset.sum_singleton]
  have hf_nonneg : ∀ n : ℕ+, 0 ≤ a n / (∑ i ∈ Finset.Iic n, a i) ^ α := fun n ↦
    div_nonneg (ha_pos n).le (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ (ha_pos i).le) α)
  have h1_le_tsum :
      a 1 / (∑ i ∈ Finset.Iic (1 : ℕ+), a i) ^ α ≤
        ∑' n : ℕ+, a n / (∑ i ∈ Finset.Iic n, a i) ^ α := by
    simpa only [Finset.sum_singleton] using hf_summ.sum_le_tsum {1} (fun n _ ↦ hf_nonneg n)
  have hlhs : ((r : ℝ) + 1) / (a 1) ^ ((1 : ℝ) / r) = 12 := by
    dsimp only [a, r]
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrhs : a 1 / (∑ i ∈ Finset.Iic (1 : ℕ+), a i) ^ α = 16 := by
    rw [hs1]
    dsimp only [a, α]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hlt' :
      ((r : ℝ) + 1) / (a 1) ^ ((1 : ℝ) / r) <
        a 1 / (∑ i ∈ Finset.Iic (1 : ℕ+), a i) ^ α := by
    rw [hlhs, hrhs]
    norm_num
  exact ⟨a, α, r, ha_pos, ha_div, hα, hr, hr_lt, hf_summ, hlt'.trans_le h1_le_tsum⟩

/-- Counterexample showing that strict `<` in the Hardy–Hilbert inequality fails for all conjugate
exponents `p.HolderConjugate q` at `a = 0` and `b = 0`, where both sides equal `0`. -/
theorem erratum_appendixB_hardy_hilbert_strict_ineq_at_zero {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    let a : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p) := 0
    let b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q) := 0
    0 < Real.pi / Real.sin (Real.pi / p) ∧
      (∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n) = 0) ∧
      ((Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ = 0) ∧
      ¬ (∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n) <
        (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖) := by
  intro a b
  have hp_gt : 1 < p := hpq.lt
  have hpi_pos : 0 < Real.pi / p := div_pos Real.pi_pos (by linarith)
  have hpi_lt : Real.pi / p < Real.pi := div_lt_self Real.pi_pos hp_gt
  have hsin_pos : 0 < Real.sin (Real.pi / p) := Real.sin_pos_of_pos_of_lt_pi hpi_pos hpi_lt
  have hconst_pos : 0 < Real.pi / Real.sin (Real.pi / p) := div_pos Real.pi_pos hsin_pos
  have hlhs : ∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n) = 0 := by simp [a, b]
  have hrhs : (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ = 0 := by simp [a, b]
  refine ⟨hconst_pos, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact lt_irrefl 0

/-- Specialization of `erratum_appendixB_hardy_hilbert_strict_ineq_at_zero` to `p = q = 2`,
showing that strict `<` in Hilbert's inequality (Theorem 8) fails at `a = 0` and `b = 0`. -/
theorem erratum_appendixB_hilbert_strict_ineq_at_zero :
    let a : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 2) := 0
    let b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 2) := 0
    (∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n) = 0) ∧
      (Real.pi * ‖a‖ * ‖b‖ = 0) ∧
      ¬ (∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n) < Real.pi * ‖a‖ * ‖b‖) := by
  intro a b
  have h := erratum_appendixB_hardy_hilbert_strict_ineq_at_zero Real.HolderConjugate.two_two
  rw [Real.sin_pi_div_two, div_one] at h
  exact h.2

end Papers.arxiv_2404_00843
