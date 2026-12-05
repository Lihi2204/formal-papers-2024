module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Irrationality of the
   Deformed Euler Numbers ${\rm e}_{s,t,u}$", arXiv:2406.15930,
   https://arxiv.org/abs/2406.15930. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2406_15930.GeneralizedFibonacci

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Growth Bounds, Generalized Fibotorials, and `(s, t)`-Fibonomial Coefficients

This module formalizes integer monotonicity and linear growth bounds (`lemma_prop_nst`),
generalized `(s, t)`-factorials (fibotorials) `{n}_{s,t}!`, and `(s, t)`-Fibonomial coefficients
across hyperbolic, parabolic, and elliptic regimes from Section 2.1 (and the factorial scaling
identity in Section 4) of Ronald Orozco López,
*Irrationality of the Deformed Euler Numbers $\mathrm{e}_{s,t,u}$* (`arXiv:2406.15930`), under
standard Lean axioms.

## Main declarations

* `abs_qRatio_ne_one_of_ne_zero_of_disc_pos`, `int_hyperbolic_cases`,
  `strictMono_genFib_abs_of_two_le`, `strictMonoOn_genFib_abs`,
  `genFib_abs_add_one_lt_succ_of_two_le_abs`, `genFib_abs_add_one_lt_succ_of_two_le_t`,
  `genFib_abs_add_one_lt_succ`, `le_genFib_abs_of_two_le_abs`, `le_genFib_abs_of_five_le`,
  `lt_genFib_abs_of_six_le`, `counterexample_lemma_prop_nst_fib`: sharp monotonicity, step-gap, and
  linear lower bounds for integer hyperbolic parameters, together with the Fibonacci small-index
  counterexample.
* `genFibFactorial`, `fibonomialRing`, `fibonomial`, `genFibFactorial_scale`,
  `genFibFactorial_neg_left`, `abs_genFibFactorial_eq`, `genFibFactorial_eq_qFactorial`,
  `fibonomial_eq_fibonomialRing`, `fibonomial_intCast_eq_fibonomialRing`,
  `genFibFactorial_parabolic`, `fibonomial_parabolic`, `genFibFactorial_elliptic`,
  `fibonomial_elliptic`: generalized fibotorials and `(s, t)`-Fibonomial coefficients with ring,
  field, `q`-factorial, parabolic, and elliptic formulas.

## Source correspondence

* `lemma_prop_nst` (Section 2.1): `abs_qRatio_ne_one_of_ne_zero_of_disc_pos`,
  `strictMono_genFib_abs_of_two_le`, `strictMonoOn_genFib_abs`,
  `genFib_abs_add_one_lt_succ_of_two_le_abs`, `genFib_abs_add_one_lt_succ_of_two_le_t`,
  `genFib_abs_add_one_lt_succ`, `le_genFib_abs_of_two_le_abs`, `le_genFib_abs_of_five_le`,
  `lt_genFib_abs_of_six_le`, `counterexample_lemma_prop_nst_fib`,
  `not_strictMono_genFib_t_zero_witness`.
* Fibotorials and Fibonomials (Section 2.1) and factorial scaling proposition (Section 4):
  `genFibFactorial`, `fibonomialRing`, `fibonomial`, `genFibFactorial_scale`,
  `genFibFactorial_neg_left`, `abs_genFibFactorial_eq`, `genFibFactorial_eq_qFactorial`,
  `fibonomial_eq_fibonomialRing`, `fibonomial_intCast_eq_fibonomialRing`,
  `genFibFactorial_parabolic`, `genFibFactorial_complex_parabolic`, `fibonomial_parabolic`,
  `fibonomial_complex_parabolic`, `genFibFactorial_elliptic`, `fibonomial_elliptic`.

## Formalization Notes

* In `lemma_prop_nst`, under all standing and local hypotheses (`s, t ∈ ℤ \ {0}`,
  `s ^ 2 + 4 * t > 0`, `|q| ≠ 1`, `|s| ≥ 1`, `|s| + t > 1`), Fibonacci `(s, t) = (1, 1)` has
  `{1}_{1,1} = {2}_{1,1} = 1`, `{3}_{1,1} = {2}_{1,1} + 1`, `{4}_{1,1} = {3}_{1,1} + 1`, and
  `{n}_{1,1} < n` at `n = 2, 3, 4` (`counterexample_lemma_prop_nst_fib`). Sharp index thresholds
  matching the proof are proved in `strictMono_genFib_abs_of_two_le`, `strictMonoOn_genFib_abs`,
  `genFib_abs_add_one_lt_succ`, `le_genFib_abs_of_five_le`, and `lt_genFib_abs_of_six_le`.
* In the elliptic fibotorial and Fibonomial displays in Section 2.1, the geometric base is
  `√(b / 4) = √(-t)` rather than `b / 4 = -t` (`genFibFactorial_elliptic`, `fibonomial_elliptic`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15930

/-! ### Integer monotonicity and linear growth bounds -/

section IntegerGrowthBounds

/-- Automatic `|q| ≠ 1` in the hyperbolic regime: whenever `s ≠ 0`, `0 < s ^ 2 + 4 * t`, and
`φ_{s,t} ≠ 0`, the root ratio `q = φ'_{s,t} / φ_{s,t}` satisfies `|q| ≠ 1`. -/
theorem abs_qRatio_ne_one_of_ne_zero_of_disc_pos {s t : ℝ} (hs : s ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) (hφ : phiST s t ≠ 0) : |qRatio s t| ≠ 1 := by
  rw [ne_eq, abs_eq (by positivity)]
  rintro (hq1 | hqm1)
  · exact phiST_ne_phiPrimeST hΔ ((div_eq_one_iff_eq hφ).mp hq1).symm
  · rw [qRatio_def, div_eq_iff hφ] at hqm1
    exact hs (by linarith [phiST_add_phiPrimeST s t])

/-- Classification of integer hyperbolic parameters: if `s, t : ℤ` satisfy `s ≠ 0`, `t ≠ 0`, and
`0 < s ^ 2 + 4 * t`, then `(t ≤ -1 ∧ 3 ≤ |s|) ∨ (1 ≤ t ∧ 2 ≤ |s|) ∨ (1 ≤ t ∧ |s| = 1)`. -/
theorem int_hyperbolic_cases {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hΔ : 0 < s ^ 2 + 4 * t) :
    (t ≤ -1 ∧ 3 ≤ |s|) ∨ (1 ≤ t ∧ 2 ≤ |s|) ∨ (1 ≤ t ∧ |s| = 1) := by
  have habs_pos : 1 ≤ |s| := Int.one_le_abs hs
  rcases lt_or_gt_of_ne ht with htn | htp
  · refine Or.inl ⟨by omega, ?_⟩
    by_contra hlt; push Not at hlt
    have hsq : s ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    omega
  · rcases lt_or_eq_of_le habs_pos with hgt | heq
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, heq.symm⟩)

private lemma genFib_int_step_neg_one {s : ℤ} (hs : 3 ≤ s) (n : ℕ) :
    1 ≤ genFib s (-1) (n + 1) ∧ 2 ≤ genFib s (-1) (n + 2) - genFib s (-1) (n + 1) := by
  induction n with
  | zero => rw [genFib_one, genFib_two]; omega
  | succ m ih =>
    rcases ih with ⟨hu1, hdiff⟩
    refine ⟨by change 1 ≤ genFib s (-1) (m + 2); omega, ?_⟩
    rw [show genFib s (-1) (m + 3) - genFib s (-1) (m + 2) =
        (s - 2) * genFib s (-1) (m + 2) + (genFib s (-1) (m + 2) - genFib s (-1) (m + 1)) by
      rw [genFib_add_two s (-1) (m + 1)]; ring]
    nlinarith

private lemma genFib_int_pos_and_step_of_neg_t {s t : ℤ} (hs : 3 ≤ s) (ht : t ≤ -1)
    (hΔ : 0 < s ^ 2 + 4 * t) (n : ℕ) : 2 ≤ genFib s t (n + 2) - genFib s t (n + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · exact (genFib_int_step_neg_one hs n).2
  · have hs_real : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have ht_real : (t : ℝ) < 0 := by exact_mod_cast (by omega : t < 0)
    have hΔ_real : (0 : ℝ) < (s : ℝ) ^ 2 + 4 * (t : ℝ) := by exact_mod_cast hΔ
    set r : ℝ := Real.sqrt (-(t : ℝ))
    have hr_gt : (1 : ℝ) < r := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : (1 : ℤ) < -t))
    have hdiff := (genFib_nonneg_and_diff_ge_sqrt_pow hs_real.le ht_real.le hΔ_real.le (n + 1)).2
    have hu_nn := genFib_nonneg_of_disc_nonneg hs_real.le hΔ_real.le (n + 1)
    have hrn_gt : (1 : ℝ) < r ^ (n + 1) := one_lt_pow₀ hr_gt (Nat.succ_ne_zero n)
    have hreal_diff :
        (1 : ℝ) < ((genFib s t (n + 2) - genFib s t (n + 1) : ℤ) : ℝ) := by
      push_cast [intCast_genFib]
      linarith [mul_nonneg (by linarith : 0 ≤ r - 1) hu_nn]
    have hint_gt : 1 < genFib s t (n + 2) - genFib s t (n + 1) := by exact_mod_cast hreal_diff
    omega

/-- Nonnegativity `0 ≤ {n}_{|s|, t}` in `ℤ` for all `n : ℕ` whenever `0 ≤ s ^ 2 + 4 * t`. -/
theorem genFib_abs_nonneg_of_disc_nonneg {s t : ℤ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (n : ℕ) :
    0 ≤ genFib |s| t n := by
  have hnn := genFib_nonneg_of_disc_nonneg (abs_nonneg (s : ℝ))
    (by rw [sq_abs]; exact_mod_cast hΔ : (0 : ℝ) ≤ |(s : ℝ)| ^ 2 + 4 * (t : ℝ)) n
  rw [← intCast_genFib_abs] at hnn; exact_mod_cast hnn

/-- Positivity `1 ≤ {n}_{|s|, t}` in `ℤ` for all `n ≥ 1` whenever `s ≠ 0` and
`0 ≤ s ^ 2 + 4 * t`. -/
theorem one_le_genFib_abs_of_disc_nonneg {s t : ℤ} (hs : s ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ genFib |s| t n := by
  have hpos := genFib_pos_of_disc_nonneg (abs_pos.mpr (by exact_mod_cast hs : (s : ℝ) ≠ 0))
    (by rw [sq_abs]; exact_mod_cast hΔ : (0 : ℝ) ≤ |(s : ℝ)| ^ 2 + 4 * (t : ℝ)) hn
  rw [← intCast_genFib_abs] at hpos
  have hint : 0 < genFib |s| t n := by exact_mod_cast hpos
  omega

/-- **Strict monotonicity on all of `ℕ` when `|s| ≥ 2`.** For `s, t : ℤ` with `t ≠ 0`, `2 ≤ |s|`,
and `0 < s ^ 2 + 4 * t`, `{n}_{|s|, t}` is strictly increasing on all of `ℕ`. -/
theorem strictMono_genFib_abs_of_two_le {s t : ℤ} (ht : t ≠ 0) (hs2 : 2 ≤ |s|)
    (hΔ : 0 < s ^ 2 + 4 * t) : StrictMono (genFib |s| t) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs2; omega
  rcases lt_or_gt_of_ne ht with htn | htp
  · rcases int_hyperbolic_cases hs0 ht hΔ with ⟨ht1, hs3⟩ | ⟨ht1, _⟩ | ⟨ht1, _⟩
    · cases n with
      | zero => simp
      | succ m =>
        have h := genFib_int_pos_and_step_of_neg_t hs3 ht1 (by rwa [sq_abs]) m
        change genFib |s| t (m + 1) < genFib |s| t (m + 2); omega
    · omega
    · omega
  · cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => rw [genFib_one, genFib_two]; omega
      | succ k =>
        rw [genFib_add_two |s| t (k + 1)]
        have hu1 := one_le_genFib_abs_of_disc_nonneg hs0 hΔ.le (n := k + 2) (by omega)
        have hu0 := one_le_genFib_abs_of_disc_nonneg hs0 hΔ.le (n := k + 1) (by omega)
        change genFib |s| t (k + 2) < |s| * genFib |s| t (k + 2) + t * genFib |s| t (k + 1)
        nlinarith

/-- **Monotonicity on `ℕ` and strict increase for `n ≥ 2` across all integer hyperbolic
parameters.** For all `s, t : ℤ` with `s ≠ 0`, `t ≠ 0`, and `0 < s ^ 2 + 4 * t`, `{n}_{|s|, t}` is
monotone on `ℕ` and strictly increasing on `Set.Ici 2`. -/
theorem strictMonoOn_genFib_abs {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) :
    Monotone (genFib |s| t) ∧ StrictMonoOn (genFib |s| t) (Set.Ici 2) := by
  rcases int_hyperbolic_cases hs ht hΔ with ⟨_, hs3⟩ | ⟨_, hs2⟩ | ⟨ht1, hs1⟩
  · have hsm := strictMono_genFib_abs_of_two_le ht (by omega) hΔ
    exact ⟨hsm.monotone, fun a _ b _ hab ↦ hsm hab⟩
  · have hsm := strictMono_genFib_abs_of_two_le ht hs2 hΔ
    exact ⟨hsm.monotone, fun a _ b _ hab ↦ hsm hab⟩
  · have hstep : ∀ n : ℕ, 2 ≤ n → genFib |s| t n < genFib |s| t (n + 1) := fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [hs1, show k + 2 + 1 = (k + 1) + 2 by omega, genFib_add_two 1 t (k + 1), one_mul]
      have hu : 1 ≤ genFib 1 t (k + 1) := by
        simpa using one_le_genFib_abs_of_disc_nonneg (s := 1) (t := t) (by norm_num)
          (by linarith) (n := k + 1) (by omega)
      change genFib 1 t (k + 2) < genFib 1 t (k + 2) + t * genFib 1 t (k + 1)
      nlinarith
    have hmono : Monotone (genFib |s| t) := monotone_nat_of_le_succ fun n ↦ by
      cases n with
      | zero => simp
      | succ m =>
        cases m with | zero => simp [hs1] | succ k => exact (hstep (k + 2) (by omega)).le
    exact ⟨hmono, fun a ha b _ hab ↦ Nat.le_induction (hstep a ha)
      (fun m hm ihm ↦ lt_trans ihm (hstep m (le_trans (Set.mem_Ici.mp ha) (Nat.le_of_succ_le hm))))
      b (Nat.succ_le_of_lt hab)⟩

/-- **Strict gap `{n + 1}_{|s|, t} > {n}_{|s|, t} + 1` for `n ≥ 2` when `|s| ≥ 2`.** For `s, t : ℤ`
with `t ≠ 0`, `2 ≤ |s|`, and `0 < s ^ 2 + 4 * t`, `{n + 1}_{|s|, t} > {n}_{|s|, t} + 1` holds for
all `n ≥ 2`. -/
theorem genFib_abs_add_one_lt_succ_of_two_le_abs {s t : ℤ} (ht : t ≠ 0) (hs2 : 2 ≤ |s|)
    (hΔ : 0 < s ^ 2 + 4 * t) {n : ℕ} (hn : 2 ≤ n) :
    genFib |s| t n + 1 < genFib |s| t (n + 1) := by
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs2; omega
  rcases lt_or_gt_of_ne ht with htn | htp
  · rcases int_hyperbolic_cases hs0 ht hΔ with ⟨ht1, hs3⟩ | ⟨ht1, _⟩ | ⟨ht1, _⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
      have h := genFib_int_pos_and_step_of_neg_t hs3 ht1 (by rwa [sq_abs]) m
      change genFib |s| t (m + 1) + 1 < genFib |s| t (m + 2); omega
    · omega
    · omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, genFib_add_two |s| t (k + 1)]
    have hu2 : 2 ≤ genFib |s| t (k + 2) := by
      have hmono := (strictMono_genFib_abs_of_two_le ht hs2 hΔ).monotone (show 2 ≤ k + 2 by omega)
      rw [genFib_two] at hmono; omega
    have hu1 := one_le_genFib_abs_of_disc_nonneg hs0 hΔ.le (n := k + 1) (by omega)
    change genFib |s| t (k + 2) + 1 < |s| * genFib |s| t (k + 2) + t * genFib |s| t (k + 1)
    nlinarith

/-- **Strict gap `{n + 1}_{|s|, t} > {n}_{|s|, t} + 1` for `n ≥ 2` when `t ≥ 2` and `s ≠ 0`.** For
`s, t : ℤ` with `s ≠ 0` and `2 ≤ t`, `{n + 1}_{|s|, t} > {n}_{|s|, t} + 1` holds for all `n ≥ 2`.
-/
theorem genFib_abs_add_one_lt_succ_of_two_le_t {s t : ℤ} (hs : s ≠ 0) (ht2 : 2 ≤ t)
    {n : ℕ} (hn : 2 ≤ n) : genFib |s| t n + 1 < genFib |s| t (n + 1) := by
  have hΔ : 0 < s ^ 2 + 4 * t := by nlinarith [sq_nonneg s]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 + 1 = (k + 1) + 2 by omega, genFib_add_two |s| t (k + 1)]
  have hs1 : 1 ≤ |s| := Int.one_le_abs hs
  have hu2 := one_le_genFib_abs_of_disc_nonneg hs hΔ.le (n := k + 2) (by omega)
  have hu1 := one_le_genFib_abs_of_disc_nonneg hs hΔ.le (n := k + 1) (by omega)
  change genFib |s| t (k + 2) + 1 < |s| * genFib |s| t (k + 2) + t * genFib |s| t (k + 1)
  nlinarith

/-- **Universal hyperbolic gap `{n + 1}_{|s|, t} > {n}_{|s|, t} + 1` for `n ≥ 4`.** For all
`s, t : ℤ` with `s ≠ 0`, `t ≠ 0`, and `0 < s ^ 2 + 4 * t`, `{n + 1}_{|s|, t} > {n}_{|s|, t} + 1`
holds for all `n ≥ 4`. -/
theorem genFib_abs_add_one_lt_succ {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {n : ℕ} (hn : 4 ≤ n) :
    genFib |s| t n + 1 < genFib |s| t (n + 1) := by
  rcases int_hyperbolic_cases hs ht hΔ with ⟨_, hs3⟩ | ⟨_, hs2⟩ | ⟨ht1, hs1⟩
  · exact genFib_abs_add_one_lt_succ_of_two_le_abs ht (by omega) hΔ (by omega)
  · exact genFib_abs_add_one_lt_succ_of_two_le_abs ht hs2 hΔ (by omega)
  · rcases eq_or_lt_of_le ht1 with rfl | ht2
    · rw [hs1, genFib_one_one_eq_fib, genFib_one_one_eq_fib]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have hfib3 : 2 ≤ Nat.fib (k + 3) :=
        le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono (by omega))
      rw [show k + 4 + 1 = k + 5 by omega, show Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4)
        from Nat.fib_add_two]
      push_cast; omega
    · exact genFib_abs_add_one_lt_succ_of_two_le_t hs (by omega) (by omega)

/-- **Linear lower bound `n ≤ {n}_{|s|, t}` on all of `ℕ` when `|s| ≥ 2`.** For `s, t : ℤ` with
`t ≠ 0`, `2 ≤ |s|`, and `0 < s ^ 2 + 4 * t`, `n ≤ {n}_{|s|, t}` holds for all `n : ℕ`. -/
theorem le_genFib_abs_of_two_le_abs {s t : ℤ} (ht : t ≠ 0) (hs2 : 2 ≤ |s|)
    (hΔ : 0 < s ^ 2 + 4 * t) (n : ℕ) : (n : ℤ) ≤ genFib |s| t n := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simpa using hs2
      | succ j =>
        have hgap := genFib_abs_add_one_lt_succ_of_two_le_abs ht hs2 hΔ (n := j + 2) (by omega)
        change ((j + 2 : ℕ) : ℤ) ≤ genFib |s| t (j + 2) at ih
        change ((j + 2 + 1 : ℕ) : ℤ) ≤ genFib |s| t (j + 2 + 1); push_cast; omega

/-- **Linear lower bound `n ≤ {n}_{|s|, t}` for `n ≠ 2` when `t ≥ 2`.** When `s ≠ 0` and `2 ≤ t`,
`n ≤ {n}_{|s|, t}` holds for all `n ≠ 2`. -/
theorem le_genFib_abs_of_two_le_t {s t : ℤ} (hs : s ≠ 0) (ht2 : 2 ≤ t) {n : ℕ} (hn : n ≠ 2) :
    (n : ℤ) ≤ genFib |s| t n := by
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    induction k with
    | zero =>
      simp only [zero_add, Nat.cast_ofNat, genFib_three_sq]
      have hs1 : 1 ≤ |s| ^ 2 := by nlinarith [Int.one_le_abs hs]
      omega
    | succ k ih =>
      have hgap := genFib_abs_add_one_lt_succ_of_two_le_t hs ht2 (n := k + 3) (by omega)
      have hprev := ih (by omega)
      rw [show k + 1 + 3 = k + 3 + 1 by omega]; push_cast at hprev ⊢; omega

/-- **Universal hyperbolic linear lower bound `n ≤ {n}_{|s|, t}` for `n ≥ 5`.** For all `s, t : ℤ`
with `s ≠ 0`, `t ≠ 0`, and `0 < s ^ 2 + 4 * t`, `n ≤ {n}_{|s|, t}` holds for all `n ≥ 5`. -/
theorem le_genFib_abs_of_five_le {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {n : ℕ} (hn : 5 ≤ n) : (n : ℤ) ≤ genFib |s| t n := by
  rcases int_hyperbolic_cases hs ht hΔ with ⟨_, hs3⟩ | ⟨_, hs2⟩ | ⟨ht1, hs1⟩
  · exact le_genFib_abs_of_two_le_abs ht (by omega) hΔ n
  · exact le_genFib_abs_of_two_le_abs ht hs2 hΔ n
  · rcases eq_or_lt_of_le ht1 with rfl | ht2
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      induction k with
      | zero => rw [hs1, genFib_one_one_eq_fib]; decide
      | succ k ih =>
        have hgap := genFib_abs_add_one_lt_succ hs ht hΔ (n := k + 5) (by omega)
        have hprev := ih (by omega)
        rw [show k + 1 + 5 = k + 5 + 1 by omega]; push_cast at hprev ⊢; omega
    · exact le_genFib_abs_of_two_le_t hs (by omega) (by omega)

/-- Strict linear dominance `n < {n}_{|s|, t}` for all `n ≥ 6` whenever `s, t : ℤ` satisfy
`s ≠ 0`, `t ≠ 0`, and `0 < s ^ 2 + 4 * t`. -/
theorem lt_genFib_abs_of_six_le {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {n : ℕ} (hn : 6 ≤ n) : (n : ℤ) < genFib |s| t n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hle := le_genFib_abs_of_five_le hs ht hΔ (n := m) (by omega)
  have hgap := genFib_abs_add_one_lt_succ hs ht hΔ (n := m) (by omega)
  push_cast; omega

/-- Lower bound `2 ≤ {n}_{|s|, t}` for all `n ≥ 3` whenever `s, t : ℤ` satisfy `s ≠ 0`, `t ≠ 0`,
and `0 < s ^ 2 + 4 * t`. -/
theorem two_le_genFib_abs_of_three_le {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {n : ℕ} (hn : 3 ≤ n) : 2 ≤ genFib |s| t n := by
  have hmono := (strictMonoOn_genFib_abs hs ht hΔ).1 hn
  suffices h3 : 2 ≤ genFib |s| t 3 by omega
  rcases int_hyperbolic_cases hs ht hΔ with ⟨ht1, hs3⟩ | ⟨ht1, hs2⟩ | ⟨ht1, hs1⟩
  · have h := genFib_int_pos_and_step_of_neg_t hs3 ht1 (by rwa [sq_abs]) 1
    change 2 ≤ genFib |s| t 3 - genFib |s| t 2 at h; rw [genFib_two] at h; omega
  · rw [genFib_three_sq]; nlinarith
  · rw [genFib_three_sq, hs1]; omega

/-- **Small-index boundary counterexample on Fibonacci `(s, t) = (1, 1)`.** The parameters
`(s, t) = (1, 1)` satisfy `s ≠ 0`, `t ≠ 0`, `s ^ 2 + 4 * t = 5 > 0`, `|q| ≠ 1`, `|s| ≥ 1`, and
`|s| + t = 2 > 1`, yet `{1}_{1,1} = {2}_{1,1} = 1`, `{3}_{1,1} = {2}_{1,1} + 1`,
`{4}_{1,1} = {3}_{1,1} + 1`, and `{n}_{1,1} < n` for `n = 2, 3, 4`. -/
theorem counterexample_lemma_prop_nst_fib :
    (1 : ℤ) ≠ 0 ∧ (1 : ℤ) ≠ 0 ∧ 0 < (1 : ℤ) ^ 2 + 4 * 1 ∧ |qRatio 1 1| ≠ 1 ∧
      |(1 : ℤ)| + 1 > 1 ∧ |(1 : ℤ)| ≥ 1 ∧ ¬ StrictMono (genFib |(1 : ℤ)| 1) ∧
      ¬ (genFib |(1 : ℤ)| 1 2 + 1 < genFib |(1 : ℤ)| 1 3) ∧
      ¬ (genFib |(1 : ℤ)| 1 3 + 1 < genFib |(1 : ℤ)| 1 4) ∧
      ¬ ((2 : ℤ) ≤ genFib |(1 : ℤ)| 1 2) ∧ ¬ ((3 : ℤ) ≤ genFib |(1 : ℤ)| 1 3) ∧
      ¬ ((4 : ℤ) ≤ genFib |(1 : ℤ)| 1 4) := by
  have hq : |qRatio 1 1| ≠ 1 := abs_qRatio_ne_one_of_ne_zero_of_disc_pos (by norm_num)
    (by norm_num) (phiST_pos_of_pos (by norm_num)).ne'
  refine ⟨by norm_num, by norm_num, by norm_num, hq, by decide, by decide,
    fun hsm ↦ ?_, by decide, by decide, by decide, by decide, by decide⟩
  have h12 := hsm (show 1 < 2 by norm_num); simp at h12

/-- **Sharpness witness for the standing `t ≠ 0` hypothesis in integer monotonicity.** For
`(s, t) = (1, 0)`, `s ≠ 0`, `s ^ 2 + 4 * t = 1 > 0`, and `|qRatio 1 0| = 0 ≠ 1`, yet
`{n}_{|1|, 0} = 1` for all `n ≥ 1`. -/
theorem not_strictMono_genFib_t_zero_witness :
    (1 : ℤ) ≠ 0 ∧ 0 < (1 : ℤ) ^ 2 + 4 * 0 ∧ |qRatio 1 0| ≠ 1 ∧
      (∀ n : ℕ, 1 ≤ n → genFib |(1 : ℤ)| 0 n = 1) ∧ ¬ StrictMono (genFib |(1 : ℤ)| 0) := by
  have hq : |qRatio 1 0| ≠ 1 := abs_qRatio_ne_one_of_ne_zero_of_disc_pos (by norm_num)
    (by norm_num) (phiST_pos_of_pos (by norm_num)).ne'
  have hconst : ∀ n : ℕ, 1 ≤ n → genFib |(1 : ℤ)| 0 n = 1 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show |(1 : ℤ)| = 1 by decide, genFib_add_two 1 0 m, one_mul, zero_mul, add_zero]
      simpa using ih (by omega)
  refine ⟨by norm_num, by norm_num, hq, hconst, fun hsm ↦ ?_⟩
  have h12 := hsm (show 1 < 2 by norm_num)
  rw [hconst 1 (by omega), hconst 2 (by omega)] at h12; exact lt_irrefl 1 h12

end IntegerGrowthBounds

/-! ### Generalized fibotorials `{n}_{s,t}!` and `(s, t)`-Fibonomial coefficients -/

section FibotorialSemiring

variable {R : Type*} [Semiring R]

/-- The generalized `(s, t)`-factorial (fibotorial)
`{n}_{s,t}! = {1}_{s,t} * {2}_{s,t} * ⋯ * {n}_{s,t}` over a semiring `R`, defined recursively by
`{0}_{s,t}! = 1` and `{n + 1}_{s,t}! = {n}_{s,t}! * {n + 1}_{s,t}`. -/
def genFibFactorial (s t : R) : ℕ → R
  | 0 => 1
  | n + 1 => genFibFactorial s t n * genFib s t (n + 1)

/-- Recursive unfolding equation for `genFibFactorial`. -/
theorem genFibFactorial_def (s t : R) (n : ℕ) :
    genFibFactorial s t n = match n with
      | 0 => 1
      | n + 1 => genFibFactorial s t n * genFib s t (n + 1) := by cases n <;> rfl

@[simp, grind =] theorem genFibFactorial_zero (s t : R) : genFibFactorial s t 0 = 1 := rfl

@[grind =]
theorem genFibFactorial_succ (s t : R) (n : ℕ) :
    genFibFactorial s t (n + 1) = genFibFactorial s t n * genFib s t (n + 1) := rfl

@[simp, grind =]
theorem genFibFactorial_one (s t : R) : genFibFactorial s t 1 = 1 := by simp [genFibFactorial_succ]

@[simp]
theorem genFibFactorial_two (s t : R) : genFibFactorial s t 2 = s := by simp [genFibFactorial_succ]

/-- Semiring homomorphisms commute with `genFibFactorial`. -/
theorem map_genFibFactorial {S : Type*} [Semiring S] (f : R →+* S) (s t : R) (n : ℕ) :
    f (genFibFactorial s t n) = genFibFactorial (f s) (f t) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [genFibFactorial_succ, genFibFactorial_succ, map_mul, ih, map_genFib]

@[norm_cast]
theorem natCast_genFibFactorial (s t n : ℕ) :
    ((genFibFactorial s t n : ℕ) : R) = genFibFactorial (s : R) (t : R) n :=
  map_genFibFactorial (Nat.castRingHom R) s t n

end FibotorialSemiring

private lemma prod_Icc_mul_prod_Ioc {M : Type*} [CommMonoid M] (f : ℕ → M) {k n : ℕ}
    (hkn : k ≤ n) :
    (∏ h ∈ Finset.Icc 1 k, f h) * (∏ h ∈ Finset.Ioc k n, f h) = ∏ h ∈ Finset.Icc 1 n, f h := by
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Ioc k n) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
  have hunion : Finset.Icc 1 k ∪ Finset.Ioc k n = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.prod_union hdisj, hunion]

private lemma choose_two_add_choose_two_add_mul {n k : ℕ} (hkn : k ≤ n) :
    k.choose 2 + (n - k).choose 2 + k * (n - k) = n.choose 2 := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have ihk := ih (Nat.lt_succ_iff.mp hlt)
      rw [show n + 1 - k = (n - k) + 1 by omega,
        show ((n - k) + 1).choose 2 = (n - k).choose 2 + (n - k) by
          rw [Nat.choose_succ_succ (n - k) 1, Nat.choose_one_right, add_comm],
        show (n + 1).choose 2 = n.choose 2 + n by
          rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm],
        show k * ((n - k) + 1) = k * (n - k) + k by ring]
      omega

section FibotorialCommRing

variable {R : Type*} [CommRing R]

@[norm_cast]
theorem intCast_genFibFactorial (s t : ℤ) (n : ℕ) :
    ((genFibFactorial s t n : ℤ) : R) = genFibFactorial (s : R) (t : R) n :=
  map_genFibFactorial (Int.castRingHom R) s t n

/-- Product representation `{n}_{s,t}! = ∏ k ∈ Finset.Icc 1 n, {k}_{s,t}` over any commutative
ring `R`. -/
theorem genFibFactorial_eq_prod (s t : R) (n : ℕ) :
    genFibFactorial s t n = ∏ k ∈ Finset.Icc 1 n, genFib s t k := by
  induction n with
  | zero => simp
  | succ n ih => rw [genFibFactorial_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Factorization `{k}_{s,t}! * ∏ j ∈ Finset.Ioc k n, {j}_{s,t} = {n}_{s,t}!` for `k ≤ n`. -/
theorem genFibFactorial_mul_prod_Ioc (s t : R) {k n : ℕ} (hkn : k ≤ n) :
    genFibFactorial s t k * (∏ j ∈ Finset.Ioc k n, genFib s t j) = genFibFactorial s t n := by
  rw [genFibFactorial_eq_prod, genFibFactorial_eq_prod]
  exact prod_Icc_mul_prod_Ioc (genFib s t) hkn

/-- Divisibility `{k}_{s,t}! ∣ {n}_{s,t}!` over any commutative ring `R` whenever `k ≤ n`. -/
theorem genFibFactorial_dvd_of_le (s t : R) {k n : ℕ} (hkn : k ≤ n) :
    genFibFactorial s t k ∣ genFibFactorial s t n :=
  ⟨∏ j ∈ Finset.Ioc k n, genFib s t j, (genFibFactorial_mul_prod_Ioc s t hkn).symm⟩

/-- At `(s, t) = (2, -1)`, `{n}_{2, -1}!` equals the classical factorial `n!` cast into `R`. -/
@[simp]
theorem genFibFactorial_two_neg_one (n : ℕ) :
    genFibFactorial (2 : R) (-1) n = (Nat.factorial n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFibFactorial_succ, ih, genFib_two_neg_one, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- At `(s, t) = (1, 1)`, `{n}_{1, 1}!` equals `∏ k ∈ Finset.Icc 1 n, F_k`. -/
theorem genFibFactorial_one_one_eq_prod_fib (n : ℕ) :
    genFibFactorial (1 : R) 1 n = ∏ k ∈ Finset.Icc 1 n, (Nat.fib k : R) := by
  rw [genFibFactorial_eq_prod]; exact Finset.prod_congr rfl fun k _ ↦ genFib_one_one_eq_fib k

/-- **Factorial scaling identity.** Over any commutative ring `R`, for all `a, s, t : R` and all
`n : ℕ`, `{n}_{a * s, a ^ 2 * t}! = a ^ (n.choose 2) * {n}_{s, t}!`. -/
theorem genFibFactorial_scale (a s t : R) (n : ℕ) :
    genFibFactorial (a * s) (a ^ 2 * t) n = a ^ (n.choose 2) * genFibFactorial s t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFibFactorial_succ, genFibFactorial_succ, ih, genFib_scale_succ,
      show (n + 1).choose 2 = n.choose 2 + n by
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm], pow_add]; ring

/-- **Alternating fibotorial sign identity.** Over any commutative ring `R`,
`{n}_{-s, t}! = (-1) ^ (n.choose 2) * {n}_{s, t}!`. -/
theorem genFibFactorial_neg_left (s t : R) (n : ℕ) :
    genFibFactorial (-s) t n = (-1 : R) ^ (n.choose 2) * genFibFactorial s t n := by
  simpa using genFibFactorial_scale (-1 : R) s t n

/-- **Division-free `(s, t)`-Fibonomial coefficient over a commutative ring.** Defined via the
generalized Pascal recurrence associated with `genFib_add_one`. -/
def fibonomialRing (s t : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    t * genFib s t k * fibonomialRing s t n (k + 1) +
      genFib s t (n - k + 1) * fibonomialRing s t n k

/-- Structural unfolding equation for `fibonomialRing`. -/
theorem fibonomialRing_def (s t : R) (n k : ℕ) :
    fibonomialRing s t n k = match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 =>
        t * genFib s t k * fibonomialRing s t n (k + 1) +
          genFib s t (n - k + 1) * fibonomialRing s t n k := by cases n <;> cases k <;> rfl

@[simp, grind =]
theorem fibonomialRing_zero_right (s t : R) (n : ℕ) : fibonomialRing s t n 0 = 1 := by
  cases n <;> rfl

@[simp, grind =]
theorem fibonomialRing_zero_left_succ (s t : R) (k : ℕ) : fibonomialRing s t 0 (k + 1) = 0 := rfl

@[grind =]
theorem fibonomialRing_succ_succ (s t : R) (n k : ℕ) :
    fibonomialRing s t (n + 1) (k + 1) =
      t * genFib s t k * fibonomialRing s t n (k + 1) +
        genFib s t (n - k + 1) * fibonomialRing s t n k := rfl

@[simp, grind =]
theorem fibonomialRing_eq_zero_of_lt (s t : R) {n k : ℕ} (h : n < k) :
    fibonomialRing s t n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [fibonomialRing_succ_succ, ih (by omega), ih (by omega)]; ring

@[simp, grind =]
theorem fibonomialRing_self (s t : R) (n : ℕ) : fibonomialRing s t n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fibonomialRing_succ_succ, fibonomialRing_eq_zero_of_lt s t (Nat.lt_succ_self n),
      Nat.sub_self, zero_add, genFib_one, ih]; ring

/-- Ring homomorphisms commute with `fibonomialRing`. -/
theorem map_fibonomialRing {S : Type*} [CommRing S] (f : R →+* S) (s t : R) (n k : ℕ) :
    f (fibonomialRing s t n k) = fibonomialRing (f s) (f t) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp only [fibonomialRing_succ_succ, map_add, map_mul, map_genFib, ih]

/-- **Denominator-cleared `(s, t)`-Fibonomial identity over any commutative ring.** For `k ≤ n`,
`fibonomialRing s t n k * ({k}_{s,t}! * {n - k}_{s,t}!) = {n}_{s,t}!`. -/
theorem fibonomialRing_mul_genFibFactorial (s t : R) {n k : ℕ} (h : k ≤ n) :
    fibonomialRing s t n k * (genFibFactorial s t k * genFibFactorial s t (n - k)) =
      genFibFactorial s t n := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : k = n := by omega
        simp
      · have hfnk : genFibFactorial s t (n + 1 - (k + 1)) =
            genFibFactorial s t (n - (k + 1)) * genFib s t (n - k) := by
          rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, genFibFactorial_succ,
            show (n - (k + 1)) + 1 = n - k by omega]
        have hstep : fibonomialRing s t (n + 1) (k + 1) *
            (genFibFactorial s t (k + 1) * genFibFactorial s t (n + 1 - (k + 1))) =
          t * genFib s t k * genFib s t (n - k) *
            (fibonomialRing s t n (k + 1) *
              (genFibFactorial s t (k + 1) * genFibFactorial s t (n - (k + 1)))) +
          genFib s t (n - k + 1) * genFib s t (k + 1) *
            (fibonomialRing s t n k *
              (genFibFactorial s t k * genFibFactorial s t (n - k))) := by
          rw [fibonomialRing_succ_succ, add_mul]
          congr 1
          · rw [hfnk]; ring
          · rw [show n + 1 - (k + 1) = n - k by omega, genFibFactorial_succ s t k]; ring
        rw [hstep, ih (by omega), ih (by omega),
          show t * genFib s t k * genFib s t (n - k) * genFibFactorial s t n +
            genFib s t (n - k + 1) * genFib s t (k + 1) * genFibFactorial s t n =
            genFibFactorial s t n *
              (genFib s t (n - k + 1) * genFib s t (k + 1) +
                t * genFib s t (n - k) * genFib s t k) by ring,
          ← genFib_add_one s t (n - k) k, show n - k + k + 1 = n + 1 by omega,
          ← genFibFactorial_succ]

end FibotorialCommRing

section FibonomialField

variable {K : Type*} [Field K]

/-- **The `(s, t)`-Fibonomial coefficient**
`{n}_{s,t}! / ({k}_{s,t}! * {n - k}_{s,t}!)` for `k ≤ n` (`0` for `n < k`) over a field `K`. -/
def fibonomial (s t : K) (n k : ℕ) : K :=
  if k ≤ n then genFibFactorial s t n / (genFibFactorial s t k * genFibFactorial s t (n - k))
  else 0

/-- Definitional formula for `fibonomial`. -/
theorem fibonomial_def (s t : K) (n k : ℕ) :
    fibonomial s t n k =
      if k ≤ n then genFibFactorial s t n / (genFibFactorial s t k * genFibFactorial s t (n - k))
      else 0 := rfl

/-- Quotient evaluation of `fibonomial s t n k` when `k ≤ n`. -/
theorem fibonomial_of_le (s t : K) {n k : ℕ} (hkn : k ≤ n) :
    fibonomial s t n k =
      genFibFactorial s t n / (genFibFactorial s t k * genFibFactorial s t (n - k)) := by
  rw [fibonomial_def, ite_eq_left_iff.mpr fun h ↦ absurd hkn h]

@[simp, grind =]
theorem fibonomial_of_lt (s t : K) {n k : ℕ} (h : n < k) : fibonomial s t n k = 0 := by
  rw [fibonomial_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)]

/-- Symmetry `{n \\choose n - k}_{s,t} = {n \\choose k}_{s,t}` for `k ≤ n`. -/
theorem fibonomial_sub_self (s t : K) {n k : ℕ} (hkn : k ≤ n) :
    fibonomial s t n (n - k) = fibonomial s t n k := by
  rw [fibonomial_of_le s t (Nat.sub_le n k), fibonomial_of_le s t hkn, Nat.sub_sub_self hkn,
    mul_comm]

/-- Whenever `{m}_{s,t} ≠ 0` for all `1 ≤ m ≤ n`, `fibonomial s t n k` coincides with the
division-free Pascal polynomial `fibonomialRing s t n k` for every `k : ℕ`. -/
theorem fibonomial_eq_fibonomialRing {s t : K} {n : ℕ}
    (hne : ∀ m ∈ Finset.Icc 1 n, genFib s t m ≠ 0) (k : ℕ) :
    fibonomial s t n k = fibonomialRing s t n k := by
  rcases le_or_gt k n with hkn | hlt
  · rw [fibonomial_of_le s t hkn]
    have hfk : genFibFactorial s t k ≠ 0 := by
      rw [genFibFactorial_eq_prod]
      exact Finset.prod_ne_zero_iff.mpr fun m hm ↦
        hne m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, le_trans (Finset.mem_Icc.mp hm).2 hkn⟩)
    have hfnk : genFibFactorial s t (n - k) ≠ 0 := by
      rw [genFibFactorial_eq_prod]
      exact Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; exact hne m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
    rw [div_eq_iff (mul_ne_zero hfk hfnk)]
    exact (fibonomialRing_mul_genFibFactorial s t hkn).symm
  · rw [fibonomial_of_lt s t hlt, fibonomialRing_eq_zero_of_lt s t hlt]

end FibonomialField

/-! ### Real and complex specializations of fibotorials and Fibonomial coefficients -/

section RealAndComplexFibotorials

theorem intCast_genFibFactorial_abs (s t : ℤ) (n : ℕ) :
    ((genFibFactorial |s| t n : ℤ) : ℝ) = genFibFactorial |(s : ℝ)| (t : ℝ) n := by
  rw [intCast_genFibFactorial, Int.cast_abs]

/-- Positivity `0 < {n}_{s,t}!` whenever `0 < s` and `0 ≤ s ^ 2 + 4 * t`. -/
theorem genFibFactorial_pos_of_disc_nonneg {s t : ℝ} (hs : 0 < s) (hΔ : 0 ≤ s ^ 2 + 4 * t)
    (n : ℕ) : 0 < genFibFactorial s t n := by
  rw [genFibFactorial_eq_prod]
  exact Finset.prod_pos fun k hk ↦ genFib_pos_of_disc_nonneg hs hΔ (Finset.mem_Icc.mp hk).1

/-- Nonvanishing `{n}_{s,t}! ≠ 0` whenever `s ≠ 0` and `0 ≤ s ^ 2 + 4 * t`. -/
theorem genFibFactorial_ne_zero_of_disc_nonneg {s t : ℝ} (hs : s ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t)
    (n : ℕ) : genFibFactorial s t n ≠ 0 := by
  rw [genFibFactorial_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
    genFib_ne_zero_of_disc_nonneg hs hΔ (Finset.mem_Icc.mp hk).1

/-- Integer positivity `1 ≤ {n}_{|s|, t}!` in `ℤ` whenever `s ≠ 0` and `0 ≤ s ^ 2 + 4 * t`. -/
theorem one_le_genFibFactorial_abs_of_disc_nonneg {s t : ℤ} (hs : s ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) (n : ℕ) : 1 ≤ genFibFactorial |s| t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFibFactorial_succ]
    have hu := one_le_genFib_abs_of_disc_nonneg hs hΔ (n := n + 1) (by omega)
    nlinarith

/-- **Absolute value of fibotorials (`0 ≤ s ^ 2 + 4 * t`).** Whenever `0 ≤ s ^ 2 + 4 * t`,
`|{n}_{s,t}!| = {n}_{|s|,t}!` for all `s, t : ℝ` and `n : ℕ`. -/
theorem abs_genFibFactorial_eq {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (n : ℕ) :
    |genFibFactorial s t n| = genFibFactorial |s| t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFibFactorial_succ, genFibFactorial_succ, abs_mul, ih, abs_genFib_eq hΔ (n + 1)]

/-- Bridge to `QAnalogue.qFactorial`: when `0 ≤ s ^ 2 + 4 * t` and `φ_{s,t} ≠ 0`,
`{n}_{s,t}! = φ_{s,t} ^ (n.choose 2) * [n]_q!`. -/
theorem genFibFactorial_eq_qFactorial {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (hφ : phiST s t ≠ 0)
    (n : ℕ) :
    genFibFactorial s t n = phiST s t ^ (n.choose 2) * QAnalogue.qFactorial (qRatio s t) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFibFactorial_succ, QAnalogue.qFactorial_succ, ih, genFib_eq_qInt_succ hΔ hφ n,
      show (n + 1).choose 2 = n.choose 2 + n by
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm], pow_add]; ring

/-- **Integrality of `(s, t)`-Fibonomial coefficients.** For `s, t : ℤ` with `s ≠ 0` and
`0 ≤ s ^ 2 + 4 * t`, `fibonomial (s : ℝ) (t : ℝ) n k` equals `((fibonomialRing s t n k : ℤ) : ℝ)`.
-/
theorem fibonomial_intCast_eq_fibonomialRing {s t : ℤ} (hs : s ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t)
    (n k : ℕ) :
    fibonomial (s : ℝ) (t : ℝ) n k = ((fibonomialRing s t n k : ℤ) : ℝ) := by
  have hs_real : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hΔ_real : (0 : ℝ) ≤ (s : ℝ) ^ 2 + 4 * (t : ℝ) := by exact_mod_cast hΔ
  rw [fibonomial_eq_fibonomialRing (fun m hm ↦
    genFib_ne_zero_of_disc_nonneg hs_real hΔ_real (Finset.mem_Icc.mp hm).1) k]
  exact (map_fibonomialRing (Int.castRingHom ℝ) s t n k).symm

private lemma genFibFactorial_two_mul_neg_sq {K : Type*} [Field K] (w : K) (n : ℕ) :
    genFibFactorial (2 * w) (-(w ^ 2)) n = w ^ (n.choose 2) * (Nat.factorial n : K) := by
  have h := genFibFactorial_scale w 2 (-1) n
  rwa [show w * 2 = 2 * w by ring, show w ^ 2 * (-1) = -(w ^ 2) by ring,
    genFibFactorial_two_neg_one] at h

private lemma fibonomial_two_mul_neg_sq {K : Type*} [Field K] [CharZero K] {w : K} (hw : w ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    fibonomial (2 * w) (-(w ^ 2)) n k = w ^ (k * (n - k)) * (n.choose k : K) := by
  have hfk : (Nat.factorial k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : (Nat.factorial (n - k) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hcf : (n.choose k : K) * (Nat.factorial k : K) * (Nat.factorial (n - k) : K) =
      (Nat.factorial n : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [fibonomial_of_le _ _ hkn, genFibFactorial_two_mul_neg_sq w n,
    genFibFactorial_two_mul_neg_sq w k, genFibFactorial_two_mul_neg_sq w (n - k),
    div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hw) hfk)
      (mul_ne_zero (pow_ne_zero _ hw) hfnk)),
    ← choose_two_add_choose_two_add_mul hkn, ← hcf, pow_add, pow_add]; ring

/-- **Real parabolic fibotorial (`Δ = 0`).** When `s ^ 2 + 4 * t = 0`,
`{n}_{s,t}! = (s / 2) ^ (n.choose 2) * n!`. -/
theorem genFibFactorial_parabolic {s t : ℝ} (hΔ : s ^ 2 + 4 * t = 0) (n : ℕ) :
    genFibFactorial s t n = (s / 2) ^ (n.choose 2) * (Nat.factorial n : ℝ) := by
  have h := genFibFactorial_two_mul_neg_sq (s / 2) n
  rwa [show 2 * (s / 2) = s by ring, show -((s / 2) ^ 2) = t by linarith] at h

/-- **Complex parabolic fibotorial (`(±2 * I * ρ, ρ ^ 2)`).** For all `ρ : ℂ` and `n : ℕ`,
`{n}_{±2 * I * ρ, ρ ^ 2}! = (±I * ρ) ^ (n.choose 2) * n!`. -/
theorem genFibFactorial_complex_parabolic (ρ : ℂ) (n : ℕ) :
    genFibFactorial (2 * Complex.I * ρ) (ρ ^ 2) n =
        (Complex.I * ρ) ^ (n.choose 2) * (Nat.factorial n : ℂ) ∧
      genFibFactorial (-2 * Complex.I * ρ) (ρ ^ 2) n =
        (-Complex.I * ρ) ^ (n.choose 2) * (Nat.factorial n : ℂ) := by
  rcases complex_parabolic_params ρ with ⟨hs1, hs2, ht1, ht2⟩
  have h1 := genFibFactorial_two_mul_neg_sq (Complex.I * ρ) n
  have h2 := genFibFactorial_two_mul_neg_sq (-Complex.I * ρ) n
  rw [hs1, ht1] at h1; rw [hs2, ht2] at h2; exact ⟨h1, h2⟩

/-- **Real parabolic Fibonomial identity (`Δ = 0`).** When `s ^ 2 + 4 * t = 0`, `s ≠ 0`, and
`k ≤ n`, `{n \\choose k}_{s,t} = (s / 2) ^ (k * (n - k)) * (n.choose k)`. -/
theorem fibonomial_parabolic {s t : ℝ} (hΔ : s ^ 2 + 4 * t = 0) (hs : s ≠ 0) {n k : ℕ}
    (hkn : k ≤ n) : fibonomial s t n k = (s / 2) ^ (k * (n - k)) * (n.choose k : ℝ) := by
  have h := fibonomial_two_mul_neg_sq (div_ne_zero hs two_ne_zero) hkn
  rwa [show 2 * (s / 2) = s by ring, show -((s / 2) ^ 2) = t by linarith] at h

/-- **Complex parabolic Fibonomial identity (`(±2 * I * ρ, ρ ^ 2)`).** For `ρ ≠ 0` in `ℂ` and
`k ≤ n`, `{n \\choose k}_{±2 * I * ρ, ρ ^ 2} = (±I * ρ) ^ (k * (n - k)) * (n.choose k)`. -/
theorem fibonomial_complex_parabolic {ρ : ℂ} (hρ : ρ ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    fibonomial (2 * Complex.I * ρ) (ρ ^ 2) n k =
        (Complex.I * ρ) ^ (k * (n - k)) * (n.choose k : ℂ) ∧
      fibonomial (-2 * Complex.I * ρ) (ρ ^ 2) n k =
        (-Complex.I * ρ) ^ (k * (n - k)) * (n.choose k : ℂ) := by
  rcases complex_parabolic_params ρ with ⟨hs1, hs2, ht1, ht2⟩
  have h1 := fibonomial_two_mul_neg_sq (mul_ne_zero Complex.I_ne_zero hρ) hkn
  have h2 := fibonomial_two_mul_neg_sq (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hρ) hkn
  rw [hs1, ht1] at h1; rw [hs2, ht2] at h2; exact ⟨h1, h2⟩

/-- **Elliptic fibotorial formula (`Δ < 0`).** Whenever `s ^ 2 + 4 * t < 0`, `{n}_{s,t}!` equals
`(2 / √(-4 * t - s ^ 2)) ^ n * (√(-t)) ^ ((n + 1).choose 2) * ∏ k ∈ Icc 1 n, sin (k * θ)`. -/
theorem genFibFactorial_elliptic {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) (n : ℕ) :
    genFibFactorial s t n =
      (2 / Real.sqrt (-4 * t - s ^ 2)) ^ n *
        LinearRecurrence.horadamEllipticModulus t ^ ((n + 1).choose 2) *
        ∏ k ∈ Finset.Icc 1 n, Real.sin ((k : ℝ) * LinearRecurrence.horadamEllipticAngle s t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFibFactorial_succ, ih, genFib_elliptic_eq_sin hΔ (n + 1),
      Finset.prod_Icc_succ_top (Nat.succ_pos n),
      show (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) by
        rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm], pow_succ, pow_add]
    ring

/-- **Elliptic Fibonomial sine-product formula (`Δ < 0`).** Whenever `s ^ 2 + 4 * t < 0`, `k ≤ n`,
and `sin (h * θ) ≠ 0` on `[1, k]` and `[1, n - k]`, `{n \\choose k}_{s,t}` equals
`(√(-t)) ^ (k * (n - k)) * (∏ h ∈ Ioc k n, sin (h * θ)) / (∏ h ∈ Icc 1 (n - k), sin (h * θ))`. -/
theorem fibonomial_elliptic {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) {n k : ℕ} (hkn : k ≤ n)
    (hsin : ∀ h ∈ Finset.Icc 1 k,
      Real.sin ((h : ℝ) * LinearRecurrence.horadamEllipticAngle s t) ≠ 0)
    (hsin_sub : ∀ h ∈ Finset.Icc 1 (n - k),
      Real.sin ((h : ℝ) * LinearRecurrence.horadamEllipticAngle s t) ≠ 0) :
    fibonomial s t n k =
      LinearRecurrence.horadamEllipticModulus t ^ (k * (n - k)) *
        ((∏ h ∈ Finset.Ioc k n,
            Real.sin ((h : ℝ) * LinearRecurrence.horadamEllipticAngle s t)) /
          (∏ h ∈ Finset.Icc 1 (n - k),
            Real.sin ((h : ℝ) * LinearRecurrence.horadamEllipticAngle s t))) := by
  have ht : t < 0 := by nlinarith [sq_nonneg s]
  have hr : LinearRecurrence.horadamEllipticModulus t ≠ 0 :=
    (LinearRecurrence.horadamEllipticModulus_pos ht).ne'
  have hc : 2 / Real.sqrt (-4 * t - s ^ 2) ≠ 0 :=
    div_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne'
  set θ := LinearRecurrence.horadamEllipticAngle s t
  set r := LinearRecurrence.horadamEllipticModulus t
  set c := 2 / Real.sqrt (-4 * t - s ^ 2)
  have hpk : ∏ h ∈ Finset.Icc 1 k, Real.sin ((h : ℝ) * θ) ≠ 0 := Finset.prod_ne_zero_iff.mpr hsin
  have hpnk : ∏ h ∈ Finset.Icc 1 (n - k), Real.sin ((h : ℝ) * θ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hsin_sub
  have hexp : (k + 1).choose 2 + (n - k + 1).choose 2 + k * (n - k) = (n + 1).choose 2 := by
    have hbase := choose_two_add_choose_two_add_mul hkn
    rw [Nat.choose_succ_succ k 1, Nat.choose_succ_succ (n - k) 1, Nat.choose_succ_succ n 1,
      Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right]
    change (k + k.choose 2) + ((n - k) + (n - k).choose 2) + k * (n - k) = n + n.choose 2
    omega
  rw [fibonomial_of_le s t hkn, genFibFactorial_elliptic hΔ n, genFibFactorial_elliptic hΔ k,
    genFibFactorial_elliptic hΔ (n - k),
    div_eq_iff (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero k hc) (pow_ne_zero _ hr)) hpk)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero (n - k) hc) (pow_ne_zero _ hr)) hpnk)),
    ← prod_Icc_mul_prod_Ioc (fun h : ℕ ↦ Real.sin ((h : ℝ) * θ)) hkn, ← hexp,
    show c ^ n = c ^ k * c ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn],
    pow_add r, pow_add r, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hpnk]
  ring

end RealAndComplexFibotorials

end Papers.arxiv_2406_15930
