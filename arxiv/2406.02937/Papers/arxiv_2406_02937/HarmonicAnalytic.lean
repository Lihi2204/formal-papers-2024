module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kruchinin, Maria Y. Perminova,
   "Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan
   and Harmonic Numbers", arXiv:2406.02937, https://arxiv.org/abs/2406.02937. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2406_02937.Multisections
public import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
public import TauCeti.RingTheory.PowerSeries.EvalAt

/-!
# Real Analytic Generating Functions and Series Evaluations for Harmonic-Fibonacci Products

This module formalizes the real analytic generating function identities and infinite series
evaluations of Vladimir V. Kruchinin and Maria Y. Perminova, *"Identities and Generating Functions
of Products of Generalized Fibonacci numbers, Catalan and Harmonic Numbers"* (`arXiv:2406.02937v1`):

* Real characteristic roots `genFibRootPos` and `genFibRootNeg` and Binet formulas for
  `genFib` and `genLucas` when $a^2 + 4 b > 0$.
* Analytic generating series identities (`main.tex:105-115`)
  $$\sum_{n=0}^\infty F_{a,b}(n) x^n = \frac{x}{1 - a x - b x^2}, \qquad
    \sum_{n=0}^\infty L_{a,b}(n) x^n = \frac{2 - a x}{1 - a x - b x^2}.$$
* Section 3 analytic generating functions $U_1(x, a, b), \dots, U_6(x, a, b)$ (`main.tex:411-478`),
  including the derivative check for $U_3$, the repaired sign in $U_4$ together with a formal
  disproof of the literal sign printed at `main.tex:438-440`, and the exact series evaluations at
  $x = 1 / 2$ (Fibonacci, OEIS A372199) and $x = 1 / 3$ (Pell, OEIS A372210).
* Subsection 4.1 analytic multisection harmonic generating functions (`main.tex:666, 678`) and
  Examples 1 and 3 (`main.tex:685-688, 693-697`).
-/

public section

namespace Papers.arxiv_2406_02937

open PowerSeries

/-! ### Real roots, Binet formulas, and Section 1 analytic generating series (`main.tex:105-115`) -/

section RealRootsAndSection1

/-- Larger real characteristic root $\alpha(a, b) = \frac{a + \sqrt{a^2 + 4 b}}{2}$ of
$t^2 - a t - b = 0$. -/
noncomputable def genFibRootPos (a b : ℝ) : ℝ :=
  (a + Real.sqrt (a ^ 2 + 4 * b)) / 2

/-- Unapplied definitional unfolding for `genFibRootPos`. -/
theorem genFibRootPos_def (a b : ℝ) :
    genFibRootPos a b = (a + Real.sqrt (a ^ 2 + 4 * b)) / 2 := by rfl

/-- Smaller real characteristic root $\beta(a, b) = \frac{a - \sqrt{a^2 + 4 b}}{2}$ of
$t^2 - a t - b = 0$. -/
noncomputable def genFibRootNeg (a b : ℝ) : ℝ :=
  (a - Real.sqrt (a ^ 2 + 4 * b)) / 2

/-- Unapplied definitional unfolding for `genFibRootNeg`. -/
theorem genFibRootNeg_def (a b : ℝ) :
    genFibRootNeg a b = (a - Real.sqrt (a ^ 2 + 4 * b)) / 2 := by rfl

/-- Sum of characteristic roots $\alpha(a, b) + \beta(a, b) = a$. -/
theorem genFibRootPos_add_genFibRootNeg (a b : ℝ) :
    genFibRootPos a b + genFibRootNeg a b = a := by
  rw [genFibRootPos_def, genFibRootNeg_def]
  ring

/-- Difference of characteristic roots $\alpha(a, b) - \beta(a, b) = \sqrt{a^2 + 4 b}$. -/
theorem genFibRootPos_sub_genFibRootNeg (a b : ℝ) :
    genFibRootPos a b - genFibRootNeg a b = Real.sqrt (a ^ 2 + 4 * b) := by
  rw [genFibRootPos_def, genFibRootNeg_def]
  ring

/-- Product of characteristic roots $\alpha(a, b) \beta(a, b) = -b$ when $a^2 + 4 b \ge 0$. -/
theorem genFibRootPos_mul_genFibRootNeg {a b : ℝ} (hdisc : 0 ≤ a ^ 2 + 4 * b) :
    genFibRootPos a b * genFibRootNeg a b = -b := by
  rw [genFibRootPos_def, genFibRootNeg_def]
  have hsq : Real.sqrt (a ^ 2 + 4 * b) ^ 2 = a ^ 2 + 4 * b := Real.sq_sqrt hdisc
  linear_combination -(1 / 4 : ℝ) * hsq

/-- Binet formula for generalized Fibonacci numbers when $a^2 + 4 b > 0$:
$$F_{a,b}(n) = \frac{\alpha(a, b)^n - \beta(a, b)^n}{\sqrt{a^2 + 4 b}}.$$ -/
theorem genFib_eq_binet {a b : ℝ} (hdisc : 0 < a ^ 2 + 4 * b) (n : ℕ) :
    genFib a b n =
      (genFibRootPos a b ^ n - genFibRootNeg a b ^ n) / Real.sqrt (a ^ 2 + 4 * b) := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (genFibRootPos a b) (genFibRootNeg a b) n
  rw [genFibRootPos_sub_genFibRootNeg, genFibRootPos_add_genFibRootNeg,
    genFibRootPos_mul_genFibRootNeg hdisc.le, mul_comm] at h
  rw [genFib_def]
  have hs : Real.sqrt (a ^ 2 + 4 * b) ≠ 0 := Real.sqrt_ne_zero'.mpr hdisc
  exact (eq_div_iff hs).mpr h

/-- Binet formula for generalized Lucas numbers when $a^2 + 4 b \ge 0$:
$$L_{a,b}(n) = \alpha(a, b)^n + \beta(a, b)^n.$$ -/
theorem genLucas_eq_binet {a b : ℝ} (hdisc : 0 ≤ a ^ 2 + 4 * b) (n : ℕ) :
    genLucas a b n = genFibRootPos a b ^ n + genFibRootNeg a b ^ n := by
  have h := LinearRecurrence.lucasV_eq_add_pow (genFibRootPos a b) (genFibRootNeg a b) n
  rw [genFibRootPos_add_genFibRootNeg, genFibRootPos_mul_genFibRootNeg hdisc] at h
  rw [genLucas_def]
  exact h

private lemma summable_norm_rec_mul_pow {a b x : ℝ} (u : ℕ → ℝ)
    (hrec : ∀ n, u (n + 2) = a * u (n + 1) + b * u n)
    (hx : |a * x| + |b| * x ^ 2 < 1) :
    Summable (fun n ↦ ‖u n * x ^ n‖) := by
  set s : ℝ := |a * x| + |b| * x ^ 2
  have hs0 : 0 ≤ s := by positivity
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have hax : a * x = 0 := by
      have h1 : |a * x| ≤ 0 := by linarith [show 0 ≤ |b| * x ^ 2 by positivity]
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have hbx2 : b * x ^ 2 = 0 := by
      have h1 : |b| * x ^ 2 ≤ 0 := by linarith [abs_nonneg (a * x)]
      have h2 : |b * x ^ 2| ≤ 0 := by
        rwa [abs_mul b (x ^ 2), abs_sq]
      exact abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
    have hzero : ∀ n ∉ ({0, 1} : Finset ℕ), ‖u n * x ^ n‖ = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hterm : u (m + 2) * x ^ (m + 2) = 0 := by
        rw [hrec m]
        calc (a * u (m + 1) + b * u m) * x ^ (m + 2)
          _ = (a * x) * (u (m + 1) * x ^ (m + 1)) + (b * x ^ 2) * (u m * x ^ m) := by ring
          _ = 0 := by rw [hax, hbx2]; ring
      rw [hterm, norm_zero]
    exact summable_of_ne_finset_zero hzero
  · set r : ℝ := Real.sqrt s
    have hr0 : 0 < r := Real.sqrt_pos.mpr hs_pos
    have hr1 : r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hx)
    have hrsq : r ^ 2 = s := Real.sq_sqrt hs0
    set C : ℝ := max |u 0| (|u 1 * x| / r)
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
    have hbound : ∀ n, ‖u n * x ^ n‖ ≤ C * r ^ n := by
      intro n
      rw [Real.norm_eq_abs]
      induction n using Nat.twoStepInduction with
      | zero =>
        simp only [pow_zero, mul_one]
        exact le_max_left _ _
      | one =>
        simp only [pow_one]
        calc |u 1 * x| = (|u 1 * x| / r) * r := (div_mul_cancel₀ _ hr0.ne').symm
          _ ≤ C * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr0.le
      | more k ih0 ih1 =>
        have hstep : |a * x| * r + |b| * x ^ 2 ≤ r ^ 2 := by
          rw [hrsq]
          have hmul : |a * x| * r ≤ |a * x| * 1 :=
            mul_le_mul_of_nonneg_left hr1.le (abs_nonneg _)
          linarith
        calc |u (k + 2) * x ^ (k + 2)|
          _ = |(a * x) * (u (k + 1) * x ^ (k + 1)) + (b * x ^ 2) * (u k * x ^ k)| := by
              rw [hrec k]
              ring_nf
          _ ≤ |(a * x) * (u (k + 1) * x ^ (k + 1))| + |(b * x ^ 2) * (u k * x ^ k)| :=
              abs_add_le _ _
          _ = |a * x| * |u (k + 1) * x ^ (k + 1)| + |b| * x ^ 2 * |u k * x ^ k| := by
              rw [abs_mul (a * x), abs_mul (b * x ^ 2), abs_mul b (x ^ 2), abs_sq]
          _ ≤ |a * x| * (C * r ^ (k + 1)) + |b| * x ^ 2 * (C * r ^ k) := by
              gcongr
          _ = C * r ^ k * (|a * x| * r + |b| * x ^ 2) := by ring
          _ ≤ C * r ^ k * r ^ 2 := by gcongr
          _ = C * r ^ (k + 2) := by ring
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left C)

/-- Norm-summability of $\sum_{n=0}^\infty F_{a,b}(n) x^n$ whenever
$|a x| + |b| x^2 < 1$. -/
theorem summable_norm_genFib_mul_pow_of_abs_lt {a b x : ℝ}
    (hx : |a * x| + |b| * x ^ 2 < 1) :
    Summable (fun n ↦ ‖genFib a b n * x ^ n‖) :=
  summable_norm_rec_mul_pow (genFib a b) (genFib_add_two a b) hx

/-- Norm-summability of $\sum_{n=0}^\infty L_{a,b}(n) x^n$ whenever
$|a x| + |b| x^2 < 1$. -/
theorem summable_norm_genLucas_mul_pow_of_abs_lt {a b x : ℝ}
    (hx : |a * x| + |b| * x ^ 2 < 1) :
    Summable (fun n ↦ ‖genLucas a b n * x ^ n‖) :=
  summable_norm_rec_mul_pow (genLucas a b) (genLucas_add_two a b) hx

private lemma summable_norm_of_coeff_eq_zero {p : ℝ⟦X⟧} {N : ℕ}
    (hp : ∀ n, N ≤ n → PowerSeries.coeff n p = 0) (x : ℝ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n p • x ^ n‖) := by
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [hp n hn]

private lemma evalAt_eq_sum_of_coeff_eq_zero {p : ℝ⟦X⟧} {N : ℕ}
    (hp : ∀ n, N ≤ n → PowerSeries.coeff n p = 0) (x : ℝ) :
    p.evalAt x = ∑ n ∈ Finset.range N, PowerSeries.coeff n p * x ^ n := by
  rw [PowerSeries.evalAt_def, tsum_eq_sum (s := Finset.range N) fun n hn ↦ ?_]
  · simp [smul_eq_mul]
  · rw [Finset.mem_range, not_lt] at hn
    simp [hp n hn]

private lemma coeff_quadratic_poly_eq_zero (a b : ℝ) (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (1 - C a * X - C b * X ^ 2) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, sq,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
  split_ifs <;> simp_all

private lemma summable_norm_quadratic_poly (a b x : ℝ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (1 - C a * X - C b * X ^ 2) • x ^ n‖) :=
  summable_norm_of_coeff_eq_zero (coeff_quadratic_poly_eq_zero a b) x

private lemma evalAt_quadratic_poly (a b x : ℝ) :
    (1 - C a * X - C b * X ^ 2 : ℝ⟦X⟧).evalAt x = 1 - a * x - b * x ^ 2 := by
  rw [evalAt_eq_sum_of_coeff_eq_zero (coeff_quadratic_poly_eq_zero a b),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, map_sub, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_C_mul,
    mul_zero, sub_zero, sq, PowerSeries.coeff_zero_X_mul, Nat.one_ne_zero, PowerSeries.coeff_X,
    mul_one, PowerSeries.coeff_succ_X_mul, Nat.reduceEqDiff, pow_zero, pow_one]
  ring

/-- Analytic generating function for generalized Fibonacci numbers from norm-summability
(`main.tex:105-107`):
$$\sum_{n=0}^\infty F_{a,b}(n) x^n = \frac{x}{1 - a x - b x^2}.$$ -/
theorem hasSum_genFibSeries_of_summable {a b x : ℝ}
    (hf : Summable (fun n ↦ ‖genFib a b n * x ^ n‖))
    (hden : 1 - a * x - b * x ^ 2 ≠ 0) :
    HasSum (fun n ↦ genFib a b n * x ^ n) (x / (1 - a * x - b * x ^ 2)) := by
  have hf' : Summable (fun n ↦ ‖PowerSeries.coeff n (genFibSeries a b) • x ^ n‖) := by
    simpa [smul_eq_mul] using hf
  have hsum := PowerSeries.hasSum_evalAt_of_summable_norm hf'
  have hmul := PowerSeries.evalAt_mul_of_summable_norm (summable_norm_quadratic_poly a b x) hf'
  rw [one_sub_mul_genFibSeries, PowerSeries.evalAt_X, evalAt_quadratic_poly,
    mul_comm (1 - a * x - b * x ^ 2)] at hmul
  have heval : (genFibSeries a b).evalAt x = x / (1 - a * x - b * x ^ 2) :=
    (eq_div_iff hden).mpr hmul.symm
  simpa [smul_eq_mul, heval] using hsum

/-- Analytic generating function for generalized Fibonacci numbers when $|a x| + |b| x^2 < 1$
(`main.tex:105-107`):
$$\sum_{n=0}^\infty F_{a,b}(n) x^n = \frac{x}{1 - a x - b x^2}.$$ -/
theorem hasSum_genFibSeries {a b x : ℝ} (hx : |a * x| + |b| * x ^ 2 < 1) :
    HasSum (fun n ↦ genFib a b n * x ^ n) (x / (1 - a * x - b * x ^ 2)) := by
  have hden : 1 - a * x - b * x ^ 2 ≠ 0 := by
    have hlt : a * x + b * x ^ 2 < 1 := by
      calc a * x + b * x ^ 2 ≤ |a * x| + |b * x ^ 2| := add_le_add (le_abs_self _) (le_abs_self _)
        _ = |a * x| + |b| * x ^ 2 := by rw [abs_mul b (x ^ 2), abs_sq]
        _ < 1 := hx
    linarith
  exact hasSum_genFibSeries_of_summable (summable_norm_genFib_mul_pow_of_abs_lt hx) hden

/-- Analytic generating function for generalized Lucas numbers from norm-summability
(`main.tex:113-115`):
$$\sum_{n=0}^\infty L_{a,b}(n) x^n = \frac{2 - a x}{1 - a x - b x^2}.$$ -/
theorem hasSum_genLucasSeries_of_summable {a b x : ℝ}
    (hl : Summable (fun n ↦ ‖genLucas a b n * x ^ n‖))
    (hden : 1 - a * x - b * x ^ 2 ≠ 0) :
    HasSum (fun n ↦ genLucas a b n * x ^ n) ((2 - a * x) / (1 - a * x - b * x ^ 2)) := by
  have hl' : Summable (fun n ↦ ‖PowerSeries.coeff n (genLucasSeries a b) • x ^ n‖) := by
    simpa [smul_eq_mul] using hl
  have hsum := PowerSeries.hasSum_evalAt_of_summable_norm hl'
  have hmul := PowerSeries.evalAt_mul_of_summable_norm (summable_norm_quadratic_poly a b x) hl'
  have h2 : (2 : ℝ⟦X⟧) = C (2 : ℝ) := by simp [map_ofNat]
  have hrhs : ∀ n, 2 ≤ n → PowerSeries.coeff n (2 - C a * X : ℝ⟦X⟧) = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [h2]
    simp only [map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> simp_all
  have heval_rhs : (2 - C a * X : ℝ⟦X⟧).evalAt x = 2 - a * x := by
    rw [evalAt_eq_sum_of_coeff_eq_zero hrhs, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, h2]
    simp only [zero_add, map_sub, PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_C_mul,
      Nat.zero_ne_one, Nat.one_ne_zero, PowerSeries.coeff_X, mul_one, pow_zero, pow_one]
    ring
  rw [one_sub_mul_genLucasSeries, heval_rhs, evalAt_quadratic_poly,
    mul_comm (1 - a * x - b * x ^ 2)] at hmul
  have heval : (genLucasSeries a b).evalAt x = (2 - a * x) / (1 - a * x - b * x ^ 2) :=
    (eq_div_iff hden).mpr hmul.symm
  simpa [smul_eq_mul, heval] using hsum

/-- Analytic generating function for generalized Lucas numbers when $|a x| + |b| x^2 < 1$
(`main.tex:113-115`):
$$\sum_{n=0}^\infty L_{a,b}(n) x^n = \frac{2 - a x}{1 - a x - b x^2}.$$ -/
theorem hasSum_genLucasSeries {a b x : ℝ} (hx : |a * x| + |b| * x ^ 2 < 1) :
    HasSum (fun n ↦ genLucas a b n * x ^ n) ((2 - a * x) / (1 - a * x - b * x ^ 2)) := by
  have hden : 1 - a * x - b * x ^ 2 ≠ 0 := by
    have hlt : a * x + b * x ^ 2 < 1 := by
      calc a * x + b * x ^ 2 ≤ |a * x| + |b * x ^ 2| := add_le_add (le_abs_self _) (le_abs_self _)
        _ = |a * x| + |b| * x ^ 2 := by rw [abs_mul b (x ^ 2), abs_sq]
        _ < 1 := hx
    linarith
  exact hasSum_genLucasSeries_of_summable (summable_norm_genLucas_mul_pow_of_abs_lt hx) hden

end RealRootsAndSection1

/-! ### Section 3 analytic generating functions $U_1, \dots, U_6$ (`main.tex:411-478`) -/

section Section3Analytic

/-- Derivative of $U_3(t, a, b) = -\log(1 - a t - b t^2)$ (`main.tex:423`, clarifying the
integrand $2 - a x$ vs. $a + 2 b x$):
$$\frac{d}{dx} U_3(x, a, b) = \frac{a + 2 b x}{1 - a x - b x^2}.$$ -/
theorem hasDerivAt_U3ClosedForm {a b x : ℝ} (hden : 1 - a * x - b * x ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ U3ClosedForm t a b) ((a + 2 * b * x) / (1 - a * x - b * x ^ 2)) x := by
  simp_rw [U3ClosedForm_def]
  have hg : HasDerivAt (fun t : ℝ ↦ 1 - a * t - b * t ^ 2) (-a - 2 * b * x) x := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x 1
    have h2 : HasDerivAt (fun t : ℝ ↦ a * t) (a * 1) x := (hasDerivAt_id x).const_mul a
    have h3 : HasDerivAt (fun t : ℝ ↦ b * t ^ 2) (b * (2 * x)) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_mul b
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_log hden).comp x hg).neg.congr_deriv ?_
  ring

private lemma one_sub_mul_genFibRoot_mul {a b : ℝ} (hdisc : 0 ≤ a ^ 2 + 4 * b) (x : ℝ) :
    (1 - genFibRootPos a b * x) * (1 - genFibRootNeg a b * x) = 1 - a * x - b * x ^ 2 := by
  calc (1 - genFibRootPos a b * x) * (1 - genFibRootNeg a b * x)
    _ = 1 - (genFibRootPos a b + genFibRootNeg a b) * x +
          (genFibRootPos a b * genFibRootNeg a b) * x ^ 2 := by ring
    _ = 1 - a * x + (-b) * x ^ 2 := by
        rw [genFibRootPos_add_genFibRootNeg, genFibRootPos_mul_genFibRootNeg hdisc]
    _ = 1 - a * x - b * x ^ 2 := by ring

private lemma one_sub_root_pos_of_abs_lt {r : ℝ} (hr : |r| < 1) : 0 < 1 - r :=
  sub_pos.mpr (abs_lt.mp hr).2

private lemma one_sub_quadratic_pos_of_roots {a b x : ℝ} (hdisc : 0 ≤ a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    0 < 1 - a * x - b * x ^ 2 := by
  rw [← one_sub_mul_genFibRoot_mul hdisc x]
  exact mul_pos (one_sub_root_pos_of_abs_lt hα) (one_sub_root_pos_of_abs_lt hβ)

/-- Analytic series evaluation for $U_3(x, a, b) = -\log(1 - a x - b x^2)$ (`main.tex:418, 423`):
$$\sum_{n=0}^\infty \left([X^n] U_3(X, a, b)\right) x^n = U_3(x, a, b).$$ -/
theorem hasSum_genLucasDivSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (genLucasDivSeries a b) * x ^ n)
      (U3ClosedForm x a b) := by
  have h1 := Real.hasSum_pow_div_natCast hα
  have h2 := Real.hasSum_pow_div_natCast hβ
  have h1α : 1 - genFibRootPos a b * x ≠ 0 := (one_sub_root_pos_of_abs_lt hα).ne'
  have h1β : 1 - genFibRootNeg a b * x ≠ 0 := (one_sub_root_pos_of_abs_lt hβ).ne'
  have hrhs : -Real.log (1 - genFibRootPos a b * x) + -Real.log (1 - genFibRootNeg a b * x) =
      U3ClosedForm x a b := by
    rw [U3ClosedForm_def, ← neg_add, ← Real.log_mul h1α h1β, one_sub_mul_genFibRoot_mul hdisc.le]
  rw [← hrhs]
  refine (h1.add h2).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_genLucasDivSeries, genLucas_eq_binet hdisc.le (m + 1)]
    ring

/-- Shifted series evaluation for $U_3(x, a, b)$ starting at $n = 1$ (`main.tex:418, 423`):
$$\sum_{n=0}^\infty \frac{L_{a,b}(n + 1)}{n + 1} x^{n + 1} = U_3(x, a, b).$$ -/
theorem hasSum_genLucasDivSeries_succ {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    HasSum (fun n : ℕ ↦ (genLucas a b (n + 1) / ((n + 1 : ℕ) : ℝ)) * x ^ (n + 1))
      (U3ClosedForm x a b) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_genLucasDivSeries hdisc hα hβ)
  simp only [Finset.sum_range_one, coeff_zero_genLucasDivSeries, zero_mul, sub_zero,
    coeff_succ_genLucasDivSeries] at h
  exact h

/-- Analytic series evaluation for $U_2(x, a, b)$ (`main.tex:415, 421-422`):
$$\sum_{n=0}^\infty \left([X^n] U_2(X, a, b)\right) x^n = U_2(x, a, b).$$ -/
theorem hasSum_genFibDivSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (genFibDivSeries a b) * x ^ n)
      (U2ClosedForm x a b) := by
  set d : ℝ := Real.sqrt (a ^ 2 + 4 * b)
  have hd : d ≠ 0 := Real.sqrt_ne_zero'.mpr hdisc
  have h1 := Real.hasSum_pow_div_natCast hα
  have h2 := Real.hasSum_pow_div_natCast hβ
  have h1α : 1 - genFibRootPos a b * x ≠ 0 := (one_sub_root_pos_of_abs_lt hα).ne'
  have h1β : 1 - genFibRootNeg a b * x ≠ 0 := (one_sub_root_pos_of_abs_lt hβ).ne'
  have hrhs : (-Real.log (1 - genFibRootPos a b * x) - -Real.log (1 - genFibRootNeg a b * x)) / d =
      U2ClosedForm x a b := by
    rw [U2ClosedForm_eq_neg_log]
    have hlog : Real.log ((2 - d * x - a * x) / (2 + d * x - a * x)) =
        Real.log (1 - genFibRootPos a b * x) - Real.log (1 - genFibRootNeg a b * x) := by
      rw [← Real.log_div h1α h1β]
      have hnum : 2 - d * x - a * x = 2 * (1 - genFibRootPos a b * x) := by
        rw [genFibRootPos_def]
        ring
      have hden : 2 + d * x - a * x = 2 * (1 - genFibRootNeg a b * x) := by
        rw [genFibRootNeg_def]
        ring
      rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]
    rw [hlog]
    ring
  rw [← hrhs]
  refine ((h1.sub h2).div_const d).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_genFibDivSeries, genFib_eq_binet hdisc (m + 1)]
    ring

/-- Shifted series evaluation for $U_2(x, a, b)$ starting at $n = 1$ (`main.tex:415, 421-422`):
$$\sum_{n=0}^\infty \frac{F_{a,b}(n + 1)}{n + 1} x^{n + 1} = U_2(x, a, b).$$ -/
theorem hasSum_genFibDivSeries_succ {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    HasSum (fun n : ℕ ↦ (genFib a b (n + 1) / ((n + 1 : ℕ) : ℝ)) * x ^ (n + 1))
      (U2ClosedForm x a b) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_genFibDivSeries hdisc hα hβ)
  simp only [Finset.sum_range_one, coeff_zero_genFibDivSeries, zero_mul, sub_zero,
    coeff_succ_genFibDivSeries] at h
  exact h

private lemma summable_norm_genLucasDivSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (genLucasDivSeries a b) • x ^ n‖) := by
  have h1 := (Real.hasSum_pow_div_natCast (x := |genFibRootPos a b * x|)
    (by simpa using hα)).summable
  have h2 := (Real.hasSum_pow_div_natCast (x := |genFibRootNeg a b * x|)
    (by simpa using hβ)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h1.add h2)
  cases n with
  | zero => simp
  | succ m =>
    rw [smul_eq_mul, Real.norm_eq_abs, coeff_succ_genLucasDivSeries,
      genLucas_eq_binet hdisc.le (m + 1)]
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc |((genFibRootPos a b ^ (m + 1) + genFibRootNeg a b ^ (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
            x ^ (m + 1)|
      _ = |(genFibRootPos a b * x) ^ (m + 1) + (genFibRootNeg a b * x) ^ (m + 1)| /
            ((m + 1 : ℕ) : ℝ) := by
          rw [div_mul_eq_mul_div, abs_div, abs_of_pos hm]
          congr 1
          ring_nf
      _ ≤ (|(genFibRootPos a b * x) ^ (m + 1)| + |(genFibRootNeg a b * x) ^ (m + 1)|) /
            ((m + 1 : ℕ) : ℝ) := by
          gcongr
          exact abs_add_le _ _
      _ = |genFibRootPos a b * x| ^ (m + 1) / ((m + 1 : ℕ) : ℝ) +
            |genFibRootNeg a b * x| ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
          rw [abs_pow, abs_pow, add_div]

private lemma summable_norm_genFibDivSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (genFibDivSeries a b) • x ^ n‖) := by
  set d : ℝ := Real.sqrt (a ^ 2 + 4 * b)
  have hd : 0 < d := Real.sqrt_pos.mpr hdisc
  have h1 := (Real.hasSum_pow_div_natCast (x := |genFibRootPos a b * x|)
    (by simpa using hα)).summable
  have h2 := (Real.hasSum_pow_div_natCast (x := |genFibRootNeg a b * x|)
    (by simpa using hβ)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((h1.add h2).div_const d)
  cases n with
  | zero => simp
  | succ m =>
    rw [smul_eq_mul, Real.norm_eq_abs, coeff_succ_genFibDivSeries, genFib_eq_binet hdisc (m + 1)]
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hnum : ((genFibRootPos a b ^ (m + 1) - genFibRootNeg a b ^ (m + 1)) / d) /
          ((m + 1 : ℕ) : ℝ) * x ^ (m + 1) =
        ((genFibRootPos a b * x) ^ (m + 1) - (genFibRootNeg a b * x) ^ (m + 1)) /
          (((m + 1 : ℕ) : ℝ) * d) := by
      ring
    calc |(((genFibRootPos a b ^ (m + 1) - genFibRootNeg a b ^ (m + 1)) / d) /
            ((m + 1 : ℕ) : ℝ)) * x ^ (m + 1)|
      _ = |(genFibRootPos a b * x) ^ (m + 1) - (genFibRootNeg a b * x) ^ (m + 1)| /
            (((m + 1 : ℕ) : ℝ) * d) := by
          rw [hnum, abs_div, abs_of_pos (mul_pos hm hd)]
      _ ≤ (|(genFibRootPos a b * x) ^ (m + 1)| + |(genFibRootNeg a b * x) ^ (m + 1)|) /
            (((m + 1 : ℕ) : ℝ) * d) := by
          gcongr
          exact abs_sub _ _
      _ = (|genFibRootPos a b * x| ^ (m + 1) / ((m + 1 : ℕ) : ℝ) +
            |genFibRootNeg a b * x| ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / d := by
          rw [abs_pow, abs_pow]
          ring

private lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    positivity

private lemma harmonic_le_cast_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith

private lemma summable_norm_genFib_of_roots {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    Summable (fun n ↦ ‖genFib a b n * x ^ n‖) := by
  set d : ℝ := Real.sqrt (a ^ 2 + 4 * b)
  have hd : 0 < d := Real.sqrt_pos.mpr hdisc
  have h1 : Summable (fun n : ℕ ↦ |genFibRootPos a b * x| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg _) hα
  have h2 : Summable (fun n : ℕ ↦ |genFibRootNeg a b * x| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg _) hβ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((h1.add h2).div_const d)
  rw [Real.norm_eq_abs, genFib_eq_binet hdisc n]
  calc |((genFibRootPos a b ^ n - genFibRootNeg a b ^ n) / d) * x ^ n|
    _ = |(genFibRootPos a b * x) ^ n - (genFibRootNeg a b * x) ^ n| / d := by
        rw [div_mul_eq_mul_div, abs_div, abs_of_pos hd]
        congr 1
        ring_nf
    _ ≤ (|(genFibRootPos a b * x) ^ n| + |(genFibRootNeg a b * x) ^ n|) / d := by
        gcongr
        exact abs_sub _ _
    _ = (|genFibRootPos a b * x| ^ n + |genFibRootNeg a b * x| ^ n) / d := by
        rw [abs_pow, abs_pow]

private lemma evalAt_genFibDivSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    (genFibDivSeries a b).evalAt x = U2ClosedForm x a b :=
  (PowerSeries.hasSum_evalAt_of_summable_norm
    (summable_norm_genFibDivSeries hdisc hα hβ)).unique
    (by simpa [smul_eq_mul] using hasSum_genFibDivSeries hdisc hα hβ)

private lemma evalAt_genLucasDivSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    (genLucasDivSeries a b).evalAt x = U3ClosedForm x a b :=
  (PowerSeries.hasSum_evalAt_of_summable_norm
    (summable_norm_genLucasDivSeries hdisc hα hβ)).unique
    (by simpa [smul_eq_mul] using hasSum_genLucasDivSeries hdisc hα hβ)

/-- Analytic series evaluation for $U_1(x, a, b)$ (`main.tex:411, 427`):
$$\sum_{n=0}^\infty \left([X^n] U_1(X, a, b)\right) x^n = U_1(x, a, b).$$ -/
theorem hasSum_harmConvGenFibSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (harmConvGenFibSeries a b) * x ^ n)
      (U1ClosedForm x a b) := by
  have hU2_norm := summable_norm_genFibDivSeries hdisc hα hβ
  have hU3_norm := summable_norm_genLucasDivSeries hdisc hα hβ
  have hF_norm := summable_norm_genFib_of_roots hdisc hα hβ
  have hU1_norm : Summable (fun n ↦ ‖PowerSeries.coeff n (harmConvGenFibSeries a b) • x ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hF_norm.mul_left 2)
    cases n with
    | zero => simp
    | succ m =>
      rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        coeff_harmConvGenFibSeries_of_pos a b (by omega), Nat.add_sub_cancel]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hharm0 : (0 : ℝ) ≤ (harmonic m : ℝ) := Rat.cast_nonneg.mpr (harmonic_nonneg m)
      have hharm_le : (harmonic m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        have h := harmonic_le_cast_self m
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hcoef : |(2 / ((m + 1 : ℕ) : ℝ)) * (harmonic m : ℝ)| ≤ 2 := by
        rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hm_pos]
        nlinarith
      calc |(2 / ((m + 1 : ℕ) : ℝ)) * (harmonic m : ℝ) * genFib a b (m + 1) * x ^ (m + 1)|
        _ = |(2 / ((m + 1 : ℕ) : ℝ)) * (harmonic m : ℝ)| * |genFib a b (m + 1) * x ^ (m + 1)| := by
            rw [mul_assoc _ (genFib a b (m + 1)), abs_mul]
        _ ≤ 2 * |genFib a b (m + 1) * x ^ (m + 1)| := by gcongr
  have hsum := PowerSeries.hasSum_evalAt_of_summable_norm hU1_norm
  have hmul := PowerSeries.evalAt_mul_of_summable_norm hU2_norm hU3_norm
  rw [← harmConvGenFibSeries_eq_mul, evalAt_genFibDivSeries hdisc hα hβ,
    evalAt_genLucasDivSeries hdisc hα hβ, ← U1ClosedForm_eq_mul] at hmul
  rw [hmul] at hsum
  simpa [smul_eq_mul] using hsum

/-- Shifted series evaluation for $U_1(x, a, b)$ starting at $n = 1$ (`main.tex:411, 427, 431`):
$$\sum_{n=0}^\infty \frac{2}{n + 1} H(n) F_{a,b}(n + 1) x^{n + 1} = U_1(x, a, b).$$ -/
theorem hasSum_harmConvGenFibSeries_succ {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    HasSum
      (fun n : ℕ ↦ (2 / ((n + 1 : ℕ) : ℝ)) * (harmonic n : ℝ) * genFib a b (n + 1) * x ^ (n + 1))
      (U1ClosedForm x a b) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_harmConvGenFibSeries hdisc hα hβ)
  simp only [Finset.sum_range_one, coeff_zero_harmConvGenFibSeries, zero_mul, sub_zero] at h
  refine h.congr_fun fun n ↦ ?_
  rw [coeff_harmConvGenFibSeries_of_pos a b (by omega), Nat.add_sub_cancel]

private lemma summable_norm_linear_mul {c₀ c₁ x : ℝ} {g : ℝ⟦X⟧}
    (hg : Summable (fun n ↦ ‖PowerSeries.coeff n g • x ^ n‖)) :
    Summable (fun n ↦ ‖PowerSeries.coeff n ((C c₀ + C c₁ * X) * g) • x ^ n‖) := by
  have hshift : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else |c₁ * x| * ‖PowerSeries.coeff (n - 1) g • x ^ (n - 1)‖) := by
    rw [← summable_nat_add_iff 1]
    simpa using hg.mul_left |c₁ * x|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hg.mul_left |c₀|).add hshift)
  cases n with
  | zero =>
    simp [add_mul, smul_eq_mul]
  | succ m =>
    have hcoeff : PowerSeries.coeff (m + 1) ((C c₀ + C c₁ * X) * g) =
        c₀ * PowerSeries.coeff (m + 1) g + c₁ * PowerSeries.coeff m g := by
      rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul, Real.norm_eq_abs]
    rw [hcoeff]
    calc |(c₀ * PowerSeries.coeff (m + 1) g + c₁ * PowerSeries.coeff m g) * x ^ (m + 1)|
      _ = |c₀ * (PowerSeries.coeff (m + 1) g * x ^ (m + 1)) +
            (c₁ * x) * (PowerSeries.coeff m g * x ^ m)| := by
          congr 1
          ring
      _ ≤ |c₀ * (PowerSeries.coeff (m + 1) g * x ^ (m + 1))| +
            |(c₁ * x) * (PowerSeries.coeff m g * x ^ m)| := abs_add_le _ _
      _ = |c₀| * |PowerSeries.coeff (m + 1) g * x ^ (m + 1)| +
            |c₁ * x| * |PowerSeries.coeff m g * x ^ m| := by
          rw [abs_mul c₀, abs_mul (c₁ * x)]

private lemma coeff_linear_poly_eq_zero (c₀ c₁ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n (C c₀ + C c₁ * X : ℝ⟦X⟧) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs <;> simp_all

private lemma evalAt_linear_poly (c₀ c₁ x : ℝ) :
    (C c₀ + C c₁ * X : ℝ⟦X⟧).evalAt x = c₀ + c₁ * x := by
  rw [evalAt_eq_sum_of_coeff_eq_zero (coeff_linear_poly_eq_zero c₀ c₁), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, map_add, PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_C_mul,
    Nat.zero_ne_one, Nat.one_ne_zero, PowerSeries.coeff_X, mul_one, pow_zero, pow_one]
  ring

private lemma summable_norm_linear_poly (c₀ c₁ x : ℝ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (C c₀ + C c₁ * X : ℝ⟦X⟧) • x ^ n‖) :=
  summable_norm_of_coeff_eq_zero (coeff_linear_poly_eq_zero c₀ c₁) x

private lemma coeff_two_mul_quadratic_poly_eq_zero (a b : ℝ) (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (2 * (1 - C a * X - C b * X ^ 2) : ℝ⟦X⟧) = 0 := by
  have h2 : (2 : ℝ⟦X⟧) = C (2 : ℝ) := by simp [map_ofNat]
  rw [h2, PowerSeries.coeff_C_mul, coeff_quadratic_poly_eq_zero a b n hn, mul_zero]

private lemma summable_norm_two_mul_quadratic_poly (a b x : ℝ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (2 * (1 - C a * X - C b * X ^ 2) : ℝ⟦X⟧) • x ^ n‖) :=
  summable_norm_of_coeff_eq_zero (coeff_two_mul_quadratic_poly_eq_zero a b) x

private lemma evalAt_two_mul_quadratic_poly (a b x : ℝ) :
    (2 * (1 - C a * X - C b * X ^ 2) : ℝ⟦X⟧).evalAt x = 2 * (1 - a * x - b * x ^ 2) := by
  have h2 : (2 : ℝ⟦X⟧) = C (2 : ℝ) := by simp [map_ofNat]
  rw [evalAt_eq_sum_of_coeff_eq_zero (coeff_two_mul_quadratic_poly_eq_zero a b),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h2]
  simp only [zero_add, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one, ↓reduceIte,
    mul_zero, sub_zero, sq, mul_assoc, PowerSeries.coeff_zero_X_mul, Nat.one_ne_zero,
    PowerSeries.coeff_X, mul_one, PowerSeries.coeff_succ_X_mul, Nat.reduceEqDiff, pow_zero,
    pow_one]
  ring

private lemma summable_norm_harmGenFibSuccSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    Summable (fun n ↦ ‖(harmonic n : ℝ) * genFib a b (n + 1) * x ^ n‖) := by
  set d : ℝ := Real.sqrt (a ^ 2 + 4 * b)
  have hd : 0 < d := Real.sqrt_pos.mpr hdisc
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * |genFibRootPos a b * x| ^ n) :=
    (hasSum_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hα)).summable
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * |genFibRootNeg a b * x| ^ n) :=
    (hasSum_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hβ)).summable
  have hdom : Summable (fun n : ℕ ↦
      (|genFibRootPos a b| * ((n : ℝ) ^ 1 * |genFibRootPos a b * x| ^ n) +
        |genFibRootNeg a b| * ((n : ℝ) ^ 1 * |genFibRootNeg a b * x| ^ n)) / d) :=
    ((h1.mul_left |genFibRootPos a b|).add (h2.mul_left |genFibRootNeg a b|)).div_const d
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  rw [Real.norm_eq_abs, genFib_eq_binet hdisc (n + 1)]
  have hharm0 : (0 : ℝ) ≤ (harmonic n : ℝ) := Rat.cast_nonneg.mpr (harmonic_nonneg n)
  have hharm_le : (harmonic n : ℝ) ≤ n := harmonic_le_cast_self n
  have hnum : (harmonic n : ℝ) * ((genFibRootPos a b ^ (n + 1) - genFibRootNeg a b ^ (n + 1)) / d) *
        x ^ n =
      (harmonic n : ℝ) *
        (genFibRootPos a b * (genFibRootPos a b * x) ^ n -
          genFibRootNeg a b * (genFibRootNeg a b * x) ^ n) / d := by
    ring
  calc |(harmonic n : ℝ) * ((genFibRootPos a b ^ (n + 1) - genFibRootNeg a b ^ (n + 1)) / d) *
          x ^ n|
    _ = (harmonic n : ℝ) *
          |genFibRootPos a b * (genFibRootPos a b * x) ^ n -
            genFibRootNeg a b * (genFibRootNeg a b * x) ^ n| / d := by
        rw [hnum, abs_div, abs_of_pos hd, abs_mul, abs_of_nonneg hharm0]
    _ ≤ (n : ℝ) *
          (|genFibRootPos a b| * |genFibRootPos a b * x| ^ n +
            |genFibRootNeg a b| * |genFibRootNeg a b * x| ^ n) / d := by
        gcongr
        calc |genFibRootPos a b * (genFibRootPos a b * x) ^ n -
                genFibRootNeg a b * (genFibRootNeg a b * x) ^ n|
          _ ≤ |genFibRootPos a b * (genFibRootPos a b * x) ^ n| +
                |genFibRootNeg a b * (genFibRootNeg a b * x) ^ n| := abs_sub _ _
          _ = |genFibRootPos a b| * |genFibRootPos a b * x| ^ n +
                |genFibRootNeg a b| * |genFibRootNeg a b * x| ^ n := by
              rw [abs_mul, abs_mul, abs_pow, abs_pow]
    _ = (|genFibRootPos a b| * ((n : ℝ) ^ 1 * |genFibRootPos a b * x| ^ n) +
          |genFibRootNeg a b| * ((n : ℝ) ^ 1 * |genFibRootNeg a b * x| ^ n)) / d := by
        ring

/-- Analytic series evaluation for the repaired generating function $U_4(x, a, b)$
(`main.tex:437-440`):
$$\sum_{n=0}^\infty H(n) F_{a,b}(n + 1) x^n = U_4(x, a, b).$$ -/
theorem hasSum_harmGenFibSuccSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * genFib a b (n + 1) * x ^ n)
      (U4ClosedForm x a b) := by
  have hU4_norm : Summable (fun n ↦ ‖PowerSeries.coeff n (harmGenFibSuccSeries a b) • x ^ n‖) := by
    simpa [smul_eq_mul] using summable_norm_harmGenFibSuccSeries hdisc hα hβ
  have hU2_norm := summable_norm_genFibDivSeries hdisc hα hβ
  have hU3_norm := summable_norm_genLucasDivSeries hdisc hα hβ
  have hsum := PowerSeries.hasSum_evalAt_of_summable_norm hU4_norm
  have hmul_lhs := PowerSeries.evalAt_mul_of_summable_norm
    (summable_norm_two_mul_quadratic_poly a b x) hU4_norm
  rw [two_mul_one_sub_mul_harmGenFibSuccSeries,
    PowerSeries.evalAt_add_of_summable_norm (summable_norm_linear_mul hU2_norm) hU3_norm,
    PowerSeries.evalAt_mul_of_summable_norm (summable_norm_linear_poly a (2 * b) x) hU2_norm,
    evalAt_linear_poly, evalAt_two_mul_quadratic_poly,
    evalAt_genFibDivSeries hdisc hα hβ, evalAt_genLucasDivSeries hdisc hα hβ,
    mul_comm (2 * (1 - a * x - b * x ^ 2))] at hmul_lhs
  have hden : 2 * (1 - a * x - b * x ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (one_sub_quadratic_pos_of_roots hdisc.le hα hβ).ne'
  have heval : (harmGenFibSuccSeries a b).evalAt x = U4ClosedForm x a b := by
    rw [U4ClosedForm_eq_U2_U3 x a b hdisc]
    exact (eq_div_iff hden).mpr hmul_lhs.symm
  simpa [smul_eq_mul, heval] using hsum

/-- Disproof of the literal closed-form formula printed for $U_4(x, a, b)$ at `main.tex:438-440`
(which omits the leading minus sign): at $a = 1, b = 1, x = 1 / 4$, the series
$\sum_{n=0}^\infty H(n) F_{1,1}(n + 1) (1 / 4)^n$ converges to $U_4(1 / 4, 1, 1) > 0$, whereas
`U4ClosedFormLiteral (1 / 4) 1 1 = -U4ClosedForm (1 / 4) 1 1 < 0`. -/
theorem not_hasSum_U4ClosedFormLiteral :
    ¬ HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * genFib (1 : ℝ) 1 (n + 1) * (1 / 4 : ℝ) ^ n)
      (U4ClosedFormLiteral (1 / 4) 1 1) := by
  intro h
  have hdisc : (0 : ℝ) < 1 ^ 2 + 4 * 1 := by norm_num
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα : |genFibRootPos 1 1 * (1 / 4)| < 1 := by
    rw [genFibRootPos_def, show (1 : ℝ) ^ 2 + 4 * 1 = 5 by norm_num, abs_lt]
    constructor <;> linarith
  have hβ : |genFibRootNeg 1 1 * (1 / 4)| < 1 := by
    rw [genFibRootNeg_def, show (1 : ℝ) ^ 2 + 4 * 1 = 5 by norm_num, abs_lt]
    constructor <;> linarith
  have h4 := hasSum_harmGenFibSuccSeries hdisc hα hβ
  have heq : U4ClosedFormLiteral (1 / 4) 1 1 = U4ClosedForm (1 / 4) 1 1 := h.unique h4
  have hzero : U4ClosedForm (1 / 4) 1 1 = 0 := by
    have hdef : U4ClosedForm (1 / 4) 1 1 = -U4ClosedFormLiteral (1 / 4) 1 1 :=
      U4ClosedForm_def (1 / 4) 1 1
    linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ (harmonic n : ℝ) * genFib (1 : ℝ) 1 (n + 1) * (1 / 4 : ℝ) ^ n := by
    intro n
    have hh : (0 : ℝ) ≤ (harmonic n : ℝ) := Rat.cast_nonneg.mpr (harmonic_nonneg n)
    rw [genFib_one_one]
    positivity
  have hle : (∑ n ∈ Finset.range 2,
      (harmonic n : ℝ) * genFib (1 : ℝ) 1 (n + 1) * (1 / 4 : ℝ) ^ n) ≤
      U4ClosedForm (1 / 4) 1 1 :=
    sum_le_hasSum (Finset.range 2) (fun n _ ↦ hnonneg n) h4
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  have hh1 : harmonic 1 = 1 := by simp [harmonic_succ]
  have hf2 : genFib (1 : ℝ) 1 (1 + 1) = 1 := by
    rw [show (1 : ℕ) + 1 = 2 by rfl, genFib_two]
  simp only [harmonic_zero, Rat.cast_zero, zero_mul, pow_zero, zero_add, hh1, Rat.cast_one,
    hf2, pow_one] at hle
  linarith

/-- Analytic series evaluation for $U_5(x, a, b)$ (`main.tex:450-452`):
$$\sum_{n=0}^\infty H(n) F_{a,b}(n) x^n = U_5(x, a, b).$$ -/
theorem hasSum_harmGenFibSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * genFib a b n * x ^ n)
      (U5ClosedForm x a b) := by
  have hU4_norm : Summable (fun n ↦ ‖PowerSeries.coeff n (harmGenFibSuccSeries a b) • x ^ n‖) := by
    simpa [smul_eq_mul] using summable_norm_harmGenFibSuccSeries hdisc hα hβ
  have hU2_norm := summable_norm_genFibDivSeries hdisc hα hβ
  have hU3_norm := summable_norm_genLucasDivSeries hdisc hα hβ
  have hX_eq : (X : ℝ⟦X⟧) = C (0 : ℝ) + C (1 : ℝ) * X := by
    rw [map_zero, map_one, zero_add, one_mul]
  have hU5_norm : Summable (fun n ↦ ‖PowerSeries.coeff n (harmGenFibSeries a b) • x ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_norm_linear_mul (c₀ := 0) (c₁ := 1) hU4_norm).add hU2_norm)
    conv_lhs => rw [harmGenFibSeries_eq_X_mul_add, hX_eq]
    rw [map_add, add_smul]
    exact norm_add_le _ _
  have hsum := PowerSeries.hasSum_evalAt_of_summable_norm hU5_norm
  have h2a_eq : (2 - C a * X : ℝ⟦X⟧) = C (2 : ℝ) + C (-a) * X := by
    have h2 : (2 : ℝ⟦X⟧) = C (2 : ℝ) := by rw [map_ofNat]
    rw [h2, map_neg, neg_mul, sub_eq_add_neg]
  have hrhs_eq : (2 - C a * X) * genFibDivSeries a b + X * genLucasDivSeries a b =
      (C 2 + C (-a) * X) * genFibDivSeries a b + (C 0 + C 1 * X) * genLucasDivSeries a b := by
    rw [h2a_eq, ← hX_eq]
  have hmul_lhs := PowerSeries.evalAt_mul_of_summable_norm
    (summable_norm_two_mul_quadratic_poly a b x) hU5_norm
  rw [two_mul_one_sub_mul_harmGenFibSeries, hrhs_eq,
    PowerSeries.evalAt_add_of_summable_norm
      (summable_norm_linear_mul hU2_norm) (summable_norm_linear_mul hU3_norm),
    PowerSeries.evalAt_mul_of_summable_norm (summable_norm_linear_poly 2 (-a) x) hU2_norm,
    PowerSeries.evalAt_mul_of_summable_norm (summable_norm_linear_poly 0 1 x) hU3_norm,
    evalAt_linear_poly, evalAt_linear_poly, evalAt_two_mul_quadratic_poly,
    evalAt_genFibDivSeries hdisc hα hβ, evalAt_genLucasDivSeries hdisc hα hβ,
    mul_comm (2 * (1 - a * x - b * x ^ 2))] at hmul_lhs
  have hden : 2 * (1 - a * x - b * x ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (one_sub_quadratic_pos_of_roots hdisc.le hα hβ).ne'
  have heval : (harmGenFibSeries a b).evalAt x = U5ClosedForm x a b := by
    rw [U5ClosedForm_eq_U2_U3]
    exact (eq_div_iff hden).mpr (by linear_combination -hmul_lhs)
  simpa [smul_eq_mul, heval] using hsum

/-- Analytic series evaluation for the shifted generating function $U_6(x, a, b, j)$
(`main.tex:471-478`):
$$\sum_{n=0}^\infty H(n) F_{a,b}(n + j + 1) x^n =
  F_{a,b}(j + 1) U_4(x, a, b) + b F_{a,b}(j) U_5(x, a, b).$$ -/
theorem hasSum_harmGenFibShiftSeries {a b x : ℝ} (hdisc : 0 < a ^ 2 + 4 * b)
    (hα : |genFibRootPos a b * x| < 1) (hβ : |genFibRootNeg a b * x| < 1) (j : ℕ) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * genFib a b (n + j + 1) * x ^ n)
      (genFib a b (j + 1) * U4ClosedForm x a b + b * genFib a b j * U5ClosedForm x a b) := by
  have h4 := (hasSum_harmGenFibSuccSeries hdisc hα hβ).mul_left (genFib a b (j + 1))
  have h5 := (hasSum_harmGenFibSeries hdisc hα hβ).mul_left (b * genFib a b j)
  refine (h4.add h5).congr_fun fun n ↦ ?_
  rw [harmonic_mul_genFib_add_succ a b n j]
  ring

end Section3Analytic

/-! ### Headline Section 3 infinite series evaluations (`main.tex:458-470`) -/

section Section3Evaluations

/-- Infinite series evaluation for Fibonacci-harmonic numbers at $x = 1 / 2$ starting at $n = 0$
(`main.tex:458-462`, OEIS A372199):
$$\sum_{n=0}^\infty \frac{H(n) F_n}{2^n} =
  \frac{3}{\sqrt{5}} \log\left(\frac{3 + \sqrt{5}}{3 - \sqrt{5}}\right) + \log 4.$$ -/
theorem hasSum_harmonic_mul_fib_div_two_pow_zero :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * (Nat.fib n : ℝ) / 2 ^ n)
      ((3 / Real.sqrt 5) * Real.log ((3 + Real.sqrt 5) / (3 - Real.sqrt 5)) + Real.log 4) := by
  have hdisc : (0 : ℝ) < 1 ^ 2 + 4 * 1 := by norm_num
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα : |genFibRootPos 1 1 * (1 / 2)| < 1 := by
    rw [genFibRootPos_def, show (1 : ℝ) ^ 2 + 4 * 1 = 5 by norm_num, abs_lt]
    constructor <;> linarith
  have hβ : |genFibRootNeg 1 1 * (1 / 2)| < 1 := by
    rw [genFibRootNeg_def, show (1 : ℝ) ^ 2 + 4 * 1 = 5 by norm_num, abs_lt]
    constructor <;> linarith
  have h := hasSum_harmGenFibSeries hdisc hα hβ
  rw [U5ClosedForm_half_one_one] at h
  refine h.congr_fun fun n ↦ ?_
  rw [genFib_one_one, one_div, inv_pow, div_eq_mul_inv]

/-- Infinite series `tsum` evaluation for Fibonacci-harmonic numbers at $x = 1 / 2$ starting at
$n = 0$ (`main.tex:460-462`, OEIS A372199). -/
theorem tsum_harmonic_mul_fib_div_two_pow_zero :
    (∑' n : ℕ, (harmonic n : ℝ) * (Nat.fib n : ℝ) / 2 ^ n) =
      (3 / Real.sqrt 5) * Real.log ((3 + Real.sqrt 5) / (3 - Real.sqrt 5)) + Real.log 4 :=
  hasSum_harmonic_mul_fib_div_two_pow_zero.tsum_eq

/-- Infinite series evaluation for Fibonacci-harmonic numbers at $x = 1 / 2$ starting at $n = 1$
(`main.tex:460-462`, OEIS A372199):
$$\sum_{n=1}^\infty \frac{H(n) F_n}{2^n} =
  \frac{3}{\sqrt{5}} \log\left(\frac{3 + \sqrt{5}}{3 - \sqrt{5}}\right) + \log 4.$$ -/
theorem hasSum_harmonic_mul_fib_div_two_pow :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * (Nat.fib (n + 1) : ℝ) / 2 ^ (n + 1))
      ((3 / Real.sqrt 5) * Real.log ((3 + Real.sqrt 5) / (3 - Real.sqrt 5)) + Real.log 4) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_harmonic_mul_fib_div_two_pow_zero
  simpa using h

/-- Infinite series `tsum` evaluation for Fibonacci-harmonic numbers at $x = 1 / 2$ starting at
$n = 1$ (`main.tex:460-462`, OEIS A372199). -/
theorem tsum_harmonic_mul_fib_div_two_pow :
    (∑' n : ℕ, (harmonic (n + 1) : ℝ) * (Nat.fib (n + 1) : ℝ) / 2 ^ (n + 1)) =
      (3 / Real.sqrt 5) * Real.log ((3 + Real.sqrt 5) / (3 - Real.sqrt 5)) + Real.log 4 :=
  hasSum_harmonic_mul_fib_div_two_pow.tsum_eq

/-- Infinite series evaluation for Pell-harmonic numbers at $x = 1 / 3$ starting at $n = 0$
(`main.tex:467-470`, OEIS A372210):
$$\sum_{n=0}^\infty \frac{H(n) P_n}{3^n} =
  -\frac{3}{4} \left(\sqrt{2} \log\left(\frac{2 - \sqrt{2}}{2 + \sqrt{2}}\right) +
    \log\left(\frac{2}{9}\right)\right).$$ -/
theorem hasSum_harmonic_mul_pell_div_three_pow_zero :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * (Nat.pell n : ℝ) / 3 ^ n)
      (-(3 / 4) *
        (Real.sqrt 2 * Real.log ((2 - Real.sqrt 2) / (2 + Real.sqrt 2)) + Real.log (2 / 9))) := by
  have hdisc : (0 : ℝ) < 2 ^ 2 + 4 * 1 := by norm_num
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt8_lt : Real.sqrt 8 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα : |genFibRootPos 2 1 * (1 / 3)| < 1 := by
    rw [genFibRootPos_def, show (2 : ℝ) ^ 2 + 4 * 1 = 8 by norm_num, abs_lt]
    constructor <;> linarith
  have hβ : |genFibRootNeg 2 1 * (1 / 3)| < 1 := by
    rw [genFibRootNeg_def, show (2 : ℝ) ^ 2 + 4 * 1 = 8 by norm_num, abs_lt]
    constructor <;> linarith
  have h := hasSum_harmGenFibSeries hdisc hα hβ
  rw [U5ClosedForm_third_two_one] at h
  refine h.congr_fun fun n ↦ ?_
  rw [genFib_two_one, one_div, inv_pow, div_eq_mul_inv]

/-- Infinite series `tsum` evaluation for Pell-harmonic numbers at $x = 1 / 3$ starting at $n = 0$
(`main.tex:469-470`, OEIS A372210). -/
theorem tsum_harmonic_mul_pell_div_three_pow_zero :
    (∑' n : ℕ, (harmonic n : ℝ) * (Nat.pell n : ℝ) / 3 ^ n) =
      -(3 / 4) *
        (Real.sqrt 2 * Real.log ((2 - Real.sqrt 2) / (2 + Real.sqrt 2)) + Real.log (2 / 9)) :=
  hasSum_harmonic_mul_pell_div_three_pow_zero.tsum_eq

/-- Infinite series evaluation for Pell-harmonic numbers at $x = 1 / 3$ starting at $n = 1$
(`main.tex:469-470`, OEIS A372210):
$$\sum_{n=1}^\infty \frac{H(n) P_n}{3^n} =
  -\frac{3}{4} \left(\sqrt{2} \log\left(\frac{2 - \sqrt{2}}{2 + \sqrt{2}}\right) +
    \log\left(\frac{2}{9}\right)\right).$$ -/
theorem hasSum_harmonic_mul_pell_div_three_pow :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * (Nat.pell (n + 1) : ℝ) / 3 ^ (n + 1))
      (-(3 / 4) *
        (Real.sqrt 2 * Real.log ((2 - Real.sqrt 2) / (2 + Real.sqrt 2)) + Real.log (2 / 9))) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_harmonic_mul_pell_div_three_pow_zero
  simpa using h

/-- Infinite series `tsum` evaluation for Pell-harmonic numbers at $x = 1 / 3$ starting at $n = 1$
(`main.tex:469-470`, OEIS A372210). -/
theorem tsum_harmonic_mul_pell_div_three_pow :
    (∑' n : ℕ, (harmonic (n + 1) : ℝ) * (Nat.pell (n + 1) : ℝ) / 3 ^ (n + 1)) =
      -(3 / 4) *
        (Real.sqrt 2 * Real.log ((2 - Real.sqrt 2) / (2 + Real.sqrt 2)) + Real.log (2 / 9)) :=
  hasSum_harmonic_mul_pell_div_three_pow.tsum_eq

end Section3Evaluations

/-! ### Subsection 4.1 analytic multisection harmonic closed forms (`main.tex:666, 678, 685-697`) -/

section MultisectionsAnalytic

/-- Analytic closed-form generating series for the $(m, j)$ multisection of generalized
Fibonacci-harmonic products (`main.tex:666`):
$$\sum_{n=0}^\infty H(n) F_{a,b}(m n + j) x^n =
  F_{a,b}(j) U_4\left(x, L_{a,b}(m), -(-b)^m\right) +
    (-b)^j F_{a,b}(m - j) U_5\left(x, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem hasSum_harmMultisectionGenFibSeries {a b x : ℝ} {m j : ℕ} (hjm : j ≤ m)
    (hdisc : 0 < genLucas a b m ^ 2 + 4 * (-((-b) ^ m)))
    (hα : |genFibRootPos (genLucas a b m) (-((-b) ^ m)) * x| < 1)
    (hβ : |genFibRootNeg (genLucas a b m) (-((-b) ^ m)) * x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * genFib a b (m * n + j) * x ^ n)
      (genFib a b j * U4ClosedForm x (genLucas a b m) (-((-b) ^ m)) +
        (-b) ^ j * genFib a b (m - j) * U5ClosedForm x (genLucas a b m) (-((-b) ^ m))) := by
  have h4 := (hasSum_harmGenFibSuccSeries hdisc hα hβ).mul_left (genFib a b j)
  have h5 := (hasSum_harmGenFibSeries hdisc hα hβ).mul_left ((-b) ^ j * genFib a b (m - j))
  refine (h4.add h5).congr_fun fun n ↦ ?_
  rw [genFib_mul_add_eq_multisection_basis a b n hjm]
  ring

/-- Analytic closed-form generating series for the $(m, j)$ multisection of generalized
Lucas-harmonic products (`main.tex:678`):
$$\sum_{n=0}^\infty H(n) L_{a,b}(m n + j) x^n =
  L_{a,b}(j) U_4\left(x, L_{a,b}(m), -(-b)^m\right) -
    (-b)^j L_{a,b}(m - j) U_5\left(x, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem hasSum_harmMultisectionGenLucasSeries {a b x : ℝ} {m j : ℕ} (hjm : j ≤ m)
    (hdisc : 0 < genLucas a b m ^ 2 + 4 * (-((-b) ^ m)))
    (hα : |genFibRootPos (genLucas a b m) (-((-b) ^ m)) * x| < 1)
    (hβ : |genFibRootNeg (genLucas a b m) (-((-b) ^ m)) * x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * genLucas a b (m * n + j) * x ^ n)
      (genLucas a b j * U4ClosedForm x (genLucas a b m) (-((-b) ^ m)) -
        (-b) ^ j * genLucas a b (m - j) * U5ClosedForm x (genLucas a b m) (-((-b) ^ m))) := by
  have h4 := (hasSum_harmGenFibSuccSeries hdisc hα hβ).mul_left (genLucas a b j)
  have h5 := (hasSum_harmGenFibSeries hdisc hα hβ).mul_left ((-b) ^ j * genLucas a b (m - j))
  refine (h4.sub h5).congr_fun fun n ↦ ?_
  rw [genLucas_mul_add_eq_multisection_basis a b n hjm]
  ring

/-- **Example 1** in Subsection 4.1 (`main.tex:685-688`): for $|x| < 1 / 16$,
$$\sum_{n=0}^\infty H(n) J_{4 n + 3} x^n =
  \frac{(8 x + 7) \log\left(\frac{x - 1}{16 x - 1}\right) +
    (24 x - 9) \log(16 x^2 - 17 x + 1)}{96 x^2 - 102 x + 6}.$$ -/
theorem hasSum_example1_harmMultisectionGenFib {x : ℝ} (hx : |x| < 1 / 16) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * (Nat.jacobsthal (4 * n + 3) : ℝ) * x ^ n)
      (((8 * x + 7) * Real.log ((x - 1) / (16 * x - 1)) +
        (24 * x - 9) * Real.log (16 * x ^ 2 - 17 * x + 1)) /
        (96 * x ^ 2 - 102 * x + 6)) := by
  have hL4 : genLucas (1 : ℝ) 2 4 = 17 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, genLucas_add_two, genLucas_three, genLucas_two]
    ring
  have hF3 : genFib (1 : ℝ) 2 3 = 3 := by
    rw [genFib_three]
    ring
  have hdisc : (0 : ℝ) < genLucas (1 : ℝ) 2 4 ^ 2 + 4 * (-((-2) ^ 4)) := by
    rw [hL4]
    norm_num
  have hsqrt : Real.sqrt ((17 : ℝ) ^ 2 + 4 * (-16)) = 15 := by
    rw [show (17 : ℝ) ^ 2 + 4 * (-16) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt' : Real.sqrt (4 * (-16 : ℝ) + 17 ^ 2) = 15 := by
    rw [show 4 * (-16 : ℝ) + 17 ^ 2 = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hα : |genFibRootPos (genLucas (1 : ℝ) 2 4) (-((-2) ^ 4)) * x| < 1 := by
    rw [hL4, show -((-2 : ℝ) ^ 4) = -16 by ring, genFibRootPos_def, hsqrt,
      show (17 + 15 : ℝ) / 2 * x = 16 * x by ring, abs_mul,
      show |(16 : ℝ)| = 16 by norm_num]
    linarith
  have hβ : |genFibRootNeg (genLucas (1 : ℝ) 2 4) (-((-2) ^ 4)) * x| < 1 := by
    rw [hL4, show -((-2 : ℝ) ^ 4) = -16 by ring, genFibRootNeg_def, hsqrt,
      show (17 - 15 : ℝ) / 2 * x = x by ring]
    linarith
  have h := hasSum_harmMultisectionGenFibSeries (a := (1 : ℝ)) (b := 2) (x := x)
    (m := 4) (j := 3) (by omega) hdisc hα hβ
  rw [hL4, hF3, show (4 : ℕ) - 3 = 1 by rfl, genFib_one,
    show -((-2 : ℝ) ^ 4) = -16 by ring,
    show (-2 : ℝ) ^ 3 * 1 = -8 by ring] at h
  have hclosed :
      3 * U4ClosedForm x 17 (-16) + -8 * U5ClosedForm x 17 (-16) =
        ((8 * x + 7) * Real.log ((x - 1) / (16 * x - 1)) +
          (24 * x - 9) * Real.log (16 * x ^ 2 - 17 * x + 1)) /
          (96 * x ^ 2 - 102 * x + 6) := by
    rw [U4ClosedForm_def, U4ClosedFormLiteral_def, U5ClosedForm_def, hsqrt, hsqrt']
    have harg : (2 - 15 * x - 17 * x) / (2 + 15 * x - 17 * x) =
        ((x - 1) / (16 * x - 1))⁻¹ := by
      rw [inv_div]
      have hnum : 2 - 15 * x - 17 * x = (-2) * (16 * x - 1) := by ring
      have hden : 2 + 15 * x - 17 * x = (-2) * (x - 1) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
    have hlog1 : Real.log ((2 - 15 * x - 17 * x) / (2 + 15 * x - 17 * x)) =
        -Real.log ((x - 1) / (16 * x - 1)) := by
      rw [harg, Real.log_inv]
    have hquad : (1 : ℝ) - 17 * x - (-16) * x ^ 2 = 16 * x ^ 2 - 17 * x + 1 := by ring
    rw [hlog1, hquad]
    have hden1 : 2 * 15 * (16 * x ^ 2 - 17 * x + 1) = (96 * x ^ 2 - 102 * x + 6) * 5 := by ring
    have hden2 : 2 * (16 * x ^ 2 - 17 * x + 1) = (96 * x ^ 2 - 102 * x + 6) * (1 / 3) := by ring
    rw [hden1, hden2, div_mul_eq_div_div, div_mul_eq_div_div]
    ring
  rw [hclosed] at h
  refine h.congr_fun fun n ↦ ?_
  rw [genFib_one_two]

/-- **Example 3** in Subsection 4.1 (`main.tex:693-697`, OEIS A014551): for $|x| < 1 / 4$,
$$\sum_{n=0}^\infty H(n) j_{2 n} x^n =
  \frac{3 x \log\left(\frac{x - 1}{4 x - 1}\right) +
    (5 x - 2) \log(4 x^2 - 5 x + 1)}{8 x^2 - 10 x + 2}.$$ -/
theorem hasSum_example3_harmMultisectionGenLucas {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * (Nat.jacobsthalLucas (2 * n) : ℝ) * x ^ n)
      ((3 * x * Real.log ((x - 1) / (4 * x - 1)) +
        (5 * x - 2) * Real.log (4 * x ^ 2 - 5 * x + 1)) /
        (8 * x ^ 2 - 10 * x + 2)) := by
  have hL2 : genLucas (1 : ℝ) 2 2 = 5 := by
    rw [genLucas_two]
    ring
  have hdisc : (0 : ℝ) < genLucas (1 : ℝ) 2 2 ^ 2 + 4 * (-((-2) ^ 2)) := by
    rw [hL2]
    norm_num
  have hsqrt : Real.sqrt ((5 : ℝ) ^ 2 + 4 * (-4)) = 3 := by
    rw [show (5 : ℝ) ^ 2 + 4 * (-4) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt' : Real.sqrt (4 * (-4 : ℝ) + 5 ^ 2) = 3 := by
    rw [show 4 * (-4 : ℝ) + 5 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hα : |genFibRootPos (genLucas (1 : ℝ) 2 2) (-((-2) ^ 2)) * x| < 1 := by
    rw [hL2, show -((-2 : ℝ) ^ 2) = -4 by ring, genFibRootPos_def, hsqrt,
      show (5 + 3 : ℝ) / 2 * x = 4 * x by ring, abs_mul,
      show |(4 : ℝ)| = 4 by norm_num]
    linarith
  have hβ : |genFibRootNeg (genLucas (1 : ℝ) 2 2) (-((-2) ^ 2)) * x| < 1 := by
    rw [hL2, show -((-2 : ℝ) ^ 2) = -4 by ring, genFibRootNeg_def, hsqrt,
      show (5 - 3 : ℝ) / 2 * x = x by ring]
    linarith
  have h := hasSum_harmMultisectionGenLucasSeries (a := (1 : ℝ)) (b := 2) (x := x)
    (m := 2) (j := 0) (by omega) hdisc hα hβ
  rw [Nat.sub_zero, hL2, genLucas_zero,
    show -((-2 : ℝ) ^ 2) = -4 by ring,
    show (-2 : ℝ) ^ 0 * 5 = 5 by ring] at h
  have hclosed :
      2 * U4ClosedForm x 5 (-4) - 5 * U5ClosedForm x 5 (-4) =
        (3 * x * Real.log ((x - 1) / (4 * x - 1)) +
          (5 * x - 2) * Real.log (4 * x ^ 2 - 5 * x + 1)) /
          (8 * x ^ 2 - 10 * x + 2) := by
    rw [U4ClosedForm_def, U4ClosedFormLiteral_def, U5ClosedForm_def, hsqrt, hsqrt']
    have harg : (2 - 3 * x - 5 * x) / (2 + 3 * x - 5 * x) =
        ((x - 1) / (4 * x - 1))⁻¹ := by
      rw [inv_div]
      have hnum : 2 - 3 * x - 5 * x = (-2) * (4 * x - 1) := by ring
      have hden : 2 + 3 * x - 5 * x = (-2) * (x - 1) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
    have hlog1 : Real.log ((2 - 3 * x - 5 * x) / (2 + 3 * x - 5 * x)) =
        -Real.log ((x - 1) / (4 * x - 1)) := by
      rw [harg, Real.log_inv]
    have hquad : (1 : ℝ) - 5 * x - (-4) * x ^ 2 = 4 * x ^ 2 - 5 * x + 1 := by ring
    rw [hlog1, hquad]
    have hden1 : 2 * 3 * (4 * x ^ 2 - 5 * x + 1) = (8 * x ^ 2 - 10 * x + 2) * 3 := by ring
    have hden2 : 2 * (4 * x ^ 2 - 5 * x + 1) = (8 * x ^ 2 - 10 * x + 2) * 1 := by ring
    rw [hden1, hden2, div_mul_eq_div_div, mul_one]
    ring
  rw [hclosed] at h
  refine h.congr_fun fun n ↦ ?_
  rw [add_zero, genLucas_one_two]

end MultisectionsAnalytic

end Papers.arxiv_2406_02937
