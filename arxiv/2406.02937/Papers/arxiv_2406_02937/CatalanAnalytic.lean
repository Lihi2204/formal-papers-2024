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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Papers.arxiv_2406_02937.Multisections
public import TauCeti.RingTheory.PowerSeries.EvalAt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Evaluation of Catalan–Fibonacci and Multisection Generating Series

This module completes the analytic convergence and closed-form evaluation of the infinite series
in Section 4 and Subsection 4.1 of Vladimir V. Kruchinin and Maria Y. Perminova,
*"Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan and
Harmonic Numbers"* (`arXiv:2406.02937v1`):

* Complex Catalan generating series $C(z) = \sum_{n=0}^\infty C(n) z^n$ (`catalanEvalC`) on the
  open disk $\|z\| < 1 / 4$, proving $z C(z)^2 + 1 = C(z)$, $\|C(z)\| \le 2$,
  $(1 - 2 z C(z))^2 = 1 - 4 z$, and $\mathrm{Re}(1 - 2 z C(z)) > |\mathrm{Im}(1 - 2 z
  C(z))| \ge 0$.
* Complex characteristic roots `genFibRootC₁` (`genFibRootC₁_def`) and `genFibRootC₂`
  (`genFibRootC₂_def`), Binet representations in $\mathbb{C}$, and analytic `HasSum`
  evaluations for $V_1(x, a, b)$, $V_2(x, a, b)$,
  $V_3(x, a, b)$, and $V_4(x, a, b, j)$ (`hasSum_catGenLucasSuccSeries`,
  `hasSum_catGenFibSuccSeries`, `hasSum_catGenFibSeries`, `hasSum_catGenFibShiftSeries`), plus a
  counterexample to the shifted index $p(n + 1) = F(n + 2)$ in `main.tex:495`.
* Headline Section 4 series evaluations (`main.tex:567, 575`) for Fibonacci–Catalan
  ($4 (1 - 3 / \sqrt{10})$) and Pell–Catalan ($8 - 2 \sqrt{13 + \sqrt{7}}$).
* Subsection 4.1 Catalan multisection `HasSum` theorems (`hasSum_catMultisectionGenFibSeries`,
  `hasSum_catMultisectionGenLucasSeries`), Example 2 (`hasSum_example2_catMultisectionGenFib`),
  and Example 4 (`hasSum_example4_catMultisectionGenLucas_repaired`, together with
  `not_hasSum_example4_catMultisectionGenLucas_literal` refuting the literal display at
  `main.tex:699`).
-/

public section

namespace Papers.arxiv_2406_02937

open Finset

/-! ### Complex Catalan series on the open disk `‖z‖ < 1 / 4` -/

/-- Upper bound $C(n) \le 4^n$ for all $n \in \mathbb{N}$. -/
theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  have h1 : catalan n ≤ (n + 1) * catalan n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have h2 : (n + 1) * catalan n = n.centralBinom := succ_mul_catalan_eq_centralBinom n
  have h3 : n.centralBinom ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
  omega

/-- Exact telescoping partial-sum identity for the boundary Catalan series at $z = 1 / 4$:
$$\sum_{k=0}^{N - 1} \frac{C(k)}{4^k} = 2 \left(1 - \frac{\binom{2 N}{N}}{4^N}\right).$$ -/
theorem sum_catalan_div_four_pow_eq (N : ℕ) :
    ∑ k ∈ Finset.range N, (catalan k : ℝ) / 4 ^ k =
      2 * (1 - ((2 * N).choose N : ℝ) / 4 ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hcat : ((N + 1 : ℕ) : ℝ) * (catalan N : ℝ) = ((2 * N).choose N : ℝ) := by
      exact_mod_cast
        (succ_mul_catalan_eq_centralBinom N).trans (Nat.centralBinom_eq_two_mul_choose N)
    have hbin : ((N + 1 : ℕ) : ℝ) * ((2 * (N + 1)).choose (N + 1) : ℝ) =
        2 * (2 * (N : ℝ) + 1) * ((2 * N).choose N : ℝ) := by
      have hnat := Nat.succ_mul_centralBinom_succ N
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hnat
      exact_mod_cast hnat
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4N : (4 : ℝ) ^ N ≠ 0 := by positivity
    rw [pow_succ']
    field_simp
    apply mul_left_cancel₀ hN1
    simp only [Nat.cast_add, Nat.cast_one] at hcat hbin ⊢
    linear_combination 4 * hcat + 2 * hbin

/-- Strict partial-sum bound $\sum_{k=0}^{N - 1} C(k) / 4^k < 2$ for all $N \in \mathbb{N}$. -/
theorem sum_catalan_div_four_pow_lt_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (catalan k : ℝ) / 4 ^ k < 2 := by
  rw [sum_catalan_div_four_pow_eq]
  have hpos : 0 < ((2 * N).choose N : ℝ) / 4 ^ N := by
    have hc : 0 < (2 * N).choose N := by
      rw [← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.centralBinom_pos N
    positivity
  linarith

/-- Complex Catalan generating function $C(z) = \sum_{n=0}^\infty C(n) z^n$ evaluated via
`PowerSeries.evalAt`. -/
noncomputable def catalanEvalC (z : ℂ) : ℂ :=
  PowerSeries.catalanSeries.evalAt z

/-- Unapplied definitional unfolding for `catalanEvalC`. -/
theorem catalanEvalC_def (z : ℂ) :
    catalanEvalC z = PowerSeries.catalanSeries.evalAt z := by rfl

private theorem norm_catalan_mul_pow_le {z : ℂ} (n : ℕ) :
    ‖(catalan n : ℂ) * z ^ n‖ ≤ (4 * ‖z‖) ^ n := by
  have hle : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast catalan_le_four_pow n
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

private theorem summable_norm_catalanSeries_smul {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n PowerSeries.catalanSeries • z ^ n‖ := by
  have hgeom : Summable fun n : ℕ ↦ (4 * ‖z‖) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [PowerSeries.catalanSeries_coeff, nsmul_eq_mul]
  exact norm_catalan_mul_pow_le n

/-- Norm-summability of $\sum_{n=0}^\infty C(n) z^n$ on $\|z\| < 1 / 4$. -/
theorem summable_norm_catalan_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable fun n : ℕ ↦ ‖(catalan n : ℂ) * z ^ n‖ := by
  simpa [PowerSeries.catalanSeries_coeff, nsmul_eq_mul] using
    summable_norm_catalanSeries_smul hz

/-- Complex `HasSum` evaluation $\sum_{n=0}^\infty C(n) z^n = C(z)$ on $\|z\| < 1 / 4$. -/
theorem hasSum_catalan_complex {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℂ) * z ^ n) (catalanEvalC z) := by
  have h := PowerSeries.hasSum_evalAt_of_summable_norm (summable_norm_catalanSeries_smul hz)
  simpa [catalanEvalC_def, PowerSeries.catalanSeries_coeff, nsmul_eq_mul] using h

/-- Quadratic functional equation $z C(z)^2 + 1 = C(z)$ on $\|z\| < 1 / 4$. -/
theorem catalanEvalC_sq_mul_add_one {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    catalanEvalC z ^ 2 * z + 1 = catalanEvalC z := by
  have hC : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n PowerSeries.catalanSeries • z ^ n‖ :=
    summable_norm_catalanSeries_smul hz
  have hgeom : Summable fun n : ℕ ↦ (4 * ‖z‖) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hC2_coeff : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.catalanSeries ^ 2) =
      catalan (m + 1) := by
    intro m
    have h := congrArg (PowerSeries.coeff (m + 1)) PowerSeries.catalanSeries_sq_mul_X_add_one
    rw [map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h0 ↦ by omega, add_zero, PowerSeries.catalanSeries_coeff] at h
    exact h
  have hC2 : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.catalanSeries ^ 2) • z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hgeom.mul_left 4)
    rw [hC2_coeff m, nsmul_eq_mul]
    calc ‖(catalan (m + 1) : ℂ) * z ^ m‖
      _ = (catalan (m + 1) : ℝ) * ‖z‖ ^ m := by rw [norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ (4 : ℝ) ^ (m + 1) * ‖z‖ ^ m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast catalan_le_four_pow (m + 1))
            (by positivity)
      _ = 4 * (4 * ‖z‖) ^ m := by rw [pow_succ', mul_pow]; ring
  have hX : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.X : PowerSeries ℕ) • z ^ n‖ := by
    refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
    rw [PowerSeries.coeff_X,
      ite_eq_right_iff.mpr fun h1 ↦ False.elim (Finset.notMem_singleton.mp hn h1),
      zero_smul, norm_zero]
  have hC2X : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.catalanSeries ^ 2 * PowerSeries.X) • z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_mul_X, zero_smul, norm_zero]
      positivity
    | succ m =>
      rw [PowerSeries.coeff_succ_mul_X, hC2_coeff m, nsmul_eq_mul]
      calc ‖(catalan (m + 1) : ℂ) * z ^ (m + 1)‖
        _ ≤ (4 * ‖z‖) ^ (m + 1) := norm_catalan_mul_pow_le (m + 1)
  have h1 : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (1 : PowerSeries ℕ) • z ^ n‖ := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h0 ↦ False.elim (Finset.notMem_singleton.mp hn h0),
      zero_smul, norm_zero]
  have heq := congrArg (fun f : PowerSeries ℕ ↦ f.evalAt z)
    PowerSeries.catalanSeries_sq_mul_X_add_one
  rw [PowerSeries.evalAt_add_of_summable_norm hC2X h1, PowerSeries.evalAt_one,
    PowerSeries.evalAt_mul_of_summable_norm hC2 hX, PowerSeries.evalAt_X,
    sq PowerSeries.catalanSeries, PowerSeries.evalAt_mul_of_summable_norm hC hC,
    ← sq, ← catalanEvalC_def] at heq
  exact heq

/-- Uniform bound $\|C(z)\| \le 2$ on the open disk $\|z\| < 1 / 4$. -/
theorem norm_catalanEvalC_le_two {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    ‖catalanEvalC z‖ ≤ 2 := by
  have hsum := hasSum_catalan_complex hz
  have hnorm_sum := summable_norm_catalan_mul_pow_complex hz
  rw [← hsum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  calc ∑ k ∈ Finset.range N, ‖(catalan k : ℂ) * z ^ k‖
    _ = ∑ k ∈ Finset.range N, (catalan k : ℝ) * ‖z‖ ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ ∑ k ∈ Finset.range N, (catalan k : ℝ) * (1 / 4 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        gcongr
    _ = ∑ k ∈ Finset.range N, (catalan k : ℝ) / 4 ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ 2 := le_of_lt (sum_catalan_div_four_pow_lt_two N)

/-- Radical square identity $(1 - 2 z C(z))^2 = 1 - 4 z$ on $\|z\| < 1 / 4$. -/
theorem one_sub_two_mul_catalanEvalC_sq {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    (1 - 2 * z * catalanEvalC z) ^ 2 = 1 - 4 * z := by
  have hq := catalanEvalC_sq_mul_add_one hz
  calc (1 - 2 * z * catalanEvalC z) ^ 2
    _ = 1 - 4 * z * catalanEvalC z + 4 * z * (catalanEvalC z ^ 2 * z) := by ring
    _ = 1 - 4 * z * catalanEvalC z + 4 * z * (catalanEvalC z - 1) := by
        rw [show catalanEvalC z ^ 2 * z = catalanEvalC z - 1 by linear_combination hq]
    _ = 1 - 4 * z := by ring

/-- Positive real part $0 < \mathrm{Re}(1 - 2 z C(z))$ on $\|z\| < 1 / 4$. -/
theorem re_one_sub_two_mul_catalanEvalC_pos {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    0 < (1 - 2 * z * catalanEvalC z).re := by
  have hC : ‖catalanEvalC z‖ ≤ 2 := norm_catalanEvalC_le_two hz
  have hprod : ‖2 * z * catalanEvalC z‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    nlinarith [norm_nonneg z, norm_nonneg (catalanEvalC z)]
  have hre : (2 * z * catalanEvalC z).re < 1 :=
    lt_of_le_of_lt (Complex.re_le_norm _) hprod
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- Sector bound $|\mathrm{Im}(1 - 2 z C(z))| < \mathrm{Re}(1 - 2 z C(z))$ on
$\|z\| < 1 / 4$. -/
theorem abs_im_one_sub_two_mul_catalanEvalC_lt_re {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    |(1 - 2 * z * catalanEvalC z).im| < (1 - 2 * z * catalanEvalC z).re := by
  set w : ℂ := 1 - 2 * z * catalanEvalC z
  have hw_re : 0 < w.re := re_one_sub_two_mul_catalanEvalC_pos hz
  have hw_sq : w ^ 2 = 1 - 4 * z := one_sub_two_mul_catalanEvalC_sq hz
  have hsq_re : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  have hz_re : z.re < 1 / 4 := lt_of_le_of_lt (Complex.re_le_norm z) hz
  have h4z_re : (1 - 4 * z).re = 1 - 4 * z.re := by simp
  have hdiff_pos : 0 < w.re ^ 2 - w.im ^ 2 := by
    rw [← hsq_re, hw_sq, h4z_re]
    linarith
  have habs_sq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs w.im).symm
  rw [habs_sq] at hdiff_pos
  nlinarith [abs_nonneg w.im]

/-! ### Complex characteristic roots and Binet representations -/

/-- First complex characteristic root $\alpha(a, b) = \frac{a + \sqrt{a^2 + 4 b}}{2}$ of
$X^2 - a X - b = 0$. -/
noncomputable def genFibRootC₁ (a b : ℝ) : ℂ :=
  if 0 ≤ a ^ 2 + 4 * b then
    (((a + Real.sqrt (a ^ 2 + 4 * b)) / 2 : ℝ) : ℂ)
  else
    ((a : ℂ) + Complex.I * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ)) / 2

/-- Unapplied definitional unfolding for `genFibRootC₁`. -/
theorem genFibRootC₁_def (a b : ℝ) :
    genFibRootC₁ a b =
      if 0 ≤ a ^ 2 + 4 * b then
        (((a + Real.sqrt (a ^ 2 + 4 * b)) / 2 : ℝ) : ℂ)
      else
        ((a : ℂ) + Complex.I * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ)) / 2 := by rfl

/-- Second complex characteristic root $\beta(a, b) = \frac{a - \sqrt{a^2 + 4 b}}{2}$ of
$X^2 - a X - b = 0$. -/
noncomputable def genFibRootC₂ (a b : ℝ) : ℂ :=
  if 0 ≤ a ^ 2 + 4 * b then
    (((a - Real.sqrt (a ^ 2 + 4 * b)) / 2 : ℝ) : ℂ)
  else
    ((a : ℂ) - Complex.I * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ)) / 2

/-- Unapplied definitional unfolding for `genFibRootC₂`. -/
theorem genFibRootC₂_def (a b : ℝ) :
    genFibRootC₂ a b =
      if 0 ≤ a ^ 2 + 4 * b then
        (((a - Real.sqrt (a ^ 2 + 4 * b)) / 2 : ℝ) : ℂ)
      else
        ((a : ℂ) - Complex.I * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ)) / 2 := by rfl

/-- Vieta sum $\alpha(a, b) + \beta(a, b) = a$. -/
theorem genFibRootC₁_add_genFibRootC₂ (a b : ℝ) :
    genFibRootC₁ a b + genFibRootC₂ a b = (a : ℂ) := by
  rw [genFibRootC₁_def, genFibRootC₂_def]
  split_ifs
  · push_cast
    ring
  · ring

/-- Vieta product $\alpha(a, b) \beta(a, b) = -b$. -/
theorem genFibRootC₁_mul_genFibRootC₂ (a b : ℝ) :
    genFibRootC₁ a b * genFibRootC₂ a b = (-b : ℂ) := by
  rw [genFibRootC₁_def, genFibRootC₂_def]
  split_ifs with h
  · have hsqC : (Real.sqrt (a ^ 2 + 4 * b) : ℂ) ^ 2 = ((a ^ 2 + 4 * b : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt h
    push_cast at hsqC ⊢
    linear_combination -hsqC / 4
  · have hneg : 0 ≤ -(a ^ 2 + 4 * b) := by linarith
    have hsq : (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ) ^ 2 = ((-(a ^ 2 + 4 * b) : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hneg
    calc (((a : ℂ) + Complex.I * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ)) / 2) *
          (((a : ℂ) - Complex.I * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ)) / 2)
      _ = ((a : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ) ^ 2) / 4 := by ring
      _ = ((a : ℂ) ^ 2 - (-1) * ((-(a ^ 2 + 4 * b) : ℝ) : ℂ)) / 4 := by
          rw [Complex.I_sq, hsq]
      _ = (-b : ℂ) := by
          push_cast
          ring

/-- Discriminant square $(\alpha(a, b) - \beta(a, b))^2 = a^2 + 4 b$. -/
theorem genFibRootC₁_sub_genFibRootC₂_sq (a b : ℝ) :
    (genFibRootC₁ a b - genFibRootC₂ a b) ^ 2 = ((a ^ 2 + 4 * b : ℝ) : ℂ) := by
  rw [genFibRootC₁_def, genFibRootC₂_def]
  split_ifs with h
  · have hsqC : (Real.sqrt (a ^ 2 + 4 * b) : ℂ) ^ 2 = ((a ^ 2 + 4 * b : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt h
    push_cast at hsqC ⊢
    linear_combination hsqC
  · have hneg : 0 ≤ -(a ^ 2 + 4 * b) := by linarith
    have hsq : (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ) ^ 2 = ((-(a ^ 2 + 4 * b) : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hneg
    calc ((((a : ℂ) + Complex.I * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ)) / 2) -
          (((a : ℂ) - Complex.I * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ)) / 2)) ^ 2
      _ = Complex.I ^ 2 * (Real.sqrt (-(a ^ 2 + 4 * b)) : ℂ) ^ 2 := by ring
      _ = (-1) * ((-(a ^ 2 + 4 * b) : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]
      _ = ((a ^ 2 + 4 * b : ℝ) : ℂ) := by push_cast; ring

/-- Distinctness $\alpha(a, b) \ne \beta(a, b)$ when $a^2 + 4 b \ne 0$. -/
theorem genFibRootC₁_sub_genFibRootC₂_ne_zero {a b : ℝ} (hdisc : a ^ 2 + 4 * b ≠ 0) :
    genFibRootC₁ a b - genFibRootC₂ a b ≠ 0 := by
  intro h0
  have hsq := genFibRootC₁_sub_genFibRootC₂_sq a b
  rw [h0, zero_pow (by norm_num)] at hsq
  exact hdisc (Complex.ofReal_injective hsq.symm)

/-- Binet representation $L_{a,b}(n) = \alpha(a, b)^n + \beta(a, b)^n$ in $\mathbb{C}$. -/
theorem genLucas_cast_eq_pow_add_pow (a b : ℝ) (n : ℕ) :
    ((genLucas a b n : ℝ) : ℂ) = genFibRootC₁ a b ^ n + genFibRootC₂ a b ^ n := by
  rw [genLucas_def]
  have h := LinearRecurrence.lucasV_eq_add_pow (genFibRootC₁ a b) (genFibRootC₂ a b) n
  rw [genFibRootC₁_add_genFibRootC₂, genFibRootC₁_mul_genFibRootC₂] at h
  have hmap := (LinearRecurrence.map_lucasV Complex.ofRealHom a (-b) n).symm
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_neg] at hmap
  exact hmap.symm.trans h

/-- Binet product identity
$(\alpha(a, b) - \beta(a, b)) F_{a,b}(n) = \alpha(a, b)^n - \beta(a, b)^n$ in $\mathbb{C}$. -/
theorem sub_mul_genFib_cast_eq_pow_sub_pow (a b : ℝ) (n : ℕ) :
    (genFibRootC₁ a b - genFibRootC₂ a b) * ((genFib a b n : ℝ) : ℂ) =
      genFibRootC₁ a b ^ n - genFibRootC₂ a b ^ n := by
  rw [genFib_def]
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (genFibRootC₁ a b) (genFibRootC₂ a b) n
  rw [genFibRootC₁_add_genFibRootC₂, genFibRootC₁_mul_genFibRootC₂] at h
  have hmap := (LinearRecurrence.map_lucasU Complex.ofRealHom a (-b) n).symm
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_neg] at hmap
  rwa [← hmap]

/-- Binet quotient $F_{a,b}(n) = (\alpha(a, b)^n - \beta(a, b)^n) / (\alpha(a, b) - \beta(a, b))$
in $\mathbb{C}$ when $a^2 + 4 b \ne 0$. -/
theorem genFib_cast_eq_pow_sub_pow_div {a b : ℝ} (hdisc : a ^ 2 + 4 * b ≠ 0) (n : ℕ) :
    ((genFib a b n : ℝ) : ℂ) =
      (genFibRootC₁ a b ^ n - genFibRootC₂ a b ^ n) /
        (genFibRootC₁ a b - genFibRootC₂ a b) := by
  rw [eq_div_iff (genFibRootC₁_sub_genFibRootC₂_ne_zero hdisc), mul_comm,
    sub_mul_genFib_cast_eq_pow_sub_pow]

/-- Principal real square-root identification: if $u \in \mathbb{C}$ satisfies
$\mathrm{Re}(u) > 0$ and $u^2 = r \in \mathbb{R}$, then $r > 0$ and $u = \sqrt{r}$. -/
theorem complex_eq_ofReal_sqrt_of_sq_eq {u : ℂ} {r : ℝ} (hu : 0 < u.re)
    (hsq : u ^ 2 = (r : ℂ)) :
    0 < r ∧ u = (Real.sqrt r : ℂ) := by
  have him : (u ^ 2).im = 0 := by rw [hsq, Complex.ofReal_im]
  have him2 : 2 * u.re * u.im = 0 := by
    rw [sq, Complex.mul_im] at him
    linarith
  have huim : u.im = 0 := by
    rcases mul_eq_zero.mp him2 with h2 | huim
    · linarith
    · exact huim
  have hre : (u ^ 2).re = r := by rw [hsq, Complex.ofReal_re]
  have hr_eq : r = u.re ^ 2 := by
    rw [sq, Complex.mul_re, huim] at hre
    linarith
  refine ⟨by rw [hr_eq]; positivity, ?_⟩
  apply Complex.ext
  · rw [Complex.ofReal_re, hr_eq, Real.sqrt_sq (le_of_lt hu)]
  · rw [Complex.ofReal_im, huim]

/-! ### Summability and closed-form `HasSum` theorems for $V_1, V_2, V_3, V_4$ -/

private theorem summable_norm_genLucasSuccSeries {a b x : ℝ}
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    Summable fun n : ℕ ↦ ‖(((catalan n : ℝ) * genLucas a b (n + 1) * x ^ n : ℝ) : ℂ)‖ := by
  let α := genFibRootC₁ a b
  let β := genFibRootC₂ a b
  have h1 := (summable_norm_catalan_mul_pow_complex hα).mul_left ‖α‖
  have h2 := (summable_norm_catalan_mul_pow_complex hβ).mul_left ‖β‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h1.add h2)
  have hterm : (((catalan n : ℝ) * genLucas a b (n + 1) * x ^ n : ℝ) : ℂ) =
      α * ((catalan n : ℂ) * (α * (x : ℂ)) ^ n) +
        β * ((catalan n : ℂ) * (β * (x : ℂ)) ^ n) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
    rw [genLucas_cast_eq_pow_add_pow a b (n + 1)]
    ring
  rw [hterm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul α, norm_mul β]

/-- Summability of $\sum_{n=0}^\infty C(n) L_{a,b}(n + 1) x^n$ when $\|\alpha x\| < 1/4$ and
$\|\beta x\| < 1/4$. -/
theorem summable_catGenLucasSuccSeries {a b x : ℝ}
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    Summable fun n : ℕ ↦ (catalan n : ℝ) * genLucas a b (n + 1) * x ^ n := by
  have hc := (summable_norm_genLucasSuccSeries hα hβ).of_norm
  exact (Complex.reCLM.summable hc).congr fun n ↦ Complex.ofReal_re _

private theorem summable_norm_genFibSuccSeries {a b x : ℝ}
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    Summable fun n : ℕ ↦ ‖(((catalan n : ℝ) * genFib a b (n + 1) * x ^ n : ℝ) : ℂ)‖ := by
  let α := genFibRootC₁ a b
  let β := genFibRootC₂ a b
  by_cases hdisc : a ^ 2 + 4 * b = 0
  · have hαβ : α = β := by
      have hsq := genFibRootC₁_sub_genFibRootC₂_sq a b
      rw [hdisc, Complex.ofReal_zero] at hsq
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have ha : (a : ℂ) = 2 * α := by
      have hadd : α + β = (a : ℂ) := genFibRootC₁_add_genFibRootC₂ a b
      rw [← hαβ] at hadd
      linear_combination -hadd
    have hb : (-b : ℂ) = α ^ 2 := by
      have hmul : α * β = (-b : ℂ) := genFibRootC₁_mul_genFibRootC₂ a b
      rw [← hαβ, ← sq] at hmul
      exact hmul.symm
    have hgeom : Summable fun n : ℕ ↦ (4 * ‖α * (x : ℂ)‖) ^ n :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    have hF : ((genFib a b (n + 1) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) * α ^ n := by
      rw [genFib_def]
      have hmap := (LinearRecurrence.map_lucasU Complex.ofRealHom a (-b) (n + 1)).symm
      simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_neg] at hmap
      rw [← hmap, ha, hb]
      simpa using LinearRecurrence.lucasU_eq_of_repeated_root α (Nat.succ_pos n)
    have hterm : (((catalan n : ℝ) * genFib a b (n + 1) * x ^ n : ℝ) : ℂ) =
        (((n + 1) * catalan n : ℕ) : ℂ) * (α * (x : ℂ)) ^ n := by
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
      rw [hF]
      push_cast
      ring
    have hle : (((n + 1) * catalan n : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
      exact_mod_cast (succ_mul_catalan_eq_centralBinom n).symm ▸ Nat.centralBinom_le_four_pow n
    rw [hterm, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  · have h1 := (summable_norm_catalan_mul_pow_complex hα).mul_left (‖α‖ / ‖α - β‖)
    have h2 := (summable_norm_catalan_mul_pow_complex hβ).mul_left (‖β‖ / ‖α - β‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h1.add h2)
    have hterm : (((catalan n : ℝ) * genFib a b (n + 1) * x ^ n : ℝ) : ℂ) =
        (α / (α - β)) * ((catalan n : ℂ) * (α * (x : ℂ)) ^ n) -
          (β / (α - β)) * ((catalan n : ℂ) * (β * (x : ℂ)) ^ n) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
      rw [genFib_cast_eq_pow_sub_pow_div hdisc (n + 1)]
      ring
    rw [hterm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (α / (α - β)), norm_mul (β / (α - β)), norm_div, norm_div]

/-- Summability of $\sum_{n=0}^\infty C(n) F_{a,b}(n + 1) x^n$ when $\|\alpha x\| < 1/4$ and
$\|\beta x\| < 1/4$. -/
theorem summable_catGenFibSuccSeries {a b x : ℝ}
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    Summable fun n : ℕ ↦ (catalan n : ℝ) * genFib a b (n + 1) * x ^ n := by
  have hc := (summable_norm_genFibSuccSeries hα hβ).of_norm
  exact (Complex.reCLM.summable hc).congr fun n ↦ Complex.ofReal_re _

private theorem catalan_succ_le_four_mul (n : ℕ) : catalan (n + 1) ≤ 4 * catalan n := by
  have hmul : (n + 1) * (n + 2) * catalan (n + 1) =
      2 * (2 * n + 1) * (n + 1) * catalan n := by
    calc (n + 1) * (n + 2) * catalan (n + 1)
      _ = (n + 1) * ((n + 1 + 1) * catalan (n + 1)) := by ring
      _ = (n + 1) * (n + 1).centralBinom := by rw [succ_mul_catalan_eq_centralBinom]
      _ = 2 * (2 * n + 1) * n.centralBinom := Nat.succ_mul_centralBinom_succ n
      _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by
          rw [succ_mul_catalan_eq_centralBinom]
      _ = 2 * (2 * n + 1) * (n + 1) * catalan n := by ring
  have hle : 2 * (2 * n + 1) * (n + 1) * catalan n ≤
      (n + 1) * (n + 2) * (4 * catalan n) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left (hmul ▸ hle) (by positivity)

/-- Summability of $\sum_{n=0}^\infty C(n) F_{a,b}(n) x^n$ when $\|\alpha x\| < 1/4$ and
$\|\beta x\| < 1/4$. -/
theorem summable_catGenFibSeries {a b x : ℝ}
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    Summable fun n : ℕ ↦ (catalan n : ℝ) * genFib a b n * x ^ n := by
  by_cases hb : b = 0
  · subst hb
    rw [← summable_nat_add_iff 2]
    have h1 := ((summable_catGenFibSuccSeries hα hβ).mul_left (a * x ^ 2)).mul_left 16
    refine Summable.of_norm_bounded h1.norm fun n ↦ ?_
    have hcat2 : catalan (n + 2) ≤ 16 * catalan n := by
      have h1' : catalan (n + 2) ≤ 4 * catalan (n + 1) := catalan_succ_le_four_mul (n + 1)
      have h2' : catalan (n + 1) ≤ 4 * catalan n := catalan_succ_le_four_mul n
      exact h1'.trans ((Nat.mul_le_mul_left 4 h2').trans (by ring_nf; rfl))
    have hF : genFib a 0 (n + 2) = a * genFib a 0 (n + 1) := by
      rw [genFib_add_two]
      ring
    rw [hF, Real.norm_eq_abs, norm_mul (16 : ℝ), Real.norm_ofNat, Real.norm_eq_abs]
    have heq1 : (catalan (n + 2) : ℝ) * (a * genFib a 0 (n + 1)) * x ^ (n + 2) =
        (catalan (n + 2) : ℝ) * (a * x ^ 2 * (genFib a 0 (n + 1) * x ^ n)) := by ring
    have heq2 : a * x ^ 2 * ((catalan n : ℝ) * genFib a 0 (n + 1) * x ^ n) =
        (catalan n : ℝ) * (a * x ^ 2 * (genFib a 0 (n + 1) * x ^ n)) := by ring
    rw [heq1, heq2, abs_mul (catalan (n + 2) : ℝ), abs_mul (catalan n : ℝ),
      Nat.abs_cast, Nat.abs_cast]
    have hcat2R : (catalan (n + 2) : ℝ) ≤ 16 * (catalan n : ℝ) := by exact_mod_cast hcat2
    nlinarith [abs_nonneg (a * x ^ 2 * (genFib a 0 (n + 1) * x ^ n))]
  · have hL := summable_catGenLucasSuccSeries hα hβ
    have hF := summable_catGenFibSuccSeries hα hβ
    have hcomb := (hL.sub (hF.mul_left a)).mul_left (1 / (2 * b))
    refine hcomb.congr fun n ↦ ?_
    rw [catalan_mul_genLucas_succ]
    field_simp
    ring

/-- Summability of $\sum_{n=0}^\infty C(n) F_{a,b}(n + j + 1) x^n$ when $\|\alpha x\| < 1/4$ and
$\|\beta x\| < 1/4$. -/
theorem summable_catGenFibShiftSeries {a b x : ℝ} (j : ℕ)
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    Summable fun n : ℕ ↦ (catalan n : ℝ) * genFib a b (n + j + 1) * x ^ n := by
  have h1 := (summable_catGenFibSuccSeries hα hβ).mul_left (genFib a b (j + 1))
  have h2 := (summable_catGenFibSeries hα hβ).mul_left (b * genFib a b j)
  refine (h1.add h2).congr fun n ↦ ?_
  rw [catalan_mul_genFib_add_succ]
  ring

private theorem catalan_roots_radical_identities {a b x : ℝ}
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    let α := genFibRootC₁ a b
    let β := genFibRootC₂ a b
    let wα := 1 - 2 * (α * (x : ℂ)) * catalanEvalC (α * (x : ℂ))
    let wβ := 1 - 2 * (β * (x : ℂ)) * catalanEvalC (β * (x : ℂ))
    0 < 1 - 4 * a * x - 16 * b * x ^ 2 ∧
      wα * wβ = (Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2) : ℂ) ∧
      0 < 1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2) ∧
      wα + wβ =
        (Real.sqrt (2 * (1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2))) : ℂ) := by
  intro α β wα wβ
  have hwα_re : 0 < wα.re := re_one_sub_two_mul_catalanEvalC_pos hα
  have hwβ_re : 0 < wβ.re := re_one_sub_two_mul_catalanEvalC_pos hβ
  have hwα_im : |wα.im| < wα.re := abs_im_one_sub_two_mul_catalanEvalC_lt_re hα
  have hwβ_im : |wβ.im| < wβ.re := abs_im_one_sub_two_mul_catalanEvalC_lt_re hβ
  have hwα_sq : wα ^ 2 = 1 - 4 * (α * (x : ℂ)) := one_sub_two_mul_catalanEvalC_sq hα
  have hwβ_sq : wβ ^ 2 = 1 - 4 * (β * (x : ℂ)) := one_sub_two_mul_catalanEvalC_sq hβ
  have hprod_re : 0 < (wα * wβ).re := by
    rw [Complex.mul_re]
    nlinarith [abs_nonneg wα.im, abs_nonneg wβ.im, neg_abs_le wα.im, le_abs_self wα.im,
      neg_abs_le wβ.im, le_abs_self wβ.im]
  have hprod_sq : (wα * wβ) ^ 2 = ((1 - 4 * a * x - 16 * b * x ^ 2 : ℝ) : ℂ) := by
    calc (wα * wβ) ^ 2
      _ = wα ^ 2 * wβ ^ 2 := by ring
      _ = (1 - 4 * (α * (x : ℂ))) * (1 - 4 * (β * (x : ℂ))) := by rw [hwα_sq, hwβ_sq]
      _ = 1 - 4 * (α + β) * (x : ℂ) + 16 * (α * β) * (x : ℂ) ^ 2 := by ring
      _ = ((1 - 4 * a * x - 16 * b * x ^ 2 : ℝ) : ℂ) := by
          rw [genFibRootC₁_add_genFibRootC₂, genFibRootC₁_mul_genFibRootC₂]
          push_cast
          ring
  obtain ⟨hΔ_pos, hprod_eq⟩ := complex_eq_ofReal_sqrt_of_sq_eq hprod_re hprod_sq
  set Δ := Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)
  have hsum_re : 0 < (wα + wβ).re := by
    rw [Complex.add_re]
    linarith
  have hsum_sq : (wα + wβ) ^ 2 = ((2 * (1 - 2 * a * x + Δ) : ℝ) : ℂ) := by
    calc (wα + wβ) ^ 2
      _ = wα ^ 2 + wβ ^ 2 + 2 * (wα * wβ) := by ring
      _ = (1 - 4 * (α * (x : ℂ))) + (1 - 4 * (β * (x : ℂ))) + 2 * (Δ : ℂ) := by
          rw [hwα_sq, hwβ_sq, hprod_eq]
      _ = 2 - 4 * (α + β) * (x : ℂ) + 2 * (Δ : ℂ) := by ring
      _ = ((2 * (1 - 2 * a * x + Δ) : ℝ) : ℂ) := by
          rw [genFibRootC₁_add_genFibRootC₂]
          push_cast
          ring
  obtain ⟨hA2_pos, hsum_eq⟩ := complex_eq_ofReal_sqrt_of_sq_eq hsum_re hsum_sq
  exact ⟨hΔ_pos, hprod_eq, by linarith, hsum_eq⟩

private theorem hasSum_of_cast {f : ℕ → ℝ} {w : ℂ}
    (h : HasSum (fun n : ℕ ↦ (f n : ℂ)) w) :
    HasSum f w.re ∧ (w.re : ℂ) = w := by
  have hre : HasSum f w.re := by simpa using Complex.reCLM.hasSum h
  have him : w.im = 0 := by
    have h1 := Complex.imCLM.hasSum h
    have h2 : (fun n : ℕ ↦ Complex.imCLM (f n : ℂ)) = fun _ ↦ 0 := by
      ext n
      exact Complex.ofReal_im (f n)
    rw [h2] at h1
    exact h1.unique hasSum_zero
  exact ⟨hre, Complex.ext rfl him.symm⟩

/-- **Corollary 6** (`\label{LGF1}`, `main.tex:505-515`):
for $x \ne 0$ and $\|\alpha(a, b) x\|, \|\beta(a, b) x\| < 1/4$,
$$\sum_{n=0}^\infty C(n) L_{a,b}(n + 1) x^n = V_2(x, a, b).$$ -/
theorem hasSum_catGenLucasSuccSeries {a b x : ℝ} (hx : x ≠ 0)
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genLucas a b (n + 1) * x ^ n)
      (V2ClosedForm x a b) := by
  set α := genFibRootC₁ a b
  set β := genFibRootC₂ a b
  set Cα := catalanEvalC (α * (x : ℂ))
  set Cβ := catalanEvalC (β * (x : ℂ))
  have hCα := (hasSum_catalan_complex hα).mul_left α
  have hCβ := (hasSum_catalan_complex hβ).mul_left β
  have hsumC : HasSum (fun n : ℕ ↦ (((catalan n : ℝ) * genLucas a b (n + 1) * x ^ n : ℝ) : ℂ))
      (α * Cα + β * Cβ) := by
    refine (hCα.add hCβ).congr_fun fun n ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
    rw [genLucas_cast_eq_pow_add_pow a b (n + 1)]
    ring
  obtain ⟨_, _, _, hsum_eq⟩ := catalan_roots_radical_identities hα hβ
  set Δ := Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)
  have hsqrt_div : Real.sqrt (2 * (1 - 2 * a * x + Δ)) / 2 =
      Real.sqrt ((1 - 2 * a * x + Δ) / 2) := by
    rw [show (1 - 2 * a * x + Δ) / 2 = (2 * (1 - 2 * a * x + Δ)) / 2 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  have hval : α * Cα + β * Cβ = (V2ClosedForm x a b : ℂ) := by
    have h1 : 2 * (1 - (x : ℂ) * (α * Cα + β * Cβ)) =
        (1 - 2 * (α * (x : ℂ)) * Cα) + (1 - 2 * (β * (x : ℂ)) * Cβ) := by ring
    rw [hsum_eq] at h1
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have h2 : (1 : ℂ) - (x : ℂ) * (α * Cα + β * Cβ) =
        (Real.sqrt (2 * (1 - 2 * a * x + Δ)) : ℂ) / 2 := by
      linear_combination h1 / 2
    have h3 : (x : ℂ) * (α * Cα + β * Cβ) =
        1 - (Real.sqrt (2 * (1 - 2 * a * x + Δ)) : ℂ) / 2 := by
      linear_combination -h2
    have hsub : α * Cα + β * Cβ =
        (1 / (x : ℂ)) * (1 - (Real.sqrt (2 * (1 - 2 * a * x + Δ)) : ℂ) / 2) := by
      rw [← h3, one_div, ← mul_assoc, inv_mul_cancel₀ hxC, one_mul]
    rw [hsub, V2ClosedForm_def, ← hsqrt_div]
    push_cast
    ring
  rw [hval] at hsumC
  exact (hasSum_of_cast hsumC).1

private theorem v1_series_cast_identities {a b x : ℝ} (hdisc : a ^ 2 + 4 * b ≠ 0)
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    let α := genFibRootC₁ a b
    let β := genFibRootC₂ a b
    let w : ℂ := (α / (α - β)) * catalanEvalC (α * (x : ℂ)) -
      (β / (α - β)) * catalanEvalC (β * (x : ℂ))
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genFib a b (n + 1) * x ^ n) w.re ∧
      (w.re : ℂ) = w ∧
      4 * x ^ 2 * (a ^ 2 + 4 * b) * w.re ^ 2 =
        2 * (1 - 2 * a * x - Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) := by
  intro α β w
  have hCα := (hasSum_catalan_complex hα).mul_left (α / (α - β))
  have hCβ := (hasSum_catalan_complex hβ).mul_left (β / (α - β))
  have hsumC : HasSum (fun n : ℕ ↦ (((catalan n : ℝ) * genFib a b (n + 1) * x ^ n : ℝ) : ℂ))
      w := by
    refine (hCα.sub hCβ).congr_fun fun n ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
    rw [genFib_cast_eq_pow_sub_pow_div hdisc (n + 1)]
    ring
  obtain ⟨hsumR, hwC⟩ := hasSum_of_cast hsumC
  obtain ⟨_, hprod_eq, _, _⟩ := catalan_roots_radical_identities hα hβ
  set Δ := Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)
  set wα := 1 - 2 * (α * (x : ℂ)) * catalanEvalC (α * (x : ℂ))
  set wβ := 1 - 2 * (β * (x : ℂ)) * catalanEvalC (β * (x : ℂ))
  have hne : α - β ≠ 0 := genFibRootC₁_sub_genFibRootC₂_ne_zero hdisc
  have hw_diff : 2 * (x : ℂ) * (α - β) * (w.re : ℂ) = wβ - wα := by
    rw [hwC]
    dsimp [w, wα, wβ]
    field_simp
    ring
  have hsq_eq : (2 * (x : ℂ) * (α - β) * (w.re : ℂ)) ^ 2 =
      2 - 4 * (a : ℂ) * (x : ℂ) - 2 * (Δ : ℂ) := by
    have hwα_sq : wα ^ 2 = 1 - 4 * (α * (x : ℂ)) := one_sub_two_mul_catalanEvalC_sq hα
    have hwβ_sq : wβ ^ 2 = 1 - 4 * (β * (x : ℂ)) := one_sub_two_mul_catalanEvalC_sq hβ
    have hadd : α + β = (a : ℂ) := genFibRootC₁_add_genFibRootC₂ a b
    calc (2 * (x : ℂ) * (α - β) * (w.re : ℂ)) ^ 2
      _ = (wβ - wα) ^ 2 := by rw [hw_diff]
      _ = wα ^ 2 + wβ ^ 2 - 2 * (wα * wβ) := by ring
      _ = (1 - 4 * (α * (x : ℂ))) + (1 - 4 * (β * (x : ℂ))) - 2 * (Δ : ℂ) := by
          rw [hwα_sq, hwβ_sq, hprod_eq]
      _ = 2 - 4 * (α + β) * (x : ℂ) - 2 * (Δ : ℂ) := by ring
      _ = 2 - 4 * (a : ℂ) * (x : ℂ) - 2 * (Δ : ℂ) := by rw [hadd]
  have hsqR : 4 * x ^ 2 * (a ^ 2 + 4 * b) * w.re ^ 2 = 2 * (1 - 2 * a * x - Δ) := by
    apply Complex.ofReal_injective
    have hdiscC : (a : ℂ) ^ 2 + 4 * (b : ℂ) = (α - β) ^ 2 := by
      have h := (genFibRootC₁_sub_genFibRootC₂_sq a b).symm
      push_cast at h
      exact h
    push_cast
    rw [hdiscC]
    linear_combination hsq_eq
  exact ⟨hsumR, hwC, hsqR⟩

/-- **Barry–Mwafise Formula** (`\label{FBarry}`, `main.tex:495`):
for $a^2 + 4 b \ne 0$, $x > 0$, and $\|\alpha(a, b) x\|, \|\beta(a, b) x\| < 1/4$,
$$\sum_{n=0}^\infty C(n) F_{a,b}(n + 1) x^n = V_1(x, a, b).$$ -/
theorem hasSum_catGenFibSuccSeries {a b x : ℝ} (hdisc : a ^ 2 + 4 * b ≠ 0) (hx : 0 < x)
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genFib a b (n + 1) * x ^ n)
      (V1ClosedForm x a b) := by
  set α := genFibRootC₁ a b
  set β := genFibRootC₂ a b
  obtain ⟨hsumR, hwC, hsqR⟩ := v1_series_cast_identities hdisc hα hβ
  set w : ℂ := (α / (α - β)) * catalanEvalC (α * (x : ℂ)) -
    (β / (α - β)) * catalanEvalC (β * (x : ℂ))
  obtain ⟨_, _, _, hsum_eq⟩ := catalan_roots_radical_identities hα hβ
  set Δ := Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)
  have hne : α - β ≠ 0 := genFibRootC₁_sub_genFibRootC₂_ne_zero hdisc
  have hs₁_pos : 0 < w.re := by
    set wα := 1 - 2 * (α * (x : ℂ)) * catalanEvalC (α * (x : ℂ))
    set wβ := 1 - 2 * (β * (x : ℂ)) * catalanEvalC (β * (x : ℂ))
    have hw_diff : 2 * (x : ℂ) * (α - β) * (w.re : ℂ) = wβ - wα := by
      rw [hwC]
      dsimp [w, wα, wβ]
      field_simp
      ring
    have hwα_sq : wα ^ 2 = 1 - 4 * (α * (x : ℂ)) := one_sub_two_mul_catalanEvalC_sq hα
    have hwβ_sq : wβ ^ 2 = 1 - 4 * (β * (x : ℂ)) := one_sub_two_mul_catalanEvalC_sq hβ
    have hmulC : 4 * (x : ℂ) * (α - β) *
        (((Real.sqrt (2 * (1 - 2 * a * x + Δ)) / 2 : ℝ) : ℂ) * (w.re : ℂ)) =
        4 * (x : ℂ) * (α - β) := by
      calc 4 * (x : ℂ) * (α - β) *
            (((Real.sqrt (2 * (1 - 2 * a * x + Δ)) / 2 : ℝ) : ℂ) * (w.re : ℂ))
        _ = (Real.sqrt (2 * (1 - 2 * a * x + Δ)) : ℂ) *
              (2 * (x : ℂ) * (α - β) * (w.re : ℂ)) := by push_cast; ring
        _ = (wα + wβ) * (wβ - wα) := by rw [← hsum_eq, hw_diff]
        _ = wβ ^ 2 - wα ^ 2 := by ring
        _ = (1 - 4 * (β * (x : ℂ))) - (1 - 4 * (α * (x : ℂ))) := by rw [hwβ_sq, hwα_sq]
        _ = 4 * (x : ℂ) * (α - β) := by ring
    have h4x_ne : 4 * (x : ℂ) * (α - β) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))) hne
    have h1C : (((Real.sqrt (2 * (1 - 2 * a * x + Δ)) / 2 * w.re : ℝ) : ℂ)) = (1 : ℂ) := by
      push_cast
      exact mul_left_cancel₀ h4x_ne (by simpa [mul_assoc] using hmulC)
    have h1R : Real.sqrt (2 * (1 - 2 * a * x + Δ)) / 2 * w.re = 1 :=
      Complex.ofReal_injective h1C
    have hsqrt_pos : 0 < Real.sqrt (2 * (1 - 2 * a * x + Δ)) / 2 := by
      have hpos : 0 < Real.sqrt (2 * (1 - 2 * a * x + Δ)) := by
        rw [Real.sqrt_pos]
        by_contra hle
        rw [not_lt] at hle
        rw [Real.sqrt_eq_zero_of_nonpos hle] at h1R
        linarith
      linarith
    nlinarith
  have hs₁_sqR : w.re ^ 2 =
      (1 / x) ^ 2 * ((1 - 2 * a * x - Δ) / (2 * (a ^ 2 + 4 * b))) := by
    have hx_ne : x ≠ 0 := ne_of_gt hx
    field_simp [hx_ne, hdisc]
    linarith
  have hs₁_eq : w.re = V1ClosedForm x a b := by
    rw [V1ClosedForm_def, ← Real.sqrt_sq (le_of_lt (one_div_pos.mpr hx)),
      ← Real.sqrt_mul (sq_nonneg (1 / x)), ← hs₁_sqR, Real.sqrt_sq (le_of_lt hs₁_pos)]
  rwa [← hs₁_eq]

/-- Counterexample to the shifted index $p(n + 1) = F(n + 2)$ in `main.tex:495`:
at $a = 1, b = 1, x = 1 / 16$,
$\sum_{n=0}^\infty C(n) F_{1,1}(n + 2) (1/16)^n \ne V_1(1/16, 1, 1)$. -/
theorem not_hasSum_catGenFib_add_two_V1 :
    ¬ HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genFib (1 : ℝ) 1 (n + 2) * (1 / 16 : ℝ) ^ n)
      (V1ClosedForm (1 / 16) 1 1) := by
  intro hsum
  set f : ℕ → ℝ := fun n ↦ (catalan n : ℝ) * genFib (1 : ℝ) 1 (n + 2) * (1 / 16 : ℝ) ^ n
  have hnn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp [f]
    rw [genFib_one_one]
    positivity
  have hle : ∑ n ∈ Finset.range 2, f n ≤ V1ClosedForm (1 / 16) 1 1 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ hnn n
  have hsum2 : ∑ n ∈ Finset.range 2, f n = 9 / 8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [f]
    rw [genFib_two, genFib_three, catalan_zero, catalan_one]
    norm_num
  have hsqrt11_gt : (331 / 100 : ℝ) < Real.sqrt 11 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hV1_sq : V1ClosedForm (1 / 16) 1 1 ^ 2 = (7 / 8 - Real.sqrt 11 / 4) * (256 / 10) := by
    rw [V1ClosedForm_def]
    have hΔ : (1 : ℝ) - 4 * 1 * (1 / 16) - 16 * 1 * (1 / 16) ^ 2 = 11 / 4 ^ 2 := by ring
    have hsqrt_div : Real.sqrt (11 / 4 ^ 2) = Real.sqrt 11 / 4 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsqrt11_lt : Real.sqrt 11 < 7 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have harg_nn :
        0 ≤ (1 - 2 * 1 * (1 / 16) - Real.sqrt (11 / 4 ^ 2)) / (2 * (1 ^ 2 + 4 * 1)) := by
      rw [hsqrt_div]
      linarith
    rw [hΔ, mul_pow, Real.sq_sqrt harg_nn, hsqrt_div]
    ring
  have hsq_le : (9 / 8 : ℝ) ^ 2 ≤ V1ClosedForm (1 / 16) 1 1 ^ 2 := by
    have h1 : (9 / 8 : ℝ) ≤ V1ClosedForm (1 / 16) 1 1 := hsum2 ▸ hle
    nlinarith
  linarith

/-- **Corollary 7** (`main.tex:531-539`):
for $b \ne 0$, $a^2 + 4 b \ne 0$, $x > 0$, and $\|\alpha(a, b) x\|, \|\beta(a, b) x\| < 1/4$,
$$\sum_{n=0}^\infty C(n) F_{a,b}(n) x^n = V_3(x, a, b).$$ -/
theorem hasSum_catGenFibSeries {a b x : ℝ} (hb : b ≠ 0) (hdisc : a ^ 2 + 4 * b ≠ 0)
    (hx : 0 < x) (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genFib a b n * x ^ n)
      (V3ClosedForm x a b) := by
  have hV2 := hasSum_catGenLucasSuccSeries (ne_of_gt hx) hα hβ
  have hV1 := hasSum_catGenFibSuccSeries hdisc hx hα hβ
  have hsum : HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genFib a b n * x ^ n)
      ((1 / (2 * b)) * (V2ClosedForm x a b - a * V1ClosedForm x a b)) := by
    refine ((hV2.sub (hV1.mul_left a)).mul_left (1 / (2 * b))).congr_fun fun n ↦ ?_
    rw [catalan_mul_genLucas_succ]
    field_simp
    ring
  obtain ⟨hΔ_pos, _, hA_pos, _⟩ := catalan_roots_radical_identities hα hβ
  obtain ⟨hsumR', _, hsqR⟩ := v1_series_cast_identities hdisc hα hβ
  set s : ℝ := (((genFibRootC₁ a b / (genFibRootC₁ a b - genFibRootC₂ a b)) *
      catalanEvalC (genFibRootC₁ a b * (x : ℂ)) -
    (genFibRootC₂ a b / (genFibRootC₁ a b - genFibRootC₂ a b)) *
      catalanEvalC (genFibRootC₂ a b * (x : ℂ)))).re
  have hw_eq : V1ClosedForm x a b = s := hV1.unique hsumR'
  set Δ := Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)
  have hB : 0 ≤ (1 - 2 * a * x - Δ) / (a ^ 2 + 4 * b) := by
    have hdiv_s : (1 - 2 * a * x - Δ) / (a ^ 2 + 4 * b) = 2 * (x * s) ^ 2 := by
      field_simp [hdisc]
      linarith
    rw [hdiv_s]
    positivity
  rwa [← V3ClosedForm_eq_sub_div x a b hb hdisc hx (le_of_lt hΔ_pos) hA_pos hB] at hsum

/-- Shifted Catalan–Fibonacci generating function evaluation (Equation (10), `main.tex:580`):
for $b \ne 0$, $a^2 + 4 b \ne 0$, $x > 0$, and $\|\alpha(a, b) x\|, \|\beta(a, b) x\| < 1/4$,
$$\sum_{n=0}^\infty C(n) F_{a,b}(n + j + 1) x^n =
  F_{a,b}(j + 1) V_1(x, a, b) + b F_{a,b}(j) V_3(x, a, b).$$ -/
theorem hasSum_catGenFibShiftSeries {a b x : ℝ} (j : ℕ) (hb : b ≠ 0)
    (hdisc : a ^ 2 + 4 * b ≠ 0) (hx : 0 < x)
    (hα : ‖genFibRootC₁ a b * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ a b * (x : ℂ)‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genFib a b (n + j + 1) * x ^ n)
      (genFib a b (j + 1) * V1ClosedForm x a b + b * genFib a b j * V3ClosedForm x a b) := by
  have hV1 := hasSum_catGenFibSuccSeries hdisc hx hα hβ
  have hV3 := hasSum_catGenFibSeries hb hdisc hx hα hβ
  refine ((hV1.mul_left (genFib a b (j + 1))).add
    (hV3.mul_left (b * genFib a b j))).congr_fun fun n ↦ ?_
  rw [catalan_mul_genFib_add_succ]
  ring

/-! ### Headline Section 4 series evaluations (`main.tex:567, 575`) -/

private theorem norm_genFibRootC_one_one_mul_eighth_lt :
    ‖genFibRootC₁ 1 1 * ((1 / 8 : ℝ) : ℂ)‖ < 1 / 4 ∧
      ‖genFibRootC₂ 1 1 * ((1 / 8 : ℝ) : ℂ)‖ < 1 / 4 := by
  have hsqrt5 : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [genFibRootC₁_def, genFibRootC₂_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
  constructor
  · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      show (1 ^ 2 + 4 * 1 : ℝ) = 5 by norm_num, abs_of_nonneg (by positivity)]
    linarith
  · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      show (1 ^ 2 + 4 * 1 : ℝ) = 5 by norm_num, abs_lt]
    constructor <;> linarith

/-- Fibonacci–Catalan infinite series evaluation at $x = 1 / 8$ (`main.tex:567`, OEIS A119694),
indexed from $n = 0$ (matching `n + 1` in $\sum_{n=1}^\infty \frac{1}{2^{3 n}} C(n) F_1(n)$):
$$\sum_{n=0}^\infty \frac{C(n + 1) F_{n + 1}}{2^{3 (n + 1)}} =
  4 \left(1 - \frac{3}{\sqrt{10}}\right).$$ -/
theorem hasSum_catalan_mul_fib_div_eight_pow :
    HasSum (fun n : ℕ ↦ (catalan (n + 1) : ℝ) * (Nat.fib (n + 1) : ℝ) / 2 ^ (3 * (n + 1)))
      (4 * (1 - 3 / Real.sqrt 10)) := by
  obtain ⟨hα, hβ⟩ := norm_genFibRootC_one_one_mul_eighth_lt
  have hV3 := hasSum_catGenFibSeries (a := 1) (b := 1) (x := 1 / 8)
    one_ne_zero (by norm_num) (by norm_num) hα hβ
  rw [V3ClosedForm_eighth_one_one] at hV3
  have h0 : HasSum (fun n : ℕ ↦ (catalan n : ℝ) * (Nat.fib n : ℝ) / 2 ^ (3 * n))
      (4 * (1 - 3 / Real.sqrt 10)) := by
    refine hV3.congr_fun fun n ↦ ?_
    rw [genFib_one_one]
    have hpow : (1 / 8 : ℝ) ^ n = 1 / 2 ^ (3 * n) := by
      rw [one_div, inv_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, one_div]
    rw [hpow, mul_one_div]
  rw [← hasSum_nat_add_iff' 1] at h0
  simpa using h0

/-- `tsum` form of `hasSum_catalan_mul_fib_div_eight_pow` (`main.tex:567`). -/
theorem tsum_catalan_mul_fib_div_eight_pow :
    ∑' n : ℕ, (catalan (n + 1) : ℝ) * (Nat.fib (n + 1) : ℝ) / 2 ^ (3 * (n + 1)) =
      4 * (1 - 3 / Real.sqrt 10) :=
  hasSum_catalan_mul_fib_div_eight_pow.tsum_eq

/-- Zero-indexed `HasSum` form of `hasSum_catalan_mul_fib_div_eight_pow` (`main.tex:567`). -/
theorem hasSum_catalan_mul_fib_div_eight_pow_of_zero :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * (Nat.fib n : ℝ) / 2 ^ (3 * n))
      (4 * (1 - 3 / Real.sqrt 10)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using hasSum_catalan_mul_fib_div_eight_pow

/-- Zero-indexed `tsum` form of `hasSum_catalan_mul_fib_div_eight_pow` (`main.tex:567`). -/
theorem tsum_catalan_mul_fib_div_eight_pow_of_zero :
    ∑' n : ℕ, (catalan n : ℝ) * (Nat.fib n : ℝ) / 2 ^ (3 * n) =
      4 * (1 - 3 / Real.sqrt 10) :=
  hasSum_catalan_mul_fib_div_eight_pow_of_zero.tsum_eq

private theorem norm_genFibRootC_two_one_mul_sixteenth_lt :
    ‖genFibRootC₁ 2 1 * ((1 / 16 : ℝ) : ℂ)‖ < 1 / 4 ∧
      ‖genFibRootC₂ 2 1 * ((1 / 16 : ℝ) : ℂ)‖ < 1 / 4 := by
  have hsqrt8 : Real.sqrt 8 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt0 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  rw [genFibRootC₁_def, genFibRootC₂_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
  constructor
  · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      show (2 ^ 2 + 4 * 1 : ℝ) = 8 by norm_num, abs_of_nonneg (by positivity)]
    linarith
  · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      show (2 ^ 2 + 4 * 1 : ℝ) = 8 by norm_num, abs_lt]
    constructor <;> linarith

/-- Pell–Catalan infinite series evaluation at $x = 1 / 16$ (`main.tex:575`, OEIS A372216),
indexed from $n = 0$ (matching `n + 1` in $\sum_{n=1}^\infty \frac{1}{2^{4 n}} C(n) F_2(n)$):
$$\sum_{n=0}^\infty \frac{C(n + 1) P_{n + 1}}{2^{4 (n + 1)}} = 8 - 2 \sqrt{13 + \sqrt{7}}.$$ -/
theorem hasSum_catalan_mul_pell_div_sixteen_pow :
    HasSum (fun n : ℕ ↦ (catalan (n + 1) : ℝ) * (Nat.pell (n + 1) : ℝ) / 2 ^ (4 * (n + 1)))
      (8 - 2 * Real.sqrt (13 + Real.sqrt 7)) := by
  obtain ⟨hα, hβ⟩ := norm_genFibRootC_two_one_mul_sixteenth_lt
  have hV3 := hasSum_catGenFibSeries (a := 2) (b := 1) (x := 1 / 16)
    one_ne_zero (by norm_num) (by norm_num) hα hβ
  rw [V3ClosedForm_sixteenth_two_one] at hV3
  have h0 : HasSum (fun n : ℕ ↦ (catalan n : ℝ) * (Nat.pell n : ℝ) / 2 ^ (4 * n))
      (8 - 2 * Real.sqrt (13 + Real.sqrt 7)) := by
    refine hV3.congr_fun fun n ↦ ?_
    rw [genFib_two_one]
    have hpow : (1 / 16 : ℝ) ^ n = 1 / 2 ^ (4 * n) := by
      rw [one_div, inv_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, one_div]
    rw [hpow, mul_one_div]
  rw [← hasSum_nat_add_iff' 1] at h0
  simpa using h0

/-- `tsum` form of `hasSum_catalan_mul_pell_div_sixteen_pow` (`main.tex:575`). -/
theorem tsum_catalan_mul_pell_div_sixteen_pow :
    ∑' n : ℕ, (catalan (n + 1) : ℝ) * (Nat.pell (n + 1) : ℝ) / 2 ^ (4 * (n + 1)) =
      8 - 2 * Real.sqrt (13 + Real.sqrt 7) :=
  hasSum_catalan_mul_pell_div_sixteen_pow.tsum_eq

/-- Zero-indexed `HasSum` form of `hasSum_catalan_mul_pell_div_sixteen_pow` (`main.tex:575`). -/
theorem hasSum_catalan_mul_pell_div_sixteen_pow_of_zero :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * (Nat.pell n : ℝ) / 2 ^ (4 * n))
      (8 - 2 * Real.sqrt (13 + Real.sqrt 7)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using hasSum_catalan_mul_pell_div_sixteen_pow

/-- Zero-indexed `tsum` form of `hasSum_catalan_mul_pell_div_sixteen_pow` (`main.tex:575`). -/
theorem tsum_catalan_mul_pell_div_sixteen_pow_of_zero :
    ∑' n : ℕ, (catalan n : ℝ) * (Nat.pell n : ℝ) / 2 ^ (4 * n) =
      8 - 2 * Real.sqrt (13 + Real.sqrt 7) :=
  hasSum_catalan_mul_pell_div_sixteen_pow_of_zero.tsum_eq

/-! ### Subsection 4.1 Multisection Catalan Closed Forms and Examples 2, 4 -/

private theorem genLucas_sq_add_four_neg_eq (a b : ℝ) (m : ℕ) :
    genLucas a b m ^ 2 + 4 * (-((-b) ^ m)) = (a ^ 2 + 4 * b) * genFib a b m ^ 2 := by
  have h := LinearRecurrence.lucasV_sq_sub_discriminant_mul_lucasU_sq a (-b) m
  simp only [← genFib_def, ← genLucas_def] at h
  linear_combination h

/-- **Subsection 4.1 Catalan–Fibonacci multisection closed form** (`main.tex:670`):
for $j \le m$, $b \ne 0$, $a^2 + 4 b \ne 0$, $F_{a,b}(m) \ne 0$, $x > 0$, and
$\|\alpha(L_{a,b}(m), -(-b)^m) x\|, \|\beta(L_{a,b}(m), -(-b)^m) x\| < 1/4$,
$$\sum_{n=0}^\infty C(n) F_{a,b}(m n + j) x^n =
  F_{a,b}(j) V_1\left(x, L_{a,b}(m), -(-b)^m\right) +
    (-b)^j F_{a,b}(m - j) V_3\left(x, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem hasSum_catMultisectionGenFibSeries {a b x : ℝ} {m j : ℕ} (hjm : j ≤ m)
    (hb : b ≠ 0) (hdisc : a ^ 2 + 4 * b ≠ 0) (hm : genFib a b m ≠ 0) (hx : 0 < x)
    (hα : ‖genFibRootC₁ (genLucas a b m) (-((-b) ^ m)) * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ (genLucas a b m) (-((-b) ^ m)) * (x : ℂ)‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genFib a b (m * n + j) * x ^ n)
      (genFib a b j * V1ClosedForm x (genLucas a b m) (-((-b) ^ m)) +
        (-b) ^ j * genFib a b (m - j) * V3ClosedForm x (genLucas a b m) (-((-b) ^ m))) := by
  have hb' : -((-b) ^ m) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero m (neg_ne_zero.mpr hb))
  have hdisc' : genLucas a b m ^ 2 + 4 * (-((-b) ^ m)) ≠ 0 := by
    rw [genLucas_sq_add_four_neg_eq]
    exact mul_ne_zero hdisc (pow_ne_zero 2 hm)
  have hV1 := hasSum_catGenFibSuccSeries hdisc' hx hα hβ
  have hV3 := hasSum_catGenFibSeries hb' hdisc' hx hα hβ
  refine ((hV1.mul_left (genFib a b j)).add
    (hV3.mul_left ((-b) ^ j * genFib a b (m - j)))).congr_fun fun n ↦ ?_
  rw [genFib_mul_add_eq_multisection_basis a b n hjm]
  ring

/-- **Subsection 4.1 Catalan–Lucas multisection closed form** (`main.tex:682`):
for $j \le m$, $b \ne 0$, $a^2 + 4 b \ne 0$, $F_{a,b}(m) \ne 0$, $x > 0$, and
$\|\alpha(L_{a,b}(m), -(-b)^m) x\|, \|\beta(L_{a,b}(m), -(-b)^m) x\| < 1/4$,
$$\sum_{n=0}^\infty C(n) L_{a,b}(m n + j) x^n =
  L_{a,b}(j) V_1\left(x, L_{a,b}(m), -(-b)^m\right) -
    (-b)^j L_{a,b}(m - j) V_3\left(x, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem hasSum_catMultisectionGenLucasSeries {a b x : ℝ} {m j : ℕ} (hjm : j ≤ m)
    (hb : b ≠ 0) (hdisc : a ^ 2 + 4 * b ≠ 0) (hm : genFib a b m ≠ 0) (hx : 0 < x)
    (hα : ‖genFibRootC₁ (genLucas a b m) (-((-b) ^ m)) * (x : ℂ)‖ < 1 / 4)
    (hβ : ‖genFibRootC₂ (genLucas a b m) (-((-b) ^ m)) * (x : ℂ)‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genLucas a b (m * n + j) * x ^ n)
      (genLucas a b j * V1ClosedForm x (genLucas a b m) (-((-b) ^ m)) -
        (-b) ^ j * genLucas a b (m - j) * V3ClosedForm x (genLucas a b m) (-((-b) ^ m))) := by
  have hb' : -((-b) ^ m) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero m (neg_ne_zero.mpr hb))
  have hdisc' : genLucas a b m ^ 2 + 4 * (-((-b) ^ m)) ≠ 0 := by
    rw [genLucas_sq_add_four_neg_eq]
    exact mul_ne_zero hdisc (pow_ne_zero 2 hm)
  have hV1 := hasSum_catGenFibSuccSeries hdisc' hx hα hβ
  have hV3 := hasSum_catGenFibSeries hb' hdisc' hx hα hβ
  refine ((hV1.mul_left (genLucas a b j)).sub
    (hV3.mul_left ((-b) ^ j * genLucas a b (m - j)))).congr_fun fun n ↦ ?_
  rw [genLucas_mul_add_eq_multisection_basis a b n hjm]
  ring

private theorem norm_genFibRootC_neg_one_neg_one :
    ‖genFibRootC₁ (-1) (-1)‖ = 1 ∧ ‖genFibRootC₂ (-1) (-1)‖ = 1 := by
  rw [genFibRootC₁_def, genFibRootC₂_def,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
    show -((-1 : ℝ) ^ 2 + 4 * (-1)) = 3 by norm_num]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hnorm1 : ‖(((-1 : ℝ) : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      show (((-1 : ℝ) : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2 =
        ⟨-1 / 2, Real.sqrt 3 / 2⟩ by apply Complex.ext <;> simp [div_eq_mul_inv],
      Complex.normSq_apply,
      show (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) =
        (1 + Real.sqrt 3 * Real.sqrt 3) / 4 by ring,
      hsq3]
    norm_num
  have hnorm2 : ‖(((-1 : ℝ) : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      show (((-1 : ℝ) : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2 =
        ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ by apply Complex.ext <;> simp [div_eq_mul_inv],
      Complex.normSq_apply,
      show (-1 / 2 : ℝ) * (-1 / 2) + -(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2) =
        (1 + Real.sqrt 3 * Real.sqrt 3) / 4 by ring,
      hsq3]
    norm_num
  exact ⟨hnorm1, hnorm2⟩

/-- **Example 2** in Subsection 4.1 (`main.tex:690-692`, OEIS A010892):
for $0 < x < 1 / 4$,
$$\sum_{n=0}^\infty C(n) F_{1,-1}(4 n + 1) x^n =
  \frac{\sqrt{\sqrt{16 x^2 + 4 x + 1} - 2 x - 1}}{\sqrt{6}\, x}.$$ -/
theorem hasSum_example2_catMultisectionGenFib {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genFib (1 : ℝ) (-1) (4 * n + 1) * x ^ n)
      (Real.sqrt (Real.sqrt (16 * x ^ 2 + 4 * x + 1) - 2 * x - 1) / (Real.sqrt 6 * x)) := by
  have hL4 : genLucas (1 : ℝ) (-1) 4 = -1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, genLucas_add_two, genLucas_three, genLucas_two]
    ring
  have hF3 : genFib (1 : ℝ) (-1) 3 = 0 := by
    rw [genFib_three]
    ring
  have hF4 : genFib (1 : ℝ) (-1) 4 = -1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, genFib_add_two, hF3, genFib_two]
    ring
  have hb4 : -((-(-1 : ℝ)) ^ 4) = -1 := by ring
  obtain ⟨hn1, hn2⟩ := norm_genFibRootC_neg_one_neg_one
  have hα : ‖genFibRootC₁ (genLucas 1 (-1) 4) (-((-(-1 : ℝ)) ^ 4)) * (x : ℂ)‖ < 1 / 4 := by
    rw [hL4, hb4, norm_mul, hn1, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0]
    exact hx1
  have hβ : ‖genFibRootC₂ (genLucas 1 (-1) 4) (-((-(-1 : ℝ)) ^ 4)) * (x : ℂ)‖ < 1 / 4 := by
    rw [hL4, hb4, norm_mul, hn2, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0]
    exact hx1
  have hsum := hasSum_catMultisectionGenFibSeries (a := 1) (b := -1) (m := 4) (j := 1)
    (by omega) (by norm_num) (by norm_num) (by rw [hF4]; norm_num) hx0 hα hβ
  rw [hL4, hb4, show (4 : ℕ) - 1 = 3 by rfl, hF3, genFib_one, one_mul, mul_zero,
    zero_mul, add_zero] at hsum
  have hV1 : V1ClosedForm x (-1) (-1) =
      Real.sqrt (Real.sqrt (16 * x ^ 2 + 4 * x + 1) - 2 * x - 1) / (Real.sqrt 6 * x) := by
    rw [V1ClosedForm_def,
      show (1 : ℝ) - 4 * (-1) * x - 16 * (-1) * x ^ 2 = 16 * x ^ 2 + 4 * x + 1 by ring,
      show (1 : ℝ) - 2 * (-1) * x - Real.sqrt (16 * x ^ 2 + 4 * x + 1) =
        -(Real.sqrt (16 * x ^ 2 + 4 * x + 1) - 2 * x - 1) by ring,
      show (2 : ℝ) * ((-1) ^ 2 + 4 * (-1)) = -6 by ring,
      neg_div_neg_eq]
    have hnum_nn : 0 ≤ Real.sqrt (16 * x ^ 2 + 4 * x + 1) - 2 * x - 1 := by
      have hsq_lt : (2 * x + 1) ^ 2 < 16 * x ^ 2 + 4 * x + 1 := by nlinarith
      have hlt : 2 * x + 1 < Real.sqrt (16 * x ^ 2 + 4 * x + 1) :=
        (Real.lt_sqrt (by linarith)).mpr hsq_lt
      linarith
    rw [Real.sqrt_div hnum_nn]
    ring
  rwa [hV1] at hsum

private theorem norm_genFibRootC_neg_five_neg_eight :
    ‖genFibRootC₁ (-5) (-8)‖ = 2 * Real.sqrt 2 ∧ ‖genFibRootC₂ (-5) (-8)‖ = 2 * Real.sqrt 2 := by
  rw [genFibRootC₁_def, genFibRootC₂_def,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
    show -((-5 : ℝ) ^ 2 + 4 * (-8)) = 7 by norm_num]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have hnorm1 : ‖(((-5 : ℝ) : ℂ) + Complex.I * (Real.sqrt 7 : ℂ)) / 2‖ = 2 * Real.sqrt 2 := by
    rw [← h8, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      show (((-5 : ℝ) : ℂ) + Complex.I * (Real.sqrt 7 : ℂ)) / 2 =
        ⟨-5 / 2, Real.sqrt 7 / 2⟩ by apply Complex.ext <;> simp [div_eq_mul_inv],
      Complex.normSq_apply,
      show (-5 / 2 : ℝ) * (-5 / 2) + Real.sqrt 7 / 2 * (Real.sqrt 7 / 2) =
        (25 + Real.sqrt 7 * Real.sqrt 7) / 4 by ring,
      hsq7]
    norm_num
  have hnorm2 : ‖(((-5 : ℝ) : ℂ) - Complex.I * (Real.sqrt 7 : ℂ)) / 2‖ = 2 * Real.sqrt 2 := by
    rw [← h8, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      show (((-5 : ℝ) : ℂ) - Complex.I * (Real.sqrt 7 : ℂ)) / 2 =
        ⟨-5 / 2, -(Real.sqrt 7 / 2)⟩ by apply Complex.ext <;> simp [div_eq_mul_inv],
      Complex.normSq_apply,
      show (-5 / 2 : ℝ) * (-5 / 2) + -(Real.sqrt 7 / 2) * -(Real.sqrt 7 / 2) =
        (25 + Real.sqrt 7 * Real.sqrt 7) / 4 by ring,
      hsq7]
    norm_num
  exact ⟨hnorm1, hnorm2⟩

/-- **Example 4** in Subsection 4.1 (repaired, `main.tex:698-700`, OEIS A002249):
for $0 < x$ with $8 \sqrt{2}\, x < 1$,
$$\sum_{n=0}^\infty C(n) L_{1,-2}(3 n + 1) x^n = V_1(x, -5, -8) + 6 V_3(x, -5, -8).$$ -/
theorem hasSum_example4_catMultisectionGenLucas_repaired {x : ℝ}
    (hx0 : 0 < x) (hx1 : 8 * Real.sqrt 2 * x < 1) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genLucas (1 : ℝ) (-2) (3 * n + 1) * x ^ n)
      (V1ClosedForm x (-5) (-8) + 6 * V3ClosedForm x (-5) (-8)) := by
  have hL3 : genLucas (1 : ℝ) (-2) 3 = -5 := by
    rw [genLucas_three]
    ring
  have hL2 : genLucas (1 : ℝ) (-2) 2 = -3 := by
    rw [genLucas_two]
    ring
  have hF3 : genFib (1 : ℝ) (-2) 3 = -1 := by
    rw [genFib_three]
    ring
  have hb3 : -((-(-2 : ℝ)) ^ 3) = -8 := by ring
  obtain ⟨hn1, hn2⟩ := norm_genFibRootC_neg_five_neg_eight
  have hα : ‖genFibRootC₁ (genLucas 1 (-2) 3) (-((-(-2 : ℝ)) ^ 3)) * (x : ℂ)‖ < 1 / 4 := by
    rw [hL3, hb3, norm_mul, hn1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    linarith
  have hβ : ‖genFibRootC₂ (genLucas 1 (-2) 3) (-((-(-2 : ℝ)) ^ 3)) * (x : ℂ)‖ < 1 / 4 := by
    rw [hL3, hb3, norm_mul, hn2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    linarith
  have hsum := hasSum_catMultisectionGenLucasSeries (a := 1) (b := -2) (m := 3) (j := 1)
    (by omega) (by norm_num) (by norm_num) (by rw [hF3]; norm_num) hx0 hα hβ
  rw [hL3, hb3, show (3 : ℕ) - 1 = 2 by rfl, hL2, genLucas_one, one_mul] at hsum
  have h6 : V1ClosedForm x (-5) (-8) - (-(-2 : ℝ)) ^ 1 * (-3 : ℝ) * V3ClosedForm x (-5) (-8) =
      V1ClosedForm x (-5) (-8) + 6 * V3ClosedForm x (-5) (-8) := by ring
  rwa [h6] at hsum

/-- Refutation of the literal display in Example 4 (`main.tex:699`) at $x = 1 / 64$:
$\sum_{n=0}^\infty C(n) L_{1,-2}(3 n + 1) (1/64)^n \ne
\frac{\sqrt{\sqrt{128 (1/64)^2 + 16 (1/64) + 1} - 8 (1/64) - 1}}{\sqrt{8}\, (1/64)}$. -/
theorem not_hasSum_example4_catMultisectionGenLucas_literal :
    ¬ HasSum (fun n : ℕ ↦ (catalan n : ℝ) * genLucas (1 : ℝ) (-2) (3 * n + 1) * (1 / 64 : ℝ) ^ n)
      (Real.sqrt (Real.sqrt (128 * (1 / 64 : ℝ) ^ 2 + 16 * (1 / 64 : ℝ) + 1) -
        8 * (1 / 64 : ℝ) - 1) / (Real.sqrt 8 * (1 / 64 : ℝ))) := by
  intro hlit
  have hsqrt2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hrep := hasSum_example4_catMultisectionGenLucas_repaired (x := 1 / 64)
    (by norm_num) (by linarith)
  have heq : V1ClosedForm (1 / 64) (-5) (-8) + 6 * V3ClosedForm (1 / 64) (-5) (-8) =
      Real.sqrt (Real.sqrt (128 * (1 / 64 : ℝ) ^ 2 + 16 * (1 / 64 : ℝ) + 1) -
        8 * (1 / 64 : ℝ) - 1) / (Real.sqrt 8 * (1 / 64 : ℝ)) :=
    hrep.unique hlit
  set s : ℝ := Real.sqrt (43 / 32)
  have hs_lt : s < 116 / 100 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hs_gt : (115 / 100 : ℝ) < s := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hV1_lt : V1ClosedForm (1 / 64) (-5) (-8) < 21 / 20 := by
    rw [V1ClosedForm_def,
      show (1 : ℝ) - 4 * (-5) * (1 / 64) - 16 * (-8) * (1 / 64) ^ 2 = 43 / 32 by ring,
      show (1 : ℝ) - 2 * (-5) * (1 / 64) - s = -(s - 37 / 32) by ring,
      show (2 : ℝ) * ((-5) ^ 2 + 4 * (-8)) = -14 by ring,
      neg_div_neg_eq]
    have harg_lt : (s - 37 / 32) / 14 < (21 / 1280 : ℝ) ^ 2 := by linarith
    have hsqrt_lt : Real.sqrt ((s - 37 / 32) / 14) < 21 / 1280 :=
      Real.sqrt_lt' (by norm_num) |>.mpr harg_lt
    linarith
  have hV3_lt : 6 * V3ClosedForm (1 / 64) (-5) (-8) < 24 / 100 := by
    rw [V3ClosedForm_def,
      show -16 * (-8 : ℝ) * (1 / 64) ^ 2 - 4 * (-5) * (1 / 64) + 1 = 43 / 32 by ring,
      show (2 * (-8 : ℝ) * s + 4 * (-5) * (-8) * (1 / 64) + 2 * (-8) + (-5) ^ 2) /
        (4 * (-8) + (-5) ^ 2) = (16 * s - 23 / 2) / 7 by ring]
    have harg_lt : (16 * s - 23 / 2) / 7 < (101 / 100 : ℝ) ^ 2 := by linarith
    have hsqrt_lt : Real.sqrt ((16 * s - 23 / 2) / 7) < 101 / 100 :=
      Real.sqrt_lt' (by norm_num) |>.mpr harg_lt
    linarith
  have ht_gt : (1131 / 1000 : ℝ) < Real.sqrt (41 / 32) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hnum_gt : (77 / 1000 : ℝ) <
      Real.sqrt (Real.sqrt (128 * (1 / 64 : ℝ) ^ 2 + 16 * (1 / 64 : ℝ) + 1) -
        8 * (1 / 64 : ℝ) - 1) := by
    rw [show 128 * (1 / 64 : ℝ) ^ 2 + 16 * (1 / 64 : ℝ) + 1 = 41 / 32 by ring]
    refine (Real.lt_sqrt (by norm_num)).mpr ?_
    linarith
  have hden_pos : 0 < Real.sqrt 8 * (1 / 64 : ℝ) := by positivity
  have hden_lt : Real.sqrt 8 * (1 / 64 : ℝ) < 283 / 6400 := by
    have hsqrt8_lt : Real.sqrt 8 < 283 / 100 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hlit_gt : (1.6 : ℝ) <
      Real.sqrt (Real.sqrt (128 * (1 / 64 : ℝ) ^ 2 + 16 * (1 / 64 : ℝ) + 1) -
        8 * (1 / 64 : ℝ) - 1) / (Real.sqrt 8 * (1 / 64 : ℝ)) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  linarith

end Papers.arxiv_2406_02937
