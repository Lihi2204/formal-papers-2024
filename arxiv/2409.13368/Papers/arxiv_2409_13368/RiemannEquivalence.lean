module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.Defs
public import Papers.arxiv_2409_13368.MainAsymptotic
public import Papers.arxiv_2409_13368.GranvilleFormula
public import Papers.arxiv_2409_13368.QuasiRiemann

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Equivalence with the Riemann Hypothesis (`§4`, Theorems `\label{2}` and `\label{3}`)

This module formalizes Section 4 (Steps 2–5), Theorem `\label{2}`, standalone Theorem `\label{3}`,
and concrete intended-domain non-vacuity checks for Thi Thu Nguyen, *Goldbach representations with
several primes* (`arXiv:2409.13368v1`):

* `goldbachAverage_isBigO_pow`, `goldbachDirichletSeries_summable`,
  `goldbachDirichletSeries_eq_mellin`, `goldbachDirichletSeries_sub_main_eq_mellin`, and
  `goldbachDirichletSeries_meromorphic_decomp`: Mellin transform representation of `f_k(s)` and
  meromorphic continuation from Granville's unconditional formula (`§4`, Step 2).
* `analyticOnNhd_mellin_granvilleTail`, `analyticOnNhd_zeroPoleSeries`, and
  `exists_ball_split_zeroPoleSeries`: analyticity of the Mellin remainder on
  `Re(s) > k - 2 + (4B + 2)/3 + η` and polar decomposition of `∑_ρ r_k(ρ) / (s - ρ - k + 1)`.
* `abscissa_analytic_eq_of_zetaZeroSup_lt_one`: identification of the infimum abscissa of
  analyticity `\eqref{infB}` when `B = zetaZeroSup < 1` (`§4`, Step 3).
* `quasi_riemann_hypothesis_nontrivial`: full standalone **Theorem `\label{3}`** on `S_k(X)` for
  every nontrivial zero `ρ` of `ζ`.
* `riemannHypothesis_iff_goldbachAverage`: **Theorem `\label{2}`** proving equivalence of
  `RiemannHypothesis` with `S_k(X) = X^k / k! + O_k(X^{k - 1/2 + ε})` for every `k ≥ 2` (`§4`,
  Steps 4–5).
* `goldbachWeight_two_four`, `goldbachAverage_two_four_pos`, `goldbachAverage_three_six_pos`, and
  `singularSeriesFactor_two_four_two`: concrete intended-domain non-vacuity computations.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 4 Steps 2–5, `\eqref{step4}`,
  `\eqref{infB}`, **Theorem `\label{2}`**, and **Theorem `\label{3}`**.
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2409_13368

open Asymptotics Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ArithmeticFunction

/-! ### 1. Polynomial Growth, Mellin Representation, and Meromorphic Decomposition (Step 2) -/

private lemma countable_zetaZeroIdx : Countable Complex.ZetaZeroIdx :=
  Set.countable_univ_iff.mp <|
    (Set.countable_iUnion fun n : ℕ ↦ (Complex.finite_zetaZeroIdx_norm_le n).countable).mono
      fun i _ ↦ Set.mem_iUnion.mpr
        ⟨⌈‖Complex.zetaZeroVal i‖⌉₊, Nat.le_ceil ‖Complex.zetaZeroVal i‖⟩

private lemma goldbachAverage_mono (k : ℕ) : Monotone (goldbachAverage k) := by
  intro x y hxy
  rw [goldbachAverage_def, goldbachAverage_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩)
    fun n _ _ ↦ goldbachWeight_nonneg k n

private lemma goldbachAverage_one_eq_psi (X : ℝ) :
    goldbachAverage 1 X = Chebyshev.psi X := by
  rw [goldbachAverage_def, Chebyshev.psi]
  refine Finset.sum_congr ?_ fun n _ ↦ goldbachWeight_one n
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

private lemma goldbachAverage_succ_le {k : ℕ} (hk : 1 ≤ k) (X : ℝ) :
    goldbachAverage (k + 1) X ≤ goldbachAverage k X * Chebyshev.psi X := by
  set N : ℕ := ⌊X⌋₊
  have hrew : ∀ n ∈ Finset.Icc 1 N, goldbachWeight (k + 1) n =
      ∑ m ∈ Finset.Icc 1 N, if m ≤ n then goldbachWeight k m * Λ (n - m) else 0 := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [goldbachWeight_succ]
    have hrg : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrg, Finset.sum_insert (by simp), goldbachWeight_zero_right hk, zero_mul, zero_add]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [goldbachAverage_def, Finset.sum_congr rfl hrew, Finset.sum_comm, ← goldbachAverage_one_eq_psi,
    goldbachAverage_def, goldbachAverage_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
  have hflt : (Finset.Icc 1 N).filter (fun n ↦ m ≤ n) = insert m (Finset.Icc (m + 1) N) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 : ∑ n ∈ Finset.Icc 1 N, (if m ≤ n then goldbachWeight k m * Λ (n - m) else 0) =
      goldbachWeight k m * ∑ n ∈ Finset.Icc (m + 1) N, Λ (n - m) := by
    rw [← Finset.sum_filter, hflt, Finset.sum_insert (by simp), Nat.sub_self,
      ArithmeticFunction.map_zero, mul_zero, zero_add, Finset.mul_sum]
  have h2 : ∑ n ∈ Finset.Icc (m + 1) N, Λ (n - m) = ∑ r ∈ Finset.Icc 1 (N - m), Λ r :=
    Finset.sum_nbij (fun n ↦ n - m) (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
      (fun a ha b hb h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
      (fun r hr ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at hr
                     exact ⟨r + m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
                       by dsimp only; omega⟩)
      fun _ _ ↦ rfl
  rw [h1, h2]
  simp_rw [goldbachWeight_one]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
      (Finset.mem_Icc.mp hr).2.trans (Nat.sub_le N m)⟩)
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) (goldbachWeight_nonneg k m)

private lemma goldbachAverage_le_pow {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 ≤ X) :
    goldbachAverage k X ≤ (Real.log 4 + 4) ^ k * X ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one, pow_one, goldbachAverage_one_eq_psi]; exact Chebyshev.psi_le_const_mul_self hX
  | succ m hm ih =>
    calc goldbachAverage (m + 1) X
        ≤ goldbachAverage m X * Chebyshev.psi X := goldbachAverage_succ_le hm X
      _ ≤ ((Real.log 4 + 4) ^ m * X ^ m) * ((Real.log 4 + 4) * X) :=
          mul_le_mul ih (Chebyshev.psi_le_const_mul_self hX)
            (Chebyshev.psi_nonneg X) (by positivity)
      _ = (Real.log 4 + 4) ^ (m + 1) * X ^ (m + 1) := by ring

/-- Average order bound `S_k(n) = O(n^k)` for every `k ≥ 1`. -/
theorem goldbachAverage_isBigO_pow {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ goldbachAverage k n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) :=
  .of_bound ((Real.log 4 + 4) ^ k) (Eventually.of_forall fun n ↦ by
    rw [Real.norm_of_nonneg (goldbachAverage_nonneg k n),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.rpow_natCast]
    exact goldbachAverage_le_pow hk (Nat.cast_nonneg n))

/-- Absolute convergence of `f_k(s) = ∑_{n ≥ 1} G_k(n) n^{-s}` on `Re(s) > k` for `k ≥ 1`. -/
theorem goldbachDirichletSeries_summable {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    Summable fun n : ℕ ↦
      if n = 0 then (0 : ℂ) else (goldbachWeight k n : ℂ) / (n : ℂ) ^ s := by
  have hO : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, goldbachWeight k m) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) :=
    (goldbachAverage_isBigO_pow hk).congr_left fun n ↦ by
      rw [goldbachAverage_def, Nat.floor_natCast]
  exact (LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (goldbachWeight_nonneg k)
    (Nat.cast_nonneg k) hs).congr fun n ↦ by simp only [LSeries.term_def]

/-- Mellin transform representation `f_k(s) = s ∫_1^∞ S_k(x) x^{-s - 1} dx` for `k ≥ 1` and
`Re(s) > k`. -/
theorem goldbachDirichletSeries_eq_mellin {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    goldbachDirichletSeries k s =
      s * ∫ x in Set.Ioi (1 : ℝ), (goldbachAverage k x : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hO : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, goldbachWeight k m) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) :=
    (goldbachAverage_isBigO_pow hk).congr_left fun n ↦ by
      rw [goldbachAverage_def, Nat.floor_natCast]
  have hL := LSeries_eq_mul_integral_of_nonneg (goldbachWeight k) (Nat.cast_nonneg k) hs hO
    (goldbachWeight_nonneg k)
  have hseries : goldbachDirichletSeries k s = LSeries (fun n ↦ (goldbachWeight k n : ℂ)) s := by
    rw [goldbachDirichletSeries_def, LSeries]; exact tsum_congr fun n ↦ by simp [LSeries.term_def]
  rw [hseries, hL]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [goldbachAverage_def, Complex.ofReal_sum, show -(s + 1) = -s - 1 by ring]

private lemma integrableOn_goldbachAverage_mul_cpow {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ ↦ (goldbachAverage k x : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : (k : ℝ) - s.re - 1 < -1) zero_lt_one
    ).const_mul ((Real.log 4 + 4) ^ k)).mono'
    ((Complex.continuous_ofReal.measurable.comp (goldbachAverage_mono k).measurable).mul
      (Complex.continuous_ofReal.measurable.pow_const (-s - 1))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (goldbachAverage_nonneg k x),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp only [sub_re, neg_re, one_re]
  exact (mul_le_mul_of_nonneg_right (goldbachAverage_le_pow hk hx0.le) (by positivity)).trans_eq
    (by rw [mul_assoc, ← Real.rpow_natCast x k, ← Real.rpow_add hx0]; congr 2; ring)

private lemma integrableOn_rpow_mul_cpow_main (k : ℕ) {s : ℂ} (hs : (k : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : (k : ℝ) - s.re - 1 < -1) zero_lt_one
    ).const_mul ((k.factorial : ℝ)⁻¹)).mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi)
    have hc1 : ContinuousAt (fun t : ℝ ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (((continuousAt_id.pow k).div_const _))
    exact (hc1.mul (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
      (Or.inr (zero_lt_one.trans hx).ne'))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [sub_re, neg_re, one_re, div_eq_inv_mul, mul_assoc, ← Real.rpow_natCast x k,
      ← Real.rpow_add hx0]
    exact le_of_eq (by congr 2; ring)

private lemma integral_Ioi_one_cpow_of_lt {a : ℂ} (ha : a.re < -1) :
    ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ a = -(a + 1)⁻¹ := by
  rw [integral_Ioi_cpow_of_lt ha zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
    div_eq_mul_inv, neg_mul, one_mul]

/-- Error-term Mellin identity for `k ≥ 1` and `Re(s) > k`:
`f_k(s) - 1 / ((s - k) (k - 1)!) = s ∫_1^∞ E_k(x) x^{-s - 1} dx + 1 / k!`. -/
theorem goldbachDirichletSeries_sub_main_eq_mellin {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    goldbachDirichletSeries k s - 1 / ((s - k) * ((k - 1).factorial : ℂ)) =
      (s * ∫ x in Set.Ioi (1 : ℝ), ((goldbachError k x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) +
        1 / (k.factorial : ℂ) := by
  have hint1 := integrableOn_goldbachAverage_mul_cpow hk hs
  have hint2 := integrableOn_rpow_mul_cpow_main k hs
  have hsub : ∫ x in Set.Ioi (1 : ℝ), ((goldbachError k x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      (∫ x in Set.Ioi (1 : ℝ), (goldbachAverage k x : ℂ) * (x : ℂ) ^ (-s - 1)) -
        ∫ x in Set.Ioi (1 : ℝ), ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [goldbachError_def, Complex.ofReal_sub, sub_mul]
  have hmain_eq : ∫ x in Set.Ioi (1 : ℝ),
      ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      ((k.factorial : ℂ) * (s - (k : ℂ)))⁻¹ := by
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
        (fun x : ℝ ↦ (k.factorial : ℂ)⁻¹ * (x : ℂ) ^ ((k : ℂ) - s - 1))
        (Set.Ioi (1 : ℝ)) := fun x hx ↦ by
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
      push_cast
      rw [div_eq_inv_mul, mul_assoc, mul_comm ((x : ℂ) ^ k), ← Complex.cpow_natCast (x : ℂ) k,
        ← Complex.cpow_add _ _ hx0]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_one_cpow_of_lt (by simpa using (by linarith : (k : ℝ) - s.re - 1 < -1)),
      show (k : ℂ) - s - 1 + 1 = -(s - (k : ℂ)) by ring, inv_neg, neg_neg, ← mul_inv]
  have hfac : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
    cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsk_ne : s - (k : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [hsub, mul_sub, ← goldbachDirichletSeries_eq_mellin hk hs, hmain_eq, sub_eq_iff_eq_add]
  have halg : s * ((k.factorial : ℂ) * (s - (k : ℂ)))⁻¹ =
      1 / ((s - (k : ℂ)) * ((k - 1).factorial : ℂ)) + 1 / (k.factorial : ℂ) := by
    rw [hfac]; field_simp [hsk_ne, hk_ne, hk1_ne]; ring
  rw [halg]; ring

/-- Remainder in Granville's unconditional formula:
`R_k(x) = S_k(x) - (x^k / k! + H_k(x))`. -/
noncomputable def granvilleTail (k : ℕ) (x : ℝ) : ℝ :=
  goldbachAverage k x - (x ^ k / (k.factorial : ℝ) + goldbachZeroSum k x)

/-- Definitional unfolding of `granvilleTail`. -/
theorem granvilleTail_def (k : ℕ) (x : ℝ) :
    granvilleTail k x =
      goldbachAverage k x - (x ^ k / (k.factorial : ℝ) + goldbachZeroSum k x) := rfl

private lemma continuousOn_goldbachZeroSum {k : ℕ} (hk : 2 ≤ k) :
    ContinuousOn (goldbachZeroSum k) (Set.Ioi (0 : ℝ)) := by
  have hterm : ContinuousOn (fun x : ℝ ↦ ∑' i : Complex.ZetaZeroIdx, goldbachZeroTerm k x i)
      (Set.Ioi (0 : ℝ)) := fun x₀ hx₀ ↦ by
    have hx₀_pos : 0 < x₀ := Set.mem_Ioi.mp hx₀
    set a : ℝ := x₀ / 2; set b : ℝ := 2 * x₀
    let M : ℝ := max 1 (b ^ k)
    have hc_Icc : ContinuousOn (fun x : ℝ ↦ ∑' i : Complex.ZetaZeroIdx, goldbachZeroTerm k x i)
        (Set.Icc a b) := by
      refine continuousOn_tsum (fun i x hx ↦ ?_)
        ((summable_goldbachZeroTerm hk one_pos).norm.mul_left M) fun i x hx ↦ ?_
      · have hx_pos : 0 < x := (half_pos hx₀_pos).trans_le hx.1
        rw [show (fun t : ℝ ↦ goldbachZeroTerm k t i) = fun t : ℝ ↦
            (-(k : ℂ) / ∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))) *
              (t : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) from
          funext fun t ↦ by rw [goldbachZeroTerm_def]; ring]
        exact (continuousAt_const.mul ((Complex.continuousAt_ofReal_cpow_const x _
          (Or.inr hx_pos.ne')))).continuousWithinAt
      · have hx_pos : 0 < x := (half_pos hx₀_pos).trans_le hx.1
        have hfac : goldbachZeroTerm k x i =
            (x : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) * goldbachZeroTerm k 1 i := by
          simp only [goldbachZeroTerm_def, Complex.ofReal_one, Complex.one_cpow, mul_one]; ring
        have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hexp_pos : 0 < (Complex.zetaZeroVal i).re + (k : ℝ) - 1 := by linarith [hstrip.1]
        have hpow_le : x ^ ((Complex.zetaZeroVal i).re + (k : ℝ) - 1) ≤ M := by
          rcases le_or_gt 1 x with hx1 | hx1
          · exact ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hstrip.2.1])).trans_eq
              (Real.rpow_natCast x k)).trans ((pow_le_pow_left₀ hx_pos.le hx.2 k).trans
                (le_max_right _ _))
          · exact (Real.rpow_le_one hx_pos.le hx1.le hexp_pos.le).trans (le_max_left _ _)
        rw [hfac, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp only [add_re, sub_re, natCast_re, one_re]
        exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    exact ((hc_Icc.mono Ioo_subset_Icc_self).continuousAt
      (Ioo_mem_nhds (by dsimp only [a]; linarith) (by dsimp only [b]; linarith))).continuousWithinAt
  exact (Complex.continuous_re.comp_continuousOn hterm).congr fun x _ ↦
    (goldbachZeroSum_def k x).symm

private lemma norm_goldbachZeroSum_le_pow {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    |goldbachZeroSum k x| ≤ (∑' i : Complex.ZetaZeroIdx, ‖goldbachZeroTerm k 1 i‖) * x ^ k := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hsum_x := summable_goldbachZeroTerm hk hx0
  calc |goldbachZeroSum k x|
      ≤ ∑' i : Complex.ZetaZeroIdx, ‖goldbachZeroTerm k x i‖ :=
        (Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hsum_x.norm)
    _ ≤ ∑' i : Complex.ZetaZeroIdx, x ^ k * ‖goldbachZeroTerm k 1 i‖ := by
        refine hsum_x.norm.tsum_le_tsum (fun i ↦ ?_)
          ((summable_goldbachZeroTerm hk one_pos).norm.mul_left _)
        have hfac : goldbachZeroTerm k x i =
            (x : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) * goldbachZeroTerm k 1 i := by
          simp only [goldbachZeroTerm_def, Complex.ofReal_one, Complex.one_cpow, mul_one]; ring
        rw [hfac, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp only [add_re, sub_re, natCast_re, one_re]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hx
          (by linarith [(Complex.zetaZeroVal_mem_criticalStrip i).2.1])).trans_eq
            (Real.rpow_natCast x k)) (norm_nonneg _)
    _ = (∑' i : Complex.ZetaZeroIdx, ‖goldbachZeroTerm k 1 i‖) * x ^ k := by
        rw [tsum_mul_left, mul_comm]

private lemma integrableOn_goldbachZeroSum_mul_cpow {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ ↦ ((goldbachZeroSum k x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : (k : ℝ) - s.re - 1 < -1) zero_lt_one
    ).const_mul (∑' i : Complex.ZetaZeroIdx, ‖goldbachZeroTerm k 1 i‖)).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_goldbachZeroSum hk).mono (Set.Ioi_subset_Ioi zero_le_one))
      ).aestronglyMeasurable measurableSet_Ioi).mul
      (Complex.continuous_ofReal.measurable.pow_const (-s - 1)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [sub_re, neg_re, one_re]
    exact (mul_le_mul_of_nonneg_right (norm_goldbachZeroSum_le_pow hk hx.le)
      (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_natCast x k, ← Real.rpow_add hx0]; congr 2; ring)

private lemma integrableOn_granvilleTail_mul_cpow {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ ↦ (granvilleTail k x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
  have hint := (integrableOn_goldbachAverage_mul_cpow (by omega) hs).sub
    ((integrableOn_rpow_mul_cpow_main k hs).add (integrableOn_goldbachZeroSum_mul_cpow hk hs))
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, Pi.add_apply, granvilleTail_def]; push_cast; ring

/-- Meromorphic decomposition of `f_k(s) - 1 / ((s - k)(k - 1)!)` for `k ≥ 2` and
`Re(s) > k`. -/
theorem goldbachDirichletSeries_meromorphic_decomp {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    goldbachDirichletSeries k s - 1 / ((s - k) * ((k - 1).factorial : ℂ)) =
      1 / (k.factorial : ℂ) +
        (∑' i : Complex.ZetaZeroIdx,
          zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1)) +
        (∑' i : Complex.ZetaZeroIdx,
          zetaZeroCoeff k (Complex.zetaZeroVal i) / (Complex.zetaZeroVal i + k - 1)) +
        s * ∫ x in Set.Ioi (1 : ℝ), (granvilleTail k x : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hcount : Countable Complex.ZetaZeroIdx := countable_zetaZeroIdx
  let F : Complex.ZetaZeroIdx → ℝ → ℂ := fun i x ↦
    (zetaZeroCoeff k (Complex.zetaZeroVal i) / (Complex.zetaZeroVal i + (k : ℂ) - 1)) *
      (x : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - s - 2)
  have hF_int : ∀ i : Complex.ZetaZeroIdx, IntegrableOn (F i) (Set.Ioi (1 : ℝ)) := fun i ↦ by
    have hre_lt : (Complex.zetaZeroVal i + (k : ℂ) - s - 2).re < -1 := by
      simp only [add_re, sub_re, natCast_re, Complex.re_ofNat]
      linarith [(Complex.zetaZeroVal_mem_criticalStrip i).2.1]
    exact (integrableOn_Ioi_cpow_of_lt hre_lt zero_lt_one).const_mul _
  have hF_norm_int : ∀ i : Complex.ZetaZeroIdx,
      ∫ x in Set.Ioi (1 : ℝ), ‖F i x‖ =
        ‖goldbachZeroTerm k 1 i‖ * (s.re - (Complex.zetaZeroVal i).re - (k : ℝ) + 1)⁻¹ := by
    intro i
    have hre_lt : (Complex.zetaZeroVal i).re + (k : ℝ) - s.re - 2 < -1 := by
      linarith [(Complex.zetaZeroVal_mem_criticalStrip i).2.1]
    have hnorm_coeff : ‖zetaZeroCoeff k (Complex.zetaZeroVal i) /
        (Complex.zetaZeroVal i + (k : ℂ) - 1)‖ = ‖goldbachZeroTerm k 1 i‖ := by
      have h := zetaZeroCoeff_term_eq_goldbachZeroTerm (by omega : 1 ≤ k) 1 i
      simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at h; rw [h]
    have hcongr : Set.EqOn (fun x : ℝ ↦ ‖F i x‖)
        (fun x : ℝ ↦ ‖goldbachZeroTerm k 1 i‖ *
          x ^ ((Complex.zetaZeroVal i).re + (k : ℝ) - s.re - 2)) (Set.Ioi (1 : ℝ)) := fun x hx ↦ by
      dsimp only [F]
      rw [norm_mul, hnorm_coeff, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
      simp only [add_re, sub_re, natCast_re, Complex.re_ofNat]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_rpow_of_lt hre_lt zero_lt_one, Real.one_rpow, neg_div, one_div, ← inv_neg]
    congr 2; ring
  have hF_sum : Summable fun i : Complex.ZetaZeroIdx ↦ ∫ x in Set.Ioi (1 : ℝ), ‖F i x‖ := by
    refine (((summable_goldbachZeroTerm hk one_pos).norm).mul_right
      (s.re - (k : ℝ))⁻¹).of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [hF_norm_int i]
    have hpos1 : 0 < s.re - (k : ℝ) := sub_pos.mpr hs
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ hpos1 (by linarith [(Complex.zetaZeroVal_mem_criticalStrip i).2.1]))
      (norm_nonneg _)
  have htsum_eq : Set.EqOn
      (fun x : ℝ ↦ ((goldbachZeroSum k x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ ↦ ∑' i : Complex.ZetaZeroIdx, F i x) (Set.Ioi (1 : ℝ)) := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only
    rw [← tsum_zetaZeroCoeff_term_eq_ofReal_goldbachZeroSum (by omega : 1 ≤ k) hx0,
      ← (summable_zetaZeroCoeff_term hk hx0).tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    dsimp only [F]
    rw [mul_div_right_comm, mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
    congr 2; ring
  have hint_zero : ∫ x in Set.Ioi (1 : ℝ),
      ((goldbachZeroSum k x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      ∑' i : Complex.ZetaZeroIdx, ∫ x in Set.Ioi (1 : ℝ), F i x := by
    rw [setIntegral_congr_fun measurableSet_Ioi htsum_eq]
    exact (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have heach : ∀ i : Complex.ZetaZeroIdx, s * (∫ x in Set.Ioi (1 : ℝ), F i x) =
      zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1) +
        zetaZeroCoeff k (Complex.zetaZeroVal i) / (Complex.zetaZeroVal i + k - 1) := fun i ↦ by
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hre_lt : (Complex.zetaZeroVal i + (k : ℂ) - s - 2).re < -1 := by
      simp only [add_re, sub_re, natCast_re, Complex.re_ofNat]; linarith [hstrip.2.1]
    have h1_ne : Complex.zetaZeroVal i + (k : ℂ) - 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp only [add_re, sub_re, natCast_re, one_re, zero_re] at this
      linarith [hstrip.1]
    have h2_ne : s - Complex.zetaZeroVal i - (k : ℂ) + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp only [add_re, sub_re, natCast_re, one_re, zero_re] at this
      linarith [hstrip.2.1]
    dsimp only [F]
    rw [integral_const_mul, integral_Ioi_one_cpow_of_lt hre_lt,
      show Complex.zetaZeroVal i + (k : ℂ) - s - 2 + 1 =
        -(s - Complex.zetaZeroVal i - (k : ℂ) + 1) by ring, inv_neg, neg_neg]
    field_simp [h1_ne, h2_ne]; ring
  have hsum1 : Summable fun i : Complex.ZetaZeroIdx ↦
      zetaZeroCoeff k (Complex.zetaZeroVal i) / (Complex.zetaZeroVal i + k - 1) :=
    (summable_goldbachZeroTerm hk one_pos).congr fun i ↦ by
      have h := zetaZeroCoeff_term_eq_goldbachZeroTerm (by omega : 1 ≤ k) 1 i
      simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at h; exact h.symm
  have hsum_F : Summable fun i : Complex.ZetaZeroIdx ↦ s * ∫ x in Set.Ioi (1 : ℝ), F i x :=
    (hasSum_integral_of_summable_integral_norm hF_int hF_sum).summable.mul_left s
  have hsum2 : Summable fun i : Complex.ZetaZeroIdx ↦
      zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1) :=
    ((hsum_F.congr heach).sub hsum1).congr fun i ↦ by ring
  have hint_split : ∫ x in Set.Ioi (1 : ℝ),
      ((goldbachError k x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      (∫ x in Set.Ioi (1 : ℝ), ((goldbachZeroSum k x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) +
        ∫ x in Set.Ioi (1 : ℝ), (granvilleTail k x : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [← integral_add (integrableOn_goldbachZeroSum_mul_cpow hk hs)
      (integrableOn_granvilleTail_mul_cpow hk hs)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [goldbachError_def, granvilleTail_def]; push_cast; ring
  rw [goldbachDirichletSeries_sub_main_eq_mellin (by omega) hs, hint_split, mul_add, hint_zero,
    ← tsum_mul_left, tsum_congr heach, hsum2.tsum_add hsum1]
  ring

/-! ### 2. Analytic Continuation of the Mellin Remainder and Zero-Pole Series -/

private lemma differentiableOn_mellin_of_bound {g : ℝ → ℝ} {b : ℝ}
    (hg_meas : AEStronglyMeasurable (fun x : ℝ ↦ (g x : ℂ)) (volume.restrict (Set.Ioi 1)))
    {C : ℝ} (hC : 0 ≤ C) (hg_bd : ∀ {x : ℝ}, 1 ≤ x → |g x| ≤ C * x ^ b) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ s * ∫ x in Set.Ioi (1 : ℝ), (g x : ℂ) * (x : ℂ) ^ (-s - 1))
      {s : ℂ | b < s.re} := by
  intro s₀ (hs₀ : b < s₀.re)
  set r : ℝ := (s₀.re - b) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  set σ₁ : ℝ := b + r
  let F : ℂ → ℝ → ℂ := fun s x ↦ (g x : ℂ) * (x : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s x ↦ (g x : ℂ) * ((x : ℂ) ^ (-s - 1) * (-Complex.log (x : ℂ)))
  let bound : ℝ → ℝ := fun x ↦ (2 * C / r) * x ^ (-1 - r / 2)
  have hball_re : ∀ s ∈ Metric.ball s₀ r, σ₁ ≤ s.re := fun s hs ↦ by
    have h1 : |s₀.re - s.re| ≤ ‖s₀ - s‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (s₀ - s)
    have h2 : ‖s₀ - s‖ < r := by simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hs
    have := (abs_le.mp (h1.trans h2.le)).2; dsimp only [σ₁, r] at *; linarith
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (1 : ℝ))) := fun s ↦
    hg_meas.mul (Complex.continuous_ofReal.measurable.pow_const (-s - 1)).aestronglyMeasurable
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : b - s₀.re - 1 < -1) zero_lt_one
      ).const_mul C).mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [sub_re, neg_re, one_re]
    exact (mul_le_mul_of_nonneg_right (hg_bd hx.le) (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    hg_meas.mul ((Complex.continuous_ofReal.measurable.pow_const (-s₀ - 1)).mul
      (Complex.measurable_log.comp Complex.continuous_ofReal.measurable).neg).aestronglyMeasurable
  have hF'_le : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)),
      ∀ s ∈ Metric.ball s₀ r, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx1 : 1 < x := Set.mem_Ioi.mp hx; have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlog_norm : ‖-Complex.log (x : ℂ)‖ = Real.log x := by
      rw [norm_neg, ← Complex.ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hx1.le)]
    have hlog_le : Real.log x ≤ (2 / r) * x ^ (r / 2) := by
      convert Real.log_le_rpow_div hx0.le (by positivity : 0 < r / 2) using 1
      field_simp [hr_pos.ne']
    have hs_re : σ₁ ≤ s.re := hball_re s hs
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, hlog_norm]
    simp only [sub_re, neg_re, one_re]
    calc |g x| * (x ^ (-s.re - 1) * Real.log x)
        ≤ (C * x ^ b) * (x ^ (-σ₁ - 1) * ((2 / r) * x ^ (r / 2))) := by
          refine mul_le_mul (hg_bd hx1.le) (mul_le_mul
            (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) hlog_le
            (Real.log_nonneg hx1.le) (Real.rpow_nonneg hx0.le _))
            (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.log_nonneg hx1.le))
            (mul_nonneg hC (Real.rpow_nonneg hx0.le _))
      _ = (2 * C / r) * x ^ (-1 - r / 2) := by
          rw [show (C * x ^ b) * (x ^ (-σ₁ - 1) * ((2 / r) * x ^ (r / 2))) =
            (2 * C / r) * (x ^ b * x ^ (-σ₁ - 1) * x ^ (r / 2)) by ring,
            ← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 2; dsimp only [σ₁]; ring
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 * C / r)
  have hF_deriv : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)),
      ∀ s ∈ Metric.ball s₀ r, HasDerivAt (fun z ↦ F z x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hcp := HasDerivAt.const_cpow ((hasDerivAt_id s).neg.sub_const 1) (c := (x : ℂ))
      (Or.inl (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (Set.mem_Ioi.mp hx)).ne'))
    simp only [Pi.neg_apply, id_eq] at hcp
    exact (hcp.const_mul (g x : ℂ)).congr_deriv (by dsimp only [F']; ring)
  exact ((hasDerivAt_id s₀).mul (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hr_pos) (Eventually.of_forall hF_meas)
    hF_int hF'_meas hF'_le hbound_int hF_deriv).2).differentiableAt.differentiableWithinAt

/-- Analyticity of the Granville Mellin tail `s * ∫_1^∞ R_k(x) x^{-s - 1} dx` on
`Re(s) > k - 2 + (4B + 2) / 3 + η`. -/
theorem analyticOnNhd_mellin_granvilleTail {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ s * ∫ x in Set.Ioi (1 : ℝ), (granvilleTail k x : ℂ) * (x : ℂ) ^ (-s - 1))
      {s : ℂ | (k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + η < s.re} := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_goldbachAverage_sub_granville_le hk hη
  have hm1 : Measurable fun x : ℝ ↦
      (goldbachAverage k x : ℂ) - ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp (goldbachAverage_mono k).measurable).sub
      (by fun_prop : Continuous fun x : ℝ ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ)).measurable
  have hm2 : AEStronglyMeasurable (fun x : ℝ ↦ ((goldbachZeroSum k x : ℝ) : ℂ))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_goldbachZeroSum hk).mono (Set.Ioi_subset_Ioi zero_le_one))
      ).aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (granvilleTail k x : ℂ))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (hm1.aestronglyMeasurable.sub hm2).congr <| Eventually.of_forall fun x ↦ by
      simp only [Pi.sub_apply, granvilleTail_def]; push_cast; ring
  exact (differentiableOn_mellin_of_bound hmeas hC.le fun {x} hx ↦ by
    simpa only [granvilleTail_def] using hbd hx).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)

private lemma norm_zetaZeroCoeff_le {k : ℕ} (hk : 2 ≤ k) {i : Complex.ZetaZeroIdx}
    (hgt : 2 < ‖Complex.zetaZeroVal i‖) :
    ‖zetaZeroCoeff k (Complex.zetaZeroVal i)‖ ≤ (k : ℝ) / ‖Complex.zetaZeroVal i‖ := by
  set ρ : ℂ := Complex.zetaZeroVal i
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have him : 1 < |ρ.im| := by
    have h1 : |ρ.re| ≤ 1 := by rw [abs_of_pos hstrip.1]; exact hstrip.2.1.le
    linarith [Complex.norm_le_abs_re_add_abs_im ρ]
  have h0_mem : 0 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
  have hprod_ge : ‖ρ‖ ≤ ‖∏ j ∈ Finset.range (k - 1), (ρ + (j : ℂ))‖ := by
    rw [norm_prod, ← Finset.mul_prod_erase (Finset.range (k - 1)) _ h0_mem, Nat.cast_zero, add_zero]
    refine le_mul_of_one_le_right (norm_nonneg ρ) ?_
    refine Finset.prod_induction _ (fun x ↦ 1 ≤ x) (fun _ _ ha hb ↦ by nlinarith) le_rfl
      fun j _ ↦ ?_
    have him_eq : (ρ + (j : ℂ)).im = ρ.im := by simp
    exact him.le.trans ((by rw [him_eq] : |ρ.im| = |(ρ + (j : ℂ)).im|).le.trans
      (Complex.abs_im_le_norm _))
  rw [zetaZeroCoeff_def, norm_div, norm_neg, Complex.norm_natCast]
  exact div_le_div₀ (Nat.cast_nonneg k) le_rfl (by linarith) hprod_ge

private lemma zetaZeroCoeff_ne_zero {k : ℕ} (hk : 2 ≤ k) (i : Complex.ZetaZeroIdx) :
    zetaZeroCoeff k (Complex.zetaZeroVal i) ≠ 0 := by
  rw [zetaZeroCoeff_def]
  refine div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
    (Finset.prod_ne_zero_iff.mpr fun j _ h ↦ ?_)
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre
  linarith [(Complex.zetaZeroVal_mem_criticalStrip i).1, Nat.cast_nonneg (α := ℝ) j]

private lemma summable_zeroPole_majorant {k : ℕ} (hk : 2 ≤ k) (S : Set Complex.ZetaZeroIdx)
    (U : Set ℂ) {M δ : ℝ} (hM2 : 2 ≤ M) (hδ : 0 < δ)
    (hU_bd : ∀ w ∈ U, ‖w‖ ≤ M / 2 - ((k : ℝ) + 1))
    (hsep : ∀ (i : S) (w : ℂ), w ∈ U → δ ≤ ‖w - Complex.zetaZeroVal i.1 - (k : ℂ) + 1‖) :
    let F : Finset Complex.ZetaZeroIdx := (Complex.finite_zetaZeroIdx_norm_le M).toFinset
    let u : S → ℝ := fun i ↦ if i.1 ∈ F then ‖zetaZeroCoeff k (Complex.zetaZeroVal i.1)‖ / δ
      else 2 * (k : ℝ) * (‖Complex.zetaZeroVal i.1‖ ^ 2)⁻¹
    Summable u ∧ ∀ (i : S) (w : ℂ), w ∈ U →
      ‖zetaZeroCoeff k (Complex.zetaZeroVal i.1) /
        (w - Complex.zetaZeroVal i.1 - k + 1)‖ ≤ u i := by
  intro F u
  have hF_sub : {i : S | i.1 ∈ F}.Finite := F.finite_toSet.preimage Subtype.coe_injective.injOn
  have h1 : Summable fun i : S ↦
      if i.1 ∈ F then ‖zetaZeroCoeff k (Complex.zetaZeroVal i.1)‖ / δ else 0 :=
    summable_of_ne_finset_zero (s := hF_sub.toFinset) fun i hi ↦ by
      have hnot : ¬ i.1 ∈ F := fun h ↦ hi (hF_sub.mem_toFinset.mpr h); simp [hnot]
  have h2 : Summable fun i : S ↦
      if i.1 ∈ F then 0 else 2 * (k : ℝ) * (‖Complex.zetaZeroVal i.1‖ ^ 2)⁻¹ :=
    ((Complex.summable_zetaZeroVal_inv_norm_sq.subtype (· ∈ S)).mul_left
      (2 * (k : ℝ))).of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      fun i ↦ by dsimp only [Function.comp_apply]; split_ifs <;> [positivity; exact le_rfl]
  refine ⟨(h1.add h2).congr fun i ↦ by dsimp only [u]; split_ifs <;> ring, fun i w hw ↦ ?_⟩
  dsimp only [u]
  by_cases hiF : i.1 ∈ F
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hiF).elim), norm_div]
    exact div_le_div₀ (norm_nonneg _) le_rfl hδ (hsep i w hw)
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hiF h).elim), norm_div]
    have hgtM : M < ‖Complex.zetaZeroVal i.1‖ := not_le.mp (by
      simpa only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hiF)
    have hnum := norm_zetaZeroCoeff_le hk (hM2.trans_lt hgtM)
    have hw_bd := hU_bd w hw
    have hw_shift : ‖w - (k : ℂ) + 1‖ ≤ M / 2 :=
      ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by
        rw [Complex.norm_natCast, norm_one]; linarith)
    have hden : ‖Complex.zetaZeroVal i.1‖ / 2 ≤ ‖w - Complex.zetaZeroVal i.1 - (k : ℂ) + 1‖ := by
      rw [show w - Complex.zetaZeroVal i.1 - (k : ℂ) + 1 =
        (w - (k : ℂ) + 1) - Complex.zetaZeroVal i.1 by ring, norm_sub_rev]
      linarith [norm_sub_norm_le (Complex.zetaZeroVal i.1) (w - (k : ℂ) + 1)]
    have hρ_pos : 0 < ‖Complex.zetaZeroVal i.1‖ := by linarith
    calc ‖zetaZeroCoeff k (Complex.zetaZeroVal i.1)‖ /
          ‖w - Complex.zetaZeroVal i.1 - (k : ℂ) + 1‖
        ≤ ((k : ℝ) / ‖Complex.zetaZeroVal i.1‖) / (‖Complex.zetaZeroVal i.1‖ / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * (k : ℝ) * (‖Complex.zetaZeroVal i.1‖ ^ 2)⁻¹ := by field_simp [hρ_pos.ne']

private lemma exists_dist_ge_zeroPole (k : ℕ) (S : Set Complex.ZetaZeroIdx) (s₀ : ℂ)
    (hs₀ : ∀ i : S, Complex.zetaZeroVal i.1 + (k : ℂ) - 1 ≠ s₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i : S, r ≤ ‖s₀ - Complex.zetaZeroVal i.1 - (k : ℂ) + 1‖ := by
  classical
  let F₀ : Finset Complex.ZetaZeroIdx :=
    ((Complex.finite_zetaZeroIdx_norm_le (‖s₀‖ + (k : ℝ) + 2)).toFinset).filter (· ∈ S)
  have hlarge : ∀ i : S, i.1 ∉ F₀ → 1 ≤ ‖s₀ - Complex.zetaZeroVal i.1 - (k : ℂ) + 1‖ := by
    intro i hiF
    have hi0 : i.1 ∉ (Complex.finite_zetaZeroIdx_norm_le (‖s₀‖ + (k : ℝ) + 2)).toFinset :=
      fun h ↦ hiF (Finset.mem_filter.mpr ⟨h, i.2⟩)
    have hgt : ‖s₀‖ + (k : ℝ) + 2 < ‖Complex.zetaZeroVal i.1‖ := not_le.mp (by
      simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi0)
    have hshift : ‖s₀ - (k : ℂ) + 1‖ ≤ ‖s₀‖ + (k : ℝ) + 1 :=
      ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_eq
        (by rw [Complex.norm_natCast, norm_one])
    rw [show s₀ - Complex.zetaZeroVal i.1 - (k : ℂ) + 1 =
      (s₀ - (k : ℂ) + 1) - Complex.zetaZeroVal i.1 by ring, norm_sub_rev]
    linarith [norm_sub_norm_le (Complex.zetaZeroVal i.1) (s₀ - (k : ℂ) + 1)]
  rcases F₀.eq_empty_or_nonempty with hF_emp | hF_ne
  · exact ⟨1, one_pos, le_rfl, fun i ↦ hlarge i (by simp [hF_emp])⟩
  · let D : Finset ℝ := F₀.image fun i ↦ ‖s₀ - Complex.zetaZeroVal i - (k : ℂ) + 1‖
    have hD_ne : D.Nonempty := hF_ne.image _
    have hm_pos : 0 < D.min' hD_ne := by
      obtain ⟨i, hi, him⟩ := Finset.mem_image.mp (Finset.min'_mem D hD_ne)
      rw [← him, norm_pos_iff]
      intro h; exact hs₀ ⟨i, (Finset.mem_filter.mp hi).2⟩ (by linear_combination -h)
    refine ⟨min 1 (D.min' hD_ne), lt_min one_pos hm_pos, min_le_left _ _, fun i ↦ ?_⟩
    by_cases hiF : i.1 ∈ F₀
    · exact (min_le_right _ _).trans (Finset.min'_le D _ (Finset.mem_image_of_mem _ hiF))
    · exact (min_le_left _ _).trans (hlarge i hiF)

private lemma analyticOnNhd_tsum_zeroPole_ball {k : ℕ} (hk : 2 ≤ k) (S : Set Complex.ZetaZeroIdx)
    {s₀ : ℂ} {r δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ (i : S) (w : ℂ), w ∈ Metric.ball s₀ r →
      δ ≤ ‖w - Complex.zetaZeroVal i.1 - (k : ℂ) + 1‖) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∑' i : S,
        zetaZeroCoeff k (Complex.zetaZeroVal i.1) / (s - Complex.zetaZeroVal i.1 - (k : ℂ) + 1))
      (Metric.ball s₀ r) := by
  let M : ℝ := max 2 (2 * (‖s₀‖ + r + (k : ℝ) + 1))
  have hU_bd : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ M / 2 - ((k : ℝ) + 1) := fun w hw ↦ by
    have hws : ‖w - s₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hwn : ‖w‖ ≤ ‖s₀‖ + r := by linarith [norm_sub_norm_le w s₀]
    linarith [le_max_right (2 : ℝ) (2 * (‖s₀‖ + r + (k : ℝ) + 1))]
  obtain ⟨hu_sum, hu_bd⟩ :=
    summable_zeroPole_majorant hk S (Metric.ball s₀ r) (le_max_left _ _) hδ hU_bd hsep
  have hterm_diff : ∀ i : S, DifferentiableOn ℂ
      (fun w : ℂ ↦ zetaZeroCoeff k (Complex.zetaZeroVal i.1) /
        (w - Complex.zetaZeroVal i.1 - (k : ℂ) + 1))
      (Metric.ball s₀ r) := fun i w hw ↦ by
    have hden : DifferentiableAt ℂ (fun z : ℂ ↦ z - Complex.zetaZeroVal i.1 - (k : ℂ) + 1) w :=
      ((differentiableAt_id.sub_const _).sub_const _).add_const _
    exact ((differentiableAt_const _).div hden
      (norm_pos_iff.mp (hδ.trans_le (hsep i w hw)))).differentiableWithinAt
  exact (Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff
    Metric.isOpen_ball hu_bd).analyticOnNhd Metric.isOpen_ball

/-- Summability of `∑_ρ r_k(ρ) / (s - ρ - k + 1)` away from the poles `ρ + k - 1` for
`k ≥ 2`. -/
theorem summable_zeroPoleSeries {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : s ∉ Set.range fun i : Complex.ZetaZeroIdx ↦ Complex.zetaZeroVal i + (k : ℂ) - 1) :
    Summable fun i : Complex.ZetaZeroIdx ↦
      zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1) := by
  obtain ⟨δ, hδ, _, hsep⟩ := exists_dist_ge_zeroPole k Set.univ s fun i h ↦ hs ⟨i.1, h⟩
  let M : ℝ := max 2 (2 * (‖s‖ + (k : ℝ) + 1))
  obtain ⟨hu_sum, hu_bd⟩ := summable_zeroPole_majorant hk Set.univ {s} (M := M) (le_max_left _ _)
    hδ (fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw]
      linarith [le_max_right (2 : ℝ) (2 * (‖s‖ + (k : ℝ) + 1))])
    fun i w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; exact hsep i
  exact (Equiv.Set.univ Complex.ZetaZeroIdx).summable_iff.mp
    (hu_sum.of_norm_bounded fun i ↦ hu_bd i s rfl)

/-- Analyticity of `∑_ρ r_k(ρ) / (s - ρ - k + 1)` on the complement of its poles `{ρ + k - 1}`
for `k ≥ 2`. -/
theorem analyticOnNhd_zeroPoleSeries {k : ℕ} (hk : 2 ≤ k) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∑' i : Complex.ZetaZeroIdx,
        zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1))
      (Set.range fun i : Complex.ZetaZeroIdx ↦ Complex.zetaZeroVal i + (k : ℂ) - 1)ᶜ := by
  intro s₀ hs₀
  obtain ⟨r, hr, _, hsep⟩ := exists_dist_ge_zeroPole k Set.univ s₀ fun i h ↦ hs₀ ⟨i.1, h⟩
  have han := analyticOnNhd_tsum_zeroPole_ball hk Set.univ (s₀ := s₀) (r := r / 2) (δ := r / 2)
    (half_pos hr) fun i w hw ↦ by
      have hws : ‖s₀ - w‖ < r / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw
      rw [show w - Complex.zetaZeroVal i.1 - (k : ℂ) + 1 =
        (s₀ - Complex.zetaZeroVal i.1 - (k : ℂ) + 1) - (s₀ - w) by ring]
      linarith [norm_sub_norm_le (s₀ - Complex.zetaZeroVal i.1 - (k : ℂ) + 1) (s₀ - w), hsep i]
  have heq : (fun s : ℂ ↦ ∑' i : (Set.univ : Set Complex.ZetaZeroIdx),
      zetaZeroCoeff k (Complex.zetaZeroVal i.1) / (s - Complex.zetaZeroVal i.1 - (k : ℂ) + 1)) =
      fun s : ℂ ↦ ∑' i : Complex.ZetaZeroIdx,
        zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1) := by
    ext z
    exact (Equiv.Set.univ Complex.ZetaZeroIdx).tsum_eq fun i ↦
      zetaZeroCoeff k (Complex.zetaZeroVal i) / (z - Complex.zetaZeroVal i - (k : ℂ) + 1)
  rw [heq] at han
  exact han s₀ (Metric.mem_ball_self (half_pos hr))

/-- Analyticity of `∑_ρ r_k(ρ) / (s - ρ - k + 1)` on the right half-plane `Re(s) > k - 1 + B`. -/
theorem analyticOnNhd_zeroPoleSeries_halfPlane {k : ℕ} (hk : 2 ≤ k) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∑' i : Complex.ZetaZeroIdx,
        zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1))
      {s : ℂ | (k : ℝ) - 1 + zetaZeroSup < s.re} := by
  refine (analyticOnNhd_zeroPoleSeries hk).mono fun s hs ⟨i, hi⟩ ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hs
  have hre : (Complex.zetaZeroVal i + (k : ℂ) - 1).re =
      (Complex.zetaZeroVal i).re + (k : ℝ) - 1 := by simp
  rw [← hi, hre] at hs
  linarith [re_zetaZeroVal_le_zetaZeroSup i]

/-- Local pole-splitting decomposition of `∑_ρ r_k(ρ) / (s - ρ - k + 1)` around
`w₀ = ρ_{i₀} + k - 1` on a punctured ball `Metric.ball w₀ (r / 2) \ {w₀}`. -/
theorem exists_ball_split_zeroPoleSeries {k : ℕ} (hk : 2 ≤ k) (i₀ : Complex.ZetaZeroIdx) :
    ∃ (J : Finset Complex.ZetaZeroIdx) (_ : i₀ ∈ J) (r : ℝ) (_ : 0 < r) (g : ℂ → ℂ),
      AnalyticOnNhd ℂ g (Metric.ball (Complex.zetaZeroVal i₀ + (k : ℂ) - 1) (r / 2)) ∧
      (∀ s ∈ Metric.ball (Complex.zetaZeroVal i₀ + (k : ℂ) - 1) (r / 2) \
          {Complex.zetaZeroVal i₀ + (k : ℂ) - 1},
        s ∉ Set.range (fun i : Complex.ZetaZeroIdx ↦ Complex.zetaZeroVal i + (k : ℂ) - 1) ∧
        (∑' i : Complex.ZetaZeroIdx,
          zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1)) =
          ((J.card : ℂ) * zetaZeroCoeff k (Complex.zetaZeroVal i₀)) /
            (s - (Complex.zetaZeroVal i₀ + (k : ℂ) - 1)) + g s) := by
  classical
  set w₀ : ℂ := Complex.zetaZeroVal i₀ + (k : ℂ) - 1
  let J : Finset Complex.ZetaZeroIdx :=
    (Complex.finite_zetaZeroIdx_norm_le ‖Complex.zetaZeroVal i₀‖).toFinset.filter
      (fun i ↦ Complex.zetaZeroVal i = Complex.zetaZeroVal i₀)
  have hi₀J : i₀ ∈ J := Finset.mem_filter.mpr
    ⟨(Complex.finite_zetaZeroIdx_norm_le _).mem_toFinset.mpr
      (show ‖Complex.zetaZeroVal i₀‖ ≤ ‖Complex.zetaZeroVal i₀‖ from le_rfl), rfl⟩
  have hJ_iff : ∀ i : Complex.ZetaZeroIdx, i ∈ J ↔ Complex.zetaZeroVal i = Complex.zetaZeroVal i₀ :=
    fun i ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr
      ⟨(Complex.finite_zetaZeroIdx_norm_le _).mem_toFinset.mpr
        (by rw [Set.mem_ofPred_eq, h]), h⟩⟩
  let S : Set Complex.ZetaZeroIdx := (J : Set Complex.ZetaZeroIdx)ᶜ
  obtain ⟨r, hr, _, hsep⟩ := exists_dist_ge_zeroPole k S w₀ fun i h ↦
    i.2 ((hJ_iff i.1).mpr (by dsimp only [w₀] at h; linear_combination h))
  let g : ℂ → ℂ := fun s ↦ ∑' i : S,
    zetaZeroCoeff k (Complex.zetaZeroVal i.1) / (s - Complex.zetaZeroVal i.1 - (k : ℂ) + 1)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball w₀ (r / 2)) :=
    analyticOnNhd_tsum_zeroPole_ball hk S (half_pos hr) fun i w hw ↦ by
      have hws : ‖w₀ - w‖ < r / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw
      rw [show w - Complex.zetaZeroVal i.1 - (k : ℂ) + 1 =
        (w₀ - Complex.zetaZeroVal i.1 - (k : ℂ) + 1) - (w₀ - w) by ring]
      linarith [norm_sub_norm_le (w₀ - Complex.zetaZeroVal i.1 - (k : ℂ) + 1) (w₀ - w), hsep i]
  refine ⟨J, hi₀J, r, hr, g, hg_an, fun s hs ↦ ?_⟩
  have hs_not :
      s ∉ Set.range fun i : Complex.ZetaZeroIdx ↦ Complex.zetaZeroVal i + (k : ℂ) - 1 := by
    rintro ⟨i, hi⟩
    by_cases hiJ : i ∈ J
    · apply hs.2; rw [Set.mem_singleton_iff, ← hi]; dsimp only [w₀]; rw [(hJ_iff i).mp hiJ]
    · have hws : ‖w₀ - s‖ < r / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hs.1
      have hpos : r / 2 ≤ ‖s - Complex.zetaZeroVal i - (k : ℂ) + 1‖ := by
        rw [show s - Complex.zetaZeroVal i - (k : ℂ) + 1 =
          (w₀ - Complex.zetaZeroVal i - (k : ℂ) + 1) - (w₀ - s) by ring]
        linarith [norm_sub_norm_le (w₀ - Complex.zetaZeroVal i - (k : ℂ) + 1) (w₀ - s),
          hsep ⟨i, hiJ⟩]
      rw [show s - Complex.zetaZeroVal i - (k : ℂ) + 1 = 0 by linear_combination -hi,
        norm_zero] at hpos
      linarith
  refine ⟨hs_not, ?_⟩
  have hsum := (summable_zeroPoleSeries hk hs_not).sum_add_tsum_compl (s := J)
  rw [← hsum]
  congr 1
  have hcongr :
      ∑ i ∈ J, zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1) =
        ∑ _i ∈ J, zetaZeroCoeff k (Complex.zetaZeroVal i₀) / (s - w₀) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(hJ_iff i).mp hi]; congr 1; dsimp only [w₀]; ring
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_assoc']

/-! ### 3. Infimum Abscissa of Analyticity (Step 3, `\eqref{infB}`) -/

private lemma isPathConnected_halfPlane_sdiff_countable (a : ℝ) {Z : Set ℂ} (hZ : Z.Countable) :
    IsPathConnected ({s : ℂ | a < s.re} \ Z) := by
  let U : Set ℂ := {s : ℂ | a < s.re} \ Z
  obtain ⟨y₀, hy₀⟩ := (hZ.image Complex.im).dense_compl ℝ |>.nonempty
  let base : ℂ := ((a + 1 : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  have hbase_mem : base ∈ U := ⟨by simp [base], fun hmem ↦ hy₀ ⟨base, hmem, by simp [base]⟩⟩
  refine ⟨base, hbase_mem, fun {z} hz ↦ ?_⟩
  set M : ℝ := max base.re z.re + 1
  have hM_base : base.re < M := by dsimp only [M]; linarith [le_max_left base.re z.re]
  have hM_z : z.re < M := by dsimp only [M]; linarith [le_max_right base.re z.re]
  have hMa : a < M := by have : a < base.re := hbase_mem.1; linarith
  let esc : ℂ → ℂ → ℝ := fun u p ↦
    let t := (p.re - u.re) / (M - u.re); (p.im - (1 - t) * u.im) / t
  have hseg_hit : ∀ u ∈ U, u.re < M → ∀ y : ℝ, ∀ p ∈ Z,
      p ∈ segment ℝ u ((M : ℂ) + (y : ℂ) * Complex.I) → y = esc u p := by
    intro u hu huM y p hpZ hpseg
    rw [segment_eq_image] at hpseg
    obtain ⟨t, _, hpt⟩ := hpseg
    have ht0 : t ≠ 0 := by
      rintro rfl; simp only [sub_zero, one_smul, zero_smul, add_zero] at hpt
      exact hu.2 (hpt ▸ hpZ)
    have hre : (1 - t) * u.re + t * M = p.re := by
      simpa [Complex.real_smul] using congrArg Complex.re hpt
    have him : (1 - t) * u.im + t * y = p.im := by
      simpa [Complex.real_smul] using congrArg Complex.im hpt
    have ht_eq : t = (p.re - u.re) / (M - u.re) := by
      have hMne : M - u.re ≠ 0 := by linarith
      field_simp [hMne]; linarith
    dsimp only [esc]; rw [← ht_eq]; field_simp [ht0]; linarith
  have hbad : ((Complex.im '' Z) ∪ (esc base '' Z) ∪ (esc z '' Z)).Countable :=
    ((hZ.image Complex.im).union (hZ.image (esc base))).union (hZ.image (esc z))
  obtain ⟨y, hy⟩ := hbad.dense_compl ℝ |>.nonempty
  let w : ℂ := (M : ℂ) + (y : ℂ) * Complex.I
  have hwU : w ∈ U := ⟨by simp [w, hMa], fun h ↦ hy (Or.inl (Or.inl ⟨w, h, by simp [w]⟩))⟩
  have hjoin : ∀ u ∈ U, u.re < M → y ∉ esc u '' Z → JoinedIn U u w := fun u hu huM hyu ↦
    JoinedIn.of_segment_subset fun p hp ↦
      ⟨(convex_halfSpace_re_gt a).segment_subset hu.1 hwU.1 hp,
        fun hpZ ↦ hyu ⟨p, hpZ, (hseg_hit u hu huM y p hpZ hp).symm⟩⟩
  exact (hjoin base hbase_mem hM_base fun h ↦ hy (Or.inl (Or.inr h))).trans
    (hjoin z hz hM_z fun h ↦ hy (Or.inr h)).symm

/-- Set of half-plane abscissae `σ₀ ≥ k - 1/2` to which `f_k(s) - 1 / ((s - k) (k - 1)!)` extends
analytically. -/
def analSet (k : ℕ) : Set ℝ :=
  {σ₀ : ℝ | (k : ℝ) - 1 / 2 ≤ σ₀ ∧ ∃ F : ℂ → ℂ,
    AnalyticOnNhd ℂ F {s : ℂ | σ₀ < s.re} ∧
    Set.EqOn (fun s ↦ goldbachDirichletSeries k s - 1 / ((s - k) * ((k - 1).factorial : ℂ)))
      F {s : ℂ | (k : ℝ) < s.re}}

/-- Definitional characterization of `analSet`. -/
theorem analSet_def (k : ℕ) :
    analSet k =
      {σ₀ : ℝ | (k : ℝ) - 1 / 2 ≤ σ₀ ∧ ∃ F : ℂ → ℂ,
        AnalyticOnNhd ℂ F {s : ℂ | σ₀ < s.re} ∧
        Set.EqOn (fun s ↦ goldbachDirichletSeries k s - 1 / ((s - k) * ((k - 1).factorial : ℂ)))
          F {s : ℂ | (k : ℝ) < s.re}} := rfl

/-- Assuming `B = zetaZeroSup < 1`, for every `k ≥ 2`, `k - 1 + B = sInf (analSet k)`. -/
theorem abscissa_analytic_eq_of_zetaZeroSup_lt_one {k : ℕ} (hk : 2 ≤ k)
    (hBlt1 : zetaZeroSup < 1) :
    (k : ℝ) - 1 + zetaZeroSup = sInf (analSet k) := by
  set η₀ : ℝ := (1 - zetaZeroSup) / 6
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; linarith
  let F₀ : ℂ → ℂ := fun s ↦
    1 / (k.factorial : ℂ) +
      (∑' i : Complex.ZetaZeroIdx,
        zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1)) +
      (∑' i : Complex.ZetaZeroIdx,
        zetaZeroCoeff k (Complex.zetaZeroVal i) / (Complex.zetaZeroVal i + k - 1)) +
      s * ∫ x in Set.Ioi (1 : ℝ), (granvilleTail k x : ℂ) * (x : ℂ) ^ (-s - 1)
  have hF₀_an : AnalyticOnNhd ℂ F₀ {s : ℂ | (k : ℝ) - 1 + zetaZeroSup < s.re} :=
    (((analyticOnNhd_const.add (analyticOnNhd_zeroPoleSeries_halfPlane hk)).add
      analyticOnNhd_const).add
        ((analyticOnNhd_mellin_granvilleTail hk hη₀).mono fun s hs ↦ by
          dsimp only [Set.mem_ofPred_eq, η₀] at hs ⊢; linarith))
  have hF₀_eq : Set.EqOn
      (fun s ↦ goldbachDirichletSeries k s - 1 / ((s - k) * ((k - 1).factorial : ℂ)))
      F₀ {s : ℂ | (k : ℝ) < s.re} := fun _ hs ↦ goldbachDirichletSeries_meromorphic_decomp hk hs
  have hmem₀ : (k : ℝ) - 1 + zetaZeroSup ∈ analSet k := by
    rw [analSet_def]; exact ⟨by linarith [half_le_zetaZeroSup], F₀, hF₀_an, hF₀_eq⟩
  have hbdd : BddBelow (analSet k) := ⟨(k : ℝ) - 1 / 2, fun _ h ↦ by
    rw [analSet_def] at h; exact h.1⟩
  refine le_antisymm ?_ (csInf_le hbdd hmem₀)
  refine le_csInf ⟨(k : ℝ) - 1 + zetaZeroSup, hmem₀⟩ fun σ₀ hσ₀ ↦ ?_
  rw [analSet_def] at hσ₀
  rcases hσ₀ with ⟨hσ₀_ge, F, hF_an, hF_eq⟩
  rcases eq_or_lt_of_le half_le_zetaZeroSup with hBeq | hBgt
  · linarith
  · by_contra hlt
    push Not at hlt
    set a : ℝ := max σ₀ (max ((k : ℝ) - 1 / 2) ((k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3))
    have ha_lt : a < (k : ℝ) - 1 + zetaZeroSup := max_lt hlt (max_lt (by linarith) (by linarith))
    set ε : ℝ := ((k : ℝ) - 1 + zetaZeroSup - a) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨i₀_base⟩ := nonempty_zetaZeroIdx
    obtain ⟨_, ⟨i₀, rfl⟩, hi₀⟩ := exists_lt_of_lt_csSup
      (⟨(Complex.zetaZeroVal i₀_base).re, i₀_base, rfl⟩ :
        {σ : ℝ | ∃ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).re = σ}.Nonempty)
      (by linarith : zetaZeroSup - ε < zetaZeroSup)
    set w₀ : ℂ := Complex.zetaZeroVal i₀ + (k : ℂ) - 1
    set a' : ℝ := max σ₀ ((k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + ε)
    have ha'_lt : a' < w₀.re := by
      have hw_re : w₀.re = (Complex.zetaZeroVal i₀).re + (k : ℝ) - 1 := by simp [w₀]
      have ha1 : σ₀ ≤ a := le_max_left _ _
      have ha2 : (k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 ≤ a :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [hw_re]
      refine max_lt (by dsimp only [ε] at *; linarith) (by dsimp only [ε] at *; linarith)
    let P : Set ℂ := Set.range fun i : Complex.ZetaZeroIdx ↦ Complex.zetaZeroVal i + (k : ℂ) - 1
    have hP_count : P.Countable := by
      have : Countable Complex.ZetaZeroIdx := countable_zetaZeroIdx
      exact Set.countable_range _
    let U : Set ℂ := {s : ℂ | a' < s.re} \ P
    have hF_anU : AnalyticOnNhd ℂ F U := hF_an.mono fun s hs ↦ by
      dsimp only [U, Set.mem_sdiff, Set.mem_ofPred_eq] at hs ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hs.1
    have hZP_U : AnalyticOnNhd ℂ
        (fun s : ℂ ↦ ∑' i : Complex.ZetaZeroIdx,
          zetaZeroCoeff k (Complex.zetaZeroVal i) / (s - Complex.zetaZeroVal i - k + 1)) U :=
      (analyticOnNhd_zeroPoleSeries hk).mono fun (_ : ℂ) hs ↦ hs.2
    have hF₀_anU : AnalyticOnNhd ℂ F₀ U :=
      (((analyticOnNhd_const.add hZP_U).add analyticOnNhd_const).add
        ((analyticOnNhd_mellin_granvilleTail hk hε).mono fun s hs ↦ by
          dsimp only [U, Set.mem_sdiff, Set.mem_ofPred_eq] at hs ⊢
          exact lt_of_le_of_lt (le_max_right _ _) hs.1))
    set s₁ : ℂ := ((max a' (k : ℝ) + 1 : ℝ) : ℂ)
    have hs₁_re_k : (k : ℝ) < s₁.re := by simp [s₁]; linarith [le_max_right a' (k : ℝ)]
    have hs₁U : s₁ ∈ U := by
      refine ⟨by simp [s₁]; linarith [le_max_left a' (k : ℝ)], ?_⟩
      rintro ⟨i, hi⟩
      have hre := congrArg Complex.re hi
      simp only [add_re, sub_re, natCast_re, one_re] at hre
      linarith [(Complex.zetaZeroVal_mem_criticalStrip i).2.1]
    have hEqU : Set.EqOn F F₀ U := hF_anU.eqOn_of_preconnected_of_eventuallyEq hF₀_anU
      (IsPathConnected.isConnected (isPathConnected_halfPlane_sdiff_countable a' hP_count)
        ).isPreconnected hs₁U (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₁_re_k]
          with s hs
        exact (hF_eq hs).symm.trans (goldbachDirichletSeries_meromorphic_decomp hk hs))
    obtain ⟨J, hi₀J, r, hr, g, hg_an, hball⟩ := exists_ball_split_zeroPoleSeries hk i₀
    set δ : ℝ := min (r / 2) ((w₀.re - a') / 2)
    have hδ : 0 < δ := lt_min (half_pos hr) (half_pos (sub_pos.mpr ha'_lt))
    let c₀ : ℂ := 1 / (k.factorial : ℂ) + ∑' i : Complex.ZetaZeroIdx,
      zetaZeroCoeff k (Complex.zetaZeroVal i) / (Complex.zetaZeroVal i + k - 1)
    let M : ℂ → ℂ := fun s ↦
      s * ∫ x in Set.Ioi (1 : ℝ), (granvilleTail k x : ℂ) * (x : ℂ) ^ (-s - 1)
    have hM_an : AnalyticAt ℂ M w₀ :=
      analyticOnNhd_mellin_granvilleTail hk hε w₀ (lt_of_le_of_lt (le_max_right σ₀ _) ha'_lt)
    have hF_an_w₀ : AnalyticAt ℂ F w₀ :=
      hF_an w₀ (lt_of_le_of_lt (le_max_left _ ((k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + ε)) ha'_lt)
    have hlim_eq : (fun s : ℂ ↦ (s - w₀) * F s) =ᶠ[𝓝[≠] w₀]
        fun s : ℂ ↦ (s - w₀) * (c₀ + g s + M s) +
          ((J.card : ℂ) * zetaZeroCoeff k (Complex.zetaZeroVal i₀)) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w₀ hδ), self_mem_nhdsWithin]
        with s hs_ball hs_ne
      obtain ⟨hs_notP, hsplit⟩ := hball s ⟨Metric.ball_subset_ball (min_le_left _ _) hs_ball, hs_ne⟩
      have hs_a' : a' < s.re := by
        have hws : ‖w₀ - s‖ < δ := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hs_ball
        have h1 : |w₀.re - s.re| ≤ ‖w₀ - s‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w₀ - s)
        have h2 := (abs_le.mp (h1.trans hws.le)).2
        linarith [min_le_right (r / 2) ((w₀.re - a') / 2)]
      have hG_eq : F₀ s = c₀ + g s + M s +
          ((J.card : ℂ) * zetaZeroCoeff k (Complex.zetaZeroVal i₀)) / (s - w₀) := by
        dsimp only [F₀, c₀, M, w₀]; rw [hsplit]; ring
      rw [hEqU ⟨hs_a', hs_notP⟩, hG_eq, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs_ne)]
    have hcont_l : ContinuousAt (fun s : ℂ ↦ (s - w₀) * F s) w₀ :=
      (continuousAt_id.sub continuousAt_const).mul hF_an_w₀.continuousAt
    have hcont_r : ContinuousAt
        (fun s : ℂ ↦ (s - w₀) * (c₀ + g s + M s) +
          ((J.card : ℂ) * zetaZeroCoeff k (Complex.zetaZeroVal i₀))) w₀ :=
      ((continuousAt_id.sub continuousAt_const).mul
        ((continuousAt_const.add (hg_an w₀ (Metric.mem_ball_self (half_pos hr))).continuousAt).add
          hM_an.continuousAt)).add continuousAt_const
    have hat := tendsto_nhds_unique_of_eventuallyEq
      hcont_l.continuousWithinAt hcont_r.continuousWithinAt hlim_eq
    simp only [sub_self, zero_mul, zero_add] at hat
    have hcard_ne : (J.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₀, hi₀J⟩).ne'
    exact (mul_ne_zero hcard_ne (zetaZeroCoeff_ne_zero hk i₀)) hat.symm

/-! ### 4. Theorems `\label{3}` and `\label{2}` (Steps 4–5) -/

private lemma exists_goldbachError_le_one_le {k : ℕ} (e : ℝ) (he : 0 ≤ e)
    (hbd : ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ e) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X ≥ 1,
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C' * X ^ e := by
  obtain ⟨C, hC, h⟩ := hbd
  set M : ℝ := goldbachAverage k k + (k : ℝ) ^ k / (k.factorial : ℝ) + 1
  have hM : 0 < M := by have := goldbachAverage_nonneg k k; positivity
  refine ⟨max C M, lt_of_lt_of_le hC (le_max_left _ _), fun X hX1 ↦ ?_⟩
  rcases le_or_gt (k : ℝ) X with hXk | hXk
  · exact (h hXk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hX0 : 0 ≤ X := zero_le_one.trans hX1
    have havg : goldbachAverage k X ≤ goldbachAverage k k := goldbachAverage_mono k hXk.le
    have hpow : X ^ k / (k.factorial : ℝ) ≤ (k : ℝ) ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hX0 hXk.le k) (by positivity)
    have htri : |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ M := by
      have h1 := abs_sub (goldbachAverage k X) (X ^ k / (k.factorial : ℝ))
      rw [abs_of_nonneg (goldbachAverage_nonneg k X),
        abs_of_nonneg (div_nonneg (pow_nonneg hX0 k) (Nat.cast_nonneg _))] at h1
      dsimp only [M]; linarith
    exact htri.trans ((le_mul_of_one_le_right hM.le (Real.one_le_rpow hX1 he)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Quasi-Riemann Hypothesis for nontrivial zeros: if there exists `δ ∈ (0, 1)` such that
`S_k(X) = X^k / k! + O_k(X^{k - δ})` for `X ≥ k` (with `k ≥ 2`), then every nontrivial zero `ρ`
of `riemannZeta` satisfies `Re(ρ) < 1`. -/
theorem quasi_riemann_hypothesis_nontrivial {k : ℕ} (hk : 2 ≤ k)
    (hS : ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - δ)) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) ∧ ρ ≠ 1 → ρ.re < 1 := by
  obtain ⟨δ, ⟨hδ0, hδ1⟩, C, hC, hbd⟩ := hS
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C', hC', hbd'⟩ := exists_goldbachError_le_one_le ((k : ℝ) - δ) (by linarith) ⟨C, hC, hbd⟩
  intro ρ hζ hnt
  have hρ_pos : 0 < ρ.re := by
    by_contra hle
    exact hnt.1 ((riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ)
  have hle := quasi_riemann_hypothesis hk hδ0 hδ1 ⟨C', hC', hbd'⟩ ρ hζ hρ_pos
  have hpos : 0 < δ / (2 * ((k : ℝ) + 1)) := by positivity
  linarith

/-- Equivalence of the Riemann Hypothesis with Goldbach asymptotic bounds: for every `k ≥ 2`,
`RiemannHypothesis` is equivalent to `S_k(X) = X^k / k! + O_k(X^{k - 1/2 + ε})` for `X ≥ k`
and every `ε > 0`. -/
theorem riemannHypothesis_iff_goldbachAverage {k : ℕ} (hk : 2 ≤ k) :
    RiemannHypothesis ↔
      ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
        |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤
          C * X ^ ((k : ℝ) - 1 / 2 + ε) := by
  refine ⟨fun hRH ε hε ↦ goldbachAverage_sub_main_le_of_rh hRH hk hε, fun hbound ↦ ?_⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C₁, hC₁, hbd₁⟩ := hbound (by norm_num : (0 : ℝ) < 1 / 4)
  have hbd₁_k : ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - 1 / 4) :=
    ⟨C₁, hC₁, fun {X} hXk ↦ by
      rw [show (k : ℝ) - 1 / 4 = (k : ℝ) - 1 / 2 + 1 / 4 by ring]; exact hbd₁ hXk⟩
  obtain ⟨C₁', hC₁', hbd₁_all⟩ := exists_goldbachError_le_one_le ((k : ℝ) - 1 / 4)
    (by linarith) hbd₁_k
  have hB_le : zetaZeroSup ≤ 1 - (1 / 4 : ℝ) / (2 * ((k : ℝ) + 1)) := by
    obtain ⟨i₀⟩ := nonempty_zetaZeroIdx
    refine csSup_le ⟨(Complex.zetaZeroVal i₀).re, i₀, rfl⟩ ?_
    rintro σ ⟨i, rfl⟩
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hne1 : Complex.zetaZeroVal i ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h; simp only [one_re] at hre; linarith [hstrip.2.1]
    exact quasi_riemann_hypothesis hk (by norm_num) (by norm_num) ⟨C₁', hC₁', hbd₁_all⟩
      (Complex.zetaZeroVal i) ((Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
        hstrip.1 hne1).mp (Complex.zetaEntireCompletion_zetaZeroVal i)) hstrip.1
  have hBlt1 : zetaZeroSup < 1 := by
    have : 0 < (1 / 4 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
    linarith
  have hstep3 := abscissa_analytic_eq_of_zetaZeroSup_lt_one hk hBlt1
  have hB_le_half : zetaZeroSup ≤ 1 / 2 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set σ₀ : ℝ := (k : ℝ) - 1 / 2 + δ
    obtain ⟨C, hC, hbd⟩ := hbound (half_pos hδ)
    obtain ⟨C', hC', hbd'⟩ := exists_goldbachError_le_one_le ((k : ℝ) - 1 / 2 + δ / 2)
      (by linarith) ⟨C, hC, hbd⟩
    let F : ℂ → ℂ := fun s ↦
      (s * ∫ x in Set.Ioi (1 : ℝ), ((goldbachError k x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) +
        1 / (k.factorial : ℂ)
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ((goldbachError k x : ℝ) : ℂ))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      have hfun : (fun x : ℝ ↦ ((goldbachError k x : ℝ) : ℂ)) =
          fun x : ℝ ↦ (goldbachAverage k x : ℂ) - ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
        ext x; rw [goldbachError_def]; push_cast; ring
      rw [hfun]
      exact ((Complex.continuous_ofReal.measurable.comp (goldbachAverage_mono k).measurable).sub
        (by fun_prop : Continuous fun x : ℝ ↦
          ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ)).measurable).aestronglyMeasurable
    have hdiff := differentiableOn_mellin_of_bound hmeas hC'.le fun {x} hx ↦ by
      rw [goldbachError_def]; exact hbd' x hx
    have hF_an : AnalyticOnNhd ℂ F {s : ℂ | σ₀ < s.re} :=
      ((hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono fun s hs ↦ by
        dsimp only [Set.mem_ofPred_eq, σ₀] at hs ⊢; linarith).add analyticOnNhd_const
    have hmem : σ₀ ∈ analSet k := by
      rw [analSet_def]
      exact ⟨by dsimp only [σ₀]; linarith, F, hF_an,
        fun _ hs ↦ goldbachDirichletSeries_sub_main_eq_mellin (by omega) hs⟩
    have hle := csInf_le ⟨(k : ℝ) - 1 / 2, fun _ h ↦ by rw [analSet_def] at h; exact h.1⟩ hmem
    rw [← hstep3] at hle; dsimp only [σ₀] at hle; linarith
  have hBeq : zetaZeroSup = 1 / 2 := le_antisymm hB_le_half half_le_zetaZeroSup
  intro s hζ htriv hs1
  have hs0 : 0 < s.re := by
    by_contra hle; exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ)
  let ρ : Complex.ZetaZeroSupport := ⟨s, (Complex.divisor_zetaEntireCompletion_ne_zero_iff s).mpr
    ((Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hs0 hs1).mpr hζ)⟩
  let i : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  have hval : Complex.zetaZeroVal i = s := by rw [Complex.zetaZeroVal_def]
  have hle1 := re_zetaZeroVal_le_zetaZeroSup i
  have hle2 := one_sub_zetaZeroSup_le_re_zetaZeroVal i
  rw [hval, hBeq] at hle1 hle2; linarith

/-! ### 5. Concrete Intended-Domain Non-Vacuity Checks -/

/-- Explicit intended-domain witness: `G_2(4) = (log 2)^2`. -/
theorem goldbachWeight_two_four : goldbachWeight 2 4 = (Real.log 2) ^ 2 := by
  rw [goldbachWeight_succ]
  simp_rw [goldbachWeight_one]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.reduceSub, Nat.cast_ofNat, ArithmeticFunction.map_zero, zero_mul, zero_add,
    mul_zero, add_zero, ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, sq]

/-- Explicit intended-domain witness: `S_2(4) > 0`. -/
theorem goldbachAverage_two_four_pos : 0 < goldbachAverage 2 4 := by
  rw [goldbachAverage_def, Nat.floor_ofNat]
  have hle : goldbachWeight 2 4 ≤ ∑ n ∈ Finset.Icc 1 4, goldbachWeight 2 n :=
    Finset.single_le_sum (fun n _ ↦ goldbachWeight_nonneg 2 n) (by simp)
  have hpos : 0 < goldbachWeight 2 4 := by
    rw [goldbachWeight_two_four]; exact sq_pos_of_pos (Real.log_pos one_lt_two)
  linarith

/-- Explicit intended-domain witness: `S_3(6) > 0`. -/
theorem goldbachAverage_three_six_pos : 0 < goldbachAverage 3 6 := by
  rw [goldbachAverage_def, Nat.floor_ofNat]
  have hle_avg : goldbachWeight 3 6 ≤ ∑ n ∈ Finset.Icc 1 6, goldbachWeight 3 n :=
    Finset.single_le_sum (fun n _ ↦ goldbachWeight_nonneg 3 n) (by simp)
  have hle_wt : goldbachWeight 2 4 * Λ 2 ≤ goldbachWeight 3 6 := by
    rw [goldbachWeight_succ]
    refine (show goldbachWeight 2 4 * Λ 2 = goldbachWeight 2 4 * Λ (6 - 4) by norm_num).trans_le ?_
    exact Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (goldbachWeight_nonneg 2 m) ArithmeticFunction.vonMangoldt_nonneg)
      (Finset.mem_range.mpr (by decide : 4 < 6 + 1))
  have hpos : 0 < goldbachWeight 2 4 * Λ 2 := by
    rw [goldbachWeight_two_four, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    exact mul_pos (sq_pos_of_pos (Real.log_pos one_lt_two))
      (by norm_num; exact Real.log_pos one_lt_two)
  linarith

/-- Explicit intended-domain witness: local singular-series factor `𝔖_{2, 4, 2} = 2`. -/
theorem singularSeriesFactor_two_four_two : singularSeriesFactor 2 4 2 = 2 := by
  rw [singularSeriesFactor_of_dvd (by decide : 2 ∣ 4)]
  norm_num

end Papers.arxiv_2409_13368
