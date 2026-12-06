module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Vishnu Namboothiri K, "Some
   asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2411.11890,
   https://arxiv.org/abs/2411.11890. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11890.Defs

import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.DirichletSeries
import Papers.arxiv_2411_11890.CorrelationEstimates
import Papers.arxiv_2411_11890.MomentEstimates

/-!
# Cohen–Ramanujan Coefficients and Series for Shifted Functions (`arXiv:2411.11890` Theorem 1.3)

This module analyzes the Cohen–Ramanujan expansion of the shifted function $f_h(n) = f(n + h)$
studied in Theorem 1.3 of Chandran–Namboothiri (`arXiv:2411.11890`):

- `hasArithMeanValue_shiftedFun_mul_cohenRamanujanSum` and
  `arithMeanValue_shiftedFun_mul_cohenRamanujanSum_div_kleeTotient`: proves that when $f$ has an
  absolutely convergent Cohen–Ramanujan expansion with $\sum_{q=1}^\infty |\widehat{f}(q)| \tau(q)
  < \infty$, the arithmetic mean value $M(f_h c_r^s)$ equals $\widehat{f}(r) c_r^s(h)$ and the
  normalized orthogonal projection coefficient is $\widehat{f}(r) c_r^s(h) / \Phi_s(r^s)$.
- `summable_norm_shiftCoeff_mul_cohenRamanujanSum`: proves absolute convergence of the resulting
  Cohen–Ramanujan series $\sum_{r=1}^\infty \frac{\widehat{f}(r) c_r^s(h)}{\Phi_s(r^s)} c_r^s(n)$
  for every $h \in \mathbb{N}$ and $n \ge 1$.
- `hasAbsConvCohenRamanujanExpansion_shiftedFun_of_dvd` and
  `hasAbsConvCohenRamanujanExpansion_shiftedFun_zero`: proves that the series converges to
  $f_h(n)$ whenever $r^s \mid h$ on the support of $\widehat{f}$ (in particular when $h = 0$).
- `shiftedFun_cohenRamanujan_series_ne_at_prime_three`: constructs a counterexample at $s = 1$,
  $f(n) = c_3(n)$, $h = 1$, $n = 1$ showing that without an evenness/periodicity condition, the
  projected series evaluates to $1/2$ whereas $f_1(1) = c_3(2) = -1$.
- `not_hasAbsConvCohenRamanujanExpansion_shiftedFun_at_prime_three`: direct refutation of the
  unrestricted pointwise shift-expansion claim in Theorem 1.3.
-/

public section

namespace Papers.arxiv_2411_11890

open Filter Finset PaperLib
open scoped Topology ArithmeticFunction.sigma

section ShiftExpansion

private lemma summable_norm_of_summable_sigma_zero {fHat : ℕ → ℂ}
    (hsum : Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ))) :
    Summable (fun q : ℕ+ ↦ ‖fHat q‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hsum
  have h1 : (1 : ℝ) ≤ (ArithmeticFunction.sigma 0 q : ℝ) := by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr q.ne_zero⟩
  nlinarith [norm_nonneg (fHat q)]

private def pnatIcc (U : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 U).subtype fun q ↦ 0 < q

private lemma mem_pnatIcc_iff {U : ℕ} {q : ℕ+} : q ∈ pnatIcc U ↔ (q : ℕ) ≤ U :=
  Finset.mem_subtype.trans (Finset.mem_Icc.trans (and_iff_right q.2))

private lemma kleeTotient_pow_pos {s r : ℕ} (hs : 1 ≤ s) (hr : 0 < r) :
    0 < ArithmeticFunction.kleeTotient s (r ^ s) :=
  ArithmeticFunction.kleeTotient_pos hs (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero s hr.ne'))

private lemma sum_Icc_shiftedFun_mul_eq_tsum {s : ℕ} {f fHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hsum : Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    (r : ℕ+) (N h : ℕ) :
    (∑ n ∈ Finset.Icc 1 N,
        shiftedFun h f n * Complex.cohenRamanujanSum s r (n : ℤ)) =
      ∑' q : ℕ+, fHat q *
        ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ) := by
  have _ := summable_norm_of_summable_sigma_zero hsum
  have hsummable_n : ∀ n ∈ Finset.Icc 1 N,
      Summable (fun q : ℕ+ ↦
        fHat q * Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ) *
          Complex.cohenRamanujanSum s r (n : ℤ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnh : 1 ≤ n + h := by omega
    exact ((hf.summable_norm hnh).of_norm).mul_right _
  have hrewrite :
      (∑ n ∈ Finset.Icc 1 N,
          shiftedFun h f n * Complex.cohenRamanujanSum s r (n : ℤ)) =
        ∑ n ∈ Finset.Icc 1 N,
          ∑' q : ℕ+,
            fHat q * Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ) *
              Complex.cohenRamanujanSum s r (n : ℤ) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnh : 1 ≤ n + h := by omega
    rw [shiftedFun_apply, ← hf.tsum_eq hnh, ← tsum_mul_right]
  rw [hrewrite, ← Summable.tsum_finsetSum hsummable_n]
  refine tsum_congr fun q ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Theorem 1.3 (mean-value formula)**: if $s \ge 1$ and $f$ admits
an absolutely convergent Cohen–Ramanujan expansion with $\sum_{q=1}^\infty |\widehat{f}(q)| \tau(q)
< \infty$, then for every $r \ge 1$ and $h \in \mathbb{N}$ the arithmetic mean value of
$f_h(n) c_r^s(n)$ exists and equals $\widehat{f}(r) c_r^s(h)$. -/
theorem hasArithMeanValue_shiftedFun_mul_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s)
    {f fHat : ℕ → ℂ} (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hsum : Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    (r : ℕ+) (h : ℕ) :
    HasArithMeanValue (fun n ↦ shiftedFun h f n * Complex.cohenRamanujanSum s r (n : ℤ))
      (fHat r * Complex.cohenRamanujanSum s r (h : ℤ)) := by
  rw [hasArithMeanValue_def, Metric.tendsto_atTop]
  intro ε hε
  have hphi_pos : (0 : ℝ) < (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) :=
    Nat.cast_pos.mpr (kleeTotient_pow_pos hs r.2)
  have hden_pos : (0 : ℝ) < 2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by positivity
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hsum.hasSum (ε / (2 * (2 *
    (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)))) (div_pos hε (by positivity))
  let U : ℕ := max (r : ℕ) (F₀.sup fun q : ℕ+ ↦ (q : ℕ))
  let FU : Finset ℕ+ := pnatIcc U
  have hr_mem : r ∈ FU := mem_pnatIcc_iff.mpr (le_max_left _ _)
  have hF₀_sub : F₀ ⊆ FU := fun q hq ↦
    mem_pnatIcc_iff.mpr (le_trans (Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hq) (le_max_right _ _))
  have htail_lt :
      (∑' q : {q : ℕ+ // q ∉ FU}, ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) <
        (ε / 2) / (2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)) := by
    have hsub := hF₀ FU hF₀_sub
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum.sum_le_tsum FU
      fun _ _ ↦ by positivity)), neg_sub] at hsub
    have hcompl := hsum.sum_add_tsum_subtype_compl FU
    have hdiv : ε / (2 * (2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ))) =
        (ε / 2) / (2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)) := by ring
    linarith
  let CU : ℝ := ∑ q ∈ FU, ‖fHat q‖ *
    (8 * (((r : ℕ) ^ s * (q : ℕ) ^ s : ℕ) : ℝ) *
      Real.log (((r : ℕ) ^ s * (q : ℕ) ^ s : ℕ) : ℝ))
  have hCU_nonneg : 0 ≤ CU := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    have hrq1 : 1 ≤ (r : ℕ) ^ s * (q : ℕ) ^ s :=
      Nat.mul_pos (pow_pos r.2 s) (pow_pos q.2 s)
    have hlog_nonneg : 0 ≤ Real.log (((r : ℕ) ^ s * (q : ℕ) ^ s : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hrq1)
    positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (CU / (ε / 2))
  refine ⟨max 1 (max h N₀), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hhN : h ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_gt : CU / (ε / 2) < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let term : ℕ+ → ℂ := fun q ↦ fHat q *
    ∑ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s r (n : ℤ) *
        Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ)
  have hterm_summable : Summable term := by
    refine Summable.of_norm_bounded (g := fun q : ℕ+ ↦ ‖fHat q‖ *
        (2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
          (ArithmeticFunction.sigma 0 q : ℝ))) ?_ fun q ↦ ?_
    · have h1 : Summable (fun q : ℕ+ ↦
          (2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)) *
            (‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ))) :=
        hsum.mul_left _
      refine h1.congr fun q ↦ by ring
    · dsimp only [term]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_sum_cohenRamanujanSum_mul_shift_le_two_mul hs r.2 q.2 hhN) (norm_nonneg _)
  rw [dist_eq_norm, sum_Icc_shiftedFun_mul_eq_tsum hf hsum r N h,
    ← hterm_summable.sum_add_tsum_subtype_compl FU]
  have hdiag :
      (∑ q ∈ FU, fHat q *
        (if (r : ℕ) = (q : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
          else 0)) =
        (N : ℂ) * (fHat r * Complex.cohenRamanujanSum s r (h : ℤ)) := by
    have hite : ∀ q ∈ FU,
        fHat q *
          (if (r : ℕ) = (q : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
            else 0) =
          if q = r then (N : ℂ) * (fHat r * Complex.cohenRamanujanSum s r (h : ℤ))
            else 0 := by
      intro q _
      rcases eq_or_ne q r with rfl | hqr
      · simp [mul_left_comm]
      · have hne : (r : ℕ) ≠ (q : ℕ) := fun heq ↦ hqr (Subtype.ext heq.symm)
        simp [hqr, hne]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' FU r, ite_eq_left hr_mem]
  have hsplit :
      ((N : ℂ))⁻¹ * ((∑ q ∈ FU, term q) + ∑' q : {q : ℕ+ // q ∉ FU}, term q) -
          fHat r * Complex.cohenRamanujanSum s r (h : ℤ) =
        ((N : ℂ))⁻¹ *
          ((∑ q ∈ FU, fHat q *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s r (n : ℤ) *
                Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ)) -
              if (r : ℕ) = (q : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
                else 0)) +
            ∑' q : {q : ℕ+ // q ∉ FU}, term q) := by
    have hfin_diff :
        (∑ q ∈ FU, term q) - (N : ℂ) * (fHat r * Complex.cohenRamanujanSum s r (h : ℤ)) =
          ∑ q ∈ FU, fHat q *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s r (n : ℤ) *
                Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ)) -
              if (r : ℕ) = (q : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
                else 0) := by
      rw [← hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [term]
      ring
    calc ((N : ℂ))⁻¹ * ((∑ q ∈ FU, term q) + ∑' q : {q : ℕ+ // q ∉ FU}, term q) -
            fHat r * Complex.cohenRamanujanSum s r (h : ℤ)
        = ((N : ℂ))⁻¹ *
            ((∑ q ∈ FU, term q) -
              (N : ℂ) * (fHat r * Complex.cohenRamanujanSum s r (h : ℤ)) +
              ∑' q : {q : ℕ+ // q ∉ FU}, term q) := by
          rw [mul_add, mul_add, mul_sub, inv_mul_cancel_left₀ hN_ne]
          ring
      _ = _ := by rw [hfin_diff]
  rw [hsplit, norm_mul, norm_inv, Complex.norm_natCast]
  have hfin_le :
      ‖∑ q ∈ FU, fHat q *
        ((∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ)) -
          if (r : ℕ) = (q : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
            else 0)‖ ≤ CU := by
    calc ‖∑ q ∈ FU, _‖
        ≤ ∑ q ∈ FU, ‖fHat q *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s r (n : ℤ) *
                Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ)) -
              if (r : ℕ) = (q : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
                else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ FU, ‖fHat q‖ *
            (8 * (((r : ℕ) ^ s * (q : ℕ) ^ s : ℕ) : ℝ) *
              Real.log (((r : ℕ) ^ s * (q : ℕ) ^ s : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [norm_mul]
          have hlem := norm_sum_cohenRamanujanSum_mul_shift_sub_le hs r.2 q.2 N (h : ℤ)
          exact mul_le_mul_of_nonneg_left hlem (norm_nonneg (fHat q))
  have htail_sub_summable : Summable (fun q : {q : ℕ+ // q ∉ FU} ↦ term q) :=
    hterm_summable.subtype _
  have htail_rhs_summable :
      Summable (fun q : {q : ℕ+ // q ∉ FU} ↦
        ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) :=
    hsum.subtype _
  have htail_le :
      ‖∑' q : {q : ℕ+ // q ∉ FU}, term q‖ ≤
        (N : ℝ) * (2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
          ∑' q : {q : ℕ+ // q ∉ FU}, ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) := by
    calc ‖∑' q : {q : ℕ+ // q ∉ FU}, term q‖
        ≤ ∑' q : {q : ℕ+ // q ∉ FU}, ‖term q‖ :=
          norm_tsum_le_tsum_norm htail_sub_summable.norm
      _ ≤ ∑' q : {q : ℕ+ // q ∉ FU},
            (N : ℝ) * (2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)) *
              (‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) := by
          refine Summable.tsum_le_tsum (fun q ↦ ?_) htail_sub_summable.norm
            (htail_rhs_summable.mul_left _)
          dsimp only [term]
          rw [norm_mul]
          have hlem := norm_sum_cohenRamanujanSum_mul_shift_le_two_mul hs r.2 q.1.2 hhN
          calc ‖fHat q‖ *
                ‖∑ n ∈ Finset.Icc 1 N,
                  Complex.cohenRamanujanSum s r (n : ℤ) *
                    Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ)‖
              ≤ ‖fHat q‖ *
                  (2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
                    (ArithmeticFunction.sigma 0 q : ℝ)) :=
                mul_le_mul_of_nonneg_left hlem (norm_nonneg _)
            _ = (N : ℝ) * (2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)) *
                  (‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) := by ring
      _ = (N : ℝ) * (2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
            ∑' q : {q : ℕ+ // q ∉ FU}, ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) := by
          rw [tsum_mul_left, mul_assoc]
  have h1 : ((N : ℝ))⁻¹ * CU < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hN_pos]
    have h := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hN_gt
    linarith
  have h2 :
      2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
        (∑' q : {q : ℕ+ // q ∉ FU}, ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) < ε / 2 :=
    (lt_div_iff₀' hden_pos).mp htail_lt
  calc ((N : ℝ))⁻¹ *
          ‖(∑ q ∈ FU, fHat q *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s r (n : ℤ) *
                Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ)) -
              if (r : ℕ) = (q : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
                else 0)) +
            ∑' q : {q : ℕ+ // q ∉ FU}, term q‖
      ≤ ((N : ℝ))⁻¹ *
          (‖∑ q ∈ FU, fHat q *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s r (n : ℤ) *
                Complex.cohenRamanujanSum s q ((n + h : ℕ) : ℤ)) -
              if (r : ℕ) = (q : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
                else 0)‖ +
            ‖∑' q : {q : ℕ+ // q ∉ FU}, term q‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ ((N : ℝ))⁻¹ *
          (CU + (N : ℝ) * (2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
            ∑' q : {q : ℕ+ // q ∉ FU}, ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hfin_le htail_le) (inv_nonneg.mpr hN_pos.le)
    _ = ((N : ℝ))⁻¹ * CU +
          2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
            ∑' q : {q : ℕ+ // q ∉ FU}, ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ) := by
        rw [mul_add, inv_mul_cancel_left₀ hN_pos.ne']
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Theorem 1.3 (orthogonal coefficient formula)**: under the
hypotheses of `hasArithMeanValue_shiftedFun_mul_cohenRamanujanSum`, the normalized Cohen–Ramanujan
projection coefficient of $f_h$ is $\widehat{f}(r) c_r^s(h) / \Phi_s(r^s)$. -/
theorem arithMeanValue_shiftedFun_mul_cohenRamanujanSum_div_kleeTotient {s : ℕ} (hs : 1 ≤ s)
    {f fHat : ℕ → ℂ} (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hsum : Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    (r : ℕ+) (h : ℕ) :
    arithMeanValue (fun n ↦ shiftedFun h f n * Complex.cohenRamanujanSum s r (n : ℤ)) /
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) =
      fHat r * Complex.cohenRamanujanSum s r (h : ℤ) /
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) := by
  rw [(hasArithMeanValue_shiftedFun_mul_cohenRamanujanSum hs hf hsum r h).arithMeanValue_eq]

/-- **Theorem 1.3 (absolute convergence of the projected series)**: for
$s \ge 1$, $\sum_{r=1}^\infty |\widehat{f}(r)| \tau(r) < \infty$, $h \in \mathbb{N}$, and
$n \ge 1$, the Cohen–Ramanujan series with coefficients $\widehat{f}(r) c_r^s(h) / \Phi_s(r^s)$
converges absolutely. -/
theorem summable_norm_shiftCoeff_mul_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s)
    {fHat : ℕ → ℂ}
    (hsum : Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    (h n : ℕ) (hn : 1 ≤ n) :
    Summable (fun r : ℕ+ ↦
      ‖(fHat r * Complex.cohenRamanujanSum s r (h : ℤ) /
          (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) *
        Complex.cohenRamanujanSum s r (n : ℤ)‖) := by
  have hfHat_norm : Summable (fun r : ℕ+ ↦ ‖fHat r‖) :=
    summable_norm_of_summable_sigma_zero hsum
  have hn_bound : ∀ r : ℕ+, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ≤
      (ArithmeticFunction.powerSigma 1 s n : ℝ) :=
    fun _ ↦ Complex.norm_cohenRamanujanSum_le_powerSigma hs hn
  rcases eq_or_ne h 0 with rfl | hh0
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (hfHat_norm.mul_right (ArithmeticFunction.powerSigma 1 s n : ℝ))
    have hphi_pos : 1 ≤ ArithmeticFunction.kleeTotient s (r ^ s) := kleeTotient_pow_pos hs r.2
    have hc0 : Complex.cohenRamanujanSum s r 0 =
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) :=
      Complex.cohenRamanujanSum_zero_arg s r
    have hphi_ne : ((ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.cast_zero, hc0, mul_div_cancel_right₀ _ hphi_ne, norm_mul]
    exact mul_le_mul_of_nonneg_left (hn_bound r) (norm_nonneg _)
  · have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh0
    have hh_bound : ∀ r : ℕ+, ‖Complex.cohenRamanujanSum s r (h : ℤ)‖ ≤
        (ArithmeticFunction.powerSigma 1 s h : ℝ) :=
      fun _ ↦ Complex.norm_cohenRamanujanSum_le_powerSigma hs hh1
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((hfHat_norm.mul_right (ArithmeticFunction.powerSigma 1 s h : ℝ)).mul_right
        (ArithmeticFunction.powerSigma 1 s n : ℝ))
    have hphi_ge1 : (1 : ℝ) ≤ (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
      exact_mod_cast kleeTotient_pow_pos hs r.2
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
    have hdiv_le :
        ‖fHat r‖ * ‖Complex.cohenRamanujanSum s r (h : ℤ)‖ /
            (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) ≤
          ‖fHat r‖ * (ArithmeticFunction.powerSigma 1 s h : ℝ) := by
      calc ‖fHat r‖ * ‖Complex.cohenRamanujanSum s r (h : ℤ)‖ /
              (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)
          ≤ ‖fHat r‖ * ‖Complex.cohenRamanujanSum s r (h : ℤ)‖ / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hphi_ge1
        _ = ‖fHat r‖ * ‖Complex.cohenRamanujanSum s r (h : ℤ)‖ := div_one _
        _ ≤ ‖fHat r‖ * (ArithmeticFunction.powerSigma 1 s h : ℝ) :=
            mul_le_mul_of_nonneg_left (hh_bound r) (norm_nonneg _)
    exact mul_le_mul hdiv_le (hn_bound r) (norm_nonneg _) (by positivity)

/-- **Theorem 1.3 (exact expansion under $r^s \mid h$ on support)**:
when every $r \ge 1$ with $\widehat{f}(r) \neq 0$ satisfies $r^s \mid h$, the projected series
converges absolutely to $f_h(n) = f(n + h)$ for all $n \ge 1$. -/
theorem hasAbsConvCohenRamanujanExpansion_shiftedFun_of_dvd {s : ℕ} (hs : 1 ≤ s)
    {f fHat : ℕ → ℂ} (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hsum : Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    {h : ℕ} (hdvd : ∀ r : ℕ+, fHat r ≠ 0 → (r : ℕ) ^ s ∣ h) :
    HasAbsConvCohenRamanujanExpansion s (shiftedFun h f)
      (fun r ↦ fHat r * Complex.cohenRamanujanSum s r (h : ℤ) /
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) := by
  rw [hasAbsConvCohenRamanujanExpansion_def]
  intro n hn
  refine ⟨summable_norm_shiftCoeff_mul_cohenRamanujanSum hs hsum h n hn, ?_⟩
  have hnh : 1 ≤ n + h := by omega
  rw [shiftedFun_apply, ← hf.tsum_eq hnh]
  refine tsum_congr fun r ↦ ?_
  by_cases hfr : fHat r = 0
  · simp [hfr]
  · obtain ⟨q, hq⟩ := exists_eq_mul_right_of_dvd (hdvd r hfr)
    have hphi_pos : 1 ≤ ArithmeticFunction.kleeTotient s (r ^ s) := kleeTotient_pow_pos hs r.2
    have hphi_ne : ((ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have hch : Complex.cohenRamanujanSum s r (h : ℤ) =
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) := by
      have hcast : (h : ℤ) = 0 + (q : ℤ) * (((r : ℕ) ^ s : ℕ) : ℤ) := by
        have : (h : ℤ) = ((r : ℕ) ^ s : ℤ) * (q : ℤ) := by exact_mod_cast hq
        push_cast
        linarith
      rw [hcast, Complex.cohenRamanujanSum_add_mul_right s r]
      exact Complex.cohenRamanujanSum_zero_arg s r
    have hcnh : Complex.cohenRamanujanSum s r ((n + h : ℕ) : ℤ) =
        Complex.cohenRamanujanSum s r (n : ℤ) := by
      have hcast : ((n + h : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) * (((r : ℕ) ^ s : ℕ) : ℤ) := by
        have : (h : ℤ) = ((r : ℕ) ^ s : ℤ) * (q : ℤ) := by exact_mod_cast hq
        push_cast
        linarith
      rw [hcast, Complex.cohenRamanujanSum_add_mul_right s r]
    rw [hch, mul_div_cancel_right₀ _ hphi_ne, hcnh]

/-- Specialization of `hasAbsConvCohenRamanujanExpansion_shiftedFun_of_dvd` at shift $h = 0$. -/
theorem hasAbsConvCohenRamanujanExpansion_shiftedFun_zero {s : ℕ} (hs : 1 ≤ s)
    {f fHat : ℕ → ℂ} (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hsum : Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ))) :
    HasAbsConvCohenRamanujanExpansion s (shiftedFun 0 f)
      (fun r ↦ fHat r * Complex.cohenRamanujanSum s r 0 /
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) :=
  hasAbsConvCohenRamanujanExpansion_shiftedFun_of_dvd hs hf hsum fun _ _ ↦ dvd_zero _

/-- Counterexample to the pointwise equality claim in Theorem 1.3:
for $s = 1$, $f(n) = c_3^1(n)$ ($\widehat{f}(3) = 1$ and $\widehat{f}(q) = 0$ for $q \neq 3$), and
$h = 1$, all hypotheses hold, yet at $n = 1$ the projected series equals $1/2$ while
$f_1(1) = c_3^1(2) = -1$. -/
theorem shiftedFun_cohenRamanujan_series_ne_at_prime_three :
    let _r₃ : ℕ+ := ⟨3, by decide⟩
    let fHat : ℕ → ℂ := fun q ↦ if q = 3 then 1 else 0
    let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum 1 3 (n : ℤ)
    HasAbsConvCohenRamanujanExpansion 1 f fHat ∧
      Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) ∧
      (∑' r : ℕ+,
        (fHat r * Complex.cohenRamanujanSum 1 r (1 : ℤ) /
          (ArithmeticFunction.kleeTotient 1 (r ^ 1) : ℂ)) *
          Complex.cohenRamanujanSum 1 r (1 : ℤ)) ≠ shiftedFun 1 f 1 := by
  intro r₃ fHat f
  have hsupp : ∀ q : ℕ+, q ≠ r₃ → (q : ℕ) ≠ 3 := fun q hq heq ↦ hq (Subtype.ext heq)
  refine ⟨?_, ?_, ?_⟩
  · rw [hasAbsConvCohenRamanujanExpansion_def]
    intro n _
    refine ⟨summable_of_ne_finset_zero (s := {r₃}) fun q hq ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hq
      simp [fHat, hsupp q hq]
    · rw [tsum_eq_single r₃ fun q hq ↦ by simp [fHat, hsupp q hq]]
      simp [fHat, f, r₃]
  · refine summable_of_ne_finset_zero (s := {r₃}) fun q hq ↦ ?_
    simp only [Finset.mem_singleton] at hq
    simp [fHat, hsupp q hq]
  · rw [tsum_eq_single r₃ fun q hq ↦ by simp [fHat, hsupp q hq]]
    have hc31 : Complex.cohenRamanujanSum 1 3 (1 : ℤ) = -1 := by
      rw [Complex.cohenRamanujanSum_prime (by decide : Nat.Prime 3) (1 : ℤ)]
      norm_num
    have hc32 : Complex.cohenRamanujanSum 1 3 (2 : ℤ) = -1 := by
      rw [Complex.cohenRamanujanSum_prime (by decide : Nat.Prime 3) (2 : ℤ)]
      norm_num
    have hphi3 : ArithmeticFunction.kleeTotient 1 3 = 2 := by
      rw [ArithmeticFunction.kleeTotient_one_left, ArithmeticFunction.totient_apply,
        Nat.totient_prime (by decide : Nat.Prime 3)]
    have hif : fHat (r₃ : ℕ) = 1 := rfl
    have hr3 : (r₃ : ℕ) = 3 := rfl
    have h11 : ((1 + 1 : ℕ) : ℤ) = 2 := rfl
    rw [shiftedFun_apply, hif]
    dsimp only [fHat, f]
    rw [hr3, h11, pow_one, one_mul, hc31, hc32, hphi3]
    norm_num

/-- Direct refutation of the unrestricted pointwise shift-expansion claim in Theorem 1.3 at
$s = 1$, $f(n) = c_3^1(n)$, and $h = 1$. -/
theorem not_hasAbsConvCohenRamanujanExpansion_shiftedFun_at_prime_three :
    let fHat : ℕ → ℂ := fun q ↦ if q = 3 then 1 else 0
    let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum 1 3 (n : ℤ)
    HasAbsConvCohenRamanujanExpansion 1 f fHat ∧
      Summable (fun q : ℕ+ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) ∧
      ¬HasAbsConvCohenRamanujanExpansion 1 (shiftedFun 1 f)
        (fun r ↦ fHat r * Complex.cohenRamanujanSum 1 r (1 : ℤ) /
          (ArithmeticFunction.kleeTotient 1 (r ^ 1) : ℂ)) := by
  intro fHat f
  rcases shiftedFun_cohenRamanujan_series_ne_at_prime_three with ⟨hf, hsum, hne⟩
  refine ⟨hf, hsum, fun hexp ↦ hne (hexp.tsum_eq le_rfl)⟩

end ShiftExpansion

end Papers.arxiv_2411_11890
