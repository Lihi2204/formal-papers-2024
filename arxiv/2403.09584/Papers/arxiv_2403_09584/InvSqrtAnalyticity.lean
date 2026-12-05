module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2403_09584.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2403_09584.AnalyticAtInfinity

/-!
# Inverse-Square-Root Expansions and Analyticity at Infinity of Potential Slices

Power-series expansion of $(1 + A u + B u^2)^{-1/2}$ via the generalized binomial series,
analyticity at infinity of parametric inverse-square-root integrals
$\int_K \rho(q)\,((t - c(q))^2 + s(q))^{-1/2}\,d\mu(q)$, and single-point slice analyticity
for $t \mapsto ((t - c)^2 + s)^{-1/2}$ ($s \ge 0$), supporting Lemmas `example` (`\label{example}`)
and `examples2` (`\label{examples2}`) of Tristram de Piro, *Functions Analytic at Infinity and
Normality* (`arXiv:2403.09584v1`).

## Main declarations

* `Papers.«arxiv-2403.09584».invSqrtQuadSeriesCoeff`: coefficients of $(1 + A u + B u^2)^{-1/2}$.
* `Papers.«arxiv-2403.09584».isAnalyticAtInfinity_integral_inv_sqrt_quad`: analyticity at
  infinity for parametric inverse-square-root integrals over bounded-parameter sets.
* `Papers.«arxiv-2403.09584».isAnalyticAtInfinity_inv_sqrt_sq_add_const`: analyticity at infinity
  of $t \mapsto ((t - c)^2 + s)^{-1/2}$ for $s \ge 0$.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Power-Series Expansion of $(1 + A u + B u^2)^{-1/2}$ -/

private lemma ring_choose_real_succ (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - n) / (n + 1) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose a (n + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose a n
  rw [_root_.descPochhammer_succ_right, Polynomial.smeval_mul, h0] at h1
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_one, pow_zero, nsmul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  have hfac : ((n + 1 : ℝ) * (n.factorial : ℝ)) ≠ 0 := by positivity
  field_simp [hfac] at h1 ⊢
  linarith

private lemma abs_ring_choose_neg_half_le_one (n : ℕ) :
    |Ring.choose (-(1 / 2 : ℝ)) n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ring_choose_real_succ]
    have hnum : |-(1 / 2 : ℝ) - (n : ℝ)| ≤ (n : ℝ) + 1 := by
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      linarith
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc |Ring.choose (-(1 / 2 : ℝ)) n * (-(1 / 2 : ℝ) - (n : ℝ)) / ((n : ℝ) + 1)|
        = |Ring.choose (-(1 / 2 : ℝ)) n| * (|-(1 / 2 : ℝ) - (n : ℝ)| / |(n : ℝ) + 1|) := by
            rw [abs_div, abs_mul, mul_div_assoc]
      _ ≤ 1 * (((n : ℝ) + 1) / ((n : ℝ) + 1)) := by
            rw [abs_of_pos hden]; gcongr
      _ = 1 := by simp [hden.ne']

/-- Coefficient of $u^k$ in the power-series expansion of $(1 + A u + B u^2)^{-1/2}$. -/
noncomputable def invSqrtQuadSeriesCoeff (A B : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (k + 1),
    if k ≤ 2 * n then
      Ring.choose (-(1 / 2 : ℝ)) n * (Nat.choose n (k - n) : ℝ) *
        A ^ (2 * n - k) * B ^ (k - n)
    else 0

private lemma abs_invSqrtQuadSeriesCoeff_le {A B M : ℝ} (hM : 1 ≤ M)
    (hA : |A| ≤ M) (hB : |B| ≤ M) (k : ℕ) :
    |invSqrtQuadSeriesCoeff A B k| ≤ (4 * M) ^ k := by
  have hterm : ∀ n ∈ Finset.range (k + 1),
      |if k ≤ 2 * n then Ring.choose (-(1 / 2 : ℝ)) n * (Nat.choose n (k - n) : ℝ) *
          A ^ (2 * n - k) * B ^ (k - n) else 0| ≤ (2 * M) ^ k := by
    intro n hn
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    split_ifs with hk2n
    · have hch : (Nat.choose n (k - n) : ℝ) ≤ 2 ^ k := by
        have h1 : Nat.choose n (k - n) ≤ 2 ^ n :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))).trans (le_of_eq (Nat.sum_range_choose n))
        have h2 : (2 : ℕ) ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hnk
        exact_mod_cast h1.trans h2
      have hAB : |A| ^ (2 * n - k) * |B| ^ (k - n) ≤ M ^ k := by
        calc |A| ^ (2 * n - k) * |B| ^ (k - n)
            ≤ M ^ (2 * n - k) * M ^ (k - n) := by gcongr
          _ = M ^ (2 * n - k + (k - n)) := (pow_add M _ _).symm
          _ = M ^ n := by congr 1; omega
          _ ≤ M ^ k := pow_le_pow_right₀ hM hnk
      simp only [abs_mul, abs_pow, Nat.abs_cast]
      calc |Ring.choose (-(1 / 2 : ℝ)) n| * (Nat.choose n (k - n) : ℝ) *
            |A| ^ (2 * n - k) * |B| ^ (k - n)
          ≤ 1 * (2 : ℝ) ^ k * (|A| ^ (2 * n - k) * |B| ^ (k - n)) := by
              rw [mul_assoc (|Ring.choose _ n| * _)]
              gcongr
              exact abs_ring_choose_neg_half_le_one n
        _ ≤ 1 * (2 : ℝ) ^ k * M ^ k := by gcongr
        _ = (2 * M) ^ k := by rw [one_mul, mul_pow]
    · simp only [abs_zero]; positivity
  have hk2 : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k))
  calc |invSqrtQuadSeriesCoeff A B k|
      ≤ ∑ n ∈ Finset.range (k + 1),
          |if k ≤ 2 * n then Ring.choose (-(1 / 2 : ℝ)) n * (Nat.choose n (k - n) : ℝ) *
            A ^ (2 * n - k) * B ^ (k - n) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (k + 1), (2 * M) ^ k := Finset.sum_le_sum hterm
    _ = ((k : ℝ) + 1) * (2 * M) ^ k := by simp
    _ ≤ (2 : ℝ) ^ k * (2 * M) ^ k := by gcongr
    _ = (4 * M) ^ k := by rw [← mul_pow]; ring

private lemma summable_invSqrtQuadSeries {A B M u : ℝ} (hM : 1 ≤ M)
    (hA : |A| ≤ M) (hB : |B| ≤ M) (hu : |u| < (8 * M)⁻¹) :
    Summable (fun k : ℕ ↦ ‖invSqrtQuadSeriesCoeff A B k * u ^ k‖) := by
  have h8M : (0 : ℝ) < 8 * M := by positivity
  have hq_lt : 4 * M * |u| < 1 / 2 := by
    calc 4 * M * |u| < 4 * M * (8 * M)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp [h8M.ne']; norm_num
  have hsum : Summable (fun k : ℕ ↦ (4 * M * |u|) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  gcongr
  exact abs_invSqrtQuadSeriesCoeff_le hM hA hB k

private lemma hasSum_inv_sqrt_quad {A B M u : ℝ} (hM : 1 ≤ M)
    (hA : |A| ≤ M) (hB : |B| ≤ M) (hu : |u| < (8 * M)⁻¹) :
    HasSum (fun k : ℕ ↦ invSqrtQuadSeriesCoeff A B k * u ^ k)
      ((1 + (A * u + B * u ^ 2)) ^ (-(1 / 2 : ℝ))) := by
  have h8M : (0 : ℝ) < 8 * M := by positivity
  have hu1 : |u| ≤ 1 := by
    have : (8 * M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (hu.trans_le this).le
  have hAuBu : |A * u| + |B * u ^ 2| < 1 / 4 := by
    have h1 : |A * u| ≤ M * |u| := by rw [abs_mul]; gcongr
    have h2 : |B * u ^ 2| ≤ M * |u| := by
      rw [abs_mul, abs_pow]
      calc |B| * |u| ^ 2 ≤ M * |u| ^ 2 := by gcongr
        _ = M * (|u| * |u|) := by rw [sq]
        _ ≤ M * (|u| * 1) := by gcongr
        _ = M * |u| := by ring
    calc |A * u| + |B * u ^ 2| ≤ 2 * M * |u| := by linarith
      _ < 2 * M * (8 * M)⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp [h8M.ne']; norm_num
  have hy_lt : ‖A * u + B * u ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hy_eball : A * u + B * u ^ 2 ∈ Metric.eball 0 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
    simpa [Real.norm_eq_abs] using hy_lt
  have hbin : HasSum (fun n : ℕ ↦ Ring.choose (-(1 / 2 : ℝ)) n * (A * u + B * u ^ 2) ^ n)
      ((1 + (A * u + B * u ^ 2)) ^ (-(1 / 2 : ℝ))) := by
    have h0 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))).hasSum_sub
      hy_eball
    refine h0.congr_fun fun n ↦ ?_
    simp only [binomialSeries_apply, sub_zero, smul_eq_mul]
    congr 1
    induction n with
    | zero => simp
    | succ n _ => simp [List.ofFn_succ, pow_succ']
  have hsum_k : Summable (fun k : ℕ ↦ invSqrtQuadSeriesCoeff A B k * u ^ k) :=
    (summable_invSqrtQuadSeries hM hA hB hu).of_norm
  refine hsum_k.hasSum_iff_tendsto_nat.mpr ?_
  have hbin_lim := hbin.tendsto_sum_nat
  let term : ℕ → ℕ → ℝ := fun n m ↦
    Ring.choose (-(1 / 2 : ℝ)) n * (Nat.choose n m : ℝ) * A ^ (n - m) * B ^ m * u ^ (n + m)
  have h_diff_tendsto : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, Ring.choose (-(1 / 2 : ℝ)) n * (A * u + B * u ^ 2) ^ n -
      ∑ k ∈ Finset.range N, invSqrtQuadSeriesCoeff A B k * u ^ k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h_bound : ∀ N : ℕ, ‖∑ n ∈ Finset.range N,
        Ring.choose (-(1 / 2 : ℝ)) n * (A * u + B * u ^ 2) ^ n -
        ∑ k ∈ Finset.range N, invSqrtQuadSeriesCoeff A B k * u ^ k‖ ≤
        ∑ n ∈ Finset.Ico (N / 2) N, (1 / 4 : ℝ) ^ n := by
      intro N
      have h_lhs : ∑ n ∈ Finset.range N,
          Ring.choose (-(1 / 2 : ℝ)) n * (A * u + B * u ^ 2) ^ n =
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, if m ≤ n then term n m else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnN : n < N := Finset.mem_range.mp hn
        have hpow : (A * u + B * u ^ 2) ^ n =
            ∑ m ∈ Finset.range (n + 1),
              (Nat.choose n m : ℝ) * A ^ (n - m) * B ^ m * u ^ (n + m) := by
          rw [add_comm (A * u), add_pow]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [mul_pow, mul_pow, ← pow_mul]
          have hpowu : u ^ (2 * m) * u ^ (n - m) = u ^ (n + m) := by
            rw [← pow_add]; congr 1; omega
          calc B ^ m * u ^ (2 * m) * (A ^ (n - m) * u ^ (n - m)) * (Nat.choose n m : ℝ)
              = (Nat.choose n m : ℝ) * A ^ (n - m) * B ^ m * (u ^ (2 * m) * u ^ (n - m)) := by
                  ring
            _ = (Nat.choose n m : ℝ) * A ^ (n - m) * B ^ m * u ^ (n + m) := by rw [hpowu]
        rw [hpow, Finset.mul_sum]
        have hsub_rng : Finset.range (n + 1) ⊆ Finset.range N := Finset.range_mono hnN
        rw [← Finset.sum_subset hsub_rng fun m hm hn' ↦ by
          have hmN : m < N := Finset.mem_range.mp hm
          have hgt : n < m := by
            by_contra hle; exact hn' (Finset.mem_range.mpr (by omega))
          simp [not_le.mpr hgt]]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [hmn, ↓reduceIte, term]; ring
      have h_rhs : ∑ k ∈ Finset.range N, invSqrtQuadSeriesCoeff A B k * u ^ k =
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            if m ≤ n ∧ n + m < N then term n m else 0 := by
        have h_swap : ∑ k ∈ Finset.range N, invSqrtQuadSeriesCoeff A B k * u ^ k =
            ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
              if n ≤ k ∧ k - n ≤ n then term n (k - n) else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkN : k < N := Finset.mem_range.mp hk
          rw [invSqrtQuadSeriesCoeff, Finset.sum_mul]
          have hsub_rng : Finset.range (k + 1) ⊆ Finset.range N := Finset.range_mono hkN
          rw [← Finset.sum_subset hsub_rng fun n _ hn' ↦ by
            have hgt : k < n := by
              by_contra hle; exact hn' (Finset.mem_range.mpr (by omega))
            have hnk : ¬ n ≤ k := not_le.mpr hgt
            simp [hnk]]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          by_cases hk2n : k ≤ 2 * n
          · have hle : n ≤ k ∧ k - n ≤ n := ⟨hnk, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hk2n).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)]
            simp only [term, show n - (k - n) = 2 * n - k by omega,
              show n + (k - n) = k by omega]
          · have hnot : ¬ (n ≤ k ∧ k - n ≤ n) := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ (hk2n h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), zero_mul]
        rw [h_swap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnN : n < N := Finset.mem_range.mp hn
        rw [← Finset.sum_filter (p := fun k ↦ n ≤ k ∧ k - n ≤ n) (f := fun k ↦ term n (k - n)),
          ← Finset.sum_filter (p := fun m ↦ m ≤ n ∧ n + m < N) (f := fun m ↦ term n m)]
        refine (Finset.sum_bij (fun m _ ↦ n + m) ?_ ?_ ?_ ?_).symm
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
          exact ⟨hm.2.2, by omega, by omega⟩
        · intro m₁ _ m₂ _ h; omega
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          refine ⟨k - n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
          · exact ⟨hk.2.2, by omega⟩
          · omega
        · intro m _; simp [term]
      rw [h_lhs, h_rhs, ← Finset.sum_sub_distrib]
      have h_sub_sum : ∑ n ∈ Finset.range N,
          ((∑ m ∈ Finset.range N, if m ≤ n then term n m else 0) -
           ∑ m ∈ Finset.range N, if m ≤ n ∧ n + m < N then term n m else 0) =
          ∑ n ∈ Finset.Ico (N / 2) N,
            ∑ m ∈ Finset.range (n + 1), if N ≤ n + m then term n m else 0 := by
        have h1 : ∀ n ∈ Finset.range N,
            ((∑ m ∈ Finset.range N, if m ≤ n then term n m else 0) -
             ∑ m ∈ Finset.range N, if m ≤ n ∧ n + m < N then term n m else 0) =
            ∑ m ∈ Finset.range (n + 1), if N ≤ n + m then term n m else 0 := by
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          rw [← Finset.sum_sub_distrib]
          have hsub : Finset.range (n + 1) ⊆ Finset.range N := Finset.range_mono hnN
          rw [← Finset.sum_subset hsub fun m hm hm' ↦ by
            have hmN : m < N := Finset.mem_range.mp hm
            have hgt : n < m := by
              by_contra hle; exact hm' (Finset.mem_range.mpr (by omega))
            simp [not_le.mpr hgt]]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          by_cases hnm : n + m < N
          · have hnot : ¬ N ≤ n + m := not_le.mpr hnm
            simp [hmn, hnm, hnot]
          · have hle : N ≤ n + m := not_lt.mp hnm
            simp [hmn, hnm, hle]
        rw [Finset.sum_congr rfl h1]
        have hIco : Finset.Ico (N / 2) N ⊆ Finset.range N := fun n hn ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
        rw [← Finset.sum_subset hIco fun n hn hn' ↦ ?_]
        have hn_lt : n < N / 2 := by
          have hnN := Finset.mem_range.mp hn
          rw [Finset.mem_Ico] at hn'; omega
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hnot : ¬ N ≤ n + m := by omega
        simp [hnot]
      rw [h_sub_sum]
      calc ‖∑ n ∈ Finset.Ico (N / 2) N,
              ∑ m ∈ Finset.range (n + 1), if N ≤ n + m then term n m else 0‖
          ≤ ∑ n ∈ Finset.Ico (N / 2) N,
              ‖∑ m ∈ Finset.range (n + 1), if N ≤ n + m then term n m else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (N / 2) N,
              ∑ m ∈ Finset.range (n + 1),
                ‖if N ≤ n + m then term n m else 0‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (N / 2) N, (1 / 4 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have h2 : ∑ m ∈ Finset.range (n + 1), ‖if N ≤ n + m then term n m else 0‖ ≤
                ∑ m ∈ Finset.range (n + 1), |Ring.choose (-(1 / 2 : ℝ)) n| *
                  ((Nat.choose n m : ℝ) * |A * u| ^ (n - m) * |B * u ^ 2| ^ m) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              split_ifs
              · simp only [term, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
                have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                have hpowu : |u| ^ (n + m) = |u| ^ (n - m) * (|u| ^ 2) ^ m := by
                  rw [← pow_mul, ← pow_add]; congr 1; omega
                rw [hpowu]
                exact le_of_eq (by ring)
              · rw [norm_zero]; positivity
            calc ∑ m ∈ Finset.range (n + 1), ‖if N ≤ n + m then term n m else 0‖
                ≤ ∑ m ∈ Finset.range (n + 1), |Ring.choose (-(1 / 2 : ℝ)) n| *
                    ((Nat.choose n m : ℝ) * |A * u| ^ (n - m) * |B * u ^ 2| ^ m) := h2
              _ = |Ring.choose (-(1 / 2 : ℝ)) n| * (|A * u| + |B * u ^ 2|) ^ n := by
                  rw [← Finset.mul_sum, add_comm (|A * u|), add_pow]
                  refine congrArg (_ * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
                  ring
              _ ≤ 1 * (1 / 4 : ℝ) ^ n := by
                  gcongr
                  exact abs_ring_choose_neg_half_le_one n
              _ = (1 / 4 : ℝ) ^ n := one_mul _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h_bound ?_
    have h_ico_le : ∀ N : ℕ, ∑ n ∈ Finset.Ico (N / 2) N, (1 / 4 : ℝ) ^ n ≤
        (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N / 2) := by
      intro N
      have hshift : ∑ n ∈ Finset.Ico (N / 2) N, (1 / 4 : ℝ) ^ n ≤
          ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + N / 2) := by
        have h1 : ∑ n ∈ Finset.Ico (N / 2) N, (1 / 4 : ℝ) ^ n =
            ∑ m ∈ Finset.range (N - N / 2), (1 / 4 : ℝ) ^ (m + N / 2) := by
          refine Finset.sum_bij (fun n _ ↦ n - N / 2) ?_ ?_ ?_ ?_
          · intro n hn; rw [Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega)
          · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Ico] at hn₁ hn₂; omega
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨m + N / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn; rw [Finset.mem_Ico] at hn; rw [Nat.sub_add_cancel hn.1]
        rw [h1]
        have hsum : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + N / 2)) := by
          simp_rw [pow_add]
          exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
        exact hsum.sum_le_tsum (Finset.range _) fun m _ ↦ by positivity
      have htsum : ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + N / 2) =
          (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N / 2) := by
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        norm_num
      exact hshift.trans_eq htsum
    have hpow_lim : Tendsto (fun N : ℕ ↦ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N / 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hdiv : Tendsto (fun N : ℕ ↦ N / 2) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
      simpa using (tendsto_const_nhds.mul (h0.comp hdiv))
    exact squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) h_ico_le hpow_lim
  have hcomb := hbin_lim.sub h_diff_tendsto
  simpa using hcomb

/-! ### 2. Analyticity at Infinity of Parametric Inverse-Square-Root Integrals -/

/-- Analyticity at infinity of a parametric inverse-square-root integral
$f(t) = \int_K \rho(q)\, ((t - c(q))^2 + s(q))^{-1/2}\,d\mu(q)$ for $|t|$ large, given smoothness
on $W^c$ and boundedness of $c, s \ge 0$ on the measurable set $K$. -/
theorem isAnalyticAtInfinity_integral_inv_sqrt_quad
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : Set α} (hK_meas : MeasurableSet K)
    {W : Set ℝ} {ρ c sSq : α → ℝ} {f : ℝ → ℝ}
    (hW_cl : IsClosed W) (hW_bd : Bornology.IsBounded W)
    (hf_smooth : ContDiffOn ℝ ∞ f Wᶜ)
    (hρ_int : IntegrableOn ρ K μ)
    (hc_meas : AEStronglyMeasurable c (μ.restrict K))
    (hs_meas : AEStronglyMeasurable sSq (μ.restrict K))
    (hc_bdd : ∃ M₁ : ℝ, ∀ q ∈ K, |c q| ≤ M₁)
    (hs_nonneg : ∀ q ∈ K, 0 ≤ sSq q)
    (hs_bdd : ∃ M₂ : ℝ, ∀ q ∈ K, sSq q ≤ M₂)
    (hf_eq : ∃ R₀ : ℝ, ∀ t : ℝ, R₀ < |t| →
      f t = ∫ q in K, ρ q * ((t - c q) ^ 2 + sSq q) ^ (-(1 / 2 : ℝ)) ∂μ) :
    IsAnalyticAtInfinity W f := by
  obtain ⟨M₁, hM₁⟩ := hc_bdd
  obtain ⟨M₂, hM₂⟩ := hs_bdd
  obtain ⟨R₀, hf_eq⟩ := hf_eq
  let M : ℝ := max (2 * max M₁ 0) ((max M₁ 0) ^ 2 + max M₂ 0) + 1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ max (2 * max M₁ 0) ((max M₁ 0) ^ 2 + max M₂ 0) :=
      le_max_of_le_left (mul_nonneg zero_le_two (le_max_right _ _))
    linarith
  have hA_bdd : ∀ q ∈ K, |-2 * c q| ≤ M := fun q hq ↦ by
    rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
    have hq1 : |c q| ≤ max M₁ 0 := (hM₁ q hq).trans (le_max_left _ _)
    have h1 : 2 * |c q| ≤ 2 * max M₁ 0 := mul_le_mul_of_nonneg_left hq1 zero_le_two
    exact h1.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hB_bdd : ∀ q ∈ K, |c q ^ 2 + sSq q| ≤ M := fun q hq ↦ by
    have hq1 : |c q| ≤ max M₁ 0 := (hM₁ q hq).trans (le_max_left _ _)
    have hq2 : sSq q ≤ max M₂ 0 := (hM₂ q hq).trans (le_max_left _ _)
    have hnn : 0 ≤ c q ^ 2 + sSq q := add_nonneg (sq_nonneg _) (hs_nonneg q hq)
    rw [abs_of_nonneg hnn]
    have hsq : c q ^ 2 ≤ (max M₁ 0) ^ 2 := by
      rw [← sq_abs (c q)]
      exact pow_le_pow_left₀ (abs_nonneg _) hq1 2
    linarith [le_max_right (2 * max M₁ 0) ((max M₁ 0) ^ 2 + max M₂ 0)]
  let Ccoeff : ℕ → α → ℝ := fun k q ↦
    invSqrtQuadSeriesCoeff (-2 * c q) (c q ^ 2 + sSq q) k
  have hC_meas : ∀ k : ℕ, AEStronglyMeasurable (Ccoeff k) (μ.restrict K) := fun k ↦ by
    simp only [Ccoeff, invSqrtQuadSeriesCoeff]
    refine Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ ?_
    split_ifs
    · have h1 : AEStronglyMeasurable (fun q ↦ (-2 * c q) ^ (2 * n - k)) (μ.restrict K) :=
        (hc_meas.const_mul (-2)).pow (2 * n - k)
      have h2 : AEStronglyMeasurable (fun q ↦ (c q ^ 2 + sSq q) ^ (k - n)) (μ.restrict K) :=
        ((hc_meas.pow 2).add hs_meas).pow (k - n)
      exact (h1.const_mul _).mul h2
    · exact aestronglyMeasurable_const
  have hC_int : ∀ k : ℕ, IntegrableOn (fun q ↦ ρ q * Ccoeff k q) K μ := fun k ↦ by
    refine Integrable.mono' (hρ_int.norm.mul_const ((4 * M) ^ k))
      (hρ_int.aestronglyMeasurable.mul (hC_meas k)) ?_
    filter_upwards [ae_restrict_mem hK_meas] with q hq
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    gcongr
    exact abs_invSqrtQuadSeriesCoeff_le hM1 (hA_bdd q hq) (hB_bdd q hq) k
  let a : ℕ → ℝ := fun k ↦ ∫ q in K, ρ q * Ccoeff (k - 1) q ∂μ
  let b : ℕ → ℝ := fun k ↦ -a k
  let R₁ : ℝ := max (max R₀ 0) (8 * M)
  let ε : ℝ := min (8 * M)⁻¹ (R₁ + 1)⁻¹
  have hε_pos : 0 < ε := lt_min (inv_pos.mpr (by positivity)) (inv_pos.mpr (by positivity))
  have hseries : ∀ x : ℝ, 0 < |x| → |x| < ε →
      Summable (fun n : ℕ ↦ ‖a (n + 1) * x ^ (n + 1)‖) ∧
      Summable (fun n : ℕ ↦ ‖b (n + 1) * x ^ (n + 1)‖) ∧
      f x⁻¹ = (if 0 < x then 1 else -1) * ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
    intro x hx_pos hx_lt
    have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
    have hx_8M : |x| < (8 * M)⁻¹ := hx_lt.trans_le (min_le_left _ _)
    have hx_R1 : |x| < (R₁ + 1)⁻¹ := hx_lt.trans_le (min_le_right _ _)
    have hx_inv_gt : R₀ < |x⁻¹| := by
      have h1 : R₁ + 1 < |x|⁻¹ := (lt_inv_comm₀ hx_pos (by positivity)).mp hx_R1
      rw [abs_inv]
      linarith [le_max_left R₀ 0, le_max_left (max R₀ 0) (8 * M)]
    have ha_norm : ∀ n : ℕ, ‖a (n + 1) * x ^ (n + 1)‖ ≤
        (∫ q in K, ‖ρ q‖ ∂μ) * |x| * (4 * M * |x|) ^ n := by
      intro n
      have h_int_bnd : |a (n + 1)| ≤ (∫ q in K, ‖ρ q‖ ∂μ) * (4 * M) ^ n := by
        dsimp [a]
        calc |∫ q in K, ρ q * Ccoeff n q ∂μ|
            = ‖∫ q in K, ρ q * Ccoeff n q ∂μ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ q in K, ‖ρ q * Ccoeff n q‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ q in K, ‖ρ q‖ * (4 * M) ^ n ∂μ := by
              refine integral_mono_ae (hC_int n).norm (hρ_int.norm.mul_const _) ?_
              filter_upwards [ae_restrict_mem hK_meas] with q hq
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              gcongr
              exact abs_invSqrtQuadSeriesCoeff_le hM1 (hA_bdd q hq) (hB_bdd q hq) n
          _ = (∫ q in K, ‖ρ q‖ ∂μ) * (4 * M) ^ n := integral_mul_const _ _
      rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ, mul_pow]
      calc |a (n + 1)| * (|x| ^ n * |x|)
          ≤ ((∫ q in K, ‖ρ q‖ ∂μ) * (4 * M) ^ n) * (|x| ^ n * |x|) := by gcongr
        _ = (∫ q in K, ‖ρ q‖ ∂μ) * |x| * ((4 * M) ^ n * |x| ^ n) := by ring
    have hq_lt : 4 * M * |x| < 1 / 2 := by
      have h8M : (0 : ℝ) < 8 * M := by positivity
      calc 4 * M * |x| < 4 * M * (8 * M)⁻¹ := by gcongr
        _ = 1 / 2 := by field_simp [h8M.ne']; norm_num
    have hsum_geom : Summable (fun n : ℕ ↦ (∫ q in K, ‖ρ q‖ ∂μ) * |x| * (4 * M * |x|) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    have hsum_a : Summable (fun n : ℕ ↦ ‖a (n + 1) * x ^ (n + 1)‖) :=
      hsum_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_norm
    have hsum_b : Summable (fun n : ℕ ↦ ‖b (n + 1) * x ^ (n + 1)‖) := by
      refine hsum_a.congr fun n ↦ ?_
      simp [b]
    refine ⟨hsum_a, hsum_b, ?_⟩
    rw [hf_eq x⁻¹ hx_inv_gt]
    let sgn : ℝ := if 0 < x then 1 else -1
    have hsgn : |x| = sgn * x := by
      rcases lt_or_gt_of_ne hx_ne with hneg | hpos
      · simp [sgn, abs_of_neg hneg, not_lt.mpr hneg.le]
      · simp [sgn, abs_of_pos hpos, hpos]
    let term : ℕ → α → ℝ := fun n q ↦ (ρ q * Ccoeff n q) * x ^ (n + 1)
    have hterm_int : ∀ n : ℕ, Integrable (term n) (μ.restrict K) := fun n ↦
      (hC_int n).mul_const _
    have hterm_sum_le : Summable (fun n : ℕ ↦ ∫ q in K, ‖term n q‖ ∂μ) := by
      refine hsum_geom.of_nonneg_of_le
        (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      calc ∫ q in K, ‖term n q‖ ∂μ
          ≤ ∫ q in K, ‖ρ q‖ * (4 * M) ^ n * |x| ^ (n + 1) ∂μ := by
            refine integral_mono_ae (hterm_int n).norm
              ((hρ_int.norm.mul_const _).mul_const _) ?_
            filter_upwards [ae_restrict_mem hK_meas] with q hq
            simp only [term, Real.norm_eq_abs, abs_mul, abs_pow]
            gcongr
            exact abs_invSqrtQuadSeriesCoeff_le hM1 (hA_bdd q hq) (hB_bdd q hq) n
        _ = (∫ q in K, ‖ρ q‖ ∂μ) * ((4 * M) ^ n * |x| ^ (n + 1)) := by
            simp_rw [mul_assoc]
            exact integral_mul_const _ _
        _ = (∫ q in K, ‖ρ q‖ ∂μ) * |x| * (4 * M * |x|) ^ n := by
            rw [pow_succ, mul_pow]; ring_nf
    have h_ae : ∀ᵐ q ∂(μ.restrict K),
        ρ q * ((x⁻¹ - c q) ^ 2 + sSq q) ^ (-(1 / 2 : ℝ)) =
          sgn * ∑' n : ℕ, term n q := by
      filter_upwards [ae_restrict_mem hK_meas] with q hq
      have hx1 : |x| ≤ 1 := hx_8M.le.trans (inv_le_one_of_one_le₀ (by linarith))
      have hD_small : |(-2 * c q) * x + (c q ^ 2 + sSq q) * x ^ 2| < 1 / 4 := by
        have h1 : |(-2 * c q) * x| ≤ M * |x| := by rw [abs_mul]; gcongr; exact hA_bdd q hq
        have h2 : |(c q ^ 2 + sSq q) * x ^ 2| ≤ M * |x| := by
          rw [abs_mul, abs_pow]
          calc |c q ^ 2 + sSq q| * |x| ^ 2 ≤ M * |x| ^ 2 := by gcongr; exact hB_bdd q hq
            _ = M * (|x| * |x|) := by rw [sq]
            _ ≤ M * (|x| * 1) := by gcongr
            _ = M * |x| := by ring
        have h8M : (0 : ℝ) < 8 * M := by positivity
        calc |(-2 * c q) * x + (c q ^ 2 + sSq q) * x ^ 2|
            ≤ |(-2 * c q) * x| + |(c q ^ 2 + sSq q) * x ^ 2| := abs_add_le _ _
          _ ≤ 2 * M * |x| := by linarith
          _ < 2 * M * (8 * M)⁻¹ := by gcongr
          _ = 1 / 4 := by field_simp [h8M.ne']; norm_num
      have hD_pos : 0 < 1 + ((-2 * c q) * x + (c q ^ 2 + sSq q) * x ^ 2) := by
        linarith [(abs_lt.mp hD_small).1]
      have h_quad : (x⁻¹ - c q) ^ 2 + sSq q =
          (x ^ 2)⁻¹ * (1 + ((-2 * c q) * x + (c q ^ 2 + sSq q) * x ^ 2)) := by
        field_simp [hx_ne]; ring
      have h_inv_sq : ((x ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) = |x| := by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [← sq_abs x, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
        norm_num
      have h_series_q :=
        (hasSum_inv_sqrt_quad hM1 (hA_bdd q hq) (hB_bdd q hq) hx_8M).tsum_eq
      rw [h_quad, Real.mul_rpow (by positivity) hD_pos.le, h_inv_sq, hsgn, ← h_series_q]
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [term, Ccoeff]
      rw [pow_succ]; ring
    calc ∫ q in K, ρ q * ((x⁻¹ - c q) ^ 2 + sSq q) ^ (-(1 / 2 : ℝ)) ∂μ
        = ∫ q in K, sgn * ∑' n : ℕ, term n q ∂μ := integral_congr_ae h_ae
      _ = sgn * ∫ q in K, ∑' n : ℕ, term n q ∂μ := integral_const_mul _ _
      _ = sgn * ∑' n : ℕ, ∫ q in K, term n q ∂μ := by
          congr 1
          exact (integral_tsum_of_summable_integral_norm hterm_int hterm_sum_le).symm
      _ = sgn * ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
          congr 1
          refine tsum_congr fun n ↦ ?_
          simp only [term, a, Nat.add_sub_cancel]
          exact integral_mul_const _ _
  refine IsAnalyticAtInfinity.of_powerSeries hW_cl hW_bd hf_smooth hε_pos a
    (fun x hx ↦ (hseries x (by rw [abs_of_pos hx.1]; exact hx.1)
      (by rw [abs_of_pos hx.1]; exact hx.2)).1)
    (fun x hx ↦ by
      have h3 := (hseries x (by rw [abs_of_pos hx.1]; exact hx.1)
        (by rw [abs_of_pos hx.1]; exact hx.2)).2.2
      simpa [hx.1] using h3)
    hε_pos b
    (fun x hx ↦ (hseries x (by rw [abs_of_neg hx.2]; exact neg_pos.mpr hx.2)
      (by rw [abs_of_neg hx.2]; linarith [hx.1])).2.1)
    (fun x hx ↦ by
      have h3 := (hseries x (by rw [abs_of_neg hx.2]; exact neg_pos.mpr hx.2)
        (by rw [abs_of_neg hx.2]; linarith [hx.1])).2.2
      have hneg : ¬ 0 < x := not_lt.mpr hx.2.le
      rw [h3, ite_eq_right_iff.mpr (fun h ↦ (hneg h).elim), neg_one_mul, ← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      simp [b, neg_mul])

/-- Analyticity at infinity of $t \mapsto ((t - c)^2 + s)^{-1/2}$ on $W^c$ when $s \ge 0$ and
$t \mapsto ((t - c)^2 + s)^{-1/2}$ is smooth on $W^c$. -/
theorem isAnalyticAtInfinity_inv_sqrt_sq_add_const {W : Set ℝ} {c s : ℝ}
    (hW_cl : IsClosed W) (hW_bd : Bornology.IsBounded W) (hs : 0 ≤ s)
    (hf_smooth : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((t - c) ^ 2 + s) ^ (-(1 / 2 : ℝ))) Wᶜ) :
    IsAnalyticAtInfinity W (fun t : ℝ ↦ ((t - c) ^ 2 + s) ^ (-(1 / 2 : ℝ))) := by
  refine isAnalyticAtInfinity_integral_inv_sqrt_quad (μ := Measure.dirac ())
    (K := {()}) (measurableSet_singleton ()) (ρ := fun _ ↦ (1 : ℝ))
    (c := fun _ ↦ c) (sSq := fun _ ↦ s) hW_cl hW_bd hf_smooth
    (integrableOn_const (by simp) (by simp))
    aestronglyMeasurable_const aestronglyMeasurable_const ⟨|c|, fun _ _ ↦ le_rfl⟩
    (fun _ _ ↦ hs) ⟨s, fun _ _ ↦ le_rfl⟩ ⟨0, fun t _ ↦ ?_⟩
  simp

end Papers.arxiv_2403_09584
