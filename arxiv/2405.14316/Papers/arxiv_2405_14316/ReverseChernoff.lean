module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse Chernoff Anti-Concentration Bound

Unconditional Lean 4 proof of Lemma 5 (`lem:reverse-chernoff`, `main.tex:214-220`) from Caragiannis
and Homrighausen, *"Estimating the Expected Social Welfare and Cost of Random Serial Dictatorship"*
(`arXiv:2405.14316`), extended to all `η ∈ (0, 1]` as required in the proof of Theorem 3
(`thm:sw_rsd_lower_bound`, `main.tex:336-350`).

## Main results

* `Papers.arxiv_2405_14316.reverse_chernoff_bound_extended`: anti-concentration bound
  `Pr[(1/k) ∑ Xᵢ ≥ (1 + η) p] ≥ exp(-9 η² p k)` for i.i.d. `Bernoulli(p)` variables with
  `p ∈ (0, 1/2]`, `η ∈ (0, 1]`, and `η² p k ≥ 3`.
* `Papers.arxiv_2405_14316.reverse_chernoff_bound`: exact statement of `lem:reverse-chernoff`
  (`η ∈ (0, 1/2]`).
-/

public section

namespace Papers.arxiv_2405_14316

open Finset MeasureTheory ProbabilityTheory

/-! ### Elementary Logarithmic and Binomial Identities -/

private lemma log_one_add_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (2 + u) / (2 * (1 + u)) := by
  let f : ℝ → ℝ := fun t ↦ t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt f (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx0
    have hnum : HasDerivAt (fun t : ℝ ↦ t * (2 + t)) (1 * (2 + x) + x * 1) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_id x).const_add 2)
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) (2 * 1) x :=
      ((hasDerivAt_id x).const_add 1).const_mul 2
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (2 + t) / (2 * (1 + t)))
        (((1 * (2 + x) + x * 1) * (2 * (1 + x)) - x * (2 + x) * (2 * 1)) /
          (2 * (1 + x)) ^ 2) x :=
      hnum.div hden (by linarith)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log (by simp; linarith)
    have hsub := h1.sub h2
    have halg : ((1 * (2 + x) + x * 1) * (2 * (1 + x)) - x * (2 + x) * (2 * 1)) /
        (2 * (1 + x)) ^ 2 - 1 / (1 + x) = x ^ 2 / (2 * (1 + x) ^ 2) := by
      field_simp
      ring
    rwa [halg] at hsub
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
        have hx0 : (0 : ℝ) ≤ x := hx
        linarith
      · refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
        have hx0 : (0 : ℝ) ≤ x := hx
        linarith
    · intro x hx
      have hx0 : (0 : ℝ) < x := by simpa using hx
      exact (hderiv x hx0).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : (0 : ℝ) < x := by simpa using hx
      rw [(hderiv x hx0).deriv]
      positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hf0] at hle
  linarith

private lemma nat_succ_mul_choose (k j : ℕ) :
    (k + 1) * k.choose j = (k + 1).choose (j + 1) * (j + 1) := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [Nat.choose]
  | succ k ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hch1 : (k + 1).choose (j + 1) = k.choose j + k.choose (j + 1) :=
        Nat.choose_succ_succ k j
      have hch2 : (k + 2).choose (j + 2) = (k + 1).choose (j + 1) + (k + 1).choose (j + 2) :=
        Nat.choose_succ_succ (k + 1) (j + 1)
      have h1 := ih j
      have h2 := ih (j + 1)
      calc (k + 2) * (k + 1).choose (j + 1)
          = (k + 1) * (k.choose j + k.choose (j + 1)) + (k + 1).choose (j + 1) := by
            rw [← hch1]; ring
        _ = (k + 1) * k.choose j + (k + 1) * k.choose (j + 1) + (k + 1).choose (j + 1) := by ring
        _ = (k + 1).choose (j + 1) * (j + 1) + (k + 1).choose (j + 2) * (j + 2) +
              (k + 1).choose (j + 1) := by rw [h1, h2]
        _ = ((k + 1).choose (j + 1) + (k + 1).choose (j + 2)) * (j + 2) := by ring
        _ = (k + 2).choose (j + 2) * (j + 2) := by rw [hch2]

private def binomPMF (k : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)

private lemma binomPMF_nonneg {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : ℕ) :
    0 ≤ binomPMF k q j := by
  unfold binomPMF
  have : 0 ≤ 1 - q := by linarith
  positivity

private lemma sum_binomPMF (k : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (k + 1), binomPMF k q j = 1 := by
  have h := add_pow q (1 - q) k
  simp only [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold binomPMF
  ring

private lemma sum_mul_binomPMF (k : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (j : ℝ) * binomPMF k q j = k * q := by
  cases k with
  | zero => simp [binomPMF]
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ((j + 1 : ℕ) : ℝ) * binomPMF (k + 1) q (j + 1) =
          ((k + 1 : ℕ) : ℝ) * q * binomPMF k q j := by
      intro j hj
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      unfold binomPMF
      have hch : ((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
        exact_mod_cast (nat_succ_mul_choose k j).symm
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * (((k + 1).choose (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (k - j))
          = (((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              (q ^ j * q * (1 - q) ^ (k - j)) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) * (q ^ j * q * (1 - q) ^ (k - j)) := by rw [hch]
        _ = ((k + 1 : ℕ) : ℝ) * q * ((k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomPMF, mul_one]

private lemma sum_mul_sub_one_binomPMF (k : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (j : ℝ) * ((j : ℝ) - 1) * binomPMF k q j =
      (k : ℝ) * ((k : ℝ) - 1) * q ^ 2 := by
  cases k with
  | zero => simp [binomPMF]
  | succ k =>
    cases k with
    | zero =>
      simp [Finset.sum_range_succ, binomPMF]
    | succ k =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * binomPMF (k + 2) q 0 = 0 := by simp
      have h1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * binomPMF (k + 2) q 1 = 0 := by
        norm_num
      rw [h0, h1, add_zero, add_zero]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * binomPMF (k + 2) q (j + 2) =
            ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * q ^ 2 * binomPMF k q j := by
        intro j _
        unfold binomPMF
        have hch1 : (k + 2) * (k + 1).choose (j + 1) = (k + 2).choose (j + 2) * (j + 2) :=
          nat_succ_mul_choose (k + 1) (j + 1)
        have hch2 : (k + 1) * k.choose j = (k + 1).choose (j + 1) * (j + 1) :=
          nat_succ_mul_choose k j
        have hch : ((k + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
          have hnat : (k + 2).choose (j + 2) * (j + 2) * (j + 1) =
              (k + 2) * (k + 1) * k.choose j := by
            calc (k + 2).choose (j + 2) * (j + 2) * (j + 1)
                = (k + 2) * ((k + 1).choose (j + 1) * (j + 1)) := by rw [← hch1]; ring
              _ = (k + 2) * ((k + 1) * k.choose j) := by rw [← hch2]
              _ = (k + 2) * (k + 1) * k.choose j := by ring
          exact_mod_cast hnat
        have hsub : k + 2 - (j + 2) = k - j := by omega
        have hj1 : (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        have hk1 : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsub, hj1, hk1, pow_add]
        calc ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
              (((k + 2).choose (j + 2) : ℝ) * (q ^ j * q ^ 2) * (1 - q) ^ (k - j))
            = (((k + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                (q ^ j * q ^ 2 * (1 - q) ^ (k - j)) := by ring
          _ = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) *
                (q ^ j * q ^ 2 * (1 - q) ^ (k - j)) := by rw [hch]
          _ = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * q ^ 2 *
                ((k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomPMF, mul_one]

private lemma sum_sq_sub_mean_binomPMF (k : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - k * q) ^ 2 * binomPMF k q j = k * q * (1 - q) := by
  have hexp : ∀ j : ℕ, ((j : ℝ) - k * q) ^ 2 * binomPMF k q j =
      (j : ℝ) * ((j : ℝ) - 1) * binomPMF k q j +
        (1 - 2 * k * q) * ((j : ℝ) * binomPMF k q j) +
        (k * q) ^ 2 * binomPMF k q j := fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_mul_sub_one_binomPMF, sum_mul_binomPMF, sum_binomPMF]
  ring

/-! ### Discrete Cantelli Bounds and Exponential Tilting -/

private lemma binom_cantelli_upper {k : ℕ} {q d : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ d ≤ (j : ℝ) - k * q), binomPMF k q j ≤
      (k * q * (1 - q)) / (k * q * (1 - q) + d ^ 2) := by
  set v := (k : ℝ) * q * (1 - q)
  have hv0 : 0 ≤ v := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  set u := v / d
  have hu0 : 0 ≤ u := div_nonneg hv0 hd.le
  have hdu : 0 < d + u := by linarith
  have hsum :
      ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - k * q + u) ^ 2 * binomPMF k q j = v + u ^ 2 := by
    have hexp : ∀ j : ℕ, ((j : ℝ) - k * q + u) ^ 2 * binomPMF k q j =
        ((j : ℝ) - k * q) ^ 2 * binomPMF k q j +
          (2 * u) * ((j : ℝ) * binomPMF k q j) +
          (u ^ 2 - 2 * u * (k * q)) * binomPMF k q j := fun j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_sq_sub_mean_binomPMF, sum_mul_binomPMF, sum_binomPMF]
    ring
  have hmul : (d + u) ^ 2 *
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ d ≤ (j : ℝ) - k * q), binomPMF k q j ≤
      v + u ^ 2 := by
    rw [Finset.mul_sum, ← hsum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ ↦ mul_nonneg (sq_nonneg _) (binomPMF_nonneg hq0 hq1 j))
    have hjd : d ≤ (j : ℝ) - k * q := (Finset.mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdu.le (by linarith) 2)
      (binomPMF_nonneg hq0 hq1 j)
  have hdiv := (le_div_iff₀' (sq_pos_of_pos hdu)).mpr hmul
  have halg : (v + u ^ 2) / (d + u) ^ 2 = v / (v + d ^ 2) := by
    have h1 : d + u ≠ 0 := hdu.ne'
    have h2 : v + d ^ 2 ≠ 0 := by positivity
    dsimp only [u] at h1 ⊢
    field_simp
    ring
  rwa [halg] at hdiv

private lemma binom_cantelli_lower {k : ℕ} {q d : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ d ≤ k * q - (j : ℝ)), binomPMF k q j ≤
      (k * q * (1 - q)) / (k * q * (1 - q) + d ^ 2) := by
  set v := (k : ℝ) * q * (1 - q)
  have hv0 : 0 ≤ v := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  set u := v / d
  have hu0 : 0 ≤ u := div_nonneg hv0 hd.le
  have hdu : 0 < d + u := by linarith
  have hsum :
      ∑ j ∈ Finset.range (k + 1), (k * q - (j : ℝ) + u) ^ 2 * binomPMF k q j = v + u ^ 2 := by
    have hexp : ∀ j : ℕ, (k * q - (j : ℝ) + u) ^ 2 * binomPMF k q j =
        ((j : ℝ) - k * q) ^ 2 * binomPMF k q j -
          (2 * u) * ((j : ℝ) * binomPMF k q j) +
          (u ^ 2 + 2 * u * (k * q)) * binomPMF k q j := fun j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_sq_sub_mean_binomPMF, sum_mul_binomPMF, sum_binomPMF]
    ring
  have hmul : (d + u) ^ 2 *
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ d ≤ k * q - (j : ℝ)), binomPMF k q j ≤
      v + u ^ 2 := by
    rw [Finset.mul_sum, ← hsum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ ↦ mul_nonneg (sq_nonneg _) (binomPMF_nonneg hq0 hq1 j))
    have hjd : d ≤ k * q - (j : ℝ) := (Finset.mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdu.le (by linarith) 2)
      (binomPMF_nonneg hq0 hq1 j)
  have hdiv := (le_div_iff₀' (sq_pos_of_pos hdu)).mpr hmul
  have halg : (v + u ^ 2) / (d + u) ^ 2 = v / (v + d ^ 2) := by
    have h1 : d + u ≠ 0 := hdu.ne'
    have h2 : v + d ^ 2 ≠ 0 := by positivity
    dsimp only [u] at h1 ⊢
    field_simp
    ring
  rwa [halg] at hdiv

private lemma binomPMF_ratio_eq {k j : ℕ} {p q : ℝ} (hjk : j ≤ k)
    (hq0 : 0 < q) (h1p : 0 < 1 - p) (hq1 : 0 < 1 - q) :
    binomPMF k p j =
      binomPMF k q j * (p * (1 - q) / (q * (1 - p))) ^ j * ((1 - p) / (1 - q)) ^ k := by
  unfold binomPMF
  have hkj : (1 - q) ^ j * (1 - q) ^ (k - j) = (1 - q) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  have h1pj : (1 - p) ^ (k - j) * (1 - p) ^ j = (1 - p) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  have hqne : q ^ j ≠ 0 := (pow_pos hq0 j).ne'
  have h1pne : (1 - p) ^ j ≠ 0 := (pow_pos h1p j).ne'
  have h1qne : (1 - q) ^ k ≠ 0 := (pow_pos hq1 k).ne'
  rw [div_pow, mul_pow, mul_pow, div_pow]
  field_simp [hqne, h1pne, h1qne]
  rw [← hkj, ← h1pj]
  ring

private lemma binom_tilt_core {k : ℕ} {p η a b : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hη0 : 0 < η) (hk3 : 3 ≤ η ^ 2 * p * k)
    (ha1 : 1 < a) (hab : a < b)
    (hq_lt : (1 + a * η) * p < 1)
    (hpmid : 1 / 16 ≤ 1 -
      ((1 + a * η) * (1 - (1 + a * η) * p) / (3 * (a - 1) ^ 2)) /
        (1 + (1 + a * η) * (1 - (1 + a * η) * p) / (3 * (a - 1) ^ 2)) -
      (if (1 + b * η) * p < 1 then
        ((1 + a * η) * (1 - (1 + a * η) * p) / (3 * (b - a) ^ 2)) /
          (1 + (1 + a * η) * (1 - (1 + a * η) * p) / (3 * (b - a) ^ 2))
      else 0))
    (hlr : min ((1 + b * η) * p) 1 * (a * η * (2 + a * η) / (2 * (1 + a * η))) +
      (min ((1 + b * η) * p) 1 - 1) * (2 * a * η * p / (2 - 2 * p - a * η * p)) ≤
      8 * η ^ 2 * p) :
    Real.exp (-9 * η ^ 2 * p * k) ≤
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (1 + η) * p * k ≤ (j : ℝ)),
        binomPMF k p j := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set q := (1 + a * η) * p
  have hq0 : 0 < q := by positivity
  have hq1 : 0 < 1 - q := by linarith
  have hp_lt_q : p < q := by
    have hpos : 0 < a * η * p := by positivity
    dsimp only [q]
    linarith
  have hk_pos : (0 : ℝ) < k := by
    by_contra hle
    push Not at hle
    have hk0 : (k : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg k)
    rw [hk0, mul_zero] at hk3
    linarith
  set m2k := min ((1 + b * η) * p) 1
  set mid := (Finset.range (k + 1)).filter
    (fun j : ℕ ↦ (1 + η) * p * k ≤ (j : ℝ) ∧ (j : ℝ) ≤ m2k * k)
  set low := (Finset.range (k + 1)).filter (fun j : ℕ ↦ (j : ℝ) < (1 + η) * p * k)
  set high := (Finset.range (k + 1)).filter (fun j : ℕ ↦ m2k * k < (j : ℝ))
  have hmid_sub :
      mid ⊆ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (1 + η) * p * k ≤ (j : ℝ)) := by
    intro j hj
    simp only [mid, Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1⟩
  have hcover : 1 ≤ (∑ j ∈ low, binomPMF k q j) + (∑ j ∈ mid, binomPMF k q j) +
      (∑ j ∈ high, binomPMF k q j) := by
    rw [← sum_binomPMF k q]
    have hdmh : Disjoint mid high := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mid, high, Finset.mem_filter] at hj1 hj2
      linarith [hj1.2.2, hj2.2]
    have hdlmh : Disjoint low (mid ∪ high) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [low, mid, high, Finset.mem_union, Finset.mem_filter] at hj1 hj2
      rcases hj2 with hj2 | hj2
      · linarith [hj1.2, hj2.2.1]
      · have hle : (1 + η) * p ≤ m2k := by
          refine le_min ?_ ?_
          · nlinarith
          · have : (1 + η) * p ≤ (1 + a * η) * p := by nlinarith
            linarith
        nlinarith [hj1.2, hj2.2]
    have hsub : Finset.range (k + 1) ⊆ low ∪ (mid ∪ high) := by
      intro j hj
      simp only [low, mid, high, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : (j : ℝ) < (1 + η) * p * k
      · exact Or.inl ⟨hj, h1⟩
      · by_cases h2 : (j : ℝ) ≤ m2k * k
        · exact Or.inr (Or.inl ⟨hj, le_of_not_gt h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hj, lt_of_not_ge h2⟩)
    calc ∑ j ∈ Finset.range (k + 1), binomPMF k q j
        ≤ ∑ j ∈ low ∪ (mid ∪ high), binomPMF k q j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ ↦ binomPMF_nonneg hq0.le hq_lt.le j)
      _ = (∑ j ∈ low, binomPMF k q j) + (∑ j ∈ mid ∪ high, binomPMF k q j) :=
          Finset.sum_union hdlmh
      _ = (∑ j ∈ low, binomPMF k q j) +
            ((∑ j ∈ mid, binomPMF k q j) + (∑ j ∈ high, binomPMF k q j)) := by
          rw [Finset.sum_union hdmh]
      _ = _ := by ring
  have hmono_frac : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
    intro x y hx hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlow_le : ∑ j ∈ low, binomPMF k q j ≤
      ((1 + a * η) * (1 - q) / (3 * (a - 1) ^ 2)) /
        (1 + (1 + a * η) * (1 - q) / (3 * (a - 1) ^ 2)) := by
    set d1 := (a - 1) * η * p * k
    have hd1 : 0 < d1 := by
      have : 0 < a - 1 := by linarith
      positivity
    have hsub : low ⊆ (Finset.range (k + 1)).filter (fun j : ℕ ↦ d1 ≤ k * q - (j : ℝ)) := by
      intro j hj
      simp only [low, Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      dsimp only [d1, q]
      linarith [hj.2]
    have hc := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ binomPMF_nonneg hq0.le hq_lt.le j)).trans
      (binom_cantelli_lower hq0.le hq_lt.le hd1)
    set u1 := (k * q * (1 - q)) / d1 ^ 2
    have hu1_eq : (k * q * (1 - q)) / (k * q * (1 - q) + d1 ^ 2) = u1 / (1 + u1) := by
      have hd1_sq : d1 ^ 2 ≠ 0 := (sq_pos_of_pos hd1).ne'
      have hden : k * q * (1 - q) + d1 ^ 2 ≠ 0 := by positivity
      dsimp only [u1]
      field_simp
      ring
    have hu1_le : u1 ≤ (1 + a * η) * (1 - q) / (3 * (a - 1) ^ 2) := by
      have hu1_simp : u1 = (1 + a * η) * (1 - q) / ((η ^ 2 * p * k) * (a - 1) ^ 2) := by
        have : p ≠ 0 := hp0.ne'
        have : η ≠ 0 := hη0.ne'
        have : (k : ℝ) ≠ 0 := hk_pos.ne'
        have : a - 1 ≠ 0 := by linarith
        dsimp only [u1, d1, q]
        field_simp
      rw [hu1_simp]
      have ha1_pos : 0 < a - 1 := by linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hk3 (sq_nonneg _))
    rw [hu1_eq] at hc
    exact hc.trans (hmono_frac u1 _ (by positivity) hu1_le)
  have hhigh_le : ∑ j ∈ high, binomPMF k q j ≤
      if (1 + b * η) * p < 1 then
        ((1 + a * η) * (1 - q) / (3 * (b - a) ^ 2)) /
          (1 + (1 + a * η) * (1 - q) / (3 * (b - a) ^ 2))
      else 0 := by
    split_ifs with hbp
    · set d2 := (b - a) * η * p * k
      have hd2 : 0 < d2 := by
        have : 0 < b - a := by linarith
        positivity
      have hm2k : m2k = (1 + b * η) * p := min_eq_left hbp.le
      have hsub : high ⊆ (Finset.range (k + 1)).filter (fun j : ℕ ↦ d2 ≤ (j : ℝ) - k * q) := by
        intro j hj
        simp only [high, Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, ?_⟩
        rw [hm2k] at hj
        dsimp only [d2, q]
        linarith [hj.2]
      have hc := (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ ↦ binomPMF_nonneg hq0.le hq_lt.le j)).trans
        (binom_cantelli_upper hq0.le hq_lt.le hd2)
      set u2 := (k * q * (1 - q)) / d2 ^ 2
      have hu2_eq : (k * q * (1 - q)) / (k * q * (1 - q) + d2 ^ 2) = u2 / (1 + u2) := by
        have hd2_sq : d2 ^ 2 ≠ 0 := (sq_pos_of_pos hd2).ne'
        have hden : k * q * (1 - q) + d2 ^ 2 ≠ 0 := by positivity
        dsimp only [u2]
        field_simp
        ring
      have hu2_le : u2 ≤ (1 + a * η) * (1 - q) / (3 * (b - a) ^ 2) := by
        have hu2_simp : u2 = (1 + a * η) * (1 - q) / ((η ^ 2 * p * k) * (b - a) ^ 2) := by
          have : p ≠ 0 := hp0.ne'
          have : η ≠ 0 := hη0.ne'
          have : (k : ℝ) ≠ 0 := hk_pos.ne'
          have : b - a ≠ 0 := by linarith
          dsimp only [u2, d2, q]
          field_simp
        rw [hu2_simp]
        have hba_pos : 0 < b - a := by linarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hk3 (sq_nonneg _))
      rw [hu2_eq] at hc
      exact hc.trans (hmono_frac u2 _ (by positivity) hu2_le)
    · have hempty : high = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        simp only [high, Finset.mem_filter] at hj
        have hm2k : m2k = 1 := min_eq_right (le_of_not_gt hbp)
        rw [hm2k, one_mul] at hj
        have hjk : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj.1)
        linarith [hj.2]
      rw [hempty, Finset.sum_empty]
  have hmid_mass : (1 / 16 : ℝ) ≤ ∑ j ∈ mid, binomPMF k q j := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hr_pos : 0 < p * (1 - q) / (q * (1 - p)) := by positivity
  have hr_lt_one : p * (1 - q) / (q * (1 - p)) < 1 := by
    rw [div_lt_one (mul_pos hq0 h1p)]
    nlinarith
  have hlog_r_neg : Real.log (p * (1 - q) / (q * (1 - p))) < 0 :=
    Real.log_neg hr_pos hr_lt_one
  set L := m2k * Real.log (q / p) + (m2k - 1) * Real.log ((1 - p) / (1 - q))
  have hratio_pt : ∀ j ∈ mid, Real.exp (-(L * k)) * binomPMF k q j ≤ binomPMF k p j := by
    intro j hj
    have hj_mem := Finset.mem_filter.mp hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
    have hjm2 : (j : ℝ) ≤ m2k * k := hj_mem.2.2
    have heq_pmf : binomPMF k p j =
        binomPMF k q j * (p * (1 - q) / (q * (1 - p))) ^ j * ((1 - p) / (1 - q)) ^ k :=
      binomPMF_ratio_eq hjk hq0 h1p hq1
    have hexp_ge : Real.exp (-(L * k)) ≤
        (p * (1 - q) / (q * (1 - p))) ^ j * ((1 - p) / (1 - q)) ^ k := by
      have hpow1 : (p * (1 - q) / (q * (1 - p))) ^ j =
          Real.exp ((j : ℝ) * Real.log (p * (1 - q) / (q * (1 - p)))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
      have hpow2 : ((1 - p) / (1 - q)) ^ k =
          Real.exp ((k : ℝ) * Real.log ((1 - p) / (1 - q))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos h1p hq1), mul_comm]
      rw [hpow1, hpow2, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog_split : Real.log (p * (1 - q) / (q * (1 - p))) =
          -Real.log (q / p) - Real.log ((1 - p) / (1 - q)) := by
        rw [Real.log_div (mul_pos hp0 hq1).ne' (mul_pos hq0 h1p).ne',
          Real.log_mul hp0.ne' hq1.ne', Real.log_mul hq0.ne' h1p.ne',
          Real.log_div hq0.ne' hp0.ne', Real.log_div h1p.ne' hq1.ne']
        ring
      have hle_j : (m2k * k) * Real.log (p * (1 - q) / (q * (1 - p))) ≤
          (j : ℝ) * Real.log (p * (1 - q) / (q * (1 - p))) :=
        mul_le_mul_of_nonpos_right hjm2 hlog_r_neg.le
      calc -(L * k)
          = (m2k * k) * Real.log (p * (1 - q) / (q * (1 - p))) +
              (k : ℝ) * Real.log ((1 - p) / (1 - q)) := by
            dsimp only [L]
            rw [hlog_split]
            ring
        _ ≤ (j : ℝ) * Real.log (p * (1 - q) / (q * (1 - p))) +
              (k : ℝ) * Real.log ((1 - p) / (1 - q)) := by gcongr
    rw [heq_pmf]
    calc Real.exp (-(L * k)) * binomPMF k q j
        = binomPMF k q j * Real.exp (-(L * k)) := mul_comm _ _
      _ ≤ binomPMF k q j * ((p * (1 - q) / (q * (1 - p))) ^ j * ((1 - p) / (1 - q)) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_ge (binomPMF_nonneg hq0.le hq_lt.le j)
      _ = _ := by ring
  have hL_le : L ≤ 8 * η ^ 2 * p := by
    have hlog1 : Real.log (q / p) ≤ a * η * (2 + a * η) / (2 * (1 + a * η)) := by
      have hqp : q / p = 1 + a * η := by
        dsimp only [q]
        field_simp
      rw [hqp]
      exact log_one_add_le_quad (by positivity)
    have hlog2 : 2 * a * η * p / (2 - 2 * p - a * η * p) ≤ Real.log ((1 - p) / (1 - q)) := by
      set x := a * η * p / (1 - q)
      have hx0 : 0 ≤ x := by positivity
      have h1q_ne : 1 - q ≠ 0 := hq1.ne'
      have hx_eq : (1 - p) / (1 - q) = 1 + x := by
        have hnum : 1 - p = (1 - q) + a * η * p := by dsimp only [q]; ring
        rw [hnum, add_div, div_self h1q_ne]
      rw [hx_eq]
      have hlb := Real.le_log_one_add_of_nonneg hx0
      have hx_alg : 2 * x / (x + 2) = 2 * a * η * p / (2 - 2 * p - a * η * p) := by
        have hden : 2 - 2 * p - a * η * p ≠ 0 := by
          have : 0 < 1 - q := hq1
          dsimp only [q] at this
          linarith
        have hnum2 : x + 2 = (2 - 2 * p - a * η * p) / (1 - q) := by
          dsimp only [x]
          rw [div_add' _ _ _ h1q_ne]
          congr 1
          dsimp only [q]
          ring
        rw [hnum2]
        dsimp only [x]
        field_simp [h1q_ne, hden]
      rwa [hx_alg] at hlb
    have hm2k_nn : 0 ≤ m2k := le_min (by positivity) zero_le_one
    have hm2k_sub_np : m2k - 1 ≤ 0 := sub_nonpos.mpr (min_le_right _ _)
    calc L = m2k * Real.log (q / p) + (m2k - 1) * Real.log ((1 - p) / (1 - q)) := rfl
      _ ≤ m2k * (a * η * (2 + a * η) / (2 * (1 + a * η))) +
            (m2k - 1) * (2 * a * η * p / (2 - 2 * p - a * η * p)) :=
          add_le_add (mul_le_mul_of_nonneg_left hlog1 hm2k_nn)
            (mul_le_mul_of_nonpos_left hlog2 hm2k_sub_np)
      _ ≤ 8 * η ^ 2 * p := hlr
  have h16 : Real.exp (-3) ≤ (1 / 16 : ℝ) := by
    have hlog2 := Real.log_two_lt_d9
    have h16_eq : (1 / 16 : ℝ) = Real.exp (-(4 * Real.log 2)) := by
      rw [Real.exp_neg, show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log zero_lt_two]
      norm_num
    rw [h16_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (-9 * η ^ 2 * p * k)
      = Real.exp (-(η ^ 2 * p * k)) * Real.exp (-(8 * η ^ 2 * p * k)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-3) * Real.exp (-(8 * η ^ 2 * p * k)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    _ ≤ (1 / 16 : ℝ) * Real.exp (-(8 * η ^ 2 * p * k)) :=
        mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
    _ ≤ (∑ j ∈ mid, binomPMF k q j) * Real.exp (-(L * k)) := by
        refine mul_le_mul hmid_mass ?_ (Real.exp_pos _).le (by linarith)
        exact Real.exp_le_exp.mpr (by nlinarith)
    _ = ∑ j ∈ mid, Real.exp (-(L * k)) * binomPMF k q j := by
        rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ j ∈ mid, binomPMF k p j := Finset.sum_le_sum hratio_pt
    _ ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (1 + η) * p * k ≤ (j : ℝ)),
          binomPMF k p j :=
        Finset.sum_le_sum_of_subset_of_nonneg hmid_sub
          (fun j _ _ ↦ binomPMF_nonneg hp0.le (by linarith) j)

/-! ### Regime-Specific Elementary Inequalities -/

private lemma regime1_hlr {p η : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) :
    min ((1 + (27 / 10 : ℝ) * η) * p) 1 *
        ((7 / 4 : ℝ) * η * (2 + (7 / 4 : ℝ) * η) / (2 * (1 + (7 / 4 : ℝ) * η))) +
      (min ((1 + (27 / 10 : ℝ) * η) * p) 1 - 1) *
        (2 * (7 / 4 : ℝ) * η * p / (2 - 2 * p - (7 / 4 : ℝ) * η * p)) ≤
      8 * η ^ 2 * p := by
  have hd1 : 0 < 2 * (1 + (7 / 4 : ℝ) * η) := by positivity
  have hd2 : 0 < 2 - 2 * p - (7 / 4 : ℝ) * η * p := by nlinarith
  by_cases hbp : (1 + (27 / 10 : ℝ) * η) * p ≤ 1
  · rw [min_eq_left hbp]
    have hcomb : ∀ A B C D : ℝ, B ≠ 0 → D ≠ 0 → A / B + C / D = (A * D + C * B) / (B * D) := by
      intro A B C D hB hD
      field_simp [hB, hD]
    rw [mul_div_assoc', mul_div_assoc', hcomb _ _ _ _ hd1.ne' hd2.ne',
      div_le_iff₀ (mul_pos hd1 hd2)]
    have hfac : 8 * η ^ 2 * p * (2 * (1 + (7 / 4 : ℝ) * η) * (2 - 2 * p - (7 / 4 : ℝ) * η * p)) -
        ((1 + (27 / 10 : ℝ) * η) * p * ((7 / 4 : ℝ) * η * (2 + (7 / 4 : ℝ) * η)) *
            (2 - 2 * p - (7 / 4 : ℝ) * η * p) +
          ((1 + (27 / 10 : ℝ) * η) * p - 1) * (2 * (7 / 4 : ℝ) * η * p) *
            (2 * (1 + (7 / 4 : ℝ) * η))) =
        (η ^ 2 * p) *
          ((769 / 40 + 3157 / 80 * η) +
            p * (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2)) := by
      ring
    rw [← sub_nonneg, hfac]
    refine mul_nonneg (by positivity) ?_
    have hB_neg : -32 - 5033 / 64 * η - 22099 / 640 * η ^ 2 ≤ 0 := by nlinarith
    by_cases hbe : (27 / 10 : ℝ) * η ≤ 1
    · have h1 : (769 / 40 + 3157 / 80 * η) +
          (1 / 2) * (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2) ≤
          (769 / 40 + 3157 / 80 * η) +
            p * (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2) := by
        nlinarith
      have h2 : 0 ≤ (769 / 40 + 3157 / 80 * η) +
          (1 / 2) * (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2) := by
        nlinarith [sq_nonneg (η - 10 / 27)]
      linarith
    · have h1be_pos : 0 < 1 + (27 / 10 : ℝ) * η := by positivity
      have hp_le : p ≤ 1 / (1 + (27 / 10 : ℝ) * η) := (le_div_iff₀' h1be_pos).mpr (by linarith)
      have h1 : (769 / 40 + 3157 / 80 * η) +
          (1 / (1 + (27 / 10 : ℝ) * η)) * (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2) ≤
          (769 / 40 + 3157 / 80 * η) +
            p * (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2) := by
        nlinarith
      have h2 : 0 ≤ (1 + (27 / 10 : ℝ) * η) * (769 / 40 + 3157 / 80 * η) +
          (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2) := by
        nlinarith [sq_nonneg (η - 10 / 27)]
      have h3 : 0 ≤ (769 / 40 + 3157 / 80 * η) +
          (1 / (1 + (27 / 10 : ℝ) * η)) * (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2) := by
        have heq : (769 / 40 + 3157 / 80 * η) +
            (1 / (1 + (27 / 10 : ℝ) * η)) * (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2) =
            ((1 + (27 / 10 : ℝ) * η) * (769 / 40 + 3157 / 80 * η) +
              (-32 - 5033 / 64 * η - 22099 / 640 * η ^ 2)) /
            (1 + (27 / 10 : ℝ) * η) := by
          field_simp [h1be_pos.ne']
        rw [heq]
        exact div_nonneg h2 h1be_pos.le
      linarith
  · rw [min_eq_right (le_of_not_ge hbp), sub_self, zero_mul, add_zero, one_mul]
    have hp_lb : 1 < (1 + (27 / 10 : ℝ) * η) * p := lt_of_not_ge hbp
    rw [div_le_iff₀ hd1]
    nlinarith [hp_lb, hη_half, hp1, sq_nonneg (η - 1 / 2)]

private lemma regime2_hlr {p η : ℝ} (hp0 : 0 < p) (hη_gt : 1 / 2 < η) (hη1 : η ≤ 1)
    (hq85 : (1 + 2 * η) * p ≤ 85 / 100) :
    min ((1 + (16 / 5 : ℝ) * η) * p) 1 * (2 * η * (2 + 2 * η) / (2 * (1 + 2 * η))) +
      (min ((1 + (16 / 5 : ℝ) * η) * p) 1 - 1) * (2 * 2 * η * p / (2 - 2 * p - 2 * η * p)) ≤
      8 * η ^ 2 * p := by
  have hη0 : 0 < η := by linarith
  have hd1 : 0 < 2 * (1 + 2 * η) := by positivity
  have hd2 : 0 < 2 - 2 * p - 2 * η * p := by nlinarith
  by_cases hbp : (1 + (16 / 5 : ℝ) * η) * p ≤ 1
  · rw [min_eq_left hbp]
    have hcomb : ∀ A B C D : ℝ, B ≠ 0 → D ≠ 0 → A / B + C / D = (A * D + C * B) / (B * D) := by
      intro A B C D hB hD
      field_simp [hB, hD]
    rw [mul_div_assoc', mul_div_assoc', hcomb _ _ _ _ hd1.ne' hd2.ne',
      div_le_iff₀ (mul_pos hd1 hd2)]
    have hfac : 8 * η ^ 2 * p * (2 * (1 + 2 * η) * (2 - 2 * p - 2 * η * p)) -
        ((1 + (16 / 5 : ℝ) * η) * p * (2 * η * (2 + 2 * η)) * (2 - 2 * p - 2 * η * p) +
          ((1 + (16 / 5 : ℝ) * η) * p - 1) * (2 * 2 * η * p) * (2 * (1 + 2 * η))) =
        (η ^ 2 * p) * ((72 / 5 + 192 / 5 * η) + p * (-32 - 88 * η - 192 / 5 * η ^ 2)) := by
      ring
    rw [← sub_nonneg, hfac]
    refine mul_nonneg (by positivity) ?_
    have h1be_pos : 0 < 1 + (16 / 5 : ℝ) * η := by positivity
    have hp_le : p ≤ 1 / (1 + (16 / 5 : ℝ) * η) := (le_div_iff₀' h1be_pos).mpr (by linarith)
    have hB_neg : -32 - 88 * η - 192 / 5 * η ^ 2 ≤ 0 := by nlinarith
    have h1 : (72 / 5 + 192 / 5 * η) +
        (1 / (1 + (16 / 5 : ℝ) * η)) * (-32 - 88 * η - 192 / 5 * η ^ 2) ≤
        (72 / 5 + 192 / 5 * η) + p * (-32 - 88 * η - 192 / 5 * η ^ 2) := by
      nlinarith
    have h2 : 0 ≤ (1 + (16 / 5 : ℝ) * η) * (72 / 5 + 192 / 5 * η) +
        (-32 - 88 * η - 192 / 5 * η ^ 2) := by
      have heq : (1 + (16 / 5 : ℝ) * η) * (72 / 5 + 192 / 5 * η) +
          (-32 - 88 * η - 192 / 5 * η ^ 2) =
          -88 / 5 - 88 / 25 * η + 2112 / 25 * η ^ 2 := by ring
      rw [heq]
      nlinarith [sq_nonneg (η - 1 / 2)]
    have h3 : 0 ≤ (72 / 5 + 192 / 5 * η) +
        (1 / (1 + (16 / 5 : ℝ) * η)) * (-32 - 88 * η - 192 / 5 * η ^ 2) := by
      have heq : (72 / 5 + 192 / 5 * η) +
          (1 / (1 + (16 / 5 : ℝ) * η)) * (-32 - 88 * η - 192 / 5 * η ^ 2) =
          ((1 + (16 / 5 : ℝ) * η) * (72 / 5 + 192 / 5 * η) +
            (-32 - 88 * η - 192 / 5 * η ^ 2)) / (1 + (16 / 5 : ℝ) * η) := by
        field_simp [h1be_pos.ne']
      rw [heq]
      exact div_nonneg h2 h1be_pos.le
    linarith
  · rw [min_eq_right (le_of_not_ge hbp), sub_self, zero_mul, add_zero, one_mul]
    have hp_lb : 1 < (1 + (16 / 5 : ℝ) * η) * p := lt_of_not_ge hbp
    rw [div_le_iff₀ hd1]
    nlinarith

private lemma binomial_tail_ge_exp {k : ℕ} {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η ≤ 1) (hk3 : 3 ≤ η ^ 2 * p * k) :
    Real.exp (-9 * η ^ 2 * p * k) ≤
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (1 + η) * p * k ≤ (j : ℝ)),
        binomPMF k p j := by
  by_cases hη_half : η ≤ 1 / 2
  · have hq_lt : (1 + (7 / 4 : ℝ) * η) * p < 1 := by nlinarith
    refine binom_tilt_core hp0 hp1 hη0 hk3 (a := 7 / 4) (b := 27 / 10)
      (by norm_num) (by norm_num) hq_lt ?_ (regime1_hlr hp0 hp1 hη0 hη_half)
    set q := (1 + (7 / 4 : ℝ) * η) * p
    have hq_nn : 0 ≤ q := by positivity
    have h1q : 0 ≤ 1 - q := by linarith
    set u1 := (1 + (7 / 4 : ℝ) * η) * (1 - q) / (3 * (7 / 4 - 1) ^ 2)
    set u2 := (1 + (7 / 4 : ℝ) * η) * (1 - q) / (3 * (27 / 10 - 7 / 4) ^ 2)
    have hu1_le : u1 ≤ (1 + 7 / 4 * (1 / 2 : ℝ)) / (3 * (3 / 4) ^ 2) := by
      dsimp only [u1]
      have hnum : (1 + (7 / 4 : ℝ) * η) * (1 - q) ≤ 1 + 7 / 4 * (1 / 2 : ℝ) := by nlinarith
      have : (7 / 4 - 1 : ℝ) = 3 / 4 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_right hnum (by norm_num)
    have hu2_le : u2 ≤ (1 + 7 / 4 * (1 / 2 : ℝ)) / (3 * (19 / 20) ^ 2) := by
      dsimp only [u2]
      have hnum : (1 + (7 / 4 : ℝ) * η) * (1 - q) ≤ 1 + 7 / 4 * (1 / 2 : ℝ) := by nlinarith
      have : (27 / 10 - 7 / 4 : ℝ) = 19 / 20 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_right hnum (by norm_num)
    have hf_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := fun x y hx hxy ↦ by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h1 : u1 / (1 + u1) ≤ (15 / 8 : ℝ) / (27 / 16) / (1 + (15 / 8) / (27 / 16)) :=
      hf_mono _ _ (by positivity) (hu1_le.trans (by norm_num))
    have h2 : u2 / (1 + u2) ≤ (15 / 8 : ℝ) / (1083 / 400) / (1 + (15 / 8) / (1083 / 400)) :=
      hf_mono _ _ (by positivity) (hu2_le.trans (by norm_num))
    split_ifs <;> linarith
  · have hη_gt : 1 / 2 < η := lt_of_not_ge hη_half
    by_cases hq85 : (1 + 2 * η) * p ≤ 85 / 100
    · refine binom_tilt_core hp0 hp1 hη0 hk3 (a := 2) (b := 16 / 5)
        (by norm_num) (by norm_num) (by linarith) ?_ (regime2_hlr hp0 hη_gt hη1 hq85)
      set q := (1 + 2 * η) * p
      have hq_nn : 0 ≤ q := by positivity
      have h1q : 0 ≤ 1 - q := by linarith
      set u1 := (1 + 2 * η) * (1 - q) / (3 * (2 - 1) ^ 2)
      set u2 := (1 + 2 * η) * (1 - q) / (3 * (16 / 5 - 2) ^ 2)
      have hu1_nn : 0 ≤ u1 := by dsimp only [u1]; positivity
      have hu2_nn : 0 ≤ u2 := by dsimp only [u2]; positivity
      have hu1_le : u1 ≤ 1 := by
        dsimp only [u1]
        have : (1 + 2 * η) * (1 - q) ≤ 3 := by nlinarith
        linarith
      have hu2_le : u2 ≤ (3 : ℝ) / (3 * (6 / 5) ^ 2) := by
        dsimp only [u2]
        have hnum : (1 + 2 * η) * (1 - q) ≤ 3 := by nlinarith
        have hsub : (16 / 5 - 2 : ℝ) = 6 / 5 := by norm_num
        rw [hsub]
        exact div_le_div_of_nonneg_right hnum (by norm_num)
      have hf_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := fun x y hx hxy ↦ by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have h1 : u1 / (1 + u1) ≤ 1 / (1 + 1) := hf_mono _ _ hu1_nn hu1_le
      have h2 : u2 / (1 + u2) ≤ (25 / 36 : ℝ) / (1 + 25 / 36) :=
        hf_mono _ _ hu2_nn (hu2_le.trans (by norm_num))
      split_ifs <;> linarith
    · have hq_gt : 85 / 100 < (1 + 2 * η) * p := lt_of_not_ge hq85
      have hk_mem :
          k ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (1 + η) * p * k ≤ (j : ℝ)) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.lt_succ_self k, ?_⟩
        have : (1 + η) * p ≤ 1 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hterm : p ^ k ≤ ∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ ↦ (1 + η) * p * k ≤ (j : ℝ)), binomPMF k p j := by
        have hsingle := Finset.single_le_sum (f := binomPMF k p)
          (fun j _ ↦ binomPMF_nonneg hp0.le (by linarith) j) hk_mem
        simpa [binomPMF] using hsingle
      refine le_trans ?_ hterm
      rw [← Real.rpow_natCast p k, Real.rpow_def_of_pos hp0]
      refine Real.exp_le_exp.mpr ?_
      have hlogp : -(0.6932 + (1 / (2 * p) - 1)) ≤ Real.log p := by
        have h2p : 0 < 2 * p := by positivity
        have h1 : Real.log ((2 * p)⁻¹) ≤ (2 * p)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h2p)
        rw [Real.log_inv, Real.log_mul two_ne_zero hp0.ne'] at h1
        have hlog2 := Real.log_two_lt_d9
        rw [one_div]
        linarith
      have hmargin : 0.6932 + (1 / (2 * p) - 1) ≤ 9 * η ^ 2 * p := by
        have h2p : 0 < 2 * p := by positivity
        rw [← sub_nonneg]
        have hmul_pos : 0 ≤ (9 * η ^ 2 * p - (0.6932 + (1 / (2 * p) - 1))) * (2 * p) := by
          have heq : (9 * η ^ 2 * p - (0.6932 + (1 / (2 * p) - 1))) * (2 * p) =
              18 * η ^ 2 * p ^ 2 + 0.6136 * p - 1 := by
            field_simp [h2p.ne']
            ring
          rw [heq]
          have hηp : 0.85 - p < 2 * η * p := by linarith
          have hp_lb : 0.85 / 3 < p := by nlinarith
          nlinarith [sq_nonneg (p - 0.35), sq_nonneg (η * p - 0.25)]
        exact nonneg_of_mul_nonneg_left hmul_pos h2p
      nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-! ### Exact Binomial Distribution of I.I.D. Bernoulli Sums -/

private lemma bernoulli_sum_eq_binomPMF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    ∀ {k : ℕ} {X : Fin k → Ω → ℝ} {p : ℝ},
      iIndepFun X μ →
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) →
      (∀ i, μ.real {ω | X i ω = 1} = p) →
      ∀ j : ℕ, μ.real {ω | ∑ i : Fin k, X i ω = (j : ℝ)} = binomPMF k p j
  | 0, X, p, _, _, _, _, j => by
    cases j with
    | zero =>
      simp [binomPMF, probReal_univ]
    | succ j =>
      have hempty : {ω : Ω | ∑ i : Fin 0, X i ω = ((j + 1 : ℕ) : ℝ)} = ∅ := by
        ext ω
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact (Nat.cast_pos.mpr (Nat.succ_pos j)).ne
      rw [hempty, measureReal_empty]
      simp [binomPMF]
  | k + 1, X, p, hindep, hmeas, hbool, hprob, j => by
    let Y : Fin k → Ω → ℝ := fun i ↦ X i.castSucc
    have hY_indep : iIndepFun Y μ :=
      hindep.precomp (Fin.castSucc_injective k)
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hmeas i.castSucc
    have hY_bool : ∀ i, ∀ᵐ ω ∂μ, Y i ω = 0 ∨ Y i ω = 1 := fun i ↦ hbool i.castSucc
    have hY_prob : ∀ i, μ.real {ω | Y i ω = 1} = p := fun i ↦ hprob i.castSucc
    have hind_last : IndepFun (fun ω ↦ ∑ i : Fin k, Y i ω) (X (Fin.last k)) μ := by
      have hsub : Fin.last k ∉ (Finset.univ.image Fin.castSucc : Finset (Fin (k + 1))) := by
        simp
      have hind := hindep.indepFun_finsetSum_of_notMem hmeas hsub
      convert hind using 1
      ext ω
      rw [Finset.sum_apply, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)]
    have hprob0 : μ.real {ω | X (Fin.last k) ω = 0} = 1 - p := by
      have hdisj : Disjoint {ω | X (Fin.last k) ω = 0} {ω | X (Fin.last k) ω = 1} := by
        rw [Set.disjoint_left]
        intro ω h0 h1
        have : (0 : ℝ) = 1 := h0.symm.trans h1
        norm_num at this
      have hunion : {ω | X (Fin.last k) ω = 0} ∪ {ω | X (Fin.last k) ω = 1} =ᵐ[μ] Set.univ := by
        filter_upwards [hbool (Fin.last k)] with ω hω
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hω
      have hsum := measureReal_union (μ := μ) hdisj
        ((hmeas (Fin.last k)) (measurableSet_singleton 1))
      have huniv : μ.real ({ω | X (Fin.last k) ω = 0} ∪ {ω | X (Fin.last k) ω = 1}) = 1 := by
        rw [measureReal_congr hunion, probReal_univ]
      rw [hprob (Fin.last k)] at hsum
      linarith
    have hS_meas : Measurable (fun ω ↦ ∑ i : Fin k, Y i ω) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas i
    have hmul0 (m : ℕ) :
        μ.real ({ω | ∑ i : Fin k, Y i ω = (m : ℝ)} ∩ {ω | X (Fin.last k) ω = 0}) =
          binomPMF k p m * (1 - p) := by
      have h := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_last)
        {(m : ℝ)} {(0 : ℝ)} (measurableSet_singleton _) (measurableSet_singleton _)
      have hr : μ.real ({ω | ∑ i : Fin k, Y i ω = (m : ℝ)} ∩ {ω | X (Fin.last k) ω = 0}) =
          μ.real {ω | ∑ i : Fin k, Y i ω = (m : ℝ)} * μ.real {ω | X (Fin.last k) ω = 0} := by
        change μ.real ((fun ω ↦ ∑ i : Fin k, Y i ω) ⁻¹' {(m : ℝ)} ∩ X (Fin.last k) ⁻¹' {(0 : ℝ)}) =
          μ.real ((fun ω ↦ ∑ i : Fin k, Y i ω) ⁻¹' {(m : ℝ)}) *
            μ.real (X (Fin.last k) ⁻¹' {(0 : ℝ)})
        simp only [measureReal_def, h, ENNReal.toReal_mul]
      rw [hr, bernoulli_sum_eq_binomPMF hY_indep hY_meas hY_bool hY_prob m, hprob0]
    have hmul1 (m : ℕ) :
        μ.real ({ω | ∑ i : Fin k, Y i ω = (m : ℝ)} ∩ {ω | X (Fin.last k) ω = 1}) =
          binomPMF k p m * p := by
      have h := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_last)
        {(m : ℝ)} {(1 : ℝ)} (measurableSet_singleton _) (measurableSet_singleton _)
      have hr : μ.real ({ω | ∑ i : Fin k, Y i ω = (m : ℝ)} ∩ {ω | X (Fin.last k) ω = 1}) =
          μ.real {ω | ∑ i : Fin k, Y i ω = (m : ℝ)} * μ.real {ω | X (Fin.last k) ω = 1} := by
        change μ.real ((fun ω ↦ ∑ i : Fin k, Y i ω) ⁻¹' {(m : ℝ)} ∩ X (Fin.last k) ⁻¹' {(1 : ℝ)}) =
          μ.real ((fun ω ↦ ∑ i : Fin k, Y i ω) ⁻¹' {(m : ℝ)}) *
            μ.real (X (Fin.last k) ⁻¹' {(1 : ℝ)})
        simp only [measureReal_def, h, ENNReal.toReal_mul]
      rw [hr, bernoulli_sum_eq_binomPMF hY_indep hY_meas hY_bool hY_prob m, hprob (Fin.last k)]
    cases j with
    | zero =>
      have hae : {ω | ∑ i : Fin (k + 1), X i ω = (0 : ℝ)} =ᵐ[μ]
          {ω | ∑ i : Fin k, Y i ω = (0 : ℝ)} ∩ {ω | X (Fin.last k) ω = 0} := by
        filter_upwards [ae_all_iff.mpr hbool] with ω hω
        have hY_nn : 0 ≤ ∑ i : Fin k, Y i ω := Finset.sum_nonneg fun i _ ↦ by
          rcases hω i.castSucc with h | h <;> simp [Y, h]
        have hL_nn : 0 ≤ X (Fin.last k) ω := by
          rcases hω (Fin.last k) with h | h <;> simp [h]
        simp only [Fin.sum_univ_castSucc, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · intro hsum
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          change (∑ i : Fin k, Y i ω) + X (Fin.last k) ω = 0
          linarith
      rw [Nat.cast_zero, measureReal_congr hae]
      have h0 := hmul0 0
      rw [Nat.cast_zero] at h0
      rw [h0]
      unfold binomPMF
      simp [pow_succ]
    | succ j =>
      have hdisj : Disjoint
          ({ω | ∑ i : Fin k, Y i ω = ((j + 1 : ℕ) : ℝ)} ∩ {ω | X (Fin.last k) ω = 0})
          ({ω | ∑ i : Fin k, Y i ω = (j : ℝ)} ∩ {ω | X (Fin.last k) ω = 1}) := by
        rw [Set.disjoint_left]
        intro ω h0 h1
        have : (0 : ℝ) = 1 := h0.2.symm.trans h1.2
        norm_num at this
      have hae : {ω | ∑ i : Fin (k + 1), X i ω = ((j + 1 : ℕ) : ℝ)} =ᵐ[μ]
          ({ω | ∑ i : Fin k, Y i ω = ((j + 1 : ℕ) : ℝ)} ∩ {ω | X (Fin.last k) ω = 0}) ∪
          ({ω | ∑ i : Fin k, Y i ω = (j : ℝ)} ∩ {ω | X (Fin.last k) ω = 1}) := by
        filter_upwards [hbool (Fin.last k)] with ω hω
        simp only [Fin.sum_univ_castSucc, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
        rcases hω with h0 | h1
        · constructor
          · intro hsum
            left
            exact ⟨by change (∑ i : Fin k, Y i ω) + X (Fin.last k) ω = _ at hsum; linarith, h0⟩
          · rintro (⟨hS, _⟩ | ⟨_, h1'⟩)
            · change (∑ i : Fin k, Y i ω) + X (Fin.last k) ω = _; linarith
            · exfalso; have : (0 : ℝ) = 1 := h0.symm.trans h1'; norm_num at this
        · constructor
          · intro hsum
            right
            exact ⟨by
              change (∑ i : Fin k, Y i ω) + X (Fin.last k) ω = ((j + 1 : ℕ) : ℝ) at hsum
              push_cast at hsum
              linarith, h1⟩
          · rintro (⟨_, h0'⟩ | ⟨hS, _⟩)
            · exfalso; have : (0 : ℝ) = 1 := h0'.symm.trans h1; norm_num at this
            · change (∑ i : Fin k, Y i ω) + X (Fin.last k) ω = ((j + 1 : ℕ) : ℝ)
              push_cast
              linarith
      have hm1 :
          MeasurableSet ({ω | ∑ i : Fin k, Y i ω = (j : ℝ)} ∩ {ω | X (Fin.last k) ω = 1}) :=
        (hS_meas (measurableSet_singleton _)).inter
          ((hmeas (Fin.last k)) (measurableSet_singleton _))
      rw [measureReal_congr hae, measureReal_union hdisj hm1, hmul0 (j + 1), hmul1 j]
      unfold binomPMF
      by_cases hjk : j < k
      · have hsub1 : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
        have hsub2 : k - j = k + 1 - (j + 1) := by omega
        rw [Nat.choose_succ_succ, Nat.cast_add, hsub2, pow_succ p j]
        have hpow : (1 - p) ^ (k - (j + 1)) * (1 - p) = (1 - p) ^ (k + 1 - (j + 1)) := by
          rw [hsub1, pow_succ]
        calc (k.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (k - (j + 1)) * (1 - p) +
              (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k + 1 - (j + 1)) * p
            = (k.choose (j + 1) : ℝ) * (p ^ j * p) * ((1 - p) ^ (k - (j + 1)) * (1 - p)) +
              (k.choose j : ℝ) * (p ^ j * p) * (1 - p) ^ (k + 1 - (j + 1)) := by ring
          _ = ((k.choose j : ℝ) + (k.choose (j + 1) : ℝ)) * (p ^ j * p) *
                (1 - p) ^ (k + 1 - (j + 1)) := by rw [hpow]; ring
      · have hchoose0 : k.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hsub2 : k - j = k + 1 - (j + 1) := by omega
        rw [Nat.choose_succ_succ, hchoose0, add_zero, hsub2, pow_succ p j]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        ring

/-! ### Main Reverse Chernoff Theorems -/

/-- **Extended Reverse Chernoff bound** (covering all `η ∈ (0, 1]`): for i.i.d. Bernoulli random
variables `X₁, …, Xₖ` with parameter `p ∈ (0, 1/2]`, if `η ∈ (0, 1]` and `η² p k ≥ 3`, then
`Pr[(1/k) ∑ Xᵢ ≥ (1 + η) p] ≥ exp(-9 η² p k)`. -/
theorem reverse_chernoff_bound_extended {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {p η : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hbool : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (hprob : ∀ i, μ.real {ω | X i ω = 1} = p)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η ≤ 1) (hk3 : 3 ≤ η ^ 2 * p * k) :
    Real.exp (-9 * η ^ 2 * p * k) ≤
      μ.real {ω | (1 + η) * p ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} := by
  have hk_pos : (0 : ℝ) < k := by
    by_contra hle
    push Not at hle
    have hk0 : (k : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg k)
    rw [hk0, mul_zero] at hk3
    linarith
  set S := (Finset.range (k + 1)).filter (fun j : ℕ ↦ (1 + η) * p * k ≤ (j : ℝ))
  have hS_sub : (⋃ j ∈ S, {ω | ∑ i : Fin k, X i ω = (j : ℝ)}) ⊆
      {ω | (1 + η) * p ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨j, hj, hsum⟩ := hω
    have hj_ge : (1 + η) * p * k ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2
    rw [hsum, ← div_eq_inv_mul, le_div_iff₀ hk_pos]
    exact hj_ge
  have hdisj :
      Set.PairwiseDisjoint (S : Set ℕ) (fun j ↦ {ω | ∑ i : Fin k, X i ω = (j : ℝ)}) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (Nat.cast_injective (h1.symm.trans h2))
  have hS_meas : ∀ j ∈ S, MeasurableSet {ω | ∑ i : Fin k, X i ω = (j : ℝ)} := fun j _ ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ hmeas i) (measurableSet_singleton (j : ℝ))
  calc Real.exp (-9 * η ^ 2 * p * k)
      ≤ ∑ j ∈ S, binomPMF k p j := binomial_tail_ge_exp hp0 hp1 hη0 hη1 hk3
    _ = ∑ j ∈ S, μ.real {ω | ∑ i : Fin k, X i ω = (j : ℝ)} :=
        Finset.sum_congr rfl fun j _ ↦ (bernoulli_sum_eq_binomPMF hindep hmeas hbool hprob j).symm
    _ = μ.real (⋃ j ∈ S, {ω | ∑ i : Fin k, X i ω = (j : ℝ)}) :=
        (measureReal_biUnion_finset hdisj hS_meas).symm
    _ ≤ μ.real {ω | (1 + η) * p ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} :=
        measureReal_mono hS_sub

/-- **Reverse Chernoff bound** (`lem:reverse-chernoff`, `main.tex:214-220`): for i.i.d. Bernoulli
random variables `X₁, …, Xₖ` with parameter `p ∈ (0, 1/2]`, if `η ∈ (0, 1/2]` and `η² p k ≥ 3`,
then `Pr[(1/k) ∑ Xᵢ ≥ (1 + η) p] ≥ exp(-9 η² p k)`. -/
theorem reverse_chernoff_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {p η : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hbool : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (hprob : ∀ i, μ.real {ω | X i ω = 1} = p)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hk3 : 3 ≤ η ^ 2 * p * k) :
    Real.exp (-9 * η ^ 2 * p * k) ≤
      μ.real {ω | (1 + η) * p ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} :=
  reverse_chernoff_bound_extended hindep hmeas hbool hprob hp0 hp1 hη0
    (hη1.trans (by norm_num)) hk3

end Papers.arxiv_2405_14316
