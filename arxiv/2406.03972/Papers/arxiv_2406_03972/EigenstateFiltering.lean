module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.Defs
public import Papers.arxiv_2406_03972.LCU
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dolph–Chebyshev Eigenstate Filtering (Theorem 6)

This module proves Theorem 6 (`\label{eigenstateFiltering}`, `main.tex:302-317`) of Cunningham and
Roland (`arXiv:2406.03972`), including an unconditional proof of nonnegativity of all
Dolph–Chebyshev Fourier coefficients for `a = sec Δ ≥ 1` and the exact window bound
(`main.tex:361`).

## Main definitions

* `Papers.arxiv_2406_03972.dolphChebyshevCoeff`: Nonnegative Fourier coefficients of
  `T_n(a cos ω) / T_n(a)`.

## Main results

* `Papers.arxiv_2406_03972.dolphChebyshev_window_bound` (`main.tex:361`).
* `Papers.arxiv_2406_03972.theorem_eigenstateFiltering` (Theorem 6).
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators
open Polynomial

namespace Papers.arxiv_2406_03972

section DolphChebyshevFilter

/-- Negative binomial coefficient `[t^m] (1 - t)^{-r}`: `1` if `r = m = 0`, `0` if `r = 0 < m`,
and `Nat.choose (m + r - 1) (r - 1)` if `r ≥ 1`. -/
private def negBinom (r m : ℕ) : ℕ :=
  if r = 0 then (if m = 0 then 1 else 0) else Nat.choose (m + r - 1) (r - 1)

private lemma negBinom_pascal (r m : ℕ) :
    negBinom (r + 1) (m + 1) = negBinom (r + 1) m + negBinom r (m + 1) := by
  unfold negBinom
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h1 : m + 1 + (r + 1 + 1) - 1 = (m + r + 1) + 1 := by omega
    have h2 : m + (r + 1 + 1) - 1 = m + r + 1 := by omega
    have h3 : m + 1 + (r + 1) - 1 = m + r + 1 := by omega
    have h4 : r + 1 + 1 - 1 = r + 1 := by omega
    have h5 : r + 1 - 1 = r := by omega
    rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ, add_comm]

/-- Explicit finite sum `P(k, m, a, z) = [t^m] ((1 - a z t)^{k+1} (1 - a z⁻¹ t)^k)^{-1}`. -/
private noncomputable def chebP (k m : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ Finset.range (m + 1),
    ((negBinom (k + 1) p * negBinom k (m - p) : ℕ) : ℂ) * (a : ℂ) ^ m *
      z ^ ((p : ℤ) - ((m - p : ℕ) : ℤ))

/-- Step recurrence for `chebP`:
`P(k+1, m+2) - a(z + z⁻¹) P(k+1, m+1) + a² P(k+1, m) = P(k, m+2)` for `z ≠ 0`. -/
private lemma chebP_recurrence (k m : ℕ) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    chebP (k + 1) (m + 2) a z - (a : ℂ) * (z + z⁻¹) * chebP (k + 1) (m + 1) a z +
      (a : ℂ) ^ 2 * chebP (k + 1) m a z = chebP k (m + 2) a z := by
  -- Helper: `(1 - a z t)` step reduces `negBinom (k + 2) p` to `negBinom (k + 1) p`
  let Q : ℕ → ℂ := fun r =>
    ∑ p ∈ Finset.range (r + 1),
      ((negBinom (k + 1) p * negBinom (k + 1) (r - p) : ℕ) : ℂ) * (a : ℂ) ^ r *
        z ^ ((p : ℤ) - ((r - p : ℕ) : ℤ))
  have hstep1 : ∀ r : ℕ, chebP (k + 1) (r + 1) a z - (a : ℂ) * z * chebP (k + 1) r a z =
    Q (r + 1) := by
    intro r
    dsimp only [chebP, Q]
    rw [Finset.sum_range_succ' _ (r + 1), Finset.mul_sum]
    have hshift :
        ∑ p ∈ Finset.range (r + 1),
          ((negBinom (k + 2) (p + 1) * negBinom (k + 1) (r + 1 - (p + 1)) : ℕ) : ℂ) *
            (a : ℂ) ^ (r + 1) * z ^ (((p + 1 : ℕ) : ℤ) - ((r + 1 - (p + 1) : ℕ) : ℤ)) -
        ∑ p ∈ Finset.range (r + 1),
          (a : ℂ) * z * (((negBinom (k + 2) p * negBinom (k + 1) (r - p) : ℕ) : ℂ) *
            (a : ℂ) ^ r * z ^ ((p : ℤ) - ((r - p : ℕ) : ℤ))) =
        ∑ p ∈ Finset.range (r + 1),
          ((negBinom (k + 1) (p + 1) * negBinom (k + 1) (r - p) : ℕ) : ℂ) *
            (a : ℂ) ^ (r + 1) * z ^ (((p + 1 : ℕ) : ℤ) - ((r - p : ℕ) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsub : r + 1 - (p + 1) = r - p := by omega
      rw [hsub, negBinom_pascal (k + 1) p]
      have hzpow : z * z ^ ((p : ℤ) - ((r - p : ℕ) : ℤ)) =
        z ^ (((p + 1 : ℕ) : ℤ) - ((r - p : ℕ) : ℤ)) := by
        rw [← zpow_one_add₀ hz]; congr 1; push_cast; ring
      have hapow : (a : ℂ) * (a : ℂ) ^ r = (a : ℂ) ^ (r + 1) := by ring
      calc
        (((negBinom (k + 2) p + negBinom (k + 1) (p + 1)) * negBinom (k + 1) (r - p) : ℕ) : ℂ) *
            (a : ℂ) ^ (r + 1) * z ^ (((p + 1 : ℕ) : ℤ) - ((r - p : ℕ) : ℤ)) -
          (a : ℂ) * z * (((negBinom (k + 2) p * negBinom (k + 1) (r - p) : ℕ) : ℂ) *
            (a : ℂ) ^ r * z ^ ((p : ℤ) - ((r - p : ℕ) : ℤ)))
            = (((negBinom (k + 2) p * negBinom (k + 1) (r - p) : ℕ) : ℂ) +
                ((negBinom (k + 1) (p + 1) * negBinom (k + 1) (r - p) : ℕ) : ℂ)) *
                (a : ℂ) ^ (r + 1) * z ^ (((p + 1 : ℕ) : ℤ) - ((r - p : ℕ) : ℤ)) -
              ((negBinom (k + 2) p * negBinom (k + 1) (r - p) : ℕ) : ℂ) *
                ((a : ℂ) * (a : ℂ) ^ r) * (z * z ^ ((p : ℤ) - ((r - p : ℕ) : ℤ))) := by
                  push_cast; ring
        _ = _ := by rw [hapow, hzpow]; ring
    rw [Finset.sum_range_succ' _ (r + 1), add_sub_right_comm, hshift]
    have h0 : negBinom (k + 2) 0 = negBinom (k + 1) 0 := by simp [negBinom]
    have hsub_eq : ∀ p ∈ Finset.range (r + 1), r + 1 - (p + 1) = r - p := fun p _ => by omega
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_; rw [hsub_eq p hp]
    · simp [h0]
  have hstep2 : Q (m + 2) - (a : ℂ) * z⁻¹ * Q (m + 1) = chebP k (m + 2) a z := by
    dsimp only [Q, chebP]
    rw [Finset.sum_range_succ _ (m + 2), Finset.mul_sum]
    have hshift :
        ∑ p ∈ Finset.range (m + 2),
          ((negBinom (k + 1) p * negBinom (k + 1) (m + 2 - p) : ℕ) : ℂ) *
            (a : ℂ) ^ (m + 2) * z ^ ((p : ℤ) - ((m + 2 - p : ℕ) : ℤ)) -
        ∑ p ∈ Finset.range (m + 2),
          (a : ℂ) * z⁻¹ * (((negBinom (k + 1) p * negBinom (k + 1) (m + 1 - p) : ℕ) : ℂ) *
            (a : ℂ) ^ (m + 1) * z ^ ((p : ℤ) - ((m + 1 - p : ℕ) : ℤ))) =
        ∑ p ∈ Finset.range (m + 2),
          ((negBinom (k + 1) p * negBinom k (m + 2 - p) : ℕ) : ℂ) *
            (a : ℂ) ^ (m + 2) * z ^ ((p : ℤ) - ((m + 2 - p : ℕ) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_range] at hp
      have hsub : m + 2 - p = (m + 1 - p) + 1 := by omega
      rw [hsub, negBinom_pascal k (m + 1 - p)]
      have hzpow : z⁻¹ * z ^ ((p : ℤ) - ((m + 1 - p : ℕ) : ℤ)) =
          z ^ ((p : ℤ) - (((m + 1 - p + 1 : ℕ) : ℤ))) := by
        rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
      have hapow : (a : ℂ) * (a : ℂ) ^ (m + 1) = (a : ℂ) ^ (m + 2) := by ring
      calc
        ((negBinom (k + 1) p * (negBinom (k + 1) (m + 1 - p) + negBinom k (m + 1 - p + 1)) : ℕ) :
            ℂ) * (a : ℂ) ^ (m + 2) * z ^ ((p : ℤ) - ((m + 1 - p + 1 : ℕ) : ℤ)) -
          (a : ℂ) * z⁻¹ * (((negBinom (k + 1) p * negBinom (k + 1) (m + 1 - p) : ℕ) : ℂ) *
            (a : ℂ) ^ (m + 1) * z ^ ((p : ℤ) - ((m + 1 - p : ℕ) : ℤ)))
            = (((negBinom (k + 1) p * negBinom (k + 1) (m + 1 - p) : ℕ) : ℂ) +
                ((negBinom (k + 1) p * negBinom k (m + 1 - p + 1) : ℕ) : ℂ)) *
                (a : ℂ) ^ (m + 2) * z ^ ((p : ℤ) - ((m + 1 - p + 1 : ℕ) : ℤ)) -
              ((negBinom (k + 1) p * negBinom (k + 1) (m + 1 - p) : ℕ) : ℂ) *
                ((a : ℂ) * (a : ℂ) ^ (m + 1)) *
                (z⁻¹ * z ^ ((p : ℤ) - ((m + 1 - p : ℕ) : ℤ))) := by
                  push_cast; ring
        _ = _ := by rw [hapow, hzpow]; ring
    rw [Finset.sum_range_succ _ (m + 2), add_sub_right_comm, hshift]
    have h0 : negBinom (k + 1) 0 = negBinom k 0 := by cases k <;> simp [negBinom]
    simp [h0]
  have h1 := hstep1 (m + 1)
  have h2 := hstep1 m
  calc
    chebP (k + 1) (m + 2) a z - (a : ℂ) * (z + z⁻¹) * chebP (k + 1) (m + 1) a z +
        (a : ℂ) ^ 2 * chebP (k + 1) m a z
        = (chebP (k + 1) (m + 2) a z - (a : ℂ) * z * chebP (k + 1) (m + 1) a z) -
          (a : ℂ) * z⁻¹ * (chebP (k + 1) (m + 1) a z - (a : ℂ) * z * chebP (k + 1) m a z) := by
            have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
            linear_combination -(a : ℂ) ^ 2 * chebP (k + 1) m a z * hzz
    _ = Q (m + 2) - (a : ℂ) * z⁻¹ * Q (m + 1) := by rw [h1, h2]
    _ = chebP k (m + 2) a z := hstep2

/-- Base `k = 0` evaluation: `chebP 0 m a z = (a * z)^m`. -/
private lemma chebP_zero (m : ℕ) (a : ℝ) (z : ℂ) :
    chebP 0 m a z = (a : ℂ) ^ m * z ^ (m : ℤ) := by
  dsimp only [chebP]
  rw [Finset.sum_eq_single m]
  · simp [negBinom]
  · intro p hp hpm
    rw [Finset.mem_range] at hp
    have hne : m - p ≠ 0 := by omega
    simp [negBinom, hne]
  · intro hm; exact (hm (Finset.self_mem_range_succ m)).elim

/-- Shifted term `chebQ k n a z = if 2*k ≤ n then chebP k (n - 2*k) a z else 0`. -/
private noncomputable def chebQ (k n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  if 2 * k ≤ n then chebP k (n - 2 * k) a z else 0

/-- Telescoping identity for `chebQ`: for all `k, n : ℕ`,
`(a² - 1)^k * (Q(k, n+2) - a(z + z⁻¹) Q(k, n+1) + Q(k, n)) =
 (if k = 0 then 0 else (a² - 1)^k Q(k-1, n)) - (a² - 1)^{k+1} Q(k, n)`. -/
private lemma chebQ_telescope (k n : ℕ) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ((a : ℂ) ^ 2 - 1) ^ k * (chebQ k (n + 2) a z - (a : ℂ) * (z + z⁻¹) * chebQ k (n + 1) a z +
        chebQ k n a z) =
      (if k = 0 then 0 else ((a : ℂ) ^ 2 - 1) ^ k * chebQ (k - 1) n a z) -
      ((a : ℂ) ^ 2 - 1) ^ (k + 1) * chebQ k n a z := by
  cases k with
  | zero =>
    dsimp only [chebQ]
    simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, chebP_zero,
      pow_zero, one_mul, zero_sub, zero_add, pow_one]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have h1 : z ^ ((n + 2 : ℕ) : ℤ) = z ^ (n : ℤ) * z * z := by
      rw [Nat.cast_add, Nat.cast_ofNat, zpow_add₀ hz, zpow_two, mul_assoc]
    have h2 : z ^ ((n + 1 : ℕ) : ℤ) = z ^ (n : ℤ) * z := by
      rw [Nat.cast_add, Nat.cast_one, zpow_add_one₀ hz]
    rw [h1, h2]
    linear_combination -(a : ℂ) ^ (n + 2) * z ^ (n : ℤ) * hzz
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrel : chebQ (k + 1) (n + 2) a z - (a : ℂ) * (z + z⁻¹) * chebQ (k + 1) (n + 1) a z +
        (a : ℂ) ^ 2 * chebQ (k + 1) n a z = chebQ k n a z := by
      dsimp only [chebQ]
      by_cases h1 : 2 * (k + 1) ≤ n
      · have h2 : 2 * (k + 1) ≤ n + 1 := by omega
        have h3 : 2 * (k + 1) ≤ n + 2 := by omega
        have h4 : 2 * k ≤ n := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        have hm2 : n + 2 - 2 * (k + 1) = (n - 2 * (k + 1)) + 2 := by omega
        have hm1 : n + 1 - 2 * (k + 1) = (n - 2 * (k + 1)) + 1 := by omega
        have hmk : n - 2 * k = (n - 2 * (k + 1)) + 2 := by omega
        rw [hm2, hm1, hmk]
        exact chebP_recurrence k (n - 2 * (k + 1)) a hz
      · by_cases h2 : 2 * (k + 1) ≤ n + 1
        · -- `n = 2*k + 1`
          have h3 : 2 * (k + 1) ≤ n + 2 := by omega
          have h4 : 2 * k ≤ n := by omega
          have hsub0 : n + 1 - 2 * (k + 1) = 0 := by omega
          have hsub1 : n + 2 - 2 * (k + 1) = 1 := by omega
          have hsubk : n - 2 * k = 1 := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, add_zero, hsub0, hsub1, hsubk]
          -- Check `chebP (k+1) 1 - a(z + z⁻¹) chebP (k+1) 0 = chebP k 1` directly!
          dsimp only [chebP]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
            Nat.sub_self, pow_zero, pow_one, mul_one, CharP.cast_eq_zero, zero_sub,
            sub_zero, Nat.cast_one]
          have hb0 : negBinom (k + 2) 0 = 1 := by simp [negBinom]
          have hb0' : negBinom (k + 1) 0 = 1 := by simp [negBinom]
          have hb1 : negBinom (k + 2) 1 = k + 2 := by simp [negBinom]
          have hb1' : negBinom (k + 1) 1 = k + 1 := by simp [negBinom]
          have hbk0 : negBinom k 0 = 1 := by cases k <;> simp [negBinom]
          have hbk1 : negBinom k 1 = k := by cases k <;> simp [negBinom]
          rw [zpow_zero, zpow_one, zpow_neg_one, hb0, hb0', hb1, hb1', hbk0, hbk1]
          push_cast; ring
        · by_cases h3 : 2 * (k + 1) ≤ n + 2
          · -- `n = 2*k`
            have h4 : 2 * k ≤ n := by omega
            have hsub0 : n + 2 - 2 * (k + 1) = 0 := by omega
            have hsubk : n - 2 * k = 0 := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, sub_zero, add_zero, hsub0, hsubk]
            dsimp only [chebP]
            simp [negBinom]
          · have h4 : ¬(2 * k ≤ n) := by omega
            simp [h1, h2, h3, h4]
    calc
      ((a : ℂ) ^ 2 - 1) ^ (k + 1) *
          (chebQ (k + 1) (n + 2) a z - (a : ℂ) * (z + z⁻¹) * chebQ (k + 1) (n + 1) a z +
            chebQ (k + 1) n a z)
          = ((a : ℂ) ^ 2 - 1) ^ (k + 1) *
              ((chebQ (k + 1) (n + 2) a z - (a : ℂ) * (z + z⁻¹) * chebQ (k + 1) (n + 1) a z +
                (a : ℂ) ^ 2 * chebQ (k + 1) n a z) -
                ((a : ℂ) ^ 2 - 1) * chebQ (k + 1) n a z) := by ring
      _ = ((a : ℂ) ^ 2 - 1) ^ (k + 1) * chebQ k n a z -
            ((a : ℂ) ^ 2 - 1) ^ (k + 2) * chebQ (k + 1) n a z := by
            rw [hrel]; ring

/-- Nonnegative-coefficient expansion of `T_n(a cos ω)` in powers of `e^{i ω}`. -/
private noncomputable def chebS (n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ k ∈ Finset.range (n + 1),
    ((a : ℂ) ^ 2 - 1) ^ k * (chebQ k n a z + chebQ k n a z⁻¹)

/-- `chebS n a z = T_n((a / 2) * (z + z⁻¹))` for all `n : ℕ` and `z ≠ 0`. -/
private lemma chebS_eq_chebyshev_T (n : ℕ) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    chebS n a z = (Polynomial.Chebyshev.T ℂ n).eval ((a : ℂ) / 2 * (z + z⁻¹)) := by
  have hrec : ∀ m : ℕ, chebS (m + 2) a z =
      2 * ((a : ℂ) / 2 * (z + z⁻¹)) * chebS (m + 1) a z - chebS m a z := by
    intro m
    have hsum_zero : ∀ w : ℂ, w ≠ 0 →
        ∑ k ∈ Finset.range (m + 3), ((a : ℂ) ^ 2 - 1) ^ k *
          (chebQ k (m + 2) a w - (a : ℂ) * (w + w⁻¹) * chebQ k (m + 1) a w + chebQ k m a w) =
            0 := by
      intro w hw
      have htele : ∀ k ∈ Finset.range (m + 3),
          ((a : ℂ) ^ 2 - 1) ^ k *
            (chebQ k (m + 2) a w - (a : ℂ) * (w + w⁻¹) * chebQ k (m + 1) a w + chebQ k m a w) =
          (if k = 0 then 0 else ((a : ℂ) ^ 2 - 1) ^ k * chebQ (k - 1) m a w) -
            ((a : ℂ) ^ 2 - 1) ^ (k + 1) * chebQ k m a w := fun k _ => chebQ_telescope k m a hw
      rw [Finset.sum_congr rfl htele, Finset.sum_range_succ']
      simp only [↓reduceIte, zero_sub]
      have hinner : ∑ k ∈ Finset.range (m + 2),
          (((a : ℂ) ^ 2 - 1) ^ (k + 1) * chebQ k m a w -
            ((a : ℂ) ^ 2 - 1) ^ (k + 2) * chebQ (k + 1) m a w) =
          ((a : ℂ) ^ 2 - 1) ^ 1 * chebQ 0 m a w -
            ((a : ℂ) ^ 2 - 1) ^ (m + 3) * chebQ (m + 2) m a w :=
        Finset.sum_range_sub'
          (fun k => ((a : ℂ) ^ 2 - 1) ^ (k + 1) * chebQ k m a w) (m + 2)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hinner]
      have hlast : chebQ (m + 2) m a w = 0 := by
        dsimp only [chebQ]; exact ite_eq_right_iff.mpr fun h => by omega
      rw [hlast, mul_zero, sub_zero, pow_one]
      ring
    have hz1 := hsum_zero z hz
    have hz2 := hsum_zero z⁻¹ (inv_ne_zero hz)
    have hinv_add : z⁻¹ + (z⁻¹)⁻¹ = z + z⁻¹ := by rw [inv_inv, add_comm]
    rw [hinv_add] at hz2
    -- Extend `chebS (m + 1)` and `chebS m` sums up to `range (m + 3)` since higher `chebQ` vanish
    have hext1 : chebS (m + 1) a z = (1 / 2 : ℂ) * ∑ k ∈ Finset.range (m + 3),
        ((a : ℂ) ^ 2 - 1) ^ k * (chebQ k (m + 1) a z + chebQ k (m + 1) a z⁻¹) := by
      dsimp only [chebS]
      congr 1
      conv_rhs => rw [show m + 3 = (m + 2) + 1 from rfl, Finset.sum_range_succ]
      have h0 : chebQ (m + 2) (m + 1) a z = 0 := by
        dsimp only [chebQ]; exact ite_eq_right_iff.mpr fun h => by omega
      have h0' : chebQ (m + 2) (m + 1) a z⁻¹ = 0 := by
        dsimp only [chebQ]; exact ite_eq_right_iff.mpr fun h => by omega
      simp [h0, h0']
    have hext0 : chebS m a z = (1 / 2 : ℂ) * ∑ k ∈ Finset.range (m + 3),
        ((a : ℂ) ^ 2 - 1) ^ k * (chebQ k m a z + chebQ k m a z⁻¹) := by
      dsimp only [chebS]
      congr 1
      conv_rhs =>
        rw [show m + 3 = (m + 2) + 1 from rfl, Finset.sum_range_succ,
          show m + 2 = (m + 1) + 1 from rfl, Finset.sum_range_succ]
      have h1 : chebQ (m + 1) m a z = 0 := by
        dsimp only [chebQ]; exact ite_eq_right_iff.mpr fun h => by omega
      have h1' : chebQ (m + 1) m a z⁻¹ = 0 := by
        dsimp only [chebQ]; exact ite_eq_right_iff.mpr fun h => by omega
      have h2 : chebQ (m + 2) m a z = 0 := by
        dsimp only [chebQ]; exact ite_eq_right_iff.mpr fun h => by omega
      have h2' : chebQ (m + 2) m a z⁻¹ = 0 := by
        dsimp only [chebQ]; exact ite_eq_right_iff.mpr fun h => by omega
      simp [h1, h1', h2, h2']
    have hcomb : chebS (m + 2) a z - (a : ℂ) * (z + z⁻¹) * chebS (m + 1) a z + chebS m a z = 0 := by
      rw [hext1, hext0]
      dsimp only [chebS]
      have hsum_add : (1 / 2 : ℂ) *
          (∑ k ∈ Finset.range (m + 3), ((a : ℂ) ^ 2 - 1) ^ k *
            (chebQ k (m + 2) a z - (a : ℂ) * (z + z⁻¹) * chebQ k (m + 1) a z + chebQ k m a z) +
          ∑ k ∈ Finset.range (m + 3), ((a : ℂ) ^ 2 - 1) ^ k *
            (chebQ k (m + 2) a z⁻¹ - (a : ℂ) * (z + z⁻¹) * chebQ k (m + 1) a z⁻¹ +
              chebQ k m a z⁻¹)) = 0 := by rw [hz1, hz2, add_zero, mul_zero]
      rw [← hsum_add]
      simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linear_combination hcomb
  -- 2-step strong induction on `n`
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      dsimp only [chebS, chebQ]
      simp [chebP_zero]
      ring
    | 1 =>
      dsimp only [chebS, chebQ]
      simp [Finset.sum_range_succ, chebP_zero]
      ring
    | m + 2 =>
      rw [hrec m, ih (m + 1) (by omega), ih m (by omega)]
      have hT : Polynomial.Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℂ (m : ℤ) := by
        have h := Polynomial.Chebyshev.T_add_two ℂ (m : ℤ)
        simp only [Nat.cast_add, Nat.cast_one]
        exact h
      rw [hT]
      simp

/-- Unnormalized nonnegative Fourier coefficient of `T_n(a cos ω)` at frequency `j : ℤ`. -/
private noncomputable def dolphChebyshevRawCoeff (n : ℕ) (a : ℝ) (j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1),
    if 2 * k ≤ n then
      (a ^ 2 - 1) ^ k * a ^ (n - 2 * k) *
        ∑ p ∈ Finset.range (n - 2 * k + 1),
          ((negBinom (k + 1) p * negBinom k (n - 2 * k - p) : ℕ) : ℝ) *
            ((if (p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = j then (1 : ℝ) else 0) +
             (if ((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = j then (1 : ℝ) else 0))
    else 0

private lemma dolphChebyshevRawCoeff_nonneg (n : ℕ) {a : ℝ} (ha : 1 ≤ a) (j : ℤ) :
    0 ≤ dolphChebyshevRawCoeff n a j := by
  unfold dolphChebyshevRawCoeff
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · refine mul_nonneg (mul_nonneg (pow_nonneg (by nlinarith) _) (pow_nonneg (by linarith) _)) ?_
    refine Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) ?_
    refine add_nonneg ?_ ?_ <;> split_ifs <;> norm_num
  · exact le_refl 0

private lemma dolphChebyshevRawCoeff_symm (n : ℕ) (a : ℝ) (j : ℤ) :
    dolphChebyshevRawCoeff n a (-j) = dolphChebyshevRawCoeff n a j := by
  unfold dolphChebyshevRawCoeff
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have h1 : ((p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = -j) ↔
        (((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = j) := by omega
    have h2 : (((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = -j) ↔
        ((p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = j) := by omega
    rw [add_comm]
    simp [h1, h2]
  · rfl

/-- Exact Fourier sum identity for `dolphChebyshevRawCoeff`:
`∑_{j=-n}^n dolphChebyshevRawCoeff n a j * e^{-i j ω} = T_n(a cos ω)`. -/
private lemma sum_dolphChebyshevRawCoeff_exp (n : ℕ) (a ω : ℝ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      (dolphChebyshevRawCoeff n a j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ω : ℂ)) =
      (((Polynomial.Chebyshev.T ℝ n).eval (a * Real.cos ω) : ℝ) : ℂ) := by
  let z : ℂ := Complex.exp (-Complex.I * (ω : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hz_pow : ∀ j : ℤ, z ^ j = Complex.exp (-Complex.I * (j : ℂ) * (ω : ℂ)) := fun j => by
    dsimp only [z]
    rw [← Complex.exp_int_mul]
    congr 1; ring
  have hcos : (a : ℂ) / 2 * (z + z⁻¹) = ((a * Real.cos ω : ℝ) : ℂ) := by
    have h1 : z + z⁻¹ = (2 * Real.cos ω : ℂ) := by
      dsimp only [z]
      rw [← Complex.exp_neg, show -(-Complex.I * (ω : ℂ)) = Complex.I * (ω : ℂ) by ring]
      rw [show ((Real.cos ω : ℝ) : ℂ) = Complex.cos (ω : ℂ) from Complex.ofReal_cos ω,
        Complex.cos]
      have harg1 : (ω : ℂ) * Complex.I = Complex.I * (ω : ℂ) := mul_comm _ _
      have harg2 : -(ω : ℂ) * Complex.I = -Complex.I * (ω : ℂ) := by ring
      rw [harg1, harg2]
      ring
    rw [h1]; push_cast; ring
  have hT_map : (((Polynomial.Chebyshev.T ℝ n).eval (a * Real.cos ω) : ℝ) : ℂ) =
      (Polynomial.Chebyshev.T ℂ n).eval ((a * Real.cos ω : ℝ) : ℂ) := by
    rw [← Polynomial.Chebyshev.map_T (Complex.ofRealHom), Polynomial.eval_map]
    simp [Polynomial.eval₂_eq_eval_map]
  rw [hT_map, ← hcos, ← chebS_eq_chebyshev_T n a hz]
  simp_rw [← hz_pow]
  -- Swap the `j` sum inside `chebS`
  unfold dolphChebyshevRawCoeff chebS
  simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [chebQ]
  by_cases hk : 2 * k ≤ n
  · simp only [hk, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    dsimp only [chebP]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    have hmem1 : (p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by
      rw [Finset.mem_Icc]; omega
    have hmem2 : ((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by
      rw [Finset.mem_Icc]; omega
    have hzinv : (z⁻¹) ^ ((p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ)) =
        z ^ (((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ)) := by
      rw [inv_zpow, ← zpow_neg]; congr 1; ring
    have hsum_j : ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        (((if (p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = j then (1 : ℝ) else 0) +
          (if ((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = j then (1 : ℝ) else 0) : ℝ) : ℂ) * z ^ j =
        z ^ ((p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ)) + z ^ (((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ)) := by
      have hsplit : ∀ j : ℤ,
          (((if (p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = j then (1 : ℝ) else 0) +
            (if ((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = j then (1 : ℝ) else 0) : ℝ) : ℂ) * z ^ j =
          (if (p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = j then z ^ j else 0) +
          (if ((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = j then z ^ j else 0) := by
        intro j; split_ifs <;> simp; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [hmem1, hmem2]
    have hfac : ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        ((1 / 2 : ℝ) : ℂ) * (((a : ℂ) ^ 2 - 1) ^ k * (a : ℂ) ^ (n - 2 * k) *
          (((negBinom (k + 1) p * negBinom k (n - 2 * k - p) : ℕ) : ℂ) *
            (((if (p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = j then (1 : ℝ) else 0) +
              (if ((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = j then (1 : ℝ) else 0) : ℝ) : ℂ))) *
          z ^ j =
        ((1 / 2 : ℝ) : ℂ) * (((a : ℂ) ^ 2 - 1) ^ k * (a : ℂ) ^ (n - 2 * k) *
          ((negBinom (k + 1) p * negBinom k (n - 2 * k - p) : ℕ) : ℂ)) *
          ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
            (((if (p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = j then (1 : ℝ) else 0) +
              (if ((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = j then (1 : ℝ) else 0) : ℝ) : ℂ) *
              z ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    calc
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
          ((1 / 2 : ℝ) : ℂ) *
            (((a : ℂ) ^ 2 - 1) ^ k * (a : ℂ) ^ (n - 2 * k) *
              (((negBinom (k + 1) p * negBinom k (n - 2 * k - p) : ℕ) : ℝ) *
              (((if (p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ) = j then (1 : ℝ) else 0) +
                (if ((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ) = j then (1 : ℝ) else 0) : ℝ) : ℂ))) *
            z ^ j
          = ((1 / 2 : ℝ) : ℂ) * (((a : ℂ) ^ 2 - 1) ^ k * (a : ℂ) ^ (n - 2 * k) *
              ((negBinom (k + 1) p * negBinom k (n - 2 * k - p) : ℕ) : ℂ)) *
              (z ^ ((p : ℤ) - ((n - 2 * k - p : ℕ) : ℤ)) +
                z ^ (((n - 2 * k - p : ℕ) : ℤ) - (p : ℤ))) := by
              rw [← hsum_j, ← hfac]
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      _ = _ := by rw [hzinv]; push_cast; ring
  · simp [hk]

/-- Normalized Dolph–Chebyshev Fourier coefficients `c_j` of `T_n(a cos ω) / T_n(a)`. -/
public noncomputable def dolphChebyshevCoeff (n : ℕ) (a : ℝ) (j : ℤ) : ℝ :=
  dolphChebyshevRawCoeff n a j / (Polynomial.Chebyshev.T ℝ n).eval a

/-- `T_n(a) ≥ 1 > 0` for all `n : ℕ` and `a ≥ 1`. -/
public theorem chebyshev_T_ge_one (n : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    1 ≤ (Polynomial.Chebyshev.T ℝ n).eval a := by
  have hcosh : a = Real.cosh (Real.arcosh a) := (Real.cosh_arcosh ha).symm
  rw [hcosh, Polynomial.Chebyshev.T_real_cosh]
  exact Real.one_le_cosh _

/-- Nonnegativity of all normalized Dolph–Chebyshev Fourier coefficients for `a ≥ 1`. -/
public theorem dolphChebyshevCoeff_nonneg (n : ℕ) {a : ℝ} (ha : 1 ≤ a) (j : ℤ) :
    0 ≤ dolphChebyshevCoeff n a j :=
  div_nonneg (dolphChebyshevRawCoeff_nonneg n ha j)
    (le_trans zero_le_one (chebyshev_T_ge_one n ha))

/-- Symmetry `c_{-j} = c_j` of the Dolph–Chebyshev coefficients. -/
public theorem dolphChebyshevCoeff_symm (n : ℕ) (a : ℝ) (j : ℤ) :
    dolphChebyshevCoeff n a (-j) = dolphChebyshevCoeff n a j := by
  simp [dolphChebyshevCoeff, dolphChebyshevRawCoeff_symm]

/-- Exact Fourier representation `∑_{j=-n}^n c_j e^{-i j ω} = T_n(a cos ω) / T_n(a)`. -/
public theorem dolphChebyshevCoeff_fourier (n : ℕ) (a ω : ℝ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      (dolphChebyshevCoeff n a j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ω : ℂ)) =
      (((Polynomial.Chebyshev.T ℝ n).eval (a * Real.cos ω) /
        (Polynomial.Chebyshev.T ℝ n).eval a : ℝ) : ℂ) := by
  unfold dolphChebyshevCoeff
  simp_rw [Complex.ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_dolphChebyshevRawCoeff_exp n a ω]

/-- Normalization `∑_{j=-n}^n c_j = 1` for `a ≥ 1`. -/
public theorem sum_dolphChebyshevCoeff (n : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, dolphChebyshevCoeff n a j = 1 := by
  have h := dolphChebyshevCoeff_fourier n a 0
  rw [Real.cos_zero, mul_one,
    div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (chebyshev_T_ge_one n ha)))] at h
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_one] at h
  rw [← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

/-- Elementary inequality `cos x * cosh x ≤ 1` for `x ∈ [0, π / 2]`. -/
private lemma cos_mul_cosh_le_one {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi / 2) :
    Real.cos x * Real.cosh x ≤ 1 := by
  let f : ℝ → ℝ := fun t => Real.cos t * Real.cosh t
  let g : ℝ → ℝ := fun t => Real.cos t * Real.sinh t - Real.sin t * Real.cosh t
  have hf' : ∀ t, HasDerivAt f (g t) t := fun t => by
    dsimp only [f, g]
    convert (Real.hasDerivAt_cos t).mul (Real.hasDerivAt_cosh t) using 1
    ring
  have hg' : ∀ t, HasDerivAt g (-2 * Real.sin t * Real.sinh t) t := fun t => by
    dsimp only [g]
    have h1 := (Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sinh t)
    have h2 := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cosh t)
    convert h1.sub h2 using 1; ring
  have hg_anti : AntitoneOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hg' t).continuousAt.continuousWithinAt)
      (fun t _ => (hg' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg' t).deriv]
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht.1) (by linarith [ht.2, Real.pi_pos])
    have hsh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr (le_of_lt ht.1)
    nlinarith
  have hf_anti : AntitoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hf' t).continuousAt.continuousWithinAt)
      (fun t _ => (hf' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hf' t).deriv]
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hg_anti ⟨le_refl 0, by positivity⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1)
  have hf0 : f 0 = 1 := by simp [f]
  rw [← hf0]
  exact hf_anti ⟨le_refl 0, by positivity⟩ ⟨hx0, hxπ⟩ hx0

/-- Dolph–Chebyshev window degree bound (`main.tex:361`):
for `0 < Δ < π / 2` and `0 < ε ≤ 1`,
`arcosh(1 / √ε) / arcosh(sec Δ) ≤ (1 / (2 Δ)) * log(4 / ε)`. -/
public theorem dolphChebyshev_window_bound {Δ ε : ℝ}
    (hΔ0 : 0 < Δ) (hΔπ : Δ < Real.pi / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.arcosh (1 / Real.sqrt ε) / Real.arcosh ((Real.cos Δ)⁻¹) ≤
      1 / (2 * Δ) * Real.log (4 / ε) := by
  have hcos_pos : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hΔπ⟩
  have hcos_lt_one : Real.cos Δ < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
      ⟨le_of_lt hΔ0, by linarith [Real.pi_pos]⟩ hΔ0
    simpa [Real.cos_zero] using h
  have hsec_gt : 1 < (Real.cos Δ)⁻¹ := (one_lt_inv₀ hcos_pos).mpr hcos_lt_one
  have hcosh_le : Real.cosh Δ ≤ (Real.cos Δ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hcos_pos]
    linarith [cos_mul_cosh_le_one (le_of_lt hΔ0) (le_of_lt hΔπ)]
  have hden : Δ ≤ Real.arcosh ((Real.cos Δ)⁻¹) := by
    calc
      Δ = Real.arcosh (Real.cosh Δ) := (Real.arcosh_cosh (le_of_lt hΔ0)).symm
      _ ≤ Real.arcosh ((Real.cos Δ)⁻¹) :=
        Real.strictMonoOn_arcosh.monotoneOn (Real.cosh_pos Δ) (lt_trans zero_lt_one hsec_gt)
          hcosh_le
  have hx_ge : 1 ≤ 1 / Real.sqrt ε := by
    rw [one_le_div (Real.sqrt_pos.mpr hε0)]
    exact Real.sqrt_le_one.mpr hε1
  have hnum : Real.arcosh (1 / Real.sqrt ε) ≤ (1 / 2) * Real.log (4 / ε) := by
    have hexp_le : Real.exp (Real.arcosh (1 / Real.sqrt ε)) ≤ 2 / Real.sqrt ε := by
      rw [Real.exp_arcosh hx_ge]
      have hsq : Real.sqrt ((1 / Real.sqrt ε) ^ 2 - 1) ≤ 1 / Real.sqrt ε := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by linarith⟩
      have hsum : 1 / Real.sqrt ε + 1 / Real.sqrt ε = 2 / Real.sqrt ε := by ring
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    have h2 : (2 / Real.sqrt ε) ^ 2 = 4 / ε := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hε0)]; norm_num
    have hlog2 : Real.log (2 / Real.sqrt ε) = (1 / 2) * Real.log (4 / ε) := by
      rw [← h2, Real.log_pow]; push_cast; ring
    linarith
  have hden_pos : 0 < Real.arcosh ((Real.cos Δ)⁻¹) := Real.arcosh_pos hsec_gt
  calc
    Real.arcosh (1 / Real.sqrt ε) / Real.arcosh ((Real.cos Δ)⁻¹)
        ≤ ((1 / 2) * Real.log (4 / ε)) / Δ := by
          refine div_le_div₀ (by
            have h4 : 1 ≤ 4 / ε := by rw [one_le_div hε0]; linarith
            exact mul_nonneg (by norm_num) (Real.log_nonneg h4)) hnum hΔ0 hden
    _ = 1 / (2 * Δ) * Real.log (4 / ε) := by ring

end DolphChebyshevFilter

section Theorem6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealT6 : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- **Theorem 6** (`\label{eigenstateFiltering}`, `main.tex:302-317`):
Given a Hermitian Hamiltonian `H` with `‖H‖ ≤ 1`, `0` in its spectrum, gap `Δ > 0` satisfying
`[-Δ, Δ] ∩ σ(H) = {0}`, orthogonal eigenprojector `P` for eigenvalue `0` (`Q = 1 - P`), a
block-diagonal density matrix `ρ = P ρ₀ P + Q ρ₁ Q` with `Tr(P ρ₀) > 1/2` preparable at cost
`T₀ ≥ 0`, and tolerance `ε > 0`, the Dolph–Chebyshev filter implemented via two-ancilla-qubit LCU
(Lemma 8) prepares a post-selected density matrix `ρ₂` with fidelity `Tr(P ρ₂) ≥ 1 - ε`, success
probability `p_succ ≥ Tr(P ρ₀) > 1/2`, and expected repeat-until-success cost
`(T₀ + 3 n) / p_succ ≤ 2 T₀ + (3 / Δ) log(4 / min(ε, 1)) + 6` (i.e., `O(T₀ + Δ⁻¹ log(1 / ε))`). -/
public theorem theorem_eigenstateFiltering
    {H ρ ρ₀ ρ₁ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hH_norm : ‖H‖ ≤ 1)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ i : ι, |hH.eigenvalues i| < Δ → hH.eigenvalues i = 0)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hρ_block : ρ = eigenprojector H hH 0 * ρ₀ * eigenprojector H hH 0 +
      eigenprojectorCompl H hH 0 * ρ₁ * eigenprojectorCompl H hH 0)
    (hPρ₀_gt : 1 / 2 < (Matrix.trace (eigenprojector H hH 0 * ρ₀)).re)
    {T₀ ε : ℝ} (hT₀ : 0 ≤ T₀) (hε : 0 < ε) :
    let P := eigenprojector H hH 0
    ∃ (n : ℕ) (a : ℤ → ℂ) (ρ₂ : Matrix ι ι ℂ),
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 = 1) ∧
      let K := lcuOp n a 1 H
      let pSucc := (Matrix.trace (K * ρ * Kᴴ)).re
      -- `K` is realizable with 2 ancilla qubits at evolution cost `3 * n` (Lemma 8)
      (0 < pSucc) ∧
      ((Matrix.trace (P * ρ₀)).re ≤ pSucc) ∧
      (ρ₂ = ((pSucc : ℝ)⁻¹ : ℂ) • (K * ρ * Kᴴ)) ∧
      Cslib.Quantum.IsDensityMatrix ρ₂ ∧
      1 - ε ≤ (Matrix.trace (P * ρ₂)).re ∧
      (T₀ + 3 * (n : ℝ)) / pSucc ≤ 2 * T₀ + (3 / Δ) * Real.log (4 / min ε 1) + 6 := by
  dsimp only
  let P := eigenprojector H hH 0
  let Q := eigenprojectorCompl H hH 0
  have hP_proj : IsOrthogonalProjector P := isOrthogonalProjector_eigenprojector H hH 0
  have hQ_proj : IsOrthogonalProjector Q := isOrthogonalProjector_eigenprojectorCompl H hH 0
  have hPQ : P * Q = 0 := by
    dsimp only [P, Q]; rw [eigenprojectorCompl_eq_one_sub]; exact hP_proj.mul_complement
  have hQP : Q * P = 0 := by
    dsimp only [P, Q]; rw [eigenprojectorCompl_eq_one_sub]; exact hP_proj.complement_mul
  -- `P * ρ * P = P * ρ₀ * P`, so `Tr(P * ρ) = Tr(P * ρ₀)`
  have hPρP : P * ρ * P = P * ρ₀ * P := by
    rw [hρ_block, Matrix.mul_add, Matrix.add_mul]
    have h1 : P * (P * ρ₀ * P) * P = P * ρ₀ * P := by
      calc
        P * (P * ρ₀ * P) * P = (P * P) * ρ₀ * (P * P) := by simp [Matrix.mul_assoc]
        _ = P * ρ₀ * P := by rw [hP_proj.mul_self]
    have h2 : P * (Q * ρ₁ * Q) * P = 0 := by
      calc
        P * (Q * ρ₁ * Q) * P = (P * Q) * ρ₁ * (Q * P) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPQ, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, add_zero]
  have htr_Pρ : Matrix.trace (P * ρ) = Matrix.trace (P * ρ₀) := by
    calc
      Matrix.trace (P * ρ) = Matrix.trace ((P * P) * ρ) := by rw [hP_proj.mul_self]
      _ = Matrix.trace (P * ρ * P) := (Matrix.trace_mul_cycle P ρ P).symm
      _ = Matrix.trace (P * ρ₀ * P) := by rw [hPρP]
      _ = Matrix.trace ((P * P) * ρ₀) := Matrix.trace_mul_cycle P ρ₀ P
      _ = Matrix.trace (P * ρ₀) := by rw [hP_proj.mul_self]
  -- All eigenvalues of `H` satisfy `|ω_i| ≤ 1` since `‖H‖ ≤ 1`
  have heig_le_one : ∀ i : ι, |hH.eigenvalues i| ≤ 1 := fun i =>
    (l2_opNorm_hermitian_le_iff hH zero_le_one).mp hH_norm i
  -- Choose effective gap `Δ' = min Δ 1 ∈ (0, 1]` and `ε' = min ε 1 ∈ (0, 1]`
  let Δ' : ℝ := min Δ 1
  let ε' : ℝ := min ε 1
  have hΔ'_pos : 0 < Δ' := lt_min hΔ zero_lt_one
  have hΔ'_le_one : Δ' ≤ 1 := min_le_right _ _
  have hΔ'_lt_pi2 : Δ' < Real.pi / 2 := lt_of_le_of_lt hΔ'_le_one (by linarith [Real.pi_gt_three])
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_one : ε' ≤ 1 := min_le_right _ _
  have hcos_pos : 0 < Real.cos Δ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hΔ'_lt_pi2⟩
  have hcos_lt_one : Real.cos Δ' < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
      ⟨le_of_lt hΔ'_pos, by linarith [Real.pi_pos]⟩ hΔ'_pos
    simpa [Real.cos_zero] using h
  let aSec : ℝ := (Real.cos Δ')⁻¹
  have haSec_gt : 1 < aSec := (one_lt_inv₀ hcos_pos).mpr hcos_lt_one
  -- Choose `n = ⌈arcosh(1 / √ε') / arcosh(sec Δ')⌉` when `Δ ≤ 1`, and `n = 0` when `1 < Δ`
  by_cases hΔ_gt1 : 1 < Δ
  · -- When `Δ > 1`, every eigenvalue `ω_i` has `|ω_i| ≤ 1 < Δ`, so `ω_i = 0`, `P = 1`, `n = 0`!
    have hP_one : P = 1 := by
      have hall0 : ∀ i : ι, hH.eigenvalues i = 0 :=
        fun i => hgap i (lt_of_le_of_lt (heig_le_one i) hΔ_gt1)
      rw [show P = eigenprojector H hH 0 from rfl, eigenprojector_eq_conj_diagonal]
      have hdiag1 : Matrix.diagonal (fun i : ι => if hH.eigenvalues i = 0 then (1 : ℂ) else 0) =
        1 := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hall0 i]
      rw [hdiag1, Matrix.mul_one]
      exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    let a : ℤ → ℂ := fun k => if k = 0 then 1 else 0
    refine ⟨0, a, ρ, ?_, ?_⟩
    · simp [a]
    · have hK1 : lcuOp 0 a 1 H = 1 := by rw [lcuOp_zero]; simp [a]
      have hpSucc : (Matrix.trace (lcuOp 0 a 1 H * ρ * (lcuOp 0 a 1 H)ᴴ)).re = 1 := by
        rw [hK1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hρ.2]; simp
      have htrPρ₀ : (Matrix.trace (P * ρ₀)).re = 1 := by
        rw [← htr_Pρ, hP_one, Matrix.one_mul, hρ.2]; simp
      have hlog_nn : 0 ≤ Real.log (4 / ε') := Real.log_nonneg (by rw [one_le_div hε'_pos]; linarith)
      refine ⟨by linarith, by linarith, ?_, hρ, ?_, ?_⟩
      · rw [hpSucc, hK1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; simp
      · rw [show eigenprojector H hH 0 = P from rfl, hP_one, Matrix.one_mul, hρ.2]; simp; linarith
      · rw [hpSucc, div_one]; simp only [Nat.cast_zero, mul_zero, add_zero]
        have hterm : 0 ≤ 3 / Δ * Real.log (4 / ε') := mul_nonneg (by positivity) hlog_nn
        linarith
  · -- Main case: `0 < Δ ≤ 1`, so `Δ' = Δ`
    have hΔ_le1 : Δ ≤ 1 := not_lt.mp hΔ_gt1
    have hΔ'_eq : Δ' = Δ := min_eq_left hΔ_le1
    let n : ℕ := Nat.ceil (Real.arcosh (1 / Real.sqrt ε') / Real.arcosh aSec)
    let a : ℤ → ℂ := fun k => (Real.sqrt (dolphChebyshevCoeff n aSec k) : ℂ)
    have ha_norm : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 = 1 := by
      have h1 : ∀ k : ℤ, ‖a k‖ ^ 2 = dolphChebyshevCoeff n aSec k := fun k => by
        dsimp only [a]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (dolphChebyshevCoeff_nonneg n (le_of_lt haSec_gt) k)]
      simp_rw [h1]
      exact sum_dolphChebyshevCoeff n (le_of_lt haSec_gt)
    let K : Matrix ι ι ℂ := lcuOp n a 1 H
    -- Spectral form of `K`: `K = U diag(A(ω_i)) Uᴴ` where `A(ω) = T_n(aSec * cos ω) / T_n(aSec)`
    let A : ℝ → ℝ := fun ω =>
      (Polynomial.Chebyshev.T ℝ n).eval (aSec * Real.cos ω) /
        (Polynomial.Chebyshev.T ℝ n).eval aSec
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hK_spec : K = U * Matrix.diagonal (fun i => (A (hH.eigenvalues i) : ℂ)) * Uᴴ := by
      dsimp only [K]
      rw [lcuOp_eq_sum]
      have hterm : ∀ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((‖a k‖ ^ 2 : ℝ) : ℂ) • NormedSpace.exp ((-Complex.I * ((1 : ℝ) : ℂ) * (k : ℂ)) • H) =
          U * Matrix.diagonal (fun i =>
            (dolphChebyshevCoeff n aSec k : ℂ) *
              Complex.exp (-Complex.I * (k : ℂ) * (hH.eigenvalues i : ℂ))) * Uᴴ := by
        intro k _
        have hnormk : ‖a k‖ ^ 2 = dolphChebyshevCoeff n aSec k := by
          dsimp only [a]
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (dolphChebyshevCoeff_nonneg n (le_of_lt haSec_gt) k)]
        rw [hnormk]
        have hexp : NormedSpace.exp ((-Complex.I * ((1 : ℝ) : ℂ) * (k : ℂ)) • H) =
            U * Matrix.diagonal (fun i =>
              Complex.exp (-Complex.I * (k : ℂ) * (hH.eigenvalues i : ℂ))) * Uᴴ := by
          have h := matrixExp_hermitian_spectral hH (k : ℝ)
          have h1 : ((-Complex.I * ((1 : ℝ) : ℂ) * (k : ℂ)) • H) =
              (-Complex.I * ((k : ℝ) : ℂ)) • H := by congr 1; push_cast; ring
          rw [h1, h]
          congr 2
        rw [hexp, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        rfl
      rw [Finset.sum_congr rfl hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
      congr 2
      ext i j
      simp only [Matrix.sum_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        exact dolphChebyshevCoeff_fourier n aSec (hH.eigenvalues i)
      · simp [hij]
    -- `K` is Hermitian, `K * P = P`, `P * K = P`, `K` commutes with `P` and `Q`
    have hA0 : A 0 = 1 := by
      dsimp only [A]; rw [Real.cos_zero, mul_one]
      exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one
        (chebyshev_T_ge_one n (le_of_lt haSec_gt))))
    have hK_herm : K.IsHermitian := by
      rw [hK_spec]
      ext i j
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      have hstar : (star fun k => (A (hH.eigenvalues k) : ℂ)) =
          fun k => (A (hH.eigenvalues k) : ℂ) := by
        ext k; simp
      rw [hstar]
    have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hKP : K * P = P := by
      rw [hK_spec, show P = eigenprojector H hH 0 from rfl, eigenprojector_eq_conj_diagonal]
      calc
        U * Matrix.diagonal (fun i => (A (hH.eigenvalues i) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (1 : ℂ) else 0) * Uᴴ)
            = U * (Matrix.diagonal (fun i => (A (hH.eigenvalues i) : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (1 : ℂ) else 0)) * Uᴴ := by
                simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (1 : ℂ) else 0) * Uᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              have hdiag : (fun i => (A (hH.eigenvalues i) : ℂ) *
                  if hH.eigenvalues i = 0 then (1 : ℂ) else 0) =
                  fun i => if hH.eigenvalues i = 0 then (1 : ℂ) else 0 := by
                ext i; by_cases hi : hH.eigenvalues i = 0 <;> simp [hi, hA0]
              rw [hdiag]
    have hPK : P * K = P := by
      have h := congrArg Matrix.conjTranspose hKP
      rwa [Matrix.conjTranspose_mul, hP_proj.isHermitian.eq, hK_herm.eq] at h
    -- Off-eigenspace bound `|A(ω_i)|² ≤ ε'` for every `i` with `hH.eigenvalues i ≠ 0`
    have hA_off : ∀ i : ι, hH.eigenvalues i ≠ 0 → A (hH.eigenvalues i) ^ 2 ≤ ε' := by
      intro i hi
      have hge : Δ ≤ |hH.eigenvalues i| := not_lt.mp fun hlt => hi (hgap i hlt)
      have hle1 : |hH.eigenvalues i| ≤ 1 := heig_le_one i
      have hcos_le : Real.cos (hH.eigenvalues i) ≤ Real.cos Δ := by
        rw [← Real.cos_abs (hH.eigenvalues i)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨le_of_lt hΔ, by linarith [Real.pi_gt_three]⟩
          ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩ hge
      have hcos_nn : 0 ≤ Real.cos (hH.eigenvalues i) := by
        rw [← Real.cos_abs (hH.eigenvalues i)]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (hH.eigenvalues i),
          Real.pi_gt_three],
          by linarith [Real.pi_gt_three]⟩
      have hx_mem : aSec * Real.cos (hH.eigenvalues i) ∈ Set.Icc (-1 : ℝ) 1 := by
        have hpos : 0 ≤ aSec * Real.cos (hH.eigenvalues i) :=
          mul_nonneg (by linarith) hcos_nn
        have hle : aSec * Real.cos (hH.eigenvalues i) ≤ 1 := by
          dsimp only [aSec]
          rw [inv_mul_le_iff₀ hcos_pos, mul_one]
          rwa [hΔ'_eq]
        exact ⟨by linarith, hle⟩
      have hT_le1 : |(Polynomial.Chebyshev.T ℝ n).eval (aSec * Real.cos (hH.eigenvalues i))| ≤
        1 := by
        let θ := Real.arccos (aSec * Real.cos (hH.eigenvalues i))
        have hθ : Real.cos θ = aSec * Real.cos (hH.eigenvalues i) :=
          Real.cos_arccos hx_mem.1 hx_mem.2
        rw [← hθ, Polynomial.Chebyshev.T_real_cos]
        exact Real.abs_cos_le_one _
      have hT_den : 1 / Real.sqrt ε' ≤ (Polynomial.Chebyshev.T ℝ n).eval aSec := by
        have hcosh : aSec = Real.cosh (Real.arcosh aSec) :=
          (Real.cosh_arcosh (le_of_lt haSec_gt)).symm
        rw [hcosh, Polynomial.Chebyshev.T_real_cosh]
        have hn_ge : Real.arcosh (1 / Real.sqrt ε') ≤ (n : ℝ) * Real.arcosh aSec := by
          have harc_pos : 0 < Real.arcosh aSec := Real.arcosh_pos haSec_gt
          exact (div_le_iff₀ harc_pos).mp (Nat.le_ceil _)
        have hge1 : 1 ≤ 1 / Real.sqrt ε' := by
          rw [one_le_div (Real.sqrt_pos.mpr hε'_pos)]
          exact Real.sqrt_le_one.mpr hε'_le_one
        have hmono : Real.cosh (Real.arcosh (1 / Real.sqrt ε')) ≤
            Real.cosh ((n : ℝ) * Real.arcosh aSec) := by
          have hnn : 0 ≤ Real.arcosh (1 / Real.sqrt ε') := Real.arcosh_nonneg hge1
          exact Real.cosh_le_cosh.mpr (by
            rw [abs_of_nonneg hnn, abs_of_nonneg (le_trans hnn hn_ge)]; exact hn_ge)
        rw [Real.cosh_arcosh hge1] at hmono
        simpa [Int.cast_natCast] using hmono
      have hden_pos : 0 < (Polynomial.Chebyshev.T ℝ n).eval aSec :=
        lt_of_lt_of_le (by positivity) hT_den
      have hA_abs : |A (hH.eigenvalues i)| ≤ Real.sqrt ε' := by
        dsimp only [A]
        rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        have h1 : 1 ≤ Real.sqrt ε' * (Polynomial.Chebyshev.T ℝ n).eval aSec := by
          have := (div_le_iff₀ (Real.sqrt_pos.mpr hε'_pos)).mp hT_den
          linarith
        linarith
      calc
        A (hH.eigenvalues i) ^ 2 = |A (hH.eigenvalues i)| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt ε' ^ 2 := by
          nlinarith [abs_nonneg (A (hH.eigenvalues i)), Real.sqrt_nonneg ε']
        _ = ε' := Real.sq_sqrt (le_of_lt hε'_pos)
    -- Bound `‖K * Q‖ ≤ √ε'` and compute `K * ρ * Kᴴ = P ρ P + (K Q) ρ (K Q)ᴴ`
    have hKQ_norm : ‖K * Q‖ ≤ Real.sqrt ε' := by
      have hKQ_spec : K * Q = U * Matrix.diagonal (fun i =>
          if hH.eigenvalues i = 0 then (0 : ℂ) else (A (hH.eigenvalues i) : ℂ)) * Uᴴ := by
        rw [hK_spec, show Q = eigenprojectorCompl H hH 0 from rfl,
          eigenprojectorCompl_eq_conj_diagonal]
        calc
          U * Matrix.diagonal (fun i => (A (hH.eigenvalues i) : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ)
              = U * (Matrix.diagonal (fun i => (A (hH.eigenvalues i) : ℂ)) * (Uᴴ * U) *
                  Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (0 : ℂ) else 1)) * Uᴴ := by
                  simp [Matrix.mul_assoc]
          _ = _ := by
                rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                have hdiag : (fun i => (A (hH.eigenvalues i) : ℂ) *
                    if hH.eigenvalues i = 0 then (0 : ℂ) else 1) =
                    fun i => if hH.eigenvalues i = 0 then (0 : ℂ)
                      else (A (hH.eigenvalues i) : ℂ) := by
                  ext i; by_cases hi : hH.eigenvalues i = 0 <;> simp [hi]
                rw [hdiag]
      rw [hKQ_spec]
      -- Use unitary invariance `‖U D Uᴴ‖ = ‖D‖`
      have h1 := l2_opNorm_conj_unitary (hH.eigenvectorUnitary : Matrix ι ι ℂ)
        hH.eigenvectorUnitary.2
        (Matrix.diagonal fun i =>
          if hH.eigenvalues i = 0 then (0 : ℂ) else (A (hH.eigenvalues i) : ℂ))
      change ‖(hH.eigenvectorUnitary : Matrix ι ι ℂ) * _ *
          (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ‖ ≤ Real.sqrt ε'
      rw [h1]
      have hD_herm : (Matrix.diagonal fun i =>
          if hH.eigenvalues i = 0 then (0 : ℂ) else (A (hH.eigenvalues i) : ℂ)).IsHermitian := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.conjTranspose_apply]
          split_ifs <;> simp
        · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
      rw [l2_opNorm_hermitian_le_iff hD_herm (Real.sqrt_nonneg ε')]
      intro i
      -- Every eigenvalue of `diagonal d` is one of the real diagonal entries
      have hmem : hD_herm.eigenvalues i ∈ Set.range (fun k : ι =>
          if hH.eigenvalues k = 0 then (0 : ℝ) else A (hH.eigenvalues k)) := by
        -- Directly evaluate `(D - λ I) v = 0` on eigenvector `v`
        let v : ι → ℂ := (hD_herm.eigenvectorBasis i : EuclideanSpace ℂ ι)
        have hv_ne : v ≠ 0 := by
          have hnorm := hD_herm.eigenvectorBasis.orthonormal.1 i
          intro h0
          have : (‖(hD_herm.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ : ℝ) = 0 := by
            rw [show (hD_herm.eigenvectorBasis i : EuclideanSpace ℂ ι) =
              WithLp.toLp 2 v from rfl, h0]; simp
          linarith
        obtain ⟨k, hk⟩ : ∃ k : ι, v k ≠ 0 := Function.ne_iff.mp hv_ne
        have heig_v := hD_herm.mulVec_eigenvectorBasis i
        have hcomp := congrFun heig_v k
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, RCLike.real_smul_eq_coe_mul] at hcomp
        have hdiag_eq : (if hH.eigenvalues k = 0 then (0 : ℂ) else (A (hH.eigenvalues k) : ℂ)) =
            (hD_herm.eigenvalues i : ℂ) := mul_right_cancel₀ hk hcomp
        refine ⟨k, ?_⟩
        by_cases hk0 : hH.eigenvalues k = 0
        · simp only [hk0, ↓reduceIte] at hdiag_eq ⊢
          exact Complex.ofReal_injective hdiag_eq
        · simp only [hk0, ↓reduceIte] at hdiag_eq ⊢
          exact Complex.ofReal_injective hdiag_eq
      rcases hmem with ⟨k, hk⟩
      rw [← hk]
      by_cases hk0 : hH.eigenvalues k = 0
      · simp [hk0, Real.sqrt_nonneg]
      · simp only [hk0, ↓reduceIte]
        have hsq := hA_off k hk0
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
    -- Decompose `K * ρ * Kᴴ = P ρ P + (K Q) ρ (K Q)ᴴ`
    have hKρK_split : K * ρ * Kᴴ = P * ρ * P + (K * Q) * ρ * (K * Q)ᴴ := by
      have hQρQ : Q * ρ * Q = Q * ρ₁ * Q := by
        rw [hρ_block, Matrix.mul_add, Matrix.add_mul]
        have h1 : Q * (P * ρ₀ * P) * Q = 0 := by
          calc
            Q * (P * ρ₀ * P) * Q = (Q * P) * ρ₀ * (P * Q) := by simp [Matrix.mul_assoc]
            _ = 0 := by rw [hQP, Matrix.zero_mul, Matrix.zero_mul]
        have h2 : Q * (Q * ρ₁ * Q) * Q = Q * ρ₁ * Q := by
          calc
            Q * (Q * ρ₁ * Q) * Q = (Q * Q) * ρ₁ * (Q * Q) := by simp [Matrix.mul_assoc]
            _ = Q * ρ₁ * Q := by rw [hQ_proj.mul_self]
        rw [h1, h2, zero_add]
      have hρ_id : ρ = P * ρ * P + Q * ρ * Q := by rw [hPρP, hQρQ, hρ_block]
      conv_lhs => rw [hρ_id]
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc
          K * (P * ρ * P) * Kᴴ = (K * P) * ρ * (P * Kᴴ) := by simp [Matrix.mul_assoc]
          _ = P * ρ * P := by rw [hK_herm.eq, hKP, hPK]
      · rw [Matrix.conjTranspose_mul, hQ_proj.isHermitian.eq]
        simp [Matrix.mul_assoc]
    -- Compute `pP = Tr(P ρ P)`, `pQ = Tr((K Q) ρ (K Q)ᴴ)`, `pSucc = pP + pQ`
    let pP : ℝ := (Matrix.trace (P * ρ * P)).re
    let pQ : ℝ := (Matrix.trace ((K * Q) * ρ * (K * Q)ᴴ)).re
    have hpP_eq : pP = (Matrix.trace (P * ρ₀)).re := by
      dsimp only [pP]
      have h : Matrix.trace (P * ρ * P) = Matrix.trace (P * ρ) := by
        rw [Matrix.trace_mul_cycle, hP_proj.mul_self]
      rw [h, htr_Pρ]
    have hpQ_nonneg : 0 ≤ pQ := by
      have hpsd : ((K * Q) * ρ * (K * Q)ᴴ).PosSemidef := by
        simpa [Matrix.conjTranspose_conjTranspose] using hρ.1.conjTranspose_mul_mul_same (K * Q)ᴴ
      exact (Complex.le_def.mp hpsd.trace_nonneg).1
    have hpQ_le : pQ ≤ ε' * (1 - pP) := by
      have hQρQ_psd : (Q * ρ * Q).PosSemidef := by
        have h := hρ.1.conjTranspose_mul_mul_same Q
        rwa [hQ_proj.isHermitian.eq] at h
      have htr_QρQ : (Matrix.trace (Q * ρ * Q)).re = 1 - pP := by
        have h1 : Matrix.trace (Q * ρ * Q) = Matrix.trace (Q * ρ) := by
          rw [Matrix.trace_mul_cycle, hQ_proj.mul_self]
        have h2 : Matrix.trace (P * ρ * P) = Matrix.trace (P * ρ) := by
          rw [Matrix.trace_mul_cycle, hP_proj.mul_self]
        dsimp only [pP]
        rw [h1, h2, show Q = 1 - P from eigenprojectorCompl_eq_one_sub H hH 0, Matrix.sub_mul,
          Matrix.one_mul, Matrix.trace_sub, hρ.2, Complex.sub_re, Complex.one_re]
      have htr_eq : Matrix.trace ((K * Q) * ρ * (K * Q)ᴴ) =
          Matrix.trace (((K * Q)ᴴ * (K * Q)) * (Q * ρ * Q)) := by
        calc
          Matrix.trace ((K * Q) * ρ * (K * Q)ᴴ)
              = Matrix.trace ((K * (Q * Q)) * ρ * ((Q * Q) * Kᴴ)) := by
                  rw [hQ_proj.mul_self, Matrix.conjTranspose_mul, hQ_proj.isHermitian.eq]
          _ = Matrix.trace ((K * Q) * (Q * ρ * Q) * (K * Q)ᴴ) := by
                rw [Matrix.conjTranspose_mul, hQ_proj.isHermitian.eq]
                simp [Matrix.mul_assoc]
          _ = Matrix.trace (((K * Q)ᴴ * (K * Q)) * (Q * ρ * Q)) :=
                Matrix.trace_mul_cycle (K * Q) (Q * ρ * Q) (K * Q)ᴴ
      have hbound := norm_trace_mul_le_of_posSemidef ((K * Q)ᴴ * (K * Q)) hQρQ_psd
      have hnorm_sq : ‖(K * Q)ᴴ * (K * Q)‖ ≤ ε' := by
        calc
          ‖(K * Q)ᴴ * (K * Q)‖ ≤ ‖(K * Q)ᴴ‖ * ‖K * Q‖ := norm_mul_le _ _
          _ = ‖K * Q‖ * ‖K * Q‖ := by
                have hstar : ‖(K * Q)ᴴ‖ = ‖K * Q‖ := norm_star (K * Q)
                rw [hstar]
          _ ≤ Real.sqrt ε' * Real.sqrt ε' :=
                mul_le_mul hKQ_norm hKQ_norm (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = ε' := Real.mul_self_sqrt (le_of_lt hε'_pos)
      calc
        pQ ≤ ‖Matrix.trace ((K * Q) * ρ * (K * Q)ᴴ)‖ := Complex.re_le_norm _
        _ = ‖Matrix.trace (((K * Q)ᴴ * (K * Q)) * (Q * ρ * Q))‖ := by rw [htr_eq]
        _ ≤ ‖(K * Q)ᴴ * (K * Q)‖ * (Matrix.trace (Q * ρ * Q)).re := hbound
        _ = ‖(K * Q)ᴴ * (K * Q)‖ * (1 - pP) := by rw [htr_QρQ]
        _ ≤ ε' * (1 - pP) := mul_le_mul_of_nonneg_right hnorm_sq
              (by rw [← htr_QρQ]; exact (Complex.le_def.mp hQρQ_psd.trace_nonneg).1)
    let pSucc : ℝ := (Matrix.trace (K * ρ * Kᴴ)).re
    have hpSucc_eq : pSucc = pP + pQ := by
      dsimp only [pSucc, pP, pQ]
      rw [hKρK_split, Matrix.trace_add, Complex.add_re]
    have hpSucc_ge : (Matrix.trace (P * ρ₀)).re ≤ pSucc := by
      linarith [hpSucc_eq, hpP_eq, hpQ_nonneg]
    have hpSucc_pos : 0 < pSucc := by linarith [hPρ₀_gt, hpSucc_ge]
    let ρ₂ : Matrix ι ι ℂ := ((pSucc : ℝ)⁻¹ : ℂ) • (K * ρ * Kᴴ)
    -- `ρ₂` is a density matrix
    have hKρK_psd : (K * ρ * Kᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using hρ.1.conjTranspose_mul_mul_same Kᴴ
    have hKρK_tr_real : Matrix.trace (K * ρ * Kᴴ) = (pSucc : ℂ) := by
      have him : (Matrix.trace (K * ρ * Kᴴ)).im = 0 :=
        (Complex.le_def.mp hKρK_psd.trace_nonneg).2.symm
      exact Complex.ext rfl (by simp [him])
    have hρ₂_dm : Cslib.Quantum.IsDensityMatrix ρ₂ := by
      refine ⟨?_, ?_⟩
      · have hsmul : ((pSucc : ℝ)⁻¹ : ℂ) • (K * ρ * Kᴴ) =
            (pSucc⁻¹ : ℝ) • (K * ρ * Kᴴ) := by
          ext i j; simp [Complex.real_smul]
        rw [show ρ₂ = ((pSucc : ℝ)⁻¹ : ℂ) • (K * ρ * Kᴴ) from rfl, hsmul]
        exact hKρK_psd.smul (inv_nonneg.mpr (le_of_lt hpSucc_pos))
      · dsimp only [ρ₂]
        rw [Matrix.trace_smul, smul_eq_mul, hKρK_tr_real]
        exact inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hpSucc_pos)
    -- Fidelity bound `1 - ε ≤ (Tr(P * ρ₂)).re`
    have hfid : 1 - ε ≤ (Matrix.trace (P * ρ₂)).re := by
      have hPKρK : P * (K * ρ * Kᴴ) = P * ρ * P := by
        rw [hKρK_split, Matrix.mul_add]
        have h1 : P * (P * ρ * P) = P * ρ * P := by
          calc
            P * (P * ρ * P) = (P * P) * ρ * P := by simp [Matrix.mul_assoc]
            _ = P * ρ * P := by rw [hP_proj.mul_self]
        have h2 : P * ((K * Q) * ρ * (K * Q)ᴴ) = 0 := by
          have hPKQ : P * (K * Q) = 0 := by rw [← Matrix.mul_assoc, hPK, hPQ]
          calc
            P * ((K * Q) * ρ * (K * Q)ᴴ) = (P * (K * Q)) * ρ * (K * Q)ᴴ := by
              simp [Matrix.mul_assoc]
            _ = 0 := by rw [hPKQ, Matrix.zero_mul, Matrix.zero_mul]
        rw [h1, h2, add_zero]
      have htr_Pρ₂ : (Matrix.trace (P * ρ₂)).re = pP / pSucc := by
        dsimp only [ρ₂]
        rw [Matrix.mul_smul, Matrix.trace_smul, hPKρK, smul_eq_mul, ← Complex.ofReal_inv,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          div_eq_inv_mul]
      rw [htr_Pρ₂, le_div_iff₀ hpSucc_pos, hpSucc_eq]
      have hε'_le : ε' ≤ ε := min_le_left _ _
      have hpP_gt_half : 1 / 2 < pP := by linarith [hpP_eq, hPρ₀_gt]
      -- `(1 - ε)(pP + pQ) ≤ pP ↔ pQ ≤ ε (pP + pQ) / (1 - ε)` — even simpler:
      -- `pQ ≤ ε' (1 - pP) ≤ ε (1 - pP) ≤ ε pP` since `1 - pP < 1/2 < pP`!
      have h1 : pQ ≤ ε * pP := by
        have h2 : 1 - pP ≤ pP := by linarith
        have h3 : 0 ≤ 1 - pP := by
          have hP_le1 : pP ≤ 1 := by
            rw [hpP_eq, ← htr_Pρ]
            exact (trace_mul_projector_isReal_and_bounds hP_proj hρ).2.2
          linarith
        calc
          pQ ≤ ε' * (1 - pP) := hpQ_le
          _ ≤ ε * (1 - pP) := mul_le_mul_of_nonneg_right hε'_le h3
          _ ≤ ε * pP := mul_le_mul_of_nonneg_left h2 (le_of_lt hε)
      have hεQ : 0 ≤ ε * pQ := mul_nonneg (le_of_lt hε) hpQ_nonneg
      linarith
    -- Expected cost bound `(T₀ + 3 n) / pSucc ≤ 2 T₀ + (3 / Δ) log(4 / min ε 1) + 6`
    have hcost : (T₀ + 3 * (n : ℝ)) / pSucc ≤ 2 * T₀ + (3 / Δ) * Real.log (4 / ε') + 6 := by
      have hn_le : (n : ℝ) ≤ 1 / (2 * Δ) * Real.log (4 / ε') + 1 := by
        have hceil : (n : ℝ) < Real.arcosh (1 / Real.sqrt ε') / Real.arcosh aSec + 1 :=
          Nat.ceil_lt_add_one (div_nonneg
            (Real.arcosh_nonneg (by
              rw [one_le_div (Real.sqrt_pos.mpr hε'_pos)]; exact Real.sqrt_le_one.mpr hε'_le_one))
            (le_of_lt (Real.arcosh_pos haSec_gt)))
        have hwb := dolphChebyshev_window_bound hΔ
          (by linarith [Real.pi_gt_three]) hε'_pos hε'_le_one
        have hsec_eq : aSec = (Real.cos Δ)⁻¹ := by dsimp only [aSec]; rw [hΔ'_eq]
        rw [hsec_eq] at hceil
        linarith
      have hpSucc_gt_half : (1 / 2 : ℝ) < pSucc := lt_of_lt_of_le hPρ₀_gt hpSucc_ge
      have hdiv_le : (T₀ + 3 * (n : ℝ)) / pSucc ≤ 2 * (T₀ + 3 * (n : ℝ)) := by
        rw [div_le_iff₀ hpSucc_pos]
        have hnn : 0 ≤ T₀ + 3 * (n : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hpSucc_gt_half) hnn
        linarith
      calc
        (T₀ + 3 * (n : ℝ)) / pSucc ≤ 2 * (T₀ + 3 * (n : ℝ)) := hdiv_le
        _ ≤ 2 * (T₀ + 3 * (1 / (2 * Δ) * Real.log (4 / ε') + 1)) := by linarith
        _ = 2 * T₀ + (3 / Δ) * Real.log (4 / ε') + 6 := by field_simp [ne_of_gt hΔ]; ring
    exact ⟨n, a, ρ₂, ha_norm, hpSucc_pos, hpSucc_ge, rfl, hρ₂_dm, hfid, hcost⟩

end Theorem6

end Papers.arxiv_2406_03972
