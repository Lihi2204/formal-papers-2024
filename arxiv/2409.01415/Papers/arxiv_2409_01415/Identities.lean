module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Mui, "Coalescence Probabilities of
   Cycle Products", arXiv:2409.01415, https://arxiv.org/abs/2409.01415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Binomial

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Binomial and Generating-Function Identities for Coalescence Probabilities

This module formalizes the binomial and formal generating-function identities proved at the end
of Section 4 of Holden Mui,
*Coalescence Probabilities of Cycle Products* (`arXiv:2409.01415`):

- `fact_binomial`: the Laurent coefficient $[x^k](1 + x)^n$ for
  integers $n, k \in \mathbb{Z}$, realized via `PowerSeries.binomialSeries ℚ n`.
- `lemma_identity1`: vanishing of the alternating triple-binomial sum
  $\sum_{r = 1 - k}^{n + 1} (-1)^r \binom{r}{t}\binom{n + k}{r + k - 1}\binom{n - r}{k - t}$ for
  $1 \le t \le k \le n$.
- `lemma_identity2`: evaluation of
  $\sum_{t = 0}^{\infty} (-1)^t \binom{p + t - 1}{t}\binom{p + 1}{t}$ as $1$ for
  $p \in \{-1, 0\}$ and $0$ otherwise.
- `lemma_identity3`: evaluation of the double binomial sum in
  `lemma:identity3` as $(-1)^k$ for $p = -1$ and $0$ otherwise when $-k \le p \le k - 1$.
- `lemma_identity4`: evaluation of
  $\sum_{r' = 0}^{k - 1} (-1)^{r'}\binom{p + k}{k - 1 - r'}\binom{p + r'}{k}$ for
  $-k \le p \le k - 1$.

## Main declarations

- `Papers.arxiv_2409_01415.fact_binomial`
- `Papers.arxiv_2409_01415.lemma_identity1`
- `Papers.arxiv_2409_01415.lemma_identity2`
- `Papers.arxiv_2409_01415.lemma_identity3`
- `Papers.arxiv_2409_01415.lemma_identity4`

## Source correspondence

- `main.tex` (`\label{section:coalescence}`, lines 1360--1486):
  - `\label{fact:binomial}`: `fact_binomial`.
  - `\label{lemma:identity1}`: `lemma_identity1`.
  - `\label{lemma:identity2}`: `lemma_identity2`.
  - `\label{lemma:identity3}`: `lemma_identity3`.
  - `\label{lemma:identity4}`: `lemma_identity4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01415

open Finset

section BasicHelpers

private theorem ringChoose_intCast (n : ℤ) (k : ℕ) :
    ((Ring.choose n k : ℤ) : ℚ) = Ring.choose (n : ℚ) k := by
  have h := Ring.map_multichoose (Int.castRingHom ℚ) (n - k + 1) k
  simp only [eq_intCast, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one] at h
  simp only [Ring.choose]
  exact h

private theorem ringChoose_of_nonneg {n : ℤ} (hn : 0 ≤ n) (k : ℕ) :
    Ring.choose (n : ℚ) k = Nat.choose n.toNat k := by
  have hcast : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [← hcast, Ring.choose_natCast]

private theorem ringChoose_eq_zero_of_nonneg_of_lt {n : ℤ} (hn : 0 ≤ n) {k : ℕ} (hnk : n < k) :
    Ring.choose (n : ℚ) k = 0 := by
  rw [ringChoose_of_nonneg hn k, Nat.choose_eq_zero_of_lt (by omega)]
  rfl

private theorem negOnePow_nat_smul (k : ℕ) (x : ℚ) :
    Int.negOnePow k • x = (-1 : ℚ) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Int.negOnePow_one, mul_smul, Units.neg_smul, one_smul,
      smul_neg, ih, pow_succ]
    ring

private theorem ringChoose_neg_one (k : ℕ) :
    Ring.choose (-1 : ℚ) k = (-1 : ℚ) ^ k := by
  have h := Ring.choose_neg (1 : ℚ) k
  have h1 : (1 : ℚ) + (k : ℚ) - 1 = (k : ℕ) := by ring
  rw [h1, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, negOnePow_nat_smul, mul_one] at h
  exact h

private theorem negOnePow_mul_ringChoose_add_sub_one (p : ℤ) (t : ℕ) :
    (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t = Ring.choose ((-p : ℤ) : ℚ) t := by
  have h := Ring.choose_neg (p : ℚ) t
  have harg : (p : ℚ) + (t : ℚ) - 1 = ((p + t - 1 : ℤ) : ℚ) := by push_cast; ring
  rw [harg, negOnePow_nat_smul, ← Int.cast_neg] at h
  exact h.symm

private theorem negOnePow_int_sub {a b : ℤ} :
    (-1 : ℚ) ^ (a - b) = (-1 : ℚ) ^ a * (-1 : ℚ) ^ b := by
  have hinv : ((-1 : ℚ) ^ b)⁻¹ = (-1 : ℚ) ^ b := by
    rw [← zpow_neg]
    have hmul : (-1 : ℚ) ^ b * (-1 : ℚ) ^ (-b) = 1 := by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    have hsq : (-1 : ℚ) ^ b * (-1 : ℚ) ^ b = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_ofNat]
      norm_num
    calc
      (-1 : ℚ) ^ (-b) = (-1 : ℚ) ^ (-b) * ((-1 : ℚ) ^ b * (-1 : ℚ) ^ b) := by rw [hsq, mul_one]
      _ = ((-1 : ℚ) ^ b * (-1 : ℚ) ^ (-b)) * (-1 : ℚ) ^ b := by ring
      _ = (-1 : ℚ) ^ b := by rw [hmul, one_mul]
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, hinv]

private theorem binomialSeries_rat_coeff (r : ℤ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.binomialSeries ℚ r) = Ring.choose (r : ℚ) k := by
  rw [PowerSeries.binomialSeries_coeff, zsmul_eq_mul, mul_one]
  exact ringChoose_intCast r k

private theorem binomialSeries_rat_neg_nat (m : ℕ) :
    PowerSeries.binomialSeries ℚ (-(m : ℤ)) = (PowerSeries.binomialSeries ℚ (-1)) ^ m := by
  induction m with
  | zero => simp [PowerSeries.binomialSeries_zero]
  | succ m ih =>
    rw [Nat.cast_succ, neg_add, PowerSeries.binomialSeries_add, ih, pow_succ]

end BasicHelpers

section FactBinomial

/-- For integers `n` and `k`, the `[x^k]` Laurent coefficient of `(1 + x)^n` equals
`Ring.choose n k.toNat` if `0 ≤ k` and `0` if `k < 0`. -/
theorem fact_binomial (n k : ℤ) :
    (if 0 ≤ k then PowerSeries.coeff k.toNat (PowerSeries.binomialSeries ℚ n) else 0) =
      if 0 ≤ k then (Ring.choose n k.toNat : ℚ) else 0 := by
  split_ifs with hk
  · rw [PowerSeries.binomialSeries_coeff, zsmul_eq_mul, mul_one]
    exact ringChoose_intCast n k.toNat
  · rfl

end FactBinomial

section TwoVarPowerSeries

private abbrev R2 := PowerSeries (PowerSeries ℚ)

private noncomputable def px (a : ℤ) : R2 :=
  PowerSeries.binomialSeries (PowerSeries ℚ) a

private noncomputable def py (b : ℤ) : R2 :=
  PowerSeries.C (PowerSeries.binomialSeries ℚ b)

private noncomputable def bicoeff (i j : ℕ) (F : R2) : ℚ :=
  PowerSeries.coeff j (PowerSeries.coeff i F)

private theorem bicoeff_px_mul_py (a b : ℤ) (i j : ℕ) :
    bicoeff i j (px a * py b) = Ring.choose (a : ℚ) i * Ring.choose (b : ℚ) j := by
  simp only [bicoeff, px, py, PowerSeries.coeff_mul_C, PowerSeries.binomialSeries_coeff]
  have hsmul : Ring.choose a i • (1 : PowerSeries ℚ) =
      PowerSeries.C (Ring.choose (a : ℚ) i) := by
    rw [zsmul_eq_mul, mul_one, ← map_intCast (PowerSeries.C : ℚ →+* PowerSeries ℚ),
      ringChoose_intCast]
  rw [hsmul, PowerSeries.coeff_C_mul, binomialSeries_rat_coeff]

private theorem px_add (a b : ℤ) : px (a + b) = px a * px b :=
  PowerSeries.binomialSeries_add a b

private theorem py_add (a b : ℤ) : py (a + b) = py a * py b := by
  simp only [py, PowerSeries.binomialSeries_add, map_mul]

private theorem px_zero : px 0 = 1 :=
  PowerSeries.binomialSeries_zero

private theorem py_zero : py 0 = 1 := by
  simp only [py, PowerSeries.binomialSeries_zero, map_one]

private theorem px_nat (d : ℕ) : px (d : ℤ) = (1 + PowerSeries.X) ^ d :=
  PowerSeries.binomialSeries_nat d

private theorem py_nat (d : ℕ) : py (d : ℤ) = (1 + PowerSeries.C PowerSeries.X) ^ d := by
  simp only [py, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one]

private theorem py_neg_nat (m : ℕ) : py (-(m : ℤ)) = (py (-1)) ^ m := by
  induction m with
  | zero => simp [py_zero]
  | succ m ih => rw [Nat.cast_succ, neg_add, py_add, ih, pow_succ]

private theorem bicoeff_sub_X_pow_eq_zero {d i j : ℕ} (hij : i + j < d) :
    bicoeff i j ((PowerSeries.C PowerSeries.X - PowerSeries.X : R2) ^ d) = 0 := by
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, mul_sub, bicoeff, map_sub, map_sub]
    have h1 : PowerSeries.coeff j
        (PowerSeries.coeff i ((PowerSeries.C PowerSeries.X - PowerSeries.X : R2) ^ d *
          PowerSeries.C PowerSeries.X)) = 0 := by
      rw [PowerSeries.coeff_mul_C]
      nth_rw 2 [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_mul_X_pow']
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj]
        have hlt : i + (j - 1) < d := by omega
        exact ih hlt
      · rw [ite_eq_right hj]
    have h2 : PowerSeries.coeff j
        (PowerSeries.coeff i ((PowerSeries.C PowerSeries.X - PowerSeries.X : R2) ^ d *
          PowerSeries.X)) = 0 := by
      nth_rw 2 [← pow_one (PowerSeries.X : R2)]
      rw [PowerSeries.coeff_mul_X_pow']
      by_cases hi : 1 ≤ i
      · rw [ite_eq_left hi]
        have hlt : (i - 1) + j < d := by omega
        exact ih hlt
      · rw [ite_eq_right hi, map_zero]
    rw [h1, h2, sub_zero]

private theorem bicoeff_mul_eq_zero_of_lt {F H : R2} {d : ℕ}
    (hH : ∀ i' j', i' + j' < d → bicoeff i' j' H = 0) {i j : ℕ} (hij : i + j < d) :
    bicoeff i j (F * H) = 0 := by
  simp only [bicoeff, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  have h0 : bicoeff ab.2 uv.2 H = 0 := hH ab.2 uv.2 (by omega)
  rw [show PowerSeries.coeff uv.2 (PowerSeries.coeff ab.2 H) = bicoeff ab.2 uv.2 H from rfl,
    h0, mul_zero]

end TwoVarPowerSeries

section Identities

/-- Alternating triple-binomial identity. -/
theorem lemma_identity1 {t k n : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) :
    ∑ r ∈ Finset.Icc (1 - (k : ℤ)) ((n : ℤ) + 1),
      (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
        (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
        Ring.choose ((n : ℤ) - r : ℚ) (k - t) = 0 := by
  have hreindex :
      (∑ r ∈ Finset.Icc (1 - (k : ℤ)) ((n : ℤ) + 1),
        (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
          (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
          Ring.choose ((n : ℤ) - r : ℚ) (k - t)) =
      (-1 : ℚ) ^ (1 - (k : ℤ)) *
        ∑ r' ∈ Finset.range (n + k + 1),
          (-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) *
            Ring.choose ((r' : ℤ) - k + 1 : ℚ) t *
            Ring.choose ((n : ℤ) + k - 1 - r' : ℚ) (k - t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ (r + k - 1).toNat) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_range]
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro r' hr'
      rw [Finset.mem_range] at hr'
      refine ⟨(r' : ℤ) - k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hr' : (((r + k - 1).toNat : ℕ) : ℤ) = r + k - 1 := Int.toNat_of_nonneg (by omega)
      have hpow : (-1 : ℚ) ^ r = (-1 : ℚ) ^ (1 - (k : ℤ)) * (-1 : ℚ) ^ (r + k - 1).toNat := by
        rw [← zpow_natCast, hr', ← zpow_add₀ (by norm_num)]
        congr 1
        omega
      have hc1 : (((r + k - 1).toNat : ℕ) : ℤ) - (k : ℤ) + 1 = r := by omega
      have hc2 : (n : ℤ) + (k : ℤ) - 1 - (((r + k - 1).toNat : ℕ) : ℤ) = (n : ℤ) - r := by omega
      have hc1' : (((((r + k - 1).toNat : ℕ) : ℤ) - (k : ℤ) + 1 : ℤ) : ℚ) = (r : ℚ) := by
        exact_mod_cast hc1
      have hc2' : (((n : ℤ) + (k : ℤ) - 1 - (((r + k - 1).toNat : ℕ) : ℤ) : ℤ) : ℚ) =
          ((n : ℤ) - r : ℚ) := by
        exact_mod_cast hc2
      push_cast at hc1' hc2' ⊢
      rw [hpow, hc1', hc2']
      ring
  rw [hreindex]
  suffices hsum :
      (∑ r' ∈ Finset.range (n + k + 1),
        (-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) *
          Ring.choose ((r' : ℤ) - k + 1 : ℚ) t *
          Ring.choose ((n : ℤ) + k - 1 - r' : ℚ) (k - t)) = 0 by
    rw [hsum, mul_zero]
  have hpoly :
      (∑ r' ∈ Finset.range (n + k + 1),
        (((-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) : ℚ) •
          (px ((r' : ℤ) - k + 1) * py ((n : ℤ) + k - 1 - r')))) =
      px (1 - (k : ℤ)) * py (-1) *
        (PowerSeries.C PowerSeries.X - PowerSeries.X : R2) ^ (n + k) := by
    have hterm : ∀ r' ∈ Finset.range (n + k + 1),
        (((-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) : ℚ) •
          (px ((r' : ℤ) - k + 1) * py ((n : ℤ) + k - 1 - r'))) =
        px (1 - (k : ℤ)) * py ((n : ℤ) + k - 1) *
          ((-px 1 * py (-1)) ^ r' * (Nat.choose (n + k) r' : R2)) := by
      intro r' _
      have ha : (r' : ℤ) - k + 1 = (1 - (k : ℤ)) + (r' : ℤ) := by omega
      have hb : (n : ℤ) + k - 1 - r' = ((n : ℤ) + k - 1) + -(r' : ℤ) := by omega
      have hpxr : px (r' : ℤ) = (px 1) ^ r' := by
        rw [px_nat, show (1 : ℤ) = (1 : ℕ) by rfl, px_nat, pow_one]
      rw [ha, hb, px_add, py_add, hpxr, py_neg_nat]
      have hsmul : ((-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) : ℚ) • (1 : R2) =
          (-1 : R2) ^ r' * (Nat.choose (n + k) r' : R2) := by
        rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast, mul_one]
      have hnegpow : (-px 1 * py (-1)) ^ r' = (-1 : R2) ^ r' * (px 1) ^ r' * (py (-1)) ^ r' := by
        rw [neg_mul (px 1) (py (-1)), neg_pow, mul_pow, ← mul_assoc]
      calc
        ((-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) : ℚ) •
            (px (1 - (k : ℤ)) * (px 1) ^ r' * (py ((n : ℤ) + k - 1) * (py (-1)) ^ r'))
          = (((-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) : ℚ) • (1 : R2)) *
              (px (1 - (k : ℤ)) * (px 1) ^ r' * (py ((n : ℤ) + k - 1) * (py (-1)) ^ r')) := by
            rw [smul_mul_assoc, one_mul]
        _ = px (1 - (k : ℤ)) * py ((n : ℤ) + k - 1) *
              ((-px 1 * py (-1)) ^ r' * (Nat.choose (n + k) r' : R2)) := by
            rw [hsmul, hnegpow]
            ring
    have hbinom_poly :
        (∑ r' ∈ Finset.range (n + k + 1),
          (-px 1 * py (-1)) ^ r' * (Nat.choose (n + k) r' : R2)) =
        (-px 1 * py (-1) + 1) ^ (n + k) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbinom_poly]
    have hbase : -px 1 * py (-1) + 1 =
        (PowerSeries.C PowerSeries.X - PowerSeries.X : R2) * py (-1) := by
      have hpx1 : px 1 = 1 + PowerSeries.X := by
        rw [show (1 : ℤ) = (1 : ℕ) by rfl, px_nat, pow_one]
      have hpy1 : py 1 * py (-1) = 1 := by
        rw [← py_add, add_neg_cancel, py_zero]
      have hpy1' : py 1 = 1 + PowerSeries.C PowerSeries.X := by
        rw [show (1 : ℤ) = (1 : ℕ) by rfl, py_nat, pow_one]
      calc
        -px 1 * py (-1) + 1 = -(1 + PowerSeries.X) * py (-1) + py 1 * py (-1) := by
          rw [hpx1, hpy1]
        _ = (py 1 - (1 + PowerSeries.X)) * py (-1) := by ring
        _ = (PowerSeries.C PowerSeries.X - PowerSeries.X : R2) * py (-1) := by
          rw [hpy1']
          ring
    rw [hbase, mul_pow]
    have hpypow : py ((n : ℤ) + k - 1) * py (-1) ^ (n + k) = py (-1) := by
      rw [← py_neg_nat, ← py_add]
      congr 1
      push_cast
      ring
    calc
      px (1 - (k : ℤ)) * py ((n : ℤ) + k - 1) *
          ((PowerSeries.C PowerSeries.X - PowerSeries.X : R2) ^ (n + k) * py (-1) ^ (n + k))
        = px (1 - (k : ℤ)) * (py ((n : ℤ) + k - 1) * py (-1) ^ (n + k)) *
            (PowerSeries.C PowerSeries.X - PowerSeries.X : R2) ^ (n + k) := by ring
      _ = px (1 - (k : ℤ)) * py (-1) *
            (PowerSeries.C PowerSeries.X - PowerSeries.X : R2) ^ (n + k) := by rw [hpypow]
  have hlhs :
      bicoeff t (k - t)
        (∑ r' ∈ Finset.range (n + k + 1),
          (((-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) : ℚ) •
            (px ((r' : ℤ) - k + 1) * py ((n : ℤ) + k - 1 - r')))) =
      ∑ r' ∈ Finset.range (n + k + 1),
        (-1 : ℚ) ^ r' * (Nat.choose (n + k) r' : ℚ) *
          Ring.choose ((r' : ℤ) - k + 1 : ℚ) t *
          Ring.choose ((n : ℤ) + k - 1 - r' : ℚ) (k - t) := by
    simp only [bicoeff, map_sum, PowerSeries.coeff_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [← bicoeff, bicoeff_px_mul_py]
    push_cast
    ring
  rw [← hlhs, hpoly]
  exact bicoeff_mul_eq_zero_of_lt (fun _ _ hij ↦ bicoeff_sub_X_pow_eq_zero hij) (by omega)

/-- Alternating double-binomial identity. -/
theorem lemma_identity2 (p : ℤ) :
    ∑ t ∈ Finset.range (Int.natAbs p + 2),
      (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
        Ring.choose ((p + 1 : ℤ) : ℚ) t =
      if p = -1 ∨ p = 0 then 1 else 0 := by
  let N := Int.natAbs p + 1
  have hrange :
      (∑ t ∈ Finset.range (Int.natAbs p + 2),
        (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
          Ring.choose ((p + 1 : ℤ) : ℚ) t) =
      ∑ t ∈ Finset.range (N + 1),
        Ring.choose ((-p : ℤ) : ℚ) t * Ring.choose ((p + 1 : ℤ) : ℚ) t := by
    have hsplit : Finset.range (Int.natAbs p + 2) = Finset.range (N + 1) := rfl
    rw [hsplit]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [negOnePow_mul_ringChoose_add_sub_one]
  rw [hrange]
  by_cases hp : 0 ≤ p
  · have hN : N = (p + 1).toNat := by
      have habs : (Int.natAbs p : ℤ) = p := Int.natAbs_of_nonneg hp
      dsimp only [N]
      omega
    have hvand :
        (∑ t ∈ Finset.range (N + 1),
          Ring.choose ((-p : ℤ) : ℚ) t * Ring.choose ((p + 1 : ℤ) : ℚ) t) =
        Ring.choose (1 : ℚ) N := by
      have hcoeff :
          PowerSeries.coeff N (PowerSeries.binomialSeries ℚ (-p) *
            PowerSeries.binomialSeries ℚ (p + 1)) =
          Ring.choose (1 : ℚ) N := by
        rw [← PowerSeries.binomialSeries_add, show -p + (p + 1) = (1 : ℤ) by ring,
          binomialSeries_rat_coeff]
        norm_num
      rw [← hcoeff, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_le : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [binomialSeries_rat_coeff, binomialSeries_rat_coeff]
      have hsym : Ring.choose ((p + 1 : ℤ) : ℚ) (N - t) = Ring.choose ((p + 1 : ℤ) : ℚ) t := by
        rw [ringChoose_of_nonneg (by omega), ringChoose_of_nonneg (by omega), ← hN,
          Nat.choose_symm ht_le]
      rw [hsym]
    rw [hvand, show (1 : ℚ) = ((1 : ℕ) : ℚ) by rfl, Ring.choose_natCast]
    split_ifs with hcond
    · have hp0 : p = 0 := by omega
      subst hp0
      have hN1 : N = 1 := rfl
      rw [hN1]
      norm_num
    · have hNgt : 1 < N := by
        have habs : (Int.natAbs p : ℤ) = p := Int.natAbs_of_nonneg hp
        dsimp only [N]
        omega
      rw [Nat.choose_eq_zero_of_lt hNgt, Nat.cast_zero]
  · have hM : N - 1 = (-p).toNat := by
      have habs : (Int.natAbs p : ℤ) = -p := Int.ofNat_natAbs_of_nonpos (by omega)
      dsimp only [N]
      omega
    have hlast :
        Ring.choose ((-p : ℤ) : ℚ) N * Ring.choose ((p + 1 : ℤ) : ℚ) N = 0 := by
      have h0 : Ring.choose ((-p : ℤ) : ℚ) N = 0 :=
        ringChoose_eq_zero_of_nonneg_of_lt (by omega) (by dsimp only [N]; omega)
      rw [h0, zero_mul]
    rw [Finset.sum_range_succ, hlast, add_zero]
    have hvand :
        (∑ t ∈ Finset.range N,
          Ring.choose ((-p : ℤ) : ℚ) t * Ring.choose ((p + 1 : ℤ) : ℚ) t) =
        Ring.choose (1 : ℚ) (N - 1) := by
      have hNpos : 1 ≤ N := by dsimp only [N]; omega
      have hNsucc : (N - 1) + 1 = N := Nat.sub_add_cancel hNpos
      have hcoeff :
          PowerSeries.coeff (N - 1) (PowerSeries.binomialSeries ℚ (p + 1) *
            PowerSeries.binomialSeries ℚ (-p)) =
          Ring.choose (1 : ℚ) (N - 1) := by
        rw [← PowerSeries.binomialSeries_add, show (p + 1) + -p = (1 : ℤ) by ring,
          binomialSeries_rat_coeff]
        norm_num
      rw [← hcoeff, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.succ_eq_add_one, hNsucc]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_le : t ≤ N - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [binomialSeries_rat_coeff, binomialSeries_rat_coeff]
      have hsym : Ring.choose ((-p : ℤ) : ℚ) t = Ring.choose ((-p : ℤ) : ℚ) (N - 1 - t) := by
        rw [ringChoose_of_nonneg (by omega), ringChoose_of_nonneg (by omega), ← hM,
          Nat.choose_symm ht_le]
      rw [hsym, mul_comm]
    rw [hvand, show (1 : ℚ) = ((1 : ℕ) : ℚ) by rfl, Ring.choose_natCast]
    split_ifs with hcond
    · have hpm1 : p = -1 := by omega
      subst hpm1
      have hN1 : N - 1 = 1 := rfl
      rw [hN1]
      norm_num
    · have hNgt : 1 < N - 1 := by
        have habs : (Int.natAbs p : ℤ) = -p := Int.ofNat_natAbs_of_nonpos (by omega)
        dsimp only [N]
        omega
      rw [Nat.choose_eq_zero_of_lt hNgt, Nat.cast_zero]

section Identity3Helpers

private noncomputable def id3Denom : R2 :=
  1 + PowerSeries.C PowerSeries.X + PowerSeries.X * PowerSeries.C PowerSeries.X

private noncomputable def id3W : R2 :=
  PowerSeries.X * PowerSeries.C PowerSeries.X * py (-1)

private noncomputable def id3Alpha : R2 :=
  PowerSeries.X * px (-1) * py (-1)

private noncomputable def id3Y1 : R2 :=
  PowerSeries.C PowerSeries.X * py (-1)

private noncomputable def id3Series (k M : ℕ) (p : ℤ) : R2 :=
  px (p + k - 1) * py (2 * (k : ℤ) - 2) *
    ∑ r'' ∈ Finset.range (M + 1),
      (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
        ∑ t' ∈ Finset.range (k + 1),
          (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) • (id3Alpha ^ t'))

private theorem one_add_CX_mul_py_neg_one :
    (1 + PowerSeries.C PowerSeries.X : R2) * py (-1) = 1 := by
  have hpy1 : (1 + PowerSeries.C PowerSeries.X : R2) = py 1 := by
    rw [show (1 : ℤ) = (1 : ℕ) by rfl, py_nat, pow_one]
  rw [hpy1, ← py_add, add_neg_cancel, py_zero]

private theorem one_add_X_mul_px_neg_one :
    (1 + PowerSeries.X : R2) * px (-1) = 1 := by
  have hpx1 : (1 + PowerSeries.X : R2) = px 1 := by
    rw [show (1 : ℤ) = (1 : ℕ) by rfl, px_nat, pow_one]
  rw [hpx1, ← px_add, add_neg_cancel, px_zero]

private theorem id3Denom_eq_fact :
    id3Denom = (1 + PowerSeries.C PowerSeries.X) * (1 + id3W) := by
  calc
    id3Denom = (1 + PowerSeries.C PowerSeries.X) * 1 +
          PowerSeries.X * PowerSeries.C PowerSeries.X * 1 := by simp only [id3Denom]; ring
    _ = (1 + PowerSeries.C PowerSeries.X) * 1 +
          PowerSeries.X * PowerSeries.C PowerSeries.X *
            ((1 + PowerSeries.C PowerSeries.X) * py (-1)) := by rw [one_add_CX_mul_py_neg_one]
    _ = (1 + PowerSeries.C PowerSeries.X) * (1 + id3W) := by simp only [id3W]; ring

private theorem one_sub_id3Alpha_mul :
    (1 - id3Alpha) * ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X)) = id3Denom := by
  calc
    (1 - id3Alpha) * ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X))
      = (1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X) -
          PowerSeries.X * ((1 + PowerSeries.X) * px (-1)) *
            ((1 + PowerSeries.C PowerSeries.X) * py (-1)) := by
        simp only [id3Alpha]; ring
    _ = (1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X) - PowerSeries.X := by
        rw [one_add_X_mul_px_neg_one, one_add_CX_mul_py_neg_one, mul_one, mul_one]
    _ = id3Denom := by simp only [id3Denom]; ring

private theorem id3Y1_pow (r'' : ℕ) :
    id3Y1 ^ r'' = (PowerSeries.C PowerSeries.X : R2) ^ r'' * py (-(r'' : ℤ)) := by
  induction r'' with
  | zero => simp [py_zero]
  | succ m ih =>
    rw [pow_succ, ih, id3Y1, Nat.cast_succ, neg_add, py_add, pow_succ]
    ring

private theorem id3Alpha_pow (t' : ℕ) :
    id3Alpha ^ t' = (PowerSeries.X : R2) ^ t' * px (-(t' : ℤ)) * py (-(t' : ℤ)) := by
  induction t' with
  | zero => simp [px_zero, py_zero]
  | succ m ih =>
    rw [pow_succ, ih, id3Alpha, Nat.cast_succ, neg_add, px_add, py_add, pow_succ]
    ring

private theorem neg_id3W_pow (m : ℕ) :
    (-id3W) ^ m =
      PowerSeries.X ^ m * PowerSeries.C (PowerSeries.X ^ m * ((-1 : ℚ) ^ m •
        PowerSeries.binomialSeries ℚ (-(m : ℤ)))) := by
  induction m with
  | zero => simp [PowerSeries.binomialSeries_zero]
  | succ m ih =>
    rw [pow_succ, ih, id3W]
    have hpym : py (-1) = PowerSeries.C (PowerSeries.binomialSeries ℚ (-1)) := rfl
    rw [hpym]
    have hadd : PowerSeries.binomialSeries ℚ (-(m : ℤ)) * PowerSeries.binomialSeries ℚ (-1) =
        PowerSeries.binomialSeries ℚ (-((m + 1 : ℕ) : ℤ)) := by
      rw [← PowerSeries.binomialSeries_add]
      congr 1
      push_cast
      ring
    rw [← hadd]
    simp only [Algebra.smul_def, map_mul]
    rw [pow_succ (-1 : ℚ), pow_succ (PowerSeries.X : R2),
      pow_succ (PowerSeries.X : PowerSeries ℚ), map_mul, map_mul, map_neg, map_one, map_pow]
    simp only [map_mul, map_neg, map_one]
    ring

private theorem coeff_mul_id3Alpha_pow_eq_zero {a k m : ℕ} (ha : a ≤ k) (hm : k < m) (G : R2) :
    PowerSeries.coeff a (G * id3Alpha ^ m) = 0 := by
  calc
    PowerSeries.coeff a (G * id3Alpha ^ m)
      = PowerSeries.coeff a (PowerSeries.X ^ m * (G * px (-(m : ℤ)) * py (-(m : ℤ)))) := by
        rw [id3Alpha_pow]; congr 1; ring
    _ = 0 := by
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

private theorem id3_inner_coeff_last {k M : ℕ} {p : ℤ} (hM : (M : ℤ) = p + k)
    {a : ℕ} (ha : a ≤ k) :
    PowerSeries.coeff a
      (id3Denom * (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
        (((-1 : ℚ) ^ M * (Nat.choose M M : ℚ) : ℚ) • (id3Y1 ^ M)) *
        ∑ t' ∈ Finset.range (k + 1),
          (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - (M : ℤ) : ℤ) : ℚ) t' : ℚ) •
            (id3Alpha ^ t')))) =
    PowerSeries.coeff a
      (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
        (((-1 : ℚ) ^ M * (Nat.choose M M : ℚ) : ℚ) • (id3Y1 ^ M)) *
        (id3Denom ^ (M - M) * px (-(p + k - 1 - (M : ℤ))) * py (-(p + k - 1 - (M : ℤ))))) := by
  have hterm1 : ∀ t' ∈ Finset.range (k + 1),
      (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - (M : ℤ) : ℤ) : ℚ) t' : ℚ) •
        (id3Alpha ^ t')) = id3Alpha ^ t' := by
    intro t' _
    have hm1 : ((p + k - 1 - (M : ℤ) : ℤ) : ℚ) = -1 := by push_cast [hM]; ring
    rw [hm1, ringChoose_neg_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [Finset.sum_congr rfl hterm1]
  have hgeom : (1 - id3Alpha) * ∑ t' ∈ Finset.range (k + 1), id3Alpha ^ t' =
      1 - id3Alpha ^ (k + 1) := by
    have hsub : (1 - id3Alpha) * ∑ t' ∈ Finset.range (k + 1), id3Alpha ^ t' =
        ∑ t' ∈ Finset.range (k + 1), (id3Alpha ^ t' - id3Alpha ^ (t' + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hsub, Finset.sum_range_sub' (fun t' ↦ id3Alpha ^ t') (k + 1), pow_zero]
  have hDsum : id3Denom * ∑ t' ∈ Finset.range (k + 1), id3Alpha ^ t' =
      ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X)) * (1 - id3Alpha ^ (k + 1)) := by
    calc
      id3Denom * ∑ t' ∈ Finset.range (k + 1), id3Alpha ^ t'
        = ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X)) *
            ((1 - id3Alpha) * ∑ t' ∈ Finset.range (k + 1), id3Alpha ^ t') := by
          rw [← one_sub_id3Alpha_mul]; ring
      _ = ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X)) *
            (1 - id3Alpha ^ (k + 1)) := by rw [hgeom]
  have hD0 : id3Denom ^ (M - M) * px (-(p + k - 1 - (M : ℤ))) * py (-(p + k - 1 - (M : ℤ))) =
      (1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X) := by
    have hexp : -(p + k - 1 - (M : ℤ)) = (1 : ℕ) := by push_cast [hM]; ring
    rw [Nat.sub_self, pow_zero, one_mul, hexp, px_nat, py_nat, pow_one, pow_one]
  rw [hD0]
  set B : R2 := px (p + k - 1) * py (2 * (k : ℤ) - 2) *
    (((-1 : ℚ) ^ M * (Nat.choose M M : ℚ) : ℚ) • (id3Y1 ^ M))
  calc
    PowerSeries.coeff a (id3Denom * (B * ∑ t' ∈ Finset.range (k + 1), id3Alpha ^ t'))
      = PowerSeries.coeff a (B * (id3Denom * ∑ t' ∈ Finset.range (k + 1), id3Alpha ^ t')) := by
        congr 1; ring
    _ = PowerSeries.coeff a
          (B * ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X)) -
            (B * ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X))) *
              id3Alpha ^ (k + 1)) := by
        rw [hDsum]; congr 1; ring
    _ = PowerSeries.coeff a (B * ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X))) := by
        rw [map_sub, coeff_mul_id3Alpha_pow_eq_zero ha (by omega), sub_zero]

private theorem id3_inner_coeff_lt {k M : ℕ} {p : ℤ} (hM : (M : ℤ) = p + k)
    {a : ℕ} (ha : a ≤ k) {r'' : ℕ} (hr'' : r'' < M) :
    PowerSeries.coeff a
      (id3Denom * (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
        (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
        ∑ t' ∈ Finset.range (k + 1),
          (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
            (id3Alpha ^ t')))) =
    PowerSeries.coeff a
      (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
        (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
        (id3Denom ^ (M - r'') * px (-(p + k - 1 - (r'' : ℤ))) *
          py (-(p + k - 1 - (r'' : ℤ))))) := by
  let m := M - 1 - r''
  have hm : (m : ℤ) = p + k - 1 - r'' := by omega
  have hpx_neg : (1 + PowerSeries.X : R2) ^ m * px (-(m : ℤ)) = 1 := by
    rw [← px_nat, ← px_add, add_neg_cancel, px_zero]
  have hpy_neg : (1 + PowerSeries.C PowerSeries.X : R2) ^ m * py (-(m : ℤ)) = 1 := by
    rw [← py_nat, ← py_add, add_neg_cancel, py_zero]
  have hDm : id3Denom * (1 - id3Alpha) ^ m =
      id3Denom ^ (M - r'') * px (-(p + k - 1 - (r'' : ℤ))) * py (-(p + k - 1 - (r'' : ℤ))) := by
    have hMr : M - r'' = m + 1 := by omega
    rw [hMr, ← hm]
    have hDpow :
        id3Denom ^ (m + 1) =
        (1 - id3Alpha) ^ (m + 1) * ((1 + PowerSeries.X) ^ (m + 1) *
          (1 + PowerSeries.C PowerSeries.X) ^ (m + 1)) := by
      rw [← one_sub_id3Alpha_mul, mul_pow, mul_pow]
    have h1 : (1 - id3Alpha) * ((1 + PowerSeries.X) * (1 + PowerSeries.C PowerSeries.X)) *
        (1 - id3Alpha) ^ m =
        (1 - id3Alpha) ^ (m + 1) *
          ((1 + PowerSeries.X) ^ (m + 1) * (1 + PowerSeries.C PowerSeries.X) ^ (m + 1)) *
          (px (-(m : ℤ)) * py (-(m : ℤ))) := by
      rw [pow_succ (1 - id3Alpha), pow_succ (1 + PowerSeries.X),
        pow_succ (1 + PowerSeries.C PowerSeries.X)]
      have h1x : (1 + PowerSeries.X : R2) =
          (1 + PowerSeries.X) * ((1 + PowerSeries.X) ^ m * px (-(m : ℤ))) := by
        rw [hpx_neg, mul_one]
      have h1y : (1 + PowerSeries.C PowerSeries.X : R2) =
          (1 + PowerSeries.C PowerSeries.X) *
            ((1 + PowerSeries.C PowerSeries.X) ^ m * py (-(m : ℤ))) := by
        rw [hpy_neg, mul_one]
      conv_lhs => rw [h1x, h1y]
      ring
    nth_rw 1 [← one_sub_id3Alpha_mul]
    rw [h1, ← hDpow, mul_assoc]
  rw [← hDm]
  set B : R2 := px (p + k - 1) * py (2 * (k : ℤ) - 2) *
    (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r''))
  have hbinom : (1 - id3Alpha) ^ m =
      ∑ t' ∈ Finset.range (m + 1),
        (((-1 : ℚ) ^ t' * (Nat.choose m t' : ℚ) : ℚ) • (id3Alpha ^ t')) := by
    have hsub : 1 - id3Alpha = -id3Alpha + 1 := by ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    rw [one_pow, mul_one, neg_pow]
    simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have htrunc :
      PowerSeries.coeff a
        (id3Denom * (B * ∑ t' ∈ Finset.range (k + 1),
          (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
            (id3Alpha ^ t')))) =
      PowerSeries.coeff a
        (id3Denom * (B * ∑ t' ∈ Finset.range (m + 1),
          (((-1 : ℚ) ^ t' * (Nat.choose m t' : ℚ) : ℚ) • (id3Alpha ^ t')))) := by
    have hterm_eq : ∀ t' : ℕ,
        (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
          (id3Alpha ^ t')) =
        (((-1 : ℚ) ^ t' * (Nat.choose m t' : ℚ) : ℚ) • (id3Alpha ^ t')) := by
      intro t'
      rw [← hm, Int.cast_natCast, Ring.choose_natCast]
    simp only [hterm_eq, Finset.mul_sum, map_sum]
    by_cases hmk : m ≤ k
    · rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hmk)]
      have hzero :
          (∑ t' ∈ Finset.Ico (m + 1) (k + 1),
            (PowerSeries.coeff a)
              (id3Denom * (B * ((-1 : ℚ) ^ t' * (Nat.choose m t' : ℚ)) • id3Alpha ^ t'))) = 0 := by
        refine Finset.sum_eq_zero fun t' ht' ↦ ?_
        rw [Finset.mem_Ico] at ht'
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_smul,
          mul_zero, mul_zero, map_zero]
      rw [hzero, add_zero]
    · rw [← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ m + 1 by omega)]
      have hzero :
          (∑ t' ∈ Finset.Ico (k + 1) (m + 1),
            (PowerSeries.coeff a)
              (id3Denom * (B * ((-1 : ℚ) ^ t' * (Nat.choose m t' : ℚ)) • id3Alpha ^ t'))) = 0 := by
        refine Finset.sum_eq_zero fun t' ht' ↦ ?_
        rw [Finset.mem_Ico] at ht'
        rw [Algebra.smul_def, ← mul_assoc, ← mul_assoc,
          coeff_mul_id3Alpha_pow_eq_zero ha (by omega)]
      rw [hzero, add_zero]
  rw [htrunc, ← hbinom]
  congr 1
  ring

private theorem py_eq (b : ℤ) : py b = PowerSeries.C (PowerSeries.binomialSeries ℚ b) := rfl

private theorem id3Denom_sub_CX_mul_px_one :
    -(PowerSeries.C PowerSeries.X * px 1) + id3Denom = 1 := by
  have hpx1 : px 1 = 1 + PowerSeries.X := by
    rw [show (1 : ℤ) = (1 : ℕ) by rfl, px_nat, pow_one]
  rw [hpx1]
  simp only [id3Denom]
  ring

private theorem neg_id3W_eq :
    -id3W = PowerSeries.X * (-(PowerSeries.C PowerSeries.X * py (-1))) := by
  simp only [id3W]
  ring

attribute [local irreducible] px py id3Denom id3W id3Alpha id3Y1

private theorem id3_inner_coeff {k M : ℕ} {p : ℤ} (hM : (M : ℤ) = p + k)
    {a : ℕ} (ha : a ≤ k) (r'' : ℕ) (hr'' : r'' < M + 1) :
    PowerSeries.coeff a
      (id3Denom * (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
        (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
        ∑ t' ∈ Finset.range (k + 1),
          (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
            (id3Alpha ^ t')))) =
    PowerSeries.coeff a
      (py ((k : ℤ) - 1 - p) *
        (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
          ((PowerSeries.C PowerSeries.X * px 1) ^ r'' * id3Denom ^ (M - r'')))) := by
  have hfactor_common :
      px (p + k - 1) * py (2 * (k : ℤ) - 2) *
        (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
        (id3Denom ^ (M - r'') * px (-(p + k - 1 - (r'' : ℤ))) * py (-(p + k - 1 - (r'' : ℤ)))) =
      py ((k : ℤ) - 1 - p) *
        (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
          ((PowerSeries.C PowerSeries.X * px 1) ^ r'' * id3Denom ^ (M - r''))) := by
    rw [id3Y1_pow]
    have hpx_comb :
        px (p + k - 1) * px (-(p + k - 1 - (r'' : ℤ))) = (px 1) ^ r'' := by
      rw [← px_add]
      have hexp : p + k - 1 + -(p + k - 1 - (r'' : ℤ)) = (r'' : ℤ) := by ring
      rw [hexp, px_nat, show (1 : ℤ) = (1 : ℕ) by rfl, px_nat, pow_one]
    have hpy_comb :
        py (2 * (k : ℤ) - 2) * py (-(r'' : ℤ)) * py (-(p + k - 1 - (r'' : ℤ))) =
        py ((k : ℤ) - 1 - p) := by
      rw [← py_add, ← py_add]
      congr 1
      ring
    simp only [Algebra.smul_def, map_mul, mul_pow]
    rw [← hpx_comb, ← hpy_comb]
    ring
  rw [← hfactor_common]
  by_cases hlast : r'' = M
  · subst hlast
    exact id3_inner_coeff_last hM ha
  · exact id3_inner_coeff_lt hM ha (by omega)

private theorem id3_denom_mul_series_coeff {k M : ℕ} {p : ℤ} (hM : (M : ℤ) = p + k)
    {a : ℕ} (ha : a ≤ k) :
    PowerSeries.coeff a (id3Denom * id3Series k M p) =
      PowerSeries.coeff a (py ((k : ℤ) - 1 - p)) := by
  have h1 :
      PowerSeries.coeff a (id3Denom * id3Series k M p) =
      ∑ r'' ∈ Finset.range (M + 1),
        PowerSeries.coeff a
          (id3Denom * (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
            (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
            ∑ t' ∈ Finset.range (k + 1),
              (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
                (id3Alpha ^ t')))) := by
    rw [id3Series, ← mul_assoc id3Denom, Finset.mul_sum, map_sum]
    simp_rw [mul_assoc]
  have h2 :
      (∑ r'' ∈ Finset.range (M + 1),
        PowerSeries.coeff a
          (py ((k : ℤ) - 1 - p) *
            (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
              ((PowerSeries.C PowerSeries.X * px 1) ^ r'' * id3Denom ^ (M - r''))))) =
      PowerSeries.coeff a
        (py ((k : ℤ) - 1 - p) *
          ∑ r'' ∈ Finset.range (M + 1),
            (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
              ((PowerSeries.C PowerSeries.X * px 1) ^ r'' * id3Denom ^ (M - r'')))) := by
    rw [Finset.mul_sum, map_sum]
  rw [h1, Finset.sum_congr rfl fun r'' hr'' ↦
    id3_inner_coeff hM ha r'' (Finset.mem_range.mp hr''), h2]
  congr 2
  have hsum_r :
      (∑ r'' ∈ Finset.range (M + 1),
        (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
          ((PowerSeries.C PowerSeries.X * px 1) ^ r'' * id3Denom ^ (M - r'')))) =
      (-(PowerSeries.C PowerSeries.X * px 1) + id3Denom) ^ M := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun r'' _ ↦ ?_
    rw [neg_pow]
    simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hsum_r, id3Denom_sub_CX_mul_px_one, one_pow, mul_one]

private theorem id3_series_coeff_k (k M : ℕ) {p : ℤ} (hM : (M : ℤ) = p + k) :
    PowerSeries.coeff k (id3Series k M p) =
      PowerSeries.coeff k
        (py ((k : ℤ) - 2 - p) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m) := by
  have hgeomW : (1 + id3W) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m =
      1 - (-id3W) ^ (k + 1) := by
    have hsub : (1 + id3W) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m =
        ∑ m ∈ Finset.range (k + 1), ((-id3W) ^ m - (-id3W) ^ (m + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hsub, Finset.sum_range_sub' (fun m ↦ (-id3W) ^ m) (k + 1), pow_zero]
  have hW_pow : (-id3W) ^ (k + 1) =
      PowerSeries.X ^ (k + 1) * (-(PowerSeries.C PowerSeries.X * py (-1))) ^ (k + 1) := by
    rw [neg_id3W_eq, mul_pow]
  have hDS_inv :
      PowerSeries.coeff k
        ((id3Denom * id3Series k M p) *
          (py (-1) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m)) =
      PowerSeries.coeff k
        (py ((k : ℤ) - 1 - p) * (py (-1) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [id3_denom_mul_series_coeff hM (by omega)]
  have hLHS :
      PowerSeries.coeff k
        ((id3Denom * id3Series k M p) *
          (py (-1) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m)) =
      PowerSeries.coeff k (id3Series k M p) := by
    have hDpy : id3Denom * py (-1) = 1 + id3W := by
      calc
        id3Denom * py (-1) = ((1 + PowerSeries.C PowerSeries.X) * py (-1)) * (1 + id3W) := by
          rw [id3Denom_eq_fact]; ring
        _ = 1 + id3W := by rw [one_add_CX_mul_py_neg_one, one_mul]
    calc
      PowerSeries.coeff k
          ((id3Denom * id3Series k M p) *
            (py (-1) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m))
        = PowerSeries.coeff k
            (id3Series k M p *
              ((id3Denom * py (-1)) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m)) := by
          congr 1; ring
      _ = PowerSeries.coeff k (id3Series k M p - id3Series k M p * (-id3W) ^ (k + 1)) := by
          rw [hDpy, hgeomW]; congr 1; ring
      _ = PowerSeries.coeff k (id3Series k M p) := by
          rw [map_sub, hW_pow, ← mul_assoc,
            mul_comm (id3Series k M p) (PowerSeries.X ^ (k + 1)), mul_assoc,
            PowerSeries.coeff_X_pow_mul']
          simp
  rw [← hLHS, hDS_inv]
  congr 1
  have hpy_shift : py ((k : ℤ) - 1 - p) * py (-1) = py ((k : ℤ) - 2 - p) := by
    rw [← py_add]
    congr 1
    ring
  calc
    py ((k : ℤ) - 1 - p) * (py (-1) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m)
      = (py ((k : ℤ) - 1 - p) * py (-1)) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m := by ring
    _ = py ((k : ℤ) - 2 - p) * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m := by rw [hpy_shift]

private theorem coeff_mul_inv_one_add_X_Y_eq_zero {k : ℕ} (hk : 2 ≤ k) (b : ℤ) :
    bicoeff k (k - 2)
      (py b * ∑ m ∈ Finset.range (k + 1), (-id3W) ^ m) = 0 := by
  simp only [bicoeff]
  rw [Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun (m : ℕ) hm ↦ ?_
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [neg_id3W_pow, ← mul_assoc, mul_comm (py b) (PowerSeries.X ^ m), mul_assoc,
    PowerSeries.coeff_X_pow_mul', ite_eq_left hm_le]
  by_cases hmk : m = k
  · subst hmk
    rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, py_eq, ← map_mul,
      PowerSeries.constantCoeff_C, ← mul_assoc,
      mul_comm (PowerSeries.binomialSeries ℚ b) (PowerSeries.X ^ m),
      mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  · have hkm : k - m ≠ 0 := by omega
    rw [py_eq, ← map_mul, PowerSeries.coeff_C, ite_eq_right hkm, map_zero]

private theorem id3_flip (k : ℕ) (p : ℤ) :
    (∑ t ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
        ∑ r' ∈ Finset.range k,
          (-1 : ℚ) ^ r' * Ring.choose ((r' + t - 1 : ℤ) : ℚ) t *
            (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
            Ring.choose ((p + r' : ℤ) : ℚ) (k - t)) =
    -∑ r'' ∈ Finset.range k,
      (-1 : ℚ) ^ r'' * (Nat.choose (p + k).toNat r'' : ℚ) *
        ∑ t' ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' *
            Ring.choose ((p + k - t' - 1 : ℤ) : ℚ) (k - t') *
            Ring.choose ((2 * (k : ℤ) - 2 - r'' - t' : ℤ) : ℚ) (k - t') := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun r' _ ↦ k - 1 - r') ?_ ?_ ?_ ?_
  · intro r' hr'
    rw [Finset.mem_range] at hr' ⊢
    omega
  · intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_range] at hr₁ hr₂
    omega
  · intro r'' hr''
    rw [Finset.mem_range] at hr''
    refine ⟨k - 1 - r'', Finset.mem_range.mpr (by omega), by omega⟩
  · intro r' hr'
    have hr'_lt : r' < k := Finset.mem_range.mp hr'
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun t _ ↦ k - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_range] at ht ⊢
      omega
    · intro t₁ ht₁ t₂ ht₂ h
      rw [Finset.mem_range] at ht₁ ht₂
      omega
    · intro t' ht'
      rw [Finset.mem_range] at ht'
      refine ⟨k - t', Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      have ht_le : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hsign : (-1 : ℚ) ^ t * (-1 : ℚ) ^ r' =
          -((-1 : ℚ) ^ (k - 1 - r') * (-1 : ℚ) ^ (k - t)) := by
        have h1 : (-1 : ℚ) ^ (k - 1 - r') * (-1 : ℚ) ^ (k - t) =
            (-1 : ℚ) ^ ((k - 1 - r') + (k - t)) := (pow_add _ _ _).symm
        have h2 : (-1 : ℚ) ^ t * (-1 : ℚ) ^ r' = (-1 : ℚ) ^ (t + r') := (pow_add _ _ _).symm
        have hexp : (k - 1 - r') + (k - t) + 1 + (t + r') = 2 * k := by omega
        have h2k : (-1 : ℚ) ^ (2 * k) = 1 := by
          rw [pow_mul, neg_one_sq, one_pow]
        have hsq : (-1 : ℚ) ^ (t + r') * (-1 : ℚ) ^ (t + r') = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [h1, h2]
        calc
          (-1 : ℚ) ^ (t + r') = (-1 : ℚ) ^ (2 * k) * (-1 : ℚ) ^ (t + r') := by rw [h2k, one_mul]
          _ = (-1 : ℚ) ^ ((k - 1 - r') + (k - t) + 1 + (t + r')) * (-1 : ℚ) ^ (t + r') := by
              rw [hexp]
          _ = (-1 : ℚ) ^ ((k - 1 - r') + (k - t) + 1) *
                ((-1 : ℚ) ^ (t + r') * (-1 : ℚ) ^ (t + r')) := by rw [pow_add]; ring
          _ = -((-1 : ℚ) ^ ((k - 1 - r') + (k - t))) := by rw [hsq, mul_one, pow_succ, mul_neg_one]
      have ha1 : ((p + t - 1 : ℤ) : ℚ) = ((p + k - (k - t : ℕ) - 1 : ℤ) : ℚ) := by
        congr 1; omega
      have ha2 : ((p + r' : ℤ) : ℚ) = ((p + k - 1 - (k - 1 - r' : ℕ) : ℤ) : ℚ) := by
        congr 1; omega
      have ha3 : ((r' + t - 1 : ℤ) : ℚ) =
          ((2 * (k : ℤ) - 2 - (k - 1 - r' : ℕ) - (k - t : ℕ) : ℤ) : ℚ) := by
        congr 1; omega
      rw [Nat.sub_sub_self ht_le, ha1, ha2, ha3]
      calc
        (-1 : ℚ) ^ t * Ring.choose ((p + k - (k - t : ℕ) - 1 : ℤ) : ℚ) t *
            ((-1 : ℚ) ^ r' *
              Ring.choose ((2 * (k : ℤ) - 2 - (k - 1 - r' : ℕ) - (k - t : ℕ) : ℤ) : ℚ) t *
              (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
              Ring.choose ((p + k - 1 - (k - 1 - r' : ℕ) : ℤ) : ℚ) (k - t))
          = ((-1 : ℚ) ^ t * (-1 : ℚ) ^ r') *
              (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
              Ring.choose ((p + k - 1 - (k - 1 - r' : ℕ) : ℤ) : ℚ) (k - t) *
              Ring.choose ((p + k - (k - t : ℕ) - 1 : ℤ) : ℚ) t *
              Ring.choose ((2 * (k : ℤ) - 2 - (k - 1 - r' : ℕ) - (k - t : ℕ) : ℤ) : ℚ) t := by
            ring
        _ = -((-1 : ℚ) ^ (k - 1 - r') * (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
              ((-1 : ℚ) ^ (k - t) *
                Ring.choose ((p + k - 1 - (k - 1 - r' : ℕ) : ℤ) : ℚ) (k - t) *
                Ring.choose ((p + k - (k - t : ℕ) - 1 : ℤ) : ℚ) t *
                Ring.choose ((2 * (k : ℤ) - 2 - (k - 1 - r' : ℕ) - (k - t : ℕ) : ℤ) : ℚ) t)) := by
            rw [hsign]
            ring

private theorem id3_corner {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp1 : -(k : ℤ) ≤ p)
    (hp2 : p ≤ (k : ℤ) - 1) :
    -((-1 : ℚ) ^ (k - 1) * (Nat.choose (p + k).toNat (k - 1) : ℚ) *
      ((-1 : ℚ) ^ k * Ring.choose ((p + k - 1 - (k - 1 : ℕ) : ℤ) : ℚ) k *
        Ring.choose ((p + k - k - 1 : ℤ) : ℚ) (k - k) *
        Ring.choose ((2 * (k : ℤ) - 2 - (k - 1 : ℕ) - k : ℤ) : ℚ) (k - k))) =
    if p = -1 then (-1 : ℚ) ^ k else 0 := by
  rw [Nat.sub_self, Ring.choose_zero_right, Ring.choose_zero_right, mul_one, mul_one]
  have ha : ((p + k - 1 - (k - 1 : ℕ) : ℤ) : ℚ) = (p : ℚ) := by
    have : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by omega
    push_cast [this]
    ring
  rw [ha]
  split_ifs with hp
  · subst hp
    have hpk : ((-1 + (k : ℤ)).toNat) = k - 1 := by omega
    rw [hpk, Nat.choose_self, Nat.cast_one, mul_one,
      show ((-1 : ℤ) : ℚ) = -1 by norm_num, ringChoose_neg_one]
    have h1 : -((-1 : ℚ) ^ (k - 1)) = (-1 : ℚ) ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [pow_succ]
    have h2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      -((-1 : ℚ) ^ (k - 1) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k))
        = -((-1 : ℚ) ^ (k - 1)) := by rw [h2, mul_one]
      _ = (-1 : ℚ) ^ k := h1
  · by_cases hpos : 0 ≤ p
    · rw [ringChoose_eq_zero_of_nonneg_of_lt hpos (by omega), mul_zero, mul_zero, neg_zero]
    · have hlt : (p + k).toNat < k - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul, neg_zero]

end Identity3Helpers

/-- Double binomial identity. -/
theorem lemma_identity3 {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp1 : -(k : ℤ) ≤ p) (hp2 : p ≤ (k : ℤ) - 1) :
    ∑ t ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
        ∑ r' ∈ Finset.range k,
          (-1 : ℚ) ^ r' * Ring.choose ((r' + t - 1 : ℤ) : ℚ) t *
            (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
            Ring.choose ((p + r' : ℤ) : ℚ) (k - t) =
      if p = -1 then (-1 : ℚ) ^ k else 0 := by
  rw [id3_flip]
  have hcorner := id3_corner hk hp1 hp2
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Finset.range_one, Finset.sum_singleton, tsub_self] at hcorner ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_one, mul_add, neg_add, add_comm]
    have h00 :
        -((-1 : ℚ) ^ (0 : ℕ) * (Nat.choose (p + (1 : ℕ)).toNat 0 : ℚ) *
          ((-1 : ℚ) ^ (0 : ℕ) * Ring.choose ((p + (1 : ℕ) - 1 - (0 : ℕ) : ℤ) : ℚ) 0 *
            Ring.choose ((p + (1 : ℕ) - (0 : ℕ) - 1 : ℤ) : ℚ) (1 - 0) *
            Ring.choose ((2 * ((1 : ℕ) : ℤ) - 2 - (0 : ℕ) - (0 : ℕ) : ℤ) : ℚ) (1 - 0))) = 0 := by
      have hz : ((2 * ((1 : ℕ) : ℤ) - 2 - (0 : ℕ) - (0 : ℕ) : ℤ) : ℚ) = (0 : ℚ) := by norm_num
      rw [hz, tsub_zero, Ring.choose_zero_succ, mul_zero, mul_zero, neg_zero]
    rw [h00, add_zero]
    norm_num at hcorner ⊢
    exact hcorner
  have hk2 : 2 ≤ k := by omega
  let M := (p + k).toNat
  have hM : (M : ℤ) = p + k := Int.toNat_of_nonneg (by omega)
  have hsplit_sum :
      (-∑ r'' ∈ Finset.range k,
        (-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) *
          ∑ t' ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' *
              Ring.choose ((p + k - t' - 1 : ℤ) : ℚ) (k - t') *
              Ring.choose ((2 * (k : ℤ) - 2 - r'' - t' : ℤ) : ℚ) (k - t')) =
      (if p = -1 then (-1 : ℚ) ^ k else 0) -
        ∑ x ∈ Finset.range k ×ˢ Finset.range (k + 1),
          if x = (k - 1, k) then 0
          else (-1 : ℚ) ^ x.1 * (Nat.choose M x.1 : ℚ) *
            ((-1 : ℚ) ^ x.2 * Ring.choose ((p + k - 1 - x.1 : ℤ) : ℚ) x.2 *
              Ring.choose ((p + k - x.2 - 1 : ℤ) : ℚ) (k - x.2) *
              Ring.choose ((2 * (k : ℤ) - 2 - x.1 - x.2 : ℤ) : ℚ) (k - x.2)) := by
    have hprod :
        (∑ r'' ∈ Finset.range k,
          (-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) *
            ∑ t' ∈ Finset.range (k + 1),
              (-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' *
                Ring.choose ((p + k - t' - 1 : ℤ) : ℚ) (k - t') *
                Ring.choose ((2 * (k : ℤ) - 2 - r'' - t' : ℤ) : ℚ) (k - t')) =
        ∑ x ∈ Finset.range k ×ˢ Finset.range (k + 1),
          (-1 : ℚ) ^ x.1 * (Nat.choose M x.1 : ℚ) *
            ((-1 : ℚ) ^ x.2 * Ring.choose ((p + k - 1 - x.1 : ℤ) : ℚ) x.2 *
              Ring.choose ((p + k - x.2 - 1 : ℤ) : ℚ) (k - x.2) *
              Ring.choose ((2 * (k : ℤ) - 2 - x.1 - x.2 : ℤ) : ℚ) (k - x.2)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun r'' _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hprod]
    have hmem : (k - 1, k) ∈ Finset.range k ×ˢ Finset.range (k + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hmem,
      ← Finset.add_sum_erase (Finset.range k ×ˢ Finset.range (k + 1)) _ hmem]
    simp only [↓reduceIte, zero_add, neg_add]
    have herase :
        (∑ x ∈ (Finset.range k ×ˢ Finset.range (k + 1)).erase (k - 1, k),
          if x = (k - 1, k) then 0
          else (-1 : ℚ) ^ x.1 * (Nat.choose M x.1 : ℚ) *
            ((-1 : ℚ) ^ x.2 * Ring.choose ((p + k - 1 - x.1 : ℤ) : ℚ) x.2 *
              Ring.choose ((p + k - x.2 - 1 : ℤ) : ℚ) (k - x.2) *
              Ring.choose ((2 * (k : ℤ) - 2 - x.1 - x.2 : ℤ) : ℚ) (k - x.2))) =
        ∑ x ∈ (Finset.range k ×ˢ Finset.range (k + 1)).erase (k - 1, k),
          (-1 : ℚ) ^ x.1 * (Nat.choose M x.1 : ℚ) *
            ((-1 : ℚ) ^ x.2 * Ring.choose ((p + k - 1 - x.1 : ℤ) : ℚ) x.2 *
              Ring.choose ((p + k - x.2 - 1 : ℤ) : ℚ) (k - x.2) *
              Ring.choose ((2 * (k : ℤ) - 2 - x.1 - x.2 : ℤ) : ℚ) (k - x.2)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
    rw [herase, ← hcorner]
    ring
  rw [hsplit_sum]
  suffices hrest :
      (∑ x ∈ Finset.range k ×ˢ Finset.range (k + 1),
        if x = (k - 1, k) then 0
        else (-1 : ℚ) ^ x.1 * (Nat.choose M x.1 : ℚ) *
          ((-1 : ℚ) ^ x.2 * Ring.choose ((p + k - 1 - x.1 : ℤ) : ℚ) x.2 *
            Ring.choose ((p + k - x.2 - 1 : ℤ) : ℚ) (k - x.2) *
            Ring.choose ((2 * (k : ℤ) - 2 - x.1 - x.2 : ℤ) : ℚ) (k - x.2))) = 0 by
    rw [hrest, sub_zero]
  have hbicoeff_term : ∀ (r'' t' : ℕ),
      bicoeff k (k - 2)
        (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
          (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
          (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
            (id3Alpha ^ t'))) =
      if r'' ≤ k - 2 ∧ t' ≤ k then
        (-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) *
          ((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' *
            Ring.choose ((p + k - t' - 1 : ℤ) : ℚ) (k - t') *
            Ring.choose ((2 * (k : ℤ) - 2 - r'' - t' : ℤ) : ℚ) (k - 2 - r''))
      else 0 := by
    intro r'' t'
    rw [id3Y1_pow, id3Alpha_pow]
    have hprod_eq :
        px (p + k - 1) * py (2 * (k : ℤ) - 2) *
          (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
            ((PowerSeries.C PowerSeries.X : R2) ^ r'' * py (-(r'' : ℤ)))) *
          (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
            ((PowerSeries.X : R2) ^ t' * px (-(t' : ℤ)) * py (-(t' : ℤ)))) =
        ((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) *
          ((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t')) •
          ((PowerSeries.X : R2) ^ t' *
            ((px (p + k - t' - 1) * py (2 * (k : ℤ) - 2 - r'' - t')) *
              PowerSeries.C ((PowerSeries.X : PowerSeries ℚ) ^ r''))) := by
      have ha : p + k - 1 + -(t' : ℤ) = p + k - t' - 1 := by ring
      have hb : 2 * (k : ℤ) - 2 + -(r'' : ℤ) + -(t' : ℤ) = 2 * (k : ℤ) - 2 - r'' - t' := by ring
      rw [← ha, ← hb, px_add, py_add, py_add, map_pow]
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [hprod_eq, bicoeff, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul']
    by_cases htk : t' ≤ k
    · rw [ite_eq_left htk, PowerSeries.coeff_mul_C, PowerSeries.coeff_smul, smul_eq_mul,
        PowerSeries.coeff_mul_X_pow']
      by_cases hrk : r'' ≤ k - 2
      · rw [ite_eq_left hrk, ite_eq_left ⟨hrk, htk⟩, ← bicoeff, bicoeff_px_mul_py]
        ring
      · rw [ite_eq_right hrk, ite_eq_right (fun h ↦ hrk h.1), mul_zero]
    · rw [ite_eq_right htk, ite_eq_right (fun h ↦ htk h.2), smul_zero, map_zero]
  have hsum_eq_bicoeff :
      (∑ x ∈ Finset.range k ×ˢ Finset.range (k + 1),
        if x = (k - 1, k) then 0
        else (-1 : ℚ) ^ x.1 * (Nat.choose M x.1 : ℚ) *
          ((-1 : ℚ) ^ x.2 * Ring.choose ((p + k - 1 - x.1 : ℤ) : ℚ) x.2 *
            Ring.choose ((p + k - x.2 - 1 : ℤ) : ℚ) (k - x.2) *
            Ring.choose ((2 * (k : ℤ) - 2 - x.1 - x.2 : ℤ) : ℚ) (k - x.2))) =
      bicoeff k (k - 2) (id3Series k M p) := by
    have hS_expand :
        bicoeff k (k - 2) (id3Series k M p) =
        ∑ r'' ∈ Finset.range (M + 1), ∑ t' ∈ Finset.range (k + 1),
          bicoeff k (k - 2)
            (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
              (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
              (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
                (id3Alpha ^ t'))) := by
      simp only [id3Series, Finset.mul_sum, mul_assoc, bicoeff, map_sum]
    rw [hS_expand]
    have hrange_r :
        (∑ r'' ∈ Finset.range (M + 1), ∑ t' ∈ Finset.range (k + 1),
          bicoeff k (k - 2)
            (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
              (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
              (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
                (id3Alpha ^ t')))) =
        ∑ r'' ∈ Finset.range k, ∑ t' ∈ Finset.range (k + 1),
          bicoeff k (k - 2)
            (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
              (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
              (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
                (id3Alpha ^ t'))) := by
      by_cases hMk : M + 1 ≤ k
      · rw [← Finset.sum_range_add_sum_Ico _ hMk]
        have hzero :
            (∑ r'' ∈ Finset.Ico (M + 1) k, ∑ t' ∈ Finset.range (k + 1),
              bicoeff k (k - 2)
                (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
                  (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
                  (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
                    (id3Alpha ^ t')))) = 0 := by
          refine Finset.sum_eq_zero fun r'' hr'' ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
          rw [Finset.mem_Ico] at hr''
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_smul,
            mul_zero, zero_mul, bicoeff, map_zero, map_zero]
        rw [hzero, add_zero]
      · rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ M + 1 by omega)]
        have hzero :
            (∑ r'' ∈ Finset.Ico k (M + 1), ∑ t' ∈ Finset.range (k + 1),
              bicoeff k (k - 2)
                (px (p + k - 1) * py (2 * (k : ℤ) - 2) *
                  (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (id3Y1 ^ r'')) *
                  (((-1 : ℚ) ^ t' * Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) t' : ℚ) •
                    (id3Alpha ^ t')))) = 0 := by
          refine Finset.sum_eq_zero fun r'' hr'' ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
          rw [Finset.mem_Ico] at hr''
          rw [hbicoeff_term, ite_eq_right (by omega)]
        rw [hzero, add_zero]
    rw [hrange_r, Finset.sum_product]
    refine Finset.sum_congr rfl fun r'' hr'' ↦ Finset.sum_congr rfl fun t' ht' ↦ ?_
    have hr''_le : r'' ≤ k - 1 := by
      have := Finset.mem_range.mp hr''
      omega
    have ht'_le : t' ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')
    rw [hbicoeff_term]
    by_cases hx : (r'', t') = (k - 1, k)
    · obtain ⟨hr_eq, ht_eq⟩ := Prod.mk.inj hx
      rw [ite_eq_left hx, ite_eq_right (by omega)]
    · rw [ite_eq_right hx]
      by_cases hrk : r'' ≤ k - 2
      · rw [ite_eq_left ⟨hrk, ht'_le⟩]
        have hsym :
            Ring.choose ((2 * (k : ℤ) - 2 - r'' - t' : ℤ) : ℚ) (k - t') =
            Ring.choose ((2 * (k : ℤ) - 2 - r'' - t' : ℤ) : ℚ) (k - 2 - r'') := by
          rw [ringChoose_of_nonneg (by omega), ringChoose_of_nonneg (by omega),
            ← Nat.choose_symm (by omega : k - t' ≤ (2 * (k : ℤ) - 2 - r'' - t').toNat)]
          congr 2
          omega
        rw [hsym]
      · have hr_eq : r'' = k - 1 := by omega
        have ht'_lt : t' < k := by
          by_contra hge
          exact hx (Prod.ext hr_eq (by omega))
        rw [ite_eq_right (fun h ↦ hrk h.1)]
        have h0 : Ring.choose ((2 * (k : ℤ) - 2 - (r'', t').1 - (r'', t').2 : ℤ) : ℚ)
            (k - (r'', t').2) = 0 :=
          ringChoose_eq_zero_of_nonneg_of_lt (by omega) (by omega)
        rw [h0, mul_zero, mul_zero]
  rw [hsum_eq_bicoeff, bicoeff, id3_series_coeff_k k M hM]
  exact coeff_mul_inv_one_add_X_Y_eq_zero hk2 ((k : ℤ) - 2 - p)

/-- Single alternating binomial identity. -/
theorem lemma_identity4 {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp1 : -(k : ℤ) ≤ p) (hp2 : p ≤ (k : ℤ) - 1) :
    ∑ r' ∈ Finset.range k,
      (-1 : ℚ) ^ r' * (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
        Ring.choose ((p + r' : ℤ) : ℚ) k =
      if 0 < p then (-1 : ℚ) ^ (k + p).toNat
      else if p < 0 then -(-1 : ℚ) ^ (k + p).toNat
      else 0 := by
  have hk_pos : (1 : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk
  let M := (p + k).toNat
  have hM : (M : ℤ) = p + k := Int.toNat_of_nonneg (by omega)
  have hflip :
      (∑ r' ∈ Finset.range k,
        (-1 : ℚ) ^ r' * (Nat.choose M (k - 1 - r') : ℚ) *
          Ring.choose ((p + r' : ℤ) : ℚ) k) =
      ∑ r'' ∈ Finset.range k,
        (-1 : ℚ) ^ ((k : ℤ) - 1 - r'') * (Nat.choose M r'' : ℚ) *
          Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) k := by
    refine Finset.sum_bij (fun r' _ ↦ k - 1 - r') ?_ ?_ ?_ ?_
    · intro r' hr'
      rw [Finset.mem_range] at hr' ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_range] at hr₁ hr₂
      omega
    · intro r'' hr''
      rw [Finset.mem_range] at hr''
      refine ⟨k - 1 - r'', Finset.mem_range.mpr (by omega), by omega⟩
    · intro r' hr'
      rw [Finset.mem_range] at hr'
      have hr'' : (((k - 1 - r' : ℕ) : ℤ)) = (k : ℤ) - 1 - r' := by omega
      have hsign : (-1 : ℚ) ^ r' = (-1 : ℚ) ^ ((k : ℤ) - 1 - ((k - 1 - r' : ℕ) : ℤ)) := by
        rw [hr'', show (k : ℤ) - 1 - ((k : ℤ) - 1 - r') = (r' : ℤ) by ring, zpow_natCast]
      have ha : ((p + r' : ℤ) : ℚ) = ((p + k - 1 - (k - 1 - r' : ℕ) : ℤ) : ℚ) := by
        congr 1; omega
      rw [hsign, ha]
  rw [hflip]
  have hextend :
      (∑ r'' ∈ Finset.range k,
        (-1 : ℚ) ^ ((k : ℤ) - 1 - r'') * (Nat.choose M r'' : ℚ) *
          Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) k) =
      (if 0 ≤ p then (-1 : ℚ) ^ M else 0) +
        ∑ r'' ∈ Finset.range (M + 1),
          (-1 : ℚ) ^ ((k : ℤ) - 1 - r'') * (Nat.choose M r'' : ℚ) *
            Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) k := by
    by_cases hp : 0 ≤ p
    · rw [ite_eq_left hp]
      have hkM : k ≤ M := by omega
      have hMsplit : Finset.range (M + 1) = insert M (Finset.range M) :=
        Finset.range_add_one
      have hMzero :
          (∑ r'' ∈ Finset.Ico k M,
            (-1 : ℚ) ^ ((k : ℤ) - 1 - r'') * (Nat.choose M r'' : ℚ) *
              Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) k) = 0 := by
        refine Finset.sum_eq_zero fun r'' hr'' ↦ ?_
        rw [Finset.mem_Ico] at hr''
        rw [ringChoose_eq_zero_of_nonneg_of_lt (by omega) (by omega), mul_zero]
      have hMterm :
          (-1 : ℚ) ^ ((k : ℤ) - 1 - (M : ℤ)) * (Nat.choose M M : ℚ) *
            Ring.choose ((p + k - 1 - (M : ℤ) : ℤ) : ℚ) k = -(-1 : ℚ) ^ M := by
        have ha : ((p + k - 1 - (M : ℤ) : ℤ) : ℚ) = -1 := by
          push_cast [hM]; ring
        rw [Nat.choose_self, Nat.cast_one, mul_one, ha, ringChoose_neg_one]
        have hsign : (-1 : ℚ) ^ ((k : ℤ) - 1 - (M : ℤ)) * (-1 : ℚ) ^ k = -(-1 : ℚ) ^ M := by
          rw [← zpow_natCast (-1 : ℚ) k, ← zpow_add₀ (by norm_num)]
          have hexp : (k : ℤ) - 1 - (M : ℤ) + (k : ℤ) = 2 * ((k : ℤ) - (M : ℤ)) + (M : ℤ) - 1 := by
            ring
          rw [hexp, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
            zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, one_mul, zpow_natCast]
          norm_num
        exact hsign
      have hrangeM1 :
          (∑ r'' ∈ Finset.range (M + 1),
            (-1 : ℚ) ^ ((k : ℤ) - 1 - r'') * (Nat.choose M r'' : ℚ) *
              Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) k) =
          -(-1 : ℚ) ^ M +
            ∑ r'' ∈ Finset.range k,
              (-1 : ℚ) ^ ((k : ℤ) - 1 - r'') * (Nat.choose M r'' : ℚ) *
                Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) k := by
        rw [hMsplit, Finset.sum_insert Finset.notMem_range_self, hMterm,
          ← Finset.sum_range_add_sum_Ico _ hkM, hMzero, add_zero]
      rw [hrangeM1]
      ring
    · rw [ite_eq_right hp, zero_add, ← Finset.sum_range_add_sum_Ico _ (show M + 1 ≤ k by omega)]
      have hzero :
          (∑ r'' ∈ Finset.Ico (M + 1) k,
            (-1 : ℚ) ^ ((k : ℤ) - 1 - r'') * (Nat.choose M r'' : ℚ) *
              Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) k) = 0 := by
        refine Finset.sum_eq_zero fun r'' hr'' ↦ ?_
        rw [Finset.mem_Ico] at hr''
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
      rw [hzero, add_zero]
  rw [hextend]
  let U : PowerSeries ℚ := PowerSeries.binomialSeries ℚ (-1)
  have h1XU : (1 + PowerSeries.X) * U = 1 := by
    have h1 : (1 + PowerSeries.X : PowerSeries ℚ) = PowerSeries.binomialSeries ℚ (1 : ℤ) := by
      rw [show (1 : ℤ) = (1 : ℕ) by rfl, PowerSeries.binomialSeries_nat, pow_one]
    dsimp only [U]
    rw [h1, ← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero]
  have hpoly :
      (∑ r'' ∈ Finset.range (M + 1),
        (-1 : ℚ) ^ ((k : ℤ) - 1 - r'') * (Nat.choose M r'' : ℚ) *
          Ring.choose ((p + k - 1 - r'' : ℤ) : ℚ) k) =
      -((-1 : ℚ) ^ k) * PowerSeries.coeff k (U * PowerSeries.X ^ M) := by
    have hsum_series :
        PowerSeries.coeff k
          (∑ r'' ∈ Finset.range (M + 1),
            (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
              PowerSeries.binomialSeries ℚ (p + k - 1 - r''))) =
        PowerSeries.coeff k (U * PowerSeries.X ^ M) := by
      have hterm : ∀ r'' ∈ Finset.range (M + 1),
          (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
            PowerSeries.binomialSeries ℚ (p + k - 1 - r'')) =
          PowerSeries.binomialSeries ℚ (M : ℤ) * U *
            ((-U) ^ r'' * (Nat.choose M r'' : PowerSeries ℚ)) := by
        intro r'' _
        have ha : p + k - 1 - (r'' : ℤ) = (M : ℤ) + (-1 : ℤ) + -(r'' : ℤ) := by omega
        rw [ha, PowerSeries.binomialSeries_add, PowerSeries.binomialSeries_add,
          binomialSeries_rat_neg_nat]
        have hsmul : ((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (1 : PowerSeries ℚ) =
            (-1 : PowerSeries ℚ) ^ r'' * (Nat.choose M r'' : PowerSeries ℚ) := by
          rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast, mul_one]
        calc
          ((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) •
              (PowerSeries.binomialSeries ℚ (M : ℤ) * U * U ^ r'')
            = (((-1 : ℚ) ^ r'' * (Nat.choose M r'' : ℚ) : ℚ) • (1 : PowerSeries ℚ)) *
                (PowerSeries.binomialSeries ℚ (M : ℤ) * U * U ^ r'') := by
              rw [smul_mul_assoc, one_mul]
          _ = PowerSeries.binomialSeries ℚ (M : ℤ) * U *
                ((-U) ^ r'' * (Nat.choose M r'' : PowerSeries ℚ)) := by
              rw [hsmul, neg_pow]
              ring
      have hbinomU :
          (∑ r'' ∈ Finset.range (M + 1), (-U) ^ r'' * (Nat.choose M r'' : PowerSeries ℚ)) =
          (-U + 1) ^ M := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun r'' _ ↦ ?_
        rw [one_pow, mul_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbinomU,
        PowerSeries.binomialSeries_nat]
      have hbase : -U + 1 = PowerSeries.X * U := by
        calc
          -U + 1 = -U + (1 + PowerSeries.X) * U := by rw [h1XU]
          _ = PowerSeries.X * U := by ring
      rw [hbase, mul_pow]
      have hpow1 : ((1 + PowerSeries.X) * U) ^ M = (1 + PowerSeries.X) ^ M * U ^ M :=
        mul_pow _ _ _
      calc
        PowerSeries.coeff k ((1 + PowerSeries.X) ^ M * U * (PowerSeries.X ^ M * U ^ M))
          = PowerSeries.coeff k (U * (((1 + PowerSeries.X) ^ M * U ^ M) * PowerSeries.X ^ M)) := by
            congr 1; ring
        _ = PowerSeries.coeff k (U * (((1 + PowerSeries.X) * U) ^ M * PowerSeries.X ^ M)) := by
            rw [hpow1]
        _ = PowerSeries.coeff k (U * PowerSeries.X ^ M) := by
            rw [h1XU, one_pow, one_mul]
    rw [← hsum_series, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r'' _ ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, binomialSeries_rat_coeff]
    have hsign : (-1 : ℚ) ^ ((k : ℤ) - 1 - (r'' : ℤ)) =
        -((-1 : ℚ) ^ k) * (-1 : ℚ) ^ r'' := by
      rw [negOnePow_int_sub, negOnePow_int_sub, zpow_natCast, zpow_natCast, zpow_one]
      ring
    rw [hsign]
    ring
  rw [hpoly, PowerSeries.coeff_mul_X_pow']
  have hMeq : M = (k + p).toNat := by
    have hcomm : p + (k : ℤ) = (k : ℤ) + p := add_comm _ _
    simp only [M, hcomm]
  rw [hMeq]
  have hsign_of_le : (k + p).toNat ≤ k →
      -((-1 : ℚ) ^ k) * PowerSeries.coeff (k - (k + p).toNat)
        (PowerSeries.binomialSeries ℚ (-1)) = -(-1 : ℚ) ^ (k + p).toNat := by
    intro hle
    rw [binomialSeries_rat_coeff, show ((-1 : ℤ) : ℚ) = -1 by norm_num, ringChoose_neg_one,
      neg_mul, ← pow_add (-1 : ℚ) k (k - (k + p).toNat),
      show k + (k - (k + p).toNat) = 2 * (k - (k + p).toNat) + (k + p).toNat by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  by_cases hpos : 0 < p
  · rw [ite_eq_left (le_of_lt hpos), ite_eq_left hpos, ite_eq_right (by omega), mul_zero, add_zero]
  · by_cases hzero : p = 0
    · subst hzero
      rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0),
        ite_eq_left (by omega), hsign_of_le (by omega), add_neg_cancel]
    · have hneg : p < 0 := by omega
      rw [ite_eq_right (not_le.mpr hneg), ite_eq_right (not_lt.mpr (le_of_lt hneg)),
        ite_eq_left hneg, ite_eq_left (by omega), hsign_of_le (by omega), zero_add]

end Identities

end Papers.arxiv_2409_01415
