module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v1),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QBinomial

import PaperLib.Analysis.QCalculus.Summation
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

/-!
# Auxiliary $q$-Series Identities: $S_M$ and Setup for $T_M, \widetilde{T}_M$

This module formalizes the first part of Appendix B ("Some auxiliary series") of Bouwknegt,
Chern, and Han, *"q-Identities for parafermion theories"* (`arXiv:2403.03464v1`), establishing
closed-form product evaluations and even/odd parity specializations for the finite auxiliary sum
$S_M$, together with the definitions, four-fold sum reductions, and elimination steps for $T_M$ and
$\widetilde{T}_M$ in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2403_03464.auxSeriesS`, `auxSeriesS_eq`, `auxSeriesS_two_mul`,
  `auxSeriesS_two_mul_add_one` (and `*_complex` specializations): definition and closed-form
  evaluations of $S_M$, $S_{2M}$, and $S_{2M+1}$.
* `Papers.arxiv_2403_03464.auxExponent`, `auxTupleFinset`, `auxSeriesT`, `auxSeriesTTilde`,
  `auxSeriesT_eq_sum_four`, `auxSeriesTTilde_eq_sum_four`: five-variable constrained auxiliary
  series $T_M$ and $\widetilde{T}_M$ and their four-fold eliminated-index sums.

## Source correspondence

Corresponds to Appendix B (`\section{Some auxiliary series}`) of
`main.tex`:
* `\eqref{eq:S_M}`: `auxSeriesS`, `auxSeriesS_eq_sum_pairs`.
* `\eqref{eq:SM-exp}`, `\eqref{eq:SM-even}`, `\eqref{eq:SM-odd}`: `auxSeriesS_eq`,
  `auxSeriesS_two_mul`, `auxSeriesS_two_mul_add_one` (and `*_complex`).
* Lemma `\ref{le:T-Exp}` (`\eqref{eq:T-Def}`, `\eqref{eq:T-Def-tilde}`): `auxSeriesT`,
  `auxSeriesTTilde`, `auxSeriesT_eq_sum_four`, `auxSeriesTTilde_eq_sum_four`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_03464

/-! ### Cyclotomic nonvanishing, binomial, and $q$-Pochhammer helpers -/

section Helpers

/-- Nonvanishing of `(q^2; q^2)_n` from nonvanishing of `1 - (q^2)^(k+1)`. -/
lemma qPochhammer_sq_ne_zero {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, 1 - (q ^ 2) ^ (k + 1) ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  exact fun k _ hk ↦ hq k (by rw [pow_succ', hk, sub_self])

/-- Nonvanishing of `1 - (q^2)^(k+1)` inside the open complex unit disk. -/
lemma one_sub_sq_pow_succ_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    1 - (q ^ 2) ^ (k + 1) ≠ 0 := by
  intro h
  have hlt : ‖(q ^ 2) ^ (k + 1)‖ < 1 := by
    rw [norm_pow, norm_pow]; exact pow_lt_one₀ (sq_nonneg ‖q‖)
      (pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) (Nat.succ_ne_zero k)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Nonvanishing of `1 - q^(k+1)` inside the open complex unit disk. -/
lemma one_sub_pow_succ_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    1 - q ^ (k + 1) ≠ 0 := by
  intro h
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq k.succ_ne_zero
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Nonvanishing of `1 - q₀^(k+1)` from nonvanishing of `1 - q₀^(2k+2)`. -/
lemma one_sub_pow_succ_of_two_mul {K : Type*} [Field K] {q₀ : K}
    (hq : ∀ k : ℕ, 1 - q₀ ^ (2 * k + 2) ≠ 0) (k : ℕ) : 1 - q₀ ^ (k + 1) ≠ 0 := fun h ↦ hq k <| by
  rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add,
    show 1 - q₀ ^ (k + 1) * q₀ ^ (k + 1) = (1 - q₀ ^ (k + 1)) * (1 + q₀ ^ (k + 1)) by ring,
    h, zero_mul]

/-- Nonvanishing of `1 + q₀^(k+1)` from nonvanishing of `1 - q₀^(2k+2)`. -/
lemma one_add_pow_succ_of_two_mul {K : Type*} [Field K] {q₀ : K}
    (hq : ∀ k : ℕ, 1 - q₀ ^ (2 * k + 2) ≠ 0) (k : ℕ) : 1 + q₀ ^ (k + 1) ≠ 0 := fun h ↦ hq k <| by
  rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add,
    show 1 - q₀ ^ (k + 1) * q₀ ^ (k + 1) = (1 - q₀ ^ (k + 1)) * (1 + q₀ ^ (k + 1)) by ring,
    h, mul_zero]

/-- Nonvanishing of `(q₀; q₀)_n` from nonvanishing of `1 - q₀^(2k+2)`. -/
lemma qPochhammer_self_ne_zero_of_two_mul {K : Type*} [Field K] {q₀ : K}
    (hq : ∀ k : ℕ, 1 - q₀ ^ (2 * k + 2) ≠ 0) (n : ℕ) : TauCeti.qPochhammer q₀ q₀ n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  exact fun k _ hk ↦ one_sub_pow_succ_of_two_mul hq k (by rw [pow_succ', hk, sub_self])

/-- Nonvanishing of `(-q₀; q₀)_n` from nonvanishing of `1 - q₀^(2k+2)`. -/
lemma qPochhammer_neg_self_ne_zero_of_two_mul {K : Type*} [Field K] {q₀ : K}
    (hq : ∀ k : ℕ, 1 - q₀ ^ (2 * k + 2) ≠ 0) (n : ℕ) : TauCeti.qPochhammer (-q₀) q₀ n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  exact fun k _ hk ↦ one_add_pow_succ_of_two_mul hq k (by linear_combination -hk + pow_succ' q₀ k)

/-- Triangular number identity `2 * Nat.choose n 2 + n = n ^ 2`. -/
lemma two_mul_choose_two_add (n : ℕ) : 2 * Nat.choose n 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring_nf at ih ⊢; omega

/-- Step identity `Nat.choose (M + 1) 2 = M + Nat.choose M 2`. -/
private lemma choose_two_succ_eq (M : ℕ) : Nat.choose (M + 1) 2 = M + Nat.choose M 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Even-index triangular exponent cancellation
`q^C(2M,2) * q^M * (q^2)^(-C(M+1,2)) = q^(M^2-M)`. -/
lemma pow_choose_two_even {K : Type*} [Field K] (M : ℕ) {q : K} (hq0 : q ≠ 0) :
    q ^ Nat.choose (2 * M) 2 * (q ^ M * ((q ^ 2) ^ Nat.choose (M + 1) 2)⁻¹) = q ^ (M ^ 2 - M) := by
  have hc1 := two_mul_choose_two_add (2 * M); have hc2 := two_mul_choose_two_add (M + 1)
  have h2 : M ≤ M ^ 2 := by nlinarith
  have hsub : Nat.choose (2 * M) 2 + M = (M ^ 2 - M) + 2 * Nat.choose (M + 1) 2 := by
    zify [h2] at hc1 hc2 ⊢; nlinarith
  rw [← mul_assoc, ← pow_add, hsub, pow_add, pow_mul q 2, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 hq0)), mul_one]

/-- Shifted even-index triangular exponent cancellation
`q^C(2m+2,2) * (q^2)^(-C(m+1,2)) = q^(m+1)^2`. -/
lemma pow_choose_two_even_succ {K : Type*} [Field K] (m : ℕ) {q : K} (hq0 : q ≠ 0) :
    q ^ Nat.choose ((2 * m + 1) + 1) 2 * ((q ^ 2) ^ Nat.choose (m + 1) 2)⁻¹ =
      q ^ ((m + 1) ^ 2) := by
  have hc1 := two_mul_choose_two_add ((2 * m + 1) + 1); have hc2 := two_mul_choose_two_add (m + 1)
  have hexp : Nat.choose ((2 * m + 1) + 1) 2 = (m + 1) ^ 2 + 2 * Nat.choose (m + 1) 2 := by
    zify at hc1 hc2 ⊢; nlinarith
  rw [hexp, pow_add, pow_mul q 2, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 hq0)), mul_one]

/-- Odd-index triangular exponent cancellation `q^C(2M+1,2) * (q^2)^(-C(M+1,2)) = q^(M^2)`. -/
lemma pow_choose_two_odd {K : Type*} [Field K] (M : ℕ) {q : K} (hq0 : q ≠ 0) :
    q ^ Nat.choose (2 * M + 1) 2 * ((q ^ 2) ^ Nat.choose (M + 1) 2)⁻¹ = q ^ (M ^ 2) := by
  have hc1 := two_mul_choose_two_add (2 * M + 1); have hc2 := two_mul_choose_two_add (M + 1)
  have hsub : Nat.choose (2 * M + 1) 2 = M ^ 2 + 2 * Nat.choose (M + 1) 2 := by
    zify at hc1 hc2 ⊢; nlinarith
  rw [hsub, pow_add, pow_mul q 2, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 hq0)), mul_one]

/-- Odd-index triangular exponent cancellation with extra factor `q^M`. -/
lemma pow_choose_two_odd_mul {K : Type*} [Field K] (M : ℕ) {q : K} (hq0 : q ≠ 0) :
    q ^ Nat.choose (2 * M + 1) 2 * (q ^ M * ((q ^ 2) ^ Nat.choose (M + 1) 2)⁻¹) =
      q ^ (M * (M + 1)) := by
  rw [← mul_assoc, mul_right_comm _ (q ^ M), pow_choose_two_odd M hq0, ← pow_add,
    show M ^ 2 + M = M * (M + 1) by ring]

/-- Finite $q$-binomial identity in base $q^2$ written with signed $q$-powers. -/
lemma qBinom_zpow_sum {K : Type*} [Field K] (N : ℕ) (w q : K) (hq0 : q ≠ 0) :
    (∑ m ∈ Finset.range (N + 1),
      QAnalogue.qBinom (q ^ 2) N m * w ^ m * q ^ (-((m : ℤ) * ((N - m : ℕ) : ℤ)))) =
      TauCeti.qPochhammer (-w * q ^ (1 - (N : ℤ))) (q ^ 2) N := by
  have h := QAnalogue.prod_one_add_mul_pow (q ^ 2) (w * q ^ (1 - (N : ℤ))) N
  have hpoch : TauCeti.qPochhammer (-w * q ^ (1 - (N : ℤ))) (q ^ 2) N =
      ∏ k ∈ Finset.range N, (1 + (w * q ^ (1 - (N : ℤ))) * (q ^ 2) ^ k) := by
    rw [TauCeti.qPochhammer_def]; exact Finset.prod_congr rfl fun k _ ↦ by ring
  rw [hpoch, h]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hqpow : (q ^ 2) ^ (m * (m - 1) / 2) * q ^ ((1 - (N : ℤ)) * (m : ℤ)) =
      q ^ (-((m : ℤ) * ((N - m : ℕ) : ℤ))) := by
    rw [← Nat.choose_two_right m, ← pow_mul q 2 (Nat.choose m 2),
      ← zpow_natCast q (2 * Nat.choose m 2), ← zpow_add₀ hq0]
    congr 1; have hc := two_mul_choose_two_add m; zify [hmN] at hc ⊢; nlinarith
  rw [mul_pow, ← zpow_natCast (q ^ (1 - (N : ℤ))) m, ← zpow_mul,
    show QAnalogue.qBinom (q ^ 2) N m * ((q ^ 2) ^ (m * (m - 1) / 2)) *
        (w ^ m * q ^ ((1 - (N : ℤ)) * (m : ℤ))) =
      QAnalogue.qBinom (q ^ 2) N m * w ^ m *
        ((q ^ 2) ^ (m * (m - 1) / 2) * q ^ ((1 - (N : ℤ)) * (m : ℤ))) by ring, hqpow]

/-- Even-order $q$-Pochhammer reflection `(t q^(1 - 2M); q^2)_(2M)`. -/
lemma qPochhammer_shift_even {K : Type*} [Field K] (M : ℕ) {t q : K}
    (ht : t ≠ 0) (hq0 : q ≠ 0) :
    TauCeti.qPochhammer (t * q ^ (1 - ((2 * M : ℕ) : ℤ))) (q ^ 2) (2 * M) =
      (-1 : K) ^ M * (t * q) ^ M * ((q ^ 2) ^ Nat.choose (M + 1) 2)⁻¹ *
        TauCeti.qPochhammer (t⁻¹ * q) (q ^ 2) M * TauCeti.qPochhammer (t * q) (q ^ 2) M := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hsplit : TauCeti.qPochhammer (t * q ^ (1 - ((2 * M : ℕ) : ℤ))) (q ^ 2) (2 * M) =
      TauCeti.qPochhammer (t * q * ((q ^ 2) ^ M)⁻¹) (q ^ 2) M *
        TauCeti.qPochhammer (t * q) (q ^ 2) M := by
    rw [show 2 * M = M + M by omega, TauCeti.qPochhammer_add]
    congr 2
    · rw [← zpow_natCast (q ^ 2) M, ← zpow_natCast q 2, ← zpow_mul, ← zpow_neg,
        mul_assoc t q, ← zpow_one_add₀ hq0]; congr 2; push_cast; ring
    · rw [← zpow_natCast (q ^ 2) M, ← zpow_natCast q 2, ← zpow_mul, mul_assoc t, ← zpow_add₀ hq0,
        show 1 - ((M + M : ℕ) : ℤ) + ((2 : ℕ) : ℤ) * (M : ℤ) = 1 by push_cast; ring, zpow_one]
  rw [hsplit, QCalculus.qPochhammer_mul_inv_pow_eq (q := q ^ 2) (t := t * q) hq2
    (mul_ne_zero ht hq0) M, show q ^ 2 / (t * q) = t⁻¹ * q by field_simp [ht, hq0]]

/-- Odd-order $q$-Pochhammer reflection `(t q^(-2M); q^2)_(2M+1)`. -/
lemma qPochhammer_shift_odd {K : Type*} [Field K] (M : ℕ) {t q : K}
    (ht : t ≠ 0) (hq0 : q ≠ 0) :
    TauCeti.qPochhammer (t * q ^ (1 - ((2 * M + 1 : ℕ) : ℤ))) (q ^ 2) (2 * M + 1) =
      (-1 : K) ^ M * t ^ M * ((q ^ 2) ^ Nat.choose (M + 1) 2)⁻¹ * (1 - t) *
        TauCeti.qPochhammer (t⁻¹ * q ^ 2) (q ^ 2) M *
        TauCeti.qPochhammer (t * q ^ 2) (q ^ 2) M := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hsplit : TauCeti.qPochhammer (t * q ^ (1 - ((2 * M + 1 : ℕ) : ℤ))) (q ^ 2) (2 * M + 1) =
      TauCeti.qPochhammer (t * ((q ^ 2) ^ M)⁻¹) (q ^ 2) M * (1 - t) *
        TauCeti.qPochhammer (t * q ^ 2) (q ^ 2) M := by
    rw [show 2 * M + 1 = M + (M + 1) by omega, TauCeti.qPochhammer_add,
      TauCeti.qPochhammer_succ_left, ← mul_assoc]
    have hpow1 : q ^ (1 - ((M + (M + 1) : ℕ) : ℤ)) = ((q ^ 2) ^ M)⁻¹ := by
      rw [← zpow_natCast (q ^ 2) M, ← zpow_natCast q 2, ← zpow_mul, ← zpow_neg]
      congr 1; push_cast; ring
    rw [hpow1, mul_assoc t, inv_mul_cancel₀ (pow_ne_zero M hq2), mul_one]
  rw [hsplit, QCalculus.qPochhammer_mul_inv_pow_eq (q := q ^ 2) (t := t) hq2 ht M,
    show q ^ 2 / t = t⁻¹ * q ^ 2 by field_simp [ht]]; ring

end Helpers

/-! ### Auxiliary series $S_M$ -/

section SeriesS

/-- The finite auxiliary series $S_M(x, y; q)$. -/
def auxSeriesS {K : Type*} [Field K] (M : ℕ) (x y q : K) : K :=
  ∑ m ∈ Finset.range (M + 1),
    x ^ m * y ^ (M - m) * q ^ (Nat.choose m 2 + Nat.choose (M - m) 2) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - m))

/-- Unfolding lemma for `auxSeriesS`. -/
theorem auxSeriesS_def {K : Type*} [Field K] (M : ℕ) (x y q : K) :
    auxSeriesS M x y q =
      ∑ m ∈ Finset.range (M + 1),
        x ^ m * y ^ (M - m) * q ^ (Nat.choose m 2 + Nat.choose (M - m) 2) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - m)) := rfl

/-- Equivalence of `auxSeriesS` with the constrained two-index sum over $m + n = M$. -/
theorem auxSeriesS_eq_sum_pairs {K : Type*} [Field K] (M : ℕ) (x y q : K) :
    auxSeriesS M x y q =
      ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 + p.2 = M),
        x ^ p.1 * y ^ p.2 * q ^ (Nat.choose p.1 2 + Nat.choose p.2 2) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2) := by
  rw [auxSeriesS_def]
  refine Finset.sum_nbij' (fun m ↦ (m, M - m)) (fun p ↦ p.1)
    (fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm ⊢; omega)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)
    (fun _ _ ↦ rfl)
    (fun p hp ↦ by rw [Finset.mem_filter] at hp; exact Prod.ext rfl (by dsimp; omega))
    (fun _ _ ↦ rfl)

/-- Closed-form product evaluation of $S_M$ over an arbitrary field. -/
theorem auxSeriesS_eq {K : Type*} [Field K] (M : ℕ) (x : K) {y q : K}
    (hy : y ≠ 0) (hq0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - (q ^ 2) ^ (k + 1) ≠ 0) :
    auxSeriesS M x y q =
      y ^ M * q ^ Nat.choose M 2 *
        TauCeti.qPochhammer (-x * y⁻¹ * q ^ (1 - (M : ℤ))) (q ^ 2) M /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) M := by
  have hqM : TauCeti.qPochhammer (q ^ 2) (q ^ 2) M ≠ 0 := qPochhammer_sq_ne_zero hq M
  rw [auxSeriesS_def, show -x * y⁻¹ * q ^ (1 - (M : ℤ)) = -(x * y⁻¹) * q ^ (1 - (M : ℤ)) by ring,
    ← qBinom_zpow_sum M (x * y⁻¹) q hq0, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hqm : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0 := qPochhammer_sq_ne_zero hq m
  have hqMm : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - m) ≠ 0 :=
    qPochhammer_sq_ne_zero hq (M - m)
  have hexp : ((Nat.choose M 2 : ℕ) : ℤ) + -((m : ℤ) * ((M - m : ℕ) : ℤ)) =
      ((Nat.choose m 2 + Nat.choose (M - m) 2 : ℕ) : ℤ) := by
    have hcM := two_mul_choose_two_add M; have hcm := two_mul_choose_two_add m
    have hcMm := two_mul_choose_two_add (M - m); zify [hmM] at hcM hcm hcMm ⊢; nlinarith
  have hy_pow : y ^ M * (y⁻¹) ^ m = y ^ (M - m) := by
    conv_lhs => rw [show M = (M - m) + m by omega, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hy, one_pow, mul_one]
  rw [QCalculus.qBinom_eq_qPochhammer_div hmM hqm hqMm, mul_pow, ← zpow_natCast q (Nat.choose M 2)]
  conv_lhs =>
    rw [← hy_pow, ← zpow_natCast q (Nat.choose m 2 + Nat.choose (M - m) 2), ← hexp, zpow_add₀ hq0]
  field_simp [hqM, hqm, hqMm]

/-- Even-index specialization $S_{2M}$ over an arbitrary field. -/
theorem auxSeriesS_two_mul {K : Type*} [Field K] (M : ℕ) {x y q : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hq0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - (q ^ 2) ^ (k + 1) ≠ 0) :
    auxSeriesS (2 * M) x y q =
      x ^ M * y ^ M * q ^ (M ^ 2 - M) *
        TauCeti.qPochhammer (-x * y⁻¹ * q) (q ^ 2) M *
        TauCeti.qPochhammer (-x⁻¹ * y * q) (q ^ 2) M /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M) := by
  have ht : -x * y⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hx) (inv_ne_zero hy)
  rw [auxSeriesS_eq (2 * M) x hy hq0 hq, qPochhammer_shift_even M ht hq0,
    show (-x * y⁻¹)⁻¹ * q = -x⁻¹ * y * q by field_simp [hx, hy]]
  have hneg1 : (-1 : K) ^ M * (-x * y⁻¹ * q) ^ M = x ^ M * (y⁻¹) ^ M * q ^ M := by
    rw [← mul_pow, show (-1 : K) * (-x * y⁻¹ * q) = x * y⁻¹ * q by ring, mul_pow, mul_pow]
  have hypow : y ^ (2 * M) * (y⁻¹) ^ M = y ^ M := by
    rw [show 2 * M = M + M by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy,
      one_pow, mul_one]
  congr 1; conv_rhs => rw [← hypow, ← pow_choose_two_even M hq0]
  rw [hneg1]; ring

/-- Odd-index specialization $S_{2M+1}$ over an arbitrary field. -/
theorem auxSeriesS_two_mul_add_one {K : Type*} [Field K] (M : ℕ) {x y q : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hq0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - (q ^ 2) ^ (k + 1) ≠ 0) :
    auxSeriesS (2 * M + 1) x y q =
      (x + y) * x ^ M * y ^ M * q ^ (M ^ 2) *
        TauCeti.qPochhammer (-x * y⁻¹ * q ^ 2) (q ^ 2) M *
        TauCeti.qPochhammer (-x⁻¹ * y * q ^ 2) (q ^ 2) M /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M + 1) := by
  have ht : -x * y⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hx) (inv_ne_zero hy)
  rw [auxSeriesS_eq (2 * M + 1) x hy hq0 hq, qPochhammer_shift_odd M ht hq0,
    show (-x * y⁻¹)⁻¹ * q ^ 2 = -x⁻¹ * y * q ^ 2 by field_simp [hx, hy]]
  have hneg1 : (-1 : K) ^ M * (-x * y⁻¹) ^ M = x ^ M * (y⁻¹) ^ M := by
    rw [← mul_pow, show (-1 : K) * (-x * y⁻¹) = x * y⁻¹ by ring, mul_pow]
  have hypow : y ^ (2 * M + 1) * (y⁻¹) ^ M * (1 - -x * y⁻¹) = (x + y) * y ^ M := by
    rw [show 2 * M + 1 = M + M + 1 by omega, pow_add, pow_add, pow_one]
    have hcancel : y ^ M * (y⁻¹) ^ M = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
    calc
      y ^ M * y ^ M * y * (y⁻¹) ^ M * (1 - -x * y⁻¹)
        = y ^ M * (y ^ M * (y⁻¹) ^ M) * (y + x * (y * y⁻¹)) := by ring
      _ = (x + y) * y ^ M := by rw [hcancel, mul_inv_cancel₀ hy]; ring
  congr 1
  conv_rhs =>
    rw [mul_right_comm (x + y) (x ^ M) (y ^ M), ← hypow, ← pow_choose_two_odd M hq0]
  rw [hneg1]; ring

/-- Complex unit-disk specialization of `auxSeriesS_eq` for $0 < \lVert q \rVert < 1$. -/
theorem auxSeriesS_eq_complex (M : ℕ) (x : ℂ) {y q : ℂ}
    (hy : y ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    auxSeriesS M x y q = y ^ M * q ^ Nat.choose M 2 *
      TauCeti.qPochhammer (-x * y⁻¹ * q ^ (1 - (M : ℤ))) (q ^ 2) M /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) M :=
  auxSeriesS_eq M x hy hq0 (one_sub_sq_pow_succ_ne_zero_of_norm_lt_one hq)

/-- Complex unit-disk specialization of `auxSeriesS_two_mul` for $0 < \lVert q \rVert < 1$. -/
theorem auxSeriesS_two_mul_complex (M : ℕ) {x y q : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    auxSeriesS (2 * M) x y q = x ^ M * y ^ M * q ^ (M ^ 2 - M) *
      TauCeti.qPochhammer (-x * y⁻¹ * q) (q ^ 2) M *
      TauCeti.qPochhammer (-x⁻¹ * y * q) (q ^ 2) M /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M) :=
  auxSeriesS_two_mul M hx hy hq0 (one_sub_sq_pow_succ_ne_zero_of_norm_lt_one hq)

/-- Complex unit-disk specialization of `auxSeriesS_two_mul_add_one` for
$0 < \lVert q \rVert < 1$. -/
theorem auxSeriesS_two_mul_add_one_complex (M : ℕ) {x y q : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    auxSeriesS (2 * M + 1) x y q = (x + y) * x ^ M * y ^ M * q ^ (M ^ 2) *
      TauCeti.qPochhammer (-x * y⁻¹ * q ^ 2) (q ^ 2) M *
      TauCeti.qPochhammer (-x⁻¹ * y * q ^ 2) (q ^ 2) M /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M + 1) :=
  auxSeriesS_two_mul_add_one M hx hy hq0 (one_sub_sq_pow_succ_ne_zero_of_norm_lt_one hq)

end SeriesS

/-! ### Auxiliary series $T_M$ and $\widetilde{T}_M$: definitions, bridges, and Steps 1–2 -/

section SeriesTSetup

/-- Quadratic-linear $q$-exponent in the five-variable constrained summands of $T_M$ and
$\widetilde{T}_M$. -/
def auxExponent (N₁ N₂ N₃ N₄ N₅ : ℕ) : ℕ :=
  N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 + N₄ ^ 2 + N₅ ^ 2 +
    N₁ * N₂ + N₁ * N₃ + N₁ * N₅ + N₂ * N₃ + N₂ * N₄ + N₃ * N₄ + N₃ * N₅ + N₄ * N₅ - N₁ - N₂

/-- Unfolding lemma for `auxExponent`. -/
lemma auxExponent_def (N₁ N₂ N₃ N₄ N₅ : ℕ) :
    auxExponent N₁ N₂ N₃ N₄ N₅ =
      N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 + N₄ ^ 2 + N₅ ^ 2 +
        N₁ * N₂ + N₁ * N₃ + N₁ * N₅ + N₂ * N₃ + N₂ * N₄ + N₃ * N₄ + N₃ * N₅ + N₄ * N₅ -
        N₁ - N₂ := rfl

/-- Finite set of nonnegative integer $5$-tuples $(N_1, N_2, N_3, N_4, N_5)$ satisfying
$N_1 + N_2 + 2 N_3 + N_4 + N_5 = M$. -/
def auxTupleFinset (M : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (M + 1) ×ˢ Finset.range (M + 1) ×ˢ Finset.range (M / 2 + 1) ×ˢ
    Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
    fun t ↦ t.1 + t.2.1 + 2 * t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = M

/-- The five-variable constrained auxiliary series $T_M(z_1, z_2; q)$. -/
def auxSeriesT {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q : K) : K :=
  ∑ t ∈ auxTupleFinset M,
    z₁ ^ (t.1 + t.2.2.1 + t.2.2.2.1) * z₂ ^ (t.2.1 + t.2.2.1 + t.2.2.2.2) *
      q ^ auxExponent t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.1 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.1 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.2.1 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.2.2)

/-- Unfolding lemma for `auxSeriesT`. -/
theorem auxSeriesT_def {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q : K) :
    auxSeriesT M z₁ z₂ q =
      ∑ t ∈ auxTupleFinset M,
        z₁ ^ (t.1 + t.2.2.1 + t.2.2.2.1) * z₂ ^ (t.2.1 + t.2.2.1 + t.2.2.2.2) *
          q ^ auxExponent t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.2.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.2.2) := rfl

/-- The alternating five-variable constrained auxiliary series $\widetilde{T}_M(z_1, z_2; q)$. -/
def auxSeriesTTilde {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q : K) : K :=
  ∑ t ∈ auxTupleFinset M,
    (-1 : K) ^ (t.1 + t.2.1) *
      z₁ ^ (t.1 + t.2.2.1 + t.2.2.2.1) * z₂ ^ (t.2.1 + t.2.2.1 + t.2.2.2.2) *
      q ^ auxExponent t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.1 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.1 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.2.1 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.2.2)

/-- Unfolding lemma for `auxSeriesTTilde`. -/
theorem auxSeriesTTilde_def {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q : K) :
    auxSeriesTTilde M z₁ z₂ q =
      ∑ t ∈ auxTupleFinset M,
        (-1 : K) ^ (t.1 + t.2.1) *
          z₁ ^ (t.1 + t.2.2.1 + t.2.2.2.1) * z₂ ^ (t.2.1 + t.2.2.1 + t.2.2.2.2) *
          q ^ auxExponent t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.2.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) t.2.2.2.2) := rfl

/-- Unified summand for `auxSeriesT` (`ε = 1`) and `auxSeriesTTilde` (`ε = -1`). -/
def auxTerm {K : Type*} [Field K] (z₁ z₂ q ε : K) (N₁ N₂ N₃ N₄ N₅ : ℕ) : K :=
  ε ^ (N₁ + N₂) * z₁ ^ (N₁ + N₃ + N₄) * z₂ ^ (N₂ + N₃ + N₅) *
    q ^ auxExponent N₁ N₂ N₃ N₄ N₅ /
    (TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₁ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₂ *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₃ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₄ *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₅)

/-- Unfolding lemma for `auxTerm`. -/
lemma auxTerm_def {K : Type*} [Field K] (z₁ z₂ q ε : K) (N₁ N₂ N₃ N₄ N₅ : ℕ) :
    auxTerm z₁ z₂ q ε N₁ N₂ N₃ N₄ N₅ =
      ε ^ (N₁ + N₂) * z₁ ^ (N₁ + N₃ + N₄) * z₂ ^ (N₂ + N₃ + N₅) *
        q ^ auxExponent N₁ N₂ N₃ N₄ N₅ /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₁ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₂ *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₃ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₄ *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₅) := rfl

/-- Unified constrained auxiliary sum `auxSeriesTCore M z₁ z₂ q ε`. -/
def auxSeriesTCore {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q ε : K) : K :=
  ∑ t ∈ auxTupleFinset M, auxTerm z₁ z₂ q ε t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

/-- Unfolding lemma for `auxSeriesTCore`. -/
lemma auxSeriesTCore_def {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q ε : K) :
    auxSeriesTCore M z₁ z₂ q ε =
      ∑ t ∈ auxTupleFinset M, auxTerm z₁ z₂ q ε t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := rfl

/-- Specialization `auxSeriesT = auxSeriesTCore ... 1`. -/
lemma auxSeriesT_eq_core {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q : K) :
    auxSeriesT M z₁ z₂ q = auxSeriesTCore M z₁ z₂ q 1 := by
  simp [auxSeriesT_def, auxSeriesTCore, auxTerm]

/-- Specialization `auxSeriesTTilde = auxSeriesTCore ... (-1)`. -/
lemma auxSeriesTTilde_eq_core {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q : K) :
    auxSeriesTTilde M z₁ z₂ q = auxSeriesTCore M z₁ z₂ q (-1) := rfl

private lemma sum_auxTupleFinset_eq_sum_four {K : Type*} [AddCommMonoid K] (M : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → K) :
    (∑ t ∈ auxTupleFinset M, f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) =
      ∑ N₁ ∈ Finset.range (M + 1), ∑ N₂ ∈ Finset.range (M + 1),
        ∑ N₃ ∈ Finset.range (M / 2 + 1), ∑ N₄ ∈ Finset.range (M + 1),
          if N₁ + N₂ + 2 * N₃ + N₄ ≤ M then
            f N₁ N₂ N₃ N₄ (M - (N₁ + N₂ + 2 * N₃ + N₄))
          else 0 := by
  rw [auxTupleFinset, Finset.sum_filter]; simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun N₁ _ ↦ Finset.sum_congr rfl fun N₂ _ ↦
    Finset.sum_congr rfl fun N₃ _ ↦ Finset.sum_congr rfl fun N₄ _ ↦ ?_
  split_ifs with hle
  · rw [Finset.sum_eq_single (M - (N₁ + N₂ + 2 * N₃ + N₄))]
    · exact ite_eq_left (by omega)
    · intro N₅ _ hne; exact ite_eq_right (by omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · exact Finset.sum_eq_zero fun N₅ _ ↦ ite_eq_right (by omega)

/-- Bridge between the $5$-tuple definition of `auxSeriesT` and the four-fold $N_5$-eliminated
iterated sum. -/
theorem auxSeriesT_eq_sum_four {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q : K) :
    auxSeriesT M z₁ z₂ q =
      ∑ N₁ ∈ Finset.range (M + 1), ∑ N₂ ∈ Finset.range (M + 1),
        ∑ N₃ ∈ Finset.range (M / 2 + 1), ∑ N₄ ∈ Finset.range (M + 1),
          if N₁ + N₂ + 2 * N₃ + N₄ ≤ M then
            z₁ ^ (N₁ + N₃ + N₄) * z₂ ^ (N₂ + N₃ + (M - (N₁ + N₂ + 2 * N₃ + N₄))) *
              q ^ auxExponent N₁ N₂ N₃ N₄ (M - (N₁ + N₂ + 2 * N₃ + N₄)) /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₁ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₂ *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₃ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₄ *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - (N₁ + N₂ + 2 * N₃ + N₄)))
          else 0 :=
  sum_auxTupleFinset_eq_sum_four M (fun N₁ N₂ N₃ N₄ N₅ ↦
    z₁ ^ (N₁ + N₃ + N₄) * z₂ ^ (N₂ + N₃ + N₅) * q ^ auxExponent N₁ N₂ N₃ N₄ N₅ /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₁ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₂ *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₃ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₄ *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₅))

/-- Bridge between the $5$-tuple definition of `auxSeriesTTilde` and the four-fold $N_5$-eliminated
iterated sum. -/
theorem auxSeriesTTilde_eq_sum_four {K : Type*} [Field K] (M : ℕ) (z₁ z₂ q : K) :
    auxSeriesTTilde M z₁ z₂ q =
      ∑ N₁ ∈ Finset.range (M + 1), ∑ N₂ ∈ Finset.range (M + 1),
        ∑ N₃ ∈ Finset.range (M / 2 + 1), ∑ N₄ ∈ Finset.range (M + 1),
          if N₁ + N₂ + 2 * N₃ + N₄ ≤ M then
            (-1 : K) ^ (N₁ + N₂) *
              z₁ ^ (N₁ + N₃ + N₄) * z₂ ^ (N₂ + N₃ + (M - (N₁ + N₂ + 2 * N₃ + N₄))) *
              q ^ auxExponent N₁ N₂ N₃ N₄ (M - (N₁ + N₂ + 2 * N₃ + N₄)) /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₁ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₂ *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₃ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₄ *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - (N₁ + N₂ + 2 * N₃ + N₄)))
          else 0 :=
  sum_auxTupleFinset_eq_sum_four M (fun N₁ N₂ N₃ N₄ N₅ ↦
    (-1 : K) ^ (N₁ + N₂) *
      z₁ ^ (N₁ + N₃ + N₄) * z₂ ^ (N₂ + N₃ + N₅) * q ^ auxExponent N₁ N₂ N₃ N₄ N₅ /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₁ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₂ *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₃ * TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₄ *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₅))

/-- Reindexing of `auxTupleFinset M` by `(U, n, N₁, N₂)` where `U = N₁ + N₃ + N₄` and `n = N₃`. -/
lemma sum_auxTupleFinset_eq_sum_UVn {K : Type*} [AddCommMonoid K] (M : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → K) :
    (∑ t ∈ auxTupleFinset M, f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) =
      ∑ U ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (min U (M - U) + 1),
        ∑ N₁ ∈ Finset.range (U - n + 1), ∑ N₂ ∈ Finset.range (M - U - n + 1),
          f N₁ N₂ n (U - n - N₁) (M - U - n - N₂) := by
  let S := (Finset.range (M + 1)).sigma fun U ↦ (Finset.range (min U (M - U) + 1)).sigma fun n ↦
    (Finset.range (U - n + 1)).sigma fun _ ↦ Finset.range (M - U - n + 1)
  have hS :
      (∑ s ∈ S, f s.2.2.1 s.2.2.2 s.2.1 (s.1 - s.2.1 - s.2.2.1) (M - s.1 - s.2.1 - s.2.2.2)) =
        ∑ U ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (min U (M - U) + 1),
          ∑ N₁ ∈ Finset.range (U - n + 1), ∑ N₂ ∈ Finset.range (M - U - n + 1),
            f N₁ N₂ n (U - n - N₁) (M - U - n - N₂) := by simp only [S, Finset.sum_sigma]
  rw [← hS]
  refine Finset.sum_nbij'
    (fun t ↦ ⟨t.1 + t.2.2.1 + t.2.2.2.1, ⟨t.2.2.1, ⟨t.1, t.2.1⟩⟩⟩)
    (fun s ↦ (s.2.2.1, s.2.2.2, s.2.1, s.1 - s.2.1 - s.2.2.1, M - s.1 - s.2.1 - s.2.2.2))
    (fun t ht ↦ by
      simp only [auxTupleFinset, S, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
        Finset.mem_range] at ht ⊢
      rcases ht with ⟨⟨h1, h2, h3, h4, h5⟩, hsum⟩; exact ⟨by omega, by omega, by omega, by omega⟩)
    (fun s hs ↦ by
      simp only [auxTupleFinset, S, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
        Finset.mem_range] at hs ⊢
      rcases hs with ⟨hU, hn, h1, h2⟩
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩)
    (fun t ht ↦ by
      simp only [auxTupleFinset, Finset.mem_filter] at ht
      rcases ht with ⟨_, hsum⟩; ext <;> dsimp <;> omega)
    (fun s hs ↦ by
      rcases s with ⟨U, ⟨n, ⟨N₁, N₂⟩⟩⟩
      simp only [S, Finset.mem_sigma, Finset.mem_range] at hs
      rcases hs with ⟨hU, hn, h1, h2⟩; dsimp
      have hU_eq : N₁ + n + (U - n - N₁) = U := by omega
      rw [hU_eq])
    (fun t ht ↦ by
      simp only [auxTupleFinset, Finset.mem_filter] at ht
      rcases ht with ⟨_, hsum⟩; dsimp; congr 2 <;> omega)

/-- Decomposition of `auxExponent` in the `(U, V, n, N₁, N₂)` coordinates. -/
lemma auxExponent_eq {U V n N₁ N₂ : ℕ}
    (hnU : n ≤ U) (hnV : n ≤ V) (h1 : N₁ ≤ U - n) (h2 : N₂ ≤ V - n) :
    auxExponent N₁ N₂ n (U - n - N₁) (V - n - N₂) =
      U * V + (N₁ ^ 2 + (U - n - N₁) ^ 2 - N₁) + (N₂ ^ 2 + (V - n - N₂) ^ 2 - N₂) := by
  unfold auxExponent
  let A₁ : ℕ := U - n - N₁; let A₂ : ℕ := V - n - N₂
  have hU_eq : U = n + N₁ + A₁ := by dsimp [A₁]; omega
  have hV_eq : V = n + N₂ + A₂ := by dsimp [A₂]; omega
  change (N₁ ^ 2 + N₂ ^ 2 + n ^ 2 + A₁ ^ 2 + A₂ ^ 2 +
      N₁ * N₂ + N₁ * n + N₁ * A₂ + N₂ * n + N₂ * A₁ + n * A₁ + n * A₂ + A₁ * A₂ - N₁ - N₂) =
    U * V + (N₁ ^ 2 + A₁ ^ 2 - N₁) + (N₂ ^ 2 + A₂ ^ 2 - N₂)
  rw [hU_eq, hV_eq, Nat.sub_sub]
  have hN1 : N₁ ≤ N₁ ^ 2 + A₁ ^ 2 := by nlinarith
  have hN2 : N₂ ≤ N₂ ^ 2 + A₂ ^ 2 := by nlinarith
  have hsum : N₁ + N₂ ≤ N₁ ^ 2 + N₂ ^ 2 + n ^ 2 + A₁ ^ 2 + A₂ ^ 2 +
      N₁ * N₂ + N₁ * n + N₁ * A₂ + N₂ * n + N₂ * A₁ + n * A₁ + n * A₂ + A₁ * A₂ := by nlinarith
  zify [hsum, hN1, hN2]; ring

/-- Sign-absorption identity `ε^m * q^(m^2 + (A - m)^2 - m) = ε^A * (ε * q)^(m^2 + (A - m)^2 - m)`
when `ε^2 = 1`. -/
lemma sign_pow_quad_eq {K : Type*} [Field K] {ε q : K} (hε : ε ^ 2 = 1)
    {A m : ℕ} (hm : m ≤ A) :
    ε ^ m * q ^ (m ^ 2 + (A - m) ^ 2 - m) = ε ^ A * (ε * q) ^ (m ^ 2 + (A - m) ^ 2 - m) := by
  have hm2 : m ≤ m ^ 2 + (A - m) ^ 2 := by nlinarith
  have h_id : m + (m ^ 2 + (A - m) ^ 2 - m) =
      A + 2 * (Nat.choose m 2 + Nat.choose (A - m) 2) := by
    have hc1 := two_mul_choose_two_add m; have hc2 := two_mul_choose_two_add (A - m)
    zify [hm, hm2] at hc1 hc2 ⊢; nlinarith
  have hε_sq : ∀ k : ℕ, ε ^ k * ε ^ k = 1 := fun k ↦ by
    rw [← pow_add, ← two_mul, pow_mul, hε, one_pow]
  have h1 : ε ^ m * (ε * q) ^ (m ^ 2 + (A - m) ^ 2 - m) =
      ε ^ A * q ^ (m ^ 2 + (A - m) ^ 2 - m) := by
    rw [mul_pow, ← mul_assoc, ← pow_add, h_id, pow_add, pow_mul, hε, one_pow, mul_one]
  calc
    ε ^ m * q ^ (m ^ 2 + (A - m) ^ 2 - m)
      = ε ^ m * (ε ^ A * (ε ^ A * q ^ (m ^ 2 + (A - m) ^ 2 - m))) := by
          rw [← mul_assoc (ε ^ A), hε_sq A, one_mul]
    _ = (ε ^ m * ε ^ m) * (ε ^ A * (ε * q) ^ (m ^ 2 + (A - m) ^ 2 - m)) := by rw [← h1]; ring
    _ = _ := by rw [hε_sq m, one_mul]

/-- Step-2 Gaussian $q$-binomial identity reducing base $q_0^2$ to base $q_0$. -/
lemma sum_step2 {K : Type*} [Field K] {q₀ : K}
    (hq : ∀ k : ℕ, 1 - q₀ ^ (2 * k + 2) ≠ 0) (A : ℕ) :
    ∑ m ∈ Finset.range (A + 1),
      q₀ ^ (m ^ 2 + (A - m) ^ 2 - m) /
        (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) m *
          TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) (A - m)) =
      q₀ ^ Nat.choose A 2 / TauCeti.qPochhammer q₀ q₀ A := by
  have hq_sq : ∀ k : ℕ, 1 - (q₀ ^ 2) ^ (k + 1) ≠ 0 := fun k ↦ by
    rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]; exact hq k
  induction A with
  | zero => simp
  | succ A ih =>
    have h1_ne : 1 - q₀ ^ (A + 1) ≠ 0 := one_sub_pow_succ_of_two_mul hq A
    have h2_ne : 1 + q₀ ^ (A + 1) ≠ 0 := one_add_pow_succ_of_two_mul hq A
    have hfac2 : 1 - q₀ ^ (2 * A + 2) = (1 - q₀ ^ (A + 1)) * (1 + q₀ ^ (A + 1)) := by
      rw [show 2 * A + 2 = (A + 1) + (A + 1) by omega, pow_add]; ring
    apply mul_left_cancel₀ (hq A); rw [Finset.mul_sum]
    let term : ℕ → ℕ → K := fun B m ↦
      q₀ ^ (m ^ 2 + (B - m) ^ 2 - m) /
        (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) m *
          TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) (B - m))
    have hrev :
        (∑ k ∈ Finset.range (A + 1), q₀ ^ (2 * k) * term A k) =
          q₀ ^ A * ∑ m ∈ Finset.range (A + 1), term A m := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun k ↦ A - k) (fun m ↦ A - m)
        (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
        (fun m hm ↦ by rw [Finset.mem_range] at hm ⊢; omega)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
        (fun m hm ↦ by rw [Finset.mem_range] at hm; omega) (fun k hk ↦ ?_)
      rw [Finset.mem_range] at hk; dsimp [term]
      have hk_le : k ≤ k ^ 2 + (A - k) ^ 2 := by nlinarith
      have hAk_le : A - k ≤ (A - k) ^ 2 + k ^ 2 := by nlinarith
      rw [show A - (A - k) = k by omega]
      have hexp : 2 * k + (k ^ 2 + (A - k) ^ 2 - k) = A + ((A - k) ^ 2 + k ^ 2 - (A - k)) := by
        zify [show k ≤ A by omega, hk_le, hAk_le]; ring
      rw [mul_div_assoc', ← pow_add, hexp, pow_add, mul_div_assoc',
        mul_comm (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) k)]
    have hsplit : ∀ m ∈ Finset.range (A + 1 + 1),
        (1 - q₀ ^ (2 * A + 2)) * term (A + 1) m =
          (if m = 0 then 0 else q₀ ^ (2 * (m - 1)) * term A (m - 1)) +
            (if m = A + 1 then 0 else q₀ ^ (2 * A + 1) * term A m) := fun m hm ↦ by
      rw [Finset.mem_range] at hm
      have hmA1 : m ≤ A + 1 := Nat.lt_succ_iff.mp hm
      have hsplit_q : 1 - q₀ ^ (2 * A + 2) =
          (1 - (q₀ ^ 2) ^ m) + (q₀ ^ 2) ^ m * (1 - (q₀ ^ 2) ^ (A + 1 - m)) := by
        rw [← pow_mul q₀ 2 m, ← pow_mul q₀ 2 (A + 1 - m), mul_sub, ← pow_add,
          show 2 * m + 2 * (A + 1 - m) = 2 * A + 2 by omega]; ring
      have hp1 : (1 - (q₀ ^ 2) ^ m) * term (A + 1) m =
          if m = 0 then 0 else q₀ ^ (2 * (m - 1)) * term A (m - 1) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · rw [ite_eq_right hm0]
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          rw [Nat.add_sub_cancel]; dsimp [term]
          have hk_le : k ≤ k ^ 2 + (A - k) ^ 2 := by nlinarith
          have hk1_le : k + 1 ≤ (k + 1) ^ 2 + (A - k) ^ 2 := by nlinarith
          have hexp : (k + 1) ^ 2 + (A - k) ^ 2 - (k + 1) =
              2 * k + (k ^ 2 + (A - k) ^ 2 - k) := by zify [hk_le, hk1_le]; ring
          rw [show A + 1 - (k + 1) = A - k by omega,
            TauCeti.qPochhammer_succ (q₀ ^ 2) (q₀ ^ 2) k, ← pow_succ' (q₀ ^ 2) k, hexp]
          field_simp [hq_sq k, qPochhammer_sq_ne_zero hq_sq k,
            qPochhammer_sq_ne_zero hq_sq (A - k)]
          exact pow_add q₀ (2 * k) _
      have hp2 : (q₀ ^ 2) ^ m * (1 - (q₀ ^ 2) ^ (A + 1 - m)) * term (A + 1) m =
          if m = A + 1 then 0 else q₀ ^ (2 * A + 1) * term A m := by
        rcases eq_or_ne m (A + 1) with rfl | hmA
        · simp
        · rw [ite_eq_right hmA]
          obtain ⟨d, hd⟩ : ∃ d, A - m = d := ⟨A - m, rfl⟩
          dsimp [term]
          have hm1_le : m ≤ m ^ 2 + (d + 1) ^ 2 := by nlinarith
          have hm0_le : m ≤ m ^ 2 + d ^ 2 := by nlinarith
          have hexp : 2 * m + (m ^ 2 + (d + 1) ^ 2 - m) = (2 * A + 1) + (m ^ 2 + d ^ 2 - m) := by
            have hA : A = m + d := by omega
            subst hA; zify [hm1_le, hm0_le]; ring
          rw [show A + 1 - m = d + 1 by omega, hd,
            TauCeti.qPochhammer_succ (q₀ ^ 2) (q₀ ^ 2) d, ← pow_succ' (q₀ ^ 2) d,
            ← pow_mul q₀ 2 m]
          field_simp [hq_sq d, qPochhammer_sq_ne_zero hq_sq m, qPochhammer_sq_ne_zero hq_sq d]
          rw [← pow_add, hexp, pow_add]
      rw [hsplit_q, add_mul, hp1, hp2]
    have hsum1 :
        (∑ m ∈ Finset.range (A + 1 + 1),
          if m = 0 then 0 else q₀ ^ (2 * (m - 1)) * term A (m - 1)) =
        ∑ k ∈ Finset.range (A + 1), q₀ ^ (2 * k) * term A k := by
      rw [Finset.sum_range_succ']; simp
    have hsum2 :
        (∑ m ∈ Finset.range (A + 1 + 1),
          if m = A + 1 then 0 else q₀ ^ (2 * A + 1) * term A m) =
        q₀ ^ (2 * A + 1) * ∑ m ∈ Finset.range (A + 1), term A m := by
      rw [Finset.sum_range_succ, ite_eq_left rfl, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm ↦ ite_eq_right (by rw [Finset.mem_range] at hm; omega)
    have hqA_ne : TauCeti.qPochhammer q₀ q₀ A ≠ 0 := qPochhammer_self_ne_zero_of_two_mul hq A
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsum1, hsum2, hrev, ← add_mul, ih,
      hfac2, choose_two_succ_eq, pow_add q₀ A, TauCeti.qPochhammer_succ q₀ q₀ A, ← pow_succ' q₀ A,
      show q₀ ^ A + q₀ ^ (2 * A + 1) = q₀ ^ A * (1 + q₀ ^ (A + 1)) by
        rw [show 2 * A + 1 = A + (A + 1) by omega, pow_add]; ring]
    field_simp [h1_ne, h2_ne, hqA_ne]; ring

end SeriesTSetup

end Papers.arxiv_2403_03464
