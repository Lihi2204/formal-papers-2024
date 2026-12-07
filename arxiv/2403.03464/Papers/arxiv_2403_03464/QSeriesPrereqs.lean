module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.Defs

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Appendix A $q$-Series Prerequisites for Parafermion Theories

This module formalizes the $q$-series prerequisites from Appendix A of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), stated over $\mathbb{C}$ with
explicit convergence and nonvanishing hypotheses.

## Main declarations

* `Papers.arxiv_2403_03464.eulerE_neg_eq`, `Papers.arxiv_2403_03464.summable_ramanujanPhi`,
  `Papers.arxiv_2403_03464.ramanujanPhi_neg_eq_prod`,
  `Papers.arxiv_2403_03464.ramanujanPhi_eq_prod`,
  `Papers.arxiv_2403_03464.summable_ramanujanPsi`,
  `Papers.arxiv_2403_03464.ramanujanPsi_eq_prod`: infinite-product representations of
  Ramanujan's theta functions $\phi(q), \psi(q)$ and $E(-q)$.
* `Papers.arxiv_2403_03464.euler_first_sum`, `Papers.arxiv_2403_03464.euler_second_sum`:
  Lemma 1 (Euler's summations).
* `Papers.arxiv_2403_03464.jacobi_triple_product`: Lemma 2 (Jacobi's triple product identity).
* `Papers.arxiv_2403_03464.qBinomial_finite`: Lemma 3 (finite $q$-binomial theorem).
* `Papers.arxiv_2403_03464.qChuVandermonde_special`,
  `Papers.arxiv_2403_03464.qChuVandermonde_special_of_norm_lt_one`: Lemma 9 (special
  $q$-Chu--Vandermonde summation).
* `Papers.arxiv_2403_03464.invQPochInt`, `Papers.arxiv_2403_03464.summable_qGauss_special`,
  `Papers.arxiv_2403_03464.qGauss_special`: Lemma 10 (special $q$-Gauss summation).
* `Papers.arxiv_2403_03464.summable_double_sum_rep`,
  `Papers.arxiv_2403_03464.double_sum_rep`, `Papers.arxiv_2403_03464.double_sum_rep_qPow`:
  Lemma 11 (double bilateral theta-sum representation).

## Source correspondence

* Appendix A (`\eqref{eq:phi-def}`--`\eqref{eq:psi-def}`): `eulerE_neg_eq`,
  `ramanujanPhi_neg_eq_prod`, `ramanujanPhi_eq_prod`, `ramanujanPsi_eq_prod`.
* Appendix A, Lemma 1 (`\eqref{eq:Eul-1}`, `\eqref{eq:Eul-2}`): `euler_first_sum`,
  `euler_second_sum`.
* Appendix A, Lemma 2 (`\eqref{eq:JTP}`): `jacobi_triple_product`.
* Appendix A, Lemma 3 (`\eqref{eq:q-Bin}`): `qBinomial_finite`.
* Appendix A, Lemma 9 (`\eqref{eq:q-CV-spe}`): `qChuVandermonde_special`,
  `qChuVandermonde_special_of_norm_lt_one`.
* Appendix A, Lemma 10 (`\eqref{eq:q-Gauss-spe}`): `invQPochInt`, `qGauss_special`.
* Appendix A, Lemma 11 (`\ref{le:double-sum-rep}`, `\eqref{eq:double-sum-rep}`):
  `double_sum_rep`, `double_sum_rep_qPow`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_03464

/-! ### Private analytic and algebraic helpers -/

section Helpers

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma norm_mul_pow_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_qPochhammerInf_mul_pow_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (a * q ^ n) q‖ ≤ (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have h1 : ‖1 - a * q ^ n‖ ≤ 1 + ‖a‖ :=
    (norm_sub_le (1 : ℂ) (a * q ^ n)).trans (by rw [norm_one]; linarith [norm_mul_pow_le hq a n])
  have h2 : ‖q‖ * ‖a * q ^ n‖ / (1 - ‖q‖) ≤ ‖a‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans (norm_mul_pow_le hq a n))
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (a * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma qPochhammerInf_mul_div_self {c q : ℂ} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammerInf c q =
      (TauCeti.qPochhammer c q n)⁻¹ := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n
  rw [hfac]
  field_simp [left_ne_zero_of_mul (hfac ▸ hc), right_ne_zero_of_mul (hfac ▸ hc)]

private lemma norm_inv_qPochhammer_le {c q : ℂ} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    ‖(TauCeti.qPochhammer c q n)⁻¹‖ ≤
      (1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf c q‖ := by
  rw [← qPochhammerInf_mul_div_self hq hc n, norm_div]
  exact div_le_div_of_nonneg_right (norm_qPochhammerInf_mul_pow_le hq c n) (norm_nonneg _)

private lemma neg_one_pow_natAbs_sq (n : ℤ) : (-1 : ℂ) ^ (n.natAbs ^ 2) = (-1 : ℂ) ^ n := by
  have hpar : Even (n.natAbs ^ 2) ↔ Even n := by
    rw [Nat.even_pow, and_iff_left two_ne_zero, Int.even_iff, Nat.even_iff]
    omega
  by_cases h : Even n
  · have h' : Even (n.natAbs ^ 2) := hpar.mpr h
    rw [h'.neg_one_pow, h.neg_one_zpow]
  · have ho : Odd n := Int.not_even_iff_odd.mp h
    have ho' : Odd (n.natAbs ^ 2) := Nat.not_even_iff_odd.mp (mt hpar.mp h)
    rw [ho'.neg_one_pow, ho.neg_one_zpow]

private lemma two_mul_int_mul_pred_div_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

end Helpers

/-! ### Ramanujan theta product formulas -/

section RamanujanTheta

/-- Sign-flip formula for Euler's product:
$E(-q) = E(q^2)^3 / (E(q) E(q^4))$ for $\lVert q \rVert < 1$. -/
theorem eulerE_neg_eq {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE (-q) = eulerE (q ^ 2) ^ 3 / (eulerE q * eulerE (q ^ 4)) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h1 := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hnq
  rw [neg_sq, neg_mul_neg, ← sq] at h1
  have h2 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
  have h3 := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [← sq] at h3
  have h4 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h4
  have hq_odd_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hE1_ne : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2_ne : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
  have hE4_ne : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
  simp only [eulerE_def] at hE1_ne hE2_ne hE4_ne ⊢
  rw [h1]
  have hneg_odd : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) := by
    have hA : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) :=
      eq_div_of_mul_eq hE4_ne h4.symm
    have hB : TauCeti.qPochhammerInf q (q ^ 2) =
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
      eq_div_of_mul_eq hE2_ne h3.symm
    have hC : TauCeti.qPochhammerInf (-q) (q ^ 2) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) / TauCeti.qPochhammerInf q (q ^ 2) :=
      eq_div_of_mul_eq hq_odd_ne (by rw [mul_comm]; exact h2.symm)
    rw [hC, hA, hB]
    field_simp [hE1_ne, hE2_ne, hE4_ne]
  rw [hneg_odd]
  field_simp [hE1_ne, hE4_ne]

/-- Summability of Ramanujan's theta series $\sum_{n \in \mathbb{Z}} q^{n^2}$ for
$\lVert q \rVert < 1$. -/
theorem summable_ramanujanPhi {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ q ^ (n.natAbs ^ 2) := by
  have hgeom : Summable fun n : ℤ ↦ ‖q‖ ^ n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one (norm_nonneg q) hq
    · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow two_ne_zero n.natAbs)

/-- Product formula for $\phi(-q)$: $\phi(-q) = E(q)^2 / E(q^2)$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_neg_eq_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi (-q) = eulerE q ^ 2 / eulerE (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [neg_zero, ramanujanPhi_def, tsum_eq_single (0 : ℤ)]
    · simp [eulerE_def]
    · intro n hn
      have hne : n.natAbs ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)
      exact zero_pow hne
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hjtp := QCalculus.tsum_jacobi_triple_product (q := q ^ 2) (z := q) hq2 hq0
    rw [show q ^ 2 / q = q by field_simp [hq0]] at hjtp
    have hsum : ramanujanPhi (-q) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 2) ^ (n * (n - 1) / 2) * q ^ n := by
      rw [ramanujanPhi_def]
      refine tsum_congr fun n ↦ ?_
      rw [neg_eq_neg_one_mul q, mul_pow, neg_one_pow_natAbs_sq, mul_assoc,
        ← zpow_natCast q (n.natAbs ^ 2), ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
      congr 2
      have h2 := two_mul_int_mul_pred_div_two n
      have hsq : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      rw [hsq, Nat.cast_ofNat, h2]; ring
    have heven := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
    rw [← sq] at heven
    have hE2_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    rw [hsum, hjtp, eulerE_def, eulerE_def, heven]
    field_simp [hE2_ne]

/-- Product formula for Ramanujan's theta function $\phi(q)$ (`\eqref{eq:phi-def}`):
$\phi(q) = E(q^2)^5 / (E(q)^2 E(q^4)^2)$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_eq_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q = eulerE (q ^ 2) ^ 5 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have h := ramanujanPhi_neg_eq_prod hnq
  rw [neg_neg, neg_sq, eulerE_neg_eq hq] at h
  have hE1_ne : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2_ne : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero (norm_pow_lt_one hq two_ne_zero)
  have hE4_ne : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero (norm_pow_lt_one hq (by norm_num))
  rw [h]
  field_simp [hE1_ne, hE2_ne, hE4_ne]

/-- Summability of Ramanujan's theta series $\sum_{n \ge 0} q^{n(n + 1)/2}$ for
$\lVert q \rVert < 1$. -/
theorem summable_ramanujanPsi {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun n ↦ ?_
  rw [norm_pow]
  have hle : n ≤ n * (n + 1) / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
      omega
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle

/-- Product formula for Ramanujan's theta function $\psi(q)$ (`\eqref{eq:psi-def}`):
$\psi(q) = E(q^2)^2 / E(q)$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_eq_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q = eulerE (q ^ 2) ^ 2 / eulerE q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [ramanujanPsi_def, tsum_eq_single 0]
    · simp [eulerE_def]
    · intro n hn
      have hpos : n * (n + 1) / 2 ≠ 0 := by
        cases n with
        | zero => exact absurd rfl hn
        | succ m =>
          have : 2 ≤ (m + 1) * (m + 1 + 1) := by nlinarith
          omega
      exact zero_pow hpos
  · have hjtp := QCalculus.tsum_jacobi_triple_product_pos (q := q) (z := q) hq hq0
    rw [show -q / q = -1 by field_simp [hq0]] at hjtp
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-1 : ℂ)
    rw [show (1 : ℂ) - -1 = 2 by ring, neg_one_mul] at hshift
    rw [hshift] at hjtp
    have hsplit : (∑' n : ℤ, q ^ (n * (n - 1) / 2) * q ^ n) = 2 * ramanujanPsi q := by
      have hsum_int : Summable fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * q ^ n := by
        refine Summable.of_norm
          ((QCalculus.summable_norm_jacobi_triple_product hq hq0).congr fun n ↦ ?_)
        simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * q ^ n)
        (hsum_int.comp_injective Int.ofNat_injective)
        (hsum_int.comp_injective fun a b h ↦ by omega)]
      have hpos : (∑' k : ℕ, q ^ ((k : ℤ) * ((k : ℤ) - 1) / 2) * q ^ (k : ℤ)) =
          ramanujanPsi q := by
        rw [ramanujanPsi_def]
        refine tsum_congr fun k ↦ ?_
        rw [← zpow_add₀ hq0, ← zpow_natCast]
        congr 1
        have h2 := two_mul_int_mul_pred_div_two (k : ℤ)
        have h2n : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = ((k * (k + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
        have hmul : (k : ℤ) * ((k : ℤ) - 1) + 2 * (k : ℤ) = ((k * (k + 1) : ℕ) : ℤ) := by
          push_cast; ring
        omega
      have hneg : (∑' k : ℕ, q ^ ((-((k : ℤ) + 1)) * ((-((k : ℤ) + 1)) - 1) / 2) *
            q ^ (-((k : ℤ) + 1))) = ramanujanPsi q := by
        rw [ramanujanPsi_def]
        refine tsum_congr fun k ↦ ?_
        rw [← zpow_add₀ hq0, ← zpow_natCast]
        congr 1
        have h2 := two_mul_int_mul_pred_div_two (-((k : ℤ) + 1))
        have h2n : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = ((k * (k + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
        have hmul : (-((k : ℤ) + 1)) * ((-((k : ℤ) + 1)) - 1) + 2 * (-((k : ℤ) + 1)) =
            ((k * (k + 1) : ℕ) : ℤ) := by
          push_cast; ring
        omega
      rw [hpos, hneg]; ring
    have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
    have hE1_ne : eulerE q ≠ 0 := eulerE_ne_zero hq
    rw [eulerE_def] at hE1_ne ⊢
    rw [eulerE_def]
    have h2eq : 2 * ramanujanPsi q = 2 * (TauCeti.qPochhammerInf q q *
        TauCeti.qPochhammerInf (-q) q ^ 2) := by
      rw [← hsplit, hjtp]; ring
    have hpsi : ramanujanPsi q =
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q ^ 2 :=
      mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq
    rw [hpsi, hsq]
    field_simp [hE1_ne]

end RamanujanTheta

/-! ### Lemmas 1--3: Euler summations, Jacobi triple product, and finite $q$-binomial theorem -/

section ClassicalIdentities

/-- Lemma 1, first part (`\eqref{eq:Eul-1}`): Euler's first $q$-exponential summation
$1 / (z; q)_\infty = \sum_{n \ge 0} z^n / (q; q)_n$ for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$. -/
theorem euler_first_sum {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (TauCeti.qPochhammerInf z q)⁻¹ = ∑' n : ℕ, z ^ n / TauCeti.qPochhammer q q n := by
  rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq hz, one_div]

/-- Lemma 1, second part (`\eqref{eq:Eul-2}`): Euler's second $q$-exponential summation
$(z; q)_\infty = \sum_{n \ge 0} (-1)^n z^n q^{\binom{n}{2}} / (q; q)_n$ for
$\lVert q \rVert < 1$ and all $z \in \mathbb{C}$. -/
theorem euler_second_sum {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    TauCeti.qPochhammerInf z q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * q ^ (Nat.choose n 2) / TauCeti.qPochhammer q q n := by
  rw [← QCalculus.tsum_euler_qPochhammerInf hq z]
  exact tsum_congr fun n ↦ by ring

/-- Lemma 2 (`\eqref{eq:JTP}`): Jacobi's triple product identity
$(q, z, q / z; q)_\infty = \sum_{n \in \mathbb{Z}} (-1)^n z^n q^{n(n - 1)/2}$ for
$\lVert q \rVert < 1$ and $z \ne 0$. -/
theorem jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (q / z) q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * z ^ n * q ^ (n * (n - 1) / 2) := by
  rw [← QCalculus.tsum_jacobi_triple_product hq hz]
  exact tsum_congr fun n ↦ by ring

/-- Lemma 3 (`\eqref{eq:q-Bin}`): finite $q$-binomial theorem
$(z; q)_N = \sum_{n = 0}^N (-1)^n z^n q^{\binom{n}{2}} \binom{N}{n}_q$. -/
theorem qBinomial_finite (z q : ℂ) (N : ℕ) :
    TauCeti.qPochhammer z q N =
      ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * z ^ n * q ^ (Nat.choose n 2) * QAnalogue.qBinom q N n := by
  rw [QCalculus.qPochhammer_eq_sum_qBinom z q N]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

end ClassicalIdentities

/-! ### Lemma 9: Special $q$-Chu--Vandermonde summation -/

section QChuVandermondeSpecial

private lemma qPochhammer_self_ne_zero_of_forall {q : ℂ}
    (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) (n : ℕ) : TauCeti.qPochhammer q q n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
    exact mul_ne_zero ih (hq n)

/-- Lemma 9 (`\eqref{eq:q-CV-spe}`): special $q$-Chu--Vandermonde summation for integers
$M, N \ge 0$, $q \ne 0$, and $1 - q^{k + 1} \ne 0$ for all $k \in \mathbb{N}$:
$\sum_{n = 0}^{\min(M, N)} \frac{q^{n^2 - (M + N) n}}{(q; q)_n (q; q)_{M - n} (q; q)_{N - n}} =
\frac{q^{-M N}}{(q; q)_M (q; q)_N}$. -/
theorem qChuVandermonde_special (M N : ℕ) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) :
    (∑ n ∈ Finset.range (min M N + 1),
        q ^ ((n : ℤ) ^ 2 - ((M : ℤ) + (N : ℤ)) * (n : ℤ)) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (M - n) *
            TauCeti.qPochhammer q q (N - n))) =
      q ^ (-((M : ℤ) * (N : ℤ))) /
        (TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N) := by
  have hqM := qPochhammer_self_ne_zero_of_forall hq M
  have hqN := qPochhammer_self_ne_zero_of_forall hq N
  have hcv := QCalculus.sum_qChuVandermonde_right hq0 ((q ^ M)⁻¹) (0 : ℂ) hqN
    (by simp : TauCeti.qPochhammer (0 : ℂ) q N ≠ 0)
  simp only [zero_mul, sub_zero, TauCeti.qPochhammer_zero_left, mul_one, div_one,
    Finset.prod_const, Finset.card_range] at hcv
  have htrunc :
      (∑ n ∈ Finset.range (N + 1),
          TauCeti.qPochhammer ((q ^ N)⁻¹) q n * TauCeti.qPochhammer ((q ^ M)⁻¹) q n /
            TauCeti.qPochhammer q q n * q ^ n) =
        ∑ n ∈ Finset.range (min M N + 1),
          TauCeti.qPochhammer ((q ^ N)⁻¹) q n * TauCeti.qPochhammer ((q ^ M)⁻¹) q n /
            TauCeti.qPochhammer q q n * q ^ n := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun n hn hnot ↦ ?_
    rw [Finset.mem_range] at hn hnot
    have hMn : M < n := by omega
    rw [QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0 hMn, mul_zero, zero_div, zero_mul]
  rw [htrunc] at hcv
  have hdiv := congrArg (· / (TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N)) hcv
  rw [Finset.sum_div] at hdiv
  have hrhs : ((q ^ M)⁻¹) ^ N = q ^ (-((M : ℤ) * (N : ℤ))) := by
    rw [inv_pow, ← pow_mul, zpow_neg, ← Nat.cast_mul, zpow_natCast]
  rw [hrhs] at hdiv
  rw [← hdiv]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnle : n ≤ min M N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hnM : n ≤ M := hnle.trans (min_le_left M N)
  have hnN : n ≤ N := hnle.trans (min_le_right M N)
  have hqn := qPochhammer_self_ne_zero_of_forall hq n
  have hqMn := qPochhammer_self_ne_zero_of_forall hq (M - n)
  have hqNn := qPochhammer_self_ne_zero_of_forall hq (N - n)
  rw [QCalculus.qPochhammer_inv_pow_eq hq0 hnN hqNn,
    QCalculus.qPochhammer_inv_pow_eq hq0 hnM hqMn]
  have hcho : 2 * n.choose 2 + n = n ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n <;> simp; ring
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpow : q ^ ((n : ℤ) ^ 2 - ((M : ℤ) + (N : ℤ)) * (n : ℤ)) =
      q ^ (n.choose 2) * q ^ (n.choose 2) * q ^ n * (q ^ (N * n))⁻¹ * (q ^ (M * n))⁻¹ := by
    rw [← pow_add, ← pow_add, ← two_mul, hcho, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_neg, ← zpow_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  rw [hpow]
  have hqMn_ne : q ^ (M * n) ≠ 0 := pow_ne_zero _ hq0
  have hqNn_ne : q ^ (N * n) ≠ 0 := pow_ne_zero _ hq0
  field_simp [hqM, hqN, hqn, hqMn, hqNn, hqMn_ne, hqNn_ne]
  linear_combination -hsign

/-- Corollary of Lemma 9 for $q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem qChuVandermonde_special_of_norm_lt_one (M N : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑ n ∈ Finset.range (min M N + 1),
        q ^ ((n : ℤ) ^ 2 - ((M : ℤ) + (N : ℤ)) * (n : ℤ)) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (M - n) *
            TauCeti.qPochhammer q q (N - n))) =
      q ^ (-((M : ℤ) * (N : ℤ))) /
        (TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N) :=
  qChuVandermonde_special M N hq0 fun k h ↦ by
    have hlt := norm_pow_lt_one hq (Nat.succ_ne_zero k)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt

end QChuVandermondeSpecial

/-! ### Lemma 10: Special $q$-Gauss summation -/

section QGaussSpecial

/-- Extended reciprocal $q$-Pochhammer symbol $1 / (q; q)_k$ for $k \in \mathbb{Z}$, obeying the
paper's convention $1 / (q; q)_k = 0$ for $k < 0$ (`main.tex:1080`). -/
noncomputable def invQPochInt (q : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then (TauCeti.qPochhammer q q k.toNat)⁻¹ else 0

/-- Unfolding lemma for `invQPochInt`. -/
lemma invQPochInt_def (q : ℂ) (k : ℤ) :
    invQPochInt q k = if 0 ≤ k then (TauCeti.qPochhammer q q k.toNat)⁻¹ else 0 := rfl

/-- Evaluation of `invQPochInt` at nonnegative integer arguments. -/
@[simp] lemma invQPochInt_natCast (q : ℂ) (k : ℕ) :
    invQPochInt q (k : ℤ) = (TauCeti.qPochhammer q q k)⁻¹ := by
  simp [invQPochInt_def]

/-- Vanishing of `invQPochInt` at negative integer arguments. -/
lemma invQPochInt_of_neg (q : ℂ) {k : ℤ} (hk : k < 0) : invQPochInt q k = 0 := by
  simp [invQPochInt_def, not_le.mpr hk]

/-- Summability of the Lemma 10 series for $q \ne 0$, $\lVert q \rVert < 1$,
$\delta \in \mathbb{N}$, and $N \in \mathbb{Z}$. -/
theorem summable_qGauss_special {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (δ : ℕ) (N : ℤ) :
    Summable fun n : ℕ ↦
      q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (N - (δ : ℤ))) *
        (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + N) := by
  have hne_q := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let Cq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hCq_nn : 0 ≤ Cq := by dsimp only [Cq]; positivity
  refine Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (Cq * Cq)) ?_
  rw [Nat.cofinite_eq_atTop]
  let n₀ : ℕ := Int.toNat (1 - (N - (δ : ℤ)))
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  have hinv_n : ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ Cq := norm_inv_qPochhammer_le hq hne_q n
  have hinv_N : ‖invQPochInt q ((n : ℤ) + N)‖ ≤ Cq := by
    rw [invQPochInt_def]
    split_ifs
    · exact norm_inv_qPochhammer_le hq hne_q _
    · simpa only [norm_zero] using hCq_nn
  have hexp_ge : (n : ℤ) ≤ (n : ℤ) ^ 2 + (n : ℤ) * (N - (δ : ℤ)) := by
    have h1 : 1 - (N - (δ : ℤ)) ≤ (n : ℤ) := by dsimp only [n₀] at hn; omega
    nlinarith
  have hqpow : ‖q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (N - (δ : ℤ)))‖ ≤ ‖q‖ ^ n := by
    have hpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
    rw [norm_zpow, ← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ hpos hq.le hexp_ge
  rw [norm_mul, norm_mul]
  calc ‖q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (N - (δ : ℤ)))‖ *
        ‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖invQPochInt q ((n : ℤ) + N)‖
      ≤ ‖q‖ ^ n * Cq * Cq := by gcongr
    _ = Cq * Cq * ‖q‖ ^ n := by ring

private lemma qGauss_special_zero_nat {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    (∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (m : ℤ)) *
        (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + (m : ℤ))) =
      1 / TauCeti.qPochhammerInf q q := by
  have hqm1 : ‖q ^ (m + 1)‖ < 1 := norm_pow_lt_one hq (Nat.succ_ne_zero m)
  have hqm_inf : TauCeti.qPochhammerInf (q ^ (m + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqm1
  have hdurf := congrArg (· / TauCeti.qPochhammer q q m) (QCalculus.tsum_durfee hq hqm_inf)
  rw [← tsum_div_const, div_div, mul_comm (TauCeti.qPochhammerInf (q ^ (m + 1)) q),
    show q ^ (m + 1) = q * q ^ m by rw [pow_succ'],
    ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q m] at hdurf
  rw [← hdurf]
  refine tsum_congr fun n ↦ ?_
  have hsum_cast : ((n : ℤ) + (m : ℤ)) = ((n + m : ℕ) : ℤ) := by push_cast; ring
  rw [hsum_cast, invQPochInt_natCast]
  have hexp : ((n : ℤ) ^ 2 + (n : ℤ) * (m : ℤ)) = ((n * (n - 1) + (m + 1) * n : ℕ) : ℤ) := by
    cases n with
    | zero => simp
    | succ k => push_cast; ring
  rw [hexp, zpow_natCast, pow_add, pow_mul q (m + 1) n, pow_succ' q m,
    show TauCeti.qPochhammer q q (n + m) =
      TauCeti.qPochhammer q q m * TauCeti.qPochhammer (q * q ^ m) q n by
        rw [add_comm n m, TauCeti.qPochhammer_add]]
  have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hqmn : TauCeti.qPochhammer (q * q ^ m) q n ≠ 0 := by
    have h := TauCeti.qPochhammer_add q q m n
    exact right_ne_zero_of_mul (h ▸ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m + n))
  field_simp [hqm, hqn, hqmn]

private lemma qGauss_special_one_nat_succ {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) :
    (∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) *
        (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + ((m + 1 : ℕ) : ℤ))) =
      (1 + q ^ ((m + 1 : ℕ) : ℤ)) / TauCeti.qPochhammerInf q q := by
  have hs1 := summable_qGauss_special hq0 hq 1 ((m + 1 : ℕ) : ℤ)
  have hs0 := (summable_qGauss_special hq0 hq 0 ((m + 1 : ℕ) : ℤ)).mul_left (q ^ (m + 1))
  simp only [Nat.cast_one, Nat.cast_zero] at hs1 hs0
  have hdiff :
      (∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) *
          (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + ((m + 1 : ℕ) : ℤ))) -
        q ^ (m + 1) * (∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (((m + 1 : ℕ) : ℤ) - 0)) *
          (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + ((m + 1 : ℕ) : ℤ))) =
        ∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (m : ℤ)) *
          (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + (m : ℤ)) := by
    rw [← tsum_mul_left, ← hs1.tsum_sub hs0]
    refine tsum_congr fun n ↦ ?_
    have hcast1 : (n : ℤ) + ((m + 1 : ℕ) : ℤ) = ((n + m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hcast0 : (n : ℤ) + (m : ℤ) = ((n + m : ℕ) : ℤ) := by push_cast; ring
    rw [hcast1, hcast0, invQPochInt_natCast, invQPochInt_natCast]
    have hexp1 : ((n : ℤ) ^ 2 + (n : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) =
        (n : ℤ) ^ 2 + (n : ℤ) * (m : ℤ) := by push_cast; ring
    have hexp0 : ((n : ℤ) ^ 2 + (n : ℤ) * (((m + 1 : ℕ) : ℤ) - 0)) =
        ((n : ℤ) ^ 2 + (n : ℤ) * (m : ℤ)) + (n : ℤ) := by push_cast; ring
    rw [hexp1, hexp0, zpow_add₀ hq0 ((n : ℤ) ^ 2 + (n : ℤ) * (m : ℤ)) (n : ℤ),
      zpow_natCast q n, TauCeti.qPochhammer_succ q q (n + m), ← pow_succ' q (n + m)]
    have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    have hqnm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + m)
    have h1q : 1 - q ^ (n + m + 1) ≠ 0 := by
      intro h; have hlt := norm_pow_lt_one hq (Nat.succ_ne_zero (n + m))
      rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpow : q ^ (m + 1) * q ^ n = q ^ (n + m + 1) := by rw [← pow_add]; congr 1; omega
    field_simp [hqn, hqnm, h1q]
    linear_combination -q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (m : ℤ)) * hpow
  have h0m := qGauss_special_zero_nat hq m
  have h0m1 := qGauss_special_zero_nat hq (m + 1)
  simp only [sub_zero] at hdiff
  rw [h0m, h0m1] at hdiff
  rw [zpow_natCast]
  linear_combination hdiff

private lemma qGauss_special_one_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (0 - 1)) *
        (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + 0)) =
      (1 + q ^ (0 : ℤ)) / TauCeti.qPochhammerInf q q := by
  have hs1 := summable_qGauss_special hq0 hq 1 0
  have hs0 := summable_qGauss_special hq0 hq 0 0
  simp only [Nat.cast_one, Nat.cast_zero] at hs1 hs0
  have hdiff :
      (∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (0 - 1)) *
          (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + 0)) -
        (∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (0 - 0)) *
          (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + 0)) =
        ∑' k : ℕ, q ^ ((k : ℤ) ^ 2 + (k : ℤ) * (1 : ℕ)) *
          (TauCeti.qPochhammer q q k)⁻¹ * invQPochInt q ((k : ℤ) + (1 : ℕ)) := by
    have hsub := hs1.sub hs0
    rw [← hs1.tsum_sub hs0, hsub.tsum_eq_zero_add (G := ℂ)]
    simp only [Nat.cast_zero, sq, zero_mul, mul_zero, zero_add, zpow_zero, TauCeti.qPochhammer_zero,
      inv_one, mul_one, sub_self, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hcast : ((k + 1 : ℕ) : ℤ) + 0 = ((k + 1 : ℕ) : ℤ) := add_zero _
    have hcast1 : (k : ℤ) + (1 : ℕ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, hcast1, invQPochInt_natCast]
    have hexp1 : ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) * (0 - 1) =
        (k : ℤ) * (k : ℤ) + (k : ℤ) * (1 : ℕ) := by push_cast; ring
    have hexp0 : ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) + 0 =
        ((k : ℤ) * (k : ℤ) + (k : ℤ) * (1 : ℕ)) + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp1, hexp0, zpow_add₀ hq0 ((k : ℤ) * (k : ℤ) + (k : ℤ) * (1 : ℕ)) ((k + 1 : ℕ) : ℤ),
      zpow_natCast, TauCeti.qPochhammer_succ q q k, ← pow_succ' q k]
    have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    have h1q : 1 - q ^ (k + 1) ≠ 0 := by
      intro h; have hlt := norm_pow_lt_one hq (Nat.succ_ne_zero k)
      rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
    field_simp [hqk, h1q]
  have h00 := qGauss_special_zero_nat hq 0
  have h01 := qGauss_special_zero_nat hq 1
  simp only [Nat.cast_zero, sub_zero] at hdiff h00
  rw [h00, h01] at hdiff
  rw [zpow_zero]
  linear_combination hdiff

/-- Lemma 10 (`\eqref{eq:q-Gauss-spe}`): special $q$-Gauss summation for $\delta \in \{0, 1\}$ and
any $N \in \mathbb{Z}$, with $q \ne 0$ and $\lVert q \rVert < 1$:
$\sum_{n \ge 0} \frac{q^{n^2 + n(N - \delta)}}{(q; q)_n (q; q)_{n + N}} =
\frac{1 + \delta q^N}{(q; q)_\infty}$. -/
theorem qGauss_special {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) (N : ℤ) :
    (∑' n : ℕ, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (N - (δ : ℤ))) *
        (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + N)) =
      (1 + (δ : ℂ) * q ^ N) / TauCeti.qPochhammerInf q q := by
  rcases hδ with rfl | rfl
  · simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero]
    rcases Int.eq_nat_or_neg N with ⟨m, rfl | rfl⟩
    · exact qGauss_special_zero_nat hq m
    · have hs := summable_qGauss_special hq0 hq 0 (-(m : ℤ))
      simp only [Nat.cast_zero, sub_zero] at hs
      rw [← hs.sum_add_tsum_nat_add m]
      have hfin : (∑ n ∈ Finset.range m, q ^ ((n : ℤ) ^ 2 + (n : ℤ) * -(m : ℤ)) *
          (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + -(m : ℤ))) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [invQPochInt_of_neg q (by have := Finset.mem_range.mp hn; omega), mul_zero]
      rw [hfin, zero_add, ← qGauss_special_zero_nat hq m]
      refine tsum_congr fun k ↦ ?_
      have hcast1 : ((k + m : ℕ) : ℤ) + -(m : ℤ) = (k : ℤ) := by push_cast; ring
      have hcast2 : (k : ℤ) + (m : ℤ) = ((k + m : ℕ) : ℤ) := by push_cast; ring
      have hexp : ((k + m : ℕ) : ℤ) ^ 2 + ((k + m : ℕ) : ℤ) * -(m : ℤ) =
          (k : ℤ) ^ 2 + (k : ℤ) * (m : ℤ) := by push_cast; ring
      rw [hcast1, hcast2, hexp, invQPochInt_natCast, invQPochInt_natCast]; ring
  · simp only [Nat.cast_one, one_mul]
    rcases Int.eq_nat_or_neg N with ⟨m, rfl | rfl⟩
    · cases m with
      | zero => simpa using qGauss_special_one_zero hq0 hq
      | succ m => exact qGauss_special_one_nat_succ hq0 hq m
    · cases m with
      | zero => simpa using qGauss_special_one_zero hq0 hq
      | succ m =>
        have hs := summable_qGauss_special hq0 hq 1 (-((m + 1 : ℕ) : ℤ))
        simp only [Nat.cast_one] at hs
        rw [← hs.sum_add_tsum_nat_add (m + 1)]
        have hfin : (∑ n ∈ Finset.range (m + 1),
            q ^ ((n : ℤ) ^ 2 + (n : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1)) *
            (TauCeti.qPochhammer q q n)⁻¹ * invQPochInt q ((n : ℤ) + -((m + 1 : ℕ) : ℤ))) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            rw [invQPochInt_of_neg q (by have := Finset.mem_range.mp hn; omega), mul_zero]
        rw [hfin, zero_add]
        have hshift :
            (∑' k : ℕ, q ^ (((k + (m + 1) : ℕ) : ℤ) ^ 2 +
                ((k + (m + 1) : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1)) *
              (TauCeti.qPochhammer q q (k + (m + 1)))⁻¹ *
              invQPochInt q (((k + (m + 1) : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ))) =
            q ^ (-((m + 1 : ℕ) : ℤ)) *
              ∑' k : ℕ, q ^ ((k : ℤ) ^ 2 + (k : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) *
                (TauCeti.qPochhammer q q k)⁻¹ * invQPochInt q ((k : ℤ) + ((m + 1 : ℕ) : ℤ)) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          have hcast1 : ((k + (m + 1) : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) = (k : ℤ) := by
            push_cast; ring
          have hcast2 : (k : ℤ) + ((m + 1 : ℕ) : ℤ) = ((k + (m + 1) : ℕ) : ℤ) := by
            push_cast; ring
          have hexp : ((k + (m + 1) : ℕ) : ℤ) ^ 2 +
              ((k + (m + 1) : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1) =
              -((m + 1 : ℕ) : ℤ) + ((k : ℤ) ^ 2 + (k : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) := by
            push_cast; ring
          rw [hcast1, hcast2, hexp, zpow_add₀ hq0, invQPochInt_natCast, invQPochInt_natCast]
          ring
        rw [hshift, qGauss_special_one_nat_succ hq0 hq m]
        have hmul : q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ ((m + 1 : ℕ) : ℤ) = 1 := by
          rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
        rw [mul_div_assoc', mul_add, mul_one, hmul, add_comm]

end QGaussSpecial

/-! ### Lemma 11: Double bilateral theta-sum representation -/

section DoubleSumRep

private def doubleSumEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (u, w) => (2 * u, u - w)
    | Sum.inr (u, w) => (2 * u + 1, u - w)
  invFun p :=
    if p.1 % 2 = 0 then Sum.inl (p.1 / 2, p.1 / 2 - p.2)
    else Sum.inr (p.1 / 2, p.1 / 2 - p.2)
  left_inv := by
    rintro (⟨u, w⟩ | ⟨u, w⟩)
    · dsimp only; split_ifs with h
      · exact congrArg Sum.inl (Prod.ext (by omega) (by omega))
      · omega
    · dsimp only; split_ifs with h
      · omega
      · exact congrArg Sum.inr (Prod.ext (by omega) (by omega))
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only; split_ifs with h <;> dsimp only <;> exact Prod.ext (by omega) (by omega)

private lemma summable_norm_jtp_pos {Q Z : ℂ} (hQ : ‖Q‖ < 1) (hZ : Z ≠ 0) :
    Summable fun k : ℤ ↦ ‖Q ^ (k * (k - 1) / 2) * Z ^ k‖ := by
  refine (QCalculus.summable_norm_jacobi_triple_product hQ hZ).congr fun k ↦ ?_
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private lemma doubleSum_even_term {s z₁ z₂ : ℂ} (hs0 : s ≠ 0) (_hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (u w : ℤ) :
    z₁ ^ (2 * u) * z₂ ^ (u - w) * s ^ ((2 * u) ^ 2 + (u - w) ^ 2 - (2 * u) * (u - w)) =
      ((s ^ 6) ^ (u * (u - 1) / 2) * (z₁ ^ 2 * z₂ * s ^ 3) ^ u) *
        ((s ^ 2) ^ (w * (w - 1) / 2) * (z₂⁻¹ * s) ^ w) := by
  have h1 : (s ^ 6) ^ (u * (u - 1) / 2) * (z₁ ^ 2 * z₂ * s ^ 3) ^ u =
      z₁ ^ (2 * u) * z₂ ^ u * s ^ (3 * u ^ 2) := by
    rw [mul_zpow, mul_zpow, ← zpow_natCast z₁ 2, ← zpow_mul, ← zpow_natCast s 6,
      ← zpow_natCast s 3, ← zpow_mul, ← zpow_mul,
      show s ^ ((6 : ℕ) * (u * (u - 1) / 2)) * (z₁ ^ ((2 : ℕ) * u) * z₂ ^ u * s ^ ((3 : ℕ) * u)) =
        z₁ ^ ((2 : ℕ) * u) * z₂ ^ u *
          (s ^ ((6 : ℕ) * (u * (u - 1) / 2)) * s ^ ((3 : ℕ) * u)) by ring,
      ← zpow_add₀ hs0]
    congr 2
    have hu := two_mul_int_mul_pred_div_two u
    push_cast; linarith
  have h2 : (s ^ 2) ^ (w * (w - 1) / 2) * (z₂⁻¹ * s) ^ w = z₂ ^ (-w) * s ^ (w ^ 2) := by
    rw [mul_zpow, inv_zpow, ← zpow_neg, ← zpow_natCast s 2, ← zpow_mul,
      show s ^ ((2 : ℕ) * (w * (w - 1) / 2)) * (z₂ ^ (-w) * s ^ w) =
        z₂ ^ (-w) * (s ^ ((2 : ℕ) * (w * (w - 1) / 2)) * s ^ w) by ring,
      ← zpow_add₀ hs0]
    congr 2
    have hw := two_mul_int_mul_pred_div_two w
    push_cast; linarith
  have hexp : (2 * u) ^ 2 + (u - w) ^ 2 - (2 * u) * (u - w) = 3 * u ^ 2 + w ^ 2 := by ring
  rw [h1, h2, zpow_sub₀ hz₂, zpow_neg, hexp, zpow_add₀ hs0, div_eq_mul_inv]; ring

private lemma doubleSum_odd_term {s z₁ z₂ : ℂ} (hs0 : s ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (u w : ℤ) :
    z₁ ^ (2 * u + 1) * z₂ ^ (u - w) *
        s ^ ((2 * u + 1) ^ 2 + (u - w) ^ 2 - (2 * u + 1) * (u - w)) =
      (z₁ * s) * (((s ^ 6) ^ (u * (u - 1) / 2) * (z₁ ^ 2 * z₂ * s ^ 6) ^ u) *
        ((s ^ 2) ^ (w * (w - 1) / 2) * (z₂⁻¹ * s ^ 2) ^ w)) := by
  have h1 : (s ^ 6) ^ (u * (u - 1) / 2) * (z₁ ^ 2 * z₂ * s ^ 6) ^ u =
      z₁ ^ (2 * u) * z₂ ^ u * s ^ (3 * u ^ 2 + 3 * u) := by
    rw [mul_zpow, mul_zpow, ← zpow_natCast z₁ 2, ← zpow_mul, ← zpow_natCast s 6,
      ← zpow_mul, ← zpow_mul,
      show s ^ ((6 : ℕ) * (u * (u - 1) / 2)) * (z₁ ^ ((2 : ℕ) * u) * z₂ ^ u * s ^ ((6 : ℕ) * u)) =
        z₁ ^ ((2 : ℕ) * u) * z₂ ^ u *
          (s ^ ((6 : ℕ) * (u * (u - 1) / 2)) * s ^ ((6 : ℕ) * u)) by ring,
      ← zpow_add₀ hs0]
    congr 2
    have hu := two_mul_int_mul_pred_div_two u
    push_cast; linarith
  have h2 : (s ^ 2) ^ (w * (w - 1) / 2) * (z₂⁻¹ * s ^ 2) ^ w = z₂ ^ (-w) * s ^ (w ^ 2 + w) := by
    rw [mul_zpow, inv_zpow, ← zpow_neg, ← zpow_natCast s 2, ← zpow_mul, ← zpow_mul,
      show s ^ ((2 : ℕ) * (w * (w - 1) / 2)) * (z₂ ^ (-w) * s ^ ((2 : ℕ) * w)) =
        z₂ ^ (-w) * (s ^ ((2 : ℕ) * (w * (w - 1) / 2)) * s ^ ((2 : ℕ) * w)) by ring,
      ← zpow_add₀ hs0]
    congr 2
    have hw := two_mul_int_mul_pred_div_two w
    push_cast; linarith
  rw [h1, h2, zpow_add₀ hz₁, zpow_one, zpow_sub₀ hz₂, zpow_neg]
  have hexp : (2 * u + 1) ^ 2 + (u - w) ^ 2 - (2 * u + 1) * (u - w) =
      1 + ((3 * u ^ 2 + 3 * u) + (w ^ 2 + w)) := by ring
  rw [hexp, zpow_add₀ hs0, zpow_one, zpow_add₀ hs0, div_eq_mul_inv]; ring

/-- Absolute summability of the double bilateral theta series in Lemma 11 for $s \ne 0$,
$\lVert s \rVert < 1$, and $z_1, z_2 \ne 0$. -/
theorem summable_double_sum_rep {s z₁ z₂ : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    Summable fun p : ℤ × ℤ ↦ z₁ ^ p.1 * z₂ ^ p.2 * s ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) := by
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one hs two_ne_zero
  have hs6 : ‖s ^ 6‖ < 1 := norm_pow_lt_one hs (by norm_num)
  rw [← doubleSumEquiv.summable_iff]
  refine Summable.sum _ ?_ ?_
  · have hA := summable_norm_jtp_pos hs6
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz₁) hz₂) (pow_ne_zero 3 hs0))
    have hB := summable_norm_jtp_pos hs2 (mul_ne_zero (inv_ne_zero hz₂) hs0)
    exact (summable_mul_of_summable_norm hA hB).congr fun p ↦
      (doubleSum_even_term hs0 hz₁ hz₂ p.1 p.2).symm
  · have hA := summable_norm_jtp_pos hs6
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz₁) hz₂) (pow_ne_zero 6 hs0))
    have hB := summable_norm_jtp_pos hs2 (mul_ne_zero (inv_ne_zero hz₂) (pow_ne_zero 2 hs0))
    exact ((summable_mul_of_summable_norm hA hB).mul_left (z₁ * s)).congr fun p ↦
      (doubleSum_odd_term hs0 hz₁ hz₂ p.1 p.2).symm

/-- Lemma 11 (`\ref{le:double-sum-rep}`, `\eqref{eq:double-sum-rep}`): double bilateral theta-sum
representation in terms of $s = q^{1/2}$ with $s \ne 0$, $\lVert s \rVert < 1$, and
$z_1, z_2 \ne 0$. -/
theorem double_sum_rep {s z₁ z₂ : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (∑' p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 * s ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) =
      (TauCeti.qPochhammerInf (-z₁ ^ 2 * z₂ * s ^ 3) (s ^ 6) *
          TauCeti.qPochhammerInf (-z₁⁻¹ ^ 2 * z₂⁻¹ * s ^ 3) (s ^ 6) *
          TauCeti.qPochhammerInf (s ^ 6) (s ^ 6)) *
        (TauCeti.qPochhammerInf (-z₂ * s) (s ^ 2) *
          TauCeti.qPochhammerInf (-z₂⁻¹ * s) (s ^ 2) *
          TauCeti.qPochhammerInf (s ^ 2) (s ^ 2)) +
      z₁ * s *
        (TauCeti.qPochhammerInf (-z₁ ^ 2 * z₂ * s ^ 6) (s ^ 6) *
          TauCeti.qPochhammerInf (-z₁⁻¹ ^ 2 * z₂⁻¹) (s ^ 6) *
          TauCeti.qPochhammerInf (s ^ 6) (s ^ 6)) *
        (TauCeti.qPochhammerInf (-z₂) (s ^ 2) *
          TauCeti.qPochhammerInf (-z₂⁻¹ * s ^ 2) (s ^ 2) *
          TauCeti.qPochhammerInf (s ^ 2) (s ^ 2)) := by
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one hs two_ne_zero
  have hs6 : ‖s ^ 6‖ < 1 := norm_pow_lt_one hs (by norm_num)
  have hZ1 : z₁ ^ 2 * z₂ * s ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz₁) hz₂) (pow_ne_zero 3 hs0)
  have hZ2 : z₂⁻¹ * s ≠ 0 := mul_ne_zero (inv_ne_zero hz₂) hs0
  have hZ3 : z₁ ^ 2 * z₂ * s ^ 6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz₁) hz₂) (pow_ne_zero 6 hs0)
  have hZ4 : z₂⁻¹ * s ^ 2 ≠ 0 := mul_ne_zero (inv_ne_zero hz₂) (pow_ne_zero 2 hs0)
  have hA1 := summable_norm_jtp_pos hs6 hZ1
  have hB1 := summable_norm_jtp_pos hs2 hZ2
  have hA2 := summable_norm_jtp_pos hs6 hZ3
  have hB2 := summable_norm_jtp_pos hs2 hZ4
  have hsum_even : Summable fun p : ℤ × ℤ ↦
      z₁ ^ (2 * p.1) * z₂ ^ (p.1 - p.2) *
        s ^ ((2 * p.1) ^ 2 + (p.1 - p.2) ^ 2 - (2 * p.1) * (p.1 - p.2)) :=
    (summable_mul_of_summable_norm hA1 hB1).congr fun p ↦
      (doubleSum_even_term hs0 hz₁ hz₂ p.1 p.2).symm
  have hsum_odd : Summable fun p : ℤ × ℤ ↦
      z₁ ^ (2 * p.1 + 1) * z₂ ^ (p.1 - p.2) *
        s ^ ((2 * p.1 + 1) ^ 2 + (p.1 - p.2) ^ 2 - (2 * p.1 + 1) * (p.1 - p.2)) :=
    ((summable_mul_of_summable_norm hA2 hB2).mul_left (z₁ * s)).congr fun p ↦
      (doubleSum_odd_term hs0 hz₁ hz₂ p.1 p.2).symm
  rw [← doubleSumEquiv.tsum_eq,
    (HasSum.sum (f := fun c : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦
      z₁ ^ (doubleSumEquiv c).1 * z₂ ^ (doubleSumEquiv c).2 *
        s ^ ((doubleSumEquiv c).1 ^ 2 + (doubleSumEquiv c).2 ^ 2 -
          (doubleSumEquiv c).1 * (doubleSumEquiv c).2))
      hsum_even.hasSum hsum_odd.hasSum).tsum_eq]
  have heven_eq :
      (∑' p : ℤ × ℤ, z₁ ^ (2 * p.1) * z₂ ^ (p.1 - p.2) *
          s ^ ((2 * p.1) ^ 2 + (p.1 - p.2) ^ 2 - 2 * p.1 * (p.1 - p.2))) =
        (TauCeti.qPochhammerInf (-z₁ ^ 2 * z₂ * s ^ 3) (s ^ 6) *
            TauCeti.qPochhammerInf (-z₁⁻¹ ^ 2 * z₂⁻¹ * s ^ 3) (s ^ 6) *
            TauCeti.qPochhammerInf (s ^ 6) (s ^ 6)) *
          (TauCeti.qPochhammerInf (-z₂ * s) (s ^ 2) *
            TauCeti.qPochhammerInf (-z₂⁻¹ * s) (s ^ 2) *
            TauCeti.qPochhammerInf (s ^ 2) (s ^ 2)) := by
    have hcongr :
        (∑' p : ℤ × ℤ, z₁ ^ (2 * p.1) * z₂ ^ (p.1 - p.2) *
            s ^ ((2 * p.1) ^ 2 + (p.1 - p.2) ^ 2 - 2 * p.1 * (p.1 - p.2))) =
          ∑' p : ℤ × ℤ,
            ((s ^ 6) ^ (p.1 * (p.1 - 1) / 2) * (z₁ ^ 2 * z₂ * s ^ 3) ^ p.1) *
              ((s ^ 2) ^ (p.2 * (p.2 - 1) / 2) * (z₂⁻¹ * s) ^ p.2) :=
      tsum_congr fun p ↦ doubleSum_even_term hs0 hz₁ hz₂ p.1 p.2
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm hA1 hB1,
      QCalculus.tsum_jacobi_triple_product_pos hs6 hZ1,
      QCalculus.tsum_jacobi_triple_product_pos hs2 hZ2]
    rw [show -(z₁ ^ 2 * z₂ * s ^ 3) = -z₁ ^ 2 * z₂ * s ^ 3 by ring,
      show -(s ^ 6) / (z₁ ^ 2 * z₂ * s ^ 3) = -z₁⁻¹ ^ 2 * z₂⁻¹ * s ^ 3 by
        field_simp [hs0, hz₁, hz₂],
      show -(z₂⁻¹ * s) = -z₂⁻¹ * s by ring,
      show -(s ^ 2) / (z₂⁻¹ * s) = -z₂ * s by field_simp [hs0, hz₂]]
    ring
  have hodd_eq :
      (∑' p : ℤ × ℤ, z₁ ^ (2 * p.1 + 1) * z₂ ^ (p.1 - p.2) *
          s ^ ((2 * p.1 + 1) ^ 2 + (p.1 - p.2) ^ 2 - (2 * p.1 + 1) * (p.1 - p.2))) =
        z₁ * s *
          (TauCeti.qPochhammerInf (-z₁ ^ 2 * z₂ * s ^ 6) (s ^ 6) *
            TauCeti.qPochhammerInf (-z₁⁻¹ ^ 2 * z₂⁻¹) (s ^ 6) *
            TauCeti.qPochhammerInf (s ^ 6) (s ^ 6)) *
          (TauCeti.qPochhammerInf (-z₂) (s ^ 2) *
            TauCeti.qPochhammerInf (-z₂⁻¹ * s ^ 2) (s ^ 2) *
            TauCeti.qPochhammerInf (s ^ 2) (s ^ 2)) := by
    have hcongr :
        (∑' p : ℤ × ℤ, z₁ ^ (2 * p.1 + 1) * z₂ ^ (p.1 - p.2) *
            s ^ ((2 * p.1 + 1) ^ 2 + (p.1 - p.2) ^ 2 - (2 * p.1 + 1) * (p.1 - p.2))) =
          ∑' p : ℤ × ℤ, (z₁ * s) *
            (((s ^ 6) ^ (p.1 * (p.1 - 1) / 2) * (z₁ ^ 2 * z₂ * s ^ 6) ^ p.1) *
              ((s ^ 2) ^ (p.2 * (p.2 - 1) / 2) * (z₂⁻¹ * s ^ 2) ^ p.2)) :=
      tsum_congr fun p ↦ doubleSum_odd_term hs0 hz₁ hz₂ p.1 p.2
    rw [hcongr, tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hA2 hB2,
      QCalculus.tsum_jacobi_triple_product_pos hs6 hZ3,
      QCalculus.tsum_jacobi_triple_product_pos hs2 hZ4]
    rw [show -(z₁ ^ 2 * z₂ * s ^ 6) = -z₁ ^ 2 * z₂ * s ^ 6 by ring,
      show -(s ^ 6) / (z₁ ^ 2 * z₂ * s ^ 6) = -z₁⁻¹ ^ 2 * z₂⁻¹ by
        field_simp [hs0, hz₁, hz₂],
      show -(z₂⁻¹ * s ^ 2) = -z₂⁻¹ * s ^ 2 by ring,
      show -(s ^ 2) / (z₂⁻¹ * s ^ 2) = -z₂ by field_simp [hs0, hz₂]]
    ring
  rw [heven_eq, hodd_eq]

/-- Lemma 11 (`\eqref{eq:double-sum-rep}`) expressed directly on fractional nomes `qPow` on the
upper half-plane $\mathrm{Im}\,\tau > 0$. -/
theorem double_sum_rep_qPow {τ z₁ z₂ : ℂ} (hτ : 0 < τ.im) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (∑' p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 *
        qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 2) τ) =
      (TauCeti.qPochhammerInf (-z₁ ^ 2 * z₂ * qPow (3 / 2) τ) (qPow 3 τ) *
          TauCeti.qPochhammerInf (-z₁⁻¹ ^ 2 * z₂⁻¹ * qPow (3 / 2) τ) (qPow 3 τ) *
          TauCeti.qPochhammerInf (qPow 3 τ) (qPow 3 τ)) *
        (TauCeti.qPochhammerInf (-z₂ * qPow (1 / 2) τ) (qPow 1 τ) *
          TauCeti.qPochhammerInf (-z₂⁻¹ * qPow (1 / 2) τ) (qPow 1 τ) *
          TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ)) +
      z₁ * qPow (1 / 2) τ *
        (TauCeti.qPochhammerInf (-z₁ ^ 2 * z₂ * qPow 3 τ) (qPow 3 τ) *
          TauCeti.qPochhammerInf (-z₁⁻¹ ^ 2 * z₂⁻¹) (qPow 3 τ) *
          TauCeti.qPochhammerInf (qPow 3 τ) (qPow 3 τ)) *
        (TauCeti.qPochhammerInf (-z₂) (qPow 1 τ) *
          TauCeti.qPochhammerInf (-z₂⁻¹ * qPow 1 τ) (qPow 1 τ) *
          TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ)) := by
  have h := double_sum_rep (s := qPow (1 / 2) τ) (qPow_ne_zero (1 / 2) τ)
    (norm_qPow_lt_one (by norm_num) hτ) hz₁ hz₂
  have hs2 : qPow (1 / 2) τ ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hs3 : qPow (1 / 2) τ ^ 3 = qPow (3 / 2) τ := by rw [qPow_pow]; norm_num
  have hs6 : qPow (1 / 2) τ ^ 6 = qPow 3 τ := by rw [qPow_pow]; norm_num
  rw [hs2, hs3, hs6] at h
  rw [← h]
  refine tsum_congr fun p ↦ ?_
  rw [qPow_zpow]
  congr 2; push_cast; ring

end DoubleSumRep

end Papers.arxiv_2403_03464
