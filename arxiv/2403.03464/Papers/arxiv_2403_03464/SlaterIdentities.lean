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

public import Papers.arxiv_2403_03464.QSeriesPrereqs

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Appendix A Slater $q$-Series Identities (Lemma 7)

This module formalizes Appendix A, Lemma 7 (`\eqref{eq:S15}`, `\eqref{eq:S19}`,
`\eqref{eq:S44}`, `\eqref{eq:S46}`) of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), proving all four
Rogers--Slater $q$-series identities and their summability over $\mathbb{C}$ for
$\lVert q \rVert < 1$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.summable_slater_15`, `Papers.arxiv_2403_03464.slater_15`:
  summability and product identity `\eqref{eq:S15}` (Slater (15)).
* `Papers.arxiv_2403_03464.summable_slater_19`, `Papers.arxiv_2403_03464.slater_19`:
  summability and product identity `\eqref{eq:S19}` (Slater (19)).
* `Papers.arxiv_2403_03464.summable_slater_44`, `Papers.arxiv_2403_03464.slater_44`:
  summability and product identity `\eqref{eq:S44}` (Slater (44)).
* `Papers.arxiv_2403_03464.summable_slater_46`, `Papers.arxiv_2403_03464.slater_46`:
  summability and product identity `\eqref{eq:S46}` (Rogers / Slater (46)).

## Proof outline

* `slater_19` and `slater_15`: constructed from `QCalculus.isBaileyPair_delta` (and a
  parameter-shifted delta pair) at base $q^{-1}$ via base change `IsBaileyPair.baseChangeB1`,
  Bailey-pair duality $(a^{-1}, Q^{-1}) \mapsto (a, Q)$, `QCalculus.tsum_weak_bailey_lemma`, and
  `jacobi_triple_product`.
* `slater_44` and `slater_46`: proved via bilateral $q$-binomial sums and $q$-Pascal recurrences
  yielding Bailey pairs at $(q, q)$, followed by `QCalculus.tsum_weak_bailey_lemma` and
  `jacobi_triple_product`.

## Source correspondence

* Appendix A, Lemma 7 (`\eqref{eq:S15}`): `summable_slater_15`, `slater_15`.
* Appendix A, Lemma 7 (`\eqref{eq:S19}`): `summable_slater_19`, `slater_19`.
* Appendix A, Lemma 7 (`\eqref{eq:S44}`): `summable_slater_44`, `slater_44`.
* Appendix A, Lemma 7 (`\eqref{eq:S46}`): `summable_slater_46`, `slater_46`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

/-! ### Private arithmetic, $q$-Pochhammer, and series helpers -/

section Helpers

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma neg_one_zpow_neg {F : Type*} [Field F] (k : ℤ) :
    (-1 : F) ^ (-k) = (-1 : F) ^ k := by
  rw [← inv_zpow', inv_neg, inv_one]

private lemma neg_one_zpow_add_one {F : Type*} [Field F] (k : ℤ) :
    (-1 : F) ^ (k + 1) = -((-1 : F) ^ k) := by
  rw [zpow_add_one₀ (by norm_num : (-1 : F) ≠ 0)]; ring

private lemma neg_one_zpow_neg_sub_one {F : Type*} [Field F] (k : ℤ) :
    (-1 : F) ^ (-k - 1) = -((-1 : F) ^ k) := by
  rw [show -k - 1 = -(k + 1) by ring, neg_one_zpow_neg, neg_one_zpow_add_one]

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma two_mul_tri_succ (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

private lemma tri_pred_add (n : ℕ) : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
  have h1 := two_mul_tri_pred n
  have h2 := two_mul_tri_succ n
  cases n with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel] at h1 ⊢; nlinarith

private lemma two_mul_int_tri_pred (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

private lemma qPochhammer_inv_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 1 ≤ a) (m : ℕ) :
    TauCeti.qPochhammer ((q ^ a)⁻¹) ((q ^ b)⁻¹) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hpow : q ^ (a + b * k) = 1 := by
    have h1 : (q ^ a * (q ^ b) ^ k)⁻¹ = 1 := by simpa only [mul_inv, inv_pow] using hk
    simpa only [← pow_mul, ← pow_add] using inv_eq_one.mp h1
  have hlt : ‖q ^ (a + b * k)‖ < 1 := norm_pow_lt_one hq (by omega)
  rw [hpow, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammer_inv_base {F : Type*} [Field F] {a q : F} (ha : a ≠ 0) (hq : q ≠ 0)
    (m : ℕ) :
    TauCeti.qPochhammer a⁻¹ q⁻¹ m =
      (-1 : F) ^ m * a ^ (-(m : ℤ)) * q ^ (-((m * (m - 1) / 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer a q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih]
    have hfac : 1 - a⁻¹ * (q⁻¹) ^ m = (-1 : F) * a ^ (-(1 : ℤ)) * q ^ (-(m : ℤ)) *
        (1 - a * q ^ m) := by
      rw [zpow_neg, zpow_one, zpow_neg, zpow_natCast, inv_pow]
      field_simp [ha, pow_ne_zero m hq]; ring
    have ha_pow : a ^ (-(m : ℤ)) * a ^ (-(1 : ℤ)) = a ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ ha]; congr 1; push_cast; ring
    have hq_pow : q ^ (-((m * (m - 1) / 2 : ℕ) : ℤ)) * q ^ (-(m : ℤ)) =
        q ^ (-(((m + 1) * m / 2 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq, mul_comm (m + 1) m, ← tri_pred_add m]; congr 1; push_cast; ring
    rw [hfac, Nat.add_sub_cancel]
    calc
      (-1 : F) ^ m * a ^ (-(m : ℤ)) * q ^ (-((m * (m - 1) / 2 : ℕ) : ℤ)) *
          TauCeti.qPochhammer a q m *
          ((-1 : F) * a ^ (-(1 : ℤ)) * q ^ (-(m : ℤ)) * (1 - a * q ^ m))
        = ((-1 : F) ^ m * (-1 : F)) * (a ^ (-(m : ℤ)) * a ^ (-(1 : ℤ))) *
            (q ^ (-((m * (m - 1) / 2 : ℕ) : ℤ)) * q ^ (-(m : ℤ))) *
            (TauCeti.qPochhammer a q m * (1 - a * q ^ m)) := by ring
      _ = _ := by rw [← pow_succ, ha_pow, hq_pow]

private lemma qPochhammer_sq_eq_mul_neg {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    TauCeti.qPochhammer (a ^ 2) (q ^ 2) n =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammer (-a) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih,
      show 1 - a ^ 2 * (q ^ 2) ^ n = (1 - a * q ^ n) * (1 - -a * q ^ n) by
        rw [← pow_mul, mul_comm 2 n, pow_mul]; ring]
    ring

private lemma qPochhammer_two_mul {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    TauCeti.qPochhammer a q (2 * n) =
      TauCeti.qPochhammer a (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, ih, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      pow_succ, pow_mul]
    ring

private lemma qPochhammer_neg_mul_sq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    TauCeti.qPochhammer (-q) q (2 * n) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n =
      TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n := by
  rw [qPochhammer_two_mul (-q) q n, show -q * q = -(q ^ 2) by ring,
    show q ^ 4 = (q ^ 2) ^ 2 by ring, qPochhammer_sq_eq_mul_neg (q ^ 2) (q ^ 2) n]
  ring

private lemma qPochhammer_odd_split {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    TauCeti.qPochhammer q q (2 * n + 1) =
      TauCeti.qPochhammer q (q ^ 2) (n + 1) *
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (-q) q n) := by
  rw [TauCeti.qPochhammer_succ, qPochhammer_two_mul q q n, ← sq,
    qPochhammer_sq_eq_mul_neg q q n, TauCeti.qPochhammer_succ, pow_mul]
  ring

private lemma qBinom_mul_qPochhammer {R : Type*} [CommRing R] (q : R) {n k : ℕ} (h : k ≤ n) :
    QAnalogue.qBinom q n k * (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) =
      TauCeti.qPochhammer q q n := by
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have hp : (1 - q) ^ k * (1 - q) ^ (n - k) = (1 - q) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le h]
  calc
    QAnalogue.qBinom q n k *
        ((1 - q) ^ k * QAnalogue.qFactorial q k *
          ((1 - q) ^ (n - k) * QAnalogue.qFactorial q (n - k)))
      = ((1 - q) ^ k * (1 - q) ^ (n - k)) *
          (QAnalogue.qBinom q n k *
            (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (n - k))) := by ring
    _ = (1 - q) ^ n * QAnalogue.qFactorial q n := by
        rw [hp, QAnalogue.qBinom_mul_qFactorial q h]

private lemma tsum_nat_of_int_symm {g : ℤ → ℂ} (hg : Summable g) {f : ℕ → ℂ}
    (hf0 : f 0 = g 0) (hfs : ∀ k : ℕ, f (k + 1) = g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) :
    (∑' r : ℕ, f r) = ∑' n : ℤ, g n := by
  have hg_pos : Summable fun k : ℕ ↦ g (k : ℤ) := hg.comp_injective Int.ofNat_injective
  have hg_pos_succ : Summable fun k : ℕ ↦ g ((k : ℤ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ ↦ g k) 1).mpr hg_pos
  have hg_neg : Summable fun k : ℕ ↦ g (-((k : ℤ) + 1)) :=
    hg.comp_injective fun a b h ↦ by omega
  have hf : Summable f :=
    (summable_nat_add_iff 1).mp ((hg_pos_succ.add hg_neg).congr fun k ↦ (hfs k).symm)
  rw [hf.tsum_eq_zero_add, hf0, tsum_congr hfs, hg_pos_succ.tsum_add hg_neg, ← add_assoc]
  have hpos_eq : g 0 + ∑' k : ℕ, g ((k : ℤ) + 1) = ∑' k : ℕ, g (k : ℤ) := by
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using hg_pos.tsum_eq_zero_add.symm
  rw [hpos_eq]
  exact (tsum_of_nat_of_neg_add_one hg_pos hg_neg).symm

end Helpers

/-! ### Part 1: Bailey-pair duality, shift, and Slater (19) and (15) -/

section Slater15And19

private lemma isBaileyPair_dual {F : Type*} [Field F] {a q : F} (ha : a ≠ 0) (hq : q ≠ 0)
    {α β : ℕ → F} (h : QCalculus.IsBaileyPair a⁻¹ q⁻¹ α β) :
    QCalculus.IsBaileyPair a q (fun r ↦ a ^ r * q ^ (r ^ 2) * α r)
      (fun n ↦ a ^ (-(n : ℤ)) * q ^ (-((n ^ 2 + n : ℕ) : ℤ)) * β n) := by
  rw [QCalculus.isBaileyPair_iff] at h ⊢
  intro n
  rw [h n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have h1 := qPochhammer_inv_base (mul_ne_zero ha hq) hq (n + r)
  rw [mul_inv, mul_zpow] at h1
  have h2 := qPochhammer_inv_base hq hq (n - r)
  have hsign : (-1 : F) ^ (n + r) * (-1 : F) ^ (n - r) = 1 := by
    rw [← pow_add, show n + r + (n - r) = 2 * n by omega, pow_mul, neg_one_sq, one_pow]
  have htr : (n + r) + (n + r) * (n + r - 1) / 2 + ((n - r) + (n - r) * (n - r - 1) / 2) =
      n ^ 2 + n + r ^ 2 := by
    rw [add_comm (n + r), tri_pred_add, add_comm (n - r), tri_pred_add]
    have hA := two_mul_tri_succ (n + r)
    have hB := two_mul_tri_succ (n - r)
    have hS : (n + r) * (n + r + 1) + (n - r) * (n - r + 1) = 2 * (n ^ 2 + n + r ^ 2) := by
      zify [hrn]; ring
    omega
  have hq_exp : q ^ (-((n + r : ℕ) : ℤ)) * q ^ (-(((n + r) * (n + r - 1) / 2 : ℕ) : ℤ)) *
      (q ^ (-((n - r : ℕ) : ℤ)) * q ^ (-(((n - r) * (n - r - 1) / 2 : ℕ) : ℤ))) =
      q ^ (-((n ^ 2 + n + r ^ 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq, ← htr]; congr 1; push_cast; ring
  set c : F := a ^ (-((n + r : ℕ) : ℤ)) * q ^ (-((n ^ 2 + n + r ^ 2 : ℕ) : ℤ))
  have hdenom :
      TauCeti.qPochhammer (a⁻¹ * q⁻¹) q⁻¹ (n + r) * TauCeti.qPochhammer q⁻¹ q⁻¹ (n - r) =
        c * (TauCeti.qPochhammer (a * q) q (n + r) * TauCeti.qPochhammer q q (n - r)) := by
    rw [h1, h2]
    calc
      _ = ((-1 : F) ^ (n + r) * (-1 : F) ^ (n - r)) * a ^ (-((n + r : ℕ) : ℤ)) *
            (q ^ (-((n + r : ℕ) : ℤ)) * q ^ (-(((n + r) * (n + r - 1) / 2 : ℕ) : ℤ)) *
              (q ^ (-((n - r : ℕ) : ℤ)) * q ^ (-(((n - r) * (n - r - 1) / 2 : ℕ) : ℤ)))) *
            (TauCeti.qPochhammer (a * q) q (n + r) * TauCeti.qPochhammer q q (n - r)) := by ring
      _ = _ := by rw [hsign, one_mul, hq_exp]
  have hc_inv : a ^ (-(n : ℤ)) * q ^ (-((n ^ 2 + n : ℕ) : ℤ)) * c⁻¹ = a ^ r * q ^ (r ^ 2) := by
    change a ^ (-(n : ℤ)) * q ^ (-((n ^ 2 + n : ℕ) : ℤ)) *
        (a ^ (-((n + r : ℕ) : ℤ)) * q ^ (-((n ^ 2 + n + r ^ 2 : ℕ) : ℤ)))⁻¹ = _
    rw [mul_inv, ← zpow_neg, ← zpow_neg, neg_neg, neg_neg]
    calc
      _ = (a ^ (-(n : ℤ)) * a ^ ((n + r : ℕ) : ℤ)) *
            (q ^ (-((n ^ 2 + n : ℕ) : ℤ)) * q ^ ((n ^ 2 + n + r ^ 2 : ℕ) : ℤ)) := by ring
      _ = a ^ r * q ^ (r ^ 2) := by
          rw [← zpow_add₀ ha, ← zpow_add₀ hq, ← zpow_natCast a r, ← zpow_natCast q (r ^ 2)]
          congr 1
          · congr 1; push_cast; ring
          · congr 1; push_cast; ring
  rw [hdenom, div_mul_eq_div_div_swap, div_eq_mul_inv (α r / _)]
  calc
    a ^ (-(n : ℤ)) * q ^ (-((n ^ 2 + n : ℕ) : ℤ)) *
        (α r / (TauCeti.qPochhammer (a * q) q (n + r) * TauCeti.qPochhammer q q (n - r)) * c⁻¹)
      = (a ^ (-(n : ℤ)) * q ^ (-((n ^ 2 + n : ℕ) : ℤ)) * c⁻¹) * α r /
          (TauCeti.qPochhammer (a * q) q (n + r) * TauCeti.qPochhammer q q (n - r)) := by ring
    _ = _ := by rw [hc_inv]

private lemma isBaileyPair_shiftOne {F : Type*} [Field F] {a q : F}
    (h1 : 1 - a * q ≠ 0) (h2 : 1 - a * q ^ 2 ≠ 0) {α β : ℕ → F}
    (h : QCalculus.IsBaileyPair (a * q ^ 2) q α β) :
    QCalculus.IsBaileyPair a q
      (fun r ↦ match r with | 0 => 0 | r + 1 => (1 - a * q) * (1 - a * q ^ 2) * α r)
      (fun n ↦ match n with | 0 => 0 | n + 1 => β n) := by
  rw [QCalculus.isBaileyPair_iff] at h ⊢
  intro n
  cases n with
  | zero => simp
  | succ n =>
    dsimp only
    rw [Finset.sum_range_succ', h n]
    rw [zero_div, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpoch : TauCeti.qPochhammer (a * q) q (n + 1 + (r + 1)) =
        (1 - a * q) * (1 - a * q ^ 2) * TauCeti.qPochhammer (a * q ^ 2 * q) q (n + r) := by
      rw [show n + 1 + (r + 1) = (n + r + 1) + 1 by omega, TauCeti.qPochhammer_succ_left,
        TauCeti.qPochhammer_succ_left, show a * q * q = a * q ^ 2 by ring]
      ring
    rw [hpoch, Nat.succ_sub_succ, mul_assoc ((1 - a * q) * (1 - a * q ^ 2)),
      mul_div_mul_left _ _ (mul_ne_zero h1 h2)]

private lemma deltaBaileyAlpha_one_succ {F : Type*} [Field F] {t : F}
    (ht : ∀ m : ℕ, TauCeti.qPochhammer t t m ≠ 0) (k : ℕ) :
    QCalculus.deltaBaileyAlpha (1 : F) t (k + 1) =
      (-1 : F) ^ (k + 1) * t ^ ((k + 1) * k / 2) * (1 + t ^ (k + 1)) := by
  rw [QCalculus.deltaBaileyAlpha_succ, one_mul, one_mul, TauCeti.qPochhammer_succ, ← pow_succ']
  have h1 : 1 - t ^ (2 * (k + 1)) = (1 - t ^ (k + 1)) * (1 + t ^ (k + 1)) := by
    rw [mul_comm 2, pow_mul]; ring
  have hfac : 1 - t ^ (k + 1) ≠ 0 := by
    have hne := ht (k + 1)
    rw [TauCeti.qPochhammer_succ, ← pow_succ'] at hne
    exact right_ne_zero_of_mul hne
  rw [h1]; field_simp [ht k, hfac]

private lemma shiftOne_deltaBaileyAlpha_sq {F : Type*} [Field F] {t : F}
    (ht : ∀ m : ℕ, TauCeti.qPochhammer t t m ≠ 0) (k : ℕ) :
    (1 - t) * (1 - t ^ 2) * QCalculus.deltaBaileyAlpha (t ^ 2) t k =
      (-1 : F) ^ k * t ^ (k * (k - 1) / 2) * (1 - t ^ (2 * (k + 1))) * (1 - t ^ (k + 1)) := by
  cases k with
  | zero => rw [QCalculus.deltaBaileyAlpha_zero]; simp; ring
  | succ j =>
    rw [QCalculus.deltaBaileyAlpha_succ, Nat.add_sub_cancel]
    have hpoch : (1 - t) * (1 - t ^ 2) * TauCeti.qPochhammer (t ^ 2 * t) t j =
        TauCeti.qPochhammer t t (j + 1) * (1 - t ^ (j + 2)) := by
      have h1 : TauCeti.qPochhammer t t (j + 2) =
          (1 - t) * (1 - t ^ 2) * TauCeti.qPochhammer (t ^ 2 * t) t j := by
        rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left,
          show t * t = t ^ 2 by ring]
        ring
      rw [← h1, TauCeti.qPochhammer_succ, ← pow_succ']
    have heq : 1 - t ^ 2 * t ^ (2 * (j + 1)) = 1 - t ^ (2 * (j + 2)) := by
      rw [← pow_add]; congr 2; omega
    have hne := ht (j + 1)
    rw [heq]
    calc
      (1 - t) * (1 - t ^ 2) *
          ((-1 : F) ^ (j + 1) * t ^ ((j + 1) * j / 2) * (1 - t ^ (2 * (j + 2))) *
            TauCeti.qPochhammer (t ^ 2 * t) t j / TauCeti.qPochhammer t t (j + 1))
        = (-1 : F) ^ (j + 1) * t ^ ((j + 1) * j / 2) * (1 - t ^ (2 * (j + 2))) *
            ((1 - t) * (1 - t ^ 2) * TauCeti.qPochhammer (t ^ 2 * t) t j) /
            TauCeti.qPochhammer t t (j + 1) := by ring
      _ = _ := by rw [hpoch]; field_simp [hne]

private lemma slater19_beta_simpl {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    (1 : ℂ) ^ (-(n : ℤ)) * (q ^ 2) ^ (-((n ^ 2 + n : ℕ) : ℤ)) *
        QCalculus.baileyBaseChangeB1Beta (1 : ℂ) q⁻¹ (QCalculus.deltaBaileyBeta (F := ℂ)) n =
      (-1 : ℂ) ^ n * q ^ (n ^ 2) /
        (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) := by
  rw [one_zpow, one_mul, QCalculus.baileyBaseChangeB1Beta_def, neg_one_mul]
  have hsum :
      (∑ j ∈ Finset.range (n + 1),
          (1 : ℂ) ^ j * (q⁻¹) ^ (j ^ 2) * QCalculus.deltaBaileyBeta (F := ℂ) j /
            TauCeti.qPochhammer ((q⁻¹) ^ 2) ((q⁻¹) ^ 2) (n - j)) =
        (TauCeti.qPochhammer ((q ^ 2)⁻¹) ((q ^ 2)⁻¹) n)⁻¹ := by
    rw [Finset.sum_eq_single 0]
    · simp [QCalculus.deltaBaileyBeta_zero, inv_pow]
    · intro j _ hj; cases j with | zero => exact absurd rfl hj | succ k =>
        simp [QCalculus.deltaBaileyBeta_succ]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  have hneg : TauCeti.qPochhammer (-q⁻¹) q⁻¹ (2 * n) =
      q ^ (-((2 * n ^ 2 + n : ℕ) : ℤ)) * TauCeti.qPochhammer (-q) q (2 * n) := by
    have hb := qPochhammer_inv_base (a := -q) (q := q) (neg_ne_zero.mpr hq0) hq0 (2 * n)
    rw [inv_neg] at hb
    have htr : 2 * n + 2 * n * (2 * n - 1) / 2 = 2 * n ^ 2 + n := by
      rw [add_comm (2 * n), tri_pred_add]
      have h2 := two_mul_tri_succ (2 * n); nlinarith
    have hs1 : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hs2 : (-q) ^ (-((2 * n : ℕ) : ℤ)) = q ^ (-((2 * n : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, neg_eq_neg_one_mul, mul_pow, hs1, one_mul,
        zpow_neg, zpow_natCast]
    rw [hb, hs1, one_mul, hs2, ← zpow_add₀ hq0, ← htr]; congr 2; push_cast; ring
  have hsq : TauCeti.qPochhammer ((q ^ 2)⁻¹) ((q ^ 2)⁻¹) n =
      (-1 : ℂ) ^ n * q ^ (-((n ^ 2 + n : ℕ) : ℤ)) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
    have hb := qPochhammer_inv_base (a := q ^ 2) (q := q ^ 2) (pow_ne_zero 2 hq0)
      (pow_ne_zero 2 hq0) n
    have hq2 : (q ^ 2) ^ (-(n : ℤ)) * (q ^ 2) ^ (-((n * (n - 1) / 2 : ℕ) : ℤ)) =
        q ^ (-((n ^ 2 + n : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (pow_ne_zero 2 hq0), ← zpow_natCast q 2, ← zpow_mul]
      congr 1
      have h2 := two_mul_tri_pred n
      have htr := tri_pred_add n
      have h3 := two_mul_tri_succ n
      zify [h2, htr, h3]; linarith
    rw [hb, mul_assoc ((-1 : ℂ) ^ n), hq2]
  have hsign_inv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by rw [← inv_pow, inv_neg, inv_one]
  have hqpow : (q ^ 2) ^ (-((n ^ 2 + n : ℕ) : ℤ)) *
      (q ^ (-((2 * n ^ 2 + n : ℕ) : ℤ)))⁻¹ * (q ^ (-((n ^ 2 + n : ℕ) : ℤ)))⁻¹ = q ^ (n ^ 2) := by
    rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_neg, ← zpow_neg, neg_neg, neg_neg,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_natCast q (n ^ 2)]
    congr 1; push_cast; ring
  rw [hsum, hneg, hsq, mul_inv, mul_inv, mul_inv, ← qPochhammer_neg_mul_sq q n]
  calc
    (q ^ 2) ^ (-((n ^ 2 + n : ℕ) : ℤ)) *
        ((q ^ (-((2 * n ^ 2 + n : ℕ) : ℤ)))⁻¹ * (TauCeti.qPochhammer (-q) q (2 * n))⁻¹ *
          (((-1 : ℂ) ^ n)⁻¹ * (q ^ (-((n ^ 2 + n : ℕ) : ℤ)))⁻¹ *
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹))
      = ((-1 : ℂ) ^ n)⁻¹ *
          ((q ^ 2) ^ (-((n ^ 2 + n : ℕ) : ℤ)) * (q ^ (-((2 * n ^ 2 + n : ℕ) : ℤ)))⁻¹ *
            (q ^ (-((n ^ 2 + n : ℕ) : ℤ)))⁻¹) *
          ((TauCeti.qPochhammer (-q) q (2 * n))⁻¹ *
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹) := by ring
    _ = _ := by rw [hsign_inv, hqpow, ← mul_inv, div_eq_mul_inv]

private lemma jtp5_pair_norm_le {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (k : ℕ) :
    ‖(-1 : ℂ) ^ ((k : ℤ) + 1) * (q ^ c) ^ ((k : ℤ) + 1) *
          (q ^ 5) ^ (((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2) +
        (-1 : ℂ) ^ (-((k : ℤ) + 1)) * (q ^ c) ^ (-((k : ℤ) + 1)) *
          (q ^ 5) ^ ((-((k : ℤ) + 1)) * ((-((k : ℤ) + 1)) - 1) / 2)‖ ≤
      2 * ‖q‖ ^ (k + 1) := by
  have ht1 := two_mul_int_tri_pred ((k : ℤ) + 1)
  have ht2 := two_mul_int_tri_pred (-((k : ℤ) + 1))
  have hb1 : ‖(-1 : ℂ) ^ ((k : ℤ) + 1) * (q ^ c) ^ ((k : ℤ) + 1) *
      (q ^ 5) ^ (((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2)‖ ≤ ‖q‖ ^ (k + 1) := by
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      norm_zpow, norm_zpow, norm_pow, norm_pow, ← zpow_natCast ‖q‖ c, ← zpow_natCast ‖q‖ 5,
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ (norm_ne_zero_iff.mpr hq0), ← zpow_natCast ‖q‖ (k + 1)]
    refine zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hq0) hq.le ?_
    have hc1z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
    push_cast; nlinarith
  have hb2 : ‖(-1 : ℂ) ^ (-((k : ℤ) + 1)) * (q ^ c) ^ (-((k : ℤ) + 1)) *
      (q ^ 5) ^ ((-((k : ℤ) + 1)) * ((-((k : ℤ) + 1)) - 1) / 2)‖ ≤ ‖q‖ ^ (k + 1) := by
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      norm_zpow, norm_zpow, norm_pow, norm_pow, ← zpow_natCast ‖q‖ c, ← zpow_natCast ‖q‖ 5,
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ (norm_ne_zero_iff.mpr hq0), ← zpow_natCast ‖q‖ (k + 1)]
    refine zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hq0) hq.le ?_
    have hc2z : (c : ℤ) ≤ 2 := by exact_mod_cast hc2
    push_cast; nlinarith
  exact (norm_add_le _ _).trans (by linarith)

private noncomputable def slater19Alpha (q : ℂ) (r : ℕ) : ℂ :=
  (q ^ 2) ^ (r ^ 2) *
    QCalculus.baileyBaseChangeB1Alpha (1 : ℂ) q⁻¹ (QCalculus.deltaBaileyAlpha (1 : ℂ) q⁻¹) r

private lemma slater19_baileyPair {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    QCalculus.IsBaileyPair (1 : ℂ) (q ^ 2) (slater19Alpha q)
      (fun n ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2) /
        (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)) := by
  have hne1 : ∀ m : ℕ, TauCeti.qPochhammer q⁻¹ q⁻¹ m ≠ 0 := fun m ↦ by
    simpa only [pow_one] using qPochhammer_inv_pow_ne_zero hq 1 1 le_rfl m
  have hne2 : ∀ m : ℕ, TauCeti.qPochhammer ((q⁻¹) ^ 2) ((q⁻¹) ^ 2) m ≠ 0 := fun m ↦ by
    simpa only [inv_pow] using qPochhammer_inv_pow_ne_zero hq 2 2 (by decide) m
  have h0 := QCalculus.isBaileyPair_delta (a := (1 : ℂ)) (q := q⁻¹) hne1 (by simpa using hne1)
  have h1 := h0.baseChangeB1 hne2 (by simpa using hne2)
  rw [one_pow, inv_pow] at h1
  have h2 := isBaileyPair_dual (a := (1 : ℂ)) (q := q ^ 2) one_ne_zero (pow_ne_zero 2 hq0)
    (by simpa only [inv_one] using h1)
  exact h2.congr (fun r ↦ by simp [slater19Alpha]) (slater19_beta_simpl hq0)

private lemma slater19_alpha_term {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    (q ^ 2) ^ ((k + 1) ^ 2) * slater19Alpha q (k + 1) =
      (-1 : ℂ) ^ ((k : ℤ) + 1) * (q ^ 2) ^ ((k : ℤ) + 1) *
          (q ^ 5) ^ (((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2) +
        (-1 : ℂ) ^ (-((k : ℤ) + 1)) * (q ^ 2) ^ (-((k : ℤ) + 1)) *
          (q ^ 5) ^ ((-((k : ℤ) + 1)) * ((-((k : ℤ) + 1)) - 1) / 2) := by
  have hne : ∀ m : ℕ, TauCeti.qPochhammer q⁻¹ q⁻¹ m ≠ 0 := fun m ↦ by
    simpa only [pow_one] using qPochhammer_inv_pow_ne_zero hq 1 1 le_rfl m
  rw [slater19Alpha, QCalculus.baileyBaseChangeB1Alpha_def, deltaBaileyAlpha_one_succ hne k]
  simp only [one_pow, one_mul]
  have hs_pos : (-1 : ℂ) ^ ((k : ℤ) + 1) = (-1 : ℂ) ^ (k + 1) := by
    rw [← zpow_natCast]; congr 1
  have hs_neg : (-1 : ℂ) ^ (-((k : ℤ) + 1)) = (-1 : ℂ) ^ (k + 1) := by
    rw [neg_one_zpow_neg, hs_pos]
  have ht1 := two_mul_int_tri_pred ((k : ℤ) + 1)
  have ht2 := two_mul_int_tri_pred (-((k : ℤ) + 1))
  have htr' : (2 : ℤ) * (((k : ℤ) + 1) * (k : ℤ) / 2) = ((k : ℤ) + 1) * (k : ℤ) := by
    simpa only [add_sub_cancel_right] using ht1
  have h_rearr :
      (q ^ 2) ^ ((k + 1) ^ 2) * ((q ^ 2) ^ ((k + 1) ^ 2) *
        ((q⁻¹) ^ ((k + 1) ^ 2) * ((-1 : ℂ) ^ (k + 1) * (q⁻¹) ^ ((k + 1) * k / 2) *
          (1 + (q⁻¹) ^ (k + 1))))) =
      (-1 : ℂ) ^ (k + 1) * ((q ^ 2) ^ ((k + 1) ^ 2) * (q ^ 2) ^ ((k + 1) ^ 2) *
          (q⁻¹) ^ ((k + 1) ^ 2) * (q⁻¹) ^ ((k + 1) * k / 2) * (q⁻¹) ^ (k + 1)) +
        (-1 : ℂ) ^ (k + 1) * ((q ^ 2) ^ ((k + 1) ^ 2) * (q ^ 2) ^ ((k + 1) ^ 2) *
          (q⁻¹) ^ ((k + 1) ^ 2) * (q⁻¹) ^ ((k + 1) * k / 2)) := by ring
  rw [h_rearr, hs_pos, hs_neg]
  have hq2_z : ∀ m : ℕ, (q ^ 2) ^ m = q ^ (2 * (m : ℤ)) := fun m ↦ by
    rw [← pow_mul, ← zpow_natCast]; congr 1
  congr 1
  · rw [mul_assoc ((-1 : ℂ) ^ (k + 1))]; congr 1
    rw [hq2_z, inv_pow, inv_pow, inv_pow, ← zpow_natCast q ((k + 1) ^ 2),
      ← zpow_natCast q ((k + 1) * k / 2), ← zpow_natCast q (k + 1), ← zpow_neg, ← zpow_neg,
      ← zpow_neg, ← zpow_natCast q 2, ← zpow_natCast q 5, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; nlinarith
  · rw [mul_assoc ((-1 : ℂ) ^ (k + 1))]; congr 1
    rw [hq2_z, inv_pow, inv_pow, ← zpow_natCast q ((k + 1) ^ 2),
      ← zpow_natCast q ((k + 1) * k / 2), ← zpow_neg, ← zpow_neg,
      ← zpow_natCast q 2, ← zpow_natCast q 5, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; nlinarith

private lemma summable_slater19_alpha {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable fun r : ℕ ↦ ‖slater19Alpha q r‖ * ‖(1 : ℂ)‖ ^ r * ‖q ^ 2‖ ^ (r ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  have heq : ‖slater19Alpha q r‖ * ‖(1 : ℂ)‖ ^ r * ‖q ^ 2‖ ^ (r ^ 2) =
      ‖(q ^ 2) ^ (r ^ 2) * slater19Alpha q r‖ := by
    rw [norm_one, one_pow, mul_one, ← norm_pow, norm_mul, mul_comm]
  rw [heq]
  cases r with
  | zero =>
    simp [slater19Alpha, QCalculus.baileyBaseChangeB1Alpha_zero, QCalculus.deltaBaileyAlpha_zero]
  | succ k =>
    rw [slater19_alpha_term hq hq0 k]
    exact jtp5_pair_norm_le hq hq0 (by decide) le_rfl k

/-- Summability of the series in Appendix A, Lemma 7 (`\eqref{eq:S19}`). -/
theorem summable_slater_19 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2) /
        (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow (show 3 * n ^ 2 ≠ 0 by positivity)]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have haq : TauCeti.qPochhammerInf (1 * q ^ 2) (q ^ 2) ≠ 0 := by
      rw [one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    refine (QCalculus.summable_weak_bailey_lemma_lhs (slater19_baileyPair hq hq0) hq2 haq
      (summable_slater19_alpha hq hq0)).congr fun n ↦ ?_
    rw [one_pow, one_mul, ← mul_div_assoc, mul_left_comm, ← pow_mul, ← pow_add,
      show 2 * n ^ 2 + n ^ 2 = 3 * n ^ 2 by ring]

/-- Appendix A, Lemma 7 (`\eqref{eq:S19}`, Slater (19)):
$\sum_{n \ge 0} \frac{(-1)^n q^{3n^2}}{(-q; q^2)_n (q^4; q^4)_n} =
\frac{(q^2, q^3, q^5; q^5)_\infty}{(q^2; q^2)_\infty}$ for $\lVert q \rVert < 1$. -/
theorem slater_19 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2) /
        (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow (show 3 * n ^ 2 ≠ 0 by positivity)]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by decide)
    have haq : TauCeti.qPochhammerInf (1 * q ^ 2) (q ^ 2) ≠ 0 := by
      rw [one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hwb := QCalculus.tsum_weak_bailey_lemma (slater19_baileyPair hq hq0) hq2 haq
      (summable_slater19_alpha hq hq0)
    have hlhs :
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2) /
            (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)) =
          ∑' n : ℕ, (1 : ℂ) ^ n * (q ^ 2) ^ (n ^ 2) * ((-1 : ℂ) ^ n * q ^ (n ^ 2) /
            (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)) :=
      tsum_congr fun n ↦ by
        rw [one_pow, one_mul, ← mul_div_assoc, mul_left_comm, ← pow_mul, ← pow_add,
          show 2 * n ^ 2 + n ^ 2 = 3 * n ^ 2 by ring]
    have hjtp_sum : Summable fun n : ℤ ↦
        (-1 : ℂ) ^ n * (q ^ 2) ^ n * (q ^ 5) ^ (n * (n - 1) / 2) :=
      Summable.of_norm ((QCalculus.summable_norm_jacobi_triple_product hq5
        (pow_ne_zero 2 hq0)).congr fun n ↦ by simp only [norm_mul]; ring)
    have hrhs :
        (∑' r : ℕ, (1 : ℂ) ^ r * (q ^ 2) ^ (r ^ 2) * slater19Alpha q r) =
          ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 2) ^ n * (q ^ 5) ^ (n * (n - 1) / 2) := by
      refine tsum_nat_of_int_symm hjtp_sum ?_ fun k ↦ ?_
      · simp [slater19Alpha, QCalculus.baileyBaseChangeB1Alpha_zero,
          QCalculus.deltaBaileyAlpha_zero]
      · rw [one_pow, one_mul]; exact slater19_alpha_term hq hq0 k
    rw [hlhs, hwb, one_mul, hrhs, ← jacobi_triple_product hq5 (pow_ne_zero 2 hq0),
      show q ^ 5 / q ^ 2 = q ^ 3 by field_simp [hq0], div_eq_mul_inv]
    ring

private noncomputable def slater15Alpha0 (q : ℂ) (r : ℕ) : ℂ :=
  QCalculus.deltaBaileyAlpha (1 : ℂ) q⁻¹ r -
    q * (match r with
      | 0 => 0
      | k + 1 => (1 - q⁻¹) * (1 - (q⁻¹) ^ 2) * QCalculus.deltaBaileyAlpha ((q⁻¹) ^ 2) q⁻¹ k)

private noncomputable def slater15Beta0 (q : ℂ) (n : ℕ) : ℂ :=
  QCalculus.deltaBaileyBeta (F := ℂ) n -
    q * (match n with | 0 => 0 | k + 1 => QCalculus.deltaBaileyBeta (F := ℂ) k)

private noncomputable def slater15Alpha (q : ℂ) (r : ℕ) : ℂ :=
  (q ^ 2) ^ (r ^ 2) * QCalculus.baileyBaseChangeB1Alpha (1 : ℂ) q⁻¹ (slater15Alpha0 q) r

private lemma isBaileyPair_slater15_base {q : ℂ} (hq : ‖q‖ < 1) :
    QCalculus.IsBaileyPair (1 : ℂ) q⁻¹ (slater15Alpha0 q) (slater15Beta0 q) := by
  have hne1 : ∀ m : ℕ, TauCeti.qPochhammer q⁻¹ q⁻¹ m ≠ 0 := fun m ↦ by
    simpa only [pow_one] using qPochhammer_inv_pow_ne_zero hq 1 1 le_rfl m
  have hne3 : ∀ m : ℕ, TauCeti.qPochhammer ((q⁻¹) ^ 2 * q⁻¹) q⁻¹ m ≠ 0 := fun m ↦ by
    rw [show (q⁻¹) ^ 2 * q⁻¹ = (q ^ 3)⁻¹ by rw [inv_pow, ← mul_inv, ← pow_succ]]
    simpa only [pow_one] using qPochhammer_inv_pow_ne_zero hq 3 1 (by decide) m
  have hd0 := QCalculus.isBaileyPair_delta (a := (1 : ℂ)) (q := q⁻¹) hne1 (by simpa using hne1)
  have h1 : 1 - (1 : ℂ) * q⁻¹ ≠ 0 := by
    simpa only [TauCeti.qPochhammer_one, one_mul] using hne1 1
  have h2 : 1 - (1 : ℂ) * (q⁻¹) ^ 2 ≠ 0 := by
    have h := hne1 2
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one, pow_one, ← sq] at h
    simpa only [one_mul] using right_ne_zero_of_mul h
  have hd_sq : QCalculus.IsBaileyPair ((1 : ℂ) * (q⁻¹) ^ 2) q⁻¹
      (QCalculus.deltaBaileyAlpha ((q⁻¹) ^ 2) q⁻¹) (QCalculus.deltaBaileyBeta (F := ℂ)) := by
    simpa only [one_mul] using QCalculus.isBaileyPair_delta (a := (q⁻¹) ^ 2) (q := q⁻¹) hne1 hne3
  have hd1 := isBaileyPair_shiftOne h1 h2 hd_sq
  exact (hd0.sub (hd1.smul q)).congr (fun _ ↦ by simp [slater15Alpha0])
    (fun _ ↦ by simp [slater15Beta0])

private lemma slater15_beta_simpl {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (1 : ℂ) ^ (-(n : ℤ)) * (q ^ 2) ^ (-((n ^ 2 + n : ℕ) : ℤ)) *
        QCalculus.baileyBaseChangeB1Beta (1 : ℂ) q⁻¹ (slater15Beta0 q) n =
      (-1 : ℂ) ^ n * q ^ ((n : ℤ) ^ 2 - 2 * (n : ℤ)) /
        (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) := by
  have hne2 : ∀ m : ℕ, TauCeti.qPochhammer ((q ^ 2)⁻¹) ((q ^ 2)⁻¹) m ≠ 0 :=
    qPochhammer_inv_pow_ne_zero hq 2 2 (by decide)
  have hrel : QCalculus.baileyBaseChangeB1Beta (1 : ℂ) q⁻¹ (slater15Beta0 q) n =
      q ^ (-(2 * (n : ℤ))) *
        QCalculus.baileyBaseChangeB1Beta (1 : ℂ) q⁻¹ (QCalculus.deltaBaileyBeta (F := ℂ)) n := by
    rw [QCalculus.baileyBaseChangeB1Beta_def, QCalculus.baileyBaseChangeB1Beta_def]
    have hd_sum :
        (∑ j ∈ Finset.range (n + 1),
            (1 : ℂ) ^ j * (q⁻¹) ^ (j ^ 2) * QCalculus.deltaBaileyBeta (F := ℂ) j /
              TauCeti.qPochhammer ((q⁻¹) ^ 2) ((q⁻¹) ^ 2) (n - j)) =
          (TauCeti.qPochhammer ((q ^ 2)⁻¹) ((q ^ 2)⁻¹) n)⁻¹ := by
      rw [Finset.sum_eq_single 0]
      · simp [QCalculus.deltaBaileyBeta_zero, inv_pow]
      · intro j _ hj; cases j with | zero => exact absurd rfl hj | succ k =>
          simp [QCalculus.deltaBaileyBeta_succ]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    rw [hd_sum]
    cases n with
    | zero => simp [slater15Beta0, QCalculus.deltaBaileyBeta_zero]
    | succ m =>
      have hs :
          (∑ j ∈ Finset.range (m + 2),
              (1 : ℂ) ^ j * (q⁻¹) ^ (j ^ 2) * slater15Beta0 q j /
                TauCeti.qPochhammer ((q⁻¹) ^ 2) ((q⁻¹) ^ 2) (m + 1 - j)) =
            q ^ (-(2 * ((m + 1 : ℕ) : ℤ))) *
              (TauCeti.qPochhammer ((q ^ 2)⁻¹) ((q ^ 2)⁻¹) (m + 1))⁻¹ := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail :
            (∑ k ∈ Finset.range m,
                (1 : ℂ) ^ (k + 1 + 1) * (q⁻¹) ^ ((k + 1 + 1) ^ 2) *
                  slater15Beta0 q (k + 1 + 1) /
                  TauCeti.qPochhammer ((q⁻¹) ^ 2) ((q⁻¹) ^ 2) (m + 1 - (k + 1 + 1))) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [slater15Beta0, QCalculus.deltaBaileyBeta_succ]
        rw [htail, zero_add]
        simp only [slater15Beta0, QCalculus.deltaBaileyBeta_zero, QCalculus.deltaBaileyBeta_succ,
          one_pow, one_mul, zero_add, pow_zero, pow_one, mul_zero, sub_zero, zero_sub, mul_one,
          Nat.sub_zero, Nat.add_sub_cancel, inv_pow]
        have hqinv : q⁻¹ * -q = -1 := by field_simp [hq0]
        have hfac : 1 - (q ^ 2)⁻¹ * ((q ^ 2)⁻¹) ^ m = 1 - q ^ (-(2 * ((m + 1 : ℕ) : ℤ))) := by
          rw [inv_pow, ← pow_mul, ← mul_inv, ← pow_add, zpow_neg,
            show (2 : ℤ) * ((m + 1 : ℕ) : ℤ) = ((2 + 2 * m : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
        have hne_s : 1 - q ^ (-(2 * ((m + 1 : ℕ) : ℤ))) ≠ 0 := by
          have h := hne2 (m + 1); rw [TauCeti.qPochhammer_succ, hfac] at h
          exact right_ne_zero_of_mul h
        rw [hqinv, TauCeti.qPochhammer_succ, hfac]
        field_simp [hne2 m, hne_s]; ring
      rw [hs]; ring
  rw [hrel, ← mul_assoc, mul_comm _ (q ^ (-(2 * (n : ℤ)))), mul_assoc,
    slater19_beta_simpl hq0 n, ← mul_div_assoc, mul_left_comm]
  congr 2
  rw [← zpow_natCast q (n ^ 2), ← zpow_add₀ hq0]; congr 1; push_cast; ring

private lemma slater15_baileyPair {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    QCalculus.IsBaileyPair (1 : ℂ) (q ^ 2) (slater15Alpha q)
      (fun n ↦ (-1 : ℂ) ^ n * q ^ ((n : ℤ) ^ 2 - 2 * (n : ℤ)) /
        (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)) := by
  have hne2 : ∀ m : ℕ, TauCeti.qPochhammer ((q⁻¹) ^ 2) ((q⁻¹) ^ 2) m ≠ 0 := fun m ↦ by
    simpa only [inv_pow] using qPochhammer_inv_pow_ne_zero hq 2 2 (by decide) m
  have h1 := (isBaileyPair_slater15_base hq).baseChangeB1 hne2 (by simpa using hne2)
  rw [one_pow, inv_pow] at h1
  have h2 := isBaileyPair_dual (a := (1 : ℂ)) (q := q ^ 2) one_ne_zero (pow_ne_zero 2 hq0)
    (by simpa only [inv_one] using h1)
  exact h2.congr (fun r ↦ by simp [slater15Alpha]) (slater15_beta_simpl hq hq0)

private lemma slater15_alpha_term {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    (q ^ 2) ^ ((k + 1) ^ 2) * slater15Alpha q (k + 1) =
      (-1 : ℂ) ^ ((k : ℤ) + 1) * q ^ ((k : ℤ) + 1) *
          (q ^ 5) ^ (((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2) +
        (-1 : ℂ) ^ (-((k : ℤ) + 1)) * q ^ (-((k : ℤ) + 1)) *
          (q ^ 5) ^ ((-((k : ℤ) + 1)) * ((-((k : ℤ) + 1)) - 1) / 2) := by
  have hne : ∀ m : ℕ, TauCeti.qPochhammer q⁻¹ q⁻¹ m ≠ 0 := fun m ↦ by
    simpa only [pow_one] using qPochhammer_inv_pow_ne_zero hq 1 1 le_rfl m
  rw [slater15Alpha, QCalculus.baileyBaseChangeB1Alpha_def, slater15Alpha0,
    deltaBaileyAlpha_one_succ hne k, shiftOne_deltaBaileyAlpha_sq hne k]
  simp only [one_pow, one_mul]
  have halg :
      (-1 : ℂ) ^ (k + 1) * (q⁻¹) ^ ((k + 1) * k / 2) * (1 + (q⁻¹) ^ (k + 1)) -
        q * ((-1 : ℂ) ^ k * (q⁻¹) ^ (k * (k - 1) / 2) *
          (1 - (q⁻¹) ^ (2 * (k + 1))) * (1 - (q⁻¹) ^ (k + 1))) =
      (-1 : ℂ) ^ (k + 1) * (q ^ (1 - ((k * (k - 1) / 2 : ℕ) : ℤ)) *
        (1 + (q⁻¹) ^ (3 * (k + 1)))) := by
    have hq1 : (q⁻¹) ^ ((k + 1) * k / 2) =
        q ^ (1 - ((k * (k - 1) / 2 : ℕ) : ℤ)) * (q⁻¹) ^ (k + 1) := by
      rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg,
        ← zpow_add₀ hq0]
      congr 1
      have htr := tri_pred_add k
      rw [mul_comm (k + 1) k]; omega
    have hq2 : q * (q⁻¹) ^ (k * (k - 1) / 2) = q ^ (1 - ((k * (k - 1) / 2 : ℕ) : ℤ)) := by
      rw [inv_pow, ← zpow_natCast q (k * (k - 1) / 2), ← zpow_neg,
        ← zpow_one_add₀ hq0, sub_eq_add_neg]
    have hx2 : (q⁻¹) ^ (2 * (k + 1)) = ((q⁻¹) ^ (k + 1)) ^ 2 := by rw [mul_comm 2, pow_mul]
    have hx3 : (q⁻¹) ^ (3 * (k + 1)) = ((q⁻¹) ^ (k + 1)) ^ 3 := by rw [mul_comm 3, pow_mul]
    rw [hq1, hx2, hx3, pow_succ (-1 : ℂ) k]
    calc
      (-1 : ℂ) ^ k * -1 * (q ^ (1 - ((k * (k - 1) / 2 : ℕ) : ℤ)) * (q⁻¹) ^ (k + 1)) *
            (1 + (q⁻¹) ^ (k + 1)) -
          q * ((-1 : ℂ) ^ k * (q⁻¹) ^ (k * (k - 1) / 2) *
            (1 - ((q⁻¹) ^ (k + 1)) ^ 2) * (1 - (q⁻¹) ^ (k + 1)))
        = (-1 : ℂ) ^ k * -1 * (q ^ (1 - ((k * (k - 1) / 2 : ℕ) : ℤ)) *
            ((q⁻¹) ^ (k + 1) * (1 + (q⁻¹) ^ (k + 1)) +
              (1 - ((q⁻¹) ^ (k + 1)) ^ 2) * (1 - (q⁻¹) ^ (k + 1)))) := by rw [← hq2]; ring
      _ = _ := by ring
  rw [halg]
  have hs_pos : (-1 : ℂ) ^ ((k : ℤ) + 1) = (-1 : ℂ) ^ (k + 1) := by
    rw [← zpow_natCast]; congr 1
  have hs_neg : (-1 : ℂ) ^ (-((k : ℤ) + 1)) = (-1 : ℂ) ^ (k + 1) := by
    rw [neg_one_zpow_neg, hs_pos]
  have htr0 : (2 : ℤ) * ((k : ℤ) * ((k - 1 : ℕ) : ℤ) / 2) = (k : ℤ) * ((k : ℤ) - 1) := by
    cases k with
    | zero => simp
    | succ j =>
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        two_mul_int_tri_pred ((j : ℤ) + 1)
  have ht1 := two_mul_int_tri_pred ((k : ℤ) + 1)
  have ht2 := two_mul_int_tri_pred (-((k : ℤ) + 1))
  have hq2_z : (q ^ 2) ^ ((k + 1) ^ 2) = q ^ (2 * (((k + 1) ^ 2 : ℕ) : ℤ)) := by
    rw [← pow_mul, ← zpow_natCast]; congr 1
  have hmul :
      (q ^ 2) ^ ((k + 1) ^ 2) * ((q ^ 2) ^ ((k + 1) ^ 2) *
        ((q⁻¹) ^ ((k + 1) ^ 2) * ((-1 : ℂ) ^ (k + 1) *
          (q ^ (1 - ((k * (k - 1) / 2 : ℕ) : ℤ)) * (1 + (q⁻¹) ^ (3 * (k + 1))))))) =
      (-1 : ℂ) ^ (k + 1) * ((q ^ 2) ^ ((k + 1) ^ 2) * (q ^ 2) ^ ((k + 1) ^ 2) *
          (q⁻¹) ^ ((k + 1) ^ 2) * q ^ (1 - ((k * (k - 1) / 2 : ℕ) : ℤ)) *
          (q⁻¹) ^ (3 * (k + 1))) +
        (-1 : ℂ) ^ (k + 1) * ((q ^ 2) ^ ((k + 1) ^ 2) * (q ^ 2) ^ ((k + 1) ^ 2) *
          (q⁻¹) ^ ((k + 1) ^ 2) * q ^ (1 - ((k * (k - 1) / 2 : ℕ) : ℤ))) := by ring
  rw [hmul, hs_pos, hs_neg]
  congr 1
  · rw [mul_assoc ((-1 : ℂ) ^ (k + 1))]; congr 1
    rw [hq2_z, inv_pow, inv_pow, ← zpow_natCast q ((k + 1) ^ 2), ← zpow_natCast q (3 * (k + 1)),
      ← zpow_neg, ← zpow_neg, ← zpow_natCast q 5, ← zpow_mul,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; nlinarith
  · rw [mul_assoc ((-1 : ℂ) ^ (k + 1))]; congr 1
    rw [hq2_z, inv_pow, ← zpow_natCast q ((k + 1) ^ 2), ← zpow_neg, ← zpow_natCast q 5,
      ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; nlinarith

private lemma summable_slater15_alpha {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable fun r : ℕ ↦ ‖slater15Alpha q r‖ * ‖(1 : ℂ)‖ ^ r * ‖q ^ 2‖ ^ (r ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  have heq : ‖slater15Alpha q r‖ * ‖(1 : ℂ)‖ ^ r * ‖q ^ 2‖ ^ (r ^ 2) =
      ‖(q ^ 2) ^ (r ^ 2) * slater15Alpha q r‖ := by
    rw [norm_one, one_pow, mul_one, ← norm_pow, norm_mul, mul_comm]
  rw [heq]
  cases r with
  | zero =>
    simp [slater15Alpha, QCalculus.baileyBaseChangeB1Alpha_zero, slater15Alpha0,
      QCalculus.deltaBaileyAlpha_zero]
  | succ k =>
    rw [slater15_alpha_term hq hq0 k]
    simpa only [pow_one] using jtp5_pair_norm_le hq hq0 le_rfl (by decide) k

/-- Summability of the series in Appendix A, Lemma 7 (`\eqref{eq:S15}`). -/
theorem summable_slater_15 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 - 2 * n) /
        (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    have hpos : 3 * n ^ 2 - 2 * n ≠ 0 := by
      cases n with | zero => exact absurd rfl hn0 | succ k =>
        have : 2 * (k + 1) < 3 * (k + 1) ^ 2 := by nlinarith
        omega
    simp [zero_pow hpos]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have haq : TauCeti.qPochhammerInf (1 * q ^ 2) (q ^ 2) ≠ 0 := by
      rw [one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    refine (QCalculus.summable_weak_bailey_lemma_lhs (slater15_baileyPair hq hq0) hq2 haq
      (summable_slater15_alpha hq hq0)).congr fun n ↦ ?_
    rw [one_pow, one_mul, ← mul_div_assoc, mul_left_comm]
    congr 2
    rw [← pow_mul, ← zpow_natCast q (2 * n ^ 2), ← zpow_natCast q (3 * n ^ 2 - 2 * n),
      ← zpow_add₀ hq0]
    congr 1
    have hle : 2 * n ≤ 3 * n ^ 2 := by nlinarith
    zify [hle]; ring

/-- Appendix A, Lemma 7 (`\eqref{eq:S15}`, Slater (15)):
$\sum_{n \ge 0} \frac{(-1)^n q^{3n^2 - 2n}}{(-q; q^2)_n (q^4; q^4)_n} =
\frac{(q, q^4, q^5; q^5)_\infty}{(q^2; q^2)_\infty}$ for $\lVert q \rVert < 1$. -/
theorem slater_15 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 - 2 * n) /
        (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)) =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hpos : 3 * n ^ 2 - 2 * n ≠ 0 := by
        cases n with | zero => exact absurd rfl hn | succ k =>
          have : 2 * (k + 1) < 3 * (k + 1) ^ 2 := by nlinarith
          omega
      simp [zero_pow hpos]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by decide)
    have haq : TauCeti.qPochhammerInf (1 * q ^ 2) (q ^ 2) ≠ 0 := by
      rw [one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hwb := QCalculus.tsum_weak_bailey_lemma (slater15_baileyPair hq hq0) hq2 haq
      (summable_slater15_alpha hq hq0)
    have hlhs :
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 - 2 * n) /
            (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)) =
          ∑' n : ℕ, (1 : ℂ) ^ n * (q ^ 2) ^ (n ^ 2) *
            ((-1 : ℂ) ^ n * q ^ ((n : ℤ) ^ 2 - 2 * (n : ℤ)) /
              (TauCeti.qPochhammer (-q) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)) :=
      tsum_congr fun n ↦ by
        rw [one_pow, one_mul, ← mul_div_assoc, mul_left_comm]
        congr 2
        rw [← pow_mul, ← zpow_natCast q (2 * n ^ 2), ← zpow_natCast q (3 * n ^ 2 - 2 * n),
          ← zpow_add₀ hq0]
        congr 1
        have hle : 2 * n ≤ 3 * n ^ 2 := by nlinarith
        zify [hle]; ring
    have hjtp_sum : Summable fun n : ℤ ↦
        (-1 : ℂ) ^ n * q ^ n * (q ^ 5) ^ (n * (n - 1) / 2) :=
      Summable.of_norm ((QCalculus.summable_norm_jacobi_triple_product hq5 hq0).congr fun n ↦ by
        simp only [norm_mul]; ring)
    have hrhs :
        (∑' r : ℕ, (1 : ℂ) ^ r * (q ^ 2) ^ (r ^ 2) * slater15Alpha q r) =
          ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ n * (q ^ 5) ^ (n * (n - 1) / 2) := by
      refine tsum_nat_of_int_symm hjtp_sum ?_ fun k ↦ ?_
      · simp [slater15Alpha, QCalculus.baileyBaseChangeB1Alpha_zero, slater15Alpha0,
          QCalculus.deltaBaileyAlpha_zero]
      · rw [one_pow, one_mul]; exact slater15_alpha_term hq hq0 k
    rw [hlhs, hwb, one_mul, hrhs, ← jacobi_triple_product hq5 hq0,
      show q ^ 5 / q = q ^ 4 by field_simp [hq0], div_eq_mul_inv]
    ring

end Slater15And19

/-! ### Part 2: Bilateral $q$-Pascal sums and Slater (44) and (46) -/

section Slater44And46

private def zigzagEquiv : ℕ ≃ ℤ where
  toFun r := if r % 2 = 0 then (r : ℤ) / 2 else -((r : ℤ) / 2 + 1)
  invFun k := if 0 ≤ k then 2 * k.toNat else 2 * (-k - 1).toNat + 1
  left_inv r := by dsimp only; split_ifs <;> omega
  right_inv k := by dsimp only; split_ifs <;> omega

private lemma zigzagEquiv_sq_add (r : ℕ) :
    ((r : ℤ) ^ 2 + (r : ℤ)) = 4 * (zigzagEquiv r) ^ 2 + 2 * zigzagEquiv r := by
  dsimp [zigzagEquiv]
  set m : ℤ := (r : ℤ) / 2
  split_ifs with h
  · have hr : (r : ℤ) = 2 * m := by omega
    rw [hr]; ring
  · have hr : (r : ℤ) = 2 * m + 1 := by omega
    rw [hr]; ring

private lemma zigzagEquiv_range_iff (n r : ℕ) :
    (0 ≤ (n : ℤ) - 2 * zigzagEquiv r ∧ (n : ℤ) - 2 * zigzagEquiv r ≤ 2 * (n : ℤ) + 1) ↔
      r ≤ n := by
  dsimp [zigzagEquiv]
  split_ifs <;> omega

private def zQBinom (q : ℂ) (m : ℕ) (r : ℤ) : ℂ :=
  if 0 ≤ r then QAnalogue.qBinom q m r.toNat else 0

private lemma zQBinom_eq_zero_of_neg (q : ℂ) (m : ℕ) {r : ℤ} (hr : r < 0) :
    zQBinom q m r = 0 := by simp [zQBinom, not_le.mpr hr]

private lemma zQBinom_eq_zero_of_gt (q : ℂ) (m : ℕ) {r : ℤ} (hr : (m : ℤ) < r) :
    zQBinom q m r = 0 := by
  simp only [zQBinom]
  split_ifs with h
  · exact QAnalogue.qBinom_eq_zero_of_lt q (by omega)
  · rfl

private lemma zQBinom_sub_self (q : ℂ) (m : ℕ) (r : ℤ) :
    zQBinom q m ((m : ℤ) - r) = zQBinom q m r := by
  by_cases h0 : r < 0
  · rw [zQBinom_eq_zero_of_neg q m h0, zQBinom_eq_zero_of_gt q m (by omega)]
  · by_cases hm : (m : ℤ) < r
    · rw [zQBinom_eq_zero_of_gt q m hm, zQBinom_eq_zero_of_neg q m (by omega)]
    · have h1 : 0 ≤ r := by omega
      have h2 : 0 ≤ (m : ℤ) - r := by omega
      simp only [zQBinom, h1, h2, ↓reduceIte, show ((m : ℤ) - r).toNat = m - r.toNat by omega]
      exact QAnalogue.qBinom_sub_self q (by omega)

private lemma zQBinom_succ (q : ℂ) (m : ℕ) (r : ℤ) :
    zQBinom q (m + 1) r = q ^ r * zQBinom q m r + zQBinom q m (r - 1) := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [zQBinom_eq_zero_of_neg q (m + 1) hneg, zQBinom_eq_zero_of_neg q m hneg,
      zQBinom_eq_zero_of_neg q m (by omega)]
    ring
  · simp [zQBinom, QAnalogue.qBinom_zero_right]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
    have h1 : 0 ≤ (k : ℤ) + 1 := by omega
    have h2 : 0 ≤ ((k : ℤ) + 1) - 1 := by omega
    simp only [zQBinom, h1, h2, ↓reduceIte, show ((k : ℤ) + 1).toNat = k + 1 by omega,
      show (((k : ℤ) + 1) - 1).toNat = k by omega]
    rw [QAnalogue.qBinom_succ_succ, ← zpow_natCast q (k + 1)]
    congr 2

private lemma zQBinom_zigzag (q : ℂ) {n r : ℕ} (hr : r ≤ n) :
    zQBinom q (2 * n + 1) ((n : ℤ) - 2 * zigzagEquiv r) =
      QAnalogue.qBinom q (2 * n + 1) (n - r) := by
  dsimp [zigzagEquiv]
  split_ifs with hpar
  · simp only [zQBinom, show 0 ≤ (n : ℤ) - 2 * ((r : ℤ) / 2) by omega, ↓reduceIte,
      show ((n : ℤ) - 2 * ((r : ℤ) / 2)).toNat = n - r by omega]
  · rw [← zQBinom_sub_self q (2 * n + 1)]
    simp only [zQBinom, show 0 ≤ ((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) - 2 * -((r : ℤ) / 2 + 1)) by
        omega,
      ↓reduceIte, show (((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) - 2 * -((r : ℤ) / 2 + 1))).toNat =
        n - r by omega]

private lemma finite_support_zQBinom (q : ℂ) (m : ℕ) (r : ℤ) (c : ℤ → ℂ) :
    (Function.support fun k : ℤ ↦ c k * zQBinom q m (r - 2 * k)).Finite := by
  refine (Finset.Icc ((r - (m : ℤ)) / 2 - 1) (r / 2 + 1)).finite_toSet.subset fun k hk ↦ ?_
  have hz : zQBinom q m (r - 2 * k) ≠ 0 := right_ne_zero_of_mul (Function.mem_support.mp hk)
  have hge : 0 ≤ r - 2 * k := by
    by_contra h; exact hz (zQBinom_eq_zero_of_neg q m (not_le.mp h))
  have hle : r - 2 * k ≤ (m : ℤ) := by
    by_contra h; exact hz (zQBinom_eq_zero_of_gt q m (not_le.mp h))
  simp only [Finset.mem_coe, Finset.mem_Icc]; omega

private noncomputable def bilatF (q : ℂ) (m : ℕ) (r : ℤ) : ℂ :=
  ∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * zQBinom q m (r - 2 * k)

private noncomputable def bilatB (q : ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 - k) * zQBinom q (2 * n + 1) ((n : ℤ) - 2 * k)

private lemma bilatF_even_pred (q : ℂ) (n : ℕ) : bilatF q (2 * n) ((n : ℤ) - 1) = 0 := by
  let e : ℤ ≃ ℤ := ⟨fun k ↦ -k - 1, fun k ↦ -k - 1, fun k ↦ by ring, fun k ↦ by ring⟩
  have hneg : bilatF q (2 * n) ((n : ℤ) - 1) = -bilatF q (2 * n) ((n : ℤ) - 1) := by
    rw [neg_eq_neg_one_mul, bilatF, mul_finsum]
    nth_rw 1 [← finsum_comp_equiv e]
    refine finsum_congr fun k ↦ ?_
    dsimp [e]
    rw [neg_one_zpow_neg_sub_one, show (-k - 1) ^ 2 + (-k - 1) = k ^ 2 + k by ring,
      show zQBinom q (2 * n) ((n : ℤ) - 1 - 2 * (-k - 1)) =
        zQBinom q (2 * n) ((n : ℤ) - 1 - 2 * k) by
        rw [← zQBinom_sub_self q (2 * n)]; congr 1; push_cast; ring]
    ring
  have h2 : (2 : ℂ) * bilatF q (2 * n) ((n : ℤ) - 1) = 0 := by
    calc
      (2 : ℂ) * bilatF q (2 * n) ((n : ℤ) - 1)
        = bilatF q (2 * n) ((n : ℤ) - 1) + bilatF q (2 * n) ((n : ℤ) - 1) := by ring
      _ = bilatF q (2 * n) ((n : ℤ) - 1) + -bilatF q (2 * n) ((n : ℤ) - 1) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma bilatB_eq_bilatF (q : ℂ) (n : ℕ) :
    bilatB q n = bilatF q (2 * n + 1) ((n : ℤ) + 1) := by
  rw [bilatB, bilatF, ← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, neg_one_zpow_neg]
  rw [show (-k) ^ 2 - (-k) = k ^ 2 + k by ring,
    show zQBinom q (2 * n + 1) ((n : ℤ) - 2 * (-k)) =
      zQBinom q (2 * n + 1) ((n : ℤ) + 1 - 2 * k) by
      rw [← zQBinom_sub_self q (2 * n + 1)]; congr 1; push_cast; ring]

private lemma bilatF_odd_succ {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    bilatF q (2 * n + 1) ((n : ℤ) + 1) = bilatF q (2 * n) n := by
  rw [bilatF]
  have hsplit :
      (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * zQBinom q (2 * n + 1) ((n : ℤ) + 1 - 2 * k)) =
        (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * q ^ ((n : ℤ) + 1 - 2 * k) *
          zQBinom q (2 * n) ((n : ℤ) + 1 - 2 * k)) +
        bilatF q (2 * n) n := by
    rw [bilatF, ← finsum_add_distrib (finite_support_zQBinom q (2 * n) _ _)
      (finite_support_zQBinom q (2 * n) _ _)]
    refine finsum_congr fun k ↦ ?_
    rw [zQBinom_succ, show (n : ℤ) + 1 - 2 * k - 1 = (n : ℤ) - 2 * k by ring]; ring
  have hfirst :
      (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * q ^ ((n : ℤ) + 1 - 2 * k) *
          zQBinom q (2 * n) ((n : ℤ) + 1 - 2 * k)) =
        -(q ^ ((n : ℤ) + 1)) * bilatF q (2 * n) ((n : ℤ) - 1) := by
    rw [bilatF, mul_finsum, ← finsum_comp_equiv (Equiv.addRight (1 : ℤ))]
    refine finsum_congr fun k ↦ ?_
    simp only [Equiv.coe_addRight, neg_one_zpow_add_one]
    have hexp : q ^ ((k + 1) ^ 2 + (k + 1)) * q ^ ((n : ℤ) + 1 - 2 * (k + 1)) =
        q ^ ((n : ℤ) + 1) * q ^ (k ^ 2 + k) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    rw [mul_assoc (-((-1 : ℂ) ^ k)), hexp,
      show (n : ℤ) + 1 - 2 * (k + 1) = (n : ℤ) - 1 - 2 * k by ring]
    ring
  rw [hsplit, hfirst, bilatF_even_pred, mul_zero, zero_add]

private lemma bilatF_odd {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    bilatF q (2 * n + 1) n = q ^ n * bilatF q (2 * n) n := by
  rw [bilatF]
  have hsplit :
      (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * zQBinom q (2 * n + 1) ((n : ℤ) - 2 * k)) =
        (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * q ^ ((n : ℤ) - 2 * k) *
          zQBinom q (2 * n) ((n : ℤ) - 2 * k)) +
        bilatF q (2 * n) ((n : ℤ) - 1) := by
    rw [bilatF, ← finsum_add_distrib (finite_support_zQBinom q (2 * n) _ _)
      (finite_support_zQBinom q (2 * n) _ _)]
    refine finsum_congr fun k ↦ ?_
    rw [zQBinom_succ, show (n : ℤ) - 2 * k - 1 = (n : ℤ) - 1 - 2 * k by ring]; ring
  have hfirst :
      (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * q ^ ((n : ℤ) - 2 * k) *
          zQBinom q (2 * n) ((n : ℤ) - 2 * k)) = q ^ n * bilatF q (2 * n) n := by
    rw [bilatF, mul_finsum, ← finsum_comp_equiv (Equiv.neg ℤ)]
    refine finsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, neg_one_zpow_neg]
    have hexp : q ^ ((-k) ^ 2 + (-k)) * q ^ ((n : ℤ) - 2 * (-k)) = q ^ n * q ^ (k ^ 2 + k) := by
      rw [← zpow_natCast q n, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have hsym : zQBinom q (2 * n) ((n : ℤ) - 2 * (-k)) = zQBinom q (2 * n) ((n : ℤ) - 2 * k) := by
      rw [← zQBinom_sub_self q (2 * n)]; congr 1; push_cast; ring
    rw [hsym, mul_assoc ((-1 : ℂ) ^ k), hexp]; ring
  rw [hsplit, hfirst, bilatF_even_pred, add_zero]

private lemma bilatF_even_succ {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    bilatF q (2 * (n + 1)) ((n + 1 : ℕ) : ℤ) = (1 + q ^ (n + 1)) * bilatF q (2 * n + 1) n := by
  rw [bilatF, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  have hsplit :
      (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) *
          zQBinom q ((2 * n + 1) + 1) (((n + 1 : ℕ) : ℤ) - 2 * k)) =
        (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * q ^ (((n + 1 : ℕ) : ℤ) - 2 * k) *
          zQBinom q (2 * n + 1) (((n + 1 : ℕ) : ℤ) - 2 * k)) +
        bilatF q (2 * n + 1) n := by
    rw [bilatF, ← finsum_add_distrib (finite_support_zQBinom q (2 * n + 1) _ _)
      (finite_support_zQBinom q (2 * n + 1) _ _)]
    refine finsum_congr fun k ↦ ?_
    rw [zQBinom_succ, show ((n + 1 : ℕ) : ℤ) - 2 * k - 1 = (n : ℤ) - 2 * k by push_cast; ring]
    ring
  have hfirst :
      (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + k) * q ^ (((n + 1 : ℕ) : ℤ) - 2 * k) *
          zQBinom q (2 * n + 1) (((n + 1 : ℕ) : ℤ) - 2 * k)) =
        q ^ (n + 1) * bilatF q (2 * n + 1) n := by
    rw [bilatF, mul_finsum, ← finsum_comp_equiv (Equiv.neg ℤ)]
    refine finsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, neg_one_zpow_neg]
    have hexp : q ^ ((-k) ^ 2 + (-k)) * q ^ (((n + 1 : ℕ) : ℤ) - 2 * (-k)) =
        q ^ (n + 1) * q ^ (k ^ 2 + k) := by
      rw [← zpow_natCast q (n + 1), ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hsym : zQBinom q (2 * n + 1) (((n + 1 : ℕ) : ℤ) - 2 * (-k)) =
        zQBinom q (2 * n + 1) ((n : ℤ) - 2 * k) := by
      rw [← zQBinom_sub_self q (2 * n + 1)]; congr 1; push_cast; ring
    rw [hsym, mul_assoc ((-1 : ℂ) ^ k), hexp]; ring
  rw [hsplit, hfirst]; ring

private lemma bilatF_even_eq {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    bilatF q (2 * n) n = TauCeti.qPochhammer (-q) q n * q ^ (n * (n - 1) / 2) := by
  induction n with
  | zero =>
    rw [bilatF, finsum_eq_single _ (0 : ℤ)]
    · simp [zQBinom]
    · intro k hk
      by_cases hpos : 0 < k
      · rw [zQBinom_eq_zero_of_neg q 0 (by omega), mul_zero]
      · rw [zQBinom_eq_zero_of_gt q 0 (by omega), mul_zero]
  | succ n ih =>
    rw [bilatF_even_succ hq0 n, bilatF_odd hq0 n, ih, TauCeti.qPochhammer_succ,
      show 1 - -q * q ^ n = 1 + q ^ (n + 1) by rw [pow_succ']; ring,
      Nat.add_sub_cancel, mul_comm (n + 1) n, ← tri_pred_add n, pow_add]
    ring

private noncomputable def slater4446Alpha (s : ℤ) (q : ℂ) (r : ℕ) : ℂ :=
  (1 - q)⁻¹ * ((-1 : ℂ) ^ zigzagEquiv r * q ^ ((zigzagEquiv r) ^ 2 + s * zigzagEquiv r))

private lemma bailey_qBinom_factor {q : ℂ} (hq : ‖q‖ < 1) {n r : ℕ} (hr : r ≤ n) :
    (TauCeti.qPochhammer (q * q) q (n + r) * TauCeti.qPochhammer q q (n - r))⁻¹ =
      QAnalogue.qBinom q (2 * n + 1) (n - r) / TauCeti.qPochhammer (q ^ 2) q (2 * n) := by
  have h1q : 1 - q ≠ 0 := by
    simpa only [TauCeti.qPochhammer_one] using
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq 1
  have hq2n : TauCeti.qPochhammer (q ^ 2) q (2 * n) ≠ 0 := by
    have := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * n + 1)
    rw [TauCeti.qPochhammer_succ_left, ← sq] at this; exact right_ne_zero_of_mul this
  have hqnr : TauCeti.qPochhammer (q * q) q (n + r) ≠ 0 := by
    have := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + r + 1)
    rw [TauCeti.qPochhammer_succ_left] at this; exact right_ne_zero_of_mul this
  have hqsub : TauCeti.qPochhammer q q (n - r) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - r)
  have hqb := qBinom_mul_qPochhammer q (n := 2 * n + 1) (k := n - r) (by omega)
  rw [show 2 * n + 1 - (n - r) = n + r + 1 by omega,
    TauCeti.qPochhammer_succ_left q q (n + r),
    TauCeti.qPochhammer_succ_left q q (2 * n), ← sq] at hqb
  have hqb' : QAnalogue.qBinom q (2 * n + 1) (n - r) *
      (TauCeti.qPochhammer q q (n - r) * TauCeti.qPochhammer (q * q) q (n + r)) =
      TauCeti.qPochhammer (q ^ 2) q (2 * n) :=
    mul_left_cancel₀ h1q (by rw [← hqb, sq]; ring)
  rw [eq_div_iff hq2n, ← hqb']
  rw [← sq] at hqnr ⊢
  field_simp [hqnr, hqsub]

private lemma qPochhammer_neg_div_sq {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q)⁻¹ * (TauCeti.qPochhammer (-q) q n / TauCeti.qPochhammer (q ^ 2) q (2 * n)) =
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))⁻¹ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have h1q : 1 - q ≠ 0 := by
    simpa only [TauCeti.qPochhammer_one] using
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq 1
  have hq2n : TauCeti.qPochhammer (q ^ 2) q (2 * n) ≠ 0 := by
    have := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * n + 1)
    rw [TauCeti.qPochhammer_succ_left, ← sq] at this; exact right_ne_zero_of_mul this
  have hqn : TauCeti.qPochhammer q q n ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hqodd : TauCeti.qPochhammer q (q ^ 2) (n + 1) ≠ 0 :=
    QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq) (n + 1)
  have hodd := qPochhammer_odd_split q n
  rw [TauCeti.qPochhammer_succ_left q q (2 * n), ← sq] at hodd
  field_simp [h1q, hq2n, hqn, hqodd]; rw [hodd]; ring

private lemma bilat_sum_eq_range (q : ℂ) (n : ℕ) (c : ℤ → ℂ) :
    (∑ᶠ k : ℤ, c k * zQBinom q (2 * n + 1) ((n : ℤ) - 2 * k)) =
      ∑ r ∈ Finset.range (n + 1), c (zigzagEquiv r) * QAnalogue.qBinom q (2 * n + 1) (n - r) := by
  rw [← finsum_comp_equiv zigzagEquiv,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      rw [zQBinom_zigzag q (Nat.le_of_lt_succ (Finset.mem_range.mp hr))]
  · intro r hr
    have hz : zQBinom q (2 * n + 1) ((n : ℤ) - 2 * zigzagEquiv r) ≠ 0 :=
      right_ne_zero_of_mul (Function.mem_support.mp hr)
    have hge : 0 ≤ (n : ℤ) - 2 * zigzagEquiv r := by
      by_contra h; exact hz (zQBinom_eq_zero_of_neg q (2 * n + 1) (not_le.mp h))
    have hle : (n : ℤ) - 2 * zigzagEquiv r ≤ 2 * (n : ℤ) + 1 := by
      by_contra h
      exact hz (zQBinom_eq_zero_of_gt q (2 * n + 1) (by push_cast; linarith [not_le.mp h]))
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((zigzagEquiv_range_iff n r).mp ⟨hge, hle⟩)))

private lemma slater4446_sum_reduction {q : ℂ} (hq : ‖q‖ < 1) (s : ℤ) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1),
        slater4446Alpha s q r /
          (TauCeti.qPochhammer (q * q) q (n + r) * TauCeti.qPochhammer q q (n - r))) =
      (1 - q)⁻¹ * ((∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + s * k) *
        zQBinom q (2 * n + 1) ((n : ℤ) - 2 * k)) / TauCeti.qPochhammer (q ^ 2) q (2 * n)) := by
  rw [bilat_sum_eq_range, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [div_eq_mul_inv (slater4446Alpha s q r),
    bailey_qBinom_factor hq (Nat.le_of_lt_succ (Finset.mem_range.mp hr)), slater4446Alpha]
  ring

private lemma isBaileyPair_slater44 {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    QCalculus.IsBaileyPair q q (slater4446Alpha 1 q)
      (fun n ↦ q ^ (n * (n + 1) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) := by
  rw [QCalculus.isBaileyPair_iff]
  intro n
  rw [slater4446_sum_reduction hq 1 n,
    show (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + 1 * k) *
        zQBinom q (2 * n + 1) ((n : ℤ) - 2 * k)) = bilatF q (2 * n + 1) n by
      rw [bilatF]; exact finsum_congr fun k ↦ by rw [one_mul],
    bilatF_odd hq0 n, bilatF_even_eq hq0 n, div_eq_mul_inv, ← qPochhammer_neg_div_sq hq n,
    ← tri_pred_add n, pow_add]
  ring

private lemma isBaileyPair_slater46 {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    QCalculus.IsBaileyPair q q (slater4446Alpha (-1) q)
      (fun n ↦ q ^ (n * (n - 1) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) := by
  rw [QCalculus.isBaileyPair_iff]
  intro n
  rw [slater4446_sum_reduction hq (-1) n,
    show (∑ᶠ k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2 + -1 * k) *
        zQBinom q (2 * n + 1) ((n : ℤ) - 2 * k)) = bilatB q n by
      rw [bilatB]; exact finsum_congr fun k ↦ by rw [show k ^ 2 + -1 * k = k ^ 2 - k by ring],
    bilatB_eq_bilatF, bilatF_odd_succ hq0 n, bilatF_even_eq hq0 n,
    div_eq_mul_inv, ← qPochhammer_neg_div_sq hq n]
  ring

private lemma summable_slater4446_alpha {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Summable fun r : ℕ ↦ ‖slater4446Alpha s q r‖ * ‖q‖ ^ r * ‖q‖ ^ (r ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖(1 - q)⁻¹‖)
  have hnn : 0 ≤ (zigzagEquiv r) ^ 2 + s * zigzagEquiv r := by
    rcases hs with rfl | rfl <;> nlinarith
  have hqle : ‖q‖ ^ ((zigzagEquiv r) ^ 2 + s * zigzagEquiv r) ≤ 1 := by
    simpa only [zpow_zero] using
      zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hq0) hq.le hnn
  have hα : ‖slater4446Alpha s q r‖ ≤ ‖(1 - q)⁻¹‖ := by
    rw [slater4446Alpha, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      norm_zpow]
    exact mul_le_of_le_one_right (norm_nonneg _) hqle
  have hsq : ‖q‖ ^ (r ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖slater4446Alpha s q r‖ * ‖q‖ ^ r * ‖q‖ ^ (r ^ 2)
      ≤ ‖slater4446Alpha s q r‖ * ‖q‖ ^ r * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ ‖(1 - q)⁻¹‖ * ‖q‖ ^ r := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right hα (by positivity)

private lemma tsum_slater4446_rhs {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {s : ℤ} {d : ℕ} (hsd : (d : ℤ) = 3 - s) (hd : d ≤ 10) :
    (TauCeti.qPochhammerInf (q * q) q)⁻¹ *
        (∑' r : ℕ, q ^ r * q ^ (r ^ 2) * slater4446Alpha s q r) =
      (TauCeti.qPochhammerInf (q ^ d) (q ^ 10) * TauCeti.qPochhammerInf (q ^ (10 - d)) (q ^ 10) *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 10)) / TauCeti.qPochhammerInf q q := by
  have hq10 : ‖q ^ 10‖ < 1 := norm_pow_lt_one hq (by decide)
  have hpull :
      (∑' r : ℕ, q ^ r * q ^ (r ^ 2) * slater4446Alpha s q r) =
        (1 - q)⁻¹ * ∑' r : ℕ, q ^ r * q ^ (r ^ 2) *
          ((-1 : ℂ) ^ zigzagEquiv r * q ^ ((zigzagEquiv r) ^ 2 + s * zigzagEquiv r)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun r ↦ by rw [slater4446Alpha]; ring
  rw [hpull, ← mul_assoc, ← mul_inv, mul_comm _ (1 - q),
    ← TauCeti.qPochhammerInf_eq_mul_shift hq q]
  have heq_jtp :
      (∑' r : ℕ, q ^ r * q ^ (r ^ 2) *
          ((-1 : ℂ) ^ zigzagEquiv r * q ^ ((zigzagEquiv r) ^ 2 + s * zigzagEquiv r))) =
        ∑' j : ℤ, (-1 : ℂ) ^ j * (q ^ d) ^ j * (q ^ 10) ^ (j * (j - 1) / 2) := by
    let e : ℕ ≃ ℤ := zigzagEquiv.trans (Equiv.neg ℤ)
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun r ↦ ?_
    simp only [e, Equiv.trans_apply, Equiv.neg_apply]
    set k : ℤ := zigzagEquiv r
    have hsq : (r : ℤ) ^ 2 + (r : ℤ) = 4 * k ^ 2 + 2 * k := zigzagEquiv_sq_add r
    have hdiv := two_mul_int_tri_pred (-k)
    rw [neg_one_zpow_neg]
    have hpow : q ^ r * q ^ (r ^ 2) * q ^ (k ^ 2 + s * k) =
        (q ^ d) ^ (-k) * (q ^ 10) ^ ((-k) * (-k - 1) / 2) := by
      rw [← zpow_natCast q r, ← zpow_natCast q (r ^ 2), ← zpow_natCast q d, ← zpow_natCast q 10,
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1; push_cast; nlinarith
    calc
      q ^ r * q ^ (r ^ 2) * ((-1 : ℂ) ^ k * q ^ (k ^ 2 + s * k))
        = (-1 : ℂ) ^ k * (q ^ r * q ^ (r ^ 2) * q ^ (k ^ 2 + s * k)) := by ring
      _ = _ := by rw [hpow]; ring
  have hdiv10 : q ^ 10 / q ^ d = q ^ (10 - d) := by
    rw [div_eq_iff (pow_ne_zero d hq0), ← pow_add, Nat.sub_add_cancel hd]
  rw [heq_jtp, ← jacobi_triple_product hq10 (pow_ne_zero d hq0), hdiv10, div_eq_mul_inv]
  ring

private lemma slater44_exp (n : ℕ) : n + n ^ 2 + n * (n + 1) / 2 = (3 * n ^ 2 + 3 * n) / 2 := by
  have h1 := two_mul_tri_succ n
  have h2 : 2 ∣ 3 * n ^ 2 + 3 * n := by
    rw [show 3 * n ^ 2 + 3 * n = 3 * (n * (n + 1)) by ring]
    exact dvd_mul_of_dvd_right (Nat.even_mul_succ_self n).two_dvd 3
  have h3 := Nat.mul_div_cancel' h2
  nlinarith

private lemma slater46_exp (n : ℕ) : n + n ^ 2 + n * (n - 1) / 2 = (3 * n ^ 2 + n) / 2 := by
  have h1 := two_mul_tri_pred n
  have h2 : 2 ∣ 3 * n ^ 2 + n := by
    rw [show 3 * n ^ 2 + n = n * (n + 1) + 2 * n ^ 2 by ring]
    exact dvd_add (Nat.even_mul_succ_self n).two_dvd (dvd_mul_right 2 _)
  have h3 := Nat.mul_div_cancel' h2
  cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel] at h1 ⊢; nlinarith

/-- Summability of the series in Appendix A, Lemma 7 (`\eqref{eq:S44}`). -/
theorem summable_slater_44 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      q ^ ((3 * n ^ 2 + 3 * n) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    have hpos : (3 * n ^ 2 + 3 * n) / 2 ≠ 0 := by
      cases n with | zero => exact absurd rfl hn0 | succ k =>
        have : 6 ≤ 3 * (k + 1) ^ 2 + 3 * (k + 1) := by nlinarith
        omega
    simp [zero_pow hpos]
  · have hq2 : ‖q * q‖ < 1 := by rw [← sq]; exact norm_pow_lt_one hq two_ne_zero
    have haq : TauCeti.qPochhammerInf (q * q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2
    refine (QCalculus.summable_weak_bailey_lemma_lhs (isBaileyPair_slater44 hq hq0) hq haq
      (summable_slater4446_alpha hq hq0 (Or.inl rfl))).congr fun n ↦ ?_
    rw [← mul_div_assoc, ← pow_add, ← pow_add, slater44_exp]

/-- Appendix A, Lemma 7 (`\eqref{eq:S44}`, Slater (44)):
$\sum_{n \ge 0} \frac{q^{(3n^2 + 3n)/2}}{(q; q)_n (q; q^2)_{n + 1}} =
\frac{(q^2, q^8, q^{10}; q^{10})_\infty}{(q; q)_\infty}$ for $\lVert q \rVert < 1$. -/
theorem slater_44 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ ((3 * n ^ 2 + 3 * n) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 10) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 10) *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 10)) / TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hpos : (3 * n ^ 2 + 3 * n) / 2 ≠ 0 := by
        cases n with | zero => exact absurd rfl hn | succ k =>
          have : 6 ≤ 3 * (k + 1) ^ 2 + 3 * (k + 1) := by nlinarith
          omega
      simp [zero_pow hpos]
  · have hq2 : ‖q * q‖ < 1 := by rw [← sq]; exact norm_pow_lt_one hq two_ne_zero
    have haq : TauCeti.qPochhammerInf (q * q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2
    have hwb := QCalculus.tsum_weak_bailey_lemma (isBaileyPair_slater44 hq hq0) hq haq
      (summable_slater4446_alpha hq hq0 (Or.inl rfl))
    have hlhs :
        (∑' n : ℕ, q ^ ((3 * n ^ 2 + 3 * n) / 2) /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) =
          ∑' n : ℕ, q ^ n * q ^ (n ^ 2) * (q ^ (n * (n + 1) / 2) /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) :=
      tsum_congr fun n ↦ by rw [← mul_div_assoc, ← pow_add, ← pow_add, slater44_exp]
    rw [hlhs, hwb]
    simpa only [show 10 - 2 = 8 by rfl] using
      tsum_slater4446_rhs hq hq0 (s := 1) (d := 2) (by norm_num) (by decide)

/-- Summability of the series in Appendix A, Lemma 7 (`\eqref{eq:S46}`). -/
theorem summable_slater_46 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      q ^ ((3 * n ^ 2 + n) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    have hpos : (3 * n ^ 2 + n) / 2 ≠ 0 := by
      cases n with | zero => exact absurd rfl hn0 | succ k =>
        have : 4 ≤ 3 * (k + 1) ^ 2 + (k + 1) := by nlinarith
        omega
    simp [zero_pow hpos]
  · have hq2 : ‖q * q‖ < 1 := by rw [← sq]; exact norm_pow_lt_one hq two_ne_zero
    have haq : TauCeti.qPochhammerInf (q * q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2
    refine (QCalculus.summable_weak_bailey_lemma_lhs (isBaileyPair_slater46 hq hq0) hq haq
      (summable_slater4446_alpha hq hq0 (Or.inr rfl))).congr fun n ↦ ?_
    rw [← mul_div_assoc, ← pow_add, ← pow_add, slater46_exp]

/-- Appendix A, Lemma 7 (`\eqref{eq:S46}`, Rogers / Slater (46)):
$\sum_{n \ge 0} \frac{q^{(3n^2 + n)/2}}{(q; q)_n (q; q^2)_{n + 1}} =
\frac{(q^4, q^6, q^{10}; q^{10})_\infty}{(q; q)_\infty}$ for $\lVert q \rVert < 1$. -/
theorem slater_46 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ ((3 * n ^ 2 + n) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 10) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 10) *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 10)) / TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hpos : (3 * n ^ 2 + n) / 2 ≠ 0 := by
        cases n with | zero => exact absurd rfl hn | succ k =>
          have : 4 ≤ 3 * (k + 1) ^ 2 + (k + 1) := by nlinarith
          omega
      simp [zero_pow hpos]
  · have hq2 : ‖q * q‖ < 1 := by rw [← sq]; exact norm_pow_lt_one hq two_ne_zero
    have haq : TauCeti.qPochhammerInf (q * q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2
    have hwb := QCalculus.tsum_weak_bailey_lemma (isBaileyPair_slater46 hq hq0) hq haq
      (summable_slater4446_alpha hq hq0 (Or.inr rfl))
    have hlhs :
        (∑' n : ℕ, q ^ ((3 * n ^ 2 + n) / 2) /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) =
          ∑' n : ℕ, q ^ n * q ^ (n ^ 2) * (q ^ (n * (n - 1) / 2) /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) :=
      tsum_congr fun n ↦ by rw [← mul_div_assoc, ← pow_add, ← pow_add, slater46_exp]
    rw [hlhs, hwb]
    simpa only [show 10 - 4 = 6 by rfl] using
      tsum_slater4446_rhs hq hq0 (s := -1) (d := 4) (by norm_num) (by decide)

end Slater44And46

end Papers.arxiv_2403_03464
