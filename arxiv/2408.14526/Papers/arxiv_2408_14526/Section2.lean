module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. C. Dorlas, "A Determinantal Identity",
   arXiv:2408.14526, https://arxiv.org/abs/2408.14526. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2408_14526.Defs

/-!
# Section 2 Lemmas for Determinantal Identity

This module formalizes the determinantal lemmas and corollaries from the Lemmas section of
T. C. Dorlas, *A Determinantal Identity* (`arXiv:2408.14526`, lines 568--875):

1. **Vandermonde last-column vanishing and sign identities**: vanishing of
   `vandermondeLastCol a (fun i ↦ a i ^ l * esymmExcept a i k)` for `k + l ≤ n - 2` and for
   `n ≤ k + l` (`1 ≤ k`, `1 ≤ l ≤ n - 1`), and signed Vandermonde reduction at `l = n - 1 - k`.
2. **Product last-column Vandermonde evaluation**: evaluation of
   `vandermondeLastCol a (fun i ↦ (a i - 1) * ∏ j ∈ Finset.univ.erase i, (a i * a j - 1))`.
3. **Vandermonde first-column elementary-symmetric identities**: identification of
   `vandermondeFirstCol (fun i ↦ esymmExcept a i k) a` and `esymmTotal a k * subsetVandermonde a`
   with generalized power-matrix determinants missing the exponent `n - k`.
4. **Generalized first-column step expansion**: expansion of
   `colPowFirstCol (fun i ↦ esymmExcept a i k) a m` and `esymmTotal a k * (powMatrix a m).det`
   as sums over strictly monotone unit-incremented exponent tuples.

## Main declarations

* `Papers.arxiv_2408_14526.det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le`
* `Papers.arxiv_2408_14526.det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add`
* `Papers.arxiv_2408_14526.det_vandermondeLastCol_esymmExcept_eq_neg_one_pow`
* `Papers.arxiv_2408_14526.det_vandermondeLastCol_sub_one_mul_prod`
* `Papers.arxiv_2408_14526.det_vandermondeFirstCol_esymmExcept`
* `Papers.arxiv_2408_14526.esymmTotal_mul_subsetVandermonde`
* `Papers.arxiv_2408_14526.det_colPowFirstCol_esymmExcept_succ`
* `Papers.arxiv_2408_14526.det_colPowFirstCol_esymmExcept`
* `Papers.arxiv_2408_14526.det_colPowFirstCol_esymmExcept_colPow`
* `Papers.arxiv_2408_14526.esymmTotal_mul_powMatrix`
* `Papers.arxiv_2408_14526.esymmTotal_mul_powMatrix_cons_zero`

## Source correspondence

* Source section of `arXiv:2408.14526` (`main.tex`, lines 568--875):
  - First vanishing lemma (`k + l ≤ n - 2`) ->
    `det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le`
  - Second vanishing lemma (`n ≤ k + l`) ->
    `det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add`
  - Signed reduction lemma (`l = n - 1 - k`) ->
    `det_vandermondeLastCol_esymmExcept_eq_neg_one_pow`
  - Product last-column Vandermonde lemma -> `det_vandermondeLastCol_sub_one_mul_prod`
  - First-column elementary-symmetric Vandermonde lemma and corollary ->
    `det_vandermondeFirstCol_esymmExcept`, `esymmTotal_mul_subsetVandermonde`
  - Generalized first-column exponent-step lemma and corollary ->
    `det_colPowFirstCol_esymmExcept_succ`, `det_colPowFirstCol_esymmExcept`,
    `det_colPowFirstCol_esymmExcept_colPow`, `esymmTotal_mul_powMatrix`,
    `esymmTotal_mul_powMatrix_cons_zero`

## Formalization Notes

* In `arXiv:2408.14526` (`main.tex`, line 644), the `n`-th row of
  the matrix on the left-hand side of the `(a_i - 1) ∏_{j ≠ i} (a_i a_j - 1)` determinant identity
  prints a summation symbol $\sum_{j=1}^{n-1} (a_j a_n - 1)$ in place of the product
  $\prod_{j=1}^{n-1} (a_j a_n - 1)$ appearing in the earlier rows and used in the proof.
-/

public section

namespace Papers.arxiv_2408_14526

open Finset

/-! ### 1. Last-column Vandermonde vanishing, sign reduction, and product identity -/

section LastCol

/-- Vanishing of `vandermondeLastCol a (fun i ↦ a i ^ l * esymmExcept a i k)` when
`k + l ≤ n - 2` and `2 ≤ n`. -/
theorem det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le {n k l : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (hkl : k + l ≤ n - 2) (a : Fin n → R) :
    (vandermondeLastCol a (fun i ↦ a i ^ l * esymmExcept a i k)).det = 0 := by
  induction k generalizing l with
  | zero =>
    refine det_vandermondeLastCol_eq_zero_of_col_mul a _ (1 : R) (r := l) (by omega) fun i ↦ ?_
    simp [esymmExcept_zero]
  | succ k ih =>
    have hsub : (fun i ↦ a i ^ l * esymmExcept a i (k + 1)) =
        (fun i ↦ esymmTotal a (k + 1) * a i ^ l) -
          (fun i ↦ a i ^ (l + 1) * esymmExcept a i k) := by
      ext i
      have hes : esymmExcept a i (k + 1) = esymmTotal a (k + 1) - a i * esymmExcept a i k :=
        eq_sub_of_add_eq' (esymmTotal_succ_eq_mul_add a i k).symm
      dsimp only [Pi.sub_apply]
      rw [hes]
      ring
    rw [hsub, det_vandermondeLastCol_sub (by omega)]
    have h1 : (vandermondeLastCol a (fun i ↦ esymmTotal a (k + 1) * a i ^ l)).det = 0 :=
      det_vandermondeLastCol_eq_zero_of_col_mul a _ (esymmTotal a (k + 1)) (r := l) (by omega)
        fun _ ↦ rfl
    have h2 : (vandermondeLastCol a (fun i ↦ a i ^ (l + 1) * esymmExcept a i k)).det = 0 :=
      ih (by omega)
    rw [h1, h2, sub_zero]

private theorem det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add_aux {n : ℕ} {R : Type*}
    [CommRing R] (hn : 2 ≤ n) :
    ∀ d k l : ℕ, d = n - 1 - k → 1 ≤ k → 1 ≤ l → l ≤ n - 1 → n ≤ k + l → k ≤ n - 1 →
      ∀ a : Fin n → R,
        (vandermondeLastCol a (fun i ↦ a i ^ l * esymmExcept a i k)).det = 0 := by
  intro d
  induction d with
  | zero =>
    intro k l hd hk hl hln hkl hkn a
    have hkeq : k = n - 1 := by omega
    subst hkeq
    refine det_vandermondeLastCol_eq_zero_of_col_mul a _ (∏ j : Fin n, a j) (r := l - 1)
      (by omega) fun i ↦ ?_
    rw [esymmExcept_pred_card]
    have hpow : a i ^ l = a i ^ (l - 1) * a i := by
      conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ]
    rw [hpow, mul_assoc, Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i), mul_comm]
  | succ d ih =>
    intro k l hd hk hl hln hkl hkn a
    have hk_lt : k < n - 1 := by omega
    have hl2 : 2 ≤ l := by omega
    have hsub : (fun i ↦ a i ^ l * esymmExcept a i k) =
        (fun i ↦ esymmTotal a (k + 1) * a i ^ (l - 1)) -
          (fun i ↦ a i ^ (l - 1) * esymmExcept a i (k + 1)) := by
      ext i
      have hpow : a i ^ l = a i ^ (l - 1) * a i := by
        conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ]
      have hes : a i * esymmExcept a i k = esymmTotal a (k + 1) - esymmExcept a i (k + 1) :=
        eq_sub_of_add_eq (esymmTotal_succ_eq_mul_add a i k).symm
      dsimp only [Pi.sub_apply]
      calc
        a i ^ l * esymmExcept a i k = a i ^ (l - 1) * (a i * esymmExcept a i k) := by
          rw [hpow, mul_assoc]
        _ = a i ^ (l - 1) * (esymmTotal a (k + 1) - esymmExcept a i (k + 1)) := by rw [hes]
        _ = esymmTotal a (k + 1) * a i ^ (l - 1) - a i ^ (l - 1) * esymmExcept a i (k + 1) := by
          ring
    rw [hsub, det_vandermondeLastCol_sub (by omega)]
    have h1 : (vandermondeLastCol a (fun i ↦ esymmTotal a (k + 1) * a i ^ (l - 1))).det = 0 :=
      det_vandermondeLastCol_eq_zero_of_col_mul a _ (esymmTotal a (k + 1)) (r := l - 1)
        (by omega) fun _ ↦ rfl
    have h2 : (vandermondeLastCol a (fun i ↦ a i ^ (l - 1) * esymmExcept a i (k + 1))).det = 0 :=
      ih (k + 1) (l - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a
    rw [h1, h2, sub_zero]

/-- Vanishing of `vandermondeLastCol a (fun i ↦ a i ^ l * esymmExcept a i k)` when `1 ≤ k`,
`1 ≤ l ≤ n - 1`, `n ≤ k + l`, and `2 ≤ n`. -/
theorem det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add {n k l : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hl : 1 ≤ l) (hln : l ≤ n - 1) (hkl : n ≤ k + l)
    (a : Fin n → R) :
    (vandermondeLastCol a (fun i ↦ a i ^ l * esymmExcept a i k)).det = 0 := by
  by_cases hkn : n - 1 < k
  · refine Matrix.det_eq_zero_of_column_eq_zero ⟨n - 1, by omega⟩ fun i ↦ ?_
    have hlast : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by dsimp only; omega
    rw [vandermondeLastCol_apply_last _ _ _ hlast, esymmExcept_eq_zero_of_lt a i hkn, mul_zero]
  · rw [not_lt] at hkn
    exact det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add_aux hn (n - 1 - k) k l rfl
      hk hl hln hkl hkn a

/-- Signed reduction of `vandermondeLastCol a (fun i ↦ a i ^ (n - 1 - k) * esymmExcept a i k)` to
`(-1) ^ k * subsetVandermonde a Finset.univ` for `2 ≤ n` and `k ≤ n - 2`. -/
theorem det_vandermondeLastCol_esymmExcept_eq_neg_one_pow {n k : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (hk : k ≤ n - 2) (a : Fin n → R) :
    (vandermondeLastCol a (fun i ↦ a i ^ (n - 1 - k) * esymmExcept a i k)).det =
      (-1 : R) ^ k * subsetVandermonde a Finset.univ := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, esymmExcept_zero, mul_one, pow_zero, one_mul]
    exact det_vandermondeLastCol_pow_last a _ fun _ ↦ rfl
  | succ k ih =>
    have hsub : (fun i ↦ a i ^ (n - 1 - (k + 1)) * esymmExcept a i (k + 1)) =
        (fun i ↦ esymmTotal a (k + 1) * a i ^ (n - 1 - (k + 1))) -
          (fun i ↦ a i ^ (n - 1 - k) * esymmExcept a i k) := by
      ext i
      have hes : esymmExcept a i (k + 1) = esymmTotal a (k + 1) - a i * esymmExcept a i k :=
        eq_sub_of_add_eq' (esymmTotal_succ_eq_mul_add a i k).symm
      have hpow : a i ^ (n - 1 - (k + 1)) * a i = a i ^ (n - 1 - k) := by
        rw [← pow_succ]; congr 1; omega
      dsimp only [Pi.sub_apply]
      calc
        a i ^ (n - 1 - (k + 1)) * esymmExcept a i (k + 1)
            = a i ^ (n - 1 - (k + 1)) * (esymmTotal a (k + 1) - a i * esymmExcept a i k) := by
              rw [hes]
        _ = esymmTotal a (k + 1) * a i ^ (n - 1 - (k + 1)) -
              (a i ^ (n - 1 - (k + 1)) * a i) * esymmExcept a i k := by ring
        _ = esymmTotal a (k + 1) * a i ^ (n - 1 - (k + 1)) -
              a i ^ (n - 1 - k) * esymmExcept a i k := by rw [hpow]
    rw [hsub, det_vandermondeLastCol_sub (by omega)]
    have h1 :
        (vandermondeLastCol a (fun i ↦ esymmTotal a (k + 1) * a i ^ (n - 1 - (k + 1)))).det = 0 :=
      det_vandermondeLastCol_eq_zero_of_col_mul a _ (esymmTotal a (k + 1))
        (r := n - 1 - (k + 1)) (by omega) fun _ ↦ rfl
    rw [h1, zero_sub, ih (by omega), pow_succ']
    ring

private theorem prod_mul_sub_one {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : R) (a : ι → R) :
    ∏ j ∈ s, (x * a j - 1) =
      ∑ k ∈ Finset.range (s.card + 1),
        (-1 : R) ^ (s.card - k) * x ^ k * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, a j := by
  classical
  have hexp : ∏ j ∈ s, (x * a j - 1) =
      ∑ t ∈ s.powerset, (-1 : R) ^ (s.card - t.card) * x ^ t.card * ∏ j ∈ t, a j := by
    calc
      ∏ j ∈ s, (x * a j - 1) = ∏ j ∈ s, (x * a j + (-1 : R)) := by
        refine Finset.prod_congr rfl fun j _ ↦ sub_eq_add_neg _ _
      _ = ∑ t ∈ s.powerset, (∏ j ∈ t, x * a j) * ∏ _j ∈ s \ t, (-1 : R) := Finset.prod_add _ _ _
      _ = ∑ t ∈ s.powerset, (-1 : R) ^ (s.card - t.card) * x ^ t.card * ∏ j ∈ t, a j := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hts : t ⊆ s := Finset.mem_powerset.1 ht
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_sdiff_of_subset hts]
        ring
  rw [hexp, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (s.card + 1))
    (fun t ht ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card
      (Finset.mem_powerset.1 ht))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : s.powerset.filter (fun t ↦ t.card = k) = s.powersetCard k := by
    ext t; simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [(Finset.mem_powersetCard.1 ht).2]

private theorem prod_erase_mul_sub_one {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (a : Fin n → R) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, (a i * a j - 1) =
      ∑ k ∈ Finset.range n, (-1 : R) ^ (n - 1 - k) * a i ^ k * esymmExcept a i k := by
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [prod_mul_sub_one, hcard, Nat.sub_add_cancel hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [esymmExcept_def]

/-- Product last-column Vandermonde evaluation for `1 ≤ n`. -/
theorem det_vandermondeLastCol_sub_one_mul_prod {n : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) (a : Fin n → R) :
    (vandermondeLastCol a
      (fun i ↦ (a i - 1) * ∏ j ∈ Finset.univ.erase i, (a i * a j - 1))).det =
      (∏ i : Fin n, a i - 1) * subsetVandermonde a Finset.univ := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [Matrix.det_unique, subsetVandermonde_univ, Matrix.det_unique]
    have hlast : ((default : Fin 1) : ℕ) + 1 = 1 := by simp
    rw [vandermondeLastCol_apply_last _ _ _ hlast, Matrix.vandermonde_apply]
    have herase : Finset.univ.erase (default : Fin 1) = ∅ := by ext j; simp [Subsingleton.elim j 0]
    rw [herase]
    simp [Fin.default_eq_zero]
  · have hn2 : 2 ≤ n := by omega
    have hpos : 0 < n := by omega
    have hsplit :
        (fun i ↦ (a i - 1) * ∏ j ∈ Finset.univ.erase i, (a i * a j - 1)) =
          (∑ k ∈ Finset.range n,
            (-1 : R) ^ (n - 1 - k) • fun i ↦ a i ^ (k + 1) * esymmExcept a i k) -
            (∑ k ∈ Finset.range n,
              (-1 : R) ^ (n - 1 - k) • fun i ↦ a i ^ k * esymmExcept a i k) := by
      ext i
      rw [prod_erase_mul_sub_one hn a i]
      dsimp only [Pi.sub_apply]
      rw [Finset.sum_apply, Finset.sum_apply, sub_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
      · rw [Pi.smul_apply, smul_eq_mul, pow_succ']; ring
      · rw [Pi.smul_apply, smul_eq_mul, one_mul]; ring
    rw [hsplit, det_vandermondeLastCol_sub hpos, det_vandermondeLastCol_sum hpos,
      det_vandermondeLastCol_sum hpos]
    simp_rw [det_vandermondeLastCol_smul hpos]
    have hrange : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have htop :
        (-1 : R) ^ (n - 1 - (n - 1)) *
            (vandermondeLastCol a (fun i ↦ a i ^ (n - 1 + 1) * esymmExcept a i (n - 1))).det =
          (∏ i : Fin n, a i) * subsetVandermonde a Finset.univ := by
      rw [Nat.sub_self, pow_zero, one_mul]
      have hcol : (fun i ↦ a i ^ (n - 1 + 1) * esymmExcept a i (n - 1)) =
          (∏ j : Fin n, a j) • fun i ↦ a i ^ (n - 1) := by
        ext i; dsimp only [Pi.smul_apply]
        rw [smul_eq_mul, esymmExcept_pred_card, pow_succ, mul_assoc,
          Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i), mul_comm]
      rw [hcol, det_vandermondeLastCol_smul hpos,
        det_vandermondeLastCol_pow_last a _ fun _ ↦ rfl]
    conv_lhs => enter [1, 1]; rw [hrange]
    conv_lhs => enter [1]; rw [Finset.sum_range_succ, htop]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have h1_single :
          ∑ k ∈ Finset.range (2 * m - 1),
              (-1 : R) ^ (2 * m - 1 - k) *
                (vandermondeLastCol a (fun i ↦ a i ^ (k + 1) * esymmExcept a i k)).det =
            -subsetVandermonde a Finset.univ := by
        rw [Finset.sum_eq_single (m - 1)]
        · have heq : 2 * m - 1 - (m - 1) = m - 1 + 1 := by omega
          have hL3 := det_vandermondeLastCol_esymmExcept_eq_neg_one_pow hn2 (k := m - 1)
            (by omega) a
          rw [heq] at hL3
          rw [hL3, ← mul_assoc, ← pow_add,
            show 2 * m - 1 - (m - 1) + (m - 1) = 2 * m - 1 by omega,
            Odd.neg_one_pow ⟨m - 1, by omega⟩, neg_one_mul]
        · intro k hk hne
          rw [Finset.mem_range] at hk
          rcases lt_trichotomy k (m - 1) with hlt | heq | hgt
          · rw [det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le hn2 (by omega) a, mul_zero]
          · exact absurd heq hne
          · rw [det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add hn2 (by omega) (by omega)
              (by omega) (by omega) a, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
      have h2_zero :
          ∑ k ∈ Finset.range (2 * m),
              (-1 : R) ^ (2 * m - 1 - k) *
                (vandermondeLastCol a (fun i ↦ a i ^ k * esymmExcept a i k)).det = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rcases lt_or_ge k m with hlt | hge
        · rw [det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le hn2 (by omega) a, mul_zero]
        · rw [det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add hn2 (by omega) (by omega)
            (by omega) (by omega) a, mul_zero]
      rw [h1_single, h2_zero, sub_zero]; ring
    · have hm1 : 1 ≤ m := by omega
      have h1_zero :
          ∑ k ∈ Finset.range (2 * m + 1 - 1),
              (-1 : R) ^ (2 * m + 1 - 1 - k) *
                (vandermondeLastCol a (fun i ↦ a i ^ (k + 1) * esymmExcept a i k)).det = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rcases lt_or_ge k m with hlt | hge
        · rw [det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le hn2 (by omega) a, mul_zero]
        · rw [det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add hn2 (by omega) (by omega)
            (by omega) (by omega) a, mul_zero]
      have h2_single :
          ∑ k ∈ Finset.range (2 * m + 1),
              (-1 : R) ^ (2 * m + 1 - 1 - k) *
                (vandermondeLastCol a (fun i ↦ a i ^ k * esymmExcept a i k)).det =
            subsetVandermonde a Finset.univ := by
        rw [Finset.sum_eq_single m]
        · have heq : 2 * m + 1 - 1 - m = m := by omega
          rw [show (2 * m + 1 - 1 - m) = m by omega]
          have hL3 := det_vandermondeLastCol_esymmExcept_eq_neg_one_pow (k := m)
            (n := 2 * m + 1) hn2 (by omega) a
          rw [heq] at hL3
          rw [hL3, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨m, by omega⟩, one_mul]
        · intro k hk hne
          rw [Finset.mem_range] at hk
          rcases lt_trichotomy k m with hlt | heq | hgt
          · rw [det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le hn2 (by omega) a, mul_zero]
          · exact absurd heq hne
          · rw [det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add hn2 (by omega) (by omega)
              (by omega) (by omega) a, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
      rw [h1_zero, h2_single, zero_add]; ring

end LastCol

/-! ### 2. First-column Vandermonde identities -/

section FirstCol

private theorem det_col0_esymmExcept_vandermonde_eq_zero {n k : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (hk : k ≤ n - 2) (a : Fin n → R) :
    (Matrix.of fun i (j : Fin n) ↦
      if j.1 = 0 then esymmExcept a i k else a i ^ (j.1 - 1)).det = 0 := by
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ if hj : j.1 = 0 then ⟨n - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
      invFun := fun j ↦ if hj : j.1 = n - 1 then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩
      left_inv := fun j ↦ by
        have hj := j.isLt
        ext; dsimp only
        by_cases h0 : j.1 = 0
        · simp [h0]
        · have hne : j.1 - 1 ≠ n - 1 := by omega
          simp [h0, hne]; omega
      right_inv := fun j ↦ by
        have hj := j.isLt
        ext; dsimp only
        by_cases hlast : j.1 = n - 1
        · simp [hlast]
        · simp [hlast] }
  have hsub :
      (vandermondeLastCol a (fun i ↦ a i ^ 0 * esymmExcept a i k)).submatrix id σ =
        Matrix.of fun i (j : Fin n) ↦
          if j.1 = 0 then esymmExcept a i k else a i ^ (j.1 - 1) := by
    ext i j
    rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    by_cases hj : j.1 = 0
    · have hσ : σ j = ⟨n - 1, by omega⟩ := by simp [σ, hj]
      have hlast : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by dsimp only; omega
      rw [hσ, vandermondeLastCol_apply_last _ _ _ hlast]
      simp [hj]
    · have hσ : σ j = ⟨j.1 - 1, by omega⟩ := by simp [σ, hj]
      have hlt : ((⟨j.1 - 1, by omega⟩ : Fin n) : ℕ) + 1 < n := by dsimp only; omega
      rw [hσ, vandermondeLastCol_apply_lt _ _ _ hlt]
      simp [hj]
  have hL1 := det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le hn (l := 0) (by omega) a
  have hperm := Matrix.det_permute' σ
    (vandermondeLastCol a (fun i ↦ a i ^ 0 * esymmExcept a i k))
  rw [hsub, hL1, mul_zero] at hperm
  exact hperm

private theorem det_vandermondeFirstCol_esymmExcept_pred {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (a : Fin n → R) :
    (vandermondeFirstCol (fun i ↦ esymmExcept a i (n - 1)) a).det =
      (powMatrix a (fun j : Fin n ↦ if j.1 < n - (n - 1) then j.1 else j.1 + 1)).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Matrix.det_succ_column_zero, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vandermondeFirstCol_apply_zero _ _ _ rfl, powMatrix_apply]
  split_ifs with h0
  · simp only [Fin.val_zero, pow_zero, mul_one]
    have hes : esymmExcept a j (m.succ - 1) = ∏ i : Fin m, a (j.succAbove i) := by
      rw [esymmExcept_pred_card]
      have him : (Finset.univ : Finset (Fin m)).map j.succAboveEmb = Finset.univ.erase j := by
        ext x; simp [Fin.exists_succAbove_eq_iff]
      rw [← him, Finset.prod_map]
      rfl
    have hmul :
        ((vandermondeFirstCol (fun i ↦ esymmExcept a i (m.succ - 1)) a).submatrix
          j.succAbove Fin.succ) =
          Matrix.of fun i (c : Fin m) ↦ a (j.succAbove i) ^ (c.1 + 1) := by
      ext i c
      rw [Matrix.submatrix_apply, Matrix.of_apply,
        vandermondeFirstCol_apply_pos _ _ _ (Fin.succ_pos c)]
      simp
    rw [hes, hmul, mul_assoc, ← Matrix.det_mul_column]
    congr 2
    ext i c
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.submatrix_apply, powMatrix_apply]
    split_ifs with hc
    · exfalso; simp only [Fin.val_succ] at hc; omega
    · rw [Fin.val_succ, pow_succ']; ring
  · exfalso; simp only [Fin.val_zero] at h0; omega

/-- First-column elementary-symmetric Vandermonde identity for `2 ≤ n` and `1 ≤ k ≤ n - 1`. -/
theorem det_vandermondeFirstCol_esymmExcept {n k : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) (a : Fin n → R) :
    (vandermondeFirstCol (fun i ↦ esymmExcept a i k) a).det =
      (powMatrix a (fun j : Fin n ↦ if j.1 < n - k then j.1 else j.1 + 1)).det := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    have hkeq : k = 1 := by omega
    subst hkeq
    exact det_vandermondeFirstCol_esymmExcept_pred (by omega) a
  | succ n hn ih =>
    by_cases hkn : k = n
    · subst hkn
      simpa using det_vandermondeFirstCol_esymmExcept_pred (by omega) a
    · have hk_lt : k ≤ n - 1 := by omega
      rw [Matrix.det_succ_column_zero]
      have hterm : ∀ j : Fin (n + 1),
          (-1 : R) ^ (j : ℕ) * vandermondeFirstCol (fun i ↦ esymmExcept a i k) a j 0 *
              ((vandermondeFirstCol (fun i ↦ esymmExcept a i k) a).submatrix
                j.succAbove Fin.succ).det =
            (-1 : R) ^ (j : ℕ) *
              (powMatrix a (fun c : Fin (n + 1) ↦ if c.1 < n + 1 - k then c.1 else c.1 + 1)) j 0 *
              ((powMatrix a
                (fun c : Fin (n + 1) ↦ if c.1 < n + 1 - k then c.1 else c.1 + 1)).submatrix
                j.succAbove Fin.succ).det := by
        intro j
        let b : Fin n → R := a ∘ j.succAbove
        rw [vandermondeFirstCol_apply_zero _ _ _ rfl]
        have hsub_eq :
            ((vandermondeFirstCol (fun i ↦ esymmExcept a i k) a).submatrix
              j.succAbove Fin.succ) =
              Matrix.of fun i (c : Fin n) ↦ b i * (vandermondeFirstCol (fun _ ↦ 1) b) i c := by
          ext i c
          rw [Matrix.submatrix_apply, Matrix.of_apply,
            vandermondeFirstCol_apply_pos _ _ _ (Fin.succ_pos c), vandermondeFirstCol_apply]
          split_ifs with hc
          · simp [hc, b, pow_one]
          · simp [b, Fin.val_succ, pow_succ']
        rw [hsub_eq, Matrix.det_mul_column, mul_assoc, mul_left_comm (esymmExcept a j k),
          ← mul_assoc]
        have hcol0 :
            esymmExcept a j k * (vandermondeFirstCol (fun _ ↦ 1) b).det =
              (vandermondeFirstCol (fun _ ↦ esymmExcept a j k) b).det := by
          rw [← det_vandermondeFirstCol_smul (by omega)]; congr 2; ext; simp
        have hsplit : (fun _ : Fin n ↦ esymmExcept a j k) =
            (fun i ↦ b i * esymmExcept b i (k - 1)) + (fun i ↦ esymmExcept b i k) := by
          ext i
          dsimp only [Pi.add_apply]
          rw [← esymmTotal_succAbove_eq_esymmExcept a j k]
          have hsucc := esymmTotal_succ_eq_mul_add b i (k - 1)
          rwa [Nat.sub_add_cancel hk₁] at hsucc
        have hvan : (vandermondeFirstCol (fun i ↦ b i * esymmExcept b i (k - 1)) b).det = 0 := by
          let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i (c : Fin n) ↦
            if c.1 = 0 then esymmExcept b i (k - 1) else b i ^ (c.1 - 1)
          have hfact :
              vandermondeFirstCol (fun i ↦ b i * esymmExcept b i (k - 1)) b =
                Matrix.of fun i (c : Fin n) ↦ b i * B i c := by
            ext i c
            rw [vandermondeFirstCol_apply, Matrix.of_apply]
            dsimp only [B]
            rw [Matrix.of_apply]
            split_ifs with hc
            · rfl
            · rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)]
          rw [hfact, Matrix.det_mul_column b B,
            det_col0_esymmExcept_vandermonde_eq_zero hn (by omega) b, mul_zero]
        rw [hcol0, hsplit, det_vandermondeFirstCol_add (by omega), hvan, zero_add,
          ih hk₁ hk_lt b]
        have hpow_re :
            (∏ i : Fin n, b i) *
                (powMatrix b (fun c : Fin n ↦ if c.1 < n - k then c.1 else c.1 + 1)).det =
              ((powMatrix a
                (fun c : Fin (n + 1) ↦ if c.1 < n + 1 - k then c.1 else c.1 + 1)).submatrix
                j.succAbove Fin.succ).det := by
          rw [← Matrix.det_mul_column]
          congr 1
          ext i c
          rw [Matrix.of_apply, powMatrix_apply, Matrix.submatrix_apply, powMatrix_apply]
          simp only [Fin.val_succ, b, Function.comp_apply]
          split_ifs with hc1 hc2 hc2
          · rw [← pow_succ']
          · exfalso; omega
          · exfalso; omega
          · rw [← pow_succ']
        rw [mul_assoc ((-1 : R) ^ (j : ℕ)), hpow_re, powMatrix_apply]
        split_ifs with h0lt
        · simp
        · exfalso; simp only [Fin.val_zero] at h0lt; omega
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Matrix.det_succ_column_zero]

/-- Product of `esymmTotal a k` and `subsetVandermonde a Finset.univ` equals the generalized
Vandermonde determinant missing exponent `n - k`. -/
theorem esymmTotal_mul_subsetVandermonde {n k : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) (a : Fin n → R) :
    esymmTotal a k * subsetVandermonde a Finset.univ =
      (powMatrix a (fun j : Fin n ↦ if j.1 < n - k then j.1 else j.1 + 1)).det := by
  rw [← det_vandermondeFirstCol_pow_zero (fun _ ↦ 1) a fun _ ↦ rfl,
    ← det_vandermondeFirstCol_smul (by omega)]
  have hcol : (esymmTotal a k • fun _ : Fin n ↦ (1 : R)) =
      (fun i ↦ a i * esymmExcept a i (k - 1)) + (fun i ↦ esymmExcept a i k) := by
    ext i
    dsimp only [Pi.smul_apply, Pi.add_apply]
    rw [smul_eq_mul, mul_one]
    have hsucc := esymmTotal_succ_eq_mul_add a i (k - 1)
    rwa [Nat.sub_add_cancel hk₁] at hsucc
  rw [hcol, det_vandermondeFirstCol_add (by omega)]
  have hvan : (vandermondeFirstCol (fun i ↦ a i * esymmExcept a i (k - 1)) a).det = 0 := by
    let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i (j : Fin n) ↦
      if j.1 = 0 then esymmExcept a i (k - 1) else a i ^ (j.1 - 1)
    have hfact :
        vandermondeFirstCol (fun i ↦ a i * esymmExcept a i (k - 1)) a =
          Matrix.of fun i (j : Fin n) ↦ a i * A i j := by
      ext i j
      rw [vandermondeFirstCol_apply, Matrix.of_apply]
      dsimp only [A]
      rw [Matrix.of_apply]
      split_ifs with hj
      · rfl
      · rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
    rw [hfact, Matrix.det_mul_column a A,
      det_col0_esymmExcept_vandermonde_eq_zero hn (by omega) a, mul_zero]
  rw [hvan, zero_add, det_vandermondeFirstCol_esymmExcept hn hk₁ hk₂ a]

end FirstCol

/-! ### 3. Generalized first-column step expansion -/

section GeneralizedFirstCol

private theorem sum_stepFilter_shift {d l c : ℕ} {R : Type*} [CommRing R]
    {u v : Fin d → ℕ} (huv : ∀ r, v r = u r + c) (g : (Fin d → ℕ) → R) :
    (∑ s ∈ (Fintype.piFinset fun r : Fin d ↦ ({u r, u r + 1} : Finset ℕ)).filter
        (fun s ↦ StrictMono s ∧ (Finset.univ.filter fun r ↦ s r = u r + 1).card = l),
      g (fun r ↦ s r + c)) =
      ∑ t ∈ (Fintype.piFinset fun r : Fin d ↦ ({v r, v r + 1} : Finset ℕ)).filter
        (fun t ↦ StrictMono t ∧ (Finset.univ.filter fun r ↦ t r = v r + 1).card = l),
        g t := by
  refine Finset.sum_nbij' (fun s r ↦ s r + c) (fun t r ↦ t r - c) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton] at hs ⊢
    refine ⟨fun r ↦ ?_, ⟨fun r₁ r₂ hr ↦ ?_, ?_⟩⟩
    · rw [huv r]; rcases hs.1 r with h | h <;> rw [h] <;> [exact Or.inl rfl; exact Or.inr (by ring)]
    · exact Nat.add_lt_add_right (hs.2.1 hr) c
    · rw [← hs.2.2]
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, huv r]; omega
  · intro t ht
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton] at ht ⊢
    have hle : ∀ r, c ≤ t r := fun r ↦ by
      rcases ht.1 r with h | h <;> rw [h, huv r] <;> omega
    refine ⟨fun r ↦ ?_, ⟨fun r₁ r₂ hr ↦ ?_, ?_⟩⟩
    · rcases ht.1 r with h | h <;> rw [h, huv r]
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · have hlt := ht.2.1 hr; have h1 := hle r₁; have h2 := hle r₂; dsimp only; omega
    · rw [← ht.2.2]
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := hle r; rw [huv r]; omega
  · intro s _; ext r; dsimp only; omega
  · intro t ht
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton] at ht
    ext r; dsimp only
    rcases ht.1 r with h | h <;> rw [h, huv r] <;> omega

private theorem sum_stepFilter_cons {d k : ℕ} {R : Type*} [CommRing R]
    (hk : 1 ≤ k) (m : Fin (d + 1) → ℕ) (hm : StrictMono m) (f : (Fin (d + 1) → ℕ) → R) :
    (∑ m' ∈ (Fintype.piFinset fun i : Fin (d + 1) ↦ ({m i, m i + 1} : Finset ℕ)).filter
        (fun m' ↦ StrictMono m' ∧ (Finset.univ.filter fun i ↦ m' i = m i + 1).card = k),
      f m') =
      (∑ t ∈ ((Fintype.piFinset fun r : Fin d ↦ ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
          (fun t ↦ StrictMono t ∧
            (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k - 1)).filter
          (fun t ↦ StrictMono (Fin.cons (α := fun _ ↦ ℕ) (m 0 + 1) t)),
        f (Fin.cons (m 0 + 1) t)) +
        ∑ t ∈ (Fintype.piFinset fun r : Fin d ↦ ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
          (fun t ↦ StrictMono t ∧ (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k),
          f (Fin.cons (m 0) t) := by
  let T := (Fintype.piFinset fun i : Fin (d + 1) ↦ ({m i, m i + 1} : Finset ℕ)).filter
    (fun m' ↦ StrictMono m' ∧ (Finset.univ.filter fun i ↦ m' i = m i + 1).card = k)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun m' ↦ m' 0 = m 0 + 1)]
  congr 1
  · refine (Finset.sum_nbij' (fun t ↦ Fin.cons (α := fun _ ↦ ℕ) (m 0 + 1) t)
      (fun m' r ↦ m' r.succ) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro t ht
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
        Finset.mem_singleton, T] at ht ⊢
      refine ⟨⟨fun i ↦ Fin.cases (Or.inr rfl) (fun r ↦ ht.1.1 r) i, ⟨ht.2, ?_⟩⟩, rfl⟩
      rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [↓reduceIte, Fin.cons_succ, ← Finset.card_filter]
      rw [ht.1.2.2, Nat.add_sub_cancel' hk]
    · intro m' hm'
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
        Finset.mem_singleton, T] at hm' ⊢
      have hcard : (Finset.univ.filter fun r : Fin d ↦ m' r.succ = m r.succ + 1).card = k - 1 := by
        have h := hm'.1.2.2
        rw [Finset.card_filter, Fin.sum_univ_succ] at h
        split_ifs at h with h0
        · rw [← Finset.card_filter] at h; omega
        · exact absurd hm'.2 h0
      have hcons : Fin.cons (α := fun _ ↦ ℕ) (m 0 + 1) (fun r ↦ m' r.succ) = m' := by
        ext i; refine Fin.cases hm'.2.symm (fun _ ↦ rfl) i
      exact ⟨⟨fun r ↦ hm'.1.1 r.succ, ⟨hm'.1.2.1.comp Fin.strictMono_succ, hcard⟩⟩,
        hcons.symm ▸ hm'.1.2.1⟩
    · intro t _; ext r; simp
    · intro m' hm'
      rw [Finset.mem_filter] at hm'
      ext i; refine Fin.cases hm'.2.symm (fun _ ↦ rfl) i
  · refine (Finset.sum_nbij' (fun t ↦ Fin.cons (α := fun _ ↦ ℕ) (m 0) t)
      (fun m' r ↦ m' r.succ) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro t ht
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
        Finset.mem_singleton, T] at ht ⊢
      have hsm : StrictMono (Fin.cons (α := fun _ ↦ ℕ) (m 0) t) := by
        intro i j hij
        refine Fin.cases (fun hj ↦ ?_) (fun r1 hj ↦ ?_) i hij
        · refine Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl _)) (fun r2 _ ↦ ?_) j hj
          have h01 : m 0 < m r2.succ := hm (Fin.succ_pos r2)
          have hle : m r2.succ ≤ t r2 := by
            rcases ht.1 r2 with h | h
            · rw [h]
            · rw [h]; omega
          simpa using lt_of_lt_of_le h01 hle
        · refine Fin.cases (fun h0 ↦ absurd (Nat.not_lt_zero _ h0) id) (fun r2 h12 ↦ ?_) j hj
          exact ht.2.1 (Fin.succ_lt_succ_iff.1 h12)
      have hcard : (Finset.univ.filter fun i : Fin (d + 1) ↦
          (Fin.cons (α := fun _ ↦ ℕ) (m 0) t) i = m i + 1).card = k := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
        split_ifs with h0
        · omega
        · rw [zero_add, ← Finset.card_filter]
          simpa [Fin.cons_succ] using ht.2.2
      exact ⟨⟨fun i ↦ Fin.cases (Or.inl rfl) (fun r ↦ ht.1 r) i, ⟨hsm, hcard⟩⟩, by simp⟩
    · intro m' hm'
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
        Finset.mem_singleton, T] at hm' ⊢
      have hcard : (Finset.univ.filter fun r : Fin d ↦ m' r.succ = m r.succ + 1).card = k := by
        have h := hm'.1.2.2
        rw [Finset.card_filter, Fin.sum_univ_succ] at h
        split_ifs at h with h0
        · exact absurd h0 hm'.2
        · rw [zero_add, ← Finset.card_filter] at h; exact h
      exact ⟨fun r ↦ hm'.1.1 r.succ, ⟨hm'.1.2.1.comp Fin.strictMono_succ, hcard⟩⟩
    · intro t _; ext r; simp
    · intro m' hm'
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
        Finset.mem_singleton, T] at hm'
      have hm0 : m' 0 = m 0 := (hm'.1.1 0).resolve_right hm'.2
      ext i; refine Fin.cases hm0.symm (fun _ ↦ rfl) i

private theorem det_powMatrix_cons_cons_eq_zero_of_not_strictMono {d : ℕ} {R : Type*} [CommRing R]
    {m : Fin (d + 1) → ℕ} (hm : StrictMono m) (a : Fin (d + 2) → R) {t : Fin d → ℕ}
    (htmem : t ∈ Fintype.piFinset fun r : Fin d ↦ ({m r.succ, m r.succ + 1} : Finset ℕ))
    (htmono : StrictMono t) (hnot : ¬ StrictMono (Fin.cons (α := fun _ ↦ ℕ) (m 0 + 1) t)) :
    (powMatrix a (Fin.cons 0 (Fin.cons (m 0 + 1) t))).det = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso; apply hnot
    intro i j hij; have hij' : (i : ℕ) = (j : ℕ) := by omega
    exact absurd hij' (Fin.lt_def.1 hij).ne
  · let r0 : Fin d := ⟨0, hd⟩
    have hnot_lt : ¬ m 0 + 1 < t r0 := by
      intro hlt; apply hnot
      intro i j hij
      refine Fin.cases (fun hj ↦ ?_) (fun r1 hj ↦ ?_) i hij
      · refine Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl _)) (fun r2 _ ↦ ?_) j hj
        have hle : t r0 ≤ t r2 := htmono.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
        exact lt_of_lt_of_le hlt (by simpa [r0] using hle)
      · refine Fin.cases (fun h0 ↦ absurd (Nat.not_lt_zero _ h0) id) (fun r2 h12 ↦ ?_) j hj
        exact htmono (Fin.succ_lt_succ_iff.1 h12)
    rw [not_lt] at hnot_lt
    have ht0_mem := (Fintype.mem_piFinset.1 htmem) r0
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht0_mem
    have hm01 : m 0 + 1 ≤ m r0.succ := hm (Fin.succ_pos r0)
    have hteq : t r0 = m 0 + 1 := by
      rcases ht0_mem with h | h <;> rw [h] at hnot_lt <;> omega
    refine Matrix.det_zero_of_column_eq (i := (0 : Fin (d + 1)).succ) (j := r0.succ.succ)
      (by simp [r0]) fun i ↦ ?_
    simp only [powMatrix_apply, Fin.cons_succ, Fin.cons_zero, hteq]

private theorem det_powMatrix_cons_eq_zero_of_not_strictMono {d : ℕ} {R : Type*} [CommRing R]
    {m : Fin (d + 1) → ℕ} (hm : StrictMono m) (hm0 : m 0 = 0) (a : Fin (d + 1) → R)
    {t : Fin d → ℕ}
    (htmem : t ∈ Fintype.piFinset fun r : Fin d ↦ ({m r.succ, m r.succ + 1} : Finset ℕ))
    (htmono : StrictMono t) (hnot : ¬ StrictMono (Fin.cons (α := fun _ ↦ ℕ) 1 t)) :
    (powMatrix a (Fin.cons 1 t)).det = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso; apply hnot
    intro i j hij; have hij' : (i : ℕ) = (j : ℕ) := by omega
    exact absurd hij' (Fin.lt_def.1 hij).ne
  · let r0 : Fin d := ⟨0, hd⟩
    have hnot_lt : ¬ 1 < t r0 := by
      intro hlt; apply hnot
      intro i j hij
      refine Fin.cases (fun hj ↦ ?_) (fun r1 hj ↦ ?_) i hij
      · refine Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl _)) (fun r2 _ ↦ ?_) j hj
        have hle : t r0 ≤ t r2 := htmono.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
        exact lt_of_lt_of_le hlt (by simpa [r0] using hle)
      · refine Fin.cases (fun h0 ↦ absurd (Nat.not_lt_zero _ h0) id) (fun r2 h12 ↦ ?_) j hj
        exact htmono (Fin.succ_lt_succ_iff.1 h12)
    rw [not_lt] at hnot_lt
    have ht0_mem := (Fintype.mem_piFinset.1 htmem) r0
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht0_mem
    have hm01 : 0 < m r0.succ := hm0 ▸ hm (Fin.succ_pos r0)
    have hteq : t r0 = 1 := by
      rcases ht0_mem with h | h <;> rw [h] at hnot_lt <;> omega
    refine Matrix.det_zero_of_column_eq (i := 0) (j := r0.succ) (Fin.succ_ne_zero r0).symm
      fun i ↦ ?_
    simp only [powMatrix_apply, Fin.cons_zero, Fin.cons_succ, hteq]

/-- Generalized first-column step expansion on `Fin (n + 1)` for `k ≤ n` and any
`StrictMono m`. -/
theorem det_colPowFirstCol_esymmExcept_succ {n k : ℕ} {R : Type*} [CommRing R]
    (hk : k ≤ n) (m : Fin n → ℕ) (hm : StrictMono m) (a : Fin (n + 1) → R) :
    (colPowFirstCol (fun i ↦ esymmExcept a i k) a m).det =
      ∑ m' ∈ (Fintype.piFinset fun i : Fin n ↦ ({m i, m i + 1} : Finset ℕ)).filter
          (fun m' ↦ StrictMono m' ∧ (Finset.univ.filter fun i ↦ m' i = m i + 1).card = k),
        (powMatrix a (Fin.cons 0 m')).det := by
  induction n generalizing k with
  | zero =>
    have hkeq : k = 0 := by omega
    subst hkeq
    have hmat : colPowFirstCol (fun i ↦ esymmExcept a i 0) a m = powMatrix a (Fin.cons 0 m) := by
      ext i j; refine Fin.cases ?_ (fun r ↦ r.elim0) j
      simp [esymmExcept_zero, powMatrix_apply]
    rw [hmat, Finset.sum_eq_single m]
    · intro m' _ hne; exfalso; exact hne (funext fun r ↦ r.elim0)
    · intro hnot; exfalso
      exact hnot (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun r ↦ r.elim0, ⟨hm, by simp⟩⟩)
  | succ d ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hmat : colPowFirstCol (fun i ↦ esymmExcept a i 0) a m = powMatrix a (Fin.cons 0 m) := by
        ext i j; refine Fin.cases ?_ (fun r ↦ ?_) j
        · rw [colPowFirstCol_apply_zero _ _ _ i (Fin.val_zero _), esymmExcept_zero,
            powMatrix_apply, Fin.cons_zero, pow_zero]
        · rw [colPowFirstCol_apply_pos _ _ _ i (Fin.succ_pos r), powMatrix_apply]
          simp
      rw [hmat, Finset.sum_eq_single m]
      · intro m' hm' hne; exfalso
        rw [Finset.mem_filter] at hm'
        have hnone : ∀ i : Fin (d + 1), m' i ≠ m i + 1 := by
          have hcard := hm'.2.2
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
          exact fun i ↦ hcard (Finset.mem_univ i)
        apply hne; ext i
        have hi := (Fintype.mem_piFinset.1 hm'.1) i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact hi.resolve_right (hnone i)
      · intro hnot; exfalso
        refine hnot (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ by simp, ⟨hm, ?_⟩⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; omega
    · let M := colPowFirstCol (fun i ↦ esymmExcept a i k) a m
      let m1 : Fin d → ℕ := fun r ↦ m r.succ - m 0
      let m2 : Fin d → ℕ := fun r ↦ m r.succ - m 0 - 1
      have hm1 : StrictMono m1 := fun r1 r2 hr ↦ by
        have hlt := hm (Fin.succ_lt_succ_iff.2 hr)
        have h0 : m 0 ≤ m r1.succ := hm.monotone (Fin.zero_le r1.succ)
        dsimp only [m1]; omega
      have hm2 : StrictMono m2 := fun r1 r2 hr ↦ by
        have hlt := hm (Fin.succ_lt_succ_iff.2 hr)
        have h0 : m 0 + 1 ≤ m r1.succ := hm (Fin.succ_pos r1)
        dsimp only [m2]; omega
      have hterm : ∀ j : Fin (d + 2),
          (-1 : R) ^ (j : ℕ) * M j 0 * (M.submatrix j.succAbove Fin.succ).det =
            (-1 : R) ^ (j : ℕ) *
              ((∑ t ∈ (Fintype.piFinset fun r : Fin d ↦
                    ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
                  (fun t ↦ StrictMono t ∧
                    (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k - 1),
                (powMatrix (a ∘ j.succAbove) (Fin.cons (m 0 + 1) t)).det) +
              (∑ t ∈ (Fintype.piFinset fun r : Fin d ↦
                    ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
                  (fun t ↦ StrictMono t ∧
                    (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k),
                (powMatrix (a ∘ j.succAbove) (Fin.cons (m 0) t)).det)) := by
        intro j
        let b : Fin (d + 1) → R := a ∘ j.succAbove
        have hM0 : M j 0 = esymmTotal b k := by
          dsimp only [M, b]
          rw [colPowFirstCol_apply_zero _ _ _ j rfl, esymmTotal_succAbove_eq_esymmExcept]
        have hminor :
            M.submatrix j.succAbove Fin.succ =
              Matrix.of fun i (c : Fin (d + 1)) ↦
                b i ^ m 0 * (colPowFirstCol (fun _ ↦ 1) b m1) i c := by
          ext i c
          rw [Matrix.submatrix_apply, Matrix.of_apply]
          dsimp only [M]
          rw [colPowFirstCol_apply_pos _ _ _ (j.succAbove i) (Fin.succ_pos c), colPowFirstCol_apply]
          simp only [Fin.val_succ, add_tsub_cancel_right]
          split_ifs with hc
          · have hc0 : c = 0 := Fin.ext hc
            rw [hc0, mul_one]; rfl
          · have hpos : 0 < (c : ℕ) := Nat.pos_of_ne_zero hc
            have hcs : (⟨(c : ℕ) - 1, by omega⟩ : Fin d).succ = c := by
              ext; change (c : ℕ) - 1 + 1 = c; omega
            rw [← pow_add]
            congr 1
            dsimp only [m1]
            rw [hcs]
            exact (Nat.add_sub_of_le (hm.monotone (Fin.zero_le c))).symm
        rw [hM0, hminor, Matrix.det_mul_column, mul_assoc, mul_left_comm (esymmTotal b k),
          ← mul_assoc]
        have hcol0 :
            esymmTotal b k * (colPowFirstCol (fun _ ↦ 1) b m1).det =
              (colPowFirstCol (fun _ ↦ esymmTotal b k) b m1).det := by
          rw [← det_colPowFirstCol_smul (by omega)]; congr 2; ext; simp
        have hsplit : (fun _ : Fin (d + 1) ↦ esymmTotal b k) =
            (fun i ↦ b i * esymmExcept b i (k - 1)) + (fun i ↦ esymmExcept b i k) := by
          ext i; dsimp only [Pi.add_apply]
          have hsucc := esymmTotal_succ_eq_mul_add b i (k - 1)
          rwa [Nat.sub_add_cancel hkpos] at hsucc
        rw [hcol0, hsplit, det_colPowFirstCol_add (by omega)]
        have hfirst :
            (∏ i : Fin (d + 1), b i ^ m 0) *
                (colPowFirstCol (fun i ↦ b i * esymmExcept b i (k - 1)) b m1).det =
              ∑ t ∈ (Fintype.piFinset fun r : Fin d ↦
                    ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
                  (fun t ↦ StrictMono t ∧
                    (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k - 1),
                (powMatrix b (Fin.cons (m 0 + 1) t)).det := by
          have hcol_fact :
              colPowFirstCol (fun i ↦ b i * esymmExcept b i (k - 1)) b m1 =
                Matrix.of fun i (c : Fin (d + 1)) ↦
                  b i * (colPowFirstCol (fun i ↦ esymmExcept b i (k - 1)) b m2) i c := by
            ext i c
            rw [colPowFirstCol_apply, Matrix.of_apply, colPowFirstCol_apply]
            split_ifs with hc
            · rfl
            · rw [← pow_succ']
              congr 1
              dsimp only [m1, m2]
              have hpos : 0 < (c : ℕ) := Nat.pos_of_ne_zero hc
              have hlt : m 0 < m (⟨(c : ℕ) - 1, by omega⟩ : Fin d).succ :=
                hm (Fin.succ_pos (⟨(c : ℕ) - 1, by omega⟩ : Fin d))
              omega
          rw [hcol_fact, Matrix.det_mul_column, ih (by omega) m2 hm2 b, ← mul_assoc,
            ← Finset.prod_mul_distrib]
          have hpow1 : (∏ i : Fin (d + 1), b i ^ m 0 * b i) = ∏ i : Fin (d + 1), b i ^ (m 0 + 1) :=
            Finset.prod_congr rfl fun i _ ↦ (pow_succ (b i) (m 0)).symm
          rw [hpow1, Finset.mul_sum]
          have hin : ∀ s : Fin d → ℕ,
              (∏ i : Fin (d + 1), b i ^ (m 0 + 1)) * (powMatrix b (Fin.cons 0 s)).det =
                (powMatrix b (Fin.cons (m 0 + 1) (fun r ↦ s r + (m 0 + 1)))).det := fun s ↦ by
            rw [← Matrix.det_mul_column]
            congr 1; ext i c
            rw [Matrix.of_apply, powMatrix_apply, powMatrix_apply, ← pow_add]
            congr 1
            refine Fin.cases ?_ (fun r ↦ ?_) c
            · simp
            · simp [add_comm]
          simp_rw [hin]
          exact sum_stepFilter_shift (fun r ↦ by
            have hlt : m 0 < m r.succ := hm (Fin.succ_pos r)
            dsimp only [m2]; omega) (fun t ↦ (powMatrix b (Fin.cons (m 0 + 1) t)).det)
        have hsecond :
            (∏ i : Fin (d + 1), b i ^ m 0) *
                (colPowFirstCol (fun i ↦ esymmExcept b i k) b m1).det =
              ∑ t ∈ (Fintype.piFinset fun r : Fin d ↦
                    ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
                  (fun t ↦ StrictMono t ∧
                    (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k),
                (powMatrix b (Fin.cons (m 0) t)).det := by
          by_cases hkd : k = d + 1
          · have hzero : (colPowFirstCol (fun i ↦ esymmExcept b i k) b m1).det = 0 := by
              refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
              rw [colPowFirstCol_apply_zero _ _ _ i rfl,
                esymmExcept_eq_zero_of_lt b i (by omega)]
            have hempty :
                ((Fintype.piFinset fun r : Fin d ↦
                    ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
                  (fun t ↦ StrictMono t ∧
                    (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro t _; rintro ⟨_, hcard⟩
              have hle : (Finset.univ.filter fun r : Fin d ↦ t r = m r.succ + 1).card ≤ d :=
                (Finset.card_filter_le _ _).trans (by simp)
              omega
            rw [hzero, mul_zero, hempty, Finset.sum_empty]
          · rw [ih (by omega) m1 hm1 b, Finset.mul_sum]
            have hin : ∀ s : Fin d → ℕ,
                (∏ i : Fin (d + 1), b i ^ m 0) * (powMatrix b (Fin.cons 0 s)).det =
                  (powMatrix b (Fin.cons (m 0) (fun r ↦ s r + m 0))).det := fun s ↦ by
              rw [← Matrix.det_mul_column]
              congr 1; ext i c
              rw [Matrix.of_apply, powMatrix_apply, powMatrix_apply, ← pow_add]
              congr 1
              refine Fin.cases ?_ (fun r ↦ ?_) c
              · simp
              · simp [add_comm]
            simp_rw [hin]
            exact sum_stepFilter_shift (fun r ↦ by
              have hle : m 0 ≤ m r.succ := hm.monotone (Fin.zero_le r.succ)
              dsimp only [m1]; omega) (fun t ↦ (powMatrix b (Fin.cons (m 0) t)).det)
        rw [mul_add, mul_assoc ((-1 : R) ^ (j : ℕ)), mul_assoc ((-1 : R) ^ (j : ℕ)),
          hfirst, hsecond, ← mul_add]
      change M.det = _
      rw [Matrix.det_succ_column_zero]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hcollapse : ∀ (e : ℕ) (t : Fin d → ℕ),
          (∑ j : Fin (d + 2), (-1 : R) ^ (j : ℕ) *
            (powMatrix (a ∘ j.succAbove) (Fin.cons e t)).det) =
            (powMatrix a (Fin.cons 0 (Fin.cons e t))).det := fun e t ↦ by
        rw [Matrix.det_succ_column_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [powMatrix_apply, Fin.cons_zero, pow_zero, mul_one]
        congr 2; ext i c
        rw [Matrix.submatrix_apply, powMatrix_apply, powMatrix_apply, Fin.cons_succ]
        rfl
      rw [Finset.sum_comm]
      conv_lhs =>
        enter [1, 2, t]; rw [hcollapse (m 0 + 1) t]
      conv_lhs =>
        enter [2]; rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, 2, t]; rw [hcollapse (m 0) t]
      have hfilter1 :
          (∑ t ∈ (Fintype.piFinset fun r : Fin d ↦ ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
              (fun t ↦ StrictMono t ∧
                (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k - 1),
            (powMatrix a (Fin.cons 0 (Fin.cons (m 0 + 1) t))).det) =
            ∑ t ∈ ((Fintype.piFinset fun r : Fin d ↦ ({m r.succ, m r.succ + 1} : Finset ℕ)).filter
                (fun t ↦ StrictMono t ∧
                  (Finset.univ.filter fun r ↦ t r = m r.succ + 1).card = k - 1)).filter
                (fun t ↦ StrictMono (Fin.cons (m 0 + 1) t)),
              (powMatrix a (Fin.cons 0 (Fin.cons (m 0 + 1) t))).det := by
        refine (Finset.sum_filter_of_ne fun t ht hne ↦ ?_).symm
        by_contra hnot
        rw [Finset.mem_filter] at ht
        exact hne (det_powMatrix_cons_cons_eq_zero_of_not_strictMono hm a ht.1 ht.2.1 hnot)
      rw [hfilter1, ← sum_stepFilter_cons hkpos m hm fun m' ↦ (powMatrix a (Fin.cons 0 m')).det]

/-- Generalized first-column step expansion for `1 ≤ n`, `k ≤ n - 1`, and any `StrictMono m`,
expressed via `powMatrix` and `Fin.cons 0`. -/
theorem det_colPowFirstCol_esymmExcept {n k : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) (hk : k ≤ n - 1) (m : Fin (n - 1) → ℕ) (hm : StrictMono m)
    (a : Fin n → R) :
    (colPowFirstCol (fun i ↦ esymmExcept a i k) a m).det =
      ∑ m' ∈ (Fintype.piFinset fun i : Fin (n - 1) ↦ ({m i, m i + 1} : Finset ℕ)).filter
          (fun m' ↦ StrictMono m' ∧ (Finset.univ.filter fun i ↦ m' i = m i + 1).card = k),
        (powMatrix a (Fin.cons 0 m' ∘ finCongr (Nat.sub_add_cancel hn).symm)).det := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact det_colPowFirstCol_esymmExcept_succ (by omega) m hm a

/-- Generalized first-column step expansion for `1 ≤ n`, `k ≤ n - 1`, and any `StrictMono m`,
expressed via `colPowFirstCol (fun _ ↦ 1) a m'`. -/
theorem det_colPowFirstCol_esymmExcept_colPow {n k : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) (hk : k ≤ n - 1) (m : Fin (n - 1) → ℕ) (hm : StrictMono m)
    (a : Fin n → R) :
    (colPowFirstCol (fun i ↦ esymmExcept a i k) a m).det =
      ∑ m' ∈ (Fintype.piFinset fun i : Fin (n - 1) ↦ ({m i, m i + 1} : Finset ℕ)).filter
          (fun m' ↦ StrictMono m' ∧ (Finset.univ.filter fun i ↦ m' i = m i + 1).card = k),
        (colPowFirstCol (fun _ ↦ 1) a m').det := by
  rw [det_colPowFirstCol_esymmExcept hn hk m hm a]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  congr 1; ext i j
  rw [powMatrix_apply, colPowFirstCol_apply]
  split_ifs with hj
  · have hj0 : finCongr (Nat.sub_add_cancel hn).symm j = 0 := by ext; simp [hj]
    rw [Function.comp_apply, hj0, Fin.cons_zero, pow_zero]
  · have hjp : 0 < (finCongr (Nat.sub_add_cancel hn).symm j : ℕ) := by
      simp only [finCongr_apply, Fin.val_cast]; omega
    have hpred :
        (finCongr (Nat.sub_add_cancel hn).symm j) =
          (⟨(j : ℕ) - 1, by omega⟩ : Fin (n - 1)).succ := by
      ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_succ]; omega
    rw [Function.comp_apply, hpred, Fin.cons_succ]

/-- Pieri-type multiplication rule for `esymmTotal a k` and `(powMatrix a m).det` for any `k ≤ n`
and any strictly monotone exponent tuple `m : Fin n → ℕ`. -/
theorem esymmTotal_mul_powMatrix {n k : ℕ} {R : Type*} [CommRing R]
    (hk : k ≤ n) (m : Fin n → ℕ) (hm : StrictMono m) (a : Fin n → R) :
    esymmTotal a k * (powMatrix a m).det =
      ∑ m' ∈ (Fintype.piFinset fun i : Fin n ↦ ({m i, m i + 1} : Finset ℕ)).filter
          (fun m' ↦ StrictMono m' ∧ (Finset.univ.filter fun i ↦ m' i = m i + 1).card = k),
        (powMatrix a m').det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hkeq : k = 0 := by omega
    subst hkeq
    simp only [esymmTotal_zero, one_mul, Matrix.det_isEmpty]
    rw [Finset.sum_eq_single m]
    · intro m' _ hne; exfalso; exact hne (funext fun i ↦ i.elim0)
    · intro hnot; exfalso
      exact hnot (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ i.elim0, ⟨hm, by simp⟩⟩)
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [esymmTotal_zero, one_mul, Finset.sum_eq_single m]
      · intro m' hm' hne; exfalso
        rw [Finset.mem_filter] at hm'
        have hnone : ∀ i : Fin n, m' i ≠ m i + 1 := by
          have hcard := hm'.2.2
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
          exact fun i ↦ hcard (Finset.mem_univ i)
        apply hne; ext i
        have hi := (Fintype.mem_piFinset.1 hm'.1) i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact hi.resolve_right (hnone i)
      · intro hnot; exfalso
        refine hnot (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ by simp, ⟨hm, ?_⟩⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let m0 : Fin (d + 1) → ℕ := fun i ↦ m i - m 0
      have hm0_zero : m0 0 = 0 := Nat.sub_self (m 0)
      have hm0 : StrictMono m0 := fun i j hij ↦ by
        have h0 : m 0 ≤ m i := hm.monotone (Fin.zero_le i)
        have hlt := hm hij
        dsimp only [m0]; omega
      let mt : Fin d → ℕ := fun r ↦ m0 r.succ
      let mt1 : Fin d → ℕ := fun r ↦ m0 r.succ - 1
      have hmt : StrictMono mt := hm0.comp Fin.strictMono_succ
      have hmt1 : StrictMono mt1 := fun r1 r2 hr ↦ by
        have hlt := hmt hr
        have h1 : 0 < m0 r1.succ := hm0_zero ▸ hm0 (Fin.succ_pos r1)
        dsimp only [mt, mt1] at hlt ⊢; omega
      have hpow_fact :
          powMatrix a m =
            Matrix.of fun i c ↦ a i ^ m 0 * (colPowFirstCol (fun _ ↦ 1) a mt) i c := by
        ext i c
        rw [powMatrix_apply, Matrix.of_apply, colPowFirstCol_apply]
        split_ifs with hc
        · have hc0 : c = 0 := Fin.ext hc
          rw [hc0, mul_one]
        · have hpos : 0 < (c : ℕ) := Nat.pos_of_ne_zero hc
          have hcs : (⟨(c : ℕ) - 1, by omega⟩ : Fin d).succ = c := by
            ext; change (c : ℕ) - 1 + 1 = c; omega
          rw [← pow_add]; congr 1
          change m c = m 0 + mt ⟨(c : ℕ) - 1, by omega⟩
          dsimp only [mt, m0]
          rw [hcs]
          exact (Nat.add_sub_of_le (hm.monotone (Fin.zero_le c))).symm
      rw [hpow_fact, Matrix.det_mul_column, mul_left_comm]
      have hcol0 :
          esymmTotal a k * (colPowFirstCol (fun _ ↦ 1) a mt).det =
            (colPowFirstCol (fun _ ↦ esymmTotal a k) a mt).det := by
        rw [← det_colPowFirstCol_smul (by omega)]; congr 2; ext; simp
      have hsplit : (fun _ : Fin (d + 1) ↦ esymmTotal a k) =
          (fun i ↦ a i * esymmExcept a i (k - 1)) + (fun i ↦ esymmExcept a i k) := by
        ext i; dsimp only [Pi.add_apply]
        have hsucc := esymmTotal_succ_eq_mul_add a i (k - 1)
        rwa [Nat.sub_add_cancel hkpos] at hsucc
      rw [hcol0, hsplit, det_colPowFirstCol_add (by omega), mul_add]
      have hfirst :
          (∏ i : Fin (d + 1), a i ^ m 0) *
              (colPowFirstCol (fun i ↦ a i * esymmExcept a i (k - 1)) a mt).det =
            ∑ t ∈ ((Fintype.piFinset fun r : Fin d ↦
                  ({m0 r.succ, m0 r.succ + 1} : Finset ℕ)).filter
                (fun t ↦ StrictMono t ∧
                  (Finset.univ.filter fun r ↦ t r = m0 r.succ + 1).card = k - 1)).filter
                (fun t ↦ StrictMono (Fin.cons (m0 0 + 1) t)),
              (powMatrix a (fun i ↦ (Fin.cons (m0 0 + 1) t : Fin (d + 1) → ℕ) i + m 0)).det := by
        have hfact :
            colPowFirstCol (fun i ↦ a i * esymmExcept a i (k - 1)) a mt =
              Matrix.of fun i c ↦
                a i * (colPowFirstCol (fun i ↦ esymmExcept a i (k - 1)) a mt1) i c := by
          ext i c
          rw [colPowFirstCol_apply, Matrix.of_apply, colPowFirstCol_apply]
          split_ifs with hc
          · rfl
          · rw [← pow_succ']; congr 1
            have hpos : 0 < (c : ℕ) := Nat.pos_of_ne_zero hc
            have h1 : 0 < m0 (⟨(c : ℕ) - 1, by omega⟩ : Fin d).succ :=
              hm0_zero ▸ hm0 (Fin.succ_pos (⟨(c : ℕ) - 1, by omega⟩ : Fin d))
            dsimp only [mt, mt1]; omega
        rw [hfact, Matrix.det_mul_column, det_colPowFirstCol_esymmExcept_succ (by omega) mt1 hmt1 a,
          ← mul_assoc, ← Finset.prod_mul_distrib, Finset.mul_sum]
        have hin : ∀ s : Fin d → ℕ,
            (∏ i : Fin (d + 1), a i ^ m 0 * a i) * (powMatrix a (Fin.cons 0 s)).det =
              (powMatrix a
                (fun i ↦ (Fin.cons 1 (fun r ↦ s r + 1) : Fin (d + 1) → ℕ) i + m 0)).det :=
          fun s ↦ by
            rw [← Matrix.det_mul_column]
            congr 1; ext i c
            rw [Matrix.of_apply, powMatrix_apply, powMatrix_apply, ← pow_succ, ← pow_add]
            congr 1
            refine Fin.cases ?_ (fun r ↦ ?_) c
            · simp; omega
            · simp; omega
        simp_rw [hin]
        rw [sum_stepFilter_shift (u := mt1) (v := fun r ↦ m0 r.succ) (fun r ↦ by
          have h1 : 0 < m0 r.succ := hm0_zero ▸ hm0 (Fin.succ_pos r)
          dsimp only [mt1]; omega)
          (fun t ↦ (powMatrix a (fun i ↦ (Fin.cons 1 t : Fin (d + 1) → ℕ) i + m 0)).det)]
        rw [hm0_zero, zero_add]
        refine (Finset.sum_filter_of_ne fun t ht hne ↦ ?_).symm
        by_contra hnot
        rw [Finset.mem_filter] at ht
        have hzero := det_powMatrix_cons_eq_zero_of_not_strictMono hm0 hm0_zero a ht.1 ht.2.1 hnot
        have hmult :
            (powMatrix a (fun i ↦ (Fin.cons 1 t : Fin (d + 1) → ℕ) i + m 0)).det =
              (∏ i : Fin (d + 1), a i ^ m 0) * (powMatrix a (Fin.cons 1 t)).det := by
          rw [← Matrix.det_mul_column]
          congr 1; ext i c
          rw [Matrix.of_apply, powMatrix_apply, powMatrix_apply, ← pow_add, add_comm]
        rw [hmult, hzero, mul_zero] at hne
        exact hne rfl
      have hsecond :
          (∏ i : Fin (d + 1), a i ^ m 0) *
              (colPowFirstCol (fun i ↦ esymmExcept a i k) a mt).det =
            ∑ t ∈ (Fintype.piFinset fun r : Fin d ↦
                  ({m0 r.succ, m0 r.succ + 1} : Finset ℕ)).filter
                (fun t ↦ StrictMono t ∧
                  (Finset.univ.filter fun r ↦ t r = m0 r.succ + 1).card = k),
              (powMatrix a (fun i ↦ (Fin.cons (m0 0) t : Fin (d + 1) → ℕ) i + m 0)).det := by
        by_cases hkd : k = d + 1
        · have hzero : (colPowFirstCol (fun i ↦ esymmExcept a i k) a mt).det = 0 := by
            refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
            rw [colPowFirstCol_apply_zero _ _ _ i rfl, esymmExcept_eq_zero_of_lt a i (by omega)]
          have hempty :
              ((Fintype.piFinset fun r : Fin d ↦
                  ({m0 r.succ, m0 r.succ + 1} : Finset ℕ)).filter
                (fun t ↦ StrictMono t ∧
                  (Finset.univ.filter fun r ↦ t r = m0 r.succ + 1).card = k)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro t _; rintro ⟨_, hcard⟩
            have hle : (Finset.univ.filter fun r : Fin d ↦ t r = m0 r.succ + 1).card ≤ d :=
              (Finset.card_filter_le _ _).trans (by simp)
            omega
          rw [hzero, mul_zero, hempty, Finset.sum_empty]
        · rw [det_colPowFirstCol_esymmExcept_succ (by omega) mt hmt a, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Matrix.det_mul_column]
          congr 1; ext i c
          rw [Matrix.of_apply, powMatrix_apply, powMatrix_apply, ← pow_add, hm0_zero]
          congr 1
          refine Fin.cases ?_ (fun r ↦ ?_) c
          · simp
          · simp [add_comm]
      rw [hfirst, hsecond, ← sum_stepFilter_cons hkpos m0 hm0
        (fun s ↦ (powMatrix a (fun i ↦ s i + m 0)).det)]
      exact sum_stepFilter_shift (u := m0) (v := m) (fun i ↦ by
        have h0 : m 0 ≤ m i := hm.monotone (Fin.zero_le i)
        dsimp only [m0]; omega) (fun m' ↦ (powMatrix a m').det)

/-- Multiplication of `(powMatrix a (Fin.cons 0 m)).det` by `esymmTotal a k` for `k ≤ n + 1`,
`StrictMono m`, and `∀ i, 1 ≤ m i`. -/
theorem esymmTotal_mul_powMatrix_cons_zero {n k : ℕ} {R : Type*} [CommRing R]
    (hk : k ≤ n + 1) (m : Fin n → ℕ) (hm : StrictMono m)
    (hm_pos : ∀ i : Fin n, 1 ≤ m i) (a : Fin (n + 1) → R) :
    esymmTotal a k * (powMatrix a (Fin.cons 0 m)).det =
      ∑ m' ∈ (Fintype.piFinset fun i : Fin (n + 1) ↦
            ({(Fin.cons 0 m : Fin (n + 1) → ℕ) i,
              (Fin.cons 0 m : Fin (n + 1) → ℕ) i + 1} : Finset ℕ)).filter
          (fun m' ↦ StrictMono m' ∧
            (Finset.univ.filter fun i ↦ m' i =
              (Fin.cons 0 m : Fin (n + 1) → ℕ) i + 1).card = k),
        (powMatrix a m').det := by
  have hcons : StrictMono (Fin.cons 0 m) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    cases n with
    | zero => exact i.elim0
    | succ d =>
      refine Fin.cases ?_ (fun r ↦ ?_) i
      · simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (hm_pos 0)
      · simpa [Fin.castSucc_succ] using hm Fin.castSucc_lt_succ
  exact esymmTotal_mul_powMatrix hk (Fin.cons 0 m) hcons a

end GeneralizedFirstCol

end Papers.arxiv_2408_14526

end
