module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Karol Gryszka, "General
   convolution sums involving Fibonacci m-step numbers", arXiv:2403.19701 (v1),
   https://arxiv.org/abs/2403.19701. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2403_19701.GeneratingFunctions

/-!
# Higher-Order and Special Two-Sequence Convolutions

This module formalizes Section 4 of `arXiv:2403.19701v1` (*General convolution sums involving
Fibonacci $m$-step numbers* by Robert Frontczak and Karol Gryszka):

* Section 4.1: Higher-order even and odd convolutions (`prod_consec_genSeries_even`,
  `higher_order_conv_even`, `higher_order_conv_odd`) reducing $2\ell$-fold and $(2\ell+1)$-fold
  convolutions to $\ell$-fold and $(\ell+1)$-fold convolutions, together with the three-term
  alternating corollary for `(F, T, Q)` (`conv_fib_trib_tetra_alt`).
* Section 4.2: General divisibility and block-sum regimes (`p ∣ m`, `p ∣ m + 1`, and
  `p = 2m + 2`), the block-sum lemma `sum_block_fibStep_eq_four_mul`, the Octanacci--Fibonacci
  convolution `conv_octa_fib`, the Hexanacci--Fibonacci convolution `conv_hexa_fib`, and the
  block identities `fib_block_eleven_mul`, `tetra_block_three_mul`, and `trib_block_eleven_mul`
  for $m + p \le 8$.

## Main declarations

* `Papers.arxiv_2403_19701.prod_consec_genSeries_even`, `higher_order_conv_even`,
  `higher_order_conv_odd`, `conv_fib_trib_tetra_alt`: Section 4.1 higher-order convolutions.
* `Papers.arxiv_2403_19701.genSeries_div_step`, `conv_hexa_tetra_remainder`, `conv_hexa_tetra`,
  `genSeries_div_step_succ`: Section 4.2 Cases 1 and 2 (`p ∣ m` and `p ∣ m + 1`).
* `Papers.arxiv_2403_19701.sum_block_fibStep_eq_four_mul`, `conv_octa_fib`,
  `conv_octa_fib_rat`: Section 4.2 Case 3 (`p = 2m + 2`) and Octanacci--Fibonacci convolution.
* `Papers.arxiv_2403_19701.fib_block_five_mul`, `conv_hexa_fib`, `conv_hexa_fib_rat`,
  `fib_block_eleven_mul`, `tetra_block_three_mul`, `trib_block_eleven_mul`: Section 4.2 special
  cases for $m + p \le 8$.

## Source correspondence

From `main.tex` (`arXiv:2403.19701v1`):
* Theorem `\label{th:general_conv_lots_of_seq}` (`\label{eq:general_conv_v2_even}`, lines
  1022--1033): `higher_order_conv_even`,
  `higher_order_conv_odd`.
* Corollary (lines 1049--1054): `conv_fib_trib_tetra_alt`.
* Equation `\label{eq:conv_p|m}` (line 1087) and Example `\label{eq:conv_sum_sQ}`
  (lines 1102--1112): `genSeries_div_step`, `conv_hexa_tetra_remainder`, `conv_hexa_tetra`.
* Equations (lines 1116--1126): `genSeries_div_step_succ`.
* Lemma `\label{eq:sum_F_n^m=4F_n+2m}` (lines 1140--1145): `sum_block_fibStep_eq_four_mul`.
* Example `\label{eq:conv_F&Oct}` (lines 1162--1173): `conv_octa_fib`, `conv_octa_fib_rat`.
* Theorem `\label{eq:conv_sF}` (lines 1179--1184) and Equation `\label{eq:F_j+...+F_j+5=5Fj+4}`
  (line 1198): `fib_block_five_mul`, `conv_hexa_fib`, `conv_hexa_fib_rat`.
* Equations `\label{eq:weird_sums_1}`, `\label{eq:weird_sums_3}`
  (lines 1217--1219): `fib_block_eleven_mul`, `tetra_block_three_mul`, `trib_block_eleven_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_19701

open PowerSeries

/-- Generating-function product identity for `2 * l` consecutive $m$-step Fibonacci series in
`ℤ⟦X⟧` (`1 ≤ l`, `1 ≤ m`):
`X^{l(m+l-1)} ∏_{j=0}^{2l-1} F^{(m+j)}(X) = ∏_{j=0}^{l-1} (F^{(m+2j+1)}(X) - F^{(m+2j)}(X))`. -/
theorem prod_consec_genSeries_even :
    ∀ (l m : ℕ), 1 ≤ l → 1 ≤ m →
      (X : PowerSeries ℤ) ^ (l * (m + l - 1)) *
          ∏ j : Fin (2 * l), FSeries (m + j.1) =
        ∏ j : Fin l, (FSeries (m + 2 * j.1 + 1) - FSeries (m + 2 * j.1))
  | 0, _, hl, _ => by omega
  | 1, m, _, hm => by
    have hexp : 1 * (m + 1 - 1) = m := by omega
    rw [hexp, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Fin.val_zero, Fin.val_one, add_zero, mul_zero]
    rw [← mul_assoc, ← FSeries_succ_sub_eq hm]
  | k + 2, m, _, hm => by
    have hk1 : 1 ≤ k + 1 := by omega
    have ih := prod_consec_genSeries_even (k + 1) m hk1 hm
    have hexp :
        (k + 2) * (m + (k + 2) - 1) = (k + 1) * (m + (k + 1) - 1) + (m + 2 * (k + 1)) := by
      have h1 : m + (k + 2) - 1 = m + k + 1 := by omega
      have h2 : m + (k + 1) - 1 = m + k := by omega
      rw [h1, h2]
      ring
    have h2l : 2 * (k + 2) = (2 * (k + 1) + 1) + 1 := by omega
    have hprodL :
        ∏ j : Fin (2 * (k + 2)), FSeries (m + j.1) =
          (∏ j : Fin (2 * (k + 1)), FSeries (m + j.1)) *
            FSeries (m + 2 * (k + 1)) * FSeries (m + 2 * (k + 1) + 1) := by
      rw [h2l, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ← add_assoc]
    have hprodR :
        ∏ j : Fin (k + 2), (FSeries (m + 2 * j.1 + 1) - FSeries (m + 2 * j.1)) =
          (∏ j : Fin (k + 1), (FSeries (m + 2 * j.1 + 1) - FSeries (m + 2 * j.1))) *
            (FSeries (m + 2 * (k + 1) + 1) - FSeries (m + 2 * (k + 1))) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    rw [hexp, pow_add, hprodL, hprodR, ← ih,
      FSeries_succ_sub_eq (show 1 ≤ m + 2 * (k + 1) by omega)]
    ring

/-- Even-order higher convolution identity (Theorem `th:general_conv_lots_of_seq`,
`eq:general_conv_v2_even`) for `1 ≤ l`, `1 ≤ m`, and `l * (m + l - 1) ≤ n`. -/
theorem higher_order_conv_even {l m n : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple (2 * l) (n - l * (m + l - 1)),
        ∏ j : Fin (2 * l), (fibStep (m + j.1) (k j) : ℤ) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple l n,
        ∏ j : Fin l,
          ((fibStep (m + 2 * j.1 + 1) (k j) : ℤ) - (fibStep (m + 2 * j.1) (k j) : ℤ)) := by
  have hgf := congrArg (coeff n) (prod_consec_genSeries_even l m hl hm)
  have h0 : coeff 0 (∏ j : Fin (2 * l), FSeries (m + j.1)) = 0 := by
    have hi0 : (⟨0, by omega⟩ : Fin (2 * l)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hi0, coeff_mul]
    simp
  rw [coeff_X_pow_mul_of_coeff_zero h0, coeff_prod_eq_sum_antidiagonalTuple,
    coeff_prod_eq_sum_antidiagonalTuple] at hgf
  simpa only [coeff_fibStepGenSeries, map_sub] using hgf

/-- Odd-order higher convolution identity (Theorem `th:general_conv_lots_of_seq`,
`eq:general_conv_v2_odd`) for `1 ≤ l` and `1 ≤ m`. -/
theorem higher_order_conv_odd {l m n : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple (2 * l + 1) (n - l * (m + l - 1)),
        ∏ j : Fin (2 * l + 1), (fibStep (m + j.1) (k j) : ℤ) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple (l + 1) n,
        (fibStep (m + 2 * l) (k (Fin.last l)) : ℤ) *
          ∏ j : Fin l,
            ((fibStep (m + 2 * j.1 + 1) (k (Fin.castSucc j)) : ℤ) -
              (fibStep (m + 2 * j.1) (k (Fin.castSucc j)) : ℤ)) := by
  have hgf0 := congrArg (· * FSeries (m + 2 * l)) (prod_consec_genSeries_even l m hl hm)
  have hgf :
      (X : PowerSeries ℤ) ^ (l * (m + l - 1)) *
          ∏ j : Fin (2 * l + 1), FSeries (m + j.1) =
        ∏ j : Fin (l + 1),
          if h : j.1 < l then
            FSeries (m + 2 * j.1 + 1) - FSeries (m + 2 * j.1)
          else
            FSeries (m + 2 * l) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
    rw [← mul_assoc, hgf0]
  have h0 : coeff 0 (∏ j : Fin (2 * l + 1), FSeries (m + j.1)) = 0 := by
    have hi0 : (⟨0, by omega⟩ : Fin (2 * l + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hi0, coeff_mul]
    simp
  have hcoeff := congrArg (coeff n) hgf
  rw [coeff_X_pow_mul_of_coeff_zero h0, coeff_prod_eq_sum_antidiagonalTuple,
    coeff_prod_eq_sum_antidiagonalTuple] at hcoeff
  simp only [coeff_fibStepGenSeries] at hcoeff
  refine hcoeff.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
    coeff_fibStepGenSeries, map_sub]
  ring

/-- Three-term convolution of `(F, T, Q)` expressed via differences `(T - F)` and `(Q - T)`
(Section 4.1 unlabelled Corollary, lines 1049--1054). -/
theorem conv_fib_trib_tetra_alt (n : ℕ) :
    (∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 2),
        (fib (k 0) : ℤ) * (trib (k 1) : ℤ) * (tetra (k 2) : ℤ) =
      ∑ j ∈ Finset.Iic n, ((trib j : ℤ) - (fib j : ℤ)) * (tetra (n - j) : ℤ)) ∧
    (∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 2),
        (fib (k 0) : ℤ) * (trib (k 1) : ℤ) * (tetra (k 2) : ℤ) =
      ∑ j ∈ Finset.Iic (n + 1), (fib (n + 1 - j) : ℤ) * ((tetra j : ℤ) - (trib j : ℤ))) := by
  have hft : (X : PowerSeries ℤ) ^ 2 * fibGen * tribGen = tribGen - fibGen := by
    simpa [fibGen, tribGen] using (FSeries_succ_sub_eq (show 1 ≤ 2 by omega)).symm
  have htq : (X : PowerSeries ℤ) ^ 3 * tribGen * tetraGen = tetraGen - tribGen := by
    simpa [tribGen, tetraGen] using (FSeries_succ_sub_eq (show 1 ≤ 3 by omega)).symm
  have hgf1 :
      (X : PowerSeries ℤ) ^ 2 * (fibGen * tribGen * tetraGen) =
        (tribGen - fibGen) * tetraGen := by
    linear_combination tetraGen * hft
  have hgf3 :
      (X : PowerSeries ℤ) ^ 3 * (fibGen * tribGen * tetraGen) =
        fibGen * (tetraGen - tribGen) := by
    linear_combination fibGen * htq
  have h0 : coeff 0 (fibGen * tribGen * tetraGen) = 0 := by
    simp [coeff_mul]
  refine ⟨?_, ?_⟩
  · have hc := congrArg (coeff n) hgf1
    rw [coeff_X_pow_mul_of_coeff_zero h0, coeff_mul₃_eq_sum_antidiagonalTuple,
      coeff_mul_eq_sum_Iic] at hc
    simpa [fibGen, tribGen, tetraGen, coeff_fibStepGenSeries, map_sub,
      Nat.fibStep_two_left, trib, tetra, trib_def, Nat.tetranacci_def] using hc
  · have hc := congrArg (coeff (n + 1)) hgf3
    rw [coeff_X_pow_mul_of_coeff_zero h0, show n + 1 - 3 = n - 2 by omega,
      coeff_mul₃_eq_sum_antidiagonalTuple, coeff_mul_eq_sum_Iic] at hc
    simp only [fibGen, tribGen, tetraGen, coeff_fibStepGenSeries, map_sub,
      Nat.fibStep_two_left, ← trib_def, ← Nat.tetranacci_def] at hc
    refine hc.trans ?_
    refine Finset.sum_bij (fun j _ ↦ n + 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Iic] at hj ⊢
      omega
    · simp only [Finset.mem_Iic] at hj₁ hj₂
      omega
    · simp only [Finset.mem_Iic] at hj
      refine ⟨n + 1 - j, Finset.mem_Iic.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Iic] at hj
      have hsub : n + 1 - (n + 1 - j) = j := by omega
      rw [hsub]

/-- Section 4.2 Case 1 (`p ∣ m`, Equation `\label{eq:conv_p|m}`): for `1 ≤ l` and `1 ≤ p`,
`(∑_{j=0}^{l-1} X^{j*p}) (F^{((l+1)p)}(X) - F^{(lp)}(X)) =
  (∑_{k=lp}^{2lp-1} X^k) F^{(lp)}(X) F^{((l+1)p)}(X)`. -/
theorem genSeries_div_step {l p : ℕ} (hl : 1 ≤ l) (hp : 1 ≤ p) :
    (∑ j ∈ Finset.range l, (X : PowerSeries ℤ) ^ (j * p)) *
        (FSeries ((l + 1) * p) - FSeries (l * p)) =
      (∑ k ∈ Finset.Icc (l * p) (2 * l * p - 1), (X : PowerSeries ℤ) ^ k) *
        FSeries (l * p) * FSeries ((l + 1) * p) := by
  have hsub := FSeries_add_sub_eq (show 1 ≤ l * p by nlinarith) p
  rw [show l * p + p = (l + 1) * p by ring] at hsub
  rw [hsub, ← mul_assoc, ← mul_assoc]
  congr 2
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun jr _ ↦ l * p + (jr.1 * p + jr.2))
    (fun jr hjr ↦ ?_)
    (fun jr₁ hjr₁ jr₂ hjr₂ h ↦ ?_)
    (fun k hk ↦ ?_)
    (fun jr _ ↦ ?_)
  · simp only [Finset.mem_product, Finset.mem_range] at hjr
    simp only [Finset.mem_Icc]
    have h1' : jr.1 ≤ l - 1 := by omega
    have h2' : jr.2 ≤ p - 1 := by omega
    have hle : jr.1 * p + jr.2 ≤ (l - 1) * p + (p - 1) := by nlinarith
    have hbound : l * p + ((l - 1) * p + (p - 1)) ≤ 2 * l * p - 1 := by
      have h1 : (l - 1) * p + p = l * p := by
        cases l with
        | zero => omega
        | succ l' => simp [Nat.add_mul]
      have h2 : 2 * l * p = l * p + l * p := by ring
      omega
    omega
  · simp only [Finset.mem_product, Finset.mem_range] at hjr₁ hjr₂
    have hq : jr₁.1 = jr₂.1 := by nlinarith
    have hr : jr₁.2 = jr₂.2 := by nlinarith
    exact Prod.ext hq hr
  · simp only [Finset.mem_Icc] at hk
    have h2lp : 2 * l * p = l * p + l * p := by ring
    rw [h2lp] at hk
    have hp0 : 0 < p := by omega
    have hlp0 : 0 < l * p := by nlinarith
    refine ⟨((k - l * p) / p, (k - l * p) % p), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      have hk_lt : k - l * p < l * p := by omega
      have hq_lt : (k - l * p) / p < l := by
        rw [Nat.div_lt_iff_lt_mul hp0]
        exact hk_lt
      exact ⟨hq_lt, Nat.mod_lt _ hp0⟩
    · dsimp only
      have hdiv := Nat.div_add_mod (k - l * p) p
      rw [mul_comm ((k - l * p) / p) p]
      omega
  · rw [← pow_add]
    congr 1
    ring

/-- Section 4.2 Case 2 (`p ∣ m + 1`, lines 1116--1126): for `1 ≤ l`, `1 ≤ p`, and `2 ≤ l * p`,
`(∑_{j=0}^{l-1} X^{j*p}) (F^{((l+1)p-1)}(X) - F^{(lp-1)}(X)) =
  (∑_{k=lp-1}^{2lp-2} X^k) F^{(lp-1)}(X) F^{((l+1)p-1)}(X)`. -/
theorem genSeries_div_step_succ {l p : ℕ} (hl : 1 ≤ l) (hp : 1 ≤ p) (hlp : 2 ≤ l * p) :
    (∑ j ∈ Finset.range l, (X : PowerSeries ℤ) ^ (j * p)) *
        (FSeries ((l + 1) * p - 1) - FSeries (l * p - 1)) =
      (∑ k ∈ Finset.Icc (l * p - 1) (2 * l * p - 2), (X : PowerSeries ℤ) ^ k) *
        FSeries (l * p - 1) * FSeries ((l + 1) * p - 1) := by
  have hsub := FSeries_add_sub_eq (show 1 ≤ l * p - 1 by omega) p
  rw [show l * p - 1 + p = (l + 1) * p - 1 by
    have : (l + 1) * p = l * p + p := by ring
    omega] at hsub
  rw [hsub, ← mul_assoc, ← mul_assoc]
  congr 2
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun jr _ ↦ (l * p - 1) + (jr.1 * p + jr.2))
    (fun jr hjr ↦ ?_)
    (fun jr₁ hjr₁ jr₂ hjr₂ h ↦ ?_)
    (fun k hk ↦ ?_)
    (fun jr _ ↦ ?_)
  · simp only [Finset.mem_product, Finset.mem_range] at hjr
    simp only [Finset.mem_Icc]
    have h1' : jr.1 ≤ l - 1 := by omega
    have h2' : jr.2 ≤ p - 1 := by omega
    have hle : jr.1 * p + jr.2 ≤ (l - 1) * p + (p - 1) := by nlinarith
    have hbound : (l * p - 1) + ((l - 1) * p + (p - 1)) ≤ 2 * l * p - 2 := by
      have h1 : (l - 1) * p + p = l * p := by
        cases l with
        | zero => omega
        | succ l' => simp [Nat.add_mul]
      have h2 : 2 * l * p = l * p + l * p := by ring
      omega
    omega
  · simp only [Finset.mem_product, Finset.mem_range] at hjr₁ hjr₂
    have hq : jr₁.1 = jr₂.1 := by nlinarith
    have hr : jr₁.2 = jr₂.2 := by nlinarith
    exact Prod.ext hq hr
  · simp only [Finset.mem_Icc] at hk
    have h2lp : 2 * l * p = l * p + l * p := by ring
    rw [h2lp] at hk
    have hp0 : 0 < p := by omega
    refine ⟨((k - (l * p - 1)) / p, (k - (l * p - 1)) % p), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      have hk_lt : k - (l * p - 1) < l * p := by omega
      have hq_lt : (k - (l * p - 1)) / p < l := by
        rw [Nat.div_lt_iff_lt_mul hp0]
        exact hk_lt
      exact ⟨hq_lt, Nat.mod_lt _ hp0⟩
    · dsimp only
      have hdiv := Nat.div_add_mod (k - (l * p - 1)) p
      rw [mul_comm ((k - (l * p - 1)) / p) p]
      omega
  · rw [← pow_add]
    congr 1
    ring

/-- Example `\label{eq:conv_sum_sQ}` (lines 1102--1112): for `7 ≤ n`,
`s_{n-2} - Q_{n-2} + s_n - Q_n = ∑_{j=0}^{n-7} s_j Q_{n-3-j} + 2 s_{n-6} + s_{n-5}`. -/
theorem conv_hexa_tetra_remainder {n : ℕ} (hn : 7 ≤ n) :
    (hexa (n - 2) : ℤ) - (tetra (n - 2) : ℤ) + (hexa n : ℤ) - (tetra n : ℤ) =
      (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 3 - j) : ℤ)) +
        2 * (hexa (n - 6) : ℤ) + (hexa (n - 5) : ℤ) := by
  have hgf := genSeries_div_step (l := 2) (p := 2) (by omega) (by omega)
  have hrange : (∑ j ∈ Finset.range 2, (X : PowerSeries ℤ) ^ (j * 2)) = 1 + X ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hicc :
      (∑ k ∈ Finset.Icc (2 * 2) (2 * 2 * 2 - 1), (X : PowerSeries ℤ) ^ k) =
        X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 := by
    rw [show Finset.Icc (2 * 2) (2 * 2 * 2 - 1) = ({4, 5, 6, 7} : Finset ℕ) by decide]
    simp [add_assoc]
  rw [hrange, hicc] at hgf
  have h0 : coeff 0 (tetraGen * hexaGen) = 0 := by simp [coeff_mul]
  have h0diff : coeff 0 (hexaGen - tetraGen) = 0 := by simp
  have hgf' :
      (hexaGen - tetraGen) + (X : PowerSeries ℤ) ^ 2 * (hexaGen - tetraGen) =
        (X : PowerSeries ℤ) ^ 4 * (tetraGen * hexaGen) +
          (X : PowerSeries ℤ) ^ 5 * (tetraGen * hexaGen) +
          (X : PowerSeries ℤ) ^ 6 * (tetraGen * hexaGen) +
          (X : PowerSeries ℤ) ^ 7 * (tetraGen * hexaGen) := by
    have h4 : (2 * 2 : ℕ) = 4 := rfl
    have h6 : ((2 + 1) * 2 : ℕ) = 6 := rfl
    rw [h4, h6] at hgf
    calc
      (hexaGen - tetraGen) + (X : PowerSeries ℤ) ^ 2 * (hexaGen - tetraGen)
        = (1 + (X : PowerSeries ℤ) ^ 2) * (FSeries 6 - FSeries 4) := by
          simp only [hexaGen, tetraGen]; ring
      _ = (X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) * FSeries 4 * FSeries 6 := hgf
      _ = (X : PowerSeries ℤ) ^ 4 * (tetraGen * hexaGen) +
            (X : PowerSeries ℤ) ^ 5 * (tetraGen * hexaGen) +
            (X : PowerSeries ℤ) ^ 6 * (tetraGen * hexaGen) +
            (X : PowerSeries ℤ) ^ 7 * (tetraGen * hexaGen) := by
          simp only [hexaGen, tetraGen]; ring
  have hc := congrArg (coeff n) hgf'
  simp only [map_add, map_sub, coeff_X_pow_mul_of_coeff_zero h0diff,
    coeff_X_pow_mul_of_coeff_zero h0, coeff_fibStepGenSeries, coeff_mul_eq_sum_Iic,
    ← Nat.tetranacci_def] at hc
  change (hexa n : ℤ) - (tetra n : ℤ) + ((hexa (n - 2) : ℤ) - (tetra (n - 2) : ℤ)) =
    (∑ j ∈ Finset.Iic (n - 4), (tetra j : ℤ) * (hexa (n - 4 - j) : ℤ)) +
      (∑ j ∈ Finset.Iic (n - 5), (tetra j : ℤ) * (hexa (n - 5 - j) : ℤ)) +
      (∑ j ∈ Finset.Iic (n - 6), (tetra j : ℤ) * (hexa (n - 6 - j) : ℤ)) +
      (∑ j ∈ Finset.Iic (n - 7), (tetra j : ℤ) * (hexa (n - 7 - j) : ℤ)) at hc
  have hsplit :
      (∑ j ∈ Finset.Iic (n - 4), (tetra j : ℤ) * (hexa (n - 4 - j) : ℤ)) +
        (∑ j ∈ Finset.Iic (n - 5), (tetra j : ℤ) * (hexa (n - 5 - j) : ℤ)) +
        (∑ j ∈ Finset.Iic (n - 6), (tetra j : ℤ) * (hexa (n - 6 - j) : ℤ)) +
        (∑ j ∈ Finset.Iic (n - 7), (tetra j : ℤ) * (hexa (n - 7 - j) : ℤ)) =
      (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 3 - j) : ℤ)) +
        2 * (hexa (n - 6) : ℤ) + (hexa (n - 5) : ℤ) := by
    have hrev : ∀ m : ℕ,
        ∑ j ∈ Finset.Iic m, (tetra j : ℤ) * (hexa (m - j) : ℤ) =
          ∑ j ∈ Finset.Iic m, (hexa j : ℤ) * (tetra (m - j) : ℤ) := by
      intro m
      refine Finset.sum_bij (fun j _ ↦ m - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_Iic] at hj ⊢; omega
      · simp only [Finset.mem_Iic] at hj₁ hj₂; omega
      · simp only [Finset.mem_Iic] at hj
        refine ⟨m - j, Finset.mem_Iic.mpr (by omega), by omega⟩
      · simp only [Finset.mem_Iic] at hj
        rw [show m - (m - j) = j by omega, mul_comm]
    rw [hrev (n - 4), hrev (n - 5), hrev (n - 6), hrev (n - 7)]
    have hs4 :
        ∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (tetra (n - 4 - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 4 - j) : ℤ)) +
            (hexa (n - 6) : ℤ) * (tetra 2 : ℤ) +
            (hexa (n - 5) : ℤ) * (tetra 1 : ℤ) +
            (hexa (n - 4) : ℤ) * (tetra 0 : ℤ) := by
      have hi1 : Finset.Iic (n - 4) = insert (n - 4) (Finset.Iic (n - 5)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have hi2 : Finset.Iic (n - 5) = insert (n - 5) (Finset.Iic (n - 6)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have hi3 : Finset.Iic (n - 6) = insert (n - 6) (Finset.Iic (n - 7)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [hi1, Finset.sum_insert (by simp; omega), hi2, Finset.sum_insert (by simp; omega),
        hi3, Finset.sum_insert (by simp; omega)]
      rw [show n - 4 - (n - 4) = 0 by omega, show n - 4 - (n - 5) = 1 by omega,
        show n - 4 - (n - 6) = 2 by omega]
      ring
    have hs5 :
        ∑ j ∈ Finset.Iic (n - 5), (hexa j : ℤ) * (tetra (n - 5 - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 5 - j) : ℤ)) +
            (hexa (n - 6) : ℤ) * (tetra 1 : ℤ) +
            (hexa (n - 5) : ℤ) * (tetra 0 : ℤ) := by
      have hi2 : Finset.Iic (n - 5) = insert (n - 5) (Finset.Iic (n - 6)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have hi3 : Finset.Iic (n - 6) = insert (n - 6) (Finset.Iic (n - 7)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [hi2, Finset.sum_insert (by simp; omega), hi3, Finset.sum_insert (by simp; omega)]
      rw [show n - 5 - (n - 5) = 0 by omega, show n - 5 - (n - 6) = 1 by omega]
      ring
    have hs6 :
        ∑ j ∈ Finset.Iic (n - 6), (hexa j : ℤ) * (tetra (n - 6 - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 6 - j) : ℤ)) +
            (hexa (n - 6) : ℤ) * (tetra 0 : ℤ) := by
      have hi3 : Finset.Iic (n - 6) = insert (n - 6) (Finset.Iic (n - 7)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [hi3, Finset.sum_insert (by simp; omega), show n - 6 - (n - 6) = 0 by omega]
      ring
    rw [hs4, hs5, hs6]
    have hcomb :
        (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 4 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 5 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 6 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 7 - j) : ℤ)) =
        ∑ j ∈ Finset.Iic (n - 7), (hexa j : ℤ) * (tetra (n - 3 - j) : ℤ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Iic] at hj
      have hrec := Nat.tetranacci_add_four (n - 7 - j)
      have h0' : n - 7 - j + 4 = n - 3 - j := by omega
      have h1' : n - 7 - j + 3 = n - 4 - j := by omega
      have h2' : n - 7 - j + 2 = n - 5 - j := by omega
      have h3' : n - 7 - j + 1 = n - 6 - j := by omega
      rw [h0', h1', h2', h3'] at hrec
      have hrecZ : (tetra (n - 3 - j) : ℤ) =
          (tetra (n - 4 - j) : ℤ) + (tetra (n - 5 - j) : ℤ) +
            (tetra (n - 6 - j) : ℤ) + (tetra (n - 7 - j) : ℤ) := by
        exact_mod_cast hrec
      rw [hrecZ]
      ring
    simp only [tetra, Nat.tetranacci_zero, Nat.tetranacci_one, Nat.tetranacci_two,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
    linarith [hcomb]
  linarith [hc, hsplit]

private theorem fib_small_vals :
    fib 0 = 0 ∧ fib 1 = 1 ∧ fib 2 = 1 ∧ fib 3 = 2 ∧
      fib 4 = 3 ∧ fib 5 = 5 ∧ fib 6 = 8 ∧ fib 7 = 13 := by
  have h2 : Nat.fib 2 = 1 := rfl
  have h3 : Nat.fib 3 = 2 := by rw [show 3 = 1 + 2 from rfl, Nat.fib_add_two]; rfl
  have h4 : Nat.fib 4 = 3 := by rw [show 4 = 2 + 2 from rfl, Nat.fib_add_two, h3, h2]
  have h5 : Nat.fib 5 = 5 := by rw [show 5 = 3 + 2 from rfl, Nat.fib_add_two, h4, h3]
  have h6 : Nat.fib 6 = 8 := by rw [show 6 = 4 + 2 from rfl, Nat.fib_add_two, h5, h4]
  have h7 : Nat.fib 7 = 13 := by rw [show 7 = 5 + 2 from rfl, Nat.fib_add_two, h6, h5]
  exact ⟨rfl, rfl, h2, h3, h4, h5, h6, h7⟩

private theorem hexa_small_vals :
    hexa 0 = 0 ∧ hexa 1 = 1 ∧ hexa 2 = 1 ∧ hexa 3 = 2 ∧
      hexa 4 = 4 ∧ hexa 5 = 8 ∧ hexa 6 = 16 ∧ hexa 7 = 32 := by
  have h0 : Nat.fibStep 6 0 = 0 := Nat.fibStep_zero_right 6
  have h1 : Nat.fibStep 6 1 = 1 := Nat.fibStep_one_right (by omega)
  have hIcc : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  have h2 : Nat.fibStep 6 2 = 1 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1]
  have h3 : Nat.fibStep 6 3 = 2 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1, h2]
  have h4 : Nat.fibStep 6 4 = 4 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1, h2, h3]
  have h5 : Nat.fibStep 6 5 = 8 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1, h2, h3, h4]
  have h6 : Nat.fibStep 6 6 = 16 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1, h2, h3, h4, h5]
  have h7 : Nat.fibStep 6 7 = 32 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h1, h2, h3, h4, h5, h6]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem octa_small_vals :
    octa 0 = 0 ∧ octa 1 = 1 ∧ octa 2 = 1 ∧ octa 3 = 2 ∧
      octa 4 = 4 ∧ octa 5 = 8 ∧ octa 6 = 16 := by
  have h0 : Nat.fibStep 8 0 = 0 := Nat.fibStep_zero_right 8
  have h1 : Nat.fibStep 8 1 = 1 := Nat.fibStep_one_right (by omega)
  have hIcc : Finset.Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  have h2 : Nat.fibStep 8 2 = 1 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1]
  have h3 : Nat.fibStep 8 3 = 2 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1, h2]
  have h4 : Nat.fibStep 8 4 = 4 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1, h2, h3]
  have h5 : Nat.fibStep 8 5 = 8 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1, h2, h3, h4]
  have h6 : Nat.fibStep 8 6 = 16 := by
    rw [Nat.fibStep_of_two_le (by omega) (by omega), hIcc]; simp [h0, h1, h2, h3, h4, h5]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Closed-form convolution of Hexanacci and Tetranacci numbers for all `n : ℕ`
(completing Example `\label{eq:conv_sum_sQ}`):
`∑_{j=0}^n s_j Q_{n-j} = s_{n+3} + s_{n+1} + s_{n-1} - Q_{n+3} - Q_{n+1}`. -/
theorem conv_hexa_tetra (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (hexa j : ℤ) * (tetra (n - j) : ℤ) =
      (hexa (n + 3) : ℤ) + (hexa (n + 1) : ℤ) + (hexa (n - 1) : ℤ) -
        (tetra (n + 3) : ℤ) - (tetra (n + 1) : ℤ) := by
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n
    · rw [show Finset.Iic 0 = ({0} : Finset ℕ) by decide]
      simp [hexa_small_vals, tetra]
    · rw [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
      simp [hexa_small_vals, tetra]
    · rw [show Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) by decide]
      simp [hexa_small_vals, tetra]
    · rw [show Finset.Iic 3 = ({0, 1, 2, 3} : Finset ℕ) by decide]
      simp [hexa_small_vals, tetra]
  · have hrem := conv_hexa_tetra_remainder (n := n + 3) (by omega)
    rw [show n + 3 - 2 = n + 1 by omega, show n + 3 - 7 = n - 4 by omega,
      show n + 3 - 3 = n by omega, show n + 3 - 6 = n - 3 by omega,
      show n + 3 - 5 = n - 2 by omega] at hrem
    have htail :
        ∑ j ∈ Finset.Iic n, (hexa j : ℤ) * (tetra (n - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (tetra (n - j) : ℤ)) +
            (hexa (n - 3) : ℤ) * (tetra 3 : ℤ) +
            (hexa (n - 2) : ℤ) * (tetra 2 : ℤ) +
            (hexa (n - 1) : ℤ) * (tetra 1 : ℤ) +
            (hexa n : ℤ) * (tetra 0 : ℤ) := by
      have hi0 : Finset.Iic n = insert n (Finset.Iic (n - 1)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have hi1 : Finset.Iic (n - 1) = insert (n - 1) (Finset.Iic (n - 2)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have hi2 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have hi3 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [hi0, Finset.sum_insert (by simp; omega), hi1, Finset.sum_insert (by simp; omega),
        hi2, Finset.sum_insert (by simp; omega), hi3, Finset.sum_insert (by simp; omega)]
      rw [show n - n = 0 by omega, show n - (n - 1) = 1 by omega,
        show n - (n - 2) = 2 by omega, show n - (n - 3) = 3 by omega]
      ring
    simp only [tetra, Nat.tetranacci_zero, Nat.tetranacci_one, Nat.tetranacci_two,
      Nat.tetranacci_three, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
      add_zero] at htail
    linarith [hrem, htail]

/-- Block-sum lemma `\label{eq:sum_F_n^m=4F_n+2m}` (lines 1140--1145): for `2 ≤ m` and `n : ℕ`,
`∑_{k=0}^{2m+1} F_{n+k}^{(m)} = 4 F_{n+2m}^{(m)}`. -/
theorem sum_block_fibStep_eq_four_mul {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Iic (2 * m + 1), fibStep m (n + k) = 4 * fibStep m (n + 2 * m) := by
  have hm1 : 1 ≤ m := by omega
  have hrec0 : fibStep m (n + 2 * m) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 * m - j) :=
    Nat.fibStep_of_two_le hm1 (by omega)
  have hrec1 :
      fibStep m (n + 2 * m + 1) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 * m + 1 - j) :=
    Nat.fibStep_of_two_le hm1 (by omega)
  have hsum0 :
      ∑ k ∈ Finset.Iic (m - 1), fibStep m (n + k) =
        ∑ j ∈ Finset.Icc 1 m, fibStep m (n + m - j) := by
    refine Finset.sum_bij (fun k _ ↦ m - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_Iic] at hk; simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Iic] at hk₁ hk₂; omega
    · simp only [Finset.mem_Icc] at hj
      refine ⟨m - j, Finset.mem_Iic.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Iic] at hk
      congr 1; omega
  have hsum1 :
      ∑ k ∈ Finset.Icc m (2 * m - 1), fibStep m (n + k) =
        ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 * m - j) := by
    refine Finset.sum_bij (fun k _ ↦ 2 * m - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · simp only [Finset.mem_Icc] at hj
      refine ⟨2 * m - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Icc] at hk
      congr 1; omega
  have hsum2 :
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), fibStep m (n + k) =
        ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 * m + 1 - j) := by
    refine Finset.sum_bij (fun k _ ↦ 2 * m + 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · simp only [Finset.mem_Icc] at hj
      refine ⟨2 * m + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Icc] at hk
      congr 1; omega
  have hsplit_all :
      ∑ k ∈ Finset.Iic (2 * m + 1), fibStep m (n + k) =
        (∑ k ∈ Finset.Iic (m - 1), fibStep m (n + k)) +
          (∑ k ∈ Finset.Icc m (2 * m - 1), fibStep m (n + k)) +
          fibStep m (n + 2 * m) + fibStep m (n + 2 * m + 1) := by
    have hi1 : Finset.Iic (2 * m + 1) = insert (2 * m + 1) (Finset.Iic (2 * m)) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    have hi2 : Finset.Iic (2 * m) = insert (2 * m) (Finset.Iic (2 * m - 1)) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    have hunion : Finset.Iic (2 * m - 1) = Finset.Iic (m - 1) ∪ Finset.Icc m (2 * m - 1) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Iic (m - 1)) (Finset.Icc m (2 * m - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Iic, Finset.mem_Icc] at hk1 hk2; omega
    rw [hi1, Finset.sum_insert (by simp), hi2, Finset.sum_insert (by simp; omega),
      hunion, Finset.sum_union hdisj, show n + (2 * m + 1) = n + 2 * m + 1 by omega]
    omega
  have hsplit_two :
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), fibStep m (n + k) =
        (∑ k ∈ Finset.Icc (m + 1) (2 * m - 1), fibStep m (n + k)) + fibStep m (n + 2 * m) := by
    have hi : Finset.Icc (m + 1) (2 * m) = insert (2 * m) (Finset.Icc (m + 1) (2 * m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hi, Finset.sum_insert (by simp; omega)]
    omega
  have hsplit_m :
      ∑ k ∈ Finset.Icc m (2 * m - 1), fibStep m (n + k) =
        fibStep m (n + m) + ∑ k ∈ Finset.Icc (m + 1) (2 * m - 1), fibStep m (n + k) := by
    have hi : Finset.Icc m (2 * m - 1) = insert m (Finset.Icc (m + 1) (2 * m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hi, Finset.sum_insert (by simp)]
  have hrecm : fibStep m (n + m) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + m - j) :=
    Nat.fibStep_of_two_le hm1 (by omega)
  omega

/-- Octanacci--Fibonacci convolution identity (Example `\label{eq:conv_F&Oct}`, lines 1162--1173),
cleared of division over `ℤ`, valid for all `n : ℕ`:
`4 ∑_{j=0}^n O_j F_{n-j} = O_{n+3} - O_n + 2 O_{n-1} + O_{n-3} - F_{n+3}`. -/
theorem conv_octa_fib (n : ℕ) :
    4 * ∑ j ∈ Finset.Iic n, (octa j : ℤ) * (fib (n - j) : ℤ) =
      (octa (n + 3) : ℤ) - (octa n : ℤ) + 2 * (octa (n - 1) : ℤ) +
        (octa (n - 3) : ℤ) - (fib (n + 3) : ℤ) := by
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n
    · rw [show Finset.Iic 0 = ({0} : Finset ℕ) by decide]
      simp [octa_small_vals, fib_small_vals]
    · rw [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
      simp [octa_small_vals, fib_small_vals]
    · rw [show Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) by decide]
      simp [octa_small_vals, fib_small_vals]
    · rw [show Finset.Iic 3 = ({0, 1, 2, 3} : Finset ℕ) by decide]
      simp [octa_small_vals, fib_small_vals]
  · have hgf := FSeries_add_sub_eq (show 1 ≤ 2 by omega) 6
    have h0 : coeff 0 (fibGen * octaGen) = 0 := by simp [coeff_mul]
    have hc := congrArg (coeff (n + 3)) hgf
    have hrange :
        (∑ k ∈ Finset.range 6, (X : PowerSeries ℤ) ^ (2 + k)) =
          X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hrange] at hc
    simp only [add_mul, mul_assoc, map_add, map_sub, coeff_X_pow_mul_of_coeff_zero h0,
      coeff_fibStepGenSeries, coeff_mul_eq_sum_Iic] at hc
    have hblock :
        (∑ j ∈ Finset.Iic (n + 1), (fib j : ℤ) * (octa (n + 1 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic n, (fib j : ℤ) * (octa (n - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 1), (fib j : ℤ) * (octa (n - 1 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 2), (fib j : ℤ) * (octa (n - 2 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 3), (fib j : ℤ) * (octa (n - 3 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 4), (fib j : ℤ) * (octa (n - 4 - j) : ℤ)) =
        4 * (∑ j ∈ Finset.Iic n, (octa j : ℤ) * (fib (n - j) : ℤ)) +
          (octa n : ℤ) - 2 * (octa (n - 1) : ℤ) - (octa (n - 3) : ℤ) := by
      have hrev : ∀ m : ℕ,
          ∑ j ∈ Finset.Iic m, (fib j : ℤ) * (octa (m - j) : ℤ) =
            ∑ j ∈ Finset.Iic m, (octa j : ℤ) * (fib (m - j) : ℤ) := by
        intro m
        refine Finset.sum_bij (fun j _ ↦ m - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · simp only [Finset.mem_Iic] at hj ⊢; omega
        · simp only [Finset.mem_Iic] at hj₁ hj₂; omega
        · simp only [Finset.mem_Iic] at hj
          refine ⟨m - j, Finset.mem_Iic.mpr (by omega), by omega⟩
        · simp only [Finset.mem_Iic] at hj
          rw [show m - (m - j) = j by omega, mul_comm]
      rw [hrev (n + 1), hrev n, hrev (n - 1), hrev (n - 2), hrev (n - 3), hrev (n - 4)]
      have st0 :
          ∑ j ∈ Finset.Iic (n + 1), (octa j : ℤ) * (fib (n + 1 - j) : ℤ) =
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n + 1 - j) : ℤ)) +
              (octa (n - 3) : ℤ) * (fib 4 : ℤ) + (octa (n - 2) : ℤ) * (fib 3 : ℤ) +
              (octa (n - 1) : ℤ) * (fib 2 : ℤ) + (octa n : ℤ) * (fib 1 : ℤ) +
              (octa (n + 1) : ℤ) * (fib 0 : ℤ) := by
        have i0 : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i1 : Finset.Iic n = insert n (Finset.Iic (n - 1)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i2 : Finset.Iic (n - 1) = insert (n - 1) (Finset.Iic (n - 2)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i3 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        rw [i0, Finset.sum_insert (by simp), i1, Finset.sum_insert (by simp; omega),
          i2, Finset.sum_insert (by simp; omega), i3, Finset.sum_insert (by simp; omega),
          i4, Finset.sum_insert (by simp; omega)]
        rw [show n + 1 - (n + 1) = 0 by omega, show n + 1 - n = 1 by omega,
          show n + 1 - (n - 1) = 2 by omega, show n + 1 - (n - 2) = 3 by omega,
          show n + 1 - (n - 3) = 4 by omega]
        ring
      have stn :
          ∑ j ∈ Finset.Iic n, (octa j : ℤ) * (fib (n - j) : ℤ) =
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - j) : ℤ)) +
              (octa (n - 3) : ℤ) * (fib 3 : ℤ) + (octa (n - 2) : ℤ) * (fib 2 : ℤ) +
              (octa (n - 1) : ℤ) * (fib 1 : ℤ) + (octa n : ℤ) * (fib 0 : ℤ) := by
        have i1 : Finset.Iic n = insert n (Finset.Iic (n - 1)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i2 : Finset.Iic (n - 1) = insert (n - 1) (Finset.Iic (n - 2)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i3 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        rw [i1, Finset.sum_insert (by simp; omega), i2, Finset.sum_insert (by simp; omega),
          i3, Finset.sum_insert (by simp; omega), i4, Finset.sum_insert (by simp; omega)]
        rw [show n - n = 0 by omega, show n - (n - 1) = 1 by omega,
          show n - (n - 2) = 2 by omega, show n - (n - 3) = 3 by omega]
        ring
      have st1 :
          ∑ j ∈ Finset.Iic (n - 1), (octa j : ℤ) * (fib (n - 1 - j) : ℤ) =
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - 1 - j) : ℤ)) +
              (octa (n - 3) : ℤ) * (fib 2 : ℤ) + (octa (n - 2) : ℤ) * (fib 1 : ℤ) +
              (octa (n - 1) : ℤ) * (fib 0 : ℤ) := by
        have i2 : Finset.Iic (n - 1) = insert (n - 1) (Finset.Iic (n - 2)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i3 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        rw [i2, Finset.sum_insert (by simp; omega), i3, Finset.sum_insert (by simp; omega),
          i4, Finset.sum_insert (by simp; omega)]
        rw [show n - 1 - (n - 1) = 0 by omega, show n - 1 - (n - 2) = 1 by omega,
          show n - 1 - (n - 3) = 2 by omega]
        ring
      have st2 :
          ∑ j ∈ Finset.Iic (n - 2), (octa j : ℤ) * (fib (n - 2 - j) : ℤ) =
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - 2 - j) : ℤ)) +
              (octa (n - 3) : ℤ) * (fib 1 : ℤ) + (octa (n - 2) : ℤ) * (fib 0 : ℤ) := by
        have i3 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        rw [i3, Finset.sum_insert (by simp; omega), i4, Finset.sum_insert (by simp; omega)]
        rw [show n - 2 - (n - 2) = 0 by omega, show n - 2 - (n - 3) = 1 by omega]
        ring
      have st3 :
          ∑ j ∈ Finset.Iic (n - 3), (octa j : ℤ) * (fib (n - 3 - j) : ℤ) =
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - 3 - j) : ℤ)) +
              (octa (n - 3) : ℤ) * (fib 0 : ℤ) := by
        have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        rw [i4, Finset.sum_insert (by simp; omega), show n - 3 - (n - 3) = 0 by omega]
        ring
      have hcomb :
          (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n + 1 - j) : ℤ)) +
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - j) : ℤ)) +
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - 1 - j) : ℤ)) +
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - 2 - j) : ℤ)) +
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - 3 - j) : ℤ)) +
            (∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - 4 - j) : ℤ)) =
          4 * ∑ j ∈ Finset.Iic (n - 4), (octa j : ℤ) * (fib (n - j) : ℤ) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Iic] at hj
        have hb := sum_block_fibStep_eq_four_mul (m := 2) (by omega) (n - 4 - j)
        rw [show Finset.Iic (2 * 2 + 1) = ({0, 1, 2, 3, 4, 5} : Finset ℕ) by decide] at hb
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, Nat.fibStep_two_left, show ¬(0 : ℕ) = 1 by omega,
          show ¬(0 : ℕ) = 2 by omega, show ¬(0 : ℕ) = 3 by omega, show ¬(0 : ℕ) = 4 by omega,
          show ¬(0 : ℕ) = 5 by omega, show ¬(1 : ℕ) = 2 by omega, show ¬(1 : ℕ) = 3 by omega,
          show ¬(1 : ℕ) = 4 by omega, show ¬(1 : ℕ) = 5 by omega, show ¬(2 : ℕ) = 3 by omega,
          show ¬(2 : ℕ) = 4 by omega, show ¬(2 : ℕ) = 5 by omega, show ¬(3 : ℕ) = 4 by omega,
          show ¬(3 : ℕ) = 5 by omega, show ¬(4 : ℕ) = 5 by omega, or_self,
          not_false_eq_true] at hb
        rw [show n - 4 - j + 0 = n - 4 - j by omega, show n - 4 - j + 1 = n - 3 - j by omega,
          show n - 4 - j + 2 = n - 2 - j by omega, show n - 4 - j + 3 = n - 1 - j by omega,
          show n - 4 - j + 4 = n - j by omega, show n - 4 - j + 5 = n + 1 - j by omega] at hb
        have hbZ : (fib (n - 4 - j) : ℤ) + ((fib (n - 3 - j) : ℤ) + ((fib (n - 2 - j) : ℤ) +
            ((fib (n - 1 - j) : ℤ) + ((fib (n - j) : ℤ) + (fib (n + 1 - j) : ℤ))))) =
            4 * (fib (n - j) : ℤ) := by
          exact_mod_cast hb
        linear_combination (octa j : ℤ) * hbZ
      have hf0 : (fib 0 : ℤ) = 0 := by decide
      have hf1 : (fib 1 : ℤ) = 1 := by decide
      have hf2 : (fib 2 : ℤ) = 1 := by decide
      have hf3 : (fib 3 : ℤ) = 2 := by decide
      have hf4 : (fib 4 : ℤ) = 3 := by decide
      rw [st0, stn, st1, st2, st3]
      simp only [hf0, hf1, hf2, hf3, hf4, mul_zero, mul_one, add_zero]
      linarith [hcomb]
    have h2 : (fibStep (2 + 6) (n + 3) : ℤ) = (octa (n + 3) : ℤ) := rfl
    rw [show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega,
      show n + 3 - 4 = n - 1 by omega, show n + 3 - 5 = n - 2 by omega,
      show n + 3 - 6 = n - 3 by omega, show n + 3 - 7 = n - 4 by omega] at hc
    simp only [h2, Nat.fibStep_two_left] at hc
    change (octa (n + 3) : ℤ) - (fib (n + 3) : ℤ) =
      (∑ j ∈ Finset.Iic (n + 1), (fib j : ℤ) * (octa (n + 1 - j) : ℤ)) +
        (∑ j ∈ Finset.Iic n, (fib j : ℤ) * (octa (n - j) : ℤ)) +
        (∑ j ∈ Finset.Iic (n - 1), (fib j : ℤ) * (octa (n - 1 - j) : ℤ)) +
        (∑ j ∈ Finset.Iic (n - 2), (fib j : ℤ) * (octa (n - 2 - j) : ℤ)) +
        (∑ j ∈ Finset.Iic (n - 3), (fib j : ℤ) * (octa (n - 3 - j) : ℤ)) +
        (∑ j ∈ Finset.Iic (n - 4), (fib j : ℤ) * (octa (n - 4 - j) : ℤ)) at hc
    linarith [hc, hblock]

/-- Octanacci--Fibonacci convolution identity in `ℚ` (Example `\label{eq:conv_F&Oct}`). -/
theorem conv_octa_fib_rat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (octa j : ℚ) * (fib (n - j) : ℚ) =
      ((octa (n + 3) : ℚ) - (octa n : ℚ) + 2 * (octa (n - 1) : ℚ) +
        (octa (n - 3) : ℚ) - (fib (n + 3) : ℚ)) / 4 := by
  have hz : (4 : ℚ) * ∑ j ∈ Finset.Iic n, (octa j : ℚ) * (fib (n - j) : ℚ) =
      (octa (n + 3) : ℚ) - (octa n : ℚ) + 2 * (octa (n - 1) : ℚ) +
        (octa (n - 3) : ℚ) - (fib (n + 3) : ℚ) := by
    exact_mod_cast conv_octa_fib n
  linarith

/-- Fibonacci weighted six-term block identity (`\label{eq:F_j+...+F_j+5=5Fj+4}`, line 1198):
`F_n + F_{n+1} + 2 F_{n+2} + 2 F_{n+3} + F_{n+4} + F_{n+5} = 5 F_{n+4}`. -/
theorem fib_block_five_mul (n : ℕ) :
    fib n + fib (n + 1) + 2 * fib (n + 2) + 2 * fib (n + 3) + fib (n + 4) + fib (n + 5) =
      5 * fib (n + 4) := by
  have h2 := Nat.fib_add_two (n := n)
  have h3 := Nat.fib_add_two (n := n + 1)
  have h4 := Nat.fib_add_two (n := n + 2)
  have h5 := Nat.fib_add_two (n := n + 3)
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] at h3
  rw [show n + 2 + 1 = n + 3 by omega, show n + 2 + 2 = n + 4 by omega] at h4
  rw [show n + 3 + 1 = n + 4 by omega, show n + 3 + 2 = n + 5 by omega] at h5
  simp only [fib] at *
  omega

/-- Hexanacci--Fibonacci convolution identity (Theorem `\label{eq:conv_sF}`, lines 1179--1184),
cleared of division over `ℤ`, valid for `3 ≤ n`:
`5 ∑_{j=0}^n s_j F_{n-j} = s_{n+3} + s_{n+1} - s_n + 3 s_{n-1} + s_{n-3} - F_{n+3} - F_{n+1}`. -/
theorem conv_hexa_fib {n : ℕ} (hn : 3 ≤ n) :
    5 * ∑ j ∈ Finset.Iic n, (hexa j : ℤ) * (fib (n - j) : ℤ) =
      (hexa (n + 3) : ℤ) + (hexa (n + 1) : ℤ) - (hexa n : ℤ) +
        3 * (hexa (n - 1) : ℤ) + (hexa (n - 3) : ℤ) -
        (fib (n + 3) : ℤ) - (fib (n + 1) : ℤ) := by
  rcases Nat.lt_or_ge n 5 with hn5 | hn5
  · interval_cases n
    · rw [show Finset.Iic 3 = ({0, 1, 2, 3} : Finset ℕ) by decide]
      simp [hexa_small_vals, fib_small_vals]
    · rw [show Finset.Iic 4 = ({0, 1, 2, 3, 4} : Finset ℕ) by decide]
      simp [hexa_small_vals, fib_small_vals]
  · have hgf := FSeries_add_sub_eq (show 1 ≤ 2 by omega) 4
    have h0 : coeff 0 (fibGen * hexaGen) = 0 := by simp [coeff_mul]
    have hrange :
        (∑ k ∈ Finset.range 4, (X : PowerSeries ℤ) ^ (2 + k)) =
          X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
    rw [hrange] at hgf
    have hc1 := congrArg (coeff (n + 1)) hgf
    have hc3 := congrArg (coeff (n + 3)) hgf
    simp only [add_mul, mul_assoc, map_add, map_sub, coeff_X_pow_mul_of_coeff_zero h0,
      coeff_fibStepGenSeries, coeff_mul_eq_sum_Iic, Nat.fibStep_two_left] at hc1 hc3
    rw [show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega,
      show n + 1 - 4 = n - 3 by omega, show n + 1 - 5 = n - 4 by omega] at hc1
    rw [show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega,
      show n + 3 - 4 = n - 1 by omega, show n + 3 - 5 = n - 2 by omega] at hc3
    have hrev : ∀ m : ℕ,
        ∑ j ∈ Finset.Iic m, (fib j : ℤ) * (hexa (m - j) : ℤ) =
          ∑ j ∈ Finset.Iic m, (hexa j : ℤ) * (fib (m - j) : ℤ) := by
      intro m
      refine Finset.sum_bij (fun j _ ↦ m - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_Iic] at hj ⊢; omega
      · simp only [Finset.mem_Iic] at hj₁ hj₂; omega
      · simp only [Finset.mem_Iic] at hj
        refine ⟨m - j, Finset.mem_Iic.mpr (by omega), by omega⟩
      · simp only [Finset.mem_Iic] at hj
        rw [show m - (m - j) = j by omega, mul_comm]
    rw [hrev (n - 1), hrev (n - 2), hrev (n - 3), hrev (n - 4)] at hc1
    rw [hrev (n + 1), hrev n, hrev (n - 1), hrev (n - 2)] at hc3
    have st1 :
        ∑ j ∈ Finset.Iic (n + 1), (hexa j : ℤ) * (fib (n + 1 - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n + 1 - j) : ℤ)) +
            (hexa (n - 3) : ℤ) * (fib 4 : ℤ) + (hexa (n - 2) : ℤ) * (fib 3 : ℤ) +
            (hexa (n - 1) : ℤ) * (fib 2 : ℤ) + (hexa n : ℤ) * (fib 1 : ℤ) +
            (hexa (n + 1) : ℤ) * (fib 0 : ℤ) := by
      have i0 : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i1 : Finset.Iic n = insert n (Finset.Iic (n - 1)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i2 : Finset.Iic (n - 1) = insert (n - 1) (Finset.Iic (n - 2)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i3 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [i0, Finset.sum_insert (by simp), i1, Finset.sum_insert (by simp; omega),
        i2, Finset.sum_insert (by simp; omega), i3, Finset.sum_insert (by simp; omega),
        i4, Finset.sum_insert (by simp; omega)]
      rw [show n + 1 - (n + 1) = 0 by omega, show n + 1 - n = 1 by omega,
        show n + 1 - (n - 1) = 2 by omega, show n + 1 - (n - 2) = 3 by omega,
        show n + 1 - (n - 3) = 4 by omega]
      ring
    have stn :
        ∑ j ∈ Finset.Iic n, (hexa j : ℤ) * (fib (n - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - j) : ℤ)) +
            (hexa (n - 3) : ℤ) * (fib 3 : ℤ) + (hexa (n - 2) : ℤ) * (fib 2 : ℤ) +
            (hexa (n - 1) : ℤ) * (fib 1 : ℤ) + (hexa n : ℤ) * (fib 0 : ℤ) := by
      have i1 : Finset.Iic n = insert n (Finset.Iic (n - 1)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i2 : Finset.Iic (n - 1) = insert (n - 1) (Finset.Iic (n - 2)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i3 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [i1, Finset.sum_insert (by simp; omega), i2, Finset.sum_insert (by simp; omega),
        i3, Finset.sum_insert (by simp; omega), i4, Finset.sum_insert (by simp; omega)]
      rw [show n - n = 0 by omega, show n - (n - 1) = 1 by omega,
        show n - (n - 2) = 2 by omega, show n - (n - 3) = 3 by omega]
      ring
    have st_m1 :
        ∑ j ∈ Finset.Iic (n - 1), (hexa j : ℤ) * (fib (n - 1 - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - 1 - j) : ℤ)) +
            (hexa (n - 3) : ℤ) * (fib 2 : ℤ) + (hexa (n - 2) : ℤ) * (fib 1 : ℤ) +
            (hexa (n - 1) : ℤ) * (fib 0 : ℤ) := by
      have i2 : Finset.Iic (n - 1) = insert (n - 1) (Finset.Iic (n - 2)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i3 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [i2, Finset.sum_insert (by simp; omega), i3, Finset.sum_insert (by simp; omega),
        i4, Finset.sum_insert (by simp; omega)]
      rw [show n - 1 - (n - 1) = 0 by omega, show n - 1 - (n - 2) = 1 by omega,
        show n - 1 - (n - 3) = 2 by omega]
      ring
    have st_m2 :
        ∑ j ∈ Finset.Iic (n - 2), (hexa j : ℤ) * (fib (n - 2 - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - 2 - j) : ℤ)) +
            (hexa (n - 3) : ℤ) * (fib 1 : ℤ) + (hexa (n - 2) : ℤ) * (fib 0 : ℤ) := by
      have i3 : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [i3, Finset.sum_insert (by simp; omega), i4, Finset.sum_insert (by simp; omega)]
      rw [show n - 2 - (n - 2) = 0 by omega, show n - 2 - (n - 3) = 1 by omega]
      ring
    have st_m3 :
        ∑ j ∈ Finset.Iic (n - 3), (hexa j : ℤ) * (fib (n - 3 - j) : ℤ) =
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - 3 - j) : ℤ)) +
            (hexa (n - 3) : ℤ) * (fib 0 : ℤ) := by
      have i4 : Finset.Iic (n - 3) = insert (n - 3) (Finset.Iic (n - 4)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [i4, Finset.sum_insert (by simp; omega), show n - 3 - (n - 3) = 0 by omega]
      ring
    have hcomb :
        (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n + 1 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - j) : ℤ)) +
          2 * (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - 1 - j) : ℤ)) +
          2 * (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - 2 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - 3 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - 4 - j) : ℤ)) =
        5 * ∑ j ∈ Finset.Iic (n - 4), (hexa j : ℤ) * (fib (n - j) : ℤ) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Iic] at hj
      have hb := fib_block_five_mul (n - 4 - j)
      rw [show n - 4 - j + 1 = n - 3 - j by omega, show n - 4 - j + 2 = n - 2 - j by omega,
        show n - 4 - j + 3 = n - 1 - j by omega, show n - 4 - j + 4 = n - j by omega,
        show n - 4 - j + 5 = n + 1 - j by omega] at hb
      have hbZ : (fib (n - 4 - j) : ℤ) + (fib (n - 3 - j) : ℤ) +
          2 * (fib (n - 2 - j) : ℤ) + 2 * (fib (n - 1 - j) : ℤ) +
          (fib (n - j) : ℤ) + (fib (n + 1 - j) : ℤ) = 5 * (fib (n - j) : ℤ) := by
        exact_mod_cast hb
      linear_combination (hexa j : ℤ) * hbZ
    have hf0 : (fib 0 : ℤ) = 0 := by decide
    have hf1 : (fib 1 : ℤ) = 1 := by decide
    have hf2 : (fib 2 : ℤ) = 1 := by decide
    have hf3 : (fib 3 : ℤ) = 2 := by decide
    have hf4 : (fib 4 : ℤ) = 3 := by decide
    have h3 : (fibStep (2 + 4) (n + 1) : ℤ) = (hexa (n + 1) : ℤ) := rfl
    have h4 : (fibStep (2 + 4) (n + 3) : ℤ) = (hexa (n + 3) : ℤ) := rfl
    rw [st_m1, st_m2, st_m3] at hc1
    rw [st1, stn, st_m1, st_m2] at hc3
    simp only [h3, h4, hf0, hf1, hf2, hf3, hf4, mul_zero, mul_one, add_zero] at hc1 hc3 stn
    linarith [hc1, hc3, hcomb, stn]

/-- Hexanacci--Fibonacci convolution identity in `ℚ` (Theorem `\label{eq:conv_sF}`). -/
theorem conv_hexa_fib_rat {n : ℕ} (hn : 3 ≤ n) :
    ∑ j ∈ Finset.Iic n, (hexa j : ℚ) * (fib (n - j) : ℚ) =
      ((hexa (n + 3) : ℚ) + (hexa (n + 1) : ℚ) - (hexa n : ℚ) +
        3 * (hexa (n - 1) : ℚ) + (hexa (n - 3) : ℚ) -
        (fib (n + 3) : ℚ) - (fib (n + 1) : ℚ)) / 5 := by
  have hz : (5 : ℚ) * ∑ j ∈ Finset.Iic n, (hexa j : ℚ) * (fib (n - j) : ℚ) =
      (hexa (n + 3) : ℚ) + (hexa (n + 1) : ℚ) - (hexa n : ℚ) +
        3 * (hexa (n - 1) : ℚ) + (hexa (n - 3) : ℚ) -
        (fib (n + 3) : ℚ) - (fib (n + 1) : ℚ) := by
    exact_mod_cast conv_hexa_fib hn
  linarith

/-- Fibonacci block identity `\label{eq:weird_sums_1}` (line 1217):
`2 F_n + 2 F_{n+1} + 3 F_{n+2} + 3 F_{n+3} + 3 F_{n+4} + F_{n+5} + F_{n+6} = 11 F_{n+4}`. -/
theorem fib_block_eleven_mul (n : ℕ) :
    2 * fib n + 2 * fib (n + 1) + 3 * fib (n + 2) + 3 * fib (n + 3) +
      3 * fib (n + 4) + fib (n + 5) + fib (n + 6) = 11 * fib (n + 4) := by
  have h2 := Nat.fib_add_two (n := n)
  have h3 := Nat.fib_add_two (n := n + 1)
  have h4 := Nat.fib_add_two (n := n + 2)
  have h5 := Nat.fib_add_two (n := n + 3)
  have h6 := Nat.fib_add_two (n := n + 4)
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] at h3
  rw [show n + 2 + 1 = n + 3 by omega, show n + 2 + 2 = n + 4 by omega] at h4
  rw [show n + 3 + 1 = n + 4 by omega, show n + 3 + 2 = n + 5 by omega] at h5
  rw [show n + 4 + 1 = n + 5 by omega, show n + 4 + 2 = n + 6 by omega] at h6
  simp only [fib] at *
  omega

/-- Tetranacci block identity `\label{eq:weird_sums_2}` (line 1218):
`Q_n + Q_{n+1} + Q_{n+2} + Q_{n+3} + Q_{n+4} + 2 Q_{n+5} + 2 Q_{n+6} + 2 Q_{n+7} + Q_{n+8} =
  3 Q_{n+8}`. -/
theorem tetra_block_three_mul (n : ℕ) :
    tetra n + tetra (n + 1) + tetra (n + 2) + tetra (n + 3) + tetra (n + 4) +
      2 * tetra (n + 5) + 2 * tetra (n + 6) + 2 * tetra (n + 7) + tetra (n + 8) =
      3 * tetra (n + 8) := by
  have h4 := Nat.tetranacci_add_four n
  have h5 := Nat.tetranacci_add_four (n + 1)
  have h6 := Nat.tetranacci_add_four (n + 2)
  have h7 := Nat.tetranacci_add_four (n + 3)
  have h8 := Nat.tetranacci_add_four (n + 4)
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    show n + 1 + 3 = n + 4 by omega, show n + 1 + 4 = n + 5 by omega] at h5
  rw [show n + 2 + 1 = n + 3 by omega, show n + 2 + 2 = n + 4 by omega,
    show n + 2 + 3 = n + 5 by omega, show n + 2 + 4 = n + 6 by omega] at h6
  rw [show n + 3 + 1 = n + 4 by omega, show n + 3 + 2 = n + 5 by omega,
    show n + 3 + 3 = n + 6 by omega, show n + 3 + 4 = n + 7 by omega] at h7
  rw [show n + 4 + 1 = n + 5 by omega, show n + 4 + 2 = n + 6 by omega,
    show n + 4 + 3 = n + 7 by omega, show n + 4 + 4 = n + 8 by omega] at h8
  simp only [tetra] at *
  omega

/-- Tribonacci block identity `\label{eq:weird_sums_3}` (line 1219):
`2 T_n + 2 T_{n+1} + 3 T_{n+2} + 5 T_{n+3} + 5 T_{n+4} + 3 T_{n+5} + 3 T_{n+6} + 2 T_{n+7} =
  11 T_{n+6}`. -/
theorem trib_block_eleven_mul (n : ℕ) :
    2 * trib n + 2 * trib (n + 1) + 3 * trib (n + 2) + 5 * trib (n + 3) +
      5 * trib (n + 4) + 3 * trib (n + 5) + 3 * trib (n + 6) + 2 * trib (n + 7) =
      11 * trib (n + 6) := by
  have h3 := trib_add_three n
  have h4 := trib_add_three (n + 1)
  have h5 := trib_add_three (n + 2)
  have h6 := trib_add_three (n + 3)
  have h7 := trib_add_three (n + 4)
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    show n + 1 + 3 = n + 4 by omega] at h4
  rw [show n + 2 + 1 = n + 3 by omega, show n + 2 + 2 = n + 4 by omega,
    show n + 2 + 3 = n + 5 by omega] at h5
  rw [show n + 3 + 1 = n + 4 by omega, show n + 3 + 2 = n + 5 by omega,
    show n + 3 + 3 = n + 6 by omega] at h6
  rw [show n + 4 + 1 = n + 5 by omega, show n + 4 + 2 = n + 6 by omega,
    show n + 4 + 3 = n + 7 by omega] at h7
  simp only [trib] at *
  omega

end Papers.arxiv_2403_19701
