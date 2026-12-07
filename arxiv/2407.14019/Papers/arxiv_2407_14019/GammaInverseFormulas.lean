module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pavez-Cornejo, "On the
   abelianization of certain groups of formal power series", arXiv:2407.14019,
   https://arxiv.org/abs/2407.14019v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14019.GammaProductFormulas

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inverse Formulas in `\Gamma_k` (`5 ≤ k`)

This module formalizes the inversion formulas in `GammaGroup R k hk2`
(`\Gamma_k = \mathcal{J}_k^{c_k}(R) / H_k`) for `5 ≤ k` from the second half of the Appendix
(Section 4) of `arXiv:2407.14019` (`v1`), over an arbitrary commutative ring `[CommRing R]` under
standard Lean axioms, together with a concrete counterexample to the `d_k - 1` boundary typo.

## Main declarations

* `Papers.arxiv_2407_14019.gammaInv_exactCoeff_of_le_two_mul_sub_two` through
  `Papers.arxiv_2407_14019.gammaInv_modTwoCoeff_three_mul_add_three`: exact and modulo-`2R`
  inversion coefficient formulas in `GammaGroup R k hk2` for `5 ≤ k`.
* `Papers.arxiv_2407_14019.gammaInvCoeff` and
  `Papers.arxiv_2407_14019.gammaInv_ofCoeffs_eq`: canonical representative formula for inverses.
* `Papers.arxiv_2407_14019.gammaInv_even_boundary_counterexample`: counterexample at `k = 7`
  over `ℤ` showing that degree `d_7 - 1 = 14` is exact (non-vanishing `-1 ≠ 0`).

## Source correspondence

* Section 4 (`arXiv:2407.14019v2`, lines 1508–1537): Inverse formulas `(a)`–`(h)` in `\Gamma_k`
  for `k ≥ 5`, with the lower bound of item `(c)` repaired from `d_k - 1` to `d_k`.

## Formalization Notes

* Section 4, inverse item `(c)` (`arXiv:2407.14019v2`, line 1514): states `d_k - 1 ≤ l ≤ 3k - 3`,
  overlapping with item `(b)` (`2k - 1 ≤ l ≤ d_k - 1`) and asserting `\beta_{d_k-1} = 0` when
  `d_k - 1` is even (which happens iff `k % 4 = 3`). At `k = 7` over `ℤ`, `d_7 - 1 = 14` is even,
  and `(x + x^{14} + O(x^{22}))^{-1}` has exact degree-`14` coefficient `-1 ≠ 0`
  (`gammaInv_even_boundary_counterexample`). The sharp range is `d_k ≤ l ≤ 3k - 3`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

section InverseFormulas

variable {R : Type*} [CommRing R] {k : ℕ}

private theorem mk_two_eq_zero :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (2 : R) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private theorem mk_two_mul_self_eq_zero (x : R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (2 * x) = 0 := by
  rw [map_mul, mk_two_eq_zero, zero_mul]

private theorem mk_add_self_eq_zero (x : R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (x + x) = 0 := by
  rw [← two_mul, mk_two_mul_self_eq_zero]

private theorem mk_neg (x : R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (-x) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) x := by
  symm
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, sub_neg_eq_add, ← two_mul]
  exact Ideal.mul_mem_right x _ (Ideal.subset_span rfl)

private theorem mk_nat_even_eq_zero {n : ℕ} (hn : n % 2 = 0) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (n : R) = 0 := by
  rw [show n = 2 * (n / 2) by omega, Nat.cast_mul, Nat.cast_ofNat, map_mul, mk_two_eq_zero,
    zero_mul]

private theorem mk_nat_odd_eq_one {n : ℕ} (hn : n % 2 = 1) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (n : R) = 1 := by
  rw [show n = 2 * (n / 2) + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, map_add, map_mul, mk_two_eq_zero, zero_mul, zero_add, map_one]

private theorem inv_exact_eq_zero_of_le_two_mul_sub_two (hk : 5 ≤ k) (α β : ℕ → R)
    (hinv : let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
      GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1)
    {l : ℕ} (hkl : k ≤ l) (hl : l ≤ 2 * k - 2) : β l = -α l := by
  have hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  have hl_d : l < reductionBound k := hl.trans_lt (by have := (reductionBound_bounds k).1; omega)
  have h1 := congrArg (GammaGroup.exactCoeff hk2 l hl_d) hinv
  rw [gammaMul_exactCoeff_of_le_two_mul_sub_two hk α β hkl hl,
    GammaGroup.exactCoeff_one hk2 (hk2.trans hkl) hl_d] at h1
  exact eq_neg_of_add_eq_zero_right h1

private theorem inv_exact_eq_of_le_three_mul_sub_three (hk : 5 ≤ k) (α β : ℕ → R)
    (hinv : let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
      GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1)
    {l : ℕ} (hl_lo : 2 * k - 1 ≤ l) (hl_hi : l < reductionBound k) :
    β l = -α l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * α (l - i + 1) := by
  have hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  have h1 := congrArg (GammaGroup.exactCoeff hk2 l hl_hi) hinv
  rw [gammaMul_exactCoeff_of_le_reductionBound_sub_one hk α β hl_lo hl_hi,
    GammaGroup.exactCoeff_one hk2 (by omega) hl_hi] at h1
  have hsum : (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)) =
      -∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * α (l - i + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
    have hlt := reductionBound_le_three_mul_sub_three hk
    rw [inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv (by omega) (by omega), mul_neg]
  rw [hsum] at h1; linear_combination h1

/-- Inverse formula in `GammaGroup R k hk2` for `5 ≤ k` and `k ≤ l ≤ 2 * k - 2` (item `(a)`). -/
theorem gammaInv_exactCoeff_of_le_two_mul_sub_two (hk : 5 ≤ k) (α : ℕ → R) {l : ℕ}
    (hkl : k ≤ l) (hl : l ≤ 2 * k - 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hl_d : l < reductionBound k := hl.trans_lt (by have := (reductionBound_bounds k).1; omega)
    GammaGroup.exactCoeff hk2 l hl_d (GammaGroup.ofCoeffs R k hk2 α)⁻¹ = -α l := by
  intro hk2 hl_d
  obtain ⟨β, hβ⟩ := GammaGroup.exists_ofCoeffs hk2 (GammaGroup.ofCoeffs R k hk2 α)⁻¹
  have hinv : GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1 := by
    rw [hβ, mul_inv_cancel]
  rw [← hβ, GammaGroup.exactCoeff_ofCoeffs hk2 β hkl hl_d]
  exact inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv hkl hl

/-- Inverse formula in `GammaGroup R k hk2` for `5 ≤ k` and `2 * k - 1 ≤ l < reductionBound k`
(item `(b)`). -/
theorem gammaInv_exactCoeff_of_le_reductionBound_sub_one (hk : 5 ≤ k) (α : ℕ → R) {l : ℕ}
    (hl_lo : 2 * k - 1 ≤ l) (hl_hi : l < reductionBound k) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 l hl_hi (GammaGroup.ofCoeffs R k hk2 α)⁻¹ =
      -α l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * α (l - i + 1) := by
  intro hk2
  obtain ⟨β, hβ⟩ := GammaGroup.exists_ofCoeffs hk2 (GammaGroup.ofCoeffs R k hk2 α)⁻¹
  have hinv : GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1 := by
    rw [hβ, mul_inv_cancel]
  rw [← hβ, GammaGroup.exactCoeff_ofCoeffs hk2 β (by omega) hl_hi]
  exact inv_exact_eq_of_le_three_mul_sub_three hk α β hinv hl_lo hl_hi

/-- Inverse formula in `GammaGroup R k hk2` for `5 ≤ k` and odd `reductionBound k ≤ l ≤ 3 * k - 3`
(repaired item `(c)`). -/
theorem gammaInv_modTwoCoeff_of_le_three_mul_sub_three (hk : 5 ≤ k) (α : ℕ → R) {l : ℕ}
    (hld : reductionBound k ≤ l) (hl3 : l ≤ 3 * k - 3) (hodd : l % 2 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hlc : l < commutatorBound k := lt_commutatorBound_of_le_three_mul (hl3.trans (by omega))
    GammaGroup.modTwoCoeff hk2 l hld hlc hodd (GammaGroup.ofCoeffs R k hk2 α)⁻¹ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (-α l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * α (l - i + 1)) := by
  intro hk2 hlc
  obtain ⟨β, hβ⟩ := GammaGroup.exists_ofCoeffs hk2 (GammaGroup.ofCoeffs R k hk2 α)⁻¹
  have hinv : GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1 := by
    rw [hβ, mul_inv_cancel]
  have h1 := congrArg (GammaGroup.modTwoCoeff hk2 l hld hlc hodd) hinv
  rw [gammaMul_modTwoCoeff_of_le_three_mul_sub_three hk α β hld hl3 hodd,
    GammaGroup.modTwoCoeff_one] at h1
  have hsum : (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)) =
      -∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * α (l - i + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
    rw [inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv (by omega) (by omega), mul_neg]
  have h1' : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (β l) +
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α l - ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * α (l - i + 1)) = 0 := by
    rw [hsum, ← sub_eq_add_neg] at h1
    rw [← map_add]; convert h1 using 2; ring
  rw [← hβ, GammaGroup.modTwoCoeff_ofCoeffs hk2 β hld hlc hodd,
    eq_neg_of_add_eq_zero_left h1', ← map_neg]
  congr 1; ring

private theorem inv_sum_split_mod_two {n : ℕ} (hk : 5 ≤ k) (α β : ℕ → R)
    (hinv : let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
      GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1)
    (hn_lt : n < commutatorBound k) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (∑ i ∈ Finset.Icc k (n - k + 1), (i : R) * α i * β (n - i + 1)) =
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      ((∑ i ∈ Finset.Icc k (n - k + 1), (i : R) * α i * α (n - i + 1)) +
        ∑ i ∈ Finset.Icc k (n - 2 * k + 2),
          (i : R) * α i * ∑ j ∈ Finset.Icc k (n - i - k + 2),
            (j : R) * α j * α (n - i - j + 2)) := by
  have hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  have hn_hi : n ≤ 3 * k + 3 := by have := (commutatorBound_bounds k).2; omega
  have hite : (∑ i ∈ Finset.Icc k (n - k + 1), if i ≤ n - 2 * k + 2 then
        (i : R) * α i *
          ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2) else 0) =
      ∑ i ∈ Finset.Icc k (n - 2 * k + 2), (i : R) * α i *
        ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2) := by
    rw [← Finset.sum_filter,
      show (Finset.Icc k (n - k + 1)).filter (fun i ↦ i ≤ n - 2 * k + 2) =
        Finset.Icc k (n - 2 * k + 2) by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
  rw [← hite, ← Finset.sum_add_distrib, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
  by_cases hi_even : i % 2 = 0
  · rw [mul_assoc, map_mul, mk_nat_even_eq_zero hi_even, zero_mul]
    by_cases hib : i ≤ n - 2 * k + 2
    · rw [ite_eq_left hib, show (i : R) * α i * α (n - i + 1) +
          (i : R) * α i *
            ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2) =
        (i : R) * (α i * α (n - i + 1) +
          α i * ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2)) by ring,
        map_mul, mk_nat_even_eq_zero hi_even, zero_mul]
    · rw [ite_eq_right hib, add_zero, mul_assoc, map_mul, mk_nat_even_eq_zero hi_even, zero_mul]
  · have hi_odd : i % 2 = 1 := by omega
    by_cases hib : i ≤ n - 2 * k + 2
    · rw [ite_eq_left hib]
      have hsum2 : (∑ j ∈ Finset.Icc k (n - i + 1 - k + 1),
            (j : R) * α j * α (n - i + 1 - j + 1)) =
          ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2) := by
        rw [show n - i + 1 - k + 1 = n - i - k + 2 by omega]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩
        rw [show n - i + 1 - j + 1 = n - i - j + 2 by omega]
      have hβ_mod : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (β (n - i + 1)) =
          Ideal.Quotient.mk (Ideal.span {(2 : R)})
            (-α (n - i + 1) +
              ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2)) := by
        by_cases hl_hi : n - i + 1 < reductionBound k
        · rw [inv_exact_eq_of_le_three_mul_sub_three hk α β hinv (by omega) hl_hi, hsum2]
        · have hld : reductionBound k ≤ n - i + 1 := not_lt.mp hl_hi
          have heq2k1 : n - i + 1 = 2 * k + 1 := by
            have hcb := commutatorBound_def k
            have hrd := reductionBound_def k
            split_ifs at hcb hrd <;> omega
          have hl3 : n - i + 1 ≤ 3 * k - 3 := by omega
          have hl_odd : (n - i + 1) % 2 = 1 := by omega
          have hlc : n - i + 1 < commutatorBound k :=
            lt_commutatorBound_of_le_three_mul (by omega)
          have hβ_inv : GammaGroup.ofCoeffs R k hk2 β = (GammaGroup.ofCoeffs R k hk2 α)⁻¹ := by
            rw [← inv_mul_cancel_left (GammaGroup.ofCoeffs R k hk2 α)
              (GammaGroup.ofCoeffs R k hk2 β), hinv, mul_one]
          rw [← GammaGroup.modTwoCoeff_ofCoeffs hk2 β hld hlc hl_odd, hβ_inv,
            gammaInv_modTwoCoeff_of_le_three_mul_sub_three hk α hld hl3 hl_odd, hsum2]
      rw [map_mul, hβ_mod, ← map_mul,
        show (i : R) * α i * (-α (n - i + 1) +
            ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2)) =
          -((i : R) * α i * α (n - i + 1)) +
            (i : R) * α i * ∑ j ∈ Finset.Icc k (n - i - k + 2),
              (j : R) * α j * α (n - i - j + 2) by ring,
        map_add, mk_neg, ← map_add]
    · rw [ite_eq_right hib, add_zero,
        inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv (by omega) (by omega),
        mul_neg, mk_neg]

private theorem inv_double_sum_cancel_aux (α : ℕ → R) (k m : ℕ) :
    let S := (Finset.Icc k (k + m)).sigma (fun i ↦ Finset.Icc k (2 * k + m - i))
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (∑ t ∈ S, (t.1 : R) * (t.2 : R) * α t.1 * α t.2 * α (2 * k + m - t.1 - t.2 + k)) =
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (∑ i ∈ (Finset.Icc k (k + m)).filter (fun i ↦ 2 * i ≤ 2 * k + m ∧ i % 2 = 1),
        α i ^ 2 * α (2 * k + m - 2 * i + k)) := by
  intro S
  have hS_iff : ∀ t : Σ _ : ℕ, ℕ, t ∈ S ↔ k ≤ t.1 ∧ k ≤ t.2 ∧ t.1 + t.2 ≤ 2 * k + m := by
    intro ⟨i, j⟩; simp only [S, Finset.mem_sigma, Finset.mem_Icc]; omega
  set f : (Σ _ : ℕ, ℕ) → R :=
    fun t ↦ (t.1 : R) * (t.2 : R) * α t.1 * α t.2 * α (2 * k + m - t.1 - t.2 + k)
  let swap : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun t ↦ ⟨t.2, t.1⟩
  have hf_swap : ∀ t, f (swap t) = f t := fun ⟨i, j⟩ ↦ by
    dsimp [f, swap]
    have harg : 2 * k + m - j - i + k = 2 * k + m - i - j + k := by omega
    rw [harg]; ring
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun t ↦ t.1 = t.2) f
  set S_eq := S.filter (fun t ↦ t.1 = t.2)
  set S_ne := S.filter (fun t ↦ t.1 ≠ t.2)
  have hS_ne_split := Finset.sum_filter_add_sum_filter_not S_ne (fun t ↦ t.1 < t.2) f
  set S_lt := S_ne.filter (fun t ↦ t.1 < t.2)
  set S_gt := S_ne.filter (fun t ↦ ¬t.1 < t.2)
  have hbij : ∑ t ∈ S_gt, f t = ∑ t ∈ S_lt, f t := by
    refine Finset.sum_bij (fun t _ ↦ swap t) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_)
      (fun t ht ↦ ?_) (fun t _ ↦ (hf_swap t).symm)
    · rcases t with ⟨a, b⟩
      simp only [S_gt, S_lt, S_ne, swap, Finset.mem_filter, hS_iff] at ht ⊢
      rcases ht with ⟨⟨⟨hka, hkb, hab⟩, hne⟩, hnot_lt⟩
      exact ⟨⟨⟨hkb, hka, by omega⟩, hne.symm⟩, by omega⟩
    · rcases t₁ with ⟨a₁, b₁⟩; rcases t₂ with ⟨a₂, b₂⟩; dsimp [swap] at h; cases h; rfl
    · rcases t with ⟨a, b⟩
      refine ⟨⟨b, a⟩, ?_, rfl⟩
      simp only [S_gt, S_lt, S_ne, Finset.mem_filter, hS_iff] at ht ⊢
      rcases ht with ⟨⟨⟨hka, hkb, hab⟩, hne⟩, hlt⟩
      exact ⟨⟨⟨hkb, hka, by omega⟩, hne.symm⟩, by omega⟩
  have hS_ne_zero : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (∑ t ∈ S_ne, f t) = 0 := by
    rw [← hS_ne_split, hbij, mk_add_self_eq_zero]
  have hS_eq_sum : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (∑ t ∈ S_eq, f t) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (∑ i ∈ (Finset.Icc k (k + m)).filter (fun i ↦ 2 * i ≤ 2 * k + m ∧ i % 2 = 1),
          α i ^ 2 * α (2 * k + m - 2 * i + k)) := by
    have hbij_eq : ∑ t ∈ S_eq, f t =
        ∑ i ∈ (Finset.Icc k (k + m)).filter (fun i ↦ 2 * i ≤ 2 * k + m),
          (i : R) * (i : R) * α i ^ 2 * α (2 * k + m - 2 * i + k) := by
      refine Finset.sum_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
        (fun i hi ↦ ?_) (fun t ht ↦ ?_)
      · rcases t with ⟨a, b⟩
        simp only [S_eq, Finset.mem_filter, hS_iff, Finset.mem_Icc] at ht ⊢
        rcases ht with ⟨⟨hka, hkb, hab⟩, rfl⟩
        exact ⟨⟨hka, by omega⟩, by omega⟩
      · rcases t₁ with ⟨a₁, b₁⟩; rcases t₂ with ⟨a₂, b₂⟩
        simp only [S_eq, Finset.mem_filter] at ht₁ ht₂
        dsimp only at h ht₁ ht₂; subst h; rw [← ht₁.2, ← ht₂.2]
      · refine ⟨⟨i, i⟩, ?_, rfl⟩
        simp only [S_eq, Finset.mem_filter, hS_iff, Finset.mem_Icc] at hi ⊢
        rcases hi with ⟨⟨hki, him⟩, h2i⟩
        exact ⟨⟨hki, hki, by omega⟩, trivial⟩
      · rcases t with ⟨a, b⟩
        simp only [S_eq, Finset.mem_filter] at ht
        dsimp only [f] at ht ⊢; rcases ht with ⟨_, rfl⟩
        rw [show 2 * k + m - a - a + k = 2 * k + m - 2 * a + k by omega]; ring
    rw [hbij_eq, map_sum, map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc k (k + m)).filter (fun i ↦ 2 * i ≤ 2 * k + m)) (fun i ↦ i % 2 = 1)]
    have heven_zero : (∑ x ∈ ((Finset.Icc k (k + m)).filter (fun i ↦ 2 * i ≤ 2 * k + m)).filter
          (fun i ↦ ¬i % 2 = 1),
        Ideal.Quotient.mk (Ideal.span {(2 : R)})
          ((x : R) * (x : R) * α x ^ 2 * α (2 * k + m - 2 * x + k))) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' := (Finset.mem_filter.mp hx).2
      have hxe : x % 2 = 0 := by omega
      rw [mul_assoc, mul_assoc, map_mul, mk_nat_even_eq_zero hxe, zero_mul]
    rw [heven_zero, add_zero, Finset.filter_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := (Finset.mem_filter.mp hx).2.2
    rw [mul_assoc, mul_assoc, map_mul, mk_nat_odd_eq_one hx', one_mul, map_mul,
      mk_nat_odd_eq_one hx', one_mul]
  rw [← hsplit, map_add, hS_ne_zero, add_zero, hS_eq_sum]

private theorem inv_double_sum_simp (α : ℕ → R) {n : ℕ}
    (hk : 5 ≤ k) (hn_lo : 3 * k - 2 ≤ n) (hn_hi : n ≤ 3 * k + 3) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (∑ i ∈ Finset.Icc k (n - 2 * k + 2), (i : R) * α i *
        ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2)) =
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (∑ i ∈ (Finset.Icc k (n - 2 * k + 2)).filter (fun i ↦ 2 * i ≤ n - k + 2 ∧ i % 2 = 1),
        α i ^ 2 * α (n - 2 * i + 2)) := by
  set m := n + 2 - 3 * k
  have hm_eq : n - 2 * k + 2 = k + m := by omega
  have hm_eq2 : 2 * k + m = n - k + 2 := by omega
  have h1 : (∑ i ∈ Finset.Icc k (n - 2 * k + 2), (i : R) * α i *
        ∑ j ∈ Finset.Icc k (n - i - k + 2), (j : R) * α j * α (n - i - j + 2)) =
      ∑ t ∈ (Finset.Icc k (k + m)).sigma (fun i ↦ Finset.Icc k (2 * k + m - i)),
        (t.1 : R) * (t.2 : R) * α t.1 * α t.2 * α (2 * k + m - t.1 - t.2 + k) := by
    rw [Finset.sum_sigma, hm_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
    rw [Finset.mul_sum, show n - i - k + 2 = 2 * k + m - i by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hjk, hjm⟩
    rw [show 2 * k + m - i - j + k = n - i - j + 2 by omega]; ring
  rw [h1, inv_double_sum_cancel_aux α k m, hm_eq, hm_eq2]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := (Finset.mem_filter.mp hi).2.1
  rw [show n - k + 2 - 2 * i + k = n - 2 * i + 2 by omega]

private theorem inv_linear_sum_mod_two {n M S : ℕ} (hk : 5 ≤ k) (α β : ℕ → R)
    (hinv : let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
      GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1)
    (hn_lo : 3 * k - 2 ≤ n) (hn_lt : n < commutatorBound k)
    (hM : n - k + 1 = M) (hS : n + 1 = S) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (∑ i ∈ Finset.Icc k M, (i : R) * α i * β (S - i)) =
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      ((∑ i ∈ Finset.Icc k M, (i : R) * α i * α (S - i)) +
        ∑ i ∈ (Finset.Icc k (n - 2 * k + 2)).filter (fun i ↦ 2 * i ≤ n - k + 2 ∧ i % 2 = 1),
          α i ^ 2 * α (n - 2 * i + 2)) := by
  have hn_hi : n ≤ 3 * k + 3 := by have := (commutatorBound_bounds k).2; omega
  have hidx : ∀ i ∈ Finset.Icc k M, S - i = n - i + 1 := by
    intro i hi; rcases Finset.mem_Icc.mp hi with ⟨_, him⟩; omega
  have hsp := inv_sum_split_mod_two hk α β hinv hn_lt
  rw [map_add, inv_double_sum_simp α hk hn_lo hn_hi, ← map_add, hM] at hsp
  have hcon_β : (∑ i ∈ Finset.Icc k M, (i : R) * α i * β (S - i)) =
      ∑ i ∈ Finset.Icc k M, (i : R) * α i * β (n - i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hidx i hi]
  have hcon_α : (∑ i ∈ Finset.Icc k M, (i : R) * α i * α (S - i)) =
      ∑ i ∈ Finset.Icc k M, (i : R) * α i * α (n - i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hidx i hi]
  rw [hcon_β, hsp, hcon_α]

private theorem modTwoCoeff_inv_eq_of_forall_mul_eq_one (hk : 5 ≤ k) (α : ℕ → R) {l : ℕ}
    (hld : reductionBound k ≤ l) (hlc : l < commutatorBound k) (hodd : l % 2 = 1) (val : R)
    (hval : let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
      ∀ β : ℕ → R, GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1 →
        Ideal.Quotient.mk (Ideal.span {(2 : R)}) (β l + val) = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.modTwoCoeff hk2 l hld hlc hodd (GammaGroup.ofCoeffs R k hk2 α)⁻¹ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) val := by
  intro hk2
  obtain ⟨β, hβ⟩ := GammaGroup.exists_ofCoeffs hk2 (GammaGroup.ofCoeffs R k hk2 α)⁻¹
  have hinv : GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β = 1 := by
    rw [hβ, mul_inv_cancel]
  have h1 := hval β hinv
  rw [map_add] at h1
  rw [← hβ, GammaGroup.modTwoCoeff_ofCoeffs hk2 β hld hlc hodd,
    eq_neg_of_add_eq_zero_left h1, ← map_neg, mk_neg]

/-- Inverse formula in `GammaGroup R k hk2` for `5 ≤ k` and odd `k` at degree `3 * k - 2`
(item `(d)`). -/
theorem gammaInv_modTwoCoeff_three_mul_sub_two (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (α : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k - 2 := reductionBound_le_three_mul_sub_two_of_odd hk hk_odd
    let hlc : 3 * k - 2 < commutatorBound k := lt_commutatorBound_of_le_three_mul (by omega)
    let hodd : (3 * k - 2) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k - 2) hld hlc hodd (GammaGroup.ofCoeffs R k hk2 α)⁻¹ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k - 2) + (∑ i ∈ Finset.Icc k (2 * k - 1), (i : R) * α i * α (3 * k - 1 - i)) +
          ((k.choose 2 + 1 : ℕ) : R) * α k ^ 3) := by
  intro hk2 hld hlc hodd
  refine modTwoCoeff_inv_eq_of_forall_mul_eq_one hk α hld hlc hodd _ fun β hinv ↦ ?_
  have h1 := congrArg (GammaGroup.modTwoCoeff hk2 (3 * k - 2) hld hlc hodd) hinv
  rw [gammaMul_modTwoCoeff_three_mul_sub_two hk hk_odd α β, GammaGroup.modTwoCoeff_one] at h1
  have hβk : β k = -α k := inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv le_rfl (by omega)
  have hsp := inv_linear_sum_mod_two hk α β hinv le_rfl hlc
    (by omega : 3 * k - 2 - k + 1 = 2 * k - 1) (by omega : 3 * k - 2 + 1 = 3 * k - 1)
  have hfilt : (Finset.Icc k (3 * k - 2 - 2 * k + 2)).filter
      (fun i ↦ 2 * i ≤ 3 * k - 2 - k + 2 ∧ i % 2 = 1) = {k} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hfilt, Finset.sum_singleton, show 3 * k - 2 - 2 * k + 2 = k by omega] at hsp
  rw [hβk, neg_sq, map_add, map_add, hsp, ← map_add, ← map_add] at h1
  convert h1 using 2; push_cast; ring

/-- Inverse formula in `GammaGroup R k hk2` for `5 ≤ k` and even `k` at degree `3 * k - 1`
(item `(e)`). -/
theorem gammaInv_modTwoCoeff_three_mul_sub_one (hk : 5 ≤ k) (hk_even : k % 2 = 0) (α : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k - 1 := reductionBound_le_three_mul_sub_one_of_even hk hk_even
    let hlc : 3 * k - 1 < commutatorBound k := lt_commutatorBound_of_le_three_mul (by omega)
    let hodd : (3 * k - 1) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k - 1) hld hlc hodd (GammaGroup.ofCoeffs R k hk2 α)⁻¹ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k - 1) + (∑ i ∈ Finset.Icc k (2 * k), (i : R) * α i * α (3 * k - i)) +
          ((k + 1).choose 2 : R) * α (k + 1) * α k ^ 2) := by
  intro hk2 hld hlc hodd
  refine modTwoCoeff_inv_eq_of_forall_mul_eq_one hk α hld hlc hodd _ fun β hinv ↦ ?_
  have h1 := congrArg (GammaGroup.modTwoCoeff hk2 (3 * k - 1) hld hlc hodd) hinv
  rw [gammaMul_modTwoCoeff_three_mul_sub_one hk hk_even α β, GammaGroup.modTwoCoeff_one] at h1
  have hβk : β k = -α k := inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv le_rfl (by omega)
  have hsp := inv_linear_sum_mod_two hk α β hinv (by omega) hlc
    (by omega : 3 * k - 1 - k + 1 = 2 * k) (by omega : 3 * k - 1 + 1 = 3 * k)
  have hfilt : (Finset.Icc k (3 * k - 1 - 2 * k + 2)).filter
      (fun i ↦ 2 * i ≤ 3 * k - 1 - k + 2 ∧ i % 2 = 1) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi
      rcases hi with ⟨⟨hki, him⟩, h2i, hio⟩; omega
  rw [hfilt, Finset.sum_empty, add_zero] at hsp
  rw [hβk, neg_sq, map_add, map_add, hsp, ← map_add, ← map_add] at h1
  convert h1 using 2; ring

/-- Inverse formula in `GammaGroup R k hk2` for `5 ≤ k` and odd `k` at degree `3 * k`
(item `(f)`). -/
theorem gammaInv_modTwoCoeff_three_mul (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (α : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k := reductionBound_le_three_mul_of_odd hk hk_odd
    let hlc : 3 * k < commutatorBound k := lt_commutatorBound_of_le_three_mul le_rfl
    let hodd : (3 * k) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k) hld hlc hodd (GammaGroup.ofCoeffs R k hk2 α)⁻¹ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k) + (∑ i ∈ Finset.Icc k (2 * k + 1), (i : R) * α i * α (3 * k + 1 - i)) +
          (k.choose 2 : R) * α k * α (k + 1) ^ 2 +
          ((k + 2).choose 2 + 1 : R) * α (k + 2) * α k ^ 2) := by
  intro hk2 hld hlc hodd
  refine modTwoCoeff_inv_eq_of_forall_mul_eq_one hk α hld hlc hodd _ fun β hinv ↦ ?_
  have h1 := congrArg (GammaGroup.modTwoCoeff hk2 (3 * k) hld hlc hodd) hinv
  rw [gammaMul_modTwoCoeff_three_mul hk hk_odd α β, GammaGroup.modTwoCoeff_one] at h1
  have hβk : β k = -α k := inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv le_rfl (by omega)
  have hβk1 : β (k + 1) = -α (k + 1) :=
    inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv (by omega) (by omega)
  have hsp := inv_linear_sum_mod_two hk α β hinv (by omega) hlc
    (by omega : 3 * k - k + 1 = 2 * k + 1) rfl
  have hfilt : (Finset.Icc k (3 * k - 2 * k + 2)).filter
      (fun i ↦ 2 * i ≤ 3 * k - k + 2 ∧ i % 2 = 1) = {k} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hfilt, Finset.sum_singleton, show 3 * k - 2 * k + 2 = k + 2 by omega] at hsp
  rw [hβk, hβk1, neg_sq, neg_sq, map_add, map_add, map_add, hsp, ← map_add, ← map_add,
    ← map_add] at h1
  convert h1 using 2; ring

/-- Inverse formula in `GammaGroup R k hk2` for `5 ≤ k` and even `k` at degree `3 * k + 1`
(item `(g)`). -/
theorem gammaInv_modTwoCoeff_three_mul_add_one (hk : 5 ≤ k) (hk_even : k % 2 = 0) (α : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k + 1 := reductionBound_le_three_mul_add_one_of_even hk hk_even
    let hlc : 3 * k + 1 < commutatorBound k := three_mul_add_one_lt_commutatorBound hk_even
    let hodd : (3 * k + 1) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k + 1) hld hlc hodd (GammaGroup.ofCoeffs R k hk2 α)⁻¹ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k + 1) + (∑ i ∈ Finset.Icc k (2 * k + 2), (i : R) * α i * α (3 * k + 2 - i)) +
          ((k + 1).choose 2 + 1 : R) * α (k + 1) ^ 3 +
          ((k + 3).choose 2 : R) * α (k + 3) * α k ^ 2) := by
  intro hk2 hld hlc hodd
  refine modTwoCoeff_inv_eq_of_forall_mul_eq_one hk α hld hlc hodd _ fun β hinv ↦ ?_
  have h1 := congrArg (GammaGroup.modTwoCoeff hk2 (3 * k + 1) hld hlc hodd) hinv
  rw [gammaMul_modTwoCoeff_three_mul_add_one hk hk_even α β, GammaGroup.modTwoCoeff_one] at h1
  have hβk : β k = -α k := inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv le_rfl (by omega)
  have hβk1 : β (k + 1) = -α (k + 1) :=
    inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv (by omega) (by omega)
  have hsp := inv_linear_sum_mod_two hk α β hinv (by omega) hlc
    (by omega : 3 * k + 1 - k + 1 = 2 * k + 2) (by omega : 3 * k + 1 + 1 = 3 * k + 2)
  have hfilt : (Finset.Icc k (3 * k + 1 - 2 * k + 2)).filter
      (fun i ↦ 2 * i ≤ 3 * k + 1 - k + 2 ∧ i % 2 = 1) = {k + 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hfilt, Finset.sum_singleton, show 3 * k + 1 - 2 * (k + 1) + 2 = k + 1 by omega] at hsp
  rw [hβk, hβk1, neg_sq, neg_sq, map_add, map_add, map_add, hsp, ← map_add, ← map_add,
    ← map_add] at h1
  convert h1 using 2; ring

/-- Inverse formula in `GammaGroup R k hk2` for `5 ≤ k` and `k % 4 = 0` at degree `3 * k + 3`
(item `(h)`). -/
theorem gammaInv_modTwoCoeff_three_mul_add_three (hk : 5 ≤ k) (hk_mod : k % 4 = 0) (α : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k + 3 :=
      reductionBound_le_three_mul_add_three_of_mod_four hk hk_mod
    let hlc : 3 * k + 3 < commutatorBound k := three_mul_add_three_lt_commutatorBound hk_mod
    let hodd : (3 * k + 3) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k + 3) hld hlc hodd (GammaGroup.ofCoeffs R k hk2 α)⁻¹ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k + 3) + ∑ i ∈ Finset.Icc k (2 * k + 4), (i : R) * α i * α (3 * k + 4 - i)) := by
  intro hk2 hld hlc hodd
  refine modTwoCoeff_inv_eq_of_forall_mul_eq_one hk α hld hlc hodd _ fun β hinv ↦ ?_
  have h1 := congrArg (GammaGroup.modTwoCoeff hk2 (3 * k + 3) hld hlc hodd) hinv
  rw [gammaMul_modTwoCoeff_three_mul_add_three hk hk_mod α β, GammaGroup.modTwoCoeff_one] at h1
  have hβk1 : β (k + 1) = -α (k + 1) :=
    inv_exact_eq_zero_of_le_two_mul_sub_two hk α β hinv (by omega) (by omega)
  have hsp := inv_linear_sum_mod_two hk α β hinv (by omega) hlc
    (by omega : 3 * k + 3 - k + 1 = 2 * k + 4) rfl
  have hfilt : (Finset.Icc k (3 * k + 3 - 2 * k + 2)).filter
      (fun i ↦ 2 * i ≤ 3 * k + 3 - k + 2 ∧ i % 2 = 1) = {k + 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hfilt, Finset.sum_singleton, show 3 * k + 3 - 2 * (k + 1) + 2 = k + 3 by omega] at hsp
  rw [hβk1, neg_sq, map_add, map_add, hsp, ← map_add, ← map_add] at h1
  rw [show α (3 * k + 3) + β (3 * k + 3) +
        ((∑ i ∈ Finset.Icc k (2 * k + 4), (i : R) * α i * α (3 * k + 4 - i)) +
          α (k + 1) ^ 2 * α (k + 3)) +
        α (k + 3) * α (k + 1) ^ 2 =
      (β (3 * k + 3) +
        (α (3 * k + 3) + ∑ i ∈ Finset.Icc k (2 * k + 4), (i : R) * α i * α (3 * k + 4 - i))) +
        2 * (α (k + 3) * α (k + 1) ^ 2) by ring,
    map_add, mk_two_mul_self_eq_zero, add_zero] at h1
  exact h1

/-- Canonical inverse representative formula in `GammaGroup R k hk2` for `5 ≤ k`: combines all
cases `(a)`–`(h)` with `0` in even degrees `l ≥ reductionBound k`. -/
noncomputable def gammaInvCoeff (k : ℕ) (α : ℕ → R) (l : ℕ) : R :=
  if l < k then 0
  else if l ≤ 2 * k - 2 then -α l
  else if l < reductionBound k then
    -α l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * α (l - i + 1)
  else if l % 2 = 0 then 0
  else if l ≤ 3 * k - 3 then
    -α l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * α (l - i + 1)
  else if l = 3 * k - 2 then
    α l + (∑ i ∈ Finset.Icc k (2 * k - 1), (i : R) * α i * α (3 * k - 1 - i)) +
      ((k.choose 2 + 1 : ℕ) : R) * α k ^ 3
  else if l = 3 * k - 1 then
    α l + (∑ i ∈ Finset.Icc k (2 * k), (i : R) * α i * α (3 * k - i)) +
      ((k + 1).choose 2 : R) * α (k + 1) * α k ^ 2
  else if l = 3 * k then
    α l + (∑ i ∈ Finset.Icc k (2 * k + 1), (i : R) * α i * α (3 * k + 1 - i)) +
      (k.choose 2 : R) * α k * α (k + 1) ^ 2 +
      ((k + 2).choose 2 + 1 : R) * α (k + 2) * α k ^ 2
  else if l = 3 * k + 1 then
    α l + (∑ i ∈ Finset.Icc k (2 * k + 2), (i : R) * α i * α (3 * k + 2 - i)) +
      ((k + 1).choose 2 + 1 : R) * α (k + 1) ^ 3 +
      ((k + 3).choose 2 : R) * α (k + 3) * α k ^ 2
  else if l = 3 * k + 3 then
    α l + ∑ i ∈ Finset.Icc k (2 * k + 4), (i : R) * α i * α (3 * k + 4 - i)
  else 0

/-- Canonical inverse identity `(ofCoeffs α)⁻¹ = ofCoeffs (gammaInvCoeff k α)` in
`GammaGroup R k hk2` for `5 ≤ k`. -/
theorem gammaInv_ofCoeffs_eq (hk : 5 ≤ k) (α : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    (GammaGroup.ofCoeffs R k hk2 α)⁻¹ = GammaGroup.ofCoeffs R k hk2 (gammaInvCoeff k α) := by
  intro hk2
  rw [GammaGroup.ext_coords hk2]
  refine ⟨fun l hkl hl_d ↦ ?_, fun l hld hlc hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk2 _ hkl hl_d]
    have hlt_k : ¬l < k := not_lt.mpr hkl
    by_cases h2k : l ≤ 2 * k - 2
    · rw [gammaInv_exactCoeff_of_le_two_mul_sub_two hk α hkl h2k, gammaInvCoeff,
        ite_eq_right hlt_k, ite_eq_left h2k]
    · have h2k_ge : 2 * k - 1 ≤ l := by omega
      rw [gammaInv_exactCoeff_of_le_reductionBound_sub_one hk α h2k_ge hl_d, gammaInvCoeff,
        ite_eq_right hlt_k, ite_eq_right h2k, ite_eq_left hl_d]
  · rw [GammaGroup.modTwoCoeff_ofCoeffs hk2 _ hld hlc hodd]
    have h1 : ¬l < k := by have := (reductionBound_bounds k).1; omega
    have h2 : ¬l ≤ 2 * k - 2 := by have := (reductionBound_bounds k).1; omega
    have h3 : ¬l < reductionBound k := not_lt.mpr hld
    have h4 : ¬l % 2 = 0 := by omega
    by_cases hl3 : l ≤ 3 * k - 3
    · rw [gammaInv_modTwoCoeff_of_le_three_mul_sub_three hk α hld hl3 hodd, gammaInvCoeff,
        ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hl3]
    · have h5 : ¬l ≤ 3 * k - 3 := hl3
      have hcb := commutatorBound_def k
      rcases eq_or_ne l (3 * k - 2) with rfl | h3m2
      · have hk_odd : k % 2 = 1 := by omega
        rw [gammaInv_modTwoCoeff_three_mul_sub_two hk hk_odd α, gammaInvCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_left rfl]
      rcases eq_or_ne l (3 * k - 1) with rfl | h3m1
      · have hk_even : k % 2 = 0 := by omega
        rw [gammaInv_modTwoCoeff_three_mul_sub_one hk hk_even α, gammaInvCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_right h3m2, ite_eq_left rfl]
      rcases eq_or_ne l (3 * k) with rfl | h3m
      · have hk_odd : k % 2 = 1 := by omega
        rw [gammaInv_modTwoCoeff_three_mul hk hk_odd α, gammaInvCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_right h3m2, ite_eq_right h3m1, ite_eq_left rfl]
      rcases eq_or_ne l (3 * k + 1) with rfl | h3p1
      · have hk_even : k % 2 = 0 := by omega
        rw [gammaInv_modTwoCoeff_three_mul_add_one hk hk_even α, gammaInvCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_right h3m2, ite_eq_right h3m1, ite_eq_right h3m, ite_eq_left rfl]
      · have hk_mod : k % 4 = 0 ∧ l = 3 * k + 3 := by split_ifs at hcb <;> omega
        rcases hk_mod with ⟨hk4, rfl⟩
        rw [gammaInv_modTwoCoeff_three_mul_add_three hk hk4 α, gammaInvCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_right h3m2, ite_eq_right h3m1, ite_eq_right h3m, ite_eq_right h3p1,
          ite_eq_left rfl]

end InverseFormulas

/-- Counterexample refuting the literal lower bound `d_k - 1 ≤ l ≤ 3k - 3` in the even case of
the inverse formula: for `k = 7` over `ℤ` (`d_7 = 15`, `d_7 - 1 = 14`), the element
`f = p'(x + x^{14} + O(x^{22}))` in `GammaGroup ℤ 7 _` has exact degree-`14` coefficient `-1 ≠ 0`
in `f⁻¹`, whereas the literal `0` clause at even `l = d_k - 1` predicts `0`. -/
theorem gammaInv_even_boundary_counterexample :
    let hk2 : 2 ≤ 7 := by decide
    let α : ℕ → ℤ := fun i ↦ if i = 14 then 1 else 0
    let f : GammaGroup ℤ 7 hk2 := GammaGroup.ofCoeffs ℤ 7 hk2 α
    reductionBound 7 - 1 = 14 ∧ (14 : ℕ) % 2 = 0 ∧
      GammaGroup.exactCoeff hk2 14 (by decide) f⁻¹ = -1 ∧
      GammaGroup.exactCoeff hk2 14 (by decide) f⁻¹ ≠ 0 := by
  intro hk2 α f
  have h14 : GammaGroup.exactCoeff hk2 14 (by decide) f⁻¹ = -1 := by
    rw [gammaInv_exactCoeff_of_le_reductionBound_sub_one (by decide) α (l := 14) (by decide)
      (by decide)]
    have hsum : (∑ i ∈ Finset.Icc (7 : ℕ) (14 - 7 + 1), (i : ℤ) * α i * α (14 - i + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi7, hi8⟩
      have hne : i ≠ 14 := by omega
      rw [show α i = 0 from ite_eq_right hne, mul_zero, zero_mul]
    rw [hsum, add_zero]; rfl
  refine ⟨by decide, by decide, h14, ?_⟩
  rw [h14]; decide

end Papers.arxiv_2407_14019
