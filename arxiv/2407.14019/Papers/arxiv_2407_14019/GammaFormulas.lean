module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pavez-Cornejo, "On the
   abelianization of certain groups of formal power series", arXiv:2407.14019,
   https://arxiv.org/abs/2407.14019v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2407_14019.GammaProductFormulas

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Commutator Formulas in `\Gamma_k` (`5 ≤ k`)

This module formalizes the commutator formulas in `GammaGroup R k hk2`
(`\Gamma_k = \mathcal{J}_k^{c_k}(R) / H_k`) for `5 ≤ k` from the end of the Appendix (Section 4)
of `arXiv:2407.14019` (`v1`), proved over an arbitrary commutative ring `[CommRing R]` under
standard Lean axioms, together with specializations over `ℤ` and for `k % 4 = 0`, and a concrete
counterexample over `Polynomial ℤ` at `k = 6` for the omitted `C(k + 1, 2)` term in degree
`3 * k + 1`.

## Main declarations

* `Papers.arxiv_2407_14019.gammaComm_exactCoeff_eq_sub_of_lt_reductionBound` and
  `Papers.arxiv_2407_14019.gammaComm_modTwoCoeff_eq_sub_of_odd`: difference identities
  expressing the exact and odd modulo-`2R` coordinates of `⁅x, y⁆` as the difference of those of
  `x * y` and `y * x`.
* `Papers.arxiv_2407_14019.gammaComm_exactCoeff_of_le_two_mul_sub_one` through
  `Papers.arxiv_2407_14019.gammaComm_modTwoCoeff_three_mul_add_three`: closed-form exact and
  modulo-`2R` commutator coordinate formulas in `GammaGroup R k hk2` for `5 ≤ k`.
* `Papers.arxiv_2407_14019.gammaComm_modTwoCoeff_three_mul_add_one_of_symm_sq_mem`,
  `Papers.arxiv_2407_14019.gammaComm_modTwoCoeff_three_mul_add_one_int`, and
  `Papers.arxiv_2407_14019.gammaComm_modTwoCoeff_three_mul_add_one_mod_four_eq_zero`:
  specializations in degree `3 * k + 1` where the `C(k + 1, 2)` term vanishes modulo `2R`.
* `Papers.arxiv_2407_14019.gammaCommCoeff`,
  `Papers.arxiv_2407_14019.gammaCommCoeff_of_even_ge_reductionBound`, and
  `Papers.arxiv_2407_14019.gammaComm_ofCoeffs_eq`: canonical commutator representative formula
  in `GammaGroup R k hk2`.
* `Papers.arxiv_2407_14019.gammaComm_three_mul_add_one_polynomial_int_counterexample`:
  counterexample over `Polynomial ℤ` at `k = 6` in degree `19 = 3 * 6 + 1`.

## Source correspondence

* Section 4, `\label{cor:conmu}` (`arXiv:2407.14019v1`, lines 1539–1564): Commutator formulas
  `1`–`9` in `\Gamma_k` for `k ≥ 5` (`gammaComm_exactCoeff_of_le_two_mul_sub_one`,
  `gammaComm_exactCoeff_of_lt_reductionBound`, `gammaComm_modTwoCoeff_of_le_three_mul_sub_three`,
  `gammaComm_modTwoCoeff_three_mul_sub_two`, `gammaComm_modTwoCoeff_three_mul_sub_one`,
  `gammaComm_modTwoCoeff_three_mul`, `gammaComm_modTwoCoeff_three_mul_add_one`,
  `gammaCommCoeff_of_even_ge_reductionBound`, `gammaComm_modTwoCoeff_three_mul_add_three`,
  `gammaComm_ofCoeffs_eq`), with the `C(k + 1, 2) (α_{k+1} β_{k+1}^2 + β_{k+1} α_{k+1}^2)` term
  restored in item `7` over general rings and proved to vanish over `ℤ` or when `k % 4 = 0`.

## Formalization Notes

* Section 4, commutator item `7` (`arXiv:2407.14019v1`, line 1558): under the standing Section 4
  assumption that `R` is a torsion-free domain (line 1252), omits the term
  `C(k + 1, 2) (α_{k+1} β_{k+1}^2 + β_{k+1} α_{k+1}^2)` when `k % 2 = 0`. Over `R = ℤ` (or
  whenever `a b^2 + b a^2 ∈ 2R` for all `a, b ∈ R`), or when `k % 4 = 0`, this term vanishes
  modulo `2R` (`gammaComm_modTwoCoeff_three_mul_add_one_int`,
  `gammaComm_modTwoCoeff_three_mul_add_one_mod_four_eq_zero`). Over the torsion-free domain
  `R = Polynomial ℤ` at `k = 6`, `C(7, 2) = 21 ≡ 1 (mod 2)` and `[x + x^7, x + X x^7]` has
  degree-`19` coefficient congruent to `X^2 + X ≢ 0 (mod 2 Polynomial ℤ)` while the omitted
  formula predicts `0` (`gammaComm_three_mul_add_one_polynomial_int_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

open scoped commutatorElement

/-! ### Local modulo-`2R` algebraic helpers -/

section Helpers

private theorem commutatorElement_mul_swap {G : Type*} [Group G] (f g : G) :
    ⁅f, g⁆ * (g * f) = f * g := by group

private theorem natCast_choose_two_mod_two_of_mod_four_one {n : ℕ} (hn : n % 4 = 1) :
    (n.choose 2) % 2 = 0 := by
  set m := n / 4
  have h1 : n = 4 * m + 1 := by omega
  have h2 : n - 1 = 4 * m := by omega
  rw [Nat.choose_two_right, h2, h1, show (4 * m + 1) * (4 * m) = 2 * (2 * ((4 * m + 1) * m)) by
    ring, Nat.mul_div_cancel_left _ (by decide)]
  omega

private theorem mk_two_eq_zero {R : Type*} [CommRing R] :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (2 : R) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private theorem mk_nat_even_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : n % 2 = 0) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (n : R) = 0 := by
  rw [show n = 2 * (n / 2) by omega, Nat.cast_mul, Nat.cast_ofNat, map_mul, mk_two_eq_zero,
    zero_mul]

private theorem mk_int_even_eq_zero {R : Type*} [CommRing R] {z : ℤ} (hz : z % 2 = 0) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (z : R) = 0 := by
  rw [show z = 2 * (z / 2) by omega, Int.cast_mul, Int.cast_ofNat, map_mul, mk_two_eq_zero,
    zero_mul]

private theorem mk_neg {R : Type*} [CommRing R] (a : R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (-a) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) a := by
  rw [Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.mpr ⟨-a, by ring⟩

private theorem mk_sub_comm {R : Type*} [CommRing R] (a b : R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (a - b) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (a + b) := by
  rw [sub_eq_add_neg, map_add, mk_neg, ← map_add]

private theorem mk_two_mul_self_eq_zero {R : Type*} [CommRing R] (a : R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (2 * a) = 0 := by
  rw [map_mul, mk_two_eq_zero, zero_mul]

private theorem mk_choose_two_mod_four_zero_add_one {R : Type*} [CommRing R] {k : ℕ}
    (hk : k % 4 = 0) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (((k + 1).choose 2 : ℕ) : R) = 0 :=
  mk_nat_even_eq_zero (natCast_choose_two_mod_two_of_mod_four_one (by omega))

end Helpers

/-! ### Commutator formulas in `GammaGroup R k hk2` (`5 ≤ k`) and `3k + 1` counterexample -/

section CommutatorFormulas

variable {R : Type*} [CommRing R] {k : ℕ}

private theorem commutator_exactCoeff_eq_zero_of_lt_two_mul {hk2 : 2 ≤ k}
    (x y : GammaGroup R k hk2) {i : ℕ} (hi2 : 2 ≤ i) (hi : i < 2 * k) :
    GammaGroup.exactCoeff hk2 i (hi.trans (two_mul_lt_reductionBound k)) ⁅x, y⁆ = 0 := by
  obtain ⟨f, rfl⟩ := jkToGamma_surjective hk2 x
  obtain ⟨g, rfl⟩ := jkToGamma_surjective hk2 y
  rw [← map_commutatorElement, GammaGroup.exactCoeff_jkToGamma]
  have hmem : (⁅f, g⁆ : Jk R k).1 ∈ jenningsSubgroup R (2 * k) :=
    commutator_mem_jenningsSubgroup_two_mul hk2 f.2 g.2
  exact mem_jenningsSubgroup_iff_coeff.mp hmem i hi2 hi

private theorem exists_ofCoeffs_commutator {hk2 : 2 ≤ k} (x y : GammaGroup R k hk2) :
    ∃ δ : ℕ → R, (∀ i < 2 * k, δ i = 0) ∧ GammaGroup.ofCoeffs R k hk2 δ = ⁅x, y⁆ := by
  obtain ⟨δ', hδ'⟩ := GammaGroup.exists_ofCoeffs hk2 ⁅x, y⁆
  refine ⟨fun i ↦ if 2 * k ≤ i then δ' i else 0,
    fun i hi ↦ ite_eq_right (not_le.mpr hi), ?_⟩
  rw [← hδ', GammaGroup.ext_coords hk2]
  refine ⟨fun i hik hi_d ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk2 _ hik hi_d,
      GammaGroup.exactCoeff_ofCoeffs hk2 _ hik hi_d]
    by_cases h2k : 2 * k ≤ i
    · rw [ite_eq_left h2k]
    · rw [ite_eq_right h2k]
      have h0 := commutator_exactCoeff_eq_zero_of_lt_two_mul x y (hk2.trans hik) (not_le.mp h2k)
      rw [← hδ', GammaGroup.exactCoeff_ofCoeffs hk2 δ' hik hi_d] at h0
      exact h0.symm
  · have h2k : 2 * k ≤ i := (two_mul_lt_reductionBound k).le.trans hid
    rw [GammaGroup.modTwoCoeff_ofCoeffs hk2 _ hid hic hodd,
      GammaGroup.modTwoCoeff_ofCoeffs hk2 _ hid hic hodd, ite_eq_left h2k]

private theorem commutator_ofCoeffs_typeA_eq_zero_of_le (hk : 5 ≤ k) (δ γ : ℕ → R)
    (hδ : ∀ i < 2 * k, δ i = 0) {l : ℕ} (hl : l ≤ 3 * k - 2) :
    (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * δ i * γ (l - i + 1)) = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨_, him⟩
  rw [hδ i (by omega), mul_zero, zero_mul]

private theorem typeA_sum_comm_sub (hk : 5 ≤ k) (α β : ℕ → R) {l : ℕ} (hl : 2 * k - 1 ≤ l) :
    (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)) -
      (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * β i * α (l - i + 1)) =
      ∑ i ∈ Finset.Icc k (l - k + 1), ((2 * i - l - 1 : ℤ) : R) * α i * β (l - i + 1) := by
  have hbij : (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * β i * α (l - i + 1)) =
      ∑ i ∈ Finset.Icc k (l - k + 1), ((l - i + 1 : ℕ) : R) * α i * β (l - i + 1) := by
    refine Finset.sum_bij (fun i _ ↦ l - i + 1) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_Icc.mp hi₁ with ⟨_, him₁⟩
      rcases Finset.mem_Icc.mp hi₂ with ⟨_, him₂⟩
      omega
    · rcases Finset.mem_Icc.mp hj with ⟨hjk, hjm⟩
      exact ⟨l - j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rcases Finset.mem_Icc.mp hi with ⟨_, him⟩
      rw [show l - (l - i + 1) + 1 = i by omega]
      ring
  rw [hbij, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨_, him⟩
  have hcast : (i : R) - ((l - i + 1 : ℕ) : R) = ((2 * (i : ℤ) - l - 1 : ℤ) : R) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : i ≤ l), Nat.cast_one]
    push_cast
    ring
  rw [← sub_mul, ← sub_mul, hcast]

private theorem sum_diff_mod_two_eq_zero (α β : ℕ → R) {l : ℕ}
    (hk : 5 ≤ k) (hkl : 2 * k - 1 ≤ l) (hodd : l % 2 = 1) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      ((∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)) -
       (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * β i * α (l - i + 1))) = 0 := by
  rw [typeA_sum_comm_sub hk α β hkl, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hev : (2 * (i : ℤ) - (l : ℤ) - 1) % 2 = 0 := by omega
  rw [mul_assoc, map_mul, mk_int_even_eq_zero hev, zero_mul]

/-- For `5 ≤ k`, the exact coefficients of `⁅x, y⁆` in degrees `k ≤ l < reductionBound k` equal
the difference of the exact coefficients of `x * y` and `y * x`. -/
theorem gammaComm_exactCoeff_eq_sub_of_lt_reductionBound (hk : 5 ≤ k)
    (x y : GammaGroup R k ((Nat.le_add_left 2 3).trans hk)) {l : ℕ} (hkl : k ≤ l)
    (hl_d : l < reductionBound k) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 l hl_d ⁅x, y⁆ =
      GammaGroup.exactCoeff hk2 l hl_d (x * y) - GammaGroup.exactCoeff hk2 l hl_d (y * x) := by
  intro hk2
  obtain ⟨δ, hδ, hδ_eq⟩ := exists_ofCoeffs_commutator x y
  obtain ⟨γ, hγ_eq⟩ := GammaGroup.exists_ofCoeffs hk2 (y * x)
  have hmul : GammaGroup.ofCoeffs R k hk2 δ * GammaGroup.ofCoeffs R k hk2 γ = x * y := by
    rw [hδ_eq, hγ_eq, commutatorElement_mul_swap]
  have hlt_32 : l ≤ 3 * k - 2 := by have := reductionBound_le_three_mul_sub_three hk; omega
  rcases le_or_gt l (2 * k - 2) with hl2k | hl2k
  · have hc := congrArg (GammaGroup.exactCoeff hk2 l hl_d) hmul
    rw [gammaMul_exactCoeff_of_le_two_mul_sub_two hk δ γ hkl hl2k,
      ← GammaGroup.exactCoeff_ofCoeffs hk2 δ hkl hl_d,
      ← GammaGroup.exactCoeff_ofCoeffs hk2 γ hkl hl_d, hδ_eq, hγ_eq] at hc
    linear_combination hc
  · have hc := congrArg (GammaGroup.exactCoeff hk2 l hl_d) hmul
    rw [gammaMul_exactCoeff_of_le_reductionBound_sub_one hk δ γ (by omega) hl_d,
      commutator_ofCoeffs_typeA_eq_zero_of_le hk δ γ hδ hlt_32, add_zero,
      ← GammaGroup.exactCoeff_ofCoeffs hk2 δ hkl hl_d,
      ← GammaGroup.exactCoeff_ofCoeffs hk2 γ hkl hl_d, hδ_eq, hγ_eq] at hc
    linear_combination hc

private theorem gammaComm_exactCoeff_eq_sub_sum_of_lt_reductionBound (hk : 5 ≤ k)
    (α β : ℕ → R) {l : ℕ} (hkl : k ≤ l) (hl_d : l < reductionBound k) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 l hl_d
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      if l ≤ 2 * k - 1 then 0
      else ∑ i ∈ Finset.Icc k (l - k + 1), ((2 * i - l - 1 : ℤ) : R) * α i * β (l - i + 1) := by
  intro hk2
  rw [gammaComm_exactCoeff_eq_sub_of_lt_reductionBound hk _ _ hkl hl_d]
  rcases le_or_gt l (2 * k - 2) with hl2k | hl2k
  · rw [ite_eq_left (by omega), gammaMul_exactCoeff_of_le_two_mul_sub_two hk α β hkl hl2k,
      gammaMul_exactCoeff_of_le_two_mul_sub_two hk β α hkl hl2k]
    ring
  · have hl_lo : 2 * k - 1 ≤ l := by omega
    rw [gammaMul_exactCoeff_of_le_reductionBound_sub_one hk α β hl_lo hl_d,
      gammaMul_exactCoeff_of_le_reductionBound_sub_one hk β α hl_lo hl_d]
    have hsub : (α l + β l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)) -
        (β l + α l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * β i * α (l - i + 1)) =
        ∑ i ∈ Finset.Icc k (l - k + 1), ((2 * i - l - 1 : ℤ) : R) * α i * β (l - i + 1) := by
      linear_combination typeA_sum_comm_sub hk α β hl_lo
    rw [hsub]
    rcases eq_or_ne l (2 * k - 1) with rfl | hne
    · rw [ite_eq_left le_rfl, show 2 * k - 1 - k + 1 = k by omega, Finset.Icc_self,
        Finset.sum_singleton, show (2 * (k : ℤ) - ↑(2 * k - 1) - 1 : ℤ) = 0 by omega]
      simp
    · rw [ite_eq_right (by omega : ¬l ≤ 2 * k - 1)]

/-- Commutator formula in `GammaGroup R k hk2` for `5 ≤ k` and `k ≤ l ≤ 2 * k - 1`: the `l`-th
exact coefficient of `⁅ofCoeffs α, ofCoeffs β⁆` is `0`. -/
theorem gammaComm_exactCoeff_of_le_two_mul_sub_one (hk : 5 ≤ k) (α β : ℕ → R) {l : ℕ}
    (hkl : k ≤ l) (hl : l ≤ 2 * k - 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hl_d : l < reductionBound k := hl.trans_lt (two_mul_sub_one_lt_reductionBound hk)
    GammaGroup.exactCoeff hk2 l hl_d
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ = 0 := by
  intro hk2 hl_d
  rw [gammaComm_exactCoeff_eq_sub_sum_of_lt_reductionBound hk α β hkl hl_d, ite_eq_left hl]

/-- Commutator formula in `GammaGroup R k hk2` for `5 ≤ k` and `2 * k ≤ l < reductionBound k`:
the `l`-th exact coefficient of `⁅ofCoeffs α, ofCoeffs β⁆` equals
`∑ i ∈ Icc k (l - k + 1), (2 * i - l - 1) * α i * β (l - i + 1)`. -/
theorem gammaComm_exactCoeff_of_lt_reductionBound (hk : 5 ≤ k) (α β : ℕ → R) {l : ℕ}
    (hl_lo : 2 * k ≤ l) (hl_d : l < reductionBound k) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 l hl_d
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      ∑ i ∈ Finset.Icc k (l - k + 1), ((2 * i - l - 1 : ℤ) : R) * α i * β (l - i + 1) := by
  intro hk2
  rw [gammaComm_exactCoeff_eq_sub_sum_of_lt_reductionBound hk α β (by omega) hl_d,
    ite_eq_right (by omega : ¬l ≤ 2 * k - 1)]

private theorem exact_comm_odd_mem_span_two (hk : 5 ≤ k)
    (x y : GammaGroup R k ((Nat.le_add_left 2 3).trans hk)) {i : ℕ} (hi2k : 2 * k ≤ i)
    (hi_d : i < reductionBound k) (hodd : i % 2 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (GammaGroup.exactCoeff hk2 i hi_d ⁅x, y⁆) = 0 := by
  intro hk2
  obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk2 x
  obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk2 y
  rw [gammaComm_exactCoeff_of_lt_reductionBound hk α β hi2k hi_d, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hev : (2 * (j : ℤ) - (i : ℤ) - 1) % 2 = 0 := by omega
  simp only [mul_assoc, map_mul, mk_int_even_eq_zero hev, zero_mul]

private theorem modTwoCoeff_comm_eq_zero_of_le_three_mul_sub_three (hk : 5 ≤ k)
    (x y : GammaGroup R k ((Nat.le_add_left 2 3).trans hk)) {l : ℕ}
    (hld : reductionBound k ≤ l) (hl3 : l ≤ 3 * k - 3) (hodd : l % 2 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hlc : l < commutatorBound k := lt_commutatorBound_of_le_three_mul (hl3.trans (by omega))
    GammaGroup.modTwoCoeff hk2 l hld hlc hodd ⁅x, y⁆ = 0 := by
  intro hk2 hlc
  obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk2 x
  obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk2 y
  obtain ⟨δ, hδ, hδ_eq⟩ := exists_ofCoeffs_commutator
    (GammaGroup.ofCoeffs R k hk2 α) (GammaGroup.ofCoeffs R k hk2 β)
  obtain ⟨γ, hγ_eq⟩ := GammaGroup.exists_ofCoeffs hk2
    (GammaGroup.ofCoeffs R k hk2 β * GammaGroup.ofCoeffs R k hk2 α)
  have hmul : GammaGroup.ofCoeffs R k hk2 δ * GammaGroup.ofCoeffs R k hk2 γ =
      GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β := by
    rw [hδ_eq, hγ_eq, commutatorElement_mul_swap]
  have hc := congrArg (GammaGroup.modTwoCoeff hk2 l hld hlc hodd) hmul
  rw [gammaMul_modTwoCoeff_of_le_three_mul_sub_three hk δ γ hld hl3 hodd,
    commutator_ofCoeffs_typeA_eq_zero_of_le hk δ γ hδ (hl3.trans (by omega)), add_zero, map_add,
    ← GammaGroup.modTwoCoeff_ofCoeffs hk2 δ hld hlc hodd,
    ← GammaGroup.modTwoCoeff_ofCoeffs hk2 γ hld hlc hodd, hδ_eq, hγ_eq,
    gammaMul_modTwoCoeff_of_le_three_mul_sub_three hk β α hld hl3 hodd,
    gammaMul_modTwoCoeff_of_le_three_mul_sub_three hk α β hld hl3 hodd] at hc
  have hsub := eq_sub_of_add_eq hc
  rw [hsub, ← map_sub]
  have hl2k : 2 * k - 1 ≤ l := by have := (reductionBound_bounds k).1; omega
  have h0 := sum_diff_mod_two_eq_zero α β hk hl2k hodd
  have hring : (α l + β l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)) -
      (β l + α l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * β i * α (l - i + 1)) =
      (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)) -
      (∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * β i * α (l - i + 1)) := by ring
  rw [hring, h0]

private theorem commutator_linear_sum_mod_two_eq_zero (hk : 5 ≤ k)
    (x y : GammaGroup R k ((Nat.le_add_left 2 3).trans hk)) (δ : ℕ → R)
    (hδ : ∀ i < 2 * k, δ i = 0)
    (hδ_eq : GammaGroup.ofCoeffs R k ((Nat.le_add_left 2 3).trans hk) δ = ⁅x, y⁆)
    {m : ℕ} (hm : m ≤ reductionBound k) (ξ : ℕ → R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (∑ i ∈ Finset.Icc k m, (i : R) * δ i * ξ i) = 0 := by
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
  rcases lt_or_ge i (2 * k) with hi2k | hi2k
  · rw [hδ i hi2k, mul_zero, zero_mul, map_zero]
  · rcases Nat.mod_two_eq_zero_or_one i with hie | hio
    · simp only [mul_assoc, map_mul, mk_nat_even_eq_zero hie, zero_mul]
    · rcases lt_or_eq_of_le (him.trans hm) with hi_lt_d | rfl
      · have h0 := exact_comm_odd_mem_span_two hk x y hi2k hi_lt_d hio
        dsimp only at h0
        rw [← hδ_eq, GammaGroup.exactCoeff_ofCoeffs hk2 δ hik hi_lt_d] at h0
        simp only [mul_assoc, map_mul, h0, mul_zero, zero_mul]
      · have hi3 : reductionBound k ≤ 3 * k - 3 := reductionBound_le_three_mul_sub_three hk
        have hic : reductionBound k < commutatorBound k :=
          lt_commutatorBound_of_le_three_mul (hi3.trans (by omega))
        have h0 := modTwoCoeff_comm_eq_zero_of_le_three_mul_sub_three hk x y le_rfl hi3 hio
        dsimp only at h0
        rw [← hδ_eq, GammaGroup.modTwoCoeff_ofCoeffs hk2 δ le_rfl hic hio] at h0
        simp only [mul_assoc, map_mul, h0, mul_zero, zero_mul]

/-- For `5 ≤ k` and every odd `reductionBound k ≤ l < commutatorBound k`, `modTwoCoeff` of
`⁅x, y⁆` equals `modTwoCoeff l (x * y) - modTwoCoeff l (y * x)`. -/
theorem gammaComm_modTwoCoeff_eq_sub_of_odd (hk : 5 ≤ k)
    (x y : GammaGroup R k ((Nat.le_add_left 2 3).trans hk)) {l : ℕ}
    (hld : reductionBound k ≤ l) (hlc : l < commutatorBound k) (hodd : l % 2 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.modTwoCoeff hk2 l hld hlc hodd ⁅x, y⁆ =
      GammaGroup.modTwoCoeff hk2 l hld hlc hodd (x * y) -
        GammaGroup.modTwoCoeff hk2 l hld hlc hodd (y * x) := by
  intro hk2
  obtain ⟨δ, hδ, hδ_eq⟩ := exists_ofCoeffs_commutator x y
  obtain ⟨γ, hγ_eq⟩ := GammaGroup.exists_ofCoeffs hk2 (y * x)
  have hmul : GammaGroup.ofCoeffs R k hk2 δ * GammaGroup.ofCoeffs R k hk2 γ = x * y := by
    rw [hδ_eq, hγ_eq, commutatorElement_mul_swap]
  have hc := congrArg (GammaGroup.modTwoCoeff hk2 l hld hlc hodd) hmul
  have hl_lhs : GammaGroup.modTwoCoeff hk2 l hld hlc hodd
      (GammaGroup.ofCoeffs R k hk2 δ * GammaGroup.ofCoeffs R k hk2 γ) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (δ l + γ l) := by
    have hrb := (reductionBound_bounds k).1
    have hrb_def := reductionBound_def k
    by_cases hl3 : l ≤ 3 * k - 3
    · rw [gammaMul_modTwoCoeff_of_le_three_mul_sub_three hk δ γ hld hl3 hodd, map_add,
        commutator_linear_sum_mod_two_eq_zero hk x y δ hδ hδ_eq (by omega) _, add_zero]
    · have hcb := commutatorBound_def k
      rcases eq_or_ne l (3 * k - 2) with rfl | h3m2
      · have hk_odd : k % 2 = 1 := by omega
        rw [gammaMul_modTwoCoeff_three_mul_sub_two hk hk_odd δ γ, hδ k (by omega), mul_zero,
          zero_mul, add_zero, map_add,
          commutator_linear_sum_mod_two_eq_zero hk x y δ hδ hδ_eq (by omega) _, add_zero]
      rcases eq_or_ne l (3 * k - 1) with rfl | h3m1
      · have hk_even : k % 2 = 0 := by omega
        rw [gammaMul_modTwoCoeff_three_mul_sub_one hk hk_even δ γ, hδ (k + 1) (by omega),
          mul_zero, zero_mul, add_zero, map_add,
          commutator_linear_sum_mod_two_eq_zero hk x y δ hδ hδ_eq (by omega) _, add_zero]
      rcases eq_or_ne l (3 * k) with rfl | h3m
      · have hk_odd : k % 2 = 1 := by omega
        rw [gammaMul_modTwoCoeff_three_mul hk hk_odd δ γ, hδ k (by omega), hδ (k + 2) (by omega),
          mul_zero, mul_zero, zero_mul, zero_mul, add_zero, add_zero, map_add,
          commutator_linear_sum_mod_two_eq_zero hk x y δ hδ hδ_eq hrb _, add_zero]
      rcases eq_or_ne l (3 * k + 1) with rfl | h3p1
      · have hk_even : k % 2 = 0 := by omega
        have hm_rb : 2 * k + 2 ≤ reductionBound k := by split_ifs at hrb_def <;> omega
        rw [gammaMul_modTwoCoeff_three_mul_add_one hk hk_even δ γ, hδ (k + 1) (by omega),
          hδ (k + 3) (by omega), mul_zero, mul_zero, zero_mul, zero_mul, add_zero, add_zero,
          map_add, commutator_linear_sum_mod_two_eq_zero hk x y δ hδ hδ_eq hm_rb _, add_zero]
      · have hk_mod : k % 4 = 0 ∧ l = 3 * k + 3 := by split_ifs at hcb <;> omega
        rcases hk_mod with ⟨hk4, rfl⟩
        have hm_rb : 2 * k + 4 ≤ reductionBound k := by split_ifs at hrb_def <;> omega
        rw [gammaMul_modTwoCoeff_three_mul_add_three hk hk4 δ γ, hδ (k + 3) (by omega), zero_mul,
          add_zero, map_add,
          commutator_linear_sum_mod_two_eq_zero hk x y δ hδ hδ_eq hm_rb _, add_zero]
  rw [hl_lhs, map_add, ← GammaGroup.modTwoCoeff_ofCoeffs hk2 δ hld hlc hodd,
    ← GammaGroup.modTwoCoeff_ofCoeffs hk2 γ hld hlc hodd, hδ_eq, hγ_eq] at hc
  exact eq_sub_of_add_eq hc

/-- Commutator formula in `GammaGroup R k hk2` for `5 ≤ k` and odd
`reductionBound k ≤ l ≤ 3 * k - 3`: `modTwoCoeff` of `⁅ofCoeffs α, ofCoeffs β⁆` vanishes. -/
theorem gammaComm_modTwoCoeff_of_le_three_mul_sub_three (hk : 5 ≤ k) (α β : ℕ → R) {l : ℕ}
    (hld : reductionBound k ≤ l) (hl3 : l ≤ 3 * k - 3) (hodd : l % 2 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hlc : l < commutatorBound k := lt_commutatorBound_of_le_three_mul (hl3.trans (by omega))
    GammaGroup.modTwoCoeff hk2 l hld hlc hodd
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ = 0 :=
  modTwoCoeff_comm_eq_zero_of_le_three_mul_sub_three hk _ _ hld hl3 hodd

private theorem mk_comm_tail_diff (hk : 5 ≤ k) (α β : ℕ → R) {l m s : ℕ}
    (hl : 2 * k - 1 ≤ l) (hodd : l % 2 = 1) (hm : l - k + 1 = m) (hs : l + 1 = s)
    (t₁ t₂ : R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α l + β l + (∑ i ∈ Finset.Icc k m, (i : R) * α i * β (s - i)) + t₁) -
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (β l + α l + (∑ i ∈ Finset.Icc k m, (i : R) * β i * α (s - i)) + t₂) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (t₁ + t₂) := by
  rw [← map_sub]
  have hsum := sum_diff_mod_two_eq_zero α β hk hl hodd
  rw [hm] at hsum
  have hidx : ∀ i ∈ Finset.Icc k m, l - i + 1 = s - i := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨_, him⟩
    omega
  have hcon1 : (∑ i ∈ Finset.Icc k m, (i : R) * α i * β (s - i)) =
      ∑ i ∈ Finset.Icc k m, (i : R) * α i * β (l - i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hidx i hi]
  have hcon2 : (∑ i ∈ Finset.Icc k m, (i : R) * β i * α (s - i)) =
      ∑ i ∈ Finset.Icc k m, (i : R) * β i * α (l - i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hidx i hi]
  have hring : (α l + β l + (∑ i ∈ Finset.Icc k m, (i : R) * α i * β (s - i)) + t₁) -
      (β l + α l + (∑ i ∈ Finset.Icc k m, (i : R) * β i * α (s - i)) + t₂) =
      ((∑ i ∈ Finset.Icc k m, (i : R) * α i * β (l - i + 1)) -
        (∑ i ∈ Finset.Icc k m, (i : R) * β i * α (l - i + 1))) + (t₁ - t₂) := by
    rw [← hcon1, ← hcon2]
    ring
  rw [hring, map_add, hsum, zero_add, mk_sub_comm]

/-- Commutator formula in `GammaGroup R k hk2` for `5 ≤ k` and odd `k` at degree `3 * k - 2`. -/
theorem gammaComm_modTwoCoeff_three_mul_sub_two (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k - 2 := reductionBound_le_three_mul_sub_two_of_odd hk hk_odd
    let hlc : 3 * k - 2 < commutatorBound k := lt_commutatorBound_of_le_three_mul (by omega)
    let hodd : (3 * k - 2) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k - 2) hld hlc hodd
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        ((k.choose 2 : R) * (α k * β k ^ 2 + β k * α k ^ 2)) := by
  intro hk2 hld hlc hodd
  rw [gammaComm_modTwoCoeff_eq_sub_of_odd hk _ _ hld hlc hodd,
    gammaMul_modTwoCoeff_three_mul_sub_two hk hk_odd α β,
    gammaMul_modTwoCoeff_three_mul_sub_two hk hk_odd β α,
    mk_comm_tail_diff hk α β (by omega) hodd (by omega) (by omega)]
  congr 1
  ring

/-- Commutator formula in `GammaGroup R k hk2` for `5 ≤ k` and even `k` at degree `3 * k - 1`. -/
theorem gammaComm_modTwoCoeff_three_mul_sub_one (hk : 5 ≤ k) (hk_even : k % 2 = 0) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k - 1 :=
      reductionBound_le_three_mul_sub_one_of_even hk hk_even
    let hlc : 3 * k - 1 < commutatorBound k := lt_commutatorBound_of_le_three_mul (by omega)
    let hodd : (3 * k - 1) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k - 1) hld hlc hodd
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (((k + 1).choose 2 : R) * (α (k + 1) * β k ^ 2 + β (k + 1) * α k ^ 2)) := by
  intro hk2 hld hlc hodd
  rw [gammaComm_modTwoCoeff_eq_sub_of_odd hk _ _ hld hlc hodd,
    gammaMul_modTwoCoeff_three_mul_sub_one hk hk_even α β,
    gammaMul_modTwoCoeff_three_mul_sub_one hk hk_even β α,
    mk_comm_tail_diff hk α β (by omega) hodd (by omega) (by omega)]
  congr 1
  ring

/-- Commutator formula in `GammaGroup R k hk2` for `5 ≤ k` and odd `k` at degree `3 * k`. -/
theorem gammaComm_modTwoCoeff_three_mul (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k := reductionBound_le_three_mul_of_odd hk hk_odd
    let hlc : 3 * k < commutatorBound k := lt_commutatorBound_of_le_three_mul le_rfl
    let hodd : (3 * k) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k) hld hlc hodd
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        ((k.choose 2 : R) * (α k * β (k + 1) ^ 2 + β k * α (k + 1) ^ 2) +
          ((k + 2).choose 2 : R) * (α (k + 2) * β k ^ 2 + β (k + 2) * α k ^ 2)) := by
  intro hk2 hld hlc hodd
  rw [gammaComm_modTwoCoeff_eq_sub_of_odd hk _ _ hld hlc hodd,
    gammaMul_modTwoCoeff_three_mul hk hk_odd α β,
    gammaMul_modTwoCoeff_three_mul hk hk_odd β α,
    add_assoc (_ + _ + _), add_assoc (_ + _ + _),
    mk_comm_tail_diff hk α β (by omega) hodd (by omega) (by omega)]
  congr 1
  ring

/-- Sharp general commutator formula in `GammaGroup R k hk2` for `5 ≤ k` and even `k` at degree
`3 * k + 1`: over an arbitrary commutative ring `R`, the `modTwoCoeff` equals the class modulo
`2R` of `C(k + 1, 2) (α_{k+1} β_{k+1}^2 + β_{k+1} α_{k+1}^2) +
C(k + 3, 2) (α_{k+3} β_k^2 + β_{k+3} α_k^2)`. -/
theorem gammaComm_modTwoCoeff_three_mul_add_one (hk : 5 ≤ k) (hk_even : k % 2 = 0) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k + 1 :=
      reductionBound_le_three_mul_add_one_of_even hk hk_even
    let hlc : 3 * k + 1 < commutatorBound k := three_mul_add_one_lt_commutatorBound hk_even
    let hodd : (3 * k + 1) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k + 1) hld hlc hodd
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (((k + 1).choose 2 : R) * (α (k + 1) * β (k + 1) ^ 2 + β (k + 1) * α (k + 1) ^ 2) +
          ((k + 3).choose 2 : R) * (α (k + 3) * β k ^ 2 + β (k + 3) * α k ^ 2)) := by
  intro hk2 hld hlc hodd
  rw [gammaComm_modTwoCoeff_eq_sub_of_odd hk _ _ hld hlc hodd,
    gammaMul_modTwoCoeff_three_mul_add_one hk hk_even α β,
    gammaMul_modTwoCoeff_three_mul_add_one hk hk_even β α,
    add_assoc (_ + _ + _), add_assoc (_ + _ + _),
    mk_comm_tail_diff hk α β (by omega) hodd (by omega) (by omega)]
  congr 1
  ring

/-- Specialization of commutator degree `3 * k + 1` whenever `a * b^2 + b * a^2 ∈ 2R` for all
`a, b : R`: the `C(k + 1, 2)` term vanishes modulo `2R`. -/
theorem gammaComm_modTwoCoeff_three_mul_add_one_of_symm_sq_mem (hk : 5 ≤ k) (hk_even : k % 2 = 0)
    (hsymm : ∀ a b : R, a * b ^ 2 + b * a ^ 2 ∈ Ideal.span {(2 : R)}) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.modTwoCoeff hk2 (3 * k + 1)
        (reductionBound_le_three_mul_add_one_of_even hk hk_even)
        (three_mul_add_one_lt_commutatorBound hk_even) (by omega)
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (((k + 3).choose 2 : R) * (α (k + 3) * β k ^ 2 + β (k + 3) * α k ^ 2)) := by
  intro hk2
  rw [gammaComm_modTwoCoeff_three_mul_add_one hk hk_even α β, map_add, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (hsymm (α (k + 1)) (β (k + 1))), mul_zero, zero_add]

/-- Specialization of commutator degree `3 * k + 1` over `R = ℤ`: since `a * b^2 + b * a^2` is
even for all `a, b : ℤ`, the `C(k + 1, 2)` term vanishes modulo `2ℤ`. -/
theorem gammaComm_modTwoCoeff_three_mul_add_one_int (hk : 5 ≤ k) (hk_even : k % 2 = 0)
    (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.modTwoCoeff hk2 (3 * k + 1)
        (reductionBound_le_three_mul_add_one_of_even hk hk_even)
        (three_mul_add_one_lt_commutatorBound hk_even) (by omega)
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})
        (((k + 3).choose 2 : ℤ) * (α (k + 3) * β k ^ 2 + β (k + 3) * α k ^ 2)) := by
  refine gammaComm_modTwoCoeff_three_mul_add_one_of_symm_sq_mem hk hk_even (fun a b ↦ ?_) α β
  rw [Ideal.mem_span_singleton]
  have hmod : (a * b ^ 2 + b * a ^ 2) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
      simp [Int.add_emod, Int.mul_emod, pow_two, ha, hb]
  exact Int.dvd_of_emod_eq_zero hmod

/-- Specialization of commutator degree `3 * k + 1` when `k % 4 = 0`: `C(k + 1, 2)` is even, so
the `C(k + 1, 2)` term vanishes modulo `2R` over any commutative ring `R`. -/
theorem gammaComm_modTwoCoeff_three_mul_add_one_mod_four_eq_zero (hk : 5 ≤ k) (hk_mod : k % 4 = 0)
    (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hk_even : k % 2 = 0 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k + 1)
        (reductionBound_le_three_mul_add_one_of_even hk hk_even)
        (three_mul_add_one_lt_commutatorBound hk_even) (by omega)
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (((k + 3).choose 2 : R) * (α (k + 3) * β k ^ 2 + β (k + 3) * α k ^ 2)) := by
  intro hk2 hk_even
  rw [gammaComm_modTwoCoeff_three_mul_add_one hk hk_even α β, map_add, map_mul]
  have hc1 : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (((k + 1).choose 2 : ℕ) : R) = 0 :=
    mk_choose_two_mod_four_zero_add_one hk_mod
  rw [hc1, zero_mul, zero_add]

/-- Commutator formula in `GammaGroup R k hk2` for `5 ≤ k` and `k % 4 = 0` at degree
`3 * k + 3`. -/
theorem gammaComm_modTwoCoeff_three_mul_add_three (hk : 5 ≤ k) (hk_mod : k % 4 = 0)
    (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k + 3 :=
      reductionBound_le_three_mul_add_three_of_mod_four hk hk_mod
    let hlc : 3 * k + 3 < commutatorBound k := three_mul_add_three_lt_commutatorBound hk_mod
    let hodd : (3 * k + 3) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k + 3) hld hlc hodd
        ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (k + 3) * β (k + 1) ^ 2 + β (k + 3) * α (k + 1) ^ 2) := by
  intro hk2 hld hlc hodd
  rw [gammaComm_modTwoCoeff_eq_sub_of_odd hk _ _ hld hlc hodd,
    gammaMul_modTwoCoeff_three_mul_add_three hk hk_mod α β,
    gammaMul_modTwoCoeff_three_mul_add_three hk hk_mod β α]
  exact mk_comm_tail_diff hk α β (by omega) hodd (by omega) (by omega) _ _

/-- Canonical commutator representative formula in `GammaGroup R k hk2` for `5 ≤ k`: combines
all exact and odd modulo-`2R` degrees with `0` in even degrees `l ≥ reductionBound k`. -/
noncomputable def gammaCommCoeff (k : ℕ) (α β : ℕ → R) (l : ℕ) : R :=
  if l < 2 * k then 0
  else if l < reductionBound k then
    ∑ i ∈ Finset.Icc k (l - k + 1), ((2 * i - l - 1 : ℤ) : R) * α i * β (l - i + 1)
  else if l % 2 = 0 then 0
  else if l ≤ 3 * k - 3 then 0
  else if l = 3 * k - 2 then (k.choose 2 : R) * (α k * β k ^ 2 + β k * α k ^ 2)
  else if l = 3 * k - 1 then
    ((k + 1).choose 2 : R) * (α (k + 1) * β k ^ 2 + β (k + 1) * α k ^ 2)
  else if l = 3 * k then
    (k.choose 2 : R) * (α k * β (k + 1) ^ 2 + β k * α (k + 1) ^ 2) +
      ((k + 2).choose 2 : R) * (α (k + 2) * β k ^ 2 + β (k + 2) * α k ^ 2)
  else if l = 3 * k + 1 then
    ((k + 1).choose 2 : R) * (α (k + 1) * β (k + 1) ^ 2 + β (k + 1) * α (k + 1) ^ 2) +
      ((k + 3).choose 2 : R) * (α (k + 3) * β k ^ 2 + β (k + 3) * α k ^ 2)
  else if l = 3 * k + 3 then α (k + 3) * β (k + 1) ^ 2 + β (k + 3) * α (k + 1) ^ 2
  else 0

/-- For every even degree `l ≥ reductionBound k` (including `3 * k - 2` and `3 * k` for even `k`,
`3 * k - 1` for odd `k`, and `3 * k + 2` when `k % 4 = 0`), the canonical commutator coefficient
`gammaCommCoeff k α β l` vanishes. -/
theorem gammaCommCoeff_of_even_ge_reductionBound (α β : ℕ → R) {l : ℕ}
    (hld : reductionBound k ≤ l) (heven : l % 2 = 0) :
    gammaCommCoeff k α β l = 0 := by
  have h1 : ¬l < 2 * k := by have := (reductionBound_bounds k).1; omega
  have h2 : ¬l < reductionBound k := not_lt.mpr hld
  rw [gammaCommCoeff, ite_eq_right h1, ite_eq_right h2, ite_eq_left heven]

/-- Canonical commutator identity
`⁅ofCoeffs α, ofCoeffs β⁆ = ofCoeffs (gammaCommCoeff k α β)` in `GammaGroup R k hk2` for
`5 ≤ k`. -/
theorem gammaComm_ofCoeffs_eq (hk : 5 ≤ k) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    ⁅GammaGroup.ofCoeffs R k hk2 α, GammaGroup.ofCoeffs R k hk2 β⁆ =
      GammaGroup.ofCoeffs R k hk2 (gammaCommCoeff k α β) := by
  intro hk2
  rw [GammaGroup.ext_coords hk2]
  refine ⟨fun l hkl hl_d ↦ ?_, fun l hld hlc hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk2 _ hkl hl_d]
    by_cases hl2k : l < 2 * k
    · rw [gammaComm_exactCoeff_of_le_two_mul_sub_one hk α β hkl (by omega), gammaCommCoeff,
        ite_eq_left hl2k]
    · rw [gammaComm_exactCoeff_of_lt_reductionBound hk α β (not_lt.mp hl2k) hl_d, gammaCommCoeff,
        ite_eq_right hl2k, ite_eq_left hl_d]
  · rw [GammaGroup.modTwoCoeff_ofCoeffs hk2 _ hld hlc hodd]
    have h1 : ¬l < 2 * k := by have := (reductionBound_bounds k).1; omega
    have h2 : ¬l < reductionBound k := not_lt.mpr hld
    have h3 : ¬l % 2 = 0 := by omega
    by_cases hl3 : l ≤ 3 * k - 3
    · rw [gammaComm_modTwoCoeff_of_le_three_mul_sub_three hk α β hld hl3 hodd, gammaCommCoeff,
        ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hl3, map_zero]
    · have h4 : ¬l ≤ 3 * k - 3 := hl3
      have hcb := commutatorBound_def k
      rcases eq_or_ne l (3 * k - 2) with rfl | h3m2
      · have hk_odd : k % 2 = 1 := by omega
        rw [gammaComm_modTwoCoeff_three_mul_sub_two hk hk_odd α β, gammaCommCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left rfl]
      rcases eq_or_ne l (3 * k - 1) with rfl | h3m1
      · have hk_even : k % 2 = 0 := by omega
        rw [gammaComm_modTwoCoeff_three_mul_sub_one hk hk_even α β, gammaCommCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h3m2,
          ite_eq_left rfl]
      rcases eq_or_ne l (3 * k) with rfl | h3m
      · have hk_odd : k % 2 = 1 := by omega
        rw [gammaComm_modTwoCoeff_three_mul hk hk_odd α β, gammaCommCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h3m2,
          ite_eq_right h3m1, ite_eq_left rfl]
      rcases eq_or_ne l (3 * k + 1) with rfl | h3p1
      · have hk_even : k % 2 = 0 := by omega
        rw [gammaComm_modTwoCoeff_three_mul_add_one hk hk_even α β, gammaCommCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h3m2,
          ite_eq_right h3m1, ite_eq_right h3m, ite_eq_left rfl]
      · have hk_mod : k % 4 = 0 ∧ l = 3 * k + 3 := by split_ifs at hcb <;> omega
        rcases hk_mod with ⟨hk4, rfl⟩
        rw [gammaComm_modTwoCoeff_three_mul_add_three hk hk4 α β, gammaCommCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h3m2,
          ite_eq_right h3m1, ite_eq_right h3m, ite_eq_right h3p1, ite_eq_left rfl]

/-- Counterexample refuting the omission of `C(k + 1, 2) (α_{k+1} β_{k+1}^2 + β_{k+1} α_{k+1}^2)`
at degree `l = 3 * k + 1` (`k % 2 = 0`) over general torsion-free domains: for the torsion-free
integral domain `R = Polynomial ℤ` and `k = 6`, let `x = ofCoeffs _ 6 _ (fun i ↦ if i = 7 then 1
else 0)` and `y = ofCoeffs _ 6 _ (fun i ↦ if i = 7 then Polynomial.X else 0)`. Then `modTwoCoeff`
of `⁅x, y⁆` in degree `19 = 3 * 6 + 1` equals `mk (X^2 + X) ≠ 0`, whereas the truncated formula
`mk (C(9, 2) * (α 9 * β 6^2 + β 9 * α 6^2))` evaluates to `0`. -/
theorem gammaComm_three_mul_add_one_polynomial_int_counterexample :
    let hk2 : 2 ≤ 6 := by decide
    let α : ℕ → Polynomial ℤ := fun i ↦ if i = 7 then 1 else 0
    let β : ℕ → Polynomial ℤ := fun i ↦ if i = 7 then Polynomial.X else 0
    let x := GammaGroup.ofCoeffs (Polynomial ℤ) 6 hk2 α
    let y := GammaGroup.ofCoeffs (Polynomial ℤ) 6 hk2 β
    IsDomain (Polynomial ℤ) ∧ CharZero (Polynomial ℤ) ∧
      GammaGroup.modTwoCoeff hk2 19 (by decide) (by decide) (by decide) ⁅x, y⁆ =
        Ideal.Quotient.mk (Ideal.span {(2 : Polynomial ℤ)}) (Polynomial.X ^ 2 + Polynomial.X) ∧
      Ideal.Quotient.mk (Ideal.span {(2 : Polynomial ℤ)})
        (((6 + 3).choose 2 : Polynomial ℤ) * (α 9 * β 6 ^ 2 + β 9 * α 6 ^ 2)) = 0 ∧
      GammaGroup.modTwoCoeff hk2 19 (by decide) (by decide) (by decide) ⁅x, y⁆ ≠ 0 := by
  intro hk2 α β x y
  have hk6 : 5 ≤ 6 := by decide
  have hk_even : 6 % 2 = 0 := by decide
  have hdom : IsDomain (Polynomial ℤ) := inferInstance
  have hchar : CharZero (Polynomial ℤ) := inferInstance
  have h19 : GammaGroup.modTwoCoeff hk2 19 (by decide) (by decide) (by decide) ⁅x, y⁆ =
      Ideal.Quotient.mk (Ideal.span {(2 : Polynomial ℤ)}) (Polynomial.X ^ 2 + Polynomial.X) := by
    rw [gammaComm_modTwoCoeff_three_mul_add_one hk6 hk_even α β]
    have h9 : α 9 = 0 := by simp [α]
    have h6 : β 6 = 0 := by simp [β]
    have h9b : β 9 = 0 := by simp [β]
    have h6a : α 6 = 0 := by simp [α]
    have h7a : α 7 = 1 := by simp [α]
    have h7b : β 7 = Polynomial.X := by simp [β]
    have hc7 : (6 + 1).choose 2 = 2 * 10 + 1 := by decide
    rw [h9, h6, h9b, h6a, h7a, h7b, hc7]
    simp only [mul_zero, add_zero, one_mul, mul_one, pow_two, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    rw [add_mul, map_add, one_mul,
      show (2 * 10 : Polynomial ℤ) * (Polynomial.X * Polynomial.X + Polynomial.X) =
        2 * ((10 : Polynomial ℤ) * (Polynomial.X * Polynomial.X + Polynomial.X)) by ring,
      mk_two_mul_self_eq_zero, zero_add, add_comm]
  have htrunc : Ideal.Quotient.mk (Ideal.span {(2 : Polynomial ℤ)})
      (((6 + 3).choose 2 : Polynomial ℤ) * (α 9 * β 6 ^ 2 + β 9 * α 6 ^ 2)) = 0 := by
    have h9 : α 9 = 0 := by simp [α]
    have h6 : β 6 = 0 := by simp [β]
    have h9b : β 9 = 0 := by simp [β]
    have h6a : α 6 = 0 := by simp [α]
    rw [h9, h6, h9b, h6a]
    simp
  have hne : GammaGroup.modTwoCoeff hk2 19 (by decide) (by decide) (by decide) ⁅x, y⁆ ≠ 0 := by
    rw [h19]
    intro hzero
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hq
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by decide), zero_add,
      Polynomial.coeff_X_one, show (2 : Polynomial ℤ) = Polynomial.C 2 by rfl,
      Polynomial.coeff_C_mul] at hc
    omega
  exact ⟨hdom, hchar, h19, htrunc, hne⟩

end CommutatorFormulas

end Papers.arxiv_2407_14019
