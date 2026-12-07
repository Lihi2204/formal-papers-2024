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

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2407_14019.JenningsQuotients

import Mathlib.Tactic.Ring

/-!
# Multinomial Expansion and Product Coefficients in `\mathcal{J}_k^{c_k}(R)`

This module formalizes the first half of the Appendix (Section 4) of `arXiv:2407.14019`, giving
the multinomial expansion of the group product in the truncated Jennings quotient
`JenningsQuot R k (commutatorBound k)` (`\mathcal{J}_k^{c_k}(R)`), classifying the active
multi-indices `S_{l,k}` into pure linear and Types A, B, and C for `5 ≤ k`, and deriving explicit
closed-form formulas for every coefficient of `q₁ * q₂` in degrees `k ≤ d < commutatorBound k`.
Although the appendix states a standing assumption that `R` is a torsion-free domain, all
polynomial and quotient identities in this half of Section 4 hold over an arbitrary commutative
ring `[CommRing R]`, and are proved in that generality under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_14019.multiIndexSum`, `Papers.arxiv_2407_14019.multiIndexDot`,
  `Papers.arxiv_2407_14019.quotTermCount`, `Papers.arxiv_2407_14019.weightVec`, and
  `Papers.arxiv_2407_14019.activeMultiIndices`: multi-index coordinate sum `|v|`, dot product
  `v ⋅ w`, term count `m_k = c_k - k + 1`, weight tuple `w^k`, and active index set `S_{n,k}`.
* `Papers.arxiv_2407_14019.sum_pow_eq_sum_multinomial`: the commutative multinomial expansion of
  `(∑ i : Fin m, α i) ^ n` over `Finset.piAntidiag Finset.univ n`.
* `Papers.arxiv_2407_14019.X_pow_commutatorBound_dvd_mul_sub_multinomial` and
  `Papers.arxiv_2407_14019.coeff_mul_eq_sum_activeMultiIndices`: the multinomial expansion of
  composition `f ∘ g` modulo `X ^ (commutatorBound k)` and in `\mathcal{J}_k^{c_k}(R)`.
* `Papers.arxiv_2407_14019.nonLinearSupport`,
  `Papers.arxiv_2407_14019.card_nonLinearSupport_le_two`,
  `Papers.arxiv_2407_14019.apply_eq_one_of_nonLinearSupport_eq_pair`,
  `Papers.arxiv_2407_14019.apply_le_two_of_nonLinearSupport_eq_singleton`, and
  `Papers.arxiv_2407_14019.activeMultiIndices_zero_ne_zero`: support bounds on `S_{l,k}`.
* `Papers.arxiv_2407_14019.IsPureLinear`, `Papers.arxiv_2407_14019.IsTypeA`,
  `Papers.arxiv_2407_14019.IsTypeB`, `Papers.arxiv_2407_14019.IsTypeC`,
  `Papers.arxiv_2407_14019.activeMultiIndices_classification`, and
  `Papers.arxiv_2407_14019.monomial_of_isTypeA` / `monomial_of_isTypeB` /
  `monomial_of_isTypeC` / `monomial_of_isPureLinear`: partition of `S_{l,k}` and evaluation of
  individual multinomial terms.
* `Papers.arxiv_2407_14019.coeff_mul_of_le_two_mul_sub_two`,
  `Papers.arxiv_2407_14019.coeff_mul_of_le_three_mul_sub_three`,
  `Papers.arxiv_2407_14019.coeff_mul_three_mul_sub_two`,
  `Papers.arxiv_2407_14019.coeff_mul_three_mul_sub_one`,
  `Papers.arxiv_2407_14019.coeff_mul_three_mul`,
  `Papers.arxiv_2407_14019.coeff_mul_three_mul_add_one`,
  `Papers.arxiv_2407_14019.coeff_mul_three_mul_add_two`, and
  `Papers.arxiv_2407_14019.coeff_mul_three_mul_add_three`: explicit product coefficient formulas
  in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k`.

## Source correspondence

* Section 4, Definitions 4.0.1–4.0.3 (`multiIndexSum`, `Nat.multinomial`), Theorem 4.0.4
  (`sum_pow_eq_sum_multinomial`), notation `m_k`, `w^k`, `v ⋅ w`, `S_{n,k}` (`quotTermCount`,
  `weightVec`, `multiIndexDot`, `activeMultiIndices`), and Corollary 4.0.5 (`\label{cor:for}`,
  `X_pow_commutatorBound_dvd_mul_sub_multinomial`, `coeff_mul_eq_sum_activeMultiIndices`).
* Section 4, Lemma 4.0.6 (`card_nonLinearSupport_le_two`), Lemma 4.0.7
  (`apply_eq_one_of_nonLinearSupport_eq_pair`, `apply_le_two_of_nonLinearSupport_eq_singleton`),
  Observation 4.0.8 (`activeMultiIndices_zero_ne_zero`), Definition 4.0.9 (`IsPureLinear`,
  `IsTypeA`, `IsTypeB`, `IsTypeC`, `activeMultiIndices_classification`), and Lemma 4.0.10
  (`monomial_of_isTypeA`, `monomial_of_isTypeB`, `monomial_of_isTypeC`,
  `monomial_of_isPureLinear`).
* Section 4, Theorem 4.0.11 (`coeff_mul_of_le_two_mul_sub_two`,
  `coeff_mul_of_le_three_mul_sub_three`, `coeff_mul_three_mul_sub_two`,
  `coeff_mul_three_mul_sub_one`, `coeff_mul_three_mul`, `coeff_mul_three_mul_add_one`,
  `coeff_mul_three_mul_add_two`, `coeff_mul_three_mul_add_three`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

open PowerSeries

/-! ### Multi-index notation, multinomial theorem, weights, and active multi-indices -/

/-- Coordinate sum `|v| = ∑ i, v i` of a `0`-indexed multi-index `v : Fin m → ℕ`. -/
def multiIndexSum {m : ℕ} (v : Fin m → ℕ) : ℕ := ∑ i, v i

/-- Explicit unfolding of `multiIndexSum`. -/
theorem multiIndexSum_def {m : ℕ} (v : Fin m → ℕ) : multiIndexSum v = ∑ i, v i := rfl

/-- Membership in `Finset.piAntidiag Finset.univ n` in terms of `multiIndexSum`. -/
theorem mem_piAntidiag_univ_iff {m n : ℕ} {v : Fin m → ℕ} :
    v ∈ Finset.piAntidiag Finset.univ n ↔ multiIndexSum v = n := by simp [multiIndexSum_def]

attribute [local grind =] mem_piAntidiag_univ_iff

/-- Commutative multinomial expansion of `(∑ i : Fin m, α i) ^ n` over `Finset.piAntidiag`. -/
theorem sum_pow_eq_sum_multinomial {R : Type*} [CommRing R] {m : ℕ} (α : Fin m → R) (n : ℕ) :
    (∑ i, α i) ^ n = ∑ v ∈ Finset.piAntidiag Finset.univ n,
        (Nat.multinomial Finset.univ v : R) * ∏ i, α i ^ v i :=
  Finset.sum_pow_eq_sum_piAntidiag Finset.univ α n

/-- Number of polynomial terms `m_k = commutatorBound k - k + 1` in canonical representatives of
`JenningsQuot R k (commutatorBound k)`. -/
def quotTermCount (k : ℕ) : ℕ := commutatorBound k - k + 1

/-- Explicit unfolding of `quotTermCount`. -/
theorem quotTermCount_def (k : ℕ) : quotTermCount k = commutatorBound k - k + 1 := rfl

/-- `quotTermCount k` is strictly positive for every `k : ℕ`. -/
theorem quotTermCount_pos (k : ℕ) : 0 < quotTermCount k := by rw [quotTermCount_def]; omega

/-- For `j : Fin (commutatorBound k - k)`, `j.1 + 1 < quotTermCount k`. -/
theorem add_one_lt_quotTermCount {k : ℕ} (j : Fin (commutatorBound k - k)) :
    j.1 + 1 < quotTermCount k := by rw [quotTermCount_def]; omega

/-- Every `d ≤ 3 * k` satisfies `d < commutatorBound k`. -/
theorem lt_commutatorBound_of_le_three_mul {k d : ℕ} (hd : d ≤ 3 * k) :
    d < commutatorBound k := by have := (commutatorBound_bounds k).1; omega

/-- When `k % 2 = 0`, `3 * k + 1 < commutatorBound k`. -/
theorem three_mul_add_one_lt_commutatorBound {k : ℕ} (hk : k % 2 = 0) :
    3 * k + 1 < commutatorBound k := by rw [commutatorBound_def]; split_ifs <;> omega

/-- When `k % 4 = 0`, `3 * k + 2 < commutatorBound k`. -/
theorem three_mul_add_two_lt_commutatorBound {k : ℕ} (hk : k % 4 = 0) :
    3 * k + 2 < commutatorBound k := by rw [commutatorBound_def]; split_ifs <;> omega

/-- When `k % 4 = 0`, `3 * k + 3 < commutatorBound k`. -/
theorem three_mul_add_three_lt_commutatorBound {k : ℕ} (hk : k % 4 = 0) :
    3 * k + 3 < commutatorBound k := by rw [commutatorBound_def]; split_ifs <;> omega

private theorem commutatorBound_le_four_mul_sub_four {k : ℕ} (hk : 5 ≤ k) :
    commutatorBound k ≤ 4 * k - 4 := by rw [commutatorBound_def]; split_ifs <;> omega

/-- Degree weight vector `w^k : Fin (quotTermCount k) → ℕ`, with `(w^k)_0 = 1` and
`(w^k)_i = k + (i.1 - 1)` for `1 ≤ i.1 < quotTermCount k`. -/
def weightVec (k : ℕ) : Fin (quotTermCount k) → ℕ :=
  fun i ↦ if i.1 = 0 then 1 else k + (i.1 - 1)

/-- Explicit unfolding of `weightVec`. -/
theorem weightVec_def (k : ℕ) (i : Fin (quotTermCount k)) :
    weightVec k i = if i.1 = 0 then 1 else k + (i.1 - 1) := rfl

@[simp, grind =]
theorem weightVec_zero (k : ℕ) : weightVec k ⟨0, quotTermCount_pos k⟩ = 1 := rfl

@[simp, grind =]
theorem weightVec_succ (k : ℕ) (j : Fin (commutatorBound k - k)) :
    weightVec k ⟨j.1 + 1, add_one_lt_quotTermCount j⟩ = k + j.1 := by simp [weightVec_def]

/-- Coordinate index `⟨i - k + 1, _⟩ : Fin (quotTermCount k)` associated to `k ≤ i < c_k`. -/
def coeffIdx {k : ℕ} (i : ℕ) (hik : k ≤ i) (hic : i < commutatorBound k) :
    Fin (quotTermCount k) := ⟨i - k + 1, by rw [quotTermCount_def]; omega⟩

/-- Explicit unfolding of `coeffIdx`. -/
theorem coeffIdx_def {k : ℕ} (i : ℕ) (hik : k ≤ i) (hic : i < commutatorBound k) :
    coeffIdx i hik hic = ⟨i - k + 1, by rw [quotTermCount_def]; omega⟩ := rfl

@[simp, grind =]
theorem val_coeffIdx {k : ℕ} (i : ℕ) (hik : k ≤ i) (hic : i < commutatorBound k) :
    (coeffIdx i hik hic).1 = i - k + 1 := rfl

@[simp, grind =]
theorem weightVec_coeffIdx {k : ℕ} (i : ℕ) (hik : k ≤ i) (hic : i < commutatorBound k) :
    weightVec k (coeffIdx i hik hic) = i := by simp [weightVec_def, hik]

/-- Dot product `v ⋅ w = ∑ i, v i * w i` of two multi-indices `v, w : Fin m → ℕ`. -/
def multiIndexDot {m : ℕ} (v w : Fin m → ℕ) : ℕ := ∑ i, v i * w i

/-- Explicit unfolding of `multiIndexDot`. -/
theorem multiIndexDot_def {m : ℕ} (v w : Fin m → ℕ) : multiIndexDot v w = ∑ i, v i * w i := rfl

/-- The finite set `S_{n,k}` of active multi-indices `v` with `multiIndexSum v = n` and
`multiIndexDot v (weightVec k) < commutatorBound k`. -/
def activeMultiIndices (n k : ℕ) : Finset (Fin (quotTermCount k) → ℕ) :=
  (Finset.piAntidiag Finset.univ n).filter
    (fun v ↦ multiIndexDot v (weightVec k) < commutatorBound k)

/-- Explicit unfolding of `activeMultiIndices`. -/
theorem activeMultiIndices_def (n k : ℕ) :
    activeMultiIndices n k = (Finset.piAntidiag Finset.univ n).filter
      (fun v ↦ multiIndexDot v (weightVec k) < commutatorBound k) := rfl

@[simp, grind =]
theorem mem_activeMultiIndices_iff {n k : ℕ} {v : Fin (quotTermCount k) → ℕ} :
    v ∈ activeMultiIndices n k ↔
      multiIndexSum v = n ∧ multiIndexDot v (weightVec k) < commutatorBound k := by
  rw [activeMultiIndices_def, Finset.mem_filter, mem_piAntidiag_univ_iff]

/-! ### Multinomial expansion of the product in `\mathcal{J}_k^{c_k}(R)` -/

/-- Totalized coefficient lookup on `JenningsQuot R k (commutatorBound k)` (`2 ≤ k`), returning
`JenningsQuot.coeff i hi q hk (le_commutatorBound k)` for `i < commutatorBound k` and `0`
otherwise. -/
noncomputable def quotCoeff {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (q : JenningsQuot R k (commutatorBound k)) (i : ℕ) : R :=
  if hi : i < commutatorBound k then JenningsQuot.coeff i hi q hk (le_commutatorBound k) else 0

/-- Explicit unfolding of `quotCoeff`. -/
theorem quotCoeff_def {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (q : JenningsQuot R k (commutatorBound k)) (i : ℕ) :
    quotCoeff hk q i = if hi : i < commutatorBound k then
      JenningsQuot.coeff i hi q hk (le_commutatorBound k) else 0 := rfl

@[simp, grind =]
theorem quotCoeff_of_lt {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (q : JenningsQuot R k (commutatorBound k)) {i : ℕ} (hi : i < commutatorBound k) :
    quotCoeff hk q i = JenningsQuot.coeff i hi q hk (le_commutatorBound k) := by
  rw [quotCoeff_def, dite_eq_left hi]

@[simp, grind =]
theorem quotCoeff_of_ge {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (q : JenningsQuot R k (commutatorBound k)) {i : ℕ} (hi : commutatorBound k ≤ i) :
    quotCoeff hk q i = 0 := by rw [quotCoeff_def]; split_ifs <;> [omega; rfl]

/-- Coefficient extraction on the image of `f : Jk R k` under `jenningsQuotMk`. -/
theorem quotCoeff_mk_of_lt {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (f : Jk R k) {i : ℕ} (hi : i < commutatorBound k) :
    quotCoeff hk (jenningsQuotMk R k (commutatorBound k) f) i = PowerSeries.coeff i f.1.val := by
  rw [quotCoeff_of_lt hk _ hi, JenningsQuot.coeff_mk]

/-- Coefficient extraction on `JenningsQuot.ofCoeffs`. -/
theorem quotCoeff_ofCoeffs {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (α : ℕ → R) {i : ℕ} (hik : k ≤ i) (hi : i < commutatorBound k) :
    quotCoeff hk (JenningsQuot.ofCoeffs k (commutatorBound k) hk α) i = α i := by
  rw [quotCoeff_of_lt hk _ hi, JenningsQuot.coeff_ofCoeffs hk (le_commutatorBound k) α hik hi]

/-- Reconstructing `q : JenningsQuot R k (commutatorBound k)` from `quotCoeff hk q`. -/
@[simp]
theorem ofCoeffs_quotCoeff {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (q : JenningsQuot R k (commutatorBound k)) :
    JenningsQuot.ofCoeffs k (commutatorBound k) hk (quotCoeff hk q) = q :=
  JenningsQuot.ext_coeff hk (le_commutatorBound k) fun i hik hic ↦ by
    rw [JenningsQuot.coeff_ofCoeffs hk (le_commutatorBound k) _ hik hic, quotCoeff_of_lt hk q hic]

private noncomputable def polyTrunc {R : Type*} [CommRing R] (k : ℕ) (α : ℕ → R) : R⟦X⟧ :=
  X + ∑ i ∈ Finset.Ico k (commutatorBound k), C (α i) * X ^ i

private noncomputable def quotMulPoly {R : Type*} [CommRing R] (k : ℕ) (α β : ℕ → R) : R⟦X⟧ :=
  X + ∑ i ∈ Finset.Ico k (commutatorBound k), C (β i) * X ^ i +
    ∑ l ∈ Finset.Ico k (commutatorBound k), C (α l) *
      ∑ v ∈ activeMultiIndices l k,
        C (Nat.multinomial Finset.univ v : R) *
          C (∏ j : Fin (commutatorBound k - k),
            β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
          X ^ multiIndexDot v (weightVec k)

private theorem polyTrunc_pow_mod {R : Type*} [CommRing R] (k : ℕ) (β : ℕ → R) (l : ℕ) :
    X ^ commutatorBound k ∣ polyTrunc k β ^ l -
      ∑ v ∈ activeMultiIndices l k,
        C (Nat.multinomial Finset.univ v : R) *
          C (∏ j : Fin (commutatorBound k - k),
            β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
          X ^ multiIndexDot v (weightVec k) := by
  have hc : k ≤ commutatorBound k := le_commutatorBound k
  let z₀ : Fin (quotTermCount k) := ⟨0, quotTermCount_pos k⟩
  let G : Fin (quotTermCount k) → R⟦X⟧ :=
    Fin.cases X (fun j ↦ C (β (k + j.1)) * X ^ (k + j.1))
  have hsumG : ∑ r : Fin (quotTermCount k), G r = polyTrunc k β := by
    change ∑ r : Fin ((commutatorBound k - k) + 1), G r = polyTrunc k β
    rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, polyTrunc]; congr 1
    refine Finset.sum_bij (fun (j : Fin (commutatorBound k - k)) _ ↦ k + j.1)
      (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun i hi ↦ ⟨⟨i - k, by have := Finset.mem_Ico.mp hi; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Ico.mp hi; dsimp; omega⟩) (fun _ _ ↦ rfl)
  have hprodG (v : Fin (quotTermCount k) → ℕ) :
      (∏ r : Fin (quotTermCount k), G r ^ v r) =
        C (∏ j : Fin (commutatorBound k - k),
          β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
        X ^ multiIndexDot v (weightVec k) := by
    change (∏ r : Fin ((commutatorBound k - k) + 1), G r ^ v r) = _
    rw [Fin.prod_univ_succ]; dsimp only [G, Fin.cases_zero, Fin.cases_succ]
    have hdot : multiIndexDot v (weightVec k) =
        v z₀ + ∑ j : Fin (commutatorBound k - k),
          v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩ * (k + j.1) := by
      rw [multiIndexDot_def]; change ∑ r : Fin ((commutatorBound k - k) + 1), _ = _
      rw [Fin.sum_univ_succ]
      change v z₀ * weightVec k z₀ + ∑ j : Fin (commutatorBound k - k),
        v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩ *
          weightVec k ⟨j.1 + 1, add_one_lt_quotTermCount j⟩ = _
      rw [weightVec_zero, mul_one]; simp only [weightVec_succ]
    have hsplit_prod :
        ∏ j : Fin (commutatorBound k - k),
            (C (β (k + j.1)) * X ^ (k + j.1)) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩ =
          (∏ j : Fin (commutatorBound k - k),
              C (β (k + j.1)) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
            ∏ j : Fin (commutatorBound k - k),
              (X : R⟦X⟧) ^ (v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩ * (k + j.1)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_pow, ← pow_mul, mul_comm (k + j.1)]
    change X ^ v z₀ * ∏ j : Fin (commutatorBound k - k),
        (C (β (k + j.1)) * X ^ (k + j.1)) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩ = _
    rw [hsplit_prod, hdot, pow_add, Finset.prod_pow_eq_pow_sum, map_prod]; simp only [map_pow]; ring
  rw [← hsumG, sum_pow_eq_sum_multinomial]
  have hcast_eq :
      ∑ v ∈ Finset.piAntidiag Finset.univ l,
          (Nat.multinomial Finset.univ v : R⟦X⟧) * ∏ i : Fin (quotTermCount k), G i ^ v i =
        ∑ v ∈ Finset.piAntidiag Finset.univ l,
          C (Nat.multinomial Finset.univ v : R) *
            C (∏ j : Fin (commutatorBound k - k),
              β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
            X ^ multiIndexDot v (weightVec k) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [hprodG v, map_natCast, mul_assoc]
  rw [hcast_eq, activeMultiIndices_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.piAntidiag Finset.univ l)
      (fun v ↦ multiIndexDot v (weightVec k) < commutatorBound k), add_sub_cancel_left]
  exact Finset.dvd_sum fun v hv ↦
    (pow_dvd_pow X (not_lt.mp (Finset.mem_filter.mp hv).2)).mul_left _

private theorem X_pow_commutatorBound_dvd_mkOfCoeffs_mul {R : Type*} [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) (α β : ℕ → R) :
    X ^ commutatorBound k ∣
      (JenningsQuot.mkOfCoeffs k (commutatorBound k) hk α *
        JenningsQuot.mkOfCoeffs k (commutatorBound k) hk β).1.val - quotMulPoly k α β := by
  let g₀ := JenningsQuot.mkOfCoeffs k (commutatorBound k) hk β
  have hg_hs : HasSubst g₀.1.val := g₀.1.hasSubst
  have hg_eq : g₀.1.val = polyTrunc k β := rfl
  have hsubst_eq :
      (JenningsQuot.mkOfCoeffs k (commutatorBound k) hk α * g₀).1.val =
        polyTrunc k β + ∑ l ∈ Finset.Ico k (commutatorBound k), C (α l) * polyTrunc k β ^ l := by
    change (X + ∑ l ∈ Finset.Ico k (commutatorBound k), C (α l) * X ^ l).subst g₀.1.val = _
    rw [subst_add hg_hs, subst_X hg_hs, hg_eq]; congr 1
    have hsum_subst (S : Finset ℕ) :
        (∑ l ∈ S, C (α l) * X ^ l).subst g₀.1.val = ∑ l ∈ S, C (α l) * polyTrunc k β ^ l := by
      classical
      induction S using Finset.induction_on with
      | empty => simp [subst_zero]
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, subst_add hg_hs, ih,
          subst_mul hg_hs, subst_pow hg_hs, subst_X hg_hs, subst_C, hg_eq]; rfl
    exact hsum_subst _
  rw [hsubst_eq]
  change X ^ commutatorBound k ∣
    (polyTrunc k β + ∑ l ∈ Finset.Ico k (commutatorBound k), C (α l) * polyTrunc k β ^ l) -
      (polyTrunc k β + ∑ l ∈ Finset.Ico k (commutatorBound k), C (α l) * _)
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun l _ ↦ ?_
  rw [← mul_sub]; exact (polyTrunc_pow_mod k β l).mul_left (C (α l))

/-- Multinomial congruence for composition in `Jk R k` (`2 ≤ k`): modulo `X ^ (commutatorBound k)`,
`(f * g).1.val` is congruent to `X + ∑_{i = k}^{c_k - 1} β_i X^i +
∑_{l = k}^{c_k - 1} α_l ∑_{v ∈ S_{l,k}} \binom{l}{v} (∏_{j = 0}^{c_k - k - 1} β_{k+j}^{v_{j+1}})
X^{v ⋅ w^k}`. -/
theorem X_pow_commutatorBound_dvd_mul_sub_multinomial {R : Type*} [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) (f g : Jk R k) :
    let α := fun i ↦ coeff i f.1.val
    let β := fun i ↦ coeff i g.1.val
    X ^ commutatorBound k ∣ (f * g).1.val -
      (X + ∑ i ∈ Finset.Ico k (commutatorBound k), C (β i) * X ^ i +
        ∑ l ∈ Finset.Ico k (commutatorBound k), C (α l) *
          ∑ v ∈ activeMultiIndices l k,
            C (Nat.multinomial Finset.univ v : R) *
              C (∏ j : Fin (commutatorBound k - k),
                β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
              X ^ multiIndexDot v (weightVec k)) := by
  intro α β
  have hkc := le_commutatorBound k
  let f₀ := JenningsQuot.mkOfCoeffs k (commutatorBound k) hk α
  let g₀ := JenningsQuot.mkOfCoeffs k (commutatorBound k) hk β
  have hf : jenningsQuotMk R k (commutatorBound k) f = jenningsQuotMk R k (commutatorBound k) f₀ :=
    (jenningsQuotMk_eq_iff_coeff_eq hk hkc).mpr fun i hik hic ↦
      (JenningsQuot.coeff_mkOfCoeffs hk α hik hic).symm
  have hg : jenningsQuotMk R k (commutatorBound k) g = jenningsQuotMk R k (commutatorBound k) g₀ :=
    (jenningsQuotMk_eq_iff_coeff_eq hk hkc).mpr fun i hik hic ↦
      (JenningsQuot.coeff_mkOfCoeffs hk β hik hic).symm
  have hfg : X ^ commutatorBound k ∣ (f * g).1.val - (f₀ * g₀).1.val := by
    rw [← jenningsQuotMk_eq_iff_X_pow_dvd hk hkc, map_mul, map_mul, hf, hg]
  exact (dvd_add hfg (X_pow_commutatorBound_dvd_mkOfCoeffs_mul hk α β)).trans
    ⟨1, by dsimp only [f₀, g₀, quotMulPoly]; ring⟩

/-- Coefficientwise multinomial product formula in `JenningsQuot R k (commutatorBound k)`
(`2 ≤ k`) for degrees `k ≤ d < commutatorBound k`. -/
theorem coeff_mul_eq_sum_activeMultiIndices {R : Type*} [CommRing R] {k d : ℕ} (hk : 2 ≤ k)
    (hkd : k ≤ d) (hd : d < commutatorBound k)
    (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let α := quotCoeff hk q₁
    let β := quotCoeff hk q₂
    JenningsQuot.coeff d hd (q₁ * q₂) hk (le_commutatorBound k) =
      β d + ∑ l ∈ Finset.Ico k (commutatorBound k), α l *
        ∑ v ∈ (activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d),
          (Nat.multinomial Finset.univ v : R) *
            ∏ j : Fin (commutatorBound k - k),
              β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩ := by
  intro α β
  have hf : jenningsQuotMk R k (commutatorBound k)
      (JenningsQuot.mkOfCoeffs k (commutatorBound k) hk α) = q₁ := ofCoeffs_quotCoeff hk q₁
  have hg : jenningsQuotMk R k (commutatorBound k)
      (JenningsQuot.mkOfCoeffs k (commutatorBound k) hk β) = q₂ := ofCoeffs_quotCoeff hk q₂
  have hdvd := X_pow_dvd_iff.mp (X_pow_commutatorBound_dvd_mkOfCoeffs_mul hk α β) d hd
  rw [map_sub, sub_eq_zero] at hdvd
  conv_lhs => rw [← hf, ← hg, ← map_mul]
  rw [JenningsQuot.coeff_mk, hdvd]; dsimp only [quotMulPoly]
  simp only [map_add, coeff_X, ite_eq_right (by omega : d ≠ 1), zero_add, map_sum, coeff_C_mul]
  have hβ_sum : (∑ i ∈ Finset.Ico k (commutatorBound k), β i * coeff d (X ^ i : R⟦X⟧)) = β d := by
    simp only [coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single d (fun j _ hjd ↦ ite_eq_right hjd.symm)
      (fun hd' ↦ absurd (Finset.mem_Ico.mpr ⟨hkd, hd⟩) hd'), ite_eq_left rfl]
  rw [hβ_sum]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; simp only [mul_assoc, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp [eq_comm]) fun _ _ ↦ rfl

/-! ### Support bounds on `S_{l,k}` and classification into Types A, B, and C -/

/-- Set of nonlinear coordinate indices `{i : Fin (quotTermCount k) | i.1 ≠ 0 ∧ v i ≠ 0}`. -/
def nonLinearSupport {k : ℕ} (v : Fin (quotTermCount k) → ℕ) : Finset (Fin (quotTermCount k)) :=
  Finset.univ.filter (fun i ↦ i.1 ≠ 0 ∧ v i ≠ 0)

/-- Explicit unfolding of `nonLinearSupport`. -/
theorem nonLinearSupport_def {k : ℕ} (v : Fin (quotTermCount k) → ℕ) :
    nonLinearSupport v = Finset.univ.filter (fun i ↦ i.1 ≠ 0 ∧ v i ≠ 0) := rfl

@[simp, grind =]
theorem mem_nonLinearSupport_iff {k : ℕ} {v : Fin (quotTermCount k) → ℕ}
    {i : Fin (quotTermCount k)} :
    i ∈ nonLinearSupport v ↔ i.1 ≠ 0 ∧ v i ≠ 0 := by simp [nonLinearSupport_def]

private theorem zero_notMem_nonLinearSupport {k : ℕ} (v : Fin (quotTermCount k) → ℕ) :
    ⟨0, quotTermCount_pos k⟩ ∉ nonLinearSupport v := by simp

private theorem sum_univ_eq_zero_add_nonLinearSupport {k : ℕ} (v g : Fin (quotTermCount k) → ℕ)
    (hg : ∀ i, v i = 0 → g i = 0) :
    ∑ i, g i = g ⟨0, quotTermCount_pos k⟩ + ∑ i ∈ nonLinearSupport v, g i := by
  let s := insert ⟨0, quotTermCount_pos k⟩ (nonLinearSupport v)
  rw [← Finset.sum_subset (Finset.subset_univ s),
    Finset.sum_insert (zero_notMem_nonLinearSupport v)]
  intro i _ hi
  simp only [s, Finset.mem_insert, mem_nonLinearSupport_iff, not_or, not_and_or, not_ne_iff] at hi
  rcases hi with ⟨hi0, hi_nl | hvi⟩; exacts [absurd (Fin.ext hi_nl) hi0, hg i hvi]

private theorem multiIndexSum_eq_zero_add_sum_nonLinearSupport {k : ℕ}
    (v : Fin (quotTermCount k) → ℕ) :
    multiIndexSum v = v ⟨0, quotTermCount_pos k⟩ + ∑ i ∈ nonLinearSupport v, v i :=
  sum_univ_eq_zero_add_nonLinearSupport v v fun _ h ↦ h

private theorem multiIndexDot_eq_zero_add_sum_nonLinearSupport {k : ℕ}
    (v : Fin (quotTermCount k) → ℕ) :
    multiIndexDot v (weightVec k) =
      v ⟨0, quotTermCount_pos k⟩ + ∑ i ∈ nonLinearSupport v, v i * weightVec k i := by
  have h := sum_univ_eq_zero_add_nonLinearSupport v (fun i ↦ v i * weightVec k i)
    fun _ hv ↦ by rw [hv, zero_mul]
  rwa [ ← multiIndexDot_def, weightVec_zero, mul_one] at h

private theorem multiIndexDot_eq_multiIndexSum_add {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (quotTermCount k) → ℕ) :
    multiIndexDot v (weightVec k) =
      multiIndexSum v + ∑ i ∈ nonLinearSupport v, v i * (weightVec k i - 1) := by
  rw [multiIndexDot_eq_zero_add_sum_nonLinearSupport,
    multiIndexSum_eq_zero_add_sum_nonLinearSupport, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hw : 1 ≤ weightVec k i := by
    rw [weightVec_def, ite_eq_right (mem_nonLinearSupport_iff.mp hi).1]; omega
  rw [show v i + v i * (weightVec k i - 1) = v i * (1 + (weightVec k i - 1)) by ring,
    show 1 + (weightVec k i - 1) = weightVec k i by omega]

/-- Support bound on `activeMultiIndices l k`: for `2 ≤ k ≤ l` and `v ∈ activeMultiIndices l k`,
at most `2` nonlinear coordinates of `v` are nonzero (`(nonLinearSupport v).card ≤ 2`). -/
theorem card_nonLinearSupport_le_two {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hv : v ∈ activeMultiIndices l k) :
    (nonLinearSupport v).card ≤ 2 := by
  obtain ⟨hsum, hdot⟩ := mem_activeMultiIndices_iff.mp hv
  by_contra! hgt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (nonLinearSupport v).card)
  have hc1 : 2 ≤ ((nonLinearSupport v).erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by omega : 0 < ((nonLinearSupport v).erase a).card)
  have hc2 : 1 ≤ (((nonLinearSupport v).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb_er]; omega
  obtain ⟨c, hc_er⟩ := Finset.card_pos.mp
    (by omega : 0 < (((nonLinearSupport v).erase a).erase b).card)
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb_er
  obtain ⟨hcb, hc_er1⟩ := Finset.mem_erase.mp hc_er
  obtain ⟨hca, hc⟩ := Finset.mem_erase.mp hc_er1
  have hab_v : a.1 ≠ b.1 := fun h ↦ hba (Fin.ext h.symm)
  have hac_v : a.1 ≠ c.1 := fun h ↦ hca (Fin.ext h.symm)
  have hbc_v : b.1 ≠ c.1 := fun h ↦ hcb (Fin.ext h.symm)
  obtain ⟨ha0, hva⟩ := mem_nonLinearSupport_iff.mp ha
  obtain ⟨hb0, hvb⟩ := mem_nonLinearSupport_iff.mp hb
  obtain ⟨hc0, hvc⟩ := mem_nonLinearSupport_iff.mp hc
  have hsub : ({a, b, c} : Finset (Fin (quotTermCount k))) ⊆ nonLinearSupport v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : 3 * k ≤ ∑ i ∈ ({a, b, c} : Finset (Fin (quotTermCount k))),
      v i * (weightVec k i - 1) := by
    rw [Finset.sum_insert (by simp [hba.symm, hca.symm]), Finset.sum_pair hcb.symm]
    have hwa : k + a.1 - 2 ≤ v a * (weightVec k a - 1) := by
      rw [weightVec_def, ite_eq_right ha0]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hva))
    have hwb : k + b.1 - 2 ≤ v b * (weightVec k b - 1) := by
      rw [weightVec_def, ite_eq_right hb0]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hvb))
    have hwc : k + c.1 - 2 ≤ v c * (weightVec k c - 1) := by
      rw [weightVec_def, ite_eq_right hc0]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hvc))
    omega
  have := h3.trans (Finset.sum_le_sum_of_subset hsub)
  have := multiIndexDot_eq_multiIndexSum_add (by omega) v
  have := commutatorBound_le_four_mul hk; omega

/-- When `5 ≤ k ≤ l`, `v ∈ activeMultiIndices l k`, and `nonLinearSupport v` consists of two
distinct indices `{i₁, i₂}`, both coordinates satisfy `v i₁ = 1` and `v i₂ = 1`. -/
theorem apply_eq_one_of_nonLinearSupport_eq_pair {k l : ℕ} (hk : 5 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hv : v ∈ activeMultiIndices l k)
    {i₁ i₂ : Fin (quotTermCount k)} (hne : i₁ ≠ i₂)
    (hsupp : nonLinearSupport v = {i₁, i₂}) :
    v i₁ = 1 ∧ v i₂ = 1 := by
  obtain ⟨hsum, hdot⟩ := mem_activeMultiIndices_iff.mp hv
  obtain ⟨hi₁0, hv₁0⟩ := mem_nonLinearSupport_iff.mp (by simp [hsupp] : i₁ ∈ nonLinearSupport v)
  obtain ⟨hi₂0, hv₂0⟩ := mem_nonLinearSupport_iff.mp (by simp [hsupp] : i₂ ∈ nonLinearSupport v)
  have hw₁ : k - 1 ≤ weightVec k i₁ - 1 := by rw [weightVec_def, ite_eq_right hi₁0]; omega
  have hw₂ : k - 1 ≤ weightVec k i₂ - 1 := by rw [weightVec_def, ite_eq_right hi₂0]; omega
  have hdot_eq := multiIndexDot_eq_multiIndexSum_add (by omega) v
  rw [hsupp, Finset.sum_pair hne, hsum] at hdot_eq
  have hc_le := commutatorBound_le_four_mul_sub_four hk
  have hm₁ := Nat.mul_le_mul_left (v i₁) hw₁
  have hm₂ := Nat.mul_le_mul_left (v i₂) hw₂
  refine ⟨by by_contra h; have := Nat.mul_le_mul_right (k - 1) (by omega : 2 ≤ v i₁)
             have := Nat.mul_le_mul_right (k - 1) (by omega : 1 ≤ v i₂); omega,
    by by_contra h; have := Nat.mul_le_mul_right (k - 1) (by omega : 1 ≤ v i₁)
       have := Nat.mul_le_mul_right (k - 1) (by omega : 2 ≤ v i₂); omega⟩

/-- When `5 ≤ k ≤ l`, `v ∈ activeMultiIndices l k`, and `nonLinearSupport v` is a singleton `{i}`,
its multiplicity satisfies `v i ≤ 2`. -/
theorem apply_le_two_of_nonLinearSupport_eq_singleton {k l : ℕ} (hk : 5 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hv : v ∈ activeMultiIndices l k)
    {i : Fin (quotTermCount k)} (hsupp : nonLinearSupport v = {i}) :
    v i ≤ 2 := by
  obtain ⟨hsum, hdot⟩ := mem_activeMultiIndices_iff.mp hv
  obtain ⟨hi0, _⟩ := mem_nonLinearSupport_iff.mp (by simp [hsupp] : i ∈ nonLinearSupport v)
  have hw : k - 1 ≤ weightVec k i - 1 := by rw [weightVec_def, ite_eq_right hi0]; omega
  have hdot_eq := multiIndexDot_eq_multiIndexSum_add (by omega) v
  rw [hsupp, Finset.sum_singleton, hsum] at hdot_eq
  have hc_le := commutatorBound_le_four_mul_sub_four hk
  by_contra! hgt
  have := (Nat.mul_le_mul_right (k - 1) hgt).trans (Nat.mul_le_mul_left (v i) hw); omega

/-- For `5 ≤ k ≤ l` and `v ∈ activeMultiIndices l k`, the linear coordinate `v_0` is nonzero. -/
theorem activeMultiIndices_zero_ne_zero {k l : ℕ} (hk : 5 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hv : v ∈ activeMultiIndices l k) :
    v ⟨0, quotTermCount_pos k⟩ ≠ 0 := by
  obtain ⟨hsum, hdot⟩ := mem_activeMultiIndices_iff.mp hv
  intro hv0
  have hsum_nl : ∑ i ∈ nonLinearSupport v, v i = l := by
    have := multiIndexSum_eq_zero_add_sum_nonLinearSupport v; omega
  have hdot_ge : l * k ≤ multiIndexDot v (weightVec k) := by
    rw [multiIndexDot_eq_zero_add_sum_nonLinearSupport, hv0, zero_add, ← hsum_nl, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
    rw [weightVec_def, ite_eq_right (mem_nonLinearSupport_iff.mp hi).1]; omega
  have := Nat.mul_le_mul_right k (by omega : 4 ≤ l)
  have := commutatorBound_le_four_mul (by omega : 2 ≤ k); omega

/-- Predicate asserting that `v` is the pure linear multi-index `(l, 0, ..., 0)`. -/
def IsPureLinear {k : ℕ} (l : ℕ) (v : Fin (quotTermCount k) → ℕ) : Prop :=
  v = fun i ↦ if i.1 = 0 then l else 0

/-- Explicit unfolding of `IsPureLinear`. -/
theorem isPureLinear_def {k : ℕ} (l : ℕ) (v : Fin (quotTermCount k) → ℕ) :
    IsPureLinear l v ↔ v = fun i ↦ if i.1 = 0 then l else 0 := Iff.rfl

/-- Predicate asserting that `v` is of Type A (`card = 1` and `v_0 = l - 1`). -/
def IsTypeA {k : ℕ} (l : ℕ) (v : Fin (quotTermCount k) → ℕ) : Prop :=
  (nonLinearSupport v).card = 1 ∧ v ⟨0, quotTermCount_pos k⟩ = l - 1

/-- Explicit unfolding of `IsTypeA`. -/
theorem isTypeA_def {k : ℕ} (l : ℕ) (v : Fin (quotTermCount k) → ℕ) :
    IsTypeA l v ↔ (nonLinearSupport v).card = 1 ∧ v ⟨0, quotTermCount_pos k⟩ = l - 1 := Iff.rfl

/-- Decidability of `IsTypeA l`. -/
instance instDecidablePredIsTypeA {k : ℕ} (l : ℕ) : DecidablePred (@IsTypeA k l) :=
  fun v ↦ decidable_of_iff' _ (isTypeA_def l v)

/-- Predicate asserting that `v` is of Type B (`card = 1` and `v_0 = l - 2`). -/
def IsTypeB {k : ℕ} (l : ℕ) (v : Fin (quotTermCount k) → ℕ) : Prop :=
  (nonLinearSupport v).card = 1 ∧ v ⟨0, quotTermCount_pos k⟩ = l - 2

/-- Explicit unfolding of `IsTypeB`. -/
theorem isTypeB_def {k : ℕ} (l : ℕ) (v : Fin (quotTermCount k) → ℕ) :
    IsTypeB l v ↔ (nonLinearSupport v).card = 1 ∧ v ⟨0, quotTermCount_pos k⟩ = l - 2 := Iff.rfl

/-- Decidability of `IsTypeB l`. -/
instance instDecidablePredIsTypeB {k : ℕ} (l : ℕ) : DecidablePred (@IsTypeB k l) :=
  fun v ↦ decidable_of_iff' _ (isTypeB_def l v)

/-- Predicate asserting that `v` is of Type C (`card = 2` and `v_0 = l - 2`). -/
def IsTypeC {k : ℕ} (l : ℕ) (v : Fin (quotTermCount k) → ℕ) : Prop :=
  (nonLinearSupport v).card = 2 ∧ v ⟨0, quotTermCount_pos k⟩ = l - 2

/-- Explicit unfolding of `IsTypeC`. -/
theorem isTypeC_def {k : ℕ} (l : ℕ) (v : Fin (quotTermCount k) → ℕ) :
    IsTypeC l v ↔ (nonLinearSupport v).card = 2 ∧ v ⟨0, quotTermCount_pos k⟩ = l - 2 := Iff.rfl

/-- Decidability of `IsTypeC l`. -/
instance instDecidablePredIsTypeC {k : ℕ} (l : ℕ) : DecidablePred (@IsTypeC k l) :=
  fun v ↦ decidable_of_iff' _ (isTypeC_def l v)

/-- On `activeMultiIndices l k` for `5 ≤ k ≤ l`, `IsTypeC l v` holds iff `card = 2`. -/
theorem isTypeC_iff_card_nonLinearSupport_eq_two {k l : ℕ} (hk : 5 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hv : v ∈ activeMultiIndices l k) :
    IsTypeC l v ↔ (nonLinearSupport v).card = 2 := by
  rw [isTypeC_def]; refine ⟨And.left, fun hcard ↦ ⟨hcard, ?_⟩⟩
  obtain ⟨i₁, i₂, hne, hsupp⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨hv₁, hv₂⟩ := apply_eq_one_of_nonLinearSupport_eq_pair hk hkl hv hne hsupp
  have hsplit := multiIndexSum_eq_zero_add_sum_nonLinearSupport v
  rw [(mem_activeMultiIndices_iff.mp hv).1, hsupp, Finset.sum_pair hne, hv₁, hv₂] at hsplit; omega

/-- Relation between total nonzero coordinate count and `(nonLinearSupport v).card` on `S_{l,k}`. -/
theorem card_support_eq_succ_nonLinearSupport {k l : ℕ} (hk : 5 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hv : v ∈ activeMultiIndices l k) :
    (Finset.univ.filter (fun i ↦ v i ≠ 0)).card = (nonLinearSupport v).card + 1 := by
  have hv0 : v ⟨0, quotTermCount_pos k⟩ ≠ 0 := activeMultiIndices_zero_ne_zero hk hkl hv
  have heq : Finset.univ.filter (fun i ↦ v i ≠ 0) =
      insert ⟨0, quotTermCount_pos k⟩ (nonLinearSupport v) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      mem_nonLinearSupport_iff]
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hi_eq : i = ⟨0, quotTermCount_pos k⟩ := Fin.ext hi0; rw [hi_eq]; simp [hv0]
    · have hi_ne : i ≠ ⟨0, quotTermCount_pos k⟩ := fun h ↦ hi0 (congrArg Fin.val h)
      simp [hi0, hi_ne]
  rw [heq, Finset.card_insert_of_notMem (zero_notMem_nonLinearSupport v)]

private theorem isPureLinear_iff_card_eq_zero {k l : ℕ} {v : Fin (quotTermCount k) → ℕ}
    (hsum : multiIndexSum v = l) : IsPureLinear l v ↔ (nonLinearSupport v).card = 0 := by
  refine ⟨fun hv ↦ ?_, fun hc0 ↦ ?_⟩
  · rw [isPureLinear_def] at hv; subst hv; rw [Finset.card_eq_zero]; ext i; simp +contextual
  · have hemp : nonLinearSupport v = ∅ := Finset.card_eq_zero.mp hc0
    have hsplit := multiIndexSum_eq_zero_add_sum_nonLinearSupport v
    rw [hemp, Finset.sum_empty, add_zero, hsum] at hsplit; rw [isPureLinear_def]; ext i
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hi_eq : i = ⟨0, quotTermCount_pos k⟩ := Fin.ext hi0
      rw [ite_eq_left hi0, hi_eq, ← hsplit]
    · rw [ite_eq_right hi0]; by_contra hvi
      have hm : i ∈ nonLinearSupport v := mem_nonLinearSupport_iff.mpr ⟨hi0, hvi⟩
      rw [hemp] at hm; exact Finset.notMem_empty i hm

private theorem nonLinearSupport_eq_empty_of_isPureLinear {k l : ℕ}
    {v : Fin (quotTermCount k) → ℕ} (hv : IsPureLinear l v) : nonLinearSupport v = ∅ := by
  rw [isPureLinear_def] at hv; subst hv; ext i; simp +contextual

/-- Exhaustive classification of `activeMultiIndices l k` for `5 ≤ k ≤ l`. -/
theorem activeMultiIndices_classification {k l : ℕ} (hk : 5 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hv : v ∈ activeMultiIndices l k) :
    IsPureLinear l v ∨ IsTypeA l v ∨ IsTypeB l v ∨ IsTypeC l v := by
  have hle := card_nonLinearSupport_le_two (by omega) hkl hv
  have hsum := (mem_activeMultiIndices_iff.mp hv).1
  have hsplit := multiIndexSum_eq_zero_add_sum_nonLinearSupport v
  rcases (by omega : (nonLinearSupport v).card = 0 ∨
      (nonLinearSupport v).card = 1 ∨ (nonLinearSupport v).card = 2) with hc0 | hc1 | hc2
  · exact Or.inl ((isPureLinear_iff_card_eq_zero hsum).mpr hc0)
  · obtain ⟨i₀, hsupp⟩ := Finset.card_eq_one.mp hc1
    have hvi₀_ne := (mem_nonLinearSupport_iff.mp (by simp [hsupp] : i₀ ∈ nonLinearSupport v)).2
    have hvi₀_le := apply_le_two_of_nonLinearSupport_eq_singleton hk hkl hv hsupp
    rw [hsupp, Finset.sum_singleton, hsum] at hsplit
    rcases (by omega : v i₀ = 1 ∨ v i₀ = 2) with hv1 | hv2
    · exact Or.inr (Or.inl ⟨hc1, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hc1, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ((isTypeC_iff_card_nonLinearSupport_eq_two hk hkl hv).mpr hc2)))

/-- Mutual exclusion among `IsPureLinear`, `IsTypeA`, `IsTypeB`, and `IsTypeC` for `2 ≤ l`. -/
theorem activeMultiIndices_pairwise_disjoint {k l : ℕ} (hl : 2 ≤ l)
    (v : Fin (quotTermCount k) → ℕ) :
    ¬(IsPureLinear l v ∧ IsTypeA l v) ∧ ¬(IsPureLinear l v ∧ IsTypeB l v) ∧
    ¬(IsPureLinear l v ∧ IsTypeC l v) ∧ ¬(IsTypeA l v ∧ IsTypeB l v) ∧
    ¬(IsTypeA l v ∧ IsTypeC l v) ∧ ¬(IsTypeB l v ∧ IsTypeC l v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hp, ha⟩; have := nonLinearSupport_eq_empty_of_isPureLinear hp; have := ha.1; simp_all
  · rintro ⟨hp, hb⟩; have := nonLinearSupport_eq_empty_of_isPureLinear hp; have := hb.1; simp_all
  · rintro ⟨hp, hc⟩; have := nonLinearSupport_eq_empty_of_isPureLinear hp; have := hc.1; simp_all
  · rintro ⟨⟨_, ha0⟩, ⟨_, hb0⟩⟩; omega
  · rintro ⟨⟨ha1, _⟩, ⟨hc1, _⟩⟩; omega
  · rintro ⟨⟨hb1, _⟩, ⟨hc1, _⟩⟩; omega

/-! ### Evaluation of individual multinomial terms by multi-index type -/

private theorem multinomial_eq_insert_nonLinearSupport {k : ℕ} (v : Fin (quotTermCount k) → ℕ) :
    Nat.multinomial Finset.univ v =
      Nat.multinomial (insert ⟨0, quotTermCount_pos k⟩ (nonLinearSupport v)) v := by
  symm
  refine Nat.multinomial_congr_of_sdiff (Finset.subset_univ _) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, mem_nonLinearSupport_iff,
    true_and, not_or, not_and_or, not_ne_iff] at ha
  rcases ha with ⟨ha0, ha_nl | hva⟩; exacts [absurd (Fin.ext ha_nl) ha0, hva]

private theorem prod_beta_eq_prod_nonLinearSupport {R : Type*} [CommRing R] {k : ℕ}
    (β : ℕ → R) (v : Fin (quotTermCount k) → ℕ) :
    (∏ j : Fin (commutatorBound k - k),
        β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) =
      ∏ r ∈ nonLinearSupport v, β (weightVec k r) ^ v r := by
  let emb : Fin (commutatorBound k - k) ↪ Fin (quotTermCount k) :=
    ⟨fun j ↦ ⟨j.1 + 1, add_one_lt_quotTermCount j⟩, fun _ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hsub : nonLinearSupport v ⊆ Finset.univ.map emb := fun r hr ↦ by
    obtain ⟨hr0, _⟩ := mem_nonLinearSupport_iff.mp hr
    have hrlt : r.1 < commutatorBound k - k + 1 := r.2.trans_eq (quotTermCount_def k)
    exact Finset.mem_map.mpr ⟨⟨r.1 - 1, by omega⟩, Finset.mem_univ _,
      Fin.ext (by change (r.1 - 1) + 1 = r.1; omega)⟩
  have hmap : (∏ j : Fin (commutatorBound k - k),
        β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) =
      ∏ r ∈ Finset.univ.map emb, β (weightVec k r) ^ v r := by
    rw [Finset.prod_map]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    change β (k + j.1) ^ v (emb j) =
      β (weightVec k ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) ^ v (emb j)
    rw [weightVec_succ]
  rw [hmap, ← Finset.prod_subset hsub]
  intro r hr hnot; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hr
  have hv0 : v (emb j) = 0 := by
    by_contra hne; exact hnot (mem_nonLinearSupport_iff.mpr ⟨by simp [emb], hne⟩)
  rw [hv0, pow_zero]

private theorem monomial_of_card_one {R : Type*} [CommRing R] {k l c₀ m i : ℕ} (hm : m ≠ 0)
    (hik : k ≤ i) (hic : i < commutatorBound k) {v : Fin (quotTermCount k) → ℕ}
    (hcard : (nonLinearSupport v).card = 1) (hv0 : v ⟨0, quotTermCount_pos k⟩ = c₀)
    (hl_eq : m + c₀ = l) (hvi : v (coeffIdx i hik hic) = m) (α β : ℕ → R) :
    C (α l) * C (Nat.multinomial Finset.univ v : R) *
        C (∏ j : Fin (commutatorBound k - k),
          β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
        X ^ multiIndexDot v (weightVec k) =
      C ((l.choose m : R) * α l * β i ^ m) * X ^ (c₀ + m * i) ∧
    multiIndexDot v (weightVec k) = c₀ + m * i := by
  set r₀ := coeffIdx i hik hic
  have hr₀ : r₀ ∈ nonLinearSupport v := mem_nonLinearSupport_iff.mpr ⟨by simp [r₀], by omega⟩
  have hsupp : nonLinearSupport v = {r₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hr₀, fun r hr ↦ by
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard; rw [hu] at hr hr₀
      exact (Finset.mem_singleton.mp hr).trans (Finset.mem_singleton.mp hr₀).symm⟩
  have hdot : multiIndexDot v (weightVec k) = c₀ + m * i := by
    rw [multiIndexDot_eq_zero_add_sum_nonLinearSupport, hv0, hsupp, Finset.sum_singleton, hvi,
      weightVec_coeffIdx]
  have hmult : Nat.multinomial Finset.univ v = l.choose m := by
    rw [multinomial_eq_insert_nonLinearSupport, hsupp]
    have hne : r₀ ≠ ⟨0, quotTermCount_pos k⟩ := fun h ↦ by
      have hv' := congrArg Fin.val h; simp [r₀] at hv'
    change Nat.multinomial {⟨0, quotTermCount_pos k⟩, r₀} v = l.choose m
    rw [Finset.pair_comm, Nat.binomial_eq_choose hne, hvi, hv0, hl_eq]
  have hprod : (∏ j : Fin (commutatorBound k - k),
      β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) = β i ^ m := by
    rw [prod_beta_eq_prod_nonLinearSupport, hsupp, Finset.prod_singleton, hvi, weightVec_coeffIdx]
  refine ⟨?_, hdot⟩; rw [hmult, hprod, hdot, ← map_mul, ← map_mul]; congr 2; ring

/-- Monomial evaluation for Type A multi-indices (`1 ≤ k ≤ l`). -/
theorem monomial_of_isTypeA {R : Type*} [CommRing R] {k l i : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hA : IsTypeA l v)
    (hik : k ≤ i) (hic : i < commutatorBound k) (hvi : v (coeffIdx i hik hic) = 1)
    (α β : ℕ → R) :
    C (α l) * C (Nat.multinomial Finset.univ v : R) *
        C (∏ j : Fin (commutatorBound k - k),
          β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
        X ^ multiIndexDot v (weightVec k) =
      C ((l : R) * α l * β i) * X ^ (l - 1 + i) ∧
    multiIndexDot v (weightVec k) = l - 1 + i ∧
    2 * k - 1 ≤ multiIndexDot v (weightVec k) := by
  obtain ⟨hm, hdot⟩ :=
    monomial_of_card_one (l := l) one_ne_zero hik hic hA.1 hA.2 (by omega) hvi α β
  rw [Nat.choose_one_right, pow_one, one_mul] at hm; rw [one_mul] at hdot
  exact ⟨hm, hdot, by omega⟩

/-- Monomial evaluation for Type B multi-indices (`2 ≤ k ≤ l`). -/
theorem monomial_of_isTypeB {R : Type*} [CommRing R] {k l i : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hB : IsTypeB l v)
    (hik : k ≤ i) (hic : i < commutatorBound k) (hvi : v (coeffIdx i hik hic) = 2)
    (α β : ℕ → R) :
    C (α l) * C (Nat.multinomial Finset.univ v : R) *
        C (∏ j : Fin (commutatorBound k - k),
          β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
        X ^ multiIndexDot v (weightVec k) =
      C ((l.choose 2 : R) * α l * β i ^ 2) * X ^ (l - 2 + 2 * i) ∧
    multiIndexDot v (weightVec k) = l - 2 + 2 * i ∧
    3 * k - 2 ≤ multiIndexDot v (weightVec k) := by
  obtain ⟨hm, hdot⟩ :=
    monomial_of_card_one (l := l) (by decide) hik hic hB.1 hB.2 (by omega) hvi α β
  exact ⟨hm, hdot, by omega⟩

/-- Monomial evaluation for Type C multi-indices (`2 ≤ k ≤ l`). -/
theorem monomial_of_isTypeC {R : Type*} [CommRing R] {k l i j : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    {v : Fin (quotTermCount k) → ℕ} (hC : IsTypeC l v)
    (hik : k ≤ i) (hic : i < commutatorBound k) (hjk : k ≤ j) (hjc : j < commutatorBound k)
    (hij : i < j) (hvi : v (coeffIdx i hik hic) = 1) (hvj : v (coeffIdx j hjk hjc) = 1)
    (α β : ℕ → R) :
    C (α l) * C (Nat.multinomial Finset.univ v : R) *
        C (∏ r : Fin (commutatorBound k - k),
          β (k + r.1) ^ v ⟨r.1 + 1, add_one_lt_quotTermCount r⟩) *
        X ^ multiIndexDot v (weightVec k) =
      C ((l * (l - 1) : R) * α l * β i * β j) * X ^ (l - 2 + i + j) ∧
    multiIndexDot v (weightVec k) = l - 2 + i + j ∧
    3 * k - 1 ≤ multiIndexDot v (weightVec k) := by
  obtain ⟨hcard, hv0⟩ := hC
  set r₁ := coeffIdx i hik hic; set r₂ := coeffIdx j hjk hjc
  have hr_ne : r₁ ≠ r₂ := fun h ↦ by have hv' := congrArg Fin.val h; simp [r₁, r₂] at hv'; omega
  have hr₁_mem : r₁ ∈ nonLinearSupport v := mem_nonLinearSupport_iff.mpr ⟨by simp [r₁], by omega⟩
  have hr₂_mem : r₂ ∈ nonLinearSupport v := mem_nonLinearSupport_iff.mpr ⟨by simp [r₂], by omega⟩
  have hsub : ({r₁, r₂} : Finset (Fin (quotTermCount k))) ⊆ nonLinearSupport v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsupp : nonLinearSupport v = {r₁, r₂} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hr_ne, hcard])).symm
  have hdot : multiIndexDot v (weightVec k) = l - 2 + i + j := by
    rw [multiIndexDot_eq_zero_add_sum_nonLinearSupport, hv0, hsupp, Finset.sum_pair hr_ne,
      hvi, hvj, one_mul, one_mul, weightVec_coeffIdx, weightVec_coeffIdx]; omega
  have hmult : Nat.multinomial Finset.univ v = l * (l - 1) := by
    let z₀ : Fin (quotTermCount k) := ⟨0, quotTermCount_pos k⟩
    rw [multinomial_eq_insert_nonLinearSupport, hsupp]
    have h01 : z₀ ≠ r₁ := fun h ↦ by have hv' := congrArg Fin.val h; simp [z₀, r₁] at hv'
    have h02 : z₀ ≠ r₂ := fun h ↦ by have hv' := congrArg Fin.val h; simp [z₀, r₂] at hv'
    have hset : insert z₀ ({r₁, r₂} : Finset (Fin (quotTermCount k))) =
        insert r₁ ({r₂, z₀} : Finset (Fin (quotTermCount k))) := by ext x; simp; tauto
    have hvr₂ : v r₂ = 1 := hvj
    rw [hset, Nat.multinomial_insert_one (by simp [hr_ne, h01.symm]) hvi,
      Finset.sum_pair h02.symm, Nat.binomial_one h02.symm hvr₂, hvr₂, hv0,
      show (1 + (l - 2)).succ = l by omega, show (l - 2).succ = l - 1 by omega]
  have hprod : (∏ r : Fin (commutatorBound k - k),
      β (k + r.1) ^ v ⟨r.1 + 1, add_one_lt_quotTermCount r⟩) = β i * β j := by
    rw [prod_beta_eq_prod_nonLinearSupport, hsupp, Finset.prod_pair hr_ne, hvi, hvj, pow_one,
      pow_one, weightVec_coeffIdx, weightVec_coeffIdx]
  refine ⟨?_, hdot, by omega⟩
  rw [hmult, hprod, hdot, ← map_mul, ← map_mul]
  congr 2; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]; ring

/-- Monomial evaluation for the pure linear multi-index `(l, 0, ..., 0)`. -/
theorem monomial_of_isPureLinear {R : Type*} [CommRing R] {k l : ℕ}
    {v : Fin (quotTermCount k) → ℕ} (hp : IsPureLinear l v) (α β : ℕ → R) :
    C (α l) * C (Nat.multinomial Finset.univ v : R) *
        C (∏ j : Fin (commutatorBound k - k),
          β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
        X ^ multiIndexDot v (weightVec k) =
      C (α l) * X ^ l ∧
    multiIndexDot v (weightVec k) = l := by
  have hsupp := nonLinearSupport_eq_empty_of_isPureLinear hp
  have hv0 : v ⟨0, quotTermCount_pos k⟩ = l := by rw [isPureLinear_def] at hp; rw [hp]; simp
  have hdot : multiIndexDot v (weightVec k) = l := by
    rw [multiIndexDot_eq_zero_add_sum_nonLinearSupport, hv0, hsupp, Finset.sum_empty, add_zero]
  have hmult : Nat.multinomial Finset.univ v = 1 := by
    rw [multinomial_eq_insert_nonLinearSupport, hsupp]; exact Nat.multinomial_singleton _ v
  have hprod : (∏ j : Fin (commutatorBound k - k),
      β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) = 1 := by
    rw [prod_beta_eq_prod_nonLinearSupport, hsupp, Finset.prod_empty]
  exact ⟨by rw [hmult, hprod, hdot]; simp, hdot⟩

/-! ### Explicit product coefficients in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` -/

/-- Index set of triples `(l, i, j)` with `k ≤ l, i, j < commutatorBound k`, `i < j`, and
`l - 2 + i + j = d`, indexing the Type C contributions to degree `d` of `q₁ * q₂`. -/
def typeCTriples (k d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Ico k (commutatorBound k) ×ˢ
    (Finset.Ico k (commutatorBound k) ×ˢ Finset.Ico k (commutatorBound k))).filter
    (fun t ↦ t.2.1 < t.2.2 ∧ t.1 - 2 + t.2.1 + t.2.2 = d)

/-- Explicit unfolding of `typeCTriples`. -/
theorem typeCTriples_def (k d : ℕ) :
    typeCTriples k d =
      (Finset.Ico k (commutatorBound k) ×ˢ
        (Finset.Ico k (commutatorBound k) ×ˢ Finset.Ico k (commutatorBound k))).filter
        (fun t ↦ t.2.1 < t.2.2 ∧ t.1 - 2 + t.2.1 + t.2.2 = d) := rfl

@[simp, grind =]
theorem mem_typeCTriples_iff {k d : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ typeCTriples k d ↔
      (k ≤ t.1 ∧ t.1 < commutatorBound k) ∧ (k ≤ t.2.1 ∧ t.2.1 < commutatorBound k) ∧
      (k ≤ t.2.2 ∧ t.2.2 < commutatorBound k) ∧ t.2.1 < t.2.2 ∧ t.1 - 2 + t.2.1 + t.2.2 = d := by
  simp [typeCTriples_def, and_assoc]

private def multiTerm {R : Type*} [CommRing R] (k : ℕ) (β : ℕ → R)
    (v : Fin (quotTermCount k) → ℕ) : R :=
  (Nat.multinomial Finset.univ v : R) *
    ∏ j : Fin (commutatorBound k - k), β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩

private theorem coeff_mul_scalar_of_monomial {R : Type*} [CommRing R] {k l d : ℕ}
    {v : Fin (quotTermCount k) → ℕ} {α β : ℕ → R} {c : R}
    (hm : C (α l) * C (Nat.multinomial Finset.univ v : R) *
        C (∏ j : Fin (commutatorBound k - k),
          β (k + j.1) ^ v ⟨j.1 + 1, add_one_lt_quotTermCount j⟩) *
        X ^ multiIndexDot v (weightVec k) = C c * X ^ d)
    (hd : multiIndexDot v (weightVec k) = d) :
    α l * multiTerm k β v = c := by
  have hc := congrArg (coeff d) hm
  rw [hd, ← map_mul, ← map_mul, coeff_C_mul, coeff_X_pow_self, mul_one,
    coeff_C_mul, coeff_X_pow_self, mul_one] at hc
  simpa [multiTerm, mul_assoc] using hc

private theorem weightVec_mem_Ico_of_mem_nonLinearSupport {k : ℕ}
    {v : Fin (quotTermCount k) → ℕ} {r : Fin (quotTermCount k)} (hr : r ∈ nonLinearSupport v) :
    k ≤ weightVec k r ∧ weightVec k r < commutatorBound k := by
  have hr0 := (mem_nonLinearSupport_iff.mp hr).1
  have hrlt : r.1 < commutatorBound k - k + 1 := r.2.trans_eq (quotTermCount_def k)
  have hcb := (commutatorBound_bounds k).1
  rw [weightVec_def, ite_eq_right hr0]; omega

private theorem coeffIdx_weightVec_of_mem_nonLinearSupport {k : ℕ}
    {v : Fin (quotTermCount k) → ℕ} {r : Fin (quotTermCount k)} (hr : r ∈ nonLinearSupport v)
    (hkr : k ≤ weightVec k r) (hrc : weightVec k r < commutatorBound k) :
    coeffIdx (weightVec k r) hkr hrc = r := by
  have hr0 := (mem_nonLinearSupport_iff.mp hr).1
  ext; simp only [val_coeffIdx, weightVec_def, ite_eq_right hr0]; omega

private def singleNonLinearVec {k : ℕ} (c₀ m i : ℕ) (hik : k ≤ i) (hic : i < commutatorBound k) :
    Fin (quotTermCount k) → ℕ :=
  fun r ↦ if r.1 = 0 then c₀ else if r = coeffIdx i hik hic then m else 0

private theorem singleNonLinearVec_props {k : ℕ} {c₀ m i : ℕ} (hm : m ≠ 0)
    (hik : k ≤ i) (hic : i < commutatorBound k) :
    let v₀ := singleNonLinearVec c₀ m i hik hic
    nonLinearSupport v₀ = {coeffIdx i hik hic} ∧
      v₀ ⟨0, quotTermCount_pos k⟩ = c₀ ∧ v₀ (coeffIdx i hik hic) = m ∧
      multiIndexSum v₀ = c₀ + m ∧ multiIndexDot v₀ (weightVec k) = c₀ + m * i := by
  intro v₀
  have hnl : nonLinearSupport v₀ = {coeffIdx i hik hic} := by
    ext r; simp only [mem_nonLinearSupport_iff, Finset.mem_singleton, v₀, singleNonLinearVec]
    rcases eq_or_ne r.1 0 with hr0 | hr0
    · have hne : r ≠ coeffIdx i hik hic := fun h ↦ by have := congrArg Fin.val h; simp [hr0] at this
      simp [hr0, hne]
    · by_cases hr : r = coeffIdx i hik hic <;> simp [hr0, hr, hm]
  have hv0 : v₀ ⟨0, quotTermCount_pos k⟩ = c₀ := rfl
  have hvi : v₀ (coeffIdx i hik hic) = m := by simp [v₀, singleNonLinearVec]
  exact ⟨hnl, hv0, hvi,
    by rw [multiIndexSum_eq_zero_add_sum_nonLinearSupport, hnl, Finset.sum_singleton, hv0, hvi],
    by rw [multiIndexDot_eq_zero_add_sum_nonLinearSupport, hnl, Finset.sum_singleton, hv0, hvi,
         weightVec_coeffIdx]⟩

private theorem exists_deg_of_card_one {k c₀ m l d : ℕ}
    {v : Fin (quotTermCount k) → ℕ} (hv_act : v ∈ activeMultiIndices l k)
    (hv_dot : multiIndexDot v (weightVec k) = d) (hcard : (nonLinearSupport v).card = 1)
    (hv0 : v ⟨0, quotTermCount_pos k⟩ = c₀) (hl_eq : c₀ + m = l) :
    ∃ (i : ℕ) (hik : k ≤ i) (hic : i < commutatorBound k),
      c₀ + m * i = d ∧ v = singleNonLinearVec c₀ m i hik hic := by
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard
  have hr_mem : r ∈ nonLinearSupport v := by simp [hr_eq]
  have hr0 := (mem_nonLinearSupport_iff.mp hr_mem).1
  obtain ⟨hkr, hrc⟩ := weightVec_mem_Ico_of_mem_nonLinearSupport hr_mem
  have hidx := coeffIdx_weightVec_of_mem_nonLinearSupport hr_mem hkr hrc
  have hsum_v := (mem_activeMultiIndices_iff.mp hv_act).1
  have hsplit := multiIndexSum_eq_zero_add_sum_nonLinearSupport v
  rw [hsum_v, hv0, hr_eq, Finset.sum_singleton] at hsplit
  have hvr : v r = m := by omega
  have hdot_v := multiIndexDot_eq_zero_add_sum_nonLinearSupport v
  rw [hv_dot, hv0, hr_eq, Finset.sum_singleton, hvr] at hdot_v
  refine ⟨weightVec k r, hkr, hrc, hdot_v.symm, ?_⟩
  ext s; rcases eq_or_ne s.1 0 with hs0 | hs0
  · have hs_eq : s = ⟨0, quotTermCount_pos k⟩ := Fin.ext hs0; rw [hs_eq, hv0]; rfl
  · by_cases hs_r : s = coeffIdx (weightVec k r) hkr hrc
    · rw [hs_r, hidx, hvr, singleNonLinearVec, ite_eq_right hr0, ite_eq_left hidx.symm]
    · have hs_not : s ∉ nonLinearSupport v := by rw [hr_eq, ← hidx]; simp [hs_r]
      have hvs0 : v s = 0 := by
        by_contra hne; exact hs_not (mem_nonLinearSupport_iff.mpr ⟨hs0, hne⟩)
      simp [singleNonLinearVec, hs0, hs_r, hvs0]

private theorem filter_card_one_eq_singleton {k c₀ m l d i : ℕ} (hm : m ≠ 0)
    (hd : d < commutatorBound k) (hik : k ≤ i) (hic : i < commutatorBound k)
    (hl_eq : c₀ + m = l) (hd_eq : c₀ + m * i = d) :
    (((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
      (fun v ↦ (nonLinearSupport v).card = 1 ∧ v ⟨0, quotTermCount_pos k⟩ = c₀)) =
      {singleNonLinearVec c₀ m i hik hic} := by
  obtain ⟨hnl, hv0, _, hsum, hdot⟩ := singleNonLinearVec_props (c₀ := c₀) hm hik hic
  ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨⟨ha, hd'⟩, hc1, hv0'⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨mem_activeMultiIndices_iff.mpr
    ⟨hsum.trans hl_eq, (hdot.trans hd_eq).symm ▸ hd⟩, hdot.trans hd_eq⟩,
    by rw [hnl, Finset.card_singleton], hv0⟩⟩
  obtain ⟨i', _, _, hd_eq', rfl⟩ := exists_deg_of_card_one ha hd' hc1 hv0' hl_eq
  have hi_eq : i' = i := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) (by omega)
  subst hi_eq; rfl

private theorem sum_pure_eq {R : Type*} [CommRing R] {k d : ℕ}
    (hkd : k ≤ d) (hd : d < commutatorBound k) (α β : ℕ → R) :
    (∑ l ∈ Finset.Ico k (commutatorBound k), α l *
      ∑ v ∈ ((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (fun v ↦ (nonLinearSupport v).card = 0), multiTerm k β v) = α d := by
  have hd_mem : d ∈ Finset.Ico k (commutatorBound k) := Finset.mem_Ico.mpr ⟨hkd, hd⟩
  let vPure : Fin (quotTermCount k) → ℕ := fun r ↦ if r.1 = 0 then d else 0
  rw [Finset.sum_eq_single d]
  · have hp_Pure : IsPureLinear d vPure := rfl
    have hp_dot : multiIndexDot vPure (weightVec k) = d := (monomial_of_isPureLinear hp_Pure α β).2
    have hp_c0 : (nonLinearSupport vPure).card = 0 :=
      Finset.card_eq_zero.mpr (nonLinearSupport_eq_empty_of_isPureLinear hp_Pure)
    have hp_sum : multiIndexSum vPure = d := by
      rw [multiIndexSum_eq_zero_add_sum_nonLinearSupport,
        nonLinearSupport_eq_empty_of_isPureLinear hp_Pure, Finset.sum_empty, add_zero]; rfl
    have hf_eq :
        (((activeMultiIndices d k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (fun v ↦ (nonLinearSupport v).card = 0)) = {vPure} := by
      ext v; simp only [Finset.mem_filter, mem_activeMultiIndices_iff, Finset.mem_singleton]
      exact ⟨fun ⟨⟨⟨hs, _⟩, _⟩, hc0⟩ ↦ (isPureLinear_iff_card_eq_zero hs).mpr hc0,
        fun h ↦ h ▸ ⟨⟨⟨hp_sum, hp_dot.symm ▸ hd⟩, hp_dot⟩, hp_c0⟩⟩
    rw [hf_eq, Finset.sum_singleton]
    exact coeff_mul_scalar_of_monomial (monomial_of_isPureLinear hp_Pure α β).1 hp_dot
  · intro l _ hld
    suffices h_emp :
        (((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (fun v ↦ (nonLinearSupport v).card = 0)) = ∅ by rw [h_emp, Finset.sum_empty, mul_zero]
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨hmem, hc0⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv_act, hdot1⟩ := Finset.mem_filter.mp hmem
    have hp := (isPureLinear_iff_card_eq_zero (mem_activeMultiIndices_iff.mp hv_act).1).mpr hc0
    exact hld ((monomial_of_isPureLinear hp α β).2.symm.trans hdot1)
  · exact fun hnot ↦ absurd hd_mem hnot

private theorem sum_typeA_eq {R : Type*} [CommRing R] {k d : ℕ} (hk : 5 ≤ k)
    (hd : d < commutatorBound k) (α β : ℕ → R) :
    (∑ l ∈ Finset.Ico k (commutatorBound k), α l *
      ∑ v ∈ ((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (IsTypeA l), multiTerm k β v) =
      ∑ l ∈ Finset.Icc k (d - k + 1), (l : R) * α l * β (d - l + 1) := by
  have hsub : Finset.Icc k (d - k + 1) ⊆ Finset.Ico k (commutatorBound k) := fun l hl ↦ by
    obtain ⟨hkl, hld⟩ := Finset.mem_Icc.mp hl; exact Finset.mem_Ico.mpr ⟨hkl, by omega⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hkl, hld⟩ := Finset.mem_Icc.mp hl
    set i := d - l + 1
    have hik : k ≤ i := by omega
    have hic : i < commutatorBound k := by omega
    obtain ⟨hnl, hv0, hvi, _, hdot⟩ :=
      singleNonLinearVec_props (c₀ := l - 1) (m := 1) one_ne_zero hik hic
    have hd_eq : l - 1 + 1 * i = d := by omega
    have hf_eq :
        (((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (IsTypeA l)) = {singleNonLinearVec (l - 1) 1 i hik hic} :=
      filter_card_one_eq_singleton one_ne_zero hd hik hic (by omega) hd_eq
    rw [hf_eq, Finset.sum_singleton]
    have hmon := monomial_of_isTypeA (by omega) hkl ⟨by rw [hnl, Finset.card_singleton], hv0⟩
      hik hic hvi α β
    rw [show l - 1 + i = d by omega] at hmon
    exact coeff_mul_scalar_of_monomial hmon.1 (hdot.trans hd_eq)
  · intro l hl hnot
    suffices h_emp :
        (((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (IsTypeA l)) = ∅ by rw [h_emp, Finset.sum_empty, mul_zero]
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨hmem, hvA⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv_act, hv_dot⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hkl, _⟩ := Finset.mem_Ico.mp hl
    obtain ⟨i, hik, _, hd_eq, _⟩ :=
      exists_deg_of_card_one hv_act hv_dot hvA.1 hvA.2 (by omega : l - 1 + 1 = l)
    exact hnot (Finset.mem_Icc.mpr ⟨hkl, by omega⟩)

private theorem sum_typeB_eq_zero_of_lt {R : Type*} [CommRing R] {k d : ℕ} (hk : 5 ≤ k)
    (hd_lt : d < 3 * k - 2) (α β : ℕ → R) :
    (∑ l ∈ Finset.Ico k (commutatorBound k), α l *
      ∑ v ∈ ((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (IsTypeB l), multiTerm k β v) = 0 := by
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  obtain ⟨hkl, _⟩ := Finset.mem_Ico.mp hl
  suffices h_emp :
      (((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
        (IsTypeB l)) = ∅ by rw [h_emp, Finset.sum_empty, mul_zero]
  rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
  obtain ⟨hmem, hvB⟩ := Finset.mem_filter.mp hv
  obtain ⟨hv_act, hv_dot⟩ := Finset.mem_filter.mp hmem
  obtain ⟨i, hik, _, hd_eq, _⟩ :=
    exists_deg_of_card_one hv_act hv_dot hvB.1 hvB.2 (by omega : l - 2 + 2 = l)
  omega

private theorem sum_typeB_eq_of_ge {R : Type*} [CommRing R] {k d : ℕ} (hk : 5 ≤ k)
    (hd_ge : 3 * k - 2 ≤ d) (hd : d < commutatorBound k) (α β : ℕ → R) :
    (∑ l ∈ Finset.Ico k (commutatorBound k), α l *
      ∑ v ∈ ((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (IsTypeB l), multiTerm k β v) =
      ∑ b ∈ Finset.range ((d - (3 * k - 2)) / 2 + 1),
        ((d + 2 - 2 * (k + b)).choose 2 : R) * α (d + 2 - 2 * (k + b)) * β (k + b) ^ 2 := by
  have hcb_hi := (commutatorBound_bounds k).2
  have hcb_lo := (commutatorBound_bounds k).1
  set BSet := (Finset.Ico k (commutatorBound k)).filter
    (fun l ↦ l ≤ d + 2 - 2 * k ∧ (d + 2 - l) % 2 = 0)
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : BSet ⊆ _)]
  · symm
    refine Finset.sum_bij (fun b _ ↦ d + 2 - 2 * (k + b))
      (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_) (fun l hl ↦ ?_) (fun b hb ↦ ?_)
    · have := Finset.mem_range.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
    · have := Finset.mem_range.mp hb₁; have := Finset.mem_range.mp hb₂; omega
    · obtain ⟨hl_ico, hld, hmod⟩ := Finset.mem_filter.mp hl
      obtain ⟨hkl, _⟩ := Finset.mem_Ico.mp hl_ico
      exact ⟨(d + 2 - l) / 2 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · have hb' := Finset.mem_range.mp hb
      set l := d + 2 - 2 * (k + b); set i := k + b
      have hkl : k ≤ l := by omega
      have hik : k ≤ i := by omega
      have hic : i < commutatorBound k := by omega
      have htwo : (2 : ℕ) ≠ 0 := by decide
      obtain ⟨hnl, hv0, hvi, _, hdot⟩ :=
        singleNonLinearVec_props (c₀ := l - 2) (m := 2) htwo hik hic
      have hd_eq : l - 2 + 2 * i = d := by omega
      have hf_eq :
          (((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
            (IsTypeB l)) = {singleNonLinearVec (l - 2) 2 i hik hic} :=
        filter_card_one_eq_singleton htwo hd hik hic (by omega) hd_eq
      change _ = α l * ∑ v ∈ ((activeMultiIndices l k).filter
        (fun v ↦ multiIndexDot v (weightVec k) = d)).filter (IsTypeB l), multiTerm k β v
      rw [hf_eq, Finset.sum_singleton]
      have hmon := monomial_of_isTypeB (by omega) hkl ⟨by rw [hnl, Finset.card_singleton], hv0⟩
        hik hic hvi α β
      rw [hd_eq] at hmon
      exact (coeff_mul_scalar_of_monomial hmon.1 (hdot.trans hd_eq)).symm
  · intro l hl hnot
    suffices h_emp :
        (((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (IsTypeB l)) = ∅ by rw [h_emp, Finset.sum_empty, mul_zero]
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨hmem, hvB⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv_act, hv_dot⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hkl, _⟩ := Finset.mem_Ico.mp hl
    obtain ⟨i, hik, _, hd_eq, _⟩ :=
      exists_deg_of_card_one hv_act hv_dot hvB.1 hvB.2 (by omega : l - 2 + 2 = l)
    exact hnot (Finset.mem_filter.mpr ⟨hl, by omega, by omega⟩)

private def mkTypeCVec {k : ℕ} (l i j : ℕ) (hik : k ≤ i) (hic : i < commutatorBound k)
    (hjk : k ≤ j) (hjc : j < commutatorBound k) : Fin (quotTermCount k) → ℕ :=
  fun r ↦ if r.1 = 0 then l - 2
    else if r = coeffIdx i hik hic then 1
    else if r = coeffIdx j hjk hjc then 1 else 0

private theorem mkTypeCVec_props {k l i j d : ℕ} (hl2 : 2 ≤ l) (hd : d < commutatorBound k)
    (hik : k ≤ i) (hic : i < commutatorBound k) (hjk : k ≤ j) (hjc : j < commutatorBound k)
    (hij : i < j) (hd_eq : l - 2 + i + j = d) :
    let v₀ := mkTypeCVec l i j hik hic hjk hjc
    nonLinearSupport v₀ = {coeffIdx i hik hic, coeffIdx j hjk hjc} ∧
      v₀ ∈ activeMultiIndices l k ∧ multiIndexDot v₀ (weightVec k) = d ∧ IsTypeC l v₀ ∧
      v₀ (coeffIdx i hik hic) = 1 ∧ v₀ (coeffIdx j hjk hjc) = 1 := by
  intro v₀
  have hne : coeffIdx i hik hic ≠ coeffIdx j hjk hjc := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hnl : nonLinearSupport v₀ = {coeffIdx i hik hic, coeffIdx j hjk hjc} := by
    ext r
    simp only [mem_nonLinearSupport_iff, Finset.mem_insert, Finset.mem_singleton, v₀, mkTypeCVec]
    rcases eq_or_ne r.1 0 with hr0 | hr0
    · have hr1 : r ≠ coeffIdx i hik hic := fun h ↦ by have := congrArg Fin.val h; simp [hr0] at this
      have hr2 : r ≠ coeffIdx j hjk hjc := fun h ↦ by have := congrArg Fin.val h; simp [hr0] at this
      simp [hr0, hr1, hr2]
    · by_cases hr1 : r = coeffIdx i hik hic
      · simp [hr1]
      · by_cases hr2 : r = coeffIdx j hjk hjc <;> simp [hr0, hr1, hr2]
  have hv1 : v₀ (coeffIdx i hik hic) = 1 := by simp [v₀, mkTypeCVec]
  have hv2 : v₀ (coeffIdx j hjk hjc) = 1 := by simp [v₀, mkTypeCVec, hne.symm]
  have hsum : multiIndexSum v₀ = l := by
    rw [multiIndexSum_eq_zero_add_sum_nonLinearSupport, hnl, Finset.sum_pair hne, hv1, hv2]
    change (l - 2) + (1 + 1) = l; omega
  have hdot : multiIndexDot v₀ (weightVec k) = d := by
    rw [multiIndexDot_eq_zero_add_sum_nonLinearSupport, hnl, Finset.sum_pair hne, hv1, hv2,
      one_mul, one_mul, weightVec_coeffIdx, weightVec_coeffIdx]
    change (l - 2) + (i + j) = d; omega
  exact ⟨hnl, mem_activeMultiIndices_iff.mpr ⟨hsum, hdot.symm ▸ hd⟩, hdot,
    ⟨by rw [hnl, Finset.card_pair hne], rfl⟩, hv1, hv2⟩

private theorem sum_typeC_eq {R : Type*} [CommRing R] {k d : ℕ} (hk : 5 ≤ k)
    (hd : d < commutatorBound k) (α β : ℕ → R) :
    (∑ l ∈ Finset.Ico k (commutatorBound k), α l *
      ∑ v ∈ ((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
          (IsTypeC l), multiTerm k β v) =
      ∑ t ∈ typeCTriples k d, (t.1 * (t.1 - 1) : R) * α t.1 * β t.2.1 * β t.2.2 := by
  let CPairs (l : ℕ) :=
    (Finset.Ico k (commutatorBound k) ×ˢ Finset.Ico k (commutatorBound k)).filter
      (fun p ↦ p.1 < p.2 ∧ l - 2 + p.1 + p.2 = d)
  have hmem_cp {l : ℕ} {p : ℕ × ℕ} (hp : p ∈ CPairs l) :
      (k ≤ p.1 ∧ p.1 < commutatorBound k) ∧ (k ≤ p.2 ∧ p.2 < commutatorBound k) ∧
        p.1 < p.2 ∧ l - 2 + p.1 + p.2 = d := by
    simpa [CPairs, and_assoc] using hp
  have hinner (l : ℕ) (hl : l ∈ Finset.Ico k (commutatorBound k)) :
      α l * (∑ v ∈ ((activeMultiIndices l k).filter
            (fun v ↦ multiIndexDot v (weightVec k) = d)).filter (IsTypeC l),
          multiTerm k β v) =
        ∑ p ∈ CPairs l, (l * (l - 1) : R) * α l * β p.1 * β p.2 := by
    obtain ⟨hkl, _⟩ := Finset.mem_Ico.mp hl
    rw [Finset.mul_sum]; symm
    refine Finset.sum_bij
      (fun p hp ↦ mkTypeCVec l p.1 p.2 (hmem_cp hp).1.1 (hmem_cp hp).1.2
        (hmem_cp hp).2.1.1 (hmem_cp hp).2.1.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun v hv ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, hij, hd_p⟩ := hmem_cp hp
      obtain ⟨_, hact, hdot, hC, _, _⟩ := mkTypeCVec_props (by omega) hd hi1 hi2 hj1 hj2 hij hd_p
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hact, hdot⟩, hC⟩
    · obtain ⟨⟨hi1a, hi1b⟩, ⟨hj1a, hj1b⟩, hij1, hd1⟩ := hmem_cp hp₁
      obtain ⟨⟨hi2a, hi2b⟩, ⟨hj2a, hj2b⟩, hij2, hd2⟩ := hmem_cp hp₂
      have hnl1 := (mkTypeCVec_props (by omega) hd hi1a hi1b hj1a hj1b hij1 hd1).1
      have hnl2 := (mkTypeCVec_props (by omega) hd hi2a hi2b hj2a hj2b hij2 hd2).1
      have hset : ({coeffIdx p₁.1 hi1a hi1b, coeffIdx p₁.2 hj1a hj1b} :
          Finset (Fin (quotTermCount k))) =
          {coeffIdx p₂.1 hi2a hi2b, coeffIdx p₂.2 hj2a hj2b} := by rw [← hnl1, ← hnl2, heq]
      have hm1 : coeffIdx p₁.1 hi1a hi1b ∈
          ({coeffIdx p₂.1 hi2a hi2b, coeffIdx p₂.2 hj2a hj2b} : Finset _) := by simp [← hset]
      have hm2 : coeffIdx p₁.2 hj1a hj1b ∈
          ({coeffIdx p₂.1 hi2a hi2b, coeffIdx p₂.2 hj2a hj2b} : Finset _) := by simp [← hset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, val_coeffIdx] at hm1 hm2
      exact Prod.ext (by omega) (by omega)
    · obtain ⟨hmem, hvC⟩ := Finset.mem_filter.mp hv
      obtain ⟨hv_act, hv_dot⟩ := Finset.mem_filter.mp hmem
      obtain ⟨r₁, r₂, hr_ne, hr_supp⟩ := Finset.card_eq_two.mp hvC.1
      obtain ⟨hvr1, hvr2⟩ := apply_eq_one_of_nonLinearSupport_eq_pair hk hkl hv_act hr_ne hr_supp
      obtain ⟨a, b, hab_lt, hsupp_ab, hva, hvb⟩ : ∃ a b : Fin (quotTermCount k),
          a.1 < b.1 ∧ nonLinearSupport v = {a, b} ∧ v a = 1 ∧ v b = 1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt | hgt
        · exact ⟨r₁, r₂, hlt, hr_supp, hvr1, hvr2⟩
        · exact ⟨r₂, r₁, hgt, by rw [hr_supp, Finset.pair_comm], hvr2, hvr1⟩
      have ha_mem : a ∈ nonLinearSupport v := by simp [hsupp_ab]
      have hb_mem : b ∈ nonLinearSupport v := by simp [hsupp_ab]
      have ha0 := (mem_nonLinearSupport_iff.mp ha_mem).1
      have hb0 := (mem_nonLinearSupport_iff.mp hb_mem).1
      obtain ⟨hka, hac⟩ := weightVec_mem_Ico_of_mem_nonLinearSupport ha_mem
      obtain ⟨hkb, hbc⟩ := weightVec_mem_Ico_of_mem_nonLinearSupport hb_mem
      have hidx_a := coeffIdx_weightVec_of_mem_nonLinearSupport ha_mem hka hac
      have hidx_b := coeffIdx_weightVec_of_mem_nonLinearSupport hb_mem hkb hbc
      set i := weightVec k a; set j := weightVec k b
      have hij : i < j := by
        dsimp [i, j]; rw [weightVec_def, weightVec_def, ite_eq_right ha0, ite_eq_right hb0]; omega
      have hab_ne : a ≠ b := fun h ↦ hab_lt.ne (congrArg Fin.val h)
      have hdot_ij : l - 2 + i + j = d := by
        have hd_eq := multiIndexDot_eq_zero_add_sum_nonLinearSupport v
        rw [hv_dot, hvC.2, hsupp_ab, Finset.sum_pair hab_ne, hva, hvb, one_mul, one_mul] at hd_eq
        dsimp [i, j]; omega
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨hka, hac⟩, Finset.mem_Ico.mpr ⟨hkb, hbc⟩⟩, hij, hdot_ij⟩, ?_⟩
      dsimp only; ext s; rcases eq_or_ne s.1 0 with hs0 | hs0
      · have hs_eq : s = ⟨0, quotTermCount_pos k⟩ := Fin.ext hs0
        rw [hs_eq, hvC.2]; simp [mkTypeCVec]
      · by_cases hs1 : s = coeffIdx i hka hac
        · rw [hs1, hidx_a, hva, mkTypeCVec, ite_eq_right ha0, ite_eq_left hidx_a.symm]
        · by_cases hs2 : s = coeffIdx j hkb hbc
          · have hba_idx : b ≠ coeffIdx i hka hac := fun h ↦ hab_ne (hidx_a.symm.trans h.symm)
            rw [hs2, hidx_b, hvb, mkTypeCVec, ite_eq_right hb0, ite_eq_right hba_idx,
              ite_eq_left hidx_b.symm]
          · simp only [mkTypeCVec, hs0, hs1, hs2, ↓reduceIte]; symm; by_contra hvs
            have hmem_s : s ∈ nonLinearSupport v := mem_nonLinearSupport_iff.mpr ⟨hs0, hvs⟩
            rw [hsupp_ab, Finset.mem_insert, Finset.mem_singleton] at hmem_s
            rcases hmem_s with rfl | rfl <;> [exact hs1 hidx_a.symm; exact hs2 hidx_b.symm]
    · obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, hij, hd_p⟩ := hmem_cp hp
      obtain ⟨_, _, hv₀_dot, hv₀_C, hv₀_1, hv₀_2⟩ :=
        mkTypeCVec_props (by omega) hd hi1 hi2 hj1 hj2 hij hd_p
      have hmon := monomial_of_isTypeC (by omega) hkl hv₀_C hi1 hi2 hj1 hj2 hij hv₀_1 hv₀_2 α β
      rw [hd_p] at hmon; exact (coeff_mul_scalar_of_monomial hmon.1 hv₀_dot).symm
  rw [Finset.sum_congr rfl hinner, typeCTriples_def, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [CPairs]; rw [Finset.sum_filter]

private theorem sum_active_split {R : Type*} [CommRing R] {k l d : ℕ} (hk : 5 ≤ k) (hkl : k ≤ l)
    (f : (Fin (quotTermCount k) → ℕ) → R) :
    let F := (activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)
    ∑ v ∈ F, f v = (∑ v ∈ F.filter (fun v ↦ (nonLinearSupport v).card = 0), f v) +
      (∑ v ∈ F.filter (IsTypeA l), f v) + (∑ v ∈ F.filter (IsTypeB l), f v) +
      (∑ v ∈ F.filter (IsTypeC l), f v) := by
  intro F
  rw [← Finset.sum_filter_add_sum_filter_not F (fun v ↦ (nonLinearSupport v).card = 0)]
  have hnot0 : F.filter (fun v ↦ ¬(nonLinearSupport v).card = 0) =
      F.filter (fun v ↦ IsTypeA l v ∨ IsTypeB l v ∨ IsTypeC l v) := by
    refine Finset.filter_congr fun v hv ↦ ?_
    have hv_act := (Finset.mem_filter.mp hv).1
    have hp_iff := isPureLinear_iff_card_eq_zero (mem_activeMultiIndices_iff.mp hv_act).1
    have hcl := activeMultiIndices_classification hk hkl hv_act
    have hdis := activeMultiIndices_pairwise_disjoint (by omega : 2 ≤ l) v
    refine ⟨fun hn0 ↦ ?_, ?_⟩
    · rcases hcl with hp | hA | hB | hC
      exacts [absurd (hp_iff.mp hp) hn0, Or.inl hA, Or.inr (Or.inl hB), Or.inr (Or.inr hC)]
    · rintro (hA | hB | hC) hc0
      exacts [hdis.1 ⟨hp_iff.mpr hc0, hA⟩, hdis.2.1 ⟨hp_iff.mpr hc0, hB⟩,
        hdis.2.2.1 ⟨hp_iff.mpr hc0, hC⟩]
  rw [hnot0, ← Finset.sum_filter_add_sum_filter_not
    (F.filter (fun v ↦ IsTypeA l v ∨ IsTypeB l v ∨ IsTypeC l v)) (IsTypeA l)]
  have hA_eq : (F.filter (fun v ↦ IsTypeA l v ∨ IsTypeB l v ∨ IsTypeC l v)).filter
      (IsTypeA l) = F.filter (IsTypeA l) := by
    ext v; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
  have hnotA : (F.filter (fun v ↦ IsTypeA l v ∨ IsTypeB l v ∨ IsTypeC l v)).filter
      (fun v ↦ ¬IsTypeA l v) = F.filter (fun v ↦ IsTypeB l v ∨ IsTypeC l v) := by
    ext v; simp only [Finset.mem_filter]
    have hdis := activeMultiIndices_pairwise_disjoint (by omega : 2 ≤ l) v
    refine ⟨fun ⟨⟨hF, hcl⟩, hnA⟩ ↦ ⟨hF, ?_⟩, fun ⟨hF, hBC⟩ ↦ ⟨⟨hF, Or.inr hBC⟩, ?_⟩⟩
    · rcases hcl with hA | hBC; exacts [absurd hA hnA, hBC]
    · rcases hBC with hB | hC
      exacts [fun hA ↦ hdis.2.2.2.1 ⟨hA, hB⟩, fun hA ↦ hdis.2.2.2.2.1 ⟨hA, hC⟩]
  rw [hA_eq, hnotA, ← Finset.sum_filter_add_sum_filter_not
    (F.filter (fun v ↦ IsTypeB l v ∨ IsTypeC l v)) (IsTypeB l)]
  have hB_eq : (F.filter (fun v ↦ IsTypeB l v ∨ IsTypeC l v)).filter (IsTypeB l) =
      F.filter (IsTypeB l) := by
    ext v; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
  have hC_eq : (F.filter (fun v ↦ IsTypeB l v ∨ IsTypeC l v)).filter (fun v ↦ ¬IsTypeB l v) =
      F.filter (IsTypeC l) := by
    ext v; simp only [Finset.mem_filter]
    have hdis := activeMultiIndices_pairwise_disjoint (by omega : 2 ≤ l) v
    refine ⟨fun ⟨⟨hF, hBC⟩, hnB⟩ ↦ ⟨hF, ?_⟩,
      fun ⟨hF, hC⟩ ↦ ⟨⟨hF, Or.inr hC⟩, fun hB ↦ hdis.2.2.2.2.2 ⟨hB, hC⟩⟩⟩
    rcases hBC with hB | hC; exacts [absurd hB hnB, hC]
  rw [hB_eq, hC_eq]; ring

private theorem coeff_mul_master_eq {R : Type*} [CommRing R] {k d : ℕ} (hk : 5 ≤ k)
    (hkd : k ≤ d) (hd : d < commutatorBound k)
    (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let α := quotCoeff hk2 q₁; let β := quotCoeff hk2 q₂
    JenningsQuot.coeff d hd (q₁ * q₂) hk2 (le_commutatorBound k) =
      α d + β d + (∑ i ∈ Finset.Icc k (d - k + 1), (i : R) * α i * β (d + 1 - i)) +
      (if 3 * k - 2 ≤ d then ∑ b ∈ Finset.range ((d - (3 * k - 2)) / 2 + 1),
          ((d + 2 - 2 * (k + b)).choose 2 : R) * α (d + 2 - 2 * (k + b)) * β (k + b) ^ 2
      else 0) +
      ∑ t ∈ typeCTriples k d, (t.1 * (t.1 - 1) : R) * α t.1 * β t.2.1 * β t.2.2 := by
  intro hk2 α β; rw [coeff_mul_eq_sum_activeMultiIndices hk2 hkd hd q₁ q₂]
  change β d + (∑ l ∈ Finset.Ico k (commutatorBound k), α l *
    ∑ v ∈ (activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d),
      multiTerm k β v) = _
  have hpart : (∑ l ∈ Finset.Ico k (commutatorBound k), α l *
        ∑ v ∈ (activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d),
          multiTerm k β v) =
      ∑ l ∈ Finset.Ico k (commutatorBound k),
        let F := (activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)
        (α l * ∑ v ∈ F.filter (fun v ↦ (nonLinearSupport v).card = 0), multiTerm k β v +
          α l * ∑ v ∈ F.filter (IsTypeA l), multiTerm k β v +
          α l * ∑ v ∈ F.filter (IsTypeB l), multiTerm k β v +
          α l * ∑ v ∈ F.filter (IsTypeC l), multiTerm k β v) :=
    Finset.sum_congr rfl fun l hl ↦ by
      dsimp only; rw [sum_active_split (d := d) hk (Finset.mem_Ico.mp hl).1 (multiTerm k β)]; ring
  rw [hpart, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_pure_eq hkd hd α β, sum_typeA_eq hk hd α β, sum_typeC_eq hk hd α β]
  have hA_idx : (∑ i ∈ Finset.Icc k (d - k + 1), (i : R) * α i * β (d - i + 1)) =
      ∑ i ∈ Finset.Icc k (d - k + 1), (i : R) * α i * β (d + 1 - i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have := (Finset.mem_Icc.mp hi).2; rw [show d - i + 1 = d + 1 - i by omega]
  have hB : (∑ l ∈ Finset.Ico k (commutatorBound k), α l *
        ∑ v ∈ ((activeMultiIndices l k).filter (fun v ↦ multiIndexDot v (weightVec k) = d)).filter
            (IsTypeB l), multiTerm k β v) =
      if 3 * k - 2 ≤ d then ∑ b ∈ Finset.range ((d - (3 * k - 2)) / 2 + 1),
          ((d + 2 - 2 * (k + b)).choose 2 : R) * α (d + 2 - 2 * (k + b)) * β (k + b) ^ 2
      else 0 := by
    split_ifs with hge
    · exact sum_typeB_eq_of_ge hk hge hd α β
    · exact sum_typeB_eq_zero_of_lt hk (not_le.mp hge) α β
  rw [hA_idx, hB]; ring

private theorem typeCTriples_eq_empty_of_le {k d : ℕ} (hd : d ≤ 3 * k - 2) :
    typeCTriples k d = ∅ := by
  ext ⟨l, i, j⟩; simp only [mem_typeCTriples_iff, Finset.notMem_empty, iff_false]; omega

/-- Product coefficient in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` and `k ≤ d ≤ 2 * k - 2`. -/
theorem coeff_mul_of_le_two_mul_sub_two {R : Type*} [CommRing R] {k d : ℕ}
    (hk : 5 ≤ k) (hkd : k ≤ d) (hd : d ≤ 2 * k - 2)
    (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hdc := lt_commutatorBound_of_le_three_mul
      (hd.trans ((Nat.sub_le (2 * k) 2).trans (Nat.mul_le_mul_right k (Nat.le_succ 2))))
    JenningsQuot.coeff d hdc (q₁ * q₂) hk2 (le_commutatorBound k) =
      JenningsQuot.coeff d hdc q₁ hk2 (le_commutatorBound k) +
        JenningsQuot.coeff d hdc q₂ hk2 (le_commutatorBound k) := by
  intro hk2 hdc; rw [coeff_mul_master_eq hk hkd hdc q₁ q₂]
  have hIcc : Finset.Icc k (d - k + 1) = ∅ := by
    ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hIcc, Finset.sum_empty, ite_eq_right (by omega : ¬3 * k - 2 ≤ d),
    typeCTriples_eq_empty_of_le (by omega), Finset.sum_empty,
    quotCoeff_of_lt hk2 q₁ hdc, quotCoeff_of_lt hk2 q₂ hdc]; ring

/-- Product coefficient in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` and `2 * k - 1 ≤ d ≤ 3 * k - 3`. -/
theorem coeff_mul_of_le_three_mul_sub_three {R : Type*} [CommRing R] {k d : ℕ}
    (hk : 5 ≤ k) (hkd : 2 * k - 1 ≤ d) (hd : d ≤ 3 * k - 3)
    (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hdc := lt_commutatorBound_of_le_three_mul (hd.trans (Nat.sub_le (3 * k) 3))
    let α := quotCoeff hk2 q₁; let β := quotCoeff hk2 q₂
    JenningsQuot.coeff d hdc (q₁ * q₂) hk2 (le_commutatorBound k) =
      α d + β d + ∑ i ∈ Finset.Icc k (d - k + 1), (i : R) * α i * β (d - i + 1) := by
  intro hk2 hdc α β
  rw [coeff_mul_master_eq hk (by omega) hdc q₁ q₂, ite_eq_right (by omega : ¬3 * k - 2 ≤ d),
    typeCTriples_eq_empty_of_le (by omega), Finset.sum_empty, add_zero, add_zero]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
    have := (Finset.mem_Icc.mp hi).2; rw [show d + 1 - i = d - i + 1 by omega]

/-- Product coefficient in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` at degree `3 * k - 2`. -/
theorem coeff_mul_three_mul_sub_two {R : Type*} [CommRing R] {k : ℕ} (hk : 5 ≤ k)
    (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hdc := lt_commutatorBound_of_le_three_mul (Nat.sub_le (3 * k) 2)
    let α := quotCoeff hk2 q₁; let β := quotCoeff hk2 q₂
    JenningsQuot.coeff (3 * k - 2) hdc (q₁ * q₂) hk2 (le_commutatorBound k) =
      α (3 * k - 2) + β (3 * k - 2) +
        (∑ i ∈ Finset.Icc k (2 * k - 1), (i : R) * α i * β (3 * k - 1 - i)) +
        (k.choose 2 : R) * α k * β k ^ 2 := by
  intro hk2 hdc α β
  rw [coeff_mul_master_eq hk (by omega) hdc q₁ q₂, ite_eq_left (le_refl (3 * k - 2)),
    typeCTriples_eq_empty_of_le le_rfl, Finset.sum_empty,
    show 3 * k - 2 - k + 1 = 2 * k - 1 by omega, show 3 * k - 2 + 1 = 3 * k - 1 by omega,
    show (3 * k - 2 - (3 * k - 2)) / 2 + 1 = 1 by omega, Finset.sum_range_one,
    show 3 * k - 2 + 2 - 2 * (k + 0) = k by omega, add_zero, add_zero]

/-- Product coefficient in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` at degree `3 * k - 1`. -/
theorem coeff_mul_three_mul_sub_one {R : Type*} [CommRing R] {k : ℕ} (hk : 5 ≤ k)
    (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hdc := lt_commutatorBound_of_le_three_mul (Nat.sub_le (3 * k) 1)
    let α := quotCoeff hk2 q₁; let β := quotCoeff hk2 q₂
    JenningsQuot.coeff (3 * k - 1) hdc (q₁ * q₂) hk2 (le_commutatorBound k) =
      α (3 * k - 1) + β (3 * k - 1) +
        (∑ i ∈ Finset.Icc k (2 * k), (i : R) * α i * β (3 * k - i)) +
        ((k + 1).choose 2 : R) * α (k + 1) * β k ^ 2 +
        (k * (k - 1) : R) * α k * β k * β (k + 1) := by
  intro hk2 hdc α β
  have hC : typeCTriples k (3 * k - 1) = {(k, (k, k + 1))} := by
    ext ⟨l, i, j⟩; simp only [mem_typeCTriples_iff, Finset.mem_singleton, Prod.mk.injEq]
    have := (commutatorBound_bounds k).1; omega
  rw [coeff_mul_master_eq hk (by omega) hdc q₁ q₂, ite_eq_left (by omega : 3 * k - 2 ≤ 3 * k - 1),
    hC, Finset.sum_singleton, show 3 * k - 1 - k + 1 = 2 * k by omega,
    show 3 * k - 1 + 1 = 3 * k by omega, show (3 * k - 1 - (3 * k - 2)) / 2 + 1 = 1 by omega,
    Finset.sum_range_one, show 3 * k - 1 + 2 - 2 * (k + 0) = k + 1 by omega, add_zero]

/-- Product coefficient in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` at degree `3 * k`. -/
theorem coeff_mul_three_mul {R : Type*} [CommRing R] {k : ℕ} (hk : 5 ≤ k)
    (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hdc := lt_commutatorBound_of_le_three_mul le_rfl
    let α := quotCoeff hk2 q₁; let β := quotCoeff hk2 q₂
    JenningsQuot.coeff (3 * k) hdc (q₁ * q₂) hk2 (le_commutatorBound k) =
      α (3 * k) + β (3 * k) + (∑ i ∈ Finset.Icc k (2 * k + 1), (i : R) * α i * β (3 * k + 1 - i)) +
        (k.choose 2 : R) * α k * β (k + 1) ^ 2 + ((k + 2).choose 2 : R) * α (k + 2) * β k ^ 2 +
        (k * (k - 1) : R) * α k * β k * β (k + 2) +
        ((k + 1) * k : R) * α (k + 1) * β k * β (k + 1) := by
  intro hk2 hdc α β
  have hC : typeCTriples k (3 * k) = {(k, (k, k + 2)), (k + 1, (k, k + 1))} := by
    ext ⟨l, i, j⟩
    simp only [mem_typeCTriples_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have := (commutatorBound_bounds k).1; omega
  rw [coeff_mul_master_eq hk (by omega) hdc q₁ q₂, ite_eq_left (by omega : 3 * k - 2 ≤ 3 * k),
    hC, Finset.sum_pair (by simp), show 3 * k - k + 1 = 2 * k + 1 by omega,
    show (3 * k - (3 * k - 2)) / 2 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one,
    show 3 * k + 2 - 2 * (k + 0) = k + 2 by omega,
    show 3 * k + 2 - 2 * (k + 1) = k by omega, add_zero]
  dsimp only; push_cast; ring

/-- Product coefficient in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` and `k % 2 = 0` at `3 * k + 1`. -/
theorem coeff_mul_three_mul_add_one {R : Type*} [CommRing R] {k : ℕ} (hk : 5 ≤ k)
    (hk_even : k % 2 = 0) (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hdc := three_mul_add_one_lt_commutatorBound hk_even
    let α := quotCoeff hk2 q₁; let β := quotCoeff hk2 q₂
    JenningsQuot.coeff (3 * k + 1) hdc (q₁ * q₂) hk2 (le_commutatorBound k) =
      α (3 * k + 1) + β (3 * k + 1) +
        (∑ i ∈ Finset.Icc k (2 * k + 2), (i : R) * α i * β (3 * k + 2 - i)) +
        ((k + 1).choose 2 : R) * α (k + 1) * β (k + 1) ^ 2 +
        ((k + 3).choose 2 : R) * α (k + 3) * β k ^ 2 +
        ∑ t ∈ typeCTriples k (3 * k + 1), (t.1 * (t.1 - 1) : R) * α t.1 * β t.2.1 * β t.2.2 := by
  intro hk2 hdc α β
  rw [coeff_mul_master_eq hk (by omega) hdc q₁ q₂, ite_eq_left (by omega : 3 * k - 2 ≤ 3 * k + 1),
    show 3 * k + 1 - k + 1 = 2 * k + 2 by omega,
    show (3 * k + 1 - (3 * k - 2)) / 2 + 1 = 2 by omega, Finset.sum_range_succ,
    Finset.sum_range_one, show 3 * k + 1 + 2 - 2 * (k + 0) = k + 3 by omega,
    show 3 * k + 1 + 2 - 2 * (k + 1) = k + 1 by omega, add_zero]; ring

/-- Product coefficient in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` and `k % 4 = 0` at `3 * k + 2`. -/
theorem coeff_mul_three_mul_add_two {R : Type*} [CommRing R] {k : ℕ} (hk : 5 ≤ k)
    (hk_mod : k % 4 = 0) (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hdc := three_mul_add_two_lt_commutatorBound hk_mod
    let α := quotCoeff hk2 q₁; let β := quotCoeff hk2 q₂
    JenningsQuot.coeff (3 * k + 2) hdc (q₁ * q₂) hk2 (le_commutatorBound k) =
      α (3 * k + 2) + β (3 * k + 2) +
        (∑ i ∈ Finset.Icc k (2 * k + 3), (i : R) * α i * β (3 * k + 3 - i)) +
        (k.choose 2 : R) * α k * β (k + 2) ^ 2 +
        ((k + 2).choose 2 : R) * α (k + 2) * β (k + 1) ^ 2 +
        ((k + 4).choose 2 : R) * α (k + 4) * β k ^ 2 +
        ∑ t ∈ typeCTriples k (3 * k + 2), (t.1 * (t.1 - 1) : R) * α t.1 * β t.2.1 * β t.2.2 := by
  intro hk2 hdc α β
  rw [coeff_mul_master_eq hk (by omega) hdc q₁ q₂, ite_eq_left (by omega : 3 * k - 2 ≤ 3 * k + 2),
    show 3 * k + 2 - k + 1 = 2 * k + 3 by omega,
    show (3 * k + 2 - (3 * k - 2)) / 2 + 1 = 3 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    show 3 * k + 2 + 2 - 2 * (k + 0) = k + 4 by omega,
    show 3 * k + 2 + 2 - 2 * (k + 1) = k + 2 by omega,
    show 3 * k + 2 + 2 - 2 * (k + 2) = k by omega, add_zero]; ring

/-- Product coefficient in `\mathcal{J}_k^{c_k}(R)` for `5 ≤ k` and `k % 4 = 0` at `3 * k + 3`. -/
theorem coeff_mul_three_mul_add_three {R : Type*} [CommRing R] {k : ℕ} (hk : 5 ≤ k)
    (hk_mod : k % 4 = 0) (q₁ q₂ : JenningsQuot R k (commutatorBound k)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hdc := three_mul_add_three_lt_commutatorBound hk_mod
    let α := quotCoeff hk2 q₁; let β := quotCoeff hk2 q₂
    JenningsQuot.coeff (3 * k + 3) hdc (q₁ * q₂) hk2 (le_commutatorBound k) =
      α (3 * k + 3) + β (3 * k + 3) +
        (∑ i ∈ Finset.Icc k (2 * k + 4), (i : R) * α i * β (3 * k + 4 - i)) +
        ((k + 1).choose 2 : R) * α (k + 1) * β (k + 2) ^ 2 +
        ((k + 3).choose 2 : R) * α (k + 3) * β (k + 1) ^ 2 +
        ((k + 5).choose 2 : R) * α (k + 5) * β k ^ 2 +
        ∑ t ∈ typeCTriples k (3 * k + 3), (t.1 * (t.1 - 1) : R) * α t.1 * β t.2.1 * β t.2.2 := by
  intro hk2 hdc α β
  rw [coeff_mul_master_eq hk (by omega) hdc q₁ q₂, ite_eq_left (by omega : 3 * k - 2 ≤ 3 * k + 3),
    show 3 * k + 3 - k + 1 = 2 * k + 4 by omega,
    show (3 * k + 3 - (3 * k - 2)) / 2 + 1 = 3 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    show 3 * k + 3 + 2 - 2 * (k + 0) = k + 5 by omega,
    show 3 * k + 3 + 2 - 2 * (k + 1) = k + 3 by omega,
    show 3 * k + 3 + 2 - 2 * (k + 2) = k + 1 by omega, add_zero]; ring

end Papers.arxiv_2407_14019
