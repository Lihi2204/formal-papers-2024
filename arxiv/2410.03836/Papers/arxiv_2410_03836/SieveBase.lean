module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03836.MainTheorems

/-!
# Base Sieve Inequality and Character Sum Helpers (Section 3, Theorem 3.5)

This module provides the foundational Cohen–Huczynska sieve inequality on `tripleCount` and the
shared character-sum helpers used to prove Theorem 3.5 (`\label{improved}`, lines 238–244) of
Takshak, Kapetanakis, and Sharma (`arXiv:2410.03836v1`).

## Main declarations

- `Papers.«arxiv-2410.03836».sum_nonZeroBivarSet_indicator_re`
- `Papers.«arxiv-2410.03836».sieve_tripleCount_lower_bound`
- `Papers.«arxiv-2410.03836».extMulChar_sum_denomNonZero_norm_le`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 3, lines 237–244):
- Cohen–Huczynska sieving setup for Theorem 3.5: `sieve_tripleCount_lower_bound`.
-/

public section

open Polynomial Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section SieveBase

variable {F : Type*} [Field F] [Fintype F]

private lemma isEFree_sub_iff
    {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    {x : F} (hx0 : x ≠ 0) :
    IsEFree (Fintype.card F - 1) x ↔
      IsEFree ℓ x ∧
        ∀ p ∈ (Fintype.card F - 1).primeFactors \ ℓ.primeFactors, IsEFree (ℓ * p) x := by
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hlp_dvd_of : ∀ p ∈ q1.primeFactors \ ℓ.primeFactors, ℓ * p ∣ q1 := by
    intro p hp
    simp only [Finset.mem_sdiff, Nat.mem_primeFactors] at hp
    have hcop : Nat.Coprime ℓ p := (hp.1.1.coprime_iff_not_dvd.mpr fun h ↦
      hp.2 ⟨hp.1.1, h, hℓ_pos.ne'⟩).symm
    exact hcop.mul_dvd_of_dvd_of_dvd hℓ_dvd hp.1.2.1
  constructor
  · intro hfree
    refine ⟨⟨hx0, hℓ_dvd, fun γ s hsl hs1 ↦ hfree.2.2 γ s (hsl.trans hℓ_dvd) hs1⟩, ?_⟩
    intro p hp
    have hlp_dvd := hlp_dvd_of p hp
    exact ⟨hx0, hlp_dvd, fun γ s hslp hs1 ↦ hfree.2.2 γ s (hslp.trans hlp_dvd) hs1⟩
  · rintro ⟨hfreeℓ, hfreep⟩
    refine ⟨hx0, dvd_refl q1, fun γ s hsq1 hs1 hpow ↦ ?_⟩
    obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs1.ne'
    have hpq1 : p ∣ q1 := hps.trans hsq1
    obtain ⟨k, rfl⟩ := hps
    have hpow_p : (γ ^ k) ^ p = x := by rw [← pow_mul, mul_comm k p, hpow]
    by_cases hpℓ : p ∣ ℓ
    · exact hfreeℓ.2.2 (γ ^ k) p hpℓ hp.one_lt hpow_p
    · have hp_mem : p ∈ q1.primeFactors \ ℓ.primeFactors := by
        simp only [Finset.mem_sdiff, Nat.mem_primeFactors, ne_eq]
        exact ⟨⟨hp, hpq1, hq1_pos.ne'⟩, fun h ↦ hpℓ h.2.1⟩
      exact (hfreep p hp_mem).2.2 (γ ^ k) p (dvd_mul_left p ℓ) hp.one_lt hpow_p

private lemma isRFFree_sub_iff
    {r ℓ' : ℕ} (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ'_pos : 0 < ℓ') (hℓ'_dvd : ℓ' ∣ (Fintype.card F - 1) / r)
    {x : F} (_hx0 : x ≠ 0) :
    IsRFFree ((Fintype.card F - 1) / r) r x ↔
      IsRFFree ℓ' r x ∧
        ∀ p ∈ ((Fintype.card F - 1) / r).primeFactors \ ℓ'.primeFactors,
          IsRFFree (ℓ' * p) r x := by
  set R₀ := (Fintype.card F - 1) / r
  have hR₀_pos : 0 < R₀ :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) hr_dvd) hr_pos
  have hlp_dvd_of : ∀ p ∈ R₀.primeFactors \ ℓ'.primeFactors, ℓ' * p ∣ R₀ := by
    intro p hp
    simp only [Finset.mem_sdiff, Nat.mem_primeFactors] at hp
    have hcop : Nat.Coprime ℓ' p := (hp.1.1.coprime_iff_not_dvd.mpr fun h ↦
      hp.2 ⟨hp.1.1, h, hℓ'_pos.ne'⟩).symm
    exact hcop.mul_dvd_of_dvd_of_dvd hℓ'_dvd hp.1.2.1
  constructor
  · intro hfree
    refine ⟨⟨hr_pos, hr_dvd, hℓ'_dvd, hfree.2.2.2.1,
      fun γ s hγ0 hsl' hs1 ↦ hfree.2.2.2.2 γ s hγ0 (hsl'.trans hℓ'_dvd) hs1⟩, ?_⟩
    intro p hp
    have hlp_dvd := hlp_dvd_of p hp
    exact ⟨hr_pos, hr_dvd, hlp_dvd, hfree.2.2.2.1,
      fun γ s hγ0 hslp hs1 ↦ hfree.2.2.2.2 γ s hγ0 (hslp.trans hlp_dvd) hs1⟩
  · rintro ⟨hfreeℓ', hfreep⟩
    refine ⟨hr_pos, hr_dvd, dvd_refl R₀, hfreeℓ'.2.2.2.1, fun γ s hγ0 hsR₀ hs1 hpow ↦ ?_⟩
    obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs1.ne'
    have hpR₀ : p ∣ R₀ := hps.trans hsR₀
    obtain ⟨k, rfl⟩ := hps
    have hpow_p : ((γ ^ k) ^ r) ^ p = x := by
      rw [← pow_mul, ← pow_mul, show k * (r * p) = r * (p * k) by ring, pow_mul, hpow]
    have hγk0 : γ ^ k ≠ 0 := pow_ne_zero k hγ0
    by_cases hpℓ' : p ∣ ℓ'
    · exact hfreeℓ'.2.2.2.2 (γ ^ k) p hγk0 hpℓ' hp.one_lt hpow_p
    · have hp_mem : p ∈ R₀.primeFactors \ ℓ'.primeFactors := by
        simp only [Finset.mem_sdiff, Nat.mem_primeFactors, ne_eq]
        exact ⟨⟨hp, hpR₀, hR₀_pos.ne'⟩, fun h ↦ hpℓ' h.2.1⟩
      exact (hfreep p hp_mem).2.2.2.2 (γ ^ k) p hγk0 (dvd_mul_left p ℓ') hp.one_lt hpow_p

/-- Real part of the character-indicator sum on `nonZeroBivarSet` equals the filtered count. -/
lemma sum_nonZeroBivarSet_indicator_re
    {r ℓ R : ℕ} (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ_dvd : ℓ ∣ Fintype.card F - 1) (hR_dvd : R ∣ (Fintype.card F - 1) / r)
    (f₁ f₂ : MvPolynomial (Fin 2) F) (α : F)
    [DecidablePred fun β : F ↦
      IsEFree ℓ β ∧ IsRFFree R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)] :
    (∑ β ∈ nonZeroBivarSet f₁ f₂ α,
      eFreeCharFun ℓ β *
        rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re =
    (((nonZeroBivarSet f₁ f₂ α).filter fun β : F ↦
      IsEFree ℓ β ∧ IsRFFree R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  simp only [mem_nonZeroBivarSet, eval_evalFirstBivar] at hβ
  rw [eFreeCharFun_eq_indicator hℓ_dvd hβ.1,
    rfFreeCharFun_eq_indicator hr_pos hr_dvd hR_dvd (div_ne_zero hβ.2.1 hβ.2.2)]
  by_cases h1 : IsEFree ℓ β <;>
    by_cases h2 : IsRFFree R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) <;>
    simp [h1, h2]

/-- The Cohen–Huczynska sieve inequality on `tripleCount`. -/
theorem sieve_tripleCount_lower_bound
    {r ℓ ℓ' : ℕ} (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hℓ'_pos : 0 < ℓ') (hℓ'_dvd : ℓ' ∣ (Fintype.card F - 1) / r)
    (f₁ f₂ : MvPolynomial (Fin 2) F) :
    let P₁ := (Fintype.card F - 1).primeFactors \ ℓ.primeFactors
    let P₂ := ((Fintype.card F - 1) / r).primeFactors \ ℓ'.primeFactors
    let δ : ℝ := 1 - (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
    δ * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) +
      (∑ p ∈ P₁, ((tripleCount r f₁ f₂ (ℓ * p) ℓ' : ℝ) -
        (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ))) +
      (∑ p ∈ P₂, ((tripleCount r f₁ f₂ ℓ (ℓ' * p) : ℝ) -
        (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ))) ≤
      (tripleCount r f₁ f₂ (Fintype.card F - 1) ((Fintype.card F - 1) / r) : ℝ) := by
  classical
  intro P₁ P₂ δ
  have halg :
      δ * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) +
        (∑ p ∈ P₁, ((tripleCount r f₁ f₂ (ℓ * p) ℓ' : ℝ) -
          (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ))) +
        (∑ p ∈ P₂, ((tripleCount r f₁ f₂ ℓ (ℓ' * p) : ℝ) -
          (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ))) =
      (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) -
        (∑ p ∈ P₁, ((tripleCount r f₁ f₂ ℓ ℓ' : ℝ) - (tripleCount r f₁ f₂ (ℓ * p) ℓ' : ℝ))) -
        (∑ p ∈ P₂, ((tripleCount r f₁ f₂ ℓ ℓ' : ℝ) - (tripleCount r f₁ f₂ ℓ (ℓ' * p) : ℝ))) := by
    simp only [Finset.sum_sub_distrib, sub_mul, one_mul, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, δ]
    ring
  rw [halg]
  have hswap1 :
      (∑ p ∈ P₁, ((tripleCount r f₁ f₂ ℓ ℓ' : ℝ) - (tripleCount r f₁ f₂ (ℓ * p) ℓ' : ℝ))) =
      ∑ α ∈ primSet F, ∑ β ∈ nonZeroBivarSet f₁ f₂ α,
        ∑ p ∈ P₁, ((if IsEFree ℓ β ∧
            IsRFFree ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) then (1 : ℝ) else 0) -
          (if IsEFree (ℓ * p) β ∧
            IsRFFree ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) then 1 else 0)) := by
    simp only [tripleCount_eq_sum_card_nonZeroBivarSet, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hswap2 :
      (∑ p ∈ P₂, ((tripleCount r f₁ f₂ ℓ ℓ' : ℝ) - (tripleCount r f₁ f₂ ℓ (ℓ' * p) : ℝ))) =
      ∑ α ∈ primSet F, ∑ β ∈ nonZeroBivarSet f₁ f₂ α,
        ∑ p ∈ P₂, ((if IsEFree ℓ β ∧
            IsRFFree ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) then (1 : ℝ) else 0) -
          (if IsEFree ℓ β ∧
            IsRFFree (ℓ' * p) r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)
            then 1 else 0)) := by
    simp only [tripleCount_eq_sum_card_nonZeroBivarSet, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap1, hswap2]
  simp only [tripleCount_eq_sum_card_nonZeroBivarSet, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  simp only [mem_nonZeroBivarSet, eval_evalFirstBivar] at hβ
  set z := evalBivarPoint α β f₁ / evalBivarPoint α β f₂
  have hz0 : z ≠ 0 := div_ne_zero hβ.2.1 hβ.2.2
  have hiff1 := isEFree_sub_iff (F := F) hℓ_pos hℓ_dvd hβ.1
  have hiff2 := isRFFree_sub_iff (F := F) hr_pos hr_dvd hℓ'_pos hℓ'_dvd hz0
  let s1 : ℝ := ∑ p ∈ P₁, ((if IsEFree ℓ β ∧ IsRFFree ℓ' r z then (1 : ℝ) else 0) -
      (if IsEFree (ℓ * p) β ∧ IsRFFree ℓ' r z then 1 else 0))
  let s2 : ℝ := ∑ p ∈ P₂, ((if IsEFree ℓ β ∧ IsRFFree ℓ' r z then (1 : ℝ) else 0) -
      (if IsEFree ℓ β ∧ IsRFFree (ℓ' * p) r z then 1 else 0))
  change (if IsEFree ℓ β ∧ IsRFFree ℓ' r z then (1 : ℝ) else 0) - s1 - s2 ≤
    if IsEFree (Fintype.card F - 1) β ∧ IsRFFree ((Fintype.card F - 1) / r) r z then 1 else 0
  by_cases hbase : IsEFree ℓ β ∧ IsRFFree ℓ' r z
  · by_cases hall : IsEFree (Fintype.card F - 1) β ∧
        IsRFFree ((Fintype.card F - 1) / r) r z
    · have hp1_all : ∀ p ∈ P₁, IsEFree (ℓ * p) β := (hiff1.mp hall.1).2
      have hp2_all : ∀ p ∈ P₂, IsRFFree (ℓ' * p) r z := (hiff2.mp hall.2).2
      have hs1 : s1 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by simp [hbase, hp1_all p hp]
      have hs2 : s2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by simp [hbase, hp2_all p hp]
      simp [hbase, hall, hs1, hs2]
    · have hex : (∃ p ∈ P₁, ¬ IsEFree (ℓ * p) β) ∨ (∃ p ∈ P₂, ¬ IsRFFree (ℓ' * p) r z) := by
        by_contra hnone
        push Not at hnone
        exact hall ⟨hiff1.mpr ⟨hbase.1, hnone.1⟩, hiff2.mpr ⟨hbase.2, hnone.2⟩⟩
      have hs1_nonneg : 0 ≤ s1 :=
        Finset.sum_nonneg fun p _ ↦ by split_ifs <;> norm_num
      have hs2_nonneg : 0 ≤ s2 :=
        Finset.sum_nonneg fun p _ ↦ by split_ifs <;> norm_num
      simp only [hbase, and_self, ↓reduceIte, hall]
      rcases hex with ⟨p, hp, hnp⟩ | ⟨p, hp, hnp⟩
      · have hs1_ge1 : (1 : ℝ) ≤ s1 := by
          calc (1 : ℝ) = (if IsEFree ℓ β ∧ IsRFFree ℓ' r z then (1 : ℝ) else 0) -
                (if IsEFree (ℓ * p) β ∧ IsRFFree ℓ' r z then 1 else 0) := by simp [hbase, hnp]
            _ ≤ s1 := Finset.single_le_sum
                (f := fun q ↦ (if IsEFree ℓ β ∧ IsRFFree ℓ' r z then (1 : ℝ) else 0) -
                  (if IsEFree (ℓ * q) β ∧ IsRFFree ℓ' r z then 1 else 0))
                (fun q _ ↦ by split_ifs <;> norm_num) hp
        linarith
      · have hs2_ge1 : (1 : ℝ) ≤ s2 := by
          calc (1 : ℝ) = (if IsEFree ℓ β ∧ IsRFFree ℓ' r z then (1 : ℝ) else 0) -
                (if IsEFree ℓ β ∧ IsRFFree (ℓ' * p) r z then 1 else 0) := by simp [hbase, hnp]
            _ ≤ s2 := Finset.single_le_sum
                (f := fun q ↦ (if IsEFree ℓ β ∧ IsRFFree ℓ' r z then (1 : ℝ) else 0) -
                  (if IsEFree ℓ β ∧ IsRFFree (ℓ' * q) r z then 1 else 0))
                (fun q _ ↦ by split_ifs <;> norm_num) hp
        linarith
  · have hnot_all : ¬ (IsEFree (Fintype.card F - 1) β ∧
        IsRFFree ((Fintype.card F - 1) / r) r z) := fun hall ↦
      hbase ⟨(hiff1.mp hall.1).1, (hiff2.mp hall.2).1⟩
    have hs1 : s1 = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hnotp : ¬ (IsEFree (ℓ * p) β ∧ IsRFFree ℓ' r z) := fun hp ↦
          hbase ⟨⟨hβ.1, hℓ_dvd, fun γ s hsl hs1 ↦ hp.1.2.2 γ s (hsl.trans (dvd_mul_right ℓ p)) hs1⟩,
            hp.2⟩
        simp [hbase, hnotp]
    have hs2 : s2 = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hnotp : ¬ (IsEFree ℓ β ∧ IsRFFree (ℓ' * p) r z) := fun hp ↦
          hbase ⟨hp.1, ⟨hr_pos, hr_dvd, hℓ'_dvd, hp.2.2.2.2.1, fun γ s hγ0 hsl' hs1 ↦
            hp.2.2.2.2.2 γ s hγ0 (hsl'.trans (dvd_mul_right ℓ' p)) hs1⟩⟩
        simp [hbase, hnotp]
    simp [hbase, hnot_all, hs1, hs2]

/-- Bound on the sum of a nontrivial extended multiplicative character over the non-roots of a
nonzero polynomial `P₂`. -/
lemma extMulChar_sum_denomNonZero_norm_le [DecidableEq F]
    (P₂ : Polynomial F) (hP₂ : P₂ ≠ 0) {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ‖∑ β : F with Polynomial.eval β P₂ ≠ 0, extMulChar χ β‖ ≤ (P₂.natDegree : ℝ) := by
  have huniv : (∑ β : F, extMulChar χ β) = 0 := by
    have hcongr : (∑ β : F, extMulChar χ β) = ∑ β : F, χ β :=
      Finset.sum_congr rfl fun β _ ↦ by
        by_cases hβ : β = 0
        · rw [hβ, extMulChar_zero_of_ne_one hχ, MulChar.map_zero]
        · exact extMulChar_apply_of_ne_zero χ hβ
    rw [hcongr]
    exact χ.sum_eq_zero_of_ne_one hχ
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun β : F ↦ Polynomial.eval β P₂ ≠ 0) (f := fun β : F ↦ extMulChar χ β)
  simp only [not_not] at hsplit
  have heq_neg : (∑ β : F with Polynomial.eval β P₂ ≠ 0, extMulChar χ β) =
      -(∑ β : F with Polynomial.eval β P₂ = 0, extMulChar χ β) :=
    eq_neg_of_add_eq_zero_left (hsplit.trans huniv)
  rw [heq_neg, norm_neg]
  set Z := Finset.univ.filter fun β : F ↦ Polynomial.eval β P₂ = 0
  have hZ_card : Z.card ≤ P₂.natDegree := by
    have hsub : Z.val ⊆ P₂.roots := fun β hβ ↦ by
      rw [Finset.mem_val, Finset.mem_filter] at hβ
      exact (Polynomial.mem_roots hP₂).mpr hβ.2
    exact (Multiset.card_le_card ((Multiset.le_iff_subset Z.nodup).mpr hsub)).trans
      (Polynomial.card_roots' P₂)
  calc ‖∑ β ∈ Z, extMulChar χ β‖
      ≤ ∑ β ∈ Z, ‖extMulChar χ β‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Z, (1 : ℝ) := Finset.sum_le_sum fun β _ ↦ by
        by_cases hβ0 : β = 0
        · rw [hβ0, extMulChar_zero_of_ne_one hχ, norm_zero]; exact zero_le_one
        · rw [extMulChar_apply_of_ne_zero χ hβ0]
          have hpow : (χ β) ^ (Fintype.card F - 1) = 1 := by
            rw [← map_pow]
            have hu := pow_card_eq_one (x := Units.mk0 β hβ0)
            rw [Fintype.card_units] at hu
            have hβ_pow : β ^ (Fintype.card F - 1) = 1 := by
              simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
            rw [hβ_pow, map_one]
          exact le_of_eq (Complex.norm_eq_one_of_pow_eq_one hpow
            (Nat.sub_pos_of_lt Fintype.one_lt_card).ne')
    _ = (Z.card : ℝ) := by simp
    _ ≤ (P₂.natDegree : ℝ) := Nat.cast_le.mpr hZ_card

end SieveBase

end Papers.arxiv_2410_03836
