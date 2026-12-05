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

public import Papers.arxiv_2410_03836.SieveBase

/-!
# Second Sieve Difference Bound (Section 3, Theorem 3.5)

This module proves `sieve_diff2_re_lower_bound`, bounding from below the sieve difference
$N_f(\ell, \ell' p) - (1 - 1/p) N_f(\ell, \ell')$ in the Cohen–Huczynska sieving argument
for Theorem 3.5 (`\label{improved}`, lines 238–244) of Takshak, Kapetanakis, and Sharma
(`arXiv:2410.03836v1`).

## Main declarations

- `Papers.«arxiv-2410.03836».sieve_diff2_re_lower_bound`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 3, lines 237–244):
- Second prime-extension difference bound for Theorem 3.5: `sieve_diff2_re_lower_bound`.
-/

public section

open Polynomial Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section SieveDiff2

variable {F : Type*} [Field F] [Fintype F]

/-- Lower bound on the sieve difference $N_f(\ell, \ell' p) - (1 - 1/p) N_f(\ell, \ell')$ when
extending $\ell'$ by a prime $p \mid (q - 1)/r$ with $p \nmid \ell'$. -/
lemma sieve_diff2_re_lower_bound
    (hq : 2 < Fintype.card F) {r d ℓ ℓ' p : ℕ}
    (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hℓ'_pos : 0 < ℓ') (hℓ'_dvd : ℓ' ∣ (Fintype.card F - 1) / r)
    (hp : p ∈ ((Fintype.card F - 1) / r).primeFactors \ ℓ'.primeFactors)
    {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hdeg : f₁.totalDegree + f₂.totalDegree = d)
    (hdenom_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0)
    (hnonmon : ∀ α : F, IsPrimitive α →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalFirstBivar α f₁) /
            algebraMap F[X] (RatFunc F) (evalFirstBivar α f₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s) :
    -(Nat.totient (Fintype.card F - 1) : ℝ) *
      (((totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)) * (1 - 1 / (p : ℝ))) *
      (((squarefreeDivisorCount ℓ : ℝ) - 1) *
        ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt (Fintype.card F) +
        (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) *
          (if d = 1 then 1 else (d : ℝ) * Real.sqrt (Fintype.card F)) +
        (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) ≤
      (tripleCount r f₁ f₂ ℓ (ℓ' * p) : ℝ) -
        (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
  classical
  set q := Fintype.card F
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hp_not_ℓ' : p ∉ ℓ'.primeFactors := (Finset.mem_sdiff.mp hp).2
  have hp_mem_R₀ : p ∈ (q1 / r).primeFactors := (Finset.mem_sdiff.mp hp).1
  obtain ⟨hp_prime, hp_dvd_R₀, _⟩ := Nat.mem_primeFactors.mp hp_mem_R₀
  have hndvd_ℓ' : ¬ p ∣ ℓ' :=
    fun h ↦ hp_not_ℓ' (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hℓ'_pos.ne'⟩)
  have hcop_ℓ'p : Nat.Coprime ℓ' p := (hp_prime.coprime_iff_not_dvd.mpr hndvd_ℓ').symm
  have hℓ'p_pos : 0 < ℓ' * p := Nat.mul_pos hℓ'_pos hp_prime.pos
  have hℓ'p_dvd : ℓ' * p ∣ q1 / r := hcop_ℓ'p.mul_dvd_of_dvd_of_dvd hℓ'_dvd hp_dvd_R₀
  have hℓ'r_dvd : ℓ' * r ∣ q1 := by
    obtain ⟨k, hk⟩ := hℓ'_dvd
    refine ⟨k, ?_⟩
    calc q1 = (q1 / r) * r := (Nat.div_mul_cancel hr_dvd).symm
      _ = (ℓ' * k) * r := by rw [hk]
      _ = ℓ' * r * k := by ring
  have hℓ'pr_dvd : ℓ' * p * r ∣ q1 := by
    obtain ⟨k, hk⟩ := hℓ'p_dvd
    refine ⟨k, ?_⟩
    calc q1 = (q1 / r) * r := (Nat.div_mul_cancel hr_dvd).symm
      _ = (ℓ' * p * k) * r := by rw [hk]
      _ = ℓ' * p * r * k := by ring
  obtain ⟨_, hP_props⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom_ne hnonmon
  set primF := primSet F
  have hprimF_card : primF.card = Nat.totient q1 := card_primSet
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have h1p_pos : 0 < 1 - 1 / (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    rw [sub_pos, div_lt_one hp_pos_r]; linarith
  have htr_p : (totientRatio p : ℝ) = 1 - 1 / (p : ℝ) := by
    rw [totientRatio_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      Nat.totient_prime hp_prime]
    push_cast [Nat.cast_sub hp_prime.one_lt.le]
    field_simp [hp_pos_r.ne']
  have htr_ℓ'p : (totientRatio (ℓ' * p) : ℝ) = (totientRatio ℓ' : ℝ) * (1 - 1 / (p : ℝ)) := by
    have hmul : totientRatio (ℓ' * p) = totientRatio ℓ' * totientRatio p :=
      totientRatio_mul_of_coprime hcop_ℓ'p
    rw [← htr_p]; exact_mod_cast hmul
  set pref : ℝ := (totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)
  have hpref_pos : 0 < pref :=
    div_pos (mul_pos (by exact_mod_cast totientRatio_pos hℓ_pos)
      (by exact_mod_cast totientRatio_pos hℓ'_pos)) (Nat.cast_pos.mpr hr_pos)
  have hbdry_diff :
      (charSumOnDenom r f₁ f₂ ℓ (ℓ' * p) -
          ((1 - 1 / (p : ℝ) : ℝ) : ℂ) * charSumOnDenom r f₁ f₂ ℓ ℓ').re -
        (Nat.totient q1 : ℝ) * ((1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ)) ≤
      (tripleCount r f₁ f₂ ℓ (ℓ' * p) : ℝ) -
        (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
    rw [Complex.sub_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [charSumOnDenom_eq_sum_indicator, charSumOnDenom_eq_sum_indicator,
      tripleCount_eq_sum_card_nonZeroBivarSet, tripleCount_eq_sum_card_nonZeroBivarSet,
      Nat.cast_sum, Nat.cast_sum, Complex.re_sum, Complex.re_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hcard_p : (primF.card : ℝ) = (Nat.totient q1 : ℝ) := by exact_mod_cast hprimF_card
    rw [← hcard_p, show (primF.card : ℝ) * ((1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ)) =
        ∑ _ ∈ primF, ((1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ)) by
          rw [Finset.sum_const, nsmul_eq_mul],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hα_prim : IsPrimitive α := mem_primSet.mp hα
    have hsub : nonZeroBivarSet f₁ f₂ α ⊆ denomNonZeroSet f₂ α := fun β hβ ↦
      mem_denomNonZeroSet.mpr (mem_nonZeroBivarSet.mp hβ).2.2
    rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Complex.add_re, Complex.add_re,
      sum_nonZeroBivarSet_indicator_re hr_pos hr_dvd hℓ_dvd hℓ'p_dvd,
      sum_nonZeroBivarSet_indicator_re hr_pos hr_dvd hℓ_dvd hℓ'_dvd]
    let B := denomNonZeroSet f₂ α \ nonZeroBivarSet f₁ f₂ α
    let B0 := B.filter (· = (0 : F))
    have hbdry_eq_B0 :
        (∑ β ∈ B, (eFreeCharFun ℓ β *
            rfFreeCharFun (ℓ' * p) r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re) -
          (1 - 1 / (p : ℝ)) *
          (∑ β ∈ B, (eFreeCharFun ℓ β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re) ≤
        (1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hB_sub : ∀ β ∈ B, β ∉ B0 →
          (eFreeCharFun ℓ β *
            rfFreeCharFun (ℓ' * p) r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re -
          (1 - 1 / (p : ℝ)) * (eFreeCharFun ℓ β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re = 0 := by
        intro β hβ_B hnotB0
        have hβ := hβ_B
        simp only [B, mem_denomNonZeroSet, mem_nonZeroBivarSet, Finset.mem_sdiff,
          not_and_or, not_not] at hβ
        have hβ_ne0 : β ≠ 0 := fun h0 ↦ hnotB0 (Finset.mem_filter.mpr ⟨hβ_B, h0⟩)
        have hP1β0 : Polynomial.eval β (evalFirstBivar α f₁) = 0 := by
          rcases hβ.2 with h0 | h1 | h2
          · exact absurd h0 hβ_ne0
          · exact h1
          · exact absurd h2 hβ.1
        rw [Complex.mul_re, Complex.mul_re, eFreeCharFun_im_eq_zero hℓ_pos hℓ_dvd,
          rfFreeCharFun_im_eq_zero hℓ'p_pos hr_pos hr_dvd hℓ'p_dvd,
          rfFreeCharFun_im_eq_zero hℓ'_pos hr_pos hr_dvd hℓ'_dvd]
        simp only [mul_zero, sub_zero, ← eval_evalFirstBivar α β f₁, hP1β0, zero_div,
          rfFreeCharFun_zero hℓ'p_pos hr_pos, rfFreeCharFun_zero hℓ'_pos hr_pos]
        have hre1 : ((totientRatio (ℓ' * p) : ℂ) / (r : ℂ)).re =
            (totientRatio (ℓ' * p) : ℝ) / (r : ℝ) := by
          rw [show ((totientRatio (ℓ' * p) : ℂ) / (r : ℂ)) =
            (((totientRatio (ℓ' * p) : ℝ) / (r : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        have hre2 : ((totientRatio ℓ' : ℂ) / (r : ℂ)).re =
            (totientRatio ℓ' : ℝ) / (r : ℝ) := by
          rw [show ((totientRatio ℓ' : ℂ) / (r : ℂ)) =
            (((totientRatio ℓ' : ℝ) / (r : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        rw [hre1, hre2, htr_ℓ'p]
        ring
      rw [← Finset.sum_subset (Finset.filter_subset _ B) hB_sub]
      have hB0_sub : B0 ⊆ ({0} : Finset F) := fun β hβ ↦ by
        simp only [B0, Finset.mem_filter] at hβ; simp [hβ.2]
      have hterm0_le :
          (eFreeCharFun ℓ (0 : F) *
            rfFreeCharFun (ℓ' * p) r
              (evalBivarPoint α (0 : F) f₁ / evalBivarPoint α (0 : F) f₂)).re -
          (1 - 1 / (p : ℝ)) * (eFreeCharFun ℓ (0 : F) *
            rfFreeCharFun ℓ' r (evalBivarPoint α (0 : F) f₁ / evalBivarPoint α (0 : F) f₂)).re ≤
          (1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ) := by
        rw [Complex.mul_re, Complex.mul_re, eFreeCharFun_im_eq_zero hℓ_pos hℓ_dvd,
          rfFreeCharFun_im_eq_zero hℓ'p_pos hr_pos hr_dvd hℓ'p_dvd,
          rfFreeCharFun_im_eq_zero hℓ'_pos hr_pos hr_dvd hℓ'_dvd]
        simp only [mul_zero, sub_zero, eFreeCharFun_zero hℓ_pos, Complex.ratCast_re]
        set z0 := evalBivarPoint α (0 : F) f₁ / evalBivarPoint α (0 : F) f₂
        have htl_pos : 0 ≤ (totientRatio ℓ : ℝ) := by exact_mod_cast (totientRatio_pos hℓ_pos).le
        by_cases hz0_eq : z0 = 0
        · rw [hz0_eq, rfFreeCharFun_zero hℓ'p_pos hr_pos, rfFreeCharFun_zero hℓ'_pos hr_pos]
          have hre1 : ((totientRatio (ℓ' * p) : ℂ) / (r : ℂ)).re =
              (totientRatio (ℓ' * p) : ℝ) / (r : ℝ) := by
            rw [show ((totientRatio (ℓ' * p) : ℂ) / (r : ℂ)) =
                  (((totientRatio (ℓ' * p) : ℝ) / (r : ℝ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.ofReal_re]
          have hre2 : ((totientRatio ℓ' : ℂ) / (r : ℂ)).re =
              (totientRatio ℓ' : ℝ) / (r : ℝ) := by
            rw [show ((totientRatio ℓ' : ℂ) / (r : ℂ)) =
              (((totientRatio ℓ' : ℝ) / (r : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
          rw [hre1, hre2, htr_ℓ'p]
          have : (totientRatio ℓ : ℝ) * ((totientRatio ℓ' : ℝ) * (1 - 1 / (p : ℝ)) / (r : ℝ)) -
              (1 - 1 / (p : ℝ)) *
                ((totientRatio ℓ : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) = 0 := by
            ring
          rw [this]
          positivity
        · rw [rfFreeCharFun_eq_indicator hr_pos hr_dvd hℓ'p_dvd hz0_eq,
            rfFreeCharFun_eq_indicator hr_pos hr_dvd hℓ'_dvd hz0_eq]
          by_cases hflp : IsRFFree (ℓ' * p) r z0
          · have hfl : IsRFFree ℓ' r z0 :=
              ⟨hr_pos, hr_dvd, hℓ'_dvd, hflp.2.2.2.1, fun γ s hγ0 hsℓ' hs1 ↦
                hflp.2.2.2.2 γ s hγ0 (hsℓ'.trans (dvd_mul_right ℓ' p)) hs1⟩
            simp only [hflp, hfl, ↓reduceIte, Complex.one_re, mul_one]
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
            have hinv_p : 1 / (p : ℝ) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one (by norm_num) hp2
            calc (totientRatio ℓ : ℝ) - (1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ)
                = (1 / (p : ℝ)) * (totientRatio ℓ : ℝ) := by ring
              _ ≤ (1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) htl_pos
          · simp only [hflp, ↓reduceIte, Complex.zero_re, mul_zero, zero_sub]
            split_ifs
            · simp only [Complex.one_re, mul_one]
              linarith [mul_nonneg h1p_pos.le htl_pos]
            · simp only [Complex.zero_re, mul_zero, neg_zero]
              exact mul_nonneg h1p_pos.le htl_pos
      change ∑ β ∈ B0, ((eFreeCharFun ℓ β *
            rfFreeCharFun (ℓ' * p) r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re -
          (1 - 1 / (p : ℝ)) * (eFreeCharFun ℓ β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re) ≤ _
      by_cases h0_mem : (0 : F) ∈ B0
      · have hB0_eq : B0 = {0} :=
          Finset.Subset.antisymm hB0_sub (Finset.singleton_subset_iff.mpr h0_mem)
        rw [hB0_eq, Finset.sum_singleton]
        exact hterm0_le
      · have hB0_empty : B0 = ∅ := Finset.eq_empty_of_forall_notMem fun β hβ ↦
          h0_mem (Finset.mem_singleton.mp (hB0_sub hβ) ▸ hβ)
        rw [hB0_empty, Finset.sum_empty]
        exact mul_nonneg h1p_pos.le (by exact_mod_cast (totientRatio_pos hℓ_pos).le)
    rw [Complex.re_sum, Complex.re_sum]
    linarith
  let term := fun (d₁ d₂ : ℕ) ↦
    ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
    ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
      (Nat.totient (partCoprime d₂ r) : ℂ)) *
    ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
      ∑ α ∈ primF, ∑ β ∈ denomNonZeroSet f₂ α,
        extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)
  have hdiv_sub : (ℓ' * r).divisors ⊆ (ℓ' * p * r).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos hℓ'p_pos hr_pos).ne' ⟨p, by ring⟩
  have hchar_diff_eq :
      charSumOnDenom r f₁ f₂ ℓ (ℓ' * p) -
        ((1 - 1 / (p : ℝ) : ℝ) : ℂ) * charSumOnDenom r f₁ f₂ ℓ ℓ' =
      ((pref * (1 - 1 / (p : ℝ)) : ℝ) : ℂ) *
        ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term d₁ d₂ := by
    rw [charSumOnDenom_def, charSumOnDenom_def]
    have hpref_lp : ((totientRatio ℓ : ℂ) * (totientRatio (ℓ' * p) : ℂ) / (r : ℂ)) =
        ((pref * (1 - 1 / (p : ℝ)) : ℝ) : ℂ) := by
      have h : (totientRatio ℓ : ℝ) * (totientRatio (ℓ' * p) : ℝ) / (r : ℝ) =
          pref * (1 - 1 / (p : ℝ)) := by
        dsimp only [pref]; rw [htr_ℓ'p]; ring
      exact_mod_cast h
    have hpref_l : ((1 - 1 / (p : ℝ) : ℝ) : ℂ) *
        ((totientRatio ℓ : ℂ) * (totientRatio ℓ' : ℂ) / (r : ℂ)) =
        ((pref * (1 - 1 / (p : ℝ)) : ℝ) : ℂ) := by
      have h : (1 - 1 / (p : ℝ)) * ((totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)) =
          pref * (1 - 1 / (p : ℝ)) := by
        dsimp only [pref]; ring
      exact_mod_cast h
    change ((totientRatio ℓ : ℂ) * (totientRatio (ℓ' * p) : ℂ) / (r : ℂ)) *
        ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ' * p * r).divisors, term d₁ d₂ -
      ((1 - 1 / (p : ℝ) : ℝ) : ℂ) *
        (((totientRatio ℓ : ℂ) * (totientRatio ℓ' : ℂ) / (r : ℂ)) *
          ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ' * r).divisors, term d₁ d₂) = _
    rw [hpref_lp, ← mul_assoc, hpref_l, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [← Finset.sum_sdiff hdiv_sub]
    ring
  set c₁ : ℝ := if d = 1 then 1 else (d : ℝ) * Real.sqrt q
  have hc₁_nn : 0 ≤ c₁ := by dsimp only [c₁]; split_ifs <;> positivity
  have h1_mem_ℓ : (1 : ℕ) ∈ ℓ.divisors := Nat.one_mem_divisors.mpr hℓ_pos.ne'
  have h1_mem_ℓ'r : (1 : ℕ) ∈ (ℓ' * r).divisors :=
    Nat.one_mem_divisors.mpr (Nat.mul_pos hℓ'_pos hr_pos).ne'
  have hsum_sdiff_W2 :
      (∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors,
        (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
          (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) =
      (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) := by
    have hadd := Finset.sum_sdiff (s₁ := (ℓ' * r).divisors) (s₂ := (ℓ' * p * r).divisors)
      (f := fun d₂ ↦ (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
        (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) hdiv_sub
    rw [sum_abs_moebius_div_totient_mul_totient_mul_eq (ℓ' * p) r hℓ'p_pos hr_pos,
      sum_abs_moebius_div_totient_mul_totient_mul_eq ℓ' r hℓ'_pos hr_pos] at hadd
    have hpf : (ℓ' * p).primeFactors = insert p ℓ'.primeFactors := by
      rw [Nat.primeFactors_mul hℓ'_pos.ne' hp_prime.ne_zero, hp_prime.primeFactors]
      ext q'; simp
    have hW_lp : squarefreeDivisorCount (ℓ' * p) = 2 * squarefreeDivisorCount ℓ' := by
      rw [squarefreeDivisorCount_def, squarefreeDivisorCount_def, hpf,
        Finset.card_insert_of_notMem hp_not_ℓ', pow_succ']
    have hW_lp_r : (squarefreeDivisorCount (ℓ' * p) : ℝ) =
        2 * (squarefreeDivisorCount ℓ' : ℝ) := by exact_mod_cast hW_lp
    rw [hW_lp_r] at hadd
    linarith
  have hnorm_tail :
      ‖∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term d₁ d₂‖ ≤
      (Nat.totient q1 : ℝ) *
        (((squarefreeDivisorCount ℓ : ℝ) - 1) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q +
          (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁) := by
    have hterm_d1_eq1 : ∀ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors,
        ‖term 1 d₂‖ ≤
          (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
            (Nat.totient (partCoprime d₂ r) : ℝ)) *
          (Nat.totient d₂ : ℝ) * ((Nat.totient q1 : ℝ) * c₁) := by
      intro d₂ hd₂
      have hd₂_ne1 : d₂ ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hd₂).2 (h1 ▸ h1_mem_ℓ'r)
      dsimp only [term]
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one,
        Nat.cast_one, div_one, one_mul, mulCharsOfOrder_one, Finset.sum_singleton, extMulChar_one]
      rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
      have hsingle1 : ∀ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∀ α ∈ primF,
          ‖∑ β ∈ denomNonZeroSet f₂ α,
            extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤ c₁ := by
        intro χ₂ hχ₂ α hα
        have hα_prim : IsPrimitive α := mem_primSet.mp hα
        obtain ⟨hP10, hP20, hdeg_le⟩ := hP_props α hα_prim
        have hχ₂_ne1 : χ₂ ≠ 1 := fun h1 ↦ by
          subst h1
          simp only [mem_mulCharsOfOrder, orderOf_one] at hχ₂
          exact hd₂_ne1 hχ₂.symm
        by_cases hd1 : d = 1
        · simp only [c₁, hd1, ↓reduceIte]
          have hdeg_eq1 : (evalFirstBivar α f₁).natDegree +
              (evalFirstBivar α f₂).natDegree = 1 := by
            have h0 : (evalFirstBivar α f₁).natDegree +
                (evalFirstBivar α f₂).natDegree ≠ 0 := by
              intro h0
              have hd10 : (evalFirstBivar α f₁).natDegree = 0 := by omega
              have hd20 : (evalFirstBivar α f₂).natDegree = 0 := by omega
              obtain ⟨a₁, ha₁⟩ := Polynomial.natDegree_eq_zero.mp hd10
              obtain ⟨a₂, ha₂⟩ := Polynomial.natDegree_eq_zero.mp hd20
              have ha₁0 : a₁ ≠ 0 := fun h ↦ hP10 (by rw [← ha₁, h, Polynomial.C_0])
              have ha₂0 : a₂ ≠ 0 := fun h ↦ hP20 (by rw [← ha₂, h, Polynomial.C_0])
              apply hnonmon α hα_prim q1 (dvd_refl q1) (by omega)
                (Units.mk0 (a₁ / a₂) (div_ne_zero ha₁0 ha₂0)) 0 1
              rw [← ha₁, ← ha₂, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
                pow_zero, one_pow, mul_one, mul_one]
              exact (map_div₀ RatFunc.C a₁ a₂).symm
            omega
          have hsum_rw : (∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) =
              ∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
                extMulChar χ₂
                  (Polynomial.eval β (evalFirstBivar α f₁) /
                    Polynomial.eval β (evalFirstBivar α f₂)) := by
            rw [denomNonZeroSet_eq_filter]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            simp only [eval_evalFirstBivar]
          rw [hsum_rw]
          exact mobius_ratFunc_sum_norm_le hP10 hP20 hdeg_eq1 (hnonmon α hα_prim) hχ₂_ne1
        · simp only [c₁, hd1, ↓reduceIte]
          have hsum_rw : (∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) =
              ∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
                extMulChar (1 : MulChar F ℂ) β *
                  extMulChar χ₂
                    (Polynomial.eval β (evalFirstBivar α f₁) /
                      Polynomial.eval β (evalFirstBivar α f₂)) := by
            rw [denomNonZeroSet_eq_filter]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            simp only [extMulChar_one, one_mul, eval_evalFirstBivar]
          rw [hsum_rw]
          calc ‖∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
                extMulChar (1 : MulChar F ℂ) β *
                  extMulChar χ₂
                    (Polynomial.eval β (evalFirstBivar α f₁) /
                      Polynomial.eval β (evalFirstBivar α f₂))‖
              ≤ (((evalFirstBivar α f₁).natDegree +
                  (evalFirstBivar α f₂).natDegree : ℕ) : ℝ) * Real.sqrt q :=
                norm_sum_extMulChar_pair_le _ _ hP10 hP20 (hnonmon α hα_prim) 1 χ₂
                  (fun h ↦ hχ₂_ne1 h.2)
            _ ≤ (d : ℝ) * Real.sqrt q :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_le) (Real.sqrt_nonneg _)
      have hsum_χ : ‖∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∑ α ∈ primF,
          ∑ β ∈ denomNonZeroSet f₂ α,
            extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤
          (Nat.totient d₂ : ℝ) * ((Nat.totient q1 : ℝ) * c₁) := by
        calc ‖∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∑ α ∈ primF,
              ∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖
            ≤ ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∑ α ∈ primF,
                ‖∑ β ∈ denomNonZeroSet f₂ α,
                  extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ ≤ ∑ _ ∈ mulCharsOfOrder (F := F) d₂, ∑ _ ∈ primF, c₁ :=
              Finset.sum_le_sum fun χ₂ hχ₂ ↦ Finset.sum_le_sum fun α hα ↦ hsingle1 χ₂ hχ₂ α hα
          _ = (Nat.totient d₂ : ℝ) * ((Nat.totient q1 : ℝ) * c₁) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hprimF_card,
                card_mulCharsOfOrder_eq_totient
                  ((Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp hd₂).1).trans hℓ'pr_dvd)]
      calc (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) *
            ‖∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∑ α ∈ primF,
              ∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖
          ≤ (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) *
              ((Nat.totient d₂ : ℝ) * ((Nat.totient q1 : ℝ) * c₁)) :=
            mul_le_mul_of_nonneg_left hsum_χ (by positivity)
        _ = _ := by ring
    have hterm_norm : ∀ d₁ ∈ ℓ.divisors.erase 1,
        ∀ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors,
        ‖term d₁ d₂‖ ≤
          (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
          (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
            (Nat.totient (partCoprime d₂ r) : ℝ)) *
          ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
            ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q))) := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁_mem : d₁ ∈ ℓ.divisors := Finset.mem_of_mem_erase hd₁
      have hd₂_ne1 : d₂ ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hd₂).2 (h1 ▸ h1_mem_ℓ'r)
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_intCast, Complex.norm_intCast,
        Complex.norm_natCast, Complex.norm_natCast]
      have hsingle : ∀ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∀ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
          ∀ α ∈ primF,
            ‖∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤
              (d : ℝ) * Real.sqrt q := by
        intro χ₁ _ χ₂ hχ₂ α hα
        have hα_prim : IsPrimitive α := mem_primSet.mp hα
        obtain ⟨hP10, hP20, hdeg_le⟩ := hP_props α hα_prim
        have hne1 : ¬ (χ₁ = 1 ∧ χ₂ = 1) := by
          rintro ⟨_, rfl⟩
          simp only [mem_mulCharsOfOrder, orderOf_one] at hχ₂
          exact hd₂_ne1 hχ₂.symm
        have hsum_rw : (∑ β ∈ denomNonZeroSet f₂ α,
            extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) =
            ∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
              extMulChar χ₁ β *
                extMulChar χ₂
                  (Polynomial.eval β (evalFirstBivar α f₁) /
                    Polynomial.eval β (evalFirstBivar α f₂)) := by
          rw [denomNonZeroSet_eq_filter]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [eval_evalFirstBivar]
        rw [hsum_rw]
        calc ‖∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
              extMulChar χ₁ β *
                extMulChar χ₂
                  (Polynomial.eval β (evalFirstBivar α f₁) /
                    Polynomial.eval β (evalFirstBivar α f₂))‖
            ≤ (((evalFirstBivar α f₁).natDegree + (evalFirstBivar α f₂).natDegree : ℕ) : ℝ) *
                Real.sqrt q :=
              norm_sum_extMulChar_pair_le _ _ hP10 hP20 (hnonmon α hα_prim) χ₁ χ₂ hne1
          _ ≤ (d : ℝ) * Real.sqrt q :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_le) (Real.sqrt_nonneg _)
      have hsum_χ : ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
          ∑ α ∈ primF, ∑ β ∈ denomNonZeroSet f₂ α,
            extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤
          (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
            ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
        calc ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
              ∑ α ∈ primF, ∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖
            ≤ ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁,
                ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
                  ∑ α ∈ primF, ‖∑ β ∈ denomNonZeroSet f₂ α,
                    extMulChar χ₁ β *
                      extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
          _ ≤ ∑ _ ∈ mulCharsOfOrder (F := F) d₁,
                ∑ _ ∈ mulCharsOfOrder (F := F) d₂,
                  ∑ _ ∈ primF, ((d : ℝ) * Real.sqrt q) :=
              Finset.sum_le_sum fun χ₁ hχ₁ ↦ Finset.sum_le_sum fun χ₂ hχ₂ ↦
                Finset.sum_le_sum fun α hα ↦ hsingle χ₁ hχ₁ χ₂ hχ₂ α hα
          _ = (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hprimF_card,
                card_mulCharsOfOrder_eq_totient
                  ((Nat.dvd_of_mem_divisors hd₁_mem).trans hℓ_dvd),
                card_mulCharsOfOrder_eq_totient
                  ((Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp hd₂).1).trans hℓ'pr_dvd)]
              ring
      exact mul_le_mul_of_nonneg_left hsum_χ (by positivity)
    have hnorm1 :
        ‖∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term 1 d₂‖ ≤
        (Nat.totient q1 : ℝ) * ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁) := by
      calc ‖∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term 1 d₂‖
          ≤ ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, ‖term 1 d₂‖ := norm_sum_le _ _
        _ ≤ ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors,
              ((|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
                (Nat.totient d₂ : ℝ) * ((Nat.totient q1 : ℝ) * c₁)) :=
            Finset.sum_le_sum hterm_d1_eq1
        _ = (∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors,
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
                (Nat.totient d₂ : ℝ)) * ((Nat.totient q1 : ℝ) * c₁) := by
            rw [Finset.sum_mul]
        _ = (Nat.totient q1 : ℝ) * ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁) := by
            rw [hsum_sdiff_W2]; ring
    have hℓ_er :
        (∑ d₁ ∈ ℓ.divisors.erase 1,
          (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
            (Nat.totient d₁ : ℝ)) =
        (squarefreeDivisorCount ℓ : ℝ) - 1 := by
      have hfull := sum_abs_moebius_div_totient_mul_totient_eq ℓ hℓ_pos
      rw [← Finset.add_sum_erase _ _ h1_mem_ℓ] at hfull
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, abs_one,
        Nat.totient_one, Nat.cast_one, div_one, mul_one] at hfull
      linarith
    have hnorm2 :
        ‖∑ d₁ ∈ ℓ.divisors.erase 1,
          ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term d₁ d₂‖ ≤
        (Nat.totient q1 : ℝ) *
          (((squarefreeDivisorCount ℓ : ℝ) - 1) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q) := by
      calc ‖∑ d₁ ∈ ℓ.divisors.erase 1,
            ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term d₁ d₂‖
          ≤ ∑ d₁ ∈ ℓ.divisors.erase 1,
              ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors,
                (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
                (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                  (Nat.totient (partCoprime d₂ r) : ℝ)) *
                ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                  ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₁ hd₁ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂ hd₂ ↦ hterm_norm d₁ hd₁ d₂ hd₂))
        _ = (∑ d₁ ∈ ℓ.divisors.erase 1,
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
                (Nat.totient d₁ : ℝ)) *
            (∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors,
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
                (Nat.totient d₂ : ℝ)) *
            ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun d₂ _ ↦ by ring
        _ = (Nat.totient q1 : ℝ) *
              (((squarefreeDivisorCount ℓ : ℝ) - 1) *
                ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q) := by
            rw [hℓ_er, hsum_sdiff_W2]; ring
    rw [← Finset.add_sum_erase _ _ h1_mem_ℓ]
    calc ‖(∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term 1 d₂) +
          (∑ d₁ ∈ ℓ.divisors.erase 1,
            ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term d₁ d₂)‖
        ≤ ‖∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term 1 d₂‖ +
          ‖∑ d₁ ∈ ℓ.divisors.erase 1,
            ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term d₁ d₂‖ := norm_add_le _ _
      _ ≤ (Nat.totient q1 : ℝ) * ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁) +
          (Nat.totient q1 : ℝ) *
            (((squarefreeDivisorCount ℓ : ℝ) - 1) *
              ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q) :=
          add_le_add hnorm1 hnorm2
      _ = _ := by ring
  have hinv_ℓ' : (1 : ℝ) ≤ (squarefreeDivisorCount ℓ' : ℝ) * (totientRatio ℓ' : ℝ) := by
    have hpos : 0 < (totientRatio ℓ' : ℝ) := by exact_mod_cast totientRatio_pos hℓ'_pos
    have hinv : ((totientRatio ℓ' : ℝ))⁻¹ ≤ (squarefreeDivisorCount ℓ' : ℝ) := by
      exact_mod_cast inv_totientRatio_le_squarefreeDivisorCount hℓ'_pos
    calc (1 : ℝ) = ((totientRatio ℓ' : ℝ))⁻¹ * (totientRatio ℓ' : ℝ) :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv hpos.le
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hbdry_pref : (totientRatio ℓ : ℝ) ≤
      pref * ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) := by
    dsimp only [pref]
    calc (totientRatio ℓ : ℝ)
        = (totientRatio ℓ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (totientRatio ℓ : ℝ) *
            ((squarefreeDivisorCount ℓ' : ℝ) * (totientRatio ℓ' : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_ℓ' (by exact_mod_cast (totientRatio_pos hℓ_pos).le)
      _ = ((totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) := by
          field_simp [hr_pos_r.ne']
  have hbdry_bound :
      (Nat.totient q1 : ℝ) * ((1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ)) ≤
      (Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
        ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) := by
    have hcoeff_nn : 0 ≤ (Nat.totient q1 : ℝ) * (1 - 1 / (p : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) h1p_pos.le
    calc (Nat.totient q1 : ℝ) * ((1 - 1 / (p : ℝ)) * (totientRatio ℓ : ℝ))
        = ((Nat.totient q1 : ℝ) * (1 - 1 / (p : ℝ))) * (totientRatio ℓ : ℝ) := by ring
      _ ≤ ((Nat.totient q1 : ℝ) * (1 - 1 / (p : ℝ))) *
            (pref * ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ))) :=
          mul_le_mul_of_nonneg_left hbdry_pref hcoeff_nn
      _ = (Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) := by ring
  have hchar_re_ge :
      -(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
        (((squarefreeDivisorCount ℓ : ℝ) - 1) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q +
          (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁) ≤
      (charSumOnDenom r f₁ f₂ ℓ (ℓ' * p) -
        ((1 - 1 / (p : ℝ) : ℝ) : ℂ) * charSumOnDenom r f₁ f₂ ℓ ℓ').re := by
    rw [hchar_diff_eq]
    change (((pref * (1 - 1 / (p : ℝ)) : ℝ) : ℂ) *
        ∑ d₁ ∈ ℓ.divisors,
          ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term d₁ d₂).re ≥ _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hneg := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm_tail)
    have hmul_nn : 0 ≤ pref * (1 - 1 / (p : ℝ)) := mul_nonneg hpref_pos.le h1p_pos.le
    calc -(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
          (((squarefreeDivisorCount ℓ : ℝ) - 1) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q +
            (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁)
        = (pref * (1 - 1 / (p : ℝ))) *
            (-((Nat.totient q1 : ℝ) *
              (((squarefreeDivisorCount ℓ : ℝ) - 1) *
                ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q +
                (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁))) := by ring
      _ ≤ (pref * (1 - 1 / (p : ℝ))) *
            (∑ d₁ ∈ ℓ.divisors,
              ∑ d₂ ∈ (ℓ' * p * r).divisors \ (ℓ' * r).divisors, term d₁ d₂).re :=
          mul_le_mul_of_nonneg_left hneg hmul_nn
  calc -(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
        (((squarefreeDivisorCount ℓ : ℝ) - 1) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q +
          (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁ +
          (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ))
      = -(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
          (((squarefreeDivisorCount ℓ : ℝ) - 1) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) * Real.sqrt q +
            (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) * c₁) -
        (Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) := by ring
    _ ≤ _ := by linarith [hbdry_diff, hbdry_bound, hchar_re_ge]

end SieveDiff2

end Papers.arxiv_2410_03836
