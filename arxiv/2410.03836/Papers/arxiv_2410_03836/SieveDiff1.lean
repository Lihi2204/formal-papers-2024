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
# First Sieve Difference Bound (Section 3, Theorem 3.5)

This module proves `sieve_diff1_re_lower_bound`, bounding from below the sieve difference
$N_f(\ell p, \ell') - (1 - 1/p) N_f(\ell, \ell')$ in the Cohen–Huczynska sieving argument
for Theorem 3.5 (`\label{improved}`, lines 238–244) of Takshak, Kapetanakis, and Sharma
(`arXiv:2410.03836v1`).

## Main declarations

- `Papers.«arxiv-2410.03836».sieve_diff1_re_lower_bound`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 3, lines 237–244):
- First prime-extension difference bound for Theorem 3.5: `sieve_diff1_re_lower_bound`.
-/

public section

open Polynomial Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section SieveDiff1

variable {F : Type*} [Field F] [Fintype F]

/-- Lower bound on the sieve difference $N_f(\ell p, \ell') - (1 - 1/p) N_f(\ell, \ell')$ when
extending $\ell$ by a prime $p \mid q - 1$ with $p \nmid \ell$. -/
lemma sieve_diff1_re_lower_bound
    (hq : 2 < Fintype.card F) {r d ℓ ℓ' p : ℕ}
    (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hℓ'_pos : 0 < ℓ') (hℓ'_dvd : ℓ' ∣ (Fintype.card F - 1) / r)
    (hp : p ∈ (Fintype.card F - 1).primeFactors \ ℓ.primeFactors)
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
      ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
        ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt (Fintype.card F) +
        2 * (d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) ≤
      (tripleCount r f₁ f₂ (ℓ * p) ℓ' : ℝ) -
        (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
  classical
  set q := Fintype.card F
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hp_not_ℓ : p ∉ ℓ.primeFactors := (Finset.mem_sdiff.mp hp).2
  have hp_mem_q1 : p ∈ q1.primeFactors := (Finset.mem_sdiff.mp hp).1
  obtain ⟨hp_prime, hp_dvd_q1, _⟩ := Nat.mem_primeFactors.mp hp_mem_q1
  have hndvd_ℓ : ¬ p ∣ ℓ := fun h ↦ hp_not_ℓ (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hℓ_pos.ne'⟩)
  have hcop_ℓp : Nat.Coprime ℓ p := (hp_prime.coprime_iff_not_dvd.mpr hndvd_ℓ).symm
  have hℓp_pos : 0 < ℓ * p := Nat.mul_pos hℓ_pos hp_prime.pos
  have hℓp_dvd : ℓ * p ∣ q1 := hcop_ℓp.mul_dvd_of_dvd_of_dvd hℓ_dvd hp_dvd_q1
  have hℓ'r_dvd : ℓ' * r ∣ q1 := by
    obtain ⟨k, hk⟩ := hℓ'_dvd
    refine ⟨k, ?_⟩
    calc q1 = (q1 / r) * r := (Nat.div_mul_cancel hr_dvd).symm
      _ = (ℓ' * k) * r := by rw [hk]
      _ = ℓ' * r * k := by ring
  obtain ⟨_, hP_props⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom_ne hnonmon
  set primF := primSet F
  have hprimF_card : primF.card = Nat.totient q1 := card_primSet
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have htr_ℓ'_pos : 0 < (totientRatio ℓ' : ℝ) := by exact_mod_cast totientRatio_pos hℓ'_pos
  have hrf_nonneg : 0 ≤ (totientRatio ℓ' : ℝ) / (r : ℝ) := div_nonneg htr_ℓ'_pos.le hr_pos_r.le
  have h1p_pos : 0 < 1 - 1 / (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    rw [sub_pos, div_lt_one hp_pos_r]; linarith
  have htr_p : (totientRatio p : ℝ) = 1 - 1 / (p : ℝ) := by
    rw [totientRatio_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      Nat.totient_prime hp_prime]
    push_cast [Nat.cast_sub hp_prime.one_lt.le]
    field_simp [hp_pos_r.ne']
  have htr_ℓp : (totientRatio (ℓ * p) : ℝ) = (totientRatio ℓ : ℝ) * (1 - 1 / (p : ℝ)) := by
    have hmul : totientRatio (ℓ * p) = totientRatio ℓ * totientRatio p :=
      totientRatio_mul_of_coprime hcop_ℓp
    rw [← htr_p]; exact_mod_cast hmul
  set pref : ℝ := (totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)
  have hpref_pos : 0 < pref :=
    div_pos (mul_pos (by exact_mod_cast totientRatio_pos hℓ_pos) htr_ℓ'_pos) hr_pos_r
  have hbdry_diff :
      (charSumOnDenom r f₁ f₂ (ℓ * p) ℓ' -
          ((1 - 1 / (p : ℝ) : ℝ) : ℂ) * charSumOnDenom r f₁ f₂ ℓ ℓ').re -
        (Nat.totient q1 : ℝ) * ((1 - 1 / (p : ℝ)) * (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) ≤
      (tripleCount r f₁ f₂ (ℓ * p) ℓ' : ℝ) -
        (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
    rw [Complex.sub_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [charSumOnDenom_eq_sum_indicator, charSumOnDenom_eq_sum_indicator,
      tripleCount_eq_sum_card_nonZeroBivarSet, tripleCount_eq_sum_card_nonZeroBivarSet,
      Nat.cast_sum, Nat.cast_sum, Complex.re_sum, Complex.re_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hcard_p : (primF.card : ℝ) = (Nat.totient q1 : ℝ) := by exact_mod_cast hprimF_card
    rw [← hcard_p, show (primF.card : ℝ) *
        ((1 - 1 / (p : ℝ)) * (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) =
        ∑ _ ∈ primF, ((1 - 1 / (p : ℝ)) * (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hα_prim : IsPrimitive α := mem_primSet.mp hα
    obtain ⟨hP10, _, hdeg_le⟩ := hP_props α hα_prim
    have hsub : nonZeroBivarSet f₁ f₂ α ⊆ denomNonZeroSet f₂ α := fun β hβ ↦
      mem_denomNonZeroSet.mpr (mem_nonZeroBivarSet.mp hβ).2.2
    rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Complex.add_re, Complex.add_re,
      sum_nonZeroBivarSet_indicator_re hr_pos hr_dvd hℓp_dvd hℓ'_dvd,
      sum_nonZeroBivarSet_indicator_re hr_pos hr_dvd hℓ_dvd hℓ'_dvd]
    let B := denomNonZeroSet f₂ α \ nonZeroBivarSet f₁ f₂ α
    let B1 := B.filter fun β : F ↦ β ≠ 0 ∧ Polynomial.eval β (evalFirstBivar α f₁) = 0
    have hbdry_eq_B1 :
        (∑ β ∈ B, (eFreeCharFun (ℓ * p) β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re) -
          (1 - 1 / (p : ℝ)) *
          (∑ β ∈ B, (eFreeCharFun ℓ β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re) ≤
        (1 - 1 / (p : ℝ)) * (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hB_sub : ∀ β ∈ B, β ∉ B1 →
          (eFreeCharFun (ℓ * p) β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re -
          (1 - 1 / (p : ℝ)) * (eFreeCharFun ℓ β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re = 0 := by
        intro β hβ_B hnotB1
        have hβ := hβ_B
        simp only [B, mem_denomNonZeroSet, mem_nonZeroBivarSet, Finset.mem_sdiff,
          not_and_or, not_not] at hβ
        have hnot_filt : ¬ (β ≠ 0 ∧ Polynomial.eval β (evalFirstBivar α f₁) = 0) := fun hp ↦
          hnotB1 (Finset.mem_filter.mpr ⟨hβ_B, hp⟩)
        have hβ0 : β = 0 := by
          rcases hβ.2 with h0 | h1 | h2
          · exact h0
          · by_contra hne0
            exact hnot_filt ⟨hne0, h1⟩
          · exact absurd h2 hβ.1
        subst hβ0
        rw [Complex.mul_re, Complex.mul_re, eFreeCharFun_im_eq_zero hℓp_pos hℓp_dvd,
          eFreeCharFun_im_eq_zero hℓ_pos hℓ_dvd,
          rfFreeCharFun_im_eq_zero hℓ'_pos hr_pos hr_dvd hℓ'_dvd]
        simp only [mul_zero, sub_zero, eFreeCharFun_zero hℓp_pos,
          eFreeCharFun_zero hℓ_pos, Complex.ratCast_re, htr_ℓp]
        ring
      rw [← Finset.sum_subset (Finset.filter_subset _ B) hB_sub]
      have hB1_card : B1.card ≤ (evalFirstBivar α f₁).natDegree := by
        have hsub' : B1.val ⊆ (evalFirstBivar α f₁).roots := fun β hβ ↦ by
          rw [Finset.mem_val, Finset.mem_filter] at hβ
          exact (Polynomial.mem_roots hP10).mpr hβ.2.2
        exact (Multiset.card_le_card ((Multiset.le_iff_subset B1.nodup).mpr hsub')).trans
          (Polynomial.card_roots' (evalFirstBivar α f₁))
      have hB1_term : ∀ β ∈ B1,
          (eFreeCharFun (ℓ * p) β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re -
          (1 - 1 / (p : ℝ)) * (eFreeCharFun ℓ β *
            rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re ≤
          (1 - 1 / (p : ℝ)) * ((totientRatio ℓ' : ℝ) / (r : ℝ)) := by
        intro β hβ
        simp only [B1, Finset.mem_filter, eval_evalFirstBivar] at hβ
        rw [Complex.mul_re, Complex.mul_re, eFreeCharFun_im_eq_zero hℓp_pos hℓp_dvd,
          eFreeCharFun_im_eq_zero hℓ_pos hℓ_dvd,
          rfFreeCharFun_im_eq_zero hℓ'_pos hr_pos hr_dvd hℓ'_dvd]
        simp only [mul_zero, sub_zero, hβ.2.2, zero_div, rfFreeCharFun_zero hℓ'_pos hr_pos]
        have hrf_re : ((totientRatio ℓ' : ℂ) / (r : ℂ)).re = (totientRatio ℓ' : ℝ) / (r : ℝ) := by
          rw [show ((totientRatio ℓ' : ℂ) / (r : ℂ)) =
            (((totientRatio ℓ' : ℝ) / (r : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        rw [hrf_re]
        have hdiff_ef : (eFreeCharFun (ℓ * p) β).re - (1 - 1 / (p : ℝ)) * (eFreeCharFun ℓ β).re ≤
            1 - 1 / (p : ℝ) := by
          rw [eFreeCharFun_eq_indicator hℓp_dvd hβ.2.1, eFreeCharFun_eq_indicator hℓ_dvd hβ.2.1]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          have hinv_p : 1 / (p : ℝ) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) hp2
          by_cases hflp : IsEFree (ℓ * p) β
          · have hfl : IsEFree ℓ β :=
              ⟨hflp.1, hℓ_dvd, fun γ s hsl hs1 ↦ hflp.2.2 γ s (hsl.trans (dvd_mul_right ℓ p)) hs1⟩
            simp only [hflp, hfl, ↓reduceIte, Complex.one_re]
            linarith
          · split_ifs <;>
              simp only [Complex.zero_re, Complex.one_re, mul_zero, mul_one, sub_zero, zero_sub] <;>
              linarith
        nlinarith [hrf_nonneg]
      calc ∑ β ∈ B1, ((eFreeCharFun (ℓ * p) β *
              rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re -
            (1 - 1 / (p : ℝ)) * (eFreeCharFun ℓ β *
              rfFreeCharFun ℓ' r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re)
          ≤ ∑ _ ∈ B1, ((1 - 1 / (p : ℝ)) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) :=
            Finset.sum_le_sum hB1_term
        _ = (B1.card : ℝ) * ((1 - 1 / (p : ℝ)) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) := by simp
        _ ≤ ((evalFirstBivar α f₁).natDegree : ℝ) *
              ((1 - 1 / (p : ℝ)) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB1_card)
              (mul_nonneg h1p_pos.le hrf_nonneg)
        _ ≤ (d : ℝ) * ((1 - 1 / (p : ℝ)) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) := by
            have hdeg1_le : ((evalFirstBivar α f₁).natDegree : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast (le_trans (Nat.le_add_right _ _) hdeg_le)
            exact mul_le_mul_of_nonneg_right hdeg1_le (mul_nonneg h1p_pos.le hrf_nonneg)
        _ = (1 - 1 / (p : ℝ)) * (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ)) := by ring
    rw [Complex.re_sum, Complex.re_sum]
    linarith
  let term := fun (d₁ d₂ : ℕ) ↦
    ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
    ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
      (Nat.totient (partCoprime d₂ r) : ℂ)) *
    ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
      ∑ α ∈ primF, ∑ β ∈ denomNonZeroSet f₂ α,
        extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)
  have hdiv_sub : ℓ.divisors ⊆ (ℓ * p).divisors :=
    Nat.divisors_subset_of_dvd hℓp_pos.ne' (dvd_mul_right ℓ p)
  have hchar_diff_eq :
      charSumOnDenom r f₁ f₂ (ℓ * p) ℓ' -
        ((1 - 1 / (p : ℝ) : ℝ) : ℂ) * charSumOnDenom r f₁ f₂ ℓ ℓ' =
      ((pref * (1 - 1 / (p : ℝ)) : ℝ) : ℂ) *
        ∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, ∑ d₂ ∈ (ℓ' * r).divisors, term d₁ d₂ := by
    rw [charSumOnDenom_def, charSumOnDenom_def]
    have hpref_lp : ((totientRatio (ℓ * p) : ℂ) * (totientRatio ℓ' : ℂ) / (r : ℂ)) =
        ((pref * (1 - 1 / (p : ℝ)) : ℝ) : ℂ) := by
      have h : (totientRatio (ℓ * p) : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ) =
          pref * (1 - 1 / (p : ℝ)) := by
        dsimp only [pref]; rw [htr_ℓp]; ring
      exact_mod_cast h
    have hpref_l : ((1 - 1 / (p : ℝ) : ℝ) : ℂ) *
        ((totientRatio ℓ : ℂ) * (totientRatio ℓ' : ℂ) / (r : ℂ)) =
        ((pref * (1 - 1 / (p : ℝ)) : ℝ) : ℂ) := by
      have h : (1 - 1 / (p : ℝ)) * ((totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)) =
          pref * (1 - 1 / (p : ℝ)) := by
        dsimp only [pref]; ring
      exact_mod_cast h
    change ((totientRatio (ℓ * p) : ℂ) * (totientRatio ℓ' : ℂ) / (r : ℂ)) *
        ∑ d₁ ∈ (ℓ * p).divisors, ∑ d₂ ∈ (ℓ' * r).divisors, term d₁ d₂ -
      ((1 - 1 / (p : ℝ) : ℝ) : ℂ) *
        (((totientRatio ℓ : ℂ) * (totientRatio ℓ' : ℂ) / (r : ℂ)) *
          ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ' * r).divisors, term d₁ d₂) = _
    rw [hpref_lp, ← mul_assoc, hpref_l, ← mul_sub, ← Finset.sum_sdiff hdiv_sub]
    ring
  have h1_mem_ℓ : (1 : ℕ) ∈ ℓ.divisors := Nat.one_mem_divisors.mpr hℓ_pos.ne'
  have h1_mem_ℓ'r : (1 : ℕ) ∈ (ℓ' * r).divisors :=
    Nat.one_mem_divisors.mpr (Nat.mul_pos hℓ'_pos hr_pos).ne'
  have hpart1 : partCoprime 1 r = 1 := (partCoprime_eq_one_iff_dvd one_pos).mpr (one_dvd r)
  have hsum_sdiff_W :
      (∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
        (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
          (Nat.totient d₁ : ℝ)) = (squarefreeDivisorCount ℓ : ℝ) := by
    have hadd := Finset.sum_sdiff (s₁ := ℓ.divisors) (s₂ := (ℓ * p).divisors)
      (f := fun d₁ ↦ (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
        (Nat.totient d₁ : ℝ)) hdiv_sub
    rw [sum_abs_moebius_div_totient_mul_totient_eq (ℓ * p) hℓp_pos,
      sum_abs_moebius_div_totient_mul_totient_eq ℓ hℓ_pos] at hadd
    have hpf : (ℓ * p).primeFactors = insert p ℓ.primeFactors := by
      rw [Nat.primeFactors_mul hℓ_pos.ne' hp_prime.ne_zero, hp_prime.primeFactors]
      ext q'; simp
    have hW_lp : squarefreeDivisorCount (ℓ * p) = 2 * squarefreeDivisorCount ℓ := by
      rw [squarefreeDivisorCount_def, squarefreeDivisorCount_def, hpf,
        Finset.card_insert_of_notMem hp_not_ℓ, pow_succ']
    have hW_lp_r : (squarefreeDivisorCount (ℓ * p) : ℝ) =
        2 * (squarefreeDivisorCount ℓ : ℝ) := by exact_mod_cast hW_lp
    linarith
  have hnorm_tail :
      ‖∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, ∑ d₂ ∈ (ℓ' * r).divisors, term d₁ d₂‖ ≤
      (Nat.totient q1 : ℝ) *
        ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q +
          (d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) := by
    have hterm_d2_eq1 : ∀ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
        ‖term d₁ 1‖ ≤
          (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
            (Nat.totient d₁ : ℝ) * ((Nat.totient q1 : ℝ) * (d : ℝ)) := by
      intro d₁ hd₁
      have hd₁_ne1 : d₁ ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hd₁).2 (h1 ▸ h1_mem_ℓ)
      dsimp only [term]
      simp only [hpart1, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one,
        Nat.cast_one, div_one, mul_one, mulCharsOfOrder_one, Finset.sum_singleton, extMulChar_one]
      rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
      have hsum_χ : ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ α ∈ primF,
          ∑ β ∈ denomNonZeroSet f₂ α, extMulChar χ₁ β‖ ≤
          (Nat.totient d₁ : ℝ) * ((Nat.totient q1 : ℝ) * (d : ℝ)) := by
        calc ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ α ∈ primF,
              ∑ β ∈ denomNonZeroSet f₂ α, extMulChar χ₁ β‖
            ≤ ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ α ∈ primF,
                ‖∑ β ∈ denomNonZeroSet f₂ α, extMulChar χ₁ β‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ ≤ ∑ _ ∈ mulCharsOfOrder (F := F) d₁, ∑ _ ∈ primF, (d : ℝ) := by
              refine Finset.sum_le_sum fun χ₁ hχ₁ ↦ Finset.sum_le_sum fun α hα ↦ ?_
              have hα_prim : IsPrimitive α := mem_primSet.mp hα
              obtain ⟨_, hP20, hdeg_le⟩ := hP_props α hα_prim
              have hχ₁_ne1 : χ₁ ≠ 1 := fun h1 ↦ by
                subst h1
                simp only [mem_mulCharsOfOrder, orderOf_one] at hχ₁
                exact hd₁_ne1 hχ₁.symm
              rw [denomNonZeroSet_eq_filter]
              exact (extMulChar_sum_denomNonZero_norm_le _ hP20 hχ₁_ne1).trans
                (Nat.cast_le.mpr (le_trans (Nat.le_add_left _ _) hdeg_le))
          _ = (Nat.totient d₁ : ℝ) * ((Nat.totient q1 : ℝ) * (d : ℝ)) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hprimF_card,
                card_mulCharsOfOrder_eq_totient
                  ((Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp hd₁).1).trans hℓp_dvd)]
      calc (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
            ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ α ∈ primF,
              ∑ β ∈ denomNonZeroSet f₂ α, extMulChar χ₁ β‖
          ≤ (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
              ((Nat.totient d₁ : ℝ) * ((Nat.totient q1 : ℝ) * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_χ (by positivity)
        _ = _ := by ring
    have hterm_norm : ∀ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, ∀ d₂ ∈ ((ℓ' * r).divisors).erase 1,
        ‖term d₁ d₂‖ ≤
          (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
          (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
            (Nat.totient (partCoprime d₂ r) : ℝ)) *
          ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
            ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q))) := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁_ne1 : d₁ ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hd₁).2 (h1 ▸ h1_mem_ℓ)
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_intCast, Complex.norm_intCast,
        Complex.norm_natCast, Complex.norm_natCast]
      have hsingle : ∀ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∀ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
          ∀ α ∈ primF,
            ‖∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤
              (d : ℝ) * Real.sqrt q := by
        intro χ₁ hχ₁ χ₂ _ α hα
        have hα_prim : IsPrimitive α := mem_primSet.mp hα
        obtain ⟨hP10, hP20, hdeg_le⟩ := hP_props α hα_prim
        have hne1 : ¬ (χ₁ = 1 ∧ χ₂ = 1) := by
          rintro ⟨rfl, _⟩
          simp only [mem_mulCharsOfOrder, orderOf_one] at hχ₁
          exact hd₁_ne1 hχ₁.symm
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
                  ((Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp hd₁).1).trans hℓp_dvd),
                card_mulCharsOfOrder_eq_totient
                  ((Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd₂)).trans hℓ'r_dvd)]
              ring
      exact mul_le_mul_of_nonneg_left hsum_χ (by positivity)
    have hsplit_d2 :
        (∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, ∑ d₂ ∈ (ℓ' * r).divisors, term d₁ d₂) =
        (∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, term d₁ 1) +
        (∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, ∑ d₂ ∈ ((ℓ' * r).divisors).erase 1, term d₁ d₂) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d₁ _ ↦
        (Finset.add_sum_erase _ (fun d₂ ↦ term d₁ d₂) h1_mem_ℓ'r).symm
    have hnorm1 :
        ‖∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, term d₁ 1‖ ≤
        (Nat.totient q1 : ℝ) * ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) := by
      calc ‖∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, term d₁ 1‖
          ≤ ∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, ‖term d₁ 1‖ := norm_sum_le _ _
        _ ≤ ∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
              ((|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
                (Nat.totient d₁ : ℝ) * ((Nat.totient q1 : ℝ) * (d : ℝ))) :=
            Finset.sum_le_sum hterm_d2_eq1
        _ = (∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
                (Nat.totient d₁ : ℝ)) * ((Nat.totient q1 : ℝ) * (d : ℝ)) := by
            rw [Finset.sum_mul]
        _ = (Nat.totient q1 : ℝ) * ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) := by
            rw [hsum_sdiff_W]; ring
    have hsum_er_R :
        (∑ d₂ ∈ ((ℓ' * r).divisors).erase 1,
          (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
            (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) =
        (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1 := by
      have hfull := sum_abs_moebius_div_totient_mul_totient_mul_eq ℓ' r hℓ'_pos hr_pos
      rw [← Finset.add_sum_erase _ _ h1_mem_ℓ'r] at hfull
      simp only [hpart1, ArithmeticFunction.moebius_apply_one, Int.cast_one, abs_one,
        Nat.totient_one, Nat.cast_one, div_one, mul_one] at hfull
      linarith
    have hnorm2 :
        ‖∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
          ∑ d₂ ∈ ((ℓ' * r).divisors).erase 1, term d₁ d₂‖ ≤
        (Nat.totient q1 : ℝ) * ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q) := by
      calc ‖∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
            ∑ d₂ ∈ ((ℓ' * r).divisors).erase 1, term d₁ d₂‖
          ≤ ∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, ∑ d₂ ∈ ((ℓ' * r).divisors).erase 1,
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
              ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₁ hd₁ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂ hd₂ ↦ hterm_norm d₁ hd₁ d₂ hd₂))
        _ = (∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
                (Nat.totient d₁ : ℝ)) *
            (∑ d₂ ∈ ((ℓ' * r).divisors).erase 1,
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
                (Nat.totient d₂ : ℝ)) *
            ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun d₂ _ ↦ by ring
        _ = (Nat.totient q1 : ℝ) * ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
              ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q) := by
            rw [hsum_sdiff_W, hsum_er_R]
            ring
    rw [hsplit_d2]
    calc ‖(∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, term d₁ 1) +
          (∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
            ∑ d₂ ∈ ((ℓ' * r).divisors).erase 1, term d₁ d₂)‖
        ≤ ‖∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, term d₁ 1‖ +
          ‖∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
            ∑ d₂ ∈ ((ℓ' * r).divisors).erase 1, term d₁ d₂‖ := norm_add_le _ _
      _ ≤ (Nat.totient q1 : ℝ) * ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) +
          (Nat.totient q1 : ℝ) * ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q) :=
          add_le_add hnorm1 hnorm2
      _ = _ := by ring
  have hinv_ℓ : (1 : ℝ) ≤ (squarefreeDivisorCount ℓ : ℝ) * (totientRatio ℓ : ℝ) := by
    have hpos : 0 < (totientRatio ℓ : ℝ) := by exact_mod_cast totientRatio_pos hℓ_pos
    have hinv : ((totientRatio ℓ : ℝ))⁻¹ ≤ (squarefreeDivisorCount ℓ : ℝ) := by
      exact_mod_cast inv_totientRatio_le_squarefreeDivisorCount hℓ_pos
    calc (1 : ℝ) = ((totientRatio ℓ : ℝ))⁻¹ * (totientRatio ℓ : ℝ) :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv hpos.le
  have hbdry_pref : (totientRatio ℓ' : ℝ) / (r : ℝ) ≤
      pref * (squarefreeDivisorCount ℓ : ℝ) := by
    dsimp only [pref]
    calc (totientRatio ℓ' : ℝ) / (r : ℝ)
        = 1 * ((totientRatio ℓ' : ℝ) / (r : ℝ)) := (one_mul _).symm
      _ ≤ ((squarefreeDivisorCount ℓ : ℝ) * (totientRatio ℓ : ℝ)) *
            ((totientRatio ℓ' : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv_ℓ hrf_nonneg
      _ = ((totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)) *
            (squarefreeDivisorCount ℓ : ℝ) := by ring
  have hbdry_bound :
      (Nat.totient q1 : ℝ) *
        ((1 - 1 / (p : ℝ)) * (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) ≤
      (Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
        ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) := by
    have hcoeff_nn : 0 ≤ (Nat.totient q1 : ℝ) * ((1 - 1 / (p : ℝ)) * (d : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h1p_pos.le (Nat.cast_nonneg _))
    calc (Nat.totient q1 : ℝ) *
          ((1 - 1 / (p : ℝ)) * (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ)))
        = ((Nat.totient q1 : ℝ) * ((1 - 1 / (p : ℝ)) * (d : ℝ))) *
            ((totientRatio ℓ' : ℝ) / (r : ℝ)) := by ring
      _ ≤ ((Nat.totient q1 : ℝ) * ((1 - 1 / (p : ℝ)) * (d : ℝ))) *
            (pref * (squarefreeDivisorCount ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hbdry_pref hcoeff_nn
      _ = (Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
            ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) := by ring
  have hchar_re_ge :
      -(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
        ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q +
          (d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) ≤
      (charSumOnDenom r f₁ f₂ (ℓ * p) ℓ' -
        ((1 - 1 / (p : ℝ) : ℝ) : ℂ) * charSumOnDenom r f₁ f₂ ℓ ℓ').re := by
    rw [hchar_diff_eq]
    change (((pref * (1 - 1 / (p : ℝ)) : ℝ) : ℂ) *
        ∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors, ∑ d₂ ∈ (ℓ' * r).divisors, term d₁ d₂).re ≥ _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hneg := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm_tail)
    have hmul_nn : 0 ≤ pref * (1 - 1 / (p : ℝ)) := mul_nonneg hpref_pos.le h1p_pos.le
    calc -(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
          ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q +
            (d : ℝ) * (squarefreeDivisorCount ℓ : ℝ))
        = (pref * (1 - 1 / (p : ℝ))) *
            (-((Nat.totient q1 : ℝ) *
              ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
                ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q +
                (d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)))) := by ring
      _ ≤ (pref * (1 - 1 / (p : ℝ))) *
            (∑ d₁ ∈ (ℓ * p).divisors \ ℓ.divisors,
              ∑ d₂ ∈ (ℓ' * r).divisors, term d₁ d₂).re :=
          mul_le_mul_of_nonneg_left hneg hmul_nn
  calc -(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
        ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q +
          2 * (d : ℝ) * (squarefreeDivisorCount ℓ : ℝ))
      = -(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
          ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) - 1) * Real.sqrt q +
            (d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) -
        (Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) *
          ((d : ℝ) * (squarefreeDivisorCount ℓ : ℝ)) := by ring
    _ ≤ _ := by linarith [hbdry_diff, hbdry_bound, hchar_re_ge]

end SieveDiff1

end Papers.arxiv_2410_03836
