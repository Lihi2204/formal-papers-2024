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

public import Papers.arxiv_2410_03836.SieveDiff1
public import Papers.arxiv_2410_03836.SieveDiff2

/-!
# Cohen–Huczynska Sieving Improvement (Section 3, Theorem 3.5)

This module formalizes Theorem 3.5 (`\label{improved}`, lines 238–244) of Takshak, Kapetanakis,
and Sharma (`arXiv:2410.03836v1`), combining the base sieve inequality (`SieveBase.lean`) and the
two prime-extension character-sum bounds (`SieveDiff1.lean`, `SieveDiff2.lean`) to derive
positivity of $N_f(q - 1, (q - 1)/r)$ and membership $q \in \mathfrak{B}_f$.

## Main declarations

- `Papers.«arxiv-2410.03836».improved_sieve`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 3, lines 238–244):
- Theorem 3.5 (`\label{improved}`): `improved_sieve`.
-/

public section

open Polynomial Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section CohenHuczynskaSieve

variable {F : Type*} [Field F] [Fintype F]

/-- Cohen–Huczynska sieving sufficient condition:
let $\ell \mid q - 1$ and $\ell' \mid (q - 1)/r$ be positive divisors, let
$P_1 = \{p \text{ prime} : p \mid q - 1,\ p \nmid \ell\}$ ($t_1 = |P_1|$) and
$P_2 = \{p' \text{ prime} : p' \mid (q - 1)/r,\ p' \nmid \ell'\}$ ($t_2 = |P_2|$), and set
$$\delta = 1 - \sum_{p \in P_1} \frac{1}{p} - \sum_{p' \in P_2} \frac{1}{p'}, \qquad
  \mathcal{S} = \frac{t_1 + t_2 - 1}{\delta} + 2.$$
If $q > 2$, $\delta > 0$, $f \in \Delta_q(d)$ satisfies `NoPrimMonomialPowerFactor f`, and
$$q^{1/2} > r \, d \, \mathcal{S} \, W(\ell) \, W(\ell'),$$
then for any reduced representation $f = f_1 / f_2 \in \Delta_q(d)$ we have
$N_f(q - 1, (q - 1)/r) > 0$, and consequently $q \in \mathfrak{B}_f$. -/
theorem improved_sieve
    (hq : 2 < Fintype.card F)
    {r d ℓ ℓ' : ℕ}
    (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hℓ'_pos : 0 < ℓ') (hℓ'_dvd : ℓ' ∣ (Fintype.card F - 1) / r)
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F d)
    (hnonmon : NoPrimMonomialPowerFactor f)
    (hδ : 0 < 1 -
      (∑ p ∈ (Fintype.card F - 1).primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ ((Fintype.card F - 1) / r).primeFactors \ ℓ'.primeFactors, (1 : ℝ) / (p : ℝ)))
    (hbound :
      let P₁ := (Fintype.card F - 1).primeFactors \ ℓ.primeFactors
      let P₂ := ((Fintype.card F - 1) / r).primeFactors \ ℓ'.primeFactors
      let δ : ℝ := 1 - (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
      let S_sieve : ℝ := (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ + 2
      (r : ℝ) * (d : ℝ) * S_sieve *
        (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) <
        Real.sqrt (Fintype.card F)) :
    (∀ (f₁ f₂ : MvPolynomial (Fin 2) F),
      f₂ ≠ 0 → f = algebraMap _ _ f₁ / algebraMap _ _ f₂ →
      f₁.totalDegree + f₂.totalDegree = d →
      (∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0) →
      0 < tripleCount r f₁ f₂ (Fintype.card F - 1) ((Fintype.card F - 1) / r)) ∧
      Fintype.card F ∈ mathfrakB r f := by
  classical
  set q := Fintype.card F
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  set P₁ := q1.primeFactors \ ℓ.primeFactors
  set P₂ := (q1 / r).primeFactors \ ℓ'.primeFactors
  set δ : ℝ := 1 - (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
  set S_sieve : ℝ := (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ + 2
  change (r : ℝ) * (d : ℝ) * S_sieve *
      (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) < Real.sqrt q at hbound
  have hpos_of : ∀ (f₁ f₂ : MvPolynomial (Fin 2) F),
      f₂ ≠ 0 → f = algebraMap _ _ f₁ / algebraMap _ _ f₂ →
      f₁.totalDegree + f₂.totalDegree = d →
      (∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0) →
      0 < tripleCount r f₁ f₂ q1 (q1 / r) := by
    intro f₁ f₂ _ hf_eq hdeg hdenom
    have hnonmon' := hnonmon f₁ f₂ hf_eq hdenom
    by_cases ht0 : P₁.card + P₂.card = 0
    · have hP1_empty : P₁ = ∅ := Finset.card_eq_zero.mp (by omega)
      have hP2_empty : P₂ = ∅ := Finset.card_eq_zero.mp (by omega)
      have hδ_eq1 : δ = 1 := by simp [δ, hP1_empty, hP2_empty]
      have hS_eq1 : S_sieve = 1 := by simp [S_sieve, hP1_empty, hP2_empty, hδ_eq1]; norm_num
      rw [hS_eq1, mul_one] at hbound
      have hsub_le := sieve_tripleCount_lower_bound (F := F) hr_pos hr_dvd hℓ_pos hℓ_dvd
        hℓ'_pos hℓ'_dvd f₁ f₂
      dsimp only at hsub_le
      have hP1_e : (Fintype.card F - 1).primeFactors \ ℓ.primeFactors = ∅ := hP1_empty
      have hP2_e : ((Fintype.card F - 1) / r).primeFactors \ ℓ'.primeFactors = ∅ := hP2_empty
      rw [hP1_e, hP2_e] at hsub_le
      simp only [Finset.sum_empty, sub_zero, add_zero, one_mul] at hsub_le
      have hq_ne5 : q ≠ 5 := by
        intro h5
        obtain ⟨hd_pos, _⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom hnonmon'
        have hq1_4 : q1 = 4 := by omega
        have h4_pf : q1.primeFactors = {2} := by
          rw [hq1_4, show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact Nat.primeFactors_prime_pow (by decide) (by decide)
        have h2_mem_ℓ : 2 ∈ ℓ.primeFactors := by
          by_contra hnot
          have : 2 ∈ P₁ := Finset.mem_sdiff.mpr ⟨by simp [h4_pf], hnot⟩
          simp [hP1_empty] at this
        have hWℓ_ge2 : (2 : ℝ) ≤ (squarefreeDivisorCount ℓ : ℝ) := by
          have hcard1 : 1 ≤ ℓ.primeFactors.card := Finset.card_pos.mpr ⟨2, h2_mem_ℓ⟩
          have : 2 ≤ squarefreeDivisorCount ℓ :=
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ ℓ.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard1
          exact_mod_cast this
        have hrWℓ'_ge2 : (2 : ℝ) ≤ (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) := by
          by_cases h2_div : 2 ∣ q1 / r
          · have h2_mem_ℓ' : 2 ∈ ℓ'.primeFactors := by
              by_contra hnot
              have hq1r_ne0 : q1 / r ≠ 0 :=
                (Nat.div_pos (Nat.le_of_dvd hq1_pos hr_dvd) hr_pos).ne'
              have : 2 ∈ P₂ := Finset.mem_sdiff.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨by decide, h2_div, hq1r_ne0⟩, hnot⟩
              simp [hP2_empty] at this
            have hWℓ'_ge2 : (2 : ℝ) ≤ (squarefreeDivisorCount ℓ' : ℝ) := by
              have hcard1 : 1 ≤ ℓ'.primeFactors.card := Finset.card_pos.mpr ⟨2, h2_mem_ℓ'⟩
              have : 2 ≤ squarefreeDivisorCount ℓ' :=
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ ℓ'.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard1
              exact_mod_cast this
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
            calc (2 : ℝ) = 1 * 2 := by norm_num
              _ ≤ (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) :=
                mul_le_mul hr1 hWℓ'_ge2 (by positivity) (by positivity)
          · have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by
              have hr_ne1 : r ≠ 1 := by
                rintro rfl
                exact h2_div (by omega)
              exact_mod_cast (by omega : 2 ≤ r)
            have hWℓ'_ge1 : (1 : ℝ) ≤ (squarefreeDivisorCount ℓ' : ℝ) := by
              have : 1 ≤ squarefreeDivisorCount ℓ' := Nat.one_le_pow _ _ (by omega)
              exact_mod_cast this
            calc (2 : ℝ) = 2 * 1 := by norm_num
              _ ≤ (r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) :=
                mul_le_mul hr_ge2 hWℓ'_ge1 (by positivity) (by positivity)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hsqrt5 : Real.sqrt (q : ℝ) < 3 := by
          have : (Real.sqrt (q : ℝ)) ^ 2 < 3 ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg q)]
            have : (q : ℝ) = 5 := by exact_mod_cast h5
            linarith
          nlinarith [Real.sqrt_nonneg (q : ℝ)]
        have hprod4 : (4 : ℝ) ≤ (r : ℝ) * (d : ℝ) *
            (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) := by
          calc (4 : ℝ) = 2 * 1 * 2 := by norm_num
            _ ≤ ((r : ℝ) * (squarefreeDivisorCount ℓ' : ℝ)) * (d : ℝ) *
                  (squarefreeDivisorCount ℓ : ℝ) :=
              mul_le_mul (mul_le_mul hrWℓ'_ge2 hd1 (by positivity) (by positivity))
                hWℓ_ge2 (by positivity) (by positivity)
            _ = (r : ℝ) * (d : ℝ) *
                  (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) := by ring
        have hq_eq : (Fintype.card F : ℝ) = (q : ℝ) := rfl
        rw [hq_eq] at hbound
        linarith only [hprod4, hbound, hsqrt5]
      have hll'_pos : 0 < tripleCount r f₁ f₂ ℓ ℓ' :=
        tripleCount_pos_of_bound hq hr_pos hr_dvd hℓ_pos hℓ_dvd hℓ'_pos hℓ'_dvd
          hdeg hdenom hnonmon' hq_ne5 hbound
      have : (0 : ℝ) < (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := Nat.cast_pos.mpr hll'_pos
      exact_mod_cast (lt_of_lt_of_le this hsub_le)
    · have ht_pos : 1 ≤ P₁.card + P₂.card := by omega
      obtain ⟨hd_pos, hP_props⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom hnonmon'
      set Wℓ := squarefreeDivisorCount ℓ
      set WR := squarefreeDivisorCount ℓ'
      have hWℓ_pos : 1 ≤ Wℓ := Nat.one_le_pow _ _ (by omega)
      have hWR_pos : 1 ≤ WR := Nat.one_le_pow _ _ (by omega)
      have hS_ge2 : 2 ≤ S_sieve := by
        dsimp only [S_sieve]
        have ht1 : (1 : ℝ) ≤ ((P₁.card + P₂.card : ℕ) : ℝ) := by exact_mod_cast ht_pos
        have : 0 ≤ (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ := div_nonneg (by linarith) hδ.le
        linarith
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hWℓ1 : (1 : ℝ) ≤ (Wℓ : ℝ) := by exact_mod_cast hWℓ_pos
      have hWR1 : (1 : ℝ) ≤ (WR : ℝ) := by exact_mod_cast hWR_pos
      have hsqrt_gt2 : (2 : ℝ) < Real.sqrt q := by
        calc (2 : ℝ) = 1 * 1 * 2 * 1 * 1 := by norm_num
          _ ≤ (r : ℝ) * (d : ℝ) * S_sieve * (Wℓ : ℝ) * (WR : ℝ) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hr1 hd1 (by positivity)
              (by positivity)) hS_ge2 (by positivity) (by positivity))
              hWℓ1 (by positivity) (by positivity)) hWR1 (by positivity) (by positivity)
          _ < Real.sqrt q := hbound
      have hsqrt_pos : 0 < Real.sqrt q := by linarith [hsqrt_gt2]
      have hrWW_eq1_imp : r = 1 → Wℓ = 1 → WR = 1 → 2 ≤ P₁.card + P₂.card := by
        intro hr_eq1 hWℓ_eq1 hWR_eq1
        have hℓ_pf : ℓ.primeFactors = ∅ := by
          apply Finset.card_eq_zero.mp
          by_contra hne0
          have hge2 : 2 ≤ 2 ^ ℓ.primeFactors.card :=
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ ℓ.primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
          change 2 ^ ℓ.primeFactors.card = 1 at hWℓ_eq1
          omega
        have hℓ'_pf : ℓ'.primeFactors = ∅ := by
          apply Finset.card_eq_zero.mp
          by_contra hne0
          have hge2 : 2 ≤ 2 ^ ℓ'.primeFactors.card :=
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ ℓ'.primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
          change 2 ^ ℓ'.primeFactors.card = 1 at hWR_eq1
          omega
        obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : q1 ≠ 1)
        have hp₀_mem : p₀ ∈ q1.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, hq1_pos.ne'⟩
        have hP1_pos : 1 ≤ P₁.card :=
          Finset.card_pos.mpr ⟨p₀, Finset.mem_sdiff.mpr ⟨hp₀_mem, by simp [hℓ_pf]⟩⟩
        have hP2_pos : 1 ≤ P₂.card := by
          refine Finset.card_pos.mpr ⟨p₀, Finset.mem_sdiff.mpr ⟨?_, by simp [hℓ'_pf]⟩⟩
          rw [hr_eq1, Nat.div_one]
          exact hp₀_mem
        omega
      have hδ_le1 : δ ≤ 1 := by
        dsimp only [δ]
        have h1 : 0 ≤ ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
        have h2 : 0 ≤ ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      set primF := primSet F
      have hprimF_pos : 0 < (Nat.totient q1 : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1_pos)
      set pref : ℝ := (totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)
      have hpref_pos : 0 < pref :=
        div_pos (mul_pos (by exact_mod_cast totientRatio_pos hℓ_pos)
          (by exact_mod_cast totientRatio_pos hℓ'_pos)) (Nat.cast_pos.mpr hr_pos)
      set C : ℝ := (Nat.totient q1 : ℝ) * pref
      have hC_pos : 0 < C := mul_pos hprimF_pos hpref_pos
      have hinv_ℓ : (1 : ℝ) ≤ (Wℓ : ℝ) * (totientRatio ℓ : ℝ) := by
        have hpos : 0 < (totientRatio ℓ : ℝ) := by exact_mod_cast totientRatio_pos hℓ_pos
        have hinv : ((totientRatio ℓ : ℝ))⁻¹ ≤ (Wℓ : ℝ) := by
          exact_mod_cast inv_totientRatio_le_squarefreeDivisorCount hℓ_pos
        calc (1 : ℝ) = ((totientRatio ℓ : ℝ))⁻¹ * (totientRatio ℓ : ℝ) :=
              (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hinv hpos.le
      have hinv_ℓ' : (1 : ℝ) ≤ (WR : ℝ) * (totientRatio ℓ' : ℝ) := by
        have hpos : 0 < (totientRatio ℓ' : ℝ) := by exact_mod_cast totientRatio_pos hℓ'_pos
        have hinv : ((totientRatio ℓ' : ℝ))⁻¹ ≤ (WR : ℝ) := by
          exact_mod_cast inv_totientRatio_le_squarefreeDivisorCount hℓ'_pos
        calc (1 : ℝ) = ((totientRatio ℓ' : ℝ))⁻¹ * (totientRatio ℓ' : ℝ) :=
              (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hinv hpos.le
      have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have hrf_nonneg : 0 ≤ (totientRatio ℓ' : ℝ) / (r : ℝ) :=
        div_nonneg (by exact_mod_cast (totientRatio_pos hℓ'_pos).le) hr_pos_r.le
      have hchar_triple :
          (charSumOnDenom r f₁ f₂ ℓ ℓ').re -
            C * ((r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ)) ≤
          (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
        have hchar_vs_triple :
            (charSumOnDenom r f₁ f₂ ℓ ℓ').re -
              (Nat.totient q1 : ℝ) *
                ((totientRatio ℓ : ℝ) + (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) ≤
            (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
          rw [charSumOnDenom_eq_sum_indicator, tripleCount_eq_sum_card_nonZeroBivarSet,
            Nat.cast_sum, Complex.re_sum]
          have hcard_p : (primF.card : ℝ) = (Nat.totient q1 : ℝ) := by
            exact_mod_cast card_primSet
          rw [← hcard_p, show (primF.card : ℝ) *
              ((totientRatio ℓ : ℝ) + (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) =
              ∑ _ ∈ primF,
                ((totientRatio ℓ : ℝ) + (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) by
                rw [Finset.sum_const, nsmul_eq_mul],
            ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun α hα ↦ ?_
          have hα_prim : IsPrimitive α := mem_primSet.mp hα
          obtain ⟨hP10, _, hdeg_le⟩ := hP_props α hα_prim
          have hsub : nonZeroBivarSet f₁ f₂ α ⊆ denomNonZeroSet f₂ α := fun β hβ ↦
            mem_denomNonZeroSet.mpr (mem_nonZeroBivarSet.mp hβ).2.2
          rw [← Finset.sum_sdiff hsub, Complex.add_re,
            sum_nonZeroBivarSet_indicator_re hr_pos hr_dvd hℓ_dvd hℓ'_dvd]
          have hbdry_α := bdry_sum_le hr_pos hr_dvd hℓ_pos hℓ_dvd hℓ'_pos hℓ'_dvd f₁ f₂ α hP10
          have hdeg1_le : ((evalFirstBivar α f₁).natDegree : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast (le_trans (Nat.le_add_right _ _) hdeg_le)
          have hmul_le : ((evalFirstBivar α f₁).natDegree : ℝ) *
              ((totientRatio ℓ' : ℝ) / (r : ℝ)) ≤
              (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hdeg1_le hrf_nonneg
          linarith
        have hbdry_pref :
            (totientRatio ℓ : ℝ) + (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ)) ≤
            pref * ((r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ)) := by
          dsimp only [pref]
          rw [mul_add]
          refine add_le_add ?_ ?_
          · calc (totientRatio ℓ : ℝ)
                = (totientRatio ℓ : ℝ) * 1 := (mul_one _).symm
              _ ≤ (totientRatio ℓ : ℝ) * ((WR : ℝ) * (totientRatio ℓ' : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinv_ℓ' (by exact_mod_cast (totientRatio_pos hℓ_pos).le)
              _ = ((totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)) *
                    ((r : ℝ) * (WR : ℝ)) := by
                  field_simp [hr_pos_r.ne']
          · have hd_rf_nn : 0 ≤ (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) hrf_nonneg
            calc (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))
                = 1 * ((d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) := (one_mul _).symm
              _ ≤ ((Wℓ : ℝ) * (totientRatio ℓ : ℝ)) *
                    ((d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) :=
                  mul_le_mul_of_nonneg_right hinv_ℓ hd_rf_nn
              _ = ((totientRatio ℓ : ℝ) * (totientRatio ℓ' : ℝ) / (r : ℝ)) *
                    ((d : ℝ) * (Wℓ : ℝ)) := by ring
        have hmul_bdry :
            (Nat.totient q1 : ℝ) *
              ((totientRatio ℓ : ℝ) + (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ))) ≤
            C * ((r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ)) := by
          dsimp only [C]
          calc (Nat.totient q1 : ℝ) *
                ((totientRatio ℓ : ℝ) + (d : ℝ) * ((totientRatio ℓ' : ℝ) / (r : ℝ)))
              ≤ (Nat.totient q1 : ℝ) * (pref * ((r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ))) :=
                mul_le_mul_of_nonneg_left hbdry_pref hprimF_pos.le
            _ = ((Nat.totient q1 : ℝ) * pref) *
                  ((r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ)) := by ring
        linarith
      have hsieve := sieve_tripleCount_lower_bound (F := F) hr_pos hr_dvd hℓ_pos hℓ_dvd
        hℓ'_pos hℓ'_dvd f₁ f₂
      dsimp only at hsieve
      set σ₁ : ℝ := ∑ p ∈ P₁, (1 - 1 / (p : ℝ))
      set σ₂ : ℝ := ∑ p ∈ P₂, (1 - 1 / (p : ℝ))
      have hσ_sum : σ₁ + σ₂ = (((P₁.card + P₂.card : ℕ) : ℝ) - 1) + δ := by
        dsimp only [σ₁, σ₂, δ]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_add]
        ring
      have hσ₁_nn : 0 ≤ σ₁ := Finset.sum_nonneg fun p hp ↦ by
        have hp_p : (p : ℕ).Prime := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        rw [sub_nonneg, div_le_one hp0]; linarith
      have hσ₂_nn : 0 ≤ σ₂ := Finset.sum_nonneg fun p hp ↦ by
        have hp_p : (p : ℕ).Prime := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        rw [sub_nonneg, div_le_one hp0]; linarith
      have hδS : δ * S_sieve = (σ₁ + σ₂) + δ := by
        dsimp only [S_sieve]
        rw [hσ_sum]
        field_simp [hδ.ne']
        ring
      have hq_eq_sq : (q : ℝ) = Real.sqrt q * Real.sqrt q :=
        (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
      set err₁ : ℝ := (d : ℝ) * (Wℓ : ℝ) * ((r : ℝ) * (WR : ℝ) - 1) * Real.sqrt q +
        2 * (d : ℝ) * (Wℓ : ℝ)
      set c₁ : ℝ := if d = 1 then 1 else (d : ℝ) * Real.sqrt q
      set err₂ : ℝ := ((Wℓ : ℝ) - 1) * ((r : ℝ) * (WR : ℝ)) * (d : ℝ) * Real.sqrt q +
        (r : ℝ) * (WR : ℝ) * c₁ + (r : ℝ) * (WR : ℝ)
      have hsum1_ge :
          -C * σ₁ * err₁ ≤
          ∑ p ∈ P₁, ((tripleCount r f₁ f₂ (ℓ * p) ℓ' : ℝ) -
            (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ)) := by
        have hrew : -C * σ₁ * err₁ =
            ∑ p ∈ P₁, (-(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) * err₁) := by
          dsimp only [C, σ₁]
          rw [show -((Nat.totient q1 : ℝ) * pref) * (∑ p ∈ P₁, (1 - 1 / (p : ℝ))) * err₁ =
              (∑ p ∈ P₁, (1 - 1 / (p : ℝ))) * (-(Nat.totient q1 : ℝ) * pref * err₁) by ring,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hrew]
        exact Finset.sum_le_sum fun p hp ↦
          sieve_diff1_re_lower_bound hq hr_pos hr_dvd hℓ_pos hℓ_dvd hℓ'_pos hℓ'_dvd hp
            hdeg hdenom hnonmon'
      have hsum2_ge :
          -C * σ₂ * err₂ ≤
          ∑ p ∈ P₂, ((tripleCount r f₁ f₂ ℓ (ℓ' * p) : ℝ) -
            (1 - 1 / (p : ℝ)) * (tripleCount r f₁ f₂ ℓ ℓ' : ℝ)) := by
        have hrew : -C * σ₂ * err₂ =
            ∑ p ∈ P₂, (-(Nat.totient q1 : ℝ) * (pref * (1 - 1 / (p : ℝ))) * err₂) := by
          dsimp only [C, σ₂]
          rw [show -((Nat.totient q1 : ℝ) * pref) * (∑ p ∈ P₂, (1 - 1 / (p : ℝ))) * err₂ =
              (∑ p ∈ P₂, (1 - 1 / (p : ℝ))) * (-(Nat.totient q1 : ℝ) * pref * err₂) by ring,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hrew]
        exact Finset.sum_le_sum fun p hp ↦
          sieve_diff2_re_lower_bound hq hr_pos hr_dvd hℓ_pos hℓ_dvd hℓ'_pos hℓ'_dvd hp
            hdeg hdenom hnonmon'
      by_cases hd_eq1 : d = 1
      · set A : ℝ := (r : ℝ) * (WR : ℝ)
        set M : ℝ := (Wℓ : ℝ) * A
        have hA1 : 1 ≤ A := by
          dsimp only [A]
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ (r : ℝ) * (WR : ℝ) := mul_le_mul hr1 hWR1 zero_le_one (by positivity)
        have hM1 : 1 ≤ M := by
          dsimp only [M]
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ (Wℓ : ℝ) * A := mul_le_mul hWℓ1 hA1 zero_le_one (by positivity)
        have hSM_lt : S_sieve * M < Real.sqrt q := by
          have hid : S_sieve * M = (r : ℝ) * (d : ℝ) * S_sieve * (Wℓ : ℝ) * (WR : ℝ) := by
            dsimp only [M, A]; rw [hd_eq1]; push_cast; ring
          exact hid ▸ hbound
        have hq_gt_SM : S_sieve * M * Real.sqrt q < (q : ℝ) :=
          calc S_sieve * M * Real.sqrt q < Real.sqrt q * Real.sqrt q :=
                mul_lt_mul_of_pos_right hSM_lt hsqrt_pos
            _ = (q : ℝ) := hq_eq_sq.symm
        have htriple_1 :
            C * ((q : ℝ) - (M - A) * Real.sqrt q - (2 * A + (Wℓ : ℝ))) ≤
            (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
          have hdeg1 : f₁.totalDegree + f₂.totalDegree = 1 := hd_eq1 ▸ hdeg
          have hlow1 := charSumOnDenom_re_lower_bound_deg1 hq hr_pos hr_dvd hℓ_pos hℓ_dvd
            hℓ'_pos hℓ'_dvd hdeg1 hdenom hnonmon'
          have hid1 : (pref * (Nat.totient q1 : ℝ)) *
              ((q : ℝ) - A - ((Wℓ : ℝ) - 1) * A * Real.sqrt q) -
              C * (A + (Wℓ : ℝ)) =
              C * ((q : ℝ) - (M - A) * Real.sqrt q - (2 * A + (Wℓ : ℝ))) := by
            dsimp only [C, M]; ring
          have hct1 : (charSumOnDenom r f₁ f₂ ℓ ℓ').re - C * (A + (Wℓ : ℝ)) ≤
              (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
            have hbd : (r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ) = A + (Wℓ : ℝ) := by
              dsimp only [A]; rw [hd_eq1]; push_cast; ring
            rw [← hbd]
            exact hchar_triple
          linarith only [hlow1, hid1, hct1]
        have herr₁_eq : err₁ = (M - (Wℓ : ℝ)) * Real.sqrt q + 2 * (Wℓ : ℝ) := by
          dsimp only [err₁, M, A]; rw [hd_eq1]; push_cast; ring
        have herr₂_eq : err₂ = (M - A) * Real.sqrt q + 2 * A := by
          dsimp only [err₂, c₁, M, A]; simp only [hd_eq1, ↓reduceIte, Nat.cast_one]; ring
        have hconst_AM : 2 * A + (Wℓ : ℝ) ≤ S_sieve * A * M := by
          by_cases hrWR1 : r * WR = 1
          · have hr_eq1 : r = 1 := Nat.eq_one_of_mul_eq_one_right hrWR1
            have hWR_eq1 : WR = 1 := Nat.eq_one_of_mul_eq_one_left hrWR1
            by_cases hWℓ_eq1 : Wℓ = 1
            · have ht2 : 2 ≤ P₁.card + P₂.card := hrWW_eq1_imp hr_eq1 hWℓ_eq1 hWR_eq1
              have ht2_r : (2 : ℝ) ≤ ((P₁.card + P₂.card : ℕ) : ℝ) := by exact_mod_cast ht2
              have hdiv1 : 1 ≤ (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ :=
                (one_le_div hδ).mpr (by linarith only [ht2_r, hδ_le1])
              have hS3 : 3 ≤ S_sieve := by dsimp only [S_sieve]; linarith only [hdiv1]
              have hA_eq1 : A = 1 := by dsimp only [A]; rw [hr_eq1, hWR_eq1]; norm_num
              have hW_r1 : (Wℓ : ℝ) = 1 := by exact_mod_cast hWℓ_eq1
              have hM_eq1 : M = 1 := by dsimp only [M]; rw [hW_r1, hA_eq1]; norm_num
              rw [hA_eq1, hW_r1, hM_eq1]
              linarith only [hS3]
            · have hWℓ2 : (2 : ℝ) ≤ (Wℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ Wℓ)
              have h1 : 2 * A ≤ A * M := by
                dsimp only [M]
                calc 2 * A = A * (2 * 1) := by ring
                  _ ≤ A * ((Wℓ : ℝ) * A) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hWℓ2 hA1 zero_le_one (by linarith only [hWℓ2]))
                      (by linarith only [hA1])
              have h2 : (Wℓ : ℝ) ≤ A * M := by
                dsimp only [M]
                calc (Wℓ : ℝ) = 1 * ((Wℓ : ℝ) * 1) := by ring
                  _ ≤ A * ((Wℓ : ℝ) * A) :=
                    mul_le_mul hA1 (mul_le_mul_of_nonneg_left hA1 (by linarith only [hWℓ2]))
                      (by linarith only [hWℓ2]) (by linarith only [hA1])
              have h3 : 2 * (A * M) ≤ S_sieve * (A * M) :=
                mul_le_mul_of_nonneg_right hS_ge2
                  (mul_nonneg (by linarith only [hA1]) (by linarith only [hM1]))
              linarith only [h1, h2, h3, show S_sieve * (A * M) = S_sieve * A * M by ring]
          · have hrWR2 : 2 ≤ r * WR := by
              have : 1 ≤ r * WR := Nat.mul_pos hr_pos hWR_pos
              omega
            have hA2 : (2 : ℝ) ≤ A := by dsimp only [A]; exact_mod_cast hrWR2
            have h1 : 2 * A ≤ A * M := by
              dsimp only [M]
              calc 2 * A = A * (1 * 2) := by ring
                _ ≤ A * ((Wℓ : ℝ) * A) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hWℓ1 hA2 (by norm_num) (by linarith only [hWℓ1]))
                    (by linarith only [hA1])
            have h2 : (Wℓ : ℝ) ≤ A * M := by
              dsimp only [M]
              calc (Wℓ : ℝ) = 1 * ((Wℓ : ℝ) * 1) := by ring
                _ ≤ A * ((Wℓ : ℝ) * A) :=
                  mul_le_mul hA1 (mul_le_mul_of_nonneg_left hA1 (by linarith only [hWℓ1]))
                    (by linarith only [hWℓ1]) (by linarith only [hA1])
            have h3 : 2 * (A * M) ≤ S_sieve * (A * M) :=
              mul_le_mul_of_nonneg_right hS_ge2
                (mul_nonneg (by linarith only [hA1]) (by linarith only [hM1]))
            linarith only [h1, h2, h3, show S_sieve * (A * M) = S_sieve * A * M by ring]
        have hL1_pos : 0 <
            δ * ((q : ℝ) - (M - A) * Real.sqrt q - (2 * A + (Wℓ : ℝ))) -
              σ₁ * err₁ - σ₂ * err₂ := by
          rw [herr₁_eq, herr₂_eq]
          have hid :
              δ * ((q : ℝ) - (M - A) * Real.sqrt q - (2 * A + (Wℓ : ℝ))) -
                σ₁ * ((M - (Wℓ : ℝ)) * Real.sqrt q + 2 * (Wℓ : ℝ)) -
                σ₂ * ((M - A) * Real.sqrt q + 2 * A) =
              δ * ((q : ℝ) - S_sieve * M * Real.sqrt q) +
                ((δ + σ₂) * A + σ₁ * (Wℓ : ℝ)) * (Real.sqrt q - S_sieve * M) +
                δ * (S_sieve * A * M - (2 * A + (Wℓ : ℝ))) +
                σ₁ * (S_sieve * (Wℓ : ℝ) * M - 2 * (Wℓ : ℝ)) +
                σ₂ * (S_sieve * A * M - 2 * A) := by
            linear_combination M * Real.sqrt q * hδS
          rw [hid]
          have ht1 : 0 < δ * ((q : ℝ) - S_sieve * M * Real.sqrt q) :=
            mul_pos hδ (sub_pos.mpr hq_gt_SM)
          have ht2 : 0 ≤ ((δ + σ₂) * A + σ₁ * (Wℓ : ℝ)) * (Real.sqrt q - S_sieve * M) :=
            mul_nonneg (add_nonneg (mul_nonneg (add_nonneg hδ.le hσ₂_nn) (by linarith only [hA1]))
              (mul_nonneg hσ₁_nn (by linarith only [hWℓ1]))) (sub_nonneg.mpr hSM_lt.le)
          have ht3 : 0 ≤ δ * (S_sieve * A * M - (2 * A + (Wℓ : ℝ))) :=
            mul_nonneg hδ.le (sub_nonneg.mpr hconst_AM)
          have ht4 : 0 ≤ σ₁ * (S_sieve * (Wℓ : ℝ) * M - 2 * (Wℓ : ℝ)) := by
            have hle : 2 * (Wℓ : ℝ) ≤ S_sieve * (Wℓ : ℝ) * M := by
              calc 2 * (Wℓ : ℝ) = 2 * (Wℓ : ℝ) * 1 := by ring
                _ ≤ S_sieve * (Wℓ : ℝ) * M :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hS_ge2 (by linarith only [hWℓ1])) hM1
                    zero_le_one (mul_nonneg (by linarith only [hS_ge2]) (by linarith only [hWℓ1]))
            exact mul_nonneg hσ₁_nn (sub_nonneg.mpr hle)
          have ht5 : 0 ≤ σ₂ * (S_sieve * A * M - 2 * A) := by
            have hle : 2 * A ≤ S_sieve * A * M := by
              calc 2 * A = 2 * A * 1 := by ring
                _ ≤ S_sieve * A * M :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hS_ge2 (by linarith only [hA1])) hM1
                    zero_le_one (mul_nonneg (by linarith only [hS_ge2]) (by linarith only [hA1]))
            exact mul_nonneg hσ₂_nn (sub_nonneg.mpr hle)
          linarith only [ht1, ht2, ht3, ht4, ht5]
        have hpos_C : 0 < C *
            (δ * ((q : ℝ) - (M - A) * Real.sqrt q - (2 * A + (Wℓ : ℝ))) -
              σ₁ * err₁ - σ₂ * err₂) := mul_pos hC_pos hL1_pos
        have hmul_t := mul_le_mul_of_nonneg_left htriple_1 hδ.le
        have hcomb : C *
            (δ * ((q : ℝ) - (M - A) * Real.sqrt q - (2 * A + (Wℓ : ℝ))) -
              σ₁ * err₁ - σ₂ * err₂) ≤
            (tripleCount r f₁ f₂ q1 (q1 / r) : ℝ) := by
          calc C * (δ * ((q : ℝ) - (M - A) * Real.sqrt q - (2 * A + (Wℓ : ℝ))) -
                σ₁ * err₁ - σ₂ * err₂)
              = δ * (C * ((q : ℝ) - (M - A) * Real.sqrt q - (2 * A + (Wℓ : ℝ)))) +
                  (-C * σ₁ * err₁) + (-C * σ₂ * err₂) := by ring
            _ ≤ _ := by linarith only [hmul_t, hsum1_ge, hsum2_ge, hsieve]
        have htriple_pos_r : (0 : ℝ) < (tripleCount r f₁ f₂ q1 (q1 / r) : ℝ) :=
          lt_of_lt_of_le hpos_C hcomb
        exact_mod_cast htriple_pos_r
      · have hd2_nat : 2 ≤ d := by omega
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2_nat
        set A : ℝ := (r : ℝ) * (WR : ℝ)
        set B : ℝ := (d : ℝ) * (Wℓ : ℝ)
        set M : ℝ := (r : ℝ) * (d : ℝ) * (Wℓ : ℝ) * (WR : ℝ)
        have hA1 : 1 ≤ A := by
          dsimp only [A]
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ (r : ℝ) * (WR : ℝ) := mul_le_mul hr1 hWR1 zero_le_one (by positivity)
        have hB2 : 2 ≤ B := by
          dsimp only [B]
          calc (2 : ℝ) = 2 * 1 := by norm_num
            _ ≤ (d : ℝ) * (Wℓ : ℝ) := mul_le_mul hd2 hWℓ1 zero_le_one (by positivity)
        have hSM_lt : S_sieve * M < Real.sqrt q := by
          have hid : S_sieve * M = (r : ℝ) * (d : ℝ) * S_sieve * (Wℓ : ℝ) * (WR : ℝ) := by
            dsimp only [M]; ring
          exact hid ▸ hbound
        have hq_gt_SM : S_sieve * M * Real.sqrt q < (q : ℝ) :=
          calc S_sieve * M * Real.sqrt q < Real.sqrt q * Real.sqrt q :=
                mul_lt_mul_of_pos_right hSM_lt hsqrt_pos
            _ = (q : ℝ) := hq_eq_sq.symm
        have htriple_2 :
            C * ((q : ℝ) - (M - (d : ℝ)) * Real.sqrt q - ((d : ℝ) + A + B)) ≤
            (tripleCount r f₁ f₂ ℓ ℓ' : ℝ) := by
          have hlow2 := charSumOnDenom_re_lower_bound hq hr_pos hr_dvd hℓ_pos hℓ_dvd
            hℓ'_pos hℓ'_dvd hdeg hdenom hnonmon'
          have hid2 : (pref * (Nat.totient q1 : ℝ)) *
              ((q : ℝ) - (d : ℝ) -
                (d : ℝ) * ((r : ℝ) * (Wℓ : ℝ) * (WR : ℝ) - 1) * Real.sqrt q) -
              C * ((r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ)) =
              C * ((q : ℝ) - (M - (d : ℝ)) * Real.sqrt q - ((d : ℝ) + A + B)) := by
            dsimp only [C, M, A, B]; ring
          linarith only [hlow2, hid2, hchar_triple]
        have herr₁_le : err₁ ≤ M * Real.sqrt q := by
          have hdiff : M * Real.sqrt q - err₁ = B * (Real.sqrt q - 2) := by
            dsimp only [err₁, M, B]; ring
          have hnn : 0 ≤ B * (Real.sqrt q - 2) :=
            mul_nonneg (by linarith only [hB2]) (by linarith only [hsqrt_gt2])
          linarith only [hdiff, hnn]
        have herr₂_eq : err₂ = M * Real.sqrt q + A := by
          dsimp only [err₂, c₁, M, A]; simp only [hd_eq1, ↓reduceIte]; ring
        have hK_nn : 0 ≤ δ * ((d : ℝ) * M - ((d : ℝ) + A + B)) +
            σ₁ * (d : ℝ) * M + σ₂ * ((d : ℝ) * M - A) := by
          by_cases hrWW1 : r * Wℓ * WR = 1
          · have hrW : r * Wℓ = 1 := Nat.eq_one_of_mul_eq_one_right hrWW1
            have hr_eq1 : r = 1 := Nat.eq_one_of_mul_eq_one_right hrW
            have hWℓ_eq1 : Wℓ = 1 := Nat.eq_one_of_mul_eq_one_left hrW
            have hWR_eq1 : WR = 1 := Nat.eq_one_of_mul_eq_one_left hrWW1
            have ht2 : 2 ≤ P₁.card + P₂.card := hrWW_eq1_imp hr_eq1 hWℓ_eq1 hWR_eq1
            have ht2_r : (2 : ℝ) ≤ ((P₁.card + P₂.card : ℕ) : ℝ) := by exact_mod_cast ht2
            have hσ_ge : 1 + δ ≤ σ₁ + σ₂ := by linarith only [ht2_r, hσ_sum]
            have hA_eq1 : A = 1 := by dsimp only [A]; rw [hr_eq1, hWR_eq1]; norm_num
            have hB_eqd : B = (d : ℝ) := by
              dsimp only [B]; rw [show (Wℓ : ℝ) = 1 by exact_mod_cast hWℓ_eq1]; ring
            have hM_eqd : M = (d : ℝ) := by
              dsimp only [M]; rw [hr_eq1, hWℓ_eq1, hWR_eq1]; push_cast; ring
            rw [hA_eq1, hB_eqd, hM_eqd]
            have hd_sq4 : (4 : ℝ) ≤ (d : ℝ) * (d : ℝ) := by
              calc (4 : ℝ) = 2 * 2 := by norm_num
                _ ≤ (d : ℝ) * (d : ℝ) :=
                  mul_le_mul hd2 hd2 (by norm_num) (by linarith only [hd2])
            have hd_quad : (-1 : ℝ) ≤ (d : ℝ) * (d : ℝ) - ((d : ℝ) + 1 + (d : ℝ)) := by
              have hnn : 0 ≤ ((d : ℝ) - 2) * (d : ℝ) :=
                mul_nonneg (by linarith only [hd2]) (by linarith only [hd2])
              linarith only [hnn, show (d : ℝ) * (d : ℝ) - ((d : ℝ) + 1 + (d : ℝ)) =
                ((d : ℝ) - 2) * (d : ℝ) - 1 by ring]
            have ht_δ : -δ ≤ δ * ((d : ℝ) * (d : ℝ) - ((d : ℝ) + 1 + (d : ℝ))) := by
              have hle := mul_le_mul_of_nonneg_left hd_quad hδ.le
              linarith only [hle]
            have ht_σ₁ : 3 * σ₁ ≤ σ₁ * (d : ℝ) * (d : ℝ) := by
              rw [mul_assoc]
              have hle := mul_le_mul_of_nonneg_left
                (by linarith only [hd_sq4] : (3 : ℝ) ≤ (d : ℝ) * (d : ℝ)) hσ₁_nn
              linarith only [hle]
            have ht_σ₂ : 3 * σ₂ ≤ σ₂ * ((d : ℝ) * (d : ℝ) - 1) := by
              have hle := mul_le_mul_of_nonneg_left
                (by linarith only [hd_sq4] : (3 : ℝ) ≤ (d : ℝ) * (d : ℝ) - 1) hσ₂_nn
              linarith only [hle]
            linarith only [hσ_ge, ht_δ, ht_σ₁, ht_σ₂, hδ]
          · have hrWW2 : 2 ≤ r * Wℓ * WR := by
              have : 1 ≤ r * Wℓ * WR := Nat.mul_pos (Nat.mul_pos hr_pos hWℓ_pos) hWR_pos
              omega
            have hdAB_le : (d : ℝ) + A + B ≤ (d : ℝ) * M ∧ A ≤ (d : ℝ) * M := by
              by_cases hrWR1 : r * WR = 1
              · have hr_eq1 : r = 1 := Nat.eq_one_of_mul_eq_one_right hrWR1
                have hWR_eq1 : WR = 1 := Nat.eq_one_of_mul_eq_one_left hrWR1
                have hWℓ2 : (2 : ℝ) ≤ (Wℓ : ℝ) := by
                  have : 2 ≤ Wℓ := by rw [hr_eq1, hWR_eq1] at hrWW2; omega
                  exact_mod_cast this
                have hA_eq1 : A = 1 := by dsimp only [A]; rw [hr_eq1, hWR_eq1]; norm_num
                have hBM : B = M := by dsimp only [B, M]; rw [hr_eq1, hWR_eq1]; push_cast; ring
                have h2d_le_M : 2 * (d : ℝ) ≤ M := by
                  rw [← hBM]; dsimp only [B]
                  calc 2 * (d : ℝ) = (d : ℝ) * 2 := by ring
                    _ ≤ (d : ℝ) * (Wℓ : ℝ) :=
                      mul_le_mul_of_nonneg_left hWℓ2 (by linarith only [hd2])
                have h2M_le_dM : 2 * M ≤ (d : ℝ) * M :=
                  mul_le_mul_of_nonneg_right hd2 (by linarith only [h2d_le_M, hd2])
                exact ⟨by linarith only [hA_eq1, hBM, h2d_le_M, h2M_le_dM, hd2],
                  by linarith only [hA_eq1, h2d_le_M, h2M_le_dM, hd2]⟩
              · have hrWR2 : 2 ≤ r * WR := by
                  have : 1 ≤ r * WR := Nat.mul_pos hr_pos hWR_pos
                  omega
                have hA2 : (2 : ℝ) ≤ A := by dsimp only [A]; exact_mod_cast hrWR2
                have hAB_eq : A * B = M := by dsimp only [A, B, M]; ring
                have hAB_le_M : A + B ≤ M := by
                  have h1 : (1 : ℝ) ≤ (A - 1) * (B - 1) :=
                    calc (1 : ℝ) = 1 * 1 := by norm_num
                      _ ≤ (A - 1) * (B - 1) :=
                        mul_le_mul (by linarith only [hA2]) (by linarith only [hB2])
                          zero_le_one (by linarith only [hA2])
                  linarith only [h1, hAB_eq,
                    show (A - 1) * (B - 1) = A * B - A - B + 1 by ring]
                have hd_le_B : (d : ℝ) ≤ B := by
                  dsimp only [B]
                  calc (d : ℝ) = (d : ℝ) * 1 := by ring
                    _ ≤ (d : ℝ) * (Wℓ : ℝ) :=
                      mul_le_mul_of_nonneg_left hWℓ1 (by linarith only [hd2])
                have hM_nn : 0 ≤ M := by linarith only [hAB_le_M, hA2, hB2]
                have h2M_le_dM : 2 * M ≤ (d : ℝ) * M :=
                  mul_le_mul_of_nonneg_right hd2 hM_nn
                exact ⟨by linarith only [hAB_le_M, hd_le_B, h2M_le_dM, hA2],
                  by linarith only [hA2, hB2, hAB_le_M, h2M_le_dM]⟩
            have ht1 : 0 ≤ δ * ((d : ℝ) * M - ((d : ℝ) + A + B)) :=
              mul_nonneg hδ.le (sub_nonneg.mpr hdAB_le.1)
            have ht2 : 0 ≤ σ₁ * (d : ℝ) * M := by
              have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
              exact mul_nonneg (mul_nonneg hσ₁_nn (by linarith only [hd2])) hM_nn
            have ht3 : 0 ≤ σ₂ * ((d : ℝ) * M - A) :=
              mul_nonneg hσ₂_nn (sub_nonneg.mpr hdAB_le.2)
            linarith only [ht1, ht2, ht3]
        have hL2_pos : 0 <
            δ * ((q : ℝ) - (M - (d : ℝ)) * Real.sqrt q - ((d : ℝ) + A + B)) -
              σ₁ * err₁ - σ₂ * err₂ := by
          have hσ₁_step : σ₁ * err₁ ≤ σ₁ * (M * Real.sqrt q) :=
            mul_le_mul_of_nonneg_left herr₁_le hσ₁_nn
          rw [herr₂_eq]
          have hid :
              δ * ((q : ℝ) - (M - (d : ℝ)) * Real.sqrt q - ((d : ℝ) + A + B)) -
                σ₁ * (M * Real.sqrt q) - σ₂ * (M * Real.sqrt q + A) =
              δ * ((q : ℝ) - S_sieve * M * Real.sqrt q) +
                δ * (d : ℝ) * (Real.sqrt q - S_sieve * M) +
                (δ * ((d : ℝ) * M - ((d : ℝ) + A + B)) +
                  σ₁ * (d : ℝ) * M + σ₂ * ((d : ℝ) * M - A)) := by
            linear_combination (M * Real.sqrt q + (d : ℝ) * M) * hδS
          have ht1 : 0 < δ * ((q : ℝ) - S_sieve * M * Real.sqrt q) :=
            mul_pos hδ (sub_pos.mpr hq_gt_SM)
          have ht2 : 0 ≤ δ * (d : ℝ) * (Real.sqrt q - S_sieve * M) :=
            mul_nonneg (mul_nonneg hδ.le (by linarith only [hd2])) (sub_nonneg.mpr hSM_lt.le)
          linarith only [hσ₁_step, hid, ht1, ht2, hK_nn]
        have hpos_C : 0 < C *
            (δ * ((q : ℝ) - (M - (d : ℝ)) * Real.sqrt q - ((d : ℝ) + A + B)) -
              σ₁ * err₁ - σ₂ * err₂) := mul_pos hC_pos hL2_pos
        have hmul_t := mul_le_mul_of_nonneg_left htriple_2 hδ.le
        have hcomb : C *
            (δ * ((q : ℝ) - (M - (d : ℝ)) * Real.sqrt q - ((d : ℝ) + A + B)) -
              σ₁ * err₁ - σ₂ * err₂) ≤
            (tripleCount r f₁ f₂ q1 (q1 / r) : ℝ) := by
          calc C * (δ * ((q : ℝ) - (M - (d : ℝ)) * Real.sqrt q - ((d : ℝ) + A + B)) -
                σ₁ * err₁ - σ₂ * err₂)
              = δ * (C * ((q : ℝ) - (M - (d : ℝ)) * Real.sqrt q - ((d : ℝ) + A + B))) +
                  (-C * σ₁ * err₁) + (-C * σ₂ * err₂) := by ring
            _ ≤ _ := by linarith only [hmul_t, hsum1_ge, hsum2_ge, hsieve]
        have htriple_pos_r : (0 : ℝ) < (tripleCount r f₁ f₂ q1 (q1 / r) : ℝ) :=
          lt_of_lt_of_le hpos_C hcomb
        exact_mod_cast htriple_pos_r
  obtain ⟨f₁, f₂, hf₂, _, hf_eq, hdeg, hdenom, _⟩ := hDelta
  have hpos : 0 < tripleCount r f₁ f₂ q1 (q1 / r) := hpos_of f₁ f₂ hf₂ hf_eq hdeg hdenom
  have hmem : q ∈ mathfrakB r f := by
    rw [hf_eq]
    exact tripleCount_card_sub_one_pos_imp_mem_mathfrakB hr_pos hr_dvd hf₂ hpos
  exact ⟨hpos_of, hmem⟩

end CohenHuczynskaSieve

end Papers.arxiv_2410_03836
