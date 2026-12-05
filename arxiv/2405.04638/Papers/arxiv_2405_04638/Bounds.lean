module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Jonathan Jedwab, Laura
   Johnson, "Additive triples in groups of odd prime order", arXiv:2405.04638,
   https://arxiv.org/abs/2405.04638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04638.Defs
public import Papers.arxiv_2405_04638.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Establishing the Lower and Upper Bounds on `r(A, B, B)`

Formalizes Section 3 of Sophie Huczynska, Jonathan Jedwab, and Laura Johnson,
*Additive triples in groups of odd prime order* (`arXiv:2405.04638`), establishing
`tripleLower p (#A) (#B) ≤ addTripleCount A B B ≤ tripleUpper p (#A) (#B)` for all nonempty
proper subsets `A, B ⊆ ZMod p` when `p` is an odd prime.

## Main declarations

- `Papers.arxiv_2405_04638.tripleLower_le_addTripleCount`: lower bound
  `f(|A|, |B|) ≤ r(A, B, B)` via Proposition 2.1(ii) and Pollard's theorem.
- `Papers.arxiv_2405_04638.tripleLower_compl_add_tripleUpper_eq`: the complement-duality
  identity linking `f(p - s, p - t)` and `g(s, t)`.
- `Papers.arxiv_2405_04638.tripleLower_le_addTripleCount_le_tripleUpper`: Theorem 3.1,
  `f(s, t) ≤ r(A, B, B) ≤ g(s, t)`.

## Source correspondence

Corresponds to `HucyznskaJedwabJohnson.tex`:
- Section 3 (`eqn:lowerbound`): `tripleLower_le_addTripleCount`
- Section 3 (`eqn:upperbound`, lines 290–319): `tripleLower_compl_add_tripleUpper_eq`,
  `addTripleCount_le_tripleUpper`
- Section 3 (`thm:fg`): `tripleLower_le_addTripleCount_le_tripleUpper`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04638

open Finset

section SectionBounds

private lemma pollard_addTripleCount_bridge {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {j : ℕ} (hj : j ≤ min (#A) (#B)) :
    j * min p (#A + #B - j) ≤ addTripleCount A B B + j * (p - #B) := by
  have hp_card : Fintype.card (ZMod p) = p := ZMod.card p
  have hcompl : #Bᶜ = p - #B := by
    rw [Finset.card_compl, hp_card]
  have hterm : ∀ i ∈ Finset.Icc 1 j, #(A.popularAdd B i) ≤ #(A.popularAdd B i ∩ B) + (p - #B) :=
    fun i _ ↦ by
      have hsub : A.popularAdd B i ⊆ (A.popularAdd B i ∩ B) ∪ Bᶜ := by
        intro x hx
        by_cases hxB : x ∈ B
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hxB)
      calc #(A.popularAdd B i)
          ≤ #((A.popularAdd B i ∩ B) ∪ Bᶜ) := Finset.card_le_card hsub
        _ ≤ #(A.popularAdd B i ∩ B) + #Bᶜ := Finset.card_union_le _ _
        _ = #(A.popularAdd B i ∩ B) + (p - #B) := by rw [hcompl]
  have hsum : ∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i) ≤
      ∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i ∩ B) + j * (p - #B) := by
    calc ∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i)
        ≤ ∑ i ∈ Finset.Icc 1 j, (#(A.popularAdd B i ∩ B) + (p - #B)) :=
          Finset.sum_le_sum hterm
      _ = ∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i ∩ B) +
            ∑ _i ∈ Finset.Icc 1 j, (p - #B) := Finset.sum_add_distrib
      _ = ∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i ∩ B) + j * (p - #B) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hpol := pollard_zmod hj
  have hprop := sum_Icc_card_popularAdd_inter_le A B j
  omega

private lemma ceil_half_mul_compl_eq (m : ℕ) :
    ((m + 1) / 2) * (m - (m + 1) / 2) = m ^ 2 / 4 := by
  set q := m / 2
  have hq : m = 2 * q + m % 2 := (Nat.div_add_mod m 2).symm
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hm' : m = 2 * q := by omega
    have hj : (m + 1) / 2 = q := by omega
    have hsub : m - q = q := by omega
    rw [hj, hsub, hm']
    have hsq : (2 * q) ^ 2 = 4 * (q * q) := by ring
    rw [hsq]
    omega
  · have hm' : m = 2 * q + 1 := by omega
    have hj : (m + 1) / 2 = q + 1 := by omega
    have hsub : m - (q + 1) = q := by omega
    rw [hj, hsub, hm']
    have hsq : (2 * q + 1) ^ 2 = 4 * ((q + 1) * q) + 1 := by ring
    rw [hsq]
    omega

/-- **Claim (`eqn:lowerbound`)**: for odd prime `p` and subsets `A, B ⊆ ZMod p` with
`1 ≤ #A, #B ≤ p - 1`, `f(|A|, |B|) ≤ r(A, B, B)`. -/
theorem tripleLower_le_addTripleCount {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {A B : Finset (ZMod p)} (hA1 : 1 ≤ #A) (hAp : #A ≤ p - 1) (hB1 : 1 ≤ #B) (hBp : #B ≤ p - 1) :
    tripleLower p (#A) (#B) ≤ addTripleCount A B B := by
  set s := #A
  set t := #B
  by_cases h₁ : 2 * t + s ≤ p + 1
  · rw [tripleLower_of_le h₁]
    exact Nat.zero_le _
  · by_cases h₂ : 2 * t + 2 ≤ p + s
    · rw [tripleLower_of_mid (by omega) h₂]
      set m := s + 2 * t - p
      set j := (m + 1) / 2
      have hm2 : 2 ≤ m := by omega
      have hjA : j ≤ s := by omega
      have hjB : j ≤ t := by omega
      have hjmin : j ≤ min s t := le_min hjA hjB
      have hminp : s + t - j ≤ p := by omega
      have hbridge := pollard_addTripleCount_bridge hjmin
      change j * min p (s + t - j) ≤ addTripleCount A B B + j * (p - t) at hbridge
      rw [min_eq_right hminp] at hbridge
      have hdiff : j * (s + t - j) = j * (p - t) + j * (m - j) := by
        have hm_z : (m : ℤ) = s + 2 * t - p := by omega
        zify [show j ≤ s + t by omega, show t ≤ p by omega, show j ≤ m by omega]
        rw [hm_z]
        ring
      have hceil : j * (m - j) = m ^ 2 / 4 := ceil_half_mul_compl_eq m
      omega
    · rw [tripleLower_of_ge hp hA1 (by omega)]
      have h2tp : p + 1 ≤ 2 * t := by
        obtain ⟨k, rfl⟩ := hp
        omega
      have hs_le_t : s ≤ t := by omega
      have hmin_st : s ≤ min s t := le_min le_rfl hs_le_t
      have hbridge := pollard_addTripleCount_bridge hmin_st
      change s * min p (s + t - s) ≤ addTripleCount A B B + s * (p - t) at hbridge
      have hst_sub : s + t - s = t := by omega
      have hminp : min p (s + t - s) = t := by
        rw [hst_sub, min_eq_right (by omega)]
      rw [hminp] at hbridge
      have hmul : s * (2 * t - p) + s * (p - t) = s * t := by
        zify [show p ≤ 2 * t by omega, show t ≤ p by omega]
        ring
      omega

private lemma nat_div_four_add_ceil_eq {a b K : ℕ} (hK : 4 * K = a + b)
    (hmod : a % 4 = 0 ∨ a % 4 = 1) : a / 4 + (b + 3) / 4 = K := by
  rcases hmod with h | h <;> omega

private lemma sq_mod_four (N : ℕ) : N ^ 2 % 4 = 0 ∨ N ^ 2 % 4 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · left
    set q := N / 2
    have hq : N = 2 * q := by omega
    rw [hq]
    have hsq : (2 * q) ^ 2 = 4 * (q * q) := by ring
    rw [hsq]
    omega
  · right
    set q := N / 2
    have hq : N = 2 * q + 1 := by omega
    rw [hq]
    have hsq : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
    rw [hsq]
    omega

/-- Complement-duality identity from Section 3 (`eqn:upperbound`): for odd `p` and
`1 ≤ s, t ≤ p - 1`, `s * t + (p - t)^2 = s * (p - t) + f(p - s, p - t) + g(s, t)`. -/
theorem tripleLower_compl_add_tripleUpper_eq {p s t : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    s * t + (p - t) ^ 2 =
      s * (p - t) + tripleLower p (p - s) (p - t) + tripleUpper p s t := by
  have hps1 : 1 ≤ p - s := by omega
  have hpt1 : 1 ≤ p - t := by omega
  by_cases h₁ : 2 * t ≤ s
  · have hlow : tripleLower p (p - s) (p - t) = (p - s) * (2 * (p - t) - p) :=
      tripleLower_of_ge hp hps1 (by omega)
    have hupp : tripleUpper p s t = t ^ 2 := tripleUpper_of_le h₁
    rw [hlow, hupp]
    zify [show s ≤ p by omega, show t ≤ p by omega, show p ≤ 2 * (p - t) by omega]
    ring
  · by_cases h₂ : 2 * t + s + 1 ≤ 2 * p
    · rw [tripleUpper_of_mid (by omega) h₂]
      set N := 2 * p - s - 2 * t
      have hlow : tripleLower p (p - s) (p - t) = N ^ 2 / 4 := by
        by_cases h₃ : 2 * t + s + 1 = 2 * p
        · have hN1 : N = 1 := by omega
          rw [tripleLower_of_le (by omega), hN1]
          norm_num
        · by_cases h₄ : 2 * t = s + 1
          · rw [tripleLower_of_ge hp hps1 (by omega)]
            have hN_eq : N = 2 * (p - s) - 1 := by omega
            have h2pt : 2 * (p - t) - p = p - s - 1 := by omega
            rw [hN_eq, h2pt]
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hps1
            rw [hd]
            have h1 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
            have h2 : d + 1 - 1 = d := by omega
            have hsq : (2 * d + 1) ^ 2 = 4 * ((d + 1) * d) + 1 := by ring
            rw [h1, h2, hsq]
            omega
          · have hmid : tripleLower p (p - s) (p - t) =
                ((p - s) + 2 * (p - t) - p) ^ 2 / 4 :=
              tripleLower_of_mid (by omega) (by omega)
            have hNeq : (p - s) + 2 * (p - t) - p = N := by omega
            rwa [hNeq] at hmid
      rw [hlow]
      have h4ts : s ≤ 4 * t := by omega
      have hnonneg : s * (p - t) ≤ s * t + (p - t) ^ 2 := by
        have hpoly : (0 : ℤ) ≤ ((2 * (p : ℤ) - s - 2 * t) ^ 2 + s * (4 * (t : ℤ) - s)) := by
          have hs0 : (0 : ℤ) ≤ s := by positivity
          have h40 : (0 : ℤ) ≤ 4 * (t : ℤ) - s := by omega
          positivity
        zify [show t ≤ p by omega]
        linarith
      have hK : 4 * (s * t + (p - t) ^ 2 - s * (p - t)) = N ^ 2 + s * (4 * t - s) := by
        have hN_z : (N : ℤ) = 2 * p - s - 2 * t := by omega
        zify [hnonneg, show t ≤ p by omega, h4ts]
        rw [hN_z]
        ring
      have hdiv := nat_div_four_add_ceil_eq hK (sq_mod_four N)
      omega
    · have hlow : tripleLower p (p - s) (p - t) = 0 := tripleLower_of_le (by omega)
      have hupp : tripleUpper p s t = s * (2 * t - p) + (p - t) ^ 2 :=
        tripleUpper_of_ge hs1 hsp (by omega)
      rw [hlow, hupp]
      zify [show p ≤ 2 * t by omega, show t ≤ p by omega]
      ring

/-- Upper bound half of **Theorem 3.1**: `r(A, B, B) ≤ g(|A|, |B|)`. -/
theorem addTripleCount_le_tripleUpper {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {A B : Finset (ZMod p)} (hA1 : 1 ≤ #A) (hAp : #A ≤ p - 1) (hB1 : 1 ≤ #B) (hBp : #B ≤ p - 1) :
    addTripleCount A B B ≤ tripleUpper p (#A) (#B) := by
  have hp_card : Fintype.card (ZMod p) = p := ZMod.card p
  have hAc : #Aᶜ = p - #A := by rw [Finset.card_compl, hp_card]
  have hBc : #Bᶜ = p - #B := by rw [Finset.card_compl, hp_card]
  have hrel := addTripleCount_add_compl_add_eq A B
  rw [hBc] at hrel
  have hlow_compl : tripleLower p (#Aᶜ) (#Bᶜ) ≤ addTripleCount Aᶜ Bᶜ Bᶜ :=
    tripleLower_le_addTripleCount hp (by omega) (by omega) (by omega) (by omega)
  rw [hAc, hBc] at hlow_compl
  have hid := tripleLower_compl_add_tripleUpper_eq hp hA1 hAp hB1 hBp
  omega

/-- **Theorem 3.1**: for an odd prime `p` and subsets `A, B ⊆ ZMod p` with cardinalities
`s, t` satisfying `1 ≤ s, t ≤ p - 1`, `f(s, t) ≤ r(A, B, B) ≤ g(s, t)`. -/
theorem tripleLower_le_addTripleCount_le_tripleUpper {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {A B : Finset (ZMod p)} (hA1 : 1 ≤ #A) (hAp : #A ≤ p - 1) (hB1 : 1 ≤ #B) (hBp : #B ≤ p - 1) :
    tripleLower p (#A) (#B) ≤ addTripleCount A B B ∧
      addTripleCount A B B ≤ tripleUpper p (#A) (#B) :=
  ⟨tripleLower_le_addTripleCount hp hA1 hAp hB1 hBp,
    addTripleCount_le_tripleUpper hp hA1 hAp hB1 hBp⟩

end SectionBounds

end Papers.arxiv_2405_04638
