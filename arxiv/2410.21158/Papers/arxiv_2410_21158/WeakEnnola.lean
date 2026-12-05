module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jinwoo Choi and Dohyeong Kim, "On a weak form of Ennola's conjecture about certain cubic number
fields", arXiv:2410.21158 (published in Research in Number Theory, 2025, DOI:
10.1007/s40993-025-00627-9), https://arxiv.org/abs/2410.21158. Original paper copyright (c)
2024-2025 Jinwoo Choi and Dohyeong Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_21158.ConjectureTwo
public import Papers.arxiv_2410_21158.LatticeReduction
public import Papers.arxiv_2410_21158.NegativeIndices

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Weak Form of Ennola's Conjecture (`arXiv:2410.21158`, Theorem 1 and Unified Conjecture 2)

This module completes the formalization under standard Lean axioms of Jinwoo Choi and Dohyeong Kim,
*On a weak form of Ennola's conjecture about certain cubic number fields* (`arXiv:2410.21158`,
*Research in Number Theory*, 2025, DOI `10.1007/s40993-025-00627-9`):

1. **Unified Conjecture 2**: combines the positive Table 1 cases (`ConjectureTwo.lean`) and the
   negative-`a` regimes (`NegativeIndices.lean`) into `Ennola.conj2`.
2. **Special-line non-power obstructions**: rules out `m`-th powers (for odd `m ≥ 3` and
   sufficiently large `l`) along the three Eisenstein-norm-3 lines `(1, 1)`, `(-2, 1)`, and
   `(-1, 2)` via explicit low-degree Laurent identities and Proposition 1's general criterion, and
   assembles the complete short-coprime non-power theorem `Ennola.not_isPow_of_short_coprime`.
3. **Even-prime obstruction**: proves `Ennola.not_two_dvd_unitIndex_of_ge` (`2 ∤ unitIndex l` for
   all `l ≥ 300`) via real-embedding sign analysis and trace bounds for `√(ε(ε - 1))`.
4. **Theorem 1 (weak form of Ennola's conjecture)**: proves via Cauchy's theorem and Gauss
   reduction on index-`p` sublattices (`LatticeReduction.lean`) that for every prime `p ≥ 3`,
   `p ∤ unitIndex l` for all sufficiently large `l` (`Ennola.exists_not_dvd_unitIndex_of_prime`,
   `Ennola.weak_ennola_prime`), and consequently that for every `N : ℕ` (in particular `N ≥ 2`),
   `Nat.Coprime (unitIndex l) N.factorial` for all sufficiently large `l`
   (`Ennola.weak_ennola_factorial`), together with universal cubic-field versions.

## Main declarations

* `Ennola.fullF`, `Ennola.fullM`, `Ennola.fullN`, `Ennola.conj2`: unified Conjecture 2 across all
  non-special `(a, b) ∈ ℤ_{\neq 0} × ℤ_{\ge 1}`.
* `Ennola.not_isPow_one_one`, `Ennola.not_isPow_neg_two_one`, `Ennola.not_isPow_neg_one_two`,
  `Ennola.not_isPow_of_short_coprime`: non-power obstructions on the special lines and on every
  coprime pair with `0 ≤ b` and `1 ≤ a^2 + a*b + b^2 ≤ m`.
* `Ennola.not_two_dvd_unitIndex_of_ge`: `2 ∤ unitIndex l` for `l ≥ 300`.
* `Ennola.exists_not_dvd_unitIndex_of_prime`, `Ennola.weak_ennola_prime`,
  `Ennola.weak_ennola_prime_of_aeval`, `Ennola.weak_ennola_factorial`,
  `Ennola.weak_ennola_factorial_of_aeval`: Theorem 1 (weak form of Ennola's conjecture).

## Source correspondence

* `ennola_conjecture.tex`, `\section{Introduction}`:
  * Theorem 1 (`\label{thm1}`, lines 70--74; citing Theorem 2 of `\cite{Lou21}`):
    `Ennola.exists_not_dvd_unitIndex_of_prime`, `Ennola.weak_ennola_prime`,
    `Ennola.weak_ennola_prime_of_aeval`, `Ennola.weak_ennola_factorial`,
    `Ennola.weak_ennola_factorial_of_aeval`.
* `ennola_conjecture.tex`, `\section{Louboutin's conjectures}`:
  * Conjecture 2 (`\label{conj2}`, lines 159--163; citing Conjecture 20 of `\cite{Lou21}`):
    `Ennola.fullF`, `Ennola.fullM`, `Ennola.fullN`, `Ennola.conj2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_21158

open MvPolynomial
open scoped LaurentPolynomial NumberField

namespace Ennola

/-! ### 1. Unified Conjecture 2 -/

section UnifiedConjectureTwo

/-- The unified polynomial `F_{a,b}(X, Y) ∈ ℤ[X, Y]` for `(a, b) ∈ ℤ × ℕ`, returning
`Ennola.tableOneF a.toNat b` when `0 < a` and `Ennola.negF a b` when `a ≤ 0`. -/
def fullF (a : ℤ) (b : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if 0 < a then tableOneF a.toNat b else negF a b

/-- Unfolding formula for `Ennola.fullF`. -/
theorem fullF_def (a : ℤ) (b : ℕ) :
    fullF a b = if 0 < a then tableOneF a.toNat b else negF a b := by
  rw [fullF]

/-- The unified Table 2 weighted-degree bound `M_{a,b}` for `(a, b) ∈ ℤ × ℕ`. -/
def fullM (a : ℤ) (b : ℕ) : ℕ :=
  if 0 < a then tableTwoM a.toNat b else negM a b

/-- Unfolding formula for `Ennola.fullM`. -/
theorem fullM_def (a : ℤ) (b : ℕ) :
    fullM a b = if 0 < a then tableTwoM a.toNat b else negM a b := by
  rw [fullM]

/-- The unified Table 2 negative-degree exponent `N_{a,b}` for `(a, b) ∈ ℤ × ℕ`. -/
def fullN (a : ℤ) (b : ℕ) : ℕ :=
  if 0 < a then (min a.toNat b) ^ 2 else negN a b

/-- Unfolding formula for `Ennola.fullN`. -/
theorem fullN_def (a : ℤ) (b : ℕ) :
    fullN a b = if 0 < a then (min a.toNat b) ^ 2 else negN a b := by
  rw [fullN]

/-- Unified Conjecture 2 (Conjecture 20 of Louboutin): for every `(a, b) ∈ ℤ × ℕ` with `a ≠ 0`,
`1 ≤ b`, `a + b ≠ 0`, `a ≠ b`, `a ≠ -2 * b`, `b ≠ -2 * a`, and odd `m = a^2 + a*b + b^2 ≥ 5`,
`Ennola.fullF a b` has weighted degree at most `Ennola.fullM a b`, the perturbed Laurent polynomial
`G_{a,b,m}(T) = (fullF a b)(R_{a,b,m}(T), R_{-a,-b,m}(T))` has exact negative degree
`-Ennola.fullN a b < 0`, and `B_{a,b,m} = (fullM a b + fullN a b + 1) / 2 ≤ m`. -/
theorem conj2 {a : ℤ} {b : ℕ} (ha : a ≠ 0) (hb : 1 ≤ b) (hab : a + (b : ℤ) ≠ 0)
    (hne1 : a ≠ (b : ℤ)) (hne2 : a ≠ -2 * (b : ℤ)) (hne3 : (b : ℤ) ≠ -2 * a)
    (hodd : Odd (a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2)) :
    let m : ℕ := (a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2).toNat
    5 ≤ m ∧ Odd m ∧
      (∀ α ∈ (fullF a b).support,
        (α 0 : ℤ) * maxExp a (b : ℤ) + (α 1 : ℤ) * maxExp (-a) (-(b : ℤ)) ≤ (fullM a b : ℤ)) ∧
      (aeval ![laurentRm a (b : ℤ) m, laurentRm (-a) (-(b : ℤ)) m] (fullF a b)).degree =
        ((-(fullN a b : ℤ) : ℤ) : WithBot ℤ) ∧
      (aeval ![laurentRm a (b : ℤ) m, laurentRm (-a) (-(b : ℤ)) m] (fullF a b)).degree <
        (0 : ℤ) ∧
      ((fullM a b : ℚ) + (fullN a b : ℚ) + 1) / 2 ≤ (m : ℚ) := by
  intro m
  have hQ_pos : 1 ≤ a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 := by
    have : 0 < (b : ℤ) ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * a + (b : ℤ))]
  have hm_cast : (m : ℤ) = a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 := by omega
  have hm_odd : Odd m := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k.toNat, ?_⟩
    omega
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hF : fullF a b = negF a b := by rw [fullF_def, ite_eq_right (not_lt.mpr ha_neg.le)]
    have hM : fullM a b = negM a b := by rw [fullM_def, ite_eq_right (not_lt.mpr ha_neg.le)]
    have hN : fullN a b = negN a b := by rw [fullN_def, ite_eq_right (not_lt.mpr ha_neg.le)]
    obtain ⟨hdeg, hN1, hBint⟩ :=
      negG_degree_eq_of_ge ha_neg hb hab hne2 hne3 (le_of_eq hm_cast.symm)
    have hm5 : 5 ≤ m := by
      set u : ℕ := (-a).toNat
      have hau : a = -(u : ℤ) := by omega
      have h5z : 5 ≤ a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 := by
        by_cases hbu : b < u
        · set d₁ : ℕ := b; set d₂ : ℕ := u - b
          have hd₁ : 1 ≤ d₁ := hb
          have hd₂ : 1 ≤ d₂ := by omega
          have hne : d₁ ≠ d₂ := by omega
          have hq : a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 =
              (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 := by
            have hu : (u : ℤ) = (d₁ : ℤ) + (d₂ : ℤ) := by omega
            rw [hau, hu]; ring
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        · set d₁ : ℕ := u; set d₂ : ℕ := b - u
          have hd₁ : 1 ≤ d₁ := by omega
          have hd₂ : 1 ≤ d₂ := by omega
          have hne : d₁ ≠ d₂ := by omega
          have hq : a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 =
              (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 := by
            have hb_eq : (b : ℤ) = (d₁ : ℤ) + (d₂ : ℤ) := by omega
            rw [hau, hb_eq]; ring
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      omega
    refine ⟨hm5, hm_odd, ?_, ?_, ?_, ?_⟩
    · rw [hF, hM]; exact negF_weightedDeg ha_neg hb hab
    · rw [hF, hN]; exact hdeg
    · rw [hF, hdeg, WithBot.coe_lt_coe]; omega
    · rw [hM, hN]
      have hBq : ((negM a b : ℚ) + (negN a b : ℚ) + 1) ≤ 2 * (m : ℚ) := by exact_mod_cast hBint
      linarith
  · set a' : ℕ := a.toNat
    have ha_eq : a = (a' : ℤ) := by omega
    have ha1 : 1 ≤ a' := by omega
    have hab_ne : a' ≠ b := by omega
    have hm_eq : m = a' ^ 2 + a' * b + b ^ 2 := by
      have : (m : ℤ) = ((a' ^ 2 + a' * b + b ^ 2 : ℕ) : ℤ) := by
        rw [hm_cast, ha_eq]; push_cast; ring
      exact_mod_cast this
    have hpar : ¬ (Even a' ∧ Even b) := odd_quadForm_iff.mp (hm_eq ▸ hm_odd)
    have hF : fullF a b = tableOneF a' b := by rw [fullF_def, ite_eq_left ha_pos]
    have hM : fullM a b = tableTwoM a' b := by rw [fullM_def, ite_eq_left ha_pos]
    have hN : fullN a b = (min a' b) ^ 2 := by rw [fullN_def, ite_eq_left ha_pos]
    obtain ⟨hm5, _, hdeg, hlt0, hB⟩ := conj2_pos ha1 hb hab_ne hpar
    refine ⟨hm_eq ▸ hm5, hm_odd, ?_, ?_, ?_, ?_⟩
    · rw [hF, hM, ha_eq]; exact tableOneF_weightedDeg a' b ha1 hb
    · rw [hF, hN, ha_eq, hm_eq, ← tableOneG_def, hdeg]; push_cast; rfl
    · rw [hF, ha_eq, hm_eq, ← tableOneG_def]; exact hlt0
    · rw [hM, hN, hm_eq]; simpa [Nat.cast_pow] using hB

end UnifiedConjectureTwo

/-! ### 2. Special-Line Non-Power Obstructions -/

section SpecialLines

private lemma coeff_add_eq (f g : ℚ[T;T⁻¹]) (k : ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma coeff_C_mul_T (q : ℚ) (n k : ℤ) :
    (LaurentPolynomial.C q * LaurentPolynomial.T n : ℚ[T;T⁻¹]).coeff k =
      if n = k then q else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

private lemma degree_C_mul_T_le (q : ℚ) (n : ℤ) :
    (LaurentPolynomial.C q * LaurentPolynomial.T n : ℚ[T;T⁻¹]).degree ≤ (n : WithBot ℤ) := by
  rw [laurent_degree_le_iff]
  intro k hk
  rw [coeff_C_mul_T, ite_eq_right (by omega)]

private lemma weightedDeg_four_X0_sub_X1_sq :
    ∀ α ∈ (4 * X 0 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).support,
      (α 0 : ℤ) * maxExp 1 1 + (α 1 : ℤ) * maxExp (-1) (-1) ≤ 2 := by
  intro α hα
  have hme1 : maxExp 1 1 = 2 := by rw [maxExp_def]; norm_num
  have hme2 : maxExp (-1) (-1) = 1 := by rw [maxExp_def]; norm_num
  rw [hme1, hme2]
  have hsub : (4 * X 0 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) =
      C 4 * X 0 + C (-1) * (X 1 * X 1) := by
    simp only [map_neg, map_one, map_ofNat, neg_mul, one_mul, sq, sub_eq_add_neg]
  rw [hsub] at hα
  rcases Finset.mem_union.mp (support_add hα) with h0 | h1
  · have hα0 : α = Finsupp.single 0 1 := by
      by_contra hne
      rw [mem_support_iff, coeff_C_mul, coeff_X, ite_eq_right (Ne.symm hne), mul_zero] at h0
      exact h0 rfl
    subst hα0; simp
  · have hα1 : α = Finsupp.single 1 2 := by
      by_contra hne
      rw [mem_support_iff, coeff_C_mul, ← sq, coeff_X_pow, ite_eq_right (Ne.symm hne),
        mul_zero] at h1
      exact h1 rfl
    subst hα1; simp

/-- Non-power obstruction along the special line `(a, b) = (1, 1)`: for every odd `m ≥ 3` and
sufficiently large `l`, `(-1)^2 * ε * (ε - 1) = ε * (ε - 1)` is not an `m`-th power in `(𝓞 K)ˣ`. -/
theorem not_isPow_one_one (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ m = (-1 : (𝓞 K)ˣ) ^ ((1 : ℤ) + 1) * ennolaUnit ε hε ^ (1 : ℤ) *
              ennolaUnitSubOne ε hε ^ (1 : ℤ) := by
  let F : MvPolynomial (Fin 2) ℤ := 4 * X 0 - X 1 ^ 2
  set x : ℚ[T;T⁻¹] := LaurentPolynomial.T 1
  set y : ℚ[T;T⁻¹] := LaurentPolynomial.T (-1)
  set z : ℚ[T;T⁻¹] := LaurentPolynomial.T (-(m : ℤ))
  set r : ℚ[T;T⁻¹] := LaurentPolynomial.C (1 / (m : ℚ))
  have hxy : x * y = 1 := by rw [← LaurentPolynomial.T_add]; norm_num
  have hT2 : LaurentPolynomial.T (2 : ℤ) = x ^ 2 := by
    rw [sq, ← LaurentPolynomial.T_add]; norm_num
  have hTn2 : LaurentPolynomial.T (-2 : ℤ) = y ^ 2 := by
    rw [sq, ← LaurentPolynomial.T_add]; norm_num
  have hTn4 : LaurentPolynomial.T (-4 : ℤ) = y ^ 4 := by
    rw [show y ^ 4 = y * y * y * y by ring, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
  have hT2m : LaurentPolynomial.T (2 - (m : ℤ)) = x ^ 2 * z := by
    rw [← hT2, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hT1m : LaurentPolynomial.T (1 - (m : ℤ)) = x * z := by
    rw [← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hTn1m : LaurentPolynomial.T (-1 - (m : ℤ)) = y * z := by
    rw [← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hTn2m : LaurentPolynomial.T (-2 - (m : ℤ)) = y ^ 2 * z := by
    rw [← hTn2, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hTn4m : LaurentPolynomial.T (-4 - (m : ℤ)) = y ^ 4 * z := by
    rw [← hTn4, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hT22m : LaurentPolynomial.T (2 - 2 * (m : ℤ)) = x ^ 2 * z ^ 2 := by
    rw [← hT2, sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 1; ring
  have hTn12m : LaurentPolynomial.T (-1 - 2 * (m : ℤ)) = y * z ^ 2 := by
    rw [sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 1; ring
  have hTn42m : LaurentPolynomial.T (-4 - 2 * (m : ℤ)) = y ^ 4 * z ^ 2 := by
    rw [← hTn4, sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 1; ring
  have hX : laurentRm 1 1 m = x ^ 2 + 2 * y + r * x ^ 2 * z - r * y * z := by
    rw [laurentRm_def, laurentR_def]
    simp only [show (1 : ℤ) + 1 = 2 by omega, show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num,
      Int.cast_one, sub_self, zero_div, map_zero, zero_mul, add_zero, map_one, one_mul,
      Int.cast_natCast, hT2, hT2m, hTn1m]
    have hneg : LaurentPolynomial.C ((1 - 2 * 1) / (m : ℚ)) = -r := by
      rw [show ((1 - 2 * 1) / (m : ℚ)) = -(1 / (m : ℚ)) by ring, map_neg]
    rw [hneg]; ring
  have hY : laurentRm (-1) (-1) m = 2 * x + y ^ 2 + r * x * z - r * y ^ 2 * z := by
    rw [laurentRm_def, laurentR_def]
    simp only [show (-1 : ℤ) + (-1 : ℤ) = -2 by omega, show (-1 : ℚ) ^ (-2 : ℤ) = 1 by norm_num,
      neg_neg, Int.cast_neg, Int.cast_one, sub_self, zero_div, map_zero, zero_mul, add_zero,
      map_one, one_mul, Int.cast_natCast, hTn2, hT1m, hTn2m]
    have hpos : LaurentPolynomial.C ((-1 - 2 * -1) / (m : ℚ)) = r := by
      rw [show ((-1 - 2 * -1) / (m : ℚ)) = 1 / (m : ℚ) by ring]
    have hneg : LaurentPolynomial.C (-1 / (m : ℚ)) = -r := by
      rw [show (-1 / (m : ℚ)) = -(1 / (m : ℚ)) by ring, map_neg]
    rw [hpos, hneg]; ring
  have hG_eq : aeval ![laurentRm 1 1 m, laurentRm (-1) (-1) m] F =
      LaurentPolynomial.C 4 * LaurentPolynomial.T (-1) +
        LaurentPolynomial.C (-1) * LaurentPolynomial.T (-4) +
        LaurentPolynomial.C (-2 / (m : ℚ)) * LaurentPolynomial.T (-1 - (m : ℤ)) +
        LaurentPolynomial.C (2 / (m : ℚ)) * LaurentPolynomial.T (-4 - (m : ℤ)) +
        LaurentPolynomial.C (-1 / (m : ℚ) ^ 2) * LaurentPolynomial.T (2 - 2 * (m : ℤ)) +
        LaurentPolynomial.C (2 / (m : ℚ) ^ 2) * LaurentPolynomial.T (-1 - 2 * (m : ℤ)) +
        LaurentPolynomial.C (-1 / (m : ℚ) ^ 2) * LaurentPolynomial.T (-4 - 2 * (m : ℤ)) := by
    simp only [F, map_sub, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, hX, hY, hTn4, hTn1m, hTn4m, hT22m, hTn12m, hTn42m]
    have hcm1 : (LaurentPolynomial.C (-1 : ℚ) : ℚ[T;T⁻¹]) = -1 := by simp
    have hcm2 : LaurentPolynomial.C (-2 / (m : ℚ)) = -2 * r := by
      rw [show (-2 / (m : ℚ)) = (-2 : ℚ) * (1 / (m : ℚ)) by ring, map_mul, map_neg, map_ofNat]
    have hc2 : LaurentPolynomial.C (2 / (m : ℚ)) = 2 * r := by
      rw [show (2 / (m : ℚ)) = (2 : ℚ) * (1 / (m : ℚ)) by ring, map_mul, map_ofNat]
    have hcm12 : LaurentPolynomial.C (-1 / (m : ℚ) ^ 2) = -r ^ 2 := by
      rw [show (-1 / (m : ℚ) ^ 2) = -((1 / (m : ℚ)) ^ 2) by ring, map_neg, map_pow]
    have hc22 : LaurentPolynomial.C (2 / (m : ℚ) ^ 2) = 2 * r ^ 2 := by
      rw [show (2 / (m : ℚ) ^ 2) = (2 : ℚ) * (1 / (m : ℚ)) ^ 2 by ring, map_mul, map_ofNat,
        map_pow]
    rw [hcm1, hcm2, hc2, hcm12, hc22]
    linear_combination (-4 * y + 2 * r * y * z + 2 * r ^ 2 * y * z ^ 2) * hxy
  have hdeg_le : (aeval ![laurentRm 1 1 m, laurentRm (-1) (-1) m] F).degree ≤ (-1 : ℤ) := by
    rw [hG_eq]
    refine laurent_degree_add_le (laurent_degree_add_le (laurent_degree_add_le
      (laurent_degree_add_le (laurent_degree_add_le (laurent_degree_add_le
        (degree_C_mul_T_le _ _)
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega)))
  have hcoeff_ne : (aeval ![laurentRm 1 1 m, laurentRm (-1) (-1) m] F).coeff (-1) ≠ 0 := by
    rw [hG_eq]
    simp only [coeff_add_eq, coeff_C_mul_T, ↓reduceIte,
      ite_eq_right (show (-4 : ℤ) ≠ -1 by omega),
      ite_eq_right (show -1 - (m : ℤ) ≠ -1 by omega),
      ite_eq_right (show -4 - (m : ℤ) ≠ -1 by omega),
      ite_eq_right (show 2 - 2 * (m : ℤ) ≠ -1 by omega),
      ite_eq_right (show -1 - 2 * (m : ℤ) ≠ -1 by omega),
      ite_eq_right (show -4 - 2 * (m : ℤ) ≠ -1 by omega)]
    norm_num
  have hdeg : (aeval ![laurentRm 1 1 m, laurentRm (-1) (-1) m] F).degree =
      ((-(1 : ℕ) : ℤ) : WithBot ℤ) :=
    laurent_degree_eq_of_le_of_coeff_ne_zero hdeg_le hcoeff_ne
  exact not_isPow_unit_of_laurentDeg_weightedDeg 1 1 m hm3 hm F 2 weightedDeg_four_X0_sub_X1_sq 1
    le_rfl hdeg (by omega)

/-- Non-power obstruction along the special line `(a, b) = (-2, 1)`: for every odd `m ≥ 3` and
sufficiently large `l`, `(-1)^(-1) * ε^(-2) * (ε - 1)` is not an `m`-th power in `(𝓞 K)ˣ`. -/
theorem not_isPow_neg_two_one (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ m = (-1 : (𝓞 K)ˣ) ^ ((-2 : ℤ) + 1) * ennolaUnit ε hε ^ (-2 : ℤ) *
              ennolaUnitSubOne ε hε ^ (1 : ℤ) := by
  let F : MvPolynomial (Fin 2) ℤ := X 1
  have hM : ∀ α ∈ F.support,
      (α 0 : ℤ) * maxExp (-2) 1 + (α 1 : ℤ) * maxExp (-(-2)) (-1) ≤ 1 := by
    intro α hα
    have hα1 : α = Finsupp.single 1 1 := by
      by_contra hne
      rw [mem_support_iff, coeff_X, ite_eq_right (Ne.symm hne)] at hα
      exact hα rfl
    subst hα1
    have hme : maxExp 2 (-1) = 1 := by rw [maxExp_def]; norm_num
    simp [hme]
  have hY : aeval ![laurentRm (-2) 1 m, laurentRm (-(-2)) (-1) m] F =
      LaurentPolynomial.C 1 * LaurentPolynomial.T (-2) +
        LaurentPolynomial.C (-5 / (m : ℚ)) * LaurentPolynomial.T (1 - (m : ℤ)) +
        LaurentPolynomial.C (-3 / (m : ℚ)) * LaurentPolynomial.T (-2 - (m : ℤ)) := by
    simp only [F, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    rw [laurentRm_def, laurentR_def]
    simp only [show (2 : ℤ) + (-1 : ℤ) = 1 by omega, show (-1 : ℚ) ^ (1 : ℤ) = -1 by norm_num,
      neg_neg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_natCast, map_neg, map_one,
      neg_mul, one_mul]
    have h1 : LaurentPolynomial.C ((-1 - 2) / (m : ℚ)) = LaurentPolynomial.C (-3 / (m : ℚ)) := by
      congr 1; ring
    have h2 :
        LaurentPolynomial.C (-(2 - 2 * -1) / (m : ℚ)) + LaurentPolynomial.C (-1 / (m : ℚ)) =
          LaurentPolynomial.C (-5 / (m : ℚ)) := by
      rw [← map_add]; congr 1; ring
    rw [h1, ← h2]; ring
  have hdeg_le : (aeval ![laurentRm (-2) 1 m, laurentRm (-(-2)) (-1) m] F).degree ≤ (-2 : ℤ) := by
    rw [hY]
    refine laurent_degree_add_le (laurent_degree_add_le (degree_C_mul_T_le _ _)
      ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
      ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega)))
  have hcoeff_ne :
      (aeval ![laurentRm (-2) 1 m, laurentRm (-(-2)) (-1) m] F).coeff (-2) ≠ 0 := by
    rw [hY]
    simp only [coeff_add_eq, coeff_C_mul_T, ↓reduceIte,
      ite_eq_right (show -2 - (m : ℤ) ≠ -2 by omega), add_zero]
    by_cases hm_eq : m = 3
    · subst hm_eq; norm_num
    · rw [ite_eq_right (show 1 - (m : ℤ) ≠ -2 by omega)]; norm_num
  have hdeg : (aeval ![laurentRm (-2) 1 m, laurentRm (-(-2)) (-1) m] F).degree =
      ((-(2 : ℕ) : ℤ) : WithBot ℤ) :=
    laurent_degree_eq_of_le_of_coeff_ne_zero hdeg_le hcoeff_ne
  exact not_isPow_unit_of_laurentDeg_weightedDeg (-2) 1 m hm3 hm F 1 hM 2 (by omega) hdeg (by omega)

private lemma weightedDeg_X0_sq_add_four_X1 :
    ∀ α ∈ (X 0 ^ 2 + 4 * X 1 : MvPolynomial (Fin 2) ℤ).support,
      (α 0 : ℤ) * maxExp (-1) 2 + (α 1 : ℤ) * maxExp (-(-1)) (-2) ≤ 2 := by
  intro α hα
  have hme1 : maxExp (-1) 2 = 1 := by rw [maxExp_def]; norm_num
  have hme2 : maxExp (-(-1)) (-2) = 2 := by rw [maxExp_def]; norm_num
  rw [hme1, hme2]
  have hadd : (X 0 ^ 2 + 4 * X 1 : MvPolynomial (Fin 2) ℤ) = X 0 ^ 2 + C 4 * X 1 := by
    simp only [map_ofNat]
  rw [hadd] at hα
  rcases Finset.mem_union.mp (support_add hα) with h0 | h1
  · have hα0 : α = Finsupp.single 0 2 := by
      by_contra hne
      rw [mem_support_iff, coeff_X_pow, ite_eq_right (Ne.symm hne)] at h0
      exact h0 rfl
    subst hα0; simp
  · have hα1 : α = Finsupp.single 1 1 := by
      by_contra hne
      rw [mem_support_iff, coeff_C_mul, coeff_X, ite_eq_right (Ne.symm hne), mul_zero] at h1
      exact h1 rfl
    subst hα1; simp

/-- Non-power obstruction along the special line `(a, b) = (-1, 2)`: for every odd `m ≥ 3` and
sufficiently large `l`, `(-1)^1 * ε^(-1) * (ε - 1)^2` is not an `m`-th power in `(𝓞 K)ˣ`. -/
theorem not_isPow_neg_one_two (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ m = (-1 : (𝓞 K)ˣ) ^ ((-1 : ℤ) + 2) * ennolaUnit ε hε ^ (-1 : ℤ) *
              ennolaUnitSubOne ε hε ^ (2 : ℤ) := by
  let F : MvPolynomial (Fin 2) ℤ := X 0 ^ 2 + 4 * X 1
  set x : ℚ[T;T⁻¹] := LaurentPolynomial.T 1
  set y : ℚ[T;T⁻¹] := LaurentPolynomial.T (-1)
  set z : ℚ[T;T⁻¹] := LaurentPolynomial.T (-(m : ℤ))
  set r : ℚ[T;T⁻¹] := LaurentPolynomial.C (5 / (m : ℚ))
  have hxy : x * y = 1 := by rw [← LaurentPolynomial.T_add]; norm_num
  have hT2 : LaurentPolynomial.T (2 : ℤ) = x ^ 2 := by
    rw [sq, ← LaurentPolynomial.T_add]; norm_num
  have hTn2 : LaurentPolynomial.T (-2 : ℤ) = y ^ 2 := by
    rw [sq, ← LaurentPolynomial.T_add]; norm_num
  have hTn4 : LaurentPolynomial.T (-4 : ℤ) = y ^ 4 := by
    rw [show y ^ 4 = y * y * y * y by ring, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
  have hT2m : LaurentPolynomial.T (2 - (m : ℤ)) = x ^ 2 * z := by
    rw [← hT2, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hT1m : LaurentPolynomial.T (1 - (m : ℤ)) = x * z := by
    rw [← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hTn1m : LaurentPolynomial.T (-1 - (m : ℤ)) = y * z := by
    rw [← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hTn2m : LaurentPolynomial.T (-2 - (m : ℤ)) = y ^ 2 * z := by
    rw [← hTn2, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hTn4m : LaurentPolynomial.T (-4 - (m : ℤ)) = y ^ 4 * z := by
    rw [← hTn4, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hT22m : LaurentPolynomial.T (2 - 2 * (m : ℤ)) = x ^ 2 * z ^ 2 := by
    rw [← hT2, sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 1; ring
  have hTn12m : LaurentPolynomial.T (-1 - 2 * (m : ℤ)) = y * z ^ 2 := by
    rw [sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 1; ring
  have hTn42m : LaurentPolynomial.T (-4 - 2 * (m : ℤ)) = y ^ 4 * z ^ 2 := by
    rw [← hTn4, sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 1; ring
  have hX : laurentRm (-1) 2 m = 2 * x - y ^ 2 + r * x * z + r * y ^ 2 * z := by
    rw [laurentRm_def, laurentR_def]
    simp only [show (-1 : ℤ) + 2 = 1 by omega, show (-1 : ℚ) ^ (1 : ℤ) = -1 by norm_num,
      neg_neg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_natCast, map_neg, map_one,
      neg_mul, one_mul, hTn2, hT1m, hTn2m]
    have h1 : LaurentPolynomial.C ((2 - -1) / (m : ℚ)) + LaurentPolynomial.C (2 / (m : ℚ)) = r := by
      rw [← map_add]; congr 1; ring
    have h2 : LaurentPolynomial.C (-(-1 - 2 * 2) / (m : ℚ)) = r := by
      congr 1; ring
    rw [h2, ← h1]; ring
  have hY : laurentRm (-(-1)) (-2) m = -x ^ 2 + 2 * y - r * x ^ 2 * z - r * y * z := by
    rw [neg_neg, laurentRm_def, laurentR_def]
    simp only [show (1 : ℤ) + (-2 : ℤ) = -1 by omega, show (-1 : ℚ) ^ (-1 : ℤ) = -1 by norm_num,
      neg_neg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_natCast, map_neg, map_one,
      neg_mul, one_mul, hT2, hT2m, hTn1m]
    have h1 : LaurentPolynomial.C ((-2 - 1) / (m : ℚ)) + LaurentPolynomial.C (-2 / (m : ℚ)) =
        -r := by
      rw [← map_add, ← map_neg]; congr 1; ring
    have h2 : LaurentPolynomial.C (-(1 - 2 * -2) / (m : ℚ)) = -r := by
      rw [← map_neg]; congr 1; ring
    have hTn1 : LaurentPolynomial.T (-1) = y := rfl
    rw [hTn1, h2]
    linear_combination (y * z) * h1
  have hG_eq : aeval ![laurentRm (-1) 2 m, laurentRm (-(-1)) (-2) m] F =
      LaurentPolynomial.C 4 * LaurentPolynomial.T (-1) +
        LaurentPolynomial.C 1 * LaurentPolynomial.T (-4) +
        LaurentPolynomial.C (-10 / (m : ℚ)) * LaurentPolynomial.T (-1 - (m : ℤ)) +
        LaurentPolynomial.C (-10 / (m : ℚ)) * LaurentPolynomial.T (-4 - (m : ℤ)) +
        LaurentPolynomial.C (25 / (m : ℚ) ^ 2) * LaurentPolynomial.T (2 - 2 * (m : ℤ)) +
        LaurentPolynomial.C (50 / (m : ℚ) ^ 2) * LaurentPolynomial.T (-1 - 2 * (m : ℤ)) +
        LaurentPolynomial.C (25 / (m : ℚ) ^ 2) * LaurentPolynomial.T (-4 - 2 * (m : ℤ)) := by
    simp only [F, map_add, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, hX, hY, hTn4, hTn1m, hTn4m, hT22m, hTn12m, hTn42m]
    have hc1 : (LaurentPolynomial.C (1 : ℚ) : ℚ[T;T⁻¹]) = 1 := map_one _
    have hcm10 : LaurentPolynomial.C (-10 / (m : ℚ)) = -2 * r := by
      rw [show (-10 / (m : ℚ)) = (-2 : ℚ) * (5 / (m : ℚ)) by ring, map_mul, map_neg, map_ofNat]
    have hc25 : LaurentPolynomial.C (25 / (m : ℚ) ^ 2) = r ^ 2 := by
      rw [show (25 / (m : ℚ) ^ 2) = (5 / (m : ℚ)) ^ 2 by ring, map_pow]
    have hc50 : LaurentPolynomial.C (50 / (m : ℚ) ^ 2) = 2 * r ^ 2 := by
      rw [show (50 / (m : ℚ) ^ 2) = (2 : ℚ) * (5 / (m : ℚ)) ^ 2 by ring, map_mul, map_ofNat,
        map_pow]
    rw [hc1, hcm10, hc25, hc50]
    linear_combination (-4 * y + 2 * r * y * z + 2 * r ^ 2 * y * z ^ 2) * hxy
  have hdeg_le : (aeval ![laurentRm (-1) 2 m, laurentRm (-(-1)) (-2) m] F).degree ≤ (-1 : ℤ) := by
    rw [hG_eq]
    refine laurent_degree_add_le (laurent_degree_add_le (laurent_degree_add_le
      (laurent_degree_add_le (laurent_degree_add_le (laurent_degree_add_le
        (degree_C_mul_T_le _ _)
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega))))
        ((degree_C_mul_T_le _ _).trans (WithBot.coe_le_coe.mpr (by omega)))
  have hcoeff_ne :
      (aeval ![laurentRm (-1) 2 m, laurentRm (-(-1)) (-2) m] F).coeff (-1) ≠ 0 := by
    rw [hG_eq]
    simp only [coeff_add_eq, coeff_C_mul_T, ↓reduceIte,
      ite_eq_right (show (-4 : ℤ) ≠ -1 by omega),
      ite_eq_right (show -1 - (m : ℤ) ≠ -1 by omega),
      ite_eq_right (show -4 - (m : ℤ) ≠ -1 by omega),
      ite_eq_right (show 2 - 2 * (m : ℤ) ≠ -1 by omega),
      ite_eq_right (show -1 - 2 * (m : ℤ) ≠ -1 by omega),
      ite_eq_right (show -4 - 2 * (m : ℤ) ≠ -1 by omega)]
    norm_num
  have hdeg : (aeval ![laurentRm (-1) 2 m, laurentRm (-(-1)) (-2) m] F).degree =
      ((-(1 : ℕ) : ℤ) : WithBot ℤ) :=
    laurent_degree_eq_of_le_of_coeff_ne_zero hdeg_le hcoeff_ne
  exact not_isPow_unit_of_laurentDeg_weightedDeg (-1) 2 m hm3 hm F 2
    weightedDeg_X0_sq_add_four_X1 1 le_rfl hdeg (by omega)

/-- Complete short-coprime non-power criterion: for every odd `m ≥ 3` and every coprime pair
`(a, b) ∈ ℤ × ℤ` with `0 ≤ b` and `1 ≤ a^2 + a*b + b^2 ≤ m`, there exists `L₀ ≥ 3` such that for
all `l ≥ L₀`, in every cubic number field `K` containing a root `ε` of `Ennola.ennolaPoly l`, the
unit `(-1)^(a + b) * ε^a * (ε - 1)^b` is not an `m`-th power in `(𝓞 K)ˣ`. -/
theorem not_isPow_of_short_coprime {a b : ℤ} {m : ℕ} (hm3 : 3 ≤ m) (hm : Odd m)
    (hgcd : Int.gcd a b = 1) (hb0 : 0 ≤ b)
    (hle : eisensteinNorm a b ≤ (m : ℤ)) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ m = (-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a *
              ennolaUnitSubOne ε hε ^ b := by
  by_cases hb_zero : b = 0
  · subst hb_zero
    have ha_abs : a.natAbs = 1 := by simpa [Int.gcd] using hgcd
    obtain ⟨L₀, hL₀, hnot⟩ := not_isPow_ennolaUnit m hm3 hm
    refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ ?_⟩
    rcases Int.natAbs_eq_iff.mp ha_abs with rfl | rfl
    · refine hnot l hl hfin ε hε ⟨-η, ?_⟩
      rw [neg_eq_neg_one_mul, mul_pow, hm.neg_one_pow, hη]
      simp
    · refine hnot l hl hfin ε hε ⟨-η⁻¹, ?_⟩
      rw [neg_eq_neg_one_mul, mul_pow, hm.neg_one_pow, inv_pow, hη]
      simp
  · have hb1 : 1 ≤ b := by omega
    by_cases ha0 : a = 0
    · subst ha0
      have hb_eq : b = 1 := by
        have : b.natAbs = 1 := by simpa [Int.gcd] using hgcd
        omega
      subst hb_eq
      obtain ⟨L₀, hL₀, hnot⟩ := not_isPow_ennolaUnitSubOne m hm3 hm
      refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ hnot l hl hfin ε hε ⟨-η, ?_⟩⟩
      rw [neg_eq_neg_one_mul, mul_pow, hm.neg_one_pow, hη]; simp
    · by_cases hab0 : a + b = 0
      · have hab_eq : a = -b := by omega
        have hb_eq : b = 1 := by
          have : b.natAbs = 1 := by simpa [hab_eq, Int.gcd] using hgcd
          omega
        have ha_eq : a = -1 := by omega
        subst ha_eq; subst hb_eq
        obtain ⟨L₀, hL₀, hnot⟩ := not_isPow_ennolaUnit_div_subOne m hm3 hm
        refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ hnot l hl hfin ε hε ⟨η⁻¹, ?_⟩⟩
        rw [inv_pow, hη]
        simp [div_eq_mul_inv, mul_comm]
      · by_cases ha_eq_b : a = b
        · subst ha_eq_b
          have ha_eq : a = 1 := by
            have : a.natAbs = 1 := by simpa [Int.gcd] using hgcd
            omega
          subst ha_eq
          exact not_isPow_one_one m hm3 hm
        · by_cases ha_eq_n2b : a = -2 * b
          · have hb_eq : b = 1 := by
              have hdiv : b.natAbs ∣ 1 := by
                rw [← hgcd]
                exact Nat.dvd_gcd (by
                  rw [ha_eq_n2b, Int.natAbs_mul]; exact dvd_mul_left _ _) dvd_rfl
              have : b.natAbs = 1 := Nat.dvd_one.mp hdiv
              omega
            have ha_eq : a = -2 := by omega
            subst ha_eq; subst hb_eq
            exact not_isPow_neg_two_one m hm3 hm
          · by_cases hb_eq_n2a : b = -2 * a
            · have ha_eq : a = -1 := by
                have hdiv : a.natAbs ∣ 1 := by
                  rw [← hgcd]
                  exact Nat.dvd_gcd dvd_rfl (by
                    rw [hb_eq_n2a, Int.natAbs_mul]; exact dvd_mul_left _ _)
                have : a.natAbs = 1 := Nat.dvd_one.mp hdiv
                omega
              have hb_eq : b = 2 := by omega
              subst ha_eq; subst hb_eq
              exact not_isPow_neg_one_two m hm3 hm
            · set b' : ℕ := b.toNat
              have hb'_eq : b = (b' : ℤ) := by omega
              have hb'1 : 1 ≤ b' := by omega
              rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
              · rw [hb'_eq] at hab0 ha_eq_n2b hb_eq_n2a hle ⊢
                rw [eisensteinNorm_def] at hle
                exact not_isPow_of_neg_not_special ha_neg hb'1 hab0 ha_eq_n2b hb_eq_n2a hm3 hm hle
              · set a' : ℕ := a.toNat
                have ha'_eq : a = (a' : ℤ) := by omega
                have ha'1 : 1 ≤ a' := by omega
                have hab'_ne : a' ≠ b' := by omega
                have hpar : ¬ (Even a' ∧ Even b') := by
                  rintro ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩
                  have h2 : 2 ∣ Int.gcd a b := by
                    rw [ha'_eq, hb'_eq, Int.gcd_natCast_natCast]
                    exact Nat.dvd_gcd ⟨ka, by omega⟩ ⟨kb, by omega⟩
                  rw [hgcd] at h2
                  omega
                have hle' : a' ^ 2 + a' * b' + b' ^ 2 ≤ m := by
                  rw [eisensteinNorm_def, ha'_eq, hb'_eq] at hle
                  exact_mod_cast hle
                obtain ⟨L₀, hL₀, hnot⟩ :=
                  not_isPow_of_pos_ne ha'1 hb'1 hab'_ne hpar hm hle'
                refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ hnot l hl hfin ε hε ⟨η, ?_⟩⟩
                rw [hη, ha'_eq, hb'_eq]
                rw [show ((a' : ℤ) + (b' : ℤ)) = ((a' + b' : ℕ) : ℤ) by push_cast; rfl,
                  zpow_natCast, zpow_natCast, zpow_natCast]

end SpecialLines

/-! ### 3. Subgroup Membership, Cauchy Lifting, and the Even Prime `p = 2` -/

section EvenPrimeAndCauchy

private lemma mem_closure_three_iff {G : Type*} [CommGroup G] (g₁ g₂ g₃ x : G) :
    x ∈ Subgroup.closure ({g₁, g₂, g₃} : Set G) ↔
      ∃ a b c : ℤ, x = g₁ ^ a * g₂ ^ b * g₃ ^ c := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    | one => exact ⟨0, 0, 0, by simp⟩
    | mul y z _ _ ihy ihz =>
      rcases ihy with ⟨a₁, b₁, c₁, rfl⟩
      rcases ihz with ⟨a₂, b₂, c₂, rfl⟩
      refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
      simp only [zpow_add]
      ac_rfl
    | inv y _ ihy =>
      rcases ihy with ⟨a, b, c, rfl⟩
      refine ⟨-a, -b, -c, ?_⟩
      simp only [mul_inv, zpow_neg]
  · rintro ⟨a, b, c, rfl⟩
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) a
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) b
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) c

/-- Explicit generator characterization of `Ennola.unitSubgroup ε hε`: every element has the form
`(-1)^s * ε^a * (ε - 1)^b` for integers `s, a, b`. -/
theorem mem_unitSubgroup_iff {l : ℤ} {K : Type*} [Field K]
    {ε : 𝓞 K} (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0) (u : (𝓞 K)ˣ) :
    u ∈ unitSubgroup ε hε ↔
      ∃ s a b : ℤ, u = (-1 : (𝓞 K)ˣ) ^ s * ennolaUnit ε hε ^ a * ennolaUnitSubOne ε hε ^ b := by
  rw [unitSubgroup_def]
  exact mem_closure_three_iff (-1) (ennolaUnit ε hε) (ennolaUnitSubOne ε hε) u

/-- Cauchy lifting from `p ∣ unitIndex l`: if a prime `p` divides `Ennola.unitIndex l` (`l ≥ 3`),
then there exists a unit `η ∈ (𝓞 (EnnolaField l))ˣ` outside `unitSubgroup (gen l) (aeval_gen l)`
whose `p`-th power lies in `unitSubgroup (gen l) (aeval_gen l)`. -/
theorem exists_pow_mem_unitSubgroup_of_prime_dvd {l p : ℕ} (hl : 3 ≤ l) (hp : p.Prime)
    (hdvd : p ∣ unitIndex l) :
    ∃ η : (𝓞 (EnnolaField l))ˣ,
      η ∉ unitSubgroup (gen l) (aeval_gen l) ∧
        η ^ p ∈ unitSubgroup (gen l) (aeval_gen l) := by
  let H := unitSubgroup (gen l) (aeval_gen l)
  have hpos : 0 < H.index := by
    rw [← unitIndex_def]
    exact unitIndex_pos hl
  have hfin : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hpos.ne'
  have : Finite ((𝓞 (EnnolaField l))ˣ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hcard : Nat.card ((𝓞 (EnnolaField l))ˣ ⧸ H) = unitIndex l := by
    rw [← Subgroup.index_eq_card, unitIndex_def]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hord⟩ := exists_prime_orderOf_dvd_card' p (hcard.symm ▸ hdvd)
  obtain ⟨η, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨η, ?_, ?_⟩
  · intro hmem
    have hq1 : (QuotientGroup.mk η : (𝓞 (EnnolaField l))ˣ ⧸ H) = 1 :=
      (QuotientGroup.eq_one_iff η).mpr hmem
    rw [hq1, orderOf_one] at hord
    exact hp.ne_one hord.symm
  · have hpow1 : (QuotientGroup.mk η : (𝓞 (EnnolaField l))ˣ ⧸ H) ^ p = 1 := by
      rw [← hord, pow_orderOf_eq_one]
    rw [← QuotientGroup.mk_pow] at hpow1
    exact (QuotientGroup.eq_one_iff (η ^ p)).mp hpow1

private lemma neg_one_zpow_real_pos_iff (s : ℤ) : (0 : ℝ) < (-1 : ℝ) ^ s ↔ Even s := by
  rcases Int.even_or_odd s with he | ho
  · rw [he.neg_one_zpow]; simp [he]
  · rw [ho.neg_one_zpow]; simp [Int.not_even_iff_odd.mpr ho]

private lemma zpow_sign_neg (x : ℝ) (k : ℤ) :
    x ^ k = (-1 : ℝ) ^ k * (-x) ^ k := by
  have h : x = (-1 : ℝ) * (-x) := by ring
  conv_lhs => rw [h, mul_zpow]

private lemma unit_coe_map_real {K : Type*} [Field K]
    (σ : K →+* ℝ) (u : (𝓞 K)ˣ) (k : ℤ) :
    σ (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) = (σ ((u : 𝓞 K) : K)) ^ k := by
  let f : 𝓞 K →+* ℝ := σ.comp (algebraMap (𝓞 K) K)
  have h : f ((u ^ k : (𝓞 K)ˣ) : 𝓞 K) = (f (u : 𝓞 K)) ^ k := by
    have hz := congrArg Units.val (map_zpow (Units.map f.toMonoidHom) u k)
    simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Units.val_zpow_eq_zpow_val] using hz
  exact h

/-- For all `l ≥ 300`, `2` does not divide `Ennola.unitIndex l`. -/
theorem not_two_dvd_unitIndex_of_ge {l : ℕ} (hl : 300 ≤ l) : ¬ (2 ∣ unitIndex l) := by
  intro hdvd
  have hl3 : 3 ≤ l := by omega
  obtain ⟨η, hη_not, hη_sq⟩ :=
    exists_pow_mem_unitSubgroup_of_prime_dvd hl3 Nat.prime_two hdvd
  obtain ⟨s, a, b, hη_eq⟩ := (mem_unitSubgroup_iff (aeval_gen l) (η ^ 2)).mp hη_sq
  obtain ⟨σ₁, σ₂, σ₃, h₁, h₂, h₃, htr, _⟩ :=
    realEmbeddings_of_aeval (by exact_mod_cast hl3) (finrank_ennolaField l) (aeval_gen l)
  set α₁ : ℝ := σ₁ (gen l : EnnolaField l)
  set α₂ : ℝ := σ₂ (gen l : EnnolaField l)
  set α₃ : ℝ := σ₃ (gen l : EnnolaField l)
  have hroot (σ : EnnolaField l →+* ℝ) :
      ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot (σ (gen l : EnnolaField l)) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    change Polynomial.aeval (σ (gen l : EnnolaField l)) (ennolaPoly l) = 0
    have h0 := congrArg σ (aeval_gen l)
    rw [map_zero] at h0
    rw [ennolaPoly_aeval] at h0 ⊢
    simpa only [map_sub, map_add, map_mul, map_pow, map_one, map_intCast] using h0
  have h_emb_sq (σ : EnnolaField l →+* ℝ) :
      (σ ((η : 𝓞 (EnnolaField l)) : EnnolaField l)) ^ 2 =
        (-1 : ℝ) ^ s * (σ (gen l : EnnolaField l)) ^ a *
          (σ (gen l : EnnolaField l) - 1) ^ b := by
    have h1 := congrArg (fun u : (𝓞 (EnnolaField l))ˣ ↦ σ ((u : 𝓞 (EnnolaField l)) :
      EnnolaField l)) hη_eq
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, map_pow, map_mul, unit_coe_map_real] at h1
    have hsub1 : σ ((ennolaUnitSubOne (gen l) (aeval_gen l) : 𝓞 (EnnolaField l)) :
        EnnolaField l) = σ (gen l : EnnolaField l) - 1 := by
      rw [coe_ennolaUnitSubOne, NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_one,
        map_sub, map_one]
    rw [show σ (((-1 : (𝓞 (EnnolaField l))ˣ) : 𝓞 (EnnolaField l)) : EnnolaField l) = -1 by simp,
      show σ ((ennolaUnit (gen l) (aeval_gen l) : 𝓞 (EnnolaField l)) : EnnolaField l) =
        σ (gen l : EnnolaField l) by rw [coe_ennolaUnit], hsub1] at h1
    exact h1
  have hη_ne (σ : EnnolaField l →+* ℝ) :
      σ ((η : 𝓞 (EnnolaField l)) : EnnolaField l) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : 𝓞 (EnnolaField l) ↦ σ (x : EnnolaField l)) η.mul_inv
    simp only [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hs_even : Even s := by
    have hpos : 0 < (-1 : ℝ) ^ s * α₁ ^ a * (α₁ - 1) ^ b := by
      rw [← h_emb_sq σ₁]; exact sq_pos_of_ne_zero (hη_ne σ₁)
    have hp1 : 0 < α₁ ^ a := zpow_pos (by linarith [h₁.1]) a
    have hp2 : 0 < (α₁ - 1) ^ b := zpow_pos (by linarith [h₁.1]) b
    have hs_pos : 0 < (-1 : ℝ) ^ s := by nlinarith [mul_pos hp1 hp2]
    exact (neg_one_zpow_real_pos_iff s).mp hs_pos
  have hab_even : Even (a + b) := by
    have hpos : 0 < (-1 : ℝ) ^ s * α₂ ^ a * (α₂ - 1) ^ b := by
      rw [← h_emb_sq σ₂]; exact sq_pos_of_ne_zero (hη_ne σ₂)
    rw [hs_even.neg_one_zpow, one_mul, zpow_sign_neg α₂ a, zpow_sign_neg (α₂ - 1) b] at hpos
    have hre : (-1 : ℝ) ^ a * (-α₂) ^ a * ((-1 : ℝ) ^ b * (-(α₂ - 1)) ^ b) =
        (-1 : ℝ) ^ (a + b) * ((-α₂) ^ a * (-(α₂ - 1)) ^ b) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
    rw [hre] at hpos
    have hp : 0 < (-α₂) ^ a * (-(α₂ - 1)) ^ b :=
      mul_pos (zpow_pos (by linarith [h₂.2]) a) (zpow_pos (by linarith [h₂.2]) b)
    have hsign_pos : 0 < (-1 : ℝ) ^ (a + b) := by nlinarith
    exact (neg_one_zpow_real_pos_iff (a + b)).mp hsign_pos
  rcases Int.even_or_odd a with ⟨a', rfl⟩ | ⟨a', rfl⟩
  · have hb_even : Even b := by
      obtain ⟨k, hk⟩ := hab_even
      exact ⟨k - a', by omega⟩
    obtain ⟨b', rfl⟩ := hb_even
    let w : (𝓞 (EnnolaField l))ˣ :=
      ennolaUnit (gen l) (aeval_gen l) ^ a' * ennolaUnitSubOne (gen l) (aeval_gen l) ^ b'
    have hw_sq : w ^ 2 = η ^ 2 := by
      rw [hη_eq, hs_even.neg_one_zpow, one_mul]
      dsimp only [w]
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        show a' * ((2 : ℕ) : ℤ) = a' + a' by omega,
        show b' * ((2 : ℕ) : ℤ) = b' + b' by omega]
    have hsq_eq : (η * w⁻¹) ^ 2 = 1 := by
      rw [mul_pow, inv_pow, hw_sq, mul_inv_cancel]
    have hpm : η * w⁻¹ = 1 ∨ η * w⁻¹ = -1 := by
      have hval : (((η * w⁻¹ : (𝓞 (EnnolaField l))ˣ) : 𝓞 (EnnolaField l)) ^ 2) = 1 := by
        have h := congrArg Units.val hsq_eq
        simpa [Units.val_pow_eq_pow_val] using h
      rcases sq_eq_one_iff.mp hval with h1 | hm1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext hm1)
    have hw_mem : w ∈ unitSubgroup (gen l) (aeval_gen l) :=
      (mem_unitSubgroup_iff (aeval_gen l) w).mpr ⟨0, a', b', by simp [w]⟩
    rcases hpm with h1 | hm1
    · have hηw : η = w := eq_of_mul_inv_eq_one h1
      exact hη_not (hηw ▸ hw_mem)
    · have hηw : η = -1 * w := by
        calc η = (η * w⁻¹) * w := by group
          _ = -1 * w := by rw [hm1]
      have hneg_mem : (-1 : (𝓞 (EnnolaField l))ˣ) ∈ unitSubgroup (gen l) (aeval_gen l) :=
        (mem_unitSubgroup_iff (aeval_gen l) (-1)).mpr ⟨1, 0, 0, by simp⟩
      exact hη_not (hηw ▸ Subgroup.mul_mem _ hneg_mem hw_mem)
  · have hb_odd : Odd b := by
      obtain ⟨k, hk⟩ := hab_even
      exact ⟨k - a' - 1, by omega⟩
    obtain ⟨b', rfl⟩ := hb_odd
    let ζ : (𝓞 (EnnolaField l))ˣ :=
      η * ennolaUnit (gen l) (aeval_gen l) ^ (-a') *
        ennolaUnitSubOne (gen l) (aeval_gen l) ^ (-b')
    have hζ_sq : ζ ^ 2 = ennolaUnit (gen l) (aeval_gen l) *
        ennolaUnitSubOne (gen l) (aeval_gen l) := by
      have hstep : ζ ^ 2 = η ^ 2 *
          (ennolaUnit (gen l) (aeval_gen l) ^ (-a')) ^ 2 *
          (ennolaUnitSubOne (gen l) (aeval_gen l) ^ (-b')) ^ 2 := by
        simp only [ζ, mul_pow]
      rw [hstep, hη_eq, hs_even.neg_one_zpow, one_mul]
      simp only [← zpow_natCast, ← zpow_mul]
      have ha1 : 2 * a' + 1 + -a' * ((2 : ℕ) : ℤ) = 1 := by push_cast; ring
      have hb1 : 2 * b' + 1 + -b' * ((2 : ℕ) : ℤ) = 1 := by push_cast; ring
      calc ennolaUnit (gen l) (aeval_gen l) ^ (2 * a' + 1) *
              ennolaUnitSubOne (gen l) (aeval_gen l) ^ (2 * b' + 1) *
              ennolaUnit (gen l) (aeval_gen l) ^ (-a' * ((2 : ℕ) : ℤ)) *
              ennolaUnitSubOne (gen l) (aeval_gen l) ^ (-b' * ((2 : ℕ) : ℤ))
          = (ennolaUnit (gen l) (aeval_gen l) ^ (2 * a' + 1) *
              ennolaUnit (gen l) (aeval_gen l) ^ (-a' * ((2 : ℕ) : ℤ))) *
            (ennolaUnitSubOne (gen l) (aeval_gen l) ^ (2 * b' + 1) *
              ennolaUnitSubOne (gen l) (aeval_gen l) ^ (-b' * ((2 : ℕ) : ℤ))) := by ac_rfl
        _ = ennolaUnit (gen l) (aeval_gen l) ^ (2 * a' + 1 + -a' * ((2 : ℕ) : ℤ)) *
            ennolaUnitSubOne (gen l) (aeval_gen l) ^ (2 * b' + 1 + -b' * ((2 : ℕ) : ℤ)) := by
            rw [← zpow_add, ← zpow_add]
        _ = ennolaUnit (gen l) (aeval_gen l) * ennolaUnitSubOne (gen l) (aeval_gen l) := by
            rw [ha1, hb1, zpow_one, zpow_one]
    have hζ_emb_sq (σ : EnnolaField l →+* ℝ) :
        (σ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)) ^ 2 =
          σ (gen l : EnnolaField l) * (σ (gen l : EnnolaField l) - 1) := by
      have h1 := congrArg (fun u : (𝓞 (EnnolaField l))ˣ ↦ σ ((u : 𝓞 (EnnolaField l)) :
        EnnolaField l)) hζ_sq
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, map_pow, map_mul, coe_ennolaUnit,
        coe_ennolaUnitSubOne] at h1
      simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_one] using h1
    obtain ⟨hap1, hap2, hap3⟩ := ennolaPoly_real_roots_approx (l := (l : ℤ))
      (by exact_mod_cast (by omega : 5 ≤ l)) h₁ h₂ h₃ (hroot σ₁) (hroot σ₂) (hroot σ₃)
    push_cast at hap1 hap2 hap3
    have hlR : (300 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hlpos : (0 : ℝ) < (l : ℝ) := by linarith
    have hl2_pos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    have hl3_pos : (0 : ℝ) < (l : ℝ) ^ 3 := by positivity
    have hinv2 : 1 / (l : ℝ) ^ 2 ≤ 1 / (2 * (l : ℝ)) := by
      rw [div_le_div_iff₀ hl2_pos (by positivity)]; nlinarith
    have hinv3 : 10 / (l : ℝ) ^ 3 ≤ 1 / (2 * (l : ℝ)) := by
      rw [div_le_div_iff₀ hl3_pos (by positivity)]
      have hl3_eq : (l : ℝ) ^ 3 = (l : ℝ) ^ 2 * (l : ℝ) := by ring
      have hl2_ge : 20 ≤ (l : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h1l_half : 1 / (2 * (l : ℝ)) + 1 / (2 * (l : ℝ)) = 1 / (l : ℝ) := by
      field_simp [hlpos.ne']; ring
    have hhalf_pos : (0 : ℝ) < 1 / (2 * (l : ℝ)) := by positivity
    have h2l : 2 / (l : ℝ) = 1 / (l : ℝ) + 1 / (l : ℝ) := by ring
    have hneg1l : -1 / (l : ℝ) = -(1 / (l : ℝ)) := by ring
    have hneg2l : -2 / (l : ℝ) = -(2 / (l : ℝ)) := by ring
    have h4l : 2 * (2 / (l : ℝ)) = 4 / (l : ℝ) := by ring
    have hα₁_hi : α₁ ≤ 1 + 2 / (l : ℝ) := by
      have hle := (abs_le.mp hap1).2
      have hnn : (0 : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by positivity
      linarith
    have hζ₁_abs : |σ₁ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)| < 1 / 8 := by
      have hsq : (σ₁ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
        rw [hζ_emb_sq σ₁]
        change α₁ * (α₁ - 1) < (1 / 8 : ℝ) ^ 2
        have h1 : α₁ ≤ 2 := h₁.2.le
        have h2 : α₁ - 1 ≤ 2 / (l : ℝ) := by linarith
        have h3 : 4 / (l : ℝ) < 1 / 64 := by
          rw [div_lt_div_iff₀ hlpos (by norm_num : (0 : ℝ) < 64)]; linarith
        nlinarith [h₁.1]
      have habs := sq_lt_sq.mp hsq
      rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at habs
    have hα₂_abs : -2 / (l : ℝ) ≤ α₂ ∧ α₂ ≤ 0 := by
      refine ⟨?_, h₂.2.le⟩
      have hlo := (abs_le.mp hap2).1
      have hnn : (0 : ℝ) ≤ 1 / (l : ℝ) ^ 2 := by positivity
      linarith
    have hζ₂_abs : |σ₂ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)| < 1 / 8 := by
      have hsq : (σ₂ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
        rw [hζ_emb_sq σ₂]
        change α₂ * (α₂ - 1) < (1 / 8 : ℝ) ^ 2
        have h1 : -α₂ ≤ 2 / (l : ℝ) := by linarith [hα₂_abs.1]
        have h2 : 1 - α₂ ≤ 2 := by linarith [h₂.1]
        have h3 : 4 / (l : ℝ) < 1 / 64 := by
          rw [div_lt_div_iff₀ hlpos (by norm_num : (0 : ℝ) < 64)]; linarith
        have hprod : α₂ * (α₂ - 1) = (-α₂) * (1 - α₂) := by ring
        rw [hprod]
        nlinarith [hα₂_abs.2]
      have habs := sq_lt_sq.mp hsq
      rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at habs
    have hα₃_hi : α₃ ≤ -(l : ℝ) + 1 / (l : ℝ) := by
      have hhi := (abs_le.mp hap3).2
      linarith
    have hζ₃_bounds :
        ((l : ℝ) + 1 / 3) < |σ₃ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)| ∧
          |σ₃ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)| < (l : ℝ) + 2 / 3 := by
      have hsq_lo : ((l : ℝ) + 1 / 3) ^ 2 <
          (σ₃ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)) ^ 2 := by
        rw [hζ_emb_sq σ₃]
        change ((l : ℝ) + 1 / 3) ^ 2 < α₃ * (α₃ - 1)
        have hneg : (l : ℝ) - 1 / (l : ℝ) ≤ -α₃ := by linarith
        have hprod : α₃ * (α₃ - 1) = (-α₃) * (-α₃ + 1) := by ring
        rw [hprod]
        have hinv : (l : ℝ) * (1 / (l : ℝ)) = 1 := mul_one_div_cancel hlpos.ne'
        have hinv_le : 1 / (l : ℝ) ≤ 1 := by rw [div_le_one hlpos]; linarith
        have hlb : ((l : ℝ) - 1 / (l : ℝ)) * ((l : ℝ) - 1 / (l : ℝ) + 1) ≤ (-α₃) * (-α₃ + 1) := by
          nlinarith
        have hexp : ((l : ℝ) - 1 / (l : ℝ)) * ((l : ℝ) - 1 / (l : ℝ) + 1) =
            (l : ℝ) ^ 2 + (l : ℝ) - 2 - 1 / (l : ℝ) + (1 / (l : ℝ)) ^ 2 := by
          calc ((l : ℝ) - 1 / (l : ℝ)) * ((l : ℝ) - 1 / (l : ℝ) + 1)
              = (l : ℝ) ^ 2 + (l : ℝ) - 2 * ((l : ℝ) * (1 / (l : ℝ))) - 1 / (l : ℝ) +
                  (1 / (l : ℝ)) ^ 2 := by ring
            _ = (l : ℝ) ^ 2 + (l : ℝ) - 2 - 1 / (l : ℝ) + (1 / (l : ℝ)) ^ 2 := by
                rw [hinv]; ring
        nlinarith [sq_nonneg (1 / (l : ℝ))]
      have hsq_hi : (σ₃ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)) ^ 2 <
          ((l : ℝ) + 2 / 3) ^ 2 := by
        rw [hζ_emb_sq σ₃]
        change α₃ * (α₃ - 1) < ((l : ℝ) + 2 / 3) ^ 2
        have hneg : -α₃ < (l : ℝ) := by
          have h := h₃.1; push_cast at h; linarith
        have hpos3 : 0 < -α₃ := by linarith [h₃.2]
        have hprod : α₃ * (α₃ - 1) = (-α₃) * (-α₃ + 1) := by ring
        rw [hprod]
        nlinarith
      refine ⟨?_, ?_⟩
      · have habs := sq_lt_sq.mp hsq_lo
        rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (l : ℝ) + 1 / 3)] at habs
      · have habs := sq_lt_sq.mp hsq_hi
        rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (l : ℝ) + 2 / 3)] at habs
    let n : ℤ := Algebra.trace ℤ (𝓞 (EnnolaField l)) (ζ : 𝓞 (EnnolaField l))
    have hn_eq : (n : ℝ) = σ₁ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l) +
        σ₂ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l) +
        σ₃ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l) := by
      have hcast : (n : ℝ) =
          (Algebra.trace ℚ (EnnolaField l) ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l) : ℝ) := by
        exact_mod_cast Algebra.coe_trace_int (ζ : 𝓞 (EnnolaField l))
      rw [hcast, htr]
    have h12 : |σ₁ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l) +
        σ₂ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)| < 1 / 4 := by
      calc |σ₁ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l) +
              σ₂ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)|
          ≤ |σ₁ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)| +
              |σ₂ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)| := abs_add_le _ _
        _ < 1 / 8 + 1 / 8 := add_lt_add hζ₁_abs hζ₂_abs
        _ = 1 / 4 := by norm_num
    have h12_bounds := abs_lt.mp h12
    rcases le_or_gt 0 (σ₃ ((ζ : 𝓞 (EnnolaField l)) : EnnolaField l)) with h3nn | h3neg
    · rw [abs_of_nonneg h3nn] at hζ₃_bounds
      have hlo : ((l : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
      have hhi : (n : ℝ) < (((l : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hloZ : (l : ℤ) < n := Int.cast_lt.mp hlo
      have hhiZ : n < (l : ℤ) + 1 := Int.cast_lt.mp hhi
      omega
    · rw [abs_of_neg h3neg] at hζ₃_bounds
      have hlo : (((-(l : ℤ) - 1 : ℤ) : ℝ)) < (n : ℝ) := by push_cast; linarith
      have hhi : (n : ℝ) < ((-(l : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      have hloZ : -(l : ℤ) - 1 < n := Int.cast_lt.mp hlo
      have hhiZ : n < -(l : ℤ) := Int.cast_lt.mp hhi
      omega

end EvenPrimeAndCauchy

/-! ### 4. Weak Form of Ennola's Conjecture (Theorem 1) -/

section WeakEnnola

private lemma odd_pow_eq_one_in_real {p : ℕ} (hp : Odd p) {x : ℝ} (hx : x ^ p = 1) : x = 1 := by
  have hp_pos : 0 < p := by obtain ⟨k, rfl⟩ := hp; omega
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · rcases le_or_gt 0 x with hnn | hneg
    · have : x ^ p < 1 ^ p := pow_lt_pow_left₀ hlt hnn hp_pos.ne'
      simp only [one_pow] at this
      linarith
    · have hpow_neg : x ^ p < 0 := hp.pow_neg hneg
      linarith
  · rfl
  · have : 1 ^ p < x ^ p := pow_lt_pow_left₀ hgt zero_le_one hp_pos.ne'
    simp only [one_pow] at this
    linarith

private lemma neg_one_zpow_pow_odd {G : Type*} [CommGroup G] {u : G}
    (hu : u ^ 2 = 1) {p : ℕ} (hp : Odd p) (k : ℤ) : (u ^ k) ^ p = u ^ k := by
  obtain ⟨t, rfl⟩ := hp
  rw [← zpow_natCast, ← zpow_mul]
  have h1 : u ^ (k * ((2 * t + 1 : ℕ) : ℤ)) = (u ^ (2 : ℤ)) ^ (k * (t : ℤ)) * u ^ k := by
    rw [← zpow_mul, ← zpow_add]; congr 1; push_cast; ring
  have h2 : u ^ (2 : ℤ) = 1 := by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hu]
  rw [h1, h2, one_zpow, one_mul]

/-- Theorem 1 (effective threshold form): for every odd prime `p ≥ 3`, there exists `L₀ ≥ 3` such
that `p` does not divide `Ennola.unitIndex l` for any `l ≥ L₀`. -/
theorem exists_not_dvd_unitIndex_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ L₀ ≥ 3, ∀ l : ℕ, L₀ ≤ l → ¬ (p ∣ unitIndex l) := by
  classical
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let S : Finset (ℤ × ℤ) := (shortPairsFinset p).filter (fun ab ↦ Int.gcd ab.1 ab.2 = 1)
  have hbound : ∀ ab ∈ S, ∃ L ≥ 3, ∀ l : ℕ, L ≤ l →
      ∀ {K : Type} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ p = (-1 : (𝓞 K)ˣ) ^ (ab.1 + ab.2) * ennolaUnit ε hε ^ ab.1 *
              ennolaUnitSubOne ε hε ^ ab.2 := by
    intro ab hab
    rw [Finset.mem_filter, mem_shortPairsFinset_iff] at hab
    obtain ⟨L, hL, hnot⟩ := not_isPow_of_short_coprime hp3 hp_odd hab.2 hab.1.1 hab.1.2.2
    exact ⟨L, hL, fun l hl K _ _ hfin ε hε ↦ hnot l hl hfin ε hε⟩
  let thresh : ℤ × ℤ → ℕ := fun ab ↦
    if h : ab ∈ S then Classical.choose (hbound ab h) else 3
  refine ⟨max 3 (S.sup thresh), le_max_left _ _, fun l hl hdvd ↦ ?_⟩
  have hl3 : 3 ≤ l := (le_max_left _ _).trans hl
  obtain ⟨η, hη_not, hη_pow⟩ := exists_pow_mem_unitSubgroup_of_prime_dvd hl3 hp hdvd
  obtain ⟨s, a₀, b₀, hη_eq⟩ := (mem_unitSubgroup_iff (aeval_gen l) (η ^ p)).mp hη_pow
  have hndvd : ¬ ((p : ℤ) ∣ a₀ ∧ (p : ℤ) ∣ b₀) := by
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    let w : (𝓞 (EnnolaField l))ˣ :=
      (-1 : (𝓞 (EnnolaField l))ˣ) ^ s * ennolaUnit (gen l) (aeval_gen l) ^ a' *
        ennolaUnitSubOne (gen l) (aeval_gen l) ^ b'
    have hw_pow : w ^ p = η ^ p := by
      rw [hη_eq]
      dsimp only [w]
      rw [mul_pow, mul_pow,
        neg_one_zpow_pow_odd (show (-1 : (𝓞 (EnnolaField l))ˣ) ^ 2 = 1 by simp) hp_odd,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ha', hb',
        mul_comm a' (p : ℤ), mul_comm b' (p : ℤ)]
    have hq_pow : (η * w⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, hw_pow, mul_inv_cancel]
    obtain ⟨σ₁, _, _, _, _, _, _, _⟩ :=
      realEmbeddings_of_aeval (by exact_mod_cast hl3) (finrank_ennolaField l) (aeval_gen l)
    have hσ_pow : (σ₁ (((η * w⁻¹ : (𝓞 (EnnolaField l))ˣ) : 𝓞 (EnnolaField l)) :
        EnnolaField l)) ^ p = 1 := by
      have h := congrArg (fun u : (𝓞 (EnnolaField l))ˣ ↦
        σ₁ ((u : 𝓞 (EnnolaField l)) : EnnolaField l)) hq_pow
      simpa [Units.val_pow_eq_pow_val, map_pow, map_one] using h
    have hσ_one : σ₁ (((η * w⁻¹ : (𝓞 (EnnolaField l))ˣ) : 𝓞 (EnnolaField l)) :
        EnnolaField l) = 1 := odd_pow_eq_one_in_real hp_odd hσ_pow
    have hval_one : (((η * w⁻¹ : (𝓞 (EnnolaField l))ˣ) : 𝓞 (EnnolaField l)) :
        EnnolaField l) = 1 := σ₁.injective (by rw [hσ_one, map_one])
    have hu_one : η * w⁻¹ = 1 := Units.ext (Subtype.ext hval_one)
    have hηw : η = w := eq_of_mul_inv_eq_one hu_one
    have hw_mem : w ∈ unitSubgroup (gen l) (aeval_gen l) :=
      (mem_unitSubgroup_iff (aeval_gen l) w).mpr ⟨s, a', b', rfl⟩
    exact hη_not (hηw ▸ hw_mem)
  obtain ⟨a, b, hdiv, hgcd, hb0, hQlo, hQhi⟩ :=
    exists_short_primitive_sublattice hp hndvd
  obtain ⟨k, x, y, ha_eq, hb_eq⟩ := exists_mul_add_of_sublattice hp hndvd hdiv
  have hab_mem : (a, b) ∈ S :=
    Finset.mem_filter.mpr ⟨mem_shortPairsFinset_of_eisensteinNorm_le hb0 hQlo hQhi, hgcd⟩
  have hL_le : Classical.choose (hbound (a, b) hab_mem) ≤ l := by
    have h1 : thresh (a, b) ≤ S.sup thresh := Finset.le_sup (f := thresh) hab_mem
    have h2 : thresh (a, b) = Classical.choose (hbound (a, b) hab_mem) := dite_eq_left hab_mem
    exact (h2 ▸ h1).trans ((le_max_right _ _).trans hl)
  have hnot := (Classical.choose_spec (hbound (a, b) hab_mem)).2 l hL_le
    (finrank_ennolaField l) (gen l) (aeval_gen l)
  refine hnot ⟨(-1 : (𝓞 (EnnolaField l))ˣ) ^ (a + b - k * s) * η ^ k *
      ennolaUnit (gen l) (aeval_gen l) ^ x * ennolaUnitSubOne (gen l) (aeval_gen l) ^ y, ?_⟩
  have hneg1 : ((-1 : (𝓞 (EnnolaField l))ˣ) ^ (a + b - k * s)) ^ p =
      (-1 : (𝓞 (EnnolaField l))ˣ) ^ (a + b - k * s) :=
    neg_one_zpow_pow_odd (by simp) hp_odd _
  have hηk : (η ^ k) ^ p = (η ^ p) ^ k := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [mul_pow, mul_pow, mul_pow, hneg1, hηk, hη_eq, mul_zpow, mul_zpow]
  simp only [← zpow_natCast, ← zpow_mul]
  calc (-1 : (𝓞 (EnnolaField l))ˣ) ^ (a + b - k * s) *
        ((-1 : (𝓞 (EnnolaField l))ˣ) ^ (s * k) *
          ennolaUnit (gen l) (aeval_gen l) ^ (a₀ * k) *
          ennolaUnitSubOne (gen l) (aeval_gen l) ^ (b₀ * k)) *
        ennolaUnit (gen l) (aeval_gen l) ^ (x * (p : ℤ)) *
        ennolaUnitSubOne (gen l) (aeval_gen l) ^ (y * (p : ℤ))
      = ((-1 : (𝓞 (EnnolaField l))ˣ) ^ (a + b - k * s) *
          (-1 : (𝓞 (EnnolaField l))ˣ) ^ (s * k)) *
        (ennolaUnit (gen l) (aeval_gen l) ^ (a₀ * k) *
          ennolaUnit (gen l) (aeval_gen l) ^ (x * (p : ℤ))) *
        (ennolaUnitSubOne (gen l) (aeval_gen l) ^ (b₀ * k) *
          ennolaUnitSubOne (gen l) (aeval_gen l) ^ (y * (p : ℤ))) := by ac_rfl
    _ = (-1 : (𝓞 (EnnolaField l))ˣ) ^ (a + b) *
          ennolaUnit (gen l) (aeval_gen l) ^ a *
          ennolaUnitSubOne (gen l) (aeval_gen l) ^ b := by
        rw [← zpow_add, ← zpow_add, ← zpow_add,
          show a + b - k * s + s * k = a + b by ring,
          show a₀ * k + x * (p : ℤ) = a by linarith,
          show b₀ * k + y * (p : ℤ) = b by linarith]

/-- Theorem 1 (finiteness form, weak form of Ennola's conjecture): for every prime `p ≥ 3`, there
are only finitely many integers `l ≥ 3` for which `p` divides the unit index
`Ennola.unitIndex l`. -/
theorem weak_ennola_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Set.Finite {l : ℕ | 3 ≤ l ∧ p ∣ unitIndex l} := by
  obtain ⟨L₀, _, hL₀⟩ := exists_not_dvd_unitIndex_of_prime hp hp3
  refine (Set.finite_lt_nat L₀).subset fun l hl ↦ ?_
  by_contra hge
  exact hL₀ l (Nat.le_of_not_lt hge) hl.2

/-- Universal cubic-field form of Theorem 1 for a single prime `p ≥ 3`: for all sufficiently large
`l`, `p` does not divide the index of `Ennola.unitSubgroup ε hε` in any cubic number field `K`
containing a root `ε : 𝓞 K` of `Ennola.ennolaPoly l`. -/
theorem weak_ennola_prime_of_aeval {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ (p ∣ (unitSubgroup ε hε).index) := by
  obtain ⟨L₀, hL₀, hnot⟩ := exists_not_dvd_unitIndex_of_prime hp hp3
  refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ↦ ?_⟩
  rw [unitSubgroup_index_eq_unitIndex hfin ε hε]
  exact hnot l hl

/-- Theorem 1 (factorial coprimality form): for every natural number `N` (in particular every
`N ≥ 2`), there exists `L_N ≥ 3` such that `Nat.Coprime (Ennola.unitIndex l) N.factorial` for all
`l ≥ L_N`. -/
theorem weak_ennola_factorial (N : ℕ) :
    ∃ L_N ≥ 3, ∀ l : ℕ, L_N ≤ l → Nat.Coprime (unitIndex l) N.factorial := by
  classical
  let P : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime
  have hbound : ∀ p ∈ P, ∃ L ≥ 3, ∀ l : ℕ, L ≤ l → ¬ (p ∣ unitIndex l) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    by_cases hp2 : p = 2
    · subst hp2
      exact ⟨300, by omega, fun l hl ↦ not_two_dvd_unitIndex_of_ge hl⟩
    · exact exists_not_dvd_unitIndex_of_prime hp.2 (by omega)
  let thresh : ℕ → ℕ := fun p ↦ if h : p ∈ P then Classical.choose (hbound p h) else 3
  refine ⟨max 3 (P.sup thresh), le_max_left _ _, fun l hl ↦ ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp_j : p ∣ unitIndex l := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp_f : p ∣ N.factorial := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hp_le : p ≤ N := (Nat.Prime.dvd_factorial hp).mp hp_f
  have hp_mem : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩
  have hL_le : Classical.choose (hbound p hp_mem) ≤ l := by
    have h1 : thresh p ≤ P.sup thresh := Finset.le_sup (f := thresh) hp_mem
    have h2 : thresh p = Classical.choose (hbound p hp_mem) := dite_eq_left hp_mem
    exact (h2 ▸ h1).trans ((le_max_right _ _).trans hl)
  exact (Classical.choose_spec (hbound p hp_mem)).2 l hL_le hp_j

/-- Universal cubic-field form of Theorem 1 (factorial coprimality): for every natural number `N`,
there exists `L_N ≥ 3` such that for all `l ≥ L_N`, in every cubic number field `K` containing a
root `ε : 𝓞 K` of `Ennola.ennolaPoly l`, the index `(unitSubgroup ε hε).index` is coprime to
`N.factorial`. -/
theorem weak_ennola_factorial_of_aeval (N : ℕ) :
    ∃ L_N ≥ 3, ∀ (l : ℕ), L_N ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          Nat.Coprime (unitSubgroup ε hε).index N.factorial := by
  obtain ⟨L_N, hL_N, hcop⟩ := weak_ennola_factorial N
  refine ⟨L_N, hL_N, fun l hl K _ _ hfin ε hε ↦ ?_⟩
  rw [unitSubgroup_index_eq_unitIndex hfin ε hε]
  exact hcop l hl

end WeakEnnola

end Ennola

end Papers.arxiv_2410_21158
