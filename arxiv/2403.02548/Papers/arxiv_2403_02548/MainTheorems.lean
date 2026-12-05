module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Martin, Chau Nguyen, "The least
   primary factor of the multiplicative group", arXiv:2403.02548v1,
   https://arxiv.org/abs/2403.02548v1. Copyright © 2024 Greg Martin, Chau Nguyen (retained under
   CC BY 4.0: https://creativecommons.org/licenses/by/4.0/), provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02548.Asymptotics
public import Papers.arxiv_2403_02548.EulerFactorsQ4
public import Papers.arxiv_2403_02548.EulerFactorsQ5

/-!
# Main Specialized Asymptotics (`Theorem 1.4`) and Concrete Witnesses

Combines the general asymptotic formula (`Theorem 1.3`, proved in `Asymptotics.lean`) with the
explicit constant evaluations for $C_3$, $C_4$, and $C_5$ (`EulerFactors.lean`,
`EulerFactorsQ4.lean`, and `EulerFactorsQ5.lean`) to establish **Theorem 1.4** of Greg Martin
and Chau Nguyen, *The least primary factor of the
multiplicative group*, `arXiv:2403.02548v1`, together with concrete membership witnesses for
$\mathcal{E}_2$, $\mathcal{E}_3$, $\mathcal{E}_4$, and $\mathcal{E}_5$. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02548.theorem_excCountSet_three` — asymptotic for $\#\mathcal{E}_3(x)$.
* `Papers.arxiv_2403_02548.theorem_excCountSet_four` — asymptotic for $\#\mathcal{E}_4(x)$.
* `Papers.arxiv_2403_02548.theorem_excCountSet_five` — asymptotic for $\#\mathcal{E}_5(x)$.
* `Papers.arxiv_2403_02548.theorem_q345` — **Theorem 1.4**,
  bundling the asymptotics for $q \in \{3, 4, 5\}$ with the explicit formulas for $C_3$, repaired
  $C_4$, and repaired $C_5$.
* `Papers.arxiv_2403_02548.leastPrimaryFactor_witnesses` — concrete non-vacuity check showing
  $S(3) = 2$, $S(13) = 3$, $S(5) = 4$, and $S(41) = 5$.

## Source correspondence

* `\label{q=3,4,5 theorem}` (`Theorem 1.4`) — `theorem_excCountSet_three`,
  `theorem_excCountSet_four`, `theorem_excCountSet_five`, `theorem_q345`.
* `\label{C3}` (eq. `(1.1)`), `\label{C4}` (eq. `(1.2)`, repaired), `\label{C5}` (eq. `(1.3)`,
  repaired) — combined in `theorem_q345`.
-/

public section

namespace Papers.arxiv_2403_02548

/-! ### 1. Specialized asymptotics for $q = 3, 4, 5$ (`Theorem 1.4`) -/

/-- **Theorem 1.4 ($q = 3$)**:
$$\#\mathcal{E}_3(x) = C_3 \frac{x}{(\log x)^{1/2}} + O\left(\frac{x}{(\log x)^{2/3}}\right)$$
for all $x \ge 2$. -/
theorem theorem_excCountSet_three :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((excCountSet 3 x).card : ℝ) - leadingConst 3 * x / Real.log x ^ (1 / 2 : ℝ)| ≤
        C * (x / Real.log x ^ (2 / 3 : ℝ)) := by
  have h := (theorem_main (q := 3) (Nat.prime_three.isPrimePow) (by decide)).2
  rw [exponentBeta_three, nextPrimePower_three, exponentBeta_four] at h
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using h

/-- **Theorem 1.4 ($q = 4$)**:
$$\#\mathcal{E}_4(x) = C_4 \frac{x}{(\log x)^{2/3}} + O\left(\frac{x}{(\log x)^{5/6}}\right)$$
for all $x \ge 2$. -/
theorem theorem_excCountSet_four :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((excCountSet 4 x).card : ℝ) - leadingConst 4 * x / Real.log x ^ (2 / 3 : ℝ)| ≤
        C * (x / Real.log x ^ (5 / 6 : ℝ)) := by
  have h4 : IsPrimePow 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide]
    exact Nat.prime_two.isPrimePow.pow (by decide)
  have h := (theorem_main (q := 4) h4 (by decide)).2
  rw [exponentBeta_four, nextPrimePower_four, exponentBeta_five] at h
  simpa only [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] using h

/-- **Theorem 1.4 ($q = 5$)**:
$$\#\mathcal{E}_5(x) = C_5 \frac{x}{(\log x)^{5/6}} + O\left(\frac{x}{(\log x)^{13/15}}\right)$$
for all $x \ge 2$. -/
theorem theorem_excCountSet_five :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((excCountSet 5 x).card : ℝ) - leadingConst 5 * x / Real.log x ^ (5 / 6 : ℝ)| ≤
        C * (x / Real.log x ^ (13 / 15 : ℝ)) := by
  have h := (theorem_main (q := 5) (Nat.prime_five.isPrimePow) (by decide)).2
  rw [exponentBeta_five, nextPrimePower_five, exponentBeta_seven] at h
  simpa only [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show (1 : ℝ) - 2 / 15 = 13 / 15 by norm_num] using h

/-- **Theorem 1.4** (`\label{q=3,4,5 theorem}`, with repaired eqs. `(1.2)` and `(1.3)`):
asymptotic formulas for $\#\mathcal{E}_3(x)$, $\#\mathcal{E}_4(x)$, and $\#\mathcal{E}_5(x)$
together with the explicit formulas for $C_3$, $C_4$, and $C_5$. -/
theorem theorem_q345 :
    (∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((excCountSet 3 x).card : ℝ) - leadingConst 3 * x / Real.log x ^ (1 / 2 : ℝ)| ≤
        C * (x / Real.log x ^ (2 / 3 : ℝ))) ∧
    (∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((excCountSet 4 x).card : ℝ) - leadingConst 4 * x / Real.log x ^ (2 / 3 : ℝ)| ≤
        C * (x / Real.log x ^ (5 / 6 : ℝ))) ∧
    (∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((excCountSet 5 x).card : ℝ) - leadingConst 5 * x / Real.log x ^ (5 / 6 : ℝ)| ≤
        C * (x / Real.log x ^ (13 / 15 : ℝ))) ∧
    (leadingConst 3 = 3 / (4 * Real.sqrt 2) * Real.sqrt eulerProdModFourOne) ∧
    (leadingConst 4 =
      3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) *
        ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re) ^ (1 / 2 : ℝ) *
        ((∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).re) ^ (-(1 / 4 : ℝ)) *
        ((∏ χ ∈ charSetFourNonprinc, χ.LFunction 1).re) ^ (1 / 12 : ℝ) *
        eulerProdMod36RootOne) ∧
    (leadingConst 5 =
      3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
        ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 4 : ℝ) *
        ((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ (-(1 / 8 : ℝ)) *
        ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
        eulerProdMod72RootOne) :=
  ⟨theorem_excCountSet_three, theorem_excCountSet_four, theorem_excCountSet_five,
    leadingConst_three_eq, leadingConst_four_eq, leadingConst_five_eq⟩

/-! ### 2. Concrete non-vacuity witnesses for $S(n)$ -/

private lemma leastPrimaryFactor_odd_prime_eq {p ℓ₀ s₀ : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hℓ₀ : ℓ₀.Prime) (hs₀ : 1 ≤ s₀) (hfac₀ : (p - 1).factorization ℓ₀ = s₀)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ p - 1 → ℓ₀ ^ s₀ ≤ ℓ ^ ((p - 1).factorization ℓ)) :
    leastPrimaryFactor p = ((ℓ₀ ^ s₀ : ℕ) : ENat) := by
  have h := leastPrimaryFactor_odd_prime_pow hp hp_odd (le_refl 1)
  rw [pow_one] at h
  rw [h]
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨ℓ₀, s₀, hℓ₀, hs₀, hfac₀, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨ℓ, s, hℓ, hs, hfac, rfl⟩
    have hdvd : ℓ ∣ p - 1 := by
      have hne : (p - 1).factorization ℓ ≠ 0 := by omega
      exact (Nat.Prime.dvd_iff_one_le_factorization hℓ (by have := hp.two_le; omega)).mpr
        (by omega)
    exact ENat.natCast_le_natCast.mpr (hfac ▸ hmin ℓ hℓ hdvd)

/-- Concrete witnesses verifying non-vacuity of $\mathcal{E}_2$, $\mathcal{E}_3$,
$\mathcal{E}_4$, and $\mathcal{E}_5$: $S(3) = 2$, $S(13) = 3$, $S(5) = 4$, and $S(41) = 5$. -/
theorem leastPrimaryFactor_witnesses :
    leastPrimaryFactor 3 = 2 ∧
    leastPrimaryFactor 13 = 3 ∧
    leastPrimaryFactor 5 = 4 ∧
    leastPrimaryFactor 41 = 5 := by
  have h3 : leastPrimaryFactor 3 = 2 := by
    have hfac : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    refine (leastPrimaryFactor_odd_prime_eq Nat.prime_three (by decide) Nat.prime_two (le_refl 1)
      hfac fun ℓ hℓ hdvd ↦ ?_).trans (by norm_num)
    have hℓ2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hdvd
    subst hℓ2; rw [hfac]
  have h13 : leastPrimaryFactor 13 = 3 := by
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    have hf2 : (12 : ℕ).factorization 2 = 2 := by
      rw [h12, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3))]
    have hf3 : (12 : ℕ).factorization 3 = 1 := by
      rw [h12, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide),
        Nat.Prime.factorization_self Nat.prime_three]
    refine (leastPrimaryFactor_odd_prime_eq (by decide) (by decide) Nat.prime_three (le_refl 1)
      hf3 fun ℓ hℓ hdvd ↦ ?_).trans (by norm_num)
    have hle : ℓ ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    have h23 : ℓ = 2 ∨ ℓ = 3 := by
      interval_cases ℓ <;> first | exact Or.inl rfl | exact Or.inr rfl |
        (exfalso; revert hℓ hdvd; decide)
    rcases h23 with rfl | rfl
    · rw [hf2]; norm_num
    · rw [hf3]
  have h5 : leastPrimaryFactor 5 = 4 := by
    have hf2 : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same]
    refine (leastPrimaryFactor_odd_prime_eq Nat.prime_five (by decide) Nat.prime_two (by decide)
      hf2 fun ℓ hℓ hdvd ↦ ?_).trans (by norm_num)
    have hℓ2 : ℓ = 2 :=
      (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
        (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 from hdvd))
    subst hℓ2; rw [hf2]
  have h41 : leastPrimaryFactor 41 = 5 := by
    have h40 : (40 : ℕ) = 2 ^ 3 * 5 := by norm_num
    have hf2 : (40 : ℕ).factorization 2 = 3 := by
      rw [h40, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5))]
    have hf5 : (40 : ℕ).factorization 5 = 1 := by
      rw [h40, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide),
        Nat.Prime.factorization_self Nat.prime_five]
    refine (leastPrimaryFactor_odd_prime_eq (by decide) (by decide) Nat.prime_five (le_refl 1)
      hf5 fun ℓ hℓ hdvd ↦ ?_).trans (by norm_num)
    have hle : ℓ ≤ 40 := Nat.le_of_dvd (by decide) hdvd
    have h25 : ℓ = 2 ∨ ℓ = 5 := by
      have hmul : ℓ ∣ 2 ^ 3 * 5 := hdvd
      rcases hℓ.dvd_mul.mp hmul with h1 | h2
      · left; exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h1)
      · right; exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_five).mp h2
    rcases h25 with rfl | rfl
    · rw [hf2]; norm_num
    · rw [hf5]
  exact ⟨h3, h13, h5, h41⟩

end Papers.arxiv_2403_02548

end
