module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzhen Zhao, Yanxun Chang, "The weight
   distributions of some linear codes derived from Kloosterman sums", arXiv:2407.10051 (v1),
   https://arxiv.org/abs/2407.10051. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10051.MinimalSubcodes

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace

/-!
# Examples 3.1--3.3, Counterexamples, and Non-Vacuity Witnesses

Formalization of Examples 3.1, 3.2, and 3.3, formal counterexamples to the unconditional
four-weight claim in Theorem 3.1 ($(p, t) = (2, 4)$, $S = 1$) and the unconditional Table 2 claim
in Corollary 3.2 ($g(X) = X^6 + X^3 + 1$ at $(p, t) = (2, 3)$), and closed non-vacuity witnesses
on `GaloisField 2 6` and `GaloisField 2 8` for Mengzhen Zhao and Yanxun Chang, *The weight
distributions of some linear codes derived from Kloosterman sums* (`arXiv:2407.10051v1`).

## Main declarations

- **Example 3.1**: `kloostermanSumCanonical_zmod_two_one`, `deltaCharSum_two`,
  `deltaCharSum_two_three`, `deltaCharSumInt_two_three`, `card_definingSet_two_three`,
  `finrank_codeCD_two_three`, `weightPolynomial_codeCD_two_three`,
  `hammingMinDist_codeCD_two_three`.
- **Counterexample to Theorem 3.1**: `deltaCharSum_two_four`, `deltaCharSumInt_two_four`,
  `counterexample_theorem3_1_two_four`, `exists_counterexample_theorem3_1_two_four`,
  `not_forall_card_nonzeroWeights_codeCD_eq_four`.
- **Examples 3.2 & 3.3 and Counterexample to Corollary 3.2**: `polyX6AddXAdd1`, `polyX6AddX3Add1`,
  `example3_2_codeCD1`, `example3_3_codeCD2_x6_add_x_add_1`,
  `counterexample_corollary3_2_x6_add_x3_add_1`, `exists_counterexample_corollary3_2`,
  `not_forall_weightDistribution_codeCD2_eq_table2`,
  `exists_example3_1_3_2_3_3`, `exists_joint_main_theorems_witness`.

## Source correspondence

- `main.tex` (`arXiv:2407.10051v1`, Section 3): Example 3.1
  (lines 208--211), Example 3.2 (lines 221--224), Example 3.3 (lines 266--269), plus
  counterexamples to Theorem 3.1 (lines 187--206) and Corollary 3.2 (lines 228--264, proof
  lines 442--444).

## Formalization Notes

- **Counterexample to Theorem 3.1 (Table 1)**: `counterexample_theorem3_1_two_four` and
  `exists_counterexample_theorem3_1_two_four` prove that at $(p, t) = (2, 4)$, $S = 1 = p - 1$,
  $w_2 = w_3 = 15360$, $A_{15360}(C_D) = 136$, and $C_D$ has only $3$ nonzero weights.
- **Counterexample to Corollary 3.2 (Table 2)**: `counterexample_corollary3_2_x6_add_x3_add_1` and
  `exists_counterexample_corollary3_2` prove that for $g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$ at
  $(p, t) = (2, 3)$, $A_1(C_{D2}^\perp) = 1$, $d(C_{D2}^\perp) = 1 < 2$, and
  $W_{C_{D2}}(1, X) = 1 + 28 X^{960} + 2015 X^{1024} + 4 X^{1216}$.
-/

public section

namespace Papers.arxiv_2407_10051

open Finset Polynomial

/-! ### 1. Example 3.1 ($p = 2, t = 3$) and Theorem 3.1 counterexample ($p = 2, t = 4$) -/

section Example31

/-- In characteristic $p = 2$, $K_1(1) = 1$ (Example 3.1, line 209). -/
theorem kloostermanSumCanonical_zmod_two_one : kloostermanSumCanonical (1 : ZMod 2) = 1 := by
  rw [kloostermanSumCanonical_def]
  have huniv : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by decide
  rw [huniv, Finset.sum_singleton]
  have h0 : (1 : ZMod 2) * ((1 : (ZMod 2)ˣ) : ZMod 2) + (↑(1 : (ZMod 2)ˣ)⁻¹ : ZMod 2) = 0 := by
    decide
  rw [h0, AddChar.map_zero_eq_one]

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod 2) Fq]

/-- **Example 3.1 (line 209)**: for $p = 2$ and any $t > 0$,
$S = \sum_{i = 0}^{\lfloor t / 2 \rfloor} (-1)^{t - i} \frac{t}{t - i} \binom{t - i}{i} 2^i$. -/
theorem deltaCharSum_two {t : ℕ} (ht : 0 < t) (hq : Fintype.card Fq = 2 ^ (2 * t)) :
    deltaCharSum Fq 2 t =
      ∑ i ∈ Finset.range (t / 2 + 1),
        (-1 : ℂ) ^ (t - i) * ((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) *
          (2 : ℂ) ^ i := by
  rw [deltaCharSum_eq_carlitz_waring ht hq]
  have herase : Finset.univ.erase (0 : ZMod 2) = {1} := by decide
  rw [herase]
  simp only [Finset.sum_singleton, one_pow, kloostermanSumCanonical_zmod_two_one, mul_one]
  norm_cast

/-- For $p = 2, t = 3$, $S = 5$ in $\mathbb{C}$ (Example 3.1, line 210). -/
theorem deltaCharSum_two_three (hq : Fintype.card Fq = 2 ^ (2 * 3)) : deltaCharSum Fq 2 3 = 5 := by
  rw [deltaCharSum_two (by decide) hq]
  rw [show (3 : ℕ) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- For $p = 2, t = 3$, $S = 5$ in $\mathbb{Z}$ (Example 3.1, line 210). -/
theorem deltaCharSumInt_two_three (hq : Fintype.card Fq = 2 ^ (2 * 3)) :
    deltaCharSumInt Fq 2 3 = 5 := by
  apply Int.cast_injective (α := ℂ)
  rw [coe_deltaCharSumInt_eq_deltaCharSum, deltaCharSum_two_three hq]
  norm_num

/-- For $p = 2, t = 3$, the code length is $n = |D| = 2047$ (Example 3.1, line 210). -/
theorem card_definingSet_two_three (hq : Fintype.card Fq = 2 ^ (2 * 3)) :
    (definingSet Fq 2 3).card = 2047 := by
  rw [card_definingSet (by decide) hq]
  rfl

/-- For $p = 2, t = 3$, the code dimension is $\dim_{\mathbb{F}_2}(C_D) = 12$
(Example 3.1, line 210). -/
theorem finrank_codeCD_two_three (hq : Fintype.card Fq = 2 ^ (2 * 3)) :
    Module.finrank (ZMod 2) (codeCD Fq 2 3) = 12 := by
  rw [finrank_codeCD (by decide) hq]

/-- For $p = 2, t = 3$, the weight enumerator of $C_D$ is
$1 + X^{448} + 49 X^{960} + 4031 X^{1024} + 14 X^{1216}$ (Example 3.1, line 210). -/
theorem weightPolynomial_codeCD_two_three (hq : Fintype.card Fq = 2 ^ (2 * 3)) :
    (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod 2)).weightPolynomial =
      1 + Polynomial.X ^ 448 + 49 * Polynomial.X ^ 960 + 4031 * Polynomial.X ^ 1024 +
        14 * Polynomial.X ^ 1216 := by
  have hw2 : weightW2 Fq 2 3 = 448 := by rw [weightW2_def, deltaCharSumInt_two_three hq]; rfl
  have hw3 : weightW3 Fq 2 3 = 960 := by rw [weightW3_def, deltaCharSumInt_two_three hq]; rfl
  have hw4 : weightW4 Fq 2 3 = 1216 := by rw [weightW4_def, deltaCharSumInt_two_three hq]; rfl
  have hf3 : freqW3 Fq 2 3 = 49 := by rw [freqW3_def, deltaCharSumInt_two_three hq]; rfl
  have hf4 : freqW4 Fq 2 3 = 14 := by rw [freqW4_def, deltaCharSumInt_two_three hq]; rfl
  rw [weightPolynomial_codeCD (by decide) hq, show weightW1 2 3 = 1024 from rfl, hw2, hw3, hw4,
    show freqW1 2 3 = 4031 from rfl, show freqW2 2 = 1 from rfl, hf3, hf4]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat]
  ring

/-- For $p = 2, t = 3$, the minimum Hamming distance of $C_D$ is $d = 448$
(Example 3.1, line 210). -/
theorem hammingMinDist_codeCD_two_three (hq : Fintype.card Fq = 2 ^ (2 * 3)) :
    (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod 2)).hammingMinDist = 448 := by
  have hfin : (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod 2)).Finite := Set.toFinite _
  rw [show (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod 2)) =
      ((codeCD Fq 2 3).toAddSubgroup : Set (definingSet Fq 2 3 → ZMod 2)) from rfl,
    Set.hammingMinDist_eq_sInf_weightDistribution hfin]
  have hw2 : weightW2 Fq 2 3 = 448 := by rw [weightW2_def, deltaCharSumInt_two_three hq]; rfl
  have hw3 : weightW3 Fq 2 3 = 960 := by rw [weightW3_def, deltaCharSumInt_two_three hq]; rfl
  have hw4 : weightW4 Fq 2 3 = 1216 := by rw [weightW4_def, deltaCharSumInt_two_three hq]; rfl
  have hf3 : freqW3 Fq 2 3 = 49 := by rw [freqW3_def, deltaCharSumInt_two_three hq]; rfl
  have hf4 : freqW4 Fq 2 3 = 14 := by rw [freqW4_def, deltaCharSumInt_two_three hq]; rfl
  have hset : {w : ℕ | 0 < w ∧ (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod
      2)).weightDistribution w ≠ 0} = {448, 960, 1024, 1216} := by
    ext w
    change (0 < w ∧ (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod 2)).weightDistribution w ≠ 0) ↔
      (w = 448 ∨ w = 960 ∨ w = 1024 ∨ w = 1216)
    rw [weightDistribution_codeCD_eq (by decide) hq, show weightW1 2 3 = 1024 from rfl, hw2, hw3,
      hw4, show freqW1 2 3 = 4031 from rfl, show freqW2 2 = 1 from rfl, hf3, hf4]
    by_cases hw0 : w = 0
    · subst hw0; simp
    · by_cases h448 : w = 448
      · subst h448; decide
      · by_cases h960 : w = 960
        · subst h960; decide
        · by_cases h1024 : w = 1024
          · subst h1024; decide
          · by_cases h1216 : w = 1216
            · subst h1216; decide
            · simp [hw0, h448, h960, h1024, h1216]
  change sInf {w : ℕ | 0 < w ∧ (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod
    2)).weightDistribution w ≠ 0} = 448
  rw [hset]
  refine le_antisymm (Nat.sInf_le (by simp)) (le_csInf ⟨448, by simp⟩ ?_)
  rintro w (rfl | rfl | rfl | rfl) <;> omega

/-- For $p = 2, t = 4$, $S = 1$ in $\mathbb{C}$. -/
theorem deltaCharSum_two_four (hq : Fintype.card Fq = 2 ^ (2 * 4)) : deltaCharSum Fq 2 4 = 1 := by
  rw [deltaCharSum_two (by decide) hq]
  rw [show (4 : ℕ) / 2 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num

/-- For $p = 2, t = 4$, $S = 1 = p - 1$ in $\mathbb{Z}$. -/
theorem deltaCharSumInt_two_four (hq : Fintype.card Fq = 2 ^ (2 * 4)) :
    deltaCharSumInt Fq 2 4 = 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [coe_deltaCharSumInt_eq_deltaCharSum, deltaCharSum_two_four hq]
  norm_num

/-- **Counterexample to unconditional Theorem 3.1**: for $p = 2$ and $t = 4$ ($t > 2$,
$m = 8$, $q = 256$), $S = 1 = p - 1$, causing $w_2 = w_3 = 15360$. Consequently:
- $C_D$ has only $3$ nonzero weights $\{15360, 16384, 17408\}$ (refuting the claim in Theorem 3.1
  that $C_D$ is always a four-weight code),
- $A_{15360}(C_D) = 136$, whereas Table 1 lists separate frequencies $\mathrm{freqW2} = 1$ and
  $\mathrm{freqW3} = 135$, and
- $W_{C_D}(1, X) = 1 + 136 X^{15360} + 65279 X^{16384} + 120 X^{17408}$. -/
theorem counterexample_theorem3_1_two_four (hq : Fintype.card Fq = 2 ^ (2 * 4)) :
    deltaCharSumInt Fq 2 4 = 1 ∧
      weightW1 2 4 = 16384 ∧
      weightW2 Fq 2 4 = 15360 ∧
      weightW3 Fq 2 4 = 15360 ∧
      weightW4 Fq 2 4 = 17408 ∧
      freqW1 2 4 = 65279 ∧
      freqW2 2 = 1 ∧
      freqW3 Fq 2 4 = 135 ∧
      freqW4 Fq 2 4 = 120 ∧
      (codeCD Fq 2 4 : Set (definingSet Fq 2 4 → ZMod 2)).weightDistribution 15360 = 136 ∧
      (codeCD Fq 2 4 : Set (definingSet Fq 2 4 → ZMod 2)).weightPolynomial =
        1 + 136 * Polynomial.X ^ 15360 + 65279 * Polynomial.X ^ 16384 +
          120 * Polynomial.X ^ 17408 ∧
      ((Finset.range ((definingSet Fq 2 4).card + 1)).filter fun w ↦
        0 < w ∧ (codeCD Fq 2 4 : Set (definingSet Fq 2 4 → ZMod 2)).weightDistribution w ≠ 0).card =
          3 := by
  have hS : deltaCharSumInt Fq 2 4 = 1 := deltaCharSumInt_two_four hq
  have hw1 : weightW1 2 4 = 16384 := rfl
  have hw2 : weightW2 Fq 2 4 = 15360 := by rw [weightW2_def, hS]; rfl
  have hw3 : weightW3 Fq 2 4 = 15360 := by rw [weightW3_def, hS]; rfl
  have hw4 : weightW4 Fq 2 4 = 17408 := by rw [weightW4_def, hS]; rfl
  have hf1 : freqW1 2 4 = 65279 := rfl
  have hf2 : freqW2 2 = 1 := rfl
  have hf3 : freqW3 Fq 2 4 = 135 := by rw [freqW3_def, hS]; rfl
  have hf4 : freqW4 Fq 2 4 = 120 := by rw [freqW4_def, hS]; rfl
  obtain ⟨_, hA3, hcard3⟩ :=
    card_nonzeroWeights_codeCD_eq_three_of_eq_sub_one (Fq := Fq) (p := 2) (t := 4)
      (by decide) hq (by rw [hS]; norm_num)
  rw [hw3, hf2, hf3] at hA3
  refine ⟨hS, hw1, hw2, hw3, hw4, hf1, hf2, hf3, hf4, hA3, ?_, hcard3⟩
  rw [weightPolynomial_codeCD (by decide) hq, hw1, hw2, hw3, hw4, hf1, hf2, hf3, hf4]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat]
  ring

end Example31

/-- Non-vacuity witness for the Theorem 3.1 counterexample on the canonical finite field
`GaloisField 2 8` ($p = 2$, $t = 4 > 2$, $q = 2^8 = 256$): $C_D$ has only $3$ nonzero weights
($w_2 = w_3 = 15360$ with multiplicity $136 \neq 1, 135$). -/
theorem exists_counterexample_theorem3_1_two_four :
    ∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq) (_ : Algebra (ZMod 2) Fq),
      Fintype.card Fq = 2 ^ (2 * 4) ∧
      deltaCharSumInt Fq 2 4 = 1 ∧
      weightW2 Fq 2 4 = weightW3 Fq 2 4 ∧
      (codeCD Fq 2 4 : Set (definingSet Fq 2 4 → ZMod 2)).weightDistribution 15360 = 136 ∧
      ((Finset.range ((definingSet Fq 2 4).card + 1)).filter fun w ↦
        0 < w ∧ (codeCD Fq 2 4 : Set (definingSet Fq 2 4 → ZMod 2)).weightDistribution w ≠ 0).card =
          3 := by
  classical
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  have hq : Fintype.card (GaloisField 2 8) = 2 ^ (2 * 4) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  obtain ⟨hS, _, hw2, hw3, _, _, _, _, _, hA, _, hcard⟩ :=
    counterexample_theorem3_1_two_four (Fq := GaloisField 2 8) hq
  exact ⟨GaloisField 2 8, inferInstance, inferInstance, inferInstance, inferInstance,
    hq, hS, hw2.trans hw3.symm, hA, hcard⟩

/-- Explicit refutation of the unguarded universal four-weight claim in Theorem 3.1
(`arXiv:2407.10051v1`, lines 187--190): it is false that $C_D$ has $4$ nonzero weights for every
prime $p$, $t > 2$, and finite field $\mathbb{F}_q$ of cardinality $p^{2t}$. -/
theorem not_forall_card_nonzeroWeights_codeCD_eq_four :
    ¬ ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] {p t : ℕ} [Fact p.Prime]
      [Algebra (ZMod p) Fq], 2 < t → Fintype.card Fq = p ^ (2 * t) →
      ((Finset.range ((definingSet Fq p t).card + 1)).filter fun w ↦
        0 < w ∧ (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠
          0).card = 4 := by
  intro hforall
  obtain ⟨Fq, _, _, _, _, hq, _, _, _, hcard⟩ := exists_counterexample_theorem3_1_two_four
  have h4 := hforall Fq (p := 2) (t := 4) (by decide) hq
  omega

/-! ### 3. Examples 3.2 & 3.3 ($X^6 + X + 1$) and Corollary 3.2 Counterexample ($X^6 + X^3 + 1$) -/
section ExamplesAndCounterexample
/-- The polynomial $f(X) = X^6 + X + 1 \in \mathbb{F}_2[X]$ from Examples 3.2 and 3.3. -/
noncomputable def polyX6AddXAdd1 : Polynomial (ZMod 2) := Polynomial.X ^ 6 + Polynomial.X + 1
/-- The counterexample polynomial $g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$ for Corollary 3.2. -/
noncomputable def polyX6AddX3Add1 : Polynomial (ZMod 2) := Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1
/-- Definitional equation for `polyX6AddXAdd1`. -/
theorem polyX6AddXAdd1_def :
    polyX6AddXAdd1 = Polynomial.X ^ 6 + Polynomial.X + 1 := by rfl
/-- Definitional equation for `polyX6AddX3Add1`. -/
theorem polyX6AddX3Add1_def :
    polyX6AddX3Add1 = Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 := by rfl
/-- `polyX6AddXAdd1` is monic of degree $6$. -/
theorem monic_and_natDegree_polyX6AddXAdd1 : polyX6AddXAdd1.Monic ∧ polyX6AddXAdd1.natDegree = 6 :=
    by
  have h1 : (Polynomial.X ^ 6 + Polynomial.X : Polynomial (ZMod 2)).natDegree = 6 :=
    (by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp); have h2 :
    polyX6AddXAdd1.natDegree = 6 :=
    (by rw [polyX6AddXAdd1, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [h1]); refine
    ⟨?_, h2⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, h2, polyX6AddXAdd1]; simp [Polynomial.coeff_X,
    Polynomial.coeff_one]
/-- `polyX6AddX3Add1` is monic of degree $6$. -/
theorem monic_and_natDegree_polyX6AddX3Add1 : polyX6AddX3Add1.Monic ∧ polyX6AddX3Add1.natDegree = 6
    := by
  have h1 : (Polynomial.X ^ 6 + Polynomial.X ^ 3 : Polynomial (ZMod 2)).natDegree = 6 :=
    (by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp); have h2 :
    polyX6AddX3Add1.natDegree = 6 :=
    (by rw [polyX6AddX3Add1, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [h1]);
    refine ⟨?_, h2⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, h2, polyX6AddX3Add1]; simp [Polynomial.coeff_X_pow,
    Polynomial.coeff_one]
/-- Universal characteristic-$2$ power-reduction identities modulo $u^6 + u + 1$. -/
private lemma char_two_pow_mod_x6_add_x_add_1 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (u : R) :
    let f := u ^ 6 + u + 1; u ^ 6 - (u + 1) = f ∧ u ^ 8 - (u ^ 3 + u ^ 2) = u ^ 2 * f ∧ u ^ 16 - (u
      ^ 4 + u + 1) = ((u ^ 8 + u ^ 3 + u ^ 2) * u ^ 2 + 1) * f ∧ u ^ 32 - (u ^ 3 + 1) = ((u ^ 16 + u
      ^ 4 + u + 1) * ((u ^ 8 + u ^ 3 + u ^ 2) * u ^ 2 + 1) + u ^ 2) * f ∧ u ^ 64 - u = ((u ^ 32 + u
      ^ 3 + 1) * ((u ^ 16 + u ^ 4 + u + 1) * ((u ^ 8 + u ^ 3 + u ^ 2) * u ^ 2 + 1) + u ^ 2) + 1) * f
      := by
  dsimp only; refine ⟨by linear_combination -(u + 1) * h2, by linear_combination -(u ^ 3 + u ^ 2) *
    h2, by linear_combination -(u ^ 11 + u ^ 10 + u ^ 6 + u ^ 5 + u ^ 4 + u + 1) * h2, ?_, ?_⟩
  · linear_combination -(u ^ 27 + u ^ 26 + u ^ 22 + u ^ 21 + u ^ 20 + u ^ 17 + u ^ 16 + u ^ 15 + u ^
      14 + u ^ 12 + 2 * u ^ 11 + 2 * u ^ 10 + u ^ 9 + u ^ 8 + u ^ 7 + 2 * u ^ 6 + 2 * u ^ 5 + u ^ 4
      + u ^ 3 + u ^ 2 + u + 1) * h2
  · linear_combination -(u ^ 59 + u ^ 58 + u ^ 54 + u ^ 53 + u ^ 52 + u ^ 49 + u ^ 48 + u ^ 47 + u ^
      46 + u ^ 44 + 2 * u ^ 43 + 2 * u ^ 42 + u ^ 41 + u ^ 40 + u ^ 39 + 2 * u ^ 38 + 2 * u ^ 37 + u
      ^ 36 + u ^ 35 + u ^ 34 + u ^ 33 + u ^ 32 + u ^ 30 + u ^ 29 + u ^ 27 + u ^ 26 + u ^ 25 + u ^ 24
      + u ^ 23 + u ^ 22 + u ^ 21 + 2 * u ^ 20 + u ^ 19 + u ^ 18 + 2 * u ^ 17 + u ^ 16 + 2 * u ^ 15 +
      3 * u ^ 14 + 2 * u ^ 13 + 2 * u ^ 12 + 3 * u ^ 11 + 3 * u ^ 10 + 3 * u ^ 9 + 3 * u ^ 8 + 2 * u
      ^ 7 + 3 * u ^ 6 + 3 * u ^ 5 + 2 * u ^ 4 + u ^ 3 + u ^ 2 + 2 * u + 1) * h2
variable {Fq : Type*} [Field Fq] [Algebra (ZMod 2) Fq]
/-- Any monic degree-$6$ polynomial $p \in \mathbb{F}_2[X]$ with a root $\alpha \in Fq$ satisfying
$\alpha^{2^d} \neq \alpha$ for all $d \in \{1, 2, 3, 4, 5\}$ equals $\mathrm{minpoly}\
(\mathrm{ZMod}\ 2)\ \alpha$ and is irreducible. -/
private lemma irreducible_of_root_pow_ne [Finite Fq] {p : Polynomial (ZMod 2)} {α : Fq} (hp_monic :
    p.Monic) (hp_deg : p.natDegree = 6) (hroot : Polynomial.aeval α p = 0) (hd1 : α ^ 2 ≠ α) (hd2 :
    α ^ 4 ≠ α) (hd3 : α ^ 8 ≠ α) (hd4 : α ^ 16 ≠ α) (hd5 : α ^ 32 ≠ α) : Irreducible p := by
  have hint : IsIntegral (ZMod 2) α := ⟨p, hp_monic, hroot⟩; let K := IntermediateField.adjoin (ZMod
    2) ({α} : Set Fq); let αK : K := ⟨α, IntermediateField.subset_adjoin (ZMod 2) ({α} : Set Fq)
    (Set.mem_singleton α)⟩; let _ : Fintype K := Fintype.ofFinite K; have hcardK : Fintype.card K =
    2 ^ (minpoly (ZMod 2) α).natDegree :=
    (by rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K),
          Nat.card_zmod, IntermediateField.adjoin.finrank hint]); have hpowK : α ^ (2 ^ (minpoly
    (ZMod 2) α).natDegree) = α :=
    (by have h := FiniteField.pow_card αK; rw [hcardK] at h; exact congrArg Subtype.val h); have
    hdvd : minpoly (ZMod 2) α ∣ p := minpoly.dvd (ZMod 2) α hroot; have hdeg_pos : 0 < (minpoly
    (ZMod 2) α).natDegree := (minpoly.irreducible hint).natDegree_pos; have hdeg_le : (minpoly (ZMod
    2) α).natDegree ≤ 6 := hp_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero; have
    hdeg_eq : (minpoly (ZMod 2) α).natDegree = 6 :=
    (by set d := (minpoly (ZMod 2) α).natDegree; by_contra hne; have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4
          ∨ d = 5 := (by omega); rcases this with h | h | h | h | h <;> rw [h] at hpowK <;>
          contradiction); have heq : p = minpoly (ZMod 2) α := by
    rcases hdvd with ⟨q, hq_eq⟩; have hq_deg : q.natDegree = 0 :=
      (by have hq_ne : q ≠ 0 := fun hq0 ↦ hp_monic.ne_zero (by rw [hq_eq, hq0, mul_zero]); have h1
            := Polynomial.natDegree_mul (minpoly.monic hint).ne_zero hq_ne; rw [← hq_eq, hp_deg,
            hdeg_eq] at h1; omega); rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg] at hq_eq; have
      hlead := congrArg Polynomial.leadingCoeff hq_eq; rw [hp_monic.leadingCoeff,
      Polynomial.leadingCoeff_mul, (minpoly.monic hint).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at hlead; rw [hq_eq, ← hlead, Polynomial.C_1, mul_one]
  rw [heq]; exact minpoly.irreducible hint
/-- Every root $\alpha \in Fq$ of `polyX6AddXAdd1` satisfies $\alpha^6 + \alpha + 1 = 0$ and
$\alpha^{2^d} \neq \alpha$ for $1 \le d \le 5$. -/
private lemma root_polyX6AddXAdd1_pow_ne {α : Fq} (hα : Polynomial.aeval α polyX6AddXAdd1 = 0) : α ^
    6 + α + 1 = 0 ∧ α ^ 2 ≠ α ∧ α ^ 4 ≠ α ∧ α ^ 8 ≠ α ∧ α ^ 16 ≠ α ∧ α ^ 32 ≠ α := by
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2;
    have hf : α ^ 6 + α + 1 = 0 :=
    (by simpa [polyX6AddXAdd1, map_add, map_pow, Polynomial.aeval_X] using hα)
  obtain ⟨h6, h8, h16, h32, _⟩ := char_two_pow_mod_x6_add_x_add_1 h2 α; rw [hf] at h6; rw [hf,
    mul_zero] at h8 h16 h32; have h8' : α ^ 8 = α ^ 3 + α ^ 2 := sub_eq_zero.mp h8; have h16' : α ^
    16 = α ^ 4 + α + 1 := sub_eq_zero.mp h16; have h32' : α ^ 32 = α ^ 3 + 1 := sub_eq_zero.mp h32;
    have hd1 : α ^ 2 ≠ α := fun h ↦ one_ne_zero (α := Fq)
    (by linear_combination hf - (α ^ 4 + α ^ 3 + α ^ 2 + α + 1) * h - α * h2); have hd2 : α ^ 4 ≠ α
    := fun h ↦ by
    have ha2 : α ^ 2 = 0 := (by linear_combination α * hf - (α ^ 3 + 1) * h - α * h2); exact
      one_ne_zero (α := Fq)
      (by linear_combination hf - (α ^ 4 + α ^ 2) * ha2 - h + (α ^ 4 - α) * h2)
  have hd3 : α ^ 8 ≠ α := fun h ↦ by
    rw [h8'] at h; exact hd2 (by linear_combination α * h + h - α ^ 3 * h2)
  have hd4 : α ^ 16 ≠ α := fun h ↦ by
    have ha4 : α ^ 4 = -1 := (by linear_combination h - h16'); have ha1 : α = 1 :=
      (by linear_combination -h + (α ^ 12 - α ^ 8 + α ^ 4 - 1) * ha4); exact hd1
      (by rw [ha1, one_pow])
  have hd5 : α ^ 32 ≠ α := fun h ↦ hd1
    (by linear_combination hf - (α ^ 3 + α - 1) * (h - h32') - h2); exact ⟨hf, hd1, hd2, hd3, hd4,
    hd5⟩
/-- Every root $\alpha \in Fq$ of `polyX6AddX3Add1` satisfies $\alpha^6 + \alpha^3 + 1 = 0$ and
$\alpha^{2^d} \neq \alpha$ for $1 \le d \le 5$. -/
private lemma root_polyX6AddX3Add1_pow_ne {α : Fq} (hα : Polynomial.aeval α polyX6AddX3Add1 = 0) : α
    ^ 6 + α ^ 3 + 1 = 0 ∧ α ^ 2 ≠ α ∧ α ^ 4 ≠ α ∧ α ^ 8 ≠ α ∧ α ^ 16 ≠ α ∧ α ^ 32 ≠ α := by
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2;
    have hg : α ^ 6 + α ^ 3 + 1 = 0 :=
    (by simpa [polyX6AddX3Add1, map_add, map_pow, Polynomial.aeval_X] using hα); have h9 : α ^ 9 = 1
    := (by linear_combination (α ^ 3 - 1) * hg); have h3_ne : α ^ 3 ≠ 1 := fun h3 ↦ one_ne_zero (α
    := Fq) (by linear_combination hg - (α ^ 3 + 2) * h3 - h2); have hd1 : α ^ 2 ≠ α := fun h ↦ h3_ne
    (by linear_combination h9 - (α ^ 7 + α ^ 6 + α ^ 5 + α ^ 4 + α ^ 3 + α ^ 2) * h); have hd2 : α ^
    4 ≠ α := fun h ↦ one_ne_zero (α := Fq) (by linear_combination hg - α ^ 2 * h - h2 * α ^ 3); have
    hd3 : α ^ 8 ≠ α := fun h ↦ by
    have ha2 : α ^ 2 = 1 := (by linear_combination h9 - α * h); have ha3 : α ^ 3 = 0 :=
      (by linear_combination hg - (α ^ 4 + α ^ 2 + 1) * ha2 - h2); exact one_ne_zero (α := Fq)
      (by linear_combination -h9 + α ^ 6 * ha3)
  have hd4 : α ^ 16 ≠ α := fun h ↦ by
    have ha7 : α ^ 7 = α := (by linear_combination α ^ 7 * h9 - h + (α ^ 7 - α) * h2); exact h3_ne
      (by linear_combination h9 - α ^ 2 * ha7)
  have hd5 : α ^ 32 ≠ α := fun h ↦ by
    have ha5 : α ^ 5 = α :=
      (by linear_combination (α ^ 5 + α ^ 14 + α ^ 23) * h9 - h + (α ^ 5 - α) * h2); have ha9 : α ^
      9 = α ^ 5 := (by linear_combination α ^ 4 * ha5); have ha1 : α = 1 :=
      (by linear_combination -ha5 + h9 - ha9); exact h3_ne (by rw [ha1, one_pow])
  exact ⟨hg, hd1, hd2, hd3, hd4, hd5⟩
/-- If $\alpha_0 \in Fq$ is a root of `polyX6AddXAdd1`, then $\alpha = \alpha_0^2 + \alpha_0$ is a
root of `polyX6AddX3Add1` ($X^6 + X^3 + 1 = 0$). -/
theorem root_polyX6AddX3Add1_of_root_polyX6AddXAdd1 {α₀ : Fq} (hα₀ : Polynomial.aeval α₀
    polyX6AddXAdd1 = 0) : Polynomial.aeval (α₀ ^ 2 + α₀) polyX6AddX3Add1 = 0 := by
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2;
    have hf₀ : α₀ ^ 6 + α₀ + 1 = 0 := (root_polyX6AddXAdd1_pow_ne hα₀).1; have hg : (α₀ ^ 2 + α₀) ^
    6 + (α₀ ^ 2 + α₀) ^ 3 + 1 = 0 :=
    (by linear_combination (α₀ ^ 6 + α₀ ^ 4 + α₀ ^ 2 + α₀ + 1) * hf₀ + (3 * α₀ ^ 11 + 7 * α₀ ^ 10 +
          10 * α₀ ^ 9 + 7 * α₀ ^ 8 + 2 * α₀ ^ 7 + α₀ ^ 5 + α₀ ^ 4 - α₀ ^ 2 - α₀) * h2); simpa
    [polyX6AddX3Add1, map_add, map_pow, Polynomial.aeval_X] using hg
variable [Fintype Fq]
/-- In any finite field `Fq` over `ZMod 2` of cardinality $64 = 2^6$, there exists a root $\alpha
\in Fq$ of `polyX6AddXAdd1` ($X^6 + X + 1 = 0$). -/
theorem exists_root_polyX6AddXAdd1 (hq : Fintype.card Fq = 2 ^ (2 * 3)) : ∃ α : Fq, Polynomial.aeval
    α polyX6AddXAdd1 = 0 := by
  classical
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2_poly : (2 : Polynomial Fq) = 0 :=
    CharP.cast_eq_zero (Polynomial Fq) 2; let f : Polynomial Fq := Polynomial.X ^ 6 + Polynomial.X +
    1; let q : Polynomial Fq := (Polynomial.X ^ 32 + Polynomial.X ^ 3 + 1) * ((Polynomial.X ^ 16 +
    Polynomial.X ^ 4 + Polynomial.X + 1) * ((Polynomial.X ^ 8 + Polynomial.X ^ 3 + Polynomial.X ^ 2)
    * Polynomial.X ^ 2 + 1) + Polynomial.X ^ 2) + 1; have hmul : Polynomial.X ^ 64 - Polynomial.X =
    q * f := (char_two_pow_mod_x6_add_x_add_1 h2_poly Polynomial.X).2.2.2.2; have hf_deg :
    f.natDegree = 6 :=
    (by have h1 : (Polynomial.X ^ 6 + Polynomial.X : Polynomial Fq).natDegree = 6 :=
          (by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp); dsimp [f]; rw
          [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [h1]); have hf_ne : f ≠ 0 :=
    fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have h64_deg : (Polynomial.X ^ 64 - Polynomial.X : Polynomial Fq).natDegree = 64 :=
    Polynomial.natDegree_X_pow_sub_X (by decide); have h64_ne : (Polynomial.X ^ 64 - Polynomial.X :
    Polynomial Fq) ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at h64_deg; omega
  have hq_ne : q ≠ 0 := fun h0 ↦ h64_ne (by rw [hmul, h0, zero_mul]); have hq_deg : q.natDegree = 58
    :=
    (by have h := Polynomial.natDegree_mul hq_ne hf_ne; rw [← hmul, h64_deg, hf_deg] at h; omega);
    have hroots64 : Multiset.card (Polynomial.X ^ 64 - Polynomial.X : Polynomial Fq).roots = 64 :=
    (by have h := congrArg Multiset.card (FiniteField.roots_X_pow_card_sub_X Fq); change
          Multiset.card (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Polynomial Fq).roots =
          (Finset.univ : Finset Fq).card at h; rw [Finset.card_univ, hq, show 2 ^ (2 * 3) = 64 by
          rfl] at h; exact h); have hroots_mul : Multiset.card (q * f).roots = Multiset.card q.roots
    + Multiset.card f.roots := (by rw [Polynomial.roots_mul (hmul ▸ h64_ne), Multiset.card_add]);
    have hq_roots : Multiset.card q.roots ≤ 58 := (Polynomial.card_roots' q).trans hq_deg.le; have
    hf_pos : 0 < Multiset.card f.roots := (by rw [hmul] at hroots64; omega); obtain ⟨a, ha⟩ :=
    Multiset.card_pos_iff_exists_mem.mp hf_pos; have heval : f.eval a = 0 := ((Polynomial.mem_roots
    hf_ne).mp ha); exact ⟨a, by simpa [polyX6AddXAdd1, f, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map] using heval⟩
/-- In any finite field `Fq` over `ZMod 2` of cardinality $64 = 2^6$, there exists a root $\alpha
\in Fq$ of `polyX6AddX3Add1` ($X^6 + X^3 + 1 = 0$). -/
theorem exists_root_polyX6AddX3Add1 (hq : Fintype.card Fq = 2 ^ (2 * 3)) : ∃ α : Fq,
    Polynomial.aeval α polyX6AddX3Add1 = 0 := by
  obtain ⟨α₀, hα₀⟩ := exists_root_polyX6AddXAdd1 hq; exact ⟨α₀ ^ 2 + α₀,
    root_polyX6AddX3Add1_of_root_polyX6AddXAdd1 hα₀⟩
/-- $f(X) = X^6 + X + 1 \in \mathbb{F}_2[X]$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_polyX6AddXAdd1 : Irreducible polyX6AddXAdd1 := by
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6); have hq : Fintype.card
    (GaloisField 2 6) = 2 ^ (2 * 3) :=
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]); obtain ⟨α, hα⟩ :=
    exists_root_polyX6AddXAdd1 (Fq := GaloisField 2 6) hq; obtain ⟨_, hd1, hd2, hd3, hd4, hd5⟩ :=
    root_polyX6AddXAdd1_pow_ne hα; exact irreducible_of_root_pow_ne
    monic_and_natDegree_polyX6AddXAdd1.1 monic_and_natDegree_polyX6AddXAdd1.2 hα hd1 hd2 hd3 hd4 hd5
/-- $g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_polyX6AddX3Add1 : Irreducible polyX6AddX3Add1 := by
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6); have hq : Fintype.card
    (GaloisField 2 6) = 2 ^ (2 * 3) :=
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]); obtain ⟨α, hα⟩ :=
    exists_root_polyX6AddX3Add1 (Fq := GaloisField 2 6) hq; obtain ⟨_, hd1, hd2, hd3, hd4, hd5⟩ :=
    root_polyX6AddX3Add1_pow_ne hα; exact irreducible_of_root_pow_ne
    monic_and_natDegree_polyX6AddX3Add1.1 monic_and_natDegree_polyX6AddX3Add1.2 hα hd1 hd2 hd3 hd4
    hd5
/-- In a field `Fq` over `ZMod 2` of cardinality $64 = 2^6$, $\mathrm{Tr}_1^6(1) = 0$ and
$\mathrm{Tr}_1^6(x^2) = \mathrm{Tr}_1^6(x)$ for every $x \in Fq$. -/
private lemma trace1m_one_and_sq_two_three (hq : Fintype.card Fq = 2 ^ (2 * 3)) : trace1m Fq 2 (1 :
    Fq) = 0 ∧ ∀ x : Fq, trace1m Fq 2 (x ^ 2) = trace1m Fq 2 x := by
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2;
    have hsum (x : Fq) : algebraMap (ZMod 2) Fq (trace1m Fq 2 x) = x + x ^ 2 + x ^ 4 + x ^ 8 + x ^
    16 + x ^ 32 :=
    (by have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) Fq x; rw [finrank_eq_two_mul hq,
          Nat.card_zmod] at h; simpa [Finset.sum_range_succ, add_assoc] using h); refine
    ⟨(algebraMap (ZMod 2) Fq).injective ?_, fun x ↦ (algebraMap (ZMod 2) Fq).injective ?_⟩
  · rw [hsum 1, map_zero]; linear_combination 3 * h2
  · rw [hsum (x ^ 2), hsum x]; have h64 : x ^ 64 = x :=
      (by have h := FiniteField.pow_card x; rw [hq] at h; exact h); linear_combination h64
/-- For any root $\alpha \in Fq$ of a monic irreducible degree-$6$ polynomial $f \in
\mathbb{F}_2[X]$, not all basis powers $1, \alpha, \dots, \alpha^5$ have trace $0$. -/
private lemma not_forall_fin_six_trace1m_pow_eq_zero (hq : Fintype.card Fq = 2 ^ (2 * 3)) {α : Fq}
    {f : Polynomial (ZMod 2)} (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree =
    6) (hα : Polynomial.aeval α f = 0) : ¬ ∀ i : Fin 6, trace1m Fq 2 (α ^ (i : ℕ)) = 0 := by
  intro hall; let b := basisOfIrreducibleRoot (Fq := Fq) (p := 2) (t := 3) hq hf_monic hf_irr hf_deg
    hα; obtain ⟨x, hx⟩ := trace1m_surjective (Fq := Fq) (p := 2) (t := 3) (by decide) hq 1; have
    htr_x : trace1m Fq 2 x = 0 := by
    rw [← b.sum_repr x, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LinearMap.map_smul, basisOfIrreducibleRoot_apply, hall i, smul_zero]
  rw [hx] at htr_x; exact one_ne_zero htr_x
/-- For a root $\alpha \in Fq$ of $f(X) = X^6 + X + 1 \in \mathbb{F}_2[X]$,
$\mathrm{Tr}_1^6(\alpha^i) = 0$ for $0 \le i \le 4$ and $\mathrm{Tr}_1^6(\alpha^5) = 1$. -/
private lemma trace1m_pow_root_polyX6AddXAdd1 (hq : Fintype.card Fq = 2 ^ (2 * 3)) {α : Fq} (hα :
    Polynomial.aeval α polyX6AddXAdd1 = 0) : trace1m Fq 2 1 = 0 ∧ trace1m Fq 2 α = 0 ∧ trace1m Fq 2
    (α ^ 2) = 0 ∧ trace1m Fq 2 (α ^ 3) = 0 ∧ trace1m Fq 2 (α ^ 4) = 0 ∧ trace1m Fq 2 (α ^ 5) = 1 :=
    by
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2;
    have h2z : ∀ z : ZMod 2, z + z = 0 := (by decide); have hz1 : ∀ z : ZMod 2, z ≠ 1 → z = 0 :=
    (by decide); obtain ⟨htr1, htr_sq⟩ := trace1m_one_and_sq_two_three hq; have hf : α ^ 6 + α + 1 =
    0 := (root_polyX6AddXAdd1_pow_ne hα).1; obtain ⟨h6, h8, _, _, _⟩ :=
    char_two_pow_mod_x6_add_x_add_1 h2 α; rw [hf] at h6; rw [hf, mul_zero] at h8; have h6' : α ^ 6 =
    α + 1 := sub_eq_zero.mp h6; have h8' : α ^ 8 = α ^ 3 + α ^ 2 := sub_eq_zero.mp h8; have ht2 :
    trace1m Fq 2 (α ^ 2) = trace1m Fq 2 α := htr_sq α; have ht4 : trace1m Fq 2 (α ^ 4) = trace1m Fq
    2 α := (by rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, htr_sq, ht2]); have ht6 : trace1m Fq 2 (α ^ 6)
    = trace1m Fq 2 (α ^ 3) := (by rw [show α ^ 6 = (α ^ 3) ^ 2 by ring, htr_sq]); have ht3 : trace1m
    Fq 2 (α ^ 3) = trace1m Fq 2 α := (by rw [← ht6, h6', map_add, htr1, add_zero]); have ht8 :
    trace1m Fq 2 (α ^ 8) = trace1m Fq 2 α :=
    (by rw [show α ^ 8 = (α ^ 4) ^ 2 by ring, htr_sq, ht4]); have ht1 : trace1m Fq 2 α = 0 :=
    (by rw [← ht8, h8', map_add, ht3, ht2, h2z]); rw [ht1] at ht2 ht3 ht4; have ht5 : trace1m Fq 2
    (α ^ 5) = 1 := by
    by_contra hne; have ht5_0 := hz1 _ hne; refine not_forall_fin_six_trace1m_pow_eq_zero hq
      monic_and_natDegree_polyX6AddXAdd1.1 irreducible_polyX6AddXAdd1
      monic_and_natDegree_polyX6AddXAdd1.2 hα fun i ↦ ?_
    fin_cases i <;> simp [htr1, ht1, ht2, ht3, ht4, ht5_0]
  exact ⟨htr1, ht1, ht2, ht3, ht4, ht5⟩
/-- Traces $\mathrm{Tr}_1^6(\alpha^i)$ for a root $\alpha$ of $g(X) = X^6 + X^3 + 1$. -/
private lemma trace1m_pow_root_polyX6AddX3Add1 (hq : Fintype.card Fq = 2 ^ (2 * 3)) {α : Fq} (hα :
    Polynomial.aeval α polyX6AddX3Add1 = 0) : trace1m Fq 2 1 = 0 ∧ trace1m Fq 2 α = 0 ∧ trace1m Fq 2
    (α ^ 2) = 0 ∧ trace1m Fq 2 (α ^ 3) = 1 ∧ trace1m Fq 2 (α ^ 4) = 0 ∧ trace1m Fq 2 (α ^ 5) = 0 ∧
    trace1m Fq 2 (α ^ 6) = 1 := by
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2;
    have h2z : ∀ z : ZMod 2, z + z = 0 := (by decide); have hz1 : ∀ z : ZMod 2, z ≠ 1 → z = 0 :=
    (by decide); obtain ⟨ht0, htr_sq⟩ := trace1m_one_and_sq_two_three hq; have hg : α ^ 6 + α ^ 3 +
    1 = 0 := (root_polyX6AddX3Add1_pow_ne hα).1; have h6 : α ^ 6 = α ^ 3 + 1 :=
    (by linear_combination hg - (α ^ 3 + 1) * h2); have h9 : α ^ 9 = 1 :=
    (by linear_combination (α ^ 3 - 1) * hg); have ht2 : trace1m Fq 2 (α ^ 2) = trace1m Fq 2 α :=
    htr_sq α; have ht4 : trace1m Fq 2 (α ^ 4) = trace1m Fq 2 α :=
    (by rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, htr_sq, ht2]); have ht8 : trace1m Fq 2 (α ^ 8) =
    trace1m Fq 2 α := (by rw [show α ^ 8 = (α ^ 4) ^ 2 by ring, htr_sq, ht4]); have ht5 : trace1m Fq
    2 (α ^ 5) = trace1m Fq 2 α :=
    (by have h10 : (α ^ 5) ^ 2 = α := (by rw [show (α ^ 5) ^ 2 = α * α ^ 9 by ring, h9, mul_one]);
          rw [← htr_sq (α ^ 5), h10]); have ht1 : trace1m Fq 2 α = 0 :=
    (by have h8 : α ^ 8 = α ^ 5 + α ^ 2 := (by linear_combination α ^ 2 * h6); rw [← ht8, h8,
          map_add, ht5, ht2, h2z]); rw [ht1] at ht2 ht4 ht5; have ht3 : trace1m Fq 2 (α ^ 3) = 1 :=
    by
    by_contra hne; have ht3_0 := hz1 _ hne; refine not_forall_fin_six_trace1m_pow_eq_zero hq
      monic_and_natDegree_polyX6AddX3Add1.1 irreducible_polyX6AddX3Add1
      monic_and_natDegree_polyX6AddX3Add1.2 hα fun i ↦ ?_
    fin_cases i <;> simp [ht0, ht1, ht2, ht3_0, ht4, ht5]
  have ht6 : trace1m Fq 2 (α ^ 6) = 1 := (by rw [show α ^ 6 = (α ^ 3) ^ 2 by ring, htr_sq, ht3]);
    exact ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6⟩
variable [DecidableEq Fq]
/-- **Example 3.2 (lines 221--224)**: for a root $\alpha \in Fq$ of $f(X) = X^6 + X + 1 \in
\mathbb{F}_2[X]$, $t = 3$, and $T = H_\alpha$, $C_{D1}$ is a $[2047, 11, 1024]$ constant-weight
minimal linear code with weight enumerator $1 + 2047 X^{1024}$. -/
theorem example3_2_codeCD1 (hq : Fintype.card Fq = 2 ^ (2 * 3)) {α : Fq} (hα : Polynomial.aeval α
    polyX6AddXAdd1 = 0) :
    let T := higherPowerSpan Fq 2 3 α; (definingSet Fq 2 3).card = 2047 ∧ Module.finrank (ZMod 2)
      (codeCD1 Fq 2 3 T) = 11 ∧ (∀ c ∈ codeCD1 Fq 2 3 T, c ≠ 0 → hammingNorm c = 1024) ∧ (codeCD1 Fq
      2 3 T : Set (WordCD Fq 2 3)).hammingMinDist = 1024 ∧ (codeCD1 Fq 2 3 T : Set (WordCD Fq 2
      3)).weightPolynomial = 1 + 2047 * Polynomial.X ^ 1024 ∧ (codeCD1 Fq 2 3 T).IsMinimalCode 1 :=
      by
  dsimp only; let T := higherPowerSpan Fq 2 3 α; obtain ⟨hmon, hdeg⟩ :=
    monic_and_natDegree_polyX6AddXAdd1; have hirr := irreducible_polyX6AddXAdd1; have hT_int :=
    forall_algebraMap_mem_higherPowerSpan_eq_zero (Fq := Fq) (p := 2) (t := 3) (by decide) hq hmon
    hirr hdeg hα; have hT_rk : Module.finrank (ZMod 2) T = 5 := finrank_higherPowerSpan (Fq := Fq)
    (p := 2) (t := 3) (by decide) hq hmon hirr hdeg hα; refine ⟨card_definingSet_two_three hq,
    finrank_codeCD1 (by decide) hq T hT_rk, fun c hc hc0 ↦ hammingNorm_eq_weightW1_of_mem_codeCD1
    (by decide) hq hT_int hc hc0, hammingMinDist_codeCD1 (by decide) hq hT_int, ?_,
    isMinimalCode_one_codeCD1 (by decide) hq hT_int⟩
  rw [weightPolynomial_codeCD1 (by decide) hq hT_int hT_rk]; rfl
/-- For a root $\alpha \in Fq$ of $f(X) = X^6 + X + 1 \in \mathbb{F}_2[X]$, the dual code
$C_{D2}^\perp$ has no codewords of Hamming weight $1$ ($A_1(C_{D2}^\perp) = 0$). -/
theorem weightDistribution_one_euclideanDual_codeCD2_polyX6AddXAdd1 (hq : Fintype.card Fq = 2 ^ (2 *
    3)) {α : Fq} (hα : Polynomial.aeval α polyX6AddXAdd1 = 0) : (codeCD2Dual Fq 2 3 α : Set (WordCD
    Fq 2 3)).weightDistribution 1 = 0 := by
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2;
    obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩ := trace1m_pow_root_polyX6AddXAdd1 hq hα; have hf : α ^ 6
    + α + 1 = 0 := (root_polyX6AddXAdd1_pow_ne hα).1; obtain ⟨hmon, hdeg⟩ :=
    monic_and_natDegree_polyX6AddXAdd1; have hirr := irreducible_polyX6AddXAdd1; let c0 :=
    powerBasisCoordZero (Fq := Fq) (p := 2) (t := 3) (by decide) hq hmon hirr hdeg hα; let z₀ : Fq
    := α ^ 5 + 1; have hz₀_higher : ∀ h ∈ higherPowerSpan Fq 2 3 α, trace1m Fq 2 (h * z₀) = 0 := by
    have hle : higherPowerSpan Fq 2 3 α ≤ LinearMap.ker ((trace1m Fq 2).comp (LinearMap.mulRight
        (ZMod 2) z₀)) := by
      rw [higherPowerSpan_def, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; rw [Finset.mem_coe,
        Finset.mem_Icc, show 2 * 3 - 1 = 5 by rfl] at hi; change trace1m Fq 2 (α ^ i * z₀) = 0; have
        haz : ∀ k : ℕ, α ^ (k + 1) * z₀ = α ^ k := fun k ↦ by
        dsimp [z₀]; linear_combination α ^ k * hf - α ^ k * h2
      have : i = 0 + 1 ∨ i = 1 + 1 ∨ i = 2 + 1 ∨ i = 3 + 1 ∨ i = 4 + 1 := (by omega); rcases this
        with rfl | rfl | rfl | rfl | rfl <;> rw [haz] <;> simp [ht0, ht1, ht2, ht3, ht4]
    exact fun h hh ↦ hle hh
  have hz₀_coord (a : Fq) : trace1m Fq 2 (a * z₀) = c0 a :=
    (by have hh := sub_algebraMap_powerBasisCoordZero_mem_higherPowerSpan (by decide) hq hmon hirr
          hdeg hα a; have h0_tr := hz₀_higher _ hh; rw [sub_mul, map_sub, trace1m_algebraMap_mul,
          sub_eq_zero] at h0_tr; have htr_z0 : trace1m Fq 2 z₀ = 1 :=
          (by simp [z₀, map_add, ht5, ht0]); rw [h0_tr, htr_z0, mul_one]); by_contra hne; have hfin
    : (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)).Finite := Set.toFinite _; obtain ⟨y, hy_dual,
    hy_wt⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp hne; rw [hammingNorm, Finset.card_eq_one]
    at hy_wt; obtain ⟨xy₀, hsupp⟩ := hy_wt; have hxy₀_mem : xy₀ ∈ Finset.univ.filter (fun z :
    definingSet Fq 2 3 ↦ y z ≠ 0) := (by rw [hsupp]; exact Finset.mem_singleton_self xy₀); have
    hy₀_ne : y xy₀ ≠ 0 := (Finset.mem_filter.mp hxy₀_mem).2; have horth : ∀ (ab : Fq × Fq), ab ∈
    paramSubspaceCD2 Fq 2 3 α → trace1m Fq 2 (ab.1 * xy₀.1.1 + ab.2 * xy₀.1.2) = 0 := by
    intro ab hab; have hdot := Submodule.mem_euclideanDual.mp hy_dual (codewordMap Fq 2 3 ab)
      (mem_codeCD2_iff.mpr ⟨ab, hab, rfl⟩); have hy_zero : ∀ z : definingSet Fq 2 3, z ≠ xy₀ → y z =
      0 := fun z hz ↦ by
      by_contra hzne; have : z ∈ ({xy₀} : Finset (definingSet Fq 2 3)) :=
        (by rw [← hsupp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzne⟩); exact hz
        (Finset.mem_singleton.mp this)
    rw [dotProduct, Finset.sum_eq_single xy₀ (fun z _ hz ↦ by rw [hy_zero z hz, mul_zero]) (fun h ↦
      (h (Finset.mem_univ _)).elim), codewordMap_apply] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right hy₀_ne
  obtain ⟨_, _, htr_ne, h1, hD⟩ := forall_mem_paramSubspaceCD2_trace_zero_imp (by decide) hq hmon
    hirr hdeg hα horth; have hz0 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := (by decide); have htr_x0 : trace1m
    Fq 2 xy₀.1.1 = 1 := hz0 _ htr_ne; have hx₀_eq : xy₀.1.1 = z₀ :=
    (by by_contra hne_z0; have hsub_ne : xy₀.1.1 - z₀ ≠ 0 := sub_ne_zero.mpr hne_z0; obtain ⟨u, hu⟩
          := trace1m_surjective (Fq := Fq) (p := 2) (t := 3) (by decide) hq 1; have htr1 : trace1m
          Fq 2 ((u * (xy₀.1.1 - z₀)⁻¹) * (xy₀.1.1 - z₀)) = 1 :=
          (by rw [inv_mul_cancel_right₀ hsub_ne, hu]); rw [mul_sub, map_sub, h1, htr_x0, mul_one,
          hz₀_coord, sub_self] at htr1; exact zero_ne_one htr1); have hz₀_pow7 : z₀ ^ 7 = α ^ 4 + α
    ^ 3 + α ^ 2 + α + 1 := by
    have hmul1 : α * z₀ = 1 := (by dsimp [z₀]; linear_combination hf - h2); have hmul7 : α ^ 7 * z₀
      ^ 7 = 1 := (by rw [← mul_pow, hmul1, one_pow]); have hmul_rhs : α ^ 7 * (α ^ 4 + α ^ 3 + α ^ 2
      + α + 1) = 1 := (by linear_combination (α ^ 5 + α ^ 4 + α ^ 3 + α ^ 2 + α + 1) * hf - (α ^ 6 +
                            α ^ 5 + α ^ 4 + α ^ 3 + α ^ 2 + α + 1) * h2); have ha7_ne : α ^ 7 ≠ 0 :=
      fun h0 ↦ one_ne_zero (α := Fq) (by rw [← hmul7, h0, zero_mul]); exact mul_left_cancel₀ ha7_ne
      (hmul7.trans hmul_rhs.symm)
  rw [htr_x0, hx₀_eq, show 2 ^ 3 - 1 = 7 by rfl, hz₀_pow7] at hD; have htr_rhs : trace1m Fq 2 (α ^ 4
    + α ^ 3 + α ^ 2 + α + 1) = 0 := (by simp only [map_add, ht4, ht3, ht2, ht1, ht0]; decide); rw
    [htr_rhs, neg_zero] at hD; exact one_ne_zero hD
/-- **Example 3.3 (lines 266--269)**: for a root $\alpha \in Fq$ of $f(X) = X^6 + X + 1 \in
\mathbb{F}_2[X]$ and $t = 3$, $C_{D2}$ is a $[2047, 11, 960]$ minimal three-weight linear code with
$A_1(C_{D2}^\perp) = 0$ and weight enumerator $1 + 24 X^{960} + 2015 X^{1024} + 8 X^{1216}$. -/
theorem example3_3_codeCD2_x6_add_x_add_1 (hq : Fintype.card Fq = 2 ^ (2 * 3)) {α : Fq} (hα :
    Polynomial.aeval α polyX6AddXAdd1 = 0) : (definingSet Fq 2 3).card = 2047 ∧ Module.finrank (ZMod
    2) (codeCD2 Fq 2 3 α) = 11 ∧ (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)).weightDistribution 1 =
    0 ∧ (codeCD2 Fq 2 3 α : Set (WordCD Fq 2 3)).hammingMinDist = 960 ∧ (codeCD2 Fq 2 3 α : Set
    (WordCD Fq 2 3)).weightPolynomial = 1 + 24 * Polynomial.X ^ 960 + 2015 * Polynomial.X ^ 1024 + 8
    * Polynomial.X ^ 1216 ∧ (codeCD2 Fq 2 3 α).IsMinimalCode 1 := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_polyX6AddXAdd1; have hirr :=
    irreducible_polyX6AddXAdd1; have hdual :=
    weightDistribution_one_euclideanDual_codeCD2_polyX6AddXAdd1 hq hα; have hw3 : weightW3 Fq 2 3 =
    960 := (by apply Nat.cast_injective (R := ℤ); rw [coe_weightW3 (by decide) hq,
                 deltaCharSumInt_two_three hq]; norm_num); have hw4 : weightW4 Fq 2 3 = 1216 :=
    (by apply Nat.cast_injective (R := ℤ); rw [coe_weightW4 (by decide) hq,
          deltaCharSumInt_two_three hq]; norm_num); have hf3 : freqCD2W3 Fq 2 3 = 24 :=
    (by rw [freqCD2W3_def, deltaCharSumInt_two_three hq]; rfl); have hf4 : freqCD2W4 Fq 2 3 = 8 :=
    (by rw [freqCD2W4_def, deltaCharSumInt_two_three hq]; rfl); refine ⟨card_definingSet_two_three
    hq, finrank_codeCD2 (by decide) hq hmon hirr hdeg hα, hdual, (hammingMinDist_codeCD2 (by decide)
    hq hmon hirr hdeg hα).trans hw3, ?_, isMinimalCode_one_codeCD2 (by decide) hq hmon hirr hdeg hα⟩
  rw [weightPolynomial_codeCD2_of_dual_one_eq_zero (by decide) hq hmon hirr hdeg hα hdual, show
    weightW1 2 3 = 1024 from rfl, hw3, hw4, show freqCD2W1 2 3 = 2015 from rfl, hf3, hf4]; simp only
    [Nat.cast_ofNat, map_ofNat]; ring
/-- For a root $\alpha \in Fq$ of $g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$, the dual code
$C_{D2}^\perp$ has $A_1(C_{D2}^\perp) = 1 \neq 0$ and minimum distance $d(C_{D2}^\perp) = 1 < 2$. -/
theorem weightDistribution_one_euclideanDual_codeCD2_polyX6AddX3Add1 (hq : Fintype.card Fq = 2 ^ (2
    * 3)) {α : Fq} (hα : Polynomial.aeval α polyX6AddX3Add1 = 0) : (codeCD2Dual Fq 2 3 α : Set
    (WordCD Fq 2 3)).weightDistribution 1 = 1 ∧ (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2
    3)).hammingMinDist = 1 := by
  have : CharP Fq 2 := charP_of_algebra_zmod; have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2;
    obtain ⟨ht0, ht1, ht2, _, _, ht5, _⟩ := trace1m_pow_root_polyX6AddX3Add1 hq hα; have hg : α ^ 6
    + α ^ 3 + 1 = 0 := (root_polyX6AddX3Add1_pow_ne hα).1; have h9 : α ^ 9 = 1 :=
    (by linear_combination (α ^ 3 - 1) * hg); have ha6_ne : α ^ 6 ≠ 0 := fun h0 ↦ one_ne_zero (α :=
    Fq) (by rw [← h9, show α ^ 9 = α ^ 3 * α ^ 6 by ring, h0, mul_zero]); have ha6_pow7 : (α ^ 6) ^
    7 = α ^ 6 := (by rw [show (α ^ 6) ^ 7 = (α ^ 9) ^ 4 * α ^ 6 by ring, h9, one_pow, one_mul]);
    have hxy₀_D : (α ^ 6, α ^ 6) ∈ definingSet Fq 2 3 := by
    rw [mem_definingSet_iff]; refine ⟨fun h0 ↦ ha6_ne (Prod.ext_iff.mp h0).1, ?_⟩
    rw [show 2 ^ 3 - 1 = 7 by rfl, ha6_pow7, show α ^ 6 + α ^ 6 = (2 : Fq) * α ^ 6 by ring, h2,
      zero_mul, map_zero]
  let xy₀ : definingSet Fq 2 3 := ⟨(α ^ 6, α ^ 6), hxy₀_D⟩; let y_single : WordCD Fq 2 3 :=
    Pi.single xy₀ (1 : ZMod 2); have hsingle_dual : y_single ∈ codeCD2Dual Fq 2 3 α := by
    rw [Submodule.mem_euclideanDual]; intro c hc; rcases mem_codeCD2_iff.mp hc with ⟨ab, hab, rfl⟩;
      rw [dotProduct, Finset.sum_eq_single xy₀ (fun z _ hz ↦ by simp [y_single, Pi.single_eq_of_ne
      hz]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp only [y_single, Pi.single_eq_same, mul_one,
      codewordMap_apply]; change trace1m Fq 2 (ab.1 * α ^ 6 + ab.2 * α ^ 6) = 0; have htr_higher : ∀
      h ∈ higherPowerSpan Fq 2 3 α, trace1m Fq 2 (h * α ^ 6) = 0 := by
      have hle : higherPowerSpan Fq 2 3 α ≤ LinearMap.ker ((trace1m Fq 2).comp (LinearMap.mulRight
          (ZMod 2) (α ^ 6))) := by
        rw [higherPowerSpan_def, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; rw [Finset.mem_coe,
          Finset.mem_Icc, show 2 * 3 - 1 = 5 by rfl] at hi; change trace1m Fq 2 (α ^ i * α ^ 6) = 0;
          have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := (by omega); rcases this with rfl | rfl |
          rfl | rfl | rfl
        · have h14 : (α ^ 1 * α ^ 6) ^ 2 = α ^ 5 :=
            (by rw [show (α ^ 1 * α ^ 6) ^ 2 = α ^ 9 * α ^ 5 by ring, h9, one_mul]); rw [←
            (trace1m_one_and_sq_two_three hq).2, h14, ht5]
        · have h8 : α ^ 2 * α ^ 6 = α ^ 5 + α ^ 2 :=
            (by linear_combination α ^ 2 * hg - (α ^ 5 + α ^ 2) * h2); rw [h8, map_add, ht5, ht2,
            add_zero]
        · rw [show α ^ 3 * α ^ 6 = α ^ 9 by ring, h9, ht0]
        · rw [show α ^ 4 * α ^ 6 = α * α ^ 9 by ring, h9, mul_one, ht1]
        · rw [show α ^ 5 * α ^ 6 = α ^ 2 * α ^ 9 by ring, h9, mul_one, ht2]
      exact fun h hh ↦ hle hh
    rcases mem_paramSubspaceCD2_iff.mp hab with ⟨ν, h₁, hh₁, h₂, hh₂, h1, h2'⟩; rw [h1, h2',
      add_mul, add_mul, map_add, map_add, map_add, htr_higher h₁ hh₁, htr_higher h₂ hh₂, add_zero, ←
      map_add, ← add_mul, show algebraMap (ZMod 2) Fq ν + algebraMap (ZMod 2) Fq ν = (2 : Fq) *
      algebraMap (ZMod 2) Fq ν by ring, h2, zero_mul, zero_mul, map_zero]
  have hwt_single : hammingNorm y_single = 1 := by
    rw [hammingNorm, Finset.card_eq_one]; refine ⟨xy₀, ?_⟩; ext z
    simp only [y_single, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton];
      by_cases hz : z = xy₀
    · subst hz; simp
    · simp [hz]
  have hfin : (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)).Finite := Set.toFinite _; have hne :
    (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)).weightDistribution 1 ≠ 0 :=
    (Set.weightDistribution_ne_zero_iff hfin).mpr ⟨y_single, hsingle_dual, hwt_single⟩; obtain
    ⟨hmon, hdeg⟩ := monic_and_natDegree_polyX6AddX3Add1; have h1 : (codeCD2Dual Fq 2 3 α : Set
    (WordCD Fq 2 3)).weightDistribution 1 = 1 := by
    rcases weightDistribution_one_euclideanDual_codeCD2_eq_zero_or_sub_one (by decide) hq hmon
      irreducible_polyX6AddX3Add1 hdeg hα with h0 | h1
    · exact (hne h0).elim
    · exact h1
  refine ⟨h1, ?_⟩
  rw [show (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)) = ((codeCD2Dual Fq 2 3 α).toAddSubgroup :
    Set (WordCD Fq 2 3)) from rfl, Set.hammingMinDist_eq_sInf_weightDistribution hfin]; refine
    le_antisymm (Nat.sInf_le ⟨zero_lt_one, hne⟩) (le_csInf ⟨1, zero_lt_one, hne⟩ fun w ⟨hw_pos, _⟩ ↦
    hw_pos)
/-- **Counterexample to unconditional Corollary 3.2**: for the monic irreducible
polynomial $g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$ of degree $m = 6$ ($p = 2, t = 3$) and any
root $\alpha \in Fq$ of $g$,
- $A_1(C_{D2}^\perp) = 1 \neq 0$ and $d(C_{D2}^\perp) = 1 < 2$ (refuting the claim
  $\overline{d}^\perp \ge 2$ on lines 442--443 of `arXiv:2407.10051v1`),
- $A_{960}(C_{D2}) = 28 \neq 24 = \mathrm{freqCD2W3}\ Fq\ 2\ 3$,
- $A_{1024}(C_{D2}) = 2015 = \mathrm{freqCD2W1}\ 2\ 3$,
- $A_{1216}(C_{D2}) = 4 \neq 8 = \mathrm{freqCD2W4}\ Fq\ 2\ 3$,
- $W_{C_{D2}}(1, X) = 1 + 28 X^{960} + 2015 X^{1024} + 4 X^{1216}$. -/
theorem counterexample_corollary3_2_x6_add_x3_add_1 (hq : Fintype.card Fq = 2 ^ (2 * 3)) {α : Fq}
    (hα : Polynomial.aeval α polyX6AddX3Add1 = 0) : polyX6AddX3Add1.Monic ∧ Irreducible
    polyX6AddX3Add1 ∧ polyX6AddX3Add1.natDegree = 6 ∧ (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2
    3)).weightDistribution 1 = 1 ∧ (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)).hammingMinDist = 1 ∧
    (codeCD2 Fq 2 3 α : Set (WordCD Fq 2 3)).weightDistribution 960 = 28 ∧ freqCD2W3 Fq 2 3 = 24 ∧
    (codeCD2 Fq 2 3 α : Set (WordCD Fq 2 3)).weightDistribution 1024 = 2015 ∧ (codeCD2 Fq 2 3 α :
    Set (WordCD Fq 2 3)).weightDistribution 1216 = 4 ∧ freqCD2W4 Fq 2 3 = 8 ∧ (codeCD2 Fq 2 3 α :
    Set (WordCD Fq 2 3)).weightPolynomial = 1 + 28 * Polynomial.X ^ 960 + 2015 * Polynomial.X ^ 1024
    + 4 * Polynomial.X ^ 1216 := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_polyX6AddX3Add1; have hirr :=
    irreducible_polyX6AddX3Add1; obtain ⟨hdual1, hd_dual⟩ :=
    weightDistribution_one_euclideanDual_codeCD2_polyX6AddX3Add1 hq hα; obtain ⟨hA0, hA1, hA3, hA4⟩
    := weightDistribution_codeCD2_general (by decide) hq hmon hirr hdeg hα; have hw1 : weightW1 2 3
    = 1024 := rfl; have hw3 : weightW3 Fq 2 3 = 960 :=
    (by apply Nat.cast_injective (R := ℤ); rw [coe_weightW3 (by decide) hq,
          deltaCharSumInt_two_three hq]; norm_num); have hw4 : weightW4 Fq 2 3 = 1216 :=
    (by apply Nat.cast_injective (R := ℤ); rw [coe_weightW4 (by decide) hq,
          deltaCharSumInt_two_three hq]; norm_num); have hf1 : freqCD2W1 2 3 = 2015 := rfl; have hf3
    : freqCD2W3 Fq 2 3 = 24 := (by rw [freqCD2W3_def, deltaCharSumInt_two_three hq]; rfl); have hf4
    : freqCD2W4 Fq 2 3 = 8 := (by rw [freqCD2W4_def, deltaCharSumInt_two_three hq]; rfl); rw [hw1,
    hf1] at hA1; rw [hw3, hf3, hdual1] at hA3; rw [hw4, hf4, hdual1] at hA4; norm_num at hA4
  have hA4_nat : (codeCD2 Fq 2 3 α : Set (WordCD Fq 2 3)).weightDistribution 1216 = 4 :=
    (by exact_mod_cast hA4); refine ⟨hmon, hirr, hdeg, hdual1, hd_dual, hA3, hf3, hA1, hA4_nat, hf4,
    ?_⟩
  ext w; rw [Set.coeff_weightPolynomial]; simp only [Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]; by_cases hw0 : w = 0
  · subst hw0; simp [hA0]
  · by_cases hw960 : w = 960
    · subst hw960; simp [hA3]
    · by_cases hw1024 : w = 1024
      · subst hw1024; simp [hA1]
      · by_cases hw1216 : w = 1216
        · subst hw1216; simp [hA4_nat]
        · have hzero := weightDistribution_codeCD2_eq_zero_of_not_mem (by decide) hq hmon hirr hdeg
            hα hw0 (hw1.symm ▸ hw1024) (hw3.symm ▸ hw960) (hw4.symm ▸ hw1216); simp [hzero, hw0,
            hw960, hw1024, hw1216]
end ExamplesAndCounterexample

/-- Non-vacuity witness for the Corollary 3.2 counterexample on the canonical finite field
`GaloisField 2 6` ($p = 2$, $t = 3 > 2$, $q = 2^6 = 64$): there exists a root
$\alpha \in \mathbb{F}_{64}$ of the monic irreducible degree-$6$ polynomial
$g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$ for which $A_1(C_{D2}^\perp) = 1$,
$d(C_{D2}^\perp) = 1 < 2$, and
$W_{C_{D2}}(1, X) = 1 + 28 X^{960} + 2015 X^{1024} + 4 X^{1216}$. -/
theorem exists_counterexample_corollary3_2 :
    ∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq) (_ : Algebra (ZMod 2) Fq)
      (α : Fq),
      Fintype.card Fq = 2 ^ (2 * 3) ∧
      polyX6AddX3Add1.Monic ∧ Irreducible polyX6AddX3Add1 ∧ polyX6AddX3Add1.natDegree = 6 ∧
      Polynomial.aeval α polyX6AddX3Add1 = 0 ∧
      (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)).weightDistribution 1 = 1 ∧
      (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)).hammingMinDist = 1 ∧
      (codeCD2 Fq 2 3 α : Set (WordCD Fq 2 3)).weightPolynomial =
        1 + 28 * Polynomial.X ^ 960 + 2015 * Polynomial.X ^ 1024 + 4 * Polynomial.X ^ 1216 := by
  classical
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  have hq : Fintype.card (GaloisField 2 6) = 2 ^ (2 * 3) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  obtain ⟨α, hα⟩ := exists_root_polyX6AddX3Add1 (Fq := GaloisField 2 6) hq
  obtain ⟨hmon, hirr, hdeg, hdual1, hd_dual, _, _, _, _, _, hpoly⟩ :=
    counterexample_corollary3_2_x6_add_x3_add_1 (Fq := GaloisField 2 6) hq hα
  exact ⟨GaloisField 2 6, inferInstance, inferInstance, inferInstance, inferInstance, α,
    hq, hmon, hirr, hdeg, hα, hdual1, hd_dual, hpoly⟩

/-- Explicit refutation of the unguarded universal Table 2 claim in Corollary 3.2
(`arXiv:2407.10051v1`, lines 228--264): it is false that the Table 2 weight distribution holds for
every monic irreducible polynomial $f \in \mathbb{F}_p[X]$ of degree $2t$ and root $\alpha \in
\mathbb{F}_q$ without the condition $A_1(C_{D2}^\perp) = 0$. -/
theorem not_forall_weightDistribution_codeCD2_eq_table2 :
    ¬ ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] {p t : ℕ} [Fact p.Prime]
      [Algebra (ZMod p) Fq] (f : Polynomial (ZMod p)) (α : Fq),
      2 < t → Fintype.card Fq = p ^ (2 * t) → f.Monic → Irreducible f → f.natDegree = 2 * t →
      Polynomial.aeval α f = 0 →
      ∀ w : ℕ, (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution w =
        (if w = 0 then 1 else 0) + (if w = weightW1 p t then freqCD2W1 p t else 0) +
        (if w = weightW3 Fq p t then freqCD2W3 Fq p t else 0) +
        (if w = weightW4 Fq p t then freqCD2W4 Fq p t else 0) := by
  intro hforall
  obtain ⟨Fq, _, _, _, _, α, hq, hmon, hirr, hdeg, hα, hdual1, _, _⟩ :=
    exists_counterexample_corollary3_2
  have htab := hforall Fq polyX6AddX3Add1 α (by decide) hq hmon hirr hdeg hα
  have hdual0 :=
    (weightDistribution_codeCD2_eq_table2_iff (Fq := Fq) (p := 2) (t := 3)
      (by decide) hq hmon hirr hdeg hα).mp htab
  omega

/-- Joint intended-domain non-vacuity witness on `GaloisField 2 6` ($p = 2, t = 3 > 2, m = 6$):
simultaneously witnesses Theorem 3.1 (four-weight case, Example 3.1), Corollary 3.1 (Example 3.2),
repaired Corollary 3.2 ($A_1(C_{D2}^\perp) = 0$, Example 3.3), and Section 5 minimality for both
$C_{D1}$ and $C_{D2}$. -/
theorem exists_example3_1_3_2_3_3 :
    ∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq) (_ : Algebra (ZMod 2) Fq)
      (α : Fq),
      Fintype.card Fq = 2 ^ (2 * 3) ∧
      Polynomial.aeval α polyX6AddXAdd1 = 0 ∧
      (definingSet Fq 2 3).card = 2047 ∧
      (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod 2)).weightPolynomial =
        1 + Polynomial.X ^ 448 + 49 * Polynomial.X ^ 960 + 4031 * Polynomial.X ^ 1024 +
          14 * Polynomial.X ^ 1216 ∧
      (codeCD1 Fq 2 3 (higherPowerSpan Fq 2 3 α) : Set (WordCD Fq 2 3)).weightPolynomial =
        1 + 2047 * Polynomial.X ^ 1024 ∧
      (codeCD1 Fq 2 3 (higherPowerSpan Fq 2 3 α)).IsMinimalCode 1 ∧
      (codeCD2 Fq 2 3 α : Set (WordCD Fq 2 3)).weightPolynomial =
        1 + 24 * Polynomial.X ^ 960 + 2015 * Polynomial.X ^ 1024 + 8 * Polynomial.X ^ 1216 ∧
      (codeCD2 Fq 2 3 α).IsMinimalCode 1 := by
  classical
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  have hq : Fintype.card (GaloisField 2 6) = 2 ^ (2 * 3) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  obtain ⟨α, hα⟩ := exists_root_polyX6AddXAdd1 (Fq := GaloisField 2 6) hq
  have h32 := example3_2_codeCD1 (Fq := GaloisField 2 6) hq hα
  have h33 := example3_3_codeCD2_x6_add_x_add_1 (Fq := GaloisField 2 6) hq hα
  exact ⟨GaloisField 2 6, inferInstance, inferInstance, inferInstance, inferInstance, α,
    hq, hα, card_definingSet_two_three hq, weightPolynomial_codeCD_two_three hq,
    h32.2.2.2.2.1, h32.2.2.2.2.2, h33.2.2.2.2.1, h33.2.2.2.2.2⟩

/-- Comprehensive non-degenerate intended-domain witness on `GaloisField 2 6` ($p = 2, t = 3 > 2$)
verifying all joint standing and local hypotheses and main theorem conclusions across Lemma 4.3,
Theorem 3.1 (4-weight regime), Corollary 3.1 ($C_{D1}$), repaired Corollary 3.2 ($C_{D2}$ with
$A_1(C_{D2}^\perp) = 0$), and Section 5 minimality. -/
theorem exists_joint_main_theorems_witness :
    ∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq) (_ : Algebra (ZMod 2) Fq)
      (α : Fq),
      2 < 3 ∧
      Fintype.card Fq = 2 ^ (2 * 3) ∧
      deltaCharSumInt Fq 2 3 ≠ (2 : ℤ) - 1 ∧
      (∀ z : ZMod 2, algebraMap (ZMod 2) Fq z ∈ higherPowerSpan Fq 2 3 α → z = 0) ∧
      Module.finrank (ZMod 2) (higherPowerSpan Fq 2 3 α) = 5 ∧
      polyX6AddXAdd1.Monic ∧ Irreducible polyX6AddXAdd1 ∧ polyX6AddXAdd1.natDegree = 6 ∧
      Polynomial.aeval α polyX6AddXAdd1 = 0 ∧
      (codeCD2Dual Fq 2 3 α : Set (WordCD Fq 2 3)).weightDistribution 1 = 0 ∧
      2 ≤ (Submodule.euclideanDual (codeCD Fq 2 3) :
        Set (definingSet Fq 2 3 → ZMod 2)).hammingMinDist ∧
      (Submodule.euclideanDual (codeCD Fq 2 3) :
        Set (definingSet Fq 2 3 → ZMod 2)).hammingMinDist ≤ 4 ∧
      ((Finset.range ((definingSet Fq 2 3).card + 1)).filter fun w ↦
        0 < w ∧ (codeCD Fq 2 3 : Set (definingSet Fq 2 3 → ZMod 2)).weightDistribution w ≠
          0).card = 4 ∧
      (codeCD1 Fq 2 3 (higherPowerSpan Fq 2 3 α)).IsMinimalCode 1 ∧
      ((Finset.range ((definingSet Fq 2 3).card + 1)).filter fun w ↦
        0 < w ∧ (codeCD2 Fq 2 3 α : Set (WordCD Fq 2 3)).weightDistribution w ≠ 0).card = 3 ∧
      (codeCD2 Fq 2 3 α).IsMinimalCode 1 := by
  classical
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  have hq : Fintype.card (GaloisField 2 6) = 2 ^ (2 * 3) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  obtain ⟨α, hα⟩ := exists_root_polyX6AddXAdd1 (Fq := GaloisField 2 6) hq
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_polyX6AddXAdd1
  have hirr := irreducible_polyX6AddXAdd1
  have hS : deltaCharSumInt (GaloisField 2 6) 2 3 = 5 :=
    deltaCharSumInt_two_three (Fq := GaloisField 2 6) hq
  have hS_ne : deltaCharSumInt (GaloisField 2 6) 2 3 ≠ (2 : ℤ) - 1 := by omega
  have hT_int := forall_algebraMap_mem_higherPowerSpan_eq_zero
    (Fq := GaloisField 2 6) (p := 2) (t := 3) (by decide) hq hmon hirr hdeg hα
  have hT_rk := finrank_higherPowerSpan
    (Fq := GaloisField 2 6) (p := 2) (t := 3) (by decide) hq hmon hirr hdeg hα
  have hdual2 := weightDistribution_one_euclideanDual_codeCD2_polyX6AddXAdd1
    (Fq := GaloisField 2 6) hq hα
  have hdualCD := hammingMinDist_euclideanDual_codeCD_bounds
    (Fq := GaloisField 2 6) (p := 2) (t := 3) (by decide) hq
  have h4 := card_nonzeroWeights_codeCD_eq_four
    (Fq := GaloisField 2 6) (p := 2) (t := 3) (by decide) hq hS_ne
  have hmin1 := isMinimalCode_one_codeCD1
    (Fq := GaloisField 2 6) (p := 2) (t := 3) (by decide) hq hT_int
  have h3 := card_nonzeroWeights_codeCD2_eq_three
    (Fq := GaloisField 2 6) (p := 2) (t := 3) (by decide) hq hmon hirr hdeg hα
  have hmin2 := isMinimalCode_one_codeCD2
    (Fq := GaloisField 2 6) (p := 2) (t := 3) (by decide) hq hmon hirr hdeg hα
  exact ⟨GaloisField 2 6, inferInstance, inferInstance, inferInstance, inferInstance, α,
    by decide, hq, hS_ne, hT_int, hT_rk, hmon, hirr, hdeg, hα, hdual2,
    hdualCD.1, hdualCD.2, h4, hmin1, h3, hmin2⟩

end Papers.arxiv_2407_10051
