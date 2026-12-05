module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namrata Arvind, Saikat Panja, "Character
   covering number of $\mathrm{PSL}_2 (q)$", arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2402_10467.CharacterTableEven
import Mathlib.Tactic
import Papers.arxiv_2402_10467.RootsOfUnitySums

/-!
# Character Covering Number of $\mathrm{PSL}_2(q)$ When $q$ Is Even

Character-power multiplicities, covering exponents, and the character covering number of
$\mathrm{PSL}_2(F)$ in characteristic $2$, proved under standard Lean axioms.

## Main declarations

* `characterPairing_pslEvenPsiQ_sq`, `coveringExponent_pslEvenPsiQ`,
  `characterPairing_pslEvenPsiPlus_sq_psiPlus`, `coveringExponent_pslEvenPsiPlus`,
  `characterPairing_pslEvenPsiMinus_cube_psiMinus`, `characterCoveringNumber_psl_of_char_two`.
* Counterexamples on `PSL(2, GaloisField 2 3)`:
  `characterPairing_pslEvenPsiPlus_sq_literal_counterexample`,
  `characterPairing_pslEvenPsiMinus_cube_literal_counterexample`.

## Source correspondence

* `arXiv:2402.10467`, `even.tex` (`\label{sec:q-even}`, Section 3.1, lines 27–123).
-/

public section
open scoped MatrixGroups
open CategoryTheory

namespace Papers.arxiv_2402_10467

section Helpers
private lemma card_psl_complex_ne_zero (F : Type) [Field F] [Fintype F] :
    (Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ) ≠ 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h2 := Nat.mul_le_mul_left (Fintype.card F) (Nat.mul_le_mul hq hq)
  have hq3 : Fintype.card F < Fintype.card F ^ 3 := by
    rw [show Fintype.card F ^ 3 = Fintype.card F * (Fintype.card F * Fintype.card F) by ring]; omega
  have hc := Nat.cast_ne_zero (R := ℂ).mpr (Nat.sub_ne_zero_of_lt hq3)
  rwa [Nat.cast_sub hq3.le, Nat.cast_pow] at hc
private lemma two_mul_card_Icc_split {q : ℕ} (hq_even : Even q) (hq : 2 ≤ q) :
    2 * ((Finset.Icc 1 (q / 2 - 1)).card : ℂ) = (q : ℂ) - 2 := by
  obtain ⟨m, rfl⟩ := hq_even; have hc := congrArg (Nat.cast (R := ℂ))
    (by rw [Nat.card_Icc]; omega : 2 * (Finset.Icc 1 ((m + m) / 2 - 1)).card = m + m - 2)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hq] at hc; simpa using hc
private lemma two_mul_card_Icc_elliptic {q : ℕ} (hq_even : Even q) :
    2 * ((Finset.Icc 1 (q / 2)).card : ℂ) = (q : ℂ) := by
  obtain ⟨m, rfl⟩ := hq_even
  exact_mod_cast (by rw [Nat.card_Icc]; omega : 2 * (Finset.Icc 1 ((m + m) / 2)).card = m + m)
private lemma pow_add_inv_sq {ζ : ℂ} (hζ : ζ ≠ 0) (k a : ℕ) :
    ((ζ ^ k) ^ a + ((ζ ^ k) ^ a)⁻¹) ^ 2 = ((ζ ^ (2 * k)) ^ a + ((ζ ^ (2 * k)) ^ a)⁻¹) + 2 := by
  rw [show (ζ ^ (2 * k)) ^ a = ((ζ ^ k) ^ a) ^ 2 by simp only [← pow_mul]; congr 1; ring, ← inv_pow]
  linear_combination 2 * mul_inv_cancel₀ (pow_ne_zero a (pow_ne_zero k hζ))
private lemma pow_add_inv_cube_neg {ζ : ℂ} (hζ : ζ ≠ 0) (j b : ℕ) :
    (-((ζ ^ j) ^ b + ((ζ ^ j) ^ b)⁻¹)) ^ 3 =
      -((ζ ^ (3 * j)) ^ b + ((ζ ^ (3 * j)) ^ b)⁻¹) - 3 * ((ζ ^ j) ^ b + ((ζ ^ j) ^ b)⁻¹) := by
  rw [show (ζ ^ (3 * j)) ^ b = ((ζ ^ j) ^ b) ^ 3 by simp only [← pow_mul]; congr 1; ring, ← inv_pow]
  linear_combination -3 * ((ζ ^ j) ^ b + ((ζ ^ j) ^ b)⁻¹) *
    mul_inv_cancel₀ (pow_ne_zero b (pow_ne_zero j hζ))
private lemma add_inv_mul_sub {w : ℂ} (hw : w ≠ 0) {m n : ℕ} (hle : n ≤ m) :
    (w ^ m + (w ^ m)⁻¹) * (w ^ n + (w ^ n)⁻¹) =
      (w ^ (m + n) + (w ^ (m + n))⁻¹) + (w ^ (m - n) + (w ^ (m - n))⁻¹) := by
  set d := m - n; have hn := mul_inv_cancel₀ (pow_ne_zero n hw)
  rw [show m + n = d + 2 * n by omega, (Nat.sub_add_cancel hle).symm, pow_add, pow_add, pow_mul,
    mul_inv_rev, mul_inv_rev, ← inv_pow]; linear_combination (w ^ d + (w ^ d)⁻¹) * hn
private lemma pow_add_inv_mul {ζ : ℂ} (hζ : ζ ≠ 0) (m n a : ℕ) :
    ((ζ ^ m) ^ a + ((ζ ^ m) ^ a)⁻¹) * ((ζ ^ n) ^ a + ((ζ ^ n) ^ a)⁻¹) =
      ((ζ ^ (m + n)) ^ a + ((ζ ^ (m + n)) ^ a)⁻¹) + ((ζ ^ (if n ≤ m then m - n else n - m)) ^ a +
        ((ζ ^ (if n ≤ m then m - n else n - m)) ^ a)⁻¹) := by
  have hrw (x : ℕ) : (ζ ^ x) ^ a = (ζ ^ a) ^ x := by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [hrw]; split_ifs with hle
  · exact add_inv_mul_sub (pow_ne_zero a hζ) hle
  · rw [mul_comm, add_comm m n]; exact add_inv_mul_sub (pow_ne_zero a hζ) (by omega)
private lemma neg_add_inv_pow_four_of_cube_eq_one {z : ℂ} (hz3 : z ^ 3 = 1) :
    (-(z + z⁻¹)) ^ 4 = 6 + 5 * (z + z⁻¹) := by
  rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hz3 : z * z ^ 2 = 1)]
  linear_combination (z ^ 5 + 4 * z ^ 4 + 6 * z ^ 3 + 5 * z ^ 2 + 5 * z + 6) * hz3
private lemma sum_even_fst_eq {q : ℕ} (hq_even : Even q) (hq : 2 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 (q / 2 - 1), ((ε ^ m) ^ a + ((ε ^ m) ^ a)⁻¹) =
      if q - 1 ∣ m then (q : ℂ) - 2 else -1 := by
  simpa [one_mul, Nat.gcd_eq_right_iff_dvd, ite_not, Nat.cast_sub hq] using
    sum_roots_even_fst hq_even hq hε 1 m
private lemma sum_even_snd_eq {q : ℕ} (hq_even : Even q) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (q + 1)) (m : ℕ) :
    ∑ b ∈ Finset.Icc 1 (q / 2), ((η₀ ^ m) ^ b + ((η₀ ^ m) ^ b)⁻¹) =
      if q + 1 ∣ m then (q : ℂ) else -1 := by
  simpa [one_mul, Nat.gcd_eq_right_iff_dvd, ite_not] using sum_roots_even_snd hq_even hη₀ 1 m
private lemma sum_even_fst_mul {q : ℕ} (hq_even : Even q) (hq : 2 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (m n : ℕ) :
    ∑ a ∈ Finset.Icc 1 (q / 2 - 1), (((ε ^ m) ^ a + ((ε ^ m) ^ a)⁻¹) *
      ((ε ^ n) ^ a + ((ε ^ n) ^ a)⁻¹)) = (if q - 1 ∣ m + n then (q : ℂ) - 2 else -1) +
        (if q - 1 ∣ (if n ≤ m then m - n else n - m) then (q : ℂ) - 2 else -1) := by
  simp_rw [pow_add_inv_mul (hε.ne_zero (by omega)) m n]
  rw [Finset.sum_add_distrib (f := fun a ↦ (ε ^ (m + n)) ^ a + ((ε ^ (m + n)) ^ a)⁻¹),
    sum_even_fst_eq hq_even hq hε (m + n), sum_even_fst_eq hq_even hq hε _]
private lemma sum_even_snd_mul {q : ℕ} (hq_even : Even q) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (q + 1)) (m n : ℕ) :
    ∑ b ∈ Finset.Icc 1 (q / 2), (((η₀ ^ m) ^ b + ((η₀ ^ m) ^ b)⁻¹) *
      ((η₀ ^ n) ^ b + ((η₀ ^ n) ^ b)⁻¹)) = (if q + 1 ∣ m + n then (q : ℂ) else -1) +
        (if q + 1 ∣ (if n ≤ m then m - n else n - m) then (q : ℂ) else -1) := by
  simp_rw [pow_add_inv_mul (hη₀.ne_zero (Nat.succ_ne_zero _)) m n]
  rw [Finset.sum_add_distrib (f := fun b ↦ (η₀ ^ (m + n)) ^ b + ((η₀ ^ (m + n)) ^ b)⁻¹),
    sum_even_snd_eq hq_even hη₀ (m + n), sum_even_snd_eq hq_even hη₀ _]
private lemma dvd_iff_eq_of_pos_of_lt_two_mul {m N : ℕ} (hm : 0 < m) (hlt : m < 2 * N) :
    N ∣ m ↔ m = N :=
  ⟨fun ⟨c, hc⟩ ↦ by rw [hc, (by nlinarith : c = 1), mul_one], fun h ↦ h ▸ dvd_rfl⟩
private lemma dvd_sub_symm_iff_eq (a b N : ℕ) (ha : a < N) (hb : b < N) :
    N ∣ (if b ≤ a then a - b else b - a) ↔ a = b := by
  refine ⟨fun hd ↦ ?_, fun h ↦ by subst h; simp⟩
  by_cases h0 : (if b ≤ a then a - b else b - a) = 0
  · split_ifs at h0 <;> omega
  · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by split_ifs <;> omega) hd).elim
private lemma not_isPowerCovering_one_psl_of_char_two {F : Type} [Field F] [Finite F]
    [Fintype PSL(2, F)] (hchar : ringChar F = 2) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) : ¬ IsPowerCovering χ 1 := by
  let _ := Fintype.ofFinite F; have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ).mpr (Nat.card_pos (α := PSL(2, F))).ne')
  intro hcov; rw [isPowerCovering_def, pow_one] at hcov
  have h1 := TauCeti.card_irreducibleConstituents_of_mem hχ
  rw [hcov, Nat.card_congr (pslEvenIrreducibleCharactersEquiv F (QuadraticExt F) hchar
      (Complex.isPrimitiveRoot_exp _ (by omega)) (Complex.isPrimitiveRoot_exp _ (by omega))).symm,
    Nat.card_eq_fintype_card,
    fintypeCard_psl2EvenCharParam (ringChar_eq_two_iff_even_card.mp hchar) hq] at h1; omega
private lemma isPowerCovering_psl_of_ne_zero {F : Type} [Field F] [Fintype F] [Fintype PSL(2, F)]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2)
    {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {χ : PSL(2, F) → ℂ} {n : ℕ}
    (h1 : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (1 : PSL(2, F) → ℂ) g⁻¹ ≠ 0)
    (hq : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslEvenPsiQ F).character g⁻¹ ≠ 0)
    (hp : ∀ k, 1 ≤ k → k ≤ Fintype.card F / 2 - 1 →
      (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslEvenPsiPlus F E hε k).character g⁻¹ ≠ 0)
    (hm : ∀ j (hj1 : 1 ≤ j) (hj2 : j ≤ Fintype.card F / 2), (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, χ g ^ n * (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g⁻¹ ≠ 0) :
    IsPowerCovering χ n := by
  rw [isPowerCovering_iff]; intro ψ hψ
  rcases (mem_irreducibleCharacters_psl_of_char_two_iff F E hchar hε hη₀).mp hψ with
      rfl | rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  exacts [h1, hq, hp k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2,
    hm j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]
end Helpers

section Steinberg
variable (F : Type) [Field F] [Fintype F] [Fintype PSL(2, F)]

/-- Normalized pairing of `(pslEvenPsiQ F).character ^ 2` with any `ψ ∈ Irr(PSL(2, F))`: `1`. -/
theorem characterPairing_pslEvenPsiQ_sq (hchar : ringChar F = 2) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslEvenPsiQ F).character g ^ 2 * ψ g⁻¹ = 1 := by
  let E := QuadraticExt F; have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have heven := ringChar_eq_two_iff_even_card.mp hchar
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  have hS (a : ℕ) (ha : a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1)) :
      (pslEvenPsiQ F).character (pslRepS F E a) ^ 2 * ψ (pslRepS F E a) = ψ (pslRepS F E a) := by
    rw [character_pslEvenPsiQ_pslRepS F E (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2]; ring
  have hT (b : ℕ) (hb : b ∈ Finset.Icc 1 (Fintype.card F / 2)) :
      (pslEvenPsiQ F).character (pslRepT F E b) ^ 2 * ψ (pslRepT F E b) = ψ (pslRepT F E b) := by
    rw [character_pslEvenPsiQ_pslRepT F E hchar (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2]
    ring
  rw [characterPairing_pow_psl_of_char_two_eq F E hchar (pslEvenPsiQ F) 2 hψ,
    character_pslEvenPsiQ_pslRepI, character_pslEvenPsiQ_pslRepN, zero_pow (by omega), mul_zero,
    zero_mul, add_zero, Finset.sum_congr rfl hS, Finset.sum_congr rfl hT]
  suffices hnum : (Fintype.card F : ℂ) ^ 2 * ψ pslRepI +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
        (∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1), ψ (pslRepS F E a)) +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
        (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2), ψ (pslRepT F E b)) =
      (Fintype.card F : ℂ) ^ 3 - Fintype.card F by
    rw [hnum, inv_mul_cancel₀ (card_psl_complex_ne_zero F)]
  have hs := two_mul_card_Icc_split heven hq; have he := two_mul_card_Icc_elliptic heven
  rcases (mem_irreducibleCharacters_psl_of_char_two_iff F E hchar hε hη₀).mp hψ with
    rfl | rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    linear_combination (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2 * hs +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 * he
  · rw [character_pslEvenPsiQ_pslRepI, Finset.sum_congr rfl fun a ha ↦
        character_pslEvenPsiQ_pslRepS F E (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2,
      Finset.sum_congr rfl fun b hb ↦ character_pslEvenPsiQ_pslRepT F E hchar
        (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    linear_combination (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2 * hs -
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 * he
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    rw [character_pslEvenPsiPlus_pslRepI, Finset.sum_congr rfl fun a ha ↦
        character_pslEvenPsiPlus_pslRepS F E hchar hε k (Finset.mem_Icc.mp ha).1
          (Finset.mem_Icc.mp ha).2, sum_even_fst_eq heven hq hε k,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by obtain ⟨m, hm⟩ := heven; omega)),
      Finset.sum_eq_zero fun b hb ↦ character_pslEvenPsiPlus_pslRepT F E hchar hε k
        (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2]; ring
  · obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    rw [character_pslEvenPsiMinus_pslRepI, Finset.sum_eq_zero fun a ha ↦
        character_pslEvenPsiMinus_pslRepS F E hchar hη₀ j hj1 hj2 (Finset.mem_Icc.mp ha).1
          (Finset.mem_Icc.mp ha).2,
      Finset.sum_congr rfl fun b hb ↦ character_pslEvenPsiMinus_pslRepT F E hchar hη₀ j hj1 hj2
        (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2,
      Finset.sum_neg_distrib, sum_even_snd_eq heven hη₀ j,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]; ring

/-- In characteristic `2`, `(pslEvenPsiQ F).character ^ 2` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslEvenPsiQ_two (hchar : ringChar F = 2) :
    IsPowerCovering (pslEvenPsiQ F).character 2 :=
  isPowerCovering_iff.mpr fun _ hψ ↦ by rw [characterPairing_pslEvenPsiQ_sq F hchar hψ]; norm_num

/-- In characteristic `2`, `(pslEvenPsiQ F).character` has covering exponent `2`. -/
theorem coveringExponent_pslEvenPsiQ (hchar : ringChar F = 2) :
    coveringExponent (pslEvenPsiQ F).character = 2 :=
  have hm := character_pslEvenPsiQ_mem_irreducibleCharacters F hchar
  coveringExponent_eq_of_isPowerCovering_of_not_pred hm le_rfl
    (isPowerCovering_pslEvenPsiQ_two F hchar) (not_isPowerCovering_one_psl_of_char_two hchar hm)
end Steinberg

section PrincipalSeries
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
private lemma sum_psiPlus_sq_pslRepS (hchar : ringChar F = 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Fintype.card F / 2 - 1) : (∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
      (pslEvenPsiPlus F E hε k).character (pslRepS F E a) ^ 2) = (Fintype.card F : ℂ) - 3 := by
  have heven := ringChar_eq_two_iff_even_card.mp hchar
  have hpt (a : ℕ) (ha : a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1)) :
      (pslEvenPsiPlus F E hε k).character (pslRepS F E a) ^ 2 =
        ((ε ^ (2 * k)) ^ a + ((ε ^ (2 * k)) ^ a)⁻¹) + 2 := by
    rw [character_pslEvenPsiPlus_pslRepS F E hchar hε k (Finset.mem_Icc.mp ha).1
      (Finset.mem_Icc.mp ha).2, pow_add_inv_sq (hε.ne_zero (by omega)) k a]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
    sum_roots_even_fst_eq_neg_one heven hε (by omega) le_rfl hk1 hk2, Finset.sum_const,
    nsmul_eq_mul, mul_comm _ (2 : ℂ), two_mul_card_Icc_split heven Fintype.one_lt_card]; ring
variable [Fintype PSL(2, F)]
private lemma pairing_psiPlus_sq_eq (hchar : ringChar F = 2) (k : ℕ) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : ((Fintype.card F : ℂ) + 1) ^ 2 * ψ pslRepI +
      ((Fintype.card F : ℂ) ^ 2 - 1) * ψ pslRepN + (Fintype.card F : ℂ) *
        ((Fintype.card F : ℂ) + 1) * (∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
          (pslEvenPsiPlus F E hε k).character (pslRepS F E a) ^ 2 * ψ (pslRepS F E a)) =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslEvenPsiPlus F E hε k).character g ^ 2 * ψ g⁻¹ = c := by
  have hT : (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
      (pslEvenPsiPlus F E hε k).character (pslRepT F E b) ^ 2 * ψ (pslRepT F E b)) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by rw [character_pslEvenPsiPlus_pslRepT F E hchar hε k
      (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2, zero_pow (by omega), zero_mul]
  rw [characterPairing_pow_psl_of_char_two_eq F E hchar (pslEvenPsiPlus F E hε k) 2 hψ,
    character_pslEvenPsiPlus_pslRepI, character_pslEvenPsiPlus_pslRepN, one_pow, mul_one, hT,
    mul_zero, add_zero, hnum, inv_mul_cancel_left₀ (card_psl_complex_ne_zero F)]

/-- Normalized pairing of `(pslEvenPsiPlus F E hε k).character ^ 2` with `1`: `1`. -/
theorem characterPairing_pslEvenPsiPlus_sq_one (hchar : ringChar F = 2) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card F / 2 - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslEvenPsiPlus F E hε k).character g ^ 2 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_psiPlus_sq_eq F E hε hchar k
    (character_pslEvenPsiOne F ▸ character_pslEvenPsiOne_mem_irreducibleCharacters F)
    (by simp only [Pi.one_apply, mul_one]; rw [sum_psiPlus_sq_pslRepS F E hε hchar hk1 hk2]; ring)

/-- Normalized pairing of `(pslEvenPsiPlus F E hε k).character ^ 2` with `ψ_q`: `2`. -/
theorem characterPairing_pslEvenPsiPlus_sq_psiQ (hchar : ringChar F = 2) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card F / 2 - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslEvenPsiPlus F E hε k).character g ^ 2 * (pslEvenPsiQ F).character g⁻¹ = 2 := by
  apply pairing_psiPlus_sq_eq F E hε hchar k
    (character_pslEvenPsiQ_mem_irreducibleCharacters F hchar)
  have hpt (a : ℕ) (ha : a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1)) :
      (pslEvenPsiPlus F E hε k).character (pslRepS F E a) ^ 2 *
        (pslEvenPsiQ F).character (pslRepS F E a) =
      (pslEvenPsiPlus F E hε k).character (pslRepS F E a) ^ 2 := by
    rw [character_pslEvenPsiQ_pslRepS F E (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2]; ring
  rw [character_pslEvenPsiQ_pslRepI, character_pslEvenPsiQ_pslRepN, Finset.sum_congr rfl hpt,
    sum_psiPlus_sq_pslRepS F E hε hchar hk1 hk2]; ring

/-- Normalized pairing of `(pslEvenPsiPlus F E hε k).character ^ 2` with `ψ_{q-1}^{(j)}`: `1`. -/
theorem characterPairing_pslEvenPsiPlus_sq_psiMinus (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (k j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslEvenPsiPlus F E hε k).character g ^ 2 *
        (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g⁻¹ = 1 :=
  pairing_psiPlus_sq_eq F E hε hchar k
    (character_pslEvenPsiMinus_mem_irreducibleCharacters F E hchar hη₀ j hj1 hj2)
    (by rw [character_pslEvenPsiMinus_pslRepI, character_pslEvenPsiMinus_pslRepN,
          Finset.sum_eq_zero fun a ha ↦ by rw [character_pslEvenPsiMinus_pslRepS F E hchar hη₀ j
            hj1 hj2 (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, mul_zero]]; ring)

/-- Repaired pairing of `ψ_{q+1}^{(k)} ^ 2` with `ψ_{q+1}^{(k')}` (includes `2 * k = k'`). -/
theorem characterPairing_pslEvenPsiPlus_sq_psiPlus (hchar : ringChar F = 2) {k k' : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card F / 2 - 1) (hk'1 : 1 ≤ k')
    (hk'2 : k' ≤ Fintype.card F / 2 - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslEvenPsiPlus F E hε k).character g ^ 2 * (pslEvenPsiPlus F E hε k').character g⁻¹ =
      if 2 * k + k' = Fintype.card F - 1 ∨ 2 * k = k' then 2 else 1 := by
  apply pairing_psiPlus_sq_eq F E hε hchar k
    (character_pslEvenPsiPlus_mem_irreducibleCharacters F E hchar hε hk'1 hk'2)
  obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp hchar
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdvd1 : Fintype.card F - 1 ∣ 2 * k + k' ↔ 2 * k + k' = Fintype.card F - 1 :=
    dvd_iff_eq_of_pos_of_lt_two_mul (by omega) (by omega)
  have hdvd2 := dvd_sub_symm_iff_eq (2 * k) k' (Fintype.card F - 1) (by omega) (by omega)
  have hk'_ndvd : ¬ (Fintype.card F - 1 ∣ k') := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpt (a : ℕ) (ha : a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1)) :
      (pslEvenPsiPlus F E hε k).character (pslRepS F E a) ^ 2 *
        (pslEvenPsiPlus F E hε k').character (pslRepS F E a) =
      (((ε ^ (2 * k)) ^ a + ((ε ^ (2 * k)) ^ a)⁻¹) * ((ε ^ k') ^ a + ((ε ^ k') ^ a)⁻¹)) +
        2 * ((ε ^ k') ^ a + ((ε ^ k') ^ a)⁻¹) := by
    rw [character_pslEvenPsiPlus_pslRepS F E hchar hε k (Finset.mem_Icc.mp ha).1
      (Finset.mem_Icc.mp ha).2, character_pslEvenPsiPlus_pslRepS F E hchar hε k'
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2,
      pow_add_inv_sq (hε.ne_zero (by omega)) k a, add_mul]
  rw [character_pslEvenPsiPlus_pslRepI, character_pslEvenPsiPlus_pslRepN, Finset.sum_congr rfl hpt,
    Finset.sum_add_distrib (g := fun a ↦ 2 * ((ε ^ k') ^ a + ((ε ^ k') ^ a)⁻¹)), ← Finset.mul_sum,
    sum_even_fst_mul ⟨m, hm⟩ hq hε (2 * k) k', sum_even_fst_eq ⟨m, hm⟩ hq hε k',
    ite_eq_right hk'_ndvd, if_congr hdvd1 rfl rfl, if_congr hdvd2 rfl rfl]
  split_ifs <;> first | omega | ring

/-- For `1 ≤ k ≤ #F / 2 - 1`, `(pslEvenPsiPlus F E hε k).character ^ 2` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslEvenPsiPlus_two (hchar : ringChar F = 2) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card F / 2 - 1) :
    IsPowerCovering (pslEvenPsiPlus F E hε k).character 2 :=
  isPowerCovering_psl_of_ne_zero hchar hε (Complex.isPrimitiveRoot_exp _ (by omega))
    (by rw [characterPairing_pslEvenPsiPlus_sq_one F E hε hchar hk1 hk2]; exact one_ne_zero)
    (by rw [characterPairing_pslEvenPsiPlus_sq_psiQ F E hε hchar hk1 hk2]; exact two_ne_zero)
    (fun k' hk'1 hk'2 ↦ by
      rw [characterPairing_pslEvenPsiPlus_sq_psiPlus F E hε hchar hk1 hk2 hk'1 hk'2]
      split_ifs <;> norm_num)
    (fun j hj1 hj2 ↦ by
      rw [characterPairing_pslEvenPsiPlus_sq_psiMinus F E hε hchar _ k j hj1 hj2]; norm_num)

/-- For `1 ≤ k ≤ #F / 2 - 1`, `(pslEvenPsiPlus F E hε k).character` has covering exponent `2`. -/
theorem coveringExponent_pslEvenPsiPlus (hchar : ringChar F = 2) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card F / 2 - 1) :
    coveringExponent (pslEvenPsiPlus F E hε k).character = 2 :=
  have hm := character_pslEvenPsiPlus_mem_irreducibleCharacters F E hchar hε hk1 hk2
  coveringExponent_eq_of_isPowerCovering_of_not_pred hm le_rfl
    (isPowerCovering_pslEvenPsiPlus_two F E hε hchar hk1 hk2)
    (not_isPowerCovering_one_psl_of_char_two hchar hm)
end PrincipalSeries

/-- Unique multiplicity-`2` partner `k' ∈ Icc 1 (q / 2 - 1)` for `ψ_{q+1}^{(k)} ^ 2`. -/
theorem existsUnique_pslEvenPsiPlus_sq_two {q k : ℕ} (hq_even : Even q)
    (hk1 : 1 ≤ k) (hk2 : k ≤ q / 2 - 1) :
    ∃! k' : ℕ, k' ∈ Finset.Icc 1 (q / 2 - 1) ∧ (2 * k + k' = q - 1 ∨ 2 * k = k') := by
  obtain ⟨m, rfl⟩ := hq_even; by_cases hle : 2 * k ≤ (m + m) / 2 - 1
  · exact ⟨2 * k, ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, Or.inr rfl⟩,
      fun k' ⟨hk'm, _⟩ ↦ by rw [Finset.mem_Icc] at hk'm; omega⟩
  · exact ⟨m + m - 1 - 2 * k, ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl (by omega)⟩,
      fun k' ⟨hk'm, _⟩ ↦ by rw [Finset.mem_Icc] at hk'm; omega⟩

/-- Scoped `Fintype` instance on `GaloisField 2 3` for concrete `q = 8` counterexamples. -/
noncomputable scoped instance instFintypeGaloisFieldTwoThree : Fintype (GaloisField 2 3) :=
  Fintype.ofFinite _

/-- Scoped `Fintype` instance on `PSL(2, GaloisField 2 3)` for concrete `q = 8` counterexamples. -/
noncomputable scoped instance instFintypePSLGaloisFieldTwoThree :
    Fintype PSL(2, GaloisField 2 3) := Fintype.ofFinite _

/-- Counterexample on `PSL(2, GaloisField 2 3)` (`q = 8, k = 1, k' = 2`) for `ψ_{q+1} ^ 2`. -/
theorem characterPairing_pslEvenPsiPlus_sq_literal_counterexample
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card (GaloisField 2 3) - 1)) :
    let F₈ := GaloisField 2 3
    let pair := (Nat.card PSL(2, F₈) : ℂ)⁻¹ * ∑ g : PSL(2, F₈),
      (pslEvenPsiPlus F₈ (QuadraticExt F₈) hε 1).character g ^ 2 *
        (pslEvenPsiPlus F₈ (QuadraticExt F₈) hε 2).character g⁻¹
    2 * 1 + 2 ≠ Fintype.card F₈ - 1 ∧ pair = 2 ∧
      pair ≠ (if 2 * 1 + 2 = Fintype.card F₈ - 1 then (2 : ℂ) else 1) := by
  have hcard : Fintype.card (GaloisField 2 3) = 8 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (n := 3) (by decide))
  have hp := characterPairing_pslEvenPsiPlus_sq_psiPlus (GaloisField 2 3)
    (QuadraticExt (GaloisField 2 3)) hε (ringChar.eq (GaloisField 2 3) 2) (k := 1) (k' := 2)
    le_rfl (by omega) (by omega) (by omega)
  rw [ite_eq_left (Or.inr rfl)] at hp
  exact ⟨by omega, hp, by dsimp; rw [hp, ite_eq_right (by omega)]; norm_num⟩

section Cuspidal
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2) {η₀ : ℂ}
  (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
  (hj2 : j ≤ Fintype.card F / 2)
private lemma sum_psiMinus_sq_pslRepT : (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ 2) =
      (Fintype.card F : ℂ) - 1 := by
  have heven := ringChar_eq_two_iff_even_card.mp hchar
  have hpt (b : ℕ) (hb : b ∈ Finset.Icc 1 (Fintype.card F / 2)) :
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ 2 =
        ((η₀ ^ (2 * j)) ^ b + ((η₀ ^ (2 * j)) ^ b)⁻¹) + 2 := by
    rw [character_pslEvenPsiMinus_pslRepT F E hchar hη₀ j hj1 hj2 (Finset.mem_Icc.mp hb).1
      (Finset.mem_Icc.mp hb).2, neg_sq, pow_add_inv_sq (hη₀.ne_zero (Nat.succ_ne_zero _)) j b]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
    sum_roots_even_snd_eq_neg_one heven hη₀ (by omega) le_rfl hj1 hj2,
    Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℂ), two_mul_card_Icc_elliptic heven]; ring
private lemma sum_psiMinus_cube_pslRepT : (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ 3) =
      if 3 * j = Fintype.card F + 1 then 3 - (Fintype.card F : ℂ) else 4 := by
  have heven := ringChar_eq_two_iff_even_card.mp hchar
  have hdvd : Fintype.card F + 1 ∣ 3 * j ↔ 3 * j = Fintype.card F + 1 :=
    dvd_iff_eq_of_pos_of_lt_two_mul (by omega) (by omega)
  have hj_ndvd : ¬ (Fintype.card F + 1 ∣ j) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpt (b : ℕ) (hb : b ∈ Finset.Icc 1 (Fintype.card F / 2)) :
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ 3 =
        -((η₀ ^ (3 * j)) ^ b + ((η₀ ^ (3 * j)) ^ b)⁻¹) - 3 * ((η₀ ^ j) ^ b + ((η₀ ^ j) ^ b)⁻¹) := by
    rw [character_pslEvenPsiMinus_pslRepT F E hchar hη₀ j hj1 hj2 (Finset.mem_Icc.mp hb).1
      (Finset.mem_Icc.mp hb).2, pow_add_inv_cube_neg (hη₀.ne_zero (Nat.succ_ne_zero _)) j b]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_even_snd_eq heven hη₀ (3 * j), sum_even_snd_eq heven hη₀ j, ite_eq_right hj_ndvd,
    if_congr hdvd rfl rfl]; split_ifs <;> ring
private lemma psiMinus_pow_four_pslRepT_of_three_mul_eq (h3 : 3 * j = Fintype.card F + 1)
    {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ Fintype.card F / 2) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ 4 =
      6 + 5 * ((η₀ ^ j) ^ b + ((η₀ ^ j) ^ b)⁻¹) := by
  rw [character_pslEvenPsiMinus_pslRepT F E hchar hη₀ j hj1 hj2 hb1 hb2]
  exact neg_add_inv_pow_four_of_cube_eq_one (calc
    ((η₀ ^ j) ^ b) ^ 3 = (η₀ ^ (3 * j)) ^ b := by simp only [← pow_mul]; congr 1; ring
    _ = 1 := by rw [h3, hη₀.pow_eq_one, one_pow])
private lemma sum_psiMinus_pow_four_pslRepT_of_three_mul_eq (h3 : 3 * j = Fintype.card F + 1) :
    (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ 4) =
      3 * (Fintype.card F : ℂ) - 5 := by
  have heven := ringChar_eq_two_iff_even_card.mp hchar
  rw [Finset.sum_congr rfl fun b hb ↦ psiMinus_pow_four_pslRepT_of_three_mul_eq F E hchar hη₀ j
      hj1 hj2 h3 (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    sum_even_snd_eq heven hη₀ j, ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
  linear_combination 3 * two_mul_card_Icc_elliptic heven
variable [Fintype PSL(2, F)]
private lemma pairing_psiMinus_pow_eq {n : ℕ} (hn : n ≠ 0) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : ((Fintype.card F : ℂ) - 1) ^ n * ψ pslRepI +
      ((Fintype.card F : ℂ) ^ 2 - 1) * (-1 : ℂ) ^ n * ψ pslRepN +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
        (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ n *
          ψ (pslRepT F E b)) = ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ n * ψ g⁻¹ = c := by
  have hS : (∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepS F E a) ^ n *
        ψ (pslRepS F E a)) = 0 := Finset.sum_eq_zero fun a ha ↦ by
    rw [character_pslEvenPsiMinus_pslRepS F E hchar hη₀ j hj1 hj2 (Finset.mem_Icc.mp ha).1
      (Finset.mem_Icc.mp ha).2, zero_pow hn, zero_mul]
  rw [characterPairing_pow_psl_of_char_two_eq F E hchar
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2) n hψ,
    character_pslEvenPsiMinus_pslRepI, character_pslEvenPsiMinus_pslRepN, hS, mul_zero, add_zero,
    hnum, inv_mul_cancel_left₀ (card_psl_complex_ne_zero F)]
private lemma pairing_psiMinus_pow_constT {n : ℕ} (hn : n ≠ 0) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {t c : ℂ}
    (ht : ∀ {b}, 1 ≤ b → b ≤ Fintype.card F / 2 → ψ (pslRepT F E b) = t)
    (hc : ((Fintype.card F : ℂ) - 1) ^ n * ψ pslRepI +
      ((Fintype.card F : ℂ) ^ 2 - 1) * (-1 : ℂ) ^ n * ψ pslRepN +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * ((∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
        (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ n) * t) =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ n * ψ g⁻¹ = c :=
  pairing_psiMinus_pow_eq F E hchar hη₀ j hj1 hj2 hn hψ <| by
    rw [Finset.sum_congr rfl fun b hb ↦ by
      rw [ht (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2], ← Finset.sum_mul]; exact hc

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `1`: `1`. -/
theorem characterPairing_pslEvenPsiMinus_sq_one : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 2 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_psiMinus_pow_constT F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiOne F ▸ character_pslEvenPsiOne_mem_irreducibleCharacters F)
    (fun _ _ ↦ Pi.one_apply _) (by rw [sum_psiMinus_sq_pslRepT]; simp only [Pi.one_apply]; ring)

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `ψ_q`: `0`. -/
theorem characterPairing_pslEvenPsiMinus_sq_psiQ : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 2 * (pslEvenPsiQ F).character g⁻¹ = 0 :=
  pairing_psiMinus_pow_constT F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiQ_mem_irreducibleCharacters F hchar)
    (character_pslEvenPsiQ_pslRepT F E hchar) (by
      rw [character_pslEvenPsiQ_pslRepI, character_pslEvenPsiQ_pslRepN, sum_psiMinus_sq_pslRepT]
      ring)

/-- No cuspidal character of `PSL(2, F)` in characteristic `2` covers `Irr(PSL(2, F))` at `2`. -/
theorem not_isPowerCovering_pslEvenPsiMinus_two :
    ¬ IsPowerCovering (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character 2 := fun hcov ↦
  isPowerCovering_iff.mp hcov (pslEvenPsiQ F).character
    (character_pslEvenPsiQ_mem_irreducibleCharacters F hchar)
    (characterPairing_pslEvenPsiMinus_sq_psiQ F E hchar hη₀ j hj1 hj2)

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 3` with `1`: `0` if `3 * j = #F + 1`, else `1`. -/
theorem characterPairing_pslEvenPsiMinus_cube_one : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 3 * (1 : PSL(2, F) → ℂ) g⁻¹ =
      if 3 * j = Fintype.card F + 1 then 0 else 1 :=
  pairing_psiMinus_pow_constT F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiOne F ▸ character_pslEvenPsiOne_mem_irreducibleCharacters F)
    (fun _ _ ↦ Pi.one_apply _) (by
      rw [sum_psiMinus_cube_pslRepT]; simp only [Pi.one_apply]; split_ifs <;> ring)

/-- Pairing of `ψ_{q-1}^{(j)} ^ 3` with `ψ_q`: `#F - 2` if `3 * j = #F + 1`, else `#F - 3`. -/
theorem characterPairing_pslEvenPsiMinus_cube_psiQ : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 3 * (pslEvenPsiQ F).character g⁻¹ =
      if 3 * j = Fintype.card F + 1 then (Fintype.card F : ℂ) - 2 else (Fintype.card F : ℂ) - 3 :=
  pairing_psiMinus_pow_constT F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiQ_mem_irreducibleCharacters F hchar)
    (character_pslEvenPsiQ_pslRepT F E hchar) (by
      rw [character_pslEvenPsiQ_pslRepI, character_pslEvenPsiQ_pslRepN, sum_psiMinus_cube_pslRepT]
      split_ifs <;> ring)

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 3` with `ψ_{q+1}^{(k)}`: `#F - 2`. -/
theorem characterPairing_pslEvenPsiMinus_cube_psiPlus {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Fintype.card F / 2 - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 3 *
        (pslEvenPsiPlus F E hε k).character g⁻¹ = (Fintype.card F : ℂ) - 2 :=
  pairing_psiMinus_pow_constT F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiPlus_mem_irreducibleCharacters F E hchar hε hk1 hk2)
    (character_pslEvenPsiPlus_pslRepT F E hchar hε k)
    (by rw [character_pslEvenPsiPlus_pslRepI, character_pslEvenPsiPlus_pslRepN]; ring)

/-- Repaired pairing of `ψ_{q-1}^{(j)} ^ 3` with `ψ_{q-1}^{(j')}` in characteristic `2`. -/
theorem characterPairing_pslEvenPsiMinus_cube_psiMinus (j' : ℕ) (hj'1 : 1 ≤ j')
    (hj'2 : j' ≤ Fintype.card F / 2) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 3 *
        (pslEvenPsiMinus F E hchar hη₀ j' hj'1 hj'2).character g⁻¹ =
      ((Fintype.card F : ℂ) - 4) + (if 3 * j + j' = Fintype.card F + 1 then 1 else 0) +
        (if 3 * j = j' ∨ 3 * j = Fintype.card F + 1 + j' then 1 else 0) +
        (if j = j' then 3 else 0) := by
  apply pairing_psiMinus_pow_eq F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiMinus_mem_irreducibleCharacters F E hchar hη₀ j' hj'1 hj'2)
  have heven := ringChar_eq_two_iff_even_card.mp hchar
  set d₁ := if j' ≤ 3 * j then 3 * j - j' else j' - 3 * j
  have hdvd1 : Fintype.card F + 1 ∣ 3 * j + j' ↔ 3 * j + j' = Fintype.card F + 1 :=
    dvd_iff_eq_of_pos_of_lt_two_mul (by omega) (by omega)
  have hdvd2 : Fintype.card F + 1 ∣ d₁ ↔ 3 * j = j' ∨ 3 * j = Fintype.card F + 1 + j' := by
    refine ⟨fun hd ↦ ?_, fun _ ↦ by
      rcases (by dsimp [d₁]; split_ifs <;> omega : d₁ = 0 ∨ d₁ = Fintype.card F + 1) with
        h | h <;> simp [h]⟩
    by_cases hd0 : d₁ = 0
    · dsimp [d₁] at hd0; split_ifs at hd0 <;> omega
    · have heq := (dvd_iff_eq_of_pos_of_lt_two_mul (by omega)
        (by dsimp [d₁]; split_ifs <;> omega)).mp hd
      dsimp [d₁] at heq; split_ifs at heq <;> omega
  have hdvd4 := dvd_sub_symm_iff_eq j j' (Fintype.card F + 1) (by omega) (by omega)
  have hjj'_ndvd : ¬ (Fintype.card F + 1 ∣ j + j') := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpt (b : ℕ) (hb : b ∈ Finset.Icc 1 (Fintype.card F / 2)) :
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ 3 *
        (pslEvenPsiMinus F E hchar hη₀ j' hj'1 hj'2).character (pslRepT F E b) =
      (((η₀ ^ (3 * j)) ^ b + ((η₀ ^ (3 * j)) ^ b)⁻¹) * ((η₀ ^ j') ^ b + ((η₀ ^ j') ^ b)⁻¹)) +
        3 * (((η₀ ^ j) ^ b + ((η₀ ^ j) ^ b)⁻¹) * ((η₀ ^ j') ^ b + ((η₀ ^ j') ^ b)⁻¹)) := by
    rw [character_pslEvenPsiMinus_pslRepT F E hchar hη₀ j hj1 hj2 (Finset.mem_Icc.mp hb).1
      (Finset.mem_Icc.mp hb).2, character_pslEvenPsiMinus_pslRepT F E hchar hη₀ j' hj'1 hj'2
      (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2,
      pow_add_inv_cube_neg (hη₀.ne_zero (Nat.succ_ne_zero _)) j b]; ring
  rw [character_pslEvenPsiMinus_pslRepI, character_pslEvenPsiMinus_pslRepN,
    Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_even_snd_mul heven hη₀ (3 * j) j', sum_even_snd_mul heven hη₀ j j', if_congr hdvd1 rfl rfl,
    if_congr hdvd2 rfl rfl, if_congr hdvd4 rfl rfl, ite_eq_right hjj'_ndvd]; split_ifs <;> ring

/-- When `3 * j = #F + 1`, `ψ_{q-1}^{(j)} ^ 3` fails `IsPowerCovering` at exponent `3`. -/
theorem not_isPowerCovering_pslEvenPsiMinus_three_of_three_mul_eq
    (h3 : 3 * j = Fintype.card F + 1) :
    ¬ IsPowerCovering (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character 3 := fun hcov ↦
  isPowerCovering_iff.mp hcov 1
    (character_pslEvenPsiOne F ▸ character_pslEvenPsiOne_mem_irreducibleCharacters F)
    ((characterPairing_pslEvenPsiMinus_cube_one F E hchar hη₀ j hj1 hj2).trans (ite_eq_left h3))

/-- For `8 ≤ #F` and `3 * j ≠ #F + 1`, `ψ_{q-1}^{(j)} ^ 3` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslEvenPsiMinus_three_of_ne (hq8 : 8 ≤ Fintype.card F)
    (h3 : 3 * j ≠ Fintype.card F + 1) :
    IsPowerCovering (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character 3 := by
  have hne (a : ℕ) (ha : a ≤ 3) : (Fintype.card F : ℂ) - (a : ℂ) ≠ 0 := by
    rw [← Nat.cast_sub (by omega)]; exact Nat.cast_ne_zero.mpr (by omega)
  refine isPowerCovering_psl_of_ne_zero hchar (Complex.isPrimitiveRoot_exp _ (by omega)) hη₀
    (by rw [characterPairing_pslEvenPsiMinus_cube_one F E hchar hη₀ j hj1 hj2, ite_eq_right h3]
        exact one_ne_zero)
    (by rw [characterPairing_pslEvenPsiMinus_cube_psiQ F E hchar hη₀ j hj1 hj2, ite_eq_right h3]
        simpa using hne 3 le_rfl)
    (fun k hk1 hk2 ↦ by
      rw [characterPairing_pslEvenPsiMinus_cube_psiPlus F E hchar hη₀ j hj1 hj2 _ hk1 hk2]
      simpa using hne 2 (by omega)) (fun j' hj'1 hj'2 ↦ ?_)
  rw [characterPairing_pslEvenPsiMinus_cube_psiMinus F E hchar hη₀ j hj1 hj2 j' hj'1 hj'2]
  have hq4 : ((Fintype.card F - 4 : ℕ) : ℂ) = (Fintype.card F : ℂ) - 4 := Nat.cast_sub (by omega)
  rw [← hq4]; (split_ifs <;> norm_cast); omega

/-- For `8 ≤ #F` and `3 * j ≠ #F + 1`, `ψ_{q-1}^{(j)}` has covering exponent `3`. -/
theorem coveringExponent_pslEvenPsiMinus_of_ne (hq8 : 8 ≤ Fintype.card F)
    (h3 : 3 * j ≠ Fintype.card F + 1) :
    coveringExponent (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character = 3 :=
  coveringExponent_eq_of_isPowerCovering_of_not_pred
    (character_pslEvenPsiMinus_mem_irreducibleCharacters F E hchar hη₀ j hj1 hj2) (by omega)
    (isPowerCovering_pslEvenPsiMinus_three_of_ne F E hchar hη₀ j hj1 hj2 hq8 h3)
    (not_isPowerCovering_pslEvenPsiMinus_two F E hchar hη₀ j hj1 hj2)

/-- When `8 ≤ #F` and `¬ (3 ∣ #F + 1)`, every cuspidal character covers `Irr(PSL(2, F))` at `3`. -/
theorem isPowerCovering_pslEvenPsiMinus_three_of_not_dvd (hq8 : 8 ≤ Fintype.card F)
    (hndvd : ¬ (3 ∣ Fintype.card F + 1)) :
    IsPowerCovering (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character 3 :=
  isPowerCovering_pslEvenPsiMinus_three_of_ne F E hchar hη₀ j hj1 hj2 hq8 fun h ↦ hndvd ⟨j, h.symm⟩

/-- When `8 ≤ #F` and `¬ (3 ∣ #F + 1)`, every cuspidal character has covering exponent `3`. -/
theorem coveringExponent_pslEvenPsiMinus_of_not_dvd (hq8 : 8 ≤ Fintype.card F)
    (hndvd : ¬ (3 ∣ Fintype.card F + 1)) :
    coveringExponent (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character = 3 :=
  coveringExponent_pslEvenPsiMinus_of_ne F E hchar hη₀ j hj1 hj2 hq8 fun h ↦ hndvd ⟨j, h.symm⟩

/-- When `3 * j = #F + 1`, the normalized pairing of `ψ_{q-1}^{(j)} ^ 4` with `1` is `#F - 1`. -/
theorem characterPairing_pslEvenPsiMinus_pow_four_one (h3 : 3 * j = Fintype.card F + 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 4 *
      (1 : PSL(2, F) → ℂ) g⁻¹ = (Fintype.card F : ℂ) - 1 :=
  pairing_psiMinus_pow_constT F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiOne F ▸ character_pslEvenPsiOne_mem_irreducibleCharacters F)
    (fun _ _ ↦ Pi.one_apply _) (by
      rw [sum_psiMinus_pow_four_pslRepT_of_three_mul_eq F E hchar hη₀ j hj1 hj2 h3]
      simp only [Pi.one_apply]; ring)

/-- For `3 * j = #F + 1`, pairing of `ψ_{q-1}^{(j)} ^ 4` with `ψ_q` is `#F ^ 2 - 4 * #F + 4`. -/
theorem characterPairing_pslEvenPsiMinus_pow_four_psiQ (h3 : 3 * j = Fintype.card F + 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 4 *
      (pslEvenPsiQ F).character g⁻¹ = (Fintype.card F : ℂ) ^ 2 - 4 * Fintype.card F + 4 :=
  pairing_psiMinus_pow_constT F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiQ_mem_irreducibleCharacters F hchar)
    (character_pslEvenPsiQ_pslRepT F E hchar) (by
      rw [character_pslEvenPsiQ_pslRepI, character_pslEvenPsiQ_pslRepN,
        sum_psiMinus_pow_four_pslRepT_of_three_mul_eq F E hchar hη₀ j hj1 hj2 h3]; ring)

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 4` with `ψ_{q+1}^{(k)}`: `#F ^ 2 - 3 * #F + 3`. -/
theorem characterPairing_pslEvenPsiMinus_pow_four_psiPlus {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Fintype.card F / 2 - 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 4 *
      (pslEvenPsiPlus F E hε k).character g⁻¹ = (Fintype.card F : ℂ) ^ 2 - 3 * Fintype.card F + 3 :=
  pairing_psiMinus_pow_constT F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiPlus_mem_irreducibleCharacters F E hchar hε hk1 hk2)
    (character_pslEvenPsiPlus_pslRepT F E hchar hε k)
    (by rw [character_pslEvenPsiPlus_pslRepI, character_pslEvenPsiPlus_pslRepN]; ring)

/-- Pairing of `ψ_{q-1}^{(j)} ^ 4` (`3 * j = #F + 1`) with `ψ_{q-1}^{(j')}`. -/
theorem characterPairing_pslEvenPsiMinus_pow_four_psiMinus
    (h3 : 3 * j = Fintype.card F + 1) (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : j' ≤ Fintype.card F / 2) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character g ^ 4 *
      (pslEvenPsiMinus F E hchar hη₀ j' hj'1 hj'2).character g⁻¹ =
      if j' = j then (Fintype.card F : ℂ) ^ 2 - 5 * Fintype.card F + 6
      else (Fintype.card F : ℂ) ^ 2 - 5 * Fintype.card F + 11 := by
  apply pairing_psiMinus_pow_eq F E hchar hη₀ j hj1 hj2 (by omega)
    (character_pslEvenPsiMinus_mem_irreducibleCharacters F E hchar hη₀ j' hj'1 hj'2)
  have heven := ringChar_eq_two_iff_even_card.mp hchar
  have hdvd := dvd_sub_symm_iff_eq j j' (Fintype.card F + 1) (by omega) (by omega)
  have hj'_ndvd : ¬ (Fintype.card F + 1 ∣ j') := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hjj'_ndvd : ¬ (Fintype.card F + 1 ∣ j + j') := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpt (b : ℕ) (hb : b ∈ Finset.Icc 1 (Fintype.card F / 2)) :
      (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) ^ 4 *
        (pslEvenPsiMinus F E hchar hη₀ j' hj'1 hj'2).character (pslRepT F E b) =
      -6 * ((η₀ ^ j') ^ b + ((η₀ ^ j') ^ b)⁻¹) -
        5 * (((η₀ ^ j) ^ b + ((η₀ ^ j) ^ b)⁻¹) * ((η₀ ^ j') ^ b + ((η₀ ^ j') ^ b)⁻¹)) := by
    rw [psiMinus_pow_four_pslRepT_of_three_mul_eq F E hchar hη₀ j hj1 hj2 h3
      (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2,
      character_pslEvenPsiMinus_pslRepT F E hchar hη₀ j' hj'1 hj'2
        (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2]; ring
  rw [character_pslEvenPsiMinus_pslRepI, character_pslEvenPsiMinus_pslRepN,
    Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_even_snd_eq heven hη₀ j', sum_even_snd_mul heven hη₀ j j', ite_eq_right hj'_ndvd,
    ite_eq_right hjj'_ndvd, if_congr hdvd rfl rfl]; split_ifs <;> first | omega | ring

/-- For `8 ≤ #F` and `3 * j = #F + 1`, `ψ_{q-1}^{(j)} ^ 4` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslEvenPsiMinus_four_of_three_mul_eq (hq8 : 8 ≤ Fintype.card F)
    (h3 : 3 * j = Fintype.card F + 1) :
    IsPowerCovering (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character 4 := by
  have hquad (a b : ℕ) (ha : a ≤ 5) (hb : 0 < b) :
      (Fintype.card F : ℂ) ^ 2 - (a : ℂ) * Fintype.card F + (b : ℂ) ≠ 0 := by
    rw [show (Fintype.card F : ℂ) ^ 2 - (a : ℂ) * Fintype.card F + (b : ℂ) =
      ((Fintype.card F * (Fintype.card F - a) + b : ℕ) : ℂ) by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; ring]
    exact Nat.cast_ne_zero.mpr (by nlinarith)
  refine isPowerCovering_psl_of_ne_zero hchar (Complex.isPrimitiveRoot_exp _ (by omega)) hη₀
    (by rw [characterPairing_pslEvenPsiMinus_pow_four_one F E hchar hη₀ j hj1 hj2 h3,
          ← Nat.cast_one, ← Nat.cast_sub (by omega)]; exact Nat.cast_ne_zero.mpr (by omega))
    (by rw [characterPairing_pslEvenPsiMinus_pow_four_psiQ F E hchar hη₀ j hj1 hj2 h3]
        simpa using hquad 4 4 (by omega) (by omega))
    (fun k hk1 hk2 ↦ by
      rw [characterPairing_pslEvenPsiMinus_pow_four_psiPlus F E hchar hη₀ j hj1 hj2 _ hk1 hk2]
      simpa using hquad 3 3 (by omega) (by omega))
    (fun j' hj'1 hj'2 ↦ by
      rw [characterPairing_pslEvenPsiMinus_pow_four_psiMinus F E hchar hη₀ j hj1 hj2 h3 j' hj'1
        hj'2]; split_ifs <;> [simpa using hquad 5 6 (by omega) (by omega);
        simpa using hquad 5 11 (by omega) (by omega)])

/-- For `8 ≤ #F` and `3 * j = #F + 1`, `ψ_{q-1}^{(j)}` has covering exponent `4`. -/
theorem coveringExponent_pslEvenPsiMinus_of_three_mul_eq (hq8 : 8 ≤ Fintype.card F)
    (h3 : 3 * j = Fintype.card F + 1) :
    coveringExponent (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character = 4 :=
  coveringExponent_eq_of_isPowerCovering_of_not_pred
    (character_pslEvenPsiMinus_mem_irreducibleCharacters F E hchar hη₀ j hj1 hj2) (by omega)
    (isPowerCovering_pslEvenPsiMinus_four_of_three_mul_eq F E hchar hη₀ j hj1 hj2 hq8 h3)
    (not_isPowerCovering_pslEvenPsiMinus_three_of_three_mul_eq F E hchar hη₀ j hj1 hj2 h3)
end Cuspidal

/-- Counterexample on `PSL(2, GaloisField 2 3)` (`q = 8`, `j = j' = 1`) for `ψ_{q-1}^{(1)} ^ 3`. -/
theorem characterPairing_pslEvenPsiMinus_cube_literal_counterexample
    (hchar : ringChar (GaloisField 2 3) = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card (GaloisField 2 3) + 1))
    (hj2 : 1 ≤ Fintype.card (GaloisField 2 3) / 2) :
    let F₈ := GaloisField 2 3
    let pair := (Nat.card PSL(2, F₈) : ℂ)⁻¹ * ∑ g : PSL(2, F₈),
      (pslEvenPsiMinus F₈ (QuadraticExt F₈) hchar hη₀ 1 le_rfl hj2).character g ^ 3 *
        (pslEvenPsiMinus F₈ (QuadraticExt F₈) hchar hη₀ 1 le_rfl hj2).character g⁻¹
    Nat.gcd (3 * 1 + 1) (Fintype.card F₈ + 1) ≠ Fintype.card F₈ + 1 ∧ pair = 7 ∧
      pair ≠ (if Nat.gcd (3 * 1 + 1) (Fintype.card F₈ + 1) = Fintype.card F₈ + 1 then
        (Fintype.card F₈ : ℂ) - 3 else (Fintype.card F₈ : ℂ) - 4) := by
  have hcard : Fintype.card (GaloisField 2 3) = 8 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (n := 3) (by decide))
  have hgcd : Nat.gcd (3 * 1 + 1) (Fintype.card (GaloisField 2 3) + 1) ≠
      Fintype.card (GaloisField 2 3) + 1 := by rw [hcard]; decide
  have hp := characterPairing_pslEvenPsiMinus_cube_psiMinus (GaloisField 2 3)
    (QuadraticExt (GaloisField 2 3)) hchar hη₀ 1 le_rfl hj2 1 le_rfl hj2
  conv_rhs at hp => rw [hcard]; norm_num
  exact ⟨hgcd, hp, by dsimp; rw [hp, ite_eq_right hgcd, hcard]; norm_num⟩

section MainEven
/-- For any natural number `r`, `3` divides `2 ^ r + 1` if and only if `r` is odd. -/
theorem three_dvd_two_pow_add_one_iff (r : ℕ) : 3 ∣ 2 ^ r + 1 ↔ Odd r := by
  have h : (2 ^ r % 3 = 1 ∧ r % 2 = 0) ∨ (2 ^ r % 3 = 2 ∧ r % 2 = 1) := by
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ]; omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]; omega

/-- For a finite field `F` of characteristic `2`, `3 ∣ #F + 1 ↔ ∃ m, #F = 2 ^ (2 * m + 1)`. -/
theorem three_dvd_card_add_one_iff_exists_odd_pow (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F = 2) :
    3 ∣ Fintype.card F + 1 ↔ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1) := by
  have : CharP F 2 := hchar ▸ inferInstance; obtain ⟨n, _, hn⟩ := FiniteField.card F 2
  rw [hn, three_dvd_two_pow_add_one_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm]⟩, fun ⟨m, hm⟩ ↦ ⟨m, Nat.pow_right_injective (by omega) hm⟩⟩

private lemma isPowerCovering_of_faithful_of_cuspidal {F : Type} [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hchar : ringChar F = 2) (hq4 : 4 ≤ Fintype.card F) {n : ℕ} (hn : 2 ≤ n)
    (hcusp : ∀ (η₀ : ℂ) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
      (hj2 : j ≤ Fintype.card F / 2),
      IsPowerCovering (pslEvenPsiMinus F (QuadraticExt F) hchar hη₀ j hj1 hj2).character n)
    {χ : PSL(2, F) → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F))
    (hfaith : IsFaithfulCharacter χ) : IsPowerCovering χ n := by
  have hne1 := (isFaithfulCharacter_iff_ne_one_of_char_two_of_four_le F hchar hq4 hχ).mp hfaith
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  rcases (mem_irreducibleCharacters_psl_of_char_two_iff F (QuadraticExt F) hchar hε hη₀).mp hχ with
      rfl | rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  exacts [(hne1 rfl).elim,
    (isPowerCovering_pslEvenPsiQ_two F hchar).mono_of_mem_irreducibleCharacters hχ hn,
    (isPowerCovering_pslEvenPsiPlus_two F _ hε hchar (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hk).2).mono_of_mem_irreducibleCharacters hχ hn,
    hcusp _ hη₀ j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]

/-- Faithful characters in `Irr(PSL(2, F))` cover at `3` when `8 ≤ #F` and `¬ (3 ∣ #F + 1)`. -/
theorem isPowerCovering_psl_of_char_two_three_of_not_dvd (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hchar : ringChar F = 2) (hq8 : 8 ≤ Fintype.card F)
    (hndvd : ¬ (3 ∣ Fintype.card F + 1)) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) (hfaith : IsFaithfulCharacter χ) :
    IsPowerCovering χ 3 :=
  isPowerCovering_of_faithful_of_cuspidal hchar (by omega) (by omega)
    (fun _ hη₀ j hj1 hj2 ↦ isPowerCovering_pslEvenPsiMinus_three_of_not_dvd F _ hchar hη₀ j hj1 hj2
      hq8 hndvd) hχ hfaith

/-- Faithful characters in `Irr(PSL(2, F))` cover at `4` when `8 ≤ #F` and `ringChar F = 2`. -/
theorem isPowerCovering_psl_of_char_two_four (F : Type) [Field F] [Fintype F] [Fintype PSL(2, F)]
    (hchar : ringChar F = 2) (hq8 : 8 ≤ Fintype.card F) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) (hfaith : IsFaithfulCharacter χ) :
    IsPowerCovering χ 4 :=
  isPowerCovering_of_faithful_of_cuspidal hchar (by omega) (by omega) (fun _ hη₀ j hj1 hj2 ↦ by
    by_cases h3 : 3 * j = Fintype.card F + 1
    · exact isPowerCovering_pslEvenPsiMinus_four_of_three_mul_eq F _ hchar hη₀ j hj1 hj2 hq8 h3
    · exact (isPowerCovering_pslEvenPsiMinus_three_of_ne F _ hchar hη₀ j hj1 hj2 hq8
        h3).mono_of_mem_irreducibleCharacters
        (character_pslEvenPsiMinus_mem_irreducibleCharacters F _ hchar hη₀ j hj1 hj2) (by omega))
    hχ hfaith

/-- Character covering number of `PSL(2, F)` in characteristic `2` (`8 ≤ #F`). -/
theorem characterCoveringNumber_psl_of_char_two (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hchar : ringChar F = 2) (hq8 : 8 ≤ Fintype.card F) :
    characterCoveringNumber PSL(2, F) = if 3 ∣ Fintype.card F + 1 then 4 else 3 := by
  let E := QuadraticExt F; have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  obtain ⟨r, hr⟩ := ringChar_eq_two_iff_even_card.mp hchar; split_ifs with hdvd
  · refine characterCoveringNumber_eq_of_forall_of_exists (by omega)
      (fun χ hχ hf ↦ isPowerCovering_psl_of_char_two_four F hchar hq8 hχ hf) ?_
    set j₀ := (Fintype.card F + 1) / 3
    exact ⟨(pslEvenPsiMinus F E hchar hη₀ j₀ (by omega) (by omega)).character,
      character_pslEvenPsiMinus_mem_irreducibleCharacters F E hchar hη₀ j₀ _ _,
      isFaithfulCharacter_pslEvenPsiMinus_of_four_le F E hchar (by omega) hη₀ j₀ _ _,
      not_isPowerCovering_pslEvenPsiMinus_three_of_three_mul_eq F E hchar hη₀ j₀ _ _
        (Nat.mul_div_cancel' hdvd)⟩
  · refine characterCoveringNumber_eq_of_forall_of_exists (by omega)
      (fun χ hχ hf ↦ isPowerCovering_psl_of_char_two_three_of_not_dvd F hchar hq8 hdvd hχ hf)
      ⟨(pslEvenPsiMinus F E hchar hη₀ 1 le_rfl (by omega)).character,
        character_pslEvenPsiMinus_mem_irreducibleCharacters F E hchar hη₀ 1 _ _,
        isFaithfulCharacter_pslEvenPsiMinus_of_four_le F E hchar (by omega) hη₀ 1 _ _,
        not_isPowerCovering_pslEvenPsiMinus_two F E hchar hη₀ 1 _ _⟩

/-- When `#F = 2 ^ (2 * m + 1)` with `1 ≤ m`, `characterCoveringNumber PSL(2, F) = 4`. -/
theorem characterCoveringNumber_psl_eq_four_of_card_eq_two_pow_odd (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] {m : ℕ} (hm : 1 ≤ m) (hq : Fintype.card F = 2 ^ (2 * m + 1)) :
    characterCoveringNumber PSL(2, F) = 4 := by
  have hchar := ringChar_eq_two_iff_even_card.mpr ⟨2 ^ (2 * m), by rw [hq, pow_succ]; ring⟩
  have hq8 : 8 ≤ Fintype.card F :=
    hq ▸ (by decide : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  rw [characterCoveringNumber_psl_of_char_two F hchar hq8,
    ite_eq_left ((three_dvd_card_add_one_iff_exists_odd_pow F hchar).mpr ⟨m, hq⟩)]

/-- For `ringChar F = 2`, `8 ≤ #F`, and `#F ≠ 2 ^ (2 * m + 1)`, the covering number is `3`. -/
theorem characterCoveringNumber_psl_eq_three_of_char_two_of_not_exists_odd_pow (F : Type)
    [Field F] [Fintype F] [Fintype PSL(2, F)] (hchar : ringChar F = 2)
    (hq8 : 8 ≤ Fintype.card F) (hnot : ¬ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1)) :
    characterCoveringNumber PSL(2, F) = 3 := by
  rw [characterCoveringNumber_psl_of_char_two F hchar hq8,
    ite_eq_right (mt (three_dvd_card_add_one_iff_exists_odd_pow F hchar).mp hnot)]
end MainEven

end Papers.arxiv_2402_10467
